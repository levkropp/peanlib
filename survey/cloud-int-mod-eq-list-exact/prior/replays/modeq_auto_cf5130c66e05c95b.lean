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
  peanis_table% "v n9
v n6
v n10
v n1
* 2 3
v n11
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n8
v n7
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
v n5
v n2
+ 27 8
+ 26 28
v n4
v n3
+ 31 15
+ 30 32
= 29 33
imp 34 19
all 35
imp 36 19
imp 37 19
all 38
imp 39 19
* 0 26
* 11 30
+ 41 42
* 1 31
* 12 27
+ 44 45
+ 46 8
+ 43 47
* 11 26
* 0 30
+ 49 50
* 12 31
* 1 27
+ 52 53
+ 54 15
+ 51 55
= 48 56
imp 57 19
all 58
imp 59 19
imp 60 19
all 61
imp 62 19
imp 40 63
imp 25 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71
all 72
all 73
all 74"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n9
v n6
v n10
* 77 5
v n11
* 79 1
+ 78 80
+ 76 81
+ 75 82
v n8
v n7
* 79 5
* 77 1
+ 86 87
+ 85 88
+ 84 89
= 83 90
bot
imp 91 92
all 93
imp 94 92
imp 95 92
all 96
hyp
v n3
v n12
* 100 1
+ 86 101
+ 99 102
+ 76 103
v n5
v n4
* 100 5
+ 107 80
+ 106 108
+ 105 109
= 104 110
imp 111 92
all 112
imp 113 92
imp 114 92
all 115
imp 116 92
* 77 76
* 75 105
+ 118 119
* 85 106
* 84 99
+ 121 122
+ 123 102
+ 120 124
* 75 76
* 77 105
+ 126 127
* 84 106
* 85 99
+ 129 130
+ 131 108
+ 128 132
= 125 133
imp 134 92
all 135
imp 136 92
imp 137 92
all 138
imp 139 92
imp 117 140
v n13
* 142 1
+ 107 143
+ 106 144
+ 85 145
* 142 5
+ 147 101
+ 105 148
+ 76 149
= 146 150
imp 151 92
all 152
imp 153 92
imp 154 92
all 155
imp 156 92
* 79 85
+ 158 118
* 84 105
* 75 106
+ 160 161
+ 162 144
+ 159 163
* 77 85
* 79 76
+ 165 166
+ 119 129
+ 168 148
+ 167 169
= 164 170
imp 171 92
all 172
imp 173 92
imp 174 92
all 175
imp 176 92
imp 157 177
* 100 84
+ 179 158
v n14
* 181 1
+ 147 182
+ 128 183
+ 180 184
* 79 84
* 100 85
+ 186 187
* 181 5
+ 189 143
+ 120 190
+ 188 191
= 185 192
imp 193 92
all 194
imp 195 92
imp 196 92
all 197
imp 198 92
* 142 75
+ 200 179
v n15
* 202 1
+ 189 203
+ 167 204
+ 201 205
* 100 75
* 142 84
+ 207 208
* 202 5
+ 210 182
+ 159 211
+ 209 212
= 206 213
imp 214 92
all 215
imp 216 92
imp 217 92
all 218
imp 219 92
* 105 99
+ 86 221
* 100 17
+ 222 223
* 76 106
+ 224 225
* 142 226
+ 227 182
+ 128 228
+ 180 229
* 181 226
+ 231 143
+ 120 232
+ 188 233
= 230 234
imp 235 92
all 236
imp 237 92
* 106 17
+ 87 239
+ 240 86
+ 241 221
spec 218 242 98
* 100 242
* 106 99
+ 78 245
+ 246 80
* 105 17
+ 247 248
* 142 249
+ 244 250
+ 162 251
+ 159 252
* 142 242
* 100 249
+ 254 255
+ 168 256
+ 167 257
= 253 258
spec 236 249 98
* 100 99
* 142 17
+ 261 262
+ 84 263
+ 79 264
* 265 105
* 142 99
+ 267 223
+ 75 268
+ 77 269
* 270 106
+ 266 271
* 146 79
* 150 77
+ 273 274
+ 272 275
* 270 105
* 265 106
+ 277 278
* 150 79
* 146 77
+ 280 281
+ 279 282
= 276 283
+ 253 283
+ 258 283
= 285 286
* 79 17
* 105 106
+ 288 289
+ 290 107
* 76 99
+ 291 292
* 181 293
+ 227 294
+ 128 295
+ 180 296
+ 297 1
* 142 293
+ 231 299
+ 120 300
+ 188 301
+ 302 1
= 298 303
= 297 302
imp 304 305
+ 223 225
+ 307 267
* 85 105
+ 308 309
* 181 310
* 76 105
+ 261 312
+ 313 262
+ 314 121
* 202 315
+ 311 316
+ 167 317
+ 201 318
+ 319 1
= 320 8
= 319 5
imp 321 322
all 323
spec 40 253 98
spec 324 258 325
spec 306 283 326
mp 287 327 98
intro 328
* 181 106
+ 330 267
+ 77 331
+ 79 332
* 333 76
* 142 106
* 181 99
+ 335 336
+ 75 337
+ 100 338
* 339 105
+ 334 340
* 181 17
+ 342 147
+ 76 343
+ 85 344
* 345 100
+ 262 189
+ 105 347
+ 84 348
* 349 79
+ 346 350
+ 341 351
+ 297 352
= 353 1
+ 258 276
+ 302 352
= 303 356
* 339 76
* 333 105
+ 358 359
* 349 100
* 345 79
+ 361 362
+ 360 363
= 1 364
refl 276
law 366
subst 365 276 283 98 367
refl 286
law 369
subst 357 283 276 368 370
* 77 100
* 1 372
* 77 142
* 1 374
* 79 100
* 1 376
* 79 142
* 1 378
* 5 372
* 5 374
* 5 376
* 5 378
* 106 100
* 17 384
* 106 142
* 17 386
* 105 100
* 17 388
* 105 142
* 17 390
* 99 384
* 99 386
* 99 388
* 99 390
* 106 84
* 106 75
* 106 77
* 106 79
* 105 84
* 105 75
* 105 77
* 105 79
* 76 77
* 76 79
* 85 77
* 85 79
+ 406 407
+ 405 408
+ 404 409
+ 403 410
+ 402 411
+ 401 412
+ 400 413
+ 399 414
+ 398 415
+ 397 416
+ 396 417
+ 395 418
+ 394 419
+ 393 420
+ 392 421
+ 391 422
+ 389 423
+ 387 424
+ 385 425
+ 383 426
+ 382 427
+ 381 428
+ 380 429
+ 379 430
+ 377 431
+ 375 432
+ 373 433
+ 302 364
= 1 435
= 435 1
+ 405 406
+ 401 438
+ 396 439
+ 395 440
+ 392 441
+ 389 442
+ 387 443
+ 383 444
+ 380 445
+ 377 446
+ 375 447
+ 404 407
+ 403 449
+ 402 450
+ 400 451
+ 399 452
+ 398 453
+ 397 454
+ 394 455
+ 393 456
+ 391 457
+ 385 458
+ 382 459
+ 381 460
+ 379 461
+ 373 462
+ 448 463
* 79 181
* 5 465
* 100 142
* 5 467
* 17 378
* 100 181
* 17 470
* 105 181
* 99 472
* 76 142
* 99 474
* 106 390
* 76 181
* 106 477
* 85 100
* 84 79
+ 479 480
+ 404 481
+ 401 482
+ 478 483
+ 476 484
+ 475 485
+ 473 486
+ 471 487
+ 469 488
+ 468 489
+ 466 490
* 5 470
* 17 465
* 17 467
* 99 477
* 106 472
* 106 474
* 76 75
* 76 100
* 84 100
+ 407 500
+ 499 501
+ 405 502
+ 498 503
+ 388 504
+ 403 505
+ 402 506
+ 497 507
+ 496 508
+ 495 509
+ 395 510
+ 494 511
+ 493 512
+ 492 513
+ 383 514
+ 491 515
= 516 1
+ 373 432
+ 375 518
+ 383 1
+ 466 520
+ 466 1
+ 383 522
= 521 523
* 100 202
* 17 525
+ 526 8
+ 526 1
+ 5 528
= 527 529
all 530
spec 34 375 98
spec 531 373 532
spec 524 432 533
+ 447 463
+ 375 535
+ 490 515
+ 466 537
= 538 522
= 537 1
+ 373 431
+ 377 541
+ 468 520
+ 468 1
+ 383 544
= 543 545
* 142 181
* 17 547
+ 548 8
+ 548 1
+ 5 550
= 549 551
all 552
spec 34 377 98
spec 553 373 554
spec 546 431 555
+ 446 463
+ 377 557
+ 489 515
+ 468 559
= 560 544
= 559 1
+ 379 429
+ 373 563
+ 380 564
+ 480 500
+ 479 566
+ 407 567
+ 499 568
+ 405 569
+ 404 570
+ 498 571
+ 388 572
+ 403 573
+ 402 574
+ 401 575
+ 478 576
+ 497 577
+ 496 578
+ 476 579
+ 495 580
+ 475 581
+ 473 582
+ 395 583
+ 471 584
+ 494 585
+ 493 586
+ 492 587
+ 383 588
+ 469 589
= 590 1
+ 380 563
+ 373 592
+ 469 588
+ 383 594
= 595 520
+ 492 1
+ 469 597
+ 469 1
+ 492 599
= 598 600
* 99 470
+ 602 8
+ 602 1
+ 5 604
= 603 605
all 606
spec 34 380 98
spec 607 379 608
spec 601 429 609
refl 593
law 611
subst 596 592 431 610 612
+ 469 520
+ 383 599
= 614 615
spec 607 373 608
spec 616 563 617
subst 591 593 541 613 618
+ 445 463
+ 380 620
+ 488 515
+ 469 622
= 623 599
= 622 1
+ 382 426
+ 381 626
+ 379 627
+ 373 628
+ 383 629
+ 494 584
+ 493 631
+ 492 632
+ 383 633
+ 471 634
= 635 1
+ 383 628
+ 373 637
+ 471 633
+ 383 639
= 640 520
= 639 1
+ 383 627
+ 379 643
+ 471 632
+ 492 645
= 646 597
= 645 1
+ 383 626
+ 381 649
+ 471 631
+ 493 651
+ 493 1
= 652 653
+ 494 1
+ 471 655
+ 471 1
+ 494 657
= 656 658
* 142 202
* 99 660
+ 661 8
+ 661 1
+ 5 663
= 662 664
all 665
spec 34 383 98
spec 666 382 667
spec 659 426 668
refl 650
law 670
subst 654 649 428 669 671
+ 471 653
+ 493 657
= 673 674
spec 666 381 667
spec 675 626 676
subst 648 650 429 672 677
refl 644
law 679
subst 647 643 429 678 680
+ 471 597
+ 492 657
= 682 683
spec 666 379 667
spec 684 627 685
subst 642 644 563 681 686
refl 638
law 688
subst 641 637 563 687 689
+ 471 520
+ 383 657
= 691 692
spec 666 373 667
spec 693 628 694
subst 636 638 564 690 695
+ 444 463
+ 383 697
+ 487 515
+ 471 699
= 700 657
= 699 1
+ 385 424
+ 382 703
+ 381 704
+ 379 705
+ 373 706
+ 387 707
+ 395 582
+ 494 709
+ 493 710
+ 492 711
+ 383 712
+ 473 713
= 714 1
+ 387 706
+ 373 716
+ 473 712
+ 383 718
= 719 520
= 718 1
+ 387 705
+ 379 722
+ 473 711
+ 492 724
= 725 597
= 724 1
+ 387 704
+ 381 728
+ 473 710
+ 493 730
= 731 653
= 730 1
+ 387 703
+ 382 734
+ 473 709
+ 494 736
= 737 655
+ 395 1
+ 473 739
+ 473 1
+ 395 741
= 740 742
* 76 202
* 106 744
+ 745 8
+ 745 1
+ 5 747
= 746 748
all 749
spec 34 387 98
spec 750 385 751
spec 743 424 752
refl 735
law 754
subst 738 734 426 753 755
+ 473 655
+ 494 741
= 757 758
spec 750 382 751
spec 759 703 760
subst 733 735 626 756 761
refl 729
law 763
subst 732 728 626 762 764
+ 473 653
+ 493 741
= 766 767
spec 750 381 751
spec 768 704 769
subst 727 729 627 765 770
refl 723
law 772
subst 726 722 627 771 773
+ 473 597
+ 492 741
= 775 776
spec 750 379 751
spec 777 705 778
subst 721 723 628 774 779
refl 717
law 781
subst 720 716 628 780 782
+ 473 520
+ 383 741
= 784 785
spec 750 373 751
spec 786 706 787
subst 715 717 629 783 788
+ 443 463
+ 387 790
+ 486 515
+ 473 792
= 793 741
= 792 1
+ 385 423
+ 382 796
+ 381 797
+ 379 798
+ 373 799
+ 389 800
+ 395 581
+ 494 802
+ 493 803
+ 492 804
+ 383 805
+ 475 806
= 807 1
+ 389 799
+ 373 809
+ 475 805
+ 383 811
= 812 520
= 811 1
+ 389 798
+ 379 815
+ 475 804
+ 492 817
= 818 597
= 817 1
+ 389 797
+ 381 821
+ 475 803
+ 493 823
= 824 653
= 823 1
+ 389 796
+ 382 827
+ 475 802
+ 494 829
= 830 655
+ 475 739
+ 475 1
+ 395 833
= 832 834
* 85 181
* 106 836
+ 837 8
+ 837 1
+ 5 839
= 838 840
all 841
spec 34 389 98
spec 842 385 843
spec 835 423 844
refl 828
law 846
subst 831 827 703 845 847
+ 475 655
+ 494 833
= 849 850
spec 842 382 843
spec 851 796 852
subst 826 828 704 848 853
refl 822
law 855
subst 825 821 704 854 856
+ 475 653
+ 493 833
= 858 859
spec 842 381 843
spec 860 797 861
subst 820 822 705 857 862
refl 816
law 864
subst 819 815 705 863 865
+ 475 597
+ 492 833
= 867 868
spec 842 379 843
spec 869 798 870
subst 814 816 706 866 871
refl 810
law 873
subst 813 809 706 872 874
+ 475 520
+ 383 833
= 876 877
spec 842 373 843
spec 878 799 879
subst 808 810 707 875 880
+ 442 463
+ 389 882
+ 485 515
+ 475 884
= 885 833
= 884 1
+ 391 421
+ 385 888
+ 382 889
+ 381 890
+ 379 891
+ 373 892
+ 392 893
+ 495 579
+ 395 895
+ 494 896
+ 493 897
+ 492 898
+ 383 899
+ 476 900
= 901 1
+ 392 892
+ 373 903
+ 476 899
+ 383 905
= 906 520
= 905 1
+ 392 891
+ 379 909
+ 476 898
+ 492 911
= 912 597
= 911 1
+ 392 890
+ 381 915
+ 476 897
+ 493 917
= 918 653
= 917 1
+ 392 889
+ 382 921
+ 476 896
+ 494 923
= 924 655
= 923 1
+ 392 888
+ 385 927
+ 476 895
+ 395 929
= 930 739
+ 495 1
+ 476 932
+ 476 1
+ 495 934
= 933 935
* 105 477
+ 937 8
+ 937 1
+ 5 939
= 938 940
all 941
spec 34 392 98
spec 942 391 943
spec 936 421 944
refl 928
law 946
subst 931 927 423 945 947
+ 476 739
+ 395 934
= 949 950
spec 942 385 943
spec 951 888 952
subst 926 928 796 948 953
refl 922
law 955
subst 925 921 796 954 956
+ 476 655
+ 494 934
= 958 959
spec 942 382 943
spec 960 889 961
subst 920 922 797 957 962
refl 916
law 964
subst 919 915 797 963 965
+ 476 653
+ 493 934
= 967 968
spec 942 381 943
spec 969 890 970
subst 914 916 798 966 971
refl 910
law 973
subst 913 909 798 972 974
+ 476 597
+ 492 934
= 976 977
spec 942 379 943
spec 978 891 979
subst 908 910 799 975 980
refl 904
law 982
subst 907 903 799 981 983
+ 476 520
+ 383 934
= 985 986
spec 942 373 943
spec 987 892 988
subst 902 904 800 984 989
+ 441 463
+ 392 991
+ 484 515
+ 476 993
= 994 934
= 993 1
+ 394 418
+ 393 997
+ 391 998
+ 385 999
+ 382 1000
+ 381 1001
+ 379 1002
+ 373 1003
+ 395 1004
+ 497 576
+ 496 1006
+ 495 1007
+ 395 1008
+ 494 1009
+ 493 1010
+ 492 1011
+ 383 1012
+ 478 1013
= 1014 1
+ 395 1003
+ 373 1016
+ 478 1012
+ 383 1018
= 1019 520
= 1018 1
+ 395 1002
+ 379 1022
+ 478 1011
+ 492 1024
= 1025 597
= 1024 1
+ 395 1001
+ 381 1028
+ 478 1010
+ 493 1030
= 1031 653
= 1030 1
+ 395 1000
+ 382 1034
+ 478 1009
+ 494 1036
= 1037 655
= 1036 1
+ 395 999
+ 385 1040
+ 478 1008
+ 395 1042
= 1043 739
= 1042 1
+ 395 998
+ 391 1046
+ 478 1007
+ 495 1048
= 1049 932
= 1048 1
+ 395 997
+ 393 1052
+ 478 1006
+ 496 1054
+ 496 1
= 1055 1056
+ 497 1
+ 478 1058
+ 478 1
+ 497 1060
= 1059 1061
* 85 202
* 105 1063
+ 1064 8
+ 1064 1
+ 5 1066
= 1065 1067
all 1068
spec 34 395 98
spec 1069 394 1070
spec 1062 418 1071
refl 1053
law 1073
subst 1057 1052 420 1072 1074
+ 478 1056
+ 496 1060
= 1076 1077
spec 1069 393 1070
spec 1078 997 1079
subst 1051 1053 421 1075 1080
refl 1047
law 1082
subst 1050 1046 421 1081 1083
+ 478 932
+ 495 1060
= 1085 1086
spec 1069 391 1070
spec 1087 998 1088
subst 1045 1047 888 1084 1089
refl 1041
law 1091
subst 1044 1040 888 1090 1092
+ 478 739
+ 395 1060
= 1094 1095
spec 1069 385 1070
spec 1096 999 1097
subst 1039 1041 889 1093 1098
refl 1035
law 1100
subst 1038 1034 889 1099 1101
+ 478 655
+ 494 1060
= 1103 1104
spec 1069 382 1070
spec 1105 1000 1106
subst 1033 1035 890 1102 1107
refl 1029
law 1109
subst 1032 1028 890 1108 1110
+ 478 653
+ 493 1060
= 1112 1113
spec 1069 381 1070
spec 1114 1001 1115
subst 1027 1029 891 1111 1116
refl 1023
law 1118
subst 1026 1022 891 1117 1119
+ 478 597
+ 492 1060
= 1121 1122
spec 1069 379 1070
spec 1123 1002 1124
subst 1021 1023 892 1120 1125
refl 1017
law 1127
subst 1020 1016 892 1126 1128
+ 478 520
+ 383 1060
= 1130 1131
spec 1069 373 1070
spec 1132 1003 1133
subst 1015 1017 893 1129 1134
+ 440 463
+ 395 1136
+ 483 515
+ 478 1138
= 1139 1060
= 1138 1
+ 394 417
+ 393 1142
+ 391 1143
+ 385 1144
+ 382 1145
+ 381 1146
+ 379 1147
+ 373 1148
+ 396 1149
+ 497 575
+ 496 1151
+ 495 1152
+ 395 1153
+ 494 1154
+ 493 1155
+ 492 1156
+ 383 1157
+ 401 1158
= 1159 1
+ 396 1148
+ 373 1161
+ 401 1157
+ 383 1163
= 1164 520
= 1163 1
+ 396 1147
+ 379 1167
+ 401 1156
+ 492 1169
= 1170 597
= 1169 1
+ 396 1146
+ 381 1173
+ 401 1155
+ 493 1175
= 1176 653
= 1175 1
+ 396 1145
+ 382 1179
+ 401 1154
+ 494 1181
= 1182 655
= 1181 1
+ 396 1144
+ 385 1185
+ 401 1153
+ 395 1187
= 1188 739
= 1187 1
+ 396 1143
+ 391 1191
+ 401 1152
+ 495 1193
= 1194 932
= 1193 1
+ 396 1142
+ 393 1197
+ 401 1151
+ 496 1199
= 1200 1056
+ 401 1058
+ 401 1
+ 497 1203
= 1202 1204
+ 404 8
+ 404 1
+ 5 1207
= 1206 1208
all 1209
spec 34 396 98
spec 1210 394 1211
spec 1205 417 1212
refl 1198
law 1214
subst 1201 1197 997 1213 1215
+ 401 1056
+ 496 1203
= 1217 1218
spec 1210 393 1211
spec 1219 1142 1220
subst 1196 1198 998 1216 1221
refl 1192
law 1223
subst 1195 1191 998 1222 1224
+ 401 932
+ 495 1203
= 1226 1227
spec 1210 391 1211
spec 1228 1143 1229
subst 1190 1192 999 1225 1230
refl 1186
law 1232
subst 1189 1185 999 1231 1233
+ 401 739
+ 395 1203
= 1235 1236
spec 1210 385 1211
spec 1237 1144 1238
subst 1184 1186 1000 1234 1239
refl 1180
law 1241
subst 1183 1179 1000 1240 1242
+ 401 655
+ 494 1203
= 1244 1245
spec 1210 382 1211
spec 1246 1145 1247
subst 1178 1180 1001 1243 1248
refl 1174
law 1250
subst 1177 1173 1001 1249 1251
+ 401 653
+ 493 1203
= 1253 1254
spec 1210 381 1211
spec 1255 1146 1256
subst 1172 1174 1002 1252 1257
refl 1168
law 1259
subst 1171 1167 1002 1258 1260
+ 401 597
+ 492 1203
= 1262 1263
spec 1210 379 1211
spec 1264 1147 1265
subst 1166 1168 1003 1261 1266
refl 1162
law 1268
subst 1165 1161 1003 1267 1269
+ 401 520
+ 383 1203
= 1271 1272
spec 1210 373 1211
spec 1273 1148 1274
subst 1160 1162 1004 1270 1275
+ 439 463
+ 396 1277
+ 482 515
+ 401 1279
= 1280 1203
= 1279 1
+ 400 412
+ 399 1283
+ 398 1284
+ 397 1285
+ 394 1286
+ 393 1287
+ 391 1288
+ 385 1289
+ 382 1290
+ 381 1291
+ 379 1292
+ 373 1293
+ 401 1294
+ 498 570
+ 388 1296
+ 403 1297
+ 402 1298
+ 497 1299
+ 496 1300
+ 495 1301
+ 395 1302
+ 494 1303
+ 493 1304
+ 492 1305
+ 383 1306
+ 404 1307
= 1308 1
+ 401 1293
+ 373 1310
+ 404 1306
+ 383 1312
= 1313 520
= 1312 1
+ 401 1292
+ 379 1316
+ 404 1305
+ 492 1318
= 1319 597
= 1318 1
+ 401 1291
+ 381 1322
+ 404 1304
+ 493 1324
= 1325 653
= 1324 1
+ 401 1290
+ 382 1328
+ 404 1303
+ 494 1330
= 1331 655
= 1330 1
+ 401 1289
+ 385 1334
+ 404 1302
+ 395 1336
= 1337 739
= 1336 1
+ 401 1288
+ 391 1340
+ 404 1301
+ 495 1342
= 1343 932
= 1342 1
+ 401 1287
+ 393 1346
+ 404 1300
+ 496 1348
= 1349 1056
= 1348 1
+ 401 1286
+ 394 1352
+ 404 1299
+ 497 1354
= 1355 1058
= 1354 1
+ 401 1285
+ 397 1358
+ 404 1298
+ 402 1360
+ 402 1
= 1361 1362
= 1360 1
+ 401 1284
+ 398 1365
+ 404 1297
+ 403 1367
+ 403 1
= 1368 1369
= 1367 1
+ 401 1283
+ 399 1372
+ 404 1296
+ 388 1374
+ 388 1
= 1375 1376
+ 498 1
+ 404 1378
+ 498 1207
= 1379 1380
+ 407 8
+ 407 1
+ 5 1383
= 1382 1384
all 1385
spec 34 401 98
spec 1386 400 1387
spec 1381 412 1388
refl 1373
law 1390
subst 1377 1372 414 1389 1391
+ 404 1376
+ 388 1207
= 1393 1394
spec 1386 399 1387
spec 1395 1283 1396
subst 1371 1373 415 1392 1397
refl 1366
law 1399
subst 1370 1365 415 1398 1400
+ 404 1369
+ 403 1207
= 1402 1403
spec 1386 398 1387
spec 1404 1284 1405
subst 1364 1366 416 1401 1406
refl 1359
law 1408
subst 1363 1358 416 1407 1409
+ 404 1362
+ 402 1207
= 1411 1412
spec 1386 397 1387
spec 1413 1285 1414
subst 1357 1359 417 1410 1415
refl 1353
law 1417
subst 1356 1352 417 1416 1418
+ 404 1058
+ 497 1207
= 1420 1421
spec 1386 394 1387
spec 1422 1286 1423
subst 1351 1353 1142 1419 1424
refl 1347
law 1426
subst 1350 1346 1142 1425 1427
+ 404 1056
+ 496 1207
= 1429 1430
spec 1386 393 1387
spec 1431 1287 1432
subst 1345 1347 1143 1428 1433
refl 1341
law 1435
subst 1344 1340 1143 1434 1436
+ 404 932
+ 495 1207
= 1438 1439
spec 1386 391 1387
spec 1440 1288 1441
subst 1339 1341 1144 1437 1442
refl 1335
law 1444
subst 1338 1334 1144 1443 1445
+ 404 739
+ 395 1207
= 1447 1448
spec 1386 385 1387
spec 1449 1289 1450
subst 1333 1335 1145 1446 1451
refl 1329
law 1453
subst 1332 1328 1145 1452 1454
+ 404 655
+ 494 1207
= 1456 1457
spec 1386 382 1387
spec 1458 1290 1459
subst 1327 1329 1146 1455 1460
refl 1323
law 1462
subst 1326 1322 1146 1461 1463
+ 404 653
+ 493 1207
= 1465 1466
spec 1386 381 1387
spec 1467 1291 1468
subst 1321 1323 1147 1464 1469
refl 1317
law 1471
subst 1320 1316 1147 1470 1472
+ 404 597
+ 492 1207
= 1474 1475
spec 1386 379 1387
spec 1476 1292 1477
subst 1315 1317 1148 1473 1478
refl 1311
law 1480
subst 1314 1310 1148 1479 1481
+ 404 520
+ 383 1207
= 1483 1484
spec 1386 373 1387
spec 1485 1293 1486
subst 1309 1311 1149 1482 1487
+ 438 463
+ 401 1489
+ 481 515
+ 404 1491
= 1492 1207
= 1491 1
+ 404 408
+ 403 1495
+ 402 1496
+ 400 1497
+ 399 1498
+ 398 1499
+ 397 1500
+ 394 1501
+ 393 1502
+ 391 1503
+ 385 1504
+ 382 1505
+ 381 1506
+ 379 1507
+ 373 1508
+ 405 1509
+ 407 566
+ 499 1511
+ 405 1512
+ 498 1513
+ 388 1514
+ 403 1515
+ 402 1516
+ 497 1517
+ 496 1518
+ 495 1519
+ 395 1520
+ 494 1521
+ 493 1522
+ 492 1523
+ 383 1524
+ 479 1525
= 1526 1
+ 405 1508
+ 373 1528
+ 479 1524
+ 383 1530
= 1531 520
= 1530 1
+ 405 1507
+ 379 1534
+ 479 1523
+ 492 1536
= 1537 597
= 1536 1
+ 405 1506
+ 381 1540
+ 479 1522
+ 493 1542
= 1543 653
= 1542 1
+ 405 1505
+ 382 1546
+ 479 1521
+ 494 1548
= 1549 655
= 1548 1
+ 405 1504
+ 385 1552
+ 479 1520
+ 395 1554
= 1555 739
= 1554 1
+ 405 1503
+ 391 1558
+ 479 1519
+ 495 1560
= 1561 932
= 1560 1
+ 405 1502
+ 393 1564
+ 479 1518
+ 496 1566
= 1567 1056
= 1566 1
+ 405 1501
+ 394 1570
+ 479 1517
+ 497 1572
= 1573 1058
= 1572 1
+ 405 1500
+ 397 1576
+ 479 1516
+ 402 1578
= 1579 1362
= 1578 1
+ 405 1499
+ 398 1582
+ 479 1515
+ 403 1584
= 1585 1369
= 1584 1
+ 405 1498
+ 399 1588
+ 479 1514
+ 388 1590
= 1591 1376
= 1590 1
+ 405 1497
+ 400 1594
+ 479 1513
+ 498 1596
= 1597 1378
= 1596 1
+ 405 1496
+ 402 1600
+ 479 1512
+ 405 1602
+ 405 1
= 1603 1604
= 1602 1
+ 405 1495
+ 403 1607
+ 479 1511
+ 499 1609
+ 499 1
= 1610 1611
+ 479 1383
+ 479 1
+ 407 1614
= 1613 1615
* 84 142
+ 1617 8
+ 1617 1
+ 5 1619
= 1618 1620
all 1621
spec 34 405 98
spec 1622 404 1623
spec 1616 408 1624
refl 1608
law 1626
subst 1612 1607 410 1625 1627
+ 479 1611
+ 499 1614
= 1629 1630
spec 1622 403 1623
spec 1631 1495 1632
subst 1606 1608 411 1628 1633
refl 1601
law 1635
subst 1605 1600 411 1634 1636
+ 479 1604
+ 405 1614
= 1638 1639
spec 1622 402 1623
spec 1640 1496 1641
subst 1599 1601 412 1637 1642
refl 1595
law 1644
subst 1598 1594 412 1643 1645
+ 479 1378
+ 498 1614
= 1647 1648
spec 1622 400 1623
spec 1649 1497 1650
subst 1593 1595 1283 1646 1651
refl 1589
law 1653
subst 1592 1588 1283 1652 1654
+ 479 1376
+ 388 1614
= 1656 1657
spec 1622 399 1623
spec 1658 1498 1659
subst 1587 1589 1284 1655 1660
refl 1583
law 1662
subst 1586 1582 1284 1661 1663
+ 479 1369
+ 403 1614
= 1665 1666
spec 1622 398 1623
spec 1667 1499 1668
subst 1581 1583 1285 1664 1669
refl 1577
law 1671
subst 1580 1576 1285 1670 1672
+ 479 1362
+ 402 1614
= 1674 1675
spec 1622 397 1623
spec 1676 1500 1677
subst 1575 1577 1286 1673 1678
refl 1571
law 1680
subst 1574 1570 1286 1679 1681
+ 479 1058
+ 497 1614
= 1683 1684
spec 1622 394 1623
spec 1685 1501 1686
subst 1569 1571 1287 1682 1687
refl 1565
law 1689
subst 1568 1564 1287 1688 1690
+ 479 1056
+ 496 1614
= 1692 1693
spec 1622 393 1623
spec 1694 1502 1695
subst 1563 1565 1288 1691 1696
refl 1559
law 1698
subst 1562 1558 1288 1697 1699
+ 479 932
+ 495 1614
= 1701 1702
spec 1622 391 1623
spec 1703 1503 1704
subst 1557 1559 1289 1700 1705
refl 1553
law 1707
subst 1556 1552 1289 1706 1708
+ 479 739
+ 395 1614
= 1710 1711
spec 1622 385 1623
spec 1712 1504 1713
subst 1551 1553 1290 1709 1714
refl 1547
law 1716
subst 1550 1546 1290 1715 1717
+ 479 655
+ 494 1614
= 1719 1720
spec 1622 382 1623
spec 1721 1505 1722
subst 1545 1547 1291 1718 1723
refl 1541
law 1725
subst 1544 1540 1291 1724 1726
+ 479 653
+ 493 1614
= 1728 1729
spec 1622 381 1623
spec 1730 1506 1731
subst 1539 1541 1292 1727 1732
refl 1535
law 1734
subst 1538 1534 1292 1733 1735
+ 479 597
+ 492 1614
= 1737 1738
spec 1622 379 1623
spec 1739 1507 1740
subst 1533 1535 1293 1736 1741
refl 1529
law 1743
subst 1532 1528 1293 1742 1744
+ 479 520
+ 383 1614
= 1746 1747
spec 1622 373 1623
spec 1748 1508 1749
subst 1527 1529 1294 1745 1750
+ 406 463
+ 405 1752
+ 480 515
+ 479 1754
= 1755 1614
= 1754 1
+ 406 462
+ 373 1758
+ 480 514
+ 383 1760
= 1761 520
= 1760 1
+ 406 461
+ 379 1764
+ 480 513
+ 492 1766
= 1767 597
= 1766 1
+ 406 460
+ 381 1770
+ 480 512
+ 493 1772
= 1773 653
= 1772 1
+ 406 459
+ 382 1776
+ 480 511
+ 494 1778
= 1779 655
= 1778 1
+ 406 458
+ 385 1782
+ 480 510
+ 395 1784
= 1785 739
= 1784 1
+ 406 457
+ 391 1788
+ 480 509
+ 495 1790
= 1791 932
= 1790 1
+ 406 456
+ 393 1794
+ 480 508
+ 496 1796
= 1797 1056
= 1796 1
+ 406 455
+ 394 1800
+ 480 507
+ 497 1802
= 1803 1058
= 1802 1
+ 406 454
+ 397 1806
+ 480 506
+ 402 1808
= 1809 1362
= 1808 1
+ 406 453
+ 398 1812
+ 480 505
+ 403 1814
= 1815 1369
= 1814 1
+ 406 452
+ 399 1818
+ 480 504
+ 388 1820
= 1821 1376
= 1820 1
+ 406 451
+ 400 1824
+ 480 503
+ 498 1826
= 1827 1378
= 1826 1
+ 406 450
+ 402 1830
+ 480 502
+ 405 1832
= 1833 1604
= 1832 1
+ 406 449
+ 403 1836
+ 480 501
+ 499 1838
= 1839 1611
+ 480 1383
+ 480 1
+ 407 1842
= 1841 1843
* 75 100
+ 1845 8
+ 1845 1
+ 5 1847
= 1846 1848
all 1849
spec 34 406 98
spec 1850 404 1851
spec 1844 407 1852
refl 1837
law 1854
subst 1840 1836 1495 1853 1855
+ 480 1611
+ 499 1842
= 1857 1858
spec 1850 403 1851
spec 1859 449 1860
subst 1835 1837 1496 1856 1861
refl 1831
law 1863
subst 1834 1830 1496 1862 1864
+ 480 1604
+ 405 1842
= 1866 1867
spec 1850 402 1851
spec 1868 450 1869
subst 1829 1831 1497 1865 1870
refl 1825
law 1872
subst 1828 1824 1497 1871 1873
+ 480 1378
+ 498 1842
= 1875 1876
spec 1850 400 1851
spec 1877 451 1878
subst 1823 1825 1498 1874 1879
refl 1819
law 1881
subst 1822 1818 1498 1880 1882
+ 480 1376
+ 388 1842
= 1884 1885
spec 1850 399 1851
spec 1886 452 1887
subst 1817 1819 1499 1883 1888
refl 1813
law 1890
subst 1816 1812 1499 1889 1891
+ 480 1369
+ 403 1842
= 1893 1894
spec 1850 398 1851
spec 1895 453 1896
subst 1811 1813 1500 1892 1897
refl 1807
law 1899
subst 1810 1806 1500 1898 1900
+ 480 1362
+ 402 1842
= 1902 1903
spec 1850 397 1851
spec 1904 454 1905
subst 1805 1807 1501 1901 1906
refl 1801
law 1908
subst 1804 1800 1501 1907 1909
+ 480 1058
+ 497 1842
= 1911 1912
spec 1850 394 1851
spec 1913 455 1914
subst 1799 1801 1502 1910 1915
refl 1795
law 1917
subst 1798 1794 1502 1916 1918
+ 480 1056
+ 496 1842
= 1920 1921
spec 1850 393 1851
spec 1922 456 1923
subst 1793 1795 1503 1919 1924
refl 1789
law 1926
subst 1792 1788 1503 1925 1927
+ 480 932
+ 495 1842
= 1929 1930
spec 1850 391 1851
spec 1931 457 1932
subst 1787 1789 1504 1928 1933
refl 1783
law 1935
subst 1786 1782 1504 1934 1936
+ 480 739
+ 395 1842
= 1938 1939
spec 1850 385 1851
spec 1940 458 1941
subst 1781 1783 1505 1937 1942
refl 1777
law 1944
subst 1780 1776 1505 1943 1945
+ 480 655
+ 494 1842
= 1947 1948
spec 1850 382 1851
spec 1949 459 1950
subst 1775 1777 1506 1946 1951
refl 1771
law 1953
subst 1774 1770 1506 1952 1954
+ 480 653
+ 493 1842
= 1956 1957
spec 1850 381 1851
spec 1958 460 1959
subst 1769 1771 1507 1955 1960
refl 1765
law 1962
subst 1768 1764 1507 1961 1963
+ 480 597
+ 492 1842
= 1965 1966
spec 1850 379 1851
spec 1967 461 1968
subst 1763 1765 1508 1964 1969
refl 1759
law 1971
subst 1762 1758 1508 1970 1972
+ 480 520
+ 383 1842
= 1974 1975
spec 1850 373 1851
spec 1976 462 1977
subst 1757 1759 1509 1973 1978
refl 1753
law 1980
subst 1756 1752 1509 1979 1981
+ 481 1
+ 479 1842
= 1983 1984
+ 1617 5
+ 1986 1
= 1987 1618
all 1988
spec 23 405 98
spec 1989 406 1990
spec 1985 463 1991
subst 1494 1753 1510 1982 1992
subst 1494 1510 1294 1751 1993
refl 1490
law 1995
subst 1493 1489 1294 1994 1996
+ 482 1
+ 404 1983
= 1998 1999
+ 407 5
+ 2001 1
= 2002 1382
all 2003
spec 23 401 98
spec 2004 438 2005
spec 2000 463 2006
subst 1282 1490 1295 1997 2007
subst 1282 1295 1149 1488 2008
refl 1278
law 2010
subst 1281 1277 1149 2009 2011
+ 483 1
+ 401 1998
= 2013 2014
+ 404 5
+ 2016 1
= 2017 1206
all 2018
spec 23 396 98
spec 2019 439 2020
spec 2015 463 2021
subst 1141 1278 1150 2012 2022
subst 1141 1150 1004 1276 2023
refl 1137
law 2025
subst 1140 1136 1004 2024 2026
+ 484 1
+ 478 2013
= 2028 2029
+ 1064 5
+ 2031 1
= 2032 1065
all 2033
spec 23 395 98
spec 2034 440 2035
spec 2030 463 2036
subst 996 1137 1005 2027 2037
subst 996 1005 893 1135 2038
refl 992
law 2040
subst 995 991 893 2039 2041
+ 485 1
+ 476 2028
= 2043 2044
+ 937 5
+ 2046 1
= 2047 938
all 2048
spec 23 392 98
spec 2049 441 2050
spec 2045 463 2051
subst 887 992 894 2042 2052
subst 887 894 800 990 2053
refl 883
law 2055
subst 886 882 800 2054 2056
+ 486 1
+ 475 2043
= 2058 2059
+ 837 5
+ 2061 1
= 2062 838
all 2063
spec 23 389 98
spec 2064 442 2065
spec 2060 463 2066
subst 795 883 801 2057 2067
subst 795 801 707 881 2068
refl 791
law 2070
subst 794 790 707 2069 2071
+ 487 1
+ 473 2058
= 2073 2074
+ 745 5
+ 2076 1
= 2077 746
all 2078
spec 23 387 98
spec 2079 443 2080
spec 2075 463 2081
subst 702 791 708 2072 2082
subst 702 708 629 789 2083
refl 698
law 2085
subst 701 697 629 2084 2086
+ 488 1
+ 471 2073
= 2088 2089
+ 661 5
+ 2091 1
= 2092 662
all 2093
spec 23 383 98
spec 2094 444 2095
spec 2090 463 2096
subst 625 698 630 2087 2097
subst 625 630 564 696 2098
refl 621
law 2100
subst 624 620 564 2099 2101
+ 489 1
+ 469 2088
= 2103 2104
+ 602 5
+ 2106 1
= 2107 603
all 2108
spec 23 380 98
spec 2109 445 2110
spec 2105 463 2111
subst 562 621 565 2102 2112
subst 562 565 541 619 2113
refl 558
law 2115
subst 561 557 541 2114 2116
+ 490 1
+ 468 2103
= 2118 2119
+ 548 5
+ 2121 1
= 2122 549
all 2123
spec 23 377 98
spec 2124 446 2125
spec 2120 463 2126
subst 540 558 542 2117 2127
subst 540 542 518 556 2128
refl 536
law 2130
subst 539 535 518 2129 2131
+ 491 1
+ 466 2118
= 2133 2134
+ 526 5
+ 2136 1
= 2137 527
all 2138
spec 23 375 98
spec 2139 447 2140
spec 2135 463 2141
subst 517 536 519 2132 2142
subst 517 519 434 534 2143
+ 448 276
+ 491 364
= 2146 2133
= 364 1
+ 400 403
+ 398 2149
+ 397 2150
+ 394 2151
+ 393 2152
+ 391 2153
+ 385 2154
+ 402 449
+ 399 2156
+ 382 2157
+ 381 2158
+ 379 2159
+ 373 2160
+ 2155 2161
+ 498 499
+ 403 2163
+ 402 2164
+ 497 2165
+ 496 2166
+ 495 2167
+ 395 2168
+ 405 501
+ 388 2170
+ 494 2171
+ 493 2172
+ 492 2173
+ 383 2174
+ 2169 2175
= 2176 1
+ 382 458
+ 381 2178
+ 379 2179
+ 373 2180
+ 385 2181
+ 494 510
+ 493 2183
+ 492 2184
+ 383 2185
+ 395 2186
= 2187 1
+ 385 2180
+ 373 2189
+ 395 2185
+ 383 2191
= 2192 520
= 2191 1
+ 385 2179
+ 379 2195
+ 395 2184
+ 492 2197
= 2198 597
= 2197 1
+ 385 2178
+ 381 2201
+ 395 2183
+ 493 2203
= 2204 653
+ 395 655
+ 494 739
= 2206 2207
+ 478 8
+ 5 1060
= 2209 2210
all 2211
spec 34 385 98
spec 2212 382 2213
spec 2208 458 2214
refl 2202
law 2216
subst 2205 2201 460 2215 2217
+ 395 653
+ 493 739
= 2219 2220
spec 2212 381 2213
spec 2221 2178 2222
subst 2200 2202 461 2218 2223
refl 2196
law 2225
subst 2199 2195 461 2224 2226
+ 395 597
+ 492 739
= 2228 2229
spec 2212 379 2213
spec 2230 2179 2231
subst 2194 2196 462 2227 2232
refl 2190
law 2234
subst 2193 2189 462 2233 2235
+ 395 520
+ 383 739
= 2237 2238
spec 2212 373 2213
spec 2239 2180 2240
subst 2188 2190 463 2236 2241
+ 2154 2161
+ 385 2243
+ 2168 2175
+ 395 2245
= 2246 739
= 2245 1
+ 382 457
+ 381 2249
+ 379 2250
+ 373 2251
+ 391 2252
+ 494 509
+ 493 2254
+ 492 2255
+ 383 2256
+ 495 2257
= 2258 1
+ 391 2251
+ 373 2260
+ 495 2256
+ 383 2262
= 2263 520
= 2262 1
+ 391 2250
+ 379 2266
+ 495 2255
+ 492 2268
= 2269 597
= 2268 1
+ 391 2249
+ 381 2272
+ 495 2254
+ 493 2274
= 2275 653
+ 495 655
+ 494 932
= 2277 2278
* 106 1063
+ 2280 8
+ 2280 1
+ 5 2282
= 2281 2283
all 2284
spec 34 391 98
spec 2285 382 2286
spec 2279 457 2287
refl 2273
law 2289
subst 2276 2272 2178 2288 2290
+ 495 653
+ 493 932
= 2292 2293
spec 2285 381 2286
spec 2294 2249 2295
subst 2271 2273 2179 2291 2296
refl 2267
law 2298
subst 2270 2266 2179 2297 2299
+ 495 597
+ 492 932
= 2301 2302
spec 2285 379 2286
spec 2303 2250 2304
subst 2265 2267 2180 2300 2305
refl 2261
law 2307
subst 2264 2260 2180 2306 2308
+ 495 520
+ 383 932
= 2310 2311
spec 2285 373 2286
spec 2312 2251 2313
subst 2259 2261 2181 2309 2314
+ 2153 2161
+ 391 2316
+ 2167 2175
+ 495 2318
= 2319 932
= 2318 1
+ 382 456
+ 381 2322
+ 379 2323
+ 373 2324
+ 393 2325
+ 494 508
+ 493 2327
+ 492 2328
+ 383 2329
+ 496 2330
= 2331 1
+ 393 2324
+ 373 2333
+ 496 2329
+ 383 2335
= 2336 520
= 2335 1
+ 393 2323
+ 379 2339
+ 496 2328
+ 492 2341
= 2342 597
= 2341 1
+ 393 2322
+ 381 2345
+ 496 2327
+ 493 2347
= 2348 653
+ 496 655
+ 494 1056
= 2350 2351
* 105 744
+ 2353 8
+ 2353 1
+ 5 2355
= 2354 2356
all 2357
spec 34 393 98
spec 2358 382 2359
spec 2352 456 2360
refl 2346
law 2362
subst 2349 2345 2249 2361 2363
+ 496 653
+ 493 1056
= 2365 2366
spec 2358 381 2359
spec 2367 2322 2368
subst 2344 2346 2250 2364 2369
refl 2340
law 2371
subst 2343 2339 2250 2370 2372
+ 496 597
+ 492 1056
= 2374 2375
spec 2358 379 2359
spec 2376 2323 2377
subst 2338 2340 2251 2373 2378
refl 2334
law 2380
subst 2337 2333 2251 2379 2381
+ 496 520
+ 383 1056
= 2383 2384
spec 2358 373 2359
spec 2385 2324 2386
subst 2332 2334 2252 2382 2387
+ 2152 2161
+ 393 2389
+ 2166 2175
+ 496 2391
= 2392 1056
= 2391 1
+ 382 455
+ 381 2395
+ 379 2396
+ 373 2397
+ 394 2398
+ 494 507
+ 493 2400
+ 492 2401
+ 383 2402
+ 497 2403
= 2404 1
+ 394 2397
+ 373 2406
+ 497 2402
+ 383 2408
= 2409 520
= 2408 1
+ 394 2396
+ 379 2412
+ 497 2401
+ 492 2414
= 2415 597
= 2414 1
+ 394 2395
+ 381 2418
+ 497 2400
+ 493 2420
= 2421 653
+ 497 655
+ 494 1058
= 2423 2424
* 105 836
+ 2426 8
+ 2426 1
+ 5 2428
= 2427 2429
all 2430
spec 34 394 98
spec 2431 382 2432
spec 2425 455 2433
refl 2419
law 2435
subst 2422 2418 2322 2434 2436
+ 497 653
+ 493 1058
= 2438 2439
spec 2431 381 2432
spec 2440 2395 2441
subst 2417 2419 2323 2437 2442
refl 2413
law 2444
subst 2416 2412 2323 2443 2445
+ 497 597
+ 492 1058
= 2447 2448
spec 2431 379 2432
spec 2449 2396 2450
subst 2411 2413 2324 2446 2451
refl 2407
law 2453
subst 2410 2406 2324 2452 2454
+ 497 520
+ 383 1058
= 2456 2457
spec 2431 373 2432
spec 2458 2397 2459
subst 2405 2407 2325 2455 2460
+ 2151 2161
+ 394 2462
+ 2165 2175
+ 497 2464
= 2465 1058
= 2464 1
+ 382 454
+ 381 2468
+ 379 2469
+ 373 2470
+ 397 2471
+ 494 506
+ 493 2473
+ 492 2474
+ 383 2475
+ 402 2476
= 2477 1
+ 397 2470
+ 373 2479
+ 402 2475
+ 383 2481
= 2482 520
= 2481 1
+ 397 2469
+ 379 2485
+ 402 2474
+ 492 2487
= 2488 597
= 2487 1
+ 397 2468
+ 381 2491
+ 402 2473
+ 493 2493
= 2494 653
+ 402 655
+ 494 1362
= 2496 2497
+ 405 8
+ 5 1604
= 2499 2500
all 2501
spec 34 397 98
spec 2502 382 2503
spec 2498 454 2504
refl 2492
law 2506
subst 2495 2491 2395 2505 2507
+ 402 653
+ 493 1362
= 2509 2510
spec 2502 381 2503
spec 2511 2468 2512
subst 2490 2492 2396 2508 2513
refl 2486
law 2515
subst 2489 2485 2396 2514 2516
+ 402 597
+ 492 1362
= 2518 2519
spec 2502 379 2503
spec 2520 2469 2521
subst 2484 2486 2397 2517 2522
refl 2480
law 2524
subst 2483 2479 2397 2523 2525
+ 402 520
+ 383 1362
= 2527 2528
spec 2502 373 2503
spec 2529 2470 2530
subst 2478 2480 2398 2526 2531
+ 2150 2161
+ 397 2533
+ 2164 2175
+ 402 2535
= 2536 1362
= 2535 1
+ 382 453
+ 381 2539
+ 379 2540
+ 373 2541
+ 398 2542
+ 494 505
+ 493 2544
+ 492 2545
+ 383 2546
+ 403 2547
= 2548 1
+ 398 2541
+ 373 2550
+ 403 2546
+ 383 2552
= 2553 520
= 2552 1
+ 398 2540
+ 379 2556
+ 403 2545
+ 492 2558
= 2559 597
= 2558 1
+ 398 2539
+ 381 2562
+ 403 2544
+ 493 2564
= 2565 653
+ 403 655
+ 494 1369
= 2567 2568
+ 499 8
+ 5 1611
= 2570 2571
all 2572
spec 34 398 98
spec 2573 382 2574
spec 2569 453 2575
refl 2563
law 2577
subst 2566 2562 2468 2576 2578
+ 403 653
+ 493 1369
= 2580 2581
spec 2573 381 2574
spec 2582 2539 2583
subst 2561 2563 2469 2579 2584
refl 2557
law 2586
subst 2560 2556 2469 2585 2587
+ 403 597
+ 492 1369
= 2589 2590
spec 2573 379 2574
spec 2591 2540 2592
subst 2555 2557 2470 2588 2593
refl 2551
law 2595
subst 2554 2550 2470 2594 2596
+ 403 520
+ 383 1369
= 2598 2599
spec 2573 373 2574
spec 2600 2541 2601
subst 2549 2551 2471 2597 2602
+ 2149 2161
+ 398 2604
+ 2163 2175
+ 403 2606
= 2607 1369
= 2606 1
+ 399 451
+ 382 2610
+ 381 2611
+ 379 2612
+ 373 2613
+ 400 2614
+ 388 503
+ 494 2616
+ 493 2617
+ 492 2618
+ 383 2619
+ 498 2620
= 2621 1
+ 400 2613
+ 373 2623
+ 498 2619
+ 383 2625
= 2626 520
= 2625 1
+ 400 2612
+ 379 2629
+ 498 2618
+ 492 2631
= 2632 597
= 2631 1
+ 400 2611
+ 381 2635
+ 498 2617
+ 493 2637
= 2638 653
= 2637 1
+ 400 2610
+ 382 2641
+ 498 2616
+ 494 2643
= 2644 655
+ 498 1376
+ 388 1378
= 2646 2647
+ 406 8
+ 406 1
+ 5 2650
= 2649 2651
all 2652
spec 34 400 98
spec 2653 399 2654
spec 2648 451 2655
refl 2642
law 2657
subst 2645 2641 453 2656 2658
+ 498 655
+ 494 1378
= 2660 2661
spec 2653 382 2654
spec 2662 2610 2663
subst 2640 2642 2539 2659 2664
refl 2636
law 2666
subst 2639 2635 2539 2665 2667
+ 498 653
+ 493 1378
= 2669 2670
spec 2653 381 2654
spec 2671 2611 2672
subst 2634 2636 2540 2668 2673
refl 2630
law 2675
subst 2633 2629 2540 2674 2676
+ 498 597
+ 492 1378
= 2678 2679
spec 2653 379 2654
spec 2680 2612 2681
subst 2628 2630 2541 2677 2682
refl 2624
law 2684
subst 2627 2623 2541 2683 2685
+ 498 520
+ 383 1378
= 2687 2688
spec 2653 373 2654
spec 2689 2613 2690
subst 2622 2624 2542 2686 2691
+ 403 2161
+ 400 2693
+ 499 2175
+ 498 2695
= 2696 1378
= 2695 1
+ 403 2160
+ 373 2699
+ 499 2174
+ 383 2701
= 2702 520
= 2701 1
+ 403 2159
+ 379 2705
+ 499 2173
+ 492 2707
= 2708 597
= 2707 1
+ 403 2158
+ 381 2711
+ 499 2172
+ 493 2713
= 2714 653
= 2713 1
+ 403 2157
+ 382 2717
+ 499 2171
+ 494 2719
= 2720 655
= 2719 1
+ 403 2156
+ 399 2723
+ 499 2170
+ 388 2725
= 2726 1376
+ 499 1604
+ 405 1611
= 2728 2729
* 85 142
+ 2731 8
+ 2731 1
+ 5 2733
= 2732 2734
all 2735
spec 34 403 98
spec 2736 402 2737
spec 2730 449 2738
refl 2724
law 2740
subst 2727 2723 451 2739 2741
+ 499 1376
+ 388 1611
= 2743 2744
spec 2736 399 2737
spec 2745 2156 2746
subst 2722 2724 2610 2742 2747
refl 2718
law 2749
subst 2721 2717 2610 2748 2750
+ 499 655
+ 494 1611
= 2752 2753
spec 2736 382 2737
spec 2754 2157 2755
subst 2716 2718 2611 2751 2756
refl 2712
law 2758
subst 2715 2711 2611 2757 2759
+ 499 653
+ 493 1611
= 2761 2762
spec 2736 381 2737
spec 2763 2158 2764
subst 2710 2712 2612 2760 2765
refl 2706
law 2767
subst 2709 2705 2612 2766 2768
+ 499 597
+ 492 1611
= 2770 2771
spec 2736 379 2737
spec 2772 2159 2773
subst 2704 2706 2613 2769 2774
refl 2700
law 2776
subst 2703 2699 2613 2775 2777
+ 499 520
+ 383 1611
= 2779 2780
spec 2736 373 2737
spec 2781 2160 2782
subst 2698 2700 2614 2778 2783
refl 2694
law 2785
subst 2697 2693 2614 2784 2786
+ 2163 1
+ 498 1611
= 2788 2789
+ 406 5
+ 2791 1
= 2792 2649
all 2793
spec 23 400 98
spec 2794 403 2795
spec 2790 2161 2796
subst 2609 2694 2615 2787 2797
subst 2609 2615 2542 2692 2798
refl 2605
law 2800
subst 2608 2604 2542 2799 2801
+ 2164 1
+ 403 2788
= 2803 2804
+ 499 5
+ 2806 1
= 2807 2570
all 2808
spec 23 398 98
spec 2809 2149 2810
spec 2805 2161 2811
subst 2538 2605 2543 2802 2812
subst 2538 2543 2471 2603 2813
refl 2534
law 2815
subst 2537 2533 2471 2814 2816
+ 2165 1
+ 402 2803
= 2818 2819
+ 405 5
+ 2821 1
= 2822 2499
all 2823
spec 23 397 98
spec 2824 2150 2825
spec 2820 2161 2826
subst 2467 2534 2472 2817 2827
subst 2467 2472 2398 2532 2828
refl 2463
law 2830
subst 2466 2462 2398 2829 2831
+ 2166 1
+ 497 2818
= 2833 2834
+ 2426 5
+ 2836 1
= 2837 2427
all 2838
spec 23 394 98
spec 2839 2151 2840
spec 2835 2161 2841
subst 2394 2463 2399 2832 2842
subst 2394 2399 2325 2461 2843
refl 2390
law 2845
subst 2393 2389 2325 2844 2846
+ 2167 1
+ 496 2833
= 2848 2849
+ 2353 5
+ 2851 1
= 2852 2354
all 2853
spec 23 393 98
spec 2854 2152 2855
spec 2850 2161 2856
subst 2321 2390 2326 2847 2857
subst 2321 2326 2252 2388 2858
refl 2317
law 2860
subst 2320 2316 2252 2859 2861
+ 2168 1
+ 495 2848
= 2863 2864
+ 2280 5
+ 2866 1
= 2867 2281
all 2868
spec 23 391 98
spec 2869 2153 2870
spec 2865 2161 2871
subst 2248 2317 2253 2862 2872
subst 2248 2253 2181 2315 2873
refl 2244
law 2875
subst 2247 2243 2181 2874 2876
+ 2169 1
+ 395 2863
= 2878 2879
+ 478 5
+ 2881 1
= 2882 2209
all 2883
spec 23 385 98
spec 2884 2154 2885
spec 2880 2161 2886
subst 2177 2244 2182 2877 2887
subst 2177 2182 463 2242 2888
+ 2155 275
+ 2169 363
= 2891 2878
= 363 1
+ 399 407
+ 382 2894
+ 379 2895
+ 402 404
+ 381 2897
+ 373 2898
+ 2896 2899
+ 388 500
+ 494 2901
+ 492 2902
+ 405 407
+ 493 2904
+ 383 2905
+ 2903 2906
= 2907 1
+ 373 2159
+ 379 2909
+ 492 520
+ 383 597
= 2911 2912
* 17 660
+ 2914 8
+ 2914 1
+ 5 2916
= 2915 2917
all 2918
spec 34 379 98
spec 2919 373 2920
spec 2913 2159 2921
+ 2895 2899
+ 379 2923
+ 2902 2906
+ 492 2925
= 2926 597
= 2925 1
+ 381 2157
+ 373 2929
+ 382 2930
+ 493 2171
+ 383 2932
+ 494 2933
= 2934 1
+ 382 2929
+ 373 2936
+ 494 2932
+ 383 2938
= 2939 520
+ 494 653
+ 493 655
= 2941 2942
* 99 547
+ 2944 8
+ 2944 1
+ 5 2946
= 2945 2947
all 2948
spec 34 382 98
spec 2949 381 2950
spec 2943 2157 2951
refl 2937
law 2953
subst 2940 2936 2159 2952 2954
+ 494 520
+ 383 655
= 2956 2957
spec 2949 373 2950
spec 2958 2929 2959
subst 2935 2937 2909 2955 2960
+ 2894 2899
+ 382 2962
+ 2901 2906
+ 494 2964
= 2965 655
= 2964 1
+ 381 2156
+ 373 2968
+ 399 2969
+ 493 2170
+ 383 2971
+ 388 2972
= 2973 1
+ 399 2968
+ 373 2975
+ 388 2971
+ 383 2977
= 2978 520
+ 388 653
+ 493 1376
= 2980 2981
+ 474 8
+ 474 1
+ 5 2984
= 2983 2985
all 2986
spec 34 399 98
spec 2987 381 2988
spec 2982 2156 2989
refl 2976
law 2991
subst 2979 2975 2929 2990 2992
+ 388 520
+ 383 1376
= 2994 2995
spec 2987 373 2988
spec 2996 2968 2997
subst 2974 2976 2930 2993 2998
+ 407 2899
+ 399 3000
+ 500 2906
+ 388 3002
= 3003 1376
= 3002 1
+ 407 2898
+ 373 3006
+ 500 2905
+ 383 3008
= 3009 520
= 3008 1
+ 407 2897
+ 381 3012
+ 500 2904
+ 493 3014
= 3015 653
= 3014 1
+ 407 404
+ 402 3018
+ 500 407
+ 405 3020
= 3021 1604
+ 500 1
+ 1 500
= 3023 3024
spec 15 407 98
spec 3025 404 3026
refl 3019
law 3028
subst 3022 3018 449 3027 3029
+ 500 1604
+ 405 3023
= 3031 3032
* 75 142
+ 3034 8
+ 3034 1
+ 5 3036
= 3035 3037
all 3038
spec 34 407 98
spec 3039 402 3040
spec 3033 404 3041
subst 3017 3019 2156 3030 3042
refl 3013
law 3044
subst 3016 3012 2156 3043 3045
+ 500 653
+ 493 3023
= 3047 3048
spec 3039 381 3040
spec 3049 2897 3050
subst 3011 3013 2968 3046 3051
refl 3007
law 3053
subst 3010 3006 2968 3052 3054
+ 500 520
+ 383 3023
= 3056 3057
spec 3039 373 3040
spec 3058 2898 3059
subst 3005 3007 2969 3055 3060
refl 3001
law 3062
subst 3004 3000 2969 3061 3063
+ 2901 1
+ 388 3023
= 3065 3066
+ 474 5
+ 3068 1
= 3069 2983
all 3070
spec 23 399 98
spec 3071 407 3072
spec 3067 2899 3073
subst 2967 3001 2970 3064 3074
subst 2967 2970 2930 2999 3075
refl 2963
law 3077
subst 2966 2962 2930 3076 3078
+ 2902 1
+ 494 3065
= 3080 3081
+ 2944 5
+ 3083 1
= 3084 2945
all 3085
spec 23 382 98
spec 3086 2894 3087
spec 3082 2899 3088
subst 2928 2963 2931 3079 3089
subst 2928 2931 2909 2961 3090
refl 2924
law 3092
subst 2927 2923 2909 3091 3093
+ 2903 1
+ 492 3080
= 3095 3096
+ 2914 5
+ 3098 1
= 3099 2915
all 3100
spec 23 379 98
spec 3101 2895 3102
spec 3097 2899 3103
subst 2908 2924 2910 3094 3104
subst 2908 2910 2161 2922 3105
+ 2896 274
+ 2903 362
= 3108 3095
= 362 1
* 1 100
* 5 142
+ 105 76
+ 3112 3113
+ 3111 3114
* 3115 77
* 17 181
+ 76 85
+ 3117 3118
+ 3112 3119
* 3120 79
= 3121 1
* 3111 77
* 3114 77
+ 3123 3124
* 3112 79
* 3119 79
+ 3126 3127
= 3128 1
+ 373 3124
+ 383 3127
= 3131 520
= 3127 1
* 3112 77
* 3113 77
+ 3134 3135
* 3117 79
* 3118 79
+ 3137 3138
= 3139 1
+ 381 3135
+ 493 3138
= 3142 653
* 3118 1
* 76 1
* 85 1
+ 3145 3146
= 3144 3147
+ 85 5
* 3149 1
+ 3146 46
= 3150 3151
all 3152
spec 67 105 98
spec 3153 76 3154
spec 3148 77 3155
refl 3141
law 3157
subst 3143 3135 2897 3156 3158
+ 1 3138
= 3139 3160
= 3137 1
* 142 77
* 5 3163
* 181 79
* 17 3165
= 3166 57
* 1 181
= 182 3168
spec 53 142 98
spec 3169 77 3170
refl 3164
law 3172
subst 3167 3163 374 3171 3173
* 3117 1
* 17 182
= 3175 3176
* 99 5
* 3178 1
* 99 46
= 3179 3180
all 3181
spec 73 5 98
spec 3182 142 3183
spec 3177 77 3184
subst 3162 3164 381 3174 3185
refl 3136
law 3187
subst 3161 3134 381 3186 3188
subst 3140 3141 2898 3159 3189
* 3119 1
+ 3175 3144
= 3191 3192
* 99 202
+ 3194 5
* 3195 1
* 3194 1
+ 3197 46
= 3196 3198
all 3199
spec 67 3112 98
spec 3200 3113 3201
spec 3193 77 3202
subst 3133 3136 2898 3190 3203
refl 3130
law 3205
subst 3132 3124 2898 3204 3206
+ 1 3127
= 3128 3208
= 3126 1
* 100 77
* 1 3211
* 142 79
* 5 3213
= 3214 46
* 1 142
= 143 3216
spec 53 100 98
spec 3217 77 3218
refl 3212
law 3220
subst 3215 3211 372 3219 3221
* 3112 1
* 5 143
= 3223 3224
spec 73 1 98
spec 72 100 3226
spec 3225 77 3227
subst 3210 3212 373 3222 3228
refl 3125
law 3230
subst 3209 3123 373 3229 3231
subst 3129 3130 2899 3207 3232
* 3120 1
+ 3223 3191
= 3234 3235
+ 3117 5
* 3237 1
+ 3175 46
= 3238 3239
all 3240
spec 67 3111 98
spec 3241 3114 3242
spec 3236 77 3243
subst 3122 3125 2899 3233 3244
* 1 79
= 362 3246
= 345 1
+ 3112 105
+ 3111 3249
+ 76 3250
+ 3117 76
+ 3112 3252
+ 85 3253
= 3254 1
+ 76 3249
+ 3111 3256
+ 85 3252
+ 3112 3258
+ 3112 1
= 3259 3260
= 3258 1
+ 76 105
+ 3112 3263
+ 85 76
+ 3117 3265
+ 3117 1
= 3266 3267
+ 85 1
+ 1 85
= 3269 3270
spec 15 76 98
spec 3271 105 3272
refl 3264
law 3274
subst 3268 3263 3113 3273 3275
+ 85 3267
+ 3117 3269
= 3277 3278
+ 84 8
+ 84 1
+ 5 3281
= 3280 3282
all 3283
spec 34 76 98
spec 3284 3112 3285
spec 3279 105 3286
subst 3262 3264 3114 3276 3287
refl 3257
law 3289
subst 3261 3256 3114 3288 3290
+ 85 3260
+ 3112 3269
= 3292 3293
spec 3284 3111 3285
spec 3294 3249 3295
subst 3255 3257 3115 3291 3296
= 345 3269
= 344 1
+ 3111 3112
+ 105 3300
+ 3112 3117
+ 76 3302
= 3303 1
+ 105 3112
+ 3111 3305
+ 76 3117
+ 3112 3307
= 3308 3260
+ 76 1
+ 1 76
= 3310 3311
spec 15 105 98
spec 3312 3112 3313
refl 3306
law 3315
subst 3309 3305 3249 3314 3316
+ 76 3260
+ 3112 3310
= 3318 3319
+ 85 8
+ 5 3269
= 3321 3322
all 3323
spec 34 105 98
spec 3324 3111 3325
spec 3320 3112 3326
subst 3304 3306 3250 3317 3327
= 344 3310
= 343 1
+ 3112 3111
+ 1 3117
= 3267 3332
spec 15 3112 98
spec 3333 3111 3334
+ 3112 101
+ 3117 147
= 3337 3267
spec 3217 1 3218
refl 3336
law 3340
subst 3338 101 3111 3339 3341
+ 1 147
= 343 3343
spec 3169 5 3170
refl 148
law 3346
subst 3344 147 3112 3345 3347
subst 3330 3336 3331 3342 3348
subst 3330 3331 3300 3335 3349
refl 149
law 3351
subst 3329 148 3300 3350 3352
subst 3299 3301 3250 3328 3353
refl 150
law 3355
subst 3298 149 3250 3354 3356
subst 3248 3251 3115 3297 3357
refl 274
law 3359
subst 3247 150 3115 3358 3360
subst 3110 3116 2899 3245 3361
refl 3107
law 3363
subst 3109 274 2899 3362 3364
+ 1 362
= 363 3366
= 361 1
* 5 100
+ 106 85
+ 3369 3370
+ 3216 3371
* 3372 79
* 5 181
* 17 142
+ 105 84
+ 3375 3376
+ 3374 3377
* 3378 100
= 3379 1
* 3216 79
* 3371 79
+ 3381 3382
* 3374 100
* 3377 100
+ 3384 3385
= 3386 1
+ 379 3382
+ 492 3385
= 3389 597
= 3385 1
* 3369 79
* 3370 79
+ 3392 3393
* 3375 100
* 3376 100
+ 3395 3396
= 3397 1
+ 382 3393
+ 494 3396
= 3400 655
* 3376 1
* 105 1
* 84 1
+ 3403 3404
= 3402 3405
+ 76 5
* 3407 1
+ 3145 46
= 3408 3409
all 3410
spec 67 106 98
spec 3411 85 3412
spec 3406 79 3413
refl 3399
law 3415
subst 3401 3393 2894 3414 3416
+ 1 3396
= 3397 3418
= 3395 1
* 100 79
* 5 3421
* 142 100
* 17 3423
= 3424 57
spec 3217 79 3218
refl 3422
law 3427
subst 3425 3421 376 3426 3428
* 3375 1
* 17 143
= 3430 3431
spec 3182 100 3183
spec 3432 79 3433
subst 3420 3422 382 3429 3434
refl 3394
law 3436
subst 3419 3392 382 3435 3437
subst 3398 3399 2895 3417 3438
* 3377 1
+ 3430 3402
= 3440 3441
* 99 181
+ 3443 5
* 3444 1
* 3443 1
+ 3446 46
= 3445 3447
all 3448
spec 67 3369 98
spec 3449 3370 3450
spec 3442 79 3451
subst 3391 3394 2895 3439 3452
refl 3388
law 3454
subst 3390 3382 2895 3453 3455
+ 1 3385
= 3386 3457
= 3384 1
* 1 3213
* 181 100
* 5 3461
= 3462 46
spec 3169 79 3170
refl 3460
law 3465
subst 3463 3213 378 3464 3466
* 3374 1
* 5 182
= 3468 3469
spec 72 142 3226
spec 3470 79 3471
subst 3459 3460 379 3467 3472
refl 3383
law 3474
subst 3458 3381 379 3473 3475
subst 3387 3388 2896 3456 3476
* 3378 1
+ 3468 3440
= 3478 3479
* 17 202
+ 3481 5
* 3482 1
* 3481 1
+ 3484 46
= 3483 3485
all 3486
spec 67 3216 98
spec 3487 3371 3488
spec 3480 79 3489
subst 3380 3383 2896 3477 3490
= 361 3111
= 349 1
+ 3369 106
+ 3216 3494
+ 85 3495
+ 3375 105
+ 3374 3497
+ 84 3498
= 3499 1
+ 85 3494
+ 3216 3501
+ 84 3497
+ 3374 3503
+ 3374 1
= 3504 3505
= 3503 1
+ 85 106
+ 3369 3508
+ 84 105
+ 3375 3510
+ 3375 1
= 3511 3512
+ 1 84
= 3281 3514
spec 15 85 98
spec 3515 106 3516
refl 3509
law 3518
subst 3513 3508 3370 3517 3519
+ 84 3512
+ 3375 3281
= 3521 3522
+ 75 8
+ 75 1
+ 5 3525
= 3524 3526
all 3527
spec 34 85 98
spec 3528 3369 3529
spec 3523 106 3530
subst 3507 3509 3371 3520 3531
refl 3502
law 3533
subst 3506 3501 3371 3532 3534
+ 84 3505
+ 3374 3281
= 3536 3537
spec 3528 3216 3529
spec 3538 3494 3539
subst 3500 3502 3372 3535 3540
= 349 3281
= 348 1
+ 3216 3369
+ 106 3544
+ 3374 3375
+ 105 3546
= 3547 1
+ 106 3369
+ 3216 3549
+ 105 3375
+ 3374 3551
= 3552 3505
+ 105 1
+ 1 105
= 3554 3555
spec 15 106 98
spec 3556 3369 3557
refl 3550
law 3559
subst 3553 3549 3494 3558 3560
+ 105 3505
+ 3374 3554
= 3562 3563
+ 76 8
+ 5 3310
= 3565 3566
all 3567
spec 34 106 98
spec 3568 3216 3569
spec 3564 3369 3570
subst 3548 3550 3495 3561 3571
= 348 3554
= 347 1
+ 3369 3216
+ 1 3375
= 3512 3576
spec 15 3369 98
spec 3577 3216 3578
+ 3369 143
+ 3375 189
= 3581 3512
spec 3169 1 3170
refl 3580
law 3584
subst 3582 143 3216 3583 3585
+ 1 189
= 347 3587
spec 3217 5 3218
refl 144
law 3590
subst 3588 107 3369 3589 3591
subst 3574 3580 3575 3586 3592
subst 3574 3575 3544 3579 3593
refl 145
law 3595
subst 3573 144 3544 3594 3596
subst 3543 3545 3495 3572 3597
refl 146
law 3599
subst 3542 145 3495 3598 3600
subst 3493 3496 3372 3541 3601
refl 273
law 3603
subst 3492 146 3372 3602 3604
subst 3368 3373 2896 3491 3605
refl 275
law 3607
subst 3367 273 2896 3606 3608
subst 2893 3107 2900 3365 3609
subst 2893 2900 2161 3106 3610
refl 2890
law 3612
subst 2892 275 2161 3611 3613
+ 1 363
= 364 3615
= 360 1
+ 394 2149
+ 391 3618
+ 397 398
+ 393 3620
+ 385 3621
+ 3619 3622
+ 497 2163
+ 495 3624
+ 402 403
+ 496 3626
+ 395 3627
+ 3625 3628
= 3629 1
+ 385 2153
+ 391 3631
+ 495 739
+ 395 932
= 3633 3634
spec 2285 385 2286
spec 3635 2153 3636
+ 3618 3622
+ 391 3638
+ 3624 3628
+ 495 3640
= 3641 932
= 3640 1
+ 393 2151
+ 385 3644
+ 394 3645
+ 496 2165
+ 395 3647
+ 497 3648
= 3649 1
+ 394 3644
+ 385 3651
+ 497 3647
+ 395 3653
= 3654 739
+ 497 1056
+ 496 1058
= 3656 3657
spec 2431 393 2432
spec 3658 2151 3659
refl 3652
law 3661
subst 3655 3651 2153 3660 3662
+ 497 739
+ 395 1058
= 3664 3665
spec 2431 385 2432
spec 3666 3644 3667
subst 3650 3652 3631 3663 3668
+ 2149 3622
+ 394 3670
+ 2163 3628
+ 497 3672
= 3673 1058
= 3672 1
+ 398 403
+ 397 3676
+ 393 3677
+ 385 3678
+ 400 3679
+ 403 499
+ 402 3681
+ 496 3682
+ 395 3683
+ 498 3684
= 3685 1
+ 400 3678
+ 385 3687
+ 498 3683
+ 395 3689
= 3690 739
= 3689 1
+ 400 3677
+ 393 3693
+ 498 3682
+ 496 3695
= 3696 1056
= 3695 1
+ 400 3676
+ 397 3699
+ 498 3681
+ 402 3701
= 3702 1362
+ 498 1369
+ 403 1378
= 3704 3705
spec 2653 398 2654
spec 3706 403 3707
refl 3700
law 3709
subst 3703 3699 2150 3708 3710
+ 498 1362
+ 402 1378
= 3712 3713
spec 2653 397 2654
spec 3714 3676 3715
subst 3698 3700 2151 3711 3716
refl 3694
law 3718
subst 3697 3693 2151 3717 3719
+ 498 1056
+ 496 1378
= 3721 3722
spec 2653 393 2654
spec 3723 3677 3724
subst 3692 3694 3644 3720 3725
refl 3688
law 3727
subst 3691 3687 3644 3726 3728
+ 498 739
+ 395 1378
= 3730 3731
spec 2653 385 2654
spec 3732 3678 3733
subst 3686 3688 3645 3729 3734
+ 403 3622
+ 400 3736
+ 499 3628
+ 498 3738
= 3739 1378
= 3738 1
+ 403 3621
+ 385 3742
+ 499 3627
+ 395 3744
= 3745 739
= 3744 1
+ 403 3620
+ 393 3748
+ 499 3626
+ 496 3750
= 3751 1056
= 3750 1
+ 403 398
+ 397 3754
+ 499 403
+ 402 3756
= 3757 1362
+ 1 499
= 1611 3759
spec 15 403 98
spec 3760 398 3761
refl 3755
law 3763
subst 3758 3754 3676 3762 3764
+ 499 1362
+ 402 1611
= 3766 3767
spec 2736 397 2737
spec 3768 398 3769
subst 3753 3755 3677 3765 3770
refl 3749
law 3772
subst 3752 3748 3677 3771 3773
+ 499 1056
+ 496 1611
= 3775 3776
spec 2736 393 2737
spec 3777 3620 3778
subst 3747 3749 3678 3774 3779
refl 3743
law 3781
subst 3746 3742 3678 3780 3782
+ 499 739
+ 395 1611
= 3784 3785
spec 2736 385 2737
spec 3786 3621 3787
subst 3741 3743 3679 3783 3788
refl 3737
law 3790
subst 3740 3736 3679 3789 3791
spec 2790 3622 2796
subst 3675 3737 3680 3792 3793
subst 3675 3680 3645 3735 3794
refl 3671
law 3796
subst 3674 3670 3645 3795 3797
+ 3624 1
+ 497 2788
= 3799 3800
spec 2839 2149 2840
spec 3801 3622 3802
subst 3643 3671 3646 3798 3803
subst 3643 3646 3631 3669 3804
refl 3639
law 3806
subst 3642 3638 3631 3805 3807
+ 3625 1
+ 495 3799
= 3809 3810
spec 2869 3618 2870
spec 3811 3622 3812
subst 3630 3639 3632 3808 3813
subst 3630 3632 2155 3637 3814
+ 3619 271
+ 3625 359
= 3817 3809
= 359 1
* 17 100
* 99 142
+ 75 77
+ 3821 3822
+ 3820 3823
* 3824 106
* 106 181
+ 77 79
+ 3826 3827
+ 3821 3828
* 3829 105
= 3830 1
* 3820 106
* 3823 106
+ 3832 3833
* 3821 105
* 3828 105
+ 3835 3836
= 3837 1
+ 385 3833
+ 395 3836
= 3840 739
= 3836 1
* 3821 106
* 3822 106
+ 3843 3844
* 3826 105
* 3827 105
+ 3846 3847
= 3848 1
+ 393 3844
+ 496 3847
= 3851 1056
= 3847 1
* 77 106
+ 161 3854
* 79 105
+ 127 3856
= 3857 1
+ 397 3854
+ 402 3856
= 3860 1362
= 80 3246
spec 53 77 98
spec 3862 106 3863
refl 3859
law 3865
subst 3861 3854 398 3864 3866
+ 1 3856
= 3857 3868
* 1 77
= 87 3870
spec 53 75 98
spec 3871 106 3872
refl 3855
law 3874
subst 3869 161 397 3873 3875
subst 3858 3859 3620 3867 3876
* 3827 1
+ 87 80
= 3878 3879
+ 79 5
* 3881 1
+ 80 46
= 3882 3883
all 3884
spec 67 75 98
spec 3885 77 3886
spec 3880 106 3887
subst 3853 3855 3620 3877 3888
refl 3850
law 3890
subst 3852 3844 3620 3889 3891
+ 1 3847
= 3848 3893
= 3846 1
* 99 335
* 181 105
* 106 3897
* 106 1
= 3898 3899
spec 3169 106 3170
refl 3896
law 3902
subst 3900 335 386 3901 3903
* 3826 1
* 106 182
= 3905 3906
* 105 5
* 3908 1
* 105 46
= 3909 3910
all 3911
spec 73 99 98
spec 3912 142 3913
spec 3907 106 3914
subst 3895 3896 393 3904 3915
refl 3845
law 3917
subst 3894 3843 393 3916 3918
subst 3849 3850 3621 3892 3919
* 3828 1
+ 3905 3878
= 3921 3922
* 105 202
+ 3924 5
* 3925 1
* 3924 1
+ 3927 46
= 3926 3928
all 3929
spec 67 3821 98
spec 3930 3822 3931
spec 3923 106 3932
subst 3842 3845 3621 3920 3933
refl 3839
law 3935
subst 3841 3833 3621 3934 3936
+ 1 3836
= 3837 3938
= 3835 1
* 100 106
* 17 3941
* 142 105
* 99 3943
* 99 1
= 3944 3945
spec 3217 106 3218
refl 3942
law 3948
subst 3946 3941 384 3947 3949
* 3821 1
* 99 143
= 3951 3952
* 106 5
* 3954 1
* 106 46
= 3955 3956
all 3957
spec 73 17 98
spec 3958 100 3959
spec 3953 106 3960
subst 3940 3942 385 3950 3961
refl 3834
law 3963
subst 3939 3832 385 3962 3964
subst 3838 3839 3622 3937 3965
* 3829 1
+ 3951 3921
= 3967 3968
+ 3826 5
* 3970 1
+ 3905 46
= 3971 3972
all 3973
spec 67 3820 98
spec 3974 3823 3975
spec 3969 106 3976
subst 3831 3834 3622 3966 3977
* 1 105
= 359 3979
= 333 1
+ 3821 75
+ 3820 3982
+ 77 3983
+ 3826 77
+ 3821 3985
+ 79 3986
= 3987 1
+ 77 3982
+ 3820 3989
+ 79 3985
+ 3821 3991
+ 3821 1
= 3992 3993
= 3991 1
+ 77 75
+ 3821 3996
+ 79 77
+ 3826 3998
+ 3826 1
= 3999 4000
+ 79 1
+ 1 79
= 4002 4003
spec 15 77 98
spec 4004 75 4005
refl 3997
law 4007
subst 4001 3996 3822 4006 4008
+ 79 4000
+ 3826 4002
= 4010 4011
+ 100 8
+ 100 1
+ 5 4014
= 4013 4015
all 4016
spec 34 77 98
spec 4017 3821 4018
spec 4012 75 4019
subst 3995 3997 3823 4009 4020
refl 3990
law 4022
subst 3994 3989 3823 4021 4023
+ 79 3993
+ 3821 4002
= 4025 4026
spec 4017 3820 4018
spec 4027 3982 4028
subst 3988 3990 3824 4024 4029
= 333 4002
= 332 1
+ 3820 3821
+ 75 4033
+ 3821 3826
+ 77 4035
= 4036 1
+ 75 3821
+ 3820 4038
+ 77 3826
+ 3821 4040
= 4041 3993
+ 77 1
+ 1 77
= 4043 4044
spec 15 75 98
spec 4045 3821 4046
refl 4039
law 4048
subst 4042 4038 3982 4047 4049
+ 77 3993
+ 3821 4043
= 4051 4052
+ 79 8
+ 5 4002
= 4054 4055
all 4056
spec 34 75 98
spec 4057 3820 4058
spec 4053 3821 4059
subst 4037 4039 3983 4050 4060
= 332 4043
= 331 1
+ 3821 3820
+ 1 3826
= 4000 4065
spec 15 3821 98
spec 4066 3820 4067
+ 3821 223
+ 3826 267
= 4070 4000
spec 3217 17 3218
refl 4069
law 4073
subst 4071 223 3820 4072 4074
+ 1 267
= 331 4076
spec 3169 99 3170
refl 268
law 4079
subst 4077 267 3821 4078 4080
subst 4063 4069 4064 4075 4081
subst 4063 4064 4033 4068 4082
refl 269
law 4084
subst 4062 268 4033 4083 4085
subst 4032 4034 3983 4061 4086
refl 270
law 4088
subst 4031 269 3983 4087 4089
subst 3981 3984 3824 4030 4090
refl 271
law 4092
subst 3980 270 3824 4091 4093
subst 3819 3825 3622 3978 4094
refl 3816
law 4096
subst 3818 271 3622 4095 4097
+ 1 359
= 360 4099
= 358 1
* 99 100
+ 84 79
+ 4102 4103
+ 3375 4104
* 4105 105
+ 75 100
+ 386 4107
+ 3443 4108
* 4109 76
= 4110 1
* 3375 105
* 4104 105
+ 4112 4113
* 3443 76
* 4108 76
+ 4115 4116
= 4117 1
+ 391 4113
+ 495 4116
= 4120 932
= 4116 1
* 4102 105
* 4103 105
+ 4123 4124
* 386 76
* 4107 76
+ 4126 4127
= 4128 1
+ 394 4124
+ 497 4127
= 4131 1058
= 4127 1
+ 160 3856
* 100 76
+ 126 4135
= 4136 1
+ 400 3856
+ 498 4135
= 4139 1378
= 101 3111
spec 53 79 98
spec 4141 105 4142
refl 4138
law 4144
subst 4140 3856 403 4143 4145
+ 1 4135
= 4136 4147
* 75 1
* 1 75
= 4149 4150
spec 53 84 98
spec 4151 105 4152
refl 4134
law 4154
subst 4148 160 400 4153 4155
subst 4137 4138 2149 4146 4156
* 4107 1
+ 4149 101
= 4158 4159
+ 77 5
* 4161 1
+ 87 46
= 4162 4163
all 4164
spec 67 84 98
spec 4165 79 4166
spec 4160 105 4167
subst 4133 4134 2149 4157 4168
refl 4130
law 4170
subst 4132 4124 2149 4169 4171
+ 1 4127
= 4128 4173
= 4126 1
* 100 105
* 99 4176
* 142 76
* 106 4178
= 4179 3899
spec 3217 105 3218
refl 4177
law 4182
subst 4180 4176 388 4181 4183
* 386 1
* 106 143
= 4185 4186
spec 3912 100 3913
spec 4187 105 4188
subst 4175 4177 394 4184 4189
refl 4125
law 4191
subst 4174 4123 394 4190 4192
subst 4129 4130 3618 4172 4193
* 4108 1
+ 4185 4158
= 4195 4196
+ 472 5
* 4198 1
* 472 1
+ 4200 46
= 4199 4201
all 4202
spec 67 4102 98
spec 4203 4103 4204
spec 4197 105 4205
subst 4122 4125 3618 4194 4206
refl 4119
law 4208
subst 4121 4113 3618 4207 4209
+ 1 4116
= 4117 4211
= 4115 1
* 17 3943
* 181 76
* 99 4215
= 4216 3945
spec 3169 105 3170
refl 4214
law 4219
subst 4217 3943 390 4218 4220
* 99 182
= 3446 4222
spec 3958 142 3959
spec 4223 105 4224
subst 4213 4214 391 4221 4225
refl 4114
law 4227
subst 4212 4112 391 4226 4228
subst 4118 4119 3619 4210 4229
* 4109 1
+ 3446 4195
= 4231 4232
* 106 202
+ 4234 5
* 4235 1
* 4234 1
+ 4237 46
= 4236 4238
all 4239
spec 67 3375 98
spec 4240 4104 4241
spec 4233 105 4242
subst 4111 4114 3619 4230 4243
* 1 76
= 358 4245
= 339 1
+ 4102 84
+ 3375 4248
+ 79 4249
+ 386 75
+ 3443 4251
+ 100 4252
= 4253 1
+ 79 4248
+ 3375 4255
+ 100 4251
+ 3443 4257
+ 3443 1
= 4258 4259
= 4257 1
+ 79 84
+ 4102 4262
+ 100 75
+ 386 4264
+ 386 1
= 4265 4266
+ 1 100
= 4014 4268
spec 15 79 98
spec 4269 84 4270
refl 4263
law 4272
subst 4267 4262 4103 4271 4273
+ 100 4266
+ 386 4014
= 4275 4276
+ 142 8
+ 142 1
+ 5 4279
= 4278 4280
all 4281
spec 34 79 98
spec 4282 4102 4283
spec 4277 84 4284
subst 4261 4263 4104 4274 4285
refl 4256
law 4287
subst 4260 4255 4104 4286 4288
+ 100 4259
+ 3443 4014
= 4290 4291
spec 4282 3375 4283
spec 4292 4248 4293
subst 4254 4256 4105 4289 4294
= 339 4014
= 338 1
+ 3375 4102
+ 84 4298
+ 3443 386
+ 75 4300
= 4301 1
+ 84 4102
+ 3375 4303
+ 75 386
+ 3443 4305
= 4306 4259
+ 1 75
= 3525 4308
spec 15 84 98
spec 4309 4102 4310
refl 4304
law 4312
subst 4307 4303 4248 4311 4313
+ 75 4259
+ 3443 3525
= 4315 4316
+ 77 8
+ 5 4043
= 4318 4319
all 4320
spec 34 84 98
spec 4321 3375 4322
spec 4317 4102 4323
subst 4302 4304 4249 4314 4324
= 338 3525
= 337 1
+ 4102 3375
+ 1 386
= 4266 4329
spec 15 4102 98
spec 4330 3375 4331
+ 4102 262
+ 386 336
= 4334 4266
spec 3169 17 3170
refl 4333
law 4337
subst 4335 262 3375 4336 4338
+ 1 336
= 337 4340
spec 3217 99 3218
refl 263
law 4343
subst 4341 261 4102 4342 4344
subst 4327 4333 4328 4339 4345
subst 4327 4328 4298 4332 4346
refl 264
law 4348
subst 4326 263 4298 4347 4349
subst 4297 4299 4249 4325 4350
refl 265
law 4352
subst 4296 264 4249 4351 4353
subst 4247 4250 4105 4295 4354
refl 266
law 4356
subst 4246 265 4105 4355 4357
subst 4101 4106 3619 4244 4358
refl 272
law 4360
subst 4100 266 3619 4359 4361
subst 3617 3816 3623 4098 4362
subst 3617 3623 2155 3815 4363
subst 3616 272 2155 4364 367
subst 2148 2890 2162 3614 4365
subst 2148 2162 463 2889 4366
refl 2145
law 4368
subst 2147 276 463 4367 4369
+ 1 364
= 435 4371
= 302 1
+ 396 401
+ 395 4374
+ 392 4375
+ 389 4376
+ 387 4377
+ 383 4378
+ 380 4379
+ 377 4380
+ 375 4381
+ 438 4382
+ 401 404
+ 478 4384
+ 476 4385
+ 475 4386
+ 473 4387
+ 471 4388
+ 469 4389
+ 468 4390
+ 466 4391
+ 481 4392
= 4393 1
+ 401 406
+ 396 4395
+ 395 4396
+ 392 4397
+ 389 4398
+ 387 4399
+ 383 4400
+ 380 4401
+ 377 4402
+ 375 4403
+ 405 4404
+ 404 480
+ 401 4406
+ 478 4407
+ 476 4408
+ 475 4409
+ 473 4410
+ 471 4411
+ 469 4412
+ 468 4413
+ 466 4414
+ 479 4415
= 4416 1
+ 405 4403
+ 375 4418
+ 479 4414
+ 466 4420
= 4421 522
= 4420 1
+ 405 4402
+ 377 4424
+ 479 4413
+ 468 4426
= 4427 544
= 4426 1
+ 405 4401
+ 380 4430
+ 479 4412
+ 469 4432
= 4433 599
= 4432 1
+ 405 4400
+ 383 4436
+ 479 4411
+ 471 4438
= 4439 657
= 4438 1
+ 405 4399
+ 387 4442
+ 479 4410
+ 473 4444
= 4445 741
= 4444 1
+ 405 4398
+ 389 4448
+ 479 4409
+ 475 4450
= 4451 833
= 4450 1
+ 405 4397
+ 392 4454
+ 479 4408
+ 476 4456
= 4457 934
= 4456 1
+ 405 4396
+ 395 4460
+ 479 4407
+ 478 4462
= 4463 1060
= 4462 1
+ 405 4395
+ 396 4466
+ 479 4406
+ 401 4468
= 4469 1203
+ 479 1207
+ 404 1614
= 4471 4472
spec 1622 401 1623
spec 4473 406 4474
refl 4467
law 4476
subst 4470 4466 439 4475 4477
+ 479 1203
+ 401 1614
= 4479 4480
spec 1622 396 1623
spec 4481 4395 4482
subst 4465 4467 440 4478 4483
refl 4461
law 4485
subst 4464 4460 440 4484 4486
+ 479 1060
+ 478 1614
= 4488 4489
spec 1622 395 1623
spec 4490 4396 4491
subst 4459 4461 441 4487 4492
refl 4455
law 4494
subst 4458 4454 441 4493 4495
+ 479 934
+ 476 1614
= 4497 4498
spec 1622 392 1623
spec 4499 4397 4500
subst 4453 4455 442 4496 4501
refl 4449
law 4503
subst 4452 4448 442 4502 4504
+ 479 833
+ 475 1614
= 4506 4507
spec 1622 389 1623
spec 4508 4398 4509
subst 4447 4449 443 4505 4510
refl 4443
law 4512
subst 4446 4442 443 4511 4513
+ 479 741
+ 473 1614
= 4515 4516
spec 1622 387 1623
spec 4517 4399 4518
subst 4441 4443 444 4514 4519
refl 4437
law 4521
subst 4440 4436 444 4520 4522
+ 479 657
+ 471 1614
= 4524 4525
spec 1622 383 1623
spec 4526 4400 4527
subst 4435 4437 445 4523 4528
refl 4431
law 4530
subst 4434 4430 445 4529 4531
+ 479 599
+ 469 1614
= 4533 4534
spec 1622 380 1623
spec 4535 4401 4536
subst 4429 4431 446 4532 4537
refl 4425
law 4539
subst 4428 4424 446 4538 4540
+ 479 544
+ 468 1614
= 4542 4543
spec 1622 377 1623
spec 4544 4402 4545
subst 4423 4425 447 4541 4546
refl 4419
law 4548
subst 4422 4418 447 4547 4549
+ 479 522
+ 466 1614
= 4551 4552
spec 1622 375 1623
spec 4553 4403 4554
subst 4417 4419 448 4550 4555
+ 406 4382
+ 405 4557
+ 480 4392
+ 479 4559
= 4560 1614
= 4559 1
+ 406 4381
+ 375 4563
+ 480 4391
+ 466 4565
= 4566 522
= 4565 1
+ 406 4380
+ 377 4569
+ 480 4390
+ 468 4571
= 4572 544
= 4571 1
+ 406 4379
+ 380 4575
+ 480 4389
+ 469 4577
= 4578 599
= 4577 1
+ 406 4378
+ 383 4581
+ 480 4388
+ 471 4583
= 4584 657
= 4583 1
+ 406 4377
+ 387 4587
+ 480 4387
+ 473 4589
= 4590 741
= 4589 1
+ 406 4376
+ 389 4593
+ 480 4386
+ 475 4595
= 4596 833
= 4595 1
+ 406 4375
+ 392 4599
+ 480 4385
+ 476 4601
= 4602 934
= 4601 1
+ 406 4374
+ 395 4605
+ 480 4384
+ 478 4607
= 4608 1060
= 4607 1
+ 406 401
+ 396 4611
+ 480 404
+ 401 4613
= 4614 1203
+ 1 480
= 1842 4616
spec 15 406 98
spec 4617 401 4618
refl 4612
law 4620
subst 4615 4611 4395 4619 4621
+ 480 1203
+ 401 1842
= 4623 4624
spec 1850 396 1851
spec 4625 401 4626
subst 4610 4612 4396 4622 4627
refl 4606
law 4629
subst 4609 4605 4396 4628 4630
+ 480 1060
+ 478 1842
= 4632 4633
spec 1850 395 1851
spec 4634 4374 4635
subst 4604 4606 4397 4631 4636
refl 4600
law 4638
subst 4603 4599 4397 4637 4639
+ 480 934
+ 476 1842
= 4641 4642
spec 1850 392 1851
spec 4643 4375 4644
subst 4598 4600 4398 4640 4645
refl 4594
law 4647
subst 4597 4593 4398 4646 4648
+ 480 833
+ 475 1842
= 4650 4651
spec 1850 389 1851
spec 4652 4376 4653
subst 4592 4594 4399 4649 4654
refl 4588
law 4656
subst 4591 4587 4399 4655 4657
+ 480 741
+ 473 1842
= 4659 4660
spec 1850 387 1851
spec 4661 4377 4662
subst 4586 4588 4400 4658 4663
refl 4582
law 4665
subst 4585 4581 4400 4664 4666
+ 480 657
+ 471 1842
= 4668 4669
spec 1850 383 1851
spec 4670 4378 4671
subst 4580 4582 4401 4667 4672
refl 4576
law 4674
subst 4579 4575 4401 4673 4675
+ 480 599
+ 469 1842
= 4677 4678
spec 1850 380 1851
spec 4679 4379 4680
subst 4574 4576 4402 4676 4681
refl 4570
law 4683
subst 4573 4569 4402 4682 4684
+ 480 544
+ 468 1842
= 4686 4687
spec 1850 377 1851
spec 4688 4380 4689
subst 4568 4570 4403 4685 4690
refl 4564
law 4692
subst 4567 4563 4403 4691 4693
+ 480 522
+ 466 1842
= 4695 4696
spec 1850 375 1851
spec 4697 4381 4698
subst 4562 4564 4404 4694 4699
refl 4558
law 4701
subst 4561 4557 4404 4700 4702
spec 1985 4382 1991
subst 4394 4558 4405 4703 4704
subst 4394 4405 448 4556 4705
+ 438 257
+ 481 301
= 4708 1983
= 301 1
+ 392 395
+ 389 4711
+ 387 4712
+ 383 4713
+ 380 4714
+ 377 4715
+ 375 4716
+ 4374 4717
+ 476 478
+ 475 4719
+ 473 4720
+ 471 4721
+ 469 4722
+ 468 4723
+ 466 4724
+ 4384 4725
= 4726 1
+ 395 401
+ 392 4728
+ 389 4729
+ 387 4730
+ 383 4731
+ 380 4732
+ 377 4733
+ 375 4734
+ 396 4735
+ 478 404
+ 476 4737
+ 475 4738
+ 473 4739
+ 471 4740
+ 469 4741
+ 468 4742
+ 466 4743
+ 401 4744
= 4745 1
+ 396 4734
+ 375 4747
+ 401 4743
+ 466 4749
= 4750 522
= 4749 1
+ 396 4733
+ 377 4753
+ 401 4742
+ 468 4755
= 4756 544
= 4755 1
+ 396 4732
+ 380 4759
+ 401 4741
+ 469 4761
= 4762 599
= 4761 1
+ 396 4731
+ 383 4765
+ 401 4740
+ 471 4767
= 4768 657
= 4767 1
+ 396 4730
+ 387 4771
+ 401 4739
+ 473 4773
= 4774 741
= 4773 1
+ 396 4729
+ 389 4777
+ 401 4738
+ 475 4779
= 4780 833
= 4779 1
+ 396 4728
+ 392 4783
+ 401 4737
+ 476 4785
= 4786 934
+ 401 1060
+ 478 1203
= 4788 4789
spec 1210 395 1211
spec 4790 401 4791
refl 4784
law 4793
subst 4787 4783 4375 4792 4794
+ 401 934
+ 476 1203
= 4796 4797
spec 1210 392 1211
spec 4798 4728 4799
subst 4782 4784 4376 4795 4800
refl 4778
law 4802
subst 4781 4777 4376 4801 4803
+ 401 833
+ 475 1203
= 4805 4806
spec 1210 389 1211
spec 4807 4729 4808
subst 4776 4778 4377 4804 4809
refl 4772
law 4811
subst 4775 4771 4377 4810 4812
+ 401 741
+ 473 1203
= 4814 4815
spec 1210 387 1211
spec 4816 4730 4817
subst 4770 4772 4378 4813 4818
refl 4766
law 4820
subst 4769 4765 4378 4819 4821
+ 401 657
+ 471 1203
= 4823 4824
spec 1210 383 1211
spec 4825 4731 4826
subst 4764 4766 4379 4822 4827
refl 4760
law 4829
subst 4763 4759 4379 4828 4830
+ 401 599
+ 469 1203
= 4832 4833
spec 1210 380 1211
spec 4834 4732 4835
subst 4758 4760 4380 4831 4836
refl 4754
law 4838
subst 4757 4753 4380 4837 4839
+ 401 544
+ 468 1203
= 4841 4842
spec 1210 377 1211
spec 4843 4733 4844
subst 4752 4754 4381 4840 4845
refl 4748
law 4847
subst 4751 4747 4381 4846 4848
+ 401 522
+ 466 1203
= 4850 4851
spec 1210 375 1211
spec 4852 4734 4853
subst 4746 4748 4382 4849 4854
+ 401 4717
+ 396 4856
+ 404 4725
+ 401 4858
= 4859 1203
= 4858 1
+ 401 4716
+ 375 4862
+ 404 4724
+ 466 4864
= 4865 522
= 4864 1
+ 401 4715
+ 377 4868
+ 404 4723
+ 468 4870
= 4871 544
= 4870 1
+ 401 4714
+ 380 4874
+ 404 4722
+ 469 4876
= 4877 599
= 4876 1
+ 401 4713
+ 383 4880
+ 404 4721
+ 471 4882
= 4883 657
= 4882 1
+ 401 4712
+ 387 4886
+ 404 4720
+ 473 4888
= 4889 741
= 4888 1
+ 401 4711
+ 389 4892
+ 404 4719
+ 475 4894
= 4895 833
= 4894 1
+ 401 395
+ 392 4898
+ 404 478
+ 476 4900
= 4901 934
+ 1 404
= 1207 4903
spec 15 401 98
spec 4904 395 4905
refl 4899
law 4907
subst 4902 4898 4728 4906 4908
+ 404 934
+ 476 1207
= 4910 4911
spec 1386 392 1387
spec 4912 395 4913
subst 4897 4899 4729 4909 4914
refl 4893
law 4916
subst 4896 4892 4729 4915 4917
+ 404 833
+ 475 1207
= 4919 4920
spec 1386 389 1387
spec 4921 4711 4922
subst 4891 4893 4730 4918 4923
refl 4887
law 4925
subst 4890 4886 4730 4924 4926
+ 404 741
+ 473 1207
= 4928 4929
spec 1386 387 1387
spec 4930 4712 4931
subst 4885 4887 4731 4927 4932
refl 4881
law 4934
subst 4884 4880 4731 4933 4935
+ 404 657
+ 471 1207
= 4937 4938
spec 1386 383 1387
spec 4939 4713 4940
subst 4879 4881 4732 4936 4941
refl 4875
law 4943
subst 4878 4874 4732 4942 4944
+ 404 599
+ 469 1207
= 4946 4947
spec 1386 380 1387
spec 4948 4714 4949
subst 4873 4875 4733 4945 4950
refl 4869
law 4952
subst 4872 4868 4733 4951 4953
+ 404 544
+ 468 1207
= 4955 4956
spec 1386 377 1387
spec 4957 4715 4958
subst 4867 4869 4734 4954 4959
refl 4863
law 4961
subst 4866 4862 4734 4960 4962
+ 404 522
+ 466 1207
= 4964 4965
spec 1386 375 1387
spec 4966 4716 4967
subst 4861 4863 4735 4963 4968
refl 4857
law 4970
subst 4860 4856 4735 4969 4971
+ 4384 1
+ 401 1207
= 4973 4974
spec 2019 401 2020
spec 4975 4717 4976
subst 4727 4857 4736 4972 4977
subst 4727 4736 4382 4855 4978
+ 4374 256
+ 4384 300
= 4981 4973
= 300 1
+ 387 395
+ 383 4984
+ 375 4985
+ 389 392
+ 380 4987
+ 377 4988
+ 4986 4989
+ 473 478
+ 471 4991
+ 466 4992
+ 475 476
+ 469 4994
+ 468 4995
+ 4993 4996
= 4997 1
+ 4985 4989
+ 375 4999
+ 4992 4996
+ 466 5001
= 5002 522
= 5001 1
+ 380 4713
+ 377 5005
+ 383 5006
+ 469 4721
+ 468 5008
+ 471 5009
= 5010 1
+ 383 5005
+ 377 5012
+ 471 5008
+ 468 5014
= 5015 544
+ 471 599
+ 469 657
= 5017 5018
spec 666 380 667
spec 5019 4713 5020
refl 5013
law 5022
subst 5016 5012 4715 5021 5023
+ 471 544
+ 468 657
= 5025 5026
spec 666 377 667
spec 5027 5005 5028
subst 5011 5013 4716 5024 5029
+ 4984 4989
+ 383 5031
+ 4991 4996
+ 471 5033
= 5034 657
= 5033 1
+ 380 4712
+ 377 5037
+ 387 5038
+ 469 4720
+ 468 5040
+ 473 5041
= 5042 1
+ 387 5037
+ 377 5044
+ 473 5040
+ 468 5046
= 5047 544
+ 473 599
+ 469 741
= 5049 5050
spec 750 380 751
spec 5051 4712 5052
refl 5045
law 5054
subst 5048 5044 5005 5053 5055
+ 473 544
+ 468 741
= 5057 5058
spec 750 377 751
spec 5059 5037 5060
subst 5043 5045 5006 5056 5061
+ 395 4989
+ 387 5063
+ 478 4996
+ 473 5065
= 5066 741
= 5065 1
+ 395 4988
+ 377 5069
+ 478 4995
+ 468 5071
= 5072 544
= 5071 1
+ 395 4987
+ 380 5075
+ 478 4994
+ 469 5077
= 5078 599
= 5077 1
+ 395 392
+ 389 5081
+ 478 476
+ 475 5083
= 5084 833
+ 1 478
= 1060 5086
spec 15 395 98
spec 5087 392 5088
refl 5082
law 5090
subst 5085 5081 4711 5089 5091
+ 478 833
+ 475 1060
= 5093 5094
spec 1069 389 1070
spec 5095 392 5096
subst 5080 5082 4712 5092 5097
refl 5076
law 5099
subst 5079 5075 4712 5098 5100
+ 478 599
+ 469 1060
= 5102 5103
spec 1069 380 1070
spec 5104 4987 5105
subst 5074 5076 5037 5101 5106
refl 5070
law 5108
subst 5073 5069 5037 5107 5109
+ 478 544
+ 468 1060
= 5111 5112
spec 1069 377 1070
spec 5113 4988 5114
subst 5068 5070 5038 5110 5115
refl 5064
law 5117
subst 5067 5063 5038 5116 5118
+ 4991 1
+ 473 1060
= 5120 5121
spec 2079 395 2080
spec 5122 4989 5123
subst 5036 5064 5039 5119 5124
subst 5036 5039 5006 5062 5125
refl 5032
law 5127
subst 5035 5031 5006 5126 5128
+ 4992 1
+ 471 5120
= 5130 5131
spec 2094 4984 2095
spec 5132 4989 5133
subst 5004 5032 5007 5129 5134
subst 5004 5007 4716 5030 5135
refl 5000
law 5137
subst 5003 4999 4716 5136 5138
+ 4993 1
+ 466 5130
= 5140 5141
spec 2139 4985 2140
spec 5142 4989 5143
subst 4998 5000 4717 5139 5144
+ 4986 255
+ 4993 299
= 5147 5140
= 299 1
* 5 77
* 17 105
* 99 106
+ 5151 5152
+ 5150 5153
+ 3246 5154
* 100 5155
* 17 79
* 99 76
* 106 105
+ 5158 5159
+ 5157 5160
+ 3369 5161
* 142 5162
= 5163 1
* 100 3246
* 100 5154
+ 5165 5166
* 142 3369
* 142 5161
+ 5168 5169
= 5170 1
+ 377 5166
+ 468 5169
= 5173 544
= 5169 1
* 100 5150
* 100 5153
+ 5176 5177
* 142 5157
* 142 5160
+ 5179 5180
= 5181 1
+ 380 5177
+ 469 5180
= 5184 599
= 5180 1
* 100 5151
* 100 5152
+ 5187 5188
* 142 5158
* 142 5159
+ 5190 5191
= 5192 1
+ 389 5188
+ 475 5191
= 5195 833
= 5191 1
* 99 3941
* 106 3943
= 5199 3899
refl 5198
law 5201
subst 5200 3941 384 3947 5202
* 4102 106
spec 4187 106 4188
* 261 106
* 335 105
= 5207 3979
refl 5206
law 5209
subst 5208 261 4102 4342 5210
= 1 5207
* 335 1
* 142 3899
= 5213 5214
* 189 1
* 181 46
= 5216 5217
all 5218
spec 73 100 98
spec 5219 99 5220
spec 5215 106 5221
subst 5212 5206 5188 5222 5210
subst 5197 5206 5204 5211 5223
subst 5197 5204 5198 5205 5224
subst 5197 5198 392 5203 5225
refl 5194
law 5227
subst 5196 5188 392 5226 5228
+ 1 5191
= 5192 5230
= 5190 1
* 17 4176
* 99 4178
= 5234 3945
refl 5233
law 5236
subst 5235 4176 388 4181 5237
* 3820 105
spec 3953 105 3960
* 223 105
* 267 76
= 5242 4245
refl 5241
law 5244
subst 5243 223 3820 4072 5245
= 1 5242
* 267 1
* 142 3945
= 5248 5249
spec 5219 17 5220
spec 5250 105 5251
subst 5247 5241 5187 5252 5245
subst 5232 5241 5239 5246 5253
subst 5232 5239 5233 5240 5254
subst 5232 5233 389 5238 5255
refl 5189
law 5257
subst 5231 5187 389 5256 5258
subst 5193 5194 4987 5229 5259
+ 5158 1
* 142 5261
+ 5190 143
= 5262 5263
* 181 8
+ 189 182
= 5265 5266
all 5267
spec 61 100 98
spec 5268 5151 5269
spec 5264 5152 5270
subst 5186 5189 4987 5260 5271
refl 5183
law 5273
subst 5185 5177 4987 5272 5274
+ 1 5180
= 5181 5276
= 5179 1
* 5 3211
* 17 3213
= 5280 57
refl 5279
law 5282
subst 5281 3211 372 3219 5283
* 3369 77
spec 3432 77 3433
* 107 77
* 262 79
= 5288 3246
refl 5287
law 5290
subst 5289 107 3369 3589 5291
= 1 5288
* 262 1
* 142 57
= 5294 5295
spec 5219 5 5220
spec 5296 77 5297
subst 5293 5287 5176 5298 5291
subst 5278 5287 5285 5292 5299
subst 5278 5285 5279 5286 5300
subst 5278 5279 380 5284 5301
refl 5178
law 5303
subst 5277 5176 380 5302 5304
subst 5182 5183 4988 5275 5305
+ 5157 1
* 142 5307
+ 5179 143
= 5308 5309
spec 5268 5150 5269
spec 5310 5153 5311
subst 5175 5178 4988 5306 5312
refl 5172
law 5314
subst 5174 5166 4988 5313 5315
+ 1 5169
= 5170 5317
= 5168 1
* 1 3421
* 5 3423
= 5321 46
refl 5320
law 5323
subst 5322 3421 376 3426 5324
* 3111 79
spec 3225 79 3227
* 101 79
* 147 100
= 5329 3111
refl 5328
law 5331
subst 5330 101 3111 3339 5332
= 1 5329
* 147 1
* 142 46
= 5335 5336
spec 5219 1 5220
spec 5337 79 5338
subst 5334 5328 5165 5339 5332
subst 5319 5328 5326 5333 5340
subst 5319 5326 5320 5327 5341
subst 5319 5320 377 5325 5342
refl 5167
law 5344
subst 5318 5165 377 5343 5345
subst 5171 5172 4989 5316 5346
+ 3369 1
* 142 5348
+ 5168 143
= 5349 5350
spec 5268 3246 5269
spec 5351 5154 5352
subst 5164 5167 4989 5347 5353
= 299 143
= 293 1
+ 5150 5152
+ 3246 5357
+ 5358 5151
+ 5157 5159
+ 3369 5360
+ 5361 5158
= 5362 1
+ 5357 5151
+ 3246 5364
+ 5360 5158
+ 3369 5366
= 5367 5348
= 5366 1
+ 5152 5151
+ 5150 5370
+ 5159 5158
+ 5157 5372
= 5373 5307
+ 5159 1
+ 1 5159
= 5375 5376
spec 15 5152 98
spec 5377 5151 5378
refl 5371
law 5380
subst 5374 5370 5153 5379 5381
+ 5360 1
+ 5157 5375
= 5383 5384
+ 4102 5
+ 5386 1
+ 4102 8
= 5387 5388
all 5389
spec 23 5150 98
spec 5390 5152 5391
spec 5385 5151 5392
subst 5369 5371 5154 5382 5393
refl 5365
law 5395
subst 5368 5364 5154 5394 5396
+ 5361 1
+ 3369 5383
= 5398 5399
+ 3375 5
+ 5401 1
+ 3375 8
= 5402 5403
all 5404
spec 23 3246 98
spec 5405 5357 5406
spec 5400 5151 5407
subst 5363 5365 5155 5397 5408
+ 5358 248
+ 5361 292
= 5411 5398
= 3145 4245
spec 53 105 98
spec 5413 17 5414
refl 5410
law 5416
subst 5412 248 5151 5415 5417
+ 1 292
= 293 5419
= 291 1
+ 5357 3246
+ 5360 3369
= 5423 1
+ 3246 5152
+ 5150 5425
+ 5157 5348
+ 3369 5307
= 5427 5428
+ 4102 1
+ 5 5430
= 5388 5431
all 5432
spec 34 5150 98
spec 5433 3246 5434
spec 5429 5152 5435
+ 5152 3246
+ 5150 5437
+ 5159 3369
+ 5157 5439
= 5440 5307
spec 5377 3246 5378
refl 5438
law 5443
subst 5441 5437 5425 5442 5444
spec 5385 3246 5392
subst 5424 5438 5426 5445 5446
subst 5424 5426 5358 5436 5447
+ 5357 80
+ 5360 107
= 5450 5383
spec 4141 1 4142
refl 5449
law 5453
subst 5451 80 3246 5452 5454
+ 1 107
= 291 5456
= 290 1
+ 5150 245
+ 5157 289
= 5460 5307
= 3403 3979
spec 53 106 98
spec 5462 99 5463
refl 5459
law 5465
subst 5461 245 5152 5464 5466
+ 1 289
= 290 5468
spec 3862 5 3863
refl 246
law 5471
subst 5469 78 5150 5470 5472
subst 5458 5459 5357 5467 5473
refl 247
law 5475
subst 5457 246 5357 5474 5476
subst 5421 5449 5422 5455 5477
subst 5421 5422 5358 5448 5478
refl 249
law 5480
subst 5420 247 5358 5479 5481
subst 5356 5410 5359 5418 5482
subst 5356 5359 5155 5409 5483
refl 255
law 5485
subst 5355 249 5155 5484 5486
subst 5149 5156 4989 5354 5487
refl 5146
law 5489
subst 5148 255 4989 5488 5490
+ 1 299
= 300 5492
= 231 1
* 5 79
* 17 106
* 99 105
+ 5496 5497
+ 5495 5498
+ 3870 5499
* 142 5500
* 106 76
+ 5497 5502
+ 3820 5503
+ 5495 5504
* 181 5505
= 5506 1
* 142 3870
* 142 5499
+ 5508 5509
* 181 5495
* 181 5504
+ 5511 5512
= 5513 1
+ 375 5509
+ 466 5512
= 5516 522
= 5512 1
* 142 5495
* 142 5498
+ 5519 5520
* 181 3820
* 181 5503
+ 5522 5523
= 5524 1
+ 383 5520
+ 471 5523
= 5527 657
= 5523 1
* 142 5496
* 142 5497
+ 5530 5531
* 181 5497
* 181 5502
+ 5533 5534
= 5535 1
+ 387 5531
+ 473 5534
= 5538 741
= 5534 1
* 106 4215
= 5541 3899
refl 3944
law 5543
subst 5542 3943 390 4218 5544
spec 3907 105 3914
* 267 105
* 330 76
= 5548 4245
refl 5547
law 5550
subst 5549 267 3821 4078 5551
= 1 5548
* 330 1
* 181 3899
= 5554 5555
* 210 1
* 202 46
= 5557 5558
all 5559
spec 73 142 98
spec 5560 99 5561
spec 5556 105 5562
subst 5553 5547 5531 5563 5551
subst 5540 5547 3835 5552 5564
subst 5540 3835 3944 5546 5565
subst 5540 3944 395 5545 5566
refl 5537
law 5568
subst 5539 5531 395 5567 5569
+ 1 5534
= 5535 5571
= 5533 1
* 17 335
* 99 3897
= 5575 3945
refl 5574
law 5577
subst 5576 335 386 3901 5578
* 3375 106
spec 4223 106 4224
* 262 106
* 336 105
= 5583 3979
refl 5582
law 5585
subst 5584 262 3375 4336 5586
= 1 5583
* 336 1
* 181 3945
= 5589 5590
spec 5560 17 5561
spec 5591 106 5592
subst 5588 5582 5530 5593 5586
subst 5573 5582 5580 5587 5594
subst 5573 5580 5574 5581 5595
subst 5573 5574 387 5579 5596
refl 5532
law 5598
subst 5572 5530 387 5597 5599
subst 5536 5537 4984 5570 5600
+ 5497 1
* 181 5602
+ 5533 182
= 5603 5604
* 202 8
+ 210 203
= 5606 5607
all 5608
spec 61 142 98
spec 5609 5496 5610
spec 5605 5497 5611
subst 5529 5532 4984 5601 5612
refl 5526
law 5614
subst 5528 5520 4984 5613 5615
+ 1 5523
= 5524 5617
= 5522 1
* 17 3461
= 5620 57
refl 3214
law 5622
subst 5621 3213 378 3464 5623
spec 3177 79 3184
* 147 79
* 342 100
= 5627 3111
refl 5626
law 5629
subst 5628 147 3112 3345 5630
= 1 5627
* 342 1
* 181 57
= 5633 5634
spec 5560 5 5561
spec 5635 79 5636
subst 5632 5626 5519 5637 5630
subst 5619 5626 3126 5631 5638
subst 5619 3126 3214 5625 5639
subst 5619 3214 383 5624 5640
refl 5521
law 5642
subst 5618 5519 383 5641 5643
subst 5525 5526 4985 5616 5644
+ 3820 1
* 181 5646
+ 5522 182
= 5647 5648
spec 5609 5495 5610
spec 5649 5498 5650
subst 5518 5521 4985 5645 5651
refl 5515
law 5653
subst 5517 5509 4985 5652 5654
+ 1 5512
= 5513 5656
= 5511 1
* 1 3163
* 5 3165
= 5660 46
refl 5659
law 5662
subst 5661 3163 374 3171 5663
* 3216 77
spec 3470 77 3471
* 143 77
* 189 79
= 5668 3246
refl 5667
law 5670
subst 5669 143 3216 3583 5671
= 1 5668
spec 5560 1 5561
spec 5218 77 5674
subst 5673 5667 5508 5675 5671
subst 5658 5667 5665 5672 5676
subst 5658 5665 5659 5666 5677
subst 5658 5659 375 5664 5678
refl 5510
law 5680
subst 5657 5508 375 5679 5681
subst 5514 5515 4986 5655 5682
+ 5495 1
* 181 5684
+ 5511 182
= 5685 5686
spec 5609 3870 5610
spec 5687 5499 5688
subst 5507 5510 4986 5683 5689
= 231 182
= 226 1
+ 5495 5496
+ 3870 5693
+ 5694 5497
+ 3820 5497
+ 5495 5696
+ 5697 5502
= 5698 1
+ 5693 5497
+ 3870 5700
+ 5696 5502
+ 5495 5702
= 5703 5684
+ 5696 1
+ 3820 5602
= 5705 5706
+ 3821 5
+ 5708 1
+ 3821 8
= 5709 5710
all 5711
spec 23 5495 98
spec 5712 5496 5713
spec 5707 5497 5714
refl 5701
law 5716
subst 5704 5700 5499 5715 5717
+ 5697 1
+ 5495 5705
= 5719 5720
+ 3820 5
+ 5722 1
+ 3820 8
= 5723 5724
all 5725
spec 23 3870 98
spec 5726 5693 5727
spec 5721 5497 5728
subst 5699 5701 5500 5718 5729
+ 5694 221
+ 5697 225
= 5732 5719
spec 5413 99 5414
refl 5731
law 5735
subst 5733 221 5497 5734 5736
+ 1 225
= 226 5738
= 224 1
+ 3870 5496
+ 5741 5495
+ 5495 5497
+ 5743 3820
= 5744 1
+ 5496 5495
+ 3870 5746
+ 5497 3820
+ 5495 5748
= 5749 5684
+ 1 5497
= 5602 5751
spec 15 5496 98
spec 5752 5495 5753
refl 5747
law 5755
subst 5750 5746 5693 5754 5756
+ 5743 1
+ 5495 5602
= 5758 5759
spec 5726 5496 5727
spec 5760 5495 5761
subst 5745 5747 5694 5757 5762
+ 5741 86
+ 5743 223
= 5765 5758
spec 4141 5 4142
refl 5764
law 5768
subst 5766 86 5495 5767 5769
+ 1 223
= 224 5771
= 222 1
+ 3870 239
+ 5495 221
= 5775 5684
spec 5462 17 5463
refl 5774
law 5778
subst 5776 239 5496 5777 5779
+ 1 221
= 222 5781
spec 3862 1 3863
refl 240
law 5784
subst 5782 87 3870 5783 5785
subst 5773 5774 5741 5780 5786
refl 241
law 5788
subst 5772 240 5741 5787 5789
subst 5740 5764 5742 5770 5790
subst 5740 5742 5694 5763 5791
refl 242
law 5793
subst 5739 241 5694 5792 5794
subst 5692 5731 5695 5737 5795
subst 5692 5695 5500 5730 5796
refl 254
law 5798
subst 5691 242 5500 5797 5799
subst 5494 5501 4986 5690 5800
refl 256
law 5802
subst 5493 254 4986 5801 5803
subst 4983 5146 4990 5491 5804
subst 4983 4990 4717 5145 5805
refl 4980
law 5807
subst 4982 256 4717 5806 5808
+ 1 300
= 301 5810
= 120 1
+ 401 396
spec 4904 396 4905
+ 401 129
+ 404 119
= 5816 1207
spec 4151 106 4152
refl 5815
law 5819
subst 5817 129 396 5818 5820
+ 1 119
= 120 5822
spec 3871 105 3872
refl 168
law 5825
subst 5823 119 401 5824 5826
subst 5812 5815 5813 5821 5827
subst 5812 5813 4374 5814 5828
refl 257
law 5830
subst 5811 168 4374 5829 5831
subst 4710 4980 4718 5809 5832
subst 4710 4718 4382 4979 5833
refl 4707
law 5835
subst 4709 257 4382 5834 5836
+ 1 301
= 302 5838
= 188 1
+ 406 405
spec 4617 405 4618
+ 406 166
+ 480 187
= 5844 1842
spec 4141 76 4142
refl 5843
law 5847
subst 5845 166 405 5846 5848
+ 1 187
= 188 5850
spec 3862 85 3863
refl 167
law 5853
subst 5851 165 406 5852 5854
subst 5840 5843 5841 5849 5855
subst 5840 5841 438 5842 5856
refl 258
law 5858
subst 5839 167 438 5857 5859
subst 4373 4707 4383 5837 5860
subst 4373 4383 448 4706 5861
refl 355
law 5863
subst 4372 258 448 5862 5864
subst 437 2145 464 4370 5865
subst 437 464 434 2144 5866
subst 436 355 434 5867 5864
+ 400 449
+ 397 5869
+ 394 5870
+ 393 5871
+ 391 5872
+ 385 5873
+ 382 5874
+ 381 5875
+ 379 5876
+ 373 5877
+ 403 438
+ 402 5879
+ 401 5880
+ 399 5881
+ 398 5882
+ 396 5883
+ 395 5884
+ 392 5885
+ 389 5886
+ 387 5887
+ 383 5888
+ 380 5889
+ 377 5890
+ 375 5891
+ 5878 5892
+ 498 501
+ 402 5894
+ 497 5895
+ 496 5896
+ 495 5897
+ 395 5898
+ 494 5899
+ 493 5900
+ 492 5901
+ 383 5902
+ 499 481
+ 405 5904
+ 404 5905
+ 388 5906
+ 403 5907
+ 401 5908
+ 478 5909
+ 476 5910
+ 475 5911
+ 473 5912
+ 471 5913
+ 469 5914
+ 468 5915
+ 466 5916
+ 5903 5917
= 5918 1
+ 5877 5892
+ 373 5920
+ 5902 5917
+ 383 5922
= 5923 520
= 5922 1
+ 377 430
+ 375 5926
+ 379 5927
+ 469 587
+ 468 5929
+ 466 5930
+ 492 5931
= 5932 1
+ 379 5926
+ 375 5934
+ 492 5930
+ 466 5936
= 5937 522
+ 492 544
+ 468 597
= 5939 5940
spec 2919 377 2920
spec 5941 430 5942
refl 5935
law 5944
subst 5938 5934 432 5943 5945
+ 492 522
+ 466 597
= 5947 5948
spec 2919 375 2920
spec 5949 5926 5950
subst 5933 5935 433 5946 5951
+ 5876 5892
+ 379 5953
+ 5901 5917
+ 492 5955
= 5956 597
= 5955 1
+ 380 428
+ 377 5959
+ 375 5960
+ 381 5961
+ 469 586
+ 468 5963
+ 466 5964
+ 493 5965
= 5966 1
+ 381 5960
+ 375 5968
+ 493 5964
+ 466 5970
= 5971 522
= 5970 1
+ 381 5959
+ 377 5974
+ 493 5963
+ 468 5976
= 5977 544
+ 493 599
+ 469 653
= 5979 5980
* 99 525
+ 5982 8
+ 5982 1
+ 5 5984
= 5983 5985
all 5986
spec 34 381 98
spec 5987 380 5988
spec 5981 428 5989
refl 5975
law 5991
subst 5978 5974 430 5990 5992
+ 493 544
+ 468 653
= 5994 5995
spec 5987 377 5988
spec 5996 5959 5997
subst 5973 5975 5926 5993 5998
refl 5969
law 6000
subst 5972 5968 5926 5999 6001
+ 493 522
+ 466 653
= 6003 6004
spec 5987 375 5988
spec 6005 5960 6006
subst 5967 5969 5927 6002 6007
+ 5875 5892
+ 381 6009
+ 5900 5917
+ 493 6011
= 6012 653
= 6011 1
+ 380 427
+ 377 6015
+ 375 6016
+ 382 6017
+ 469 585
+ 468 6019
+ 466 6020
+ 494 6021
= 6022 1
+ 382 6016
+ 375 6024
+ 494 6020
+ 466 6026
= 6027 522
= 6026 1
+ 382 6015
+ 377 6030
+ 494 6019
+ 468 6032
= 6033 544
+ 494 599
+ 469 655
= 6035 6036
spec 2949 380 2950
spec 6037 427 6038
refl 6031
law 6040
subst 6034 6030 5959 6039 6041
+ 494 544
+ 468 655
= 6043 6044
spec 2949 377 2950
spec 6045 6015 6046
subst 6029 6031 5960 6042 6047
refl 6025
law 6049
subst 6028 6024 5960 6048 6050
+ 494 522
+ 466 655
= 6052 6053
spec 2949 375 2950
spec 6054 6016 6055
subst 6023 6025 5961 6051 6056
+ 5874 5892
+ 382 6058
+ 5899 5917
+ 494 6060
= 6061 655
= 6060 1
+ 383 425
+ 380 6064
+ 377 6065
+ 375 6066
+ 385 6067
+ 471 583
+ 469 6069
+ 468 6070
+ 466 6071
+ 395 6072
= 6073 1
+ 385 6066
+ 375 6075
+ 395 6071
+ 466 6077
= 6078 522
= 6077 1
+ 385 6065
+ 377 6081
+ 395 6070
+ 468 6083
= 6084 544
= 6083 1
+ 385 6064
+ 380 6087
+ 395 6069
+ 469 6089
= 6090 599
+ 395 657
+ 471 739
= 6092 6093
spec 2212 383 2213
spec 6094 425 6095
refl 6088
law 6097
subst 6091 6087 427 6096 6098
+ 395 599
+ 469 739
= 6100 6101
spec 2212 380 2213
spec 6102 6064 6103
subst 6086 6088 6015 6099 6104
refl 6082
law 6106
subst 6085 6081 6015 6105 6107
+ 395 544
+ 468 739
= 6109 6110
spec 2212 377 2213
spec 6111 6065 6112
subst 6080 6082 6016 6108 6113
refl 6076
law 6115
subst 6079 6075 6016 6114 6116
+ 395 522
+ 466 739
= 6118 6119
spec 2212 375 2213
spec 6120 6066 6121
subst 6074 6076 6017 6117 6122
+ 5873 5892
+ 385 6124
+ 5898 5917
+ 395 6126
= 6127 739
= 6126 1
+ 389 422
+ 387 6130
+ 383 6131
+ 380 6132
+ 377 6133
+ 375 6134
+ 391 6135
+ 475 580
+ 473 6137
+ 471 6138
+ 469 6139
+ 468 6140
+ 466 6141
+ 495 6142
= 6143 1
+ 391 6134
+ 375 6145
+ 495 6141
+ 466 6147
= 6148 522
= 6147 1
+ 391 6133
+ 377 6151
+ 495 6140
+ 468 6153
= 6154 544
= 6153 1
+ 391 6132
+ 380 6157
+ 495 6139
+ 469 6159
= 6160 599
= 6159 1
+ 391 6131
+ 383 6163
+ 495 6138
+ 471 6165
= 6166 657
= 6165 1
+ 391 6130
+ 387 6169
+ 495 6137
+ 473 6171
= 6172 741
+ 495 833
+ 475 932
= 6174 6175
spec 2285 389 2286
spec 6176 422 6177
refl 6170
law 6179
subst 6173 6169 424 6178 6180
+ 495 741
+ 473 932
= 6182 6183
spec 2285 387 2286
spec 6184 6130 6185
subst 6168 6170 425 6181 6186
refl 6164
law 6188
subst 6167 6163 425 6187 6189
+ 495 657
+ 471 932
= 6191 6192
spec 2285 383 2286
spec 6193 6131 6194
subst 6162 6164 6064 6190 6195
refl 6158
law 6197
subst 6161 6157 6064 6196 6198
+ 495 599
+ 469 932
= 6200 6201
spec 2285 380 2286
spec 6202 6132 6203
subst 6156 6158 6065 6199 6204
refl 6152
law 6206
subst 6155 6151 6065 6205 6207
+ 495 544
+ 468 932
= 6209 6210
spec 2285 377 2286
spec 6211 6133 6212
subst 6150 6152 6066 6208 6213
refl 6146
law 6215
subst 6149 6145 6066 6214 6216
+ 495 522
+ 466 932
= 6218 6219
spec 2285 375 2286
spec 6220 6134 6221
subst 6144 6146 6067 6217 6222
+ 5872 5892
+ 391 6224
+ 5897 5917
+ 495 6226
= 6227 932
= 6226 1
+ 392 420
+ 389 6230
+ 387 6231
+ 383 6232
+ 380 6233
+ 377 6234
+ 375 6235
+ 393 6236
+ 476 578
+ 475 6238
+ 473 6239
+ 471 6240
+ 469 6241
+ 468 6242
+ 466 6243
+ 496 6244
= 6245 1
+ 393 6235
+ 375 6247
+ 496 6243
+ 466 6249
= 6250 522
= 6249 1
+ 393 6234
+ 377 6253
+ 496 6242
+ 468 6255
= 6256 544
= 6255 1
+ 393 6233
+ 380 6259
+ 496 6241
+ 469 6261
= 6262 599
= 6261 1
+ 393 6232
+ 383 6265
+ 496 6240
+ 471 6267
= 6268 657
= 6267 1
+ 393 6231
+ 387 6271
+ 496 6239
+ 473 6273
= 6274 741
= 6273 1
+ 393 6230
+ 389 6277
+ 496 6238
+ 475 6279
= 6280 833
+ 496 934
+ 476 1056
= 6282 6283
spec 2358 392 2359
spec 6284 420 6285
refl 6278
law 6287
subst 6281 6277 422 6286 6288
+ 496 833
+ 475 1056
= 6290 6291
spec 2358 389 2359
spec 6292 6230 6293
subst 6276 6278 6130 6289 6294
refl 6272
law 6296
subst 6275 6271 6130 6295 6297
+ 496 741
+ 473 1056
= 6299 6300
spec 2358 387 2359
spec 6301 6231 6302
subst 6270 6272 6131 6298 6303
refl 6266
law 6305
subst 6269 6265 6131 6304 6306
+ 496 657
+ 471 1056
= 6308 6309
spec 2358 383 2359
spec 6310 6232 6311
subst 6264 6266 6132 6307 6312
refl 6260
law 6314
subst 6263 6259 6132 6313 6315
+ 496 599
+ 469 1056
= 6317 6318
spec 2358 380 2359
spec 6319 6233 6320
subst 6258 6260 6133 6316 6321
refl 6254
law 6323
subst 6257 6253 6133 6322 6324
+ 496 544
+ 468 1056
= 6326 6327
spec 2358 377 2359
spec 6328 6234 6329
subst 6252 6254 6134 6325 6330
refl 6248
law 6332
subst 6251 6247 6134 6331 6333
+ 496 522
+ 466 1056
= 6335 6336
spec 2358 375 2359
spec 6337 6235 6338
subst 6246 6248 6135 6334 6339
+ 5871 5892
+ 393 6341
+ 5896 5917
+ 496 6343
= 6344 1056
= 6343 1
+ 392 419
+ 389 6347
+ 387 6348
+ 383 6349
+ 380 6350
+ 377 6351
+ 375 6352
+ 394 6353
+ 476 577
+ 475 6355
+ 473 6356
+ 471 6357
+ 469 6358
+ 468 6359
+ 466 6360
+ 497 6361
= 6362 1
+ 394 6352
+ 375 6364
+ 497 6360
+ 466 6366
= 6367 522
= 6366 1
+ 394 6351
+ 377 6370
+ 497 6359
+ 468 6372
= 6373 544
= 6372 1
+ 394 6350
+ 380 6376
+ 497 6358
+ 469 6378
= 6379 599
= 6378 1
+ 394 6349
+ 383 6382
+ 497 6357
+ 471 6384
= 6385 657
= 6384 1
+ 394 6348
+ 387 6388
+ 497 6356
+ 473 6390
= 6391 741
= 6390 1
+ 394 6347
+ 389 6394
+ 497 6355
+ 475 6396
= 6397 833
+ 497 934
+ 476 1058
= 6399 6400
spec 2431 392 2432
spec 6401 419 6402
refl 6395
law 6404
subst 6398 6394 6230 6403 6405
+ 497 833
+ 475 1058
= 6407 6408
spec 2431 389 2432
spec 6409 6347 6410
subst 6393 6395 6231 6406 6411
refl 6389
law 6413
subst 6392 6388 6231 6412 6414
+ 497 741
+ 473 1058
= 6416 6417
spec 2431 387 2432
spec 6418 6348 6419
subst 6387 6389 6232 6415 6420
refl 6383
law 6422
subst 6386 6382 6232 6421 6423
+ 497 657
+ 471 1058
= 6425 6426
spec 2431 383 2432
spec 6427 6349 6428
subst 6381 6383 6233 6424 6429
refl 6377
law 6431
subst 6380 6376 6233 6430 6432
+ 497 599
+ 469 1058
= 6434 6435
spec 2431 380 2432
spec 6436 6350 6437
subst 6375 6377 6234 6433 6438
refl 6371
law 6440
subst 6374 6370 6234 6439 6441
+ 497 544
+ 468 1058
= 6443 6444
spec 2431 377 2432
spec 6445 6351 6446
subst 6369 6371 6235 6442 6447
refl 6365
law 6449
subst 6368 6364 6235 6448 6450
+ 497 522
+ 466 1058
= 6452 6453
spec 2431 375 2432
spec 6454 6352 6455
subst 6363 6365 6236 6451 6456
+ 5870 5892
+ 394 6458
+ 5895 5917
+ 497 6460
= 6461 1058
= 6460 1
+ 396 416
+ 395 6464
+ 392 6465
+ 389 6466
+ 387 6467
+ 383 6468
+ 380 6469
+ 377 6470
+ 375 6471
+ 397 6472
+ 401 574
+ 478 6474
+ 476 6475
+ 475 6476
+ 473 6477
+ 471 6478
+ 469 6479
+ 468 6480
+ 466 6481
+ 402 6482
= 6483 1
+ 397 6471
+ 375 6485
+ 402 6481
+ 466 6487
= 6488 522
= 6487 1
+ 397 6470
+ 377 6491
+ 402 6480
+ 468 6493
= 6494 544
= 6493 1
+ 397 6469
+ 380 6497
+ 402 6479
+ 469 6499
= 6500 599
= 6499 1
+ 397 6468
+ 383 6503
+ 402 6478
+ 471 6505
= 6506 657
= 6505 1
+ 397 6467
+ 387 6509
+ 402 6477
+ 473 6511
= 6512 741
= 6511 1
+ 397 6466
+ 389 6515
+ 402 6476
+ 475 6517
= 6518 833
= 6517 1
+ 397 6465
+ 392 6521
+ 402 6475
+ 476 6523
= 6524 934
= 6523 1
+ 397 6464
+ 395 6527
+ 402 6474
+ 478 6529
= 6530 1060
+ 402 1203
+ 401 1362
= 6532 6533
spec 2502 396 2503
spec 6534 416 6535
refl 6528
law 6537
subst 6531 6527 418 6536 6538
+ 402 1060
+ 478 1362
= 6540 6541
spec 2502 395 2503
spec 6542 6464 6543
subst 6526 6528 419 6539 6544
refl 6522
law 6546
subst 6525 6521 419 6545 6547
+ 402 934
+ 476 1362
= 6549 6550
spec 2502 392 2503
spec 6551 6465 6552
subst 6520 6522 6347 6548 6553
refl 6516
law 6555
subst 6519 6515 6347 6554 6556
+ 402 833
+ 475 1362
= 6558 6559
spec 2502 389 2503
spec 6560 6466 6561
subst 6514 6516 6348 6557 6562
refl 6510
law 6564
subst 6513 6509 6348 6563 6565
+ 402 741
+ 473 1362
= 6567 6568
spec 2502 387 2503
spec 6569 6467 6570
subst 6508 6510 6349 6566 6571
refl 6504
law 6573
subst 6507 6503 6349 6572 6574
+ 402 657
+ 471 1362
= 6576 6577
spec 2502 383 2503
spec 6578 6468 6579
subst 6502 6504 6350 6575 6580
refl 6498
law 6582
subst 6501 6497 6350 6581 6583
+ 402 599
+ 469 1362
= 6585 6586
spec 2502 380 2503
spec 6587 6469 6588
subst 6496 6498 6351 6584 6589
refl 6492
law 6591
subst 6495 6491 6351 6590 6592
+ 402 544
+ 468 1362
= 6594 6595
spec 2502 377 2503
spec 6596 6470 6597
subst 6490 6492 6352 6593 6598
refl 6486
law 6600
subst 6489 6485 6352 6599 6601
+ 402 522
+ 466 1362
= 6603 6604
spec 2502 375 2503
spec 6605 6471 6606
subst 6484 6486 6353 6602 6607
+ 5869 5892
+ 397 6609
+ 5894 5917
+ 402 6611
= 6612 1362
= 6611 1
+ 399 413
+ 398 6615
+ 396 6616
+ 395 6617
+ 392 6618
+ 389 6619
+ 387 6620
+ 383 6621
+ 380 6622
+ 377 6623
+ 375 6624
+ 400 6625
+ 388 571
+ 403 6627
+ 401 6628
+ 478 6629
+ 476 6630
+ 475 6631
+ 473 6632
+ 471 6633
+ 469 6634
+ 468 6635
+ 466 6636
+ 498 6637
= 6638 1
+ 400 6624
+ 375 6640
+ 498 6636
+ 466 6642
= 6643 522
= 6642 1
+ 400 6623
+ 377 6646
+ 498 6635
+ 468 6648
= 6649 544
= 6648 1
+ 400 6622
+ 380 6652
+ 498 6634
+ 469 6654
= 6655 599
= 6654 1
+ 400 6621
+ 383 6658
+ 498 6633
+ 471 6660
= 6661 657
= 6660 1
+ 400 6620
+ 387 6664
+ 498 6632
+ 473 6666
= 6667 741
= 6666 1
+ 400 6619
+ 389 6670
+ 498 6631
+ 475 6672
= 6673 833
= 6672 1
+ 400 6618
+ 392 6676
+ 498 6630
+ 476 6678
= 6679 934
= 6678 1
+ 400 6617
+ 395 6682
+ 498 6629
+ 478 6684
= 6685 1060
= 6684 1
+ 400 6616
+ 396 6688
+ 498 6628
+ 401 6690
= 6691 1203
= 6690 1
+ 400 6615
+ 398 6694
+ 498 6627
+ 403 6696
= 6697 1369
spec 2648 413 2655
refl 6695
law 6700
subst 6698 6694 415 6699 6701
spec 3706 6615 3707
subst 6693 6695 416 6702 6703
refl 6689
law 6705
subst 6692 6688 416 6704 6706
+ 498 1203
+ 401 1378
= 6708 6709
spec 2653 396 2654
spec 6710 6616 6711
subst 6687 6689 6464 6707 6712
refl 6683
law 6714
subst 6686 6682 6464 6713 6715
+ 498 1060
+ 478 1378
= 6717 6718
spec 2653 395 2654
spec 6719 6617 6720
subst 6681 6683 6465 6716 6721
refl 6677
law 6723
subst 6680 6676 6465 6722 6724
+ 498 934
+ 476 1378
= 6726 6727
spec 2653 392 2654
spec 6728 6618 6729
subst 6675 6677 6466 6725 6730
refl 6671
law 6732
subst 6674 6670 6466 6731 6733
+ 498 833
+ 475 1378
= 6735 6736
spec 2653 389 2654
spec 6737 6619 6738
subst 6669 6671 6467 6734 6739
refl 6665
law 6741
subst 6668 6664 6467 6740 6742
+ 498 741
+ 473 1378
= 6744 6745
spec 2653 387 2654
spec 6746 6620 6747
subst 6663 6665 6468 6743 6748
refl 6659
law 6750
subst 6662 6658 6468 6749 6751
+ 498 657
+ 471 1378
= 6753 6754
spec 2653 383 2654
spec 6755 6621 6756
subst 6657 6659 6469 6752 6757
refl 6653
law 6759
subst 6656 6652 6469 6758 6760
+ 498 599
+ 469 1378
= 6762 6763
spec 2653 380 2654
spec 6764 6622 6765
subst 6651 6653 6470 6761 6766
refl 6647
law 6768
subst 6650 6646 6470 6767 6769
+ 498 544
+ 468 1378
= 6771 6772
spec 2653 377 2654
spec 6773 6623 6774
subst 6645 6647 6471 6770 6775
refl 6641
law 6777
subst 6644 6640 6471 6776 6778
+ 498 522
+ 466 1378
= 6780 6781
spec 2653 375 2654
spec 6782 6624 6783
subst 6639 6641 6472 6779 6784
+ 449 5892
+ 400 6786
+ 501 5917
+ 498 6788
= 6789 1378
= 6788 1
+ 403 409
+ 402 6792
+ 401 6793
+ 399 6794
+ 398 6795
+ 396 6796
+ 395 6797
+ 392 6798
+ 389 6799
+ 387 6800
+ 383 6801
+ 380 6802
+ 377 6803
+ 375 6804
+ 404 6805
+ 499 567
+ 405 6807
+ 404 6808
+ 388 6809
+ 403 6810
+ 401 6811
+ 478 6812
+ 476 6813
+ 475 6814
+ 473 6815
+ 471 6816
+ 469 6817
+ 468 6818
+ 466 6819
+ 407 6820
= 6821 1
+ 404 6804
+ 375 6823
+ 407 6819
+ 466 6825
= 6826 522
= 6825 1
+ 404 6803
+ 377 6829
+ 407 6818
+ 468 6831
= 6832 544
= 6831 1
+ 404 6802
+ 380 6835
+ 407 6817
+ 469 6837
= 6838 599
= 6837 1
+ 404 6801
+ 383 6841
+ 407 6816
+ 471 6843
= 6844 657
= 6843 1
+ 404 6800
+ 387 6847
+ 407 6815
+ 473 6849
= 6850 741
= 6849 1
+ 404 6799
+ 389 6853
+ 407 6814
+ 475 6855
= 6856 833
= 6855 1
+ 404 6798
+ 392 6859
+ 407 6813
+ 476 6861
= 6862 934
= 6861 1
+ 404 6797
+ 395 6865
+ 407 6812
+ 478 6867
= 6868 1060
= 6867 1
+ 404 6796
+ 396 6871
+ 407 6811
+ 401 6873
= 6874 1203
= 6873 1
+ 404 6795
+ 398 6877
+ 407 6810
+ 403 6879
= 6880 1369
= 6879 1
+ 404 6794
+ 399 6883
+ 407 6809
+ 388 6885
= 6886 1376
= 6885 1
+ 404 6793
+ 401 6889
+ 407 6808
+ 404 6891
= 6892 1207
= 6891 1
+ 404 6792
+ 402 6895
+ 407 6807
+ 405 6897
= 6898 1604
+ 407 1611
+ 499 1383
= 6900 6901
+ 500 8
+ 5 3023
= 6903 6904
all 6905
spec 34 404 98
spec 6906 403 6907
spec 6902 409 6908
refl 6896
law 6910
subst 6899 6895 411 6909 6911
+ 407 1604
+ 405 1383
= 6913 6914
spec 6906 402 6907
spec 6915 6792 6916
subst 6894 6896 412 6912 6917
refl 6890
law 6919
subst 6893 6889 412 6918 6920
+ 407 1207
+ 404 1383
= 6922 6923
spec 6906 401 6907
spec 6924 6793 6925
subst 6888 6890 413 6921 6926
refl 6884
law 6928
subst 6887 6883 413 6927 6929
+ 407 1376
+ 388 1383
= 6931 6932
spec 6906 399 6907
spec 6933 6794 6934
subst 6882 6884 6615 6930 6935
refl 6878
law 6937
subst 6881 6877 6615 6936 6938
+ 407 1369
+ 403 1383
= 6940 6941
spec 6906 398 6907
spec 6942 6795 6943
subst 6876 6878 6616 6939 6944
refl 6872
law 6946
subst 6875 6871 6616 6945 6947
+ 407 1203
+ 401 1383
= 6949 6950
spec 6906 396 6907
spec 6951 6796 6952
subst 6870 6872 6617 6948 6953
refl 6866
law 6955
subst 6869 6865 6617 6954 6956
+ 407 1060
+ 478 1383
= 6958 6959
spec 6906 395 6907
spec 6960 6797 6961
subst 6864 6866 6618 6957 6962
refl 6860
law 6964
subst 6863 6859 6618 6963 6965
+ 407 934
+ 476 1383
= 6967 6968
spec 6906 392 6907
spec 6969 6798 6970
subst 6858 6860 6619 6966 6971
refl 6854
law 6973
subst 6857 6853 6619 6972 6974
+ 407 833
+ 475 1383
= 6976 6977
spec 6906 389 6907
spec 6978 6799 6979
subst 6852 6854 6620 6975 6980
refl 6848
law 6982
subst 6851 6847 6620 6981 6983
+ 407 741
+ 473 1383
= 6985 6986
spec 6906 387 6907
spec 6987 6800 6988
subst 6846 6848 6621 6984 6989
refl 6842
law 6991
subst 6845 6841 6621 6990 6992
+ 407 657
+ 471 1383
= 6994 6995
spec 6906 383 6907
spec 6996 6801 6997
subst 6840 6842 6622 6993 6998
refl 6836
law 7000
subst 6839 6835 6622 6999 7001
+ 407 599
+ 469 1383
= 7003 7004
spec 6906 380 6907
spec 7005 6802 7006
subst 6834 6836 6623 7002 7007
refl 6830
law 7009
subst 6833 6829 6623 7008 7010
+ 407 544
+ 468 1383
= 7012 7013
spec 6906 377 6907
spec 7014 6803 7015
subst 6828 6830 6624 7011 7016
refl 6824
law 7018
subst 6827 6823 6624 7017 7019
+ 407 522
+ 466 1383
= 7021 7022
spec 6906 375 6907
spec 7023 6804 7024
subst 6822 6824 6625 7020 7025
+ 407 5892
+ 404 7027
+ 500 5917
+ 407 7029
= 7030 1383
= 7029 1
+ 407 5891
+ 375 7033
+ 500 5916
+ 466 7035
= 7036 522
= 7035 1
+ 407 5890
+ 377 7039
+ 500 5915
+ 468 7041
= 7042 544
= 7041 1
+ 407 5889
+ 380 7045
+ 500 5914
+ 469 7047
= 7048 599
= 7047 1
+ 407 5888
+ 383 7051
+ 500 5913
+ 471 7053
= 7054 657
= 7053 1
+ 407 5887
+ 387 7057
+ 500 5912
+ 473 7059
= 7060 741
= 7059 1
+ 407 5886
+ 389 7063
+ 500 5911
+ 475 7065
= 7066 833
= 7065 1
+ 407 5885
+ 392 7069
+ 500 5910
+ 476 7071
= 7072 934
= 7071 1
+ 407 5884
+ 395 7075
+ 500 5909
+ 478 7077
= 7078 1060
= 7077 1
+ 407 5883
+ 396 7081
+ 500 5908
+ 401 7083
= 7084 1203
= 7083 1
+ 407 5882
+ 398 7087
+ 500 5907
+ 403 7089
= 7090 1369
= 7089 1
+ 407 5881
+ 399 7093
+ 500 5906
+ 388 7095
= 7096 1376
= 7095 1
+ 407 5880
+ 401 7099
+ 500 5905
+ 404 7101
= 7102 1207
= 7101 1
+ 407 5879
+ 402 7105
+ 500 5904
+ 405 7107
= 7108 1604
= 7107 1
+ 407 438
+ 403 7111
+ 500 481
+ 499 7113
= 7114 1611
= 7113 1
+ 407 406
+ 405 7117
+ 500 480
+ 479 7119
= 7120 1614
spec 3025 406 3026
refl 7118
law 7123
subst 7121 7117 408 7122 7124
+ 500 1614
+ 479 3023
= 7126 7127
spec 3039 405 3040
spec 7128 406 7129
subst 7116 7118 409 7125 7130
refl 7112
law 7132
subst 7115 7111 409 7131 7133
+ 500 1611
+ 499 3023
= 7135 7136
spec 3039 403 3040
spec 7137 438 7138
subst 7110 7112 6792 7134 7139
refl 7106
law 7141
subst 7109 7105 6792 7140 7142
spec 3033 5879 3041
subst 7104 7106 6793 7143 7144
refl 7100
law 7146
subst 7103 7099 6793 7145 7147
+ 500 1207
+ 404 3023
= 7149 7150
spec 3039 401 3040
spec 7151 5880 7152
subst 7098 7100 6794 7148 7153
refl 7094
law 7155
subst 7097 7093 6794 7154 7156
+ 500 1376
= 7158 3066
spec 3039 399 3040
spec 7159 5881 7160
subst 7092 7094 6795 7157 7161
refl 7088
law 7163
subst 7091 7087 6795 7162 7164
+ 500 1369
+ 403 3023
= 7166 7167
spec 3039 398 3040
spec 7168 5882 7169
subst 7086 7088 6796 7165 7170
refl 7082
law 7172
subst 7085 7081 6796 7171 7173
+ 500 1203
+ 401 3023
= 7175 7176
spec 3039 396 3040
spec 7177 5883 7178
subst 7080 7082 6797 7174 7179
refl 7076
law 7181
subst 7079 7075 6797 7180 7182
+ 500 1060
+ 478 3023
= 7184 7185
spec 3039 395 3040
spec 7186 5884 7187
subst 7074 7076 6798 7183 7188
refl 7070
law 7190
subst 7073 7069 6798 7189 7191
+ 500 934
+ 476 3023
= 7193 7194
spec 3039 392 3040
spec 7195 5885 7196
subst 7068 7070 6799 7192 7197
refl 7064
law 7199
subst 7067 7063 6799 7198 7200
+ 500 833
+ 475 3023
= 7202 7203
spec 3039 389 3040
spec 7204 5886 7205
subst 7062 7064 6800 7201 7206
refl 7058
law 7208
subst 7061 7057 6800 7207 7209
+ 500 741
+ 473 3023
= 7211 7212
spec 3039 387 3040
spec 7213 5887 7214
subst 7056 7058 6801 7210 7215
refl 7052
law 7217
subst 7055 7051 6801 7216 7218
+ 500 657
+ 471 3023
= 7220 7221
spec 3039 383 3040
spec 7222 5888 7223
subst 7050 7052 6802 7219 7224
refl 7046
law 7226
subst 7049 7045 6802 7225 7227
+ 500 599
+ 469 3023
= 7229 7230
spec 3039 380 3040
spec 7231 5889 7232
subst 7044 7046 6803 7228 7233
refl 7040
law 7235
subst 7043 7039 6803 7234 7236
+ 500 544
+ 468 3023
= 7238 7239
spec 3039 377 3040
spec 7240 5890 7241
subst 7038 7040 6804 7237 7242
refl 7034
law 7244
subst 7037 7033 6804 7243 7245
+ 500 522
+ 466 3023
= 7247 7248
spec 3039 375 3040
spec 7249 5891 7250
subst 7032 7034 6805 7246 7251
refl 7028
law 7253
subst 7031 7027 6805 7252 7254
+ 501 1
+ 407 3023
= 7256 7257
+ 500 5
+ 7259 1
= 7260 6903
all 7261
spec 23 404 98
spec 7262 407 7263
spec 7258 5892 7264
subst 6791 7028 6806 7255 7265
subst 6791 6806 6625 7026 7266
refl 6787
law 7268
subst 6790 6786 6625 7267 7269
+ 5894 1
+ 498 7256
= 7271 7272
spec 2794 449 2795
spec 7273 5892 7274
subst 6614 6787 6626 7270 7275
subst 6614 6626 6472 6785 7276
refl 6610
law 7278
subst 6613 6609 6472 7277 7279
+ 5895 1
+ 402 7271
= 7281 7282
spec 2824 5869 2825
spec 7283 5892 7284
subst 6463 6610 6473 7280 7285
subst 6463 6473 6353 6608 7286
refl 6459
law 7288
subst 6462 6458 6353 7287 7289
+ 5896 1
+ 497 7281
= 7291 7292
spec 2839 5870 2840
spec 7293 5892 7294
subst 6346 6459 6354 7290 7295
subst 6346 6354 6236 6457 7296
refl 6342
law 7298
subst 6345 6341 6236 7297 7299
+ 5897 1
+ 496 7291
= 7301 7302
spec 2854 5871 2855
spec 7303 5892 7304
subst 6229 6342 6237 7300 7305
subst 6229 6237 6135 6340 7306
refl 6225
law 7308
subst 6228 6224 6135 7307 7309
+ 5898 1
+ 495 7301
= 7311 7312
spec 2869 5872 2870
spec 7313 5892 7314
subst 6129 6225 6136 7310 7315
subst 6129 6136 6067 6223 7316
refl 6125
law 7318
subst 6128 6124 6067 7317 7319
+ 5899 1
+ 395 7311
= 7321 7322
spec 2884 5873 2885
spec 7323 5892 7324
subst 6063 6125 6068 7320 7325
subst 6063 6068 6017 6123 7326
refl 6059
law 7328
subst 6062 6058 6017 7327 7329
+ 5900 1
+ 494 7321
= 7331 7332
spec 3086 5874 3087
spec 7333 5892 7334
subst 6014 6059 6018 7330 7335
subst 6014 6018 5961 6057 7336
refl 6010
law 7338
subst 6013 6009 5961 7337 7339
+ 5901 1
+ 493 7331
= 7341 7342
+ 5982 5
+ 7344 1
= 7345 5983
all 7346
spec 23 381 98
spec 7347 5875 7348
spec 7343 5892 7349
subst 5958 6010 5962 7340 7350
subst 5958 5962 5927 6008 7351
refl 5954
law 7353
subst 5957 5953 5927 7352 7354
+ 5902 1
+ 492 7341
= 7356 7357
spec 3101 5876 3102
spec 7358 5892 7359
subst 5925 5954 5928 7355 7360
subst 5925 5928 433 5952 7361
refl 5921
law 7363
subst 5924 5920 433 7362 7364
+ 5903 1
+ 383 7356
= 7366 7367
+ 471 5
+ 7369 1
+ 471 8
= 7370 7371
all 7372
spec 23 373 98
spec 7373 5877 7374
spec 7368 5892 7375
subst 5919 5921 434 7365 7376
+ 5878 283
+ 5903 352
= 7379 7366
= 352 1
+ 401 402
+ 399 7382
+ 396 7383
+ 395 7384
+ 392 7385
+ 389 7386
+ 387 7387
+ 398 5879
+ 383 7389
+ 380 7390
+ 377 7391
+ 375 7392
+ 7388 7393
+ 404 405
+ 388 7395
+ 401 7396
+ 478 7397
+ 476 7398
+ 475 7399
+ 473 7400
+ 403 5904
+ 471 7402
+ 469 7403
+ 468 7404
+ 466 7405
+ 7401 7406
= 7407 1
+ 383 5887
+ 380 7409
+ 377 7410
+ 375 7411
+ 387 7412
+ 471 5912
+ 469 7414
+ 468 7415
+ 466 7416
+ 473 7417
= 7418 1
+ 387 7411
+ 375 7420
+ 473 7416
+ 466 7422
= 7423 522
= 7422 1
+ 387 7410
+ 377 7426
+ 473 7415
+ 468 7428
= 7429 544
= 7428 1
+ 387 7409
+ 380 7432
+ 473 7414
+ 469 7434
= 7435 599
+ 473 657
+ 471 741
= 7437 7438
spec 750 383 751
spec 7439 5887 7440
refl 7433
law 7442
subst 7436 7432 5889 7441 7443
spec 5051 7409 5052
subst 7431 7433 5890 7444 7445
refl 7427
law 7447
subst 7430 7426 5890 7446 7448
spec 5059 7410 5060
subst 7425 7427 5891 7449 7450
refl 7421
law 7452
subst 7424 7420 5891 7451 7453
+ 473 522
+ 466 741
= 7455 7456
spec 750 375 751
spec 7457 7411 7458
subst 7419 7421 5892 7454 7459
+ 7387 7393
+ 387 7461
+ 7400 7406
+ 473 7463
= 7464 741
= 7463 1
+ 383 5886
+ 380 7467
+ 377 7468
+ 375 7469
+ 389 7470
+ 471 5911
+ 469 7472
+ 468 7473
+ 466 7474
+ 475 7475
= 7476 1
+ 389 7469
+ 375 7478
+ 475 7474
+ 466 7480
= 7481 522
= 7480 1
+ 389 7468
+ 377 7484
+ 475 7473
+ 468 7486
= 7487 544
= 7486 1
+ 389 7467
+ 380 7490
+ 475 7472
+ 469 7492
= 7493 599
+ 475 657
+ 471 833
= 7495 7496
spec 842 383 843
spec 7497 5886 7498
refl 7491
law 7500
subst 7494 7490 7409 7499 7501
+ 475 599
+ 469 833
= 7503 7504
spec 842 380 843
spec 7505 7467 7506
subst 7489 7491 7410 7502 7507
refl 7485
law 7509
subst 7488 7484 7410 7508 7510
+ 475 544
+ 468 833
= 7512 7513
spec 842 377 843
spec 7514 7468 7515
subst 7483 7485 7411 7511 7516
refl 7479
law 7518
subst 7482 7478 7411 7517 7519
+ 475 522
+ 466 833
= 7521 7522
spec 842 375 843
spec 7523 7469 7524
subst 7477 7479 7412 7520 7525
+ 7386 7393
+ 389 7527
+ 7399 7406
+ 475 7529
= 7530 833
= 7529 1
+ 383 5885
+ 380 7533
+ 377 7534
+ 375 7535
+ 392 7536
+ 471 5910
+ 469 7538
+ 468 7539
+ 466 7540
+ 476 7541
= 7542 1
+ 392 7535
+ 375 7544
+ 476 7540
+ 466 7546
= 7547 522
= 7546 1
+ 392 7534
+ 377 7550
+ 476 7539
+ 468 7552
= 7553 544
= 7552 1
+ 392 7533
+ 380 7556
+ 476 7538
+ 469 7558
= 7559 599
+ 476 657
+ 471 934
= 7561 7562
spec 942 383 943
spec 7563 5885 7564
refl 7557
law 7566
subst 7560 7556 7467 7565 7567
+ 476 599
+ 469 934
= 7569 7570
spec 942 380 943
spec 7571 7533 7572
subst 7555 7557 7468 7568 7573
refl 7551
law 7575
subst 7554 7550 7468 7574 7576
+ 476 544
+ 468 934
= 7578 7579
spec 942 377 943
spec 7580 7534 7581
subst 7549 7551 7469 7577 7582
refl 7545
law 7584
subst 7548 7544 7469 7583 7585
+ 476 522
+ 466 934
= 7587 7588
spec 942 375 943
spec 7589 7535 7590
subst 7543 7545 7470 7586 7591
+ 7385 7393
+ 392 7593
+ 7398 7406
+ 476 7595
= 7596 934
= 7595 1
+ 383 5884
+ 380 7599
+ 377 7600
+ 375 7601
+ 395 7602
+ 471 5909
+ 469 7604
+ 468 7605
+ 466 7606
+ 478 7607
= 7608 1
+ 395 7601
+ 375 7610
+ 478 7606
+ 466 7612
= 7613 522
= 7612 1
+ 395 7600
+ 377 7616
+ 478 7605
+ 468 7618
= 7619 544
= 7618 1
+ 395 7599
+ 380 7622
+ 478 7604
+ 469 7624
= 7625 599
+ 478 657
+ 471 1060
= 7627 7628
spec 1069 383 1070
spec 7629 5884 7630
refl 7623
law 7632
subst 7626 7622 7533 7631 7633
spec 5104 7599 5105
subst 7621 7623 7534 7634 7635
refl 7617
law 7637
subst 7620 7616 7534 7636 7638
spec 5113 7600 5114
subst 7615 7617 7535 7639 7640
refl 7611
law 7642
subst 7614 7610 7535 7641 7643
+ 478 522
+ 466 1060
= 7645 7646
spec 1069 375 1070
spec 7647 7601 7648
subst 7609 7611 7536 7644 7649
+ 7384 7393
+ 395 7651
+ 7397 7406
+ 478 7653
= 7654 1060
= 7653 1
+ 383 5883
+ 380 7657
+ 377 7658
+ 375 7659
+ 396 7660
+ 471 5908
+ 469 7662
+ 468 7663
+ 466 7664
+ 401 7665
= 7666 1
+ 396 7659
+ 375 7668
+ 401 7664
+ 466 7670
= 7671 522
= 7670 1
+ 396 7658
+ 377 7674
+ 401 7663
+ 468 7676
= 7677 544
= 7676 1
+ 396 7657
+ 380 7680
+ 401 7662
+ 469 7682
= 7683 599
spec 4825 5883 4826
refl 7681
law 7686
subst 7684 7680 7599 7685 7687
spec 4834 7657 4835
subst 7679 7681 7600 7688 7689
refl 7675
law 7691
subst 7678 7674 7600 7690 7692
spec 4843 7658 4844
subst 7673 7675 7601 7693 7694
refl 7669
law 7696
subst 7672 7668 7601 7695 7697
spec 4852 7659 4853
subst 7667 7669 7602 7698 7699
+ 7383 7393
+ 396 7701
+ 7396 7406
+ 401 7703
= 7704 1203
= 7703 1
+ 398 5881
+ 383 7707
+ 380 7708
+ 377 7709
+ 375 7710
+ 399 7711
+ 403 5906
+ 471 7713
+ 469 7714
+ 468 7715
+ 466 7716
+ 388 7717
= 7718 1
+ 399 7710
+ 375 7720
+ 388 7716
+ 466 7722
= 7723 522
= 7722 1
+ 399 7709
+ 377 7726
+ 388 7715
+ 468 7728
= 7729 544
= 7728 1
+ 399 7708
+ 380 7732
+ 388 7714
+ 469 7734
= 7735 599
= 7734 1
+ 399 7707
+ 383 7738
+ 388 7713
+ 471 7740
= 7741 657
+ 388 1369
+ 403 1376
= 7743 7744
spec 2987 398 2988
spec 7745 5881 7746
refl 7739
law 7748
subst 7742 7738 5883 7747 7749
+ 388 657
+ 471 1376
= 7751 7752
spec 2987 383 2988
spec 7753 7707 7754
subst 7737 7739 7657 7750 7755
refl 7733
law 7757
subst 7736 7732 7657 7756 7758
+ 388 599
+ 469 1376
= 7760 7761
spec 2987 380 2988
spec 7762 7708 7763
subst 7731 7733 7658 7759 7764
refl 7727
law 7766
subst 7730 7726 7658 7765 7767
+ 388 544
+ 468 1376
= 7769 7770
spec 2987 377 2988
spec 7771 7709 7772
subst 7725 7727 7659 7768 7773
refl 7721
law 7775
subst 7724 7720 7659 7774 7776
+ 388 522
+ 466 1376
= 7778 7779
spec 2987 375 2988
spec 7780 7710 7781
subst 7719 7721 7660 7777 7782
+ 7382 7393
+ 399 7784
+ 7395 7406
+ 388 7786
= 7787 1376
= 7786 1
+ 398 5880
+ 383 7790
+ 380 7791
+ 377 7792
+ 375 7793
+ 401 7794
+ 403 5905
+ 471 7796
+ 469 7797
+ 468 7798
+ 466 7799
+ 404 7800
= 7801 1
+ 401 7793
+ 375 7803
+ 404 7799
+ 466 7805
= 7806 522
= 7805 1
+ 401 7792
+ 377 7809
+ 404 7798
+ 468 7811
= 7812 544
= 7811 1
+ 401 7791
+ 380 7815
+ 404 7797
+ 469 7817
= 7818 599
= 7817 1
+ 401 7790
+ 383 7821
+ 404 7796
+ 471 7823
= 7824 657
spec 1404 5880 1405
refl 7822
law 7827
subst 7825 7821 7707 7826 7828
spec 4939 7790 4940
subst 7820 7822 7708 7829 7830
refl 7816
law 7832
subst 7819 7815 7708 7831 7833
spec 4948 7791 4949
subst 7814 7816 7709 7834 7835
refl 7810
law 7837
subst 7813 7809 7709 7836 7838
spec 4957 7792 4958
subst 7808 7810 7710 7839 7840
refl 7804
law 7842
subst 7807 7803 7710 7841 7843
spec 4966 7793 4967
subst 7802 7804 7711 7844 7845
+ 402 7393
+ 401 7847
+ 405 7406
+ 404 7849
= 7850 1207
= 7849 1
+ 402 7392
+ 375 7853
+ 405 7405
+ 466 7855
= 7856 522
= 7855 1
+ 402 7391
+ 377 7859
+ 405 7404
+ 468 7861
= 7862 544
= 7861 1
+ 402 7390
+ 380 7865
+ 405 7403
+ 469 7867
= 7868 599
= 7867 1
+ 402 7389
+ 383 7871
+ 405 7402
+ 471 7873
= 7874 657
+ 405 1369
+ 403 1604
= 7876 7877
+ 479 8
+ 5 1614
= 7879 7880
all 7881
spec 34 402 98
spec 7882 398 7883
spec 7878 5879 7884
refl 7872
law 7886
subst 7875 7871 7790 7885 7887
+ 405 657
+ 471 1604
= 7889 7890
spec 7882 383 7883
spec 7891 7389 7892
subst 7870 7872 7791 7888 7893
refl 7866
law 7895
subst 7869 7865 7791 7894 7896
+ 405 599
+ 469 1604
= 7898 7899
spec 7882 380 7883
spec 7900 7390 7901
subst 7864 7866 7792 7897 7902
refl 7860
law 7904
subst 7863 7859 7792 7903 7905
+ 405 544
+ 468 1604
= 7907 7908
spec 7882 377 7883
spec 7909 7391 7910
subst 7858 7860 7793 7906 7911
refl 7854
law 7913
subst 7857 7853 7793 7912 7914
+ 405 522
+ 466 1604
= 7916 7917
spec 7882 375 7883
spec 7918 7392 7919
subst 7852 7854 7794 7915 7920
refl 7848
law 7922
subst 7851 7847 7794 7921 7923
+ 7395 1
+ 404 1604
= 7925 7926
spec 2004 402 2005
spec 7927 7393 7928
subst 7789 7848 7795 7924 7929
subst 7789 7795 7711 7846 7930
refl 7785
law 7932
subst 7788 7784 7711 7931 7933
+ 7396 1
+ 388 7925
= 7935 7936
spec 3071 7382 3072
spec 7937 7393 7938
subst 7706 7785 7712 7934 7939
subst 7706 7712 7660 7783 7940
refl 7702
law 7942
subst 7705 7701 7660 7941 7943
+ 7397 1
+ 401 7935
= 7945 7946
spec 2019 7383 2020
spec 7947 7393 7948
subst 7656 7702 7661 7944 7949
subst 7656 7661 7602 7700 7950
refl 7652
law 7952
subst 7655 7651 7602 7951 7953
+ 7398 1
+ 478 7945
= 7955 7956
spec 2034 7384 2035
spec 7957 7393 7958
subst 7598 7652 7603 7954 7959
subst 7598 7603 7536 7650 7960
refl 7594
law 7962
subst 7597 7593 7536 7961 7963
+ 7399 1
+ 476 7955
= 7965 7966
spec 2049 7385 2050
spec 7967 7393 7968
subst 7532 7594 7537 7964 7969
subst 7532 7537 7470 7592 7970
refl 7528
law 7972
subst 7531 7527 7470 7971 7973
+ 7400 1
+ 475 7965
= 7975 7976
spec 2064 7386 2065
spec 7977 7393 7978
subst 7466 7528 7471 7974 7979
subst 7466 7471 7412 7526 7980
refl 7462
law 7982
subst 7465 7461 7412 7981 7983
+ 7401 1
+ 473 7975
= 7985 7986
spec 2079 7387 2080
spec 7987 7393 7988
subst 7408 7462 7413 7984 7989
subst 7408 7413 5892 7460 7990
+ 7388 282
+ 7401 351
= 7993 7985
= 351 1
+ 403 405
+ 383 7996
+ 377 7997
+ 398 406
+ 380 7999
+ 375 8000
+ 7998 8001
+ 499 479
+ 471 8003
+ 468 8004
+ 403 480
+ 469 8006
+ 466 8007
+ 8005 8008
= 8009 1
+ 375 7391
+ 377 8011
+ 468 522
+ 466 544
= 8013 8014
spec 553 375 554
spec 8015 7391 8016
+ 7997 8001
+ 377 8018
+ 8004 8008
+ 468 8020
= 8021 544
= 8020 1
+ 380 7389
+ 375 8024
+ 383 8025
+ 469 7402
+ 466 8027
+ 471 8028
= 8029 1
+ 383 8024
+ 375 8031
+ 471 8027
+ 466 8033
= 8034 522
spec 5019 7389 5020
refl 8032
law 8037
subst 8035 8031 7391 8036 8038
+ 471 522
+ 466 657
= 8040 8041
spec 666 375 667
spec 8042 8024 8043
subst 8030 8032 8011 8039 8044
+ 7996 8001
+ 383 8046
+ 8003 8008
+ 471 8048
= 8049 657
= 8048 1
+ 398 438
+ 380 8052
+ 375 8053
+ 403 8054
+ 403 481
+ 469 8056
+ 466 8057
+ 499 8058
= 8059 1
+ 403 8053
+ 375 8061
+ 499 8057
+ 466 8063
= 8064 522
= 8063 1
+ 403 8052
+ 380 8067
+ 499 8056
+ 469 8069
= 8070 599
+ 499 1369
+ 403 1611
= 8072 8073
spec 2736 398 2737
spec 8074 438 8075
refl 8068
law 8077
subst 8071 8067 7389 8076 8078
+ 499 599
+ 469 1611
= 8080 8081
spec 2736 380 2737
spec 8082 8052 8083
subst 8066 8068 8024 8079 8084
refl 8062
law 8086
subst 8065 8061 8024 8085 8087
+ 499 522
+ 466 1611
= 8089 8090
spec 2736 375 2737
spec 8091 8053 8092
subst 8060 8062 8025 8088 8093
+ 405 8001
+ 403 8095
+ 479 8008
+ 499 8097
= 8098 1611
= 8097 1
+ 405 8000
+ 375 8101
+ 479 8007
+ 466 8103
= 8104 522
= 8103 1
+ 405 7999
+ 380 8107
+ 479 8006
+ 469 8109
= 8110 599
spec 1667 406 1668
refl 8108
law 8113
subst 8111 8107 8052 8112 8114
spec 4535 7999 4536
subst 8106 8108 8053 8115 8116
refl 8102
law 8118
subst 8105 8101 8053 8117 8119
spec 4553 8000 4554
subst 8100 8102 8054 8120 8121
refl 8096
law 8123
subst 8099 8095 8054 8122 8124
+ 8003 1
= 8126 1630
+ 2731 5
+ 8128 1
= 8129 2732
all 8130
spec 23 403 98
spec 8131 405 8132
spec 8127 8001 8133
subst 8051 8096 8055 8125 8134
subst 8051 8055 8025 8094 8135
refl 8047
law 8137
subst 8050 8046 8025 8136 8138
+ 8004 1
+ 471 8126
= 8140 8141
spec 2094 7996 2095
spec 8142 8001 8143
subst 8023 8047 8026 8139 8144
subst 8023 8026 8011 8045 8145
refl 8019
law 8147
subst 8022 8018 8011 8146 8148
+ 8005 1
+ 468 8140
= 8150 8151
spec 2124 7997 2125
spec 8152 8001 8153
subst 8010 8019 8012 8149 8154
subst 8010 8012 7393 8017 8155
+ 7998 281
+ 8005 350
= 8158 8150
= 350 1
* 3372 77
* 3378 79
= 8162 1
* 3371 77
+ 5665 8164
* 3374 79
* 3377 79
+ 8166 8167
= 8168 1
+ 375 8164
+ 466 8167
= 8171 522
= 8167 1
* 3370 77
+ 5285 8174
* 3375 79
* 3376 79
+ 8176 8177
= 8178 1
+ 380 8174
+ 469 8177
= 8181 599
spec 3406 77 3413
refl 8180
law 8184
subst 8182 8174 7999 8183 8185
+ 1 8177
= 8178 8187
= 8176 1
subst 8189 5279 380 5284 5286
refl 8175
law 8191
subst 8188 5285 380 8190 8192
subst 8179 8180 8000 8186 8193
spec 3442 77 3451
subst 8173 8175 8000 8194 8195
refl 8170
law 8197
subst 8172 8164 8000 8196 8198
+ 1 8167
= 8168 8200
= 8166 1
subst 8202 5659 375 5664 5666
refl 8165
law 8204
subst 8201 5665 375 8203 8205
subst 8169 8170 8001 8199 8206
spec 3480 77 3489
subst 8163 8165 8001 8207 8208
= 350 3246
refl 281
law 8211
subst 8210 146 3372 3602 8212
subst 8160 8161 8001 8209 8213
refl 8157
law 8215
subst 8159 281 8001 8214 8216
+ 1 350
= 351 8218
= 346 1
* 3115 79
* 3120 100
= 8222 1
* 3114 79
+ 5326 8224
* 3112 100
* 3119 100
+ 8226 8227
= 8228 1
+ 377 8224
+ 468 8227
= 8231 544
= 8227 1
* 3113 79
+ 3126 8234
* 3117 100
* 3118 100
+ 8236 8237
= 8238 1
+ 383 8234
+ 471 8237
= 8241 657
spec 3148 79 3155
refl 8240
law 8244
subst 8242 8234 7996 8243 8245
+ 1 8237
= 8238 8247
= 8236 1
subst 8249 3214 383 5624 5625
refl 8235
law 8251
subst 8248 3126 383 8250 8252
subst 8239 8240 7997 8246 8253
spec 3193 79 3202
subst 8233 8235 7997 8254 8255
refl 8230
law 8257
subst 8232 8224 7997 8256 8258
+ 1 8227
= 8228 8260
= 8226 1
subst 8262 5320 377 5325 5327
refl 8225
law 8264
subst 8261 5326 377 8263 8265
subst 8229 8230 7998 8259 8266
spec 3236 79 3243
subst 8223 8225 7998 8267 8268
= 346 3111
refl 280
law 8271
subst 8270 150 3115 3358 8272
subst 8220 8221 7998 8269 8273
refl 282
law 8275
subst 8219 280 7998 8274 8276
subst 7995 8157 8002 8217 8277
subst 7995 8002 7393 8156 8278
refl 7992
law 8280
subst 7994 282 7393 8279 8281
+ 1 351
= 352 8283
= 341 1
+ 395 7382
+ 389 8286
+ 396 399
+ 392 8288
+ 387 8289
+ 8287 8290
+ 478 7395
+ 475 8292
+ 401 388
+ 476 8294
+ 473 8295
+ 8293 8296
= 8297 1
+ 387 7386
+ 389 8299
+ 475 741
+ 473 833
= 8301 8302
spec 842 387 843
spec 8303 7386 8304
+ 8286 8290
+ 389 8306
+ 8292 8296
+ 475 8308
= 8309 833
= 8308 1
+ 392 7384
+ 387 8312
+ 395 8313
+ 476 7397
+ 473 8315
+ 478 8316
= 8317 1
+ 395 8312
+ 387 8319
+ 478 8315
+ 473 8321
= 8322 741
+ 478 934
+ 476 1060
= 8324 8325
spec 1069 392 1070
spec 8326 7384 8327
refl 8320
law 8329
subst 8323 8319 7386 8328 8330
+ 478 741
= 8332 5121
spec 1069 387 1070
spec 8333 8312 8334
subst 8318 8320 8299 8331 8335
+ 7382 8290
+ 395 8337
+ 7395 8296
+ 478 8339
= 8340 1060
= 8339 1
+ 399 402
+ 396 8343
+ 392 8344
+ 387 8345
+ 401 8346
+ 388 405
+ 401 8348
+ 476 8349
+ 473 8350
+ 404 8351
= 8352 1
+ 401 8345
+ 387 8354
+ 404 8350
+ 473 8356
= 8357 741
= 8356 1
+ 401 8344
+ 392 8360
+ 404 8349
+ 476 8362
= 8363 934
= 8362 1
+ 401 8343
+ 396 8366
+ 404 8348
+ 401 8368
= 8369 1203
spec 1395 402 1396
refl 8367
law 8372
subst 8370 8366 7383 8371 8373
+ 404 1203
= 8375 4974
spec 1386 396 1387
spec 8376 8343 8377
subst 8365 8367 7384 8374 8378
refl 8361
law 8380
subst 8364 8360 7384 8379 8381
spec 4912 8344 4913
subst 8359 8361 8312 8382 8383
refl 8355
law 8385
subst 8358 8354 8312 8384 8386
spec 4930 8345 4931
subst 8353 8355 8313 8387 8388
+ 402 8290
+ 401 8390
+ 405 8296
+ 404 8392
= 8393 1207
= 8392 1
+ 402 8289
+ 387 8396
+ 405 8295
+ 473 8398
= 8399 741
= 8398 1
+ 402 8288
+ 392 8402
+ 405 8294
+ 476 8404
= 8405 934
= 8404 1
+ 402 399
+ 396 8408
+ 405 388
+ 401 8410
= 8411 1203
+ 1 405
= 1604 8413
spec 15 402 98
spec 8414 399 8415
refl 8409
law 8417
subst 8412 8408 8343 8416 8418
+ 405 1203
+ 401 1604
= 8420 8421
spec 7882 396 7883
spec 8422 399 8423
subst 8407 8409 8344 8419 8424
refl 8403
law 8426
subst 8406 8402 8344 8425 8427
+ 405 934
+ 476 1604
= 8429 8430
spec 7882 392 7883
spec 8431 8288 8432
subst 8401 8403 8345 8428 8433
refl 8397
law 8435
subst 8400 8396 8345 8434 8436
+ 405 741
+ 473 1604
= 8438 8439
spec 7882 387 7883
spec 8440 8289 8441
subst 8395 8397 8346 8437 8442
refl 8391
law 8444
subst 8394 8390 8346 8443 8445
spec 7927 8290 7928
subst 8342 8391 8347 8446 8447
subst 8342 8347 8313 8389 8448
refl 8338
law 8450
subst 8341 8337 8313 8449 8451
+ 8292 1
+ 478 7925
= 8453 8454
spec 2034 7382 2035
spec 8455 8290 8456
subst 8311 8338 8314 8452 8457
subst 8311 8314 8299 8336 8458
refl 8307
law 8460
subst 8310 8306 8299 8459 8461
+ 8293 1
+ 475 8453
= 8463 8464
spec 2064 8286 2065
spec 8465 8290 8466
subst 8298 8307 8300 8462 8467
subst 8298 8300 7388 8305 8468
+ 8287 278
+ 8293 340
= 8471 8463
= 340 1
* 4105 106
* 4109 105
= 8475 1
* 4104 106
+ 5580 8477
* 3443 105
* 4108 105
+ 8479 8480
= 8481 1
+ 387 8477
+ 473 8480
= 8484 741
= 8480 1
* 4103 106
+ 5204 8487
* 386 105
* 4107 105
+ 8489 8490
= 8491 1
+ 392 8487
+ 476 8490
= 8494 934
= 8490 1
* 79 106
+ 129 8497
+ 119 4176
= 8499 1
+ 396 8497
+ 401 4176
= 8502 1203
spec 4141 106 4142
refl 8501
law 8505
subst 8503 8497 399 8504 8506
+ 1 4176
= 8499 8508
refl 8498
law 8510
subst 8509 129 396 5818 8511
subst 8500 8501 8288 8507 8512
spec 4160 106 4167
subst 8496 8498 8288 8513 8514
refl 8493
law 8516
subst 8495 8487 8288 8515 8517
+ 1 8490
= 8491 8519
= 8489 1
subst 8521 5198 392 5203 5205
refl 8488
law 8523
subst 8520 5204 392 8522 8524
subst 8492 8493 8289 8518 8525
spec 4197 106 4205
subst 8486 8488 8289 8526 8527
refl 8483
law 8529
subst 8485 8477 8289 8528 8530
+ 1 8480
= 8481 8532
= 8479 1
subst 8534 5574 387 5579 5581
refl 8478
law 8536
subst 8533 5580 387 8535 8537
subst 8482 8483 8290 8531 8538
spec 4233 106 4242
subst 8476 8478 8290 8539 8540
= 340 3979
refl 278
law 8543
subst 8542 265 4105 4355 8544
subst 8473 8474 8290 8541 8545
refl 8470
law 8547
subst 8472 278 8290 8546 8548
+ 1 340
= 341 8550
= 334 1
* 3824 105
* 3829 76
= 8554 1
* 3823 105
+ 5239 8556
* 3821 76
* 3828 76
+ 8558 8559
= 8560 1
+ 389 8556
+ 475 8559
= 8563 833
= 8559 1
* 3822 105
+ 3835 8566
* 3826 76
* 3827 76
+ 8568 8569
= 8570 1
+ 395 8566
+ 478 8569
= 8573 1060
= 8569 1
+ 119 127
+ 118 166
= 8577 1
+ 401 127
+ 404 166
= 8580 1207
spec 3862 105 3863
refl 8579
law 8583
subst 8581 127 402 8582 8584
+ 1 166
= 8577 8586
refl 8576
law 8588
subst 8587 119 401 5824 8589
subst 8578 8579 7382 8585 8590
spec 3880 105 3887
subst 8575 8576 7382 8591 8592
refl 8572
law 8594
subst 8574 8566 7382 8593 8595
+ 1 8569
= 8570 8597
= 8568 1
subst 8599 3944 395 5545 5546
refl 8567
law 8601
subst 8598 3835 395 8600 8602
subst 8571 8572 8286 8596 8603
spec 3923 105 3932
subst 8565 8567 8286 8604 8605
refl 8562
law 8607
subst 8564 8556 8286 8606 8608
+ 1 8559
= 8560 8610
= 8558 1
subst 8612 5233 389 5238 5240
refl 8557
law 8614
subst 8611 5239 389 8613 8615
subst 8561 8562 8287 8609 8616
spec 3969 105 3976
subst 8555 8557 8287 8617 8618
= 334 4245
refl 277
law 8621
subst 8620 270 3824 4091 8622
subst 8552 8553 8287 8619 8623
refl 279
law 8625
subst 8551 277 8287 8624 8626
subst 8285 8470 8291 8549 8627
subst 8285 8291 7388 8469 8628
refl 283
law 8630
subst 8284 279 7388 8629 8631
subst 7381 7992 7394 8282 8632
subst 7381 7394 5892 7991 8633
refl 7378
law 8635
subst 7380 283 5892 8634 8636
+ 1 352
= 353 8638
= 297 1
+ 397 400
+ 394 8641
+ 393 8642
+ 391 8643
+ 385 8644
+ 382 8645
+ 381 8646
+ 379 8647
+ 373 8648
+ 449 8649
+ 402 498
+ 497 8651
+ 496 8652
+ 495 8653
+ 395 8654
+ 494 8655
+ 493 8656
+ 492 8657
+ 383 8658
+ 501 8659
= 8660 1
+ 400 407
+ 397 8662
+ 394 8663
+ 393 8664
+ 391 8665
+ 385 8666
+ 382 8667
+ 381 8668
+ 379 8669
+ 373 8670
+ 404 8671
+ 498 500
+ 402 8673
+ 497 8674
+ 496 8675
+ 495 8676
+ 395 8677
+ 494 8678
+ 493 8679
+ 492 8680
+ 383 8681
+ 407 8682
= 8683 1
+ 404 8670
+ 373 8685
+ 407 8681
+ 383 8687
= 8688 520
= 8687 1
+ 404 8669
+ 379 8691
+ 407 8680
+ 492 8693
= 8694 597
= 8693 1
+ 404 8668
+ 381 8697
+ 407 8679
+ 493 8699
= 8700 653
= 8699 1
+ 404 8667
+ 382 8703
+ 407 8678
+ 494 8705
= 8706 655
= 8705 1
+ 404 8666
+ 385 8709
+ 407 8677
+ 395 8711
= 8712 739
= 8711 1
+ 404 8665
+ 391 8715
+ 407 8676
+ 495 8717
= 8718 932
= 8717 1
+ 404 8664
+ 393 8721
+ 407 8675
+ 496 8723
= 8724 1056
= 8723 1
+ 404 8663
+ 394 8727
+ 407 8674
+ 497 8729
= 8730 1058
= 8729 1
+ 404 8662
+ 397 8733
+ 407 8673
+ 402 8735
= 8736 1362
+ 407 1378
+ 498 1383
= 8738 8739
spec 6906 400 6907
spec 8740 407 8741
refl 8734
law 8743
subst 8737 8733 5869 8742 8744
+ 407 1362
+ 402 1383
= 8746 8747
spec 6906 397 6907
spec 8748 8662 8749
subst 8732 8734 5870 8745 8750
refl 8728
law 8752
subst 8731 8727 5870 8751 8753
+ 407 1058
+ 497 1383
= 8755 8756
spec 6906 394 6907
spec 8757 8663 8758
subst 8726 8728 5871 8754 8759
refl 8722
law 8761
subst 8725 8721 5871 8760 8762
+ 407 1056
+ 496 1383
= 8764 8765
spec 6906 393 6907
spec 8766 8664 8767
subst 8720 8722 5872 8763 8768
refl 8716
law 8770
subst 8719 8715 5872 8769 8771
+ 407 932
+ 495 1383
= 8773 8774
spec 6906 391 6907
spec 8775 8665 8776
subst 8714 8716 5873 8772 8777
refl 8710
law 8779
subst 8713 8709 5873 8778 8780
+ 407 739
+ 395 1383
= 8782 8783
spec 6906 385 6907
spec 8784 8666 8785
subst 8708 8710 5874 8781 8786
refl 8704
law 8788
subst 8707 8703 5874 8787 8789
+ 407 655
+ 494 1383
= 8791 8792
spec 6906 382 6907
spec 8793 8667 8794
subst 8702 8704 5875 8790 8795
refl 8698
law 8797
subst 8701 8697 5875 8796 8798
+ 407 653
+ 493 1383
= 8800 8801
spec 6906 381 6907
spec 8802 8668 8803
subst 8696 8698 5876 8799 8804
refl 8692
law 8806
subst 8695 8691 5876 8805 8807
+ 407 597
+ 492 1383
= 8809 8810
spec 6906 379 6907
spec 8811 8669 8812
subst 8690 8692 5877 8808 8813
refl 8686
law 8815
subst 8689 8685 5877 8814 8816
+ 407 520
+ 383 1383
= 8818 8819
spec 6906 373 6907
spec 8820 8670 8821
subst 8684 8686 5878 8817 8822
+ 407 8649
+ 404 8824
+ 500 8659
+ 407 8826
= 8827 1383
= 8826 1
+ 407 8648
+ 373 8830
+ 500 8658
+ 383 8832
= 8833 520
= 8832 1
+ 407 8647
+ 379 8836
+ 500 8657
+ 492 8838
= 8839 597
= 8838 1
+ 407 8646
+ 381 8842
+ 500 8656
+ 493 8844
= 8845 653
= 8844 1
+ 407 8645
+ 382 8848
+ 500 8655
+ 494 8850
= 8851 655
= 8850 1
+ 407 8644
+ 385 8854
+ 500 8654
+ 395 8856
= 8857 739
= 8856 1
+ 407 8643
+ 391 8860
+ 500 8653
+ 495 8862
= 8863 932
= 8862 1
+ 407 8642
+ 393 8866
+ 500 8652
+ 496 8868
= 8869 1056
= 8868 1
+ 407 8641
+ 394 8872
+ 500 8651
+ 497 8874
= 8875 1058
= 8874 1
+ 407 400
+ 397 8878
+ 500 498
+ 402 8880
= 8881 1362
spec 3025 400 3026
refl 8879
law 8884
subst 8882 8878 8662 8883 8885
+ 500 1362
+ 402 3023
= 8887 8888
spec 3039 397 3040
spec 8889 400 8890
subst 8877 8879 8663 8886 8891
refl 8873
law 8893
subst 8876 8872 8663 8892 8894
+ 500 1058
+ 497 3023
= 8896 8897
spec 3039 394 3040
spec 8898 8641 8899
subst 8871 8873 8664 8895 8900
refl 8867
law 8902
subst 8870 8866 8664 8901 8903
+ 500 1056
+ 496 3023
= 8905 8906
spec 3039 393 3040
spec 8907 8642 8908
subst 8865 8867 8665 8904 8909
refl 8861
law 8911
subst 8864 8860 8665 8910 8912
+ 500 932
+ 495 3023
= 8914 8915
spec 3039 391 3040
spec 8916 8643 8917
subst 8859 8861 8666 8913 8918
refl 8855
law 8920
subst 8858 8854 8666 8919 8921
+ 500 739
+ 395 3023
= 8923 8924
spec 3039 385 3040
spec 8925 8644 8926
subst 8853 8855 8667 8922 8927
refl 8849
law 8929
subst 8852 8848 8667 8928 8930
+ 500 655
+ 494 3023
= 8932 8933
spec 3039 382 3040
spec 8934 8645 8935
subst 8847 8849 8668 8931 8936
refl 8843
law 8938
subst 8846 8842 8668 8937 8939
spec 3049 8646 3050
subst 8841 8843 8669 8940 8941
refl 8837
law 8943
subst 8840 8836 8669 8942 8944
+ 500 597
+ 492 3023
= 8946 8947
spec 3039 379 3040
spec 8948 8647 8949
subst 8835 8837 8670 8945 8950
refl 8831
law 8952
subst 8834 8830 8670 8951 8953
spec 3058 8648 3059
subst 8829 8831 8671 8954 8955
refl 8825
law 8957
subst 8828 8824 8671 8956 8958
spec 7258 8649 7264
subst 8661 8825 8672 8959 8960
subst 8661 8672 5878 8823 8961
+ 449 252
+ 501 296
= 8964 7256
= 296 1
+ 393 394
+ 391 8967
+ 385 8968
+ 382 8969
+ 381 8970
+ 379 8971
+ 373 8972
+ 8641 8973
+ 496 497
+ 495 8975
+ 395 8976
+ 494 8977
+ 493 8978
+ 492 8979
+ 383 8980
+ 8651 8981
= 8982 1
+ 394 400
+ 393 8984
+ 391 8985
+ 385 8986
+ 382 8987
+ 381 8988
+ 379 8989
+ 373 8990
+ 397 8991
+ 497 498
+ 496 8993
+ 495 8994
+ 395 8995
+ 494 8996
+ 493 8997
+ 492 8998
+ 383 8999
+ 402 9000
= 9001 1
+ 397 8990
+ 373 9003
+ 402 8999
+ 383 9005
= 9006 520
= 9005 1
+ 397 8989
+ 379 9009
+ 402 8998
+ 492 9011
= 9012 597
= 9011 1
+ 397 8988
+ 381 9015
+ 402 8997
+ 493 9017
= 9018 653
= 9017 1
+ 397 8987
+ 382 9021
+ 402 8996
+ 494 9023
= 9024 655
= 9023 1
+ 397 8986
+ 385 9027
+ 402 8995
+ 395 9029
= 9030 739
= 9029 1
+ 397 8985
+ 391 9033
+ 402 8994
+ 495 9035
= 9036 932
= 9035 1
+ 397 8984
+ 393 9039
+ 402 8993
+ 496 9041
= 9042 1056
+ 402 1058
+ 497 1362
= 9044 9045
spec 2502 394 2503
spec 9046 400 9047
refl 9040
law 9049
subst 9043 9039 8642 9048 9050
+ 402 1056
+ 496 1362
= 9052 9053
spec 2502 393 2503
spec 9054 8984 9055
subst 9038 9040 8643 9051 9056
refl 9034
law 9058
subst 9037 9033 8643 9057 9059
+ 402 932
+ 495 1362
= 9061 9062
spec 2502 391 2503
spec 9063 8985 9064
subst 9032 9034 8644 9060 9065
refl 9028
law 9067
subst 9031 9027 8644 9066 9068
+ 402 739
+ 395 1362
= 9070 9071
spec 2502 385 2503
spec 9072 8986 9073
subst 9026 9028 8645 9069 9074
refl 9022
law 9076
subst 9025 9021 8645 9075 9077
spec 2498 8987 2504
subst 9020 9022 8646 9078 9079
refl 9016
law 9081
subst 9019 9015 8646 9080 9082
spec 2511 8988 2512
subst 9014 9016 8647 9083 9084
refl 9010
law 9086
subst 9013 9009 8647 9085 9087
spec 2520 8989 2521
subst 9008 9010 8648 9088 9089
refl 9004
law 9091
subst 9007 9003 8648 9090 9092
spec 2529 8990 2530
subst 9002 9004 8649 9093 9094
+ 400 8973
+ 397 9096
+ 498 8981
+ 402 9098
= 9099 1362
= 9098 1
+ 400 8972
+ 373 9102
+ 498 8980
+ 383 9104
= 9105 520
= 9104 1
+ 400 8971
+ 379 9108
+ 498 8979
+ 492 9110
= 9111 597
= 9110 1
+ 400 8970
+ 381 9114
+ 498 8978
+ 493 9116
= 9117 653
= 9116 1
+ 400 8969
+ 382 9120
+ 498 8977
+ 494 9122
= 9123 655
= 9122 1
+ 400 8968
+ 385 9126
+ 498 8976
+ 395 9128
= 9129 739
= 9128 1
+ 400 8967
+ 391 9132
+ 498 8975
+ 495 9134
= 9135 932
= 9134 1
+ 400 394
+ 393 9138
+ 498 497
+ 496 9140
= 9141 1056
+ 1 498
= 1378 9143
spec 15 400 98
spec 9144 394 9145
refl 9139
law 9147
subst 9142 9138 8984 9146 9148
spec 3723 394 3724
subst 9137 9139 8985 9149 9150
refl 9133
law 9152
subst 9136 9132 8985 9151 9153
+ 498 932
+ 495 1378
= 9155 9156
spec 2653 391 2654
spec 9157 8967 9158
subst 9131 9133 8986 9154 9159
refl 9127
law 9161
subst 9130 9126 8986 9160 9162
spec 3732 8968 3733
subst 9125 9127 8987 9163 9164
refl 9121
law 9166
subst 9124 9120 8987 9165 9167
spec 2662 8969 2663
subst 9119 9121 8988 9168 9169
refl 9115
law 9171
subst 9118 9114 8988 9170 9172
spec 2671 8970 2672
subst 9113 9115 8989 9173 9174
refl 9109
law 9176
subst 9112 9108 8989 9175 9177
spec 2680 8971 2681
subst 9107 9109 8990 9178 9179
refl 9103
law 9181
subst 9106 9102 8990 9180 9182
spec 2689 8972 2690
subst 9101 9103 8991 9183 9184
refl 9097
law 9186
subst 9100 9096 8991 9185 9187
+ 8651 1
= 9189 3713
spec 2824 400 2825
spec 9190 8973 9191
subst 8983 9097 8992 9188 9192
subst 8983 8992 8649 9095 9193
+ 8641 251
+ 8651 295
= 9196 9189
= 295 1
+ 385 394
+ 382 9199
+ 373 9200
+ 391 393
+ 381 9202
+ 379 9203
+ 9201 9204
+ 395 497
+ 494 9206
+ 383 9207
+ 495 496
+ 493 9209
+ 492 9210
+ 9208 9211
= 9212 1
+ 9200 9204
+ 373 9214
+ 9207 9211
+ 383 9216
= 9217 520
= 9216 1
+ 381 8969
+ 379 9220
+ 382 9221
+ 493 8977
+ 492 9223
+ 494 9224
= 9225 1
+ 382 9220
+ 379 9227
+ 494 9223
+ 492 9229
= 9230 597
spec 2943 8969 2951
refl 9228
law 9233
subst 9231 9227 8971 9232 9234
+ 494 597
+ 492 655
= 9236 9237
spec 2949 379 2950
spec 9238 9220 9239
subst 9226 9228 8972 9235 9240
+ 9199 9204
+ 382 9242
+ 9206 9211
+ 494 9244
= 9245 655
= 9244 1
+ 381 8968
+ 379 9248
+ 385 9249
+ 493 8976
+ 492 9251
+ 395 9252
= 9253 1
+ 385 9248
+ 379 9255
+ 395 9251
+ 492 9257
= 9258 597
spec 2221 8968 2222
refl 9256
law 9261
subst 9259 9255 9220 9260 9262
spec 2230 9248 2231
subst 9254 9256 9221 9263 9264
+ 394 9204
+ 385 9266
+ 497 9211
+ 395 9268
= 9269 739
= 9268 1
+ 394 9203
+ 379 9272
+ 497 9210
+ 492 9274
= 9275 597
= 9274 1
+ 394 9202
+ 381 9278
+ 497 9209
+ 493 9280
= 9281 653
= 9280 1
+ 394 393
+ 391 9284
+ 497 496
+ 495 9286
= 9287 932
+ 1 497
= 1058 9289
spec 15 394 98
spec 9290 393 9291
refl 9285
law 9293
subst 9288 9284 8967 9292 9294
+ 497 932
+ 495 1058
= 9296 9297
spec 2431 391 2432
spec 9298 393 9299
subst 9283 9285 8968 9295 9300
refl 9279
law 9302
subst 9282 9278 8968 9301 9303
spec 2440 9202 2441
subst 9277 9279 9248 9304 9305
refl 9273
law 9307
subst 9276 9272 9248 9306 9308
spec 2449 9203 2450
subst 9271 9273 9249 9309 9310
refl 9267
law 9312
subst 9270 9266 9249 9311 9313
+ 9206 1
= 9315 3665
spec 2884 394 2885
spec 9316 9204 9317
subst 9247 9267 9250 9314 9318
subst 9247 9250 9221 9265 9319
refl 9243
law 9321
subst 9246 9242 9221 9320 9322
+ 9207 1
+ 494 9315
= 9324 9325
spec 3086 9199 3087
spec 9326 9204 9327
subst 9219 9243 9222 9323 9328
subst 9219 9222 8972 9241 9329
refl 9215
law 9331
subst 9218 9214 8972 9330 9332
+ 9208 1
+ 383 9324
= 9334 9335
spec 7373 9200 7374
spec 9336 9204 9337
subst 9213 9215 8973 9333 9338
+ 9201 250
+ 9208 294
= 9341 9334
= 294 1
* 142 5155
* 181 5162
= 9345 1
* 142 3246
* 142 5154
+ 9347 9348
* 181 3369
* 181 5161
+ 9350 9351
= 9352 1
+ 379 9348
+ 492 9351
= 9355 597
= 9351 1
* 142 5150
* 142 5153
+ 9358 9359
* 181 5157
* 181 5160
+ 9361 9362
= 9363 1
+ 381 9359
+ 493 9362
= 9366 653
= 9362 1
* 142 5151
* 142 5152
+ 9369 9370
* 181 5158
* 181 5159
+ 9372 9373
= 9374 1
+ 391 9370
+ 495 9373
= 9377 932
= 9373 1
* 267 106
* 330 105
= 9381 3979
refl 9380
law 9383
subst 9382 267 3821 4078 9384
= 1 9381
spec 5556 106 5562
subst 9386 9380 9370 9387 9384
subst 9379 9380 3843 9385 9388
subst 9379 3843 3896 3915 9389
subst 9379 3896 393 3904 9390
refl 9376
law 9392
subst 9378 9370 393 9391 9393
+ 1 9373
= 9374 9395
= 9372 1
* 262 105
* 336 76
= 9399 4245
refl 9398
law 9401
subst 9400 262 3375 4336 9402
= 1 9399
spec 5591 105 5592
subst 9404 9398 9369 9405 9402
subst 9397 9398 4112 9403 9406
subst 9397 4112 4214 4225 9407
subst 9397 4214 391 4221 9408
refl 9371
law 9410
subst 9396 9369 391 9409 9411
subst 9375 9376 9202 9394 9412
* 181 5261
+ 9372 182
= 9414 9415
spec 5609 5151 5610
spec 9416 5152 9417
subst 9368 9371 9202 9413 9418
refl 9365
law 9420
subst 9367 9359 9202 9419 9421
+ 1 9362
= 9363 9423
= 9361 1
* 147 77
* 342 79
= 9427 3246
refl 9426
law 9429
subst 9428 147 3112 3345 9430
= 1 9427
spec 5635 77 5636
subst 9432 9426 9358 9433 9430
subst 9425 9426 3134 9431 9434
subst 9425 3134 3164 3185 9435
subst 9425 3164 381 3174 9436
refl 9360
law 9438
subst 9424 9358 381 9437 9439
subst 9364 9365 9203 9422 9440
* 181 5307
+ 9361 182
= 9442 9443
spec 5609 5150 5610
spec 9444 5153 9445
subst 9357 9360 9203 9441 9446
refl 9354
law 9448
subst 9356 9348 9203 9447 9449
+ 1 9351
= 9352 9451
= 9350 1
* 143 79
* 189 100
= 9455 3111
refl 9454
law 9457
subst 9456 143 3216 3583 9458
= 1 9455
spec 5218 79 5674
subst 9460 9454 9347 9461 9458
subst 9453 9454 3381 9459 9462
subst 9453 3381 3460 3472 9463
subst 9453 3460 379 3467 9464
refl 9349
law 9466
subst 9452 9347 379 9465 9467
subst 9353 9354 9204 9450 9468
* 181 5348
+ 9350 182
= 9470 9471
spec 5609 3246 5610
spec 9472 5154 9473
subst 9346 9349 9204 9469 9474
= 294 182
refl 250
law 9477
subst 9476 249 5155 5484 9478
subst 9343 9344 9204 9475 9479
refl 9340
law 9481
subst 9342 250 9204 9480 9482
+ 1 294
= 295 9484
= 227 1
* 100 5500
* 142 5505
= 9488 1
* 100 3870
* 100 5499
+ 9490 9491
* 142 5504
+ 5519 9493
= 9494 1
+ 373 9491
+ 383 9493
= 9497 520
= 9493 1
* 100 5495
* 100 5498
+ 9500 9501
* 142 3820
* 142 5503
+ 9503 9504
= 9505 1
+ 382 9501
+ 494 9504
= 9508 655
= 9504 1
* 100 5496
* 100 5497
+ 9511 9512
* 142 5502
+ 5531 9514
= 9515 1
+ 385 9512
+ 395 9514
= 9518 739
= 9514 1
* 261 105
* 335 76
= 9522 4245
refl 9521
law 9524
subst 9523 261 4102 4342 9525
= 1 9522
spec 5215 105 5221
subst 9527 9521 9512 9528 9525
subst 9520 9521 4123 9526 9529
subst 9520 4123 4177 4189 9530
subst 9520 4177 394 4184 9531
refl 9517
law 9533
subst 9519 9512 394 9532 9534
+ 1 9514
= 9515 9536
= 5531 1
* 223 106
= 5547 3979
refl 9539
law 9541
subst 9540 223 3820 4072 9542
= 1 5547
spec 5250 106 5251
subst 9544 9539 9511 9545 9542
subst 9538 9539 3832 9543 9546
subst 9538 3832 3942 3961 9547
subst 9538 3942 385 3950 9548
refl 9513
law 9550
subst 9537 9511 385 9549 9551
subst 9516 9517 9199 9535 9552
* 142 5602
+ 5531 143
= 9554 9555
spec 5268 5496 5269
spec 9556 5497 9557
subst 9510 9513 9199 9553 9558
refl 9507
law 9560
subst 9509 9501 9199 9559 9561
+ 1 9504
= 9505 9563
= 9503 1
* 107 79
* 262 100
= 9567 3111
refl 9566
law 9569
subst 9568 107 3369 3589 9570
= 1 9567
spec 5296 79 5297
subst 9572 9566 9500 9573 9570
subst 9565 9566 3392 9571 9574
subst 9565 3392 3422 3434 9575
subst 9565 3422 382 3429 9576
refl 9502
law 9578
subst 9564 9500 382 9577 9579
subst 9506 9507 9200 9562 9580
* 142 5646
+ 9503 143
= 9582 9583
spec 5268 5495 5269
spec 9584 5498 9585
subst 9499 9502 9200 9581 9586
refl 9496
law 9588
subst 9498 9491 9200 9587 9589
+ 1 9493
= 9494 9591
= 5519 1
* 101 77
= 5626 3246
refl 9594
law 9596
subst 9595 101 3111 3339 9597
= 1 5626
spec 5337 77 5338
subst 9599 9594 9490 9600 9597
subst 9593 9594 3123 9598 9601
subst 9593 3123 3212 3228 9602
subst 9593 3212 373 3222 9603
refl 9492
law 9605
subst 9592 9490 373 9604 9606
subst 9495 9496 9201 9590 9607
* 142 5684
+ 5519 143
= 9609 9610
spec 5268 3870 5269
spec 9611 5499 9612
subst 9489 9492 9201 9608 9613
= 227 143
refl 244
law 9616
subst 9615 242 5500 5797 9617
subst 9486 9487 9201 9614 9618
refl 251
law 9620
subst 9485 244 9201 9619 9621
subst 9198 9340 9205 9483 9622
subst 9198 9205 8973 9339 9623
refl 9195
law 9625
subst 9197 251 8973 9624 9626
+ 1 295
= 296 9628
= 128 1
+ 400 397
spec 9144 397 9145
+ 400 161
+ 498 127
= 9634 1378
refl 9633
law 9636
subst 9635 161 397 3873 9637
+ 1 127
= 128 9639
refl 162
law 9641
subst 9640 160 400 4153 9642
subst 9630 9633 9631 9638 9643
subst 9630 9631 8641 9632 9644
refl 252
law 9646
subst 9629 162 8641 9645 9647
subst 8966 9195 8974 9627 9648
subst 8966 8974 8649 9194 9649
refl 8963
law 9651
subst 8965 252 8649 9650 9652
+ 1 296
= 297 9654
= 180 1
+ 407 118
+ 500 158
= 9658 3023
spec 3862 76 3863
refl 9657
law 9661
subst 9659 118 404 9660 9662
+ 1 158
= 180 9664
spec 4141 85 4142
refl 159
law 9667
subst 9665 158 407 9666 9668
subst 9656 9657 3018 9663 9669
subst 9656 3018 449 3027 9670
refl 253
law 9672
subst 9655 159 449 9671 9673
subst 8640 8963 8650 9653 9674
subst 8640 8650 5878 8962 9675
refl 285
law 9677
subst 8639 253 5878 9676 9678
subst 354 7378 5893 8637 9679
subst 354 5893 434 7377 9680
subst 354 434 355 5868 9681
subst 354 355 286 371 9682
mp 287 329 9683
intro 9684
+ 3111 362
+ 360 9686
+ 346 3246
+ 341 9688
= 9687 9689
= 1 349
subst 9691 146 150 98 3600
+ 4245 359
+ 346 362
+ 9693 9694
+ 334 3979
+ 9696 9694
= 9695 9697
= 1 339
subst 9699 265 270 98 4353
+ 277 271
+ 280 274
+ 9701 9702
refl 9703
law 9704
subst 9698 270 265 9700 9705
subst 9690 150 146 9692 9706
mp 284 9685 9707
mp 259 260 9708
intro 9709
mp 238 243 9710
intro 9711
mp 220 98 9712
intro 9713
gen 9714
mp 153 98 9715
intro 9716
dne 9717
mp 199 98 9718
intro 9719
gen 9720
mp 156 98 9721
intro 9722
dne 9723
intro 9724
mp 178 98 9725
intro 9726
gen 9727
mp 94 98 9728
intro 9729
dne 9730
mp 141 98 9731
intro 9732
gen 9733
mp 97 98 9734
intro 9735
dne 9736
intro 9737
gen 9738
gen 9739
gen 9740
gen 9741
gen 9742
gen 9743
gen 9744
gen 9745
gen 9746
gen 9747
intro 9748
s 1
* 56 9750
* 5 9750
* 17 9752
= 9751 9753
imp 71 9754
all 9755
* 46 0
* 1 0
* 5 9758
= 9757 9759
ind 71
* 56 0
= 9762 1
= 0 1
* 5 0
* 17 0
= 9766 57
= 1 9765
mul0 1
law 9769
refl 9758
law 9771
subst 9768 9758 0 9770 9772
refl 9765
law 9774
subst 9767 0 9758 9773 9775
= 1 9766
mul0 5
law 9778
subst 9777 9765 0 9779 9775
subst 9764 9765 9759 9776 9780
mul0 46
law 9782
subst 9763 0 9759 9781 9783
mp 9760 9761 9784
* 99 17
* 9786 6
= 9787 1
+ 69 56
* 9786 5
+ 9790 9786
= 9791 1
+ 70 56
* 99 56
+ 9794 9786
= 9795 1
+ 46 5
* 17 9797
+ 56 17
* 99 9799
= 9800 3945
* 17 6
= 1 9802
mulS 5 1
law 9804
refl 9752
law 9806
subst 9803 9752 9797 9805 9807
refl 9798
law 9809
subst 9801 9797 9752 9808 9810
= 1 9800
+ 56 1
* 99 9813
+ 9794 3945
= 9814 9815
* 106 8
+ 3954 3899
= 9817 9818
all 9819
spec 61 17 98
spec 9820 46 9821
spec 9816 5 9822
subst 9812 9798 9793 9823 9810
subst 9796 9798 9753 9811 9824
+ 1 9786
= 9791 9826
refl 9789
law 9828
subst 9827 69 70 98 9829
subst 9792 9793 9753 9825 9830
mulS 56 1
law 9832
subst 9788 9789 9753 9831 9833
intro 9834
gen 9835
mp 9756 9785 9836
gen 9837
gen 9838
mp 74 9749 9839
intro 9840
+ 99 17
* 9842 5
= 9843 1
* 1 18
* 5 9842
= 9846 1
* 1 17
+ 9848 51
* 5 99
* 5 17
+ 9850 9851
= 9852 1
+ 57 51
+ 3178 9851
+ 3178 1
= 9855 9856
spec 53 1 98
spec 52 5 9858
refl 9854
law 9860
subst 9857 51 46 9859 9861
+ 1 9851
= 9852 9863
spec 52 17 9858
refl 9849
law 9866
subst 9864 9848 57 9865 9867
subst 9853 9854 64 9862 9868
+ 99 1
* 5 9870
+ 9850 46
= 9871 9872
spec 61 1 98
spec 60 17 9874
spec 9873 5 9875
subst 9847 9849 64 9869 9876
* 9842 1
* 1 9842
= 9878 9879
spec 53 18 98
spec 9880 1 9881
subst 9844 9845 64 9877 9882
gen 9883
gen 9884
gen 9885
mp 68 9841 9886
intro 9887
+ 5 9750
* 17 9889
* 17 9750
+ 56 9891
= 9890 9892
imp 59 9893
all 9894
+ 1 0
* 5 9896
+ 46 9765
= 9897 9898
ind 59
+ 5 0
* 17 9901
= 9902 1
= 56 1
+ 46 0
+ 56 0
= 9906 9813
refl 9905
law 9908
subst 9907 0 9765 9780 9909
= 1 9906
add0 46
law 9912
subst 9911 9905 46 9913 9909
subst 9904 9905 9898 9910 9914
= 9902 57
add0 1
law 9917
refl 9897
law 9919
subst 9916 9896 1 9918 9920
subst 9903 46 9898 9915 9921
mp 9899 9900 9922
+ 17 6
* 99 9924
= 9925 1
* 17 9
s 18
* 99 9928
= 9929 1
+ 55 17
* 99 18
+ 9932 99
= 9933 1
+ 58 17
+ 9786 3178
+ 9936 99
= 9937 1
+ 57 17
+ 56 9939
+ 3178 99
+ 9786 9941
+ 9786 1
= 9942 9943
* 99 6
= 1 9945
mulS 17 1
law 9947
refl 9891
law 9949
subst 9946 9891 9939 9948 9950
refl 9940
law 9952
subst 9944 9939 9891 9951 9953
+ 9936 1
+ 9786 9856
= 9955 9956
+ 245 5
+ 9958 1
+ 245 8
= 9959 9960
all 9961
spec 23 56 98
spec 9962 57 9963
spec 9957 17 9964
subst 9938 9940 9892 9954 9965
+ 1 99
= 9933 9967
refl 9931
law 9969
subst 9968 55 58 98 9970
subst 9934 9935 9892 9966 9971
mulS 17 8
law 9973
subst 9930 9931 9892 9972 9974
= 9925 3945
addS 5 1
law 9977
refl 9890
law 9979
subst 9976 9889 9 9978 9980
subst 9926 9927 9892 9975 9981
intro 9982
gen 9983
mp 9895 9923 9984
gen 9985
gen 9986
mp 62 9888 9987
intro 9988
* 9750 5
= 9752 9990
imp 52 9991
all 9992
= 9758 42
ind 52
= 9765 1
* 0 5
= 1 9997
spec 43 1 98
refl 42
law 10000
subst 9998 42 0 9999 10001
subst 9996 0 42 10002 9770
mp 9994 9995 10003
= 9802 1
= 9799 1
+ 51 5
* 6 17
= 1 10008
spec 49 1 98
spec 48 5 10010
refl 9990
law 10012
subst 10009 9990 10007 10011 10013
+ 1 17
= 9799 10015
refl 9797
law 10017
subst 10016 46 51 98 10018
subst 10006 10007 9990 10014 10019
subst 10005 9797 9990 10020 9805
intro 10021
gen 10022
mp 9993 10004 10023
gen 10024
mp 54 9989 10025
intro 10026
* 6 9750
+ 9752 9750
= 10028 10029
imp 48 10030
all 10031
* 9750 0
+ 9758 0
= 10033 10034
ind 48
* 6 0
= 10037 1
+ 9765 0
= 1 10039
add0 9758
law 10041
refl 10034
law 10043
subst 10040 10034 9758 10042 10044
subst 9764 9758 10034 10045 9773
mul0 9750
law 10047
subst 10038 0 10034 10046 10048
mp 10035 10036 10049
s 17
* 10051 6
= 10052 1
+ 45 6
* 10051 5
+ 10055 10051
= 10056 1
+ 47 6
+ 56 5
+ 10059 10051
= 10060 1
+ 47 5
s 10062
+ 10059 17
s 10064
= 10065 1
+ 9797 1
s 10067
+ 9799 5
s 10069
= 10070 1
+ 9797 9750
+ 9799 6
+ 1 6
= 10073 10074
refl 10072
law 10076
subst 10075 9797 9752 9808 10077
= 1 10073
addS 9797 1
law 10080
subst 10079 10072 10068 10081 10077
subst 10071 10072 10029 10078 10082
= 10065 9750
+ 10059 1
+ 9813 5
= 10085 10086
+ 9786 5
+ 10088 1
+ 9943 5
= 10089 10090
all 10091
spec 29 46 98
spec 10092 1 10093
spec 10087 5 10094
refl 10063
law 10096
subst 10084 10062 10067 10095 10097
subst 10066 10068 10029 10083 10098
addS 47 5
law 10100
subst 10061 10063 10029 10099 10101
+ 1 10051
= 10056 10103
refl 10054
law 10105
subst 10104 45 47 98 10106
subst 10057 10058 10029 10102 10107
mulS 6 1
law 10109
subst 10053 10054 10029 10108 10110
intro 10111
gen 10112
mp 10032 10050 10113
gen 10114
mp 50 10027 10115
intro 10116
* 0 9750
= 10118 0
imp 43 10119
all 10120
* 0 0
= 10122 0
ind 43
mul0 0
law 10125
mp 10123 10124 10126
* 0 6
= 10128 1
+ 42 0
+ 9997 0
= 10131 1
add0 42
law 10133
subst 10132 42 0 98 10134
mulS 0 1
law 10136
subst 10129 10130 0 10135 10137
intro 10138
gen 10139
mp 10121 10127 10140
mp 44 10117 10141
intro 10142
+ 17 9750
= 10144 9889
imp 10145 37
imp 38 10146
all 10147
= 9901 9896
= 5 1
imp 10149 10150
ind 38
= 17 1
+ 17 0
= 10154 1
subst 10155 9896 1 9918 98
= 1 10154
add0 5
law 10158
refl 9901
law 10160
subst 10157 9901 5 10159 10161
subst 10153 9901 1 10156 10162
intro 10163
mp 10151 10152 10164
s 25
= 10166 9
inj 25 8
law 10168
+ 99 5
s 10170
= 10171 1
+ 99 6
= 10173 1
subst 10174 9889 9 9978 98
= 1 10173
addS 17 1
law 10177
refl 10144
law 10179
subst 10176 10144 10166 10178 10180
subst 10172 10144 9 10175 10181
mp 10167 10169 10182
mp 36 98 10183
intro 10184
intro 10185
gen 10186
mp 10148 10165 10187
gen 10188
gen 10189
mp 41 10143 10190
intro 10191
+ 99 18
= 10193 1
+ 9842 5
= 10195 1
+ 5 17
+ 10197 1
+ 17 99
+ 10199 1
+ 17 9870
= 10200 10201
+ 10170 1
+ 99 8
= 10203 10204
all 10205
spec 23 5 98
spec 10206 17 10207
spec 10202 1 10208
= 10195 13
= 9870 9967
spec 15 17 98
spec 10211 5 10212
refl 19
law 10214
subst 10210 18 10197 10213 10215
subst 10196 10198 31 10209 10216
= 1 10195
+ 9842 1
+ 99 25
= 10219 10220
+ 106 5
+ 10222 1
+ 106 8
= 10223 10224
all 10225
spec 23 17 98
spec 10226 5 10227
spec 10221 1 10228
subst 10218 19 20 10229 10215
subst 10194 19 31 10217 10230
gen 10231
gen 10232
gen 10233
mp 35 10192 10234
intro 10235
+ 17 13
+ 10170 17
= 1 10238
spec 10226 1 10227
spec 10205 5 10240
refl 26
law 10242
subst 10239 26 10237 10241 10243
= 10193 9870
= 25 10015
spec 15 5 98
spec 10246 1 10247
refl 20
law 10249
subst 10245 8 13 10248 10250
subst 10194 10237 26 10244 10251
subst 10196 20 26 10252 10229
gen 10253
gen 10254
gen 10255
mp 30 10236 10256
intro 10257
+ 18 9750
+ 17 9889
= 10259 10260
imp 21 10261
all 10262
+ 8 0
+ 5 9896
= 10264 10265
ind 21
+ 18 0
= 10268 1
= 18 25
= 1 9901
refl 9896
law 10272
subst 10271 9896 1 9918 10273
refl 8
law 10275
subst 10270 1 9896 10274 10276
add0 8
law 10278
subst 10269 8 10265 10277 10279
mp 10266 10267 10280
+ 9842 6
= 10282 1
s 19
s 10195
= 10285 1
s 20
s 10193
= 10288 1
+ 17 9
+ 99 9928
= 10291 9870
= 1 9924
refl 9889
law 10294
subst 10293 9889 9 9978 10295
refl 10290
law 10297
subst 10292 9 9889 10296 10298
= 1 10291
addS 17 8
law 10301
subst 10300 10290 10287 10302 10298
subst 10289 10290 10260 10299 10303
= 10285 9750
refl 10284
law 10306
subst 10305 19 20 98 10307
subst 10286 10287 10260 10304 10308
addS 18 1
law 10310
subst 10283 10284 10260 10309 10311
intro 10312
gen 10313
mp 10263 10281 10314
gen 10315
gen 10316
mp 24 10258 10317
intro 10318
+ 9750 5
= 9889 10320
imp 14 10321
all 10322
= 9896 2
ind 14
= 9901 1
+ 0 5
= 1 10327
spec 3 1 98
refl 2
law 10330
subst 10328 2 1 10329 10331
subst 10326 1 2 10332 9918
mp 10324 10325 10333
= 9924 1
= 9928 1
s 13
+ 6 17
= 1 10338
spec 11 1 98
spec 10 5 10340
refl 10320
law 10342
subst 10339 10320 10337 10341 10343
= 9928 9750
refl 9
law 10346
subst 10345 8 13 98 10347
subst 10336 10337 10320 10344 10348
subst 10335 9 10320 10349 9978
intro 10350
gen 10351
mp 10323 10334 10352
gen 10353
mp 16 10319 10354
intro 10355
+ 6 9750
s 9889
= 10357 10358
imp 10 10359
all 10360
+ 9750 0
s 9896
= 10362 10363
ind 10
+ 6 0
= 10366 1
= 6 9750
refl 9750
law 10369
subst 10368 1 9896 10274 10370
add0 9750
law 10372
subst 10367 9750 10363 10371 10373
mp 10364 10365 10374
+ 10051 6
= 10376 1
s 7
+ 10051 5
s 10379
= 10380 1
s 9
s 9928
= 10383 9750
refl 10382
law 10385
subst 10384 9 9889 10296 10386
= 10380 9750
refl 10378
law 10389
subst 10388 7 9 98 10390
subst 10381 10382 10358 10387 10391
addS 6 1
law 10393
subst 10377 10378 10358 10392 10394
intro 10395
gen 10396
mp 10361 10375 10397
gen 10398
mp 12 10356 10399
intro 10400
+ 0 9750
= 10402 9750
imp 3 10403
all 10404
+ 0 0
= 10406 0
ind 3
add0 0
law 10409
mp 10407 10408 10410
+ 0 6
= 10412 1
s 2
s 10327
= 10415 9750
refl 10414
law 10417
subst 10416 2 1 98 10418
addS 0 1
law 10420
subst 10413 10414 9750 10419 10421
intro 10422
gen 10423
mp 10405 10411 10424
mp 4 10401 10425"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n8) + (n4 * n9)) + ((n1 * n10) + (n0 * n11)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n8) + (n5 * n9)) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n2 * n6) + (n3 * n7)) + (((n5 * n8) + (n4 * n9)) + ((n1 * n10) + (n0 * n11)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n8) + (n5 * n9)) + ((n0 * n10) + (n1 * n11))))))))))))))))))) :=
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
