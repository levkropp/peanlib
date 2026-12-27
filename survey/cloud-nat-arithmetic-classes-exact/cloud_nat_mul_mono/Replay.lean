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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
* 9 0
+ 10 1
* 9 3
= 11 12
imp 13 5
all 14
imp 15 5
imp 8 16
all 17
all 18
all 19"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 5
bot
imp 76 77
all 78
imp 79 77
all 80
v n4
+ 82 1
v n3
= 83 84
imp 85 77
all 86
imp 87 77
= 25 5
imp 89 77
all 90
imp 91 77
* 82 17
+ 93 1
* 84 5
= 94 95
imp 96 77
all 97
imp 98 77
imp 92 99
imp 88 100
all 101
all 102
all 103
all 104
+ 84 1
= 106 17
imp 107 77
all 108
imp 109 77
= 25 17
imp 111 77
all 112
imp 113 77
= 83 5
imp 115 77
all 116
imp 117 77
* 17 82
+ 119 1
= 120 57
imp 121 77
all 122
imp 123 77
imp 118 124
imp 114 125
= 106 84
imp 127 77
all 128
imp 129 77
* 84 17
+ 131 1
= 132 95
imp 133 77
all 134
imp 135 77
imp 92 136
imp 130 137
all 138
hyp
spec 104 1 140
spec 103 1 141
spec 139 17 142
spec 126 5 143
spec 80 1 140
mp 80 144 145
mp 110 146 140
intro 147
gen 148
gen 149
gen 150
intro 151
v n5
* 153 84
+ 154 1
= 155 93
imp 156 77
all 157
imp 158 77
v n6
* 160 82
+ 161 1
= 162 154
imp 163 77
all 164
imp 165 77
* 5 84
* 82 1
+ 167 168
+ 154 169
= 170 93
spec 164 169 140
+ 119 52
+ 161 173
* 1 84
= 174 175
+ 153 5
= 1 153
+ 160 17
= 1 179
refl 177
law 181
subst 180 177 82 140 182
refl 82
law 184
subst 178 82 177 183 185
* 179 5
+ 119 187
+ 161 188
* 179 1
= 189 190
= 1 84
+ 82 5
= 1 193
refl 106
law 195
subst 194 106 17 140 196
refl 17
law 198
subst 192 17 106 197 199
= 189 1
* 1 153
* 84 153
+ 167 203
+ 202 204
+ 52 205
* 177 106
* 179 193
= 1 208
= 208 1
+ 5 153
+ 1 84
* 211 212
+ 17 160
+ 5 82
* 214 215
= 216 1
+ 52 167
+ 202 203
+ 218 219
* 5 17
+ 221 119
* 5 160
* 82 160
+ 223 224
+ 222 225
= 226 1
+ 167 219
+ 52 228
+ 119 225
+ 221 230
+ 221 1
= 231 232
+ 223 1
+ 119 234
+ 223 120
= 235 236
+ 203 8
+ 203 1
+ 5 239
= 238 240
all 241
spec 34 167 140
spec 242 202 243
spec 237 203 244
refl 229
law 246
subst 233 228 205 245 247
+ 222 1
+ 221 120
= 249 250
* 17 84
+ 252 5
+ 253 1
+ 252 8
= 254 255
all 256
spec 23 52 140
spec 257 167 258
spec 251 219 259
subst 227 229 206 248 260
* 5 212
* 153 212
+ 262 263
* 17 215
* 160 215
+ 265 266
= 267 1
+ 218 263
+ 222 266
= 270 249
= 266 1
* 153 1
+ 273 154
* 160 5
+ 275 161
= 276 1
+ 202 154
+ 223 161
= 279 234
* 160 1
* 1 160
= 281 282
spec 54 153 140
spec 283 84 284
refl 278
law 286
subst 280 154 203 285 287
+ 1 161
= 276 289
spec 283 1 284
refl 274
law 292
subst 290 273 202 291 293
subst 277 278 219 288 294
* 160 8
+ 275 281
= 296 297
v n7
* 299 8
* 299 5
* 299 1
+ 301 302
= 300 303
all 304
spec 62 153 140
spec 305 1 306
spec 298 84 307
subst 272 274 219 295 308
refl 269
law 310
subst 271 263 219 309 311
+ 1 266
= 267 313
= 265 1
+ 47 167
+ 57 119
+ 1 119
= 317 318
* 1 17
= 58 320
spec 54 5 140
spec 321 1 322
refl 316
law 324
subst 319 47 52 323 325
* 84 8
* 84 1
+ 95 328
= 327 329
all 330
spec 62 5 140
spec 331 1 332
spec 60 84 333
subst 315 316 218 326 334
refl 264
law 336
subst 314 262 218 335 337
subst 268 269 220 312 338
* 214 1
+ 58 281
= 340 341
+ 84 5
* 343 1
+ 328 47
= 344 345
all 346
spec 68 5 140
spec 347 153 348
spec 342 212 349
subst 217 264 220 339 350
subst 217 220 206 261 351
* 211 106
* 214 193
= 354 340
+ 1 82
= 83 356
spec 15 84 140
spec 357 1 358
refl 353
law 360
subst 355 106 212 359 361
* 1 193
= 208 363
+ 160 1
+ 1 160
= 365 366
spec 15 153 140
spec 367 5 368
refl 207
law 370
subst 364 177 211 369 371
subst 210 353 213 362 372
subst 210 213 206 352 373
subst 209 207 206 374 371
+ 202 167
+ 52 376
+ 203 377
+ 223 119
+ 221 379
+ 224 380
= 381 1
+ 203 376
+ 52 383
+ 224 379
+ 221 385
= 386 232
= 385 1
+ 203 167
+ 202 389
+ 224 119
+ 223 391
= 392 234
+ 224 1
+ 1 224
= 394 395
spec 15 203 140
spec 396 167 397
refl 390
law 399
subst 393 389 204 398 400
+ 224 234
+ 223 394
= 402 403
* 153 299
+ 405 8
+ 405 1
+ 5 407
= 406 408
all 409
spec 34 203 140
spec 410 202 411
spec 404 167 412
subst 388 390 205 401 413
refl 384
law 415
subst 387 383 205 414 416
+ 224 232
+ 221 394
= 418 419
spec 410 52 411
spec 420 376 421
subst 382 384 206 417 422
* 177 1
+ 167 424
+ 203 425
+ 224 188
= 427 394
= 188 1
+ 52 202
+ 167 430
+ 221 223
+ 119 432
= 433 1
+ 167 202
+ 52 435
+ 119 223
+ 221 437
= 438 232
= 120 318
spec 15 167 140
spec 440 202 441
refl 436
law 443
subst 439 435 376 442 444
+ 119 232
= 446 250
spec 242 52 243
spec 447 202 448
subst 434 436 377 445 449
= 188 120
= 187 1
* 211 1
* 214 5
= 454 1
+ 47 273
+ 57 275
= 457 1
+ 52 273
+ 221 275
= 460 232
refl 459
law 462
subst 461 273 202 291 463
+ 1 275
= 457 465
refl 456
law 467
subst 466 47 52 323 468
subst 458 459 430 464 469
spec 342 1 349
subst 455 456 430 470 471
= 187 52
refl 424
law 474
subst 473 177 211 369 475
subst 452 453 430 472 476
refl 425
law 478
subst 451 424 430 477 479
subst 429 431 377 450 480
refl 426
law 482
subst 428 425 377 481 483
+ 1 188
= 189 485
+ 154 425
refl 487
law 488
subst 486 154 203 285 489
subst 201 426 378 484 490
subst 201 378 206 423 491
subst 201 206 207 375 492
subst 191 106 17 200 493
subst 176 177 82 186 494
mp 171 172 495
intro 496
mp 166 140 497
intro 498
gen 499
mp 109 140 500
intro 501
dne 502
mp 159 140 503
intro 504
gen 505
mp 87 140 506
intro 507
dne 508
intro 509
intro 510
gen 511
gen 512
gen 513
gen 514
mp 105 152 515
intro 516
+ 1 0
= 518 1
spec 78 0 140
add0 1
law 521
mp 519 520 522
intro 523
gen 524
mp 81 517 525
intro 526
s 1
* 57 528
* 5 528
* 17 530
= 529 531
imp 72 532
all 533
* 47 0
* 1 0
* 5 536
= 535 537
ind 72
* 57 0
= 540 1
= 0 1
* 5 0
* 17 0
= 544 58
= 1 543
mul0 1
law 547
refl 536
law 549
subst 546 536 0 548 550
refl 543
law 552
subst 545 0 536 551 553
= 1 544
mul0 5
law 556
subst 555 543 0 557 553
subst 542 543 537 554 558
mul0 47
law 560
subst 541 0 537 559 561
mp 538 539 562
* 131 6
= 564 1
+ 70 57
* 131 5
+ 567 131
= 568 1
+ 71 57
* 84 57
+ 571 131
= 572 1
+ 47 5
* 17 574
+ 57 17
* 84 576
= 577 328
* 17 6
= 1 579
mulS 5 1
law 581
refl 530
law 583
subst 580 530 574 582 584
refl 575
law 586
subst 578 574 530 585 587
= 1 577
+ 57 1
* 84 590
+ 571 328
= 591 592
* 82 8
* 82 5
+ 595 168
= 594 596
all 597
spec 62 17 140
spec 598 47 599
spec 593 5 600
subst 589 575 570 601 587
subst 573 575 531 588 602
+ 1 131
= 568 604
refl 566
law 606
subst 605 70 71 140 607
subst 569 570 531 603 608
mulS 57 1
law 610
subst 565 566 531 609 611
intro 612
gen 613
mp 534 563 614
gen 615
gen 616
mp 75 527 617
intro 618
+ 84 17
* 620 5
= 621 1
* 1 18
* 5 620
= 624 1
+ 320 52
+ 167 221
= 627 1
+ 58 52
+ 95 221
+ 95 1
= 630 631
spec 54 1 140
spec 53 5 633
refl 629
law 635
subst 632 52 47 634 636
+ 1 221
= 627 638
spec 53 17 633
refl 626
law 641
subst 639 320 58 640 642
subst 628 629 65 637 643
* 5 106
+ 167 47
= 645 646
spec 62 1 140
spec 61 17 648
spec 647 5 649
subst 625 626 65 644 650
* 620 1
* 1 620
= 652 653
spec 54 18 140
spec 654 1 655
subst 622 623 65 651 656
gen 657
gen 658
gen 659
mp 69 619 660
intro 661
+ 5 528
* 17 663
* 17 528
+ 57 665
= 664 666
imp 60 667
all 668
* 5 518
+ 47 543
= 670 671
ind 60
+ 5 0
* 17 674
= 675 1
= 57 1
+ 47 0
+ 57 0
= 679 590
refl 678
law 681
subst 680 0 543 558 682
= 1 679
add0 47
law 685
subst 684 678 47 686 682
subst 677 678 671 683 687
= 675 58
refl 670
law 690
subst 689 518 1 522 691
subst 676 47 671 688 692
mp 672 673 693
+ 17 6
* 84 695
= 696 1
* 17 9
s 18
* 84 699
= 700 1
+ 56 17
* 84 18
+ 703 84
= 704 1
+ 59 17
+ 131 95
+ 707 84
= 708 1
+ 58 17
+ 57 710
+ 95 84
+ 131 712
= 713 132
* 84 6
= 1 715
mulS 17 1
law 717
refl 665
law 719
subst 716 665 710 718 720
refl 711
law 722
subst 714 710 665 721 723
+ 707 1
+ 131 631
= 725 726
* 82 84
+ 728 5
+ 729 1
+ 728 8
= 730 731
all 732
spec 23 57 140
spec 733 58 734
spec 727 17 735
subst 709 711 666 724 736
= 704 212
refl 702
law 739
subst 738 56 59 140 740
subst 705 706 666 737 741
mulS 17 8
law 743
subst 701 702 666 742 744
= 696 328
addS 5 1
law 747
refl 664
law 749
subst 746 663 9 748 750
subst 697 698 666 745 751
intro 752
gen 753
mp 669 694 754
gen 755
gen 756
mp 63 662 757
intro 758
* 528 5
= 530 760
imp 53 761
all 762
= 536 36
ind 53
= 543 1
* 0 5
= 1 767
spec 37 1 140
refl 36
law 770
subst 768 36 0 769 771
subst 766 0 36 772 548
mp 764 765 773
= 579 1
= 576 1
+ 52 5
* 6 17
= 1 778
spec 50 1 140
spec 49 5 780
refl 760
law 782
subst 779 760 777 781 783
+ 1 17
= 576 785
refl 574
law 787
subst 786 47 52 140 788
subst 776 777 760 784 789
subst 775 574 760 790 582
intro 791
gen 792
mp 763 774 793
gen 794
mp 55 759 795
intro 796
* 6 528
+ 530 528
= 798 799
imp 49 800
all 801
* 528 0
+ 536 0
= 803 804
ind 49
* 6 0
= 807 1
+ 543 0
= 1 809
add0 536
law 811
refl 804
law 813
subst 810 804 536 812 814
subst 542 536 804 815 551
mul0 528
law 817
subst 808 0 804 816 818
mp 805 806 819
s 17
* 821 6
= 822 1
+ 46 6
* 821 5
+ 825 821
= 826 1
+ 48 6
+ 57 5
+ 829 821
= 830 1
+ 48 5
s 832
+ 829 17
s 834
= 835 1
+ 574 1
s 837
+ 576 5
s 839
= 840 1
+ 574 528
+ 576 6
+ 1 6
= 843 844
refl 842
law 846
subst 845 574 530 585 847
= 1 843
addS 574 1
law 850
subst 849 842 838 851 847
subst 841 842 799 848 852
= 835 528
+ 829 1
+ 590 5
= 855 856
+ 131 5
+ 858 1
+ 132 5
= 859 860
all 861
spec 29 47 140
spec 862 1 863
spec 857 5 864
refl 833
law 866
subst 854 832 837 865 867
subst 836 838 799 853 868
addS 48 5
law 870
subst 831 833 799 869 871
+ 1 821
= 826 873
refl 824
law 875
subst 874 46 48 140 876
subst 827 828 799 872 877
mulS 6 1
law 879
subst 823 824 799 878 880
intro 881
gen 882
mp 802 820 883
gen 884
mp 51 797 885
intro 886
* 39 528
= 888 528
imp 44 889
all 890
* 39 0
= 892 0
ind 44
mul0 39
law 895
mp 893 894 896
* 39 6
= 898 1
+ 43 39
* 39 5
+ 901 39
= 902 1
+ 43 0
s 904
+ 901 0
s 906
= 907 1
s 43
s 901
= 910 528
refl 909
law 912
subst 911 43 1 140 913
= 907 528
add0 43
law 916
refl 905
law 918
subst 915 904 43 917 919
subst 908 909 528 914 920
addS 43 0
law 922
subst 903 905 528 921 923
mulS 39 1
law 925
subst 899 900 528 924 926
intro 927
gen 928
mp 891 897 929
mp 45 887 930
intro 931
* 5 39
= 933 1
+ 536 1
+ 543 5
= 936 1
spec 3 1 140
= 936 13
refl 935
law 940
subst 939 536 0 548 941
subst 937 2 1 938 942
mulS 1 0
law 944
subst 934 935 1 943 945
gen 946
mp 42 932 947
intro 948
* 0 528
= 950 0
imp 37 951
all 952
* 0 0
= 954 0
ind 37
mul0 0
law 957
mp 955 956 958
* 0 6
= 960 1
+ 36 0
+ 767 0
= 963 1
add0 36
law 965
subst 964 36 0 140 966
mulS 0 1
law 968
subst 961 962 0 967 969
intro 970
gen 971
mp 953 959 972
mp 38 949 973
intro 974
+ 84 18
= 976 1
+ 620 5
= 978 1
+ 5 17
+ 980 1
+ 17 84
+ 982 1
+ 17 106
= 983 984
+ 343 1
+ 84 8
= 986 987
all 988
spec 23 5 140
spec 989 17 990
spec 985 1 991
= 978 13
= 106 212
spec 15 17 140
spec 994 5 995
refl 19
law 997
subst 993 18 980 996 998
subst 979 981 31 992 999
= 1 978
+ 620 1
+ 84 25
= 1002 1003
+ 193 1
+ 82 8
= 1005 1006
all 1007
spec 23 17 140
spec 1008 5 1009
spec 1004 1 1010
subst 1001 19 20 1011 998
subst 977 19 31 1000 1012
gen 1013
gen 1014
gen 1015
mp 35 975 1016
intro 1017
+ 17 13
+ 343 17
= 1 1020
spec 1008 1 1009
spec 988 5 1022
refl 26
law 1024
subst 1021 26 1019 1023 1025
= 976 106
= 25 785
spec 15 5 140
spec 1028 1 1029
refl 20
law 1031
subst 1027 8 13 1030 1032
subst 977 1019 26 1026 1033
subst 979 20 26 1034 1011
gen 1035
gen 1036
gen 1037
mp 30 1018 1038
intro 1039
+ 18 528
+ 17 663
= 1041 1042
imp 21 1043
all 1044
+ 8 0
+ 5 518
= 1046 1047
ind 21
+ 18 0
= 1050 1
= 18 25
= 1 674
refl 518
law 1054
subst 1053 518 1 522 1055
refl 8
law 1057
subst 1052 1 518 1056 1058
add0 8
law 1060
subst 1051 8 1047 1059 1061
mp 1048 1049 1062
+ 620 6
= 1064 1
s 19
s 978
= 1067 1
s 20
s 976
= 1070 1
+ 17 9
+ 84 699
= 1073 106
= 1 695
refl 663
law 1076
subst 1075 663 9 748 1077
refl 1072
law 1079
subst 1074 9 663 1078 1080
= 1 1073
addS 17 8
law 1083
subst 1082 1072 1069 1084 1080
subst 1071 1072 1042 1081 1085
= 1067 528
refl 1066
law 1088
subst 1087 19 20 140 1089
subst 1068 1069 1042 1086 1090
addS 18 1
law 1092
subst 1065 1066 1042 1091 1093
intro 1094
gen 1095
mp 1045 1063 1096
gen 1097
gen 1098
mp 24 1040 1099
intro 1100
+ 528 5
= 663 1102
imp 14 1103
all 1104
= 518 2
ind 14
= 674 1
+ 0 5
= 1 1109
refl 2
law 1111
subst 1110 2 1 938 1112
subst 1108 1 2 1113 522
mp 1106 1107 1114
= 695 1
= 699 1
s 13
+ 6 17
= 1 1119
spec 11 1 140
spec 10 5 1121
refl 1102
law 1123
subst 1120 1102 1118 1122 1124
= 699 528
refl 9
law 1127
subst 1126 8 13 140 1128
subst 1117 1118 1102 1125 1129
subst 1116 9 1102 1130 748
intro 1131
gen 1132
mp 1105 1115 1133
gen 1134
mp 16 1101 1135
intro 1136
+ 6 528
s 663
= 1138 1139
imp 10 1140
all 1141
+ 528 0
s 518
= 1143 1144
ind 10
+ 6 0
= 1147 1
= 6 528
refl 528
law 1150
subst 1149 1 518 1056 1151
add0 528
law 1153
subst 1148 528 1144 1152 1154
mp 1145 1146 1155
+ 821 6
= 1157 1
s 7
+ 821 5
s 1160
= 1161 1
s 9
s 699
= 1164 528
refl 1163
law 1166
subst 1165 9 663 1078 1167
= 1161 528
refl 1159
law 1170
subst 1169 7 9 140 1171
subst 1162 1163 1139 1168 1172
addS 6 1
law 1174
subst 1158 1159 1139 1173 1175
intro 1176
gen 1177
mp 1142 1156 1178
gen 1179
mp 12 1137 1180
intro 1181
+ 0 528
= 1183 528
imp 3 1184
all 1185
+ 0 0
= 1187 0
ind 3
add0 0
law 1190
mp 1188 1189 1191
+ 0 6
= 1193 1
s 2
s 1109
= 1196 528
refl 1195
law 1198
subst 1197 2 1 140 1199
addS 0 1
law 1201
subst 1194 1195 528 1200 1202
intro 1203
gen 1204
mp 1186 1192 1205
mp 4 1182 1206"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n2 * n0) + n3) = (n2 * n1)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n2 * n0) + n3) = (n2 * n1))))))) :=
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
