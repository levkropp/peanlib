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
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
+ 0 3
+ 1 3
= 5 6
bot
imp 7 8
+ 3 1
= 10 3
imp 11 8
all 12
imp 13 8
s 3
+ 15 1
v n2
+ 17 0
= 16 18
imp 19 8
all 20
imp 21 8
v n3
* 23 0
* 17 1
+ 24 25
* 1 23
* 0 17
+ 27 28
+ 3 29
+ 26 30
* 17 0
* 23 1
+ 32 33
* 0 23
* 1 17
+ 35 36
+ 3 37
+ 34 38
= 31 39
imp 40 8
imp 22 41
imp 42 8
imp 43 8
imp 14 44
imp 45 8
imp 9 46
imp 4 47
all 48
all 49
all 50
all 51"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
= 2 5
bot
imp 49 50
all 51
imp 52 50
all 53
= 1 0
imp 55 50
s 1
= 5 57
imp 58 50
all 59
imp 60 50
imp 56 61
all 62
= 25 5
imp 64 50
all 65
imp 66 50
= 5 1
imp 68 50
s 17
+ 70 1
= 71 5
imp 72 50
all 73
imp 74 50
imp 69 75
imp 67 76
all 77
all 78
= 8 0
imp 80 55
all 81
all 82
s 0
+ 84 1
= 85 18
imp 86 50
all 87
imp 88 50
v n3
* 90 5
* 17 1
+ 91 92
* 1 90
* 5 17
+ 94 95
+ 0 96
+ 93 97
* 17 5
* 90 1
+ 99 100
* 5 90
* 1 17
+ 102 103
+ 0 104
+ 101 105
= 98 106
imp 107 50
imp 89 108
imp 109 50
= 2 0
imp 111 50
all 112
imp 113 50
hyp
spec 53 0 115
mp 114 115 116
= 0 8
imp 118 50
= 2 18
imp 120 50
all 121
imp 122 50
= 0 1
imp 124 50
= 85 5
imp 126 50
all 127
imp 128 50
imp 125 129
imp 53 130
spec 78 0 115
spec 131 8 132
spec 53 8 115
mp 123 133 134
+ 5 0
+ 1 0
= 136 137
= 5 0
+ 17 0
= 140 1
= 17 1
= 1 136
add0 1
law 144
refl 137
law 146
subst 143 137 1 145 147
= 1 5
refl 1
law 150
subst 149 1 0 115 151
subst 124 1 137 148 152
subst 142 0 137 153 115
add0 5
law 155
subst 141 5 137 154 156
intro 157
= 13 0
spec 82 1 115
spec 81 5 160
+ 5 17
= 162 1
= 1 18
+ 1 17
= 25 165
spec 15 5 115
spec 166 1 167
refl 8
law 169
subst 164 8 13 168 170
subst 163 8 0 115 171
mp 159 161 172
mp 139 158 173
intro 174
= 25 0
imp 176 55
spec 82 5 115
spec 177 1 178
mp 80 179 115
mp 55 175 180
mp 138 115 181
intro 182
dne 183
intro 184
refl 0
law 186
subst 55 0 8 115 187
mp 80 185 188
intro 189
mp 119 135 190
mp 89 115 191
v n4
* 193 17
+ 194 91
* 5 193
* 17 90
+ 196 197
+ 0 198
+ 195 199
= 200 1
+ 95 102
+ 94 202
+ 103 203
* 90 17
* 193 5
+ 205 206
* 17 193
+ 208 102
+ 0 209
+ 207 210
= 1 211
= 211 1
+ 103 102
+ 96 214
+ 102 208
+ 198 216
= 217 1
+ 103 202
+ 94 219
+ 102 1
+ 196 221
+ 196 1
+ 102 223
= 222 224
v n5
* 17 226
+ 227 8
+ 227 1
+ 5 229
= 228 230
all 231
spec 34 94 115
spec 232 103 233
spec 225 202 234
+ 95 214
+ 94 236
+ 197 216
+ 196 238
= 239 223
+ 197 221
+ 197 1
+ 102 242
= 241 243
* 90 193
+ 245 8
+ 245 1
+ 5 247
= 246 248
all 249
spec 34 95 115
spec 250 103 251
spec 244 102 252
refl 237
law 254
subst 240 236 219 253 255
+ 198 1
+ 196 242
= 257 258
+ 227 5
+ 260 1
= 261 228
all 262
spec 23 94 115
spec 263 95 264
spec 259 214 265
subst 218 237 220 256 266
subst 218 220 204 235 267
+ 96 105
+ 198 210
= 270 257
= 210 1
+ 0 214
spec 3 214 115
= 210 2
+ 208 1
+ 1 208
= 276 277
spec 15 102 115
spec 278 103 279
refl 105
law 281
subst 275 104 214 280 282
subst 272 273 214 274 283
refl 269
law 285
subst 271 105 214 284 286
+ 1 210
= 211 288
= 207 1
+ 95 94
+ 1 197
= 242 292
spec 15 95 115
spec 293 94 294
+ 95 100
+ 197 206
= 297 242
* 193 1
* 1 193
= 299 300
spec 47 90 115
spec 301 1 302
refl 296
law 304
subst 298 100 94 303 305
+ 1 206
= 207 307
= 100 94
spec 47 17 115
spec 309 5 310
refl 101
law 312
subst 308 99 95 311 313
subst 290 296 291 306 314
subst 290 291 96 295 315
refl 106
law 317
subst 289 101 96 316 318
subst 213 269 215 287 319
subst 213 215 204 268 320
subst 212 106 204 321 318
+ 214 96
+ 216 198
= 324 1
+ 102 96
+ 103 326
+ 208 198
+ 102 328
= 329 221
= 328 1
+ 102 95
+ 94 332
+ 208 197
+ 196 334
= 335 223
spec 278 95 279
refl 333
law 338
subst 336 332 202 337 339
+ 208 223
+ 196 276
= 341 342
* 90 226
+ 344 8
+ 344 1
+ 5 346
= 345 347
all 348
spec 34 102 115
spec 349 94 350
spec 343 95 351
subst 331 333 203 340 352
refl 327
law 354
subst 330 326 203 353 355
+ 216 1
+ 102 276
= 357 358
+ 208 5
+ 360 1
+ 208 8
= 361 362
all 363
spec 23 103 115
spec 364 102 365
spec 359 96 366
subst 325 327 204 356 367
+ 214 97
+ 216 199
= 370 357
spec 3 96 115
refl 369
law 373
subst 371 97 96 372 374
+ 1 199
= 200 376
= 195 1
+ 102 92
+ 208 91
= 380 276
spec 309 1 310
refl 379
law 383
subst 381 92 103 382 384
+ 1 91
= 195 386
spec 301 5 302
refl 93
law 389
subst 387 91 102 388 390
subst 378 379 104 385 391
subst 378 104 214 280 392
refl 98
law 394
subst 377 93 214 393 395
subst 201 369 323 375 396
subst 201 323 204 368 397
subst 201 204 106 322 398
mp 107 192 399
intro 400
mp 110 117 401
intro 402
intro 403
intro 404
gen 405
gen 406
gen 407
gen 408
intro 409
+ 5 57
= 411 0
= 57 0
imp 412 413
imp 81 414
all 415
= 137 0
= 0 0
imp 417 418
ind 81
intro 187
mp 419 420 421
= 9 0
nz 8
law 424
s 18
= 426 1
+ 17 6
= 1 428
addS 5 1
law 430
refl 411
law 432
subst 429 411 9 431 433
subst 427 411 0 115 434
mp 423 425 435
intro 436
dne 437
intro 438
intro 439
gen 440
mp 416 422 441
gen 442
mp 83 410 443
intro 444
s 90
+ 446 1
= 447 17
imp 448 50
all 449
imp 450 50
spec 62 1 115
mp 56 452 115
s 193
+ 454 1
= 455 90
imp 456 50
all 457
imp 458 50
spec 457 1 115
+ 454 5
= 461 1
+ 90 5
= 1 90
+ 193 17
= 1 465
refl 463
law 467
subst 466 463 17 115 468
refl 17
law 470
subst 464 17 463 469 471
+ 193 1
= 461 473
= 1 17
refl 5
law 476
subst 475 5 57 115 477
+ 1 90
+ 84 479
+ 90 57
+ 193 6
= 1 482
= 482 1
+ 90 85
+ 84 5
+ 193 486
= 487 1
+ 90 1
+ 84 489
+ 193 5
+ 84 491
= 492 85
+ 1 193
= 473 494
spec 15 90 115
spec 495 1 496
refl 490
law 498
subst 493 489 479 497 499
+ 193 85
+ 84 473
= 501 502
+ 226 8
+ 226 1
+ 5 505
= 504 506
all 507
spec 34 90 115
spec 508 84 509
spec 503 1 510
subst 488 490 480 500 511
= 482 473
= 6 1
+ 1 84
spec 15 1 115
spec 14 84 516
+ 5 84
= 1 518
= 518 1
s 137
s 136
= 522 57
refl 521
law 524
subst 523 137 1 145 525
addS 1 0
law 527
subst 520 521 57 526 528
refl 515
law 530
subst 519 515 57 529 531
subst 514 515 85 517 532
refl 481
law 534
subst 513 57 85 533 535
subst 484 485 480 512 536
subst 483 481 480 537 535
+ 84 90
+ 539 1
+ 84 193
+ 541 5
= 542 1
+ 541 1
= 544 502
+ 486 1
+ 84 8
= 546 547
all 548
spec 23 84 115
spec 549 90 550
spec 545 1 551
subst 543 490 480 500 552
= 461 13
= 454 1
+ 90 84
spec 495 84 496
+ 193 84
= 1 558
= 558 1
+ 90 0
s 561
+ 193 0
s 563
= 564 57
add0 90
law 566
refl 562
law 568
subst 565 561 90 567 569
addS 90 0
law 571
subst 560 562 446 570 572
refl 556
law 574
subst 559 556 446 573 575
subst 555 556 539 557 576
refl 447
law 578
subst 554 446 539 577 579
subst 462 540 480 553 580
subst 462 480 481 538 581
subst 474 57 5 478 582
subst 462 463 17 472 583
mp 448 460 584
intro 585
mp 459 115 586
intro 587
gen 588
mp 60 453 589
intro 590
dne 591
mp 451 115 592
intro 593
= 17 5
= 90 1
= 90 489
= 1 561
add0 17
law 599
refl 140
law 601
subst 598 140 17 600 602
subst 597 0 1 152 603
subst 596 25 5 115 604
mp 595 115 605
intro 606
dne 607
mp 451 115 608
intro 609
mp 56 594 610
intro 611
dne 612
mp 451 115 613
intro 614
gen 615
mp 66 115 616
intro 617
dne 618
intro 619
intro 620
gen 621
gen 622
mp 79 445 623
intro 624
imp 413 50
= 6 57
imp 627 50
all 628
imp 629 50
imp 626 630
imp 62 631
all 632
imp 418 50
= 0 57
imp 635 50
all 636
imp 637 50
imp 634 638
ind 62
mp 418 115 187
intro 641
dne 642
intro 643
mp 639 640 644
= 57 57
spec 628 1 115
refl 57
law 648
mp 646 647 649
intro 650
intro 651
intro 652
gen 653
mp 633 645 654
mp 63 625 655
intro 656
spec 51 1 115
spec 3 1 115
mp 3 658 659
intro 660
gen 661
mp 54 657 662
intro 663
* 5 57
* 57 5
= 665 666
imp 46 667
all 668
* 1 0
= 670 36
ind 46
* 5 0
= 673 1
* 0 5
= 1 675
spec 37 1 115
refl 36
law 678
subst 676 36 0 677 679
mul0 1
law 681
subst 674 0 36 680 682
mp 671 672 683
* 17 6
= 685 1
+ 40 5
+ 99 17
= 688 1
+ 45 5
* 6 17
= 1 691
spec 43 1 115
spec 42 5 693
refl 666
law 695
subst 692 666 690 694 696
= 688 165
refl 687
law 699
subst 698 40 45 115 700
subst 689 690 666 697 701
mulS 5 1
law 703
subst 686 687 666 702 704
intro 705
gen 706
mp 669 684 707
gen 708
mp 48 664 709
intro 710
* 6 57
+ 665 57
= 712 713
imp 42 714
all 715
* 57 0
+ 670 0
= 717 718
ind 42
* 6 0
= 721 1
+ 673 0
= 1 723
add0 670
law 725
refl 718
law 727
subst 724 718 670 726 728
= 1 673
refl 670
law 731
subst 730 670 0 682 732
subst 124 670 718 729 733
mul0 57
law 735
subst 722 0 718 734 736
mp 719 720 737
* 70 6
= 739 1
+ 39 6
* 70 5
+ 742 70
= 743 1
+ 41 6
+ 99 5
+ 746 70
= 747 1
+ 41 5
s 749
+ 746 17
s 751
= 752 1
+ 687 1
s 754
+ 688 5
s 756
= 757 1
+ 687 57
+ 688 6
+ 1 6
= 760 761
= 1 685
refl 665
law 764
subst 763 665 687 704 765
refl 759
law 767
subst 762 687 665 766 768
= 1 760
addS 687 1
law 771
subst 770 759 755 772 768
subst 758 759 713 769 773
= 752 57
+ 746 1
+ 99 1
+ 777 5
= 776 778
+ 205 5
+ 780 1
+ 205 1
+ 782 5
= 781 783
all 784
spec 29 40 115
spec 785 1 786
spec 779 5 787
refl 750
law 789
subst 775 749 754 788 790
subst 753 755 713 774 791
addS 41 5
law 793
subst 748 750 713 792 794
+ 1 70
= 743 796
refl 741
law 798
subst 797 39 41 115 799
subst 744 745 713 795 800
mulS 6 1
law 802
subst 740 741 713 801 803
intro 804
gen 805
mp 716 738 806
gen 807
mp 44 711 808
intro 809
* 0 57
= 811 0
imp 37 812
all 813
* 0 0
= 815 0
ind 37
mul0 0
law 818
mp 816 817 819
* 0 6
= 821 1
+ 36 0
+ 675 0
= 824 1
add0 36
law 826
subst 825 36 0 115 827
mulS 0 1
law 829
subst 822 823 0 828 830
intro 831
gen 832
mp 814 820 833
mp 38 810 834
intro 835
+ 90 18
= 837 1
+ 90 17
+ 839 5
= 840 1
+ 162 1
+ 17 90
+ 843 1
+ 17 489
= 844 845
+ 463 1
+ 90 8
= 847 848
all 849
spec 23 5 115
spec 850 17 851
spec 846 1 852
= 840 13
= 489 479
spec 15 17 115
spec 855 5 856
refl 19
law 858
subst 854 18 162 857 859
subst 841 842 31 853 860
= 1 840
+ 839 1
+ 90 25
= 863 864
+ 491 1
+ 193 8
= 866 867
all 868
spec 23 17 115
spec 869 5 870
spec 865 1 871
subst 862 19 20 872 859
subst 838 19 31 861 873
gen 874
gen 875
gen 876
mp 35 836 877
intro 878
+ 17 13
+ 463 17
= 1 881
spec 869 1 870
spec 849 5 883
refl 26
law 885
subst 882 26 880 884 886
= 837 489
refl 20
law 889
subst 888 8 13 168 890
subst 838 880 26 887 891
subst 841 20 26 892 872
gen 893
gen 894
gen 895
mp 30 879 896
intro 897
+ 18 57
+ 17 411
= 899 900
imp 21 901
all 902
+ 8 0
+ 5 137
= 904 905
ind 21
+ 18 0
= 908 1
= 18 25
subst 910 1 137 148 170
add0 8
law 912
subst 909 8 905 911 913
mp 906 907 914
+ 839 6
= 916 1
s 19
s 840
= 919 1
s 20
s 837
= 922 1
+ 17 9
+ 90 426
= 925 489
refl 924
law 927
subst 926 9 411 434 928
= 1 925
addS 17 8
law 931
subst 930 924 921 932 928
subst 923 924 900 929 933
= 919 57
refl 918
law 936
subst 935 19 20 115 937
subst 920 921 900 934 938
addS 18 1
law 940
subst 917 918 900 939 941
intro 942
gen 943
mp 903 915 944
gen 945
gen 946
mp 24 898 947
intro 948
+ 57 5
= 411 950
imp 14 951
all 952
= 137 2
ind 14
= 136 1
+ 0 5
= 1 957
refl 2
law 959
subst 958 2 1 659 960
subst 956 1 2 961 145
mp 954 955 962
= 428 1
s 13
+ 6 17
= 1 966
spec 11 1 115
spec 10 5 968
refl 950
law 970
subst 967 950 965 969 971
= 426 57
refl 9
law 974
subst 973 8 13 115 975
subst 427 965 950 972 976
subst 964 9 950 977 431
intro 978
gen 979
mp 953 963 980
gen 981
mp 16 949 982
intro 983
+ 6 57
s 411
= 985 986
imp 10 987
all 988
+ 57 0
= 990 521
ind 10
+ 6 0
= 993 1
subst 627 1 137 148 649
add0 57
law 996
subst 994 57 521 995 997
mp 991 992 998
+ 70 6
= 1000 1
s 7
+ 70 5
s 1003
= 1004 1
s 9
s 426
= 1007 57
refl 1006
law 1009
subst 1008 9 411 434 1010
= 1004 57
refl 1002
law 1013
subst 1012 7 9 115 1014
subst 1005 1006 986 1011 1015
addS 6 1
law 1017
subst 1001 1002 986 1016 1018
intro 1019
gen 1020
mp 989 999 1021
gen 1022
mp 12 984 1023
intro 1024
+ 0 57
= 1026 57
imp 3 1027
all 1028
+ 0 0
= 1030 0
ind 3
add0 0
law 1033
mp 1031 1032 1034
+ 0 6
= 1036 1
s 2
s 957
= 1039 57
refl 1038
law 1041
subst 1040 2 1 115 1042
addS 0 1
law 1044
subst 1037 1038 57 1043 1045
intro 1046
gen 1047
mp 1029 1035 1048
mp 4 1025 1049"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 * n3) = 0) → ((((n2 + 0) = (n3 + 0)) → False) → ((((∀ n4 : Nat, (((0 + n4) = 0) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n2 + n3)) → False)) → False) → (((((n0 * n2) + (n1 * n3)) + (0 + ((n3 * n0) + (n2 * n1)))) = (((n1 * n2) + (n0 * n3)) + (0 + ((n2 * n0) + (n3 * n1))))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 * n3) = 0) → ((((n2 + 0) = (n3 + 0)) → False) → ((∃ n4 : Nat, ((0 + n4) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n2 + n3))) ∧ ((((n0 * n2) + (n1 * n3)) + (0 + ((n3 * n0) + (n2 * n1)))) = (((n1 * n2) + (n0 * n3)) + (0 + ((n2 * n0) + (n3 * n1))))))))))))) :=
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
