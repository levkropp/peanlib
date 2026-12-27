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
  peanis_table% "z
s 0
= 0 1
bot
imp 2 3"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
+ 51 1
= 140 6
imp 141 89
all 142
imp 143 89
all 144
= 140 51
imp 146 89
all 147
imp 148 89
= 140 5
imp 150 89
all 151
imp 152 89
= 0 1
imp 154 89
imp 153 155
hyp
spec 138 0 157
spec 156 51 158
spec 144 0 157
mp 149 159 160
intro 161
imp 92 144
spec 124 0 157
spec 163 1 164
spec 92 1 157
mp 92 165 166
gen 167
mp 145 162 168
intro 169
= 118 17
imp 171 89
all 172
imp 173 89
spec 130 5 157
= 8 17
imp 176 89
all 177
imp 178 89
s 102
+ 180 1
= 181 17
imp 182 89
all 183
imp 184 89
= 181 5
imp 186 89
all 187
imp 188 89
imp 98 189
imp 185 190
v n4
s 192
+ 193 1
= 194 17
imp 195 89
all 196
imp 197 89
= 194 5
imp 199 89
all 200
imp 201 89
imp 98 202
imp 198 203
all 204
spec 115 6 157
spec 205 1 206
spec 191 5 207
mp 135 208 157
= 1 5
spec 100 1 157
spec 99 5 211
= 1 17
refl 5
law 214
subst 213 5 1 157 215
mp 210 212 216
mp 179 209 217
mp 174 175 218
intro 219
intro 220
gen 221
gen 222
mp 139 170 223
intro 224
s 1
= 226 0
nz 1
law 228
+ 5 226
+ 5 0
= 230 231
+ 1 6
+ 1 0
= 233 234
= 6 0
imp 235 236
+ 1 117
= 238 13
= 117 5
imp 239 240
all 241
spec 46 226 157
spec 242 0 243
spec 237 5 244
+ 17 6
= 246 1
+ 117 5
= 248 1
+ 17 0
= 1 250
add0 5
law 252
refl 231
law 254
subst 251 231 5 253 255
subst 249 5 231 256 157
+ 51 13
= 1 248
+ 51 5
+ 260 1
+ 51 17
+ 262 5
= 263 1
+ 51 8
+ 51 18
= 266 140
= 25 42
spec 15 5 157
spec 268 1 269
refl 265
law 271
subst 267 8 13 270 272
+ 262 1
+ 51 25
= 274 275
= 261 265
all 277
spec 23 51 157
spec 278 5 279
spec 276 1 280
subst 264 265 258 273 281
= 248 13
= 117 1
+ 5 51
spec 268 51 269
+ 17 51
= 1 287
= 287 1
s 231
s 250
= 291 226
refl 290
law 293
subst 292 231 5 253 294
addS 5 0
law 296
subst 289 290 6 295 297
refl 285
law 299
subst 288 285 6 298 300
subst 284 285 260 286 301
refl 7
law 303
subst 283 6 260 302 304
subst 249 261 258 282 305
subst 259 7 258 306 304
+ 5 140
+ 17 260
= 309 1
+ 17 140
= 311 275
+ 102 8
+ 5 103
= 313 314
all 315
spec 34 5 157
spec 316 51 317
spec 312 1 318
subst 310 265 258 273 319
= 246 25
= 6 1
+ 1 51
spec 15 1 157
spec 14 51 324
= 1 285
= 285 1
s 234
= 290 226
add0 1
law 330
refl 328
law 332
subst 329 234 1 331 333
addS 1 0
law 335
subst 327 328 226 334 336
refl 323
law 338
subst 326 323 226 337 339
subst 322 323 140 325 340
refl 230
law 342
subst 321 226 140 341 343
subst 247 308 258 320 344
subst 247 258 7 307 345
subst 247 7 231 257 346
mp 232 245 347
mp 227 229 348
mp 89 157 349
intro 350
gen 351
mp 128 157 352
intro 353
dne 354
intro 355
gen 356
mp 131 225 357
intro 358
= 181 117
imp 360 89
all 361
imp 362 89
spec 361 1 157
+ 180 5
= 365 226
+ 102 5
= 1 367
refl 25
law 369
subst 368 25 5 157 370
subst 213 5 25 371 215
= 365 1
+ 51 42
s 25
s 367
= 1 376
= 376 1
+ 42 51
+ 5 102
+ 380 51
= 381 1
+ 1 262
= 308 265
spec 34 1 157
spec 33 51 385
spec 384 17 386
+ 1 287
+ 102 51
+ 5 389
= 390 8
+ 1 102
= 103 392
spec 15 17 157
spec 393 51 394
refl 388
law 396
subst 391 287 262 395 397
+ 380 1
= 399 314
spec 23 1 157
spec 22 17 401
spec 400 51 402
subst 382 388 383 398 403
subst 382 383 374 387 404
s 42
= 1 381
+ 42 0
s 408
+ 380 0
s 410
= 411 226
add0 42
law 413
refl 409
law 415
subst 412 408 42 414 416
addS 42 0
law 418
subst 382 409 406 417 419
refl 379
law 421
subst 407 379 406 420 422
= 376 226
spec 393 1 394
refl 375
law 426
subst 424 25 42 425 427
subst 378 406 379 423 428
subst 378 379 374 405 429
subst 377 375 374 430 427
+ 51 102
+ 432 5
= 433 1
+ 51 367
= 435 140
refl 275
law 437
subst 436 25 42 425 438
+ 432 1
+ 51 103
= 440 441
spec 278 17 279
spec 442 1 443
subst 434 275 374 439 444
= 365 13
= 180 1
= 1 389
= 389 1
+ 102 0
s 450
= 451 226
add0 17
law 453
refl 291
law 455
subst 452 250 17 454 456
addS 17 0
law 458
subst 449 291 117 457 459
refl 287
law 461
subst 448 287 117 460 462
subst 447 287 262 395 463
refl 118
law 465
subst 446 117 262 464 466
subst 373 274 374 445 467
subst 373 374 375 431 468
subst 366 25 5 372 469
mp 119 364 470
intro 471
mp 363 157 472
intro 473
gen 474
mp 97 157 475
intro 476
dne 477
intro 478
gen 479
gen 480
mp 125 359 481
intro 482
+ 192 1
= 484 17
imp 485 89
all 486
imp 487 89
v n5
+ 489 1
= 490 102
imp 491 89
all 492
imp 493 89
+ 192 8
= 495 17
spec 492 8 157
+ 489 18
= 498 1
= 1 102
+ 192 5
= 1 501
refl 103
law 503
subst 502 103 17 157 504
refl 17
law 506
subst 500 17 103 505 507
= 498 13
= 1 192
+ 489 17
= 1 511
refl 501
law 513
subst 512 501 102 157 514
refl 102
law 516
subst 510 102 501 515 517
+ 5 192
+ 1 519
+ 501 1
+ 511 5
= 1 522
= 522 1
+ 519 1
+ 17 489
+ 526 5
= 527 1
+ 1 192
+ 5 529
spec 316 1 317
spec 32 192 531
+ 5 484
+ 489 5
+ 17 534
= 535 25
+ 1 489
= 490 537
spec 15 192 157
spec 538 1 539
refl 533
law 541
subst 536 484 529 540 542
+ 526 1
+ 17 490
= 544 545
+ 367 1
= 547 313
all 548
spec 23 5 157
spec 549 192 550
spec 546 1 551
subst 528 533 530 543 552
subst 528 530 520 532 553
= 522 13
spec 538 5 539
refl 521
law 557
subst 555 501 519 556 558
subst 524 525 520 554 559
subst 523 521 520 560 558
+ 192 13
+ 5 17
+ 489 563
= 564 1
+ 1 501
+ 5 511
= 567 8
refl 566
law 569
subst 568 501 519 556 570
+ 489 8
+ 5 490
= 572 573
v n6
+ 575 8
+ 575 1
+ 5 577
= 576 578
all 579
spec 34 192 157
spec 580 1 581
spec 574 5 582
subst 565 566 520 571 583
= 498 490
refl 495
law 586
subst 585 8 13 270 587
subst 499 562 520 584 588
subst 499 520 521 561 589
subst 509 501 102 518 590
subst 499 103 17 508 591
mp 496 497 592
intro 593
mp 494 157 594
intro 595
gen 596
mp 106 157 597
intro 598
dne 599
mp 488 157 600
intro 601
gen 602
mp 106 157 603
intro 604
dne 605
intro 606
intro 607
gen 608
gen 609
gen 610
mp 116 483 611
intro 612
= 231 1
spec 96 0 157
= 250 1
subst 616 5 1 157 253
mp 614 615 617
intro 618
intro 619
gen 620
gen 621
mp 101 613 622
intro 623
spec 90 1 157
spec 3 1 157
mp 3 625 626
intro 627
gen 628
mp 93 624 629
intro 630
* 69 226
* 5 226
* 17 633
= 632 634
imp 84 635
all 636
* 59 0
* 1 0
* 5 639
= 638 640
ind 84
* 69 0
= 643 1
* 5 0
* 17 0
= 646 70
= 1 645
mul0 1
law 649
refl 639
law 651
subst 648 639 0 650 652
refl 645
law 654
subst 647 0 639 653 655
= 1 646
mul0 5
law 658
subst 657 645 0 659 655
subst 154 645 640 656 660
mul0 59
law 662
subst 644 0 640 661 663
mp 641 642 664
* 102 17
* 666 6
= 667 1
+ 82 69
* 666 5
+ 670 666
= 671 1
+ 83 69
* 102 69
+ 674 666
= 675 1
+ 59 5
* 17 677
+ 69 17
* 102 679
* 102 1
= 680 681
* 17 6
= 1 683
mulS 5 1
law 685
refl 633
law 687
subst 684 633 677 686 688
refl 678
law 690
subst 682 677 633 689 691
= 1 680
+ 69 1
* 102 694
+ 674 681
= 695 696
* 192 8
* 192 5
* 192 1
+ 699 700
= 698 701
all 702
spec 74 17 157
spec 703 59 704
spec 697 5 705
subst 693 678 673 706 691
subst 676 678 634 692 707
+ 1 666
= 671 709
refl 669
law 711
subst 710 82 83 157 712
subst 672 673 634 708 713
mulS 69 1
law 715
subst 668 669 634 714 716
intro 717
gen 718
mp 637 665 719
gen 720
gen 721
mp 87 631 722
intro 723
+ 102 17
* 725 5
= 726 1
* 1 18
* 5 725
= 729 1
* 1 17
+ 731 64
* 5 102
* 5 17
+ 733 734
= 735 1
+ 70 64
* 102 5
+ 738 734
+ 738 1
= 739 740
spec 66 1 157
spec 65 5 742
refl 737
law 744
subst 741 64 59 743 745
+ 1 734
= 735 747
spec 65 17 742
refl 732
law 750
subst 748 731 70 749 751
subst 736 737 77 746 752
* 5 103
+ 733 59
= 754 755
spec 74 1 157
spec 73 17 757
spec 756 5 758
subst 730 732 77 753 759
* 725 1
* 1 725
= 761 762
spec 66 18 157
spec 763 1 764
subst 727 728 77 760 765
gen 766
gen 767
gen 768
mp 81 724 769
intro 770
* 17 230
* 17 226
+ 69 773
= 772 774
imp 72 775
all 776
* 5 234
+ 59 645
= 778 779
ind 72
* 17 231
= 782 1
= 69 1
+ 59 0
+ 69 0
= 786 694
refl 785
law 788
subst 787 0 645 660 789
= 1 786
add0 59
law 792
subst 791 785 59 793 789
subst 784 785 779 790 794
= 782 70
refl 778
law 797
subst 796 234 1 331 798
subst 783 59 779 795 799
mp 780 781 800
* 102 246
= 802 1
* 17 9
s 18
* 102 805
= 806 1
+ 68 17
* 102 18
+ 809 102
= 810 1
+ 71 17
+ 666 738
+ 813 102
= 814 1
+ 70 17
+ 69 816
+ 738 102
+ 666 818
+ 666 1
= 819 820
* 102 6
= 1 822
mulS 17 1
law 824
refl 773
law 826
subst 823 773 816 825 827
refl 817
law 829
subst 821 816 773 828 830
+ 813 1
+ 666 740
= 832 833
* 192 102
+ 835 5
+ 836 1
+ 835 8
= 837 838
all 839
spec 23 69 157
spec 840 70 841
spec 834 17 842
subst 815 817 774 831 843
= 810 392
refl 808
law 846
subst 845 68 71 157 847
subst 811 812 774 844 848
mulS 17 8
law 850
subst 807 808 774 849 851
= 802 681
addS 5 1
law 854
refl 772
law 856
subst 853 230 9 855 857
subst 803 804 774 852 858
intro 859
gen 860
mp 777 801 861
gen 862
gen 863
mp 75 771 864
intro 865
* 226 5
= 633 867
imp 65 868
all 869
= 639 48
ind 65
= 645 1
* 0 5
= 1 874
spec 49 1 157
refl 48
law 877
subst 875 48 0 876 878
subst 873 0 48 879 650
mp 871 872 880
= 683 1
= 679 1
+ 64 5
* 6 17
= 1 885
spec 62 1 157
spec 61 5 887
refl 867
law 889
subst 886 867 884 888 890
= 679 42
refl 677
law 893
subst 892 59 64 157 894
subst 883 884 867 891 895
subst 882 677 867 896 686
intro 897
gen 898
mp 870 881 899
gen 900
mp 67 866 901
intro 902
* 6 226
+ 633 226
= 904 905
imp 61 906
all 907
* 226 0
+ 639 0
= 909 910
ind 61
* 6 0
= 913 1
+ 645 0
= 1 915
add0 639
law 917
refl 910
law 919
subst 916 910 639 918 920
subst 154 639 910 921 653
mul0 226
law 923
subst 914 0 910 922 924
mp 911 912 925
* 117 6
= 927 1
+ 58 6
* 117 5
+ 930 117
= 931 1
+ 60 6
+ 69 5
+ 934 117
= 935 1
+ 60 5
s 937
+ 934 17
s 939
= 940 1
+ 677 1
s 942
+ 679 5
s 944
= 945 1
+ 677 226
+ 679 6
= 948 233
refl 947
law 950
subst 949 677 633 689 951
= 1 948
addS 677 1
law 954
subst 953 947 943 955 951
subst 946 947 905 952 956
= 940 226
+ 934 1
+ 694 5
= 959 960
+ 666 5
+ 962 1
+ 820 5
= 963 964
all 965
spec 29 59 157
spec 966 1 967
spec 961 5 968
refl 938
law 970
subst 958 937 942 969 971
subst 941 943 905 957 972
addS 60 5
law 974
subst 936 938 905 973 975
= 931 238
refl 929
law 978
subst 977 58 60 157 979
subst 932 933 905 976 980
mulS 6 1
law 982
subst 928 929 905 981 983
intro 984
gen 985
mp 908 926 986
gen 987
mp 63 903 988
intro 989
* 51 226
= 991 226
imp 56 992
all 993
* 51 0
= 995 0
ind 56
mul0 51
law 998
mp 996 997 999
* 51 6
= 1001 1
+ 55 51
* 51 5
+ 1004 51
= 1005 1
+ 55 0
s 1007
+ 1004 0
s 1009
= 1010 1
s 55
s 1004
= 1013 226
refl 1012
law 1015
subst 1014 55 1 157 1016
= 1010 226
add0 55
law 1019
refl 1008
law 1021
subst 1018 1007 55 1020 1022
subst 1011 1012 226 1017 1023
addS 55 0
law 1025
subst 1006 1008 226 1024 1026
mulS 51 1
law 1028
subst 1002 1003 226 1027 1029
intro 1030
gen 1031
mp 994 1000 1032
mp 57 990 1033
intro 1034
* 5 51
= 1036 1
+ 639 1
+ 645 5
= 1039 1
= 1039 13
refl 1038
law 1042
subst 1041 639 0 650 1043
subst 1040 2 1 626 1044
mulS 1 0
law 1046
subst 1037 1038 1 1045 1047
gen 1048
mp 54 1035 1049
intro 1050
* 0 226
= 1052 0
imp 49 1053
all 1054
* 0 0
= 1056 0
ind 49
mul0 0
law 1059
mp 1057 1058 1060
* 0 6
= 1062 1
+ 48 0
+ 874 0
= 1065 1
add0 48
law 1067
subst 1066 48 0 157 1068
mulS 0 1
law 1070
subst 1063 1064 0 1069 1071
intro 1072
gen 1073
mp 1055 1061 1074
mp 50 1051 1075
intro 1076
= 103 25
= 102 17
imp 1078 1079
= 484 8
= 192 5
imp 1081 1082
all 1083
spec 40 17 157
spec 1084 5 1085
spec 1080 1 1086
= 367 1
= 380 1
spec 14 5 324
subst 1089 13 8 1090 157
subst 1088 42 8 1091 425
mp 36 1087 1092
intro 1093
gen 1094
gen 1095
gen 1096
mp 47 1077 1097
intro 1098
+ 17 226
= 1100 230
imp 1101 37
imp 38 1102
all 1103
= 231 234
imp 1105 94
ind 38
= 17 1
subst 616 234 1 331 157
subst 1108 231 1 1109 256
intro 1110
mp 1106 1107 1111
= 375 9
inj 25 8
law 1114
+ 102 6
= 1116 1
subst 1117 230 9 855 157
= 1 1116
addS 17 1
law 1120
refl 1100
law 1122
subst 1119 1100 375 1121 1123
subst 378 1100 9 1118 1124
mp 1113 1115 1125
mp 36 157 1126
intro 1127
intro 1128
gen 1129
mp 1104 1112 1130
gen 1131
gen 1132
mp 41 1099 1133
intro 1134
+ 102 18
= 1136 1
+ 725 5
= 1138 1
+ 563 1
+ 17 102
+ 1141 1
+ 17 103
= 1142 1143
spec 549 17 550
spec 1144 1 1145
= 1138 13
spec 393 5 394
refl 19
law 1149
subst 1147 18 563 1148 1150
subst 1139 1140 31 1146 1151
= 1 1138
+ 725 1
+ 102 25
= 1154 1155
= 521 495
all 1157
spec 23 17 157
spec 1158 5 1159
spec 1156 1 1160
subst 1153 19 20 1161 1150
subst 1137 19 31 1152 1162
gen 1163
gen 1164
gen 1165
mp 35 1135 1166
intro 1167
+ 17 13
+ 367 17
= 1 1170
spec 1158 1 1159
spec 548 5 1172
refl 26
law 1174
subst 1171 26 1169 1173 1175
= 1136 103
refl 20
law 1178
subst 1177 8 13 270 1179
subst 1137 1169 26 1176 1180
subst 1139 20 26 1181 1161
gen 1182
gen 1183
gen 1184
mp 30 1168 1185
intro 1186
+ 18 226
+ 17 230
= 1188 1189
imp 21 1190
all 1191
+ 8 0
+ 5 234
= 1193 1194
ind 21
+ 18 0
= 1197 1
= 18 25
= 1 231
refl 234
law 1201
subst 1200 234 1 331 1202
refl 8
law 1204
subst 1199 1 234 1203 1205
add0 8
law 1207
subst 1198 8 1194 1206 1208
mp 1195 1196 1209
+ 725 6
= 1211 1
s 19
s 1138
= 1214 1
s 20
s 1136
= 1217 1
+ 17 9
+ 102 805
= 1220 103
= 1 246
subst 1222 230 9 855 343
refl 1219
law 1224
subst 1221 9 230 1223 1225
= 1 1220
addS 17 8
law 1228
subst 1227 1219 1216 1229 1225
subst 1218 1219 1189 1226 1230
= 1214 226
refl 1213
law 1233
subst 1232 19 20 157 1234
subst 1215 1216 1189 1231 1235
addS 18 1
law 1237
subst 1212 1213 1189 1236 1238
intro 1239
gen 1240
mp 1192 1210 1241
gen 1242
gen 1243
mp 24 1187 1244
intro 1245
+ 226 5
= 230 1247
imp 14 1248
all 1249
= 234 2
ind 14
+ 0 5
= 1 1253
refl 2
law 1255
subst 1254 2 1 626 1256
subst 614 1 2 1257 331
mp 1251 1252 1258
= 805 1
s 13
+ 6 17
= 1 1262
spec 11 1 157
spec 10 5 1264
refl 1247
law 1266
subst 1263 1247 1261 1265 1267
= 805 226
refl 9
law 1270
subst 1269 8 13 157 1271
subst 1260 1261 1247 1268 1272
subst 247 9 1247 1273 855
intro 1274
gen 1275
mp 1250 1259 1276
gen 1277
mp 16 1246 1278
intro 1279
+ 6 226
s 230
= 1281 1282
imp 10 1283
all 1284
+ 226 0
= 1286 328
ind 10
+ 6 0
= 1289 1
= 6 226
refl 226
law 1292
subst 1291 1 234 1203 1293
add0 226
law 1295
subst 1290 226 328 1294 1296
mp 1287 1288 1297
+ 117 6
= 1299 1
s 7
s 248
= 1302 1
s 9
s 805
= 1305 226
refl 1304
law 1307
subst 1306 9 230 1223 1308
= 1302 226
refl 1301
law 1311
subst 1310 7 9 157 1312
subst 1303 1304 1282 1309 1313
addS 6 1
law 1315
subst 1300 1301 1282 1314 1316
intro 1317
gen 1318
mp 1285 1298 1319
gen 1320
mp 12 1280 1321
intro 1322
+ 0 226
= 1324 226
imp 3 1325
all 1326
+ 0 0
= 1328 0
ind 3
add0 0
law 1331
mp 1329 1330 1332
+ 0 6
= 1334 1
s 2
s 1253
= 1337 226
refl 1336
law 1339
subst 1338 2 1 157 1340
addS 0 1
law 1342
subst 1335 1336 226 1341 1343
intro 1344
gen 1345
mp 1327 1333 1346
mp 4 1323 1347"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    ((0 = (Nat.succ 0)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    ((0 = (Nat.succ 0)) → False) :=
  exportedNegative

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
