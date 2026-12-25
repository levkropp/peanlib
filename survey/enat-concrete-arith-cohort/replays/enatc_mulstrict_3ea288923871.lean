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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
* 11 0
s 12
+ 13 2
* 11 4
= 14 15
imp 16 6
all 17
imp 18 6
imp 9 19
all 20
all 21
all 22"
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
s 17
+ 70 1
= 71 5
bot
imp 72 73
all 74
hyp
v n4
s 77
v n3
* 78 79
s 80
+ 81 1
* 78 17
= 82 83
imp 84 73
all 85
imp 86 73
s 79
* 88 17
s 89
* 88 1
+ 79 91
+ 90 92
* 88 5
= 93 94
spec 85 92 76
* 78 5
+ 77 97
+ 81 98
= 99 1
* 88 71
+ 88 5
* 78 102
* 78 1
= 103 104
refl 101
law 106
subst 105 71 5 76 107
* 1 79
* 17 79
+ 110 79
+ 17 111
+ 109 112
+ 1 113
+ 39 114
= 1 103
= 103 1
+ 39 79
+ 1 17
+ 39 119
* 118 120
+ 39 77
+ 5 79
+ 39 123
* 122 124
= 125 1
+ 109 111
+ 120 127
* 5 77
* 79 77
+ 130 77
+ 129 131
+ 124 132
= 133 1
+ 119 127
+ 39 135
+ 123 132
+ 39 137
+ 39 1
= 138 139
= 137 1
+ 17 127
+ 1 142
+ 79 132
+ 5 144
= 145 8
+ 129 1
+ 79 147
+ 79 1
+ 129 149
= 148 150
+ 77 8
+ 77 1
+ 5 153
= 152 154
all 155
spec 34 17 76
spec 156 109 157
spec 151 111 158
refl 143
law 160
subst 146 142 113 159 161
+ 123 1
+ 5 149
= 163 164
spec 23 1 76
spec 22 17 166
spec 165 127 167
subst 141 143 114 162 168
refl 136
law 170
subst 140 135 114 169 171
+ 124 1
+ 39 163
= 173 174
+ 39 5
+ 176 1
+ 39 8
= 177 178
all 179
spec 23 39 76
spec 180 119 181
spec 175 127 182
subst 134 136 115 172 183
* 39 120
* 79 120
+ 185 186
* 39 124
* 77 124
+ 188 189
= 190 1
+ 120 186
+ 124 189
= 193 173
= 189 1
+ 109 110
+ 79 196
+ 129 130
+ 77 198
= 199 1
+ 79 110
+ 109 201
+ 77 130
+ 129 203
= 204 147
+ 1 77
= 153 206
spec 15 79 76
spec 207 110 208
refl 202
law 210
subst 205 201 111 209 211
+ 77 147
+ 129 153
= 213 214
v n5
+ 216 8
+ 216 1
+ 5 218
= 217 219
all 220
spec 34 79 76
spec 221 109 222
spec 215 110 223
subst 200 202 127 212 224
* 79 39
* 79 119
+ 226 227
* 77 39
* 77 123
+ 229 230
= 231 1
+ 79 227
+ 77 230
= 234 153
= 230 1
* 79 1
* 79 17
+ 237 238
* 77 5
* 77 79
+ 240 241
= 242 1
+ 109 238
+ 129 241
= 245 147
* 77 1
* 1 77
= 247 248
spec 54 79 76
spec 249 17 250
refl 244
law 252
subst 246 238 110 251 253
+ 1 241
= 242 255
spec 249 1 250
refl 239
law 258
subst 256 237 109 257 259
subst 243 244 196 254 260
* 77 8
+ 240 247
= 262 263
* 216 8
* 216 5
* 216 1
+ 266 267
= 265 268
all 269
spec 62 79 76
spec 270 1 271
spec 264 17 272
subst 236 239 196 261 273
refl 233
law 275
subst 235 227 196 274 276
+ 1 230
= 231 278
spec 41 79 76
refl 228
law 281
subst 279 226 79 280 282
subst 232 233 197 277 283
* 77 139
+ 229 247
= 285 286
spec 270 39 271
spec 287 119 288
subst 195 228 197 284 289
subst 195 197 127 225 290
refl 192
law 292
subst 194 186 127 291 293
+ 1 189
= 190 295
= 188 1
* 39 39
* 39 119
+ 298 299
* 39 123
+ 298 301
= 302 1
+ 39 299
+ 39 301
= 305 139
= 301 1
* 39 17
+ 43 308
* 39 5
* 39 79
+ 310 311
= 312 1
+ 1 308
+ 5 311
= 315 8
spec 44 17 76
refl 314
law 318
subst 316 308 17 317 319
+ 1 311
= 312 321
spec 44 1 76
refl 309
law 324
subst 322 43 1 323 325
subst 313 314 119 320 326
* 39 8
+ 310 43
= 328 329
all 330
spec 62 39 76
spec 331 1 332
spec 330 17 333
subst 307 309 119 327 334
refl 304
law 336
subst 306 299 119 335 337
+ 1 301
= 302 339
spec 44 39 76
refl 300
law 342
subst 340 298 39 341 343
subst 303 304 120 338 344
* 39 139
+ 298 43
= 346 347
spec 331 39 332
spec 348 119 349
subst 297 300 120 345 350
refl 187
law 352
subst 296 185 120 351 353
subst 191 192 128 294 354
* 122 1
+ 43 247
= 356 357
* 176 1
+ 43 47
= 359 360
all 361
spec 68 39 76
spec 362 79 363
spec 358 120 364
subst 126 187 128 355 365
subst 126 128 115 184 366
* 118 71
* 122 102
= 369 356
= 102 1
+ 39 17
+ 372 1
+ 118 5
= 374 1
+ 39 25
+ 79 5
+ 39 377
= 378 139
+ 1 79
= 149 380
spec 15 17 76
spec 381 1 382
refl 376
law 384
subst 379 25 119 383 385
+ 118 1
+ 39 149
= 387 388
spec 180 17 181
spec 389 1 390
subst 375 376 120 386 391
= 102 13
= 88 1
+ 17 39
spec 381 39 382
+ 79 39
= 1 397
= 397 1
+ 17 0
s 400
+ 79 0
s 402
s 1
= 403 404
add0 17
law 406
refl 401
law 408
subst 405 400 17 407 409
addS 17 0
law 411
subst 399 401 70 410 412
refl 395
law 414
subst 398 395 70 413 415
subst 394 395 372 396 416
refl 71
law 418
subst 393 70 372 417 419
subst 371 373 120 392 420
refl 368
law 422
subst 370 71 120 421 423
* 1 102
= 103 425
= 78 1
spec 207 39 208
+ 77 39
= 1 429
= 429 1
+ 77 0
s 432
= 433 404
add0 79
law 435
refl 403
law 437
subst 434 402 79 436 438
addS 79 0
law 440
subst 431 403 88 439 441
refl 397
law 443
subst 430 397 88 442 444
subst 427 397 118 428 445
subst 426 88 118 446 107
subst 117 368 121 424 447
subst 117 121 115 367 448
subst 116 101 115 449 107
+ 17 110
+ 39 451
+ 109 79
+ 1 453
+ 452 454
+ 79 130
+ 39 456
+ 129 77
+ 5 458
+ 457 459
= 460 1
+ 451 454
+ 39 462
+ 456 459
+ 39 464
= 465 139
= 464 1
+ 1 127
+ 17 468
+ 5 132
+ 79 470
= 471 1
+ 79 8
= 473 164
spec 156 1 157
spec 474 127 475
subst 472 143 114 162 476
+ 110 454
+ 17 478
+ 130 459
+ 79 480
= 481 149
= 480 1
+ 110 453
+ 1 484
+ 130 458
+ 5 486
= 487 8
+ 130 147
+ 130 1
+ 129 490
= 489 491
* 77 216
+ 493 8
+ 493 1
+ 5 495
= 494 496
all 497
spec 34 110 76
spec 498 109 499
spec 492 79 500
refl 485
law 502
subst 488 484 127 501 503
+ 130 8
+ 5 490
= 505 506
spec 498 1 499
spec 507 453 508
subst 483 485 468 504 509
refl 479
law 511
subst 482 478 468 510 512
+ 456 1
+ 79 490
= 514 515
+ 77 5
+ 517 1
= 518 152
all 519
spec 23 17 76
spec 520 110 521
spec 516 454 522
subst 467 479 469 513 523
subst 467 469 114 477 524
refl 463
law 526
subst 466 462 114 525 527
+ 457 1
+ 39 514
= 529 530
spec 180 451 181
spec 531 454 532
subst 461 463 115 528 533
+ 452 92
+ 457 98
= 536 529
= 98 1
+ 1 109
+ 79 539
+ 5 129
+ 77 541
= 542 1
+ 79 109
+ 1 544
+ 77 129
+ 5 546
= 547 8
spec 207 109 208
refl 545
law 550
subst 548 544 453 549 551
spec 221 1 222
spec 155 109 553
subst 543 545 454 552 554
= 98 153
= 97 1
* 118 1
* 122 5
= 559 1
+ 43 237
+ 310 240
= 562 1
+ 1 237
+ 5 240
= 565 8
refl 564
law 567
subst 566 237 109 257 568
+ 1 240
= 562 570
refl 561
law 572
subst 571 43 1 323 573
subst 563 564 539 569 574
spec 358 1 364
subst 560 561 539 575 576
= 97 52
refl 91
law 579
subst 578 88 118 446 580
subst 557 558 539 577 581
refl 92
law 583
subst 556 91 539 582 584
subst 538 540 454 555 585
refl 535
law 587
subst 537 92 454 586 588
+ 1 98
= 99 590
= 81 1
+ 451 39
+ 456 39
= 594 1
+ 39 110
+ 17 596
+ 79 139
= 598 388
spec 156 39 157
spec 599 110 600
+ 110 39
+ 17 602
+ 130 39
+ 79 604
= 605 149
+ 1 130
= 490 607
spec 15 110 76
spec 608 39 609
refl 603
law 611
subst 606 602 596 610 612
spec 516 39 522
subst 595 603 597 613 614
subst 595 597 452 601 615
s 451
= 1 594
+ 451 0
s 619
+ 456 0
s 621
= 622 404
add0 451
law 624
refl 620
law 626
subst 623 619 451 625 627
addS 451 0
law 629
subst 595 620 617 628 630
refl 593
law 632
subst 618 593 617 631 633
= 81 404
= 80 1
* 118 17
* 122 79
= 638 1
+ 308 238
+ 311 241
= 641 1
+ 17 238
+ 79 241
= 644 149
refl 643
law 646
subst 645 238 110 251 647
= 641 255
refl 640
law 650
subst 649 308 17 317 651
subst 642 643 451 648 652
spec 358 17 364
subst 639 640 451 653 654
= 80 109
refl 89
law 657
subst 656 88 118 446 658
subst 636 637 451 655 659
refl 90
law 661
subst 635 89 451 660 662
subst 592 617 593 634 663
subst 592 593 452 616 664
refl 93
law 666
subst 591 90 452 665 667
subst 100 535 455 589 668
subst 100 455 115 534 669
subst 100 115 101 450 670
subst 100 101 94 108 671
mp 95 96 672
intro 673
mp 87 76 674
intro 675
gen 676
mp 75 76 677
intro 678
dne 679
intro 680
gen 681
gen 682
gen 683
intro 684
+ 79 17
* 686 5
= 687 1
* 1 18
* 5 686
= 690 1
* 1 17
+ 692 52
* 5 79
* 5 17
+ 694 695
= 696 1
+ 58 52
* 79 5
+ 699 695
+ 699 1
= 700 701
spec 54 1 76
spec 53 5 703
refl 698
law 705
subst 702 52 47 704 706
+ 1 695
= 696 708
spec 53 17 703
refl 693
law 711
subst 709 692 58 710 712
subst 697 698 65 707 713
* 5 149
+ 694 47
= 715 716
spec 62 1 76
spec 61 17 718
spec 717 5 719
subst 691 693 65 714 720
* 686 1
* 1 686
= 722 723
spec 54 18 76
spec 724 1 725
subst 688 689 65 721 726
gen 727
gen 728
gen 729
mp 69 685 730
intro 731
+ 5 404
* 17 733
* 17 404
+ 57 735
= 734 736
imp 60 737
all 738
+ 1 0
* 5 740
* 5 0
+ 47 742
= 741 743
ind 60
+ 5 0
* 17 746
= 747 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 751 752
* 17 0
= 1 754
mul0 5
law 756
refl 742
law 758
subst 755 742 0 757 759
refl 750
law 761
subst 753 0 742 760 762
= 1 751
add0 47
law 765
subst 764 750 47 766 762
subst 749 750 743 763 767
= 747 58
add0 1
law 770
refl 741
law 772
subst 769 740 1 771 773
subst 748 47 743 768 774
mp 744 745 775
+ 17 6
* 79 777
= 778 1
* 17 9
s 18
* 79 781
= 782 1
+ 56 17
* 79 18
+ 785 79
= 786 1
+ 59 17
+ 238 699
+ 789 79
= 790 1
+ 58 17
+ 57 792
+ 699 79
+ 238 794
+ 238 1
= 795 796
* 79 6
= 1 798
mulS 17 1
law 800
refl 735
law 802
subst 799 735 792 801 803
refl 793
law 805
subst 797 792 735 804 806
+ 789 1
+ 238 701
= 808 809
+ 241 5
+ 811 1
+ 241 8
= 812 813
all 814
spec 23 57 76
spec 815 58 816
spec 810 17 817
subst 791 793 736 807 818
= 786 380
refl 784
law 821
subst 820 56 59 76 822
subst 787 788 736 819 823
mulS 17 8
law 825
subst 783 784 736 824 826
= 778 237
addS 5 1
law 829
refl 734
law 831
subst 828 733 9 830 832
subst 779 780 736 827 833
intro 834
gen 835
mp 739 776 836
gen 837
gen 838
mp 63 732 839
intro 840
* 5 404
* 404 5
= 842 843
imp 53 844
all 845
* 1 0
= 847 36
ind 53
= 742 1
* 0 5
= 1 851
spec 37 1 76
refl 36
law 854
subst 852 36 0 853 855
mul0 1
law 857
subst 850 0 36 856 858
mp 848 849 859
* 17 6
= 861 1
+ 47 5
+ 57 17
= 864 1
+ 52 5
* 6 17
= 1 867
spec 50 1 76
spec 49 5 869
refl 843
law 871
subst 868 843 866 870 872
= 864 119
refl 863
law 875
subst 874 47 52 76 876
subst 865 866 843 873 877
mulS 5 1
law 879
subst 862 863 843 878 880
intro 881
gen 882
mp 846 860 883
gen 884
mp 55 841 885
intro 886
* 6 404
+ 842 404
= 888 889
imp 49 890
all 891
* 404 0
+ 847 0
= 893 894
ind 49
* 6 0
= 897 1
= 0 1
+ 742 0
= 1 900
add0 847
law 902
refl 894
law 904
subst 901 894 847 903 905
= 1 742
refl 847
law 908
subst 907 847 0 858 909
subst 899 847 894 906 910
mul0 404
law 912
subst 898 0 894 911 913
mp 895 896 914
* 70 6
= 916 1
+ 46 6
* 70 5
+ 919 70
= 920 1
+ 48 6
+ 57 5
+ 923 70
= 924 1
+ 48 5
s 926
+ 923 17
s 928
= 929 1
+ 863 1
s 931
+ 864 5
s 933
= 934 1
+ 863 404
+ 864 6
+ 1 6
= 937 938
= 1 861
refl 842
law 941
subst 940 842 863 880 942
refl 936
law 944
subst 939 863 842 943 945
= 1 937
addS 863 1
law 948
subst 947 936 932 949 945
subst 935 936 889 946 950
= 929 404
+ 923 1
+ 752 5
= 953 954
+ 238 5
+ 956 1
+ 796 5
= 957 958
all 959
spec 29 47 76
spec 960 1 961
spec 955 5 962
refl 927
law 964
subst 952 926 931 963 965
subst 930 932 889 951 966
addS 48 5
law 968
subst 925 927 889 967 969
+ 1 70
= 920 971
refl 918
law 973
subst 972 46 48 76 974
subst 921 922 889 970 975
mulS 6 1
law 977
subst 917 918 889 976 978
intro 979
gen 980
mp 892 915 981
gen 982
mp 51 887 983
intro 984
* 39 404
= 986 404
imp 44 987
all 988
* 39 0
= 990 0
ind 44
mul0 39
law 993
mp 991 992 994
* 39 6
= 996 1
+ 43 39
+ 310 39
= 999 1
+ 43 0
s 1001
+ 310 0
s 1003
= 1004 1
s 43
s 310
= 1007 404
refl 1006
law 1009
subst 1008 43 1 76 1010
= 1004 404
add0 43
law 1013
refl 1002
law 1015
subst 1012 1001 43 1014 1016
subst 1005 1006 404 1011 1017
addS 43 0
law 1019
subst 1000 1002 404 1018 1020
mulS 39 1
law 1022
subst 997 998 404 1021 1023
intro 1024
gen 1025
mp 989 995 1026
mp 45 985 1027
intro 1028
* 5 39
= 1030 1
+ 847 1
+ 742 5
= 1033 1
spec 3 1 76
= 1033 13
refl 1032
law 1037
subst 1036 847 0 858 1038
subst 1034 2 1 1035 1039
mulS 1 0
law 1041
subst 1031 1032 1 1040 1042
gen 1043
mp 42 1029 1044
intro 1045
* 0 404
= 1047 0
imp 37 1048
all 1049
* 0 0
= 1051 0
ind 37
mul0 0
law 1054
mp 1052 1053 1055
* 0 6
= 1057 1
+ 36 0
+ 851 0
= 1060 1
add0 36
law 1062
subst 1061 36 0 76 1063
mulS 0 1
law 1065
subst 1058 1059 0 1064 1066
intro 1067
gen 1068
mp 1050 1056 1069
mp 38 1046 1070
intro 1071
+ 79 18
= 1073 1
+ 686 5
= 1075 1
+ 5 17
+ 1077 1
+ 17 79
+ 1079 1
+ 17 149
= 1080 1081
+ 377 1
= 1083 473
all 1084
spec 23 5 76
spec 1085 17 1086
spec 1082 1 1087
= 1075 13
spec 381 5 382
refl 19
law 1091
subst 1089 18 1077 1090 1092
subst 1076 1078 31 1088 1093
= 1 1075
+ 686 1
+ 79 25
= 1096 1097
spec 520 5 521
spec 1098 1 1099
subst 1095 19 20 1100 1092
subst 1074 19 31 1094 1101
gen 1102
gen 1103
gen 1104
mp 35 1072 1105
intro 1106
+ 17 13
+ 377 17
= 1 1109
spec 520 1 521
spec 1084 5 1111
refl 26
law 1113
subst 1110 26 1108 1112 1114
= 1073 149
= 25 119
spec 15 5 76
spec 1117 1 1118
refl 20
law 1120
subst 1116 8 13 1119 1121
subst 1074 1108 26 1115 1122
subst 1076 20 26 1123 1100
gen 1124
gen 1125
gen 1126
mp 30 1107 1127
intro 1128
+ 18 404
+ 17 733
= 1130 1131
imp 21 1132
all 1133
+ 8 0
+ 5 740
= 1135 1136
ind 21
+ 18 0
= 1139 1
= 18 25
= 1 746
refl 740
law 1143
subst 1142 740 1 771 1144
refl 8
law 1146
subst 1141 1 740 1145 1147
add0 8
law 1149
subst 1140 8 1136 1148 1150
mp 1137 1138 1151
+ 686 6
= 1153 1
s 19
s 1075
= 1156 1
s 20
s 1073
= 1159 1
+ 17 9
+ 79 781
= 1162 149
= 1 777
refl 733
law 1165
subst 1164 733 9 830 1166
refl 1161
law 1168
subst 1163 9 733 1167 1169
= 1 1162
addS 17 8
law 1172
subst 1171 1161 1158 1173 1169
subst 1160 1161 1131 1170 1174
= 1156 404
refl 1155
law 1177
subst 1176 19 20 76 1178
subst 1157 1158 1131 1175 1179
addS 18 1
law 1181
subst 1154 1155 1131 1180 1182
intro 1183
gen 1184
mp 1134 1152 1185
gen 1186
gen 1187
mp 24 1129 1188
intro 1189
+ 404 5
= 733 1191
imp 14 1192
all 1193
= 740 2
ind 14
= 746 1
+ 0 5
= 1 1198
refl 2
law 1200
subst 1199 2 1 1035 1201
subst 1197 1 2 1202 771
mp 1195 1196 1203
= 777 1
= 781 1
s 13
+ 6 17
= 1 1208
spec 11 1 76
spec 10 5 1210
refl 1191
law 1212
subst 1209 1191 1207 1211 1213
= 781 404
refl 9
law 1216
subst 1215 8 13 76 1217
subst 1206 1207 1191 1214 1218
subst 1205 9 1191 1219 830
intro 1220
gen 1221
mp 1194 1204 1222
gen 1223
mp 16 1190 1224
intro 1225
+ 6 404
s 733
= 1227 1228
imp 10 1229
all 1230
+ 404 0
s 740
= 1232 1233
ind 10
+ 6 0
= 1236 1
= 6 404
refl 404
law 1239
subst 1238 1 740 1145 1240
add0 404
law 1242
subst 1237 404 1233 1241 1243
mp 1234 1235 1244
+ 70 6
= 1246 1
s 7
+ 70 5
s 1249
= 1250 1
s 9
s 781
= 1253 404
refl 1252
law 1255
subst 1254 9 733 1167 1256
= 1250 404
refl 1248
law 1259
subst 1258 7 9 76 1260
subst 1251 1252 1228 1257 1261
addS 6 1
law 1263
subst 1247 1248 1228 1262 1264
intro 1265
gen 1266
mp 1231 1245 1267
gen 1268
mp 12 1226 1269
intro 1270
+ 0 404
= 1272 404
imp 3 1273
all 1274
+ 0 0
= 1276 0
ind 3
add0 0
law 1279
mp 1277 1278 1280
+ 0 6
= 1282 1
s 2
s 1198
= 1285 404
refl 1284
law 1287
subst 1286 2 1 76 1288
addS 0 1
law 1290
subst 1283 1284 404 1289 1291
intro 1292
gen 1293
mp 1275 1281 1294
mp 4 1271 1295"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((Nat.succ n0) * n1)) + n3) = ((Nat.succ n0) * n2)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ ((Nat.succ n0) * n1)) + n3) = ((Nat.succ n0) * n2))))))) :=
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
