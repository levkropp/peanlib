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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
= 3 1
imp 13 7
imp 14 7
imp 12 15
imp 16 7
imp 10 17
all 18"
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
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
= 1 51
imp 119 89
= 1 0
imp 121 89
hyp
s 51
+ 124 1
= 125 51
imp 126 89
all 127
imp 128 89
spec 117 51 123
= 2 51
imp 131 89
all 132
imp 133 89
= 125 0
imp 135 89
all 136
imp 137 89
= 125 5
imp 139 89
all 140
imp 141 89
imp 92 142
imp 138 143
= 125 17
imp 145 89
all 146
imp 147 89
imp 103 142
imp 148 149
all 150
spec 111 124 123
spec 151 0 152
spec 144 51 153
subst 142 1 0 123 123
mp 138 154 155
spec 92 51 123
mp 134 156 157
mp 129 130 158
intro 159
mp 122 123 160
subst 142 1 51 123 123
mp 129 130 162
intro 163
mp 120 161 164
intro 165
intro 166
gen 167
intro 168
s 1
= 170 0
nz 1
law 172
+ 5 170
+ 5 0
= 174 175
+ 1 6
+ 1 0
= 177 178
= 6 0
imp 179 180
s 17
+ 1 182
= 183 13
= 182 5
imp 184 185
all 186
spec 46 170 123
spec 187 0 188
spec 181 5 189
+ 17 6
= 191 1
+ 182 5
= 193 1
+ 17 0
= 1 195
add0 5
law 197
refl 175
law 199
subst 196 175 5 198 200
subst 194 5 175 201 123
+ 51 13
= 1 193
+ 51 5
+ 205 1
+ 51 17
+ 207 5
= 208 1
+ 51 8
+ 51 18
+ 51 1
= 211 212
= 25 42
spec 15 5 123
spec 214 1 215
refl 210
law 217
subst 213 8 13 216 218
+ 207 1
+ 51 25
= 220 221
= 206 210
all 223
spec 23 51 123
spec 224 5 225
spec 222 1 226
subst 209 210 203 219 227
= 193 13
= 182 1
+ 5 51
spec 214 51 215
+ 17 51
= 1 233
= 233 1
s 175
s 195
= 237 170
refl 236
law 239
subst 238 175 5 198 240
addS 5 0
law 242
subst 235 236 6 241 243
refl 231
law 245
subst 234 231 6 244 246
subst 230 231 205 232 247
refl 7
law 249
subst 229 6 205 248 250
subst 194 206 203 228 251
subst 204 7 203 252 250
+ 5 212
+ 17 205
= 255 1
+ 17 212
= 257 221
+ 94 8
+ 5 95
= 259 260
all 261
spec 34 5 123
spec 262 51 263
spec 258 1 264
subst 256 210 203 219 265
= 191 25
= 6 1
+ 1 51
spec 15 1 123
spec 14 51 270
= 1 231
= 231 1
s 178
= 236 170
add0 1
law 276
refl 274
law 278
subst 275 178 1 277 279
addS 1 0
law 281
subst 273 274 170 280 282
refl 269
law 284
subst 272 269 170 283 285
subst 268 269 212 271 286
refl 174
law 288
subst 267 170 212 287 289
subst 192 254 203 266 290
subst 192 203 7 253 291
subst 192 7 175 202 292
mp 176 190 293
mp 171 173 294
mp 89 123 295
intro 296
gen 297
mp 115 123 298
intro 299
dne 300
intro 301
gen 302
mp 118 169 303
intro 304
v n4
+ 306 1
= 307 17
imp 308 89
all 309
imp 310 89
v n5
+ 312 1
= 313 94
imp 314 89
all 315
imp 316 89
+ 306 8
= 318 17
spec 315 8 123
+ 312 18
= 321 1
= 1 94
+ 306 5
= 1 324
refl 95
law 326
subst 325 95 17 123 327
refl 17
law 329
subst 323 17 95 328 330
= 321 13
= 1 306
+ 312 17
= 1 334
refl 324
law 336
subst 335 324 94 123 337
refl 94
law 339
subst 333 94 324 338 340
+ 5 306
+ 1 342
+ 324 1
+ 334 5
= 1 345
= 345 1
+ 342 1
+ 17 312
+ 349 5
= 350 1
+ 1 306
+ 5 352
spec 262 1 263
spec 32 306 354
+ 5 307
+ 312 5
+ 17 357
= 358 25
+ 1 312
= 313 360
spec 15 306 123
spec 361 1 362
refl 356
law 364
subst 359 307 352 363 365
+ 349 1
+ 17 313
= 367 368
+ 94 5
+ 370 1
= 371 259
all 372
spec 23 5 123
spec 373 306 374
spec 369 1 375
subst 351 356 353 366 376
subst 351 353 343 355 377
= 345 13
spec 361 5 362
refl 344
law 381
subst 379 324 342 380 382
subst 347 348 343 378 383
subst 346 344 343 384 382
+ 306 13
+ 5 17
+ 312 387
= 388 1
+ 1 324
+ 5 334
= 391 8
refl 390
law 393
subst 392 324 342 380 394
+ 312 8
+ 5 313
= 396 397
v n6
+ 399 8
+ 399 1
+ 5 401
= 400 402
all 403
spec 34 306 123
spec 404 1 405
spec 398 5 406
subst 389 390 343 395 407
= 321 313
refl 318
law 410
subst 409 8 13 216 411
subst 322 386 343 408 412
subst 322 343 344 385 413
subst 332 324 94 341 414
subst 322 95 17 331 415
mp 319 320 416
intro 417
mp 317 123 418
intro 419
gen 420
mp 98 123 421
intro 422
dne 423
mp 311 123 424
intro 425
gen 426
mp 98 123 427
intro 428
dne 429
intro 430
intro 431
gen 432
gen 433
gen 434
mp 112 305 435
intro 436
spec 90 1 123
spec 3 1 123
mp 3 438 439
intro 440
gen 441
mp 93 437 442
intro 443
* 69 170
* 5 170
* 17 446
= 445 447
imp 84 448
all 449
* 59 0
* 1 0
* 5 452
= 451 453
ind 84
* 69 0
= 456 1
= 0 1
* 5 0
* 17 0
= 460 70
= 1 459
mul0 1
law 463
refl 452
law 465
subst 462 452 0 464 466
refl 459
law 468
subst 461 0 452 467 469
= 1 460
mul0 5
law 472
subst 471 459 0 473 469
subst 458 459 453 470 474
mul0 59
law 476
subst 457 0 453 475 477
mp 454 455 478
* 94 17
* 480 6
= 481 1
+ 82 69
* 480 5
+ 484 480
= 485 1
+ 83 69
* 94 69
+ 488 480
= 489 1
+ 59 5
* 17 491
+ 69 17
* 94 493
* 94 1
= 494 495
* 17 6
= 1 497
mulS 5 1
law 499
refl 446
law 501
subst 498 446 491 500 502
refl 492
law 504
subst 496 491 446 503 505
= 1 494
+ 69 1
* 94 508
+ 488 495
= 509 510
* 306 8
* 306 5
* 306 1
+ 513 514
= 512 515
all 516
spec 74 17 123
spec 517 59 518
spec 511 5 519
subst 507 492 487 520 505
subst 490 492 447 506 521
+ 1 480
= 485 523
refl 483
law 525
subst 524 82 83 123 526
subst 486 487 447 522 527
mulS 69 1
law 529
subst 482 483 447 528 530
intro 531
gen 532
mp 450 479 533
gen 534
gen 535
mp 87 444 536
intro 537
+ 94 17
* 539 5
= 540 1
* 1 18
* 5 539
= 543 1
* 1 17
+ 545 64
* 5 94
* 5 17
+ 547 548
= 549 1
+ 70 64
* 94 5
+ 552 548
+ 552 1
= 553 554
spec 66 1 123
spec 65 5 556
refl 551
law 558
subst 555 64 59 557 559
+ 1 548
= 549 561
spec 65 17 556
refl 546
law 564
subst 562 545 70 563 565
subst 550 551 77 560 566
* 5 95
+ 547 59
= 568 569
spec 74 1 123
spec 73 17 571
spec 570 5 572
subst 544 546 77 567 573
* 539 1
* 1 539
= 575 576
spec 66 18 123
spec 577 1 578
subst 541 542 77 574 579
gen 580
gen 581
gen 582
mp 81 538 583
intro 584
* 17 174
* 17 170
+ 69 587
= 586 588
imp 72 589
all 590
* 5 178
+ 59 459
= 592 593
ind 72
* 17 175
= 596 1
= 69 1
+ 59 0
+ 69 0
= 600 508
refl 599
law 602
subst 601 0 459 474 603
= 1 600
add0 59
law 606
subst 605 599 59 607 603
subst 598 599 593 604 608
= 596 70
refl 592
law 611
subst 610 178 1 277 612
subst 597 59 593 609 613
mp 594 595 614
* 94 191
= 616 1
* 17 9
s 18
* 94 619
= 620 1
+ 68 17
* 94 18
+ 623 94
= 624 1
+ 71 17
+ 480 552
+ 627 94
= 628 1
+ 70 17
+ 69 630
+ 552 94
+ 480 632
+ 480 1
= 633 634
* 94 6
= 1 636
mulS 17 1
law 638
refl 587
law 640
subst 637 587 630 639 641
refl 631
law 643
subst 635 630 587 642 644
+ 627 1
+ 480 554
= 646 647
* 306 94
+ 649 5
+ 650 1
+ 649 8
= 651 652
all 653
spec 23 69 123
spec 654 70 655
spec 648 17 656
subst 629 631 588 645 657
+ 1 94
= 624 659
refl 622
law 661
subst 660 68 71 123 662
subst 625 626 588 658 663
mulS 17 8
law 665
subst 621 622 588 664 666
= 616 495
addS 5 1
law 669
refl 586
law 671
subst 668 174 9 670 672
subst 617 618 588 667 673
intro 674
gen 675
mp 591 615 676
gen 677
gen 678
mp 75 585 679
intro 680
* 170 5
= 446 682
imp 65 683
all 684
= 452 48
ind 65
= 459 1
* 0 5
= 1 689
spec 49 1 123
refl 48
law 692
subst 690 48 0 691 693
subst 688 0 48 694 464
mp 686 687 695
= 497 1
= 493 1
+ 64 5
* 6 17
= 1 700
spec 62 1 123
spec 61 5 702
refl 682
law 704
subst 701 682 699 703 705
= 493 42
refl 491
law 708
subst 707 59 64 123 709
subst 698 699 682 706 710
subst 697 491 682 711 500
intro 712
gen 713
mp 685 696 714
gen 715
mp 67 681 716
intro 717
* 6 170
+ 446 170
= 719 720
imp 61 721
all 722
* 170 0
+ 452 0
= 724 725
ind 61
* 6 0
= 728 1
+ 459 0
= 1 730
add0 452
law 732
refl 725
law 734
subst 731 725 452 733 735
subst 458 452 725 736 467
mul0 170
law 738
subst 729 0 725 737 739
mp 726 727 740
* 182 6
= 742 1
+ 58 6
* 182 5
+ 745 182
= 746 1
+ 60 6
+ 69 5
+ 749 182
= 750 1
+ 60 5
s 752
+ 749 17
s 754
= 755 1
+ 491 1
s 757
+ 493 5
s 759
= 760 1
+ 491 170
+ 493 6
= 763 177
refl 762
law 765
subst 764 491 446 503 766
= 1 763
addS 491 1
law 769
subst 768 762 758 770 766
subst 761 762 720 767 771
= 755 170
+ 749 1
+ 508 5
= 774 775
+ 480 5
+ 777 1
+ 634 5
= 778 779
all 780
spec 29 59 123
spec 781 1 782
spec 776 5 783
refl 753
law 785
subst 773 752 757 784 786
subst 756 758 720 772 787
addS 60 5
law 789
subst 751 753 720 788 790
= 746 183
refl 744
law 793
subst 792 58 60 123 794
subst 747 748 720 791 795
mulS 6 1
law 797
subst 743 744 720 796 798
intro 799
gen 800
mp 723 741 801
gen 802
mp 63 718 803
intro 804
* 51 170
= 806 170
imp 56 807
all 808
* 51 0
= 810 0
ind 56
mul0 51
law 813
mp 811 812 814
* 51 6
= 816 1
+ 55 51
* 51 5
+ 819 51
= 820 1
+ 55 0
s 822
+ 819 0
s 824
= 825 1
s 55
s 819
= 828 170
refl 827
law 830
subst 829 55 1 123 831
= 825 170
add0 55
law 834
refl 823
law 836
subst 833 822 55 835 837
subst 826 827 170 832 838
addS 55 0
law 840
subst 821 823 170 839 841
mulS 51 1
law 843
subst 817 818 170 842 844
intro 845
gen 846
mp 809 815 847
mp 57 805 848
intro 849
* 5 51
= 851 1
+ 452 1
+ 459 5
= 854 1
= 854 13
refl 853
law 857
subst 856 452 0 464 858
subst 855 2 1 439 859
mulS 1 0
law 861
subst 852 853 1 860 862
gen 863
mp 54 850 864
intro 865
* 0 170
= 867 0
imp 49 868
all 869
* 0 0
= 871 0
ind 49
mul0 0
law 874
mp 872 873 875
* 0 6
= 877 1
+ 48 0
+ 689 0
= 880 1
add0 48
law 882
subst 881 48 0 123 883
mulS 0 1
law 885
subst 878 879 0 884 886
intro 887
gen 888
mp 870 876 889
mp 50 866 890
intro 891
= 95 25
= 94 17
imp 893 894
= 307 8
= 306 5
imp 896 897
all 898
spec 40 17 123
spec 899 5 900
spec 895 1 901
= 370 1
+ 5 94
= 904 1
spec 14 5 270
subst 905 13 8 906 123
= 95 659
spec 15 17 123
spec 908 1 909
subst 903 42 8 907 910
mp 36 902 911
intro 912
gen 913
gen 914
gen 915
mp 47 892 916
intro 917
+ 17 170
= 919 174
imp 920 37
imp 38 921
all 922
= 175 178
= 5 1
imp 924 925
ind 38
= 17 1
= 195 1
subst 929 178 1 277 123
subst 928 175 1 930 201
intro 931
mp 926 927 932
s 25
= 934 9
inj 25 8
law 936
s 370
= 938 1
+ 94 6
= 940 1
subst 941 174 9 670 123
= 1 940
addS 17 1
law 944
refl 919
law 946
subst 943 919 934 945 947
subst 939 919 9 942 948
mp 935 937 949
mp 36 123 950
intro 951
intro 952
gen 953
mp 923 933 954
gen 955
gen 956
mp 41 918 957
intro 958
+ 94 18
= 960 1
+ 539 5
= 962 1
+ 387 1
+ 17 94
+ 965 1
+ 17 95
= 966 967
spec 373 17 374
spec 968 1 969
= 962 13
spec 908 5 909
refl 19
law 973
subst 971 18 387 972 974
subst 963 964 31 970 975
= 1 962
+ 539 1
+ 94 25
= 978 979
= 344 318
all 981
spec 23 17 123
spec 982 5 983
spec 980 1 984
subst 977 19 20 985 974
subst 961 19 31 976 986
gen 987
gen 988
gen 989
mp 35 959 990
intro 991
+ 17 13
+ 370 17
= 1 994
spec 982 1 983
spec 372 5 996
refl 26
law 998
subst 995 26 993 997 999
= 960 95
refl 20
law 1002
subst 1001 8 13 216 1003
subst 961 993 26 1000 1004
subst 963 20 26 1005 985
gen 1006
gen 1007
gen 1008
mp 30 992 1009
intro 1010
+ 18 170
+ 17 174
= 1012 1013
imp 21 1014
all 1015
+ 8 0
+ 5 178
= 1017 1018
ind 21
+ 18 0
= 1021 1
= 18 25
= 1 175
refl 178
law 1025
subst 1024 178 1 277 1026
refl 8
law 1028
subst 1023 1 178 1027 1029
add0 8
law 1031
subst 1022 8 1018 1030 1032
mp 1019 1020 1033
+ 539 6
= 1035 1
s 19
s 962
= 1038 1
s 20
s 960
= 1041 1
+ 17 9
+ 94 619
= 1044 95
= 1 191
subst 1046 174 9 670 289
refl 1043
law 1048
subst 1045 9 174 1047 1049
= 1 1044
addS 17 8
law 1052
subst 1051 1043 1040 1053 1049
subst 1042 1043 1013 1050 1054
= 1038 170
refl 1037
law 1057
subst 1056 19 20 123 1058
subst 1039 1040 1013 1055 1059
addS 18 1
law 1061
subst 1036 1037 1013 1060 1062
intro 1063
gen 1064
mp 1016 1034 1065
gen 1066
gen 1067
mp 24 1011 1068
intro 1069
+ 170 5
= 174 1071
imp 14 1072
all 1073
= 178 2
ind 14
= 175 1
+ 0 5
= 1 1078
refl 2
law 1080
subst 1079 2 1 439 1081
subst 1077 1 2 1082 277
mp 1075 1076 1083
= 619 1
s 13
+ 6 17
= 1 1087
spec 11 1 123
spec 10 5 1089
refl 1071
law 1091
subst 1088 1071 1086 1090 1092
= 619 170
refl 9
law 1095
subst 1094 8 13 123 1096
subst 1085 1086 1071 1093 1097
subst 192 9 1071 1098 670
intro 1099
gen 1100
mp 1074 1084 1101
gen 1102
mp 16 1070 1103
intro 1104
+ 6 170
s 174
= 1106 1107
imp 10 1108
all 1109
+ 170 0
= 1111 274
ind 10
+ 6 0
= 1114 1
= 6 170
refl 170
law 1117
subst 1116 1 178 1027 1118
add0 170
law 1120
subst 1115 170 274 1119 1121
mp 1112 1113 1122
+ 182 6
= 1124 1
s 7
s 193
= 1127 1
s 9
s 619
= 1130 170
refl 1129
law 1132
subst 1131 9 174 1047 1133
= 1127 170
refl 1126
law 1136
subst 1135 7 9 123 1137
subst 1128 1129 1107 1134 1138
addS 6 1
law 1140
subst 1125 1126 1107 1139 1141
intro 1142
gen 1143
mp 1110 1123 1144
gen 1145
mp 12 1105 1146
intro 1147
+ 0 170
= 1149 170
imp 3 1150
all 1151
+ 0 0
= 1153 0
ind 3
add0 0
law 1156
mp 1154 1155 1157
+ 0 6
= 1159 1
s 2
s 1078
= 1162 170
refl 1161
law 1164
subst 1163 2 1 123 1165
addS 0 1
law 1167
subst 1160 1161 170 1166 1168
intro 1169
gen 1170
mp 1152 1158 1171
mp 4 1148 1172"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False)))) :=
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
