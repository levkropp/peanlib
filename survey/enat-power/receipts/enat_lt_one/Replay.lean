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
s 0
v n0
+ 1 2
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 2 4
imp 10 11
imp 11 10
imp 13 7
imp 12 14
imp 15 7
all 16"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
= 7 5
imp 82 44
all 83
imp 84 44
imp 85 44
all 86
= 1 0
imp 88 44
s 1
= 5 90
imp 91 44
all 92
imp 93 44
imp 89 94
all 95
imp 49 44
s 17
+ 98 1
= 99 5
imp 100 44
all 101
imp 102 44
imp 97 103
imp 53 104
all 105
all 106
= 8 17
imp 108 44
all 109
imp 110 44
imp 111 49
imp 53 112
all 113
all 114
= 99 6
imp 116 44
all 117
imp 118 44
imp 119 53
all 120
all 121
s 0
= 7 123
imp 124 44
all 125
imp 126 44
imp 88 127
imp 127 88
hyp
= 8 0
imp 131 44
all 132
imp 133 44
spec 114 1 130
spec 113 0 135
spec 121 1 130
spec 120 0 137
mp 127 138 130
mp 134 136 139
spec 47 1 130
mp 47 140 141
intro 142
mp 129 130 143
= 90 123
= 6 1
imp 146 103
spec 55 90 130
spec 147 123 148
= 6 90
refl 90
law 151
subst 150 1 0 130 152
mp 145 149 153
intro 154
mp 128 144 155
intro 156
gen 157
intro 158
+ 17 123
+ 160 1
+ 5 123
= 161 162
imp 163 44
all 164
imp 165 44
v n4
+ 167 5
+ 168 1
= 169 18
imp 170 44
all 171
imp 172 44
+ 167 1
= 174 17
imp 175 44
all 176
imp 177 44
imp 173 178
all 179
spec 80 5 130
spec 180 1 181
spec 78 123 182
= 99 162
imp 184 44
all 185
imp 186 44
= 161 98
imp 188 44
all 189
imp 190 44
+ 57 123
+ 192 1
s 57
= 193 194
imp 195 44
all 196
imp 197 44
+ 194 1
= 199 5
imp 200 44
all 201
imp 202 44
= 193 5
imp 204 44
all 205
imp 206 44
imp 203 207
imp 198 208
+ 1 123
+ 167 123
+ 211 1
= 212 17
imp 213 44
all 214
imp 215 44
= 212 5
imp 217 44
all 218
imp 219 44
imp 53 220
imp 216 221
all 222
spec 70 162 130
spec 223 6 224
spec 209 210 225
= 162 6
= 160 1
imp 228 207
spec 55 162 130
spec 229 6 230
+ 123 5
= 1 98
= 98 1
= 25 37
spec 15 5 130
spec 235 123 236
= 1 160
+ 5 0
s 239
+ 17 0
s 241
= 242 90
add0 5
law 244
refl 240
law 246
subst 243 239 5 245 247
addS 5 0
law 249
subst 228 240 6 248 250
refl 162
law 252
subst 238 162 6 251 253
subst 234 162 232 237 254
refl 6
law 256
subst 233 6 232 255 257
subst 228 232 6 258 237
mp 227 231 259
mp 191 226 260
= 7 162
imp 262 44
all 263
imp 264 44
= 199 98
imp 266 44
all 267
imp 268 44
imp 103 203
imp 269 270
s 167
+ 272 1
= 273 17
imp 274 44
all 275
imp 276 44
= 273 5
imp 278 44
all 279
imp 280 44
imp 53 281
imp 277 282
all 283
spec 70 6 130
spec 284 90 285
spec 271 210 286
mp 119 287 130
= 90 210
spec 147 210 148
+ 123 1
= 1 162
spec 15 1 130
spec 14 123 293
refl 210
law 295
subst 292 210 291 294 296
= 162 1
+ 1 0
s 299
= 240 90
add0 1
law 302
refl 300
law 304
subst 301 299 1 303 305
addS 1 0
law 307
subst 298 300 90 306 308
subst 292 210 90 309 296
subst 146 210 291 294 310
subst 146 291 210 297 311
mp 289 290 312
mp 265 288 313
mp 187 261 314
mp 166 183 315
intro 316
gen 317
gen 318
mp 122 159 319
intro 320
= 99 17
imp 322 44
all 323
imp 324 44
spec 86 5 130
= 199 17
imp 327 44
all 328
imp 329 44
imp 53 203
imp 330 331
spec 284 1 285
spec 332 5 333
= 17 1
imp 335 44
imp 336 203
imp 66 337
spec 106 5 130
spec 338 1 339
mp 53 340 130
mp 97 341 130
mp 103 334 342
mp 111 343 130
mp 325 326 344
intro 345
dne 346
intro 347
intro 348
gen 349
gen 350
mp 115 321 351
intro 352
spec 95 1 130
mp 89 354 130
= 273 57
imp 356 44
all 357
imp 358 44
spec 357 1 130
+ 272 5
= 361 1
= 1 57
+ 167 17
= 1 364
refl 72
law 366
subst 365 72 17 130 367
refl 17
law 369
subst 363 17 72 368 370
= 361 174
= 1 17
refl 5
law 374
subst 373 5 90 130 375
+ 1 57
+ 123 377
+ 57 90
+ 167 6
= 1 380
= 380 1
+ 57 291
+ 167 232
= 384 1
+ 123 58
+ 123 168
= 387 291
+ 1 167
= 174 389
spec 15 57 130
spec 390 1 391
refl 386
law 393
subst 388 58 377 392 394
+ 167 291
+ 123 174
= 396 397
v n5
+ 399 8
+ 399 1
+ 5 401
= 400 402
all 403
spec 29 57 130
spec 404 123 405
spec 398 1 406
subst 385 386 378 395 407
= 380 174
refl 379
law 410
subst 409 90 291 311 411
subst 382 383 378 408 412
subst 381 379 378 413 411
+ 123 57
+ 415 1
+ 123 167
+ 417 5
= 418 1
+ 417 1
= 420 397
+ 232 1
+ 123 8
= 422 423
all 424
spec 23 123 130
spec 425 57 426
spec 421 1 427
subst 419 386 378 395 428
= 361 13
= 272 1
spec 390 123 391
= 1 211
= 211 1
+ 57 0
s 435
+ 167 0
s 437
= 438 90
add0 57
law 440
refl 436
law 442
subst 439 435 57 441 443
addS 57 0
law 445
subst 434 436 194 444 446
refl 192
law 448
subst 433 192 194 447 449
subst 431 192 415 432 450
refl 199
law 452
subst 430 194 415 451 453
subst 362 416 378 429 454
subst 362 378 379 414 455
subst 372 90 5 376 456
subst 362 72 17 371 457
mp 327 360 458
intro 459
mp 359 130 460
intro 461
gen 462
mp 93 355 463
intro 464
dne 465
mp 330 130 466
intro 467
= 57 1
= 57 58
= 1 5
refl 1
law 472
subst 471 1 0 130 473
= 1 435
add0 17
law 476
refl 241
law 478
subst 475 241 17 477 479
subst 470 0 1 474 480
subst 469 25 5 130 481
mp 32 130 482
intro 483
dne 484
mp 330 130 485
intro 486
mp 89 468 487
intro 488
dne 489
mp 330 130 490
intro 491
gen 492
mp 52 130 493
intro 494
dne 495
intro 496
intro 497
gen 498
gen 499
mp 107 353 500
intro 501
= 90 0
imp 503 44
imp 150 44
all 505
imp 506 44
imp 504 507
imp 95 508
all 509
= 0 0
imp 511 44
= 0 90
imp 513 44
all 514
imp 515 44
imp 512 516
ind 95
refl 0
law 519
mp 511 130 520
intro 521
dne 522
intro 523
mp 517 518 524
= 90 90
spec 505 1 130
mp 526 527 152
intro 528
intro 529
intro 530
gen 531
mp 510 525 532
mp 96 502 533
intro 534
nz 1
law 536
+ 5 90
= 538 239
+ 1 6
= 540 299
= 6 0
imp 541 542
+ 1 98
= 544 13
= 98 5
imp 545 546
all 547
spec 41 90 130
spec 548 0 549
spec 543 5 550
+ 17 6
= 552 1
+ 98 5
= 554 1
= 1 241
refl 239
law 557
subst 556 239 5 245 558
subst 555 5 239 559 130
+ 123 13
= 1 554
+ 123 17
+ 563 5
= 564 1
+ 123 18
= 566 291
spec 235 1 236
refl 423
law 569
subst 567 8 13 568 570
+ 563 1
+ 123 25
= 572 573
spec 425 5 426
spec 574 1 575
subst 565 423 561 571 576
= 554 13
refl 7
law 579
subst 578 6 232 255 580
subst 555 422 561 577 581
subst 562 7 561 582 580
+ 5 291
+ 17 232
= 585 1
+ 17 291
= 587 573
+ 57 8
+ 5 58
= 589 590
all 591
spec 29 5 130
spec 592 123 593
spec 588 1 594
subst 586 423 561 571 595
= 552 25
refl 538
law 598
subst 597 90 291 311 599
subst 553 584 561 596 600
subst 553 561 7 583 601
subst 553 7 239 560 602
mp 539 551 603
mp 503 537 604
mp 44 130 605
intro 606
gen 607
mp 84 130 608
intro 609
dne 610
intro 611
gen 612
mp 87 535 613
intro 614
= 174 57
imp 616 44
all 617
imp 618 44
spec 617 1 130
+ 58 5
= 621 18
= 169 58
= 168 57
imp 623 624
+ 399 17
+ 626 1
= 627 8
= 626 5
imp 628 629
all 630
spec 35 58 130
spec 631 17 632
spec 625 5 633
+ 168 17
= 635 1
+ 5 57
+ 1 637
+ 364 5
= 1 639
= 639 1
+ 637 1
+ 17 167
+ 643 5
= 644 1
+ 5 377
spec 592 1 593
spec 27 57 647
+ 17 168
= 649 25
refl 590
law 651
subst 650 58 377 392 652
+ 643 1
+ 17 174
= 654 655
= 73 589
all 657
spec 23 5 130
spec 658 57 659
spec 656 1 660
subst 645 590 646 653 661
subst 645 646 638 648 662
= 639 13
spec 390 5 391
refl 73
law 666
subst 664 72 637 665 667
subst 641 642 638 663 668
subst 640 73 638 669 667
+ 377 5
+ 5 167
+ 672 17
= 673 1
+ 1 72
+ 5 364
= 676 8
refl 675
law 678
subst 677 72 637 665 679
+ 672 1
+ 5 174
= 681 682
spec 23 1 130
spec 22 57 684
spec 683 5 685
subst 674 675 638 680 686
= 635 37
refl 621
law 689
subst 688 58 377 392 690
subst 636 671 638 687 691
subst 636 638 73 670 692
subst 636 73 18 130 693
mp 622 634 694
mp 59 620 695
intro 696
mp 619 130 697
intro 698
gen 699
mp 76 130 700
intro 701
dne 702
intro 703
gen 704
gen 705
gen 706
mp 81 615 707
intro 708
= 401 57
imp 710 44
all 711
imp 712 44
+ 167 8
= 714 17
spec 711 8 130
+ 399 18
= 717 1
= 1 168
refl 58
law 720
subst 719 58 17 130 721
subst 363 17 58 722 370
= 717 13
= 1 167
= 1 626
refl 168
law 727
subst 726 168 57 130 728
refl 57
law 730
subst 725 57 168 729 731
+ 1 672
+ 626 5
= 1 734
= 734 1
+ 17 399
+ 737 5
= 738 1
+ 5 389
spec 27 167 647
+ 399 5
+ 17 742
= 743 25
+ 1 399
= 401 745
spec 15 167 130
spec 746 1 747
refl 682
law 749
subst 744 174 389 748 750
+ 737 1
+ 17 401
= 752 753
spec 658 167 659
spec 754 1 755
subst 739 682 740 751 756
subst 739 740 733 741 757
= 734 13
spec 746 5 747
refl 169
law 761
subst 759 168 672 760 762
subst 736 681 733 758 763
subst 735 169 733 764 762
+ 167 13
+ 5 17
+ 399 767
= 768 1
+ 1 168
+ 5 626
= 771 8
refl 770
law 773
subst 772 168 672 760 774
v n6
+ 776 8
+ 776 1
+ 5 778
= 777 779
all 780
spec 29 167 130
spec 781 1 782
spec 403 5 783
subst 769 770 733 775 784
= 717 401
refl 714
law 787
subst 786 8 13 568 788
subst 718 766 733 785 789
subst 718 733 169 765 790
subst 724 168 57 732 791
subst 718 58 17 723 792
mp 715 716 793
intro 794
mp 713 130 795
intro 796
gen 797
mp 61 130 798
intro 799
dne 800
mp 178 130 801
intro 802
gen 803
mp 61 130 804
intro 805
dne 806
intro 807
intro 808
gen 809
gen 810
gen 811
mp 71 709 812
intro 813
= 239 1
spec 51 0 130
= 241 1
subst 817 5 1 130 245
mp 815 816 818
intro 819
intro 820
gen 821
gen 822
mp 56 814 823
intro 824
spec 45 1 130
spec 3 1 130
mp 3 826 827
intro 828
gen 829
mp 48 825 830
intro 831
= 58 25
= 57 17
imp 833 834
= 174 8
= 167 5
imp 836 837
all 838
spec 35 17 130
spec 839 5 840
spec 835 1 841
= 72 1
= 637 1
spec 14 5 293
subst 844 13 8 845 130
= 58 377
spec 15 17 130
spec 847 1 848
subst 843 37 8 846 849
mp 31 842 850
intro 851
gen 852
gen 853
gen 854
mp 42 832 855
intro 856
+ 17 90
= 858 538
imp 859 32
imp 33 860
all 861
= 239 299
imp 863 49
ind 33
subst 817 299 1 303 130
subst 335 239 1 866 559
intro 867
mp 864 865 868
s 25
= 870 9
inj 25 8
law 872
s 72
= 874 1
+ 57 6
= 876 1
addS 5 1
law 878
subst 877 538 9 879 130
= 1 876
addS 17 1
law 882
refl 858
law 884
subst 881 858 870 883 885
subst 875 858 9 880 886
mp 871 873 887
mp 31 130 888
intro 889
intro 890
gen 891
mp 862 869 892
gen 893
gen 894
mp 36 857 895
intro 896
+ 57 18
= 898 1
+ 57 17
+ 900 5
= 901 1
+ 767 1
+ 17 57
+ 904 1
+ 17 58
= 905 906
spec 658 17 659
spec 907 1 908
= 901 13
spec 847 5 848
refl 19
law 912
subst 910 18 767 911 913
subst 902 903 26 909 914
= 1 901
+ 900 1
+ 57 25
= 917 918
= 169 714
all 920
spec 23 17 130
spec 921 5 922
spec 919 1 923
subst 916 19 20 924 913
subst 899 19 26 915 925
gen 926
gen 927
gen 928
mp 30 897 929
intro 930
+ 18 90
+ 17 538
= 932 933
imp 21 934
all 935
+ 8 0
+ 5 299
= 937 938
ind 21
+ 18 0
= 941 1
= 18 25
= 1 239
refl 299
law 945
subst 944 299 1 303 946
refl 8
law 948
subst 943 1 299 947 949
add0 8
law 951
subst 942 8 938 950 952
mp 939 940 953
+ 900 6
= 955 1
s 19
s 901
= 958 1
s 20
s 898
= 961 1
+ 17 9
s 18
+ 57 964
= 965 58
= 1 552
subst 967 538 9 879 599
refl 963
law 969
subst 966 9 538 968 970
= 1 965
addS 17 8
law 973
subst 972 963 960 974 970
subst 962 963 933 971 975
= 958 90
refl 957
law 978
subst 977 19 20 130 979
subst 959 960 933 976 980
addS 18 1
law 982
subst 956 957 933 981 983
intro 984
gen 985
mp 936 954 986
gen 987
gen 988
mp 24 931 989
intro 990
+ 90 5
= 538 992
imp 14 993
all 994
= 299 2
ind 14
+ 0 5
= 1 998
refl 2
law 1000
subst 999 2 1 827 1001
subst 815 1 2 1002 303
mp 996 997 1003
= 964 1
s 13
+ 6 17
= 1 1007
spec 11 1 130
spec 10 5 1009
refl 992
law 1011
subst 1008 992 1006 1010 1012
= 964 90
refl 9
law 1015
subst 1014 8 13 130 1016
subst 1005 1006 992 1013 1017
subst 553 9 992 1018 879
intro 1019
gen 1020
mp 995 1004 1021
gen 1022
mp 16 991 1023
intro 1024
+ 6 90
s 538
= 1026 1027
imp 10 1028
all 1029
+ 90 0
= 1031 300
ind 10
+ 6 0
= 1034 1
subst 150 1 299 947 152
add0 90
law 1037
subst 1035 90 300 1036 1038
mp 1032 1033 1039
+ 98 6
= 1041 1
s 7
s 554
= 1044 1
s 9
s 964
= 1047 90
refl 1046
law 1049
subst 1048 9 538 968 1050
= 1044 90
refl 1043
law 1053
subst 1052 7 9 130 1054
subst 1045 1046 1027 1051 1055
addS 6 1
law 1057
subst 1042 1043 1027 1056 1058
intro 1059
gen 1060
mp 1030 1040 1061
gen 1062
mp 12 1025 1063
intro 1064
+ 0 90
= 1066 90
imp 3 1067
all 1068
+ 0 0
= 1070 0
ind 3
add0 0
law 1073
mp 1071 1072 1074
+ 0 6
= 1076 1
s 2
s 998
= 1079 90
refl 1078
law 1081
subst 1080 2 1 130 1082
addS 0 1
law 1084
subst 1077 1078 90 1083 1085
intro 1086
gen 1087
mp 1069 1075 1088
mp 4 1065 1089"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0)) → (((n0 = 0) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0)))))) :=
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
