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
z
= 0 1
v n1
= 3 1
bot
imp 4 5
imp 6 5
imp 2 7
imp 8 5
v n0
= 10 1
imp 9 11
imp 2 5
imp 11 5
imp 13 14
s 1
s 16
= 10 17
imp 4 18
imp 11 9
imp 12 5
imp 20 21
imp 22 5
imp 19 5
imp 23 24
imp 25 5
imp 19 26
imp 15 27
imp 12 28
all 29
all 30
all 31"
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
= 5 0
s 51
= 1 147
imp 146 148
= 1 0
= 17 0
imp 146 89
imp 152 89
imp 151 153
imp 154 89
imp 150 155
imp 155 150
imp 157 89
imp 156 158
imp 159 89
hyp
imp 151 89
mp 162 161 161
mp 150 163 161
intro 164
dne 165
mp 151 161 166
= 0 147
= 140 147
imp 169 89
all 170
imp 171 89
= 140 5
imp 173 89
all 174
imp 175 89
= 0 1
imp 177 89
imp 176 178
spec 138 0 161
spec 179 147 180
spec 144 51 161
mp 172 181 182
mp 146 161 161
= 1 5
refl 1
law 186
subst 185 1 0 161 187
subst 177 1 147 184 188
mp 168 183 189
intro 190
mp 152 167 191
intro 192
intro 193
mp 156 161 194
mp 155 161 161
intro 196
mp 157 195 197
intro 198
mp 160 161 199
mp 149 200 161
intro 201
intro 202
intro 203
intro 204
gen 205
gen 206
gen 207
intro 208
imp 92 144
spec 124 0 161
spec 210 1 211
spec 92 1 161
mp 92 212 213
gen 214
mp 145 209 215
intro 216
= 118 17
imp 218 89
all 219
imp 220 89
spec 130 5 161
= 8 17
imp 223 89
all 224
imp 225 89
s 102
+ 227 1
= 228 17
imp 229 89
all 230
imp 231 89
= 228 5
imp 233 89
all 234
imp 235 89
imp 98 236
imp 232 237
v n4
s 239
+ 240 1
= 241 17
imp 242 89
all 243
imp 244 89
= 241 5
imp 246 89
all 247
imp 248 89
imp 98 249
imp 245 250
all 251
spec 115 6 161
spec 252 1 253
spec 238 5 254
mp 135 255 161
spec 100 1 161
spec 99 5 257
= 1 17
refl 5
law 260
subst 259 5 1 161 261
mp 185 258 262
mp 226 256 263
mp 221 222 264
intro 265
intro 266
gen 267
gen 268
mp 139 217 269
intro 270
s 1
= 272 0
nz 1
law 274
+ 5 272
+ 5 0
= 276 277
+ 1 6
+ 1 0
= 279 280
= 6 0
imp 281 282
+ 1 117
= 284 13
= 117 5
imp 285 286
all 287
spec 46 272 161
spec 288 0 289
spec 283 5 290
+ 17 6
= 292 1
+ 117 5
= 294 1
+ 17 0
= 1 296
add0 5
law 298
refl 277
law 300
subst 297 277 5 299 301
subst 295 5 277 302 161
+ 51 13
= 1 294
+ 51 5
+ 306 1
+ 51 17
+ 308 5
= 309 1
+ 51 8
+ 51 18
= 312 140
= 25 42
spec 15 5 161
spec 314 1 315
refl 311
law 317
subst 313 8 13 316 318
+ 308 1
+ 51 25
= 320 321
= 307 311
all 323
spec 23 51 161
spec 324 5 325
spec 322 1 326
subst 310 311 304 319 327
= 294 13
= 117 1
+ 5 51
spec 314 51 315
+ 17 51
= 1 333
= 333 1
s 277
s 296
= 337 272
refl 336
law 339
subst 338 277 5 299 340
addS 5 0
law 342
subst 335 336 6 341 343
refl 331
law 345
subst 334 331 6 344 346
subst 330 331 306 332 347
refl 7
law 349
subst 329 6 306 348 350
subst 295 307 304 328 351
subst 305 7 304 352 350
+ 5 140
+ 17 306
= 355 1
+ 17 140
= 357 321
+ 102 8
+ 5 103
= 359 360
all 361
spec 34 5 161
spec 362 51 363
spec 358 1 364
subst 356 311 304 319 365
= 292 25
= 6 1
+ 1 51
spec 15 1 161
spec 14 51 370
= 1 331
= 331 1
s 280
= 336 272
add0 1
law 376
refl 374
law 378
subst 375 280 1 377 379
addS 1 0
law 381
subst 373 374 272 380 382
refl 369
law 384
subst 372 369 272 383 385
subst 368 369 140 371 386
refl 276
law 388
subst 367 272 140 387 389
subst 293 354 304 366 390
subst 293 304 7 353 391
subst 293 7 277 303 392
mp 278 291 393
mp 273 275 394
mp 89 161 395
intro 396
gen 397
mp 128 161 398
intro 399
dne 400
intro 401
gen 402
mp 131 271 403
intro 404
= 228 117
imp 406 89
all 407
imp 408 89
spec 407 1 161
+ 227 5
= 411 272
+ 102 5
= 1 413
refl 25
law 415
subst 414 25 5 161 416
subst 259 5 25 417 261
= 411 1
+ 51 42
s 25
s 413
= 1 422
= 422 1
+ 42 51
+ 5 102
+ 426 51
= 427 1
+ 1 308
= 354 311
spec 34 1 161
spec 33 51 431
spec 430 17 432
+ 1 333
+ 102 51
+ 5 435
= 436 8
+ 1 102
= 103 438
spec 15 17 161
spec 439 51 440
refl 434
law 442
subst 437 333 308 441 443
+ 426 1
= 445 360
spec 23 1 161
spec 22 17 447
spec 446 51 448
subst 428 434 429 444 449
subst 428 429 420 433 450
s 42
= 1 427
+ 42 0
s 454
+ 426 0
s 456
= 457 272
add0 42
law 459
refl 455
law 461
subst 458 454 42 460 462
addS 42 0
law 464
subst 428 455 452 463 465
refl 425
law 467
subst 453 425 452 466 468
= 422 272
spec 439 1 440
refl 421
law 472
subst 470 25 42 471 473
subst 424 452 425 469 474
subst 424 425 420 451 475
subst 423 421 420 476 473
+ 51 102
+ 478 5
= 479 1
+ 51 413
= 481 140
refl 321
law 483
subst 482 25 42 471 484
+ 478 1
+ 51 103
= 486 487
spec 324 17 325
spec 488 1 489
subst 480 321 420 485 490
= 411 13
= 227 1
= 1 435
= 435 1
+ 102 0
s 496
= 497 272
add0 17
law 499
refl 337
law 501
subst 498 296 17 500 502
addS 17 0
law 504
subst 495 337 117 503 505
refl 333
law 507
subst 494 333 117 506 508
subst 493 333 308 441 509
refl 118
law 511
subst 492 117 308 510 512
subst 419 320 420 491 513
subst 419 420 421 477 514
subst 412 25 5 418 515
mp 119 410 516
intro 517
mp 409 161 518
intro 519
gen 520
mp 97 161 521
intro 522
dne 523
intro 524
gen 525
gen 526
mp 125 405 527
intro 528
+ 239 1
= 530 17
imp 531 89
all 532
imp 533 89
v n5
+ 535 1
= 536 102
imp 537 89
all 538
imp 539 89
+ 239 8
= 541 17
spec 538 8 161
+ 535 18
= 544 1
= 1 102
+ 239 5
= 1 547
refl 103
law 549
subst 548 103 17 161 550
refl 17
law 552
subst 546 17 103 551 553
= 544 13
= 1 239
+ 535 17
= 1 557
refl 547
law 559
subst 558 547 102 161 560
refl 102
law 562
subst 556 102 547 561 563
+ 5 239
+ 1 565
+ 547 1
+ 557 5
= 1 568
= 568 1
+ 565 1
+ 17 535
+ 572 5
= 573 1
+ 1 239
+ 5 575
spec 362 1 363
spec 32 239 577
+ 5 530
+ 535 5
+ 17 580
= 581 25
+ 1 535
= 536 583
spec 15 239 161
spec 584 1 585
refl 579
law 587
subst 582 530 575 586 588
+ 572 1
+ 17 536
= 590 591
+ 413 1
= 593 359
all 594
spec 23 5 161
spec 595 239 596
spec 592 1 597
subst 574 579 576 589 598
subst 574 576 566 578 599
= 568 13
spec 584 5 585
refl 567
law 603
subst 601 547 565 602 604
subst 570 571 566 600 605
subst 569 567 566 606 604
+ 239 13
+ 5 17
+ 535 609
= 610 1
+ 1 547
+ 5 557
= 613 8
refl 612
law 615
subst 614 547 565 602 616
+ 535 8
+ 5 536
= 618 619
v n6
+ 621 8
+ 621 1
+ 5 623
= 622 624
all 625
spec 34 239 161
spec 626 1 627
spec 620 5 628
subst 611 612 566 617 629
= 544 536
refl 541
law 632
subst 631 8 13 316 633
subst 545 608 566 630 634
subst 545 566 567 607 635
subst 555 547 102 564 636
subst 545 103 17 554 637
mp 542 543 638
intro 639
mp 540 161 640
intro 641
gen 642
mp 106 161 643
intro 644
dne 645
mp 534 161 646
intro 647
gen 648
mp 106 161 649
intro 650
dne 651
intro 652
intro 653
gen 654
gen 655
gen 656
mp 116 529 657
intro 658
= 277 1
spec 96 0 161
= 296 1
subst 662 5 1 161 299
mp 660 661 663
intro 664
intro 665
gen 666
gen 667
mp 101 659 668
intro 669
spec 90 1 161
spec 3 1 161
mp 3 671 672
intro 673
gen 674
mp 93 670 675
intro 676
* 69 272
* 5 272
* 17 679
= 678 680
imp 84 681
all 682
* 59 0
* 1 0
* 5 685
= 684 686
ind 84
* 69 0
= 689 1
* 5 0
* 17 0
= 692 70
= 1 691
mul0 1
law 695
refl 685
law 697
subst 694 685 0 696 698
refl 691
law 700
subst 693 0 685 699 701
= 1 692
mul0 5
law 704
subst 703 691 0 705 701
subst 177 691 686 702 706
mul0 59
law 708
subst 690 0 686 707 709
mp 687 688 710
* 102 17
* 712 6
= 713 1
+ 82 69
* 712 5
+ 716 712
= 717 1
+ 83 69
* 102 69
+ 720 712
= 721 1
+ 59 5
* 17 723
+ 69 17
* 102 725
* 102 1
= 726 727
* 17 6
= 1 729
mulS 5 1
law 731
refl 679
law 733
subst 730 679 723 732 734
refl 724
law 736
subst 728 723 679 735 737
= 1 726
+ 69 1
* 102 740
+ 720 727
= 741 742
* 239 8
* 239 5
* 239 1
+ 745 746
= 744 747
all 748
spec 74 17 161
spec 749 59 750
spec 743 5 751
subst 739 724 719 752 737
subst 722 724 680 738 753
+ 1 712
= 717 755
refl 715
law 757
subst 756 82 83 161 758
subst 718 719 680 754 759
mulS 69 1
law 761
subst 714 715 680 760 762
intro 763
gen 764
mp 683 711 765
gen 766
gen 767
mp 87 677 768
intro 769
+ 102 17
* 771 5
= 772 1
* 1 18
* 5 771
= 775 1
* 1 17
+ 777 64
* 5 102
* 5 17
+ 779 780
= 781 1
+ 70 64
* 102 5
+ 784 780
+ 784 1
= 785 786
spec 66 1 161
spec 65 5 788
refl 783
law 790
subst 787 64 59 789 791
+ 1 780
= 781 793
spec 65 17 788
refl 778
law 796
subst 794 777 70 795 797
subst 782 783 77 792 798
* 5 103
+ 779 59
= 800 801
spec 74 1 161
spec 73 17 803
spec 802 5 804
subst 776 778 77 799 805
* 771 1
* 1 771
= 807 808
spec 66 18 161
spec 809 1 810
subst 773 774 77 806 811
gen 812
gen 813
gen 814
mp 81 770 815
intro 816
* 17 276
* 17 272
+ 69 819
= 818 820
imp 72 821
all 822
* 5 280
+ 59 691
= 824 825
ind 72
* 17 277
= 828 1
= 69 1
+ 59 0
+ 69 0
= 832 740
refl 831
law 834
subst 833 0 691 706 835
= 1 832
add0 59
law 838
subst 837 831 59 839 835
subst 830 831 825 836 840
= 828 70
refl 824
law 843
subst 842 280 1 377 844
subst 829 59 825 841 845
mp 826 827 846
* 102 292
= 848 1
* 17 9
s 18
* 102 851
= 852 1
+ 68 17
* 102 18
+ 855 102
= 856 1
+ 71 17
+ 712 784
+ 859 102
= 860 1
+ 70 17
+ 69 862
+ 784 102
+ 712 864
+ 712 1
= 865 866
* 102 6
= 1 868
mulS 17 1
law 870
refl 819
law 872
subst 869 819 862 871 873
refl 863
law 875
subst 867 862 819 874 876
+ 859 1
+ 712 786
= 878 879
* 239 102
+ 881 5
+ 882 1
+ 881 8
= 883 884
all 885
spec 23 69 161
spec 886 70 887
spec 880 17 888
subst 861 863 820 877 889
= 856 438
refl 854
law 892
subst 891 68 71 161 893
subst 857 858 820 890 894
mulS 17 8
law 896
subst 853 854 820 895 897
= 848 727
addS 5 1
law 900
refl 818
law 902
subst 899 276 9 901 903
subst 849 850 820 898 904
intro 905
gen 906
mp 823 847 907
gen 908
gen 909
mp 75 817 910
intro 911
* 272 5
= 679 913
imp 65 914
all 915
= 685 48
ind 65
= 691 1
* 0 5
= 1 920
spec 49 1 161
refl 48
law 923
subst 921 48 0 922 924
subst 919 0 48 925 696
mp 917 918 926
= 729 1
= 725 1
+ 64 5
* 6 17
= 1 931
spec 62 1 161
spec 61 5 933
refl 913
law 935
subst 932 913 930 934 936
= 725 42
refl 723
law 939
subst 938 59 64 161 940
subst 929 930 913 937 941
subst 928 723 913 942 732
intro 943
gen 944
mp 916 927 945
gen 946
mp 67 912 947
intro 948
* 6 272
+ 679 272
= 950 951
imp 61 952
all 953
* 272 0
+ 685 0
= 955 956
ind 61
* 6 0
= 959 1
+ 691 0
= 1 961
add0 685
law 963
refl 956
law 965
subst 962 956 685 964 966
subst 177 685 956 967 699
mul0 272
law 969
subst 960 0 956 968 970
mp 957 958 971
* 117 6
= 973 1
+ 58 6
* 117 5
+ 976 117
= 977 1
+ 60 6
+ 69 5
+ 980 117
= 981 1
+ 60 5
s 983
+ 980 17
s 985
= 986 1
+ 723 1
s 988
+ 725 5
s 990
= 991 1
+ 723 272
+ 725 6
= 994 279
refl 993
law 996
subst 995 723 679 735 997
= 1 994
addS 723 1
law 1000
subst 999 993 989 1001 997
subst 992 993 951 998 1002
= 986 272
+ 980 1
+ 740 5
= 1005 1006
+ 712 5
+ 1008 1
+ 866 5
= 1009 1010
all 1011
spec 29 59 161
spec 1012 1 1013
spec 1007 5 1014
refl 984
law 1016
subst 1004 983 988 1015 1017
subst 987 989 951 1003 1018
addS 60 5
law 1020
subst 982 984 951 1019 1021
= 977 284
refl 975
law 1024
subst 1023 58 60 161 1025
subst 978 979 951 1022 1026
mulS 6 1
law 1028
subst 974 975 951 1027 1029
intro 1030
gen 1031
mp 954 972 1032
gen 1033
mp 63 949 1034
intro 1035
* 51 272
= 1037 272
imp 56 1038
all 1039
* 51 0
= 1041 0
ind 56
mul0 51
law 1044
mp 1042 1043 1045
* 51 6
= 1047 1
+ 55 51
* 51 5
+ 1050 51
= 1051 1
+ 55 0
s 1053
+ 1050 0
s 1055
= 1056 1
s 55
s 1050
= 1059 272
refl 1058
law 1061
subst 1060 55 1 161 1062
= 1056 272
add0 55
law 1065
refl 1054
law 1067
subst 1064 1053 55 1066 1068
subst 1057 1058 272 1063 1069
addS 55 0
law 1071
subst 1052 1054 272 1070 1072
mulS 51 1
law 1074
subst 1048 1049 272 1073 1075
intro 1076
gen 1077
mp 1040 1046 1078
mp 57 1036 1079
intro 1080
* 5 51
= 1082 1
+ 685 1
+ 691 5
= 1085 1
= 1085 13
refl 1084
law 1088
subst 1087 685 0 696 1089
subst 1086 2 1 672 1090
mulS 1 0
law 1092
subst 1083 1084 1 1091 1093
gen 1094
mp 54 1081 1095
intro 1096
* 0 272
= 1098 0
imp 49 1099
all 1100
* 0 0
= 1102 0
ind 49
mul0 0
law 1105
mp 1103 1104 1106
* 0 6
= 1108 1
+ 48 0
+ 920 0
= 1111 1
add0 48
law 1113
subst 1112 48 0 161 1114
mulS 0 1
law 1116
subst 1109 1110 0 1115 1117
intro 1118
gen 1119
mp 1101 1107 1120
mp 50 1097 1121
intro 1122
= 103 25
= 102 17
imp 1124 1125
= 530 8
= 239 5
imp 1127 1128
all 1129
spec 40 17 161
spec 1130 5 1131
spec 1126 1 1132
= 413 1
= 426 1
spec 14 5 370
subst 1135 13 8 1136 161
subst 1134 42 8 1137 471
mp 36 1133 1138
intro 1139
gen 1140
gen 1141
gen 1142
mp 47 1123 1143
intro 1144
+ 17 272
= 1146 276
imp 1147 37
imp 38 1148
all 1149
= 277 280
imp 1151 94
ind 38
= 17 1
subst 662 280 1 377 161
subst 1154 277 1 1155 302
intro 1156
mp 1152 1153 1157
= 421 9
inj 25 8
law 1160
+ 102 6
= 1162 1
subst 1163 276 9 901 161
= 1 1162
addS 17 1
law 1166
refl 1146
law 1168
subst 1165 1146 421 1167 1169
subst 424 1146 9 1164 1170
mp 1159 1161 1171
mp 36 161 1172
intro 1173
intro 1174
gen 1175
mp 1150 1158 1176
gen 1177
gen 1178
mp 41 1145 1179
intro 1180
+ 102 18
= 1182 1
+ 771 5
= 1184 1
+ 609 1
+ 17 102
+ 1187 1
+ 17 103
= 1188 1189
spec 595 17 596
spec 1190 1 1191
= 1184 13
spec 439 5 440
refl 19
law 1195
subst 1193 18 609 1194 1196
subst 1185 1186 31 1192 1197
= 1 1184
+ 771 1
+ 102 25
= 1200 1201
= 567 541
all 1203
spec 23 17 161
spec 1204 5 1205
spec 1202 1 1206
subst 1199 19 20 1207 1196
subst 1183 19 31 1198 1208
gen 1209
gen 1210
gen 1211
mp 35 1181 1212
intro 1213
+ 17 13
+ 413 17
= 1 1216
spec 1204 1 1205
spec 594 5 1218
refl 26
law 1220
subst 1217 26 1215 1219 1221
= 1182 103
refl 20
law 1224
subst 1223 8 13 316 1225
subst 1183 1215 26 1222 1226
subst 1185 20 26 1227 1207
gen 1228
gen 1229
gen 1230
mp 30 1214 1231
intro 1232
+ 18 272
+ 17 276
= 1234 1235
imp 21 1236
all 1237
+ 8 0
+ 5 280
= 1239 1240
ind 21
+ 18 0
= 1243 1
= 18 25
= 1 277
refl 280
law 1247
subst 1246 280 1 377 1248
refl 8
law 1250
subst 1245 1 280 1249 1251
add0 8
law 1253
subst 1244 8 1240 1252 1254
mp 1241 1242 1255
+ 771 6
= 1257 1
s 19
s 1184
= 1260 1
s 20
s 1182
= 1263 1
+ 17 9
+ 102 851
= 1266 103
= 1 292
subst 1268 276 9 901 389
refl 1265
law 1270
subst 1267 9 276 1269 1271
= 1 1266
addS 17 8
law 1274
subst 1273 1265 1262 1275 1271
subst 1264 1265 1235 1272 1276
= 1260 272
refl 1259
law 1279
subst 1278 19 20 161 1280
subst 1261 1262 1235 1277 1281
addS 18 1
law 1283
subst 1258 1259 1235 1282 1284
intro 1285
gen 1286
mp 1238 1256 1287
gen 1288
gen 1289
mp 24 1233 1290
intro 1291
+ 272 5
= 276 1293
imp 14 1294
all 1295
= 280 2
ind 14
+ 0 5
= 1 1299
refl 2
law 1301
subst 1300 2 1 672 1302
subst 660 1 2 1303 377
mp 1297 1298 1304
= 851 1
s 13
+ 6 17
= 1 1308
spec 11 1 161
spec 10 5 1310
refl 1293
law 1312
subst 1309 1293 1307 1311 1313
= 851 272
refl 9
law 1316
subst 1315 8 13 161 1317
subst 1306 1307 1293 1314 1318
subst 293 9 1293 1319 901
intro 1320
gen 1321
mp 1296 1305 1322
gen 1323
mp 16 1292 1324
intro 1325
+ 6 272
s 276
= 1327 1328
imp 10 1329
all 1330
+ 272 0
= 1332 374
ind 10
+ 6 0
= 1335 1
= 6 272
refl 272
law 1338
subst 1337 1 280 1249 1339
add0 272
law 1341
subst 1336 272 374 1340 1342
mp 1333 1334 1343
+ 117 6
= 1345 1
s 7
s 294
= 1348 1
s 9
s 851
= 1351 272
refl 1350
law 1353
subst 1352 9 276 1269 1354
= 1348 272
refl 1347
law 1357
subst 1356 7 9 161 1358
subst 1349 1350 1328 1355 1359
addS 6 1
law 1361
subst 1346 1347 1328 1360 1362
intro 1363
gen 1364
mp 1331 1344 1365
gen 1366
mp 12 1326 1367
intro 1368
+ 0 272
= 1370 272
imp 3 1371
all 1372
+ 0 0
= 1374 0
ind 3
add0 0
law 1377
mp 1375 1376 1378
+ 0 6
= 1380 1
s 2
s 1299
= 1383 272
refl 1382
law 1385
subst 1384 2 1 161 1386
addS 0 1
law 1388
subst 1381 1382 272 1387 1389
intro 1390
gen 1391
mp 1373 1379 1392
mp 4 1369 1393"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (((n1 = 0) → False) → False)) → False) → (n2 = 0)) → ((((n0 = 0) → False) → ((n2 = 0) → False)) → (((n1 = 0) → (n2 = (Nat.succ (Nat.succ 0)))) → ((((((n2 = 0) → (((n0 = 0) → (((n1 = 0) → False) → False)) → False)) → (((((n0 = 0) → (((n1 = 0) → False) → False)) → False) → (n2 = 0)) → False)) → False) → (((n1 = 0) → (n2 = (Nat.succ (Nat.succ 0)))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) ∧ ((n1 = 0) → False)) → (n2 = 0)) → ((((n0 = 0) → False) → ((n2 = 0) → False)) → (((n1 = 0) → (n2 = (Nat.succ (Nat.succ 0)))) → ((((n2 = 0) → ((n0 = 0) ∧ ((n1 = 0) → False))) ∧ (((n0 = 0) ∧ ((n1 = 0) → False)) → (n2 = 0))) ∧ ((n1 = 0) → (n2 = (Nat.succ (Nat.succ 0))))))))))) :=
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
