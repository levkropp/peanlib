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
imp 9 9
imp 10 6
imp 10 11
imp 12 6
s 4
= 3 14
imp 15 6
all 16
imp 17 6
+ 0 2
= 19 4
imp 20 6
all 21
imp 22 6
imp 18 23
imp 23 18
imp 25 6
imp 24 26
imp 27 6
imp 28 6
imp 13 29
imp 30 6
all 31
all 32"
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
= 5 1
= 25 5
bot
imp 38 39
all 40
imp 41 39
imp 37 42
all 43
all 44
v n3
+ 46 1
= 47 17
imp 48 39
all 49
imp 50 39
= 47 5
imp 52 39
all 53
imp 54 39
imp 42 55
imp 51 56
all 57
all 58
all 59
+ 46 5
+ 61 1
= 62 18
imp 63 39
all 64
imp 65 39
imp 66 51
all 67
all 68
all 69
s 17
+ 71 1
= 72 6
imp 73 39
all 74
imp 75 39
imp 42 76
all 77
all 78
imp 76 42
all 80
all 81
imp 77 39
imp 80 83
imp 84 39
= 72 5
imp 86 39
all 87
imp 88 39
imp 89 89
imp 90 39
imp 90 91
imp 92 39
hyp
intro 94
mp 90 94 95
mp 90 96 95
intro 97
mp 93 94 98
s 46
+ 100 1
= 101 6
imp 102 39
all 103
imp 104 39
imp 105 55
spec 81 5 94
spec 106 1 107
mp 76 108 94
intro 109
mp 80 94 110
imp 55 105
spec 78 5 94
spec 112 1 113
mp 42 114 94
intro 115
mp 77 111 116
intro 117
mp 85 99 118
intro 119
gen 120
gen 121
intro 122
s 0
+ 17 124
+ 125 1
+ 5 124
= 126 127
imp 128 39
all 129
imp 130 39
v n4
+ 132 5
+ 133 1
= 134 18
imp 135 39
all 136
imp 137 39
+ 132 1
= 139 17
imp 140 39
all 141
imp 142 39
imp 138 143
all 144
spec 69 5 94
spec 145 1 146
spec 67 124 147
= 72 127
imp 149 39
all 150
imp 151 39
= 126 71
imp 153 39
all 154
imp 155 39
+ 46 124
+ 157 1
= 158 100
imp 159 39
all 160
imp 161 39
= 101 5
imp 163 39
all 164
imp 165 39
= 158 5
imp 167 39
all 168
imp 169 39
imp 166 170
imp 162 171
+ 1 124
+ 132 124
+ 174 1
= 175 17
imp 176 39
all 177
imp 178 39
= 175 5
imp 180 39
all 181
imp 182 39
imp 42 183
imp 179 184
all 185
spec 59 127 94
spec 186 6 187
spec 172 173 188
= 127 6
= 125 1
imp 191 170
spec 44 127 94
spec 192 6 193
+ 124 5
= 1 71
= 71 1
+ 1 17
= 25 198
spec 15 5 94
spec 199 124 200
= 1 125
+ 5 0
s 203
+ 17 0
s 205
s 1
= 206 207
add0 5
law 209
refl 204
law 211
subst 208 203 5 210 212
addS 5 0
law 214
subst 191 204 6 213 215
refl 127
law 217
subst 202 127 6 216 218
subst 197 127 195 201 219
refl 6
law 221
subst 196 6 195 220 222
subst 191 195 6 223 201
mp 190 194 224
mp 156 189 225
= 7 127
imp 227 39
all 228
imp 229 39
= 101 71
imp 231 39
all 232
imp 233 39
imp 89 166
imp 234 235
s 132
+ 237 1
= 238 17
imp 239 39
all 240
imp 241 39
= 238 5
imp 243 39
all 244
imp 245 39
imp 42 246
imp 242 247
all 248
spec 59 6 94
spec 249 207 250
spec 236 173 251
mp 76 252 94
= 207 173
= 6 1
imp 255 89
spec 44 207 94
spec 256 173 257
+ 124 1
= 1 127
spec 15 1 94
spec 14 124 261
refl 173
law 263
subst 260 173 259 262 264
= 127 1
+ 1 0
s 267
= 204 207
add0 1
law 270
refl 268
law 272
subst 269 267 1 271 273
addS 1 0
law 275
subst 266 268 207 274 276
subst 260 173 207 277 264
subst 255 173 259 262 278
subst 255 259 173 265 279
mp 254 258 280
mp 230 253 281
mp 152 226 282
mp 131 148 283
intro 284
gen 285
gen 286
mp 82 123 287
intro 288
spec 232 1 94
+ 100 5
= 291 207
= 1 17
= 1 61
refl 25
law 295
subst 294 25 5 94 296
refl 5
law 298
subst 293 5 25 297 299
= 291 1
+ 124 198
s 25
s 61
= 1 304
= 304 1
+ 198 124
+ 5 46
+ 308 124
= 309 1
+ 124 17
+ 1 311
+ 5 259
+ 124 8
= 313 314
spec 29 1 94
spec 28 124 316
spec 315 17 317
+ 1 125
+ 5 157
= 320 8
+ 1 46
= 47 322
spec 15 17 94
spec 323 124 324
refl 319
law 326
subst 321 125 311 325 327
+ 308 1
+ 5 47
= 329 330
spec 23 1 94
spec 22 17 332
spec 331 124 333
subst 310 319 312 328 334
subst 310 312 302 318 335
s 198
= 1 309
+ 198 0
s 339
+ 308 0
s 341
= 342 207
add0 198
law 344
refl 340
law 346
subst 343 339 198 345 347
addS 198 0
law 349
subst 310 340 337 348 350
refl 307
law 352
subst 338 307 337 351 353
= 304 207
spec 323 1 324
refl 303
law 357
subst 355 25 198 356 358
subst 306 337 307 354 359
subst 306 307 302 336 360
subst 305 303 302 361 358
+ 311 1
+ 124 46
+ 364 5
= 365 1
+ 124 25
+ 124 61
= 368 259
refl 367
law 370
subst 369 25 198 356 371
+ 364 1
+ 124 47
= 373 374
+ 195 1
= 376 314
all 377
spec 23 124 94
spec 378 17 379
spec 375 1 380
subst 366 367 302 372 381
= 291 13
= 100 1
= 1 157
= 157 1
+ 46 0
s 387
= 388 207
add0 17
law 390
refl 206
law 392
subst 389 205 17 391 393
addS 17 0
law 395
subst 386 206 71 394 396
refl 125
law 398
subst 385 125 71 397 399
subst 384 125 311 325 400
refl 72
law 402
subst 383 71 311 401 403
subst 301 363 302 382 404
subst 301 302 303 362 405
subst 292 25 5 300 406
mp 73 290 407
intro 408
mp 234 94 409
intro 410
gen 411
mp 41 94 412
intro 413
dne 414
intro 415
gen 416
gen 417
mp 79 289 418
intro 419
= 139 46
imp 421 39
all 422
imp 423 39
spec 422 1 94
+ 47 5
= 426 18
= 134 47
= 133 46
imp 428 429
v n5
+ 431 17
+ 432 1
= 433 8
= 432 5
imp 434 435
all 436
spec 35 47 94
spec 437 17 438
spec 430 5 439
+ 133 17
= 441 1
+ 1 308
+ 132 17
+ 444 5
= 1 445
= 445 1
+ 17 132
+ 448 5
= 449 1
+ 5 322
+ 46 8
= 452 330
all 453
spec 29 5 94
spec 454 1 455
spec 27 46 456
+ 17 133
= 458 25
+ 1 132
= 139 460
spec 15 46 94
spec 461 1 462
refl 330
law 464
subst 459 47 322 463 465
+ 448 1
+ 17 139
= 467 468
= 62 452
all 470
spec 23 5 94
spec 471 46 472
spec 469 1 473
subst 450 330 451 466 474
subst 450 451 443 457 475
= 445 13
spec 461 5 462
refl 62
law 479
subst 477 61 308 478 480
subst 447 329 443 476 481
subst 446 62 443 482 480
+ 322 5
+ 5 132
+ 485 17
= 486 1
+ 1 61
+ 5 444
= 489 8
refl 488
law 491
subst 490 61 308 478 492
+ 485 1
+ 5 139
= 494 495
spec 22 46 332
spec 496 5 497
subst 487 488 443 493 498
= 441 198
refl 426
law 501
subst 500 47 322 463 502
subst 442 484 443 499 503
subst 442 443 62 483 504
subst 442 62 18 94 505
mp 427 440 506
mp 48 425 507
intro 508
mp 424 94 509
intro 510
gen 511
mp 65 94 512
intro 513
dne 514
intro 515
gen 516
gen 517
gen 518
mp 70 420 519
intro 520
+ 431 1
= 522 46
imp 523 39
all 524
imp 525 39
+ 132 8
= 527 17
spec 524 8 94
+ 431 18
= 530 1
= 1 46
= 1 133
refl 47
law 534
subst 533 47 17 94 535
refl 17
law 537
subst 532 17 47 536 538
= 530 13
= 1 132
= 1 432
refl 133
law 543
subst 542 133 46 94 544
refl 46
law 546
subst 541 46 133 545 547
+ 1 485
+ 432 5
= 1 550
= 550 1
+ 17 431
+ 553 5
= 554 1
+ 5 460
spec 27 132 456
+ 431 5
+ 17 558
= 559 25
+ 1 431
= 522 561
spec 15 132 94
spec 562 1 563
refl 495
law 565
subst 560 139 460 564 566
+ 553 1
+ 17 522
= 568 569
spec 471 132 472
spec 570 1 571
subst 555 495 556 567 572
subst 555 556 549 557 573
= 550 13
spec 562 5 563
refl 134
law 577
subst 575 133 485 576 578
subst 552 494 549 574 579
subst 551 134 549 580 578
+ 132 13
+ 5 17
+ 431 583
= 584 1
+ 1 133
+ 5 432
= 587 8
refl 586
law 589
subst 588 133 485 576 590
+ 431 8
+ 5 522
= 592 593
v n6
+ 595 8
+ 595 1
+ 5 597
= 596 598
all 599
spec 29 132 94
spec 600 1 601
spec 594 5 602
subst 585 586 549 591 603
= 530 522
spec 199 1 200
refl 527
law 607
subst 605 8 13 606 608
subst 531 582 549 604 609
subst 531 549 134 581 610
subst 540 133 46 548 611
subst 531 47 17 539 612
mp 528 529 613
intro 614
mp 526 94 615
intro 616
gen 617
mp 50 94 618
intro 619
dne 620
mp 143 94 621
intro 622
gen 623
mp 50 94 624
intro 625
dne 626
intro 627
intro 628
gen 629
gen 630
gen 631
mp 60 521 632
intro 633
= 203 1
spec 40 0 94
= 205 1
subst 637 5 1 94 210
mp 635 636 638
intro 639
intro 640
gen 641
gen 642
mp 45 634 643
intro 644
+ 17 207
+ 5 207
= 646 647
imp 648 32
imp 33 649
all 650
= 203 267
imp 652 37
ind 33
= 17 1
subst 637 267 1 271 94
= 1 205
refl 203
law 658
subst 657 203 5 210 659
subst 655 203 1 656 660
intro 661
mp 653 654 662
= 303 9
inj 25 8
law 665
+ 46 6
= 667 1
addS 5 1
law 669
subst 668 647 9 670 94
= 1 667
addS 17 1
law 673
refl 646
law 675
subst 672 646 303 674 676
subst 306 646 9 671 677
mp 664 666 678
mp 31 94 679
intro 680
intro 681
gen 682
mp 651 663 683
gen 684
gen 685
mp 36 645 686
intro 687
+ 46 18
= 689 1
+ 46 17
+ 691 5
= 692 1
+ 583 1
+ 17 46
+ 695 1
+ 17 47
= 696 697
spec 471 17 472
spec 698 1 699
= 692 13
spec 323 5 324
refl 19
law 703
subst 701 18 583 702 704
subst 693 694 26 700 705
= 1 692
+ 691 1
+ 46 25
= 708 709
= 134 527
all 711
spec 23 17 94
spec 712 5 713
spec 710 1 714
subst 707 19 20 715 704
subst 690 19 26 706 716
gen 717
gen 718
gen 719
mp 30 688 720
intro 721
+ 18 207
+ 17 647
= 723 724
imp 21 725
all 726
+ 8 0
+ 5 267
= 728 729
ind 21
+ 18 0
= 732 1
= 18 25
= 1 203
refl 267
law 736
subst 735 267 1 271 737
refl 8
law 739
subst 734 1 267 738 740
add0 8
law 742
subst 733 8 729 741 743
mp 730 731 744
+ 691 6
= 746 1
s 19
s 692
= 749 1
s 20
s 689
= 752 1
+ 17 9
s 18
+ 46 755
= 756 47
+ 17 6
= 1 758
refl 647
law 760
subst 759 647 9 670 761
refl 754
law 763
subst 757 9 647 762 764
= 1 756
addS 17 8
law 767
subst 766 754 751 768 764
subst 753 754 724 765 769
= 749 207
refl 748
law 772
subst 771 19 20 94 773
subst 750 751 724 770 774
addS 18 1
law 776
subst 747 748 724 775 777
intro 778
gen 779
mp 727 745 780
gen 781
gen 782
mp 24 722 783
intro 784
+ 207 5
= 647 786
imp 14 787
all 788
= 267 2
ind 14
+ 0 5
= 1 792
spec 3 1 94
refl 2
law 795
subst 793 2 1 794 796
subst 635 1 2 797 271
mp 790 791 798
= 758 1
= 755 1
s 13
+ 6 17
= 1 803
spec 11 1 94
spec 10 5 805
refl 786
law 807
subst 804 786 802 806 808
= 755 207
refl 9
law 811
subst 810 8 13 94 812
subst 801 802 786 809 813
subst 800 9 786 814 670
intro 815
gen 816
mp 789 799 817
gen 818
mp 16 785 819
intro 820
+ 6 207
s 647
= 822 823
imp 10 824
all 825
+ 207 0
= 827 268
ind 10
+ 6 0
= 830 1
= 6 207
refl 207
law 833
subst 832 1 267 738 834
add0 207
law 836
subst 831 207 268 835 837
mp 828 829 838
+ 71 6
= 840 1
s 7
+ 71 5
s 843
= 844 1
s 9
s 755
= 847 207
refl 846
law 849
subst 848 9 647 762 850
= 844 207
refl 842
law 853
subst 852 7 9 94 854
subst 845 846 823 851 855
addS 6 1
law 857
subst 841 842 823 856 858
intro 859
gen 860
mp 826 839 861
gen 862
mp 12 821 863
intro 864
+ 0 207
= 866 207
imp 3 867
all 868
+ 0 0
= 870 0
ind 3
add0 0
law 873
mp 871 872 874
+ 0 6
= 876 1
s 2
s 792
= 879 207
refl 878
law 881
subst 880 2 1 94 882
addS 0 1
law 884
subst 877 878 207 883 885
intro 886
gen 887
mp 869 875 888
mp 4 865 889"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))) ∧ (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))))) :=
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
