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
bot
imp 2 3
v n1
s 5
v n0
+ 6 7
v n3
= 8 9
imp 10 3
all 11
imp 12 3
imp 4 13
= 5 1
imp 15 3
= 8 0
imp 17 3
all 18
imp 19 3
imp 16 20
imp 14 21
all 22
= 7 1
imp 24 3
+ 0 7
= 26 5
imp 27 3
all 28
imp 29 3
imp 30 3
imp 16 31
imp 32 3
imp 25 33
imp 23 34
imp 34 23
imp 36 3
imp 35 37
imp 38 3
all 39
all 40"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
= 1 0
imp 118 90
s 1
= 5 120
imp 121 90
all 122
imp 123 90
imp 119 124
all 125
= 5 0
imp 127 90
imp 93 90
imp 128 129
imp 130 90
imp 119 131
= 17 0
imp 133 90
= 7 97
imp 135 90
all 136
imp 137 90
imp 134 138
= 7 17
imp 140 90
all 141
imp 142 90
imp 128 143
imp 139 144
all 145
imp 132 146
imp 146 132
hyp
mp 128 149 149
= 17 120
imp 151 90
all 152
spec 125 5 149
mp 128 154 149
= 8 97
imp 156 90
all 157
imp 158 90
= 1 97
refl 17
law 161
subst 160 17 120 149 162
= 97 0
imp 164 90
v n4
= 7 166
imp 167 90
all 168
imp 169 90
imp 165 170
imp 171 139
spec 172 1 149
= 120 17
= 6 1
s 17
+ 176 1
= 177 5
imp 178 90
all 179
imp 180 90
imp 175 181
spec 95 120 149
spec 182 17 183
mp 174 184 163
intro 185
mp 139 173 186
mp 128 187 149
subst 159 120 17 163 188
mp 102 149 189
intro 190
gen 191
mp 153 155 192
intro 193
dne 194
mp 93 150 195
intro 196
intro 197
spec 116 1 149
spec 145 1 149
mp 127 149 149
intro 201
dne 202
intro 203
mp 144 200 204
mp 119 205 149
mp 115 199 206
intro 207
mp 128 198 208
intro 209
intro 210
mp 148 149 211
= 177 166
imp 213 90
all 214
imp 215 90
+ 166 1
= 217 5
imp 218 90
all 219
imp 220 90
imp 221 181
imp 216 222
s 97
+ 224 1
= 225 17
imp 226 90
all 227
imp 228 90
= 225 5
imp 230 90
all 231
imp 232 90
imp 93 233
imp 229 234
all 235
spec 110 120 149
spec 236 17 237
spec 223 5 238
imp 102 90
imp 134 240
mp 134 149 149
intro 242
intro 243
mp 241 150 244
intro 245
dne 246
mp 134 149 247
mp 138 239 248
mp 102 149 149
intro 250
intro 251
mp 241 150 252
intro 253
dne 254
mp 102 249 255
intro 256
intro 257
gen 258
intro 259
mp 147 212 260
intro 261
gen 262
gen 263
intro 264
= 120 0
imp 266 90
= 6 120
imp 268 90
all 269
imp 270 90
imp 267 271
imp 125 272
all 273
= 0 0
imp 275 90
= 0 120
imp 277 90
all 278
imp 279 90
imp 276 280
ind 125
refl 0
law 283
mp 275 149 284
intro 285
dne 286
intro 287
mp 281 282 288
= 120 120
spec 269 1 149
refl 120
law 292
mp 290 291 293
intro 294
intro 295
intro 296
gen 297
mp 274 289 298
mp 126 265 299
intro 300
nz 1
law 302
+ 5 120
+ 5 0
= 304 305
+ 1 6
+ 1 0
= 307 308
= 6 0
imp 309 310
+ 1 176
= 312 13
= 176 5
imp 313 314
all 315
spec 46 120 149
spec 316 0 317
spec 311 5 318
+ 17 6
= 320 1
+ 176 5
= 322 1
+ 17 0
= 1 324
add0 5
law 326
refl 305
law 328
subst 325 305 5 327 329
subst 323 5 305 330 149
+ 51 13
= 1 322
+ 51 5
+ 334 1
+ 51 17
+ 336 5
= 337 1
+ 51 8
+ 51 18
+ 51 1
= 340 341
= 25 42
spec 15 5 149
spec 343 1 344
refl 339
law 346
subst 342 8 13 345 347
+ 336 1
+ 51 25
= 349 350
= 335 339
all 352
spec 23 51 149
spec 353 5 354
spec 351 1 355
subst 338 339 332 348 356
= 322 13
= 176 1
+ 5 51
spec 343 51 344
+ 17 51
= 1 362
= 362 1
s 305
s 324
= 366 120
refl 365
law 368
subst 367 305 5 327 369
addS 5 0
law 371
subst 364 365 6 370 372
refl 360
law 374
subst 363 360 6 373 375
subst 359 360 334 361 376
refl 7
law 378
subst 358 6 334 377 379
subst 323 335 332 357 380
subst 333 7 332 381 379
+ 5 341
+ 17 334
= 384 1
+ 17 341
= 386 350
+ 97 8
+ 5 98
= 388 389
all 390
spec 34 5 149
spec 391 51 392
spec 387 1 393
subst 385 339 332 348 394
= 320 25
+ 1 51
spec 15 1 149
spec 14 51 398
= 1 360
= 360 1
s 308
= 365 120
add0 1
law 404
refl 402
law 406
subst 403 308 1 405 407
addS 1 0
law 409
subst 401 402 120 408 410
refl 397
law 412
subst 400 397 120 411 413
subst 175 397 341 399 414
refl 304
law 416
subst 396 120 341 415 417
subst 321 383 332 395 418
subst 321 332 7 382 419
subst 321 7 305 331 420
mp 306 319 421
mp 266 303 422
mp 90 149 423
intro 424
gen 425
mp 114 149 426
intro 427
dne 428
intro 429
gen 430
mp 117 301 431
intro 432
= 217 17
imp 434 90
all 435
imp 436 90
v n5
+ 438 1
= 439 97
imp 440 90
all 441
imp 442 90
+ 166 8
= 444 17
spec 441 8 149
+ 438 18
= 447 1
+ 166 5
= 1 449
refl 98
law 451
subst 450 98 17 149 452
subst 160 17 98 453 162
= 447 13
= 1 166
+ 438 17
= 1 457
refl 449
law 459
subst 458 449 97 149 460
refl 97
law 462
subst 456 97 449 461 463
+ 5 166
+ 1 465
+ 449 1
+ 457 5
= 1 468
= 468 1
+ 465 1
+ 17 438
+ 472 5
= 473 1
+ 1 166
+ 5 475
spec 391 1 392
spec 32 166 477
+ 5 217
+ 438 5
+ 17 480
= 481 25
+ 1 438
= 439 483
spec 15 166 149
spec 484 1 485
refl 479
law 487
subst 482 217 475 486 488
+ 472 1
+ 17 439
= 490 491
+ 97 5
+ 493 1
= 494 388
all 495
spec 23 5 149
spec 496 166 497
spec 492 1 498
subst 474 479 476 489 499
subst 474 476 466 478 500
= 468 13
spec 484 5 485
refl 467
law 504
subst 502 449 465 503 505
subst 470 471 466 501 506
subst 469 467 466 507 505
+ 166 13
+ 5 17
+ 438 510
= 511 1
+ 1 449
+ 5 457
= 514 8
refl 513
law 516
subst 515 449 465 503 517
+ 438 8
+ 5 439
= 519 520
v n6
+ 522 8
+ 522 1
+ 5 524
= 523 525
all 526
spec 34 166 149
spec 527 1 528
spec 521 5 529
subst 512 513 466 518 530
= 447 439
refl 444
law 533
subst 532 8 13 345 534
subst 448 509 466 531 535
subst 448 466 467 508 536
subst 455 449 97 464 537
subst 448 98 17 454 538
mp 445 446 539
intro 540
mp 443 149 541
intro 542
gen 543
mp 101 149 544
intro 545
dne 546
mp 437 149 547
intro 548
gen 549
mp 101 149 550
intro 551
dne 552
intro 553
intro 554
gen 555
gen 556
gen 557
mp 111 433 558
intro 559
= 305 1
spec 91 0 149
= 324 1
subst 563 5 1 149 327
mp 561 562 564
intro 565
intro 566
gen 567
gen 568
mp 96 560 569
intro 570
* 69 120
* 5 120
* 17 573
= 572 574
imp 84 575
all 576
* 59 0
* 1 0
* 5 579
= 578 580
ind 84
* 69 0
= 583 1
= 0 1
* 5 0
* 17 0
= 587 70
= 1 586
mul0 1
law 590
refl 579
law 592
subst 589 579 0 591 593
refl 586
law 595
subst 588 0 579 594 596
= 1 587
mul0 5
law 599
subst 598 586 0 600 596
subst 585 586 580 597 601
mul0 59
law 603
subst 584 0 580 602 604
mp 581 582 605
* 97 17
* 607 6
= 608 1
+ 82 69
* 607 5
+ 611 607
= 612 1
+ 83 69
* 97 69
+ 615 607
= 616 1
+ 59 5
* 17 618
+ 69 17
* 97 620
* 97 1
= 621 622
* 17 6
= 1 624
mulS 5 1
law 626
refl 573
law 628
subst 625 573 618 627 629
refl 619
law 631
subst 623 618 573 630 632
= 1 621
+ 69 1
* 97 635
+ 615 622
= 636 637
* 166 8
* 166 5
* 166 1
+ 640 641
= 639 642
all 643
spec 74 17 149
spec 644 59 645
spec 638 5 646
subst 634 619 614 647 632
subst 617 619 574 633 648
+ 1 607
= 612 650
refl 610
law 652
subst 651 82 83 149 653
subst 613 614 574 649 654
mulS 69 1
law 656
subst 609 610 574 655 657
intro 658
gen 659
mp 577 606 660
gen 661
gen 662
mp 87 571 663
intro 664
+ 97 17
* 666 5
= 667 1
* 1 18
* 5 666
= 670 1
* 1 17
+ 672 64
* 5 97
* 5 17
+ 674 675
= 676 1
+ 70 64
* 97 5
+ 679 675
+ 679 1
= 680 681
spec 66 1 149
spec 65 5 683
refl 678
law 685
subst 682 64 59 684 686
+ 1 675
= 676 688
spec 65 17 683
refl 673
law 691
subst 689 672 70 690 692
subst 677 678 77 687 693
* 5 98
+ 674 59
= 695 696
spec 74 1 149
spec 73 17 698
spec 697 5 699
subst 671 673 77 694 700
* 666 1
* 1 666
= 702 703
spec 66 18 149
spec 704 1 705
subst 668 669 77 701 706
gen 707
gen 708
gen 709
mp 81 665 710
intro 711
* 17 304
* 17 120
+ 69 714
= 713 715
imp 72 716
all 717
* 5 308
+ 59 586
= 719 720
ind 72
* 17 305
= 723 1
= 69 1
+ 59 0
+ 69 0
= 727 635
refl 726
law 729
subst 728 0 586 601 730
= 1 727
add0 59
law 733
subst 732 726 59 734 730
subst 725 726 720 731 735
= 723 70
refl 719
law 738
subst 737 308 1 405 739
subst 724 59 720 736 740
mp 721 722 741
* 97 320
= 743 1
* 17 9
s 18
* 97 746
= 747 1
+ 68 17
* 97 18
+ 750 97
= 751 1
+ 71 17
+ 607 679
+ 754 97
= 755 1
+ 70 17
+ 69 757
+ 679 97
+ 607 759
+ 607 1
= 760 761
* 97 6
= 1 763
mulS 17 1
law 765
refl 714
law 767
subst 764 714 757 766 768
refl 758
law 770
subst 762 757 714 769 771
+ 754 1
+ 607 681
= 773 774
* 166 97
+ 776 5
+ 777 1
+ 776 8
= 778 779
all 780
spec 23 69 149
spec 781 70 782
spec 775 17 783
subst 756 758 715 772 784
+ 1 97
= 751 786
refl 749
law 788
subst 787 68 71 149 789
subst 752 753 715 785 790
mulS 17 8
law 792
subst 748 749 715 791 793
= 743 622
addS 5 1
law 796
refl 713
law 798
subst 795 304 9 797 799
subst 744 745 715 794 800
intro 801
gen 802
mp 718 742 803
gen 804
gen 805
mp 75 712 806
intro 807
* 120 5
= 573 809
imp 65 810
all 811
= 579 48
ind 65
= 586 1
* 0 5
= 1 816
spec 49 1 149
refl 48
law 819
subst 817 48 0 818 820
subst 815 0 48 821 591
mp 813 814 822
= 624 1
= 620 1
+ 64 5
* 6 17
= 1 827
spec 62 1 149
spec 61 5 829
refl 809
law 831
subst 828 809 826 830 832
= 620 42
refl 618
law 835
subst 834 59 64 149 836
subst 825 826 809 833 837
subst 824 618 809 838 627
intro 839
gen 840
mp 812 823 841
gen 842
mp 67 808 843
intro 844
* 6 120
+ 573 120
= 846 847
imp 61 848
all 849
* 120 0
+ 579 0
= 851 852
ind 61
* 6 0
= 855 1
+ 586 0
= 1 857
add0 579
law 859
refl 852
law 861
subst 858 852 579 860 862
subst 585 579 852 863 594
mul0 120
law 865
subst 856 0 852 864 866
mp 853 854 867
* 176 6
= 869 1
+ 58 6
* 176 5
+ 872 176
= 873 1
+ 60 6
+ 69 5
+ 876 176
= 877 1
+ 60 5
s 879
+ 876 17
s 881
= 882 1
+ 618 1
s 884
+ 620 5
s 886
= 887 1
+ 618 120
+ 620 6
= 890 307
refl 889
law 892
subst 891 618 573 630 893
= 1 890
addS 618 1
law 896
subst 895 889 885 897 893
subst 888 889 847 894 898
= 882 120
+ 876 1
+ 635 5
= 901 902
+ 607 5
+ 904 1
+ 761 5
= 905 906
all 907
spec 29 59 149
spec 908 1 909
spec 903 5 910
refl 880
law 912
subst 900 879 884 911 913
subst 883 885 847 899 914
addS 60 5
law 916
subst 878 880 847 915 917
= 873 312
refl 871
law 920
subst 919 58 60 149 921
subst 874 875 847 918 922
mulS 6 1
law 924
subst 870 871 847 923 925
intro 926
gen 927
mp 850 868 928
gen 929
mp 63 845 930
intro 931
* 51 120
= 933 120
imp 56 934
all 935
* 51 0
= 937 0
ind 56
mul0 51
law 940
mp 938 939 941
* 51 6
= 943 1
+ 55 51
* 51 5
+ 946 51
= 947 1
+ 55 0
s 949
+ 946 0
s 951
= 952 1
s 55
s 946
= 955 120
refl 954
law 957
subst 956 55 1 149 958
= 952 120
add0 55
law 961
refl 950
law 963
subst 960 949 55 962 964
subst 953 954 120 959 965
addS 55 0
law 967
subst 948 950 120 966 968
mulS 51 1
law 970
subst 944 945 120 969 971
intro 972
gen 973
mp 936 942 974
mp 57 932 975
intro 976
* 5 51
= 978 1
+ 579 1
+ 586 5
= 981 1
spec 3 1 149
= 981 13
refl 980
law 985
subst 984 579 0 591 986
subst 982 2 1 983 987
mulS 1 0
law 989
subst 979 980 1 988 990
gen 991
mp 54 977 992
intro 993
* 0 120
= 995 0
imp 49 996
all 997
* 0 0
= 999 0
ind 49
mul0 0
law 1002
mp 1000 1001 1003
* 0 6
= 1005 1
+ 48 0
+ 816 0
= 1008 1
add0 48
law 1010
subst 1009 48 0 149 1011
mulS 0 1
law 1013
subst 1006 1007 0 1012 1014
intro 1015
gen 1016
mp 998 1004 1017
mp 50 994 1018
intro 1019
= 98 25
= 97 17
imp 1021 1022
= 217 8
= 166 5
imp 1024 1025
all 1026
spec 40 17 149
spec 1027 5 1028
spec 1023 1 1029
= 493 1
+ 5 97
= 1032 1
spec 14 5 398
subst 1033 13 8 1034 149
= 98 786
spec 15 17 149
spec 1036 1 1037
subst 1031 42 8 1035 1038
mp 36 1030 1039
intro 1040
gen 1041
gen 1042
gen 1043
mp 47 1020 1044
intro 1045
+ 17 120
= 1047 304
imp 1048 37
imp 38 1049
all 1050
= 305 308
imp 1052 88
ind 38
= 17 1
subst 563 308 1 405 149
subst 1055 305 1 1056 330
intro 1057
mp 1053 1054 1058
s 25
= 1060 9
inj 25 8
law 1062
s 493
= 1064 1
+ 97 6
= 1066 1
subst 1067 304 9 797 149
= 1 1066
addS 17 1
law 1070
refl 1047
law 1072
subst 1069 1047 1060 1071 1073
subst 1065 1047 9 1068 1074
mp 1061 1063 1075
mp 36 149 1076
intro 1077
intro 1078
gen 1079
mp 1051 1059 1080
gen 1081
gen 1082
mp 41 1046 1083
intro 1084
+ 97 18
= 1086 1
+ 666 5
= 1088 1
+ 510 1
+ 17 97
+ 1091 1
+ 17 98
= 1092 1093
spec 496 17 497
spec 1094 1 1095
= 1088 13
spec 1036 5 1037
refl 19
law 1099
subst 1097 18 510 1098 1100
subst 1089 1090 31 1096 1101
= 1 1088
+ 666 1
+ 97 25
= 1104 1105
= 467 444
all 1107
spec 23 17 149
spec 1108 5 1109
spec 1106 1 1110
subst 1103 19 20 1111 1100
subst 1087 19 31 1102 1112
gen 1113
gen 1114
gen 1115
mp 35 1085 1116
intro 1117
+ 17 13
+ 493 17
= 1 1120
spec 1108 1 1109
spec 495 5 1122
refl 26
law 1124
subst 1121 26 1119 1123 1125
= 1086 98
refl 20
law 1128
subst 1127 8 13 345 1129
subst 1087 1119 26 1126 1130
subst 1089 20 26 1131 1111
gen 1132
gen 1133
gen 1134
mp 30 1118 1135
intro 1136
+ 18 120
+ 17 304
= 1138 1139
imp 21 1140
all 1141
+ 8 0
+ 5 308
= 1143 1144
ind 21
+ 18 0
= 1147 1
= 18 25
= 1 305
refl 308
law 1151
subst 1150 308 1 405 1152
refl 8
law 1154
subst 1149 1 308 1153 1155
add0 8
law 1157
subst 1148 8 1144 1156 1158
mp 1145 1146 1159
+ 666 6
= 1161 1
s 19
s 1088
= 1164 1
s 20
s 1086
= 1167 1
+ 17 9
+ 97 746
= 1170 98
= 1 320
subst 1172 304 9 797 417
refl 1169
law 1174
subst 1171 9 304 1173 1175
= 1 1170
addS 17 8
law 1178
subst 1177 1169 1166 1179 1175
subst 1168 1169 1139 1176 1180
= 1164 120
refl 1163
law 1183
subst 1182 19 20 149 1184
subst 1165 1166 1139 1181 1185
addS 18 1
law 1187
subst 1162 1163 1139 1186 1188
intro 1189
gen 1190
mp 1142 1160 1191
gen 1192
gen 1193
mp 24 1137 1194
intro 1195
+ 120 5
= 304 1197
imp 14 1198
all 1199
= 308 2
ind 14
+ 0 5
= 1 1203
refl 2
law 1205
subst 1204 2 1 983 1206
subst 561 1 2 1207 405
mp 1201 1202 1208
= 746 1
s 13
+ 6 17
= 1 1212
spec 11 1 149
spec 10 5 1214
refl 1197
law 1216
subst 1213 1197 1211 1215 1217
= 746 120
refl 9
law 1220
subst 1219 8 13 149 1221
subst 1210 1211 1197 1218 1222
subst 321 9 1197 1223 797
intro 1224
gen 1225
mp 1200 1209 1226
gen 1227
mp 16 1196 1228
intro 1229
+ 6 120
s 304
= 1231 1232
imp 10 1233
all 1234
+ 120 0
= 1236 402
ind 10
+ 6 0
= 1239 1
subst 268 1 308 1153 293
add0 120
law 1242
subst 1240 120 402 1241 1243
mp 1237 1238 1244
+ 176 6
= 1246 1
s 7
s 322
= 1249 1
s 9
s 746
= 1252 120
refl 1251
law 1254
subst 1253 9 304 1173 1255
= 1249 120
refl 1248
law 1258
subst 1257 7 9 149 1259
subst 1250 1251 1232 1256 1260
addS 6 1
law 1262
subst 1247 1248 1232 1261 1263
intro 1264
gen 1265
mp 1235 1245 1266
gen 1267
mp 12 1230 1268
intro 1269
+ 0 120
= 1271 120
imp 3 1272
all 1273
+ 0 0
= 1275 0
ind 3
add0 0
law 1278
mp 1276 1277 1279
+ 0 6
= 1281 1
s 2
s 1203
= 1284 120
refl 1283
law 1286
subst 1285 2 1 149 1287
addS 0 1
law 1289
subst 1282 1283 120 1288 1290
intro 1291
gen 1292
mp 1274 1280 1293
mp 4 1270 1294"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((n0 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)) → (((n1 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))) → (((n1 = 0) → False) → ((((n0 = 0) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False)) → False))) → (((((n1 = 0) → False) → ((((n0 = 0) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False)) → False)) → (∀ n2 : Nat, ((((n0 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)) → (((n1 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))) → (((n1 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))) → (((n1 = 0) → False) → (((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((((n1 = 0) → False) → (((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n0 + n2) = n1)))) → (∀ n2 : Nat, ((((n0 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))) → (((n1 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))))) :=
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
