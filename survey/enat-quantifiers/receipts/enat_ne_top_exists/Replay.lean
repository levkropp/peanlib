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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 0
v n1
= 5 6
imp 7 3
all 8
imp 9 3
imp 4 10
imp 10 4
imp 12 3
imp 11 13
imp 14 3
all 15"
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
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
+ 51 1
= 149 6
imp 150 89
all 151
imp 152 89
all 153
= 142 5
imp 155 89
all 156
imp 157 89
imp 158 141
imp 141 158
hyp
spec 147 1 161
mp 141 162 161
= 142 17
imp 164 89
all 165
imp 166 89
spec 165 1 161
= 1 17
refl 5
law 170
subst 169 5 142 161 171
mp 155 168 172
intro 173
mp 167 161 174
intro 175
gen 176
mp 145 163 177
intro 178
dne 179
intro 180
mp 160 161 181
= 5 0
imp 183 89
= 142 0
= 0 142
= 149 5
imp 187 89
all 188
imp 189 89
= 0 1
imp 191 89
imp 190 192
spec 138 0 161
spec 193 142 194
spec 153 1 161
mp 153 195 196
= 1 6
refl 142
law 199
subst 198 142 0 161 200
mp 186 197 201
intro 202
= 6 1
subst 204 5 0 161 161
mp 185 203 205
intro 206
mp 184 161 207
intro 208
gen 209
mp 157 161 210
intro 211
dne 212
intro 213
mp 159 182 214
intro 215
gen 216
intro 217
imp 92 153
spec 124 0 161
spec 219 1 220
spec 92 1 161
mp 92 221 222
gen 223
mp 154 218 224
intro 225
imp 185 89
= 6 142
imp 228 89
all 229
imp 230 89
imp 227 231
imp 147 232
all 233
= 0 0
imp 235 89
imp 186 89
all 237
imp 238 89
imp 236 239
ind 147
refl 0
law 242
mp 235 161 243
intro 244
dne 245
intro 246
mp 240 241 247
= 142 142
spec 229 1 161
mp 249 250 200
intro 251
intro 252
intro 253
gen 254
mp 234 248 255
mp 148 226 256
intro 257
= 118 17
imp 259 89
all 260
imp 261 89
spec 130 5 161
= 8 17
imp 264 89
all 265
imp 266 89
s 102
+ 268 1
= 269 17
imp 270 89
all 271
imp 272 89
= 269 5
imp 274 89
all 275
imp 276 89
imp 98 277
imp 273 278
v n4
s 280
+ 281 1
= 282 17
imp 283 89
all 284
imp 285 89
= 282 5
imp 287 89
all 288
imp 289 89
imp 98 290
imp 286 291
all 292
spec 115 6 161
spec 293 1 294
spec 279 5 295
mp 135 296 161
= 1 5
spec 100 1 161
spec 99 5 299
subst 169 5 1 161 171
mp 298 300 301
mp 267 297 302
mp 262 263 303
intro 304
intro 305
gen 306
gen 307
mp 139 258 308
intro 309
nz 1
law 311
+ 5 142
+ 5 0
= 313 314
+ 1 6
+ 1 0
= 316 317
= 6 0
imp 318 319
+ 1 117
= 321 13
= 117 5
imp 322 323
all 324
spec 46 142 161
spec 325 0 326
spec 320 5 327
+ 17 6
= 329 1
+ 117 5
= 331 1
+ 17 0
= 1 333
add0 5
law 335
refl 314
law 337
subst 334 314 5 336 338
subst 332 5 314 339 161
+ 51 13
= 1 331
+ 51 5
+ 343 1
+ 51 17
+ 345 5
= 346 1
+ 51 8
+ 51 18
= 349 149
= 25 42
spec 15 5 161
spec 351 1 352
refl 348
law 354
subst 350 8 13 353 355
+ 345 1
+ 51 25
= 357 358
= 344 348
all 360
spec 23 51 161
spec 361 5 362
spec 359 1 363
subst 347 348 341 356 364
= 331 13
= 117 1
+ 5 51
spec 351 51 352
+ 17 51
= 1 370
= 370 1
s 314
s 333
= 374 142
refl 373
law 376
subst 375 314 5 336 377
addS 5 0
law 379
subst 372 373 6 378 380
refl 368
law 382
subst 371 368 6 381 383
subst 367 368 343 369 384
refl 7
law 386
subst 366 6 343 385 387
subst 332 344 341 365 388
subst 342 7 341 389 387
+ 5 149
+ 17 343
= 392 1
+ 17 149
= 394 358
+ 102 8
+ 5 103
= 396 397
all 398
spec 34 5 161
spec 399 51 400
spec 395 1 401
subst 393 348 341 356 402
= 329 25
+ 1 51
spec 15 1 161
spec 14 51 406
= 1 368
= 368 1
s 317
= 373 142
add0 1
law 412
refl 410
law 414
subst 411 317 1 413 415
addS 1 0
law 417
subst 409 410 142 416 418
refl 405
law 420
subst 408 405 142 419 421
subst 204 405 149 407 422
refl 313
law 424
subst 404 142 149 423 425
subst 330 391 341 403 426
subst 330 341 7 390 427
subst 330 7 314 340 428
mp 315 328 429
mp 185 312 430
mp 89 161 431
intro 432
gen 433
mp 128 161 434
intro 435
dne 436
intro 437
gen 438
mp 131 310 439
intro 440
= 269 117
imp 442 89
all 443
imp 444 89
spec 443 1 161
+ 268 5
= 447 142
+ 102 5
= 1 449
refl 25
law 451
subst 450 25 5 161 452
subst 169 5 25 453 171
= 447 1
+ 51 42
s 25
s 449
= 1 458
= 458 1
+ 42 51
+ 5 102
+ 462 51
= 463 1
+ 1 345
= 391 348
spec 34 1 161
spec 33 51 467
spec 466 17 468
+ 1 370
+ 102 51
+ 5 471
= 472 8
+ 1 102
= 103 474
spec 15 17 161
spec 475 51 476
refl 470
law 478
subst 473 370 345 477 479
+ 462 1
= 481 397
spec 23 1 161
spec 22 17 483
spec 482 51 484
subst 464 470 465 480 485
subst 464 465 456 469 486
s 42
= 1 463
+ 42 0
s 490
+ 462 0
s 492
= 493 142
add0 42
law 495
refl 491
law 497
subst 494 490 42 496 498
addS 42 0
law 500
subst 464 491 488 499 501
refl 461
law 503
subst 489 461 488 502 504
= 458 142
spec 475 1 476
refl 457
law 508
subst 506 25 42 507 509
subst 460 488 461 505 510
subst 460 461 456 487 511
subst 459 457 456 512 509
+ 51 102
+ 514 5
= 515 1
+ 51 449
= 517 149
refl 358
law 519
subst 518 25 42 507 520
+ 514 1
+ 51 103
= 522 523
spec 361 17 362
spec 524 1 525
subst 516 358 456 521 526
= 447 13
= 268 1
= 1 471
= 471 1
+ 102 0
s 532
= 533 142
add0 17
law 535
refl 374
law 537
subst 534 333 17 536 538
addS 17 0
law 540
subst 531 374 117 539 541
refl 370
law 543
subst 530 370 117 542 544
subst 529 370 345 477 545
refl 118
law 547
subst 528 117 345 546 548
subst 455 357 456 527 549
subst 455 456 457 513 550
subst 448 25 5 454 551
mp 119 446 552
intro 553
mp 445 161 554
intro 555
gen 556
mp 97 161 557
intro 558
dne 559
intro 560
gen 561
gen 562
mp 125 441 563
intro 564
+ 280 1
= 566 17
imp 567 89
all 568
imp 569 89
v n5
+ 571 1
= 572 102
imp 573 89
all 574
imp 575 89
+ 280 8
= 577 17
spec 574 8 161
+ 571 18
= 580 1
= 1 102
+ 280 5
= 1 583
refl 103
law 585
subst 584 103 17 161 586
refl 17
law 588
subst 582 17 103 587 589
= 580 13
= 1 280
+ 571 17
= 1 593
refl 583
law 595
subst 594 583 102 161 596
refl 102
law 598
subst 592 102 583 597 599
+ 5 280
+ 1 601
+ 583 1
+ 593 5
= 1 604
= 604 1
+ 601 1
+ 17 571
+ 608 5
= 609 1
+ 1 280
+ 5 611
spec 399 1 400
spec 32 280 613
+ 5 566
+ 571 5
+ 17 616
= 617 25
+ 1 571
= 572 619
spec 15 280 161
spec 620 1 621
refl 615
law 623
subst 618 566 611 622 624
+ 608 1
+ 17 572
= 626 627
+ 449 1
= 629 396
all 630
spec 23 5 161
spec 631 280 632
spec 628 1 633
subst 610 615 612 625 634
subst 610 612 602 614 635
= 604 13
spec 620 5 621
refl 603
law 639
subst 637 583 601 638 640
subst 606 607 602 636 641
subst 605 603 602 642 640
+ 280 13
+ 5 17
+ 571 645
= 646 1
+ 1 583
+ 5 593
= 649 8
refl 648
law 651
subst 650 583 601 638 652
+ 571 8
+ 5 572
= 654 655
v n6
+ 657 8
+ 657 1
+ 5 659
= 658 660
all 661
spec 34 280 161
spec 662 1 663
spec 656 5 664
subst 647 648 602 653 665
= 580 572
refl 577
law 668
subst 667 8 13 353 669
subst 581 644 602 666 670
subst 581 602 603 643 671
subst 591 583 102 600 672
subst 581 103 17 590 673
mp 578 579 674
intro 675
mp 576 161 676
intro 677
gen 678
mp 106 161 679
intro 680
dne 681
mp 570 161 682
intro 683
gen 684
mp 106 161 685
intro 686
dne 687
intro 688
intro 689
gen 690
gen 691
gen 692
mp 116 565 693
intro 694
= 314 1
spec 96 0 161
= 333 1
subst 698 5 1 161 336
mp 696 697 699
intro 700
intro 701
gen 702
gen 703
mp 101 695 704
intro 705
spec 90 1 161
spec 3 1 161
mp 3 707 708
intro 709
gen 710
mp 93 706 711
intro 712
* 69 142
* 5 142
* 17 715
= 714 716
imp 84 717
all 718
* 59 0
* 1 0
* 5 721
= 720 722
ind 84
* 69 0
= 725 1
* 5 0
* 17 0
= 728 70
= 1 727
mul0 1
law 731
refl 721
law 733
subst 730 721 0 732 734
refl 727
law 736
subst 729 0 721 735 737
= 1 728
mul0 5
law 740
subst 739 727 0 741 737
subst 191 727 722 738 742
mul0 59
law 744
subst 726 0 722 743 745
mp 723 724 746
* 102 17
* 748 6
= 749 1
+ 82 69
* 748 5
+ 752 748
= 753 1
+ 83 69
* 102 69
+ 756 748
= 757 1
+ 59 5
* 17 759
+ 69 17
* 102 761
* 102 1
= 762 763
* 17 6
= 1 765
mulS 5 1
law 767
refl 715
law 769
subst 766 715 759 768 770
refl 760
law 772
subst 764 759 715 771 773
= 1 762
+ 69 1
* 102 776
+ 756 763
= 777 778
* 280 8
* 280 5
* 280 1
+ 781 782
= 780 783
all 784
spec 74 17 161
spec 785 59 786
spec 779 5 787
subst 775 760 755 788 773
subst 758 760 716 774 789
+ 1 748
= 753 791
refl 751
law 793
subst 792 82 83 161 794
subst 754 755 716 790 795
mulS 69 1
law 797
subst 750 751 716 796 798
intro 799
gen 800
mp 719 747 801
gen 802
gen 803
mp 87 713 804
intro 805
+ 102 17
* 807 5
= 808 1
* 1 18
* 5 807
= 811 1
* 1 17
+ 813 64
* 5 102
* 5 17
+ 815 816
= 817 1
+ 70 64
* 102 5
+ 820 816
+ 820 1
= 821 822
spec 66 1 161
spec 65 5 824
refl 819
law 826
subst 823 64 59 825 827
+ 1 816
= 817 829
spec 65 17 824
refl 814
law 832
subst 830 813 70 831 833
subst 818 819 77 828 834
* 5 103
+ 815 59
= 836 837
spec 74 1 161
spec 73 17 839
spec 838 5 840
subst 812 814 77 835 841
* 807 1
* 1 807
= 843 844
spec 66 18 161
spec 845 1 846
subst 809 810 77 842 847
gen 848
gen 849
gen 850
mp 81 806 851
intro 852
* 17 313
* 17 142
+ 69 855
= 854 856
imp 72 857
all 858
* 5 317
+ 59 727
= 860 861
ind 72
* 17 314
= 864 1
= 69 1
+ 59 0
+ 69 0
= 868 776
refl 867
law 870
subst 869 0 727 742 871
= 1 868
add0 59
law 874
subst 873 867 59 875 871
subst 866 867 861 872 876
= 864 70
refl 860
law 879
subst 878 317 1 413 880
subst 865 59 861 877 881
mp 862 863 882
* 102 329
= 884 1
* 17 9
s 18
* 102 887
= 888 1
+ 68 17
* 102 18
+ 891 102
= 892 1
+ 71 17
+ 748 820
+ 895 102
= 896 1
+ 70 17
+ 69 898
+ 820 102
+ 748 900
+ 748 1
= 901 902
* 102 6
= 1 904
mulS 17 1
law 906
refl 855
law 908
subst 905 855 898 907 909
refl 899
law 911
subst 903 898 855 910 912
+ 895 1
+ 748 822
= 914 915
* 280 102
+ 917 5
+ 918 1
+ 917 8
= 919 920
all 921
spec 23 69 161
spec 922 70 923
spec 916 17 924
subst 897 899 856 913 925
= 892 474
refl 890
law 928
subst 927 68 71 161 929
subst 893 894 856 926 930
mulS 17 8
law 932
subst 889 890 856 931 933
= 884 763
addS 5 1
law 936
refl 854
law 938
subst 935 313 9 937 939
subst 885 886 856 934 940
intro 941
gen 942
mp 859 883 943
gen 944
gen 945
mp 75 853 946
intro 947
* 142 5
= 715 949
imp 65 950
all 951
= 721 48
ind 65
= 727 1
* 0 5
= 1 956
spec 49 1 161
refl 48
law 959
subst 957 48 0 958 960
subst 955 0 48 961 732
mp 953 954 962
= 765 1
= 761 1
+ 64 5
* 6 17
= 1 967
spec 62 1 161
spec 61 5 969
refl 949
law 971
subst 968 949 966 970 972
= 761 42
refl 759
law 975
subst 974 59 64 161 976
subst 965 966 949 973 977
subst 964 759 949 978 768
intro 979
gen 980
mp 952 963 981
gen 982
mp 67 948 983
intro 984
* 6 142
+ 715 142
= 986 987
imp 61 988
all 989
* 142 0
+ 721 0
= 991 992
ind 61
* 6 0
= 995 1
+ 727 0
= 1 997
add0 721
law 999
refl 992
law 1001
subst 998 992 721 1000 1002
subst 191 721 992 1003 735
mul0 142
law 1005
subst 996 0 992 1004 1006
mp 993 994 1007
* 117 6
= 1009 1
+ 58 6
* 117 5
+ 1012 117
= 1013 1
+ 60 6
+ 69 5
+ 1016 117
= 1017 1
+ 60 5
s 1019
+ 1016 17
s 1021
= 1022 1
+ 759 1
s 1024
+ 761 5
s 1026
= 1027 1
+ 759 142
+ 761 6
= 1030 316
refl 1029
law 1032
subst 1031 759 715 771 1033
= 1 1030
addS 759 1
law 1036
subst 1035 1029 1025 1037 1033
subst 1028 1029 987 1034 1038
= 1022 142
+ 1016 1
+ 776 5
= 1041 1042
+ 748 5
+ 1044 1
+ 902 5
= 1045 1046
all 1047
spec 29 59 161
spec 1048 1 1049
spec 1043 5 1050
refl 1020
law 1052
subst 1040 1019 1024 1051 1053
subst 1023 1025 987 1039 1054
addS 60 5
law 1056
subst 1018 1020 987 1055 1057
= 1013 321
refl 1011
law 1060
subst 1059 58 60 161 1061
subst 1014 1015 987 1058 1062
mulS 6 1
law 1064
subst 1010 1011 987 1063 1065
intro 1066
gen 1067
mp 990 1008 1068
gen 1069
mp 63 985 1070
intro 1071
* 51 142
= 1073 142
imp 56 1074
all 1075
* 51 0
= 1077 0
ind 56
mul0 51
law 1080
mp 1078 1079 1081
* 51 6
= 1083 1
+ 55 51
* 51 5
+ 1086 51
= 1087 1
+ 55 0
s 1089
+ 1086 0
s 1091
= 1092 1
s 55
s 1086
= 1095 142
refl 1094
law 1097
subst 1096 55 1 161 1098
= 1092 142
add0 55
law 1101
refl 1090
law 1103
subst 1100 1089 55 1102 1104
subst 1093 1094 142 1099 1105
addS 55 0
law 1107
subst 1088 1090 142 1106 1108
mulS 51 1
law 1110
subst 1084 1085 142 1109 1111
intro 1112
gen 1113
mp 1076 1082 1114
mp 57 1072 1115
intro 1116
* 5 51
= 1118 1
+ 721 1
+ 727 5
= 1121 1
= 1121 13
refl 1120
law 1124
subst 1123 721 0 732 1125
subst 1122 2 1 708 1126
mulS 1 0
law 1128
subst 1119 1120 1 1127 1129
gen 1130
mp 54 1117 1131
intro 1132
* 0 142
= 1134 0
imp 49 1135
all 1136
* 0 0
= 1138 0
ind 49
mul0 0
law 1141
mp 1139 1140 1142
* 0 6
= 1144 1
+ 48 0
+ 956 0
= 1147 1
add0 48
law 1149
subst 1148 48 0 161 1150
mulS 0 1
law 1152
subst 1145 1146 0 1151 1153
intro 1154
gen 1155
mp 1137 1143 1156
mp 50 1133 1157
intro 1158
= 103 25
= 102 17
imp 1160 1161
= 566 8
= 280 5
imp 1163 1164
all 1165
spec 40 17 161
spec 1166 5 1167
spec 1162 1 1168
= 449 1
= 462 1
spec 14 5 406
subst 1171 13 8 1172 161
subst 1170 42 8 1173 507
mp 36 1169 1174
intro 1175
gen 1176
gen 1177
gen 1178
mp 47 1159 1179
intro 1180
+ 17 142
= 1182 313
imp 1183 37
imp 38 1184
all 1185
= 314 317
imp 1187 94
ind 38
= 17 1
subst 698 317 1 413 161
subst 1190 314 1 1191 339
intro 1192
mp 1188 1189 1193
= 457 9
inj 25 8
law 1196
+ 102 6
= 1198 1
subst 1199 313 9 937 161
= 1 1198
addS 17 1
law 1202
refl 1182
law 1204
subst 1201 1182 457 1203 1205
subst 460 1182 9 1200 1206
mp 1195 1197 1207
mp 36 161 1208
intro 1209
intro 1210
gen 1211
mp 1186 1194 1212
gen 1213
gen 1214
mp 41 1181 1215
intro 1216
+ 102 18
= 1218 1
+ 807 5
= 1220 1
+ 645 1
+ 17 102
+ 1223 1
+ 17 103
= 1224 1225
spec 631 17 632
spec 1226 1 1227
= 1220 13
spec 475 5 476
refl 19
law 1231
subst 1229 18 645 1230 1232
subst 1221 1222 31 1228 1233
= 1 1220
+ 807 1
+ 102 25
= 1236 1237
= 603 577
all 1239
spec 23 17 161
spec 1240 5 1241
spec 1238 1 1242
subst 1235 19 20 1243 1232
subst 1219 19 31 1234 1244
gen 1245
gen 1246
gen 1247
mp 35 1217 1248
intro 1249
+ 17 13
+ 449 17
= 1 1252
spec 1240 1 1241
spec 630 5 1254
refl 26
law 1256
subst 1253 26 1251 1255 1257
= 1218 103
refl 20
law 1260
subst 1259 8 13 353 1261
subst 1219 1251 26 1258 1262
subst 1221 20 26 1263 1243
gen 1264
gen 1265
gen 1266
mp 30 1250 1267
intro 1268
+ 18 142
+ 17 313
= 1270 1271
imp 21 1272
all 1273
+ 8 0
+ 5 317
= 1275 1276
ind 21
+ 18 0
= 1279 1
= 18 25
= 1 314
refl 317
law 1283
subst 1282 317 1 413 1284
refl 8
law 1286
subst 1281 1 317 1285 1287
add0 8
law 1289
subst 1280 8 1276 1288 1290
mp 1277 1278 1291
+ 807 6
= 1293 1
s 19
s 1220
= 1296 1
s 20
s 1218
= 1299 1
+ 17 9
+ 102 887
= 1302 103
= 1 329
subst 1304 313 9 937 425
refl 1301
law 1306
subst 1303 9 313 1305 1307
= 1 1302
addS 17 8
law 1310
subst 1309 1301 1298 1311 1307
subst 1300 1301 1271 1308 1312
= 1296 142
refl 1295
law 1315
subst 1314 19 20 161 1316
subst 1297 1298 1271 1313 1317
addS 18 1
law 1319
subst 1294 1295 1271 1318 1320
intro 1321
gen 1322
mp 1274 1292 1323
gen 1324
gen 1325
mp 24 1269 1326
intro 1327
+ 142 5
= 313 1329
imp 14 1330
all 1331
= 317 2
ind 14
+ 0 5
= 1 1335
refl 2
law 1337
subst 1336 2 1 708 1338
subst 696 1 2 1339 413
mp 1333 1334 1340
= 887 1
s 13
+ 6 17
= 1 1344
spec 11 1 161
spec 10 5 1346
refl 1329
law 1348
subst 1345 1329 1343 1347 1349
= 887 142
refl 9
law 1352
subst 1351 8 13 161 1353
subst 1342 1343 1329 1350 1354
subst 330 9 1329 1355 937
intro 1356
gen 1357
mp 1332 1341 1358
gen 1359
mp 16 1328 1360
intro 1361
+ 6 142
s 313
= 1363 1364
imp 10 1365
all 1366
+ 142 0
= 1368 410
ind 10
+ 6 0
= 1371 1
subst 228 1 317 1285 200
add0 142
law 1374
subst 1372 142 410 1373 1375
mp 1369 1370 1376
+ 117 6
= 1378 1
s 7
s 331
= 1381 1
s 9
s 887
= 1384 142
refl 1383
law 1386
subst 1385 9 313 1305 1387
= 1381 142
refl 1380
law 1390
subst 1389 7 9 161 1391
subst 1382 1383 1364 1388 1392
addS 6 1
law 1394
subst 1379 1380 1364 1393 1395
intro 1396
gen 1397
mp 1367 1377 1398
gen 1399
mp 12 1362 1400
intro 1401
+ 0 142
= 1403 142
imp 3 1404
all 1405
+ 0 0
= 1407 0
ind 3
add0 0
law 1410
mp 1408 1409 1411
+ 0 6
= 1413 1
s 2
s 1335
= 1416 142
refl 1415
law 1418
subst 1417 2 1 161 1419
addS 0 1
law 1421
subst 1414 1415 142 1420 1422
intro 1423
gen 1424
mp 1406 1412 1425
mp 4 1402 1426"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((n0 = 0) → False) → ((∀ n1 : Nat, (((Nat.succ n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, (((Nat.succ n1) = n0) → False)) → False) → ((n0 = 0) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((n0 = 0) → False) → (∃ n1 : Nat, ((Nat.succ n1) = n0))) → ((∃ n1 : Nat, ((Nat.succ n1) = n0)) ∧ (n0 = 0))) → False)) :=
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
