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
v n1
= 3 1
bot
imp 4 5
s 3
s 7
+ 8 0
v n2
= 9 10
imp 11 5
all 12
imp 13 5
imp 6 14
all 15
imp 2 16
imp 16 2
imp 18 5
imp 17 19
imp 20 5
all 21"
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
= 8 6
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
= 5 0
imp 119 89
s 6
+ 121 1
= 122 17
imp 123 89
all 124
imp 125 89
imp 120 126
all 127
= 1 0
imp 128 129
imp 129 128
hyp
mp 119 132 132
intro 133
dne 134
intro 135
gen 136
intro 137
mp 131 132 138
= 122 6
imp 140 89
all 141
imp 142 89
s 1
spec 117 144 132
= 122 5
imp 146 89
all 147
imp 148 89
s 17
s 150
+ 151 1
= 152 17
imp 153 89
all 154
imp 155 89
= 152 5
imp 157 89
all 158
imp 159 89
imp 103 160
imp 156 161
s 94
s 163
+ 164 1
= 165 17
imp 166 89
all 167
imp 168 89
= 165 5
imp 170 89
all 171
imp 172 89
imp 103 173
imp 169 174
all 175
s 144
spec 111 177 132
spec 176 1 178
spec 162 144 179
imp 129 89
spec 127 1 132
mp 181 182 132
mp 149 180 183
spec 92 1 132
mp 92 184 185
mp 143 145 186
intro 187
dne 188
intro 189
mp 130 139 190
intro 191
gen 192
intro 193
= 144 0
nz 1
law 196
+ 5 144
+ 5 0
= 198 199
+ 1 6
+ 1 0
= 201 202
= 6 0
imp 203 204
+ 1 150
= 206 13
= 150 5
imp 207 208
all 209
spec 46 144 132
spec 210 0 211
spec 205 5 212
+ 17 6
= 214 1
+ 150 5
= 216 1
+ 17 0
= 1 218
add0 5
law 220
refl 199
law 222
subst 219 199 5 221 223
subst 217 5 199 224 132
+ 51 13
= 1 216
+ 51 5
+ 228 1
+ 51 17
+ 230 5
= 231 1
+ 51 8
+ 51 18
+ 51 1
= 234 235
= 25 42
spec 15 5 132
spec 237 1 238
refl 233
law 240
subst 236 8 13 239 241
+ 230 1
+ 51 25
= 243 244
= 229 233
all 246
spec 23 51 132
spec 247 5 248
spec 245 1 249
subst 232 233 226 242 250
= 216 13
= 150 1
+ 5 51
spec 237 51 238
+ 17 51
= 1 256
= 256 1
s 199
s 218
= 260 144
refl 259
law 262
subst 261 199 5 221 263
addS 5 0
law 265
subst 258 259 6 264 266
refl 254
law 268
subst 257 254 6 267 269
subst 253 254 228 255 270
refl 7
law 272
subst 252 6 228 271 273
subst 217 229 226 251 274
subst 227 7 226 275 273
+ 5 235
+ 17 228
= 278 1
+ 17 235
= 280 244
+ 94 8
+ 5 95
= 282 283
all 284
spec 34 5 132
spec 285 51 286
spec 281 1 287
subst 279 233 226 242 288
= 214 25
= 6 1
+ 1 51
spec 15 1 132
spec 14 51 293
= 1 254
= 254 1
s 202
= 259 144
add0 1
law 299
refl 297
law 301
subst 298 202 1 300 302
addS 1 0
law 304
subst 296 297 144 303 305
refl 292
law 307
subst 295 292 144 306 308
subst 291 292 235 294 309
refl 198
law 311
subst 290 144 235 310 312
subst 215 277 226 289 313
subst 215 226 7 276 314
subst 215 7 199 225 315
mp 200 213 316
mp 195 197 317
mp 89 132 318
intro 319
gen 320
mp 115 132 321
intro 322
dne 323
intro 324
gen 325
mp 118 194 326
intro 327
v n4
+ 329 1
= 330 17
imp 331 89
all 332
imp 333 89
v n5
+ 335 1
= 336 94
imp 337 89
all 338
imp 339 89
+ 329 8
= 341 17
spec 338 8 132
+ 335 18
= 344 1
= 1 94
+ 329 5
= 1 347
refl 95
law 349
subst 348 95 17 132 350
refl 17
law 352
subst 346 17 95 351 353
= 344 13
= 1 329
+ 335 17
= 1 357
refl 347
law 359
subst 358 347 94 132 360
refl 94
law 362
subst 356 94 347 361 363
+ 5 329
+ 1 365
+ 347 1
+ 357 5
= 1 368
= 368 1
+ 365 1
+ 17 335
+ 372 5
= 373 1
+ 1 329
+ 5 375
spec 285 1 286
spec 32 329 377
+ 5 330
+ 335 5
+ 17 380
= 381 25
+ 1 335
= 336 383
spec 15 329 132
spec 384 1 385
refl 379
law 387
subst 382 330 375 386 388
+ 372 1
+ 17 336
= 390 391
+ 94 5
+ 393 1
= 394 282
all 395
spec 23 5 132
spec 396 329 397
spec 392 1 398
subst 374 379 376 389 399
subst 374 376 366 378 400
= 368 13
spec 384 5 385
refl 367
law 404
subst 402 347 365 403 405
subst 370 371 366 401 406
subst 369 367 366 407 405
+ 329 13
+ 5 17
+ 335 410
= 411 1
+ 1 347
+ 5 357
= 414 8
refl 413
law 416
subst 415 347 365 403 417
+ 335 8
+ 5 336
= 419 420
v n6
+ 422 8
+ 422 1
+ 5 424
= 423 425
all 426
spec 34 329 132
spec 427 1 428
spec 421 5 429
subst 412 413 366 418 430
= 344 336
refl 341
law 433
subst 432 8 13 239 434
subst 345 409 366 431 435
subst 345 366 367 408 436
subst 355 347 94 364 437
subst 345 95 17 354 438
mp 342 343 439
intro 440
mp 340 132 441
intro 442
gen 443
mp 98 132 444
intro 445
dne 446
mp 334 132 447
intro 448
gen 449
mp 98 132 450
intro 451
dne 452
intro 453
intro 454
gen 455
gen 456
gen 457
mp 112 328 458
intro 459
= 292 144
spec 90 51 132
= 1 6
refl 144
law 464
subst 463 144 235 310 465
subst 296 235 144 466 294
mp 461 462 467
intro 468
gen 469
mp 93 460 470
intro 471
* 69 144
* 5 144
* 17 474
= 473 475
imp 84 476
all 477
* 59 0
* 1 0
* 5 480
= 479 481
ind 84
* 69 0
= 484 1
= 0 1
* 5 0
* 17 0
= 488 70
= 1 487
mul0 1
law 491
refl 480
law 493
subst 490 480 0 492 494
refl 487
law 496
subst 489 0 480 495 497
= 1 488
mul0 5
law 500
subst 499 487 0 501 497
subst 486 487 481 498 502
mul0 59
law 504
subst 485 0 481 503 505
mp 482 483 506
* 94 17
* 508 6
= 509 1
+ 82 69
* 508 5
+ 512 508
= 513 1
+ 83 69
* 94 69
+ 516 508
= 517 1
+ 59 5
* 17 519
+ 69 17
* 94 521
* 94 1
= 522 523
* 17 6
= 1 525
mulS 5 1
law 527
refl 474
law 529
subst 526 474 519 528 530
refl 520
law 532
subst 524 519 474 531 533
= 1 522
+ 69 1
* 94 536
+ 516 523
= 537 538
* 329 8
* 329 5
* 329 1
+ 541 542
= 540 543
all 544
spec 74 17 132
spec 545 59 546
spec 539 5 547
subst 535 520 515 548 533
subst 518 520 475 534 549
+ 1 508
= 513 551
refl 511
law 553
subst 552 82 83 132 554
subst 514 515 475 550 555
mulS 69 1
law 557
subst 510 511 475 556 558
intro 559
gen 560
mp 478 507 561
gen 562
gen 563
mp 87 472 564
intro 565
+ 94 17
* 567 5
= 568 1
* 1 18
* 5 567
= 571 1
* 1 17
+ 573 64
* 5 94
* 5 17
+ 575 576
= 577 1
+ 70 64
* 94 5
+ 580 576
+ 580 1
= 581 582
spec 66 1 132
spec 65 5 584
refl 579
law 586
subst 583 64 59 585 587
+ 1 576
= 577 589
spec 65 17 584
refl 574
law 592
subst 590 573 70 591 593
subst 578 579 77 588 594
* 5 95
+ 575 59
= 596 597
spec 74 1 132
spec 73 17 599
spec 598 5 600
subst 572 574 77 595 601
* 567 1
* 1 567
= 603 604
spec 66 18 132
spec 605 1 606
subst 569 570 77 602 607
gen 608
gen 609
gen 610
mp 81 566 611
intro 612
* 17 198
* 17 144
+ 69 615
= 614 616
imp 72 617
all 618
* 5 202
+ 59 487
= 620 621
ind 72
* 17 199
= 624 1
= 69 1
+ 59 0
+ 69 0
= 628 536
refl 627
law 630
subst 629 0 487 502 631
= 1 628
add0 59
law 634
subst 633 627 59 635 631
subst 626 627 621 632 636
= 624 70
refl 620
law 639
subst 638 202 1 300 640
subst 625 59 621 637 641
mp 622 623 642
* 94 214
= 644 1
* 17 9
s 18
* 94 647
= 648 1
+ 68 17
* 94 18
+ 651 94
= 652 1
+ 71 17
+ 508 580
+ 655 94
= 656 1
+ 70 17
+ 69 658
+ 580 94
+ 508 660
+ 508 1
= 661 662
* 94 6
= 1 664
mulS 17 1
law 666
refl 615
law 668
subst 665 615 658 667 669
refl 659
law 671
subst 663 658 615 670 672
+ 655 1
+ 508 582
= 674 675
* 329 94
+ 677 5
+ 678 1
+ 677 8
= 679 680
all 681
spec 23 69 132
spec 682 70 683
spec 676 17 684
subst 657 659 616 673 685
+ 1 94
= 652 687
refl 650
law 689
subst 688 68 71 132 690
subst 653 654 616 686 691
mulS 17 8
law 693
subst 649 650 616 692 694
= 644 523
addS 5 1
law 697
refl 614
law 699
subst 696 198 9 698 700
subst 645 646 616 695 701
intro 702
gen 703
mp 619 643 704
gen 705
gen 706
mp 75 613 707
intro 708
* 144 5
= 474 710
imp 65 711
all 712
= 480 48
ind 65
= 487 1
* 0 5
= 1 717
spec 49 1 132
refl 48
law 720
subst 718 48 0 719 721
subst 716 0 48 722 492
mp 714 715 723
= 525 1
= 521 1
+ 64 5
* 6 17
= 1 728
spec 62 1 132
spec 61 5 730
refl 710
law 732
subst 729 710 727 731 733
= 521 42
refl 519
law 736
subst 735 59 64 132 737
subst 726 727 710 734 738
subst 725 519 710 739 528
intro 740
gen 741
mp 713 724 742
gen 743
mp 67 709 744
intro 745
* 6 144
+ 474 144
= 747 748
imp 61 749
all 750
* 144 0
+ 480 0
= 752 753
ind 61
* 6 0
= 756 1
+ 487 0
= 1 758
add0 480
law 760
refl 753
law 762
subst 759 753 480 761 763
subst 486 480 753 764 495
mul0 144
law 766
subst 757 0 753 765 767
mp 754 755 768
* 150 6
= 770 1
+ 58 6
* 150 5
+ 773 150
= 774 1
+ 60 6
+ 69 5
+ 777 150
= 778 1
+ 60 5
s 780
+ 777 17
s 782
= 783 1
+ 519 1
s 785
+ 521 5
s 787
= 788 1
+ 519 144
+ 521 6
= 791 201
refl 790
law 793
subst 792 519 474 531 794
= 1 791
addS 519 1
law 797
subst 796 790 786 798 794
subst 789 790 748 795 799
= 783 144
+ 777 1
+ 536 5
= 802 803
+ 508 5
+ 805 1
+ 662 5
= 806 807
all 808
spec 29 59 132
spec 809 1 810
spec 804 5 811
refl 781
law 813
subst 801 780 785 812 814
subst 784 786 748 800 815
addS 60 5
law 817
subst 779 781 748 816 818
= 774 206
refl 772
law 821
subst 820 58 60 132 822
subst 775 776 748 819 823
mulS 6 1
law 825
subst 771 772 748 824 826
intro 827
gen 828
mp 751 769 829
gen 830
mp 63 746 831
intro 832
* 51 144
= 834 144
imp 56 835
all 836
* 51 0
= 838 0
ind 56
mul0 51
law 841
mp 839 840 842
* 51 6
= 844 1
+ 55 51
* 51 5
+ 847 51
= 848 1
+ 55 0
s 850
+ 847 0
s 852
= 853 1
s 55
s 847
= 856 144
refl 855
law 858
subst 857 55 1 132 859
= 853 144
add0 55
law 862
refl 851
law 864
subst 861 850 55 863 865
subst 854 855 144 860 866
addS 55 0
law 868
subst 849 851 144 867 869
mulS 51 1
law 871
subst 845 846 144 870 872
intro 873
gen 874
mp 837 843 875
mp 57 833 876
intro 877
* 5 51
= 879 1
+ 480 1
+ 487 5
= 882 1
spec 3 1 132
= 882 13
refl 881
law 886
subst 885 480 0 492 887
subst 883 2 1 884 888
mulS 1 0
law 890
subst 880 881 1 889 891
gen 892
mp 54 878 893
intro 894
* 0 144
= 896 0
imp 49 897
all 898
* 0 0
= 900 0
ind 49
mul0 0
law 903
mp 901 902 904
* 0 6
= 906 1
+ 48 0
+ 717 0
= 909 1
add0 48
law 911
subst 910 48 0 132 912
mulS 0 1
law 914
subst 907 908 0 913 915
intro 916
gen 917
mp 899 905 918
mp 50 895 919
intro 920
= 95 25
= 94 17
imp 922 923
= 330 8
= 329 5
imp 925 926
all 927
spec 40 17 132
spec 928 5 929
spec 924 1 930
= 393 1
+ 5 94
= 933 1
spec 14 5 293
subst 934 13 8 935 132
= 95 687
spec 15 17 132
spec 937 1 938
subst 932 42 8 936 939
mp 36 931 940
intro 941
gen 942
gen 943
gen 944
mp 47 921 945
intro 946
+ 17 144
= 948 198
imp 949 37
imp 38 950
all 951
= 199 202
= 5 1
imp 953 954
ind 38
= 17 1
= 218 1
subst 958 202 1 300 132
subst 957 199 1 959 224
intro 960
mp 955 956 961
s 25
= 963 9
inj 25 8
law 965
s 393
= 967 1
+ 94 6
= 969 1
subst 970 198 9 698 132
= 1 969
addS 17 1
law 973
refl 948
law 975
subst 972 948 963 974 976
subst 968 948 9 971 977
mp 964 966 978
mp 36 132 979
intro 980
intro 981
gen 982
mp 952 962 983
gen 984
gen 985
mp 41 947 986
intro 987
+ 94 18
= 989 1
+ 567 5
= 991 1
+ 410 1
+ 17 94
+ 994 1
+ 17 95
= 995 996
spec 396 17 397
spec 997 1 998
= 991 13
spec 937 5 938
refl 19
law 1002
subst 1000 18 410 1001 1003
subst 992 993 31 999 1004
= 1 991
+ 567 1
+ 94 25
= 1007 1008
= 367 341
all 1010
spec 23 17 132
spec 1011 5 1012
spec 1009 1 1013
subst 1006 19 20 1014 1003
subst 990 19 31 1005 1015
gen 1016
gen 1017
gen 1018
mp 35 988 1019
intro 1020
+ 17 13
+ 393 17
= 1 1023
spec 1011 1 1012
spec 395 5 1025
refl 26
law 1027
subst 1024 26 1022 1026 1028
= 989 95
refl 20
law 1031
subst 1030 8 13 239 1032
subst 990 1022 26 1029 1033
subst 992 20 26 1034 1014
gen 1035
gen 1036
gen 1037
mp 30 1021 1038
intro 1039
+ 18 144
+ 17 198
= 1041 1042
imp 21 1043
all 1044
+ 8 0
+ 5 202
= 1046 1047
ind 21
+ 18 0
= 1050 1
= 18 25
= 1 199
refl 202
law 1054
subst 1053 202 1 300 1055
refl 8
law 1057
subst 1052 1 202 1056 1058
add0 8
law 1060
subst 1051 8 1047 1059 1061
mp 1048 1049 1062
+ 567 6
= 1064 1
s 19
s 991
= 1067 1
s 20
s 989
= 1070 1
+ 17 9
+ 94 647
= 1073 95
= 1 214
subst 1075 198 9 698 312
refl 1072
law 1077
subst 1074 9 198 1076 1078
= 1 1073
addS 17 8
law 1081
subst 1080 1072 1069 1082 1078
subst 1071 1072 1042 1079 1083
= 1067 144
refl 1066
law 1086
subst 1085 19 20 132 1087
subst 1068 1069 1042 1084 1088
addS 18 1
law 1090
subst 1065 1066 1042 1089 1091
intro 1092
gen 1093
mp 1045 1063 1094
gen 1095
gen 1096
mp 24 1040 1097
intro 1098
+ 144 5
= 198 1100
imp 14 1101
all 1102
= 202 2
ind 14
= 199 1
+ 0 5
= 1 1107
refl 2
law 1109
subst 1108 2 1 884 1110
subst 1106 1 2 1111 300
mp 1104 1105 1112
= 647 1
s 13
+ 6 17
= 1 1116
spec 11 1 132
spec 10 5 1118
refl 1100
law 1120
subst 1117 1100 1115 1119 1121
= 647 144
refl 9
law 1124
subst 1123 8 13 132 1125
subst 1114 1115 1100 1122 1126
subst 215 9 1100 1127 698
intro 1128
gen 1129
mp 1103 1113 1130
gen 1131
mp 16 1099 1132
intro 1133
+ 6 144
s 198
= 1135 1136
imp 10 1137
all 1138
+ 144 0
= 1140 297
ind 10
+ 6 0
= 1143 1
= 6 144
subst 1145 1 202 1056 465
add0 144
law 1147
subst 1144 144 297 1146 1148
mp 1141 1142 1149
+ 150 6
= 1151 1
s 7
s 216
= 1154 1
s 9
s 647
= 1157 144
refl 1156
law 1159
subst 1158 9 198 1076 1160
= 1154 144
refl 1153
law 1163
subst 1162 7 9 132 1164
subst 1155 1156 1136 1161 1165
addS 6 1
law 1167
subst 1152 1153 1136 1166 1168
intro 1169
gen 1170
mp 1139 1150 1171
gen 1172
mp 12 1134 1173
intro 1174
+ 0 144
= 1176 144
imp 3 1177
all 1178
+ 0 0
= 1180 0
ind 3
add0 0
law 1183
mp 1181 1182 1184
+ 0 6
= 1186 1
s 2
s 1107
= 1189 144
refl 1188
law 1191
subst 1190 2 1 132 1192
addS 0 1
law 1194
subst 1187 1188 144 1193 1195
intro 1196
gen 1197
mp 1179 1185 1198
mp 4 1175 1199"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((n0 = 0) → (∀ n1 : Nat, (((n0 = 0) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = n0) → False)) → False)))) → (((∀ n1 : Nat, (((n0 = 0) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = n0) → False)) → False))) → (n0 = 0)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → (∀ n1 : Nat, (((n0 = 0) → False) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = n0))))) ∧ ((∀ n1 : Nat, (((n0 = 0) → False) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = n0)))) → (n0 = 0)))) :=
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
