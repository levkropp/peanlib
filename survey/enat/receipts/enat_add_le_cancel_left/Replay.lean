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
v n3
+ 0 1
v n0
+ 2 3
v n2
+ 0 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
+ 1 3
= 12 5
imp 13 8
all 14
imp 15 8
imp 11 16
imp 16 11
imp 18 8
imp 17 19
imp 20 8
all 21
all 22
all 23"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 45 1
= 49 1
all 50
* 6 1
* 5 1
+ 53 1
= 52 54
all 55
all 56
* 1 5
= 53 58
all 59
all 60
* 17 8
* 17 5
* 17 1
+ 63 64
= 62 65
all 66
all 67
all 68
* 18 1
+ 64 53
= 70 71
all 72
all 73
all 74
* 63 1
* 17 53
= 76 77
all 78
all 79
all 80
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 1
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 17
+ 117 1
+ 96 5
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
+ 119 1
= 130 18
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
+ 5 96
+ 139 1
+ 5 17
= 140 141
imp 142 83
all 143
imp 144 83
imp 101 145
imp 145 101
hyp
+ 111 5
+ 149 1
= 150 119
imp 151 83
all 152
imp 153 83
imp 154 116
v n5
+ 156 5
+ 157 1
= 158 18
imp 159 83
all 160
imp 161 83
+ 156 1
= 163 17
imp 164 83
all 165
imp 166 83
imp 162 167
all 168
spec 137 17 148
spec 169 5 170
spec 155 1 171
= 140 18
imp 173 83
all 174
imp 175 83
= 130 139
imp 177 83
all 178
imp 179 83
+ 17 111
= 118 181
imp 182 83
all 183
imp 184 83
+ 181 1
= 186 5
imp 187 83
all 188
imp 189 83
= 118 5
imp 191 83
all 192
imp 193 83
imp 190 194
imp 185 195
+ 156 96
+ 197 1
= 198 17
imp 199 83
all 200
imp 201 83
= 198 5
imp 203 83
all 204
imp 205 83
imp 92 206
imp 202 207
all 208
+ 1 17
spec 109 25 148
spec 209 210 211
spec 196 8 212
= 25 210
= 119 1
imp 215 194
spec 94 25 148
spec 216 210 217
+ 1 96
= 97 219
spec 15 17 148
spec 220 1 221
mp 214 218 222
mp 180 213 223
+ 141 1
= 225 18
imp 226 83
all 227
imp 228 83
+ 17 96
= 186 230
imp 231 83
all 232
imp 233 83
+ 230 1
= 235 5
imp 236 83
all 237
imp 238 83
imp 239 190
imp 234 240
+ 96 156
+ 242 1
= 243 17
imp 244 83
all 245
imp 246 83
= 243 5
imp 248 83
all 249
imp 250 83
imp 92 251
imp 247 252
all 253
spec 109 210 148
spec 254 13 255
spec 241 8 256
mp 145 257 148
= 13 8
= 141 1
imp 260 239
spec 94 13 148
spec 261 8 262
spec 15 1 148
spec 14 5 264
mp 259 263 265
mp 229 258 266
mp 176 224 267
mp 134 172 268
intro 269
mp 147 148 270
= 25 17
imp 272 83
all 273
imp 274 83
= 112 5
imp 276 83
all 277
imp 278 83
= 186 18
imp 280 83
all 281
imp 282 83
imp 279 283
imp 275 284
= 97 96
imp 286 83
all 287
imp 288 83
+ 96 17
+ 290 1
= 291 119
imp 292 83
all 293
imp 294 83
imp 92 295
imp 289 296
all 297
spec 128 1 148
spec 127 1 299
spec 298 17 300
spec 285 5 301
spec 86 1 148
mp 86 302 303
mp 101 304 148
intro 305
mp 146 271 306
intro 307
gen 308
gen 309
gen 310
intro 311
spec 114 1 148
+ 97 5
= 314 18
= 150 97
= 149 96
imp 316 317
+ 156 17
+ 319 1
= 320 8
= 319 5
imp 321 322
all 323
spec 40 97 148
spec 324 17 325
spec 318 5 326
+ 149 17
= 328 1
+ 1 139
+ 117 5
= 1 331
= 331 1
+ 181 5
= 334 1
+ 5 219
+ 96 8
+ 5 97
= 337 338
all 339
spec 34 5 148
spec 340 1 341
spec 32 96 342
+ 17 149
= 344 25
+ 1 111
= 112 346
spec 15 96 148
spec 347 1 348
refl 338
law 350
subst 345 97 219 349 351
+ 17 112
= 186 353
= 130 337
all 355
spec 23 5 148
spec 356 96 357
spec 354 1 358
subst 335 338 336 352 359
subst 335 336 330 343 360
= 331 13
spec 347 5 348
refl 130
law 364
subst 362 119 139 363 365
subst 333 140 330 361 366
subst 332 130 330 367 365
+ 219 5
+ 5 111
+ 370 17
= 371 1
+ 1 119
+ 5 117
= 374 8
refl 373
law 376
subst 375 119 139 363 377
+ 370 1
+ 5 112
= 379 380
spec 23 1 148
spec 22 96 382
spec 381 5 383
subst 372 373 330 378 384
= 328 210
refl 314
law 387
subst 386 97 219 349 388
subst 329 369 330 385 389
subst 329 330 130 368 390
subst 329 130 18 148 391
mp 315 327 392
mp 98 313 393
intro 394
mp 116 148 395
intro 396
gen 397
mp 133 148 398
intro 399
dne 400
intro 401
gen 402
gen 403
gen 404
mp 138 312 405
intro 406
= 198 117
imp 408 83
all 409
imp 410 83
v n6
+ 412 111
+ 413 1
= 414 197
imp 415 83
all 416
imp 417 83
+ 197 8
= 419 117
spec 416 8 148
+ 413 18
= 422 219
= 1 156
+ 412 17
= 1 425
refl 157
law 427
subst 426 157 111 148 428
refl 111
law 430
subst 424 111 157 429 431
+ 425 1
= 422 433
= 1 96
= 1 149
refl 97
law 437
subst 436 97 17 148 438
refl 17
law 440
subst 435 17 97 439 441
= 422 1
+ 5 242
+ 1 444
+ 157 97
+ 425 149
= 1 447
= 447 1
+ 5 156
+ 450 219
+ 17 412
+ 452 370
= 453 1
+ 1 242
+ 5 455
spec 32 242 342
+ 156 219
+ 5 458
+ 412 370
+ 17 460
= 461 25
= 460 1
+ 1 197
+ 5 413
= 465 8
+ 412 1
+ 1 412
= 467 468
spec 15 156 148
spec 469 96 470
refl 464
law 472
subst 466 197 242 471 473
+ 412 8
+ 5 467
= 475 476
v n7
+ 478 8
+ 478 1
+ 5 480
= 479 481
all 482
spec 34 156 148
spec 483 1 484
spec 477 96 485
subst 463 464 455 474 486
refl 459
law 488
subst 462 458 455 487 489
+ 452 1
+ 17 467
= 491 492
spec 356 156 357
spec 493 219 494
subst 454 459 456 490 495
subst 454 456 445 457 496
+ 450 97
+ 452 149
= 499 491
refl 498
law 501
subst 500 97 219 349 502
+ 1 149
= 447 504
spec 469 5 470
refl 446
law 507
subst 505 157 450 506 508
subst 449 498 451 503 509
subst 449 451 445 497 510
subst 448 446 445 511 508
+ 242 13
+ 111 412
+ 514 141
= 515 1
+ 1 450
+ 96 517
+ 5 452
+ 111 519
= 520 1
+ 96 450
+ 1 522
+ 111 452
+ 5 524
= 525 8
+ 111 25
= 527 353
+ 156 8
+ 5 163
= 529 530
all 531
spec 34 96 148
spec 532 5 533
spec 528 156 534
refl 523
law 536
subst 526 522 444 535 537
+ 111 8
= 539 380
spec 532 1 533
spec 540 450 541
subst 521 523 445 538 542
+ 156 13
+ 96 544
+ 412 141
+ 111 546
= 547 112
= 546 1
+ 1 157
+ 5 425
= 551 8
refl 550
law 553
subst 552 157 450 506 554
spec 477 5 485
subst 549 550 517 555 556
refl 545
law 558
subst 548 544 517 557 559
+ 514 1
+ 111 467
= 561 562
= 158 529
all 564
spec 23 96 148
spec 565 156 566
spec 563 13 567
subst 516 545 518 560 568
subst 516 518 445 543 569
+ 242 8
+ 514 18
= 572 561
spec 15 5 148
spec 214 1 574
refl 571
law 576
subst 573 8 13 575 577
+ 1 18
= 422 579
refl 419
law 581
subst 580 197 242 471 582
subst 443 571 513 578 583
subst 443 513 445 570 584
subst 443 445 446 512 585
subst 434 97 17 442 586
subst 423 157 111 432 587
mp 420 421 588
intro 589
mp 418 148 590
intro 591
gen 592
mp 100 148 593
intro 594
dne 595
mp 411 148 596
intro 597
gen 598
mp 115 148 599
intro 600
dne 601
intro 602
intro 603
gen 604
gen 605
gen 606
gen 607
mp 129 407 608
intro 609
= 112 17
imp 611 83
all 612
imp 613 83
= 163 96
imp 615 83
all 616
imp 617 83
= 539 17
spec 616 8 148
+ 156 18
= 621 1
= 621 13
= 1 111
= 1 319
refl 149
law 626
subst 625 149 96 148 627
refl 96
law 629
subst 624 96 149 628 630
+ 1 370
+ 319 5
= 1 633
= 633 1
+ 17 156
+ 636 5
= 637 1
+ 5 346
spec 32 111 342
+ 17 157
= 641 25
+ 1 156
= 163 643
spec 15 111 148
spec 644 1 645
refl 380
law 647
subst 642 112 346 646 648
+ 636 1
+ 17 163
= 650 651
spec 356 111 357
spec 652 1 653
subst 638 380 639 649 654
subst 638 639 632 640 655
= 633 13
spec 644 5 645
refl 150
law 659
subst 657 149 370 658 660
subst 635 379 632 656 661
subst 634 150 632 662 660
+ 111 13
+ 156 141
= 665 1
+ 5 319
= 667 8
refl 504
law 669
subst 668 149 370 658 670
all 477
spec 34 111 148
spec 672 1 673
spec 531 5 674
subst 666 504 632 671 675
= 621 163
refl 539
law 678
subst 677 8 13 575 679
subst 622 664 632 676 680
subst 622 632 150 663 681
subst 623 149 96 631 682
subst 622 97 17 442 683
mp 619 620 684
intro 685
mp 618 148 686
intro 687
gen 688
mp 100 148 689
intro 690
dne 691
mp 614 148 692
intro 693
gen 694
mp 100 148 695
intro 696
dne 697
intro 698
intro 699
gen 700
gen 701
gen 702
mp 110 610 703
intro 704
+ 5 0
= 706 1
spec 90 0 148
+ 17 0
= 709 1
add0 5
law 711
subst 710 5 1 148 712
mp 707 708 713
intro 714
intro 715
gen 716
gen 717
mp 95 705 718
intro 719
+ 1 0
= 721 1
spec 84 0 148
add0 1
law 724
mp 722 723 725
intro 726
gen 727
mp 87 720 728
intro 729
s 1
* 63 731
* 5 731
* 17 733
= 732 734
imp 78 735
all 736
* 53 0
* 1 0
* 5 739
= 738 740
ind 78
* 63 0
= 743 1
= 0 1
* 5 0
* 17 0
= 747 64
= 1 746
mul0 1
law 750
refl 739
law 752
subst 749 739 0 751 753
refl 746
law 755
subst 748 0 739 754 756
= 1 747
mul0 5
law 759
subst 758 746 0 760 756
subst 745 746 740 757 761
mul0 53
law 763
subst 744 0 740 762 764
mp 741 742 765
* 96 17
* 767 6
= 768 1
+ 76 63
* 767 5
+ 771 767
= 772 1
+ 77 63
* 96 63
+ 775 767
= 776 1
+ 53 5
* 17 778
+ 63 17
* 96 780
* 96 1
= 781 782
* 17 6
= 1 784
mulS 5 1
law 786
refl 733
law 788
subst 785 733 778 787 789
refl 779
law 791
subst 783 778 733 790 792
= 1 781
+ 63 1
* 96 795
+ 775 782
= 796 797
* 111 8
* 111 5
* 111 1
+ 800 801
= 799 802
all 803
spec 68 17 148
spec 804 53 805
spec 798 5 806
subst 794 779 774 807 792
subst 777 779 734 793 808
+ 1 767
= 772 810
refl 770
law 812
subst 811 76 77 148 813
subst 773 774 734 809 814
mulS 63 1
law 816
subst 769 770 734 815 817
intro 818
gen 819
mp 737 766 820
gen 821
gen 822
mp 81 730 823
intro 824
* 290 5
= 826 1
* 1 18
* 5 290
= 829 1
* 1 17
+ 831 58
* 5 96
* 5 17
+ 833 834
= 835 1
+ 64 58
* 96 5
+ 838 834
+ 838 1
= 839 840
spec 60 1 148
spec 59 5 842
refl 837
law 844
subst 841 58 53 843 845
+ 1 834
= 835 847
spec 59 17 842
refl 832
law 850
subst 848 831 64 849 851
subst 836 837 71 846 852
* 5 97
+ 833 53
= 854 855
spec 68 1 148
spec 67 17 857
spec 856 5 858
subst 830 832 71 853 859
* 290 1
* 1 290
= 861 862
spec 60 18 148
spec 863 1 864
subst 827 828 71 860 865
gen 866
gen 867
gen 868
mp 75 825 869
intro 870
+ 5 731
* 17 872
* 17 731
+ 63 874
= 873 875
imp 66 876
all 877
* 5 721
+ 53 746
= 879 880
ind 66
* 17 706
= 883 1
= 63 1
+ 53 0
+ 63 0
= 887 795
refl 886
law 889
subst 888 0 746 761 890
= 1 887
add0 53
law 893
subst 892 886 53 894 890
subst 885 886 880 891 895
= 883 64
refl 879
law 898
subst 897 721 1 725 899
subst 884 53 880 896 900
mp 881 882 901
+ 17 6
* 96 903
= 904 1
* 17 9
s 18
* 96 907
= 908 1
+ 62 17
* 96 18
+ 911 96
= 912 1
+ 65 17
+ 767 838
+ 915 96
= 916 1
+ 64 17
+ 63 918
+ 838 96
+ 767 920
+ 767 1
= 921 922
* 96 6
= 1 924
mulS 17 1
law 926
refl 874
law 928
subst 925 874 918 927 929
refl 919
law 931
subst 923 918 874 930 932
+ 915 1
+ 767 840
= 934 935
* 111 96
+ 937 5
+ 938 1
+ 937 8
= 939 940
all 941
spec 23 63 148
spec 942 64 943
spec 936 17 944
subst 917 919 875 933 945
= 912 219
refl 910
law 948
subst 947 62 65 148 949
subst 913 914 875 946 950
mulS 17 8
law 952
subst 909 910 875 951 953
= 904 782
addS 5 1
law 956
refl 873
law 958
subst 955 872 9 957 959
subst 905 906 875 954 960
intro 961
gen 962
mp 878 902 963
gen 964
gen 965
mp 69 871 966
intro 967
* 731 5
= 733 969
imp 59 970
all 971
= 739 42
ind 59
= 746 1
* 0 5
= 1 976
spec 43 1 148
refl 42
law 979
subst 977 42 0 978 980
subst 975 0 42 981 751
mp 973 974 982
= 784 1
= 780 1
+ 58 5
* 6 17
= 1 987
spec 56 1 148
spec 55 5 989
refl 969
law 991
subst 988 969 986 990 992
= 780 210
refl 778
law 995
subst 994 53 58 148 996
subst 985 986 969 993 997
subst 984 778 969 998 787
intro 999
gen 1000
mp 972 983 1001
gen 1002
mp 61 968 1003
intro 1004
* 6 731
+ 733 731
= 1006 1007
imp 55 1008
all 1009
* 731 0
+ 739 0
= 1011 1012
ind 55
* 6 0
= 1015 1
+ 746 0
= 1 1017
add0 739
law 1019
refl 1012
law 1021
subst 1018 1012 739 1020 1022
subst 745 739 1012 1023 754
mul0 731
law 1025
subst 1016 0 1012 1024 1026
mp 1013 1014 1027
s 17
* 1029 6
= 1030 1
+ 52 6
* 1029 5
+ 1033 1029
= 1034 1
+ 54 6
+ 63 5
+ 1037 1029
= 1038 1
+ 54 5
s 1040
+ 1037 17
s 1042
= 1043 1
+ 778 1
s 1045
+ 780 5
s 1047
= 1048 1
+ 778 731
+ 780 6
+ 1 6
= 1051 1052
refl 1050
law 1054
subst 1053 778 733 790 1055
= 1 1051
addS 778 1
law 1058
subst 1057 1050 1046 1059 1055
subst 1049 1050 1007 1056 1060
= 1043 731
+ 1037 1
+ 795 5
= 1063 1064
+ 767 5
+ 1066 1
+ 922 5
= 1067 1068
all 1069
spec 29 53 148
spec 1070 1 1071
spec 1065 5 1072
refl 1041
law 1074
subst 1062 1040 1045 1073 1075
subst 1044 1046 1007 1061 1076
addS 54 5
law 1078
subst 1039 1041 1007 1077 1079
+ 1 1029
= 1034 1081
refl 1032
law 1083
subst 1082 52 54 148 1084
subst 1035 1036 1007 1080 1085
mulS 6 1
law 1087
subst 1031 1032 1007 1086 1088
intro 1089
gen 1090
mp 1010 1028 1091
gen 1092
mp 57 1005 1093
intro 1094
* 45 731
= 1096 731
imp 50 1097
all 1098
* 45 0
= 1100 0
ind 50
mul0 45
law 1103
mp 1101 1102 1104
* 45 6
= 1106 1
+ 49 45
* 45 5
+ 1109 45
= 1110 1
+ 49 0
s 1112
+ 1109 0
s 1114
= 1115 1
s 49
s 1109
= 1118 731
refl 1117
law 1120
subst 1119 49 1 148 1121
= 1115 731
add0 49
law 1124
refl 1113
law 1126
subst 1123 1112 49 1125 1127
subst 1116 1117 731 1122 1128
addS 49 0
law 1130
subst 1111 1113 731 1129 1131
mulS 45 1
law 1133
subst 1107 1108 731 1132 1134
intro 1135
gen 1136
mp 1099 1105 1137
mp 51 1095 1138
intro 1139
* 5 45
= 1141 1
+ 739 1
+ 746 5
= 1144 1
spec 3 1 148
= 1144 13
refl 1143
law 1148
subst 1147 739 0 751 1149
subst 1145 2 1 1146 1150
mulS 1 0
law 1152
subst 1142 1143 1 1151 1153
gen 1154
mp 48 1140 1155
intro 1156
* 0 731
= 1158 0
imp 43 1159
all 1160
* 0 0
= 1162 0
ind 43
mul0 0
law 1165
mp 1163 1164 1166
* 0 6
= 1168 1
+ 42 0
+ 976 0
= 1171 1
add0 42
law 1173
subst 1172 42 0 148 1174
mulS 0 1
law 1176
subst 1169 1170 0 1175 1177
intro 1178
gen 1179
mp 1161 1167 1180
mp 44 1157 1181
intro 1182
+ 17 731
= 1184 872
imp 1185 37
imp 38 1186
all 1187
= 706 721
imp 1189 88
ind 38
= 17 1
subst 710 721 1 725 148
= 1 709
refl 706
law 1195
subst 1194 706 5 712 1196
subst 1192 706 1 1193 1197
intro 1198
mp 1190 1191 1199
s 25
= 1201 9
inj 25 8
law 1203
s 119
= 1205 1
+ 96 6
= 1207 1
subst 1208 872 9 957 148
= 1 1207
addS 17 1
law 1211
refl 1184
law 1213
subst 1210 1184 1201 1212 1214
subst 1206 1184 9 1209 1215
mp 1202 1204 1216
mp 36 148 1217
intro 1218
intro 1219
gen 1220
mp 1188 1200 1221
gen 1222
gen 1223
mp 41 1183 1224
intro 1225
+ 96 18
= 1227 1
+ 290 5
= 1229 1
+ 17 97
= 235 1231
spec 356 17 357
spec 1232 1 1233
= 1229 13
spec 220 5 221
refl 19
law 1237
subst 1235 18 141 1236 1238
subst 1230 225 31 1234 1239
= 1 1229
+ 96 25
= 291 1242
= 150 539
all 1244
spec 23 17 148
spec 1245 5 1246
spec 1243 1 1247
subst 1241 19 20 1248 1238
subst 1228 19 31 1240 1249
gen 1250
gen 1251
gen 1252
mp 35 1226 1253
intro 1254
+ 17 13
+ 119 17
= 1 1257
spec 1245 1 1246
spec 355 5 1259
refl 26
law 1261
subst 1258 26 1256 1260 1262
= 1227 97
refl 20
law 1265
subst 1264 8 13 575 1266
subst 1228 1256 26 1263 1267
subst 1230 20 26 1268 1248
gen 1269
gen 1270
gen 1271
mp 30 1255 1272
intro 1273
+ 18 731
+ 17 872
= 1275 1276
imp 21 1277
all 1278
+ 8 0
+ 5 721
= 1280 1281
ind 21
+ 18 0
= 1284 1
= 18 25
= 1 706
refl 721
law 1288
subst 1287 721 1 725 1289
refl 8
law 1291
subst 1286 1 721 1290 1292
add0 8
law 1294
subst 1285 8 1281 1293 1295
mp 1282 1283 1296
+ 290 6
= 1298 1
s 19
s 1229
= 1301 1
s 20
s 1227
= 1304 1
+ 17 9
+ 96 907
= 1307 97
= 1 903
refl 872
law 1310
subst 1309 872 9 957 1311
refl 1306
law 1313
subst 1308 9 872 1312 1314
= 1 1307
addS 17 8
law 1317
subst 1316 1306 1303 1318 1314
subst 1305 1306 1276 1315 1319
= 1301 731
refl 1300
law 1322
subst 1321 19 20 148 1323
subst 1302 1303 1276 1320 1324
addS 18 1
law 1326
subst 1299 1300 1276 1325 1327
intro 1328
gen 1329
mp 1279 1297 1330
gen 1331
gen 1332
mp 24 1274 1333
intro 1334
+ 731 5
= 872 1336
imp 14 1337
all 1338
= 721 2
ind 14
+ 0 5
= 1 1342
refl 2
law 1344
subst 1343 2 1 1146 1345
subst 707 1 2 1346 725
mp 1340 1341 1347
= 903 1
= 907 1
s 13
+ 6 17
= 1 1352
spec 11 1 148
spec 10 5 1354
refl 1336
law 1356
subst 1353 1336 1351 1355 1357
= 907 731
refl 9
law 1360
subst 1359 8 13 148 1361
subst 1350 1351 1336 1358 1362
subst 1349 9 1336 1363 957
intro 1364
gen 1365
mp 1339 1348 1366
gen 1367
mp 16 1335 1368
intro 1369
+ 6 731
s 872
= 1371 1372
imp 10 1373
all 1374
+ 731 0
s 721
= 1376 1377
ind 10
+ 6 0
= 1380 1
= 6 731
refl 731
law 1383
subst 1382 1 721 1290 1384
add0 731
law 1386
subst 1381 731 1377 1385 1387
mp 1378 1379 1388
+ 1029 6
= 1390 1
s 7
+ 1029 5
s 1393
= 1394 1
s 9
s 907
= 1397 731
refl 1396
law 1399
subst 1398 9 872 1312 1400
= 1394 731
refl 1392
law 1403
subst 1402 7 9 148 1404
subst 1395 1396 1372 1401 1405
addS 6 1
law 1407
subst 1391 1392 1372 1406 1408
intro 1409
gen 1410
mp 1375 1389 1411
gen 1412
mp 12 1370 1413
intro 1414
+ 0 731
= 1416 731
imp 3 1417
all 1418
+ 0 0
= 1420 0
ind 3
add0 0
law 1423
mp 1421 1422 1424
+ 0 6
= 1426 1
s 2
s 1342
= 1429 731
refl 1428
law 1431
subst 1430 2 1 148 1432
addS 0 1
law 1434
subst 1427 1428 731 1433 1435
intro 1436
gen 1437
mp 1419 1425 1438
mp 4 1415 1439"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 + n0) + n3) = (n2 + n1)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n2 + n0) + n3) = (n2 + n1)) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 + n0) + n3) = (n2 + n1))) → (∃ n3 : Nat, ((n0 + n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n2 + n0) + n3) = (n2 + n1)))))))) :=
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
