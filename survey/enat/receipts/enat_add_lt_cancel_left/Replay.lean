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
s 2
v n0
+ 3 4
v n2
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
s 1
+ 13 4
= 14 6
imp 15 9
all 16
imp 17 9
imp 12 18
imp 18 12
imp 20 9
imp 19 21
imp 22 9
all 23
all 24
all 25"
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
s 119
+ 139 1
= 140 18
imp 141 83
all 142
imp 143 83
s 96
+ 145 1
= 146 17
imp 147 83
all 148
imp 149 83
imp 144 150
all 151
all 152
all 153
s 111
+ 155 1
= 156 96
imp 157 83
all 158
imp 159 83
s 117
+ 161 1
= 162 119
imp 163 83
all 164
imp 165 83
imp 92 166
imp 160 167
all 168
all 169
all 170
all 171
+ 5 96
s 173
+ 174 1
+ 5 17
= 175 176
imp 177 83
all 178
imp 179 83
imp 150 180
imp 180 150
hyp
+ 111 5
s 184
+ 185 1
= 186 119
imp 187 83
all 188
imp 189 83
imp 190 160
v n5
+ 192 5
s 193
+ 194 1
= 195 18
imp 196 83
all 197
imp 198 83
s 192
+ 200 1
= 201 17
imp 202 83
all 203
imp 204 83
imp 199 205
all 206
spec 153 17 183
spec 207 5 208
spec 191 1 209
= 175 18
imp 211 83
all 212
imp 213 83
= 140 174
imp 215 83
all 216
imp 217 83
+ 17 111
s 219
= 162 220
imp 221 83
all 222
imp 223 83
+ 220 1
= 225 5
imp 226 83
all 227
imp 228 83
= 162 5
imp 230 83
all 231
imp 232 83
imp 229 233
imp 224 234
+ 192 96
s 236
+ 237 1
= 238 17
imp 239 83
all 240
imp 241 83
= 238 5
imp 243 83
all 244
imp 245 83
imp 92 246
imp 242 247
all 248
+ 1 17
s 250
s 25
spec 109 252 183
spec 249 251 253
spec 235 8 254
= 252 251
= 139 1
imp 257 233
spec 94 252 183
spec 258 251 259
s 1
= 139 261
+ 1 96
= 97 263
spec 15 17 183
spec 264 1 265
refl 252
law 267
subst 262 25 250 266 268
mp 256 260 269
mp 218 255 270
+ 176 1
= 272 18
imp 273 83
all 274
imp 275 83
+ 17 96
= 225 277
imp 278 83
all 279
imp 280 83
+ 277 1
= 282 5
imp 283 83
all 284
imp 285 83
imp 286 229
imp 281 287
+ 96 192
s 289
+ 290 1
= 291 17
imp 292 83
all 293
imp 294 83
= 291 5
imp 296 83
all 297
imp 298 83
imp 92 299
imp 295 300
all 301
spec 109 251 183
spec 302 13 303
spec 288 8 304
mp 180 305 183
= 13 8
= 176 1
imp 308 286
spec 94 13 183
spec 309 8 310
spec 15 1 183
spec 14 5 312
mp 307 311 313
mp 276 306 314
mp 214 271 315
mp 144 210 316
intro 317
mp 182 183 318
= 7 277
imp 320 83
all 321
imp 322 83
= 25 250
spec 15 5 183
spec 324 1 325
= 201 111
imp 327 83
all 328
imp 329 83
+ 192 17
s 331
+ 332 1
= 333 184
imp 334 83
all 335
imp 336 83
imp 92 337
imp 330 338
all 339
v n6
s 341
+ 342 1
= 343 96
imp 344 83
all 345
imp 346 83
+ 341 17
s 348
+ 349 1
= 350 119
imp 351 83
all 352
imp 353 83
imp 92 354
imp 347 355
all 356
all 357
spec 171 17 183
spec 358 5 359
spec 340 1 360
spec 168 1 361
mp 150 362 183
spec 86 1 183
mp 86 363 364
subst 233 8 13 326 365
subst 323 25 250 266 366
intro 367
mp 181 319 368
intro 369
gen 370
gen 371
gen 372
intro 373
+ 155 17
+ 375 1
= 376 119
imp 377 83
all 378
imp 379 83
= 162 375
imp 381 83
all 382
imp 383 83
+ 200 96
= 238 385
imp 386 83
all 387
imp 388 83
+ 385 1
= 390 5
imp 391 83
all 392
imp 393 83
imp 394 246
imp 389 395
+ 341 111
s 397
+ 398 1
= 399 17
imp 400 83
all 401
imp 402 83
= 399 5
imp 404 83
all 405
imp 406 83
imp 92 407
imp 403 408
all 409
+ 145 5
spec 109 139 183
spec 410 411 412
spec 396 25 413
= 139 411
= 161 1
imp 416 246
spec 94 139 183
spec 417 411 418
= 1 375
s 112
= 156 421
spec 11 96 183
spec 422 5 423
refl 411
law 425
subst 420 411 139 424 426
mp 415 419 427
mp 384 414 428
= 390 184
imp 430 83
all 431
imp 432 83
imp 105 433
imp 330 434
= 343 192
imp 436 83
all 437
imp 438 83
+ 342 17
+ 440 1
= 441 193
imp 442 83
all 443
imp 444 83
imp 92 445
imp 439 446
all 447
v n7
s 449
+ 450 1
= 451 96
imp 452 83
all 453
imp 454 83
+ 450 17
+ 456 1
= 457 119
imp 458 83
all 459
imp 460 83
imp 92 461
imp 455 462
all 463
all 464
spec 128 145 183
spec 465 17 466
spec 448 5 467
spec 435 1 468
mp 160 469 183
mp 92 470 183
mp 380 429 471
intro 472
intro 473
gen 474
gen 475
gen 476
gen 477
mp 172 374 478
intro 479
+ 411 1
= 481 18
imp 482 83
all 483
imp 484 83
+ 155 5
+ 486 1
= 487 119
imp 488 83
all 489
imp 490 83
imp 491 160
+ 200 5
+ 493 1
= 494 18
imp 495 83
all 496
imp 497 83
imp 498 205
all 499
s 17
spec 137 501 183
spec 500 5 502
spec 492 1 503
= 481 139
imp 505 83
all 506
imp 507 83
= 376 161
imp 509 83
all 510
imp 511 83
= 376 5
imp 513 83
all 514
imp 515 83
imp 233 516
imp 512 517
= 390 17
imp 519 83
all 520
imp 521 83
imp 92 394
imp 522 523
all 524
+ 501 1
spec 109 526 183
spec 525 252 527
spec 518 8 528
= 526 252
= 411 1
imp 531 516
spec 94 526 183
spec 532 252 533
s 97
= 146 535
spec 11 17 183
spec 536 1 537
mp 530 534 538
mp 508 529 539
mp 144 540 183
mp 485 504 541
intro 542
gen 543
gen 544
gen 545
mp 154 480 546
intro 547
spec 114 1 183
+ 97 5
= 550 18
+ 184 1
= 552 97
= 184 96
imp 553 554
+ 331 1
= 556 8
= 331 5
imp 557 558
all 559
spec 40 97 183
spec 560 17 561
spec 555 5 562
+ 184 17
= 564 1
+ 1 173
+ 117 5
= 1 567
= 567 1
+ 173 1
+ 219 5
= 571 1
+ 5 263
+ 96 8
+ 5 97
= 574 575
all 576
spec 34 5 183
spec 577 1 578
spec 32 96 579
+ 17 184
= 581 25
+ 1 111
= 112 583
spec 15 96 183
spec 584 1 585
refl 575
law 587
subst 582 97 263 586 588
+ 219 1
+ 17 112
= 590 591
= 130 574
all 593
spec 23 5 183
spec 594 96 595
spec 592 1 596
subst 572 575 573 589 597
subst 572 573 566 580 598
= 567 13
spec 584 5 585
refl 130
law 602
subst 600 119 173 601 603
subst 569 570 566 599 604
subst 568 130 566 605 603
+ 263 5
+ 5 111
+ 608 17
= 609 1
+ 1 119
+ 5 117
= 612 8
refl 611
law 614
subst 613 119 173 601 615
+ 608 1
+ 5 112
= 617 618
spec 23 1 183
spec 22 96 620
spec 619 5 621
subst 610 611 566 616 622
= 564 250
refl 550
law 625
subst 624 97 263 586 626
subst 565 607 566 623 627
subst 565 566 130 606 628
subst 565 130 18 183 629
mp 551 563 630
mp 98 549 631
intro 632
mp 116 183 633
intro 634
gen 635
mp 133 183 636
intro 637
dne 638
intro 639
gen 640
gen 641
gen 642
mp 138 548 643
intro 644
+ 236 1
= 646 117
imp 647 83
all 648
imp 649 83
+ 397 1
= 651 236
imp 652 83
all 653
imp 654 83
+ 236 8
= 656 117
spec 653 8 183
+ 397 18
= 659 263
= 1 192
= 1 348
refl 193
law 663
subst 662 193 111 183 664
refl 111
law 666
subst 661 111 193 665 667
+ 348 1
= 659 669
= 1 96
= 1 184
refl 97
law 673
subst 672 97 17 183 674
refl 17
law 676
subst 671 17 97 675 677
= 659 1
+ 5 289
+ 1 680
+ 193 97
+ 348 184
= 1 683
= 683 1
+ 5 192
+ 686 263
+ 17 341
+ 688 608
= 689 1
+ 1 289
+ 5 691
spec 32 289 579
+ 192 263
+ 5 694
+ 341 608
+ 17 696
= 697 25
= 696 1
+ 1 236
+ 5 397
= 701 8
+ 341 1
+ 1 341
= 703 704
spec 15 192 183
spec 705 96 706
refl 700
law 708
subst 702 236 289 707 709
+ 341 8
+ 5 703
= 711 712
+ 449 8
+ 449 1
+ 5 715
= 714 716
all 717
spec 34 192 183
spec 718 1 719
spec 713 96 720
subst 699 700 691 710 721
refl 695
law 723
subst 698 694 691 722 724
+ 688 1
+ 17 703
= 726 727
spec 594 192 595
spec 728 263 729
subst 690 695 692 725 730
subst 690 692 681 693 731
+ 686 97
+ 688 184
= 734 726
refl 733
law 736
subst 735 97 263 586 737
+ 1 184
= 683 739
spec 705 5 706
refl 682
law 742
subst 740 193 686 741 743
subst 685 733 687 738 744
subst 685 687 681 732 745
subst 684 682 681 746 743
+ 289 13
+ 111 341
+ 749 176
= 750 1
+ 1 686
+ 96 752
+ 5 688
+ 111 754
= 755 1
+ 96 686
+ 1 757
+ 111 688
+ 5 759
= 760 8
+ 111 25
= 762 591
+ 192 8
+ 192 1
+ 5 765
= 764 766
all 767
spec 34 96 183
spec 768 5 769
spec 763 192 770
refl 758
law 772
subst 761 757 680 771 773
+ 111 8
= 775 618
spec 768 1 769
spec 776 686 777
subst 756 758 681 774 778
+ 192 13
+ 96 780
+ 341 176
+ 111 782
= 783 112
= 782 1
+ 1 193
+ 5 348
= 787 8
refl 786
law 789
subst 788 193 686 741 790
spec 713 5 720
subst 785 786 752 791 792
refl 781
law 794
subst 784 780 752 793 795
+ 749 1
+ 111 703
= 797 798
+ 193 1
= 800 764
all 801
spec 23 96 183
spec 802 192 803
spec 799 13 804
subst 751 781 753 796 805
subst 751 753 681 779 806
+ 289 8
+ 749 18
= 809 797
refl 808
law 811
subst 810 8 13 326 812
+ 1 18
= 659 814
refl 656
law 816
subst 815 236 289 707 817
subst 679 808 748 813 818
subst 679 748 681 807 819
subst 679 681 682 747 820
subst 670 97 17 678 821
subst 660 193 111 668 822
mp 657 658 823
intro 824
mp 655 183 825
intro 826
gen 827
mp 100 183 828
intro 829
dne 830
mp 650 183 831
intro 832
gen 833
mp 115 183 834
intro 835
dne 836
intro 837
intro 838
gen 839
gen 840
gen 841
gen 842
mp 129 645 843
intro 844
= 112 17
imp 846 83
all 847
imp 848 83
= 765 96
imp 850 83
all 851
imp 852 83
= 775 17
spec 851 8 183
+ 192 18
= 856 1
= 856 13
= 1 111
= 1 331
refl 184
law 861
subst 860 184 96 183 862
refl 96
law 864
subst 859 96 184 863 865
+ 1 608
+ 331 5
= 1 868
= 868 1
+ 17 192
+ 871 5
= 872 1
+ 5 583
spec 32 111 579
+ 17 193
= 876 25
+ 1 192
= 765 878
spec 15 111 183
spec 879 1 880
refl 618
law 882
subst 877 112 583 881 883
+ 871 1
+ 17 765
= 885 886
spec 594 111 595
spec 887 1 888
subst 873 618 874 884 889
subst 873 874 867 875 890
= 868 13
spec 879 5 880
refl 552
law 894
subst 892 184 608 893 895
subst 870 617 867 891 896
subst 869 552 867 897 895
+ 111 13
+ 192 176
= 900 1
+ 5 331
= 902 8
refl 739
law 904
subst 903 184 608 893 905
all 713
spec 34 111 183
spec 907 1 908
spec 767 5 909
subst 901 739 867 906 910
= 856 765
refl 775
law 913
subst 912 8 13 326 914
subst 857 899 867 911 915
subst 857 867 552 898 916
subst 858 184 96 866 917
subst 857 97 17 678 918
mp 854 855 919
intro 920
mp 853 183 921
intro 922
gen 923
mp 100 183 924
intro 925
dne 926
mp 849 183 927
intro 928
gen 929
mp 100 183 930
intro 931
dne 932
intro 933
intro 934
gen 935
gen 936
gen 937
mp 110 845 938
intro 939
+ 5 0
= 941 1
spec 90 0 183
+ 17 0
= 944 1
add0 5
law 946
subst 945 5 1 183 947
mp 942 943 948
intro 949
intro 950
gen 951
gen 952
mp 95 940 953
intro 954
+ 1 0
= 956 1
spec 84 0 183
add0 1
law 959
mp 957 958 960
intro 961
gen 962
mp 87 955 963
intro 964
* 63 261
* 5 261
* 17 967
= 966 968
imp 78 969
all 970
* 53 0
* 1 0
* 5 973
= 972 974
ind 78
* 63 0
= 977 1
= 0 1
* 5 0
* 17 0
= 981 64
= 1 980
mul0 1
law 984
refl 973
law 986
subst 983 973 0 985 987
refl 980
law 989
subst 982 0 973 988 990
= 1 981
mul0 5
law 993
subst 992 980 0 994 990
subst 979 980 974 991 995
mul0 53
law 997
subst 978 0 974 996 998
mp 975 976 999
* 96 17
* 1001 6
= 1002 1
+ 76 63
* 1001 5
+ 1005 1001
= 1006 1
+ 77 63
* 96 63
+ 1009 1001
= 1010 1
+ 53 5
* 17 1012
+ 63 17
* 96 1014
* 96 1
= 1015 1016
* 17 6
= 1 1018
mulS 5 1
law 1020
refl 967
law 1022
subst 1019 967 1012 1021 1023
refl 1013
law 1025
subst 1017 1012 967 1024 1026
= 1 1015
+ 63 1
* 96 1029
+ 1009 1016
= 1030 1031
* 111 8
* 111 5
* 111 1
+ 1034 1035
= 1033 1036
all 1037
spec 68 17 183
spec 1038 53 1039
spec 1032 5 1040
subst 1028 1013 1008 1041 1026
subst 1011 1013 968 1027 1042
+ 1 1001
= 1006 1044
refl 1004
law 1046
subst 1045 76 77 183 1047
subst 1007 1008 968 1043 1048
mulS 63 1
law 1050
subst 1003 1004 968 1049 1051
intro 1052
gen 1053
mp 971 1000 1054
gen 1055
gen 1056
mp 81 965 1057
intro 1058
+ 96 17
* 1060 5
= 1061 1
* 1 18
* 5 1060
= 1064 1
* 1 17
+ 1066 58
* 5 96
* 5 17
+ 1068 1069
= 1070 1
+ 64 58
* 96 5
+ 1073 1069
+ 1073 1
= 1074 1075
spec 60 1 183
spec 59 5 1077
refl 1072
law 1079
subst 1076 58 53 1078 1080
+ 1 1069
= 1070 1082
spec 59 17 1077
refl 1067
law 1085
subst 1083 1066 64 1084 1086
subst 1071 1072 71 1081 1087
* 5 97
+ 1068 53
= 1089 1090
spec 68 1 183
spec 67 17 1092
spec 1091 5 1093
subst 1065 1067 71 1088 1094
* 1060 1
* 1 1060
= 1096 1097
spec 60 18 183
spec 1098 1 1099
subst 1062 1063 71 1095 1100
gen 1101
gen 1102
gen 1103
mp 75 1059 1104
intro 1105
+ 5 261
* 17 1107
* 17 261
+ 63 1109
= 1108 1110
imp 66 1111
all 1112
* 5 956
+ 53 980
= 1114 1115
ind 66
* 17 941
= 1118 1
= 63 1
+ 53 0
+ 63 0
= 1122 1029
refl 1121
law 1124
subst 1123 0 980 995 1125
= 1 1122
add0 53
law 1128
subst 1127 1121 53 1129 1125
subst 1120 1121 1115 1126 1130
= 1118 64
refl 1114
law 1133
subst 1132 956 1 960 1134
subst 1119 53 1115 1131 1135
mp 1116 1117 1136
+ 17 6
* 96 1138
= 1139 1
* 17 9
s 18
* 96 1142
= 1143 1
+ 62 17
* 96 18
+ 1146 96
= 1147 1
+ 65 17
+ 1001 1073
+ 1150 96
= 1151 1
+ 64 17
+ 63 1153
+ 1073 96
+ 1001 1155
+ 1001 1
= 1156 1157
* 96 6
= 1 1159
mulS 17 1
law 1161
refl 1109
law 1163
subst 1160 1109 1153 1162 1164
refl 1154
law 1166
subst 1158 1153 1109 1165 1167
+ 1150 1
+ 1001 1075
= 1169 1170
* 111 96
+ 1172 5
+ 1173 1
+ 1172 8
= 1174 1175
all 1176
spec 23 63 183
spec 1177 64 1178
spec 1171 17 1179
subst 1152 1154 1110 1168 1180
= 1147 263
refl 1145
law 1183
subst 1182 62 65 183 1184
subst 1148 1149 1110 1181 1185
mulS 17 8
law 1187
subst 1144 1145 1110 1186 1188
= 1139 1016
addS 5 1
law 1191
refl 1108
law 1193
subst 1190 1107 9 1192 1194
subst 1140 1141 1110 1189 1195
intro 1196
gen 1197
mp 1113 1137 1198
gen 1199
gen 1200
mp 69 1106 1201
intro 1202
* 261 5
= 967 1204
imp 59 1205
all 1206
= 973 42
ind 59
= 980 1
* 0 5
= 1 1211
spec 43 1 183
refl 42
law 1214
subst 1212 42 0 1213 1215
subst 1210 0 42 1216 985
mp 1208 1209 1217
= 1018 1
= 1014 1
+ 58 5
* 6 17
= 1 1222
spec 56 1 183
spec 55 5 1224
refl 1204
law 1226
subst 1223 1204 1221 1225 1227
= 1014 250
refl 1012
law 1230
subst 1229 53 58 183 1231
subst 1220 1221 1204 1228 1232
subst 1219 1012 1204 1233 1021
intro 1234
gen 1235
mp 1207 1218 1236
gen 1237
mp 61 1203 1238
intro 1239
* 6 261
+ 967 261
= 1241 1242
imp 55 1243
all 1244
* 261 0
+ 973 0
= 1246 1247
ind 55
* 6 0
= 1250 1
+ 980 0
= 1 1252
add0 973
law 1254
refl 1247
law 1256
subst 1253 1247 973 1255 1257
subst 979 973 1247 1258 988
mul0 261
law 1260
subst 1251 0 1247 1259 1261
mp 1248 1249 1262
* 501 6
= 1264 1
+ 52 6
* 501 5
+ 1267 501
= 1268 1
+ 54 6
+ 63 5
+ 1271 501
= 1272 1
+ 54 5
s 1274
+ 1271 17
s 1276
= 1277 1
+ 1012 1
s 1279
+ 1014 5
s 1281
= 1282 1
+ 1012 261
+ 1014 6
+ 1 6
= 1285 1286
refl 1284
law 1288
subst 1287 1012 967 1024 1289
= 1 1285
addS 1012 1
law 1292
subst 1291 1284 1280 1293 1289
subst 1283 1284 1242 1290 1294
= 1277 261
+ 1271 1
+ 1029 5
= 1297 1298
+ 1001 5
+ 1300 1
+ 1157 5
= 1301 1302
all 1303
spec 29 53 183
spec 1304 1 1305
spec 1299 5 1306
refl 1275
law 1308
subst 1296 1274 1279 1307 1309
subst 1278 1280 1242 1295 1310
addS 54 5
law 1312
subst 1273 1275 1242 1311 1313
+ 1 501
= 1268 1315
refl 1266
law 1317
subst 1316 52 54 183 1318
subst 1269 1270 1242 1314 1319
mulS 6 1
law 1321
subst 1265 1266 1242 1320 1322
intro 1323
gen 1324
mp 1245 1263 1325
gen 1326
mp 57 1240 1327
intro 1328
* 45 261
= 1330 261
imp 50 1331
all 1332
* 45 0
= 1334 0
ind 50
mul0 45
law 1337
mp 1335 1336 1338
* 45 6
= 1340 1
+ 49 45
* 45 5
+ 1343 45
= 1344 1
+ 49 0
s 1346
+ 1343 0
s 1348
= 1349 1
s 49
s 1343
= 1352 261
refl 1351
law 1354
subst 1353 49 1 183 1355
= 1349 261
add0 49
law 1358
refl 1347
law 1360
subst 1357 1346 49 1359 1361
subst 1350 1351 261 1356 1362
addS 49 0
law 1364
subst 1345 1347 261 1363 1365
mulS 45 1
law 1367
subst 1341 1342 261 1366 1368
intro 1369
gen 1370
mp 1333 1339 1371
mp 51 1329 1372
intro 1373
* 5 45
= 1375 1
+ 973 1
+ 980 5
= 1378 1
spec 3 1 183
= 1378 13
refl 1377
law 1382
subst 1381 973 0 985 1383
subst 1379 2 1 1380 1384
mulS 1 0
law 1386
subst 1376 1377 1 1385 1387
gen 1388
mp 48 1374 1389
intro 1390
* 0 261
= 1392 0
imp 43 1393
all 1394
* 0 0
= 1396 0
ind 43
mul0 0
law 1399
mp 1397 1398 1400
* 0 6
= 1402 1
+ 42 0
+ 1211 0
= 1405 1
add0 42
law 1407
subst 1406 42 0 183 1408
mulS 0 1
law 1410
subst 1403 1404 0 1409 1411
intro 1412
gen 1413
mp 1395 1401 1414
mp 44 1391 1415
intro 1416
+ 17 261
= 1418 1107
imp 1419 37
imp 38 1420
all 1421
= 941 956
imp 1423 88
ind 38
= 17 1
subst 945 956 1 960 183
= 1 944
refl 941
law 1429
subst 1428 941 5 947 1430
subst 1426 941 1 1427 1431
intro 1432
mp 1424 1425 1433
= 252 9
inj 25 8
law 1436
+ 96 6
= 1438 1
subst 1439 1107 9 1192 183
= 1 1438
addS 17 1
law 1442
refl 1418
law 1444
subst 1441 1418 252 1443 1445
subst 257 1418 9 1440 1446
mp 1435 1437 1447
mp 36 183 1448
intro 1449
intro 1450
gen 1451
mp 1422 1434 1452
gen 1453
gen 1454
mp 41 1417 1455
intro 1456
+ 96 18
= 1458 1
+ 1060 5
= 1460 1
+ 17 97
= 282 1462
spec 594 17 595
spec 1463 1 1464
= 1460 13
spec 264 5 265
refl 19
law 1468
subst 1466 18 176 1467 1469
subst 1461 272 31 1465 1470
= 1 1460
+ 1060 1
+ 96 25
= 1473 1474
= 552 775
all 1476
spec 23 17 183
spec 1477 5 1478
spec 1475 1 1479
subst 1472 19 20 1480 1469
subst 1459 19 31 1471 1481
gen 1482
gen 1483
gen 1484
mp 35 1457 1485
intro 1486
+ 17 13
+ 119 17
= 1 1489
spec 1477 1 1478
spec 593 5 1491
refl 26
law 1493
subst 1490 26 1488 1492 1494
= 1458 97
refl 20
law 1497
subst 1496 8 13 326 1498
subst 1459 1488 26 1495 1499
subst 1461 20 26 1500 1480
gen 1501
gen 1502
gen 1503
mp 30 1487 1504
intro 1505
+ 18 261
+ 17 1107
= 1507 1508
imp 21 1509
all 1510
+ 8 0
+ 5 956
= 1512 1513
ind 21
+ 18 0
= 1516 1
= 18 25
= 1 941
refl 956
law 1520
subst 1519 956 1 960 1521
refl 8
law 1523
subst 1518 1 956 1522 1524
add0 8
law 1526
subst 1517 8 1513 1525 1527
mp 1514 1515 1528
+ 1060 6
= 1530 1
s 19
s 1460
= 1533 1
s 20
s 1458
= 1536 1
+ 17 9
+ 96 1142
= 1539 97
= 1 1138
refl 1107
law 1542
subst 1541 1107 9 1192 1543
refl 1538
law 1545
subst 1540 9 1107 1544 1546
= 1 1539
addS 17 8
law 1549
subst 1548 1538 1535 1550 1546
subst 1537 1538 1508 1547 1551
= 1533 261
refl 1532
law 1554
subst 1553 19 20 183 1555
subst 1534 1535 1508 1552 1556
addS 18 1
law 1558
subst 1531 1532 1508 1557 1559
intro 1560
gen 1561
mp 1511 1529 1562
gen 1563
gen 1564
mp 24 1506 1565
intro 1566
+ 261 5
= 1107 1568
imp 14 1569
all 1570
= 956 2
ind 14
+ 0 5
= 1 1574
refl 2
law 1576
subst 1575 2 1 1380 1577
subst 942 1 2 1578 960
mp 1572 1573 1579
= 1138 1
= 1142 1
s 13
+ 6 17
= 1 1584
spec 11 1 183
spec 10 5 1586
refl 1568
law 1588
subst 1585 1568 1583 1587 1589
= 1142 261
refl 9
law 1592
subst 1591 8 13 183 1593
subst 1582 1583 1568 1590 1594
subst 1581 9 1568 1595 1192
intro 1596
gen 1597
mp 1571 1580 1598
gen 1599
mp 16 1567 1600
intro 1601
+ 6 261
s 1107
= 1603 1604
imp 10 1605
all 1606
+ 261 0
s 956
= 1608 1609
ind 10
+ 6 0
= 1612 1
= 6 261
refl 261
law 1615
subst 1614 1 956 1522 1616
add0 261
law 1618
subst 1613 261 1609 1617 1619
mp 1610 1611 1620
+ 501 6
= 1622 1
s 7
+ 501 5
s 1625
= 1626 1
s 9
s 1142
= 1629 261
refl 1628
law 1631
subst 1630 9 1107 1544 1632
= 1626 261
refl 1624
law 1635
subst 1634 7 9 183 1636
subst 1627 1628 1604 1633 1637
addS 6 1
law 1639
subst 1623 1624 1604 1638 1640
intro 1641
gen 1642
mp 1607 1621 1643
gen 1644
mp 12 1602 1645
intro 1646
+ 0 261
= 1648 261
imp 3 1649
all 1650
+ 0 0
= 1652 0
ind 3
add0 0
law 1655
mp 1653 1654 1656
+ 0 6
= 1658 1
s 2
s 1574
= 1661 261
refl 1660
law 1663
subst 1662 2 1 183 1664
addS 0 1
law 1666
subst 1659 1660 261 1665 1667
intro 1668
gen 1669
mp 1651 1657 1670
mp 4 1647 1671"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (n2 + n0)) + n3) = (n2 + n1)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n2 + n0)) + n3) = (n2 + n1)) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (n2 + n0)) + n3) = (n2 + n1))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n2 + n0)) + n3) = (n2 + n1)))))))) :=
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
