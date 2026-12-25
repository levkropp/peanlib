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
s 0
z
= 1 2
bot
imp 3 4
s 2
+ 6 0
v n1
s 8
= 7 9
imp 10 4
all 11
imp 12 4
imp 13 4
imp 5 14
imp 15 4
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
s 1
= 146 0
imp 147 89
hyp
= 0 146
= 140 5
imp 151 89
all 152
imp 153 89
= 0 1
imp 155 89
imp 154 156
spec 138 0 149
spec 157 146 158
spec 144 1 149
mp 144 159 160
= 1 6
refl 146
law 163
subst 162 146 0 149 164
mp 150 161 165
intro 166
mp 148 149 167
mp 144 168 160
intro 169
gen 170
intro 171
imp 92 144
spec 124 0 149
spec 173 1 174
spec 92 1 149
mp 92 175 176
gen 177
mp 145 172 178
intro 179
= 118 17
imp 181 89
all 182
imp 183 89
spec 130 5 149
= 8 17
imp 186 89
all 187
imp 188 89
s 102
+ 190 1
= 191 17
imp 192 89
all 193
imp 194 89
= 191 5
imp 196 89
all 197
imp 198 89
imp 98 199
imp 195 200
v n4
s 202
+ 203 1
= 204 17
imp 205 89
all 206
imp 207 89
= 204 5
imp 209 89
all 210
imp 211 89
imp 98 212
imp 208 213
all 214
spec 115 6 149
spec 215 1 216
spec 201 5 217
mp 135 218 149
= 1 5
spec 100 1 149
spec 99 5 221
= 1 17
refl 5
law 224
subst 223 5 1 149 225
mp 220 222 226
mp 189 219 227
mp 184 185 228
intro 229
intro 230
gen 231
gen 232
mp 139 180 233
intro 234
nz 1
law 236
+ 5 146
+ 5 0
= 238 239
+ 1 6
+ 1 0
= 241 242
= 6 0
imp 243 244
+ 1 117
= 246 13
= 117 5
imp 247 248
all 249
spec 46 146 149
spec 250 0 251
spec 245 5 252
+ 17 6
= 254 1
+ 117 5
= 256 1
+ 17 0
= 1 258
add0 5
law 260
refl 239
law 262
subst 259 239 5 261 263
subst 257 5 239 264 149
+ 51 13
= 1 256
+ 51 5
+ 268 1
+ 51 17
+ 270 5
= 271 1
+ 51 8
+ 51 18
= 274 140
= 25 42
spec 15 5 149
spec 276 1 277
refl 273
law 279
subst 275 8 13 278 280
+ 270 1
+ 51 25
= 282 283
= 269 273
all 285
spec 23 51 149
spec 286 5 287
spec 284 1 288
subst 272 273 266 281 289
= 256 13
= 117 1
+ 5 51
spec 276 51 277
+ 17 51
= 1 295
= 295 1
s 239
s 258
= 299 146
refl 298
law 301
subst 300 239 5 261 302
addS 5 0
law 304
subst 297 298 6 303 305
refl 293
law 307
subst 296 293 6 306 308
subst 292 293 268 294 309
refl 7
law 311
subst 291 6 268 310 312
subst 257 269 266 290 313
subst 267 7 266 314 312
+ 5 140
+ 17 268
= 317 1
+ 17 140
= 319 283
+ 102 8
+ 5 103
= 321 322
all 323
spec 34 5 149
spec 324 51 325
spec 320 1 326
subst 318 273 266 281 327
= 254 25
= 6 1
+ 1 51
spec 15 1 149
spec 14 51 332
= 1 293
= 293 1
s 242
= 298 146
add0 1
law 338
refl 336
law 340
subst 337 242 1 339 341
addS 1 0
law 343
subst 335 336 146 342 344
refl 331
law 346
subst 334 331 146 345 347
subst 330 331 140 333 348
refl 238
law 350
subst 329 146 140 349 351
subst 255 316 266 328 352
subst 255 266 7 315 353
subst 255 7 239 265 354
mp 240 253 355
mp 147 237 356
mp 89 149 357
intro 358
gen 359
mp 128 149 360
intro 361
dne 362
intro 363
gen 364
mp 131 235 365
intro 366
= 191 117
imp 368 89
all 369
imp 370 89
spec 369 1 149
+ 190 5
= 373 146
+ 102 5
= 1 375
refl 25
law 377
subst 376 25 5 149 378
subst 223 5 25 379 225
= 373 1
+ 51 42
s 25
s 375
= 1 384
= 384 1
+ 42 51
+ 5 102
+ 388 51
= 389 1
+ 1 270
= 316 273
spec 34 1 149
spec 33 51 393
spec 392 17 394
+ 1 295
+ 102 51
+ 5 397
= 398 8
+ 1 102
= 103 400
spec 15 17 149
spec 401 51 402
refl 396
law 404
subst 399 295 270 403 405
+ 388 1
= 407 322
spec 23 1 149
spec 22 17 409
spec 408 51 410
subst 390 396 391 406 411
subst 390 391 382 395 412
s 42
= 1 389
+ 42 0
s 416
+ 388 0
s 418
= 419 146
add0 42
law 421
refl 417
law 423
subst 420 416 42 422 424
addS 42 0
law 426
subst 390 417 414 425 427
refl 387
law 429
subst 415 387 414 428 430
= 384 146
spec 401 1 402
refl 383
law 434
subst 432 25 42 433 435
subst 386 414 387 431 436
subst 386 387 382 413 437
subst 385 383 382 438 435
+ 51 102
+ 440 5
= 441 1
+ 51 375
= 443 140
refl 283
law 445
subst 444 25 42 433 446
+ 440 1
+ 51 103
= 448 449
spec 286 17 287
spec 450 1 451
subst 442 283 382 447 452
= 373 13
= 190 1
= 1 397
= 397 1
+ 102 0
s 458
= 459 146
add0 17
law 461
refl 299
law 463
subst 460 258 17 462 464
addS 17 0
law 466
subst 457 299 117 465 467
refl 295
law 469
subst 456 295 117 468 470
subst 455 295 270 403 471
refl 118
law 473
subst 454 117 270 472 474
subst 381 282 382 453 475
subst 381 382 383 439 476
subst 374 25 5 380 477
mp 119 372 478
intro 479
mp 371 149 480
intro 481
gen 482
mp 97 149 483
intro 484
dne 485
intro 486
gen 487
gen 488
mp 125 367 489
intro 490
+ 202 1
= 492 17
imp 493 89
all 494
imp 495 89
v n5
+ 497 1
= 498 102
imp 499 89
all 500
imp 501 89
+ 202 8
= 503 17
spec 500 8 149
+ 497 18
= 506 1
= 1 102
+ 202 5
= 1 509
refl 103
law 511
subst 510 103 17 149 512
refl 17
law 514
subst 508 17 103 513 515
= 506 13
= 1 202
+ 497 17
= 1 519
refl 509
law 521
subst 520 509 102 149 522
refl 102
law 524
subst 518 102 509 523 525
+ 5 202
+ 1 527
+ 509 1
+ 519 5
= 1 530
= 530 1
+ 527 1
+ 17 497
+ 534 5
= 535 1
+ 1 202
+ 5 537
spec 324 1 325
spec 32 202 539
+ 5 492
+ 497 5
+ 17 542
= 543 25
+ 1 497
= 498 545
spec 15 202 149
spec 546 1 547
refl 541
law 549
subst 544 492 537 548 550
+ 534 1
+ 17 498
= 552 553
+ 375 1
= 555 321
all 556
spec 23 5 149
spec 557 202 558
spec 554 1 559
subst 536 541 538 551 560
subst 536 538 528 540 561
= 530 13
spec 546 5 547
refl 529
law 565
subst 563 509 527 564 566
subst 532 533 528 562 567
subst 531 529 528 568 566
+ 202 13
+ 5 17
+ 497 571
= 572 1
+ 1 509
+ 5 519
= 575 8
refl 574
law 577
subst 576 509 527 564 578
+ 497 8
+ 5 498
= 580 581
v n6
+ 583 8
+ 583 1
+ 5 585
= 584 586
all 587
spec 34 202 149
spec 588 1 589
spec 582 5 590
subst 573 574 528 579 591
= 506 498
refl 503
law 594
subst 593 8 13 278 595
subst 507 570 528 592 596
subst 507 528 529 569 597
subst 517 509 102 526 598
subst 507 103 17 516 599
mp 504 505 600
intro 601
mp 502 149 602
intro 603
gen 604
mp 106 149 605
intro 606
dne 607
mp 496 149 608
intro 609
gen 610
mp 106 149 611
intro 612
dne 613
intro 614
intro 615
gen 616
gen 617
gen 618
mp 116 491 619
intro 620
= 239 1
spec 96 0 149
= 258 1
subst 624 5 1 149 261
mp 622 623 625
intro 626
intro 627
gen 628
gen 629
mp 101 621 630
intro 631
spec 90 1 149
spec 3 1 149
mp 3 633 634
intro 635
gen 636
mp 93 632 637
intro 638
* 69 146
* 5 146
* 17 641
= 640 642
imp 84 643
all 644
* 59 0
* 1 0
* 5 647
= 646 648
ind 84
* 69 0
= 651 1
* 5 0
* 17 0
= 654 70
= 1 653
mul0 1
law 657
refl 647
law 659
subst 656 647 0 658 660
refl 653
law 662
subst 655 0 647 661 663
= 1 654
mul0 5
law 666
subst 665 653 0 667 663
subst 155 653 648 664 668
mul0 59
law 670
subst 652 0 648 669 671
mp 649 650 672
* 102 17
* 674 6
= 675 1
+ 82 69
* 674 5
+ 678 674
= 679 1
+ 83 69
* 102 69
+ 682 674
= 683 1
+ 59 5
* 17 685
+ 69 17
* 102 687
* 102 1
= 688 689
* 17 6
= 1 691
mulS 5 1
law 693
refl 641
law 695
subst 692 641 685 694 696
refl 686
law 698
subst 690 685 641 697 699
= 1 688
+ 69 1
* 102 702
+ 682 689
= 703 704
* 202 8
* 202 5
* 202 1
+ 707 708
= 706 709
all 710
spec 74 17 149
spec 711 59 712
spec 705 5 713
subst 701 686 681 714 699
subst 684 686 642 700 715
+ 1 674
= 679 717
refl 677
law 719
subst 718 82 83 149 720
subst 680 681 642 716 721
mulS 69 1
law 723
subst 676 677 642 722 724
intro 725
gen 726
mp 645 673 727
gen 728
gen 729
mp 87 639 730
intro 731
+ 102 17
* 733 5
= 734 1
* 1 18
* 5 733
= 737 1
* 1 17
+ 739 64
* 5 102
* 5 17
+ 741 742
= 743 1
+ 70 64
* 102 5
+ 746 742
+ 746 1
= 747 748
spec 66 1 149
spec 65 5 750
refl 745
law 752
subst 749 64 59 751 753
+ 1 742
= 743 755
spec 65 17 750
refl 740
law 758
subst 756 739 70 757 759
subst 744 745 77 754 760
* 5 103
+ 741 59
= 762 763
spec 74 1 149
spec 73 17 765
spec 764 5 766
subst 738 740 77 761 767
* 733 1
* 1 733
= 769 770
spec 66 18 149
spec 771 1 772
subst 735 736 77 768 773
gen 774
gen 775
gen 776
mp 81 732 777
intro 778
* 17 238
* 17 146
+ 69 781
= 780 782
imp 72 783
all 784
* 5 242
+ 59 653
= 786 787
ind 72
* 17 239
= 790 1
= 69 1
+ 59 0
+ 69 0
= 794 702
refl 793
law 796
subst 795 0 653 668 797
= 1 794
add0 59
law 800
subst 799 793 59 801 797
subst 792 793 787 798 802
= 790 70
refl 786
law 805
subst 804 242 1 339 806
subst 791 59 787 803 807
mp 788 789 808
* 102 254
= 810 1
* 17 9
s 18
* 102 813
= 814 1
+ 68 17
* 102 18
+ 817 102
= 818 1
+ 71 17
+ 674 746
+ 821 102
= 822 1
+ 70 17
+ 69 824
+ 746 102
+ 674 826
+ 674 1
= 827 828
* 102 6
= 1 830
mulS 17 1
law 832
refl 781
law 834
subst 831 781 824 833 835
refl 825
law 837
subst 829 824 781 836 838
+ 821 1
+ 674 748
= 840 841
* 202 102
+ 843 5
+ 844 1
+ 843 8
= 845 846
all 847
spec 23 69 149
spec 848 70 849
spec 842 17 850
subst 823 825 782 839 851
= 818 400
refl 816
law 854
subst 853 68 71 149 855
subst 819 820 782 852 856
mulS 17 8
law 858
subst 815 816 782 857 859
= 810 689
addS 5 1
law 862
refl 780
law 864
subst 861 238 9 863 865
subst 811 812 782 860 866
intro 867
gen 868
mp 785 809 869
gen 870
gen 871
mp 75 779 872
intro 873
* 146 5
= 641 875
imp 65 876
all 877
= 647 48
ind 65
= 653 1
* 0 5
= 1 882
spec 49 1 149
refl 48
law 885
subst 883 48 0 884 886
subst 881 0 48 887 658
mp 879 880 888
= 691 1
= 687 1
+ 64 5
* 6 17
= 1 893
spec 62 1 149
spec 61 5 895
refl 875
law 897
subst 894 875 892 896 898
= 687 42
refl 685
law 901
subst 900 59 64 149 902
subst 891 892 875 899 903
subst 890 685 875 904 694
intro 905
gen 906
mp 878 889 907
gen 908
mp 67 874 909
intro 910
* 6 146
+ 641 146
= 912 913
imp 61 914
all 915
* 146 0
+ 647 0
= 917 918
ind 61
* 6 0
= 921 1
+ 653 0
= 1 923
add0 647
law 925
refl 918
law 927
subst 924 918 647 926 928
subst 155 647 918 929 661
mul0 146
law 931
subst 922 0 918 930 932
mp 919 920 933
* 117 6
= 935 1
+ 58 6
* 117 5
+ 938 117
= 939 1
+ 60 6
+ 69 5
+ 942 117
= 943 1
+ 60 5
s 945
+ 942 17
s 947
= 948 1
+ 685 1
s 950
+ 687 5
s 952
= 953 1
+ 685 146
+ 687 6
= 956 241
refl 955
law 958
subst 957 685 641 697 959
= 1 956
addS 685 1
law 962
subst 961 955 951 963 959
subst 954 955 913 960 964
= 948 146
+ 942 1
+ 702 5
= 967 968
+ 674 5
+ 970 1
+ 828 5
= 971 972
all 973
spec 29 59 149
spec 974 1 975
spec 969 5 976
refl 946
law 978
subst 966 945 950 977 979
subst 949 951 913 965 980
addS 60 5
law 982
subst 944 946 913 981 983
= 939 246
refl 937
law 986
subst 985 58 60 149 987
subst 940 941 913 984 988
mulS 6 1
law 990
subst 936 937 913 989 991
intro 992
gen 993
mp 916 934 994
gen 995
mp 63 911 996
intro 997
* 51 146
= 999 146
imp 56 1000
all 1001
* 51 0
= 1003 0
ind 56
mul0 51
law 1006
mp 1004 1005 1007
* 51 6
= 1009 1
+ 55 51
* 51 5
+ 1012 51
= 1013 1
+ 55 0
s 1015
+ 1012 0
s 1017
= 1018 1
s 55
s 1012
= 1021 146
refl 1020
law 1023
subst 1022 55 1 149 1024
= 1018 146
add0 55
law 1027
refl 1016
law 1029
subst 1026 1015 55 1028 1030
subst 1019 1020 146 1025 1031
addS 55 0
law 1033
subst 1014 1016 146 1032 1034
mulS 51 1
law 1036
subst 1010 1011 146 1035 1037
intro 1038
gen 1039
mp 1002 1008 1040
mp 57 998 1041
intro 1042
* 5 51
= 1044 1
+ 647 1
+ 653 5
= 1047 1
= 1047 13
refl 1046
law 1050
subst 1049 647 0 658 1051
subst 1048 2 1 634 1052
mulS 1 0
law 1054
subst 1045 1046 1 1053 1055
gen 1056
mp 54 1043 1057
intro 1058
* 0 146
= 1060 0
imp 49 1061
all 1062
* 0 0
= 1064 0
ind 49
mul0 0
law 1067
mp 1065 1066 1068
* 0 6
= 1070 1
+ 48 0
+ 882 0
= 1073 1
add0 48
law 1075
subst 1074 48 0 149 1076
mulS 0 1
law 1078
subst 1071 1072 0 1077 1079
intro 1080
gen 1081
mp 1063 1069 1082
mp 50 1059 1083
intro 1084
= 103 25
= 102 17
imp 1086 1087
= 492 8
= 202 5
imp 1089 1090
all 1091
spec 40 17 149
spec 1092 5 1093
spec 1088 1 1094
= 375 1
= 388 1
spec 14 5 332
subst 1097 13 8 1098 149
subst 1096 42 8 1099 433
mp 36 1095 1100
intro 1101
gen 1102
gen 1103
gen 1104
mp 47 1085 1105
intro 1106
+ 17 146
= 1108 238
imp 1109 37
imp 38 1110
all 1111
= 239 242
imp 1113 94
ind 38
= 17 1
subst 624 242 1 339 149
subst 1116 239 1 1117 264
intro 1118
mp 1114 1115 1119
= 383 9
inj 25 8
law 1122
+ 102 6
= 1124 1
subst 1125 238 9 863 149
= 1 1124
addS 17 1
law 1128
refl 1108
law 1130
subst 1127 1108 383 1129 1131
subst 386 1108 9 1126 1132
mp 1121 1123 1133
mp 36 149 1134
intro 1135
intro 1136
gen 1137
mp 1112 1120 1138
gen 1139
gen 1140
mp 41 1107 1141
intro 1142
+ 102 18
= 1144 1
+ 733 5
= 1146 1
+ 571 1
+ 17 102
+ 1149 1
+ 17 103
= 1150 1151
spec 557 17 558
spec 1152 1 1153
= 1146 13
spec 401 5 402
refl 19
law 1157
subst 1155 18 571 1156 1158
subst 1147 1148 31 1154 1159
= 1 1146
+ 733 1
+ 102 25
= 1162 1163
= 529 503
all 1165
spec 23 17 149
spec 1166 5 1167
spec 1164 1 1168
subst 1161 19 20 1169 1158
subst 1145 19 31 1160 1170
gen 1171
gen 1172
gen 1173
mp 35 1143 1174
intro 1175
+ 17 13
+ 375 17
= 1 1178
spec 1166 1 1167
spec 556 5 1180
refl 26
law 1182
subst 1179 26 1177 1181 1183
= 1144 103
refl 20
law 1186
subst 1185 8 13 278 1187
subst 1145 1177 26 1184 1188
subst 1147 20 26 1189 1169
gen 1190
gen 1191
gen 1192
mp 30 1176 1193
intro 1194
+ 18 146
+ 17 238
= 1196 1197
imp 21 1198
all 1199
+ 8 0
+ 5 242
= 1201 1202
ind 21
+ 18 0
= 1205 1
= 18 25
= 1 239
refl 242
law 1209
subst 1208 242 1 339 1210
refl 8
law 1212
subst 1207 1 242 1211 1213
add0 8
law 1215
subst 1206 8 1202 1214 1216
mp 1203 1204 1217
+ 733 6
= 1219 1
s 19
s 1146
= 1222 1
s 20
s 1144
= 1225 1
+ 17 9
+ 102 813
= 1228 103
= 1 254
subst 1230 238 9 863 351
refl 1227
law 1232
subst 1229 9 238 1231 1233
= 1 1228
addS 17 8
law 1236
subst 1235 1227 1224 1237 1233
subst 1226 1227 1197 1234 1238
= 1222 146
refl 1221
law 1241
subst 1240 19 20 149 1242
subst 1223 1224 1197 1239 1243
addS 18 1
law 1245
subst 1220 1221 1197 1244 1246
intro 1247
gen 1248
mp 1200 1218 1249
gen 1250
gen 1251
mp 24 1195 1252
intro 1253
+ 146 5
= 238 1255
imp 14 1256
all 1257
= 242 2
ind 14
+ 0 5
= 1 1261
refl 2
law 1263
subst 1262 2 1 634 1264
subst 622 1 2 1265 339
mp 1259 1260 1266
= 813 1
s 13
+ 6 17
= 1 1270
spec 11 1 149
spec 10 5 1272
refl 1255
law 1274
subst 1271 1255 1269 1273 1275
= 813 146
refl 9
law 1278
subst 1277 8 13 149 1279
subst 1268 1269 1255 1276 1280
subst 255 9 1255 1281 863
intro 1282
gen 1283
mp 1258 1267 1284
gen 1285
mp 16 1254 1286
intro 1287
+ 6 146
s 238
= 1289 1290
imp 10 1291
all 1292
+ 146 0
= 1294 336
ind 10
+ 6 0
= 1297 1
= 6 146
subst 1299 1 242 1211 164
add0 146
law 1301
subst 1298 146 336 1300 1302
mp 1295 1296 1303
+ 117 6
= 1305 1
s 7
s 256
= 1308 1
s 9
s 813
= 1311 146
refl 1310
law 1313
subst 1312 9 238 1231 1314
= 1308 146
refl 1307
law 1317
subst 1316 7 9 149 1318
subst 1309 1310 1290 1315 1319
addS 6 1
law 1321
subst 1306 1307 1290 1320 1322
intro 1323
gen 1324
mp 1293 1304 1325
gen 1326
mp 12 1288 1327
intro 1328
+ 0 146
= 1330 146
imp 3 1331
all 1332
+ 0 0
= 1334 0
ind 3
add0 0
law 1337
mp 1335 1336 1338
+ 0 6
= 1340 1
s 2
s 1261
= 1343 146
refl 1342
law 1345
subst 1344 2 1 149 1346
addS 0 1
law 1348
subst 1341 1342 146 1347 1349
intro 1350
gen 1351
mp 1333 1339 1352
mp 4 1329 1353"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((Nat.succ n0) = 0) → False) → (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((Nat.succ n0) = 0) → False) ∧ (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0))))) :=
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
