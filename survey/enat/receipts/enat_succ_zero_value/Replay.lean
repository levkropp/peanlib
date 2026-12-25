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
s 2
= 1 3
= 0 2
imp 4 5
imp 5 4
bot
imp 7 8
imp 6 9
imp 10 8
all 11"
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
= 5 1
= 25 5
bot
imp 44 45
all 46
imp 47 45
imp 43 48
all 49
all 50
v n3
+ 52 1
= 53 17
imp 54 45
all 55
imp 56 45
= 53 5
imp 58 45
all 59
imp 60 45
imp 48 61
imp 57 62
all 63
all 64
all 65
+ 52 5
+ 67 1
= 68 18
imp 69 45
all 70
imp 71 45
imp 72 57
all 73
all 74
all 75
= 7 5
imp 77 45
all 78
imp 79 45
imp 80 45
all 81
= 1 0
imp 83 45
s 1
= 5 85
imp 86 45
all 87
imp 88 45
imp 84 89
all 90
imp 43 45
s 17
+ 93 1
= 94 5
imp 95 45
all 96
imp 97 45
imp 92 98
imp 48 99
all 100
all 101
= 8 17
imp 103 45
all 104
imp 105 45
imp 106 43
imp 48 107
all 108
all 109
= 94 6
imp 111 45
all 112
imp 113 45
imp 114 48
all 115
all 116
= 6 85
imp 118 43
imp 43 118
imp 120 45
imp 119 121
imp 122 45
all 123
all 124
s 0
= 85 126
imp 83 127
imp 127 83
hyp
imp 128 45
imp 129 131
spec 124 1 130
spec 123 0 133
mp 129 130 130
intro 135
intro 136
mp 132 134 137
intro 138
dne 139
mp 127 140 130
intro 141
mp 129 130 142
refl 85
law 144
subst 118 1 0 130 145
intro 146
mp 128 143 147
intro 148
gen 149
intro 150
= 8 52
imp 152 45
all 153
imp 154 45
= 17 1
imp 155 156
imp 61 157
spec 109 5 130
spec 158 1 159
s 52
+ 161 1
= 162 6
imp 163 45
all 164
imp 165 45
imp 166 61
spec 116 5 130
spec 167 1 168
= 93 1
= 162 5
imp 171 45
all 172
imp 173 45
imp 170 174
spec 50 6 130
spec 175 85 176
mp 118 177 130
mp 114 169 178
mp 48 160 179
= 7 93
imp 181 45
all 182
imp 183 45
spec 116 1 130
spec 115 5 185
= 85 6
= 6 1
imp 188 98
spec 50 85 130
spec 189 6 190
= 1 93
refl 6
law 193
subst 192 6 85 130 194
mp 187 191 195
mp 184 186 196
mp 106 180 197
intro 198
mp 119 130 199
= 93 85
subst 201 5 1 130 194
intro 202
mp 120 200 203
intro 204
gen 205
gen 206
mp 125 151 207
intro 208
+ 17 126
+ 210 1
+ 5 126
= 211 212
imp 213 45
all 214
imp 215 45
v n4
+ 217 5
+ 218 1
= 219 18
imp 220 45
all 221
imp 222 45
+ 217 1
= 224 17
imp 225 45
all 226
imp 227 45
imp 223 228
all 229
spec 75 5 130
spec 230 1 231
spec 73 126 232
= 94 212
imp 234 45
all 235
imp 236 45
= 211 93
imp 238 45
all 239
imp 240 45
+ 52 126
+ 242 1
= 243 161
imp 244 45
all 245
imp 246 45
= 243 5
imp 248 45
all 249
imp 250 45
imp 174 251
imp 247 252
+ 1 126
+ 217 126
+ 255 1
= 256 17
imp 257 45
all 258
imp 259 45
= 256 5
imp 261 45
all 262
imp 263 45
imp 48 264
imp 260 265
all 266
spec 65 212 130
spec 267 6 268
spec 253 254 269
= 212 6
= 210 1
imp 272 251
spec 50 212 130
spec 273 6 274
+ 126 5
= 25 37
spec 15 5 130
spec 277 126 278
= 1 210
+ 5 0
s 281
+ 17 0
s 283
= 284 85
add0 5
law 286
refl 282
law 288
subst 285 281 5 287 289
addS 5 0
law 291
subst 272 282 6 290 292
refl 212
law 294
subst 280 212 6 293 295
subst 170 212 276 279 296
subst 192 6 276 297 194
subst 272 276 6 298 279
mp 271 275 299
mp 241 270 300
= 7 212
imp 302 45
all 303
imp 304 45
= 162 93
imp 306 45
all 307
imp 308 45
imp 98 174
imp 309 310
s 217
+ 312 1
= 313 17
imp 314 45
all 315
imp 316 45
= 313 5
imp 318 45
all 319
imp 320 45
imp 48 321
imp 317 322
all 323
spec 65 6 130
spec 324 85 325
spec 311 254 326
mp 114 327 130
= 85 254
spec 189 254 190
+ 126 1
= 1 212
spec 15 1 130
spec 14 126 333
refl 254
law 335
subst 332 254 331 334 336
= 212 1
+ 1 0
s 339
= 282 85
add0 1
law 342
refl 340
law 344
subst 341 339 1 343 345
addS 1 0
law 347
subst 338 340 85 346 348
subst 332 254 85 349 336
subst 188 254 331 334 350
subst 188 331 254 337 351
mp 329 330 352
mp 305 328 353
mp 237 301 354
mp 216 233 355
intro 356
gen 357
gen 358
mp 117 209 359
intro 360
= 94 17
imp 362 45
all 363
imp 364 45
spec 81 5 130
= 162 17
imp 367 45
all 368
imp 369 45
imp 48 174
imp 370 371
spec 324 1 325
spec 372 5 373
imp 156 45
imp 375 174
imp 61 376
spec 101 5 130
spec 377 1 378
mp 48 379 130
mp 92 380 130
mp 98 374 381
mp 106 382 130
mp 365 366 383
intro 384
dne 385
intro 386
intro 387
gen 388
gen 389
mp 110 361 390
intro 391
spec 90 1 130
mp 84 393 130
= 313 52
imp 395 45
all 396
imp 397 45
spec 396 1 130
+ 312 5
= 400 1
= 1 52
+ 217 17
= 1 403
refl 67
law 405
subst 404 67 17 130 406
refl 17
law 408
subst 402 17 67 407 409
= 400 224
= 1 17
refl 5
law 413
subst 412 5 85 130 414
+ 1 52
+ 126 416
+ 52 85
+ 217 6
= 1 419
= 419 1
+ 52 331
+ 217 276
= 423 1
+ 126 53
+ 126 218
= 426 331
+ 1 217
= 224 428
spec 15 52 130
spec 429 1 430
refl 425
law 432
subst 427 53 416 431 433
+ 217 331
+ 126 224
= 435 436
v n5
+ 438 8
+ 438 1
+ 5 440
= 439 441
all 442
spec 29 52 130
spec 443 126 444
spec 437 1 445
subst 424 425 417 434 446
= 419 224
refl 418
law 449
subst 448 85 331 351 450
subst 421 422 417 447 451
subst 420 418 417 452 450
+ 126 52
+ 454 1
+ 126 217
+ 456 5
= 457 1
+ 456 1
= 459 436
+ 276 1
+ 126 8
= 461 462
all 463
spec 23 126 130
spec 464 52 465
spec 460 1 466
subst 458 425 417 434 467
= 400 13
= 312 1
spec 429 126 430
= 1 255
= 255 1
+ 52 0
s 474
+ 217 0
s 476
= 477 85
add0 52
law 479
refl 475
law 481
subst 478 474 52 480 482
addS 52 0
law 484
subst 473 475 161 483 485
refl 242
law 487
subst 472 242 161 486 488
subst 470 242 454 471 489
refl 162
law 491
subst 469 161 454 490 492
subst 401 455 417 468 493
subst 401 417 418 453 494
subst 411 85 5 415 495
subst 401 67 17 410 496
mp 367 399 497
intro 498
mp 398 130 499
intro 500
gen 501
mp 88 394 502
intro 503
dne 504
mp 370 130 505
intro 506
= 52 1
= 52 53
= 1 5
refl 1
law 511
subst 510 1 0 130 512
= 1 474
add0 17
law 515
refl 283
law 517
subst 514 283 17 516 518
subst 509 0 1 513 519
subst 508 25 5 130 520
mp 32 130 521
intro 522
dne 523
mp 370 130 524
intro 525
mp 84 507 526
intro 527
dne 528
mp 370 130 529
intro 530
gen 531
mp 47 130 532
intro 533
dne 534
intro 535
intro 536
gen 537
gen 538
mp 102 392 539
intro 540
= 85 0
imp 542 45
imp 118 45
all 544
imp 545 45
imp 543 546
imp 90 547
all 548
= 0 0
imp 550 45
= 0 85
imp 552 45
all 553
imp 554 45
imp 551 555
ind 90
refl 0
law 558
mp 550 130 559
intro 560
dne 561
intro 562
mp 556 557 563
= 85 85
spec 544 1 130
mp 565 566 145
intro 567
intro 568
intro 569
gen 570
mp 549 564 571
mp 91 541 572
intro 573
nz 1
law 575
+ 5 85
= 577 281
+ 1 6
= 579 339
= 6 0
imp 580 581
+ 1 93
= 583 13
= 93 5
imp 584 585
all 586
spec 41 85 130
spec 587 0 588
spec 582 5 589
+ 17 6
= 591 1
+ 93 5
= 593 1
= 1 283
refl 281
law 596
subst 595 281 5 287 597
subst 594 5 281 598 130
+ 126 13
= 1 593
+ 126 17
+ 602 5
= 603 1
+ 126 18
= 605 331
spec 277 1 278
refl 462
law 608
subst 606 8 13 607 609
+ 602 1
+ 126 25
= 611 612
spec 464 5 465
spec 613 1 614
subst 604 462 600 610 615
= 593 13
refl 7
law 618
subst 617 6 276 297 619
subst 594 461 600 616 620
subst 601 7 600 621 619
+ 5 331
+ 17 276
= 624 1
+ 17 331
= 626 612
+ 52 8
+ 5 53
= 628 629
all 630
spec 29 5 130
spec 631 126 632
spec 627 1 633
subst 625 462 600 610 634
= 591 25
refl 577
law 637
subst 636 85 331 351 638
subst 592 623 600 635 639
subst 592 600 7 622 640
subst 592 7 281 599 641
mp 578 590 642
mp 542 576 643
mp 45 130 644
intro 645
gen 646
mp 79 130 647
intro 648
dne 649
intro 650
gen 651
mp 82 574 652
intro 653
= 224 52
imp 655 45
all 656
imp 657 45
spec 656 1 130
+ 53 5
= 660 18
= 219 53
= 218 52
imp 662 663
+ 438 17
+ 665 1
= 666 8
= 665 5
imp 667 668
all 669
spec 35 53 130
spec 670 17 671
spec 664 5 672
+ 218 17
= 674 1
+ 5 52
+ 1 676
+ 403 5
= 1 678
= 678 1
+ 676 1
+ 17 217
+ 682 5
= 683 1
+ 5 416
spec 631 1 632
spec 27 52 686
+ 17 218
= 688 25
refl 629
law 690
subst 689 53 416 431 691
+ 682 1
+ 17 224
= 693 694
= 68 628
all 696
spec 23 5 130
spec 697 52 698
spec 695 1 699
subst 684 629 685 692 700
subst 684 685 677 687 701
= 678 13
spec 429 5 430
refl 68
law 705
subst 703 67 676 704 706
subst 680 681 677 702 707
subst 679 68 677 708 706
+ 416 5
+ 5 217
+ 711 17
= 712 1
+ 1 67
+ 5 403
= 715 8
refl 714
law 717
subst 716 67 676 704 718
+ 711 1
+ 5 224
= 720 721
spec 23 1 130
spec 22 52 723
spec 722 5 724
subst 713 714 677 719 725
= 674 37
refl 660
law 728
subst 727 53 416 431 729
subst 675 710 677 726 730
subst 675 677 68 709 731
subst 675 68 18 130 732
mp 661 673 733
mp 54 659 734
intro 735
mp 658 130 736
intro 737
gen 738
mp 71 130 739
intro 740
dne 741
intro 742
gen 743
gen 744
gen 745
mp 76 654 746
intro 747
= 440 52
imp 749 45
all 750
imp 751 45
+ 217 8
= 753 17
spec 750 8 130
+ 438 18
= 756 1
= 1 218
refl 53
law 759
subst 758 53 17 130 760
subst 402 17 53 761 409
= 756 13
= 1 217
= 1 665
refl 218
law 766
subst 765 218 52 130 767
refl 52
law 769
subst 764 52 218 768 770
+ 1 711
+ 665 5
= 1 773
= 773 1
+ 17 438
+ 776 5
= 777 1
+ 5 428
spec 27 217 686
+ 438 5
+ 17 781
= 782 25
+ 1 438
= 440 784
spec 15 217 130
spec 785 1 786
refl 721
law 788
subst 783 224 428 787 789
+ 776 1
+ 17 440
= 791 792
spec 697 217 698
spec 793 1 794
subst 778 721 779 790 795
subst 778 779 772 780 796
= 773 13
spec 785 5 786
refl 219
law 800
subst 798 218 711 799 801
subst 775 720 772 797 802
subst 774 219 772 803 801
+ 217 13
+ 5 17
+ 438 806
= 807 1
+ 1 218
+ 5 665
= 810 8
refl 809
law 812
subst 811 218 711 799 813
v n6
+ 815 8
+ 815 1
+ 5 817
= 816 818
all 819
spec 29 217 130
spec 820 1 821
spec 442 5 822
subst 808 809 772 814 823
= 756 440
refl 753
law 826
subst 825 8 13 607 827
subst 757 805 772 824 828
subst 757 772 219 804 829
subst 763 218 52 771 830
subst 757 53 17 762 831
mp 754 755 832
intro 833
mp 752 130 834
intro 835
gen 836
mp 56 130 837
intro 838
dne 839
mp 228 130 840
intro 841
gen 842
mp 56 130 843
intro 844
dne 845
intro 846
intro 847
gen 848
gen 849
gen 850
mp 66 748 851
intro 852
= 281 1
spec 46 0 130
= 283 1
subst 856 5 1 130 287
mp 854 855 857
intro 858
intro 859
gen 860
gen 861
mp 51 853 862
intro 863
= 53 25
= 52 17
imp 865 866
= 224 8
= 217 5
imp 868 869
all 870
spec 35 17 130
spec 871 5 872
spec 867 1 873
= 67 1
= 676 1
spec 14 5 333
subst 876 13 8 877 130
= 53 416
spec 15 17 130
spec 879 1 880
subst 875 37 8 878 881
mp 31 874 882
intro 883
gen 884
gen 885
gen 886
mp 42 864 887
intro 888
+ 17 85
= 890 577
imp 891 32
imp 33 892
all 893
= 281 339
imp 895 43
ind 33
subst 856 339 1 343 130
subst 156 281 1 898 598
intro 899
mp 896 897 900
s 25
= 902 9
inj 25 8
law 904
s 67
= 906 1
+ 52 6
= 908 1
addS 5 1
law 910
subst 909 577 9 911 130
= 1 908
addS 17 1
law 914
refl 890
law 916
subst 913 890 902 915 917
subst 907 890 9 912 918
mp 903 905 919
mp 31 130 920
intro 921
intro 922
gen 923
mp 894 901 924
gen 925
gen 926
mp 36 889 927
intro 928
+ 52 18
= 930 1
+ 52 17
+ 932 5
= 933 1
+ 806 1
+ 17 52
+ 936 1
+ 17 53
= 937 938
spec 697 17 698
spec 939 1 940
= 933 13
spec 879 5 880
refl 19
law 944
subst 942 18 806 943 945
subst 934 935 26 941 946
= 1 933
+ 932 1
+ 52 25
= 949 950
= 219 753
all 952
spec 23 17 130
spec 953 5 954
spec 951 1 955
subst 948 19 20 956 945
subst 931 19 26 947 957
gen 958
gen 959
gen 960
mp 30 929 961
intro 962
+ 18 85
+ 17 577
= 964 965
imp 21 966
all 967
+ 8 0
+ 5 339
= 969 970
ind 21
+ 18 0
= 973 1
= 18 25
= 1 281
refl 339
law 977
subst 976 339 1 343 978
refl 8
law 980
subst 975 1 339 979 981
add0 8
law 983
subst 974 8 970 982 984
mp 971 972 985
+ 932 6
= 987 1
s 19
s 933
= 990 1
s 20
s 930
= 993 1
+ 17 9
s 18
+ 52 996
= 997 53
= 1 591
subst 999 577 9 911 638
refl 995
law 1001
subst 998 9 577 1000 1002
= 1 997
addS 17 8
law 1005
subst 1004 995 992 1006 1002
subst 994 995 965 1003 1007
= 990 85
refl 989
law 1010
subst 1009 19 20 130 1011
subst 991 992 965 1008 1012
addS 18 1
law 1014
subst 988 989 965 1013 1015
intro 1016
gen 1017
mp 968 986 1018
gen 1019
gen 1020
mp 24 963 1021
intro 1022
+ 85 5
= 577 1024
imp 14 1025
all 1026
= 339 2
ind 14
+ 0 5
= 1 1030
spec 3 1 130
refl 2
law 1033
subst 1031 2 1 1032 1034
subst 854 1 2 1035 343
mp 1028 1029 1036
= 996 1
s 13
+ 6 17
= 1 1040
spec 11 1 130
spec 10 5 1042
refl 1024
law 1044
subst 1041 1024 1039 1043 1045
= 996 85
refl 9
law 1048
subst 1047 8 13 130 1049
subst 1038 1039 1024 1046 1050
subst 592 9 1024 1051 911
intro 1052
gen 1053
mp 1027 1037 1054
gen 1055
mp 16 1023 1056
intro 1057
+ 6 85
s 577
= 1059 1060
imp 10 1061
all 1062
+ 85 0
= 1064 340
ind 10
+ 6 0
= 1067 1
subst 118 1 339 979 145
add0 85
law 1070
subst 1068 85 340 1069 1071
mp 1065 1066 1072
+ 93 6
= 1074 1
s 7
s 593
= 1077 1
s 9
s 996
= 1080 85
refl 1079
law 1082
subst 1081 9 577 1000 1083
= 1077 85
refl 1076
law 1086
subst 1085 7 9 130 1087
subst 1078 1079 1060 1084 1088
addS 6 1
law 1090
subst 1075 1076 1060 1089 1091
intro 1092
gen 1093
mp 1063 1073 1094
gen 1095
mp 12 1058 1096
intro 1097
+ 0 85
= 1099 85
imp 3 1100
all 1101
+ 0 0
= 1103 0
ind 3
add0 0
law 1106
mp 1104 1105 1107
+ 0 6
= 1109 1
s 2
s 1030
= 1112 85
refl 1111
law 1114
subst 1113 2 1 130 1115
addS 0 1
law 1117
subst 1110 1111 85 1116 1118
intro 1119
gen 1120
mp 1102 1108 1121
mp 4 1098 1122"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((Nat.succ n0) = (Nat.succ 0)) → (n0 = 0)) → (((n0 = 0) → ((Nat.succ n0) = (Nat.succ 0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((Nat.succ n0) = (Nat.succ 0)) → (n0 = 0)) ∧ ((n0 = 0) → ((Nat.succ n0) = (Nat.succ 0))))) :=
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
