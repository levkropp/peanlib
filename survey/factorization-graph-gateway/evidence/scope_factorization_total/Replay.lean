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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
+ 13 3
= 27 1
imp 28 7
all 29
imp 30 7
= 11 0
imp 31 32
= 13 0
imp 34 32
* 1 11
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 5 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 5
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 13
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 11
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n8
* 11 76
s 77
+ 78 3
s 51
* 80 13
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 66 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 57 96
all 97
all 98
s 13
+ 100 3
v n5
s 102
* 103 11
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 13
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 99 119
imp 120 7
imp 121 7
imp 50 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
* 3 11
= 131 66
imp 132 7
imp 130 133
imp 134 7
imp 135 7
all 136
imp 137 7
= 4 13
imp 139 7
all 140
imp 141 7
imp 34 7
* 13 3
= 144 11
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 142 150
imp 151 7
imp 138 152
imp 153 7
imp 154 7
imp 35 155
imp 156 7
imp 157 7
imp 33 158
imp 159 7
imp 160 7
all 161
imp 162 7
imp 26 163
imp 26 7
= 3 0
imp 165 166
imp 167 7
imp 164 168
imp 169 7
imp 170 7
all 171
imp 172 7
all 173
all 174"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
imp 173 108
all 216
all 217
s 51
+ 219 1
* 51 5
s 221
= 220 222
imp 223 89
all 224
imp 225 89
* 1 222
+ 227 51
= 17 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
= 169 0
imp 236 89
all 237
imp 238 89
* 168 112
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 127 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
v n5
* 5 255
s 256
+ 257 1
s 168
* 259 112
s 260
= 258 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 256
= 127 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
imp 254 274
imp 239 275
all 276
all 277
imp 235 89
imp 278 279
imp 280 89
imp 281 89
imp 235 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
s 127
+ 292 1
= 293 112
imp 294 89
all 295
imp 296 89
+ 51 1
= 298 17
imp 299 89
all 300
imp 301 89
s 146
+ 303 1
= 304 148
imp 305 89
all 306
imp 307 89
imp 108 308
imp 302 309
imp 297 310
all 311
all 312
all 313
all 314
= 7 17
imp 316 89
all 317
imp 318 89
imp 200 319
all 320
all 321
= 298 6
imp 323 89
all 324
imp 325 89
all 326
= 298 5
imp 328 89
all 329
imp 330 89
= 298 69
imp 332 89
all 333
imp 334 89
imp 331 335
imp 302 336
all 337
all 338
* 112 1
= 340 17
imp 341 89
all 342
imp 343 89
= 340 69
imp 345 89
all 346
imp 347 89
imp 344 348
all 349
all 350
all 351
= 25 69
imp 353 89
all 354
imp 355 89
imp 331 356
all 357
all 358
= 8 112
imp 360 89
all 361
imp 362 89
= 59 17
imp 364 89
all 365
imp 366 89
imp 363 367
imp 331 368
all 369
imp 121 89
imp 370 371
imp 372 89
imp 373 89
imp 331 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
s 112
= 7 382
imp 383 89
all 384
imp 385 89
* 382 1
+ 387 5
= 388 17
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 395 89
all 396
imp 397 89
all 398
all 399
* 241 1
+ 401 5
= 402 127
imp 403 89
all 404
imp 405 89
imp 406 89
imp 245 407
imp 408 89
imp 409 254
all 410
all 411
all 412
all 413
imp 254 89
all 415
imp 416 89
all 417
all 418
all 419
imp 331 197
all 421
* 5 5
* 5 423
s 424
= 58 425
imp 426 89
all 427
imp 428 89
imp 331 429
all 430
* 112 17
* 432 59
* 148 70
= 433 434
all 435
all 436
all 437
all 438
= 298 127
imp 440 89
all 441
imp 442 89
= 8 127
imp 444 89
all 445
imp 446 89
= 59 255
imp 448 89
all 449
imp 450 89
imp 447 451
imp 331 452
all 453
= 25 112
imp 455 89
all 456
imp 457 89
* 168 255
s 459
* 460 5
* 382 255
s 462
* 463 1
s 464
= 461 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 319 472
imp 458 473
imp 454 474
imp 443 475
all 476
all 477
all 478
all 479
s 70
* 5 481
+ 482 1
* 17 483
s 484
s 69
* 486 481
= 485 487
all 488
all 489
all 490
= 59 112
imp 492 89
all 493
imp 494 89
imp 204 495
imp 331 496
all 497
= 7 112
imp 499 89
all 500
imp 501 89
* 6 127
s 503
* 504 1
* 382 127
s 506
* 507 17
s 508
= 505 509
imp 510 89
all 511
imp 512 89
imp 502 513
all 514
imp 515 89
all 516
imp 517 89
imp 498 518
imp 302 519
all 520
all 521
s 387
+ 432 5
* 523 524
+ 17 525
* 1 524
+ 527 17
* 528 382
+ 529 5
= 526 530
all 531
all 532
all 533
all 534
= 169 507
imp 536 89
all 537
imp 538 89
* 1 507
+ 540 17
= 255 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
* 507 1
= 549 5
imp 550 89
all 551
imp 552 89
+ 255 5
= 554 541
imp 555 89
all 556
imp 557 89
imp 558 89
imp 539 559
imp 560 89
imp 553 561
imp 548 562
all 563
all 564
all 565
all 566
all 567
= 298 112
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 363 576
imp 331 577
all 578
= 5 541
imp 580 89
all 581
imp 582 89
imp 583 89
imp 539 584
imp 585 89
= 169 255
imp 587 89
all 588
imp 589 89
v n6
* 168 591
s 592
= 7 593
imp 594 89
all 595
imp 596 89
v n7
* 1 593
+ 599 5
= 598 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 597 605
imp 606 89
= 112 600
imp 608 89
all 609
imp 610 89
imp 611 89
imp 597 612
imp 613 89
imp 607 614
imp 590 615
all 616
all 617
imp 618 89
imp 586 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 363 624
imp 579 625
imp 572 626
all 627
all 628
all 629
all 630
imp 254 447
all 632
all 633
all 634
all 635
s 255
= 293 637
imp 638 89
all 639
imp 640 89
* 292 5
+ 642 112
= 643 255
* 292 1
+ 645 17
= 646 255
imp 647 204
imp 644 648
imp 641 649
all 650
all 651
all 652
all 653
all 654
all 655
= 169 382
imp 657 89
all 658
imp 659 89
+ 387 17
= 661 127
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
= 388 127
imp 669 89
all 670
imp 671 89
imp 672 89
imp 386 673
imp 674 89
imp 675 104
imp 668 676
all 677
all 678
all 679
all 680
imp 254 409
all 682
all 683
all 684
all 685
= 7 507
imp 687 89
all 688
imp 689 89
+ 540 5
= 255 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
imp 698 104
imp 548 699
all 700
all 701
all 702
all 703
all 704
= 128 5
imp 706 89
all 707
imp 708 89
* 168 127
s 710
= 7 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 5
= 112 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
imp 607 724
imp 590 725
all 726
all 727
imp 728 89
all 729
imp 730 89
imp 709 731
imp 370 732
imp 331 733
all 734
all 735
all 736
all 737
+ 382 1
s 642
= 739 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 112
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 169 591
imp 754 89
all 755
imp 756 89
* 168 598
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n8
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
imp 773 254
imp 757 774
all 775
all 776
imp 777 89
imp 753 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
all 786
all 787
all 788
all 789
* 168 764
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n9
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 607
imp 590 807
all 808
all 809
= 169 112
imp 811 89
all 812
imp 813 89
= 255 717
imp 815 89
all 816
imp 817 89
imp 818 89
imp 715 819
imp 820 89
imp 821 607
imp 814 822
imp 810 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
* 5 598
s 832
+ 833 1
= 834 261
imp 835 89
all 836
imp 837 89
+ 266 832
= 127 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 254 846
imp 757 847
all 848
all 849
imp 753 89
imp 850 851
imp 852 89
imp 853 89
imp 235 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 591
= 169 863
imp 864 89
all 865
imp 866 89
imp 867 847
all 868
all 869
* 112 255
s 871
+ 872 1
s 292
* 874 5
s 875
= 873 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 871
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 870 890
imp 891 89
imp 892 89
imp 235 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 862 901
all 902
all 903
all 904
= 128 51
imp 906 89
all 907
imp 908 89
= 5 0
imp 909 910
= 17 0
imp 912 910
= 169 598
imp 914 89
all 915
imp 916 89
* 5 797
s 918
+ 919 1
= 920 261
imp 921 89
all 922
imp 923 89
+ 266 918
= 127 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 254 932
imp 917 933
all 934
all 935
* 637 5
s 937
= 739 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 112
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 89
imp 936 952
imp 953 89
imp 954 89
imp 235 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
= 64 112
imp 964 89
imp 963 965
imp 966 89
imp 967 89
all 968
imp 969 89
= 220 127
imp 971 89
all 972
imp 973 89
imp 912 89
* 127 1
= 976 5
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 974 982
imp 983 89
imp 970 984
imp 985 89
imp 986 89
imp 913 987
imp 988 89
imp 989 89
imp 911 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
all 999
= 220 5
imp 1001 89
all 1002
imp 1003 89
= 1 51
imp 1005 89
= 1 5
imp 1006 1007
imp 367 1008
all 1009
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
= 220 17
imp 1015 89
all 1016
imp 1017 89
= 1 17
imp 1006 1019
imp 495 1020
all 1021
imp 1022 89
imp 1018 1023
imp 1024 89
= 113 51
imp 1026 89
all 1027
imp 1028 89
imp 1029 910
= 112 0
imp 1031 910
* 5 764
s 1033
+ 1034 1
= 1035 261
imp 1036 89
all 1037
imp 1038 89
+ 266 1033
= 127 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 254 1047
imp 917 1048
all 1049
all 1050
imp 1051 952
imp 1052 89
imp 1053 89
imp 235 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 64 127
imp 1063 89
imp 1062 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
= 220 112
imp 1070 89
all 1071
imp 1072 89
imp 1031 89
= 340 5
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1074 1079
imp 1073 1080
imp 1081 89
imp 1069 1082
imp 1083 89
imp 1084 89
imp 1032 1085
imp 1086 89
imp 1087 89
imp 1030 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1025 1093
imp 1025 89
imp 1095 191
imp 1096 89
imp 1094 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
hyp
= 25 51
imp 1104 89
all 1105
imp 1106 89
= 0 0
imp 1107 1108
imp 912 1108
imp 239 847
all 1111
all 1112
= 739 222
imp 1114 89
all 1115
imp 1116 89
+ 227 112
= 17 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
imp 1125 89
imp 1113 1126
imp 1127 89
imp 1128 89
imp 235 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 965
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
= 70 5
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 975 1147
imp 1018 1148
imp 1149 89
imp 1142 1150
imp 1151 89
imp 1152 89
imp 1110 1153
imp 1154 89
imp 1155 89
imp 1109 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1013 1161
imp 1014 1108
imp 1163 89
imp 1162 1164
imp 1165 89
spec 1100 0 1103
mp 1013 1103 1103
intro 1168
dne 1169
intro 1170
mp 1162 1103 1171
refl 0
law 1173
intro 1174
mp 1163 1172 1175
intro 1176
mp 1166 1167 1177
intro 1178
mp 1102 1103 1179
intro 1180
imp 1093 89
all 1182
spec 999 1 1103
spec 998 5 1184
= 1 112
imp 1006 1186
imp 576 1187
all 1188
imp 1189 89
imp 1073 1190
imp 1191 89
= 127 0
imp 1193 910
= 64 255
imp 1195 89
imp 963 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1193 89
imp 1202 981
imp 974 1203
imp 1204 89
imp 1201 1205
imp 1206 89
imp 1207 89
imp 1194 1208
imp 1209 89
imp 1210 89
imp 911 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1192 1216
imp 1192 89
imp 1218 191
imp 1219 89
imp 1217 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
spec 1223 1 1103
intro 1103
mp 1094 1103 1227
mp 1025 1103 1103
intro 1229
dne 1230
intro 1231
mp 1096 1228 1232
intro 1233
mp 1099 1226 1234
intro 1235
mp 1225 1103 1236
intro 1237
gen 1238
mp 1183 1185 1239
intro 1240
dne 1241
mp 1102 1103 1242
intro 1243
mp 1014 1181 1244
intro 1245
dne 1246
gen 1247
gen 1248
intro 1249
+ 255 1
= 1251 51
imp 1252 89
all 1253
imp 1254 89
imp 1255 910
v n10
* 5 1257
s 1258
+ 1259 1
= 1260 261
imp 1261 89
all 1262
imp 1263 89
+ 266 1258
= 127 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 254 1272
imp 917 1273
all 1274
all 1275
imp 1276 952
imp 1277 89
imp 1278 89
imp 235 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 965
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
= 220 255
imp 1293 89
all 1294
imp 1295 89
* 255 1
= 1297 5
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 975 1302
imp 1296 1303
imp 1304 89
imp 1292 1305
imp 1306 89
imp 1307 89
imp 913 1308
imp 1309 89
imp 1310 89
imp 1256 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
spec 999 5 1103
spec 1319 1 1320
imp 1287 1064
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1074 1302
imp 1296 1327
imp 1328 89
imp 1326 1329
imp 1330 89
imp 1331 89
imp 1032 1332
imp 1333 89
imp 1334 89
imp 1256 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
+ 591 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 910
v n11
* 5 1350
s 1351
+ 1352 1
= 1353 261
imp 1354 89
all 1355
imp 1356 89
+ 266 1351
= 127 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 254 1365
imp 917 1366
all 1367
all 1368
imp 1369 952
imp 1370 89
imp 1371 89
imp 235 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 1196
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
= 220 591
imp 1386 89
all 1387
imp 1388 89
* 591 1
= 1390 5
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1202 1395
imp 1389 1396
imp 1397 89
imp 1385 1398
imp 1399 89
imp 1400 89
imp 1194 1401
imp 1402 89
imp 1403 89
imp 1349 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1255 912
imp 1031 912
= 169 764
imp 1415 89
all 1416
imp 1417 89
imp 1418 1273
all 1419
all 1420
* 863 5
s 1422
= 739 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 112
= 17 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
imp 1436 89
imp 1421 1437
imp 1438 89
imp 1439 89
imp 235 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 1064
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 1329
imp 1454 89
imp 1455 89
imp 1414 1456
imp 1457 89
imp 1458 89
imp 1413 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
spec 1410 5 1103
spec 1462 1 1103
mp 992 1466 1103
intro 1467
mp 1464 1465 1468
intro 1469
mp 1412 1103 1470
intro 1471
gen 1472
mp 994 1103 1473
intro 1474
dne 1475
mp 1343 1103 1476
intro 1477
gen 1478
mp 997 1321 1479
intro 1480
dne 1481
gen 1482
gen 1483
mp 1000 1250 1484
intro 1485
imp 319 1319
all 1487
all 1488
= 7 6
imp 1490 89
all 1491
imp 1492 89
= 7 168
imp 1494 89
all 1495
imp 1496 89
imp 1497 1319
imp 1380 965
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 975 1395
imp 1389 1504
imp 1505 89
imp 1503 1506
imp 1507 89
imp 1508 89
imp 913 1509
imp 1510 89
imp 1511 89
imp 1349 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 319 1520
all 1521
spec 1522 193 1103
spec 1498 1 1523
spec 92 193 1103
mp 1493 1524 1525
gen 1526
intro 1527
all 1498
imp 1488 1529
all 1530
= 7 0
imp 1532 89
all 1533
imp 1534 89
imp 1535 998
all 1536
ind 1488
spec 181 1 1103
imp 97 186
imp 239 1540
= 739 17
imp 1542 89
all 1543
imp 1544 89
= 739 5
imp 1546 89
all 1547
imp 1548 89
imp 108 1549
imp 1545 1550
all 1551
spec 125 193 1103
spec 1552 0 1553
spec 1541 1 1554
mp 1535 1555 1103
spec 97 1 1103
mp 97 1556 1557
mp 180 1539 1558
intro 1559
dne 1560
intro 1561
gen 1562
mp 1537 1538 1563
imp 1029 89
imp 909 1108
imp 910 1108
imp 239 933
all 1568
all 1569
imp 1570 1126
imp 1571 89
imp 1572 89
imp 235 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 64 17
imp 1582 89
imp 1581 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 910 89
imp 1589 981
imp 974 1590
imp 1591 89
imp 1588 1592
imp 1593 89
imp 1594 89
imp 1567 1595
imp 1596 89
imp 1597 89
imp 1566 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
spec 1317 0 1103
imp 1029 1108
imp 191 1108
imp 239 1048
all 1607
all 1608
imp 1609 1126
imp 1610 89
imp 1611 89
imp 235 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 64 5
imp 1621 89
imp 1620 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 192 1079
imp 1073 1628
imp 1629 89
imp 1627 1630
imp 1631 89
imp 1632 89
imp 1606 1633
imp 1634 89
imp 1635 89
imp 1605 1636
imp 1637 89
spec 1601 1 1103
mp 1605 1103 1175
mp 1606 1103 1175
imp 1113 279
imp 1642 89
imp 1643 89
imp 235 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 56 89
imp 1652 1653
imp 1654 89
spec 1625 51 1103
spec 290 17 1103
mp 1652 1103 1657
spec 56 1 1103
mp 56 1658 1659
intro 1660
mp 1655 1656 1661
intro 1662
mp 1627 1103 1663
intro 1227
mp 1629 1664 1665
intro 1666
mp 1632 1641 1667
intro 1668
mp 1635 1640 1669
intro 1670
mp 1638 1639 1671
intro 1672
mp 1603 1604 1673
intro 1674
mp 1319 1103 1675
intro 1676
imp 1380 1064
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1074 1395
imp 1389 1683
imp 1684 89
imp 1682 1685
imp 1686 89
imp 1687 89
imp 1032 1688
imp 1689 89
imp 1690 89
imp 1349 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
+ 598 1
= 1700 51
imp 1701 89
all 1702
imp 1703 89
imp 1704 910
v n12
* 5 1706
s 1707
+ 1708 1
= 1709 261
imp 1710 89
all 1711
imp 1712 89
+ 266 1707
= 127 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 254 1721
imp 917 1722
all 1723
all 1724
imp 1725 952
imp 1726 89
imp 1727 89
imp 235 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 965
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
= 220 598
imp 1742 89
all 1743
imp 1744 89
* 598 1
= 1746 5
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 975 1751
imp 1745 1752
imp 1753 89
imp 1741 1754
imp 1755 89
imp 1756 89
imp 913 1757
imp 1758 89
imp 1759 89
imp 1705 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 502 1768
spec 1769 1 1103
+ 222 1
= 1771 17
imp 1772 89
all 1773
imp 1774 89
= 7 222
imp 1776 89
all 1777
imp 1778 89
* 51 17
s 1780
= 169 1781
imp 1782 89
all 1783
imp 1784 89
+ 1781 1
= 1786 5
imp 1787 89
all 1788
imp 1789 89
imp 1790 186
imp 1785 1791
s 55
spec 1552 1793 1553
spec 1792 5 1794
= 193 1793
= 6 1
imp 1797 186
spec 110 193 1103
spec 1798 1793 1799
= 1 222
= 222 1
+ 1 51
spec 15 1 1103
spec 14 51 1804
+ 5 51
= 1 1806
= 1806 1
+ 1 0
s 1809
+ 5 0
s 1811
= 1812 193
add0 1
law 1814
refl 1810
law 1816
subst 1813 1809 1 1815 1817
addS 1 0
law 1819
subst 1808 1810 193 1818 1820
refl 1803
law 1822
subst 1807 1803 193 1821 1823
= 222 193
refl 1793
law 1826
subst 1825 55 1 1659 1827
subst 1802 193 1803 1824 1828
subst 1802 1803 298 1805 1829
subst 1801 1793 298 1830 1827
subst 1797 1803 298 1805 1824
subst 1797 298 1793 1831 1832
mp 1796 1800 1833
mp 1779 1795 1834
* 127 5
+ 1836 1
= 1837 17
imp 1838 89
all 1839
imp 1840 89
= 1771 1836
imp 1842 89
all 1843
imp 1844 89
* 255 17
= 1786 1846
imp 1847 89
all 1848
imp 1849 89
+ 1846 1
= 1851 5
imp 1852 89
all 1853
imp 1854 89
imp 1855 1790
imp 1850 1856
* 51 112
s 1858
+ 1859 1
= 1860 17
imp 1861 89
all 1862
imp 1863 89
= 1860 5
imp 1865 89
all 1866
imp 1867 89
imp 108 1868
imp 1864 1869
all 1870
spec 125 1793 1103
spec 1871 340 1872
spec 1857 5 1873
* 255 5
= 1786 1875
imp 1876 89
all 1877
imp 1878 89
imp 108 1879
imp 302 1880
imp 1296 1881
* 591 5
= 1786 1883
imp 1884 89
all 1885
imp 1886 89
imp 108 1887
imp 302 1888
imp 1389 1889
all 1890
= 1786 148
imp 1892 89
all 1893
imp 1894 89
imp 108 1895
imp 302 1896
imp 1073 1897
all 1898
all 1899
spec 314 51 1103
spec 1900 112 1901
spec 1891 1 1902
spec 1882 1 1903
imp 909 89
= 1251 5
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
= 7 255
imp 1911 89
all 1912
imp 1913 89
imp 1910 1914
spec 321 112 1103
spec 1915 51 1916
mp 1905 1917 1103
mp 974 1904 1918
= 0 1
imp 1920 89
imp 1921 331
imp 97 1922
spec 210 0 1103
spec 1923 1 1924
mp 97 1925 1557
= 17 1
= 976 0
refl 1
law 1929
subst 1007 1 0 1103 1930
mul0 112
law 1932
subst 1928 0 1 1931 1933
= 1 1836
refl 340
law 1936
subst 1935 340 5 1103 1937
subst 1927 340 0 1934 1938
mp 910 1103 1939
intro 1940
subst 191 0 1 1103 1174
mp 191 1941 1942
intro 1943
mp 1921 1926 1944
mp 331 1919 1945
spec 92 1 1103
mp 92 1946 1947
mp 1845 1874 1948
= 1836 1
imp 1950 1855
spec 110 340 1103
spec 1951 5 1952
mp 1075 1953 1103
mp 1841 1949 1954
mp 1775 1835 1955
mp 319 1770 1956
imp 1736 1196
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1202 1751
imp 1745 1963
imp 1964 89
imp 1962 1965
imp 1966 89
imp 1967 89
imp 1194 1968
imp 1969 89
imp 1970 89
imp 1705 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
+ 764 1
= 1980 51
imp 1981 89
all 1982
imp 1983 89
imp 1984 910
= 255 0
imp 1986 910
v n13
* 5 1988
s 1989
+ 1990 1
= 1991 261
imp 1992 89
all 1993
imp 1994 89
+ 266 1989
= 127 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
imp 254 2003
imp 917 2004
all 2005
all 2006
imp 2007 952
imp 2008 89
imp 2009 89
imp 235 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 64 591
imp 2019 89
imp 2018 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 220 764
imp 2026 89
all 2027
imp 2028 89
imp 1986 89
* 764 1
= 2031 5
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2029 2037
imp 2038 89
imp 2025 2039
imp 2040 89
imp 2041 89
imp 1987 2042
imp 2043 89
imp 2044 89
imp 1985 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
+ 797 1
= 2054 51
imp 2055 89
all 2056
imp 2057 89
imp 2058 910
= 591 0
imp 2060 910
v n14
* 5 2062
s 2063
+ 2064 1
= 2065 261
imp 2066 89
all 2067
imp 2068 89
+ 266 2063
= 127 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
imp 254 2077
imp 917 2078
all 2079
all 2080
imp 2081 952
imp 2082 89
imp 2083 89
imp 235 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
= 64 598
imp 2093 89
imp 2092 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
= 220 797
imp 2100 89
all 2101
imp 2102 89
imp 2060 89
* 797 1
= 2105 5
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2103 2111
imp 2112 89
imp 2099 2113
imp 2114 89
imp 2115 89
imp 2061 2116
imp 2117 89
imp 2118 89
imp 2059 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 382 0
imp 1984 2128
imp 1986 2128
s 797
= 169 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 2004
all 2136
all 2137
s 598
s 2139
* 2140 5
s 2141
= 739 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 112
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
imp 2155 89
imp 2138 2156
imp 2157 89
imp 2158 89
imp 235 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 2020
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 2039
imp 2173 89
imp 2174 89
imp 2130 2175
imp 2176 89
imp 2177 89
imp 2129 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
spec 2125 168 1103
= 168 0
imp 1704 2185
imp 1193 2185
s 764
= 169 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 1722
all 2193
all 2194
s 863
* 2196 5
s 2197
= 739 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 112
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
imp 2211 89
imp 2195 2212
imp 2213 89
imp 2214 89
imp 235 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
* 1 17
= 2224 255
imp 2225 89
imp 2223 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 1746 17
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 1202 2236
imp 1745 2237
imp 2238 89
imp 2231 2239
imp 2240 89
imp 2241 89
imp 2187 2242
imp 2243 89
imp 2244 89
imp 2186 2245
imp 2246 89
spec 2181 5 1103
mp 1704 1103 1103
intro 2249
dne 2250
intro 2251
mp 2186 1103 2252
mp 1193 1103 1103
intro 2254
dne 2255
intro 2256
mp 2187 1103 2257
= 169 2139
imp 2259 89
all 2260
imp 2261 89
imp 2262 1366
all 2263
all 2264
* 112 797
s 2266
+ 2267 1
s 637
* 2269 5
s 2270
= 2268 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 2266
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 89
imp 2265 2285
imp 2286 89
imp 2287 89
imp 235 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
* 1 591
* 2297 5
= 2298 127
imp 2299 89
imp 2296 2300
imp 2301 89
spec 2229 2297 1103
imp 1418 1722
all 2304
all 2305
imp 2306 1437
imp 2307 89
imp 2308 89
imp 235 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
* 112 1257
s 2318
+ 2319 1
= 2320 2198
imp 2321 89
all 2322
imp 2323 89
+ 2203 2318
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 2332 89
imp 2195 2333
imp 2334 89
imp 2335 89
imp 235 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2317 2344
imp 757 2004
all 2346
all 2347
imp 2348 851
imp 2349 89
imp 2350 89
imp 235 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 867 2004
all 2360
all 2361
* 112 1350
s 2363
+ 2364 1
= 2365 876
imp 2366 89
all 2367
imp 2368 89
+ 881 2363
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2369 2375
imp 2376 89
imp 2377 89
imp 2362 2378
imp 2379 89
imp 2380 89
imp 235 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2359 2389
all 2390
spec 904 591 1103
spec 2391 17 2392
spec 2345 1 2393
mp 1380 2394 1103
mp 2296 1103 2395
* 832 17
= 2397 1
* 591 64
* 5 17
* 598 2400
= 2401 1
* 591 112
= 2401 1746
refl 2399
law 2405
subst 2404 64 112 1103 2406
subst 2402 2403 127 1103 2407
* 5 591
* 1 2409
= 1 2401
* 1 1883
* 598 17
* 5 2413
= 2414 59
* 1 598
= 1746 2416
spec 66 591 1103
spec 2417 5 2418
refl 2412
law 2420
subst 2415 1883 2409 2419 2421
* 832 1
* 5 1746
= 2423 2424
spec 86 1 1103
spec 85 591 2426
spec 2425 5 2427
* 1390 5
* 598 5
* 2430 17
= 2431 2224
spec 2417 1 2418
refl 2429
law 2434
subst 2432 1390 2297 2433 2435
= 1 2431
* 2430 1
* 598 59
= 2438 2439
* 764 5
* 2441 1
* 764 59
= 2442 2443
all 2444
spec 86 591 1103
spec 2445 1 2446
spec 2440 5 2447
subst 2437 2429 2399 2448 2435
subst 2402 2429 2298 2436 2449
subst 2402 2298 2412 2428 2450
subst 2402 2412 2410 2422 2451
subst 2411 2399 2410 2452 2406
subst 2398 2412 2410 2422 2428
subst 2398 2410 2399 2453 2454
subst 2398 2399 127 2408 2455
mp 2299 2396 2456
intro 2457
mp 2302 2303 2458
intro 2459
mp 2231 1103 2460
mp 1745 1103 1103
= 255 1
= 1746 0
= 1 127
refl 112
law 2466
subst 2465 112 0 1103 2467
mul0 591
law 2469
subst 2464 0 112 2468 2470
* 598 127
= 1 2472
refl 2403
law 2474
subst 2473 2403 127 1103 2475
subst 2463 2403 0 2471 2476
mp 1193 1103 2477
intro 2478
mp 1074 2462 2479
intro 2480
intro 2481
mp 2238 2461 2482
intro 2483
mp 2241 2258 2484
intro 2485
mp 2244 2253 2486
intro 2487
mp 2247 2248 2488
intro 2489
mp 2183 2184 2490
intro 2491
intro 2492
mp 964 1103 1103
intro 2494
intro 2495
mp 1499 1103 2496
intro 2497
dne 2498
mp 964 2493 2499
intro 2500
mp 1380 1103 1103
intro 2502
intro 2503
mp 1499 1103 2504
intro 2505
dne 2506
mp 1380 2501 2507
intro 2508
mp 1500 2509 1103
mp 2127 1103 2510
intro 2511
gen 2512
mp 1502 1103 2513
intro 2514
dne 2515
intro 2516
mp 1505 1103 1103
intro 2518
intro 2519
mp 1507 1103 2520
intro 2521
dne 2522
mp 1505 2517 2523
intro 2524
mp 1503 1103 1103
intro 2526
intro 2527
mp 1507 1103 2528
intro 2529
dne 2530
mp 1503 2525 2531
intro 2532
mp 1508 1103 1103
intro 2534
intro 2535
mp 1510 1103 2536
intro 2537
dne 2538
mp 1508 2533 2539
intro 2540
mp 913 1103 1103
intro 2542
intro 2543
mp 1510 1103 2544
intro 2545
dne 2546
mp 913 2541 2547
intro 2548
mp 1511 1103 1103
intro 2550
intro 2551
mp 1513 1103 2552
intro 2553
dne 2554
mp 1511 2549 2555
intro 2556
mp 1349 1103 1103
intro 2558
intro 2559
mp 1513 1103 2560
intro 2561
dne 2562
mp 1349 2557 2563
intro 2564
mp 1514 2565 1103
mp 2053 1103 2566
intro 2567
gen 2568
mp 1516 1103 2569
intro 2570
dne 2571
mp 1979 1103 2572
intro 2573
gen 2574
mp 1519 1957 2575
intro 2576
dne 2577
mp 1699 1103 2578
intro 2579
gen 2580
mp 1077 1103 2581
intro 2582
dne 2583
mp 1319 1103 2584
intro 2585
mp 1079 1677 2586
intro 2587
dne 2588
mp 1319 1103 2589
intro 2590
mp 191 1103 1103
intro 2592
dne 2593
intro 2594
intro 2595
mp 1629 1664 2596
intro 2597
mp 1632 1641 2598
intro 2599
mp 1635 1640 2600
intro 2601
mp 1638 1639 2602
intro 2603
mp 1603 1604 2604
intro 2605
mp 1319 1103 2606
intro 2607
mp 192 2591 2608
intro 2609
dne 2610
mp 1319 1103 2611
intro 2612
= 220 51
imp 2614 89
all 2615
imp 2616 89
spec 181 51 1103
imp 709 1004
imp 974 2619
imp 108 1004
imp 1018 2621
all 2622
spec 125 219 1103
spec 2623 17 2624
spec 2620 51 2625
mp 1073 2626 1103
mp 1029 2627 1103
mp 2617 2618 2628
intro 2629
dne 2630
intro 2631
intro 2632
mp 1629 1664 2633
intro 2634
mp 1632 1641 2635
intro 2636
mp 1635 1640 2637
intro 2638
mp 1638 1639 2639
intro 2640
mp 1603 1604 2641
intro 2642
mp 1319 1103 2643
intro 2644
mp 1565 2613 2645
intro 2646
dne 2647
intro 2648
= 7 127
imp 2650 89
all 2651
imp 2652 89
imp 2653 1768
spec 2654 1 1103
imp 121 186
imp 814 2656
spec 1552 5 1553
spec 2657 17 2658
mp 319 2659 1103
= 739 6
imp 2661 89
all 2662
imp 2663 89
imp 2664 121
spec 217 5 1103
spec 2665 17 2666
mp 660 2667 1103
mp 458 2660 2668
mp 502 2655 2669
intro 2670
gen 2671
mp 1522 2649 2672
intro 2673
gen 2674
intro 2675
gen 2676
mp 1531 1564 2677
mp 1489 1528 2678
gen 2679
mp 1000 1486 2680
intro 2681
imp 2262 1048
all 2683
all 2684
* 127 591
s 2686
+ 2687 1
= 2688 2271
imp 2689 89
all 2690
imp 2691 89
+ 2276 2686
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
imp 2700 89
imp 2685 2701
imp 2702 89
imp 2703 89
imp 235 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2192 933
all 2713
all 2714
* 255 598
s 2716
+ 2717 1
= 2718 2198
imp 2719 89
all 2720
imp 2721 89
+ 2203 2716
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 2730 89
imp 2715 2731
imp 2732 89
imp 2733 89
imp 235 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
= 7 460
imp 2743 89
all 2744
imp 2745 89
* 1 460
+ 2747 5
= 591 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
imp 2755 254
imp 2192 2756
all 2757
all 2758
imp 2759 89
imp 2730 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 607 254
imp 2135 2768
all 2769
all 2770
imp 2771 89
imp 2155 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
* 17 127
= 797 766
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 763 2786
imp 2787 89
imp 2788 254
imp 757 2789
all 2790
all 2791
imp 2792 89
imp 753 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
all 2801
all 2802
spec 789 5 1103
spec 2803 1 2804
spec 787 382 2805
spec 2780 2781 2806
imp 2135 1273
all 2808
all 2809
* 591 764
s 2811
+ 2812 1
= 2813 2142
imp 2814 89
all 2815
imp 2816 89
+ 2147 2811
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 2810 2826
imp 2827 89
imp 2828 89
imp 235 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
s 1257
= 169 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 1366
all 2843
all 2844
* 598 797
s 2846
+ 2847 1
s 2188
* 2849 5
s 2850
= 2848 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 2846
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
imp 2864 89
imp 2845 2865
imp 2866 89
imp 2867 89
imp 235 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
= 112 228
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 226 2881
imp 2882 89
= 255 247
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 245 2888
imp 2889 89
= 255 1265
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 1264 2895
imp 2896 89
imp 2890 2897
imp 2135 2898
all 2899
all 2900
= 112 2818
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2817 2906
imp 2907 89
imp 2908 89
imp 2901 2909
imp 2910 89
imp 2911 89
imp 2883 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
spec 2874 5 1103
spec 2915 1 1103
= 220 1859
imp 2920 89
all 2921
imp 2922 89
* 1 1859
+ 2924 51
= 127 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2923 2930
imp 2931 89
= 298 863
imp 2933 89
all 2934
imp 2935 89
= 298 2139
imp 2937 89
all 2938
imp 2939 89
* 51 127
s 2941
= 7 2942
imp 2943 89
all 2944
imp 2945 89
* 1 2942
+ 2947 5
= 255 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
= 7 1781
imp 2956 89
all 2957
imp 2958 89
* 1 1781
+ 2960 5
= 112 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
imp 2955 2968
imp 2940 2969
spec 2758 0 1103
spec 2970 51 2971
spec 326 255 1103
mp 2936 2972 2973
mp 2932 2974 1103
mp 235 1103 2975
= 5 598
imp 2977 89
* 259 255
s 2979
= 920 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 918
= 591 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
+ 259 1
= 2994 2188
imp 2995 89
all 2996
imp 2997 89
s 382
+ 2999 1
= 3000 2131
imp 3001 89
all 3002
imp 3003 89
* 2999 591
s 3005
= 7 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 5
= 598 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
* 2999 127
s 3020
= 7 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 5
= 255 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3019 3034
imp 3004 3035
* 1 764
imp 773 2755
imp 2842 3038
all 3039
spec 3040 6 1103
spec 3036 3037 3041
= 3000 6
imp 3043 89
all 3044
imp 3045 89
imp 1549 3046
spec 175 6 1103
spec 3047 598 3048
mp 1418 3049 1103
mp 2998 3042 3050
= 739 797
imp 3052 89
all 3053
imp 3054 89
* 382 591
s 3056
= 7 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 5
= 598 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
= 1260 3006
imp 3071 89
all 3072
imp 3073 89
+ 3011 1258
= 598 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 3070 3082
imp 3055 3083
= 169 1257
imp 3085 89
all 3086
imp 3087 89
* 259 598
s 3089
= 1353 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 1351
= 764 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 773 3103
imp 3088 3104
all 3105
spec 3106 5 1103
spec 3084 1 3107
mp 1418 3108 1103
all 3040
s 1350
= 169 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 807
all 3116
all 3117
= 739 2131
imp 3119 89
all 3120
imp 3121 89
imp 698 3070
imp 3122 3123
imp 3118 3124
s 1706
= 169 3126
imp 3127 89
all 3128
imp 3129 89
* 168 797
s 3131
= 7 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 5
= 1257 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 773
imp 3130 3146
all 3147
all 3148
imp 2755 773
imp 2842 3150
imp 3149 3151
all 3152
* 168 1257
s 3154
= 7 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 5
= 1350 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
imp 3168 806
imp 590 3169
all 3170
all 3171
imp 607 806
imp 814 3173
imp 3172 3174
all 3175
all 3176
* 168 1350
s 3178
= 7 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 5
= 1706 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
= 1257 600
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 597 3197
imp 3198 89
imp 3192 3199
imp 590 3200
all 3201
all 3202
= 764 717
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 715 3208
imp 3209 89
imp 3210 3145
imp 814 3211
imp 3203 3212
all 3213
all 3214
all 3215
* 168 1706
s 3217
= 7 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 5
= 1988 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 607
imp 590 3232
all 3233
all 3234
imp 821 3168
imp 814 3236
imp 3235 3237
all 3238
all 3239
all 3240
all 3241
= 2062 799
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 796 3247
imp 3248 89
imp 3249 607
imp 590 3250
all 3251
all 3252
= 1706 600
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 597 3258
imp 3259 89
imp 821 3260
imp 814 3261
imp 3253 3262
all 3263
all 3264
all 3265
all 3266
all 3267
spec 830 255 1103
spec 3268 127 3269
spec 3242 112 3270
spec 3216 17 3271
spec 3177 2139 3272
spec 3153 5 3273
spec 3125 1 3274
mp 3110 3275 1103
mp 2192 3276 1103
mp 254 3277 1103
mp 2755 3109 3278
mp 2993 3051 3279
intro 3280
= 25 764
imp 3282 89
all 3283
imp 3284 89
imp 1927 89
imp 3286 1549
imp 121 3287
spec 210 5 1103
spec 3288 598 3289
spec 2665 598 2666
mp 2192 3291 1103
mp 3285 3290 3292
mp 2978 3293 1103
mp 1418 3281 3294
mp 932 1103 3295
intro 3296
* 17 1257
s 3298
+ 3299 1
s 6
* 3301 127
s 3302
= 3300 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 3298
= 255 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
refl 5
law 3317
subst 1019 5 598 1103 3318
s 2131
* 3320 127
s 3321
= 1260 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 1258
= 255 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
* 2188 112
s 3336
= 7 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 5
= 127 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
+ 2139 1
= 3351 3337
imp 3352 89
all 3353
imp 3354 89
+ 3342 598
= 127 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
+ 2188 1
* 2131 127
s 3365
= 3364 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 764
= 255 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
= 7 3366
imp 3380 89
all 3381
imp 3382 89
+ 3371 5
= 255 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
= 598 1
imp 3391 3392
imp 3379 3393
* 2838 255
s 3395
= 169 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 17
= 591 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
= 7 3396
imp 3410 89
all 3411
imp 3412 89
+ 3401 5
= 591 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3413 3419
imp 3420 89
imp 3421 104
imp 3409 3422
all 3423
= 169 3057
imp 3425 89
all 3426
imp 3427 89
+ 3062 17
= 598 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3070 104
imp 3436 3437
all 3438
all 3439
= 764 541
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 539 3445
imp 3446 89
= 764 691
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 690 3452
imp 3453 89
imp 3454 104
imp 3447 3455
all 3456
all 3457
all 3458
spec 704 112 1103
spec 3459 17 3460
spec 3440 598 3461
spec 3424 591 3462
spec 3394 1 3463
* 2188 255
s 3465
= 3351 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 598
= 591 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
= 3364 2188
imp 3480 89
all 3481
imp 3482 89
+ 2131 1
= 3484 2131
imp 3485 89
all 3486
imp 3487 89
* 2131 591
s 3489
= 7 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 5
= 598 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
imp 3503 3391
imp 3488 3504
spec 3040 598 1103
spec 3505 591 3506
spec 92 2139 1103
mp 3483 3507 3508
mp 3479 3509 1103
mp 3363 3464 3510
= 169 504
imp 3512 89
all 3513
imp 3514 89
* 1 504
+ 3516 17
= 255 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
subst 3524 5 598 1103 1103
mp 3350 3511 3525
subst 3335 591 1 3526 1103
subst 3316 598 5 3319 3527
mp 932 1103 3528
intro 3529
mp 2978 3297 3530
intro 3531
dne 3532
intro 3533
intro 3534
gen 3535
gen 3536
mp 2715 1103 3537
mp 2730 3538 1103
intro 3539
mp 2733 2976 3540
intro 3541
mp 2736 2919 3542
intro 3543
mp 2917 2918 3544
intro 3545
intro 3546
mp 2759 1103 1103
intro 3548
intro 3549
mp 2761 1103 3550
intro 3551
dne 3552
mp 2759 3547 3553
intro 3554
mp 2730 1103 1103
intro 3556
intro 3557
mp 2761 1103 3558
intro 3559
dne 3560
mp 2730 3555 3561
intro 3562
mp 2762 3563 1103
mp 2876 1103 3564
intro 3565
gen 3566
mp 2764 1103 3567
intro 3568
dne 3569
mp 2837 1103 3570
intro 3571
gen 3572
mp 2767 2807 3573
intro 3574
dne 3575
intro 3576
mp 753 1103 1103
intro 3578
intro 3579
mp 852 1103 3580
intro 3581
dne 3582
mp 753 3577 3583
intro 3584
mp 850 1103 1103
intro 3586
intro 3587
mp 852 1103 3588
intro 3589
dne 3590
mp 850 3585 3591
intro 3592
mp 853 1103 1103
intro 3594
intro 3595
mp 855 1103 3596
intro 3597
dne 3598
mp 853 3593 3599
intro 3600
mp 235 1103 1103
intro 3602
intro 3603
mp 855 1103 3604
intro 3605
dne 3606
mp 235 3601 3607
intro 3608
mp 856 3609 1103
mp 2742 1103 3610
intro 3611
gen 3612
mp 858 1103 3613
intro 3614
dne 3615
mp 2712 1103 3616
intro 3617
gen 3618
mp 861 1103 3619
intro 3620
dne 3621
intro 3622
gen 3623
gen 3624
gen 3625
mp 905 2682 3626
intro 3627
* 382 598
s 3629
= 7 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 5
= 764 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
all 3644
imp 806 89
all 3646
imp 3647 89
= 1257 247
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 245 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
all 3658
spec 419 591 1103
spec 3659 255 3660
spec 3648 5 3661
= 169 3630
imp 3663 89
all 3664
imp 3665 89
+ 3635 17
= 764 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
* 292 764
s 3675
= 7 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 5
= 797 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
= 169 463
imp 3690 89
all 3691
imp 3692 89
* 1 463
+ 3694 17
= 591 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
= 7 463
imp 3703 89
all 3704
imp 3705 89
+ 3694 5
= 591 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3706 3712
imp 3713 89
* 292 591
s 3715
= 169 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 17
= 598 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
= 7 3716
imp 3730 89
all 3731
imp 3732 89
+ 3721 5
= 598 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 104
imp 3729 3742
* 637 598
s 3744
= 169 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 17
= 764 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
= 7 3745
imp 3759 89
all 3760
imp 3761 89
+ 3750 5
= 764 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 104
imp 3758 3771
all 3772
* 382 764
s 3774
= 169 3775
imp 3776 89
all 3777
imp 3778 89
* 1 3775
+ 3780 17
= 797 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3779 3786
imp 3787 89
= 7 3775
imp 3789 89
all 3790
imp 3791 89
+ 3780 5
= 797 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3792 3798
imp 3799 89
imp 3800 104
imp 3788 3801
all 3802
all 3803
= 1257 541
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 539 3809
imp 3810 89
= 1257 691
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 690 3816
imp 3817 89
imp 3818 104
imp 3811 3819
all 3820
all 3821
all 3822
spec 704 255 1103
spec 3823 127 3824
spec 3804 17 3825
spec 3773 1 3826
spec 3743 5 3827
= 739 127
imp 3829 89
all 3830
imp 3831 89
= 293 255
imp 3833 89
all 3834
imp 3835 89
imp 3689 3741
imp 3836 3837
imp 757 3146
all 3839
spec 3840 17 1103
spec 3838 1 3841
mp 3832 3842 1103
mp 3643 3843 1103
mp 3714 3828 3844
mp 3702 3845 1103
subst 3689 1 5 3846 1103
mp 3674 1103 3847
intro 3848
gen 3849
mp 3645 3662 3850
intro 3851
dne 3852
intro 3853
intro 3854
intro 3855
gen 3856
gen 3857
gen 3858
gen 3859
gen 3860
gen 3861
gen 3862
mp 831 3628 3863
intro 3864
imp 447 367
imp 331 3866
all 3867
+ 255 17
+ 3869 1
= 3870 5
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
imp 3877 89
imp 331 3878
imp 3879 89
imp 3880 89
all 3881
+ 591 112
+ 3883 1
= 3884 5
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 370 3889
imp 3890 89
imp 3891 89
imp 331 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
spec 380 113 1103
spec 3897 5 3898
= 293 938
imp 3900 89
all 3901
imp 3902 89
+ 943 127
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3903 3909
imp 3910 89
imp 806 254
imp 917 3912
all 3913
all 3914
imp 3915 89
imp 3911 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 773 724
imp 757 3925
all 3926
all 3927
imp 3928 89
all 3929
= 8 255
imp 3931 89
all 3932
imp 3933 89
imp 3934 367
imp 331 3935
all 3936
= 1344 5
imp 3938 89
all 3939
imp 3940 89
imp 806 724
imp 917 3942
all 3943
all 3944
imp 3945 89
all 3946
imp 3947 89
imp 3941 3948
imp 3937 3949
imp 331 3950
= 1700 5
imp 3952 89
all 3953
imp 3954 89
imp 3145 724
imp 590 3956
all 3957
all 3958
imp 3959 89
all 3960
imp 3961 89
imp 3955 3962
imp 370 3963
imp 331 3964
all 3965
= 1980 5
imp 3967 89
all 3968
imp 3969 89
= 1350 600
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 597 3975
imp 3976 89
imp 3977 724
imp 590 3978
all 3979
all 3980
imp 3981 89
all 3982
imp 3983 89
imp 3970 3984
imp 370 3985
imp 331 3986
all 3987
all 3988
spec 737 127 1103
spec 3989 112 3990
spec 3966 17 3991
spec 3951 1 3992
mp 331 3993 1103
mp 3868 3994 1103
= 1251 3869
imp 3996 89
all 3997
imp 3998 89
= 1344 3883
imp 4000 89
all 4001
imp 4002 89
imp 3888 3941
imp 4003 4004
= 1700 17
imp 4006 89
all 4007
imp 4008 89
imp 108 3955
imp 4009 4010
all 4011
+ 127 5
spec 125 127 1103
spec 4012 4013 4014
spec 4005 1 4015
= 4013 4013
spec 3997 5 1103
refl 4013
law 4019
mp 4017 4018 4020
intro 4021
mp 3999 4016 4022
mp 3874 4023 1103
mp 1909 3995 4024
+ 637 1
= 4026 1423
imp 4027 89
all 4028
imp 4029 89
+ 1428 255
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 3145 254
imp 1418 4039
all 4040
all 4041
imp 4042 89
imp 4038 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
* 637 112
s 4052
= 293 4053
imp 4054 89
all 4055
imp 4056 89
* 1 4053
+ 4058 127
= 5 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4057 4064
imp 4065 89
= 127 2748
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 2746 4071
imp 4072 89
= 112 2748
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 2746 4078
imp 4079 89
imp 4073 4080
imp 917 4081
all 4082
all 4083
imp 4084 89
imp 4066 4085
imp 4086 89
imp 4087 89
all 4088
imp 3934 495
imp 331 4090
all 4091
= 8 591
imp 4093 89
all 4094
imp 4095 89
imp 4096 576
imp 331 4097
all 4098
* 863 127
s 4100
= 169 4101
imp 4102 89
all 4103
imp 4104 89
* 1 4101
+ 4106 17
= 5 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4105 4112
imp 4113 89
= 255 600
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 597 4119
imp 4120 89
imp 4121 614
imp 1418 4122
all 4123
all 4124
imp 4125 89
imp 4114 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 363 4131
imp 4099 4132
imp 572 4133
imp 363 451
imp 331 4135
all 4136
= 5 3695
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 3693 4142
imp 4143 89
= 591 766
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 763 4149
imp 4150 89
= 112 766
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 763 4156
imp 4157 89
imp 4151 4158
imp 590 4159
all 4160
all 4161
imp 4162 89
imp 4144 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 447 4168
imp 4137 4169
imp 443 4170
all 4171
spec 630 1 1103
spec 629 5 4173
spec 4172 112 4174
spec 4134 17 4175
mp 302 4176 1103
mp 4092 4177 1103
= 3884 17
imp 4179 89
all 4180
imp 4181 89
= 113 3883
imp 4183 89
all 4184
imp 4185 89
+ 598 127
= 128 4187
imp 4188 89
all 4189
imp 4190 89
+ 4187 1
= 4192 5
imp 4193 89
all 4194
imp 4195 89
imp 4196 709
imp 4191 4197
= 1251 17
imp 4199 89
all 4200
imp 4201 89
imp 108 1909
imp 4202 4203
all 4204
spec 125 17 1103
spec 4205 3869 4206
spec 4198 5 4207
+ 17 255
= 4209 3869
spec 4184 255 1103
+ 1 112
= 113 4212
spec 15 17 1103
spec 4213 255 4214
mp 4210 4211 4215
intro 4216
mp 4186 4208 4217
mp 4182 4218 1103
mp 117 4178 4219
+ 863 1
* 2139 5
s 4222
= 4221 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 591
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
= 169 797
imp 4237 89
all 4238
imp 4239 89
imp 3168 254
imp 4240 4241
all 4242
all 4243
imp 4244 89
imp 4236 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
spec 4251 1 1103
imp 806 4080
imp 917 4255
all 4256
all 4257
imp 4258 89
imp 4066 4259
imp 4260 89
spec 4046 17 1103
mp 4066 1103 1103
= 739 764
imp 4264 89
all 4265
imp 4266 89
= 255 3063
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 3061 4272
imp 4273 89
= 127 3063
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 3061 4279
imp 4280 89
imp 4274 4281
imp 4267 4282
= 255 766
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 763 4288
imp 4289 89
imp 4151 4290
imp 4240 4291
all 4292
spec 4293 5 1103
spec 4283 1 4294
mp 917 4295 1103
* 382 797
s 4297
= 7 4298
imp 4299 89
all 4300
imp 4301 89
* 1 4298
+ 4303 5
= 1257 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4302 4309
imp 4310 89
imp 4311 4274
imp 4267 4312
imp 3168 4151
imp 4240 4314
all 4315
spec 4316 5 1103
spec 4313 1 4317
mp 917 4318 1103
mp 806 4319 1103
mp 4073 4296 4320
intro 4321
intro 4322
gen 4323
gen 4324
mp 4258 4263 4325
intro 4326
mp 4261 4262 4327
intro 4328
mp 4048 4254 4329
intro 4330
intro 4331
mp 4084 1103 1103
intro 4333
intro 4334
mp 4086 1103 4335
intro 4336
dne 4337
mp 4084 4332 4338
intro 4339
intro 4263
intro 4341
mp 4086 1103 4342
intro 4343
dne 4344
mp 4066 4340 4345
intro 4346
mp 4087 4347 1103
mp 4253 1103 4348
intro 4349
gen 4350
mp 4089 4220 4351
intro 4352
dne 4353
mp 4051 1103 4354
intro 4355
gen 4356
mp 3930 4025 4357
intro 4358
dne 4359
intro 4360
mp 3874 1103 1103
intro 4362
intro 4363
mp 3876 1103 4364
intro 4365
dne 4366
mp 3874 4361 4367
intro 4368
mp 3868 1103 1103
intro 4370
intro 4371
mp 3876 1103 4372
intro 4373
dne 4374
mp 3868 4369 4375
intro 4376
mp 3877 1103 1103
intro 4378
intro 4379
mp 3879 1103 4380
intro 4381
dne 4382
mp 3877 4377 4383
intro 4384
mp 331 1103 1103
intro 4386
intro 4387
mp 3879 1103 4388
intro 4389
dne 4390
mp 331 4385 4391
intro 4392
mp 3880 4393 1103
mp 3924 1103 4394
intro 4395
gen 4396
mp 3882 3899 4397
intro 4398
dne 4399
gen 4400
gen 4401
gen 4402
gen 4403
mp 790 3865 4404
intro 4405
= 169 127
imp 4407 89
all 4408
imp 4409 89
imp 773 4080
imp 4410 4411
all 4412
all 4413
imp 4414 89
all 4415
imp 4416 89
imp 363 4417
all 4418
= 25 17
imp 4420 89
all 4421
imp 4422 89
spec 4418 5 1103
spec 92 5 1103
mp 4423 4424 4425
intro 4426
= 169 292
imp 4428 89
all 4429
imp 4430 89
imp 4431 4411
all 4432
all 4433
imp 4434 89
all 4435
imp 4436 89
imp 502 4437
imp 4418 4438
all 4439
= 2 17
imp 4441 89
all 4442
imp 4443 89
imp 239 725
all 4445
all 4446
imp 4447 89
all 4448
imp 4449 89
imp 4444 4450
ind 4418
= 0 247
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 245 4457
imp 4458 89
imp 2755 4459
imp 239 4460
all 4461
all 4462
spec 4448 0 1103
= 169 17
imp 4465 89
all 4466
imp 4467 89
spec 181 5 1103
= 739 0
imp 4470 89
all 4471
imp 4472 89
imp 97 1549
imp 4473 4474
= 293 17
imp 4476 89
all 4477
imp 4478 89
= 293 5
imp 4480 89
all 4481
imp 4482 89
imp 108 4483
imp 4479 4484
all 4485
spec 125 6 1103
spec 4486 0 4487
spec 4475 5 4488
mp 239 4489 1103
spec 97 5 1103
mp 4444 4490 4491
mp 4468 4469 4492
intro 4493
dne 4494
intro 4495
intro 4496
gen 4497
gen 4498
mp 4463 4464 4499
intro 4500
intro 4501
mp 4451 4452 4502
mp 363 1103 1103
= 169 637
imp 4505 89
all 4506
imp 4507 89
imp 806 614
imp 4508 4509
all 4510
all 4511
imp 4512 89
all 4513
imp 4514 89
imp 3070 89
all 4516
imp 773 89
all 4518
imp 4519 89
= 797 247
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 245 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
all 4530
spec 419 255 1103
spec 4531 127 4532
spec 4520 5 4533
imp 3145 4158
imp 867 4535
all 4536
all 4537
imp 4538 89
all 4539
imp 4540 89
* 292 255
s 4542
= 169 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 17
= 5 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
imp 4290 4158
imp 757 4557
all 4558
all 4559
imp 4560 89
imp 4556 4561
imp 4562 89
imp 4563 89
all 4564
= 298 255
imp 4566 89
all 4567
imp 4568 89
= 59 591
imp 4570 89
all 4571
imp 4572 89
imp 3934 4573
imp 331 4574
all 4575
* 637 591
s 4577
= 169 4578
imp 4579 89
all 4580
imp 4581 89
* 1 4578
+ 4583 17
= 5 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
= 591 799
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 796 4596
imp 4597 89
= 112 799
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 796 4603
imp 4604 89
imp 4598 4605
imp 917 4606
all 4607
all 4608
imp 4609 89
imp 4591 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 3934 4615
imp 4576 4616
imp 4569 4617
= 298 591
imp 4619 89
all 4620
imp 4621 89
= 59 598
imp 4623 89
all 4624
imp 4625 89
imp 363 4626
imp 331 4627
all 4628
= 5 3667
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 3666 4634
imp 4635 89
= 598 3138
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 3136 4641
imp 4642 89
= 112 3138
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 3136 4648
imp 4649 89
imp 4643 4650
imp 590 4651
all 4652
all 4653
imp 4654 89
imp 4636 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4096 4660
imp 4629 4661
imp 4622 4662
all 4663
= 764 600
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 597 4669
imp 4670 89
imp 4671 614
imp 590 4672
all 4673
all 4674
imp 4675 89
imp 586 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 363 4681
imp 579 4682
imp 572 4683
all 4684
all 4685
spec 630 5 1103
spec 4686 112 4687
spec 4664 17 4688
spec 4618 1 4689
mp 443 4690 1103
= 8 598
imp 4692 89
all 4693
imp 4694 89
imp 4695 4573
imp 331 4696
spec 4697 1 1103
mp 331 4698 1103
= 128 591
imp 4700 89
all 4701
imp 4702 89
= 25 255
imp 4704 89
all 4705
imp 4706 89
imp 1909 108
imp 4707 4708
spec 125 1 1103
spec 124 112 4710
spec 4709 255 4711
mp 447 4712 1103
mp 4703 4713 1103
mp 4096 4699 4714
intro 4715
intro 4716
gen 4717
mp 454 4691 4718
= 1700 127
imp 4720 89
all 4721
imp 4722 89
imp 3970 108
imp 3285 4724
spec 124 591 4710
spec 4725 112 4726
* 292 598
s 4728
= 7 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 5
= 764 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
= 8 764
imp 4743 89
all 4744
imp 4745 89
imp 4742 4746
= 8 797
imp 4748 89
all 4749
imp 4750 89
imp 806 4751
all 4752
= 8 1257
imp 4754 89
all 4755
imp 4756 89
imp 3655 4757
all 4758
all 4759
spec 635 591 1103
spec 4760 255 4761
spec 4753 17 4762
spec 4747 1 4763
mp 3070 4764 1103
mp 4695 4727 4765
mp 4723 4766 1103
mp 447 4719 4767
imp 3168 4605
imp 2262 4769
all 4770
all 4771
imp 4772 89
all 4773
imp 4774 89
spec 4773 1 1103
= 5 255
imp 4777 89
= 739 598
imp 4779 89
all 4780
imp 4781 89
= 591 3793
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 3792 4787
imp 4788 89
= 127 3793
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 3792 4794
imp 4795 89
imp 4789 4796
imp 4782 4797
= 255 3138
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 3136 4803
imp 4804 89
imp 4643 4805
imp 1418 4806
all 4807
spec 4808 5 1103
spec 4798 1 4809
mp 757 4810 1103
* 382 1257
s 4812
= 7 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 5
= 1350 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
imp 4826 4789
imp 4782 4827
imp 3192 4643
imp 1418 4829
all 4830
spec 4831 5 1103
spec 4828 1 4832
mp 757 4833 1103
mp 3145 4834 1103
mp 4290 4811 4835
intro 4836
= 25 591
imp 4838 89
all 4839
imp 4840 89
spec 3288 255 3289
spec 2665 255 2666
mp 867 4843 1103
mp 4841 4842 4844
mp 4778 4845 1103
mp 757 4837 4846
mp 4158 1103 4847
intro 4848
* 6 764
s 4850
= 169 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 17
= 127 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
subst 1019 5 255 1103 3318
* 863 797
s 4866
= 7 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 5
= 1257 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
* 2139 764
s 4881
= 7 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 5
= 127 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
= 293 4867
imp 4896 89
all 4897
imp 4898 89
+ 4872 127
= 1257 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4899 4905
imp 4906 89
* 2139 1257
s 4908
= 4026 4909
imp 4910 89
all 4911
imp 4912 89
* 1 4909
+ 4914 255
= 1350 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4913 4920
imp 4921 89
= 7 4909
imp 4923 89
all 4924
imp 4925 89
+ 4914 5
= 1350 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4926 4932
imp 4933 89
= 127 1
imp 4934 4935
imp 4922 4936
* 2188 1350
s 4938
= 169 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 17
= 1706 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
= 7 4939
imp 4953 89
all 4954
imp 4955 89
+ 4944 5
= 1706 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
imp 4964 104
imp 4952 4965
all 4966
* 382 1706
s 4968
= 169 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 17
= 1988 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
= 7 4969
imp 4983 89
all 4984
imp 4985 89
+ 4974 5
= 1988 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 104
imp 4982 4995
all 4996
all 4997
= 2062 541
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 539 5003
imp 5004 89
= 2062 691
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 690 5010
imp 5011 89
imp 5012 104
imp 5005 5013
all 5014
all 5015
all 5016
spec 704 797 1103
spec 5017 764 5018
spec 4998 255 5019
spec 4967 112 5020
spec 4937 1 5021
mp 4907 5022 1103
mp 4880 5023 1103
subst 4895 112 1 5024 1103
intro 5025
* 6 1257
s 5027
= 169 5028
imp 5029 89
all 5030
imp 5031 89
* 1 5028
+ 5033 17
= 1350 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5032 5039
imp 5040 89
= 1 591
refl 255
law 5043
subst 5042 255 5 4865 5044
subst 5041 5 255 5045 1103
mp 4880 5026 5046
subst 4864 255 5 4865 5047
mp 4158 1103 5048
intro 5049
mp 4778 4849 5050
intro 5051
dne 5052
intro 5053
intro 5054
gen 5055
gen 5056
mp 4538 4776 5057
intro 5058
intro 5059
mp 4560 1103 1103
intro 5061
intro 5062
mp 4562 1103 5063
intro 5064
dne 5065
mp 4560 5060 5066
intro 5067
mp 4556 1103 1103
intro 5069
intro 5070
mp 4562 1103 5071
intro 5072
dne 5073
mp 4556 5068 5074
intro 5075
mp 4563 5076 1103
mp 4775 1103 5077
intro 5078
gen 5079
mp 4565 4768 5080
intro 5081
dne 5082
mp 4541 1103 5083
intro 5084
gen 5085
mp 4517 4534 5086
intro 5087
dne 5088
mp 4515 1103 5089
intro 5090
gen 5091
mp 4416 4504 5092
intro 5093
dne 5094
intro 5095
= 25 168
imp 5097 89
all 5098
imp 5099 89
imp 186 108
imp 5100 5101
spec 124 193 4710
spec 5102 17 5103
spec 102 1 1103
mp 102 5104 5105
mp 502 5106 1103
mp 363 5096 5107
intro 5108
intro 5109
gen 5110
mp 4440 4503 5111
mp 4419 4427 5112
intro 5113
intro 5114
intro 5115
gen 5116
gen 5117
gen 5118
gen 5119
mp 738 4406 5120
intro 5121
+ 549 5
= 5123 255
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 690 5128
imp 5129 89
+ 549 17
= 5131 255
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 539 5136
imp 5137 89
= 739 4543
imp 5139 89
all 5140
imp 5141 89
* 4543 1
+ 5143 112
= 5144 591
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
= 7 4543
imp 5152 89
all 5153
imp 5154 89
+ 5143 5
= 5156 591
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 1927
imp 5151 5164
* 4578 1
+ 5166 17
= 5167 598
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 4582 5172
imp 5173 89
= 7 4578
imp 5175 89
all 5176
imp 5177 89
+ 5166 5
= 5179 598
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5186 104
imp 5174 5187
all 5188
= 661 764
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 660 5194
imp 5195 89
= 388 764
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 386 5201
imp 5202 89
imp 5203 104
imp 5196 5204
all 5205
all 5206
spec 680 127 1103
spec 5207 240 5208
spec 5189 5 5209
spec 5165 1 5210
+ 4548 5
= 591 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5155 5217
imp 5218 89
imp 5219 5163
* 593 1
+ 5221 5
= 5222 598
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 597 5227
imp 5228 89
imp 607 5229
all 5230
= 764 247
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 245 5236
imp 5237 89
= 402 764
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 245 5243
imp 5244 89
imp 5238 5245
all 5246
all 5247
spec 685 127 1103
spec 5248 112 5249
spec 5231 17 5250
spec 5220 5 5251
mp 548 5252 1103
mp 5138 5211 5253
spec 5220 1 5251
mp 698 5255 1103
mp 5130 5254 5256
intro 5257
intro 5258
gen 5259
gen 5260
gen 5261
gen 5262
gen 5263
mp 705 5122 5264
intro 5265
mp 245 1103 1103
intro 5267
intro 5268
mp 253 1103 5269
intro 5270
dne 5271
mp 245 1103 5272
mp 251 1103 1103
intro 5274
intro 5275
mp 253 1103 5276
intro 5277
dne 5278
spec 5133 1 1103
* 507 5
+ 5281 17
= 5282 1
= 1 255
refl 127
law 5285
subst 5284 127 247 1103 5286
= 5282 42
= 549 540
spec 66 241 1103
spec 5289 1 5290
refl 402
law 5292
subst 5288 401 246 5291 5293
subst 5283 247 127 5287 5294
mp 403 5280 5295
intro 5296
mp 5135 1103 5297
intro 5298
gen 5299
mp 250 5279 5300
intro 5301
dne 5302
mp 406 5273 5303
intro 5304
intro 5305
gen 5306
gen 5307
gen 5308
gen 5309
mp 686 5266 5310
intro 5311
imp 647 89
all 5313
= 112 17
+ 642 17
= 643 5316
+ 1 127
= 5318 4212
= 127 112
imp 5319 5320
+ 1 255
= 5322 13
= 255 5
imp 5323 5324
all 5325
spec 46 112 1103
spec 5326 17 5327
spec 5321 642 5328
* 637 17
+ 5330 127
= 5331 1
= 591 1
* 637 1
+ 5334 112
+ 5330 112
= 5335 5336
imp 363 1927
imp 121 5338
spec 214 5 1103
spec 5339 1 5340
= 739 637
imp 5342 89
all 5343
imp 5344 89
= 293 863
imp 5346 89
all 5347
imp 5348 89
+ 937 112
= 5350 591
+ 5334 127
= 5352 591
imp 5353 204
imp 5351 5354
imp 5349 5355
= 4026 2139
imp 5357 89
all 5358
imp 5359 89
+ 1422 127
= 5361 598
* 863 1
+ 5363 255
= 5364 598
imp 5365 204
imp 5362 5366
imp 5360 5367
all 5368
= 4221 2188
imp 5370 89
all 5371
imp 5372 89
+ 4222 255
= 5374 764
* 2139 1
+ 5376 17
= 5377 764
imp 5378 204
imp 5375 5379
imp 5373 5380
all 5381
all 5382
= 293 2131
imp 5384 89
all 5385
imp 5386 89
* 2188 5
+ 5388 112
= 5389 797
* 2188 1
+ 5391 17
= 5392 797
imp 5393 204
imp 5390 5394
imp 5387 5395
all 5396
all 5397
all 5398
= 643 1257
= 646 1257
imp 5401 204
imp 5400 5402
imp 641 5403
all 5404
all 5405
all 5406
all 5407
spec 655 255 1103
spec 5408 127 5409
spec 5399 17 5410
spec 5383 112 5411
spec 5369 1 5412
spec 5356 5 5413
mp 5345 5414 1103
mp 647 5415 1103
mp 644 5416 1103
mp 108 5341 5417
= 4026 863
imp 5419 89
all 5420
imp 5421 89
= 5331 591
= 5335 591
imp 5424 363
imp 5423 5425
imp 5422 5426
= 4221 2139
imp 5428 89
all 5429
imp 5430 89
+ 1422 255
= 5432 598
+ 5363 127
= 5434 598
imp 5435 204
imp 5433 5436
imp 5431 5437
all 5438
= 3351 2188
imp 5440 89
all 5441
imp 5442 89
+ 4222 591
= 5444 764
imp 5445 5379
imp 5443 5446
all 5447
all 5448
spec 5399 112 5410
spec 5449 17 5450
spec 5439 5 5451
spec 5427 1 5452
mp 641 5453 1103
mp 644 5454 1103
mp 647 5455 1103
mp 204 5418 5456
subst 1019 5 1 5457 3318
subst 1007 1 5 5458 1930
refl 5316
law 5460
subst 5337 5 1 5459 5461
= 1 5350
refl 646
law 5464
subst 5463 646 255 1103 5465
subst 5333 646 5316 5462 5466
subst 5332 255 5316 5467 1103
mp 5317 5329 5468
mp 5315 1103 5469
intro 5470
gen 5471
mp 5314 1103 5472
intro 5473
dne 5474
mp 37 1103 5475
intro 5476
gen 5477
mp 664 1103 5478
intro 5479
dne 5480
intro 5481
mp 672 1103 1103
intro 5483
intro 5484
mp 674 1103 5485
intro 5486
dne 5487
mp 672 5482 5488
intro 5489
mp 386 1103 1103
intro 5491
intro 5492
mp 674 1103 5493
intro 5494
dne 5495
mp 386 5490 5496
intro 5497
mp 675 5498 1103
intro 5499
mp 665 1103 1103
intro 5501
intro 5502
mp 667 1103 5503
intro 5504
dne 5505
mp 665 5500 5506
intro 5507
mp 660 1103 1103
intro 5509
intro 5510
mp 667 1103 5511
intro 5512
dne 5513
mp 660 5508 5514
intro 5515
mp 668 5516 1103
intro 5517
intro 5518
gen 5519
gen 5520
gen 5521
gen 5522
mp 681 5312 5523
intro 5524
s 5331
+ 5526 1
= 5527 5331
imp 5528 89
all 5529
imp 5530 89
spec 181 643 1103
+ 5350 1
= 5533 5331
imp 5534 89
all 5535
imp 5536 89
= 5527 5350
imp 5538 89
all 5539
imp 5540 89
* 863 112
+ 5542 255
s 5543
+ 5544 1
* 863 17
+ 5546 127
= 5545 5547
imp 5548 89
all 5549
imp 5550 89
+ 5547 1
= 5552 5
imp 5553 89
all 5554
imp 5555 89
= 5545 5
imp 5557 89
all 5558
imp 5559 89
imp 5556 5560
imp 5551 5561
* 2139 127
+ 5563 591
s 5564
+ 5565 1
= 5566 17
imp 5567 89
all 5568
imp 5569 89
= 5566 5
imp 5571 89
all 5572
imp 5573 89
imp 108 5574
imp 5570 5575
all 5576
s 643
spec 125 5578 1103
spec 5577 646 5579
spec 5562 643 5580
+ 5330 637
+ 5582 1
= 5583 5350
imp 5584 89
all 5585
imp 5586 89
= 5527 5582
imp 5588 89
all 5589
imp 5590 89
+ 5542 863
= 5545 5592
imp 5593 89
all 5594
imp 5595 89
+ 5592 1
= 5597 5
imp 5598 89
all 5599
imp 5600 89
imp 5601 5560
imp 5596 5602
+ 642 292
spec 5577 5604 5579
spec 5603 646 5605
+ 5330 292
+ 5607 1
= 5608 5582
imp 5609 89
all 5610
imp 5611 89
= 5527 5607
imp 5613 89
all 5614
imp 5615 89
+ 5542 637
= 5545 5617
imp 5618 89
all 5619
imp 5620 89
+ 5617 1
= 5622 5
imp 5623 89
all 5624
imp 5625 89
imp 5626 5560
imp 5621 5627
+ 642 382
spec 5577 5629 5579
spec 5628 5604 5630
= 5578 5629
= 5526 1
imp 5633 5560
spec 110 5578 1103
spec 5634 5629 5635
= 1 5607
addS 642 112
law 5638
refl 5629
law 5640
subst 5637 5629 5578 5639 5641
mp 5632 5636 5642
mp 5616 5631 5643
+ 5330 1
= 5645 5330
imp 5646 89
all 5647
imp 5648 89
+ 5542 1
= 5650 5542
imp 5651 89
all 5652
imp 5653 89
= 4026 5
imp 5655 89
all 5656
imp 5657 89
+ 5542 5
= 5622 5659
imp 5660 89
all 5661
imp 5662 89
imp 5658 5663
imp 5654 5664
+ 5563 1
= 5666 5563
imp 5667 89
all 5668
imp 5669 89
+ 5563 17
+ 5671 1
+ 5563 5
= 5672 5673
imp 5674 89
all 5675
imp 5676 89
imp 108 5677
imp 5670 5678
all 5679
+ 3465 1
= 5681 112
imp 5682 89
all 5683
imp 5684 89
+ 3465 17
+ 5686 1
= 5687 135
imp 5688 89
all 5689
imp 5690 89
imp 108 5691
imp 5685 5692
all 5693
all 5694
spec 144 642 1103
spec 5695 642 5696
spec 5680 382 5697
spec 5665 292 5698
spec 92 642 1103
mp 5649 5699 5700
mp 641 5701 1103
mp 5612 5644 5702
mp 5591 5606 5703
+ 937 1
= 5705 5350
imp 5706 89
all 5707
imp 5708 89
= 5583 937
imp 5710 89
all 5711
imp 5712 89
= 5597 5546
imp 5714 89
all 5715
imp 5716 89
+ 5546 1
= 5718 5
imp 5719 89
all 5720
imp 5721 89
imp 5722 5601
imp 5717 5723
+ 5563 2139
+ 5725 1
= 5726 17
imp 5727 89
all 5728
imp 5729 89
= 5726 5
imp 5731 89
all 5732
imp 5733 89
imp 108 5734
imp 5730 5735
all 5736
spec 125 5604 1103
spec 5737 645 5738
spec 5724 646 5739
* 637 168
+ 5741 1
= 5742 937
imp 5743 89
all 5744
imp 5745 89
= 5583 5741
imp 5747 89
all 5748
imp 5749 89
* 863 382
= 5597 5751
imp 5752 89
all 5753
imp 5754 89
+ 5751 1
= 5756 5
imp 5757 89
all 5758
imp 5759 89
imp 5760 5601
imp 5755 5761
* 292 6
spec 5737 5763 5738
spec 5762 645 5764
= 5604 5763
= 5582 1
imp 5767 5601
spec 110 5604 1103
spec 5768 5763 5769
= 1 5741
mulS 292 5
law 5772
refl 5763
law 5774
subst 5771 5763 5604 5773 5775
mp 5766 5770 5776
mp 5750 5765 5777
= 4026 637
imp 5779 89
all 5780
imp 5781 89
= 4221 863
imp 5783 89
all 5784
imp 5785 89
= 5756 1422
imp 5787 89
all 5788
imp 5789 89
imp 1549 5790
imp 5786 5791
= 3351 2139
imp 5793 89
all 5794
imp 5795 89
* 2139 17
+ 5797 1
= 5798 4222
imp 5799 89
all 5800
imp 5801 89
imp 108 5802
imp 5796 5803
all 5804
= 3364 112
imp 5806 89
all 5807
imp 5808 89
* 2188 17
+ 5810 1
= 5811 148
imp 5812 89
all 5813
imp 5814 89
imp 108 5815
imp 5809 5816
all 5817
all 5818
spec 157 292 1103
spec 5819 292 5820
spec 5805 6 5821
spec 5792 1 5822
spec 92 292 1103
mp 5782 5823 5824
mp 186 5825 1103
mp 5746 5778 5826
mp 5713 5740 5827
= 646 646
spec 5707 17 1103
mp 5829 5830 5465
intro 5831
mp 5709 5828 5832
mp 5587 5704 5833
mp 5541 5581 5834
= 646 643
= 5350 1
imp 5837 5556
spec 110 646 1103
spec 5838 643 5839
= 1 5331
refl 643
law 5842
subst 5841 643 255 1103 5843
subst 5837 255 643 5844 1103
mp 5836 5840 5845
mp 5537 5835 5846
mp 5531 5532 5847
intro 5848
imp 204 89
spec 321 1 1103
spec 320 5 5851
mp 5850 5852 1103
mp 186 5849 5853
intro 5854
dne 5855
intro 5856
intro 5857
intro 5858
gen 5859
gen 5860
gen 5861
gen 5862
gen 5863
gen 5864
mp 656 5525 5865
intro 5866
+ 5 246
= 5868 127
spec 4705 246 1103
* 5 507
+ 17 5871
= 5872 1
= 25 42
spec 15 5 1103
spec 5874 246 5875
subst 5873 247 127 5287 5876
mp 5869 5870 5877
intro 5878
mp 4707 1103 5879
intro 5880
gen 5881
mp 250 5279 5882
intro 5883
dne 5884
intro 5885
gen 5886
gen 5887
gen 5888
gen 5889
mp 636 5867 5890
intro 5891
* 6 255
s 5893
* 5894 1
* 4543 17
s 5896
= 5895 5897
imp 5898 89
all 5899
imp 5900 89
imp 2653 5901
all 5902
imp 5903 89
all 5904
imp 204 451
imp 331 5906
all 5907
* 6 591
s 5909
* 5910 1
* 3057 17
s 5912
= 5911 5913
imp 5914 89
all 5915
imp 5916 89
imp 502 5917
all 5918
imp 5919 89
all 5920
imp 5921 89
imp 5908 5922
imp 443 5923
spec 521 17 1103
spec 5924 5 5925
mp 572 5926 1103
mp 579 5927 1103
+ 4548 112
= 5 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5142 5934
imp 5935 89
imp 773 4158
imp 757 5937
all 5938
all 5939
imp 5940 89
imp 5936 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
s 5281
* 506 255
+ 5948 17
* 5947 5949
+ 255 5950
= 5951 541
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 539 5956
imp 5957 89
* 4578 112
s 5959
* 4577 598
+ 5961 127
* 5960 5962
+ 598 5963
= 5964 600
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 597 5969
imp 5970 89
imp 607 5971
imp 590 5972
all 5973
all 5974
imp 5975 89
imp 5958 5976
imp 5977 89
s 401
* 240 127
+ 5980 5
* 5979 5981
+ 127 5982
spec 5944 5983 1103
= 25 506
imp 5985 89
all 5986
imp 5987 89
imp 121 2664
spec 175 5 1103
spec 5989 240 5990
= 128 506
imp 5992 89
all 5993
imp 5994 89
= 25 127
imp 5996 89
all 5997
imp 5998 89
= 113 255
imp 6000 89
all 6001
imp 6002 89
imp 1909 121
imp 6003 6004
= 128 17
imp 6006 89
all 6007
imp 6008 89
imp 108 709
imp 6009 6010
all 6011
spec 125 5 1103
spec 6012 112 6013
spec 6005 240 6014
mp 5999 6015 1103
+ 2941 1
= 6017 506
imp 6018 89
all 6019
imp 6020 89
= 128 2941
imp 6022 89
all 6023
imp 6024 89
* 51 255
= 1251 6026
imp 6027 89
all 6028
imp 6029 89
+ 6026 1
= 6031 5
imp 6032 89
all 6033
imp 6034 89
imp 6035 1909
imp 6030 6036
= 1344 17
imp 6038 89
all 6039
imp 6040 89
imp 108 3941
imp 6041 6042
all 6043
spec 125 112 1103
spec 6044 1858 6045
spec 6037 240 6046
= 112 1858
imp 4935 1909
spec 110 112 1103
spec 6049 1858 6050
= 1 2941
spec 56 112 1103
refl 1858
law 6054
subst 6052 1858 112 6053 6055
mp 6048 6051 6056
mp 6025 6047 6057
= 128 127
imp 6059 89
all 6060
imp 6061 89
= 298 382
imp 6063 89
all 6064
imp 6065 89
= 298 292
imp 6067 89
all 6068
imp 6069 89
= 6031 642
imp 6071 89
all 6072
imp 6073 89
imp 1909 6074
imp 6070 6075
= 298 637
imp 6077 89
all 6078
imp 6079 89
+ 1780 1
= 6081 937
imp 6082 89
all 6083
imp 6084 89
imp 108 6085
imp 6080 6086
all 6087
= 6081 148
imp 6089 89
all 6090
imp 6091 89
imp 108 6092
imp 572 6093
all 6094
all 6095
spec 157 51 1103
spec 6096 168 6097
spec 6088 112 6098
spec 6076 112 6099
spec 326 17 1103
mp 6066 6100 6101
spec 92 112 1103
mp 6062 6102 6103
mp 6021 6058 6104
mp 5995 6016 6105
mp 5988 5991 6106
mp 539 1103 6107
* 1 5981
+ 6109 127
* 6110 241
+ 6111 5
= 5983 6112
spec 5953 6110 1103
s 549
* 6115 5949
+ 255 6116
* 1 5949
+ 6118 255
* 6119 507
+ 6120 17
= 6117 6121
s 5143
* 4542 591
+ 6124 5
* 6123 6125
+ 591 6126
* 1 6125
+ 6128 591
* 6129 4543
+ 6130 5
= 6127 6131
all 6132
s 5166
* 4577 17
+ 6135 5
* 6134 6136
+ 17 6137
* 1 6136
+ 6139 17
* 6140 4578
+ 6141 5
= 6138 6142
all 6143
all 6144
spec 534 240 1103
spec 6145 127 6146
spec 6133 5 6147
spec 6122 1 6148
mp 6113 6114 6149
intro 6150
mp 5955 6108 6151
intro 6152
mp 5958 1103 6153
= 5221 5963
imp 6155 89
all 6156
imp 6157 89
* 3630 1
= 6159 5
imp 6160 89
all 6161
imp 6162 89
+ 764 5
= 6164 3667
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 3666 6169
imp 6170 89
imp 6163 6171
imp 3674 6172
+ 6124 112
* 5897 6174
= 169 3676
imp 6176 89
all 6177
imp 6178 89
+ 3681 17
= 797 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
* 3676 1
= 6188 5
imp 6189 89
all 6190
imp 6191 89
+ 797 5
= 6193 6180
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6179 6198
imp 6199 89
imp 6192 6200
imp 6187 6201
all 6202
= 169 4298
imp 6204 89
all 6205
imp 6206 89
+ 4303 17
= 1257 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6207 6213
imp 6214 89
* 4298 1
= 6216 5
imp 6217 89
all 6218
imp 6219 89
+ 1257 5
= 6221 6208
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6207 6226
imp 6227 89
imp 6220 6228
imp 6215 6229
all 6230
all 6231
= 1350 541
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 539 6237
imp 6238 89
+ 1350 5
= 6240 541
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 539 6245
imp 6246 89
imp 553 6247
imp 6239 6248
all 6249
all 6250
all 6251
spec 567 591 1103
spec 6252 255 6253
spec 6232 5 6254
spec 6203 1 6255
spec 6173 6175 6256
mp 607 6257 1103
= 5221 5960
imp 6259 89
all 6260
imp 6261 89
* 863 598
s 6263
* 6264 127
s 6265
= 6159 6266
imp 6267 89
all 6268
imp 6269 89
* 6266 5
= 6159 6271
imp 6272 89
all 6273
imp 6274 89
imp 6270 6275
= 6188 17
imp 6277 89
all 6278
imp 6279 89
= 6188 69
imp 6281 89
all 6282
imp 6283 89
imp 6280 6284
all 6285
spec 351 5894 1103
spec 6286 5897 6287
spec 6276 6174 6288
= 7 591
imp 6290 89
all 6291
imp 6292 89
* 6 598
s 6294
* 6295 1
= 6296 6266
imp 6297 89
all 6298
imp 6299 89
imp 6293 6300
spec 6301 5 1103
mp 590 6302 1103
mp 6262 6289 6303
mp 6158 6258 6304
intro 6305
intro 6306
gen 6307
gen 6308
mp 5975 6154 6309
intro 6310
mp 5978 5984 6311
intro 6312
mp 5946 1103 6313
intro 6314
gen 6315
mp 5905 5928 6316
intro 6317
dne 6318
intro 6319
intro 6320
intro 6321
gen 6322
gen 6323
gen 6324
gen 6325
mp 631 5892 6326
intro 6327
mp 539 1103 1103
intro 6329
intro 6330
mp 547 1103 6331
intro 6332
dne 6333
mp 539 1103 6334
mp 545 1103 1103
intro 6336
intro 6337
mp 547 1103 6338
intro 6339
dne 6340
+ 591 17
= 6342 5929
imp 6343 89
all 6344
imp 6345 89
= 5143 17
imp 6347 89
all 6348
+ 598 112
+ 4583 127
= 6350 6351
imp 6352 89
all 6353
imp 6354 89
* 8 4543
+ 6356 112
= 6342 6357
spec 6353 8 1103
* 18 4578
+ 6360 127
= 4212 6361
* 5 4543
+ 6363 112
= 1 598
refl 591
law 6366
subst 6365 591 6364 1103 6367
* 17 4578
+ 6369 127
+ 6370 1
= 6371 6361
* 4578 5
= 1 6373
refl 5143
law 6375
subst 6374 5143 17 1103 6376
refl 17
law 6378
subst 1186 17 5143 6377 6379
+ 6370 6373
= 6381 1
* 127 255
* 1 6383
* 1 255
* 5 6383
+ 256 112
+ 6386 6387
+ 5 6388
+ 6385 6389
+ 6384 6390
+ 1 6391
= 1 6361
= 6361 1
+ 6386 256
+ 5 6395
+ 6385 6396
+ 6384 6397
+ 1 6398
+ 6399 112
* 255 591
* 5 6401
* 17 6401
* 17 591
+ 6403 6404
+ 17 6405
+ 2409 6406
+ 6402 6407
+ 5 6408
+ 6409 127
= 6410 1
+ 6398 112
+ 1 6412
+ 6408 127
+ 5 6414
= 6415 8
= 6414 1
+ 6397 112
+ 6384 6418
+ 6407 127
+ 6402 6420
+ 6402 1
= 6421 6422
= 6420 1
+ 6396 112
+ 6385 6425
+ 6406 127
+ 2409 6427
+ 2409 1
= 6428 6429
= 6427 1
+ 6395 112
+ 5 6432
+ 6405 127
+ 17 6434
= 6435 25
+ 6405 1
+ 6404 1
+ 6403 6438
= 6437 6439
* 591 598
* 112 6441
+ 6442 5
+ 6443 1
+ 6442 8
= 6444 6445
all 6446
spec 23 6386 1103
spec 6447 256 6448
spec 6440 112 6449
refl 6433
law 6451
subst 6436 6432 6388 6450 6452
+ 6406 1
+ 17 6437
= 6454 6455
+ 112 8
= 159 6457
all 6458
spec 23 5 1103
spec 6459 6395 6460
spec 6456 112 6461
subst 6431 6433 6389 6453 6462
refl 6426
law 6464
subst 6430 6425 6389 6463 6465
+ 6407 1
+ 2409 6454
= 6467 6468
* 17 598
+ 6470 5
+ 6471 1
+ 6470 8
= 6472 6473
all 6474
spec 23 6385 1103
spec 6475 6396 6476
spec 6469 112 6477
subst 6424 6426 6390 6466 6478
refl 6419
law 6480
subst 6423 6418 6390 6479 6481
+ 6408 1
+ 6402 6467
= 6483 6484
* 17 6441
+ 6486 5
+ 6487 1
+ 6486 8
= 6488 6489
all 6490
spec 23 6384 1103
spec 6491 6397 6492
spec 6485 112 6493
subst 6417 6419 6391 6482 6494
refl 6413
law 6496
subst 6416 6412 6391 6495 6497
+ 6409 1
+ 5 6483
= 6499 6500
spec 23 1 1103
spec 22 6398 6502
spec 6501 112 6503
subst 6411 6413 6392 6498 6504
= 6361 5318
= 6360 1
+ 6383 255
+ 51 6508
* 13 6509
+ 5 17
+ 6401 591
+ 51 6512
* 6511 6513
= 6514 1
+ 6384 6385
+ 1 6516
+ 6517 6396
+ 6402 2409
+ 5 6519
+ 6520 6406
= 6521 1
+ 6516 6396
+ 1 6523
+ 6519 6406
+ 5 6525
= 6526 8
+ 6519 1
+ 6402 6429
= 6528 6529
spec 6491 6385 6492
spec 6530 6396 6531
refl 6524
law 6533
subst 6527 6523 6398 6532 6534
+ 6520 1
+ 5 6528
= 6536 6537
spec 22 6516 6502
spec 6538 6396 6539
subst 6522 6524 6399 6535 6540
* 1 6509
* 5 6509
+ 6542 6543
* 5 6513
* 17 6513
+ 6545 6546
= 6547 1
+ 6517 6543
+ 6520 6546
= 6550 6536
= 6546 1
* 5 51
* 5 6508
+ 6553 6554
* 17 51
* 17 6512
+ 6556 6557
= 6558 1
+ 5 6554
+ 17 6557
= 6561 25
+ 6401 1
* 17 6563
+ 6403 70
= 6564 6565
* 112 8
+ 148 340
= 6567 6568
all 6569
spec 74 5 1103
spec 6570 6383 6571
spec 6566 255 6572
refl 6560
law 6574
subst 6562 6554 6395 6573 6575
+ 1 6557
= 6558 6577
spec 53 5 1103
refl 6555
law 6580
subst 6578 6553 5 6579 6581
subst 6559 6560 6396 6576 6582
* 17 298
+ 6556 70
= 6584 6585
spec 6570 51 6571
spec 6586 6508 6587
subst 6552 6555 6396 6583 6588
refl 6549
law 6590
subst 6551 6543 6396 6589 6591
+ 1 6546
= 6547 6593
= 6545 1
* 1 6508
+ 52 6596
* 5 6512
+ 6553 6598
= 6599 1
+ 1 6596
+ 5 6598
= 6602 8
* 5 6563
+ 6402 59
= 6604 6605
spec 74 1 1103
spec 73 6383 6607
spec 6606 255 6608
refl 6601
law 6610
subst 6603 6596 6516 6609 6611
+ 1 6598
= 6599 6613
spec 53 1 1103
refl 6597
law 6616
subst 6614 52 1 6615 6617
subst 6600 6601 6517 6612 6618
* 5 298
+ 6553 59
= 6620 6621
spec 73 51 6607
spec 6622 6508 6623
subst 6595 6597 6517 6619 6624
refl 6544
law 6626
subst 6594 6542 6517 6625 6627
subst 6548 6549 6518 6592 6628
* 6511 1
+ 59 70
= 6630 6631
spec 80 1 1103
spec 79 5 6633
spec 6632 6509 6634
subst 6515 6544 6518 6629 6635
subst 6515 6518 6399 6541 6636
* 13 4543
* 6511 4578
= 6639 6630
= 4578 1
+ 6508 51
+ 6512 51
= 6643 1
+ 51 255
+ 6383 6645
+ 6401 298
+ 51 6563
= 6647 6648
+ 6441 8
+ 6441 1
+ 5 6651
= 6650 6652
all 6653
spec 34 6383 1103
spec 6654 51 6655
spec 6649 255 6656
+ 255 51
+ 6383 6658
+ 591 51
+ 6401 6660
= 6661 6563
+ 1 591
= 1344 6663
spec 15 255 1103
spec 6664 51 6665
refl 6659
law 6667
subst 6662 6658 6645 6666 6668
+ 6512 1
+ 6401 1344
= 6670 6671
+ 6441 5
+ 6673 1
= 6674 6650
all 6675
spec 23 6383 1103
spec 6676 255 6677
spec 6672 51 6678
subst 6644 6659 6646 6669 6679
subst 6644 6646 6509 6657 6680
s 6508
= 1 6643
+ 6508 0
s 6684
+ 6512 0
s 6686
= 6687 193
add0 6508
law 6689
refl 6685
law 6691
subst 6688 6684 6508 6690 6692
addS 6508 0
law 6694
subst 6644 6685 6682 6693 6695
refl 6642
law 6697
subst 6683 6642 6682 6696 6698
= 4578 193
= 4577 1
+ 51 127
* 6702 255
* 6645 591
= 6704 1
+ 255 6383
spec 6664 6383 6665
+ 6026 6383
* 51 591
+ 6709 6401
+ 1 6401
= 6710 6711
spec 56 255 1103
refl 6708
law 6714
subst 6712 6026 255 6713 6715
* 6645 1
+ 55 1297
= 6717 6718
+ 51 5
* 6720 1
+ 55 59
= 6721 6722
all 6723
spec 80 51 1103
spec 6724 127 6725
spec 6719 255 6726
subst 6705 6708 6706 6716 6727
subst 6705 6706 6508 6707 6728
= 4577 2297
= 637 1
+ 127 51
= 1251 5322
spec 15 127 1103
spec 6733 51 6734
= 1 6658
= 6658 1
+ 127 0
s 6738
+ 255 0
s 6740
= 6741 193
add0 127
law 6743
refl 6739
law 6745
subst 6742 6738 127 6744 6746
addS 127 0
law 6748
subst 6737 6739 292 6747 6749
refl 6732
law 6751
subst 6736 6732 292 6750 6752
subst 6731 6732 6702 6735 6753
refl 4542
law 6755
subst 6730 292 6702 6754 6756
subst 6701 6703 6508 6729 6757
refl 4543
law 6759
subst 6700 4542 6508 6758 6760
subst 6641 6682 6642 6699 6761
subst 6641 6642 6509 6681 6762
refl 6638
law 6764
subst 6640 4543 6509 6763 6765
= 6360 4583
spec 5874 1 5875
refl 6356
law 6769
subst 6767 8 13 6768 6770
subst 6507 6638 6510 6766 6771
subst 6507 6510 6399 6637 6772
refl 6357
law 6774
subst 6506 6356 6399 6773 6775
subst 6394 6400 6392 6505 6776
subst 6393 6357 6392 6777 6775
+ 6389 6517
+ 6404 127
+ 6403 6780
+ 17 6781
+ 6782 6520
= 6783 1
+ 6385 6388
+ 6384 6785
+ 1 6786
+ 5 6787
+ 2409 6781
+ 6402 6789
+ 5 6790
+ 17 6791
= 6792 1
+ 5 6786
+ 1 6794
+ 17 6790
+ 5 6796
= 6797 8
= 6796 1
+ 5 6785
+ 6384 6800
+ 17 6789
+ 6402 6802
= 6803 6422
+ 17 6429
+ 2409 25
= 6805 6806
+ 5 113
= 6457 6808
all 6809
spec 34 5 1103
spec 6810 6385 6811
spec 6807 6388 6812
refl 6801
law 6814
subst 6804 6800 6390 6813 6815
+ 17 6422
+ 6402 25
= 6817 6818
spec 6810 6384 6811
spec 6819 6785 6820
subst 6799 6801 6391 6816 6821
refl 6795
law 6823
subst 6798 6794 6391 6822 6824
spec 6810 1 6811
spec 32 6786 6826
subst 6793 6795 6392 6825 6827
+ 6388 6517
+ 5 6829
+ 6781 6520
+ 17 6831
= 6832 25
= 6831 1
+ 6385 6387
+ 6384 6835
+ 1 6836
+ 6386 6837
+ 2409 6780
+ 6402 6839
+ 5 6840
+ 6403 6841
= 6842 1
+ 6386 6836
+ 1 6844
+ 6403 6840
+ 5 6846
= 6847 8
= 6846 1
+ 6386 6835
+ 6384 6850
+ 6403 6839
+ 6402 6852
= 6853 6422
+ 6403 6429
+ 6403 1
+ 2409 6856
= 6855 6857
+ 6442 1
+ 5 6859
= 6445 6860
all 6861
spec 34 6386 1103
spec 6862 6385 6863
spec 6858 6387 6864
refl 6851
law 6866
subst 6854 6850 6785 6865 6867
+ 6403 6422
+ 6402 6856
= 6869 6870
spec 6862 6384 6863
spec 6871 6835 6872
subst 6849 6851 6786 6868 6873
refl 6845
law 6875
subst 6848 6844 6786 6874 6876
+ 6403 8
+ 5 6856
= 6878 6879
spec 6862 1 6863
spec 6880 6836 6881
subst 6843 6845 6787 6877 6882
+ 6387 6517
+ 6386 6884
+ 6780 6520
+ 6403 6886
= 6887 6856
= 6886 1
+ 6385 112
+ 6384 6890
+ 1 6891
+ 256 6892
+ 2409 127
+ 6402 6894
+ 5 6895
+ 6404 6896
= 6897 1
+ 256 6891
+ 1 6899
+ 6404 6895
+ 5 6901
= 6902 8
= 6901 1
+ 256 6890
+ 6384 6905
+ 6404 6894
+ 6402 6907
= 6908 6422
+ 6404 6429
+ 2409 6438
= 6910 6911
* 112 598
+ 6913 8
+ 6913 1
+ 5 6915
= 6914 6916
all 6917
spec 34 256 1103
spec 6918 6385 6919
spec 6912 112 6920
refl 6906
law 6922
subst 6909 6905 6835 6921 6923
+ 6404 6422
+ 6402 6438
= 6925 6926
spec 6918 6384 6919
spec 6927 6890 6928
subst 6904 6906 6836 6924 6929
refl 6900
law 6931
subst 6903 6899 6836 6930 6932
+ 6404 8
+ 5 6438
= 6934 6935
spec 6918 1 6919
spec 6936 6891 6937
subst 6898 6900 6837 6933 6938
+ 112 6517
+ 256 6940
+ 127 6520
+ 6404 6942
= 6943 6438
= 6942 1
+ 112 6516
+ 1 6946
+ 127 6519
+ 5 6948
= 6949 8
= 6948 1
+ 112 6385
+ 6384 6952
+ 127 2409
+ 6402 6954
= 6955 6422
= 128 5318
spec 15 112 1103
spec 6957 6385 6958
refl 6953
law 6960
subst 6956 6952 6890 6959 6961
+ 127 6422
+ 6402 128
= 6963 6964
+ 255 8
+ 5 1251
= 6966 6967
all 6968
spec 34 112 1103
spec 6969 6384 6970
spec 6965 6385 6971
subst 6951 6953 6891 6962 6972
refl 6947
law 6974
subst 6950 6946 6891 6973 6975
+ 127 8
+ 5 128
= 6977 6978
spec 6969 1 6970
spec 6979 6516 6980
subst 6945 6947 6892 6976 6981
refl 6941
law 6983
subst 6944 6940 6892 6982 6984
+ 6780 1
+ 6404 128
= 6986 6987
+ 6913 5
+ 6989 1
= 6990 6914
all 6991
spec 23 256 1103
spec 6992 112 6993
spec 6988 6517 6994
subst 6889 6941 6893 6985 6995
subst 6889 6893 6837 6939 6996
refl 6885
law 6998
subst 6888 6884 6837 6997 6999
+ 6781 1
+ 6403 6986
= 7001 7002
spec 6447 6387 6448
spec 7003 6517 7004
subst 6834 6885 6838 7000 7005
subst 6834 6838 6787 6883 7006
refl 6830
law 7008
subst 6833 6829 6787 7007 7009
+ 6782 1
+ 17 7001
= 7011 7012
spec 6459 6388 6460
spec 7013 6517 7014
subst 6784 6830 6788 7010 7015
subst 6784 6788 6392 6828 7016
+ 6389 5143
+ 6782 6373
= 7019 7011
= 6373 1
* 6509 1
* 6513 5
= 7023 1
* 6508 1
+ 55 7025
* 6512 5
+ 221 7027
= 7028 1
+ 1 7025
+ 5 7027
= 7031 8
= 7027 1
* 6383 1
+ 7034 1297
* 6401 5
+ 7036 1883
= 7037 1
+ 6384 1297
+ 6402 1883
= 7040 6422
= 1390 2297
spec 66 255 1103
spec 7042 1 7043
refl 7039
law 7045
subst 7041 1297 6385 7044 7046
+ 1 1883
= 7037 7048
= 7036 1
* 127 6385
* 255 2409
= 7052 1
* 1 127
* 7054 255
* 256 1
* 5 1297
= 7056 7057
spec 85 127 2426
spec 7058 255 7059
* 976 255
* 1875 591
= 7062 2297
= 1297 6385
spec 66 127 1103
spec 7064 1 7065
refl 7061
law 7067
subst 7063 976 7054 7066 7068
= 1 7062
* 1875 1
* 255 59
= 7071 7072
* 1883 1
* 591 59
= 7074 7075
all 7076
spec 86 127 1103
spec 7077 1 7078
spec 7073 255 7079
subst 7070 7061 7051 7080 7068
subst 7053 7061 7055 7069 7081
subst 7053 7055 6384 7060 7082
* 127 1297
* 255 1883
= 7085 1297
refl 7084
law 7087
subst 7086 1297 6385 7044 7088
* 6401 1
* 255 1390
= 7090 7091
spec 7077 255 7078
spec 7092 1 7093
subst 7050 7084 7051 7089 7094
subst 7050 7051 6384 7083 7095
refl 7035
law 7097
subst 7049 7034 6384 7096 7098
subst 7038 7039 6516 7047 7099
* 6512 1
+ 7090 1390
= 7101 7102
* 6673 1
* 6441 1
+ 7105 59
= 7104 7106
all 7107
spec 80 6383 1103
spec 7108 255 7109
spec 7103 1 7110
subst 7033 7035 6516 7100 7111
refl 7030
law 7113
subst 7032 7025 6516 7112 7114
+ 1 7027
= 7028 7116
refl 7026
law 7118
subst 7117 55 1 1659 7119
subst 7029 7030 6517 7115 7120
* 6513 1
+ 55 7101
= 7122 7123
spec 6724 6508 6725
spec 7124 1 7125
subst 7024 7026 6517 7121 7126
= 6373 64
subst 7128 4543 6509 6763 6376
subst 7021 7022 6517 7127 7129
refl 7018
law 7131
subst 7020 5143 6517 7130 7132
+ 1 6373
= 6381 7134
= 6370 1
= 6370 5318
= 6369 1
= 6369 70
refl 6363
law 7140
subst 7139 4543 6509 6763 7141
subst 7138 6543 6396 6589 7142
refl 6364
law 7144
subst 7137 6363 6396 7143 7145
subst 7136 6425 6389 6463 7146
+ 6364 5143
refl 7148
law 7149
subst 7135 6364 6389 7147 7150
subst 6382 7018 6779 7133 7151
subst 6382 6779 6392 7017 7152
subst 6382 6392 6357 6778 7153
subst 6372 5143 17 6380 7154
subst 6362 6364 591 6368 7155
mp 6358 6359 7156
intro 7157
mp 6355 1103 7158
intro 7159
gen 7160
mp 6349 1103 7161
intro 7162
dne 7163
mp 6346 1103 7164
intro 7165
gen 7166
mp 544 6341 7167
intro 7168
dne 7169
mp 558 6335 7170
intro 7171
intro 7172
intro 7173
gen 7174
gen 7175
gen 7176
gen 7177
gen 7178
mp 568 6328 7179
intro 7180
* 127 112
+ 7182 17
* 740 7183
+ 112 7184
= 7185 1
* 5 112
* 1 7187
* 17 112
* 1 7189
* 112 112
* 17 7191
* 1 7192
+ 17 7189
+ 5 7194
+ 7193 7195
+ 7190 7196
+ 7188 7197
+ 64 7198
* 5 7183
+ 7200 112
* 7201 292
+ 7202 17
= 1 7203
= 7203 1
+ 7193 7194
+ 7190 7206
+ 7188 7207
+ 64 7208
+ 7209 5
* 5 2781
* 112 127
* 5 7212
* 127 127
* 112 7214
* 5 7215
+ 112 7212
+ 7216 7217
+ 7213 7218
+ 7211 7219
+ 2400 7220
+ 7221 17
= 7222 1
+ 7208 5
+ 64 7224
+ 7220 17
+ 2400 7226
+ 2400 1
= 7227 7228
= 7226 1
+ 7207 5
+ 7188 7231
+ 7219 17
+ 7211 7233
+ 7211 1
= 7234 7235
= 7233 1
+ 7206 5
+ 7190 7238
+ 7218 17
+ 7213 7240
+ 7213 1
= 7241 7242
= 7240 1
+ 7194 5
+ 7193 7245
+ 7217 17
+ 7216 7247
+ 7216 1
= 7248 7249
= 7247 1
+ 5 7189
+ 17 7252
+ 112 25
+ 17 113
= 7254 7255
all 6979
spec 34 17 1103
spec 7257 5 7258
spec 7256 7189 7259
+ 7189 5
+ 17 7261
+ 7212 17
+ 112 7263
= 7264 113
+ 7212 1
+ 1 7212
= 7266 7267
spec 15 7189 1103
spec 7268 5 7269
refl 7262
law 7271
subst 7265 7261 7252 7270 7272
+ 7217 1
+ 112 7266
= 7274 7275
+ 4013 1
= 7277 6977
all 7278
spec 23 17 1103
spec 7279 7189 7280
spec 7276 5 7281
subst 7251 7262 7253 7273 7282
subst 7251 7253 7195 7260 7283
refl 7246
law 7285
subst 7250 7245 7195 7284 7286
+ 7218 1
+ 7216 7274
= 7288 7289
* 255 255
* 127 7291
* 17 7292
+ 7293 5
+ 7294 1
+ 7293 8
= 7295 7296
all 7297
spec 23 7193 1103
spec 7298 7194 7299
spec 7290 5 7300
subst 7244 7246 7196 7287 7301
refl 7239
law 7303
subst 7243 7238 7196 7302 7304
+ 7219 1
+ 7213 7288
= 7306 7307
* 17 6383
+ 7309 5
+ 7310 1
+ 7309 8
= 7311 7312
all 7313
spec 23 7190 1103
spec 7314 7206 7315
spec 7308 5 7316
subst 7237 7239 7197 7305 7317
refl 7232
law 7319
subst 7236 7231 7197 7318 7320
+ 7220 1
+ 7211 7306
= 7322 7323
* 17 871
+ 7325 5
+ 7326 1
+ 7325 8
= 7327 7328
all 7329
spec 23 7188 1103
spec 7330 7207 7331
spec 7324 5 7332
subst 7230 7232 7198 7321 7333
refl 7225
law 7335
subst 7229 7224 7198 7334 7336
+ 7221 1
+ 2400 7322
= 7338 7339
+ 7261 1
+ 7189 8
= 7341 7342
all 7343
spec 23 64 1103
spec 7344 7208 7345
spec 7340 5 7346
subst 7223 7225 7199 7337 7347
= 7203 42
= 7202 1
+ 7190 17
+ 64 7351
+ 51 112
* 7352 7353
+ 7213 112
+ 2400 7355
* 7356 6702
= 7357 1
+ 64 7188
+ 7359 7207
+ 2400 7211
+ 7361 1
+ 2400 7235
= 7362 7363
spec 7344 7188 7345
spec 7364 7207 7365
* 64 7353
* 7351 7353
+ 7367 7368
* 2400 6702
* 7355 6702
+ 7370 7371
= 7372 1
+ 7359 7368
+ 7361 7371
= 7375 7362
= 7371 1
+ 7190 7193
+ 7378 7194
+ 7213 7216
+ 7380 1
+ 7213 7249
= 7381 7382
spec 7314 7193 7315
spec 7383 7194 7384
* 7190 7353
* 17 7353
+ 7386 7387
* 7213 6702
* 112 6702
+ 7389 7390
= 7391 1
+ 7378 7387
+ 7380 7390
= 7394 7381
= 7390 1
+ 6556 7189
* 112 51
+ 7398 7212
= 7399 7267
spec 53 17 1103
refl 7397
law 7402
subst 7400 6556 17 7401 7403
* 112 298
+ 7398 340
= 7405 7406
* 127 8
+ 1836 976
= 7408 7409
all 7410
spec 74 17 1103
spec 7411 51 7412
spec 7407 112 7413
subst 7396 7397 7194 7404 7414
refl 7393
law 7416
subst 7395 7387 7194 7415 7417
+ 1 7390
= 7391 7419
= 7389 1
* 7190 51
* 7190 112
+ 7422 7423
* 7213 51
* 7213 127
+ 7425 7426
= 7427 1
+ 7190 7423
+ 7213 7426
= 7430 7242
= 7426 1
* 7189 112
* 1 7433
* 7212 127
* 5 7435
= 7436 59
* 7212 1
* 112 976
= 7438 7439
* 1836 1
* 127 59
= 7441 7442
all 7443
spec 86 17 1103
spec 7444 112 7445
spec 7440 112 7446
refl 7434
law 7448
subst 7437 7433 7192 7447 7449
* 7213 1
* 5 7438
= 7451 7452
spec 85 7189 2426
spec 7453 112 7454
subst 7432 7434 7193 7450 7455
refl 7429
law 7457
subst 7431 7423 7193 7456 7458
+ 1 7426
= 7427 7460
spec 53 7190 1103
refl 7424
law 7463
subst 7461 7422 7190 7462 7464
subst 7428 7429 7378 7459 7465
* 7213 298
+ 7425 7451
= 7467 7468
* 7309 8
* 7309 5
* 7309 1
+ 7471 7472
= 7470 7473
all 7474
spec 74 7190 1103
spec 7475 51 7476
spec 7469 112 7477
subst 7421 7424 7378 7466 7478
refl 7388
law 7480
subst 7420 7386 7378 7479 7481
subst 7392 7393 7379 7418 7482
* 7355 1
+ 7451 340
= 7484 7485
* 7310 1
+ 7472 59
= 7487 7488
all 7489
spec 80 7190 1103
spec 7490 17 7491
spec 7486 7353 7492
subst 7377 7388 7379 7483 7493
subst 7377 7379 7207 7385 7494
refl 7374
law 7496
subst 7376 7368 7207 7495 7497
+ 1 7371
= 7372 7499
= 7370 1
* 64 51
* 64 112
+ 7502 7503
* 2400 51
* 2400 127
+ 7505 7506
= 7507 1
+ 64 7503
+ 2400 7506
= 7510 7228
* 2400 1
* 5 70
= 7512 7513
spec 85 5 2426
spec 7514 112 7515
refl 7509
law 7517
subst 7511 7503 7188 7516 7518
+ 1 7506
= 7507 7520
spec 53 64 1103
refl 7504
law 7523
subst 7521 7502 64 7522 7524
subst 7508 7509 7359 7519 7525
* 2400 298
+ 7505 7512
= 7527 7528
* 7189 8
* 7189 5
* 7189 1
+ 7531 7532
= 7530 7533
all 7534
spec 74 64 1103
spec 7535 51 7536
spec 7529 112 7537
subst 7501 7504 7359 7526 7538
refl 7369
law 7540
subst 7500 7367 7359 7539 7541
subst 7373 7374 7360 7498 7542
* 7356 1
+ 7512 7484
= 7544 7545
* 7261 1
+ 7532 59
= 7547 7548
all 7549
spec 80 64 1103
spec 7550 7351 7551
spec 7546 7353 7552
subst 7358 7369 7360 7543 7553
subst 7358 7360 7209 7366 7554
* 7352 382
* 7356 292
= 7557 7544
= 292 1
+ 112 51
spec 6957 51 6958
= 1 6732
= 6732 1
+ 112 0
s 7564
= 6739 193
add0 112
law 7567
refl 7565
law 7569
subst 7566 7564 112 7568 7570
addS 112 0
law 7572
subst 7563 7565 382 7571 7573
refl 7560
law 7575
subst 7562 7560 382 7574 7576
subst 7559 7560 7353 7561 7577
refl 7556
law 7579
subst 7558 382 7353 7578 7580
* 1 292
= 7202 7582
= 7201 1
+ 64 7190
+ 7585 17
+ 2400 7213
+ 7587 1
+ 2400 7242
= 7588 7589
spec 7344 7190 7345
spec 7590 17 7591
= 7201 4212
= 7200 1
* 1 7252
* 5 25
+ 2400 59
= 7596 7597
spec 73 5 6607
spec 7598 7189 7599
= 7200 59
= 7183 1
= 7183 42
= 976 7054
spec 66 112 1103
spec 7604 17 7605
refl 524
law 7607
subst 7603 432 7189 7606 7608
subst 7602 7261 7252 7270 7609
refl 527
law 7611
subst 7601 524 7252 7610 7612
subst 7594 7595 7585 7600 7613
refl 528
law 7615
subst 7593 527 7585 7614 7616
subst 7584 7586 7352 7592 7617
refl 529
law 7619
subst 7583 528 7352 7618 7620
subst 7350 7556 7354 7581 7621
subst 7350 7354 7209 7555 7622
refl 530
law 7624
subst 7349 529 7209 7623 7625
subst 7205 7210 7199 7348 7626
subst 7204 530 7199 7627 7625
+ 7193 7252
+ 7190 7629
+ 7188 7630
+ 64 7631
+ 17 7632
+ 17 7212
+ 7216 7634
+ 7213 7635
+ 7211 7636
+ 2400 7637
+ 112 7638
= 7639 1
+ 17 7631
+ 64 7641
+ 112 7637
+ 2400 7643
= 7644 7228
= 7643 1
+ 17 7630
+ 7188 7647
+ 112 7636
+ 7211 7649
= 7650 7235
= 7649 1
+ 17 7629
+ 7190 7653
+ 112 7635
+ 7213 7655
= 7656 7242
= 7655 1
+ 7193 7253
+ 112 7634
+ 7216 7660
= 7661 7249
refl 7659
law 7663
subst 7662 7253 7195 7260 7664
+ 112 7249
+ 7216 113
= 7666 7667
spec 7257 7193 7258
spec 7668 7252 7669
subst 7658 7659 7196 7665 7670
refl 7654
law 7672
subst 7657 7653 7196 7671 7673
+ 112 7242
+ 7213 113
= 7675 7676
spec 7257 7190 7258
spec 7677 7629 7678
subst 7652 7654 7197 7674 7679
refl 7648
law 7681
subst 7651 7647 7197 7680 7682
+ 112 7235
+ 7211 113
= 7684 7685
spec 7257 7188 7258
spec 7686 7630 7687
subst 7646 7648 7198 7683 7688
refl 7642
law 7690
subst 7645 7641 7198 7689 7691
+ 112 7228
+ 2400 113
= 7693 7694
spec 7257 64 7258
spec 7695 7631 7696
subst 7640 7642 7199 7692 7697
= 7185 113
= 7184 1
* 1 112
+ 1 7701
+ 51 7702
* 7703 7252
* 5 127
+ 5 7705
+ 51 7706
* 7707 7634
= 7708 1
+ 7188 7378
+ 64 7710
+ 7252 7711
+ 7211 7380
+ 2400 7713
+ 7634 7714
= 7715 1
+ 7193 7189
+ 7190 7717
+ 7188 7718
+ 64 7719
+ 5 7720
+ 7216 7212
+ 7213 7722
+ 7211 7723
+ 2400 7724
+ 17 7725
= 7726 1
+ 5 7719
+ 64 7728
+ 17 7724
+ 2400 7730
= 7731 7228
= 7730 1
+ 5 7718
+ 7188 7734
+ 17 7723
+ 7211 7736
= 7737 7235
= 7736 1
+ 5 7717
+ 7190 7740
+ 17 7722
+ 7213 7742
= 7743 7242
+ 17 7249
+ 7216 25
= 7745 7746
spec 6810 7193 6811
spec 7747 7189 7748
refl 7741
law 7750
subst 7744 7740 7629 7749 7751
+ 17 7242
+ 7213 25
= 7753 7754
spec 6810 7190 6811
spec 7755 7717 7756
subst 7739 7741 7630 7752 7757
refl 7735
law 7759
subst 7738 7734 7630 7758 7760
+ 17 7235
+ 7211 25
= 7762 7763
spec 6810 7188 6811
spec 7764 7718 7765
subst 7733 7735 7631 7761 7766
refl 7729
law 7768
subst 7732 7728 7631 7767 7769
+ 17 7228
+ 2400 25
= 7771 7772
spec 6810 64 6811
spec 7773 7719 7774
subst 7727 7729 7632 7770 7775
+ 7189 7711
+ 5 7777
+ 7212 7714
+ 17 7779
= 7780 25
= 7779 1
+ 7189 7710
+ 64 7783
+ 7212 7713
+ 2400 7785
= 7786 7228
= 7785 1
+ 7189 7378
+ 7188 7789
+ 7212 7380
+ 7211 7791
= 7792 7235
= 7791 1
+ 7189 7193
+ 7190 7795
+ 7212 7216
+ 7213 7797
= 7798 7242
spec 7268 7193 7269
refl 7796
law 7801
subst 7799 7795 7717 7800 7802
+ 7212 7242
+ 7213 7266
= 7804 7805
+ 6383 8
+ 6383 1
+ 5 7808
= 7807 7809
all 7810
spec 34 7189 1103
spec 7811 7190 7812
spec 7806 7193 7813
subst 7794 7796 7718 7803 7814
refl 7790
law 7816
subst 7793 7789 7718 7815 7817
+ 7212 7235
+ 7211 7266
= 7819 7820
spec 7811 7188 7812
spec 7821 7378 7822
subst 7788 7790 7719 7818 7823
refl 7784
law 7825
subst 7787 7783 7719 7824 7826
+ 7212 7228
+ 2400 7266
= 7828 7829
spec 7811 64 7812
spec 7830 7710 7831
subst 7782 7784 7720 7827 7832
refl 7778
law 7834
subst 7781 7777 7720 7833 7835
+ 7634 1
+ 17 7266
= 7837 7838
spec 6459 7189 6460
spec 7839 7711 7840
subst 7716 7778 7721 7836 7841
subst 7716 7721 7632 7776 7842
* 51 7252
* 7702 7252
+ 7844 7845
* 51 7634
* 7706 7634
+ 7847 7848
= 7849 1
+ 7252 7845
+ 7634 7848
= 7852 7837
= 7848 1
+ 7188 7193
+ 7585 7855
+ 7211 7216
+ 7587 7857
= 7858 1
+ 7190 7855
+ 64 7860
+ 7213 7857
+ 2400 7862
= 7863 7228
+ 7213 7235
+ 7211 7242
= 7865 7866
+ 7309 1
+ 5 7868
= 7312 7869
all 7870
spec 34 7190 1103
spec 7871 7188 7872
spec 7867 7193 7873
refl 7861
law 7875
subst 7864 7860 7710 7874 7876
spec 7590 7855 7591
subst 7859 7861 7711 7877 7878
* 7701 7252
+ 7595 7880
* 5 7634
* 7705 7634
+ 7882 7883
= 7884 1
+ 7585 7880
+ 7587 7883
= 7887 7588
= 7883 1
* 7701 5
* 7701 7189
+ 7890 7891
* 7705 17
* 7705 7212
+ 7893 7894
= 7895 1
+ 7188 7891
+ 7211 7894
= 7898 7235
= 7894 1
* 112 7189
* 1 7901
* 127 7212
* 5 7903
= 7904 59
= 7903 1
* 432 112
* 7182 127
= 7908 7054
refl 7907
law 7910
subst 7909 432 7189 7606 7911
= 1 7908
* 7182 1
* 127 340
= 7914 7915
all 7073
spec 86 112 1103
spec 7917 17 7918
spec 7916 112 7919
subst 7913 7907 7901 7920 7911
subst 7906 7907 7433 7912 7921
subst 7906 7433 7192 7447 7922
refl 7902
law 7924
subst 7905 7901 7192 7923 7925
* 7705 1
* 5 976
= 7927 7928
spec 85 112 2426
spec 7929 7189 7930
subst 7900 7902 7193 7926 7931
refl 7897
law 7933
subst 7899 7891 7193 7932 7934
+ 1 7894
= 7895 7936
= 7893 1
* 1 148
* 5 146
= 7940 59
spec 7604 5 7605
refl 7939
law 7943
subst 7941 148 7187 7942 7944
spec 7929 5 7930
subst 7938 7939 7188 7945 7946
refl 7892
law 7948
subst 7937 7890 7188 7947 7949
subst 7896 7897 7855 7935 7950
* 7705 25
+ 7893 7927
= 7952 7953
* 17 255
* 7955 8
* 7955 5
* 7955 1
+ 7957 7958
= 7956 7959
all 7960
spec 74 7701 1103
spec 7961 5 7962
spec 7954 7189 7963
subst 7889 7892 7855 7951 7964
refl 7886
law 7966
subst 7888 7880 7855 7965 7967
+ 1 7883
= 7884 7969
refl 7881
law 7971
subst 7970 7595 7585 7600 7972
subst 7885 7886 7856 7968 7973
* 7706 1
+ 59 7927
= 7975 7976
spec 79 7701 6633
spec 7977 7252 7978
subst 7854 7881 7856 7974 7979
subst 7854 7856 7711 7879 7980
refl 7851
law 7982
subst 7853 7845 7711 7981 7983
+ 1 7848
= 7849 7985
= 7847 1
* 51 7189
+ 221 7988
* 51 7212
+ 1780 7990
= 7991 1
+ 5 7988
+ 17 7990
= 7994 25
spec 56 7189 1103
refl 7993
law 7997
subst 7995 7988 7189 7996 7998
+ 1 7990
= 7991 8000
spec 56 5 1103
refl 7989
law 8003
subst 8001 221 5 8002 8004
subst 7992 7993 7252 7999 8005
* 51 25
+ 1780 55
= 8007 8008
* 51 8
+ 221 55
= 8010 8011
all 8012
spec 74 51 1103
spec 8013 5 8014
spec 8009 7189 8015
subst 7987 7989 7252 8006 8016
refl 7846
law 8018
subst 7986 7844 7252 8017 8019
subst 7850 7851 7712 7984 8020
* 7707 1
+ 55 7975
= 8022 8023
spec 6724 7702 6725
spec 8024 7252 8025
subst 7709 7846 7712 8021 8026
subst 7709 7712 7632 7843 8027
* 7703 524
* 7707 7183
= 8030 8022
refl 8029
law 8032
subst 8031 524 7252 7610 8033
* 1 7183
= 7184 8035
= 740 1
+ 7702 51
+ 7706 51
= 8039 1
+ 51 7701
+ 1 8041
+ 5 298
+ 51 8
= 8043 8044
spec 34 1 1103
spec 33 51 8046
spec 8045 7701 8047
+ 7701 51
+ 1 8049
+ 7705 51
+ 5 8051
= 8052 8
+ 7705 1
+ 1 7705
= 8054 8055
spec 15 7701 1103
spec 8056 51 8057
refl 8050
law 8059
subst 8053 8049 8041 8058 8060
+ 7706 1
+ 5 8054
= 8062 8063
spec 22 7701 6502
spec 8064 51 8065
subst 8040 8050 8042 8061 8066
subst 8040 8042 7703 8048 8067
s 7702
= 1 8039
+ 7702 0
s 8071
+ 7706 0
s 8073
= 8074 193
add0 7702
law 8076
refl 8072
law 8078
subst 8075 8071 7702 8077 8079
addS 7702 0
law 8081
subst 8040 8072 8069 8080 8082
refl 8038
law 8084
subst 8070 8038 8069 8083 8085
= 740 193
= 642 1
* 7353 1
* 6702 5
= 8090 1
+ 55 340
+ 221 1836
= 8093 1
+ 1 340
+ 5 1836
= 8096 8
spec 7604 1 7605
refl 8095
law 8099
subst 8097 340 7701 8098 8100
+ 1 1836
= 8093 8102
refl 8092
law 8104
subst 8103 55 1 1659 8105
subst 8094 8095 7702 8101 8106
* 6702 1
+ 55 976
= 8108 8109
spec 6724 112 6725
spec 8110 1 8111
subst 8091 8092 7702 8107 8112
= 642 64
refl 387
law 8115
subst 8114 382 7353 7578 8116
subst 8088 8089 7702 8113 8117
refl 523
law 8119
subst 8087 387 7702 8118 8120
subst 8037 8069 8038 8086 8121
subst 8037 8038 7703 8068 8122
refl 525
law 8124
subst 8036 523 7703 8123 8125
subst 7700 8029 7704 8034 8126
subst 7700 7704 7632 8028 8127
refl 526
law 8129
subst 7699 525 7632 8128 8130
subst 7186 7633 7199 7698 8131
subst 7186 7199 530 7628 8132
gen 8133
gen 8134
gen 8135
gen 8136
mp 535 7181 8137
intro 8138
imp 502 5901
all 8140
imp 8141 89
all 8142
imp 8143 89
imp 204 8144
all 8145
spec 8145 1 1103
mp 92 8147 1947
intro 8148
imp 386 5901
all 8150
imp 8151 89
all 8152
imp 8153 89
imp 319 8154
imp 8145 8155
all 8156
imp 1535 513
all 8158
imp 8159 89
all 8160
imp 8161 89
imp 97 8162
ind 8145
* 6 112
s 8165
* 8166 1
* 241 0
s 8168
= 8167 8169
imp 8170 89
all 8171
imp 8172 89
imp 1535 8173
all 8174
spec 8160 0 1103
mp 8175 8176 1563
intro 8177
intro 8178
mp 8163 8164 8179
spec 5102 5 5103
mp 102 8181 5105
mp 319 8182 1103
mp 204 1103 8183
= 7 292
imp 8185 89
all 8186
imp 8187 89
* 4578 17
s 8189
= 5911 8190
imp 8191 89
all 8192
imp 8193 89
imp 8188 8194
all 8195
imp 8196 89
all 8197
imp 8198 89
* 463 5
= 8200 6123
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
= 113 112
imp 8207 89
all 8208
imp 8209 89
* 593 5
= 8211 6134
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 2653 8218
imp 6062 8219
imp 4576 8220
imp 4569 8221
imp 4096 4626
imp 331 8223
all 8224
* 759 5
s 6159
= 8226 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 319 8234
imp 4707 8235
imp 8225 8236
imp 4622 8237
all 8238
= 298 598
imp 8240 89
all 8241
imp 8242 89
= 59 764
imp 8244 89
all 8245
imp 8246 89
imp 447 8247
imp 331 8248
all 8249
* 792 5
* 3775 1
s 8252
= 8251 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 319 8260
imp 458 8261
imp 8250 8262
imp 8243 8263
all 8264
all 8265
spec 479 112 1103
spec 8266 17 8267
spec 8239 17 8268
spec 8222 5 8269
mp 443 8270 1103
mp 454 8271 1103
spec 92 17 1103
mp 8210 8272 8273
mp 814 8274 1103
= 7 637
imp 8276 89
all 8277
imp 8278 89
* 6264 17
s 8280
= 6296 8281
imp 8282 89
all 8283
imp 8284 89
imp 8279 8285
all 8286
imp 8287 89
all 8288
imp 8289 89
= 7 863
imp 8291 89
all 8292
imp 8293 89
* 4851 1
* 4882 17
s 8296
= 8295 8297
imp 8298 89
all 8299
imp 8300 89
imp 8294 8301
all 8302
imp 8303 89
all 8304
imp 8305 89
* 127 8281
+ 8307 17
* 6264 8308
s 8309
= 6296 8310
imp 8311 89
all 8312
imp 8313 89
imp 8279 8314
all 8315
* 17 6123
+ 8317 1
spec 8304 8318 1103
* 792 1
= 8320 5
imp 8321 89
all 8322
imp 8323 89
s 6373
* 5960 8325
* 112 8325
+ 8327 5
* 4578 8328
s 8329
= 1 8310
* 6264 1
s 8332
* 127 8333
+ 8334 1
* 6264 8335
s 8336
* 6266 8333
= 8337 8338
* 4882 1
s 8340
* 5 8341
+ 8342 1
* 4882 8343
s 8344
* 4882 5
s 8346
* 8347 8341
= 8345 8348
all 8349
spec 490 4578 1103
spec 8350 112 8351
spec 8339 5 8352
refl 8330
law 8354
subst 8331 8330 8326 8353 8355
imp 2465 89
* 6266 8281
= 6296 8358
imp 8359 89
all 8360
imp 8361 89
* 4882 255
s 8363
= 8320 8364
imp 8365 89
all 8366
imp 8367 89
* 8364 5
= 8320 8369
imp 8370 89
all 8371
imp 8372 89
imp 8368 8373
= 6216 17
imp 8375 89
all 8376
imp 8377 89
= 6216 69
imp 8379 89
all 8380
imp 8381 89
imp 8378 8382
all 8383
* 193 591
s 8385
spec 351 8386 1103
spec 8384 5960 8387
spec 8374 8325 8388
= 8295 8364
imp 8390 89
all 8391
imp 8392 89
imp 6293 8393
spec 8394 1 1103
spec 210 1 1103
spec 209 127 8396
spec 217 1 1103
spec 216 127 8398
mp 8279 8399 1103
mp 3934 8397 8400
mp 8357 8401 1103
mp 1914 8395 8402
mp 6300 8389 8403
mp 8362 1103 8404
intro 8405
* 4882 112
s 8407
* 8364 8408
= 8295 8409
imp 8410 89
all 8411
imp 8412 89
subst 1007 1 127 1103 1930
* 863 764
s 8415
* 8416 1
= 8417 5
imp 8418 89
all 8419
imp 8420 89
* 8325 5960
= 1 8358
* 6266 1
* 1 6266
= 8424 8425
spec 66 5960 1103
spec 8426 8325 8427
refl 8326
law 8429
subst 8423 8326 8422 8428 8430
* 3745 1
= 8432 8281
imp 8433 89
all 8434
imp 8435 89
= 8417 8408
imp 8437 89
all 8438
imp 8439 89
* 8408 5
= 8417 8441
imp 8442 89
all 8443
imp 8444 89
imp 8440 8445
* 2139 797
s 8447
* 8448 1
= 8449 17
imp 8450 89
all 8451
imp 8452 89
= 8449 69
imp 8454 89
all 8455
imp 8456 89
imp 8453 8457
all 8458
spec 351 3716 1103
spec 8459 8325 8460
spec 8446 5960 8461
* 3716 17
= 8463 8325
spec 8434 17 1103
mp 8464 8465 1103
intro 8466
mp 8436 8462 8467
subst 8421 8422 8326 8431 8468
subst 8413 127 1 8414 8469
mp 8362 1103 8470
intro 8471
mp 8357 8406 8472
intro 8473
dne 8474
subst 8324 8326 8330 8356 8475
intro 8476
gen 8477
mp 8316 8319 8478
intro 8479
mp 8306 1103 8480
intro 8481
gen 8482
mp 8203 1103 8483
intro 8484
dne 8485
mp 8290 1103 8486
intro 8487
gen 8488
mp 8206 8275 8489
intro 8490
dne 8491
mp 8199 1103 8492
intro 8493
gen 8494
mp 8143 8184 8495
intro 8496
dne 8497
intro 8498
intro 8499
gen 8500
mp 8157 8180 8501
mp 8146 8149 8502
intro 8503
intro 8504
gen 8505
gen 8506
mp 522 8139 8507
intro 8508
s 148
* 17 8510
+ 8511 5
* 112 8512
s 8513
= 8514 1
* 17 17
* 5 8516
* 1 8517
+ 2224 2400
+ 8518 8519
+ 51 8520
s 432
* 8522 8510
= 1 8523
= 8523 1
+ 51 2400
+ 51 2224
* 8526 8527
+ 51 7189
+ 51 7187
* 8529 8530
= 8531 1
+ 8518 2400
+ 8527 8533
* 5 7192
+ 8535 7189
+ 8530 8536
= 8537 1
+ 2224 8533
+ 51 8539
+ 7187 8536
+ 51 8541
= 8542 298
+ 8535 1
+ 7187 8544
+ 7187 1
+ 8535 8546
= 8545 8547
+ 2781 8
+ 2781 1
+ 5 8550
= 8549 8551
all 8552
spec 34 2224 1103
spec 8553 8518 8554
spec 8548 2400 8555
refl 8540
law 8557
subst 8543 8539 8520 8556 8558
+ 8530 1
+ 51 8546
= 8560 8561
+ 6720 1
= 8563 8044
all 8564
spec 23 51 1103
spec 8565 2224 8566
spec 8562 8533 8567
subst 8538 8540 8521 8559 8568
* 51 8527
* 2400 8527
+ 8570 8571
* 51 8530
* 7189 8530
+ 8573 8574
= 8575 1
+ 8527 8571
+ 8530 8574
= 8578 8560
= 8574 1
+ 2400 8518
+ 7189 1
+ 1 7189
= 8582 8583
spec 15 2400 1103
spec 8584 8518 8585
* 2400 2224
+ 7505 8587
* 7189 51
* 7189 7187
+ 8589 8590
= 8591 1
+ 2400 8587
+ 7189 8590
= 8594 8582
= 8590 1
* 1 8516
* 5 8597
* 5 7191
* 17 8599
= 8600 1
* 64 8516
spec 7514 8516 7515
* 59 8516
* 69 7191
* 1 7191
= 8605 8606
= 70 2224
spec 66 5 1103
spec 8608 1 8609
refl 8604
law 8611
subst 8607 59 64 8610 8612
= 1 8605
* 148 1
* 112 59
= 8615 8616
all 8617
spec 86 5 1103
spec 8618 1 8619
spec 84 8516 8620
subst 8614 8604 8598 8621 8612
subst 8601 8604 8602 8613 8622
subst 8601 8602 8518 8603 8623
* 17 2224
* 5 8625
* 112 7187
* 17 8627
= 8628 70
= 8627 1
* 2224 17
* 7187 1
* 5 340
= 8632 8633
spec 85 17 2426
spec 8634 17 8635
* 70 17
* 148 112
= 8638 7701
= 340 7701
spec 66 17 1103
spec 8640 1 8641
refl 8637
law 8643
subst 8639 70 2224 8642 8644
= 1 8638
spec 7444 1 7445
spec 8617 17 8647
subst 8646 8637 8625 8648 8644
subst 8630 8637 8631 8645 8649
subst 8630 8631 8597 8636 8650
refl 8626
law 8652
subst 8629 8625 8597 8651 8653
* 17 340
= 7532 8655
spec 8618 17 8619
spec 8656 2224 8657
subst 8596 8626 8598 8654 8658
subst 8596 8598 8518 8624 8659
refl 8593
law 8661
subst 8595 8587 8518 8660 8662
+ 1 8590
= 8591 8664
spec 53 2400 1103
refl 8588
law 8667
subst 8665 7505 2400 8666 8668
subst 8592 8593 8581 8663 8669
* 7189 298
+ 8589 7532
= 8671 8672
* 7212 8
* 7212 5
+ 8675 7438
= 8674 8676
all 8677
spec 74 2400 1103
spec 8678 51 8679
spec 8673 2224 8680
subst 8580 8588 8581 8670 8681
subst 8580 8581 8533 8586 8682
refl 8577
law 8684
subst 8579 8571 8533 8683 8685
+ 1 8574
= 8575 8687
= 8573 1
* 51 51
* 51 2224
+ 8690 8691
* 51 7187
+ 8690 8693
= 8694 1
+ 51 8691
+ 51 8693
= 8697 298
spec 56 2224 1103
refl 8696
law 8700
subst 8698 8691 2224 8699 8701
+ 1 8693
= 8694 8703
spec 56 51 1103
refl 8692
law 8706
subst 8704 8690 51 8705 8707
subst 8695 8696 8527 8702 8708
* 51 298
+ 8690 55
= 8710 8711
spec 8013 51 8014
spec 8712 2224 8713
subst 8689 8692 8527 8709 8714
refl 8572
law 8716
subst 8688 8570 8527 8715 8717
subst 8576 8577 8534 8686 8718
* 8529 1
+ 55 7532
= 8720 8721
spec 6724 2400 6725
spec 8722 8527 8723
subst 8532 8572 8534 8719 8724
subst 8532 8534 8521 8569 8725
* 8526 481
* 8529 8510
= 8728 8720
= 8510 1
+ 2224 51
+ 1 7187
= 8546 8732
spec 15 2224 1103
spec 8733 51 8734
s 2224
+ 7187 51
= 1 8737
= 8737 1
+ 2224 0
s 8740
+ 7187 0
s 8742
= 8743 193
add0 2224
law 8745
refl 8741
law 8747
subst 8744 8740 2224 8746 8748
addS 2224 0
law 8750
subst 8739 8741 8736 8749 8751
refl 8731
law 8753
subst 8738 8731 8736 8752 8754
= 8510 193
refl 481
law 8757
subst 8756 70 2224 8642 8758
subst 8730 8736 8731 8755 8759
subst 8730 8731 8527 8735 8760
refl 8727
law 8762
subst 8729 481 8527 8761 8763
* 1 8510
= 8523 8765
= 8522 1
+ 2400 51
spec 8584 51 8585
s 2400
+ 7189 51
= 1 8771
= 8771 1
+ 2400 0
s 8774
+ 7189 0
s 8776
= 8777 193
add0 2400
law 8779
refl 8775
law 8781
subst 8778 8774 2400 8780 8782
addS 2400 0
law 8784
subst 8773 8775 8770 8783 8785
refl 8768
law 8787
subst 8772 8768 8770 8786 8788
= 8522 193
spec 8640 5 8641
refl 486
law 8792
subst 8790 69 2400 8791 8793
subst 8767 8770 8768 8789 8794
subst 8767 8768 8526 8769 8795
refl 487
law 8797
subst 8766 486 8526 8796 8798
subst 8525 8727 8528 8764 8799
subst 8525 8528 8521 8726 8800
subst 8524 487 8521 8801 8798
+ 8520 51
+ 7187 7189
+ 8535 8804
+ 8805 51
= 8806 1
+ 51 8519
+ 8518 8808
+ 8535 298
+ 51 8544
= 8810 8811
* 17 7215
+ 8813 8
+ 8813 1
+ 5 8815
= 8814 8816
all 8817
spec 34 8518 1103
spec 8818 51 8819
spec 8812 8519 8820
+ 8519 51
+ 8518 8822
+ 8804 51
+ 8535 8824
= 8825 8544
= 8824 1
+ 2224 8526
+ 7187 298
= 8829 8561
spec 8553 51 8554
spec 8830 2400 8831
+ 2224 8768
+ 7187 8771
= 8834 8546
refl 8833
law 8836
subst 8835 8768 8526 8769 8837
+ 8804 1
+ 7187 8582
= 8839 8840
+ 2781 5
+ 8842 1
= 8843 8549
all 8844
spec 23 2224 1103
spec 8845 2400 8846
spec 8841 51 8847
subst 8827 8833 8828 8838 8848
subst 8827 8828 8808 8832 8849
refl 8823
law 8851
subst 8826 8822 8808 8850 8852
+ 8805 1
+ 8535 8839
= 8854 8855
+ 8813 5
+ 8857 1
= 8858 8814
all 8859
spec 23 8518 1103
spec 8860 8519 8861
spec 8856 51 8862
subst 8807 8823 8809 8853 8863
subst 8807 8809 8521 8821 8864
s 8520
= 1 8806
+ 8520 0
s 8868
+ 8805 0
s 8870
= 8871 193
add0 8520
law 8873
refl 8869
law 8875
subst 8872 8868 8520 8874 8876
addS 8520 0
law 8878
subst 8807 8869 8866 8877 8879
refl 8803
law 8881
subst 8867 8803 8866 8880 8882
= 8514 193
= 8513 1
* 1 2400
+ 8886 5
+ 1 8887
* 17 8888
* 5 7189
+ 8890 17
+ 5 8891
* 112 8892
= 8893 1
* 17 8887
+ 70 8895
* 112 8891
+ 148 8897
= 8898 1
+ 2224 8895
+ 7187 8897
= 8901 8546
= 8897 1
* 17 8886
+ 8904 69
* 112 8890
+ 8906 432
= 8907 1
+ 8518 69
+ 8535 432
= 8910 8544
refl 8909
law 8912
subst 8911 69 2400 8791 8913
+ 1 432
= 8907 8915
= 8906 1
* 17 2400
* 1 8918
* 5 7901
= 8920 59
= 7901 1
* 2400 17
spec 8656 17 8657
* 69 17
= 7907 7701
refl 8925
law 8927
subst 8926 69 2400 8791 8928
= 1 7907
* 432 1
* 112 70
= 8931 8932
spec 7444 5 7445
spec 8933 17 8934
subst 8930 8925 8918 8935 8928
subst 8922 8925 8923 8929 8936
subst 8922 8923 8517 8924 8937
refl 8919
law 8939
subst 8921 8918 8517 8938 8940
* 2224 2400
spec 8634 2400 8635
* 70 2400
* 148 7189
= 8945 7190
refl 8944
law 8947
subst 8946 70 2224 8642 8948
= 1 8945
spec 8617 2400 8647
subst 8950 8944 8904 8951 8948
subst 8917 8944 8942 8949 8952
subst 8917 8942 8919 8943 8953
subst 8917 8919 8518 8941 8954
refl 8905
law 8956
subst 8916 8904 8518 8955 8957
subst 8908 8909 8533 8914 8958
+ 8890 1
* 112 8960
+ 8906 340
= 8961 8962
spec 7411 8886 7412
spec 8963 5 8964
subst 8903 8905 8533 8959 8965
refl 8900
law 8967
subst 8902 8895 8533 8966 8968
+ 1 8897
= 8898 8970
refl 8896
law 8972
subst 8971 70 2224 8642 8973
subst 8899 8900 8539 8969 8974
spec 7411 1 7412
spec 6569 8887 8976
subst 8894 8896 8539 8975 8977
subst 8894 8539 8520 8556 8978
= 8513 340
= 8512 1
+ 8887 1
+ 8891 5
= 8983 1
+ 8886 13
+ 8890 8
+ 5 8960
= 8986 8987
* 17 7212
+ 8989 8
+ 8989 1
+ 5 8991
= 8990 8992
all 8993
spec 34 8886 1103
spec 8994 1 8995
spec 8988 5 8996
+ 8886 8
+ 8890 18
= 8999 8960
refl 8998
law 9001
subst 9000 8 13 6768 9002
+ 8891 1
+ 8890 25
= 9004 9005
+ 8989 5
+ 9007 1
= 9008 8990
all 9009
spec 23 8886 1103
spec 9010 5 9011
spec 9006 1 9012
subst 8984 8998 8985 9003 9013
subst 8984 8985 8888 8997 9014
= 8512 13
= 8511 1
* 5 8527
* 17 8530
= 9019 1
+ 5 8886
spec 5874 8886 5875
* 5 2224
+ 6553 9023
* 17 7187
+ 6556 9025
= 9026 1
+ 5 9023
+ 17 9025
= 9029 25
= 9025 1
* 64 17
spec 7514 17 7515
* 59 17
* 69 112
= 9035 7701
refl 9034
law 9037
subst 9036 59 64 8610 9038
= 1 9035
spec 84 17 8620
subst 9040 9034 9023 9041 9038
subst 9031 9034 9032 9039 9042
subst 9031 9032 8886 9033 9043
refl 9028
law 9045
subst 9030 9023 8886 9044 9046
+ 1 9025
= 9026 9048
refl 9024
law 9050
subst 9049 6553 5 6579 9051
subst 9027 9028 9021 9047 9052
spec 6586 2224 6587
subst 9020 9024 9021 9053 9054
subst 9020 9021 8887 9022 9055
= 8511 70
refl 482
law 9058
subst 9057 481 8527 8761 9059
subst 9017 9018 8887 9056 9060
refl 483
law 9062
subst 9016 482 8887 9061 9063
subst 8981 8982 8888 9015 9064
refl 484
law 9066
subst 8980 483 8888 9065 9067
subst 8885 8889 8520 8979 9068
refl 485
law 9070
subst 8884 484 8520 9069 9071
subst 8515 8866 8803 8883 9072
subst 8515 8803 8521 8865 9073
subst 8515 8521 487 8802 9074
gen 9075
gen 9076
gen 9077
mp 491 8509 9078
intro 9079
* 3057 5
* 3716 1
s 9082
= 9081 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
= 58 255
imp 9091 89
all 9092
spec 4575 193 1103
spec 326 1 1103
mp 326 9094 9095
= 113 127
imp 9097 89
all 9098
imp 9099 89
imp 709 186
imp 4410 9101
spec 1552 17 1553
spec 9102 112 9103
+ 193 5
= 9105 17
spec 500 5 1103
+ 6 17
= 9108 1
+ 51 13
+ 168 5
= 1 9111
= 9111 1
+ 51 17
+ 9114 5
= 9115 1
+ 51 18
= 9117 298
refl 8044
law 9119
subst 9118 8 13 6768 9120
+ 9114 1
+ 51 25
= 9122 9123
spec 8565 5 8566
spec 9124 1 9125
subst 9116 8044 9110 9121 9126
= 9111 13
= 168 1
spec 5874 51 5875
+ 17 51
= 1 9131
= 9131 1
+ 17 0
s 9134
= 9135 193
add0 5
law 9137
refl 1812
law 9139
subst 9136 1811 5 9138 9140
addS 5 0
law 9142
subst 9133 1812 6 9141 9143
refl 1806
law 9145
subst 9132 1806 6 9144 9146
subst 9129 1806 6720 9130 9147
refl 7
law 9149
subst 9128 6 6720 9148 9150
subst 9113 8563 9110 9127 9151
subst 9112 7 9110 9152 9150
+ 298 5
spec 8565 1 8566
spec 8564 5 9155
= 9108 42
refl 9105
law 9158
subst 9157 193 298 1832 9159
subst 9109 9154 9110 9156 9160
subst 9109 9110 7 9153 9161
subst 9109 7 17 1103 9162
mp 9106 9107 9163
intro 9164
mp 502 9104 9165
mp 9100 9166 1103
mp 2653 9096 9167
* 4729 5
s 8432
= 9169 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
* 3057 1
* 3056 3056
* 3056 9179
s 9180
= 9178 9181
imp 9182 89
all 9183
= 298 3056
imp 9185 89
all 9186
imp 9187 89
spec 430 459 1103
= 298 642
imp 9190 89
all 9191
imp 9192 89
imp 331 9193
imp 6070 9194
spec 338 168 1103
spec 9195 255 9196
mp 6066 9197 6101
mp 4622 9198 1103
mp 9188 9189 9199
* 637 764
s 9201
* 9202 5
s 8417
= 9203 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
* 292 17
* 292 4728
* 9212 9213
+ 9214 5
* 4729 9215
= 9216 9170
imp 9217 89
all 9218
imp 9219 89
* 382 5
* 382 3056
* 9221 9222
+ 9223 1
spec 9209 9224 1103
* 3057 9224
* 3716 9223
s 9227
= 9226 9228
spec 9218 9223 1103
= 9216 1
* 3057 9223
+ 9232 9178
* 4729 9214
+ 9234 9169
= 9235 1
+ 9232 9181
* 4728 4728
* 4728 9238
s 9239
+ 9234 9240
= 9241 1
* 592 9223
s 9243
+ 9232 9244
* 3629 9214
s 9246
+ 9234 9247
= 9248 1
+ 3057 592
* 9250 9223
s 9251
+ 4729 3629
* 9253 9214
s 9254
* 1 9214
s 9256
= 9255 9257
= 1 3745
= 3745 1
+ 382 168
* 9261 591
s 9262
+ 292 382
* 9264 598
s 9265
= 9266 1
+ 3056 592
s 9268
= 1 9253
+ 4729 1
+ 4728 1
s 9272
= 9271 9273
spec 11 3056 1103
spec 9274 592 9275
refl 9250
law 9277
subst 9270 9250 9269 9276 9278
= 9266 193
* 9264 1
+ 645 387
= 9281 9282
+ 637 5
* 9284 1
+ 5334 59
= 9285 9286
all 9287
spec 80 382 1103
spec 9288 168 9289
spec 9283 591 9290
refl 9263
law 9292
subst 9280 9262 9268 9291 9293
subst 9267 9269 9250 9279 9294
s 2416
= 3745 9296
+ 382 17
s 9298
= 1 9264
addS 382 17
law 9301
refl 9261
law 9303
subst 9300 9261 9299 9302 9304
= 637 193
+ 292 112
= 1 9307
refl 9298
law 9309
subst 9308 9298 127 1103 9310
refl 292
law 9312
subst 9306 127 9298 9311 9313
subst 6731 9299 9261 9305 9314
refl 3716
law 9316
subst 9297 292 9261 9315 9317
subst 9260 9263 9250 9295 9318
subst 9259 3716 9250 9319 9317
refl 9252
law 9321
subst 9258 9250 3716 9320 9322
+ 9232 9243
s 9324
+ 9234 9246
s 9326
= 9327 193
= 1 9254
* 9253 1
* 4729 1
* 3629 1
+ 9331 9332
= 9330 9333
+ 9202 5
* 9335 1
* 9202 1
+ 9337 59
= 9336 9338
all 9339
spec 80 3057 1103
spec 9340 592 9341
spec 9334 9223 9342
refl 9251
law 9344
subst 9329 9251 9324 9343 9345
refl 9325
law 9347
subst 9328 9324 9251 9346 9348
addS 9232 9243
law 9350
subst 9249 9325 9252 9349 9351
subst 9249 9252 9228 9323 9352
+ 9234 193
= 9241 9354
= 1 9246
= 9246 1
* 168 9221
* 591 9222
* 9358 9359
* 598 9213
* 1 9361
= 9362 9239
* 382 9212
= 1 9364
= 9364 1
* 168 5
* 382 9367
* 382 17
* 292 9369
= 9370 645
refl 9368
law 9372
subst 9371 9367 591 1103 9373
+ 8890 7187
+ 2400 9375
+ 5 9376
= 1 9370
= 9370 1
+ 5 2400
* 7353 9380
* 6702 7194
= 9382 1
+ 9380 9375
+ 7194 1
+ 17 8582
= 9385 9386
spec 6459 2400 6460
spec 9387 9375 9388
* 51 9380
* 112 9380
+ 9390 9391
* 51 7194
* 127 7194
+ 9393 9394
= 9395 1
+ 9380 9391
+ 7194 9394
= 9398 9385
= 9394 1
+ 7187 8890
+ 1 2781
= 8550 9402
spec 15 7187 1103
spec 9403 8890 9404
* 112 2400
+ 148 9406
* 127 7189
+ 146 9408
= 9409 1
+ 7187 9406
+ 2781 9408
= 9412 8550
= 9408 1
* 5 432
* 17 7182
= 9416 70
refl 9415
law 9418
subst 9417 432 7189 7606 9419
* 7187 17
* 2781 1
* 17 976
= 9422 9423
spec 8618 112 8619
spec 9424 17 9425
* 148 17
* 146 112
= 9428 7701
refl 9427
law 9430
subst 9429 148 7187 7942 9431
= 1 9428
* 146 1
* 127 70
= 9434 9435
spec 7917 5 7918
spec 9436 17 9437
subst 9433 9427 9406 9438 9431
subst 9414 9427 9421 9432 9439
subst 9414 9421 9415 9426 9440
subst 9414 9415 8890 9420 9441
refl 9411
law 9443
subst 9413 9406 8890 9442 9444
+ 1 9408
= 9409 9446
refl 9407
law 9448
subst 9447 148 7187 7942 9449
subst 9410 9411 9401 9445 9450
* 127 25
+ 146 976
= 9452 9453
* 255 8
+ 1875 1297
= 9455 9456
all 9457
spec 74 112 1103
spec 9458 5 9459
spec 9454 2400 9460
subst 9400 9407 9401 9451 9461
subst 9400 9401 9375 9405 9462
refl 9397
law 9464
subst 9399 9391 9375 9463 9465
+ 1 9394
= 9395 9467
= 9393 1
* 51 2400
+ 221 9470
+ 1780 7988
= 9472 1
+ 5 9470
+ 17 7988
= 9475 25
spec 56 2400 1103
refl 9474
law 9478
subst 9476 9470 2400 9477 9479
+ 1 7988
= 9472 9481
refl 9471
law 9483
subst 9482 221 5 8002 9484
subst 9473 9474 9380 9480 9485
spec 8009 2400 8015
subst 9469 9471 9380 9486 9487
refl 9392
law 9489
subst 9468 9390 9380 9488 9490
subst 9396 9397 9384 9466 9491
spec 8110 9380 8111
subst 9383 9392 9384 9492 9493
subst 9383 9384 9377 9389 9494
* 7353 9367
* 6702 9369
= 9497 8108
= 9369 1
* 9114 5
* 7353 17
= 9501 1
+ 221 69
+ 1780 432
= 9504 1
+ 5 69
+ 17 432
= 9507 25
refl 9506
law 9509
subst 9508 69 2400 8791 9510
= 9504 8915
refl 9503
law 9513
subst 9512 221 5 8002 9514
subst 9505 9506 9380 9511 9515
= 8089 8092
spec 6724 17 6725
spec 9517 5 9518
subst 9502 9503 9380 9516 9519
= 9369 2224
= 382 1
spec 4213 51 4214
= 1 7560
= 7560 1
= 7565 193
add0 17
law 9527
refl 9135
law 9529
subst 9526 9134 17 9528 9530
addS 17 0
law 9532
subst 9525 9135 168 9531 9533
refl 9131
law 9535
subst 9524 9131 168 9534 9536
subst 9522 9131 9114 9523 9537
refl 9367
law 9539
subst 9521 168 9114 9538 9540
subst 9499 9500 9380 9520 9541
refl 9496
law 9543
subst 9498 9367 9380 9542 9544
* 1 9369
= 9370 9546
subst 9547 382 7353 7578 9373
subst 9379 9496 9381 9545 9548
subst 9379 9381 9377 9495 9549
subst 9378 9368 9377 9550 9373
+ 5 7187
* 9114 9552
+ 17 2781
* 7353 9554
= 9555 1
+ 2400 8890
+ 9552 9557
+ 7189 8989
+ 9554 9559
= 9560 1
+ 7187 9557
+ 5 9562
+ 2781 9559
+ 17 9564
= 9565 25
= 9564 1
+ 2400 9401
+ 2781 8989
+ 7189 9569
= 9570 8582
refl 9568
law 9572
subst 9571 9401 9375 9405 9573
+ 2781 8582
+ 7189 8550
= 9575 9576
+ 871 8
+ 871 1
+ 5 9579
= 9578 9580
all 9581
spec 34 7187 1103
spec 9582 2400 9583
spec 9577 8890 9584
subst 9567 9568 9376 9574 9585
refl 9563
law 9587
subst 9566 9562 9376 9586 9588
+ 9554 1
+ 17 8550
= 9590 9591
spec 6459 7187 6460
spec 9592 9557 9593
subst 9561 9563 9377 9589 9594
* 51 9552
* 17 9552
+ 9596 9597
* 51 9554
* 112 9554
+ 9599 9600
= 9601 1
+ 9552 9597
+ 9554 9600
= 9604 9590
= 9600 1
+ 69 9025
* 112 2781
+ 432 9608
= 9609 1
+ 2400 9025
+ 7189 9608
= 9612 8582
= 9608 1
* 2400 112
spec 8656 112 8657
* 432 127
= 9617 7054
refl 9035
law 9619
subst 9618 69 2400 8791 9620
= 1 9617
spec 8933 112 8934
subst 9622 9035 9025 9623 9620
subst 9614 9035 9615 9621 9624
subst 9614 9615 8890 9616 9625
refl 9611
law 9627
subst 9613 9025 8890 9626 9628
+ 1 9608
= 9609 9630
refl 9607
law 9632
subst 9631 69 2400 8791 9633
subst 9610 9611 9557 9629 9634
* 112 25
+ 432 340
= 9636 9637
spec 7411 5 7412
spec 9638 7187 9639
subst 9606 9607 9557 9635 9640
refl 9603
law 9642
subst 9605 9597 9557 9641 9643
+ 1 9600
= 9601 9645
= 9599 1
+ 221 8693
* 51 2781
+ 1780 9649
= 9650 1
+ 5 8693
+ 17 9649
= 9653 25
spec 56 7187 1103
refl 9652
law 9656
subst 9654 8693 7187 9655 9657
+ 1 9649
= 9650 9659
refl 9648
law 9661
subst 9660 221 5 8002 9662
subst 9651 9652 9552 9658 9663
spec 8009 7187 8015
subst 9647 9648 9552 9664 9665
refl 9598
law 9667
subst 9646 9596 9552 9666 9668
subst 9602 9603 9558 9644 9669
spec 9517 9552 9518
subst 9556 9598 9558 9670 9671
subst 9556 9558 9377 9595 9672
* 9114 9221
* 7353 9212
= 9675 8089
= 9212 1
* 7353 5
* 6702 17
= 9679 1
+ 221 148
+ 1780 146
= 9682 1
+ 5 148
+ 17 146
= 9685 25
refl 9684
law 9687
subst 9686 148 7187 7942 9688
+ 1 146
= 9682 9690
refl 9681
law 9692
subst 9691 221 5 8002 9693
subst 9683 9684 9552 9689 9694
spec 8110 5 8111
subst 9680 9681 9552 9695 9696
= 9212 2224
refl 9221
law 9699
subst 9698 382 7353 7578 9700
subst 9677 9678 9552 9697 9701
refl 9674
law 9703
subst 9676 9221 9552 9702 9704
* 1 9212
= 9364 9706
refl 9358
law 9708
subst 9707 168 9114 9538 9709
subst 9366 9674 9553 9705 9710
subst 9366 9553 9377 9673 9711
subst 9366 9377 9368 9551 9712
subst 9366 9368 3056 9374 9713
subst 9365 9358 3056 9714 9709
* 4728 1
= 9716 9239
= 1 9361
= 9361 1
* 591 382
* 9720 3056
* 598 292
* 9722 4728
* 1 4728
= 9723 9724
spec 2417 382 2418
refl 9721
law 9727
subst 9725 9720 3056 9726 9728
= 1 9723
* 9722 1
* 598 645
= 9731 9732
spec 2445 382 2446
spec 9733 3056 9734
subst 9730 9721 9359 9735 9728
subst 9719 9721 9179 9729 9736
refl 9359
law 9738
subst 9718 9359 9179 9737 9739
refl 9180
law 9741
subst 9717 9179 9359 9740 9742
subst 9363 3056 9358 9715 9743
* 9212 1
* 3629 9745
* 9364 1746
= 9746 9747
* 3675 59
* 642 2031
= 9749 9750
all 9751
* 5330 59
* 937 70
= 9753 9754
all 9755
all 9756
spec 438 168 1103
spec 9757 591 9758
spec 9752 9221 9759
spec 9748 9222 9760
subst 9357 9360 9180 9744 9761
refl 9243
law 9763
subst 9356 9243 9180 9762 9764
refl 9237
law 9766
subst 9355 9180 9243 9765 9767
subst 9242 9245 9228 9353 9768
+ 9234 1
= 9235 9770
refl 9233
law 9772
subst 9771 9178 9181 1103 9773
subst 9236 9237 9228 9769 9774
+ 9214 1
* 4729 9776
+ 9234 9331
= 9777 9778
* 9202 8
+ 9203 9337
= 9780 9781
all 9782
spec 74 3057 1103
spec 9783 9223 9784
spec 9779 1 9785
subst 9231 9233 9228 9775 9786
mp 9229 9230 9787
intro 9788
mp 9220 9225 9789
intro 9790
mp 9211 1103 9791
intro 9792
gen 9793
mp 9184 9200 9794
intro 9795
dne 9796
mp 9177 1103 9797
intro 9798
gen 9799
mp 9093 9168 9800
intro 9801
dne 9802
mp 9090 1103 9803
intro 9804
gen 9805
mp 318 1103 9806
intro 9807
dne 9808
intro 9809
intro 9810
intro 9811
intro 9812
gen 9813
gen 9814
gen 9815
gen 9816
mp 480 9080 9817
intro 9818
* 7182 69
= 9820 1
* 112 83
* 112 69
* 127 9823
= 9824 1
* 112 7513
* 146 148
= 1 9827
spec 9436 70 9437
refl 434
law 9830
subst 9828 434 9826 9829 9831
= 9824 976
= 9823 1
* 17 148
= 1 9835
= 9835 1
= 9835 70
refl 7513
law 9839
subst 9838 70 2224 8642 9840
subst 9837 9023 8886 9044 9841
subst 9836 7513 8886 9842 9840
* 17 64
= 9406 1
* 1 69
= 9415 59
refl 9846
law 9848
subst 9847 69 2400 8791 9849
* 2224 5
spec 8634 5 8635
* 70 5
= 9427 2224
refl 9853
law 9855
subst 9854 70 2224 8642 9856
= 1 9427
spec 8617 5 8647
subst 9858 9853 9844 9859 9856
subst 9845 9853 9851 9857 9860
subst 9845 9851 9846 9852 9861
subst 9845 9846 8886 9850 9862
= 9823 340
refl 83
law 9865
subst 9864 59 64 8610 9866
subst 9834 9844 8886 9863 9867
subst 9834 8886 7513 9843 9868
refl 9822
law 9870
subst 9833 83 7513 9869 9871
subst 9825 9826 434 9832 9872
spec 7916 59 7919
subst 9821 9822 434 9873 9874
gen 9875
gen 9876
gen 9877
gen 9878
mp 439 9819 9879
intro 9880
spec 421 1 1103
mp 331 9882 1103
* 168 1
* 17 8516
s 9885
= 9884 9886
imp 9887 89
all 9888
imp 9889 89
s 59
* 6 9891
= 9892 425
spec 9888 9891 1103
s 64
* 193 9895
* 1 1
* 1 9897
s 9898
= 9896 9899
subst 1019 5 193 1103 3318
* 6 5
s 9902
* 3301 9903
= 9904 1
+ 9897 9898
+ 9897 9906
+ 9897 9907
+ 1 9908
+ 1 9909
+ 1 9910
+ 51 9911
+ 51 9912
* 193 193
* 193 9914
s 9915
* 6 6
* 6 9917
s 9918
= 1 9919
= 9919 1
+ 9912 51
+ 423 424
+ 423 9923
+ 423 9924
+ 5 9925
+ 5 9926
+ 5 9927
+ 51 9928
+ 9929 51
= 9930 1
+ 9911 51
+ 51 9932
+ 9928 51
+ 51 9934
= 9935 298
= 9934 1
+ 51 9910
+ 1 9938
spec 8045 9910 8047
+ 9910 51
+ 1 9941
+ 9927 51
+ 5 9943
= 9944 8
= 9943 1
+ 51 9909
+ 1 9947
spec 8045 9909 8047
+ 9909 51
+ 1 9950
+ 9926 51
+ 5 9952
= 9953 8
= 9952 1
+ 51 9908
+ 1 9956
spec 8045 9908 8047
+ 9908 51
+ 1 9959
+ 9925 51
+ 5 9961
= 9962 8
= 9961 1
+ 51 9907
+ 9897 9965
+ 423 298
+ 423 1
+ 51 9968
= 9967 9969
+ 8516 8
+ 8516 1
+ 5 9972
= 9971 9973
all 9974
spec 34 9897 1103
spec 9975 51 9976
spec 9970 9907 9977
+ 9907 51
+ 9897 9979
+ 9924 51
+ 423 9981
= 9982 9968
= 9981 1
+ 51 9906
+ 9897 9985
spec 9970 9906 9977
+ 9906 51
+ 9897 9988
+ 9923 51
+ 423 9990
= 9991 9968
= 9990 1
+ 51 9898
+ 9897 9994
spec 9970 9898 9977
+ 9898 51
+ 9897 9997
+ 424 51
+ 423 9999
= 10000 9968
+ 424 1
+ 1 424
= 10002 10003
spec 15 9898 1103
spec 10004 51 10005
refl 9998
law 10007
subst 10001 9997 9994 10006 10008
+ 9923 1
+ 423 10002
= 10010 10011
+ 8516 5
+ 10013 1
= 10014 9971
all 10015
spec 23 9897 1103
spec 10016 9898 10017
spec 10012 51 10018
subst 9993 9998 9995 10009 10019
subst 9993 9995 9985 9996 10020
refl 9989
law 10022
subst 9992 9988 9985 10021 10023
+ 9924 1
+ 423 10010
= 10025 10026
spec 10016 9906 10017
spec 10027 51 10028
subst 9984 9989 9986 10024 10029
subst 9984 9986 9965 9987 10030
refl 9980
law 10032
subst 9983 9979 9965 10031 10033
+ 9925 1
+ 423 10025
= 10035 10036
spec 10016 9907 10017
spec 10037 51 10038
subst 9964 9980 9966 10034 10039
subst 9964 9966 9956 9978 10040
refl 9960
law 10042
subst 9963 9959 9956 10041 10043
+ 9926 1
+ 5 10035
= 10045 10046
spec 22 9908 6502
spec 10047 51 10048
subst 9955 9960 9957 10044 10049
subst 9955 9957 9947 9958 10050
refl 9951
law 10052
subst 9954 9950 9947 10051 10053
+ 9927 1
+ 5 10045
= 10055 10056
spec 22 9909 6502
spec 10057 51 10058
subst 9946 9951 9948 10054 10059
subst 9946 9948 9938 9949 10060
refl 9942
law 10062
subst 9945 9941 9938 10061 10063
+ 9928 1
+ 5 10055
= 10065 10066
spec 22 9910 6502
spec 10067 51 10068
subst 9937 9942 9939 10064 10069
subst 9937 9939 9912 9940 10070
refl 9933
law 10072
subst 9936 9932 9912 10071 10073
+ 9929 1
+ 51 10065
= 10075 10076
spec 8565 9911 8566
spec 10077 51 10078
subst 9931 9933 9913 10074 10079
s 9912
= 1 9930
+ 9912 0
s 10083
+ 9929 0
s 10085
= 10086 193
add0 9912
law 10088
refl 10084
law 10090
subst 10087 10083 9912 10089 10091
addS 9912 0
law 10093
subst 9931 10084 10081 10092 10094
refl 9922
law 10096
subst 10082 9922 10081 10095 10097
= 9919 193
= 9918 1
+ 1 9897
+ 1 10101
+ 51 10102
* 298 10103
+ 5 423
+ 5 10105
+ 51 10106
* 6720 10107
= 10108 1
+ 1 9907
+ 10103 10110
+ 5 9924
+ 10107 10112
= 10113 1
+ 10102 10110
+ 51 10115
+ 10106 10112
+ 51 10117
= 10118 298
= 10117 1
+ 10101 10110
+ 1 10121
+ 10105 10112
+ 5 10123
= 10124 8
= 10123 1
+ 9897 10110
+ 1 10127
+ 423 10112
+ 5 10129
= 10130 8
+ 423 8
+ 5 9968
= 10132 10133
spec 9975 1 9976
spec 10134 9907 10135
refl 10128
law 10137
subst 10131 10127 9909 10136 10138
+ 10105 1
= 10140 10133
spec 22 9897 6502
spec 10141 10110 10142
subst 10126 10128 9910 10139 10143
refl 10122
law 10145
subst 10125 10121 9910 10144 10146
+ 10106 1
+ 5 10140
= 10148 10149
spec 22 10101 6502
spec 10150 10110 10151
subst 10120 10122 9911 10147 10152
refl 10116
law 10154
subst 10119 10115 9911 10153 10155
+ 10107 1
+ 51 10148
= 10157 10158
spec 8565 10102 8566
spec 10159 10110 10160
subst 10114 10116 9912 10156 10161
* 51 10103
* 1 10103
+ 10163 10164
* 51 10107
* 5 10107
+ 10166 10167
= 10168 1
+ 10103 10164
+ 10107 10167
= 10171 10157
= 10167 1
* 1 10102
+ 52 10174
* 5 10106
+ 6553 10176
= 10177 1
+ 1 10174
+ 5 10176
= 10180 8
= 10176 1
* 1 10101
+ 9897 10183
* 5 10105
+ 423 10185
= 10186 9968
* 5 8
+ 423 59
= 10188 10189
spec 73 1 6607
spec 10190 9897 10191
refl 10184
law 10193
subst 10187 10183 9906 10192 10194
spec 10190 10101 10191
subst 10182 10184 9907 10195 10196
refl 10179
law 10198
subst 10181 10174 9907 10197 10199
+ 1 10176
= 10177 10201
refl 10175
law 10203
subst 10202 52 1 6615 10204
subst 10178 10179 10110 10200 10205
spec 6622 10102 6623
subst 10173 10175 10110 10206 10207
refl 10170
law 10209
subst 10172 10164 10110 10208 10210
+ 1 10167
= 10168 10212
= 10166 1
* 51 10102
+ 8690 10215
* 51 10106
+ 8690 10217
= 10218 1
+ 51 10215
+ 51 10217
= 10221 298
= 10217 1
* 51 10101
+ 55 10224
* 51 10105
+ 221 10226
= 10227 1
+ 1 10224
+ 5 10226
= 10230 8
= 10226 1
* 51 9897
+ 55 10233
* 51 423
+ 221 10235
= 10236 1
+ 1 10233
+ 5 10235
= 10239 8
spec 56 9897 1103
refl 10238
law 10242
subst 10240 10233 9897 10241 10243
+ 1 10235
= 10236 10245
refl 10234
law 10247
subst 10246 55 1 1659 10248
subst 10237 10238 10101 10244 10249
spec 8013 1 8014
spec 8012 9897 10251
subst 10232 10234 10101 10250 10252
refl 10229
law 10254
subst 10231 10224 10101 10253 10255
+ 1 10226
= 10227 10257
refl 10225
law 10259
subst 10258 55 1 1659 10260
subst 10228 10229 10102 10256 10261
spec 8012 10101 10251
subst 10223 10225 10102 10262 10263
refl 10220
law 10265
subst 10222 10215 10102 10264 10266
+ 1 10217
= 10218 10268
refl 10216
law 10270
subst 10269 8690 51 8705 10271
subst 10219 10220 10103 10267 10272
spec 8712 10102 8713
subst 10214 10216 10103 10273 10274
refl 10165
law 10276
subst 10213 10163 10103 10275 10277
subst 10169 10170 10111 10211 10278
spec 6724 1 6725
spec 6723 10103 10280
subst 10109 10165 10111 10279 10281
subst 10109 10111 9912 10162 10282
* 298 9914
* 6720 9917
= 10285 6721
= 9917 1
* 298 298
* 6720 6720
= 10289 1
+ 298 10101
spec 8564 10101 9155
* 1 298
+ 8710 10293
* 51 6720
* 5 6720
+ 10295 10296
= 10297 1
+ 298 10293
+ 6720 10296
= 10300 8563
= 10296 1
+ 52 9897
+ 6553 423
+ 1 423
= 10304 10305
refl 10303
law 10307
subst 10306 52 1 6615 10308
spec 6622 1 6623
subst 10302 10303 10101 10309 10310
refl 10299
law 10312
subst 10301 10293 10101 10311 10313
+ 1 10296
= 10297 10315
= 10295 1
+ 8690 221
= 10318 1
+ 51 55
+ 51 221
= 10321 298
refl 10320
law 10323
subst 10322 55 1 1659 10324
+ 1 221
= 10318 10326
refl 8711
law 10328
subst 10327 8690 51 8705 10329
subst 10319 10320 298 10325 10330
spec 8712 1 8713
subst 10317 8711 298 10331 10332
refl 10294
law 10334
subst 10316 8710 298 10333 10335
subst 10298 10299 10291 10314 10336
spec 6723 298 10280
subst 10290 10294 10291 10337 10338
subst 10290 10291 10103 10292 10339
* 298 193
* 6720 6
= 10342 6721
refl 10341
law 10344
subst 10343 193 298 1832 10345
* 1 6
= 9917 10347
refl 9914
law 10349
subst 10348 193 298 1832 10350
subst 10287 10341 10288 10346 10351
subst 10287 10288 10103 10340 10352
refl 10284
law 10354
subst 10286 9914 10103 10353 10355
* 1 9917
= 9918 10357
refl 9915
law 10359
subst 10358 193 298 1832 10360
subst 10100 10284 10104 10356 10361
subst 10100 10104 9912 10283 10362
refl 9916
law 10364
subst 10099 9915 9912 10363 10365
subst 9921 10081 9922 10098 10366
subst 9921 9922 9913 10080 10367
subst 9920 9916 9913 10368 10365
+ 51 298
+ 51 10101
* 10370 10371
+ 51 6720
+ 51 10105
* 10373 10374
= 10375 1
+ 1 10110
+ 51 10377
+ 10371 10378
+ 5 10112
+ 51 10380
+ 10374 10381
= 10382 1
+ 10101 10378
+ 51 10384
+ 10105 10381
+ 51 10386
= 10387 298
= 10386 1
+ 9897 10378
+ 1 10390
+ 423 10381
+ 5 10392
= 10393 8
= 10392 1
+ 9897 10377
+ 51 10396
+ 423 10380
+ 51 10398
= 10399 298
= 10398 1
spec 10134 10110 10135
subst 10401 10128 9910 10139 10402
refl 10397
law 10404
subst 10400 10396 9910 10403 10405
spec 9970 10377 9977
subst 10395 10397 9938 10406 10407
refl 10391
law 10409
subst 10394 10390 9938 10408 10410
spec 10141 10378 10142
subst 10389 10391 9939 10411 10412
subst 10389 9939 9912 9940 10413
refl 10385
law 10415
subst 10388 10384 9912 10414 10416
+ 10374 1
+ 51 10140
= 10418 10419
spec 8565 10101 8566
spec 10420 10378 10421
subst 10383 10385 9913 10417 10422
* 51 10371
* 298 10371
+ 10424 10425
* 51 10374
* 6720 10374
+ 10427 10428
= 10429 1
+ 10371 10425
+ 10374 10428
= 10432 10418
= 10428 1
+ 1 9906
+ 10371 10435
+ 5 9923
+ 10374 10437
= 10438 1
+ 10101 10435
+ 51 10440
+ 10105 10437
+ 51 10442
= 10443 298
= 10442 1
+ 9897 10435
+ 1 10446
+ 423 10437
+ 5 10448
= 10449 8
spec 10134 9906 10135
refl 10447
law 10452
subst 10450 10446 10110 10451 10453
spec 10141 10435 10142
subst 10445 10447 10377 10454 10455
refl 10441
law 10457
subst 10444 10440 10377 10456 10458
spec 10420 10435 10421
subst 10439 10441 10378 10459 10460
* 1 10371
+ 10424 10462
* 5 10374
+ 10427 10464
= 10465 1
+ 10371 10462
+ 10374 10464
= 10468 10418
= 10464 1
+ 52 10183
+ 6553 10185
= 10472 1
+ 1 10183
+ 5 10185
= 10475 8
refl 10474
law 10477
subst 10476 10183 9906 10192 10478
+ 1 10185
= 10472 10480
refl 10471
law 10482
subst 10481 52 1 6615 10483
subst 10473 10474 10435 10479 10484
spec 6622 10101 6623
subst 10470 10471 10435 10485 10486
refl 10467
law 10488
subst 10469 10462 10435 10487 10489
+ 1 10464
= 10465 10491
= 10427 1
+ 8690 10224
+ 8690 10226
= 10495 1
+ 51 10224
+ 51 10226
= 10498 298
refl 10497
law 10500
subst 10499 10224 10101 10253 10501
= 10495 10257
refl 10494
law 10504
subst 10503 8690 51 8705 10505
subst 10496 10497 10371 10502 10506
spec 8712 10101 8713
subst 10493 10494 10371 10507 10508
refl 10463
law 10510
subst 10492 10424 10371 10509 10511
subst 10466 10467 10436 10490 10512
spec 6723 10371 10280
subst 10434 10463 10436 10513 10514
subst 10434 10436 10378 10461 10515
refl 10431
law 10517
subst 10433 10425 10378 10516 10518
+ 1 10428
= 10429 10520
refl 10426
law 10522
subst 10521 10424 10371 10509 10523
subst 10430 10431 10379 10519 10524
* 10373 1
+ 55 6721
= 10526 10527
spec 6724 298 6725
spec 10528 10371 10529
subst 10376 10426 10379 10525 10530
subst 10376 10379 9913 10423 10531
* 193 1
s 10533
* 10370 10534
* 10373 9903
= 10536 10526
= 9903 1
+ 10101 51
+ 10105 51
= 10540 1
+ 51 9897
+ 1 10542
spec 8045 9897 8047
+ 9897 51
+ 1 10545
+ 423 51
+ 5 10547
= 10548 8
= 9968 10305
spec 15 9897 1103
spec 10550 51 10551
refl 10546
law 10553
subst 10549 10545 10542 10552 10554
spec 10141 51 10142
subst 10541 10546 10543 10555 10556
subst 10541 10543 10371 10544 10557
s 10101
= 1 10540
+ 10101 0
s 10561
+ 10105 0
s 10563
= 10564 193
add0 10101
law 10566
refl 10562
law 10568
subst 10565 10561 10101 10567 10569
addS 10101 0
law 10571
subst 10541 10562 10559 10570 10572
refl 10539
law 10574
subst 10560 10539 10559 10573 10575
= 9903 193
= 9902 1
* 298 1
* 6720 5
= 10580 1
+ 55 9897
+ 221 423
= 10583 10305
refl 10582
law 10585
subst 10584 55 1 1659 10586
spec 6723 1 10280
subst 10581 10582 10101 10587 10588
= 9902 64
refl 10533
law 10591
subst 10590 193 298 1832 10592
subst 10578 10579 10101 10589 10593
refl 10534
law 10595
subst 10577 10533 10101 10594 10596
subst 10538 10559 10539 10576 10597
subst 10538 10539 10371 10558 10598
refl 10535
law 10600
subst 10537 10534 10371 10599 10601
* 1 9903
= 9904 10603
s 193
= 3301 1
+ 298 51
+ 6720 51
= 10608 1
+ 51 1803
+ 51 1806
= 10611 298
refl 10610
law 10613
subst 10612 1803 298 1805 10614
spec 8564 51 9155
subst 10609 10610 10370 10615 10616
s 298
= 1 10608
+ 298 0
s 10620
+ 6720 0
s 10622
= 10623 193
add0 298
law 10625
refl 10621
law 10627
subst 10624 10620 298 10626 10628
addS 298 0
law 10630
subst 10609 10621 10618 10629 10631
refl 10607
law 10633
subst 10619 10607 10618 10632 10634
= 3301 193
refl 10605
law 10637
subst 10636 193 298 1832 10638
subst 10606 10618 10607 10635 10639
subst 10606 10607 10370 10617 10640
* 10605 10534
refl 10642
law 10643
subst 10604 10605 10370 10641 10644
subst 9905 10535 10372 10602 10645
subst 9905 10372 9913 10532 10646
subst 9905 9913 9916 10369 10647
subst 9900 193 5 9901 10648
mp 9893 9894 10649
intro 10650
mp 9890 1103 10651
intro 10652
gen 10653
mp 196 9883 10654
intro 10655
dne 10656
intro 10657
gen 10658
mp 431 9881 10659
intro 10660
spec 198 1 1103
imp 331 1921
spec 189 0 1103
spec 10663 1 10664
mp 331 10665 1103
mp 1920 10666 1931
intro 10667
mp 192 10662 10668
intro 10669
gen 10670
mp 422 10661 10671
intro 10672
imp 409 89
all 10674
= 5123 17
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 690 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
* 193 5
spec 399 10686 1103
spec 10685 17 10687
imp 698 89
all 10689
imp 10690 89
spec 10689 1 1103
imp 5130 698
* 460 1
+ 10694 5
= 10695 591
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 2746 10700
imp 10701 89
imp 10702 2755
all 10703
= 402 598
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 245 10709
imp 10710 89
= 598 247
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 245 10716
imp 10717 89
imp 10711 10718
all 10719
all 10720
spec 413 112 1103
spec 10721 17 10722
spec 10704 5 10723
spec 10693 1 10724
mp 409 10725 1103
mp 254 10692 10726
intro 10727
mp 10691 1103 10728
intro 10729
gen 10730
mp 10675 10688 10731
intro 10732
dne 10733
gen 10734
gen 10735
gen 10736
mp 420 10673 10737
intro 10738
mp 408 1103 5269
intro 10740
dne 10741
mp 245 1103 10742
mp 406 1103 1103
intro 10744
intro 10745
mp 408 1103 10746
intro 10747
dne 10748
spec 543 1 1103
= 1 5282
subst 10751 402 127 1103 5293
subst 2463 402 247 5294 10752
mp 248 10750 10753
intro 10754
mp 545 1103 10755
intro 10756
gen 10757
mp 405 10749 10758
intro 10759
dne 10760
mp 251 10743 10761
intro 10762
intro 10763
gen 10764
gen 10765
gen 10766
gen 10767
mp 414 10739 10768
intro 10769
= 388 168
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 386 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 398 10780
all 10781
+ 9884 5
= 10783 0
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 1497 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
ind 398
+ 58 0
= 10795 0
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 326 10800
imp 10801 89
spec 10791 0 1103
mp 326 1103 9095
* 193 0
+ 10805 0
= 10806 0
spec 10797 0 1103
* 6 0
+ 10809 0
= 10810 1
mul0 193
law 10812
add0 10805
law 10814
subst 10811 10805 0 10813 10815
mp 10807 10808 10816
intro 10817
mp 10799 10804 10818
intro 10819
mp 10802 10803 10820
intro 10821
mp 10793 10794 10822
+ 645 5
= 10824 382
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 8188 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
mp 392 1103 1103
intro 10835
intro 10836
mp 394 1103 10837
intro 10838
dne 10839
+ 5334 5
= 10841 292
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 8279 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
= 6 382
imp 10852 89
= 2994 292
imp 10854 89
all 10855
imp 10856 89
+ 645 168
= 10858 382
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10857 10863
imp 10864 89
spec 10849 6 1103
imp 9129 89
= 3000 5
imp 10868 89
all 10869
imp 10870 89
imp 10867 10871
imp 1549 10872
spec 210 6 1103
spec 10873 382 10874
mp 4431 10875 1103
mp 10853 10876 1103
mp 10857 1103 10877
+ 387 6
= 10879 168
spec 10860 1 1103
+ 642 168
= 10882 1
s 388
s 5316
= 10885 193
refl 10884
law 10887
subst 10886 388 17 1103 10888
addS 387 5
law 10890
subst 10883 10884 168 10889 10891
mp 10880 10881 10892
intro 10893
mp 10862 10878 10894
intro 10895
mp 10865 10866 10896
intro 10897
mp 10851 1103 10898
intro 10899
+ 645 0
= 10901 382
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 6070 10906
imp 10907 89
spec 10849 0 1103
spec 326 112 1103
mp 6070 1103 10910
* 382 193
+ 10912 0
= 10913 168
spec 10903 193 1103
+ 5763 0
= 10916 1
+ 387 382
= 5604 1
+ 64 1
+ 64 168
= 10920 10921
= 1 292
= 1 168
refl 6
law 10925
subst 10924 6 382 1103 10926
refl 382
law 10928
subst 10923 382 6 10927 10929
+ 58 6
refl 10931
law 10932
subst 10922 6 382 10930 10933
subst 10919 10879 168 10892 10934
mulS 382 1
law 10936
add0 10912
law 10938
subst 10917 10912 10918 10937 10939
subst 10917 10918 168 10935 10940
mp 10914 10915 10941
intro 10942
mp 10905 10911 10943
intro 10944
mp 10908 10909 10945
intro 10946
mp 10851 1103 10947
intro 10948
mp 10853 10900 10949
intro 10950
dne 10951
mp 10851 1103 10952
intro 10953
gen 10954
mp 391 10840 10955
intro 10956
dne 10957
intro 10958
mp 394 1103 5493
intro 10960
dne 10961
mp 386 10959 10962
mp 10834 1103 10963
intro 10964
gen 10965
mp 397 1103 10966
intro 10967
dne 10968
intro 10969
gen 10970
mp 10782 10823 10971
gen 10972
mp 400 10770 10973
intro 10974
= 8 382
imp 10976 89
all 10977
imp 10978 89
imp 10979 367
imp 331 10980
all 10981
imp 10982 371
imp 10983 89
imp 10984 89
imp 331 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 379 10990
all 10991
= 8 0
imp 10993 89
all 10994
imp 10995 89
imp 10996 367
imp 331 10997
all 10998
imp 10999 200
imp 11000 89
imp 11001 89
imp 331 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
ind 379
= 59 168
imp 11009 89
all 11010
imp 11011 89
imp 10996 11012
imp 331 11013
all 11014
imp 102 89
imp 11015 11016
imp 11017 89
imp 11018 89
imp 326 11019
imp 11020 89
spec 11005 193 1103
= 298 0
imp 11023 89
all 11024
imp 11025 89
spec 181 0 1103
imp 108 331
imp 302 11028
all 11029
spec 125 51 1103
spec 11030 1 11031
spec 11029 0 11032
mp 331 11033 1103
mp 10996 11034 1103
mp 11026 11027 11035
intro 11036
dne 11037
intro 11038
intro 11039
gen 11040
mp 11015 1103 11041
mp 102 11042 5105
intro 11043
mp 11018 10804 11044
intro 11045
mp 11021 11022 11046
intro 11047
mp 11007 11008 11048
= 8 292
imp 11050 89
all 11051
imp 11052 89
imp 11053 367
imp 331 11054
all 11055
imp 709 89
imp 11056 11057
imp 11058 89
imp 11059 89
imp 331 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
* 5 168
= 298 11066
imp 11067 89
all 11068
imp 11069 89
* 17 382
= 59 11071
imp 11072 89
all 11073
imp 11074 89
imp 10979 11075
imp 331 11076
all 11077
= 113 11066
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11078 11083
imp 11084 89
imp 11085 89
imp 11070 11086
imp 11087 89
spec 11063 10347 1103
= 298 168
imp 11090 89
all 11091
imp 11092 89
spec 338 1 1103
spec 337 6 11094
mp 331 11095 1103
spec 326 5 1103
mp 11093 11096 11097
mp 11070 1103 11098
imp 10924 89
= 70 112
imp 11101 89
all 11102
imp 11103 89
= 70 148
imp 11105 89
all 11106
imp 11107 89
imp 11104 11108
spec 351 1 1103
spec 350 5 11110
spec 11109 168 11111
imp 447 495
imp 331 11113
spec 11114 1 1103
mp 331 11115 1103
spec 216 17 8398
spec 209 168 8396
mp 10979 11118 1103
mp 11100 11119 1103
mp 386 11117 11120
mp 363 11116 11121
mp 367 11112 11122
mp 11075 1103 11123
intro 11124
= 64 11066
spec 11073 5 1103
= 2224 11071
subst 1007 1 168 1103 1930
* 1 382
= 387 11130
spec 66 168 1103
spec 11131 5 11132
subst 11128 168 1 11129 11133
mp 11126 11127 11134
intro 11135
mp 11075 1103 11136
intro 11137
mp 11100 11125 11138
intro 11139
dne 11140
intro 11141
intro 11142
gen 11143
mp 11078 1103 11144
= 8 11066
imp 11146 89
all 11147
imp 11148 89
spec 4205 1 4206
spec 6011 10347 11150
mp 121 11151 1103
spec 358 1 1103
spec 357 6 11153
mp 11093 11154 11097
mp 11149 11152 11155
mp 11082 11145 11156
intro 11157
mp 11085 11099 11158
intro 11159
mp 11088 11089 11160
intro 11161
intro 11162
mp 121 1103 1103
intro 11164
intro 11165
mp 372 1103 11166
intro 11167
dne 11168
mp 121 11163 11169
intro 11170
mp 370 1103 1103
intro 11172
intro 11173
mp 372 1103 11174
intro 11175
dne 11176
mp 370 11171 11177
intro 11178
mp 373 1103 1103
intro 11180
intro 11181
mp 375 1103 11182
intro 11183
dne 11184
mp 373 11179 11185
intro 11186
mp 375 1103 4388
intro 11188
dne 11189
mp 331 11187 11190
intro 11191
mp 376 11192 1103
mp 11065 1103 11193
intro 11194
gen 11195
mp 378 1103 11196
intro 11197
dne 11198
intro 11199
gen 11200
mp 10992 11049 11201
gen 11202
mp 381 10975 11203
intro 11204
+ 6556 1
= 11206 69
imp 11207 89
all 11208
imp 11209 89
= 25 6556
imp 11211 89
all 11212
imp 11213 89
= 113 7398
imp 11215 89
all 11216
imp 11217 89
+ 7398 1
= 11219 5
imp 11220 89
all 11221
imp 11222 89
imp 11223 121
imp 11218 11224
spec 6012 6553 6013
spec 11225 59 11226
= 5 6553
imp 1927 121
spec 110 5 1103
spec 11229 6553 11230
= 1 6556
refl 6553
law 11233
subst 11232 6553 5 6579 11234
mp 11228 11231 11235
mp 11214 11227 11236
= 11219 148
imp 11238 89
all 11239
imp 11240 89
imp 331 11241
imp 8210 11242
= 147 1836
imp 11244 89
all 11245
imp 11246 89
imp 108 11247
imp 6062 11248
all 11249
= 1251 112
imp 11251 89
all 11252
imp 11253 89
= 1851 148
imp 11255 89
all 11256
imp 11257 89
imp 108 11258
imp 11254 11259
all 11260
all 11261
spec 157 5 1103
spec 11262 5 11263
spec 11250 51 11264
spec 11243 1 11265
mp 4423 11266 4425
mp 331 11267 1103
mp 11210 11237 11268
intro 11269
gen 11270
gen 11271
mp 359 11205 11272
intro 11273
= 976 432
imp 11275 89
all 11276
imp 11277 89
* 112 64
= 11279 69
spec 11276 64 1103
* 127 2400
= 11282 1
* 340 5
* 1836 17
= 11285 2224
refl 11284
law 11287
subst 11286 340 17 1103 11288
= 1 11285
spec 7917 1 7918
spec 7443 5 11291
subst 11290 11284 11279 11292 11288
subst 11283 11284 69 11289 11293
mp 11280 11281 11294
intro 11295
mp 11278 1103 11296
intro 11297
gen 11298
mp 343 1103 11299
intro 11300
dne 11301
intro 11302
gen 11303
gen 11304
gen 11305
mp 352 11274 11306
intro 11307
+ 8690 1
= 11309 69
imp 11310 89
all 11311
imp 11312 89
= 298 8690
imp 11314 89
all 11315
imp 11316 89
= 11309 5
imp 11318 89
all 11319
imp 11320 89
imp 11321 331
imp 11317 11322
spec 11030 8690 11031
spec 11323 59 11324
= 51 8690
= 51 1
imp 11327 331
spec 110 51 1103
spec 11328 8690 11329
= 1 8690
refl 8690
law 11332
subst 11331 8690 51 8705 11333
mp 11326 11330 11334
mp 11317 11325 11335
= 11309 148
imp 11337 89
all 11338
imp 11339 89
imp 331 11340
imp 572 11341
= 6081 1836
imp 11343 89
all 11344
imp 11345 89
imp 108 11346
imp 443 11347
all 11348
spec 6096 5 6097
spec 11349 51 11350
spec 11342 1 11351
mp 302 11352 1103
mp 331 11353 1103
mp 11313 11336 11354
intro 11355
intro 11356
gen 11357
gen 11358
mp 339 11308 11359
intro 11360
imp 97 326
spec 175 0 1103
spec 11362 1 11363
mp 97 11364 1557
gen 11365
mp 327 11361 11366
intro 11367
imp 1007 89
spec 209 5 8396
imp 371 363
spec 206 5 1103
spec 11371 1 11372
mp 200 11373 1103
mp 204 11370 11374
spec 11229 1 11230
subst 1007 1 5 1103 1930
mp 104 11376 11377
mp 108 1103 11378
intro 11379
mp 11369 11375 11380
intro 11381
gen 11382
gen 11383
mp 322 11368 11384
intro 11385
+ 9212 1
= 11387 148
imp 11388 89
all 11389
imp 11390 89
= 304 9212
imp 11392 89
all 11393
imp 11394 89
* 255 112
s 11396
+ 11397 1
= 11398 4052
imp 11399 89
all 11400
imp 11401 89
+ 4052 1
= 11403 5
imp 11404 89
all 11405
imp 11406 89
= 11398 5
imp 11408 89
all 11409
imp 11410 89
imp 11407 11411
imp 11402 11412
* 591 127
s 11414
+ 11415 1
= 11416 17
imp 11417 89
all 11418
imp 11419 89
= 11416 5
imp 11421 89
all 11422
imp 11423 89
imp 108 11424
imp 11420 11425
all 11426
spec 125 8510 1103
spec 11427 9221 11428
spec 11413 70 11429
+ 146 51
+ 11431 1
= 11432 9212
imp 11433 89
all 11434
imp 11435 89
= 304 11431
imp 11437 89
all 11438
imp 11439 89
+ 11396 51
= 11398 11441
imp 11442 89
all 11443
imp 11444 89
+ 11441 1
= 11446 5
imp 11447 89
all 11448
imp 11449 89
imp 11450 11411
imp 11445 11451
+ 148 51
spec 11427 11453 11428
spec 11452 9221 11454
= 8510 11453
= 303 1
imp 11457 11411
spec 110 8510 1103
spec 11458 11453 11459
= 1 11431
= 11431 1
spec 9403 51 9404
= 11431 1803
refl 11453
law 11465
subst 11464 148 7187 7942 11466
subst 11462 8737 8530 11463 11467
subst 11461 11453 8530 11468 11466
s 7187
+ 2781 51
= 1 11471
= 11471 1
+ 2781 0
s 11474
= 11475 193
add0 7187
law 11477
refl 8743
law 11479
subst 11476 8742 7187 11478 11480
addS 7187 0
law 11482
subst 11473 8743 11470 11481 11483
refl 8737
law 11485
subst 11472 8737 11470 11484 11486
= 303 193
refl 8510
law 11489
subst 11488 148 7187 7942 11490
subst 11457 11470 8737 11487 11491
subst 11457 8737 8530 11463 11492
subst 11457 8530 11453 11469 11493
mp 11456 11460 11494
mp 11440 11455 11495
+ 146 17
+ 11497 1
= 11498 9212
imp 11499 89
all 11500
imp 11501 89
= 11432 11497
imp 11503 89
all 11504
imp 11505 89
+ 11396 112
= 11446 11507
imp 11508 89
all 11509
imp 11510 89
+ 11507 1
= 11512 5
imp 11513 89
all 11514
imp 11515 89
imp 11516 11450
imp 11511 11517
+ 11414 51
+ 11519 1
= 11520 17
imp 11521 89
all 11522
imp 11523 89
= 11520 5
imp 11525 89
all 11526
imp 11527 89
imp 108 11528
imp 11524 11529
all 11530
+ 148 5
spec 125 11453 1103
spec 11531 11532 11533
spec 11518 9221 11534
= 147 146
imp 11536 89
all 11537
imp 11538 89
+ 11396 1
= 11540 11396
imp 11541 89
all 11542
imp 11543 89
+ 11396 5
= 11446 11545
imp 11546 89
all 11547
imp 11548 89
imp 331 11549
imp 11544 11550
+ 11414 1
= 11552 11414
imp 11553 89
all 11554
imp 11555 89
+ 11414 17
+ 11557 1
+ 11414 5
= 11558 11559
imp 11560 89
all 11561
imp 11562 89
imp 108 11563
imp 11556 11564
all 11565
* 598 255
+ 11567 1
= 11568 112
imp 11569 89
all 11570
imp 11571 89
+ 11567 17
+ 11573 1
= 11574 135
imp 11575 89
all 11576
imp 11577 89
imp 108 11578
imp 11572 11579
all 11580
all 11581
spec 144 148 1103
spec 11582 148 11583
spec 11566 51 11584
spec 11551 5 11585
spec 92 148 1103
mp 11539 11586 11587
mp 302 11588 1103
mp 11506 11535 11589
= 11532 9221
= 11497 1
imp 11592 11516
spec 110 11532 1103
spec 11593 9221 11594
= 1 9212
subst 11596 9221 9552 9702 9700
+ 7187 5
spec 9403 5 9404
= 11497 42
refl 11532
law 11601
subst 11600 148 7187 7942 11602
subst 11592 11598 9552 11599 11603
subst 11592 9552 9221 11597 11604
mp 11591 11595 11605
mp 11502 11590 11606
mp 11436 11496 11607
mp 11395 11430 11608
= 4026 127
imp 11610 89
all 11611
imp 11612 89
= 11403 1836
imp 11614 89
all 11615
imp 11616 89
imp 121 11617
imp 11613 11618
= 4221 255
imp 11620 89
all 11621
imp 11622 89
= 5718 1875
imp 11624 89
all 11625
imp 11626 89
imp 108 11627
imp 11623 11628
all 11629
= 3351 112
imp 11631 89
all 11632
imp 11633 89
= 5798 148
imp 11635 89
all 11636
imp 11637 89
imp 108 11638
imp 11634 11639
all 11640
all 11641
spec 157 382 1103
spec 11642 17 11643
spec 11630 5 11644
spec 11619 1 11645
mp 297 11646 1103
mp 108 11647 1103
mp 11391 11609 11648
intro 11649
intro 11650
intro 11651
gen 11652
gen 11653
gen 11654
gen 11655
mp 315 11386 11656
intro 11657
= 51 228
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 226 11663
imp 11664 89
= 51 247
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 245 11670
imp 11671 89
s 7705
+ 11673 1
= 11674 261
imp 11675 89
all 11676
imp 11677 89
+ 266 7705
= 51 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11678 11684
imp 11685 89
imp 11672 11686
imp 239 11687
all 11688
all 11689
imp 11665 89
imp 11690 11691
imp 11692 89
imp 11693 89
imp 11665 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
spec 288 51 1103
s 8690
= 220 11701
imp 11702 89
all 11703
imp 11704 89
* 1 11701
+ 11706 51
= 51 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11705 11712
imp 11713 89
* 168 51
s 11715
= 7 11716
imp 11717 89
all 11718
imp 11719 89
* 1 11716
+ 11721 5
= 51 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11720 11727
imp 11728 89
+ 11470 1
* 259 51
s 11731
= 11730 11732
imp 11733 89
all 11734
imp 11735 89
* 1 11732
+ 11737 7187
= 51 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11736 11743
imp 11744 89
imp 11729 11745
imp 239 11746
all 11747
all 11748
imp 11714 89
imp 11749 11750
imp 11751 89
imp 11752 89
imp 11714 11753
imp 11754 89
spec 11697 51 1103
+ 219 0
= 11757 11701
spec 11703 0 1103
= 11757 1
+ 51 51
= 1 11701
= 11701 1
= 1 11761
= 11761 1
+ 51 0
s 11766
= 11767 193
add0 51
law 11769
refl 11767
law 11771
subst 11768 11766 51 11770 11772
addS 51 0
law 11774
subst 11765 11767 219 11773 11775
refl 11761
law 11777
subst 11764 11761 219 11776 11778
= 11701 193
refl 11701
law 11781
subst 11780 8690 51 8705 11782
subst 11763 219 11761 11779 11783
subst 11762 11701 11761 11784 11782
+ 11761 0
add0 11761
law 11787
= 11757 1809
refl 11757
law 11790
subst 11789 219 11761 11779 11791
subst 11760 11786 11761 11788 11792
subst 11760 11761 11701 11785 11793
mp 11758 11759 11794
intro 11795
mp 11705 1103 11796
* 0 11701
+ 11798 51
= 51 11799
spec 11709 0 1103
= 1 11799
= 11799 1
+ 0 51
spec 3 51 1103
= 11799 1803
= 11798 1
* 0 11761
spec 49 11761 1103
= 11798 48
refl 11798
law 11811
subst 11810 11701 11761 11784 11812
subst 11807 11808 0 11809 11813
refl 11799
law 11815
subst 11806 11798 0 11814 11816
subst 11803 11804 51 11805 11817
subst 11802 11799 51 11818 11816
mp 11800 11801 11819
intro 11820
mp 11711 11797 11821
intro 11822
mp 11714 1103 11823
mp 11749 1103 4499
mp 11714 11825 11823
intro 11826
mp 11752 11824 11827
intro 11828
mp 11755 11756 11829
intro 11830
mp 11699 11700 11831
intro 11832
gen 11833
mp 291 11658 11834
intro 11835
+ 9131 1
= 11837 1806
imp 11838 89
all 11839
imp 11840 89
= 7277 18
imp 11842 89
all 11843
imp 11844 89
imp 11845 6009
all 11846
spec 166 5 1103
spec 11847 1 11848
spec 164 51 11849
= 169 1806
imp 11851 89
all 11852
imp 11853 89
= 11837 168
imp 11855 89
all 11856
imp 11857 89
+ 7560 1
= 11859 382
imp 11860 89
all 11861
imp 11862 89
= 11859 5
imp 11864 89
all 11865
imp 11866 89
imp 1549 11867
imp 11863 11868
+ 6732 1
= 11870 17
imp 11871 89
all 11872
imp 11873 89
= 11870 5
imp 11875 89
all 11876
imp 11877 89
imp 108 11878
imp 11874 11879
all 11880
spec 125 1806 1103
spec 11881 6 11882
spec 11869 1803 11883
= 1806 6
imp 9133 11867
spec 110 1806 1103
spec 11886 6 11887
subst 10924 6 6720 9148 10926
subst 9133 6720 6 11889 9130
mp 11885 11888 11890
mp 11858 11884 11891
= 7 1806
imp 11893 89
all 11894
imp 11895 89
= 739 168
imp 11897 89
all 11898
imp 11899 89
imp 186 1549
imp 11900 11901
spec 4486 193 4487
spec 11902 1803 11903
mp 173 11904 1103
= 193 1803
spec 1798 1803 1799
subst 1807 1803 298 1805 1823
subst 1797 298 1803 11908 1832
mp 11906 11907 11909
mp 11896 11905 11910
mp 11854 11892 11911
mp 11841 11850 11912
intro 11913
gen 11914
gen 11915
mp 218 11836 11916
intro 11917
spec 4486 1 4487
spec 1551 5 11919
spec 3288 1 3289
mp 108 11921 1103
mp 187 11922 1103
mp 186 11920 11923
mp 204 11924 1103
mp 4468 4469 11925
intro 11926
dne 11927
intro 11928
intro 11929
gen 11930
gen 11931
mp 215 11918 11932
intro 11933
mp 192 10662 1103
spec 295 1 1103
+ 292 5
= 11937 1
= 1 133
refl 135
law 11940
subst 11939 135 17 1103 11941
subst 1186 17 135 11942 6379
= 11937 128
+ 51 4212
+ 112 193
+ 127 6
= 1 11947
= 11947 1
+ 112 298
+ 127 6720
= 11951 1
+ 51 113
+ 51 4013
= 11954 298
spec 6957 1 6958
refl 11953
law 11957
subst 11955 113 4212 11956 11958
+ 127 298
+ 51 128
= 11960 11961
spec 6969 51 6970
spec 11962 1 11963
subst 11952 11953 11945 11959 11964
= 11947 128
refl 11946
law 11967
subst 11966 193 298 1832 11968
subst 11949 11950 11945 11965 11969
subst 11948 11946 11945 11970 11968
+ 7353 1
+ 6702 5
= 11973 1
+ 6702 1
= 11975 11961
spec 8565 112 8566
spec 11976 1 11977
subst 11974 11953 11945 11959 11978
= 11937 13
refl 739
law 11981
subst 11980 382 7353 7578 11982
subst 11938 11972 11945 11979 11983
subst 11938 11945 11946 11971 11984
subst 11944 193 5 9901 11985
subst 11938 135 17 11943 11986
mp 1542 11936 11987
intro 11988
mp 297 1103 11989
intro 11990
gen 11991
mp 196 11935 11992
intro 11993
dne 11994
mp 1545 1103 11995
intro 11996
= 112 1
= 112 113
= 1 7564
refl 9134
law 12001
subst 12000 9134 17 9528 12002
subst 11999 0 1 1931 12003
subst 11998 25 5 1103 12004
mp 37 1103 12005
intro 12006
dne 12007
mp 1545 1103 12008
intro 12009
mp 192 11997 12010
intro 12011
dne 12012
mp 1545 1103 12013
intro 12014
gen 12015
mp 107 1103 12016
intro 12017
dne 12018
intro 12019
intro 12020
gen 12021
gen 12022
mp 211 11934 12023
intro 12024
imp 186 89
= 8 168
imp 12027 89
all 12028
imp 12029 89
imp 12026 12030
all 12031
imp 206 12032
all 12033
imp 97 89
imp 12035 10996
all 12036
ind 206
mp 97 1103 1557
intro 12039
dne 12040
intro 12041
gen 12042
mp 12037 12038 12043
= 25 382
imp 12045 89
all 12046
imp 12047 89
spec 175 1 1103
spec 174 17 12049
imp 11057 447
spec 12051 1 1103
= 293 6
imp 12053 89
all 12054
imp 12055 89
imp 709 12056
spec 175 17 1103
spec 12057 1 12058
mp 121 12059 1103
subst 4483 193 5 9901 12060
mp 1545 1103 12061
intro 12062
mp 371 12052 12063
mp 363 12050 12064
subst 11053 193 5 9901 12065
mp 12048 1103 12066
intro 12067
gen 12068
mp 196 11935 12069
intro 12070
dne 12071
mp 12030 1103 12072
intro 12073
spec 97 6 1103
subst 10979 0 1 1931 12075
mp 12030 1103 12076
intro 12077
mp 192 12074 12078
intro 12079
dne 12080
intro 12081
gen 12082
intro 12083
gen 12084
mp 12034 12044 12085
mp 207 12025 12086
intro 12087
= 193 0
imp 12089 89
= 6 193
imp 12091 89
all 12092
imp 12093 89
imp 12090 12094
imp 198 12095
all 12096
imp 1108 89
= 0 193
imp 12099 89
all 12100
imp 12101 89
imp 12098 12102
ind 198
mp 1108 1103 1174
intro 12105
dne 12106
intro 12107
mp 12103 12104 12108
= 193 193
spec 12092 1 1103
refl 193
law 12112
mp 12110 12111 12113
intro 12114
intro 12115
intro 12116
gen 12117
mp 12097 12109 12118
mp 199 12088 12119
intro 12120
mp 186 11920 1103
spec 110 1 1103
spec 109 5 12123
subst 1019 5 1 1103 3318
mp 1007 12124 12125
mp 204 12122 12126
mp 4468 4469 12127
intro 12128
intro 12129
gen 12130
gen 12131
mp 190 12121 12132
intro 12133
nz 1
law 12135
+ 5 193
= 12137 1811
+ 1 6
= 12139 1809
= 6 0
imp 12140 12141
+ 1 168
= 12143 13
= 168 5
imp 12144 12145
all 12146
spec 46 193 1103
spec 12147 0 12148
spec 12142 5 12149
+ 17 6
= 12151 1
= 1 9134
refl 1811
law 12154
subst 12153 1811 5 9138 12155
subst 9113 5 1811 12156 1103
+ 17 6720
= 12158 1
+ 17 298
= 12160 9123
spec 6810 51 6811
spec 12161 1 12162
subst 12159 8044 9110 9121 12163
= 12151 25
refl 12137
law 12166
subst 12165 193 298 1832 12167
subst 12152 8043 9110 12164 12168
subst 12152 9110 7 9153 12169
subst 12152 7 1811 12157 12170
mp 12138 12150 12171
mp 12089 12136 12172
mp 89 1103 12173
intro 12174
gen 12175
mp 179 1103 12176
intro 12177
dne 12178
intro 12179
gen 12180
mp 182 12134 12181
intro 12182
spec 11898 1 1103
+ 382 5
= 12185 193
= 1 135
refl 25
law 12188
subst 12187 25 5 1103 12189
subst 1019 5 25 12190 3318
= 12185 1
+ 51 42
s 25
s 135
= 1 12195
= 12195 1
+ 42 51
+ 5 112
+ 12199 51
= 12200 1
+ 1 9114
spec 8045 17 8047
+ 1 9131
+ 5 7560
= 12205 8
refl 12204
law 12207
subst 12206 9131 9114 9523 12208
+ 12199 1
= 12210 6808
spec 22 17 6502
spec 12211 51 12212
subst 12201 12204 12202 12209 12213
subst 12201 12202 12193 12203 12214
s 42
= 1 12200
+ 42 0
s 12218
+ 12199 0
s 12220
= 12221 193
add0 42
law 12223
refl 12219
law 12225
subst 12222 12218 42 12224 12226
addS 42 0
law 12228
subst 12201 12219 12216 12227 12229
refl 12198
law 12231
subst 12217 12198 12216 12230 12232
= 12195 193
spec 4213 1 4214
refl 12194
law 12236
subst 12234 25 42 12235 12237
subst 12197 12216 12198 12233 12238
subst 12197 12198 12193 12215 12239
subst 12196 12194 12193 12240 12237
+ 7353 5
= 12242 1
+ 51 135
= 12244 298
refl 9123
law 12246
subst 12245 25 42 12235 12247
= 11972 11953
spec 8565 17 8566
spec 12249 1 12250
subst 12243 9123 12193 12248 12251
= 12185 13
refl 169
law 12254
subst 12253 168 9114 9538 12255
subst 12192 9122 12193 12252 12256
subst 12192 12193 12194 12241 12257
subst 12186 25 5 12191 12258
mp 170 12184 12259
intro 12260
mp 11900 1103 12261
intro 12262
gen 12263
mp 107 1103 12264
intro 12265
dne 12266
intro 12267
gen 12268
gen 12269
mp 176 12183 12270
intro 12271
spec 130 1 1103
+ 113 5
= 12274 18
= 7277 113
= 4013 112
imp 12276 12277
= 3870 8
= 3869 5
imp 12279 12280
all 12281
spec 40 113 1103
spec 12282 17 12283
spec 12278 5 12284
+ 4013 17
= 12286 1
+ 1 12199
+ 133 5
= 1 12289
= 12289 1
+ 17 127
+ 12292 5
= 12293 1
+ 5 4212
spec 32 112 6826
+ 17 4013
= 12297 25
refl 6808
law 12299
subst 12298 113 4212 11956 12300
+ 12292 1
+ 17 128
= 12302 12303
spec 6459 112 6460
spec 12304 1 12305
subst 12294 6808 12295 12301 12306
subst 12294 12295 12288 12296 12307
= 12289 13
spec 6957 5 6958
refl 159
law 12311
subst 12309 135 12199 12310 12312
subst 12291 12210 12288 12308 12313
subst 12290 159 12288 12314 12312
+ 4212 5
+ 5 127
+ 12317 17
= 12318 1
+ 1 135
+ 5 133
= 12321 8
refl 12320
law 12323
subst 12322 135 12199 12310 12324
+ 12317 1
= 12326 6978
spec 22 112 6502
spec 12327 5 12328
subst 12319 12320 12288 12325 12329
= 12286 42
refl 12274
law 12332
subst 12331 113 4212 11956 12333
subst 12287 12316 12288 12330 12334
subst 12287 12288 159 12315 12335
subst 12287 159 18 1103 12336
mp 12275 12285 12337
mp 114 12273 12338
intro 12339
mp 132 1103 12340
intro 12341
gen 12342
mp 162 1103 12343
intro 12344
dne 12345
intro 12346
gen 12347
gen 12348
gen 12349
mp 167 12272 12350
intro 12351
= 11540 146
imp 12353 89
all 12354
imp 12355 89
= 11552 11396
imp 12357 89
all 12358
imp 12359 89
+ 7187 976
+ 11396 12361
= 12362 146
spec 12358 12361 1103
+ 2781 64
+ 11414 12365
= 12366 7701
= 1 6342
refl 554
law 12369
subst 12368 554 127 1103 12370
subst 5284 127 554 12371 5286
* 6342 5
+ 2781 12373
+ 11414 12374
* 6342 1
= 12375 12376
= 1 4013
refl 113
law 12379
subst 12378 113 17 1103 12380
subst 1186 17 113 12381 6379
= 12375 1
+ 7187 871
+ 6385 12384
+ 64 12385
* 554 113
* 6342 4013
= 1 12388
= 12388 1
+ 5 255
* 12391 4212
+ 17 591
* 12393 12317
= 12394 1
+ 64 7187
+ 6385 871
+ 12396 12397
+ 2400 2781
+ 2409 2686
+ 12399 12400
= 12401 1
+ 7187 12397
+ 64 12403
+ 2781 12400
+ 2400 12405
= 12406 7228
+ 2781 6429
+ 2409 8550
= 12408 12409
spec 9582 6385 9583
spec 12410 871 12411
refl 12404
law 12413
subst 12407 12403 12385 12412 12414
+ 12399 1
+ 2400 8550
= 12416 12417
spec 7344 7187 7345
spec 12418 12397 12419
subst 12402 12404 12386 12415 12420
* 5 4212
* 255 4212
+ 12422 12423
* 17 12317
* 591 12317
+ 12425 12426
= 12427 1
+ 12396 12423
+ 12399 12426
= 12430 12416
= 12426 1
+ 1297 11396
+ 1883 11414
= 12434 1
+ 6385 11396
+ 2409 11414
= 12437 6429
spec 7042 112 7043
refl 12436
law 12440
subst 12438 11396 871 12439 12441
+ 1 11414
= 12434 12443
refl 12433
law 12445
subst 12444 1297 6385 7044 12446
subst 12435 12436 12397 12442 12447
* 591 8
+ 1883 1390
= 12449 12450
* 598 8
+ 2430 1746
= 12452 12453
all 12454
spec 74 255 1103
spec 12455 1 12456
spec 12451 112 12457
subst 12432 12433 12397 12448 12458
refl 12429
law 12460
subst 12431 12423 12397 12459 12461
+ 1 12426
= 12427 12463
= 12425 1
+ 59 7187
+ 69 2781
= 12467 9402
refl 12466
law 12469
subst 12468 59 64 8610 12470
spec 6570 1 6571
spec 72 112 12472
subst 12465 12466 12396 12471 12473
refl 12424
law 12475
subst 12464 12422 12396 12474 12476
subst 12428 12429 12398 12462 12477
* 12393 1
+ 70 1390
= 12479 12480
* 135 1
+ 340 59
= 12482 12483
all 12484
spec 80 5 1103
spec 12485 255 12486
spec 12481 4212 12487
subst 12395 12424 12398 12478 12488
subst 12395 12398 12386 12421 12489
* 12391 113
* 12393 4013
= 12492 12479
refl 12491
law 12494
subst 12493 113 4212 11956 12495
* 1 4013
= 12388 12497
spec 6664 5 6665
refl 12387
law 12500
subst 12498 554 12391 12499 12501
subst 12390 12491 12392 12496 12502
subst 12390 12392 12386 12490 12503
subst 12389 12387 12386 12504 12501
+ 6385 7187
+ 64 12506
+ 871 12507
+ 2409 2781
+ 2400 12509
+ 2686 12510
= 12511 1
+ 871 12506
+ 64 12513
+ 2686 12509
+ 2400 12515
= 12516 7228
= 12515 1
+ 871 7187
+ 6385 12519
+ 2686 2781
+ 2409 12521
= 12522 6429
+ 2686 1
+ 1 2686
= 12524 12525
spec 15 871 1103
spec 12526 7187 12527
refl 12520
law 12529
subst 12523 12519 12384 12528 12530
+ 2686 6429
+ 2409 12524
= 12532 12533
+ 2716 8
+ 2716 1
+ 5 12536
= 12535 12537
all 12538
spec 34 871 1103
spec 12539 6385 12540
spec 12534 7187 12541
subst 12518 12520 12385 12531 12542
refl 12514
law 12544
subst 12517 12513 12385 12543 12545
+ 2686 7228
+ 2400 12524
= 12547 12548
spec 12539 64 12540
spec 12549 12506 12550
subst 12512 12514 12386 12546 12551
* 554 1
+ 7187 12553
+ 871 12554
+ 2686 12374
= 12556 12524
= 12374 1
+ 64 6385
+ 7187 12559
+ 2400 2409
+ 2781 12561
= 12562 1
+ 7187 6385
+ 64 12564
+ 2781 2409
+ 2400 12566
= 12567 7228
spec 9403 6385 9404
refl 12565
law 12570
subst 12568 12564 12506 12569 12571
+ 2781 7228
= 12573 12417
spec 9582 64 9583
spec 12574 6385 12575
subst 12563 12565 12507 12572 12576
= 12374 8550
= 12373 1
* 12391 1
* 12393 5
= 12581 1
+ 59 1297
+ 69 1883
= 12584 1
+ 64 1297
+ 2400 1883
= 12587 7228
refl 12586
law 12589
subst 12588 1297 6385 7044 12590
= 12584 7048
refl 12583
law 12593
subst 12592 59 64 8610 12594
subst 12585 12586 12559 12591 12595
spec 12481 1 12487
subst 12582 12583 12559 12596 12597
= 12373 64
refl 12553
law 12600
subst 12599 554 12391 12499 12601
subst 12579 12580 12559 12598 12602
refl 12554
law 12604
subst 12578 12553 12559 12603 12605
subst 12558 12560 12507 12577 12606
refl 12555
law 12608
subst 12557 12554 12507 12607 12609
+ 1 12374
= 12375 12611
+ 11396 12554
refl 12613
law 12614
subst 12612 11396 871 12439 12615
subst 12383 12555 12508 12610 12616
subst 12383 12508 12386 12552 12617
subst 12383 12386 12387 12505 12618
subst 12377 113 17 12382 12619
subst 12367 554 127 12372 12620
mp 12363 12364 12621
intro 12622
mp 12360 1103 12623
intro 12624
gen 12625
mp 116 1103 12626
intro 12627
dne 12628
mp 12356 1103 12629
intro 12630
gen 12631
mp 131 1103 12632
intro 12633
dne 12634
intro 12635
intro 12636
gen 12637
gen 12638
gen 12639
gen 12640
mp 158 12352 12641
intro 12642
+ 255 112
+ 12644 1
= 12645 133
imp 12646 89
all 12647
imp 12648 89
+ 591 127
+ 12650 1
= 12651 12644
imp 12652 89
all 12653
imp 12654 89
+ 12644 8
= 12656 133
spec 12653 8 1103
+ 12650 18
= 12659 4212
+ 6342 1
= 12659 12661
= 12659 1
+ 112 255
+ 5 12664
+ 1 12665
+ 554 113
+ 6342 4013
= 1 12668
= 12668 1
+ 12391 4212
+ 12393 12317
= 12672 1
+ 1 12664
+ 5 12674
spec 32 12664 6826
+ 255 4212
+ 5 12677
+ 591 12317
+ 17 12679
= 12680 25
= 12679 1
+ 1 12644
+ 5 12650
= 12684 8
spec 6664 112 6665
refl 12683
law 12687
subst 12685 12644 12664 12686 12688
+ 591 8
+ 5 1344
= 12690 12691
+ 598 8
+ 5 1700
= 12693 12694
all 12695
spec 34 255 1103
spec 12696 1 12697
spec 12692 112 12698
subst 12682 12683 12674 12689 12699
refl 12678
law 12701
subst 12681 12677 12674 12700 12702
+ 12393 1
+ 17 1344
= 12704 12705
spec 6459 255 6460
spec 12706 4212 12707
subst 12673 12678 12675 12703 12708
subst 12673 12675 12666 12676 12709
+ 12391 113
+ 12393 4013
= 12712 12704
refl 12711
law 12714
subst 12713 113 4212 11956 12715
+ 1 4013
= 12668 12717
refl 12667
law 12719
subst 12718 554 12391 12499 12720
subst 12670 12711 12671 12716 12721
subst 12670 12671 12666 12710 12722
subst 12669 12667 12666 12723 12720
+ 12664 13
+ 127 591
+ 12726 6511
= 12727 1
+ 1 12391
+ 112 12729
+ 5 12393
+ 127 12731
= 12732 1
+ 112 12391
+ 1 12734
+ 127 12393
+ 5 12736
= 12737 8
+ 127 25
= 12739 12303
spec 6969 5 6970
spec 12740 255 12741
refl 12735
law 12743
subst 12738 12734 12665 12742 12744
spec 6979 12391 6980
subst 12733 12735 12666 12745 12746
+ 255 13
+ 112 12748
+ 591 6511
+ 127 12750
= 12751 128
= 12750 1
+ 1 554
+ 5 6342
= 12755 8
refl 12754
law 12757
subst 12756 554 12391 12499 12758
spec 12692 5 12698
subst 12753 12754 12729 12759 12760
refl 12749
law 12762
subst 12752 12748 12729 12761 12763
+ 12726 1
+ 127 1344
= 12765 12766
+ 554 1
= 12768 6966
all 12769
spec 23 112 1103
spec 12770 255 12771
spec 12767 13 12772
subst 12728 12749 12730 12764 12773
subst 12728 12730 12666 12747 12774
+ 12664 8
+ 12726 18
= 12777 12765
refl 12776
law 12779
subst 12778 8 13 6768 12780
+ 1 18
= 12659 12782
refl 12656
law 12784
subst 12783 12644 12664 12686 12785
subst 12663 12776 12725 12781 12786
subst 12663 12725 12666 12775 12787
subst 12663 12666 12667 12724 12788
subst 12662 113 17 12382 12789
subst 12660 554 127 12372 12790
mp 12657 12658 12791
intro 12792
mp 12655 1103 12793
intro 12794
gen 12795
mp 116 1103 12796
intro 12797
dne 12798
mp 12649 1103 12799
intro 12800
gen 12801
mp 131 1103 12802
intro 12803
dne 12804
intro 12805
intro 12806
gen 12807
gen 12808
gen 12809
gen 12810
mp 145 12643 12811
intro 12812
= 6977 17
spec 11252 8 1103
+ 255 18
= 12816 1
= 12816 13
= 1 3869
subst 12819 4013 112 1103 4020
subst 2465 112 4013 12820 2467
+ 1 12317
+ 3869 5
= 1 12823
= 12823 1
+ 4209 5
= 12826 1
+ 5 5318
spec 32 127 6826
+ 17 554
= 12830 25
spec 6733 1 6734
refl 6978
law 12833
subst 12831 128 5318 12832 12834
+ 4209 1
+ 17 1251
= 12836 12837
spec 6459 127 6460
spec 12838 1 12839
subst 12827 6978 12828 12835 12840
subst 12827 12828 12822 12829 12841
= 12823 13
spec 6733 5 6734
refl 7277
law 12845
subst 12843 4013 12317 12844 12846
subst 12825 12326 12822 12842 12847
subst 12824 7277 12822 12848 12846
+ 127 13
+ 255 6511
= 12851 1
+ 5 3869
= 12853 8
refl 12717
law 12855
subst 12854 4013 12317 12844 12856
all 12692
spec 34 127 1103
spec 12858 1 12859
spec 6968 5 12860
subst 12852 12717 12822 12857 12861
= 12816 1251
refl 6977
law 12864
subst 12863 8 13 6768 12865
subst 12817 12850 12822 12862 12866
subst 12817 12822 7277 12849 12867
subst 12818 4013 112 12821 12868
subst 12817 113 17 12382 12869
mp 12814 12815 12870
intro 12871
mp 11254 1103 12872
intro 12873
gen 12874
mp 116 1103 12875
intro 12876
dne 12877
mp 6009 1103 12878
intro 12879
gen 12880
mp 116 1103 12881
intro 12882
dne 12883
intro 12884
intro 12885
gen 12886
gen 12887
gen 12888
mp 126 12813 12889
intro 12890
= 1811 1
spec 106 0 1103
= 9134 1
subst 12894 5 1 1103 9138
mp 12892 12893 12895
intro 12896
intro 12897
gen 12898
gen 12899
mp 111 12891 12900
intro 12901
= 1803 193
spec 100 51 1103
= 1 6
subst 12905 193 298 1832 12113
subst 1808 298 193 12906 1805
mp 12903 12904 12907
intro 12908
gen 12909
mp 103 12902 12910
intro 12911
spec 95 1 1103
spec 3 1 1103
mp 3 12913 12914
intro 12915
gen 12916
mp 98 12912 12917
intro 12918
= 1809 1
spec 90 0 1103
mp 12920 12921 1815
intro 12922
gen 12923
mp 93 12919 12924
intro 12925
* 69 193
* 5 193
* 17 12928
= 12927 12929
imp 84 12930
all 12931
* 59 0
* 1 0
* 5 12934
= 12933 12935
ind 84
* 69 0
= 12938 1
* 5 0
* 17 0
= 12941 70
= 1 12940
mul0 1
law 12944
refl 12934
law 12946
subst 12943 12934 0 12945 12947
refl 12940
law 12949
subst 12942 0 12934 12948 12950
= 1 12941
mul0 5
law 12953
subst 12952 12940 0 12954 12950
subst 1920 12940 12935 12951 12955
mul0 59
law 12957
subst 12939 0 12935 12956 12958
mp 12936 12937 12959
* 432 6
= 12961 1
+ 82 69
* 432 5
+ 12964 432
= 12965 1
+ 83 69
+ 9823 432
= 12968 1
+ 59 5
* 17 12970
+ 69 17
* 112 12972
= 12973 340
* 17 6
= 1 12975
mulS 5 1
law 12977
refl 12928
law 12979
subst 12976 12928 12970 12978 12980
refl 12971
law 12982
subst 12974 12970 12928 12981 12983
= 1 12973
+ 69 1
* 112 12986
+ 9823 340
= 12987 12988
spec 7411 59 7412
spec 12989 5 12990
subst 12985 12971 12967 12991 12983
subst 12969 12971 12929 12984 12992
= 12965 8915
refl 12963
law 12995
subst 12994 82 83 1103 12996
subst 12966 12967 12929 12993 12997
mulS 69 1
law 12999
subst 12962 12963 12929 12998 13000
intro 13001
gen 13002
mp 12932 12960 13003
gen 13004
gen 13005
mp 87 12926 13006
intro 13007
+ 112 17
* 13009 5
= 13010 1
* 1 18
* 5 13009
= 13013 1
+ 2224 64
+ 7187 2400
= 13016 1
+ 70 64
+ 148 2400
+ 148 1
= 13019 13020
spec 66 1 1103
spec 65 5 13022
refl 13018
law 13024
subst 13021 64 59 13023 13025
+ 1 2400
= 13016 13027
spec 65 17 13022
refl 13015
law 13030
subst 13028 2224 70 13029 13031
subst 13017 13018 77 13026 13032
* 5 113
+ 7187 59
= 13034 13035
spec 73 17 6607
spec 13036 5 13037
subst 13014 13015 77 13033 13038
* 13009 1
* 1 13009
= 13040 13041
spec 66 18 1103
spec 13042 1 13043
subst 13011 13012 77 13039 13044
gen 13045
gen 13046
gen 13047
mp 81 13008 13048
intro 13049
* 17 12137
* 17 193
+ 69 13052
= 13051 13053
imp 72 13054
all 13055
* 5 1809
+ 59 12940
= 13057 13058
ind 72
* 17 1811
= 13061 1
= 69 1
+ 59 0
+ 69 0
= 13065 12986
refl 13064
law 13067
subst 13066 0 12940 12955 13068
= 1 13065
add0 59
law 13071
subst 13070 13064 59 13072 13068
subst 13063 13064 13058 13069 13073
= 13061 70
refl 13057
law 13076
subst 13075 1809 1 1815 13077
subst 13062 59 13058 13074 13078
mp 13059 13060 13079
* 112 12151
= 13081 1
* 17 9
s 18
* 112 13084
= 13085 1
+ 68 17
* 112 18
+ 13088 112
= 13089 1
+ 71 17
+ 432 148
+ 13092 112
= 13093 1
+ 70 17
+ 69 13095
+ 148 112
+ 432 13097
+ 432 1
= 13098 13099
* 112 6
= 1 13101
mulS 17 1
law 13103
refl 13052
law 13105
subst 13102 13052 13095 13104 13106
refl 13096
law 13108
subst 13100 13095 13052 13107 13109
+ 13092 1
+ 432 13020
= 13111 13112
+ 7182 5
+ 13114 1
+ 7182 8
= 13115 13116
all 13117
spec 23 69 1103
spec 13118 70 13119
spec 13113 17 13120
subst 13094 13096 13053 13110 13121
= 13089 4212
refl 13087
law 13124
subst 13123 68 71 1103 13125
subst 13090 13091 13053 13122 13126
mulS 17 8
law 13128
subst 13086 13087 13053 13127 13129
= 13081 340
addS 5 1
law 13132
refl 13051
law 13134
subst 13131 12137 9 13133 13135
subst 13082 13083 13053 13130 13136
intro 13137
gen 13138
mp 13056 13080 13139
gen 13140
gen 13141
mp 75 13050 13142
intro 13143
= 12928 10686
imp 65 13145
all 13146
= 12934 48
ind 65
= 12940 1
* 0 5
= 1 13151
spec 49 1 1103
refl 48
law 13154
subst 13152 48 0 13153 13155
subst 13150 0 48 13156 12945
mp 13148 13149 13157
= 12975 1
= 12972 1
+ 64 5
* 6 17
= 1 13162
spec 62 1 1103
spec 61 5 13164
refl 10686
law 13166
subst 13163 10686 13161 13165 13167
= 12972 42
refl 12970
law 13170
subst 13169 59 64 1103 13171
subst 13160 13161 10686 13168 13172
subst 13159 12970 10686 13173 12978
intro 13174
gen 13175
mp 13147 13158 13176
gen 13177
mp 67 13144 13178
intro 13179
* 6 193
+ 12928 193
= 13181 13182
imp 61 13183
all 13184
+ 12934 0
= 10805 13186
ind 61
= 10809 1
+ 12940 0
= 1 13190
add0 12934
law 13192
refl 13186
law 13194
subst 13191 13186 12934 13193 13195
subst 1920 12934 13186 13196 12948
subst 13189 0 13186 13197 10813
mp 13187 13188 13198
* 168 6
= 13200 1
+ 9367 168
= 13202 1
+ 60 6
+ 69 5
+ 13205 168
= 13206 1
+ 60 5
s 13208
+ 13205 17
s 13210
= 13211 1
+ 12970 1
s 13213
+ 12972 5
s 13215
= 13216 1
+ 12970 193
+ 12972 6
= 13219 12139
refl 13218
law 13221
subst 13220 12970 12928 12981 13222
= 1 13219
addS 12970 1
law 13225
subst 13224 13218 13214 13226 13222
subst 13217 13218 13182 13223 13227
= 13211 193
+ 13205 1
+ 12986 5
= 13230 13231
+ 524 1
+ 13099 5
= 13233 13234
all 13235
spec 29 59 1103
spec 13236 1 13237
spec 13232 5 13238
refl 13209
law 13240
subst 13229 13208 13213 13239 13241
subst 13212 13214 13182 13228 13242
addS 60 5
law 13244
subst 13207 13209 13182 13243 13245
= 13202 12143
subst 13247 58 60 1103 10933
subst 13203 13204 13182 13246 13248
mulS 6 1
law 13250
subst 13201 10931 13182 13249 13251
intro 13252
gen 13253
mp 13185 13199 13254
gen 13255
mp 63 13180 13256
intro 13257
* 51 193
= 13259 193
imp 56 13260
all 13261
* 51 0
= 13263 0
ind 56
mul0 51
law 13266
mp 13264 13265 13267
* 51 6
= 13269 1
+ 55 51
+ 221 51
= 13272 1
+ 55 0
s 13274
+ 221 0
s 13276
= 13277 1
subst 1825 55 1 1103 1827
= 13277 193
add0 55
law 13281
refl 13275
law 13283
subst 13280 13274 55 13282 13284
subst 13278 1793 193 13279 13285
addS 55 0
law 13287
subst 13273 13275 193 13286 13288
mulS 51 1
law 13290
subst 13270 13271 193 13289 13291
intro 13292
gen 13293
mp 13262 13268 13294
mp 57 13258 13295
intro 13296
= 6553 1
+ 12934 1
+ 12940 5
= 13300 1
= 13300 13
refl 13299
law 13303
subst 13302 12934 0 12945 13304
subst 13301 2 1 12914 13305
mulS 1 0
law 13307
subst 13298 13299 1 13306 13308
gen 13309
mp 54 13297 13310
intro 13311
* 0 193
= 13313 0
imp 49 13314
all 13315
* 0 0
= 13317 0
ind 49
mul0 0
law 13320
mp 13318 13319 13321
* 0 6
= 13323 1
+ 48 0
+ 13151 0
= 13326 1
add0 48
law 13328
subst 13327 48 0 1103 13329
mulS 0 1
law 13331
subst 13324 13325 0 13330 13332
intro 13333
gen 13334
mp 13316 13322 13335
mp 50 13312 13336
intro 13337
= 113 25
imp 13339 5315
= 128 8
= 127 5
imp 13341 13342
all 13343
spec 40 17 1103
spec 13344 5 13345
spec 13340 1 13346
= 135 1
= 12199 1
spec 14 5 1804
subst 13349 13 8 13350 1103
subst 13348 42 8 13351 12235
mp 36 13347 13352
intro 13353
gen 13354
gen 13355
gen 13356
mp 47 13338 13357
intro 13358
+ 17 193
= 13360 12137
imp 13361 37
imp 38 13362
all 13363
= 1811 1809
imp 13365 104
ind 38
subst 12894 1809 1 1815 1103
subst 1927 1811 1 13368 12156
intro 13369
mp 13366 13367 13370
= 12194 9
inj 25 8
law 13373
+ 112 6
= 13375 1
subst 13376 12137 9 13133 1103
= 1 13375
addS 17 1
law 13379
refl 13360
law 13381
subst 13378 13360 12194 13380 13382
subst 12197 13360 9 13377 13383
mp 13372 13374 13384
mp 36 1103 13385
intro 13386
intro 13387
gen 13388
mp 13364 13371 13389
gen 13390
gen 13391
mp 41 13359 13392
intro 13393
+ 112 18
= 13395 1
+ 13009 5
= 13397 1
+ 6511 1
+ 17 112
+ 13400 1
= 13401 7255
spec 6459 17 6460
spec 13402 1 13403
= 13397 13
spec 4213 5 4214
refl 19
law 13407
subst 13405 18 6511 13406 13408
subst 13398 13399 31 13404 13409
= 1 13397
+ 13009 1
= 13412 7254
spec 7279 5 7280
spec 13413 1 13414
subst 13411 19 20 13415 13408
subst 13396 19 31 13410 13416
gen 13417
gen 13418
gen 13419
mp 35 13394 13420
intro 13421
+ 17 13
+ 135 17
= 1 13424
spec 7279 1 7280
spec 6458 5 13426
refl 26
law 13428
subst 13425 26 13423 13427 13429
= 13395 113
refl 20
law 13432
subst 13431 8 13 6768 13433
subst 13396 13423 26 13430 13434
subst 13398 20 26 13435 13415
gen 13436
gen 13437
gen 13438
mp 30 13422 13439
intro 13440
+ 18 193
+ 17 12137
= 13442 13443
imp 21 13444
all 13445
+ 8 0
+ 5 1809
= 13447 13448
ind 21
+ 18 0
= 13451 1
= 18 25
= 1 1811
refl 1809
law 13455
subst 13454 1809 1 1815 13456
refl 8
law 13458
subst 13453 1 1809 13457 13459
add0 8
law 13461
subst 13452 8 13448 13460 13462
mp 13449 13450 13463
+ 13009 6
= 13465 1
s 19
s 13397
= 13468 1
s 20
s 13395
= 13471 1
+ 17 9
+ 112 13084
= 13474 113
= 1 12151
subst 13476 12137 9 13133 12167
refl 13473
law 13478
subst 13475 9 12137 13477 13479
= 1 13474
addS 17 8
law 13482
subst 13481 13473 13470 13483 13479
subst 13472 13473 13443 13480 13484
= 13468 193
refl 13467
law 13487
subst 13486 19 20 1103 13488
subst 13469 13470 13443 13485 13489
addS 18 1
law 13491
subst 13466 13467 13443 13490 13492
intro 13493
gen 13494
mp 13446 13464 13495
gen 13496
gen 13497
mp 24 13441 13498
intro 13499
= 12137 9105
imp 14 13501
all 13502
= 1809 2
ind 14
+ 0 5
= 1 13506
refl 2
law 13508
subst 13507 2 1 12914 13509
subst 12892 1 2 13510 1815
mp 13504 13505 13511
= 13084 1
s 13
= 1 9108
spec 11 1 1103
spec 10 5 13516
subst 13515 9105 13514 13517 9159
= 13084 193
refl 9
law 13520
subst 13519 8 13 1103 13521
subst 13513 13514 9105 13518 13522
subst 12152 9 9105 13523 13133
intro 13524
gen 13525
mp 13503 13512 13526
gen 13527
mp 16 13500 13528
intro 13529
+ 6 193
s 12137
= 13531 13532
imp 10 13533
all 13534
+ 193 0
= 13536 1810
ind 10
+ 6 0
= 13539 1
subst 12091 1 1809 13457 12113
add0 193
law 13542
subst 13540 193 1810 13541 13543
mp 13537 13538 13544
+ 168 6
= 13546 1
s 7
s 9111
= 13549 1
s 9
s 13084
= 13552 193
refl 13551
law 13554
subst 13553 9 12137 13477 13555
= 13549 193
refl 13548
law 13558
subst 13557 7 9 1103 13559
subst 13550 13551 13532 13556 13560
addS 6 1
law 13562
subst 13547 13548 13532 13561 13563
intro 13564
gen 13565
mp 13535 13545 13566
gen 13567
mp 12 13530 13568
intro 13569
+ 0 193
= 13571 193
imp 3 13572
all 13573
+ 0 0
= 13575 0
ind 3
add0 0
law 13578
mp 13576 13577 13579
+ 0 6
= 13581 1
s 2
s 13506
= 13584 193
refl 13583
law 13586
subst 13585 2 1 1103 13587
addS 0 1
law 13589
subst 13582 13583 193 13588 13590
intro 13591
gen 13592
mp 13574 13580 13593
mp 4 13570 13594"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0)))))) :=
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
