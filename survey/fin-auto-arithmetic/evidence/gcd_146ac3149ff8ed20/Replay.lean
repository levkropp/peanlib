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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
= 3 4
imp 13 9
all 14
imp 15 9
= 2 0
imp 17 9
imp 16 18
imp 18 16
imp 20 9
imp 19 21
imp 22 9
imp 12 23
all 24
all 25"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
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
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 96 8
= 20 0
+ 96 20
= 177 11
imp 176 178
imp 175 179
all 180
all 181
all 182
all 183
+ 54 0
= 147 185
all 186
* 1 20
+ 188 0
= 8 189
imp 88 190
all 191
all 192
all 193
v n6
v n5
+ 195 196
= 197 20
+ 111 96
= 199 8
* 195 0
+ 201 111
* 196 0
+ 203 96
+ 202 204
+ 70 8
= 205 206
imp 200 207
imp 198 208
all 209
all 210
all 211
all 212
all 213
all 214
all 215
= 5 20
imp 217 83
all 218
imp 219 83
imp 220 82
= 28 1
imp 222 83
all 223
imp 224 83
imp 225 145
imp 226 83
imp 221 227
imp 228 83
= 0 8
imp 229 230
all 231
all 232
= 10 20
imp 234 83
all 235
imp 236 83
imp 154 237
all 238
all 239
imp 166 83
imp 241 158
all 242
all 243
imp 230 83
imp 245 237
imp 237 245
hyp
s 21
+ 249 0
= 250 21
imp 251 83
all 252
imp 253 83
spec 143 11 248
+ 9 20
+ 256 0
= 257 21
imp 258 83
all 259
imp 260 83
= 250 256
imp 262 83
all 263
imp 264 83
s 177
+ 266 0
+ 130 96
= 267 268
imp 269 83
all 270
imp 271 83
+ 268 0
= 273 8
imp 274 83
all 275
imp 276 83
= 267 8
imp 278 83
all 279
imp 280 83
imp 277 281
imp 272 282
s 199
+ 284 0
= 285 20
imp 286 83
all 287
imp 288 83
= 285 8
imp 290 83
all 291
imp 292 83
imp 92 293
imp 289 294
all 295
+ 147 8
spec 109 12 248
spec 296 297 298
spec 283 11 299
+ 12 1
= 301 297
spec 263 1 248
+ 249 1
= 304 0
* 54 8
+ 306 54
+ 55 307
= 0 256
= 256 0
* 1 8
+ 311 54
+ 55 312
+ 306 1
+ 51 314
+ 313 315
+ 312 314
= 317 307
+ 54 1
= 319 54
+ 188 54
* 54 20
+ 322 1
+ 321 323
+ 322 54
= 324 325
+ 55 321
+ 51 323
+ 327 328
+ 55 325
= 329 330
imp 326 331
imp 320 332
* 1 96
+ 334 54
* 54 96
+ 336 1
+ 335 337
= 338 8
+ 55 335
+ 51 337
+ 340 341
+ 55 8
= 342 343
imp 339 344
imp 320 345
all 346
= 319 20
* 1 111
+ 349 54
* 54 111
+ 351 1
+ 350 352
= 353 8
+ 55 350
+ 51 352
+ 355 356
= 357 206
imp 354 358
imp 348 359
all 360
all 361
* 1 196
+ 363 54
+ 364 96
= 365 8
+ 55 364
+ 51 96
+ 367 368
= 369 206
imp 366 370
imp 348 371
all 372
all 373
all 374
+ 55 111
+ 376 368
= 377 206
imp 200 378
imp 348 379
all 380
all 381
all 382
all 383
+ 54 196
= 385 20
+ 376 204
= 387 206
imp 200 388
imp 386 389
all 390
all 391
all 392
all 393
all 394
spec 215 54 248
spec 395 1 396
spec 384 312 397
spec 375 314 398
spec 362 54 399
spec 347 307 400
spec 333 0 401
spec 3 54 248
mp 320 402 403
+ 1 54
= 405 54
+ 51 54
+ 55 1
+ 407 408
+ 55 54
= 409 410
imp 320 411
imp 406 412
= 319 8
= 409 343
imp 414 415
imp 406 416
all 417
= 405 20
= 409 206
imp 414 420
imp 419 421
all 422
all 423
+ 54 96
= 425 8
+ 55 96
+ 407 427
= 428 206
imp 426 429
imp 419 430
all 431
all 432
all 433
+ 51 111
+ 435 427
= 436 206
imp 200 437
imp 419 438
all 439
all 440
all 441
all 442
+ 1 196
= 444 20
+ 435 204
= 446 206
imp 200 447
imp 445 448
all 449
all 450
all 451
all 452
all 453
spec 215 1 248
spec 454 54 455
spec 443 54 456
spec 434 1 457
spec 424 54 458
spec 418 54 459
spec 413 8 460
spec 6 54 248
mp 406 461 462
mp 320 463 403
mp 318 404 464
= 8 315
= 147 313
+ 306 321
= 9 468
+ 468 0
= 256 470
imp 176 471
imp 469 472
= 130 8
= 96 0
= 268 11
imp 475 476
imp 474 477
all 478
s 96
= 480 8
+ 480 20
= 482 11
imp 176 483
imp 481 484
all 485
all 486
spec 183 147 248
spec 487 8 488
spec 479 313 489
spec 473 315 490
= 9 0
+ 54 8
= 493 0
+ 51 312
+ 311 1
+ 55 496
+ 495 497
+ 312 496
= 499 312
+ 188 1
+ 321 501
= 502 321
+ 51 321
+ 55 501
+ 504 505
= 506 327
imp 503 507
imp 406 508
+ 334 1
+ 335 510
= 511 8
+ 51 335
+ 55 510
+ 513 514
= 515 343
imp 512 516
imp 406 517
all 518
+ 349 1
+ 350 520
= 521 8
+ 51 350
+ 55 520
+ 523 524
= 525 206
imp 522 526
imp 419 527
all 528
all 529
+ 51 364
+ 531 427
= 532 206
imp 366 533
imp 419 534
all 535
all 536
all 537
spec 443 312 456
spec 538 496 539
spec 530 54 540
spec 519 312 541
spec 509 0 542
mp 406 543 462
+ 1 1
= 545 1
+ 51 1
+ 407 547
= 548 407
imp 320 549
imp 546 550
+ 51 8
= 548 552
imp 414 553
imp 546 554
all 555
= 545 20
= 548 206
imp 414 558
imp 557 559
all 560
all 561
+ 407 368
= 563 206
imp 426 564
imp 557 565
all 566
all 567
all 568
+ 435 368
= 570 206
imp 200 571
imp 557 572
all 573
all 574
all 575
all 576
spec 454 1 455
spec 577 54 578
spec 569 1 579
spec 562 1 580
spec 556 54 581
spec 551 8 582
spec 3 1 248
mp 546 583 584
mp 320 585 403
mp 500 544 586
= 0 497
= 54 495
+ 311 321
= 54 590
+ 590 0
= 493 592
imp 88 593
imp 591 594
= 54 8
+ 54 20
= 597 11
imp 176 598
imp 596 599
all 600
all 601
spec 183 54 248
spec 602 0 603
spec 601 495 604
spec 595 497 605
= 54 312
= 54 0
+ 311 0
= 54 609
imp 608 610
spec 193 0 248
spec 192 54 612
spec 611 312 613
= 54 54
= 54 189
imp 608 616
+ 334 0
= 8 618
imp 88 619
all 620
spec 193 8 248
spec 621 54 622
spec 617 54 623
refl 54
law 625
mp 615 624 626
mp 607 614 627
mp 589 606 628
+ 306 501
= 0 630
= 630 0
add0 0
law 633
+ 0 496
+ 8 501
= 636 11
= 501 0
add0 1
law 639
= 501 2
spec 52 8 248
refl 496
law 643
subst 641 311 1 642 644
subst 638 545 1 640 645
refl 635
law 647
subst 637 496 1 646 648
+ 0 501
= 630 650
spec 56 0 248
refl 497
law 653
subst 651 55 0 652 654
subst 632 635 2 649 655
subst 632 2 0 634 656
subst 631 497 0 657 654
mp 588 629 658
subst 494 498 313 587 659
spec 186 0 248
subst 492 185 313 660 661
mp 467 491 662
+ 311 323
= 0 664
= 664 0
+ 1 8
spec 6 8 248
+ 1 314
+ 1 323
= 670 5
= 323 0
+ 8 1
add0 8
law 674
= 323 2
spec 56 8 248
refl 314
law 678
subst 676 306 8 677 679
subst 672 673 8 675 680
refl 669
law 682
subst 671 314 8 681 683
+ 0 323
= 664 685
spec 52 0 248
refl 315
law 688
subst 686 51 1 687 689
subst 666 669 667 684 690
subst 666 667 8 668 691
subst 665 315 8 692 689
mp 466 663 693
subst 310 316 308 465 694
refl 297
law 696
subst 309 297 308 695 697
+ 51 496
+ 308 699
+ 307 496
= 701 307
+ 325 501
= 703 325
+ 51 501
+ 330 705
= 706 330
imp 704 707
imp 320 708
+ 336 54
+ 710 510
= 711 8
+ 55 710
+ 51 510
+ 713 714
= 715 343
imp 712 716
imp 320 717
all 718
+ 351 54
+ 720 520
= 721 8
+ 55 720
+ 51 520
+ 723 724
= 725 206
imp 722 726
imp 348 727
all 728
all 729
* 54 196
+ 731 54
+ 732 96
= 733 8
+ 55 732
+ 735 368
= 736 206
imp 734 737
imp 348 738
all 739
all 740
all 741
spec 384 307 397
spec 742 496 743
spec 730 54 744
spec 719 307 745
spec 709 0 746
mp 320 747 403
+ 410 547
= 749 410
imp 320 750
imp 320 751
= 749 343
imp 414 753
imp 320 754
all 755
= 749 206
imp 414 757
imp 348 758
all 759
all 760
+ 410 368
= 762 206
imp 426 763
imp 348 764
all 765
all 766
all 767
spec 384 54 397
spec 768 1 769
spec 761 54 770
spec 756 54 771
spec 752 8 772
mp 320 773 403
mp 320 774 403
mp 702 748 775
= 1 699
= 12 308
+ 306 325
= 249 779
= 1 0
+ 779 0
= 304 782
imp 781 783
imp 780 784
= 266 8
+ 266 1
= 787 11
imp 781 788
imp 786 789
all 790
= 284 8
+ 284 20
= 793 11
imp 176 794
imp 792 795
all 796
all 797
spec 183 12 248
spec 798 1 799
spec 791 308 800
spec 785 699 801
= 249 0
+ 54 11
+ 54 21
= 805 0
+ 55 314
+ 495 807
+ 55 323
+ 504 809
= 810 330
imp 326 811
imp 406 812
+ 55 337
+ 513 814
= 815 343
imp 339 816
imp 406 817
all 818
+ 55 352
+ 523 820
= 821 206
imp 354 822
imp 419 823
all 824
all 825
spec 538 314 539
spec 826 54 827
spec 819 307 828
spec 813 0 829
mp 406 830 462
mp 318 831 464
= 11 807
= 21 0
= 805 592
imp 834 835
imp 591 836
= 177 0
+ 54 177
= 839 11
imp 838 840
imp 596 841
all 842
spec 602 11 603
spec 843 495 844
spec 837 807 845
mp 589 846 628
+ 315 497
+ 314 496
= 849 314
+ 323 501
= 851 323
+ 328 505
= 853 809
imp 852 854
imp 406 855
+ 337 510
= 857 8
+ 341 514
= 859 343
imp 858 860
imp 406 861
all 862
+ 352 520
= 864 8
+ 356 524
= 866 206
imp 865 867
imp 419 868
all 869
all 870
+ 731 1
+ 872 96
= 873 8
+ 51 872
+ 875 427
= 876 206
imp 874 877
imp 419 878
all 879
all 880
all 881
spec 443 314 456
spec 882 496 883
spec 871 54 884
spec 863 314 885
spec 856 0 886
mp 406 887 462
+ 408 547
= 889 408
imp 546 890
imp 320 891
= 545 8
= 889 343
imp 893 894
imp 320 895
all 896
= 889 206
imp 893 898
imp 348 899
all 900
all 901
+ 1 96
= 903 8
+ 408 368
= 905 206
imp 904 906
imp 348 907
all 908
all 909
all 910
spec 384 1 397
spec 911 1 912
spec 902 54 913
spec 897 1 914
spec 892 8 915
mp 320 916 403
mp 546 917 584
mp 850 888 918
= 20 664
+ 664 0
= 21 921
imp 88 922
imp 920 923
= 111 8
= 117 11
imp 176 926
imp 925 927
all 928
all 929
spec 183 8 248
spec 930 0 931
spec 181 315 932
spec 924 497 933
mp 466 934 693
mp 588 935 658
subst 834 848 807 919 936
mp 833 847 937
subst 806 808 308 832 938
spec 186 11 248
subst 803 804 308 939 940
mp 778 802 941
= 1 496
= 1 609
imp 781 944
spec 192 1 612
spec 945 496 946
= 1 1
= 1 189
imp 781 949
spec 621 1 622
spec 950 1 951
refl 1
law 953
mp 948 952 954
mp 943 947 955
mp 777 942 956
subst 305 700 308 776 957
subst 305 308 297 698 958
mp 302 303 959
intro 960
mp 265 300 961
= 131 96
imp 963 83
all 964
imp 965 83
= 273 119
imp 967 83
all 968
imp 969 83
imp 105 970
imp 966 971
+ 480 0
= 973 111
imp 974 83
all 975
imp 976 83
+ 482 0
+ 111 8
= 978 979
imp 980 83
all 981
imp 982 83
imp 92 983
imp 977 984
all 985
s 111
+ 987 0
= 988 96
imp 989 83
all 990
imp 991 83
+ 987 20
+ 993 0
= 994 119
imp 995 83
all 996
imp 997 83
imp 92 998
imp 992 999
all 1000
all 1001
spec 128 147 248
spec 1002 8 1003
spec 986 8 1004
spec 972 0 1005
mp 237 1006 248
imp 176 105
spec 94 8 248
spec 1008 0 1009
refl 0
law 1011
subst 230 0 8 248 1012
mp 88 1010 1013
mp 92 1007 1014
mp 261 962 1015
mp 254 255 1016
intro 1017
intro 1018
mp 247 248 1019
= 5 96
imp 1021 83
all 1022
imp 1023 83
imp 1024 217
= 97 1
imp 1026 83
all 1027
imp 1028 83
imp 1029 145
imp 1030 83
imp 1025 1031
imp 1032 83
= 0 20
imp 1033 1034
spec 232 8 248
spec 1035 0 1036
= 28 667
imp 1038 83
all 1039
imp 1040 83
+ 667 0
= 1042 20
imp 1043 83
all 1044
imp 1045 83
+ 1 20
+ 1047 0
= 1048 8
imp 1049 83
all 1050
imp 1051 83
= 11 1047
imp 1053 83
all 1054
imp 1055 83
= 667 0
imp 1056 1057
imp 1052 1058
spec 173 5 248
spec 1059 8 1060
= 131 667
imp 1062 83
all 1063
imp 1064 83
imp 1065 83
= 973 8
imp 1067 83
all 1068
imp 1069 83
imp 1070 83
= 11 96
imp 1072 83
all 1073
imp 1074 83
imp 1071 1075
spec 243 8 248
spec 1076 5 1077
+ 20 54
+ 1079 667
s 1080
+ 1081 0
= 1082 1080
imp 1083 83
all 1084
imp 1085 83
+ 8 54
+ 1087 5
spec 143 1088 248
+ 9 130
+ 1090 0
= 1091 1080
imp 1092 83
all 1093
imp 1094 83
= 1082 1090
imp 1096 83
all 1097
imp 1098 83
+ 96 54
+ 1100 1047
s 1101
+ 1102 0
+ 130 480
= 1103 1104
imp 1105 83
all 1106
imp 1107 83
+ 1104 0
= 1109 8
imp 1110 83
all 1111
imp 1112 83
= 1103 8
imp 1114 83
all 1115
imp 1116 83
imp 1113 1117
imp 1108 1118
+ 111 54
+ 1120 903
s 1121
+ 1122 0
= 1123 20
imp 1124 83
all 1125
imp 1126 83
= 1123 8
imp 1128 83
all 1129
imp 1130 83
imp 92 1131
imp 1127 1132
all 1133
+ 147 9
s 1088
spec 109 1136 248
spec 1134 1135 1137
spec 1119 1088 1138
+ 1136 1
= 1140 1135
spec 1097 1 248
+ 1081 1
= 1143 0
s 54
+ 306 1145
+ 55 1146
= 0 1090
= 1090 0
+ 51 307
+ 313 1150
+ 312 307
= 1152 1146
+ 321 325
+ 322 1145
= 1154 1155
+ 51 325
+ 327 1157
+ 55 1155
= 1158 1159
imp 1156 1160
imp 320 1161
+ 335 710
= 1163 8
+ 51 710
+ 340 1165
= 1166 343
imp 1164 1167
imp 320 1168
all 1169
+ 350 720
= 1171 8
+ 51 720
+ 355 1173
= 1174 206
imp 1172 1175
imp 348 1176
all 1177
all 1178
spec 375 307 398
spec 1179 54 1180
spec 1170 1146 1181
spec 1162 0 1182
mp 320 1183 403
+ 54 54
= 1185 1145
+ 407 410
+ 55 1145
= 1187 1188
imp 1186 1189
imp 406 1190
= 1185 8
= 1187 343
imp 1192 1193
imp 406 1194
all 1195
= 1187 206
imp 1192 1197
imp 419 1198
all 1199
all 1200
spec 434 54 457
spec 1201 54 1202
spec 1196 1145 1203
spec 1191 8 1204
mp 406 1205 462
= 1185 0
s 319
= 1208 147
refl 1208
law 1210
subst 1209 319 54 403 1211
addS 54 1
law 1213
subst 1207 1208 1145 1212 1214
mp 1186 1206 1215
mp 1153 1184 1216
= 9 1150
= 130 0
= 1090 470
imp 1219 1220
imp 469 1221
= 480 0
= 1104 11
imp 1223 1224
imp 474 1225
all 1226
spec 487 9 488
spec 1227 313 1228
spec 1222 1150 1229
mp 467 1230 662
= 597 0
+ 495 315
+ 504 328
= 1234 1157
imp 326 1235
imp 546 1236
+ 513 341
= 1238 552
imp 339 1239
imp 546 1240
all 1241
+ 523 356
= 1243 206
imp 354 1244
imp 557 1245
all 1246
all 1247
+ 531 368
= 1249 206
imp 366 1250
imp 557 1251
all 1252
all 1253
all 1254
spec 577 312 578
spec 1255 314 1256
spec 1248 1 1257
spec 1242 307 1258
spec 1237 0 1259
mp 546 1260 584
mp 318 1261 464
= 597 592
imp 176 1263
imp 591 1264
= 425 11
imp 475 1266
imp 596 1267
all 1268
spec 602 8 603
spec 1269 495 1270
spec 1265 315 1271
mp 589 1272 628
mp 466 1273 693
subst 1232 1233 1150 1262 1274
spec 186 8 248
subst 1219 493 1150 1275 1276
mp 1218 1231 1277
subst 1149 1151 1147 1217 1278
refl 1135
law 1280
subst 1148 1135 1147 1279 1281
+ 1147 699
+ 1146 496
= 1284 1146
+ 1155 501
= 1286 1155
+ 1159 705
= 1288 1159
imp 1287 1289
imp 320 1290
+ 336 1145
+ 1292 510
= 1293 8
+ 55 1292
+ 1295 714
= 1296 343
imp 1294 1297
imp 320 1298
all 1299
+ 351 1145
+ 1301 520
= 1302 8
+ 55 1301
+ 1304 724
= 1305 206
imp 1303 1306
imp 348 1307
all 1308
all 1309
+ 731 1145
+ 1311 96
= 1312 8
+ 55 1311
+ 1314 368
= 1315 206
imp 1313 1316
imp 348 1317
all 1318
all 1319
all 1320
spec 384 1146 397
spec 1321 496 1322
spec 1310 54 1323
spec 1300 1146 1324
spec 1291 0 1325
mp 320 1326 403
+ 1145 1
= 1328 1145
+ 1188 547
= 1330 1188
imp 1329 1331
imp 320 1332
= 1328 8
= 1330 343
imp 1334 1335
imp 320 1336
all 1337
= 1330 206
imp 1334 1339
imp 348 1340
all 1341
all 1342
+ 1145 96
= 1344 8
+ 1188 368
= 1346 206
imp 1345 1347
imp 348 1348
all 1349
all 1350
all 1351
spec 384 1145 397
spec 1352 1 1353
spec 1343 54 1354
spec 1338 1145 1355
spec 1333 8 1356
mp 320 1357 403
spec 3 1145 248
mp 1329 1358 1359
mp 1285 1327 1360
= 1136 1147
+ 306 1155
= 1081 1363
+ 1363 0
= 1143 1365
imp 781 1366
imp 1364 1367
= 1102 8
+ 1102 1
= 1370 11
imp 781 1371
imp 1369 1372
all 1373
= 1122 8
+ 1122 20
= 1376 11
imp 176 1377
imp 1375 1378
all 1379
all 1380
spec 183 1136 248
spec 1381 1 1382
spec 1374 1147 1383
spec 1368 699 1384
= 1081 0
+ 54 1088
+ 54 1080
= 1388 0
+ 495 308
+ 504 330
= 1391 1159
imp 1156 1392
imp 406 1393
+ 513 713
= 1395 343
imp 1164 1396
imp 406 1397
all 1398
+ 523 723
= 1400 206
imp 1172 1401
imp 419 1402
all 1403
all 1404
spec 538 307 539
spec 1405 54 1406
spec 1399 1146 1407
spec 1394 0 1408
mp 406 1409 462
mp 1153 1410 1216
= 1088 308
= 1080 0
= 1388 592
imp 1413 1414
imp 591 1415
= 1101 0
+ 54 1101
= 1418 11
imp 1417 1419
imp 596 1420
all 1421
spec 602 1088 603
spec 1422 495 1423
spec 1416 308 1424
mp 589 1425 628
+ 1150 497
+ 1157 505
= 1428 330
imp 704 1429
imp 406 1430
+ 1165 514
= 1432 343
imp 712 1433
imp 406 1434
all 1435
+ 1173 524
= 1437 206
imp 722 1438
imp 419 1439
all 1440
all 1441
+ 51 732
+ 1443 427
= 1444 206
imp 734 1445
imp 419 1446
all 1447
all 1448
all 1449
spec 443 307 456
spec 1450 496 1451
spec 1442 54 1452
spec 1436 307 1453
spec 1431 0 1454
mp 406 1455 462
mp 702 1456 775
= 5 497
= 1087 1150
+ 311 325
= 1079 1460
+ 1460 0
= 1080 1462
imp 1057 1463
imp 1461 1464
= 1100 8
= 1047 0
= 1101 11
imp 1467 1468
imp 1466 1469
all 1470
= 1120 8
+ 1120 20
= 1473 11
imp 176 1474
imp 1472 1475
all 1476
all 1477
spec 183 1087 248
spec 1478 5 1479
spec 1471 1150 1480
spec 1465 497 1481
= 1079 0
+ 315 495
+ 314 312
= 1485 307
+ 323 321
= 1487 325
+ 328 504
= 1489 1157
imp 1488 1490
imp 546 1491
+ 337 335
= 1493 8
+ 341 513
= 1495 552
imp 1494 1496
imp 546 1497
all 1498
+ 352 350
= 1500 8
+ 356 523
= 1502 206
imp 1501 1503
imp 557 1504
all 1505
all 1506
+ 875 368
= 1508 206
imp 874 1509
imp 557 1510
all 1511
all 1512
all 1513
spec 577 314 578
spec 1514 312 1515
spec 1507 1 1516
spec 1499 307 1517
spec 1492 0 1518
mp 546 1519 584
+ 408 407
= 1521 410
imp 406 1522
imp 320 1523
= 405 8
= 1521 343
imp 1525 1526
imp 320 1527
all 1528
= 1521 206
imp 1525 1530
imp 348 1531
all 1532
all 1533
spec 911 54 912
spec 1534 54 1535
spec 1529 54 1536
spec 1524 8 1537
mp 320 1538 403
mp 406 1539 462
mp 1486 1520 1540
= 1079 921
imp 608 1542
imp 920 1543
= 1100 11
imp 608 1545
imp 175 1546
all 1547
spec 930 54 931
spec 1548 315 1549
spec 1544 495 1550
mp 466 1551 693
mp 589 1552 628
subst 1483 1484 1150 1541 1553
mp 1459 1482 1554
+ 699 497
+ 496 496
= 1557 496
+ 501 501
= 1559 501
+ 705 505
= 1561 505
imp 1560 1562
imp 406 1563
+ 510 510
= 1565 8
+ 714 514
= 1567 343
imp 1566 1568
imp 406 1569
all 1570
+ 520 520
= 1572 8
+ 724 524
= 1574 206
imp 1573 1575
imp 419 1576
all 1577
all 1578
+ 363 1
+ 1580 96
= 1581 8
+ 51 1580
+ 1583 427
= 1584 206
imp 1582 1585
imp 419 1586
all 1587
all 1588
all 1589
spec 443 496 456
spec 1590 496 1591
spec 1579 54 1592
spec 1571 496 1593
spec 1564 0 1594
mp 406 1595 462
+ 547 547
= 1597 547
imp 546 1598
imp 546 1599
= 1597 552
imp 893 1601
imp 546 1602
all 1603
= 1597 206
imp 893 1605
imp 557 1606
all 1607
all 1608
+ 547 368
= 1610 206
imp 904 1611
imp 557 1612
all 1613
all 1614
all 1615
spec 577 1 578
spec 1616 1 1617
spec 1609 1 1618
spec 1604 1 1619
spec 1600 8 1620
mp 546 1621 584
mp 546 1622 584
mp 1558 1596 1623
+ 311 501
= 1 1625
+ 1625 0
= 667 1627
imp 88 1628
imp 1626 1629
= 1 8
= 1047 11
imp 176 1632
imp 1631 1633
all 1634
all 1635
spec 183 1 248
spec 1636 0 1637
spec 1635 699 1638
spec 1630 497 1639
mp 777 1640 956
mp 588 1641 658
subst 1057 1556 497 1624 1642
mp 1458 1555 1643
subst 1413 1427 308 1457 1644
mp 1412 1426 1645
subst 1389 1390 1147 1411 1646
spec 186 1088 248
subst 1386 1387 1147 1647 1648
mp 1362 1385 1649
mp 777 1650 956
subst 1144 1283 1147 1361 1651
subst 1144 1147 1135 1282 1652
mp 1141 1142 1653
intro 1654
mp 1099 1139 1655
= 10 1079
imp 1657 83
all 1658
imp 1659 83
= 131 1100
imp 1661 83
all 1662
imp 1663 83
+ 1100 8
= 1109 1665
imp 1666 83
all 1667
imp 1668 83
imp 1070 1669
imp 1664 1670
= 973 1120
imp 1672 83
all 1673
imp 1674 83
+ 1120 8
= 978 1676
imp 1677 83
all 1678
imp 1679 83
imp 92 1680
imp 1675 1681
all 1682
spec 1002 1087 1003
spec 1683 9 1684
spec 1671 5 1685
mp 1660 1686 248
mp 1065 1687 248
mp 1095 1656 1688
mp 1086 1089 1689
intro 1690
mp 1066 1078 1691
mp 1046 1061 1692
s 667
+ 1694 0
= 1695 20
imp 1696 83
all 1697
imp 1698 83
imp 1699 83
s 1047
+ 1701 0
= 1702 8
imp 1703 83
all 1704
imp 1705 83
imp 1706 83
imp 1707 1056
spec 243 5 248
spec 1708 8 1709
+ 8 20
s 1711
+ 1712 0
= 1713 1711
imp 1714 83
all 1715
imp 1716 83
spec 143 16 248
+ 20 1694
+ 1719 0
= 1720 1711
imp 1721 83
all 1722
imp 1723 83
= 1713 1719
imp 1725 83
all 1726
imp 1727 83
+ 20 96
s 1729
+ 1730 0
+ 96 1701
= 1731 1732
imp 1733 83
all 1734
imp 1735 83
+ 1732 0
= 1737 8
imp 1738 83
all 1739
imp 1740 83
= 1731 8
imp 1742 83
all 1743
imp 1744 83
imp 1741 1745
imp 1736 1746
+ 96 111
s 1748
+ 1749 0
= 1750 20
imp 1751 83
all 1752
imp 1753 83
= 1750 8
imp 1755 83
all 1756
imp 1757 83
imp 92 1758
imp 1754 1759
all 1760
s 5
+ 8 1762
s 16
spec 109 1764 248
spec 1761 1763 1765
spec 1747 16 1766
+ 1764 1
= 1768 1763
spec 1726 1 248
+ 1712 1
= 1771 0
= 0 1719
= 1719 0
+ 315 313
+ 328 327
= 1776 330
imp 1488 1777
imp 406 1778
+ 341 340
= 1780 343
imp 1494 1781
imp 406 1782
all 1783
+ 356 355
= 1785 206
imp 1501 1786
imp 419 1787
all 1788
all 1789
spec 882 312 883
spec 1790 54 1791
spec 1784 307 1792
spec 1779 0 1793
mp 406 1794 462
mp 1486 1795 1540
= 1762 313
= 1694 0
= 1719 921
imp 1798 1799
imp 920 1800
= 1701 0
= 1732 11
imp 1802 1803
imp 175 1804
all 1805
spec 930 1762 931
spec 1806 315 1807
spec 1801 313 1808
mp 466 1809 693
+ 54 5
+ 54 667
= 1812 0
= 1812 592
imp 1057 1814
imp 591 1815
+ 54 1047
= 1817 11
imp 1467 1818
imp 596 1819
all 1820
spec 602 5 603
spec 1821 495 1822
spec 1816 497 1823
mp 589 1824 628
mp 1458 1825 1643
subst 1813 498 313 587 1826
spec 186 5 248
subst 1798 1811 313 1827 1828
mp 1797 1810 1829
subst 1774 1775 308 1796 1830
refl 1763
law 1832
subst 1773 1763 308 1831 1833
= 1764 308
= 1712 779
= 1771 782
imp 781 1837
imp 1836 1838
= 1730 8
+ 1730 1
= 1841 11
imp 781 1842
imp 1840 1843
all 1844
= 1749 8
+ 1749 20
= 1847 11
imp 176 1848
imp 1846 1849
all 1850
all 1851
spec 183 1764 248
spec 1852 1 1853
spec 1845 308 1854
spec 1839 699 1855
= 1712 0
+ 54 16
+ 54 1711
= 1859 0
= 16 807
= 1711 0
= 1859 592
imp 1862 1863
imp 591 1864
= 1729 0
+ 54 1729
= 1867 11
imp 1866 1868
imp 596 1869
all 1870
spec 602 16 603
spec 1871 495 1872
spec 1865 807 1873
mp 589 1874 628
+ 497 315
+ 496 314
= 1877 314
+ 501 323
= 1879 323
+ 505 328
= 1881 809
imp 1880 1882
imp 320 1883
+ 510 337
= 1885 8
+ 514 341
= 1887 343
imp 1886 1888
imp 320 1889
all 1890
+ 520 352
= 1892 8
+ 524 356
= 1894 206
imp 1893 1895
imp 348 1896
all 1897
all 1898
+ 55 1580
+ 1900 368
= 1901 206
imp 1582 1902
imp 348 1903
all 1904
all 1905
all 1906
spec 384 496 397
spec 1907 314 1908
spec 1899 54 1909
spec 1891 314 1910
spec 1884 0 1911
mp 320 1912 403
+ 547 408
= 1914 408
imp 546 1915
imp 406 1916
= 1914 343
imp 893 1918
imp 406 1919
all 1920
= 1914 206
imp 893 1922
imp 419 1923
all 1924
all 1925
+ 547 427
= 1927 206
imp 904 1928
imp 419 1929
all 1930
all 1931
all 1932
spec 443 1 456
spec 1933 1 1934
spec 1926 54 1935
spec 1921 1 1936
spec 1917 8 1937
mp 406 1938 462
mp 546 1939 584
mp 1878 1913 1940
= 8 630
+ 630 0
= 1711 1943
imp 176 1944
imp 1942 1945
= 1729 11
imp 475 1947
imp 40 1948
all 1949
spec 183 0 248
spec 182 8 1951
spec 1950 497 1952
spec 1946 315 1953
mp 588 1954 658
mp 466 1955 693
subst 1862 1876 807 1941 1956
mp 1861 1875 1957
subst 1860 808 308 832 1958
spec 186 16 248
subst 1857 1858 308 1959 1960
mp 1835 1856 1961
mp 777 1962 956
subst 1772 700 308 776 1963
subst 1772 308 1763 1834 1964
mp 1769 1770 1965
intro 1966
mp 1728 1767 1967
= 1737 21
imp 1969 83
all 1970
imp 1971 83
imp 1706 1972
imp 101 1973
+ 196 0
= 1975 96
imp 1976 83
all 1977
imp 1978 83
+ 196 20
+ 1980 0
= 1981 119
imp 1982 83
all 1983
imp 1984 83
imp 92 1985
imp 1979 1986
all 1987
all 1988
spec 128 8 248
spec 1989 0 1990
spec 126 1762 1991
spec 1974 8 1992
mp 92 1993 248
mp 1699 1994 248
mp 1724 1968 1995
mp 1717 1718 1996
intro 1997
mp 1700 1710 1998
mp 1041 1693 1999
intro 2000
imp 237 83
spec 243 0 248
spec 242 8 2003
mp 2002 2004 248
mp 92 2001 2005
intro 2006
mp 221 248 2007
= 11 1
imp 2009 83
all 2010
imp 2011 83
spec 173 0 248
spec 172 1 2013
= 185 8
imp 2015 83
all 2016
imp 2017 83
imp 2018 83
imp 2019 2012
spec 243 1 248
spec 2020 0 2021
+ 1079 1
+ 2023 8
s 2024
+ 2025 0
= 2026 2024
imp 2027 83
all 2028
imp 2029 83
+ 1087 1
+ 2031 0
spec 143 2032 248
+ 256 54
+ 2034 0
= 2035 2024
imp 2036 83
all 2037
imp 2038 83
= 2026 2034
imp 2040 83
all 2041
imp 2042 83
+ 1100 1
+ 2044 20
s 2045
+ 2046 0
+ 268 54
= 2047 2048
imp 2049 83
all 2050
imp 2051 83
+ 2048 0
= 2053 8
imp 2054 83
all 2055
imp 2056 83
= 2047 8
imp 2058 83
all 2059
imp 2060 83
imp 2057 2061
imp 2052 2062
+ 1120 1
+ 2064 96
s 2065
+ 2066 0
= 2067 20
imp 2068 83
all 2069
imp 2070 83
= 2067 8
imp 2072 83
all 2073
imp 2074 83
imp 92 2075
imp 2071 2076
all 2077
+ 297 54
s 2032
spec 109 2080 248
spec 2078 2079 2081
spec 2063 2032 2082
+ 2080 1
= 2084 2079
spec 2041 1 248
+ 2025 1
= 2087 0
= 0 2034
= 2034 0
+ 308 495
+ 307 312
= 2092 1146
+ 325 321
= 2094 1155
+ 330 504
= 2096 1159
imp 2095 2097
imp 320 2098
+ 710 335
= 2100 8
+ 713 513
= 2102 343
imp 2101 2103
imp 320 2104
all 2105
+ 720 350
= 2107 8
+ 723 523
= 2109 206
imp 2108 2110
imp 348 2111
all 2112
all 2113
spec 742 312 743
spec 2114 54 2115
spec 2106 1146 2116
spec 2099 0 2117
mp 320 2118 403
+ 410 407
= 2120 1188
imp 1186 2121
imp 320 2122
= 2120 343
imp 1192 2124
imp 320 2125
all 2126
= 2120 206
imp 1192 2128
imp 348 2129
all 2130
all 2131
spec 768 54 769
spec 2132 54 2133
spec 2127 1145 2134
spec 2123 8 2135
mp 320 2136 403
mp 1186 2137 1215
mp 2093 2119 2138
= 297 308
= 256 779
= 2034 782
imp 608 2142
imp 2141 2143
= 268 8
= 2048 11
imp 608 2146
imp 2145 2147
all 2148
+ 480 111
= 2150 8
+ 2150 20
= 2152 11
imp 176 2153
imp 2151 2154
all 2155
all 2156
spec 183 297 248
spec 2157 54 2158
spec 2149 308 2159
spec 2144 495 2160
mp 2140 2161 695
= 319 0
+ 495 699
+ 504 705
= 2165 504
imp 503 2166
imp 546 2167
+ 513 714
= 2169 552
imp 512 2170
imp 546 2171
all 2172
+ 523 724
= 2174 206
imp 522 2175
imp 557 2176
all 2177
all 2178
spec 1255 496 1256
spec 2179 1 2180
spec 2173 312 2181
spec 2168 0 2182
mp 546 2183 584
mp 500 2184 586
= 319 592
imp 781 2186
imp 591 2187
= 319 11
imp 781 2189
imp 596 2190
all 2191
spec 602 1 603
spec 2192 495 2193
spec 2188 699 2194
mp 589 2195 628
mp 777 2196 956
subst 2163 2164 495 2185 2197
spec 186 1 248
subst 608 319 495 2198 2199
mp 589 2162 2200
subst 2090 2091 1147 2139 2201
refl 2079
law 2203
subst 2089 2079 1147 2202 2204
= 2080 1147
= 2025 1363
= 2087 1365
imp 781 2208
imp 2207 2209
= 2046 8
+ 2046 1
= 2212 11
imp 781 2213
imp 2211 2214
all 2215
= 2066 8
+ 2066 20
= 2218 11
imp 176 2219
imp 2217 2220
all 2221
all 2222
spec 183 2080 248
spec 2223 1 2224
spec 2216 1147 2225
spec 2210 699 2226
= 2025 0
+ 54 2032
+ 54 2024
= 2230 0
= 2032 308
= 2024 0
= 2230 592
imp 2233 2234
imp 591 2235
= 2045 0
+ 54 2045
= 2238 11
imp 2237 2239
imp 596 2240
all 2241
spec 602 2032 603
spec 2242 495 2243
spec 2236 308 2244
mp 589 2245 628
= 2031 1150
= 2023 1460
= 2024 1462
imp 88 2249
imp 2248 2250
= 2044 8
= 2045 11
imp 176 2253
imp 2252 2254
all 2255
= 2064 8
+ 2064 20
= 2258 11
imp 176 2259
imp 2257 2260
all 2261
all 2262
spec 183 2031 248
spec 2263 0 2264
spec 2256 1150 2265
spec 2251 497 2266
= 2023 0
+ 1150 699
+ 1157 705
= 2270 1157
imp 704 2271
imp 546 2272
+ 1165 714
= 2274 552
imp 712 2275
imp 546 2276
all 2277
+ 1173 724
= 2279 206
imp 722 2280
imp 557 2281
all 2282
all 2283
+ 1443 368
= 2285 206
imp 734 2286
imp 557 2287
all 2288
all 2289
all 2290
spec 577 307 578
spec 2291 496 2292
spec 2284 1 2293
spec 2278 307 2294
spec 2273 0 2295
mp 546 2296 584
mp 702 2297 775
= 2023 1462
imp 781 2299
imp 1461 2300
= 2044 11
imp 781 2302
imp 1466 2303
all 2304
spec 1478 1 1479
spec 2305 1150 2306
spec 2301 699 2307
mp 1459 2308 1554
mp 777 2309 956
subst 2268 2269 1150 2298 2310
mp 2247 2267 2311
mp 588 2312 658
subst 2233 1427 308 1457 2313
mp 2232 2246 2314
subst 2231 1390 1147 1411 2315
spec 186 2032 248
subst 2228 2229 1147 2316 2317
mp 2206 2227 2318
mp 777 2319 956
subst 2088 1283 1147 1361 2320
subst 2088 1147 2079 2205 2321
mp 2085 2086 2322
intro 2323
mp 2043 2083 2324
= 257 2023
imp 2326 83
all 2327
imp 2328 83
= 273 2044
imp 2330 83
all 2331
imp 2332 83
+ 2044 8
= 2053 2334
imp 2335 83
all 2336
imp 2337 83
imp 2018 2338
imp 2333 2339
+ 2150 0
= 2341 2064
imp 2342 83
all 2343
imp 2344 83
+ 2152 0
+ 2064 8
= 2346 2347
imp 2348 83
all 2349
imp 2350 83
imp 92 2351
imp 2345 2352
all 2353
+ 987 196
+ 2355 0
= 2356 96
imp 2357 83
all 2358
imp 2359 83
+ 2355 20
+ 2361 0
= 2362 119
imp 2363 83
all 2364
imp 2365 83
imp 92 2366
imp 2360 2367
all 2368
all 2369
spec 128 297 248
spec 2370 2031 2371
spec 2354 54 2372
spec 2340 0 2373
= 273 1665
imp 2375 83
all 2376
imp 2377 83
imp 105 2378
imp 1664 2379
spec 1683 8 1684
spec 2380 1 2381
mp 1660 2382 248
mp 225 2383 248
mp 2329 2374 2384
mp 2018 2385 248
mp 2039 2325 2386
mp 2030 2033 2387
intro 2388
mp 2019 2022 2389
mp 2012 2014 2390
= 10 1
imp 2392 83
all 2393
imp 2394 83
imp 2395 83
spec 242 1 2003
= 185 1
imp 2398 83
all 2399
imp 2400 83
spec 143 1 248
= 185 9
imp 2403 83
all 2404
imp 2405 83
= 185 130
imp 2407 83
all 2408
imp 2409 83
imp 166 2018
imp 2410 2411
= 185 20
imp 2413 83
all 2414
imp 2415 83
imp 92 2018
imp 2416 2417
all 2418
spec 109 54 248
spec 2419 147 2420
spec 2412 1 2421
= 185 147
spec 2404 0 248
= 0 9
refl 147
law 2426
subst 2425 147 313 662 2427
mp 589 606 2200
mp 588 2429 658
subst 494 498 313 587 2430
subst 494 313 147 2428 2431
mp 2423 2424 2432
intro 2433
mp 2406 2422 2434
mp 2395 2435 248
mp 2401 2402 2436
intro 2437
mp 2396 2397 2438
mp 86 2391 2439
intro 2440
mp 226 2008 2441
intro 2442
mp 229 1037 2443
mp 230 248 2444
intro 2445
dne 2446
intro 2447
mp 246 1020 2448
intro 2449
intro 2450
gen 2451
gen 2452
intro 2453
imp 158 83
spec 239 0 248
spec 238 8 2456
mp 2455 2457 248
mp 166 248 2458
intro 2459
dne 2460
intro 2461
gen 2462
gen 2463
mp 244 2454 2464
intro 2465
spec 169 0 248
spec 168 8 2467
imp 105 83
imp 2469 1075
spec 160 8 248
spec 2470 0 2471
mp 154 2472 248
mp 158 2468 2473
mp 92 248 1014
intro 2475
mp 245 2474 2476
intro 2477
gen 2478
gen 2479
mp 240 2466 2480
intro 2481
mp 221 248 248
intro 2483
intro 2484
mp 228 248 2485
intro 2486
dne 2487
spec 86 8 248
mp 220 2488 2489
= 0 667
spec 6 0 248
refl 5
law 2493
subst 2491 5 0 2492 2494
subst 88 5 8 2490 2495
intro 2496
gen 2497
gen 2498
mp 233 2482 2499
intro 2500
v n7
* 2502 8
+ 2503 196
* 195 8
+ 2505 111
+ 2504 2506
= 2507 0
* 197 0
+ 2509 199
+ 2502 195
* 2511 8
+ 196 111
+ 2512 2513
= 2514 0
+ 70 199
* 96 8
+ 2517 2513
+ 2517 0
= 2518 2519
refl 2516
law 2521
subst 2520 199 8 248 2522
+ 64 2513
= 2514 2524
refl 2510
law 2526
subst 2525 197 20 248 2527
subst 2515 2516 206 2523 2528
* 0 196
* 0 195
+ 2531 1748
+ 2530 2532
= 0 2514
+ 2530 2531
+ 2535 1748
* 8 195
* 8 2502
+ 2537 2538
+ 2539 0
+ 2538 0
+ 2537 2541
= 2540 2542
* 20 2502
+ 2544 8
+ 2545 0
+ 2544 11
= 2546 2547
all 2548
spec 26 2530 248
spec 2549 2531 2550
spec 2543 1748 2551
+ 2535 199
+ 2539 2513
= 2554 2540
+ 0 196
= 1975 2556
spec 18 111 248
spec 2557 96 2558
refl 2553
law 2560
subst 2555 199 1748 2559 2561
+ 0 2513
= 2514 2563
= 2512 0
+ 196 195
* 2566 0
+ 195 2502
* 2568 8
= 2569 0
+ 203 201
+ 2505 2503
= 2572 0
+ 2530 201
+ 2537 2503
+ 2537 0
= 2575 2576
* 2502 0
* 0 2502
= 2578 2579
spec 66 195 248
spec 2580 0 2581
refl 2574
law 2583
subst 2577 201 2531 2582 2584
+ 0 2503
= 2572 2586
= 201 2531
spec 66 196 248
spec 2588 0 2589
refl 2571
law 2591
subst 2587 203 2530 2590 2592
subst 2573 2574 2535 2585 2593
* 2568 0
+ 201 2578
= 2595 2596
+ 2502 8
* 2598 0
+ 2578 59
= 2599 2600
all 2601
spec 80 196 248
spec 2602 195 2603
spec 2597 0 2604
subst 2570 2571 2535 2594 2605
= 2512 64
+ 2502 0
+ 0 2502
= 2608 2609
spec 18 195 248
spec 2610 196 2611
refl 2509
law 2613
subst 2607 197 2566 2612 2614
subst 2565 2567 2535 2606 2615
subst 2564 2509 2535 2616 2527
subst 2515 2553 2536 2562 2617
subst 2515 2536 2533 2552 2618
subst 2534 2510 2533 2619 2527
+ 2531 111
+ 2530 96
+ 2621 2622
+ 2538 196
+ 2537 111
+ 2624 2625
= 2626 0
+ 2530 1748
+ 2531 2628
+ 2538 2576
= 2630 2542
v n8
* 20 2632
+ 2633 11
+ 2633 0
+ 8 2635
= 2634 2636
all 2637
spec 37 2531 248
spec 2638 2530 2639
spec 2631 1748 2640
+ 111 2622
+ 2531 2642
+ 196 2625
+ 2538 2644
= 2645 2541
= 2644 0
+ 2530 199
+ 2537 2513
= 2649 2576
refl 2648
law 2651
subst 2650 199 1748 2559 2652
+ 196 2576
+ 2537 1975
= 2654 2655
+ 195 11
+ 195 0
+ 8 2658
= 2657 2659
all 2660
spec 37 111 248
spec 2661 2530 2662
spec 2656 96 2663
subst 2647 2648 2628 2653 2664
refl 2643
law 2666
subst 2646 2642 2628 2665 2667
+ 2624 0
+ 2538 1975
= 2669 2670
+ 2633 8
+ 2672 0
= 2673 2634
all 2674
spec 26 2531 248
spec 2675 111 2676
spec 2671 2622 2677
subst 2627 2643 2629 2668 2678
subst 2627 2629 2533 2641 2679
+ 2621 204
+ 2624 2506
= 2682 2669
+ 0 111
= 2506 2684
refl 204
law 2686
subst 2685 203 2530 2590 2687
refl 2681
law 2689
subst 2683 204 2622 2688 2690
+ 0 2506
= 2507 2692
= 2504 2556
refl 202
law 2695
subst 2694 201 2531 2582 2696
refl 205
law 2698
subst 2693 202 2621 2697 2699
subst 2508 2681 2623 2691 2700
subst 2508 2623 2533 2680 2701
subst 2508 2533 2510 2620 2702
subst 2508 2510 206 2529 2703
intro 2704
intro 2705
gen 2706
gen 2707
gen 2708
gen 2709
gen 2710
gen 2711
gen 2712
mp 216 2501 2713
intro 2714
+ 334 8
= 0 2716
= 2716 0
= 2716 16
spec 52 20 248
refl 189
law 2721
subst 2719 188 1 2720 2722
subst 2718 5 0 2492 2723
subst 2717 189 0 2724 2722
subst 176 0 189 2725 248
intro 2726
gen 2727
gen 2728
gen 2729
mp 194 2715 2730
intro 2731
+ 0 54
spec 18 0 248
spec 17 54 2734
= 0 1087
= 1087 0
s 2
s 673
= 2739 147
refl 2738
law 2741
subst 2740 2 0 634 2742
addS 0 1
law 2744
subst 2737 2738 147 2743 2745
refl 2733
law 2747
subst 2736 2733 147 2746 2748
subst 492 2733 185 2735 2749
gen 2750
mp 187 2732 2751
intro 2752
= 199 0
= 1729 28
refl 1711
law 2756
subst 2755 20 0 248 2757
+ 0 96
= 199 2759
refl 177
law 2761
subst 2760 96 8 248 2762
subst 2754 1711 11 2758 2763
intro 2764
intro 2765
gen 2766
gen 2767
gen 2768
gen 2769
mp 184 2753 2770
intro 2771
= 131 20
imp 2773 83
all 2774
imp 2775 83
spec 143 8 248
= 973 20
imp 2778 83
all 2779
imp 2780 83
imp 92 1070
imp 2781 2782
= 988 20
imp 2784 83
all 2785
imp 2786 83
= 988 8
imp 2788 83
all 2789
imp 2790 83
imp 92 2791
imp 2787 2792
all 2793
spec 109 9 248
spec 2794 0 2795
spec 2783 8 2796
imp 176 83
imp 2798 1070
imp 105 2799
spec 169 8 248
spec 2800 0 2801
mp 92 2802 248
mp 162 2803 248
mp 166 2797 2804
mp 158 2805 248
mp 2776 2777 2806
intro 2807
dne 2808
intro 2809
intro 2810
gen 2811
gen 2812
mp 174 2772 2813
intro 2814
spec 152 0 248
mp 146 2816 248
spec 990 0 248
+ 987 8
= 2819 0
= 0 96
= 0 117
refl 119
law 2823
subst 2822 119 20 248 2824
refl 20
law 2826
subst 2821 20 119 2825 2827
= 2819 112
refl 8
law 2830
subst 1034 8 147 248 2831
+ 54 2759
+ 96 147
+ 111 9
= 0 2835
= 2835 0
+ 96 185
+ 111 493
= 2839 0
+ 54 97
+ 54 979
= 2842 185
= 112 2684
spec 18 96 248
spec 2844 0 2845
refl 2841
law 2847
subst 2843 97 2759 2846 2848
+ 111 185
+ 54 112
= 2850 2851
+ 196 11
+ 8 1975
= 2853 2854
all 2855
spec 37 96 248
spec 2856 54 2857
spec 2852 0 2858
subst 2840 2841 2833 2849 2859
= 2835 112
refl 2834
law 2862
subst 2861 147 185 2750 2863
subst 2837 2838 2833 2860 2864
subst 2836 2834 2833 2865 2863
+ 425 0
+ 54 111
+ 2868 8
= 2869 0
+ 2868 0
= 2871 2851
+ 493 0
= 2873 804
all 2874
spec 26 54 248
spec 2875 96 2876
spec 2872 0 2877
subst 2870 2841 2833 2849 2878
= 2819 16
= 987 0
spec 2844 54 2845
= 0 1120
= 1120 0
+ 96 1
s 2885
+ 111 1
s 2887
= 2888 147
add0 96
law 2890
refl 2886
law 2892
subst 2889 2885 96 2891 2893
addS 96 1
law 2895
subst 2884 2886 480 2894 2896
refl 1100
law 2898
subst 2883 1100 480 2897 2899
subst 2881 1100 425 2882 2900
refl 973
law 2902
subst 2880 480 425 2901 2903
subst 2820 2867 2833 2879 2904
subst 2820 2833 2834 2866 2905
subst 2829 147 8 2832 2906
subst 2820 119 20 2828 2907
mp 2778 2818 2908
intro 2909
mp 992 248 2910
intro 2911
gen 2912
mp 150 2817 2913
intro 2914
dne 2915
mp 2781 248 2916
intro 2917
= 96 97
subst 230 0 1 248 1012
= 0 2885
+ 20 1
add0 20
law 2923
refl 2922
law 2925
subst 2921 2922 20 2924 2926
subst 2919 1 0 2920 2927
subst 475 28 8 248 2928
mp 40 248 2929
intro 2930
dne 2931
mp 2781 248 2932
intro 2933
mp 146 2918 2934
intro 2935
dne 2936
mp 2781 248 2937
intro 2938
gen 2939
mp 91 248 2940
intro 2941
dne 2942
intro 2943
intro 2944
gen 2945
gen 2946
mp 170 2815 2947
intro 2948
= 11 130
imp 2950 83
all 2951
imp 2952 83
imp 241 2953
all 2954
imp 160 2955
all 2956
imp 86 83
imp 2958 2012
all 2959
ind 160
spec 86 0 248
mp 86 248 2962
intro 2963
dne 2964
intro 2965
gen 2966
mp 2960 2961 2967
= 28 480
imp 2969 83
all 2970
imp 2971 83
= 11 987
imp 2973 83
all 2974
imp 2975 83
spec 137 0 248
spec 136 20 2977
= 112 8
imp 2979 83
all 2980
imp 2981 83
imp 2982 83
= 11 111
imp 2984 83
all 2985
imp 2986 83
imp 2983 2987
spec 2988 0 248
= 988 9
imp 2990 83
all 2991
imp 2992 83
imp 2982 2993
spec 137 20 248
spec 2994 0 2995
mp 105 2996 248
subst 2791 147 8 2832 2997
mp 2781 248 2998
intro 2999
mp 2469 2989 3000
mp 1075 2978 3001
subst 2976 147 8 2832 3002
mp 2972 248 3003
intro 3004
gen 3005
mp 150 2817 3006
intro 3007
dne 3008
mp 2953 248 3009
intro 3010
= 11 480
imp 3012 83
all 3013
imp 3014 83
spec 86 9 248
subst 3015 1 0 2920 3016
mp 2953 248 3017
intro 3018
mp 146 3011 3019
intro 3020
dne 3021
intro 3022
gen 3023
intro 3024
gen 3025
mp 2957 2968 3026
mp 161 2949 3027
intro 3028
= 147 1
imp 3030 83
= 9 147
imp 3032 83
all 3033
imp 3034 83
imp 3031 3035
imp 152 3036
all 3037
imp 948 83
= 1 147
imp 3040 83
all 3041
imp 3042 83
imp 3039 3043
ind 152
mp 948 248 954
intro 3046
dne 3047
intro 3048
mp 3044 3045 3049
= 147 147
spec 3033 0 248
mp 3051 3052 2427
intro 3053
intro 3054
intro 3055
gen 3056
mp 3038 3050 3057
mp 153 3029 3058
intro 3059
nz 0
law 3061
+ 8 147
= 3063 673
+ 0 9
= 3065 2
= 9 1
imp 3066 3067
+ 0 130
= 3069 16
imp 3070 474
all 3071
spec 49 147 248
spec 3072 1 3073
spec 3068 8 3074
+ 20 9
= 3076 0
+ 130 8
= 3078 0
= 0 2922
refl 673
law 3081
subst 3080 673 8 675 3082
subst 3079 8 673 3083 248
= 0 3078
+ 597 8
= 3086 0
= 805 185
= 28 45
spec 18 8 248
spec 3089 0 3090
refl 804
law 3092
subst 3088 11 16 3091 3093
+ 597 0
+ 54 28
= 3095 3096
spec 2875 8 2876
spec 3097 0 3098
subst 3087 804 1858 3094 3099
= 3078 16
spec 3089 54 3090
= 0 1079
s 2922
= 3104 147
refl 2739
law 3106
subst 3105 673 8 675 3107
addS 8 1
law 3109
subst 1483 2739 9 3108 3110
refl 1087
law 3112
subst 3103 1087 9 3111 3113
subst 1219 1087 493 3102 3114
refl 10
law 3116
subst 3101 9 493 3115 3117
subst 3079 2873 1858 3100 3118
subst 3085 10 1858 3119 3117
+ 8 185
+ 20 493
= 3122 0
+ 20 185
= 3124 3096
+ 96 11
+ 8 97
= 3126 3127
all 3128
spec 37 8 248
spec 3129 54 3130
spec 3125 0 3131
subst 3123 804 1858 3094 3132
= 3076 28
refl 3063
law 3135
subst 3134 147 185 2750 3136
subst 3077 3121 1858 3133 3137
subst 3077 1858 10 3120 3138
subst 3077 10 673 3084 3139
mp 3064 3075 3140
mp 3030 3062 3141
mp 83 248 3142
intro 3143
gen 3144
mp 141 248 3145
intro 3146
dne 3147
intro 3148
gen 3149
mp 144 3060 3150
intro 3151
= 973 130
imp 3153 83
all 3154
imp 3155 83
spec 3154 0 248
+ 480 8
= 3158 147
= 0 119
refl 28
law 3161
subst 3160 28 8 248 3162
subst 1034 8 28 3163 2831
= 3158 0
+ 54 45
s 28
s 119
= 0 3168
= 3168 0
+ 45 54
+ 8 96
+ 3172 54
= 3173 0
+ 0 597
= 3121 804
spec 37 0 248
spec 36 54 3177
spec 3176 20 3178
+ 0 1079
+ 8 1100
= 3181 11
= 97 2759
spec 18 20 248
spec 3183 54 3184
refl 3180
law 3186
subst 3182 1079 597 3185 3187
+ 3172 0
= 3189 3127
spec 26 0 248
spec 25 20 3191
spec 3190 54 3192
subst 3174 3180 3175 3188 3193
subst 3174 3175 3166 3179 3194
s 45
= 0 3173
+ 45 1
s 3198
+ 3172 1
s 3200
= 3201 147
add0 45
law 3203
refl 3199
law 3205
subst 3202 3198 45 3204 3206
addS 45 1
law 3208
subst 3174 3199 3196 3207 3209
refl 3171
law 3211
subst 3197 3171 3196 3210 3212
= 3168 147
spec 3183 0 3184
refl 3167
law 3216
subst 3214 28 45 3215 3217
subst 3170 3196 3171 3213 3218
subst 3170 3171 3166 3195 3219
subst 3169 3167 3166 3220 3217
+ 425 8
= 3222 0
+ 54 119
= 3224 185
refl 3096
law 3226
subst 3225 28 45 3215 3227
= 2867 2841
spec 2875 20 2876
spec 3229 0 3230
subst 3223 3096 3166 3228 3231
= 3158 16
= 0 1100
= 1100 0
= 2886 147
refl 3104
law 3237
subst 3236 2922 20 2924 3238
addS 20 1
law 3240
subst 3235 3104 130 3239 3241
refl 1079
law 3243
subst 3234 1079 130 3242 3244
subst 1223 1079 597 3185 3245
refl 131
law 3247
subst 3233 130 597 3246 3248
subst 3165 3095 3166 3232 3249
subst 3165 3166 3167 3221 3250
subst 3159 28 8 3164 3251
mp 132 3157 3252
intro 3253
mp 3156 248 3254
intro 3255
gen 3256
mp 91 248 3257
intro 3258
dne 3259
intro 3260
gen 3261
gen 3262
mp 138 3152 3263
intro 3264
+ 196 96
+ 3266 0
= 3267 117
imp 3268 83
all 3269
imp 3270 83
+ 195 111
+ 3272 0
= 3273 3266
imp 3274 83
all 3275
imp 3276 83
+ 3266 11
= 3278 117
spec 3275 11 248
+ 3272 21
= 3281 2759
+ 196 8
= 0 196
+ 195 20
= 0 3285
refl 3283
law 3287
subst 3286 3283 111 248 3288
refl 111
law 3290
subst 3284 111 3283 3289 3291
+ 3285 0
= 3281 3293
= 0 979
refl 97
law 3296
subst 3295 97 20 248 3297
subst 2821 20 97 3298 2827
= 3281 0
+ 96 196
+ 8 3301
+ 0 3302
+ 3283 97
+ 3285 979
= 0 3305
= 3305 0
+ 8 196
+ 3308 2759
+ 20 195
+ 8 111
+ 3310 3311
= 3312 0
+ 0 3301
+ 8 3314
spec 3129 0 3130
spec 35 3301 3316
+ 196 2759
+ 8 3318
+ 195 3311
+ 20 3320
= 3321 28
= 3320 0
+ 0 3266
+ 8 3272
= 3325 11
+ 0 195
= 2658 3327
spec 18 196 248
spec 3328 96 3329
refl 3324
law 3331
subst 3326 3266 3301 3330 3332
+ 2502 11
+ 8 2608
= 3334 3335
all 3336
spec 37 196 248
spec 3337 0 3338
spec 2660 96 3339
subst 3323 3324 3314 3333 3340
refl 3319
law 3342
subst 3322 3318 3314 3341 3343
+ 3310 0
+ 20 2658
= 3345 3346
+ 119 0
= 3348 3126
all 3349
spec 26 8 248
spec 3350 196 3351
spec 3347 2759 3352
subst 3313 3319 3315 3344 3353
subst 3313 3315 3303 3317 3354
+ 3308 97
+ 3310 979
= 3357 3345
refl 3356
law 3359
subst 3358 97 2759 2846 3360
+ 0 979
= 3305 3362
spec 3328 8 3329
refl 3304
law 3365
subst 3363 3283 3308 3364 3366
subst 3307 3356 3309 3361 3367
subst 3307 3309 3303 3355 3368
subst 3306 3304 3303 3369 3366
+ 3301 16
+ 111 195
+ 3372 1711
= 3373 0
+ 0 3308
+ 96 3375
+ 8 3310
+ 111 3377
= 3378 0
+ 96 3308
+ 0 3380
+ 111 3310
+ 8 3382
= 3383 11
+ 111 28
+ 20 112
= 3385 3386
spec 2856 8 2857
spec 3387 196 3388
refl 3381
law 3390
subst 3384 3380 3302 3389 3391
+ 111 11
+ 8 112
= 3393 3394
spec 2856 0 2857
spec 3395 3308 3396
subst 3379 3381 3303 3392 3397
+ 196 16
+ 96 3399
+ 195 1711
+ 111 3401
= 3402 112
= 3401 0
+ 0 3283
+ 8 3285
= 3406 11
refl 3405
law 3408
subst 3407 3283 3308 3364 3409
spec 2660 8 3339
subst 3404 3405 3375 3410 3411
refl 3400
law 3413
subst 3403 3399 3375 3412 3414
+ 3372 0
+ 111 2658
= 3416 3417
+ 3283 0
= 3419 2853
all 3420
spec 26 96 248
spec 3421 196 3422
spec 3418 16 3423
subst 3374 3400 3376 3415 3424
subst 3374 3376 3303 3398 3425
+ 3301 11
+ 3372 21
= 3428 3416
refl 3427
law 3430
subst 3429 11 16 3091 3431
+ 0 21
= 3281 3433
refl 3278
law 3435
subst 3434 3266 3301 3330 3436
subst 3300 3427 3371 3432 3437
subst 3300 3371 3303 3426 3438
subst 3300 3303 3304 3370 3439
subst 3294 97 20 3299 3440
subst 3282 3283 111 3292 3441
mp 3279 3280 3442
intro 3443
mp 3277 248 3444
intro 3445
gen 3446
mp 100 248 3447
intro 3448
dne 3449
mp 3271 248 3450
intro 3451
gen 3452
mp 115 248 3453
intro 3454
dne 3455
intro 3456
intro 3457
gen 3458
gen 3459
gen 3460
gen 3461
mp 129 3265 3462
intro 3463
= 112 20
imp 3465 83
all 3466
imp 3467 83
= 3393 20
spec 1977 11 248
+ 196 21
= 3471 0
= 3471 16
= 0 111
= 0 1980
refl 979
law 3476
subst 3475 979 96 248 3477
refl 96
law 3479
subst 3474 96 979 3478 3480
+ 0 3311
+ 979 0
+ 1980 8
= 0 3484
= 3484 0
+ 3311 0
+ 20 196
+ 3488 8
= 3489 0
+ 8 2684
spec 35 111 3316
+ 20 3283
= 3493 28
spec 2557 0 2558
refl 3394
law 3496
subst 3494 112 2684 3495 3497
+ 3488 0
+ 20 1975
= 3499 3500
spec 3350 111 3351
spec 3501 0 3502
subst 3490 3394 3491 3498 3503
subst 3490 3491 3482 3492 3504
= 3484 16
spec 2557 8 2558
refl 3483
law 3508
subst 3506 979 3311 3507 3509
subst 3486 3487 3482 3505 3510
subst 3485 3483 3482 3511 3509
+ 111 16
+ 196 1711
= 3514 0
+ 8 1980
= 3516 11
refl 3362
law 3518
subst 3517 979 3311 3507 3519
spec 2661 0 2662
spec 2855 8 3521
subst 3515 3362 3482 3520 3522
= 3471 1975
refl 3393
law 3525
subst 3524 11 16 3091 3526
subst 3472 3513 3482 3523 3527
subst 3472 3482 3483 3512 3528
subst 3473 979 96 3481 3529
subst 3472 97 20 3299 3530
mp 3469 3470 3531
intro 3532
mp 1979 248 3533
intro 3534
gen 3535
mp 100 248 3536
intro 3537
dne 3538
mp 3468 248 3539
intro 3540
gen 3541
mp 100 248 3542
intro 3543
dne 3544
intro 3545
intro 3546
gen 3547
gen 3548
gen 3549
mp 110 3464 3550
intro 3551
= 673 0
spec 90 1 248
= 2922 0
subst 3555 8 0 248 675
mp 3553 3554 3556
intro 3557
intro 3558
gen 3559
gen 3560
mp 95 3552 3561
intro 3562
spec 84 0 248
mp 6 3564 2492
intro 3565
gen 3566
mp 87 3563 3567
intro 3568
* 177 8
= 3570 0
* 0 21
* 8 177
= 3573 0
* 0 20
+ 3575 64
* 8 96
* 8 20
+ 3577 3578
= 3579 0
+ 70 64
+ 2517 3578
= 3582 2519
spec 66 0 248
spec 65 8 3584
refl 3581
law 3586
subst 3583 64 59 3585 3587
+ 0 3578
= 3579 3589
spec 65 20 3584
refl 3576
law 3592
subst 3590 3575 70 3591 3593
subst 3580 3581 77 3588 3594
* 8 97
+ 3577 59
= 3596 3597
spec 74 0 248
spec 73 20 3599
spec 3598 8 3600
subst 3574 3576 77 3595 3601
* 177 0
* 0 177
= 3603 3604
spec 66 21 248
spec 3605 0 3606
subst 3571 3572 77 3602 3607
gen 3608
gen 3609
gen 3610
mp 81 3569 3611
intro 3612
* 20 3063
* 20 147
+ 69 3615
= 3614 3616
imp 72 3617
all 3618
* 8 2
* 8 1
+ 59 3621
= 3620 3622
ind 72
* 20 673
= 3625 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3629 3630
* 20 1
= 0 3632
mul0 8
law 3634
refl 3621
law 3636
subst 3633 3621 1 3635 3637
refl 3628
law 3639
subst 3631 1 3621 3638 3640
= 0 3629
add0 59
law 3643
subst 3642 3628 59 3644 3640
subst 3627 3628 3622 3641 3645
= 3625 70
refl 3620
law 3648
subst 3647 2 0 634 3649
subst 3626 59 3622 3646 3650
mp 3623 3624 3651
* 96 3076
= 3653 0
* 20 12
* 96 249
= 3656 0
+ 68 20
* 96 21
+ 3659 96
= 3660 0
+ 71 20
* 96 20
+ 3663 2517
+ 3664 96
= 3665 0
+ 70 20
+ 69 3667
+ 2517 96
+ 3663 3669
+ 3663 0
= 3670 3671
* 96 9
= 0 3673
mulS 20 0
law 3675
refl 3615
law 3677
subst 3674 3615 3667 3676 3678
refl 3668
law 3680
subst 3672 3667 3615 3679 3681
+ 3664 0
+ 3663 2519
= 3683 3684
* 111 96
+ 3686 8
+ 3687 0
+ 3686 11
= 3688 3689
all 3690
spec 26 69 248
spec 3691 70 3692
spec 3685 20 3693
subst 3666 3668 3616 3682 3694
= 3660 2759
refl 3658
law 3697
subst 3696 68 71 248 3698
subst 3661 3662 3616 3695 3699
mulS 20 11
law 3701
subst 3657 3658 3616 3700 3702
* 96 0
= 3653 3704
addS 8 0
law 3706
refl 3614
law 3708
subst 3705 3063 12 3707 3709
subst 3654 3655 3616 3703 3710
intro 3711
gen 3712
mp 3619 3652 3713
gen 3714
gen 3715
mp 75 3613 3716
intro 3717
* 8 147
* 147 8
= 3719 3720
imp 65 3721
all 3722
* 0 1
= 3724 51
ind 65
= 3621 0
= 0 311
refl 51
law 3729
subst 3728 51 1 687 3730
mul0 0
law 3732
subst 3727 1 51 3731 3733
mp 3725 3726 3734
* 20 9
= 3736 0
+ 59 8
+ 69 20
= 3739 0
+ 64 8
* 9 20
= 0 3742
spec 62 0 248
spec 61 8 3744
refl 3720
law 3746
subst 3743 3720 3741 3745 3747
= 3739 45
refl 3738
law 3750
subst 3749 59 64 248 3751
subst 3740 3741 3720 3748 3752
mulS 8 0
law 3754
subst 3737 3738 3720 3753 3755
intro 3756
gen 3757
mp 3723 3735 3758
gen 3759
mp 67 3718 3760
intro 3761
* 9 147
+ 3719 147
= 3763 3764
imp 61 3765
all 3766
* 147 1
+ 3724 1
= 3768 3769
ind 61
* 9 1
= 3772 0
+ 3621 1
= 0 3774
add0 3724
law 3776
refl 3769
law 3778
subst 3775 3769 3724 3777 3779
= 0 3621
refl 3724
law 3782
subst 3781 3724 1 3733 3783
subst 781 3724 3769 3780 3784
mul0 147
law 3786
subst 3773 1 3769 3785 3787
mp 3770 3771 3788
* 130 9
= 3790 0
+ 58 9
* 130 8
+ 3793 130
= 3794 0
+ 60 9
+ 69 8
+ 3797 130
= 3798 0
+ 60 8
s 3800
+ 3797 20
s 3802
= 3803 0
+ 3738 0
s 3805
+ 3739 8
s 3807
= 3808 0
+ 3738 147
+ 3739 9
= 3811 3065
= 0 3736
refl 3719
law 3814
subst 3813 3719 3738 3755 3815
refl 3810
law 3817
subst 3812 3738 3719 3816 3818
= 0 3811
addS 3738 0
law 3821
subst 3820 3810 3806 3822 3818
subst 3809 3810 3764 3819 3823
= 3803 147
+ 3797 0
+ 3630 8
= 3826 3827
+ 3663 8
+ 3829 0
+ 3671 8
= 3830 3831
all 3832
spec 32 59 248
spec 3833 0 3834
spec 3828 8 3835
refl 3801
law 3837
subst 3825 3800 3805 3836 3838
subst 3804 3806 3764 3824 3839
addS 60 8
law 3841
subst 3799 3801 3764 3840 3842
= 3794 3069
refl 3792
law 3845
subst 3844 58 60 248 3846
subst 3795 3796 3764 3843 3847
mulS 9 0
law 3849
subst 3791 3792 3764 3848 3850
intro 3851
gen 3852
mp 3767 3789 3853
gen 3854
mp 63 3762 3855
intro 3856
* 54 147
= 3858 147
imp 56 3859
all 3860
* 54 1
= 3862 1
ind 56
mul0 54
law 3865
mp 3863 3864 3866
* 54 9
= 3868 0
= 307 0
s 408
s 314
= 3872 0
s 55
s 306
= 3875 147
refl 3874
law 3877
subst 3876 55 0 248 3878
= 3872 147
add0 55
law 3881
refl 3871
law 3883
subst 3880 408 55 3882 3884
subst 3873 3874 147 3879 3885
addS 55 1
law 3887
subst 3870 3871 147 3886 3888
mulS 54 0
law 3890
subst 3869 410 147 3889 3891
intro 3892
gen 3893
mp 3861 3867 3894
mp 57 3857 3895
intro 3896
* 1 147
= 3898 1
imp 52 3899
all 3900
* 1 1
= 3902 1
ind 52
mul0 1
law 3905
mp 3903 3904 3906
* 1 9
= 3908 0
= 496 0
add0 51
law 3911
subst 3910 51 1 248 3912
mulS 1 0
law 3914
subst 3909 547 1 3913 3915
intro 3916
gen 3917
mp 3901 3907 3918
mp 53 3897 3919
intro 3920
= 97 28
= 96 20
imp 3922 3923
= 112 11
imp 3925 925
all 3926
spec 43 20 248
spec 3927 8 3928
spec 3924 0 3929
= 119 0
= 3172 0
spec 17 8 2734
subst 3932 16 11 3933 248
subst 3931 45 11 3934 3215
mp 39 3930 3935
intro 3936
gen 3937
gen 3938
gen 3939
mp 50 3921 3940
intro 3941
+ 20 147
= 3943 3063
imp 3944 40
imp 41 3945
all 3946
= 673 2
imp 3948 88
ind 41
subst 3555 2 0 634 248
subst 176 673 0 3951 3083
intro 3952
mp 3949 3950 3953
= 3167 12
inj 28 11
law 3956
+ 96 9
= 3958 0
subst 3959 3063 12 3707 248
= 0 3958
addS 20 0
law 3962
refl 3943
law 3964
subst 3961 3943 3167 3963 3965
subst 3170 3943 12 3960 3966
mp 3955 3957 3967
mp 39 248 3968
intro 3969
intro 3970
gen 3971
mp 3947 3954 3972
gen 3973
gen 3974
mp 44 3942 3975
intro 3976
+ 96 21
= 3978 0
+ 177 8
= 3980 0
+ 1711 0
+ 1729 0
+ 20 97
= 3983 3984
spec 3350 20 3351
spec 3985 0 3986
= 3980 16
spec 3183 8 3184
refl 22
law 3990
subst 3988 21 1711 3989 3991
subst 3981 3982 34 3987 3992
= 0 3980
+ 177 0
+ 96 28
= 3995 3996
= 3483 3393
all 3998
spec 26 20 248
spec 3999 8 4000
spec 3997 0 4001
subst 3994 22 23 4002 3991
subst 3979 22 34 3993 4003
gen 4004
gen 4005
gen 4006
mp 38 3977 4007
intro 4008
+ 20 16
+ 119 20
= 0 4011
spec 3999 0 4000
spec 3349 8 4013
refl 29
law 4015
subst 4012 29 4010 4014 4016
= 3978 97
refl 23
law 4019
subst 4018 11 16 3091 4020
subst 3979 4010 29 4017 4021
subst 3981 23 29 4022 4002
gen 4023
gen 4024
gen 4025
mp 33 4009 4026
intro 4027
+ 21 147
+ 20 3063
= 4029 4030
imp 24 4031
all 4032
+ 11 1
+ 8 2
= 4034 4035
ind 24
+ 21 1
= 4038 0
= 21 28
= 0 673
refl 2
law 4042
subst 4041 2 0 634 4043
refl 11
law 4045
subst 4040 0 2 4044 4046
add0 11
law 4048
subst 4039 11 4035 4047 4049
mp 4036 4037 4050
+ 177 9
= 4052 0
s 22
s 3980
= 4055 0
s 23
s 3978
= 4058 0
+ 20 12
+ 96 249
= 4061 97
= 0 3076
subst 4063 3063 12 3707 3136
refl 4060
law 4065
subst 4062 12 3063 4064 4066
= 0 4061
addS 20 11
law 4069
subst 4068 4060 4057 4070 4066
subst 4059 4060 4030 4067 4071
= 4055 147
refl 4054
law 4074
subst 4073 22 23 248 4075
subst 4056 4057 4030 4072 4076
addS 21 0
law 4078
subst 4053 4054 4030 4077 4079
intro 4080
gen 4081
mp 4033 4051 4082
gen 4083
gen 4084
mp 27 4028 4085
intro 4086
= 3063 297
imp 17 4088
all 4089
= 2 5
ind 17
subst 3553 0 5 2495 634
mp 4091 4092 4093
spec 14 0 248
spec 13 8 4095
subst 309 297 1764 4096 697
= 249 147
refl 12
law 4099
subst 4098 11 16 248 4100
subst 803 1764 297 4097 4101
subst 3077 12 297 4102 3707
intro 4103
gen 4104
mp 4090 4094 4105
gen 4106
mp 19 4087 4107
intro 4108
+ 9 147
s 3063
= 4110 4111
imp 13 4112
all 4113
+ 147 1
= 4115 2738
ind 13
+ 9 1
= 4118 0
subst 3032 0 2 4044 2427
add0 147
law 4121
subst 4119 147 2738 4120 4122
mp 4116 4117 4123
+ 130 9
= 4125 0
s 10
s 3078
= 4128 0
s 12
s 249
= 4131 147
refl 4130
law 4133
subst 4132 12 3063 4064 4134
= 4128 147
refl 4127
law 4137
subst 4136 10 12 248 4138
subst 4129 4130 4111 4135 4139
addS 9 0
law 4141
subst 4126 4127 4111 4140 4142
intro 4143
gen 4144
mp 4114 4124 4145
gen 4146
mp 15 4109 4147
intro 4148
+ 1 147
= 4150 147
imp 6 4151
all 4152
ind 6
mp 546 4154 640
+ 1 9
= 4156 0
= 1694 147
refl 1762
law 4159
subst 4158 5 0 248 4160
addS 1 0
law 4162
subst 4157 1762 147 4161 4163
intro 4164
gen 4165
mp 4153 4155 4166
mp 7 4149 4167
intro 4168
gen 634
mp 4 4169 4170"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((n1 = n0) → False)) → ((((n1 = n0) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 + (Nat.succ 0)))) → (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((n1 = n0) → False)) ∧ (((n1 = n0) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))))) :=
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
