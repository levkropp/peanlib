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
  peanis_table% "v n3
z
s 1
+ 0 2
= 3 1
v n1
= 5 2
imp 4 6
v n0
+ 2 8
v n4
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n2
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 2
imp 26 13
all 27
imp 28 13
imp 29 13
imp 23 30
imp 31 13
imp 16 32
imp 33 13
imp 7 34
imp 35 13
+ 17 5
= 8 37
imp 4 38
s 5
+ 40 8
= 41 11
imp 42 13
all 43
imp 44 13
+ 24 5
+ 0 17
= 46 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
imp 16 54
imp 55 13
imp 39 56
imp 57 13
s 0
+ 59 8
= 60 11
imp 61 13
all 62
imp 63 13
= 17 0
imp 65 13
+ 17 2
= 67 8
imp 66 68
imp 64 69
imp 58 70
imp 36 71
all 72
all 73
all 74
all 75"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 8
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 0 1
imp 171 83
s 0
= 8 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 11 20
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
+ 54 0
= 196 8
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 196 9
imp 203 83
all 204
imp 205 83
all 206
s 101
= 10 208
imp 209 83
all 210
imp 211 83
* 208 0
+ 213 8
= 214 20
imp 215 83
all 216
imp 217 83
imp 218 83
imp 212 219
imp 220 83
imp 221 83
all 222
imp 223 83
all 224
all 225
= 10 101
imp 227 83
all 228
imp 229 83
+ 69 0
= 231 101
imp 232 83
imp 230 233
imp 234 83
imp 235 83
all 236
imp 237 83
imp 238 83
all 239
imp 240 83
imp 200 241
all 242
all 243
= 20 1
= 8 1
imp 245 246
= 196 101
imp 248 83
all 249
imp 250 83
= 10 116
imp 252 83
all 253
imp 254 83
* 101 20
+ 256 0
= 257 116
imp 258 83
imp 255 259
imp 260 83
imp 261 83
all 262
imp 263 83
imp 251 264
imp 265 83
imp 247 266
imp 267 83
imp 235 268
all 269
all 270
all 271
all 272
imp 246 171
= 196 20
imp 275 83
all 276
imp 277 83
imp 278 238
imp 279 83
imp 274 280
imp 281 83
imp 282 83
all 283
imp 284 83
all 285
all 286
= 10 20
imp 288 83
all 289
imp 290 83
imp 180 291
all 292
all 293
s 116
+ 295 0
v n5
s 297
= 296 298
imp 299 83
all 300
imp 301 83
* 295 8
+ 303 101
= 304 297
* 295 0
+ 306 20
= 307 297
imp 308 184
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
+ 208 0
= 318 297
imp 319 83
all 320
imp 321 83
* 116 101
+ 323 20
= 324 297
imp 325 83
imp 322 326
imp 327 83
= 10 297
imp 329 83
all 330
imp 331 83
* 116 8
+ 333 0
= 334 297
imp 335 83
imp 332 336
imp 337 83
= 101 8
= 20 0
imp 340 83
imp 339 341
imp 342 83
imp 338 343
imp 328 344
all 345
all 346
all 347
all 348
all 349
all 350
= 0 101
imp 245 352
* 101 0
+ 354 8
= 355 116
imp 356 83
all 357
imp 358 83
imp 359 83
imp 230 360
imp 361 83
imp 251 362
imp 363 83
imp 353 364
imp 365 83
imp 366 235
imp 268 367
imp 251 368
all 369
all 370
all 371
all 372
imp 366 232
imp 268 374
all 375
all 376
all 377
all 378
= 0 20
imp 246 380
+ 70 8
= 382 101
imp 383 83
all 384
imp 385 83
imp 386 83
imp 291 387
imp 388 83
imp 278 389
imp 390 83
imp 381 391
imp 392 83
= 11 101
imp 394 83
all 395
imp 396 83
imp 393 397
all 398
all 399
all 400
= 8 101
imp 245 402
= 149 101
imp 404 83
all 405
imp 406 83
+ 354 20
= 408 116
imp 409 83
all 410
imp 411 83
imp 412 83
imp 407 413
imp 414 83
imp 251 415
imp 416 83
imp 403 417
imp 418 83
imp 366 93
imp 419 420
all 421
all 422
all 423
all 424
= 28 101
imp 426 83
all 427
imp 428 83
imp 429 181
imp 106 171
imp 431 83
imp 430 432
imp 433 83
imp 434 430
all 435
all 436
all 437
+ 101 20
= 439 11
imp 340 440
imp 339 441
all 442
all 443
all 444
all 445
= 173 196
all 447
* 1 20
+ 449 0
= 8 450
imp 93 451
all 452
all 453
all 454
v n6
+ 456 297
= 457 20
+ 116 101
= 459 8
* 456 0
+ 461 116
* 297 0
+ 463 101
+ 462 464
= 465 382
imp 460 466
imp 458 467
all 468
all 469
all 470
all 471
all 472
all 473
all 474
imp 166 83
imp 476 184
all 477
all 478
= 28 54
imp 480 83
all 481
imp 482 83
= 11 439
imp 484 83
all 485
imp 486 83
s 54
+ 488 0
+ 116 54
= 489 490
imp 491 83
all 492
imp 493 83
= 8 54
imp 494 495
s 439
+ 497 0
= 498 490
imp 499 83
all 500
imp 501 83
= 0 21
imp 502 503
+ 20 54
= 505 0
imp 110 506
= 54 1
imp 397 508
imp 509 83
imp 507 510
imp 511 83
= 117 20
imp 513 83
all 514
imp 515 83
imp 516 107
= 28 116
imp 518 83
all 519
imp 520 83
imp 521 171
imp 522 83
imp 517 523
imp 524 83
imp 525 517
hyp
spec 437 0 527
spec 436 20 528
spec 526 54 529
+ 101 54
= 531 1
imp 532 495
= 196 490
imp 534 83
all 535
imp 536 83
= 149 490
imp 538 83
all 539
imp 540 83
* 490 0
+ 542 20
= 543 54
imp 544 83
all 545
imp 546 83
imp 547 83
imp 541 548
imp 549 83
imp 537 550
imp 532 503
= 10 490
imp 553 83
all 554
imp 555 83
+ 542 8
= 557 439
imp 558 83
all 559
imp 560 83
imp 561 83
imp 556 562
imp 563 83
imp 537 564
= 531 8
+ 297 54
* 567 0
+ 568 20
= 569 459
imp 570 83
all 571
= 490 20
+ 456 54
= 489 574
imp 575 83
all 576
imp 577 83
imp 578 83
= 116 297
+ 574 0
= 581 54
imp 582 83
all 583
imp 584 83
+ 456 0
= 586 297
imp 587 83
all 588
imp 589 83
+ 297 0
= 591 456
imp 592 83
all 593
imp 594 83
= 586 8
imp 596 83
all 597
imp 598 83
= 11 456
imp 600 83
all 601
imp 602 83
= 297 0
imp 603 604
imp 599 605
spec 194 116 527
spec 606 297 607
s 456
+ 609 0
= 610 297
imp 611 83
all 612
imp 613 83
imp 614 83
v n7
s 616
+ 617 0
= 618 8
imp 619 83
all 620
imp 621 83
imp 622 83
= 11 616
imp 624 83
all 625
imp 626 83
imp 623 627
spec 478 297 527
spec 628 116 629
+ 574 297
s 631
+ 632 0
= 633 631
imp 634 83
all 635
imp 636 83
+ 567 116
spec 161 638 527
+ 298 609
+ 640 0
= 641 631
imp 642 83
all 643
imp 644 83
= 633 640
imp 646 83
all 647
imp 648 83
+ 616 54
+ 650 456
s 651
+ 652 0
+ 609 617
= 653 654
imp 655 83
all 656
imp 657 83
+ 654 0
= 659 8
imp 660 83
all 661
imp 662 83
= 653 8
imp 664 83
all 665
imp 666 83
imp 663 667
imp 658 668
v n8
+ 670 54
+ 671 616
s 672
+ 673 0
= 674 20
imp 675 83
all 676
imp 677 83
= 674 8
imp 679 83
all 680
imp 681 83
imp 97 682
imp 678 683
all 684
+ 295 298
s 638
spec 114 687 527
spec 685 686 688
spec 669 638 689
+ 687 1
= 691 686
spec 647 1 527
+ 632 1
= 694 0
* 1 8
* 1 101
* 54 116
* 54 297
+ 699 488
+ 698 700
+ 697 701
+ 449 702
+ 696 703
+ 51 704
= 0 640
= 640 0
* 1 297
+ 708 54
+ 698 709
+ 697 710
+ 449 711
+ 696 712
+ 51 713
* 1 116
+ 699 54
+ 715 716
+ 697 717
+ 449 718
+ 696 719
+ 51 720
+ 714 721
+ 713 720
= 723 704
+ 1 1
= 725 1
* 1 456
+ 727 54
+ 699 728
+ 715 729
+ 697 730
+ 449 731
* 54 456
+ 733 54
+ 708 734
+ 715 735
+ 697 736
+ 449 737
+ 732 738
+ 733 488
+ 699 740
+ 715 741
+ 697 742
+ 449 743
= 739 744
+ 51 732
+ 51 738
+ 746 747
+ 51 744
= 748 749
imp 745 750
imp 726 751
* 1 616
+ 753 54
+ 733 754
+ 708 755
+ 715 756
+ 697 757
* 54 616
+ 759 54
+ 727 760
+ 708 761
+ 715 762
+ 697 763
+ 758 764
= 765 8
+ 51 758
+ 51 764
+ 767 768
+ 51 8
= 769 770
imp 766 771
imp 726 772
all 773
= 725 20
* 1 670
+ 776 54
+ 759 777
+ 727 778
+ 708 779
+ 715 780
* 54 670
+ 782 54
+ 753 783
+ 727 784
+ 708 785
+ 715 786
+ 781 787
= 788 8
+ 51 781
+ 51 787
+ 790 791
= 792 382
imp 789 793
imp 775 794
all 795
all 796
v n9
* 1 798
+ 799 54
+ 782 800
+ 753 801
+ 727 802
+ 708 803
+ 804 101
= 805 8
+ 51 804
+ 51 101
+ 807 808
= 809 382
imp 806 810
imp 775 811
all 812
all 813
all 814
+ 51 116
+ 816 808
= 817 382
imp 460 818
imp 775 819
all 820
all 821
all 822
all 823
+ 1 297
= 825 20
+ 816 464
= 827 382
imp 460 828
imp 826 829
all 830
all 831
all 832
all 833
all 834
spec 474 1 527
spec 835 1 836
spec 824 713 837
spec 815 720 838
spec 797 1 839
spec 774 704 840
spec 752 0 841
spec 3 1 527
mp 726 842 843
+ 712 719
= 845 703
+ 731 737
= 847 743
+ 51 731
+ 51 737
+ 849 850
+ 51 743
= 851 852
imp 848 853
imp 726 854
+ 757 763
= 856 8
+ 51 757
+ 51 763
+ 858 859
= 860 770
imp 857 861
imp 726 862
all 863
+ 780 786
= 865 8
+ 51 780
+ 51 786
+ 867 868
= 869 382
imp 866 870
imp 775 871
all 872
all 873
+ 803 101
= 875 8
+ 51 803
+ 877 808
= 878 382
imp 876 879
imp 775 880
all 881
all 882
all 883
spec 824 712 837
spec 884 719 885
spec 874 1 886
spec 864 703 887
spec 855 8 888
mp 726 889 843
+ 711 718
= 891 702
+ 730 736
= 893 742
+ 51 730
+ 51 736
+ 895 896
+ 51 742
= 897 898
imp 894 899
imp 726 900
+ 756 762
= 902 8
+ 51 756
+ 51 762
+ 904 905
= 906 770
imp 903 907
imp 726 908
all 909
+ 779 785
= 911 8
+ 51 779
+ 51 785
+ 913 914
= 915 382
imp 912 916
imp 775 917
all 918
all 919
+ 802 101
= 921 8
+ 51 802
+ 923 808
= 924 382
imp 922 925
imp 775 926
all 927
all 928
all 929
spec 824 711 837
spec 930 718 931
spec 920 1 932
spec 910 702 933
spec 901 20 934
mp 726 935 843
+ 710 717
= 937 701
+ 729 735
= 939 741
+ 51 729
+ 51 735
+ 941 942
+ 51 741
= 943 944
imp 940 945
imp 726 946
+ 755 761
= 948 8
+ 51 755
+ 51 761
+ 950 951
= 952 770
imp 949 953
imp 726 954
all 955
+ 778 784
= 957 8
+ 51 778
+ 51 784
+ 959 960
= 961 382
imp 958 962
imp 775 963
all 964
all 965
+ 801 101
= 967 8
+ 51 801
+ 969 808
= 970 382
imp 968 971
imp 775 972
all 973
all 974
all 975
spec 824 710 837
spec 976 717 977
spec 966 1 978
spec 956 701 979
spec 947 101 980
mp 726 981 843
+ 709 716
= 983 700
+ 54 1
= 985 54
+ 728 734
= 987 740
+ 55 728
+ 51 734
+ 989 990
+ 55 740
= 991 992
imp 988 993
imp 986 994
+ 754 760
= 996 8
+ 55 754
+ 51 760
+ 998 999
+ 55 8
= 1000 1001
imp 997 1002
imp 986 1003
all 1004
= 985 20
+ 777 783
= 1007 8
+ 55 777
+ 51 783
+ 1009 1010
= 1011 382
imp 1008 1012
imp 1006 1013
all 1014
all 1015
+ 800 101
= 1017 8
+ 55 800
+ 1019 808
= 1020 382
imp 1018 1021
imp 1006 1022
all 1023
all 1024
all 1025
+ 55 116
+ 1027 808
= 1028 382
imp 460 1029
imp 1006 1030
all 1031
all 1032
all 1033
all 1034
+ 54 297
= 1036 20
+ 1027 464
= 1038 382
imp 460 1039
imp 1037 1040
all 1041
all 1042
all 1043
all 1044
all 1045
spec 474 54 527
spec 1046 1 1047
spec 1035 709 1048
spec 1026 716 1049
spec 1016 54 1050
spec 1005 700 1051
spec 995 116 1052
spec 3 54 527
mp 986 1053 1054
+ 54 54
= 1056 488
+ 1 54
= 1058 54
+ 51 54
+ 55 54
+ 1060 1061
+ 55 488
= 1062 1063
imp 1057 1064
imp 1059 1065
= 1056 8
= 1062 1001
imp 1067 1068
imp 1059 1069
all 1070
= 1058 20
= 1062 382
imp 1067 1073
imp 1072 1074
all 1075
all 1076
+ 54 101
= 1078 8
+ 55 101
+ 1060 1080
= 1081 382
imp 1079 1082
imp 1072 1083
all 1084
all 1085
all 1086
+ 816 1080
= 1088 382
imp 460 1089
imp 1072 1090
all 1091
all 1092
all 1093
all 1094
spec 835 54 836
spec 1095 54 1096
spec 1087 54 1097
spec 1077 54 1098
spec 1071 488 1099
spec 1066 297 1100
spec 6 54 527
mp 1059 1101 1102
= 1056 0
s 985
= 1105 173
refl 1105
law 1107
subst 1106 985 54 1054 1108
addS 54 1
law 1110
subst 1104 1105 488 1109 1111
mp 1057 1103 1112
mp 984 1055 1113
mp 938 982 1114
mp 892 936 1115
mp 846 890 1116
mp 724 844 1117
= 298 721
= 295 714
+ 696 732
= 298 1121
= 609 0
+ 1121 0
= 640 1124
imp 1123 1125
imp 1122 1126
= 609 8
= 617 0
= 654 11
imp 1129 1130
imp 1128 1131
all 1132
= 617 8
+ 617 20
= 1135 11
imp 340 1136
imp 1134 1137
all 1138
all 1139
spec 445 295 527
spec 1140 298 1141
spec 1133 714 1142
spec 1127 721 1143
= 298 0
+ 54 116
= 1036 0
+ 715 709
+ 697 1148
+ 449 1149
+ 696 1150
+ 51 1151
+ 708 1
+ 698 1153
+ 697 1154
+ 449 1155
+ 696 1156
+ 51 1157
+ 1152 1158
+ 1151 1157
= 1160 713
+ 708 728
+ 715 1162
+ 697 1163
+ 449 1164
+ 727 1
+ 699 1166
+ 715 1167
+ 697 1168
+ 449 1169
+ 1165 1170
= 1171 732
+ 51 1165
+ 51 1170
+ 1173 1174
= 1175 746
imp 1172 1176
imp 726 1177
+ 727 754
+ 708 1179
+ 715 1180
+ 697 1181
+ 753 1
+ 733 1183
+ 708 1184
+ 715 1185
+ 697 1186
+ 1182 1187
= 1188 8
+ 51 1182
+ 51 1187
+ 1190 1191
= 1192 770
imp 1189 1193
imp 726 1194
all 1195
+ 753 777
+ 727 1197
+ 708 1198
+ 715 1199
+ 776 1
+ 759 1201
+ 727 1202
+ 708 1203
+ 715 1204
+ 1200 1205
= 1206 8
+ 51 1200
+ 51 1205
+ 1208 1209
= 1210 382
imp 1207 1211
imp 775 1212
all 1213
all 1214
+ 776 800
+ 753 1216
+ 727 1217
+ 708 1218
+ 1219 101
= 1220 8
+ 51 1219
+ 1222 808
= 1223 382
imp 1221 1224
imp 775 1225
all 1226
all 1227
all 1228
spec 824 1151 837
spec 1229 1157 1230
spec 1215 1 1231
spec 1196 713 1232
spec 1178 0 1233
mp 726 1234 843
+ 1150 1156
= 1236 712
+ 1164 1169
= 1238 731
+ 51 1164
+ 51 1169
+ 1240 1241
= 1242 849
imp 1239 1243
imp 726 1244
+ 1181 1186
= 1246 8
+ 51 1181
+ 51 1186
+ 1248 1249
= 1250 770
imp 1247 1251
imp 726 1252
all 1253
+ 1199 1204
= 1255 8
+ 51 1199
+ 51 1204
+ 1257 1258
= 1259 382
imp 1256 1260
imp 775 1261
all 1262
all 1263
+ 1218 101
= 1265 8
+ 51 1218
+ 1267 808
= 1268 382
imp 1266 1269
imp 775 1270
all 1271
all 1272
all 1273
spec 824 1150 837
spec 1274 1156 1275
spec 1264 1 1276
spec 1254 712 1277
spec 1245 8 1278
mp 726 1279 843
+ 1149 1155
= 1281 711
+ 1163 1168
= 1283 730
+ 51 1163
+ 51 1168
+ 1285 1286
= 1287 895
imp 1284 1288
imp 726 1289
+ 1180 1185
= 1291 8
+ 51 1180
+ 51 1185
+ 1293 1294
= 1295 770
imp 1292 1296
imp 726 1297
all 1298
+ 1198 1203
= 1300 8
+ 51 1198
+ 51 1203
+ 1302 1303
= 1304 382
imp 1301 1305
imp 775 1306
all 1307
all 1308
+ 1217 101
= 1310 8
+ 51 1217
+ 1312 808
= 1313 382
imp 1311 1314
imp 775 1315
all 1316
all 1317
all 1318
spec 824 1149 837
spec 1319 1155 1320
spec 1309 1 1321
spec 1299 711 1322
spec 1290 20 1323
mp 726 1324 843
+ 1148 1154
= 1326 710
+ 1162 1167
= 1328 729
+ 51 1162
+ 51 1167
+ 1330 1331
= 1332 941
imp 1329 1333
imp 726 1334
+ 1179 1184
= 1336 8
+ 51 1179
+ 51 1184
+ 1338 1339
= 1340 770
imp 1337 1341
imp 726 1342
all 1343
+ 1197 1202
= 1345 8
+ 51 1197
+ 51 1202
+ 1347 1348
= 1349 382
imp 1346 1350
imp 775 1351
all 1352
all 1353
+ 1216 101
= 1355 8
+ 51 1216
+ 1357 808
= 1358 382
imp 1356 1359
imp 775 1360
all 1361
all 1362
all 1363
spec 824 1148 837
spec 1364 1154 1365
spec 1354 1 1366
spec 1344 710 1367
spec 1335 101 1368
mp 726 1369 843
+ 709 1153
= 1371 709
+ 728 1166
= 1373 728
+ 51 728
+ 55 1166
+ 1375 1376
= 1377 989
imp 1374 1378
imp 1059 1379
+ 754 1183
= 1381 8
+ 51 754
+ 55 1183
+ 1383 1384
= 1385 1001
imp 1382 1386
imp 1059 1387
all 1388
+ 777 1201
= 1390 8
+ 51 777
+ 55 1201
+ 1392 1393
= 1394 382
imp 1391 1395
imp 1072 1396
all 1397
all 1398
+ 51 800
+ 1400 1080
= 1401 382
imp 1018 1402
imp 1072 1403
all 1404
all 1405
all 1406
spec 1095 709 1096
spec 1407 1153 1408
spec 1399 54 1409
spec 1389 709 1410
spec 1380 116 1411
mp 1059 1412 1102
+ 51 1
+ 1060 1414
= 1415 1060
imp 986 1416
imp 726 1417
= 985 8
= 1415 770
imp 1419 1420
imp 726 1421
all 1422
= 1415 382
imp 1419 1424
imp 775 1425
all 1426
all 1427
+ 1060 808
= 1429 382
imp 1079 1430
imp 775 1431
all 1432
all 1433
all 1434
spec 824 54 837
spec 1435 1 1436
spec 1428 1 1437
spec 1423 54 1438
spec 1418 297 1439
mp 726 1440 843
mp 986 1441 1054
mp 1372 1413 1442
mp 1327 1370 1443
mp 1282 1325 1444
mp 1237 1280 1445
mp 1161 1235 1446
= 116 1158
= 54 1152
+ 696 1165
= 54 1450
+ 1450 0
= 1036 1452
imp 604 1453
imp 1451 1454
= 54 8
= 456 0
+ 54 456
= 1458 11
imp 1457 1459
imp 1456 1460
all 1461
+ 54 20
= 1463 11
imp 340 1464
imp 1456 1465
all 1466
all 1467
spec 445 54 527
spec 1468 116 1469
spec 1462 1152 1470
spec 1455 1158 1471
= 54 1151
= 54 0
+ 696 0
= 54 1475
imp 1474 1476
spec 454 0 527
spec 453 54 1478
spec 1477 1151 1479
= 54 1150
= 54 450
imp 1474 1482
+ 697 0
= 8 1484
imp 93 1485
all 1486
spec 454 8 527
spec 1487 54 1488
spec 1483 1150 1489
= 54 1149
= 54 1484
imp 1474 1492
+ 715 0
= 8 1494
imp 93 1495
all 1496
spec 454 20 527
spec 1497 54 1498
spec 1493 1149 1499
= 54 1148
= 54 1494
imp 1474 1502
+ 708 0
= 8 1504
imp 93 1505
all 1506
spec 454 101 527
spec 1507 54 1508
spec 1503 1148 1509
= 54 709
= 54 1504
imp 1474 1512
+ 727 0
= 8 1514
imp 93 1515
all 1516
spec 454 116 527
spec 1517 54 1518
spec 1513 709 1519
= 54 54
= 54 1514
imp 1474 1522
+ 753 0
= 8 1524
imp 93 1525
all 1526
spec 454 297 527
spec 1527 54 1528
spec 1523 54 1529
refl 54
law 1531
mp 1521 1530 1532
mp 1511 1520 1533
mp 1501 1510 1534
mp 1491 1500 1535
mp 1481 1490 1536
mp 1473 1480 1537
mp 1449 1472 1538
+ 696 1170
= 0 1540
= 1540 0
+ 1 116
spec 6 116 527
+ 1 1157
+ 1 1170
= 1546 5
= 1170 0
+ 1 1156
+ 1 1169
= 1550 5
= 1169 0
+ 1 1155
+ 1 1168
= 1554 5
= 1168 0
+ 1 1154
+ 1 1167
= 1558 5
= 1167 0
+ 116 1
add0 116
law 1562
+ 116 1153
+ 297 1166
= 1565 591
= 1166 0
add0 1
law 1568
= 1166 2
spec 52 297 527
refl 1153
law 1572
subst 1570 708 1 1571 1573
subst 1567 725 1 1569 1574
refl 1564
law 1576
subst 1566 1153 1 1575 1577
+ 0 1166
= 1167 1579
spec 56 116 527
refl 1154
law 1582
subst 1580 698 116 1581 1583
subst 1560 1564 1561 1578 1584
subst 1560 1561 116 1563 1585
refl 1557
law 1587
subst 1559 1154 116 1586 1588
+ 0 1167
= 1168 1590
spec 52 101 527
refl 1155
law 1593
subst 1591 697 1 1592 1594
subst 1556 1557 1543 1589 1595
subst 1556 1543 116 1544 1596
refl 1553
law 1598
subst 1555 1155 116 1597 1599
+ 0 1168
= 1169 1601
spec 52 20 527
refl 1156
law 1604
subst 1602 449 1 1603 1605
subst 1552 1553 1543 1600 1606
subst 1552 1543 116 1544 1607
refl 1549
law 1609
subst 1551 1156 116 1608 1610
+ 0 1169
= 1170 1612
spec 52 8 527
refl 1157
law 1615
subst 1613 696 1 1614 1616
subst 1548 1549 1543 1611 1617
subst 1548 1543 116 1544 1618
refl 1545
law 1620
subst 1547 1157 116 1619 1621
+ 0 1170
= 1540 1623
spec 52 0 527
refl 1158
law 1626
subst 1624 51 1 1625 1627
subst 1542 1545 1543 1622 1628
subst 1542 1543 116 1544 1629
subst 1541 1158 116 1630 1627
mp 1448 1539 1631
subst 1147 1159 714 1447 1632
spec 447 116 527
subst 1145 1146 714 1633 1634
mp 1120 1144 1635
= 1458 0
+ 699 1
+ 715 1638
+ 697 1639
+ 449 1640
+ 696 1641
+ 51 1642
+ 1152 1643
+ 1151 1642
= 1645 720
+ 733 1
+ 708 1647
+ 715 1648
+ 697 1649
+ 449 1650
+ 1165 1651
= 1652 738
+ 51 1651
+ 1173 1654
= 1655 747
imp 1653 1656
imp 726 1657
+ 759 1
+ 727 1659
+ 708 1660
+ 715 1661
+ 697 1662
+ 1182 1663
= 1664 8
+ 51 1663
+ 1190 1666
= 1667 770
imp 1665 1668
imp 726 1669
all 1670
+ 782 1
+ 753 1672
+ 727 1673
+ 708 1674
+ 715 1675
+ 1200 1676
= 1677 8
+ 51 1676
+ 1208 1679
= 1680 382
imp 1678 1681
imp 775 1682
all 1683
all 1684
spec 1229 1642 1230
spec 1685 1 1686
spec 1671 720 1687
spec 1658 0 1688
mp 726 1689 843
+ 1150 1641
= 1691 719
+ 1164 1650
= 1693 737
+ 51 1650
+ 1240 1695
= 1696 850
imp 1694 1697
imp 726 1698
+ 1181 1662
= 1700 8
+ 51 1662
+ 1248 1702
= 1703 770
imp 1701 1704
imp 726 1705
all 1706
+ 1199 1675
= 1708 8
+ 51 1675
+ 1257 1710
= 1711 382
imp 1709 1712
imp 775 1713
all 1714
all 1715
spec 1274 1641 1275
spec 1716 1 1717
spec 1707 719 1718
spec 1699 8 1719
mp 726 1720 843
+ 1149 1640
= 1722 718
+ 1163 1649
= 1724 736
+ 51 1649
+ 1285 1726
= 1727 896
imp 1725 1728
imp 726 1729
+ 1180 1661
= 1731 8
+ 51 1661
+ 1293 1733
= 1734 770
imp 1732 1735
imp 726 1736
all 1737
+ 1198 1674
= 1739 8
+ 51 1674
+ 1302 1741
= 1742 382
imp 1740 1743
imp 775 1744
all 1745
all 1746
spec 1319 1640 1320
spec 1747 1 1748
spec 1738 718 1749
spec 1730 20 1750
mp 726 1751 843
+ 1148 1639
= 1753 717
+ 1162 1648
= 1755 735
+ 51 1648
+ 1330 1757
= 1758 942
imp 1756 1759
imp 726 1760
+ 1179 1660
= 1762 8
+ 51 1660
+ 1338 1764
= 1765 770
imp 1763 1766
imp 726 1767
all 1768
+ 1197 1673
= 1770 8
+ 51 1673
+ 1347 1772
= 1773 382
imp 1771 1774
imp 775 1775
all 1776
all 1777
spec 1364 1639 1365
spec 1778 1 1779
spec 1769 717 1780
spec 1761 101 1781
mp 726 1782 843
+ 709 1638
= 1784 716
+ 728 1647
= 1786 734
+ 51 1647
+ 1375 1788
= 1789 990
imp 1787 1790
imp 726 1791
+ 754 1659
= 1793 8
+ 51 1659
+ 1383 1795
= 1796 770
imp 1794 1797
imp 726 1798
all 1799
+ 777 1672
= 1801 8
+ 51 1672
+ 1392 1803
= 1804 382
imp 1802 1805
imp 775 1806
all 1807
all 1808
+ 1400 808
= 1810 382
imp 1018 1811
imp 775 1812
all 1813
all 1814
all 1815
spec 824 709 837
spec 1816 1638 1817
spec 1809 1 1818
spec 1800 716 1819
spec 1792 116 1820
mp 726 1821 843
+ 55 1
+ 1060 1823
= 1824 1061
imp 986 1825
imp 1059 1826
= 1824 1001
imp 1419 1828
imp 1059 1829
all 1830
= 1824 382
imp 1419 1832
imp 1072 1833
all 1834
all 1835
spec 1087 1 1097
spec 1836 54 1837
spec 1831 54 1838
spec 1827 297 1839
mp 1059 1840 1102
mp 986 1841 1054
mp 1785 1822 1842
mp 1754 1783 1843
mp 1723 1752 1844
mp 1692 1721 1845
mp 1646 1690 1846
= 297 1643
= 1458 1452
imp 1457 1849
imp 1451 1850
= 616 0
+ 54 616
= 1853 11
imp 1852 1854
imp 1456 1855
all 1856
spec 1468 297 1469
spec 1857 1152 1858
spec 1851 1643 1859
mp 1449 1860 1538
+ 696 1651
= 0 1862
= 1862 0
spec 6 297 527
+ 1 1642
+ 1 1651
= 1867 5
= 1651 0
+ 1 1641
+ 1 1650
= 1871 5
= 1650 0
+ 1 1640
+ 1 1649
= 1875 5
= 1649 0
+ 1 1639
+ 1 1648
= 1879 5
= 1648 0
+ 1 1638
+ 1 1647
= 1883 5
= 1647 0
+ 297 1
add0 297
law 1887
= 1647 2
spec 56 297 527
refl 1638
law 1891
subst 1889 699 297 1890 1892
subst 1885 1886 297 1888 1893
refl 1882
law 1895
subst 1884 1638 297 1894 1896
+ 0 1647
= 1648 1898
spec 52 116 527
refl 1639
law 1901
subst 1899 715 1 1900 1902
subst 1881 1882 825 1897 1903
subst 1881 825 297 1865 1904
refl 1878
law 1906
subst 1880 1639 297 1905 1907
+ 0 1648
= 1649 1909
refl 1640
law 1911
subst 1910 697 1 1592 1912
subst 1877 1878 825 1908 1913
subst 1877 825 297 1865 1914
refl 1874
law 1916
subst 1876 1640 297 1915 1917
+ 0 1649
= 1650 1919
refl 1641
law 1921
subst 1920 449 1 1603 1922
subst 1873 1874 825 1918 1923
subst 1873 825 297 1865 1924
refl 1870
law 1926
subst 1872 1641 297 1925 1927
+ 0 1650
= 1651 1929
refl 1642
law 1931
subst 1930 696 1 1614 1932
subst 1869 1870 825 1928 1933
subst 1869 825 297 1865 1934
refl 1866
law 1936
subst 1868 1642 297 1935 1937
+ 0 1651
= 1862 1939
refl 1643
law 1941
subst 1940 51 1 1625 1942
subst 1864 1866 825 1938 1943
subst 1864 825 297 1865 1944
subst 1863 1643 297 1945 1942
mp 1848 1861 1946
subst 1637 1644 721 1847 1947
spec 447 297 527
subst 1123 1036 721 1948 1949
mp 1119 1636 1950
subst 707 722 705 1118 1951
refl 686
law 1953
subst 706 686 705 1952 1954
+ 715 1153
+ 697 1956
+ 449 1957
+ 696 1958
+ 51 1959
+ 705 1960
+ 704 1959
= 1962 704
+ 708 1166
+ 715 1964
+ 697 1965
+ 449 1966
+ 744 1967
= 1968 744
+ 51 1967
+ 749 1970
= 1971 749
imp 1969 1972
imp 726 1973
+ 759 488
+ 733 1975
+ 708 1976
+ 715 1977
+ 697 1978
+ 727 1183
+ 708 1980
+ 715 1981
+ 697 1982
+ 1979 1983
= 1984 8
+ 51 1979
+ 51 1983
+ 1986 1987
= 1988 770
imp 1985 1989
imp 726 1990
all 1991
+ 782 488
+ 759 1993
+ 727 1994
+ 708 1995
+ 715 1996
+ 753 1201
+ 727 1998
+ 708 1999
+ 715 2000
+ 1997 2001
= 2002 8
+ 51 1997
+ 51 2001
+ 2004 2005
= 2006 382
imp 2003 2007
imp 775 2008
all 2009
all 2010
* 54 798
+ 2012 488
+ 782 2013
+ 753 2014
+ 727 2015
+ 708 2016
+ 2017 101
= 2018 8
+ 51 2017
+ 2020 808
= 2021 382
imp 2019 2022
imp 775 2023
all 2024
all 2025
all 2026
spec 824 704 837
spec 2027 1959 2028
spec 2011 1 2029
spec 1992 704 2030
spec 1974 0 2031
mp 726 2032 843
+ 703 1958
= 2034 703
+ 743 1966
= 2036 743
+ 51 1966
+ 852 2038
= 2039 852
imp 2037 2040
imp 726 2041
+ 1978 1982
= 2043 8
+ 51 1978
+ 51 1982
+ 2045 2046
= 2047 770
imp 2044 2048
imp 726 2049
all 2050
+ 1996 2000
= 2052 8
+ 51 1996
+ 51 2000
+ 2054 2055
= 2056 382
imp 2053 2057
imp 775 2058
all 2059
all 2060
+ 2016 101
= 2062 8
+ 51 2016
+ 2064 808
= 2065 382
imp 2063 2066
imp 775 2067
all 2068
all 2069
all 2070
spec 824 703 837
spec 2071 1958 2072
spec 2061 1 2073
spec 2051 703 2074
spec 2042 8 2075
mp 726 2076 843
+ 702 1957
= 2078 702
+ 742 1965
= 2080 742
+ 51 1965
+ 898 2082
= 2083 898
imp 2081 2084
imp 726 2085
+ 1977 1981
= 2087 8
+ 51 1977
+ 51 1981
+ 2089 2090
= 2091 770
imp 2088 2092
imp 726 2093
all 2094
+ 1995 1999
= 2096 8
+ 51 1995
+ 51 1999
+ 2098 2099
= 2100 382
imp 2097 2101
imp 775 2102
all 2103
all 2104
+ 2015 101
= 2106 8
+ 51 2015
+ 2108 808
= 2109 382
imp 2107 2110
imp 775 2111
all 2112
all 2113
all 2114
spec 824 702 837
spec 2115 1957 2116
spec 2105 1 2117
spec 2095 702 2118
spec 2086 20 2119
mp 726 2120 843
+ 701 1956
= 2122 701
+ 741 1964
= 2124 741
+ 51 1964
+ 944 2126
= 2127 944
imp 2125 2128
imp 726 2129
+ 1976 1980
= 2131 8
+ 51 1976
+ 51 1980
+ 2133 2134
= 2135 770
imp 2132 2136
imp 726 2137
all 2138
+ 1994 1998
= 2140 8
+ 51 1994
+ 51 1998
+ 2142 2143
= 2144 382
imp 2141 2145
imp 775 2146
all 2147
all 2148
+ 2014 101
= 2150 8
+ 51 2014
+ 2152 808
= 2153 382
imp 2151 2154
imp 775 2155
all 2156
all 2157
all 2158
spec 824 701 837
spec 2159 1956 2160
spec 2149 1 2161
spec 2139 701 2162
spec 2130 101 2163
mp 726 2164 843
+ 700 1153
= 2166 700
+ 740 1166
= 2168 740
+ 51 1166
+ 992 2170
= 2171 992
imp 2169 2172
imp 986 2173
+ 1975 1183
= 2175 8
+ 55 1975
+ 51 1183
+ 2177 2178
= 2179 1001
imp 2176 2180
imp 986 2181
all 2182
+ 1993 1201
= 2184 8
+ 55 1993
+ 51 1201
+ 2186 2187
= 2188 382
imp 2185 2189
imp 1006 2190
all 2191
all 2192
+ 2013 101
= 2194 8
+ 55 2013
+ 2196 808
= 2197 382
imp 2195 2198
imp 1006 2199
all 2200
all 2201
all 2202
spec 1035 700 1048
spec 2203 1153 2204
spec 2193 54 2205
spec 2183 700 2206
spec 2174 116 2207
mp 986 2208 1054
+ 488 1
= 2210 488
+ 1063 1414
= 2212 1063
imp 2211 2213
imp 986 2214
= 2210 8
= 2212 1001
imp 2216 2217
imp 986 2218
all 2219
= 2212 382
imp 2216 2221
imp 1006 2222
all 2223
all 2224
+ 488 101
= 2226 8
+ 1063 808
= 2228 382
imp 2227 2229
imp 1006 2230
all 2231
all 2232
all 2233
spec 1035 488 1048
spec 2234 1 2235
spec 2225 54 2236
spec 2220 488 2237
spec 2215 297 2238
mp 986 2239 1054
spec 3 488 527
mp 2211 2240 2241
mp 2167 2209 2242
mp 2123 2165 2243
mp 2079 2121 2244
mp 2035 2077 2245
mp 1963 2033 2246
= 1 1960
= 687 705
+ 696 744
= 632 2250
= 1 0
+ 2250 0
= 694 2253
imp 2252 2254
imp 2251 2255
= 652 8
+ 652 1
= 2258 11
imp 2252 2259
imp 2257 2260
all 2261
= 673 8
+ 673 20
= 2264 11
imp 340 2265
imp 2263 2266
all 2267
all 2268
spec 445 687 527
spec 2269 1 2270
spec 2262 705 2271
spec 2256 1960 2272
= 632 0
+ 54 638
+ 54 631
= 2276 0
+ 698 716
+ 697 2278
+ 449 2279
+ 696 2280
+ 51 2281
+ 1152 2282
+ 1151 2281
= 2284 704
+ 699 734
+ 715 2286
+ 697 2287
+ 449 2288
+ 1165 2289
= 2290 744
+ 51 2289
+ 1173 2292
= 2293 749
imp 2291 2294
imp 726 2295
+ 733 760
+ 708 2297
+ 715 2298
+ 697 2299
+ 1182 2300
= 2301 8
+ 51 2300
+ 1190 2303
= 2304 770
imp 2302 2305
imp 726 2306
all 2307
+ 759 783
+ 727 2309
+ 708 2310
+ 715 2311
+ 1200 2312
= 2313 8
+ 51 2312
+ 1208 2315
= 2316 382
imp 2314 2317
imp 775 2318
all 2319
all 2320
spec 1229 2281 1230
spec 2321 1 2322
spec 2308 704 2323
spec 2296 0 2324
mp 726 2325 843
+ 1150 2280
= 2327 703
+ 1164 2288
= 2329 743
+ 51 2288
+ 1240 2331
= 2332 852
imp 2330 2333
imp 726 2334
+ 1181 2299
= 2336 8
+ 51 2299
+ 1248 2338
= 2339 770
imp 2337 2340
imp 726 2341
all 2342
+ 1199 2311
= 2344 8
+ 51 2311
+ 1257 2346
= 2347 382
imp 2345 2348
imp 775 2349
all 2350
all 2351
spec 1274 2280 1275
spec 2352 1 2353
spec 2343 703 2354
spec 2335 8 2355
mp 726 2356 843
+ 1149 2279
= 2358 702
+ 1163 2287
= 2360 742
+ 51 2287
+ 1285 2362
= 2363 898
imp 2361 2364
imp 726 2365
+ 1180 2298
= 2367 8
+ 51 2298
+ 1293 2369
= 2370 770
imp 2368 2371
imp 726 2372
all 2373
+ 1198 2310
= 2375 8
+ 51 2310
+ 1302 2377
= 2378 382
imp 2376 2379
imp 775 2380
all 2381
all 2382
spec 1319 2279 1320
spec 2383 1 2384
spec 2374 702 2385
spec 2366 20 2386
mp 726 2387 843
+ 1148 2278
= 2389 701
+ 1162 2286
= 2391 741
+ 51 2286
+ 1330 2393
= 2394 944
imp 2392 2395
imp 726 2396
+ 1179 2297
= 2398 8
+ 51 2297
+ 1338 2400
= 2401 770
imp 2399 2402
imp 726 2403
all 2404
+ 1197 2309
= 2406 8
+ 51 2309
+ 1347 2408
= 2409 382
imp 2407 2410
imp 775 2411
all 2412
all 2413
spec 1364 2278 1365
spec 2414 1 2415
spec 2405 701 2416
spec 2397 101 2417
mp 726 2418 843
+ 55 734
+ 1375 2420
= 2421 992
imp 988 2422
imp 1059 2423
+ 55 760
+ 1383 2425
= 2426 1001
imp 997 2427
imp 1059 2428
all 2429
+ 55 783
+ 1392 2431
= 2432 382
imp 1008 2433
imp 1072 2434
all 2435
all 2436
spec 1407 716 1408
spec 2437 54 2438
spec 2430 700 2439
spec 2424 116 2440
mp 1059 2441 1102
mp 984 2442 1113
mp 2390 2419 2443
mp 2359 2388 2444
mp 2328 2357 2445
mp 2285 2326 2446
= 638 2282
= 631 0
= 2276 1452
imp 2449 2450
imp 1451 2451
= 651 0
+ 54 651
= 2454 11
imp 2453 2455
imp 1456 2456
all 2457
spec 1468 638 1469
spec 2458 1152 2459
spec 2452 2282 2460
mp 1449 2461 1538
+ 721 1158
+ 720 1157
= 2464 2281
+ 738 1170
= 2466 2289
+ 747 1174
= 2468 2292
imp 2467 2469
imp 726 2470
+ 764 1187
= 2472 8
+ 768 1191
= 2474 770
imp 2473 2475
imp 726 2476
all 2477
+ 787 1205
= 2479 8
+ 791 1209
= 2481 382
imp 2480 2482
imp 775 2483
all 2484
all 2485
+ 2012 54
+ 776 2487
+ 753 2488
+ 727 2489
+ 708 2490
+ 2491 101
= 2492 8
+ 51 2491
+ 2494 808
= 2495 382
imp 2493 2496
imp 775 2497
all 2498
all 2499
all 2500
spec 824 720 837
spec 2501 1157 2502
spec 2486 1 2503
spec 2478 2281 2504
spec 2471 0 2505
mp 726 2506 843
+ 719 1156
= 2508 2280
+ 737 1169
= 2510 2288
+ 850 1241
= 2512 2331
imp 2511 2513
imp 726 2514
+ 763 1186
= 2516 8
+ 859 1249
= 2518 770
imp 2517 2519
imp 726 2520
all 2521
+ 786 1204
= 2523 8
+ 868 1258
= 2525 382
imp 2524 2526
imp 775 2527
all 2528
all 2529
+ 2490 101
= 2531 8
+ 51 2490
+ 2533 808
= 2534 382
imp 2532 2535
imp 775 2536
all 2537
all 2538
all 2539
spec 824 719 837
spec 2540 1156 2541
spec 2530 1 2542
spec 2522 2280 2543
spec 2515 8 2544
mp 726 2545 843
+ 718 1155
= 2547 2279
+ 736 1168
= 2549 2287
+ 896 1286
= 2551 2362
imp 2550 2552
imp 726 2553
+ 762 1185
= 2555 8
+ 905 1294
= 2557 770
imp 2556 2558
imp 726 2559
all 2560
+ 785 1203
= 2562 8
+ 914 1303
= 2564 382
imp 2563 2565
imp 775 2566
all 2567
all 2568
+ 2489 101
= 2570 8
+ 51 2489
+ 2572 808
= 2573 382
imp 2571 2574
imp 775 2575
all 2576
all 2577
all 2578
spec 824 718 837
spec 2579 1155 2580
spec 2569 1 2581
spec 2561 2279 2582
spec 2554 20 2583
mp 726 2584 843
+ 717 1154
= 2586 2278
+ 735 1167
= 2588 2286
+ 942 1331
= 2590 2393
imp 2589 2591
imp 726 2592
+ 761 1184
= 2594 8
+ 951 1339
= 2596 770
imp 2595 2597
imp 726 2598
all 2599
+ 784 1202
= 2601 8
+ 960 1348
= 2603 382
imp 2602 2604
imp 775 2605
all 2606
all 2607
+ 2488 101
= 2609 8
+ 51 2488
+ 2611 808
= 2612 382
imp 2610 2613
imp 775 2614
all 2615
all 2616
all 2617
spec 824 717 837
spec 2618 1154 2619
spec 2608 1 2620
spec 2600 2278 2621
spec 2593 101 2622
mp 726 2623 843
+ 716 1153
= 2625 716
+ 734 1166
= 2627 734
+ 990 1376
= 2629 2420
imp 2628 2630
imp 1059 2631
+ 760 1183
= 2633 8
+ 999 1384
= 2635 1001
imp 2634 2636
imp 1059 2637
all 2638
+ 783 1201
= 2640 8
+ 1010 1393
= 2642 382
imp 2641 2643
imp 1072 2644
all 2645
all 2646
+ 2487 101
= 2648 8
+ 51 2487
+ 2650 1080
= 2651 382
imp 2649 2652
imp 1072 2653
all 2654
all 2655
all 2656
spec 1095 716 1096
spec 2657 1153 2658
spec 2647 54 2659
spec 2639 716 2660
spec 2632 116 2661
mp 1059 2662 1102
+ 1061 1414
= 2664 1061
imp 986 2665
imp 986 2666
= 2664 1001
imp 1419 2668
imp 986 2669
all 2670
= 2664 382
imp 1419 2672
imp 1006 2673
all 2674
all 2675
+ 1061 808
= 2677 382
imp 1079 2678
imp 1006 2679
all 2680
all 2681
all 2682
spec 1035 54 1048
spec 2683 1 2684
spec 2676 54 2685
spec 2671 54 2686
spec 2667 297 2687
mp 986 2688 1054
mp 986 2689 1054
mp 2626 2663 2690
mp 2587 2624 2691
mp 2548 2585 2692
mp 2509 2546 2693
mp 2465 2507 2694
= 567 721
+ 696 738
= 574 2697
+ 2697 0
= 631 2699
imp 604 2700
imp 2698 2701
= 650 8
= 651 11
imp 1457 2704
imp 2703 2705
all 2706
= 671 8
+ 671 20
= 2709 11
imp 340 2710
imp 2708 2711
all 2712
all 2713
spec 445 567 527
spec 2714 116 2715
spec 2707 721 2716
spec 2702 1158 2717
= 574 0
+ 1643 1152
+ 1642 1151
= 2721 720
+ 1651 1165
= 2723 738
+ 1654 1173
= 2725 747
imp 2724 2726
imp 726 2727
+ 1663 1182
= 2729 8
+ 1666 1190
= 2731 770
imp 2730 2732
imp 726 2733
all 2734
+ 1676 1200
= 2736 8
+ 1679 1208
= 2738 382
imp 2737 2739
imp 775 2740
all 2741
all 2742
+ 2012 1
+ 776 2744
+ 753 2745
+ 727 2746
+ 708 2747
+ 2748 101
= 2749 8
+ 51 2748
+ 2751 808
= 2752 382
imp 2750 2753
imp 775 2754
all 2755
all 2756
all 2757
spec 824 1642 837
spec 2758 1151 2759
spec 2743 1 2760
spec 2735 720 2761
spec 2728 0 2762
mp 726 2763 843
+ 1641 1150
= 2765 719
+ 1650 1164
= 2767 737
+ 1695 1240
= 2769 850
imp 2768 2770
imp 726 2771
+ 1662 1181
= 2773 8
+ 1702 1248
= 2775 770
imp 2774 2776
imp 726 2777
all 2778
+ 1675 1199
= 2780 8
+ 1710 1257
= 2782 382
imp 2781 2783
imp 775 2784
all 2785
all 2786
+ 2747 101
= 2788 8
+ 51 2747
+ 2790 808
= 2791 382
imp 2789 2792
imp 775 2793
all 2794
all 2795
all 2796
spec 824 1641 837
spec 2797 1150 2798
spec 2787 1 2799
spec 2779 719 2800
spec 2772 8 2801
mp 726 2802 843
+ 1640 1149
= 2804 718
+ 1649 1163
= 2806 736
+ 1726 1285
= 2808 896
imp 2807 2809
imp 726 2810
+ 1661 1180
= 2812 8
+ 1733 1293
= 2814 770
imp 2813 2815
imp 726 2816
all 2817
+ 1674 1198
= 2819 8
+ 1741 1302
= 2821 382
imp 2820 2822
imp 775 2823
all 2824
all 2825
+ 2746 101
= 2827 8
+ 51 2746
+ 2829 808
= 2830 382
imp 2828 2831
imp 775 2832
all 2833
all 2834
all 2835
spec 824 1640 837
spec 2836 1149 2837
spec 2826 1 2838
spec 2818 718 2839
spec 2811 20 2840
mp 726 2841 843
+ 1639 1148
= 2843 717
+ 1648 1162
= 2845 735
+ 1757 1330
= 2847 942
imp 2846 2848
imp 726 2849
+ 1660 1179
= 2851 8
+ 1764 1338
= 2853 770
imp 2852 2854
imp 726 2855
all 2856
+ 1673 1197
= 2858 8
+ 1772 1347
= 2860 382
imp 2859 2861
imp 775 2862
all 2863
all 2864
+ 2745 101
= 2866 8
+ 51 2745
+ 2868 808
= 2869 382
imp 2867 2870
imp 775 2871
all 2872
all 2873
all 2874
spec 824 1639 837
spec 2875 1148 2876
spec 2865 1 2877
spec 2857 717 2878
spec 2850 101 2879
mp 726 2880 843
+ 1638 709
= 2882 716
+ 1647 728
= 2884 734
+ 1788 1375
= 2886 990
imp 2885 2887
imp 726 2888
+ 1659 754
= 2890 8
+ 1795 1383
= 2892 770
imp 2891 2893
imp 726 2894
all 2895
+ 1672 777
= 2897 8
+ 1803 1392
= 2899 382
imp 2898 2900
imp 775 2901
all 2902
all 2903
+ 2744 101
= 2905 8
+ 51 2744
+ 2907 808
= 2908 382
imp 2906 2909
imp 775 2910
all 2911
all 2912
all 2913
spec 824 1638 837
spec 2914 709 2915
spec 2904 1 2916
spec 2896 716 2917
spec 2889 116 2918
mp 726 2919 843
+ 1823 1060
= 2921 1061
imp 1059 2922
imp 986 2923
= 1058 8
= 2921 1001
imp 2925 2926
imp 986 2927
all 2928
= 2921 382
imp 2925 2930
imp 1006 2931
all 2932
all 2933
+ 1 101
= 2935 8
+ 1823 808
= 2937 382
imp 2936 2938
imp 1006 2939
all 2940
all 2941
all 2942
spec 1035 1 1048
spec 2943 54 2944
spec 2934 54 2945
spec 2929 54 2946
spec 2924 297 2947
mp 986 2948 1054
mp 1059 2949 1102
mp 2883 2920 2950
mp 2844 2881 2951
mp 2805 2842 2952
mp 2766 2803 2953
mp 2722 2764 2954
= 456 1862
+ 1862 0
= 574 2957
imp 1474 2958
imp 2956 2959
= 616 8
= 650 11
imp 1474 2962
imp 2961 2963
all 2964
= 670 8
+ 670 20
= 2967 11
imp 340 2968
imp 2966 2969
all 2970
all 2971
spec 445 297 527
spec 2972 54 2973
spec 2965 1643 2974
spec 2960 1152 2975
mp 1848 2976 1946
mp 1449 2977 1538
subst 2719 2720 721 2955 2978
mp 2696 2718 2979
mp 1448 2980 1631
subst 2449 2463 2282 2695 2981
mp 2448 2462 2982
subst 2277 2283 705 2447 2983
spec 447 638 527
subst 2274 2275 705 2984 2985
mp 2249 2273 2986
= 1 1959
= 1 1475
imp 2252 2989
spec 453 1 1478
spec 2990 1959 2991
= 1 1958
= 1 450
imp 2252 2994
spec 1487 1 1488
spec 2995 1958 2996
= 1 1957
= 1 1484
imp 2252 2999
spec 1497 1 1498
spec 3000 1957 3001
= 1 1956
= 1 1494
imp 2252 3004
spec 1507 1 1508
spec 3005 1956 3006
= 1 1153
= 1 1504
imp 2252 3009
spec 1517 1 1518
spec 3010 1153 3011
= 1 1
= 1 1514
imp 2252 3014
spec 1527 1 1528
spec 3015 1 3016
refl 1
law 3018
mp 3013 3017 3019
mp 3008 3012 3020
mp 3003 3007 3021
mp 2998 3002 3022
mp 2993 2997 3023
mp 2988 2992 3024
mp 2248 2987 3025
subst 695 1961 705 2247 3026
subst 695 705 686 1955 3027
mp 692 693 3028
intro 3029
mp 649 690 3030
+ 298 0
= 3032 574
imp 3033 83
all 3034
imp 3035 83
= 610 650
imp 3037 83
all 3038
imp 3039 83
+ 650 8
= 659 3041
imp 3042 83
all 3043
imp 3044 83
imp 622 3045
imp 3040 3046
= 618 671
imp 3048 83
all 3049
imp 3050 83
+ 1135 0
+ 671 8
= 3052 3053
imp 3054 83
all 3055
imp 3056 83
imp 97 3057
imp 3051 3058
all 3059
s 670
+ 3061 0
= 3062 101
imp 3063 83
all 3064
imp 3065 83
+ 3061 20
+ 3067 0
= 3068 124
imp 3069 83
all 3070
imp 3071 83
imp 97 3072
imp 3066 3073
all 3074
all 3075
spec 133 295 527
spec 3076 567 3077
spec 3060 298 3078
spec 3047 116 3079
mp 3036 3080 527
mp 614 3081 527
mp 645 3031 3082
mp 637 639 3083
intro 3084
mp 615 630 3085
mp 595 608 3086
= 3032 456
imp 3088 83
all 3089
imp 3090 83
imp 3091 83
= 610 8
imp 3093 83
all 3094
imp 3095 83
imp 3096 83
imp 3097 603
spec 478 116 527
spec 3098 297 3099
s 1458
+ 3101 0
= 3102 1458
imp 3103 83
all 3104
imp 3105 83
spec 161 1036 527
+ 574 298
+ 3108 0
= 3109 1458
imp 3110 83
all 3111
imp 3112 83
= 3102 3108
imp 3114 83
all 3115
imp 3116 83
s 1853
+ 3118 0
+ 650 609
= 3119 3120
imp 3121 83
all 3122
imp 3123 83
+ 3120 0
= 3125 8
imp 3126 83
all 3127
imp 3128 83
= 3119 8
imp 3130 83
all 3131
imp 3132 83
imp 3129 3133
imp 3124 3134
+ 54 670
s 3136
+ 3137 0
= 3138 20
imp 3139 83
all 3140
imp 3141 83
= 3138 8
imp 3143 83
all 3144
imp 3145 83
imp 97 3146
imp 3142 3147
all 3148
+ 567 295
s 1036
spec 114 3151 527
spec 3149 3150 3152
spec 3135 1036 3153
+ 3151 116
= 3155 3150
spec 3115 116 527
+ 3101 297
= 3158 0
= 0 3108
= 3108 0
+ 721 714
+ 720 713
= 3163 704
+ 738 732
= 3165 744
+ 747 746
= 3167 749
imp 3166 3168
imp 726 3169
+ 764 758
= 3171 8
+ 768 767
= 3173 770
imp 3172 3174
imp 726 3175
all 3176
+ 787 781
= 3178 8
+ 791 790
= 3180 382
imp 3179 3181
imp 775 3182
all 3183
all 3184
spec 2501 713 2502
spec 3185 1 3186
spec 3177 704 3187
spec 3170 0 3188
mp 726 3189 843
+ 719 712
= 3191 703
+ 737 731
= 3193 743
+ 850 849
= 3195 852
imp 3194 3196
imp 726 3197
+ 763 757
= 3199 8
+ 859 858
= 3201 770
imp 3200 3202
imp 726 3203
all 3204
+ 786 780
= 3206 8
+ 868 867
= 3208 382
imp 3207 3209
imp 775 3210
all 3211
all 3212
spec 2540 712 2541
spec 3213 1 3214
spec 3205 703 3215
spec 3198 8 3216
mp 726 3217 843
+ 718 711
= 3219 702
+ 736 730
= 3221 742
+ 896 895
= 3223 898
imp 3222 3224
imp 726 3225
+ 762 756
= 3227 8
+ 905 904
= 3229 770
imp 3228 3230
imp 726 3231
all 3232
+ 785 779
= 3234 8
+ 914 913
= 3236 382
imp 3235 3237
imp 775 3238
all 3239
all 3240
spec 2579 711 2580
spec 3241 1 3242
spec 3233 702 3243
spec 3226 20 3244
mp 726 3245 843
+ 717 710
= 3247 701
+ 735 729
= 3249 741
+ 942 941
= 3251 944
imp 3250 3252
imp 726 3253
+ 761 755
= 3255 8
+ 951 950
= 3257 770
imp 3256 3258
imp 726 3259
all 3260
+ 784 778
= 3262 8
+ 960 959
= 3264 382
imp 3263 3265
imp 775 3266
all 3267
all 3268
spec 2618 710 2619
spec 3269 1 3270
spec 3261 701 3271
spec 3254 101 3272
mp 726 3273 843
+ 716 709
= 3275 700
+ 734 728
= 3277 740
+ 990 989
= 3279 992
imp 3278 3280
imp 1059 3281
+ 760 754
= 3283 8
+ 999 998
= 3285 1001
imp 3284 3286
imp 1059 3287
all 3288
+ 783 777
= 3290 8
+ 1010 1009
= 3292 382
imp 3291 3293
imp 1072 3294
all 3295
all 3296
spec 2657 709 2658
spec 3297 54 3298
spec 3289 700 3299
spec 3282 116 3300
mp 1059 3301 1102
+ 1061 1060
= 3303 1063
imp 1057 3304
imp 986 3305
= 3303 1001
imp 1067 3307
imp 986 3308
all 3309
= 3303 382
imp 1067 3311
imp 1006 3312
all 3313
all 3314
spec 2683 54 2684
spec 3315 54 3316
spec 3310 488 3317
spec 3306 297 3318
mp 986 3319 1054
mp 1057 3320 1112
mp 3276 3302 3321
mp 3248 3274 3322
mp 3220 3246 3323
mp 3192 3218 3324
mp 3164 3190 3325
= 3108 2699
imp 1145 3327
imp 2698 3328
= 3120 11
imp 1123 3330
imp 2703 3331
all 3332
spec 2714 295 2715
spec 3333 721 3334
spec 3329 714 3335
mp 2696 3336 2979
mp 1120 3337 1635
subst 3161 3162 705 3326 3338
refl 3150
law 3340
subst 3160 3150 705 3339 3341
+ 715 700
+ 697 3343
+ 449 3344
+ 696 3345
+ 51 3346
+ 3347 1158
+ 3346 1157
= 3349 704
+ 708 740
+ 715 3351
+ 697 3352
+ 449 3353
+ 3354 1170
= 3355 744
+ 51 3354
+ 3357 1174
= 3358 749
imp 3356 3359
imp 726 3360
+ 727 1975
+ 708 3362
+ 715 3363
+ 697 3364
+ 3365 1187
= 3366 8
+ 51 3365
+ 3368 1191
= 3369 770
imp 3367 3370
imp 726 3371
all 3372
+ 753 1993
+ 727 3374
+ 708 3375
+ 715 3376
+ 3377 1205
= 3378 8
+ 51 3377
+ 3380 1209
= 3381 382
imp 3379 3382
imp 775 3383
all 3384
all 3385
+ 776 2013
+ 753 3387
+ 727 3388
+ 708 3389
+ 3390 101
= 3391 8
+ 51 3390
+ 3393 808
= 3394 382
imp 3392 3395
imp 775 3396
all 3397
all 3398
all 3399
spec 824 3346 837
spec 3400 1157 3401
spec 3386 1 3402
spec 3373 704 3403
spec 3361 0 3404
mp 726 3405 843
+ 3345 1156
= 3407 703
+ 3353 1169
= 3409 743
+ 51 3353
+ 3411 1241
= 3412 852
imp 3410 3413
imp 726 3414
+ 3364 1186
= 3416 8
+ 51 3364
+ 3418 1249
= 3419 770
imp 3417 3420
imp 726 3421
all 3422
+ 3376 1204
= 3424 8
+ 51 3376
+ 3426 1258
= 3427 382
imp 3425 3428
imp 775 3429
all 3430
all 3431
+ 3389 101
= 3433 8
+ 51 3389
+ 3435 808
= 3436 382
imp 3434 3437
imp 775 3438
all 3439
all 3440
all 3441
spec 824 3345 837
spec 3442 1156 3443
spec 3432 1 3444
spec 3423 703 3445
spec 3415 8 3446
mp 726 3447 843
+ 3344 1155
= 3449 702
+ 3352 1168
= 3451 742
+ 51 3352
+ 3453 1286
= 3454 898
imp 3452 3455
imp 726 3456
+ 3363 1185
= 3458 8
+ 51 3363
+ 3460 1294
= 3461 770
imp 3459 3462
imp 726 3463
all 3464
+ 3375 1203
= 3466 8
+ 51 3375
+ 3468 1303
= 3469 382
imp 3467 3470
imp 775 3471
all 3472
all 3473
+ 3388 101
= 3475 8
+ 51 3388
+ 3477 808
= 3478 382
imp 3476 3479
imp 775 3480
all 3481
all 3482
all 3483
spec 824 3344 837
spec 3484 1155 3485
spec 3474 1 3486
spec 3465 702 3487
spec 3457 20 3488
mp 726 3489 843
+ 3343 1154
= 3491 701
+ 3351 1167
= 3493 741
+ 51 3351
+ 3495 1331
= 3496 944
imp 3494 3497
imp 726 3498
+ 3362 1184
= 3500 8
+ 51 3362
+ 3502 1339
= 3503 770
imp 3501 3504
imp 726 3505
all 3506
+ 3374 1202
= 3508 8
+ 51 3374
+ 3510 1348
= 3511 382
imp 3509 3512
imp 775 3513
all 3514
all 3515
+ 3387 101
= 3517 8
+ 51 3387
+ 3519 808
= 3520 382
imp 3518 3521
imp 775 3522
all 3523
all 3524
all 3525
spec 824 3343 837
spec 3526 1154 3527
spec 3516 1 3528
spec 3507 701 3529
spec 3499 101 3530
mp 726 3531 843
+ 51 740
+ 3533 1376
= 3534 992
imp 2169 3535
imp 1059 3536
+ 51 1975
+ 3538 1384
= 3539 1001
imp 2176 3540
imp 1059 3541
all 3542
+ 51 1993
+ 3544 1393
= 3545 382
imp 2185 3546
imp 1072 3547
all 3548
all 3549
+ 51 2013
+ 3551 1080
= 3552 382
imp 2195 3553
imp 1072 3554
all 3555
all 3556
all 3557
spec 1095 700 1096
spec 3558 1153 3559
spec 3550 54 3560
spec 3543 700 3561
spec 3537 116 3562
mp 1059 3563 1102
mp 2167 3564 2242
mp 3492 3532 3565
mp 3450 3490 3566
mp 3408 3448 3567
mp 3350 3406 3568
= 3151 3347
+ 696 3354
= 3101 3571
+ 3571 0
= 3158 3573
imp 604 3574
imp 3572 3575
= 3118 8
+ 3118 456
= 3578 11
imp 1457 3579
imp 3577 3580
all 3581
= 3137 8
+ 3137 20
= 3584 11
imp 340 3585
imp 3583 3586
all 3587
all 3588
spec 445 3151 527
spec 3589 116 3590
spec 3582 3347 3591
spec 3576 1158 3592
= 3101 0
+ 54 1036
+ 54 1458
= 3596 0
+ 1152 721
+ 1151 720
= 3599 3346
+ 1165 738
= 3601 3354
+ 1173 747
= 3603 3357
imp 3602 3604
imp 726 3605
+ 1182 764
= 3607 8
+ 1190 768
= 3609 770
imp 3608 3610
imp 726 3611
all 3612
+ 1200 787
= 3614 8
+ 1208 791
= 3616 382
imp 3615 3617
imp 775 3618
all 3619
all 3620
spec 1229 720 1230
spec 3621 1 3622
spec 3613 3346 3623
spec 3606 0 3624
mp 726 3625 843
+ 1150 719
= 3627 3345
+ 1164 737
= 3629 3353
+ 1240 850
= 3631 3411
imp 3630 3632
imp 726 3633
+ 1181 763
= 3635 8
+ 1248 859
= 3637 770
imp 3636 3638
imp 726 3639
all 3640
+ 1199 786
= 3642 8
+ 1257 868
= 3644 382
imp 3643 3645
imp 775 3646
all 3647
all 3648
spec 1274 719 1275
spec 3649 1 3650
spec 3641 3345 3651
spec 3634 8 3652
mp 726 3653 843
+ 1149 718
= 3655 3344
+ 1163 736
= 3657 3352
+ 1285 896
= 3659 3453
imp 3658 3660
imp 726 3661
+ 1180 762
= 3663 8
+ 1293 905
= 3665 770
imp 3664 3666
imp 726 3667
all 3668
+ 1198 785
= 3670 8
+ 1302 914
= 3672 382
imp 3671 3673
imp 775 3674
all 3675
all 3676
spec 1319 718 1320
spec 3677 1 3678
spec 3669 3344 3679
spec 3662 20 3680
mp 726 3681 843
+ 1148 717
= 3683 3343
+ 1162 735
= 3685 3351
+ 1330 942
= 3687 3495
imp 3686 3688
imp 726 3689
+ 1179 761
= 3691 8
+ 1338 951
= 3693 770
imp 3692 3694
imp 726 3695
all 3696
+ 1197 784
= 3698 8
+ 1347 960
= 3700 382
imp 3699 3701
imp 775 3702
all 3703
all 3704
spec 1364 717 1365
spec 3705 1 3706
spec 3697 3343 3707
spec 3690 101 3708
mp 726 3709 843
+ 1375 990
= 3711 3533
imp 988 3712
imp 726 3713
+ 1383 999
= 3715 770
imp 997 3716
imp 726 3717
all 3718
+ 1392 1010
= 3720 382
imp 1008 3721
imp 775 3722
all 3723
all 3724
spec 1816 716 1817
spec 3725 1 3726
spec 3719 700 3727
spec 3714 116 3728
mp 726 3729 843
mp 984 3730 1113
mp 3684 3710 3731
mp 3656 3682 3732
mp 3628 3654 3733
mp 3600 3626 3734
= 1036 721
= 3596 1452
imp 1637 3737
imp 1451 3738
= 1853 0
+ 54 1853
= 3741 11
imp 3740 3742
imp 1456 3743
all 3744
spec 1468 1036 1469
spec 3745 1152 3746
spec 3739 721 3747
mp 1449 3748 1538
mp 3736 3749 1948
subst 3597 3598 3347 3735 3750
spec 447 1036 527
subst 3594 3595 3347 3751 3752
mp 3570 3593 3753
mp 1448 3754 1631
subst 3159 3348 705 3569 3755
subst 3159 705 3150 3342 3756
mp 3156 3157 3757
intro 3758
mp 3117 3154 3759
+ 650 0
= 3761 54
imp 3762 83
all 3763
imp 3764 83
+ 54 8
= 3125 3766
imp 3767 83
all 3768
imp 3769 83
imp 3096 3770
imp 3765 3771
+ 671 0
= 3773 54
imp 3774 83
all 3775
imp 3776 83
+ 2709 0
= 3778 3766
imp 3779 83
all 3780
imp 3781 83
imp 97 3782
imp 3777 3783
all 3784
+ 798 54
+ 3786 0
= 3787 101
imp 3788 83
all 3789
imp 3790 83
+ 3786 20
+ 3792 0
= 3793 124
imp 3794 83
all 3795
imp 3796 83
imp 97 3797
imp 3791 3798
all 3799
all 3800
spec 133 567 527
spec 3801 54 3802
spec 3785 295 3803
spec 3772 297 3804
mp 585 3805 527
mp 3091 3806 527
mp 3113 3760 3807
mp 3106 3107 3808
intro 3809
mp 3092 3100 3810
mp 590 3087 3811
intro 3812
= 489 8
imp 3814 83
all 3815
imp 3816 83
imp 3817 83
= 11 54
imp 3819 83
all 3820
imp 3821 83
imp 3818 3822
spec 478 54 527
spec 3823 567 3824
mp 579 3825 527
mp 585 3813 3826
mp 580 527 3827
mp 83 527 3828
intro 3829
= 101 54
+ 297 116
s 3832
+ 3833 0
= 3834 574
imp 3835 83
all 3836
imp 3837 83
imp 3838 83
= 581 3832
imp 3840 83
all 3841
imp 3842 83
+ 54 3832
+ 3844 456
s 3845
+ 3846 0
= 3847 3845
imp 3848 83
all 3849
imp 3850 83
+ 54 459
+ 3852 297
spec 161 3853 527
+ 116 574
+ 3855 298
+ 3856 0
= 3857 3845
imp 3858 83
all 3859
imp 3860 83
= 3847 3856
imp 3862 83
all 3863
imp 3864 83
+ 54 457
+ 3866 616
s 3867
+ 3868 0
+ 297 650
+ 3870 609
= 3869 3871
imp 3872 83
all 3873
imp 3874 83
+ 3871 0
= 3876 8
imp 3877 83
all 3878
imp 3879 83
= 3869 8
imp 3881 83
all 3882
imp 3883 83
imp 3880 3884
imp 3875 3885
+ 616 456
+ 54 3887
+ 3888 670
s 3889
+ 3890 0
= 3891 20
imp 3892 83
all 3893
imp 3894 83
= 3891 8
imp 3896 83
all 3897
imp 3898 83
imp 97 3899
imp 3895 3900
all 3901
+ 101 567
+ 3903 295
s 3853
spec 114 3905 527
spec 3902 3904 3906
spec 3886 3853 3907
+ 3905 1
= 3909 3904
spec 3863 1 527
+ 3846 1
= 3912 0
* 54 101
+ 3914 701
+ 449 3915
+ 696 3916
+ 51 3917
= 0 3856
= 3856 0
+ 3914 717
+ 449 3921
+ 696 3922
+ 51 3923
+ 3924 714
+ 3923 713
= 3926 3917
+ 698 735
+ 697 3928
+ 449 3929
+ 3930 732
+ 698 741
+ 697 3932
+ 449 3933
= 3931 3934
+ 51 3930
+ 3936 746
+ 51 3934
= 3937 3938
imp 3935 3939
imp 726 3940
+ 699 761
+ 715 3942
+ 697 3943
+ 3944 758
= 3945 8
+ 51 3944
+ 3947 767
= 3948 770
imp 3946 3949
imp 726 3950
all 3951
+ 733 784
+ 708 3953
+ 715 3954
+ 3955 781
= 3956 8
+ 51 3955
+ 3958 790
= 3959 382
imp 3957 3960
imp 775 3961
all 3962
all 3963
+ 759 2488
+ 727 3965
+ 708 3966
+ 3967 101
= 3968 8
+ 51 3967
+ 3970 808
= 3971 382
imp 3969 3972
imp 775 3973
all 3974
all 3975
all 3976
spec 824 3923 837
spec 3977 713 3978
spec 3964 1 3979
spec 3952 3917 3980
spec 3941 0 3981
mp 726 3982 843
+ 3922 712
= 3984 3916
+ 3929 731
= 3986 3933
+ 51 3929
+ 3988 849
+ 51 3933
= 3989 3990
imp 3987 3991
imp 726 3992
+ 3943 757
= 3994 8
+ 51 3943
+ 3996 858
= 3997 770
imp 3995 3998
imp 726 3999
all 4000
+ 3954 780
= 4002 8
+ 51 3954
+ 4004 867
= 4005 382
imp 4003 4006
imp 775 4007
all 4008
all 4009
+ 3966 101
= 4011 8
+ 51 3966
+ 4013 808
= 4014 382
imp 4012 4015
imp 775 4016
all 4017
all 4018
all 4019
spec 824 3922 837
spec 4020 712 4021
spec 4010 1 4022
spec 4001 3916 4023
spec 3993 8 4024
mp 726 4025 843
+ 3921 711
= 4027 3915
+ 3928 730
= 4029 3932
+ 51 3928
+ 4031 895
+ 51 3932
= 4032 4033
imp 4030 4034
imp 726 4035
+ 3942 756
= 4037 8
+ 51 3942
+ 4039 904
= 4040 770
imp 4038 4041
imp 726 4042
all 4043
+ 3953 779
= 4045 8
+ 51 3953
+ 4047 913
= 4048 382
imp 4046 4049
imp 775 4050
all 4051
all 4052
+ 3965 101
= 4054 8
+ 51 3965
+ 4056 808
= 4057 382
imp 4055 4058
imp 775 4059
all 4060
all 4061
all 4062
spec 824 3921 837
spec 4063 711 4064
spec 4053 1 4065
spec 4044 3915 4066
spec 4036 20 4067
mp 726 4068 843
+ 55 735
+ 4070 941
+ 55 741
= 4071 4072
imp 3250 4073
imp 986 4074
+ 55 761
+ 4076 950
= 4077 1001
imp 3256 4078
imp 986 4079
all 4080
+ 55 784
+ 4082 959
= 4083 382
imp 3263 4084
imp 1006 4085
all 4086
all 4087
+ 55 2488
+ 4089 808
= 4090 382
imp 2610 4091
imp 1006 4092
all 4093
all 4094
all 4095
spec 1035 717 1048
spec 4096 710 4097
spec 4088 54 4098
spec 4081 701 4099
spec 4075 101 4100
mp 986 4101 1054
mp 3248 4102 3322
mp 4028 4069 4103
mp 3985 4026 4104
mp 3927 3983 4105
= 3903 3924
+ 696 3930
= 3855 4108
+ 4108 0
= 3856 4110
imp 1145 4111
imp 4109 4112
= 3870 8
= 3871 11
imp 1123 4115
imp 4114 4116
all 4117
+ 456 671
= 4119 8
+ 4119 20
= 4121 11
imp 340 4122
imp 4120 4123
all 4124
all 4125
spec 445 3903 527
spec 4126 295 4127
spec 4118 3924 4128
spec 4113 714 4129
= 3855 0
+ 3914 1956
+ 449 4132
+ 696 4133
+ 51 4134
+ 4135 721
+ 4134 720
= 4137 3923
+ 698 1964
+ 697 4139
+ 449 4140
+ 4141 738
= 4142 3930
+ 51 4141
+ 4144 747
= 4145 3936
imp 4143 4146
imp 726 4147
+ 699 1980
+ 715 4149
+ 697 4150
+ 4151 764
= 4152 8
+ 51 4151
+ 4154 768
= 4155 770
imp 4153 4156
imp 726 4157
all 4158
+ 733 1998
+ 708 4160
+ 715 4161
+ 4162 787
= 4163 8
+ 51 4162
+ 4165 791
= 4166 382
imp 4164 4167
imp 775 4168
all 4169
all 4170
+ 799 1
+ 776 4172
+ 759 4173
+ 727 4174
+ 708 4175
+ 4176 101
= 4177 8
+ 51 4176
+ 4179 808
= 4180 382
imp 4178 4181
imp 775 4182
all 4183
all 4184
all 4185
spec 824 4134 837
spec 4186 720 4187
spec 4171 1 4188
spec 4159 3923 4189
spec 4148 0 4190
mp 726 4191 843
+ 4133 719
= 4193 3922
+ 4140 737
= 4195 3929
+ 51 4140
+ 4197 850
= 4198 3988
imp 4196 4199
imp 726 4200
+ 4150 763
= 4202 8
+ 51 4150
+ 4204 859
= 4205 770
imp 4203 4206
imp 726 4207
all 4208
+ 4161 786
= 4210 8
+ 51 4161
+ 4212 868
= 4213 382
imp 4211 4214
imp 775 4215
all 4216
all 4217
+ 4175 101
= 4219 8
+ 51 4175
+ 4221 808
= 4222 382
imp 4220 4223
imp 775 4224
all 4225
all 4226
all 4227
spec 824 4133 837
spec 4228 719 4229
spec 4218 1 4230
spec 4209 3922 4231
spec 4201 8 4232
mp 726 4233 843
+ 4132 718
= 4235 3921
+ 4139 736
= 4237 3928
+ 51 4139
+ 4239 896
= 4240 4031
imp 4238 4241
imp 726 4242
+ 4149 762
= 4244 8
+ 51 4149
+ 4246 905
= 4247 770
imp 4245 4248
imp 726 4249
all 4250
+ 4160 785
= 4252 8
+ 51 4160
+ 4254 914
= 4255 382
imp 4253 4256
imp 775 4257
all 4258
all 4259
+ 4174 101
= 4261 8
+ 51 4174
+ 4263 808
= 4264 382
imp 4262 4265
imp 775 4266
all 4267
all 4268
all 4269
spec 824 4132 837
spec 4270 718 4271
spec 4260 1 4272
spec 4251 3921 4273
spec 4243 20 4274
mp 726 4275 843
+ 1956 717
= 4277 717
+ 1964 735
= 4279 735
+ 55 1964
+ 4281 942
= 4282 4070
imp 4280 4283
imp 986 4284
+ 1980 761
= 4286 8
+ 55 1980
+ 4288 951
= 4289 1001
imp 4287 4290
imp 986 4291
all 4292
+ 1998 784
= 4294 8
+ 55 1998
+ 4296 960
= 4297 382
imp 4295 4298
imp 1006 4299
all 4300
all 4301
+ 4173 101
= 4303 8
+ 55 4173
+ 4305 808
= 4306 382
imp 4304 4307
imp 1006 4308
all 4309
all 4310
all 4311
spec 1035 1956 1048
spec 4312 717 4313
spec 4302 54 4314
spec 4293 717 4315
spec 4285 101 4316
mp 986 4317 1054
+ 1153 716
= 4319 716
+ 1166 734
= 4321 734
+ 2170 990
= 4323 990
imp 4322 4324
imp 726 4325
+ 1183 760
= 4327 8
+ 2178 999
= 4329 770
imp 4328 4330
imp 726 4331
all 4332
+ 1201 783
= 4334 8
+ 2187 1010
= 4336 382
imp 4335 4337
imp 775 4338
all 4339
all 4340
+ 4172 101
= 4342 8
+ 51 4172
+ 4344 808
= 4345 382
imp 4343 4346
imp 775 4347
all 4348
all 4349
all 4350
spec 824 1153 837
spec 4351 716 4352
spec 4341 1 4353
spec 4333 716 4354
spec 4326 116 4355
mp 726 4356 843
+ 1414 1061
= 4358 1061
imp 1059 4359
imp 1059 4360
= 4358 1001
imp 2925 4362
imp 1059 4363
all 4364
= 4358 382
imp 2925 4366
imp 1072 4367
all 4368
all 4369
+ 1414 1080
= 4371 382
imp 2936 4372
imp 1072 4373
all 4374
all 4375
all 4376
spec 1095 1 1096
spec 4377 54 4378
spec 4370 54 4379
spec 4365 54 4380
spec 4361 297 4381
mp 1059 4382 1102
mp 1059 4383 1102
mp 4320 4357 4384
mp 4278 4318 4385
mp 4236 4276 4386
mp 4194 4234 4387
mp 4138 4192 4388
= 101 4135
+ 696 4141
= 116 4391
+ 4391 0
= 3855 4393
imp 2719 4394
imp 4392 4395
= 297 8
= 650 0
= 3870 11
imp 4398 4399
imp 4397 4400
all 4401
= 456 8
+ 456 20
= 4404 11
imp 340 4405
imp 4403 4406
all 4407
all 4408
spec 445 101 527
spec 4409 567 4410
spec 4402 4135 4411
spec 4396 721 4412
= 0 4391
= 4391 0
spec 6 101 527
+ 1 4134
+ 1 4141
= 4418 5
= 4141 0
+ 1 4133
+ 1 4140
= 4422 5
= 4140 0
+ 1 4132
+ 1 4139
= 4426 5
= 4139 0
+ 101 1
add0 101
law 4430
+ 101 1956
+ 116 1964
= 4433 117
= 1964 0
+ 1 1153
+ 1 1166
= 4437 5
refl 4436
law 4439
subst 4438 1153 1 1575 4440
= 1964 1579
refl 1956
law 4443
subst 4442 715 1 1900 4444
subst 4435 4436 725 4441 4445
subst 4435 725 1 1569 4446
refl 4432
law 4448
subst 4434 1956 1 4447 4449
+ 0 1964
= 4139 4451
spec 56 101 527
refl 4132
law 4454
subst 4452 3914 101 4453 4455
subst 4428 4432 4429 4450 4456
subst 4428 4429 101 4431 4457
refl 4425
law 4459
subst 4427 4132 101 4458 4460
+ 0 4139
= 4140 4462
refl 4133
law 4464
subst 4463 449 1 1603 4465
subst 4424 4425 2935 4461 4466
subst 4424 2935 101 4416 4467
refl 4421
law 4469
subst 4423 4133 101 4468 4470
+ 0 4140
= 4141 4472
refl 4134
law 4474
subst 4473 696 1 1614 4475
subst 4420 4421 2935 4471 4476
subst 4420 2935 101 4416 4477
refl 4417
law 4479
subst 4419 4134 101 4478 4480
+ 0 4141
= 4391 4482
refl 4135
law 4484
subst 4483 51 1 1625 4485
subst 4415 4417 2935 4481 4486
subst 4415 2935 101 4416 4487
subst 4414 4135 101 4488 4485
mp 4390 4413 4489
mp 2696 4490 2979
subst 4131 4136 3924 4389 4491
mp 4107 4130 4492
mp 1120 4493 1635
subst 3920 3925 3918 4106 4494
refl 3904
law 4496
subst 3919 3904 3918 4495 4497
+ 3918 1960
+ 3917 1959
= 4500 3917
+ 3934 1967
= 4502 3934
+ 3938 1970
= 4504 3938
imp 4503 4505
imp 726 4506
+ 699 1976
+ 715 4508
+ 697 4509
+ 4510 1983
= 4511 8
+ 51 4510
+ 4513 1987
= 4514 770
imp 4512 4515
imp 726 4516
all 4517
+ 733 1994
+ 708 4519
+ 715 4520
+ 4521 2001
= 4522 8
+ 51 4521
+ 4524 2005
= 4525 382
imp 4523 4526
imp 775 4527
all 4528
all 4529
+ 759 2014
+ 727 4531
+ 708 4532
+ 4533 101
= 4534 8
+ 51 4533
+ 4536 808
= 4537 382
imp 4535 4538
imp 775 4539
all 4540
all 4541
all 4542
spec 824 3917 837
spec 4543 1959 4544
spec 4530 1 4545
spec 4518 3917 4546
spec 4507 0 4547
mp 726 4548 843
+ 3916 1958
= 4550 3916
+ 3933 1966
= 4552 3933
+ 3990 2038
= 4554 3990
imp 4553 4555
imp 726 4556
+ 4509 1982
= 4558 8
+ 51 4509
+ 4560 2046
= 4561 770
imp 4559 4562
imp 726 4563
all 4564
+ 4520 2000
= 4566 8
+ 51 4520
+ 4568 2055
= 4569 382
imp 4567 4570
imp 775 4571
all 4572
all 4573
+ 4532 101
= 4575 8
+ 51 4532
+ 4577 808
= 4578 382
imp 4576 4579
imp 775 4580
all 4581
all 4582
all 4583
spec 824 3916 837
spec 4584 1958 4585
spec 4574 1 4586
spec 4565 3916 4587
spec 4557 8 4588
mp 726 4589 843
+ 3915 1957
= 4591 3915
+ 3932 1965
= 4593 3932
+ 4033 2082
= 4595 4033
imp 4594 4596
imp 726 4597
+ 4508 1981
= 4599 8
+ 51 4508
+ 4601 2090
= 4602 770
imp 4600 4603
imp 726 4604
all 4605
+ 4519 1999
= 4607 8
+ 51 4519
+ 4609 2099
= 4610 382
imp 4608 4611
imp 775 4612
all 4613
all 4614
+ 4531 101
= 4616 8
+ 51 4531
+ 4618 808
= 4619 382
imp 4617 4620
imp 775 4621
all 4622
all 4623
all 4624
spec 824 3915 837
spec 4625 1957 4626
spec 4615 1 4627
spec 4606 3915 4628
spec 4598 20 4629
mp 726 4630 843
+ 4072 2126
= 4632 4072
imp 2125 4633
imp 986 4634
+ 55 1976
+ 4636 2134
= 4637 1001
imp 2132 4638
imp 986 4639
all 4640
+ 55 1994
+ 4642 2143
= 4643 382
imp 2141 4644
imp 1006 4645
all 4646
all 4647
+ 55 2014
+ 4649 808
= 4650 382
imp 2151 4651
imp 1006 4652
all 4653
all 4654
all 4655
spec 1035 701 1048
spec 4656 1956 4657
spec 4648 54 4658
spec 4641 701 4659
spec 4635 101 4660
mp 986 4661 1054
mp 2123 4662 2243
mp 4592 4631 4663
mp 4551 4590 4664
mp 4501 4549 4665
= 3905 3918
+ 696 3934
= 3846 4668
+ 4668 0
= 3912 4670
imp 2252 4671
imp 4669 4672
= 3868 8
+ 3868 1
= 4675 11
imp 2252 4676
imp 4674 4677
all 4678
= 3890 8
+ 3890 20
= 4681 11
imp 340 4682
imp 4680 4683
all 4684
all 4685
spec 445 3905 527
spec 4686 1 4687
spec 4679 3918 4688
spec 4673 1960 4689
= 3846 0
+ 54 3853
+ 54 3845
= 4693 0
+ 3914 2278
+ 449 4695
+ 696 4696
+ 51 4697
+ 1152 4698
+ 1151 4697
= 4700 3917
+ 698 2286
+ 697 4702
+ 449 4703
+ 1165 4704
= 4705 3934
+ 51 4704
+ 1173 4707
= 4708 3938
imp 4706 4709
imp 726 4710
+ 699 2297
+ 715 4712
+ 697 4713
+ 1182 4714
= 4715 8
+ 51 4714
+ 1190 4717
= 4718 770
imp 4716 4719
imp 726 4720
all 4721
+ 733 2309
+ 708 4723
+ 715 4724
+ 1200 4725
= 4726 8
+ 51 4725
+ 1208 4728
= 4729 382
imp 4727 4730
imp 775 4731
all 4732
all 4733
spec 1229 4697 1230
spec 4734 1 4735
spec 4722 3917 4736
spec 4711 0 4737
mp 726 4738 843
+ 1150 4696
= 4740 3916
+ 1164 4703
= 4742 3933
+ 51 4703
+ 1240 4744
= 4745 3990
imp 4743 4746
imp 726 4747
+ 1181 4713
= 4749 8
+ 51 4713
+ 1248 4751
= 4752 770
imp 4750 4753
imp 726 4754
all 4755
+ 1199 4724
= 4757 8
+ 51 4724
+ 1257 4759
= 4760 382
imp 4758 4761
imp 775 4762
all 4763
all 4764
spec 1274 4696 1275
spec 4765 1 4766
spec 4756 3916 4767
spec 4748 8 4768
mp 726 4769 843
+ 1149 4695
= 4771 3915
+ 1163 4702
= 4773 3932
+ 51 4702
+ 1285 4775
= 4776 4033
imp 4774 4777
imp 726 4778
+ 1180 4712
= 4780 8
+ 51 4712
+ 1293 4782
= 4783 770
imp 4781 4784
imp 726 4785
all 4786
+ 1198 4723
= 4788 8
+ 51 4723
+ 1302 4790
= 4791 382
imp 4789 4792
imp 775 4793
all 4794
all 4795
spec 1319 4695 1320
spec 4796 1 4797
spec 4787 3915 4798
spec 4779 20 4799
mp 726 4800 843
+ 55 2286
+ 1330 4802
= 4803 4072
imp 2392 4804
imp 1059 4805
+ 55 2297
+ 1338 4807
= 4808 1001
imp 2399 4809
imp 1059 4810
all 4811
+ 55 2309
+ 1347 4813
= 4814 382
imp 2407 4815
imp 1072 4816
all 4817
all 4818
+ 1357 1080
= 4820 382
imp 1356 4821
imp 1072 4822
all 4823
all 4824
all 4825
spec 1095 1148 1096
spec 4826 2278 4827
spec 4819 54 4828
spec 4812 701 4829
spec 4806 101 4830
mp 1059 4831 1102
mp 2390 4832 2443
mp 4772 4801 4833
mp 4741 4770 4834
mp 4701 4739 4835
= 3853 4698
= 3845 0
= 4693 1452
imp 4838 4839
imp 1451 4840
= 3867 0
+ 54 3867
= 4843 11
imp 4842 4844
imp 1456 4845
all 4846
spec 1468 3853 1469
spec 4847 1152 4848
spec 4841 4698 4849
mp 1449 4850 1538
+ 3914 710
+ 449 4852
+ 696 4853
+ 51 4854
+ 4855 1643
+ 4854 1642
= 4857 4697
+ 698 729
+ 697 4859
+ 449 4860
+ 4861 1651
= 4862 4704
+ 51 4861
+ 4864 1654
= 4865 4707
imp 4863 4866
imp 726 4867
+ 699 755
+ 715 4869
+ 697 4870
+ 4871 1663
= 4872 8
+ 51 4871
+ 4874 1666
= 4875 770
imp 4873 4876
imp 726 4877
all 4878
+ 733 778
+ 708 4880
+ 715 4881
+ 4882 1676
= 4883 8
+ 51 4882
+ 4885 1679
= 4886 382
imp 4884 4887
imp 775 4888
all 4889
all 4890
+ 759 801
+ 727 4892
+ 708 4893
+ 4894 101
= 4895 8
+ 51 4894
+ 4897 808
= 4898 382
imp 4896 4899
imp 775 4900
all 4901
all 4902
all 4903
spec 824 4854 837
spec 4904 1642 4905
spec 4891 1 4906
spec 4879 4697 4907
spec 4868 0 4908
mp 726 4909 843
+ 4853 1641
= 4911 4696
+ 4860 1650
= 4913 4703
+ 51 4860
+ 4915 1695
= 4916 4744
imp 4914 4917
imp 726 4918
+ 4870 1662
= 4920 8
+ 51 4870
+ 4922 1702
= 4923 770
imp 4921 4924
imp 726 4925
all 4926
+ 4881 1675
= 4928 8
+ 51 4881
+ 4930 1710
= 4931 382
imp 4929 4932
imp 775 4933
all 4934
all 4935
+ 4893 101
= 4937 8
+ 51 4893
+ 4939 808
= 4940 382
imp 4938 4941
imp 775 4942
all 4943
all 4944
all 4945
spec 824 4853 837
spec 4946 1641 4947
spec 4936 1 4948
spec 4927 4696 4949
spec 4919 8 4950
mp 726 4951 843
+ 4852 1640
= 4953 4695
+ 4859 1649
= 4955 4702
+ 51 4859
+ 4957 1726
= 4958 4775
imp 4956 4959
imp 726 4960
+ 4869 1661
= 4962 8
+ 51 4869
+ 4964 1733
= 4965 770
imp 4963 4966
imp 726 4967
all 4968
+ 4880 1674
= 4970 8
+ 51 4880
+ 4972 1741
= 4973 382
imp 4971 4974
imp 775 4975
all 4976
all 4977
+ 4892 101
= 4979 8
+ 51 4892
+ 4981 808
= 4982 382
imp 4980 4983
imp 775 4984
all 4985
all 4986
all 4987
spec 824 4852 837
spec 4988 1640 4989
spec 4978 1 4990
spec 4969 4695 4991
spec 4961 20 4992
mp 726 4993 843
+ 710 1639
= 4995 2278
+ 729 1648
= 4997 2286
+ 55 729
+ 4999 1757
= 5000 4802
imp 4998 5001
imp 986 5002
+ 755 1660
= 5004 8
+ 55 755
+ 5006 1764
= 5007 1001
imp 5005 5008
imp 986 5009
all 5010
+ 778 1673
= 5012 8
+ 55 778
+ 5014 1772
= 5015 382
imp 5013 5016
imp 1006 5017
all 5018
all 5019
+ 55 801
+ 5021 808
= 5022 382
imp 968 5023
imp 1006 5024
all 5025
all 5026
all 5027
spec 1035 710 1048
spec 5028 1639 5029
spec 5020 54 5030
spec 5011 2278 5031
spec 5003 101 5032
mp 986 5033 1054
+ 989 1788
= 5035 2420
imp 1787 5036
imp 986 5037
+ 998 1795
= 5039 1001
imp 1794 5040
imp 986 5041
all 5042
+ 1009 1803
= 5044 382
imp 1802 5045
imp 1006 5046
all 5047
all 5048
spec 1026 1638 1049
spec 5049 54 5050
spec 5043 716 5051
spec 5038 116 5052
mp 986 5053 1054
mp 1785 5054 1842
mp 4996 5034 5055
mp 4954 4994 5056
mp 4912 4952 5057
mp 4858 4910 5058
= 3852 4855
+ 696 4861
= 3844 5061
+ 5061 0
= 3845 5063
imp 1457 5064
imp 5062 5065
= 3866 8
= 3867 11
imp 1852 5068
imp 5067 5069
all 5070
= 3888 8
+ 3888 20
= 5073 11
imp 340 5074
imp 5072 5075
all 5076
all 5077
spec 445 3852 527
spec 5078 297 5079
spec 5071 4855 5080
spec 5066 1643 5081
= 3844 0
+ 3914 1154
+ 449 5084
+ 696 5085
+ 51 5086
+ 1152 5087
+ 1151 5086
= 5089 4854
+ 698 1167
+ 697 5091
+ 449 5092
+ 1165 5093
= 5094 4861
+ 51 5093
+ 1173 5096
= 5097 4864
imp 5095 5098
imp 726 5099
+ 699 1184
+ 715 5101
+ 697 5102
+ 1182 5103
= 5104 8
+ 51 5103
+ 1190 5106
= 5107 770
imp 5105 5108
imp 726 5109
all 5110
+ 733 1202
+ 708 5112
+ 715 5113
+ 1200 5114
= 5115 8
+ 51 5114
+ 1208 5117
= 5118 382
imp 5116 5119
imp 775 5120
all 5121
all 5122
spec 1229 5086 1230
spec 5123 1 5124
spec 5111 4854 5125
spec 5100 0 5126
mp 726 5127 843
+ 1150 5085
= 5129 4853
+ 1164 5092
= 5131 4860
+ 51 5092
+ 1240 5133
= 5134 4915
imp 5132 5135
imp 726 5136
+ 1181 5102
= 5138 8
+ 51 5102
+ 1248 5140
= 5141 770
imp 5139 5142
imp 726 5143
all 5144
+ 1199 5113
= 5146 8
+ 51 5113
+ 1257 5148
= 5149 382
imp 5147 5150
imp 775 5151
all 5152
all 5153
spec 1274 5085 1275
spec 5154 1 5155
spec 5145 4853 5156
spec 5137 8 5157
mp 726 5158 843
+ 1149 5084
= 5160 4852
+ 1163 5091
= 5162 4859
+ 51 5091
+ 1285 5164
= 5165 4957
imp 5163 5166
imp 726 5167
+ 1180 5101
= 5169 8
+ 51 5101
+ 1293 5171
= 5172 770
imp 5170 5173
imp 726 5174
all 5175
+ 1198 5112
= 5177 8
+ 51 5112
+ 1302 5179
= 5180 382
imp 5178 5181
imp 775 5182
all 5183
all 5184
spec 1319 5084 1320
spec 5185 1 5186
spec 5176 4852 5187
spec 5168 20 5188
mp 726 5189 843
+ 55 1167
+ 1330 5191
= 5192 4999
imp 1329 5193
imp 1059 5194
+ 55 1184
+ 1338 5196
= 5197 1001
imp 1337 5198
imp 1059 5199
all 5200
+ 55 1202
+ 1347 5202
= 5203 382
imp 1346 5204
imp 1072 5205
all 5206
all 5207
spec 4826 1154 4827
spec 5208 54 5209
spec 5201 710 5210
spec 5195 101 5211
mp 1059 5212 1102
mp 1327 5213 1443
mp 5161 5190 5214
mp 5130 5159 5215
mp 5090 5128 5216
= 459 5087
= 3832 0
= 3844 1452
imp 5219 5220
imp 1451 5221
= 457 0
= 3866 11
imp 5223 5224
imp 1456 5225
all 5226
spec 1468 459 1469
spec 5227 1152 5228
spec 5222 5087 5229
mp 1449 5230 1538
+ 1158 4135
+ 1157 4134
= 5233 5086
+ 1170 4141
= 5235 5093
+ 1174 4144
= 5237 5096
imp 5236 5238
imp 726 5239
+ 1187 4151
= 5241 8
+ 1191 4154
= 5243 770
imp 5242 5244
imp 726 5245
all 5246
+ 1205 4162
= 5248 8
+ 1209 4165
= 5250 382
imp 5249 5251
imp 775 5252
all 5253
all 5254
+ 782 4172
+ 753 5256
+ 727 5257
+ 708 5258
+ 5259 101
= 5260 8
+ 51 5259
+ 5262 808
= 5263 382
imp 5261 5264
imp 775 5265
all 5266
all 5267
all 5268
spec 824 1157 837
spec 5269 4134 5270
spec 5255 1 5271
spec 5247 5086 5272
spec 5240 0 5273
mp 726 5274 843
+ 1156 4133
= 5276 5085
+ 1169 4140
= 5278 5092
+ 1241 4197
= 5280 5133
imp 5279 5281
imp 726 5282
+ 1186 4150
= 5284 8
+ 1249 4204
= 5286 770
imp 5285 5287
imp 726 5288
all 5289
+ 1204 4161
= 5291 8
+ 1258 4212
= 5293 382
imp 5292 5294
imp 775 5295
all 5296
all 5297
+ 5258 101
= 5299 8
+ 51 5258
+ 5301 808
= 5302 382
imp 5300 5303
imp 775 5304
all 5305
all 5306
all 5307
spec 824 1156 837
spec 5308 4133 5309
spec 5298 1 5310
spec 5290 5085 5311
spec 5283 8 5312
mp 726 5313 843
+ 1155 4132
= 5315 5084
+ 1168 4139
= 5317 5091
+ 1286 4239
= 5319 5164
imp 5318 5320
imp 726 5321
+ 1185 4149
= 5323 8
+ 1294 4246
= 5325 770
imp 5324 5326
imp 726 5327
all 5328
+ 1203 4160
= 5330 8
+ 1303 4254
= 5332 382
imp 5331 5333
imp 775 5334
all 5335
all 5336
+ 5257 101
= 5338 8
+ 51 5257
+ 5340 808
= 5341 382
imp 5339 5342
imp 775 5343
all 5344
all 5345
all 5346
spec 824 1155 837
spec 5347 4132 5348
spec 5337 1 5349
spec 5329 5084 5350
spec 5322 20 5351
mp 726 5352 843
+ 1154 1956
= 5354 1154
+ 1167 1964
= 5356 1167
+ 1331 4281
= 5358 5191
imp 5357 5359
imp 1059 5360
+ 1184 1980
= 5362 8
+ 1339 4288
= 5364 1001
imp 5363 5365
imp 1059 5366
all 5367
+ 1202 1998
= 5369 8
+ 1348 4296
= 5371 382
imp 5370 5372
imp 1072 5373
all 5374
all 5375
+ 5256 101
= 5377 8
+ 51 5256
+ 5379 1080
= 5380 382
imp 5378 5381
imp 1072 5382
all 5383
all 5384
all 5385
spec 1095 1154 1096
spec 5386 1956 5387
spec 5376 54 5388
spec 5368 1154 5389
spec 5361 101 5390
mp 1059 5391 1102
+ 1153 1153
= 5393 1153
+ 1166 1166
= 5395 1166
+ 1376 2170
= 5397 1376
imp 5396 5398
imp 986 5399
+ 1183 1183
= 5401 8
+ 1384 2178
= 5403 1001
imp 5402 5404
imp 986 5405
all 5406
+ 1201 1201
= 5408 8
+ 1393 2187
= 5410 382
imp 5409 5411
imp 1006 5412
all 5413
all 5414
+ 55 4172
+ 5416 808
= 5417 382
imp 4343 5418
imp 1006 5419
all 5420
all 5421
all 5422
spec 1035 1153 1048
spec 5423 1153 5424
spec 5415 54 5425
spec 5407 1153 5426
spec 5400 116 5427
mp 986 5428 1054
+ 1414 1414
= 5430 1414
imp 726 5431
imp 726 5432
= 725 8
= 5430 770
imp 5434 5435
imp 726 5436
all 5437
= 5430 382
imp 5434 5439
imp 775 5440
all 5441
all 5442
+ 1414 808
= 5444 382
imp 2936 5445
imp 775 5446
all 5447
all 5448
all 5449
spec 824 1 837
spec 5450 1 5451
spec 5443 1 5452
spec 5438 1 5453
spec 5433 297 5454
mp 726 5455 843
mp 726 5456 843
mp 5394 5429 5457
mp 5355 5392 5458
mp 5316 5353 5459
mp 5277 5314 5460
mp 5234 5275 5461
= 297 1540
= 116 0
+ 1540 0
= 3832 5465
imp 5464 5466
imp 5463 5467
= 457 11
imp 604 5469
imp 4403 5470
all 5471
+ 616 20
= 5473 11
imp 340 5474
imp 2961 5475
all 5476
all 5477
spec 445 116 527
spec 5478 101 5479
spec 5472 1158 5480
spec 5468 4135 5481
mp 1448 5482 1631
mp 4390 5483 4489
subst 5219 5232 5087 5462 5484
mp 5218 5231 5485
subst 5083 5088 4855 5217 5486
mp 5060 5082 5487
mp 1848 5488 1946
subst 4838 4856 4698 5059 5489
mp 4837 4851 5490
subst 4694 4699 3918 4836 5491
spec 447 3853 527
subst 4691 4692 3918 5492 5493
mp 4667 4690 5494
mp 2248 5495 3025
subst 3913 4499 3918 4666 5496
subst 3913 3918 3904 4498 5497
mp 3910 3911 5498
intro 5499
mp 3865 3908 5500
+ 3855 0
= 5502 3844
imp 5503 83
all 5504
imp 5505 83
+ 3870 0
= 5507 3866
imp 5508 83
all 5509
imp 5510 83
+ 3866 8
= 3876 5512
imp 5513 83
all 5514
imp 5515 83
imp 3096 5516
imp 5511 5517
+ 4119 0
= 5519 3888
imp 5520 83
all 5521
imp 5522 83
+ 4121 0
+ 3888 8
= 5524 5525
imp 5526 83
all 5527
imp 5528 83
imp 97 5529
imp 5523 5530
all 5531
+ 616 3786
+ 5533 0
= 5534 101
imp 5535 83
all 5536
imp 5537 83
+ 5533 20
+ 5539 0
= 5540 124
imp 5541 83
all 5542
imp 5543 83
imp 97 5544
imp 5538 5545
all 5546
all 5547
spec 133 3903 527
spec 5548 3852 5549
spec 5532 295 5550
spec 5518 297 5551
= 117 54
imp 5553 83
all 5554
imp 5555 83
= 591 54
imp 5557 83
all 5558
imp 5559 83
= 3761 8
imp 5561 83
all 5562
imp 5563 83
= 5507 3766
imp 5565 83
all 5566
imp 5567 83
imp 5564 5568
imp 5560 5569
= 586 54
imp 5571 83
all 5572
imp 5573 83
+ 4404 0
= 5575 3766
imp 5576 83
all 5577
imp 5578 83
imp 97 5579
imp 5574 5580
all 5581
+ 616 0
= 5583 101
imp 5584 83
all 5585
imp 5586 83
+ 5473 0
= 5588 124
imp 5589 83
all 5590
imp 5591 83
imp 97 5592
imp 5587 5593
all 5594
all 5595
spec 133 101 527
spec 5596 54 5597
spec 5582 567 5598
spec 5570 459 5599
mp 5556 5600 527
mp 3843 5601 527
mp 5506 5552 5602
mp 3091 5603 527
mp 3861 5501 5604
mp 3851 3854 5605
intro 5606
mp 3092 3100 5607
mp 590 3087 5608
intro 5609
s 457
+ 5611 0
= 5612 8
imp 5613 83
all 5614
imp 5615 83
imp 5616 83
= 11 457
imp 5618 83
all 5619
imp 5620 83
imp 5617 5621
spec 478 459 527
spec 5622 567 5623
mp 3839 5624 527
mp 3843 5610 5625
mp 580 527 5626
mp 83 527 5627
intro 5628
= 20 459
= 102 567
imp 5631 83
all 5632
imp 5633 83
+ 567 0
= 5635 101
imp 5636 83
all 5637
imp 5638 83
= 581 8
imp 5640 83
all 5641
imp 5642 83
= 11 574
imp 5644 83
all 5645
imp 5646 83
= 567 0
imp 5647 5648
imp 5643 5649
spec 194 490 527
spec 5650 20 5651
= 318 567
imp 5653 83
all 5654
imp 5655 83
imp 5656 83
= 296 8
imp 5658 83
all 5659
imp 5660 83
imp 5661 83
= 11 116
imp 5663 83
all 5664
imp 5665 83
imp 5662 5666
spec 478 20 527
spec 5667 490 5668
+ 459 567
s 5670
+ 5671 0
= 5672 5670
imp 5673 83
all 5674
imp 5675 83
+ 439 490
spec 161 5677 527
+ 3844 208
+ 5679 0
= 5680 5670
imp 5681 83
all 5682
imp 5683 83
= 5672 5679
imp 5685 83
all 5686
imp 5687 83
+ 3832 574
s 5689
+ 5690 0
+ 3866 295
= 5691 5692
imp 5693 83
all 5694
imp 5695 83
+ 5692 0
= 5697 8
imp 5698 83
all 5699
imp 5700 83
= 5691 8
imp 5702 83
all 5703
imp 5704 83
imp 5701 5705
imp 5696 5706
+ 457 650
s 5708
+ 5709 0
= 5710 20
imp 5711 83
all 5712
imp 5713 83
= 5710 8
imp 5715 83
all 5716
imp 5717 83
imp 97 5718
imp 5714 5719
all 5720
+ 3852 148
s 5677
spec 114 5723 527
spec 5721 5722 5724
spec 5707 5677 5725
+ 5723 1
= 5727 5722
spec 5686 1 527
+ 5671 1
= 5730 0
* 54 20
+ 708 488
+ 698 5733
+ 3914 5734
+ 5732 5735
+ 696 5736
+ 51 5737
= 0 5679
= 5679 0
+ 5732 1149
+ 696 5741
+ 51 5742
+ 4855 5743
+ 4854 5742
= 5745 5737
+ 3914 1163
+ 449 5747
+ 4861 5748
+ 727 488
+ 699 5750
+ 698 5751
+ 3914 5752
+ 449 5753
= 5749 5754
+ 51 5748
+ 4864 5756
+ 51 5754
= 5757 5758
imp 5755 5759
imp 726 5760
+ 698 1180
+ 697 5762
+ 4871 5763
= 5764 8
+ 51 5763
+ 4874 5766
= 5767 770
imp 5765 5768
imp 726 5769
all 5770
+ 699 1198
+ 715 5772
+ 4882 5773
= 5774 8
+ 51 5773
+ 4885 5776
= 5777 382
imp 5775 5778
imp 775 5779
all 5780
all 5781
spec 4904 5742 4905
spec 5782 1 5783
spec 5771 5737 5784
spec 5761 0 5785
mp 726 5786 843
+ 4853 5741
= 5788 5736
+ 4860 5747
= 5790 5753
+ 51 5747
+ 4915 5792
+ 51 5753
= 5793 5794
imp 5791 5795
imp 726 5796
+ 4870 5762
= 5798 8
+ 51 5762
+ 4922 5800
= 5801 770
imp 5799 5802
imp 726 5803
all 5804
+ 4881 5772
= 5806 8
+ 51 5772
+ 4930 5808
= 5809 382
imp 5807 5810
imp 775 5811
all 5812
all 5813
spec 4946 5741 4947
spec 5814 1 5815
spec 5805 5736 5816
spec 5797 8 5817
mp 726 5818 843
+ 4852 1149
= 5820 5735
+ 4859 1163
= 5822 5752
+ 55 1163
+ 4957 5824
+ 55 5752
= 5825 5826
imp 5823 5827
imp 1059 5828
+ 4869 1180
= 5830 8
+ 55 1180
+ 4964 5832
= 5833 1001
imp 5831 5834
imp 1059 5835
all 5836
+ 4880 1198
= 5838 8
+ 55 1198
+ 4972 5840
= 5841 382
imp 5839 5842
imp 1072 5843
all 5844
all 5845
+ 4981 1080
= 5847 382
imp 4980 5848
imp 1072 5849
all 5850
all 5851
all 5852
spec 1095 4852 1096
spec 5853 1149 5854
spec 5846 54 5855
spec 5837 5735 5856
spec 5829 20 5857
mp 1059 5858 1102
+ 710 1148
= 5860 5734
+ 729 1162
= 5862 5751
+ 4999 1330
+ 55 5751
= 5864 5865
imp 5863 5866
imp 986 5867
+ 755 1179
= 5869 8
+ 5006 1338
= 5871 1001
imp 5870 5872
imp 986 5873
all 5874
+ 778 1197
= 5876 8
+ 5014 1347
= 5878 382
imp 5877 5879
imp 1006 5880
all 5881
all 5882
spec 5028 1148 5029
spec 5883 54 5884
spec 5875 5734 5885
spec 5868 101 5886
mp 986 5887 1054
+ 709 709
= 5889 5733
+ 728 728
= 5891 5750
+ 989 1375
+ 55 5750
= 5893 5894
imp 5892 5895
imp 986 5896
+ 754 754
= 5898 8
+ 998 1383
= 5900 1001
imp 5899 5901
imp 986 5902
all 5903
+ 777 777
= 5905 8
+ 1009 1392
= 5907 382
imp 5906 5908
imp 1006 5909
all 5910
all 5911
spec 1026 709 1049
spec 5912 54 5913
spec 5904 5733 5914
spec 5897 116 5915
mp 986 5916 1054
+ 1060 1060
+ 51 488
= 5918 5919
imp 1057 5920
imp 726 5921
= 5918 770
imp 1067 5923
imp 726 5924
all 5925
= 5918 382
imp 1067 5927
imp 775 5928
all 5929
all 5930
spec 1435 54 1436
spec 5931 1 5932
spec 5926 488 5933
spec 5922 297 5934
mp 726 5935 843
mp 1057 5936 1112
mp 5890 5917 5937
mp 5861 5888 5938
mp 5821 5859 5939
mp 5789 5819 5940
mp 5746 5787 5941
= 148 5743
= 208 0
= 5679 5063
imp 5944 5945
imp 5062 5946
= 295 0
= 5692 11
imp 5948 5949
imp 5067 5950
all 5951
spec 5078 148 5079
spec 5952 4855 5953
spec 5947 5743 5954
mp 5060 5955 5487
= 1078 0
+ 5732 1957
+ 696 5958
+ 51 5959
+ 1152 5960
+ 1151 5959
= 5962 5742
+ 3914 1965
+ 449 5964
+ 1165 5965
= 5966 5748
+ 51 5965
+ 1173 5968
= 5969 5756
imp 5967 5970
imp 726 5971
+ 698 1981
+ 697 5973
+ 1182 5974
= 5975 8
+ 51 5974
+ 1190 5977
= 5978 770
imp 5976 5979
imp 726 5980
all 5981
+ 699 1999
+ 715 5983
+ 1200 5984
= 5985 8
+ 51 5984
+ 1208 5987
= 5988 382
imp 5986 5989
imp 775 5990
all 5991
all 5992
spec 1229 5959 1230
spec 5993 1 5994
spec 5982 5742 5995
spec 5972 0 5996
mp 726 5997 843
+ 1150 5958
= 5999 5741
+ 1164 5964
= 6001 5747
+ 51 5964
+ 1240 6003
= 6004 5792
imp 6002 6005
imp 726 6006
+ 1181 5973
= 6008 8
+ 51 5973
+ 1248 6010
= 6011 770
imp 6009 6012
imp 726 6013
all 6014
+ 1199 5983
= 6016 8
+ 51 5983
+ 1257 6018
= 6019 382
imp 6017 6020
imp 775 6021
all 6022
all 6023
spec 1274 5958 1275
spec 6024 1 6025
spec 6015 5741 6026
spec 6007 8 6027
mp 726 6028 843
+ 1149 1957
= 6030 1149
+ 1163 1965
= 6032 1163
+ 55 1965
+ 1285 6034
= 6035 5824
imp 6033 6036
imp 1059 6037
+ 1180 1981
= 6039 8
+ 55 1981
+ 1293 6041
= 6042 1001
imp 6040 6043
imp 1059 6044
all 6045
+ 1198 1999
= 6047 8
+ 55 1999
+ 1302 6049
= 6050 382
imp 6048 6051
imp 1072 6052
all 6053
all 6054
+ 1312 1080
= 6056 382
imp 1311 6057
imp 1072 6058
all 6059
all 6060
all 6061
spec 1095 1149 1096
spec 6062 1957 6063
spec 6055 54 6064
spec 6046 1149 6065
spec 6038 20 6066
mp 1059 6067 1102
+ 1148 1956
= 6069 1148
+ 1162 1964
= 6071 1162
+ 1330 2126
= 6073 1330
imp 6072 6074
imp 726 6075
+ 1179 1980
= 6077 8
+ 1338 2134
= 6079 770
imp 6078 6080
imp 726 6081
all 6082
+ 1197 1998
= 6084 8
+ 1347 2143
= 6086 382
imp 6085 6087
imp 775 6088
all 6089
all 6090
spec 1364 1956 1365
spec 6091 1 6092
spec 6083 1148 6093
spec 6076 101 6094
mp 726 6095 843
+ 1375 2170
= 6097 1375
imp 1374 6098
imp 726 6099
+ 1383 2178
= 6101 770
imp 1382 6102
imp 726 6103
all 6104
+ 1392 2187
= 6106 382
imp 1391 6107
imp 775 6108
all 6109
all 6110
spec 1816 1153 1817
spec 6111 1 6112
spec 6105 709 6113
spec 6100 116 6114
mp 726 6115 843
mp 1372 6116 1442
mp 6070 6096 6117
mp 6031 6068 6118
mp 6000 6029 6119
mp 5963 5998 6120
= 20 5960
= 101 0
= 1078 1452
imp 6123 6124
imp 1451 6125
= 1146 11
imp 5464 6127
imp 1456 6128
all 6129
spec 1468 20 1469
spec 6130 1152 6131
spec 6126 5960 6132
mp 1449 6133 1538
+ 696 5965
= 0 6135
= 6135 0
+ 1 20
spec 6 20 527
+ 1 5959
+ 1 5965
= 6141 5
= 5965 0
+ 1 5958
+ 1 5964
= 6145 5
= 5964 0
+ 20 1
add0 20
law 6149
+ 20 1957
+ 101 1965
= 6152 102
= 1965 0
+ 1 1956
+ 1 1964
= 6156 5
refl 6155
law 6158
subst 6157 1956 1 4447 6159
= 1965 4451
refl 1957
law 6162
subst 6161 697 1 1592 6163
subst 6154 6155 725 6160 6164
subst 6154 725 1 1569 6165
refl 6151
law 6167
subst 6153 1957 1 6166 6168
+ 0 1965
= 5964 6170
spec 56 20 527
refl 5958
law 6173
subst 6171 5732 20 6172 6174
subst 6147 6151 6148 6169 6175
subst 6147 6148 20 6150 6176
refl 6144
law 6178
subst 6146 5958 20 6177 6179
+ 0 5964
= 5965 6181
refl 5959
law 6183
subst 6182 696 1 1614 6184
subst 6143 6144 6138 6180 6185
subst 6143 6138 20 6139 6186
refl 6140
law 6188
subst 6142 5959 20 6187 6189
+ 0 5965
= 6135 6191
refl 5960
law 6193
subst 6192 51 1 1625 6194
subst 6137 6140 6138 6190 6195
subst 6137 6138 20 6139 6196
subst 6136 5960 20 6197 6194
mp 6122 6134 6198
subst 5957 5961 5743 6121 6199
spec 447 20 527
subst 5944 1463 5743 6200 6201
mp 5943 5956 6202
subst 5740 5744 5738 5942 6203
refl 5722
law 6205
subst 5739 5722 5738 6204 6206
+ 5738 1960
+ 5737 1959
= 6209 5737
+ 5754 1967
= 6211 5754
+ 5758 1970
= 6213 5758
imp 6212 6214
imp 726 6215
+ 753 488
+ 733 6217
+ 699 6218
+ 698 6219
+ 697 6220
+ 6221 1983
= 6222 8
+ 51 6221
+ 6224 1987
= 6225 770
imp 6223 6226
imp 726 6227
all 6228
+ 776 488
+ 759 6230
+ 733 6231
+ 699 6232
+ 715 6233
+ 6234 2001
= 6235 8
+ 51 6234
+ 6237 2005
= 6238 382
imp 6236 6239
imp 775 6240
all 6241
all 6242
+ 799 488
+ 782 6244
+ 759 6245
+ 733 6246
+ 708 6247
+ 6248 101
= 6249 8
+ 51 6248
+ 6251 808
= 6252 382
imp 6250 6253
imp 775 6254
all 6255
all 6256
all 6257
spec 824 5737 837
spec 6258 1959 6259
spec 6243 1 6260
spec 6229 5737 6261
spec 6216 0 6262
mp 726 6263 843
+ 5736 1958
= 6265 5736
+ 5753 1966
= 6267 5753
+ 5794 2038
= 6269 5794
imp 6268 6270
imp 726 6271
+ 6220 1982
= 6273 8
+ 51 6220
+ 6275 2046
= 6276 770
imp 6274 6277
imp 726 6278
all 6279
+ 6233 2000
= 6281 8
+ 51 6233
+ 6283 2055
= 6284 382
imp 6282 6285
imp 775 6286
all 6287
all 6288
+ 6247 101
= 6290 8
+ 51 6247
+ 6292 808
= 6293 382
imp 6291 6294
imp 775 6295
all 6296
all 6297
all 6298
spec 824 5736 837
spec 6299 1958 6300
spec 6289 1 6301
spec 6280 5736 6302
spec 6272 8 6303
mp 726 6304 843
+ 5735 1957
= 6306 5735
+ 5752 1965
= 6308 5752
+ 5826 2082
= 6310 5826
imp 6309 6311
imp 986 6312
+ 6219 1981
= 6314 8
+ 55 6219
+ 6316 2090
= 6317 1001
imp 6315 6318
imp 986 6319
all 6320
+ 6232 1999
= 6322 8
+ 55 6232
+ 6324 2099
= 6325 382
imp 6323 6326
imp 1006 6327
all 6328
all 6329
+ 6246 101
= 6331 8
+ 55 6246
+ 6333 808
= 6334 382
imp 6332 6335
imp 1006 6336
all 6337
all 6338
all 6339
spec 1035 5735 1048
spec 6340 1957 6341
spec 6330 54 6342
spec 6321 5735 6343
spec 6313 20 6344
mp 986 6345 1054
+ 5734 1956
= 6347 5734
+ 5751 1964
= 6349 5751
+ 5865 2126
= 6351 5865
imp 6350 6352
imp 986 6353
+ 6218 1980
= 6355 8
+ 55 6218
+ 6357 2134
= 6358 1001
imp 6356 6359
imp 986 6360
all 6361
+ 6231 1998
= 6363 8
+ 55 6231
+ 6365 2143
= 6366 382
imp 6364 6367
imp 1006 6368
all 6369
all 6370
+ 6245 101
= 6372 8
+ 55 6245
+ 6374 808
= 6375 382
imp 6373 6376
imp 1006 6377
all 6378
all 6379
all 6380
spec 1035 5734 1048
spec 6381 1956 6382
spec 6371 54 6383
spec 6362 5734 6384
spec 6354 101 6385
mp 986 6386 1054
+ 5733 1153
= 6388 5733
+ 5750 1166
= 6390 5750
+ 5894 2170
= 6392 5894
imp 6391 6393
imp 986 6394
+ 6217 1183
= 6396 8
+ 55 6217
+ 6398 2178
= 6399 1001
imp 6397 6400
imp 986 6401
all 6402
+ 6230 1201
= 6404 8
+ 55 6230
+ 6406 2187
= 6407 382
imp 6405 6408
imp 1006 6409
all 6410
all 6411
+ 6244 101
= 6413 8
+ 55 6244
+ 6415 808
= 6416 382
imp 6414 6417
imp 1006 6418
all 6419
all 6420
all 6421
spec 1035 5733 1048
spec 6422 1153 6423
spec 6412 54 6424
spec 6403 5733 6425
spec 6395 116 6426
mp 986 6427 1054
+ 5919 1414
= 6429 5919
imp 2211 6430
imp 726 6431
= 6429 770
imp 2216 6433
imp 726 6434
all 6435
= 6429 382
imp 2216 6437
imp 775 6438
all 6439
all 6440
+ 5919 808
= 6442 382
imp 2227 6443
imp 775 6444
all 6445
all 6446
all 6447
spec 824 488 837
spec 6448 1 6449
spec 6441 1 6450
spec 6436 488 6451
spec 6432 297 6452
mp 726 6453 843
mp 2211 6454 2241
mp 6389 6428 6455
mp 6348 6387 6456
mp 6307 6346 6457
mp 6266 6305 6458
mp 6210 6264 6459
= 5723 5738
+ 696 5754
= 5671 6462
+ 6462 0
= 5730 6464
imp 2252 6465
imp 6463 6466
= 5690 8
+ 5690 1
= 6469 11
imp 2252 6470
imp 6468 6471
all 6472
= 5709 8
+ 5709 20
= 6475 11
imp 340 6476
imp 6474 6477
all 6478
all 6479
spec 445 5723 527
spec 6480 1 6481
spec 6473 5738 6482
spec 6467 1960 6483
= 5671 0
+ 54 5677
+ 54 5670
= 6487 0
+ 5732 4852
+ 696 6489
+ 51 6490
+ 1152 6491
+ 1151 6490
= 6493 5737
+ 3914 4859
+ 449 6495
+ 1165 6496
= 6497 5754
+ 51 6496
+ 1173 6499
= 6500 5758
imp 6498 6501
imp 726 6502
+ 698 4869
+ 697 6504
+ 1182 6505
= 6506 8
+ 51 6505
+ 1190 6508
= 6509 770
imp 6507 6510
imp 726 6511
all 6512
+ 699 4880
+ 715 6514
+ 1200 6515
= 6516 8
+ 51 6515
+ 1208 6518
= 6519 382
imp 6517 6520
imp 775 6521
all 6522
all 6523
spec 1229 6490 1230
spec 6524 1 6525
spec 6513 5737 6526
spec 6503 0 6527
mp 726 6528 843
+ 1150 6489
= 6530 5736
+ 1164 6495
= 6532 5753
+ 51 6495
+ 1240 6534
= 6535 5794
imp 6533 6536
imp 726 6537
+ 1181 6504
= 6539 8
+ 51 6504
+ 1248 6541
= 6542 770
imp 6540 6543
imp 726 6544
all 6545
+ 1199 6514
= 6547 8
+ 51 6514
+ 1257 6549
= 6550 382
imp 6548 6551
imp 775 6552
all 6553
all 6554
spec 1274 6489 1275
spec 6555 1 6556
spec 6546 5736 6557
spec 6538 8 6558
mp 726 6559 843
+ 1149 4852
= 6561 5735
+ 1163 4859
= 6563 5752
+ 55 4859
+ 1285 6565
= 6566 5826
imp 6564 6567
imp 1059 6568
+ 1180 4869
= 6570 8
+ 55 4869
+ 1293 6572
= 6573 1001
imp 6571 6574
imp 1059 6575
all 6576
+ 1198 4880
= 6578 8
+ 55 4880
+ 1302 6580
= 6581 382
imp 6579 6582
imp 1072 6583
all 6584
all 6585
spec 6062 4852 6063
spec 6586 54 6587
spec 6577 5735 6588
spec 6569 20 6589
mp 1059 6590 1102
+ 1148 710
= 6592 5734
+ 1162 729
= 6594 5751
+ 1330 4999
= 6596 5865
imp 6595 6597
imp 1059 6598
+ 1179 755
= 6600 8
+ 1338 5006
= 6602 1001
imp 6601 6603
imp 1059 6604
all 6605
+ 1197 778
= 6607 8
+ 1347 5014
= 6609 382
imp 6608 6610
imp 1072 6611
all 6612
all 6613
spec 4826 710 4827
spec 6614 54 6615
spec 6606 5734 6616
spec 6599 101 6617
mp 1059 6618 1102
+ 1375 989
= 6620 5894
imp 5892 6621
imp 1059 6622
+ 1383 998
= 6624 1001
imp 5899 6625
imp 1059 6626
all 6627
+ 1392 1009
= 6629 382
imp 5906 6630
imp 1072 6631
all 6632
all 6633
spec 1407 709 1408
spec 6634 54 6635
spec 6628 5733 6636
spec 6623 116 6637
mp 1059 6638 1102
mp 5890 6639 5937
mp 6593 6619 6640
mp 6562 6591 6641
mp 6531 6560 6642
mp 6494 6529 6643
= 5677 6491
= 5670 0
= 6487 1452
imp 6646 6647
imp 1451 6648
= 5689 0
+ 54 5689
= 6651 11
imp 6650 6652
imp 1456 6653
all 6654
spec 1468 5677 1469
spec 6655 1152 6656
spec 6649 6491 6657
mp 1449 6658 1538
+ 5732 4132
+ 696 6660
+ 51 6661
+ 6662 714
+ 6661 713
= 6664 6490
+ 3914 4139
+ 449 6666
+ 6667 732
= 6668 6496
+ 51 6667
+ 6670 746
= 6671 6499
imp 6669 6672
imp 726 6673
+ 698 4149
+ 697 6675
+ 6676 758
= 6677 8
+ 51 6676
+ 6679 767
= 6680 770
imp 6678 6681
imp 726 6682
all 6683
+ 699 4160
+ 715 6685
+ 6686 781
= 6687 8
+ 51 6686
+ 6689 790
= 6690 382
imp 6688 6691
imp 775 6692
all 6693
all 6694
+ 733 4174
+ 708 6696
+ 6697 101
= 6698 8
+ 51 6697
+ 6700 808
= 6701 382
imp 6699 6702
imp 775 6703
all 6704
all 6705
all 6706
spec 824 6661 837
spec 6707 713 6708
spec 6695 1 6709
spec 6684 6490 6710
spec 6674 0 6711
mp 726 6712 843
+ 6660 712
= 6714 6489
+ 6666 731
= 6716 6495
+ 51 6666
+ 6718 849
= 6719 6534
imp 6717 6720
imp 726 6721
+ 6675 757
= 6723 8
+ 51 6675
+ 6725 858
= 6726 770
imp 6724 6727
imp 726 6728
all 6729
+ 6685 780
= 6731 8
+ 51 6685
+ 6733 867
= 6734 382
imp 6732 6735
imp 775 6736
all 6737
all 6738
+ 6696 101
= 6740 8
+ 51 6696
+ 6742 808
= 6743 382
imp 6741 6744
imp 775 6745
all 6746
all 6747
all 6748
spec 824 6660 837
spec 6749 712 6750
spec 6739 1 6751
spec 6730 6489 6752
spec 6722 8 6753
mp 726 6754 843
+ 4132 711
= 6756 4852
+ 4139 730
= 6758 4859
+ 55 4139
+ 6760 895
= 6761 6565
imp 6759 6762
imp 986 6763
+ 4149 756
= 6765 8
+ 55 4149
+ 6767 904
= 6768 1001
imp 6766 6769
imp 986 6770
all 6771
+ 4160 779
= 6773 8
+ 55 4160
+ 6775 913
= 6776 382
imp 6774 6777
imp 1006 6778
all 6779
all 6780
+ 55 4174
+ 6782 808
= 6783 382
imp 4262 6784
imp 1006 6785
all 6786
all 6787
all 6788
spec 1035 4132 1048
spec 6789 711 6790
spec 6781 54 6791
spec 6772 4852 6792
spec 6764 20 6793
mp 986 6794 1054
+ 1956 710
= 6796 710
+ 1964 729
= 6798 729
+ 4281 941
= 6800 4999
imp 6799 6801
imp 986 6802
+ 1980 755
= 6804 8
+ 4288 950
= 6806 1001
imp 6805 6807
imp 986 6808
all 6809
+ 1998 778
= 6811 8
+ 4296 959
= 6813 382
imp 6812 6814
imp 1006 6815
all 6816
all 6817
spec 4312 710 4313
spec 6818 54 6819
spec 6810 710 6820
spec 6803 101 6821
mp 986 6822 1054
+ 1153 709
= 6824 709
+ 1166 728
= 6826 728
+ 2170 989
= 6828 989
imp 6827 6829
imp 1059 6830
+ 1183 754
= 6832 8
+ 2178 998
= 6834 1001
imp 6833 6835
imp 1059 6836
all 6837
+ 1201 777
= 6839 8
+ 2187 1009
= 6841 382
imp 6840 6842
imp 1072 6843
all 6844
all 6845
+ 4344 1080
= 6847 382
imp 4343 6848
imp 1072 6849
all 6850
all 6851
all 6852
spec 1095 1153 1096
spec 6853 709 6854
spec 6846 54 6855
spec 6838 709 6856
spec 6831 116 6857
mp 1059 6858 1102
+ 1414 1060
= 6860 1060
imp 1059 6861
imp 726 6862
= 6860 770
imp 2925 6864
imp 726 6865
all 6866
= 6860 382
imp 2925 6868
imp 775 6869
all 6870
all 6871
spec 5450 54 5451
spec 6872 1 6873
spec 6867 54 6874
spec 6863 297 6875
mp 726 6876 843
mp 1059 6877 1102
mp 6825 6859 6878
mp 6797 6823 6879
mp 6757 6795 6880
mp 6715 6755 6881
mp 6665 6713 6882
= 490 714
= 439 6662
+ 696 6667
= 459 6886
+ 6886 0
= 5670 6888
imp 5648 6889
imp 6887 6890
= 3832 8
= 5689 11
imp 2719 6893
imp 6892 6894
all 6895
= 457 8
+ 457 20
= 6898 11
imp 340 6899
imp 6897 6900
all 6901
all 6902
spec 445 439 527
spec 6903 490 6904
spec 6896 6662 6905
spec 6891 714 6906
= 459 0
+ 4135 5960
+ 4134 5959
= 6910 6661
+ 4141 5965
= 6912 6667
+ 4144 5968
= 6914 6670
imp 6913 6915
imp 726 6916
+ 4151 5974
= 6918 8
+ 4154 5977
= 6920 770
imp 6919 6921
imp 726 6922
all 6923
+ 4162 5984
= 6925 8
+ 4165 5987
= 6927 382
imp 6926 6928
imp 775 6929
all 6930
all 6931
spec 4186 5959 4187
spec 6932 1 6933
spec 6924 6661 6934
spec 6917 0 6935
mp 726 6936 843
+ 4133 5958
= 6938 6660
+ 4140 5964
= 6940 6666
+ 4197 6003
= 6942 6718
imp 6941 6943
imp 726 6944
+ 4150 5973
= 6946 8
+ 4204 6010
= 6948 770
imp 6947 6949
imp 726 6950
all 6951
+ 4161 5983
= 6953 8
+ 4212 6018
= 6955 382
imp 6954 6956
imp 775 6957
all 6958
all 6959
spec 4228 5958 4229
spec 6960 1 6961
spec 6952 6660 6962
spec 6945 8 6963
mp 726 6964 843
+ 4132 1957
= 6966 4132
+ 4139 1965
= 6968 4139
+ 4239 6034
= 6970 6760
imp 6969 6971
imp 1059 6972
+ 4149 1981
= 6974 8
+ 4246 6041
= 6976 1001
imp 6975 6977
imp 1059 6978
all 6979
+ 4160 1999
= 6981 8
+ 4254 6049
= 6983 382
imp 6982 6984
imp 1072 6985
all 6986
all 6987
+ 4263 1080
= 6989 382
imp 4262 6990
imp 1072 6991
all 6992
all 6993
all 6994
spec 1095 4132 1096
spec 6995 1957 6996
spec 6988 54 6997
spec 6980 4132 6998
spec 6973 20 6999
mp 1059 7000 1102
+ 1956 1956
= 7002 1956
+ 1964 1964
= 7004 1964
+ 4281 2126
= 7006 4281
imp 7005 7007
imp 986 7008
+ 1980 1980
= 7010 8
+ 4288 2134
= 7012 1001
imp 7011 7013
imp 986 7014
all 7015
+ 1998 1998
= 7017 8
+ 4296 2143
= 7019 382
imp 7018 7020
imp 1006 7021
all 7022
all 7023
spec 4312 1956 4313
spec 7024 54 7025
spec 7016 1956 7026
spec 7009 101 7027
mp 986 7028 1054
+ 2170 2170
= 7030 2170
imp 5396 7031
imp 726 7032
+ 2178 2178
= 7034 770
imp 5402 7035
imp 726 7036
all 7037
+ 2187 2187
= 7039 382
imp 5409 7040
imp 775 7041
all 7042
all 7043
spec 4351 1153 4352
spec 7044 1 7045
spec 7038 1153 7046
spec 7033 116 7047
mp 726 7048 843
mp 5394 7049 5457
mp 7003 7029 7050
mp 6967 7001 7051
mp 6939 6965 7052
mp 6911 6937 7053
= 459 4393
imp 6123 7055
imp 4392 7056
= 3832 11
imp 5464 7058
imp 4397 7059
all 7060
spec 4409 20 4410
spec 7061 4135 7062
spec 7057 5960 7063
mp 4390 7064 4489
mp 6122 7065 6198
subst 6908 6909 6662 7054 7066
mp 6885 6907 7067
+ 1158 1152
+ 1157 1151
= 7070 713
+ 1170 1165
= 7072 732
+ 1174 1173
= 7074 746
imp 7073 7075
imp 726 7076
+ 1187 1182
= 7078 8
+ 1191 1190
= 7080 770
imp 7079 7081
imp 726 7082
all 7083
+ 1205 1200
= 7085 8
+ 1209 1208
= 7087 382
imp 7086 7088
imp 775 7089
all 7090
all 7091
spec 5269 1151 5270
spec 7092 1 7093
spec 7084 713 7094
spec 7077 0 7095
mp 726 7096 843
+ 1156 1150
= 7098 712
+ 1169 1164
= 7100 731
+ 1241 1240
= 7102 849
imp 7101 7103
imp 726 7104
+ 1186 1181
= 7106 8
+ 1249 1248
= 7108 770
imp 7107 7109
imp 726 7110
all 7111
+ 1204 1199
= 7113 8
+ 1258 1257
= 7115 382
imp 7114 7116
imp 775 7117
all 7118
all 7119
spec 5308 1150 5309
spec 7120 1 7121
spec 7112 712 7122
spec 7105 8 7123
mp 726 7124 843
+ 1155 1149
= 7126 711
+ 1168 1163
= 7128 730
+ 1286 1285
= 7130 895
imp 7129 7131
imp 726 7132
+ 1185 1180
= 7134 8
+ 1294 1293
= 7136 770
imp 7135 7137
imp 726 7138
all 7139
+ 1203 1198
= 7141 8
+ 1303 1302
= 7143 382
imp 7142 7144
imp 775 7145
all 7146
all 7147
spec 5347 1149 5348
spec 7148 1 7149
spec 7140 711 7150
spec 7133 20 7151
mp 726 7152 843
+ 1154 1148
= 7154 710
+ 1167 1162
= 7156 729
+ 1331 1330
= 7158 941
imp 7157 7159
imp 726 7160
+ 1184 1179
= 7162 8
+ 1339 1338
= 7164 770
imp 7163 7165
imp 726 7166
all 7167
+ 1202 1197
= 7169 8
+ 1348 1347
= 7171 382
imp 7170 7172
imp 775 7173
all 7174
all 7175
+ 5379 808
= 7177 382
imp 5378 7178
imp 775 7179
all 7180
all 7181
all 7182
spec 824 1154 837
spec 7183 1148 7184
spec 7176 1 7185
spec 7168 710 7186
spec 7161 101 7187
mp 726 7188 843
+ 1376 1375
= 7190 989
imp 6827 7191
imp 986 7192
+ 1384 1383
= 7194 1001
imp 6833 7195
imp 986 7196
all 7197
+ 1393 1392
= 7199 382
imp 6840 7200
imp 1006 7201
all 7202
all 7203
spec 5423 709 5424
spec 7204 54 7205
spec 7198 709 7206
spec 7193 116 7207
mp 986 7208 1054
mp 6825 7209 6878
mp 7155 7189 7210
mp 7127 7153 7211
mp 7099 7125 7212
mp 7071 7097 7213
= 567 5465
imp 1474 7215
imp 5463 7216
= 574 11
imp 1474 7218
imp 4403 7219
all 7220
spec 5478 54 5479
spec 7221 1158 7222
spec 7217 1152 7223
mp 1448 7224 1631
mp 1449 7225 1538
subst 5648 7069 714 7214 7226
mp 6884 7068 7227
subst 6646 6663 6491 6883 7228
mp 6645 6659 7229
subst 6488 6492 5738 6644 7230
spec 447 5677 527
subst 6485 6486 5738 7231 7232
mp 6461 6484 7233
mp 2248 7234 3025
subst 5731 6208 5738 6460 7235
subst 5731 5738 5722 6207 7236
mp 5728 5729 7237
intro 7238
mp 5688 5726 7239
+ 3844 0
= 7241 459
imp 7242 83
all 7243
imp 7244 83
+ 3866 0
= 7246 3832
imp 7247 83
all 7248
imp 7249 83
+ 3832 8
= 5697 7251
imp 7252 83
all 7253
imp 7254 83
imp 5661 7255
imp 7250 7256
+ 3888 0
= 7258 457
imp 7259 83
all 7260
imp 7261 83
+ 5073 0
+ 457 8
= 7263 7264
imp 7265 83
all 7266
imp 7267 83
imp 97 7268
imp 7262 7269
all 7270
+ 670 616
+ 54 7272
+ 7273 0
= 7274 101
imp 7275 83
all 7276
imp 7277 83
+ 7273 20
+ 7279 0
= 7280 124
imp 7281 83
all 7282
imp 7283 83
imp 97 7284
imp 7278 7285
all 7286
all 7287
spec 133 3852 527
spec 7288 439 7289
spec 7271 148 7290
spec 7257 490 7291
+ 3832 0
= 7293 101
imp 7294 83
all 7295
imp 7296 83
= 196 116
imp 7298 83
all 7299
imp 7300 83
= 196 297
imp 7302 83
all 7303
imp 7304 83
+ 457 0
= 7306 8
imp 7307 83
all 7308
imp 7309 83
+ 297 8
= 7246 7311
imp 7312 83
all 7313
imp 7314 83
imp 7310 7315
imp 7305 7316
= 196 456
imp 7318 83
all 7319
imp 7320 83
+ 1463 0
+ 456 8
= 7322 7323
imp 7324 83
all 7325
imp 7326 83
imp 97 7327
imp 7321 7328
all 7329
= 7322 124
imp 7331 83
all 7332
imp 7333 83
imp 97 7334
imp 251 7335
all 7336
all 7337
spec 133 54 527
spec 7338 101 7339
spec 7330 459 7340
spec 7317 20 7341
= 54 101
imp 1474 200
spec 99 54 527
spec 7344 101 7345
= 0 116
refl 101
law 7348
subst 7347 101 54 527 7349
mp 7343 7346 7350
mp 7301 7342 7351
= 459 20
imp 5219 7310
spec 99 459 527
spec 7354 20 7355
refl 20
law 7357
subst 352 20 459 527 7358
mp 7353 7356 7359
mp 7297 7352 7360
mp 7245 7292 7361
mp 5656 7362 527
mp 5684 7240 7363
mp 5676 5678 7364
intro 7365
mp 5657 5669 7366
mp 5639 5652 7367
s 567
+ 7369 0
= 7370 101
imp 7371 83
all 7372
imp 7373 83
imp 7374 83
s 574
+ 7376 0
= 7377 8
imp 7378 83
all 7379
imp 7380 83
imp 7381 83
imp 7382 5647
spec 478 490 527
spec 7383 20 7384
+ 3844 101
s 7386
+ 7387 0
= 7388 7386
imp 7389 83
all 7390
imp 7391 83
+ 3852 20
spec 161 7393 527
+ 459 7369
+ 7395 0
= 7396 7386
imp 7397 83
all 7398
imp 7399 83
= 7388 7395
imp 7401 83
all 7402
imp 7403 83
+ 3866 116
s 7405
+ 7406 0
+ 3832 7376
= 7407 7408
imp 7409 83
all 7410
imp 7411 83
+ 7408 0
= 7413 8
imp 7414 83
all 7415
imp 7416 83
= 7407 8
imp 7418 83
all 7419
imp 7420 83
imp 7417 7421
imp 7412 7422
+ 3888 297
s 7424
+ 7425 0
= 7426 20
imp 7427 83
all 7428
imp 7429 83
= 7426 8
imp 7431 83
all 7432
imp 7433 83
imp 97 7434
imp 7430 7435
all 7436
s 490
+ 439 7438
s 7393
spec 114 7440 527
spec 7437 7439 7441
spec 7423 7393 7442
+ 7440 1
= 7444 7439
spec 7402 1 527
+ 7387 1
= 7447 0
= 0 7395
= 7395 0
+ 697 5734
+ 449 7451
+ 696 7452
+ 51 7453
+ 6662 7454
+ 6661 7453
= 7456 5737
+ 715 5751
+ 697 7458
+ 449 7459
+ 6667 7460
= 7461 5754
+ 51 7460
+ 6670 7463
= 7464 5758
imp 7462 7465
imp 726 7466
+ 708 6218
+ 715 7468
+ 697 7469
+ 6676 7470
= 7471 8
+ 51 7470
+ 6679 7473
= 7474 770
imp 7472 7475
imp 726 7476
all 7477
+ 727 6231
+ 708 7479
+ 715 7480
+ 6686 7481
= 7482 8
+ 51 7481
+ 6689 7484
= 7485 382
imp 7483 7486
imp 775 7487
all 7488
all 7489
spec 6707 7453 6708
spec 7490 1 7491
spec 7478 5737 7492
spec 7467 0 7493
mp 726 7494 843
+ 6660 7452
= 7496 5736
+ 6666 7459
= 7498 5753
+ 51 7459
+ 6718 7500
= 7501 5794
imp 7499 7502
imp 726 7503
+ 6675 7469
= 7505 8
+ 51 7469
+ 6725 7507
= 7508 770
imp 7506 7509
imp 726 7510
all 7511
+ 6685 7480
= 7513 8
+ 51 7480
+ 6733 7515
= 7516 382
imp 7514 7517
imp 775 7518
all 7519
all 7520
spec 6749 7452 6750
spec 7521 1 7522
spec 7512 5736 7523
spec 7504 8 7524
mp 726 7525 843
+ 4132 7451
= 7527 5735
+ 4139 7458
= 7529 5752
+ 51 7458
+ 6760 7531
= 7532 5826
imp 7530 7533
imp 986 7534
+ 4149 7468
= 7536 8
+ 51 7468
+ 6767 7538
= 7539 1001
imp 7537 7540
imp 986 7541
all 7542
+ 4160 7479
= 7544 8
+ 51 7479
+ 6775 7546
= 7547 382
imp 7545 7548
imp 1006 7549
all 7550
all 7551
spec 6789 7451 6790
spec 7552 54 7553
spec 7543 5735 7554
spec 7535 20 7555
mp 986 7556 1054
+ 1956 5734
= 7558 5734
+ 1964 5751
= 7560 5751
+ 51 5751
+ 4281 7562
= 7563 5865
imp 7561 7564
imp 986 7565
+ 1980 6218
= 7567 8
+ 51 6218
+ 4288 7569
= 7570 1001
imp 7568 7571
imp 986 7572
all 7573
+ 1998 6231
= 7575 8
+ 51 6231
+ 4296 7577
= 7578 382
imp 7576 7579
imp 1006 7580
all 7581
all 7582
spec 4312 5734 4313
spec 7583 54 7584
spec 7574 5734 7585
spec 7566 101 7586
mp 986 7587 1054
+ 1153 5733
= 7589 5733
+ 1166 5750
= 7591 5750
+ 2170 5894
= 7593 5894
imp 7592 7594
imp 1059 7595
+ 1183 6217
= 7597 8
+ 2178 6398
= 7599 1001
imp 7598 7600
imp 1059 7601
all 7602
+ 1201 6230
= 7604 8
+ 2187 6406
= 7606 382
imp 7605 7607
imp 1072 7608
all 7609
all 7610
spec 6853 5733 6854
spec 7611 54 7612
spec 7603 5733 7613
spec 7596 116 7614
mp 1059 7615 1102
+ 1 488
= 7617 488
+ 1414 5919
= 7619 5919
imp 7618 7620
imp 726 7621
= 7617 8
= 7619 770
imp 7623 7624
imp 726 7625
all 7626
= 7619 382
imp 7623 7628
imp 775 7629
all 7630
all 7631
spec 5450 488 5451
spec 7632 1 7633
spec 7627 488 7634
spec 7622 297 7635
mp 726 7636 843
spec 6 488 527
mp 7618 7637 7638
mp 7590 7616 7639
mp 7559 7588 7640
mp 7528 7557 7641
mp 7497 7526 7642
mp 7457 7495 7643
= 7438 7454
= 7369 0
= 7395 6888
imp 7646 7647
imp 6887 7648
= 7376 0
= 7408 11
imp 7650 7651
imp 6892 7652
all 7653
spec 6903 7438 6904
spec 7654 6662 7655
spec 7649 7454 7656
mp 6885 7657 7067
+ 54 490
+ 54 567
= 7660 0
+ 1152 714
+ 1151 713
= 7663 7453
+ 1165 732
= 7665 7460
+ 1173 746
= 7667 7463
imp 7666 7668
imp 726 7669
+ 1182 758
= 7671 8
+ 1190 767
= 7673 770
imp 7672 7674
imp 726 7675
all 7676
+ 1200 781
= 7678 8
+ 1208 790
= 7680 382
imp 7679 7681
imp 775 7682
all 7683
all 7684
spec 1229 713 1230
spec 7685 1 7686
spec 7677 7453 7687
spec 7670 0 7688
mp 726 7689 843
+ 1150 712
= 7691 7452
+ 1164 731
= 7693 7459
+ 1240 849
= 7695 7500
imp 7694 7696
imp 726 7697
+ 1181 757
= 7699 8
+ 1248 858
= 7701 770
imp 7700 7702
imp 726 7703
all 7704
+ 1199 780
= 7706 8
+ 1257 867
= 7708 382
imp 7707 7709
imp 775 7710
all 7711
all 7712
spec 1274 712 1275
spec 7713 1 7714
spec 7705 7452 7715
spec 7698 8 7716
mp 726 7717 843
+ 1149 711
= 7719 7451
+ 1163 730
= 7721 7458
+ 1285 895
= 7723 7531
imp 7722 7724
imp 726 7725
+ 1180 756
= 7727 8
+ 1293 904
= 7729 770
imp 7728 7730
imp 726 7731
all 7732
+ 1198 779
= 7734 8
+ 1302 913
= 7736 382
imp 7735 7737
imp 775 7738
all 7739
all 7740
spec 1319 711 1320
spec 7741 1 7742
spec 7733 7451 7743
spec 7726 20 7744
mp 726 7745 843
+ 1330 941
= 7747 7562
imp 6595 7748
imp 726 7749
+ 1338 950
= 7751 770
imp 6601 7752
imp 726 7753
all 7754
+ 1347 959
= 7756 382
imp 6608 7757
imp 775 7758
all 7759
all 7760
spec 1364 710 1365
spec 7761 1 7762
spec 7755 5734 7763
spec 7750 101 7764
mp 726 7765 843
mp 6593 7766 6640
mp 7720 7746 7767
mp 7692 7718 7768
mp 7664 7690 7769
= 7660 1452
imp 5648 7771
imp 1451 7772
+ 54 574
= 7774 11
imp 2719 7775
imp 1456 7776
all 7777
spec 1468 490 1469
spec 7778 1152 7779
spec 7773 714 7780
mp 1449 7781 1538
mp 6884 7782 7227
subst 7661 7662 7454 7770 7783
spec 447 490 527
subst 7646 7659 7454 7784 7785
mp 7645 7658 7786
subst 7450 7455 5738 7644 7787
refl 7439
law 7789
subst 7449 7439 5738 7788 7790
= 7440 5738
= 7387 6462
= 7447 6464
imp 2252 7794
imp 7793 7795
= 7406 8
+ 7406 1
= 7798 11
imp 2252 7799
imp 7797 7800
all 7801
= 7425 8
+ 7425 20
= 7804 11
imp 340 7805
imp 7803 7806
all 7807
all 7808
spec 445 7440 527
spec 7809 1 7810
spec 7802 5738 7811
spec 7796 1960 7812
= 7387 0
+ 54 7393
+ 54 7386
= 7816 0
= 7393 6491
= 7386 0
= 7816 1452
imp 7819 7820
imp 1451 7821
= 7405 0
+ 54 7405
= 7824 11
imp 7823 7825
imp 1456 7826
all 7827
spec 1468 7393 1469
spec 7828 1152 7829
spec 7822 6491 7830
mp 1449 7831 1538
+ 4855 5960
+ 4854 5959
= 7834 6490
+ 4861 5965
= 7836 6496
+ 4864 5968
= 7838 6499
imp 7837 7839
imp 726 7840
+ 4871 5974
= 7842 8
+ 4874 5977
= 7844 770
imp 7843 7845
imp 726 7846
all 7847
+ 4882 5984
= 7849 8
+ 4885 5987
= 7851 382
imp 7850 7852
imp 775 7853
all 7854
all 7855
spec 4904 5959 4905
spec 7856 1 7857
spec 7848 6490 7858
spec 7841 0 7859
mp 726 7860 843
+ 4853 5958
= 7862 6489
+ 4860 5964
= 7864 6495
+ 4915 6003
= 7866 6534
imp 7865 7867
imp 726 7868
+ 4870 5973
= 7870 8
+ 4922 6010
= 7872 770
imp 7871 7873
imp 726 7874
all 7875
+ 4881 5983
= 7877 8
+ 4930 6018
= 7879 382
imp 7878 7880
imp 775 7881
all 7882
all 7883
spec 4946 5958 4947
spec 7884 1 7885
spec 7876 6489 7886
spec 7869 8 7887
mp 726 7888 843
+ 4852 1957
= 7890 4852
+ 4859 1965
= 7892 4859
+ 4957 6034
= 7894 6565
imp 7893 7895
imp 1059 7896
+ 4869 1981
= 7898 8
+ 4964 6041
= 7900 1001
imp 7899 7901
imp 1059 7902
all 7903
+ 4880 1999
= 7905 8
+ 4972 6049
= 7907 382
imp 7906 7908
imp 1072 7909
all 7910
all 7911
spec 5853 1957 5854
spec 7912 54 7913
spec 7904 4852 7914
spec 7897 20 7915
mp 1059 7916 1102
+ 710 1956
= 7918 710
+ 729 1964
= 7920 729
+ 4999 2126
= 7922 4999
imp 7921 7923
imp 986 7924
+ 755 1980
= 7926 8
+ 5006 2134
= 7928 1001
imp 7927 7929
imp 986 7930
all 7931
+ 778 1998
= 7933 8
+ 5014 2143
= 7935 382
imp 7934 7936
imp 1006 7937
all 7938
all 7939
spec 5028 1956 5029
spec 7940 54 7941
spec 7932 710 7942
spec 7925 101 7943
mp 986 7944 1054
+ 989 2170
= 7946 989
imp 1374 7947
imp 986 7948
+ 998 2178
= 7950 1001
imp 1382 7951
imp 986 7952
all 7953
+ 1009 2187
= 7955 382
imp 1391 7956
imp 1006 7957
all 7958
all 7959
spec 1026 1153 1049
spec 7960 54 7961
spec 7954 709 7962
spec 7949 116 7963
mp 986 7964 1054
mp 1372 7965 1442
mp 7919 7945 7966
mp 7891 7917 7967
mp 7863 7889 7968
mp 7835 7861 7969
= 7386 5063
imp 6123 7971
imp 5062 7972
= 7405 11
imp 5464 7974
imp 5067 7975
all 7976
spec 5078 20 5079
spec 7977 4855 7978
spec 7973 5960 7979
mp 5060 7980 5487
mp 6122 7981 6198
subst 7819 7833 6491 7970 7982
mp 7818 7832 7983
subst 7817 6492 5738 6644 7984
spec 447 7393 527
subst 7814 7815 5738 7985 7986
mp 7792 7813 7987
mp 2248 7988 3025
subst 7448 6208 5738 6460 7989
subst 7448 5738 7439 7791 7990
mp 7445 7446 7991
intro 7992
mp 7404 7443 7993
+ 459 0
= 7995 3844
imp 7996 83
all 7997
imp 7998 83
= 7293 3866
imp 8000 83
all 8001
imp 8002 83
= 7413 5512
imp 8004 83
all 8005
imp 8006 83
imp 7381 8007
imp 8003 8008
= 7306 3888
imp 8010 83
all 8011
imp 8012 83
+ 6898 0
= 8014 5525
imp 8015 83
all 8016
imp 8017 83
imp 97 8018
imp 8013 8019
all 8020
+ 3887 0
= 8022 101
imp 8023 83
all 8024
imp 8025 83
+ 3887 20
+ 8027 0
= 8028 124
imp 8029 83
all 8030
imp 8031 83
imp 97 8032
imp 8026 8033
all 8034
all 8035
spec 133 439 527
spec 8036 3852 8037
spec 8021 7438 8038
spec 8009 20 8039
= 102 3832
imp 8041 83
all 8042
imp 8043 83
= 117 8
imp 8045 83
all 8046
imp 8047 83
= 7293 3766
imp 8049 83
all 8050
imp 8051 83
imp 8048 8052
imp 5560 8053
spec 5582 20 5598
spec 8054 459 8055
mp 5556 8056 527
mp 8044 8057 527
mp 7999 8040 8058
mp 7374 8059 527
mp 7400 7994 8060
mp 7392 7394 8061
intro 8062
mp 7375 7385 8063
mp 5634 7368 8064
intro 8065
imp 3843 83
imp 5564 83
= 10 650
imp 8069 83
all 8070
imp 8071 83
imp 8068 8072
spec 293 567 527
spec 8073 459 8074
+ 574 3832
s 8076
+ 8077 0
= 8078 8076
imp 8079 83
all 8080
imp 8081 83
+ 567 459
spec 161 8083 527
+ 3833 574
+ 8085 0
= 8086 8076
imp 8087 83
all 8088
imp 8089 83
= 8078 8085
imp 8091 83
all 8092
imp 8093 83
+ 650 457
s 8095
+ 8096 0
+ 5611 650
= 8097 8098
imp 8099 83
all 8100
imp 8101 83
+ 8098 0
= 8103 8
imp 8104 83
all 8105
imp 8106 83
= 8097 8
imp 8108 83
all 8109
imp 8110 83
imp 8107 8111
imp 8102 8112
+ 671 3887
s 8114
+ 8115 0
= 8116 20
imp 8117 83
all 8118
imp 8119 83
= 8116 8
imp 8121 83
all 8122
imp 8123 83
imp 97 8124
imp 8120 8125
all 8126
s 459
+ 8128 567
s 8083
spec 114 8130 527
spec 8127 8129 8131
spec 8113 8083 8132
+ 8130 1
= 8134 8129
spec 8092 1 527
+ 8077 1
= 8137 0
= 0 8085
= 8085 0
+ 4855 721
+ 4854 720
= 8142 3917
+ 4861 738
= 8144 3934
+ 4864 747
= 8146 3938
imp 8145 8147
imp 726 8148
+ 4871 764
= 8150 8
+ 4874 768
= 8152 770
imp 8151 8153
imp 726 8154
all 8155
+ 4882 787
= 8157 8
+ 4885 791
= 8159 382
imp 8158 8160
imp 775 8161
all 8162
all 8163
spec 4904 720 4905
spec 8164 1 8165
spec 8156 3917 8166
spec 8149 0 8167
mp 726 8168 843
+ 4853 719
= 8170 3916
+ 4860 737
= 8172 3933
+ 4915 850
= 8174 3990
imp 8173 8175
imp 726 8176
+ 4870 763
= 8178 8
+ 4922 859
= 8180 770
imp 8179 8181
imp 726 8182
all 8183
+ 4881 786
= 8185 8
+ 4930 868
= 8187 382
imp 8186 8188
imp 775 8189
all 8190
all 8191
spec 4946 719 4947
spec 8192 1 8193
spec 8184 3916 8194
spec 8177 8 8195
mp 726 8196 843
+ 4852 718
= 8198 3915
+ 4859 736
= 8200 3932
+ 4957 896
= 8202 4033
imp 8201 8203
imp 726 8204
+ 4869 762
= 8206 8
+ 4964 905
= 8208 770
imp 8207 8209
imp 726 8210
all 8211
+ 4880 785
= 8213 8
+ 4972 914
= 8215 382
imp 8214 8216
imp 775 8217
all 8218
all 8219
spec 4988 718 4989
spec 8220 1 8221
spec 8212 3915 8222
spec 8205 20 8223
mp 726 8224 843
+ 4999 942
= 8226 4072
imp 940 8227
imp 986 8228
+ 5006 951
= 8230 1001
imp 949 8231
imp 986 8232
all 8233
+ 5014 960
= 8235 382
imp 958 8236
imp 1006 8237
all 8238
all 8239
spec 5028 717 5029
spec 8240 54 8241
spec 8234 701 8242
spec 8229 101 8243
mp 986 8244 1054
mp 938 8245 1114
mp 8199 8225 8246
mp 8171 8197 8247
mp 8143 8169 8248
= 8128 4855
= 3833 5061
= 8085 5063
imp 2719 8252
imp 8251 8253
= 5611 8
= 8098 11
imp 4398 8256
imp 8255 8257
all 8258
s 3887
= 8260 8
+ 8260 20
= 8262 11
imp 340 8263
imp 8261 8264
all 8265
all 8266
spec 445 8128 527
spec 8267 567 8268
spec 8259 4855 8269
spec 8254 721 8270
= 3833 0
spec 447 459 527
subst 8272 3852 4855 5487 8273
mp 8250 8271 8274
mp 2696 8275 2979
subst 8140 8141 3918 8249 8276
refl 8129
law 8278
subst 8139 8129 3918 8277 8279
= 8130 3918
= 8077 4668
= 8137 4670
imp 2252 8283
imp 8282 8284
= 8096 8
+ 8096 1
= 8287 11
imp 2252 8288
imp 8286 8289
all 8290
= 8115 8
+ 8115 20
= 8293 11
imp 340 8294
imp 8292 8295
all 8296
all 8297
spec 445 8130 527
spec 8298 1 8299
spec 8291 3918 8300
spec 8285 1960 8301
= 8077 0
+ 54 8083
+ 54 8076
= 8305 0
= 8083 4698
= 8076 0
= 8305 1452
imp 8308 8309
imp 1451 8310
= 8095 0
+ 54 8095
= 8313 11
imp 8312 8314
imp 1456 8315
all 8316
spec 1468 8083 1469
spec 8317 1152 8318
spec 8311 4698 8319
mp 1449 8320 1538
+ 721 5087
+ 720 5086
= 8323 4697
+ 738 5093
= 8325 4704
+ 747 5096
= 8327 4707
imp 8326 8328
imp 726 8329
+ 764 5103
= 8331 8
+ 768 5106
= 8333 770
imp 8332 8334
imp 726 8335
all 8336
+ 787 5114
= 8338 8
+ 791 5117
= 8340 382
imp 8339 8341
imp 775 8342
all 8343
all 8344
spec 2501 5086 2502
spec 8345 1 8346
spec 8337 4697 8347
spec 8330 0 8348
mp 726 8349 843
+ 719 5085
= 8351 4696
+ 737 5092
= 8353 4703
+ 850 5133
= 8355 4744
imp 8354 8356
imp 726 8357
+ 763 5102
= 8359 8
+ 859 5140
= 8361 770
imp 8360 8362
imp 726 8363
all 8364
+ 786 5113
= 8366 8
+ 868 5148
= 8368 382
imp 8367 8369
imp 775 8370
all 8371
all 8372
spec 2540 5085 2541
spec 8373 1 8374
spec 8365 4696 8375
spec 8358 8 8376
mp 726 8377 843
+ 718 5084
= 8379 4695
+ 736 5091
= 8381 4702
+ 896 5164
= 8383 4775
imp 8382 8384
imp 726 8385
+ 762 5101
= 8387 8
+ 905 5171
= 8389 770
imp 8388 8390
imp 726 8391
all 8392
+ 785 5112
= 8394 8
+ 914 5179
= 8396 382
imp 8395 8397
imp 775 8398
all 8399
all 8400
spec 2579 5084 2580
spec 8401 1 8402
spec 8393 4695 8403
spec 8386 20 8404
mp 726 8405 843
+ 942 5191
= 8407 4802
imp 2589 8408
imp 1059 8409
+ 951 5196
= 8411 1001
imp 2595 8412
imp 1059 8413
all 8414
+ 960 5202
= 8416 382
imp 2602 8417
imp 1072 8418
all 8419
all 8420
+ 2611 1080
= 8422 382
imp 2610 8423
imp 1072 8424
all 8425
all 8426
all 8427
spec 1095 717 1096
spec 8428 1154 8429
spec 8421 54 8430
spec 8415 2278 8431
spec 8410 101 8432
mp 1059 8433 1102
mp 2587 8434 2691
mp 8380 8406 8435
mp 8352 8378 8436
mp 8324 8350 8437
= 8076 2699
imp 5219 8439
imp 2698 8440
= 8095 11
imp 5223 8442
imp 2703 8443
all 8444
spec 2714 459 2715
spec 8445 721 8446
spec 8441 5087 8447
mp 2696 8448 2979
mp 5218 8449 5485
subst 8308 8322 4698 8438 8450
mp 8307 8321 8451
subst 8306 4699 3918 4836 8452
spec 447 8083 527
subst 8303 8304 3918 8453 8454
mp 8281 8302 8455
mp 2248 8456 3025
subst 8138 4499 3918 4666 8457
subst 8138 3918 8129 8280 8458
mp 8135 8136 8459
intro 8460
mp 8094 8133 8461
= 5612 650
imp 8463 83
all 8464
imp 8465 83
= 8103 3041
imp 8467 83
all 8468
imp 8469 83
imp 5564 8470
imp 8466 8471
+ 8260 0
= 8473 671
imp 8474 83
all 8475
imp 8476 83
+ 8262 0
= 8478 3053
imp 8479 83
all 8480
imp 8481 83
imp 97 8482
imp 8477 8483
all 8484
s 7272
+ 8486 0
= 8487 101
imp 8488 83
all 8489
imp 8490 83
+ 8486 20
+ 8492 0
= 8493 124
imp 8494 83
all 8495
imp 8496 83
imp 97 8497
imp 8491 8498
all 8499
all 8500
spec 133 8128 527
spec 8501 567 8502
spec 8485 567 8503
spec 8472 459 8504
mp 3838 8505 527
mp 3843 8506 527
mp 8090 8462 8507
mp 8082 8084 8508
intro 8509
mp 8067 8075 8510
mp 3838 527 8511
mp 5630 8066 8512
mp 573 527 8513
mp 83 527 8514
intro 8515
mp 3839 5629 8516
intro 8517
dne 8518
intro 8519
imp 585 83
spec 8073 54 8074
+ 574 54
s 8523
+ 8524 0
= 8525 8523
imp 8526 83
all 8527
imp 8528 83
+ 567 54
spec 161 8530 527
+ 488 574
+ 8532 0
= 8533 8523
imp 8534 83
all 8535
imp 8536 83
= 8525 8532
imp 8538 83
all 8539
imp 8540 83
+ 650 54
s 8542
+ 8543 0
+ 488 650
= 8544 8545
imp 8546 83
all 8547
imp 8548 83
+ 8545 0
= 8550 8
imp 8551 83
all 8552
imp 8553 83
= 8544 8
imp 8555 83
all 8556
imp 8557 83
imp 8554 8558
imp 8549 8559
+ 671 54
s 8561
+ 8562 0
= 8563 20
imp 8564 83
all 8565
imp 8566 83
= 8563 8
imp 8568 83
all 8569
imp 8570 83
imp 97 8571
imp 8567 8572
all 8573
+ 488 567
s 8530
spec 114 8576 527
spec 8574 8575 8577
spec 8560 8530 8578
+ 8576 1
= 8580 8575
spec 8539 1 527
+ 8524 1
= 8583 0
s 488
+ 699 8585
+ 715 8586
+ 697 8587
+ 449 8588
+ 696 8589
+ 51 8590
= 0 8532
= 8532 0
+ 715 5733
+ 697 8594
+ 449 8595
+ 696 8596
+ 51 8597
+ 8598 721
+ 8597 720
= 8600 8590
+ 708 5750
+ 715 8602
+ 697 8603
+ 449 8604
+ 8605 738
+ 733 8585
+ 708 8607
+ 715 8608
+ 697 8609
+ 449 8610
= 8606 8611
+ 51 8605
+ 8613 747
+ 51 8611
= 8614 8615
imp 8612 8616
imp 726 8617
+ 727 6217
+ 708 8619
+ 715 8620
+ 697 8621
+ 8622 764
= 8623 8
+ 51 8622
+ 8625 768
= 8626 770
imp 8624 8627
imp 726 8628
all 8629
+ 753 6230
+ 727 8631
+ 708 8632
+ 715 8633
+ 8634 787
= 8635 8
+ 51 8634
+ 8637 791
= 8638 382
imp 8636 8639
imp 775 8640
all 8641
all 8642
+ 776 6244
+ 753 8644
+ 727 8645
+ 708 8646
+ 8647 101
= 8648 8
+ 51 8647
+ 8650 808
= 8651 382
imp 8649 8652
imp 775 8653
all 8654
all 8655
all 8656
spec 824 8597 837
spec 8657 720 8658
spec 8643 1 8659
spec 8630 8590 8660
spec 8618 0 8661
mp 726 8662 843
+ 8596 719
= 8664 8589
+ 8604 737
= 8666 8610
+ 51 8604
+ 8668 850
+ 51 8610
= 8669 8670
imp 8667 8671
imp 726 8672
+ 8621 763
= 8674 8
+ 51 8621
+ 8676 859
= 8677 770
imp 8675 8678
imp 726 8679
all 8680
+ 8633 786
= 8682 8
+ 51 8633
+ 8684 868
= 8685 382
imp 8683 8686
imp 775 8687
all 8688
all 8689
+ 8646 101
= 8691 8
+ 51 8646
+ 8693 808
= 8694 382
imp 8692 8695
imp 775 8696
all 8697
all 8698
all 8699
spec 824 8596 837
spec 8700 719 8701
spec 8690 1 8702
spec 8681 8589 8703
spec 8673 8 8704
mp 726 8705 843
+ 8595 718
= 8707 8588
+ 8603 736
= 8709 8609
+ 51 8603
+ 8711 896
+ 51 8609
= 8712 8713
imp 8710 8714
imp 726 8715
+ 8620 762
= 8717 8
+ 51 8620
+ 8719 905
= 8720 770
imp 8718 8721
imp 726 8722
all 8723
+ 8632 785
= 8725 8
+ 51 8632
+ 8727 914
= 8728 382
imp 8726 8729
imp 775 8730
all 8731
all 8732
+ 8645 101
= 8734 8
+ 51 8645
+ 8736 808
= 8737 382
imp 8735 8738
imp 775 8739
all 8740
all 8741
all 8742
spec 824 8595 837
spec 8743 718 8744
spec 8733 1 8745
spec 8724 8588 8746
spec 8716 20 8747
mp 726 8748 843
+ 8594 717
= 8750 8587
+ 8602 735
= 8752 8608
+ 51 8602
+ 8754 942
+ 51 8608
= 8755 8756
imp 8753 8757
imp 726 8758
+ 8619 761
= 8760 8
+ 51 8619
+ 8762 951
= 8763 770
imp 8761 8764
imp 726 8765
all 8766
+ 8631 784
= 8768 8
+ 51 8631
+ 8770 960
= 8771 382
imp 8769 8772
imp 775 8773
all 8774
all 8775
+ 8644 101
= 8777 8
+ 51 8644
+ 8779 808
= 8780 382
imp 8778 8781
imp 775 8782
all 8783
all 8784
all 8785
spec 824 8594 837
spec 8786 717 8787
spec 8776 1 8788
spec 8767 8587 8789
spec 8759 101 8790
mp 726 8791 843
+ 5733 716
= 8793 8586
+ 5750 734
= 8795 8607
+ 51 5750
+ 8797 990
+ 51 8607
= 8798 8799
imp 8796 8800
imp 726 8801
+ 6217 760
= 8803 8
+ 51 6217
+ 8805 999
= 8806 770
imp 8804 8807
imp 726 8808
all 8809
+ 6230 783
= 8811 8
+ 51 6230
+ 8813 1010
= 8814 382
imp 8812 8815
imp 775 8816
all 8817
all 8818
+ 51 6244
+ 8820 808
= 8821 382
imp 6414 8822
imp 775 8823
all 8824
all 8825
all 8826
spec 824 5733 837
spec 8827 716 8828
spec 8819 1 8829
spec 8810 8586 8830
spec 8802 116 8831
mp 726 8832 843
+ 488 54
= 8834 8585
+ 5919 1061
+ 55 8585
= 8836 8837
imp 8835 8838
imp 1059 8839
= 8834 8
= 8836 1001
imp 8841 8842
imp 1059 8843
all 8844
= 8836 382
imp 8841 8846
imp 1072 8847
all 8848
all 8849
+ 5919 1080
= 8851 382
imp 2227 8852
imp 1072 8853
all 8854
all 8855
all 8856
spec 1095 488 1096
spec 8857 54 8858
spec 8850 54 8859
spec 8845 8585 8860
spec 8840 297 8861
mp 1059 8862 1102
= 8834 0
s 2210
= 8865 173
refl 8865
law 8867
subst 8866 2210 488 2241 8868
addS 488 1
law 8870
subst 8864 8865 8585 8869 8871
mp 8835 8863 8872
mp 8794 8833 8873
mp 8751 8792 8874
mp 8708 8749 8875
mp 8665 8706 8876
mp 8601 8663 8877
= 488 8598
+ 696 8605
= 488 8880
+ 8880 0
= 8532 8882
imp 2719 8883
imp 8881 8884
= 488 8
= 8545 11
imp 4398 8887
imp 8886 8888
all 8889
+ 488 20
= 8891 11
imp 340 8892
imp 8886 8893
all 8894
all 8895
spec 445 488 527
spec 8896 567 8897
spec 8890 8598 8898
spec 8885 721 8899
= 488 0
+ 1152 1152
+ 1151 1151
= 8903 8597
+ 1165 1165
= 8905 8605
+ 1173 1173
= 8907 8613
imp 8906 8908
imp 726 8909
+ 1182 1182
= 8911 8
+ 1190 1190
= 8913 770
imp 8912 8914
imp 726 8915
all 8916
+ 1200 1200
= 8918 8
+ 1208 1208
= 8920 382
imp 8919 8921
imp 775 8922
all 8923
all 8924
spec 1229 1151 1230
spec 8925 1 8926
spec 8917 8597 8927
spec 8910 0 8928
mp 726 8929 843
+ 1150 1150
= 8931 8596
+ 1164 1164
= 8933 8604
+ 1240 1240
= 8935 8668
imp 8934 8936
imp 726 8937
+ 1181 1181
= 8939 8
+ 1248 1248
= 8941 770
imp 8940 8942
imp 726 8943
all 8944
+ 1199 1199
= 8946 8
+ 1257 1257
= 8948 382
imp 8947 8949
imp 775 8950
all 8951
all 8952
spec 1274 1150 1275
spec 8953 1 8954
spec 8945 8596 8955
spec 8938 8 8956
mp 726 8957 843
+ 1149 1149
= 8959 8595
+ 1163 1163
= 8961 8603
+ 1285 1285
= 8963 8711
imp 8962 8964
imp 726 8965
+ 1180 1180
= 8967 8
+ 1293 1293
= 8969 770
imp 8968 8970
imp 726 8971
all 8972
+ 1198 1198
= 8974 8
+ 1302 1302
= 8976 382
imp 8975 8977
imp 775 8978
all 8979
all 8980
spec 1319 1149 1320
spec 8981 1 8982
spec 8973 8595 8983
spec 8966 20 8984
mp 726 8985 843
+ 1148 1148
= 8987 8594
+ 1162 1162
= 8989 8602
+ 1330 1330
= 8991 8754
imp 8990 8992
imp 726 8993
+ 1179 1179
= 8995 8
+ 1338 1338
= 8997 770
imp 8996 8998
imp 726 8999
all 9000
+ 1197 1197
= 9002 8
+ 1347 1347
= 9004 382
imp 9003 9005
imp 775 9006
all 9007
all 9008
spec 1364 1148 1365
spec 9009 1 9010
spec 9001 8594 9011
spec 8994 101 9012
mp 726 9013 843
+ 1375 1375
= 9015 8797
imp 5892 9016
imp 726 9017
+ 1383 1383
= 9019 770
imp 5899 9020
imp 726 9021
all 9022
+ 1392 1392
= 9024 382
imp 5906 9025
imp 775 9026
all 9027
all 9028
spec 1816 709 1817
spec 9029 1 9030
spec 9023 5733 9031
spec 9018 116 9032
mp 726 9033 843
mp 5890 9034 5937
mp 8988 9014 9035
mp 8960 8986 9036
mp 8932 8958 9037
mp 8904 8930 9038
= 1056 1452
imp 1474 9040
imp 1451 9041
= 1056 11
imp 1474 9043
imp 1456 9044
all 9045
spec 1468 54 1469
spec 9046 1152 9047
spec 9042 1152 9048
mp 1449 9049 1538
mp 1449 9050 1538
subst 1104 8902 8598 9039 9051
spec 447 54 527
subst 8901 1056 8598 9052 9053
mp 8879 8900 9054
mp 2696 9055 2979
subst 8593 8599 8591 8878 9056
refl 8575
law 9058
subst 8592 8575 8591 9057 9059
+ 8591 1960
+ 8590 1959
= 9062 8590
+ 8611 1967
= 9064 8611
+ 8615 1970
= 9066 8615
imp 9065 9067
imp 726 9068
+ 759 8585
+ 727 9070
+ 708 9071
+ 715 9072
+ 697 9073
+ 9074 1983
= 9075 8
+ 51 9074
+ 9077 1987
= 9078 770
imp 9076 9079
imp 726 9080
all 9081
+ 782 8585
+ 753 9083
+ 727 9084
+ 708 9085
+ 715 9086
+ 9087 2001
= 9088 8
+ 51 9087
+ 9090 2005
= 9091 382
imp 9089 9092
imp 775 9093
all 9094
all 9095
+ 2012 8585
+ 776 9097
+ 753 9098
+ 727 9099
+ 708 9100
+ 9101 101
= 9102 8
+ 51 9101
+ 9104 808
= 9105 382
imp 9103 9106
imp 775 9107
all 9108
all 9109
all 9110
spec 824 8590 837
spec 9111 1959 9112
spec 9096 1 9113
spec 9082 8590 9114
spec 9069 0 9115
mp 726 9116 843
+ 8589 1958
= 9118 8589
+ 8610 1966
= 9120 8610
+ 8670 2038
= 9122 8670
imp 9121 9123
imp 726 9124
+ 9073 1982
= 9126 8
+ 51 9073
+ 9128 2046
= 9129 770
imp 9127 9130
imp 726 9131
all 9132
+ 9086 2000
= 9134 8
+ 51 9086
+ 9136 2055
= 9137 382
imp 9135 9138
imp 775 9139
all 9140
all 9141
+ 9100 101
= 9143 8
+ 51 9100
+ 9145 808
= 9146 382
imp 9144 9147
imp 775 9148
all 9149
all 9150
all 9151
spec 824 8589 837
spec 9152 1958 9153
spec 9142 1 9154
spec 9133 8589 9155
spec 9125 8 9156
mp 726 9157 843
+ 8588 1957
= 9159 8588
+ 8609 1965
= 9161 8609
+ 8713 2082
= 9163 8713
imp 9162 9164
imp 726 9165
+ 9072 1981
= 9167 8
+ 51 9072
+ 9169 2090
= 9170 770
imp 9168 9171
imp 726 9172
all 9173
+ 9085 1999
= 9175 8
+ 51 9085
+ 9177 2099
= 9178 382
imp 9176 9179
imp 775 9180
all 9181
all 9182
+ 9099 101
= 9184 8
+ 51 9099
+ 9186 808
= 9187 382
imp 9185 9188
imp 775 9189
all 9190
all 9191
all 9192
spec 824 8588 837
spec 9193 1957 9194
spec 9183 1 9195
spec 9174 8588 9196
spec 9166 20 9197
mp 726 9198 843
+ 8587 1956
= 9200 8587
+ 8608 1964
= 9202 8608
+ 8756 2126
= 9204 8756
imp 9203 9205
imp 726 9206
+ 9071 1980
= 9208 8
+ 51 9071
+ 9210 2134
= 9211 770
imp 9209 9212
imp 726 9213
all 9214
+ 9084 1998
= 9216 8
+ 51 9084
+ 9218 2143
= 9219 382
imp 9217 9220
imp 775 9221
all 9222
all 9223
+ 9098 101
= 9225 8
+ 51 9098
+ 9227 808
= 9228 382
imp 9226 9229
imp 775 9230
all 9231
all 9232
all 9233
spec 824 8587 837
spec 9234 1956 9235
spec 9224 1 9236
spec 9215 8587 9237
spec 9207 101 9238
mp 726 9239 843
+ 8586 1153
= 9241 8586
+ 8607 1166
= 9243 8607
+ 8799 2170
= 9245 8799
imp 9244 9246
imp 726 9247
+ 9070 1183
= 9249 8
+ 51 9070
+ 9251 2178
= 9252 770
imp 9250 9253
imp 726 9254
all 9255
+ 9083 1201
= 9257 8
+ 51 9083
+ 9259 2187
= 9260 382
imp 9258 9261
imp 775 9262
all 9263
all 9264
+ 9097 101
= 9266 8
+ 51 9097
+ 9268 808
= 9269 382
imp 9267 9270
imp 775 9271
all 9272
all 9273
all 9274
spec 824 8586 837
spec 9275 1153 9276
spec 9265 1 9277
spec 9256 8586 9278
spec 9248 116 9279
mp 726 9280 843
+ 8585 1
= 9282 8585
+ 8837 1414
= 9284 8837
imp 9283 9285
imp 986 9286
= 9282 8
= 9284 1001
imp 9288 9289
imp 986 9290
all 9291
= 9284 382
imp 9288 9293
imp 1006 9294
all 9295
all 9296
+ 8585 101
= 9298 8
+ 8837 808
= 9300 382
imp 9299 9301
imp 1006 9302
all 9303
all 9304
all 9305
spec 1035 8585 1048
spec 9306 1 9307
spec 9297 54 9308
spec 9292 8585 9309
spec 9287 297 9310
mp 986 9311 1054
spec 3 8585 527
mp 9283 9312 9313
mp 9242 9281 9314
mp 9201 9240 9315
mp 9160 9199 9316
mp 9119 9158 9317
mp 9063 9117 9318
= 8576 8591
+ 696 8611
= 8524 9321
+ 9321 0
= 8583 9323
imp 2252 9324
imp 9322 9325
= 8543 8
+ 8543 1
= 9328 11
imp 2252 9329
imp 9327 9330
all 9331
= 8562 8
+ 8562 20
= 9334 11
imp 340 9335
imp 9333 9336
all 9337
all 9338
spec 445 8576 527
spec 9339 1 9340
spec 9332 8591 9341
spec 9326 1960 9342
= 8524 0
+ 54 8530
+ 54 8523
= 9346 0
+ 1152 3347
+ 1151 3346
= 9349 8590
+ 1165 3354
= 9351 8611
+ 1173 3357
= 9353 8615
imp 9352 9354
imp 726 9355
+ 1182 3365
= 9357 8
+ 1190 3368
= 9359 770
imp 9358 9360
imp 726 9361
all 9362
+ 1200 3377
= 9364 8
+ 1208 3380
= 9366 382
imp 9365 9367
imp 775 9368
all 9369
all 9370
spec 1229 3346 1230
spec 9371 1 9372
spec 9363 8590 9373
spec 9356 0 9374
mp 726 9375 843
+ 1150 3345
= 9377 8589
+ 1164 3353
= 9379 8610
+ 1240 3411
= 9381 8670
imp 9380 9382
imp 726 9383
+ 1181 3364
= 9385 8
+ 1248 3418
= 9387 770
imp 9386 9388
imp 726 9389
all 9390
+ 1199 3376
= 9392 8
+ 1257 3426
= 9394 382
imp 9393 9395
imp 775 9396
all 9397
all 9398
spec 1274 3345 1275
spec 9399 1 9400
spec 9391 8589 9401
spec 9384 8 9402
mp 726 9403 843
+ 1149 3344
= 9405 8588
+ 1163 3352
= 9407 8609
+ 1285 3453
= 9409 8713
imp 9408 9410
imp 726 9411
+ 1180 3363
= 9413 8
+ 1293 3460
= 9415 770
imp 9414 9416
imp 726 9417
all 9418
+ 1198 3375
= 9420 8
+ 1302 3468
= 9422 382
imp 9421 9423
imp 775 9424
all 9425
all 9426
spec 1319 3344 1320
spec 9427 1 9428
spec 9419 8588 9429
spec 9412 20 9430
mp 726 9431 843
+ 1148 3343
= 9433 8587
+ 1162 3351
= 9435 8608
+ 1330 3495
= 9437 8756
imp 9436 9438
imp 726 9439
+ 1179 3362
= 9441 8
+ 1338 3502
= 9443 770
imp 9442 9444
imp 726 9445
all 9446
+ 1197 3374
= 9448 8
+ 1347 3510
= 9450 382
imp 9449 9451
imp 775 9452
all 9453
all 9454
spec 1364 3343 1365
spec 9455 1 9456
spec 9447 8587 9457
spec 9440 101 9458
mp 726 9459 843
+ 709 700
= 9461 8586
+ 728 740
= 9463 8607
+ 1375 3533
= 9465 8799
imp 9464 9466
imp 726 9467
+ 754 1975
= 9469 8
+ 1383 3538
= 9471 770
imp 9470 9472
imp 726 9473
all 9474
+ 777 1993
= 9476 8
+ 1392 3544
= 9478 382
imp 9477 9479
imp 775 9480
all 9481
all 9482
spec 1816 700 1817
spec 9483 1 9484
spec 9475 8586 9485
spec 9468 116 9486
mp 726 9487 843
+ 54 488
= 9489 8585
+ 1060 1063
= 9491 8837
imp 9490 9492
imp 1059 9493
= 9489 8
= 9491 1001
imp 9495 9496
imp 1059 9497
all 9498
= 9491 382
imp 9495 9500
imp 1072 9501
all 9502
all 9503
spec 1087 488 1097
spec 9504 54 9505
spec 9499 8585 9506
spec 9494 297 9507
mp 1059 9508 1102
= 9489 0
+ 0 54
= 196 9511
spec 18 54 527
spec 9512 488 9513
subst 9510 8834 8585 8872 9514
mp 9490 9509 9515
mp 9462 9488 9516
mp 9434 9460 9517
mp 9406 9432 9518
mp 9378 9404 9519
mp 9350 9376 9520
= 8530 3347
= 8523 0
= 9346 1452
imp 9523 9524
imp 1451 9525
= 8542 0
+ 54 8542
= 9528 11
imp 9527 9529
imp 1456 9530
all 9531
spec 1468 8530 1469
spec 9532 1152 9533
spec 9526 3347 9534
mp 1449 9535 1538
+ 721 1152
+ 720 1151
= 9538 3346
+ 738 1165
= 9540 3354
+ 747 1173
= 9542 3357
imp 9541 9543
imp 726 9544
+ 764 1182
= 9546 8
+ 768 1190
= 9548 770
imp 9547 9549
imp 726 9550
all 9551
+ 787 1200
= 9553 8
+ 791 1208
= 9555 382
imp 9554 9556
imp 775 9557
all 9558
all 9559
spec 2501 1151 2502
spec 9560 1 9561
spec 9552 3346 9562
spec 9545 0 9563
mp 726 9564 843
+ 719 1150
= 9566 3345
+ 737 1164
= 9568 3353
+ 850 1240
= 9570 3411
imp 9569 9571
imp 726 9572
+ 763 1181
= 9574 8
+ 859 1248
= 9576 770
imp 9575 9577
imp 726 9578
all 9579
+ 786 1199
= 9581 8
+ 868 1257
= 9583 382
imp 9582 9584
imp 775 9585
all 9586
all 9587
spec 2540 1150 2541
spec 9588 1 9589
spec 9580 3345 9590
spec 9573 8 9591
mp 726 9592 843
+ 718 1149
= 9594 3344
+ 736 1163
= 9596 3352
+ 896 1285
= 9598 3453
imp 9597 9599
imp 726 9600
+ 762 1180
= 9602 8
+ 905 1293
= 9604 770
imp 9603 9605
imp 726 9606
all 9607
+ 785 1198
= 9609 8
+ 914 1302
= 9611 382
imp 9610 9612
imp 775 9613
all 9614
all 9615
spec 2579 1149 2580
spec 9616 1 9617
spec 9608 3344 9618
spec 9601 20 9619
mp 726 9620 843
+ 717 1148
= 9622 3343
+ 735 1162
= 9624 3351
+ 942 1330
= 9626 3495
imp 9625 9627
imp 726 9628
+ 761 1179
= 9630 8
+ 951 1338
= 9632 770
imp 9631 9633
imp 726 9634
all 9635
+ 784 1197
= 9637 8
+ 960 1347
= 9639 382
imp 9638 9640
imp 775 9641
all 9642
all 9643
spec 2618 1148 2619
spec 9644 1 9645
spec 9636 3343 9646
spec 9629 101 9647
mp 726 9648 843
+ 990 1375
= 9650 3533
imp 3278 9651
imp 726 9652
+ 999 1383
= 9654 770
imp 3284 9655
imp 726 9656
all 9657
+ 1010 1392
= 9659 382
imp 3291 9660
imp 775 9661
all 9662
all 9663
+ 2650 808
= 9665 382
imp 2649 9666
imp 775 9667
all 9668
all 9669
all 9670
spec 824 716 837
spec 9671 709 9672
spec 9664 1 9673
spec 9658 700 9674
spec 9653 116 9675
mp 726 9676 843
mp 3276 9677 3321
mp 9623 9649 9678
mp 9595 9621 9679
mp 9567 9593 9680
mp 9539 9565 9681
= 8523 2699
imp 1474 9683
imp 2698 9684
= 8542 11
imp 1474 9686
imp 2703 9687
all 9688
spec 2714 54 2715
spec 9689 721 9690
spec 9685 1152 9691
mp 2696 9692 2979
mp 1449 9693 1538
subst 9523 9537 3347 9682 9694
mp 9522 9536 9695
subst 9347 9348 8591 9521 9696
spec 447 8530 527
subst 9344 9345 8591 9697 9698
mp 9320 9343 9699
mp 2248 9700 3025
subst 8584 9061 8591 9319 9701
subst 8584 8591 8575 9060 9702
mp 8581 8582 9703
intro 9704
mp 8541 8579 9705
= 489 650
imp 9707 83
all 9708
imp 9709 83
= 8550 3041
imp 9711 83
all 9712
imp 9713 83
imp 5564 9714
imp 9710 9715
= 489 671
imp 9717 83
all 9718
imp 9719 83
+ 8891 0
= 9721 3053
imp 9722 83
all 9723
imp 9724 83
imp 97 9725
imp 9720 9726
all 9727
= 489 101
imp 9729 83
all 9730
imp 9731 83
= 9721 124
imp 9733 83
all 9734
imp 9735 83
imp 97 9736
imp 9732 9737
all 9738
all 9739
spec 133 488 527
spec 9740 567 9741
spec 9728 567 9742
spec 9716 54 9743
mp 578 9744 527
mp 585 9745 527
mp 8537 9706 9746
mp 8529 8531 9747
intro 9748
mp 8521 8522 9749
mp 578 527 9750
mp 3831 8520 9751
mp 83 527 9752
intro 9753
mp 579 3830 9754
intro 9755
dne 9756
intro 9757
dne 9758
mp 573 527 9759
intro 9760
gen 9761
mp 572 527 9762
intro 9763
dne 9764
mp 566 527 9765
intro 9766
gen 9767
mp 546 527 9768
intro 9769
dne 9770
intro 9771
mp 561 527 527
intro 9773
intro 9774
mp 563 527 9775
intro 9776
dne 9777
mp 561 9772 9778
intro 9779
mp 556 527 527
intro 9781
intro 9782
mp 563 527 9783
intro 9784
dne 9785
mp 556 9780 9786
intro 9787
mp 547 527 527
intro 9789
intro 9790
mp 549 527 9791
intro 9792
dne 9793
mp 547 9788 9794
intro 9795
mp 541 527 527
intro 9797
intro 9798
mp 549 527 9799
intro 9800
dne 9801
mp 541 9796 9802
intro 9803
+ 490 0
= 9805 1
imp 9806 83
all 9807
imp 9808 83
imp 9809 83
= 5635 8
imp 9811 83
all 9812
imp 9813 83
imp 9814 83
= 10 567
imp 9816 83
all 9817
imp 9818 83
imp 9815 9819
spec 293 531 527
spec 9820 1 9821
= 196 1
imp 9823 83
all 9824
imp 9825 83
spec 161 1 527
= 196 567
imp 9828 83
all 9829
imp 9830 83
imp 9814 200
imp 9831 9832
imp 97 200
imp 278 9834
all 9835
spec 114 54 527
spec 9836 531 9837
spec 9833 1 9838
= 1078 531
spec 535 101 527
= 1146 0
+ 3914 54
+ 449 9843
+ 696 9844
+ 51 9845
= 0 490
= 490 0
+ 3914 1
+ 449 9849
+ 696 9850
+ 51 9851
+ 697 54
+ 449 9853
+ 696 9854
+ 51 9855
+ 9852 9856
+ 9851 9855
= 9858 9845
+ 698 1
+ 697 9860
+ 449 9861
+ 715 54
+ 697 9863
+ 449 9864
+ 9862 9865
+ 698 54
+ 697 9867
+ 449 9868
= 9866 9869
+ 51 9862
+ 51 9865
+ 9871 9872
+ 51 9869
= 9873 9874
imp 9870 9875
imp 726 9876
= 2804 8
+ 51 1640
+ 51 1149
+ 9879 9880
= 9881 770
imp 9878 9882
imp 726 9883
all 9884
= 2806 8
= 2808 382
imp 9886 9887
imp 775 9888
all 9889
all 9890
+ 1661 101
= 9892 8
+ 1733 808
= 9894 382
imp 9893 9895
imp 775 9896
all 9897
all 9898
all 9899
spec 824 9851 837
spec 9900 9855 9901
spec 9891 1 9902
spec 9885 9845 9903
spec 9877 0 9904
mp 726 9905 843
+ 9850 9854
= 9907 9844
+ 9861 9864
= 9909 9868
+ 51 9861
+ 51 9864
+ 9911 9912
+ 51 9868
= 9913 9914
imp 9910 9915
imp 726 9916
= 2843 8
+ 51 1639
+ 51 1148
+ 9919 9920
= 9921 770
imp 9918 9922
imp 726 9923
all 9924
= 2845 8
= 2847 382
imp 9926 9927
imp 775 9928
all 9929
all 9930
+ 1660 101
= 9932 8
+ 1764 808
= 9934 382
imp 9933 9935
imp 775 9936
all 9937
all 9938
all 9939
spec 824 9850 837
spec 9940 9854 9941
spec 9931 1 9942
spec 9925 9844 9943
spec 9917 8 9944
mp 726 9945 843
+ 9849 9853
= 9947 9843
+ 9860 9863
= 9949 9867
+ 51 9860
+ 51 9863
+ 9951 9952
+ 51 9867
= 9953 9954
imp 9950 9955
imp 726 9956
= 2882 8
+ 51 1638
+ 51 709
+ 9959 9960
= 9961 770
imp 9958 9962
imp 726 9963
all 9964
= 2884 8
= 2886 382
imp 9966 9967
imp 775 9968
all 9969
all 9970
+ 1659 101
= 9972 8
+ 1795 808
= 9974 382
imp 9973 9975
imp 775 9976
all 9977
all 9978
all 9979
spec 824 9849 837
spec 9980 9853 9981
spec 9971 1 9982
spec 9965 9843 9983
spec 9957 20 9984
mp 726 9985 843
spec 2924 101 2947
mp 986 9987 1054
mp 1059 9988 1102
mp 9948 9986 9989
mp 9908 9946 9990
mp 9859 9906 9991
= 54 9856
= 101 9852
+ 696 9862
= 116 9995
+ 9995 0
= 490 9997
imp 1474 9998
imp 9996 9999
= 567 11
imp 1474 10001
imp 4397 10002
all 10003
spec 4409 54 4410
spec 10004 9852 10005
spec 10000 9856 10006
= 0 9995
= 9995 0
+ 1 9851
+ 1 9862
= 10011 5
= 9862 0
+ 1 9850
+ 1 9861
= 10015 5
= 9861 0
+ 1 9849
+ 1 9860
= 10019 5
= 9860 0
= 9860 2
refl 9849
law 10023
subst 10022 3914 101 4453 10024
subst 10021 4429 101 4431 10025
refl 10018
law 10027
subst 10020 9849 101 10026 10028
+ 0 9860
= 9861 10030
refl 9850
law 10032
subst 10031 449 1 1603 10033
subst 10017 10018 2935 10029 10034
subst 10017 2935 101 4416 10035
refl 10014
law 10037
subst 10016 9850 101 10036 10038
+ 0 9861
= 9862 10040
refl 9851
law 10042
subst 10041 696 1 1614 10043
subst 10013 10014 2935 10039 10044
subst 10013 2935 101 4416 10045
refl 10010
law 10047
subst 10012 9851 101 10046 10048
+ 0 9862
= 9995 10050
refl 9852
law 10052
subst 10051 51 1 1625 10053
subst 10009 10010 2935 10049 10054
subst 10009 2935 101 4416 10055
subst 10008 9852 101 10056 10053
mp 9994 10007 10057
= 54 9855
spec 1477 9855 1479
= 54 9854
spec 1483 9854 1489
= 54 9853
spec 1493 9853 1499
spec 1503 54 1509
mp 1521 10065 1532
mp 10063 10064 10066
mp 10061 10062 10067
mp 10059 10060 10068
mp 9993 10058 10069
subst 9848 9857 9846 9992 10070
refl 531
law 10072
subst 9847 531 9846 10071 10073
+ 9856 9852
+ 9855 9851
= 10076 9845
+ 9865 9862
= 10078 9869
+ 9872 9871
= 10080 9874
imp 10079 10081
imp 726 10082
= 1722 8
+ 9880 9879
= 10085 770
imp 10084 10086
imp 726 10087
all 10088
= 1724 8
= 1727 382
imp 10090 10091
imp 775 10092
all 10093
all 10094
+ 1180 101
= 10096 8
+ 1293 808
= 10098 382
imp 10097 10099
imp 775 10100
all 10101
all 10102
all 10103
spec 824 9855 837
spec 10104 9851 10105
spec 10095 1 10106
spec 10089 9845 10107
spec 10083 0 10108
mp 726 10109 843
+ 9854 9850
= 10111 9844
+ 9864 9861
= 10113 9868
+ 9912 9911
= 10115 9914
imp 10114 10116
imp 726 10117
= 1753 8
+ 9920 9919
= 10120 770
imp 10119 10121
imp 726 10122
all 10123
= 1755 8
= 1758 382
imp 10125 10126
imp 775 10127
all 10128
all 10129
+ 1179 101
= 10131 8
+ 1338 808
= 10133 382
imp 10132 10134
imp 775 10135
all 10136
all 10137
all 10138
spec 824 9854 837
spec 10139 9850 10140
spec 10130 1 10141
spec 10124 9844 10142
spec 10118 8 10143
mp 726 10144 843
+ 9853 9849
= 10146 9843
+ 9863 9860
= 10148 9867
+ 9952 9951
= 10150 9954
imp 10149 10151
imp 726 10152
= 1784 8
+ 9960 9959
= 10155 770
imp 10154 10156
imp 726 10157
all 10158
= 1786 8
= 1789 382
imp 10160 10161
imp 775 10162
all 10163
all 10164
+ 754 101
= 10166 8
+ 1383 808
= 10168 382
imp 10167 10169
imp 775 10170
all 10171
all 10172
all 10173
spec 824 9853 837
spec 10174 9849 10175
spec 10165 1 10176
spec 10159 9843 10177
spec 10153 20 10178
mp 726 10179 843
spec 1827 101 1839
mp 1059 10181 1102
mp 986 10182 1054
mp 10147 10180 10183
mp 10112 10145 10184
mp 10077 10110 10185
+ 696 9865
= 54 10187
+ 10187 0
= 1146 10189
imp 5464 10190
imp 10188 10191
= 1036 11
imp 604 10193
imp 1456 10194
all 10195
spec 1468 101 1469
spec 10196 9856 10197
spec 10192 9852 10198
= 985 0
+ 697 1
+ 449 10201
+ 696 10202
+ 51 10203
+ 9856 10204
+ 9855 10203
= 10206 9855
+ 715 1
+ 697 10208
+ 449 10209
+ 9865 10210
= 10211 9865
+ 51 10210
+ 9872 10213
= 10214 9872
imp 10212 10215
imp 726 10216
= 6030 8
+ 51 1957
+ 9880 10219
= 10220 770
imp 10218 10221
imp 726 10222
all 10223
= 6032 8
+ 1285 2082
= 10226 382
imp 10225 10227
imp 775 10228
all 10229
all 10230
spec 10104 10203 10105
spec 10231 1 10232
spec 10224 9855 10233
spec 10217 0 10234
mp 726 10235 843
+ 9854 10202
= 10237 9854
+ 9864 10209
= 10239 9864
+ 51 10209
+ 9912 10241
= 10242 9912
imp 10240 10243
imp 726 10244
= 6069 8
+ 51 1956
+ 9920 10247
= 10248 770
imp 10246 10249
imp 726 10250
all 10251
= 6071 8
= 6073 382
imp 10253 10254
imp 775 10255
all 10256
all 10257
spec 10139 10202 10140
spec 10258 1 10259
spec 10252 9854 10260
spec 10245 8 10261
mp 726 10262 843
+ 9853 10201
= 10264 9853
+ 9863 10208
= 10266 9863
+ 51 10208
+ 9952 10268
= 10269 9952
imp 10267 10270
imp 726 10271
= 1371 8
+ 51 1153
+ 9960 10274
= 10275 770
imp 10273 10276
imp 726 10277
all 10278
= 1373 8
= 6097 382
imp 10280 10281
imp 775 10282
all 10283
all 10284
spec 10174 10201 10175
spec 10285 1 10286
spec 10279 9853 10287
spec 10272 20 10288
mp 726 10289 843
spec 1418 101 1439
mp 726 10291 843
mp 986 10292 1054
mp 10265 10290 10293
mp 10238 10263 10294
mp 10207 10236 10295
= 1 10204
= 985 10189
imp 2252 10298
imp 10188 10299
= 985 11
imp 2252 10301
imp 1456 10302
all 10303
spec 1468 1 1469
spec 10304 9856 10305
spec 10300 10204 10306
mp 9993 10307 10069
= 1 10203
spec 2990 10203 2991
= 1 10202
spec 2995 10202 2996
= 1 10201
spec 3000 10201 3001
spec 3005 1 3006
mp 3013 10315 3019
mp 10313 10314 10316
mp 10311 10312 10317
mp 10309 10310 10318
mp 10297 10308 10319
subst 10200 10205 9856 10296 10320
spec 447 1 527
subst 1474 985 9856 10321 10322
mp 9993 10199 10323
mp 9994 10324 10057
subst 9842 10075 9846 10186 10325
subst 9842 9846 531 10074 10326
mp 9840 9841 10327
intro 10328
mp 537 9839 10329
mp 9809 10330 527
mp 9826 9827 10331
intro 10332
mp 9810 9822 10333
mp 537 527 10334
mp 564 9804 10335
intro 10336
mp 550 10337 10335
intro 10338
imp 565 83
imp 552 10340
mp 565 527 527
intro 10342
intro 10343
mp 10341 527 10344
intro 10345
dne 10346
mp 565 10339 10347
intro 10348
mp 552 527 527
intro 10350
intro 10351
mp 10341 527 10352
intro 10353
dne 10354
mp 552 10349 10355
intro 10356
imp 551 83
imp 533 10358
mp 551 527 527
intro 10360
intro 10361
mp 10359 527 10362
intro 10363
dne 10364
mp 551 10357 10365
intro 10366
mp 533 527 527
intro 10368
intro 10369
mp 10359 527 10370
intro 10371
dne 10372
mp 533 10367 10373
intro 10374
mp 507 527 10375
intro 3828
intro 5627
+ 3832 101
s 10379
+ 10380 0
= 10381 10379
imp 10382 83
all 10383
imp 10384 83
+ 459 20
spec 161 10386 527
+ 531 3832
+ 10388 0
= 10389 10379
imp 10390 83
all 10391
imp 10392 83
= 10381 10388
imp 10394 83
all 10395
imp 10396 83
+ 457 116
s 10398
+ 10399 0
+ 490 457
= 10400 10401
imp 10402 83
all 10403
imp 10404 83
+ 10401 0
= 10406 8
imp 10407 83
all 10408
imp 10409 83
= 10400 8
imp 10411 83
all 10412
imp 10413 83
imp 10410 10414
imp 10405 10415
+ 3887 297
s 10417
+ 10418 0
= 10419 20
imp 10420 83
all 10421
imp 10422 83
= 10419 8
imp 10424 83
all 10425
imp 10426 83
imp 97 10427
imp 10423 10428
all 10429
+ 505 459
s 10386
spec 114 10432 527
spec 10430 10431 10433
spec 10416 10386 10434
+ 10432 1
= 10436 10431
spec 10395 1 527
+ 10380 1
= 10439 0
= 0 10388
= 10388 0
+ 5743 5087
+ 5742 5086
= 10444 6490
+ 5748 5093
= 10446 6496
+ 5756 5096
= 10448 6499
imp 10447 10449
imp 726 10450
+ 5763 5103
= 10452 8
+ 5766 5106
= 10454 770
imp 10453 10455
imp 726 10456
all 10457
+ 5773 5114
= 10459 8
+ 5776 5117
= 10461 382
imp 10460 10462
imp 775 10463
all 10464
all 10465
+ 733 1217
+ 708 10467
+ 10468 101
= 10469 8
+ 51 10468
+ 10471 808
= 10472 382
imp 10470 10473
imp 775 10474
all 10475
all 10476
all 10477
spec 824 5742 837
spec 10478 5086 10479
spec 10466 1 10480
spec 10458 6490 10481
spec 10451 0 10482
mp 726 10483 843
+ 5741 5085
= 10485 6489
+ 5747 5092
= 10487 6495
+ 5792 5133
= 10489 6534
imp 10488 10490
imp 726 10491
+ 5762 5102
= 10493 8
+ 5800 5140
= 10495 770
imp 10494 10496
imp 726 10497
all 10498
+ 5772 5113
= 10500 8
+ 5808 5148
= 10502 382
imp 10501 10503
imp 775 10504
all 10505
all 10506
+ 10467 101
= 10508 8
+ 51 10467
+ 10510 808
= 10511 382
imp 10509 10512
imp 775 10513
all 10514
all 10515
all 10516
spec 824 5741 837
spec 10517 5085 10518
spec 10507 1 10519
spec 10499 6489 10520
spec 10492 8 10521
mp 726 10522 843
+ 5824 5164
= 10524 6565
imp 5163 10525
imp 986 10526
+ 5832 5171
= 10528 1001
imp 5170 10529
imp 986 10530
all 10531
+ 5840 5179
= 10533 382
imp 5178 10534
imp 1006 10535
all 10536
all 10537
+ 55 1217
+ 10539 808
= 10540 382
imp 1311 10541
imp 1006 10542
all 10543
all 10544
all 10545
spec 1035 1149 1048
spec 10546 5084 10547
spec 10538 54 10548
spec 10532 4852 10549
spec 10527 20 10550
mp 986 10551 1054
mp 5161 10552 5214
mp 10486 10523 10553
mp 10445 10484 10554
= 505 5743
+ 696 5748
= 531 10557
+ 10557 0
= 10388 10559
imp 5219 10560
imp 10558 10561
= 490 8
= 10401 11
imp 5223 10564
imp 10563 10565
all 10566
= 567 8
+ 567 20
= 10569 11
imp 340 10570
imp 10568 10571
all 10572
all 10573
spec 445 505 527
spec 10574 459 10575
spec 10567 5743 10576
spec 10562 5087 10577
= 531 0
+ 5960 1152
+ 5959 1151
= 10581 5742
+ 5965 1165
= 10583 5748
+ 5968 1173
= 10585 5756
imp 10584 10586
imp 726 10587
+ 5974 1182
= 10589 8
+ 5977 1190
= 10591 770
imp 10590 10592
imp 726 10593
all 10594
+ 5984 1200
= 10596 8
+ 5987 1208
= 10598 382
imp 10597 10599
imp 775 10600
all 10601
all 10602
+ 753 4173
+ 733 10604
+ 708 10605
+ 10606 101
= 10607 8
+ 51 10606
+ 10609 808
= 10610 382
imp 10608 10611
imp 775 10612
all 10613
all 10614
all 10615
spec 824 5959 837
spec 10616 1151 10617
spec 10603 1 10618
spec 10595 5742 10619
spec 10588 0 10620
mp 726 10621 843
+ 5958 1150
= 10623 5741
+ 5964 1164
= 10625 5747
+ 6003 1240
= 10627 5792
imp 10626 10628
imp 726 10629
+ 5973 1181
= 10631 8
+ 6010 1248
= 10633 770
imp 10632 10634
imp 726 10635
all 10636
+ 5983 1199
= 10638 8
+ 6018 1257
= 10640 382
imp 10639 10641
imp 775 10642
all 10643
all 10644
+ 10605 101
= 10646 8
+ 51 10605
+ 10648 808
= 10649 382
imp 10647 10650
imp 775 10651
all 10652
all 10653
all 10654
spec 824 5958 837
spec 10655 1150 10656
spec 10645 1 10657
spec 10637 5741 10658
spec 10630 8 10659
mp 726 10660 843
+ 1957 1149
= 10662 1149
+ 1965 1163
= 10664 1163
+ 6034 1285
= 10666 5824
imp 10665 10667
imp 986 10668
+ 1981 1180
= 10670 8
+ 6041 1293
= 10672 1001
imp 10671 10673
imp 986 10674
all 10675
+ 1999 1198
= 10677 8
+ 6049 1302
= 10679 382
imp 10678 10680
imp 1006 10681
all 10682
all 10683
+ 10604 101
= 10685 8
+ 55 10604
+ 10687 808
= 10688 382
imp 10686 10689
imp 1006 10690
all 10691
all 10692
all 10693
spec 1035 1957 1048
spec 10694 1149 10695
spec 10684 54 10696
spec 10676 1149 10697
spec 10669 20 10698
mp 986 10699 1054
+ 1956 1148
= 10701 1148
+ 1964 1162
= 10703 1162
+ 2126 1330
= 10705 1330
imp 10704 10706
imp 726 10707
+ 1980 1179
= 10709 8
+ 2134 1338
= 10711 770
imp 10710 10712
imp 726 10713
all 10714
+ 1998 1197
= 10716 8
+ 2143 1347
= 10718 382
imp 10717 10719
imp 775 10720
all 10721
all 10722
+ 51 4173
+ 10724 808
= 10725 382
imp 4304 10726
imp 775 10727
all 10728
all 10729
all 10730
spec 824 1956 837
spec 10731 1148 10732
spec 10723 1 10733
spec 10715 1148 10734
spec 10708 101 10735
mp 726 10736 843
+ 2170 1375
= 10738 1375
imp 6827 10739
imp 726 10740
+ 2178 1383
= 10742 770
imp 6833 10743
imp 726 10744
all 10745
+ 2187 1392
= 10747 382
imp 6840 10748
imp 775 10749
all 10750
all 10751
spec 4351 709 4352
spec 10752 1 10753
spec 10746 709 10754
spec 10741 116 10755
mp 726 10756 843
mp 6825 10757 6878
mp 10702 10737 10758
mp 10663 10700 10759
mp 10624 10661 10760
mp 10582 10622 10761
= 101 6135
+ 6135 0
= 531 10764
imp 1474 10765
imp 10763 10766
= 116 8
= 490 11
imp 1474 10769
imp 10768 10770
all 10771
+ 297 20
= 10773 11
imp 340 10774
imp 4397 10775
all 10776
all 10777
spec 445 20 527
spec 10778 54 10779
spec 10772 5960 10780
spec 10767 1152 10781
mp 6122 10782 6198
mp 1449 10783 1538
subst 10579 10580 5743 10762 10784
mp 10556 10578 10785
mp 5218 10786 5485
subst 10442 10443 6491 10555 10787
refl 10431
law 10789
subst 10441 10431 6491 10788 10790
+ 6491 1960
+ 6490 1959
= 10793 6490
+ 6496 1967
= 10795 6496
+ 6499 1970
= 10797 6499
imp 10796 10798
imp 726 10799
+ 6505 1983
= 10801 8
+ 6508 1987
= 10803 770
imp 10802 10804
imp 726 10805
all 10806
+ 6515 2001
= 10808 8
+ 6518 2005
= 10810 382
imp 10809 10811
imp 775 10812
all 10813
all 10814
+ 733 4892
+ 708 10816
+ 10817 101
= 10818 8
+ 51 10817
+ 10820 808
= 10821 382
imp 10819 10822
imp 775 10823
all 10824
all 10825
all 10826
spec 824 6490 837
spec 10827 1959 10828
spec 10815 1 10829
spec 10807 6490 10830
spec 10800 0 10831
mp 726 10832 843
+ 6489 1958
= 10834 6489
+ 6495 1966
= 10836 6495
+ 6534 2038
= 10838 6534
imp 10837 10839
imp 726 10840
+ 6504 1982
= 10842 8
+ 6541 2046
= 10844 770
imp 10843 10845
imp 726 10846
all 10847
+ 6514 2000
= 10849 8
+ 6549 2055
= 10851 382
imp 10850 10852
imp 775 10853
all 10854
all 10855
+ 10816 101
= 10857 8
+ 51 10816
+ 10859 808
= 10860 382
imp 10858 10861
imp 775 10862
all 10863
all 10864
all 10865
spec 824 6489 837
spec 10866 1958 10867
spec 10856 1 10868
spec 10848 6489 10869
spec 10841 8 10870
mp 726 10871 843
+ 6565 2082
= 10873 6565
imp 7893 10874
imp 986 10875
+ 6572 2090
= 10877 1001
imp 7899 10878
imp 986 10879
all 10880
+ 6580 2099
= 10882 382
imp 7906 10883
imp 1006 10884
all 10885
all 10886
+ 55 4892
+ 10888 808
= 10889 382
imp 4980 10890
imp 1006 10891
all 10892
all 10893
all 10894
spec 1035 4852 1048
spec 10895 1957 10896
spec 10887 54 10897
spec 10881 4852 10898
spec 10876 20 10899
mp 986 10900 1054
mp 7891 10901 7967
mp 10835 10872 10902
mp 10794 10833 10903
= 10432 6491
+ 696 6496
= 10380 10906
+ 10906 0
= 10439 10908
imp 2252 10909
imp 10907 10910
= 10399 8
+ 10399 1
= 10913 11
imp 2252 10914
imp 10912 10915
all 10916
= 10418 8
+ 10418 20
= 10919 11
imp 340 10920
imp 10918 10921
all 10922
all 10923
spec 445 10432 527
spec 10924 1 10925
spec 10917 6491 10926
spec 10911 1960 10927
= 10380 0
+ 54 10386
+ 54 10379
= 10931 0
+ 5732 5084
+ 696 10933
+ 51 10934
+ 1152 10935
+ 1151 10934
= 10937 6490
+ 3914 5091
+ 449 10939
+ 1165 10940
= 10941 6496
+ 51 10940
+ 1173 10943
= 10944 6499
imp 10942 10945
imp 726 10946
+ 698 5101
+ 697 10948
+ 1182 10949
= 10950 8
+ 51 10949
+ 1190 10952
= 10953 770
imp 10951 10954
imp 726 10955
all 10956
+ 699 5112
+ 715 10958
+ 1200 10959
= 10960 8
+ 51 10959
+ 1208 10962
= 10963 382
imp 10961 10964
imp 775 10965
all 10966
all 10967
spec 1229 10934 1230
spec 10968 1 10969
spec 10957 6490 10970
spec 10947 0 10971
mp 726 10972 843
+ 1150 10933
= 10974 6489
+ 1164 10939
= 10976 6495
+ 51 10939
+ 1240 10978
= 10979 6534
imp 10977 10980
imp 726 10981
+ 1181 10948
= 10983 8
+ 51 10948
+ 1248 10985
= 10986 770
imp 10984 10987
imp 726 10988
all 10989
+ 1199 10958
= 10991 8
+ 51 10958
+ 1257 10993
= 10994 382
imp 10992 10995
imp 775 10996
all 10997
all 10998
spec 1274 10933 1275
spec 10999 1 11000
spec 10990 6489 11001
spec 10982 8 11002
mp 726 11003 843
+ 55 5091
+ 1285 11005
= 11006 6565
imp 5163 11007
imp 1059 11008
+ 55 5101
+ 1293 11010
= 11011 1001
imp 5170 11012
imp 1059 11013
all 11014
+ 55 5112
+ 1302 11016
= 11017 382
imp 5178 11018
imp 1072 11019
all 11020
all 11021
spec 6062 5084 6063
spec 11022 54 11023
spec 11015 4852 11024
spec 11009 20 11025
mp 1059 11026 1102
mp 5161 11027 5214
mp 10975 11004 11028
mp 10938 10973 11029
= 10386 10935
= 10379 0
= 10931 1452
imp 11032 11033
imp 1451 11034
= 10398 0
+ 54 10398
= 11037 11
imp 11036 11038
imp 1456 11039
all 11040
spec 1468 10386 1469
spec 11041 1152 11042
spec 11035 10935 11043
mp 1449 11044 1538
+ 5087 5960
+ 5086 5959
= 11047 10934
+ 5093 5965
= 11049 10940
+ 5096 5968
= 11051 10943
imp 11050 11052
imp 726 11053
+ 5103 5974
= 11055 8
+ 5106 5977
= 11057 770
imp 11056 11058
imp 726 11059
all 11060
+ 5114 5984
= 11062 8
+ 5117 5987
= 11064 382
imp 11063 11065
imp 775 11066
all 11067
all 11068
+ 759 5256
+ 727 11070
+ 708 11071
+ 11072 101
= 11073 8
+ 51 11072
+ 11075 808
= 11076 382
imp 11074 11077
imp 775 11078
all 11079
all 11080
all 11081
spec 824 5086 837
spec 11082 5959 11083
spec 11069 1 11084
spec 11061 10934 11085
spec 11054 0 11086
mp 726 11087 843
+ 5085 5958
= 11089 10933
+ 5092 5964
= 11091 10939
+ 5133 6003
= 11093 10978
imp 11092 11094
imp 726 11095
+ 5102 5973
= 11097 8
+ 5140 6010
= 11099 770
imp 11098 11100
imp 726 11101
all 11102
+ 5113 5983
= 11104 8
+ 5148 6018
= 11106 382
imp 11105 11107
imp 775 11108
all 11109
all 11110
+ 11071 101
= 11112 8
+ 51 11071
+ 11114 808
= 11115 382
imp 11113 11116
imp 775 11117
all 11118
all 11119
all 11120
spec 824 5085 837
spec 11121 5958 11122
spec 11111 1 11123
spec 11103 10933 11124
spec 11096 8 11125
mp 726 11126 843
+ 5084 1957
= 11128 5084
+ 5091 1965
= 11130 5091
+ 5164 6034
= 11132 11005
imp 11131 11133
imp 1059 11134
+ 5101 1981
= 11136 8
+ 5171 6041
= 11138 1001
imp 11137 11139
imp 1059 11140
all 11141
+ 5112 1999
= 11143 8
+ 5179 6049
= 11145 382
imp 11144 11146
imp 1072 11147
all 11148
all 11149
+ 11070 101
= 11151 8
+ 51 11070
+ 11153 1080
= 11154 382
imp 11152 11155
imp 1072 11156
all 11157
all 11158
all 11159
spec 1095 5084 1096
spec 11160 1957 11161
spec 11150 54 11162
spec 11142 5084 11163
spec 11135 20 11164
mp 1059 11165 1102
+ 5191 2126
= 11167 5191
imp 5357 11168
imp 986 11169
+ 5196 2134
= 11171 1001
imp 5363 11172
imp 986 11173
all 11174
+ 5202 2143
= 11176 382
imp 5370 11177
imp 1006 11178
all 11179
all 11180
+ 55 5256
+ 11182 808
= 11183 382
imp 5378 11184
imp 1006 11185
all 11186
all 11187
all 11188
spec 1035 1154 1048
spec 11189 1956 11190
spec 11181 54 11191
spec 11175 1154 11192
spec 11170 101 11193
mp 986 11194 1054
mp 5355 11195 5458
mp 11129 11166 11196
mp 11090 11127 11197
mp 11048 11088 11198
+ 696 5093
= 3832 11200
+ 11200 0
= 10379 11202
imp 6123 11203
imp 11201 11204
= 10398 11
imp 5464 11206
imp 6897 11207
all 11208
= 3887 8
= 8027 11
imp 340 11211
imp 11210 11212
all 11213
all 11214
spec 445 459 527
spec 11215 20 11216
spec 11209 5087 11217
spec 11205 5960 11218
mp 5218 11219 5485
mp 6122 11220 6198
subst 11032 11046 10935 11199 11221
mp 11031 11045 11222
subst 10932 10936 6491 11030 11223
spec 447 10386 527
subst 10929 10930 6491 11224 11225
mp 10905 10928 11226
mp 2248 11227 3025
subst 10440 10792 6491 10904 11228
subst 10440 6491 10431 10791 11229
mp 10437 10438 11230
intro 11231
mp 10397 10435 11232
+ 531 0
= 11234 3832
imp 11235 83
all 11236
imp 11237 83
= 9805 457
imp 11239 83
all 11240
imp 11241 83
= 10406 7264
imp 11243 83
all 11244
imp 11245 83
imp 7310 11246
imp 11242 11247
= 5635 3887
imp 11249 83
all 11250
imp 11251 83
+ 10569 0
+ 3887 8
= 11253 11254
imp 11255 83
all 11256
imp 11257 83
imp 97 11258
imp 11252 11259
all 11260
= 581 101
imp 11262 83
all 11263
imp 11264 83
+ 574 20
+ 11266 0
= 11267 124
imp 11268 83
all 11269
imp 11270 83
imp 97 11271
imp 11265 11272
all 11273
all 11274
spec 133 505 527
spec 11275 459 11276
spec 11261 459 11277
spec 11248 20 11278
= 102 297
imp 11280 83
all 11281
imp 11282 83
= 117 456
imp 11284 83
all 11285
imp 11286 83
= 9805 7323
imp 11288 83
all 11289
imp 11290 83
imp 200 11291
imp 11287 11292
= 591 616
imp 11294 83
all 11295
imp 11296 83
+ 10773 0
+ 616 8
= 11298 11299
imp 11300 83
all 11301
imp 11302 83
imp 97 11303
imp 11297 11304
all 11305
= 586 101
imp 11307 83
all 11308
imp 11309 83
= 5575 124
imp 11311 83
all 11312
imp 11313 83
imp 97 11314
imp 11310 11315
all 11316
all 11317
spec 133 20 527
spec 11318 116 11319
spec 11306 54 11320
spec 11293 101 11321
mp 11283 11322 527
mp 7301 11323 7351
mp 11238 11279 11324
mp 7297 11325 7360
mp 10393 11233 11326
mp 10385 10387 11327
intro 11328
mp 3092 3100 11329
mp 590 3087 11330
intro 11331
mp 5630 11332 8512
mp 580 527 11333
intro 11334
mp 3839 10378 11335
intro 11336
dne 11337
intro 11338
mp 3831 11339 9751
mp 580 527 11340
intro 11341
mp 579 10377 11342
intro 11343
dne 11344
mp 580 527 11345
intro 11346
dne 11347
mp 508 527 11348
intro 11349
gen 11350
mp 572 527 11351
intro 11352
dne 11353
mp 508 527 11354
intro 11355
gen 11356
mp 546 527 11357
intro 11358
dne 11359
intro 11360
mp 561 11361 9778
intro 11362
mp 556 11363 9786
intro 11364
mp 547 11365 9794
intro 11366
mp 541 11367 9802
intro 11368
mp 564 11369 10335
intro 11370
mp 550 11371 10335
intro 11372
mp 565 11373 10347
intro 11374
mp 552 11375 10355
intro 11376
mp 551 11377 10365
intro 11378
mp 533 11379 10373
intro 11380
mp 509 10376 11381
intro 11382
mp 512 530 11383
= 591 101
imp 11385 83
all 11386
imp 11387 83
+ 297 101
s 11389
+ 11390 0
= 11391 11389
imp 11392 83
all 11393
imp 11394 83
spec 161 122 527
+ 208 3832
+ 11397 0
= 11398 11389
imp 11399 83
all 11400
imp 11401 83
= 11391 11397
imp 11403 83
all 11404
imp 11405 83
+ 456 116
s 11407
+ 11408 0
+ 295 457
= 11409 11410
imp 11411 83
all 11412
imp 11413 83
+ 11410 0
= 11415 8
imp 11416 83
all 11417
imp 11418 83
= 11409 8
imp 11420 83
all 11421
imp 11422 83
imp 11419 11423
imp 11414 11424
+ 616 297
s 11426
+ 11427 0
= 11428 20
imp 11429 83
all 11430
imp 11431 83
= 11428 8
imp 11433 83
all 11434
imp 11435 83
imp 97 11436
imp 11432 11437
all 11438
+ 148 459
s 122
spec 114 11441 527
spec 11439 11440 11442
spec 11425 122 11443
+ 11441 101
= 11445 11440
spec 11404 101 527
+ 11390 116
= 11448 0
= 0 11397
= 11397 0
= 208 10557
= 11397 10559
imp 5219 11453
imp 11452 11454
= 295 8
= 11410 11
imp 5223 11457
imp 11456 11458
all 11459
= 298 8
+ 298 20
= 11462 11
imp 340 11463
imp 11461 11464
all 11465
all 11466
spec 445 148 527
spec 11467 459 11468
spec 11460 5743 11469
spec 11455 5087 11470
mp 5943 11471 6202
mp 5218 11472 5485
subst 11451 10443 6491 10555 11473
refl 11440
law 11475
subst 11450 11440 6491 11474 11476
+ 5732 711
+ 696 11478
+ 51 11479
+ 11480 4135
+ 11479 4134
= 11482 6490
+ 3914 730
+ 449 11484
+ 11485 4141
= 11486 6496
+ 51 11485
+ 11488 4144
= 11489 6499
imp 11487 11490
imp 726 11491
+ 698 756
+ 697 11493
+ 11494 4151
= 11495 8
+ 51 11494
+ 11497 4154
= 11498 770
imp 11496 11499
imp 726 11500
all 11501
+ 699 779
+ 715 11503
+ 11504 4162
= 11505 8
+ 51 11504
+ 11507 4165
= 11508 382
imp 11506 11509
imp 775 11510
all 11511
all 11512
+ 733 802
+ 708 11514
+ 11515 101
= 11516 8
+ 51 11515
+ 11518 808
= 11519 382
imp 11517 11520
imp 775 11521
all 11522
all 11523
all 11524
spec 824 11479 837
spec 11525 4134 11526
spec 11513 1 11527
spec 11502 6490 11528
spec 11492 0 11529
mp 726 11530 843
+ 11478 4133
= 11532 6489
+ 11484 4140
= 11534 6495
+ 51 11484
+ 11536 4197
= 11537 6534
imp 11535 11538
imp 726 11539
+ 11493 4150
= 11541 8
+ 51 11493
+ 11543 4204
= 11544 770
imp 11542 11545
imp 726 11546
all 11547
+ 11503 4161
= 11549 8
+ 51 11503
+ 11551 4212
= 11552 382
imp 11550 11553
imp 775 11554
all 11555
all 11556
+ 11514 101
= 11558 8
+ 51 11514
+ 11560 808
= 11561 382
imp 11559 11562
imp 775 11563
all 11564
all 11565
all 11566
spec 824 11478 837
spec 11567 4133 11568
spec 11557 1 11569
spec 11548 6489 11570
spec 11540 8 11571
mp 726 11572 843
+ 711 4132
= 11574 4852
+ 730 4139
= 11576 4859
+ 55 730
+ 11578 4239
= 11579 6565
imp 11577 11580
imp 986 11581
+ 756 4149
= 11583 8
+ 55 756
+ 11585 4246
= 11586 1001
imp 11584 11587
imp 986 11588
all 11589
+ 779 4160
= 11591 8
+ 55 779
+ 11593 4254
= 11594 382
imp 11592 11595
imp 1006 11596
all 11597
all 11598
+ 55 802
+ 11600 808
= 11601 382
imp 922 11602
imp 1006 11603
all 11604
all 11605
all 11606
spec 1035 711 1048
spec 11607 4132 11608
spec 11599 54 11609
spec 11590 4852 11610
spec 11582 20 11611
mp 986 11612 1054
+ 941 4281
= 11614 4999
imp 7921 11615
imp 1059 11616
+ 950 4288
= 11618 1001
imp 7927 11619
imp 1059 11620
all 11621
+ 959 4296
= 11623 382
imp 7934 11624
imp 1072 11625
all 11626
all 11627
+ 969 1080
= 11629 382
imp 968 11630
imp 1072 11631
all 11632
all 11633
all 11634
spec 1095 710 1096
spec 11635 1956 11636
spec 11628 54 11637
spec 11622 710 11638
spec 11617 101 11639
mp 1059 11640 1102
mp 7919 11641 7966
mp 11575 11613 11642
mp 11533 11573 11643
mp 11483 11531 11644
= 11441 11480
+ 696 11485
= 11390 11647
+ 11647 0
= 11448 11649
imp 5464 11650
imp 11648 11651
= 11408 8
+ 11408 297
= 11654 11
imp 604 11655
imp 11653 11656
all 11657
= 11427 8
+ 11427 20
= 11660 11
imp 340 11661
imp 11659 11662
all 11663
all 11664
spec 445 11441 527
spec 11665 101 11666
spec 11658 11480 11667
spec 11652 4135 11668
= 11390 0
+ 54 122
+ 54 11389
= 11672 0
+ 5732 1155
+ 696 11674
+ 51 11675
+ 1152 11676
+ 1151 11675
= 11678 11479
+ 3914 1168
+ 449 11680
+ 1165 11681
= 11682 11485
+ 51 11681
+ 1173 11684
= 11685 11488
imp 11683 11686
imp 726 11687
+ 698 1185
+ 697 11689
+ 1182 11690
= 11691 8
+ 51 11690
+ 1190 11693
= 11694 770
imp 11692 11695
imp 726 11696
all 11697
+ 699 1203
+ 715 11699
+ 1200 11700
= 11701 8
+ 51 11700
+ 1208 11703
= 11704 382
imp 11702 11705
imp 775 11706
all 11707
all 11708
spec 1229 11675 1230
spec 11709 1 11710
spec 11698 11479 11711
spec 11688 0 11712
mp 726 11713 843
+ 1150 11674
= 11715 11478
+ 1164 11680
= 11717 11484
+ 51 11680
+ 1240 11719
= 11720 11536
imp 11718 11721
imp 726 11722
+ 1181 11689
= 11724 8
+ 51 11689
+ 1248 11726
= 11727 770
imp 11725 11728
imp 726 11729
all 11730
+ 1199 11699
= 11732 8
+ 51 11699
+ 1257 11734
= 11735 382
imp 11733 11736
imp 775 11737
all 11738
all 11739
spec 1274 11674 1275
spec 11740 1 11741
spec 11731 11478 11742
spec 11723 8 11743
mp 726 11744 843
+ 55 1168
+ 1285 11746
= 11747 11578
imp 1284 11748
imp 1059 11749
+ 55 1185
+ 1293 11751
= 11752 1001
imp 1292 11753
imp 1059 11754
all 11755
+ 55 1203
+ 1302 11757
= 11758 382
imp 1301 11759
imp 1072 11760
all 11761
all 11762
spec 6062 1155 6063
spec 11763 54 11764
spec 11756 711 11765
spec 11750 20 11766
mp 1059 11767 1102
mp 1282 11768 1444
mp 11716 11745 11769
mp 11679 11714 11770
= 122 11676
= 11389 0
= 11672 1452
imp 11773 11774
imp 1451 11775
= 11407 0
+ 54 11407
= 11778 11
imp 11777 11779
imp 1456 11780
all 11781
spec 1468 122 1469
spec 11782 1152 11783
spec 11776 11676 11784
mp 1449 11785 1538
+ 1158 5960
+ 1157 5959
= 11788 11675
+ 1170 5965
= 11790 11681
+ 1174 5968
= 11792 11684
imp 11791 11793
imp 726 11794
+ 1187 5974
= 11796 8
+ 1191 5977
= 11798 770
imp 11797 11799
imp 726 11800
all 11801
+ 1205 5984
= 11803 8
+ 1209 5987
= 11805 382
imp 11804 11806
imp 775 11807
all 11808
all 11809
spec 5269 5959 5270
spec 11810 1 11811
spec 11802 11675 11812
spec 11795 0 11813
mp 726 11814 843
+ 1156 5958
= 11816 11674
+ 1169 5964
= 11818 11680
+ 1241 6003
= 11820 11719
imp 11819 11821
imp 726 11822
+ 1186 5973
= 11824 8
+ 1249 6010
= 11826 770
imp 11825 11827
imp 726 11828
all 11829
+ 1204 5983
= 11831 8
+ 1258 6018
= 11833 382
imp 11832 11834
imp 775 11835
all 11836
all 11837
spec 5308 5958 5309
spec 11838 1 11839
spec 11830 11674 11840
spec 11823 8 11841
mp 726 11842 843
+ 1155 1957
= 11844 1155
+ 1168 1965
= 11846 1168
+ 1286 6034
= 11848 11746
imp 11847 11849
imp 1059 11850
+ 1185 1981
= 11852 8
+ 1294 6041
= 11854 1001
imp 11853 11855
imp 1059 11856
all 11857
+ 1203 1999
= 11859 8
+ 1303 6049
= 11861 382
imp 11860 11862
imp 1072 11863
all 11864
all 11865
+ 5340 1080
= 11867 382
imp 5339 11868
imp 1072 11869
all 11870
all 11871
all 11872
spec 1095 1155 1096
spec 11873 1957 11874
spec 11866 54 11875
spec 11858 1155 11876
spec 11851 20 11877
mp 1059 11878 1102
+ 1331 2126
= 11880 1331
imp 5357 11881
imp 726 11882
+ 1339 2134
= 11884 770
imp 5363 11885
imp 726 11886
all 11887
+ 1348 2143
= 11889 382
imp 5370 11890
imp 775 11891
all 11892
all 11893
spec 7183 1956 7184
spec 11894 1 11895
spec 11888 1154 11896
spec 11883 101 11897
mp 726 11898 843
mp 5355 11899 5458
mp 11845 11879 11900
mp 11817 11843 11901
mp 11789 11815 11902
= 11389 5465
imp 6123 11904
imp 5463 11905
= 11407 11
imp 5464 11907
imp 4403 11908
all 11909
spec 5478 20 5479
spec 11910 1158 11911
spec 11906 5960 11912
mp 1448 11913 1631
mp 6122 11914 6198
subst 11773 11787 11676 11903 11915
mp 11772 11786 11916
subst 11673 11677 11480 11771 11917
spec 447 122 527
subst 11670 11671 11480 11918 11919
mp 11646 11669 11920
mp 4390 11921 4489
subst 11449 11481 6491 11645 11922
subst 11449 6491 11440 11477 11923
mp 11446 11447 11924
intro 11925
mp 11406 11444 11926
= 296 456
imp 11928 83
all 11929
imp 11930 83
= 11415 7323
imp 11932 83
all 11933
imp 11934 83
imp 7310 11935
imp 11931 11936
= 3032 616
imp 11938 83
all 11939
imp 11940 83
+ 11462 0
= 11942 11299
imp 11943 83
all 11944
imp 11945 83
imp 97 11946
imp 11941 11947
all 11948
= 610 101
imp 11950 83
all 11951
imp 11952 83
+ 609 20
+ 11954 0
= 11955 124
imp 11956 83
all 11957
imp 11958 83
imp 97 11959
imp 11953 11960
all 11961
all 11962
spec 133 148 527
spec 11963 116 11964
spec 11949 459 11965
spec 11937 20 11966
mp 322 11967 527
mp 7297 11968 7360
mp 11402 11927 11969
mp 11395 11396 11970
intro 11971
mp 3092 3100 11972
mp 590 3087 11973
intro 11974
mp 5630 11975 8512
mp 580 527 11976
intro 11977
mp 3839 10378 11978
intro 11979
dne 11980
intro 11981
+ 631 54
s 11983
+ 11984 0
= 11985 11983
imp 11986 83
all 11987
imp 11988 83
+ 638 54
spec 161 11990 527
+ 298 208
+ 11992 574
+ 11993 0
= 11994 11983
imp 11995 83
all 11996
imp 11997 83
= 11985 11993
imp 11999 83
all 12000
imp 12001 83
+ 651 54
s 12003
+ 12004 0
+ 609 295
+ 12006 650
= 12005 12007
imp 12008 83
all 12009
imp 12010 83
+ 12007 0
= 12012 8
imp 12013 83
all 12014
imp 12015 83
= 12005 8
imp 12017 83
all 12018
imp 12019 83
imp 12016 12020
imp 12011 12021
+ 672 54
s 12023
+ 12024 0
= 12025 20
imp 12026 83
all 12027
imp 12028 83
= 12025 8
imp 12030 83
all 12031
imp 12032 83
imp 97 12033
imp 12029 12034
all 12035
+ 295 148
+ 12037 567
s 11990
spec 114 12039 527
spec 12036 12038 12040
spec 12022 11990 12041
+ 12039 20
= 12043 12038
spec 12000 20 527
+ 11984 101
= 12046 0
+ 698 8586
+ 697 12048
+ 5732 12049
+ 696 12050
+ 51 12051
= 0 11993
= 11993 0
+ 5732 7451
+ 696 12055
+ 51 12056
+ 12057 721
+ 12056 720
= 12059 12051
+ 3914 7458
+ 449 12061
+ 12062 738
+ 699 8607
+ 715 12064
+ 3914 12065
+ 449 12066
= 12063 12067
+ 51 12062
+ 12069 747
+ 51 12067
= 12070 12071
imp 12068 12072
imp 726 12073
+ 698 7468
+ 697 12075
+ 12076 764
= 12077 8
+ 51 12076
+ 12079 768
= 12080 770
imp 12078 12081
imp 726 12082
all 12083
+ 699 7479
+ 715 12085
+ 12086 787
= 12087 8
+ 51 12086
+ 12089 791
= 12090 382
imp 12088 12091
imp 775 12092
all 12093
all 12094
+ 753 6245
+ 733 12096
+ 708 12097
+ 12098 101
= 12099 8
+ 51 12098
+ 12101 808
= 12102 382
imp 12100 12103
imp 775 12104
all 12105
all 12106
all 12107
spec 824 12056 837
spec 12108 720 12109
spec 12095 1 12110
spec 12084 12051 12111
spec 12074 0 12112
mp 726 12113 843
+ 12055 719
= 12115 12050
+ 12061 737
= 12117 12066
+ 51 12061
+ 12119 850
+ 51 12066
= 12120 12121
imp 12118 12122
imp 726 12123
+ 12075 763
= 12125 8
+ 51 12075
+ 12127 859
= 12128 770
imp 12126 12129
imp 726 12130
all 12131
+ 12085 786
= 12133 8
+ 51 12085
+ 12135 868
= 12136 382
imp 12134 12137
imp 775 12138
all 12139
all 12140
+ 12097 101
= 12142 8
+ 51 12097
+ 12144 808
= 12145 382
imp 12143 12146
imp 775 12147
all 12148
all 12149
all 12150
spec 824 12055 837
spec 12151 719 12152
spec 12141 1 12153
spec 12132 12050 12154
spec 12124 8 12155
mp 726 12156 843
+ 7451 718
= 12158 12049
+ 7458 736
= 12160 12065
+ 55 7458
+ 12162 896
+ 55 12065
= 12163 12164
imp 12161 12165
imp 986 12166
+ 7468 762
= 12168 8
+ 55 7468
+ 12170 905
= 12171 1001
imp 12169 12172
imp 986 12173
all 12174
+ 7479 785
= 12176 8
+ 55 7479
+ 12178 914
= 12179 382
imp 12177 12180
imp 1006 12181
all 12182
all 12183
+ 12096 101
= 12185 8
+ 55 12096
+ 12187 808
= 12188 382
imp 12186 12189
imp 1006 12190
all 12191
all 12192
all 12193
spec 1035 7451 1048
spec 12194 718 12195
spec 12184 54 12196
spec 12175 12049 12197
spec 12167 20 12198
mp 986 12199 1054
+ 5734 717
= 12201 12048
+ 5751 735
= 12203 12064
+ 7562 942
+ 51 12064
= 12205 12206
imp 12204 12207
imp 726 12208
+ 6218 761
= 12210 8
+ 7569 951
= 12212 770
imp 12211 12213
imp 726 12214
all 12215
+ 6231 784
= 12217 8
+ 7577 960
= 12219 382
imp 12218 12220
imp 775 12221
all 12222
all 12223
+ 51 6245
+ 12225 808
= 12226 382
imp 6373 12227
imp 775 12228
all 12229
all 12230
all 12231
spec 824 5734 837
spec 12232 717 12233
spec 12224 1 12234
spec 12216 12048 12235
spec 12209 101 12236
mp 726 12237 843
+ 5894 990
+ 55 8607
= 12239 12240
imp 8796 12241
imp 986 12242
+ 6398 999
= 12244 1001
imp 8804 12245
imp 986 12246
all 12247
+ 6406 1010
= 12249 382
imp 8812 12250
imp 1006 12251
all 12252
all 12253
spec 6422 716 6423
spec 12254 54 12255
spec 12248 8586 12256
spec 12243 116 12257
mp 986 12258 1054
mp 8794 12259 8873
mp 12202 12238 12260
mp 12159 12200 12261
mp 12116 12157 12262
mp 12060 12114 12263
= 12037 12057
+ 696 12062
= 11992 12266
+ 12266 0
= 11993 12268
imp 2719 12269
imp 12267 12270
= 12006 8
= 12007 11
imp 4398 12273
imp 12272 12274
all 12275
+ 617 298
= 12277 8
+ 12277 20
= 12279 11
imp 340 12280
imp 12278 12281
all 12282
all 12283
spec 445 12037 527
spec 12284 567 12285
spec 12276 12057 12286
spec 12271 721 12287
= 11992 0
+ 714 5743
+ 713 5742
= 12291 12056
+ 732 5748
= 12293 12062
+ 746 5756
= 12295 12069
imp 12294 12296
imp 726 12297
+ 758 5763
= 12299 8
+ 767 5766
= 12301 770
imp 12300 12302
imp 726 12303
all 12304
+ 781 5773
= 12306 8
+ 790 5776
= 12308 382
imp 12307 12309
imp 775 12310
all 12311
all 12312
spec 815 5742 838
spec 12313 1 12314
spec 12305 12056 12315
spec 12298 0 12316
mp 726 12317 843
+ 712 5741
= 12319 12055
+ 731 5747
= 12321 12061
+ 849 5792
= 12323 12119
imp 12322 12324
imp 726 12325
+ 757 5762
= 12327 8
+ 858 5800
= 12329 770
imp 12328 12330
imp 726 12331
all 12332
+ 780 5772
= 12334 8
+ 867 5808
= 12336 382
imp 12335 12337
imp 775 12338
all 12339
all 12340
spec 884 5741 885
spec 12341 1 12342
spec 12333 12055 12343
spec 12326 8 12344
mp 726 12345 843
+ 711 1149
= 12347 7451
+ 730 1163
= 12349 7458
+ 895 5824
= 12351 12162
imp 12350 12352
imp 1059 12353
+ 756 1180
= 12355 8
+ 904 5832
= 12357 1001
imp 12356 12358
imp 1059 12359
all 12360
+ 779 1198
= 12362 8
+ 913 5840
= 12364 382
imp 12363 12365
imp 1072 12366
all 12367
all 12368
+ 923 1080
= 12370 382
imp 922 12371
imp 1072 12372
all 12373
all 12374
all 12375
spec 1095 711 1096
spec 12376 1149 12377
spec 12369 54 12378
spec 12361 7451 12379
spec 12354 20 12380
mp 1059 12381 1102
+ 941 1330
= 12383 7562
imp 5863 12384
imp 726 12385
+ 950 1338
= 12387 770
imp 5870 12388
imp 726 12389
all 12390
+ 959 1347
= 12392 382
imp 5877 12393
imp 775 12394
all 12395
all 12396
spec 976 1148 977
spec 12397 1 12398
spec 12391 5734 12399
spec 12386 101 12400
mp 726 12401 843
mp 5861 12402 5938
mp 12348 12382 12403
mp 12320 12346 12404
mp 12292 12318 12405
= 11992 1124
imp 5944 12407
imp 1122 12408
= 12006 11
imp 5948 12410
imp 1128 12411
all 12412
spec 1140 148 1141
spec 12413 714 12414
spec 12409 5743 12415
mp 1120 12416 1635
mp 5943 12417 6202
subst 12289 12290 12057 12406 12418
mp 12265 12288 12419
mp 2696 12420 2979
subst 12054 12058 12052 12264 12421
refl 12038
law 12423
subst 12053 12038 12052 12422 12424
+ 449 12049
+ 696 12426
+ 51 12427
+ 12428 5960
+ 12427 5959
= 12430 12051
+ 697 12065
+ 449 12432
+ 12433 5965
= 12434 12067
+ 51 12433
+ 12436 5968
= 12437 12071
imp 12435 12438
imp 726 12439
+ 733 9070
+ 708 12441
+ 715 12442
+ 697 12443
+ 12444 5974
= 12445 8
+ 51 12444
+ 12447 5977
= 12448 770
imp 12446 12449
imp 726 12450
all 12451
+ 759 9083
+ 727 12453
+ 708 12454
+ 715 12455
+ 12456 5984
= 12457 8
+ 51 12456
+ 12459 5987
= 12460 382
imp 12458 12461
imp 775 12462
all 12463
all 12464
+ 782 9097
+ 753 12466
+ 727 12467
+ 708 12468
+ 12469 101
= 12470 8
+ 51 12469
+ 12472 808
= 12473 382
imp 12471 12474
imp 775 12475
all 12476
all 12477
all 12478
spec 824 12427 837
spec 12479 5959 12480
spec 12465 1 12481
spec 12452 12051 12482
spec 12440 0 12483
mp 726 12484 843
+ 12426 5958
= 12486 12050
+ 12432 5964
= 12488 12066
+ 51 12432
+ 12490 6003
= 12491 12121
imp 12489 12492
imp 726 12493
+ 12443 5973
= 12495 8
+ 51 12443
+ 12497 6010
= 12498 770
imp 12496 12499
imp 726 12500
all 12501
+ 12455 5983
= 12503 8
+ 51 12455
+ 12505 6018
= 12506 382
imp 12504 12507
imp 775 12508
all 12509
all 12510
+ 12468 101
= 12512 8
+ 51 12468
+ 12514 808
= 12515 382
imp 12513 12516
imp 775 12517
all 12518
all 12519
all 12520
spec 824 12426 837
spec 12521 5958 12522
spec 12511 1 12523
spec 12502 12050 12524
spec 12494 8 12525
mp 726 12526 843
+ 12049 1957
= 12528 12049
+ 12065 1965
= 12530 12065
+ 51 12065
+ 12532 6034
= 12533 12164
imp 12531 12534
imp 1059 12535
+ 12442 1981
= 12537 8
+ 51 12442
+ 12539 6041
= 12540 1001
imp 12538 12541
imp 1059 12542
all 12543
+ 12454 1999
= 12545 8
+ 51 12454
+ 12547 6049
= 12548 382
imp 12546 12549
imp 1072 12550
all 12551
all 12552
+ 12467 101
= 12554 8
+ 51 12467
+ 12556 1080
= 12557 382
imp 12555 12558
imp 1072 12559
all 12560
all 12561
all 12562
spec 1095 12049 1096
spec 12563 1957 12564
spec 12553 54 12565
spec 12544 12049 12566
spec 12536 20 12567
mp 1059 12568 1102
+ 12048 1956
= 12570 12048
+ 12064 1964
= 12572 12064
+ 12206 2126
= 12574 12206
imp 12573 12575
imp 726 12576
+ 12441 1980
= 12578 8
+ 51 12441
+ 12580 2134
= 12581 770
imp 12579 12582
imp 726 12583
all 12584
+ 12453 1998
= 12586 8
+ 51 12453
+ 12588 2143
= 12589 382
imp 12587 12590
imp 775 12591
all 12592
all 12593
+ 12466 101
= 12595 8
+ 51 12466
+ 12597 808
= 12598 382
imp 12596 12599
imp 775 12600
all 12601
all 12602
all 12603
spec 824 12048 837
spec 12604 1956 12605
spec 12594 1 12606
spec 12585 12048 12607
spec 12577 101 12608
mp 726 12609 843
+ 12240 2170
= 12611 12240
imp 9244 12612
imp 986 12613
+ 55 9070
+ 12615 2178
= 12616 1001
imp 9250 12617
imp 986 12618
all 12619
+ 55 9083
+ 12621 2187
= 12622 382
imp 9258 12623
imp 1006 12624
all 12625
all 12626
+ 55 9097
+ 12628 808
= 12629 382
imp 9267 12630
imp 1006 12631
all 12632
all 12633
all 12634
spec 1035 8586 1048
spec 12635 1153 12636
spec 12627 54 12637
spec 12620 8586 12638
spec 12614 116 12639
mp 986 12640 1054
mp 9242 12641 9314
mp 12571 12610 12642
mp 12529 12569 12643
mp 12487 12527 12644
mp 12431 12485 12645
= 12039 12428
+ 696 12433
= 11984 12648
+ 12648 0
= 12046 12650
imp 6123 12651
imp 12649 12652
= 12004 8
+ 12004 116
= 12655 11
imp 5464 12656
imp 12654 12657
all 12658
= 12024 8
+ 12024 20
= 12661 11
imp 340 12662
imp 12660 12663
all 12664
all 12665
spec 445 12039 527
spec 12666 20 12667
spec 12659 12428 12668
spec 12653 5960 12669
= 11984 0
+ 54 11990
+ 54 11983
= 12673 0
+ 1152 705
+ 1151 704
= 12676 12427
+ 1165 744
= 12678 12433
+ 1173 749
= 12680 12436
imp 12679 12681
imp 726 12682
+ 1182 1979
= 12684 8
+ 1190 1986
= 12686 770
imp 12685 12687
imp 726 12688
all 12689
+ 1200 1997
= 12691 8
+ 1208 2004
= 12693 382
imp 12692 12694
imp 775 12695
all 12696
all 12697
spec 1229 704 1230
spec 12698 1 12699
spec 12690 12427 12700
spec 12683 0 12701
mp 726 12702 843
+ 1150 703
= 12704 12426
+ 1164 743
= 12706 12432
+ 1240 852
= 12708 12490
imp 12707 12709
imp 726 12710
+ 1181 1978
= 12712 8
+ 1248 2045
= 12714 770
imp 12713 12715
imp 726 12716
all 12717
+ 1199 1996
= 12719 8
+ 1257 2054
= 12721 382
imp 12720 12722
imp 775 12723
all 12724
all 12725
spec 1274 703 1275
spec 12726 1 12727
spec 12718 12426 12728
spec 12711 8 12729
mp 726 12730 843
+ 1149 702
= 12732 12049
+ 1163 742
= 12734 12065
+ 1285 898
= 12736 12532
imp 12735 12737
imp 726 12738
+ 1180 1977
= 12740 8
+ 1293 2089
= 12742 770
imp 12741 12743
imp 726 12744
all 12745
+ 1198 1995
= 12747 8
+ 1302 2098
= 12749 382
imp 12748 12750
imp 775 12751
all 12752
all 12753
spec 1319 702 1320
spec 12754 1 12755
spec 12746 12049 12756
spec 12739 20 12757
mp 726 12758 843
+ 1148 701
= 12760 12048
+ 1162 741
= 12762 12064
+ 1330 944
= 12764 12206
imp 12763 12765
imp 726 12766
+ 1179 1976
= 12768 8
+ 1338 2133
= 12770 770
imp 12769 12771
imp 726 12772
all 12773
+ 1197 1994
= 12775 8
+ 1347 2142
= 12777 382
imp 12776 12778
imp 775 12779
all 12780
all 12781
spec 1364 701 1365
spec 12782 1 12783
spec 12774 12048 12784
spec 12767 101 12785
mp 726 12786 843
+ 1375 992
= 12788 12240
imp 9464 12789
imp 1059 12790
+ 1383 2177
= 12792 1001
imp 9470 12793
imp 1059 12794
all 12795
+ 1392 2186
= 12797 382
imp 9477 12798
imp 1072 12799
all 12800
all 12801
spec 1407 700 1408
spec 12802 54 12803
spec 12796 8586 12804
spec 12791 116 12805
mp 1059 12806 1102
mp 9462 12807 9516
mp 12761 12787 12808
mp 12733 12759 12809
mp 12705 12731 12810
mp 12677 12703 12811
= 11990 705
= 11983 0
= 12673 1452
imp 12814 12815
imp 1451 12816
= 12003 0
+ 54 12003
= 12819 11
imp 12818 12820
imp 1456 12821
all 12822
spec 1468 11990 1469
spec 12823 1152 12824
spec 12817 705 12825
mp 1449 12826 1538
+ 2282 1152
+ 2281 1151
= 12829 704
+ 2289 1165
= 12831 744
+ 2292 1173
= 12833 749
imp 12832 12834
imp 726 12835
+ 2300 1182
= 12837 8
+ 2303 1190
= 12839 770
imp 12838 12840
imp 726 12841
all 12842
+ 2312 1200
= 12844 8
+ 2315 1208
= 12846 382
imp 12845 12847
imp 775 12848
all 12849
all 12850
+ 782 2487
+ 753 12852
+ 727 12853
+ 708 12854
+ 12855 101
= 12856 8
+ 51 12855
+ 12858 808
= 12859 382
imp 12857 12860
imp 775 12861
all 12862
all 12863
all 12864
spec 824 2281 837
spec 12865 1151 12866
spec 12851 1 12867
spec 12843 704 12868
spec 12836 0 12869
mp 726 12870 843
+ 2280 1150
= 12872 703
+ 2288 1164
= 12874 743
+ 2331 1240
= 12876 852
imp 12875 12877
imp 726 12878
+ 2299 1181
= 12880 8
+ 2338 1248
= 12882 770
imp 12881 12883
imp 726 12884
all 12885
+ 2311 1199
= 12887 8
+ 2346 1257
= 12889 382
imp 12888 12890
imp 775 12891
all 12892
all 12893
+ 12854 101
= 12895 8
+ 51 12854
+ 12897 808
= 12898 382
imp 12896 12899
imp 775 12900
all 12901
all 12902
all 12903
spec 824 2280 837
spec 12904 1150 12905
spec 12894 1 12906
spec 12886 703 12907
spec 12879 8 12908
mp 726 12909 843
+ 2279 1149
= 12911 702
+ 2287 1163
= 12913 742
+ 2362 1285
= 12915 898
imp 12914 12916
imp 726 12917
+ 2298 1180
= 12919 8
+ 2369 1293
= 12921 770
imp 12920 12922
imp 726 12923
all 12924
+ 2310 1198
= 12926 8
+ 2377 1302
= 12928 382
imp 12927 12929
imp 775 12930
all 12931
all 12932
+ 12853 101
= 12934 8
+ 51 12853
+ 12936 808
= 12937 382
imp 12935 12938
imp 775 12939
all 12940
all 12941
all 12942
spec 824 2279 837
spec 12943 1149 12944
spec 12933 1 12945
spec 12925 702 12946
spec 12918 20 12947
mp 726 12948 843
+ 2278 1148
= 12950 701
+ 2286 1162
= 12952 741
+ 2393 1330
= 12954 944
imp 12953 12955
imp 726 12956
+ 2297 1179
= 12958 8
+ 2400 1338
= 12960 770
imp 12959 12961
imp 726 12962
all 12963
+ 2309 1197
= 12965 8
+ 2408 1347
= 12967 382
imp 12966 12968
imp 775 12969
all 12970
all 12971
+ 12852 101
= 12973 8
+ 51 12852
+ 12975 808
= 12976 382
imp 12974 12977
imp 775 12978
all 12979
all 12980
all 12981
spec 824 2278 837
spec 12982 1148 12983
spec 12972 1 12984
spec 12964 701 12985
spec 12957 101 12986
mp 726 12987 843
+ 2420 1375
= 12989 992
imp 3278 12990
imp 986 12991
+ 2425 1383
= 12993 1001
imp 3284 12994
imp 986 12995
all 12996
+ 2431 1392
= 12998 382
imp 3291 12999
imp 1006 13000
all 13001
all 13002
+ 55 2487
+ 13004 808
= 13005 382
imp 2649 13006
imp 1006 13007
all 13008
all 13009
all 13010
spec 1035 716 1048
spec 13011 709 13012
spec 13003 54 13013
spec 12997 700 13014
spec 12992 116 13015
mp 986 13016 1054
mp 3276 13017 3321
mp 12951 12988 13018
mp 12912 12949 13019
mp 12873 12910 13020
mp 12830 12871 13021
+ 696 2289
= 631 13023
+ 13023 0
= 11983 13025
imp 1474 13026
imp 13024 13027
= 651 8
= 12003 11
imp 1474 13030
imp 13029 13031
all 13032
= 672 8
+ 672 20
= 13035 11
imp 340 13036
imp 13034 13037
all 13038
all 13039
spec 445 638 527
spec 13040 54 13041
spec 13033 2282 13042
spec 13028 1152 13043
mp 2448 13044 2982
mp 1449 13045 1538
subst 12814 12828 705 13022 13046
mp 12813 12827 13047
subst 12674 12675 12428 12812 13048
spec 447 11990 527
subst 12671 12672 12428 13049 13050
mp 12647 12670 13051
mp 6122 13052 6198
subst 12047 12429 12052 12646 13053
subst 12047 12052 12038 12425 13054
mp 12044 12045 13055
intro 13056
mp 12002 12042 13057
+ 11992 0
= 13059 631
imp 13060 83
all 13061
imp 13062 83
+ 12006 0
= 13064 651
imp 13065 83
all 13066
imp 13067 83
+ 651 8
= 12012 13069
imp 13070 83
all 13071
imp 13072 83
imp 5564 13073
imp 13068 13074
+ 12277 0
= 13076 672
imp 13077 83
all 13078
imp 13079 83
+ 12279 0
+ 672 8
= 13081 13082
imp 13083 83
all 13084
imp 13085 83
imp 97 13086
imp 13080 13087
all 13088
+ 3061 609
+ 13090 0
= 13091 101
imp 13092 83
all 13093
imp 13094 83
+ 13090 20
+ 13096 0
= 13097 124
imp 13098 83
all 13099
imp 13100 83
imp 97 13101
imp 13095 13102
all 13103
all 13104
spec 133 12037 527
spec 13105 638 13106
spec 13089 567 13107
spec 13075 54 13108
= 13064 3041
imp 13110 83
all 13111
imp 13112 83
imp 5661 13113
imp 3040 13114
spec 3060 148 3078
spec 13115 116 13116
mp 3036 13117 527
mp 322 13118 527
mp 13063 13109 13119
mp 585 13120 527
mp 11998 13058 13121
mp 11989 11991 13122
intro 13123
mp 8521 8522 13124
mp 578 527 13125
mp 3831 11982 13126
intro 13127
imp 11388 83
imp 599 83
= 10 456
imp 13131 83
all 13132
imp 13133 83
imp 13130 13134
spec 293 116 527
spec 13135 20 13136
mp 13129 13137 527
mp 322 13128 13138
mp 580 527 13139
intro 13140
dne 13141
mp 11388 527 13142
intro 13143
gen 13144
mp 572 527 13145
intro 13146
dne 13147
mp 516 527 13148
intro 13149
gen 13150
mp 546 527 13151
intro 13152
dne 13153
intro 13154
mp 561 13155 9778
intro 13156
mp 556 13157 9786
intro 13158
mp 547 13159 9794
intro 13160
mp 541 13161 9802
intro 13162
mp 564 13163 10335
intro 13164
mp 550 13165 10335
intro 13166
mp 565 13167 10347
intro 13168
mp 552 13169 10355
intro 13170
mp 551 13171 10365
intro 13172
mp 533 13173 10373
mp 110 11384 13174
intro 13175
= 21 21
imp 532 13177
+ 542 439
= 13179 439
imp 13180 83
all 13181
imp 13182 83
imp 13183 83
imp 502 13184
imp 13185 83
imp 537 13186
imp 13187 83
imp 13178 13188
imp 13189 83
imp 10341 83
= 490 1
= 8 439
imp 13192 13193
= 149 567
imp 13195 83
all 13196
imp 13197 83
imp 572 83
imp 13199 83
imp 13198 13200
imp 13201 83
imp 9831 13202
imp 13203 83
imp 13194 13204
imp 13205 83
= 0 439
imp 13192 13207
+ 568 8
= 13209 459
imp 13210 83
all 13211
imp 13212 83
imp 13213 83
imp 9819 13214
imp 13215 83
imp 9831 13216
imp 13217 83
imp 13208 13218
imp 13219 83
imp 13220 93
imp 13206 13221
= 567 1
= 8 459
imp 13223 13224
= 196 574
imp 13226 83
all 13227
imp 13228 83
= 149 574
imp 13230 83
all 13231
imp 13232 83
* 574 0
+ 13234 20
= 13235 3832
imp 13236 83
all 13237
imp 13238 83
imp 13239 83
imp 13233 13240
imp 13241 83
imp 13229 13242
imp 13243 83
imp 13225 13244
imp 13245 83
= 0 459
imp 13223 13247
= 10 574
imp 13249 83
all 13250
imp 13251 83
+ 13234 8
= 13253 3832
imp 13254 83
all 13255
imp 13256 83
imp 13257 83
imp 13252 13258
imp 13259 83
imp 13229 13260
imp 13261 83
imp 13248 13262
imp 13263 83
imp 13264 93
imp 13246 13265
all 13266
= 8 3832
imp 245 13268
= 408 457
imp 13270 83
all 13271
imp 13272 83
imp 13273 83
imp 407 13274
imp 13275 83
imp 251 13276
imp 13277 83
imp 13269 13278
imp 13279 83
= 0 3832
imp 245 13281
= 355 457
imp 13283 83
all 13284
imp 13285 83
imp 13286 83
imp 230 13287
imp 13288 83
imp 251 13289
imp 13290 83
imp 13282 13291
imp 13292 83
imp 13293 93
imp 13280 13294
all 13295
all 13296
spec 424 21 527
spec 13297 531 13298
spec 13267 0 13299
spec 13222 21 13300
mp 13191 13301 527
refl 21
law 13303
intro 13304
mp 13178 527 13305
mp 502 527 527
* 531 1
+ 13308 21
= 13309 21
spec 13181 1 527
* 490 1
+ 13312 439
= 13313 0
+ 8 20
+ 0 101
= 102 13316
spec 18 20 527
spec 13317 8 13318
subst 13207 21 13315 13319 13304
+ 1 13315
spec 6 13315 527
+ 1 21
+ 1 439
= 13324 5
refl 13323
law 13326
subst 13325 21 13315 13319 13327
+ 0 439
= 13313 13329
= 13312 0
* 1078 1
mul0 1078
law 13333
* 0 1
= 13312 13335
+ 0 116
= 117 13337
spec 18 101 527
spec 13338 54 13339
refl 13308
law 13341
subst 13336 531 1078 13340 13342
subst 13331 13332 1 13334 13343
refl 13309
law 13345
subst 13330 13308 1 13344 13346
subst 13314 13323 13321 13328 13347
subst 13314 13321 13315 13322 13348
subst 13314 13315 21 13320 13349
mp 13310 13311 13350
intro 13351
mp 13183 13307 13352
intro 13353
intro 13354
mp 13187 13306 13355
intro 13356
mp 13190 13302 13357
intro 13358
mp 504 13176 13359
intro 13360
imp 532 1521
+ 542 54
= 13363 54
imp 13364 83
all 13365
imp 13366 83
imp 13367 83
imp 494 13368
imp 13369 83
imp 537 13370
imp 13371 83
imp 13362 13372
imp 13373 83
imp 10359 83
= 20 54
imp 13192 13376
+ 568 101
= 13378 54
imp 13379 83
all 13380
imp 13381 83
imp 13382 83
imp 5656 13383
imp 13384 83
imp 9831 13385
imp 13386 83
imp 13377 13387
imp 13388 83
= 0 54
imp 13192 13390
= 13209 54
imp 13392 83
all 13393
imp 13394 83
imp 13395 83
imp 9819 13396
imp 13397 83
imp 9831 13398
imp 13399 83
imp 13391 13400
imp 13401 83
imp 13402 340
imp 13389 13403
imp 13223 495
= 13235 54
imp 13406 83
all 13407
imp 13408 83
imp 13409 83
imp 13233 13410
imp 13411 83
imp 13229 13412
imp 13413 83
imp 13405 13414
imp 13415 83
imp 13223 13390
= 13253 54
imp 13418 83
all 13419
imp 13420 83
imp 13421 83
imp 13252 13422
imp 13423 83
imp 13229 13424
imp 13425 83
imp 13417 13426
imp 13427 83
imp 13428 93
imp 13416 13429
all 13430
imp 245 495
= 408 54
imp 13433 83
all 13434
imp 13435 83
imp 13436 83
imp 407 13437
imp 13438 83
imp 251 13439
imp 13440 83
imp 13432 13441
imp 13442 83
imp 245 13390
= 355 54
imp 13445 83
all 13446
imp 13447 83
imp 13448 83
imp 230 13449
imp 13450 83
imp 251 13451
imp 13452 83
imp 13444 13453
imp 13454 83
imp 13455 93
imp 13443 13456
all 13457
all 13458
spec 424 54 527
spec 13459 531 13460
spec 13431 8 13461
spec 13404 54 13462
mp 13375 13463 527
intro 1532
mp 13362 527 13465
mp 494 527 527
+ 13308 54
= 13468 54
spec 13365 1 527
+ 13312 54
= 13471 0
= 13471 9511
refl 13468
law 13474
subst 13473 13308 1 13344 13475
subst 13472 1058 54 1102 13476
mp 13469 13470 13477
intro 13478
mp 13367 13467 13479
intro 13480
intro 13481
mp 13371 13466 13482
intro 13483
mp 13374 13464 13484
intro 13485
mp 496 13361 13486
intro 13487
= 11 459
imp 13489 83
all 13490
imp 13491 83
imp 13220 13492
imp 246 13247
= 382 3832
imp 13495 83
all 13496
imp 13497 83
imp 13498 83
imp 291 13499
imp 13500 83
imp 278 13501
imp 13502 83
imp 13494 13503
imp 13504 83
= 11 3832
imp 13506 83
all 13507
imp 13508 83
imp 13505 13509
all 13510
spec 400 21 527
spec 13511 531 13512
spec 13493 0 13513
mp 13191 13514 527
mp 487 13488 13515
intro 13516
imp 13402 3822
imp 246 13390
= 382 54
imp 13520 83
all 13521
imp 13522 83
imp 13523 83
imp 291 13524
imp 13525 83
imp 278 13526
imp 13527 83
imp 13519 13528
imp 13529 83
imp 13530 3822
all 13531
spec 400 54 527
spec 13532 531 13533
spec 13518 8 13534
mp 13375 13535 527
mp 483 13517 13536
intro 13537
intro 13538
intro 13539
intro 13540
gen 13541
gen 13542
gen 13543
gen 13544
intro 13545
imp 184 83
spec 293 0 527
spec 292 8 13548
mp 13547 13549 527
mp 166 527 13550
intro 13551
dne 13552
intro 13553
gen 13554
gen 13555
mp 479 13546 13556
intro 13557
* 616 8
+ 13559 297
* 456 8
+ 13561 116
+ 13560 13562
= 13563 0
* 457 0
+ 13565 459
* 3887 8
+ 13567 3832
= 13568 0
+ 70 459
+ 137 3832
+ 137 0
= 13571 13572
refl 13570
law 13574
subst 13573 459 8 527 13575
+ 64 3832
= 13568 13577
refl 13566
law 13579
subst 13578 457 20 527 13580
subst 13569 13570 382 13576 13581
* 0 297
* 0 456
+ 101 116
+ 13584 13585
+ 13583 13586
= 0 13568
+ 13583 13584
+ 13589 13585
* 8 456
* 8 616
+ 13591 13592
+ 13593 0
+ 13592 0
+ 13591 13595
= 13594 13596
* 20 616
+ 13598 8
+ 13599 0
+ 13598 11
= 13600 13601
all 13602
spec 26 13583 527
spec 13603 13584 13604
spec 13597 13585 13605
+ 13589 459
+ 13593 3832
= 13608 13594
+ 0 297
= 591 13610
spec 18 116 527
spec 13611 101 13612
refl 13607
law 13614
subst 13609 459 13585 13613 13615
+ 0 3832
= 13568 13617
= 13567 0
+ 297 456
* 13620 0
+ 456 616
* 13622 8
= 13623 0
+ 463 461
+ 13561 13559
= 13626 0
+ 13583 461
+ 13591 13559
+ 13591 0
= 13629 13630
* 616 0
* 0 616
= 13632 13633
spec 66 456 527
spec 13634 0 13635
refl 13628
law 13637
subst 13631 461 13584 13636 13638
+ 0 13559
= 13626 13640
= 461 13584
spec 66 297 527
spec 13642 0 13643
refl 13625
law 13645
subst 13641 463 13583 13644 13646
subst 13627 13628 13589 13639 13647
* 13622 0
+ 461 13632
= 13649 13650
* 11299 0
+ 13632 59
= 13652 13653
all 13654
spec 80 297 527
spec 13655 456 13656
spec 13651 0 13657
subst 13624 13625 13589 13648 13658
= 13567 64
+ 0 616
= 5583 13661
spec 18 456 527
spec 13662 297 13663
refl 13565
law 13665
subst 13660 457 13620 13664 13666
subst 13619 13621 13589 13659 13667
subst 13618 13565 13589 13668 13580
subst 13569 13607 13590 13616 13669
subst 13569 13590 13587 13606 13670
subst 13588 13566 13587 13671 13580
+ 13584 116
+ 13583 101
+ 13673 13674
+ 13592 297
+ 13591 116
+ 13676 13677
= 13678 0
+ 13583 13585
+ 13584 13680
+ 13592 13630
= 13682 13596
* 20 670
+ 13684 11
+ 13684 0
+ 8 13686
= 13685 13687
all 13688
spec 37 13584 527
spec 13689 13583 13690
spec 13683 13585 13691
+ 116 13674
+ 13584 13693
+ 297 13677
+ 13592 13695
= 13696 13595
= 13695 0
+ 13583 459
+ 13591 3832
= 13700 13630
refl 13699
law 13702
subst 13701 459 13585 13613 13703
+ 297 13630
+ 13591 591
= 13705 13706
+ 456 11
+ 8 586
= 13708 13709
all 13710
spec 37 116 527
spec 13711 13583 13712
spec 13707 101 13713
subst 13698 13699 13680 13704 13714
refl 13694
law 13716
subst 13697 13693 13680 13715 13717
+ 13676 0
+ 13592 591
= 13719 13720
+ 13684 8
+ 13722 0
= 13723 13685
all 13724
spec 26 13584 527
spec 13725 116 13726
spec 13721 13674 13727
subst 13679 13694 13681 13718 13728
subst 13679 13681 13587 13692 13729
+ 13673 464
+ 13676 13562
= 13732 13719
= 13562 13337
refl 464
law 13735
subst 13734 463 13583 13644 13736
refl 13731
law 13738
subst 13733 464 13674 13737 13739
+ 0 13562
= 13563 13741
= 13560 13610
refl 462
law 13744
subst 13743 461 13584 13636 13745
refl 465
law 13747
subst 13742 462 13673 13746 13748
subst 13564 13731 13675 13740 13749
subst 13564 13675 13587 13730 13750
subst 13564 13587 13566 13672 13751
subst 13564 13566 382 13582 13752
intro 13753
intro 13754
gen 13755
gen 13756
gen 13757
gen 13758
gen 13759
gen 13760
gen 13761
mp 475 13558 13762
intro 13763
+ 697 8
= 0 13765
= 13765 0
spec 6 0 527
= 13765 16
refl 450
law 13770
subst 13769 449 1 1603 13771
subst 13767 5 0 13768 13772
subst 13766 450 0 13773 13771
subst 340 0 450 13774 527
intro 13775
gen 13776
gen 13777
gen 13778
mp 455 13764 13779
intro 13780
= 9 0
spec 18 0 527
spec 17 54 13783
+ 8 54
= 0 13785
= 13785 0
s 2
+ 8 1
s 13789
= 13790 173
add0 0
law 13792
refl 13788
law 13794
subst 13791 2 0 13793 13795
addS 0 1
law 13797
subst 13787 13788 173 13796 13798
refl 9511
law 13800
subst 13786 9511 173 13799 13801
subst 13782 9511 196 13784 13802
gen 13803
mp 448 13781 13804
intro 13805
+ 20 101
= 13807 28
refl 13315
law 13809
subst 13808 20 0 527 13810
= 459 13316
refl 439
law 13813
subst 13812 101 8 527 13814
subst 6908 13315 11 13811 13815
intro 13816
intro 13817
gen 13818
gen 13819
gen 13820
gen 13821
mp 446 13806 13822
intro 13823
mp 430 527 527
intro 13825
intro 13826
mp 433 527 13827
intro 13828
dne 13829
mp 429 13830 527
intro 13831
intro 13832
gen 13833
gen 13834
gen 13835
mp 438 13824 13836
intro 13837
imp 245 83
= 318 116
imp 13840 83
all 13841
imp 13842 83
imp 13843 410
imp 13844 83
= 149 116
imp 13846 83
all 13847
imp 13848 83
* 116 0
+ 13850 20
= 13851 297
imp 13852 83
all 13853
imp 13854 83
imp 13855 83
imp 13849 13856
imp 13857 83
= 101 20
imp 322 13853
imp 13860 83
imp 13859 83
imp 93 13862
= 296 297
imp 13864 83
all 13865
imp 13866 83
+ 333 101
= 13868 297
imp 13869 83
imp 13867 13870
imp 13871 83
* 297 20
+ 13873 116
= 13874 456
imp 13875 83
imp 3091 13876
imp 13877 83
* 297 8
+ 13879 0
= 13880 456
imp 13881 83
imp 13134 13882
imp 13883 83
imp 5464 83
imp 40 13885
imp 13886 83
imp 13884 13887
imp 13878 13888
= 610 616
imp 13890 83
all 13891
imp 13892 83
* 456 101
+ 13894 297
= 13895 616
imp 13896 83
imp 13893 13897
imp 13898 83
= 10 616
imp 13900 83
all 13901
imp 13902 83
+ 13561 0
= 13904 616
imp 13905 83
imp 13903 13906
imp 13907 83
imp 604 83
imp 339 13909
imp 13910 83
imp 13908 13911
imp 13899 13912
all 13913
= 318 670
imp 13915 83
all 13916
imp 13917 83
* 616 116
+ 13919 20
= 13920 670
imp 13921 83
imp 13918 13922
imp 13923 83
= 10 670
imp 13925 83
all 13926
imp 13927 83
+ 13559 0
= 13929 670
imp 13930 83
imp 13928 13931
imp 13932 83
imp 10768 341
imp 13934 83
imp 13933 13935
imp 13924 13936
all 13937
all 13938
= 318 798
imp 13940 83
all 13941
imp 13942 83
* 670 101
+ 13944 20
= 13945 798
imp 13946 83
imp 13943 13947
imp 13948 83
= 10 798
imp 13950 83
all 13951
imp 13952 83
* 670 8
+ 13954 0
= 13955 798
imp 13956 83
imp 13953 13957
imp 13958 83
imp 13959 343
imp 13949 13960
all 13961
all 13962
all 13963
v n10
= 324 13965
imp 13966 83
imp 322 13967
imp 13968 83
= 334 13965
imp 13970 83
imp 332 13971
imp 13972 83
imp 13973 343
imp 13969 13974
all 13975
all 13976
all 13977
all 13978
spec 350 297 527
spec 13979 116 13980
spec 13964 8 13981
spec 13939 101 13982
spec 13914 0 13983
spec 13889 20 13984
mp 13872 13985 527
mp 13861 13986 527
mp 13859 527 527
intro 13988
intro 13989
mp 13863 13987 13990
intro 13991
dne 13992
intro 13993
mp 322 527 527
mp 13852 13995 527
intro 13996
mp 13861 13994 13997
mp 13859 527 13998
intro 13999
gen 14000
mp 13854 527 14001
intro 14002
dne 14003
intro 14004
mp 13855 527 527
intro 14006
intro 14007
mp 13857 527 14008
intro 14009
dne 14010
mp 13855 14005 14011
intro 14012
mp 13849 527 527
intro 14014
intro 14015
mp 13857 527 14016
intro 14017
dne 14018
mp 13849 14013 14019
intro 14020
= 101 1
= 8 116
imp 14022 14023
imp 7301 13858
imp 14025 83
imp 14024 14026
mp 14025 527 527
intro 14028
intro 14029
mp 14027 527 14030
intro 14031
dne 14032
= 1 101
imp 14034 83
= 5 116
imp 14036 83
all 14037
imp 14038 83
imp 2252 83
imp 14040 200
imp 91 14041
spec 190 1 527
spec 14042 101 14043
spec 91 101 527
mp 14039 14044 14045
subst 171 1 101 527 3019
mp 14022 527 14047
intro 14048
mp 14035 14046 14049
mp 7301 14033 14050
mp 13858 14021 14051
intro 14052
mp 13843 527 527
mp 409 14054 527
intro 14055
mp 13845 14053 14056
mp 40 527 14057
intro 14058
gen 14059
mp 411 527 14060
intro 14061
dne 14062
intro 14063
mp 412 527 527
intro 14065
intro 14066
mp 414 527 14067
intro 14068
dne 14069
mp 412 14064 14070
intro 14071
mp 407 527 527
intro 14073
intro 14074
mp 414 527 14075
intro 14076
dne 14077
mp 407 14072 14078
intro 14079
mp 416 527 527
intro 14081
intro 14082
mp 418 527 14083
intro 14084
dne 14085
= 1 20
imp 14087 83
= 5 101
imp 14089 83
all 14090
imp 14091 83
spec 14042 20 14043
spec 91 20 527
mp 14092 14093 14094
subst 171 1 20 527 3019
mp 245 527 14096
intro 14097
mp 14088 14095 14098
mp 251 14086 14099
mp 415 14080 14100
mp 93 527 14101
intro 14102
= 0 8
mp 353 527 527
intro 14105
intro 14106
mp 365 527 14107
intro 14108
dne 14109
mp 245 14110 527
refl 0
law 14112
subst 14104 0 101 14111 14113
mp 403 527 527
intro 14115
intro 14116
mp 418 527 14117
intro 14118
dne 14119
mp 245 14120 527
subst 340 101 0 14114 14121
mp 93 527 14122
intro 14123
mp 13839 14103 14124
intro 14125
dne 14126
intro 14127
intro 14128
gen 14129
gen 14130
gen 14131
gen 14132
mp 425 13838 14133
intro 14134
imp 245 171
= 13572 116
imp 14137 83
imp 255 14138
imp 14139 83
imp 14140 83
all 14141
imp 14142 83
imp 251 14143
imp 14144 83
imp 14136 14145
imp 14146 83
imp 14147 83
all 14148
= 231 297
imp 14150 83
imp 230 14151
imp 14152 83
imp 14153 83
all 14154
imp 14155 83
imp 278 14156
imp 14157 83
imp 274 14158
imp 14159 83
imp 14160 83
all 14161
imp 14162 83
spec 286 20 527
spec 14163 8 14164
+ 8 70
= 14166 101
spec 519 70 527
+ 20 137
= 14169 0
imp 14022 246
= 136 297
imp 14172 83
imp 332 14173
imp 14174 83
imp 14175 83
all 14176
imp 14177 83
imp 7301 14178
imp 14179 83
imp 14171 14180
imp 14181 83
imp 14022 7347
+ 13850 8
= 14184 297
imp 14185 83
all 14186
imp 14187 83
imp 14188 83
imp 255 14189
imp 14190 83
imp 7301 14191
imp 14192 83
imp 14183 14193
imp 14194 83
imp 14195 14137
imp 14182 14196
= 116 1
imp 14198 246
+ 13873 0
= 14200 456
imp 14201 83
imp 13134 14202
imp 14203 83
imp 14204 83
all 14205
imp 14206 83
imp 7305 14207
imp 14208 83
imp 14199 14209
imp 14210 83
= 0 297
imp 14198 14212
+ 463 8
= 14214 456
imp 14215 83
all 14216
imp 14217 83
imp 14218 83
imp 332 14219
imp 14220 83
imp 7305 14221
imp 14222 83
imp 14213 14223
imp 14224 83
imp 14225 335
imp 14211 14226
all 14227
= 257 616
imp 14229 83
imp 255 14230
imp 14231 83
imp 14232 83
all 14233
imp 14234 83
imp 251 14235
imp 14236 83
imp 247 14237
imp 14238 83
= 0 456
imp 245 14240
= 355 616
imp 14242 83
all 14243
imp 14244 83
imp 14245 83
imp 230 14246
imp 14247 83
imp 251 14248
imp 14249 83
imp 14241 14250
imp 14251 83
= 231 456
imp 14252 14253
imp 14239 14254
all 14255
all 14256
spec 378 101 527
spec 14257 20 14258
spec 14228 0 14259
spec 14197 8 14260
mp 14147 14261 527
mp 419 14262 527
* 0 20
+ 14264 8
+ 137 20
= 0 14266
= 14266 45
* 0 101
= 354 14269
spec 66 20 527
spec 14270 0 14271
refl 382
law 14273
subst 14268 70 14264 14272 14274
subst 14267 382 14265 14275 14274
+ 8 14264
= 28 45
spec 18 8 527
spec 14278 14264 14279
= 14169 28
refl 14166
law 14282
subst 14281 70 14264 14272 14283
subst 14170 14277 14265 14280 14284
subst 14170 14265 382 14276 14285
subst 14170 382 101 14263 14286
mp 14167 14168 14287
intro 14288
mp 521 527 14289
intro 14290
gen 14291
mp 14149 14165 14292
intro 14293
dne 14294
intro 14295
gen 14296
gen 14297
gen 14298
mp 401 14135 14299
intro 14300
imp 14022 245
+ 323 0
= 14303 297
imp 14304 83
imp 332 14305
imp 14306 83
imp 14307 83
all 14308
imp 14309 83
imp 7301 14310
imp 14311 83
imp 14302 14312
imp 14313 83
imp 14195 261
imp 14314 14315
imp 7301 14316
imp 14225 338
imp 14211 14318
imp 7305 14319
all 14320
imp 14253 83
imp 230 14322
imp 14323 83
imp 14252 14324
imp 14239 14325
imp 251 14326
all 14327
all 14328
spec 372 101 527
spec 14329 20 14330
spec 14321 8 14331
spec 14317 0 14332
mp 251 14333 14099
mp 268 14334 527
mp 366 14335 527
mp 232 527 527
intro 14337
intro 14338
mp 234 14336 14339
intro 14340
dne 14341
mp 232 527 14342
intro 14343
+ 256 8
= 14345 0
= 14345 16
= 256 0
= 256 14264
refl 69
law 14350
subst 14349 20 1 527 14351
subst 14348 696 1 1614 14352
refl 231
law 14354
subst 14347 69 1 14353 14355
subst 14346 5 0 13768 14356
subst 14346 0 101 14111 14357
mp 232 527 14358
intro 14359
mp 13839 14344 14360
intro 14361
dne 14362
intro 14363
intro 14364
gen 14365
gen 14366
gen 14367
gen 14368
mp 379 14301 14369
intro 14370
mp 265 527 527
intro 14372
intro 14373
mp 267 527 14374
intro 14375
dne 14376
mp 251 14377 527
= 14345 116
imp 14379 83
imp 13849 14380
imp 14381 83
* 297 116
+ 14383 0
= 14384 456
imp 14385 83
imp 13134 14386
imp 14387 83
= 8 20
imp 14389 83
imp 6123 14390
= 149 297
imp 14392 83
all 14393
imp 14394 83
+ 323 8
= 14396 297
imp 14397 83
imp 14395 14398
imp 14399 83
= 318 456
imp 14401 83
all 14402
imp 14403 83
+ 14383 20
= 14405 456
imp 14406 83
imp 14404 14407
imp 14408 83
imp 13884 13935
imp 14409 14410
= 296 616
imp 14412 83
all 14413
imp 14414 83
* 456 297
+ 14416 101
= 14417 616
imp 14418 83
imp 14415 14419
imp 14420 83
imp 6123 83
imp 4397 14422
imp 14423 83
imp 13908 14424
imp 14421 14425
all 14426
* 616 456
+ 14428 20
= 14429 670
imp 14430 83
imp 13918 14431
imp 14432 83
imp 4403 341
imp 14434 83
imp 13933 14435
imp 14433 14436
all 14437
all 14438
spec 13964 101 13981
spec 14439 8 14440
spec 14427 0 14441
spec 14411 20 14442
mp 14400 14443 527
mp 13861 14444 527
mp 14389 527 527
intro 14446
intro 14447
mp 14391 14445 14448
intro 14449
dne 14450
subst 14388 8 20 14451 527
intro 14452
mp 13861 14453 13997
mp 328 527 14454
intro 14455
gen 14456
mp 13854 527 14457
intro 14458
dne 14459
intro 14460
mp 13855 14461 14011
intro 14462
mp 13849 14463 14019
intro 14464
mp 7301 14033 527
mp 13858 14465 14466
intro 14467
mp 258 527 527
intro 14469
intro 14470
mp 260 527 14471
intro 14472
dne 14473
mp 258 14468 14474
intro 14475
mp 255 527 527
intro 14477
intro 14478
mp 260 527 14479
intro 14480
dne 14481
mp 255 14476 14482
intro 14483
mp 261 14484 527
mp 14382 527 14485
intro 14486
gen 14487
mp 263 14378 14488
intro 14489
dne 14490
intro 14491
intro 14492
intro 14493
gen 14494
gen 14495
gen 14496
gen 14497
mp 373 14371 14498
intro 14499
= 297 173
imp 14501 83
all 14502
spec 201 116 527
= 196 208
imp 14505 83
all 14506
imp 14507 83
= 196 295
imp 14509 83
all 14510
imp 14511 83
imp 5661 200
imp 14512 14513
spec 9836 148 9837
spec 14514 116 14515
imp 91 206
spec 155 1 527
spec 14517 20 14518
mp 14092 14519 14094
mp 14508 14516 14520
intro 13995
intro 14522
mp 327 527 14523
intro 14524
dne 14525
mp 322 14521 14526
mp 7305 14504 14527
= 116 20
imp 339 83
imp 14529 14530
imp 14531 83
= 296 9
imp 14533 83
all 14534
imp 14535 83
* 173 116
+ 14537 101
= 14538 456
imp 14539 83
imp 14536 14540
imp 14541 83
* 173 20
+ 14543 8
= 14544 456
imp 14545 83
imp 153 14546
imp 14547 83
spec 606 20 607
= 318 148
imp 14550 83
all 14551
imp 14552 83
* 9 101
+ 14554 20
= 14555 616
+ 58 116
= 14557 616
imp 14558 5666
imp 14556 14559
imp 14553 14560
= 296 208
imp 14562 83
all 14563
imp 14564 83
* 148 8
+ 14566 101
= 14567 670
* 148 0
+ 14569 297
= 14570 670
imp 14571 184
imp 14568 14572
imp 14565 14573
all 14574
= 3032 295
imp 14576 83
all 14577
imp 14578 83
* 208 8
+ 14580 116
= 14581 798
+ 213 20
= 14583 798
imp 14584 184
imp 14582 14585
imp 14579 14586
all 14587
all 14588
= 304 13965
= 307 13965
imp 14591 184
imp 14590 14592
imp 302 14593
all 14594
all 14595
all 14596
v n11
= 304 14598
= 307 14598
imp 14600 184
imp 14599 14601
imp 302 14602
all 14603
all 14604
all 14605
all 14606
spec 316 456 527
spec 14607 0 14608
spec 14597 8 14609
spec 14589 101 14610
spec 14575 20 14611
spec 14561 116 14612
mp 153 14613 527
mp 14545 14614 527
mp 14539 14615 527
mp 11388 14549 14616
= 3032 148
imp 14618 83
all 14619
imp 14620 83
* 9 297
+ 14622 116
= 14623 616
+ 58 20
= 14625 616
imp 14626 603
imp 14624 14627
imp 14621 14628
= 610 208
imp 14630 83
all 14631
imp 14632 83
+ 14566 297
= 14634 670
+ 14569 101
= 14636 670
imp 14637 184
imp 14635 14638
imp 14633 14639
all 14640
= 618 295
imp 14642 83
all 14643
imp 14644 83
+ 14580 456
= 14646 798
imp 14647 14585
imp 14645 14648
all 14649
all 14650
spec 14597 101 14609
spec 14651 8 14652
spec 14641 116 14653
spec 14629 20 14654
mp 14536 14655 527
mp 14539 14656 527
mp 14545 14657 527
mp 11283 14617 14658
mp 14529 527 14659
+ 14537 8
= 14538 14661
= 13337 45
imp 14663 14529
= 13610 16
imp 14665 4397
all 14666
spec 49 101 527
spec 14667 8 14668
spec 14664 14537 14669
= 14623 0
= 14555 14625
refl 116
law 14673
subst 14212 116 20 14659 14674
refl 14544
law 14676
subst 14672 20 116 14675 14677
= 0 14555
subst 14679 14544 456 527 14677
subst 1852 14544 14661 14678 14680
subst 14671 456 14661 14681 527
mp 14662 14670 14682
mp 339 14660 14683
intro 14684
intro 14685
mp 14545 527 527
intro 14687
intro 14688
mp 14547 527 14689
intro 14690
dne 14691
mp 14545 14686 14692
intro 14693
mp 153 527 527
intro 14695
intro 14696
mp 14547 527 14697
intro 14698
dne 14699
mp 153 14694 14700
intro 14701
= 318 8
imp 14703 83
all 14704
imp 14705 83
+ 14269 20
= 14707 616
imp 14708 83
imp 14706 14709
imp 14710 83
subst 14711 297 173 527 527
mp 14548 14702 14712
intro 14713
mp 14539 527 527
intro 14715
intro 14716
mp 14541 527 14717
intro 14718
dne 14719
mp 14539 14714 14720
intro 14721
mp 14536 527 527
intro 14723
intro 14724
mp 14541 527 14725
intro 14726
dne 14727
mp 14536 14722 14728
intro 14729
= 3032 8
imp 14731 83
all 14732
imp 14733 83
+ 13583 116
= 14735 616
imp 14736 83
imp 14734 14737
imp 14738 83
subst 14739 297 173 527 527
mp 14542 14730 14740
mp 14532 527 14741
intro 14742
gen 14743
mp 14503 14528 14744
intro 14745
dne 14746
intro 14747
intro 14748
gen 14749
gen 14750
gen 14751
gen 14752
gen 14753
gen 14754
mp 351 14500 14755
intro 14756
* 298 20
+ 14758 116
s 14759
+ 14760 0
= 14761 14759
imp 14762 83
all 14763
imp 14764 83
spec 161 304 527
* 298 8
+ 14767 101
+ 14768 0
= 14769 14759
imp 14770 83
all 14771
imp 14772 83
= 14761 14768
imp 14774 83
all 14775
imp 14776 83
* 609 101
+ 14778 297
s 14779
+ 14780 0
* 609 20
+ 14782 116
= 14781 14783
imp 14784 83
all 14785
imp 14786 83
+ 14783 0
= 14788 8
imp 14789 83
all 14790
imp 14791 83
= 14781 8
imp 14793 83
all 14794
imp 14795 83
imp 14792 14796
imp 14787 14797
* 617 116
+ 14799 456
s 14800
+ 14801 0
= 14802 20
imp 14803 83
all 14804
imp 14805 83
= 14802 8
imp 14807 83
all 14808
imp 14809 83
imp 97 14810
imp 14806 14811
all 14812
s 304
spec 114 14814 527
spec 14813 307 14815
spec 14798 304 14816
+ 14758 298
+ 14818 0
= 14819 14768
imp 14820 83
all 14821
imp 14822 83
= 14761 14818
imp 14824 83
all 14825
imp 14826 83
+ 14778 609
= 14781 14828
imp 14829 83
all 14830
imp 14831 83
+ 14828 0
= 14833 8
imp 14834 83
all 14835
imp 14836 83
imp 14837 14796
imp 14832 14838
+ 303 295
spec 14813 14840 14815
spec 14839 307 14841
+ 14758 295
+ 14843 0
= 14844 14818
imp 14845 83
all 14846
imp 14847 83
= 14761 14843
imp 14849 83
all 14850
imp 14851 83
+ 14778 298
= 14781 14853
imp 14854 83
all 14855
imp 14856 83
+ 14853 0
= 14858 8
imp 14859 83
all 14860
imp 14861 83
imp 14862 14796
imp 14857 14863
+ 303 208
spec 14813 14865 14815
spec 14864 14840 14866
= 14814 14865
= 14760 0
imp 14869 14796
spec 99 14814 527
spec 14870 14865 14871
= 0 14843
addS 303 101
law 14874
refl 14865
law 14876
subst 14873 14865 14814 14875 14877
mp 14868 14872 14878
mp 14852 14867 14879
+ 14758 0
= 14881 14758
imp 14882 83
all 14883
imp 14884 83
+ 14778 0
= 14886 14778
imp 14887 83
all 14888
imp 14889 83
+ 14778 8
= 14858 14891
imp 14892 83
all 14893
imp 14894 83
imp 14734 14895
imp 14890 14896
+ 14799 0
= 14898 14799
imp 14899 83
all 14900
imp 14901 83
+ 14799 20
+ 14903 0
+ 14799 8
= 14904 14905
imp 14906 83
all 14907
imp 14908 83
imp 97 14909
imp 14902 14910
all 14911
* 3061 297
+ 14913 0
= 14914 101
imp 14915 83
all 14916
imp 14917 83
+ 14913 20
+ 14919 0
= 14920 124
imp 14921 83
all 14922
imp 14923 83
imp 97 14924
imp 14918 14925
all 14926
all 14927
spec 133 303 527
spec 14928 303 14929
spec 14912 208 14930
spec 14897 295 14931
spec 86 303 527
mp 14885 14932 14933
mp 302 14934 527
mp 14848 14880 14935
mp 14827 14842 14936
+ 14767 0
= 14938 14768
imp 14939 83
all 14940
imp 14941 83
= 14819 14767
imp 14943 83
all 14944
imp 14945 83
= 14833 14782
imp 14947 83
all 14948
imp 14949 83
+ 14782 0
= 14951 8
imp 14952 83
all 14953
imp 14954 83
imp 14955 14837
imp 14950 14956
+ 14799 617
+ 14958 0
= 14959 20
imp 14960 83
all 14961
imp 14962 83
= 14959 8
imp 14964 83
all 14965
imp 14966 83
imp 97 14967
imp 14963 14968
all 14969
spec 114 14840 527
spec 14970 306 14971
spec 14957 307 14972
* 298 148
+ 14974 0
= 14975 14767
imp 14976 83
all 14977
imp 14978 83
= 14819 14974
imp 14980 83
all 14981
imp 14982 83
* 609 208
= 14833 14984
imp 14985 83
all 14986
imp 14987 83
+ 14984 0
= 14989 8
imp 14990 83
all 14991
imp 14992 83
imp 14993 14837
imp 14988 14994
* 295 9
spec 14970 14996 14971
spec 14995 306 14997
= 14840 14996
= 14818 0
imp 15000 14837
spec 99 14840 527
spec 15001 14996 15002
= 0 14974
mulS 295 8
law 15005
refl 14996
law 15007
subst 15004 14996 14840 15006 15008
mp 14999 15003 15009
mp 14983 14998 15010
= 3032 298
imp 15012 83
all 15013
imp 15014 83
= 610 609
imp 15016 83
all 15017
imp 15018 83
* 609 8
= 14989 15020
imp 15021 83
all 15022
imp 15023 83
imp 14706 15024
imp 15019 15025
= 618 617
imp 15027 83
all 15028
imp 15029 83
* 617 20
+ 15031 0
* 617 8
= 15032 15033
imp 15034 83
all 15035
imp 15036 83
imp 97 15037
imp 15030 15038
all 15039
* 3061 20
+ 15041 0
= 15042 137
imp 15043 83
all 15044
imp 15045 83
imp 97 15046
imp 3066 15047
all 15048
all 15049
spec 146 295 527
spec 15050 295 15051
spec 15040 9 15052
spec 15026 0 15053
spec 86 295 527
mp 15015 15054 15055
mp 166 15056 527
mp 14979 15011 15057
mp 14946 14973 15058
= 307 307
spec 14940 20 527
refl 307
law 15062
mp 15060 15061 15063
intro 15064
mp 14942 15059 15065
mp 14823 14937 15066
mp 14777 14817 15067
= 307 304
= 14768 0
imp 15070 14792
spec 99 307 527
spec 15071 304 15072
= 0 14759
refl 304
law 15075
subst 15074 304 297 527 15076
subst 15070 297 304 15077 527
mp 15069 15073 15078
mp 14773 15068 15079
mp 14765 14766 15080
intro 15081
mp 166 15082 13550
intro 15083
dne 15084
intro 15085
intro 15086
intro 15087
gen 15088
gen 15089
gen 15090
gen 15091
gen 15092
gen 15093
mp 317 14757 15094
intro 15095
imp 14104 83
spec 190 0 527
spec 189 8 15098
imp 110 83
imp 15100 397
spec 186 8 527
spec 15101 0 15102
mp 180 15103 527
mp 184 15099 15104
imp 340 110
spec 99 8 527
spec 15106 0 15107
subst 14104 0 8 527 14113
mp 93 15108 15109
mp 97 527 15110
intro 15111
mp 15097 15105 15112
intro 15113
gen 15114
gen 15115
mp 294 15096 15116
intro 15117
= 231 116
imp 15119 83
imp 230 15120
imp 15121 83
imp 15122 83
all 15123
imp 15124 83
imp 15125 83
all 15126
imp 15127 83
imp 200 15128
spec 243 8 527
spec 15129 0 15130
spec 14042 0 14043
spec 91 0 527
mp 91 15132 15133
subst 171 1 0 527 3019
mp 171 527 15135
intro 15136
mp 14040 15134 15137
mp 200 15131 15138
imp 14149 83
imp 14022 171
imp 338 83
all 15142
imp 15143 83
imp 7301 15144
imp 15145 83
imp 15141 15146
imp 15147 83
imp 15148 83
all 15149
imp 15150 83
spec 15149 8 527
imp 261 14314
imp 338 14211
all 15154
imp 14324 14239
all 15156
all 15157
spec 272 101 527
spec 15158 20 15159
spec 15155 8 15160
spec 15153 0 15161
mp 235 15162 527
mp 268 15152 15163
intro 15164
mp 15151 527 15165
intro 15166
gen 15167
mp 237 527 15168
intro 15169
dne 15170
mp 15140 527 15171
intro 15172
gen 15173
mp 240 15139 15174
intro 15175
dne 15176
mp 285 527 15177
intro 15178
imp 171 3013
* 8 1
+ 15181 0
= 15182 20
imp 15183 83
imp 291 15184
imp 15185 83
imp 15186 83
all 15187
imp 15188 83
imp 200 15189
imp 15190 83
imp 15180 15191
imp 15192 83
spec 283 1 527
intro 3019
mp 15180 527 15195
imp 200 14040
spec 169 1 527
spec 15197 0 15198
mp 200 15199 527
subst 14104 0 1 527 14113
mp 2252 15200 15201
intro 15202
dne 15203
intro 15204
mp 15190 15196 15205
intro 15206
mp 15193 15194 15207
intro 15208
mp 285 527 15209
intro 15210
mp 172 15179 15211
intro 15212
dne 15213
gen 15214
gen 15215
mp 287 15118 15216
intro 15217
spec 15197 20 15198
= 196 148
imp 15220 83
all 15221
imp 15222 83
imp 166 200
imp 15223 15224
spec 9836 173 9837
spec 15225 20 15226
spec 14517 0 14518
mp 91 15228 15133
mp 206 15227 15229
mp 230 527 527
intro 15231
intro 15232
mp 234 527 15233
intro 15234
dne 15235
mp 230 15230 15236
mp 251 15219 15237
subst 352 20 1 527 7358
mp 14087 15238 15239
intro 15240
dne 15241
intro 15242
mp 247 527 15243
spec 262 0 527
mp 235 15245 527
intro 15246
intro 15247
mp 265 15244 15248
intro 15249
intro 15250
gen 15251
gen 15252
gen 15253
gen 15254
mp 273 15218 15255
intro 15256
spec 201 0 527
mp 200 15258 527
imp 14143 83
all 15260
imp 15261 83
imp 14156 83
all 15263
imp 15264 83
refl 8
law 15266
subst 380 8 173 527 15267
= 10 148
imp 15269 83
all 15270
imp 15271 83
+ 14569 8
= 15273 116
imp 15274 83
all 15275
imp 15276 83
imp 15277 83
imp 15272 15278
imp 15279 83
imp 15280 83
all 15281
spec 225 0 527
spec 224 20 15283
= 10 295
imp 15285 83
all 15286
imp 15287 83
+ 14580 0
= 15289 297
imp 15290 83
imp 15288 15291
imp 15292 83
imp 15293 83
all 15294
imp 15295 83
imp 15296 83
all 15297
imp 15298 83
= 10 298
imp 15300 83
all 15301
imp 15302 83
+ 303 0
= 15304 456
imp 15305 83
imp 15303 15306
imp 15307 83
imp 15308 83
all 15309
imp 15310 83
imp 15311 83
all 15312
imp 15313 83
spec 15312 0 527
= 149 208
imp 15316 83
all 15317
imp 15318 83
imp 15319 15275
imp 15320 83
spec 15294 8 527
mp 15319 527 527
mp 15274 15323 527
intro 15324
mp 15321 15322 15325
intro 15326
mp 15296 15315 15327
intro 15328
mp 15314 527 15329
intro 15330
gen 15331
mp 15276 527 15332
intro 15333
dne 15334
intro 15335
mp 15277 527 527
intro 15337
intro 15338
mp 15279 527 15339
intro 15340
dne 15341
mp 15277 15336 15342
intro 15343
mp 15272 527 527
intro 15345
intro 15346
mp 15279 527 15347
intro 15348
dne 15349
mp 15272 15344 15350
intro 15351
mp 15280 15352 527
mp 15299 527 15353
intro 15354
gen 15355
mp 15282 15284 15356
intro 15357
dne 15358
subst 15265 173 8 15268 15359
mp 15262 527 15360
intro 15361
gen 15362
mp 176 15259 15363
intro 15364
dne 15365
intro 15366
gen 15367
gen 15368
mp 244 15257 15369
intro 15370
= 214 148
imp 15372 83
all 15373
imp 15374 83
imp 15375 83
imp 212 15376
imp 15377 83
imp 15378 83
all 15379
imp 15380 83
imp 224 15381
all 15382
= 15273 1
imp 15384 83
all 15385
imp 15386 83
imp 15387 83
imp 15272 15388
imp 15389 83
imp 15390 83
all 15391
imp 15392 83
ind 224
+ 58 1
= 15395 1
imp 15396 83
all 15397
imp 15398 83
imp 15399 83
imp 206 15400
imp 15401 83
spec 15391 1 527
spec 206 0 527
mp 206 527 15404
* 173 1
+ 15406 1
= 15407 1
spec 15397 1 527
* 9 1
+ 15410 1
= 15411 0
mul0 173
law 15413
add0 15406
law 15415
subst 15412 15406 1 15414 15416
mp 15408 15409 15417
intro 15418
mp 15399 15405 15419
intro 15420
mp 15402 15403 15421
intro 15422
mp 15393 15394 15423
+ 306 8
= 15425 208
imp 15426 83
all 15427
imp 15428 83
imp 15429 83
imp 15288 15430
imp 15431 83
imp 15432 83
all 15433
imp 15434 83
mp 218 527 527
intro 15436
intro 15437
mp 220 527 15438
intro 15439
dne 15440
* 298 0
+ 15442 8
= 15443 295
imp 15444 83
all 15445
imp 15446 83
imp 15447 83
imp 15303 15448
imp 15449 83
imp 15450 83
all 15451
imp 15452 83
= 9 208
imp 15454 83
s 148
+ 15456 0
= 15457 295
imp 15458 83
all 15459
imp 15460 83
+ 306 148
= 15462 208
imp 15463 83
all 15464
imp 15465 83
imp 15466 83
imp 15461 15467
imp 15468 83
spec 15451 9 527
= 149 295
imp 15471 83
all 15472
imp 15473 83
= 148 0
imp 15475 83
s 208
+ 15477 0
= 15478 8
imp 15479 83
all 15480
imp 15481 83
imp 15476 15482
imp 14706 15483
spec 190 9 527
spec 15484 208 15485
mp 15474 15486 527
mp 15455 15487 527
mp 15461 527 15488
+ 213 9
= 15490 148
spec 15464 0 527
+ 303 148
= 15493 0
s 214
+ 303 20
s 15496
= 15497 173
refl 15495
law 15499
subst 15498 214 20 527 15500
addS 213 8
law 15502
subst 15494 15495 148 15501 15503
mp 15491 15492 15504
intro 15505
mp 15466 15489 15506
intro 15507
mp 15469 15470 15508
intro 15509
mp 15453 527 15510
intro 15511
+ 306 1
= 15513 208
imp 15514 83
all 15515
imp 15516 83
imp 15517 83
imp 14512 15518
imp 15519 83
spec 15451 1 527
spec 206 101 527
mp 14512 527 15522
* 208 173
+ 15524 1
= 15525 148
spec 15515 173 527
+ 14996 1
= 15528 0
+ 213 208
= 14840 0
+ 64 0
+ 64 148
= 15532 15533
= 0 295
= 0 148
refl 9
law 15537
subst 15536 9 208 527 15538
refl 208
law 15540
subst 15535 208 9 15539 15541
+ 58 9
refl 15543
law 15544
subst 15534 9 208 15542 15545
subst 15531 15490 148 15504 15546
mulS 208 0
law 15548
add0 15524
law 15550
subst 15529 15524 15530 15549 15551
subst 15529 15530 148 15547 15552
mp 15526 15527 15553
intro 15554
mp 15517 15523 15555
intro 15556
mp 15520 15521 15557
intro 15558
mp 15453 527 15559
intro 15560
mp 15455 15512 15561
intro 15562
dne 15563
mp 15453 527 15564
intro 15565
gen 15566
mp 217 15441 15567
intro 15568
dne 15569
intro 15570
mp 212 527 527
intro 15572
intro 15573
mp 220 527 15574
intro 15575
dne 15576
mp 212 15571 15577
mp 15435 527 15578
intro 15579
gen 15580
mp 223 527 15581
intro 15582
dne 15583
intro 15584
gen 15585
mp 15383 15424 15586
gen 15587
mp 226 15371 15588
intro 15589
gen 15229
mp 207 15590 15591
intro 15592
spec 178 0 527
mp 172 15594 15203
intro 15595
gen 15596
mp 202 15593 15597
intro 15598
= 149 20
imp 15600 83
all 15601
imp 15602 83
spec 161 8 527
= 318 20
imp 15605 83
all 15606
imp 15607 83
imp 97 14706
imp 15608 15609
= 296 20
imp 15611 83
all 15612
imp 15613 83
imp 97 5661
imp 15614 15615
all 15616
spec 114 9 527
spec 15617 0 15618
spec 15610 8 15619
imp 341 14706
imp 110 15621
spec 190 8 527
spec 15622 0 15623
mp 97 15624 527
mp 167 15625 527
mp 166 15620 15626
mp 184 15627 527
mp 15603 15604 15628
intro 15629
dne 15630
intro 15631
intro 15632
gen 15633
gen 15634
mp 195 15599 15635
intro 15636
mp 172 15594 527
= 296 101
imp 15639 83
all 15640
imp 15641 83
spec 15640 0 527
+ 295 8
= 15644 0
= 0 122
refl 124
law 15647
subst 15646 124 20 527 15648
subst 352 20 124 15649 7358
= 15644 117
+ 54 13316
+ 101 173
+ 116 9
= 0 15654
= 15654 0
+ 101 196
+ 116 3766
= 15658 0
+ 54 102
+ 116 8
+ 54 15661
= 15662 196
spec 13338 0 13339
refl 15660
law 15665
subst 15663 102 13316 15664 15666
+ 116 196
+ 54 117
= 15668 15669
+ 297 11
+ 8 591
= 15671 15672
all 15673
spec 37 101 527
spec 15674 54 15675
spec 15670 0 15676
subst 15659 15660 15652 15667 15677
= 15654 117
refl 15653
law 15680
subst 15679 173 196 13803 15681
subst 15656 15657 15652 15678 15682
subst 15655 15653 15652 15683 15681
+ 1078 0
+ 1146 8
= 15686 0
+ 1146 0
= 15688 15669
+ 3766 0
+ 54 11
= 15690 15691
all 15692
spec 26 54 527
spec 15693 101 15694
spec 15689 0 15695
subst 15687 15660 15652 15667 15696
= 15644 16
s 4429
s 1561
= 15700 173
refl 15699
law 15702
subst 15701 4429 101 4431 15703
addS 101 1
law 15705
subst 9848 15699 208 15704 15706
subst 9847 531 208 15707 10073
subst 5948 531 1078 13340 15708
refl 318
law 15710
subst 15698 208 1078 15709 15711
subst 15645 15685 15652 15697 15712
subst 15645 15652 15653 15684 15713
subst 15651 173 8 15268 15714
subst 15645 124 20 15650 15715
mp 15605 15643 15716
intro 15717
mp 15642 527 15718
intro 15719
gen 15720
mp 176 15638 15721
intro 15722
dne 15723
mp 15608 527 15724
intro 15725
= 101 102
= 0 4429
refl 6148
law 15729
subst 15728 6148 20 6150 15730
subst 15727 1 0 15201 15731
subst 6123 28 8 527 15732
mp 40 527 15733
intro 15734
dne 15735
mp 15608 527 15736
intro 15737
mp 172 15726 15738
intro 15739
dne 15740
mp 15608 527 15741
intro 15742
gen 15743
mp 96 527 15744
intro 15745
dne 15746
intro 15747
intro 15748
gen 15749
gen 15750
mp 191 15637 15751
intro 15752
= 11 148
imp 15754 83
all 15755
imp 15756 83
imp 476 15757
all 15758
imp 186 15759
all 15760
imp 91 83
= 11 1
imp 15763 83
all 15764
imp 15765 83
imp 15762 15766
all 15767
ind 186
mp 91 527 15133
intro 15770
dne 15771
intro 15772
gen 15773
mp 15768 15769 15774
= 28 208
imp 15776 83
all 15777
imp 15778 83
= 11 295
imp 15780 83
all 15781
imp 15782 83
spec 155 0 527
spec 154 20 15784
imp 8048 83
imp 15786 5666
spec 15787 0 527
imp 8048 14536
spec 155 20 527
spec 15789 0 15790
mp 110 15791 527
subst 5661 173 8 15268 15792
mp 15608 527 15793
intro 15794
mp 15100 15788 15795
mp 397 15785 15796
subst 15783 173 8 15268 15797
mp 15779 527 15798
intro 15799
gen 15800
mp 176 15638 15801
intro 15802
dne 15803
mp 15757 527 15804
intro 15805
= 11 208
imp 15807 83
all 15808
imp 15809 83
spec 91 9 527
subst 15810 1 0 15201 15811
mp 15757 527 15812
intro 15813
mp 172 15806 15814
intro 15815
dne 15816
intro 15817
gen 15818
intro 15819
gen 15820
mp 15761 15775 15821
mp 187 15753 15822
intro 15823
= 173 1
imp 15825 83
= 9 173
imp 15827 83
all 15828
imp 15829 83
imp 15826 15830
imp 178 15831
all 15832
imp 3013 83
= 1 173
imp 15835 83
all 15836
imp 15837 83
imp 15834 15838
ind 178
mp 3013 527 3019
intro 15841
dne 15842
intro 15843
mp 15839 15840 15844
= 173 173
spec 15828 0 527
refl 173
law 15848
mp 15846 15847 15849
intro 15850
intro 15851
intro 15852
gen 15853
mp 15833 15845 15854
mp 179 15824 15855
intro 15856
mp 166 15620 527
spec 99 0 527
spec 98 8 15859
subst 380 8 0 527 15267
mp 14104 15860 15861
mp 184 15858 15862
mp 15603 15604 15863
intro 15864
intro 15865
gen 15866
gen 15867
mp 170 15857 15868
intro 15869
nz 0
law 15871
+ 8 173
= 15873 13789
+ 0 9
= 15875 2
= 9 1
imp 15876 15877
+ 0 148
= 15879 16
= 148 8
imp 15880 15881
all 15882
spec 49 173 527
spec 15883 1 15884
spec 15878 8 15885
+ 20 9
= 15887 0
+ 148 8
= 15889 0
= 0 6148
add0 8
law 15892
refl 13789
law 15894
subst 15891 13789 8 15893 15895
subst 15890 8 13789 15896 527
+ 54 16
= 0 15889
+ 1463 8
= 15900 0
+ 54 21
= 15902 196
spec 14278 0 14279
refl 15691
law 15905
subst 15903 11 16 15904 15906
+ 54 28
= 7322 15908
spec 15693 8 15694
spec 15909 0 15910
subst 15901 15691 15898 15907 15911
= 15889 16
spec 14278 54 14279
= 0 505
s 6148
= 15916 173
refl 13790
law 15918
subst 15917 13789 8 15893 15919
addS 8 1
law 15921
subst 506 13790 9 15920 15922
refl 13785
law 15924
subst 15915 13785 9 15923 15925
subst 15475 13785 3766 15914 15926
refl 10
law 15928
subst 15913 9 3766 15927 15929
subst 15890 15690 15898 15912 15930
subst 15899 10 15898 15931 15929
+ 8 196
+ 20 3766
= 15934 0
+ 20 196
= 15936 15908
+ 101 11
+ 8 102
= 15938 15939
all 15940
spec 37 8 527
spec 15941 54 15942
spec 15937 0 15943
subst 15935 15691 15898 15907 15944
= 15887 28
refl 15873
law 15947
subst 15946 173 196 13803 15948
subst 15888 15933 15898 15945 15949
subst 15888 15898 10 15932 15950
subst 15888 10 13789 15897 15951
mp 15874 15886 15952
mp 15825 15872 15953
mp 83 527 15954
intro 15955
gen 15956
mp 159 527 15957
intro 15958
dne 15959
intro 15960
gen 15961
mp 162 15870 15962
intro 15963
spec 14551 0 527
+ 208 8
= 15966 173
= 0 124
refl 28
law 15969
subst 15968 28 8 527 15970
subst 380 8 28 15971 15267
= 15966 0
+ 54 45
s 28
s 124
= 0 15976
= 15976 0
+ 45 54
+ 8 101
+ 15980 54
= 15981 0
+ 0 1463
= 15933 15691
spec 37 0 527
spec 36 54 15985
spec 15984 20 15986
+ 0 505
+ 8 531
= 15989 11
spec 13317 54 13318
refl 15988
law 15992
subst 15990 505 1463 15991 15993
+ 15980 0
= 15995 15939
spec 26 0 527
spec 25 20 15997
spec 15996 54 15998
subst 15982 15988 15983 15994 15999
subst 15982 15983 15974 15987 16000
s 45
= 0 15981
+ 45 1
s 16004
+ 15980 1
s 16006
= 16007 173
add0 45
law 16009
refl 16005
law 16011
subst 16008 16004 45 16010 16012
addS 45 1
law 16014
subst 15982 16005 16002 16013 16015
refl 15979
law 16017
subst 16003 15979 16002 16016 16018
= 15976 173
spec 13317 0 13318
refl 15975
law 16022
subst 16020 28 45 16021 16023
subst 15978 16002 15979 16019 16024
subst 15978 15979 15974 16001 16025
subst 15977 15975 15974 16026 16023
+ 1078 8
= 16028 0
+ 54 124
= 16030 196
refl 15908
law 16032
subst 16031 28 45 16021 16033
= 15685 15660
spec 15693 20 15694
spec 16035 0 16036
subst 16029 15908 15974 16034 16037
= 15966 16
= 0 531
= 15699 173
refl 15916
law 16042
subst 16041 6148 20 6150 16043
addS 20 1
law 16045
subst 10579 15916 148 16044 16046
refl 505
law 16048
subst 16040 505 148 16047 16049
subst 5944 505 1463 15991 16050
refl 149
law 16052
subst 16039 148 1463 16051 16053
subst 15973 7322 15974 16038 16054
subst 15973 15974 15975 16027 16055
subst 15967 28 8 15972 16056
mp 150 15965 16057
intro 16058
mp 14553 527 16059
intro 16060
gen 16061
mp 96 527 16062
intro 16063
dne 16064
intro 16065
gen 16066
gen 16067
mp 156 15964 16068
intro 16069
* 297 101
+ 16071 0
= 16072 135
imp 16073 83
all 16074
imp 16075 83
* 456 116
+ 16077 0
= 16078 16071
imp 16079 83
all 16080
imp 16081 83
* 8 101
+ 16083 13850
+ 16071 16084
= 16085 135
spec 16080 16084 527
* 20 116
+ 16088 64
+ 16077 16089
= 16090 14269
= 0 4404
refl 7311
law 16093
subst 16092 7311 116 527 16094
subst 14212 116 7311 16095 14674
* 4404 8
+ 16088 16097
+ 16077 16098
* 4404 0
= 16099 16100
= 0 15661
refl 102
law 16103
subst 16102 102 20 527 16104
subst 352 20 102 16105 7358
= 16099 0
* 101 297
+ 16083 16108
+ 13583 16109
+ 64 16110
* 7311 102
* 4404 15661
= 0 16113
= 16113 0
+ 8 297
* 16116 13316
+ 20 456
+ 8 116
* 16118 16119
= 16120 0
+ 64 16083
+ 13583 16108
+ 16122 16123
* 8 20
+ 16125 16088
* 116 456
+ 13591 16127
+ 16126 16128
= 16129 0
+ 16083 16123
+ 64 16131
+ 16088 16128
+ 16125 16133
+ 16125 0
= 16134 16135
+ 16088 13630
+ 16088 0
+ 13591 16138
= 16137 16139
+ 16108 11
+ 16108 0
+ 8 16142
= 16141 16143
all 16144
spec 37 16083 527
spec 16145 13583 16146
spec 16140 16108 16147
refl 16132
law 16149
subst 16136 16131 16110 16148 16150
+ 16126 0
+ 16125 16138
= 16152 16153
* 20 101
+ 16155 8
+ 16156 0
+ 16155 11
= 16157 16158
all 16159
spec 26 64 527
spec 16160 16083 16161
spec 16154 16123 16162
subst 16130 16132 16111 16151 16163
* 8 13316
* 297 13316
+ 16165 16166
* 20 16119
* 456 16119
+ 16168 16169
= 16170 0
+ 16122 16166
+ 16126 16169
= 16173 16152
= 16169 0
+ 463 16071
+ 13561 16077
= 16177 0
+ 13583 16071
+ 13591 16077
= 16180 13630
spec 13642 101 13643
refl 16179
law 16183
subst 16181 16071 16108 16182 16184
+ 0 16077
= 16177 16186
refl 16176
law 16188
subst 16187 463 13583 13644 16189
subst 16178 16179 16123 16185 16190
* 456 11
+ 13561 461
= 16192 16193
* 616 11
+ 13559 13632
= 16195 16196
all 16197
spec 74 297 527
spec 16198 0 16199
spec 16194 101 16200
subst 16175 16176 16123 16191 16201
refl 16172
law 16203
subst 16174 16166 16123 16202 16204
+ 0 16169
= 16170 16206
= 16168 0
+ 59 16083
+ 69 16088
+ 0 16088
= 16210 16211
= 70 14264
spec 66 8 527
spec 16213 0 16214
refl 16209
law 16216
subst 16212 59 64 16215 16217
* 101 11
+ 137 354
= 16219 16220
all 16221
spec 74 8 527
spec 16222 0 16223
spec 72 101 16224
subst 16208 16209 16122 16218 16225
refl 16167
law 16227
subst 16207 16165 16122 16226 16228
subst 16171 16172 16124 16205 16229
* 16118 0
+ 70 461
= 16231 16232
* 124 0
+ 354 59
= 16234 16235
all 16236
spec 80 8 527
spec 16237 297 16238
spec 16233 13316 16239
subst 16121 16167 16124 16230 16240
subst 16121 16124 16111 16164 16241
* 16116 102
* 16118 15661
= 16244 16231
refl 16243
law 16246
subst 16245 102 13316 15664 16247
* 0 15661
= 16113 16249
+ 0 456
= 586 16251
spec 18 297 527
spec 16252 8 16253
refl 16112
law 16255
subst 16250 7311 16116 16254 16256
subst 16115 16243 16117 16248 16257
subst 16115 16117 16111 16242 16258
subst 16114 16112 16111 16259 16256
+ 13583 16083
+ 64 16261
+ 16108 16262
+ 13591 16088
+ 16125 16264
+ 16127 16265
= 16266 0
+ 16108 16261
+ 64 16268
+ 16127 16264
+ 16125 16270
= 16271 16135
= 16270 0
+ 16108 16083
+ 13583 16274
+ 16127 16088
+ 13591 16276
= 16277 13630
+ 16127 0
+ 0 16127
= 16279 16280
spec 18 16108 527
spec 16281 16083 16282
refl 16275
law 16284
subst 16278 16274 16109 16283 16285
+ 16127 13630
+ 13591 16279
= 16287 16288
* 297 616
+ 16290 11
+ 16290 0
+ 8 16292
= 16291 16293
all 16294
spec 37 16108 527
spec 16295 13583 16296
spec 16289 16083 16297
subst 16273 16275 16110 16286 16298
refl 16269
law 16300
subst 16272 16268 16110 16299 16301
+ 16127 16135
+ 16125 16279
= 16303 16304
spec 16295 64 16296
spec 16305 16261 16306
subst 16267 16269 16111 16302 16307
* 7311 0
+ 16083 16309
+ 16108 16310
+ 16127 16098
= 16312 16279
= 16098 0
+ 64 13583
+ 16083 16315
+ 16125 13591
+ 16088 16317
= 16318 0
+ 16083 13583
+ 64 16320
+ 16088 13591
+ 16125 16322
= 16323 16135
= 16138 16211
spec 18 16083 527
spec 16325 13583 16326
refl 16321
law 16328
subst 16324 16320 16261 16327 16329
+ 16088 16135
= 16331 16153
spec 16145 64 16146
spec 16332 13583 16333
subst 16319 16321 16262 16330 16334
= 16098 16138
= 16097 0
* 16116 0
* 16118 8
= 16339 0
+ 59 463
+ 69 13561
= 16342 0
+ 64 463
+ 16125 13561
= 16345 16135
refl 16344
law 16347
subst 16346 463 13583 13644 16348
+ 0 13561
= 16342 16350
refl 16341
law 16352
subst 16351 59 64 16215 16353
subst 16343 16344 16315 16349 16354
spec 16233 0 16239
subst 16340 16341 16315 16355 16356
= 16097 64
refl 16309
law 16359
subst 16358 7311 16116 16254 16360
subst 16337 16338 16315 16357 16361
refl 16310
law 16363
subst 16336 16309 16315 16362 16364
subst 16314 16316 16262 16335 16365
refl 16311
law 16367
subst 16313 16310 16262 16366 16368
+ 0 16098
= 16099 16370
+ 16071 16310
refl 16372
law 16373
subst 16371 16071 16108 16182 16374
subst 16107 16311 16263 16369 16375
subst 16107 16263 16111 16308 16376
subst 16107 16111 16112 16260 16377
subst 16101 102 20 16106 16378
subst 16091 7311 116 16096 16379
mp 16086 16087 16380
intro 16381
mp 16082 527 16382
intro 16383
gen 16384
mp 105 527 16385
intro 16386
dne 16387
mp 16076 527 16388
intro 16389
gen 16390
mp 120 527 16391
intro 16392
dne 16393
intro 16394
intro 16395
gen 16396
gen 16397
gen 16398
gen 16399
mp 147 16070 16400
intro 16401
+ 11389 0
= 16403 122
imp 16404 83
all 16405
imp 16406 83
+ 11407 0
= 16408 11389
imp 16409 83
all 16410
imp 16411 83
+ 11389 11
= 16413 122
spec 16410 11 527
+ 11407 21
= 16416 13316
= 16416 5575
= 16416 0
+ 101 297
+ 8 16420
+ 0 16421
+ 7311 102
+ 4404 15661
= 0 16424
= 16424 0
+ 16116 13316
+ 16118 16119
= 16428 0
+ 0 16420
+ 8 16430
spec 15941 0 15942
spec 35 16420 16432
+ 297 13316
+ 8 16434
+ 456 16119
+ 20 16436
= 16437 28
= 16436 0
+ 0 11389
+ 8 11407
= 16441 11
spec 16252 101 16253
refl 16440
law 16444
subst 16442 11389 16420 16443 16445
+ 616 11
+ 8 5583
= 16447 16448
all 16449
spec 37 297 527
spec 16450 0 16451
spec 13710 101 16452
subst 16439 16440 16430 16446 16453
refl 16435
law 16455
subst 16438 16434 16430 16454 16456
+ 16118 0
+ 20 586
= 16458 16459
+ 124 0
= 16461 15938
all 16462
spec 26 8 527
spec 16463 297 16464
spec 16460 13316 16465
subst 16429 16435 16431 16457 16466
subst 16429 16431 16422 16433 16467
+ 16116 102
+ 16118 15661
= 16470 16458
refl 16469
law 16472
subst 16471 102 13316 15664 16473
+ 0 15661
= 16424 16475
refl 16423
law 16477
subst 16476 7311 16116 16254 16478
subst 16426 16469 16427 16474 16479
subst 16426 16427 16422 16468 16480
subst 16425 16423 16422 16481 16478
+ 16420 16
+ 116 456
+ 16484 13315
= 16485 0
+ 0 16116
+ 101 16487
+ 8 16118
+ 116 16489
= 16490 0
+ 101 16116
+ 0 16492
+ 116 16118
+ 8 16494
= 16495 11
+ 116 28
+ 20 117
= 16497 16498
spec 15674 8 15675
spec 16499 297 16500
refl 16493
law 16502
subst 16496 16492 16421 16501 16503
+ 116 11
+ 8 117
= 16505 16506
spec 15674 0 15675
spec 16507 16116 16508
subst 16491 16493 16422 16504 16509
+ 297 16
+ 101 16511
+ 456 13315
+ 116 16513
= 16514 117
= 16513 0
+ 0 7311
+ 8 4404
= 16518 11
refl 16517
law 16520
subst 16519 7311 16116 16254 16521
spec 13710 8 16452
subst 16516 16517 16487 16522 16523
refl 16512
law 16525
subst 16515 16511 16487 16524 16526
+ 16484 0
+ 116 586
= 16528 16529
+ 7311 0
= 16531 15671
all 16532
spec 26 101 527
spec 16533 297 16534
spec 16530 16 16535
subst 16486 16512 16488 16527 16536
subst 16486 16488 16422 16510 16537
+ 16420 11
+ 16484 21
= 16540 16528
refl 16539
law 16542
subst 16541 11 16 15904 16543
+ 0 21
= 16416 16545
refl 16413
law 16547
subst 16546 11389 16420 16443 16548
subst 16419 16539 16483 16544 16549
subst 16419 16483 16422 16538 16550
subst 16419 16422 16423 16482 16551
subst 16418 102 20 16106 16552
subst 16417 7311 116 16096 16553
mp 16414 16415 16554
intro 16555
mp 16412 527 16556
intro 16557
gen 16558
mp 105 527 16559
intro 16560
dne 16561
mp 16407 527 16562
intro 16563
gen 16564
mp 120 527 16565
intro 16566
dne 16567
intro 16568
intro 16569
gen 16570
gen 16571
gen 16572
gen 16573
mp 134 16402 16574
intro 16575
= 16505 20
spec 11386 11 527
+ 297 21
= 16579 0
= 16579 16
= 0 10773
refl 15661
law 16583
subst 16582 15661 101 527 16584
subst 7347 101 15661 16585 7349
+ 0 16119
+ 15661 0
+ 10773 8
= 0 16589
= 16589 0
+ 16119 0
+ 20 297
+ 16593 8
= 16594 0
+ 8 13337
spec 35 116 16432
+ 20 7311
= 16598 28
spec 13611 0 13612
refl 16506
law 16601
subst 16599 117 13337 16600 16602
+ 16593 0
+ 20 591
= 16604 16605
spec 16463 116 16464
spec 16606 0 16607
subst 16595 16506 16596 16603 16608
subst 16595 16596 16587 16597 16609
= 16589 16
spec 13611 8 13612
refl 16588
law 16613
subst 16611 15661 16119 16612 16614
subst 16591 16592 16587 16610 16615
subst 16590 16588 16587 16616 16614
+ 116 16
+ 297 13315
= 16619 0
+ 8 10773
= 16621 11
refl 16475
law 16623
subst 16622 15661 16119 16612 16624
spec 13711 0 13712
spec 15673 8 16626
subst 16620 16475 16587 16625 16627
= 16579 591
refl 16505
law 16630
subst 16629 11 16 15904 16631
subst 16580 16618 16587 16628 16632
subst 16580 16587 16588 16617 16633
subst 16581 15661 101 16586 16634
subst 16580 102 20 16106 16635
mp 16577 16578 16636
intro 16637
mp 11388 527 16638
intro 16639
gen 16640
mp 105 527 16641
intro 16642
dne 16643
mp 516 527 16644
intro 16645
gen 16646
mp 105 527 16647
intro 16648
dne 16649
intro 16650
intro 16651
gen 16652
gen 16653
gen 16654
mp 115 16576 16655
intro 16656
= 13789 0
spec 95 1 527
= 6148 0
subst 16660 8 0 527 15893
mp 16658 16659 16661
intro 16662
intro 16663
gen 16664
gen 16665
mp 100 16657 16666
intro 16667
spec 89 0 527
mp 6 16669 13768
intro 16670
gen 16671
mp 92 16668 16672
intro 16673
spec 84 1 527
mp 3 16675 13793
intro 16676
gen 16677
mp 87 16674 16678
intro 16679
* 439 8
= 16681 0
* 0 21
* 8 439
= 16684 0
+ 14264 64
+ 16083 16125
= 16687 0
+ 70 64
+ 137 16125
= 16690 13572
spec 66 0 527
spec 65 8 16692
refl 16689
law 16694
subst 16691 64 59 16693 16695
+ 0 16125
= 16687 16697
spec 65 20 16692
refl 16686
law 16700
subst 16698 14264 70 16699 16701
subst 16688 16689 77 16696 16702
* 8 102
+ 16083 59
= 16704 16705
spec 74 0 527
spec 73 20 16707
spec 16706 8 16708
subst 16685 16686 77 16703 16709
* 439 0
* 0 439
= 16711 16712
spec 66 21 527
spec 16713 0 16714
subst 16682 16683 77 16710 16715
gen 16716
gen 16717
gen 16718
mp 81 16680 16719
intro 16720
* 20 15873
* 20 173
+ 69 16723
= 16722 16724
imp 72 16725
all 16726
* 8 2
+ 59 15181
= 16728 16729
ind 72
* 20 13789
= 16732 0
= 69 0
+ 59 1
+ 69 1
= 16736 231
* 20 1
= 0 16738
mul0 8
law 16740
refl 15181
law 16742
subst 16739 15181 1 16741 16743
refl 16735
law 16745
subst 16737 1 15181 16744 16746
= 0 16736
add0 59
law 16749
subst 16748 16735 59 16750 16746
subst 16734 16735 16729 16747 16751
= 16732 70
refl 16728
law 16754
subst 16753 2 0 13793 16755
subst 16733 59 16729 16752 16756
mp 16730 16731 16757
* 101 15887
= 16759 0
* 20 12
s 21
* 101 16762
= 16763 0
+ 68 20
* 101 21
+ 16766 101
= 16767 0
+ 71 20
+ 256 137
+ 16770 101
= 16771 0
+ 70 20
+ 69 16773
+ 137 101
+ 256 16775
= 16776 257
* 101 9
= 0 16778
mulS 20 0
law 16780
refl 16723
law 16782
subst 16779 16723 16773 16781 16783
refl 16774
law 16785
subst 16777 16773 16723 16784 16786
+ 16770 0
+ 256 13572
= 16788 16789
+ 14396 0
+ 323 11
= 16791 16792
all 16793
spec 26 69 527
spec 16794 70 16795
spec 16790 20 16796
subst 16772 16774 16724 16787 16797
= 16767 13316
refl 16765
law 16800
subst 16799 68 71 527 16801
subst 16768 16769 16724 16798 16802
mulS 20 11
law 16804
subst 16764 16765 16724 16803 16805
= 16759 354
addS 8 0
law 16808
refl 16722
law 16810
subst 16807 15873 12 16809 16811
subst 16760 16761 16724 16806 16812
intro 16813
gen 16814
mp 16727 16758 16815
gen 16816
gen 16817
mp 75 16721 16818
intro 16819
* 8 173
* 173 8
= 16821 16822
imp 65 16823
all 16824
= 13335 51
ind 65
= 15181 0
= 0 696
refl 51
law 16830
subst 16829 51 1 1625 16831
mul0 0
law 16833
subst 16828 1 51 16832 16834
mp 16826 16827 16835
* 20 9
= 16837 0
+ 59 8
+ 69 20
= 16840 0
+ 64 8
* 9 20
= 0 16843
spec 62 0 527
spec 61 8 16845
refl 16822
law 16847
subst 16844 16822 16842 16846 16848
= 16840 45
refl 16839
law 16851
subst 16850 59 64 527 16852
subst 16841 16842 16822 16849 16853
mulS 8 0
law 16855
subst 16838 16839 16822 16854 16856
intro 16857
gen 16858
mp 16825 16836 16859
gen 16860
mp 67 16820 16861
intro 16862
* 9 173
+ 16821 173
= 16864 16865
imp 61 16866
all 16867
+ 13335 1
= 15406 16869
ind 61
= 15410 0
+ 15181 1
= 0 16873
add0 13335
law 16875
refl 16869
law 16877
subst 16874 16869 13335 16876 16878
= 0 15181
refl 13335
law 16881
subst 16880 13335 1 16834 16882
subst 2252 13335 16869 16879 16883
subst 16872 1 16869 16884 15414
mp 16870 16871 16885
* 148 9
= 16887 0
+ 14566 148
= 16889 0
+ 60 9
+ 69 8
+ 16892 148
= 16893 0
+ 60 8
s 16895
+ 16892 20
s 16897
= 16898 0
+ 16839 0
s 16900
+ 16840 8
s 16902
= 16903 0
+ 16839 173
+ 16840 9
= 16906 15875
= 0 16837
refl 16821
law 16909
subst 16908 16821 16839 16856 16910
refl 16905
law 16912
subst 16907 16839 16821 16911 16913
= 0 16906
addS 16839 0
law 16916
subst 16915 16905 16901 16917 16913
subst 16904 16905 16865 16914 16918
= 16898 173
+ 16892 0
+ 231 8
= 16921 16922
+ 14345 0
+ 257 8
= 16924 16925
all 16926
spec 32 59 527
spec 16927 0 16928
spec 16923 8 16929
refl 16896
law 16931
subst 16920 16895 16900 16930 16932
subst 16899 16901 16865 16919 16933
addS 60 8
law 16935
subst 16894 16896 16865 16934 16936
= 16889 15879
subst 16938 58 60 527 15545
subst 16890 16891 16865 16937 16939
mulS 9 0
law 16941
subst 16888 15543 16865 16940 16942
intro 16943
gen 16944
mp 16868 16886 16945
gen 16946
mp 63 16863 16947
intro 16948
* 54 173
= 16950 173
imp 56 16951
all 16952
* 54 1
= 16954 1
ind 56
mul0 54
law 16957
mp 16955 16956 16958
* 54 9
= 16960 0
* 54 8
+ 16962 54
= 16963 0
s 1823
+ 16962 1
s 16966
= 16967 0
s 55
s 16962
= 16970 173
refl 16969
law 16972
subst 16971 55 0 527 16973
= 16967 173
add0 55
law 16976
refl 16965
law 16978
subst 16975 1823 55 16977 16979
subst 16968 16969 173 16974 16980
addS 55 1
law 16982
subst 16964 16965 173 16981 16983
mulS 54 0
law 16985
subst 16961 1061 173 16984 16986
intro 16987
gen 16988
mp 16953 16959 16989
mp 57 16949 16990
intro 16991
* 1 173
= 16993 1
imp 52 16994
all 16995
* 1 1
= 16997 1
ind 52
mul0 1
law 17000
mp 16998 16999 17001
* 1 9
= 17003 0
+ 696 1
= 17005 0
add0 51
law 17007
subst 17006 51 1 527 17008
mulS 1 0
law 17010
subst 17004 1414 1 17009 17011
intro 17012
gen 17013
mp 16996 17002 17014
mp 53 16992 17015
intro 17016
= 102 28
imp 17018 13859
= 117 11
imp 17020 10768
all 17021
spec 43 20 527
spec 17022 8 17023
spec 17019 0 17024
= 124 0
= 15980 0
spec 17 8 13783
subst 17027 16 11 17028 527
subst 17026 45 11 17029 16021
mp 39 17025 17030
intro 17031
gen 17032
gen 17033
gen 17034
mp 50 17017 17035
intro 17036
+ 20 173
= 17038 15873
imp 17039 40
imp 41 17040
all 17041
= 13789 2
imp 17043 93
ind 41
subst 16660 2 0 13793 527
subst 340 13789 0 17046 15896
intro 17047
mp 17044 17045 17048
= 15975 12
inj 28 11
law 17051
+ 101 9
= 17053 0
subst 17054 15873 12 16809 527
= 0 17053
addS 20 0
law 17057
refl 17038
law 17059
subst 17056 17038 15975 17058 17060
subst 15978 17038 12 17055 17061
mp 17050 17052 17062
mp 39 527 17063
intro 17064
intro 17065
gen 17066
mp 17042 17049 17067
gen 17068
gen 17069
mp 44 17037 17070
intro 17071
+ 101 21
= 17073 0
+ 439 8
= 17075 0
+ 13315 0
+ 13807 0
+ 20 102
= 17078 17079
spec 16463 20 16464
spec 17080 0 17081
= 17075 16
refl 22
law 17084
subst 17083 21 13315 13319 17085
subst 17076 17077 34 17082 17086
= 0 17075
+ 439 0
+ 101 28
= 17089 17090
= 16588 16505
all 17092
spec 26 20 527
spec 17093 8 17094
spec 17091 0 17095
subst 17088 22 23 17096 17085
subst 17074 22 34 17087 17097
gen 17098
gen 17099
gen 17100
mp 38 17072 17101
intro 17102
+ 20 16
+ 124 20
= 0 17105
spec 17093 0 17094
spec 16462 8 17107
refl 29
law 17109
subst 17106 29 17104 17108 17110
= 17073 102
refl 23
law 17113
subst 17112 11 16 15904 17114
subst 17074 17104 29 17111 17115
subst 17076 23 29 17116 17096
gen 17117
gen 17118
gen 17119
mp 33 17103 17120
intro 17121
+ 21 173
+ 20 15873
= 17123 17124
imp 24 17125
all 17126
+ 11 1
+ 8 2
= 17128 17129
ind 24
+ 21 1
= 17132 0
= 21 28
= 0 13789
refl 2
law 17136
subst 17135 2 0 13793 17137
refl 11
law 17139
subst 17134 0 2 17138 17140
add0 11
law 17142
subst 17133 11 17129 17141 17143
mp 17130 17131 17144
+ 439 9
= 17146 0
s 22
s 17075
= 17149 0
s 23
s 17073
= 17152 0
+ 20 12
+ 101 16762
= 17155 102
= 0 15887
subst 17157 15873 12 16809 15948
refl 17154
law 17159
subst 17156 12 15873 17158 17160
= 0 17155
addS 20 11
law 17163
subst 17162 17154 17151 17164 17160
subst 17153 17154 17124 17161 17165
= 17149 173
refl 17148
law 17168
subst 17167 22 23 527 17169
subst 17150 17151 17124 17166 17170
addS 21 0
law 17172
subst 17147 17148 17124 17171 17173
intro 17174
gen 17175
mp 17127 17145 17176
gen 17177
gen 17178
mp 27 17122 17179
intro 17180
+ 173 8
= 15873 17182
imp 17 17183
all 17184
= 2 5
ind 17
+ 1 8
= 0 17188
refl 5
law 17190
subst 17189 5 0 13768 17191
subst 16658 0 5 17192 13793
mp 17186 17187 17193
= 16762 0
s 16
+ 9 20
= 0 17197
spec 14 0 527
spec 13 8 17199
refl 17182
law 17201
subst 17198 17182 17196 17200 17202
= 16762 173
refl 12
law 17205
subst 17204 11 16 527 17206
subst 17195 17196 17182 17203 17207
subst 15888 12 17182 17208 16809
intro 17209
gen 17210
mp 17185 17194 17211
gen 17212
mp 19 17181 17213
intro 17214
+ 9 173
s 15873
= 17216 17217
imp 13 17218
all 17219
+ 173 1
= 17221 13788
ind 13
+ 9 1
= 17224 0
subst 15827 0 2 17138 15849
add0 173
law 17227
subst 17225 173 13788 17226 17228
mp 17222 17223 17229
+ 148 9
= 17231 0
s 10
s 15889
= 17234 0
s 12
s 16762
= 17237 173
refl 17236
law 17239
subst 17238 12 15873 17158 17240
= 17234 173
refl 17233
law 17243
subst 17242 10 12 527 17244
subst 17235 17236 17217 17241 17245
addS 9 0
law 17247
subst 17232 17233 17217 17246 17248
intro 17249
gen 17250
mp 17220 17230 17251
gen 17252
mp 15 17215 17253
intro 17254
+ 1 173
= 17256 173
imp 6 17257
all 17258
ind 6
mp 726 17260 1569
+ 1 9
= 17262 0
s 5
s 17188
= 17265 173
refl 17264
law 17267
subst 17266 5 0 527 17268
addS 1 0
law 17270
subst 17263 17264 173 17269 17271
intro 17272
gen 17273
mp 17259 17261 17274
mp 7 17255 17275
intro 17276
gen 13793
mp 4 17277 17278"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n0) → False) → ((n1 + (Nat.succ 0)) = n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n2) = (Nat.succ 0)))))) → (((((n0 + (Nat.succ 0)) = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n3) = (n1 + n2)))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → (((n1 = n0) → False) → ((n1 + (Nat.succ 0)) = n3))))))))) :=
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
