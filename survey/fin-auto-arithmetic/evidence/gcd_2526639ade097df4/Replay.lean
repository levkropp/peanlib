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
v n2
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
s 0
+ 17 8
= 18 11
imp 19 13
all 20
imp 21 13
* 11 8
+ 23 0
= 24 2
imp 25 13
all 26
imp 27 13
imp 28 13
imp 22 29
imp 30 13
imp 16 31
imp 32 13
imp 7 33
imp 34 13
+ 0 8
= 36 11
imp 37 13
all 38
imp 39 13
v n1
+ 5 41
= 42 3
imp 40 43
+ 11 8
= 45 0
imp 46 13
all 47
imp 48 13
= 41 1
imp 49 50
imp 51 13
imp 44 52
imp 53 13
= 8 41
imp 4 55
s 41
+ 57 8
= 58 11
imp 59 13
all 60
imp 61 13
+ 23 41
= 63 5
imp 64 13
all 65
imp 66 13
imp 67 13
imp 62 68
imp 69 13
imp 16 70
imp 71 13
imp 56 72
imp 73 13
= 8 0
imp 74 75
imp 54 76
imp 35 77
all 78
all 79
all 80
all 81"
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
= 28 101
imp 402 83
all 403
imp 404 83
imp 405 181
imp 106 171
imp 407 83
imp 406 408
imp 409 83
imp 410 397
all 411
all 412
all 413
= 8 101
imp 245 415
= 149 101
imp 417 83
all 418
imp 419 83
+ 354 20
= 421 116
imp 422 83
all 423
imp 424 83
imp 425 83
imp 420 426
imp 427 83
imp 251 428
imp 429 83
imp 416 430
imp 431 83
imp 366 93
imp 432 433
all 434
all 435
all 436
all 437
= 5 20
imp 439 83
all 440
imp 441 83
imp 442 88
= 28 1
imp 444 83
all 445
imp 446 83
imp 447 171
imp 448 83
imp 443 449
imp 450 83
= 0 8
imp 451 452
all 453
all 454
+ 101 20
= 456 11
imp 340 457
imp 339 458
all 459
all 460
all 461
all 462
= 173 196
all 464
* 1 20
+ 466 0
= 8 467
imp 93 468
all 469
all 470
all 471
v n6
+ 473 297
= 474 20
+ 116 101
= 476 8
* 473 0
+ 478 116
* 297 0
+ 480 101
+ 479 481
= 482 382
imp 477 483
imp 475 484
all 485
all 486
all 487
all 488
all 489
all 490
all 491
imp 166 83
imp 493 184
all 494
all 495
= 102 54
imp 497 83
all 498
imp 499 83
+ 116 54
= 28 501
imp 502 83
all 503
imp 504 83
s 54
+ 506 0
= 507 501
imp 508 83
all 509
imp 510 83
= 20 54
imp 511 512
= 149 501
imp 514 83
all 515
imp 516 83
imp 517 452
= 5 116
imp 519 83
all 520
imp 521 83
= 5 101
imp 522 523
= 117 1
imp 525 83
all 526
imp 527 83
imp 528 171
imp 529 83
imp 524 530
imp 531 83
= 5 297
imp 533 83
all 534
imp 535 83
imp 536 519
+ 297 0
= 538 1
imp 539 83
all 540
imp 541 83
imp 542 171
imp 543 83
imp 537 544
imp 545 83
= 0 116
imp 546 547
hyp
spec 454 101 549
spec 548 0 550
+ 101 54
= 552 1
imp 553 512
= 196 501
imp 555 83
all 556
imp 557 83
= 318 501
imp 559 83
all 560
imp 561 83
* 501 0
+ 563 101
= 564 54
imp 565 83
all 566
imp 567 83
imp 568 83
imp 562 569
imp 570 83
imp 558 571
= 102 501
imp 573 83
all 574
imp 575 83
= 21 552
imp 576 577
+ 501 0
= 579 101
imp 580 83
all 581
imp 582 83
imp 583 246
imp 553 452
= 10 501
imp 586 83
all 587
imp 588 83
+ 563 8
= 590 20
imp 591 83
all 592
imp 593 83
imp 594 83
imp 589 595
imp 596 83
imp 558 597
+ 1 8
= 599 116
+ 297 54
* 601 0
+ 602 20
= 603 101
imp 604 83
all 605
+ 1 20
= 607 297
+ 473 54
= 507 609
imp 610 83
all 611
imp 612 83
imp 613 83
+ 609 0
= 615 54
imp 616 83
all 617
imp 618 83
+ 473 0
+ 1 101
= 620 621
imp 622 83
all 623
imp 624 83
+ 621 0
= 626 473
imp 627 83
all 628
imp 629 83
+ 1 116
+ 631 0
= 632 8
imp 633 83
all 634
imp 635 83
= 11 631
imp 637 83
all 638
imp 639 83
= 621 0
imp 640 641
imp 636 642
spec 194 607 549
spec 643 297 644
s 473
+ 646 0
= 647 621
imp 648 83
all 649
imp 650 83
imp 651 83
v n7
s 653
+ 654 0
= 655 8
imp 656 83
all 657
imp 658 83
imp 659 83
= 11 653
imp 661 83
all 662
imp 663 83
imp 660 664
spec 495 297 549
spec 665 607 666
+ 609 621
s 668
+ 669 0
= 670 668
imp 671 83
all 672
imp 673 83
+ 601 607
spec 161 675 549
+ 208 646
+ 677 0
= 678 668
imp 679 83
all 680
imp 681 83
= 670 677
imp 683 83
all 684
imp 685 83
+ 653 54
+ 687 631
s 688
+ 689 0
+ 295 654
= 690 691
imp 692 83
all 693
imp 694 83
+ 691 0
= 696 8
imp 697 83
all 698
imp 699 83
= 690 8
imp 701 83
all 702
imp 703 83
imp 700 704
imp 695 705
v n8
+ 707 54
+ 1 297
+ 708 709
s 710
+ 711 0
= 712 20
imp 713 83
all 714
imp 715 83
= 712 8
imp 717 83
all 718
imp 719 83
imp 97 720
imp 716 721
all 722
+ 148 298
s 675
spec 114 725 549
spec 723 724 726
spec 706 675 727
+ 725 1
= 729 724
spec 684 1 549
+ 669 1
= 732 0
* 1 8
* 54 20
* 1 101
* 1 116
* 54 297
+ 738 506
+ 737 739
+ 736 740
+ 735 741
+ 734 742
+ 51 743
= 0 677
= 677 0
* 1 297
+ 747 54
+ 737 748
+ 736 749
+ 735 750
+ 734 751
+ 51 752
+ 738 54
+ 737 754
+ 736 755
+ 466 756
+ 734 757
+ 51 758
+ 753 759
+ 752 758
= 761 743
+ 1 1
= 763 1
* 54 101
* 1 473
+ 766 54
+ 747 767
+ 737 768
+ 765 769
+ 466 770
* 54 473
+ 772 54
+ 747 773
+ 737 774
+ 736 775
+ 466 776
+ 771 777
+ 772 506
+ 747 779
+ 737 780
+ 765 781
+ 466 782
= 778 783
+ 51 771
+ 51 777
+ 785 786
+ 51 783
= 787 788
imp 784 789
imp 764 790
* 54 116
* 1 653
+ 793 54
+ 766 794
+ 747 795
+ 792 796
+ 736 797
* 54 653
+ 799 54
+ 766 800
+ 747 801
+ 737 802
+ 736 803
+ 798 804
= 805 8
+ 51 798
+ 51 804
+ 807 808
+ 51 8
= 809 810
imp 806 811
imp 764 812
all 813
= 763 20
* 1 707
+ 816 54
+ 793 817
+ 766 818
+ 738 819
+ 737 820
* 54 707
+ 822 54
+ 793 823
+ 766 824
+ 747 825
+ 737 826
+ 821 827
= 828 8
+ 51 821
+ 51 827
+ 830 831
= 832 382
imp 829 833
imp 815 834
all 835
all 836
v n9
* 1 838
+ 839 54
+ 816 840
+ 793 841
+ 772 842
+ 747 843
+ 844 101
= 845 8
+ 51 844
+ 51 101
+ 847 848
= 849 382
imp 846 850
imp 815 851
all 852
all 853
all 854
+ 51 116
+ 856 848
= 857 382
imp 477 858
imp 815 859
all 860
all 861
all 862
all 863
= 709 20
+ 856 481
= 866 382
imp 477 867
imp 865 868
all 869
all 870
all 871
all 872
all 873
spec 491 1 549
spec 874 1 875
spec 864 752 876
spec 855 758 877
spec 837 1 878
spec 814 743 879
spec 791 0 880
spec 3 1 549
mp 764 881 882
+ 751 757
= 884 742
+ 770 776
= 886 782
+ 51 770
+ 51 776
+ 888 889
+ 51 782
= 890 891
imp 887 892
imp 764 893
+ 797 803
= 895 8
+ 51 797
+ 51 803
+ 897 898
= 899 810
imp 896 900
imp 764 901
all 902
+ 820 826
= 904 8
+ 51 820
+ 51 826
+ 906 907
= 908 382
imp 905 909
imp 815 910
all 911
all 912
+ 843 101
= 914 8
+ 51 843
+ 916 848
= 917 382
imp 915 918
imp 815 919
all 920
all 921
all 922
spec 864 751 876
spec 923 757 924
spec 913 1 925
spec 903 742 926
spec 894 8 927
mp 764 928 882
+ 750 756
= 930 741
+ 54 1
= 932 54
+ 769 775
= 934 781
+ 55 769
+ 51 775
+ 936 937
+ 55 781
= 938 939
imp 935 940
imp 933 941
+ 796 802
= 943 8
+ 55 796
+ 51 802
+ 945 946
+ 55 8
= 947 948
imp 944 949
imp 933 950
all 951
= 932 20
+ 819 825
= 954 8
+ 55 819
+ 51 825
+ 956 957
= 958 382
imp 955 959
imp 953 960
all 961
all 962
+ 842 101
= 964 8
+ 55 842
+ 966 848
= 967 382
imp 965 968
imp 953 969
all 970
all 971
all 972
+ 55 116
+ 974 848
= 975 382
imp 477 976
imp 953 977
all 978
all 979
all 980
all 981
+ 54 297
= 983 20
+ 974 481
= 985 382
imp 477 986
imp 984 987
all 988
all 989
all 990
all 991
all 992
spec 491 54 549
spec 993 1 994
spec 982 750 995
spec 973 756 996
spec 963 54 997
spec 952 741 998
spec 942 20 999
spec 3 54 549
mp 933 1000 1001
+ 749 755
= 1003 740
+ 768 774
= 1005 780
+ 51 768
+ 51 774
+ 1007 1008
+ 51 780
= 1009 1010
imp 1006 1011
imp 764 1012
+ 795 801
= 1014 8
+ 51 795
+ 51 801
+ 1016 1017
= 1018 810
imp 1015 1019
imp 764 1020
all 1021
+ 818 824
= 1023 8
+ 51 818
+ 51 824
+ 1025 1026
= 1027 382
imp 1024 1028
imp 815 1029
all 1030
all 1031
+ 841 101
= 1033 8
+ 51 841
+ 1035 848
= 1036 382
imp 1034 1037
imp 815 1038
all 1039
all 1040
all 1041
spec 864 749 876
spec 1042 755 1043
spec 1032 1 1044
spec 1022 740 1045
spec 1013 101 1046
mp 764 1047 882
+ 748 754
= 1049 739
+ 767 773
= 1051 779
+ 51 767
+ 51 773
+ 1053 1054
+ 51 779
= 1055 1056
imp 1052 1057
imp 764 1058
+ 794 800
= 1060 8
+ 51 794
+ 51 800
+ 1062 1063
= 1064 810
imp 1061 1065
imp 764 1066
all 1067
+ 817 823
= 1069 8
+ 51 817
+ 51 823
+ 1071 1072
= 1073 382
imp 1070 1074
imp 815 1075
all 1076
all 1077
+ 840 101
= 1079 8
+ 51 840
+ 1081 848
= 1082 382
imp 1080 1083
imp 815 1084
all 1085
all 1086
all 1087
spec 864 748 876
spec 1088 754 1089
spec 1078 1 1090
spec 1068 739 1091
spec 1059 116 1092
mp 764 1093 882
+ 54 54
= 1095 506
+ 1 54
= 1097 54
+ 51 54
+ 55 54
+ 1099 1100
+ 55 506
= 1101 1102
imp 1096 1103
imp 1098 1104
= 1095 8
= 1101 948
imp 1106 1107
imp 1098 1108
all 1109
= 1097 20
= 1101 382
imp 1106 1112
imp 1111 1113
all 1114
all 1115
+ 54 101
= 1117 8
+ 55 101
+ 1099 1119
= 1120 382
imp 1118 1121
imp 1111 1122
all 1123
all 1124
all 1125
+ 856 1119
= 1127 382
imp 477 1128
imp 1111 1129
all 1130
all 1131
all 1132
all 1133
spec 874 54 875
spec 1134 54 1135
spec 1126 54 1136
spec 1116 54 1137
spec 1110 506 1138
spec 1105 297 1139
spec 6 54 549
mp 1098 1140 1141
= 1095 0
s 932
= 1144 173
refl 1144
law 1146
subst 1145 932 54 1001 1147
addS 54 1
law 1149
subst 1143 1144 506 1148 1150
mp 1096 1142 1151
mp 1050 1094 1152
mp 1004 1048 1153
mp 931 1002 1154
mp 885 929 1155
mp 762 883 1156
= 298 759
= 148 753
+ 734 771
= 208 1160
= 646 0
+ 1160 0
= 677 1163
imp 1162 1164
imp 1161 1165
= 295 8
= 654 0
= 691 11
imp 1168 1169
imp 1167 1170
all 1171
= 298 8
+ 298 20
= 1174 11
imp 340 1175
imp 1173 1176
all 1177
all 1178
spec 462 148 549
spec 1179 298 1180
spec 1172 753 1181
spec 1166 759 1182
= 208 0
+ 54 20
= 1117 0
+ 466 750
+ 734 1187
+ 51 1188
+ 747 1
+ 737 1190
+ 736 1191
+ 735 1192
+ 734 1193
+ 51 1194
+ 1189 1195
+ 1188 1194
= 1197 752
+ 736 769
+ 466 1199
+ 766 1
+ 747 1201
+ 737 1202
+ 765 1203
+ 466 1204
+ 1200 1205
= 1206 771
+ 51 1200
+ 51 1205
+ 1208 1209
= 1210 785
imp 1207 1211
imp 764 1212
+ 737 796
+ 736 1214
+ 793 1
+ 766 1216
+ 747 1217
+ 792 1218
+ 736 1219
+ 1215 1220
= 1221 8
+ 51 1215
+ 51 1220
+ 1223 1224
= 1225 810
imp 1222 1226
imp 764 1227
all 1228
+ 747 819
+ 737 1230
+ 816 1
+ 793 1232
+ 766 1233
+ 738 1234
+ 737 1235
+ 1231 1236
= 1237 8
+ 51 1231
+ 51 1236
+ 1239 1240
= 1241 382
imp 1238 1242
imp 815 1243
all 1244
all 1245
+ 766 842
+ 747 1247
+ 1248 101
= 1249 8
+ 51 1248
+ 1251 848
= 1252 382
imp 1250 1253
imp 815 1254
all 1255
all 1256
all 1257
spec 864 1188 876
spec 1258 1194 1259
spec 1246 1 1260
spec 1229 752 1261
spec 1213 0 1262
mp 764 1263 882
+ 1187 1193
= 1265 751
+ 1199 1204
= 1267 770
+ 51 1199
+ 51 1204
+ 1269 1270
= 1271 888
imp 1268 1272
imp 764 1273
+ 1214 1219
= 1275 8
+ 51 1214
+ 51 1219
+ 1277 1278
= 1279 810
imp 1276 1280
imp 764 1281
all 1282
+ 1230 1235
= 1284 8
+ 51 1230
+ 51 1235
+ 1286 1287
= 1288 382
imp 1285 1289
imp 815 1290
all 1291
all 1292
+ 1247 101
= 1294 8
+ 51 1247
+ 1296 848
= 1297 382
imp 1295 1298
imp 815 1299
all 1300
all 1301
all 1302
spec 864 1187 876
spec 1303 1193 1304
spec 1293 1 1305
spec 1283 751 1306
spec 1274 8 1307
mp 764 1308 882
+ 750 1192
= 1310 750
+ 769 1203
= 1312 769
+ 51 769
+ 55 1203
+ 1314 1315
= 1316 936
imp 1313 1317
imp 1098 1318
+ 796 1218
= 1320 8
+ 51 796
+ 55 1218
+ 1322 1323
= 1324 948
imp 1321 1325
imp 1098 1326
all 1327
+ 819 1234
= 1329 8
+ 51 819
+ 55 1234
+ 1331 1332
= 1333 382
imp 1330 1334
imp 1111 1335
all 1336
all 1337
+ 51 842
+ 1339 1119
= 1340 382
imp 965 1341
imp 1111 1342
all 1343
all 1344
all 1345
spec 1134 750 1135
spec 1346 1192 1347
spec 1338 54 1348
spec 1328 750 1349
spec 1319 20 1350
mp 1098 1351 1141
+ 749 1191
= 1353 749
+ 768 1202
= 1355 768
+ 51 1202
+ 1007 1357
= 1358 1007
imp 1356 1359
imp 764 1360
+ 795 1217
= 1362 8
+ 51 1217
+ 1016 1364
= 1365 810
imp 1363 1366
imp 764 1367
all 1368
+ 818 1233
= 1370 8
+ 51 1233
+ 1025 1372
= 1373 382
imp 1371 1374
imp 815 1375
all 1376
all 1377
spec 1042 1191 1043
spec 1378 1 1379
spec 1369 749 1380
spec 1361 101 1381
mp 764 1382 882
+ 748 1190
= 1384 748
+ 767 1201
= 1386 767
+ 51 1201
+ 1053 1388
= 1389 1053
imp 1387 1390
imp 764 1391
+ 794 1216
= 1393 8
+ 51 1216
+ 1062 1395
= 1396 810
imp 1394 1397
imp 764 1398
all 1399
+ 817 1232
= 1401 8
+ 51 1232
+ 1071 1403
= 1404 382
imp 1402 1405
imp 815 1406
all 1407
all 1408
spec 1088 1190 1089
spec 1409 1 1410
spec 1400 748 1411
spec 1392 116 1412
mp 764 1413 882
+ 51 1
+ 1099 1415
= 1416 1099
imp 933 1417
imp 764 1418
= 932 8
= 1416 810
imp 1420 1421
imp 764 1422
all 1423
= 1416 382
imp 1420 1425
imp 815 1426
all 1427
all 1428
+ 1099 848
= 1430 382
imp 1118 1431
imp 815 1432
all 1433
all 1434
all 1435
spec 864 54 876
spec 1436 1 1437
spec 1429 1 1438
spec 1424 54 1439
spec 1419 297 1440
mp 764 1441 882
mp 933 1442 1001
mp 1385 1414 1443
mp 1354 1383 1444
mp 1311 1352 1445
mp 1266 1309 1446
mp 1198 1264 1447
= 20 1195
= 54 1189
+ 734 1200
= 54 1451
= 101 0
+ 1451 0
= 1117 1454
imp 1453 1455
imp 1452 1456
= 54 8
= 116 0
+ 54 116
= 1460 11
imp 1459 1461
imp 1458 1462
all 1463
= 1185 11
imp 340 1465
imp 1458 1466
all 1467
all 1468
spec 462 54 549
spec 1469 20 1470
spec 1464 1189 1471
spec 1457 1195 1472
= 54 1188
= 54 0
+ 734 0
= 54 1476
imp 1475 1477
spec 471 0 549
spec 470 54 1479
spec 1478 1188 1480
= 54 1187
= 54 467
imp 1475 1483
+ 736 0
= 8 1485
imp 93 1486
all 1487
spec 471 8 549
spec 1488 54 1489
spec 1484 1187 1490
= 54 750
= 54 1485
imp 1475 1493
+ 737 0
= 8 1495
imp 93 1496
all 1497
spec 471 20 549
spec 1498 54 1499
spec 1494 750 1500
= 54 749
= 54 1495
imp 1475 1503
+ 747 0
= 8 1505
imp 93 1506
all 1507
spec 471 101 549
spec 1508 54 1509
spec 1504 749 1510
= 54 748
= 54 1505
imp 1475 1513
+ 766 0
= 8 1515
imp 93 1516
all 1517
spec 471 116 549
spec 1518 54 1519
spec 1514 748 1520
= 54 54
= 54 1515
imp 1475 1523
+ 793 0
= 8 1525
imp 93 1526
all 1527
spec 471 297 549
spec 1528 54 1529
spec 1524 54 1530
refl 54
law 1532
mp 1522 1531 1533
mp 1512 1521 1534
mp 1502 1511 1535
mp 1492 1501 1536
mp 1482 1491 1537
mp 1474 1481 1538
mp 1450 1473 1539
+ 734 1205
= 0 1541
= 1541 0
spec 6 20 549
+ 1 1194
+ 1 1205
= 1546 5
= 1205 0
+ 1 1193
+ 1 1204
= 1550 5
= 1204 0
+ 20 1
add0 20
law 1554
+ 20 1192
+ 101 1203
= 1557 102
= 1203 0
add0 1
law 1560
+ 1 1191
+ 1 1202
= 1563 5
= 1202 0
+ 1 1190
+ 1 1201
= 1567 5
= 1201 0
= 1201 2
spec 52 297 549
refl 1190
law 1572
subst 1570 747 1 1571 1573
subst 1569 763 1 1561 1574
refl 1566
law 1576
subst 1568 1190 1 1575 1577
+ 0 1201
= 1202 1579
spec 52 116 549
refl 1191
law 1582
subst 1580 737 1 1581 1583
subst 1565 1566 763 1578 1584
subst 1565 763 1 1561 1585
refl 1562
law 1587
subst 1564 1191 1 1586 1588
+ 0 1202
= 1203 1590
spec 52 101 549
refl 1192
law 1593
subst 1591 736 1 1592 1594
subst 1559 1562 763 1589 1595
subst 1559 763 1 1561 1596
refl 1556
law 1598
subst 1558 1192 1 1597 1599
+ 0 1203
= 1204 1601
spec 56 20 549
refl 1193
law 1604
subst 1602 735 20 1603 1605
subst 1552 1556 1553 1600 1606
subst 1552 1553 20 1555 1607
refl 1549
law 1609
subst 1551 1193 20 1608 1610
+ 0 1204
= 1205 1612
spec 52 8 549
refl 1194
law 1615
subst 1613 734 1 1614 1616
subst 1548 1549 607 1611 1617
subst 1548 607 20 1544 1618
refl 1545
law 1620
subst 1547 1194 20 1619 1621
+ 0 1205
= 1541 1623
spec 52 0 549
refl 1195
law 1626
subst 1624 51 1 1625 1627
subst 1543 1545 607 1622 1628
subst 1543 607 20 1544 1629
subst 1542 1195 20 1630 1627
mp 1449 1540 1631
subst 1186 1196 753 1448 1632
spec 464 20 549
subst 1184 1185 753 1633 1634
mp 1159 1183 1635
+ 54 473
= 1637 0
+ 738 1
+ 737 1639
+ 736 1640
+ 466 1641
+ 734 1642
+ 51 1643
+ 1189 1644
+ 1188 1643
= 1646 758
+ 772 1
+ 747 1648
+ 737 1649
+ 736 1650
+ 466 1651
+ 1200 1652
= 1653 777
+ 51 1652
+ 1208 1655
= 1656 786
imp 1654 1657
imp 764 1658
+ 799 1
+ 766 1660
+ 747 1661
+ 737 1662
+ 736 1663
+ 1215 1664
= 1665 8
+ 51 1664
+ 1223 1667
= 1668 810
imp 1666 1669
imp 764 1670
all 1671
+ 822 1
+ 793 1673
+ 766 1674
+ 747 1675
+ 737 1676
+ 1231 1677
= 1678 8
+ 51 1677
+ 1239 1680
= 1681 382
imp 1679 1682
imp 815 1683
all 1684
all 1685
spec 1258 1643 1259
spec 1686 1 1687
spec 1672 758 1688
spec 1659 0 1689
mp 764 1690 882
+ 1187 1642
= 1692 757
+ 1199 1651
= 1694 776
+ 51 1651
+ 1269 1696
= 1697 889
imp 1695 1698
imp 764 1699
+ 1214 1663
= 1701 8
+ 51 1663
+ 1277 1703
= 1704 810
imp 1702 1705
imp 764 1706
all 1707
+ 1230 1676
= 1709 8
+ 51 1676
+ 1286 1711
= 1712 382
imp 1710 1713
imp 815 1714
all 1715
all 1716
spec 1303 1642 1304
spec 1717 1 1718
spec 1708 757 1719
spec 1700 8 1720
mp 764 1721 882
+ 750 1641
= 1723 756
+ 769 1650
= 1725 775
+ 51 1650
+ 1314 1727
= 1728 937
imp 1726 1729
imp 764 1730
+ 796 1662
= 1732 8
+ 51 1662
+ 1322 1734
= 1735 810
imp 1733 1736
imp 764 1737
all 1738
+ 819 1675
= 1740 8
+ 51 1675
+ 1331 1742
= 1743 382
imp 1741 1744
imp 815 1745
all 1746
all 1747
+ 1339 848
= 1749 382
imp 965 1750
imp 815 1751
all 1752
all 1753
all 1754
spec 864 750 876
spec 1755 1641 1756
spec 1748 1 1757
spec 1739 756 1758
spec 1731 20 1759
mp 764 1760 882
+ 749 1640
= 1762 755
+ 768 1649
= 1764 774
+ 51 1649
+ 1007 1766
= 1767 1008
imp 1765 1768
imp 764 1769
+ 795 1661
= 1771 8
+ 51 1661
+ 1016 1773
= 1774 810
imp 1772 1775
imp 764 1776
all 1777
+ 818 1674
= 1779 8
+ 51 1674
+ 1025 1781
= 1782 382
imp 1780 1783
imp 815 1784
all 1785
all 1786
spec 1042 1640 1043
spec 1787 1 1788
spec 1778 755 1789
spec 1770 101 1790
mp 764 1791 882
+ 748 1639
= 1793 754
+ 767 1648
= 1795 773
+ 51 1648
+ 1053 1797
= 1798 1054
imp 1796 1799
imp 764 1800
+ 794 1660
= 1802 8
+ 51 1660
+ 1062 1804
= 1805 810
imp 1803 1806
imp 764 1807
all 1808
+ 817 1673
= 1810 8
+ 51 1673
+ 1071 1812
= 1813 382
imp 1811 1814
imp 815 1815
all 1816
all 1817
spec 1088 1639 1089
spec 1818 1 1819
spec 1809 754 1820
spec 1801 116 1821
mp 764 1822 882
+ 55 1
+ 1099 1824
= 1825 1100
imp 933 1826
imp 1098 1827
= 1825 948
imp 1420 1829
imp 1098 1830
all 1831
= 1825 382
imp 1420 1833
imp 1111 1834
all 1835
all 1836
spec 1126 1 1136
spec 1837 54 1838
spec 1832 54 1839
spec 1828 297 1840
mp 1098 1841 1141
mp 933 1842 1001
mp 1794 1823 1843
mp 1763 1792 1844
mp 1724 1761 1845
mp 1693 1722 1846
mp 1647 1691 1847
= 297 1644
= 473 0
= 1637 1454
imp 1850 1851
imp 1452 1852
= 653 0
+ 54 653
= 1855 11
imp 1854 1856
imp 1458 1857
all 1858
spec 1469 297 1470
spec 1859 1189 1860
spec 1853 1644 1861
mp 1450 1862 1539
+ 734 1652
= 0 1864
= 1864 0
spec 6 297 549
+ 1 1643
+ 1 1652
= 1869 5
= 1652 0
+ 1 1642
+ 1 1651
= 1873 5
= 1651 0
+ 1 1641
+ 1 1650
= 1877 5
= 1650 0
+ 1 1640
+ 1 1649
= 1881 5
= 1649 0
+ 1 1639
+ 1 1648
= 1885 5
= 1648 0
+ 297 1
add0 297
law 1889
= 1648 2
spec 56 297 549
refl 1639
law 1893
subst 1891 738 297 1892 1894
subst 1887 1888 297 1890 1895
refl 1884
law 1897
subst 1886 1639 297 1896 1898
+ 0 1648
= 1649 1900
refl 1640
law 1902
subst 1901 737 1 1581 1903
subst 1883 1884 709 1899 1904
subst 1883 709 297 1867 1905
refl 1880
law 1907
subst 1882 1640 297 1906 1908
+ 0 1649
= 1650 1910
refl 1641
law 1912
subst 1911 736 1 1592 1913
subst 1879 1880 709 1909 1914
subst 1879 709 297 1867 1915
refl 1876
law 1917
subst 1878 1641 297 1916 1918
+ 0 1650
= 1651 1920
spec 52 20 549
refl 1642
law 1923
subst 1921 466 1 1922 1924
subst 1875 1876 709 1919 1925
subst 1875 709 297 1867 1926
refl 1872
law 1928
subst 1874 1642 297 1927 1929
+ 0 1651
= 1652 1931
refl 1643
law 1933
subst 1932 734 1 1614 1934
subst 1871 1872 709 1930 1935
subst 1871 709 297 1867 1936
refl 1868
law 1938
subst 1870 1643 297 1937 1939
+ 0 1652
= 1864 1941
refl 1644
law 1943
subst 1942 51 1 1625 1944
subst 1866 1868 709 1940 1945
subst 1866 709 297 1867 1946
subst 1865 1644 297 1947 1944
mp 1849 1863 1948
subst 1638 1645 759 1848 1949
spec 464 297 549
subst 1162 983 759 1950 1951
mp 1158 1636 1952
subst 746 760 744 1157 1953
refl 724
law 1955
subst 745 724 744 1954 1956
+ 466 1192
+ 734 1958
+ 51 1959
+ 744 1960
+ 743 1959
= 1962 743
+ 736 1203
+ 466 1964
+ 783 1965
= 1966 783
+ 51 1965
+ 788 1968
= 1969 788
imp 1967 1970
imp 764 1971
+ 799 506
+ 766 1973
+ 747 1974
+ 792 1975
+ 736 1976
+ 737 1218
+ 736 1978
+ 1977 1979
= 1980 8
+ 51 1977
+ 51 1979
+ 1982 1983
= 1984 810
imp 1981 1985
imp 764 1986
all 1987
+ 822 506
+ 793 1989
+ 766 1990
+ 738 1991
+ 737 1992
+ 747 1234
+ 737 1994
+ 1993 1995
= 1996 8
+ 51 1993
+ 51 1995
+ 1998 1999
= 2000 382
imp 1997 2001
imp 815 2002
all 2003
all 2004
* 54 838
+ 2006 506
+ 816 2007
+ 793 2008
+ 772 2009
+ 747 2010
+ 2011 101
= 2012 8
+ 51 2011
+ 2014 848
= 2015 382
imp 2013 2016
imp 815 2017
all 2018
all 2019
all 2020
spec 864 743 876
spec 2021 1959 2022
spec 2005 1 2023
spec 1988 743 2024
spec 1972 0 2025
mp 764 2026 882
+ 742 1958
= 2028 742
+ 782 1964
= 2030 782
+ 51 1964
+ 891 2032
= 2033 891
imp 2031 2034
imp 764 2035
+ 1976 1978
= 2037 8
+ 51 1976
+ 51 1978
+ 2039 2040
= 2041 810
imp 2038 2042
imp 764 2043
all 2044
+ 1992 1994
= 2046 8
+ 51 1992
+ 51 1994
+ 2048 2049
= 2050 382
imp 2047 2051
imp 815 2052
all 2053
all 2054
+ 2010 101
= 2056 8
+ 51 2010
+ 2058 848
= 2059 382
imp 2057 2060
imp 815 2061
all 2062
all 2063
all 2064
spec 864 742 876
spec 2065 1958 2066
spec 2055 1 2067
spec 2045 742 2068
spec 2036 8 2069
mp 764 2070 882
+ 741 1192
= 2072 741
+ 781 1203
= 2074 781
+ 51 1203
+ 939 2076
= 2077 939
imp 2075 2078
imp 933 2079
+ 1975 1218
= 2081 8
+ 55 1975
+ 51 1218
+ 2083 2084
= 2085 948
imp 2082 2086
imp 933 2087
all 2088
+ 1991 1234
= 2090 8
+ 55 1991
+ 51 1234
+ 2092 2093
= 2094 382
imp 2091 2095
imp 953 2096
all 2097
all 2098
+ 2009 101
= 2100 8
+ 55 2009
+ 2102 848
= 2103 382
imp 2101 2104
imp 953 2105
all 2106
all 2107
all 2108
spec 982 741 995
spec 2109 1192 2110
spec 2099 54 2111
spec 2089 741 2112
spec 2080 20 2113
mp 933 2114 1001
+ 740 1191
= 2116 740
+ 780 1202
= 2118 780
+ 1010 1357
= 2120 1010
imp 2119 2121
imp 764 2122
+ 1974 1217
= 2124 8
+ 51 1974
+ 2126 1364
= 2127 810
imp 2125 2128
imp 764 2129
all 2130
+ 1990 1233
= 2132 8
+ 51 1990
+ 2134 1372
= 2135 382
imp 2133 2136
imp 815 2137
all 2138
all 2139
+ 2008 101
= 2141 8
+ 51 2008
+ 2143 848
= 2144 382
imp 2142 2145
imp 815 2146
all 2147
all 2148
all 2149
spec 864 740 876
spec 2150 1191 2151
spec 2140 1 2152
spec 2131 740 2153
spec 2123 101 2154
mp 764 2155 882
+ 739 1190
= 2157 739
+ 779 1201
= 2159 779
+ 1056 1388
= 2161 1056
imp 2160 2162
imp 764 2163
+ 1973 1216
= 2165 8
+ 51 1973
+ 2167 1395
= 2168 810
imp 2166 2169
imp 764 2170
all 2171
+ 1989 1232
= 2173 8
+ 51 1989
+ 2175 1403
= 2176 382
imp 2174 2177
imp 815 2178
all 2179
all 2180
+ 2007 101
= 2182 8
+ 51 2007
+ 2184 848
= 2185 382
imp 2183 2186
imp 815 2187
all 2188
all 2189
all 2190
spec 864 739 876
spec 2191 1190 2192
spec 2181 1 2193
spec 2172 739 2194
spec 2164 116 2195
mp 764 2196 882
+ 506 1
= 2198 506
+ 1102 1415
= 2200 1102
imp 2199 2201
imp 933 2202
= 2198 8
= 2200 948
imp 2204 2205
imp 933 2206
all 2207
= 2200 382
imp 2204 2209
imp 953 2210
all 2211
all 2212
+ 506 101
= 2214 8
+ 1102 848
= 2216 382
imp 2215 2217
imp 953 2218
all 2219
all 2220
all 2221
spec 982 506 995
spec 2222 1 2223
spec 2213 54 2224
spec 2208 506 2225
spec 2203 297 2226
mp 933 2227 1001
spec 3 506 549
mp 2199 2228 2229
mp 2158 2197 2230
mp 2117 2156 2231
mp 2073 2115 2232
mp 2029 2071 2233
mp 1963 2027 2234
= 1 1960
= 725 744
+ 734 783
= 669 2238
= 1 0
+ 2238 0
= 732 2241
imp 2240 2242
imp 2239 2243
= 689 8
+ 689 1
= 2246 11
imp 2240 2247
imp 2245 2248
all 2249
= 711 8
+ 711 20
= 2252 11
imp 340 2253
imp 2251 2254
all 2255
all 2256
spec 462 725 549
spec 2257 1 2258
spec 2250 744 2259
spec 2244 1960 2260
= 669 0
+ 54 675
+ 54 668
= 2264 0
+ 735 756
+ 734 2266
+ 51 2267
+ 1189 2268
+ 1188 2267
= 2270 743
+ 765 775
+ 466 2272
+ 1200 2273
= 2274 783
+ 51 2273
+ 1208 2276
= 2277 788
imp 2275 2278
imp 764 2279
+ 792 802
+ 736 2281
+ 1215 2282
= 2283 8
+ 51 2282
+ 1223 2285
= 2286 810
imp 2284 2287
imp 764 2288
all 2289
+ 738 825
+ 737 2291
+ 1231 2292
= 2293 8
+ 51 2292
+ 1239 2295
= 2296 382
imp 2294 2297
imp 815 2298
all 2299
all 2300
spec 1258 2267 1259
spec 2301 1 2302
spec 2290 743 2303
spec 2280 0 2304
mp 764 2305 882
+ 1187 2266
= 2307 742
+ 1199 2272
= 2309 782
+ 51 2272
+ 1269 2311
= 2312 891
imp 2310 2313
imp 764 2314
+ 1214 2281
= 2316 8
+ 51 2281
+ 1277 2318
= 2319 810
imp 2317 2320
imp 764 2321
all 2322
+ 1230 2291
= 2324 8
+ 51 2291
+ 1286 2326
= 2327 382
imp 2325 2328
imp 815 2329
all 2330
all 2331
spec 1303 2266 1304
spec 2332 1 2333
spec 2323 742 2334
spec 2315 8 2335
mp 764 2336 882
+ 55 775
+ 1314 2338
= 2339 939
imp 935 2340
imp 1098 2341
+ 55 802
+ 1322 2343
= 2344 948
imp 944 2345
imp 1098 2346
all 2347
+ 55 825
+ 1331 2349
= 2350 382
imp 955 2351
imp 1111 2352
all 2353
all 2354
spec 1346 756 1347
spec 2355 54 2356
spec 2348 741 2357
spec 2342 20 2358
mp 1098 2359 1141
mp 931 2360 1154
mp 2308 2337 2361
mp 2271 2306 2362
= 675 2268
= 668 0
= 2264 1454
imp 2365 2366
imp 1452 2367
= 688 0
+ 54 688
= 2370 11
imp 2369 2371
imp 1458 2372
all 2373
spec 1469 675 1470
spec 2374 1189 2375
spec 2368 2268 2376
mp 1450 2377 1539
+ 759 1195
+ 758 1194
= 2380 2267
+ 777 1205
= 2382 2273
+ 786 1209
= 2384 2276
imp 2383 2385
imp 764 2386
+ 804 1220
= 2388 8
+ 808 1224
= 2390 810
imp 2389 2391
imp 764 2392
all 2393
+ 827 1236
= 2395 8
+ 831 1240
= 2397 382
imp 2396 2398
imp 815 2399
all 2400
all 2401
+ 2006 54
+ 816 2403
+ 793 2404
+ 766 2405
+ 747 2406
+ 2407 101
= 2408 8
+ 51 2407
+ 2410 848
= 2411 382
imp 2409 2412
imp 815 2413
all 2414
all 2415
all 2416
spec 864 758 876
spec 2417 1194 2418
spec 2402 1 2419
spec 2394 2267 2420
spec 2387 0 2421
mp 764 2422 882
+ 757 1193
= 2424 2266
+ 776 1204
= 2426 2272
+ 889 1270
= 2428 2311
imp 2427 2429
imp 764 2430
+ 803 1219
= 2432 8
+ 898 1278
= 2434 810
imp 2433 2435
imp 764 2436
all 2437
+ 826 1235
= 2439 8
+ 907 1287
= 2441 382
imp 2440 2442
imp 815 2443
all 2444
all 2445
+ 2406 101
= 2447 8
+ 51 2406
+ 2449 848
= 2450 382
imp 2448 2451
imp 815 2452
all 2453
all 2454
all 2455
spec 864 757 876
spec 2456 1193 2457
spec 2446 1 2458
spec 2438 2266 2459
spec 2431 8 2460
mp 764 2461 882
+ 756 1192
= 2463 756
+ 775 1203
= 2465 775
+ 937 1315
= 2467 2338
imp 2466 2468
imp 1098 2469
+ 802 1218
= 2471 8
+ 946 1323
= 2473 948
imp 2472 2474
imp 1098 2475
all 2476
+ 825 1234
= 2478 8
+ 957 1332
= 2480 382
imp 2479 2481
imp 1111 2482
all 2483
all 2484
+ 2405 101
= 2486 8
+ 51 2405
+ 2488 1119
= 2489 382
imp 2487 2490
imp 1111 2491
all 2492
all 2493
all 2494
spec 1134 756 1135
spec 2495 1192 2496
spec 2485 54 2497
spec 2477 756 2498
spec 2470 20 2499
mp 1098 2500 1141
+ 755 1191
= 2502 755
+ 774 1202
= 2504 774
+ 1008 1357
= 2506 1008
imp 2505 2507
imp 764 2508
+ 801 1217
= 2510 8
+ 1017 1364
= 2512 810
imp 2511 2513
imp 764 2514
all 2515
+ 824 1233
= 2517 8
+ 1026 1372
= 2519 382
imp 2518 2520
imp 815 2521
all 2522
all 2523
+ 2404 101
= 2525 8
+ 51 2404
+ 2527 848
= 2528 382
imp 2526 2529
imp 815 2530
all 2531
all 2532
all 2533
spec 864 755 876
spec 2534 1191 2535
spec 2524 1 2536
spec 2516 755 2537
spec 2509 101 2538
mp 764 2539 882
+ 754 1190
= 2541 754
+ 773 1201
= 2543 773
+ 1054 1388
= 2545 1054
imp 2544 2546
imp 764 2547
+ 800 1216
= 2549 8
+ 1063 1395
= 2551 810
imp 2550 2552
imp 764 2553
all 2554
+ 823 1232
= 2556 8
+ 1072 1403
= 2558 382
imp 2557 2559
imp 815 2560
all 2561
all 2562
+ 2403 101
= 2564 8
+ 51 2403
+ 2566 848
= 2567 382
imp 2565 2568
imp 815 2569
all 2570
all 2571
all 2572
spec 864 754 876
spec 2573 1190 2574
spec 2563 1 2575
spec 2555 754 2576
spec 2548 116 2577
mp 764 2578 882
+ 1100 1415
= 2580 1100
imp 933 2581
imp 933 2582
= 2580 948
imp 1420 2584
imp 933 2585
all 2586
= 2580 382
imp 1420 2588
imp 953 2589
all 2590
all 2591
+ 1100 848
= 2593 382
imp 1118 2594
imp 953 2595
all 2596
all 2597
all 2598
spec 982 54 995
spec 2599 1 2600
spec 2592 54 2601
spec 2587 54 2602
spec 2583 297 2603
mp 933 2604 1001
mp 933 2605 1001
mp 2542 2579 2606
mp 2503 2540 2607
mp 2464 2501 2608
mp 2425 2462 2609
mp 2381 2423 2610
= 607 1195
= 601 759
+ 734 777
= 609 2614
+ 2614 0
= 668 2616
imp 641 2617
imp 2615 2618
= 687 8
= 631 0
= 688 11
imp 2621 2622
imp 2620 2623
all 2624
= 708 8
+ 708 20
= 2627 11
imp 340 2628
imp 2626 2629
all 2630
all 2631
spec 462 601 549
spec 2632 607 2633
spec 2625 759 2634
spec 2619 1195 2635
= 609 0
+ 1644 1189
+ 1643 1188
= 2639 758
+ 1652 1200
= 2641 777
+ 1655 1208
= 2643 786
imp 2642 2644
imp 764 2645
+ 1664 1215
= 2647 8
+ 1667 1223
= 2649 810
imp 2648 2650
imp 764 2651
all 2652
+ 1677 1231
= 2654 8
+ 1680 1239
= 2656 382
imp 2655 2657
imp 815 2658
all 2659
all 2660
+ 2006 1
+ 816 2662
+ 793 2663
+ 766 2664
+ 747 2665
+ 2666 101
= 2667 8
+ 51 2666
+ 2669 848
= 2670 382
imp 2668 2671
imp 815 2672
all 2673
all 2674
all 2675
spec 864 1643 876
spec 2676 1188 2677
spec 2661 1 2678
spec 2653 758 2679
spec 2646 0 2680
mp 764 2681 882
+ 1642 1187
= 2683 757
+ 1651 1199
= 2685 776
+ 1696 1269
= 2687 889
imp 2686 2688
imp 764 2689
+ 1663 1214
= 2691 8
+ 1703 1277
= 2693 810
imp 2692 2694
imp 764 2695
all 2696
+ 1676 1230
= 2698 8
+ 1711 1286
= 2700 382
imp 2699 2701
imp 815 2702
all 2703
all 2704
+ 2665 101
= 2706 8
+ 51 2665
+ 2708 848
= 2709 382
imp 2707 2710
imp 815 2711
all 2712
all 2713
all 2714
spec 864 1642 876
spec 2715 1187 2716
spec 2705 1 2717
spec 2697 757 2718
spec 2690 8 2719
mp 764 2720 882
+ 1641 750
= 2722 756
+ 1650 769
= 2724 775
+ 1727 1314
= 2726 937
imp 2725 2727
imp 764 2728
+ 1662 796
= 2730 8
+ 1734 1322
= 2732 810
imp 2731 2733
imp 764 2734
all 2735
+ 1675 819
= 2737 8
+ 1742 1331
= 2739 382
imp 2738 2740
imp 815 2741
all 2742
all 2743
+ 2664 101
= 2745 8
+ 51 2664
+ 2747 848
= 2748 382
imp 2746 2749
imp 815 2750
all 2751
all 2752
all 2753
spec 864 1641 876
spec 2754 750 2755
spec 2744 1 2756
spec 2736 756 2757
spec 2729 20 2758
mp 764 2759 882
+ 1640 749
= 2761 755
+ 1649 768
= 2763 774
+ 1766 1007
= 2765 1008
imp 2764 2766
imp 764 2767
+ 1661 795
= 2769 8
+ 1773 1016
= 2771 810
imp 2770 2772
imp 764 2773
all 2774
+ 1674 818
= 2776 8
+ 1781 1025
= 2778 382
imp 2777 2779
imp 815 2780
all 2781
all 2782
+ 2663 101
= 2784 8
+ 51 2663
+ 2786 848
= 2787 382
imp 2785 2788
imp 815 2789
all 2790
all 2791
all 2792
spec 864 1640 876
spec 2793 749 2794
spec 2783 1 2795
spec 2775 755 2796
spec 2768 101 2797
mp 764 2798 882
+ 1639 748
= 2800 754
+ 1648 767
= 2802 773
+ 1797 1053
= 2804 1054
imp 2803 2805
imp 764 2806
+ 1660 794
= 2808 8
+ 1804 1062
= 2810 810
imp 2809 2811
imp 764 2812
all 2813
+ 1673 817
= 2815 8
+ 1812 1071
= 2817 382
imp 2816 2818
imp 815 2819
all 2820
all 2821
+ 2662 101
= 2823 8
+ 51 2662
+ 2825 848
= 2826 382
imp 2824 2827
imp 815 2828
all 2829
all 2830
all 2831
spec 864 1639 876
spec 2832 748 2833
spec 2822 1 2834
spec 2814 754 2835
spec 2807 116 2836
mp 764 2837 882
+ 1824 1099
= 2839 1100
imp 1098 2840
imp 933 2841
= 1097 8
= 2839 948
imp 2843 2844
imp 933 2845
all 2846
= 2839 382
imp 2843 2848
imp 953 2849
all 2850
all 2851
= 621 8
+ 1824 848
= 2854 382
imp 2853 2855
imp 953 2856
all 2857
all 2858
all 2859
spec 982 1 995
spec 2860 54 2861
spec 2852 54 2862
spec 2847 54 2863
spec 2842 297 2864
mp 933 2865 1001
mp 1098 2866 1141
mp 2801 2838 2867
mp 2762 2799 2868
mp 2723 2760 2869
mp 2684 2721 2870
mp 2640 2682 2871
= 473 1864
+ 1864 0
= 609 2874
imp 1475 2875
imp 2873 2876
= 653 8
= 687 11
imp 1475 2879
imp 2878 2880
all 2881
= 707 8
+ 707 20
= 2884 11
imp 340 2885
imp 2883 2886
all 2887
all 2888
spec 462 297 549
spec 2889 54 2890
spec 2882 1644 2891
spec 2877 1189 2892
mp 1849 2893 1948
mp 1450 2894 1539
subst 2637 2638 759 2872 2895
mp 2613 2636 2896
+ 1960 1195
+ 1959 1194
= 2899 1194
+ 1965 1205
= 2901 1205
+ 1968 1209
= 2903 1209
imp 2902 2904
imp 764 2905
+ 1979 1220
= 2907 8
+ 1983 1224
= 2909 810
imp 2908 2910
imp 764 2911
all 2912
+ 1995 1236
= 2914 8
+ 1999 1240
= 2916 382
imp 2915 2917
imp 815 2918
all 2919
all 2920
+ 839 1
+ 816 2922
+ 793 2923
+ 766 2924
+ 747 2925
+ 2926 101
= 2927 8
+ 51 2926
+ 2929 848
= 2930 382
imp 2928 2931
imp 815 2932
all 2933
all 2934
all 2935
spec 864 1959 876
spec 2936 1194 2937
spec 2921 1 2938
spec 2913 1194 2939
spec 2906 0 2940
mp 764 2941 882
+ 1958 1193
= 2943 1193
+ 1964 1204
= 2945 1204
+ 2032 1270
= 2947 1270
imp 2946 2948
imp 764 2949
+ 1978 1219
= 2951 8
+ 2040 1278
= 2953 810
imp 2952 2954
imp 764 2955
all 2956
+ 1994 1235
= 2958 8
+ 2049 1287
= 2960 382
imp 2959 2961
imp 815 2962
all 2963
all 2964
+ 2925 101
= 2966 8
+ 51 2925
+ 2968 848
= 2969 382
imp 2967 2970
imp 815 2971
all 2972
all 2973
all 2974
spec 864 1958 876
spec 2975 1193 2976
spec 2965 1 2977
spec 2957 1193 2978
spec 2950 8 2979
mp 764 2980 882
+ 1192 1192
= 2982 1192
+ 1203 1203
= 2984 1203
+ 2076 1315
= 2986 1315
imp 2985 2987
imp 1098 2988
+ 1218 1218
= 2990 8
+ 2084 1323
= 2992 948
imp 2991 2993
imp 1098 2994
all 2995
+ 1234 1234
= 2997 8
+ 2093 1332
= 2999 382
imp 2998 3000
imp 1111 3001
all 3002
all 3003
+ 2924 101
= 3005 8
+ 51 2924
+ 3007 1119
= 3008 382
imp 3006 3009
imp 1111 3010
all 3011
all 3012
all 3013
spec 1134 1192 1135
spec 3014 1192 3015
spec 3004 54 3016
spec 2996 1192 3017
spec 2989 20 3018
mp 1098 3019 1141
+ 1191 1191
= 3021 1191
+ 1202 1202
= 3023 1202
+ 1357 1357
= 3025 1357
imp 3024 3026
imp 764 3027
+ 1217 1217
= 3029 8
+ 1364 1364
= 3031 810
imp 3030 3032
imp 764 3033
all 3034
+ 1233 1233
= 3036 8
+ 1372 1372
= 3038 382
imp 3037 3039
imp 815 3040
all 3041
all 3042
+ 2923 101
= 3044 8
+ 51 2923
+ 3046 848
= 3047 382
imp 3045 3048
imp 815 3049
all 3050
all 3051
all 3052
spec 864 1191 876
spec 3053 1191 3054
spec 3043 1 3055
spec 3035 1191 3056
spec 3028 101 3057
mp 764 3058 882
+ 1190 1190
= 3060 1190
+ 1201 1201
= 3062 1201
+ 1388 1388
= 3064 1388
imp 3063 3065
imp 764 3066
+ 1216 1216
= 3068 8
+ 1395 1395
= 3070 810
imp 3069 3071
imp 764 3072
all 3073
+ 1232 1232
= 3075 8
+ 1403 1403
= 3077 382
imp 3076 3078
imp 815 3079
all 3080
all 3081
+ 2922 101
= 3083 8
+ 51 2922
+ 3085 848
= 3086 382
imp 3084 3087
imp 815 3088
all 3089
all 3090
all 3091
spec 864 1190 876
spec 3092 1190 3093
spec 3082 1 3094
spec 3074 1190 3095
spec 3067 116 3096
mp 764 3097 882
+ 1415 1415
= 3099 1415
imp 764 3100
imp 764 3101
= 763 8
= 3099 810
imp 3103 3104
imp 764 3105
all 3106
= 3099 382
imp 3103 3108
imp 815 3109
all 3110
all 3111
+ 1415 848
= 3113 382
imp 2853 3114
imp 815 3115
all 3116
all 3117
all 3118
spec 864 1 876
spec 3119 1 3120
spec 3112 1 3121
spec 3107 1 3122
spec 3102 297 3123
mp 764 3124 882
mp 764 3125 882
mp 3061 3098 3126
mp 3022 3059 3127
mp 2983 3020 3128
mp 2944 2981 3129
mp 2900 2942 3130
+ 734 1965
= 1 3132
+ 3132 0
= 621 3134
imp 1453 3135
imp 3133 3136
= 1 8
= 631 11
imp 1459 3139
imp 3138 3140
all 3141
= 607 11
imp 340 3143
imp 3138 3144
all 3145
all 3146
spec 462 1 549
spec 3147 20 3148
spec 3142 1960 3149
spec 3137 1195 3150
= 1 1959
= 1 1476
imp 2240 3153
spec 470 1 1479
spec 3154 1959 3155
= 1 1958
= 1 467
imp 2240 3158
spec 1488 1 1489
spec 3159 1958 3160
= 1 1192
= 1 1485
imp 2240 3163
spec 1498 1 1499
spec 3164 1192 3165
= 1 1191
= 1 1495
imp 2240 3168
spec 1508 1 1509
spec 3169 1191 3170
= 1 1190
= 1 1505
imp 2240 3173
spec 1518 1 1519
spec 3174 1190 3175
= 1 1
= 1 1515
imp 2240 3178
spec 1528 1 1529
spec 3179 1 3180
refl 1
law 3182
mp 3177 3181 3183
mp 3172 3176 3184
mp 3167 3171 3185
mp 3162 3166 3186
mp 3157 3161 3187
mp 3152 3156 3188
mp 2236 3151 3189
mp 1449 3190 1631
subst 641 2898 1195 3131 3191
mp 2612 2897 3192
subst 2365 2379 2268 2611 3193
mp 2364 2378 3194
subst 2265 2269 744 2363 3195
spec 464 675 549
subst 2262 2263 744 3196 3197
mp 2237 2261 3198
mp 2236 3199 3189
subst 733 1961 744 2235 3200
subst 733 744 724 1957 3201
mp 730 731 3202
intro 3203
mp 686 728 3204
= 318 609
imp 3206 83
all 3207
imp 3208 83
= 296 687
imp 3210 83
all 3211
imp 3212 83
+ 687 8
= 696 3214
imp 3215 83
all 3216
imp 3217 83
imp 659 3218
imp 3213 3219
+ 298 0
= 3221 708
imp 3222 83
all 3223
imp 3224 83
+ 1174 0
+ 708 8
= 3226 3227
imp 3228 83
all 3229
imp 3230 83
imp 97 3231
imp 3225 3232
all 3233
= 647 101
imp 3235 83
all 3236
imp 3237 83
+ 646 20
+ 3239 0
= 3240 124
imp 3241 83
all 3242
imp 3243 83
imp 97 3244
imp 3238 3245
all 3246
all 3247
spec 133 148 549
spec 3248 601 3249
spec 3234 298 3250
spec 3220 607 3251
mp 3209 3252 549
mp 651 3253 549
mp 682 3205 3254
mp 674 676 3255
intro 3256
mp 652 667 3257
mp 630 645 3258
s 621
+ 3260 0
= 3261 473
imp 3262 83
all 3263
imp 3264 83
imp 3265 83
s 631
+ 3267 0
= 3268 8
imp 3269 83
all 3270
imp 3271 83
imp 3272 83
imp 3273 640
spec 495 607 549
spec 3274 297 3275
s 1637
+ 3277 0
= 3278 1637
imp 3279 83
all 3280
imp 3281 83
spec 161 983 549
+ 609 3260
+ 3284 0
= 3285 1637
imp 3286 83
all 3287
imp 3288 83
= 3278 3284
imp 3290 83
all 3291
imp 3292 83
s 1855
+ 3294 0
+ 687 3267
= 3295 3296
imp 3297 83
all 3298
imp 3299 83
+ 3296 0
= 3301 8
imp 3302 83
all 3303
imp 3304 83
= 3295 8
imp 3306 83
all 3307
imp 3308 83
imp 3305 3309
imp 3300 3310
+ 54 707
s 3312
+ 3313 0
= 3314 20
imp 3315 83
all 3316
imp 3317 83
= 3314 8
imp 3319 83
all 3320
imp 3321 83
imp 97 3322
imp 3318 3323
all 3324
s 607
+ 601 3326
s 983
spec 114 3328 549
spec 3325 3327 3329
spec 3311 983 3330
+ 3328 20
= 3332 3327
spec 3291 20 549
+ 3277 101
= 3335 0
= 0 3284
= 3284 0
+ 759 753
+ 758 752
= 3340 743
+ 777 771
= 3342 783
+ 786 785
= 3344 788
imp 3343 3345
imp 764 3346
+ 804 798
= 3348 8
+ 808 807
= 3350 810
imp 3349 3351
imp 764 3352
all 3353
+ 827 821
= 3355 8
+ 831 830
= 3357 382
imp 3356 3358
imp 815 3359
all 3360
all 3361
spec 2417 752 2418
spec 3362 1 3363
spec 3354 743 3364
spec 3347 0 3365
mp 764 3366 882
+ 757 751
= 3368 742
+ 776 770
= 3370 782
+ 889 888
= 3372 891
imp 3371 3373
imp 764 3374
+ 803 797
= 3376 8
+ 898 897
= 3378 810
imp 3377 3379
imp 764 3380
all 3381
+ 826 820
= 3383 8
+ 907 906
= 3385 382
imp 3384 3386
imp 815 3387
all 3388
all 3389
spec 2456 751 2457
spec 3390 1 3391
spec 3382 742 3392
spec 3375 8 3393
mp 764 3394 882
+ 756 750
= 3396 741
+ 775 769
= 3398 781
+ 937 936
= 3400 939
imp 3399 3401
imp 1098 3402
+ 802 796
= 3404 8
+ 946 945
= 3406 948
imp 3405 3407
imp 1098 3408
all 3409
+ 825 819
= 3411 8
+ 957 956
= 3413 382
imp 3412 3414
imp 1111 3415
all 3416
all 3417
spec 2495 750 2496
spec 3418 54 3419
spec 3410 741 3420
spec 3403 20 3421
mp 1098 3422 1141
+ 755 749
= 3424 740
+ 774 768
= 3426 780
+ 1008 1007
= 3428 1010
imp 3427 3429
imp 764 3430
+ 801 795
= 3432 8
+ 1017 1016
= 3434 810
imp 3433 3435
imp 764 3436
all 3437
+ 824 818
= 3439 8
+ 1026 1025
= 3441 382
imp 3440 3442
imp 815 3443
all 3444
all 3445
spec 2534 749 2535
spec 3446 1 3447
spec 3438 740 3448
spec 3431 101 3449
mp 764 3450 882
+ 754 748
= 3452 739
+ 773 767
= 3454 779
+ 1054 1053
= 3456 1056
imp 3455 3457
imp 764 3458
+ 800 794
= 3460 8
+ 1063 1062
= 3462 810
imp 3461 3463
imp 764 3464
all 3465
+ 823 817
= 3467 8
+ 1072 1071
= 3469 382
imp 3468 3470
imp 815 3471
all 3472
all 3473
spec 2573 748 2574
spec 3474 1 3475
spec 3466 739 3476
spec 3459 116 3477
mp 764 3478 882
+ 1100 1099
= 3480 1102
imp 1096 3481
imp 933 3482
= 3480 948
imp 1106 3484
imp 933 3485
all 3486
= 3480 382
imp 1106 3488
imp 953 3489
all 3490
all 3491
spec 2599 54 2600
spec 3492 54 3493
spec 3487 506 3494
spec 3483 297 3495
mp 933 3496 1001
mp 1096 3497 1151
mp 3453 3479 3498
mp 3425 3451 3499
mp 3397 3423 3500
mp 3369 3395 3501
mp 3341 3367 3502
= 3326 753
= 3260 0
= 3284 2616
imp 3505 3506
imp 2615 3507
= 3267 0
= 3296 11
imp 3509 3510
imp 2620 3511
all 3512
spec 2632 3326 2633
spec 3513 759 3514
spec 3508 753 3515
mp 2613 3516 2896
+ 54 607
+ 54 621
= 3519 0
= 3519 1454
imp 641 3521
imp 1452 3522
+ 54 631
= 3524 11
imp 2621 3525
imp 1458 3526
all 3527
spec 1469 607 1470
spec 3528 1189 3529
spec 3523 1195 3530
mp 1450 3531 1539
mp 2612 3532 3192
subst 3520 1196 753 1448 3533
spec 464 607 549
subst 3505 3518 753 3534 3535
mp 3504 3517 3536
subst 3338 3339 744 3503 3537
refl 3327
law 3539
subst 3337 3327 744 3538 3540
+ 466 741
+ 734 3542
+ 51 3543
+ 3544 1195
+ 3543 1194
= 3546 743
+ 736 781
+ 466 3548
+ 3549 1205
= 3550 783
+ 51 3549
+ 3552 1209
= 3553 788
imp 3551 3554
imp 764 3555
+ 737 1975
+ 736 3557
+ 3558 1220
= 3559 8
+ 51 3558
+ 3561 1224
= 3562 810
imp 3560 3563
imp 764 3564
all 3565
+ 747 1991
+ 737 3567
+ 3568 1236
= 3569 8
+ 51 3568
+ 3571 1240
= 3572 382
imp 3570 3573
imp 815 3574
all 3575
all 3576
+ 766 2009
+ 747 3578
+ 3579 101
= 3580 8
+ 51 3579
+ 3582 848
= 3583 382
imp 3581 3584
imp 815 3585
all 3586
all 3587
all 3588
spec 864 3543 876
spec 3589 1194 3590
spec 3577 1 3591
spec 3566 743 3592
spec 3556 0 3593
mp 764 3594 882
+ 3542 1193
= 3596 742
+ 3548 1204
= 3598 782
+ 51 3548
+ 3600 1270
= 3601 891
imp 3599 3602
imp 764 3603
+ 3557 1219
= 3605 8
+ 51 3557
+ 3607 1278
= 3608 810
imp 3606 3609
imp 764 3610
all 3611
+ 3567 1235
= 3613 8
+ 51 3567
+ 3615 1287
= 3616 382
imp 3614 3617
imp 815 3618
all 3619
all 3620
+ 3578 101
= 3622 8
+ 51 3578
+ 3624 848
= 3625 382
imp 3623 3626
imp 815 3627
all 3628
all 3629
all 3630
spec 864 3542 876
spec 3631 1193 3632
spec 3621 1 3633
spec 3612 742 3634
spec 3604 8 3635
mp 764 3636 882
+ 51 781
+ 3638 1315
= 3639 939
imp 2075 3640
imp 1098 3641
+ 51 1975
+ 3643 1323
= 3644 948
imp 2082 3645
imp 1098 3646
all 3647
+ 51 1991
+ 3649 1332
= 3650 382
imp 2091 3651
imp 1111 3652
all 3653
all 3654
+ 51 2009
+ 3656 1119
= 3657 382
imp 2101 3658
imp 1111 3659
all 3660
all 3661
all 3662
spec 1134 741 1135
spec 3663 1192 3664
spec 3655 54 3665
spec 3648 741 3666
spec 3642 20 3667
mp 1098 3668 1141
mp 2073 3669 2232
mp 3597 3637 3670
mp 3547 3595 3671
= 3328 3544
+ 734 3549
= 3277 3674
+ 3674 0
= 3335 3676
imp 1453 3677
imp 3675 3678
= 3294 8
+ 3294 116
= 3681 11
imp 1459 3682
imp 3680 3683
all 3684
= 3313 8
+ 3313 20
= 3687 11
imp 340 3688
imp 3686 3689
all 3690
all 3691
spec 462 3328 549
spec 3692 20 3693
spec 3685 3544 3694
spec 3679 1195 3695
= 3277 0
+ 54 983
+ 54 1637
= 3699 0
+ 1189 759
+ 1188 758
= 3702 3543
+ 1200 777
= 3704 3549
+ 1208 786
= 3706 3552
imp 3705 3707
imp 764 3708
+ 1215 804
= 3710 8
+ 1223 808
= 3712 810
imp 3711 3713
imp 764 3714
all 3715
+ 1231 827
= 3717 8
+ 1239 831
= 3719 382
imp 3718 3720
imp 815 3721
all 3722
all 3723
spec 1258 758 1259
spec 3724 1 3725
spec 3716 3543 3726
spec 3709 0 3727
mp 764 3728 882
+ 1187 757
= 3730 3542
+ 1199 776
= 3732 3548
+ 1269 889
= 3734 3600
imp 3733 3735
imp 764 3736
+ 1214 803
= 3738 8
+ 1277 898
= 3740 810
imp 3739 3741
imp 764 3742
all 3743
+ 1230 826
= 3745 8
+ 1286 907
= 3747 382
imp 3746 3748
imp 815 3749
all 3750
all 3751
spec 1303 757 1304
spec 3752 1 3753
spec 3744 3542 3754
spec 3737 8 3755
mp 764 3756 882
+ 1314 937
= 3758 3638
imp 935 3759
imp 764 3760
+ 1322 946
= 3762 810
imp 944 3763
imp 764 3764
all 3765
+ 1331 957
= 3767 382
imp 955 3768
imp 815 3769
all 3770
all 3771
spec 1755 756 1756
spec 3772 1 3773
spec 3766 741 3774
spec 3761 20 3775
mp 764 3776 882
mp 931 3777 1154
mp 3731 3757 3778
mp 3703 3729 3779
= 983 759
= 3699 1454
imp 1638 3782
imp 1452 3783
= 1855 0
+ 54 1855
= 3786 11
imp 3785 3787
imp 1458 3788
all 3789
spec 1469 983 1470
spec 3790 1189 3791
spec 3784 759 3792
mp 1450 3793 1539
mp 3781 3794 1950
subst 3700 3701 3544 3780 3795
spec 464 983 549
subst 3697 3698 3544 3796 3797
mp 3673 3696 3798
mp 1449 3799 1631
subst 3336 3545 744 3672 3800
subst 3336 744 3327 3541 3801
mp 3333 3334 3802
intro 3803
mp 3293 3331 3804
+ 687 0
= 3806 54
imp 3807 83
all 3808
imp 3809 83
+ 54 8
= 3301 3811
imp 3812 83
all 3813
imp 3814 83
imp 3272 3815
imp 3810 3816
+ 708 0
= 3818 54
imp 3819 83
all 3820
imp 3821 83
+ 2627 0
= 3823 3811
imp 3824 83
all 3825
imp 3826 83
imp 97 3827
imp 3822 3828
all 3829
+ 838 54
+ 3831 0
= 3832 101
imp 3833 83
all 3834
imp 3835 83
+ 3831 20
+ 3837 0
= 3838 124
imp 3839 83
all 3840
imp 3841 83
imp 97 3842
imp 3836 3843
all 3844
all 3845
spec 133 601 549
spec 3846 54 3847
spec 3830 3326 3848
spec 3817 297 3849
mp 619 3850 549
mp 3265 3851 549
mp 3289 3805 3852
mp 3282 3283 3853
intro 3854
mp 3266 3276 3855
mp 625 3259 3856
intro 3857
= 507 8
imp 3859 83
all 3860
imp 3861 83
imp 3862 83
= 11 54
imp 3864 83
all 3865
imp 3866 83
imp 3863 3867
spec 495 54 549
spec 3868 601 3869
mp 614 3870 549
mp 619 3858 3871
mp 608 549 3872
intro 3873
= 116 54
= 20 101
+ 297 116
+ 54 3877
+ 3878 101
+ 3879 473
s 3880
+ 3881 0
= 3882 3880
imp 3883 83
all 3884
imp 3885 83
+ 54 476
+ 3887 20
+ 3888 297
spec 161 3889 549
+ 297 609
+ 3891 116
+ 3892 3260
+ 3893 0
= 3894 3880
imp 3895 83
all 3896
imp 3897 83
= 3882 3893
imp 3899 83
all 3900
imp 3901 83
+ 54 474
+ 3903 116
+ 3904 653
s 3905
+ 3906 0
+ 473 687
+ 3908 297
+ 3909 3267
= 3907 3910
imp 3911 83
all 3912
imp 3913 83
+ 3910 0
= 3915 8
imp 3916 83
all 3917
imp 3918 83
= 3907 8
imp 3920 83
all 3921
imp 3922 83
imp 3919 3923
imp 3914 3924
+ 653 473
+ 54 3926
+ 3927 297
+ 3928 707
s 3929
+ 3930 0
= 3931 20
imp 3932 83
all 3933
imp 3934 83
= 3931 8
imp 3936 83
all 3937
imp 3938 83
imp 97 3939
imp 3935 3940
all 3941
+ 116 601
+ 3943 101
+ 3944 3326
s 3889
spec 114 3946 549
spec 3942 3945 3947
spec 3925 3889 3948
+ 3946 1
= 3950 3945
spec 3900 1 549
+ 3881 1
= 3953 0
+ 792 739
+ 765 3955
+ 735 3956
+ 734 3957
+ 51 3958
= 0 3893
= 3893 0
+ 792 754
+ 765 3962
+ 466 3963
+ 734 3964
+ 51 3965
+ 3966 753
+ 3965 752
= 3968 3958
+ 738 773
+ 792 3970
+ 736 3971
+ 466 3972
+ 3973 771
+ 738 779
+ 792 3975
+ 765 3976
+ 466 3977
= 3974 3978
+ 51 3973
+ 3980 785
+ 51 3978
= 3981 3982
imp 3979 3983
imp 764 3984
+ 772 800
+ 738 3986
+ 737 3987
+ 736 3988
+ 3989 798
= 3990 8
+ 51 3989
+ 3992 807
= 3993 810
imp 3991 3994
imp 764 3995
all 3996
+ 799 823
+ 772 3998
+ 747 3999
+ 737 4000
+ 4001 821
= 4002 8
+ 51 4001
+ 4004 830
= 4005 382
imp 4003 4006
imp 815 4007
all 4008
all 4009
+ 822 2403
+ 799 4011
+ 766 4012
+ 747 4013
+ 4014 101
= 4015 8
+ 51 4014
+ 4017 848
= 4018 382
imp 4016 4019
imp 815 4020
all 4021
all 4022
all 4023
spec 864 3965 876
spec 4024 752 4025
spec 4010 1 4026
spec 3997 3958 4027
spec 3985 0 4028
mp 764 4029 882
+ 3964 751
= 4031 3957
+ 3972 770
= 4033 3977
+ 51 3972
+ 4035 888
+ 51 3977
= 4036 4037
imp 4034 4038
imp 764 4039
+ 3988 797
= 4041 8
+ 51 3988
+ 4043 897
= 4044 810
imp 4042 4045
imp 764 4046
all 4047
+ 4000 820
= 4049 8
+ 51 4000
+ 4051 906
= 4052 382
imp 4050 4053
imp 815 4054
all 4055
all 4056
+ 4013 101
= 4058 8
+ 51 4013
+ 4060 848
= 4061 382
imp 4059 4062
imp 815 4063
all 4064
all 4065
all 4066
spec 864 3964 876
spec 4067 751 4068
spec 4057 1 4069
spec 4048 3957 4070
spec 4040 8 4071
mp 764 4072 882
+ 3963 750
= 4074 3956
+ 3971 769
= 4076 3976
+ 51 3971
+ 4078 936
+ 55 3976
= 4079 4080
imp 4077 4081
imp 1098 4082
+ 3987 796
= 4084 8
+ 51 3987
+ 4086 945
= 4087 948
imp 4085 4088
imp 1098 4089
all 4090
+ 3999 819
= 4092 8
+ 51 3999
+ 4094 956
= 4095 382
imp 4093 4096
imp 1111 4097
all 4098
all 4099
+ 4012 101
= 4101 8
+ 51 4012
+ 4103 1119
= 4104 382
imp 4102 4105
imp 1111 4106
all 4107
all 4108
all 4109
spec 1134 3963 1135
spec 4110 750 4111
spec 4100 54 4112
spec 4091 3956 4113
spec 4083 20 4114
mp 1098 4115 1141
+ 3962 749
= 4117 3955
+ 3970 768
= 4119 3975
+ 55 3970
+ 4121 1007
+ 55 3975
= 4122 4123
imp 4120 4124
imp 933 4125
+ 3986 795
= 4127 8
+ 55 3986
+ 4129 1016
= 4130 948
imp 4128 4131
imp 933 4132
all 4133
+ 3998 818
= 4135 8
+ 55 3998
+ 4137 1025
= 4138 382
imp 4136 4139
imp 953 4140
all 4141
all 4142
+ 4011 101
= 4144 8
+ 55 4011
+ 4146 848
= 4147 382
imp 4145 4148
imp 953 4149
all 4150
all 4151
all 4152
spec 982 3962 995
spec 4153 749 4154
spec 4143 54 4155
spec 4134 3955 4156
spec 4126 101 4157
mp 933 4158 1001
+ 55 773
+ 4160 1053
+ 55 779
= 4161 4162
imp 3455 4163
imp 933 4164
+ 55 800
+ 4166 1062
= 4167 948
imp 3461 4168
imp 933 4169
all 4170
+ 55 823
+ 4172 1071
= 4173 382
imp 3468 4174
imp 953 4175
all 4176
all 4177
+ 55 2403
+ 4179 848
= 4180 382
imp 2565 4181
imp 953 4182
all 4183
all 4184
all 4185
spec 982 754 995
spec 4186 748 4187
spec 4178 54 4188
spec 4171 739 4189
spec 4165 116 4190
mp 933 4191 1001
mp 3453 4192 3498
mp 4118 4159 4193
mp 4075 4116 4194
mp 4032 4073 4195
mp 3969 4030 4196
= 3944 3966
+ 734 3973
= 3892 4199
+ 4199 0
= 3893 4201
imp 3505 4202
imp 4200 4203
= 3909 8
= 3910 11
imp 3509 4206
imp 4205 4207
all 4208
+ 653 708
+ 4210 473
= 4211 8
+ 4211 20
= 4213 11
imp 340 4214
imp 4212 4215
all 4216
all 4217
spec 462 3944 549
spec 4218 3326 4219
spec 4209 3966 4220
spec 4204 753 4221
= 3892 0
+ 736 3962
+ 466 4224
+ 734 4225
+ 51 4226
+ 765 1191
+ 466 4228
+ 734 4229
+ 51 4230
+ 4227 4231
+ 4226 4230
= 4233 3965
+ 737 3970
+ 736 4235
+ 466 4236
+ 792 1202
+ 736 4238
+ 466 4239
+ 4237 4240
= 4241 3973
+ 51 4237
+ 51 4240
+ 4243 4244
= 4245 3980
imp 4242 4246
imp 764 4247
+ 747 3986
+ 737 4249
+ 736 4250
+ 738 1217
+ 737 4252
+ 736 4253
+ 4251 4254
= 4255 8
+ 51 4251
+ 51 4254
+ 4257 4258
= 4259 810
imp 4256 4260
imp 764 4261
all 4262
+ 766 3998
+ 747 4264
+ 737 4265
+ 772 1233
+ 747 4267
+ 737 4268
+ 4266 4269
= 4270 8
+ 51 4266
+ 51 4269
+ 4272 4273
= 4274 382
imp 4271 4275
imp 815 4276
all 4277
all 4278
+ 793 4011
+ 766 4280
+ 747 4281
+ 4282 101
= 4283 8
+ 51 4282
+ 4285 848
= 4286 382
imp 4284 4287
imp 815 4288
all 4289
all 4290
all 4291
spec 864 4226 876
spec 4292 4230 4293
spec 4279 1 4294
spec 4263 3965 4295
spec 4248 0 4296
mp 764 4297 882
+ 4225 4229
= 4299 3964
+ 4236 4239
= 4301 3972
+ 51 4236
+ 51 4239
+ 4303 4304
= 4305 4035
imp 4302 4306
imp 764 4307
+ 4250 4253
= 4309 8
+ 51 4250
+ 51 4253
+ 4311 4312
= 4313 810
imp 4310 4314
imp 764 4315
all 4316
+ 4265 4268
= 4318 8
+ 51 4265
+ 51 4268
+ 4320 4321
= 4322 382
imp 4319 4323
imp 815 4324
all 4325
all 4326
+ 4281 101
= 4328 8
+ 51 4281
+ 4330 848
= 4331 382
imp 4329 4332
imp 815 4333
all 4334
all 4335
all 4336
spec 864 4225 876
spec 4337 4229 4338
spec 4327 1 4339
spec 4317 3964 4340
spec 4308 8 4341
mp 764 4342 882
+ 4224 4228
= 4344 3963
+ 4235 4238
= 4346 3971
+ 51 4235
+ 51 4238
+ 4348 4349
= 4350 4078
imp 4347 4351
imp 764 4352
+ 4249 4252
= 4354 8
+ 51 4249
+ 51 4252
+ 4356 4357
= 4358 810
imp 4355 4359
imp 764 4360
all 4361
+ 4264 4267
= 4363 8
+ 51 4264
+ 51 4267
+ 4365 4366
= 4367 382
imp 4364 4368
imp 815 4369
all 4370
all 4371
+ 4280 101
= 4373 8
+ 51 4280
+ 4375 848
= 4376 382
imp 4374 4377
imp 815 4378
all 4379
all 4380
all 4381
spec 864 4224 876
spec 4382 4228 4383
spec 4372 1 4384
spec 4362 3963 4385
spec 4353 20 4386
mp 764 4387 882
+ 3962 1191
= 4389 3962
+ 3970 1202
= 4391 3970
+ 51 3970
+ 55 1202
+ 4393 4394
= 4395 4121
imp 4392 4396
imp 1098 4397
+ 3986 1217
= 4399 8
+ 51 3986
+ 55 1217
+ 4401 4402
= 4403 948
imp 4400 4404
imp 1098 4405
all 4406
+ 3998 1233
= 4408 8
+ 51 3998
+ 55 1233
+ 4410 4411
= 4412 382
imp 4409 4413
imp 1111 4414
all 4415
all 4416
+ 51 4011
+ 4418 1119
= 4419 382
imp 4145 4420
imp 1111 4421
all 4422
all 4423
all 4424
spec 1134 3962 1135
spec 4425 1191 4426
spec 4417 54 4427
spec 4407 3962 4428
spec 4398 101 4429
mp 1098 4430 1141
+ 4160 1388
= 4432 4160
imp 2544 4433
imp 933 4434
+ 4166 1395
= 4436 948
imp 2550 4437
imp 933 4438
all 4439
+ 4172 1403
= 4441 382
imp 2557 4442
imp 953 4443
all 4444
all 4445
spec 4186 1190 4187
spec 4446 54 4447
spec 4440 754 4448
spec 4435 116 4449
mp 933 4450 1001
mp 2542 4451 2606
mp 4390 4431 4452
mp 4345 4388 4453
mp 4300 4343 4454
mp 4234 4298 4455
= 101 4231
= 3943 4227
+ 734 4237
= 3891 4459
+ 4459 0
= 3892 4461
imp 1459 4462
imp 4460 4463
= 3908 8
= 297 0
= 3909 11
imp 4466 4467
imp 4465 4468
all 4469
= 4210 8
+ 4210 20
= 4472 11
imp 340 4473
imp 4471 4474
all 4475
all 4476
spec 462 3943 549
spec 4477 101 4478
spec 4470 4227 4479
spec 4464 4231 4480
= 3891 0
+ 792 1190
+ 736 4483
+ 466 4484
+ 734 4485
+ 51 4486
+ 4487 759
+ 4486 758
= 4489 4226
+ 738 1201
+ 737 4491
+ 736 4492
+ 466 4493
+ 4494 777
= 4495 4237
+ 51 4494
+ 4497 786
= 4498 4243
imp 4496 4499
imp 764 4500
+ 772 1216
+ 747 4502
+ 737 4503
+ 736 4504
+ 4505 804
= 4506 8
+ 51 4505
+ 4508 808
= 4509 810
imp 4507 4510
imp 764 4511
all 4512
+ 799 1232
+ 766 4514
+ 747 4515
+ 737 4516
+ 4517 827
= 4518 8
+ 51 4517
+ 4520 831
= 4521 382
imp 4519 4522
imp 815 4523
all 4524
all 4525
+ 822 2922
+ 793 4527
+ 766 4528
+ 747 4529
+ 4530 101
= 4531 8
+ 51 4530
+ 4533 848
= 4534 382
imp 4532 4535
imp 815 4536
all 4537
all 4538
all 4539
spec 864 4486 876
spec 4540 758 4541
spec 4526 1 4542
spec 4513 4226 4543
spec 4501 0 4544
mp 764 4545 882
+ 4485 757
= 4547 4225
+ 4493 776
= 4549 4236
+ 51 4493
+ 4551 889
= 4552 4303
imp 4550 4553
imp 764 4554
+ 4504 803
= 4556 8
+ 51 4504
+ 4558 898
= 4559 810
imp 4557 4560
imp 764 4561
all 4562
+ 4516 826
= 4564 8
+ 51 4516
+ 4566 907
= 4567 382
imp 4565 4568
imp 815 4569
all 4570
all 4571
+ 4529 101
= 4573 8
+ 51 4529
+ 4575 848
= 4576 382
imp 4574 4577
imp 815 4578
all 4579
all 4580
all 4581
spec 864 4485 876
spec 4582 757 4583
spec 4572 1 4584
spec 4563 4225 4585
spec 4555 8 4586
mp 764 4587 882
+ 4484 756
= 4589 4224
+ 4492 775
= 4591 4235
+ 51 4492
+ 4593 937
= 4594 4348
imp 4592 4595
imp 764 4596
+ 4503 802
= 4598 8
+ 51 4503
+ 4600 946
= 4601 810
imp 4599 4602
imp 764 4603
all 4604
+ 4515 825
= 4606 8
+ 51 4515
+ 4608 957
= 4609 382
imp 4607 4610
imp 815 4611
all 4612
all 4613
+ 4528 101
= 4615 8
+ 51 4528
+ 4617 848
= 4618 382
imp 4616 4619
imp 815 4620
all 4621
all 4622
all 4623
spec 864 4484 876
spec 4624 756 4625
spec 4614 1 4626
spec 4605 4224 4627
spec 4597 20 4628
mp 764 4629 882
+ 4483 755
= 4631 3962
+ 4491 774
= 4633 3970
+ 51 4491
+ 4635 1008
= 4636 4393
imp 4634 4637
imp 764 4638
+ 4502 801
= 4640 8
+ 51 4502
+ 4642 1017
= 4643 810
imp 4641 4644
imp 764 4645
all 4646
+ 4514 824
= 4648 8
+ 51 4514
+ 4650 1026
= 4651 382
imp 4649 4652
imp 815 4653
all 4654
all 4655
+ 4527 101
= 4657 8
+ 51 4527
+ 4659 848
= 4660 382
imp 4658 4661
imp 815 4662
all 4663
all 4664
all 4665
spec 864 4483 876
spec 4666 755 4667
spec 4656 1 4668
spec 4647 3962 4669
spec 4639 101 4670
mp 764 4671 882
+ 1190 754
= 4673 754
+ 1201 773
= 4675 773
+ 55 1201
+ 4677 1054
= 4678 4160
imp 4676 4679
imp 933 4680
+ 1216 800
= 4682 8
+ 55 1216
+ 4684 1063
= 4685 948
imp 4683 4686
imp 933 4687
all 4688
+ 1232 823
= 4690 8
+ 55 1232
+ 4692 1072
= 4693 382
imp 4691 4694
imp 953 4695
all 4696
all 4697
+ 55 2922
+ 4699 848
= 4700 382
imp 3084 4701
imp 953 4702
all 4703
all 4704
all 4705
spec 982 1190 995
spec 4706 754 4707
spec 4698 54 4708
spec 4689 754 4709
spec 4681 116 4710
mp 933 4711 1001
+ 1415 1100
= 4713 1100
imp 1098 4714
imp 1098 4715
= 4713 948
imp 2843 4717
imp 1098 4718
all 4719
= 4713 382
imp 2843 4721
imp 1111 4722
all 4723
all 4724
+ 1415 1119
= 4726 382
imp 2853 4727
imp 1111 4728
all 4729
all 4730
all 4731
spec 1134 1 1135
spec 4732 54 4733
spec 4725 54 4734
spec 4720 54 4735
spec 4716 297 4736
mp 1098 4737 1141
mp 1098 4738 1141
mp 4674 4712 4739
mp 4632 4672 4740
mp 4590 4630 4741
mp 4548 4588 4742
mp 4490 4546 4743
= 116 4487
+ 734 4494
= 297 4746
+ 4746 0
= 3891 4748
imp 2637 4749
imp 4747 4750
= 473 8
= 687 0
= 3908 11
imp 4753 4754
imp 4752 4755
all 4756
+ 653 20
= 4758 11
imp 340 4759
imp 2878 4760
all 4761
all 4762
spec 462 116 549
spec 4763 601 4764
spec 4757 4487 4765
spec 4751 759 4766
= 0 4746
= 4746 0
spec 6 116 549
+ 1 4486
+ 1 4494
= 4772 5
= 4494 0
+ 1 4485
+ 1 4493
= 4776 5
= 4493 0
+ 1 4484
+ 1 4492
= 4780 5
= 4492 0
+ 1 4483
+ 1 4491
= 4784 5
= 4491 0
+ 116 1
add0 116
law 4788
+ 116 1190
+ 297 1201
= 4791 538
refl 4790
law 4793
subst 4792 1190 1 1575 4794
= 4491 1579
spec 56 116 549
refl 4483
law 4798
subst 4796 792 116 4797 4799
subst 4786 4790 4787 4795 4800
subst 4786 4787 116 4789 4801
refl 4783
law 4803
subst 4785 4483 116 4802 4804
+ 0 4491
= 4492 4806
refl 4484
law 4808
subst 4807 736 1 1592 4809
subst 4782 4783 631 4805 4810
subst 4782 631 116 4770 4811
refl 4779
law 4813
subst 4781 4484 116 4812 4814
+ 0 4492
= 4493 4816
refl 4485
law 4818
subst 4817 466 1 1922 4819
subst 4778 4779 631 4815 4820
subst 4778 631 116 4770 4821
refl 4775
law 4823
subst 4777 4485 116 4822 4824
+ 0 4493
= 4494 4826
refl 4486
law 4828
subst 4827 734 1 1614 4829
subst 4774 4775 631 4825 4830
subst 4774 631 116 4770 4831
refl 4771
law 4833
subst 4773 4486 116 4832 4834
+ 0 4494
= 4746 4836
refl 4487
law 4838
subst 4837 51 1 1625 4839
subst 4769 4771 631 4835 4840
subst 4769 631 116 4770 4841
subst 4768 4487 116 4842 4839
mp 4745 4767 4843
mp 2613 4844 2896
subst 4482 4488 4227 4744 4845
mp 4458 4481 4846
+ 734 4240
= 0 4848
= 4848 0
spec 6 101 549
+ 1 4230
+ 1 4240
= 4853 5
= 4240 0
+ 1 4229
+ 1 4239
= 4857 5
= 4239 0
+ 1 4228
+ 1 4238
= 4861 5
= 4238 0
+ 101 1
add0 101
law 4865
+ 101 1191
+ 116 1202
= 4868 117
refl 4867
law 4870
subst 4869 1191 1 1586 4871
= 4238 1590
spec 56 101 549
refl 4228
law 4875
subst 4873 765 101 4874 4876
subst 4863 4867 4864 4872 4877
subst 4863 4864 101 4866 4878
refl 4860
law 4880
subst 4862 4228 101 4879 4881
+ 0 4238
= 4239 4883
refl 4229
law 4885
subst 4884 466 1 1922 4886
subst 4859 4860 621 4882 4887
subst 4859 621 101 4851 4888
refl 4856
law 4890
subst 4858 4229 101 4889 4891
+ 0 4239
= 4240 4893
refl 4230
law 4895
subst 4894 734 1 1614 4896
subst 4855 4856 621 4892 4897
subst 4855 621 101 4851 4898
refl 4852
law 4900
subst 4854 4230 101 4899 4901
+ 0 4240
= 4848 4903
refl 4231
law 4905
subst 4904 51 1 1625 4906
subst 4850 4852 621 4902 4907
subst 4850 621 101 4851 4908
subst 4849 4231 101 4909 4906
mp 4457 4847 4910
subst 4223 4232 3966 4456 4911
mp 4198 4222 4912
mp 3504 4913 3536
subst 3961 3967 3959 4197 4914
refl 3945
law 4916
subst 3960 3945 3959 4915 4917
+ 3959 1960
+ 3958 1959
= 4920 3958
+ 3978 1965
= 4922 3978
+ 3982 1968
= 4924 3982
imp 4923 4925
imp 764 4926
+ 772 1973
+ 738 4928
+ 792 4929
+ 736 4930
+ 4931 1979
= 4932 8
+ 51 4931
+ 4934 1983
= 4935 810
imp 4933 4936
imp 764 4937
all 4938
+ 799 1989
+ 772 4940
+ 738 4941
+ 737 4942
+ 4943 1995
= 4944 8
+ 51 4943
+ 4946 1999
= 4947 382
imp 4945 4948
imp 815 4949
all 4950
all 4951
+ 822 2007
+ 799 4953
+ 772 4954
+ 747 4955
+ 4956 101
= 4957 8
+ 51 4956
+ 4959 848
= 4960 382
imp 4958 4961
imp 815 4962
all 4963
all 4964
all 4965
spec 864 3958 876
spec 4966 1959 4967
spec 4952 1 4968
spec 4939 3958 4969
spec 4927 0 4970
mp 764 4971 882
+ 3957 1958
= 4973 3957
+ 3977 1964
= 4975 3977
+ 4037 2032
= 4977 4037
imp 4976 4978
imp 764 4979
+ 4930 1978
= 4981 8
+ 51 4930
+ 4983 2040
= 4984 810
imp 4982 4985
imp 764 4986
all 4987
+ 4942 1994
= 4989 8
+ 51 4942
+ 4991 2049
= 4992 382
imp 4990 4993
imp 815 4994
all 4995
all 4996
+ 4955 101
= 4998 8
+ 51 4955
+ 5000 848
= 5001 382
imp 4999 5002
imp 815 5003
all 5004
all 5005
all 5006
spec 864 3957 876
spec 5007 1958 5008
spec 4997 1 5009
spec 4988 3957 5010
spec 4980 8 5011
mp 764 5012 882
+ 3956 1192
= 5014 3956
+ 3976 1203
= 5016 3976
+ 4080 2076
= 5018 4080
imp 5017 5019
imp 933 5020
+ 4929 1218
= 5022 8
+ 55 4929
+ 5024 2084
= 5025 948
imp 5023 5026
imp 933 5027
all 5028
+ 4941 1234
= 5030 8
+ 55 4941
+ 5032 2093
= 5033 382
imp 5031 5034
imp 953 5035
all 5036
all 5037
+ 4954 101
= 5039 8
+ 55 4954
+ 5041 848
= 5042 382
imp 5040 5043
imp 953 5044
all 5045
all 5046
all 5047
spec 982 3956 995
spec 5048 1192 5049
spec 5038 54 5050
spec 5029 3956 5051
spec 5021 20 5052
mp 933 5053 1001
+ 3955 1191
= 5055 3955
+ 3975 1202
= 5057 3975
+ 4123 1357
= 5059 4123
imp 5058 5060
imp 933 5061
+ 4928 1217
= 5063 8
+ 55 4928
+ 5065 1364
= 5066 948
imp 5064 5067
imp 933 5068
all 5069
+ 4940 1233
= 5071 8
+ 55 4940
+ 5073 1372
= 5074 382
imp 5072 5075
imp 953 5076
all 5077
all 5078
+ 4953 101
= 5080 8
+ 55 4953
+ 5082 848
= 5083 382
imp 5081 5084
imp 953 5085
all 5086
all 5087
all 5088
spec 982 3955 995
spec 5089 1191 5090
spec 5079 54 5091
spec 5070 3955 5092
spec 5062 101 5093
mp 933 5094 1001
+ 4162 1388
= 5096 4162
imp 2160 5097
imp 933 5098
+ 55 1973
+ 5100 1395
= 5101 948
imp 2166 5102
imp 933 5103
all 5104
+ 55 1989
+ 5106 1403
= 5107 382
imp 2174 5108
imp 953 5109
all 5110
all 5111
+ 55 2007
+ 5113 848
= 5114 382
imp 2183 5115
imp 953 5116
all 5117
all 5118
all 5119
spec 982 739 995
spec 5120 1190 5121
spec 5112 54 5122
spec 5105 739 5123
spec 5099 116 5124
mp 933 5125 1001
mp 2158 5126 2230
mp 5056 5095 5127
mp 5015 5054 5128
mp 4974 5013 5129
mp 4921 4972 5130
= 3946 3959
+ 734 3978
= 3881 5133
+ 5133 0
= 3953 5135
imp 2240 5136
imp 5134 5137
= 3906 8
+ 3906 1
= 5140 11
imp 2240 5141
imp 5139 5142
all 5143
= 3930 8
+ 3930 20
= 5146 11
imp 340 5147
imp 5145 5148
all 5149
all 5150
spec 462 3946 549
spec 5151 1 5152
spec 5144 3959 5153
spec 5138 1960 5154
= 3881 0
+ 54 3889
+ 54 3880
= 5158 0
+ 735 3963
+ 734 5160
+ 51 5161
+ 1189 5162
+ 1188 5161
= 5164 3958
+ 765 3971
+ 466 5166
+ 1200 5167
= 5168 3978
+ 51 5167
+ 1208 5170
= 5171 3982
imp 5169 5172
imp 764 5173
+ 792 3987
+ 736 5175
+ 1215 5176
= 5177 8
+ 51 5176
+ 1223 5179
= 5180 810
imp 5178 5181
imp 764 5182
all 5183
+ 738 3999
+ 737 5185
+ 1231 5186
= 5187 8
+ 51 5186
+ 1239 5189
= 5190 382
imp 5188 5191
imp 815 5192
all 5193
all 5194
spec 1258 5161 1259
spec 5195 1 5196
spec 5184 3958 5197
spec 5174 0 5198
mp 764 5199 882
+ 1187 5160
= 5201 3957
+ 1199 5166
= 5203 3977
+ 51 5166
+ 1269 5205
= 5206 4037
imp 5204 5207
imp 764 5208
+ 1214 5175
= 5210 8
+ 51 5175
+ 1277 5212
= 5213 810
imp 5211 5214
imp 764 5215
all 5216
+ 1230 5185
= 5218 8
+ 51 5185
+ 1286 5220
= 5221 382
imp 5219 5222
imp 815 5223
all 5224
all 5225
spec 1303 5160 1304
spec 5226 1 5227
spec 5217 3957 5228
spec 5209 8 5229
mp 764 5230 882
+ 750 3963
= 5232 3956
+ 769 3971
= 5234 3976
+ 55 3971
+ 1314 5236
= 5237 4080
imp 5235 5238
imp 1098 5239
+ 796 3987
= 5241 8
+ 55 3987
+ 1322 5243
= 5244 948
imp 5242 5245
imp 1098 5246
all 5247
+ 819 3999
= 5249 8
+ 55 3999
+ 1331 5251
= 5252 382
imp 5250 5253
imp 1111 5254
all 5255
all 5256
spec 1346 3963 1347
spec 5257 54 5258
spec 5248 3956 5259
spec 5240 20 5260
mp 1098 5261 1141
+ 749 3962
= 5263 3955
+ 768 3970
= 5265 3975
+ 1007 4121
= 5267 4123
imp 5266 5268
imp 1098 5269
+ 795 3986
= 5271 8
+ 1016 4129
= 5273 948
imp 5272 5274
imp 1098 5275
all 5276
+ 818 3998
= 5278 8
+ 1025 4137
= 5280 382
imp 5279 5281
imp 1111 5282
all 5283
all 5284
+ 1035 1119
= 5286 382
imp 1034 5287
imp 1111 5288
all 5289
all 5290
all 5291
spec 1134 749 1135
spec 5292 3962 5293
spec 5285 54 5294
spec 5277 3955 5295
spec 5270 101 5296
mp 1098 5297 1141
+ 1053 4160
= 5299 4162
imp 1052 5300
imp 1098 5301
+ 1062 4166
= 5303 948
imp 1061 5304
imp 1098 5305
all 5306
+ 1071 4172
= 5308 382
imp 1070 5309
imp 1111 5310
all 5311
all 5312
+ 1081 1119
= 5314 382
imp 1080 5315
imp 1111 5316
all 5317
all 5318
all 5319
spec 1134 748 1135
spec 5320 754 5321
spec 5313 54 5322
spec 5307 739 5323
spec 5302 116 5324
mp 1098 5325 1141
mp 1050 5326 1152
mp 5264 5298 5327
mp 5233 5262 5328
mp 5202 5231 5329
mp 5165 5200 5330
= 3889 5162
= 3880 0
= 5158 1454
imp 5333 5334
imp 1452 5335
= 3905 0
+ 54 3905
= 5338 11
imp 5337 5339
imp 1458 5340
all 5341
spec 1469 3889 1470
spec 5342 1189 5343
spec 5336 5162 5344
mp 1450 5345 1539
+ 792 748
+ 765 5347
+ 735 5348
+ 734 5349
+ 51 5350
+ 5351 1644
+ 5350 1643
= 5353 5161
+ 738 767
+ 792 5355
+ 765 5356
+ 466 5357
+ 5358 1652
= 5359 5167
+ 51 5358
+ 5361 1655
= 5362 5170
imp 5360 5363
imp 764 5364
+ 772 794
+ 738 5366
+ 792 5367
+ 736 5368
+ 5369 1664
= 5370 8
+ 51 5369
+ 5372 1667
= 5373 810
imp 5371 5374
imp 764 5375
all 5376
+ 799 817
+ 772 5378
+ 738 5379
+ 737 5380
+ 5381 1677
= 5382 8
+ 51 5381
+ 5384 1680
= 5385 382
imp 5383 5386
imp 815 5387
all 5388
all 5389
+ 822 840
+ 799 5391
+ 772 5392
+ 747 5393
+ 5394 101
= 5395 8
+ 51 5394
+ 5397 848
= 5398 382
imp 5396 5399
imp 815 5400
all 5401
all 5402
all 5403
spec 864 5350 876
spec 5404 1643 5405
spec 5390 1 5406
spec 5377 5161 5407
spec 5365 0 5408
mp 764 5409 882
+ 5349 1642
= 5411 5160
+ 5357 1651
= 5413 5166
+ 51 5357
+ 5415 1696
= 5416 5205
imp 5414 5417
imp 764 5418
+ 5368 1663
= 5420 8
+ 51 5368
+ 5422 1703
= 5423 810
imp 5421 5424
imp 764 5425
all 5426
+ 5380 1676
= 5428 8
+ 51 5380
+ 5430 1711
= 5431 382
imp 5429 5432
imp 815 5433
all 5434
all 5435
+ 5393 101
= 5437 8
+ 51 5393
+ 5439 848
= 5440 382
imp 5438 5441
imp 815 5442
all 5443
all 5444
all 5445
spec 864 5349 876
spec 5446 1642 5447
spec 5436 1 5448
spec 5427 5160 5449
spec 5419 8 5450
mp 764 5451 882
+ 5348 1641
= 5453 3963
+ 5356 1650
= 5455 3971
+ 55 5356
+ 5457 1727
= 5458 5236
imp 5456 5459
imp 933 5460
+ 5367 1662
= 5462 8
+ 55 5367
+ 5464 1734
= 5465 948
imp 5463 5466
imp 933 5467
all 5468
+ 5379 1675
= 5470 8
+ 55 5379
+ 5472 1742
= 5473 382
imp 5471 5474
imp 953 5475
all 5476
all 5477
+ 5392 101
= 5479 8
+ 55 5392
+ 5481 848
= 5482 382
imp 5480 5483
imp 953 5484
all 5485
all 5486
all 5487
spec 982 5348 995
spec 5488 1641 5489
spec 5478 54 5490
spec 5469 3963 5491
spec 5461 20 5492
mp 933 5493 1001
+ 5347 1640
= 5495 3962
+ 5355 1649
= 5497 3970
+ 55 5355
+ 5499 1766
= 5500 4121
imp 5498 5501
imp 933 5502
+ 5366 1661
= 5504 8
+ 55 5366
+ 5506 1773
= 5507 948
imp 5505 5508
imp 933 5509
all 5510
+ 5378 1674
= 5512 8
+ 55 5378
+ 5514 1781
= 5515 382
imp 5513 5516
imp 953 5517
all 5518
all 5519
+ 5391 101
= 5521 8
+ 55 5391
+ 5523 848
= 5524 382
imp 5522 5525
imp 953 5526
all 5527
all 5528
all 5529
spec 982 5347 995
spec 5530 1640 5531
spec 5520 54 5532
spec 5511 3962 5533
spec 5503 101 5534
mp 933 5535 1001
+ 55 767
+ 5537 1797
= 5538 4160
imp 1796 5539
imp 933 5540
+ 55 794
+ 5542 1804
= 5543 948
imp 1803 5544
imp 933 5545
all 5546
+ 55 817
+ 5548 1812
= 5549 382
imp 1811 5550
imp 953 5551
all 5552
all 5553
+ 55 840
+ 5555 848
= 5556 382
imp 1080 5557
imp 953 5558
all 5559
all 5560
all 5561
spec 982 748 995
spec 5562 1639 5563
spec 5554 54 5564
spec 5547 754 5565
spec 5541 116 5566
mp 933 5567 1001
mp 1794 5568 1843
mp 5496 5536 5569
mp 5454 5494 5570
mp 5412 5452 5571
mp 5354 5410 5572
= 3888 5351
+ 734 5358
= 3879 5575
+ 5575 0
= 3880 5577
imp 1850 5578
imp 5576 5579
= 3904 8
= 3905 11
imp 1854 5582
imp 5581 5583
all 5584
= 3928 8
+ 3928 20
= 5587 11
imp 340 5588
imp 5586 5589
all 5590
all 5591
spec 462 3888 549
spec 5592 297 5593
spec 5585 5351 5594
spec 5580 1644 5595
= 3879 0
+ 466 5348
+ 734 5598
+ 51 5599
+ 5600 1195
+ 5599 1194
= 5602 5350
+ 736 5356
+ 466 5604
+ 5605 1205
= 5606 5358
+ 51 5605
+ 5608 1209
= 5609 5361
imp 5607 5610
imp 764 5611
+ 737 5367
+ 736 5613
+ 5614 1220
= 5615 8
+ 51 5614
+ 5617 1224
= 5618 810
imp 5616 5619
imp 764 5620
all 5621
+ 747 5379
+ 737 5623
+ 5624 1236
= 5625 8
+ 51 5624
+ 5627 1240
= 5628 382
imp 5626 5629
imp 815 5630
all 5631
all 5632
+ 766 5392
+ 747 5634
+ 5635 101
= 5636 8
+ 51 5635
+ 5638 848
= 5639 382
imp 5637 5640
imp 815 5641
all 5642
all 5643
all 5644
spec 864 5599 876
spec 5645 1194 5646
spec 5633 1 5647
spec 5622 5350 5648
spec 5612 0 5649
mp 764 5650 882
+ 5598 1193
= 5652 5349
+ 5604 1204
= 5654 5357
+ 51 5604
+ 5656 1270
= 5657 5415
imp 5655 5658
imp 764 5659
+ 5613 1219
= 5661 8
+ 51 5613
+ 5663 1278
= 5664 810
imp 5662 5665
imp 764 5666
all 5667
+ 5623 1235
= 5669 8
+ 51 5623
+ 5671 1287
= 5672 382
imp 5670 5673
imp 815 5674
all 5675
all 5676
+ 5634 101
= 5678 8
+ 51 5634
+ 5680 848
= 5681 382
imp 5679 5682
imp 815 5683
all 5684
all 5685
all 5686
spec 864 5598 876
spec 5687 1193 5688
spec 5677 1 5689
spec 5668 5349 5690
spec 5660 8 5691
mp 764 5692 882
+ 5348 1192
= 5694 5348
+ 5356 1203
= 5696 5356
+ 51 5356
+ 5698 1315
= 5699 5457
imp 5697 5700
imp 1098 5701
+ 5367 1218
= 5703 8
+ 51 5367
+ 5705 1323
= 5706 948
imp 5704 5707
imp 1098 5708
all 5709
+ 5379 1234
= 5711 8
+ 51 5379
+ 5713 1332
= 5714 382
imp 5712 5715
imp 1111 5716
all 5717
all 5718
+ 51 5392
+ 5720 1119
= 5721 382
imp 5480 5722
imp 1111 5723
all 5724
all 5725
all 5726
spec 1134 5348 1135
spec 5727 1192 5728
spec 5719 54 5729
spec 5710 5348 5730
spec 5702 20 5731
mp 1098 5732 1141
+ 5347 1191
= 5734 5347
+ 5355 1202
= 5736 5355
+ 5499 1357
= 5738 5499
imp 5737 5739
imp 933 5740
+ 5366 1217
= 5742 8
+ 5506 1364
= 5744 948
imp 5743 5745
imp 933 5746
all 5747
+ 5378 1233
= 5749 8
+ 5514 1372
= 5751 382
imp 5750 5752
imp 953 5753
all 5754
all 5755
spec 5530 1191 5531
spec 5756 54 5757
spec 5748 5347 5758
spec 5741 101 5759
mp 933 5760 1001
+ 5537 1388
= 5762 5537
imp 1387 5763
imp 933 5764
+ 5542 1395
= 5766 948
imp 1394 5767
imp 933 5768
all 5769
+ 5548 1403
= 5771 382
imp 1402 5772
imp 953 5773
all 5774
all 5775
spec 5562 1190 5563
spec 5776 54 5777
spec 5770 748 5778
spec 5765 116 5779
mp 933 5780 1001
mp 1385 5781 1443
mp 5735 5761 5782
mp 5695 5733 5783
mp 5653 5693 5784
mp 5603 5651 5785
= 3887 5600
+ 734 5605
= 3878 5788
+ 5788 0
= 3879 5790
imp 1453 5791
imp 5789 5792
= 3903 8
= 3904 11
imp 1459 5795
imp 5794 5796
all 5797
= 3927 8
+ 3927 20
= 5800 11
imp 340 5801
imp 5799 5802
all 5803
all 5804
spec 462 3887 549
spec 5805 20 5806
spec 5798 5600 5807
spec 5793 1195 5808
= 3878 0
+ 765 4483
+ 466 5811
+ 734 5812
+ 51 5813
+ 1189 5814
+ 1188 5813
= 5816 5599
+ 792 4491
+ 736 5818
+ 466 5819
+ 1200 5820
= 5821 5605
+ 51 5820
+ 1208 5823
= 5824 5608
imp 5822 5825
imp 764 5826
+ 738 4502
+ 737 5828
+ 736 5829
+ 1215 5830
= 5831 8
+ 51 5830
+ 1223 5833
= 5834 810
imp 5832 5835
imp 764 5836
all 5837
+ 772 4514
+ 747 5839
+ 737 5840
+ 1231 5841
= 5842 8
+ 51 5841
+ 1239 5844
= 5845 382
imp 5843 5846
imp 815 5847
all 5848
all 5849
spec 1258 5813 1259
spec 5850 1 5851
spec 5838 5599 5852
spec 5827 0 5853
mp 764 5854 882
+ 1187 5812
= 5856 5598
+ 1199 5819
= 5858 5604
+ 51 5819
+ 1269 5860
= 5861 5656
imp 5859 5862
imp 764 5863
+ 1214 5829
= 5865 8
+ 51 5829
+ 1277 5867
= 5868 810
imp 5866 5869
imp 764 5870
all 5871
+ 1230 5840
= 5873 8
+ 51 5840
+ 1286 5875
= 5876 382
imp 5874 5877
imp 815 5878
all 5879
all 5880
spec 1303 5812 1304
spec 5881 1 5882
spec 5872 5598 5883
spec 5864 8 5884
mp 764 5885 882
+ 750 5811
= 5887 5348
+ 769 5818
= 5889 5356
+ 51 5818
+ 1314 5891
= 5892 5698
imp 5890 5893
imp 764 5894
+ 796 5828
= 5896 8
+ 51 5828
+ 1322 5898
= 5899 810
imp 5897 5900
imp 764 5901
all 5902
+ 819 5839
= 5904 8
+ 51 5839
+ 1331 5906
= 5907 382
imp 5905 5908
imp 815 5909
all 5910
all 5911
spec 1755 5811 1756
spec 5912 1 5913
spec 5903 5348 5914
spec 5895 20 5915
mp 764 5916 882
+ 749 4483
= 5918 5347
+ 768 4491
= 5920 5355
+ 55 4491
+ 1007 5922
= 5923 5499
imp 5921 5924
imp 1098 5925
+ 795 4502
= 5927 8
+ 55 4502
+ 1016 5929
= 5930 948
imp 5928 5931
imp 1098 5932
all 5933
+ 818 4514
= 5935 8
+ 55 4514
+ 1025 5937
= 5938 382
imp 5936 5939
imp 1111 5940
all 5941
all 5942
spec 5292 4483 5293
spec 5943 54 5944
spec 5934 5347 5945
spec 5926 101 5946
mp 1098 5947 1141
+ 1053 4677
= 5949 5537
imp 1387 5950
imp 1098 5951
+ 1062 4684
= 5953 948
imp 1394 5954
imp 1098 5955
all 5956
+ 1071 4692
= 5958 382
imp 1402 5959
imp 1111 5960
all 5961
all 5962
spec 5320 1190 5321
spec 5963 54 5964
spec 5957 748 5965
spec 5952 116 5966
mp 1098 5967 1141
mp 1385 5968 1443
mp 5919 5948 5969
mp 5888 5917 5970
mp 5857 5886 5971
mp 5817 5855 5972
= 476 5814
= 3877 0
= 3878 1454
imp 5975 5976
imp 1452 5977
= 474 0
= 3903 11
imp 5979 5980
imp 1458 5981
all 5982
spec 1469 476 1470
spec 5983 1189 5984
spec 5978 5814 5985
mp 1450 5986 1539
+ 4487 4231
+ 4486 4230
= 5989 5813
+ 4494 4240
= 5991 5820
+ 4497 4244
= 5993 5823
imp 5992 5994
imp 764 5995
+ 4505 4254
= 5997 8
+ 4508 4258
= 5999 810
imp 5998 6000
imp 764 6001
all 6002
+ 4517 4269
= 6004 8
+ 4520 4273
= 6006 382
imp 6005 6007
imp 815 6008
all 6009
all 6010
spec 4540 4230 4541
spec 6011 1 6012
spec 6003 5813 6013
spec 5996 0 6014
mp 764 6015 882
+ 4485 4229
= 6017 5812
+ 4493 4239
= 6019 5819
+ 4551 4304
= 6021 5860
imp 6020 6022
imp 764 6023
+ 4504 4253
= 6025 8
+ 4558 4312
= 6027 810
imp 6026 6028
imp 764 6029
all 6030
+ 4516 4268
= 6032 8
+ 4566 4321
= 6034 382
imp 6033 6035
imp 815 6036
all 6037
all 6038
spec 4582 4229 4583
spec 6039 1 6040
spec 6031 5812 6041
spec 6024 8 6042
mp 764 6043 882
+ 4484 4228
= 6045 5811
+ 4492 4238
= 6047 5818
+ 4593 4349
= 6049 5891
imp 6048 6050
imp 764 6051
+ 4503 4252
= 6053 8
+ 4600 4357
= 6055 810
imp 6054 6056
imp 764 6057
all 6058
+ 4515 4267
= 6060 8
+ 4608 4366
= 6062 382
imp 6061 6063
imp 815 6064
all 6065
all 6066
spec 4624 4228 4625
spec 6067 1 6068
spec 6059 5811 6069
spec 6052 20 6070
mp 764 6071 882
+ 4483 1191
= 6073 4483
+ 4491 1202
= 6075 4491
+ 4635 4394
= 6077 5922
imp 6076 6078
imp 1098 6079
+ 4502 1217
= 6081 8
+ 4642 4402
= 6083 948
imp 6082 6084
imp 1098 6085
all 6086
+ 4514 1233
= 6088 8
+ 4650 4411
= 6090 382
imp 6089 6091
imp 1111 6092
all 6093
all 6094
+ 4659 1119
= 6096 382
imp 4658 6097
imp 1111 6098
all 6099
all 6100
all 6101
spec 1134 4483 1135
spec 6102 1191 6103
spec 6095 54 6104
spec 6087 4483 6105
spec 6080 101 6106
mp 1098 6107 1141
+ 4677 1388
= 6109 4677
imp 3063 6110
imp 933 6111
+ 4684 1395
= 6113 948
imp 3069 6114
imp 933 6115
all 6116
+ 4692 1403
= 6118 382
imp 3076 6119
imp 953 6120
all 6121
all 6122
spec 4706 1190 4707
spec 6123 54 6124
spec 6117 1190 6125
spec 6112 116 6126
mp 933 6127 1001
mp 3061 6128 3126
mp 6074 6108 6129
mp 6046 6072 6130
mp 6018 6044 6131
mp 5990 6016 6132
= 3877 4748
imp 1459 6134
imp 4747 6135
= 474 11
imp 4466 6137
imp 4752 6138
all 6139
spec 4763 101 4764
spec 6140 4487 6141
spec 6136 4231 6142
mp 4745 6143 4843
mp 4457 6144 4910
subst 5975 5988 5814 6133 6145
mp 5974 5987 6146
subst 5810 5815 5600 5973 6147
mp 5787 5809 6148
mp 1449 6149 1631
subst 5597 5601 5351 5786 6150
mp 5574 5596 6151
mp 1849 6152 1948
subst 5333 5352 5162 5573 6153
mp 5332 5346 6154
subst 5159 5163 3959 5331 6155
spec 464 3889 549
subst 5156 5157 3959 6156 6157
mp 5132 5155 6158
mp 2236 6159 3189
subst 3954 4919 3959 5131 6160
subst 3954 3959 3945 4918 6161
mp 3951 3952 6162
intro 6163
mp 3902 3949 6164
+ 3892 0
= 6166 3879
imp 6167 83
all 6168
imp 6169 83
+ 3909 0
= 6171 3904
imp 6172 83
all 6173
imp 6174 83
+ 3904 8
= 3915 6176
imp 6177 83
all 6178
imp 6179 83
imp 3272 6180
imp 6175 6181
+ 4211 0
= 6183 3928
imp 6184 83
all 6185
imp 6186 83
+ 4213 0
+ 3928 8
= 6188 6189
imp 6190 83
all 6191
imp 6192 83
imp 97 6193
imp 6187 6194
all 6195
+ 707 3831
+ 6197 653
+ 6198 0
= 6199 101
imp 6200 83
all 6201
imp 6202 83
+ 6198 20
+ 6204 0
= 6205 124
imp 6206 83
all 6207
imp 6208 83
imp 97 6209
imp 6203 6210
all 6211
all 6212
spec 133 3944 549
spec 6213 3888 6214
spec 6196 3326 6215
spec 6182 297 6216
+ 3891 0
= 6218 3878
imp 6219 83
all 6220
imp 6221 83
+ 3908 0
= 6223 3903
imp 6224 83
all 6225
imp 6226 83
= 538 8
imp 6228 83
all 6229
imp 6230 83
+ 3903 8
= 6171 6232
imp 6233 83
all 6234
imp 6235 83
imp 6231 6236
imp 6227 6237
+ 4210 0
= 6239 3927
imp 6240 83
all 6241
imp 6242 83
+ 4472 0
+ 3927 8
= 6244 6245
imp 6246 83
all 6247
imp 6248 83
imp 97 6249
imp 6243 6250
all 6251
+ 6197 0
= 6253 101
imp 6254 83
all 6255
imp 6256 83
+ 6197 20
+ 6258 0
= 6259 124
imp 6260 83
all 6261
imp 6262 83
imp 97 6263
imp 6257 6264
all 6265
all 6266
spec 133 3943 549
spec 6267 3887 6268
spec 6252 101 6269
spec 6238 20 6270
= 615 3877
imp 6272 83
all 6273
imp 6274 83
= 538 54
imp 6276 83
all 6277
imp 6278 83
= 620 54
imp 6280 83
all 6281
imp 6282 83
= 3806 8
imp 6284 83
all 6285
imp 6286 83
= 6223 3811
imp 6288 83
all 6289
imp 6290 83
imp 6287 6291
imp 6283 6292
+ 653 0
= 6294 54
imp 6295 83
all 6296
imp 6297 83
+ 4758 0
= 6299 3811
imp 6300 83
all 6301
imp 6302 83
imp 97 6303
imp 6298 6304
all 6305
+ 707 0
= 6307 101
imp 6308 83
all 6309
imp 6310 83
+ 2884 0
= 6312 124
imp 6313 83
all 6314
imp 6315 83
imp 97 6316
imp 6311 6317
all 6318
all 6319
spec 133 116 549
spec 6320 54 6321
spec 6306 601 6322
spec 6293 476 6323
mp 6279 6324 549
= 601 476
imp 2637 6287
spec 99 601 549
spec 6327 476 6328
= 0 3877
refl 476
law 6331
subst 6330 476 601 549 6332
mp 6326 6329 6333
mp 6275 6325 6334
mp 6222 6271 6335
= 101 20
imp 1459 6231
spec 99 101 549
spec 6338 20 6339
refl 20
law 6341
subst 352 20 101 549 6342
mp 6337 6340 6343
mp 121 6336 6344
mp 6170 6217 6345
mp 3265 6346 549
mp 3898 6165 6347
mp 3886 3890 6348
intro 6349
mp 3266 3276 6350
mp 625 3259 6351
intro 6352
= 296 609
imp 6354 83
all 6355
imp 6356 83
= 615 116
imp 6358 83
all 6359
imp 6360 83
imp 6361 83
imp 6287 83
= 10 687
imp 6364 83
all 6365
imp 6366 83
imp 6363 6367
spec 293 601 549
spec 6368 101 6369
+ 609 297
+ 6371 116
s 6372
+ 6373 0
= 6374 6372
imp 6375 83
all 6376
imp 6377 83
+ 601 116
+ 6379 101
spec 161 6380 549
+ 3877 54
+ 6382 609
+ 6383 0
= 6384 6372
imp 6385 83
all 6386
imp 6387 83
= 6374 6383
imp 6389 83
all 6390
imp 6391 83
+ 687 473
+ 6393 297
s 6394
+ 6395 0
+ 474 54
+ 6397 687
= 6396 6398
imp 6399 83
all 6400
imp 6401 83
+ 6398 0
= 6403 8
imp 6404 83
all 6405
imp 6406 83
= 6396 8
imp 6408 83
all 6409
imp 6410 83
imp 6407 6411
imp 6402 6412
+ 708 653
+ 6414 473
s 6415
+ 6416 0
= 6417 20
imp 6418 83
all 6419
imp 6420 83
= 6417 8
imp 6422 83
all 6423
imp 6424 83
imp 97 6425
imp 6421 6426
all 6427
+ 476 54
+ 6429 601
s 6380
spec 114 6431 549
spec 6428 6430 6432
spec 6413 6380 6433
+ 6431 1
= 6435 6430
spec 6390 1 549
+ 6373 1
= 6438 0
+ 466 3956
+ 734 6440
+ 51 6441
= 0 6383
= 6383 0
+ 5600 759
+ 5599 758
= 6446 6441
+ 5605 777
+ 736 3976
+ 466 6449
= 6448 6450
+ 5608 786
+ 51 6450
= 6452 6453
imp 6451 6454
imp 764 6455
+ 5614 804
= 6457 8
+ 5617 808
= 6459 810
imp 6458 6460
imp 764 6461
all 6462
+ 5624 827
= 6464 8
+ 5627 831
= 6466 382
imp 6465 6467
imp 815 6468
all 6469
all 6470
spec 5645 758 5646
spec 6471 1 6472
spec 6463 6441 6473
spec 6456 0 6474
mp 764 6475 882
+ 5598 757
= 6477 6440
+ 5604 776
= 6479 6449
+ 5656 889
+ 51 6449
= 6481 6482
imp 6480 6483
imp 764 6484
+ 5613 803
= 6486 8
+ 5663 898
= 6488 810
imp 6487 6489
imp 764 6490
all 6491
+ 5623 826
= 6493 8
+ 5671 907
= 6495 382
imp 6494 6496
imp 815 6497
all 6498
all 6499
spec 5687 757 5688
spec 6500 1 6501
spec 6492 6440 6502
spec 6485 8 6503
mp 764 6504 882
+ 5348 756
= 6506 3956
+ 5356 775
= 6508 3976
+ 5698 937
+ 51 3976
= 6510 6511
imp 6509 6512
imp 764 6513
+ 5367 802
= 6515 8
+ 5705 946
= 6517 810
imp 6516 6518
imp 764 6519
all 6520
+ 5379 825
= 6522 8
+ 5713 957
= 6524 382
imp 6523 6525
imp 815 6526
all 6527
all 6528
+ 5720 848
= 6530 382
imp 5480 6531
imp 815 6532
all 6533
all 6534
all 6535
spec 864 5348 876
spec 6536 756 6537
spec 6529 1 6538
spec 6521 3956 6539
spec 6514 20 6540
mp 764 6541 882
+ 5347 755
= 6543 3955
+ 5355 774
= 6545 3975
+ 5499 1008
= 6547 4123
imp 6546 6548
imp 933 6549
+ 5366 801
= 6551 8
+ 5506 1017
= 6553 948
imp 6552 6554
imp 933 6555
all 6556
+ 5378 824
= 6558 8
+ 5514 1026
= 6560 382
imp 6559 6561
imp 953 6562
all 6563
all 6564
spec 5530 755 5531
spec 6565 54 6566
spec 6557 3955 6567
spec 6550 101 6568
mp 933 6569 1001
+ 5537 1054
= 6571 4162
imp 1052 6572
imp 933 6573
+ 5542 1063
= 6575 948
imp 1061 6576
imp 933 6577
all 6578
+ 5548 1072
= 6580 382
imp 1070 6581
imp 953 6582
all 6583
all 6584
spec 5562 754 5563
spec 6585 54 6586
spec 6579 739 6587
spec 6574 116 6588
mp 933 6589 1001
mp 1050 6590 1152
mp 6544 6570 6591
mp 6507 6542 6592
mp 6478 6505 6593
mp 6447 6476 6594
= 6429 5600
= 6382 5788
= 6383 5790
imp 2637 6598
imp 6597 6599
= 6397 8
= 6398 11
imp 4753 6602
imp 6601 6603
all 6604
+ 3926 54
= 6606 8
+ 6606 20
= 6608 11
imp 340 6609
imp 6607 6610
all 6611
all 6612
spec 462 6429 549
spec 6613 601 6614
spec 6605 5600 6615
spec 6600 759 6616
= 6382 0
+ 5814 1189
+ 5813 1188
= 6620 5599
+ 5820 1200
= 6622 5605
+ 5823 1208
= 6624 5608
imp 6623 6625
imp 764 6626
+ 5830 1215
= 6628 8
+ 5833 1223
= 6630 810
imp 6629 6631
imp 764 6632
all 6633
+ 5841 1231
= 6635 8
+ 5844 1239
= 6637 382
imp 6636 6638
imp 815 6639
all 6640
all 6641
+ 799 4527
+ 766 6643
+ 747 6644
+ 6645 101
= 6646 8
+ 51 6645
+ 6648 848
= 6649 382
imp 6647 6650
imp 815 6651
all 6652
all 6653
all 6654
spec 864 5813 876
spec 6655 1188 6656
spec 6642 1 6657
spec 6634 5599 6658
spec 6627 0 6659
mp 764 6660 882
+ 5812 1187
= 6662 5598
+ 5819 1199
= 6664 5604
+ 5860 1269
= 6666 5656
imp 6665 6667
imp 764 6668
+ 5829 1214
= 6670 8
+ 5867 1277
= 6672 810
imp 6671 6673
imp 764 6674
all 6675
+ 5840 1230
= 6677 8
+ 5875 1286
= 6679 382
imp 6678 6680
imp 815 6681
all 6682
all 6683
+ 6644 101
= 6685 8
+ 51 6644
+ 6687 848
= 6688 382
imp 6686 6689
imp 815 6690
all 6691
all 6692
all 6693
spec 864 5812 876
spec 6694 1187 6695
spec 6684 1 6696
spec 6676 5598 6697
spec 6669 8 6698
mp 764 6699 882
+ 5811 750
= 6701 5348
+ 5818 769
= 6703 5356
+ 5891 1314
= 6705 5698
imp 6704 6706
imp 764 6707
+ 5828 796
= 6709 8
+ 5898 1322
= 6711 810
imp 6710 6712
imp 764 6713
all 6714
+ 5839 819
= 6716 8
+ 5906 1331
= 6718 382
imp 6717 6719
imp 815 6720
all 6721
all 6722
+ 6643 101
= 6724 8
+ 51 6643
+ 6726 848
= 6727 382
imp 6725 6728
imp 815 6729
all 6730
all 6731
all 6732
spec 864 5811 876
spec 6733 750 6734
spec 6723 1 6735
spec 6715 5348 6736
spec 6708 20 6737
mp 764 6738 882
+ 4483 749
= 6740 5347
+ 4491 768
= 6742 5355
+ 5922 1007
= 6744 5499
imp 6743 6745
imp 933 6746
+ 4502 795
= 6748 8
+ 5929 1016
= 6750 948
imp 6749 6751
imp 933 6752
all 6753
+ 4514 818
= 6755 8
+ 5937 1025
= 6757 382
imp 6756 6758
imp 953 6759
all 6760
all 6761
+ 55 4527
+ 6763 848
= 6764 382
imp 4658 6765
imp 953 6766
all 6767
all 6768
all 6769
spec 982 4483 995
spec 6770 749 6771
spec 6762 54 6772
spec 6754 5347 6773
spec 6747 101 6774
mp 933 6775 1001
+ 1190 748
= 6777 748
+ 1201 767
= 6779 767
+ 4677 1053
= 6781 5537
imp 6780 6782
imp 933 6783
+ 1216 794
= 6785 8
+ 4684 1062
= 6787 948
imp 6786 6788
imp 933 6789
all 6790
+ 1232 817
= 6792 8
+ 4692 1071
= 6794 382
imp 6793 6795
imp 953 6796
all 6797
all 6798
spec 4706 748 4707
spec 6799 54 6800
spec 6791 748 6801
spec 6784 116 6802
mp 933 6803 1001
+ 1415 1099
= 6805 1099
imp 1098 6806
imp 764 6807
= 6805 810
imp 2843 6809
imp 764 6810
all 6811
= 6805 382
imp 2843 6813
imp 815 6814
all 6815
all 6816
spec 3119 54 3120
spec 6817 1 6818
spec 6812 54 6819
spec 6808 297 6820
mp 764 6821 882
mp 1098 6822 1141
mp 6778 6804 6823
mp 6741 6776 6824
mp 6702 6739 6825
mp 6663 6700 6826
mp 6621 6661 6827
+ 734 5820
= 3877 6829
+ 6829 0
= 6382 6831
imp 1475 6832
imp 6830 6833
= 474 8
= 6397 11
imp 1475 6836
imp 6835 6837
all 6838
= 3926 8
+ 3926 20
= 6841 11
imp 340 6842
imp 6840 6843
all 6844
all 6845
spec 462 476 549
spec 6846 54 6847
spec 6839 5814 6848
spec 6834 1189 6849
mp 5974 6850 6146
mp 1450 6851 1539
subst 6618 6619 5600 6828 6852
mp 6596 6617 6853
mp 2613 6854 2896
subst 6444 6445 6442 6595 6855
refl 6430
law 6857
subst 6443 6430 6442 6856 6858
+ 6442 1960
+ 6441 1959
= 6861 6441
+ 6450 1965
= 6863 6450
+ 6453 1968
= 6865 6453
imp 6864 6866
imp 764 6867
+ 737 4929
+ 736 6869
+ 6870 1979
= 6871 8
+ 51 6870
+ 6873 1983
= 6874 810
imp 6872 6875
imp 764 6876
all 6877
+ 747 4941
+ 737 6879
+ 6880 1995
= 6881 8
+ 51 6880
+ 6883 1999
= 6884 382
imp 6882 6885
imp 815 6886
all 6887
all 6888
+ 766 4954
+ 747 6890
+ 6891 101
= 6892 8
+ 51 6891
+ 6894 848
= 6895 382
imp 6893 6896
imp 815 6897
all 6898
all 6899
all 6900
spec 864 6441 876
spec 6901 1959 6902
spec 6889 1 6903
spec 6878 6441 6904
spec 6868 0 6905
mp 764 6906 882
+ 6440 1958
= 6908 6440
+ 6449 1964
= 6910 6449
+ 6482 2032
= 6912 6482
imp 6911 6913
imp 764 6914
+ 6869 1978
= 6916 8
+ 51 6869
+ 6918 2040
= 6919 810
imp 6917 6920
imp 764 6921
all 6922
+ 6879 1994
= 6924 8
+ 51 6879
+ 6926 2049
= 6927 382
imp 6925 6928
imp 815 6929
all 6930
all 6931
+ 6890 101
= 6933 8
+ 51 6890
+ 6935 848
= 6936 382
imp 6934 6937
imp 815 6938
all 6939
all 6940
all 6941
spec 864 6440 876
spec 6942 1958 6943
spec 6932 1 6944
spec 6923 6440 6945
spec 6915 8 6946
mp 764 6947 882
+ 6511 2076
= 6949 6511
imp 5017 6950
imp 764 6951
+ 51 4929
+ 6953 2084
= 6954 810
imp 5023 6955
imp 764 6956
all 6957
+ 51 4941
+ 6959 2093
= 6960 382
imp 5031 6961
imp 815 6962
all 6963
all 6964
+ 51 4954
+ 6966 848
= 6967 382
imp 5040 6968
imp 815 6969
all 6970
all 6971
all 6972
spec 864 3956 876
spec 6973 1192 6974
spec 6965 1 6975
spec 6958 3956 6976
spec 6952 20 6977
mp 764 6978 882
mp 5015 6979 5128
mp 6909 6948 6980
mp 6862 6907 6981
= 6431 6442
+ 734 6450
= 6373 6984
+ 6984 0
= 6438 6986
imp 2240 6987
imp 6985 6988
= 6395 8
+ 6395 1
= 6991 11
imp 2240 6992
imp 6990 6993
all 6994
= 6416 8
+ 6416 20
= 6997 11
imp 340 6998
imp 6996 6999
all 7000
all 7001
spec 462 6431 549
spec 7002 1 7003
spec 6995 6442 7004
spec 6989 1960 7005
= 6373 0
+ 54 6380
+ 54 6372
= 7009 0
+ 1189 3966
+ 1188 3965
= 7012 6441
+ 1200 3973
= 7014 6450
+ 1208 3980
= 7016 6453
imp 7015 7017
imp 764 7018
+ 1215 3989
= 7020 8
+ 1223 3992
= 7022 810
imp 7021 7023
imp 764 7024
all 7025
+ 1231 4001
= 7027 8
+ 1239 4004
= 7029 382
imp 7028 7030
imp 815 7031
all 7032
all 7033
spec 1258 3965 1259
spec 7034 1 7035
spec 7026 6441 7036
spec 7019 0 7037
mp 764 7038 882
+ 1187 3964
= 7040 6440
+ 1199 3972
= 7042 6449
+ 1269 4035
= 7044 6482
imp 7043 7045
imp 764 7046
+ 1214 3988
= 7048 8
+ 1277 4043
= 7050 810
imp 7049 7051
imp 764 7052
all 7053
+ 1230 4000
= 7055 8
+ 1286 4051
= 7057 382
imp 7056 7058
imp 815 7059
all 7060
all 7061
spec 1303 3964 1304
spec 7062 1 7063
spec 7054 6440 7064
spec 7047 8 7065
mp 764 7066 882
+ 1314 4078
= 7068 6511
imp 5235 7069
imp 764 7070
+ 1322 4086
= 7072 810
imp 5242 7073
imp 764 7074
all 7075
+ 1331 4094
= 7077 382
imp 5250 7078
imp 815 7079
all 7080
all 7081
spec 1755 3963 1756
spec 7082 1 7083
spec 7076 3956 7084
spec 7071 20 7085
mp 764 7086 882
mp 5233 7087 5328
mp 7041 7067 7088
mp 7013 7039 7089
= 6380 3966
= 6372 0
= 7009 1454
imp 7092 7093
imp 1452 7094
= 6394 0
+ 54 6394
= 7097 11
imp 7096 7098
imp 1458 7099
all 7100
spec 1469 6380 1470
spec 7101 1189 7102
spec 7095 3966 7103
mp 1450 7104 1539
= 6379 4227
= 6371 4459
= 6372 4461
imp 1459 7108
imp 7107 7109
= 6393 8
= 6394 11
imp 4466 7112
imp 7111 7113
all 7114
= 6414 8
+ 6414 20
= 7117 11
imp 340 7118
imp 7116 7119
all 7120
all 7121
spec 462 6379 549
spec 7122 101 7123
spec 7115 4227 7124
spec 7110 4231 7125
= 6371 0
+ 759 4487
+ 758 4486
= 7129 4226
+ 777 4494
= 7131 4237
+ 786 4497
= 7133 4243
imp 7132 7134
imp 764 7135
+ 804 4505
= 7137 8
+ 808 4508
= 7139 810
imp 7138 7140
imp 764 7141
all 7142
+ 827 4517
= 7144 8
+ 831 4520
= 7146 382
imp 7145 7147
imp 815 7148
all 7149
all 7150
spec 2417 4486 2418
spec 7151 1 7152
spec 7143 4226 7153
spec 7136 0 7154
mp 764 7155 882
+ 757 4485
= 7157 4225
+ 776 4493
= 7159 4236
+ 889 4551
= 7161 4303
imp 7160 7162
imp 764 7163
+ 803 4504
= 7165 8
+ 898 4558
= 7167 810
imp 7166 7168
imp 764 7169
all 7170
+ 826 4516
= 7172 8
+ 907 4566
= 7174 382
imp 7173 7175
imp 815 7176
all 7177
all 7178
spec 2456 4485 2457
spec 7179 1 7180
spec 7171 4225 7181
spec 7164 8 7182
mp 764 7183 882
+ 756 4484
= 7185 4224
+ 775 4492
= 7187 4235
+ 937 4593
= 7189 4348
imp 7188 7190
imp 764 7191
+ 802 4503
= 7193 8
+ 946 4600
= 7195 810
imp 7194 7196
imp 764 7197
all 7198
+ 825 4515
= 7200 8
+ 957 4608
= 7202 382
imp 7201 7203
imp 815 7204
all 7205
all 7206
+ 2488 848
= 7208 382
imp 2487 7209
imp 815 7210
all 7211
all 7212
all 7213
spec 864 756 876
spec 7214 4484 7215
spec 7207 1 7216
spec 7199 4224 7217
spec 7192 20 7218
mp 764 7219 882
+ 755 4483
= 7221 3962
+ 774 4491
= 7223 3970
+ 1008 4635
= 7225 4393
imp 7224 7226
imp 764 7227
+ 801 4502
= 7229 8
+ 1017 4642
= 7231 810
imp 7230 7232
imp 764 7233
all 7234
+ 824 4514
= 7236 8
+ 1026 4650
= 7238 382
imp 7237 7239
imp 815 7240
all 7241
all 7242
spec 2534 4483 2535
spec 7243 1 7244
spec 7235 3962 7245
spec 7228 101 7246
mp 764 7247 882
+ 1054 4677
= 7249 4160
imp 2544 7250
imp 1098 7251
+ 1063 4684
= 7253 948
imp 2550 7254
imp 1098 7255
all 7256
+ 1072 4692
= 7258 382
imp 2557 7259
imp 1111 7260
all 7261
all 7262
+ 2566 1119
= 7264 382
imp 2565 7265
imp 1111 7266
all 7267
all 7268
all 7269
spec 1134 754 1135
spec 7270 1190 7271
spec 7263 54 7272
spec 7257 754 7273
spec 7252 116 7274
mp 1098 7275 1141
mp 2542 7276 2606
mp 7222 7248 7277
mp 7186 7220 7278
mp 7158 7184 7279
mp 7130 7156 7280
= 6371 2616
imp 4466 7282
imp 2615 7283
= 6393 11
imp 1850 7285
imp 2620 7286
all 7287
spec 2632 116 2633
spec 7288 759 7289
spec 7284 4487 7290
mp 2613 7291 2896
mp 4745 7292 4843
subst 7127 7128 4227 7281 7293
mp 7106 7126 7294
mp 4457 7295 4910
subst 7092 4232 3966 4456 7296
mp 7091 7105 7297
subst 7010 7011 6442 7090 7298
spec 464 6380 549
subst 7007 7008 6442 7299 7300
mp 6983 7006 7301
mp 2236 7302 3189
subst 6439 6860 6442 6982 7303
subst 6439 6442 6430 6859 7304
mp 6436 6437 7305
intro 7306
mp 6392 6434 7307
+ 6382 0
= 7309 6371
imp 7310 83
all 7311
imp 7312 83
+ 6397 0
= 7314 6393
imp 7315 83
all 7316
imp 7317 83
+ 6393 8
= 6403 7319
imp 7320 83
all 7321
imp 7322 83
imp 6287 7323
imp 7318 7324
+ 6606 0
= 7326 6414
imp 7327 83
all 7328
imp 7329 83
+ 6608 0
+ 6414 8
= 7331 7332
imp 7333 83
all 7334
imp 7335 83
imp 97 7336
imp 7330 7337
all 7338
+ 707 653
+ 7340 54
+ 7341 0
= 7342 101
imp 7343 83
all 7344
imp 7345 83
+ 7341 20
+ 7347 0
= 7348 124
imp 7349 83
all 7350
imp 7351 83
imp 97 7352
imp 7346 7353
all 7354
all 7355
spec 133 6429 549
spec 7356 6379 7357
spec 7339 601 7358
spec 7325 101 7359
= 196 297
imp 7361 83
all 7362
imp 7363 83
+ 3877 0
= 7365 609
imp 7366 83
all 7367
imp 7368 83
+ 474 0
= 7370 687
imp 7371 83
all 7372
imp 7373 83
= 7314 3214
imp 7375 83
all 7376
imp 7377 83
imp 200 7378
imp 7374 7379
+ 3926 0
= 7381 708
imp 7382 83
all 7383
imp 7384 83
+ 6841 0
= 7386 3227
imp 7387 83
all 7388
imp 7389 83
imp 97 7390
imp 7385 7391
all 7392
+ 7340 0
= 7394 101
imp 7395 83
all 7396
imp 7397 83
+ 7340 20
+ 7399 0
= 7400 124
imp 7401 83
all 7402
imp 7403 83
imp 97 7404
imp 7398 7405
all 7406
all 7407
spec 133 476 549
spec 7408 601 7409
spec 7393 54 7410
spec 7380 116 7411
= 476 601
= 7370 8
imp 7414 83
all 7415
imp 7416 83
imp 5975 7417
spec 99 476 549
spec 7418 601 7419
mp 7413 7420 549
mp 7369 7412 7421
= 54 116
imp 1475 200
spec 99 54 549
spec 7424 116 7425
= 0 297
refl 116
law 7428
subst 7427 116 54 549 7429
mp 7423 7426 7430
mp 7364 7422 7431
mp 7313 7360 7432
mp 6361 7433 549
mp 6388 7308 7434
mp 6378 6381 7435
intro 7436
mp 6362 6370 7437
mp 6357 549 7438
mp 3876 6353 7439
intro 7440
imp 619 83
spec 6368 54 6369
+ 609 54
s 7444
+ 7445 0
= 7446 7444
imp 7447 83
all 7448
imp 7449 83
+ 601 54
spec 161 7451 549
+ 506 609
+ 7453 0
= 7454 7444
imp 7455 83
all 7456
imp 7457 83
= 7446 7453
imp 7459 83
all 7460
imp 7461 83
+ 687 54
s 7463
+ 7464 0
+ 506 687
= 7465 7466
imp 7467 83
all 7468
imp 7469 83
+ 7466 0
= 7471 8
imp 7472 83
all 7473
imp 7474 83
= 7465 8
imp 7476 83
all 7477
imp 7478 83
imp 7475 7479
imp 7470 7480
+ 708 54
s 7482
+ 7483 0
= 7484 20
imp 7485 83
all 7486
imp 7487 83
= 7484 8
imp 7489 83
all 7490
imp 7491 83
imp 97 7492
imp 7488 7493
all 7494
+ 506 601
s 7451
spec 114 7497 549
spec 7495 7496 7498
spec 7481 7451 7499
+ 7497 1
= 7501 7496
spec 7460 1 549
+ 7445 1
= 7504 0
s 506
+ 738 7506
+ 737 7507
+ 736 7508
+ 466 7509
+ 734 7510
+ 51 7511
= 0 7453
= 7453 0
+ 747 506
+ 737 7515
+ 736 7516
+ 466 7517
+ 734 7518
+ 51 7519
+ 7520 759
+ 7519 758
= 7522 7511
+ 766 506
+ 747 7524
+ 737 7525
+ 736 7526
+ 466 7527
+ 7528 777
+ 772 7506
+ 747 7530
+ 737 7531
+ 736 7532
+ 466 7533
= 7529 7534
+ 51 7528
+ 7536 786
+ 51 7534
= 7537 7538
imp 7535 7539
imp 764 7540
+ 793 506
+ 766 7542
+ 747 7543
+ 737 7544
+ 736 7545
+ 7546 804
= 7547 8
+ 51 7546
+ 7549 808
= 7550 810
imp 7548 7551
imp 764 7552
all 7553
+ 816 506
+ 793 7555
+ 766 7556
+ 747 7557
+ 737 7558
+ 7559 827
= 7560 8
+ 51 7559
+ 7562 831
= 7563 382
imp 7561 7564
imp 815 7565
all 7566
all 7567
+ 839 506
+ 816 7569
+ 793 7570
+ 766 7571
+ 747 7572
+ 7573 101
= 7574 8
+ 51 7573
+ 7576 848
= 7577 382
imp 7575 7578
imp 815 7579
all 7580
all 7581
all 7582
spec 864 7519 876
spec 7583 758 7584
spec 7568 1 7585
spec 7554 7511 7586
spec 7541 0 7587
mp 764 7588 882
+ 7518 757
= 7590 7510
+ 7527 776
= 7592 7533
+ 51 7527
+ 7594 889
+ 51 7533
= 7595 7596
imp 7593 7597
imp 764 7598
+ 7545 803
= 7600 8
+ 51 7545
+ 7602 898
= 7603 810
imp 7601 7604
imp 764 7605
all 7606
+ 7558 826
= 7608 8
+ 51 7558
+ 7610 907
= 7611 382
imp 7609 7612
imp 815 7613
all 7614
all 7615
+ 7572 101
= 7617 8
+ 51 7572
+ 7619 848
= 7620 382
imp 7618 7621
imp 815 7622
all 7623
all 7624
all 7625
spec 864 7518 876
spec 7626 757 7627
spec 7616 1 7628
spec 7607 7510 7629
spec 7599 8 7630
mp 764 7631 882
+ 7517 756
= 7633 7509
+ 7526 775
= 7635 7532
+ 51 7526
+ 7637 937
+ 51 7532
= 7638 7639
imp 7636 7640
imp 764 7641
+ 7544 802
= 7643 8
+ 51 7544
+ 7645 946
= 7646 810
imp 7644 7647
imp 764 7648
all 7649
+ 7557 825
= 7651 8
+ 51 7557
+ 7653 957
= 7654 382
imp 7652 7655
imp 815 7656
all 7657
all 7658
+ 7571 101
= 7660 8
+ 51 7571
+ 7662 848
= 7663 382
imp 7661 7664
imp 815 7665
all 7666
all 7667
all 7668
spec 864 7517 876
spec 7669 756 7670
spec 7659 1 7671
spec 7650 7509 7672
spec 7642 20 7673
mp 764 7674 882
+ 7516 755
= 7676 7508
+ 7525 774
= 7678 7531
+ 51 7525
+ 7680 1008
+ 51 7531
= 7681 7682
imp 7679 7683
imp 764 7684
+ 7543 801
= 7686 8
+ 51 7543
+ 7688 1017
= 7689 810
imp 7687 7690
imp 764 7691
all 7692
+ 7556 824
= 7694 8
+ 51 7556
+ 7696 1026
= 7697 382
imp 7695 7698
imp 815 7699
all 7700
all 7701
+ 7570 101
= 7703 8
+ 51 7570
+ 7705 848
= 7706 382
imp 7704 7707
imp 815 7708
all 7709
all 7710
all 7711
spec 864 7516 876
spec 7712 755 7713
spec 7702 1 7714
spec 7693 7508 7715
spec 7685 101 7716
mp 764 7717 882
+ 7515 754
= 7719 7507
+ 7524 773
= 7721 7530
+ 51 7524
+ 7723 1054
+ 51 7530
= 7724 7725
imp 7722 7726
imp 764 7727
+ 7542 800
= 7729 8
+ 51 7542
+ 7731 1063
= 7732 810
imp 7730 7733
imp 764 7734
all 7735
+ 7555 823
= 7737 8
+ 51 7555
+ 7739 1072
= 7740 382
imp 7738 7741
imp 815 7742
all 7743
all 7744
+ 7569 101
= 7746 8
+ 51 7569
+ 7748 848
= 7749 382
imp 7747 7750
imp 815 7751
all 7752
all 7753
all 7754
spec 864 7515 876
spec 7755 754 7756
spec 7745 1 7757
spec 7736 7507 7758
spec 7728 116 7759
mp 764 7760 882
+ 506 54
= 7762 7506
+ 51 506
+ 7764 1100
+ 55 7506
= 7765 7766
imp 7763 7767
imp 1098 7768
= 7762 8
= 7765 948
imp 7770 7771
imp 1098 7772
all 7773
= 7765 382
imp 7770 7775
imp 1111 7776
all 7777
all 7778
+ 7764 1119
= 7780 382
imp 2215 7781
imp 1111 7782
all 7783
all 7784
all 7785
spec 1134 506 1135
spec 7786 54 7787
spec 7779 54 7788
spec 7774 7506 7789
spec 7769 297 7790
mp 1098 7791 1141
= 7762 0
s 2198
= 7794 173
refl 7794
law 7796
subst 7795 2198 506 2229 7797
addS 506 1
law 7799
subst 7793 7794 7506 7798 7800
mp 7763 7792 7801
mp 7720 7761 7802
mp 7677 7718 7803
mp 7634 7675 7804
mp 7591 7632 7805
mp 7523 7589 7806
= 506 7520
+ 734 7528
= 506 7809
+ 7809 0
= 7453 7811
imp 2637 7812
imp 7810 7813
= 506 8
= 7466 11
imp 4753 7816
imp 7815 7817
all 7818
+ 506 20
= 7820 11
imp 340 7821
imp 7815 7822
all 7823
all 7824
spec 462 506 549
spec 7825 601 7826
spec 7819 7520 7827
spec 7814 759 7828
= 506 0
+ 1189 1189
+ 1188 1188
= 7832 7519
+ 1200 1200
= 7834 7528
+ 1208 1208
= 7836 7536
imp 7835 7837
imp 764 7838
+ 1215 1215
= 7840 8
+ 1223 1223
= 7842 810
imp 7841 7843
imp 764 7844
all 7845
+ 1231 1231
= 7847 8
+ 1239 1239
= 7849 382
imp 7848 7850
imp 815 7851
all 7852
all 7853
spec 1258 1188 1259
spec 7854 1 7855
spec 7846 7519 7856
spec 7839 0 7857
mp 764 7858 882
+ 1187 1187
= 7860 7518
+ 1199 1199
= 7862 7527
+ 1269 1269
= 7864 7594
imp 7863 7865
imp 764 7866
+ 1214 1214
= 7868 8
+ 1277 1277
= 7870 810
imp 7869 7871
imp 764 7872
all 7873
+ 1230 1230
= 7875 8
+ 1286 1286
= 7877 382
imp 7876 7878
imp 815 7879
all 7880
all 7881
spec 1303 1187 1304
spec 7882 1 7883
spec 7874 7518 7884
spec 7867 8 7885
mp 764 7886 882
+ 750 750
= 7888 7517
+ 769 769
= 7890 7526
+ 1314 1314
= 7892 7637
imp 7891 7893
imp 764 7894
+ 796 796
= 7896 8
+ 1322 1322
= 7898 810
imp 7897 7899
imp 764 7900
all 7901
+ 819 819
= 7903 8
+ 1331 1331
= 7905 382
imp 7904 7906
imp 815 7907
all 7908
all 7909
spec 1755 750 1756
spec 7910 1 7911
spec 7902 7517 7912
spec 7895 20 7913
mp 764 7914 882
+ 749 749
= 7916 7516
+ 768 768
= 7918 7525
+ 1007 1007
= 7920 7680
imp 7919 7921
imp 764 7922
+ 795 795
= 7924 8
+ 1016 1016
= 7926 810
imp 7925 7927
imp 764 7928
all 7929
+ 818 818
= 7931 8
+ 1025 1025
= 7933 382
imp 7932 7934
imp 815 7935
all 7936
all 7937
spec 1042 749 1043
spec 7938 1 7939
spec 7930 7516 7940
spec 7923 101 7941
mp 764 7942 882
+ 748 748
= 7944 7515
+ 767 767
= 7946 7524
+ 1053 1053
= 7948 7723
imp 7947 7949
imp 764 7950
+ 794 794
= 7952 8
+ 1062 1062
= 7954 810
imp 7953 7955
imp 764 7956
all 7957
+ 817 817
= 7959 8
+ 1071 1071
= 7961 382
imp 7960 7962
imp 815 7963
all 7964
all 7965
spec 1088 748 1089
spec 7966 1 7967
spec 7958 7515 7968
spec 7951 116 7969
mp 764 7970 882
+ 1099 1099
= 7972 7764
imp 1096 7973
imp 764 7974
= 7972 810
imp 1106 7976
imp 764 7977
all 7978
= 7972 382
imp 1106 7980
imp 815 7981
all 7982
all 7983
spec 1436 54 1437
spec 7984 1 7985
spec 7979 506 7986
spec 7975 297 7987
mp 764 7988 882
mp 1096 7989 1151
mp 7945 7971 7990
mp 7917 7943 7991
mp 7889 7915 7992
mp 7861 7887 7993
mp 7833 7859 7994
= 1095 1454
imp 1475 7996
imp 1452 7997
= 1095 11
imp 1475 7999
imp 1458 8000
all 8001
spec 1469 54 1470
spec 8002 1189 8003
spec 7998 1189 8004
mp 1450 8005 1539
mp 1450 8006 1539
subst 1143 7831 7520 7995 8007
spec 464 54 549
subst 7830 1095 7520 8008 8009
mp 7808 7829 8010
mp 2613 8011 2896
subst 7514 7521 7512 7807 8012
refl 7496
law 8014
subst 7513 7496 7512 8013 8015
+ 7512 1960
+ 7511 1959
= 8018 7511
+ 7534 1965
= 8020 7534
+ 7538 1968
= 8022 7538
imp 8021 8023
imp 764 8024
+ 799 7506
+ 766 8026
+ 747 8027
+ 737 8028
+ 736 8029
+ 8030 1979
= 8031 8
+ 51 8030
+ 8033 1983
= 8034 810
imp 8032 8035
imp 764 8036
all 8037
+ 822 7506
+ 793 8039
+ 766 8040
+ 747 8041
+ 737 8042
+ 8043 1995
= 8044 8
+ 51 8043
+ 8046 1999
= 8047 382
imp 8045 8048
imp 815 8049
all 8050
all 8051
+ 2006 7506
+ 816 8053
+ 793 8054
+ 766 8055
+ 747 8056
+ 8057 101
= 8058 8
+ 51 8057
+ 8060 848
= 8061 382
imp 8059 8062
imp 815 8063
all 8064
all 8065
all 8066
spec 864 7511 876
spec 8067 1959 8068
spec 8052 1 8069
spec 8038 7511 8070
spec 8025 0 8071
mp 764 8072 882
+ 7510 1958
= 8074 7510
+ 7533 1964
= 8076 7533
+ 7596 2032
= 8078 7596
imp 8077 8079
imp 764 8080
+ 8029 1978
= 8082 8
+ 51 8029
+ 8084 2040
= 8085 810
imp 8083 8086
imp 764 8087
all 8088
+ 8042 1994
= 8090 8
+ 51 8042
+ 8092 2049
= 8093 382
imp 8091 8094
imp 815 8095
all 8096
all 8097
+ 8056 101
= 8099 8
+ 51 8056
+ 8101 848
= 8102 382
imp 8100 8103
imp 815 8104
all 8105
all 8106
all 8107
spec 864 7510 876
spec 8108 1958 8109
spec 8098 1 8110
spec 8089 7510 8111
spec 8081 8 8112
mp 764 8113 882
+ 7509 1192
= 8115 7509
+ 7532 1203
= 8117 7532
+ 7639 2076
= 8119 7639
imp 8118 8120
imp 764 8121
+ 8028 1218
= 8123 8
+ 51 8028
+ 8125 2084
= 8126 810
imp 8124 8127
imp 764 8128
all 8129
+ 8041 1234
= 8131 8
+ 51 8041
+ 8133 2093
= 8134 382
imp 8132 8135
imp 815 8136
all 8137
all 8138
+ 8055 101
= 8140 8
+ 51 8055
+ 8142 848
= 8143 382
imp 8141 8144
imp 815 8145
all 8146
all 8147
all 8148
spec 864 7509 876
spec 8149 1192 8150
spec 8139 1 8151
spec 8130 7509 8152
spec 8122 20 8153
mp 764 8154 882
+ 7508 1191
= 8156 7508
+ 7531 1202
= 8158 7531
+ 7682 1357
= 8160 7682
imp 8159 8161
imp 764 8162
+ 8027 1217
= 8164 8
+ 51 8027
+ 8166 1364
= 8167 810
imp 8165 8168
imp 764 8169
all 8170
+ 8040 1233
= 8172 8
+ 51 8040
+ 8174 1372
= 8175 382
imp 8173 8176
imp 815 8177
all 8178
all 8179
+ 8054 101
= 8181 8
+ 51 8054
+ 8183 848
= 8184 382
imp 8182 8185
imp 815 8186
all 8187
all 8188
all 8189
spec 864 7508 876
spec 8190 1191 8191
spec 8180 1 8192
spec 8171 7508 8193
spec 8163 101 8194
mp 764 8195 882
+ 7507 1190
= 8197 7507
+ 7530 1201
= 8199 7530
+ 7725 1388
= 8201 7725
imp 8200 8202
imp 764 8203
+ 8026 1216
= 8205 8
+ 51 8026
+ 8207 1395
= 8208 810
imp 8206 8209
imp 764 8210
all 8211
+ 8039 1232
= 8213 8
+ 51 8039
+ 8215 1403
= 8216 382
imp 8214 8217
imp 815 8218
all 8219
all 8220
+ 8053 101
= 8222 8
+ 51 8053
+ 8224 848
= 8225 382
imp 8223 8226
imp 815 8227
all 8228
all 8229
all 8230
spec 864 7507 876
spec 8231 1190 8232
spec 8221 1 8233
spec 8212 7507 8234
spec 8204 116 8235
mp 764 8236 882
+ 7506 1
= 8238 7506
+ 7766 1415
= 8240 7766
imp 8239 8241
imp 933 8242
= 8238 8
= 8240 948
imp 8244 8245
imp 933 8246
all 8247
= 8240 382
imp 8244 8249
imp 953 8250
all 8251
all 8252
+ 7506 101
= 8254 8
+ 7766 848
= 8256 382
imp 8255 8257
imp 953 8258
all 8259
all 8260
all 8261
spec 982 7506 995
spec 8262 1 8263
spec 8253 54 8264
spec 8248 7506 8265
spec 8243 297 8266
mp 933 8267 1001
spec 3 7506 549
mp 8239 8268 8269
mp 8198 8237 8270
mp 8157 8196 8271
mp 8116 8155 8272
mp 8075 8114 8273
mp 8019 8073 8274
= 7497 7512
+ 734 7534
= 7445 8277
+ 8277 0
= 7504 8279
imp 2240 8280
imp 8278 8281
= 7464 8
+ 7464 1
= 8284 11
imp 2240 8285
imp 8283 8286
all 8287
= 7483 8
+ 7483 20
= 8290 11
imp 340 8291
imp 8289 8292
all 8293
all 8294
spec 462 7497 549
spec 8295 1 8296
spec 8288 7512 8297
spec 8282 1960 8298
= 7445 0
+ 54 7451
+ 54 7444
= 8302 0
+ 1189 3544
+ 1188 3543
= 8305 7511
+ 1200 3549
= 8307 7534
+ 1208 3552
= 8309 7538
imp 8308 8310
imp 764 8311
+ 1215 3558
= 8313 8
+ 1223 3561
= 8315 810
imp 8314 8316
imp 764 8317
all 8318
+ 1231 3568
= 8320 8
+ 1239 3571
= 8322 382
imp 8321 8323
imp 815 8324
all 8325
all 8326
spec 1258 3543 1259
spec 8327 1 8328
spec 8319 7511 8329
spec 8312 0 8330
mp 764 8331 882
+ 1187 3542
= 8333 7510
+ 1199 3548
= 8335 7533
+ 1269 3600
= 8337 7596
imp 8336 8338
imp 764 8339
+ 1214 3557
= 8341 8
+ 1277 3607
= 8343 810
imp 8342 8344
imp 764 8345
all 8346
+ 1230 3567
= 8348 8
+ 1286 3615
= 8350 382
imp 8349 8351
imp 815 8352
all 8353
all 8354
spec 1303 3542 1304
spec 8355 1 8356
spec 8347 7510 8357
spec 8340 8 8358
mp 764 8359 882
+ 750 741
= 8361 7509
+ 769 781
= 8363 7532
+ 1314 3638
= 8365 7639
imp 8364 8366
imp 764 8367
+ 796 1975
= 8369 8
+ 1322 3643
= 8371 810
imp 8370 8372
imp 764 8373
all 8374
+ 819 1991
= 8376 8
+ 1331 3649
= 8378 382
imp 8377 8379
imp 815 8380
all 8381
all 8382
spec 1755 741 1756
spec 8383 1 8384
spec 8375 7509 8385
spec 8368 20 8386
mp 764 8387 882
+ 749 740
= 8389 7508
+ 768 780
= 8391 7531
+ 1007 1010
= 8393 7682
imp 8392 8394
imp 764 8395
+ 795 1974
= 8397 8
+ 1016 2126
= 8399 810
imp 8398 8400
imp 764 8401
all 8402
+ 818 1990
= 8404 8
+ 1025 2134
= 8406 382
imp 8405 8407
imp 815 8408
all 8409
all 8410
spec 1042 740 1043
spec 8411 1 8412
spec 8403 7508 8413
spec 8396 101 8414
mp 764 8415 882
+ 748 739
= 8417 7507
+ 767 779
= 8419 7530
+ 1053 1056
= 8421 7725
imp 8420 8422
imp 764 8423
+ 794 1973
= 8425 8
+ 1062 2167
= 8427 810
imp 8426 8428
imp 764 8429
all 8430
+ 817 1989
= 8432 8
+ 1071 2175
= 8434 382
imp 8433 8435
imp 815 8436
all 8437
all 8438
spec 1088 739 1089
spec 8439 1 8440
spec 8431 7507 8441
spec 8424 116 8442
mp 764 8443 882
+ 54 506
= 8445 7506
+ 1099 1102
= 8447 7766
imp 8446 8448
imp 1098 8449
= 8445 8
= 8447 948
imp 8451 8452
imp 1098 8453
all 8454
= 8447 382
imp 8451 8456
imp 1111 8457
all 8458
all 8459
spec 1126 506 1136
spec 8460 54 8461
spec 8455 7506 8462
spec 8450 297 8463
mp 1098 8464 1141
= 8445 0
+ 0 54
= 196 8467
spec 18 54 549
spec 8468 506 8469
subst 8466 7762 7506 7801 8470
mp 8446 8465 8471
mp 8418 8444 8472
mp 8390 8416 8473
mp 8362 8388 8474
mp 8334 8360 8475
mp 8306 8332 8476
= 7451 3544
= 7444 0
= 8302 1454
imp 8479 8480
imp 1452 8481
= 7463 0
+ 54 7463
= 8484 11
imp 8483 8485
imp 1458 8486
all 8487
spec 1469 7451 1470
spec 8488 1189 8489
spec 8482 3544 8490
mp 1450 8491 1539
+ 759 1189
+ 758 1188
= 8494 3543
+ 777 1200
= 8496 3549
+ 786 1208
= 8498 3552
imp 8497 8499
imp 764 8500
+ 804 1215
= 8502 8
+ 808 1223
= 8504 810
imp 8503 8505
imp 764 8506
all 8507
+ 827 1231
= 8509 8
+ 831 1239
= 8511 382
imp 8510 8512
imp 815 8513
all 8514
all 8515
spec 2417 1188 2418
spec 8516 1 8517
spec 8508 3543 8518
spec 8501 0 8519
mp 764 8520 882
+ 757 1187
= 8522 3542
+ 776 1199
= 8524 3548
+ 889 1269
= 8526 3600
imp 8525 8527
imp 764 8528
+ 803 1214
= 8530 8
+ 898 1277
= 8532 810
imp 8531 8533
imp 764 8534
all 8535
+ 826 1230
= 8537 8
+ 907 1286
= 8539 382
imp 8538 8540
imp 815 8541
all 8542
all 8543
spec 2456 1187 2457
spec 8544 1 8545
spec 8536 3542 8546
spec 8529 8 8547
mp 764 8548 882
+ 937 1314
= 8550 3638
imp 3399 8551
imp 764 8552
+ 946 1322
= 8554 810
imp 3405 8555
imp 764 8556
all 8557
+ 957 1331
= 8559 382
imp 3412 8560
imp 815 8561
all 8562
all 8563
spec 7214 750 7215
spec 8564 1 8565
spec 8558 741 8566
spec 8553 20 8567
mp 764 8568 882
mp 3397 8569 3500
mp 8523 8549 8570
mp 8495 8521 8571
= 7444 2616
imp 1475 8573
imp 2615 8574
= 7463 11
imp 1475 8576
imp 2620 8577
all 8578
spec 2632 54 2633
spec 8579 759 8580
spec 8575 1189 8581
mp 2613 8582 2896
mp 1450 8583 1539
subst 8479 8493 3544 8572 8584
mp 8478 8492 8585
subst 8303 8304 7512 8477 8586
spec 464 7451 549
subst 8300 8301 7512 8587 8588
mp 8276 8299 8589
mp 2236 8590 3189
subst 7505 8017 7512 8275 8591
subst 7505 7512 7496 8016 8592
mp 7502 7503 8593
intro 8594
mp 7462 7500 8595
= 507 687
imp 8597 83
all 8598
imp 8599 83
= 7471 3214
imp 8601 83
all 8602
imp 8603 83
imp 6287 8604
imp 8600 8605
= 507 708
imp 8607 83
all 8608
imp 8609 83
+ 7820 0
= 8611 3227
imp 8612 83
all 8613
imp 8614 83
imp 97 8615
imp 8610 8616
all 8617
= 507 101
imp 8619 83
all 8620
imp 8621 83
= 8611 124
imp 8623 83
all 8624
imp 8625 83
imp 97 8626
imp 8622 8627
all 8628
all 8629
spec 133 506 549
spec 8630 601 8631
spec 8618 601 8632
spec 8606 54 8633
mp 613 8634 549
mp 619 8635 549
mp 7458 8596 8636
mp 7450 7452 8637
intro 8638
mp 7442 7443 8639
mp 613 549 8640
mp 3875 7441 8641
mp 608 549 8642
intro 8643
mp 614 3874 8644
intro 8645
dne 8646
mp 608 549 8647
intro 8648
gen 8649
mp 606 549 8650
intro 8651
dne 8652
mp 600 549 8653
intro 8654
gen 8655
mp 567 549 8656
intro 8657
dne 8658
intro 8659
mp 594 549 549
intro 8661
intro 8662
mp 596 549 8663
intro 8664
dne 8665
mp 594 8660 8666
intro 8667
mp 589 549 549
intro 8669
intro 8670
mp 596 549 8671
intro 8672
dne 8673
mp 589 8668 8674
intro 8675
mp 568 549 549
intro 8677
intro 8678
mp 570 549 8679
intro 8680
dne 8681
mp 568 8676 8682
intro 8683
mp 562 549 549
intro 8685
intro 8686
mp 570 549 8687
intro 8688
dne 8689
mp 562 8684 8690
intro 8691
= 579 1
imp 8693 83
all 8694
imp 8695 83
imp 8696 83
+ 601 0
= 8698 8
imp 8699 83
all 8700
imp 8701 83
imp 8702 83
= 10 601
imp 8704 83
all 8705
imp 8706 83
imp 8703 8707
spec 293 552 549
spec 8708 1 8709
= 196 1
imp 8711 83
all 8712
imp 8713 83
spec 161 1 549
= 196 601
imp 8716 83
all 8717
imp 8718 83
imp 8702 200
imp 8719 8720
imp 97 200
imp 278 8722
all 8723
spec 114 54 549
spec 8724 552 8725
spec 8721 1 8726
= 1117 552
spec 556 101 549
= 1460 0
+ 765 54
+ 466 8731
+ 734 8732
+ 51 8733
= 0 501
= 501 0
+ 765 1
+ 466 8737
+ 734 8738
+ 51 8739
+ 736 54
+ 466 8741
+ 734 8742
+ 51 8743
+ 8740 8744
+ 8739 8743
= 8746 8733
+ 792 1
+ 736 8748
+ 466 8749
+ 737 54
+ 736 8751
+ 466 8752
+ 8750 8753
+ 792 54
+ 736 8755
+ 466 8756
= 8754 8757
+ 51 8750
+ 51 8753
+ 8759 8760
+ 51 8757
= 8761 8762
imp 8758 8763
imp 764 8764
= 2722 8
+ 51 1641
+ 51 750
+ 8767 8768
= 8769 810
imp 8766 8770
imp 764 8771
all 8772
= 2724 8
= 2726 382
imp 8774 8775
imp 815 8776
all 8777
all 8778
+ 1662 101
= 8780 8
+ 1734 848
= 8782 382
imp 8781 8783
imp 815 8784
all 8785
all 8786
all 8787
spec 864 8739 876
spec 8788 8743 8789
spec 8779 1 8790
spec 8773 8733 8791
spec 8765 0 8792
mp 764 8793 882
+ 8738 8742
= 8795 8732
+ 8749 8752
= 8797 8756
+ 51 8749
+ 51 8752
+ 8799 8800
+ 51 8756
= 8801 8802
imp 8798 8803
imp 764 8804
= 2761 8
+ 51 1640
+ 51 749
+ 8807 8808
= 8809 810
imp 8806 8810
imp 764 8811
all 8812
= 2763 8
= 2765 382
imp 8814 8815
imp 815 8816
all 8817
all 8818
+ 1661 101
= 8820 8
+ 1773 848
= 8822 382
imp 8821 8823
imp 815 8824
all 8825
all 8826
all 8827
spec 864 8738 876
spec 8828 8742 8829
spec 8819 1 8830
spec 8813 8732 8831
spec 8805 8 8832
mp 764 8833 882
+ 8737 8741
= 8835 8731
+ 8748 8751
= 8837 8755
+ 51 8748
+ 51 8751
+ 8839 8840
+ 51 8755
= 8841 8842
imp 8838 8843
imp 764 8844
= 2800 8
+ 51 1639
+ 51 748
+ 8847 8848
= 8849 810
imp 8846 8850
imp 764 8851
all 8852
= 2802 8
= 2804 382
imp 8854 8855
imp 815 8856
all 8857
all 8858
+ 1660 101
= 8860 8
+ 1804 848
= 8862 382
imp 8861 8863
imp 815 8864
all 8865
all 8866
all 8867
spec 864 8737 876
spec 8868 8741 8869
spec 8859 1 8870
spec 8853 8731 8871
spec 8845 20 8872
mp 764 8873 882
spec 2842 101 2864
mp 933 8875 1001
mp 1098 8876 1141
mp 8836 8874 8877
mp 8796 8834 8878
mp 8747 8794 8879
= 54 8744
= 101 8740
+ 734 8750
= 116 8883
+ 8883 0
= 501 8885
imp 1475 8886
imp 8884 8887
= 297 8
= 601 11
imp 1475 8890
imp 8889 8891
all 8892
+ 473 20
= 8894 11
imp 340 8895
imp 4752 8896
all 8897
all 8898
spec 462 101 549
spec 8899 54 8900
spec 8893 8740 8901
spec 8888 8744 8902
= 0 8883
= 8883 0
+ 1 8739
+ 1 8750
= 8907 5
= 8750 0
+ 1 8738
+ 1 8749
= 8911 5
= 8749 0
+ 1 8737
+ 1 8748
= 8915 5
= 8748 0
= 8748 2
refl 8737
law 8919
subst 8918 765 101 4874 8920
subst 8917 4864 101 4866 8921
refl 8914
law 8923
subst 8916 8737 101 8922 8924
+ 0 8748
= 8749 8926
refl 8738
law 8928
subst 8927 466 1 1922 8929
subst 8913 8914 621 8925 8930
subst 8913 621 101 4851 8931
refl 8910
law 8933
subst 8912 8738 101 8932 8934
+ 0 8749
= 8750 8936
refl 8739
law 8938
subst 8937 734 1 1614 8939
subst 8909 8910 621 8935 8940
subst 8909 621 101 4851 8941
refl 8906
law 8943
subst 8908 8739 101 8942 8944
+ 0 8750
= 8883 8946
refl 8740
law 8948
subst 8947 51 1 1625 8949
subst 8905 8906 621 8945 8950
subst 8905 621 101 4851 8951
subst 8904 8740 101 8952 8949
mp 8882 8903 8953
= 54 8743
spec 1478 8743 1480
= 54 8742
spec 1484 8742 1490
= 54 8741
spec 1494 8741 1500
spec 1504 54 1510
mp 1522 8961 1533
mp 8959 8960 8962
mp 8957 8958 8963
mp 8955 8956 8964
mp 8881 8954 8965
subst 8736 8745 8734 8880 8966
refl 552
law 8968
subst 8735 552 8734 8967 8969
+ 8744 8740
+ 8743 8739
= 8972 8733
+ 8753 8750
= 8974 8757
+ 8760 8759
= 8976 8762
imp 8975 8977
imp 764 8978
= 1723 8
+ 8768 8767
= 8981 810
imp 8980 8982
imp 764 8983
all 8984
= 1725 8
= 1728 382
imp 8986 8987
imp 815 8988
all 8989
all 8990
+ 796 101
= 8992 8
+ 1322 848
= 8994 382
imp 8993 8995
imp 815 8996
all 8997
all 8998
all 8999
spec 864 8743 876
spec 9000 8739 9001
spec 8991 1 9002
spec 8985 8733 9003
spec 8979 0 9004
mp 764 9005 882
+ 8742 8738
= 9007 8732
+ 8752 8749
= 9009 8756
+ 8800 8799
= 9011 8802
imp 9010 9012
imp 764 9013
= 1762 8
+ 8808 8807
= 9016 810
imp 9015 9017
imp 764 9018
all 9019
= 1764 8
= 1767 382
imp 9021 9022
imp 815 9023
all 9024
all 9025
+ 795 101
= 9027 8
+ 1016 848
= 9029 382
imp 9028 9030
imp 815 9031
all 9032
all 9033
all 9034
spec 864 8742 876
spec 9035 8738 9036
spec 9026 1 9037
spec 9020 8732 9038
spec 9014 8 9039
mp 764 9040 882
+ 8741 8737
= 9042 8731
+ 8751 8748
= 9044 8755
+ 8840 8839
= 9046 8842
imp 9045 9047
imp 764 9048
= 1793 8
+ 8848 8847
= 9051 810
imp 9050 9052
imp 764 9053
all 9054
= 1795 8
= 1798 382
imp 9056 9057
imp 815 9058
all 9059
all 9060
+ 794 101
= 9062 8
+ 1062 848
= 9064 382
imp 9063 9065
imp 815 9066
all 9067
all 9068
all 9069
spec 864 8741 876
spec 9070 8737 9071
spec 9061 1 9072
spec 9055 8731 9073
spec 9049 20 9074
mp 764 9075 882
spec 1828 101 1840
mp 1098 9077 1141
mp 933 9078 1001
mp 9043 9076 9079
mp 9008 9041 9080
mp 8973 9006 9081
+ 734 8753
= 54 9083
+ 9083 0
= 1460 9085
imp 1459 9086
imp 9084 9087
= 983 11
imp 4466 9089
imp 1458 9090
all 9091
spec 1469 101 1470
spec 9092 8744 9093
spec 9088 8740 9094
= 932 0
+ 736 1
+ 466 9097
+ 734 9098
+ 51 9099
+ 8744 9100
+ 8743 9099
= 9102 8743
+ 737 1
+ 736 9104
+ 466 9105
+ 8753 9106
= 9107 8753
+ 51 9106
+ 8760 9109
= 9110 8760
imp 9108 9111
imp 764 9112
= 1310 8
+ 51 1192
+ 8768 9115
= 9116 810
imp 9114 9117
imp 764 9118
all 9119
= 1312 8
+ 1314 2076
= 9122 382
imp 9121 9123
imp 815 9124
all 9125
all 9126
spec 9000 9099 9001
spec 9127 1 9128
spec 9120 8743 9129
spec 9113 0 9130
mp 764 9131 882
+ 8742 9098
= 9133 8742
+ 8752 9105
= 9135 8752
+ 51 9105
+ 8800 9137
= 9138 8800
imp 9136 9139
imp 764 9140
= 1353 8
+ 51 1191
+ 8808 9143
= 9144 810
imp 9142 9145
imp 764 9146
all 9147
= 1355 8
= 1358 382
imp 9149 9150
imp 815 9151
all 9152
all 9153
spec 9035 9098 9036
spec 9154 1 9155
spec 9148 8742 9156
spec 9141 8 9157
mp 764 9158 882
+ 8741 9097
= 9160 8741
+ 8751 9104
= 9162 8751
+ 51 9104
+ 8840 9164
= 9165 8840
imp 9163 9166
imp 764 9167
= 1384 8
+ 51 1190
+ 8848 9170
= 9171 810
imp 9169 9172
imp 764 9173
all 9174
= 1386 8
= 1389 382
imp 9176 9177
imp 815 9178
all 9179
all 9180
spec 9070 9097 9071
spec 9181 1 9182
spec 9175 8741 9183
spec 9168 20 9184
mp 764 9185 882
spec 1419 101 1440
mp 764 9187 882
mp 933 9188 1001
mp 9161 9186 9189
mp 9134 9159 9190
mp 9103 9132 9191
= 1 9100
= 932 9085
imp 2240 9194
imp 9084 9195
= 932 11
imp 2240 9197
imp 1458 9198
all 9199
spec 1469 1 1470
spec 9200 8744 9201
spec 9196 9100 9202
mp 8881 9203 8965
= 1 9099
spec 3154 9099 3155
= 1 9098
spec 3159 9098 3160
= 1 9097
spec 3164 9097 3165
spec 3169 1 3170
mp 3177 9211 3183
mp 9209 9210 9212
mp 9207 9208 9213
mp 9205 9206 9214
mp 9193 9204 9215
subst 9096 9101 8744 9192 9216
spec 464 1 549
subst 1475 932 8744 9217 9218
mp 8881 9095 9219
mp 8882 9220 8953
subst 8730 8971 8734 9082 9221
subst 8730 8734 552 8970 9222
mp 8728 8729 9223
intro 9224
mp 558 8727 9225
mp 8696 9226 549
mp 8714 8715 9227
intro 9228
mp 8697 8710 9229
mp 558 549 9230
mp 597 8692 9231
intro 9232
s 501
+ 9234 0
= 9235 101
imp 9236 83
all 9237
imp 9238 83
imp 9239 83
s 601
+ 9241 0
= 9242 8
imp 9243 83
all 9244
imp 9245 83
imp 9246 83
= 11 601
imp 9248 83
all 9249
imp 9250 83
imp 9247 9251
spec 495 552 549
spec 9252 20 9253
s 1117
+ 9255 0
= 9256 1117
imp 9257 83
all 9258
imp 9259 83
spec 161 1185 549
+ 101 9234
+ 9262 0
= 9263 1117
imp 9264 83
all 9265
imp 9266 83
= 9256 9262
imp 9268 83
all 9269
imp 9270 83
s 1460
+ 9272 0
+ 116 9241
= 9273 9274
imp 9275 83
all 9276
imp 9277 83
+ 9274 0
= 9279 8
imp 9280 83
all 9281
imp 9282 83
= 9273 8
imp 9284 83
all 9285
imp 9286 83
imp 9283 9287
imp 9278 9288
+ 3328 0
= 9290 20
imp 9291 83
all 9292
imp 9293 83
= 9290 8
imp 9295 83
all 9296
imp 9297 83
imp 97 9298
imp 9294 9299
all 9300
s 552
+ 20 9302
s 1185
spec 114 9304 549
spec 9301 9303 9305
spec 9289 1185 9306
+ 9304 101
= 9308 9303
spec 9269 101 549
+ 9255 116
= 9311 0
+ 765 506
+ 735 9313
+ 734 9314
+ 51 9315
= 0 9262
= 9262 0
+ 735 9097
+ 734 9319
+ 51 9320
+ 466 9313
+ 734 9322
+ 51 9323
+ 9321 9324
+ 9320 9323
= 9326 9315
+ 765 9104
+ 466 9328
+ 792 506
+ 736 9330
+ 466 9331
+ 9329 9332
+ 765 9330
+ 466 9334
= 9333 9335
+ 51 9329
+ 51 9332
+ 9337 9338
+ 51 9335
= 9339 9340
imp 9336 9341
imp 764 9342
+ 4484 741
= 9344 8
+ 51 4484
+ 51 741
+ 9346 9347
= 9348 810
imp 9345 9349
imp 764 9350
all 9351
+ 4492 781
= 9353 8
+ 4593 3638
= 9355 382
imp 9354 9356
imp 815 9357
all 9358
all 9359
+ 4503 101
= 9361 8
+ 4600 848
= 9363 382
imp 9362 9364
imp 815 9365
all 9366
all 9367
all 9368
spec 864 9320 876
spec 9369 9323 9370
spec 9360 1 9371
spec 9352 9315 9372
spec 9343 0 9373
mp 764 9374 882
+ 9319 9322
= 9376 9314
+ 9328 9331
= 9378 9334
+ 51 9328
+ 51 9331
+ 9380 9381
+ 51 9334
= 9382 9383
imp 9379 9384
imp 764 9385
+ 4483 740
= 9387 8
+ 51 4483
+ 51 740
+ 9389 9390
= 9391 810
imp 9388 9392
imp 764 9393
all 9394
+ 4491 780
= 9396 8
+ 4635 1010
= 9398 382
imp 9397 9399
imp 815 9400
all 9401
all 9402
+ 4502 101
= 9404 8
+ 4642 848
= 9406 382
imp 9405 9407
imp 815 9408
all 9409
all 9410
all 9411
spec 864 9319 876
spec 9412 9322 9413
spec 9403 1 9414
spec 9395 9314 9415
spec 9386 8 9416
mp 764 9417 882
+ 9097 9313
= 9419 9313
+ 9104 9330
= 9421 9330
+ 55 9104
+ 51 9330
+ 9423 9424
+ 55 9330
= 9425 9426
imp 9422 9427
imp 933 9428
+ 1190 739
= 9430 8
+ 55 1190
+ 51 739
+ 9432 9433
= 9434 948
imp 9431 9435
imp 933 9436
all 9437
+ 1201 779
= 9439 8
+ 4677 1056
= 9441 382
imp 9440 9442
imp 953 9443
all 9444
all 9445
+ 1216 101
= 9447 8
+ 4684 848
= 9449 382
imp 9448 9450
imp 953 9451
all 9452
all 9453
all 9454
spec 982 9097 995
spec 9455 9313 9456
spec 9446 54 9457
spec 9438 9313 9458
spec 9429 20 9459
mp 933 9460 1001
+ 1 506
= 9462 506
+ 1415 1102
= 9464 1102
imp 9463 9465
imp 1098 9466
= 9462 8
= 9464 948
imp 9468 9469
imp 1098 9470
all 9471
= 9464 382
imp 9468 9473
imp 1111 9474
all 9475
all 9476
spec 4732 506 4733
spec 9477 54 9478
spec 9472 506 9479
spec 9467 101 9480
mp 1098 9481 1141
spec 6 506 549
mp 9463 9482 9483
mp 9420 9461 9484
mp 9377 9418 9485
mp 9327 9375 9486
= 9302 9324
= 20 9321
+ 734 9329
= 101 9490
= 9234 0
+ 9490 0
= 9262 9493
imp 9492 9494
imp 9491 9495
= 116 8
= 9241 0
= 9274 11
imp 9498 9499
imp 9497 9500
all 9501
+ 297 20
= 9503 11
imp 340 9504
imp 8889 9505
all 9506
all 9507
spec 462 20 549
spec 9508 9302 9509
spec 9502 9321 9510
spec 9496 9324 9511
= 0 9490
= 9490 0
+ 1 9320
+ 1 9329
= 9516 5
= 9329 0
+ 1 9319
+ 1 9328
= 9520 5
= 9328 0
+ 20 9097
+ 101 9104
= 9524 102
= 9104 0
= 9104 2
refl 9097
law 9528
subst 9527 736 1 1592 9529
subst 9526 763 1 1561 9530
refl 9523
law 9532
subst 9525 9097 1 9531 9533
+ 0 9104
= 9328 9535
refl 9319
law 9537
subst 9536 735 20 1603 9538
subst 9522 9523 1553 9534 9539
subst 9522 1553 20 1555 9540
refl 9519
law 9542
subst 9521 9319 20 9541 9543
+ 0 9328
= 9329 9545
refl 9320
law 9547
subst 9546 734 1 1614 9548
subst 9518 9519 607 9544 9549
subst 9518 607 20 1544 9550
refl 9515
law 9552
subst 9517 9320 20 9551 9553
+ 0 9329
= 9490 9555
refl 9321
law 9557
subst 9556 51 1 1625 9558
subst 9514 9515 607 9554 9559
subst 9514 607 20 1544 9560
subst 9513 9321 20 9561 9558
mp 9489 9512 9562
+ 54 552
+ 54 501
= 9565 0
+ 8744 8734
+ 8743 8733
= 9568 9323
+ 8753 8757
= 9570 9332
+ 8760 8762
= 9572 9338
imp 9571 9573
imp 764 9574
= 930 8
+ 51 756
+ 8768 9577
= 9578 810
imp 9576 9579
imp 764 9580
all 9581
= 934 8
= 3758 382
imp 9583 9584
imp 815 9585
all 9586
all 9587
spec 9000 8733 9001
spec 9588 1 9589
spec 9582 9323 9590
spec 9575 0 9591
mp 764 9592 882
+ 8742 8732
= 9594 9322
+ 8752 8756
= 9596 9331
+ 8800 8802
= 9598 9381
imp 9597 9599
imp 764 9600
= 1003 8
+ 51 755
+ 8808 9603
= 9604 810
imp 9602 9605
imp 764 9606
all 9607
= 1005 8
= 1009 382
imp 9609 9610
imp 815 9611
all 9612
all 9613
spec 9035 8732 9036
spec 9614 1 9615
spec 9608 9322 9616
spec 9601 8 9617
mp 764 9618 882
+ 8741 8731
= 9620 9313
+ 8751 8755
= 9622 9330
+ 8840 8842
= 9624 9424
imp 9623 9625
imp 764 9626
= 1049 8
+ 51 754
+ 8848 9629
= 9630 810
imp 9628 9631
imp 764 9632
all 9633
= 1051 8
= 1055 382
imp 9635 9636
imp 815 9637
all 9638
all 9639
spec 9070 8731 9071
spec 9640 1 9641
spec 9634 9313 9642
spec 9627 20 9643
mp 764 9644 882
spec 1105 101 1139
mp 1098 9646 1141
mp 1096 9647 1151
mp 9621 9645 9648
mp 9595 9619 9649
mp 9569 9593 9650
= 552 8734
= 9565 9085
imp 8736 9653
imp 9084 9654
= 601 0
+ 54 601
= 9657 11
imp 9656 9658
imp 1458 9659
all 9660
spec 1469 552 1470
spec 9661 8744 9662
spec 9655 8734 9663
mp 8881 9664 8965
mp 9652 9665 8967
subst 9566 9567 9324 9651 9666
spec 464 552 549
subst 9492 9564 9324 9667 9668
mp 9488 9563 9669
subst 9318 9325 9316 9487 9670
refl 9303
law 9672
subst 9317 9303 9316 9671 9673
+ 736 506
+ 735 9675
+ 734 9676
+ 51 9677
+ 9678 8740
+ 9677 8739
= 9680 9315
+ 737 506
+ 765 9682
+ 466 9683
+ 9684 8750
= 9685 9335
+ 51 9684
+ 9687 8759
= 9688 9340
imp 9686 9689
imp 764 9690
+ 792 7515
+ 736 9692
+ 9693 1641
= 9694 8
+ 51 9693
+ 9696 8767
= 9697 810
imp 9695 9698
imp 764 9699
all 9700
+ 738 7524
+ 737 9702
+ 9703 1650
= 9704 8
+ 51 9703
+ 9706 1727
= 9707 382
imp 9705 9708
imp 815 9709
all 9710
all 9711
+ 772 7542
+ 747 9713
+ 9714 101
= 9715 8
+ 51 9714
+ 9717 848
= 9718 382
imp 9716 9719
imp 815 9720
all 9721
all 9722
all 9723
spec 864 9677 876
spec 9724 8739 9725
spec 9712 1 9726
spec 9701 9315 9727
spec 9691 0 9728
mp 764 9729 882
+ 9676 8738
= 9731 9314
+ 9683 8749
= 9733 9334
+ 51 9683
+ 9735 8799
= 9736 9383
imp 9734 9737
imp 764 9738
+ 9692 1640
= 9740 8
+ 51 9692
+ 9742 8807
= 9743 810
imp 9741 9744
imp 764 9745
all 9746
+ 9702 1649
= 9748 8
+ 51 9702
+ 9750 1766
= 9751 382
imp 9749 9752
imp 815 9753
all 9754
all 9755
+ 9713 101
= 9757 8
+ 51 9713
+ 9759 848
= 9760 382
imp 9758 9761
imp 815 9762
all 9763
all 9764
all 9765
spec 864 9676 876
spec 9766 8738 9767
spec 9756 1 9768
spec 9747 9314 9769
spec 9739 8 9770
mp 764 9771 882
+ 9675 8737
= 9773 9313
+ 9682 8748
= 9775 9330
+ 55 9682
+ 9777 8839
= 9778 9426
imp 9776 9779
imp 933 9780
+ 7515 1639
= 9782 8
+ 55 7515
+ 9784 8847
= 9785 948
imp 9783 9786
imp 933 9787
all 9788
+ 7524 1648
= 9790 8
+ 55 7524
+ 9792 1797
= 9793 382
imp 9791 9794
imp 953 9795
all 9796
all 9797
+ 7542 101
= 9799 8
+ 55 7542
+ 9801 848
= 9802 382
imp 9800 9803
imp 953 9804
all 9805
all 9806
all 9807
spec 982 9675 995
spec 9808 8737 9809
spec 9798 54 9810
spec 9789 9313 9811
spec 9781 20 9812
mp 933 9813 1001
+ 7764 1824
= 9815 1102
imp 2199 9816
imp 1098 9817
= 9815 948
imp 2204 9819
imp 1098 9820
all 9821
= 9815 382
imp 2204 9823
imp 1111 9824
all 9825
all 9826
spec 7786 1 7787
spec 9827 54 9828
spec 9822 506 9829
spec 9818 101 9830
mp 1098 9831 1141
mp 2199 9832 2229
mp 9774 9814 9833
mp 9732 9772 9834
mp 9681 9730 9835
= 9304 9678
+ 734 9684
= 9255 9838
+ 9838 0
= 9311 9840
imp 1459 9841
imp 9839 9842
= 9272 8
+ 9272 297
= 9845 11
imp 4466 9846
imp 9844 9847
all 9848
= 3328 8
= 3332 11
imp 340 9851
imp 9850 9852
all 9853
all 9854
spec 462 9304 549
spec 9855 101 9856
spec 9849 9678 9857
spec 9843 8740 9858
= 9255 0
+ 54 1185
+ 54 1117
= 9862 0
+ 735 8741
+ 734 9864
+ 51 9865
+ 8744 9866
+ 8743 9865
= 9868 9677
+ 765 8751
+ 466 9870
+ 8753 9871
= 9872 9684
+ 51 9871
+ 8760 9874
= 9875 9687
imp 9873 9876
imp 764 9877
+ 736 5347
+ 750 9879
= 9880 8
+ 51 9879
+ 8768 9882
= 9883 810
imp 9881 9884
imp 764 9885
all 9886
+ 737 5355
+ 769 9888
= 9889 8
+ 51 9888
+ 1314 9891
= 9892 382
imp 9890 9893
imp 815 9894
all 9895
all 9896
spec 9000 9865 9001
spec 9897 1 9898
spec 9887 9677 9899
spec 9878 0 9900
mp 764 9901 882
+ 8742 9864
= 9903 9676
+ 8752 9870
= 9905 9683
+ 51 9870
+ 8800 9907
= 9908 9735
imp 9906 9909
imp 764 9910
+ 749 5347
= 9912 8
+ 51 5347
+ 8808 9914
= 9915 810
imp 9913 9916
imp 764 9917
all 9918
+ 768 5355
= 9920 8
+ 51 5355
+ 1007 9922
= 9923 382
imp 9921 9924
imp 815 9925
all 9926
all 9927
spec 9035 9864 9036
spec 9928 1 9929
spec 9919 9676 9930
spec 9911 8 9931
mp 764 9932 882
+ 8741 8741
= 9934 9675
+ 8751 8751
= 9936 9682
+ 55 8751
+ 8840 9938
= 9939 9777
imp 9937 9940
imp 1098 9941
= 7944 8
+ 55 748
+ 8848 9944
= 9945 948
imp 9943 9946
imp 1098 9947
all 9948
= 7946 8
+ 1053 5537
= 9951 382
imp 9950 9952
imp 1111 9953
all 9954
all 9955
+ 1062 1119
= 9957 382
imp 9063 9958
imp 1111 9959
all 9960
all 9961
all 9962
spec 1134 8741 1135
spec 9963 8741 9964
spec 9956 54 9965
spec 9949 9675 9966
spec 9942 20 9967
mp 1098 9968 1141
spec 7975 101 7987
mp 764 9970 882
mp 1096 9971 1151
mp 9935 9969 9972
mp 9904 9933 9973
mp 9869 9902 9974
= 1185 9866
= 9862 9085
imp 1186 9977
imp 9084 9978
+ 54 1460
= 9980 11
imp 8730 9981
imp 1458 9982
all 9983
spec 1469 1185 1470
spec 9984 8744 9985
spec 9979 9866 9986
mp 8881 9987 8965
+ 8744 9321
+ 8743 9320
= 9990 9865
+ 8753 9329
= 9992 9871
+ 8760 9337
= 9994 9874
imp 9993 9995
imp 764 9996
+ 750 4484
= 9998 8
+ 8768 9346
= 10000 810
imp 9999 10001
imp 764 10002
all 10003
+ 769 4492
= 10005 8
+ 1314 4593
= 10007 382
imp 10006 10008
imp 815 10009
all 10010
all 10011
spec 9000 9320 9001
spec 10012 1 10013
spec 10004 9865 10014
spec 9997 0 10015
mp 764 10016 882
+ 8742 9319
= 10018 9864
+ 8752 9328
= 10020 9870
+ 8800 9380
= 10022 9907
imp 10021 10023
imp 764 10024
= 5918 8
+ 8808 9389
= 10027 810
imp 10026 10028
imp 764 10029
all 10030
= 5920 8
+ 1007 4635
= 10033 382
imp 10032 10034
imp 815 10035
all 10036
all 10037
spec 9035 9319 9036
spec 10038 1 10039
spec 10031 9864 10040
spec 10025 8 10041
mp 764 10042 882
+ 8840 9423
= 10044 9938
imp 9163 10045
imp 1098 10046
+ 8848 9432
= 10048 948
imp 9169 10049
imp 1098 10050
all 10051
= 5949 382
imp 9176 10053
imp 1111 10054
all 10055
all 10056
spec 9963 9097 9964
spec 10057 54 10058
spec 10052 8741 10059
spec 10047 20 10060
mp 1098 10061 1141
mp 9161 10062 9189
mp 10019 10043 10063
mp 9991 10017 10064
= 1117 9085
imp 1453 10066
imp 9084 10067
spec 1464 8744 1471
spec 10068 9321 10069
mp 8881 10070 8965
mp 9489 10071 9562
subst 1186 9989 9866 10065 10072
mp 9976 9988 10073
subst 9863 9867 9678 9975 10074
spec 464 1185 549
subst 9860 9861 9678 10075 10076
mp 9837 9859 10077
mp 8882 10078 8953
subst 9312 9679 9316 9836 10079
subst 9312 9316 9303 9674 10080
mp 9309 9310 10081
intro 10082
mp 9271 9307 10083
= 117 54
imp 10085 83
all 10086
imp 10087 83
= 9279 3811
imp 10089 83
all 10090
imp 10091 83
imp 9246 10092
imp 10088 10093
+ 9503 0
= 10095 3811
imp 10096 83
all 10097
imp 10098 83
imp 97 10099
imp 6279 10100
all 10101
= 620 101
imp 10103 83
all 10104
imp 10105 83
+ 8894 0
= 10107 124
imp 10108 83
all 10109
imp 10110 83
imp 97 10111
imp 10106 10112
all 10113
all 10114
spec 133 20 549
spec 10115 54 10116
spec 10102 9302 10117
spec 10094 20 10118
mp 500 10119 549
mp 9239 10120 549
mp 9267 10084 10121
mp 9260 9261 10122
intro 10123
mp 9240 9254 10124
mp 576 549 10125
mp 577 9233 10126
intro 10127
mp 571 10128 9231
intro 10129
imp 598 83
imp 585 10131
mp 598 549 549
intro 10133
intro 10134
mp 10132 549 10135
intro 10136
dne 10137
mp 598 10130 10138
intro 10139
mp 585 549 549
intro 10141
intro 10142
mp 10132 549 10143
intro 10144
dne 10145
mp 585 10140 10146
intro 10147
imp 584 83
imp 578 10149
mp 584 549 549
intro 10151
intro 10152
mp 10150 549 10153
intro 10154
dne 10155
mp 584 10148 10156
intro 10157
mp 578 549 549
intro 10159
intro 10160
mp 10150 549 10161
intro 10162
dne 10163
mp 578 10158 10164
intro 10165
imp 572 83
imp 554 10167
mp 572 549 549
intro 10169
intro 10170
mp 10168 549 10171
intro 10172
dne 10173
mp 572 10166 10174
intro 10175
mp 554 549 549
intro 10177
intro 10178
mp 10168 549 10179
intro 10180
dne 10181
mp 554 10176 10182
intro 10183
mp 524 549 10184
= 11 1
imp 10186 83
all 10187
imp 10188 83
spec 194 0 549
spec 193 1 10190
imp 200 83
imp 10192 10189
spec 495 1 549
spec 10193 0 10194
+ 1 501
+ 10196 8
s 10197
+ 10198 0
= 10199 10197
imp 10200 83
all 10201
imp 10202 83
+ 1 552
+ 10204 0
spec 161 10205 549
+ 116 9
+ 10207 54
+ 10208 0
= 10209 10197
imp 10210 83
all 10211
imp 10212 83
= 10199 10208
imp 10214 83
all 10215
imp 10216 83
+ 1 601
+ 10218 20
s 10219
+ 10220 0
+ 297 148
+ 10222 54
= 10221 10223
imp 10224 83
all 10225
imp 10226 83
+ 10223 0
= 10228 8
imp 10229 83
all 10230
imp 10231 83
= 10221 8
imp 10233 83
all 10234
imp 10235 83
imp 10232 10236
imp 10227 10237
+ 1 609
+ 10239 101
s 10240
+ 10241 0
= 10242 20
imp 10243 83
all 10244
imp 10245 83
= 10242 8
imp 10247 83
all 10248
imp 10249 83
imp 97 10250
imp 10246 10251
all 10252
+ 101 173
+ 10254 54
s 10205
spec 114 10256 549
spec 10253 10255 10257
spec 10238 10205 10258
+ 10256 1
= 10260 10255
spec 10215 1 549
+ 10198 1
= 10263 0
+ 55 9323
= 0 10208
= 10208 0
+ 55 8733
+ 10268 8744
+ 8733 8743
= 10270 9323
+ 8757 8753
= 10272 9332
+ 55 8757
+ 10274 8760
+ 55 9332
= 10275 10276
imp 10273 10277
imp 933 10278
= 3396 8
+ 55 756
+ 10281 8768
= 10282 948
imp 10280 10283
imp 933 10284
all 10285
= 3398 8
+ 2338 1314
= 10288 382
imp 10287 10289
imp 953 10290
all 10291
all 10292
+ 802 101
= 10294 8
+ 2343 848
= 10296 382
imp 10295 10297
imp 953 10298
all 10299
all 10300
all 10301
spec 982 8733 995
spec 10302 8743 10303
spec 10293 54 10304
spec 10286 9323 10305
spec 10279 0 10306
mp 933 10307 1001
+ 8732 8742
= 10309 9322
+ 8756 8752
= 10311 9331
+ 8802 8800
= 10313 9381
imp 10312 10314
imp 764 10315
= 3424 8
+ 9603 8808
= 10318 810
imp 10317 10319
imp 764 10320
all 10321
= 3426 8
= 3428 382
imp 10323 10324
imp 815 10325
all 10326
all 10327
+ 801 101
= 10329 8
+ 1017 848
= 10331 382
imp 10330 10332
imp 815 10333
all 10334
all 10335
all 10336
spec 864 8732 876
spec 10337 8742 10338
spec 10328 1 10339
spec 10322 9322 10340
spec 10316 8 10341
mp 764 10342 882
+ 8731 8741
= 10344 9313
+ 8755 8751
= 10346 9330
+ 8842 8840
= 10348 9424
imp 10347 10349
imp 764 10350
= 3452 8
+ 9629 8848
= 10353 810
imp 10352 10354
imp 764 10355
all 10356
= 3454 8
= 3456 382
imp 10358 10359
imp 815 10360
all 10361
all 10362
+ 800 101
= 10364 8
+ 1063 848
= 10366 382
imp 10365 10367
imp 815 10368
all 10369
all 10370
all 10371
spec 864 8731 876
spec 10372 8741 10373
spec 10363 1 10374
spec 10357 9313 10375
spec 10351 20 10376
mp 764 10377 882
spec 3483 101 3495
mp 933 10379 1001
mp 1096 10380 1151
mp 10345 10378 10381
mp 10310 10343 10382
mp 10271 10308 10383
= 10254 10268
* 54 8
+ 10386 8757
= 10207 10387
+ 10387 0
= 10208 10389
imp 1475 10390
imp 10388 10391
= 10222 8
= 10223 11
imp 1475 10394
imp 10393 10395
all 10396
+ 473 208
= 10398 8
+ 10398 20
= 10400 11
imp 340 10401
imp 10399 10402
all 10403
all 10404
spec 462 10254 549
spec 10405 54 10406
spec 10397 10268 10407
spec 10392 8744 10408
= 10207 0
+ 55 8743
+ 8740 10411
+ 55 8753
+ 8759 10413
= 10414 10274
imp 8758 10415
imp 1098 10416
+ 55 750
+ 8767 10418
= 10419 948
imp 8766 10420
imp 1098 10421
all 10422
+ 1727 936
= 10424 382
imp 8774 10425
imp 1111 10426
all 10427
all 10428
+ 1734 1119
= 10430 382
imp 8781 10431
imp 1111 10432
all 10433
all 10434
all 10435
spec 1134 8739 1135
spec 10436 8743 10437
spec 10429 54 10438
spec 10423 8733 10439
spec 10417 0 10440
mp 1098 10441 1141
mp 8747 10442 8879
= 173 10411
= 9 0
= 10207 8885
imp 10445 10446
imp 8884 10447
= 148 0
= 10222 11
imp 10449 10450
imp 8889 10451
all 10452
spec 8899 173 8900
spec 10453 8740 10454
spec 10448 10411 10455
mp 8882 10456 8953
= 3811 0
+ 55 9099
+ 8744 10459
+ 55 9106
+ 8760 10461
= 10462 10413
imp 9108 10463
imp 1098 10464
+ 55 1192
+ 8768 10466
= 10467 948
imp 9114 10468
imp 1098 10469
all 10470
= 1316 382
imp 9121 10472
imp 1111 10473
all 10474
all 10475
+ 1322 1119
= 10477 382
imp 8993 10478
imp 1111 10479
all 10480
all 10481
all 10482
spec 1134 8743 1135
spec 10483 9099 10484
spec 10476 54 10485
spec 10471 8743 10486
spec 10465 0 10487
mp 1098 10488 1141
mp 9103 10489 9191
= 0 10459
= 3811 9085
imp 93 10492
imp 9084 10493
spec 1469 0 1470
spec 1468 8744 10495
spec 10494 10459 10496
mp 8881 10497 8965
+ 10386 9106
= 0 10499
= 10499 0
add0 0
law 10502
+ 0 9099
+ 8 9106
= 10505 11
= 9106 0
+ 1 9098
+ 1 9105
= 10509 5
= 9105 0
+ 1 9097
+ 1 9104
= 10513 5
refl 10512
law 10515
subst 10514 9097 1 9531 10516
= 9105 9535
refl 9098
law 10519
subst 10518 466 1 1922 10520
subst 10511 10512 763 10517 10521
subst 10511 763 1 1561 10522
refl 10508
law 10524
subst 10510 9098 1 10523 10525
+ 0 9105
= 9106 10527
refl 9099
law 10529
subst 10528 734 1 1614 10530
subst 10507 10508 763 10526 10531
subst 10507 763 1 1561 10532
refl 10504
law 10534
subst 10506 9099 1 10533 10535
+ 0 9106
= 10499 10537
spec 56 0 549
refl 10459
law 10540
subst 10538 55 0 10539 10541
subst 10501 10504 2 10536 10542
subst 10501 2 0 10503 10543
subst 10500 10459 0 10544 10541
mp 10491 10498 10545
subst 10458 10460 10411 10490 10546
spec 464 0 549
subst 10445 196 10411 10547 10548
mp 10444 10457 10549
subst 10410 10412 10268 10443 10550
mp 10385 10409 10551
mp 8881 10552 9219
subst 10267 10269 10265 10384 10553
refl 10255
law 10555
subst 10266 10255 10265 10554 10556
+ 10265 9100
+ 9323 9099
= 10559 9323
+ 9332 9106
= 10561 9332
+ 10276 9109
= 10563 10276
imp 10562 10564
imp 933 10565
= 2072 8
+ 55 741
+ 10568 9115
= 10569 948
imp 10567 10570
imp 933 10571
all 10572
= 2074 8
= 2077 382
imp 10574 10575
imp 953 10576
all 10577
all 10578
+ 1975 101
= 10580 8
+ 2083 848
= 10582 382
imp 10581 10583
imp 953 10584
all 10585
all 10586
all 10587
spec 982 9323 995
spec 10588 9099 10589
spec 10579 54 10590
spec 10573 9323 10591
spec 10566 0 10592
mp 933 10593 1001
+ 9322 9098
= 10595 9322
+ 9331 9105
= 10597 9331
+ 9381 9137
= 10599 9381
imp 10598 10600
imp 764 10601
= 2116 8
+ 9390 9143
= 10604 810
imp 10603 10605
imp 764 10606
all 10607
= 2118 8
= 2120 382
imp 10609 10610
imp 815 10611
all 10612
all 10613
+ 1974 101
= 10615 8
+ 2126 848
= 10617 382
imp 10616 10618
imp 815 10619
all 10620
all 10621
all 10622
spec 864 9322 876
spec 10623 9098 10624
spec 10614 1 10625
spec 10608 9322 10626
spec 10602 8 10627
mp 764 10628 882
+ 9313 9097
= 10630 9313
+ 9330 9104
= 10632 9330
+ 9424 9164
= 10634 9424
imp 10633 10635
imp 764 10636
= 2157 8
+ 9433 9170
= 10639 810
imp 10638 10640
imp 764 10641
all 10642
= 2159 8
= 2161 382
imp 10644 10645
imp 815 10646
all 10647
all 10648
+ 1973 101
= 10650 8
+ 2167 848
= 10652 382
imp 10651 10653
imp 815 10654
all 10655
all 10656
all 10657
spec 864 9313 876
spec 10658 9097 10659
spec 10649 1 10660
spec 10643 9313 10661
spec 10637 20 10662
mp 764 10663 882
spec 2203 101 2226
mp 933 10665 1001
mp 2199 10666 2229
mp 10631 10664 10667
mp 10596 10629 10668
mp 10560 10594 10669
= 10256 10265
+ 10386 9332
= 10198 10672
+ 10672 0
= 10263 10674
imp 2240 10675
imp 10673 10676
= 10220 8
+ 10220 1
= 10679 11
imp 2240 10680
imp 10678 10681
all 10682
= 10241 8
+ 10241 20
= 10685 11
imp 340 10686
imp 10684 10687
all 10688
all 10689
spec 462 10256 549
spec 10690 1 10691
spec 10683 10265 10692
spec 10677 9100 10693
= 10198 0
+ 54 10205
+ 54 10197
= 10697 0
+ 8744 10268
+ 8760 10274
= 10700 10276
imp 9571 10701
imp 1098 10702
+ 8768 10281
= 10704 948
imp 9576 10705
imp 1098 10706
all 10707
= 2339 382
imp 9583 10709
imp 1111 10710
all 10711
all 10712
spec 10483 8733 10484
spec 10713 54 10714
spec 10708 9323 10715
spec 10703 0 10716
mp 1098 10717 1141
mp 9569 10718 9650
= 10205 10268
= 10197 0
= 10697 9085
imp 10721 10722
imp 9084 10723
= 10219 0
+ 54 10219
= 10726 11
imp 10725 10727
imp 1458 10728
all 10729
spec 1469 10205 1470
spec 10730 8744 10731
spec 10724 10268 10732
mp 8881 10733 8965
+ 8734 10459
+ 8733 9099
= 10736 8733
+ 8757 9106
= 10738 8757
+ 8762 10461
= 10740 10274
imp 10739 10741
imp 1098 10742
= 2463 8
+ 9577 10466
= 10745 948
imp 10744 10746
imp 1098 10747
all 10748
= 2465 8
= 2467 382
imp 10750 10751
imp 1111 10752
all 10753
all 10754
+ 946 1119
= 10756 382
imp 10295 10757
imp 1111 10758
all 10759
all 10760
all 10761
spec 1134 8733 1135
spec 10762 9099 10763
spec 10755 54 10764
spec 10749 8733 10765
spec 10743 0 10766
mp 1098 10767 1141
+ 8732 9098
= 10769 8732
+ 8756 9105
= 10771 8756
+ 8802 9137
= 10773 8802
imp 10772 10774
imp 764 10775
= 2502 8
+ 9603 9143
= 10778 810
imp 10777 10779
imp 764 10780
all 10781
= 2504 8
= 2506 382
imp 10783 10784
imp 815 10785
all 10786
all 10787
spec 10337 9098 10338
spec 10788 1 10789
spec 10782 8732 10790
spec 10776 8 10791
mp 764 10792 882
+ 8731 9097
= 10794 8731
+ 8755 9104
= 10796 8755
+ 8842 9164
= 10798 8842
imp 10797 10799
imp 764 10800
= 2541 8
+ 9629 9170
= 10803 810
imp 10802 10804
imp 764 10805
all 10806
= 2543 8
= 2545 382
imp 10808 10809
imp 815 10810
all 10811
all 10812
spec 10372 9097 10373
spec 10813 1 10814
spec 10807 8731 10815
spec 10801 20 10816
mp 764 10817 882
spec 2583 101 2603
mp 933 10819 1001
mp 933 10820 1001
mp 10795 10818 10821
mp 10770 10793 10822
mp 10737 10768 10823
= 10204 8734
+ 734 8757
= 10196 10826
+ 10826 0
= 10197 10828
imp 93 10829
imp 10827 10830
= 10218 8
= 10219 11
imp 340 10833
imp 10832 10834
all 10835
= 10239 8
+ 10239 20
= 10838 11
imp 340 10839
imp 10837 10840
all 10841
all 10842
spec 462 10204 549
spec 10843 0 10844
spec 10836 8734 10845
spec 10831 10459 10846
= 10196 0
+ 9100 8734
+ 9099 8733
= 10850 8733
+ 9106 8757
= 10852 8757
+ 9109 8762
= 10854 8762
imp 10853 10855
imp 764 10856
+ 1192 756
= 10858 8
+ 9115 9577
= 10860 810
imp 10859 10861
imp 764 10862
all 10863
+ 1203 775
= 10865 8
+ 2076 937
= 10867 382
imp 10866 10868
imp 815 10869
all 10870
all 10871
+ 1218 101
= 10873 8
+ 2084 848
= 10875 382
imp 10874 10876
imp 815 10877
all 10878
all 10879
all 10880
spec 864 9099 876
spec 10881 8733 10882
spec 10872 1 10883
spec 10864 8733 10884
spec 10857 0 10885
mp 764 10886 882
+ 9098 8732
= 10888 8732
+ 9105 8756
= 10890 8756
+ 9137 8802
= 10892 8802
imp 10891 10893
imp 764 10894
+ 1191 755
= 10896 8
+ 9143 9603
= 10898 810
imp 10897 10899
imp 764 10900
all 10901
+ 1202 774
= 10903 8
+ 1357 1008
= 10905 382
imp 10904 10906
imp 815 10907
all 10908
all 10909
+ 1217 101
= 10911 8
+ 1364 848
= 10913 382
imp 10912 10914
imp 815 10915
all 10916
all 10917
all 10918
spec 864 9098 876
spec 10919 8732 10920
spec 10910 1 10921
spec 10902 8732 10922
spec 10895 8 10923
mp 764 10924 882
+ 9097 8731
= 10926 8731
+ 9104 8755
= 10928 8755
+ 9164 8842
= 10930 8842
imp 10929 10931
imp 764 10932
= 4673 8
+ 9170 9629
= 10935 810
imp 10934 10936
imp 764 10937
all 10938
= 4675 8
+ 1388 1054
= 10941 382
imp 10940 10942
imp 815 10943
all 10944
all 10945
+ 1395 848
= 10947 382
imp 9448 10948
imp 815 10949
all 10950
all 10951
all 10952
spec 864 9097 876
spec 10953 8731 10954
spec 10946 1 10955
spec 10939 8731 10956
spec 10933 20 10957
mp 764 10958 882
spec 4716 101 4736
mp 1098 10960 1141
mp 1098 10961 1141
mp 10927 10959 10962
mp 10889 10925 10963
mp 10851 10887 10964
+ 734 9106
= 1 10966
+ 10966 0
= 10196 10968
imp 8736 10969
imp 10967 10970
= 10218 11
imp 9656 10972
imp 3138 10973
all 10974
spec 3147 552 3148
spec 10975 9100 10976
spec 10971 8734 10977
mp 9193 10978 9215
mp 9652 10979 8967
subst 10848 10849 8734 10965 10980
mp 10825 10847 10981
mp 10491 10982 10545
subst 10721 10735 10268 10824 10983
mp 10720 10734 10984
subst 10698 10699 10265 10719 10985
spec 464 10205 549
subst 10695 10696 10265 10986 10987
mp 10671 10694 10988
mp 9193 10989 9215
subst 10264 10558 10265 10670 10990
subst 10264 10265 10255 10557 10991
mp 10261 10262 10992
intro 10993
mp 10217 10259 10994
+ 10207 0
= 10996 10196
imp 10997 83
all 10998
imp 10999 83
+ 10222 0
= 11001 10218
imp 11002 83
all 11003
imp 11004 83
+ 10218 8
= 10228 11006
imp 11007 83
all 11008
imp 11009 83
imp 200 11010
imp 11005 11011
+ 10398 0
= 11013 10239
imp 11014 83
all 11015
imp 11016 83
+ 10400 0
+ 10239 8
= 11018 11019
imp 11020 83
all 11021
imp 11022 83
imp 97 11023
imp 11017 11024
all 11025
+ 653 295
+ 11027 0
= 11028 101
imp 11029 83
all 11030
imp 11031 83
+ 11027 20
+ 11033 0
= 11034 124
imp 11035 83
all 11036
imp 11037 83
imp 97 11038
imp 11032 11039
all 11040
all 11041
spec 133 10254 549
spec 11042 10204 11043
spec 11026 54 11044
spec 11012 0 11045
= 11001 599
imp 11047 83
all 11048
imp 11049 83
imp 166 11050
imp 542 11051
= 620 1
imp 11053 83
all 11054
imp 11055 83
= 10107 599
imp 11057 83
all 11058
imp 11059 83
imp 97 11060
imp 11056 11061
all 11062
= 6294 101
imp 11064 83
all 11065
imp 11066 83
= 6299 124
imp 11068 83
all 11069
imp 11070 83
imp 97 11071
imp 11067 11072
all 11073
all 11074
spec 133 101 549
spec 11075 1 11076
spec 11063 173 11077
spec 11052 552 11078
mp 528 11079 549
mp 589 11080 549
mp 11000 11046 11081
mp 200 11082 549
mp 10213 10995 11083
mp 10203 10206 11084
intro 11085
mp 10192 10195 11086
mp 10189 10191 11087
= 10 1
imp 11089 83
all 11090
imp 11091 83
imp 11092 83
spec 495 0 549
spec 494 1 11094
= 196 148
imp 11096 83
all 11097
imp 11098 83
imp 166 200
imp 11099 11100
spec 8724 173 8725
spec 11101 1 11102
= 196 173
spec 204 0 549
= 0 9
refl 173
law 11107
subst 11106 173 10411 10549 11108
mp 8881 10497 9219
mp 10491 11110 10545
subst 10458 10460 10411 10490 11111
subst 10458 10411 173 11109 11112
mp 11104 11105 11113
intro 11114
mp 206 11103 11115
mp 11092 11116 549
mp 8714 8715 11117
intro 11118
mp 11093 11095 11119
mp 91 11088 11120
intro 11121
mp 594 11122 8666
intro 11123
mp 589 11124 8674
intro 11125
mp 568 11126 8682
intro 11127
mp 562 11128 8690
intro 11129
mp 597 11130 9231
intro 11131
mp 577 11132 10126
intro 11133
mp 571 11134 9231
intro 11135
mp 598 11136 10138
intro 11137
mp 585 11138 10146
intro 11139
mp 584 11140 10156
intro 11141
mp 578 11142 10164
intro 11143
mp 572 11144 10174
intro 11145
mp 554 11146 10182
intro 11147
mp 529 10185 11148
intro 11149
mp 532 551 11150
intro 11151
= 8 8
imp 553 11153
+ 563 20
= 11155 20
imp 11156 83
all 11157
imp 11158 83
imp 11159 83
imp 517 11160
imp 11161 83
imp 558 11162
imp 11163 83
imp 11154 11164
imp 11165 83
imp 10132 83
= 501 1
= 8 20
imp 11168 11169
= 149 601
imp 11171 83
all 11172
imp 11173 83
imp 606 83
imp 11175 83
imp 11174 11176
imp 11177 83
imp 8719 11178
imp 11179 83
imp 11170 11180
imp 11181 83
imp 11168 380
+ 602 8
= 11184 101
imp 11185 83
all 11186
imp 11187 83
imp 11188 83
imp 8707 11189
imp 11190 83
imp 8719 11191
imp 11192 83
imp 11183 11193
imp 11194 83
imp 11195 93
imp 11182 11196
= 601 1
imp 11198 415
= 196 609
imp 11200 83
all 11201
imp 11202 83
= 149 609
imp 11204 83
all 11205
imp 11206 83
* 609 0
+ 11208 20
= 11209 116
imp 11210 83
all 11211
imp 11212 83
imp 11213 83
imp 11207 11214
imp 11215 83
imp 11203 11216
imp 11217 83
imp 11199 11218
imp 11219 83
imp 11198 352
= 10 609
imp 11222 83
all 11223
imp 11224 83
+ 11208 8
= 11226 116
imp 11227 83
all 11228
imp 11229 83
imp 11230 83
imp 11225 11231
imp 11232 83
imp 11203 11233
imp 11234 83
imp 11221 11235
imp 11236 83
imp 11237 93
imp 11220 11238
all 11239
= 8 116
imp 245 11241
= 421 297
imp 11243 83
all 11244
imp 11245 83
imp 11246 83
imp 420 11247
imp 11248 83
imp 251 11249
imp 11250 83
imp 11242 11251
imp 11252 83
imp 245 547
= 355 297
imp 11255 83
all 11256
imp 11257 83
imp 11258 83
imp 230 11259
imp 11260 83
imp 251 11261
imp 11262 83
imp 11254 11263
imp 11264 83
imp 11265 93
imp 11253 11266
all 11267
all 11268
spec 437 8 549
spec 11269 552 11270
spec 11240 0 11271
spec 11197 8 11272
mp 11167 11273 549
refl 8
law 11275
intro 11276
mp 11154 549 11277
mp 517 549 549
* 552 1
+ 11280 8
= 11281 8
spec 11157 1 549
* 501 1
+ 11284 20
= 11285 0
spec 6 8 549
= 11285 45
= 11284 0
* 1117 1
mul0 1117
law 11291
* 0 1
= 11284 11293
+ 0 116
= 117 11295
spec 18 101 549
spec 11296 54 11297
refl 11280
law 11299
subst 11294 552 1117 11298 11300
subst 11289 11290 1 11292 11301
refl 11281
law 11303
subst 11288 11280 1 11302 11304
subst 11286 599 8 11287 11305
mp 11282 11283 11306
intro 11307
mp 11159 11279 11308
intro 11309
intro 11310
mp 11163 11278 11311
intro 11312
mp 11166 11274 11313
intro 11314
mp 518 11152 11315
intro 11316
imp 553 1522
+ 563 54
= 11319 54
imp 11320 83
all 11321
imp 11322 83
imp 11323 83
imp 511 11324
imp 11325 83
imp 558 11326
imp 11327 83
imp 11318 11328
imp 11329 83
imp 10168 83
= 101 54
imp 11168 11332
= 296 601
imp 11334 83
all 11335
imp 11336 83
+ 602 116
= 11338 54
imp 11339 83
all 11340
imp 11341 83
imp 11342 83
imp 11337 11343
imp 11344 83
imp 8719 11345
imp 11346 83
imp 11333 11347
imp 11348 83
= 0 54
imp 11168 11350
= 11184 54
imp 11352 83
all 11353
imp 11354 83
imp 11355 83
imp 8707 11356
imp 11357 83
imp 8719 11358
imp 11359 83
imp 11351 11360
imp 11361 83
imp 11362 1453
imp 11349 11363
= 8 54
imp 11198 11365
= 11209 54
imp 11367 83
all 11368
imp 11369 83
imp 11370 83
imp 11207 11371
imp 11372 83
imp 11203 11373
imp 11374 83
imp 11366 11375
imp 11376 83
imp 11198 11350
= 11226 54
imp 11379 83
all 11380
imp 11381 83
imp 11382 83
imp 11225 11383
imp 11384 83
imp 11203 11385
imp 11386 83
imp 11378 11387
imp 11388 83
imp 11389 93
imp 11377 11390
all 11391
imp 245 11365
= 421 54
imp 11394 83
all 11395
imp 11396 83
imp 11397 83
imp 420 11398
imp 11399 83
imp 251 11400
imp 11401 83
imp 11393 11402
imp 11403 83
imp 245 11350
= 355 54
imp 11406 83
all 11407
imp 11408 83
imp 11409 83
imp 230 11410
imp 11411 83
imp 251 11412
imp 11413 83
imp 11405 11414
imp 11415 83
imp 11416 93
imp 11404 11417
all 11418
all 11419
spec 437 54 549
spec 11420 552 11421
spec 11392 20 11422
spec 11364 54 11423
mp 11331 11424 549
intro 1533
mp 11318 549 11426
mp 511 549 549
+ 11280 54
= 11429 54
spec 11321 1 549
+ 11284 54
= 11432 0
= 11432 8467
refl 11429
law 11435
subst 11434 11280 1 11302 11436
subst 11433 1097 54 1141 11437
mp 11430 11431 11438
intro 11439
mp 11323 11428 11440
intro 11441
intro 11442
mp 11327 11427 11443
intro 11444
mp 11330 11425 11445
intro 11446
mp 513 11317 11447
intro 11448
imp 11195 397
imp 246 352
= 382 116
imp 11452 83
all 11453
imp 11454 83
imp 11455 83
imp 291 11456
imp 11457 83
imp 278 11458
imp 11459 83
imp 11451 11460
imp 11461 83
= 11 116
imp 11463 83
all 11464
imp 11465 83
imp 11462 11466
all 11467
spec 400 8 549
spec 11468 552 11469
spec 11450 0 11470
mp 11167 11471 549
mp 184 11449 11472
intro 11473
imp 10150 83
= 117 601
imp 11476 83
all 11477
imp 11478 83
imp 11479 573
= 8698 116
imp 11481 83
all 11482
imp 11483 83
imp 11484 171
imp 11485 83
imp 11480 11486
imp 11487 83
imp 11488 9251
= 28 609
imp 11490 83
all 11491
imp 11492 83
imp 11493 9248
= 615 20
imp 11495 83
all 11496
imp 11497 83
imp 11498 171
imp 11499 83
imp 11494 11500
imp 11501 83
= 11 609
imp 11503 83
all 11504
imp 11505 83
imp 11502 11506
all 11507
spec 413 552 549
spec 11508 20 11509
spec 11489 8 11510
mp 11475 11511 549
mp 505 11474 11512
intro 11513
imp 11362 3867
imp 246 11350
= 382 54
imp 11517 83
all 11518
imp 11519 83
imp 11520 83
imp 291 11521
imp 11522 83
imp 278 11523
imp 11524 83
imp 11516 11525
imp 11526 83
imp 11527 3867
all 11528
spec 400 54 549
spec 11529 552 11530
spec 11515 20 11531
mp 11331 11532 549
mp 500 11514 11533
intro 11534
intro 11535
intro 11536
gen 11537
gen 11538
gen 11539
gen 11540
intro 11541
imp 184 83
spec 293 0 549
spec 292 8 11544
mp 11543 11545 549
mp 166 549 11546
intro 11547
dne 11548
intro 11549
gen 11550
gen 11551
mp 496 11542 11552
intro 11553
* 653 8
+ 11555 297
* 473 8
+ 11557 116
+ 11556 11558
= 11559 0
* 474 0
+ 11561 476
* 3926 8
+ 11563 3877
= 11564 0
+ 70 476
+ 137 3877
+ 137 0
= 11567 11568
refl 11566
law 11570
subst 11569 476 8 549 11571
+ 64 3877
= 11564 11573
refl 11562
law 11575
subst 11574 474 20 549 11576
subst 11565 11566 382 11572 11577
* 0 297
* 0 473
+ 101 116
+ 11580 11581
+ 11579 11582
= 0 11564
+ 11579 11580
+ 11585 11581
* 8 473
* 8 653
+ 11587 11588
+ 11589 0
+ 11588 0
+ 11587 11591
= 11590 11592
* 20 653
+ 11594 8
+ 11595 0
+ 11594 11
= 11596 11597
all 11598
spec 26 11579 549
spec 11599 11580 11600
spec 11593 11581 11601
+ 11585 476
+ 11589 3877
= 11604 11590
+ 0 297
= 538 11606
spec 18 116 549
spec 11607 101 11608
refl 11603
law 11610
subst 11605 476 11581 11609 11611
+ 0 3877
= 11564 11613
= 11563 0
+ 297 473
* 11616 0
+ 473 653
* 11618 8
= 11619 0
+ 480 478
+ 11557 11555
= 11622 0
+ 11579 478
+ 11587 11555
+ 11587 0
= 11625 11626
* 653 0
* 0 653
= 11628 11629
spec 66 473 549
spec 11630 0 11631
refl 11624
law 11633
subst 11627 478 11580 11632 11634
+ 0 11555
= 11622 11636
= 478 11580
spec 66 297 549
spec 11638 0 11639
refl 11621
law 11641
subst 11637 480 11579 11640 11642
subst 11623 11624 11585 11635 11643
* 11618 0
+ 478 11628
= 11645 11646
+ 653 8
* 11648 0
+ 11628 59
= 11649 11650
all 11651
spec 80 297 549
spec 11652 473 11653
spec 11647 0 11654
subst 11620 11621 11585 11644 11655
= 11563 64
+ 0 653
= 6294 11658
spec 18 473 549
spec 11659 297 11660
refl 11561
law 11662
subst 11657 474 11616 11661 11663
subst 11615 11617 11585 11656 11664
subst 11614 11561 11585 11665 11576
subst 11565 11603 11586 11612 11666
subst 11565 11586 11583 11602 11667
subst 11584 11562 11583 11668 11576
+ 11580 116
+ 11579 101
+ 11670 11671
+ 11588 297
+ 11587 116
+ 11673 11674
= 11675 0
+ 11579 11581
+ 11580 11677
+ 11588 11626
= 11679 11592
* 20 707
+ 11681 11
+ 11681 0
+ 8 11683
= 11682 11684
all 11685
spec 37 11580 549
spec 11686 11579 11687
spec 11680 11581 11688
+ 116 11671
+ 11580 11690
+ 297 11674
+ 11588 11692
= 11693 11591
= 11692 0
+ 11579 476
+ 11587 3877
= 11697 11626
refl 11696
law 11699
subst 11698 476 11581 11609 11700
+ 297 11626
+ 11587 538
= 11702 11703
+ 473 11
+ 8 620
= 11705 11706
all 11707
spec 37 116 549
spec 11708 11579 11709
spec 11704 101 11710
subst 11695 11696 11677 11701 11711
refl 11691
law 11713
subst 11694 11690 11677 11712 11714
+ 11673 0
+ 11588 538
= 11716 11717
+ 11681 8
+ 11719 0
= 11720 11682
all 11721
spec 26 11580 549
spec 11722 116 11723
spec 11718 11671 11724
subst 11676 11691 11678 11715 11725
subst 11676 11678 11583 11689 11726
+ 11670 481
+ 11673 11558
= 11729 11716
= 11558 11295
refl 481
law 11732
subst 11731 480 11579 11640 11733
refl 11728
law 11735
subst 11730 481 11671 11734 11736
+ 0 11558
= 11559 11738
= 11556 11606
refl 479
law 11741
subst 11740 478 11580 11632 11742
refl 482
law 11744
subst 11739 479 11670 11743 11745
subst 11560 11728 11672 11737 11746
subst 11560 11672 11583 11727 11747
subst 11560 11583 11562 11669 11748
subst 11560 11562 382 11578 11749
intro 11750
intro 11751
gen 11752
gen 11753
gen 11754
gen 11755
gen 11756
gen 11757
gen 11758
mp 492 11554 11759
intro 11760
+ 736 8
= 0 11762
= 11762 0
spec 6 0 549
= 11762 16
refl 467
law 11767
subst 11766 466 1 1922 11768
subst 11764 5 0 11765 11769
subst 11763 467 0 11770 11768
subst 340 0 467 11771 549
intro 11772
gen 11773
gen 11774
gen 11775
mp 472 11761 11776
intro 11777
spec 18 0 549
spec 17 54 11779
+ 8 54
= 0 11781
= 11781 0
s 2
+ 8 1
s 11785
= 11786 173
refl 11784
law 11788
subst 11787 2 0 10503 11789
addS 0 1
law 11791
subst 11783 11784 173 11790 11792
refl 8467
law 11794
subst 11782 8467 173 11793 11795
subst 10445 8467 196 11780 11796
gen 11797
mp 465 11778 11798
intro 11799
= 476 0
+ 8 20
+ 20 101
= 11803 28
refl 11802
law 11805
subst 11804 20 0 549 11806
+ 0 101
= 476 11808
refl 456
law 11810
subst 11809 101 8 549 11811
subst 11801 11802 11 11807 11812
intro 11813
intro 11814
gen 11815
gen 11816
gen 11817
gen 11818
mp 463 11800 11819
intro 11820
mp 443 549 549
intro 11822
intro 11823
mp 450 549 11824
intro 11825
dne 11826
spec 91 8 549
mp 442 11827 11828
= 0 599
refl 5
law 11831
subst 11830 5 0 11765 11832
subst 93 5 8 11829 11833
intro 11834
gen 11835
gen 11836
mp 455 11821 11837
intro 11838
imp 245 83
= 318 116
imp 11841 83
all 11842
imp 11843 83
imp 11844 423
imp 11845 83
= 149 116
imp 11847 83
all 11848
imp 11849 83
* 116 0
+ 11851 20
= 11852 297
imp 11853 83
all 11854
imp 11855 83
imp 11856 83
imp 11850 11857
imp 11858 83
imp 322 11854
imp 11860 83
imp 6337 83
imp 93 11862
= 296 297
imp 11864 83
all 11865
imp 11866 83
+ 333 101
= 11868 297
imp 11869 83
imp 11867 11870
imp 11871 83
= 3221 473
imp 11873 83
all 11874
imp 11875 83
* 297 20
+ 11877 116
= 11878 473
imp 11879 83
imp 11876 11880
imp 11881 83
= 10 473
imp 11883 83
all 11884
imp 11885 83
* 297 8
+ 11887 0
= 11888 473
imp 11889 83
imp 11886 11890
imp 11891 83
imp 1459 83
imp 40 11893
imp 11894 83
imp 11892 11895
imp 11882 11896
= 647 653
imp 11898 83
all 11899
imp 11900 83
* 473 101
+ 11902 297
= 11903 653
imp 11904 83
imp 11901 11905
imp 11906 83
= 10 653
imp 11908 83
all 11909
imp 11910 83
+ 11557 0
= 11912 653
imp 11913 83
imp 11911 11914
imp 11915 83
imp 4466 83
imp 339 11917
imp 11918 83
imp 11916 11919
imp 11907 11920
all 11921
= 318 707
imp 11923 83
all 11924
imp 11925 83
* 653 116
+ 11927 20
= 11928 707
imp 11929 83
imp 11926 11930
imp 11931 83
= 10 707
imp 11933 83
all 11934
imp 11935 83
+ 11555 0
= 11937 707
imp 11938 83
imp 11936 11939
imp 11940 83
imp 9497 341
imp 11942 83
imp 11941 11943
imp 11932 11944
all 11945
all 11946
= 318 838
imp 11948 83
all 11949
imp 11950 83
* 707 101
+ 11952 20
= 11953 838
imp 11954 83
imp 11951 11955
imp 11956 83
= 10 838
imp 11958 83
all 11959
imp 11960 83
* 707 8
+ 11962 0
= 11963 838
imp 11964 83
imp 11961 11965
imp 11966 83
imp 11967 343
imp 11957 11968
all 11969
all 11970
all 11971
v n10
= 324 11973
imp 11974 83
imp 322 11975
imp 11976 83
= 334 11973
imp 11978 83
imp 332 11979
imp 11980 83
imp 11981 343
imp 11977 11982
all 11983
all 11984
all 11985
all 11986
spec 350 297 549
spec 11987 116 11988
spec 11972 8 11989
spec 11947 101 11990
spec 11922 0 11991
spec 11897 20 11992
mp 11872 11993 549
mp 11861 11994 549
mp 6337 549 549
intro 11996
intro 11997
mp 11863 11995 11998
intro 11999
dne 12000
intro 12001
mp 322 549 549
mp 11853 12003 549
intro 12004
mp 11861 12002 12005
mp 6337 549 12006
intro 12007
gen 12008
mp 11855 549 12009
intro 12010
dne 12011
intro 12012
mp 11856 549 549
intro 12014
intro 12015
mp 11858 549 12016
intro 12017
dne 12018
mp 11856 12013 12019
intro 12020
mp 11850 549 549
intro 12022
intro 12023
mp 11858 549 12024
intro 12025
dne 12026
mp 11850 12021 12027
intro 12028
= 196 116
imp 12030 83
all 12031
imp 12032 83
= 101 1
imp 12034 11241
imp 12033 11859
imp 12036 83
imp 12035 12037
mp 12036 549 549
intro 12039
intro 12040
mp 12038 549 12041
intro 12042
dne 12043
= 1 101
imp 12045 83
imp 2240 83
imp 12047 200
imp 91 12048
spec 190 1 549
spec 12049 101 12050
spec 91 101 549
mp 522 12051 12052
subst 171 1 101 549 3183
mp 12034 549 12054
intro 12055
mp 12046 12053 12056
mp 12033 12044 12057
mp 11859 12029 12058
intro 12059
mp 11844 549 549
mp 422 12061 549
intro 12062
mp 11846 12060 12063
mp 40 549 12064
intro 12065
gen 12066
mp 424 549 12067
intro 12068
dne 12069
intro 12070
mp 425 549 549
intro 12072
intro 12073
mp 427 549 12074
intro 12075
dne 12076
mp 425 12071 12077
intro 12078
mp 420 549 549
intro 12080
intro 12081
mp 427 549 12082
intro 12083
dne 12084
mp 420 12079 12085
intro 12086
mp 429 549 549
intro 12088
intro 12089
mp 431 549 12090
intro 12091
dne 12092
= 1 20
imp 12094 83
imp 523 83
all 12096
imp 12097 83
spec 12049 20 12050
spec 91 20 549
mp 12098 12099 12100
subst 171 1 20 549 3183
mp 245 549 12102
intro 12103
mp 12095 12101 12104
mp 251 12093 12105
mp 428 12087 12106
mp 93 549 12107
intro 12108
mp 353 549 549
intro 12110
intro 12111
mp 365 549 12112
intro 12113
dne 12114
mp 245 12115 549
refl 0
law 12117
subst 452 0 101 12116 12118
mp 416 549 549
intro 12120
intro 12121
mp 431 549 12122
intro 12123
dne 12124
mp 245 12125 549
subst 340 101 0 12119 12126
mp 93 549 12127
intro 12128
mp 11840 12109 12129
intro 12130
dne 12131
intro 12132
intro 12133
gen 12134
gen 12135
gen 12136
gen 12137
mp 438 11839 12138
intro 12139
imp 106 83
= 16 20
spec 395 8 549
= 11802 0
mp 406 549 549
intro 12145
intro 12146
mp 409 549 12147
intro 12148
dne 12149
= 117 8
imp 12151 83
all 12152
imp 12153 83
imp 12154 83
imp 12155 11466
spec 186 20 549
spec 12156 8 12157
mp 12141 12158 549
mp 405 12150 12159
spec 17 8 11779
subst 12144 11 20 12160 12161
mp 12142 12143 12162
intro 12163
mp 397 549 12164
intro 12165
mp 407 549 549
intro 12167
intro 12168
mp 409 549 12169
intro 12170
dne 12171
mp 106 12172 549
subst 452 0 1 12173 12118
subst 11466 1 0 12174 12100
mp 397 549 12175
intro 12176
mp 12141 12166 12177
intro 12178
dne 12179
intro 12180
gen 12181
gen 12182
gen 12183
mp 414 12140 12184
intro 12185
imp 245 171
= 11568 116
imp 12188 83
imp 255 12189
imp 12190 83
imp 12191 83
all 12192
imp 12193 83
imp 251 12194
imp 12195 83
imp 12187 12196
imp 12197 83
imp 12198 83
all 12199
= 231 297
imp 12201 83
imp 230 12202
imp 12203 83
imp 12204 83
all 12205
imp 12206 83
imp 278 12207
imp 12208 83
imp 274 12209
imp 12210 83
imp 12211 83
all 12212
imp 12213 83
spec 286 20 549
spec 12214 8 12215
= 28 116
imp 12217 83
all 12218
imp 12219 83
+ 8 70
= 12221 101
spec 12218 70 549
+ 20 137
= 12224 0
imp 12034 246
= 136 297
imp 12227 83
imp 332 12228
imp 12229 83
imp 12230 83
all 12231
imp 12232 83
imp 12033 12233
imp 12234 83
imp 12226 12235
imp 12236 83
imp 12034 547
+ 11851 8
= 12239 297
imp 12240 83
all 12241
imp 12242 83
imp 12243 83
imp 255 12244
imp 12245 83
imp 12033 12246
imp 12247 83
imp 12238 12248
imp 12249 83
imp 12250 12188
imp 12237 12251
= 116 1
imp 12253 246
+ 11877 0
= 12255 473
imp 12256 83
imp 11886 12257
imp 12258 83
imp 12259 83
all 12260
imp 12261 83
imp 7364 12262
imp 12263 83
imp 12254 12264
imp 12265 83
imp 12253 7427
+ 480 8
= 12268 473
imp 12269 83
all 12270
imp 12271 83
imp 12272 83
imp 332 12273
imp 12274 83
imp 7364 12275
imp 12276 83
imp 12267 12277
imp 12278 83
imp 12279 335
imp 12266 12280
all 12281
= 257 653
imp 12283 83
imp 255 12284
imp 12285 83
imp 12286 83
all 12287
imp 12288 83
imp 251 12289
imp 12290 83
imp 247 12291
imp 12292 83
= 0 473
imp 245 12294
= 355 653
imp 12296 83
all 12297
imp 12298 83
imp 12299 83
imp 230 12300
imp 12301 83
imp 251 12302
imp 12303 83
imp 12295 12304
imp 12305 83
= 231 473
imp 12306 12307
imp 12293 12308
all 12309
all 12310
spec 378 101 549
spec 12311 20 12312
spec 12282 0 12313
spec 12252 8 12314
mp 12198 12315 549
mp 432 12316 549
* 0 20
+ 12318 8
+ 137 20
= 0 12320
= 12320 45
* 0 101
= 354 12323
spec 66 20 549
spec 12324 0 12325
refl 382
law 12327
subst 12322 70 12318 12326 12328
subst 12321 382 12319 12329 12328
+ 8 12318
= 28 45
spec 18 8 549
spec 12332 12318 12333
= 12224 28
refl 12221
law 12336
subst 12335 70 12318 12326 12337
subst 12225 12331 12319 12334 12338
subst 12225 12319 382 12330 12339
subst 12225 382 101 12317 12340
mp 12222 12223 12341
intro 12342
mp 12220 549 12343
intro 12344
gen 12345
mp 12200 12216 12346
intro 12347
dne 12348
intro 12349
gen 12350
gen 12351
gen 12352
mp 401 12186 12353
intro 12354
imp 12034 245
+ 323 0
= 12357 297
imp 12358 83
imp 332 12359
imp 12360 83
imp 12361 83
all 12362
imp 12363 83
imp 12033 12364
imp 12365 83
imp 12356 12366
imp 12367 83
imp 12250 261
imp 12368 12369
imp 12033 12370
imp 12279 338
imp 12266 12372
imp 7364 12373
all 12374
imp 12307 83
imp 230 12376
imp 12377 83
imp 12306 12378
imp 12293 12379
imp 251 12380
all 12381
all 12382
spec 372 101 549
spec 12383 20 12384
spec 12375 8 12385
spec 12371 0 12386
mp 251 12387 12105
mp 268 12388 549
mp 366 12389 549
mp 232 549 549
intro 12391
intro 12392
mp 234 12390 12393
intro 12394
dne 12395
mp 232 549 12396
intro 12397
+ 256 8
= 12399 0
= 12399 16
= 256 0
= 256 12318
refl 69
law 12404
subst 12403 20 1 549 12405
subst 12402 734 1 1614 12406
refl 231
law 12408
subst 12401 69 1 12407 12409
subst 12400 5 0 11765 12410
subst 12400 0 101 12116 12411
mp 232 549 12412
intro 12413
mp 11840 12398 12414
intro 12415
dne 12416
intro 12417
intro 12418
gen 12419
gen 12420
gen 12421
gen 12422
mp 379 12355 12423
intro 12424
mp 265 549 549
intro 12426
intro 12427
mp 267 549 12428
intro 12429
dne 12430
mp 251 12431 549
= 12399 116
imp 12433 83
imp 11850 12434
imp 12435 83
* 297 116
+ 12437 0
= 12438 473
imp 12439 83
imp 11886 12440
imp 12441 83
imp 11169 83
imp 1453 12443
= 149 297
imp 12445 83
all 12446
imp 12447 83
+ 323 8
= 12449 297
imp 12450 83
imp 12448 12451
imp 12452 83
= 318 473
imp 12454 83
all 12455
imp 12456 83
+ 12437 20
= 12458 473
imp 12459 83
imp 12457 12460
imp 12461 83
imp 11892 11943
imp 12462 12463
= 296 653
imp 12465 83
all 12466
imp 12467 83
* 473 297
+ 12469 101
= 12470 653
imp 12471 83
imp 12468 12472
imp 12473 83
imp 1453 83
imp 8889 12475
imp 12476 83
imp 11916 12477
imp 12474 12478
all 12479
* 653 473
+ 12481 20
= 12482 707
imp 12483 83
imp 11926 12484
imp 12485 83
imp 4752 341
imp 12487 83
imp 11941 12488
imp 12486 12489
all 12490
all 12491
spec 11972 101 11989
spec 12492 8 12493
spec 12480 0 12494
spec 12464 20 12495
mp 12453 12496 549
mp 11861 12497 549
mp 11169 549 549
intro 12499
intro 12500
mp 12444 12498 12501
intro 12502
dne 12503
subst 12442 8 20 12504 549
intro 12505
mp 11861 12506 12005
mp 328 549 12507
intro 12508
gen 12509
mp 11855 549 12510
intro 12511
dne 12512
intro 12513
mp 11856 12514 12019
intro 12515
mp 11850 12516 12027
intro 12517
mp 12033 12044 549
mp 11859 12518 12519
intro 12520
mp 258 549 549
intro 12522
intro 12523
mp 260 549 12524
intro 12525
dne 12526
mp 258 12521 12527
intro 12528
mp 255 549 549
intro 12530
intro 12531
mp 260 549 12532
intro 12533
dne 12534
mp 255 12529 12535
intro 12536
mp 261 12537 549
mp 12436 549 12538
intro 12539
gen 12540
mp 263 12432 12541
intro 12542
dne 12543
intro 12544
intro 12545
intro 12546
gen 12547
gen 12548
gen 12549
gen 12550
mp 373 12425 12551
intro 12552
= 297 173
imp 12554 83
all 12555
spec 201 116 549
= 196 208
imp 12558 83
all 12559
imp 12560 83
= 196 295
imp 12562 83
all 12563
imp 12564 83
= 296 8
imp 12566 83
all 12567
imp 12568 83
imp 12569 200
imp 12565 12570
spec 8724 148 8725
spec 12571 116 12572
imp 91 206
spec 155 1 549
spec 12574 20 12575
mp 12098 12576 12100
mp 12561 12573 12577
intro 12003
intro 12579
mp 327 549 12580
intro 12581
dne 12582
mp 322 12578 12583
mp 7364 12557 12584
= 116 20
imp 339 83
imp 12586 12587
imp 12588 83
= 296 9
imp 12590 83
all 12591
imp 12592 83
* 173 116
+ 12594 101
= 12595 473
imp 12596 83
imp 12593 12597
imp 12598 83
* 173 20
+ 12600 8
= 12601 473
imp 12602 83
imp 153 12603
imp 12604 83
= 102 297
imp 12606 83
all 12607
imp 12608 83
= 538 101
imp 12610 83
all 12611
imp 12612 83
= 620 8
imp 12614 83
all 12615
imp 12616 83
= 11 473
imp 12618 83
all 12619
imp 12620 83
imp 12621 4466
imp 12617 12622
spec 194 116 549
spec 12623 20 12624
= 318 148
imp 12626 83
all 12627
imp 12628 83
* 9 101
+ 12630 20
= 12631 653
+ 58 116
= 12633 653
imp 12634 11466
imp 12632 12635
imp 12629 12636
= 296 208
imp 12638 83
all 12639
imp 12640 83
* 148 8
+ 12642 101
= 12643 707
* 148 0
+ 12645 297
= 12646 707
imp 12647 184
imp 12644 12648
imp 12641 12649
all 12650
= 3221 295
imp 12652 83
all 12653
imp 12654 83
* 208 8
+ 12656 116
= 12657 838
+ 213 20
= 12659 838
imp 12660 184
imp 12658 12661
imp 12655 12662
all 12663
all 12664
= 304 11973
= 307 11973
imp 12667 184
imp 12666 12668
imp 302 12669
all 12670
all 12671
all 12672
v n11
= 304 12674
= 307 12674
imp 12676 184
imp 12675 12677
imp 302 12678
all 12679
all 12680
all 12681
all 12682
spec 316 473 549
spec 12683 0 12684
spec 12673 8 12685
spec 12665 101 12686
spec 12651 20 12687
spec 12637 116 12688
mp 153 12689 549
mp 12602 12690 549
mp 12596 12691 549
mp 12613 12625 12692
= 3221 148
imp 12694 83
all 12695
imp 12696 83
* 9 297
+ 12698 116
= 12699 653
+ 58 20
= 12701 653
imp 12702 12621
imp 12700 12703
imp 12697 12704
= 647 208
imp 12706 83
all 12707
imp 12708 83
+ 12642 297
= 12710 707
+ 12645 101
= 12712 707
imp 12713 184
imp 12711 12714
imp 12709 12715
all 12716
= 655 295
imp 12718 83
all 12719
imp 12720 83
+ 12656 473
= 12722 838
imp 12723 12661
imp 12721 12724
all 12725
all 12726
spec 12673 101 12685
spec 12727 8 12728
spec 12717 116 12729
spec 12705 20 12730
mp 12593 12731 549
mp 12596 12732 549
mp 12602 12733 549
mp 12609 12693 12734
mp 12586 549 12735
+ 12594 8
= 12595 12737
= 11295 45
imp 12739 12586
= 11606 16
imp 12741 8889
all 12742
spec 49 101 549
spec 12743 8 12744
spec 12740 12594 12745
= 12699 0
= 12631 12701
subst 7427 116 20 12735 7429
refl 12601
law 12750
subst 12748 20 116 12749 12751
= 0 12631
subst 12753 12601 473 549 12751
subst 1854 12601 12737 12752 12754
subst 12747 473 12737 12755 549
mp 12738 12746 12756
mp 339 12736 12757
intro 12758
intro 12759
mp 12602 549 549
intro 12761
intro 12762
mp 12604 549 12763
intro 12764
dne 12765
mp 12602 12760 12766
intro 12767
mp 153 549 549
intro 12769
intro 12770
mp 12604 549 12771
intro 12772
dne 12773
mp 153 12768 12774
intro 12775
= 318 8
imp 12777 83
all 12778
imp 12779 83
+ 12323 20
= 12781 653
imp 12782 83
imp 12780 12783
imp 12784 83
subst 12785 297 173 549 549
mp 12605 12776 12786
intro 12787
mp 12596 549 549
intro 12789
intro 12790
mp 12598 549 12791
intro 12792
dne 12793
mp 12596 12788 12794
intro 12795
mp 12593 549 549
intro 12797
intro 12798
mp 12598 549 12799
intro 12800
dne 12801
mp 12593 12796 12802
intro 12803
= 3221 8
imp 12805 83
all 12806
imp 12807 83
+ 11579 116
= 12809 653
imp 12810 83
imp 12808 12811
imp 12812 83
subst 12813 297 173 549 549
mp 12599 12804 12814
mp 12589 549 12815
intro 12816
gen 12817
mp 12556 12585 12818
intro 12819
dne 12820
intro 12821
intro 12822
gen 12823
gen 12824
gen 12825
gen 12826
gen 12827
gen 12828
mp 351 12553 12829
intro 12830
* 298 20
+ 12832 116
s 12833
+ 12834 0
= 12835 12833
imp 12836 83
all 12837
imp 12838 83
spec 161 304 549
* 298 8
+ 12841 101
+ 12842 0
= 12843 12833
imp 12844 83
all 12845
imp 12846 83
= 12835 12842
imp 12848 83
all 12849
imp 12850 83
* 646 101
+ 12852 297
s 12853
+ 12854 0
* 646 20
+ 12856 116
= 12855 12857
imp 12858 83
all 12859
imp 12860 83
+ 12857 0
= 12862 8
imp 12863 83
all 12864
imp 12865 83
= 12855 8
imp 12867 83
all 12868
imp 12869 83
imp 12866 12870
imp 12861 12871
* 654 116
+ 12873 473
s 12874
+ 12875 0
= 12876 20
imp 12877 83
all 12878
imp 12879 83
= 12876 8
imp 12881 83
all 12882
imp 12883 83
imp 97 12884
imp 12880 12885
all 12886
s 304
spec 114 12888 549
spec 12887 307 12889
spec 12872 304 12890
+ 12832 298
+ 12892 0
= 12893 12842
imp 12894 83
all 12895
imp 12896 83
= 12835 12892
imp 12898 83
all 12899
imp 12900 83
+ 12852 646
= 12855 12902
imp 12903 83
all 12904
imp 12905 83
+ 12902 0
= 12907 8
imp 12908 83
all 12909
imp 12910 83
imp 12911 12870
imp 12906 12912
+ 303 295
spec 12887 12914 12889
spec 12913 307 12915
+ 12832 295
+ 12917 0
= 12918 12892
imp 12919 83
all 12920
imp 12921 83
= 12835 12917
imp 12923 83
all 12924
imp 12925 83
+ 12852 298
= 12855 12927
imp 12928 83
all 12929
imp 12930 83
+ 12927 0
= 12932 8
imp 12933 83
all 12934
imp 12935 83
imp 12936 12870
imp 12931 12937
+ 303 208
spec 12887 12939 12889
spec 12938 12914 12940
= 12888 12939
= 12834 0
imp 12943 12870
spec 99 12888 549
spec 12944 12939 12945
= 0 12917
addS 303 101
law 12948
refl 12939
law 12950
subst 12947 12939 12888 12949 12951
mp 12942 12946 12952
mp 12926 12941 12953
+ 12832 0
= 12955 12832
imp 12956 83
all 12957
imp 12958 83
+ 12852 0
= 12960 12852
imp 12961 83
all 12962
imp 12963 83
+ 12852 8
= 12932 12965
imp 12966 83
all 12967
imp 12968 83
imp 12808 12969
imp 12964 12970
+ 12873 0
= 12972 12873
imp 12973 83
all 12974
imp 12975 83
+ 12873 20
+ 12977 0
+ 12873 8
= 12978 12979
imp 12980 83
all 12981
imp 12982 83
imp 97 12983
imp 12976 12984
all 12985
s 707
* 12987 297
+ 12988 0
= 12989 101
imp 12990 83
all 12991
imp 12992 83
+ 12988 20
+ 12994 0
= 12995 124
imp 12996 83
all 12997
imp 12998 83
imp 97 12999
imp 12993 13000
all 13001
all 13002
spec 133 303 549
spec 13003 303 13004
spec 12986 208 13005
spec 12971 295 13006
spec 86 303 549
mp 12959 13007 13008
mp 302 13009 549
mp 12922 12954 13010
mp 12901 12916 13011
+ 12841 0
= 13013 12842
imp 13014 83
all 13015
imp 13016 83
= 12893 12841
imp 13018 83
all 13019
imp 13020 83
= 12907 12856
imp 13022 83
all 13023
imp 13024 83
+ 12856 0
= 13026 8
imp 13027 83
all 13028
imp 13029 83
imp 13030 12911
imp 13025 13031
+ 12873 654
+ 13033 0
= 13034 20
imp 13035 83
all 13036
imp 13037 83
= 13034 8
imp 13039 83
all 13040
imp 13041 83
imp 97 13042
imp 13038 13043
all 13044
spec 114 12914 549
spec 13045 306 13046
spec 13032 307 13047
* 298 148
+ 13049 0
= 13050 12841
imp 13051 83
all 13052
imp 13053 83
= 12893 13049
imp 13055 83
all 13056
imp 13057 83
* 646 208
= 12907 13059
imp 13060 83
all 13061
imp 13062 83
+ 13059 0
= 13064 8
imp 13065 83
all 13066
imp 13067 83
imp 13068 12911
imp 13063 13069
* 295 9
spec 13045 13071 13046
spec 13070 306 13072
= 12914 13071
= 12892 0
imp 13075 12911
spec 99 12914 549
spec 13076 13071 13077
= 0 13049
mulS 295 8
law 13080
refl 13071
law 13082
subst 13079 13071 12914 13081 13083
mp 13074 13078 13084
mp 13058 13073 13085
= 3221 298
imp 13087 83
all 13088
imp 13089 83
= 647 646
imp 13091 83
all 13092
imp 13093 83
* 646 8
= 13064 13095
imp 13096 83
all 13097
imp 13098 83
imp 12780 13099
imp 13094 13100
= 655 654
imp 13102 83
all 13103
imp 13104 83
* 654 20
+ 13106 0
* 654 8
= 13107 13108
imp 13109 83
all 13110
imp 13111 83
imp 97 13112
imp 13105 13113
all 13114
+ 12987 0
= 13116 101
imp 13117 83
all 13118
imp 13119 83
* 12987 20
+ 13121 0
= 13122 137
imp 13123 83
all 13124
imp 13125 83
imp 97 13126
imp 13120 13127
all 13128
all 13129
spec 146 295 549
spec 13130 295 13131
spec 13115 9 13132
spec 13101 0 13133
spec 86 295 549
mp 13090 13134 13135
mp 166 13136 549
mp 13054 13086 13137
mp 13021 13048 13138
= 307 307
spec 13015 20 549
refl 307
law 13142
mp 13140 13141 13143
intro 13144
mp 13017 13139 13145
mp 12897 13012 13146
mp 12851 12891 13147
= 307 304
= 12842 0
imp 13150 12866
spec 99 307 549
spec 13151 304 13152
= 0 12833
refl 304
law 13155
subst 13154 304 297 549 13156
subst 13150 297 304 13157 549
mp 13149 13153 13158
mp 12847 13148 13159
mp 12839 12840 13160
intro 13161
mp 166 13162 11546
intro 13163
dne 13164
intro 13165
intro 13166
intro 13167
gen 13168
gen 13169
gen 13170
gen 13171
gen 13172
gen 13173
mp 317 12831 13174
intro 13175
imp 452 83
spec 190 0 549
spec 189 8 13178
imp 110 83
imp 13180 397
spec 186 8 549
spec 13181 0 13182
mp 180 13183 549
mp 184 13179 13184
imp 340 110
spec 99 8 549
spec 13186 0 13187
subst 452 0 8 549 12118
mp 93 13188 13189
mp 97 549 13190
intro 13191
mp 13177 13185 13192
intro 13193
gen 13194
gen 13195
mp 294 13176 13196
intro 13197
= 231 116
imp 13199 83
imp 230 13200
imp 13201 83
imp 13202 83
all 13203
imp 13204 83
imp 13205 83
all 13206
imp 13207 83
imp 200 13208
spec 243 8 549
spec 13209 0 13210
spec 12049 0 12050
spec 91 0 549
mp 91 13212 13213
subst 171 1 0 549 3183
mp 171 549 13215
intro 13216
mp 12047 13214 13217
mp 200 13211 13218
imp 12200 83
imp 12034 171
imp 338 83
all 13222
imp 13223 83
imp 12033 13224
imp 13225 83
imp 13221 13226
imp 13227 83
imp 13228 83
all 13229
imp 13230 83
spec 13229 8 549
imp 261 12368
imp 338 12266
all 13234
imp 12378 12293
all 13236
all 13237
spec 272 101 549
spec 13238 20 13239
spec 13235 8 13240
spec 13233 0 13241
mp 235 13242 549
mp 268 13232 13243
intro 13244
mp 13231 549 13245
intro 13246
gen 13247
mp 237 549 13248
intro 13249
dne 13250
mp 13220 549 13251
intro 13252
gen 13253
mp 240 13219 13254
intro 13255
dne 13256
mp 285 549 13257
intro 13258
imp 171 3177
* 8 1
+ 13261 0
= 13262 20
imp 13263 83
imp 291 13264
imp 13265 83
imp 13266 83
all 13267
imp 13268 83
imp 200 13269
imp 13270 83
imp 13260 13271
imp 13272 83
spec 283 1 549
intro 3183
mp 13260 549 13275
imp 200 12047
spec 169 1 549
spec 13277 0 13278
mp 200 13279 549
subst 452 0 1 549 12118
mp 2240 13280 13281
intro 13282
dne 13283
intro 13284
mp 13270 13276 13285
intro 13286
mp 13273 13274 13287
intro 13288
mp 285 549 13289
intro 13290
mp 172 13259 13291
intro 13292
dne 13293
gen 13294
gen 13295
mp 287 13198 13296
intro 13297
spec 13277 20 13278
spec 11101 20 11102
spec 12574 0 12575
mp 91 13301 13213
mp 206 13300 13302
mp 230 549 549
intro 13304
intro 13305
mp 234 549 13306
intro 13307
dne 13308
mp 230 13303 13309
mp 251 13299 13310
subst 352 20 1 549 6342
mp 12094 13311 13312
intro 13313
dne 13314
intro 13315
mp 247 549 13316
spec 262 0 549
mp 235 13318 549
intro 13319
intro 13320
mp 265 13317 13321
intro 13322
intro 13323
gen 13324
gen 13325
gen 13326
gen 13327
mp 273 13298 13328
intro 13329
spec 201 0 549
mp 200 13331 549
imp 12194 83
all 13333
imp 13334 83
imp 12207 83
all 13336
imp 13337 83
subst 380 8 173 549 11276
= 10 148
imp 13340 83
all 13341
imp 13342 83
+ 12645 8
= 13344 116
imp 13345 83
all 13346
imp 13347 83
imp 13348 83
imp 13343 13349
imp 13350 83
imp 13351 83
all 13352
spec 225 0 549
spec 224 20 13354
= 10 295
imp 13356 83
all 13357
imp 13358 83
+ 12656 0
= 13360 297
imp 13361 83
imp 13359 13362
imp 13363 83
imp 13364 83
all 13365
imp 13366 83
imp 13367 83
all 13368
imp 13369 83
= 10 298
imp 13371 83
all 13372
imp 13373 83
+ 303 0
= 13375 473
imp 13376 83
imp 13374 13377
imp 13378 83
imp 13379 83
all 13380
imp 13381 83
imp 13382 83
all 13383
imp 13384 83
spec 13383 0 549
= 149 208
imp 13387 83
all 13388
imp 13389 83
imp 13390 13346
imp 13391 83
spec 13365 8 549
mp 13390 549 549
mp 13345 13394 549
intro 13395
mp 13392 13393 13396
intro 13397
mp 13367 13386 13398
intro 13399
mp 13385 549 13400
intro 13401
gen 13402
mp 13347 549 13403
intro 13404
dne 13405
intro 13406
mp 13348 549 549
intro 13408
intro 13409
mp 13350 549 13410
intro 13411
dne 13412
mp 13348 13407 13413
intro 13414
mp 13343 549 549
intro 13416
intro 13417
mp 13350 549 13418
intro 13419
dne 13420
mp 13343 13415 13421
intro 13422
mp 13351 13423 549
mp 13370 549 13424
intro 13425
gen 13426
mp 13353 13355 13427
intro 13428
dne 13429
subst 13338 173 8 13339 13430
mp 13335 549 13431
intro 13432
gen 13433
mp 176 13332 13434
intro 13435
dne 13436
intro 13437
gen 13438
gen 13439
mp 244 13330 13440
intro 13441
= 214 148
imp 13443 83
all 13444
imp 13445 83
imp 13446 83
imp 212 13447
imp 13448 83
imp 13449 83
all 13450
imp 13451 83
imp 224 13452
all 13453
= 13344 1
imp 13455 83
all 13456
imp 13457 83
imp 13458 83
imp 13343 13459
imp 13460 83
imp 13461 83
all 13462
imp 13463 83
ind 224
+ 58 1
= 13466 1
imp 13467 83
all 13468
imp 13469 83
imp 13470 83
imp 206 13471
imp 13472 83
spec 13462 1 549
spec 206 0 549
mp 206 549 13475
* 173 1
+ 13477 1
= 13478 1
spec 13468 1 549
* 9 1
+ 13481 1
= 13482 0
mul0 173
law 13484
add0 13477
law 13486
subst 13483 13477 1 13485 13487
mp 13479 13480 13488
intro 13489
mp 13470 13476 13490
intro 13491
mp 13473 13474 13492
intro 13493
mp 13464 13465 13494
+ 306 8
= 13496 208
imp 13497 83
all 13498
imp 13499 83
imp 13500 83
imp 13359 13501
imp 13502 83
imp 13503 83
all 13504
imp 13505 83
mp 218 549 549
intro 13507
intro 13508
mp 220 549 13509
intro 13510
dne 13511
* 298 0
+ 13513 8
= 13514 295
imp 13515 83
all 13516
imp 13517 83
imp 13518 83
imp 13374 13519
imp 13520 83
imp 13521 83
all 13522
imp 13523 83
= 9 208
imp 13525 83
s 148
+ 13527 0
= 13528 295
imp 13529 83
all 13530
imp 13531 83
+ 306 148
= 13533 208
imp 13534 83
all 13535
imp 13536 83
imp 13537 83
imp 13532 13538
imp 13539 83
spec 13522 9 549
= 149 295
imp 13542 83
all 13543
imp 13544 83
imp 10449 83
s 208
+ 13547 0
= 13548 8
imp 13549 83
all 13550
imp 13551 83
imp 13546 13552
imp 12780 13553
spec 190 9 549
spec 13554 208 13555
mp 13545 13556 549
mp 13526 13557 549
mp 13532 549 13558
+ 213 9
= 13560 148
spec 13535 0 549
+ 303 148
= 13563 0
s 214
+ 303 20
s 13566
= 13567 173
refl 13565
law 13569
subst 13568 214 20 549 13570
addS 213 8
law 13572
subst 13564 13565 148 13571 13573
mp 13561 13562 13574
intro 13575
mp 13537 13559 13576
intro 13577
mp 13540 13541 13578
intro 13579
mp 13524 549 13580
intro 13581
+ 306 1
= 13583 208
imp 13584 83
all 13585
imp 13586 83
imp 13587 83
imp 12565 13588
imp 13589 83
spec 13522 1 549
spec 206 101 549
mp 12565 549 13592
* 208 173
+ 13594 1
= 13595 148
spec 13585 173 549
+ 13071 1
= 13598 0
+ 213 208
= 12914 0
+ 64 0
+ 64 148
= 13602 13603
= 0 295
= 0 148
refl 9
law 13607
subst 13606 9 208 549 13608
refl 208
law 13610
subst 13605 208 9 13609 13611
+ 58 9
refl 13613
law 13614
subst 13604 9 208 13612 13615
subst 13601 13560 148 13574 13616
mulS 208 0
law 13618
add0 13594
law 13620
subst 13599 13594 13600 13619 13621
subst 13599 13600 148 13617 13622
mp 13596 13597 13623
intro 13624
mp 13587 13593 13625
intro 13626
mp 13590 13591 13627
intro 13628
mp 13524 549 13629
intro 13630
mp 13526 13582 13631
intro 13632
dne 13633
mp 13524 549 13634
intro 13635
gen 13636
mp 217 13512 13637
intro 13638
dne 13639
intro 13640
mp 212 549 549
intro 13642
intro 13643
mp 220 549 13644
intro 13645
dne 13646
mp 212 13641 13647
mp 13506 549 13648
intro 13649
gen 13650
mp 223 549 13651
intro 13652
dne 13653
intro 13654
gen 13655
mp 13454 13495 13656
gen 13657
mp 226 13442 13658
intro 13659
gen 13302
mp 207 13660 13661
intro 13662
spec 178 0 549
mp 172 13664 13283
intro 13665
gen 13666
mp 202 13663 13667
intro 13668
= 149 20
imp 13670 83
all 13671
imp 13672 83
spec 161 8 549
= 318 20
imp 13675 83
all 13676
imp 13677 83
imp 97 12780
imp 13678 13679
= 296 20
imp 13681 83
all 13682
imp 13683 83
imp 97 12569
imp 13684 13685
all 13686
spec 114 9 549
spec 13687 0 13688
spec 13680 8 13689
imp 341 12780
imp 110 13691
spec 190 8 549
spec 13692 0 13693
mp 97 13694 549
mp 167 13695 549
mp 166 13690 13696
mp 184 13697 549
mp 13673 13674 13698
intro 13699
dne 13700
intro 13701
intro 13702
gen 13703
gen 13704
mp 195 13669 13705
intro 13706
mp 172 13664 549
= 296 101
imp 13709 83
all 13710
imp 13711 83
spec 13710 0 549
+ 295 8
= 13714 0
= 0 122
refl 124
law 13717
subst 13716 124 20 549 13718
subst 352 20 124 13719 6342
= 13714 117
+ 54 11808
= 0 10207
+ 101 196
+ 116 3811
= 13725 0
+ 54 102
+ 116 8
+ 54 13728
= 13729 196
spec 11296 0 11297
refl 13727
law 13732
subst 13730 102 11808 13731 13733
+ 116 196
+ 54 117
= 13735 13736
+ 297 11
+ 8 538
= 13738 13739
all 13740
spec 37 101 549
spec 13741 54 13742
spec 13737 0 13743
subst 13726 13727 13722 13734 13744
= 10207 117
refl 10254
law 13747
subst 13746 173 196 11797 13748
subst 10410 13724 13722 13745 13749
subst 13723 10254 13722 13750 13748
+ 1117 0
+ 1460 8
= 13753 0
+ 1460 0
= 13755 13736
+ 3811 0
+ 54 11
= 13757 13758
all 13759
spec 26 54 549
spec 13760 101 13761
spec 13756 0 13762
subst 13754 13727 13722 13734 13763
= 13714 16
= 295 0
s 4864
s 4787
= 13768 173
refl 13767
law 13770
subst 13769 4864 101 4866 13771
addS 101 1
law 13773
subst 8736 13767 208 13772 13774
subst 8735 552 208 13775 8969
subst 13766 552 1117 11298 13776
refl 318
law 13778
subst 13765 208 1117 13777 13779
subst 13715 13752 13722 13764 13780
subst 13715 13722 10254 13751 13781
subst 13721 173 8 13339 13782
subst 13715 124 20 13720 13783
mp 13675 13713 13784
intro 13785
mp 13712 549 13786
intro 13787
gen 13788
mp 176 13708 13789
intro 13790
dne 13791
mp 13678 549 13792
intro 13793
= 101 102
= 0 4864
refl 1553
law 13797
subst 13796 1553 20 1555 13798
subst 13795 1 0 13281 13799
subst 1453 28 8 549 13800
mp 40 549 13801
intro 13802
dne 13803
mp 13678 549 13804
intro 13805
mp 172 13794 13806
intro 13807
dne 13808
mp 13678 549 13809
intro 13810
gen 13811
mp 96 549 13812
intro 13813
dne 13814
intro 13815
intro 13816
gen 13817
gen 13818
mp 191 13707 13819
intro 13820
= 11 148
imp 13822 83
all 13823
imp 13824 83
imp 493 13825
all 13826
imp 186 13827
all 13828
imp 91 83
imp 13830 10189
all 13831
ind 186
mp 91 549 13213
intro 13834
dne 13835
intro 13836
gen 13837
mp 13832 13833 13838
= 28 208
imp 13840 83
all 13841
imp 13842 83
= 11 295
imp 13844 83
all 13845
imp 13846 83
spec 155 0 549
spec 154 20 13848
spec 12156 0 549
imp 12154 12593
spec 155 20 549
spec 13851 0 13852
mp 110 13853 549
subst 12569 173 8 13339 13854
mp 13678 549 13855
intro 13856
mp 13180 13850 13857
mp 397 13849 13858
subst 13847 173 8 13339 13859
mp 13843 549 13860
intro 13861
gen 13862
mp 176 13708 13863
intro 13864
dne 13865
mp 13825 549 13866
intro 13867
= 11 208
imp 13869 83
all 13870
imp 13871 83
spec 91 9 549
subst 13872 1 0 13281 13873
mp 13825 549 13874
intro 13875
mp 172 13868 13876
intro 13877
dne 13878
intro 13879
gen 13880
intro 13881
gen 13882
mp 13829 13839 13883
mp 187 13821 13884
intro 13885
= 173 1
imp 13887 83
= 9 173
imp 13889 83
all 13890
imp 13891 83
imp 13888 13892
imp 178 13893
all 13894
imp 3177 83
= 1 173
imp 13897 83
all 13898
imp 13899 83
imp 13896 13900
ind 178
mp 3177 549 3183
intro 13903
dne 13904
intro 13905
mp 13901 13902 13906
= 173 173
spec 13890 0 549
mp 13908 13909 11108
intro 13910
intro 13911
intro 13912
gen 13913
mp 13895 13907 13914
mp 179 13886 13915
intro 13916
mp 166 13690 549
spec 99 0 549
spec 98 8 13919
subst 380 8 0 549 11276
mp 452 13920 13921
mp 184 13918 13922
mp 13673 13674 13923
intro 13924
intro 13925
gen 13926
gen 13927
mp 170 13917 13928
intro 13929
nz 0
law 13931
+ 8 173
= 13933 11785
+ 0 9
= 13935 2
= 9 1
imp 13936 13937
+ 0 148
= 13939 16
= 148 8
imp 13940 13941
all 13942
spec 49 173 549
spec 13943 1 13944
spec 13938 8 13945
+ 20 9
= 13947 0
+ 148 8
= 13949 0
= 0 1553
add0 8
law 13952
refl 11785
law 13954
subst 13951 11785 8 13953 13955
subst 13950 8 11785 13956 549
+ 54 16
= 0 13949
+ 1185 8
= 13960 0
+ 54 21
= 13962 196
spec 12332 0 12333
refl 13758
law 13965
subst 13963 11 16 13964 13966
+ 1185 0
+ 54 28
= 13968 13969
spec 13760 8 13761
spec 13970 0 13971
subst 13961 13758 13958 13967 13972
= 13949 16
spec 12332 54 12333
+ 20 54
= 0 13976
= 13976 0
s 1553
= 13979 173
refl 11786
law 13981
subst 13980 11785 8 13953 13982
addS 8 1
law 13984
subst 13978 11786 9 13983 13985
refl 11781
law 13987
subst 13977 11781 9 13986 13988
subst 10449 11781 3811 13975 13989
refl 10
law 13991
subst 13974 9 3811 13990 13992
subst 13950 13757 13958 13973 13993
subst 13959 10 13958 13994 13992
+ 8 196
+ 20 3811
= 13997 0
+ 20 196
= 13999 13969
+ 101 11
+ 8 102
= 14001 14002
all 14003
spec 37 8 549
spec 14004 54 14005
spec 14000 0 14006
subst 13998 13758 13958 13967 14007
= 13947 28
refl 13933
law 14010
subst 14009 173 196 11797 14011
subst 13948 13996 13958 14008 14012
subst 13948 13958 10 13995 14013
subst 13948 10 11785 13957 14014
mp 13934 13946 14015
mp 13887 13932 14016
mp 83 549 14017
intro 14018
gen 14019
mp 159 549 14020
intro 14021
dne 14022
intro 14023
gen 14024
mp 162 13930 14025
intro 14026
spec 12627 0 549
+ 208 8
= 14029 173
= 0 124
refl 28
law 14032
subst 14031 28 8 549 14033
subst 380 8 28 14034 11276
= 14029 0
+ 54 45
s 28
s 124
= 0 14039
= 14039 0
+ 45 54
+ 8 101
+ 14043 54
= 14044 0
+ 0 1185
= 13996 13758
spec 37 0 549
spec 36 54 14048
spec 14047 20 14049
+ 0 13976
+ 8 552
= 14052 11
= 102 11808
spec 18 20 549
spec 14054 54 14055
refl 14051
law 14057
subst 14053 13976 1185 14056 14058
+ 14043 0
= 14060 14002
spec 26 0 549
spec 25 20 14062
spec 14061 54 14063
subst 14045 14051 14046 14059 14064
subst 14045 14046 14037 14050 14065
s 45
= 0 14044
+ 45 1
s 14069
+ 14043 1
s 14071
= 14072 173
add0 45
law 14074
refl 14070
law 14076
subst 14073 14069 45 14075 14077
addS 45 1
law 14079
subst 14045 14070 14067 14078 14080
refl 14042
law 14082
subst 14068 14042 14067 14081 14083
= 14039 173
spec 14054 0 14055
refl 14038
law 14087
subst 14085 28 45 14086 14088
subst 14041 14067 14042 14084 14089
subst 14041 14042 14037 14066 14090
subst 14040 14038 14037 14091 14088
+ 1117 8
= 14093 0
+ 54 124
= 14095 196
refl 13969
law 14097
subst 14096 28 45 14086 14098
= 13752 13727
spec 13760 20 13761
spec 14100 0 14101
subst 14094 13969 14037 14099 14102
= 14029 16
= 0 552
= 552 0
= 13767 173
refl 13979
law 14108
subst 14107 1553 20 1555 14109
addS 20 1
law 14111
subst 14106 13979 148 14110 14112
refl 13976
law 14114
subst 14105 13976 148 14113 14115
subst 1184 13976 1185 14056 14116
refl 149
law 14118
subst 14104 148 1185 14117 14119
subst 14036 13968 14037 14103 14120
subst 14036 14037 14038 14092 14121
subst 14030 28 8 14035 14122
mp 150 14028 14123
intro 14124
mp 12629 549 14125
intro 14126
gen 14127
mp 96 549 14128
intro 14129
dne 14130
intro 14131
gen 14132
gen 14133
mp 156 14027 14134
intro 14135
* 297 101
+ 14137 0
= 14138 135
imp 14139 83
all 14140
imp 14141 83
* 473 116
+ 14143 0
= 14144 14137
imp 14145 83
all 14146
imp 14147 83
* 8 101
+ 14149 11851
+ 14137 14150
= 14151 135
spec 14146 14150 549
* 20 116
+ 14154 64
+ 14143 14155
= 14156 12323
+ 297 8
= 0 8894
refl 14158
law 14160
subst 14159 14158 116 549 14161
subst 7427 116 14158 14162 7429
* 8894 8
+ 14154 14164
+ 14143 14165
* 8894 0
= 14166 14167
= 0 13728
refl 102
law 14170
subst 14169 102 20 549 14171
subst 352 20 102 14172 6342
= 14166 0
* 101 297
+ 14149 14175
+ 11579 14176
+ 64 14177
* 14158 102
* 8894 13728
= 0 14180
= 14180 0
+ 8 297
* 14183 11808
+ 20 473
+ 8 116
* 14185 14186
= 14187 0
+ 64 14149
+ 11579 14175
+ 14189 14190
* 8 20
+ 14192 14154
* 116 473
+ 11587 14194
+ 14193 14195
= 14196 0
+ 14149 14190
+ 64 14198
+ 14154 14195
+ 14192 14200
+ 14192 0
= 14201 14202
+ 14154 11626
+ 14154 0
+ 11587 14205
= 14204 14206
+ 14175 11
+ 14175 0
+ 8 14209
= 14208 14210
all 14211
spec 37 14149 549
spec 14212 11579 14213
spec 14207 14175 14214
refl 14199
law 14216
subst 14203 14198 14177 14215 14217
+ 14193 0
+ 14192 14205
= 14219 14220
* 20 101
+ 14222 8
+ 14223 0
+ 14222 11
= 14224 14225
all 14226
spec 26 64 549
spec 14227 14149 14228
spec 14221 14190 14229
subst 14197 14199 14178 14218 14230
* 8 11808
* 297 11808
+ 14232 14233
* 20 14186
* 473 14186
+ 14235 14236
= 14237 0
+ 14189 14233
+ 14193 14236
= 14240 14219
= 14236 0
+ 480 14137
+ 11557 14143
= 14244 0
+ 11579 14137
+ 11587 14143
= 14247 11626
spec 11638 101 11639
refl 14246
law 14250
subst 14248 14137 14175 14249 14251
+ 0 14143
= 14244 14253
refl 14243
law 14255
subst 14254 480 11579 11640 14256
subst 14245 14246 14190 14252 14257
* 473 11
+ 11557 478
= 14259 14260
* 653 11
+ 11555 11628
= 14262 14263
all 14264
spec 74 297 549
spec 14265 0 14266
spec 14261 101 14267
subst 14242 14243 14190 14258 14268
refl 14239
law 14270
subst 14241 14233 14190 14269 14271
+ 0 14236
= 14237 14273
= 14235 0
+ 59 14149
+ 69 14154
+ 0 14154
= 14277 14278
= 70 12318
spec 66 8 549
spec 14280 0 14281
refl 14276
law 14283
subst 14279 59 64 14282 14284
* 101 11
+ 137 354
= 14286 14287
all 14288
spec 74 8 549
spec 14289 0 14290
spec 72 101 14291
subst 14275 14276 14189 14285 14292
refl 14234
law 14294
subst 14274 14232 14189 14293 14295
subst 14238 14239 14191 14272 14296
* 14185 0
+ 70 478
= 14298 14299
* 124 0
+ 354 59
= 14301 14302
all 14303
spec 80 8 549
spec 14304 297 14305
spec 14300 11808 14306
subst 14188 14234 14191 14297 14307
subst 14188 14191 14178 14231 14308
* 14183 102
* 14185 13728
= 14311 14298
refl 14310
law 14313
subst 14312 102 11808 13731 14314
* 0 13728
= 14180 14316
+ 0 473
= 620 14318
spec 18 297 549
spec 14319 8 14320
refl 14179
law 14322
subst 14317 14158 14183 14321 14323
subst 14182 14310 14184 14315 14324
subst 14182 14184 14178 14309 14325
subst 14181 14179 14178 14326 14323
+ 11579 14149
+ 64 14328
+ 14175 14329
+ 11587 14154
+ 14192 14331
+ 14194 14332
= 14333 0
+ 14175 14328
+ 64 14335
+ 14194 14331
+ 14192 14337
= 14338 14202
= 14337 0
+ 14175 14149
+ 11579 14341
+ 14194 14154
+ 11587 14343
= 14344 11626
+ 14194 0
+ 0 14194
= 14346 14347
spec 18 14175 549
spec 14348 14149 14349
refl 14342
law 14351
subst 14345 14341 14176 14350 14352
+ 14194 11626
+ 11587 14346
= 14354 14355
* 297 653
+ 14357 11
+ 14357 0
+ 8 14359
= 14358 14360
all 14361
spec 37 14175 549
spec 14362 11579 14363
spec 14356 14149 14364
subst 14340 14342 14177 14353 14365
refl 14336
law 14367
subst 14339 14335 14177 14366 14368
+ 14194 14202
+ 14192 14346
= 14370 14371
spec 14362 64 14363
spec 14372 14328 14373
subst 14334 14336 14178 14369 14374
* 14158 0
+ 14149 14376
+ 14175 14377
+ 14194 14165
= 14379 14346
= 14165 0
+ 64 11579
+ 14149 14382
+ 14192 11587
+ 14154 14384
= 14385 0
+ 14149 11579
+ 64 14387
+ 14154 11587
+ 14192 14389
= 14390 14202
= 14205 14278
spec 18 14149 549
spec 14392 11579 14393
refl 14388
law 14395
subst 14391 14387 14328 14394 14396
+ 14154 14202
= 14398 14220
spec 14212 64 14213
spec 14399 11579 14400
subst 14386 14388 14329 14397 14401
= 14165 14205
= 14164 0
* 14183 0
* 14185 8
= 14406 0
+ 59 480
+ 69 11557
= 14409 0
+ 64 480
+ 14192 11557
= 14412 14202
refl 14411
law 14414
subst 14413 480 11579 11640 14415
+ 0 11557
= 14409 14417
refl 14408
law 14419
subst 14418 59 64 14282 14420
subst 14410 14411 14382 14416 14421
spec 14300 0 14306
subst 14407 14408 14382 14422 14423
= 14164 64
refl 14376
law 14426
subst 14425 14158 14183 14321 14427
subst 14404 14405 14382 14424 14428
refl 14377
law 14430
subst 14403 14376 14382 14429 14431
subst 14381 14383 14329 14402 14432
refl 14378
law 14434
subst 14380 14377 14329 14433 14435
+ 0 14165
= 14166 14437
+ 14137 14377
refl 14439
law 14440
subst 14438 14137 14175 14249 14441
subst 14174 14378 14330 14436 14442
subst 14174 14330 14178 14375 14443
subst 14174 14178 14179 14327 14444
subst 14168 102 20 14173 14445
subst 14157 14158 116 14163 14446
mp 14152 14153 14447
intro 14448
mp 14148 549 14449
intro 14450
gen 14451
mp 105 549 14452
intro 14453
dne 14454
mp 14142 549 14455
intro 14456
gen 14457
mp 120 549 14458
intro 14459
dne 14460
intro 14461
intro 14462
gen 14463
gen 14464
gen 14465
gen 14466
mp 147 14136 14467
intro 14468
+ 297 101
+ 14470 0
= 14471 122
imp 14472 83
all 14473
imp 14474 83
+ 473 116
+ 14476 0
= 14477 14470
imp 14478 83
all 14479
imp 14480 83
+ 14470 11
= 14482 122
spec 14479 11 549
+ 14476 21
= 14485 11808
= 14485 10107
= 14485 0
+ 101 297
+ 8 14489
+ 0 14490
+ 14158 102
+ 8894 13728
= 0 14493
= 14493 0
+ 14183 11808
+ 14185 14186
= 14497 0
+ 0 14489
+ 8 14499
spec 14004 0 14005
spec 35 14489 14501
+ 297 11808
+ 8 14503
+ 473 14186
+ 20 14505
= 14506 28
= 14505 0
+ 0 14470
+ 8 14476
= 14510 11
spec 14319 101 14320
refl 14509
law 14513
subst 14511 14470 14489 14512 14514
+ 653 11
+ 8 6294
= 14516 14517
all 14518
spec 37 297 549
spec 14519 0 14520
spec 11707 101 14521
subst 14508 14509 14499 14515 14522
refl 14504
law 14524
subst 14507 14503 14499 14523 14525
+ 14185 0
+ 20 620
= 14527 14528
+ 124 0
= 14530 14001
all 14531
spec 26 8 549
spec 14532 297 14533
spec 14529 11808 14534
subst 14498 14504 14500 14526 14535
subst 14498 14500 14491 14502 14536
+ 14183 102
+ 14185 13728
= 14539 14527
refl 14538
law 14541
subst 14540 102 11808 13731 14542
+ 0 13728
= 14493 14544
refl 14492
law 14546
subst 14545 14158 14183 14321 14547
subst 14495 14538 14496 14543 14548
subst 14495 14496 14491 14537 14549
subst 14494 14492 14491 14550 14547
+ 14489 16
+ 116 473
+ 14553 11802
= 14554 0
+ 0 14183
+ 101 14556
+ 8 14185
+ 116 14558
= 14559 0
+ 101 14183
+ 0 14561
+ 116 14185
+ 8 14563
= 14564 11
+ 116 28
+ 20 117
= 14566 14567
spec 13741 8 13742
spec 14568 297 14569
refl 14562
law 14571
subst 14565 14561 14490 14570 14572
+ 116 11
+ 8 117
= 14574 14575
spec 13741 0 13742
spec 14576 14183 14577
subst 14560 14562 14491 14573 14578
+ 297 16
+ 101 14580
+ 473 11802
+ 116 14582
= 14583 117
= 14582 0
+ 0 14158
+ 8 8894
= 14587 11
refl 14586
law 14589
subst 14588 14158 14183 14321 14590
spec 11707 8 14521
subst 14585 14586 14556 14591 14592
refl 14581
law 14594
subst 14584 14580 14556 14593 14595
+ 14553 0
+ 116 620
= 14597 14598
+ 14158 0
= 14600 13738
all 14601
spec 26 101 549
spec 14602 297 14603
spec 14599 16 14604
subst 14555 14581 14557 14596 14605
subst 14555 14557 14491 14579 14606
+ 14489 11
+ 14553 21
= 14609 14597
refl 14608
law 14611
subst 14610 11 16 13964 14612
+ 0 21
= 14485 14614
refl 14482
law 14616
subst 14615 14470 14489 14512 14617
subst 14488 14608 14552 14613 14618
subst 14488 14552 14491 14607 14619
subst 14488 14491 14492 14551 14620
subst 14487 102 20 14173 14621
subst 14486 14158 116 14163 14622
mp 14483 14484 14623
intro 14624
mp 14481 549 14625
intro 14626
gen 14627
mp 105 549 14628
intro 14629
dne 14630
mp 14475 549 14631
intro 14632
gen 14633
mp 120 549 14634
intro 14635
dne 14636
intro 14637
intro 14638
gen 14639
gen 14640
gen 14641
gen 14642
mp 134 14469 14643
intro 14644
= 117 20
imp 14646 83
all 14647
imp 14648 83
= 14574 20
spec 12611 11 549
+ 297 21
= 14652 0
= 14652 16
= 0 9503
refl 13728
law 14656
subst 14655 13728 101 549 14657
refl 101
law 14659
subst 547 101 13728 14658 14660
+ 0 14186
+ 13728 0
+ 9503 8
= 0 14664
= 14664 0
+ 14186 0
+ 20 297
+ 14668 8
= 14669 0
+ 8 11295
spec 35 116 14501
+ 20 14158
= 14673 28
spec 11607 0 11608
refl 14575
law 14676
subst 14674 117 11295 14675 14677
+ 14668 0
+ 20 538
= 14679 14680
spec 14532 116 14533
spec 14681 0 14682
subst 14670 14575 14671 14678 14683
subst 14670 14671 14662 14672 14684
= 14664 16
spec 11607 8 11608
refl 14663
law 14688
subst 14686 13728 14186 14687 14689
subst 14666 14667 14662 14685 14690
subst 14665 14663 14662 14691 14689
+ 116 16
+ 297 11802
= 14694 0
+ 8 9503
= 14696 11
refl 14544
law 14698
subst 14697 13728 14186 14687 14699
spec 11708 0 11709
spec 13740 8 14701
subst 14695 14544 14662 14700 14702
= 14652 538
refl 14574
law 14705
subst 14704 11 16 13964 14706
subst 14653 14693 14662 14703 14707
subst 14653 14662 14663 14692 14708
subst 14654 13728 101 14661 14709
subst 14653 102 20 14173 14710
mp 14650 14651 14711
intro 14712
mp 12613 549 14713
intro 14714
gen 14715
mp 105 549 14716
intro 14717
dne 14718
mp 14649 549 14719
intro 14720
gen 14721
mp 105 549 14722
intro 14723
dne 14724
intro 14725
intro 14726
gen 14727
gen 14728
gen 14729
mp 115 14645 14730
intro 14731
= 11785 0
spec 95 1 549
= 1553 0
subst 14735 8 0 549 13953
mp 14733 14734 14736
intro 14737
intro 14738
gen 14739
gen 14740
mp 100 14732 14741
intro 14742
spec 89 0 549
mp 6 14744 11765
intro 14745
gen 14746
mp 92 14743 14747
intro 14748
spec 84 1 549
mp 3 14750 10503
intro 14751
gen 14752
mp 87 14749 14753
intro 14754
* 456 8
= 14756 0
* 0 21
* 8 456
= 14759 0
+ 12318 64
+ 14149 14192
= 14762 0
+ 70 64
+ 137 14192
= 14765 11568
spec 66 0 549
spec 65 8 14767
refl 14764
law 14769
subst 14766 64 59 14768 14770
+ 0 14192
= 14762 14772
spec 65 20 14767
refl 14761
law 14775
subst 14773 12318 70 14774 14776
subst 14763 14764 77 14771 14777
* 8 102
+ 14149 59
= 14779 14780
spec 74 0 549
spec 73 20 14782
spec 14781 8 14783
subst 14760 14761 77 14778 14784
* 456 0
* 0 456
= 14786 14787
spec 66 21 549
spec 14788 0 14789
subst 14757 14758 77 14785 14790
gen 14791
gen 14792
gen 14793
mp 81 14755 14794
intro 14795
* 20 13933
* 20 173
+ 69 14798
= 14797 14799
imp 72 14800
all 14801
* 8 2
+ 59 13261
= 14803 14804
ind 72
* 20 11785
= 14807 0
= 69 0
+ 59 1
+ 69 1
= 14811 231
* 20 1
= 0 14813
mul0 8
law 14815
refl 13261
law 14817
subst 14814 13261 1 14816 14818
refl 14810
law 14820
subst 14812 1 13261 14819 14821
= 0 14811
add0 59
law 14824
subst 14823 14810 59 14825 14821
subst 14809 14810 14804 14822 14826
= 14807 70
refl 14803
law 14829
subst 14828 2 0 10503 14830
subst 14808 59 14804 14827 14831
mp 14805 14806 14832
* 101 13947
= 14834 0
* 20 12
s 21
* 101 14837
= 14838 0
+ 68 20
* 101 21
+ 14841 101
= 14842 0
+ 71 20
+ 256 137
+ 14845 101
= 14846 0
+ 70 20
+ 69 14848
+ 137 101
+ 256 14850
= 14851 257
* 101 9
= 0 14853
mulS 20 0
law 14855
refl 14798
law 14857
subst 14854 14798 14848 14856 14858
refl 14849
law 14860
subst 14852 14848 14798 14859 14861
+ 14845 0
+ 256 11568
= 14863 14864
+ 12449 0
+ 323 11
= 14866 14867
all 14868
spec 26 69 549
spec 14869 70 14870
spec 14865 20 14871
subst 14847 14849 14799 14862 14872
= 14842 11808
refl 14840
law 14875
subst 14874 68 71 549 14876
subst 14843 14844 14799 14873 14877
mulS 20 11
law 14879
subst 14839 14840 14799 14878 14880
= 14834 354
addS 8 0
law 14883
refl 14797
law 14885
subst 14882 13933 12 14884 14886
subst 14835 14836 14799 14881 14887
intro 14888
gen 14889
mp 14802 14833 14890
gen 14891
gen 14892
mp 75 14796 14893
intro 14894
* 8 173
* 173 8
= 14896 14897
imp 65 14898
all 14899
= 11293 51
ind 65
= 13261 0
= 0 734
refl 51
law 14905
subst 14904 51 1 1625 14906
mul0 0
law 14908
subst 14903 1 51 14907 14909
mp 14901 14902 14910
* 20 9
= 14912 0
+ 59 8
+ 69 20
= 14915 0
+ 64 8
* 9 20
= 0 14918
spec 62 0 549
spec 61 8 14920
refl 14897
law 14922
subst 14919 14897 14917 14921 14923
= 14915 45
refl 14914
law 14926
subst 14925 59 64 549 14927
subst 14916 14917 14897 14924 14928
mulS 8 0
law 14930
subst 14913 14914 14897 14929 14931
intro 14932
gen 14933
mp 14900 14911 14934
gen 14935
mp 67 14895 14936
intro 14937
* 9 173
+ 14896 173
= 14939 14940
imp 61 14941
all 14942
+ 11293 1
= 13477 14944
ind 61
= 13481 0
+ 13261 1
= 0 14948
add0 11293
law 14950
refl 14944
law 14952
subst 14949 14944 11293 14951 14953
= 0 13261
refl 11293
law 14956
subst 14955 11293 1 14909 14957
subst 2240 11293 14944 14954 14958
subst 14947 1 14944 14959 13485
mp 14945 14946 14960
* 148 9
= 14962 0
+ 12642 148
= 14964 0
+ 60 9
+ 69 8
+ 14967 148
= 14968 0
+ 60 8
s 14970
+ 14967 20
s 14972
= 14973 0
+ 14914 0
s 14975
+ 14915 8
s 14977
= 14978 0
+ 14914 173
+ 14915 9
= 14981 13935
= 0 14912
refl 14896
law 14984
subst 14983 14896 14914 14931 14985
refl 14980
law 14987
subst 14982 14914 14896 14986 14988
= 0 14981
addS 14914 0
law 14991
subst 14990 14980 14976 14992 14988
subst 14979 14980 14940 14989 14993
= 14973 173
+ 14967 0
+ 231 8
= 14996 14997
+ 12399 0
+ 257 8
= 14999 15000
all 15001
spec 32 59 549
spec 15002 0 15003
spec 14998 8 15004
refl 14971
law 15006
subst 14995 14970 14975 15005 15007
subst 14974 14976 14940 14994 15008
addS 60 8
law 15010
subst 14969 14971 14940 15009 15011
= 14964 13939
subst 15013 58 60 549 13615
subst 14965 14966 14940 15012 15014
mulS 9 0
law 15016
subst 14963 13613 14940 15015 15017
intro 15018
gen 15019
mp 14943 14961 15020
gen 15021
mp 63 14938 15022
intro 15023
* 54 173
= 15025 173
imp 56 15026
all 15027
* 54 1
= 15029 1
ind 56
mul0 54
law 15032
mp 15030 15031 15033
* 54 9
= 15035 0
+ 10386 54
= 15037 0
s 1824
+ 10386 1
s 15040
= 15041 0
s 55
s 10386
= 15044 173
refl 15043
law 15046
subst 15045 55 0 549 15047
= 15041 173
add0 55
law 15050
refl 15039
law 15052
subst 15049 1824 55 15051 15053
subst 15042 15043 173 15048 15054
addS 55 1
law 15056
subst 15038 15039 173 15055 15057
mulS 54 0
law 15059
subst 15036 1100 173 15058 15060
intro 15061
gen 15062
mp 15028 15034 15063
mp 57 15024 15064
intro 15065
* 1 173
= 15067 1
imp 52 15068
all 15069
* 1 1
= 15071 1
ind 52
mul0 1
law 15074
mp 15072 15073 15075
* 1 9
= 15077 0
+ 734 1
= 15079 0
add0 51
law 15081
subst 15080 51 1 549 15082
mulS 1 0
law 15084
subst 15078 1415 1 15083 15085
intro 15086
gen 15087
mp 15070 15076 15088
mp 53 15066 15089
intro 15090
= 102 28
imp 15092 6337
= 117 11
imp 15094 9497
all 15095
spec 43 20 549
spec 15096 8 15097
spec 15093 0 15098
= 124 0
= 14043 0
subst 15101 16 11 12161 549
subst 15100 45 11 15102 14086
mp 39 15099 15103
intro 15104
gen 15105
gen 15106
gen 15107
mp 50 15091 15108
intro 15109
+ 20 173
= 15111 13933
imp 15112 40
imp 41 15113
all 15114
= 11785 2
imp 15116 93
ind 41
subst 14735 2 0 10503 549
subst 340 11785 0 15119 13956
intro 15120
mp 15117 15118 15121
= 14038 12
inj 28 11
law 15124
+ 101 9
= 15126 0
subst 15127 13933 12 14884 549
= 0 15126
addS 20 0
law 15130
refl 15111
law 15132
subst 15129 15111 14038 15131 15133
subst 14041 15111 12 15128 15134
mp 15123 15125 15135
mp 39 549 15136
intro 15137
intro 15138
gen 15139
mp 15115 15122 15140
gen 15141
gen 15142
mp 44 15110 15143
intro 15144
+ 101 21
= 15146 0
+ 456 8
= 15148 0
+ 11802 0
+ 11803 0
+ 20 102
= 15151 15152
spec 14532 20 14533
spec 15153 0 15154
= 15148 16
spec 14054 8 14055
refl 22
law 15158
subst 15156 21 11802 15157 15159
subst 15149 15150 34 15155 15160
= 0 15148
+ 456 0
+ 101 28
= 15163 15164
= 14663 14574
all 15166
spec 26 20 549
spec 15167 8 15168
spec 15165 0 15169
subst 15162 22 23 15170 15159
subst 15147 22 34 15161 15171
gen 15172
gen 15173
gen 15174
mp 38 15145 15175
intro 15176
+ 20 16
+ 124 20
= 0 15179
spec 15167 0 15168
spec 14531 8 15181
refl 29
law 15183
subst 15180 29 15178 15182 15184
= 15146 102
refl 23
law 15187
subst 15186 11 16 13964 15188
subst 15147 15178 29 15185 15189
subst 15149 23 29 15190 15170
gen 15191
gen 15192
gen 15193
mp 33 15177 15194
intro 15195
+ 21 173
+ 20 13933
= 15197 15198
imp 24 15199
all 15200
+ 11 1
+ 8 2
= 15202 15203
ind 24
+ 21 1
= 15206 0
= 21 28
= 0 11785
refl 2
law 15210
subst 15209 2 0 10503 15211
refl 11
law 15213
subst 15208 0 2 15212 15214
add0 11
law 15216
subst 15207 11 15203 15215 15217
mp 15204 15205 15218
+ 456 9
= 15220 0
s 22
s 15148
= 15223 0
s 23
s 15146
= 15226 0
+ 20 12
+ 101 14837
= 15229 102
= 0 13947
subst 15231 13933 12 14884 14011
refl 15228
law 15233
subst 15230 12 13933 15232 15234
= 0 15229
addS 20 11
law 15237
subst 15236 15228 15225 15238 15234
subst 15227 15228 15198 15235 15239
= 15223 173
refl 15222
law 15242
subst 15241 22 23 549 15243
subst 15224 15225 15198 15240 15244
addS 21 0
law 15246
subst 15221 15222 15198 15245 15247
intro 15248
gen 15249
mp 15201 15219 15250
gen 15251
gen 15252
mp 27 15196 15253
intro 15254
+ 173 8
= 13933 15256
imp 17 15257
all 15258
= 2 5
ind 17
subst 14733 0 5 11833 10503
mp 15260 15261 15262
= 14837 0
s 16
+ 9 20
= 0 15266
spec 14 0 549
spec 13 8 15268
refl 15256
law 15270
subst 15267 15256 15265 15269 15271
= 14837 173
refl 12
law 15274
subst 15273 11 16 549 15275
subst 15264 15265 15256 15272 15276
subst 13948 12 15256 15277 14884
intro 15278
gen 15279
mp 15259 15263 15280
gen 15281
mp 19 15255 15282
intro 15283
+ 9 173
s 13933
= 15285 15286
imp 13 15287
all 15288
+ 173 1
= 15290 11784
ind 13
+ 9 1
= 15293 0
subst 13889 0 2 15212 11108
add0 173
law 15296
subst 15294 173 11784 15295 15297
mp 15291 15292 15298
+ 148 9
= 15300 0
s 10
s 13949
= 15303 0
s 12
s 14837
= 15306 173
refl 15305
law 15308
subst 15307 12 13933 15232 15309
= 15303 173
refl 15302
law 15312
subst 15311 10 12 549 15313
subst 15304 15305 15286 15310 15314
addS 9 0
law 15316
subst 15301 15302 15286 15315 15317
intro 15318
gen 15319
mp 15289 15299 15320
gen 15321
mp 15 15284 15322
intro 15323
+ 1 173
= 15325 173
imp 6 15326
all 15327
ind 6
mp 764 15329 1561
+ 1 9
= 15331 0
s 5
s 599
= 15334 173
refl 15333
law 15336
subst 15335 5 0 549 15337
addS 1 0
law 15339
subst 15332 15333 173 15338 15340
intro 15341
gen 15342
mp 15328 15330 15343
mp 7 15324 15344
intro 15345
gen 10503
mp 4 15346 15347"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n1 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n1) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n4 : Nat, ((((n0 + (Nat.succ 0)) + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n1 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n1) = (Nat.succ 0)))))) → ((((∃ n4 : Nat, ((n1 + n4) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (((n0 + (Nat.succ 0)) + n4) = n1)) → (n2 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n3) = n2))))) → (n3 = n0)))))))) :=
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
