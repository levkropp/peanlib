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
  peanis_table% "v n4
z
s 1
+ 0 2
= 3 1
v n1
v n3
= 5 6
imp 4 7
v n0
+ 2 9
v n5
+ 11 2
= 10 12
bot
imp 13 14
all 15
imp 16 14
v n2
s 18
+ 19 9
= 20 12
imp 21 14
all 22
imp 23 14
* 12 9
+ 25 18
= 26 0
imp 27 14
all 28
imp 29 14
imp 30 14
imp 24 31
imp 32 14
imp 17 33
imp 34 14
imp 8 35
imp 36 14
= 9 18
imp 4 38
s 5
+ 40 9
= 41 12
imp 42 14
all 43
imp 44 14
+ 25 5
= 46 6
imp 47 14
all 48
imp 49 14
imp 50 14
imp 45 51
imp 52 14
imp 17 53
imp 54 14
imp 39 55
imp 56 14
s 0
+ 58 9
= 59 11
imp 60 14
all 61
imp 62 14
s 6
+ 64 9
= 65 11
imp 66 14
all 67
imp 68 14
= 20 5
imp 70 14
all 71
imp 72 14
= 59 6
imp 74 14
all 75
imp 76 14
imp 73 77
imp 77 73
imp 79 14
imp 78 80
imp 81 14
imp 69 82
imp 63 83
imp 57 84
imp 37 85
all 86
all 87
all 88
all 89
all 90"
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
+ 101 20
= 426 11
imp 340 427
imp 339 428
all 429
all 430
all 431
all 432
= 173 196
all 434
* 1 20
+ 436 0
= 8 437
imp 93 438
all 439
all 440
all 441
v n6
+ 443 297
= 444 20
+ 116 101
= 446 8
* 443 0
+ 448 116
* 297 0
+ 450 101
+ 449 451
= 452 382
imp 447 453
imp 445 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
= 28 116
imp 463 83
all 464
imp 465 83
+ 297 54
= 296 467
imp 468 83
all 469
imp 470 83
imp 471 402
= 318 467
imp 473 83
all 474
imp 475 83
imp 476 380
= 296 101
imp 478 83
all 479
imp 480 83
imp 481 166
imp 166 481
hyp
+ 116 54
= 485 1
imp 486 402
= 196 467
imp 488 83
all 489
imp 490 83
= 149 467
imp 492 83
all 493
imp 494 83
* 467 0
+ 496 20
= 497 116
imp 498 83
all 499
imp 500 83
imp 501 83
imp 495 502
imp 503 83
imp 491 504
imp 486 380
= 10 467
imp 507 83
all 508
imp 509 83
+ 496 8
= 511 101
imp 512 83
all 513
imp 514 83
imp 515 83
imp 510 516
imp 517 83
imp 491 518
= 102 116
imp 520 83
all 521
imp 522 83
imp 523 83
= 117 8
imp 525 83
all 526
imp 527 83
imp 528 83
imp 529 255
spec 293 20 484
spec 530 101 531
+ 124 20
+ 533 116
s 534
+ 535 0
= 536 534
imp 537 83
all 538
imp 539 83
+ 29 101
spec 161 541 484
+ 8 148
+ 543 116
+ 544 101
+ 545 0
= 546 534
imp 547 83
all 548
imp 549 83
= 536 545
imp 551 83
all 552
imp 553 83
+ 122 101
+ 555 297
s 556
+ 557 0
+ 20 208
+ 559 297
+ 560 116
= 558 561
imp 562 83
all 563
imp 564 83
+ 561 0
= 566 8
imp 567 83
all 568
imp 569 83
= 558 8
imp 571 83
all 572
imp 573 83
imp 570 574
imp 565 575
+ 297 101
+ 577 116
+ 578 443
s 579
+ 580 0
= 581 20
imp 582 83
all 583
imp 584 83
= 581 8
imp 586 83
all 587
imp 588 83
imp 97 589
imp 585 590
all 591
+ 0 9
+ 593 101
+ 594 20
s 541
spec 114 596 484
spec 592 595 597
spec 576 541 598
+ 596 1
= 600 595
spec 552 1 484
+ 535 1
= 603 0
* 54 8
* 54 20
* 54 101
* 1 116
+ 608 54
+ 607 609
+ 606 610
+ 605 611
+ 55 612
= 0 545
= 545 0
+ 436 610
+ 605 616
+ 55 617
* 1 8
* 1 101
+ 608 1
+ 620 621
+ 606 622
+ 619 623
+ 51 624
+ 618 625
+ 617 624
= 627 612
+ 54 1
= 629 54
* 54 116
* 1 297
+ 632 54
+ 631 633
+ 620 634
+ 606 635
+ 632 1
+ 608 637
+ 607 638
+ 436 639
+ 636 640
+ 607 634
+ 606 642
= 641 643
+ 55 636
+ 51 640
+ 645 646
+ 55 643
= 647 648
imp 644 649
imp 630 650
* 54 297
* 1 443
+ 653 54
+ 652 654
+ 608 655
+ 607 656
+ 653 1
+ 632 658
+ 631 659
+ 620 660
+ 657 661
= 662 8
+ 55 657
+ 51 661
+ 664 665
+ 55 8
= 666 667
imp 663 668
imp 630 669
all 670
= 629 20
* 54 443
v n7
* 1 674
+ 675 54
+ 673 676
+ 632 677
+ 631 678
+ 675 1
+ 653 680
+ 652 681
+ 608 682
+ 679 683
= 684 8
+ 55 679
+ 51 683
+ 686 687
= 688 382
imp 685 689
imp 672 690
all 691
all 692
* 54 674
v n8
* 1 695
+ 696 54
+ 694 697
+ 653 698
+ 652 699
+ 700 101
= 701 8
+ 55 700
+ 51 101
+ 703 704
= 705 382
imp 702 706
imp 672 707
all 708
all 709
all 710
+ 55 116
+ 712 704
= 713 382
imp 447 714
imp 672 715
all 716
all 717
all 718
all 719
+ 54 297
= 721 20
+ 712 451
= 723 382
imp 447 724
imp 722 725
all 726
all 727
all 728
all 729
all 730
spec 461 54 484
spec 731 1 732
spec 720 617 733
spec 711 624 734
spec 693 54 735
spec 671 612 736
spec 651 0 737
spec 3 54 484
mp 630 738 739
+ 616 623
= 741 611
+ 635 639
= 743 642
+ 55 635
+ 51 639
+ 745 746
+ 55 642
= 747 748
imp 744 749
imp 630 750
+ 656 660
= 752 8
+ 55 656
+ 51 660
+ 754 755
= 756 667
imp 753 757
imp 630 758
all 759
+ 678 682
= 761 8
+ 55 678
+ 51 682
+ 763 764
= 765 382
imp 762 766
imp 672 767
all 768
all 769
+ 699 101
= 771 8
+ 55 699
+ 773 704
= 774 382
imp 772 775
imp 672 776
all 777
all 778
all 779
spec 720 616 733
spec 780 623 781
spec 770 54 782
spec 760 611 783
spec 751 8 784
mp 630 785 739
+ 610 622
= 787 610
+ 1 54
= 789 54
+ 634 638
= 791 634
+ 51 634
+ 55 638
+ 793 794
+ 55 634
= 795 796
imp 792 797
imp 790 798
+ 655 659
= 800 8
+ 51 655
+ 55 659
+ 802 803
= 804 667
imp 801 805
imp 790 806
all 807
= 789 20
+ 677 681
= 810 8
+ 51 677
+ 55 681
+ 812 813
= 814 382
imp 811 815
imp 809 816
all 817
all 818
+ 698 101
= 820 8
+ 51 698
+ 55 101
+ 822 823
= 824 382
imp 821 825
imp 809 826
all 827
all 828
all 829
+ 51 116
+ 831 823
= 832 382
imp 447 833
imp 809 834
all 835
all 836
all 837
all 838
+ 1 297
= 840 20
+ 831 451
= 842 382
imp 447 843
imp 841 844
all 845
all 846
all 847
all 848
all 849
spec 461 1 484
spec 850 54 851
spec 839 610 852
spec 830 622 853
spec 819 54 854
spec 808 610 855
spec 799 20 856
spec 6 54 484
mp 790 857 858
+ 609 621
= 860 609
+ 633 637
= 862 633
+ 55 633
+ 51 637
+ 864 865
= 866 864
imp 863 867
imp 630 868
+ 654 658
= 870 8
+ 55 654
+ 51 658
+ 872 873
= 874 667
imp 871 875
imp 630 876
all 877
+ 676 680
= 879 8
+ 55 676
+ 51 680
+ 881 882
= 883 382
imp 880 884
imp 672 885
all 886
all 887
+ 697 101
= 889 8
+ 55 697
+ 891 704
= 892 382
imp 890 893
imp 672 894
all 895
all 896
all 897
spec 720 609 733
spec 898 621 899
spec 888 54 900
spec 878 609 901
spec 869 101 902
mp 630 903 739
+ 1 1
= 905 1
+ 51 54
+ 51 1
+ 907 908
= 909 907
imp 630 910
imp 906 911
= 629 8
+ 51 8
= 909 914
imp 913 915
imp 906 916
all 917
= 905 20
= 909 382
imp 913 920
imp 919 921
all 922
all 923
+ 54 101
= 925 8
+ 907 704
= 927 382
imp 926 928
imp 919 929
all 930
all 931
all 932
+ 831 704
= 934 382
imp 447 935
imp 919 936
all 937
all 938
all 939
all 940
spec 850 1 851
spec 941 54 942
spec 933 1 943
spec 924 1 944
spec 918 54 945
spec 912 116 946
spec 3 1 484
mp 906 947 948
mp 630 949 739
mp 861 904 950
mp 788 859 951
mp 742 786 952
mp 628 740 953
= 20 625
= 594 618
+ 605 636
= 544 957
= 101 0
+ 957 0
= 545 960
imp 959 961
imp 958 962
= 560 8
= 116 0
= 561 11
imp 965 966
imp 964 967
all 968
+ 101 295
+ 970 443
= 971 8
+ 971 20
= 973 11
imp 340 974
imp 972 975
all 976
all 977
spec 432 594 484
spec 978 20 979
spec 969 618 980
spec 963 625 981
= 544 0
+ 620 609
+ 436 984
+ 605 985
+ 55 986
+ 607 621
+ 436 988
+ 619 989
+ 51 990
+ 987 991
+ 986 990
= 993 617
+ 608 633
+ 620 995
+ 606 996
+ 631 637
+ 620 998
+ 436 999
+ 997 1000
= 1001 636
+ 55 997
+ 51 1000
+ 1003 1004
= 1005 645
imp 1002 1006
imp 630 1007
+ 632 654
+ 608 1009
+ 607 1010
+ 652 658
+ 608 1012
+ 620 1013
+ 1011 1014
= 1015 8
+ 55 1011
+ 51 1014
+ 1017 1018
= 1019 667
imp 1016 1020
imp 630 1021
all 1022
+ 653 676
+ 632 1024
+ 631 1025
+ 673 680
+ 632 1027
+ 608 1028
+ 1026 1029
= 1030 8
+ 55 1026
+ 51 1029
+ 1032 1033
= 1034 382
imp 1031 1035
imp 672 1036
all 1037
all 1038
+ 675 697
+ 653 1040
+ 652 1041
+ 1042 101
= 1043 8
+ 55 1042
+ 1045 704
= 1046 382
imp 1044 1047
imp 672 1048
all 1049
all 1050
all 1051
spec 720 986 733
spec 1052 990 1053
spec 1039 54 1054
spec 1023 617 1055
spec 1008 0 1056
mp 630 1057 739
+ 985 989
= 1059 616
+ 996 999
= 1061 635
+ 55 996
+ 51 999
+ 1063 1064
= 1065 745
imp 1062 1066
imp 630 1067
+ 1010 1013
= 1069 8
+ 55 1010
+ 51 1013
+ 1071 1072
= 1073 667
imp 1070 1074
imp 630 1075
all 1076
+ 1025 1028
= 1078 8
+ 55 1025
+ 51 1028
+ 1080 1081
= 1082 382
imp 1079 1083
imp 672 1084
all 1085
all 1086
+ 1041 101
= 1088 8
+ 55 1041
+ 1090 704
= 1091 382
imp 1089 1092
imp 672 1093
all 1094
all 1095
all 1096
spec 720 985 733
spec 1097 989 1098
spec 1087 54 1099
spec 1077 616 1100
spec 1068 8 1101
mp 630 1102 739
+ 984 988
= 1104 610
+ 995 998
= 1106 634
+ 51 995
+ 51 998
+ 1108 1109
= 1110 793
imp 1107 1111
imp 906 1112
+ 1009 1012
= 1114 8
+ 51 1009
+ 51 1012
+ 1116 1117
= 1118 914
imp 1115 1119
imp 906 1120
all 1121
+ 1024 1027
= 1123 8
+ 51 1024
+ 51 1027
+ 1125 1126
= 1127 382
imp 1124 1128
imp 919 1129
all 1130
all 1131
+ 1040 101
= 1133 8
+ 51 1040
+ 1135 704
= 1136 382
imp 1134 1137
imp 919 1138
all 1139
all 1140
all 1141
spec 941 984 942
spec 1142 988 1143
spec 1132 1 1144
spec 1122 610 1145
spec 1113 20 1146
mp 906 1147 948
+ 51 633
+ 55 637
+ 1149 1150
= 1151 864
imp 863 1152
imp 790 1153
+ 51 654
+ 55 658
+ 1155 1156
= 1157 667
imp 871 1158
imp 790 1159
all 1160
+ 51 676
+ 55 680
+ 1162 1163
= 1164 382
imp 880 1165
imp 809 1166
all 1167
all 1168
+ 51 697
+ 1170 823
= 1171 382
imp 890 1172
imp 809 1173
all 1174
all 1175
all 1176
spec 839 609 852
spec 1177 621 1178
spec 1169 54 1179
spec 1161 609 1180
spec 1154 101 1181
mp 790 1182 858
mp 861 1183 950
mp 1105 1148 1184
mp 1060 1103 1185
mp 994 1058 1186
= 101 991
= 593 987
+ 605 997
= 543 1190
+ 1190 0
= 544 1192
imp 965 1193
imp 1191 1194
= 559 8
= 297 0
= 560 11
imp 1197 1198
imp 1196 1199
all 1200
= 970 8
+ 970 20
= 1203 11
imp 340 1204
imp 1202 1205
all 1206
all 1207
spec 432 593 484
spec 1208 101 1209
spec 1201 987 1210
spec 1195 991 1211
= 543 0
+ 436 622
+ 619 1214
+ 55 1215
+ 51 986
+ 1216 1217
+ 1215 986
= 1219 986
+ 620 638
+ 436 1221
+ 1222 997
= 1223 997
+ 55 1222
+ 51 997
+ 1225 1226
= 1227 1003
imp 1224 1228
imp 630 1229
+ 608 659
+ 620 1231
+ 1232 1011
= 1233 8
+ 55 1232
+ 51 1011
+ 1235 1236
= 1237 667
imp 1234 1238
imp 630 1239
all 1240
+ 632 681
+ 608 1242
+ 1243 1026
= 1244 8
+ 55 1243
+ 51 1026
+ 1246 1247
= 1248 382
imp 1245 1249
imp 672 1250
all 1251
all 1252
+ 696 1
+ 675 1254
+ 653 1255
+ 632 1256
+ 1257 101
= 1258 8
+ 55 1257
+ 1260 704
= 1261 382
imp 1259 1262
imp 672 1263
all 1264
all 1265
all 1266
spec 720 1215 733
spec 1267 986 1268
spec 1253 54 1269
spec 1241 986 1270
spec 1230 0 1271
mp 630 1272 739
+ 1214 985
= 1274 985
+ 1221 996
= 1276 996
+ 51 1221
+ 1278 1063
= 1279 1063
imp 1277 1280
imp 790 1281
+ 1231 1010
= 1283 8
+ 51 1231
+ 1285 1071
= 1286 667
imp 1284 1287
imp 790 1288
all 1289
+ 1242 1025
= 1291 8
+ 51 1242
+ 1293 1080
= 1294 382
imp 1292 1295
imp 809 1296
all 1297
all 1298
+ 1256 101
= 1300 8
+ 51 1256
+ 1302 823
= 1303 382
imp 1301 1304
imp 809 1305
all 1306
all 1307
all 1308
spec 839 1214 852
spec 1309 985 1310
spec 1299 54 1311
spec 1290 985 1312
spec 1282 8 1313
mp 790 1314 858
+ 622 984
= 1316 984
+ 638 995
= 1318 995
+ 51 638
+ 1320 1108
= 1321 1108
imp 1319 1322
imp 906 1323
+ 659 1009
= 1325 8
+ 51 659
+ 1327 1116
= 1328 914
imp 1326 1329
imp 906 1330
all 1331
+ 681 1024
= 1333 8
+ 51 681
+ 1335 1125
= 1336 382
imp 1334 1337
imp 919 1338
all 1339
all 1340
+ 1255 101
= 1342 8
+ 51 1255
+ 1344 704
= 1345 382
imp 1343 1346
imp 919 1347
all 1348
all 1349
all 1350
spec 941 622 942
spec 1351 984 1352
spec 1341 1 1353
spec 1332 984 1354
spec 1324 20 1355
mp 906 1356 948
+ 621 609
= 1358 609
+ 637 633
= 1360 633
+ 865 1149
= 1362 1149
imp 1361 1363
imp 906 1364
+ 658 654
= 1366 8
+ 873 1155
= 1368 914
imp 1367 1369
imp 906 1370
all 1371
+ 680 676
= 1373 8
+ 882 1162
= 1375 382
imp 1374 1376
imp 919 1377
all 1378
all 1379
+ 1254 101
= 1381 8
+ 51 1254
+ 1383 704
= 1384 382
imp 1382 1385
imp 919 1386
all 1387
all 1388
all 1389
spec 941 621 942
spec 1390 609 1391
spec 1380 1 1392
spec 1372 609 1393
spec 1365 101 1394
mp 906 1395 948
+ 908 907
= 1397 907
imp 790 1398
imp 906 1399
= 789 8
= 1397 914
imp 1401 1402
imp 906 1403
all 1404
= 1397 382
imp 1401 1406
imp 919 1407
all 1408
all 1409
+ 1 101
= 1411 8
+ 908 704
= 1413 382
imp 1412 1414
imp 919 1415
all 1416
all 1417
all 1418
spec 941 1 942
spec 1419 54 1420
spec 1410 1 1421
spec 1405 54 1422
spec 1400 116 1423
mp 906 1424 948
mp 790 1425 858
mp 1359 1396 1426
mp 1317 1357 1427
mp 1275 1315 1428
mp 1220 1273 1429
= 9 1217
= 0 1216
+ 605 1222
= 8 1433
= 148 0
+ 1433 0
= 543 1436
imp 1435 1437
imp 1434 1438
= 208 0
= 559 11
imp 1440 1441
imp 40 1442
all 1443
spec 432 0 484
spec 431 9 1445
spec 1444 1216 1446
spec 1439 1217 1447
= 0 1433
= 1433 0
add0 0
law 1451
+ 0 1215
+ 8 1222
= 1454 11
= 1222 0
add0 1
law 1457
+ 1 1214
+ 1 1221
= 1460 5
= 1221 0
+ 1 622
+ 1 638
= 1464 5
= 638 0
+ 1 621
+ 1 637
= 1468 5
= 637 0
= 637 2
spec 52 116 484
refl 621
law 1473
subst 1471 608 1 1472 1474
subst 1470 905 1 1458 1475
refl 1467
law 1477
subst 1469 621 1 1476 1478
+ 0 637
= 638 1480
spec 52 101 484
refl 622
law 1483
subst 1481 620 1 1482 1484
subst 1466 1467 905 1479 1485
subst 1466 905 1 1458 1486
refl 1463
law 1488
subst 1465 622 1 1487 1489
+ 0 638
= 1221 1491
spec 52 20 484
refl 1214
law 1494
subst 1492 436 1 1493 1495
subst 1462 1463 905 1490 1496
subst 1462 905 1 1458 1497
refl 1459
law 1499
subst 1461 1214 1 1498 1500
+ 0 1221
= 1222 1502
spec 52 8 484
refl 1215
law 1505
subst 1503 619 1 1504 1506
subst 1456 1459 905 1501 1507
subst 1456 905 1 1458 1508
refl 1453
law 1510
subst 1455 1215 1 1509 1511
+ 0 1222
= 1433 1513
spec 56 0 484
refl 1216
law 1516
subst 1514 55 0 1515 1517
subst 1450 1453 2 1512 1518
subst 1450 2 0 1452 1519
subst 1449 1216 0 1520 1517
mp 1432 1448 1521
+ 54 8
+ 54 20
= 1524 0
+ 619 985
+ 51 1526
+ 605 1214
+ 51 1528
+ 1527 1529
+ 1526 1528
= 1531 986
+ 436 996
+ 606 1221
+ 1533 1534
= 1535 997
+ 51 1533
+ 51 1534
+ 1537 1538
= 1539 1226
imp 1536 1540
imp 906 1541
+ 620 1010
+ 607 1231
+ 1543 1544
= 1545 8
+ 51 1543
+ 51 1544
+ 1547 1548
= 1549 914
imp 1546 1550
imp 906 1551
all 1552
+ 608 1025
+ 631 1242
+ 1554 1555
= 1556 8
+ 51 1554
+ 51 1555
+ 1558 1559
= 1560 382
imp 1557 1561
imp 919 1562
all 1563
all 1564
+ 632 1041
+ 1566 101
= 1567 8
+ 51 1566
+ 1569 704
= 1570 382
imp 1568 1571
imp 919 1572
all 1573
all 1574
all 1575
spec 941 1526 942
spec 1576 1528 1577
spec 1565 1 1578
spec 1553 986 1579
spec 1542 0 1580
mp 906 1581 948
+ 985 1214
= 1583 985
+ 996 1221
= 1585 996
+ 51 996
+ 55 1221
+ 1587 1588
= 1589 1063
imp 1586 1590
imp 790 1591
+ 1010 1231
= 1593 8
+ 51 1010
+ 55 1231
+ 1595 1596
= 1597 667
imp 1594 1598
imp 790 1599
all 1600
+ 1025 1242
= 1602 8
+ 51 1025
+ 55 1242
+ 1604 1605
= 1606 382
imp 1603 1607
imp 809 1608
all 1609
all 1610
+ 51 1041
+ 1612 823
= 1613 382
imp 1089 1614
imp 809 1615
all 1616
all 1617
all 1618
spec 839 985 852
spec 1619 1214 1620
spec 1611 54 1621
spec 1601 985 1622
spec 1592 8 1623
mp 790 1624 858
+ 984 622
= 1626 984
+ 995 638
= 1628 995
+ 1108 1320
= 1630 1108
imp 1629 1631
imp 906 1632
+ 1009 659
= 1634 8
+ 1116 1327
= 1636 914
imp 1635 1637
imp 906 1638
all 1639
+ 1024 681
= 1641 8
+ 1125 1335
= 1643 382
imp 1642 1644
imp 919 1645
all 1646
all 1647
spec 1142 622 1143
spec 1648 1 1649
spec 1640 984 1650
spec 1633 20 1651
mp 906 1652 948
+ 1149 865
= 1654 1149
imp 863 1655
imp 906 1656
+ 1155 873
= 1658 914
imp 871 1659
imp 906 1660
all 1661
+ 1162 882
= 1663 382
imp 880 1664
imp 919 1665
all 1666
all 1667
+ 1170 704
= 1669 382
imp 890 1670
imp 919 1671
all 1672
all 1673
all 1674
spec 941 609 942
spec 1675 621 1676
spec 1668 1 1677
spec 1662 609 1678
spec 1657 101 1679
mp 906 1680 948
mp 861 1681 950
mp 1627 1653 1682
mp 1584 1625 1683
mp 1532 1582 1684
= 8 1529
= 54 1527
+ 619 1533
= 54 1688
+ 1688 0
= 1524 1690
imp 340 1691
imp 1689 1692
= 54 8
= 925 11
imp 959 1695
imp 1694 1696
all 1697
= 1524 11
imp 340 1699
imp 1694 1700
all 1701
all 1702
spec 432 54 484
spec 1703 8 1704
spec 1698 1527 1705
spec 1693 1529 1706
= 54 1526
= 54 0
+ 619 0
= 54 1710
imp 1709 1711
spec 441 0 484
spec 440 54 1713
spec 1712 1526 1714
= 54 985
= 54 437
imp 1709 1717
+ 620 0
= 8 1719
imp 93 1720
all 1721
spec 441 8 484
spec 1722 54 1723
spec 1718 985 1724
= 54 984
= 54 1719
imp 1709 1727
+ 608 0
= 8 1729
imp 93 1730
all 1731
spec 441 20 484
spec 1732 54 1733
spec 1728 984 1734
= 54 609
= 54 1729
imp 1709 1737
+ 632 0
= 8 1739
imp 93 1740
all 1741
spec 441 101 484
spec 1742 54 1743
spec 1738 609 1744
= 54 54
= 54 1739
imp 1709 1747
+ 653 0
= 8 1749
imp 93 1750
all 1751
spec 441 116 484
spec 1752 54 1753
spec 1748 54 1754
refl 54
law 1756
mp 1746 1755 1757
mp 1736 1745 1758
mp 1726 1735 1759
mp 1716 1725 1760
mp 1708 1715 1761
mp 1687 1707 1762
+ 619 1534
= 0 1764
= 1764 0
+ 1 8
spec 6 8 484
+ 1 1528
+ 1 1534
= 1770 5
= 1534 0
+ 8 1
add0 8
law 1774
+ 8 1214
+ 20 1221
= 1777 28
refl 1776
law 1779
subst 1778 1214 1 1498 1780
= 1534 1502
spec 56 8 484
refl 1528
law 1784
subst 1782 605 8 1783 1785
subst 1772 1776 1773 1781 1786
subst 1772 1773 8 1775 1787
refl 1769
law 1789
subst 1771 1528 8 1788 1790
+ 0 1534
= 1764 1792
spec 52 0 484
refl 1529
law 1795
subst 1793 51 1 1794 1796
subst 1766 1769 1767 1791 1797
subst 1766 1767 8 1768 1798
subst 1765 1529 8 1799 1796
mp 1686 1763 1800
subst 1525 1530 1217 1685 1801
spec 434 8 484
subst 1435 1523 1217 1802 1803
mp 1431 1522 1804
subst 1213 1218 987 1430 1805
mp 1189 1212 1806
+ 619 1000
= 0 1808
= 1808 0
spec 6 101 484
+ 1 990
+ 1 1000
= 1813 5
= 1000 0
+ 1 989
+ 1 999
= 1817 5
= 999 0
+ 1 988
+ 1 998
= 1821 5
= 998 0
+ 101 1
add0 101
law 1825
+ 101 621
+ 116 637
= 1828 117
refl 1827
law 1830
subst 1829 621 1 1476 1831
= 998 1480
spec 56 101 484
refl 988
law 1835
subst 1833 607 101 1834 1836
subst 1823 1827 1824 1832 1837
subst 1823 1824 101 1826 1838
refl 1820
law 1840
subst 1822 988 101 1839 1841
+ 0 998
= 999 1843
refl 989
law 1845
subst 1844 436 1 1493 1846
subst 1819 1820 1411 1842 1847
subst 1819 1411 101 1811 1848
refl 1816
law 1850
subst 1818 989 101 1849 1851
+ 0 999
= 1000 1853
refl 990
law 1855
subst 1854 619 1 1504 1856
subst 1815 1816 1411 1852 1857
subst 1815 1411 101 1811 1858
refl 1812
law 1860
subst 1814 990 101 1859 1861
+ 0 1000
= 1808 1863
refl 991
law 1865
subst 1864 51 1 1794 1866
subst 1810 1812 1411 1862 1867
subst 1810 1411 101 1811 1868
subst 1809 991 101 1869 1866
mp 1188 1807 1870
subst 983 992 618 1187 1871
mp 956 982 1872
+ 619 640
= 0 1874
= 1874 0
+ 1 20
spec 6 20 484
+ 1 624
+ 1 640
= 1880 5
= 640 0
+ 1 623
+ 1 639
= 1884 5
= 639 0
+ 20 1
add0 20
law 1888
+ 20 622
+ 101 638
= 1891 102
refl 1890
law 1893
subst 1892 622 1 1487 1894
= 639 1491
spec 56 20 484
refl 623
law 1898
subst 1896 606 20 1897 1899
subst 1886 1890 1887 1895 1900
subst 1886 1887 20 1889 1901
refl 1883
law 1903
subst 1885 623 20 1902 1904
+ 0 639
= 640 1906
refl 624
law 1908
subst 1907 619 1 1504 1909
subst 1882 1883 1877 1905 1910
subst 1882 1877 20 1878 1911
refl 1879
law 1913
subst 1881 624 20 1912 1914
+ 0 640
= 1874 1916
refl 625
law 1918
subst 1917 51 1 1794 1919
subst 1876 1879 1877 1915 1920
subst 1876 1877 20 1878 1921
subst 1875 625 20 1922 1919
mp 955 1873 1923
subst 615 626 613 954 1924
refl 595
law 1926
subst 614 595 613 1925 1927
+ 51 1215
+ 613 1929
+ 612 1215
= 1931 612
+ 643 1222
= 1933 643
+ 51 1222
+ 648 1935
= 1936 648
imp 1934 1937
imp 630 1938
+ 631 655
+ 607 1940
+ 1941 1232
= 1942 8
+ 55 1941
+ 51 1232
+ 1944 1945
= 1946 667
imp 1943 1947
imp 630 1948
all 1949
+ 652 677
+ 631 1951
+ 1952 1243
= 1953 8
+ 55 1952
+ 51 1243
+ 1955 1956
= 1957 382
imp 1954 1958
imp 672 1959
all 1960
all 1961
+ 673 698
+ 652 1963
+ 1964 101
= 1965 8
+ 55 1964
+ 1967 704
= 1968 382
imp 1966 1969
imp 672 1970
all 1971
all 1972
all 1973
spec 720 612 733
spec 1974 1215 1975
spec 1962 54 1976
spec 1950 612 1977
spec 1939 0 1978
mp 630 1979 739
+ 611 1214
= 1981 611
+ 642 1221
= 1983 642
+ 748 1278
= 1985 748
imp 1984 1986
imp 630 1987
+ 1940 1231
= 1989 8
+ 55 1940
+ 1991 1285
= 1992 667
imp 1990 1993
imp 630 1994
all 1995
+ 1951 1242
= 1997 8
+ 55 1951
+ 1999 1293
= 2000 382
imp 1998 2001
imp 672 2002
all 2003
all 2004
+ 1963 101
= 2006 8
+ 55 1963
+ 2008 704
= 2009 382
imp 2007 2010
imp 672 2011
all 2012
all 2013
all 2014
spec 720 611 733
spec 2015 1214 2016
spec 2005 54 2017
spec 1996 611 2018
spec 1988 8 2019
mp 630 2020 739
+ 796 1320
= 2022 796
imp 792 2023
imp 630 2024
+ 55 655
+ 2026 1327
= 2027 667
imp 801 2028
imp 630 2029
all 2030
+ 55 677
+ 2032 1335
= 2033 382
imp 811 2034
imp 672 2035
all 2036
all 2037
+ 55 698
+ 2039 704
= 2040 382
imp 821 2041
imp 672 2042
all 2043
all 2044
all 2045
spec 720 610 733
spec 2046 622 2047
spec 2038 54 2048
spec 2031 610 2049
spec 2025 20 2050
mp 630 2051 739
mp 788 2052 951
mp 1982 2021 2053
mp 1932 1980 2054
= 1 1929
= 596 613
+ 605 643
= 535 2058
= 1 0
+ 2058 0
= 603 2061
imp 2060 2062
imp 2059 2063
= 557 8
+ 557 1
= 2066 11
imp 2060 2067
imp 2065 2068
all 2069
= 580 8
+ 580 20
= 2072 11
imp 340 2073
imp 2071 2074
all 2075
all 2076
spec 432 596 484
spec 2077 1 2078
spec 2070 613 2079
spec 2064 1929 2080
= 535 0
+ 54 541
+ 54 534
= 2084 0
+ 606 988
+ 605 2086
+ 55 2087
+ 1527 2088
+ 1526 2087
= 2090 612
+ 607 998
+ 606 2092
+ 1533 2093
= 2094 643
+ 55 2093
+ 1537 2096
= 2097 648
imp 2095 2098
imp 790 2099
+ 631 1012
+ 607 2101
+ 1543 2102
= 2103 8
+ 55 2102
+ 1547 2105
= 2106 667
imp 2104 2107
imp 790 2108
all 2109
+ 652 1027
+ 631 2111
+ 1554 2112
= 2113 8
+ 55 2112
+ 1558 2115
= 2116 382
imp 2114 2117
imp 809 2118
all 2119
all 2120
+ 1569 823
= 2122 382
imp 1568 2123
imp 809 2124
all 2125
all 2126
all 2127
spec 839 1526 852
spec 2128 2087 2129
spec 2121 54 2130
spec 2110 612 2131
spec 2100 0 2132
mp 790 2133 858
+ 985 2086
= 2135 611
+ 996 2092
= 2137 642
+ 55 2092
+ 1587 2139
= 2140 748
imp 2138 2141
imp 790 2142
+ 1010 2101
= 2144 8
+ 55 2101
+ 1595 2146
= 2147 667
imp 2145 2148
imp 790 2149
all 2150
+ 1025 2111
= 2152 8
+ 55 2111
+ 1604 2154
= 2155 382
imp 2153 2156
imp 809 2157
all 2158
all 2159
spec 1619 2086 1620
spec 2160 54 2161
spec 2151 611 2162
spec 2143 8 2163
mp 790 2164 858
+ 55 998
+ 1108 2166
= 2167 796
imp 1107 2168
imp 790 2169
+ 55 1012
+ 1116 2171
= 2172 667
imp 1115 2173
imp 790 2174
all 2175
+ 55 1027
+ 1125 2177
= 2178 382
imp 1124 2179
imp 809 2180
all 2181
all 2182
+ 1135 823
= 2184 382
imp 1134 2185
imp 809 2186
all 2187
all 2188
all 2189
spec 839 984 852
spec 2190 988 2191
spec 2183 54 2192
spec 2176 610 2193
spec 2170 20 2194
mp 790 2195 858
mp 1105 2196 1184
mp 2136 2165 2197
mp 2091 2134 2198
= 541 2088
= 534 0
= 2084 1690
imp 2201 2202
imp 1689 2203
= 556 0
+ 54 556
= 2206 11
imp 2205 2207
imp 1694 2208
all 2209
spec 1703 541 1704
spec 2210 1527 2211
spec 2204 2088 2212
mp 1687 2213 1762
+ 605 623
+ 55 2215
+ 2216 991
+ 2215 990
= 2218 2087
+ 606 639
+ 2220 1000
= 2221 2093
+ 55 2220
+ 2223 1004
= 2224 2096
imp 2222 2225
imp 630 2226
+ 607 660
+ 2228 1014
= 2229 8
+ 55 2228
+ 2231 1018
= 2232 667
imp 2230 2233
imp 630 2234
all 2235
+ 631 682
+ 2237 1029
= 2238 8
+ 55 2237
+ 2240 1033
= 2241 382
imp 2239 2242
imp 672 2243
all 2244
all 2245
+ 673 1255
+ 652 2247
+ 2248 101
= 2249 8
+ 55 2248
+ 2251 704
= 2252 382
imp 2250 2253
imp 672 2254
all 2255
all 2256
all 2257
spec 720 2215 733
spec 2258 990 2259
spec 2246 54 2260
spec 2236 2087 2261
spec 2227 0 2262
mp 630 2263 739
+ 623 989
= 2265 2086
+ 639 999
= 2267 2092
+ 55 639
+ 2269 1064
= 2270 2139
imp 2268 2271
imp 630 2272
+ 660 1013
= 2274 8
+ 55 660
+ 2276 1072
= 2277 667
imp 2275 2278
imp 630 2279
all 2280
+ 682 1028
= 2282 8
+ 55 682
+ 2284 1081
= 2285 382
imp 2283 2286
imp 672 2287
all 2288
all 2289
+ 2247 101
= 2291 8
+ 55 2247
+ 2293 704
= 2294 382
imp 2292 2295
imp 672 2296
all 2297
all 2298
all 2299
spec 720 623 733
spec 2300 989 2301
spec 2290 54 2302
spec 2281 2086 2303
spec 2273 8 2304
mp 630 2305 739
+ 622 988
= 2307 988
+ 638 998
= 2309 998
+ 794 1109
= 2311 2166
imp 2310 2312
imp 630 2313
+ 659 1012
= 2315 8
+ 803 1117
= 2317 667
imp 2316 2318
imp 630 2319
all 2320
+ 681 1027
= 2322 8
+ 813 1126
= 2324 382
imp 2323 2325
imp 672 2326
all 2327
all 2328
+ 55 1255
+ 2330 704
= 2331 382
imp 1343 2332
imp 672 2333
all 2334
all 2335
all 2336
spec 720 622 733
spec 2337 988 2338
spec 2329 54 2339
spec 2321 988 2340
spec 2314 20 2341
mp 630 2342 739
+ 621 621
= 2344 621
+ 637 637
= 2346 637
+ 865 1150
= 2348 1150
imp 2347 2349
imp 790 2350
+ 658 658
= 2352 8
+ 873 1156
= 2354 667
imp 2353 2355
imp 790 2356
all 2357
+ 680 680
= 2359 8
+ 882 1163
= 2361 382
imp 2360 2362
imp 809 2363
all 2364
all 2365
+ 1383 823
= 2367 382
imp 1382 2368
imp 809 2369
all 2370
all 2371
all 2372
spec 839 621 852
spec 2373 621 2374
spec 2366 54 2375
spec 2358 621 2376
spec 2351 101 2377
mp 790 2378 858
+ 908 908
= 2380 908
imp 906 2381
imp 906 2382
= 905 8
= 2380 914
imp 2384 2385
imp 906 2386
all 2387
= 2380 382
imp 2384 2389
imp 919 2390
all 2391
all 2392
spec 1419 1 1420
spec 2393 1 2394
spec 2388 1 2395
spec 2383 116 2396
mp 906 2397 948
mp 906 2398 948
mp 2345 2379 2399
mp 2308 2343 2400
mp 2266 2306 2401
mp 2219 2264 2402
= 29 2216
+ 605 2220
= 533 2405
+ 2405 0
= 534 2407
imp 965 2408
imp 2406 2409
= 555 8
= 556 11
imp 1197 2412
imp 2411 2413
all 2414
= 578 8
+ 578 20
= 2417 11
imp 340 2418
imp 2416 2419
all 2420
all 2421
spec 432 29 484
spec 2422 101 2423
spec 2415 2216 2424
spec 2410 991 2425
= 533 0
+ 55 624
+ 2428 1529
+ 624 1528
= 2430 2215
+ 640 1534
= 2432 2220
+ 55 640
+ 2434 1538
= 2435 2223
imp 2433 2436
imp 630 2437
+ 661 1544
= 2439 8
+ 55 661
+ 2441 1548
= 2442 667
imp 2440 2443
imp 630 2444
all 2445
+ 683 1555
= 2447 8
+ 55 683
+ 2449 1559
= 2450 382
imp 2448 2451
imp 672 2452
all 2453
all 2454
+ 632 2247
+ 2456 101
= 2457 8
+ 55 2456
+ 2459 704
= 2460 382
imp 2458 2461
imp 672 2462
all 2463
all 2464
all 2465
spec 720 624 733
spec 2466 1528 2467
spec 2455 54 2468
spec 2446 2215 2469
spec 2438 0 2470
mp 630 2471 739
+ 623 1214
= 2473 623
+ 639 1221
= 2475 639
+ 746 1588
= 2477 2269
imp 2476 2478
imp 790 2479
+ 660 1231
= 2481 8
+ 755 1596
= 2483 667
imp 2482 2484
imp 790 2485
all 2486
+ 682 1242
= 2488 8
+ 764 1605
= 2490 382
imp 2489 2491
imp 809 2492
all 2493
all 2494
+ 51 2247
+ 2496 823
= 2497 382
imp 2292 2498
imp 809 2499
all 2500
all 2501
all 2502
spec 839 623 852
spec 2503 1214 2504
spec 2495 54 2505
spec 2487 623 2506
spec 2480 8 2507
mp 790 2508 858
+ 622 622
= 2510 622
+ 638 638
= 2512 638
+ 794 1320
= 2514 794
imp 2513 2515
imp 630 2516
+ 659 659
= 2518 8
+ 803 1327
= 2520 667
imp 2519 2521
imp 630 2522
all 2523
+ 681 681
= 2525 8
+ 813 1335
= 2527 382
imp 2526 2528
imp 672 2529
all 2530
all 2531
spec 2337 622 2338
spec 2532 54 2533
spec 2524 622 2534
spec 2517 20 2535
mp 630 2536 739
+ 865 865
= 2538 865
imp 2347 2539
imp 906 2540
+ 873 873
= 2542 914
imp 2353 2543
imp 906 2544
all 2545
+ 882 882
= 2547 382
imp 2360 2548
imp 919 2549
all 2550
all 2551
spec 1390 621 1391
spec 2552 1 2553
spec 2546 621 2554
spec 2541 101 2555
mp 906 2556 948
mp 2345 2557 2399
mp 2511 2537 2558
mp 2474 2509 2559
mp 2431 2472 2560
= 28 2428
+ 605 640
= 124 2563
+ 2563 0
= 533 2565
imp 340 2566
imp 2564 2567
= 122 8
= 555 11
imp 959 2570
imp 2569 2571
all 2572
= 577 8
+ 577 20
= 2575 11
imp 340 2576
imp 2574 2577
all 2578
all 2579
spec 432 28 484
spec 2580 8 2581
spec 2573 2428 2582
spec 2568 1529 2583
= 124 0
+ 625 1216
+ 624 1215
= 2587 624
+ 640 1222
= 2589 640
+ 646 1225
= 2591 2434
imp 2590 2592
imp 790 2593
+ 661 1232
= 2595 8
+ 665 1235
= 2597 667
imp 2596 2598
imp 790 2599
all 2600
+ 683 1243
= 2602 8
+ 687 1246
= 2604 382
imp 2603 2605
imp 809 2606
all 2607
all 2608
+ 51 2456
+ 2610 823
= 2611 382
imp 2458 2612
imp 809 2613
all 2614
all 2615
all 2616
spec 839 624 852
spec 2617 1215 2618
spec 2609 54 2619
spec 2601 624 2620
spec 2594 0 2621
mp 790 2622 858
+ 746 1278
= 2624 746
imp 2476 2625
imp 906 2626
+ 755 1285
= 2628 914
imp 2482 2629
imp 906 2630
all 2631
+ 764 1293
= 2633 382
imp 2489 2634
imp 919 2635
all 2636
all 2637
+ 2496 704
= 2639 382
imp 2292 2640
imp 919 2641
all 2642
all 2643
all 2644
spec 941 623 942
spec 2645 1214 2646
spec 2638 1 2647
spec 2632 623 2648
spec 2627 8 2649
mp 906 2650 948
mp 2474 2651 2559
mp 2588 2623 2652
= 101 1874
+ 1874 0
= 124 2655
imp 93 2656
imp 2654 2657
= 116 8
= 122 11
imp 340 2660
imp 2659 2661
all 2662
= 297 8
+ 297 20
= 2665 11
imp 340 2666
imp 2664 2667
all 2668
all 2669
spec 432 20 484
spec 2670 0 2671
spec 2663 625 2672
spec 2658 1216 2673
mp 955 2674 1923
mp 1432 2675 1521
subst 2585 2586 2428 2653 2676
mp 2562 2584 2677
mp 1686 2678 1800
subst 2427 2429 2216 2561 2679
mp 2404 2426 2680
mp 1188 2681 1870
subst 2201 2217 2088 2403 2682
mp 2200 2214 2683
subst 2085 2089 613 2199 2684
spec 434 541 484
subst 2082 2083 613 2685 2686
mp 2057 2081 2687
= 1 1215
= 1 1710
imp 2060 2690
spec 440 1 1713
spec 2691 1215 2692
= 1 1214
= 1 437
imp 2060 2695
spec 1722 1 1723
spec 2696 1214 2697
= 1 622
= 1 1719
imp 2060 2700
spec 1732 1 1733
spec 2701 622 2702
= 1 621
= 1 1729
imp 2060 2705
spec 1742 1 1743
spec 2706 621 2707
= 1 1
= 1 1739
imp 2060 2710
spec 1752 1 1753
spec 2711 1 2712
refl 1
law 2714
mp 2709 2713 2715
mp 2704 2708 2716
mp 2699 2703 2717
mp 2694 2698 2718
mp 2689 2693 2719
mp 2056 2688 2720
subst 604 1930 613 2055 2721
subst 604 613 595 1928 2722
mp 601 602 2723
intro 2724
mp 554 599 2725
+ 544 0
= 2727 533
imp 2728 83
all 2729
imp 2730 83
+ 560 0
= 2732 555
imp 2733 83
all 2734
imp 2735 83
+ 555 8
= 566 2737
imp 2738 83
all 2739
imp 2740 83
imp 528 2741
imp 2736 2742
+ 971 0
= 2744 578
imp 2745 83
all 2746
imp 2747 83
+ 973 0
+ 578 8
= 2749 2750
imp 2751 83
all 2752
imp 2753 83
imp 97 2754
imp 2748 2755
all 2756
+ 116 298
+ 2758 674
+ 2759 0
= 2760 101
imp 2761 83
all 2762
imp 2763 83
+ 2759 20
+ 2765 0
= 2766 124
imp 2767 83
all 2768
imp 2769 83
imp 97 2770
imp 2764 2771
all 2772
all 2773
spec 133 594 484
spec 2774 29 2775
spec 2757 20 2776
spec 2743 101 2777
= 117 20
imp 2779 83
all 2780
imp 2781 83
+ 543 0
= 2783 124
imp 2784 83
all 2785
imp 2786 83
+ 559 0
= 2788 122
imp 2789 83
all 2790
imp 2791 83
+ 297 0
= 2793 8
imp 2794 83
all 2795
imp 2796 83
+ 122 8
= 2732 2798
imp 2799 83
all 2800
imp 2801 83
imp 2797 2802
imp 2792 2803
+ 970 0
= 2805 577
imp 2806 83
all 2807
imp 2808 83
+ 1203 0
+ 577 8
= 2810 2811
imp 2812 83
all 2813
imp 2814 83
imp 97 2815
imp 2809 2816
all 2817
+ 2758 0
= 2819 101
imp 2820 83
all 2821
imp 2822 83
+ 2758 20
+ 2824 0
= 2825 124
imp 2826 83
all 2827
imp 2828 83
imp 97 2829
imp 2823 2830
all 2831
all 2832
spec 133 593 484
spec 2833 28 2834
spec 2818 101 2835
spec 2804 8 2836
= 318 8
imp 2838 83
all 2839
imp 2840 83
+ 116 8
= 2788 2842
imp 2843 83
all 2844
imp 2845 83
imp 2841 2846
imp 466 2847
= 102 297
imp 2849 83
all 2850
imp 2851 83
+ 426 0
+ 297 8
= 2853 2854
imp 2855 83
all 2856
imp 2857 83
imp 97 2858
imp 2852 2859
all 2860
spec 133 0 484
spec 132 20 2862
spec 2861 9 2863
spec 2848 0 2864
mp 397 2865 484
mp 166 2866 484
mp 2787 2837 2867
imp 965 2797
spec 99 101 484
spec 2869 8 2870
refl 8
law 2872
subst 380 8 101 484 2873
mp 339 2871 2874
mp 2782 2868 2875
mp 2731 2778 2876
mp 523 2877 484
mp 550 2726 2878
mp 540 542 2879
intro 2880
mp 524 532 2881
intro 2882
+ 467 0
= 2884 116
imp 2885 83
all 2886
imp 2887 83
imp 2888 83
+ 443 54
+ 2890 0
= 2891 8
imp 2892 83
all 2893
imp 2894 83
imp 2895 83
= 10 2890
imp 2897 83
all 2898
imp 2899 83
imp 2896 2900
spec 293 485 484
spec 2901 101 2902
+ 297 116
s 2904
+ 2905 0
= 2906 2904
imp 2907 83
all 2908
imp 2909 83
spec 161 446 484
+ 295 467
+ 2912 0
= 2913 2904
imp 2914 83
all 2915
imp 2916 83
= 2906 2912
imp 2918 83
all 2919
imp 2920 83
s 444
+ 2922 0
+ 298 2890
= 2923 2924
imp 2925 83
all 2926
imp 2927 83
+ 2924 0
= 2929 8
imp 2930 83
all 2931
imp 2932 83
= 2923 8
imp 2934 83
all 2935
imp 2936 83
imp 2933 2937
imp 2928 2938
+ 674 443
s 2940
+ 2941 0
= 2942 20
imp 2943 83
all 2944
imp 2945 83
= 2942 8
imp 2947 83
all 2948
imp 2949 83
imp 97 2950
imp 2946 2951
all 2952
+ 208 485
s 446
spec 114 2955 484
spec 2953 2954 2956
spec 2939 446 2957
+ 2955 54
= 2959 2954
spec 2919 54 484
+ 2905 54
= 2962 0
s 54
+ 631 2964
+ 607 2965
+ 436 2966
+ 619 2967
+ 51 2968
= 0 2912
= 2912 0
+ 619 616
+ 51 2972
+ 631 54
+ 620 2974
+ 436 2975
+ 619 2976
+ 51 2977
+ 2973 2978
+ 2972 2977
= 2980 2968
+ 436 635
+ 652 54
+ 608 2983
+ 620 2984
+ 436 2985
+ 2982 2986
+ 652 2964
+ 631 2988
+ 620 2989
+ 436 2990
= 2987 2991
+ 51 2982
+ 51 2986
+ 2993 2994
+ 51 2991
= 2995 2996
imp 2992 2997
imp 906 2998
+ 620 656
+ 673 54
+ 632 3001
+ 608 3002
+ 620 3003
+ 3000 3004
= 3005 8
+ 51 3000
+ 51 3004
+ 3007 3008
= 3009 914
imp 3006 3010
imp 906 3011
all 3012
+ 608 678
+ 694 54
+ 653 3015
+ 632 3016
+ 608 3017
+ 3014 3018
= 3019 8
+ 51 3014
+ 51 3018
+ 3021 3022
= 3023 382
imp 3020 3024
imp 919 3025
all 3026
all 3027
+ 632 699
+ 3029 101
= 3030 8
+ 51 3029
+ 3032 704
= 3033 382
imp 3031 3034
imp 919 3035
all 3036
all 3037
all 3038
spec 941 2972 942
spec 3039 2977 3040
spec 3028 1 3041
spec 3013 2968 3042
spec 2999 0 3043
mp 906 3044 948
+ 616 2976
= 3046 2967
+ 635 2985
= 3048 2990
+ 51 635
+ 51 2985
+ 3050 3051
+ 51 2990
= 3052 3053
imp 3049 3054
imp 906 3055
+ 656 3003
= 3057 8
+ 51 656
+ 51 3003
+ 3059 3060
= 3061 914
imp 3058 3062
imp 906 3063
all 3064
+ 678 3017
= 3066 8
+ 51 678
+ 51 3017
+ 3068 3069
= 3070 382
imp 3067 3071
imp 919 3072
all 3073
all 3074
+ 51 699
+ 3076 704
= 3077 382
imp 772 3078
imp 919 3079
all 3080
all 3081
all 3082
spec 941 616 942
spec 3083 2976 3084
spec 3075 1 3085
spec 3065 2967 3086
spec 3056 8 3087
mp 906 3088 948
+ 610 2975
= 3090 2966
+ 634 2984
= 3092 2989
+ 51 2984
+ 793 3094
+ 51 2989
= 3095 3096
imp 3093 3097
imp 906 3098
+ 655 3002
= 3100 8
+ 51 3002
+ 802 3102
= 3103 914
imp 3101 3104
imp 906 3105
all 3106
+ 677 3016
= 3108 8
+ 51 3016
+ 812 3110
= 3111 382
imp 3109 3112
imp 919 3113
all 3114
all 3115
+ 822 704
= 3117 382
imp 821 3118
imp 919 3119
all 3120
all 3121
all 3122
spec 941 610 942
spec 3123 2975 3124
spec 3116 1 3125
spec 3107 2966 3126
spec 3099 20 3127
mp 906 3128 948
+ 609 2974
= 3130 2965
+ 633 2983
= 3132 2988
+ 51 2983
+ 864 3134
+ 55 2988
= 3135 3136
imp 3133 3137
imp 630 3138
+ 654 3001
= 3140 8
+ 51 3001
+ 872 3142
= 3143 667
imp 3141 3144
imp 630 3145
all 3146
+ 676 3015
= 3148 8
+ 51 3015
+ 881 3150
= 3151 382
imp 3149 3152
imp 672 3153
all 3154
all 3155
spec 898 2974 899
spec 3156 54 3157
spec 3147 2965 3158
spec 3139 101 3159
mp 630 3160 739
+ 54 54
= 3162 2964
+ 55 54
+ 907 3164
+ 55 2964
= 3165 3166
imp 3163 3167
imp 790 3168
= 3162 8
= 3165 667
imp 3170 3171
imp 790 3172
all 3173
= 3165 382
imp 3170 3175
imp 809 3176
all 3177
all 3178
+ 907 823
= 3180 382
imp 926 3181
imp 809 3182
all 3183
all 3184
all 3185
spec 839 54 852
spec 3186 54 3187
spec 3179 54 3188
spec 3174 2964 3189
spec 3169 116 3190
mp 790 3191 858
= 3162 0
s 629
= 3194 173
refl 3194
law 3196
subst 3195 629 54 739 3197
addS 54 1
law 3199
subst 3193 3194 2964 3198 3200
mp 3163 3192 3201
mp 3131 3161 3202
mp 3091 3129 3203
mp 3047 3089 3204
mp 2981 3045 3205
= 485 2978
= 208 2973
+ 619 2982
= 295 3209
= 467 0
+ 3209 0
= 2912 3212
imp 3211 3213
imp 3210 3214
= 298 8
= 2890 0
= 2924 11
imp 3217 3218
imp 3216 3219
all 3220
s 443
= 3222 8
+ 3222 20
= 3224 11
imp 340 3225
imp 3223 3226
all 3227
all 3228
spec 432 208 484
spec 3229 485 3230
spec 3221 2973 3231
spec 3215 2978 3232
= 295 0
+ 54 116
= 3235 0
+ 1527 991
+ 1526 990
= 3238 2972
+ 1533 1000
= 3240 2982
+ 1537 1004
= 3242 2993
imp 3241 3243
imp 906 3244
+ 1543 1014
= 3246 8
+ 1547 1018
= 3248 914
imp 3247 3249
imp 906 3250
all 3251
+ 1554 1029
= 3253 8
+ 1558 1033
= 3255 382
imp 3254 3256
imp 919 3257
all 3258
all 3259
spec 1576 990 1577
spec 3260 1 3261
spec 3252 2972 3262
spec 3245 0 3263
mp 906 3264 948
+ 1587 1064
= 3266 3050
imp 1062 3267
imp 906 3268
+ 1595 1072
= 3270 914
imp 1070 3271
imp 906 3272
all 3273
+ 1604 1081
= 3275 382
imp 1079 3276
imp 919 3277
all 3278
all 3279
+ 1612 704
= 3281 382
imp 1089 3282
imp 919 3283
all 3284
all 3285
all 3286
spec 941 985 942
spec 3287 989 3288
spec 3280 1 3289
spec 3274 616 3290
spec 3269 8 3291
mp 906 3292 948
mp 1060 3293 1185
mp 3239 3265 3294
= 3235 1690
imp 965 3296
imp 1689 3297
= 721 11
imp 1197 3299
imp 1694 3300
all 3301
spec 1703 101 1704
spec 3302 1527 3303
spec 3298 991 3304
mp 1687 3305 1762
mp 1188 3306 1870
subst 3236 3237 2973 3295 3307
spec 434 101 484
subst 3234 925 2973 3308 3309
mp 3208 3233 3310
+ 631 1
+ 620 3312
+ 436 3313
+ 619 3314
+ 51 3315
+ 3316 1527
+ 3315 1526
= 3318 2977
+ 652 1
+ 608 3320
+ 620 3321
+ 436 3322
+ 3323 1533
= 3324 2986
+ 51 3323
+ 3326 1537
= 3327 2994
imp 3325 3328
imp 906 3329
+ 673 1
+ 632 3331
+ 608 3332
+ 620 3333
+ 3334 1543
= 3335 8
+ 51 3334
+ 3337 1547
= 3338 914
imp 3336 3339
imp 906 3340
all 3341
+ 694 1
+ 653 3343
+ 632 3344
+ 608 3345
+ 3346 1554
= 3347 8
+ 51 3346
+ 3349 1558
= 3350 382
imp 3348 3351
imp 919 3352
all 3353
all 3354
* 54 695
+ 3356 1
+ 675 3357
+ 653 3358
+ 632 3359
+ 3360 101
= 3361 8
+ 51 3360
+ 3363 704
= 3364 382
imp 3362 3365
imp 919 3366
all 3367
all 3368
all 3369
spec 941 3315 942
spec 3370 1526 3371
spec 3355 1 3372
spec 3342 2977 3373
spec 3330 0 3374
mp 906 3375 948
+ 3314 985
= 3377 2976
+ 3322 996
= 3379 2985
+ 51 3322
+ 3381 1587
= 3382 3051
imp 3380 3383
imp 906 3384
+ 3333 1010
= 3386 8
+ 51 3333
+ 3388 1595
= 3389 914
imp 3387 3390
imp 906 3391
all 3392
+ 3345 1025
= 3394 8
+ 51 3345
+ 3396 1604
= 3397 382
imp 3395 3398
imp 919 3399
all 3400
all 3401
+ 3359 101
= 3403 8
+ 51 3359
+ 3405 704
= 3406 382
imp 3404 3407
imp 919 3408
all 3409
all 3410
all 3411
spec 941 3314 942
spec 3412 985 3413
spec 3402 1 3414
spec 3393 2976 3415
spec 3385 8 3416
mp 906 3417 948
+ 3313 984
= 3419 2975
+ 3321 995
= 3421 2984
+ 51 3321
+ 3423 1108
= 3424 3094
imp 3422 3425
imp 906 3426
+ 3332 1009
= 3428 8
+ 51 3332
+ 3430 1116
= 3431 914
imp 3429 3432
imp 906 3433
all 3434
+ 3344 1024
= 3436 8
+ 51 3344
+ 3438 1125
= 3439 382
imp 3437 3440
imp 919 3441
all 3442
all 3443
+ 3358 101
= 3445 8
+ 51 3358
+ 3447 704
= 3448 382
imp 3446 3449
imp 919 3450
all 3451
all 3452
all 3453
spec 941 3313 942
spec 3454 984 3455
spec 3444 1 3456
spec 3435 2975 3457
spec 3427 20 3458
mp 906 3459 948
+ 3312 609
= 3461 2974
+ 3320 633
= 3463 2983
+ 51 3320
+ 3465 1149
= 3466 3134
imp 3464 3467
imp 906 3468
+ 3331 654
= 3470 8
+ 51 3331
+ 3472 1155
= 3473 914
imp 3471 3474
imp 906 3475
all 3476
+ 3343 676
= 3478 8
+ 51 3343
+ 3480 1162
= 3481 382
imp 3479 3482
imp 919 3483
all 3484
all 3485
+ 3357 101
= 3487 8
+ 51 3357
+ 3489 704
= 3490 382
imp 3488 3491
imp 919 3492
all 3493
all 3494
all 3495
spec 941 3312 942
spec 3496 609 3497
spec 3486 1 3498
spec 3477 2974 3499
spec 3469 101 3500
mp 906 3501 948
+ 55 1
+ 3503 907
= 3504 3164
imp 790 3505
imp 630 3506
= 3504 667
imp 1401 3508
imp 630 3509
all 3510
= 3504 382
imp 1401 3512
imp 672 3513
all 3514
all 3515
+ 3503 704
= 3517 382
imp 1412 3518
imp 672 3519
all 3520
all 3521
all 3522
spec 720 1 733
spec 3523 54 3524
spec 3516 54 3525
spec 3511 54 3526
spec 3507 116 3527
mp 630 3528 739
mp 790 3529 858
mp 3462 3502 3530
mp 3420 3460 3531
mp 3378 3418 3532
mp 3319 3376 3533
= 116 3316
+ 619 3323
= 297 3536
+ 3536 0
= 467 3538
imp 1709 3539
imp 3537 3540
= 443 8
= 2890 11
imp 1709 3543
imp 3542 3544
all 3545
= 674 8
+ 674 20
= 3548 11
imp 340 3549
imp 3547 3550
all 3551
all 3552
spec 432 116 484
spec 3553 54 3554
spec 3546 3316 3555
spec 3541 1527 3556
= 0 3536
= 3536 0
+ 1 116
spec 6 116 484
+ 1 3315
+ 1 3323
= 3563 5
= 3323 0
+ 1 3314
+ 1 3322
= 3567 5
= 3322 0
+ 1 3313
+ 1 3321
= 3571 5
= 3321 0
+ 1 3312
+ 1 3320
= 3575 5
= 3320 0
+ 116 1
add0 116
law 3579
= 3320 2
spec 56 116 484
refl 3312
law 3583
subst 3581 631 116 3582 3584
subst 3577 3578 116 3580 3585
refl 3574
law 3587
subst 3576 3312 116 3586 3588
+ 0 3320
= 3321 3590
refl 3313
law 3592
subst 3591 620 1 1482 3593
subst 3573 3574 3560 3589 3594
subst 3573 3560 116 3561 3595
refl 3570
law 3597
subst 3572 3313 116 3596 3598
+ 0 3321
= 3322 3600
refl 3314
law 3602
subst 3601 436 1 1493 3603
subst 3569 3570 3560 3599 3604
subst 3569 3560 116 3561 3605
refl 3566
law 3607
subst 3568 3314 116 3606 3608
+ 0 3322
= 3323 3610
refl 3315
law 3612
subst 3611 619 1 1504 3613
subst 3565 3566 3560 3609 3614
subst 3565 3560 116 3561 3615
refl 3562
law 3617
subst 3564 3315 116 3616 3618
+ 0 3323
= 3536 3620
refl 3316
law 3622
subst 3621 51 1 1794 3623
subst 3559 3562 3560 3619 3624
subst 3559 3560 116 3561 3625
subst 3558 3316 116 3626 3623
mp 3535 3557 3627
mp 1687 3628 1762
subst 3211 3317 2978 3534 3629
mp 3207 3311 3630
subst 2971 2979 2969 3206 3631
refl 2954
law 3633
subst 2970 2954 2969 3632 3634
+ 607 2974
+ 436 3636
+ 619 3637
+ 51 3638
+ 3639 1527
+ 3638 1526
= 3641 2968
+ 631 2983
+ 620 3643
+ 436 3644
+ 3645 1533
= 3646 2991
+ 51 3645
+ 3648 1537
= 3649 2996
imp 3647 3650
imp 906 3651
+ 652 3001
+ 608 3653
+ 620 3654
+ 3655 1543
= 3656 8
+ 51 3655
+ 3658 1547
= 3659 914
imp 3657 3660
imp 906 3661
all 3662
+ 673 3015
+ 632 3664
+ 608 3665
+ 3666 1554
= 3667 8
+ 51 3666
+ 3669 1558
= 3670 382
imp 3668 3671
imp 919 3672
all 3673
all 3674
+ 3356 54
+ 694 3676
+ 653 3677
+ 632 3678
+ 3679 101
= 3680 8
+ 51 3679
+ 3682 704
= 3683 382
imp 3681 3684
imp 919 3685
all 3686
all 3687
all 3688
spec 941 3638 942
spec 3689 1526 3690
spec 3675 1 3691
spec 3663 2968 3692
spec 3652 0 3693
mp 906 3694 948
+ 3637 985
= 3696 2967
+ 3644 996
= 3698 2990
+ 51 3644
+ 3700 1587
= 3701 3053
imp 3699 3702
imp 906 3703
+ 3654 1010
= 3705 8
+ 51 3654
+ 3707 1595
= 3708 914
imp 3706 3709
imp 906 3710
all 3711
+ 3665 1025
= 3713 8
+ 51 3665
+ 3715 1604
= 3716 382
imp 3714 3717
imp 919 3718
all 3719
all 3720
+ 3678 101
= 3722 8
+ 51 3678
+ 3724 704
= 3725 382
imp 3723 3726
imp 919 3727
all 3728
all 3729
all 3730
spec 941 3637 942
spec 3731 985 3732
spec 3721 1 3733
spec 3712 2967 3734
spec 3704 8 3735
mp 906 3736 948
+ 3636 984
= 3738 2966
+ 3643 995
= 3740 2989
+ 51 3643
+ 3742 1108
= 3743 3096
imp 3741 3744
imp 906 3745
+ 3653 1009
= 3747 8
+ 51 3653
+ 3749 1116
= 3750 914
imp 3748 3751
imp 906 3752
all 3753
+ 3664 1024
= 3755 8
+ 51 3664
+ 3757 1125
= 3758 382
imp 3756 3759
imp 919 3760
all 3761
all 3762
+ 3677 101
= 3764 8
+ 51 3677
+ 3766 704
= 3767 382
imp 3765 3768
imp 919 3769
all 3770
all 3771
all 3772
spec 941 3636 942
spec 3773 984 3774
spec 3763 1 3775
spec 3754 2966 3776
spec 3746 20 3777
mp 906 3778 948
+ 2974 609
= 3780 2965
+ 2983 633
= 3782 2988
+ 55 2983
+ 3784 1149
= 3785 3136
imp 3783 3786
imp 630 3787
+ 3001 654
= 3789 8
+ 55 3001
+ 3791 1155
= 3792 667
imp 3790 3793
imp 630 3794
all 3795
+ 3015 676
= 3797 8
+ 55 3015
+ 3799 1162
= 3800 382
imp 3798 3801
imp 672 3802
all 3803
all 3804
+ 3676 101
= 3806 8
+ 55 3676
+ 3808 704
= 3809 382
imp 3807 3810
imp 672 3811
all 3812
all 3813
all 3814
spec 720 2974 733
spec 3815 609 3816
spec 3805 54 3817
spec 3796 2965 3818
spec 3788 101 3819
mp 630 3820 739
+ 3164 907
= 3822 3166
imp 3163 3823
imp 630 3824
= 3822 667
imp 3170 3826
imp 630 3827
all 3828
= 3822 382
imp 3170 3830
imp 672 3831
all 3832
all 3833
+ 3164 704
= 3835 382
imp 926 3836
imp 672 3837
all 3838
all 3839
all 3840
spec 720 54 733
spec 3841 54 3842
spec 3834 54 3843
spec 3829 2964 3844
spec 3825 116 3845
mp 630 3846 739
mp 3163 3847 3201
mp 3781 3821 3848
mp 3739 3779 3849
mp 3697 3737 3850
mp 3642 3695 3851
= 2955 3639
+ 619 3645
= 2905 3854
+ 3854 0
= 2962 3856
imp 1709 3857
imp 3855 3858
= 2922 8
+ 2922 54
= 3861 11
imp 1709 3862
imp 3860 3863
all 3864
= 2941 8
+ 2941 20
= 3867 11
imp 340 3868
imp 3866 3869
all 3870
all 3871
spec 432 2955 484
spec 3872 54 3873
spec 3865 3639 3874
spec 3859 1527 3875
= 2905 0
+ 54 446
+ 54 2904
= 3879 0
+ 607 3312
+ 436 3881
+ 619 3882
+ 51 3883
+ 1527 3884
+ 1526 3883
= 3886 3638
+ 631 3320
+ 620 3888
+ 436 3889
+ 1533 3890
= 3891 3645
+ 51 3890
+ 1537 3893
= 3894 3648
imp 3892 3895
imp 906 3896
+ 652 3331
+ 608 3898
+ 620 3899
+ 1543 3900
= 3901 8
+ 51 3900
+ 1547 3903
= 3904 914
imp 3902 3905
imp 906 3906
all 3907
+ 673 3343
+ 632 3909
+ 608 3910
+ 1554 3911
= 3912 8
+ 51 3911
+ 1558 3914
= 3915 382
imp 3913 3916
imp 919 3917
all 3918
all 3919
spec 1576 3883 1577
spec 3920 1 3921
spec 3908 3638 3922
spec 3897 0 3923
mp 906 3924 948
+ 985 3882
= 3926 3637
+ 996 3889
= 3928 3644
+ 51 3889
+ 1587 3930
= 3931 3700
imp 3929 3932
imp 906 3933
+ 1010 3899
= 3935 8
+ 51 3899
+ 1595 3937
= 3938 914
imp 3936 3939
imp 906 3940
all 3941
+ 1025 3910
= 3943 8
+ 51 3910
+ 1604 3945
= 3946 382
imp 3944 3947
imp 919 3948
all 3949
all 3950
spec 3287 3882 3288
spec 3951 1 3952
spec 3942 3637 3953
spec 3934 8 3954
mp 906 3955 948
+ 984 3881
= 3957 3636
+ 995 3888
= 3959 3643
+ 51 3888
+ 1108 3961
= 3962 3742
imp 3960 3963
imp 906 3964
+ 1009 3898
= 3966 8
+ 51 3898
+ 1116 3968
= 3969 914
imp 3967 3970
imp 906 3971
all 3972
+ 1024 3909
= 3974 8
+ 51 3909
+ 1125 3976
= 3977 382
imp 3975 3978
imp 919 3979
all 3980
all 3981
spec 1142 3881 1143
spec 3982 1 3983
spec 3973 3636 3984
spec 3965 20 3985
mp 906 3986 948
+ 609 3312
= 3988 2974
+ 633 3320
= 3990 2983
+ 55 3320
+ 1149 3992
= 3993 3784
imp 3991 3994
imp 790 3995
+ 654 3331
= 3997 8
+ 55 3331
+ 1155 3999
= 4000 667
imp 3998 4001
imp 790 4002
all 4003
+ 676 3343
= 4005 8
+ 55 3343
+ 1162 4007
= 4008 382
imp 4006 4009
imp 809 4010
all 4011
all 4012
spec 1177 3312 1178
spec 4013 54 4014
spec 4004 2974 4015
spec 3996 101 4016
mp 790 4017 858
+ 907 3503
= 4019 3164
imp 630 4020
imp 790 4021
= 4019 667
imp 913 4023
imp 790 4024
all 4025
= 4019 382
imp 913 4027
imp 809 4028
all 4029
all 4030
spec 3186 1 3187
spec 4031 54 4032
spec 4026 54 4033
spec 4022 116 4034
mp 790 4035 858
mp 630 4036 739
mp 3989 4018 4037
mp 3958 3987 4038
mp 3927 3956 4039
mp 3887 3925 4040
= 446 3884
= 2904 0
= 3879 1690
imp 4043 4044
imp 1689 4045
= 444 0
+ 54 444
= 4048 11
imp 4047 4049
imp 1694 4050
all 4051
spec 1703 446 1704
spec 4052 1527 4053
spec 4046 3884 4054
mp 1687 4055 1762
+ 3316 991
+ 3315 990
= 4058 3883
+ 3323 1000
= 4060 3890
+ 3326 1004
= 4062 3893
imp 4061 4063
imp 906 4064
+ 3334 1014
= 4066 8
+ 3337 1018
= 4068 914
imp 4067 4069
imp 906 4070
all 4071
+ 3346 1029
= 4073 8
+ 3349 1033
= 4075 382
imp 4074 4076
imp 919 4077
all 4078
all 4079
spec 3370 990 3371
spec 4080 1 4081
spec 4072 3883 4082
spec 4065 0 4083
mp 906 4084 948
+ 3314 989
= 4086 3882
+ 3322 999
= 4088 3889
+ 3381 1064
= 4090 3930
imp 4089 4091
imp 906 4092
+ 3333 1013
= 4094 8
+ 3388 1072
= 4096 914
imp 4095 4097
imp 906 4098
all 4099
+ 3345 1028
= 4101 8
+ 3396 1081
= 4103 382
imp 4102 4104
imp 919 4105
all 4106
all 4107
spec 3412 989 3413
spec 4108 1 4109
spec 4100 3882 4110
spec 4093 8 4111
mp 906 4112 948
+ 3313 988
= 4114 3881
+ 3321 998
= 4116 3888
+ 3423 1109
= 4118 3961
imp 4117 4119
imp 906 4120
+ 3332 1012
= 4122 8
+ 3430 1117
= 4124 914
imp 4123 4125
imp 906 4126
all 4127
+ 3344 1027
= 4129 8
+ 3438 1126
= 4131 382
imp 4130 4132
imp 919 4133
all 4134
all 4135
spec 3454 988 3455
spec 4136 1 4137
spec 4128 3881 4138
spec 4121 20 4139
mp 906 4140 948
+ 3312 621
= 4142 3312
+ 3320 637
= 4144 3320
+ 3465 1150
= 4146 3992
imp 4145 4147
imp 790 4148
+ 3331 658
= 4150 8
+ 3472 1156
= 4152 667
imp 4151 4153
imp 790 4154
all 4155
+ 3343 680
= 4157 8
+ 3480 1163
= 4159 382
imp 4158 4160
imp 809 4161
all 4162
all 4163
+ 3489 823
= 4165 382
imp 3488 4166
imp 809 4167
all 4168
all 4169
all 4170
spec 839 3312 852
spec 4171 621 4172
spec 4164 54 4173
spec 4156 3312 4174
spec 4149 101 4175
mp 790 4176 858
+ 3503 908
= 4178 3503
imp 906 4179
imp 630 4180
= 4178 667
imp 2384 4182
imp 630 4183
all 4184
= 4178 382
imp 2384 4186
imp 672 4187
all 4188
all 4189
spec 3523 1 3524
spec 4190 54 4191
spec 4185 1 4192
spec 4181 116 4193
mp 630 4194 739
mp 906 4195 948
mp 4143 4177 4196
mp 4115 4141 4197
mp 4087 4113 4198
mp 4059 4085 4199
= 2904 3538
imp 965 4201
imp 3537 4202
= 444 11
imp 1197 4204
imp 3542 4205
all 4206
spec 3553 101 3554
spec 4207 3316 4208
spec 4203 991 4209
mp 3535 4210 3627
mp 1188 4211 1870
subst 4043 4057 3884 4200 4212
mp 4042 4056 4213
subst 3880 3885 3639 4041 4214
spec 434 446 484
subst 3877 3878 3639 4215 4216
mp 3853 3876 4217
mp 1687 4218 1762
subst 2963 3640 2969 3852 4219
subst 2963 2969 2954 3635 4220
mp 2960 2961 4221
intro 4222
mp 2921 2958 4223
= 296 297
imp 4225 83
all 4226
imp 4227 83
+ 298 0
= 4229 443
imp 4230 83
all 4231
imp 4232 83
+ 443 8
= 2929 4234
imp 4235 83
all 4236
imp 4237 83
imp 2895 4238
imp 4233 4239
+ 3222 0
= 4241 674
imp 4242 83
all 4243
imp 4244 83
+ 3224 0
+ 674 8
= 4246 4247
imp 4248 83
all 4249
imp 4250 83
imp 97 4251
imp 4245 4252
all 4253
s 674
+ 4255 0
= 4256 101
imp 4257 83
all 4258
imp 4259 83
+ 4255 20
+ 4261 0
= 4262 124
imp 4263 83
all 4264
imp 4265 83
imp 97 4266
imp 4260 4267
all 4268
all 4269
spec 133 208 484
spec 4270 116 4271
spec 4254 485 4272
spec 4240 101 4273
mp 4228 4274 484
mp 2888 4275 484
mp 2917 4224 4276
mp 2910 2911 4277
intro 4278
mp 2889 2903 4279
mp 471 484 4280
mp 402 2883 4281
intro 4282
imp 519 83
imp 506 4284
mp 519 484 484
intro 4286
intro 4287
mp 4285 484 4288
intro 4289
dne 4290
mp 519 4283 4291
intro 4292
mp 506 484 484
intro 4294
intro 4295
mp 4285 484 4296
intro 4297
dne 4298
mp 506 4293 4299
intro 4300
imp 505 83
imp 487 4302
mp 505 484 484
intro 4304
intro 4305
mp 4303 484 4306
intro 4307
dne 4308
mp 505 4301 4309
intro 4310
mp 487 484 484
intro 4312
intro 4313
mp 4303 484 4314
intro 4315
dne 4316
mp 487 4311 4317
intro 4318
mp 483 484 4319
imp 184 83
spec 293 0 484
spec 292 8 4322
+ 446 8
+ 4324 20
s 4325
+ 4326 0
= 4327 4325
imp 4328 83
all 4329
imp 4330 83
+ 2853 8
spec 161 4332 484
+ 20 295
+ 4334 101
+ 4335 8
+ 4336 0
= 4337 4325
imp 4338 83
all 4339
imp 4340 83
= 4327 4336
imp 4342 83
all 4343
imp 4344 83
+ 2904 20
+ 4346 101
s 4347
+ 4348 0
+ 101 298
+ 4350 116
+ 4351 20
= 4349 4352
imp 4353 83
all 4354
imp 4355 83
+ 4352 0
= 4357 8
imp 4358 83
all 4359
imp 4360 83
= 4349 8
imp 4362 83
all 4363
imp 4364 83
imp 4361 4365
imp 4356 4366
+ 444 101
+ 4368 116
s 4369
+ 4370 0
= 4371 20
imp 4372 83
all 4373
imp 4374 83
= 4371 8
imp 4376 83
all 4377
imp 4378 83
imp 97 4379
imp 4375 4380
all 4381
+ 8 208
+ 4383 20
+ 4384 0
s 4332
spec 114 4386 484
spec 4382 4385 4387
spec 4367 4332 4388
+ 4386 1
= 4390 4385
spec 4343 1 484
+ 4326 1
= 4393 0
= 0 4336
= 4336 0
+ 51 612
+ 4397 1216
+ 51 643
+ 4399 1225
= 4400 648
imp 1934 4401
imp 790 4402
+ 51 1941
+ 4404 1235
= 4405 667
imp 1943 4406
imp 790 4407
all 4408
+ 51 1952
+ 4410 1246
= 4411 382
imp 1954 4412
imp 809 4413
all 4414
all 4415
+ 51 1964
+ 4417 823
= 4418 382
imp 1966 4419
imp 809 4420
all 4421
all 4422
all 4423
spec 839 612 852
spec 4424 1215 4425
spec 4416 54 4426
spec 4409 612 4427
spec 4403 0 4428
mp 790 4429 858
mp 1932 4430 2054
= 4384 4397
+ 619 643
= 4335 4433
+ 4433 0
= 4336 4435
imp 93 4436
imp 4434 4437
= 4351 8
= 4352 11
imp 340 4440
imp 4439 4441
all 4442
+ 116 3222
+ 4444 297
= 4445 8
+ 4445 20
= 4447 11
imp 340 4448
imp 4446 4449
all 4450
all 4451
spec 432 4384 484
spec 4452 0 4453
spec 4443 4397 4454
spec 4438 1216 4455
= 4335 0
+ 51 617
+ 4458 625
+ 51 636
+ 4460 646
= 4461 4399
imp 644 4462
imp 906 4463
+ 51 657
+ 4465 665
= 4466 914
imp 663 4467
imp 906 4468
all 4469
+ 51 679
+ 4471 687
= 4472 382
imp 685 4473
imp 919 4474
all 4475
all 4476
+ 51 700
+ 4478 704
= 4479 382
imp 702 4480
imp 919 4481
all 4482
all 4483
all 4484
spec 941 617 942
spec 4485 624 4486
spec 4477 1 4487
spec 4470 612 4488
spec 4464 0 4489
mp 906 4490 948
mp 628 4491 953
= 4383 4458
+ 619 636
= 4334 4494
+ 4494 0
= 4335 4496
imp 959 4497
imp 4495 4498
= 4350 8
= 4351 11
imp 965 4501
imp 4500 4502
all 4503
= 4444 8
+ 4444 20
= 4506 11
imp 340 4507
imp 4505 4508
all 4509
all 4510
spec 432 4383 484
spec 4511 20 4512
spec 4504 4458 4513
spec 4499 625 4514
= 4334 0
+ 1529 2973
+ 1528 2972
= 4518 617
+ 1534 2982
= 4520 636
+ 1538 2993
= 4522 4460
imp 4521 4523
imp 906 4524
+ 1544 3000
= 4526 8
+ 1548 3007
= 4528 914
imp 4527 4529
imp 906 4530
all 4531
+ 1555 3014
= 4533 8
+ 1559 3021
= 4535 382
imp 4534 4536
imp 919 4537
all 4538
all 4539
+ 652 1256
+ 4541 101
= 4542 8
+ 51 4541
+ 4544 704
= 4545 382
imp 4543 4546
imp 919 4547
all 4548
all 4549
all 4550
spec 941 1528 942
spec 4551 2972 4552
spec 4540 1 4553
spec 4532 617 4554
spec 4525 0 4555
mp 906 4556 948
+ 1214 616
= 4558 616
+ 1221 635
= 4560 635
+ 1588 3050
= 4562 745
imp 4561 4563
imp 630 4564
+ 1231 656
= 4566 8
+ 1596 3059
= 4568 667
imp 4567 4569
imp 630 4570
all 4571
+ 1242 678
= 4573 8
+ 1605 3068
= 4575 382
imp 4574 4576
imp 672 4577
all 4578
all 4579
+ 55 1256
+ 4581 704
= 4582 382
imp 1301 4583
imp 672 4584
all 4585
all 4586
all 4587
spec 720 1214 733
spec 4588 616 4589
spec 4580 54 4590
spec 4572 616 4591
spec 4565 8 4592
mp 630 4593 739
+ 622 610
= 4595 610
+ 638 634
= 4597 634
+ 1320 793
= 4599 793
imp 4598 4600
imp 906 4601
+ 659 655
= 4603 8
+ 1327 802
= 4605 914
imp 4604 4606
imp 906 4607
all 4608
+ 681 677
= 4610 8
+ 1335 812
= 4612 382
imp 4611 4613
imp 919 4614
all 4615
all 4616
spec 1351 610 1352
spec 4617 1 4618
spec 4609 610 4619
spec 4602 20 4620
mp 906 4621 948
+ 865 864
= 4623 864
imp 1361 4624
imp 790 4625
+ 873 872
= 4627 667
imp 1367 4628
imp 790 4629
all 4630
+ 882 881
= 4632 382
imp 1374 4633
imp 809 4634
all 4635
all 4636
spec 2373 609 2374
spec 4637 54 4638
spec 4631 609 4639
spec 4626 101 4640
mp 790 4641 858
mp 1359 4642 1426
mp 4596 4622 4643
mp 4559 4594 4644
mp 4519 4557 4645
= 20 1764
+ 1764 0
= 4334 4648
imp 3234 4649
imp 4647 4650
= 298 0
= 4350 11
imp 4652 4653
imp 339 4654
all 4655
all 2663
spec 432 8 484
spec 4657 208 4658
spec 4656 1529 4659
spec 4651 2973 4660
mp 1686 4661 1800
mp 3208 4662 3310
subst 4516 4517 4458 4646 4663
mp 4493 4515 4664
mp 955 4665 1923
subst 4457 4459 4397 4492 4666
mp 4432 4456 4667
mp 1432 4668 1521
subst 4396 4398 613 4431 4669
refl 4385
law 4671
subst 4395 4385 613 4670 4672
= 4386 613
= 4326 2058
= 4393 2061
imp 2060 4676
imp 4675 4677
= 4348 8
+ 4348 1
= 4680 11
imp 2060 4681
imp 4679 4682
all 4683
= 4370 8
+ 4370 20
= 4686 11
imp 340 4687
imp 4685 4688
all 4689
all 4690
spec 432 4386 484
spec 4691 1 4692
spec 4684 613 4693
spec 4678 1929 4694
= 4326 0
+ 54 4332
+ 54 4325
= 4698 0
= 4332 2088
= 4325 0
= 4698 1690
imp 4701 4702
imp 1689 4703
= 4347 0
+ 54 4347
= 4706 11
imp 4705 4707
imp 1694 4708
all 4709
spec 1703 4332 1704
spec 4710 1527 4711
spec 4704 2088 4712
mp 1687 4713 1762
+ 619 2086
+ 55 4715
+ 4716 1529
+ 4715 1528
= 4718 2087
+ 436 2092
+ 4720 1534
= 4721 2093
+ 55 4720
+ 4723 1538
= 4724 2096
imp 4722 4725
imp 630 4726
+ 620 2101
+ 4728 1544
= 4729 8
+ 55 4728
+ 4731 1548
= 4732 667
imp 4730 4733
imp 630 4734
all 4735
+ 608 2111
+ 4737 1555
= 4738 8
+ 55 4737
+ 4740 1559
= 4741 382
imp 4739 4742
imp 672 4743
all 4744
all 4745
+ 694 1254
+ 673 4747
+ 632 4748
+ 4749 101
= 4750 8
+ 55 4749
+ 4752 704
= 4753 382
imp 4751 4754
imp 672 4755
all 4756
all 4757
all 4758
spec 720 4715 733
spec 4759 1528 4760
spec 4746 54 4761
spec 4736 2087 4762
spec 4727 0 4763
mp 630 4764 739
+ 2086 1214
= 4766 2086
+ 2092 1221
= 4768 2092
+ 51 2092
+ 4770 1588
= 4771 2139
imp 4769 4772
imp 790 4773
+ 2101 1231
= 4775 8
+ 51 2101
+ 4777 1596
= 4778 667
imp 4776 4779
imp 790 4780
all 4781
+ 2111 1242
= 4783 8
+ 51 2111
+ 4785 1605
= 4786 382
imp 4784 4787
imp 809 4788
all 4789
all 4790
+ 4748 101
= 4792 8
+ 51 4748
+ 4794 823
= 4795 382
imp 4793 4796
imp 809 4797
all 4798
all 4799
all 4800
spec 839 2086 852
spec 4801 1214 4802
spec 4791 54 4803
spec 4782 2086 4804
spec 4774 8 4805
mp 790 4806 858
+ 988 622
= 4808 988
+ 998 638
= 4810 998
+ 2166 1320
= 4812 2166
imp 4811 4813
imp 630 4814
+ 1012 659
= 4816 8
+ 2171 1327
= 4818 667
imp 4817 4819
imp 630 4820
all 4821
+ 1027 681
= 4823 8
+ 2177 1335
= 4825 382
imp 4824 4826
imp 672 4827
all 4828
all 4829
+ 4747 101
= 4831 8
+ 55 4747
+ 4833 704
= 4834 382
imp 4832 4835
imp 672 4836
all 4837
all 4838
all 4839
spec 720 988 733
spec 4840 622 4841
spec 4830 54 4842
spec 4822 988 4843
spec 4815 20 4844
mp 630 4845 739
+ 1150 865
= 4847 1150
imp 2347 4848
imp 630 4849
+ 1156 873
= 4851 667
imp 2353 4852
imp 630 4853
all 4854
+ 1163 882
= 4856 382
imp 2360 4857
imp 672 4858
all 4859
all 4860
+ 55 1254
+ 4862 704
= 4863 382
imp 1382 4864
imp 672 4865
all 4866
all 4867
all 4868
spec 720 621 733
spec 4869 621 4870
spec 4861 54 4871
spec 4855 621 4872
spec 4850 101 4873
mp 630 4874 739
mp 2345 4875 2399
mp 4809 4846 4876
mp 4767 4807 4877
mp 4719 4765 4878
= 2853 4716
+ 605 4720
= 4324 4881
+ 4881 0
= 4325 4883
imp 340 4884
imp 4882 4885
= 4346 8
= 4347 11
imp 959 4888
imp 4887 4889
all 4890
= 4368 8
+ 4368 20
= 4893 11
imp 340 4894
imp 4892 4895
all 4896
all 4897
spec 432 2853 484
spec 4898 8 4899
spec 4891 4716 4900
spec 4886 1529 4901
= 4324 0
+ 51 4715
+ 4904 1216
+ 4715 1215
= 4906 4715
+ 4720 1222
= 4908 4720
+ 51 4720
+ 4910 1225
= 4911 4723
imp 4909 4912
imp 790 4913
+ 4728 1232
= 4915 8
+ 51 4728
+ 4917 1235
= 4918 667
imp 4916 4919
imp 790 4920
all 4921
+ 4737 1243
= 4923 8
+ 51 4737
+ 4925 1246
= 4926 382
imp 4924 4927
imp 809 4928
all 4929
all 4930
+ 51 4749
+ 4932 823
= 4933 382
imp 4751 4934
imp 809 4935
all 4936
all 4937
all 4938
spec 839 4715 852
spec 4939 1215 4940
spec 4931 54 4941
spec 4922 4715 4942
spec 4914 0 4943
mp 790 4944 858
+ 4770 1278
= 4946 4770
imp 4769 4947
imp 906 4948
+ 4777 1285
= 4950 914
imp 4776 4951
imp 906 4952
all 4953
+ 4785 1293
= 4955 382
imp 4784 4956
imp 919 4957
all 4958
all 4959
+ 4794 704
= 4961 382
imp 4793 4962
imp 919 4963
all 4964
all 4965
all 4966
spec 941 2086 942
spec 4967 1214 4968
spec 4960 1 4969
spec 4954 2086 4970
spec 4949 8 4971
mp 906 4972 948
mp 4767 4973 4877
mp 4907 4945 4974
= 426 4904
+ 619 4720
= 446 4977
+ 4977 0
= 4324 4979
imp 93 4980
imp 4978 4981
= 2904 8
= 4346 11
imp 340 4984
imp 4983 4985
all 4986
= 444 8
+ 444 20
= 4989 11
imp 340 4990
imp 4988 4991
all 4992
all 4993
spec 432 426 484
spec 4994 0 4995
spec 4987 4904 4996
spec 4982 1216 4997
= 446 0
+ 991 625
+ 990 624
= 5001 4715
+ 1000 640
= 5003 4720
+ 1004 646
= 5005 4910
imp 5004 5006
imp 906 5007
+ 1014 661
= 5009 8
+ 1018 665
= 5011 914
imp 5010 5012
imp 906 5013
all 5014
+ 1029 683
= 5016 8
+ 1033 687
= 5018 382
imp 5017 5019
imp 919 5020
all 5021
all 5022
+ 653 4747
+ 632 5024
+ 5025 101
= 5026 8
+ 51 5025
+ 5028 704
= 5029 382
imp 5027 5030
imp 919 5031
all 5032
all 5033
all 5034
spec 941 990 942
spec 5035 624 5036
spec 5023 1 5037
spec 5015 4715 5038
spec 5008 0 5039
mp 906 5040 948
+ 989 623
= 5042 2086
+ 999 639
= 5044 2092
+ 1064 746
= 5046 4770
imp 5045 5047
imp 906 5048
+ 1013 660
= 5050 8
+ 1072 755
= 5052 914
imp 5051 5053
imp 906 5054
all 5055
+ 1028 682
= 5057 8
+ 1081 764
= 5059 382
imp 5058 5060
imp 919 5061
all 5062
all 5063
+ 5024 101
= 5065 8
+ 51 5024
+ 5067 704
= 5068 382
imp 5066 5069
imp 919 5070
all 5071
all 5072
all 5073
spec 941 989 942
spec 5074 623 5075
spec 5064 1 5076
spec 5056 2086 5077
spec 5049 8 5078
mp 906 5079 948
+ 1109 794
= 5081 2166
imp 4811 5082
imp 790 5083
+ 1117 803
= 5085 667
imp 4817 5086
imp 790 5087
all 5088
+ 1126 813
= 5090 382
imp 4824 5091
imp 809 5092
all 5093
all 5094
+ 51 4747
+ 5096 823
= 5097 382
imp 4832 5098
imp 809 5099
all 5100
all 5101
all 5102
spec 839 988 852
spec 5103 622 5104
spec 5095 54 5105
spec 5089 988 5106
spec 5084 20 5107
mp 790 5108 858
mp 4809 5109 4876
mp 5043 5080 5110
mp 5002 5041 5111
= 116 1808
+ 1808 0
= 446 5114
imp 959 5115
imp 5113 5116
= 2904 11
imp 965 5118
imp 2664 5119
all 5120
+ 443 20
= 5122 11
imp 340 5123
imp 3542 5124
all 5125
all 5126
spec 432 101 484
spec 5127 20 5128
spec 5121 991 5129
spec 5117 625 5130
mp 1188 5131 1870
mp 955 5132 1923
subst 4999 5000 4904 5112 5133
mp 4976 4998 5134
mp 1432 5135 1521
subst 4903 4905 4716 4975 5136
mp 4880 4902 5137
mp 1686 5138 1800
subst 4701 4717 2088 4879 5139
mp 4700 4714 5140
subst 4699 2089 613 2199 5141
spec 434 4332 484
subst 4696 4697 613 5142 5143
mp 4674 4695 5144
mp 2056 5145 2720
subst 4394 1930 613 2055 5146
subst 4394 613 4385 4673 5147
mp 4391 4392 5148
intro 5149
mp 4345 4389 5150
+ 4335 0
= 5152 4324
imp 5153 83
all 5154
imp 5155 83
+ 4351 0
= 5157 4346
imp 5158 83
all 5159
imp 5160 83
+ 4346 8
= 4357 5162
imp 5163 83
all 5164
imp 5165 83
imp 97 5166
imp 5161 5167
+ 4445 0
= 5169 4368
imp 5170 83
all 5171
imp 5172 83
+ 4447 0
+ 4368 8
= 5174 5175
imp 5176 83
all 5177
imp 5178 83
imp 97 5179
imp 5173 5180
all 5181
+ 297 4255
+ 5183 443
+ 5184 0
= 5185 101
imp 5186 83
all 5187
imp 5188 83
+ 5184 20
+ 5190 0
= 5191 124
imp 5192 83
all 5193
imp 5194 83
imp 97 5195
imp 5189 5196
all 5197
all 5198
spec 133 4384 484
spec 5199 2853 5200
spec 5182 0 5201
spec 5168 8 5202
+ 4334 0
= 5204 446
imp 5205 83
all 5206
imp 5207 83
+ 4350 0
= 5209 2904
imp 5210 83
all 5211
imp 5212 83
+ 2904 8
= 5157 5214
imp 5215 83
all 5216
imp 5217 83
imp 528 5218
imp 5213 5219
+ 4444 0
= 5221 444
imp 5222 83
all 5223
imp 5224 83
+ 4506 0
+ 444 8
= 5226 5227
imp 5228 83
all 5229
imp 5230 83
imp 97 5231
imp 5225 5232
all 5233
+ 5183 0
= 5235 101
imp 5236 83
all 5237
imp 5238 83
+ 5183 20
+ 5240 0
= 5241 124
imp 5242 83
all 5243
imp 5244 83
imp 97 5245
imp 5239 5246
all 5247
all 5248
spec 133 4383 484
spec 5249 426 5250
spec 5234 20 5251
spec 5220 0 5252
= 4229 8
imp 5254 83
all 5255
imp 5256 83
= 5209 2854
imp 5258 83
all 5259
imp 5260 83
imp 5257 5261
imp 2852 5262
= 117 443
imp 5264 83
all 5265
imp 5266 83
= 123 4234
imp 5268 83
all 5269
imp 5270 83
imp 97 5271
imp 5267 5272
all 5273
= 2793 101
imp 5275 83
all 5276
imp 5277 83
+ 2665 0
= 5279 124
imp 5280 83
all 5281
imp 5282 83
imp 97 5283
imp 5278 5284
all 5285
all 5286
spec 133 8 484
spec 5287 101 5288
spec 5274 208 5289
spec 5263 20 5290
mp 466 5291 484
mp 481 5292 484
mp 5208 5253 5293
imp 959 528
spec 99 20 484
spec 5295 0 5296
= 0 8
refl 0
law 5299
subst 5298 0 20 484 5300
mp 340 5297 5301
mp 110 5294 5302
mp 5156 5203 5303
mp 184 5304 484
mp 4341 5151 5305
mp 4331 4333 5306
intro 5307
mp 4321 4323 5308
intro 5309
= 2884 101
imp 5311 83
all 5312
imp 5313 83
imp 5314 83
spec 2901 20 2902
s 577
+ 5317 0
= 5318 577
imp 5319 83
all 5320
imp 5321 83
spec 161 122 484
+ 208 467
+ 5324 0
= 5325 577
imp 5326 83
all 5327
imp 5328 83
= 5318 5324
imp 5330 83
all 5331
imp 5332 83
+ 443 116
s 5334
+ 5335 0
+ 295 2890
= 5336 5337
imp 5338 83
all 5339
imp 5340 83
+ 5337 0
= 5342 8
imp 5343 83
all 5344
imp 5345 83
= 5336 8
imp 5347 83
all 5348
imp 5349 83
imp 5346 5350
imp 5341 5351
+ 674 297
s 5353
+ 5354 0
= 5355 20
imp 5356 83
all 5357
imp 5358 83
= 5355 8
imp 5360 83
all 5361
imp 5362 83
imp 97 5363
imp 5359 5364
all 5365
+ 148 485
s 122
spec 114 5368 484
spec 5366 5367 5369
spec 5352 122 5370
+ 5368 54
= 5372 5367
spec 5331 54 484
+ 5317 54
= 5375 0
+ 620 2965
+ 606 5377
+ 619 5378
+ 51 5379
= 0 5324
= 5324 0
+ 606 984
+ 619 5383
+ 51 5384
+ 5385 2978
+ 5384 2977
= 5387 5379
+ 607 995
+ 436 5389
+ 5390 2986
+ 608 2988
+ 607 5392
+ 436 5393
= 5391 5394
+ 51 5390
+ 5396 2994
+ 51 5394
= 5397 5398
imp 5395 5399
imp 906 5400
+ 631 1009
+ 620 5402
+ 5403 3004
= 5404 8
+ 51 5403
+ 5406 3008
= 5407 914
imp 5405 5408
imp 906 5409
all 5410
+ 652 1024
+ 608 5412
+ 5413 3018
= 5414 8
+ 51 5413
+ 5416 3022
= 5417 382
imp 5415 5418
imp 919 5419
all 5420
all 5421
+ 673 1040
+ 632 5423
+ 5424 101
= 5425 8
+ 51 5424
+ 5427 704
= 5428 382
imp 5426 5429
imp 919 5430
all 5431
all 5432
all 5433
spec 941 5384 942
spec 5434 2977 5435
spec 5422 1 5436
spec 5411 5379 5437
spec 5401 0 5438
mp 906 5439 948
+ 5383 2976
= 5441 5378
+ 5389 2985
= 5443 5393
+ 51 5389
+ 5445 3051
+ 51 5393
= 5446 5447
imp 5444 5448
imp 906 5449
+ 5402 3003
= 5451 8
+ 51 5402
+ 5453 3060
= 5454 914
imp 5452 5455
imp 906 5456
all 5457
+ 5412 3017
= 5459 8
+ 51 5412
+ 5461 3069
= 5462 382
imp 5460 5463
imp 919 5464
all 5465
all 5466
+ 5423 101
= 5468 8
+ 51 5423
+ 5470 704
= 5471 382
imp 5469 5472
imp 919 5473
all 5474
all 5475
all 5476
spec 941 5383 942
spec 5477 2976 5478
spec 5467 1 5479
spec 5458 5378 5480
spec 5450 8 5481
mp 906 5482 948
+ 984 2975
= 5484 5377
+ 995 2984
= 5486 5392
+ 55 995
+ 5488 3094
+ 55 5392
= 5489 5490
imp 5487 5491
imp 630 5492
+ 1009 3002
= 5494 8
+ 55 1009
+ 5496 3102
= 5497 667
imp 5495 5498
imp 630 5499
all 5500
+ 1024 3016
= 5502 8
+ 55 1024
+ 5504 3110
= 5505 382
imp 5503 5506
imp 672 5507
all 5508
all 5509
+ 55 1040
+ 5511 704
= 5512 382
imp 1134 5513
imp 672 5514
all 5515
all 5516
all 5517
spec 720 984 733
spec 5518 2975 5519
spec 5510 54 5520
spec 5501 5377 5521
spec 5493 20 5522
mp 630 5523 739
+ 1149 3134
+ 51 2988
= 5525 5526
imp 3133 5527
imp 906 5528
+ 1155 3142
= 5530 914
imp 3141 5531
imp 906 5532
all 5533
+ 1162 3150
= 5535 382
imp 3149 5536
imp 919 5537
all 5538
all 5539
spec 1675 2974 1676
spec 5540 1 5541
spec 5534 2965 5542
spec 5529 101 5543
mp 906 5544 948
mp 3131 5545 3202
mp 5485 5524 5546
mp 5442 5483 5547
mp 5388 5440 5548
= 148 5385
+ 619 5390
= 208 5551
+ 5551 0
= 5324 5553
imp 3211 5554
imp 5552 5555
= 295 8
= 5337 11
imp 3217 5558
imp 5557 5559
all 5560
+ 298 20
= 5562 11
imp 340 5563
imp 3216 5564
all 5565
all 5566
spec 432 148 484
spec 5567 485 5568
spec 5561 5385 5569
spec 5556 2978 5570
= 925 0
+ 1527 625
+ 1526 624
= 5574 5384
+ 1533 640
= 5576 5390
+ 1537 646
= 5578 5396
imp 5577 5579
imp 906 5580
+ 1543 661
= 5582 8
+ 1547 665
= 5584 914
imp 5583 5585
imp 906 5586
all 5587
+ 1554 683
= 5589 8
+ 1558 687
= 5591 382
imp 5590 5592
imp 919 5593
all 5594
all 5595
spec 1576 624 1577
spec 5596 1 5597
spec 5588 5384 5598
spec 5581 0 5599
mp 906 5600 948
+ 985 623
= 5602 5383
+ 996 639
= 5604 5389
+ 1587 746
= 5606 5445
imp 5605 5607
imp 906 5608
+ 1010 660
= 5610 8
+ 1595 755
= 5612 914
imp 5611 5613
imp 906 5614
all 5615
+ 1025 682
= 5617 8
+ 1604 764
= 5619 382
imp 5618 5620
imp 919 5621
all 5622
all 5623
spec 3287 623 3288
spec 5624 1 5625
spec 5616 5383 5626
spec 5609 8 5627
mp 906 5628 948
+ 1108 794
= 5630 5488
imp 1629 5631
imp 790 5632
+ 1116 803
= 5634 667
imp 1635 5635
imp 790 5636
all 5637
+ 1125 813
= 5639 382
imp 1642 5640
imp 809 5641
all 5642
all 5643
spec 2190 622 2191
spec 5644 54 5645
spec 5638 984 5646
spec 5633 20 5647
mp 790 5648 858
mp 1627 5649 1682
mp 5603 5629 5650
mp 5575 5601 5651
= 925 1690
imp 959 5653
imp 1689 5654
= 3235 11
imp 965 5656
imp 1694 5657
all 5658
spec 1703 20 1704
spec 5659 1527 5660
spec 5655 625 5661
mp 1687 5662 1762
mp 955 5663 1923
subst 5572 5573 5385 5652 5664
spec 434 20 484
subst 1440 1524 5385 5665 5666
mp 5550 5571 5667
mp 3207 5668 3630
subst 5382 5386 5380 5549 5669
refl 5367
law 5671
subst 5381 5367 5380 5670 5672
+ 606 2975
+ 619 5674
+ 51 5675
+ 5676 1527
+ 5675 1526
= 5678 5379
+ 607 2984
+ 436 5680
+ 5681 1533
= 5682 5394
+ 51 5681
+ 5684 1537
= 5685 5398
imp 5683 5686
imp 906 5687
+ 631 3002
+ 620 5689
+ 5690 1543
= 5691 8
+ 51 5690
+ 5693 1547
= 5694 914
imp 5692 5695
imp 906 5696
all 5697
+ 652 3016
+ 608 5699
+ 5700 1554
= 5701 8
+ 51 5700
+ 5703 1558
= 5704 382
imp 5702 5705
imp 919 5706
all 5707
all 5708
+ 675 3676
+ 673 5710
+ 632 5711
+ 5712 101
= 5713 8
+ 51 5712
+ 5715 704
= 5716 382
imp 5714 5717
imp 919 5718
all 5719
all 5720
all 5721
spec 941 5675 942
spec 5722 1526 5723
spec 5709 1 5724
spec 5698 5379 5725
spec 5688 0 5726
mp 906 5727 948
+ 5674 985
= 5729 5378
+ 5680 996
= 5731 5393
+ 51 5680
+ 5733 1587
= 5734 5447
imp 5732 5735
imp 906 5736
+ 5689 1010
= 5738 8
+ 51 5689
+ 5740 1595
= 5741 914
imp 5739 5742
imp 906 5743
all 5744
+ 5699 1025
= 5746 8
+ 51 5699
+ 5748 1604
= 5749 382
imp 5747 5750
imp 919 5751
all 5752
all 5753
+ 5711 101
= 5755 8
+ 51 5711
+ 5757 704
= 5758 382
imp 5756 5759
imp 919 5760
all 5761
all 5762
all 5763
spec 941 5674 942
spec 5764 985 5765
spec 5754 1 5766
spec 5745 5378 5767
spec 5737 8 5768
mp 906 5769 948
+ 2975 984
= 5771 5377
+ 2984 995
= 5773 5392
+ 55 2984
+ 5775 1108
= 5776 5490
imp 5774 5777
imp 630 5778
+ 3002 1009
= 5780 8
+ 55 3002
+ 5782 1116
= 5783 667
imp 5781 5784
imp 630 5785
all 5786
+ 3016 1024
= 5788 8
+ 55 3016
+ 5790 1125
= 5791 382
imp 5789 5792
imp 672 5793
all 5794
all 5795
+ 5710 101
= 5797 8
+ 55 5710
+ 5799 704
= 5800 382
imp 5798 5801
imp 672 5802
all 5803
all 5804
all 5805
spec 720 2975 733
spec 5806 984 5807
spec 5796 54 5808
spec 5787 5377 5809
spec 5779 20 5810
mp 630 5811 739
+ 3134 1149
= 5813 5526
imp 3783 5814
imp 906 5815
+ 3142 1155
= 5817 914
imp 3790 5818
imp 906 5819
all 5820
+ 3150 1162
= 5822 382
imp 3798 5823
imp 919 5824
all 5825
all 5826
+ 51 3676
+ 5828 704
= 5829 382
imp 3807 5830
imp 919 5831
all 5832
all 5833
all 5834
spec 941 2974 942
spec 5835 609 5836
spec 5827 1 5837
spec 5821 2965 5838
spec 5816 101 5839
mp 906 5840 948
mp 3781 5841 3848
mp 5772 5812 5842
mp 5730 5770 5843
mp 5679 5728 5844
= 5368 5676
+ 619 5681
= 5317 5847
+ 5847 0
= 5375 5849
imp 1709 5850
imp 5848 5851
= 5335 8
+ 5335 54
= 5854 11
imp 1709 5855
imp 5853 5856
all 5857
= 5354 8
+ 5354 20
= 5860 11
imp 340 5861
imp 5859 5862
all 5863
all 5864
spec 432 5368 484
spec 5865 54 5866
spec 5858 5676 5867
spec 5852 1527 5868
= 5317 0
+ 54 122
+ 54 577
= 5872 0
+ 606 3313
+ 619 5874
+ 51 5875
+ 1527 5876
+ 1526 5875
= 5878 5675
+ 607 3321
+ 436 5880
+ 1533 5881
= 5882 5681
+ 51 5881
+ 1537 5884
= 5885 5684
imp 5883 5886
imp 906 5887
+ 631 3332
+ 620 5889
+ 1543 5890
= 5891 8
+ 51 5890
+ 1547 5893
= 5894 914
imp 5892 5895
imp 906 5896
all 5897
+ 652 3344
+ 608 5899
+ 1554 5900
= 5901 8
+ 51 5900
+ 1558 5903
= 5904 382
imp 5902 5905
imp 919 5906
all 5907
all 5908
spec 1576 5875 1577
spec 5909 1 5910
spec 5898 5675 5911
spec 5888 0 5912
mp 906 5913 948
+ 985 5874
= 5915 5674
+ 996 5880
= 5917 5680
+ 51 5880
+ 1587 5919
= 5920 5733
imp 5918 5921
imp 906 5922
+ 1010 5889
= 5924 8
+ 51 5889
+ 1595 5926
= 5927 914
imp 5925 5928
imp 906 5929
all 5930
+ 1025 5899
= 5932 8
+ 51 5899
+ 1604 5934
= 5935 382
imp 5933 5936
imp 919 5937
all 5938
all 5939
spec 3287 5874 3288
spec 5940 1 5941
spec 5931 5674 5942
spec 5923 8 5943
mp 906 5944 948
+ 984 3313
= 5946 2975
+ 995 3321
= 5948 2984
+ 55 3321
+ 1108 5950
= 5951 5775
imp 5949 5952
imp 790 5953
+ 1009 3332
= 5955 8
+ 55 3332
+ 1116 5957
= 5958 667
imp 5956 5959
imp 790 5960
all 5961
+ 1024 3344
= 5963 8
+ 55 3344
+ 1125 5965
= 5966 382
imp 5964 5967
imp 809 5968
all 5969
all 5970
spec 2190 3313 2191
spec 5971 54 5972
spec 5962 2975 5973
spec 5954 20 5974
mp 790 5975 858
+ 1149 3465
= 5977 3134
imp 3991 5978
imp 906 5979
+ 1155 3472
= 5981 914
imp 3998 5982
imp 906 5983
all 5984
+ 1162 3480
= 5986 382
imp 4006 5987
imp 919 5988
all 5989
all 5990
spec 1675 3312 1676
spec 5991 1 5992
spec 5985 2974 5993
spec 5980 101 5994
mp 906 5995 948
mp 3989 5996 4037
mp 5947 5976 5997
mp 5916 5945 5998
mp 5879 5914 5999
= 122 5876
= 577 0
= 5872 1690
imp 6002 6003
imp 1689 6004
= 5334 0
+ 54 5334
= 6007 11
imp 6006 6008
imp 1694 6009
all 6010
spec 1703 122 1704
spec 6011 1527 6012
spec 6005 5876 6013
mp 1687 6014 1762
+ 3316 625
+ 3315 624
= 6017 5875
+ 3323 640
= 6019 5881
+ 3326 646
= 6021 5884
imp 6020 6022
imp 906 6023
+ 3334 661
= 6025 8
+ 3337 665
= 6027 914
imp 6026 6028
imp 906 6029
all 6030
+ 3346 683
= 6032 8
+ 3349 687
= 6034 382
imp 6033 6035
imp 919 6036
all 6037
all 6038
spec 3370 624 3371
spec 6039 1 6040
spec 6031 5875 6041
spec 6024 0 6042
mp 906 6043 948
+ 3314 623
= 6045 5874
+ 3322 639
= 6047 5880
+ 3381 746
= 6049 5919
imp 6048 6050
imp 906 6051
+ 3333 660
= 6053 8
+ 3388 755
= 6055 914
imp 6054 6056
imp 906 6057
all 6058
+ 3345 682
= 6060 8
+ 3396 764
= 6062 382
imp 6061 6063
imp 919 6064
all 6065
all 6066
spec 3412 623 3413
spec 6067 1 6068
spec 6059 5874 6069
spec 6052 8 6070
mp 906 6071 948
+ 3313 622
= 6073 3313
+ 3321 638
= 6075 3321
+ 3423 794
= 6077 5950
imp 6076 6078
imp 790 6079
+ 3332 659
= 6081 8
+ 3430 803
= 6083 667
imp 6082 6084
imp 790 6085
all 6086
+ 3344 681
= 6088 8
+ 3438 813
= 6090 382
imp 6089 6091
imp 809 6092
all 6093
all 6094
+ 3447 823
= 6096 382
imp 3446 6097
imp 809 6098
all 6099
all 6100
all 6101
spec 839 3313 852
spec 6102 622 6103
spec 6095 54 6104
spec 6087 3313 6105
spec 6080 20 6106
mp 790 6107 858
+ 3465 865
= 6109 3465
imp 4145 6110
imp 906 6111
+ 3472 873
= 6113 914
imp 4151 6114
imp 906 6115
all 6116
+ 3480 882
= 6118 382
imp 4158 6119
imp 919 6120
all 6121
all 6122
spec 3496 621 3497
spec 6123 1 6124
spec 6117 3312 6125
spec 6112 101 6126
mp 906 6127 948
mp 4143 6128 4196
mp 6074 6108 6129
mp 6046 6072 6130
mp 6018 6044 6131
= 577 3538
imp 959 6133
imp 3537 6134
= 5334 11
imp 965 6136
imp 3542 6137
all 6138
spec 3553 20 3554
spec 6139 3316 6140
spec 6135 625 6141
mp 3535 6142 3627
mp 955 6143 1923
subst 6002 6016 5876 6132 6144
mp 6001 6015 6145
subst 5873 5877 5676 6000 6146
spec 434 122 484
subst 5870 5871 5676 6147 6148
mp 5846 5869 6149
mp 1687 6150 1762
subst 5376 5677 5380 5845 6151
subst 5376 5380 5367 5673 6152
mp 5373 5374 6153
intro 6154
mp 5333 5371 6155
= 296 443
imp 6157 83
all 6158
imp 6159 83
= 5342 4234
imp 6161 83
all 6162
imp 6163 83
imp 2895 6164
imp 6160 6165
= 4229 674
imp 6167 83
all 6168
imp 6169 83
+ 5562 0
= 6171 4247
imp 6172 83
all 6173
imp 6174 83
imp 97 6175
imp 6170 6176
all 6177
= 4241 101
imp 6179 83
all 6180
imp 6181 83
= 4246 124
imp 6183 83
all 6184
imp 6185 83
imp 97 6186
imp 6182 6187
all 6188
all 6189
spec 133 148 484
spec 6190 116 6191
spec 6178 485 6192
spec 6166 20 6193
mp 322 6194 484
mp 5314 6195 484
mp 5329 6156 6196
mp 5322 5323 6197
intro 6198
mp 5315 5316 6199
mp 476 484 6200
mp 380 5310 6201
intro 6202
mp 402 6203 4281
intro 6204
mp 519 6205 4291
intro 6206
mp 506 6207 4299
intro 6208
mp 505 6209 4309
intro 6210
mp 487 6211 4317
intro 6212
mp 482 4320 6213
intro 6214
intro 6215
= 20 20
imp 486 6217
+ 496 101
= 6219 101
imp 6220 83
all 6221
imp 6222 83
imp 6223 83
imp 476 6224
imp 6225 83
imp 491 6226
imp 6227 83
imp 6218 6228
imp 6229 83
imp 4285 83
= 467 1
imp 6232 402
= 196 2890
imp 6234 83
all 6235
imp 6236 83
= 149 2890
imp 6238 83
all 6239
imp 6240 83
* 2890 0
+ 6242 20
= 6243 116
imp 6244 83
all 6245
imp 6246 83
imp 6247 83
imp 6241 6248
imp 6249 83
imp 6237 6250
imp 6251 83
imp 6233 6252
imp 6253 83
imp 6232 352
+ 6242 8
= 6256 116
imp 6257 83
all 6258
imp 6259 83
imp 6260 83
imp 2900 6261
imp 6262 83
imp 6237 6263
imp 6264 83
imp 6255 6265
imp 6266 83
imp 6267 93
imp 6254 6268
= 2890 1
= 8 116
imp 6270 6271
+ 674 54
= 196 6273
imp 6274 83
all 6275
imp 6276 83
= 149 6273
imp 6278 83
all 6279
imp 6280 83
* 6273 0
+ 6282 20
= 6283 297
imp 6284 83
all 6285
imp 6286 83
imp 6287 83
imp 6281 6288
imp 6289 83
imp 6277 6290
imp 6291 83
imp 6272 6292
imp 6293 83
= 0 116
imp 6270 6295
= 10 6273
imp 6297 83
all 6298
imp 6299 83
+ 6282 8
= 6301 297
imp 6302 83
all 6303
imp 6304 83
imp 6305 83
imp 6300 6306
imp 6307 83
imp 6277 6308
imp 6309 83
imp 6296 6310
imp 6311 83
imp 6312 93
imp 6294 6313
all 6314
= 8 297
imp 245 6316
= 408 443
imp 6318 83
all 6319
imp 6320 83
imp 6321 83
imp 407 6322
imp 6323 83
imp 251 6324
imp 6325 83
imp 6317 6326
imp 6327 83
= 0 297
imp 245 6329
= 355 443
imp 6331 83
all 6332
imp 6333 83
imp 6334 83
imp 230 6335
imp 6336 83
imp 251 6337
imp 6338 83
imp 6330 6339
imp 6340 83
imp 6341 93
imp 6328 6342
all 6343
all 6344
spec 424 20 484
spec 6345 485 6346
spec 6315 0 6347
spec 6269 20 6348
mp 6231 6349 484
refl 20
law 6351
intro 6352
mp 6218 484 6353
mp 476 484 484
* 485 1
+ 6356 20
= 6357 20
spec 6221 1 484
* 467 1
+ 6360 101
= 6361 0
+ 0 101
= 6361 6363
= 6360 0
* 3235 1
mul0 3235
law 6367
* 0 1
= 6360 6369
+ 0 297
= 2793 6371
spec 18 116 484
spec 6372 54 6373
refl 6356
law 6375
subst 6370 485 3235 6374 6376
subst 6365 6366 1 6368 6377
refl 6357
law 6379
subst 6364 6356 1 6378 6380
subst 6362 1877 20 1878 6381
mp 6358 6359 6382
intro 6383
mp 6223 6355 6384
intro 6385
intro 6386
mp 6227 6354 6387
intro 6388
mp 6230 6350 6389
intro 6390
mp 477 6216 6391
intro 6392
= 101 101
imp 486 6394
+ 496 116
= 6396 116
imp 6397 83
all 6398
imp 6399 83
imp 6400 83
imp 471 6401
imp 6402 83
imp 491 6403
imp 6404 83
imp 6395 6405
imp 6406 83
imp 4303 83
= 20 116
imp 6232 6409
= 318 2890
imp 6411 83
all 6412
imp 6413 83
+ 6242 101
= 6415 297
imp 6416 83
all 6417
imp 6418 83
imp 6419 83
imp 6414 6420
imp 6421 83
imp 6237 6422
imp 6423 83
imp 6410 6424
imp 6425 83
imp 6232 6295
= 6256 297
imp 6428 83
all 6429
imp 6430 83
imp 6431 83
imp 2900 6432
imp 6433 83
imp 6237 6434
imp 6435 83
imp 6427 6436
imp 6437 83
imp 6438 340
imp 6426 6439
imp 6270 6316
= 6283 443
imp 6442 83
all 6443
imp 6444 83
imp 6445 83
imp 6281 6446
imp 6447 83
imp 6277 6448
imp 6449 83
imp 6441 6450
imp 6451 83
imp 6270 6329
= 6301 443
imp 6454 83
all 6455
imp 6456 83
imp 6457 83
imp 6300 6458
imp 6459 83
imp 6277 6460
imp 6461 83
imp 6453 6462
imp 6463 83
imp 6464 93
imp 6452 6465
all 6466
= 8 443
imp 245 6468
= 408 674
imp 6470 83
all 6471
imp 6472 83
imp 6473 83
imp 407 6474
imp 6475 83
imp 251 6476
imp 6477 83
imp 6469 6478
imp 6479 83
= 0 443
imp 245 6481
= 355 674
imp 6483 83
all 6484
imp 6485 83
imp 6486 83
imp 230 6487
imp 6488 83
imp 251 6489
imp 6490 83
imp 6482 6491
imp 6492 83
imp 6493 93
imp 6480 6494
all 6495
all 6496
spec 424 101 484
spec 6497 485 6498
spec 6467 8 6499
spec 6440 101 6500
mp 6408 6501 484
refl 101
law 6503
intro 6504
mp 6395 484 6505
mp 471 484 484
+ 6356 101
= 6508 101
spec 6398 1 484
+ 6360 116
= 6511 0
+ 0 116
= 6511 6513
refl 6508
law 6515
subst 6514 6356 1 6378 6516
subst 6512 1411 101 1811 6517
mp 6509 6510 6518
intro 6519
mp 6400 6507 6520
intro 6521
intro 6522
mp 6404 6506 6523
intro 6524
mp 6407 6502 6525
intro 6526
mp 472 6393 6527
intro 6528
= 11 116
imp 6530 83
all 6531
imp 6532 83
imp 6267 6533
imp 246 6295
= 382 297
imp 6536 83
all 6537
imp 6538 83
imp 6539 83
imp 291 6540
imp 6541 83
imp 278 6542
imp 6543 83
imp 6535 6544
imp 6545 83
= 11 297
imp 6547 83
all 6548
imp 6549 83
imp 6546 6550
all 6551
spec 400 20 484
spec 6552 485 6553
spec 6534 0 6554
mp 6231 6555 484
mp 397 6529 6556
intro 6557
imp 6438 6550
imp 246 6329
= 382 443
imp 6561 83
all 6562
imp 6563 83
imp 6564 83
imp 291 6565
imp 6566 83
imp 278 6567
imp 6568 83
imp 6560 6569
imp 6570 83
= 11 443
imp 6572 83
all 6573
imp 6574 83
imp 6571 6575
all 6576
spec 400 101 484
spec 6577 485 6578
spec 6559 8 6579
mp 6408 6580 484
mp 466 6558 6581
intro 6582
intro 6583
intro 6584
intro 6585
gen 6586
gen 6587
gen 6588
gen 6589
gen 6590
intro 6591
* 674 8
+ 6593 297
* 443 8
+ 6595 116
+ 6594 6596
= 6597 0
* 444 0
+ 6599 446
* 2940 8
+ 6601 2904
= 6602 0
+ 70 446
+ 137 2904
+ 137 0
= 6605 6606
refl 6604
law 6608
subst 6607 446 8 484 6609
+ 64 2904
= 6602 6611
refl 6600
law 6613
subst 6612 444 20 484 6614
subst 6603 6604 382 6610 6615
* 0 297
* 0 443
+ 101 116
+ 6618 6619
+ 6617 6620
= 0 6602
+ 6617 6618
+ 6623 6619
* 8 443
* 8 674
+ 6625 6626
+ 6627 0
+ 6626 0
+ 6625 6629
= 6628 6630
* 20 674
+ 6632 8
+ 6633 0
+ 6632 11
= 6634 6635
all 6636
spec 26 6617 484
spec 6637 6618 6638
spec 6631 6619 6639
+ 6623 446
+ 6627 2904
= 6642 6628
spec 6372 101 6373
refl 6641
law 6645
subst 6643 446 6619 6644 6646
+ 0 2904
= 6602 6648
= 6601 0
+ 297 443
* 6651 0
+ 443 674
* 6653 8
= 6654 0
+ 450 448
+ 6595 6593
= 6657 0
+ 6617 448
+ 6625 6593
+ 6625 0
= 6660 6661
* 674 0
* 0 674
= 6663 6664
spec 66 443 484
spec 6665 0 6666
refl 6659
law 6668
subst 6662 448 6618 6667 6669
+ 0 6593
= 6657 6671
= 448 6618
spec 66 297 484
spec 6673 0 6674
refl 6656
law 6676
subst 6672 450 6617 6675 6677
subst 6658 6659 6623 6670 6678
* 6653 0
+ 448 6663
= 6680 6681
* 4247 0
+ 6663 59
= 6683 6684
all 6685
spec 80 297 484
spec 6686 443 6687
spec 6682 0 6688
subst 6655 6656 6623 6679 6689
= 6601 64
+ 674 0
+ 0 674
= 6692 6693
spec 18 443 484
spec 6694 297 6695
refl 6599
law 6697
subst 6691 444 6651 6696 6698
subst 6650 6652 6623 6690 6699
subst 6649 6599 6623 6700 6614
subst 6603 6641 6624 6647 6701
subst 6603 6624 6621 6640 6702
subst 6622 6600 6621 6703 6614
+ 6618 116
+ 6617 101
+ 6705 6706
+ 6626 297
+ 6625 116
+ 6708 6709
= 6710 0
+ 6617 6619
+ 6618 6712
+ 6626 6661
= 6714 6630
* 20 695
+ 6716 11
+ 6716 0
+ 8 6718
= 6717 6719
all 6720
spec 37 6618 484
spec 6721 6617 6722
spec 6715 6619 6723
+ 116 6706
+ 6618 6725
+ 297 6709
+ 6626 6727
= 6728 6629
= 6727 0
+ 6617 446
+ 6625 2904
= 6732 6661
refl 6731
law 6734
subst 6733 446 6619 6644 6735
+ 297 6661
+ 6625 2793
= 6737 6738
+ 443 11
+ 443 0
+ 8 6741
= 6740 6742
all 6743
spec 37 116 484
spec 6744 6617 6745
spec 6739 101 6746
subst 6730 6731 6712 6736 6747
refl 6726
law 6749
subst 6729 6725 6712 6748 6750
+ 6708 0
+ 6626 2793
= 6752 6753
+ 6716 8
+ 6755 0
= 6756 6717
all 6757
spec 26 6618 484
spec 6758 116 6759
spec 6754 6706 6760
subst 6711 6726 6713 6751 6761
subst 6711 6713 6621 6724 6762
+ 6705 451
+ 6708 6596
= 6765 6752
= 6596 6513
refl 451
law 6768
subst 6767 450 6617 6675 6769
refl 6764
law 6771
subst 6766 451 6706 6770 6772
+ 0 6596
= 6597 6774
= 6594 6371
refl 449
law 6777
subst 6776 448 6618 6667 6778
refl 452
law 6780
subst 6775 449 6705 6779 6781
subst 6598 6764 6707 6773 6782
subst 6598 6707 6621 6763 6783
subst 6598 6621 6600 6704 6784
subst 6598 6600 382 6616 6785
intro 6786
intro 6787
gen 6788
gen 6789
gen 6790
gen 6791
gen 6792
gen 6793
gen 6794
mp 462 6592 6795
intro 6796
+ 620 8
= 0 6798
= 6798 0
spec 6 0 484
= 6798 16
refl 437
law 6803
subst 6802 436 1 1493 6804
subst 6800 5 0 6801 6805
subst 6799 437 0 6806 6804
subst 340 0 437 6807 484
intro 6808
gen 6809
gen 6810
gen 6811
mp 442 6797 6812
intro 6813
= 9 0
+ 0 54
spec 18 0 484
spec 17 54 6817
+ 8 54
= 0 6819
= 6819 0
s 2
s 1773
= 6823 173
refl 6822
law 6825
subst 6824 2 0 1452 6826
addS 0 1
law 6828
subst 6821 6822 173 6827 6829
refl 6816
law 6831
subst 6820 6816 173 6830 6832
subst 6815 6816 196 6818 6833
gen 6834
mp 435 6814 6835
intro 6836
+ 8 20
+ 20 101
= 6839 28
refl 6838
law 6841
subst 6840 20 0 484 6842
= 446 6363
refl 426
law 6845
subst 6844 101 8 484 6846
subst 4999 6838 11 6843 6847
intro 6848
intro 6849
gen 6850
gen 6851
gen 6852
gen 6853
mp 433 6837 6854
intro 6855
imp 245 83
= 318 116
imp 6858 83
all 6859
imp 6860 83
imp 6861 410
imp 6862 83
= 149 116
imp 6864 83
all 6865
imp 6866 83
* 116 0
+ 6868 20
= 6869 297
imp 6870 83
all 6871
imp 6872 83
imp 6873 83
imp 6867 6874
imp 6875 83
= 101 20
imp 322 6871
imp 6878 83
imp 6877 83
imp 93 6880
+ 333 101
= 6882 297
imp 6883 83
imp 4228 6884
imp 6885 83
* 297 20
+ 6887 116
= 6888 443
imp 6889 83
imp 4233 6890
imp 6891 83
= 10 443
imp 6893 83
all 6894
imp 6895 83
* 297 8
+ 6897 0
= 6898 443
imp 6899 83
imp 6896 6900
imp 6901 83
imp 965 83
imp 40 6903
imp 6904 83
imp 6902 6905
imp 6892 6906
* 443 101
+ 6908 297
= 6909 674
imp 6910 83
imp 4245 6911
imp 6912 83
= 10 674
imp 6914 83
all 6915
imp 6916 83
+ 6595 0
= 6918 674
imp 6919 83
imp 6917 6920
imp 6921 83
imp 1197 83
imp 339 6923
imp 6924 83
imp 6922 6925
imp 6913 6926
all 6927
= 318 695
imp 6929 83
all 6930
imp 6931 83
* 674 116
+ 6933 20
= 6934 695
imp 6935 83
imp 6932 6936
imp 6937 83
= 10 695
imp 6939 83
all 6940
imp 6941 83
+ 6593 0
= 6943 695
imp 6944 83
imp 6942 6945
imp 6946 83
imp 2659 341
imp 6948 83
imp 6947 6949
imp 6938 6950
all 6951
all 6952
v n9
= 318 6954
imp 6955 83
all 6956
imp 6957 83
* 695 101
+ 6959 20
= 6960 6954
imp 6961 83
imp 6958 6962
imp 6963 83
= 10 6954
imp 6965 83
all 6966
imp 6967 83
* 695 8
+ 6969 0
= 6970 6954
imp 6971 83
imp 6968 6972
imp 6973 83
imp 6974 343
imp 6964 6975
all 6976
all 6977
all 6978
v n10
= 324 6980
imp 6981 83
imp 322 6982
imp 6983 83
= 334 6980
imp 6985 83
imp 332 6986
imp 6987 83
imp 6988 343
imp 6984 6989
all 6990
all 6991
all 6992
all 6993
spec 350 297 484
spec 6994 116 6995
spec 6979 8 6996
spec 6953 101 6997
spec 6928 0 6998
spec 6907 20 6999
mp 6886 7000 484
mp 6879 7001 484
mp 6877 484 484
intro 7003
intro 7004
mp 6881 7002 7005
intro 7006
dne 7007
intro 7008
mp 322 484 484
mp 6870 7010 484
intro 7011
mp 6879 7009 7012
mp 6877 484 7013
intro 7014
gen 7015
mp 6872 484 7016
intro 7017
dne 7018
intro 7019
mp 6873 484 484
intro 7021
intro 7022
mp 6875 484 7023
intro 7024
dne 7025
mp 6873 7020 7026
intro 7027
mp 6867 484 484
intro 7029
intro 7030
mp 6875 484 7031
intro 7032
dne 7033
mp 6867 7028 7034
intro 7035
= 196 116
imp 7037 83
all 7038
imp 7039 83
= 101 1
imp 7041 6271
imp 7040 6876
imp 7043 83
imp 7042 7044
mp 7043 484 484
intro 7046
intro 7047
mp 7045 484 7048
intro 7049
dne 7050
= 1 101
imp 7052 83
= 5 116
imp 7054 83
all 7055
imp 7056 83
imp 2060 83
imp 7058 200
imp 91 7059
spec 190 1 484
spec 7060 101 7061
spec 91 101 484
mp 7057 7062 7063
subst 171 1 101 484 2715
mp 7041 484 7065
intro 7066
mp 7053 7064 7067
mp 7040 7051 7068
mp 6876 7036 7069
intro 7070
mp 6861 484 484
mp 409 7072 484
intro 7073
mp 6863 7071 7074
mp 40 484 7075
intro 7076
gen 7077
mp 411 484 7078
intro 7079
dne 7080
intro 7081
mp 412 484 484
intro 7083
intro 7084
mp 414 484 7085
intro 7086
dne 7087
mp 412 7082 7088
intro 7089
mp 407 484 484
intro 7091
intro 7092
mp 414 484 7093
intro 7094
dne 7095
mp 407 7090 7096
intro 7097
mp 416 484 484
intro 7099
intro 7100
mp 418 484 7101
intro 7102
dne 7103
= 1 20
imp 7105 83
= 5 101
imp 7107 83
all 7108
imp 7109 83
spec 7060 20 7061
spec 91 20 484
mp 7110 7111 7112
subst 171 1 20 484 2715
mp 245 484 7114
intro 7115
mp 7106 7113 7116
mp 251 7104 7117
mp 415 7098 7118
mp 93 484 7119
intro 7120
mp 353 484 484
intro 7122
intro 7123
mp 365 484 7124
intro 7125
dne 7126
mp 245 7127 484
subst 5298 0 101 7128 5300
mp 403 484 484
intro 7130
intro 7131
mp 418 484 7132
intro 7133
dne 7134
mp 245 7135 484
subst 340 101 0 7129 7136
mp 93 484 7137
intro 7138
mp 6857 7121 7139
intro 7140
dne 7141
intro 7142
intro 7143
gen 7144
gen 7145
gen 7146
gen 7147
mp 425 6856 7148
intro 7149
imp 245 171
= 6606 116
imp 7152 83
imp 255 7153
imp 7154 83
imp 7155 83
all 7156
imp 7157 83
imp 251 7158
imp 7159 83
imp 7151 7160
imp 7161 83
imp 7162 83
all 7163
= 231 297
imp 7165 83
imp 230 7166
imp 7167 83
imp 7168 83
all 7169
imp 7170 83
imp 278 7171
imp 7172 83
imp 274 7173
imp 7174 83
imp 7175 83
all 7176
imp 7177 83
spec 286 20 484
spec 7178 8 7179
+ 8 70
= 7181 101
spec 464 70 484
+ 20 137
= 7184 0
imp 7041 246
= 136 297
imp 7187 83
imp 332 7188
imp 7189 83
imp 7190 83
all 7191
imp 7192 83
imp 7040 7193
imp 7194 83
imp 7186 7195
imp 7196 83
imp 7041 6295
+ 6868 8
= 7199 297
imp 7200 83
all 7201
imp 7202 83
imp 7203 83
imp 255 7204
imp 7205 83
imp 7040 7206
imp 7207 83
imp 7198 7208
imp 7209 83
imp 7210 7152
imp 7197 7211
= 116 1
imp 7213 246
= 196 297
imp 7215 83
all 7216
imp 7217 83
+ 6887 0
= 7219 443
imp 7220 83
imp 6896 7221
imp 7222 83
imp 7223 83
all 7224
imp 7225 83
imp 7218 7226
imp 7227 83
imp 7214 7228
imp 7229 83
imp 7213 6329
+ 450 8
= 7232 443
imp 7233 83
all 7234
imp 7235 83
imp 7236 83
imp 332 7237
imp 7238 83
imp 7218 7239
imp 7240 83
imp 7231 7241
imp 7242 83
imp 7243 335
imp 7230 7244
all 7245
= 257 674
imp 7247 83
imp 255 7248
imp 7249 83
imp 7250 83
all 7251
imp 7252 83
imp 251 7253
imp 7254 83
imp 247 7255
imp 7256 83
= 231 443
imp 6493 7258
imp 7257 7259
all 7260
all 7261
spec 378 101 484
spec 7262 20 7263
spec 7246 0 7264
spec 7212 8 7265
mp 7162 7266 484
mp 419 7267 484
* 0 20
+ 7269 8
+ 137 20
= 0 7271
= 7271 45
* 0 101
= 354 7274
spec 66 20 484
spec 7275 0 7276
refl 382
law 7278
subst 7273 70 7269 7277 7279
subst 7272 382 7270 7280 7279
+ 8 7269
= 28 45
spec 18 8 484
spec 7283 7269 7284
= 7184 28
refl 7181
law 7287
subst 7286 70 7269 7277 7288
subst 7185 7282 7270 7285 7289
subst 7185 7270 382 7281 7290
subst 7185 382 101 7268 7291
mp 7182 7183 7292
intro 7293
mp 466 484 7294
intro 7295
gen 7296
mp 7164 7180 7297
intro 7298
dne 7299
intro 7300
gen 7301
gen 7302
gen 7303
mp 401 7150 7304
intro 7305
imp 7041 245
+ 323 0
= 7308 297
imp 7309 83
imp 332 7310
imp 7311 83
imp 7312 83
all 7313
imp 7314 83
imp 7040 7315
imp 7316 83
imp 7307 7317
imp 7318 83
imp 7210 261
imp 7319 7320
imp 7040 7321
imp 7243 338
imp 7230 7323
imp 7218 7324
all 7325
imp 7258 83
imp 230 7327
imp 7328 83
imp 6493 7329
imp 7257 7330
imp 251 7331
all 7332
all 7333
spec 372 101 484
spec 7334 20 7335
spec 7326 8 7336
spec 7322 0 7337
mp 251 7338 7117
mp 268 7339 484
mp 366 7340 484
mp 232 484 484
intro 7342
intro 7343
mp 234 7341 7344
intro 7345
dne 7346
mp 232 484 7347
intro 7348
+ 256 8
= 7350 0
= 7350 16
= 256 0
= 256 7269
refl 69
law 7355
subst 7354 20 1 484 7356
subst 7353 619 1 1504 7357
refl 231
law 7359
subst 7352 69 1 7358 7360
subst 7351 5 0 6801 7361
subst 7351 0 101 7128 7362
mp 232 484 7363
intro 7364
mp 6857 7349 7365
intro 7366
dne 7367
intro 7368
intro 7369
gen 7370
gen 7371
gen 7372
gen 7373
mp 379 7306 7374
intro 7375
mp 265 484 484
intro 7377
intro 7378
mp 267 484 7379
intro 7380
dne 7381
mp 251 7382 484
= 7350 116
imp 7384 83
imp 6867 7385
imp 7386 83
* 297 116
+ 7388 0
= 7389 443
imp 7390 83
imp 6896 7391
imp 7392 83
= 8 20
imp 7394 83
imp 959 7395
= 149 297
imp 7397 83
all 7398
imp 7399 83
+ 323 8
= 7401 297
imp 7402 83
imp 7400 7403
imp 7404 83
= 318 443
imp 7406 83
all 7407
imp 7408 83
+ 7388 20
= 7410 443
imp 7411 83
imp 7409 7412
imp 7413 83
imp 6902 6949
imp 7414 7415
= 296 674
imp 7417 83
all 7418
imp 7419 83
* 443 297
+ 7421 101
= 7422 674
imp 7423 83
imp 7420 7424
imp 7425 83
imp 959 83
imp 2664 7427
imp 7428 83
imp 6922 7429
imp 7426 7430
all 7431
* 674 443
+ 7433 20
= 7434 695
imp 7435 83
imp 6932 7436
imp 7437 83
imp 3542 341
imp 7439 83
imp 6947 7440
imp 7438 7441
all 7442
all 7443
spec 6979 101 6996
spec 7444 8 7445
spec 7432 0 7446
spec 7416 20 7447
mp 7405 7448 484
mp 6879 7449 484
mp 7394 484 484
intro 7451
intro 7452
mp 7396 7450 7453
intro 7454
dne 7455
subst 7393 8 20 7456 484
intro 7457
mp 6879 7458 7012
mp 328 484 7459
intro 7460
gen 7461
mp 6872 484 7462
intro 7463
dne 7464
intro 7465
mp 6873 7466 7026
intro 7467
mp 6867 7468 7034
intro 7469
mp 7040 7051 484
mp 6876 7470 7471
intro 7472
mp 258 484 484
intro 7474
intro 7475
mp 260 484 7476
intro 7477
dne 7478
mp 258 7473 7479
intro 7480
mp 255 484 484
intro 7482
intro 7483
mp 260 484 7484
intro 7485
dne 7486
mp 255 7481 7487
intro 7488
mp 261 7489 484
mp 7387 484 7490
intro 7491
gen 7492
mp 263 7383 7493
intro 7494
dne 7495
intro 7496
intro 7497
intro 7498
gen 7499
gen 7500
gen 7501
gen 7502
mp 373 7376 7503
intro 7504
= 297 173
imp 7506 83
all 7507
spec 201 116 484
= 196 208
imp 7510 83
all 7511
imp 7512 83
= 196 295
imp 7514 83
all 7515
imp 7516 83
= 296 8
imp 7518 83
all 7519
imp 7520 83
imp 7521 200
imp 7517 7522
imp 97 200
imp 278 7524
all 7525
spec 114 54 484
spec 7526 148 7527
spec 7523 116 7528
imp 91 206
spec 155 1 484
spec 7530 20 7531
mp 7110 7532 7112
mp 7513 7529 7533
intro 7010
intro 7535
mp 327 484 7536
intro 7537
dne 7538
mp 322 7534 7539
mp 7218 7509 7540
= 116 20
imp 339 83
imp 7542 7543
imp 7544 83
= 296 9
imp 7546 83
all 7547
imp 7548 83
* 173 116
+ 7550 101
= 7551 443
imp 7552 83
imp 7549 7553
imp 7554 83
* 173 20
+ 7556 8
= 7557 443
imp 7558 83
imp 153 7559
imp 7560 83
= 6741 8
imp 7562 83
all 7563
imp 7564 83
imp 6575 1197
imp 7565 7566
spec 194 116 484
spec 7567 20 7568
= 318 148
imp 7570 83
all 7571
imp 7572 83
* 9 101
+ 7574 20
= 7575 674
+ 58 116
= 7577 674
imp 7578 6533
imp 7576 7579
imp 7573 7580
= 296 208
imp 7582 83
all 7583
imp 7584 83
* 148 8
+ 7586 101
= 7587 695
* 148 0
+ 7589 297
= 7590 695
imp 7591 184
imp 7588 7592
imp 7585 7593
all 7594
= 4229 295
imp 7596 83
all 7597
imp 7598 83
* 208 8
+ 7600 116
= 7601 6954
+ 213 20
= 7603 6954
imp 7604 184
imp 7602 7605
imp 7599 7606
all 7607
all 7608
= 304 6980
= 307 6980
imp 7611 184
imp 7610 7612
imp 302 7613
all 7614
all 7615
all 7616
v n11
= 304 7618
= 307 7618
imp 7620 184
imp 7619 7621
imp 302 7622
all 7623
all 7624
all 7625
all 7626
spec 316 443 484
spec 7627 0 7628
spec 7617 8 7629
spec 7609 101 7630
spec 7595 20 7631
spec 7581 116 7632
mp 153 7633 484
mp 7558 7634 484
mp 7552 7635 484
mp 5278 7569 7636
= 4229 148
imp 7638 83
all 7639
imp 7640 83
* 9 297
+ 7642 116
= 7643 674
+ 58 20
= 7645 674
imp 7646 6575
imp 7644 7647
imp 7641 7648
= 4241 208
imp 7650 83
all 7651
imp 7652 83
+ 7586 297
= 7654 695
+ 7589 101
= 7656 695
imp 7657 184
imp 7655 7658
imp 7653 7659
all 7660
= 4256 295
imp 7662 83
all 7663
imp 7664 83
+ 7600 443
= 7666 6954
imp 7667 7605
imp 7665 7668
all 7669
all 7670
spec 7617 101 7629
spec 7671 8 7672
spec 7661 116 7673
spec 7649 20 7674
mp 7549 7675 484
mp 7552 7676 484
mp 7558 7677 484
mp 2852 7637 7678
mp 7542 484 7679
+ 7550 8
= 7551 7681
= 6513 45
imp 7683 7542
= 6371 16
imp 7685 2664
all 7686
spec 49 101 484
spec 7687 8 7688
spec 7684 7550 7689
= 7643 0
= 674 0
= 7575 7645
refl 116
law 7694
subst 6329 116 20 7679 7695
refl 7557
law 7697
subst 7693 20 116 7696 7698
= 0 7575
subst 7700 7557 443 484 7698
subst 7692 7557 7681 7699 7701
subst 7691 443 7681 7702 484
mp 7682 7690 7703
mp 339 7680 7704
intro 7705
intro 7706
mp 7558 484 484
intro 7708
intro 7709
mp 7560 484 7710
intro 7711
dne 7712
mp 7558 7707 7713
intro 7714
mp 153 484 484
intro 7716
intro 7717
mp 7560 484 7718
intro 7719
dne 7720
mp 153 7715 7721
intro 7722
+ 7274 20
= 7724 674
imp 7725 83
imp 2841 7726
imp 7727 83
subst 7728 297 173 484 484
mp 7561 7723 7729
intro 7730
mp 7552 484 484
intro 7732
intro 7733
mp 7554 484 7734
intro 7735
dne 7736
mp 7552 7731 7737
intro 7738
mp 7549 484 484
intro 7740
intro 7741
mp 7554 484 7742
intro 7743
dne 7744
mp 7549 7739 7745
intro 7746
+ 6617 116
= 7748 674
imp 7749 83
imp 5257 7750
imp 7751 83
subst 7752 297 173 484 484
mp 7555 7747 7753
mp 7545 484 7754
intro 7755
gen 7756
mp 7508 7541 7757
intro 7758
dne 7759
intro 7760
intro 7761
gen 7762
gen 7763
gen 7764
gen 7765
gen 7766
gen 7767
mp 351 7505 7768
intro 7769
* 298 20
+ 7771 116
s 7772
+ 7773 0
= 7774 7772
imp 7775 83
all 7776
imp 7777 83
spec 161 304 484
* 298 8
+ 7780 101
+ 7781 0
= 7782 7772
imp 7783 83
all 7784
imp 7785 83
= 7774 7781
imp 7787 83
all 7788
imp 7789 83
* 3222 101
+ 7791 297
s 7792
+ 7793 0
* 3222 20
+ 7795 116
= 7794 7796
imp 7797 83
all 7798
imp 7799 83
+ 7796 0
= 7801 8
imp 7802 83
all 7803
imp 7804 83
= 7794 8
imp 7806 83
all 7807
imp 7808 83
imp 7805 7809
imp 7800 7810
* 4255 116
+ 7812 443
s 7813
+ 7814 0
= 7815 20
imp 7816 83
all 7817
imp 7818 83
= 7815 8
imp 7820 83
all 7821
imp 7822 83
imp 97 7823
imp 7819 7824
all 7825
s 304
spec 114 7827 484
spec 7826 307 7828
spec 7811 304 7829
+ 7771 298
+ 7831 0
= 7832 7781
imp 7833 83
all 7834
imp 7835 83
= 7774 7831
imp 7837 83
all 7838
imp 7839 83
+ 7791 3222
= 7794 7841
imp 7842 83
all 7843
imp 7844 83
+ 7841 0
= 7846 8
imp 7847 83
all 7848
imp 7849 83
imp 7850 7809
imp 7845 7851
+ 303 295
spec 7826 7853 7828
spec 7852 307 7854
+ 7771 295
+ 7856 0
= 7857 7831
imp 7858 83
all 7859
imp 7860 83
= 7774 7856
imp 7862 83
all 7863
imp 7864 83
+ 7791 298
= 7794 7866
imp 7867 83
all 7868
imp 7869 83
+ 7866 0
= 7871 8
imp 7872 83
all 7873
imp 7874 83
imp 7875 7809
imp 7870 7876
+ 303 208
spec 7826 7878 7828
spec 7877 7853 7879
= 7827 7878
= 7773 0
imp 7882 7809
spec 99 7827 484
spec 7883 7878 7884
= 0 7856
addS 303 101
law 7887
refl 7878
law 7889
subst 7886 7878 7827 7888 7890
mp 7881 7885 7891
mp 7865 7880 7892
+ 7771 0
= 7894 7771
imp 7895 83
all 7896
imp 7897 83
+ 7791 0
= 7899 7791
imp 7900 83
all 7901
imp 7902 83
+ 7791 8
= 7871 7904
imp 7905 83
all 7906
imp 7907 83
imp 5257 7908
imp 7903 7909
+ 7812 0
= 7911 7812
imp 7912 83
all 7913
imp 7914 83
+ 7812 20
+ 7916 0
+ 7812 8
= 7917 7918
imp 7919 83
all 7920
imp 7921 83
imp 97 7922
imp 7915 7923
all 7924
s 695
* 7926 297
+ 7927 0
= 7928 101
imp 7929 83
all 7930
imp 7931 83
+ 7927 20
+ 7933 0
= 7934 124
imp 7935 83
all 7936
imp 7937 83
imp 97 7938
imp 7932 7939
all 7940
all 7941
spec 133 303 484
spec 7942 303 7943
spec 7925 208 7944
spec 7910 295 7945
spec 86 303 484
mp 7898 7946 7947
mp 302 7948 484
mp 7861 7893 7949
mp 7840 7855 7950
+ 7780 0
= 7952 7781
imp 7953 83
all 7954
imp 7955 83
= 7832 7780
imp 7957 83
all 7958
imp 7959 83
= 7846 7795
imp 7961 83
all 7962
imp 7963 83
+ 7795 0
= 7965 8
imp 7966 83
all 7967
imp 7968 83
imp 7969 7850
imp 7964 7970
+ 7812 4255
+ 7972 0
= 7973 20
imp 7974 83
all 7975
imp 7976 83
= 7973 8
imp 7978 83
all 7979
imp 7980 83
imp 97 7981
imp 7977 7982
all 7983
spec 114 7853 484
spec 7984 306 7985
spec 7971 307 7986
* 298 148
+ 7988 0
= 7989 7780
imp 7990 83
all 7991
imp 7992 83
= 7832 7988
imp 7994 83
all 7995
imp 7996 83
* 3222 208
= 7846 7998
imp 7999 83
all 8000
imp 8001 83
+ 7998 0
= 8003 8
imp 8004 83
all 8005
imp 8006 83
imp 8007 7850
imp 8002 8008
* 295 9
spec 7984 8010 7985
spec 8009 306 8011
= 7853 8010
= 7831 0
imp 8014 7850
spec 99 7853 484
spec 8015 8010 8016
= 0 7988
mulS 295 8
law 8019
refl 8010
law 8021
subst 8018 8010 7853 8020 8022
mp 8013 8017 8023
mp 7997 8012 8024
= 4229 298
imp 8026 83
all 8027
imp 8028 83
= 4241 3222
imp 8030 83
all 8031
imp 8032 83
* 3222 8
= 8003 8034
imp 8035 83
all 8036
imp 8037 83
imp 2841 8038
imp 8033 8039
= 4256 4255
imp 8041 83
all 8042
imp 8043 83
* 4255 20
+ 8045 0
* 4255 8
= 8046 8047
imp 8048 83
all 8049
imp 8050 83
imp 97 8051
imp 8044 8052
all 8053
+ 7926 0
= 8055 101
imp 8056 83
all 8057
imp 8058 83
* 7926 20
+ 8060 0
= 8061 137
imp 8062 83
all 8063
imp 8064 83
imp 97 8065
imp 8059 8066
all 8067
all 8068
spec 146 295 484
spec 8069 295 8070
spec 8054 9 8071
spec 8040 0 8072
spec 86 295 484
mp 8029 8073 8074
mp 166 8075 484
mp 7993 8025 8076
mp 7960 7987 8077
= 307 307
spec 7954 20 484
refl 307
law 8081
mp 8079 8080 8082
intro 8083
mp 7956 8078 8084
mp 7836 7951 8085
mp 7790 7830 8086
= 307 304
= 7781 0
imp 8089 7805
spec 99 307 484
spec 8090 304 8091
= 0 7772
refl 304
law 8094
subst 8093 304 297 484 8095
subst 8089 297 304 8096 484
mp 8088 8092 8097
mp 7786 8087 8098
mp 7778 7779 8099
intro 8100
mp 4321 4323 484
mp 166 8101 8102
intro 8103
dne 8104
intro 8105
intro 8106
intro 8107
gen 8108
gen 8109
gen 8110
gen 8111
gen 8112
gen 8113
mp 317 7770 8114
intro 8115
imp 5298 83
spec 190 0 484
spec 189 8 8118
imp 110 83
imp 8120 397
spec 186 8 484
spec 8121 0 8122
mp 180 8123 484
mp 184 8119 8124
imp 340 110
spec 99 8 484
spec 8126 0 8127
subst 5298 0 8 484 5300
mp 93 8128 8129
mp 97 484 8130
intro 8131
mp 8117 8125 8132
intro 8133
gen 8134
gen 8135
mp 294 8116 8136
intro 8137
= 231 116
imp 8139 83
imp 230 8140
imp 8141 83
imp 8142 83
all 8143
imp 8144 83
imp 8145 83
all 8146
imp 8147 83
imp 200 8148
spec 243 8 484
spec 8149 0 8150
spec 7060 0 7061
spec 91 0 484
mp 91 8152 8153
subst 171 1 0 484 2715
mp 171 484 8155
intro 8156
mp 7058 8154 8157
mp 200 8151 8158
imp 7164 83
imp 7041 171
imp 338 83
all 8162
imp 8163 83
imp 7040 8164
imp 8165 83
imp 8161 8166
imp 8167 83
imp 8168 83
all 8169
imp 8170 83
spec 8169 8 484
imp 261 7319
imp 338 7230
all 8174
imp 7329 7257
all 8176
all 8177
spec 272 101 484
spec 8178 20 8179
spec 8175 8 8180
spec 8173 0 8181
mp 235 8182 484
mp 268 8172 8183
intro 8184
mp 8171 484 8185
intro 8186
gen 8187
mp 237 484 8188
intro 8189
dne 8190
mp 8160 484 8191
intro 8192
gen 8193
mp 240 8159 8194
intro 8195
dne 8196
mp 285 484 8197
intro 8198
imp 171 2709
* 8 1
+ 8201 0
= 8202 20
imp 8203 83
imp 291 8204
imp 8205 83
imp 8206 83
all 8207
imp 8208 83
imp 200 8209
imp 8210 83
imp 8200 8211
imp 8212 83
spec 283 1 484
intro 2715
mp 8200 484 8215
imp 200 7058
spec 169 1 484
spec 8217 0 8218
mp 200 8219 484
subst 5298 0 1 484 5300
mp 2060 8220 8221
intro 8222
dne 8223
intro 8224
mp 8210 8216 8225
intro 8226
mp 8213 8214 8227
intro 8228
mp 285 484 8229
intro 8230
mp 172 8199 8231
intro 8232
dne 8233
gen 8234
gen 8235
mp 287 8138 8236
intro 8237
spec 8217 20 8218
= 196 148
imp 8240 83
all 8241
imp 8242 83
imp 166 200
imp 8243 8244
spec 7526 173 7527
spec 8245 20 8246
spec 7530 0 7531
mp 91 8248 8153
mp 206 8247 8249
mp 230 484 484
intro 8251
intro 8252
mp 234 484 8253
intro 8254
dne 8255
mp 230 8250 8256
mp 251 8239 8257
subst 352 20 1 484 6352
mp 7105 8258 8259
intro 8260
dne 8261
intro 8262
mp 247 484 8263
spec 262 0 484
mp 235 8265 484
intro 8266
intro 8267
mp 265 8264 8268
intro 8269
intro 8270
gen 8271
gen 8272
gen 8273
gen 8274
mp 273 8238 8275
intro 8276
spec 201 0 484
mp 200 8278 484
imp 7158 83
all 8280
imp 8281 83
imp 7171 83
all 8283
imp 8284 83
subst 380 8 173 484 2873
= 10 148
imp 8287 83
all 8288
imp 8289 83
+ 7589 8
= 8291 116
imp 8292 83
all 8293
imp 8294 83
imp 8295 83
imp 8290 8296
imp 8297 83
imp 8298 83
all 8299
spec 225 0 484
spec 224 20 8301
= 10 295
imp 8303 83
all 8304
imp 8305 83
+ 7600 0
= 8307 297
imp 8308 83
imp 8306 8309
imp 8310 83
imp 8311 83
all 8312
imp 8313 83
imp 8314 83
all 8315
imp 8316 83
= 10 298
imp 8318 83
all 8319
imp 8320 83
+ 303 0
= 8322 443
imp 8323 83
imp 8321 8324
imp 8325 83
imp 8326 83
all 8327
imp 8328 83
imp 8329 83
all 8330
imp 8331 83
spec 8330 0 484
= 149 208
imp 8334 83
all 8335
imp 8336 83
imp 8337 8293
imp 8338 83
spec 8312 8 484
mp 8337 484 484
mp 8292 8341 484
intro 8342
mp 8339 8340 8343
intro 8344
mp 8314 8333 8345
intro 8346
mp 8332 484 8347
intro 8348
gen 8349
mp 8294 484 8350
intro 8351
dne 8352
intro 8353
mp 8295 484 484
intro 8355
intro 8356
mp 8297 484 8357
intro 8358
dne 8359
mp 8295 8354 8360
intro 8361
mp 8290 484 484
intro 8363
intro 8364
mp 8297 484 8365
intro 8366
dne 8367
mp 8290 8362 8368
intro 8369
mp 8298 8370 484
mp 8317 484 8371
intro 8372
gen 8373
mp 8300 8302 8374
intro 8375
dne 8376
subst 8285 173 8 8286 8377
mp 8282 484 8378
intro 8379
gen 8380
mp 176 8279 8381
intro 8382
dne 8383
intro 8384
gen 8385
gen 8386
mp 244 8277 8387
intro 8388
= 214 148
imp 8390 83
all 8391
imp 8392 83
imp 8393 83
imp 212 8394
imp 8395 83
imp 8396 83
all 8397
imp 8398 83
imp 224 8399
all 8400
= 8291 1
imp 8402 83
all 8403
imp 8404 83
imp 8405 83
imp 8290 8406
imp 8407 83
imp 8408 83
all 8409
imp 8410 83
ind 224
+ 58 1
= 8413 1
imp 8414 83
all 8415
imp 8416 83
imp 8417 83
imp 206 8418
imp 8419 83
spec 8409 1 484
spec 206 0 484
mp 206 484 8422
* 173 1
+ 8424 1
= 8425 1
spec 8415 1 484
* 9 1
+ 8428 1
= 8429 0
mul0 173
law 8431
add0 8424
law 8433
subst 8430 8424 1 8432 8434
mp 8426 8427 8435
intro 8436
mp 8417 8423 8437
intro 8438
mp 8420 8421 8439
intro 8440
mp 8411 8412 8441
+ 306 8
= 8443 208
imp 8444 83
all 8445
imp 8446 83
imp 8447 83
imp 8306 8448
imp 8449 83
imp 8450 83
all 8451
imp 8452 83
mp 218 484 484
intro 8454
intro 8455
mp 220 484 8456
intro 8457
dne 8458
* 298 0
+ 8460 8
= 8461 295
imp 8462 83
all 8463
imp 8464 83
imp 8465 83
imp 8321 8466
imp 8467 83
imp 8468 83
all 8469
imp 8470 83
= 9 208
imp 8472 83
s 148
+ 8474 0
= 8475 295
imp 8476 83
all 8477
imp 8478 83
+ 306 148
= 8480 208
imp 8481 83
all 8482
imp 8483 83
imp 8484 83
imp 8479 8485
imp 8486 83
spec 8469 9 484
= 149 295
imp 8489 83
all 8490
imp 8491 83
imp 1435 83
s 208
+ 8494 0
= 8495 8
imp 8496 83
all 8497
imp 8498 83
imp 8493 8499
imp 2841 8500
spec 190 9 484
spec 8501 208 8502
mp 8492 8503 484
mp 8473 8504 484
mp 8479 484 8505
+ 213 9
= 8507 148
spec 8482 0 484
+ 303 148
= 8510 0
s 214
+ 303 20
s 8513
= 8514 173
refl 8512
law 8516
subst 8515 214 20 484 8517
addS 213 8
law 8519
subst 8511 8512 148 8518 8520
mp 8508 8509 8521
intro 8522
mp 8484 8506 8523
intro 8524
mp 8487 8488 8525
intro 8526
mp 8471 484 8527
intro 8528
+ 306 1
= 8530 208
imp 8531 83
all 8532
imp 8533 83
imp 8534 83
imp 7517 8535
imp 8536 83
spec 8469 1 484
spec 206 101 484
mp 7517 484 8539
* 208 173
+ 8541 1
= 8542 148
spec 8532 173 484
+ 8010 1
= 8545 0
+ 213 208
= 7853 0
+ 64 0
+ 64 148
= 8549 8550
= 0 295
= 0 148
refl 9
law 8554
subst 8553 9 208 484 8555
refl 208
law 8557
subst 8552 208 9 8556 8558
+ 58 9
refl 8560
law 8561
subst 8551 9 208 8559 8562
subst 8548 8507 148 8521 8563
mulS 208 0
law 8565
add0 8541
law 8567
subst 8546 8541 8547 8566 8568
subst 8546 8547 148 8564 8569
mp 8543 8544 8570
intro 8571
mp 8534 8540 8572
intro 8573
mp 8537 8538 8574
intro 8575
mp 8471 484 8576
intro 8577
mp 8473 8529 8578
intro 8579
dne 8580
mp 8471 484 8581
intro 8582
gen 8583
mp 217 8459 8584
intro 8585
dne 8586
intro 8587
mp 212 484 484
intro 8589
intro 8590
mp 220 484 8591
intro 8592
dne 8593
mp 212 8588 8594
mp 8453 484 8595
intro 8596
gen 8597
mp 223 484 8598
intro 8599
dne 8600
intro 8601
gen 8602
mp 8401 8442 8603
gen 8604
mp 226 8389 8605
intro 8606
gen 8249
mp 207 8607 8608
intro 8609
spec 178 0 484
mp 172 8611 8223
intro 8612
gen 8613
mp 202 8610 8614
intro 8615
= 149 20
imp 8617 83
all 8618
imp 8619 83
spec 161 8 484
= 318 20
imp 8622 83
all 8623
imp 8624 83
imp 97 2841
imp 8625 8626
= 296 20
imp 8628 83
all 8629
imp 8630 83
imp 97 7521
imp 8631 8632
all 8633
spec 114 9 484
spec 8634 0 8635
spec 8627 8 8636
imp 341 2841
imp 110 8638
spec 190 8 484
spec 8639 0 8640
mp 97 8641 484
mp 167 8642 484
mp 166 8637 8643
mp 184 8644 484
mp 8620 8621 8645
intro 8646
dne 8647
intro 8648
intro 8649
gen 8650
gen 8651
mp 195 8616 8652
intro 8653
mp 172 8611 484
spec 479 0 484
+ 295 8
= 8657 0
= 0 122
refl 124
law 8660
subst 8659 124 20 484 8661
subst 352 20 124 8662 6352
= 8657 117
+ 54 6363
+ 101 173
+ 116 9
= 0 8667
= 8667 0
+ 101 196
+ 116 1523
= 8671 0
+ 54 102
+ 54 2842
= 8674 196
= 117 6513
spec 18 101 484
spec 8676 0 8677
refl 8673
law 8679
subst 8675 102 6363 8678 8680
+ 116 196
+ 54 117
= 8682 8683
+ 297 11
+ 8 2793
= 8685 8686
all 8687
spec 37 101 484
spec 8688 54 8689
spec 8684 0 8690
subst 8672 8673 8665 8681 8691
= 8667 117
refl 8666
law 8694
subst 8693 173 196 6834 8695
subst 8669 8670 8665 8692 8696
subst 8668 8666 8665 8697 8695
+ 925 0
+ 3235 8
= 8700 0
+ 3235 0
= 8702 8683
+ 1523 0
+ 54 11
= 8704 8705
all 8706
spec 26 54 484
spec 8707 101 8708
spec 8703 0 8709
subst 8701 8673 8665 8681 8710
= 8657 16
+ 101 54
spec 8676 54 8677
= 0 485
= 485 0
s 1824
s 3578
= 8718 173
refl 8717
law 8720
subst 8719 1824 101 1826 8721
addS 101 1
law 8723
subst 8716 8717 208 8722 8724
refl 8713
law 8726
subst 8715 8713 208 8725 8727
subst 3234 8713 925 8714 8728
refl 318
law 8730
subst 8712 208 925 8729 8731
subst 8658 8699 8665 8711 8732
subst 8658 8665 8666 8698 8733
subst 8664 173 8 8286 8734
subst 8658 124 20 8663 8735
mp 8622 8656 8736
intro 8737
mp 481 484 8738
intro 8739
gen 8740
mp 176 8655 8741
intro 8742
dne 8743
mp 8625 484 8744
intro 8745
= 101 102
= 0 1824
refl 1887
law 8749
subst 8748 1887 20 1889 8750
subst 8747 1 0 8221 8751
subst 959 28 8 484 8752
mp 40 484 8753
intro 8754
dne 8755
mp 8625 484 8756
intro 8757
mp 172 8746 8758
intro 8759
dne 8760
mp 8625 484 8761
intro 8762
gen 8763
mp 96 484 8764
intro 8765
dne 8766
intro 8767
intro 8768
gen 8769
gen 8770
mp 191 8654 8771
intro 8772
imp 166 83
= 11 148
imp 8775 83
all 8776
imp 8777 83
imp 8774 8778
all 8779
imp 186 8780
all 8781
imp 91 83
= 11 1
imp 8784 83
all 8785
imp 8786 83
imp 8783 8787
all 8788
ind 186
mp 91 484 8153
intro 8791
dne 8792
intro 8793
gen 8794
mp 8789 8790 8795
= 28 208
imp 8797 83
all 8798
imp 8799 83
= 11 295
imp 8801 83
all 8802
imp 8803 83
spec 155 0 484
spec 154 20 8805
imp 529 6533
spec 8807 0 484
imp 528 7549
spec 155 20 484
spec 8809 0 8810
mp 110 8811 484
subst 7521 173 8 8286 8812
mp 8625 484 8813
intro 8814
mp 8120 8808 8815
mp 397 8806 8816
subst 8804 173 8 8286 8817
mp 8800 484 8818
intro 8819
gen 8820
mp 176 8655 8821
intro 8822
dne 8823
mp 8778 484 8824
intro 8825
= 11 208
imp 8827 83
all 8828
imp 8829 83
spec 91 9 484
subst 8830 1 0 8221 8831
mp 8778 484 8832
intro 8833
mp 172 8826 8834
intro 8835
dne 8836
intro 8837
gen 8838
intro 8839
gen 8840
mp 8782 8796 8841
mp 187 8773 8842
intro 8843
= 173 1
imp 8845 83
= 9 173
imp 8847 83
all 8848
imp 8849 83
imp 8846 8850
imp 178 8851
all 8852
imp 2709 83
= 1 173
imp 8855 83
all 8856
imp 8857 83
imp 8854 8858
ind 178
mp 2709 484 2715
intro 8861
dne 8862
intro 8863
mp 8859 8860 8864
= 173 173
spec 8848 0 484
refl 173
law 8868
mp 8866 8867 8869
intro 8870
intro 8871
intro 8872
gen 8873
mp 8853 8865 8874
mp 179 8844 8875
intro 8876
mp 166 8637 484
spec 99 0 484
spec 98 8 8879
subst 380 8 0 484 2873
mp 5298 8880 8881
mp 184 8878 8882
mp 8620 8621 8883
intro 8884
intro 8885
gen 8886
gen 8887
mp 170 8877 8888
intro 8889
nz 0
law 8891
+ 8 173
= 8893 1773
= 593 2
= 9 1
imp 8895 8896
+ 0 148
= 8898 16
= 148 8
imp 8899 8900
all 8901
spec 49 173 484
spec 8902 1 8903
spec 8897 8 8904
+ 20 9
= 8906 0
+ 148 8
= 8908 0
= 0 1887
refl 1773
law 8911
subst 8910 1773 8 1775 8912
subst 8909 8 1773 8913 484
+ 54 16
= 0 8908
+ 1524 8
= 8917 0
+ 54 21
= 8919 196
spec 7283 0 7284
refl 8705
law 8922
subst 8920 11 16 8921 8923
+ 1524 0
+ 54 28
= 8925 8926
spec 8707 8 8708
spec 8927 0 8928
subst 8918 8705 8915 8924 8929
= 8908 16
spec 7283 54 7284
+ 20 54
= 0 8933
= 8933 0
s 1887
= 8936 173
refl 6823
law 8938
subst 8937 1773 8 1775 8939
addS 8 1
law 8941
subst 8935 6823 9 8940 8942
refl 6819
law 8944
subst 8934 6819 9 8943 8945
subst 1435 6819 1523 8932 8946
refl 10
law 8948
subst 8931 9 1523 8947 8949
subst 8909 8704 8915 8930 8950
subst 8916 10 8915 8951 8949
+ 8 196
+ 20 1523
= 8954 0
+ 20 196
= 8956 8926
+ 101 11
+ 8 102
= 8958 8959
all 8960
spec 37 8 484
spec 8961 54 8962
spec 8957 0 8963
subst 8955 8705 8915 8924 8964
= 8906 28
refl 8893
law 8967
subst 8966 173 196 6834 8968
subst 8907 8953 8915 8965 8969
subst 8907 8915 10 8952 8970
subst 8907 10 1773 8914 8971
mp 8894 8905 8972
mp 8845 8892 8973
mp 83 484 8974
intro 8975
gen 8976
mp 159 484 8977
intro 8978
dne 8979
intro 8980
gen 8981
mp 162 8890 8982
intro 8983
spec 7571 0 484
+ 208 8
= 8986 173
= 0 124
refl 28
law 8989
subst 8988 28 8 484 8990
subst 380 8 28 8991 2873
= 8986 0
+ 54 45
s 28
s 124
= 0 8996
= 8996 0
+ 45 54
+ 8 101
+ 9000 54
= 9001 0
+ 0 1524
= 8953 8705
spec 37 0 484
spec 36 54 9005
spec 9004 20 9006
+ 0 8933
+ 8 8713
= 9009 11
= 102 6363
spec 18 20 484
spec 9011 54 9012
refl 9008
law 9014
subst 9010 8933 1524 9013 9015
+ 9000 0
= 9017 8959
spec 26 0 484
spec 25 20 9019
spec 9018 54 9020
subst 9002 9008 9003 9016 9021
subst 9002 9003 8994 9007 9022
s 45
= 0 9001
+ 45 1
s 9026
+ 9000 1
s 9028
= 9029 173
add0 45
law 9031
refl 9027
law 9033
subst 9030 9026 45 9032 9034
addS 45 1
law 9036
subst 9002 9027 9024 9035 9037
refl 8999
law 9039
subst 9025 8999 9024 9038 9040
= 8996 173
spec 9011 0 9012
refl 8995
law 9044
subst 9042 28 45 9043 9045
subst 8998 9024 8999 9041 9046
subst 8998 8999 8994 9023 9047
subst 8997 8995 8994 9048 9045
+ 925 8
= 9050 0
+ 54 124
= 9052 196
refl 8926
law 9054
subst 9053 28 45 9043 9055
= 8699 8673
spec 8707 20 8708
spec 9057 0 9058
subst 9051 8926 8994 9056 9059
= 8986 16
= 0 8713
= 8713 0
= 8717 173
refl 8936
law 9065
subst 9064 1887 20 1889 9066
addS 20 1
law 9068
subst 9063 8936 148 9067 9069
refl 8933
law 9071
subst 9062 8933 148 9070 9072
subst 1440 8933 1524 9013 9073
refl 149
law 9075
subst 9061 148 1524 9074 9076
subst 8993 8925 8994 9060 9077
subst 8993 8994 8995 9049 9078
subst 8987 28 8 8992 9079
mp 150 8985 9080
intro 9081
mp 7573 484 9082
intro 9083
gen 9084
mp 96 484 9085
intro 9086
dne 9087
intro 9088
gen 9089
gen 9090
mp 156 8984 9091
intro 9092
* 297 101
+ 9094 0
= 9095 135
imp 9096 83
all 9097
imp 9098 83
* 443 116
+ 9100 0
= 9101 9094
imp 9102 83
all 9103
imp 9104 83
* 8 101
+ 9106 6868
+ 9094 9107
= 9108 135
spec 9103 9107 484
* 20 116
+ 9111 64
+ 9100 9112
= 9113 7274
= 0 5122
refl 2854
law 9116
subst 9115 2854 116 484 9117
subst 6329 116 2854 9118 7695
* 5122 8
+ 9111 9120
+ 9100 9121
* 5122 0
= 9122 9123
= 0 2842
refl 102
law 9126
subst 9125 102 20 484 9127
subst 352 20 102 9128 6352
= 9122 0
* 101 297
+ 9106 9131
+ 6617 9132
+ 64 9133
* 2854 102
* 5122 2842
= 0 9136
= 9136 0
+ 8 297
* 9139 6363
+ 20 443
+ 8 116
* 9141 9142
= 9143 0
+ 64 9106
+ 6617 9131
+ 9145 9146
* 8 20
+ 9148 9111
* 116 443
+ 6625 9150
+ 9149 9151
= 9152 0
+ 9106 9146
+ 64 9154
+ 9111 9151
+ 9148 9156
+ 9148 0
= 9157 9158
+ 9111 6661
+ 9111 0
+ 6625 9161
= 9160 9162
+ 9131 11
+ 9131 0
+ 8 9165
= 9164 9166
all 9167
spec 37 9106 484
spec 9168 6617 9169
spec 9163 9131 9170
refl 9155
law 9172
subst 9159 9154 9133 9171 9173
+ 9149 0
+ 9148 9161
= 9175 9176
* 20 101
+ 9178 8
+ 9179 0
+ 9178 11
= 9180 9181
all 9182
spec 26 64 484
spec 9183 9106 9184
spec 9177 9146 9185
subst 9153 9155 9134 9174 9186
* 8 6363
* 297 6363
+ 9188 9189
* 20 9142
* 443 9142
+ 9191 9192
= 9193 0
+ 9145 9189
+ 9149 9192
= 9196 9175
= 9192 0
+ 450 9094
+ 6595 9100
= 9200 0
+ 6617 9094
+ 6625 9100
= 9203 6661
spec 6673 101 6674
refl 9202
law 9206
subst 9204 9094 9131 9205 9207
+ 0 9100
= 9200 9209
refl 9199
law 9211
subst 9210 450 6617 6675 9212
subst 9201 9202 9146 9208 9213
* 443 11
+ 6595 448
= 9215 9216
* 674 11
+ 6593 6663
= 9218 9219
all 9220
spec 74 297 484
spec 9221 0 9222
spec 9217 101 9223
subst 9198 9199 9146 9214 9224
refl 9195
law 9226
subst 9197 9189 9146 9225 9227
+ 0 9192
= 9193 9229
= 9191 0
+ 59 9106
+ 69 9111
+ 0 9111
= 9233 9234
= 70 7269
spec 66 8 484
spec 9236 0 9237
refl 9232
law 9239
subst 9235 59 64 9238 9240
* 101 11
+ 137 354
= 9242 9243
all 9244
spec 74 8 484
spec 9245 0 9246
spec 72 101 9247
subst 9231 9232 9145 9241 9248
refl 9190
law 9250
subst 9230 9188 9145 9249 9251
subst 9194 9195 9147 9228 9252
* 9141 0
+ 70 448
= 9254 9255
* 124 0
+ 354 59
= 9257 9258
all 9259
spec 80 8 484
spec 9260 297 9261
spec 9256 6363 9262
subst 9144 9190 9147 9253 9263
subst 9144 9147 9134 9187 9264
* 9139 102
* 9141 2842
= 9267 9254
refl 9266
law 9269
subst 9268 102 6363 8678 9270
* 0 2842
= 9136 9272
+ 0 443
= 6741 9274
spec 18 297 484
spec 9275 8 9276
refl 9135
law 9278
subst 9273 2854 9139 9277 9279
subst 9138 9266 9140 9271 9280
subst 9138 9140 9134 9265 9281
subst 9137 9135 9134 9282 9279
+ 6617 9106
+ 64 9284
+ 9131 9285
+ 6625 9111
+ 9148 9287
+ 9150 9288
= 9289 0
+ 9131 9284
+ 64 9291
+ 9150 9287
+ 9148 9293
= 9294 9158
= 9293 0
+ 9131 9106
+ 6617 9297
+ 9150 9111
+ 6625 9299
= 9300 6661
+ 9150 0
+ 0 9150
= 9302 9303
spec 18 9131 484
spec 9304 9106 9305
refl 9298
law 9307
subst 9301 9297 9132 9306 9308
+ 9150 6661
+ 6625 9302
= 9310 9311
* 297 674
+ 9313 11
+ 9313 0
+ 8 9315
= 9314 9316
all 9317
spec 37 9131 484
spec 9318 6617 9319
spec 9312 9106 9320
subst 9296 9298 9133 9309 9321
refl 9292
law 9323
subst 9295 9291 9133 9322 9324
+ 9150 9158
+ 9148 9302
= 9326 9327
spec 9318 64 9319
spec 9328 9284 9329
subst 9290 9292 9134 9325 9330
* 2854 0
+ 9106 9332
+ 9131 9333
+ 9150 9121
= 9335 9302
= 9121 0
+ 64 6617
+ 9106 9338
+ 9148 6625
+ 9111 9340
= 9341 0
+ 9106 6617
+ 64 9343
+ 9111 6625
+ 9148 9345
= 9346 9158
= 9161 9234
spec 18 9106 484
spec 9348 6617 9349
refl 9344
law 9351
subst 9347 9343 9284 9350 9352
+ 9111 9158
= 9354 9176
spec 9168 64 9169
spec 9355 6617 9356
subst 9342 9344 9285 9353 9357
= 9121 9161
= 9120 0
* 9139 0
* 9141 8
= 9362 0
+ 59 450
+ 69 6595
= 9365 0
+ 64 450
+ 9148 6595
= 9368 9158
refl 9367
law 9370
subst 9369 450 6617 6675 9371
+ 0 6595
= 9365 9373
refl 9364
law 9375
subst 9374 59 64 9238 9376
subst 9366 9367 9338 9372 9377
spec 9256 0 9262
subst 9363 9364 9338 9378 9379
= 9120 64
refl 9332
law 9382
subst 9381 2854 9139 9277 9383
subst 9360 9361 9338 9380 9384
refl 9333
law 9386
subst 9359 9332 9338 9385 9387
subst 9337 9339 9285 9358 9388
refl 9334
law 9390
subst 9336 9333 9285 9389 9391
+ 0 9121
= 9122 9393
+ 9094 9333
refl 9395
law 9396
subst 9394 9094 9131 9205 9397
subst 9130 9334 9286 9392 9398
subst 9130 9286 9134 9331 9399
subst 9130 9134 9135 9283 9400
subst 9124 102 20 9129 9401
subst 9114 2854 116 9119 9402
mp 9109 9110 9403
intro 9404
mp 9105 484 9405
intro 9406
gen 9407
mp 105 484 9408
intro 9409
dne 9410
mp 9099 484 9411
intro 9412
gen 9413
mp 120 484 9414
intro 9415
dne 9416
intro 9417
intro 9418
gen 9419
gen 9420
gen 9421
gen 9422
mp 147 9093 9423
intro 9424
+ 577 0
= 9426 122
imp 9427 83
all 9428
imp 9429 83
+ 5334 0
= 9431 577
imp 9432 83
all 9433
imp 9434 83
+ 577 11
= 9436 122
spec 9433 11 484
+ 5334 21
= 9439 6363
+ 5122 0
= 9439 9441
= 9439 0
+ 101 297
+ 8 9444
+ 0 9445
+ 2854 102
+ 5122 2842
= 0 9448
= 9448 0
+ 9139 6363
+ 9141 9142
= 9452 0
+ 0 9444
+ 8 9454
spec 8961 0 8962
spec 35 9444 9456
+ 297 6363
+ 8 9458
+ 443 9142
+ 20 9460
= 9461 28
= 9460 0
+ 0 577
+ 8 5334
= 9465 11
spec 9275 101 9276
refl 9464
law 9468
subst 9466 577 9444 9467 9469
+ 674 11
+ 8 6692
= 9471 9472
all 9473
spec 37 297 484
spec 9474 0 9475
spec 6743 101 9476
subst 9463 9464 9454 9470 9477
refl 9459
law 9479
subst 9462 9458 9454 9478 9480
+ 9141 0
+ 20 6741
= 9482 9483
+ 124 0
= 9485 8958
all 9486
spec 26 8 484
spec 9487 297 9488
spec 9484 6363 9489
subst 9453 9459 9455 9481 9490
subst 9453 9455 9446 9457 9491
+ 9139 102
+ 9141 2842
= 9494 9482
refl 9493
law 9496
subst 9495 102 6363 8678 9497
+ 0 2842
= 9448 9499
refl 9447
law 9501
subst 9500 2854 9139 9277 9502
subst 9450 9493 9451 9498 9503
subst 9450 9451 9446 9492 9504
subst 9449 9447 9446 9505 9502
+ 9444 16
+ 116 443
+ 9508 6838
= 9509 0
+ 0 9139
+ 101 9511
+ 8 9141
+ 116 9513
= 9514 0
+ 101 9139
+ 0 9516
+ 116 9141
+ 8 9518
= 9519 11
+ 116 28
+ 20 117
= 9521 9522
spec 8688 8 8689
spec 9523 297 9524
refl 9517
law 9526
subst 9520 9516 9445 9525 9527
+ 116 11
+ 8 117
= 9529 9530
spec 8688 0 8689
spec 9531 9139 9532
subst 9515 9517 9446 9528 9533
+ 297 16
+ 101 9535
+ 443 6838
+ 116 9537
= 9538 117
= 9537 0
+ 0 2854
+ 8 5122
= 9542 11
refl 9541
law 9544
subst 9543 2854 9139 9277 9545
spec 6743 8 9476
subst 9540 9541 9511 9546 9547
refl 9536
law 9549
subst 9539 9535 9511 9548 9550
+ 9508 0
+ 116 6741
= 9552 9553
+ 2854 0
= 9555 8685
all 9556
spec 26 101 484
spec 9557 297 9558
spec 9554 16 9559
subst 9510 9536 9512 9551 9560
subst 9510 9512 9446 9534 9561
+ 9444 11
+ 9508 21
= 9564 9552
refl 9563
law 9566
subst 9565 11 16 8921 9567
+ 0 21
= 9439 9569
refl 9436
law 9571
subst 9570 577 9444 9467 9572
subst 9443 9563 9507 9568 9573
subst 9443 9507 9446 9562 9574
subst 9443 9446 9447 9506 9575
subst 9442 102 20 9129 9576
subst 9440 2854 116 9119 9577
mp 9437 9438 9578
intro 9579
mp 9435 484 9580
intro 9581
gen 9582
mp 105 484 9583
intro 9584
dne 9585
mp 9430 484 9586
intro 9587
gen 9588
mp 120 484 9589
intro 9590
dne 9591
intro 9592
intro 9593
gen 9594
gen 9595
gen 9596
gen 9597
mp 134 9425 9598
intro 9599
= 9529 20
spec 5276 11 484
+ 297 21
= 9603 0
= 9603 16
= 0 2665
refl 2842
law 9607
subst 9606 2842 101 484 9608
subst 6295 101 2842 9609 6504
+ 0 9142
+ 2842 0
+ 2665 8
= 0 9613
= 9613 0
+ 9142 0
+ 20 297
+ 9617 8
= 9618 0
+ 8 6513
spec 35 116 9456
+ 20 2854
= 9622 28
spec 6372 0 6373
refl 9530
law 9625
subst 9623 117 6513 9624 9626
+ 9617 0
+ 20 2793
= 9628 9629
spec 9487 116 9488
spec 9630 0 9631
subst 9619 9530 9620 9627 9632
subst 9619 9620 9611 9621 9633
= 9613 16
spec 6372 8 6373
refl 9612
law 9637
subst 9635 2842 9142 9636 9638
subst 9615 9616 9611 9634 9639
subst 9614 9612 9611 9640 9638
+ 116 16
+ 297 6838
= 9643 0
+ 8 2665
= 9645 11
refl 9499
law 9647
subst 9646 2842 9142 9636 9648
spec 6744 0 6745
spec 8687 8 9650
subst 9644 9499 9611 9649 9651
= 9603 2793
refl 9529
law 9654
subst 9653 11 16 8921 9655
subst 9604 9642 9611 9652 9656
subst 9604 9611 9612 9641 9657
subst 9605 2842 101 9610 9658
subst 9604 102 20 9129 9659
mp 9601 9602 9660
intro 9661
mp 5278 484 9662
intro 9663
gen 9664
mp 105 484 9665
intro 9666
dne 9667
mp 2782 484 9668
intro 9669
gen 9670
mp 105 484 9671
intro 9672
dne 9673
intro 9674
intro 9675
gen 9676
gen 9677
gen 9678
mp 115 9600 9679
intro 9680
= 1773 0
spec 95 1 484
= 1887 0
subst 9684 8 0 484 1775
mp 9682 9683 9685
intro 9686
intro 9687
gen 9688
gen 9689
mp 100 9681 9690
intro 9691
spec 89 0 484
mp 6 9693 6801
intro 9694
gen 9695
mp 92 9692 9696
intro 9697
spec 84 1 484
mp 3 9699 1452
intro 9700
gen 9701
mp 87 9698 9702
intro 9703
* 426 8
= 9705 0
* 0 21
* 8 426
= 9708 0
+ 7269 64
+ 9106 9148
= 9711 0
+ 70 64
+ 137 9148
= 9714 6606
spec 66 0 484
spec 65 8 9716
refl 9713
law 9718
subst 9715 64 59 9717 9719
+ 0 9148
= 9711 9721
spec 65 20 9716
refl 9710
law 9724
subst 9722 7269 70 9723 9725
subst 9712 9713 77 9720 9726
* 8 102
+ 9106 59
= 9728 9729
spec 74 0 484
spec 73 20 9731
spec 9730 8 9732
subst 9709 9710 77 9727 9733
* 426 0
* 0 426
= 9735 9736
spec 66 21 484
spec 9737 0 9738
subst 9706 9707 77 9734 9739
gen 9740
gen 9741
gen 9742
mp 81 9704 9743
intro 9744
* 20 8893
* 20 173
+ 69 9747
= 9746 9748
imp 72 9749
all 9750
* 8 2
+ 59 8201
= 9752 9753
ind 72
* 20 1773
= 9756 0
= 69 0
+ 59 1
+ 69 1
= 9760 231
* 20 1
= 0 9762
mul0 8
law 9764
refl 8201
law 9766
subst 9763 8201 1 9765 9767
refl 9759
law 9769
subst 9761 1 8201 9768 9770
= 0 9760
add0 59
law 9773
subst 9772 9759 59 9774 9770
subst 9758 9759 9753 9771 9775
= 9756 70
refl 9752
law 9778
subst 9777 2 0 1452 9779
subst 9757 59 9753 9776 9780
mp 9754 9755 9781
* 101 8906
= 9783 0
* 20 12
s 21
* 101 9786
= 9787 0
+ 68 20
* 101 21
+ 9790 101
= 9791 0
+ 71 20
+ 256 137
+ 9794 101
= 9795 0
+ 70 20
+ 69 9797
+ 137 101
+ 256 9799
= 9800 257
* 101 9
= 0 9802
mulS 20 0
law 9804
refl 9747
law 9806
subst 9803 9747 9797 9805 9807
refl 9798
law 9809
subst 9801 9797 9747 9808 9810
+ 9794 0
+ 256 6606
= 9812 9813
+ 7401 0
+ 323 11
= 9815 9816
all 9817
spec 26 69 484
spec 9818 70 9819
spec 9814 20 9820
subst 9796 9798 9748 9811 9821
= 9791 6363
refl 9789
law 9824
subst 9823 68 71 484 9825
subst 9792 9793 9748 9822 9826
mulS 20 11
law 9828
subst 9788 9789 9748 9827 9829
= 9783 354
addS 8 0
law 9832
refl 9746
law 9834
subst 9831 8893 12 9833 9835
subst 9784 9785 9748 9830 9836
intro 9837
gen 9838
mp 9751 9782 9839
gen 9840
gen 9841
mp 75 9745 9842
intro 9843
* 8 173
* 173 8
= 9845 9846
imp 65 9847
all 9848
= 6369 51
ind 65
= 8201 0
= 0 619
refl 51
law 9854
subst 9853 51 1 1794 9855
mul0 0
law 9857
subst 9852 1 51 9856 9858
mp 9850 9851 9859
* 20 9
= 9861 0
+ 59 8
+ 69 20
= 9864 0
+ 64 8
* 9 20
= 0 9867
spec 62 0 484
spec 61 8 9869
refl 9846
law 9871
subst 9868 9846 9866 9870 9872
= 9864 45
refl 9863
law 9875
subst 9874 59 64 484 9876
subst 9865 9866 9846 9873 9877
mulS 8 0
law 9879
subst 9862 9863 9846 9878 9880
intro 9881
gen 9882
mp 9849 9860 9883
gen 9884
mp 67 9844 9885
intro 9886
* 9 173
+ 9845 173
= 9888 9889
imp 61 9890
all 9891
+ 6369 1
= 8424 9893
ind 61
= 8428 0
+ 8201 1
= 0 9897
add0 6369
law 9899
refl 9893
law 9901
subst 9898 9893 6369 9900 9902
= 0 8201
refl 6369
law 9905
subst 9904 6369 1 9858 9906
subst 2060 6369 9893 9903 9907
subst 9896 1 9893 9908 8432
mp 9894 9895 9909
* 148 9
= 9911 0
+ 7586 148
= 9913 0
+ 60 9
+ 69 8
+ 9916 148
= 9917 0
+ 60 8
s 9919
+ 9916 20
s 9921
= 9922 0
+ 9863 0
s 9924
+ 9864 8
s 9926
= 9927 0
+ 9863 173
+ 9864 9
= 9930 593
= 0 9861
refl 9845
law 9933
subst 9932 9845 9863 9880 9934
refl 9929
law 9936
subst 9931 9863 9845 9935 9937
= 0 9930
addS 9863 0
law 9940
subst 9939 9929 9925 9941 9937
subst 9928 9929 9889 9938 9942
= 9922 173
+ 9916 0
+ 231 8
= 9945 9946
+ 7350 0
+ 257 8
= 9948 9949
all 9950
spec 32 59 484
spec 9951 0 9952
spec 9947 8 9953
refl 9920
law 9955
subst 9944 9919 9924 9954 9956
subst 9923 9925 9889 9943 9957
addS 60 8
law 9959
subst 9918 9920 9889 9958 9960
= 9913 8898
subst 9962 58 60 484 8562
subst 9914 9915 9889 9961 9963
mulS 9 0
law 9965
subst 9912 8560 9889 9964 9966
intro 9967
gen 9968
mp 9892 9910 9969
gen 9970
mp 63 9887 9971
intro 9972
* 54 173
= 9974 173
imp 56 9975
all 9976
* 54 1
= 9978 1
ind 56
mul0 54
law 9981
mp 9979 9980 9982
* 54 9
= 9984 0
+ 605 54
= 9986 0
s 3503
+ 605 1
s 9989
= 9990 0
s 55
s 605
= 9993 173
refl 9992
law 9995
subst 9994 55 0 484 9996
= 9990 173
add0 55
law 9999
refl 9988
law 10001
subst 9998 3503 55 10000 10002
subst 9991 9992 173 9997 10003
addS 55 1
law 10005
subst 9987 9988 173 10004 10006
mulS 54 0
law 10008
subst 9985 3164 173 10007 10009
intro 10010
gen 10011
mp 9977 9983 10012
mp 57 9973 10013
intro 10014
* 1 173
= 10016 1
imp 52 10017
all 10018
* 1 1
= 10020 1
ind 52
mul0 1
law 10023
mp 10021 10022 10024
* 1 9
= 10026 0
+ 619 1
= 10028 0
add0 51
law 10030
subst 10029 51 1 484 10031
mulS 1 0
law 10033
subst 10027 908 1 10032 10034
intro 10035
gen 10036
mp 10019 10025 10037
mp 53 10015 10038
intro 10039
= 102 28
imp 10041 6877
= 117 11
imp 10043 2659
all 10044
spec 43 20 484
spec 10045 8 10046
spec 10042 0 10047
= 9000 0
spec 17 8 6817
subst 10049 16 11 10050 484
subst 2585 45 11 10051 9043
mp 39 10048 10052
intro 10053
gen 10054
gen 10055
gen 10056
mp 50 10040 10057
intro 10058
+ 20 173
= 10060 8893
imp 10061 40
imp 41 10062
all 10063
= 1773 2
imp 10065 93
ind 41
subst 9684 2 0 1452 484
subst 340 1773 0 10068 8913
intro 10069
mp 10066 10067 10070
= 8995 12
inj 28 11
law 10073
+ 101 9
= 10075 0
subst 10076 8893 12 9833 484
= 0 10075
addS 20 0
law 10079
refl 10060
law 10081
subst 10078 10060 8995 10080 10082
subst 8998 10060 12 10077 10083
mp 10072 10074 10084
mp 39 484 10085
intro 10086
intro 10087
gen 10088
mp 10064 10071 10089
gen 10090
gen 10091
mp 44 10059 10092
intro 10093
+ 101 21
= 10095 0
+ 426 8
= 10097 0
+ 6838 0
+ 6839 0
+ 20 102
= 10100 10101
spec 9487 20 9488
spec 10102 0 10103
= 10097 16
spec 9011 8 9012
refl 22
law 10107
subst 10105 21 6838 10106 10108
subst 10098 10099 34 10104 10109
= 0 10097
+ 101 28
= 2853 10112
= 9612 9529
all 10114
spec 26 20 484
spec 10115 8 10116
spec 10113 0 10117
subst 10111 22 23 10118 10108
subst 10096 22 34 10110 10119
gen 10120
gen 10121
gen 10122
mp 38 10094 10123
intro 10124
+ 20 16
= 0 533
spec 10115 0 10116
spec 9486 8 10128
refl 29
law 10130
subst 10127 29 10126 10129 10131
= 10095 102
refl 23
law 10134
subst 10133 11 16 8921 10135
subst 10096 10126 29 10132 10136
subst 10098 23 29 10137 10118
gen 10138
gen 10139
gen 10140
mp 33 10125 10141
intro 10142
+ 21 173
+ 20 8893
= 10144 10145
imp 24 10146
all 10147
+ 11 1
+ 8 2
= 10149 10150
ind 24
+ 21 1
= 10153 0
= 21 28
= 0 1773
refl 2
law 10157
subst 10156 2 0 1452 10158
refl 11
law 10160
subst 10155 0 2 10159 10161
add0 11
law 10163
subst 10154 11 10150 10162 10164
mp 10151 10152 10165
+ 426 9
= 10167 0
s 22
s 10097
= 10170 0
s 23
s 10095
= 10173 0
+ 20 12
+ 101 9786
= 10176 102
= 0 8906
subst 10178 8893 12 9833 8968
refl 10175
law 10180
subst 10177 12 8893 10179 10181
= 0 10176
addS 20 11
law 10184
subst 10183 10175 10172 10185 10181
subst 10174 10175 10145 10182 10186
= 10170 173
refl 10169
law 10189
subst 10188 22 23 484 10190
subst 10171 10172 10145 10187 10191
addS 21 0
law 10193
subst 10168 10169 10145 10192 10194
intro 10195
gen 10196
mp 10148 10166 10197
gen 10198
gen 10199
mp 27 10143 10200
intro 10201
+ 173 8
= 8893 10203
imp 17 10204
all 10205
= 2 5
ind 17
= 0 1767
refl 5
law 10210
subst 10209 5 0 6801 10211
subst 9682 0 5 10212 1452
mp 10207 10208 10213
= 9786 0
s 16
+ 9 20
= 0 10217
spec 14 0 484
spec 13 8 10219
refl 10203
law 10221
subst 10218 10203 10216 10220 10222
= 9786 173
refl 12
law 10225
subst 10224 11 16 484 10226
subst 10215 10216 10203 10223 10227
subst 8907 12 10203 10228 9833
intro 10229
gen 10230
mp 10206 10214 10231
gen 10232
mp 19 10202 10233
intro 10234
+ 9 173
s 8893
= 10236 10237
imp 13 10238
all 10239
+ 173 1
= 10241 6822
ind 13
+ 9 1
= 10244 0
subst 8847 0 2 10159 8869
add0 173
law 10247
subst 10245 173 6822 10246 10248
mp 10242 10243 10249
+ 148 9
= 10251 0
s 10
s 8908
= 10254 0
s 12
s 9786
= 10257 173
refl 10256
law 10259
subst 10258 12 8893 10179 10260
= 10254 173
refl 10253
law 10263
subst 10262 10 12 484 10264
subst 10255 10256 10237 10261 10265
addS 9 0
law 10267
subst 10252 10253 10237 10266 10268
intro 10269
gen 10270
mp 10240 10250 10271
gen 10272
mp 15 10235 10273
intro 10274
+ 1 173
= 10276 173
imp 6 10277
all 10278
ind 6
mp 906 10280 1458
+ 1 9
= 10282 0
s 5
s 1767
= 10285 173
refl 10284
law 10287
subst 10286 5 0 484 10288
addS 1 0
law 10290
subst 10283 10284 173 10289 10291
intro 10292
gen 10293
mp 10279 10281 10294
mp 7 10275 10295
intro 10296
gen 1452
mp 4 10297 10298"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n3) = n1))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n4) = n2))))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))))) :=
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
