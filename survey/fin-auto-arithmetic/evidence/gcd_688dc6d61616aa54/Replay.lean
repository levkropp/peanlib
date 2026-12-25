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
= 5 1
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
= 25 1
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
= 9 0
imp 37 13
all 38
imp 39 13
= 9 17
imp 40 41
+ 0 8
= 43 2
imp 44 13
all 45
imp 46 13
= 8 1
imp 47 48
imp 49 13
imp 42 50
imp 51 13
s 0
+ 53 8
= 54 11
imp 55 13
all 56
imp 57 13
= 17 5
imp 59 13
s 5
+ 61 8
= 62 0
imp 63 13
all 64
imp 65 13
imp 60 66
imp 58 67
imp 52 68
imp 36 69
all 70
all 71
all 72
all 73"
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
= 382 1
imp 439 83
all 440
imp 441 83
imp 442 83
imp 291 443
imp 444 83
imp 278 445
imp 446 83
imp 274 447
imp 448 83
imp 449 171
all 450
all 451
+ 101 20
= 453 11
imp 340 454
imp 339 455
all 456
all 457
all 458
all 459
= 173 196
all 461
* 1 20
+ 463 0
= 8 464
imp 93 465
all 466
all 467
all 468
v n6
+ 470 297
= 471 20
+ 116 101
= 473 8
* 470 0
+ 475 116
* 297 0
+ 477 101
+ 476 478
= 479 382
imp 474 480
imp 472 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
= 5 20
imp 490 83
all 491
imp 492 83
imp 493 88
= 28 1
imp 495 83
all 496
imp 497 83
imp 498 171
imp 499 83
imp 494 500
imp 501 83
= 0 8
imp 502 503
all 504
all 505
imp 166 83
imp 507 184
all 508
all 509
+ 116 54
= 196 511
imp 512 83
all 513
imp 514 83
imp 515 246
+ 101 54
= 517 1
imp 518 246
= 149 511
imp 520 83
all 521
imp 522 83
* 511 0
+ 524 20
= 525 1
imp 526 83
all 527
imp 528 83
imp 529 83
imp 523 530
imp 531 83
imp 515 532
imp 251 275
= 102 54
imp 535 83
all 536
imp 537 83
imp 538 171
hyp
= 149 116
imp 541 83
all 542
imp 543 83
= 101 20
= 5 101
imp 546 83
all 547
imp 548 83
+ 1 101
= 550 20
imp 549 551
= 102 1
imp 553 83
all 554
imp 555 83
= 101 1
imp 556 557
imp 558 83
imp 552 559
imp 560 83
= 5 116
imp 562 83
all 563
imp 564 83
imp 565 546
= 117 1
imp 567 83
all 568
imp 569 83
imp 570 171
imp 571 83
imp 566 572
imp 573 83
imp 574 352
spec 505 20 540
spec 575 101 576
= 117 20
imp 578 83
all 579
imp 580 83
+ 297 54
= 196 582
imp 583 83
all 584
imp 585 83
imp 586 83
+ 582 0
= 588 1
imp 589 83
all 590
imp 591 83
+ 1 116
= 102 593
imp 594 83
all 595
imp 596 83
+ 593 0
= 598 101
imp 599 83
all 600
imp 601 83
+ 1 297
+ 603 0
= 604 8
imp 605 83
all 606
imp 607 83
= 11 603
imp 609 83
all 610
imp 611 83
= 593 0
imp 612 613
imp 608 614
spec 194 550 540
spec 615 20 616
= 318 593
imp 618 83
all 619
imp 620 83
imp 621 83
= 296 8
imp 623 83
all 624
imp 625 83
imp 626 83
= 11 116
imp 628 83
all 629
imp 630 83
imp 627 631
spec 509 20 540
spec 632 550 633
= 196 1
imp 635 83
all 636
imp 637 83
spec 161 1 540
+ 470 54
= 196 640
imp 641 83
all 642
imp 643 83
+ 640 0
= 645 8
imp 646 83
all 647
imp 648 83
imp 649 200
imp 644 650
imp 97 200
imp 278 652
all 653
spec 114 54 540
spec 654 511 655
spec 651 1 656
+ 54 116
= 658 511
spec 584 116 540
+ 54 297
= 661 0
* 1 8
* 1 101
* 54 116
+ 665 54
+ 664 666
+ 463 667
+ 663 668
+ 51 669
= 0 582
= 582 0
+ 665 1
+ 664 673
+ 463 674
+ 663 675
+ 51 676
* 1 116
+ 678 54
+ 664 679
+ 463 680
+ 663 681
+ 51 682
+ 677 683
+ 676 682
= 685 669
+ 1 1
= 687 1
* 54 297
+ 689 1
+ 678 690
+ 664 691
+ 463 692
* 1 297
+ 694 54
+ 678 695
+ 664 696
+ 463 697
+ 693 698
+ 689 54
+ 678 700
+ 664 701
+ 463 702
= 699 703
+ 51 693
+ 51 698
+ 705 706
+ 51 703
= 707 708
imp 704 709
imp 688 710
* 54 470
+ 712 1
+ 694 713
+ 678 714
+ 664 715
* 1 470
+ 717 54
+ 694 718
+ 678 719
+ 664 720
+ 716 721
= 722 8
+ 51 716
+ 51 721
+ 724 725
+ 51 8
= 726 727
imp 723 728
imp 688 729
all 730
= 687 20
v n7
* 54 733
+ 734 1
+ 717 735
+ 694 736
+ 678 737
* 1 733
+ 739 54
+ 717 740
+ 694 741
+ 678 742
+ 738 743
= 744 8
+ 51 738
+ 51 743
+ 746 747
= 748 382
imp 745 749
imp 732 750
all 751
all 752
v n8
* 54 754
+ 755 1
+ 739 756
+ 717 757
+ 694 758
+ 759 101
= 760 8
+ 51 759
+ 51 101
+ 762 763
= 764 382
imp 761 765
imp 732 766
all 767
all 768
all 769
+ 51 116
+ 771 763
= 772 382
imp 474 773
imp 732 774
all 775
all 776
all 777
all 778
= 603 20
+ 771 478
= 781 382
imp 474 782
imp 780 783
all 784
all 785
all 786
all 787
all 788
spec 488 1 540
spec 789 1 790
spec 779 676 791
spec 770 682 792
spec 753 1 793
spec 731 669 794
spec 711 0 795
spec 3 1 540
mp 688 796 797
+ 675 681
= 799 668
+ 692 697
= 801 702
+ 51 692
+ 51 697
+ 803 804
+ 51 702
= 805 806
imp 802 807
imp 688 808
+ 715 720
= 810 8
+ 51 715
+ 51 720
+ 812 813
= 814 727
imp 811 815
imp 688 816
all 817
+ 737 742
= 819 8
+ 51 737
+ 51 742
+ 821 822
= 823 382
imp 820 824
imp 732 825
all 826
all 827
+ 758 101
= 829 8
+ 51 758
+ 831 763
= 832 382
imp 830 833
imp 732 834
all 835
all 836
all 837
spec 779 675 791
spec 838 681 839
spec 828 1 840
spec 818 668 841
spec 809 8 842
mp 688 843 797
+ 674 680
= 845 667
+ 691 696
= 847 701
+ 51 691
+ 51 696
+ 849 850
+ 51 701
= 851 852
imp 848 853
imp 688 854
+ 714 719
= 856 8
+ 51 714
+ 51 719
+ 858 859
= 860 727
imp 857 861
imp 688 862
all 863
+ 736 741
= 865 8
+ 51 736
+ 51 741
+ 867 868
= 869 382
imp 866 870
imp 732 871
all 872
all 873
+ 757 101
= 875 8
+ 51 757
+ 877 763
= 878 382
imp 876 879
imp 732 880
all 881
all 882
all 883
spec 779 674 791
spec 884 680 885
spec 874 1 886
spec 864 667 887
spec 855 20 888
mp 688 889 797
+ 673 679
= 891 666
+ 690 695
= 893 700
+ 51 690
+ 51 695
+ 895 896
+ 51 700
= 897 898
imp 894 899
imp 688 900
+ 713 718
= 902 8
+ 51 713
+ 51 718
+ 904 905
= 906 727
imp 903 907
imp 688 908
all 909
+ 735 740
= 911 8
+ 51 735
+ 51 740
+ 913 914
= 915 382
imp 912 916
imp 732 917
all 918
all 919
+ 756 101
= 921 8
+ 51 756
+ 923 763
= 924 382
imp 922 925
imp 732 926
all 927
all 928
all 929
spec 779 673 791
spec 930 679 931
spec 920 1 932
spec 910 666 933
spec 901 101 934
mp 688 935 797
+ 1 54
= 937 54
+ 54 1
= 939 54
+ 55 1
+ 51 54
+ 941 942
+ 55 54
= 943 944
imp 938 945
imp 940 946
= 937 8
+ 55 8
= 943 949
imp 948 950
imp 940 951
all 952
= 939 20
= 943 382
imp 948 955
imp 954 956
all 957
all 958
= 550 8
+ 941 763
= 961 382
imp 960 962
imp 954 963
all 964
all 965
all 966
+ 55 116
+ 968 763
= 969 382
imp 474 970
imp 954 971
all 972
all 973
all 974
all 975
= 661 20
+ 968 478
= 978 382
imp 474 979
imp 977 980
all 981
all 982
all 983
all 984
all 985
spec 488 54 540
spec 986 1 987
spec 976 1 988
spec 967 54 989
spec 959 54 990
spec 953 54 991
spec 947 116 992
spec 3 54 540
mp 940 993 994
spec 6 54 540
mp 938 995 996
mp 892 936 997
mp 846 890 998
mp 800 844 999
mp 686 798 1000
= 54 683
= 116 677
+ 663 693
= 297 1004
= 54 0
+ 1004 0
= 582 1007
imp 1006 1008
imp 1005 1009
= 470 8
= 640 11
imp 1006 1012
imp 1011 1013
all 1014
= 733 8
+ 733 20
= 1017 11
imp 340 1018
imp 1016 1019
all 1020
all 1021
spec 459 116 540
spec 1022 54 1023
spec 1015 677 1024
spec 1010 683 1025
= 0 1004
= 1004 0
spec 6 116 540
+ 1 676
+ 1 693
= 1031 5
= 693 0
+ 1 675
+ 1 692
= 1035 5
= 692 0
+ 1 674
+ 1 691
= 1039 5
= 691 0
+ 1 673
+ 1 690
= 1043 5
= 690 0
+ 116 1
add0 116
law 1047
= 690 2
spec 56 116 540
refl 673
law 1051
subst 1049 665 116 1050 1052
subst 1045 1046 116 1048 1053
refl 1042
law 1055
subst 1044 673 116 1054 1056
+ 0 690
= 691 1058
spec 52 101 540
refl 674
law 1061
subst 1059 664 1 1060 1062
subst 1041 1042 593 1057 1063
subst 1041 593 116 1029 1064
refl 1038
law 1066
subst 1040 674 116 1065 1067
+ 0 691
= 692 1069
spec 52 20 540
refl 675
law 1072
subst 1070 463 1 1071 1073
subst 1037 1038 593 1068 1074
subst 1037 593 116 1029 1075
refl 1034
law 1077
subst 1036 675 116 1076 1078
+ 0 692
= 693 1080
spec 52 8 540
refl 676
law 1083
subst 1081 663 1 1082 1084
subst 1033 1034 593 1079 1085
subst 1033 593 116 1029 1086
refl 1030
law 1088
subst 1032 676 116 1087 1089
+ 0 693
= 1004 1091
spec 52 0 540
refl 677
law 1094
subst 1092 51 1 1093 1095
subst 1028 1030 593 1090 1096
subst 1028 593 116 1029 1097
subst 1027 677 116 1098 1095
mp 1003 1026 1099
= 54 682
+ 663 0
= 54 1102
imp 1006 1103
spec 468 0 540
spec 467 54 1105
spec 1104 682 1106
= 54 681
= 54 464
imp 1006 1109
+ 664 0
= 8 1111
imp 93 1112
all 1113
spec 468 8 540
spec 1114 54 1115
spec 1110 681 1116
= 54 680
= 54 1111
imp 1006 1119
+ 678 0
= 8 1121
imp 93 1122
all 1123
spec 468 20 540
spec 1124 54 1125
spec 1120 680 1126
= 54 679
= 54 1121
imp 1006 1129
+ 694 0
= 8 1131
imp 93 1132
all 1133
spec 468 101 540
spec 1134 54 1135
spec 1130 679 1136
= 54 54
= 54 1131
imp 1006 1139
+ 717 0
= 8 1141
imp 93 1142
all 1143
spec 468 116 540
spec 1144 54 1145
spec 1140 54 1146
refl 54
law 1148
mp 1138 1147 1149
mp 1128 1137 1150
mp 1118 1127 1151
mp 1108 1117 1152
mp 1101 1107 1153
mp 1002 1100 1154
subst 672 684 670 1001 1155
refl 511
law 1157
subst 671 511 670 1156 1158
+ 683 677
+ 682 676
= 1161 669
+ 698 693
= 1163 703
+ 706 705
= 1165 708
imp 1164 1166
imp 688 1167
+ 721 716
= 1169 8
+ 725 724
= 1171 727
imp 1170 1172
imp 688 1173
all 1174
+ 743 738
= 1176 8
+ 747 746
= 1178 382
imp 1177 1179
imp 732 1180
all 1181
all 1182
* 1 754
+ 1184 54
+ 739 1185
+ 717 1186
+ 694 1187
+ 1188 101
= 1189 8
+ 51 1188
+ 1191 763
= 1192 382
imp 1190 1193
imp 732 1194
all 1195
all 1196
all 1197
spec 779 682 791
spec 1198 676 1199
spec 1183 1 1200
spec 1175 669 1201
spec 1168 0 1202
mp 688 1203 797
+ 681 675
= 1205 668
+ 697 692
= 1207 702
+ 804 803
= 1209 806
imp 1208 1210
imp 688 1211
+ 720 715
= 1213 8
+ 813 812
= 1215 727
imp 1214 1216
imp 688 1217
all 1218
+ 742 737
= 1220 8
+ 822 821
= 1222 382
imp 1221 1223
imp 732 1224
all 1225
all 1226
+ 1187 101
= 1228 8
+ 51 1187
+ 1230 763
= 1231 382
imp 1229 1232
imp 732 1233
all 1234
all 1235
all 1236
spec 779 681 791
spec 1237 675 1238
spec 1227 1 1239
spec 1219 668 1240
spec 1212 8 1241
mp 688 1242 797
+ 680 674
= 1244 667
+ 696 691
= 1246 701
+ 850 849
= 1248 852
imp 1247 1249
imp 688 1250
+ 719 714
= 1252 8
+ 859 858
= 1254 727
imp 1253 1255
imp 688 1256
all 1257
+ 741 736
= 1259 8
+ 868 867
= 1261 382
imp 1260 1262
imp 732 1263
all 1264
all 1265
+ 1186 101
= 1267 8
+ 51 1186
+ 1269 763
= 1270 382
imp 1268 1271
imp 732 1272
all 1273
all 1274
all 1275
spec 779 680 791
spec 1276 674 1277
spec 1266 1 1278
spec 1258 667 1279
spec 1251 20 1280
mp 688 1281 797
+ 679 673
= 1283 666
+ 695 690
= 1285 700
+ 896 895
= 1287 898
imp 1286 1288
imp 688 1289
+ 718 713
= 1291 8
+ 905 904
= 1293 727
imp 1292 1294
imp 688 1295
all 1296
+ 740 735
= 1298 8
+ 914 913
= 1300 382
imp 1299 1301
imp 732 1302
all 1303
all 1304
+ 1185 101
= 1306 8
+ 51 1185
+ 1308 763
= 1309 382
imp 1307 1310
imp 732 1311
all 1312
all 1313
all 1314
spec 779 679 791
spec 1315 673 1316
spec 1305 1 1317
spec 1297 666 1318
spec 1290 101 1319
mp 688 1320 797
+ 942 941
= 1322 944
imp 940 1323
imp 938 1324
= 939 8
= 1322 949
imp 1326 1327
imp 938 1328
all 1329
= 937 20
= 1322 382
imp 1326 1332
imp 1331 1333
all 1334
all 1335
+ 54 101
= 1337 8
+ 55 101
+ 942 1339
= 1340 382
imp 1338 1341
imp 1331 1342
all 1343
all 1344
all 1345
+ 771 1339
= 1347 382
imp 474 1348
imp 1331 1349
all 1350
all 1351
all 1352
all 1353
spec 789 54 790
spec 1354 54 1355
spec 1346 1 1356
spec 1336 54 1357
spec 1330 54 1358
spec 1325 116 1359
mp 938 1360 996
mp 940 1361 994
mp 1284 1321 1362
mp 1245 1282 1363
mp 1206 1243 1364
mp 1162 1204 1365
+ 663 698
= 54 1367
= 297 0
+ 1367 0
= 661 1370
imp 1369 1371
imp 1368 1372
= 54 8
= 470 0
+ 54 470
= 1376 11
imp 1375 1377
imp 1374 1378
all 1379
+ 54 20
= 1381 11
imp 340 1382
imp 1374 1383
all 1384
all 1385
spec 459 54 540
spec 1386 116 1387
spec 1380 683 1388
spec 1373 677 1389
= 939 0
+ 678 1
+ 664 1392
+ 463 1393
+ 663 1394
+ 51 1395
+ 683 1396
+ 682 1395
= 1398 682
+ 694 1
+ 678 1400
+ 664 1401
+ 463 1402
+ 698 1403
= 1404 698
+ 51 1403
+ 706 1406
= 1407 706
imp 1405 1408
imp 688 1409
+ 717 1
+ 694 1411
+ 678 1412
+ 664 1413
+ 721 1414
= 1415 8
+ 51 1414
+ 725 1417
= 1418 727
imp 1416 1419
imp 688 1420
all 1421
+ 739 1
+ 717 1423
+ 694 1424
+ 678 1425
+ 743 1426
= 1427 8
+ 51 1426
+ 747 1429
= 1430 382
imp 1428 1431
imp 732 1432
all 1433
all 1434
spec 1198 1395 1199
spec 1435 1 1436
spec 1422 682 1437
spec 1410 0 1438
mp 688 1439 797
+ 681 1394
= 1441 681
+ 697 1402
= 1443 697
+ 51 1402
+ 804 1445
= 1446 804
imp 1444 1447
imp 688 1448
+ 720 1413
= 1450 8
+ 51 1413
+ 813 1452
= 1453 727
imp 1451 1454
imp 688 1455
all 1456
+ 742 1425
= 1458 8
+ 51 1425
+ 822 1460
= 1461 382
imp 1459 1462
imp 732 1463
all 1464
all 1465
spec 1237 1394 1238
spec 1466 1 1467
spec 1457 681 1468
spec 1449 8 1469
mp 688 1470 797
+ 680 1393
= 1472 680
+ 696 1401
= 1474 696
+ 51 1401
+ 850 1476
= 1477 850
imp 1475 1478
imp 688 1479
+ 719 1412
= 1481 8
+ 51 1412
+ 859 1483
= 1484 727
imp 1482 1485
imp 688 1486
all 1487
+ 741 1424
= 1489 8
+ 51 1424
+ 868 1491
= 1492 382
imp 1490 1493
imp 732 1494
all 1495
all 1496
spec 1276 1393 1277
spec 1497 1 1498
spec 1488 680 1499
spec 1480 20 1500
mp 688 1501 797
+ 679 1392
= 1503 679
+ 695 1400
= 1505 695
+ 51 1400
+ 896 1507
= 1508 896
imp 1506 1509
imp 688 1510
+ 718 1411
= 1512 8
+ 51 1411
+ 905 1514
= 1515 727
imp 1513 1516
imp 688 1517
all 1518
+ 740 1423
= 1520 8
+ 51 1423
+ 914 1522
= 1523 382
imp 1521 1524
imp 732 1525
all 1526
all 1527
spec 1315 1392 1316
spec 1528 1 1529
spec 1519 679 1530
spec 1511 101 1531
mp 688 1532 797
+ 51 1
+ 942 1534
= 1535 942
imp 940 1536
imp 688 1537
= 1535 727
imp 1326 1539
imp 688 1540
all 1541
= 1535 382
imp 1326 1543
imp 732 1544
all 1545
all 1546
+ 942 763
= 1548 382
imp 1338 1549
imp 732 1550
all 1551
all 1552
all 1553
spec 779 54 791
spec 1554 1 1555
spec 1547 1 1556
spec 1542 54 1557
spec 1538 116 1558
mp 688 1559 797
mp 940 1560 994
mp 1504 1533 1561
mp 1473 1502 1562
mp 1442 1471 1563
mp 1399 1440 1564
= 1 1396
= 1 0
= 939 1370
imp 1567 1568
imp 1368 1569
= 939 11
imp 1567 1571
imp 1374 1572
all 1573
spec 1386 1 1387
spec 1574 683 1575
spec 1570 1396 1576
mp 1002 1577 1154
= 1 1395
= 1 1102
imp 1567 1580
spec 467 1 1105
spec 1581 1395 1582
= 1 1394
= 1 464
imp 1567 1585
spec 1114 1 1115
spec 1586 1394 1587
= 1 1393
= 1 1111
imp 1567 1590
spec 1124 1 1125
spec 1591 1393 1592
= 1 1392
= 1 1121
imp 1567 1595
spec 1134 1 1135
spec 1596 1392 1597
= 1 1
= 1 1131
imp 1567 1600
spec 1144 1 1145
spec 1601 1 1602
refl 1
law 1604
mp 1599 1603 1605
mp 1594 1598 1606
mp 1589 1593 1607
mp 1584 1588 1608
mp 1579 1583 1609
mp 1566 1578 1610
subst 1391 1397 683 1565 1611
spec 461 1 540
subst 1006 939 683 1612 1613
mp 1002 1390 1614
mp 1003 1615 1099
subst 662 1160 670 1366 1616
subst 662 670 511 1159 1617
mp 659 660 1618
intro 1619
mp 586 657 1620
mp 592 1621 540
mp 638 639 1622
intro 1623
mp 622 634 1624
mp 602 617 1625
s 593
+ 1627 0
= 1628 101
imp 1629 83
all 1630
imp 1631 83
imp 1632 83
s 603
+ 1634 0
= 1635 8
imp 1636 83
all 1637
imp 1638 83
imp 1639 83
imp 1640 612
spec 509 550 540
spec 1641 20 1642
mp 1633 1643 1624
mp 597 1626 1644
intro 1645
imp 200 83
= 11 1
imp 1648 83
all 1649
imp 1650 83
imp 1647 1651
spec 509 1 540
spec 1652 511 1653
mp 587 1654 540
mp 592 1646 1655
mp 551 540 1656
intro 1657
= 511 1
imp 1659 83
= 196 116
imp 1661 83
all 1662
imp 1663 83
imp 1664 83
= 296 54
imp 1666 83
all 1667
imp 1668 83
+ 54 593
s 1670
+ 1671 0
= 1672 1670
imp 1673 83
all 1674
imp 1675 83
+ 54 550
spec 161 1677 540
+ 295 208
+ 1679 0
= 1680 1670
imp 1681 83
all 1682
imp 1683 83
= 1672 1679
imp 1685 83
all 1686
imp 1687 83
+ 54 603
s 1689
+ 1690 0
+ 298 295
= 1691 1692
imp 1693 83
all 1694
imp 1695 83
+ 1692 0
= 1697 8
imp 1698 83
all 1699
imp 1700 83
= 1691 8
imp 1702 83
all 1703
imp 1704 83
imp 1701 1705
imp 1696 1706
+ 1 470
+ 54 1708
s 1709
+ 1710 0
= 1711 20
imp 1712 83
all 1713
imp 1714 83
= 1711 8
imp 1716 83
all 1717
imp 1718 83
imp 97 1719
imp 1715 1720
all 1721
+ 208 148
s 1677
spec 114 1724 540
spec 1722 1723 1725
spec 1707 1677 1726
+ 1724 20
= 1728 1723
spec 1686 20 540
+ 1671 101
= 1731 0
* 54 20
* 54 101
s 54
+ 678 1735
+ 1734 1736
+ 1733 1737
+ 663 1738
+ 51 1739
= 0 1679
= 1679 0
+ 1734 679
+ 463 1743
+ 663 1744
+ 51 1745
+ 1733 680
+ 663 1747
+ 51 1748
+ 1746 1749
+ 1745 1748
= 1751 1739
+ 665 695
+ 664 1753
+ 463 1754
+ 1734 696
+ 463 1756
+ 1755 1757
+ 694 1735
+ 665 1759
+ 1734 1760
+ 463 1761
= 1758 1762
+ 51 1755
+ 51 1757
+ 1764 1765
+ 51 1762
= 1766 1767
imp 1763 1768
imp 688 1769
+ 689 718
+ 678 1771
+ 664 1772
+ 665 719
+ 664 1774
+ 1773 1775
= 1776 8
+ 51 1773
+ 51 1775
+ 1778 1779
= 1780 727
imp 1777 1781
imp 688 1782
all 1783
+ 712 740
+ 694 1785
+ 678 1786
+ 689 741
+ 678 1788
+ 1787 1789
= 1790 8
+ 51 1787
+ 51 1789
+ 1792 1793
= 1794 382
imp 1791 1795
imp 732 1796
all 1797
all 1798
+ 734 1185
+ 717 1800
+ 694 1801
+ 1802 101
= 1803 8
+ 51 1802
+ 1805 763
= 1806 382
imp 1804 1807
imp 732 1808
all 1809
all 1810
all 1811
spec 779 1745 791
spec 1812 1748 1813
spec 1799 1 1814
spec 1784 1739 1815
spec 1770 0 1816
mp 688 1817 797
+ 1744 1747
= 1819 1738
+ 1754 1756
= 1821 1761
+ 51 1754
+ 51 1756
+ 1823 1824
+ 51 1761
= 1825 1826
imp 1822 1827
imp 688 1828
+ 1772 1774
= 1830 8
+ 51 1772
+ 51 1774
+ 1832 1833
= 1834 727
imp 1831 1835
imp 688 1836
all 1837
+ 1786 1788
= 1839 8
+ 51 1786
+ 51 1788
+ 1841 1842
= 1843 382
imp 1840 1844
imp 732 1845
all 1846
all 1847
+ 1801 101
= 1849 8
+ 51 1801
+ 1851 763
= 1852 382
imp 1850 1853
imp 732 1854
all 1855
all 1856
all 1857
spec 779 1744 791
spec 1858 1747 1859
spec 1848 1 1860
spec 1838 1738 1861
spec 1829 8 1862
mp 688 1863 797
+ 1743 680
= 1865 1737
+ 1753 696
= 1867 1760
+ 51 1753
+ 55 696
+ 1869 1870
+ 55 1760
= 1871 1872
imp 1868 1873
imp 938 1874
+ 1771 719
= 1876 8
+ 51 1771
+ 55 719
+ 1878 1879
= 1880 949
imp 1877 1881
imp 938 1882
all 1883
+ 1785 741
= 1885 8
+ 51 1785
+ 55 741
+ 1887 1888
= 1889 382
imp 1886 1890
imp 1331 1891
all 1892
all 1893
+ 1800 101
= 1895 8
+ 51 1800
+ 1897 1339
= 1898 382
imp 1896 1899
imp 1331 1900
all 1901
all 1902
all 1903
spec 1354 1743 1355
spec 1904 680 1905
spec 1894 54 1906
spec 1884 1737 1907
spec 1875 20 1908
mp 938 1909 996
+ 679 679
= 1911 1736
+ 695 695
= 1913 1759
+ 55 695
+ 1915 896
+ 55 1759
= 1916 1917
imp 1914 1918
imp 940 1919
+ 718 718
= 1921 8
+ 55 718
+ 1923 905
= 1924 949
imp 1922 1925
imp 940 1926
all 1927
+ 740 740
= 1929 8
+ 55 740
+ 1931 914
= 1932 382
imp 1930 1933
imp 954 1934
all 1935
all 1936
+ 55 1185
+ 1938 763
= 1939 382
imp 1307 1940
imp 954 1941
all 1942
all 1943
all 1944
spec 976 679 988
spec 1945 679 1946
spec 1937 54 1947
spec 1928 1736 1948
spec 1920 101 1949
mp 940 1950 994
+ 54 54
= 1952 1735
+ 942 942
+ 51 1735
= 1954 1955
imp 1953 1956
imp 688 1957
= 1952 8
= 1954 727
imp 1959 1960
imp 688 1961
all 1962
= 1954 382
imp 1959 1964
imp 732 1965
all 1966
all 1967
spec 1554 54 1555
spec 1968 1 1969
spec 1963 1735 1970
spec 1958 116 1971
mp 688 1972 797
= 1952 0
s 939
= 1975 173
refl 1975
law 1977
subst 1976 939 54 994 1978
addS 54 1
law 1980
subst 1974 1975 1735 1979 1981
mp 1953 1973 1982
mp 1912 1951 1983
mp 1866 1910 1984
mp 1820 1864 1985
mp 1752 1818 1986
= 148 1749
= 208 1746
+ 663 1755
= 295 1990
= 208 0
+ 1990 0
= 1679 1993
imp 1992 1994
imp 1991 1995
= 298 8
= 295 0
= 1692 11
imp 1998 1999
imp 1997 2000
all 2001
s 470
= 2003 8
+ 2003 20
= 2005 11
imp 340 2006
imp 2004 2007
all 2008
all 2009
spec 459 208 540
spec 2010 148 2011
spec 2002 1746 2012
spec 1996 1749 2013
= 658 0
+ 1734 1392
+ 463 2016
+ 663 2017
+ 51 2018
+ 683 2019
+ 682 2018
= 2021 1745
+ 665 1400
+ 664 2023
+ 463 2024
+ 698 2025
= 2026 1755
+ 51 2025
+ 706 2028
= 2029 1764
imp 2027 2030
imp 688 2031
+ 689 1411
+ 678 2033
+ 664 2034
+ 721 2035
= 2036 8
+ 51 2035
+ 725 2038
= 2039 727
imp 2037 2040
imp 688 2041
all 2042
+ 712 1423
+ 694 2044
+ 678 2045
+ 743 2046
= 2047 8
+ 51 2046
+ 747 2049
= 2050 382
imp 2048 2051
imp 732 2052
all 2053
all 2054
spec 1198 2018 1199
spec 2055 1 2056
spec 2043 1745 2057
spec 2032 0 2058
mp 688 2059 797
+ 681 2017
= 2061 1744
+ 697 2024
= 2063 1754
+ 51 2024
+ 804 2065
= 2066 1823
imp 2064 2067
imp 688 2068
+ 720 2034
= 2070 8
+ 51 2034
+ 813 2072
= 2073 727
imp 2071 2074
imp 688 2075
all 2076
+ 742 2045
= 2078 8
+ 51 2045
+ 822 2080
= 2081 382
imp 2079 2082
imp 732 2083
all 2084
all 2085
spec 1237 2017 1238
spec 2086 1 2087
spec 2077 1744 2088
spec 2069 8 2089
mp 688 2090 797
+ 680 2016
= 2092 1743
+ 696 2023
= 2094 1753
+ 51 2023
+ 850 2096
= 2097 1869
imp 2095 2098
imp 688 2099
+ 719 2033
= 2101 8
+ 51 2033
+ 859 2103
= 2104 727
imp 2102 2105
imp 688 2106
all 2107
+ 741 2044
= 2109 8
+ 51 2044
+ 868 2111
= 2112 382
imp 2110 2113
imp 732 2114
all 2115
all 2116
spec 1276 2016 1277
spec 2117 1 2118
spec 2108 1743 2119
spec 2100 20 2120
mp 688 2121 797
+ 55 1400
+ 896 2123
= 2124 1915
imp 1506 2125
imp 938 2126
+ 55 1411
+ 905 2128
= 2129 949
imp 1513 2130
imp 938 2131
all 2132
+ 55 1423
+ 914 2134
= 2135 382
imp 1521 2136
imp 1331 2137
all 2138
all 2139
+ 1308 1339
= 2141 382
imp 1307 2142
imp 1331 2143
all 2144
all 2145
all 2146
spec 1354 679 1355
spec 2147 1392 2148
spec 2140 54 2149
spec 2133 679 2150
spec 2127 101 2151
mp 938 2152 996
mp 1504 2153 1561
mp 2093 2122 2154
mp 2062 2091 2155
mp 2022 2060 2156
= 101 2019
= 116 0
= 658 1370
imp 2159 2160
imp 1368 2161
= 661 11
imp 1369 2163
imp 1374 2164
all 2165
spec 1386 101 1387
spec 2166 683 2167
spec 2162 2019 2168
mp 1002 2169 1154
+ 663 2025
= 0 2171
= 2171 0
spec 6 101 540
+ 1 2018
+ 1 2025
= 2176 5
= 2025 0
+ 1 2017
+ 1 2024
= 2180 5
= 2024 0
+ 1 2016
+ 1 2023
= 2184 5
= 2023 0
+ 101 1
add0 101
law 2188
+ 101 1392
+ 116 1400
= 2191 117
= 1400 0
add0 1
law 2194
= 1400 2
spec 52 116 540
refl 1392
law 2198
subst 2196 678 1 2197 2199
subst 2193 687 1 2195 2200
refl 2190
law 2202
subst 2192 1392 1 2201 2203
+ 0 1400
= 2023 2205
spec 56 101 540
refl 2016
law 2208
subst 2206 1734 101 2207 2209
subst 2186 2190 2187 2204 2210
subst 2186 2187 101 2189 2211
refl 2183
law 2213
subst 2185 2016 101 2212 2214
+ 0 2023
= 2024 2216
refl 2017
law 2218
subst 2217 463 1 1071 2219
subst 2182 2183 550 2215 2220
subst 2182 550 101 2174 2221
refl 2179
law 2223
subst 2181 2017 101 2222 2224
+ 0 2024
= 2025 2226
refl 2018
law 2228
subst 2227 663 1 1082 2229
subst 2178 2179 550 2225 2230
subst 2178 550 101 2174 2231
refl 2175
law 2233
subst 2177 2018 101 2232 2234
+ 0 2025
= 2171 2236
refl 2019
law 2238
subst 2237 51 1 1093 2239
subst 2173 2175 550 2235 2240
subst 2173 550 101 2174 2241
subst 2172 2019 101 2242 2239
mp 2158 2170 2243
subst 2015 2020 1746 2157 2244
spec 461 101 540
subst 1998 1337 1746 2245 2246
mp 1989 2014 2247
= 1337 0
+ 1733 1393
+ 663 2250
+ 51 2251
+ 683 2252
+ 682 2251
= 2254 1748
+ 1734 1401
+ 463 2256
+ 698 2257
= 2258 1757
+ 51 2257
+ 706 2260
= 2261 1765
imp 2259 2262
imp 688 2263
+ 665 1412
+ 664 2265
+ 721 2266
= 2267 8
+ 51 2266
+ 725 2269
= 2270 727
imp 2268 2271
imp 688 2272
all 2273
+ 689 1424
+ 678 2275
+ 743 2276
= 2277 8
+ 51 2276
+ 747 2279
= 2280 382
imp 2278 2281
imp 732 2282
all 2283
all 2284
spec 1198 2251 1199
spec 2285 1 2286
spec 2274 1748 2287
spec 2264 0 2288
mp 688 2289 797
+ 681 2250
= 2291 1747
+ 697 2256
= 2293 1756
+ 51 2256
+ 804 2295
= 2296 1824
imp 2294 2297
imp 688 2298
+ 720 2265
= 2300 8
+ 51 2265
+ 813 2302
= 2303 727
imp 2301 2304
imp 688 2305
all 2306
+ 742 2275
= 2308 8
+ 51 2275
+ 822 2310
= 2311 382
imp 2309 2312
imp 732 2313
all 2314
all 2315
spec 1237 2250 1238
spec 2316 1 2317
spec 2307 1747 2318
spec 2299 8 2319
mp 688 2320 797
+ 55 1401
+ 850 2322
= 2323 1870
imp 1475 2324
imp 938 2325
+ 55 1412
+ 859 2327
= 2328 949
imp 1482 2329
imp 938 2330
all 2331
+ 55 1424
+ 868 2333
= 2334 382
imp 1490 2335
imp 1331 2336
all 2337
all 2338
+ 1269 1339
= 2340 382
imp 1268 2341
imp 1331 2342
all 2343
all 2344
all 2345
spec 1354 680 1355
spec 2346 1393 2347
spec 2339 54 2348
spec 2332 680 2349
spec 2326 20 2350
mp 938 2351 996
mp 1473 2352 1562
mp 2292 2321 2353
mp 2255 2290 2354
= 20 2252
= 101 0
= 1337 1370
imp 2357 2358
imp 1368 2359
= 658 11
imp 2159 2361
imp 1374 2362
all 2363
spec 1386 20 1387
spec 2364 683 2365
spec 2360 2252 2366
mp 1002 2367 1154
+ 663 2257
= 0 2369
= 2369 0
+ 1 20
spec 6 20 540
+ 1 2251
+ 1 2257
= 2375 5
= 2257 0
+ 1 2250
+ 1 2256
= 2379 5
= 2256 0
+ 20 1
add0 20
law 2383
+ 20 1393
+ 101 1401
= 2386 102
= 1401 0
+ 1 1392
+ 1 1400
= 2390 5
refl 2389
law 2392
subst 2391 1392 1 2201 2393
= 1401 2205
refl 1393
law 2396
subst 2395 664 1 1060 2397
subst 2388 2389 687 2394 2398
subst 2388 687 1 2195 2399
refl 2385
law 2401
subst 2387 1393 1 2400 2402
+ 0 1401
= 2256 2404
spec 56 20 540
refl 2250
law 2407
subst 2405 1733 20 2406 2408
subst 2381 2385 2382 2403 2409
subst 2381 2382 20 2384 2410
refl 2378
law 2412
subst 2380 2250 20 2411 2413
+ 0 2256
= 2257 2415
refl 2251
law 2417
subst 2416 663 1 1082 2418
subst 2377 2378 2372 2414 2419
subst 2377 2372 20 2373 2420
refl 2374
law 2422
subst 2376 2251 20 2421 2423
+ 0 2257
= 2369 2425
refl 2252
law 2427
subst 2426 51 1 1093 2428
subst 2371 2374 2372 2424 2429
subst 2371 2372 20 2373 2430
subst 2370 2252 20 2431 2428
mp 2356 2368 2432
subst 2249 2253 1749 2355 2433
spec 461 20 540
subst 1992 1381 1749 2434 2435
mp 1988 2248 2436
subst 1742 1750 1740 1987 2437
refl 1723
law 2439
subst 1741 1723 1740 2438 2440
+ 463 1737
+ 663 2442
+ 51 2443
+ 2444 2252
+ 2443 2251
= 2446 1739
+ 664 1760
+ 463 2448
+ 2449 2257
= 2450 1762
+ 51 2449
+ 2452 2260
= 2453 1767
imp 2451 2454
imp 688 2455
+ 717 1735
+ 689 2457
+ 678 2458
+ 664 2459
+ 2460 2266
= 2461 8
+ 51 2460
+ 2463 2269
= 2464 727
imp 2462 2465
imp 688 2466
all 2467
+ 739 1735
+ 712 2469
+ 694 2470
+ 678 2471
+ 2472 2276
= 2473 8
+ 51 2472
+ 2475 2279
= 2476 382
imp 2474 2477
imp 732 2478
all 2479
all 2480
+ 1184 1735
+ 734 2482
+ 717 2483
+ 694 2484
+ 2485 101
= 2486 8
+ 51 2485
+ 2488 763
= 2489 382
imp 2487 2490
imp 732 2491
all 2492
all 2493
all 2494
spec 779 2443 791
spec 2495 2251 2496
spec 2481 1 2497
spec 2468 1739 2498
spec 2456 0 2499
mp 688 2500 797
+ 2442 2250
= 2502 1738
+ 2448 2256
= 2504 1761
+ 51 2448
+ 2506 2295
= 2507 1826
imp 2505 2508
imp 688 2509
+ 2459 2265
= 2511 8
+ 51 2459
+ 2513 2302
= 2514 727
imp 2512 2515
imp 688 2516
all 2517
+ 2471 2275
= 2519 8
+ 51 2471
+ 2521 2310
= 2522 382
imp 2520 2523
imp 732 2524
all 2525
all 2526
+ 2484 101
= 2528 8
+ 51 2484
+ 2530 763
= 2531 382
imp 2529 2532
imp 732 2533
all 2534
all 2535
all 2536
spec 779 2442 791
spec 2537 2250 2538
spec 2527 1 2539
spec 2518 1738 2540
spec 2510 8 2541
mp 688 2542 797
+ 1737 1393
= 2544 1737
+ 1760 1401
= 2546 1760
+ 51 1760
+ 2548 2322
= 2549 1872
imp 2547 2550
imp 938 2551
+ 2458 1412
= 2553 8
+ 51 2458
+ 2555 2327
= 2556 949
imp 2554 2557
imp 938 2558
all 2559
+ 2470 1424
= 2561 8
+ 51 2470
+ 2563 2333
= 2564 382
imp 2562 2565
imp 1331 2566
all 2567
all 2568
+ 2483 101
= 2570 8
+ 51 2483
+ 2572 1339
= 2573 382
imp 2571 2574
imp 1331 2575
all 2576
all 2577
all 2578
spec 1354 1737 1355
spec 2579 1393 2580
spec 2569 54 2581
spec 2560 1737 2582
spec 2552 20 2583
mp 938 2584 996
+ 1736 1392
= 2586 1736
+ 1759 1400
= 2588 1759
+ 1917 1507
= 2590 1917
imp 2589 2591
imp 940 2592
+ 2457 1411
= 2594 8
+ 55 2457
+ 2596 1514
= 2597 949
imp 2595 2598
imp 940 2599
all 2600
+ 2469 1423
= 2602 8
+ 55 2469
+ 2604 1522
= 2605 382
imp 2603 2606
imp 954 2607
all 2608
all 2609
+ 2482 101
= 2611 8
+ 55 2482
+ 2613 763
= 2614 382
imp 2612 2615
imp 954 2616
all 2617
all 2618
all 2619
spec 976 1736 988
spec 2620 1392 2621
spec 2610 54 2622
spec 2601 1736 2623
spec 2593 101 2624
mp 940 2625 994
+ 1735 1
= 2627 1735
+ 1955 1534
= 2629 1955
imp 2628 2630
imp 688 2631
= 2627 8
= 2629 727
imp 2633 2634
imp 688 2635
all 2636
= 2629 382
imp 2633 2638
imp 732 2639
all 2640
all 2641
+ 1735 101
= 2643 8
+ 1955 763
= 2645 382
imp 2644 2646
imp 732 2647
all 2648
all 2649
all 2650
spec 779 1735 791
spec 2651 1 2652
spec 2642 1 2653
spec 2637 1735 2654
spec 2632 116 2655
mp 688 2656 797
spec 3 1735 540
mp 2628 2657 2658
mp 2587 2626 2659
mp 2545 2585 2660
mp 2503 2543 2661
mp 2447 2501 2662
= 1724 2444
+ 663 2449
= 1671 2665
+ 2665 0
= 1731 2667
imp 2357 2668
imp 2666 2669
= 1690 8
+ 1690 116
= 2672 11
imp 2159 2673
imp 2671 2674
all 2675
= 1710 8
+ 1710 20
= 2678 11
imp 340 2679
imp 2677 2680
all 2681
all 2682
spec 459 1724 540
spec 2683 20 2684
spec 2676 2444 2685
spec 2670 2252 2686
= 1671 0
+ 54 1677
+ 54 1670
= 2690 0
+ 683 1746
+ 682 1745
= 2693 2443
+ 698 1755
= 2695 2449
+ 706 1764
= 2697 2452
imp 2696 2698
imp 688 2699
+ 721 1773
= 2701 8
+ 725 1778
= 2703 727
imp 2702 2704
imp 688 2705
all 2706
+ 743 1787
= 2708 8
+ 747 1792
= 2710 382
imp 2709 2711
imp 732 2712
all 2713
all 2714
spec 1198 1745 1199
spec 2715 1 2716
spec 2707 2443 2717
spec 2700 0 2718
mp 688 2719 797
+ 681 1744
= 2721 2442
+ 697 1754
= 2723 2448
+ 804 1823
= 2725 2506
imp 2724 2726
imp 688 2727
+ 720 1772
= 2729 8
+ 813 1832
= 2731 727
imp 2730 2732
imp 688 2733
all 2734
+ 742 1786
= 2736 8
+ 822 1841
= 2738 382
imp 2737 2739
imp 732 2740
all 2741
all 2742
spec 1237 1744 1238
spec 2743 1 2744
spec 2735 2442 2745
spec 2728 8 2746
mp 688 2747 797
+ 680 1743
= 2749 1737
+ 696 1753
= 2751 1760
+ 850 1869
= 2753 2548
imp 2752 2754
imp 688 2755
+ 719 1771
= 2757 8
+ 859 1878
= 2759 727
imp 2758 2760
imp 688 2761
all 2762
+ 741 1785
= 2764 8
+ 868 1887
= 2766 382
imp 2765 2767
imp 732 2768
all 2769
all 2770
spec 1276 1743 1277
spec 2771 1 2772
spec 2763 1737 2773
spec 2756 20 2774
mp 688 2775 797
+ 896 1915
= 2777 1917
imp 1914 2778
imp 938 2779
+ 905 1923
= 2781 949
imp 1922 2782
imp 938 2783
all 2784
+ 914 1931
= 2786 382
imp 1930 2787
imp 1331 2788
all 2789
all 2790
spec 2147 679 2148
spec 2791 54 2792
spec 2785 1736 2793
spec 2780 101 2794
mp 938 2795 996
mp 1912 2796 1983
mp 2750 2776 2797
mp 2722 2748 2798
mp 2694 2720 2799
= 1677 1746
= 1670 0
= 2690 1370
imp 2802 2803
imp 1368 2804
= 1689 0
+ 54 1689
= 2807 11
imp 2806 2808
imp 1374 2809
all 2810
spec 1386 1677 1387
spec 2811 683 2812
spec 2805 1746 2813
mp 1002 2814 1154
= 550 2019
= 1670 1370
imp 613 2817
imp 1368 2818
= 603 0
= 1689 11
imp 2820 2821
imp 1374 2822
all 2823
spec 1386 550 1387
spec 2824 683 2825
spec 2819 2019 2826
mp 1002 2827 1154
+ 1396 2019
+ 1395 2018
= 2830 2018
+ 1403 2025
= 2832 2025
+ 1406 2028
= 2834 2028
imp 2833 2835
imp 688 2836
+ 1414 2035
= 2838 8
+ 1417 2038
= 2840 727
imp 2839 2841
imp 688 2842
all 2843
+ 1426 2046
= 2845 8
+ 1429 2049
= 2847 382
imp 2846 2848
imp 732 2849
all 2850
all 2851
+ 1184 1
+ 739 2853
+ 717 2854
+ 694 2855
+ 2856 101
= 2857 8
+ 51 2856
+ 2859 763
= 2860 382
imp 2858 2861
imp 732 2862
all 2863
all 2864
all 2865
spec 779 1395 791
spec 2866 2018 2867
spec 2852 1 2868
spec 2844 2018 2869
spec 2837 0 2870
mp 688 2871 797
+ 1394 2017
= 2873 2017
+ 1402 2024
= 2875 2024
+ 1445 2065
= 2877 2065
imp 2876 2878
imp 688 2879
+ 1413 2034
= 2881 8
+ 1452 2072
= 2883 727
imp 2882 2884
imp 688 2885
all 2886
+ 1425 2045
= 2888 8
+ 1460 2080
= 2890 382
imp 2889 2891
imp 732 2892
all 2893
all 2894
+ 2855 101
= 2896 8
+ 51 2855
+ 2898 763
= 2899 382
imp 2897 2900
imp 732 2901
all 2902
all 2903
all 2904
spec 779 1394 791
spec 2905 2017 2906
spec 2895 1 2907
spec 2887 2017 2908
spec 2880 8 2909
mp 688 2910 797
+ 1393 2016
= 2912 2016
+ 1401 2023
= 2914 2023
+ 1476 2096
= 2916 2096
imp 2915 2917
imp 688 2918
+ 1412 2033
= 2920 8
+ 1483 2103
= 2922 727
imp 2921 2923
imp 688 2924
all 2925
+ 1424 2044
= 2927 8
+ 1491 2111
= 2929 382
imp 2928 2930
imp 732 2931
all 2932
all 2933
+ 2854 101
= 2935 8
+ 51 2854
+ 2937 763
= 2938 382
imp 2936 2939
imp 732 2940
all 2941
all 2942
all 2943
spec 779 1393 791
spec 2944 2016 2945
spec 2934 1 2946
spec 2926 2016 2947
spec 2919 20 2948
mp 688 2949 797
+ 1392 1392
= 2951 1392
+ 1400 1400
= 2953 1400
+ 1507 2123
= 2955 2123
imp 2954 2956
imp 938 2957
+ 1411 1411
= 2959 8
+ 1514 2128
= 2961 949
imp 2960 2962
imp 938 2963
all 2964
+ 1423 1423
= 2966 8
+ 1522 2134
= 2968 382
imp 2967 2969
imp 1331 2970
all 2971
all 2972
+ 2853 101
= 2974 8
+ 51 2853
+ 2976 1339
= 2977 382
imp 2975 2978
imp 1331 2979
all 2980
all 2981
all 2982
spec 1354 1392 1355
spec 2983 1392 2984
spec 2973 54 2985
spec 2965 1392 2986
spec 2958 101 2987
mp 938 2988 996
+ 1534 1534
= 2990 1534
imp 688 2991
imp 688 2992
= 687 8
= 2990 727
imp 2994 2995
imp 688 2996
all 2997
= 2990 382
imp 2994 2999
imp 732 3000
all 3001
all 3002
+ 1534 763
= 3004 382
imp 960 3005
imp 732 3006
all 3007
all 3008
all 3009
spec 779 1 791
spec 3010 1 3011
spec 3003 1 3012
spec 2998 1 3013
spec 2993 116 3014
mp 688 3015 797
mp 688 3016 797
mp 2952 2989 3017
mp 2913 2950 3018
mp 2874 2911 3019
mp 2831 2872 3020
+ 663 1403
= 1 3022
+ 3022 0
= 593 3024
imp 2159 3025
imp 3023 3026
= 1 8
= 603 11
imp 1369 3029
imp 3028 3030
all 3031
= 2372 11
imp 340 3033
imp 3028 3034
all 3035
all 3036
spec 459 1 540
spec 3037 101 3038
spec 3032 1396 3039
spec 3027 2019 3040
mp 1566 3041 1610
mp 2158 3042 2243
subst 613 2829 2019 3021 3043
mp 2816 2828 3044
subst 2802 2020 1746 2157 3045
mp 2801 2815 3046
subst 2691 2692 2444 2800 3047
spec 461 1677 540
subst 2688 2689 2444 3048 3049
mp 2664 2687 3050
mp 2356 3051 2432
subst 1732 2445 1740 2663 3052
subst 1732 1740 1723 2441 3053
mp 1729 1730 3054
intro 3055
mp 1688 1727 3056
+ 298 0
= 3058 54
imp 3059 83
all 3060
imp 3061 83
+ 54 8
= 1697 3063
imp 3064 83
all 3065
imp 3066 83
imp 626 3067
imp 3062 3068
+ 2003 0
= 3070 54
imp 3071 83
all 3072
imp 3073 83
+ 2005 0
= 3075 3063
imp 3076 83
all 3077
imp 3078 83
imp 97 3079
imp 3074 3080
all 3081
s 733
+ 3083 0
= 3084 101
imp 3085 83
all 3086
imp 3087 83
+ 3083 20
+ 3089 0
= 3090 124
imp 3091 83
all 3092
imp 3093 83
imp 97 3094
imp 3088 3095
all 3096
all 3097
spec 133 208 540
spec 3098 54 3099
spec 3082 148 3100
spec 3069 550 3101
mp 1669 3102 540
mp 621 3103 540
mp 1684 3057 3104
mp 1676 1678 3105
intro 3106
mp 622 634 3107
mp 602 617 3108
s 550
+ 3110 0
= 3111 550
imp 3112 83
all 3113
imp 3114 83
spec 161 2372 540
+ 101 1627
+ 3117 0
= 3118 550
imp 3119 83
all 3120
imp 3121 83
= 3111 3117
imp 3123 83
all 3124
imp 3125 83
+ 116 1634
= 1628 3127
imp 3128 83
all 3129
imp 3130 83
+ 3127 0
= 3132 8
imp 3133 83
all 3134
imp 3135 83
= 1628 8
imp 3137 83
all 3138
imp 3139 83
imp 3136 3140
imp 3131 3141
= 1635 20
imp 3143 83
all 3144
imp 3145 83
imp 97 1639
imp 3146 3147
all 3148
+ 20 3110
s 2372
spec 114 3151 540
spec 3149 3150 3152
spec 3142 2372 3153
+ 3151 101
= 3155 3150
spec 3124 101 540
+ 3110 116
= 3158 0
+ 1733 1743
+ 663 3160
+ 51 3161
= 0 3117
= 3117 0
+ 2252 1746
+ 2251 1745
= 3166 3161
+ 2257 1755
+ 1734 1753
+ 463 3169
= 3168 3170
+ 2260 1764
+ 51 3170
= 3172 3173
imp 3171 3174
imp 688 3175
+ 2266 1773
= 3177 8
+ 2269 1778
= 3179 727
imp 3178 3180
imp 688 3181
all 3182
+ 2276 1787
= 3184 8
+ 2279 1792
= 3186 382
imp 3185 3187
imp 732 3188
all 3189
all 3190
+ 712 2854
+ 694 3192
+ 3193 101
= 3194 8
+ 51 3193
+ 3196 763
= 3197 382
imp 3195 3198
imp 732 3199
all 3200
all 3201
all 3202
spec 779 2251 791
spec 3203 1745 3204
spec 3191 1 3205
spec 3183 3161 3206
spec 3176 0 3207
mp 688 3208 797
+ 2250 1744
= 3210 3160
+ 2256 1754
= 3212 3169
+ 2295 1823
+ 51 3169
= 3214 3215
imp 3213 3216
imp 688 3217
+ 2265 1772
= 3219 8
+ 2302 1832
= 3221 727
imp 3220 3222
imp 688 3223
all 3224
+ 2275 1786
= 3226 8
+ 2310 1841
= 3228 382
imp 3227 3229
imp 732 3230
all 3231
all 3232
+ 3192 101
= 3234 8
+ 51 3192
+ 3236 763
= 3237 382
imp 3235 3238
imp 732 3239
all 3240
all 3241
all 3242
spec 779 2250 791
spec 3243 1744 3244
spec 3233 1 3245
spec 3225 3160 3246
spec 3218 8 3247
mp 688 3248 797
+ 1393 1743
= 3250 1743
+ 1401 1753
= 3252 1753
+ 2322 1869
+ 55 1753
= 3254 3255
imp 3253 3256
imp 940 3257
+ 1412 1771
= 3259 8
+ 2327 1878
= 3261 949
imp 3260 3262
imp 940 3263
all 3264
+ 1424 1785
= 3266 8
+ 2333 1887
= 3268 382
imp 3267 3269
imp 954 3270
all 3271
all 3272
+ 55 2854
+ 3274 763
= 3275 382
imp 2936 3276
imp 954 3277
all 3278
all 3279
all 3280
spec 976 1393 988
spec 3281 1743 3282
spec 3273 54 3283
spec 3265 1743 3284
spec 3258 20 3285
mp 940 3286 994
+ 1392 679
= 3288 679
+ 1400 695
= 3290 695
+ 1507 1915
= 3292 1915
imp 3291 3293
imp 938 3294
+ 1411 718
= 3296 8
+ 1514 1923
= 3298 949
imp 3297 3299
imp 938 3300
all 3301
+ 1423 740
= 3303 8
+ 1522 1931
= 3305 382
imp 3304 3306
imp 1331 3307
all 3308
all 3309
spec 2983 679 2984
spec 3310 54 3311
spec 3302 679 3312
spec 3295 101 3313
mp 938 3314 996
+ 1534 942
= 3316 942
imp 938 3317
imp 688 3318
= 3316 727
imp 948 3320
imp 688 3321
all 3322
= 3316 382
imp 948 3324
imp 732 3325
all 3326
all 3327
spec 3010 54 3011
spec 3328 1 3329
spec 3323 54 3330
spec 3319 116 3331
mp 688 3332 797
mp 938 3333 996
mp 3289 3315 3334
mp 3251 3287 3335
mp 3211 3249 3336
mp 3167 3209 3337
= 3110 1746
= 101 2369
= 1627 0
+ 2369 0
= 3117 3342
imp 3341 3343
imp 3340 3344
= 116 8
= 1634 0
= 3127 11
imp 3347 3348
imp 3346 3349
all 3350
= 297 8
+ 297 20
= 3353 11
imp 340 3354
imp 3352 3355
all 3356
all 3357
spec 459 20 540
spec 3358 3110 3359
spec 3351 2252 3360
spec 3345 1746 3361
mp 2356 3362 2432
spec 461 550 540
subst 3341 1677 1746 3046 3364
mp 3339 3363 3365
subst 3164 3165 3162 3338 3366
refl 3150
law 3368
subst 3163 3150 3162 3367 3369
+ 1749 2019
+ 1748 2018
= 3372 3161
+ 1757 2025
= 3374 3170
+ 1765 2028
= 3376 3173
imp 3375 3377
imp 688 3378
+ 1775 2035
= 3380 8
+ 1779 2038
= 3382 727
imp 3381 3383
imp 688 3384
all 3385
+ 1789 2046
= 3387 8
+ 1793 2049
= 3389 382
imp 3388 3390
imp 732 3391
all 3392
all 3393
+ 712 1186
+ 694 3395
+ 3396 101
= 3397 8
+ 51 3396
+ 3399 763
= 3400 382
imp 3398 3401
imp 732 3402
all 3403
all 3404
all 3405
spec 779 1748 791
spec 3406 2018 3407
spec 3394 1 3408
spec 3386 3161 3409
spec 3379 0 3410
mp 688 3411 797
+ 1747 2017
= 3413 3160
+ 1756 2024
= 3415 3169
+ 1824 2065
= 3417 3215
imp 3416 3418
imp 688 3419
+ 1774 2034
= 3421 8
+ 1833 2072
= 3423 727
imp 3422 3424
imp 688 3425
all 3426
+ 1788 2045
= 3428 8
+ 1842 2080
= 3430 382
imp 3429 3431
imp 732 3432
all 3433
all 3434
+ 3395 101
= 3436 8
+ 51 3395
+ 3438 763
= 3439 382
imp 3437 3440
imp 732 3441
all 3442
all 3443
all 3444
spec 779 1747 791
spec 3445 2017 3446
spec 3435 1 3447
spec 3427 3160 3448
spec 3420 8 3449
mp 688 3450 797
+ 1870 2096
= 3452 3255
imp 2095 3453
imp 940 3454
+ 1879 2103
= 3456 949
imp 2102 3457
imp 940 3458
all 3459
+ 1888 2111
= 3461 382
imp 2110 3462
imp 954 3463
all 3464
all 3465
+ 55 1186
+ 3467 763
= 3468 382
imp 1268 3469
imp 954 3470
all 3471
all 3472
all 3473
spec 976 680 988
spec 3474 2016 3475
spec 3466 54 3476
spec 3460 1743 3477
spec 3455 20 3478
mp 940 3479 994
mp 2093 3480 2154
mp 3414 3451 3481
mp 3373 3412 3482
= 3151 1749
+ 663 1757
= 3110 3485
+ 3485 0
= 3158 3487
imp 2159 3488
imp 3486 3489
= 1627 8
+ 1627 297
= 3492 11
imp 1369 3493
imp 3491 3494
all 3495
= 1634 8
+ 1634 20
= 3498 11
imp 340 3499
imp 3497 3500
all 3501
all 3502
spec 459 3151 540
spec 3503 101 3504
spec 3496 1749 3505
spec 3490 2019 3506
= 3110 0
+ 54 2372
= 1677 0
= 2372 2252
= 550 0
= 1677 1370
imp 3512 3513
imp 1368 3514
= 1670 11
imp 613 3516
imp 1374 3517
all 3518
spec 1386 2372 1387
spec 3519 683 3520
spec 3515 2252 3521
mp 1002 3522 1154
+ 1396 2252
+ 1395 2251
= 3525 2251
+ 1403 2257
= 3527 2257
+ 1406 2260
= 3529 2260
imp 3528 3530
imp 688 3531
+ 1414 2266
= 3533 8
+ 1417 2269
= 3535 727
imp 3534 3536
imp 688 3537
all 3538
+ 1426 2276
= 3540 8
+ 1429 2279
= 3542 382
imp 3541 3543
imp 732 3544
all 3545
all 3546
spec 2866 2251 2867
spec 3547 1 3548
spec 3539 2251 3549
spec 3532 0 3550
mp 688 3551 797
+ 1394 2250
= 3553 2250
+ 1402 2256
= 3555 2256
+ 1445 2295
= 3557 2295
imp 3556 3558
imp 688 3559
+ 1413 2265
= 3561 8
+ 1452 2302
= 3563 727
imp 3562 3564
imp 688 3565
all 3566
+ 1425 2275
= 3568 8
+ 1460 2310
= 3570 382
imp 3569 3571
imp 732 3572
all 3573
all 3574
spec 2905 2250 2906
spec 3575 1 3576
spec 3567 2250 3577
spec 3560 8 3578
mp 688 3579 797
+ 1393 1393
= 3581 1393
+ 1401 1401
= 3583 1401
+ 1476 2322
= 3585 2322
imp 3584 3586
imp 938 3587
+ 1412 1412
= 3589 8
+ 1483 2327
= 3591 949
imp 3590 3592
imp 938 3593
all 3594
+ 1424 1424
= 3596 8
+ 1491 2333
= 3598 382
imp 3597 3599
imp 1331 3600
all 3601
all 3602
+ 2937 1339
= 3604 382
imp 2936 3605
imp 1331 3606
all 3607
all 3608
all 3609
spec 1354 1393 1355
spec 3610 1393 3611
spec 3603 54 3612
spec 3595 1393 3613
spec 3588 20 3614
mp 938 3615 996
+ 1507 1507
= 3617 1507
imp 2954 3618
imp 688 3619
+ 1514 1514
= 3621 727
imp 2960 3622
imp 688 3623
all 3624
+ 1522 1522
= 3626 382
imp 2967 3627
imp 732 3628
all 3629
all 3630
+ 2976 763
= 3632 382
imp 2975 3633
imp 732 3634
all 3635
all 3636
all 3637
spec 779 1392 791
spec 3638 1392 3639
spec 3631 1 3640
spec 3625 1392 3641
spec 3620 101 3642
mp 688 3643 797
mp 2952 3644 3017
mp 3582 3616 3645
mp 3554 3580 3646
mp 3526 3552 3647
= 550 3024
imp 2357 3649
imp 3023 3650
= 593 11
imp 2159 3652
imp 3028 3653
all 3654
spec 3037 20 3038
spec 3655 1396 3656
spec 3651 2252 3657
mp 1566 3658 1610
mp 2356 3659 2432
subst 3512 3524 2252 3648 3660
mp 3511 3523 3661
subst 3510 2253 1749 2355 3662
spec 461 2372 540
subst 3508 3509 1749 3663 3664
mp 3484 3507 3665
mp 2158 3666 2243
subst 3159 3371 3162 3483 3667
subst 3159 3162 3150 3370 3668
mp 3156 3157 3669
intro 3670
mp 3126 3154 3671
+ 1 8
= 3132 3673
imp 3674 83
all 3675
imp 3676 83
imp 1639 3677
imp 570 3678
+ 297 0
= 3680 1
imp 3681 83
all 3682
imp 3683 83
+ 3353 0
= 3685 3673
imp 3686 83
all 3687
imp 3688 83
imp 97 3689
imp 3684 3690
all 3691
+ 470 0
= 3693 101
imp 3694 83
all 3695
imp 3696 83
+ 470 20
+ 3698 0
= 3699 124
imp 3700 83
all 3701
imp 3702 83
imp 97 3703
imp 3697 3704
all 3705
all 3706
spec 133 20 540
spec 3707 1 3708
spec 3692 3110 3709
spec 3679 20 3710
mp 556 3711 540
mp 1632 3712 540
mp 3122 3672 3713
mp 3115 3116 3714
intro 3715
mp 1633 1643 3716
mp 597 3109 3717
intro 3718
= 10 54
imp 3720 83
all 3721
imp 3722 83
imp 1647 3723
spec 293 54 540
spec 3724 101 3725
mp 1665 3726 540
mp 1669 3719 3727
mp 551 540 3728
intro 3729
= 3063 101
+ 20 116
s 3732
+ 3733 0
= 3734 3732
imp 3735 83
all 3736
imp 3737 83
+ 8 101
spec 161 3739 540
+ 116 1381
+ 3741 0
= 3742 3732
imp 3743 83
all 3744
imp 3745 83
= 3734 3741
imp 3747 83
all 3748
imp 3749 83
+ 101 297
s 3751
+ 3752 0
+ 297 1337
= 3753 3754
imp 3755 83
all 3756
imp 3757 83
+ 3754 0
= 3759 8
imp 3760 83
all 3761
imp 3762 83
= 3753 8
imp 3764 83
all 3765
imp 3766 83
imp 3763 3767
imp 3758 3768
+ 116 470
s 3770
+ 3771 0
= 3772 20
imp 3773 83
all 3774
imp 3775 83
= 3772 8
imp 3777 83
all 3778
imp 3779 83
imp 97 3780
imp 3776 3781
all 3782
+ 101 3063
s 3739
spec 114 3785 540
spec 3783 3784 3786
spec 3769 3739 3787
+ 3785 1
= 3789 3784
spec 3748 1 540
+ 3733 1
= 3792 0
* 54 8
+ 3794 1744
+ 51 3795
= 0 3741
= 3741 0
+ 3794 681
+ 51 3799
+ 2019 3800
+ 2018 3799
= 3802 3795
+ 1733 697
+ 2025 3804
+ 1733 1754
= 3805 3806
+ 51 3804
+ 2028 3808
+ 51 3806
= 3809 3810
imp 3807 3811
imp 688 3812
+ 1734 720
+ 2035 3814
= 3815 8
+ 51 3814
+ 2038 3817
= 3818 727
imp 3816 3819
imp 688 3820
all 3821
+ 665 742
+ 2046 3823
= 3824 8
+ 51 3823
+ 2049 3826
= 3827 382
imp 3825 3828
imp 732 3829
all 3830
all 3831
+ 734 2853
+ 717 3833
+ 694 3834
+ 3835 101
= 3836 8
+ 51 3835
+ 3838 763
= 3839 382
imp 3837 3840
imp 732 3841
all 3842
all 3843
all 3844
spec 779 2018 791
spec 3845 3799 3846
spec 3832 1 3847
spec 3822 3795 3848
spec 3813 0 3849
mp 688 3850 797
+ 2017 681
= 3852 1744
+ 2024 697
= 3854 1754
+ 55 697
+ 2065 3856
+ 55 1754
= 3857 3858
imp 3855 3859
imp 938 3860
+ 2034 720
= 3862 8
+ 55 720
+ 2072 3864
= 3865 949
imp 3863 3866
imp 938 3867
all 3868
+ 2045 742
= 3870 8
+ 55 742
+ 2080 3872
= 3873 382
imp 3871 3874
imp 1331 3875
all 3876
all 3877
+ 3834 101
= 3879 8
+ 51 3834
+ 3881 1339
= 3882 382
imp 3880 3883
imp 1331 3884
all 3885
all 3886
all 3887
spec 1354 2017 1355
spec 3888 681 3889
spec 3878 54 3890
spec 3869 1744 3891
spec 3861 8 3892
mp 938 3893 996
+ 2016 680
= 3895 1743
+ 2023 696
= 3897 1753
+ 2096 850
= 3899 1869
imp 3898 3900
imp 688 3901
+ 2033 719
= 3903 8
+ 2103 859
= 3905 727
imp 3904 3906
imp 688 3907
all 3908
+ 2044 741
= 3910 8
+ 2111 868
= 3912 382
imp 3911 3913
imp 732 3914
all 3915
all 3916
+ 3833 101
= 3918 8
+ 51 3833
+ 3920 763
= 3921 382
imp 3919 3922
imp 732 3923
all 3924
all 3925
all 3926
spec 779 2016 791
spec 3927 680 3928
spec 3917 1 3929
spec 3909 1743 3930
spec 3902 20 3931
mp 688 3932 797
+ 2123 896
= 3934 1915
imp 3291 3935
imp 940 3936
+ 2128 905
= 3938 949
imp 3297 3939
imp 940 3940
all 3941
+ 2134 914
= 3943 382
imp 3304 3944
imp 954 3945
all 3946
all 3947
+ 55 2853
+ 3949 763
= 3950 382
imp 2975 3951
imp 954 3952
all 3953
all 3954
all 3955
spec 976 1392 988
spec 3956 679 3957
spec 3948 54 3958
spec 3942 679 3959
spec 3937 101 3960
mp 940 3961 994
mp 3289 3962 3334
mp 3896 3933 3963
mp 3853 3894 3964
mp 3803 3851 3965
= 3063 3800
= 116 2171
= 1381 0
+ 2171 0
= 3741 3970
imp 3969 3971
imp 3968 3972
= 3754 11
imp 2249 3974
imp 3352 3975
all 3976
= 3698 11
imp 340 3978
imp 1011 3979
all 3980
all 3981
spec 459 101 540
spec 3982 3063 3983
spec 3977 2019 3984
spec 3973 3800 3985
mp 2158 3986 2243
+ 3794 1394
+ 51 3988
+ 683 3989
+ 682 3988
= 3991 3799
+ 1733 1402
+ 698 3993
= 3994 3804
+ 51 3993
+ 706 3996
= 3997 3808
imp 3995 3998
imp 688 3999
+ 1734 1413
+ 721 4001
= 4002 8
+ 51 4001
+ 725 4004
= 4005 727
imp 4003 4006
imp 688 4007
all 4008
+ 665 1425
+ 743 4010
= 4011 8
+ 51 4010
+ 747 4013
= 4014 382
imp 4012 4015
imp 732 4016
all 4017
all 4018
spec 1198 3988 1199
spec 4019 1 4020
spec 4009 3799 4021
spec 4000 0 4022
mp 688 4023 797
+ 55 1402
+ 804 4025
= 4026 3856
imp 1444 4027
imp 938 4028
+ 55 1413
+ 813 4030
= 4031 949
imp 1451 4032
imp 938 4033
all 4034
+ 55 1425
+ 822 4036
= 4037 382
imp 1459 4038
imp 1331 4039
all 4040
all 4041
+ 1230 1339
= 4043 382
imp 1229 4044
imp 1331 4045
all 4046
all 4047
all 4048
spec 1354 681 1355
spec 4049 1394 4050
spec 4042 54 4051
spec 4035 681 4052
spec 4029 8 4053
mp 938 4054 996
mp 1442 4055 1563
mp 3992 4024 4056
= 8 3989
= 1381 1370
imp 340 4059
imp 1368 4060
= 1337 11
imp 2357 4062
imp 1374 4063
all 4064
spec 1386 8 1387
spec 4065 683 4066
spec 4061 3989 4067
mp 1002 4068 1154
+ 663 3993
= 0 4070
= 4070 0
spec 6 8 540
+ 1 3988
+ 1 3993
= 4075 5
= 3993 0
+ 8 1
add0 8
law 4079
+ 8 1394
+ 20 1402
= 4082 28
= 1402 0
+ 1 1393
+ 1 1401
= 4086 5
refl 4085
law 4088
subst 4087 1393 1 2400 4089
= 1402 2404
refl 1394
law 4092
subst 4091 463 1 1071 4093
subst 4084 4085 687 4090 4094
subst 4084 687 1 2195 4095
refl 4081
law 4097
subst 4083 1394 1 4096 4098
+ 0 1402
= 3993 4100
spec 56 8 540
refl 3988
law 4103
subst 4101 3794 8 4102 4104
subst 4077 4081 4078 4099 4105
subst 4077 4078 8 4080 4106
refl 4074
law 4108
subst 4076 3988 8 4107 4109
+ 0 3993
= 4070 4111
refl 3989
law 4113
subst 4112 51 1 1093 4114
subst 4072 4074 3673 4110 4115
subst 4072 3673 8 4073 4116
subst 4071 3989 8 4117 4114
mp 4058 4069 4118
subst 3969 3990 3800 4057 4119
mp 3967 3987 4120
subst 3798 3801 3796 3966 4121
refl 3784
law 4123
subst 3797 3784 3796 4122 4124
+ 3796 1396
+ 3795 1395
= 4127 3795
+ 3806 1403
= 4129 3806
+ 3810 1406
= 4131 3810
imp 4130 4132
imp 688 4133
+ 1734 1772
+ 4135 1414
= 4136 8
+ 51 4135
+ 4138 1417
= 4139 727
imp 4137 4140
imp 688 4141
all 4142
+ 665 1786
+ 4144 1426
= 4145 8
+ 51 4144
+ 4147 1429
= 4148 382
imp 4146 4149
imp 732 4150
all 4151
all 4152
+ 689 1801
+ 4154 101
= 4155 8
+ 51 4154
+ 4157 763
= 4158 382
imp 4156 4159
imp 732 4160
all 4161
all 4162
all 4163
spec 779 3795 791
spec 4164 1395 4165
spec 4153 1 4166
spec 4143 3795 4167
spec 4134 0 4168
mp 688 4169 797
+ 1744 1394
= 4171 1744
+ 1754 1402
= 4173 1754
+ 3858 1445
= 4175 3858
imp 4174 4176
imp 940 4177
+ 1772 1413
= 4179 8
+ 55 1772
+ 4181 1452
= 4182 949
imp 4180 4183
imp 940 4184
all 4185
+ 1786 1425
= 4187 8
+ 55 1786
+ 4189 1460
= 4190 382
imp 4188 4191
imp 954 4192
all 4193
all 4194
+ 55 1801
+ 4196 763
= 4197 382
imp 1850 4198
imp 954 4199
all 4200
all 4201
all 4202
spec 976 1744 988
spec 4203 1394 4204
spec 4195 54 4205
spec 4186 1744 4206
spec 4178 8 4207
mp 940 4208 994
+ 1743 1393
= 4210 1743
+ 1753 1401
= 4212 1753
+ 1869 1476
= 4214 1869
imp 4213 4215
imp 688 4216
+ 1771 1412
= 4218 8
+ 1878 1483
= 4220 727
imp 4219 4221
imp 688 4222
all 4223
+ 1785 1424
= 4225 8
+ 1887 1491
= 4227 382
imp 4226 4228
imp 732 4229
all 4230
all 4231
+ 1897 763
= 4233 382
imp 1896 4234
imp 732 4235
all 4236
all 4237
all 4238
spec 779 1743 791
spec 4239 1393 4240
spec 4232 1 4241
spec 4224 1743 4242
spec 4217 20 4243
mp 688 4244 797
+ 1915 1507
= 4246 1915
imp 1506 4247
imp 940 4248
+ 1923 1514
= 4250 949
imp 1513 4251
imp 940 4252
all 4253
+ 1931 1522
= 4255 382
imp 1521 4256
imp 954 4257
all 4258
all 4259
spec 1945 1392 1946
spec 4260 54 4261
spec 4254 679 4262
spec 4249 101 4263
mp 940 4264 994
mp 1504 4265 1561
mp 4211 4245 4266
mp 4172 4209 4267
mp 4128 4170 4268
= 3785 3796
+ 663 3806
= 3733 4271
+ 4271 0
= 3792 4273
imp 1567 4274
imp 4272 4275
= 3752 8
+ 3752 1
= 4278 11
imp 1567 4279
imp 4277 4280
all 4281
= 3771 8
+ 3771 20
= 4284 11
imp 340 4285
imp 4283 4286
all 4287
all 4288
spec 459 3785 540
spec 4289 1 4290
spec 4282 3796 4291
spec 4276 1396 4292
= 3733 0
+ 54 3739
+ 54 3732
= 4296 0
+ 3794 2017
+ 51 4298
+ 683 4299
+ 682 4298
= 4301 3795
+ 1733 2024
+ 698 4303
= 4304 3806
+ 51 4303
+ 706 4306
= 4307 3810
imp 4305 4308
imp 688 4309
+ 1734 2034
+ 721 4311
= 4312 8
+ 51 4311
+ 725 4314
= 4315 727
imp 4313 4316
imp 688 4317
all 4318
+ 665 2045
+ 743 4320
= 4321 8
+ 51 4320
+ 747 4323
= 4324 382
imp 4322 4325
imp 732 4326
all 4327
all 4328
spec 1198 4298 1199
spec 4329 1 4330
spec 4319 3795 4331
spec 4310 0 4332
mp 688 4333 797
+ 55 2024
+ 804 4335
= 4336 3858
imp 2064 4337
imp 938 4338
+ 55 2034
+ 813 4340
= 4341 949
imp 2071 4342
imp 938 4343
all 4344
+ 55 2045
+ 822 4346
= 4347 382
imp 2079 4348
imp 1331 4349
all 4350
all 4351
spec 4049 2017 4050
spec 4352 54 4353
spec 4345 1744 4354
spec 4339 8 4355
mp 938 4356 996
mp 2062 4357 2155
mp 4302 4334 4358
= 3739 4299
= 3732 0
= 4296 1370
imp 4361 4362
imp 1368 4363
= 3751 0
+ 54 3751
= 4366 11
imp 4365 4367
imp 1374 4368
all 4369
spec 1386 3739 1387
spec 4370 683 4371
spec 4364 4299 4372
mp 1002 4373 1154
+ 3989 2019
+ 3988 2018
= 4376 4298
+ 3993 2025
= 4378 4303
+ 3996 2028
= 4380 4306
imp 4379 4381
imp 688 4382
+ 4001 2035
= 4384 8
+ 4004 2038
= 4386 727
imp 4385 4387
imp 688 4388
all 4389
+ 4010 2046
= 4391 8
+ 4013 2049
= 4393 382
imp 4392 4394
imp 732 4395
all 4396
all 4397
+ 689 2855
+ 4399 101
= 4400 8
+ 51 4399
+ 4402 763
= 4403 382
imp 4401 4404
imp 732 4405
all 4406
all 4407
all 4408
spec 779 3988 791
spec 4409 2018 4410
spec 4398 1 4411
spec 4390 4298 4412
spec 4383 0 4413
mp 688 4414 797
+ 4025 2065
= 4416 4335
imp 2876 4417
imp 940 4418
+ 4030 2072
= 4420 949
imp 2882 4421
imp 940 4422
all 4423
+ 4036 2080
= 4425 382
imp 2889 4426
imp 954 4427
all 4428
all 4429
+ 55 2855
+ 4431 763
= 4432 382
imp 2897 4433
imp 954 4434
all 4435
all 4436
all 4437
spec 976 1394 988
spec 4438 2017 4439
spec 4430 54 4440
spec 4424 2017 4441
spec 4419 8 4442
mp 940 4443 994
mp 2874 4444 3019
mp 4377 4415 4445
= 20 4070
+ 4070 0
= 3732 4448
imp 2159 4449
imp 4447 4450
= 3751 11
imp 1369 4452
imp 339 4453
all 4454
= 122 11
imp 340 4456
imp 3346 4457
all 4458
all 4459
spec 459 8 540
spec 4460 101 4461
spec 4455 3989 4462
spec 4451 2019 4463
mp 4058 4464 4118
mp 2158 4465 2243
subst 4361 4375 4299 4446 4466
mp 4360 4374 4467
subst 4297 4300 3796 4359 4468
spec 461 3739 540
subst 4294 4295 3796 4469 4470
mp 4270 4293 4471
mp 1566 4472 1610
subst 3793 4126 3796 4269 4473
subst 3793 3796 3784 4125 4474
mp 3790 3791 4475
intro 4476
mp 3750 3788 4477
+ 1381 0
= 4479 116
imp 4480 83
all 4481
imp 4482 83
= 3680 101
imp 4484 83
all 4485
imp 4486 83
+ 1337 0
= 4488 8
imp 4489 83
all 4490
imp 4491 83
= 3759 124
imp 4493 83
all 4494
imp 4495 83
imp 4492 4496
imp 4487 4497
= 3693 116
imp 4499 83
all 4500
imp 4501 83
+ 116 8
= 3699 4503
imp 4504 83
all 4505
imp 4506 83
imp 97 4507
imp 4502 4508
all 4509
+ 733 0
= 4511 101
imp 4512 83
all 4513
imp 4514 83
+ 1017 0
= 4516 124
imp 4517 83
all 4518
imp 4519 83
imp 97 4520
imp 4515 4521
all 4522
all 4523
spec 133 101 540
spec 4524 8 4525
spec 4510 3063 4526
spec 4498 101 4527
mp 581 4528 540
imp 3969 4492
spec 99 3063 540
spec 4530 101 4531
mp 3731 4532 540
mp 4483 4529 4533
mp 3746 4478 4534
mp 3738 3740 4535
intro 4536
mp 622 634 4537
mp 602 617 4538
mp 597 4539 3717
intro 4540
imp 1669 83
= 3058 8
imp 4543 83
all 4544
imp 4545 83
imp 4546 83
= 11 297
imp 4548 83
all 4549
imp 4550 83
imp 4547 4551
spec 509 101 540
spec 4552 54 4553
s 511
+ 4555 0
= 4556 511
imp 4557 83
all 4558
imp 4559 83
spec 161 517 540
+ 54 295
+ 4562 0
= 4563 511
imp 4564 83
all 4565
imp 4566 83
= 4556 4562
imp 4568 83
all 4569
imp 4570 83
s 582
+ 4572 0
+ 54 298
= 4573 4574
imp 4575 83
all 4576
imp 4577 83
+ 4574 0
= 4579 8
imp 4580 83
all 4581
imp 4582 83
= 4573 8
imp 4584 83
all 4585
imp 4586 83
imp 4583 4587
imp 4578 4588
s 640
+ 4590 0
= 4591 20
imp 4592 83
all 4593
imp 4594 83
= 4591 8
imp 4596 83
all 4597
imp 4598 83
imp 97 4599
imp 4595 4600
all 4601
+ 54 208
s 517
spec 114 4604 540
spec 4602 4603 4605
spec 4589 517 4606
+ 4604 1
= 4608 4603
spec 4569 1 540
+ 4555 1
= 4611 0
= 0 4562
= 4562 0
= 4562 1370
imp 1998 4615
imp 1368 4616
= 298 0
= 4574 11
imp 4618 4619
imp 1374 4620
all 4621
spec 1386 208 1387
spec 4622 683 4623
spec 4617 1746 4624
mp 1002 4625 1154
mp 1989 4626 2247
subst 4614 2692 2444 2800 4627
refl 4603
law 4629
subst 4613 4603 2444 4628 4630
+ 2444 1396
+ 2443 1395
= 4633 2443
+ 2449 1403
= 4635 2449
+ 2452 1406
= 4637 2452
imp 4636 4638
imp 688 4639
+ 2460 1414
= 4641 8
+ 2463 1417
= 4643 727
imp 4642 4644
imp 688 4645
all 4646
+ 2472 1426
= 4648 8
+ 2475 1429
= 4650 382
imp 4649 4651
imp 732 4652
all 4653
all 4654
spec 2495 1395 2496
spec 4655 1 4656
spec 4647 2443 4657
spec 4640 0 4658
mp 688 4659 797
+ 2442 1394
= 4661 2442
+ 2448 1402
= 4663 2448
+ 2506 1445
= 4665 2506
imp 4664 4666
imp 688 4667
+ 2459 1413
= 4669 8
+ 2513 1452
= 4671 727
imp 4670 4672
imp 688 4673
all 4674
+ 2471 1425
= 4676 8
+ 2521 1460
= 4678 382
imp 4677 4679
imp 732 4680
all 4681
all 4682
spec 2537 1394 2538
spec 4683 1 4684
spec 4675 2442 4685
spec 4668 8 4686
mp 688 4687 797
+ 2548 1476
= 4689 2548
imp 2547 4690
imp 688 4691
+ 2555 1483
= 4693 727
imp 2554 4694
imp 688 4695
all 4696
+ 2563 1491
= 4698 382
imp 2562 4699
imp 732 4700
all 4701
all 4702
+ 2572 763
= 4704 382
imp 2571 4705
imp 732 4706
all 4707
all 4708
all 4709
spec 779 1737 791
spec 4710 1393 4711
spec 4703 1 4712
spec 4697 1737 4713
spec 4692 20 4714
mp 688 4715 797
mp 2545 4716 2660
mp 4662 4688 4717
mp 4634 4660 4718
= 4604 2444
= 4555 2665
= 4611 2667
imp 1567 4722
imp 4721 4723
= 4572 8
+ 4572 1
= 4726 11
imp 1567 4727
imp 4725 4728
all 4729
= 4590 8
+ 4590 20
= 4732 11
imp 340 4733
imp 4731 4734
all 4735
all 4736
spec 459 4604 540
spec 4737 1 4738
spec 4730 2444 4739
spec 4724 1396 4740
= 4555 0
+ 54 517
+ 54 511
= 4744 0
= 517 1746
= 511 0
= 4744 1370
imp 4747 4748
imp 1368 4749
+ 54 582
= 4751 11
imp 672 4752
imp 1374 4753
all 4754
spec 1386 517 1387
spec 4755 683 4756
spec 4750 1746 4757
mp 1002 4758 1154
+ 2019 683
+ 2018 682
= 4761 1745
+ 2025 698
= 4763 1755
+ 2028 706
= 4765 1764
imp 4764 4766
imp 688 4767
+ 2035 721
= 4769 8
+ 2038 725
= 4771 727
imp 4770 4772
imp 688 4773
all 4774
+ 2046 743
= 4776 8
+ 2049 747
= 4778 382
imp 4777 4779
imp 732 4780
all 4781
all 4782
spec 3845 682 3846
spec 4783 1 4784
spec 4775 1745 4785
spec 4768 0 4786
mp 688 4787 797
+ 2065 804
= 4789 1823
imp 3855 4790
imp 688 4791
+ 2072 813
= 4793 727
imp 3863 4794
imp 688 4795
all 4796
+ 2080 822
= 4798 382
imp 3871 4799
imp 732 4800
all 4801
all 4802
+ 3881 763
= 4804 382
imp 3880 4805
imp 732 4806
all 4807
all 4808
all 4809
spec 779 2017 791
spec 4810 681 4811
spec 4803 1 4812
spec 4797 1744 4813
spec 4792 8 4814
mp 688 4815 797
mp 3853 4816 3964
mp 4762 4788 4817
= 511 3970
imp 1006 4819
imp 3968 4820
= 582 11
imp 1006 4822
imp 3352 4823
all 4824
spec 3982 54 3983
spec 4825 2019 4826
spec 4821 683 4827
mp 2158 4828 2243
mp 1002 4829 1154
subst 4747 4760 1746 4818 4830
mp 4746 4759 4831
subst 4745 2692 2444 2800 4832
spec 461 517 540
subst 4742 4743 2444 4833 4834
mp 4720 4741 4835
mp 1566 4836 1610
subst 4612 4632 2444 4719 4837
subst 4612 2444 4603 4631 4838
mp 4609 4610 4839
intro 4840
mp 4571 4607 4841
= 196 297
imp 4843 83
all 4844
imp 4845 83
+ 297 8
= 4579 4847
imp 4848 83
all 4849
imp 4850 83
imp 4546 4851
imp 4846 4852
= 196 470
imp 4854 83
all 4855
imp 4856 83
+ 470 8
= 4479 4858
imp 4859 83
all 4860
imp 4861 83
imp 97 4862
imp 4857 4863
all 4864
= 4479 124
imp 4866 83
all 4867
imp 4868 83
imp 97 4869
imp 251 4870
all 4871
all 4872
spec 133 54 540
spec 4873 101 4874
spec 4865 208 4875
spec 4853 54 4876
mp 1664 4877 540
mp 1669 4878 540
mp 4567 4842 4879
mp 4560 4561 4880
intro 4881
mp 4542 4554 4882
mp 1664 540 4883
mp 3731 4541 4884
mp 551 540 4885
intro 4886
mp 1665 3730 4887
intro 4888
dne 4889
mp 551 540 4890
intro 4891
imp 672 649
spec 99 511 540
spec 4893 1 4894
mp 1659 4895 540
mp 592 1621 4896
mp 638 639 4897
intro 4898
mp 622 634 4899
mp 602 617 4900
mp 1633 1643 4899
mp 597 4901 4902
mp 551 540 4903
intro 4904
mp 1660 4892 4905
intro 4906
dne 4907
mp 551 540 4908
intro 4909
mp 587 1658 4910
intro 4911
dne 4912
intro 4913
imp 544 83
= 318 8
imp 4916 83
all 4917
imp 4918 83
imp 4919 83
imp 4920 397
spec 509 8 540
spec 4921 101 4922
mp 4915 4923 540
mp 581 4914 4924
intro 4925
mp 552 540 4926
= 3680 8
imp 4928 83
all 4929
imp 4930 83
imp 4551 2159
imp 4931 4932
spec 194 101 540
spec 4933 1 4934
spec 1652 101 1653
mp 1665 4936 1624
mp 570 4935 4937
= 296 1
imp 4939 83
all 4940
imp 4941 83
imp 4942 83
spec 4552 1 4553
mp 4943 4944 1624
mp 565 4938 4945
intro 4946
mp 592 4947 1655
mp 557 540 4948
intro 4949
s 658
+ 4951 0
= 4952 658
imp 4953 83
all 4954
imp 4955 83
spec 161 1337 540
+ 295 54
+ 4958 0
= 4959 658
imp 4960 83
all 4961
imp 4962 83
= 4952 4958
imp 4964 83
all 4965
imp 4966 83
s 661
+ 4968 0
+ 298 54
= 4969 4970
imp 4971 83
all 4972
imp 4973 83
+ 4970 0
= 4975 8
imp 4976 83
all 4977
imp 4978 83
= 4969 8
imp 4980 83
all 4981
imp 4982 83
imp 4979 4983
imp 4974 4984
s 1376
+ 4986 0
= 4987 20
imp 4988 83
all 4989
imp 4990 83
= 4987 8
imp 4992 83
all 4993
imp 4994 83
imp 97 4995
imp 4991 4996
all 4997
+ 208 54
s 1337
spec 114 5000 540
spec 4998 4999 5001
spec 4985 1337 5002
+ 5000 1
= 5004 4999
spec 4965 1 540
+ 4951 1
= 5007 0
= 0 4958
= 4958 0
+ 1746 683
+ 1745 682
= 5012 2443
+ 1755 698
= 5014 2449
+ 1764 706
= 5016 2452
imp 5015 5017
imp 688 5018
+ 1773 721
= 5020 8
+ 1778 725
= 5022 727
imp 5021 5023
imp 688 5024
all 5025
+ 1787 743
= 5027 8
+ 1792 747
= 5029 382
imp 5028 5030
imp 732 5031
all 5032
all 5033
spec 1812 682 1813
spec 5034 1 5035
spec 5026 2443 5036
spec 5019 0 5037
mp 688 5038 797
+ 1744 681
= 5040 2442
+ 1754 697
= 5042 2448
+ 1823 804
= 5044 2506
imp 5043 5045
imp 688 5046
+ 1772 720
= 5048 8
+ 1832 813
= 5050 727
imp 5049 5051
imp 688 5052
all 5053
+ 1786 742
= 5055 8
+ 1841 822
= 5057 382
imp 5056 5058
imp 732 5059
all 5060
all 5061
spec 1858 681 1859
spec 5062 1 5063
spec 5054 2442 5064
spec 5047 8 5065
mp 688 5066 797
+ 1869 850
= 5068 2548
imp 1868 5069
imp 688 5070
+ 1878 859
= 5072 727
imp 1877 5073
imp 688 5074
all 5075
+ 1887 868
= 5077 382
imp 1886 5078
imp 732 5079
all 5080
all 5081
spec 4239 680 4240
spec 5082 1 5083
spec 5076 1737 5084
spec 5071 20 5085
mp 688 5086 797
mp 1866 5087 1984
mp 5041 5067 5088
mp 5013 5039 5089
= 4958 1993
imp 1006 5091
imp 1991 5092
= 4970 11
imp 1006 5094
imp 1997 5095
all 5096
spec 2010 54 2011
spec 5097 1746 5098
spec 5093 683 5099
mp 1989 5100 2247
mp 1002 5101 1614
subst 5010 5011 2444 5090 5102
refl 4999
law 5104
subst 5009 4999 2444 5103 5105
= 5000 2444
= 4951 2665
= 5007 2667
imp 1567 5109
imp 5108 5110
= 4968 8
+ 4968 1
= 5113 11
imp 1567 5114
imp 5112 5115
all 5116
= 4986 8
+ 4986 20
= 5119 11
imp 340 5120
imp 5118 5121
all 5122
all 5123
spec 459 5000 540
spec 5124 1 5125
spec 5117 2444 5126
spec 5111 1396 5127
= 4951 0
+ 54 1337
+ 54 658
= 5131 0
= 1337 1746
= 5131 1370
imp 2015 5134
imp 1368 5135
+ 54 661
= 5137 11
imp 662 5138
imp 1374 5139
all 5140
spec 1386 1337 1387
spec 5141 683 5142
spec 5136 1746 5143
mp 1002 5144 1154
mp 5133 5145 2245
subst 5132 2692 2444 2800 5146
spec 461 1337 540
subst 5129 5130 2444 5147 5148
mp 5107 5128 5149
mp 1566 5150 1610
subst 5008 4632 2444 4719 5151
subst 5008 2444 4999 5106 5152
mp 5005 5006 5153
intro 5154
mp 4967 5003 5155
= 4975 3063
imp 5157 83
all 5158
imp 5159 83
imp 200 5160
imp 3062 5161
spec 3082 54 3100
spec 5162 101 5163
mp 1669 5164 540
mp 1664 5165 540
mp 4963 5156 5166
mp 4956 4957 5167
intro 5168
mp 1665 4936 5169
mp 570 4935 5170
= 196 295
imp 5172 83
all 5173
imp 5174 83
= 196 298
imp 5176 83
all 5177
imp 5178 83
imp 4546 200
imp 5179 5180
spec 654 208 655
spec 5181 1 5182
= 1337 208
spec 5173 101 540
= 0 295
refl 208
law 5187
subst 5186 208 1746 2247 5188
mp 1002 2169 1614
mp 2158 5190 2243
subst 2015 2020 1746 2157 5191
subst 2015 1746 208 5189 5192
mp 5184 5185 5193
intro 5194
mp 5175 5183 5195
mp 4942 5196 540
mp 638 639 5197
intro 5198
mp 4943 4944 5199
mp 565 5171 5200
intro 5201
mp 1669 5202 3727
mp 557 540 5203
intro 5204
mp 1665 4936 4537
mp 570 4935 5206
mp 565 5207 5200
intro 5208
mp 3731 5209 4884
mp 557 540 5210
intro 5211
mp 1665 5205 5212
intro 5213
dne 5214
mp 557 540 5215
intro 5216
mp 1665 4936 4899
mp 570 4935 5218
mp 4943 4944 4899
mp 565 5219 5220
mp 557 540 5221
intro 5222
mp 1660 5217 5223
intro 5224
dne 5225
mp 557 540 5226
intro 5227
mp 587 4950 5228
intro 5229
dne 5230
intro 5231
mp 581 5232 4924
intro 5233
mp 558 4927 5234
intro 5235
mp 561 577 5236
mp 545 540 5237
intro 5238
dne 5239
mp 544 540 5240
intro 5241
gen 5242
mp 528 540 5243
intro 5244
dne 5245
intro 5246
mp 529 540 540
intro 5248
intro 5249
mp 531 540 5250
intro 5251
dne 5252
mp 529 5247 5253
intro 5254
mp 523 540 540
intro 5256
intro 5257
mp 531 540 5258
intro 5259
dne 5260
mp 523 5255 5261
intro 5262
+ 511 0
= 5264 1
imp 5265 83
all 5266
imp 5267 83
imp 5268 83
= 588 8
imp 5270 83
all 5271
imp 5272 83
imp 5273 83
= 10 582
imp 5275 83
all 5276
imp 5277 83
imp 5274 5278
spec 293 517 540
spec 5279 1 5280
imp 5273 200
imp 586 5282
spec 654 517 655
spec 5283 1 5284
= 1337 517
spec 513 101 540
+ 1734 54
+ 463 5288
+ 663 5289
+ 51 5290
= 0 511
+ 1734 1
+ 463 5293
+ 663 5294
+ 51 5295
+ 664 54
+ 463 5297
+ 663 5298
+ 51 5299
+ 5296 5300
+ 5295 5299
= 5302 5290
+ 51 675
+ 51 681
+ 5304 5305
+ 51 668
= 5306 5307
imp 800 5308
imp 688 5309
= 801 8
= 805 727
imp 5311 5312
imp 688 5313
all 5314
= 814 382
imp 811 5316
imp 732 5317
all 5318
all 5319
+ 737 101
= 5321 8
+ 821 763
= 5323 382
imp 5322 5324
imp 732 5325
all 5326
all 5327
all 5328
spec 779 5295 791
spec 5329 5299 5330
spec 5320 1 5331
spec 5315 5290 5332
spec 5310 0 5333
mp 688 5334 797
+ 5294 5298
= 5336 5289
+ 51 674
+ 51 680
+ 5338 5339
+ 51 667
= 5340 5341
imp 846 5342
imp 688 5343
= 847 8
= 851 727
imp 5345 5346
imp 688 5347
all 5348
= 860 382
imp 857 5350
imp 732 5351
all 5352
all 5353
+ 736 101
= 5355 8
+ 867 763
= 5357 382
imp 5356 5358
imp 732 5359
all 5360
all 5361
all 5362
spec 779 5294 791
spec 5363 5298 5364
spec 5354 1 5365
spec 5349 5289 5366
spec 5344 8 5367
mp 688 5368 797
+ 5293 5297
= 5370 5288
+ 51 673
+ 51 679
+ 5372 5373
+ 51 666
= 5374 5375
imp 892 5376
imp 688 5377
= 893 8
= 897 727
imp 5379 5380
imp 688 5381
all 5382
= 906 382
imp 903 5384
imp 732 5385
all 5386
all 5387
+ 735 101
= 5389 8
+ 913 763
= 5391 382
imp 5390 5392
imp 732 5393
all 5394
all 5395
all 5396
spec 779 5293 791
spec 5397 5297 5398
spec 5388 1 5399
spec 5383 5288 5400
spec 5378 20 5401
mp 688 5402 797
spec 947 101 992
mp 940 5404 994
mp 938 5405 996
mp 5371 5403 5406
mp 5337 5369 5407
mp 5303 5335 5408
= 54 5300
= 101 5296
= 116 676
+ 676 0
= 511 5413
imp 1006 5414
imp 5412 5415
spec 4825 5296 4826
spec 5416 5300 5417
= 0 676
= 676 0
+ 1 5295
= 1034 5
= 675 0
+ 1 5294
= 1038 5
= 674 0
+ 1 5293
= 1042 5
= 673 0
= 673 2
refl 5293
law 5431
subst 5430 1734 101 2207 5432
subst 5429 2187 101 2189 5433
refl 5427
law 5435
subst 5428 5293 101 5434 5436
+ 0 673
= 674 5438
refl 5294
law 5440
subst 5439 463 1 1071 5441
subst 5426 5427 550 5437 5442
subst 5426 550 101 2174 5443
refl 5424
law 5445
subst 5425 5294 101 5444 5446
+ 0 674
= 675 5448
refl 5295
law 5450
subst 5449 663 1 1082 5451
subst 5423 5424 550 5447 5452
subst 5423 550 101 2174 5453
refl 5421
law 5455
subst 5422 5295 101 5454 5456
+ 0 675
= 676 5458
refl 5296
law 5460
subst 5459 51 1 1093 5461
subst 5420 5421 550 5457 5462
subst 5420 550 101 2174 5463
subst 5419 5296 101 5464 5461
mp 5411 5418 5465
= 54 5299
spec 1104 5299 1106
= 54 5298
spec 1110 5298 1116
= 54 5297
spec 1120 5297 1126
spec 1130 54 1136
mp 1138 5473 1149
mp 5471 5472 5474
mp 5469 5470 5475
mp 5467 5468 5476
mp 5410 5466 5477
subst 4747 5301 5291 5409 5478
refl 517
law 5480
subst 5292 517 5291 5479 5481
+ 5300 5296
+ 5299 5295
= 5484 5290
+ 5305 5304
= 5486 5307
imp 1206 5487
imp 688 5488
= 1207 8
= 1209 727
imp 5490 5491
imp 688 5492
all 5493
= 1215 382
imp 1214 5495
imp 732 5496
all 5497
all 5498
+ 742 101
= 5500 8
+ 822 763
= 5502 382
imp 5501 5503
imp 732 5504
all 5505
all 5506
all 5507
spec 779 5299 791
spec 5508 5295 5509
spec 5499 1 5510
spec 5494 5290 5511
spec 5489 0 5512
mp 688 5513 797
+ 5298 5294
= 5515 5289
+ 5339 5338
= 5517 5341
imp 1245 5518
imp 688 5519
= 1246 8
= 1248 727
imp 5521 5522
imp 688 5523
all 5524
= 1254 382
imp 1253 5526
imp 732 5527
all 5528
all 5529
+ 741 101
= 5531 8
+ 868 763
= 5533 382
imp 5532 5534
imp 732 5535
all 5536
all 5537
all 5538
spec 779 5298 791
spec 5539 5294 5540
spec 5530 1 5541
spec 5525 5289 5542
spec 5520 8 5543
mp 688 5544 797
+ 5297 5293
= 5546 5288
+ 5373 5372
= 5548 5375
imp 1284 5549
imp 688 5550
= 1285 8
= 1287 727
imp 5552 5553
imp 688 5554
all 5555
= 1293 382
imp 1292 5557
imp 732 5558
all 5559
all 5560
+ 740 101
= 5562 8
+ 914 763
= 5564 382
imp 5563 5565
imp 732 5566
all 5567
all 5568
all 5569
spec 779 5297 791
spec 5570 5293 5571
spec 5561 1 5572
spec 5556 5288 5573
spec 5551 20 5574
mp 688 5575 797
spec 1325 101 1359
mp 938 5577 996
mp 940 5578 994
mp 5547 5576 5579
mp 5516 5545 5580
mp 5485 5514 5581
+ 682 0
= 658 5583
imp 2159 5584
imp 1101 5585
spec 2166 5300 2167
spec 5586 5296 5587
+ 664 1
+ 463 5589
+ 663 5590
+ 51 5591
+ 5300 5592
+ 5299 5591
= 5594 5299
+ 51 1394
+ 5305 5596
= 5597 5305
imp 1442 5598
imp 688 5599
= 1443 8
= 1446 727
imp 5601 5602
imp 688 5603
all 5604
= 1453 382
imp 1451 5606
imp 732 5607
all 5608
all 5609
spec 5508 5591 5509
spec 5610 1 5611
spec 5605 5299 5612
spec 5600 0 5613
mp 688 5614 797
+ 5298 5590
= 5616 5298
+ 51 1393
+ 5339 5618
= 5619 5339
imp 1473 5620
imp 688 5621
= 1474 8
= 1477 727
imp 5623 5624
imp 688 5625
all 5626
= 1484 382
imp 1482 5628
imp 732 5629
all 5630
all 5631
spec 5539 5590 5540
spec 5632 1 5633
spec 5627 5298 5634
spec 5622 8 5635
mp 688 5636 797
+ 5297 5589
= 5638 5297
+ 51 1392
+ 5373 5640
= 5641 5373
imp 1504 5642
imp 688 5643
= 1505 8
= 1508 727
imp 5645 5646
imp 688 5647
all 5648
= 1515 382
imp 1513 5650
imp 732 5651
all 5652
all 5653
spec 5570 5589 5571
spec 5654 1 5655
spec 5649 5297 5656
spec 5644 20 5657
mp 688 5658 797
spec 1538 101 1558
mp 688 5660 797
mp 940 5661 994
mp 5639 5659 5662
mp 5617 5637 5663
mp 5595 5615 5664
= 1 5592
= 939 5583
imp 1567 5667
imp 1101 5668
spec 1574 5300 1575
spec 5669 5592 5670
mp 5410 5671 5477
= 1 5591
spec 1581 5591 1582
= 1 5590
spec 1586 5590 1587
= 1 5589
spec 1591 5589 1592
spec 1596 1 1597
mp 1599 5679 1605
mp 5677 5678 5680
mp 5675 5676 5681
mp 5673 5674 5682
mp 5666 5672 5683
subst 1391 5593 5300 5665 5684
subst 1006 939 5300 5685 1613
mp 5410 5588 5686
mp 5411 5687 5465
subst 2015 5483 5291 5582 5688
subst 2015 5291 517 5482 5689
mp 5286 5287 5690
intro 5691
mp 515 5285 5692
mp 5268 5693 540
mp 638 639 5694
intro 5695
mp 5269 5281 5696
mp 515 540 5697
mp 532 5263 5698
intro 5699
imp 539 83
imp 534 5701
mp 539 540 540
intro 5703
intro 5704
mp 5702 540 5705
intro 5706
dne 5707
mp 539 5700 5708
intro 5709
mp 534 540 540
intro 5711
intro 5712
mp 5702 540 5713
intro 5714
dne 5715
mp 534 5710 5716
intro 5717
imp 533 83
imp 519 5719
mp 533 540 540
intro 5721
intro 5722
mp 5720 540 5723
intro 5724
dne 5725
mp 533 5718 5726
intro 5727
mp 519 540 540
intro 5729
intro 5730
mp 5720 540 5731
intro 5732
dne 5733
mp 519 5728 5734
intro 5735
imp 518 1599
+ 524 1
= 5738 1
imp 5739 83
all 5740
imp 5741 83
imp 5742 83
imp 515 5743
imp 5744 83
imp 515 5745
imp 5746 83
imp 5737 5747
imp 5748 83
imp 5720 83
imp 1659 245
= 318 582
imp 5752 83
all 5753
imp 5754 83
* 582 0
+ 5756 101
= 5757 1
imp 5758 83
all 5759
imp 5760 83
imp 5761 83
imp 5755 5762
imp 5763 83
imp 586 5764
imp 5765 83
imp 5751 5766
imp 5767 83
imp 1659 171
+ 5756 8
= 5770 1
imp 5771 83
all 5772
imp 5773 83
imp 5774 83
imp 5278 5775
imp 5776 83
imp 586 5777
imp 5778 83
imp 5769 5779
imp 5780 83
imp 5781 340
imp 5768 5782
= 582 1
imp 5784 246
= 149 640
imp 5786 83
all 5787
imp 5788 83
* 640 0
+ 5790 20
= 5791 1
imp 5792 83
all 5793
imp 5794 83
imp 5795 83
imp 5789 5796
imp 5797 83
imp 644 5798
imp 5799 83
imp 5785 5800
imp 5801 83
imp 5784 171
= 10 640
imp 5804 83
all 5805
imp 5806 83
+ 5790 8
= 5808 1
imp 5809 83
all 5810
imp 5811 83
imp 5812 83
imp 5807 5813
imp 5814 83
imp 644 5815
imp 5816 83
imp 5803 5817
imp 5818 83
imp 5819 93
imp 5802 5820
all 5821
= 421 1
imp 5823 83
all 5824
imp 5825 83
imp 5826 83
imp 420 5827
imp 5828 83
imp 251 5829
imp 5830 83
imp 247 5831
imp 5832 83
imp 245 171
= 355 1
imp 5835 83
all 5836
imp 5837 83
imp 5838 83
imp 230 5839
imp 5840 83
imp 251 5841
imp 5842 83
imp 5834 5843
imp 5844 83
imp 5845 93
imp 5833 5846
all 5847
all 5848
spec 437 1 540
spec 5849 517 5850
spec 5822 8 5851
spec 5783 1 5852
mp 5750 5853 540
intro 1605
mp 5737 540 5855
mp 515 540 540
* 517 1
+ 5858 1
= 5859 1
spec 5740 1 540
* 511 1
+ 5862 1
= 5863 0
= 5863 2
= 5862 0
* 1337 1
mul0 1337
law 5868
* 0 1
= 5862 5870
+ 0 116
= 117 5872
spec 18 101 540
spec 5873 54 5874
refl 5858
law 5876
subst 5871 517 1337 5875 5877
subst 5866 5867 1 5869 5878
refl 5859
law 5880
subst 5865 5858 1 5879 5881
subst 5864 687 1 2195 5882
mp 5860 5861 5883
intro 5884
mp 5742 5857 5885
intro 5886
intro 5887
mp 5746 5856 5888
intro 5889
mp 5749 5854 5890
intro 5891
mp 516 5736 5892
intro 5893
imp 5781 171
spec 451 517 540
spec 5895 8 5896
mp 5750 5897 540
mp 246 5894 5898
intro 5899
imp 5702 83
imp 1664 248
= 117 54
imp 5903 83
all 5904
imp 5905 83
imp 5906 171
imp 5907 83
imp 5902 5908
imp 5909 83
imp 5910 631
= 28 297
imp 5912 83
all 5913
imp 5914 83
imp 5915 628
= 3680 20
imp 5917 83
all 5918
imp 5919 83
imp 5920 171
imp 5921 83
imp 5916 5922
imp 5923 83
imp 5924 4551
all 5925
spec 413 20 540
spec 5926 54 5927
spec 5911 0 5928
mp 5901 5929 540
mp 397 5900 5930
intro 5931
imp 5781 1651
imp 449 1651
all 5934
spec 400 1 540
spec 5935 517 5936
spec 5933 8 5937
mp 5750 5938 540
mp 498 5932 5939
intro 5940
intro 5941
intro 5942
intro 5943
gen 5944
gen 5945
gen 5946
gen 5947
intro 5948
imp 184 83
spec 293 0 540
spec 292 8 5951
mp 5950 5952 540
mp 166 540 5953
intro 5954
dne 5955
intro 5956
gen 5957
gen 5958
mp 510 5949 5959
intro 5960
mp 494 540 540
intro 5962
intro 5963
mp 501 540 5964
intro 5965
dne 5966
spec 91 8 540
mp 493 5967 5968
= 0 3673
spec 6 0 540
refl 5
law 5972
subst 5970 5 0 5971 5973
subst 93 5 8 5969 5974
intro 5975
gen 5976
gen 5977
mp 506 5961 5978
intro 5979
* 733 8
+ 5981 297
* 470 8
+ 5983 116
+ 5982 5984
= 5985 0
* 471 0
+ 5987 473
+ 733 470
* 5989 8
+ 297 116
+ 5990 5991
= 5992 0
+ 70 473
+ 137 5991
+ 137 0
= 5995 5996
refl 5994
law 5998
subst 5997 473 8 540 5999
+ 64 5991
= 5992 6001
refl 5988
law 6003
subst 6002 471 20 540 6004
subst 5993 5994 382 6000 6005
* 0 297
* 0 470
+ 101 116
+ 6008 6009
+ 6007 6010
= 0 5992
+ 6007 6008
+ 6013 6009
* 8 470
* 8 733
+ 6015 6016
+ 6017 0
+ 6016 0
+ 6015 6019
= 6018 6020
* 20 733
+ 6022 8
+ 6023 0
+ 6022 11
= 6024 6025
all 6026
spec 26 6007 540
spec 6027 6008 6028
spec 6021 6009 6029
+ 6013 473
+ 6017 5991
= 6032 6018
+ 0 297
= 3680 6034
spec 18 116 540
spec 6035 101 6036
refl 6031
law 6038
subst 6033 473 6009 6037 6039
+ 0 5991
= 5992 6041
= 5990 0
+ 297 470
* 6044 0
+ 470 733
* 6046 8
= 6047 0
+ 477 475
+ 5983 5981
= 6050 0
+ 6007 475
+ 6015 5981
+ 6015 0
= 6053 6054
* 733 0
* 0 733
= 6056 6057
spec 66 470 540
spec 6058 0 6059
refl 6052
law 6061
subst 6055 475 6008 6060 6062
+ 0 5981
= 6050 6064
= 475 6008
spec 66 297 540
spec 6066 0 6067
refl 6049
law 6069
subst 6065 477 6007 6068 6070
subst 6051 6052 6013 6063 6071
* 6046 0
+ 475 6056
= 6073 6074
+ 733 8
* 6076 0
+ 6056 59
= 6077 6078
all 6079
spec 80 297 540
spec 6080 470 6081
spec 6075 0 6082
subst 6048 6049 6013 6072 6083
= 5990 64
+ 0 733
= 4511 6086
spec 18 470 540
spec 6087 297 6088
refl 5987
law 6090
subst 6085 471 6044 6089 6091
subst 6043 6045 6013 6084 6092
subst 6042 5987 6013 6093 6004
subst 5993 6031 6014 6040 6094
subst 5993 6014 6011 6030 6095
subst 6012 5988 6011 6096 6004
+ 6008 116
+ 6007 101
+ 6098 6099
+ 6016 297
+ 6015 116
+ 6101 6102
= 6103 0
+ 6007 6009
+ 6008 6105
+ 6016 6054
= 6107 6020
* 20 754
+ 6109 11
+ 6109 0
+ 8 6111
= 6110 6112
all 6113
spec 37 6008 540
spec 6114 6007 6115
spec 6108 6009 6116
+ 116 6099
+ 6008 6118
+ 297 6102
+ 6016 6120
= 6121 6019
= 6120 0
+ 6007 473
+ 6015 5991
= 6125 6054
refl 6124
law 6127
subst 6126 473 6009 6037 6128
+ 297 6054
+ 6015 3680
= 6130 6131
+ 470 11
+ 8 3693
= 6133 6134
all 6135
spec 37 116 540
spec 6136 6007 6137
spec 6132 101 6138
subst 6123 6124 6105 6129 6139
refl 6119
law 6141
subst 6122 6118 6105 6140 6142
+ 6101 0
+ 6016 3680
= 6144 6145
+ 6109 8
+ 6147 0
= 6148 6110
all 6149
spec 26 6008 540
spec 6150 116 6151
spec 6146 6099 6152
subst 6104 6119 6106 6143 6153
subst 6104 6106 6011 6117 6154
+ 6098 478
+ 6101 5984
= 6157 6144
= 5984 5872
refl 478
law 6160
subst 6159 477 6007 6068 6161
refl 6156
law 6163
subst 6158 478 6099 6162 6164
+ 0 5984
= 5985 6166
= 5982 6034
refl 476
law 6169
subst 6168 475 6008 6060 6170
refl 479
law 6172
subst 6167 476 6098 6171 6173
subst 5986 6156 6100 6165 6174
subst 5986 6100 6011 6155 6175
subst 5986 6011 5988 6097 6176
subst 5986 5988 382 6006 6177
intro 6178
intro 6179
gen 6180
gen 6181
gen 6182
gen 6183
gen 6184
gen 6185
gen 6186
mp 489 5980 6187
intro 6188
+ 664 8
= 0 6190
= 6190 0
= 6190 16
refl 464
law 6194
subst 6193 463 1 1071 6195
subst 6192 5 0 5971 6196
subst 6191 464 0 6197 6195
subst 340 0 464 6198 540
intro 6199
gen 6200
gen 6201
gen 6202
mp 469 6189 6203
intro 6204
= 9 0
+ 0 54
spec 18 0 540
spec 17 54 6208
+ 8 54
= 0 6210
= 6210 0
s 2
s 4078
= 6214 173
add0 0
law 6216
refl 6213
law 6218
subst 6215 2 0 6217 6219
addS 0 1
law 6221
subst 6212 6213 173 6220 6222
refl 6207
law 6224
subst 6211 6207 173 6223 6225
subst 6206 6207 196 6209 6226
gen 6227
mp 462 6205 6228
intro 6229
= 473 0
+ 8 20
+ 20 101
= 6233 28
refl 6232
law 6235
subst 6234 20 0 540 6236
+ 0 101
= 473 6238
refl 453
law 6240
subst 6239 101 8 540 6241
subst 6231 6232 11 6237 6242
intro 6243
intro 6244
gen 6245
gen 6246
gen 6247
gen 6248
mp 460 6230 6249
intro 6250
imp 246 1599
+ 70 1
= 6253 1
imp 6254 83
all 6255
imp 6256 83
imp 6257 83
imp 278 6258
imp 6259 83
imp 278 6260
imp 6261 83
imp 6252 6262
imp 6263 83
imp 557 246
* 116 0
+ 6266 20
= 6267 1
imp 6268 83
all 6269
imp 6270 83
imp 6271 83
imp 544 6272
imp 6273 83
imp 1664 6274
imp 6275 83
imp 6265 6276
imp 6277 83
imp 557 171
+ 6266 8
= 6280 1
imp 6281 83
all 6282
imp 6283 83
imp 6284 83
imp 255 6285
imp 6286 83
imp 1664 6287
imp 6288 83
imp 6279 6289
imp 6290 83
imp 6291 93
imp 6278 6292
all 6293
spec 5849 8 5850
spec 6294 0 6295
spec 5847 1 6296
mp 449 6297 540
mp 6252 540 5855
mp 278 540 540
* 8 1
+ 6301 1
= 6302 1
spec 6255 1 540
* 20 1
+ 6305 1
= 6306 0
= 6306 2
mul0 8
law 6309
refl 6302
law 6311
subst 6308 6301 1 6310 6312
subst 6307 687 1 2195 6313
mp 6303 6304 6314
intro 6315
mp 6257 6300 6316
intro 6317
intro 6318
mp 6261 6299 6319
intro 6320
mp 6264 6298 6321
intro 6322
gen 6323
gen 6324
mp 452 6251 6325
intro 6326
imp 245 83
= 318 116
imp 6329 83
all 6330
imp 6331 83
imp 6332 423
imp 6333 83
= 6267 297
imp 6335 83
all 6336
imp 6337 83
imp 6338 83
imp 544 6339
imp 6340 83
imp 322 6336
imp 6342 83
imp 545 83
imp 93 6344
= 296 297
imp 6346 83
all 6347
imp 6348 83
+ 333 101
= 6350 297
imp 6351 83
imp 6349 6352
imp 6353 83
= 3058 470
imp 6355 83
all 6356
imp 6357 83
* 297 20
+ 6359 116
= 6360 470
imp 6361 83
imp 6358 6362
imp 6363 83
= 10 470
imp 6365 83
all 6366
imp 6367 83
* 297 8
+ 6369 0
= 6370 470
imp 6371 83
imp 6368 6372
imp 6373 83
imp 2159 83
imp 40 6375
imp 6376 83
imp 6374 6377
imp 6364 6378
= 3070 733
imp 6380 83
all 6381
imp 6382 83
* 470 101
+ 6384 297
= 6385 733
imp 6386 83
imp 6383 6387
imp 6388 83
= 10 733
imp 6390 83
all 6391
imp 6392 83
+ 5983 0
= 6394 733
imp 6395 83
imp 6393 6396
imp 6397 83
imp 1369 83
imp 339 6399
imp 6400 83
imp 6398 6401
imp 6389 6402
all 6403
= 318 754
imp 6405 83
all 6406
imp 6407 83
* 733 116
+ 6409 20
= 6410 754
imp 6411 83
imp 6408 6412
imp 6413 83
= 10 754
imp 6415 83
all 6416
imp 6417 83
+ 5981 0
= 6419 754
imp 6420 83
imp 6418 6421
imp 6422 83
imp 3346 341
imp 6424 83
imp 6423 6425
imp 6414 6426
all 6427
all 6428
v n9
= 318 6430
imp 6431 83
all 6432
imp 6433 83
* 754 101
+ 6435 20
= 6436 6430
imp 6437 83
imp 6434 6438
imp 6439 83
= 10 6430
imp 6441 83
all 6442
imp 6443 83
* 754 8
+ 6445 0
= 6446 6430
imp 6447 83
imp 6444 6448
imp 6449 83
imp 6450 343
imp 6440 6451
all 6452
all 6453
all 6454
v n10
= 324 6456
imp 6457 83
imp 322 6458
imp 6459 83
= 334 6456
imp 6461 83
imp 332 6462
imp 6463 83
imp 6464 343
imp 6460 6465
all 6466
all 6467
all 6468
all 6469
spec 350 297 540
spec 6470 116 6471
spec 6455 8 6472
spec 6429 101 6473
spec 6404 0 6474
spec 6379 20 6475
mp 6354 6476 540
mp 6343 6477 540
mp 545 540 540
intro 6479
intro 6480
mp 6345 6478 6481
intro 6482
dne 6483
intro 6484
mp 322 540 540
mp 6335 6486 540
intro 6487
mp 6343 6485 6488
mp 545 540 6489
intro 6490
gen 6491
mp 6337 540 6492
intro 6493
dne 6494
intro 6495
mp 6338 540 540
intro 6497
intro 6498
mp 6340 540 6499
intro 6500
dne 6501
mp 6338 6496 6502
intro 6503
mp 544 540 540
intro 6505
intro 6506
mp 6340 540 6507
intro 6508
dne 6509
mp 544 6504 6510
intro 6511
= 8 116
imp 557 6513
imp 1664 6341
imp 6515 83
imp 6514 6516
mp 6515 540 540
intro 6518
intro 6519
mp 6517 540 6520
intro 6521
dne 6522
= 1 101
imp 6524 83
imp 1567 83
imp 6526 200
imp 91 6527
spec 190 1 540
spec 6528 101 6529
spec 91 101 540
mp 565 6530 6531
subst 171 1 101 540 1605
mp 557 540 6533
intro 6534
mp 6525 6532 6535
mp 1664 6523 6536
mp 6341 6512 6537
intro 6538
mp 6332 540 540
mp 422 6540 540
intro 6541
mp 6334 6539 6542
mp 40 540 6543
intro 6544
gen 6545
mp 424 540 6546
intro 6547
dne 6548
intro 6549
mp 425 540 540
intro 6551
intro 6552
mp 427 540 6553
intro 6554
dne 6555
mp 425 6550 6556
intro 6557
mp 420 540 540
intro 6559
intro 6560
mp 427 540 6561
intro 6562
dne 6563
mp 420 6558 6564
intro 6565
mp 429 540 540
intro 6567
intro 6568
mp 431 540 6569
intro 6570
dne 6571
= 1 20
imp 6573 83
spec 6528 20 6529
spec 91 20 540
mp 549 6575 6576
subst 171 1 20 540 1605
mp 245 540 6578
intro 6579
mp 6574 6577 6580
mp 251 6572 6581
mp 428 6566 6582
mp 93 540 6583
intro 6584
mp 353 540 540
intro 6586
intro 6587
mp 365 540 6588
intro 6589
dne 6590
mp 245 6591 540
refl 0
law 6593
subst 503 0 101 6592 6594
mp 416 540 540
intro 6596
intro 6597
mp 431 540 6598
intro 6599
dne 6600
mp 245 6601 540
subst 340 101 0 6595 6602
mp 93 540 6603
intro 6604
mp 6328 6585 6605
intro 6606
dne 6607
intro 6608
intro 6609
gen 6610
gen 6611
gen 6612
gen 6613
mp 438 6327 6614
intro 6615
imp 106 83
= 16 20
spec 395 8 540
= 6232 0
mp 406 540 540
intro 6621
intro 6622
mp 409 540 6623
intro 6624
dne 6625
= 117 8
imp 6627 83
all 6628
imp 6629 83
imp 6630 83
imp 6631 631
spec 186 20 540
spec 6632 8 6633
mp 6617 6634 540
mp 405 6626 6635
spec 17 8 6208
subst 6620 11 20 6636 6637
mp 6618 6619 6638
intro 6639
mp 397 540 6640
intro 6641
mp 407 540 540
intro 6643
intro 6644
mp 409 540 6645
intro 6646
dne 6647
mp 106 6648 540
subst 503 0 1 6649 6594
subst 631 1 0 6650 6576
mp 397 540 6651
intro 6652
mp 6617 6642 6653
intro 6654
dne 6655
intro 6656
gen 6657
gen 6658
gen 6659
mp 414 6616 6660
intro 6661
= 5996 116
imp 6663 83
imp 255 6664
imp 6665 83
imp 6666 83
all 6667
imp 6668 83
imp 251 6669
imp 6670 83
imp 5834 6671
imp 6672 83
imp 6673 83
all 6674
= 231 297
imp 6676 83
imp 230 6677
imp 6678 83
imp 6679 83
all 6680
imp 6681 83
imp 278 6682
imp 6683 83
imp 274 6684
imp 6685 83
imp 6686 83
all 6687
imp 6688 83
spec 286 20 540
spec 6689 8 6690
= 28 116
imp 6692 83
all 6693
imp 6694 83
+ 8 70
= 6696 101
spec 6693 70 540
+ 20 137
= 6699 0
= 136 297
imp 6701 83
imp 332 6702
imp 6703 83
imp 6704 83
all 6705
imp 6706 83
imp 1664 6707
imp 6708 83
imp 6265 6709
imp 6710 83
= 0 116
imp 557 6712
= 6280 297
imp 6714 83
all 6715
imp 6716 83
imp 6717 83
imp 255 6718
imp 6719 83
imp 1664 6720
imp 6721 83
imp 6713 6722
imp 6723 83
imp 6724 6663
imp 6711 6725
= 116 1
imp 6727 246
+ 6359 0
= 6729 470
imp 6730 83
imp 6368 6731
imp 6732 83
imp 6733 83
all 6734
imp 6735 83
imp 4846 6736
imp 6737 83
imp 6728 6738
imp 6739 83
= 0 297
imp 6727 6741
+ 477 8
= 6743 470
imp 6744 83
all 6745
imp 6746 83
imp 6747 83
imp 332 6748
imp 6749 83
imp 4846 6750
imp 6751 83
imp 6742 6752
imp 6753 83
imp 6754 335
imp 6740 6755
all 6756
= 257 733
imp 6758 83
imp 255 6759
imp 6760 83
imp 6761 83
all 6762
imp 6763 83
imp 251 6764
imp 6765 83
imp 247 6766
imp 6767 83
= 0 470
imp 245 6769
= 355 733
imp 6771 83
all 6772
imp 6773 83
imp 6774 83
imp 230 6775
imp 6776 83
imp 251 6777
imp 6778 83
imp 6770 6779
imp 6780 83
= 231 470
imp 6781 6782
imp 6768 6783
all 6784
all 6785
spec 378 101 540
spec 6786 20 6787
spec 6757 0 6788
spec 6726 8 6789
mp 6673 6790 540
mp 432 6791 540
* 0 20
+ 6793 8
+ 137 20
= 0 6795
= 6795 45
* 0 101
= 354 6798
spec 66 20 540
spec 6799 0 6800
refl 382
law 6802
subst 6797 70 6793 6801 6803
subst 6796 382 6794 6804 6803
+ 8 6793
= 28 45
spec 18 8 540
spec 6807 6793 6808
= 6699 28
refl 6696
law 6811
subst 6810 70 6793 6801 6812
subst 6700 6806 6794 6809 6813
subst 6700 6794 382 6805 6814
subst 6700 382 101 6792 6815
mp 6697 6698 6816
intro 6817
mp 6695 540 6818
intro 6819
gen 6820
mp 6675 6691 6821
intro 6822
dne 6823
intro 6824
gen 6825
gen 6826
gen 6827
mp 401 6662 6828
intro 6829
imp 557 245
+ 323 0
= 6832 297
imp 6833 83
imp 332 6834
imp 6835 83
imp 6836 83
all 6837
imp 6838 83
imp 1664 6839
imp 6840 83
imp 6831 6841
imp 6842 83
imp 6724 261
imp 6843 6844
imp 1664 6845
imp 6754 338
imp 6740 6847
imp 4846 6848
all 6849
imp 6782 83
imp 230 6851
imp 6852 83
imp 6781 6853
imp 6768 6854
imp 251 6855
all 6856
all 6857
spec 372 101 540
spec 6858 20 6859
spec 6850 8 6860
spec 6846 0 6861
mp 251 6862 6581
mp 268 6863 540
mp 366 6864 540
mp 232 540 540
intro 6866
intro 6867
mp 234 6865 6868
intro 6869
dne 6870
mp 232 540 6871
intro 6872
+ 256 8
= 6874 0
= 6874 16
= 256 0
= 256 6793
refl 69
law 6879
subst 6878 20 1 540 6880
subst 6877 663 1 1082 6881
refl 231
law 6883
subst 6876 69 1 6882 6884
subst 6875 5 0 5971 6885
subst 6875 0 101 6592 6886
mp 232 540 6887
intro 6888
mp 6328 6873 6889
intro 6890
dne 6891
intro 6892
intro 6893
gen 6894
gen 6895
gen 6896
gen 6897
mp 379 6830 6898
intro 6899
mp 265 540 540
intro 6901
intro 6902
mp 267 540 6903
intro 6904
dne 6905
mp 251 6906 540
= 6874 116
imp 6908 83
imp 544 6909
imp 6910 83
* 297 116
+ 6912 0
= 6913 470
imp 6914 83
imp 6368 6915
imp 6916 83
= 8 20
imp 6918 83
imp 2357 6919
= 149 297
imp 6921 83
all 6922
imp 6923 83
+ 323 8
= 6925 297
imp 6926 83
imp 6924 6927
imp 6928 83
= 318 470
imp 6930 83
all 6931
imp 6932 83
+ 6912 20
= 6934 470
imp 6935 83
imp 6933 6936
imp 6937 83
imp 6374 6425
imp 6938 6939
= 296 733
imp 6941 83
all 6942
imp 6943 83
* 470 297
+ 6945 101
= 6946 733
imp 6947 83
imp 6944 6948
imp 6949 83
imp 2357 83
imp 3352 6951
imp 6952 83
imp 6398 6953
imp 6950 6954
all 6955
* 733 470
+ 6957 20
= 6958 754
imp 6959 83
imp 6408 6960
imp 6961 83
imp 1011 341
imp 6963 83
imp 6423 6964
imp 6962 6965
all 6966
all 6967
spec 6455 101 6472
spec 6968 8 6969
spec 6956 0 6970
spec 6940 20 6971
mp 6929 6972 540
mp 6343 6973 540
mp 6918 540 540
intro 6975
intro 6976
mp 6920 6974 6977
intro 6978
dne 6979
subst 6917 8 20 6980 540
intro 6981
mp 6343 6982 6488
mp 328 540 6983
intro 6984
gen 6985
mp 6337 540 6986
intro 6987
dne 6988
intro 6989
mp 6338 6990 6502
intro 6991
mp 544 6992 6510
intro 6993
mp 1664 6523 540
mp 6341 6994 6995
intro 6996
mp 258 540 540
intro 6998
intro 6999
mp 260 540 7000
intro 7001
dne 7002
mp 258 6997 7003
intro 7004
mp 255 540 540
intro 7006
intro 7007
mp 260 540 7008
intro 7009
dne 7010
mp 255 7005 7011
intro 7012
mp 261 7013 540
mp 6911 540 7014
intro 7015
gen 7016
mp 263 6907 7017
intro 7018
dne 7019
intro 7020
intro 7021
intro 7022
gen 7023
gen 7024
gen 7025
gen 7026
mp 373 6900 7027
intro 7028
= 297 173
imp 7030 83
all 7031
spec 201 116 540
= 196 208
imp 7034 83
all 7035
imp 7036 83
imp 626 200
imp 5175 7038
spec 654 148 655
spec 7039 116 7040
imp 91 206
spec 155 1 540
spec 7042 20 7043
mp 549 7044 6576
mp 7037 7041 7045
intro 6486
intro 7047
mp 327 540 7048
intro 7049
dne 7050
mp 322 7046 7051
mp 4846 7033 7052
= 116 20
imp 339 83
imp 7054 7055
imp 7056 83
= 296 9
imp 7058 83
all 7059
imp 7060 83
* 173 116
+ 7062 101
= 7063 470
imp 7064 83
imp 7061 7065
imp 7066 83
* 173 20
+ 7068 8
= 7069 470
imp 7070 83
imp 153 7071
imp 7072 83
= 102 297
imp 7074 83
all 7075
imp 7076 83
= 3693 8
imp 7078 83
all 7079
imp 7080 83
= 11 470
imp 7082 83
all 7083
imp 7084 83
imp 7085 1369
imp 7081 7086
spec 194 116 540
spec 7087 20 7088
= 318 148
imp 7090 83
all 7091
imp 7092 83
* 9 101
+ 7094 20
= 7095 733
+ 58 116
= 7097 733
imp 7098 631
imp 7096 7099
imp 7093 7100
= 296 208
imp 7102 83
all 7103
imp 7104 83
* 148 8
+ 7106 101
= 7107 754
* 148 0
+ 7109 297
= 7110 754
imp 7111 184
imp 7108 7112
imp 7105 7113
all 7114
= 3058 295
imp 7116 83
all 7117
imp 7118 83
* 208 8
+ 7120 116
= 7121 6430
+ 213 20
= 7123 6430
imp 7124 184
imp 7122 7125
imp 7119 7126
all 7127
all 7128
= 304 6456
= 307 6456
imp 7131 184
imp 7130 7132
imp 302 7133
all 7134
all 7135
all 7136
v n11
= 304 7138
= 307 7138
imp 7140 184
imp 7139 7141
imp 302 7142
all 7143
all 7144
all 7145
all 7146
spec 316 470 540
spec 7147 0 7148
spec 7137 8 7149
spec 7129 101 7150
spec 7115 20 7151
spec 7101 116 7152
mp 153 7153 540
mp 7070 7154 540
mp 7064 7155 540
mp 4487 7089 7156
= 3058 148
imp 7158 83
all 7159
imp 7160 83
* 9 297
+ 7162 116
= 7163 733
+ 58 20
= 7165 733
imp 7166 7085
imp 7164 7167
imp 7161 7168
= 3070 208
imp 7170 83
all 7171
imp 7172 83
+ 7106 297
= 7174 754
+ 7109 101
= 7176 754
imp 7177 184
imp 7175 7178
imp 7173 7179
all 7180
= 3084 295
imp 7182 83
all 7183
imp 7184 83
+ 7120 470
= 7186 6430
imp 7187 7125
imp 7185 7188
all 7189
all 7190
spec 7137 101 7149
spec 7191 8 7192
spec 7181 116 7193
spec 7169 20 7194
mp 7061 7195 540
mp 7064 7196 540
mp 7070 7197 540
mp 7077 7157 7198
mp 7054 540 7199
+ 7062 8
= 7063 7201
= 5872 45
imp 7203 7054
= 6034 16
imp 7205 3352
all 7206
spec 49 101 540
spec 7207 8 7208
spec 7204 7062 7209
= 7163 0
= 733 0
= 7095 7165
refl 116
law 7214
subst 6741 116 20 7199 7215
refl 7069
law 7217
subst 7213 20 116 7216 7218
= 0 7095
subst 7220 7069 470 540 7218
subst 7212 7069 7201 7219 7221
subst 7211 470 7201 7222 540
mp 7202 7210 7223
mp 339 7200 7224
intro 7225
intro 7226
mp 7070 540 540
intro 7228
intro 7229
mp 7072 540 7230
intro 7231
dne 7232
mp 7070 7227 7233
intro 7234
mp 153 540 540
intro 7236
intro 7237
mp 7072 540 7238
intro 7239
dne 7240
mp 153 7235 7241
intro 7242
+ 6798 20
= 7244 733
imp 7245 83
imp 4919 7246
imp 7247 83
subst 7248 297 173 540 540
mp 7073 7243 7249
intro 7250
mp 7064 540 540
intro 7252
intro 7253
mp 7066 540 7254
intro 7255
dne 7256
mp 7064 7251 7257
intro 7258
mp 7061 540 540
intro 7260
intro 7261
mp 7066 540 7262
intro 7263
dne 7264
mp 7061 7259 7265
intro 7266
+ 6007 116
= 7268 733
imp 7269 83
imp 4546 7270
imp 7271 83
subst 7272 297 173 540 540
mp 7067 7267 7273
mp 7057 540 7274
intro 7275
gen 7276
mp 7032 7053 7277
intro 7278
dne 7279
intro 7280
intro 7281
gen 7282
gen 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 351 7029 7288
intro 7289
* 298 20
+ 7291 116
s 7292
+ 7293 0
= 7294 7292
imp 7295 83
all 7296
imp 7297 83
spec 161 304 540
* 298 8
+ 7300 101
+ 7301 0
= 7302 7292
imp 7303 83
all 7304
imp 7305 83
= 7294 7301
imp 7307 83
all 7308
imp 7309 83
* 2003 101
+ 7311 297
s 7312
+ 7313 0
* 2003 20
+ 7315 116
= 7314 7316
imp 7317 83
all 7318
imp 7319 83
+ 7316 0
= 7321 8
imp 7322 83
all 7323
imp 7324 83
= 7314 8
imp 7326 83
all 7327
imp 7328 83
imp 7325 7329
imp 7320 7330
* 3083 116
+ 7332 470
s 7333
+ 7334 0
= 7335 20
imp 7336 83
all 7337
imp 7338 83
= 7335 8
imp 7340 83
all 7341
imp 7342 83
imp 97 7343
imp 7339 7344
all 7345
s 304
spec 114 7347 540
spec 7346 307 7348
spec 7331 304 7349
+ 7291 298
+ 7351 0
= 7352 7301
imp 7353 83
all 7354
imp 7355 83
= 7294 7351
imp 7357 83
all 7358
imp 7359 83
+ 7311 2003
= 7314 7361
imp 7362 83
all 7363
imp 7364 83
+ 7361 0
= 7366 8
imp 7367 83
all 7368
imp 7369 83
imp 7370 7329
imp 7365 7371
+ 303 295
spec 7346 7373 7348
spec 7372 307 7374
+ 7291 295
+ 7376 0
= 7377 7351
imp 7378 83
all 7379
imp 7380 83
= 7294 7376
imp 7382 83
all 7383
imp 7384 83
+ 7311 298
= 7314 7386
imp 7387 83
all 7388
imp 7389 83
+ 7386 0
= 7391 8
imp 7392 83
all 7393
imp 7394 83
imp 7395 7329
imp 7390 7396
+ 303 208
spec 7346 7398 7348
spec 7397 7373 7399
= 7347 7398
= 7293 0
imp 7402 7329
spec 99 7347 540
spec 7403 7398 7404
= 0 7376
addS 303 101
law 7407
refl 7398
law 7409
subst 7406 7398 7347 7408 7410
mp 7401 7405 7411
mp 7385 7400 7412
+ 7291 0
= 7414 7291
imp 7415 83
all 7416
imp 7417 83
+ 7311 0
= 7419 7311
imp 7420 83
all 7421
imp 7422 83
+ 7311 8
= 7391 7424
imp 7425 83
all 7426
imp 7427 83
imp 4546 7428
imp 7423 7429
+ 7332 0
= 7431 7332
imp 7432 83
all 7433
imp 7434 83
+ 7332 20
+ 7436 0
+ 7332 8
= 7437 7438
imp 7439 83
all 7440
imp 7441 83
imp 97 7442
imp 7435 7443
all 7444
s 754
* 7446 297
+ 7447 0
= 7448 101
imp 7449 83
all 7450
imp 7451 83
+ 7447 20
+ 7453 0
= 7454 124
imp 7455 83
all 7456
imp 7457 83
imp 97 7458
imp 7452 7459
all 7460
all 7461
spec 133 303 540
spec 7462 303 7463
spec 7445 208 7464
spec 7430 295 7465
spec 86 303 540
mp 7418 7466 7467
mp 302 7468 540
mp 7381 7413 7469
mp 7360 7375 7470
+ 7300 0
= 7472 7301
imp 7473 83
all 7474
imp 7475 83
= 7352 7300
imp 7477 83
all 7478
imp 7479 83
= 7366 7315
imp 7481 83
all 7482
imp 7483 83
+ 7315 0
= 7485 8
imp 7486 83
all 7487
imp 7488 83
imp 7489 7370
imp 7484 7490
+ 7332 3083
+ 7492 0
= 7493 20
imp 7494 83
all 7495
imp 7496 83
= 7493 8
imp 7498 83
all 7499
imp 7500 83
imp 97 7501
imp 7497 7502
all 7503
spec 114 7373 540
spec 7504 306 7505
spec 7491 307 7506
* 298 148
+ 7508 0
= 7509 7300
imp 7510 83
all 7511
imp 7512 83
= 7352 7508
imp 7514 83
all 7515
imp 7516 83
* 2003 208
= 7366 7518
imp 7519 83
all 7520
imp 7521 83
+ 7518 0
= 7523 8
imp 7524 83
all 7525
imp 7526 83
imp 7527 7370
imp 7522 7528
* 295 9
spec 7504 7530 7505
spec 7529 306 7531
= 7373 7530
= 7351 0
imp 7534 7370
spec 99 7373 540
spec 7535 7530 7536
= 0 7508
mulS 295 8
law 7539
refl 7530
law 7541
subst 7538 7530 7373 7540 7542
mp 7533 7537 7543
mp 7517 7532 7544
= 3058 298
imp 7546 83
all 7547
imp 7548 83
= 3070 2003
imp 7550 83
all 7551
imp 7552 83
* 2003 8
= 7523 7554
imp 7555 83
all 7556
imp 7557 83
imp 4919 7558
imp 7553 7559
= 3084 3083
imp 7561 83
all 7562
imp 7563 83
* 3083 20
+ 7565 0
* 3083 8
= 7566 7567
imp 7568 83
all 7569
imp 7570 83
imp 97 7571
imp 7564 7572
all 7573
+ 7446 0
= 7575 101
imp 7576 83
all 7577
imp 7578 83
* 7446 20
+ 7580 0
= 7581 137
imp 7582 83
all 7583
imp 7584 83
imp 97 7585
imp 7579 7586
all 7587
all 7588
spec 146 295 540
spec 7589 295 7590
spec 7574 9 7591
spec 7560 0 7592
spec 86 295 540
mp 7549 7593 7594
mp 166 7595 540
mp 7513 7545 7596
mp 7480 7507 7597
= 307 307
spec 7474 20 540
refl 307
law 7601
mp 7599 7600 7602
intro 7603
mp 7476 7598 7604
mp 7356 7471 7605
mp 7310 7350 7606
= 307 304
= 7301 0
imp 7609 7325
spec 99 307 540
spec 7610 304 7611
= 0 7292
refl 304
law 7614
subst 7613 304 297 540 7615
subst 7609 297 304 7616 540
mp 7608 7612 7617
mp 7306 7607 7618
mp 7298 7299 7619
intro 7620
mp 166 7621 5953
intro 7622
dne 7623
intro 7624
intro 7625
intro 7626
gen 7627
gen 7628
gen 7629
gen 7630
gen 7631
gen 7632
mp 317 7290 7633
intro 7634
imp 503 83
spec 190 0 540
spec 189 8 7637
imp 110 83
imp 7639 397
spec 186 8 540
spec 7640 0 7641
mp 180 7642 540
mp 184 7638 7643
imp 340 110
spec 99 8 540
spec 7645 0 7646
subst 503 0 8 540 6594
mp 93 7647 7648
mp 97 540 7649
intro 7650
mp 7636 7644 7651
intro 7652
gen 7653
gen 7654
mp 294 7635 7655
intro 7656
= 231 116
imp 7658 83
imp 230 7659
imp 7660 83
imp 7661 83
all 7662
imp 7663 83
imp 7664 83
all 7665
imp 7666 83
imp 200 7667
spec 243 8 540
spec 7668 0 7669
spec 6528 0 6529
spec 91 0 540
mp 91 7671 7672
subst 171 1 0 540 1605
mp 171 540 7674
intro 7675
mp 6526 7673 7676
mp 200 7670 7677
imp 6675 83
imp 338 83
all 7680
imp 7681 83
imp 1664 7682
imp 7683 83
imp 6279 7684
imp 7685 83
imp 7686 83
all 7687
imp 7688 83
spec 7687 8 540
imp 261 6843
imp 338 6740
all 7692
imp 6853 6768
all 7694
all 7695
spec 272 101 540
spec 7696 20 7697
spec 7693 8 7698
spec 7691 0 7699
mp 235 7700 540
mp 268 7690 7701
intro 7702
mp 7689 540 7703
intro 7704
gen 7705
mp 237 540 7706
intro 7707
dne 7708
mp 7679 540 7709
intro 7710
gen 7711
mp 240 7678 7712
intro 7713
dne 7714
mp 285 540 7715
intro 7716
imp 171 1599
+ 6301 0
= 7719 20
imp 7720 83
imp 291 7721
imp 7722 83
imp 7723 83
all 7724
imp 7725 83
imp 200 7726
imp 7727 83
imp 7718 7728
imp 7729 83
spec 283 1 540
mp 7718 540 5855
imp 200 6526
spec 169 1 540
spec 7733 0 7734
mp 200 7735 540
subst 503 0 1 540 6594
mp 1567 7736 7737
intro 7738
dne 7739
intro 7740
mp 7727 7732 7741
intro 7742
mp 7730 7731 7743
intro 7744
mp 285 540 7745
intro 7746
mp 172 7717 7747
intro 7748
dne 7749
gen 7750
gen 7751
mp 287 7657 7752
intro 7753
spec 7733 20 7734
= 196 148
imp 7756 83
all 7757
imp 7758 83
imp 166 200
imp 7759 7760
spec 654 173 655
spec 7761 20 7762
spec 7042 0 7043
mp 91 7764 7672
mp 206 7763 7765
mp 230 540 540
intro 7767
intro 7768
mp 234 540 7769
intro 7770
dne 7771
mp 230 7766 7772
mp 251 7755 7773
refl 20
law 7775
subst 352 20 1 540 7776
mp 6573 7774 7777
intro 7778
dne 7779
intro 7780
mp 247 540 7781
spec 262 0 540
mp 235 7783 540
intro 7784
intro 7785
mp 265 7782 7786
intro 7787
intro 7788
gen 7789
gen 7790
gen 7791
gen 7792
mp 273 7754 7793
intro 7794
spec 201 0 540
mp 200 7796 540
imp 6669 83
all 7798
imp 7799 83
imp 6682 83
all 7801
imp 7802 83
refl 8
law 7804
subst 380 8 173 540 7805
= 10 148
imp 7807 83
all 7808
imp 7809 83
+ 7109 8
= 7811 116
imp 7812 83
all 7813
imp 7814 83
imp 7815 83
imp 7810 7816
imp 7817 83
imp 7818 83
all 7819
spec 225 0 540
spec 224 20 7821
= 10 295
imp 7823 83
all 7824
imp 7825 83
+ 7120 0
= 7827 297
imp 7828 83
imp 7826 7829
imp 7830 83
imp 7831 83
all 7832
imp 7833 83
imp 7834 83
all 7835
imp 7836 83
= 10 298
imp 7838 83
all 7839
imp 7840 83
+ 303 0
= 7842 470
imp 7843 83
imp 7841 7844
imp 7845 83
imp 7846 83
all 7847
imp 7848 83
imp 7849 83
all 7850
imp 7851 83
spec 7850 0 540
= 149 208
imp 7854 83
all 7855
imp 7856 83
imp 7857 7813
imp 7858 83
spec 7832 8 540
mp 7857 540 540
mp 7812 7861 540
intro 7862
mp 7859 7860 7863
intro 7864
mp 7834 7853 7865
intro 7866
mp 7852 540 7867
intro 7868
gen 7869
mp 7814 540 7870
intro 7871
dne 7872
intro 7873
mp 7815 540 540
intro 7875
intro 7876
mp 7817 540 7877
intro 7878
dne 7879
mp 7815 7874 7880
intro 7881
mp 7810 540 540
intro 7883
intro 7884
mp 7817 540 7885
intro 7886
dne 7887
mp 7810 7882 7888
intro 7889
mp 7818 7890 540
mp 7837 540 7891
intro 7892
gen 7893
mp 7820 7822 7894
intro 7895
dne 7896
subst 7803 173 8 7806 7897
mp 7800 540 7898
intro 7899
gen 7900
mp 176 7797 7901
intro 7902
dne 7903
intro 7904
gen 7905
gen 7906
mp 244 7795 7907
intro 7908
= 214 148
imp 7910 83
all 7911
imp 7912 83
imp 7913 83
imp 212 7914
imp 7915 83
imp 7916 83
all 7917
imp 7918 83
imp 224 7919
all 7920
= 7811 1
imp 7922 83
all 7923
imp 7924 83
imp 7925 83
imp 7810 7926
imp 7927 83
imp 7928 83
all 7929
imp 7930 83
ind 224
+ 58 1
= 7933 1
imp 7934 83
all 7935
imp 7936 83
imp 7937 83
imp 206 7938
imp 7939 83
spec 7929 1 540
spec 206 0 540
mp 206 540 7942
* 173 1
+ 7944 1
= 7945 1
spec 7935 1 540
* 9 1
+ 7948 1
= 7949 0
mul0 173
law 7951
add0 7944
law 7953
subst 7950 7944 1 7952 7954
mp 7946 7947 7955
intro 7956
mp 7937 7943 7957
intro 7958
mp 7940 7941 7959
intro 7960
mp 7931 7932 7961
+ 306 8
= 7963 208
imp 7964 83
all 7965
imp 7966 83
imp 7967 83
imp 7826 7968
imp 7969 83
imp 7970 83
all 7971
imp 7972 83
mp 218 540 540
intro 7974
intro 7975
mp 220 540 7976
intro 7977
dne 7978
* 298 0
+ 7980 8
= 7981 295
imp 7982 83
all 7983
imp 7984 83
imp 7985 83
imp 7841 7986
imp 7987 83
imp 7988 83
all 7989
imp 7990 83
= 9 208
imp 7992 83
s 148
+ 7994 0
= 7995 295
imp 7996 83
all 7997
imp 7998 83
+ 306 148
= 8000 208
imp 8001 83
all 8002
imp 8003 83
imp 8004 83
imp 7999 8005
imp 8006 83
spec 7989 9 540
= 149 295
imp 8009 83
all 8010
imp 8011 83
= 148 0
imp 8013 83
s 208
+ 8015 0
= 8016 8
imp 8017 83
all 8018
imp 8019 83
imp 8014 8020
imp 4919 8021
spec 190 9 540
spec 8022 208 8023
mp 8012 8024 540
mp 7993 8025 540
mp 7999 540 8026
+ 213 9
= 8028 148
spec 8002 0 540
+ 303 148
= 8031 0
s 214
+ 303 20
s 8034
= 8035 173
refl 8033
law 8037
subst 8036 214 20 540 8038
addS 213 8
law 8040
subst 8032 8033 148 8039 8041
mp 8029 8030 8042
intro 8043
mp 8004 8027 8044
intro 8045
mp 8007 8008 8046
intro 8047
mp 7991 540 8048
intro 8049
+ 306 1
= 8051 208
imp 8052 83
all 8053
imp 8054 83
imp 8055 83
imp 5175 8056
imp 8057 83
spec 7989 1 540
spec 206 101 540
mp 5175 540 8060
* 208 173
+ 8062 1
= 8063 148
spec 8053 173 540
+ 7530 1
= 8066 0
+ 213 208
= 7373 0
+ 64 0
+ 64 148
= 8070 8071
= 0 148
refl 9
law 8074
subst 8073 9 208 540 8075
subst 5186 208 9 8076 5188
+ 58 9
refl 8078
law 8079
subst 8072 9 208 8077 8080
subst 8069 8028 148 8042 8081
mulS 208 0
law 8083
add0 8062
law 8085
subst 8067 8062 8068 8084 8086
subst 8067 8068 148 8082 8087
mp 8064 8065 8088
intro 8089
mp 8055 8061 8090
intro 8091
mp 8058 8059 8092
intro 8093
mp 7991 540 8094
intro 8095
mp 7993 8050 8096
intro 8097
dne 8098
mp 7991 540 8099
intro 8100
gen 8101
mp 217 7979 8102
intro 8103
dne 8104
intro 8105
mp 212 540 540
intro 8107
intro 8108
mp 220 540 8109
intro 8110
dne 8111
mp 212 8106 8112
mp 7973 540 8113
intro 8114
gen 8115
mp 223 540 8116
intro 8117
dne 8118
intro 8119
gen 8120
mp 7921 7962 8121
gen 8122
mp 226 7909 8123
intro 8124
gen 7765
mp 207 8125 8126
intro 8127
spec 178 0 540
mp 172 8129 7739
intro 8130
gen 8131
mp 202 8128 8132
intro 8133
= 149 20
imp 8135 83
all 8136
imp 8137 83
spec 161 8 540
= 318 20
imp 8140 83
all 8141
imp 8142 83
imp 97 4919
imp 8143 8144
= 296 20
imp 8146 83
all 8147
imp 8148 83
imp 97 626
imp 8149 8150
all 8151
spec 114 9 540
spec 8152 0 8153
spec 8145 8 8154
imp 341 4919
imp 110 8156
spec 190 8 540
spec 8157 0 8158
mp 97 8159 540
mp 167 8160 540
mp 166 8155 8161
mp 184 8162 540
mp 8138 8139 8163
intro 8164
dne 8165
intro 8166
intro 8167
gen 8168
gen 8169
mp 195 8134 8170
intro 8171
mp 172 8129 540
= 296 101
imp 8174 83
all 8175
imp 8176 83
spec 8175 0 540
+ 295 8
= 8179 0
= 0 122
refl 124
law 8182
subst 8181 124 20 540 8183
subst 352 20 124 8184 7776
= 8179 117
+ 54 6238
+ 101 173
+ 116 9
= 0 8189
= 8189 0
+ 101 196
+ 116 3063
= 8193 0
+ 54 102
+ 54 4503
= 8196 196
spec 5873 0 5874
refl 8195
law 8199
subst 8197 102 6238 8198 8200
+ 116 196
+ 54 117
= 8202 8203
+ 297 11
+ 8 3680
= 8205 8206
all 8207
spec 37 101 540
spec 8208 54 8209
spec 8204 0 8210
subst 8194 8195 8187 8201 8211
= 8189 117
refl 8188
law 8214
subst 8213 173 196 6227 8215
subst 8191 8192 8187 8212 8216
subst 8190 8188 8187 8217 8215
+ 658 8
= 8219 0
+ 658 0
= 8221 8203
+ 3063 0
+ 54 11
= 8223 8224
all 8225
spec 26 54 540
spec 8226 101 8227
spec 8222 0 8228
subst 8220 8195 8187 8201 8229
= 8179 16
s 2187
s 1046
= 8233 173
refl 8232
law 8235
subst 8234 2187 101 2189 8236
addS 101 1
law 8238
subst 4747 8232 208 8237 8239
subst 5292 517 208 8240 5481
subst 1998 517 1337 5875 8241
refl 318
law 8243
subst 8231 208 1337 8242 8244
subst 8180 4488 8187 8230 8245
subst 8180 8187 8188 8218 8246
subst 8186 173 8 7806 8247
subst 8180 124 20 8185 8248
mp 8140 8178 8249
intro 8250
mp 8177 540 8251
intro 8252
gen 8253
mp 176 8173 8254
intro 8255
dne 8256
mp 8143 540 8257
intro 8258
= 101 102
= 0 2187
refl 2382
law 8262
subst 8261 2382 20 2384 8263
subst 8260 1 0 7737 8264
subst 2357 28 8 540 8265
mp 40 540 8266
intro 8267
dne 8268
mp 8143 540 8269
intro 8270
mp 172 8259 8271
intro 8272
dne 8273
mp 8143 540 8274
intro 8275
gen 8276
mp 96 540 8277
intro 8278
dne 8279
intro 8280
intro 8281
gen 8282
gen 8283
mp 191 8172 8284
intro 8285
= 11 148
imp 8287 83
all 8288
imp 8289 83
imp 507 8290
all 8291
imp 186 8292
all 8293
imp 91 83
imp 8295 1651
all 8296
ind 186
mp 91 540 7672
intro 8299
dne 8300
intro 8301
gen 8302
mp 8297 8298 8303
= 28 208
imp 8305 83
all 8306
imp 8307 83
= 11 295
imp 8309 83
all 8310
imp 8311 83
spec 155 0 540
spec 154 20 8313
spec 6632 0 540
imp 6630 7061
spec 155 20 540
spec 8316 0 8317
mp 110 8318 540
subst 626 173 8 7806 8319
mp 8143 540 8320
intro 8321
mp 7639 8315 8322
mp 397 8314 8323
subst 8312 173 8 7806 8324
mp 8308 540 8325
intro 8326
gen 8327
mp 176 8173 8328
intro 8329
dne 8330
mp 8290 540 8331
intro 8332
= 11 208
imp 8334 83
all 8335
imp 8336 83
spec 91 9 540
subst 8337 1 0 7737 8338
mp 8290 540 8339
intro 8340
mp 172 8333 8341
intro 8342
dne 8343
intro 8344
gen 8345
intro 8346
gen 8347
mp 8294 8304 8348
mp 187 8286 8349
intro 8350
= 173 1
imp 8352 83
= 9 173
imp 8354 83
all 8355
imp 8356 83
imp 8353 8357
imp 178 8358
all 8359
imp 1599 83
= 1 173
imp 8362 83
all 8363
imp 8364 83
imp 8361 8365
ind 178
mp 1599 540 1605
intro 8368
dne 8369
intro 8370
mp 8366 8367 8371
= 173 173
spec 8355 0 540
refl 173
law 8375
mp 8373 8374 8376
intro 8377
intro 8378
intro 8379
gen 8380
mp 8360 8372 8381
mp 179 8351 8382
intro 8383
mp 166 8155 540
spec 99 0 540
spec 98 8 8386
subst 380 8 0 540 7805
mp 503 8387 8388
mp 184 8385 8389
mp 8138 8139 8390
intro 8391
intro 8392
gen 8393
gen 8394
mp 170 8384 8395
intro 8396
nz 0
law 8398
+ 8 173
= 8400 4078
+ 0 9
= 8402 2
= 9 1
imp 8403 8404
+ 0 148
= 8406 16
= 148 8
imp 8407 8408
all 8409
spec 49 173 540
spec 8410 1 8411
spec 8405 8 8412
+ 20 9
= 8414 0
+ 148 8
= 8416 0
= 0 2382
refl 4078
law 8419
subst 8418 4078 8 4080 8420
subst 8417 8 4078 8421 540
+ 54 16
= 0 8416
+ 1381 8
= 8425 0
+ 54 21
= 8427 196
spec 6807 0 6808
refl 8224
law 8430
subst 8428 11 16 8429 8431
+ 54 28
= 4479 8433
spec 8226 8 8227
spec 8434 0 8435
subst 8426 8224 8423 8432 8436
= 8416 16
spec 6807 54 6808
+ 20 54
= 0 8440
= 8440 0
s 2382
= 8443 173
refl 6214
law 8445
subst 8444 4078 8 4080 8446
addS 8 1
law 8448
subst 8442 6214 9 8447 8449
refl 6210
law 8451
subst 8441 6210 9 8450 8452
subst 8013 6210 3063 8439 8453
refl 10
law 8455
subst 8438 9 3063 8454 8456
subst 8417 8223 8423 8437 8457
subst 8424 10 8423 8458 8456
+ 8 196
+ 20 3063
= 8461 0
+ 20 196
= 8463 8433
+ 101 11
+ 8 102
= 8465 8466
all 8467
spec 37 8 540
spec 8468 54 8469
spec 8464 0 8470
subst 8462 8224 8423 8432 8471
= 8414 28
refl 8400
law 8474
subst 8473 173 196 6227 8475
subst 8415 8460 8423 8472 8476
subst 8415 8423 10 8459 8477
subst 8415 10 4078 8422 8478
mp 8401 8413 8479
mp 8352 8399 8480
mp 83 540 8481
intro 8482
gen 8483
mp 159 540 8484
intro 8485
dne 8486
intro 8487
gen 8488
mp 162 8397 8489
intro 8490
spec 7091 0 540
+ 208 8
= 8493 173
= 0 124
refl 28
law 8496
subst 8495 28 8 540 8497
subst 380 8 28 8498 7805
= 8493 0
+ 54 45
s 28
s 124
= 0 8503
= 8503 0
+ 45 54
+ 3739 54
= 8507 0
+ 0 1381
= 8460 8224
spec 37 0 540
spec 36 54 8511
spec 8510 20 8512
+ 0 8440
+ 8 517
= 8515 11
= 102 6238
spec 18 20 540
spec 8517 54 8518
refl 8514
law 8520
subst 8516 8440 1381 8519 8521
+ 3739 0
= 8523 8466
spec 26 0 540
spec 25 20 8525
spec 8524 54 8526
subst 8508 8514 8509 8522 8527
subst 8508 8509 8501 8513 8528
s 45
= 0 8507
+ 45 1
s 8532
+ 3739 1
s 8534
= 8535 173
add0 45
law 8537
refl 8533
law 8539
subst 8536 8532 45 8538 8540
addS 45 1
law 8542
subst 8508 8533 8530 8541 8543
refl 8506
law 8545
subst 8531 8506 8530 8544 8546
= 8503 173
spec 8517 0 8518
refl 8502
law 8550
subst 8548 28 45 8549 8551
subst 8505 8530 8506 8547 8552
subst 8505 8506 8501 8529 8553
subst 8504 8502 8501 8554 8551
+ 1337 8
= 8556 0
+ 54 124
= 8558 196
refl 8433
law 8560
subst 8559 28 45 8549 8561
= 4488 8195
spec 8226 20 8227
spec 8563 0 8564
subst 8557 8433 8501 8562 8565
= 8493 16
= 0 517
= 517 0
= 8232 173
refl 8443
law 8571
subst 8570 2382 20 2384 8572
addS 20 1
law 8574
subst 8569 8443 148 8573 8575
refl 8440
law 8577
subst 8568 8440 148 8576 8578
subst 1992 8440 1381 8519 8579
refl 149
law 8581
subst 8567 148 1381 8580 8582
subst 8500 4479 8501 8566 8583
subst 8500 8501 8502 8555 8584
subst 8494 28 8 8499 8585
mp 150 8492 8586
intro 8587
mp 7093 540 8588
intro 8589
gen 8590
mp 96 540 8591
intro 8592
dne 8593
intro 8594
gen 8595
gen 8596
mp 156 8491 8597
intro 8598
* 297 101
+ 8600 0
= 8601 135
imp 8602 83
all 8603
imp 8604 83
* 470 116
+ 8606 0
= 8607 8600
imp 8608 83
all 8609
imp 8610 83
* 8 101
+ 8612 6266
+ 8600 8613
= 8614 135
spec 8609 8613 540
* 20 116
+ 8617 64
+ 8606 8618
= 8619 6798
= 0 3698
refl 4847
law 8622
subst 8621 4847 116 540 8623
subst 6741 116 4847 8624 7215
* 3698 8
+ 8617 8626
+ 8606 8627
* 3698 0
= 8628 8629
= 0 4503
refl 102
law 8632
subst 8631 102 20 540 8633
subst 352 20 102 8634 7776
= 8628 0
* 101 297
+ 8612 8637
+ 6007 8638
+ 64 8639
* 4847 102
* 3698 4503
= 0 8642
= 8642 0
+ 8 297
* 8645 6238
+ 20 470
+ 8 116
* 8647 8648
= 8649 0
+ 64 8612
+ 6007 8637
+ 8651 8652
* 8 20
+ 8654 8617
* 116 470
+ 6015 8656
+ 8655 8657
= 8658 0
+ 8612 8652
+ 64 8660
+ 8617 8657
+ 8654 8662
+ 8654 0
= 8663 8664
+ 8617 6054
+ 8617 0
+ 6015 8667
= 8666 8668
+ 8637 11
+ 8637 0
+ 8 8671
= 8670 8672
all 8673
spec 37 8612 540
spec 8674 6007 8675
spec 8669 8637 8676
refl 8661
law 8678
subst 8665 8660 8639 8677 8679
+ 8655 0
+ 8654 8667
= 8681 8682
* 20 101
+ 8684 8
+ 8685 0
+ 8684 11
= 8686 8687
all 8688
spec 26 64 540
spec 8689 8612 8690
spec 8683 8652 8691
subst 8659 8661 8640 8680 8692
* 8 6238
* 297 6238
+ 8694 8695
* 20 8648
* 470 8648
+ 8697 8698
= 8699 0
+ 8651 8695
+ 8655 8698
= 8702 8681
= 8698 0
+ 477 8600
+ 5983 8606
= 8706 0
+ 6007 8600
+ 6015 8606
= 8709 6054
spec 6066 101 6067
refl 8708
law 8712
subst 8710 8600 8637 8711 8713
+ 0 8606
= 8706 8715
refl 8705
law 8717
subst 8716 477 6007 6068 8718
subst 8707 8708 8652 8714 8719
* 470 11
+ 5983 475
= 8721 8722
* 733 11
+ 5981 6056
= 8724 8725
all 8726
spec 74 297 540
spec 8727 0 8728
spec 8723 101 8729
subst 8704 8705 8652 8720 8730
refl 8701
law 8732
subst 8703 8695 8652 8731 8733
+ 0 8698
= 8699 8735
= 8697 0
+ 59 8612
+ 69 8617
+ 0 8617
= 8739 8740
= 70 6793
spec 66 8 540
spec 8742 0 8743
refl 8738
law 8745
subst 8741 59 64 8744 8746
* 101 11
+ 137 354
= 8748 8749
all 8750
spec 74 8 540
spec 8751 0 8752
spec 72 101 8753
subst 8737 8738 8651 8747 8754
refl 8696
law 8756
subst 8736 8694 8651 8755 8757
subst 8700 8701 8653 8734 8758
* 8647 0
+ 70 475
= 8760 8761
* 124 0
+ 354 59
= 8763 8764
all 8765
spec 80 8 540
spec 8766 297 8767
spec 8762 6238 8768
subst 8650 8696 8653 8759 8769
subst 8650 8653 8640 8693 8770
* 8645 102
* 8647 4503
= 8773 8760
refl 8772
law 8775
subst 8774 102 6238 8198 8776
* 0 4503
= 8642 8778
+ 0 470
= 3693 8780
spec 18 297 540
spec 8781 8 8782
refl 8641
law 8784
subst 8779 4847 8645 8783 8785
subst 8644 8772 8646 8777 8786
subst 8644 8646 8640 8771 8787
subst 8643 8641 8640 8788 8785
+ 6007 8612
+ 64 8790
+ 8637 8791
+ 6015 8617
+ 8654 8793
+ 8656 8794
= 8795 0
+ 8637 8790
+ 64 8797
+ 8656 8793
+ 8654 8799
= 8800 8664
= 8799 0
+ 8637 8612
+ 6007 8803
+ 8656 8617
+ 6015 8805
= 8806 6054
+ 8656 0
+ 0 8656
= 8808 8809
spec 18 8637 540
spec 8810 8612 8811
refl 8804
law 8813
subst 8807 8803 8638 8812 8814
+ 8656 6054
+ 6015 8808
= 8816 8817
* 297 733
+ 8819 11
+ 8819 0
+ 8 8821
= 8820 8822
all 8823
spec 37 8637 540
spec 8824 6007 8825
spec 8818 8612 8826
subst 8802 8804 8639 8815 8827
refl 8798
law 8829
subst 8801 8797 8639 8828 8830
+ 8656 8664
+ 8654 8808
= 8832 8833
spec 8824 64 8825
spec 8834 8790 8835
subst 8796 8798 8640 8831 8836
* 4847 0
+ 8612 8838
+ 8637 8839
+ 8656 8627
= 8841 8808
= 8627 0
+ 64 6007
+ 8612 8844
+ 8654 6015
+ 8617 8846
= 8847 0
+ 8612 6007
+ 64 8849
+ 8617 6015
+ 8654 8851
= 8852 8664
= 8667 8740
spec 18 8612 540
spec 8854 6007 8855
refl 8850
law 8857
subst 8853 8849 8790 8856 8858
+ 8617 8664
= 8860 8682
spec 8674 64 8675
spec 8861 6007 8862
subst 8848 8850 8791 8859 8863
= 8627 8667
= 8626 0
* 8645 0
* 8647 8
= 8868 0
+ 59 477
+ 69 5983
= 8871 0
+ 64 477
+ 8654 5983
= 8874 8664
refl 8873
law 8876
subst 8875 477 6007 6068 8877
+ 0 5983
= 8871 8879
refl 8870
law 8881
subst 8880 59 64 8744 8882
subst 8872 8873 8844 8878 8883
spec 8762 0 8768
subst 8869 8870 8844 8884 8885
= 8626 64
refl 8838
law 8888
subst 8887 4847 8645 8783 8889
subst 8866 8867 8844 8886 8890
refl 8839
law 8892
subst 8865 8838 8844 8891 8893
subst 8843 8845 8791 8864 8894
refl 8840
law 8896
subst 8842 8839 8791 8895 8897
+ 0 8627
= 8628 8899
+ 8600 8839
refl 8901
law 8902
subst 8900 8600 8637 8711 8903
subst 8636 8840 8792 8898 8904
subst 8636 8792 8640 8837 8905
subst 8636 8640 8641 8789 8906
subst 8630 102 20 8635 8907
subst 8620 4847 116 8625 8908
mp 8615 8616 8909
intro 8910
mp 8611 540 8911
intro 8912
gen 8913
mp 105 540 8914
intro 8915
dne 8916
mp 8605 540 8917
intro 8918
gen 8919
mp 120 540 8920
intro 8921
dne 8922
intro 8923
intro 8924
gen 8925
gen 8926
gen 8927
gen 8928
mp 147 8599 8929
intro 8930
+ 297 101
+ 8932 0
= 8933 122
imp 8934 83
all 8935
imp 8936 83
+ 470 116
+ 8938 0
= 8939 8932
imp 8940 83
all 8941
imp 8942 83
+ 8932 11
= 8944 122
spec 8941 11 540
+ 8938 21
= 8947 6238
= 8947 3699
= 8947 0
+ 8 3751
+ 0 8951
+ 4847 102
+ 3698 4503
= 0 8954
= 8954 0
+ 8645 6238
+ 8647 8648
= 8958 0
+ 0 3751
+ 8 8960
spec 8468 0 8469
spec 35 3751 8962
+ 297 6238
+ 8 8964
+ 470 8648
+ 20 8966
= 8967 28
= 8966 0
+ 0 8932
+ 8 8938
= 8971 11
spec 8781 101 8782
refl 8970
law 8974
subst 8972 8932 3751 8973 8975
+ 733 11
+ 8 4511
= 8977 8978
all 8979
spec 37 297 540
spec 8980 0 8981
spec 6135 101 8982
subst 8969 8970 8960 8976 8983
refl 8965
law 8985
subst 8968 8964 8960 8984 8986
+ 8647 0
+ 20 3693
= 8988 8989
+ 124 0
= 8991 8465
all 8992
spec 26 8 540
spec 8993 297 8994
spec 8990 6238 8995
subst 8959 8965 8961 8987 8996
subst 8959 8961 8952 8963 8997
+ 8645 102
+ 8647 4503
= 9000 8988
refl 8999
law 9002
subst 9001 102 6238 8198 9003
+ 0 4503
= 8954 9005
refl 8953
law 9007
subst 9006 4847 8645 8783 9008
subst 8956 8999 8957 9004 9009
subst 8956 8957 8952 8998 9010
subst 8955 8953 8952 9011 9008
+ 3751 16
+ 3770 6232
= 9014 0
+ 0 8645
+ 101 9016
+ 8 8647
+ 116 9018
= 9019 0
+ 101 8645
+ 0 9021
+ 116 8647
+ 8 9023
= 9024 11
+ 116 28
+ 20 117
= 9026 9027
spec 8208 8 8209
spec 9028 297 9029
refl 9022
law 9031
subst 9025 9021 8951 9030 9032
+ 116 11
+ 8 117
= 9034 9035
spec 8208 0 8209
spec 9036 8645 9037
subst 9020 9022 8952 9033 9038
+ 297 16
+ 101 9040
+ 470 6232
+ 116 9042
= 9043 117
= 9042 0
+ 0 4847
+ 8 3698
= 9047 11
refl 9046
law 9049
subst 9048 4847 8645 8783 9050
spec 6135 8 8982
subst 9045 9046 9016 9051 9052
refl 9041
law 9054
subst 9044 9040 9016 9053 9055
+ 3770 0
+ 116 3693
= 9057 9058
+ 4847 0
= 9060 8205
all 9061
spec 26 101 540
spec 9062 297 9063
spec 9059 16 9064
subst 9015 9041 9017 9056 9065
subst 9015 9017 8952 9039 9066
+ 3751 11
+ 3770 21
= 9069 9057
refl 9068
law 9071
subst 9070 11 16 8429 9072
+ 0 21
= 8947 9074
refl 8944
law 9076
subst 9075 8932 3751 8973 9077
subst 8950 9068 9013 9073 9078
subst 8950 9013 8952 9067 9079
subst 8950 8952 8953 9012 9080
subst 8949 102 20 8635 9081
subst 8948 4847 116 8625 9082
mp 8945 8946 9083
intro 9084
mp 8943 540 9085
intro 9086
gen 9087
mp 105 540 9088
intro 9089
dne 9090
mp 8937 540 9091
intro 9092
gen 9093
mp 120 540 9094
intro 9095
dne 9096
intro 9097
intro 9098
gen 9099
gen 9100
gen 9101
gen 9102
mp 134 8931 9103
intro 9104
= 9034 20
spec 4485 11 540
+ 297 21
= 9108 0
= 9108 16
= 0 3353
refl 4503
law 9112
subst 9111 4503 101 540 9113
refl 101
law 9115
subst 6712 101 4503 9114 9116
+ 0 8648
+ 4503 0
+ 3353 8
= 0 9120
= 9120 0
+ 8648 0
+ 20 297
+ 9124 8
= 9125 0
+ 8 5872
spec 35 116 8962
+ 20 4847
= 9129 28
spec 6035 0 6036
refl 9035
law 9132
subst 9130 117 5872 9131 9133
+ 9124 0
+ 20 3680
= 9135 9136
spec 8993 116 8994
spec 9137 0 9138
subst 9126 9035 9127 9134 9139
subst 9126 9127 9118 9128 9140
= 9120 16
spec 6035 8 6036
refl 9119
law 9144
subst 9142 4503 8648 9143 9145
subst 9122 9123 9118 9141 9146
subst 9121 9119 9118 9147 9145
+ 116 16
+ 297 6232
= 9150 0
+ 8 3353
= 9152 11
refl 9005
law 9154
subst 9153 4503 8648 9143 9155
spec 6136 0 6137
spec 8207 8 9157
subst 9151 9005 9118 9156 9158
= 9108 3680
refl 9034
law 9161
subst 9160 11 16 8429 9162
subst 9109 9149 9118 9159 9163
subst 9109 9118 9119 9148 9164
subst 9110 4503 101 9117 9165
subst 9109 102 20 8635 9166
mp 9106 9107 9167
intro 9168
mp 4487 540 9169
intro 9170
gen 9171
mp 105 540 9172
intro 9173
dne 9174
mp 581 540 9175
intro 9176
gen 9177
mp 105 540 9178
intro 9179
dne 9180
intro 9181
intro 9182
gen 9183
gen 9184
gen 9185
mp 115 9105 9186
intro 9187
= 4078 0
spec 95 1 540
= 2382 0
subst 9191 8 0 540 4080
mp 9189 9190 9192
intro 9193
intro 9194
gen 9195
gen 9196
mp 100 9188 9197
intro 9198
spec 89 0 540
mp 6 9200 5971
intro 9201
gen 9202
mp 92 9199 9203
intro 9204
spec 84 1 540
mp 3 9206 6217
intro 9207
gen 9208
mp 87 9205 9209
intro 9210
* 453 8
= 9212 0
* 0 21
* 8 453
= 9215 0
+ 6793 64
+ 8612 8654
= 9218 0
+ 70 64
+ 137 8654
= 9221 5996
spec 66 0 540
spec 65 8 9223
refl 9220
law 9225
subst 9222 64 59 9224 9226
+ 0 8654
= 9218 9228
spec 65 20 9223
refl 9217
law 9231
subst 9229 6793 70 9230 9232
subst 9219 9220 77 9227 9233
* 8 102
+ 8612 59
= 9235 9236
spec 74 0 540
spec 73 20 9238
spec 9237 8 9239
subst 9216 9217 77 9234 9240
* 453 0
* 0 453
= 9242 9243
spec 66 21 540
spec 9244 0 9245
subst 9213 9214 77 9241 9246
gen 9247
gen 9248
gen 9249
mp 81 9211 9250
intro 9251
* 20 8400
* 20 173
+ 69 9254
= 9253 9255
imp 72 9256
all 9257
* 8 2
+ 59 6301
= 9259 9260
ind 72
* 20 4078
= 9263 0
= 69 0
+ 59 1
+ 69 1
= 9267 231
= 0 6305
refl 6301
law 9270
subst 9269 6301 1 6310 9271
refl 9266
law 9273
subst 9268 1 6301 9272 9274
= 0 9267
add0 59
law 9277
subst 9276 9266 59 9278 9274
subst 9265 9266 9260 9275 9279
= 9263 70
refl 9259
law 9282
subst 9281 2 0 6217 9283
subst 9264 59 9260 9280 9284
mp 9261 9262 9285
* 101 8414
= 9287 0
* 20 12
s 21
* 101 9290
= 9291 0
+ 68 20
* 101 21
+ 9294 101
= 9295 0
+ 71 20
+ 256 137
+ 9298 101
= 9299 0
+ 70 20
+ 69 9301
+ 137 101
+ 256 9303
= 9304 257
* 101 9
= 0 9306
mulS 20 0
law 9308
refl 9254
law 9310
subst 9307 9254 9301 9309 9311
refl 9302
law 9313
subst 9305 9301 9254 9312 9314
+ 9298 0
+ 256 5996
= 9316 9317
+ 6925 0
+ 323 11
= 9319 9320
all 9321
spec 26 69 540
spec 9322 70 9323
spec 9318 20 9324
subst 9300 9302 9255 9315 9325
= 9295 6238
refl 9293
law 9328
subst 9327 68 71 540 9329
subst 9296 9297 9255 9326 9330
mulS 20 11
law 9332
subst 9292 9293 9255 9331 9333
= 9287 354
addS 8 0
law 9336
refl 9253
law 9338
subst 9335 8400 12 9337 9339
subst 9288 9289 9255 9334 9340
intro 9341
gen 9342
mp 9258 9286 9343
gen 9344
gen 9345
mp 75 9252 9346
intro 9347
* 8 173
* 173 8
= 9349 9350
imp 65 9351
all 9352
= 5870 51
ind 65
= 6301 0
= 0 663
refl 51
law 9358
subst 9357 51 1 1093 9359
mul0 0
law 9361
subst 9356 1 51 9360 9362
mp 9354 9355 9363
* 20 9
= 9365 0
+ 59 8
+ 69 20
= 9368 0
+ 64 8
* 9 20
= 0 9371
spec 62 0 540
spec 61 8 9373
refl 9350
law 9375
subst 9372 9350 9370 9374 9376
= 9368 45
refl 9367
law 9379
subst 9378 59 64 540 9380
subst 9369 9370 9350 9377 9381
mulS 8 0
law 9383
subst 9366 9367 9350 9382 9384
intro 9385
gen 9386
mp 9353 9364 9387
gen 9388
mp 67 9348 9389
intro 9390
* 9 173
+ 9349 173
= 9392 9393
imp 61 9394
all 9395
+ 5870 1
= 7944 9397
ind 61
= 7948 0
= 0 6302
add0 5870
law 9402
refl 9397
law 9404
subst 9401 9397 5870 9403 9405
= 0 6301
refl 5870
law 9408
subst 9407 5870 1 9362 9409
subst 1567 5870 9397 9406 9410
subst 9400 1 9397 9411 7952
mp 9398 9399 9412
* 148 9
= 9414 0
+ 7106 148
= 9416 0
+ 60 9
+ 69 8
+ 9419 148
= 9420 0
+ 60 8
s 9422
+ 9419 20
s 9424
= 9425 0
+ 9367 0
s 9427
+ 9368 8
s 9429
= 9430 0
+ 9367 173
+ 9368 9
= 9433 8402
= 0 9365
refl 9349
law 9436
subst 9435 9349 9367 9384 9437
refl 9432
law 9439
subst 9434 9367 9349 9438 9440
= 0 9433
addS 9367 0
law 9443
subst 9442 9432 9428 9444 9440
subst 9431 9432 9393 9441 9445
= 9425 173
+ 9419 0
+ 231 8
= 9448 9449
+ 6874 0
+ 257 8
= 9451 9452
all 9453
spec 32 59 540
spec 9454 0 9455
spec 9450 8 9456
refl 9423
law 9458
subst 9447 9422 9427 9457 9459
subst 9426 9428 9393 9446 9460
addS 60 8
law 9462
subst 9421 9423 9393 9461 9463
= 9416 8406
subst 9465 58 60 540 8080
subst 9417 9418 9393 9464 9466
mulS 9 0
law 9468
subst 9415 8078 9393 9467 9469
intro 9470
gen 9471
mp 9396 9413 9472
gen 9473
mp 63 9391 9474
intro 9475
* 54 173
= 9477 173
imp 56 9478
all 9479
* 54 1
= 9481 1
ind 56
mul0 54
law 9484
mp 9482 9483 9485
* 54 9
= 9487 0
+ 3794 54
= 9489 0
s 941
+ 3794 1
s 9492
= 9493 0
s 55
s 3794
= 9496 173
refl 9495
law 9498
subst 9497 55 0 540 9499
= 9493 173
add0 55
law 9502
refl 9491
law 9504
subst 9501 941 55 9503 9505
subst 9494 9495 173 9500 9506
addS 55 1
law 9508
subst 9490 9491 173 9507 9509
mulS 54 0
law 9511
subst 9488 944 173 9510 9512
intro 9513
gen 9514
mp 9480 9486 9515
mp 57 9476 9516
intro 9517
* 1 173
= 9519 1
imp 52 9520
all 9521
* 1 1
= 9523 1
ind 52
mul0 1
law 9526
mp 9524 9525 9527
* 1 9
= 9529 0
+ 663 1
= 9531 0
add0 51
law 9533
subst 9532 51 1 540 9534
mulS 1 0
law 9536
subst 9530 1534 1 9535 9537
intro 9538
gen 9539
mp 9522 9528 9540
mp 53 9518 9541
intro 9542
= 102 28
imp 9544 545
= 117 11
imp 9546 3346
all 9547
spec 43 20 540
spec 9548 8 9549
spec 9545 0 9550
= 124 0
= 3739 0
subst 9553 16 11 6637 540
subst 9552 45 11 9554 8549
mp 39 9551 9555
intro 9556
gen 9557
gen 9558
gen 9559
mp 50 9543 9560
intro 9561
+ 20 173
= 9563 8400
imp 9564 40
imp 41 9565
all 9566
= 4078 2
imp 9568 93
ind 41
subst 9191 2 0 6217 540
subst 340 4078 0 9571 8421
intro 9572
mp 9569 9570 9573
= 8502 12
inj 28 11
law 9576
+ 101 9
= 9578 0
subst 9579 8400 12 9337 540
= 0 9578
addS 20 0
law 9582
refl 9563
law 9584
subst 9581 9563 8502 9583 9585
subst 8505 9563 12 9580 9586
mp 9575 9577 9587
mp 39 540 9588
intro 9589
intro 9590
gen 9591
mp 9567 9574 9592
gen 9593
gen 9594
mp 44 9562 9595
intro 9596
+ 101 21
= 9598 0
+ 453 8
= 9600 0
+ 6232 0
+ 6233 0
+ 20 102
= 9603 9604
spec 8993 20 8994
spec 9605 0 9606
= 9600 16
spec 8517 8 8518
refl 22
law 9610
subst 9608 21 6232 9609 9611
subst 9601 9602 34 9607 9612
= 0 9600
+ 453 0
+ 101 28
= 9615 9616
= 9119 9034
all 9618
spec 26 20 540
spec 9619 8 9620
spec 9617 0 9621
subst 9614 22 23 9622 9611
subst 9599 22 34 9613 9623
gen 9624
gen 9625
gen 9626
mp 38 9597 9627
intro 9628
+ 20 16
+ 124 20
= 0 9631
spec 9619 0 9620
spec 8992 8 9633
refl 29
law 9635
subst 9632 29 9630 9634 9636
= 9598 102
refl 23
law 9639
subst 9638 11 16 8429 9640
subst 9599 9630 29 9637 9641
subst 9601 23 29 9642 9622
gen 9643
gen 9644
gen 9645
mp 33 9629 9646
intro 9647
+ 21 173
+ 20 8400
= 9649 9650
imp 24 9651
all 9652
+ 11 1
+ 8 2
= 9654 9655
ind 24
+ 21 1
= 9658 0
= 21 28
= 0 4078
refl 2
law 9662
subst 9661 2 0 6217 9663
refl 11
law 9665
subst 9660 0 2 9664 9666
add0 11
law 9668
subst 9659 11 9655 9667 9669
mp 9656 9657 9670
+ 453 9
= 9672 0
s 22
s 9600
= 9675 0
s 23
s 9598
= 9678 0
+ 20 12
+ 101 9290
= 9681 102
= 0 8414
subst 9683 8400 12 9337 8475
refl 9680
law 9685
subst 9682 12 8400 9684 9686
= 0 9681
addS 20 11
law 9689
subst 9688 9680 9677 9690 9686
subst 9679 9680 9650 9687 9691
= 9675 173
refl 9674
law 9694
subst 9693 22 23 540 9695
subst 9676 9677 9650 9692 9696
addS 21 0
law 9698
subst 9673 9674 9650 9697 9699
intro 9700
gen 9701
mp 9653 9671 9702
gen 9703
gen 9704
mp 27 9648 9705
intro 9706
+ 173 8
= 8400 9708
imp 17 9709
all 9710
= 2 5
ind 17
subst 9189 0 5 5974 6217
mp 9712 9713 9714
= 9290 0
s 16
+ 9 20
= 0 9718
spec 14 0 540
spec 13 8 9720
refl 9708
law 9722
subst 9719 9708 9717 9721 9723
= 9290 173
refl 12
law 9726
subst 9725 11 16 540 9727
subst 9716 9717 9708 9724 9728
subst 8415 12 9708 9729 9337
intro 9730
gen 9731
mp 9711 9715 9732
gen 9733
mp 19 9707 9734
intro 9735
+ 9 173
s 8400
= 9737 9738
imp 13 9739
all 9740
+ 173 1
= 9742 6213
ind 13
+ 9 1
= 9745 0
subst 8354 0 2 9664 8376
add0 173
law 9748
subst 9746 173 6213 9747 9749
mp 9743 9744 9750
+ 148 9
= 9752 0
s 10
s 8416
= 9755 0
s 12
s 9290
= 9758 173
refl 9757
law 9760
subst 9759 12 8400 9684 9761
= 9755 173
refl 9754
law 9764
subst 9763 10 12 540 9765
subst 9756 9757 9738 9762 9766
addS 9 0
law 9768
subst 9753 9754 9738 9767 9769
intro 9770
gen 9771
mp 9741 9751 9772
gen 9773
mp 15 9736 9774
intro 9775
+ 1 173
= 9777 173
imp 6 9778
all 9779
ind 6
mp 688 9781 2195
+ 1 9
= 9783 0
s 5
s 3673
= 9786 173
refl 9785
law 9788
subst 9787 5 0 540 9789
addS 1 0
law 9791
subst 9784 9785 173 9790 9792
intro 9793
gen 9794
mp 9780 9782 9795
mp 7 9776 9796
intro 9797
gen 6217
mp 4 9798 9799"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((Nat.succ 0) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n2) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n2) = 0))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → (((n1 = n2) → False) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))))) :=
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
