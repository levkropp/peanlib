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
= 0 1
v n1
s 1
= 3 4
imp 2 5
v n0
+ 4 7
v n4
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n2
s 15
+ 16 7
= 17 9
imp 18 11
all 19
imp 20 11
* 9 7
+ 22 15
= 23 4
imp 24 11
all 25
imp 26 11
imp 27 11
imp 21 28
imp 29 11
imp 14 30
imp 31 11
imp 6 32
imp 33 11
+ 15 3
= 7 35
imp 2 36
s 3
+ 38 7
= 39 9
imp 40 11
all 41
imp 42 11
+ 22 3
+ 0 15
= 44 45
imp 46 11
all 47
imp 48 11
imp 49 11
imp 43 50
imp 51 11
imp 14 52
imp 53 11
imp 37 54
imp 55 11
s 0
+ 57 7
= 58 9
imp 59 11
all 60
imp 61 11
+ 0 4
s 63
+ 64 7
= 65 9
imp 66 11
all 67
imp 68 11
+ 15 4
= 7 70
imp 69 71
imp 62 72
imp 56 73
imp 34 74
all 75
all 76
all 77
all 78"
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
= 5 20
imp 426 83
all 427
imp 428 83
imp 429 88
= 28 1
imp 431 83
all 432
imp 433 83
imp 434 171
imp 435 83
imp 430 436
imp 437 83
= 0 8
imp 438 439
all 440
all 441
+ 101 20
= 443 11
imp 340 444
imp 339 445
all 446
all 447
all 448
all 449
= 173 196
all 451
* 1 20
+ 453 0
= 8 454
imp 93 455
all 456
all 457
all 458
v n6
+ 460 297
= 461 20
+ 116 101
= 463 8
* 460 0
+ 465 116
* 297 0
+ 467 101
+ 466 468
= 469 382
imp 464 470
imp 462 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
imp 166 83
imp 480 184
all 481
all 482
= 28 54
imp 484 83
all 485
imp 486 83
= 11 443
imp 488 83
all 489
imp 490 83
s 54
+ 492 0
= 493 116
imp 494 83
all 495
imp 496 83
= 8 54
imp 497 498
s 443
+ 500 0
= 501 116
imp 502 83
all 503
imp 504 83
= 0 21
imp 505 506
+ 101 54
= 5 508
imp 509 83
all 510
imp 511 83
+ 20 54
= 5 513
imp 512 514
+ 508 0
= 516 1
imp 517 83
all 518
imp 519 83
imp 520 171
imp 521 83
imp 515 522
imp 523 83
+ 116 54
= 5 525
imp 526 83
all 527
imp 528 83
imp 529 509
+ 525 0
= 531 1
imp 532 83
all 533
imp 534 83
imp 535 171
imp 536 83
imp 530 537
imp 538 83
= 0 508
imp 539 540
hyp
spec 441 513 542
spec 541 0 543
= 101 1
imp 545 498
= 196 116
imp 547 83
all 548
imp 549 83
= 149 116
imp 551 83
all 552
imp 553 83
* 116 0
+ 555 20
= 556 54
imp 557 83
all 558
imp 559 83
imp 560 83
imp 554 561
imp 562 83
imp 550 563
imp 545 506
+ 555 8
= 566 443
imp 567 83
all 568
imp 569 83
imp 570 83
imp 255 571
imp 572 83
imp 550 573
+ 1 8
= 516 575
imp 576 83
all 577
imp 578 83
+ 575 0
= 580 508
imp 581 83
all 582
imp 583 83
+ 1 20
+ 585 0
= 586 8
imp 587 83
all 588
imp 589 83
= 11 585
imp 591 83
all 592
imp 593 83
= 575 0
imp 594 595
imp 590 596
spec 194 5 542
spec 597 513 598
s 508
+ 600 0
= 601 575
imp 602 83
all 603
imp 604 83
imp 605 83
s 525
+ 607 0
= 608 8
imp 609 83
all 610
imp 611 83
imp 612 83
= 11 525
imp 614 83
all 615
imp 616 83
imp 613 617
spec 482 513 542
spec 618 5 619
+ 54 443
+ 621 575
s 622
+ 623 0
= 624 622
imp 625 83
all 626
imp 627 83
+ 54 21
+ 629 5
spec 161 630 542
+ 21 600
+ 632 0
= 633 622
imp 634 83
all 635
imp 636 83
= 624 632
imp 638 83
all 639
imp 640 83
+ 54 463
+ 642 585
s 643
+ 644 0
+ 443 607
= 645 646
imp 647 83
all 648
imp 649 83
+ 646 0
= 651 8
imp 652 83
all 653
imp 654 83
= 645 8
imp 656 83
all 657
imp 658 83
imp 655 659
imp 650 660
+ 297 116
+ 54 662
+ 1 101
+ 663 664
s 665
+ 666 0
= 667 20
imp 668 83
all 669
imp 670 83
= 667 8
imp 672 83
all 673
imp 674 83
imp 97 675
imp 671 676
all 677
s 513
+ 11 679
s 630
spec 114 681 542
spec 678 680 682
spec 661 630 683
+ 681 1
= 685 680
spec 639 1 542
+ 623 1
= 688 0
* 54 8
* 54 20
* 1 101
+ 692 492
+ 691 693
+ 690 694
+ 55 695
= 0 632
= 632 0
+ 692 1
+ 453 699
+ 690 700
+ 55 701
* 1 8
+ 703 694
+ 51 704
+ 702 705
+ 701 704
= 707 695
+ 54 1
= 709 54
* 1 116
+ 711 1
+ 692 712
+ 691 713
* 54 101
+ 711 492
+ 715 716
+ 453 717
+ 714 718
+ 691 717
= 719 720
+ 55 714
+ 51 718
+ 722 723
+ 55 720
= 724 725
imp 721 726
imp 710 727
* 1 297
+ 729 1
+ 711 730
+ 715 731
* 54 116
+ 729 492
+ 733 734
+ 692 735
+ 732 736
= 737 8
+ 55 732
+ 51 736
+ 739 740
+ 55 8
= 741 742
imp 738 743
imp 710 744
all 745
= 709 20
* 1 460
+ 748 1
+ 729 749
+ 733 750
* 54 297
+ 748 492
+ 752 753
+ 711 754
+ 751 755
= 756 8
+ 55 751
+ 51 755
+ 758 759
= 760 382
imp 757 761
imp 747 762
all 763
all 764
v n7
* 1 766
+ 767 1
+ 748 768
+ 752 769
+ 770 101
= 771 8
+ 55 770
+ 51 101
+ 773 774
= 775 382
imp 772 776
imp 747 777
all 778
all 779
all 780
+ 55 116
+ 782 774
= 783 382
imp 464 784
imp 747 785
all 786
all 787
all 788
all 789
+ 54 297
= 791 20
+ 782 468
= 793 382
imp 464 794
imp 792 795
all 796
all 797
all 798
all 799
all 800
spec 478 54 542
spec 801 1 802
spec 790 701 803
spec 781 704 804
spec 765 54 805
spec 746 695 806
spec 728 0 807
spec 3 54 542
mp 710 808 809
+ 700 694
= 811 694
+ 713 717
= 813 717
+ 55 713
+ 51 717
+ 815 816
+ 55 717
= 817 818
imp 814 819
imp 710 820
+ 731 735
= 822 8
+ 55 731
+ 51 735
+ 824 825
= 826 742
imp 823 827
imp 710 828
all 829
+ 750 754
= 831 8
+ 55 750
+ 51 754
+ 833 834
= 835 382
imp 832 836
imp 747 837
all 838
all 839
+ 769 101
= 841 8
+ 55 769
+ 843 774
= 844 382
imp 842 845
imp 747 846
all 847
all 848
all 849
spec 790 700 803
spec 850 694 851
spec 840 54 852
spec 830 694 853
spec 821 8 854
mp 710 855 809
+ 699 693
= 857 693
+ 1 54
= 859 54
+ 712 716
= 861 716
+ 51 712
+ 55 716
+ 863 864
= 865 864
imp 862 866
imp 860 867
+ 730 734
= 869 8
+ 51 730
+ 55 734
+ 871 872
= 873 742
imp 870 874
imp 860 875
all 876
= 859 20
+ 749 753
= 879 8
+ 51 749
+ 55 753
+ 881 882
= 883 382
imp 880 884
imp 878 885
all 886
all 887
+ 768 101
= 889 8
+ 51 768
+ 55 101
+ 891 892
= 893 382
imp 890 894
imp 878 895
all 896
all 897
all 898
+ 51 116
+ 900 892
= 901 382
imp 464 902
imp 878 903
all 904
all 905
all 906
all 907
+ 1 297
= 909 20
+ 900 468
= 911 382
imp 464 912
imp 910 913
all 914
all 915
all 916
all 917
all 918
spec 478 1 542
spec 919 54 920
spec 908 699 921
spec 899 693 922
spec 888 54 923
spec 877 693 924
spec 868 20 925
spec 6 54 542
mp 860 926 927
+ 1 492
= 929 492
+ 1 1
= 931 1
+ 51 1
+ 51 492
+ 933 934
= 935 934
imp 930 936
imp 932 937
= 929 8
+ 51 8
= 935 940
imp 939 941
imp 932 942
all 943
= 931 20
= 935 382
imp 939 946
imp 945 947
all 948
all 949
= 664 8
+ 933 774
= 952 382
imp 951 953
imp 945 954
all 955
all 956
all 957
+ 900 774
= 959 382
imp 464 960
imp 945 961
all 962
all 963
all 964
all 965
spec 919 1 920
spec 966 1 967
spec 958 492 968
spec 950 1 969
spec 944 492 970
spec 938 101 971
spec 3 1 542
mp 932 972 973
spec 6 492 542
mp 930 974 975
mp 858 928 976
mp 812 856 977
mp 708 810 978
= 679 705
= 11 702
+ 690 714
= 21 982
= 600 0
+ 982 0
= 632 985
imp 984 986
imp 983 987
= 443 8
= 607 0
= 646 11
imp 990 991
imp 989 992
all 993
+ 463 20
= 995 11
imp 340 996
imp 464 997
all 998
all 999
spec 449 11 542
spec 1000 679 1001
spec 994 702 1002
spec 988 705 1003
= 21 0
+ 51 701
+ 703 700
+ 55 1007
+ 1006 1008
+ 701 1007
= 1010 701
+ 453 713
+ 714 1012
= 1013 714
+ 51 714
+ 55 1012
+ 1015 1016
= 1017 722
imp 1014 1018
imp 860 1019
+ 692 731
+ 732 1021
= 1022 8
+ 51 732
+ 55 1021
+ 1024 1025
= 1026 742
imp 1023 1027
imp 860 1028
all 1029
+ 711 750
+ 751 1031
= 1032 8
+ 51 751
+ 55 1031
+ 1034 1035
= 1036 382
imp 1033 1037
imp 878 1038
all 1039
all 1040
+ 51 770
+ 1042 892
= 1043 382
imp 772 1044
imp 878 1045
all 1046
all 1047
all 1048
spec 908 701 921
spec 1049 1007 1050
spec 1041 54 1051
spec 1030 701 1052
spec 1020 0 1053
mp 860 1054 927
+ 700 700
= 1056 700
+ 713 713
= 1058 713
+ 51 713
+ 815 1060
= 1061 815
imp 1059 1062
imp 710 1063
+ 731 731
= 1065 8
+ 51 731
+ 824 1067
= 1068 742
imp 1066 1069
imp 710 1070
all 1071
+ 750 750
= 1073 8
+ 51 750
+ 833 1075
= 1076 382
imp 1074 1077
imp 747 1078
all 1079
all 1080
spec 850 700 851
spec 1081 54 1082
spec 1072 700 1083
spec 1064 8 1084
mp 710 1085 809
+ 699 699
= 1087 699
+ 712 712
= 1089 712
+ 863 863
= 1091 863
imp 1090 1092
imp 932 1093
+ 730 730
= 1095 8
+ 871 871
= 1097 940
imp 1096 1098
imp 932 1099
all 1100
+ 749 749
= 1102 8
+ 881 881
= 1104 382
imp 1103 1105
imp 945 1106
all 1107
all 1108
+ 891 774
= 1110 382
imp 890 1111
imp 945 1112
all 1113
all 1114
all 1115
spec 966 699 967
spec 1116 699 1117
spec 1109 1 1118
spec 1101 699 1119
spec 1094 20 1120
mp 932 1121 973
+ 933 933
= 1123 933
imp 932 1124
imp 932 1125
= 931 8
= 1123 940
imp 1127 1128
imp 932 1129
all 1130
= 1123 382
imp 1127 1132
imp 945 1133
all 1134
all 1135
spec 958 1 968
spec 1136 1 1137
spec 1131 1 1138
spec 1126 101 1139
mp 932 1140 973
mp 932 1141 973
mp 1088 1122 1142
mp 1057 1086 1143
mp 1011 1055 1144
= 0 1008
= 8 1006
+ 703 714
= 20 1148
+ 1148 0
= 21 1150
imp 93 1151
imp 1149 1152
= 116 8
= 122 11
imp 340 1155
imp 1154 1156
all 1157
all 1158
spec 449 8 542
spec 1159 0 1160
spec 447 1006 1161
spec 1153 1008 1162
= 0 1148
= 1148 0
spec 6 8 542
+ 1 701
+ 1 714
= 1168 5
= 714 0
+ 8 1
add0 8
law 1172
+ 8 700
+ 20 713
= 1175 28
= 713 0
add0 1
law 1178
+ 1 699
+ 1 712
= 1181 5
= 712 0
= 712 2
spec 52 101 542
refl 699
law 1186
subst 1184 692 1 1185 1187
subst 1183 931 1 1179 1188
refl 1180
law 1190
subst 1182 699 1 1189 1191
+ 0 712
= 713 1193
spec 52 20 542
refl 700
law 1196
subst 1194 453 1 1195 1197
subst 1177 1180 931 1192 1198
subst 1177 931 1 1179 1199
refl 1174
law 1201
subst 1176 700 1 1200 1202
+ 0 713
= 714 1204
spec 56 8 542
refl 701
law 1207
subst 1205 690 8 1206 1208
subst 1170 1174 1171 1203 1209
subst 1170 1171 8 1173 1210
refl 1167
law 1212
subst 1169 701 8 1211 1213
+ 0 714
= 1148 1215
spec 52 0 542
refl 1006
law 1218
subst 1216 51 1 1217 1219
subst 1165 1167 575 1214 1220
subst 1165 575 8 1166 1221
subst 1164 1006 8 1222 1219
mp 1147 1163 1223
+ 690 1012
= 0 1225
= 1225 0
add0 0
law 1228
+ 0 1007
+ 8 1012
= 1231 11
= 1012 0
+ 1 700
+ 1 713
= 1235 5
refl 1234
law 1237
subst 1236 700 1 1200 1238
= 1012 1204
spec 52 8 542
refl 1007
law 1242
subst 1240 703 1 1241 1243
subst 1233 1234 931 1239 1244
subst 1233 931 1 1179 1245
refl 1230
law 1247
subst 1232 1007 1 1246 1248
+ 0 1012
= 1225 1250
spec 56 0 542
refl 1008
law 1253
subst 1251 55 0 1252 1254
subst 1227 1230 2 1249 1255
subst 1227 2 0 1229 1256
subst 1226 1008 0 1257 1254
mp 1146 1224 1258
subst 1005 1009 702 1145 1259
mp 981 1004 1260
+ 54 513
+ 54 508
= 1263 0
+ 692 54
+ 453 1265
+ 703 1266
+ 51 1267
+ 691 1265
+ 703 1269
+ 51 1270
+ 1268 1271
+ 1267 1270
= 1273 704
+ 711 54
+ 692 1275
+ 453 1276
+ 715 1275
+ 453 1278
+ 1277 1279
= 1280 718
+ 51 1277
+ 51 1279
+ 1282 1283
= 1284 723
imp 1281 1285
imp 932 1286
+ 729 54
+ 711 1288
+ 692 1289
+ 733 1288
+ 692 1291
+ 1290 1292
= 1293 8
+ 51 1290
+ 51 1292
+ 1295 1296
= 1297 940
imp 1294 1298
imp 932 1299
all 1300
+ 748 54
+ 729 1302
+ 711 1303
+ 752 1302
+ 711 1305
+ 1304 1306
= 1307 8
+ 51 1304
+ 51 1306
+ 1309 1310
= 1311 382
imp 1308 1312
imp 945 1313
all 1314
all 1315
+ 767 54
+ 748 1317
+ 729 1318
+ 1319 101
= 1320 8
+ 51 1319
+ 1322 774
= 1323 382
imp 1321 1324
imp 945 1325
all 1326
all 1327
all 1328
spec 966 1267 967
spec 1329 1270 1330
spec 1316 1 1331
spec 1301 704 1332
spec 1287 0 1333
mp 932 1334 973
+ 1266 1269
= 1336 694
+ 1276 1278
= 1338 717
+ 51 1276
+ 51 1278
+ 1340 1341
= 1342 816
imp 1339 1343
imp 932 1344
+ 1289 1291
= 1346 8
+ 51 1289
+ 51 1291
+ 1348 1349
= 1350 940
imp 1347 1351
imp 932 1352
all 1353
+ 1303 1305
= 1355 8
+ 51 1303
+ 51 1305
+ 1357 1358
= 1359 382
imp 1356 1360
imp 945 1361
all 1362
all 1363
+ 1318 101
= 1365 8
+ 51 1318
+ 1367 774
= 1368 382
imp 1366 1369
imp 945 1370
all 1371
all 1372
all 1373
spec 966 1266 967
spec 1374 1269 1375
spec 1364 1 1376
spec 1354 694 1377
spec 1345 8 1378
mp 932 1379 973
+ 1265 1265
= 1381 693
+ 1275 1275
= 1383 716
+ 51 1275
+ 55 1275
+ 1385 1386
= 1387 864
imp 1384 1388
imp 860 1389
+ 1288 1288
= 1391 8
+ 51 1288
+ 55 1288
+ 1393 1394
= 1395 742
imp 1392 1396
imp 860 1397
all 1398
+ 1302 1302
= 1400 8
+ 51 1302
+ 55 1302
+ 1402 1403
= 1404 382
imp 1401 1405
imp 878 1406
all 1407
all 1408
+ 1317 101
= 1410 8
+ 51 1317
+ 1412 892
= 1413 382
imp 1411 1414
imp 878 1415
all 1416
all 1417
all 1418
spec 908 1265 921
spec 1419 1265 1420
spec 1409 54 1421
spec 1399 693 1422
spec 1390 20 1423
mp 860 1424 927
+ 54 54
= 1426 492
+ 51 54
+ 1428 1428
= 1429 934
imp 1427 1430
imp 932 1431
= 1426 8
= 1429 940
imp 1433 1434
imp 932 1435
all 1436
= 1429 382
imp 1433 1438
imp 945 1439
all 1440
all 1441
+ 54 101
= 1443 8
+ 1428 774
= 1445 382
imp 1444 1446
imp 945 1447
all 1448
all 1449
all 1450
spec 966 54 967
spec 1451 54 1452
spec 1442 1 1453
spec 1437 492 1454
spec 1432 101 1455
mp 932 1456 973
= 1426 0
s 709
= 1459 173
refl 1459
law 1461
subst 1460 709 54 809 1462
addS 54 1
law 1464
subst 1458 1459 492 1463 1465
mp 1427 1457 1466
mp 1382 1425 1467
mp 1337 1380 1468
mp 1274 1335 1469
= 513 1271
= 54 1268
+ 703 1277
= 54 1473
= 508 0
+ 1473 0
= 1263 1476
imp 1475 1477
imp 1474 1478
= 54 8
= 525 0
+ 54 525
= 1482 11
imp 1481 1483
imp 1480 1484
all 1485
+ 54 20
= 1487 11
imp 340 1488
imp 1480 1489
all 1490
all 1491
spec 449 54 542
spec 1492 513 1493
spec 1486 1268 1494
spec 1479 1271 1495
= 54 1267
= 54 0
+ 703 0
= 54 1499
imp 1498 1500
spec 458 0 542
spec 457 54 1502
spec 1501 1267 1503
= 54 1266
= 54 454
imp 1498 1506
+ 692 0
= 8 1508
imp 93 1509
all 1510
spec 458 8 542
spec 1511 54 1512
spec 1507 1266 1513
= 54 1265
= 54 1508
imp 1498 1516
+ 711 0
= 8 1518
imp 93 1519
all 1520
spec 458 20 542
spec 1521 54 1522
spec 1517 1265 1523
= 54 54
= 54 1518
imp 1498 1526
+ 729 0
= 8 1528
imp 93 1529
all 1530
spec 458 101 542
spec 1531 54 1532
spec 1527 54 1533
refl 54
law 1535
mp 1525 1534 1536
mp 1515 1524 1537
mp 1505 1514 1538
mp 1497 1504 1539
mp 1472 1496 1540
+ 691 699
+ 703 1542
+ 51 1543
+ 1544 1268
+ 1543 1267
= 1546 1270
+ 715 712
+ 453 1548
+ 1549 1277
= 1550 1279
+ 51 1549
+ 1552 1282
= 1553 1283
imp 1551 1554
imp 932 1555
+ 733 730
+ 692 1557
+ 1558 1290
= 1559 8
+ 51 1558
+ 1561 1295
= 1562 940
imp 1560 1563
imp 932 1564
all 1565
+ 752 749
+ 711 1567
+ 1568 1304
= 1569 8
+ 51 1568
+ 1571 1309
= 1572 382
imp 1570 1573
imp 945 1574
all 1575
all 1576
* 54 460
+ 1578 768
+ 729 1579
+ 1580 101
= 1581 8
+ 51 1580
+ 1583 774
= 1584 382
imp 1582 1585
imp 945 1586
all 1587
all 1588
all 1589
spec 966 1543 967
spec 1590 1267 1591
spec 1577 1 1592
spec 1566 1270 1593
spec 1556 0 1594
mp 932 1595 973
+ 1542 1266
= 1597 1269
+ 1548 1276
= 1599 1278
+ 51 1548
+ 1601 1340
= 1602 1341
imp 1600 1603
imp 932 1604
+ 1557 1289
= 1606 8
+ 51 1557
+ 1608 1348
= 1609 940
imp 1607 1610
imp 932 1611
all 1612
+ 1567 1303
= 1614 8
+ 51 1567
+ 1616 1357
= 1617 382
imp 1615 1618
imp 945 1619
all 1620
all 1621
+ 1579 101
= 1623 8
+ 51 1579
+ 1625 774
= 1626 382
imp 1624 1627
imp 945 1628
all 1629
all 1630
all 1631
spec 966 1542 967
spec 1632 1266 1633
spec 1622 1 1634
spec 1613 1269 1635
spec 1605 8 1636
mp 932 1637 973
+ 699 1265
= 1639 1265
+ 712 1275
= 1641 1275
+ 55 712
+ 1643 1385
= 1644 1386
imp 1642 1645
imp 710 1646
+ 730 1288
= 1648 8
+ 55 730
+ 1650 1393
= 1651 742
imp 1649 1652
imp 710 1653
all 1654
+ 749 1302
= 1656 8
+ 55 749
+ 1658 1402
= 1659 382
imp 1657 1660
imp 747 1661
all 1662
all 1663
+ 55 768
+ 1665 774
= 1666 382
imp 890 1667
imp 747 1668
all 1669
all 1670
all 1671
spec 790 699 803
spec 1672 1265 1673
spec 1664 54 1674
spec 1655 1265 1675
spec 1647 20 1676
mp 710 1677 809
+ 933 1428
= 1679 1428
imp 860 1680
imp 932 1681
= 859 8
= 1679 940
imp 1683 1684
imp 932 1685
all 1686
= 1679 382
imp 1683 1688
imp 945 1689
all 1690
all 1691
spec 958 54 968
spec 1692 1 1693
spec 1687 54 1694
spec 1682 101 1695
mp 932 1696 973
mp 860 1697 927
mp 1640 1678 1698
mp 1598 1638 1699
mp 1547 1596 1700
= 20 1544
+ 703 1549
= 101 1703
+ 1703 0
= 508 1705
imp 1498 1706
imp 1704 1707
= 525 11
imp 1498 1709
imp 1154 1710
all 1711
= 297 8
+ 297 20
= 1714 11
imp 340 1715
imp 1713 1716
all 1717
all 1718
spec 449 20 542
spec 1719 54 1720
spec 1712 1544 1721
spec 1708 1268 1722
= 0 1703
= 1703 0
spec 6 20 542
+ 1 1543
+ 1 1549
= 1728 5
= 1549 0
+ 1 1542
+ 1 1548
= 1732 5
= 1548 0
+ 20 1
add0 20
law 1736
+ 20 699
+ 101 712
= 1739 102
refl 1738
law 1741
subst 1740 699 1 1189 1742
= 1548 1193
spec 56 20 542
refl 1542
law 1746
subst 1744 691 20 1745 1747
subst 1734 1738 1735 1743 1748
subst 1734 1735 20 1737 1749
refl 1731
law 1751
subst 1733 1542 20 1750 1752
+ 0 1548
= 1549 1754
refl 1543
law 1756
subst 1755 703 1 1241 1757
subst 1730 1731 585 1753 1758
subst 1730 585 20 1726 1759
refl 1727
law 1761
subst 1729 1543 20 1760 1762
+ 0 1549
= 1703 1764
refl 1544
law 1766
subst 1765 51 1 1217 1767
subst 1725 1727 585 1763 1768
subst 1725 585 20 1726 1769
subst 1724 1544 20 1770 1767
mp 1702 1723 1771
mp 1472 1772 1540
subst 1475 1545 1271 1701 1773
mp 1471 1541 1774
subst 1264 1272 705 1470 1775
spec 451 513 542
subst 984 1262 705 1776 1777
mp 980 1261 1778
subst 698 706 696 979 1779
refl 680
law 1781
subst 697 680 696 1780 1782
+ 51 1007
+ 696 1784
+ 695 1007
= 1786 695
+ 720 1012
= 1788 720
+ 51 1012
+ 725 1790
= 1791 725
imp 1789 1792
imp 710 1793
+ 715 735
+ 1795 1021
= 1796 8
+ 55 1795
+ 51 1021
+ 1798 1799
= 1800 742
imp 1797 1801
imp 710 1802
all 1803
+ 733 754
+ 1805 1031
= 1806 8
+ 55 1805
+ 51 1031
+ 1808 1809
= 1810 382
imp 1807 1811
imp 747 1812
all 1813
all 1814
+ 767 492
+ 1578 1816
+ 752 1817
+ 1818 101
= 1819 8
+ 55 1818
+ 1821 774
= 1822 382
imp 1820 1823
imp 747 1824
all 1825
all 1826
all 1827
spec 790 695 803
spec 1828 1007 1829
spec 1815 54 1830
spec 1804 695 1831
spec 1794 0 1832
mp 710 1833 809
+ 694 700
= 1835 694
+ 717 713
= 1837 717
+ 818 1060
= 1839 818
imp 1838 1840
imp 710 1841
+ 735 731
= 1843 8
+ 55 735
+ 1845 1067
= 1846 742
imp 1844 1847
imp 710 1848
all 1849
+ 754 750
= 1851 8
+ 55 754
+ 1853 1075
= 1854 382
imp 1852 1855
imp 747 1856
all 1857
all 1858
+ 1817 101
= 1860 8
+ 55 1817
+ 1862 774
= 1863 382
imp 1861 1864
imp 747 1865
all 1866
all 1867
all 1868
spec 790 694 803
spec 1869 700 1870
spec 1859 54 1871
spec 1850 694 1872
spec 1842 8 1873
mp 710 1874 809
+ 693 699
= 1876 693
+ 716 712
= 1878 716
+ 864 863
= 1880 864
imp 1879 1881
imp 710 1882
+ 734 730
= 1884 8
+ 872 871
= 1886 742
imp 1885 1887
imp 710 1888
all 1889
+ 753 749
= 1891 8
+ 882 881
= 1893 382
imp 1892 1894
imp 747 1895
all 1896
all 1897
+ 1816 101
= 1899 8
+ 55 1816
+ 1901 774
= 1902 382
imp 1900 1903
imp 747 1904
all 1905
all 1906
all 1907
spec 790 693 803
spec 1908 699 1909
spec 1898 54 1910
spec 1890 693 1911
spec 1883 20 1912
mp 710 1913 809
+ 492 1
= 1915 492
+ 934 933
= 1917 934
imp 1916 1918
imp 932 1919
= 1915 8
= 1917 940
imp 1921 1922
imp 932 1923
all 1924
= 1917 382
imp 1921 1926
imp 945 1927
all 1928
all 1929
+ 492 101
= 1931 8
+ 934 774
= 1933 382
imp 1932 1934
imp 945 1935
all 1936
all 1937
all 1938
spec 966 492 967
spec 1939 1 1940
spec 1930 1 1941
spec 1925 492 1942
spec 1920 101 1943
mp 932 1944 973
spec 3 492 542
mp 1916 1945 1946
mp 1877 1914 1947
mp 1836 1875 1948
mp 1787 1834 1949
= 1 1784
= 681 696
+ 690 720
= 623 1953
= 1 0
+ 1953 0
= 688 1956
imp 1955 1957
imp 1954 1958
= 644 8
+ 644 1
= 1961 11
imp 1955 1962
imp 1960 1963
all 1964
= 666 8
+ 666 20
= 1967 11
imp 340 1968
imp 1966 1969
all 1970
all 1971
spec 449 681 542
spec 1972 1 1973
spec 1965 696 1974
spec 1959 1784 1975
= 623 0
+ 54 630
+ 54 622
= 1979 0
+ 690 1269
+ 55 1981
+ 1268 1982
+ 1267 1981
= 1984 695
+ 691 1278
+ 1277 1986
= 1987 720
+ 55 1986
+ 1282 1989
= 1990 725
imp 1988 1991
imp 860 1992
+ 715 1291
+ 1290 1994
= 1995 8
+ 55 1994
+ 1295 1997
= 1998 742
imp 1996 1999
imp 860 2000
all 2001
+ 733 1305
+ 1304 2003
= 2004 8
+ 55 2003
+ 1309 2006
= 2007 382
imp 2005 2008
imp 878 2009
all 2010
all 2011
+ 1322 892
= 2013 382
imp 1321 2014
imp 878 2015
all 2016
all 2017
all 2018
spec 908 1267 921
spec 2019 1981 2020
spec 2012 54 2021
spec 2002 695 2022
spec 1993 0 2023
mp 860 2024 927
+ 55 1278
+ 1340 2026
= 2027 818
imp 1339 2028
imp 860 2029
+ 55 1291
+ 1348 2031
= 2032 742
imp 1347 2033
imp 860 2034
all 2035
+ 55 1305
+ 1357 2037
= 2038 382
imp 1356 2039
imp 878 2040
all 2041
all 2042
+ 1367 892
= 2044 382
imp 1366 2045
imp 878 2046
all 2047
all 2048
all 2049
spec 908 1266 921
spec 2050 1269 2051
spec 2043 54 2052
spec 2036 694 2053
spec 2030 8 2054
mp 860 2055 927
mp 1337 2056 1468
mp 1985 2025 2057
= 630 1982
= 622 0
= 1979 1476
imp 2060 2061
imp 1474 2062
= 643 0
+ 54 643
= 2065 11
imp 2064 2066
imp 1480 2067
all 2068
spec 1492 630 1493
spec 2069 1268 2070
spec 2063 1982 2071
mp 1472 2072 1540
+ 51 1981
+ 2074 1008
+ 1981 1007
= 2076 1981
+ 1986 1012
= 2078 1986
+ 51 1986
+ 2080 1016
= 2081 1989
imp 2079 2082
imp 860 2083
+ 1994 1021
= 2085 8
+ 51 1994
+ 2087 1025
= 2088 742
imp 2086 2089
imp 860 2090
all 2091
+ 2003 1031
= 2093 8
+ 51 2003
+ 2095 1035
= 2096 382
imp 2094 2097
imp 878 2098
all 2099
all 2100
+ 1578 1317
+ 752 2102
+ 2103 101
= 2104 8
+ 51 2103
+ 2106 892
= 2107 382
imp 2105 2108
imp 878 2109
all 2110
all 2111
all 2112
spec 908 1981 921
spec 2113 1007 2114
spec 2101 54 2115
spec 2092 1981 2116
spec 2084 0 2117
mp 860 2118 927
+ 1269 700
= 2120 1269
+ 1278 713
= 2122 1278
+ 2026 1060
= 2124 2026
imp 2123 2125
imp 710 2126
+ 1291 731
= 2128 8
+ 2031 1067
= 2130 742
imp 2129 2131
imp 710 2132
all 2133
+ 1305 750
= 2135 8
+ 2037 1075
= 2137 382
imp 2136 2138
imp 747 2139
all 2140
all 2141
+ 2102 101
= 2143 8
+ 55 2102
+ 2145 774
= 2146 382
imp 2144 2147
imp 747 2148
all 2149
all 2150
all 2151
spec 790 1269 803
spec 2152 700 2153
spec 2142 54 2154
spec 2134 1269 2155
spec 2127 8 2156
mp 710 2157 809
+ 1265 699
= 2159 1265
+ 1275 712
= 2161 1275
+ 1386 863
= 2163 1386
imp 2162 2164
imp 710 2165
+ 1288 730
= 2167 8
+ 1394 871
= 2169 742
imp 2168 2170
imp 710 2171
all 2172
+ 1302 749
= 2174 8
+ 1403 881
= 2176 382
imp 2175 2177
imp 747 2178
all 2179
all 2180
+ 55 1317
+ 2182 774
= 2183 382
imp 1411 2184
imp 747 2185
all 2186
all 2187
all 2188
spec 790 1265 803
spec 2189 699 2190
spec 2181 54 2191
spec 2173 1265 2192
spec 2166 20 2193
mp 710 2194 809
+ 1428 933
= 2196 1428
imp 710 2197
imp 932 2198
= 709 8
= 2196 940
imp 2200 2201
imp 932 2202
all 2203
= 2196 382
imp 2200 2205
imp 945 2206
all 2207
all 2208
spec 1451 1 1452
spec 2209 1 2210
spec 2204 54 2211
spec 2199 101 2212
mp 932 2213 973
mp 710 2214 809
mp 2160 2195 2215
mp 2121 2158 2216
mp 2077 2119 2217
= 5 1008
= 629 2074
+ 703 1986
= 621 2221
+ 2221 0
= 622 2223
imp 595 2224
imp 2222 2225
= 642 8
= 585 0
= 643 11
imp 2228 2229
imp 2227 2230
all 2231
= 663 8
+ 663 20
= 2234 11
imp 340 2235
imp 2233 2236
all 2237
all 2238
spec 449 629 542
spec 2239 5 2240
spec 2232 2074 2241
spec 2226 1008 2242
= 621 0
+ 690 1542
+ 51 2245
+ 1268 2246
+ 1267 2245
= 2248 1981
+ 691 1548
+ 1277 2250
= 2251 1986
+ 51 2250
+ 1282 2253
= 2254 2080
imp 2252 2255
imp 932 2256
+ 715 1557
+ 1290 2258
= 2259 8
+ 51 2258
+ 1295 2261
= 2262 940
imp 2260 2263
imp 932 2264
all 2265
+ 733 1567
+ 1304 2267
= 2268 8
+ 51 2267
+ 1309 2270
= 2271 382
imp 2269 2272
imp 945 2273
all 2274
all 2275
spec 1329 2245 1330
spec 2276 1 2277
spec 2266 1981 2278
spec 2257 0 2279
mp 932 2280 973
+ 1266 1542
= 2282 1269
+ 1276 1548
= 2284 1278
+ 55 1548
+ 1340 2286
= 2287 2026
imp 2285 2288
imp 860 2289
+ 1289 1557
= 2291 8
+ 55 1557
+ 1348 2293
= 2294 742
imp 2292 2295
imp 860 2296
all 2297
+ 1303 1567
= 2299 8
+ 55 1567
+ 1357 2301
= 2302 382
imp 2300 2303
imp 878 2304
all 2305
all 2306
spec 2050 1542 2051
spec 2307 54 2308
spec 2298 1269 2309
spec 2290 8 2310
mp 860 2311 927
+ 1385 1643
= 2313 1386
imp 2162 2314
imp 860 2315
+ 1393 1650
= 2317 742
imp 2168 2318
imp 860 2319
all 2320
+ 1402 1658
= 2322 382
imp 2175 2323
imp 878 2324
all 2325
all 2326
spec 1419 699 1420
spec 2327 54 2328
spec 2321 1265 2329
spec 2316 20 2330
mp 860 2331 927
mp 2160 2332 2215
mp 2283 2312 2333
mp 2249 2281 2334
= 21 2246
= 443 0
= 621 1476
imp 2337 2338
imp 1474 2339
= 463 0
= 642 11
imp 2341 2342
imp 1480 2343
all 2344
spec 1492 21 1493
spec 2345 1268 2346
spec 2340 2246 2347
mp 1472 2348 1540
+ 1544 1006
+ 1543 701
= 2351 2245
+ 1549 714
= 2353 2250
+ 1552 1015
= 2355 2253
imp 2354 2356
imp 932 2357
+ 1558 732
= 2359 8
+ 1561 1024
= 2361 940
imp 2360 2362
imp 932 2363
all 2364
+ 1568 751
= 2366 8
+ 1571 1034
= 2368 382
imp 2367 2369
imp 945 2370
all 2371
all 2372
spec 1590 701 1591
spec 2373 1 2374
spec 2365 2245 2375
spec 2358 0 2376
mp 932 2377 973
+ 1542 700
= 2379 1542
+ 1548 713
= 2381 1548
+ 1601 815
= 2383 2286
imp 2382 2384
imp 860 2385
+ 1557 731
= 2387 8
+ 1608 824
= 2389 742
imp 2388 2390
imp 860 2391
all 2392
+ 1567 750
= 2394 8
+ 1616 833
= 2396 382
imp 2395 2397
imp 878 2398
all 2399
all 2400
+ 1625 892
= 2402 382
imp 1624 2403
imp 878 2404
all 2405
all 2406
all 2407
spec 908 1542 921
spec 2408 700 2409
spec 2401 54 2410
spec 2393 1542 2411
spec 2386 8 2412
mp 860 2413 927
+ 1643 863
= 2415 1643
imp 1090 2416
imp 710 2417
+ 1650 871
= 2419 742
imp 1096 2420
imp 710 2421
all 2422
+ 1658 881
= 2424 382
imp 1103 2425
imp 747 2426
all 2427
all 2428
spec 1672 699 1673
spec 2429 54 2430
spec 2423 699 2431
spec 2418 20 2432
mp 710 2433 809
mp 1088 2434 1142
mp 2380 2414 2435
mp 2352 2378 2436
= 443 1705
imp 340 2438
imp 1704 2439
= 101 0
= 463 11
imp 2441 2442
imp 1154 2443
all 2444
spec 1719 8 1720
spec 2445 1544 2446
spec 2440 1006 2447
mp 1702 2448 1771
mp 1147 2449 1223
subst 2337 2350 2246 2437 2450
mp 2336 2349 2451
subst 2244 2247 2074 2335 2452
mp 2220 2243 2453
+ 1784 1008
+ 1007 1007
= 2456 1007
+ 1012 1012
= 2458 1012
+ 1790 1016
= 2460 1016
imp 2459 2461
imp 860 2462
+ 1021 1021
= 2464 8
+ 1799 1025
= 2466 742
imp 2465 2467
imp 860 2468
all 2469
+ 1031 1031
= 2471 8
+ 1809 1035
= 2473 382
imp 2472 2474
imp 878 2475
all 2476
all 2477
+ 729 769
+ 2479 101
= 2480 8
+ 51 2479
+ 2482 892
= 2483 382
imp 2481 2484
imp 878 2485
all 2486
all 2487
all 2488
spec 908 1007 921
spec 2489 1007 2490
spec 2478 54 2491
spec 2470 1007 2492
spec 2463 0 2493
mp 860 2494 927
+ 1060 1060
= 2496 1060
imp 1059 2497
imp 932 2498
+ 1067 1067
= 2500 940
imp 1066 2501
imp 932 2502
all 2503
+ 1075 1075
= 2505 382
imp 1074 2506
imp 945 2507
all 2508
all 2509
+ 51 769
+ 2511 774
= 2512 382
imp 842 2513
imp 945 2514
all 2515
all 2516
all 2517
spec 966 700 967
spec 2518 700 2519
spec 2510 1 2520
spec 2504 700 2521
spec 2499 8 2522
mp 932 2523 973
mp 1057 2524 1143
mp 2457 2495 2525
+ 703 1012
= 1 2527
+ 2527 0
= 575 2529
imp 93 2530
imp 2528 2531
= 1 8
= 585 11
imp 340 2534
imp 2533 2535
all 2536
all 2537
spec 449 1 542
spec 2538 0 2539
spec 2537 1784 2540
spec 2532 1008 2541
= 1 1007
= 1 1499
imp 1955 2544
spec 457 1 1502
spec 2545 1007 2546
= 1 700
= 1 454
imp 1955 2549
spec 1511 1 1512
spec 2550 700 2551
= 1 699
= 1 1508
imp 1955 2554
spec 1521 1 1522
spec 2555 699 2556
= 1 1
= 1 1518
imp 1955 2559
spec 1531 1 1532
spec 2560 1 2561
refl 1
law 2563
mp 2558 2562 2564
mp 2553 2557 2565
mp 2548 2552 2566
mp 2543 2547 2567
mp 1951 2542 2568
mp 1146 2569 1258
subst 595 2455 1008 2526 2570
mp 2219 2454 2571
subst 2060 2075 1982 2218 2572
mp 2059 2073 2573
subst 1980 1983 696 2058 2574
spec 451 630 542
subst 1977 1978 696 2575 2576
mp 1952 1976 2577
mp 1951 2578 2568
subst 689 1785 696 1950 2579
subst 689 696 680 1783 2580
mp 686 687 2581
intro 2582
mp 641 684 2583
= 22 621
imp 2585 83
all 2586
imp 2587 83
+ 443 0
= 2589 642
imp 2590 83
all 2591
imp 2592 83
+ 642 8
= 651 2594
imp 2595 83
all 2596
imp 2597 83
imp 612 2598
imp 2593 2599
+ 463 0
= 2601 663
imp 2602 83
all 2603
imp 2604 83
+ 995 0
+ 663 8
= 2606 2607
imp 2608 83
all 2609
imp 2610 83
imp 97 2611
imp 2605 2612
all 2613
+ 662 0
= 2615 101
imp 2616 83
all 2617
imp 2618 83
+ 662 20
+ 2620 0
= 2621 124
imp 2622 83
all 2623
imp 2624 83
imp 97 2625
imp 2619 2626
all 2627
all 2628
spec 133 11 542
spec 2629 629 2630
spec 2614 679 2631
spec 2600 5 2632
= 102 54
imp 2634 83
all 2635
imp 2636 83
+ 54 8
= 2589 2638
imp 2639 83
all 2640
imp 2641 83
imp 97 2642
imp 2637 2643
= 117 54
imp 2645 83
all 2646
imp 2647 83
= 123 2638
imp 2649 83
all 2650
imp 2651 83
imp 97 2652
imp 2648 2653
all 2654
+ 297 0
= 2656 101
imp 2657 83
all 2658
imp 2659 83
+ 1714 0
= 2661 124
imp 2662 83
all 2663
imp 2664 83
imp 97 2665
imp 2660 2666
all 2667
all 2668
spec 133 8 542
spec 2669 54 2670
spec 2655 0 2671
spec 2644 21 2672
mp 487 2673 542
mp 491 2674 542
mp 2588 2633 2675
mp 605 2676 542
mp 637 2584 2677
mp 628 631 2678
intro 2679
mp 606 620 2680
mp 584 599 2681
s 575
+ 2683 0
= 2684 508
imp 2685 83
all 2686
imp 2687 83
imp 2688 83
s 585
+ 2690 0
= 2691 8
imp 2692 83
all 2693
imp 2694 83
imp 2695 83
imp 2696 594
spec 482 5 542
spec 2697 513 2698
+ 21 508
s 2700
+ 2701 0
= 2702 2700
imp 2703 83
all 2704
imp 2705 83
+ 11 513
spec 161 2707 542
+ 621 2683
+ 2709 0
= 2710 2700
imp 2711 83
all 2712
imp 2713 83
= 2702 2709
imp 2715 83
all 2716
imp 2717 83
+ 443 525
s 2719
+ 2720 0
+ 642 2690
= 2721 2722
imp 2723 83
all 2724
imp 2725 83
+ 2722 0
= 2727 8
imp 2728 83
all 2729
imp 2730 83
= 2721 8
imp 2732 83
all 2733
imp 2734 83
imp 2731 2735
imp 2726 2736
+ 297 54
+ 463 2738
s 2739
+ 2740 0
= 2741 20
imp 2742 83
all 2743
imp 2744 83
= 2741 8
imp 2746 83
all 2747
imp 2748 83
imp 97 2749
imp 2745 2750
all 2751
s 5
+ 629 2753
s 2707
spec 114 2755 542
spec 2752 2754 2756
spec 2737 2707 2757
+ 2755 1
= 2759 2754
spec 2716 1 542
+ 2701 1
= 2762 0
= 0 2709
= 2709 0
+ 55 1267
+ 2074 2766
+ 1981 1267
= 2768 695
+ 1986 1277
= 2770 720
+ 55 1277
+ 2080 2772
= 2773 725
imp 2771 2774
imp 860 2775
+ 1994 1290
= 2777 8
+ 55 1290
+ 2087 2779
= 2780 742
imp 2778 2781
imp 860 2782
all 2783
+ 2003 1304
= 2785 8
+ 55 1304
+ 2095 2787
= 2788 382
imp 2786 2789
imp 878 2790
all 2791
all 2792
spec 2113 1267 2114
spec 2793 54 2794
spec 2784 695 2795
spec 2776 0 2796
mp 860 2797 927
+ 1269 1266
= 2799 694
+ 1278 1276
= 2801 717
+ 2026 1340
= 2803 818
imp 2802 2804
imp 710 2805
+ 1291 1289
= 2807 8
+ 2031 1348
= 2809 742
imp 2808 2810
imp 710 2811
all 2812
+ 1305 1303
= 2814 8
+ 2037 1357
= 2816 382
imp 2815 2817
imp 747 2818
all 2819
all 2820
spec 2152 1266 2153
spec 2821 54 2822
spec 2813 694 2823
spec 2806 8 2824
mp 710 2825 809
+ 1386 1385
= 2827 864
imp 1384 2828
imp 710 2829
+ 1394 1393
= 2831 742
imp 1392 2832
imp 710 2833
all 2834
+ 1403 1402
= 2836 382
imp 1401 2837
imp 747 2838
all 2839
all 2840
spec 2189 1265 2190
spec 2841 54 2842
spec 2835 693 2843
spec 2830 20 2844
mp 710 2845 809
mp 1382 2846 1467
mp 2800 2826 2847
mp 2769 2798 2848
= 2753 2766
= 2683 0
= 2709 2223
imp 2851 2852
imp 2222 2853
= 2690 0
= 2722 11
imp 2855 2856
imp 2227 2857
all 2858
spec 2239 2753 2240
spec 2859 2074 2860
spec 2854 2766 2861
mp 2220 2862 2453
+ 54 5
+ 54 575
= 2865 0
+ 1268 1008
+ 1267 1007
= 2868 1267
+ 1277 1012
= 2870 1277
+ 1282 1016
= 2872 2772
imp 2871 2873
imp 860 2874
+ 1290 1021
= 2876 8
+ 1295 1025
= 2878 742
imp 2877 2879
imp 860 2880
all 2881
+ 1304 1031
= 2883 8
+ 1309 1035
= 2885 382
imp 2884 2886
imp 878 2887
all 2888
all 2889
spec 2019 1007 2020
spec 2890 54 2891
spec 2882 1267 2892
spec 2875 0 2893
mp 860 2894 927
+ 1266 700
= 2896 1266
+ 1276 713
= 2898 1276
+ 1340 1060
= 2900 1340
imp 2899 2901
imp 932 2902
+ 1289 731
= 2904 8
+ 1348 1067
= 2906 940
imp 2905 2907
imp 932 2908
all 2909
+ 1303 750
= 2911 8
+ 1357 1075
= 2913 382
imp 2912 2914
imp 945 2915
all 2916
all 2917
spec 1374 700 1375
spec 2918 1 2919
spec 2910 1266 2920
spec 2903 8 2921
mp 932 2922 973
+ 1385 863
= 2924 1385
imp 2162 2925
imp 932 2926
+ 1393 871
= 2928 940
imp 2168 2929
imp 932 2930
all 2931
+ 1402 881
= 2933 382
imp 2175 2934
imp 945 2935
all 2936
all 2937
+ 1412 774
= 2939 382
imp 1411 2940
imp 945 2941
all 2942
all 2943
all 2944
spec 966 1265 967
spec 2945 699 2946
spec 2938 1 2947
spec 2932 1265 2948
spec 2927 20 2949
mp 932 2950 973
mp 2160 2951 2215
mp 2897 2923 2952
mp 2869 2895 2953
= 2865 1476
imp 595 2955
imp 1474 2956
+ 54 585
= 2958 11
imp 2228 2959
imp 1480 2960
all 2961
spec 1492 5 1493
spec 2962 1268 2963
spec 2957 1008 2964
mp 1472 2965 1540
mp 2219 2966 2571
subst 2866 2867 2766 2954 2967
spec 451 5 542
subst 2851 2864 2766 2968 2969
mp 2850 2863 2970
subst 2765 2767 696 2849 2971
refl 2754
law 2973
subst 2764 2754 696 2972 2974
= 2755 696
= 2701 1953
= 2762 1956
imp 1955 2978
imp 2977 2979
= 2720 8
+ 2720 1
= 2982 11
imp 1955 2983
imp 2981 2984
all 2985
= 2740 8
+ 2740 20
= 2988 11
imp 340 2989
imp 2987 2990
all 2991
all 2992
spec 449 2755 542
spec 2993 1 2994
spec 2986 696 2995
spec 2980 1784 2996
= 2701 0
+ 54 2707
+ 54 2700
= 3000 0
= 2707 1982
= 2700 0
= 3000 1476
imp 3003 3004
imp 1474 3005
= 2719 0
+ 54 2719
= 3008 11
imp 3007 3009
imp 1480 3010
all 3011
spec 1492 2707 1493
spec 3012 1268 3013
spec 3006 1982 3014
mp 1472 3015 1540
+ 702 1271
+ 701 1270
= 3018 1981
+ 714 1279
= 3020 1986
+ 722 1283
= 3022 1989
imp 3021 3023
imp 710 3024
+ 732 1292
= 3026 8
+ 739 1296
= 3028 742
imp 3027 3029
imp 710 3030
all 3031
+ 751 1306
= 3033 8
+ 758 1310
= 3035 382
imp 3034 3036
imp 747 3037
all 3038
all 3039
spec 781 1270 804
spec 3040 54 3041
spec 3032 1981 3042
spec 3025 0 3043
mp 710 3044 809
+ 700 1269
= 3046 1269
+ 713 1278
= 3048 1278
+ 815 1341
= 3050 2026
imp 3049 3051
imp 710 3052
+ 731 1291
= 3054 8
+ 824 1349
= 3056 742
imp 3055 3057
imp 710 3058
all 3059
+ 750 1305
= 3061 8
+ 833 1358
= 3063 382
imp 3062 3064
imp 747 3065
all 3066
all 3067
spec 850 1269 851
spec 3068 54 3069
spec 3060 1269 3070
spec 3053 8 3071
mp 710 3072 809
+ 863 1386
= 3074 1386
imp 1642 3075
imp 860 3076
+ 871 1394
= 3078 742
imp 1649 3079
imp 860 3080
all 3081
+ 881 1403
= 3083 382
imp 1657 3084
imp 878 3085
all 3086
all 3087
spec 899 1265 922
spec 3088 54 3089
spec 3082 1265 3090
spec 3077 20 3091
mp 860 3092 927
mp 1640 3093 1698
mp 3047 3073 3094
mp 3019 3045 3095
= 2700 985
imp 1475 3097
imp 983 3098
= 2719 11
imp 1481 3100
imp 989 3101
all 3102
spec 1000 513 1001
spec 3103 702 3104
spec 3099 1271 3105
mp 981 3106 1260
mp 1471 3107 1774
subst 3003 3017 1982 3096 3108
mp 3002 3016 3109
subst 3001 1983 696 2058 3110
spec 451 2707 542
subst 2998 2999 696 3111 3112
mp 2976 2997 3113
mp 1951 3114 2568
subst 2763 1785 696 1950 3115
subst 2763 696 2754 2975 3116
mp 2760 2761 3117
intro 3118
mp 2718 2758 3119
+ 621 0
= 3121 21
imp 3122 83
all 3123
imp 3124 83
+ 642 0
= 3126 443
imp 3127 83
all 3128
imp 3129 83
+ 443 8
= 2727 3131
imp 3132 83
all 3133
imp 3134 83
imp 2695 3135
imp 3130 3136
+ 663 0
= 3138 463
imp 3139 83
all 3140
imp 3141 83
+ 2234 0
+ 463 8
= 3143 3144
imp 3145 83
all 3146
imp 3147 83
imp 97 3148
imp 3142 3149
all 3150
+ 54 461
+ 3152 0
= 3153 101
imp 3154 83
all 3155
imp 3156 83
+ 3152 20
+ 3158 0
= 3159 124
imp 3160 83
all 3161
imp 3162 83
imp 97 3163
imp 3157 3164
all 3165
all 3166
spec 133 629 542
spec 3167 11 3168
spec 3151 2753 3169
spec 3137 513 3170
= 2589 8
imp 3172 83
all 3173
imp 3174 83
= 2601 8
imp 3176 83
all 3177
imp 3178 83
= 3126 124
imp 3180 83
all 3181
imp 3182 83
imp 3179 3183
imp 251 3184
+ 1487 0
+ 116 8
= 3186 3187
imp 3188 83
all 3189
imp 3190 83
imp 97 3191
imp 550 3192
all 3193
= 3186 124
imp 3195 83
all 3196
imp 3197 83
imp 97 3198
imp 251 3199
all 3200
all 3201
spec 133 54 542
spec 3202 8 3203
spec 3194 21 3204
spec 3185 0 3205
imp 1498 200
spec 99 54 542
spec 3207 8 3208
refl 8
law 3210
subst 380 8 54 542 3211
mp 1480 3209 3212
mp 278 3206 3213
imp 2337 3179
spec 99 21 542
spec 3215 0 3216
refl 0
law 3218
subst 439 0 21 542 3219
mp 1005 3217 3220
mp 3175 3214 3221
mp 3125 3171 3222
mp 2688 3223 542
mp 2714 3120 3224
mp 2706 2708 3225
intro 3226
mp 2689 2699 3227
mp 579 2682 3228
intro 3229
= 117 443
imp 3231 83
all 3232
imp 3233 83
imp 3234 83
= 2656 8
imp 3236 83
all 3237
imp 3238 83
imp 3239 83
imp 3240 332
spec 293 101 542
spec 3241 21 3242
+ 525 443
s 3244
+ 3245 0
= 3246 3244
imp 3247 83
all 3248
imp 3249 83
+ 508 21
spec 161 3251 542
+ 600 20
+ 3253 116
+ 3254 0
= 3255 3244
imp 3256 83
all 3257
imp 3258 83
= 3246 3254
imp 3260 83
all 3261
imp 3262 83
+ 2738 463
s 3264
+ 3265 0
+ 607 101
+ 3267 297
= 3266 3268
imp 3269 83
all 3270
imp 3271 83
+ 3268 0
= 3273 8
imp 3274 83
all 3275
imp 3276 83
= 3266 8
imp 3278 83
all 3279
imp 3280 83
imp 3277 3281
imp 3272 3282
+ 460 54
+ 3284 662
s 3285
+ 3286 0
= 3287 20
imp 3288 83
all 3289
imp 3290 83
= 3287 8
imp 3292 83
all 3293
imp 3294 83
imp 97 3295
imp 3291 3296
all 3297
+ 679 8
+ 3299 101
s 3251
spec 114 3301 542
spec 3298 3300 3302
spec 3283 3251 3303
+ 3301 1
= 3305 3300
spec 3261 1 542
+ 3245 1
= 3308 0
+ 715 492
+ 691 3310
+ 690 3311
+ 51 3312
= 0 3254
= 3254 0
+ 51 695
+ 715 1
+ 453 3317
+ 703 3318
+ 51 3319
+ 3316 3320
+ 695 3319
= 3322 3312
+ 733 1
+ 692 3324
+ 453 3325
+ 720 3326
+ 733 492
+ 715 3328
+ 691 3329
= 3327 3330
+ 51 720
+ 51 3326
+ 3332 3333
+ 51 3330
= 3334 3335
imp 3331 3336
imp 932 3337
+ 752 1
+ 711 3339
+ 692 3340
+ 1795 3341
= 3342 8
+ 51 1795
+ 51 3341
+ 3344 3345
= 3346 940
imp 3343 3347
imp 932 3348
all 3349
+ 1578 1
+ 729 3351
+ 711 3352
+ 1805 3353
= 3354 8
+ 51 1805
+ 51 3353
+ 3356 3357
= 3358 382
imp 3355 3359
imp 945 3360
all 3361
all 3362
+ 51 1818
+ 3364 774
= 3365 382
imp 1820 3366
imp 945 3367
all 3368
all 3369
all 3370
spec 966 695 967
spec 3371 3319 3372
spec 3363 1 3373
spec 3350 3312 3374
spec 3338 0 3375
mp 932 3376 973
+ 694 3318
= 3378 3311
+ 717 3325
= 3380 3329
+ 51 3325
+ 818 3382
+ 55 3329
= 3383 3384
imp 3381 3385
imp 710 3386
+ 735 3340
= 3388 8
+ 51 3340
+ 1845 3390
= 3391 742
imp 3389 3392
imp 710 3393
all 3394
+ 754 3352
= 3396 8
+ 51 3352
+ 1853 3398
= 3399 382
imp 3397 3400
imp 747 3401
all 3402
all 3403
spec 1869 3318 1870
spec 3404 54 3405
spec 3395 3311 3406
spec 3387 8 3407
mp 710 3408 809
+ 693 3317
= 3410 3310
+ 716 3324
= 3412 3328
+ 51 3324
+ 864 3414
+ 55 3328
= 3415 3416
imp 3413 3417
imp 710 3418
+ 734 3339
= 3420 8
+ 51 3339
+ 872 3422
= 3423 742
imp 3421 3424
imp 710 3425
all 3426
+ 753 3351
= 3428 8
+ 51 3351
+ 882 3430
= 3431 382
imp 3429 3432
imp 747 3433
all 3434
all 3435
spec 1908 3317 1909
spec 3436 54 3437
spec 3427 3310 3438
spec 3419 20 3439
mp 710 3440 809
+ 55 1
+ 934 3442
+ 55 492
= 3443 3444
imp 1916 3445
imp 860 3446
= 3443 742
imp 1921 3448
imp 860 3449
all 3450
= 3443 382
imp 1921 3452
imp 878 3453
all 3454
all 3455
+ 934 892
= 3457 382
imp 1932 3458
imp 878 3459
all 3460
all 3461
all 3462
spec 908 492 921
spec 3463 1 3464
spec 3456 54 3465
spec 3451 492 3466
spec 3447 101 3467
mp 860 3468 927
mp 1916 3469 1946
mp 3411 3441 3470
mp 3379 3409 3471
mp 3323 3377 3472
= 101 3320
= 3299 3316
+ 703 720
= 3253 3476
= 116 0
+ 3476 0
= 3254 3479
imp 3478 3480
imp 3477 3481
= 3267 8
= 297 0
= 3268 11
imp 3484 3485
imp 3483 3486
all 3487
s 2738
+ 3489 116
= 3490 8
+ 3490 20
= 3492 11
imp 340 3493
imp 3491 3494
all 3495
all 3496
spec 449 3299 542
spec 3497 101 3498
spec 3488 3316 3499
spec 3482 3320 3500
= 3253 0
+ 705 1006
+ 704 701
= 3504 695
+ 718 714
= 3506 720
+ 723 1015
= 3508 3332
imp 3507 3509
imp 932 3510
+ 736 732
= 3512 8
+ 740 1024
= 3514 940
imp 3513 3515
imp 932 3516
all 3517
+ 755 751
= 3519 8
+ 759 1034
= 3521 382
imp 3520 3522
imp 945 3523
all 3524
all 3525
+ 729 1817
+ 3527 101
= 3528 8
+ 51 3527
+ 3530 774
= 3531 382
imp 3529 3532
imp 945 3533
all 3534
all 3535
all 3536
spec 966 704 967
spec 3537 701 3538
spec 3526 1 3539
spec 3518 695 3540
spec 3511 0 3541
mp 932 3542 973
+ 816 815
= 3544 818
imp 1838 3545
imp 860 3546
+ 825 824
= 3548 742
imp 1844 3549
imp 860 3550
all 3551
+ 834 833
= 3553 382
imp 1852 3554
imp 878 3555
all 3556
all 3557
+ 51 1817
+ 3559 892
= 3560 382
imp 1861 3561
imp 878 3562
all 3563
all 3564
all 3565
spec 908 694 921
spec 3566 700 3567
spec 3558 54 3568
spec 3552 694 3569
spec 3547 8 3570
mp 860 3571 927
mp 1836 3572 1948
mp 3505 3543 3573
+ 703 718
= 600 3575
+ 3575 0
= 3253 3577
imp 340 3578
imp 3576 3579
= 607 8
= 3267 11
imp 2441 3582
imp 3581 3583
all 3584
= 3489 8
+ 3489 20
= 3587 11
imp 340 3588
imp 3586 3589
all 3590
all 3591
spec 449 679 542
spec 3592 8 3593
spec 3585 705 3594
spec 3580 1006 3595
mp 980 3596 1778
mp 1147 3597 1223
subst 3502 3503 3316 3574 3598
mp 3475 3501 3599
+ 703 3326
= 0 3601
= 3601 0
spec 6 101 542
+ 1 3319
+ 1 3326
= 3606 5
= 3326 0
+ 1 3318
+ 1 3325
= 3610 5
= 3325 0
+ 1 3317
+ 1 3324
= 3614 5
= 3324 0
+ 101 1
add0 101
law 3618
= 3324 2
spec 56 101 542
refl 3317
law 3622
subst 3620 715 101 3621 3623
subst 3616 3617 101 3619 3624
refl 3613
law 3626
subst 3615 3317 101 3625 3627
+ 0 3324
= 3325 3629
refl 3318
law 3631
subst 3630 453 1 1195 3632
subst 3612 3613 664 3628 3633
subst 3612 664 101 3604 3634
refl 3609
law 3636
subst 3611 3318 101 3635 3637
+ 0 3325
= 3326 3639
refl 3319
law 3641
subst 3640 703 1 1241 3642
subst 3608 3609 664 3638 3643
subst 3608 664 101 3604 3644
refl 3605
law 3646
subst 3607 3319 101 3645 3647
+ 0 3326
= 3601 3649
refl 3320
law 3651
subst 3650 51 1 1217 3652
subst 3603 3605 664 3648 3653
subst 3603 664 101 3604 3654
subst 3602 3320 101 3655 3652
mp 3474 3600 3656
subst 3315 3321 3313 3473 3657
refl 3300
law 3659
subst 3314 3300 3313 3658 3660
+ 3313 1784
+ 3312 1007
= 3663 3312
+ 3330 1012
= 3665 3330
+ 3335 1790
= 3667 3335
imp 3666 3668
imp 932 3669
+ 752 492
+ 733 3671
+ 715 3672
+ 3673 1021
= 3674 8
+ 51 3673
+ 3676 1799
= 3677 940
imp 3675 3678
imp 932 3679
all 3680
+ 1578 492
+ 752 3682
+ 733 3683
+ 3684 1031
= 3685 8
+ 51 3684
+ 3687 1809
= 3688 382
imp 3686 3689
imp 945 3690
all 3691
all 3692
* 54 766
+ 3694 492
+ 1578 3695
+ 752 3696
+ 3697 101
= 3698 8
+ 51 3697
+ 3700 774
= 3701 382
imp 3699 3702
imp 945 3703
all 3704
all 3705
all 3706
spec 966 3312 967
spec 3707 1007 3708
spec 3693 1 3709
spec 3681 3312 3710
spec 3670 0 3711
mp 932 3712 973
+ 3311 700
= 3714 3311
+ 3329 713
= 3716 3329
+ 3384 1060
= 3718 3384
imp 3717 3719
imp 710 3720
+ 3672 731
= 3722 8
+ 55 3672
+ 3724 1067
= 3725 742
imp 3723 3726
imp 710 3727
all 3728
+ 3683 750
= 3730 8
+ 55 3683
+ 3732 1075
= 3733 382
imp 3731 3734
imp 747 3735
all 3736
all 3737
+ 3696 101
= 3739 8
+ 55 3696
+ 3741 774
= 3742 382
imp 3740 3743
imp 747 3744
all 3745
all 3746
all 3747
spec 790 3311 803
spec 3748 700 3749
spec 3738 54 3750
spec 3729 3311 3751
spec 3721 8 3752
mp 710 3753 809
+ 3310 699
= 3755 3310
+ 3328 712
= 3757 3328
+ 3416 863
= 3759 3416
imp 3758 3760
imp 710 3761
+ 3671 730
= 3763 8
+ 55 3671
+ 3765 871
= 3766 742
imp 3764 3767
imp 710 3768
all 3769
+ 3682 749
= 3771 8
+ 55 3682
+ 3773 881
= 3774 382
imp 3772 3775
imp 747 3776
all 3777
all 3778
+ 3695 101
= 3780 8
+ 55 3695
+ 3782 774
= 3783 382
imp 3781 3784
imp 747 3785
all 3786
all 3787
all 3788
spec 790 3310 803
spec 3789 699 3790
spec 3779 54 3791
spec 3770 3310 3792
spec 3762 20 3793
mp 710 3794 809
+ 3444 933
= 3796 3444
imp 1916 3797
imp 710 3798
= 3796 742
imp 1921 3800
imp 710 3801
all 3802
= 3796 382
imp 1921 3804
imp 747 3805
all 3806
all 3807
+ 3444 774
= 3809 382
imp 1932 3810
imp 747 3811
all 3812
all 3813
all 3814
spec 790 492 803
spec 3815 1 3816
spec 3808 54 3817
spec 3803 492 3818
spec 3799 101 3819
mp 710 3820 809
mp 1916 3821 1946
mp 3756 3795 3822
mp 3715 3754 3823
mp 3664 3713 3824
= 3301 3313
+ 703 3330
= 3245 3827
+ 3827 0
= 3308 3829
imp 1955 3830
imp 3828 3831
= 3265 8
+ 3265 1
= 3834 11
imp 1955 3835
imp 3833 3836
all 3837
= 3286 8
+ 3286 20
= 3840 11
imp 340 3841
imp 3839 3842
all 3843
all 3844
spec 449 3301 542
spec 3845 1 3846
spec 3838 3313 3847
spec 3832 1784 3848
= 3245 0
+ 54 3251
+ 54 3244
= 3852 0
+ 715 54
+ 691 3854
+ 690 3855
+ 51 3856
+ 1268 3857
+ 1267 3856
= 3859 3312
+ 733 54
+ 715 3861
+ 691 3862
+ 1277 3863
= 3864 3330
+ 51 3863
+ 1282 3866
= 3867 3335
imp 3865 3868
imp 932 3869
+ 752 54
+ 733 3871
+ 715 3872
+ 1290 3873
= 3874 8
+ 51 3873
+ 1295 3876
= 3877 940
imp 3875 3878
imp 932 3879
all 3880
+ 1578 54
+ 752 3882
+ 733 3883
+ 1304 3884
= 3885 8
+ 51 3884
+ 1309 3887
= 3888 382
imp 3886 3889
imp 945 3890
all 3891
all 3892
spec 1329 3856 1330
spec 3893 1 3894
spec 3881 3312 3895
spec 3870 0 3896
mp 932 3897 973
+ 1266 3855
= 3899 3311
+ 1276 3862
= 3901 3329
+ 55 3862
+ 1340 3903
= 3904 3384
imp 3902 3905
imp 860 3906
+ 1289 3872
= 3908 8
+ 55 3872
+ 1348 3910
= 3911 742
imp 3909 3912
imp 860 3913
all 3914
+ 1303 3883
= 3916 8
+ 55 3883
+ 1357 3918
= 3919 382
imp 3917 3920
imp 878 3921
all 3922
all 3923
spec 2050 3855 2051
spec 3924 54 3925
spec 3915 3311 3926
spec 3907 8 3927
mp 860 3928 927
+ 1265 3854
= 3930 3310
+ 1275 3861
= 3932 3328
+ 55 3861
+ 1385 3934
= 3935 3416
imp 3933 3936
imp 860 3937
+ 1288 3871
= 3939 8
+ 55 3871
+ 1393 3941
= 3942 742
imp 3940 3943
imp 860 3944
all 3945
+ 1302 3882
= 3947 8
+ 55 3882
+ 1402 3949
= 3950 382
imp 3948 3951
imp 878 3952
all 3953
all 3954
spec 1419 3854 1420
spec 3955 54 3956
spec 3946 3310 3957
spec 3938 20 3958
mp 860 3959 927
+ 55 54
+ 1428 3961
= 3962 3444
imp 1427 3963
imp 860 3964
= 3962 742
imp 1433 3966
imp 860 3967
all 3968
= 3962 382
imp 1433 3970
imp 878 3971
all 3972
all 3973
+ 1428 892
= 3975 382
imp 1444 3976
imp 878 3977
all 3978
all 3979
all 3980
spec 908 54 921
spec 3981 54 3982
spec 3974 54 3983
spec 3969 492 3984
spec 3965 101 3985
mp 860 3986 927
mp 1427 3987 1466
mp 3931 3960 3988
mp 3900 3929 3989
mp 3860 3898 3990
= 3251 3857
= 3244 0
= 3852 1476
imp 3993 3994
imp 1474 3995
= 3264 0
+ 54 3264
= 3998 11
imp 3997 3999
imp 1480 4000
all 4001
spec 1492 3251 1493
spec 4002 1268 4003
spec 3996 3857 4004
mp 1472 4005 1540
+ 453 3854
+ 703 4007
+ 51 4008
+ 4009 2246
+ 4008 2245
= 4011 3856
+ 692 3861
+ 453 4013
+ 4014 2250
= 4015 3863
+ 51 4014
+ 4017 2253
= 4018 3866
imp 4016 4019
imp 932 4020
+ 711 3871
+ 692 4022
+ 4023 2258
= 4024 8
+ 51 4023
+ 4026 2261
= 4027 940
imp 4025 4028
imp 932 4029
all 4030
+ 729 3882
+ 711 4032
+ 4033 2267
= 4034 8
+ 51 4033
+ 4036 2270
= 4037 382
imp 4035 4038
imp 945 4039
all 4040
all 4041
+ 3694 54
+ 748 4043
+ 729 4044
+ 4045 101
= 4046 8
+ 51 4045
+ 4048 774
= 4049 382
imp 4047 4050
imp 945 4051
all 4052
all 4053
all 4054
spec 966 4008 967
spec 4055 2245 4056
spec 4042 1 4057
spec 4031 3856 4058
spec 4021 0 4059
mp 932 4060 973
+ 4007 1542
= 4062 3855
+ 4013 1548
= 4064 3862
+ 51 4013
+ 4066 2286
= 4067 3903
imp 4065 4068
imp 860 4069
+ 4022 1557
= 4071 8
+ 51 4022
+ 4073 2293
= 4074 742
imp 4072 4075
imp 860 4076
all 4077
+ 4032 1567
= 4079 8
+ 51 4032
+ 4081 2301
= 4082 382
imp 4080 4083
imp 878 4084
all 4085
all 4086
+ 4044 101
= 4088 8
+ 51 4044
+ 4090 892
= 4091 382
imp 4089 4092
imp 878 4093
all 4094
all 4095
all 4096
spec 908 4007 921
spec 4097 1542 4098
spec 4087 54 4099
spec 4078 3855 4100
spec 4070 8 4101
mp 860 4102 927
+ 3854 699
= 4104 3854
+ 3861 712
= 4106 3861
+ 51 3861
+ 4108 1643
= 4109 3934
imp 4107 4110
imp 860 4111
+ 3871 730
= 4113 8
+ 51 3871
+ 4115 1650
= 4116 742
imp 4114 4117
imp 860 4118
all 4119
+ 3882 749
= 4121 8
+ 51 3882
+ 4123 1658
= 4124 382
imp 4122 4125
imp 878 4126
all 4127
all 4128
+ 4043 101
= 4130 8
+ 51 4043
+ 4132 892
= 4133 382
imp 4131 4134
imp 878 4135
all 4136
all 4137
all 4138
spec 908 3854 921
spec 4139 699 4140
spec 4129 54 4141
spec 4120 3854 4142
spec 4112 20 4143
mp 860 4144 927
+ 3961 933
= 4146 3961
imp 710 4147
imp 710 4148
= 4146 742
imp 2200 4150
imp 710 4151
all 4152
= 4146 382
imp 2200 4154
imp 747 4155
all 4156
all 4157
+ 3961 774
= 4159 382
imp 1444 4160
imp 747 4161
all 4162
all 4163
all 4164
spec 790 54 803
spec 4165 1 4166
spec 4158 54 4167
spec 4153 54 4168
spec 4149 101 4169
mp 710 4170 809
mp 710 4171 809
mp 4105 4145 4172
mp 4063 4103 4173
mp 4012 4061 4174
= 508 4009
+ 703 4014
= 525 4177
+ 4177 0
= 3244 4179
imp 2337 4180
imp 4178 4181
= 2738 8
= 3264 11
imp 2341 4184
imp 4183 4185
all 4186
= 3284 8
+ 3284 20
= 4189 11
imp 340 4190
imp 4188 4191
all 4192
all 4193
spec 449 508 542
spec 4194 21 4195
spec 4187 4009 4196
spec 4182 2246 4197
+ 3320 1268
+ 3319 1267
= 4200 4008
+ 3326 1277
= 4202 4014
+ 3333 1282
= 4204 4017
imp 4203 4205
imp 932 4206
+ 3341 1290
= 4208 8
+ 3345 1295
= 4210 940
imp 4209 4211
imp 932 4212
all 4213
+ 3353 1304
= 4215 8
+ 3357 1309
= 4217 382
imp 4216 4218
imp 945 4219
all 4220
all 4221
+ 3694 1
+ 748 4223
+ 729 4224
+ 4225 101
= 4226 8
+ 51 4225
+ 4228 774
= 4229 382
imp 4227 4230
imp 945 4231
all 4232
all 4233
all 4234
spec 966 3319 967
spec 4235 1267 4236
spec 4222 1 4237
spec 4214 4008 4238
spec 4207 0 4239
mp 932 4240 973
+ 3318 1266
= 4242 4007
+ 3325 1276
= 4244 4013
+ 3382 1340
= 4246 4066
imp 4245 4247
imp 932 4248
+ 3340 1289
= 4250 8
+ 3390 1348
= 4252 940
imp 4251 4253
imp 932 4254
all 4255
+ 3352 1303
= 4257 8
+ 3398 1357
= 4259 382
imp 4258 4260
imp 945 4261
all 4262
all 4263
+ 4224 101
= 4265 8
+ 51 4224
+ 4267 774
= 4268 382
imp 4266 4269
imp 945 4270
all 4271
all 4272
all 4273
spec 966 3318 967
spec 4274 1266 4275
spec 4264 1 4276
spec 4256 4007 4277
spec 4249 8 4278
mp 932 4279 973
+ 3317 1265
= 4281 3854
+ 3324 1275
= 4283 3861
+ 3414 1385
= 4285 4108
imp 4284 4286
imp 932 4287
+ 3339 1288
= 4289 8
+ 3422 1393
= 4291 940
imp 4290 4292
imp 932 4293
all 4294
+ 3351 1302
= 4296 8
+ 3430 1402
= 4298 382
imp 4297 4299
imp 945 4300
all 4301
all 4302
+ 4223 101
= 4304 8
+ 51 4223
+ 4306 774
= 4307 382
imp 4305 4308
imp 945 4309
all 4310
all 4311
all 4312
spec 966 3317 967
spec 4313 1265 4314
spec 4303 1 4315
spec 4295 3854 4316
spec 4288 20 4317
mp 932 4318 973
+ 3442 1428
= 4320 3961
imp 860 4321
imp 710 4322
= 4320 742
imp 1683 4324
imp 710 4325
all 4326
= 4320 382
imp 1683 4328
imp 747 4329
all 4330
all 4331
+ 3442 774
= 4333 382
imp 951 4334
imp 747 4335
all 4336
all 4337
all 4338
spec 790 1 803
spec 4339 54 4340
spec 4332 54 4341
spec 4327 54 4342
spec 4323 101 4343
mp 710 4344 809
mp 860 4345 927
mp 4282 4319 4346
mp 4243 4280 4347
mp 4201 4241 4348
= 116 3601
+ 3601 0
= 525 4351
imp 1498 4352
imp 4350 4353
= 2738 11
imp 1498 4355
imp 1713 4356
all 4357
= 460 8
+ 460 20
= 4360 11
imp 340 4361
imp 4359 4362
all 4363
all 4364
spec 449 101 542
spec 4365 54 4366
spec 4358 3320 4367
spec 4354 1268 4368
mp 3474 4369 3656
mp 1472 4370 1540
subst 1481 4199 4009 4349 4371
mp 4176 4198 4372
mp 2336 4373 2451
subst 3993 4010 3857 4175 4374
mp 3992 4006 4375
subst 3853 3858 3313 3991 4376
spec 451 3251 542
subst 3850 3851 3313 4377 4378
mp 3826 3849 4379
mp 1951 4380 2568
subst 3309 3662 3313 3825 4381
subst 3309 3313 3300 3661 4382
mp 3306 3307 4383
intro 4384
mp 3263 3304 4385
+ 3253 0
= 4387 525
imp 4388 83
all 4389
imp 4390 83
+ 3267 0
= 4392 2738
imp 4393 83
all 4394
imp 4395 83
+ 2738 8
= 3273 4397
imp 4398 83
all 4399
imp 4400 83
imp 3239 4401
imp 4396 4402
+ 3490 0
= 4404 3284
imp 4405 83
all 4406
imp 4407 83
+ 3492 0
+ 3284 8
= 4409 4410
imp 4411 83
all 4412
imp 4413 83
imp 97 4414
imp 4408 4415
all 4416
s 3284
+ 4418 297
+ 4419 0
= 4420 101
imp 4421 83
all 4422
imp 4423 83
+ 4419 20
+ 4425 0
= 4426 124
imp 4427 83
all 4428
imp 4429 83
imp 97 4430
imp 4424 4431
all 4432
all 4433
spec 133 3299 542
spec 4434 508 4435
spec 4417 101 4436
spec 4403 21 4437
= 601 116
imp 4439 83
all 4440
imp 4441 83
= 608 297
imp 4443 83
all 4444
imp 4445 83
+ 297 8
= 4392 4447
imp 4448 83
all 4449
imp 4450 83
imp 110 4451
imp 4446 4452
+ 3489 0
= 4454 460
imp 4455 83
all 4456
imp 4457 83
+ 3587 0
+ 460 8
= 4459 4460
imp 4461 83
all 4462
imp 4463 83
imp 97 4464
imp 4458 4465
all 4466
+ 4418 0
= 4468 101
imp 4469 83
all 4470
imp 4471 83
+ 4418 20
+ 4473 0
= 4474 124
imp 4475 83
all 4476
imp 4477 83
imp 97 4478
imp 4472 4479
all 4480
all 4481
spec 133 679 542
spec 4482 101 4483
spec 4467 8 4484
spec 4453 54 4485
mp 4442 4486 542
mp 487 4487 542
mp 4391 4438 4488
mp 3234 4489 542
mp 3259 4386 4490
mp 3250 3252 4491
intro 4492
mp 3235 3243 4493
mp 505 542 4494
mp 506 3230 4495
intro 4496
imp 2648 83
spec 3241 54 3242
= 608 525
imp 4500 83
all 4501
imp 4502 83
spec 161 508 542
+ 600 116
+ 4505 0
= 4506 525
imp 4507 83
all 4508
imp 4509 83
= 608 4505
imp 4511 83
all 4512
imp 4513 83
+ 607 297
= 4454 4515
imp 4516 83
all 4517
imp 4518 83
+ 4515 0
= 4520 8
imp 4521 83
all 4522
imp 4523 83
= 4454 8
imp 4525 83
all 4526
imp 4527 83
imp 4524 4528
imp 4519 4529
= 4468 20
imp 4531 83
all 4532
imp 4533 83
= 4468 8
imp 4535 83
all 4536
imp 4537 83
imp 97 4538
imp 4534 4539
all 4540
+ 679 101
spec 114 600 542
spec 4541 4542 4543
spec 4530 508 4544
= 3253 4542
spec 4512 20 542
= 3267 0
+ 703 3311
+ 51 4549
= 0 4505
= 4505 0
+ 705 3320
+ 704 3319
= 4554 4549
+ 718 3326
+ 453 3329
= 4556 4557
+ 723 3333
+ 51 4557
= 4559 4560
imp 4558 4561
imp 932 4562
+ 736 3341
= 4564 8
+ 740 3345
= 4566 940
imp 4565 4567
imp 932 4568
all 4569
+ 755 3353
= 4571 8
+ 759 3357
= 4573 382
imp 4572 4574
imp 945 4575
all 4576
all 4577
spec 3537 3319 3538
spec 4578 1 4579
spec 4570 4549 4580
spec 4563 0 4581
mp 932 4582 973
+ 816 3382
+ 51 3329
= 4584 4585
imp 3381 4586
imp 932 4587
+ 825 3390
= 4589 940
imp 3389 4590
imp 932 4591
all 4592
+ 834 3398
= 4594 382
imp 3397 4595
imp 945 4596
all 4597
all 4598
+ 3559 774
= 4600 382
imp 1861 4601
imp 945 4602
all 4603
all 4604
all 4605
spec 966 694 967
spec 4606 3318 4607
spec 4599 1 4608
spec 4593 3311 4609
spec 4588 8 4610
mp 932 4611 973
mp 3379 4612 3471
mp 4555 4583 4613
= 4505 3577
imp 3478 4615
imp 3576 4616
= 4515 11
imp 3484 4618
imp 3581 4619
all 4620
spec 3592 101 3593
spec 4621 705 4622
spec 4617 3320 4623
mp 980 4624 1778
mp 3474 4625 3656
subst 4552 4553 4550 4614 4626
refl 4542
law 4628
subst 4551 4542 4550 4627 4629
+ 453 3310
+ 703 4631
+ 51 4632
+ 4633 1544
+ 4632 1543
= 4635 4549
+ 692 3328
+ 453 4637
+ 4638 1549
= 4639 4557
+ 51 4638
+ 4641 1552
= 4642 4560
imp 4640 4643
imp 932 4644
+ 711 3671
+ 692 4646
+ 4647 1558
= 4648 8
+ 51 4647
+ 4650 1561
= 4651 940
imp 4649 4652
imp 932 4653
all 4654
+ 729 3682
+ 711 4656
+ 4657 1568
= 4658 8
+ 51 4657
+ 4660 1571
= 4661 382
imp 4659 4662
imp 945 4663
all 4664
all 4665
+ 748 3695
+ 729 4667
+ 4668 101
= 4669 8
+ 51 4668
+ 4671 774
= 4672 382
imp 4670 4673
imp 945 4674
all 4675
all 4676
all 4677
spec 966 4632 967
spec 4678 1543 4679
spec 4666 1 4680
spec 4655 4549 4681
spec 4645 0 4682
mp 932 4683 973
+ 4631 1542
= 4685 3311
+ 4637 1548
= 4687 3329
+ 51 4637
+ 4689 1601
= 4690 4585
imp 4688 4691
imp 932 4692
+ 4646 1557
= 4694 8
+ 51 4646
+ 4696 1608
= 4697 940
imp 4695 4698
imp 932 4699
all 4700
+ 4656 1567
= 4702 8
+ 51 4656
+ 4704 1616
= 4705 382
imp 4703 4706
imp 945 4707
all 4708
all 4709
+ 4667 101
= 4711 8
+ 51 4667
+ 4713 774
= 4714 382
imp 4712 4715
imp 945 4716
all 4717
all 4718
all 4719
spec 966 4631 967
spec 4720 1542 4721
spec 4710 1 4722
spec 4701 3311 4723
spec 4693 8 4724
mp 932 4725 973
+ 51 3328
+ 4727 1643
= 4728 3416
imp 3758 4729
imp 860 4730
+ 51 3671
+ 4732 1650
= 4733 742
imp 3764 4734
imp 860 4735
all 4736
+ 51 3682
+ 4738 1658
= 4739 382
imp 3772 4740
imp 878 4741
all 4742
all 4743
+ 51 3695
+ 4745 892
= 4746 382
imp 3781 4747
imp 878 4748
all 4749
all 4750
all 4751
spec 908 3310 921
spec 4752 699 4753
spec 4744 54 4754
spec 4737 3310 4755
spec 4731 20 4756
mp 860 4757 927
mp 3756 4758 3822
mp 4686 4726 4759
mp 4636 4684 4760
= 600 4633
+ 703 4638
= 607 4763
+ 4763 0
= 3267 4765
imp 2441 4766
imp 4764 4767
= 3490 11
imp 3478 4769
imp 3586 4770
all 4771
= 4418 8
= 4473 11
imp 340 4774
imp 4773 4775
all 4776
all 4777
spec 449 600 542
spec 4778 20 4779
spec 4772 4633 4780
spec 4768 1544 4781
= 1482 0
+ 1268 4009
+ 1267 4008
= 4785 4632
+ 1277 4014
= 4787 4638
+ 1282 4017
= 4789 4641
imp 4788 4790
imp 932 4791
+ 1290 4023
= 4793 8
+ 1295 4026
= 4795 940
imp 4794 4796
imp 932 4797
all 4798
+ 1304 4033
= 4800 8
+ 1309 4036
= 4802 382
imp 4801 4803
imp 945 4804
all 4805
all 4806
spec 1329 4008 1330
spec 4807 1 4808
spec 4799 4632 4809
spec 4792 0 4810
mp 932 4811 973
+ 1266 4007
= 4813 4631
+ 1276 4013
= 4815 4637
+ 1340 4066
= 4817 4689
imp 4816 4818
imp 932 4819
+ 1289 4022
= 4821 8
+ 1348 4073
= 4823 940
imp 4822 4824
imp 932 4825
all 4826
+ 1303 4032
= 4828 8
+ 1357 4081
= 4830 382
imp 4829 4831
imp 945 4832
all 4833
all 4834
spec 1374 4007 1375
spec 4835 1 4836
spec 4827 4631 4837
spec 4820 8 4838
mp 932 4839 973
+ 1385 4108
= 4841 4727
imp 3933 4842
imp 932 4843
+ 1393 4115
= 4845 940
imp 3940 4846
imp 932 4847
all 4848
+ 1402 4123
= 4850 382
imp 3948 4851
imp 945 4852
all 4853
all 4854
spec 2945 3854 2946
spec 4855 1 4856
spec 4849 3310 4857
spec 4844 20 4858
mp 932 4859 973
mp 3931 4860 3988
mp 4814 4840 4861
mp 4786 4812 4862
= 1482 1476
imp 1481 4864
imp 1474 4865
= 2738 0
+ 54 2738
= 4868 11
imp 4867 4869
imp 1480 4870
all 4871
spec 1492 508 1493
spec 4872 1268 4873
spec 4866 4009 4874
mp 1472 4875 1540
mp 4176 4876 4372
subst 4783 4784 4633 4863 4877
spec 451 508 542
subst 990 1263 4633 4878 4879
mp 4762 4782 4880
mp 1702 4881 1771
subst 4548 4634 4550 4761 4882
subst 4548 4550 4542 4630 4883
mp 4546 4547 4884
intro 4885
mp 4514 4545 4886
= 4520 4447
imp 4888 83
all 4889
imp 4890 83
imp 3239 4891
imp 4446 4892
spec 4467 101 4484
spec 4893 54 4894
mp 4442 4895 542
mp 2648 4896 542
mp 4510 4887 4897
mp 4503 4504 4898
intro 4899
mp 4498 4499 4900
mp 497 542 4901
mp 498 4497 4902
intro 4903
imp 574 83
imp 565 4905
mp 574 542 542
intro 4907
intro 4908
mp 4906 542 4909
intro 4910
dne 4911
mp 574 4904 4912
intro 4913
mp 565 542 542
intro 4915
intro 4916
mp 4906 542 4917
intro 4918
dne 4919
mp 565 4914 4920
intro 4921
imp 564 83
imp 546 4923
mp 564 542 542
intro 4925
intro 4926
mp 4924 542 4927
intro 4928
dne 4929
mp 564 4922 4930
intro 4931
mp 546 542 542
intro 4933
intro 4934
mp 4924 542 4935
intro 4936
dne 4937
mp 546 4932 4938
intro 4939
mp 515 542 4940
= 11 1
imp 4942 83
all 4943
imp 4944 83
spec 194 0 542
spec 193 1 4946
imp 200 83
imp 4948 4945
spec 482 1 542
spec 4949 0 4950
= 196 1
imp 4952 83
all 4953
imp 4954 83
spec 161 1 542
= 196 508
imp 4957 83
all 4958
imp 4959 83
= 196 525
imp 4961 83
all 4962
imp 4963 83
= 531 8
imp 4965 83
all 4966
imp 4967 83
imp 4968 200
imp 4964 4969
imp 97 200
imp 278 4971
all 4972
spec 114 54 542
spec 4973 513 4974
spec 4970 1 4975
= 1487 513
spec 4958 20 542
= 1443 0
refl 513
law 4980
subst 540 513 1271 1774 4981
+ 1268 1544
+ 1267 1543
= 4984 1270
+ 1277 1549
= 4986 1279
+ 1282 1552
= 4988 1283
imp 4987 4989
imp 932 4990
+ 1290 1558
= 4992 8
+ 1295 1561
= 4994 940
imp 4993 4995
imp 932 4996
all 4997
+ 1304 1568
= 4999 8
+ 1309 1571
= 5001 382
imp 5000 5002
imp 945 5003
all 5004
all 5005
spec 1329 1543 1330
spec 5006 1 5007
spec 4998 1270 5008
spec 4991 0 5009
mp 932 5010 973
+ 1340 1601
= 5012 1341
imp 2285 5013
imp 932 5014
+ 1348 1608
= 5016 940
imp 2292 5017
imp 932 5018
all 5019
+ 1357 1616
= 5021 382
imp 2300 5022
imp 945 5023
all 5024
all 5025
spec 1374 1542 1375
spec 5026 1 5027
spec 5020 1269 5028
spec 5015 8 5029
mp 932 5030 973
mp 2283 5031 2333
mp 4985 5011 5032
= 1443 1476
imp 2441 5034
imp 1474 5035
+ 54 116
= 5037 11
imp 3478 5038
imp 1480 5039
all 5040
spec 1492 20 1493
spec 5041 1268 5042
spec 5036 1544 5043
= 709 0
+ 1268 1784
+ 1282 1790
= 5047 1282
imp 2871 5048
imp 932 5049
+ 1295 1799
= 5051 940
imp 2877 5052
imp 932 5053
all 5054
+ 1309 1809
= 5056 382
imp 2884 5057
imp 945 5058
all 5059
all 5060
spec 1329 1007 1330
spec 5061 1 5062
spec 5055 1267 5063
spec 5050 0 5064
mp 932 5065 973
mp 2869 5066 2953
= 709 1476
imp 1955 5068
imp 1474 5069
= 709 11
imp 1955 5071
imp 1480 5072
all 5073
spec 1492 1 1493
spec 5074 1268 5075
spec 5070 1784 5076
mp 1472 5077 1540
mp 1951 5078 2568
subst 5045 5046 1268 5067 5079
spec 451 1 542
subst 1498 709 1268 5080 5081
mp 1472 5044 5082
mp 1702 5083 1771
subst 4979 4983 1271 5033 5084
subst 4979 1271 513 4982 5085
mp 4977 4978 5086
intro 5087
mp 4960 4976 5088
mp 520 5089 542
mp 4955 4956 5090
intro 5091
mp 4948 4951 5092
mp 4945 4947 5093
= 10 1
imp 5095 83
all 5096
imp 5097 83
imp 5098 83
spec 482 0 542
spec 481 1 5100
mp 5099 5101 5092
mp 91 5094 5102
intro 5103
mp 521 4941 5104
intro 5105
mp 524 544 5106
intro 5107
= 21 21
imp 545 5109
+ 555 443
= 5111 443
imp 5112 83
all 5113
imp 5114 83
imp 5115 83
imp 505 5116
imp 5117 83
imp 550 5118
imp 5119 83
imp 5110 5120
imp 5121 83
imp 4906 83
= 116 1
= 8 443
imp 5124 5125
= 196 297
imp 5127 83
all 5128
imp 5129 83
= 149 297
imp 5131 83
all 5132
imp 5133 83
+ 467 20
= 5135 463
imp 5136 83
all 5137
imp 5138 83
imp 5139 83
imp 5134 5140
imp 5141 83
imp 5130 5142
imp 5143 83
imp 5126 5144
imp 5145 83
= 0 443
imp 5124 5147
+ 467 8
= 5149 463
imp 5150 83
all 5151
imp 5152 83
imp 5153 83
imp 332 5154
imp 5155 83
imp 5130 5156
imp 5157 83
imp 5148 5158
imp 5159 83
imp 5160 93
imp 5146 5161
= 297 1
= 8 463
imp 5163 5164
= 196 460
imp 5166 83
all 5167
imp 5168 83
= 149 460
imp 5170 83
all 5171
imp 5172 83
+ 465 20
= 5174 662
imp 5175 83
all 5176
imp 5177 83
imp 5178 83
imp 5173 5179
imp 5180 83
imp 5169 5181
imp 5182 83
imp 5165 5183
imp 5184 83
= 0 463
imp 5163 5186
= 10 460
imp 5188 83
all 5189
imp 5190 83
+ 465 8
= 5192 662
imp 5193 83
all 5194
imp 5195 83
imp 5196 83
imp 5191 5197
imp 5198 83
imp 5169 5199
imp 5200 83
imp 5187 5201
imp 5202 83
imp 5203 93
imp 5185 5204
all 5205
= 8 662
imp 245 5207
= 408 461
imp 5209 83
all 5210
imp 5211 83
imp 5212 83
imp 407 5213
imp 5214 83
imp 251 5215
imp 5216 83
imp 5208 5217
imp 5218 83
= 0 662
imp 245 5220
= 355 461
imp 5222 83
all 5223
imp 5224 83
imp 5225 83
imp 230 5226
imp 5227 83
imp 251 5228
imp 5229 83
imp 5221 5230
imp 5231 83
imp 5232 93
imp 5219 5233
all 5234
all 5235
spec 424 21 542
spec 5236 101 5237
spec 5206 0 5238
spec 5162 21 5239
mp 5123 5240 542
refl 21
law 5242
intro 5243
mp 5110 542 5244
mp 505 542 542
* 101 1
+ 5247 21
= 5248 21
spec 5113 1 542
* 116 1
+ 5251 443
= 5252 0
+ 8 20
+ 0 101
= 102 5255
spec 18 20 542
spec 5256 8 5257
subst 5147 21 5254 5258 5243
+ 1 5254
spec 6 5254 542
+ 1 21
+ 1 443
= 5263 5
refl 5262
law 5265
subst 5264 21 5254 5258 5266
+ 0 443
= 5252 5268
mul0 101
law 5270
refl 5248
law 5272
subst 5269 5247 1 5271 5273
subst 5253 5262 5260 5267 5274
subst 5253 5260 5254 5261 5275
subst 5253 5254 21 5259 5276
mp 5249 5250 5277
intro 5278
mp 5115 5246 5279
intro 5280
intro 5281
mp 5119 5245 5282
intro 5283
mp 5122 5241 5284
intro 5285
mp 507 5108 5286
intro 5287
imp 545 1525
+ 555 54
= 5290 54
imp 5291 83
all 5292
imp 5293 83
imp 5294 83
imp 497 5295
imp 5296 83
imp 550 5297
imp 5298 83
imp 5289 5299
imp 5300 83
imp 4924 83
= 20 54
imp 5124 5303
= 468 54
imp 5305 83
all 5306
imp 5307 83
imp 5308 83
imp 322 5309
imp 5310 83
imp 5130 5311
imp 5312 83
imp 5304 5313
imp 5314 83
= 0 54
imp 5124 5316
= 5149 54
imp 5318 83
all 5319
imp 5320 83
imp 5321 83
imp 332 5322
imp 5323 83
imp 5130 5324
imp 5325 83
imp 5317 5326
imp 5327 83
imp 5328 340
imp 5315 5329
imp 5163 498
= 5174 54
imp 5332 83
all 5333
imp 5334 83
imp 5335 83
imp 5173 5336
imp 5337 83
imp 5169 5338
imp 5339 83
imp 5331 5340
imp 5341 83
imp 5163 5316
= 5192 54
imp 5344 83
all 5345
imp 5346 83
imp 5347 83
imp 5191 5348
imp 5349 83
imp 5169 5350
imp 5351 83
imp 5343 5352
imp 5353 83
imp 5354 93
imp 5342 5355
all 5356
imp 245 498
= 408 54
imp 5359 83
all 5360
imp 5361 83
imp 5362 83
imp 407 5363
imp 5364 83
imp 251 5365
imp 5366 83
imp 5358 5367
imp 5368 83
imp 245 5316
= 355 54
imp 5371 83
all 5372
imp 5373 83
imp 5374 83
imp 230 5375
imp 5376 83
imp 251 5377
imp 5378 83
imp 5370 5379
imp 5380 83
imp 5381 93
imp 5369 5382
all 5383
all 5384
spec 424 54 542
spec 5385 101 5386
spec 5357 8 5387
spec 5330 54 5388
mp 5302 5389 542
intro 1536
mp 5289 542 5391
mp 497 542 542
+ 5247 54
= 5394 54
spec 5292 1 542
+ 5251 54
= 5397 0
+ 0 54
= 5397 5399
refl 5394
law 5401
subst 5400 5247 1 5271 5402
subst 5398 859 54 927 5403
mp 5395 5396 5404
intro 5405
mp 5294 5393 5406
intro 5407
intro 5408
mp 5298 5392 5409
intro 5410
mp 5301 5390 5411
intro 5412
mp 499 5288 5413
intro 5414
= 11 463
imp 5416 83
all 5417
imp 5418 83
imp 5160 5419
imp 246 5186
= 382 662
imp 5422 83
all 5423
imp 5424 83
imp 5425 83
imp 291 5426
imp 5427 83
imp 278 5428
imp 5429 83
imp 5421 5430
imp 5431 83
= 11 662
imp 5433 83
all 5434
imp 5435 83
imp 5432 5436
all 5437
spec 400 21 542
spec 5438 101 5439
spec 5420 0 5440
mp 5123 5441 542
mp 491 5415 5442
intro 5443
= 11 54
imp 5445 83
all 5446
imp 5447 83
imp 5328 5448
imp 246 5316
= 382 54
imp 5451 83
all 5452
imp 5453 83
imp 5454 83
imp 291 5455
imp 5456 83
imp 278 5457
imp 5458 83
imp 5450 5459
imp 5460 83
imp 5461 5448
all 5462
spec 400 54 542
spec 5463 101 5464
spec 5449 8 5465
mp 5302 5466 542
mp 487 5444 5467
intro 5468
intro 5469
intro 5470
intro 5471
gen 5472
gen 5473
gen 5474
gen 5475
intro 5476
imp 184 83
spec 293 0 542
spec 292 8 5479
mp 5478 5480 542
mp 166 542 5481
intro 5482
dne 5483
intro 5484
gen 5485
gen 5486
mp 483 5477 5487
intro 5488
* 766 8
+ 5490 297
* 460 8
+ 5492 116
+ 5491 5493
= 5494 0
* 461 0
+ 5496 463
+ 766 460
* 5498 8
+ 5499 662
= 5500 0
+ 70 463
+ 137 662
+ 137 0
= 5503 5504
refl 5502
law 5506
subst 5505 463 8 542 5507
+ 64 662
= 5500 5509
refl 5497
law 5511
subst 5510 461 20 542 5512
subst 5501 5502 382 5508 5513
* 0 297
* 0 460
+ 101 116
+ 5516 5517
+ 5515 5518
= 0 5500
+ 5515 5516
+ 5521 5517
* 8 460
* 8 766
+ 5523 5524
+ 5525 0
+ 5524 0
+ 5523 5527
= 5526 5528
* 20 766
+ 5530 8
+ 5531 0
+ 5530 11
= 5532 5533
all 5534
spec 26 5515 542
spec 5535 5516 5536
spec 5529 5517 5537
+ 5521 463
+ 5525 662
= 5540 5526
+ 0 297
= 2656 5542
spec 18 116 542
spec 5543 101 5544
refl 5539
law 5546
subst 5541 463 5517 5545 5547
+ 0 662
= 5500 5549
= 5499 0
+ 297 460
* 5552 0
+ 460 766
* 5554 8
= 5555 0
+ 467 465
+ 5492 5490
= 5558 0
+ 5515 465
+ 5523 5490
+ 5523 0
= 5561 5562
* 766 0
* 0 766
= 5564 5565
spec 66 460 542
spec 5566 0 5567
refl 5560
law 5569
subst 5563 465 5516 5568 5570
+ 0 5490
= 5558 5572
= 465 5516
spec 66 297 542
spec 5574 0 5575
refl 5557
law 5577
subst 5573 467 5515 5576 5578
subst 5559 5560 5521 5571 5579
* 5554 0
+ 465 5564
= 5581 5582
+ 766 8
* 5584 0
+ 5564 59
= 5585 5586
all 5587
spec 80 297 542
spec 5588 460 5589
spec 5583 0 5590
subst 5556 5557 5521 5580 5591
= 5499 64
+ 766 0
+ 0 766
= 5594 5595
spec 18 460 542
spec 5596 297 5597
refl 5496
law 5599
subst 5593 461 5552 5598 5600
subst 5551 5553 5521 5592 5601
subst 5550 5496 5521 5602 5512
subst 5501 5539 5522 5548 5603
subst 5501 5522 5519 5538 5604
subst 5520 5497 5519 5605 5512
+ 5516 116
+ 5515 101
+ 5607 5608
+ 5524 297
+ 5523 116
+ 5610 5611
= 5612 0
+ 5515 5517
+ 5516 5614
+ 5524 5562
= 5616 5528
v n8
* 20 5618
+ 5619 11
+ 5619 0
+ 8 5621
= 5620 5622
all 5623
spec 37 5516 542
spec 5624 5515 5625
spec 5617 5517 5626
+ 116 5608
+ 5516 5628
+ 297 5611
+ 5524 5630
= 5631 5527
= 5630 0
+ 5515 463
+ 5523 662
= 5635 5562
refl 5634
law 5637
subst 5636 463 5517 5545 5638
+ 297 5562
+ 5523 2656
= 5640 5641
+ 460 11
+ 460 0
+ 8 5644
= 5643 5645
all 5646
spec 37 116 542
spec 5647 5515 5648
spec 5642 101 5649
subst 5633 5634 5614 5639 5650
refl 5629
law 5652
subst 5632 5628 5614 5651 5653
+ 5610 0
+ 5524 2656
= 5655 5656
+ 5619 8
+ 5658 0
= 5659 5620
all 5660
spec 26 5516 542
spec 5661 116 5662
spec 5657 5608 5663
subst 5613 5629 5615 5654 5664
subst 5613 5615 5519 5627 5665
+ 5607 468
+ 5610 5493
= 5668 5655
+ 0 116
= 5493 5670
refl 468
law 5672
subst 5671 467 5515 5576 5673
refl 5667
law 5675
subst 5669 468 5608 5674 5676
+ 0 5493
= 5494 5678
= 5491 5542
refl 466
law 5681
subst 5680 465 5516 5568 5682
refl 469
law 5684
subst 5679 466 5607 5683 5685
subst 5495 5667 5609 5677 5686
subst 5495 5609 5519 5666 5687
subst 5495 5519 5497 5606 5688
subst 5495 5497 382 5514 5689
intro 5690
intro 5691
gen 5692
gen 5693
gen 5694
gen 5695
gen 5696
gen 5697
gen 5698
mp 479 5489 5699
intro 5700
+ 692 8
= 0 5702
= 5702 0
spec 6 0 542
= 5702 16
refl 454
law 5707
subst 5706 453 1 1195 5708
subst 5704 5 0 5705 5709
subst 5703 454 0 5710 5708
subst 340 0 454 5711 542
intro 5712
gen 5713
gen 5714
gen 5715
mp 459 5701 5716
intro 5717
= 9 0
spec 18 0 542
spec 17 54 5720
+ 8 54
= 0 5722
= 5722 0
s 2
s 1171
= 5726 173
refl 5725
law 5728
subst 5727 2 0 1229 5729
addS 0 1
law 5731
subst 5724 5725 173 5730 5732
refl 5399
law 5734
subst 5723 5399 173 5733 5735
subst 5719 5399 196 5721 5736
gen 5737
mp 452 5718 5738
intro 5739
+ 20 101
= 5741 28
refl 5254
law 5743
subst 5742 20 0 542 5744
= 463 5255
refl 443
law 5747
subst 5746 101 8 542 5748
subst 2341 5254 11 5745 5749
intro 5750
intro 5751
gen 5752
gen 5753
gen 5754
gen 5755
mp 450 5740 5756
intro 5757
mp 430 542 542
intro 5759
intro 5760
mp 437 542 5761
intro 5762
dne 5763
spec 91 8 542
mp 429 5764 5765
= 0 575
refl 5
law 5768
subst 5767 5 0 5705 5769
subst 93 5 8 5766 5770
intro 5771
gen 5772
gen 5773
mp 442 5758 5774
intro 5775
imp 245 83
= 318 116
imp 5778 83
all 5779
imp 5780 83
imp 5781 410
imp 5782 83
= 556 297
imp 5784 83
all 5785
imp 5786 83
imp 5787 83
imp 554 5788
imp 5789 83
= 101 20
imp 322 5785
imp 5792 83
imp 5791 83
imp 93 5794
= 296 297
imp 5796 83
all 5797
imp 5798 83
+ 333 101
= 5800 297
imp 5801 83
imp 5799 5802
imp 5803 83
+ 298 0
= 5805 460
imp 5806 83
all 5807
imp 5808 83
* 297 20
+ 5810 116
= 5811 460
imp 5812 83
imp 5809 5813
imp 5814 83
* 297 8
+ 5816 0
= 5817 460
imp 5818 83
imp 5191 5819
imp 5820 83
imp 3478 83
imp 40 5822
imp 5823 83
imp 5821 5824
imp 5815 5825
s 460
+ 5827 0
= 5828 766
imp 5829 83
all 5830
imp 5831 83
* 460 101
+ 5833 297
= 5834 766
imp 5835 83
imp 5832 5836
imp 5837 83
= 10 766
imp 5839 83
all 5840
imp 5841 83
+ 5492 0
= 5843 766
imp 5844 83
imp 5842 5845
imp 5846 83
imp 3484 83
imp 339 5848
imp 5849 83
imp 5847 5850
imp 5838 5851
all 5852
= 318 5618
imp 5854 83
all 5855
imp 5856 83
* 766 116
+ 5858 20
= 5859 5618
imp 5860 83
imp 5857 5861
imp 5862 83
= 10 5618
imp 5864 83
all 5865
imp 5866 83
+ 5490 0
= 5868 5618
imp 5869 83
imp 5867 5870
imp 5871 83
imp 1154 341
imp 5873 83
imp 5872 5874
imp 5863 5875
all 5876
all 5877
v n9
= 318 5879
imp 5880 83
all 5881
imp 5882 83
* 5618 101
+ 5884 20
= 5885 5879
imp 5886 83
imp 5883 5887
imp 5888 83
= 10 5879
imp 5890 83
all 5891
imp 5892 83
* 5618 8
+ 5894 0
= 5895 5879
imp 5896 83
imp 5893 5897
imp 5898 83
imp 5899 343
imp 5889 5900
all 5901
all 5902
all 5903
v n10
= 324 5905
imp 5906 83
imp 322 5907
imp 5908 83
= 334 5905
imp 5910 83
imp 332 5911
imp 5912 83
imp 5913 343
imp 5909 5914
all 5915
all 5916
all 5917
all 5918
spec 350 297 542
spec 5919 116 5920
spec 5904 8 5921
spec 5878 101 5922
spec 5853 0 5923
spec 5826 20 5924
mp 5804 5925 542
mp 5793 5926 542
mp 5791 542 542
intro 5928
intro 5929
mp 5795 5927 5930
intro 5931
dne 5932
intro 5933
mp 322 542 542
mp 5784 5935 542
intro 5936
mp 5793 5934 5937
mp 5791 542 5938
intro 5939
gen 5940
mp 5786 542 5941
intro 5942
dne 5943
intro 5944
mp 5787 542 542
intro 5946
intro 5947
mp 5789 542 5948
intro 5949
dne 5950
mp 5787 5945 5951
intro 5952
mp 554 542 542
intro 5954
intro 5955
mp 5789 542 5956
intro 5957
dne 5958
mp 554 5953 5959
intro 5960
= 8 116
imp 545 5962
imp 550 5790
imp 5964 83
imp 5963 5965
mp 5964 542 542
intro 5967
intro 5968
mp 5966 542 5969
intro 5970
dne 5971
= 1 101
imp 5973 83
= 5 116
imp 5975 83
all 5976
imp 5977 83
imp 1955 83
imp 5979 200
imp 91 5980
spec 190 1 542
spec 5981 101 5982
spec 91 101 542
mp 5978 5983 5984
subst 171 1 101 542 2564
mp 545 542 5986
intro 5987
mp 5974 5985 5988
mp 550 5972 5989
mp 5790 5961 5990
intro 5991
mp 5781 542 542
mp 409 5993 542
intro 5994
mp 5783 5992 5995
mp 40 542 5996
intro 5997
gen 5998
mp 411 542 5999
intro 6000
dne 6001
intro 6002
mp 412 542 542
intro 6004
intro 6005
mp 414 542 6006
intro 6007
dne 6008
mp 412 6003 6009
intro 6010
mp 407 542 542
intro 6012
intro 6013
mp 414 542 6014
intro 6015
dne 6016
mp 407 6011 6017
intro 6018
mp 416 542 542
intro 6020
intro 6021
mp 418 542 6022
intro 6023
dne 6024
= 1 20
imp 6026 83
= 5 101
imp 6028 83
all 6029
imp 6030 83
spec 5981 20 5982
spec 91 20 542
mp 6031 6032 6033
subst 171 1 20 542 2564
mp 245 542 6035
intro 6036
mp 6027 6034 6037
mp 251 6025 6038
mp 415 6019 6039
mp 93 542 6040
intro 6041
mp 353 542 542
intro 6043
intro 6044
mp 365 542 6045
intro 6046
dne 6047
mp 245 6048 542
subst 439 0 101 6049 3219
mp 403 542 542
intro 6051
intro 6052
mp 418 542 6053
intro 6054
dne 6055
mp 245 6056 542
subst 340 101 0 6050 6057
mp 93 542 6058
intro 6059
mp 5777 6042 6060
intro 6061
dne 6062
intro 6063
intro 6064
gen 6065
gen 6066
gen 6067
gen 6068
mp 425 5776 6069
intro 6070
imp 245 171
= 5504 116
imp 6073 83
imp 255 6074
imp 6075 83
imp 6076 83
all 6077
imp 6078 83
imp 251 6079
imp 6080 83
imp 6072 6081
imp 6082 83
imp 6083 83
all 6084
= 231 297
imp 6086 83
imp 230 6087
imp 6088 83
imp 6089 83
all 6090
imp 6091 83
imp 278 6092
imp 6093 83
imp 274 6094
imp 6095 83
imp 6096 83
all 6097
imp 6098 83
spec 286 20 542
spec 6099 8 6100
= 28 116
imp 6102 83
all 6103
imp 6104 83
+ 8 70
= 6106 101
spec 6103 70 542
+ 20 137
= 6109 0
imp 545 246
= 136 297
imp 6112 83
imp 332 6113
imp 6114 83
imp 6115 83
all 6116
imp 6117 83
imp 550 6118
imp 6119 83
imp 6111 6120
imp 6121 83
= 0 116
imp 545 6123
= 566 297
imp 6125 83
all 6126
imp 6127 83
imp 6128 83
imp 255 6129
imp 6130 83
imp 550 6131
imp 6132 83
imp 6124 6133
imp 6134 83
imp 6135 6073
imp 6122 6136
imp 5124 246
+ 5810 0
= 6139 460
imp 6140 83
imp 5191 6141
imp 6142 83
imp 6143 83
all 6144
imp 6145 83
imp 5130 6146
imp 6147 83
imp 6138 6148
imp 6149 83
= 0 297
imp 5124 6151
= 5149 460
imp 6153 83
all 6154
imp 6155 83
imp 6156 83
imp 332 6157
imp 6158 83
imp 5130 6159
imp 6160 83
imp 6152 6161
imp 6162 83
imp 6163 335
imp 6150 6164
all 6165
= 257 766
imp 6167 83
imp 255 6168
imp 6169 83
imp 6170 83
all 6171
imp 6172 83
imp 251 6173
imp 6174 83
imp 247 6175
imp 6176 83
= 0 460
imp 245 6178
= 355 766
imp 6180 83
all 6181
imp 6182 83
imp 6183 83
imp 230 6184
imp 6185 83
imp 251 6186
imp 6187 83
imp 6179 6188
imp 6189 83
= 231 460
imp 6190 6191
imp 6177 6192
all 6193
all 6194
spec 378 101 542
spec 6195 20 6196
spec 6166 0 6197
spec 6137 8 6198
mp 6083 6199 542
mp 419 6200 542
* 0 20
+ 6202 8
+ 137 20
= 0 6204
= 6204 45
* 0 101
= 354 6207
spec 66 20 542
spec 6208 0 6209
refl 382
law 6211
subst 6206 70 6202 6210 6212
subst 6205 382 6203 6213 6212
+ 8 6202
= 28 45
spec 18 8 542
spec 6216 6202 6217
= 6109 28
refl 6106
law 6220
subst 6219 70 6202 6210 6221
subst 6110 6215 6203 6218 6222
subst 6110 6203 382 6214 6223
subst 6110 382 101 6201 6224
mp 6107 6108 6225
intro 6226
mp 6105 542 6227
intro 6228
gen 6229
mp 6085 6101 6230
intro 6231
dne 6232
intro 6233
gen 6234
gen 6235
gen 6236
mp 401 6071 6237
intro 6238
imp 545 245
+ 323 0
= 6241 297
imp 6242 83
imp 332 6243
imp 6244 83
imp 6245 83
all 6246
imp 6247 83
imp 550 6248
imp 6249 83
imp 6240 6250
imp 6251 83
imp 6135 261
imp 6252 6253
imp 550 6254
imp 6163 338
imp 6150 6256
imp 5130 6257
all 6258
imp 6191 83
imp 230 6260
imp 6261 83
imp 6190 6262
imp 6177 6263
imp 251 6264
all 6265
all 6266
spec 372 101 542
spec 6267 20 6268
spec 6259 8 6269
spec 6255 0 6270
mp 251 6271 6038
mp 268 6272 542
mp 366 6273 542
mp 232 542 542
intro 6275
intro 6276
mp 234 6274 6277
intro 6278
dne 6279
mp 232 542 6280
intro 6281
+ 256 8
= 6283 0
= 6283 16
= 256 0
= 256 6202
refl 69
law 6288
subst 6287 20 1 542 6289
subst 6286 703 1 1241 6290
refl 231
law 6292
subst 6285 69 1 6291 6293
subst 6284 5 0 5705 6294
subst 6284 0 101 6049 6295
mp 232 542 6296
intro 6297
mp 5777 6282 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
gen 6305
gen 6306
mp 379 6239 6307
intro 6308
mp 265 542 542
intro 6310
intro 6311
mp 267 542 6312
intro 6313
dne 6314
mp 251 6315 542
= 6283 116
imp 6317 83
imp 554 6318
imp 6319 83
* 297 116
+ 6321 0
= 6322 460
imp 6323 83
imp 5191 6324
imp 6325 83
= 8 20
imp 6327 83
imp 2441 6328
+ 323 8
= 6330 297
imp 6331 83
imp 5134 6332
imp 6333 83
= 318 460
imp 6335 83
all 6336
imp 6337 83
+ 6321 20
= 6339 460
imp 6340 83
imp 6338 6341
imp 6342 83
imp 5821 5874
imp 6343 6344
= 296 766
imp 6346 83
all 6347
imp 6348 83
* 460 297
+ 6350 101
= 6351 766
imp 6352 83
imp 6349 6353
imp 6354 83
imp 2441 83
imp 1713 6356
imp 6357 83
imp 5847 6358
imp 6355 6359
all 6360
* 766 460
+ 6362 20
= 6363 5618
imp 6364 83
imp 5857 6365
imp 6366 83
imp 4359 341
imp 6368 83
imp 5872 6369
imp 6367 6370
all 6371
all 6372
spec 5904 101 5921
spec 6373 8 6374
spec 6361 0 6375
spec 6345 20 6376
mp 6334 6377 542
mp 5793 6378 542
mp 6327 542 542
intro 6380
intro 6381
mp 6329 6379 6382
intro 6383
dne 6384
subst 6326 8 20 6385 542
intro 6386
mp 5793 6387 5937
mp 328 542 6388
intro 6389
gen 6390
mp 5786 542 6391
intro 6392
dne 6393
intro 6394
mp 5787 6395 5951
intro 6396
mp 554 6397 5959
intro 6398
mp 550 5972 542
mp 5790 6399 6400
intro 6401
mp 258 542 542
intro 6403
intro 6404
mp 260 542 6405
intro 6406
dne 6407
mp 258 6402 6408
intro 6409
mp 255 542 542
intro 6411
intro 6412
mp 260 542 6413
intro 6414
dne 6415
mp 255 6410 6416
intro 6417
mp 261 6418 542
mp 6320 542 6419
intro 6420
gen 6421
mp 263 6316 6422
intro 6423
dne 6424
intro 6425
intro 6426
intro 6427
gen 6428
gen 6429
gen 6430
gen 6431
mp 373 6309 6432
intro 6433
= 297 173
imp 6435 83
all 6436
spec 201 116 542
= 196 208
imp 6439 83
all 6440
imp 6441 83
= 196 295
imp 6443 83
all 6444
imp 6445 83
= 296 8
imp 6447 83
all 6448
imp 6449 83
imp 6450 200
imp 6446 6451
spec 4973 148 4974
spec 6452 116 6453
imp 91 206
spec 155 1 542
spec 6455 20 6456
mp 6031 6457 6033
mp 6442 6454 6458
intro 5935
intro 6460
mp 327 542 6461
intro 6462
dne 6463
mp 322 6459 6464
mp 5130 6438 6465
= 116 20
imp 339 83
imp 6467 6468
imp 6469 83
= 296 9
imp 6471 83
all 6472
imp 6473 83
* 173 116
+ 6475 101
= 6476 460
imp 6477 83
imp 6474 6478
imp 6479 83
* 173 20
+ 6481 8
= 6482 460
imp 6483 83
imp 153 6484
imp 6485 83
= 102 297
imp 6487 83
all 6488
imp 6489 83
= 5644 8
imp 6491 83
all 6492
imp 6493 83
= 11 460
imp 6495 83
all 6496
imp 6497 83
imp 6498 3484
imp 6494 6499
spec 194 116 542
spec 6500 20 6501
= 318 148
imp 6503 83
all 6504
imp 6505 83
* 9 101
+ 6507 20
= 6508 766
+ 58 116
= 6510 766
= 11 116
imp 6512 83
all 6513
imp 6514 83
imp 6511 6515
imp 6509 6516
imp 6506 6517
= 296 208
imp 6519 83
all 6520
imp 6521 83
* 148 8
+ 6523 101
= 6524 5618
* 148 0
+ 6526 297
= 6527 5618
imp 6528 184
imp 6525 6529
imp 6522 6530
all 6531
= 5805 295
imp 6533 83
all 6534
imp 6535 83
* 208 8
+ 6537 116
= 6538 5879
+ 213 20
= 6540 5879
imp 6541 184
imp 6539 6542
imp 6536 6543
all 6544
all 6545
= 304 5905
= 307 5905
imp 6548 184
imp 6547 6549
imp 302 6550
all 6551
all 6552
all 6553
v n11
= 304 6555
= 307 6555
imp 6557 184
imp 6556 6558
imp 302 6559
all 6560
all 6561
all 6562
all 6563
spec 316 460 542
spec 6564 0 6565
spec 6554 8 6566
spec 6546 101 6567
spec 6532 20 6568
spec 6518 116 6569
mp 153 6570 542
mp 6483 6571 542
mp 6477 6572 542
mp 2660 6502 6573
= 5805 148
imp 6575 83
all 6576
imp 6577 83
* 9 297
+ 6579 116
= 6580 766
+ 58 20
= 6582 766
imp 6583 6498
imp 6581 6584
imp 6578 6585
= 5828 208
imp 6587 83
all 6588
imp 6589 83
+ 6523 297
= 6591 5618
+ 6526 101
= 6593 5618
imp 6594 184
imp 6592 6595
imp 6590 6596
all 6597
s 766
+ 6599 0
= 6600 295
imp 6601 83
all 6602
imp 6603 83
+ 6537 460
= 6605 5879
imp 6606 6542
imp 6604 6607
all 6608
all 6609
spec 6554 101 6566
spec 6610 8 6611
spec 6598 116 6612
spec 6586 20 6613
mp 6474 6614 542
mp 6477 6615 542
mp 6483 6616 542
mp 6490 6574 6617
mp 6467 542 6618
+ 6475 8
= 6476 6620
= 5670 45
imp 6622 6467
= 5542 16
imp 6624 1713
all 6625
spec 49 101 542
spec 6626 8 6627
spec 6623 6475 6628
= 6580 0
= 766 0
= 6508 6582
refl 116
law 6633
subst 6151 116 20 6618 6634
refl 6482
law 6636
subst 6632 20 116 6635 6637
= 0 6508
subst 6639 6482 460 542 6637
subst 6631 6482 6620 6638 6640
subst 6630 460 6620 6641 542
mp 6621 6629 6642
mp 339 6619 6643
intro 6644
intro 6645
mp 6483 542 542
intro 6647
intro 6648
mp 6485 542 6649
intro 6650
dne 6651
mp 6483 6646 6652
intro 6653
mp 153 542 542
intro 6655
intro 6656
mp 6485 542 6657
intro 6658
dne 6659
mp 153 6654 6660
intro 6661
= 318 8
imp 6663 83
all 6664
imp 6665 83
+ 6207 20
= 6667 766
imp 6668 83
imp 6666 6669
imp 6670 83
subst 6671 297 173 542 542
mp 6486 6662 6672
intro 6673
mp 6477 542 542
intro 6675
intro 6676
mp 6479 542 6677
intro 6678
dne 6679
mp 6477 6674 6680
intro 6681
mp 6474 542 542
intro 6683
intro 6684
mp 6479 542 6685
intro 6686
dne 6687
mp 6474 6682 6688
intro 6689
= 5805 8
imp 6691 83
all 6692
imp 6693 83
+ 5515 116
= 6695 766
imp 6696 83
imp 6694 6697
imp 6698 83
subst 6699 297 173 542 542
mp 6480 6690 6700
mp 6470 542 6701
intro 6702
gen 6703
mp 6437 6466 6704
intro 6705
dne 6706
intro 6707
intro 6708
gen 6709
gen 6710
gen 6711
gen 6712
gen 6713
gen 6714
mp 351 6434 6715
intro 6716
* 298 20
+ 6718 116
s 6719
+ 6720 0
= 6721 6719
imp 6722 83
all 6723
imp 6724 83
spec 161 304 542
* 298 8
+ 6727 101
+ 6728 0
= 6729 6719
imp 6730 83
all 6731
imp 6732 83
= 6721 6728
imp 6734 83
all 6735
imp 6736 83
* 5827 101
+ 6738 297
s 6739
+ 6740 0
* 5827 20
+ 6742 116
= 6741 6743
imp 6744 83
all 6745
imp 6746 83
+ 6743 0
= 6748 8
imp 6749 83
all 6750
imp 6751 83
= 6741 8
imp 6753 83
all 6754
imp 6755 83
imp 6752 6756
imp 6747 6757
* 6599 116
+ 6759 460
s 6760
+ 6761 0
= 6762 20
imp 6763 83
all 6764
imp 6765 83
= 6762 8
imp 6767 83
all 6768
imp 6769 83
imp 97 6770
imp 6766 6771
all 6772
s 304
spec 114 6774 542
spec 6773 307 6775
spec 6758 304 6776
+ 6718 298
+ 6778 0
= 6779 6728
imp 6780 83
all 6781
imp 6782 83
= 6721 6778
imp 6784 83
all 6785
imp 6786 83
+ 6738 5827
= 6741 6788
imp 6789 83
all 6790
imp 6791 83
+ 6788 0
= 6793 8
imp 6794 83
all 6795
imp 6796 83
imp 6797 6756
imp 6792 6798
+ 303 295
spec 6773 6800 6775
spec 6799 307 6801
+ 6718 295
+ 6803 0
= 6804 6778
imp 6805 83
all 6806
imp 6807 83
= 6721 6803
imp 6809 83
all 6810
imp 6811 83
+ 6738 298
= 6741 6813
imp 6814 83
all 6815
imp 6816 83
+ 6813 0
= 6818 8
imp 6819 83
all 6820
imp 6821 83
imp 6822 6756
imp 6817 6823
+ 303 208
spec 6773 6825 6775
spec 6824 6800 6826
= 6774 6825
= 6720 0
imp 6829 6756
spec 99 6774 542
spec 6830 6825 6831
= 0 6803
addS 303 101
law 6834
refl 6825
law 6836
subst 6833 6825 6774 6835 6837
mp 6828 6832 6838
mp 6812 6827 6839
+ 6718 0
= 6841 6718
imp 6842 83
all 6843
imp 6844 83
+ 6738 0
= 6846 6738
imp 6847 83
all 6848
imp 6849 83
+ 6738 8
= 6818 6851
imp 6852 83
all 6853
imp 6854 83
imp 6694 6855
imp 6850 6856
+ 6759 0
= 6858 6759
imp 6859 83
all 6860
imp 6861 83
+ 6759 20
+ 6863 0
+ 6759 8
= 6864 6865
imp 6866 83
all 6867
imp 6868 83
imp 97 6869
imp 6862 6870
all 6871
s 5618
* 6873 297
+ 6874 0
= 6875 101
imp 6876 83
all 6877
imp 6878 83
+ 6874 20
+ 6880 0
= 6881 124
imp 6882 83
all 6883
imp 6884 83
imp 97 6885
imp 6879 6886
all 6887
all 6888
spec 133 303 542
spec 6889 303 6890
spec 6872 208 6891
spec 6857 295 6892
spec 86 303 542
mp 6845 6893 6894
mp 302 6895 542
mp 6808 6840 6896
mp 6787 6802 6897
+ 6727 0
= 6899 6728
imp 6900 83
all 6901
imp 6902 83
= 6779 6727
imp 6904 83
all 6905
imp 6906 83
= 6793 6742
imp 6908 83
all 6909
imp 6910 83
+ 6742 0
= 6912 8
imp 6913 83
all 6914
imp 6915 83
imp 6916 6797
imp 6911 6917
+ 6759 6599
+ 6919 0
= 6920 20
imp 6921 83
all 6922
imp 6923 83
= 6920 8
imp 6925 83
all 6926
imp 6927 83
imp 97 6928
imp 6924 6929
all 6930
spec 114 6800 542
spec 6931 306 6932
spec 6918 307 6933
* 298 148
+ 6935 0
= 6936 6727
imp 6937 83
all 6938
imp 6939 83
= 6779 6935
imp 6941 83
all 6942
imp 6943 83
* 5827 208
= 6793 6945
imp 6946 83
all 6947
imp 6948 83
+ 6945 0
= 6950 8
imp 6951 83
all 6952
imp 6953 83
imp 6954 6797
imp 6949 6955
* 295 9
spec 6931 6957 6932
spec 6956 306 6958
= 6800 6957
= 6778 0
imp 6961 6797
spec 99 6800 542
spec 6962 6957 6963
= 0 6935
mulS 295 8
law 6966
refl 6957
law 6968
subst 6965 6957 6800 6967 6969
mp 6960 6964 6970
mp 6944 6959 6971
= 5805 298
imp 6973 83
all 6974
imp 6975 83
= 5828 5827
imp 6977 83
all 6978
imp 6979 83
* 5827 8
= 6950 6981
imp 6982 83
all 6983
imp 6984 83
imp 6666 6985
imp 6980 6986
= 6600 6599
imp 6988 83
all 6989
imp 6990 83
* 6599 20
+ 6992 0
* 6599 8
= 6993 6994
imp 6995 83
all 6996
imp 6997 83
imp 97 6998
imp 6991 6999
all 7000
+ 6873 0
= 7002 101
imp 7003 83
all 7004
imp 7005 83
* 6873 20
+ 7007 0
= 7008 137
imp 7009 83
all 7010
imp 7011 83
imp 97 7012
imp 7006 7013
all 7014
all 7015
spec 146 295 542
spec 7016 295 7017
spec 7001 9 7018
spec 6987 0 7019
spec 86 295 542
mp 6976 7020 7021
mp 166 7022 542
mp 6940 6972 7023
mp 6907 6934 7024
= 307 307
spec 6901 20 542
refl 307
law 7028
mp 7026 7027 7029
intro 7030
mp 6903 7025 7031
mp 6783 6898 7032
mp 6737 6777 7033
= 307 304
= 6728 0
imp 7036 6752
spec 99 307 542
spec 7037 304 7038
= 0 6719
refl 304
law 7041
subst 7040 304 297 542 7042
subst 7036 297 304 7043 542
mp 7035 7039 7044
mp 6733 7034 7045
mp 6725 6726 7046
intro 7047
mp 166 7048 5481
intro 7049
dne 7050
intro 7051
intro 7052
intro 7053
gen 7054
gen 7055
gen 7056
gen 7057
gen 7058
gen 7059
mp 317 6717 7060
intro 7061
imp 439 83
spec 190 0 542
spec 189 8 7064
imp 110 83
imp 7066 397
spec 186 8 542
spec 7067 0 7068
mp 180 7069 542
mp 184 7065 7070
imp 340 110
spec 99 8 542
spec 7072 0 7073
subst 439 0 8 542 3219
mp 93 7074 7075
mp 97 542 7076
intro 7077
mp 7063 7071 7078
intro 7079
gen 7080
gen 7081
mp 294 7062 7082
intro 7083
= 231 116
imp 7085 83
imp 230 7086
imp 7087 83
imp 7088 83
all 7089
imp 7090 83
imp 7091 83
all 7092
imp 7093 83
imp 200 7094
spec 243 8 542
spec 7095 0 7096
spec 5981 0 5982
spec 91 0 542
mp 91 7098 7099
subst 171 1 0 542 2564
mp 171 542 7101
intro 7102
mp 5979 7100 7103
mp 200 7097 7104
imp 6085 83
imp 545 171
imp 338 83
all 7108
imp 7109 83
imp 550 7110
imp 7111 83
imp 7107 7112
imp 7113 83
imp 7114 83
all 7115
imp 7116 83
spec 7115 8 542
imp 261 6252
imp 338 6150
all 7120
imp 6262 6177
all 7122
all 7123
spec 272 101 542
spec 7124 20 7125
spec 7121 8 7126
spec 7119 0 7127
mp 235 7128 542
mp 268 7118 7129
intro 7130
mp 7117 542 7131
intro 7132
gen 7133
mp 237 542 7134
intro 7135
dne 7136
mp 7106 542 7137
intro 7138
gen 7139
mp 240 7105 7140
intro 7141
dne 7142
mp 285 542 7143
intro 7144
imp 171 2558
* 8 1
+ 7147 0
= 7148 20
imp 7149 83
imp 291 7150
imp 7151 83
imp 7152 83
all 7153
imp 7154 83
imp 200 7155
imp 7156 83
imp 7146 7157
imp 7158 83
spec 283 1 542
intro 2564
mp 7146 542 7161
imp 200 5979
spec 169 1 542
spec 7163 0 7164
mp 200 7165 542
subst 439 0 1 542 3219
mp 1955 7166 7167
intro 7168
dne 7169
intro 7170
mp 7156 7162 7171
intro 7172
mp 7159 7160 7173
intro 7174
mp 285 542 7175
intro 7176
mp 172 7145 7177
intro 7178
dne 7179
gen 7180
gen 7181
mp 287 7084 7182
intro 7183
spec 7163 20 7164
= 196 148
imp 7186 83
all 7187
imp 7188 83
imp 166 200
imp 7189 7190
spec 4973 173 4974
spec 7191 20 7192
spec 6455 0 6456
mp 91 7194 7099
mp 206 7193 7195
mp 230 542 542
intro 7197
intro 7198
mp 234 542 7199
intro 7200
dne 7201
mp 230 7196 7202
mp 251 7185 7203
refl 20
law 7205
subst 352 20 1 542 7206
mp 6026 7204 7207
intro 7208
dne 7209
intro 7210
mp 247 542 7211
spec 262 0 542
mp 235 7213 542
intro 7214
intro 7215
mp 265 7212 7216
intro 7217
intro 7218
gen 7219
gen 7220
gen 7221
gen 7222
mp 273 7184 7223
intro 7224
spec 201 0 542
mp 200 7226 542
imp 6079 83
all 7228
imp 7229 83
imp 6092 83
all 7231
imp 7232 83
subst 380 8 173 542 3211
= 10 148
imp 7235 83
all 7236
imp 7237 83
+ 6526 8
= 7239 116
imp 7240 83
all 7241
imp 7242 83
imp 7243 83
imp 7238 7244
imp 7245 83
imp 7246 83
all 7247
spec 225 0 542
spec 224 20 7249
= 10 295
imp 7251 83
all 7252
imp 7253 83
+ 6537 0
= 7255 297
imp 7256 83
imp 7254 7257
imp 7258 83
imp 7259 83
all 7260
imp 7261 83
imp 7262 83
all 7263
imp 7264 83
= 10 298
imp 7266 83
all 7267
imp 7268 83
+ 303 0
= 7270 460
imp 7271 83
imp 7269 7272
imp 7273 83
imp 7274 83
all 7275
imp 7276 83
imp 7277 83
all 7278
imp 7279 83
spec 7278 0 542
= 149 208
imp 7282 83
all 7283
imp 7284 83
imp 7285 7241
imp 7286 83
spec 7260 8 542
mp 7285 542 542
mp 7240 7289 542
intro 7290
mp 7287 7288 7291
intro 7292
mp 7262 7281 7293
intro 7294
mp 7280 542 7295
intro 7296
gen 7297
mp 7242 542 7298
intro 7299
dne 7300
intro 7301
mp 7243 542 542
intro 7303
intro 7304
mp 7245 542 7305
intro 7306
dne 7307
mp 7243 7302 7308
intro 7309
mp 7238 542 542
intro 7311
intro 7312
mp 7245 542 7313
intro 7314
dne 7315
mp 7238 7310 7316
intro 7317
mp 7246 7318 542
mp 7265 542 7319
intro 7320
gen 7321
mp 7248 7250 7322
intro 7323
dne 7324
subst 7233 173 8 7234 7325
mp 7230 542 7326
intro 7327
gen 7328
mp 176 7227 7329
intro 7330
dne 7331
intro 7332
gen 7333
gen 7334
mp 244 7225 7335
intro 7336
= 214 148
imp 7338 83
all 7339
imp 7340 83
imp 7341 83
imp 212 7342
imp 7343 83
imp 7344 83
all 7345
imp 7346 83
imp 224 7347
all 7348
= 7239 1
imp 7350 83
all 7351
imp 7352 83
imp 7353 83
imp 7238 7354
imp 7355 83
imp 7356 83
all 7357
imp 7358 83
ind 224
+ 58 1
= 7361 1
imp 7362 83
all 7363
imp 7364 83
imp 7365 83
imp 206 7366
imp 7367 83
spec 7357 1 542
spec 206 0 542
mp 206 542 7370
* 173 1
+ 7372 1
= 7373 1
spec 7363 1 542
* 9 1
+ 7376 1
= 7377 0
mul0 173
law 7379
add0 7372
law 7381
subst 7378 7372 1 7380 7382
mp 7374 7375 7383
intro 7384
mp 7365 7371 7385
intro 7386
mp 7368 7369 7387
intro 7388
mp 7359 7360 7389
+ 306 8
= 7391 208
imp 7392 83
all 7393
imp 7394 83
imp 7395 83
imp 7254 7396
imp 7397 83
imp 7398 83
all 7399
imp 7400 83
mp 218 542 542
intro 7402
intro 7403
mp 220 542 7404
intro 7405
dne 7406
* 298 0
+ 7408 8
= 7409 295
imp 7410 83
all 7411
imp 7412 83
imp 7413 83
imp 7269 7414
imp 7415 83
imp 7416 83
all 7417
imp 7418 83
= 9 208
imp 7420 83
s 148
+ 7422 0
= 7423 295
imp 7424 83
all 7425
imp 7426 83
+ 306 148
= 7428 208
imp 7429 83
all 7430
imp 7431 83
imp 7432 83
imp 7427 7433
imp 7434 83
spec 7417 9 542
= 149 295
imp 7437 83
all 7438
imp 7439 83
= 148 0
imp 7441 83
s 208
+ 7443 0
= 7444 8
imp 7445 83
all 7446
imp 7447 83
imp 7442 7448
imp 6666 7449
spec 190 9 542
spec 7450 208 7451
mp 7440 7452 542
mp 7421 7453 542
mp 7427 542 7454
+ 213 9
= 7456 148
spec 7430 0 542
+ 303 148
= 7459 0
s 214
+ 303 20
s 7462
= 7463 173
refl 7461
law 7465
subst 7464 214 20 542 7466
addS 213 8
law 7468
subst 7460 7461 148 7467 7469
mp 7457 7458 7470
intro 7471
mp 7432 7455 7472
intro 7473
mp 7435 7436 7474
intro 7475
mp 7419 542 7476
intro 7477
+ 306 1
= 7479 208
imp 7480 83
all 7481
imp 7482 83
imp 7483 83
imp 6446 7484
imp 7485 83
spec 7417 1 542
spec 206 101 542
mp 6446 542 7488
* 208 173
+ 7490 1
= 7491 148
spec 7481 173 542
+ 6957 1
= 7494 0
+ 213 208
= 6800 0
+ 64 0
+ 64 148
= 7498 7499
= 0 295
= 0 148
refl 9
law 7503
subst 7502 9 208 542 7504
refl 208
law 7506
subst 7501 208 9 7505 7507
+ 58 9
refl 7509
law 7510
subst 7500 9 208 7508 7511
subst 7497 7456 148 7470 7512
mulS 208 0
law 7514
add0 7490
law 7516
subst 7495 7490 7496 7515 7517
subst 7495 7496 148 7513 7518
mp 7492 7493 7519
intro 7520
mp 7483 7489 7521
intro 7522
mp 7486 7487 7523
intro 7524
mp 7419 542 7525
intro 7526
mp 7421 7478 7527
intro 7528
dne 7529
mp 7419 542 7530
intro 7531
gen 7532
mp 217 7407 7533
intro 7534
dne 7535
intro 7536
mp 212 542 542
intro 7538
intro 7539
mp 220 542 7540
intro 7541
dne 7542
mp 212 7537 7543
mp 7401 542 7544
intro 7545
gen 7546
mp 223 542 7547
intro 7548
dne 7549
intro 7550
gen 7551
mp 7349 7390 7552
gen 7553
mp 226 7337 7554
intro 7555
gen 7195
mp 207 7556 7557
intro 7558
spec 178 0 542
mp 172 7560 7169
intro 7561
gen 7562
mp 202 7559 7563
intro 7564
= 149 20
imp 7566 83
all 7567
imp 7568 83
spec 161 8 542
= 318 20
imp 7571 83
all 7572
imp 7573 83
imp 97 6666
imp 7574 7575
= 296 20
imp 7577 83
all 7578
imp 7579 83
imp 97 6450
imp 7580 7581
all 7582
spec 114 9 542
spec 7583 0 7584
spec 7576 8 7585
imp 341 6666
imp 110 7587
spec 190 8 542
spec 7588 0 7589
mp 97 7590 542
mp 167 7591 542
mp 166 7586 7592
mp 184 7593 542
mp 7569 7570 7594
intro 7595
dne 7596
intro 7597
intro 7598
gen 7599
gen 7600
mp 195 7565 7601
intro 7602
mp 172 7560 542
= 296 101
imp 7605 83
all 7606
imp 7607 83
spec 7606 0 542
+ 295 8
= 7610 0
= 0 122
refl 124
law 7613
subst 7612 124 20 542 7614
subst 352 20 124 7615 7206
= 7610 117
+ 54 5255
+ 101 173
+ 116 9
= 0 7620
= 7620 0
+ 101 196
+ 116 2638
= 7624 0
+ 54 102
+ 54 3187
= 7627 196
= 117 5670
spec 18 101 542
spec 7629 0 7630
refl 7626
law 7632
subst 7628 102 5255 7631 7633
+ 116 196
+ 54 117
= 7635 7636
+ 297 11
+ 8 2656
= 7638 7639
all 7640
spec 37 101 542
spec 7641 54 7642
spec 7637 0 7643
subst 7625 7626 7618 7634 7644
= 7620 117
refl 7619
law 7647
subst 7646 173 196 5737 7648
subst 7622 7623 7618 7645 7649
subst 7621 7619 7618 7650 7648
+ 1443 0
+ 5037 8
= 7653 0
+ 5037 0
= 7655 7636
+ 2638 0
+ 54 11
= 7657 7658
all 7659
spec 26 54 542
spec 7660 101 7661
spec 7656 0 7662
subst 7654 7626 7618 7634 7663
= 7610 16
= 295 0
spec 7629 54 7630
= 0 525
s 3617
+ 116 1
s 7670
= 7671 173
refl 7669
law 7673
subst 7672 3617 101 3619 7674
addS 101 1
law 7676
subst 1481 7669 208 7675 7677
refl 508
law 7679
subst 7668 508 208 7678 7680
subst 7666 508 1443 7667 7681
refl 318
law 7683
subst 7665 208 1443 7682 7684
subst 7611 7652 7618 7664 7685
subst 7611 7618 7619 7651 7686
subst 7617 173 8 7234 7687
subst 7611 124 20 7616 7688
mp 7571 7609 7689
intro 7690
mp 7608 542 7691
intro 7692
gen 7693
mp 176 7604 7694
intro 7695
dne 7696
mp 7574 542 7697
intro 7698
= 101 102
= 0 3617
refl 1735
law 7702
subst 7701 1735 20 1737 7703
subst 7700 1 0 7167 7704
subst 2441 28 8 542 7705
mp 40 542 7706
intro 7707
dne 7708
mp 7574 542 7709
intro 7710
mp 172 7699 7711
intro 7712
dne 7713
mp 7574 542 7714
intro 7715
gen 7716
mp 96 542 7717
intro 7718
dne 7719
intro 7720
intro 7721
gen 7722
gen 7723
mp 191 7603 7724
intro 7725
= 11 148
imp 7727 83
all 7728
imp 7729 83
imp 480 7730
all 7731
imp 186 7732
all 7733
imp 91 83
imp 7735 4945
all 7736
ind 186
mp 91 542 7099
intro 7739
dne 7740
intro 7741
gen 7742
mp 7737 7738 7743
= 28 208
imp 7745 83
all 7746
imp 7747 83
= 11 295
imp 7749 83
all 7750
imp 7751 83
spec 155 0 542
spec 154 20 7753
= 117 8
imp 7755 83
all 7756
imp 7757 83
imp 7758 83
imp 7759 6515
spec 7760 0 542
imp 7758 6474
spec 155 20 542
spec 7762 0 7763
mp 110 7764 542
subst 6450 173 8 7234 7765
mp 7574 542 7766
intro 7767
mp 7066 7761 7768
mp 397 7754 7769
subst 7752 173 8 7234 7770
mp 7748 542 7771
intro 7772
gen 7773
mp 176 7604 7774
intro 7775
dne 7776
mp 7730 542 7777
intro 7778
= 11 208
imp 7780 83
all 7781
imp 7782 83
spec 91 9 542
subst 7783 1 0 7167 7784
mp 7730 542 7785
intro 7786
mp 172 7779 7787
intro 7788
dne 7789
intro 7790
gen 7791
intro 7792
gen 7793
mp 7734 7744 7794
mp 187 7726 7795
intro 7796
= 173 1
imp 7798 83
= 9 173
imp 7800 83
all 7801
imp 7802 83
imp 7799 7803
imp 178 7804
all 7805
imp 2558 83
= 1 173
imp 7808 83
all 7809
imp 7810 83
imp 7807 7811
ind 178
mp 2558 542 2564
intro 7814
dne 7815
intro 7816
mp 7812 7813 7817
= 173 173
spec 7801 0 542
refl 173
law 7821
mp 7819 7820 7822
intro 7823
intro 7824
intro 7825
gen 7826
mp 7806 7818 7827
mp 179 7797 7828
intro 7829
mp 166 7586 542
spec 99 0 542
spec 98 8 7832
subst 380 8 0 542 3211
mp 439 7833 7834
mp 184 7831 7835
mp 7569 7570 7836
intro 7837
intro 7838
gen 7839
gen 7840
mp 170 7830 7841
intro 7842
nz 0
law 7844
+ 8 173
= 7846 1171
+ 0 9
= 7848 2
= 9 1
imp 7849 7850
+ 0 148
= 7852 16
= 148 8
imp 7853 7854
all 7855
spec 49 173 542
spec 7856 1 7857
spec 7851 8 7858
+ 20 9
= 7860 0
+ 148 8
= 7862 0
= 0 1735
refl 1171
law 7865
subst 7864 1171 8 1173 7866
subst 7863 8 1171 7867 542
+ 54 16
= 0 7862
+ 1487 8
= 7871 0
= 629 196
spec 6216 0 6217
refl 7658
law 7875
subst 7873 11 16 7874 7876
+ 54 28
= 3186 7878
spec 7660 8 7661
spec 7879 0 7880
subst 7872 7658 7869 7877 7881
= 7862 16
spec 6216 54 6217
= 0 513
= 513 0
s 1735
= 7887 173
refl 5726
law 7889
subst 7888 1171 8 1173 7890
addS 8 1
law 7892
subst 7886 5726 9 7891 7893
refl 5722
law 7895
subst 7885 5722 9 7894 7896
subst 7441 5722 2638 7884 7897
refl 10
law 7899
subst 7883 9 2638 7898 7900
subst 7863 7657 7869 7882 7901
subst 7870 10 7869 7902 7900
+ 8 196
+ 20 2638
= 7905 0
+ 20 196
= 7907 7878
+ 101 11
+ 8 102
= 7909 7910
all 7911
spec 37 8 542
spec 7912 54 7913
spec 7908 0 7914
subst 7906 7658 7869 7877 7915
= 7860 28
refl 7846
law 7918
subst 7917 173 196 5737 7919
subst 7861 7904 7869 7916 7920
subst 7861 7869 10 7903 7921
subst 7861 10 1171 7868 7922
mp 7847 7859 7923
mp 7798 7845 7924
mp 83 542 7925
intro 7926
gen 7927
mp 159 542 7928
intro 7929
dne 7930
intro 7931
gen 7932
mp 162 7843 7933
intro 7934
spec 6504 0 542
+ 208 8
= 7937 173
= 0 124
refl 28
law 7940
subst 7939 28 8 542 7941
subst 380 8 28 7942 3211
= 7937 0
+ 54 45
s 28
s 124
= 0 7947
= 7947 0
+ 45 54
+ 8 101
+ 7951 54
= 7952 0
+ 0 1487
= 7904 7658
spec 37 0 542
spec 36 54 7956
spec 7955 20 7957
+ 0 513
+ 8 508
= 7960 11
spec 5256 54 5257
refl 7959
law 7963
subst 7961 513 1487 7962 7964
+ 7951 0
= 7966 7910
spec 26 0 542
spec 25 20 7968
spec 7967 54 7969
subst 7953 7959 7954 7965 7970
subst 7953 7954 7945 7958 7971
s 45
= 0 7952
+ 45 1
s 7975
+ 7951 1
s 7977
= 7978 173
add0 45
law 7980
refl 7976
law 7982
subst 7979 7975 45 7981 7983
addS 45 1
law 7985
subst 7953 7976 7973 7984 7986
refl 7950
law 7988
subst 7974 7950 7973 7987 7989
= 7947 173
spec 5256 0 5257
refl 7946
law 7993
subst 7991 28 45 7992 7994
subst 7949 7973 7950 7990 7995
subst 7949 7950 7945 7972 7996
subst 7948 7946 7945 7997 7994
+ 1443 8
= 7999 0
+ 54 124
= 8001 196
refl 7878
law 8003
subst 8002 28 45 7992 8004
= 7652 7626
spec 7660 20 7661
spec 8006 0 8007
subst 8000 7878 7945 8005 8008
= 7937 16
= 208 0
= 7669 173
refl 7887
law 8013
subst 8012 1735 20 1737 8014
addS 20 1
law 8016
subst 1475 7887 148 8015 8017
subst 540 513 148 8018 4981
subst 8011 513 1487 7962 8019
refl 149
law 8021
subst 8010 148 1487 8020 8022
subst 7944 3186 7945 8009 8023
subst 7944 7945 7946 7998 8024
subst 7938 28 8 7943 8025
mp 150 7936 8026
intro 8027
mp 6506 542 8028
intro 8029
gen 8030
mp 96 542 8031
intro 8032
dne 8033
intro 8034
gen 8035
gen 8036
mp 156 7935 8037
intro 8038
* 297 101
+ 8040 0
= 8041 135
imp 8042 83
all 8043
imp 8044 83
* 460 116
+ 8046 0
= 8047 8040
imp 8048 83
all 8049
imp 8050 83
* 8 101
+ 8052 555
+ 8040 8053
= 8054 135
spec 8049 8053 542
* 20 116
+ 8057 64
+ 8046 8058
= 8059 6207
= 0 4360
refl 4447
law 8062
subst 8061 4447 116 542 8063
subst 6151 116 4447 8064 6634
* 4360 8
+ 8057 8066
+ 8046 8067
* 4360 0
= 8068 8069
= 0 3187
refl 102
law 8072
subst 8071 102 20 542 8073
subst 352 20 102 8074 7206
= 8068 0
* 101 297
+ 8052 8077
+ 5515 8078
+ 64 8079
* 4447 102
* 4360 3187
= 0 8082
= 8082 0
+ 8 297
* 8085 5255
+ 20 460
+ 8 116
* 8087 8088
= 8089 0
+ 64 8052
+ 5515 8077
+ 8091 8092
* 8 20
+ 8094 8057
* 116 460
+ 5523 8096
+ 8095 8097
= 8098 0
+ 8052 8092
+ 64 8100
+ 8057 8097
+ 8094 8102
+ 8094 0
= 8103 8104
+ 8057 5562
+ 8057 0
+ 5523 8107
= 8106 8108
+ 8077 11
+ 8077 0
+ 8 8111
= 8110 8112
all 8113
spec 37 8052 542
spec 8114 5515 8115
spec 8109 8077 8116
refl 8101
law 8118
subst 8105 8100 8079 8117 8119
+ 8095 0
+ 8094 8107
= 8121 8122
* 20 101
+ 8124 8
+ 8125 0
+ 8124 11
= 8126 8127
all 8128
spec 26 64 542
spec 8129 8052 8130
spec 8123 8092 8131
subst 8099 8101 8080 8120 8132
* 8 5255
* 297 5255
+ 8134 8135
* 20 8088
* 460 8088
+ 8137 8138
= 8139 0
+ 8091 8135
+ 8095 8138
= 8142 8121
= 8138 0
+ 467 8040
+ 5492 8046
= 8146 0
+ 5515 8040
+ 5523 8046
= 8149 5562
spec 5574 101 5575
refl 8148
law 8152
subst 8150 8040 8077 8151 8153
+ 0 8046
= 8146 8155
refl 8145
law 8157
subst 8156 467 5515 5576 8158
subst 8147 8148 8092 8154 8159
* 460 11
+ 5492 465
= 8161 8162
* 766 11
+ 5490 5564
= 8164 8165
all 8166
spec 74 297 542
spec 8167 0 8168
spec 8163 101 8169
subst 8144 8145 8092 8160 8170
refl 8141
law 8172
subst 8143 8135 8092 8171 8173
+ 0 8138
= 8139 8175
= 8137 0
+ 59 8052
+ 69 8057
+ 0 8057
= 8179 8180
= 70 6202
spec 66 8 542
spec 8182 0 8183
refl 8178
law 8185
subst 8181 59 64 8184 8186
* 101 11
+ 137 354
= 8188 8189
all 8190
spec 74 8 542
spec 8191 0 8192
spec 72 101 8193
subst 8177 8178 8091 8187 8194
refl 8136
law 8196
subst 8176 8134 8091 8195 8197
subst 8140 8141 8093 8174 8198
* 8087 0
+ 70 465
= 8200 8201
* 124 0
+ 354 59
= 8203 8204
all 8205
spec 80 8 542
spec 8206 297 8207
spec 8202 5255 8208
subst 8090 8136 8093 8199 8209
subst 8090 8093 8080 8133 8210
* 8085 102
* 8087 3187
= 8213 8200
refl 8212
law 8215
subst 8214 102 5255 7631 8216
* 0 3187
= 8082 8218
+ 0 460
= 5644 8220
spec 18 297 542
spec 8221 8 8222
refl 8081
law 8224
subst 8219 4447 8085 8223 8225
subst 8084 8212 8086 8217 8226
subst 8084 8086 8080 8211 8227
subst 8083 8081 8080 8228 8225
+ 5515 8052
+ 64 8230
+ 8077 8231
+ 5523 8057
+ 8094 8233
+ 8096 8234
= 8235 0
+ 8077 8230
+ 64 8237
+ 8096 8233
+ 8094 8239
= 8240 8104
= 8239 0
+ 8077 8052
+ 5515 8243
+ 8096 8057
+ 5523 8245
= 8246 5562
+ 8096 0
+ 0 8096
= 8248 8249
spec 18 8077 542
spec 8250 8052 8251
refl 8244
law 8253
subst 8247 8243 8078 8252 8254
+ 8096 5562
+ 5523 8248
= 8256 8257
* 297 766
+ 8259 11
+ 8259 0
+ 8 8261
= 8260 8262
all 8263
spec 37 8077 542
spec 8264 5515 8265
spec 8258 8052 8266
subst 8242 8244 8079 8255 8267
refl 8238
law 8269
subst 8241 8237 8079 8268 8270
+ 8096 8104
+ 8094 8248
= 8272 8273
spec 8264 64 8265
spec 8274 8230 8275
subst 8236 8238 8080 8271 8276
* 4447 0
+ 8052 8278
+ 8077 8279
+ 8096 8067
= 8281 8248
= 8067 0
+ 64 5515
+ 8052 8284
+ 8094 5523
+ 8057 8286
= 8287 0
+ 8052 5515
+ 64 8289
+ 8057 5523
+ 8094 8291
= 8292 8104
= 8107 8180
spec 18 8052 542
spec 8294 5515 8295
refl 8290
law 8297
subst 8293 8289 8230 8296 8298
+ 8057 8104
= 8300 8122
spec 8114 64 8115
spec 8301 5515 8302
subst 8288 8290 8231 8299 8303
= 8067 8107
= 8066 0
* 8085 0
* 8087 8
= 8308 0
+ 59 467
+ 69 5492
= 8311 0
+ 64 467
+ 8094 5492
= 8314 8104
refl 8313
law 8316
subst 8315 467 5515 5576 8317
+ 0 5492
= 8311 8319
refl 8310
law 8321
subst 8320 59 64 8184 8322
subst 8312 8313 8284 8318 8323
spec 8202 0 8208
subst 8309 8310 8284 8324 8325
= 8066 64
refl 8278
law 8328
subst 8327 4447 8085 8223 8329
subst 8306 8307 8284 8326 8330
refl 8279
law 8332
subst 8305 8278 8284 8331 8333
subst 8283 8285 8231 8304 8334
refl 8280
law 8336
subst 8282 8279 8231 8335 8337
+ 0 8067
= 8068 8339
+ 8040 8279
refl 8341
law 8342
subst 8340 8040 8077 8151 8343
subst 8076 8280 8232 8338 8344
subst 8076 8232 8080 8277 8345
subst 8076 8080 8081 8229 8346
subst 8070 102 20 8075 8347
subst 8060 4447 116 8065 8348
mp 8055 8056 8349
intro 8350
mp 8051 542 8351
intro 8352
gen 8353
mp 105 542 8354
intro 8355
dne 8356
mp 8045 542 8357
intro 8358
gen 8359
mp 120 542 8360
intro 8361
dne 8362
intro 8363
intro 8364
gen 8365
gen 8366
gen 8367
gen 8368
mp 147 8039 8369
intro 8370
+ 297 101
+ 8372 0
= 8373 122
imp 8374 83
all 8375
imp 8376 83
+ 460 116
+ 8378 0
= 8379 8372
imp 8380 83
all 8381
imp 8382 83
+ 8372 11
= 8384 122
spec 8381 11 542
+ 8378 21
= 8387 5255
+ 4360 0
= 8387 8389
= 8387 0
+ 101 297
+ 8 8392
+ 0 8393
+ 4447 102
+ 4360 3187
= 0 8396
= 8396 0
+ 8085 5255
+ 8087 8088
= 8400 0
+ 0 8392
+ 8 8402
spec 7912 0 7913
spec 35 8392 8404
+ 297 5255
+ 8 8406
+ 460 8088
+ 20 8408
= 8409 28
= 8408 0
+ 0 8372
+ 8 8378
= 8413 11
spec 8221 101 8222
refl 8412
law 8416
subst 8414 8372 8392 8415 8417
+ 766 11
+ 8 5594
= 8419 8420
all 8421
spec 37 297 542
spec 8422 0 8423
spec 5646 101 8424
subst 8411 8412 8402 8418 8425
refl 8407
law 8427
subst 8410 8406 8402 8426 8428
+ 8087 0
+ 20 5644
= 8430 8431
+ 124 0
= 8433 7909
all 8434
spec 26 8 542
spec 8435 297 8436
spec 8432 5255 8437
subst 8401 8407 8403 8429 8438
subst 8401 8403 8394 8405 8439
+ 8085 102
+ 8087 3187
= 8442 8430
refl 8441
law 8444
subst 8443 102 5255 7631 8445
+ 0 3187
= 8396 8447
refl 8395
law 8449
subst 8448 4447 8085 8223 8450
subst 8398 8441 8399 8446 8451
subst 8398 8399 8394 8440 8452
subst 8397 8395 8394 8453 8450
+ 8392 16
+ 116 460
+ 8456 5254
= 8457 0
+ 0 8085
+ 101 8459
+ 8 8087
+ 116 8461
= 8462 0
+ 101 8085
+ 0 8464
+ 116 8087
+ 8 8466
= 8467 11
+ 116 28
+ 20 117
= 8469 8470
spec 7641 8 7642
spec 8471 297 8472
refl 8465
law 8474
subst 8468 8464 8393 8473 8475
+ 116 11
+ 8 117
= 8477 8478
spec 7641 0 7642
spec 8479 8085 8480
subst 8463 8465 8394 8476 8481
+ 297 16
+ 101 8483
+ 460 5254
+ 116 8485
= 8486 117
= 8485 0
+ 0 4447
+ 8 4360
= 8490 11
refl 8489
law 8492
subst 8491 4447 8085 8223 8493
spec 5646 8 8424
subst 8488 8489 8459 8494 8495
refl 8484
law 8497
subst 8487 8483 8459 8496 8498
+ 8456 0
+ 116 5644
= 8500 8501
+ 4447 0
= 8503 7638
all 8504
spec 26 101 542
spec 8505 297 8506
spec 8502 16 8507
subst 8458 8484 8460 8499 8508
subst 8458 8460 8394 8482 8509
+ 8392 11
+ 8456 21
= 8512 8500
refl 8511
law 8514
subst 8513 11 16 7874 8515
+ 0 21
= 8387 8517
refl 8384
law 8519
subst 8518 8372 8392 8415 8520
subst 8391 8511 8455 8516 8521
subst 8391 8455 8394 8510 8522
subst 8391 8394 8395 8454 8523
subst 8390 102 20 8075 8524
subst 8388 4447 116 8065 8525
mp 8385 8386 8526
intro 8527
mp 8383 542 8528
intro 8529
gen 8530
mp 105 542 8531
intro 8532
dne 8533
mp 8377 542 8534
intro 8535
gen 8536
mp 120 542 8537
intro 8538
dne 8539
intro 8540
intro 8541
gen 8542
gen 8543
gen 8544
gen 8545
mp 134 8371 8546
intro 8547
= 117 20
imp 8549 83
all 8550
imp 8551 83
= 8477 20
spec 2658 11 542
+ 297 21
= 8555 0
= 8555 16
= 0 1714
refl 3187
law 8559
subst 8558 3187 101 542 8560
refl 101
law 8562
subst 6123 101 3187 8561 8563
+ 0 8088
+ 3187 0
+ 1714 8
= 0 8567
= 8567 0
+ 8088 0
+ 20 297
+ 8571 8
= 8572 0
+ 8 5670
spec 35 116 8404
+ 20 4447
= 8576 28
spec 5543 0 5544
refl 8478
law 8579
subst 8577 117 5670 8578 8580
+ 8571 0
+ 20 2656
= 8582 8583
spec 8435 116 8436
spec 8584 0 8585
subst 8573 8478 8574 8581 8586
subst 8573 8574 8565 8575 8587
= 8567 16
spec 5543 8 5544
refl 8566
law 8591
subst 8589 3187 8088 8590 8592
subst 8569 8570 8565 8588 8593
subst 8568 8566 8565 8594 8592
+ 116 16
+ 297 5254
= 8597 0
+ 8 1714
= 8599 11
refl 8447
law 8601
subst 8600 3187 8088 8590 8602
spec 5647 0 5648
spec 7640 8 8604
subst 8598 8447 8565 8603 8605
= 8555 2656
refl 8477
law 8608
subst 8607 11 16 7874 8609
subst 8556 8596 8565 8606 8610
subst 8556 8565 8566 8595 8611
subst 8557 3187 101 8564 8612
subst 8556 102 20 8075 8613
mp 8553 8554 8614
intro 8615
mp 2660 542 8616
intro 8617
gen 8618
mp 105 542 8619
intro 8620
dne 8621
mp 8552 542 8622
intro 8623
gen 8624
mp 105 542 8625
intro 8626
dne 8627
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
mp 115 8548 8633
intro 8634
= 1171 0
spec 95 1 542
= 1735 0
subst 8638 8 0 542 1173
mp 8636 8637 8639
intro 8640
intro 8641
gen 8642
gen 8643
mp 100 8635 8644
intro 8645
spec 89 0 542
mp 6 8647 5705
intro 8648
gen 8649
mp 92 8646 8650
intro 8651
spec 84 1 542
mp 3 8653 1229
intro 8654
gen 8655
mp 87 8652 8656
intro 8657
* 443 8
= 8659 0
* 0 21
* 8 443
= 8662 0
+ 6202 64
+ 8052 8094
= 8665 0
+ 70 64
+ 137 8094
= 8668 5504
spec 66 0 542
spec 65 8 8670
refl 8667
law 8672
subst 8669 64 59 8671 8673
+ 0 8094
= 8665 8675
spec 65 20 8670
refl 8664
law 8678
subst 8676 6202 70 8677 8679
subst 8666 8667 77 8674 8680
* 8 102
+ 8052 59
= 8682 8683
spec 74 0 542
spec 73 20 8685
spec 8684 8 8686
subst 8663 8664 77 8681 8687
* 443 0
* 0 443
= 8689 8690
spec 66 21 542
spec 8691 0 8692
subst 8660 8661 77 8688 8693
gen 8694
gen 8695
gen 8696
mp 81 8658 8697
intro 8698
* 20 7846
* 20 173
+ 69 8701
= 8700 8702
imp 72 8703
all 8704
* 8 2
+ 59 7147
= 8706 8707
ind 72
* 20 1171
= 8710 0
= 69 0
+ 59 1
+ 69 1
= 8714 231
* 20 1
= 0 8716
mul0 8
law 8718
refl 7147
law 8720
subst 8717 7147 1 8719 8721
refl 8713
law 8723
subst 8715 1 7147 8722 8724
= 0 8714
add0 59
law 8727
subst 8726 8713 59 8728 8724
subst 8712 8713 8707 8725 8729
= 8710 70
refl 8706
law 8732
subst 8731 2 0 1229 8733
subst 8711 59 8707 8730 8734
mp 8708 8709 8735
* 101 7860
= 8737 0
* 20 12
s 21
* 101 8740
= 8741 0
+ 68 20
* 101 21
+ 8744 101
= 8745 0
+ 71 20
+ 256 137
+ 8748 101
= 8749 0
+ 70 20
+ 69 8751
+ 137 101
+ 256 8753
= 8754 257
* 101 9
= 0 8756
mulS 20 0
law 8758
refl 8701
law 8760
subst 8757 8701 8751 8759 8761
refl 8752
law 8763
subst 8755 8751 8701 8762 8764
+ 8748 0
+ 256 5504
= 8766 8767
+ 6330 0
+ 323 11
= 8769 8770
all 8771
spec 26 69 542
spec 8772 70 8773
spec 8768 20 8774
subst 8750 8752 8702 8765 8775
= 8745 5255
refl 8743
law 8778
subst 8777 68 71 542 8779
subst 8746 8747 8702 8776 8780
mulS 20 11
law 8782
subst 8742 8743 8702 8781 8783
= 8737 354
addS 8 0
law 8786
refl 8700
law 8788
subst 8785 7846 12 8787 8789
subst 8738 8739 8702 8784 8790
intro 8791
gen 8792
mp 8705 8736 8793
gen 8794
gen 8795
mp 75 8699 8796
intro 8797
* 8 173
* 173 8
= 8799 8800
imp 65 8801
all 8802
* 0 1
= 8804 51
ind 65
= 7147 0
= 0 703
refl 51
law 8809
subst 8808 51 1 1217 8810
mul0 0
law 8812
subst 8807 1 51 8811 8813
mp 8805 8806 8814
* 20 9
= 8816 0
+ 59 8
+ 69 20
= 8819 0
+ 64 8
* 9 20
= 0 8822
spec 62 0 542
spec 61 8 8824
refl 8800
law 8826
subst 8823 8800 8821 8825 8827
= 8819 45
refl 8818
law 8830
subst 8829 59 64 542 8831
subst 8820 8821 8800 8828 8832
mulS 8 0
law 8834
subst 8817 8818 8800 8833 8835
intro 8836
gen 8837
mp 8803 8815 8838
gen 8839
mp 67 8798 8840
intro 8841
* 9 173
+ 8799 173
= 8843 8844
imp 61 8845
all 8846
+ 8804 1
= 7372 8848
ind 61
= 7376 0
+ 7147 1
= 0 8852
add0 8804
law 8854
refl 8848
law 8856
subst 8853 8848 8804 8855 8857
= 0 7147
refl 8804
law 8860
subst 8859 8804 1 8813 8861
subst 1955 8804 8848 8858 8862
subst 8851 1 8848 8863 7380
mp 8849 8850 8864
* 148 9
= 8866 0
+ 6523 148
= 8868 0
+ 60 9
+ 69 8
+ 8871 148
= 8872 0
+ 60 8
s 8874
+ 8871 20
s 8876
= 8877 0
+ 8818 0
s 8879
+ 8819 8
s 8881
= 8882 0
+ 8818 173
+ 8819 9
= 8885 7848
= 0 8816
refl 8799
law 8888
subst 8887 8799 8818 8835 8889
refl 8884
law 8891
subst 8886 8818 8799 8890 8892
= 0 8885
addS 8818 0
law 8895
subst 8894 8884 8880 8896 8892
subst 8883 8884 8844 8893 8897
= 8877 173
+ 8871 0
+ 231 8
= 8900 8901
+ 6283 0
+ 257 8
= 8903 8904
all 8905
spec 32 59 542
spec 8906 0 8907
spec 8902 8 8908
refl 8875
law 8910
subst 8899 8874 8879 8909 8911
subst 8878 8880 8844 8898 8912
addS 60 8
law 8914
subst 8873 8875 8844 8913 8915
= 8868 7852
subst 8917 58 60 542 7511
subst 8869 8870 8844 8916 8918
mulS 9 0
law 8920
subst 8867 7509 8844 8919 8921
intro 8922
gen 8923
mp 8847 8865 8924
gen 8925
mp 63 8842 8926
intro 8927
* 54 173
= 8929 173
imp 56 8930
all 8931
* 54 1
= 8933 1
ind 56
mul0 54
law 8936
mp 8934 8935 8937
* 54 9
= 8939 0
+ 690 54
= 8941 0
s 3442
+ 690 1
s 8944
= 8945 0
s 55
s 690
= 8948 173
refl 8947
law 8950
subst 8949 55 0 542 8951
= 8945 173
add0 55
law 8954
refl 8943
law 8956
subst 8953 3442 55 8955 8957
subst 8946 8947 173 8952 8958
addS 55 1
law 8960
subst 8942 8943 173 8959 8961
mulS 54 0
law 8963
subst 8940 3961 173 8962 8964
intro 8965
gen 8966
mp 8932 8938 8967
mp 57 8928 8968
intro 8969
* 1 173
= 8971 1
imp 52 8972
all 8973
* 1 1
= 8975 1
ind 52
mul0 1
law 8978
mp 8976 8977 8979
* 1 9
= 8981 0
+ 703 1
= 8983 0
add0 51
law 8985
subst 8984 51 1 542 8986
mulS 1 0
law 8988
subst 8982 933 1 8987 8989
intro 8990
gen 8991
mp 8974 8980 8992
mp 53 8970 8993
intro 8994
= 102 28
imp 8996 5791
= 117 11
imp 8998 1154
all 8999
spec 43 20 542
spec 9000 8 9001
spec 8997 0 9002
= 124 0
= 7951 0
spec 17 8 5720
subst 9005 16 11 9006 542
subst 9004 45 11 9007 7992
mp 39 9003 9008
intro 9009
gen 9010
gen 9011
gen 9012
mp 50 8995 9013
intro 9014
+ 20 173
= 9016 7846
imp 9017 40
imp 41 9018
all 9019
= 1171 2
imp 9021 93
ind 41
subst 8638 2 0 1229 542
subst 340 1171 0 9024 7867
intro 9025
mp 9022 9023 9026
= 7946 12
inj 28 11
law 9029
+ 101 9
= 9031 0
subst 9032 7846 12 8787 542
= 0 9031
addS 20 0
law 9035
refl 9016
law 9037
subst 9034 9016 7946 9036 9038
subst 7949 9016 12 9033 9039
mp 9028 9030 9040
mp 39 542 9041
intro 9042
intro 9043
gen 9044
mp 9020 9027 9045
gen 9046
gen 9047
mp 44 9015 9048
intro 9049
+ 101 21
= 9051 0
= 3131 0
+ 5254 0
+ 5741 0
+ 20 102
= 9055 9056
spec 8435 20 8436
spec 9057 0 9058
= 3131 16
refl 22
law 9061
subst 9060 21 5254 5258 9062
subst 9053 9054 34 9059 9063
= 0 3131
+ 101 28
= 2589 9066
= 8566 8477
all 9068
spec 26 20 542
spec 9069 8 9070
spec 9067 0 9071
subst 9065 22 23 9072 9062
subst 9052 22 34 9064 9073
gen 9074
gen 9075
gen 9076
mp 38 9050 9077
intro 9078
+ 20 16
+ 124 20
= 0 9081
spec 9069 0 9070
spec 8434 8 9083
refl 29
law 9085
subst 9082 29 9080 9084 9086
= 9051 102
refl 23
law 9089
subst 9088 11 16 7874 9090
subst 9052 9080 29 9087 9091
subst 9053 23 29 9092 9072
gen 9093
gen 9094
gen 9095
mp 33 9079 9096
intro 9097
+ 21 173
+ 20 7846
= 9099 9100
imp 24 9101
all 9102
+ 11 1
+ 8 2
= 9104 9105
ind 24
+ 21 1
= 9108 0
= 21 28
= 0 1171
refl 2
law 9112
subst 9111 2 0 1229 9113
refl 11
law 9115
subst 9110 0 2 9114 9116
add0 11
law 9118
subst 9109 11 9105 9117 9119
mp 9106 9107 9120
+ 443 9
= 9122 0
s 22
s 3131
= 9125 0
s 23
s 9051
= 9128 0
+ 20 12
+ 101 8740
= 9131 102
= 0 7860
subst 9133 7846 12 8787 7919
refl 9130
law 9135
subst 9132 12 7846 9134 9136
= 0 9131
addS 20 11
law 9139
subst 9138 9130 9127 9140 9136
subst 9129 9130 9100 9137 9141
= 9125 173
refl 9124
law 9144
subst 9143 22 23 542 9145
subst 9126 9127 9100 9142 9146
addS 21 0
law 9148
subst 9123 9124 9100 9147 9149
intro 9150
gen 9151
mp 9103 9121 9152
gen 9153
gen 9154
mp 27 9098 9155
intro 9156
+ 173 8
= 7846 9158
imp 17 9159
all 9160
= 2 5
ind 17
subst 8636 0 5 5770 1229
mp 9162 9163 9164
= 8740 0
s 16
+ 9 20
= 0 9168
spec 14 0 542
spec 13 8 9170
refl 9158
law 9172
subst 9169 9158 9167 9171 9173
= 8740 173
refl 12
law 9176
subst 9175 11 16 542 9177
subst 9166 9167 9158 9174 9178
subst 7861 12 9158 9179 8787
intro 9180
gen 9181
mp 9161 9165 9182
gen 9183
mp 19 9157 9184
intro 9185
+ 9 173
s 7846
= 9187 9188
imp 13 9189
all 9190
+ 173 1
= 9192 5725
ind 13
+ 9 1
= 9195 0
subst 7800 0 2 9114 7822
add0 173
law 9198
subst 9196 173 5725 9197 9199
mp 9193 9194 9200
+ 148 9
= 9202 0
s 10
s 7862
= 9205 0
s 12
s 8740
= 9208 173
refl 9207
law 9210
subst 9209 12 7846 9134 9211
= 9205 173
refl 9204
law 9214
subst 9213 10 12 542 9215
subst 9206 9207 9188 9212 9216
addS 9 0
law 9218
subst 9203 9204 9188 9217 9219
intro 9220
gen 9221
mp 9191 9201 9222
gen 9223
mp 15 9186 9224
intro 9225
+ 1 173
= 9227 173
imp 6 9228
all 9229
ind 6
mp 932 9231 1179
+ 1 9
= 9233 0
= 2683 173
refl 2753
law 9236
subst 9235 5 0 542 9237
addS 1 0
law 9239
subst 9234 2753 173 9238 9240
intro 9241
gen 9242
mp 9230 9232 9243
mp 7 9226 9244
intro 9245
gen 1229
mp 4 9246 9247"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n4) = n0) → False)) → False) → (n3 = (n1 + (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n4) = n0)) → (n3 = (n1 + (Nat.succ 0))))))))))) :=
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
