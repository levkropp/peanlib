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
+ 0 9
= 58 11
imp 59 14
all 60
imp 61 14
+ 6 9
= 63 11
imp 64 14
all 65
imp 66 14
= 20 5
imp 68 14
all 69
imp 70 14
s 0
+ 72 9
= 73 6
imp 74 14
all 75
imp 76 14
imp 71 77
imp 77 71
imp 79 14
imp 78 80
imp 81 14
imp 67 82
imp 62 83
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
+ 116 467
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
+ 297 2890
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
+ 101 485
s 446
spec 114 2955 484
spec 2953 2954 2956
spec 2939 446 2957
+ 2955 1
= 2959 2954
spec 2919 1 484
+ 2905 1
= 2962 0
+ 631 54
+ 607 2964
+ 436 2965
+ 619 2966
+ 51 2967
= 0 2912
= 2912 0
+ 620 2964
+ 436 2971
+ 619 2972
+ 51 2973
+ 991 2974
+ 990 2973
= 2976 2967
+ 652 54
+ 608 2978
+ 620 2979
+ 436 2980
+ 1000 2981
+ 631 2978
+ 620 2983
+ 436 2984
= 2982 2985
+ 51 2981
+ 1004 2987
+ 51 2985
= 2988 2989
imp 2986 2990
imp 906 2991
+ 673 54
+ 632 2993
+ 608 2994
+ 620 2995
+ 1014 2996
= 2997 8
+ 51 2996
+ 1018 2999
= 3000 914
imp 2998 3001
imp 906 3002
all 3003
+ 694 54
+ 653 3005
+ 632 3006
+ 608 3007
+ 1029 3008
= 3009 8
+ 51 3008
+ 1033 3011
= 3012 382
imp 3010 3013
imp 919 3014
all 3015
all 3016
+ 694 1254
+ 653 3018
+ 632 3019
+ 3020 101
= 3021 8
+ 51 3020
+ 3023 704
= 3024 382
imp 3022 3025
imp 919 3026
all 3027
all 3028
all 3029
spec 941 990 942
spec 3030 2973 3031
spec 3017 1 3032
spec 3004 2967 3033
spec 2992 0 3034
mp 906 3035 948
+ 989 2972
= 3037 2966
+ 999 2980
= 3039 2984
+ 51 2980
+ 1064 3041
+ 51 2984
= 3042 3043
imp 3040 3044
imp 906 3045
+ 1013 2995
= 3047 8
+ 51 2995
+ 1072 3049
= 3050 914
imp 3048 3051
imp 906 3052
all 3053
+ 1028 3007
= 3055 8
+ 51 3007
+ 1081 3057
= 3058 382
imp 3056 3059
imp 919 3060
all 3061
all 3062
+ 3019 101
= 3064 8
+ 51 3019
+ 3066 704
= 3067 382
imp 3065 3068
imp 919 3069
all 3070
all 3071
all 3072
spec 941 989 942
spec 3073 2972 3074
spec 3063 1 3075
spec 3054 2966 3076
spec 3046 8 3077
mp 906 3078 948
+ 988 2971
= 3080 2965
+ 998 2979
= 3082 2983
+ 51 2979
+ 1109 3084
+ 51 2983
= 3085 3086
imp 3083 3087
imp 906 3088
+ 1012 2994
= 3090 8
+ 51 2994
+ 1117 3092
= 3093 914
imp 3091 3094
imp 906 3095
all 3096
+ 1027 3006
= 3098 8
+ 51 3006
+ 1126 3100
= 3101 382
imp 3099 3102
imp 919 3103
all 3104
all 3105
+ 3018 101
= 3107 8
+ 51 3018
+ 3109 704
= 3110 382
imp 3108 3111
imp 919 3112
all 3113
all 3114
all 3115
spec 941 988 942
spec 3116 2971 3117
spec 3106 1 3118
spec 3097 2965 3119
spec 3089 20 3120
mp 906 3121 948
+ 621 2964
= 3123 2964
+ 637 2978
= 3125 2978
+ 51 2978
+ 1150 3127
+ 55 2978
= 3128 3129
imp 3126 3130
imp 630 3131
+ 658 2993
= 3133 8
+ 51 2993
+ 1156 3135
= 3136 667
imp 3134 3137
imp 630 3138
all 3139
+ 680 3005
= 3141 8
+ 51 3005
+ 1163 3143
= 3144 382
imp 3142 3145
imp 672 3146
all 3147
all 3148
+ 55 1254
+ 3150 704
= 3151 382
imp 1382 3152
imp 672 3153
all 3154
all 3155
all 3156
spec 720 621 733
spec 3157 2964 3158
spec 3149 54 3159
spec 3140 2964 3160
spec 3132 101 3161
mp 630 3162 739
+ 55 54
+ 908 3164
= 3165 3164
imp 790 3166
imp 790 3167
= 3165 667
imp 1401 3169
imp 790 3170
all 3171
= 3165 382
imp 1401 3173
imp 809 3174
all 3175
all 3176
+ 908 823
= 3178 382
imp 1412 3179
imp 809 3180
all 3181
all 3182
all 3183
spec 839 1 852
spec 3184 54 3185
spec 3177 54 3186
spec 3172 54 3187
spec 3168 116 3188
mp 790 3189 858
mp 790 3190 858
mp 3124 3163 3191
mp 3081 3122 3192
mp 3038 3079 3193
mp 2977 3036 3194
= 485 2974
= 116 1808
= 467 0
+ 1808 0
= 2912 3199
imp 3198 3200
imp 3197 3201
= 2890 0
= 2924 11
imp 3203 3204
imp 2664 3205
all 3206
= 443 8
+ 443 20
= 3209 11
imp 340 3210
imp 3208 3211
all 3212
all 3213
spec 432 101 484
spec 3214 485 3215
spec 3207 991 3216
spec 3202 2974 3217
mp 1188 3218 1870
+ 631 1
+ 620 3220
+ 436 3221
+ 619 3222
+ 51 3223
+ 3224 1527
+ 3223 1526
= 3226 2973
+ 652 1
+ 608 3228
+ 620 3229
+ 436 3230
+ 3231 1533
= 3232 2981
+ 51 3231
+ 3234 1537
= 3235 2987
imp 3233 3236
imp 906 3237
+ 673 1
+ 632 3239
+ 608 3240
+ 620 3241
+ 3242 1543
= 3243 8
+ 51 3242
+ 3245 1547
= 3246 914
imp 3244 3247
imp 906 3248
all 3249
+ 694 1
+ 653 3251
+ 632 3252
+ 608 3253
+ 3254 1554
= 3255 8
+ 51 3254
+ 3257 1558
= 3258 382
imp 3256 3259
imp 919 3260
all 3261
all 3262
* 54 695
+ 3264 1
+ 675 3265
+ 653 3266
+ 632 3267
+ 3268 101
= 3269 8
+ 51 3268
+ 3271 704
= 3272 382
imp 3270 3273
imp 919 3274
all 3275
all 3276
all 3277
spec 941 3223 942
spec 3278 1526 3279
spec 3263 1 3280
spec 3250 2973 3281
spec 3238 0 3282
mp 906 3283 948
+ 3222 985
= 3285 2972
+ 3230 996
= 3287 2980
+ 51 3230
+ 3289 1587
= 3290 3041
imp 3288 3291
imp 906 3292
+ 3241 1010
= 3294 8
+ 51 3241
+ 3296 1595
= 3297 914
imp 3295 3298
imp 906 3299
all 3300
+ 3253 1025
= 3302 8
+ 51 3253
+ 3304 1604
= 3305 382
imp 3303 3306
imp 919 3307
all 3308
all 3309
+ 3267 101
= 3311 8
+ 51 3267
+ 3313 704
= 3314 382
imp 3312 3315
imp 919 3316
all 3317
all 3318
all 3319
spec 941 3222 942
spec 3320 985 3321
spec 3310 1 3322
spec 3301 2972 3323
spec 3293 8 3324
mp 906 3325 948
+ 3221 984
= 3327 2971
+ 3229 995
= 3329 2979
+ 51 3229
+ 3331 1108
= 3332 3084
imp 3330 3333
imp 906 3334
+ 3240 1009
= 3336 8
+ 51 3240
+ 3338 1116
= 3339 914
imp 3337 3340
imp 906 3341
all 3342
+ 3252 1024
= 3344 8
+ 51 3252
+ 3346 1125
= 3347 382
imp 3345 3348
imp 919 3349
all 3350
all 3351
+ 3266 101
= 3353 8
+ 51 3266
+ 3355 704
= 3356 382
imp 3354 3357
imp 919 3358
all 3359
all 3360
all 3361
spec 941 3221 942
spec 3362 984 3363
spec 3352 1 3364
spec 3343 2971 3365
spec 3335 20 3366
mp 906 3367 948
+ 3220 609
= 3369 2964
+ 3228 633
= 3371 2978
+ 51 3228
+ 3373 1149
= 3374 3127
imp 3372 3375
imp 906 3376
+ 3239 654
= 3378 8
+ 51 3239
+ 3380 1155
= 3381 914
imp 3379 3382
imp 906 3383
all 3384
+ 3251 676
= 3386 8
+ 51 3251
+ 3388 1162
= 3389 382
imp 3387 3390
imp 919 3391
all 3392
all 3393
+ 3265 101
= 3395 8
+ 51 3265
+ 3397 704
= 3398 382
imp 3396 3399
imp 919 3400
all 3401
all 3402
all 3403
spec 941 3220 942
spec 3404 609 3405
spec 3394 1 3406
spec 3385 2964 3407
spec 3377 101 3408
mp 906 3409 948
+ 55 1
+ 3411 907
= 3412 3164
imp 790 3413
imp 630 3414
= 3412 667
imp 1401 3416
imp 630 3417
all 3418
= 3412 382
imp 1401 3420
imp 672 3421
all 3422
all 3423
+ 3411 704
= 3425 382
imp 1412 3426
imp 672 3427
all 3428
all 3429
all 3430
spec 720 1 733
spec 3431 54 3432
spec 3424 54 3433
spec 3419 54 3434
spec 3415 116 3435
mp 630 3436 739
mp 790 3437 858
mp 3370 3410 3438
mp 3328 3368 3439
mp 3286 3326 3440
mp 3227 3284 3441
= 116 3224
+ 619 3231
= 297 3444
+ 3444 0
= 467 3446
imp 1709 3447
imp 3445 3448
= 2890 11
imp 1709 3450
imp 3208 3451
all 3452
= 674 8
+ 674 20
= 3455 11
imp 340 3456
imp 3454 3457
all 3458
all 3459
spec 432 116 484
spec 3460 54 3461
spec 3453 3224 3462
spec 3449 1527 3463
= 0 3444
= 3444 0
+ 1 116
spec 6 116 484
+ 1 3223
+ 1 3231
= 3470 5
= 3231 0
+ 1 3222
+ 1 3230
= 3474 5
= 3230 0
+ 1 3221
+ 1 3229
= 3478 5
= 3229 0
+ 1 3220
+ 1 3228
= 3482 5
= 3228 0
+ 116 1
add0 116
law 3486
= 3228 2
spec 56 116 484
refl 3220
law 3490
subst 3488 631 116 3489 3491
subst 3484 3485 116 3487 3492
refl 3481
law 3494
subst 3483 3220 116 3493 3495
+ 0 3228
= 3229 3497
refl 3221
law 3499
subst 3498 620 1 1482 3500
subst 3480 3481 3467 3496 3501
subst 3480 3467 116 3468 3502
refl 3477
law 3504
subst 3479 3221 116 3503 3505
+ 0 3229
= 3230 3507
refl 3222
law 3509
subst 3508 436 1 1493 3510
subst 3476 3477 3467 3506 3511
subst 3476 3467 116 3468 3512
refl 3473
law 3514
subst 3475 3222 116 3513 3515
+ 0 3230
= 3231 3517
refl 3223
law 3519
subst 3518 619 1 1504 3520
subst 3472 3473 3467 3516 3521
subst 3472 3467 116 3468 3522
refl 3469
law 3524
subst 3471 3223 116 3523 3525
+ 0 3231
= 3444 3527
refl 3224
law 3529
subst 3528 51 1 1794 3530
subst 3466 3469 3467 3526 3531
subst 3466 3467 116 3468 3532
subst 3465 3224 116 3533 3530
mp 3443 3464 3534
mp 1687 3535 1762
subst 3198 3225 2974 3442 3536
mp 3196 3219 3537
subst 2970 2975 2968 3195 3538
refl 2954
law 3540
subst 2969 2954 2968 3539 3541
+ 2968 1929
+ 2967 1215
= 3544 2967
+ 2985 1222
= 3546 2985
+ 2989 1935
= 3548 2989
imp 3547 3549
imp 906 3550
+ 652 2993
+ 608 3552
+ 620 3553
+ 3554 1232
= 3555 8
+ 51 3554
+ 3557 1945
= 3558 914
imp 3556 3559
imp 906 3560
all 3561
+ 673 3005
+ 632 3563
+ 608 3564
+ 3565 1243
= 3566 8
+ 51 3565
+ 3568 1956
= 3569 382
imp 3567 3570
imp 919 3571
all 3572
all 3573
+ 3264 54
+ 694 3575
+ 653 3576
+ 632 3577
+ 3578 101
= 3579 8
+ 51 3578
+ 3581 704
= 3582 382
imp 3580 3583
imp 919 3584
all 3585
all 3586
all 3587
spec 941 2967 942
spec 3588 1215 3589
spec 3574 1 3590
spec 3562 2967 3591
spec 3551 0 3592
mp 906 3593 948
+ 2966 1214
= 3595 2966
+ 2984 1221
= 3597 2984
+ 3043 1278
= 3599 3043
imp 3598 3600
imp 906 3601
+ 3553 1231
= 3603 8
+ 51 3553
+ 3605 1285
= 3606 914
imp 3604 3607
imp 906 3608
all 3609
+ 3564 1242
= 3611 8
+ 51 3564
+ 3613 1293
= 3614 382
imp 3612 3615
imp 919 3616
all 3617
all 3618
+ 3577 101
= 3620 8
+ 51 3577
+ 3622 704
= 3623 382
imp 3621 3624
imp 919 3625
all 3626
all 3627
all 3628
spec 941 2966 942
spec 3629 1214 3630
spec 3619 1 3631
spec 3610 2966 3632
spec 3602 8 3633
mp 906 3634 948
+ 2965 622
= 3636 2965
+ 2983 638
= 3638 2983
+ 3086 1320
= 3640 3086
imp 3639 3641
imp 906 3642
+ 3552 659
= 3644 8
+ 51 3552
+ 3646 1327
= 3647 914
imp 3645 3648
imp 906 3649
all 3650
+ 3563 681
= 3652 8
+ 51 3563
+ 3654 1335
= 3655 382
imp 3653 3656
imp 919 3657
all 3658
all 3659
+ 3576 101
= 3661 8
+ 51 3576
+ 3663 704
= 3664 382
imp 3662 3665
imp 919 3666
all 3667
all 3668
all 3669
spec 941 2965 942
spec 3670 622 3671
spec 3660 1 3672
spec 3651 2965 3673
spec 3643 20 3674
mp 906 3675 948
+ 2964 621
= 3677 2964
+ 2978 637
= 3679 2978
+ 3129 865
= 3681 3129
imp 3680 3682
imp 630 3683
+ 2993 658
= 3685 8
+ 55 2993
+ 3687 873
= 3688 667
imp 3686 3689
imp 630 3690
all 3691
+ 3005 680
= 3693 8
+ 55 3005
+ 3695 882
= 3696 382
imp 3694 3697
imp 672 3698
all 3699
all 3700
+ 3575 101
= 3702 8
+ 55 3575
+ 3704 704
= 3705 382
imp 3703 3706
imp 672 3707
all 3708
all 3709
all 3710
spec 720 2964 733
spec 3711 621 3712
spec 3701 54 3713
spec 3692 2964 3714
spec 3684 101 3715
mp 630 3716 739
+ 3164 908
= 3718 3164
imp 630 3719
imp 630 3720
= 3718 667
imp 913 3722
imp 630 3723
all 3724
= 3718 382
imp 913 3726
imp 672 3727
all 3728
all 3729
+ 3164 704
= 3731 382
imp 926 3732
imp 672 3733
all 3734
all 3735
all 3736
spec 720 54 733
spec 3737 1 3738
spec 3730 54 3739
spec 3725 54 3740
spec 3721 116 3741
mp 630 3742 739
mp 630 3743 739
mp 3678 3717 3744
mp 3637 3676 3745
mp 3596 3635 3746
mp 3545 3594 3747
= 2955 2968
+ 619 2985
= 2905 3750
+ 3750 0
= 2962 3752
imp 2060 3753
imp 3751 3754
= 2922 8
+ 2922 1
= 3757 11
imp 2060 3758
imp 3756 3759
all 3760
= 2941 8
+ 2941 20
= 3763 11
imp 340 3764
imp 3762 3765
all 3766
all 3767
spec 432 2955 484
spec 3768 1 3769
spec 3761 2968 3770
spec 3755 1929 3771
= 2905 0
+ 54 446
+ 54 2904
= 3775 0
+ 607 3220
+ 436 3777
+ 619 3778
+ 51 3779
+ 1527 3780
+ 1526 3779
= 3782 2967
+ 631 3228
+ 620 3784
+ 436 3785
+ 1533 3786
= 3787 2985
+ 51 3786
+ 1537 3789
= 3790 2989
imp 3788 3791
imp 906 3792
+ 652 3239
+ 608 3794
+ 620 3795
+ 1543 3796
= 3797 8
+ 51 3796
+ 1547 3799
= 3800 914
imp 3798 3801
imp 906 3802
all 3803
+ 673 3251
+ 632 3805
+ 608 3806
+ 1554 3807
= 3808 8
+ 51 3807
+ 1558 3810
= 3811 382
imp 3809 3812
imp 919 3813
all 3814
all 3815
spec 1576 3779 1577
spec 3816 1 3817
spec 3804 2967 3818
spec 3793 0 3819
mp 906 3820 948
+ 985 3778
= 3822 2966
+ 996 3785
= 3824 2984
+ 51 3785
+ 1587 3826
= 3827 3043
imp 3825 3828
imp 906 3829
+ 1010 3795
= 3831 8
+ 51 3795
+ 1595 3833
= 3834 914
imp 3832 3835
imp 906 3836
all 3837
+ 1025 3806
= 3839 8
+ 51 3806
+ 1604 3841
= 3842 382
imp 3840 3843
imp 919 3844
all 3845
all 3846
+ 1612 704
= 3848 382
imp 1089 3849
imp 919 3850
all 3851
all 3852
all 3853
spec 941 985 942
spec 3854 3778 3855
spec 3847 1 3856
spec 3838 2966 3857
spec 3830 8 3858
mp 906 3859 948
+ 984 3777
= 3861 2965
+ 995 3784
= 3863 2983
+ 51 3784
+ 1108 3865
= 3866 3086
imp 3864 3867
imp 906 3868
+ 1009 3794
= 3870 8
+ 51 3794
+ 1116 3872
= 3873 914
imp 3871 3874
imp 906 3875
all 3876
+ 1024 3805
= 3878 8
+ 51 3805
+ 1125 3880
= 3881 382
imp 3879 3882
imp 919 3883
all 3884
all 3885
spec 1142 3777 1143
spec 3886 1 3887
spec 3877 2965 3888
spec 3869 20 3889
mp 906 3890 948
+ 609 3220
= 3892 2964
+ 633 3228
= 3894 2978
+ 55 3228
+ 1149 3896
= 3897 3129
imp 3895 3898
imp 790 3899
+ 654 3239
= 3901 8
+ 55 3239
+ 1155 3903
= 3904 667
imp 3902 3905
imp 790 3906
all 3907
+ 676 3251
= 3909 8
+ 55 3251
+ 1162 3911
= 3912 382
imp 3910 3913
imp 809 3914
all 3915
all 3916
spec 1177 3220 1178
spec 3917 54 3918
spec 3908 2964 3919
spec 3900 101 3920
mp 790 3921 858
+ 907 3411
= 3923 3164
imp 630 3924
imp 790 3925
= 3923 667
imp 913 3927
imp 790 3928
all 3929
= 3923 382
imp 913 3931
imp 809 3932
all 3933
all 3934
+ 907 823
= 3936 382
imp 926 3937
imp 809 3938
all 3939
all 3940
all 3941
spec 839 54 852
spec 3942 1 3943
spec 3935 54 3944
spec 3930 54 3945
spec 3926 116 3946
mp 790 3947 858
mp 630 3948 739
mp 3893 3922 3949
mp 3862 3891 3950
mp 3823 3860 3951
mp 3783 3821 3952
= 446 3780
= 2904 0
= 3775 1690
imp 3955 3956
imp 1689 3957
= 444 0
+ 54 444
= 3960 11
imp 3959 3961
imp 1694 3962
all 3963
spec 1703 446 1704
spec 3964 1527 3965
spec 3958 3780 3966
mp 1687 3967 1762
+ 3224 991
+ 3223 990
= 3970 3779
+ 3231 1000
= 3972 3786
+ 3234 1004
= 3974 3789
imp 3973 3975
imp 906 3976
+ 3242 1014
= 3978 8
+ 3245 1018
= 3980 914
imp 3979 3981
imp 906 3982
all 3983
+ 3254 1029
= 3985 8
+ 3257 1033
= 3987 382
imp 3986 3988
imp 919 3989
all 3990
all 3991
spec 3278 990 3279
spec 3992 1 3993
spec 3984 3779 3994
spec 3977 0 3995
mp 906 3996 948
+ 3222 989
= 3998 3778
+ 3230 999
= 4000 3785
+ 3289 1064
= 4002 3826
imp 4001 4003
imp 906 4004
+ 3241 1013
= 4006 8
+ 3296 1072
= 4008 914
imp 4007 4009
imp 906 4010
all 4011
+ 3253 1028
= 4013 8
+ 3304 1081
= 4015 382
imp 4014 4016
imp 919 4017
all 4018
all 4019
spec 3320 989 3321
spec 4020 1 4021
spec 4012 3778 4022
spec 4005 8 4023
mp 906 4024 948
+ 3221 988
= 4026 3777
+ 3229 998
= 4028 3784
+ 3331 1109
= 4030 3865
imp 4029 4031
imp 906 4032
+ 3240 1012
= 4034 8
+ 3338 1117
= 4036 914
imp 4035 4037
imp 906 4038
all 4039
+ 3252 1027
= 4041 8
+ 3346 1126
= 4043 382
imp 4042 4044
imp 919 4045
all 4046
all 4047
spec 3362 988 3363
spec 4048 1 4049
spec 4040 3777 4050
spec 4033 20 4051
mp 906 4052 948
+ 3220 621
= 4054 3220
+ 3228 637
= 4056 3228
+ 3373 1150
= 4058 3896
imp 4057 4059
imp 790 4060
+ 3239 658
= 4062 8
+ 3380 1156
= 4064 667
imp 4063 4065
imp 790 4066
all 4067
+ 3251 680
= 4069 8
+ 3388 1163
= 4071 382
imp 4070 4072
imp 809 4073
all 4074
all 4075
+ 3397 823
= 4077 382
imp 3396 4078
imp 809 4079
all 4080
all 4081
all 4082
spec 839 3220 852
spec 4083 621 4084
spec 4076 54 4085
spec 4068 3220 4086
spec 4061 101 4087
mp 790 4088 858
+ 3411 908
= 4090 3411
imp 906 4091
imp 630 4092
= 4090 667
imp 2384 4094
imp 630 4095
all 4096
= 4090 382
imp 2384 4098
imp 672 4099
all 4100
all 4101
spec 3431 1 3432
spec 4102 54 4103
spec 4097 1 4104
spec 4093 116 4105
mp 630 4106 739
mp 906 4107 948
mp 4055 4089 4108
mp 4027 4053 4109
mp 3999 4025 4110
mp 3971 3997 4111
= 2904 3446
imp 965 4113
imp 3445 4114
= 444 11
imp 1197 4116
imp 3208 4117
all 4118
spec 3460 101 3461
spec 4119 3224 4120
spec 4115 991 4121
mp 3443 4122 3534
mp 1188 4123 1870
subst 3955 3969 3780 4112 4124
mp 3954 3968 4125
subst 3776 3781 2968 3953 4126
spec 434 446 484
subst 3773 3774 2968 4127 4128
mp 3749 3772 4129
mp 2056 4130 2720
subst 2963 3543 2968 3748 4131
subst 2963 2968 2954 3542 4132
mp 2960 2961 4133
intro 4134
mp 2921 2958 4135
= 117 297
imp 4137 83
all 4138
imp 4139 83
= 2793 443
imp 4141 83
all 4142
imp 4143 83
+ 443 8
= 2929 4145
imp 4146 83
all 4147
imp 4148 83
imp 2895 4149
imp 4144 4150
+ 443 0
= 4152 674
imp 4153 83
all 4154
imp 4155 83
+ 3209 0
+ 674 8
= 4157 4158
imp 4159 83
all 4160
imp 4161 83
imp 97 4162
imp 4156 4163
all 4164
+ 674 0
= 4166 101
imp 4167 83
all 4168
imp 4169 83
+ 3455 0
= 4171 124
imp 4172 83
all 4173
imp 4174 83
imp 97 4175
imp 4170 4176
all 4177
all 4178
spec 133 101 484
spec 4179 116 4180
spec 4165 485 4181
spec 4151 101 4182
mp 4140 4183 484
mp 2888 4184 484
mp 2917 4136 4185
mp 2910 2911 4186
intro 4187
mp 2889 2903 4188
mp 471 484 4189
mp 402 2883 4190
intro 4191
imp 519 83
imp 506 4193
mp 519 484 484
intro 4195
intro 4196
mp 4194 484 4197
intro 4198
dne 4199
mp 519 4192 4200
intro 4201
mp 506 484 484
intro 4203
intro 4204
mp 4194 484 4205
intro 4206
dne 4207
mp 506 4202 4208
intro 4209
imp 505 83
imp 487 4211
mp 505 484 484
intro 4213
intro 4214
mp 4212 484 4215
intro 4216
dne 4217
mp 505 4210 4218
intro 4219
mp 487 484 484
intro 4221
intro 4222
mp 4212 484 4223
intro 4224
dne 4225
mp 487 4220 4226
intro 4227
mp 483 484 4228
imp 184 83
spec 293 0 484
spec 292 8 4231
+ 446 8
+ 4233 20
s 4234
+ 4235 0
= 4236 4234
imp 4237 83
all 4238
imp 4239 83
+ 2853 8
spec 161 4241 484
+ 20 295
+ 4243 101
+ 4244 8
+ 4245 0
= 4246 4234
imp 4247 83
all 4248
imp 4249 83
= 4236 4245
imp 4251 83
all 4252
imp 4253 83
+ 2904 20
+ 4255 101
s 4256
+ 4257 0
+ 101 298
+ 4259 116
+ 4260 20
= 4258 4261
imp 4262 83
all 4263
imp 4264 83
+ 4261 0
= 4266 8
imp 4267 83
all 4268
imp 4269 83
= 4258 8
imp 4271 83
all 4272
imp 4273 83
imp 4270 4274
imp 4265 4275
+ 444 101
+ 4277 116
s 4278
+ 4279 0
= 4280 20
imp 4281 83
all 4282
imp 4283 83
= 4280 8
imp 4285 83
all 4286
imp 4287 83
imp 97 4288
imp 4284 4289
all 4290
+ 8 208
+ 4292 20
+ 4293 0
s 4241
spec 114 4295 484
spec 4291 4294 4296
spec 4276 4241 4297
+ 4295 1
= 4299 4294
spec 4252 1 484
+ 4235 1
= 4302 0
= 0 4245
= 4245 0
+ 51 612
+ 4306 1216
+ 51 643
+ 4308 1225
= 4309 648
imp 1934 4310
imp 790 4311
+ 51 1941
+ 4313 1235
= 4314 667
imp 1943 4315
imp 790 4316
all 4317
+ 51 1952
+ 4319 1246
= 4320 382
imp 1954 4321
imp 809 4322
all 4323
all 4324
+ 51 1964
+ 4326 823
= 4327 382
imp 1966 4328
imp 809 4329
all 4330
all 4331
all 4332
spec 839 612 852
spec 4333 1215 4334
spec 4325 54 4335
spec 4318 612 4336
spec 4312 0 4337
mp 790 4338 858
mp 1932 4339 2054
= 4293 4306
+ 619 643
= 4244 4342
+ 4342 0
= 4245 4344
imp 93 4345
imp 4343 4346
= 4260 8
= 4261 11
imp 340 4349
imp 4348 4350
all 4351
s 443
+ 116 4353
+ 4354 297
= 4355 8
+ 4355 20
= 4357 11
imp 340 4358
imp 4356 4359
all 4360
all 4361
spec 432 4293 484
spec 4362 0 4363
spec 4352 4306 4364
spec 4347 1216 4365
= 4244 0
+ 51 617
+ 4368 625
+ 51 636
+ 4370 646
= 4371 4308
imp 644 4372
imp 906 4373
+ 51 657
+ 4375 665
= 4376 914
imp 663 4377
imp 906 4378
all 4379
+ 51 679
+ 4381 687
= 4382 382
imp 685 4383
imp 919 4384
all 4385
all 4386
+ 51 700
+ 4388 704
= 4389 382
imp 702 4390
imp 919 4391
all 4392
all 4393
all 4394
spec 941 617 942
spec 4395 624 4396
spec 4387 1 4397
spec 4380 612 4398
spec 4374 0 4399
mp 906 4400 948
mp 628 4401 953
= 4292 4368
+ 619 636
= 4243 4404
+ 4404 0
= 4244 4406
imp 959 4407
imp 4405 4408
= 4259 8
= 4260 11
imp 965 4411
imp 4410 4412
all 4413
= 4354 8
+ 4354 20
= 4416 11
imp 340 4417
imp 4415 4418
all 4419
all 4420
spec 432 4292 484
spec 4421 20 4422
spec 4414 4368 4423
spec 4409 625 4424
= 4243 0
+ 619 616
+ 51 4427
+ 1529 4428
+ 1528 4427
= 4430 617
+ 436 635
+ 1534 4432
= 4433 636
+ 51 4432
+ 1538 4435
= 4436 4370
imp 4434 4437
imp 906 4438
+ 620 656
+ 1544 4440
= 4441 8
+ 51 4440
+ 1548 4443
= 4444 914
imp 4442 4445
imp 906 4446
all 4447
+ 608 678
+ 1555 4449
= 4450 8
+ 51 4449
+ 1559 4452
= 4453 382
imp 4451 4454
imp 919 4455
all 4456
all 4457
+ 652 1256
+ 4459 101
= 4460 8
+ 51 4459
+ 4462 704
= 4463 382
imp 4461 4464
imp 919 4465
all 4466
all 4467
all 4468
spec 941 1528 942
spec 4469 4427 4470
spec 4458 1 4471
spec 4448 617 4472
spec 4439 0 4473
mp 906 4474 948
+ 1214 616
= 4476 616
+ 1221 635
= 4478 635
+ 51 635
+ 1588 4480
= 4481 745
imp 4479 4482
imp 630 4483
+ 1231 656
= 4485 8
+ 51 656
+ 1596 4487
= 4488 667
imp 4486 4489
imp 630 4490
all 4491
+ 1242 678
= 4493 8
+ 51 678
+ 1605 4495
= 4496 382
imp 4494 4497
imp 672 4498
all 4499
all 4500
+ 55 1256
+ 4502 704
= 4503 382
imp 1301 4504
imp 672 4505
all 4506
all 4507
all 4508
spec 720 1214 733
spec 4509 616 4510
spec 4501 54 4511
spec 4492 616 4512
spec 4484 8 4513
mp 630 4514 739
+ 622 610
= 4516 610
+ 638 634
= 4518 634
+ 1320 793
= 4520 793
imp 4519 4521
imp 906 4522
+ 659 655
= 4524 8
+ 1327 802
= 4526 914
imp 4525 4527
imp 906 4528
all 4529
+ 681 677
= 4531 8
+ 1335 812
= 4533 382
imp 4532 4534
imp 919 4535
all 4536
all 4537
spec 1351 610 1352
spec 4538 1 4539
spec 4530 610 4540
spec 4523 20 4541
mp 906 4542 948
+ 865 864
= 4544 864
imp 1361 4545
imp 790 4546
+ 873 872
= 4548 667
imp 1367 4549
imp 790 4550
all 4551
+ 882 881
= 4553 382
imp 1374 4554
imp 809 4555
all 4556
all 4557
spec 2373 609 2374
spec 4558 54 4559
spec 4552 609 4560
spec 4547 101 4561
mp 790 4562 858
mp 1359 4563 1426
mp 4517 4543 4564
mp 4477 4515 4565
mp 4431 4475 4566
= 208 4428
= 20 1764
= 295 0
+ 1764 0
= 4243 4571
imp 4570 4572
imp 4569 4573
= 298 0
= 4259 11
imp 4575 4576
imp 339 4577
all 4578
all 2663
spec 432 8 484
spec 4580 208 4581
spec 4579 1529 4582
spec 4574 4428 4583
mp 1686 4584 1800
+ 54 116
= 4586 0
+ 1527 991
+ 1526 990
= 4589 4427
+ 1533 1000
= 4591 4432
+ 1537 1004
= 4593 4435
imp 4592 4594
imp 906 4595
+ 1543 1014
= 4597 8
+ 1547 1018
= 4599 914
imp 4598 4600
imp 906 4601
all 4602
+ 1554 1029
= 4604 8
+ 1558 1033
= 4606 382
imp 4605 4607
imp 919 4608
all 4609
all 4610
spec 1576 990 1577
spec 4611 1 4612
spec 4603 4427 4613
spec 4596 0 4614
mp 906 4615 948
+ 1587 1064
= 4617 4480
imp 1062 4618
imp 906 4619
+ 1595 1072
= 4621 914
imp 1070 4622
imp 906 4623
all 4624
+ 1604 1081
= 4626 382
imp 1079 4627
imp 919 4628
all 4629
all 4630
spec 3854 989 3855
spec 4631 1 4632
spec 4625 616 4633
spec 4620 8 4634
mp 906 4635 948
mp 1060 4636 1185
mp 4590 4616 4637
= 4586 1690
imp 965 4639
imp 1689 4640
= 721 11
imp 1197 4642
imp 1694 4643
all 4644
spec 1703 101 1704
spec 4645 1527 4646
spec 4641 991 4647
mp 1687 4648 1762
mp 1188 4649 1870
subst 4587 4588 4428 4638 4650
spec 434 101 484
subst 4570 925 4428 4651 4652
mp 4568 4585 4653
subst 4426 4429 4368 4567 4654
mp 4403 4425 4655
mp 955 4656 1923
subst 4367 4369 4306 4402 4657
mp 4341 4366 4658
mp 1432 4659 1521
subst 4305 4307 613 4340 4660
refl 4294
law 4662
subst 4304 4294 613 4661 4663
= 4295 613
= 4235 2058
= 4302 2061
imp 2060 4667
imp 4666 4668
= 4257 8
+ 4257 1
= 4671 11
imp 2060 4672
imp 4670 4673
all 4674
= 4279 8
+ 4279 20
= 4677 11
imp 340 4678
imp 4676 4679
all 4680
all 4681
spec 432 4295 484
spec 4682 1 4683
spec 4675 613 4684
spec 4669 1929 4685
= 4235 0
+ 54 4241
+ 54 4234
= 4689 0
= 4241 2088
= 4234 0
= 4689 1690
imp 4692 4693
imp 1689 4694
= 4256 0
+ 54 4256
= 4697 11
imp 4696 4698
imp 1694 4699
all 4700
spec 1703 4241 1704
spec 4701 1527 4702
spec 4695 2088 4703
mp 1687 4704 1762
+ 619 2086
+ 55 4706
+ 4707 1529
+ 4706 1528
= 4709 2087
+ 436 2092
+ 4711 1534
= 4712 2093
+ 55 4711
+ 4714 1538
= 4715 2096
imp 4713 4716
imp 630 4717
+ 620 2101
+ 4719 1544
= 4720 8
+ 55 4719
+ 4722 1548
= 4723 667
imp 4721 4724
imp 630 4725
all 4726
+ 608 2111
+ 4728 1555
= 4729 8
+ 55 4728
+ 4731 1559
= 4732 382
imp 4730 4733
imp 672 4734
all 4735
all 4736
+ 673 3018
+ 632 4738
+ 4739 101
= 4740 8
+ 55 4739
+ 4742 704
= 4743 382
imp 4741 4744
imp 672 4745
all 4746
all 4747
all 4748
spec 720 4706 733
spec 4749 1528 4750
spec 4737 54 4751
spec 4727 2087 4752
spec 4718 0 4753
mp 630 4754 739
+ 2086 1214
= 4756 2086
+ 2092 1221
= 4758 2092
+ 51 2092
+ 4760 1588
= 4761 2139
imp 4759 4762
imp 790 4763
+ 2101 1231
= 4765 8
+ 51 2101
+ 4767 1596
= 4768 667
imp 4766 4769
imp 790 4770
all 4771
+ 2111 1242
= 4773 8
+ 51 2111
+ 4775 1605
= 4776 382
imp 4774 4777
imp 809 4778
all 4779
all 4780
+ 4738 101
= 4782 8
+ 51 4738
+ 4784 823
= 4785 382
imp 4783 4786
imp 809 4787
all 4788
all 4789
all 4790
spec 839 2086 852
spec 4791 1214 4792
spec 4781 54 4793
spec 4772 2086 4794
spec 4764 8 4795
mp 790 4796 858
+ 988 622
= 4798 988
+ 998 638
= 4800 998
+ 2166 1320
= 4802 2166
imp 4801 4803
imp 630 4804
+ 1012 659
= 4806 8
+ 2171 1327
= 4808 667
imp 4807 4809
imp 630 4810
all 4811
+ 1027 681
= 4813 8
+ 2177 1335
= 4815 382
imp 4814 4816
imp 672 4817
all 4818
all 4819
+ 55 3018
+ 4821 704
= 4822 382
imp 3108 4823
imp 672 4824
all 4825
all 4826
all 4827
spec 720 988 733
spec 4828 622 4829
spec 4820 54 4830
spec 4812 988 4831
spec 4805 20 4832
mp 630 4833 739
+ 1150 865
= 4835 1150
imp 2347 4836
imp 630 4837
+ 1156 873
= 4839 667
imp 2353 4840
imp 630 4841
all 4842
+ 1163 882
= 4844 382
imp 2360 4845
imp 672 4846
all 4847
all 4848
spec 3157 621 3158
spec 4849 54 4850
spec 4843 621 4851
spec 4838 101 4852
mp 630 4853 739
mp 2345 4854 2399
mp 4799 4834 4855
mp 4757 4797 4856
mp 4710 4755 4857
= 2853 4707
+ 605 4711
= 4233 4860
+ 4860 0
= 4234 4862
imp 340 4863
imp 4861 4864
= 4255 8
= 4256 11
imp 959 4867
imp 4866 4868
all 4869
= 4277 8
+ 4277 20
= 4872 11
imp 340 4873
imp 4871 4874
all 4875
all 4876
spec 432 2853 484
spec 4877 8 4878
spec 4870 4707 4879
spec 4865 1529 4880
= 4233 0
+ 51 4706
+ 4883 1216
+ 4706 1215
= 4885 4706
+ 4711 1222
= 4887 4711
+ 51 4711
+ 4889 1225
= 4890 4714
imp 4888 4891
imp 790 4892
+ 4719 1232
= 4894 8
+ 51 4719
+ 4896 1235
= 4897 667
imp 4895 4898
imp 790 4899
all 4900
+ 4728 1243
= 4902 8
+ 51 4728
+ 4904 1246
= 4905 382
imp 4903 4906
imp 809 4907
all 4908
all 4909
+ 51 4739
+ 4911 823
= 4912 382
imp 4741 4913
imp 809 4914
all 4915
all 4916
all 4917
spec 839 4706 852
spec 4918 1215 4919
spec 4910 54 4920
spec 4901 4706 4921
spec 4893 0 4922
mp 790 4923 858
+ 4760 1278
= 4925 4760
imp 4759 4926
imp 906 4927
+ 4767 1285
= 4929 914
imp 4766 4930
imp 906 4931
all 4932
+ 4775 1293
= 4934 382
imp 4774 4935
imp 919 4936
all 4937
all 4938
+ 4784 704
= 4940 382
imp 4783 4941
imp 919 4942
all 4943
all 4944
all 4945
spec 941 2086 942
spec 4946 1214 4947
spec 4939 1 4948
spec 4933 2086 4949
spec 4928 8 4950
mp 906 4951 948
mp 4757 4952 4856
mp 4886 4924 4953
= 426 4883
+ 619 4711
= 446 4956
+ 4956 0
= 4233 4958
imp 93 4959
imp 4957 4960
= 2904 8
= 4255 11
imp 340 4963
imp 4962 4964
all 4965
= 444 8
+ 444 20
= 4968 11
imp 340 4969
imp 4967 4970
all 4971
all 4972
spec 432 426 484
spec 4973 0 4974
spec 4966 4883 4975
spec 4961 1216 4976
= 446 0
+ 991 625
+ 990 624
= 4980 4706
+ 1000 640
= 4982 4711
+ 1004 646
= 4984 4889
imp 4983 4985
imp 906 4986
+ 1014 661
= 4988 8
+ 1018 665
= 4990 914
imp 4989 4991
imp 906 4992
all 4993
+ 1029 683
= 4995 8
+ 1033 687
= 4997 382
imp 4996 4998
imp 919 4999
all 5000
all 5001
spec 3030 624 3031
spec 5002 1 5003
spec 4994 4706 5004
spec 4987 0 5005
mp 906 5006 948
+ 989 623
= 5008 2086
+ 999 639
= 5010 2092
+ 1064 746
= 5012 4760
imp 5011 5013
imp 906 5014
+ 1013 660
= 5016 8
+ 1072 755
= 5018 914
imp 5017 5019
imp 906 5020
all 5021
+ 1028 682
= 5023 8
+ 1081 764
= 5025 382
imp 5024 5026
imp 919 5027
all 5028
all 5029
spec 3073 623 3074
spec 5030 1 5031
spec 5022 2086 5032
spec 5015 8 5033
mp 906 5034 948
+ 1109 794
= 5036 2166
imp 4801 5037
imp 790 5038
+ 1117 803
= 5040 667
imp 4807 5041
imp 790 5042
all 5043
+ 1126 813
= 5045 382
imp 4814 5046
imp 809 5047
all 5048
all 5049
+ 3109 823
= 5051 382
imp 3108 5052
imp 809 5053
all 5054
all 5055
all 5056
spec 839 988 852
spec 5057 622 5058
spec 5050 54 5059
spec 5044 988 5060
spec 5039 20 5061
mp 790 5062 858
mp 4799 5063 4855
mp 5009 5035 5064
mp 4981 5007 5065
= 446 3199
imp 959 5067
imp 3197 5068
= 2904 11
imp 965 5070
imp 2664 5071
all 5072
spec 3214 20 3215
spec 5073 991 5074
spec 5069 625 5075
mp 1188 5076 1870
mp 955 5077 1923
subst 4978 4979 4883 5066 5078
mp 4955 4977 5079
mp 1432 5080 1521
subst 4882 4884 4707 4954 5081
mp 4859 4881 5082
mp 1686 5083 1800
subst 4692 4708 2088 4858 5084
mp 4691 4705 5085
subst 4690 2089 613 2199 5086
spec 434 4241 484
subst 4687 4688 613 5087 5088
mp 4665 4686 5089
mp 2056 5090 2720
subst 4303 1930 613 2055 5091
subst 4303 613 4294 4664 5092
mp 4300 4301 5093
intro 5094
mp 4254 4298 5095
+ 4244 0
= 5097 4233
imp 5098 83
all 5099
imp 5100 83
+ 4260 0
= 5102 4255
imp 5103 83
all 5104
imp 5105 83
+ 4255 8
= 4266 5107
imp 5108 83
all 5109
imp 5110 83
imp 97 5111
imp 5106 5112
+ 4355 0
= 5114 4277
imp 5115 83
all 5116
imp 5117 83
+ 4357 0
+ 4277 8
= 5119 5120
imp 5121 83
all 5122
imp 5123 83
imp 97 5124
imp 5118 5125
all 5126
s 674
+ 297 5128
+ 5129 443
+ 5130 0
= 5131 101
imp 5132 83
all 5133
imp 5134 83
+ 5130 20
+ 5136 0
= 5137 124
imp 5138 83
all 5139
imp 5140 83
imp 97 5141
imp 5135 5142
all 5143
all 5144
spec 133 4293 484
spec 5145 2853 5146
spec 5127 0 5147
spec 5113 8 5148
+ 4243 0
= 5150 446
imp 5151 83
all 5152
imp 5153 83
+ 4259 0
= 5155 2904
imp 5156 83
all 5157
imp 5158 83
+ 2904 8
= 5102 5160
imp 5161 83
all 5162
imp 5163 83
imp 528 5164
imp 5159 5165
+ 4354 0
= 5167 444
imp 5168 83
all 5169
imp 5170 83
+ 4416 0
+ 444 8
= 5172 5173
imp 5174 83
all 5175
imp 5176 83
imp 97 5177
imp 5171 5178
all 5179
+ 5129 0
= 5181 101
imp 5182 83
all 5183
imp 5184 83
+ 5129 20
+ 5186 0
= 5187 124
imp 5188 83
all 5189
imp 5190 83
imp 97 5191
imp 5185 5192
all 5193
all 5194
spec 133 4292 484
spec 5195 426 5196
spec 5180 20 5197
spec 5166 0 5198
+ 298 0
= 5200 8
imp 5201 83
all 5202
imp 5203 83
= 5155 2854
imp 5205 83
all 5206
imp 5207 83
imp 5204 5208
imp 2852 5209
= 117 443
imp 5211 83
all 5212
imp 5213 83
= 123 4145
imp 5215 83
all 5216
imp 5217 83
imp 97 5218
imp 5214 5219
all 5220
= 2793 101
imp 5222 83
all 5223
imp 5224 83
+ 2665 0
= 5226 124
imp 5227 83
all 5228
imp 5229 83
imp 97 5230
imp 5225 5231
all 5232
all 5233
spec 133 8 484
spec 5234 101 5235
spec 5221 208 5236
spec 5210 20 5237
mp 466 5238 484
mp 481 5239 484
mp 5154 5199 5240
imp 959 528
spec 99 20 484
spec 5242 0 5243
= 0 8
refl 0
law 5246
subst 5245 0 20 484 5247
mp 340 5244 5248
mp 110 5241 5249
mp 5101 5149 5250
mp 184 5251 484
mp 4250 5096 5252
mp 4240 4242 5253
intro 5254
mp 4230 4232 5255
intro 5256
= 2884 101
imp 5258 83
all 5259
imp 5260 83
imp 5261 83
spec 2901 20 2902
s 577
+ 5264 0
= 5265 577
imp 5266 83
all 5267
imp 5268 83
spec 161 122 484
+ 101 467
+ 5271 0
= 5272 577
imp 5273 83
all 5274
imp 5275 83
= 5265 5271
imp 5277 83
all 5278
imp 5279 83
+ 443 116
s 5281
+ 5282 0
+ 116 2890
= 5283 5284
imp 5285 83
all 5286
imp 5287 83
+ 5284 0
= 5289 8
imp 5290 83
all 5291
imp 5292 83
= 5283 8
imp 5294 83
all 5295
imp 5296 83
imp 5293 5297
imp 5288 5298
+ 674 297
s 5300
+ 5301 0
= 5302 20
imp 5303 83
all 5304
imp 5305 83
= 5302 8
imp 5307 83
all 5308
imp 5309 83
imp 97 5310
imp 5306 5311
all 5312
+ 20 485
s 122
spec 114 5315 484
spec 5313 5314 5316
spec 5299 122 5317
+ 5315 1
= 5319 5314
spec 5278 1 484
+ 5264 1
= 5322 0
+ 606 2971
+ 619 5324
+ 51 5325
= 0 5271
= 5271 0
+ 625 2974
+ 624 2973
= 5330 5325
+ 640 2981
+ 607 2979
+ 436 5333
= 5332 5334
+ 646 2987
+ 51 5334
= 5336 5337
imp 5335 5338
imp 906 5339
+ 661 2996
= 5341 8
+ 665 2999
= 5343 914
imp 5342 5344
imp 906 5345
all 5346
+ 683 3008
= 5348 8
+ 687 3011
= 5350 382
imp 5349 5351
imp 919 5352
all 5353
all 5354
+ 2610 704
= 5356 382
imp 2458 5357
imp 919 5358
all 5359
all 5360
all 5361
spec 941 624 942
spec 5362 2973 5363
spec 5355 1 5364
spec 5347 5325 5365
spec 5340 0 5366
mp 906 5367 948
+ 623 2972
= 5369 5324
+ 639 2980
= 5371 5333
+ 746 3041
+ 51 5333
= 5373 5374
imp 5372 5375
imp 906 5376
+ 660 2995
= 5378 8
+ 755 3049
= 5380 914
imp 5379 5381
imp 906 5382
all 5383
+ 682 3007
= 5385 8
+ 764 3057
= 5387 382
imp 5386 5388
imp 919 5389
all 5390
all 5391
spec 2645 2972 2646
spec 5392 1 5393
spec 5384 5324 5394
spec 5377 8 5395
mp 906 5396 948
+ 622 2971
= 5398 2971
+ 638 2979
= 5400 2979
+ 794 3084
+ 55 2979
= 5402 5403
imp 5401 5404
imp 630 5405
+ 659 2994
= 5407 8
+ 803 3092
= 5409 667
imp 5408 5410
imp 630 5411
all 5412
+ 681 3006
= 5414 8
+ 813 3100
= 5416 382
imp 5415 5417
imp 672 5418
all 5419
all 5420
spec 2337 2971 2338
spec 5421 54 5422
spec 5413 2971 5423
spec 5406 20 5424
mp 630 5425 739
+ 865 3127
= 5427 3127
imp 3126 5428
imp 906 5429
+ 873 3135
= 5431 914
imp 3134 5432
imp 906 5433
all 5434
+ 882 3143
= 5436 382
imp 3142 5437
imp 919 5438
all 5439
all 5440
spec 1390 2964 1391
spec 5441 1 5442
spec 5435 2964 5443
spec 5430 101 5444
mp 906 5445 948
mp 3124 5446 3191
mp 5399 5426 5447
mp 5370 5397 5448
mp 5331 5368 5449
= 5271 2655
imp 3198 5451
imp 2654 5452
= 5284 11
imp 3203 5454
imp 2659 5455
all 5456
spec 2670 485 2671
spec 5457 625 5458
spec 5453 2974 5459
mp 955 5460 1923
mp 3196 5461 3537
subst 5328 5329 5326 5450 5462
refl 5314
law 5464
subst 5327 5314 5326 5463 5465
+ 5326 1929
+ 5325 1215
= 5468 5325
+ 5334 1222
= 5470 5334
+ 5337 1935
= 5472 5337
imp 5471 5473
imp 906 5474
+ 631 2994
+ 620 5476
+ 5477 1232
= 5478 8
+ 51 5477
+ 5480 1945
= 5481 914
imp 5479 5482
imp 906 5483
all 5484
+ 652 3006
+ 608 5486
+ 5487 1243
= 5488 8
+ 51 5487
+ 5490 1956
= 5491 382
imp 5489 5492
imp 919 5493
all 5494
all 5495
+ 675 3575
+ 673 5497
+ 632 5498
+ 5499 101
= 5500 8
+ 51 5499
+ 5502 704
= 5503 382
imp 5501 5504
imp 919 5505
all 5506
all 5507
all 5508
spec 941 5325 942
spec 5509 1215 5510
spec 5496 1 5511
spec 5485 5325 5512
spec 5475 0 5513
mp 906 5514 948
+ 5324 1214
= 5516 5324
+ 5333 1221
= 5518 5333
+ 5374 1278
= 5520 5374
imp 5519 5521
imp 906 5522
+ 5476 1231
= 5524 8
+ 51 5476
+ 5526 1285
= 5527 914
imp 5525 5528
imp 906 5529
all 5530
+ 5486 1242
= 5532 8
+ 51 5486
+ 5534 1293
= 5535 382
imp 5533 5536
imp 919 5537
all 5538
all 5539
+ 5498 101
= 5541 8
+ 51 5498
+ 5543 704
= 5544 382
imp 5542 5545
imp 919 5546
all 5547
all 5548
all 5549
spec 941 5324 942
spec 5550 1214 5551
spec 5540 1 5552
spec 5531 5324 5553
spec 5523 8 5554
mp 906 5555 948
+ 2971 622
= 5557 2971
+ 2979 638
= 5559 2979
+ 5403 1320
= 5561 5403
imp 5560 5562
imp 630 5563
+ 2994 659
= 5565 8
+ 55 2994
+ 5567 1327
= 5568 667
imp 5566 5569
imp 630 5570
all 5571
+ 3006 681
= 5573 8
+ 55 3006
+ 5575 1335
= 5576 382
imp 5574 5577
imp 672 5578
all 5579
all 5580
+ 5497 101
= 5582 8
+ 55 5497
+ 5584 704
= 5585 382
imp 5583 5586
imp 672 5587
all 5588
all 5589
all 5590
spec 720 2971 733
spec 5591 622 5592
spec 5581 54 5593
spec 5572 2971 5594
spec 5564 20 5595
mp 630 5596 739
+ 3127 865
= 5598 3127
imp 3680 5599
imp 906 5600
+ 3135 873
= 5602 914
imp 3686 5603
imp 906 5604
all 5605
+ 3143 882
= 5607 382
imp 3694 5608
imp 919 5609
all 5610
all 5611
+ 51 3575
+ 5613 704
= 5614 382
imp 3703 5615
imp 919 5616
all 5617
all 5618
all 5619
spec 941 2964 942
spec 5620 621 5621
spec 5612 1 5622
spec 5606 2964 5623
spec 5601 101 5624
mp 906 5625 948
mp 3678 5626 3744
mp 5558 5597 5627
mp 5517 5556 5628
mp 5469 5515 5629
= 5315 5326
+ 619 5334
= 5264 5632
+ 5632 0
= 5322 5634
imp 2060 5635
imp 5633 5636
= 5282 8
+ 5282 1
= 5639 11
imp 2060 5640
imp 5638 5641
all 5642
= 5301 8
+ 5301 20
= 5645 11
imp 340 5646
imp 5644 5647
all 5648
all 5649
spec 432 5315 484
spec 5650 1 5651
spec 5643 5326 5652
spec 5637 1929 5653
= 5264 0
+ 54 122
+ 54 577
= 5657 0
+ 606 3221
+ 619 5659
+ 51 5660
+ 1527 5661
+ 1526 5660
= 5663 5325
+ 607 3229
+ 436 5665
+ 1533 5666
= 5667 5334
+ 51 5666
+ 1537 5669
= 5670 5337
imp 5668 5671
imp 906 5672
+ 631 3240
+ 620 5674
+ 1543 5675
= 5676 8
+ 51 5675
+ 1547 5678
= 5679 914
imp 5677 5680
imp 906 5681
all 5682
+ 652 3252
+ 608 5684
+ 1554 5685
= 5686 8
+ 51 5685
+ 1558 5688
= 5689 382
imp 5687 5690
imp 919 5691
all 5692
all 5693
spec 1576 5660 1577
spec 5694 1 5695
spec 5683 5325 5696
spec 5673 0 5697
mp 906 5698 948
+ 985 5659
= 5700 5324
+ 996 5665
= 5702 5333
+ 51 5665
+ 1587 5704
= 5705 5374
imp 5703 5706
imp 906 5707
+ 1010 5674
= 5709 8
+ 51 5674
+ 1595 5711
= 5712 914
imp 5710 5713
imp 906 5714
all 5715
+ 1025 5684
= 5717 8
+ 51 5684
+ 1604 5719
= 5720 382
imp 5718 5721
imp 919 5722
all 5723
all 5724
spec 3854 5659 3855
spec 5725 1 5726
spec 5716 5324 5727
spec 5708 8 5728
mp 906 5729 948
+ 984 3221
= 5731 2971
+ 995 3229
= 5733 2979
+ 55 3229
+ 1108 5735
= 5736 5403
imp 5734 5737
imp 790 5738
+ 1009 3240
= 5740 8
+ 55 3240
+ 1116 5742
= 5743 667
imp 5741 5744
imp 790 5745
all 5746
+ 1024 3252
= 5748 8
+ 55 3252
+ 1125 5750
= 5751 382
imp 5749 5752
imp 809 5753
all 5754
all 5755
spec 2190 3221 2191
spec 5756 54 5757
spec 5747 2971 5758
spec 5739 20 5759
mp 790 5760 858
+ 1149 3373
= 5762 3127
imp 3895 5763
imp 906 5764
+ 1155 3380
= 5766 914
imp 3902 5767
imp 906 5768
all 5769
+ 1162 3388
= 5771 382
imp 3910 5772
imp 919 5773
all 5774
all 5775
spec 1675 3220 1676
spec 5776 1 5777
spec 5770 2964 5778
spec 5765 101 5779
mp 906 5780 948
mp 3893 5781 3949
mp 5732 5761 5782
mp 5701 5730 5783
mp 5664 5699 5784
= 122 5661
= 577 0
= 5657 1690
imp 5787 5788
imp 1689 5789
= 5281 0
+ 54 5281
= 5792 11
imp 5791 5793
imp 1694 5794
all 5795
spec 1703 122 1704
spec 5796 1527 5797
spec 5790 5661 5798
mp 1687 5799 1762
+ 3224 625
+ 3223 624
= 5802 5660
+ 3231 640
= 5804 5666
+ 3234 646
= 5806 5669
imp 5805 5807
imp 906 5808
+ 3242 661
= 5810 8
+ 3245 665
= 5812 914
imp 5811 5813
imp 906 5814
all 5815
+ 3254 683
= 5817 8
+ 3257 687
= 5819 382
imp 5818 5820
imp 919 5821
all 5822
all 5823
spec 3278 624 3279
spec 5824 1 5825
spec 5816 5660 5826
spec 5809 0 5827
mp 906 5828 948
+ 3222 623
= 5830 5659
+ 3230 639
= 5832 5665
+ 3289 746
= 5834 5704
imp 5833 5835
imp 906 5836
+ 3241 660
= 5838 8
+ 3296 755
= 5840 914
imp 5839 5841
imp 906 5842
all 5843
+ 3253 682
= 5845 8
+ 3304 764
= 5847 382
imp 5846 5848
imp 919 5849
all 5850
all 5851
spec 3320 623 3321
spec 5852 1 5853
spec 5844 5659 5854
spec 5837 8 5855
mp 906 5856 948
+ 3221 622
= 5858 3221
+ 3229 638
= 5860 3229
+ 3331 794
= 5862 5735
imp 5861 5863
imp 790 5864
+ 3240 659
= 5866 8
+ 3338 803
= 5868 667
imp 5867 5869
imp 790 5870
all 5871
+ 3252 681
= 5873 8
+ 3346 813
= 5875 382
imp 5874 5876
imp 809 5877
all 5878
all 5879
+ 3355 823
= 5881 382
imp 3354 5882
imp 809 5883
all 5884
all 5885
all 5886
spec 839 3221 852
spec 5887 622 5888
spec 5880 54 5889
spec 5872 3221 5890
spec 5865 20 5891
mp 790 5892 858
+ 3373 865
= 5894 3373
imp 4057 5895
imp 906 5896
+ 3380 873
= 5898 914
imp 4063 5899
imp 906 5900
all 5901
+ 3388 882
= 5903 382
imp 4070 5904
imp 919 5905
all 5906
all 5907
spec 3404 621 3405
spec 5908 1 5909
spec 5902 3220 5910
spec 5897 101 5911
mp 906 5912 948
mp 4055 5913 4108
mp 5859 5893 5914
mp 5831 5857 5915
mp 5803 5829 5916
= 577 3446
imp 959 5918
imp 3445 5919
= 5281 11
imp 965 5921
imp 3208 5922
all 5923
spec 3460 20 3461
spec 5924 3224 5925
spec 5920 625 5926
mp 3443 5927 3534
mp 955 5928 1923
subst 5787 5801 5661 5917 5929
mp 5786 5800 5930
subst 5658 5662 5326 5785 5931
spec 434 122 484
subst 5655 5656 5326 5932 5933
mp 5631 5654 5934
mp 2056 5935 2720
subst 5323 5467 5326 5630 5936
subst 5323 5326 5314 5466 5937
mp 5320 5321 5938
intro 5939
mp 5280 5318 5940
= 5289 4145
imp 5942 83
all 5943
imp 5944 83
imp 2895 5945
imp 5214 5946
= 2793 674
imp 5948 83
all 5949
imp 5950 83
= 5226 4158
imp 5952 83
all 5953
imp 5954 83
imp 97 5955
imp 5951 5956
all 5957
= 4152 101
imp 5959 83
all 5960
imp 5961 83
= 4157 124
imp 5963 83
all 5964
imp 5965 83
imp 97 5966
imp 5962 5967
all 5968
all 5969
spec 133 20 484
spec 5970 116 5971
spec 5958 485 5972
spec 5947 20 5973
mp 2852 5974 484
mp 5261 5975 484
mp 5276 5941 5976
mp 5269 5270 5977
intro 5978
mp 5262 5263 5979
mp 476 484 5980
mp 380 5257 5981
intro 5982
mp 402 5983 4190
intro 5984
mp 519 5985 4200
intro 5986
mp 506 5987 4208
intro 5988
mp 505 5989 4218
intro 5990
mp 487 5991 4226
intro 5992
mp 482 4229 5993
intro 5994
intro 5995
= 20 20
imp 486 5997
+ 496 101
= 5999 101
imp 6000 83
all 6001
imp 6002 83
imp 6003 83
imp 476 6004
imp 6005 83
imp 491 6006
imp 6007 83
imp 5998 6008
imp 6009 83
imp 4194 83
= 467 1
imp 6012 402
= 196 2890
imp 6014 83
all 6015
imp 6016 83
= 149 2890
imp 6018 83
all 6019
imp 6020 83
* 2890 0
+ 6022 20
= 6023 116
imp 6024 83
all 6025
imp 6026 83
imp 6027 83
imp 6021 6028
imp 6029 83
imp 6017 6030
imp 6031 83
imp 6013 6032
imp 6033 83
imp 6012 352
+ 6022 8
= 6036 116
imp 6037 83
all 6038
imp 6039 83
imp 6040 83
imp 2900 6041
imp 6042 83
imp 6017 6043
imp 6044 83
imp 6035 6045
imp 6046 83
imp 6047 93
imp 6034 6048
= 2890 1
= 8 116
imp 6050 6051
+ 674 54
= 196 6053
imp 6054 83
all 6055
imp 6056 83
= 149 6053
imp 6058 83
all 6059
imp 6060 83
* 6053 0
+ 6062 20
= 6063 297
imp 6064 83
all 6065
imp 6066 83
imp 6067 83
imp 6061 6068
imp 6069 83
imp 6057 6070
imp 6071 83
imp 6052 6072
imp 6073 83
= 0 116
imp 6050 6075
= 10 6053
imp 6077 83
all 6078
imp 6079 83
+ 6062 8
= 6081 297
imp 6082 83
all 6083
imp 6084 83
imp 6085 83
imp 6080 6086
imp 6087 83
imp 6057 6088
imp 6089 83
imp 6076 6090
imp 6091 83
imp 6092 93
imp 6074 6093
all 6094
= 8 297
imp 245 6096
= 408 443
imp 6098 83
all 6099
imp 6100 83
imp 6101 83
imp 407 6102
imp 6103 83
imp 251 6104
imp 6105 83
imp 6097 6106
imp 6107 83
= 0 297
imp 245 6109
= 355 443
imp 6111 83
all 6112
imp 6113 83
imp 6114 83
imp 230 6115
imp 6116 83
imp 251 6117
imp 6118 83
imp 6110 6119
imp 6120 83
imp 6121 93
imp 6108 6122
all 6123
all 6124
spec 424 20 484
spec 6125 485 6126
spec 6095 0 6127
spec 6049 20 6128
mp 6011 6129 484
refl 20
law 6131
intro 6132
mp 5998 484 6133
mp 476 484 484
* 485 1
+ 6136 20
= 6137 20
spec 6001 1 484
* 467 1
+ 6140 101
= 6141 0
+ 0 101
= 6141 6143
= 6140 0
* 4586 1
mul0 4586
law 6147
* 0 1
= 6140 6149
+ 0 297
= 2793 6151
spec 18 116 484
spec 6152 54 6153
refl 6136
law 6155
subst 6150 485 4586 6154 6156
subst 6145 6146 1 6148 6157
refl 6137
law 6159
subst 6144 6136 1 6158 6160
subst 6142 1877 20 1878 6161
mp 6138 6139 6162
intro 6163
mp 6003 6135 6164
intro 6165
intro 6166
mp 6007 6134 6167
intro 6168
mp 6010 6130 6169
intro 6170
mp 477 5996 6171
intro 6172
= 101 101
imp 486 6174
+ 496 116
= 6176 116
imp 6177 83
all 6178
imp 6179 83
imp 6180 83
imp 471 6181
imp 6182 83
imp 491 6183
imp 6184 83
imp 6175 6185
imp 6186 83
imp 4212 83
= 20 116
imp 6012 6189
= 318 2890
imp 6191 83
all 6192
imp 6193 83
+ 6022 101
= 6195 297
imp 6196 83
all 6197
imp 6198 83
imp 6199 83
imp 6194 6200
imp 6201 83
imp 6017 6202
imp 6203 83
imp 6190 6204
imp 6205 83
imp 6012 6075
= 6036 297
imp 6208 83
all 6209
imp 6210 83
imp 6211 83
imp 2900 6212
imp 6213 83
imp 6017 6214
imp 6215 83
imp 6207 6216
imp 6217 83
imp 6218 340
imp 6206 6219
imp 6050 6096
= 6063 443
imp 6222 83
all 6223
imp 6224 83
imp 6225 83
imp 6061 6226
imp 6227 83
imp 6057 6228
imp 6229 83
imp 6221 6230
imp 6231 83
imp 6050 6109
= 6081 443
imp 6234 83
all 6235
imp 6236 83
imp 6237 83
imp 6080 6238
imp 6239 83
imp 6057 6240
imp 6241 83
imp 6233 6242
imp 6243 83
imp 6244 93
imp 6232 6245
all 6246
= 8 443
imp 245 6248
= 408 674
imp 6250 83
all 6251
imp 6252 83
imp 6253 83
imp 407 6254
imp 6255 83
imp 251 6256
imp 6257 83
imp 6249 6258
imp 6259 83
= 0 443
imp 245 6261
= 355 674
imp 6263 83
all 6264
imp 6265 83
imp 6266 83
imp 230 6267
imp 6268 83
imp 251 6269
imp 6270 83
imp 6262 6271
imp 6272 83
imp 6273 93
imp 6260 6274
all 6275
all 6276
spec 424 101 484
spec 6277 485 6278
spec 6247 8 6279
spec 6220 101 6280
mp 6188 6281 484
refl 101
law 6283
intro 6284
mp 6175 484 6285
mp 471 484 484
+ 6136 101
= 6288 101
spec 6178 1 484
+ 6140 116
= 6291 0
+ 0 116
= 6291 6293
refl 6288
law 6295
subst 6294 6136 1 6158 6296
subst 6292 1411 101 1811 6297
mp 6289 6290 6298
intro 6299
mp 6180 6287 6300
intro 6301
intro 6302
mp 6184 6286 6303
intro 6304
mp 6187 6282 6305
intro 6306
mp 472 6173 6307
intro 6308
= 11 116
imp 6310 83
all 6311
imp 6312 83
imp 6047 6313
imp 246 6075
= 382 297
imp 6316 83
all 6317
imp 6318 83
imp 6319 83
imp 291 6320
imp 6321 83
imp 278 6322
imp 6323 83
imp 6315 6324
imp 6325 83
= 11 297
imp 6327 83
all 6328
imp 6329 83
imp 6326 6330
all 6331
spec 400 20 484
spec 6332 485 6333
spec 6314 0 6334
mp 6011 6335 484
mp 397 6309 6336
intro 6337
imp 6218 6330
imp 246 6109
= 382 443
imp 6341 83
all 6342
imp 6343 83
imp 6344 83
imp 291 6345
imp 6346 83
imp 278 6347
imp 6348 83
imp 6340 6349
imp 6350 83
= 11 443
imp 6352 83
all 6353
imp 6354 83
imp 6351 6355
all 6356
spec 400 101 484
spec 6357 485 6358
spec 6339 8 6359
mp 6188 6360 484
mp 466 6338 6361
intro 6362
intro 6363
intro 6364
intro 6365
gen 6366
gen 6367
gen 6368
gen 6369
gen 6370
intro 6371
* 674 8
+ 6373 297
* 443 8
+ 6375 116
+ 6374 6376
= 6377 0
* 444 0
+ 6379 446
* 2940 8
+ 6381 2904
= 6382 0
+ 70 446
+ 137 2904
+ 137 0
= 6385 6386
refl 6384
law 6388
subst 6387 446 8 484 6389
+ 64 2904
= 6382 6391
refl 6380
law 6393
subst 6392 444 20 484 6394
subst 6383 6384 382 6390 6395
* 0 297
* 0 443
+ 101 116
+ 6398 6399
+ 6397 6400
= 0 6382
+ 6397 6398
+ 6403 6399
* 8 443
* 8 674
+ 6405 6406
+ 6407 0
+ 6406 0
+ 6405 6409
= 6408 6410
* 20 674
+ 6412 8
+ 6413 0
+ 6412 11
= 6414 6415
all 6416
spec 26 6397 484
spec 6417 6398 6418
spec 6411 6399 6419
+ 6403 446
+ 6407 2904
= 6422 6408
spec 6152 101 6153
refl 6421
law 6425
subst 6423 446 6399 6424 6426
+ 0 2904
= 6382 6428
= 6381 0
+ 297 443
* 6431 0
+ 443 674
* 6433 8
= 6434 0
+ 450 448
+ 6375 6373
= 6437 0
+ 6397 448
+ 6405 6373
+ 6405 0
= 6440 6441
* 674 0
* 0 674
= 6443 6444
spec 66 443 484
spec 6445 0 6446
refl 6439
law 6448
subst 6442 448 6398 6447 6449
+ 0 6373
= 6437 6451
= 448 6398
spec 66 297 484
spec 6453 0 6454
refl 6436
law 6456
subst 6452 450 6397 6455 6457
subst 6438 6439 6403 6450 6458
* 6433 0
+ 448 6443
= 6460 6461
* 4158 0
+ 6443 59
= 6463 6464
all 6465
spec 80 297 484
spec 6466 443 6467
spec 6462 0 6468
subst 6435 6436 6403 6459 6469
= 6381 64
+ 0 674
= 4166 6472
spec 18 443 484
spec 6473 297 6474
refl 6379
law 6476
subst 6471 444 6431 6475 6477
subst 6430 6432 6403 6470 6478
subst 6429 6379 6403 6479 6394
subst 6383 6421 6404 6427 6480
subst 6383 6404 6401 6420 6481
subst 6402 6380 6401 6482 6394
+ 6398 116
+ 6397 101
+ 6484 6485
+ 6406 297
+ 6405 116
+ 6487 6488
= 6489 0
+ 6397 6399
+ 6398 6491
+ 6406 6441
= 6493 6410
* 20 695
+ 6495 11
+ 6495 0
+ 8 6497
= 6496 6498
all 6499
spec 37 6398 484
spec 6500 6397 6501
spec 6494 6399 6502
+ 116 6485
+ 6398 6504
+ 297 6488
+ 6406 6506
= 6507 6409
= 6506 0
+ 6397 446
+ 6405 2904
= 6511 6441
refl 6510
law 6513
subst 6512 446 6399 6424 6514
+ 297 6441
+ 6405 2793
= 6516 6517
+ 443 11
+ 8 4152
= 6519 6520
all 6521
spec 37 116 484
spec 6522 6397 6523
spec 6518 101 6524
subst 6509 6510 6491 6515 6525
refl 6505
law 6527
subst 6508 6504 6491 6526 6528
+ 6487 0
+ 6406 2793
= 6530 6531
+ 6495 8
+ 6533 0
= 6534 6496
all 6535
spec 26 6398 484
spec 6536 116 6537
spec 6532 6485 6538
subst 6490 6505 6492 6529 6539
subst 6490 6492 6401 6503 6540
+ 6484 451
+ 6487 6376
= 6543 6530
= 6376 6293
refl 451
law 6546
subst 6545 450 6397 6455 6547
refl 6542
law 6549
subst 6544 451 6485 6548 6550
+ 0 6376
= 6377 6552
= 6374 6151
refl 449
law 6555
subst 6554 448 6398 6447 6556
refl 452
law 6558
subst 6553 449 6484 6557 6559
subst 6378 6542 6486 6551 6560
subst 6378 6486 6401 6541 6561
subst 6378 6401 6380 6483 6562
subst 6378 6380 382 6396 6563
intro 6564
intro 6565
gen 6566
gen 6567
gen 6568
gen 6569
gen 6570
gen 6571
gen 6572
mp 462 6372 6573
intro 6574
+ 620 8
= 0 6576
= 6576 0
spec 6 0 484
= 6576 16
refl 437
law 6581
subst 6580 436 1 1493 6582
subst 6578 5 0 6579 6583
subst 6577 437 0 6584 6582
subst 340 0 437 6585 484
intro 6586
gen 6587
gen 6588
gen 6589
mp 442 6575 6590
intro 6591
= 9 0
+ 0 54
spec 18 0 484
spec 17 54 6595
+ 8 54
= 0 6597
= 6597 0
s 2
s 1773
= 6601 173
refl 6600
law 6603
subst 6602 2 0 1452 6604
addS 0 1
law 6606
subst 6599 6600 173 6605 6607
refl 6594
law 6609
subst 6598 6594 173 6608 6610
subst 6593 6594 196 6596 6611
gen 6612
mp 435 6592 6613
intro 6614
+ 8 20
+ 20 101
= 6617 28
refl 6616
law 6619
subst 6618 20 0 484 6620
= 446 6143
refl 426
law 6623
subst 6622 101 8 484 6624
subst 4978 6616 11 6621 6625
intro 6626
intro 6627
gen 6628
gen 6629
gen 6630
gen 6631
mp 433 6615 6632
intro 6633
imp 245 83
= 318 116
imp 6636 83
all 6637
imp 6638 83
imp 6639 410
imp 6640 83
= 149 116
imp 6642 83
all 6643
imp 6644 83
* 116 0
+ 6646 20
= 6647 297
imp 6648 83
all 6649
imp 6650 83
imp 6651 83
imp 6645 6652
imp 6653 83
= 101 20
imp 322 6649
imp 6656 83
imp 6655 83
imp 93 6658
= 296 297
imp 6660 83
all 6661
imp 6662 83
+ 333 101
= 6664 297
imp 6665 83
imp 6663 6666
imp 6667 83
= 5200 443
imp 6669 83
all 6670
imp 6671 83
* 297 20
+ 6673 116
= 6674 443
imp 6675 83
imp 6672 6676
imp 6677 83
= 10 443
imp 6679 83
all 6680
imp 6681 83
* 297 8
+ 6683 0
= 6684 443
imp 6685 83
imp 6682 6686
imp 6687 83
imp 965 83
imp 40 6689
imp 6690 83
imp 6688 6691
imp 6678 6692
+ 4353 0
= 6694 674
imp 6695 83
all 6696
imp 6697 83
* 443 101
+ 6699 297
= 6700 674
imp 6701 83
imp 6698 6702
imp 6703 83
= 10 674
imp 6705 83
all 6706
imp 6707 83
+ 6375 0
= 6709 674
imp 6710 83
imp 6708 6711
imp 6712 83
imp 1197 83
imp 339 6714
imp 6715 83
imp 6713 6716
imp 6704 6717
all 6718
= 318 695
imp 6720 83
all 6721
imp 6722 83
* 674 116
+ 6724 20
= 6725 695
imp 6726 83
imp 6723 6727
imp 6728 83
= 10 695
imp 6730 83
all 6731
imp 6732 83
+ 6373 0
= 6734 695
imp 6735 83
imp 6733 6736
imp 6737 83
imp 2659 341
imp 6739 83
imp 6738 6740
imp 6729 6741
all 6742
all 6743
v n9
= 318 6745
imp 6746 83
all 6747
imp 6748 83
* 695 101
+ 6750 20
= 6751 6745
imp 6752 83
imp 6749 6753
imp 6754 83
= 10 6745
imp 6756 83
all 6757
imp 6758 83
* 695 8
+ 6760 0
= 6761 6745
imp 6762 83
imp 6759 6763
imp 6764 83
imp 6765 343
imp 6755 6766
all 6767
all 6768
all 6769
v n10
= 324 6771
imp 6772 83
imp 322 6773
imp 6774 83
= 334 6771
imp 6776 83
imp 332 6777
imp 6778 83
imp 6779 343
imp 6775 6780
all 6781
all 6782
all 6783
all 6784
spec 350 297 484
spec 6785 116 6786
spec 6770 8 6787
spec 6744 101 6788
spec 6719 0 6789
spec 6693 20 6790
mp 6668 6791 484
mp 6657 6792 484
mp 6655 484 484
intro 6794
intro 6795
mp 6659 6793 6796
intro 6797
dne 6798
intro 6799
mp 322 484 484
mp 6648 6801 484
intro 6802
mp 6657 6800 6803
mp 6655 484 6804
intro 6805
gen 6806
mp 6650 484 6807
intro 6808
dne 6809
intro 6810
mp 6651 484 484
intro 6812
intro 6813
mp 6653 484 6814
intro 6815
dne 6816
mp 6651 6811 6817
intro 6818
mp 6645 484 484
intro 6820
intro 6821
mp 6653 484 6822
intro 6823
dne 6824
mp 6645 6819 6825
intro 6826
= 196 116
imp 6828 83
all 6829
imp 6830 83
= 101 1
imp 6832 6051
imp 6831 6654
imp 6834 83
imp 6833 6835
mp 6834 484 484
intro 6837
intro 6838
mp 6836 484 6839
intro 6840
dne 6841
= 1 101
imp 6843 83
= 5 116
imp 6845 83
all 6846
imp 6847 83
imp 2060 83
imp 6849 200
imp 91 6850
spec 190 1 484
spec 6851 101 6852
spec 91 101 484
mp 6848 6853 6854
subst 171 1 101 484 2715
mp 6832 484 6856
intro 6857
mp 6844 6855 6858
mp 6831 6842 6859
mp 6654 6827 6860
intro 6861
mp 6639 484 484
mp 409 6863 484
intro 6864
mp 6641 6862 6865
mp 40 484 6866
intro 6867
gen 6868
mp 411 484 6869
intro 6870
dne 6871
intro 6872
mp 412 484 484
intro 6874
intro 6875
mp 414 484 6876
intro 6877
dne 6878
mp 412 6873 6879
intro 6880
mp 407 484 484
intro 6882
intro 6883
mp 414 484 6884
intro 6885
dne 6886
mp 407 6881 6887
intro 6888
mp 416 484 484
intro 6890
intro 6891
mp 418 484 6892
intro 6893
dne 6894
= 1 20
imp 6896 83
= 5 101
imp 6898 83
all 6899
imp 6900 83
spec 6851 20 6852
spec 91 20 484
mp 6901 6902 6903
subst 171 1 20 484 2715
mp 245 484 6905
intro 6906
mp 6897 6904 6907
mp 251 6895 6908
mp 415 6889 6909
mp 93 484 6910
intro 6911
mp 353 484 484
intro 6913
intro 6914
mp 365 484 6915
intro 6916
dne 6917
mp 245 6918 484
subst 5245 0 101 6919 5247
mp 403 484 484
intro 6921
intro 6922
mp 418 484 6923
intro 6924
dne 6925
mp 245 6926 484
subst 340 101 0 6920 6927
mp 93 484 6928
intro 6929
mp 6635 6912 6930
intro 6931
dne 6932
intro 6933
intro 6934
gen 6935
gen 6936
gen 6937
gen 6938
mp 425 6634 6939
intro 6940
imp 245 171
= 6386 116
imp 6943 83
imp 255 6944
imp 6945 83
imp 6946 83
all 6947
imp 6948 83
imp 251 6949
imp 6950 83
imp 6942 6951
imp 6952 83
imp 6953 83
all 6954
= 231 297
imp 6956 83
imp 230 6957
imp 6958 83
imp 6959 83
all 6960
imp 6961 83
imp 278 6962
imp 6963 83
imp 274 6964
imp 6965 83
imp 6966 83
all 6967
imp 6968 83
spec 286 20 484
spec 6969 8 6970
+ 8 70
= 6972 101
spec 464 70 484
+ 20 137
= 6975 0
imp 6832 246
= 136 297
imp 6978 83
imp 332 6979
imp 6980 83
imp 6981 83
all 6982
imp 6983 83
imp 6831 6984
imp 6985 83
imp 6977 6986
imp 6987 83
imp 6832 6075
+ 6646 8
= 6990 297
imp 6991 83
all 6992
imp 6993 83
imp 6994 83
imp 255 6995
imp 6996 83
imp 6831 6997
imp 6998 83
imp 6989 6999
imp 7000 83
imp 7001 6943
imp 6988 7002
= 116 1
imp 7004 246
= 196 297
imp 7006 83
all 7007
imp 7008 83
+ 6673 0
= 7010 443
imp 7011 83
imp 6682 7012
imp 7013 83
imp 7014 83
all 7015
imp 7016 83
imp 7009 7017
imp 7018 83
imp 7005 7019
imp 7020 83
imp 7004 6109
+ 450 8
= 7023 443
imp 7024 83
all 7025
imp 7026 83
imp 7027 83
imp 332 7028
imp 7029 83
imp 7009 7030
imp 7031 83
imp 7022 7032
imp 7033 83
imp 7034 335
imp 7021 7035
all 7036
= 257 674
imp 7038 83
imp 255 7039
imp 7040 83
imp 7041 83
all 7042
imp 7043 83
imp 251 7044
imp 7045 83
imp 247 7046
imp 7047 83
= 231 443
imp 6273 7049
imp 7048 7050
all 7051
all 7052
spec 378 101 484
spec 7053 20 7054
spec 7037 0 7055
spec 7003 8 7056
mp 6953 7057 484
mp 419 7058 484
* 0 20
+ 7060 8
+ 137 20
= 0 7062
= 7062 45
* 0 101
= 354 7065
spec 66 20 484
spec 7066 0 7067
refl 382
law 7069
subst 7064 70 7060 7068 7070
subst 7063 382 7061 7071 7070
+ 8 7060
= 28 45
spec 18 8 484
spec 7074 7060 7075
= 6975 28
refl 6972
law 7078
subst 7077 70 7060 7068 7079
subst 6976 7073 7061 7076 7080
subst 6976 7061 382 7072 7081
subst 6976 382 101 7059 7082
mp 6973 6974 7083
intro 7084
mp 466 484 7085
intro 7086
gen 7087
mp 6955 6971 7088
intro 7089
dne 7090
intro 7091
gen 7092
gen 7093
gen 7094
mp 401 6941 7095
intro 7096
imp 6832 245
+ 323 0
= 7099 297
imp 7100 83
imp 332 7101
imp 7102 83
imp 7103 83
all 7104
imp 7105 83
imp 6831 7106
imp 7107 83
imp 7098 7108
imp 7109 83
imp 7001 261
imp 7110 7111
imp 6831 7112
imp 7034 338
imp 7021 7114
imp 7009 7115
all 7116
imp 7049 83
imp 230 7118
imp 7119 83
imp 6273 7120
imp 7048 7121
imp 251 7122
all 7123
all 7124
spec 372 101 484
spec 7125 20 7126
spec 7117 8 7127
spec 7113 0 7128
mp 251 7129 6908
mp 268 7130 484
mp 366 7131 484
mp 232 484 484
intro 7133
intro 7134
mp 234 7132 7135
intro 7136
dne 7137
mp 232 484 7138
intro 7139
+ 256 8
= 7141 0
= 7141 16
= 256 0
= 256 7060
refl 69
law 7146
subst 7145 20 1 484 7147
subst 7144 619 1 1504 7148
refl 231
law 7150
subst 7143 69 1 7149 7151
subst 7142 5 0 6579 7152
subst 7142 0 101 6919 7153
mp 232 484 7154
intro 7155
mp 6635 7140 7156
intro 7157
dne 7158
intro 7159
intro 7160
gen 7161
gen 7162
gen 7163
gen 7164
mp 379 7097 7165
intro 7166
mp 265 484 484
intro 7168
intro 7169
mp 267 484 7170
intro 7171
dne 7172
mp 251 7173 484
= 7141 116
imp 7175 83
imp 6645 7176
imp 7177 83
* 297 116
+ 7179 0
= 7180 443
imp 7181 83
imp 6682 7182
imp 7183 83
= 8 20
imp 7185 83
imp 959 7186
= 149 297
imp 7188 83
all 7189
imp 7190 83
+ 323 8
= 7192 297
imp 7193 83
imp 7191 7194
imp 7195 83
= 318 443
imp 7197 83
all 7198
imp 7199 83
+ 7179 20
= 7201 443
imp 7202 83
imp 7200 7203
imp 7204 83
imp 6688 6740
imp 7205 7206
= 296 674
imp 7208 83
all 7209
imp 7210 83
* 443 297
+ 7212 101
= 7213 674
imp 7214 83
imp 7211 7215
imp 7216 83
imp 959 83
imp 2664 7218
imp 7219 83
imp 6713 7220
imp 7217 7221
all 7222
* 674 443
+ 7224 20
= 7225 695
imp 7226 83
imp 6723 7227
imp 7228 83
imp 3208 341
imp 7230 83
imp 6738 7231
imp 7229 7232
all 7233
all 7234
spec 6770 101 6787
spec 7235 8 7236
spec 7223 0 7237
spec 7207 20 7238
mp 7196 7239 484
mp 6657 7240 484
mp 7185 484 484
intro 7242
intro 7243
mp 7187 7241 7244
intro 7245
dne 7246
subst 7184 8 20 7247 484
intro 7248
mp 6657 7249 6803
mp 328 484 7250
intro 7251
gen 7252
mp 6650 484 7253
intro 7254
dne 7255
intro 7256
mp 6651 7257 6817
intro 7258
mp 6645 7259 6825
intro 7260
mp 6831 6842 484
mp 6654 7261 7262
intro 7263
mp 258 484 484
intro 7265
intro 7266
mp 260 484 7267
intro 7268
dne 7269
mp 258 7264 7270
intro 7271
mp 255 484 484
intro 7273
intro 7274
mp 260 484 7275
intro 7276
dne 7277
mp 255 7272 7278
intro 7279
mp 261 7280 484
mp 7178 484 7281
intro 7282
gen 7283
mp 263 7174 7284
intro 7285
dne 7286
intro 7287
intro 7288
intro 7289
gen 7290
gen 7291
gen 7292
gen 7293
mp 373 7167 7294
intro 7295
= 297 173
imp 7297 83
all 7298
spec 201 116 484
= 196 208
imp 7301 83
all 7302
imp 7303 83
= 196 295
imp 7305 83
all 7306
imp 7307 83
= 296 8
imp 7309 83
all 7310
imp 7311 83
imp 7312 200
imp 7308 7313
imp 97 200
imp 278 7315
all 7316
spec 114 54 484
spec 7317 148 7318
spec 7314 116 7319
imp 91 206
spec 155 1 484
spec 7321 20 7322
mp 6901 7323 6903
mp 7304 7320 7324
intro 6801
intro 7326
mp 327 484 7327
intro 7328
dne 7329
mp 322 7325 7330
mp 7009 7300 7331
= 116 20
imp 339 83
imp 7333 7334
imp 7335 83
= 296 9
imp 7337 83
all 7338
imp 7339 83
* 173 116
+ 7341 101
= 7342 443
imp 7343 83
imp 7340 7344
imp 7345 83
* 173 20
+ 7347 8
= 7348 443
imp 7349 83
imp 153 7350
imp 7351 83
= 4152 8
imp 7353 83
all 7354
imp 7355 83
imp 6355 1197
imp 7356 7357
spec 194 116 484
spec 7358 20 7359
= 318 148
imp 7361 83
all 7362
imp 7363 83
* 9 101
+ 7365 20
= 7366 674
+ 58 116
= 7368 674
imp 7369 6313
imp 7367 7370
imp 7364 7371
= 296 208
imp 7373 83
all 7374
imp 7375 83
* 148 8
+ 7377 101
= 7378 695
* 148 0
+ 7380 297
= 7381 695
imp 7382 184
imp 7379 7383
imp 7376 7384
all 7385
= 5200 295
imp 7387 83
all 7388
imp 7389 83
* 208 8
+ 7391 116
= 7392 6745
+ 213 20
= 7394 6745
imp 7395 184
imp 7393 7396
imp 7390 7397
all 7398
all 7399
= 304 6771
= 307 6771
imp 7402 184
imp 7401 7403
imp 302 7404
all 7405
all 7406
all 7407
v n11
= 304 7409
= 307 7409
imp 7411 184
imp 7410 7412
imp 302 7413
all 7414
all 7415
all 7416
all 7417
spec 316 443 484
spec 7418 0 7419
spec 7408 8 7420
spec 7400 101 7421
spec 7386 20 7422
spec 7372 116 7423
mp 153 7424 484
mp 7349 7425 484
mp 7343 7426 484
mp 5225 7360 7427
= 5200 148
imp 7429 83
all 7430
imp 7431 83
* 9 297
+ 7433 116
= 7434 674
+ 58 20
= 7436 674
imp 7437 6355
imp 7435 7438
imp 7432 7439
= 6694 208
imp 7441 83
all 7442
imp 7443 83
+ 7377 297
= 7445 695
+ 7380 101
= 7447 695
imp 7448 184
imp 7446 7449
imp 7444 7450
all 7451
+ 5128 0
= 7453 295
imp 7454 83
all 7455
imp 7456 83
+ 7391 443
= 7458 6745
imp 7459 7396
imp 7457 7460
all 7461
all 7462
spec 7408 101 7420
spec 7463 8 7464
spec 7452 116 7465
spec 7440 20 7466
mp 7340 7467 484
mp 7343 7468 484
mp 7349 7469 484
mp 2852 7428 7470
mp 7333 484 7471
+ 7341 8
= 7342 7473
= 6293 45
imp 7475 7333
= 6151 16
imp 7477 2664
all 7478
spec 49 101 484
spec 7479 8 7480
spec 7476 7341 7481
= 7434 0
= 674 0
= 7366 7436
refl 116
law 7486
subst 6109 116 20 7471 7487
refl 7348
law 7489
subst 7485 20 116 7488 7490
= 0 7366
subst 7492 7348 443 484 7490
subst 7484 7348 7473 7491 7493
subst 7483 443 7473 7494 484
mp 7474 7482 7495
mp 339 7472 7496
intro 7497
intro 7498
mp 7349 484 484
intro 7500
intro 7501
mp 7351 484 7502
intro 7503
dne 7504
mp 7349 7499 7505
intro 7506
mp 153 484 484
intro 7508
intro 7509
mp 7351 484 7510
intro 7511
dne 7512
mp 153 7507 7513
intro 7514
+ 7065 20
= 7516 674
imp 7517 83
imp 2841 7518
imp 7519 83
subst 7520 297 173 484 484
mp 7352 7515 7521
intro 7522
mp 7343 484 484
intro 7524
intro 7525
mp 7345 484 7526
intro 7527
dne 7528
mp 7343 7523 7529
intro 7530
mp 7340 484 484
intro 7532
intro 7533
mp 7345 484 7534
intro 7535
dne 7536
mp 7340 7531 7537
intro 7538
+ 6397 116
= 7540 674
imp 7541 83
imp 5204 7542
imp 7543 83
subst 7544 297 173 484 484
mp 7346 7539 7545
mp 7336 484 7546
intro 7547
gen 7548
mp 7299 7332 7549
intro 7550
dne 7551
intro 7552
intro 7553
gen 7554
gen 7555
gen 7556
gen 7557
gen 7558
gen 7559
mp 351 7296 7560
intro 7561
* 298 20
+ 7563 116
s 7564
+ 7565 0
= 7566 7564
imp 7567 83
all 7568
imp 7569 83
spec 161 304 484
* 298 8
+ 7572 101
+ 7573 0
= 7574 7564
imp 7575 83
all 7576
imp 7577 83
= 7566 7573
imp 7579 83
all 7580
imp 7581 83
* 4353 101
+ 7583 297
s 7584
+ 7585 0
* 4353 20
+ 7587 116
= 7586 7588
imp 7589 83
all 7590
imp 7591 83
+ 7588 0
= 7593 8
imp 7594 83
all 7595
imp 7596 83
= 7586 8
imp 7598 83
all 7599
imp 7600 83
imp 7597 7601
imp 7592 7602
* 5128 116
+ 7604 443
s 7605
+ 7606 0
= 7607 20
imp 7608 83
all 7609
imp 7610 83
= 7607 8
imp 7612 83
all 7613
imp 7614 83
imp 97 7615
imp 7611 7616
all 7617
s 304
spec 114 7619 484
spec 7618 307 7620
spec 7603 304 7621
+ 7563 298
+ 7623 0
= 7624 7573
imp 7625 83
all 7626
imp 7627 83
= 7566 7623
imp 7629 83
all 7630
imp 7631 83
+ 7583 4353
= 7586 7633
imp 7634 83
all 7635
imp 7636 83
+ 7633 0
= 7638 8
imp 7639 83
all 7640
imp 7641 83
imp 7642 7601
imp 7637 7643
+ 303 295
spec 7618 7645 7620
spec 7644 307 7646
+ 7563 295
+ 7648 0
= 7649 7623
imp 7650 83
all 7651
imp 7652 83
= 7566 7648
imp 7654 83
all 7655
imp 7656 83
+ 7583 298
= 7586 7658
imp 7659 83
all 7660
imp 7661 83
+ 7658 0
= 7663 8
imp 7664 83
all 7665
imp 7666 83
imp 7667 7601
imp 7662 7668
+ 303 208
spec 7618 7670 7620
spec 7669 7645 7671
= 7619 7670
= 7565 0
imp 7674 7601
spec 99 7619 484
spec 7675 7670 7676
= 0 7648
addS 303 101
law 7679
refl 7670
law 7681
subst 7678 7670 7619 7680 7682
mp 7673 7677 7683
mp 7657 7672 7684
+ 7563 0
= 7686 7563
imp 7687 83
all 7688
imp 7689 83
+ 7583 0
= 7691 7583
imp 7692 83
all 7693
imp 7694 83
+ 7583 8
= 7663 7696
imp 7697 83
all 7698
imp 7699 83
imp 5204 7700
imp 7695 7701
+ 7604 0
= 7703 7604
imp 7704 83
all 7705
imp 7706 83
+ 7604 20
+ 7708 0
+ 7604 8
= 7709 7710
imp 7711 83
all 7712
imp 7713 83
imp 97 7714
imp 7707 7715
all 7716
s 695
* 7718 297
+ 7719 0
= 7720 101
imp 7721 83
all 7722
imp 7723 83
+ 7719 20
+ 7725 0
= 7726 124
imp 7727 83
all 7728
imp 7729 83
imp 97 7730
imp 7724 7731
all 7732
all 7733
spec 133 303 484
spec 7734 303 7735
spec 7717 208 7736
spec 7702 295 7737
spec 86 303 484
mp 7690 7738 7739
mp 302 7740 484
mp 7653 7685 7741
mp 7632 7647 7742
+ 7572 0
= 7744 7573
imp 7745 83
all 7746
imp 7747 83
= 7624 7572
imp 7749 83
all 7750
imp 7751 83
= 7638 7587
imp 7753 83
all 7754
imp 7755 83
+ 7587 0
= 7757 8
imp 7758 83
all 7759
imp 7760 83
imp 7761 7642
imp 7756 7762
+ 7604 5128
+ 7764 0
= 7765 20
imp 7766 83
all 7767
imp 7768 83
= 7765 8
imp 7770 83
all 7771
imp 7772 83
imp 97 7773
imp 7769 7774
all 7775
spec 114 7645 484
spec 7776 306 7777
spec 7763 307 7778
* 298 148
+ 7780 0
= 7781 7572
imp 7782 83
all 7783
imp 7784 83
= 7624 7780
imp 7786 83
all 7787
imp 7788 83
* 4353 208
= 7638 7790
imp 7791 83
all 7792
imp 7793 83
+ 7790 0
= 7795 8
imp 7796 83
all 7797
imp 7798 83
imp 7799 7642
imp 7794 7800
* 295 9
spec 7776 7802 7777
spec 7801 306 7803
= 7645 7802
= 7623 0
imp 7806 7642
spec 99 7645 484
spec 7807 7802 7808
= 0 7780
mulS 295 8
law 7811
refl 7802
law 7813
subst 7810 7802 7645 7812 7814
mp 7805 7809 7815
mp 7789 7804 7816
= 5200 298
imp 7818 83
all 7819
imp 7820 83
= 6694 4353
imp 7822 83
all 7823
imp 7824 83
* 4353 8
= 7795 7826
imp 7827 83
all 7828
imp 7829 83
imp 2841 7830
imp 7825 7831
= 7453 5128
imp 7833 83
all 7834
imp 7835 83
* 5128 20
+ 7837 0
* 5128 8
= 7838 7839
imp 7840 83
all 7841
imp 7842 83
imp 97 7843
imp 7836 7844
all 7845
+ 7718 0
= 7847 101
imp 7848 83
all 7849
imp 7850 83
* 7718 20
+ 7852 0
= 7853 137
imp 7854 83
all 7855
imp 7856 83
imp 97 7857
imp 7851 7858
all 7859
all 7860
spec 146 295 484
spec 7861 295 7862
spec 7846 9 7863
spec 7832 0 7864
spec 86 295 484
mp 7821 7865 7866
mp 166 7867 484
mp 7785 7817 7868
mp 7752 7779 7869
= 307 307
spec 7746 20 484
refl 307
law 7873
mp 7871 7872 7874
intro 7875
mp 7748 7870 7876
mp 7628 7743 7877
mp 7582 7622 7878
= 307 304
= 7573 0
imp 7881 7597
spec 99 307 484
spec 7882 304 7883
= 0 7564
refl 304
law 7886
subst 7885 304 297 484 7887
subst 7881 297 304 7888 484
mp 7880 7884 7889
mp 7578 7879 7890
mp 7570 7571 7891
intro 7892
mp 4230 4232 484
mp 166 7893 7894
intro 7895
dne 7896
intro 7897
intro 7898
intro 7899
gen 7900
gen 7901
gen 7902
gen 7903
gen 7904
gen 7905
mp 317 7562 7906
intro 7907
imp 5245 83
spec 190 0 484
spec 189 8 7910
imp 110 83
imp 7912 397
spec 186 8 484
spec 7913 0 7914
mp 180 7915 484
mp 184 7911 7916
imp 340 110
spec 99 8 484
spec 7918 0 7919
subst 5245 0 8 484 5247
mp 93 7920 7921
mp 97 484 7922
intro 7923
mp 7909 7917 7924
intro 7925
gen 7926
gen 7927
mp 294 7908 7928
intro 7929
= 231 116
imp 7931 83
imp 230 7932
imp 7933 83
imp 7934 83
all 7935
imp 7936 83
imp 7937 83
all 7938
imp 7939 83
imp 200 7940
spec 243 8 484
spec 7941 0 7942
spec 6851 0 6852
spec 91 0 484
mp 91 7944 7945
subst 171 1 0 484 2715
mp 171 484 7947
intro 7948
mp 6849 7946 7949
mp 200 7943 7950
imp 6955 83
imp 6832 171
imp 338 83
all 7954
imp 7955 83
imp 6831 7956
imp 7957 83
imp 7953 7958
imp 7959 83
imp 7960 83
all 7961
imp 7962 83
spec 7961 8 484
imp 261 7110
imp 338 7021
all 7966
imp 7120 7048
all 7968
all 7969
spec 272 101 484
spec 7970 20 7971
spec 7967 8 7972
spec 7965 0 7973
mp 235 7974 484
mp 268 7964 7975
intro 7976
mp 7963 484 7977
intro 7978
gen 7979
mp 237 484 7980
intro 7981
dne 7982
mp 7952 484 7983
intro 7984
gen 7985
mp 240 7951 7986
intro 7987
dne 7988
mp 285 484 7989
intro 7990
imp 171 2709
* 8 1
+ 7993 0
= 7994 20
imp 7995 83
imp 291 7996
imp 7997 83
imp 7998 83
all 7999
imp 8000 83
imp 200 8001
imp 8002 83
imp 7992 8003
imp 8004 83
spec 283 1 484
intro 2715
mp 7992 484 8007
imp 200 6849
spec 169 1 484
spec 8009 0 8010
mp 200 8011 484
subst 5245 0 1 484 5247
mp 2060 8012 8013
intro 8014
dne 8015
intro 8016
mp 8002 8008 8017
intro 8018
mp 8005 8006 8019
intro 8020
mp 285 484 8021
intro 8022
mp 172 7991 8023
intro 8024
dne 8025
gen 8026
gen 8027
mp 287 7930 8028
intro 8029
spec 8009 20 8010
= 196 148
imp 8032 83
all 8033
imp 8034 83
imp 166 200
imp 8035 8036
spec 7317 173 7318
spec 8037 20 8038
spec 7321 0 7322
mp 91 8040 7945
mp 206 8039 8041
mp 230 484 484
intro 8043
intro 8044
mp 234 484 8045
intro 8046
dne 8047
mp 230 8042 8048
mp 251 8031 8049
subst 352 20 1 484 6132
mp 6896 8050 8051
intro 8052
dne 8053
intro 8054
mp 247 484 8055
spec 262 0 484
mp 235 8057 484
intro 8058
intro 8059
mp 265 8056 8060
intro 8061
intro 8062
gen 8063
gen 8064
gen 8065
gen 8066
mp 273 8030 8067
intro 8068
spec 201 0 484
mp 200 8070 484
imp 6949 83
all 8072
imp 8073 83
imp 6962 83
all 8075
imp 8076 83
subst 380 8 173 484 2873
= 10 148
imp 8079 83
all 8080
imp 8081 83
+ 7380 8
= 8083 116
imp 8084 83
all 8085
imp 8086 83
imp 8087 83
imp 8082 8088
imp 8089 83
imp 8090 83
all 8091
spec 225 0 484
spec 224 20 8093
= 10 295
imp 8095 83
all 8096
imp 8097 83
+ 7391 0
= 8099 297
imp 8100 83
imp 8098 8101
imp 8102 83
imp 8103 83
all 8104
imp 8105 83
imp 8106 83
all 8107
imp 8108 83
= 10 298
imp 8110 83
all 8111
imp 8112 83
+ 303 0
= 8114 443
imp 8115 83
imp 8113 8116
imp 8117 83
imp 8118 83
all 8119
imp 8120 83
imp 8121 83
all 8122
imp 8123 83
spec 8122 0 484
= 149 208
imp 8126 83
all 8127
imp 8128 83
imp 8129 8085
imp 8130 83
spec 8104 8 484
mp 8129 484 484
mp 8084 8133 484
intro 8134
mp 8131 8132 8135
intro 8136
mp 8106 8125 8137
intro 8138
mp 8124 484 8139
intro 8140
gen 8141
mp 8086 484 8142
intro 8143
dne 8144
intro 8145
mp 8087 484 484
intro 8147
intro 8148
mp 8089 484 8149
intro 8150
dne 8151
mp 8087 8146 8152
intro 8153
mp 8082 484 484
intro 8155
intro 8156
mp 8089 484 8157
intro 8158
dne 8159
mp 8082 8154 8160
intro 8161
mp 8090 8162 484
mp 8109 484 8163
intro 8164
gen 8165
mp 8092 8094 8166
intro 8167
dne 8168
subst 8077 173 8 8078 8169
mp 8074 484 8170
intro 8171
gen 8172
mp 176 8071 8173
intro 8174
dne 8175
intro 8176
gen 8177
gen 8178
mp 244 8069 8179
intro 8180
= 214 148
imp 8182 83
all 8183
imp 8184 83
imp 8185 83
imp 212 8186
imp 8187 83
imp 8188 83
all 8189
imp 8190 83
imp 224 8191
all 8192
= 8083 1
imp 8194 83
all 8195
imp 8196 83
imp 8197 83
imp 8082 8198
imp 8199 83
imp 8200 83
all 8201
imp 8202 83
ind 224
+ 58 1
= 8205 1
imp 8206 83
all 8207
imp 8208 83
imp 8209 83
imp 206 8210
imp 8211 83
spec 8201 1 484
spec 206 0 484
mp 206 484 8214
* 173 1
+ 8216 1
= 8217 1
spec 8207 1 484
* 9 1
+ 8220 1
= 8221 0
mul0 173
law 8223
add0 8216
law 8225
subst 8222 8216 1 8224 8226
mp 8218 8219 8227
intro 8228
mp 8209 8215 8229
intro 8230
mp 8212 8213 8231
intro 8232
mp 8203 8204 8233
+ 306 8
= 8235 208
imp 8236 83
all 8237
imp 8238 83
imp 8239 83
imp 8098 8240
imp 8241 83
imp 8242 83
all 8243
imp 8244 83
mp 218 484 484
intro 8246
intro 8247
mp 220 484 8248
intro 8249
dne 8250
* 298 0
+ 8252 8
= 8253 295
imp 8254 83
all 8255
imp 8256 83
imp 8257 83
imp 8113 8258
imp 8259 83
imp 8260 83
all 8261
imp 8262 83
= 9 208
imp 8264 83
s 148
+ 8266 0
= 8267 295
imp 8268 83
all 8269
imp 8270 83
+ 306 148
= 8272 208
imp 8273 83
all 8274
imp 8275 83
imp 8276 83
imp 8271 8277
imp 8278 83
spec 8261 9 484
= 149 295
imp 8281 83
all 8282
imp 8283 83
imp 1435 83
s 208
+ 8286 0
= 8287 8
imp 8288 83
all 8289
imp 8290 83
imp 8285 8291
imp 2841 8292
spec 190 9 484
spec 8293 208 8294
mp 8284 8295 484
mp 8265 8296 484
mp 8271 484 8297
+ 213 9
= 8299 148
spec 8274 0 484
+ 303 148
= 8302 0
s 214
+ 303 20
s 8305
= 8306 173
refl 8304
law 8308
subst 8307 214 20 484 8309
addS 213 8
law 8311
subst 8303 8304 148 8310 8312
mp 8300 8301 8313
intro 8314
mp 8276 8298 8315
intro 8316
mp 8279 8280 8317
intro 8318
mp 8263 484 8319
intro 8320
+ 306 1
= 8322 208
imp 8323 83
all 8324
imp 8325 83
imp 8326 83
imp 7308 8327
imp 8328 83
spec 8261 1 484
spec 206 101 484
mp 7308 484 8331
* 208 173
+ 8333 1
= 8334 148
spec 8324 173 484
+ 7802 1
= 8337 0
+ 213 208
= 7645 0
+ 64 0
+ 64 148
= 8341 8342
= 0 295
= 0 148
refl 9
law 8346
subst 8345 9 208 484 8347
refl 208
law 8349
subst 8344 208 9 8348 8350
+ 58 9
refl 8352
law 8353
subst 8343 9 208 8351 8354
subst 8340 8299 148 8313 8355
mulS 208 0
law 8357
add0 8333
law 8359
subst 8338 8333 8339 8358 8360
subst 8338 8339 148 8356 8361
mp 8335 8336 8362
intro 8363
mp 8326 8332 8364
intro 8365
mp 8329 8330 8366
intro 8367
mp 8263 484 8368
intro 8369
mp 8265 8321 8370
intro 8371
dne 8372
mp 8263 484 8373
intro 8374
gen 8375
mp 217 8251 8376
intro 8377
dne 8378
intro 8379
mp 212 484 484
intro 8381
intro 8382
mp 220 484 8383
intro 8384
dne 8385
mp 212 8380 8386
mp 8245 484 8387
intro 8388
gen 8389
mp 223 484 8390
intro 8391
dne 8392
intro 8393
gen 8394
mp 8193 8234 8395
gen 8396
mp 226 8181 8397
intro 8398
gen 8041
mp 207 8399 8400
intro 8401
spec 178 0 484
mp 172 8403 8015
intro 8404
gen 8405
mp 202 8402 8406
intro 8407
= 149 20
imp 8409 83
all 8410
imp 8411 83
spec 161 8 484
= 318 20
imp 8414 83
all 8415
imp 8416 83
imp 97 2841
imp 8417 8418
= 296 20
imp 8420 83
all 8421
imp 8422 83
imp 97 7312
imp 8423 8424
all 8425
spec 114 9 484
spec 8426 0 8427
spec 8419 8 8428
imp 341 2841
imp 110 8430
spec 190 8 484
spec 8431 0 8432
mp 97 8433 484
mp 167 8434 484
mp 166 8429 8435
mp 184 8436 484
mp 8412 8413 8437
intro 8438
dne 8439
intro 8440
intro 8441
gen 8442
gen 8443
mp 195 8408 8444
intro 8445
mp 172 8403 484
spec 479 0 484
+ 295 8
= 8449 0
= 0 122
refl 124
law 8452
subst 8451 124 20 484 8453
subst 352 20 124 8454 6132
= 8449 117
+ 54 6143
+ 101 173
+ 116 9
= 0 8459
= 8459 0
+ 101 196
+ 116 1523
= 8463 0
+ 54 102
+ 54 2842
= 8466 196
= 117 6293
spec 18 101 484
spec 8468 0 8469
refl 8465
law 8471
subst 8467 102 6143 8470 8472
+ 116 196
+ 54 117
= 8474 8475
+ 297 11
+ 8 2793
= 8477 8478
all 8479
spec 37 101 484
spec 8480 54 8481
spec 8476 0 8482
subst 8464 8465 8457 8473 8483
= 8459 117
refl 8458
law 8486
subst 8485 173 196 6612 8487
subst 8461 8462 8457 8484 8488
subst 8460 8458 8457 8489 8487
+ 925 0
+ 4586 8
= 8492 0
+ 4586 0
= 8494 8475
+ 1523 0
+ 54 11
= 8496 8497
all 8498
spec 26 54 484
spec 8499 101 8500
spec 8495 0 8501
subst 8493 8465 8457 8473 8502
= 8449 16
+ 101 54
spec 8468 54 8469
= 0 485
= 485 0
s 1824
s 3485
= 8510 173
refl 8509
law 8512
subst 8511 1824 101 1826 8513
addS 101 1
law 8515
subst 8508 8509 208 8514 8516
refl 8505
law 8518
subst 8507 8505 208 8517 8519
subst 4570 8505 925 8506 8520
refl 318
law 8522
subst 8504 208 925 8521 8523
subst 8450 8491 8457 8503 8524
subst 8450 8457 8458 8490 8525
subst 8456 173 8 8078 8526
subst 8450 124 20 8455 8527
mp 8414 8448 8528
intro 8529
mp 481 484 8530
intro 8531
gen 8532
mp 176 8447 8533
intro 8534
dne 8535
mp 8417 484 8536
intro 8537
= 101 102
= 0 1824
refl 1887
law 8541
subst 8540 1887 20 1889 8542
subst 8539 1 0 8013 8543
subst 959 28 8 484 8544
mp 40 484 8545
intro 8546
dne 8547
mp 8417 484 8548
intro 8549
mp 172 8538 8550
intro 8551
dne 8552
mp 8417 484 8553
intro 8554
gen 8555
mp 96 484 8556
intro 8557
dne 8558
intro 8559
intro 8560
gen 8561
gen 8562
mp 191 8446 8563
intro 8564
imp 166 83
= 11 148
imp 8567 83
all 8568
imp 8569 83
imp 8566 8570
all 8571
imp 186 8572
all 8573
imp 91 83
= 11 1
imp 8576 83
all 8577
imp 8578 83
imp 8575 8579
all 8580
ind 186
mp 91 484 7945
intro 8583
dne 8584
intro 8585
gen 8586
mp 8581 8582 8587
= 28 208
imp 8589 83
all 8590
imp 8591 83
= 11 295
imp 8593 83
all 8594
imp 8595 83
spec 155 0 484
spec 154 20 8597
imp 529 6313
spec 8599 0 484
imp 528 7340
spec 155 20 484
spec 8601 0 8602
mp 110 8603 484
subst 7312 173 8 8078 8604
mp 8417 484 8605
intro 8606
mp 7912 8600 8607
mp 397 8598 8608
subst 8596 173 8 8078 8609
mp 8592 484 8610
intro 8611
gen 8612
mp 176 8447 8613
intro 8614
dne 8615
mp 8570 484 8616
intro 8617
= 11 208
imp 8619 83
all 8620
imp 8621 83
spec 91 9 484
subst 8622 1 0 8013 8623
mp 8570 484 8624
intro 8625
mp 172 8618 8626
intro 8627
dne 8628
intro 8629
gen 8630
intro 8631
gen 8632
mp 8574 8588 8633
mp 187 8565 8634
intro 8635
= 173 1
imp 8637 83
= 9 173
imp 8639 83
all 8640
imp 8641 83
imp 8638 8642
imp 178 8643
all 8644
imp 2709 83
= 1 173
imp 8647 83
all 8648
imp 8649 83
imp 8646 8650
ind 178
mp 2709 484 2715
intro 8653
dne 8654
intro 8655
mp 8651 8652 8656
= 173 173
spec 8640 0 484
refl 173
law 8660
mp 8658 8659 8661
intro 8662
intro 8663
intro 8664
gen 8665
mp 8645 8657 8666
mp 179 8636 8667
intro 8668
mp 166 8429 484
spec 99 0 484
spec 98 8 8671
subst 380 8 0 484 2873
mp 5245 8672 8673
mp 184 8670 8674
mp 8412 8413 8675
intro 8676
intro 8677
gen 8678
gen 8679
mp 170 8669 8680
intro 8681
nz 0
law 8683
+ 8 173
= 8685 1773
= 593 2
= 9 1
imp 8687 8688
+ 0 148
= 8690 16
= 148 8
imp 8691 8692
all 8693
spec 49 173 484
spec 8694 1 8695
spec 8689 8 8696
+ 20 9
= 8698 0
+ 148 8
= 8700 0
= 0 1887
refl 1773
law 8703
subst 8702 1773 8 1775 8704
subst 8701 8 1773 8705 484
+ 54 16
= 0 8700
+ 1524 8
= 8709 0
+ 54 21
= 8711 196
spec 7074 0 7075
refl 8497
law 8714
subst 8712 11 16 8713 8715
+ 1524 0
+ 54 28
= 8717 8718
spec 8499 8 8500
spec 8719 0 8720
subst 8710 8497 8707 8716 8721
= 8700 16
spec 7074 54 7075
+ 20 54
= 0 8725
= 8725 0
s 1887
= 8728 173
refl 6601
law 8730
subst 8729 1773 8 1775 8731
addS 8 1
law 8733
subst 8727 6601 9 8732 8734
refl 6597
law 8736
subst 8726 6597 9 8735 8737
subst 1435 6597 1523 8724 8738
refl 10
law 8740
subst 8723 9 1523 8739 8741
subst 8701 8496 8707 8722 8742
subst 8708 10 8707 8743 8741
+ 8 196
+ 20 1523
= 8746 0
+ 20 196
= 8748 8718
+ 101 11
+ 8 102
= 8750 8751
all 8752
spec 37 8 484
spec 8753 54 8754
spec 8749 0 8755
subst 8747 8497 8707 8716 8756
= 8698 28
refl 8685
law 8759
subst 8758 173 196 6612 8760
subst 8699 8745 8707 8757 8761
subst 8699 8707 10 8744 8762
subst 8699 10 1773 8706 8763
mp 8686 8697 8764
mp 8637 8684 8765
mp 83 484 8766
intro 8767
gen 8768
mp 159 484 8769
intro 8770
dne 8771
intro 8772
gen 8773
mp 162 8682 8774
intro 8775
spec 7362 0 484
+ 208 8
= 8778 173
= 0 124
refl 28
law 8781
subst 8780 28 8 484 8782
subst 380 8 28 8783 2873
= 8778 0
+ 54 45
s 28
s 124
= 0 8788
= 8788 0
+ 45 54
+ 8 101
+ 8792 54
= 8793 0
+ 0 1524
= 8745 8497
spec 37 0 484
spec 36 54 8797
spec 8796 20 8798
+ 0 8725
+ 8 8505
= 8801 11
= 102 6143
spec 18 20 484
spec 8803 54 8804
refl 8800
law 8806
subst 8802 8725 1524 8805 8807
+ 8792 0
= 8809 8751
spec 26 0 484
spec 25 20 8811
spec 8810 54 8812
subst 8794 8800 8795 8808 8813
subst 8794 8795 8786 8799 8814
s 45
= 0 8793
+ 45 1
s 8818
+ 8792 1
s 8820
= 8821 173
add0 45
law 8823
refl 8819
law 8825
subst 8822 8818 45 8824 8826
addS 45 1
law 8828
subst 8794 8819 8816 8827 8829
refl 8791
law 8831
subst 8817 8791 8816 8830 8832
= 8788 173
spec 8803 0 8804
refl 8787
law 8836
subst 8834 28 45 8835 8837
subst 8790 8816 8791 8833 8838
subst 8790 8791 8786 8815 8839
subst 8789 8787 8786 8840 8837
+ 925 8
= 8842 0
+ 54 124
= 8844 196
refl 8718
law 8846
subst 8845 28 45 8835 8847
= 8491 8465
spec 8499 20 8500
spec 8849 0 8850
subst 8843 8718 8786 8848 8851
= 8778 16
= 0 8505
= 8505 0
= 8509 173
refl 8728
law 8857
subst 8856 1887 20 1889 8858
addS 20 1
law 8860
subst 8855 8728 148 8859 8861
refl 8725
law 8863
subst 8854 8725 148 8862 8864
subst 1440 8725 1524 8805 8865
refl 149
law 8867
subst 8853 148 1524 8866 8868
subst 8785 8717 8786 8852 8869
subst 8785 8786 8787 8841 8870
subst 8779 28 8 8784 8871
mp 150 8777 8872
intro 8873
mp 7364 484 8874
intro 8875
gen 8876
mp 96 484 8877
intro 8878
dne 8879
intro 8880
gen 8881
gen 8882
mp 156 8776 8883
intro 8884
* 297 101
+ 8886 0
= 8887 135
imp 8888 83
all 8889
imp 8890 83
* 443 116
+ 8892 0
= 8893 8886
imp 8894 83
all 8895
imp 8896 83
* 8 101
+ 8898 6646
+ 8886 8899
= 8900 135
spec 8895 8899 484
* 20 116
+ 8903 64
+ 8892 8904
= 8905 7065
= 0 3209
refl 2854
law 8908
subst 8907 2854 116 484 8909
subst 6109 116 2854 8910 7487
* 3209 8
+ 8903 8912
+ 8892 8913
* 3209 0
= 8914 8915
= 0 2842
refl 102
law 8918
subst 8917 102 20 484 8919
subst 352 20 102 8920 6132
= 8914 0
* 101 297
+ 8898 8923
+ 6397 8924
+ 64 8925
* 2854 102
* 3209 2842
= 0 8928
= 8928 0
+ 8 297
* 8931 6143
+ 20 443
+ 8 116
* 8933 8934
= 8935 0
+ 64 8898
+ 6397 8923
+ 8937 8938
* 8 20
+ 8940 8903
* 116 443
+ 6405 8942
+ 8941 8943
= 8944 0
+ 8898 8938
+ 64 8946
+ 8903 8943
+ 8940 8948
+ 8940 0
= 8949 8950
+ 8903 6441
+ 8903 0
+ 6405 8953
= 8952 8954
+ 8923 11
+ 8923 0
+ 8 8957
= 8956 8958
all 8959
spec 37 8898 484
spec 8960 6397 8961
spec 8955 8923 8962
refl 8947
law 8964
subst 8951 8946 8925 8963 8965
+ 8941 0
+ 8940 8953
= 8967 8968
* 20 101
+ 8970 8
+ 8971 0
+ 8970 11
= 8972 8973
all 8974
spec 26 64 484
spec 8975 8898 8976
spec 8969 8938 8977
subst 8945 8947 8926 8966 8978
* 8 6143
* 297 6143
+ 8980 8981
* 20 8934
* 443 8934
+ 8983 8984
= 8985 0
+ 8937 8981
+ 8941 8984
= 8988 8967
= 8984 0
+ 450 8886
+ 6375 8892
= 8992 0
+ 6397 8886
+ 6405 8892
= 8995 6441
spec 6453 101 6454
refl 8994
law 8998
subst 8996 8886 8923 8997 8999
+ 0 8892
= 8992 9001
refl 8991
law 9003
subst 9002 450 6397 6455 9004
subst 8993 8994 8938 9000 9005
* 443 11
+ 6375 448
= 9007 9008
* 674 11
+ 6373 6443
= 9010 9011
all 9012
spec 74 297 484
spec 9013 0 9014
spec 9009 101 9015
subst 8990 8991 8938 9006 9016
refl 8987
law 9018
subst 8989 8981 8938 9017 9019
+ 0 8984
= 8985 9021
= 8983 0
+ 59 8898
+ 69 8903
+ 0 8903
= 9025 9026
= 70 7060
spec 66 8 484
spec 9028 0 9029
refl 9024
law 9031
subst 9027 59 64 9030 9032
* 101 11
+ 137 354
= 9034 9035
all 9036
spec 74 8 484
spec 9037 0 9038
spec 72 101 9039
subst 9023 9024 8937 9033 9040
refl 8982
law 9042
subst 9022 8980 8937 9041 9043
subst 8986 8987 8939 9020 9044
* 8933 0
+ 70 448
= 9046 9047
* 124 0
+ 354 59
= 9049 9050
all 9051
spec 80 8 484
spec 9052 297 9053
spec 9048 6143 9054
subst 8936 8982 8939 9045 9055
subst 8936 8939 8926 8979 9056
* 8931 102
* 8933 2842
= 9059 9046
refl 9058
law 9061
subst 9060 102 6143 8470 9062
* 0 2842
= 8928 9064
+ 0 443
= 4152 9066
spec 18 297 484
spec 9067 8 9068
refl 8927
law 9070
subst 9065 2854 8931 9069 9071
subst 8930 9058 8932 9063 9072
subst 8930 8932 8926 9057 9073
subst 8929 8927 8926 9074 9071
+ 6397 8898
+ 64 9076
+ 8923 9077
+ 6405 8903
+ 8940 9079
+ 8942 9080
= 9081 0
+ 8923 9076
+ 64 9083
+ 8942 9079
+ 8940 9085
= 9086 8950
= 9085 0
+ 8923 8898
+ 6397 9089
+ 8942 8903
+ 6405 9091
= 9092 6441
+ 8942 0
+ 0 8942
= 9094 9095
spec 18 8923 484
spec 9096 8898 9097
refl 9090
law 9099
subst 9093 9089 8924 9098 9100
+ 8942 6441
+ 6405 9094
= 9102 9103
* 297 674
+ 9105 11
+ 9105 0
+ 8 9107
= 9106 9108
all 9109
spec 37 8923 484
spec 9110 6397 9111
spec 9104 8898 9112
subst 9088 9090 8925 9101 9113
refl 9084
law 9115
subst 9087 9083 8925 9114 9116
+ 8942 8950
+ 8940 9094
= 9118 9119
spec 9110 64 9111
spec 9120 9076 9121
subst 9082 9084 8926 9117 9122
* 2854 0
+ 8898 9124
+ 8923 9125
+ 8942 8913
= 9127 9094
= 8913 0
+ 64 6397
+ 8898 9130
+ 8940 6405
+ 8903 9132
= 9133 0
+ 8898 6397
+ 64 9135
+ 8903 6405
+ 8940 9137
= 9138 8950
= 8953 9026
spec 18 8898 484
spec 9140 6397 9141
refl 9136
law 9143
subst 9139 9135 9076 9142 9144
+ 8903 8950
= 9146 8968
spec 8960 64 8961
spec 9147 6397 9148
subst 9134 9136 9077 9145 9149
= 8913 8953
= 8912 0
* 8931 0
* 8933 8
= 9154 0
+ 59 450
+ 69 6375
= 9157 0
+ 64 450
+ 8940 6375
= 9160 8950
refl 9159
law 9162
subst 9161 450 6397 6455 9163
+ 0 6375
= 9157 9165
refl 9156
law 9167
subst 9166 59 64 9030 9168
subst 9158 9159 9130 9164 9169
spec 9048 0 9054
subst 9155 9156 9130 9170 9171
= 8912 64
refl 9124
law 9174
subst 9173 2854 8931 9069 9175
subst 9152 9153 9130 9172 9176
refl 9125
law 9178
subst 9151 9124 9130 9177 9179
subst 9129 9131 9077 9150 9180
refl 9126
law 9182
subst 9128 9125 9077 9181 9183
+ 0 8913
= 8914 9185
+ 8886 9125
refl 9187
law 9188
subst 9186 8886 8923 8997 9189
subst 8922 9126 9078 9184 9190
subst 8922 9078 8926 9123 9191
subst 8922 8926 8927 9075 9192
subst 8916 102 20 8921 9193
subst 8906 2854 116 8911 9194
mp 8901 8902 9195
intro 9196
mp 8897 484 9197
intro 9198
gen 9199
mp 105 484 9200
intro 9201
dne 9202
mp 8891 484 9203
intro 9204
gen 9205
mp 120 484 9206
intro 9207
dne 9208
intro 9209
intro 9210
gen 9211
gen 9212
gen 9213
gen 9214
mp 147 8885 9215
intro 9216
+ 577 0
= 9218 122
imp 9219 83
all 9220
imp 9221 83
+ 5281 0
= 9223 577
imp 9224 83
all 9225
imp 9226 83
+ 577 11
= 9228 122
spec 9225 11 484
+ 5281 21
= 9231 6143
= 9231 4157
= 9231 0
+ 101 297
+ 8 9235
+ 0 9236
+ 2854 102
+ 3209 2842
= 0 9239
= 9239 0
+ 8931 6143
+ 8933 8934
= 9243 0
+ 0 9235
+ 8 9245
spec 8753 0 8754
spec 35 9235 9247
+ 297 6143
+ 8 9249
+ 443 8934
+ 20 9251
= 9252 28
= 9251 0
+ 0 577
+ 8 5281
= 9256 11
spec 9067 101 9068
refl 9255
law 9259
subst 9257 577 9235 9258 9260
+ 674 11
+ 8 4166
= 9262 9263
all 9264
spec 37 297 484
spec 9265 0 9266
spec 6521 101 9267
subst 9254 9255 9245 9261 9268
refl 9250
law 9270
subst 9253 9249 9245 9269 9271
+ 8933 0
+ 20 4152
= 9273 9274
+ 124 0
= 9276 8750
all 9277
spec 26 8 484
spec 9278 297 9279
spec 9275 6143 9280
subst 9244 9250 9246 9272 9281
subst 9244 9246 9237 9248 9282
+ 8931 102
+ 8933 2842
= 9285 9273
refl 9284
law 9287
subst 9286 102 6143 8470 9288
+ 0 2842
= 9239 9290
refl 9238
law 9292
subst 9291 2854 8931 9069 9293
subst 9241 9284 9242 9289 9294
subst 9241 9242 9237 9283 9295
subst 9240 9238 9237 9296 9293
+ 9235 16
+ 116 443
+ 9299 6616
= 9300 0
+ 0 8931
+ 101 9302
+ 8 8933
+ 116 9304
= 9305 0
+ 101 8931
+ 0 9307
+ 116 8933
+ 8 9309
= 9310 11
+ 116 28
+ 20 117
= 9312 9313
spec 8480 8 8481
spec 9314 297 9315
refl 9308
law 9317
subst 9311 9307 9236 9316 9318
+ 116 11
+ 8 117
= 9320 9321
spec 8480 0 8481
spec 9322 8931 9323
subst 9306 9308 9237 9319 9324
+ 297 16
+ 101 9326
+ 443 6616
+ 116 9328
= 9329 117
= 9328 0
+ 0 2854
+ 8 3209
= 9333 11
refl 9332
law 9335
subst 9334 2854 8931 9069 9336
spec 6521 8 9267
subst 9331 9332 9302 9337 9338
refl 9327
law 9340
subst 9330 9326 9302 9339 9341
+ 9299 0
+ 116 4152
= 9343 9344
+ 2854 0
= 9346 8477
all 9347
spec 26 101 484
spec 9348 297 9349
spec 9345 16 9350
subst 9301 9327 9303 9342 9351
subst 9301 9303 9237 9325 9352
+ 9235 11
+ 9299 21
= 9355 9343
refl 9354
law 9357
subst 9356 11 16 8713 9358
+ 0 21
= 9231 9360
refl 9228
law 9362
subst 9361 577 9235 9258 9363
subst 9234 9354 9298 9359 9364
subst 9234 9298 9237 9353 9365
subst 9234 9237 9238 9297 9366
subst 9233 102 20 8921 9367
subst 9232 2854 116 8911 9368
mp 9229 9230 9369
intro 9370
mp 9227 484 9371
intro 9372
gen 9373
mp 105 484 9374
intro 9375
dne 9376
mp 9222 484 9377
intro 9378
gen 9379
mp 120 484 9380
intro 9381
dne 9382
intro 9383
intro 9384
gen 9385
gen 9386
gen 9387
gen 9388
mp 134 9217 9389
intro 9390
= 9320 20
spec 5223 11 484
+ 297 21
= 9394 0
= 9394 16
= 0 2665
refl 2842
law 9398
subst 9397 2842 101 484 9399
subst 6075 101 2842 9400 6284
+ 0 8934
+ 2842 0
+ 2665 8
= 0 9404
= 9404 0
+ 8934 0
+ 20 297
+ 9408 8
= 9409 0
+ 8 6293
spec 35 116 9247
+ 20 2854
= 9413 28
spec 6152 0 6153
refl 9321
law 9416
subst 9414 117 6293 9415 9417
+ 9408 0
+ 20 2793
= 9419 9420
spec 9278 116 9279
spec 9421 0 9422
subst 9410 9321 9411 9418 9423
subst 9410 9411 9402 9412 9424
= 9404 16
spec 6152 8 6153
refl 9403
law 9428
subst 9426 2842 8934 9427 9429
subst 9406 9407 9402 9425 9430
subst 9405 9403 9402 9431 9429
+ 116 16
+ 297 6616
= 9434 0
+ 8 2665
= 9436 11
refl 9290
law 9438
subst 9437 2842 8934 9427 9439
spec 6522 0 6523
spec 8479 8 9441
subst 9435 9290 9402 9440 9442
= 9394 2793
refl 9320
law 9445
subst 9444 11 16 8713 9446
subst 9395 9433 9402 9443 9447
subst 9395 9402 9403 9432 9448
subst 9396 2842 101 9401 9449
subst 9395 102 20 8921 9450
mp 9392 9393 9451
intro 9452
mp 5225 484 9453
intro 9454
gen 9455
mp 105 484 9456
intro 9457
dne 9458
mp 2782 484 9459
intro 9460
gen 9461
mp 105 484 9462
intro 9463
dne 9464
intro 9465
intro 9466
gen 9467
gen 9468
gen 9469
mp 115 9391 9470
intro 9471
= 1773 0
spec 95 1 484
= 1887 0
subst 9475 8 0 484 1775
mp 9473 9474 9476
intro 9477
intro 9478
gen 9479
gen 9480
mp 100 9472 9481
intro 9482
spec 89 0 484
mp 6 9484 6579
intro 9485
gen 9486
mp 92 9483 9487
intro 9488
spec 84 1 484
mp 3 9490 1452
intro 9491
gen 9492
mp 87 9489 9493
intro 9494
* 426 8
= 9496 0
* 0 21
* 8 426
= 9499 0
+ 7060 64
+ 8898 8940
= 9502 0
+ 70 64
+ 137 8940
= 9505 6386
spec 66 0 484
spec 65 8 9507
refl 9504
law 9509
subst 9506 64 59 9508 9510
+ 0 8940
= 9502 9512
spec 65 20 9507
refl 9501
law 9515
subst 9513 7060 70 9514 9516
subst 9503 9504 77 9511 9517
* 8 102
+ 8898 59
= 9519 9520
spec 74 0 484
spec 73 20 9522
spec 9521 8 9523
subst 9500 9501 77 9518 9524
* 426 0
* 0 426
= 9526 9527
spec 66 21 484
spec 9528 0 9529
subst 9497 9498 77 9525 9530
gen 9531
gen 9532
gen 9533
mp 81 9495 9534
intro 9535
* 20 8685
* 20 173
+ 69 9538
= 9537 9539
imp 72 9540
all 9541
* 8 2
+ 59 7993
= 9543 9544
ind 72
* 20 1773
= 9547 0
= 69 0
+ 59 1
+ 69 1
= 9551 231
* 20 1
= 0 9553
mul0 8
law 9555
refl 7993
law 9557
subst 9554 7993 1 9556 9558
refl 9550
law 9560
subst 9552 1 7993 9559 9561
= 0 9551
add0 59
law 9564
subst 9563 9550 59 9565 9561
subst 9549 9550 9544 9562 9566
= 9547 70
refl 9543
law 9569
subst 9568 2 0 1452 9570
subst 9548 59 9544 9567 9571
mp 9545 9546 9572
* 101 8698
= 9574 0
* 20 12
s 21
* 101 9577
= 9578 0
+ 68 20
* 101 21
+ 9581 101
= 9582 0
+ 71 20
+ 256 137
+ 9585 101
= 9586 0
+ 70 20
+ 69 9588
+ 137 101
+ 256 9590
= 9591 257
* 101 9
= 0 9593
mulS 20 0
law 9595
refl 9538
law 9597
subst 9594 9538 9588 9596 9598
refl 9589
law 9600
subst 9592 9588 9538 9599 9601
+ 9585 0
+ 256 6386
= 9603 9604
+ 7192 0
+ 323 11
= 9606 9607
all 9608
spec 26 69 484
spec 9609 70 9610
spec 9605 20 9611
subst 9587 9589 9539 9602 9612
= 9582 6143
refl 9580
law 9615
subst 9614 68 71 484 9616
subst 9583 9584 9539 9613 9617
mulS 20 11
law 9619
subst 9579 9580 9539 9618 9620
= 9574 354
addS 8 0
law 9623
refl 9537
law 9625
subst 9622 8685 12 9624 9626
subst 9575 9576 9539 9621 9627
intro 9628
gen 9629
mp 9542 9573 9630
gen 9631
gen 9632
mp 75 9536 9633
intro 9634
* 8 173
* 173 8
= 9636 9637
imp 65 9638
all 9639
= 6149 51
ind 65
= 7993 0
= 0 619
refl 51
law 9645
subst 9644 51 1 1794 9646
mul0 0
law 9648
subst 9643 1 51 9647 9649
mp 9641 9642 9650
* 20 9
= 9652 0
+ 59 8
+ 69 20
= 9655 0
+ 64 8
* 9 20
= 0 9658
spec 62 0 484
spec 61 8 9660
refl 9637
law 9662
subst 9659 9637 9657 9661 9663
= 9655 45
refl 9654
law 9666
subst 9665 59 64 484 9667
subst 9656 9657 9637 9664 9668
mulS 8 0
law 9670
subst 9653 9654 9637 9669 9671
intro 9672
gen 9673
mp 9640 9651 9674
gen 9675
mp 67 9635 9676
intro 9677
* 9 173
+ 9636 173
= 9679 9680
imp 61 9681
all 9682
+ 6149 1
= 8216 9684
ind 61
= 8220 0
+ 7993 1
= 0 9688
add0 6149
law 9690
refl 9684
law 9692
subst 9689 9684 6149 9691 9693
= 0 7993
refl 6149
law 9696
subst 9695 6149 1 9649 9697
subst 2060 6149 9684 9694 9698
subst 9687 1 9684 9699 8224
mp 9685 9686 9700
* 148 9
= 9702 0
+ 7377 148
= 9704 0
+ 60 9
+ 69 8
+ 9707 148
= 9708 0
+ 60 8
s 9710
+ 9707 20
s 9712
= 9713 0
+ 9654 0
s 9715
+ 9655 8
s 9717
= 9718 0
+ 9654 173
+ 9655 9
= 9721 593
= 0 9652
refl 9636
law 9724
subst 9723 9636 9654 9671 9725
refl 9720
law 9727
subst 9722 9654 9636 9726 9728
= 0 9721
addS 9654 0
law 9731
subst 9730 9720 9716 9732 9728
subst 9719 9720 9680 9729 9733
= 9713 173
+ 9707 0
+ 231 8
= 9736 9737
+ 7141 0
+ 257 8
= 9739 9740
all 9741
spec 32 59 484
spec 9742 0 9743
spec 9738 8 9744
refl 9711
law 9746
subst 9735 9710 9715 9745 9747
subst 9714 9716 9680 9734 9748
addS 60 8
law 9750
subst 9709 9711 9680 9749 9751
= 9704 8690
subst 9753 58 60 484 8354
subst 9705 9706 9680 9752 9754
mulS 9 0
law 9756
subst 9703 8352 9680 9755 9757
intro 9758
gen 9759
mp 9683 9701 9760
gen 9761
mp 63 9678 9762
intro 9763
* 54 173
= 9765 173
imp 56 9766
all 9767
* 54 1
= 9769 1
ind 56
mul0 54
law 9772
mp 9770 9771 9773
* 54 9
= 9775 0
+ 605 54
= 9777 0
s 3411
+ 605 1
s 9780
= 9781 0
s 55
s 605
= 9784 173
refl 9783
law 9786
subst 9785 55 0 484 9787
= 9781 173
add0 55
law 9790
refl 9779
law 9792
subst 9789 3411 55 9791 9793
subst 9782 9783 173 9788 9794
addS 55 1
law 9796
subst 9778 9779 173 9795 9797
mulS 54 0
law 9799
subst 9776 3164 173 9798 9800
intro 9801
gen 9802
mp 9768 9774 9803
mp 57 9764 9804
intro 9805
* 1 173
= 9807 1
imp 52 9808
all 9809
* 1 1
= 9811 1
ind 52
mul0 1
law 9814
mp 9812 9813 9815
* 1 9
= 9817 0
+ 619 1
= 9819 0
add0 51
law 9821
subst 9820 51 1 484 9822
mulS 1 0
law 9824
subst 9818 908 1 9823 9825
intro 9826
gen 9827
mp 9810 9816 9828
mp 53 9806 9829
intro 9830
= 102 28
imp 9832 6655
= 117 11
imp 9834 2659
all 9835
spec 43 20 484
spec 9836 8 9837
spec 9833 0 9838
= 8792 0
spec 17 8 6595
subst 9840 16 11 9841 484
subst 2585 45 11 9842 8835
mp 39 9839 9843
intro 9844
gen 9845
gen 9846
gen 9847
mp 50 9831 9848
intro 9849
+ 20 173
= 9851 8685
imp 9852 40
imp 41 9853
all 9854
= 1773 2
imp 9856 93
ind 41
subst 9475 2 0 1452 484
subst 340 1773 0 9859 8705
intro 9860
mp 9857 9858 9861
= 8787 12
inj 28 11
law 9864
+ 101 9
= 9866 0
subst 9867 8685 12 9624 484
= 0 9866
addS 20 0
law 9870
refl 9851
law 9872
subst 9869 9851 8787 9871 9873
subst 8790 9851 12 9868 9874
mp 9863 9865 9875
mp 39 484 9876
intro 9877
intro 9878
gen 9879
mp 9855 9862 9880
gen 9881
gen 9882
mp 44 9850 9883
intro 9884
+ 101 21
= 9886 0
+ 426 8
= 9888 0
+ 6616 0
+ 6617 0
+ 20 102
= 9891 9892
spec 9278 20 9279
spec 9893 0 9894
= 9888 16
spec 8803 8 8804
refl 22
law 9898
subst 9896 21 6616 9897 9899
subst 9889 9890 34 9895 9900
= 0 9888
+ 101 28
= 2853 9903
= 9403 9320
all 9905
spec 26 20 484
spec 9906 8 9907
spec 9904 0 9908
subst 9902 22 23 9909 9899
subst 9887 22 34 9901 9910
gen 9911
gen 9912
gen 9913
mp 38 9885 9914
intro 9915
+ 20 16
= 0 533
spec 9906 0 9907
spec 9277 8 9919
refl 29
law 9921
subst 9918 29 9917 9920 9922
= 9886 102
refl 23
law 9925
subst 9924 11 16 8713 9926
subst 9887 9917 29 9923 9927
subst 9889 23 29 9928 9909
gen 9929
gen 9930
gen 9931
mp 33 9916 9932
intro 9933
+ 21 173
+ 20 8685
= 9935 9936
imp 24 9937
all 9938
+ 11 1
+ 8 2
= 9940 9941
ind 24
+ 21 1
= 9944 0
= 21 28
= 0 1773
refl 2
law 9948
subst 9947 2 0 1452 9949
refl 11
law 9951
subst 9946 0 2 9950 9952
add0 11
law 9954
subst 9945 11 9941 9953 9955
mp 9942 9943 9956
+ 426 9
= 9958 0
s 22
s 9888
= 9961 0
s 23
s 9886
= 9964 0
+ 20 12
+ 101 9577
= 9967 102
= 0 8698
subst 9969 8685 12 9624 8760
refl 9966
law 9971
subst 9968 12 8685 9970 9972
= 0 9967
addS 20 11
law 9975
subst 9974 9966 9963 9976 9972
subst 9965 9966 9936 9973 9977
= 9961 173
refl 9960
law 9980
subst 9979 22 23 484 9981
subst 9962 9963 9936 9978 9982
addS 21 0
law 9984
subst 9959 9960 9936 9983 9985
intro 9986
gen 9987
mp 9939 9957 9988
gen 9989
gen 9990
mp 27 9934 9991
intro 9992
+ 173 8
= 8685 9994
imp 17 9995
all 9996
= 2 5
ind 17
= 0 1767
refl 5
law 10001
subst 10000 5 0 6579 10002
subst 9473 0 5 10003 1452
mp 9998 9999 10004
= 9577 0
s 16
+ 9 20
= 0 10008
spec 14 0 484
spec 13 8 10010
refl 9994
law 10012
subst 10009 9994 10007 10011 10013
= 9577 173
refl 12
law 10016
subst 10015 11 16 484 10017
subst 10006 10007 9994 10014 10018
subst 8699 12 9994 10019 9624
intro 10020
gen 10021
mp 9997 10005 10022
gen 10023
mp 19 9993 10024
intro 10025
+ 9 173
s 8685
= 10027 10028
imp 13 10029
all 10030
+ 173 1
= 10032 6600
ind 13
+ 9 1
= 10035 0
subst 8639 0 2 9950 8661
add0 173
law 10038
subst 10036 173 6600 10037 10039
mp 10033 10034 10040
+ 148 9
= 10042 0
s 10
s 8700
= 10045 0
s 12
s 9577
= 10048 173
refl 10047
law 10050
subst 10049 12 8685 9970 10051
= 10045 173
refl 10044
law 10054
subst 10053 10 12 484 10055
subst 10046 10047 10028 10052 10056
addS 9 0
law 10058
subst 10043 10044 10028 10057 10059
intro 10060
gen 10061
mp 10031 10041 10062
gen 10063
mp 15 10026 10064
intro 10065
+ 1 173
= 10067 173
imp 6 10068
all 10069
ind 6
mp 906 10071 1458
+ 1 9
= 10073 0
s 5
s 1767
= 10076 173
refl 10075
law 10078
subst 10077 5 0 484 10079
addS 1 0
law 10081
subst 10074 10075 173 10080 10082
intro 10083
gen 10084
mp 10070 10072 10085
mp 7 10066 10086
intro 10087
gen 1452
mp 4 10088 10089"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n3) = n1))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n4) = n2))))) → ((∃ n5 : Nat, ((n1 + n5) = n0)) → ((∃ n5 : Nat, ((n2 + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))))) :=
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
