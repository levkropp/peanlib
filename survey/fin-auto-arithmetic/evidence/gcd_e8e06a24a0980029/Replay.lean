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
+ 6 9
= 58 11
imp 59 14
all 60
imp 61 14
s 0
+ 63 9
= 64 6
imp 65 14
all 66
imp 67 14
= 20 5
imp 69 14
all 70
imp 71 14
imp 68 72
imp 62 73
imp 57 74
imp 37 75
all 76
all 77
all 78
all 79
all 80"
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
+ 116 54
= 478 1
imp 479 402
= 196 467
imp 481 83
all 482
imp 483 83
= 149 467
imp 485 83
all 486
imp 487 83
* 467 0
+ 489 20
= 490 116
imp 491 83
all 492
imp 493 83
imp 494 83
imp 488 495
imp 496 83
imp 484 497
imp 479 380
= 10 467
imp 500 83
all 501
imp 502 83
+ 489 8
= 504 101
imp 505 83
all 506
imp 507 83
imp 508 83
imp 503 509
imp 510 83
imp 484 511
imp 184 83
hyp
spec 293 0 514
spec 292 8 515
+ 101 116
+ 517 8
+ 518 20
s 519
+ 520 0
= 521 519
imp 522 83
all 523
imp 524 83
+ 20 101
+ 526 0
+ 527 8
spec 161 528 514
+ 295 20
+ 530 101
+ 531 8
+ 532 0
= 533 519
imp 534 83
all 535
imp 536 83
= 521 532
imp 538 83
all 539
imp 540 83
+ 116 297
+ 542 20
+ 543 101
s 544
+ 545 0
+ 298 101
+ 547 116
+ 548 20
= 546 549
imp 550 83
all 551
imp 552 83
+ 549 0
= 554 8
imp 555 83
all 556
imp 557 83
= 546 8
imp 559 83
all 560
imp 561 83
imp 558 562
imp 553 563
+ 297 443
+ 565 101
+ 566 116
s 567
+ 568 0
= 569 20
imp 570 83
all 571
imp 572 83
= 569 8
imp 574 83
all 575
imp 576 83
imp 97 577
imp 573 578
all 579
+ 208 8
+ 581 20
+ 582 0
s 528
spec 114 584 514
spec 580 583 585
spec 564 528 586
+ 584 1
= 588 583
spec 539 1 514
+ 520 1
= 591 0
* 54 8
* 54 20
* 54 101
* 1 116
+ 596 54
+ 595 597
+ 594 598
+ 593 599
+ 55 600
= 0 532
= 532 0
+ 51 600
* 1 8
* 1 101
+ 596 1
+ 606 607
+ 436 608
+ 605 609
+ 55 610
+ 604 611
+ 600 610
= 613 600
+ 1 54
= 615 54
* 54 116
* 1 297
+ 618 54
+ 617 619
+ 595 620
+ 594 621
+ 618 1
+ 596 623
+ 606 624
+ 436 625
+ 622 626
= 627 622
+ 51 622
+ 55 626
+ 629 630
+ 55 622
= 631 632
imp 628 633
imp 616 634
* 54 297
* 1 443
+ 637 54
+ 636 638
+ 617 639
+ 595 640
+ 637 1
+ 618 642
+ 596 643
+ 606 644
+ 641 645
= 646 8
+ 51 641
+ 55 645
+ 648 649
+ 55 8
= 650 651
imp 647 652
imp 616 653
all 654
= 615 20
* 54 443
v n7
* 1 658
+ 659 54
+ 657 660
+ 636 661
+ 617 662
+ 659 1
+ 637 664
+ 618 665
+ 596 666
+ 663 667
= 668 8
+ 51 663
+ 55 667
+ 670 671
= 672 382
imp 669 673
imp 656 674
all 675
all 676
* 54 658
v n8
* 1 679
+ 680 54
+ 678 681
+ 657 682
+ 636 683
+ 684 101
= 685 8
+ 51 684
+ 55 101
+ 687 688
= 689 382
imp 686 690
imp 656 691
all 692
all 693
all 694
+ 51 116
+ 696 688
= 697 382
imp 447 698
imp 656 699
all 700
all 701
all 702
all 703
+ 1 297
= 705 20
+ 696 451
= 707 382
imp 447 708
imp 706 709
all 710
all 711
all 712
all 713
all 714
spec 461 1 514
spec 715 54 716
spec 704 600 717
spec 695 610 718
spec 677 54 719
spec 655 600 720
spec 635 0 721
spec 6 54 514
mp 616 722 723
+ 599 609
= 725 599
+ 54 1
= 727 54
+ 621 625
= 729 621
+ 55 621
+ 51 625
+ 731 732
= 733 731
imp 730 734
imp 728 735
+ 640 644
= 737 8
+ 55 640
+ 51 644
+ 739 740
= 741 651
imp 738 742
imp 728 743
all 744
= 727 20
+ 662 666
= 747 8
+ 55 662
+ 51 666
+ 749 750
= 751 382
imp 748 752
imp 746 753
all 754
all 755
+ 683 101
= 757 8
+ 55 683
+ 51 101
+ 759 760
= 761 382
imp 758 762
imp 746 763
all 764
all 765
all 766
+ 55 116
+ 768 760
= 769 382
imp 447 770
imp 746 771
all 772
all 773
all 774
all 775
+ 54 297
= 777 20
+ 768 451
= 779 382
imp 447 780
imp 778 781
all 782
all 783
all 784
all 785
all 786
spec 461 54 514
spec 787 1 788
spec 776 599 789
spec 767 609 790
spec 756 54 791
spec 745 599 792
spec 736 8 793
spec 3 54 514
mp 728 794 795
+ 598 608
= 797 598
+ 620 624
= 799 620
+ 55 620
+ 51 624
+ 801 802
= 803 801
imp 800 804
imp 728 805
+ 639 643
= 807 8
+ 55 639
+ 51 643
+ 809 810
= 811 651
imp 808 812
imp 728 813
all 814
+ 661 665
= 816 8
+ 55 661
+ 51 665
+ 818 819
= 820 382
imp 817 821
imp 746 822
all 823
all 824
+ 682 101
= 826 8
+ 55 682
+ 828 760
= 829 382
imp 827 830
imp 746 831
all 832
all 833
all 834
spec 776 598 789
spec 835 608 836
spec 825 54 837
spec 815 598 838
spec 806 20 839
mp 728 840 795
+ 597 607
= 842 597
+ 619 623
= 844 619
+ 55 619
+ 51 623
+ 846 847
= 848 846
imp 845 849
imp 728 850
+ 638 642
= 852 8
+ 55 638
+ 51 642
+ 854 855
= 856 651
imp 853 857
imp 728 858
all 859
+ 660 664
= 861 8
+ 55 660
+ 51 664
+ 863 864
= 865 382
imp 862 866
imp 746 867
all 868
all 869
+ 681 101
= 871 8
+ 55 681
+ 873 760
= 874 382
imp 872 875
imp 746 876
all 877
all 878
all 879
spec 776 597 789
spec 880 607 881
spec 870 54 882
spec 860 597 883
spec 851 101 884
mp 728 885 795
+ 1 1
= 887 1
+ 51 54
+ 51 1
+ 889 890
= 891 889
imp 728 892
imp 888 893
= 727 8
+ 51 8
= 891 896
imp 895 897
imp 888 898
all 899
= 887 20
= 891 382
imp 895 902
imp 901 903
all 904
all 905
+ 54 101
= 907 8
+ 889 760
= 909 382
imp 908 910
imp 901 911
all 912
all 913
all 914
+ 696 760
= 916 382
imp 447 917
imp 901 918
all 919
all 920
all 921
all 922
spec 715 1 716
spec 923 54 924
spec 915 1 925
spec 906 1 926
spec 900 54 927
spec 894 116 928
spec 3 1 514
mp 888 929 930
mp 728 931 795
mp 843 886 932
mp 798 841 933
mp 726 796 934
mp 614 724 935
= 0 611
= 582 604
+ 605 622
= 531 939
+ 939 0
= 532 941
imp 93 942
imp 940 943
= 548 8
= 549 11
imp 340 946
imp 945 947
all 948
s 443
+ 950 116
+ 951 297
= 952 8
+ 952 20
= 954 11
imp 340 955
imp 953 956
all 957
all 958
spec 432 582 514
spec 959 0 960
spec 949 604 961
spec 944 611 962
= 531 0
+ 436 598
+ 593 965
+ 51 966
+ 594 608
+ 605 968
+ 51 969
+ 967 970
+ 966 969
= 972 600
+ 606 620
+ 594 974
+ 595 624
+ 436 976
+ 975 977
= 978 622
+ 51 975
+ 51 977
+ 980 981
= 982 629
imp 979 983
imp 888 984
+ 596 639
+ 595 986
+ 617 643
+ 606 988
+ 987 989
= 990 8
+ 51 987
+ 51 989
+ 992 993
= 994 896
imp 991 995
imp 888 996
all 997
+ 618 661
+ 617 999
+ 636 665
+ 596 1001
+ 1000 1002
= 1003 8
+ 51 1000
+ 51 1002
+ 1005 1006
= 1007 382
imp 1004 1008
imp 901 1009
all 1010
all 1011
+ 637 682
+ 636 1013
+ 1014 101
= 1015 8
+ 51 1014
+ 1017 760
= 1018 382
imp 1016 1019
imp 901 1020
all 1021
all 1022
all 1023
spec 923 966 924
spec 1024 969 1025
spec 1012 1 1026
spec 998 600 1027
spec 985 0 1028
mp 888 1029 930
+ 965 968
= 1031 599
+ 974 976
= 1033 621
+ 55 974
+ 51 976
+ 1035 1036
= 1037 731
imp 1034 1038
imp 728 1039
+ 986 988
= 1041 8
+ 55 986
+ 51 988
+ 1043 1044
= 1045 651
imp 1042 1046
imp 728 1047
all 1048
+ 999 1001
= 1050 8
+ 55 999
+ 51 1001
+ 1052 1053
= 1054 382
imp 1051 1055
imp 746 1056
all 1057
all 1058
+ 1013 101
= 1060 8
+ 55 1013
+ 1062 760
= 1063 382
imp 1061 1064
imp 746 1065
all 1066
all 1067
all 1068
spec 776 965 789
spec 1069 968 1070
spec 1059 54 1071
spec 1049 599 1072
spec 1040 8 1073
mp 728 1074 795
+ 51 620
+ 55 624
+ 1076 1077
= 1078 801
imp 800 1079
imp 616 1080
+ 51 639
+ 55 643
+ 1082 1083
= 1084 651
imp 808 1085
imp 616 1086
all 1087
+ 51 661
+ 55 665
+ 1089 1090
= 1091 382
imp 817 1092
imp 656 1093
all 1094
all 1095
+ 51 682
+ 1097 688
= 1098 382
imp 827 1099
imp 656 1100
all 1101
all 1102
all 1103
spec 704 598 717
spec 1104 608 1105
spec 1096 54 1106
spec 1088 598 1107
spec 1081 20 1108
mp 616 1109 723
mp 798 1110 933
mp 1032 1075 1111
mp 973 1030 1112
= 20 970
= 581 967
+ 605 975
= 530 1116
= 101 0
+ 1116 0
= 531 1119
imp 1118 1120
imp 1117 1121
= 547 8
= 116 0
= 548 11
imp 1124 1125
imp 1123 1126
all 1127
= 951 8
+ 951 20
= 1130 11
imp 340 1131
imp 1129 1132
all 1133
all 1134
spec 432 581 514
spec 1135 20 1136
spec 1128 967 1137
spec 1122 970 1138
= 530 0
+ 605 965
+ 51 1141
+ 593 609
+ 51 1143
+ 1142 1144
+ 1141 1143
= 1146 966
+ 436 974
+ 594 625
+ 1148 1149
= 1150 975
+ 51 1148
+ 51 1149
+ 1152 1153
= 1154 980
imp 1151 1155
imp 888 1156
+ 606 986
+ 595 644
+ 1158 1159
= 1160 8
+ 51 1158
+ 51 1159
+ 1162 1163
= 1164 896
imp 1161 1165
imp 888 1166
all 1167
+ 596 999
+ 617 666
+ 1169 1170
= 1171 8
+ 51 1169
+ 51 1170
+ 1173 1174
= 1175 382
imp 1172 1176
imp 901 1177
all 1178
all 1179
+ 618 1013
+ 1181 101
= 1182 8
+ 51 1181
+ 1184 760
= 1185 382
imp 1183 1186
imp 901 1187
all 1188
all 1189
all 1190
spec 923 1141 924
spec 1191 1143 1192
spec 1180 1 1193
spec 1168 966 1194
spec 1157 0 1195
mp 888 1196 930
+ 965 609
= 1198 965
+ 974 625
= 1200 974
+ 51 974
+ 55 625
+ 1202 1203
= 1204 1035
imp 1201 1205
imp 616 1206
+ 986 644
= 1208 8
+ 51 986
+ 55 644
+ 1210 1211
= 1212 651
imp 1209 1213
imp 616 1214
all 1215
+ 999 666
= 1217 8
+ 51 999
+ 55 666
+ 1219 1220
= 1221 382
imp 1218 1222
imp 656 1223
all 1224
all 1225
+ 51 1013
+ 1227 688
= 1228 382
imp 1061 1229
imp 656 1230
all 1231
all 1232
all 1233
spec 704 965 717
spec 1234 609 1235
spec 1226 54 1236
spec 1216 965 1237
spec 1207 8 1238
mp 616 1239 723
+ 1076 802
= 1241 1076
imp 800 1242
imp 888 1243
+ 1082 810
= 1245 896
imp 808 1246
imp 888 1247
all 1248
+ 1089 819
= 1250 382
imp 817 1251
imp 901 1252
all 1253
all 1254
+ 1097 760
= 1256 382
imp 827 1257
imp 901 1258
all 1259
all 1260
all 1261
spec 923 598 924
spec 1262 608 1263
spec 1255 1 1264
spec 1249 598 1265
spec 1244 20 1266
mp 888 1267 930
mp 798 1268 933
mp 1199 1240 1269
mp 1147 1197 1270
= 8 1144
= 208 1142
+ 605 1148
= 295 1274
+ 1274 0
= 530 1276
imp 340 1277
imp 1275 1278
= 298 8
= 547 11
imp 1118 1281
imp 1280 1282
all 1283
= 950 8
+ 950 20
= 1286 11
imp 340 1287
imp 1285 1288
all 1289
all 1290
spec 432 208 514
spec 1291 8 1292
spec 1284 1142 1293
spec 1279 1144 1294
= 295 0
+ 54 116
= 1297 0
+ 606 597
+ 436 1299
+ 605 1300
+ 51 1301
+ 595 607
+ 436 1303
+ 605 1304
+ 51 1305
+ 1302 1306
+ 1301 1305
= 1308 1141
+ 596 619
+ 606 1310
+ 436 1311
+ 617 623
+ 606 1313
+ 436 1314
+ 1312 1315
= 1316 1148
+ 51 1312
+ 51 1315
+ 1318 1319
= 1320 1152
imp 1317 1321
imp 888 1322
+ 618 638
+ 596 1324
+ 606 1325
+ 636 642
+ 596 1327
+ 606 1328
+ 1326 1329
= 1330 8
+ 51 1326
+ 51 1329
+ 1332 1333
= 1334 896
imp 1331 1335
imp 888 1336
all 1337
+ 637 660
+ 618 1339
+ 596 1340
+ 657 664
+ 618 1342
+ 596 1343
+ 1341 1344
= 1345 8
+ 51 1341
+ 51 1344
+ 1347 1348
= 1349 382
imp 1346 1350
imp 901 1351
all 1352
all 1353
+ 659 681
+ 637 1355
+ 618 1356
+ 1357 101
= 1358 8
+ 51 1357
+ 1360 760
= 1361 382
imp 1359 1362
imp 901 1363
all 1364
all 1365
all 1366
spec 923 1301 924
spec 1367 1305 1368
spec 1354 1 1369
spec 1338 1141 1370
spec 1323 0 1371
mp 888 1372 930
+ 1300 1304
= 1374 965
+ 1311 1314
= 1376 974
+ 51 1311
+ 51 1314
+ 1378 1379
= 1380 1202
imp 1377 1381
imp 888 1382
+ 1325 1328
= 1384 8
+ 51 1325
+ 51 1328
+ 1386 1387
= 1388 896
imp 1385 1389
imp 888 1390
all 1391
+ 1340 1343
= 1393 8
+ 51 1340
+ 51 1343
+ 1395 1396
= 1397 382
imp 1394 1398
imp 901 1399
all 1400
all 1401
+ 1356 101
= 1403 8
+ 51 1356
+ 1405 760
= 1406 382
imp 1404 1407
imp 901 1408
all 1409
all 1410
all 1411
spec 923 1300 924
spec 1412 1304 1413
spec 1402 1 1414
spec 1392 965 1415
spec 1383 8 1416
mp 888 1417 930
+ 1299 1303
= 1419 598
+ 1310 1313
= 1421 620
+ 51 1310
+ 51 1313
+ 1423 1424
= 1425 1076
imp 1422 1426
imp 888 1427
+ 1324 1327
= 1429 8
+ 51 1324
+ 51 1327
+ 1431 1432
= 1433 896
imp 1430 1434
imp 888 1435
all 1436
+ 1339 1342
= 1438 8
+ 51 1339
+ 51 1342
+ 1440 1441
= 1442 382
imp 1439 1443
imp 901 1444
all 1445
all 1446
+ 1355 101
= 1448 8
+ 51 1355
+ 1450 760
= 1451 382
imp 1449 1452
imp 901 1453
all 1454
all 1455
all 1456
spec 923 1299 924
spec 1457 1303 1458
spec 1447 1 1459
spec 1437 598 1460
spec 1428 20 1461
mp 888 1462 930
+ 51 619
+ 55 623
+ 1464 1465
= 1466 846
imp 845 1467
imp 616 1468
+ 51 638
+ 55 642
+ 1470 1471
= 1472 651
imp 853 1473
imp 616 1474
all 1475
+ 51 660
+ 55 664
+ 1477 1478
= 1479 382
imp 862 1480
imp 656 1481
all 1482
all 1483
+ 51 681
+ 1485 688
= 1486 382
imp 872 1487
imp 656 1488
all 1489
all 1490
all 1491
spec 704 597 717
spec 1492 607 1493
spec 1484 54 1494
spec 1476 597 1495
spec 1469 101 1496
mp 616 1497 723
mp 843 1498 932
mp 1420 1463 1499
mp 1375 1418 1500
mp 1309 1373 1501
= 101 1306
= 54 1302
+ 605 1312
= 54 1505
+ 1505 0
= 1297 1507
imp 1124 1508
imp 1506 1509
= 54 8
= 297 0
= 777 11
imp 1512 1513
imp 1511 1514
all 1515
+ 54 20
= 1517 11
imp 340 1518
imp 1511 1519
all 1520
all 1521
spec 432 54 514
spec 1522 101 1523
spec 1516 1302 1524
spec 1510 1306 1525
= 54 1301
= 54 0
+ 605 0
= 54 1529
imp 1528 1530
spec 441 0 514
spec 440 54 1532
spec 1531 1301 1533
= 54 1300
= 54 437
imp 1528 1536
+ 606 0
= 8 1538
imp 93 1539
all 1540
spec 441 8 514
spec 1541 54 1542
spec 1537 1300 1543
= 54 1299
= 54 1538
imp 1528 1546
+ 596 0
= 8 1548
imp 93 1549
all 1550
spec 441 20 514
spec 1551 54 1552
spec 1547 1299 1553
= 54 597
= 54 1548
imp 1528 1556
+ 618 0
= 8 1558
imp 93 1559
all 1560
spec 441 101 514
spec 1561 54 1562
spec 1557 597 1563
= 54 54
= 54 1558
imp 1528 1566
+ 637 0
= 8 1568
imp 93 1569
all 1570
spec 441 116 514
spec 1571 54 1572
spec 1567 54 1573
refl 54
law 1575
mp 1565 1574 1576
mp 1555 1564 1577
mp 1545 1554 1578
mp 1535 1544 1579
mp 1527 1534 1580
mp 1504 1526 1581
+ 605 1315
= 0 1583
= 1583 0
+ 1 101
spec 6 101 514
+ 1 1305
+ 1 1315
= 1589 5
= 1315 0
+ 1 1304
+ 1 1314
= 1593 5
= 1314 0
+ 1 1303
+ 1 1313
= 1597 5
= 1313 0
+ 101 1
add0 101
law 1601
+ 101 607
+ 116 623
= 1604 117
= 623 0
add0 1
law 1607
= 623 2
spec 52 116 514
refl 607
law 1611
subst 1609 596 1 1610 1612
subst 1606 887 1 1608 1613
refl 1603
law 1615
subst 1605 607 1 1614 1616
+ 0 623
= 1313 1618
spec 56 101 514
refl 1303
law 1621
subst 1619 595 101 1620 1622
subst 1599 1603 1600 1617 1623
subst 1599 1600 101 1602 1624
refl 1596
law 1626
subst 1598 1303 101 1625 1627
+ 0 1313
= 1314 1629
spec 52 20 514
refl 1304
law 1632
subst 1630 436 1 1631 1633
subst 1595 1596 1586 1628 1634
subst 1595 1586 101 1587 1635
refl 1592
law 1637
subst 1594 1304 101 1636 1638
+ 0 1314
= 1315 1640
spec 52 8 514
refl 1305
law 1643
subst 1641 605 1 1642 1644
subst 1591 1592 1586 1639 1645
subst 1591 1586 101 1587 1646
refl 1588
law 1648
subst 1590 1305 101 1647 1649
+ 0 1315
= 1583 1651
spec 52 0 514
refl 1306
law 1654
subst 1652 51 1 1653 1655
subst 1585 1588 1586 1650 1656
subst 1585 1586 101 1587 1657
subst 1584 1306 101 1658 1655
mp 1503 1582 1659
subst 1298 1307 1142 1502 1660
spec 434 101 514
subst 1296 907 1142 1661 1662
mp 1273 1295 1663
+ 605 1149
= 0 1665
= 1665 0
+ 1 8
spec 6 8 514
+ 1 1143
+ 1 1149
= 1671 5
= 1149 0
+ 8 1
add0 8
law 1675
+ 8 609
+ 20 625
= 1678 28
= 625 0
+ 1 608
+ 1 624
= 1682 5
= 624 0
+ 1 607
+ 1 623
= 1686 5
refl 1685
law 1688
subst 1687 607 1 1614 1689
= 624 1618
spec 52 101 514
refl 608
law 1693
subst 1691 606 1 1692 1694
subst 1684 1685 887 1690 1695
subst 1684 887 1 1608 1696
refl 1681
law 1698
subst 1683 608 1 1697 1699
+ 0 624
= 625 1701
refl 609
law 1703
subst 1702 436 1 1631 1704
subst 1680 1681 887 1700 1705
subst 1680 887 1 1608 1706
refl 1677
law 1708
subst 1679 609 1 1707 1709
+ 0 625
= 1149 1711
spec 56 8 514
refl 1143
law 1714
subst 1712 593 8 1713 1715
subst 1673 1677 1674 1710 1716
subst 1673 1674 8 1676 1717
refl 1670
law 1719
subst 1672 1143 8 1718 1720
+ 0 1149
= 1665 1722
refl 1144
law 1724
subst 1723 51 1 1653 1725
subst 1667 1670 1668 1721 1726
subst 1667 1668 8 1669 1727
subst 1666 1144 8 1728 1725
mp 1272 1664 1729
subst 1140 1145 967 1271 1730
mp 1115 1139 1731
+ 605 977
= 0 1733
= 1733 0
+ 1 20
spec 6 20 514
+ 1 969
+ 1 977
= 1739 5
= 977 0
+ 1 968
+ 1 976
= 1743 5
= 976 0
+ 20 1
add0 20
law 1747
+ 20 608
+ 101 624
= 1750 102
refl 1749
law 1752
subst 1751 608 1 1697 1753
= 976 1701
spec 56 20 514
refl 968
law 1757
subst 1755 594 20 1756 1758
subst 1745 1749 1746 1754 1759
subst 1745 1746 20 1748 1760
refl 1742
law 1762
subst 1744 968 20 1761 1763
+ 0 976
= 977 1765
refl 969
law 1767
subst 1766 605 1 1642 1768
subst 1741 1742 1736 1764 1769
subst 1741 1736 20 1737 1770
refl 1738
law 1772
subst 1740 969 20 1771 1773
+ 0 977
= 1733 1775
refl 970
law 1777
subst 1776 51 1 1653 1778
subst 1735 1738 1736 1774 1779
subst 1735 1736 20 1737 1780
subst 1734 970 20 1781 1778
mp 1114 1732 1782
subst 964 971 604 1113 1783
mp 938 963 1784
+ 593 626
= 0 1786
= 1786 0
add0 0
law 1789
+ 0 610
+ 8 626
= 1792 11
= 626 0
+ 1 609
+ 1 625
= 1796 5
refl 1795
law 1798
subst 1797 609 1 1707 1799
= 626 1711
refl 610
law 1802
subst 1801 605 1 1642 1803
subst 1794 1795 887 1800 1804
subst 1794 887 1 1608 1805
refl 1791
law 1807
subst 1793 610 1 1806 1808
+ 0 626
= 1786 1810
spec 56 0 514
refl 611
law 1813
subst 1811 55 0 1812 1814
subst 1788 1791 2 1809 1815
subst 1788 2 0 1790 1816
subst 1787 611 0 1817 1814
mp 937 1785 1818
subst 603 612 601 936 1819
refl 583
law 1821
subst 602 583 601 1820 1822
+ 51 610
+ 601 1824
+ 51 626
+ 632 1826
= 1827 632
imp 628 1828
imp 728 1829
+ 55 641
+ 51 645
+ 1831 1832
= 1833 651
imp 647 1834
imp 728 1835
all 1836
+ 55 663
+ 51 667
+ 1838 1839
= 1840 382
imp 669 1841
imp 746 1842
all 1843
all 1844
+ 55 684
+ 1846 760
= 1847 382
imp 686 1848
imp 746 1849
all 1850
all 1851
all 1852
spec 776 600 789
spec 1853 610 1854
spec 1845 54 1855
spec 1837 600 1856
spec 1830 0 1857
mp 728 1858 795
mp 614 1859 935
= 1 1824
= 584 601
+ 593 622
= 520 1863
= 1 0
+ 1863 0
= 591 1866
imp 1865 1867
imp 1864 1868
= 545 8
+ 545 1
= 1871 11
imp 1865 1872
imp 1870 1873
all 1874
= 568 8
+ 568 20
= 1877 11
imp 340 1878
imp 1876 1879
all 1880
all 1881
spec 432 584 514
spec 1882 1 1883
spec 1875 601 1884
spec 1869 1824 1885
= 520 0
+ 54 528
+ 54 519
= 1889 0
+ 594 1303
+ 593 1891
+ 55 1892
+ 1302 1893
+ 1301 1892
= 1895 600
+ 595 1313
+ 594 1897
+ 1312 1898
= 1899 622
+ 55 1898
+ 1318 1901
= 1902 632
imp 1900 1903
imp 616 1904
+ 617 1327
+ 595 1906
+ 1326 1907
= 1908 8
+ 55 1907
+ 1332 1910
= 1911 651
imp 1909 1912
imp 616 1913
all 1914
+ 636 1342
+ 617 1916
+ 1341 1917
= 1918 8
+ 55 1917
+ 1347 1920
= 1921 382
imp 1919 1922
imp 656 1923
all 1924
all 1925
+ 1360 688
= 1927 382
imp 1359 1928
imp 656 1929
all 1930
all 1931
all 1932
spec 704 1301 717
spec 1933 1892 1934
spec 1926 54 1935
spec 1915 600 1936
spec 1905 0 1937
mp 616 1938 723
+ 1300 1891
= 1940 599
+ 1311 1897
= 1942 621
+ 55 1897
+ 1378 1944
= 1945 731
imp 1943 1946
imp 616 1947
+ 1325 1906
= 1949 8
+ 55 1906
+ 1386 1951
= 1952 651
imp 1950 1953
imp 616 1954
all 1955
+ 1340 1916
= 1957 8
+ 55 1916
+ 1395 1959
= 1960 382
imp 1958 1961
imp 656 1962
all 1963
all 1964
+ 1405 688
= 1966 382
imp 1404 1967
imp 656 1968
all 1969
all 1970
all 1971
spec 704 1300 717
spec 1972 1891 1973
spec 1965 54 1974
spec 1956 599 1975
spec 1948 8 1976
mp 616 1977 723
+ 55 1313
+ 1423 1979
= 1980 801
imp 1422 1981
imp 616 1982
+ 55 1327
+ 1431 1984
= 1985 651
imp 1430 1986
imp 616 1987
all 1988
+ 55 1342
+ 1440 1990
= 1991 382
imp 1439 1992
imp 656 1993
all 1994
all 1995
+ 1450 688
= 1997 382
imp 1449 1998
imp 656 1999
all 2000
all 2001
all 2002
spec 704 1299 717
spec 2003 1303 2004
spec 1996 54 2005
spec 1989 598 2006
spec 1983 20 2007
mp 616 2008 723
mp 1420 2009 1499
mp 1941 1978 2010
mp 1896 1939 2011
= 528 1893
= 519 0
= 1889 1507
imp 2014 2015
imp 1506 2016
= 544 0
+ 54 544
= 2019 11
imp 2018 2020
imp 1511 2021
all 2022
spec 1522 528 1523
spec 2023 1302 2024
spec 2017 1893 2025
mp 1504 2026 1581
+ 605 1891
+ 55 2028
+ 2029 1144
+ 2028 1143
= 2031 1892
+ 436 1897
+ 2033 1149
= 2034 1898
+ 55 2033
+ 2036 1153
= 2037 1901
imp 2035 2038
imp 728 2039
+ 606 1906
+ 2041 1159
= 2042 8
+ 55 2041
+ 2044 1163
= 2045 651
imp 2043 2046
imp 728 2047
all 2048
+ 596 1916
+ 2050 1170
= 2051 8
+ 55 2050
+ 2053 1174
= 2054 382
imp 2052 2055
imp 746 2056
all 2057
all 2058
+ 680 1
+ 678 2060
+ 657 2061
+ 618 2062
+ 2063 101
= 2064 8
+ 55 2063
+ 2066 760
= 2067 382
imp 2065 2068
imp 746 2069
all 2070
all 2071
all 2072
spec 776 2028 789
spec 2073 1143 2074
spec 2059 54 2075
spec 2049 1892 2076
spec 2040 0 2077
mp 728 2078 795
+ 1891 609
= 2080 1891
+ 1897 625
= 2082 1897
+ 51 1897
+ 2084 1203
= 2085 1944
imp 2083 2086
imp 616 2087
+ 1906 644
= 2089 8
+ 51 1906
+ 2091 1211
= 2092 651
imp 2090 2093
imp 616 2094
all 2095
+ 1916 666
= 2097 8
+ 51 1916
+ 2099 1220
= 2100 382
imp 2098 2101
imp 656 2102
all 2103
all 2104
+ 2062 101
= 2106 8
+ 51 2062
+ 2108 688
= 2109 382
imp 2107 2110
imp 656 2111
all 2112
all 2113
all 2114
spec 704 1891 717
spec 2115 609 2116
spec 2105 54 2117
spec 2096 1891 2118
spec 2088 8 2119
mp 616 2120 723
+ 1303 608
= 2122 1303
+ 1313 624
= 2124 1313
+ 1979 802
= 2126 1979
imp 2125 2127
imp 728 2128
+ 1327 643
= 2130 8
+ 1984 810
= 2132 651
imp 2131 2133
imp 728 2134
all 2135
+ 1342 665
= 2137 8
+ 1990 819
= 2139 382
imp 2138 2140
imp 746 2141
all 2142
all 2143
+ 2061 101
= 2145 8
+ 55 2061
+ 2147 760
= 2148 382
imp 2146 2149
imp 746 2150
all 2151
all 2152
all 2153
spec 776 1303 789
spec 2154 608 2155
spec 2144 54 2156
spec 2136 1303 2157
spec 2129 20 2158
mp 728 2159 795
+ 607 607
= 2161 607
+ 623 623
= 2163 623
+ 1465 847
= 2165 1465
imp 2164 2166
imp 728 2167
+ 642 642
= 2169 8
+ 1471 855
= 2171 651
imp 2170 2172
imp 728 2173
all 2174
+ 664 664
= 2176 8
+ 1478 864
= 2178 382
imp 2177 2179
imp 746 2180
all 2181
all 2182
+ 2060 101
= 2184 8
+ 55 2060
+ 2186 760
= 2187 382
imp 2185 2188
imp 746 2189
all 2190
all 2191
all 2192
spec 776 607 789
spec 2193 607 2194
spec 2183 54 2195
spec 2175 607 2196
spec 2168 101 2197
mp 728 2198 795
+ 890 890
= 2200 890
imp 888 2201
imp 888 2202
= 887 8
= 2200 896
imp 2204 2205
imp 888 2206
all 2207
= 2200 382
imp 2204 2209
imp 901 2210
all 2211
all 2212
= 1586 8
+ 890 760
= 2215 382
imp 2214 2216
imp 901 2217
all 2218
all 2219
all 2220
spec 923 1 924
spec 2221 1 2222
spec 2213 1 2223
spec 2208 1 2224
spec 2203 116 2225
mp 888 2226 930
mp 888 2227 930
mp 2162 2199 2228
mp 2123 2160 2229
mp 2081 2121 2230
mp 2032 2079 2231
= 527 2029
+ 593 2033
= 518 2234
+ 2234 0
= 519 2236
imp 340 2237
imp 2235 2238
= 543 8
= 544 11
imp 1118 2241
imp 2240 2242
all 2243
= 566 8
+ 566 20
= 2246 11
imp 340 2247
imp 2245 2248
all 2249
all 2250
spec 432 527 514
spec 2251 8 2252
spec 2244 2029 2253
spec 2239 1144 2254
= 518 0
+ 51 2028
+ 2257 611
+ 2028 610
= 2259 2028
+ 2033 626
= 2261 2033
+ 51 2033
+ 2263 630
= 2264 2036
imp 2262 2265
imp 616 2266
+ 2041 645
= 2268 8
+ 51 2041
+ 2270 649
= 2271 651
imp 2269 2272
imp 616 2273
all 2274
+ 2050 667
= 2276 8
+ 51 2050
+ 2278 671
= 2279 382
imp 2277 2280
imp 656 2281
all 2282
all 2283
+ 51 2063
+ 2285 688
= 2286 382
imp 2065 2287
imp 656 2288
all 2289
all 2290
all 2291
spec 704 2028 717
spec 2292 610 2293
spec 2284 54 2294
spec 2275 2028 2295
spec 2267 0 2296
mp 616 2297 723
+ 2084 732
= 2299 2084
imp 2083 2300
imp 888 2301
+ 2091 740
= 2303 896
imp 2090 2304
imp 888 2305
all 2306
+ 2099 750
= 2308 382
imp 2098 2309
imp 901 2310
all 2311
all 2312
+ 2108 760
= 2314 382
imp 2107 2315
imp 901 2316
all 2317
all 2318
all 2319
spec 923 1891 924
spec 2320 609 2321
spec 2313 1 2322
spec 2307 1891 2323
spec 2302 8 2324
mp 888 2325 930
mp 2081 2326 2230
mp 2260 2298 2327
= 526 2257
+ 605 2033
= 517 2330
+ 2330 0
= 518 2332
imp 93 2333
imp 2331 2334
= 542 8
= 543 11
imp 340 2337
imp 2336 2338
all 2339
= 565 8
+ 565 20
= 2342 11
imp 340 2343
imp 2341 2344
all 2345
all 2346
spec 432 526 514
spec 2347 0 2348
spec 2340 2257 2349
spec 2335 611 2350
= 517 0
+ 970 1306
+ 969 1305
= 2354 2028
+ 977 1315
= 2356 2033
+ 981 1319
= 2358 2263
imp 2357 2359
imp 888 2360
+ 989 1329
= 2362 8
+ 993 1333
= 2364 896
imp 2363 2365
imp 888 2366
all 2367
+ 1002 1344
= 2369 8
+ 1006 1348
= 2371 382
imp 2370 2372
imp 901 2373
all 2374
all 2375
+ 659 2060
+ 657 2377
+ 618 2378
+ 2379 101
= 2380 8
+ 51 2379
+ 2382 760
= 2383 382
imp 2381 2384
imp 901 2385
all 2386
all 2387
all 2388
spec 923 969 924
spec 2389 1305 2390
spec 2376 1 2391
spec 2368 2028 2392
spec 2361 0 2393
mp 888 2394 930
+ 968 1304
= 2396 1891
+ 976 1314
= 2398 1897
+ 1036 1379
= 2400 2084
imp 2399 2401
imp 888 2402
+ 988 1328
= 2404 8
+ 1044 1387
= 2406 896
imp 2405 2407
imp 888 2408
all 2409
+ 1001 1343
= 2411 8
+ 1053 1396
= 2413 382
imp 2412 2414
imp 901 2415
all 2416
all 2417
+ 2378 101
= 2419 8
+ 51 2378
+ 2421 760
= 2422 382
imp 2420 2423
imp 901 2424
all 2425
all 2426
all 2427
spec 923 968 924
spec 2428 1304 2429
spec 2418 1 2430
spec 2410 1891 2431
spec 2403 8 2432
mp 888 2433 930
+ 608 1303
= 2435 1303
+ 624 1313
= 2437 1313
+ 1077 1424
= 2439 1979
imp 2438 2440
imp 728 2441
+ 643 1327
= 2443 8
+ 1083 1432
= 2445 651
imp 2444 2446
imp 728 2447
all 2448
+ 665 1342
= 2450 8
+ 1090 1441
= 2452 382
imp 2451 2453
imp 746 2454
all 2455
all 2456
+ 2377 101
= 2458 8
+ 55 2377
+ 2460 760
= 2461 382
imp 2459 2462
imp 746 2463
all 2464
all 2465
all 2466
spec 776 608 789
spec 2467 1303 2468
spec 2457 54 2469
spec 2449 1303 2470
spec 2442 20 2471
mp 728 2472 795
+ 847 1465
= 2474 1465
imp 2164 2475
imp 616 2476
+ 855 1471
= 2478 651
imp 2170 2479
imp 616 2480
all 2481
+ 864 1478
= 2483 382
imp 2177 2484
imp 656 2485
all 2486
all 2487
+ 51 2060
+ 2489 688
= 2490 382
imp 2185 2491
imp 656 2492
all 2493
all 2494
all 2495
spec 704 607 717
spec 2496 607 2497
spec 2488 54 2498
spec 2482 607 2499
spec 2477 101 2500
mp 616 2501 723
mp 2162 2502 2228
mp 2436 2473 2503
mp 2397 2434 2504
mp 2355 2395 2505
= 101 1733
+ 1733 0
= 517 2508
imp 1124 2509
imp 2507 2510
= 116 8
= 542 11
imp 1512 2513
imp 2512 2514
all 2515
= 297 8
+ 297 20
= 2518 11
imp 340 2519
imp 2517 2520
all 2521
all 2522
spec 432 20 514
spec 2523 101 2524
spec 2516 970 2525
spec 2511 1306 2526
mp 1114 2527 1782
mp 1503 2528 1659
subst 2352 2353 2257 2506 2529
mp 2329 2351 2530
mp 937 2531 1818
subst 2256 2258 2029 2328 2532
mp 2233 2255 2533
mp 1272 2534 1729
subst 2014 2030 1893 2232 2535
mp 2013 2027 2536
subst 1890 1894 601 2012 2537
spec 434 528 514
subst 1887 1888 601 2538 2539
mp 1862 1886 2540
= 1 610
= 1 1529
imp 1865 2543
spec 440 1 1532
spec 2544 610 2545
= 1 609
= 1 437
imp 1865 2548
spec 1541 1 1542
spec 2549 609 2550
= 1 608
= 1 1538
imp 1865 2553
spec 1551 1 1552
spec 2554 608 2555
= 1 607
= 1 1548
imp 1865 2558
spec 1561 1 1562
spec 2559 607 2560
= 1 1
= 1 1558
imp 1865 2563
spec 1571 1 1572
spec 2564 1 2565
refl 1
law 2567
mp 2562 2566 2568
mp 2557 2561 2569
mp 2552 2556 2570
mp 2547 2551 2571
mp 2542 2546 2572
mp 1861 2541 2573
subst 592 1825 601 1860 2574
subst 592 601 583 1823 2575
mp 589 590 2576
intro 2577
mp 541 587 2578
+ 531 0
= 2580 518
imp 2581 83
all 2582
imp 2583 83
+ 548 0
= 2585 543
imp 2586 83
all 2587
imp 2588 83
+ 543 8
= 554 2590
imp 2591 83
all 2592
imp 2593 83
imp 97 2594
imp 2589 2595
+ 952 0
= 2597 566
imp 2598 83
all 2599
imp 2600 83
+ 954 0
+ 566 8
= 2602 2603
imp 2604 83
all 2605
imp 2606 83
imp 97 2607
imp 2601 2608
all 2609
s 658
+ 2611 297
+ 2612 443
+ 2613 0
= 2614 101
imp 2615 83
all 2616
imp 2617 83
+ 2613 20
+ 2619 0
= 2620 124
imp 2621 83
all 2622
imp 2623 83
imp 97 2624
imp 2618 2625
all 2626
all 2627
spec 133 582 514
spec 2628 527 2629
spec 2610 0 2630
spec 2596 8 2631
+ 530 0
= 2633 517
imp 2634 83
all 2635
imp 2636 83
+ 547 0
= 2638 542
imp 2639 83
all 2640
imp 2641 83
= 117 8
imp 2643 83
all 2644
imp 2645 83
+ 542 8
= 2585 2647
imp 2648 83
all 2649
imp 2650 83
imp 2646 2651
imp 2642 2652
+ 951 0
= 2654 565
imp 2655 83
all 2656
imp 2657 83
+ 1130 0
+ 565 8
= 2659 2660
imp 2661 83
all 2662
imp 2663 83
imp 97 2664
imp 2658 2665
all 2666
+ 2612 0
= 2668 101
imp 2669 83
all 2670
imp 2671 83
+ 2612 20
+ 2673 0
= 2674 124
imp 2675 83
all 2676
imp 2677 83
imp 97 2678
imp 2672 2679
all 2680
all 2681
spec 133 581 514
spec 2682 526 2683
spec 2667 20 2684
spec 2653 0 2685
= 296 101
imp 2687 83
all 2688
imp 2689 83
+ 298 0
= 2691 116
imp 2692 83
all 2693
imp 2694 83
+ 116 8
= 2638 2696
imp 2697 83
all 2698
imp 2699 83
imp 110 2700
imp 2695 2701
+ 950 0
= 2703 297
imp 2704 83
all 2705
imp 2706 83
+ 1286 0
+ 297 8
= 2708 2709
imp 2710 83
all 2711
imp 2712 83
imp 97 2713
imp 2707 2714
all 2715
+ 2611 0
= 2717 101
imp 2718 83
all 2719
imp 2720 83
+ 2611 20
+ 2722 0
= 2723 124
imp 2724 83
all 2725
imp 2726 83
imp 97 2727
imp 2721 2728
all 2729
all 2730
spec 133 208 514
spec 2731 20 2732
spec 2716 8 2733
spec 2702 101 2734
mp 2690 2735 514
mp 466 2736 514
mp 2637 2686 2737
imp 1118 2646
spec 99 20 514
spec 2739 0 2740
= 0 8
refl 0
law 2743
subst 2742 0 20 514 2744
mp 340 2741 2745
mp 110 2738 2746
mp 2584 2632 2747
mp 184 2748 514
mp 537 2579 2749
mp 525 529 2750
intro 2751
mp 513 516 2752
intro 2753
+ 467 0
= 2755 101
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
+ 443 54
+ 2761 0
= 2762 8
imp 2763 83
all 2764
imp 2765 83
imp 2766 83
= 10 2761
imp 2768 83
all 2769
imp 2770 83
imp 2767 2771
spec 293 478 514
spec 2772 20 2773
+ 297 101
s 2775
+ 2776 0
= 2777 2775
imp 2778 83
all 2779
imp 2780 83
spec 161 122 514
+ 101 467
+ 2783 0
= 2784 2775
imp 2785 83
all 2786
imp 2787 83
= 2777 2783
imp 2789 83
all 2790
imp 2791 83
+ 443 116
s 2793
+ 2794 0
+ 116 2761
= 2795 2796
imp 2797 83
all 2798
imp 2799 83
+ 2796 0
= 2801 8
imp 2802 83
all 2803
imp 2804 83
= 2795 8
imp 2806 83
all 2807
imp 2808 83
imp 2805 2809
imp 2800 2810
+ 658 297
s 2812
+ 2813 0
= 2814 20
imp 2815 83
all 2816
imp 2817 83
= 2814 8
imp 2819 83
all 2820
imp 2821 83
imp 97 2822
imp 2818 2823
all 2824
+ 20 478
s 122
spec 114 2827 514
spec 2825 2826 2828
spec 2811 122 2829
+ 2827 1
= 2831 2826
spec 2790 1 514
+ 2776 1
= 2834 0
+ 617 54
+ 606 2836
+ 594 2837
+ 605 2838
+ 51 2839
= 0 2783
= 2783 0
+ 436 2837
+ 605 2843
+ 51 2844
+ 970 2845
+ 969 2844
= 2847 2839
+ 636 54
+ 596 2849
+ 606 2850
+ 436 2851
+ 977 2852
+ 595 2850
+ 436 2854
= 2853 2855
+ 51 2852
+ 981 2857
+ 51 2855
= 2858 2859
imp 2856 2860
imp 888 2861
+ 657 54
+ 618 2863
+ 596 2864
+ 606 2865
+ 989 2866
= 2867 8
+ 51 2866
+ 993 2869
= 2870 896
imp 2868 2871
imp 888 2872
all 2873
+ 678 54
+ 637 2875
+ 618 2876
+ 596 2877
+ 1002 2878
= 2879 8
+ 51 2878
+ 1006 2881
= 2882 382
imp 2880 2883
imp 901 2884
all 2885
all 2886
spec 2389 2844 2390
spec 2887 1 2888
spec 2874 2839 2889
spec 2862 0 2890
mp 888 2891 930
+ 968 2843
= 2893 2838
+ 976 2851
= 2895 2854
+ 51 2851
+ 1036 2897
+ 51 2854
= 2898 2899
imp 2896 2900
imp 888 2901
+ 988 2865
= 2903 8
+ 51 2865
+ 1044 2905
= 2906 896
imp 2904 2907
imp 888 2908
all 2909
+ 1001 2877
= 2911 8
+ 51 2877
+ 1053 2913
= 2914 382
imp 2912 2915
imp 901 2916
all 2917
all 2918
spec 2428 2843 2429
spec 2919 1 2920
spec 2910 2838 2921
spec 2902 8 2922
mp 888 2923 930
+ 608 2837
= 2925 2837
+ 624 2850
= 2927 2850
+ 51 2850
+ 1077 2929
+ 55 2850
= 2930 2931
imp 2928 2932
imp 728 2933
+ 643 2864
= 2935 8
+ 51 2864
+ 1083 2937
= 2938 651
imp 2936 2939
imp 728 2940
all 2941
+ 665 2876
= 2943 8
+ 51 2876
+ 1090 2945
= 2946 382
imp 2944 2947
imp 746 2948
all 2949
all 2950
spec 2467 2837 2468
spec 2951 54 2952
spec 2942 2837 2953
spec 2934 20 2954
mp 728 2955 795
+ 607 2836
= 2957 2836
+ 623 2849
= 2959 2849
+ 51 2849
+ 847 2961
= 2962 2961
imp 2960 2963
imp 888 2964
+ 642 2863
= 2966 8
+ 51 2863
+ 855 2968
= 2969 896
imp 2967 2970
imp 888 2971
all 2972
+ 664 2875
= 2974 8
+ 51 2875
+ 864 2976
= 2977 382
imp 2975 2978
imp 901 2979
all 2980
all 2981
+ 2489 760
= 2983 382
imp 2185 2984
imp 901 2985
all 2986
all 2987
all 2988
spec 923 607 924
spec 2989 2836 2990
spec 2982 1 2991
spec 2973 2836 2992
spec 2965 101 2993
mp 888 2994 930
+ 55 54
+ 890 2996
= 2997 2996
imp 616 2998
imp 616 2999
= 615 8
= 2997 651
imp 3001 3002
imp 616 3003
all 3004
= 2997 382
imp 3001 3006
imp 656 3007
all 3008
all 3009
+ 890 688
= 3011 382
imp 2214 3012
imp 656 3013
all 3014
all 3015
all 3016
spec 704 1 717
spec 3017 54 3018
spec 3010 54 3019
spec 3005 54 3020
spec 3000 116 3021
mp 616 3022 723
mp 616 3023 723
mp 2958 2995 3024
mp 2926 2956 3025
mp 2894 2924 3026
mp 2848 2892 3027
= 478 2845
= 467 0
= 2783 2508
imp 3030 3031
imp 2507 3032
= 2761 0
= 2796 11
imp 3034 3035
imp 2512 3036
all 3037
spec 2523 478 2524
spec 3038 970 3039
spec 3033 2845 3040
mp 1114 3041 1782
+ 617 1
+ 606 3043
+ 436 3044
+ 605 3045
+ 51 3046
+ 3047 1302
+ 3046 1301
= 3049 2844
+ 636 1
+ 596 3051
+ 606 3052
+ 436 3053
+ 3054 1312
= 3055 2852
+ 51 3054
+ 3057 1318
= 3058 2857
imp 3056 3059
imp 888 3060
+ 657 1
+ 618 3062
+ 596 3063
+ 606 3064
+ 3065 1326
= 3066 8
+ 51 3065
+ 3068 1332
= 3069 896
imp 3067 3070
imp 888 3071
all 3072
+ 678 1
+ 637 3074
+ 618 3075
+ 596 3076
+ 3077 1341
= 3078 8
+ 51 3077
+ 3080 1347
= 3081 382
imp 3079 3082
imp 901 3083
all 3084
all 3085
* 54 679
+ 3087 1
+ 659 3088
+ 637 3089
+ 618 3090
+ 3091 101
= 3092 8
+ 51 3091
+ 3094 760
= 3095 382
imp 3093 3096
imp 901 3097
all 3098
all 3099
all 3100
spec 923 3046 924
spec 3101 1301 3102
spec 3086 1 3103
spec 3073 2844 3104
spec 3061 0 3105
mp 888 3106 930
+ 3045 1300
= 3108 2843
+ 3053 1311
= 3110 2851
+ 51 3053
+ 3112 1378
= 3113 2897
imp 3111 3114
imp 888 3115
+ 3064 1325
= 3117 8
+ 51 3064
+ 3119 1386
= 3120 896
imp 3118 3121
imp 888 3122
all 3123
+ 3076 1340
= 3125 8
+ 51 3076
+ 3127 1395
= 3128 382
imp 3126 3129
imp 901 3130
all 3131
all 3132
+ 3090 101
= 3134 8
+ 51 3090
+ 3136 760
= 3137 382
imp 3135 3138
imp 901 3139
all 3140
all 3141
all 3142
spec 923 3045 924
spec 3143 1300 3144
spec 3133 1 3145
spec 3124 2843 3146
spec 3116 8 3147
mp 888 3148 930
+ 3044 1299
= 3150 2837
+ 3052 1310
= 3152 2850
+ 51 3052
+ 3154 1423
= 3155 2929
imp 3153 3156
imp 888 3157
+ 3063 1324
= 3159 8
+ 51 3063
+ 3161 1431
= 3162 896
imp 3160 3163
imp 888 3164
all 3165
+ 3075 1339
= 3167 8
+ 51 3075
+ 3169 1440
= 3170 382
imp 3168 3171
imp 901 3172
all 3173
all 3174
+ 3089 101
= 3176 8
+ 51 3089
+ 3178 760
= 3179 382
imp 3177 3180
imp 901 3181
all 3182
all 3183
all 3184
spec 923 3044 924
spec 3185 1299 3186
spec 3175 1 3187
spec 3166 2837 3188
spec 3158 20 3189
mp 888 3190 930
+ 3043 597
= 3192 2836
+ 3051 619
= 3194 2849
+ 51 3051
+ 3196 1464
= 3197 2961
imp 3195 3198
imp 888 3199
+ 3062 638
= 3201 8
+ 51 3062
+ 3203 1470
= 3204 896
imp 3202 3205
imp 888 3206
all 3207
+ 3074 660
= 3209 8
+ 51 3074
+ 3211 1477
= 3212 382
imp 3210 3213
imp 901 3214
all 3215
all 3216
+ 3088 101
= 3218 8
+ 51 3088
+ 3220 760
= 3221 382
imp 3219 3222
imp 901 3223
all 3224
all 3225
all 3226
spec 923 3043 924
spec 3227 597 3228
spec 3217 1 3229
spec 3208 2836 3230
spec 3200 101 3231
mp 888 3232 930
+ 55 1
+ 3234 889
= 3235 2996
imp 616 3236
imp 728 3237
= 3235 651
imp 3001 3239
imp 728 3240
all 3241
= 3235 382
imp 3001 3243
imp 746 3244
all 3245
all 3246
+ 3234 760
= 3248 382
imp 2214 3249
imp 746 3250
all 3251
all 3252
all 3253
spec 776 1 789
spec 3254 54 3255
spec 3247 54 3256
spec 3242 54 3257
spec 3238 116 3258
mp 728 3259 795
mp 616 3260 723
mp 3193 3233 3261
mp 3151 3191 3262
mp 3109 3149 3263
mp 3050 3107 3264
= 116 3047
+ 605 3054
= 297 3267
+ 3267 0
= 467 3269
imp 1528 3270
imp 3268 3271
= 443 8
= 2761 11
imp 1528 3274
imp 3273 3275
all 3276
= 658 8
+ 658 20
= 3279 11
imp 340 3280
imp 3278 3281
all 3282
all 3283
spec 432 116 514
spec 3284 54 3285
spec 3277 3047 3286
spec 3272 1302 3287
= 0 3267
= 3267 0
+ 1 116
spec 6 116 514
+ 1 3046
+ 1 3054
= 3294 5
= 3054 0
+ 1 3045
+ 1 3053
= 3298 5
= 3053 0
+ 1 3044
+ 1 3052
= 3302 5
= 3052 0
+ 1 3043
+ 1 3051
= 3306 5
= 3051 0
+ 116 1
add0 116
law 3310
= 3051 2
spec 56 116 514
refl 3043
law 3314
subst 3312 617 116 3313 3315
subst 3308 3309 116 3311 3316
refl 3305
law 3318
subst 3307 3043 116 3317 3319
+ 0 3051
= 3052 3321
refl 3044
law 3323
subst 3322 606 1 1692 3324
subst 3304 3305 3291 3320 3325
subst 3304 3291 116 3292 3326
refl 3301
law 3328
subst 3303 3044 116 3327 3329
+ 0 3052
= 3053 3331
refl 3045
law 3333
subst 3332 436 1 1631 3334
subst 3300 3301 3291 3330 3335
subst 3300 3291 116 3292 3336
refl 3297
law 3338
subst 3299 3045 116 3337 3339
+ 0 3053
= 3054 3341
refl 3046
law 3343
subst 3342 605 1 1642 3344
subst 3296 3297 3291 3340 3345
subst 3296 3291 116 3292 3346
refl 3293
law 3348
subst 3295 3046 116 3347 3349
+ 0 3054
= 3267 3351
refl 3047
law 3353
subst 3352 51 1 1653 3354
subst 3290 3293 3291 3350 3355
subst 3290 3291 116 3292 3356
subst 3289 3047 116 3357 3354
mp 3266 3288 3358
mp 1504 3359 1581
subst 3030 3048 2845 3265 3360
mp 3029 3042 3361
subst 2842 2846 2840 3028 3362
refl 2826
law 3364
subst 2841 2826 2840 3363 3365
+ 2840 1824
+ 2839 610
= 3368 2839
+ 2855 626
= 3370 2855
+ 2859 1826
= 3372 2859
imp 3371 3373
imp 888 3374
+ 617 2864
+ 606 3376
+ 3377 645
= 3378 8
+ 51 3377
+ 3380 1832
= 3381 896
imp 3379 3382
imp 888 3383
all 3384
+ 636 2876
+ 596 3386
+ 3387 667
= 3388 8
+ 51 3387
+ 3390 1839
= 3391 382
imp 3389 3392
imp 901 3393
all 3394
all 3395
+ 3087 54
+ 659 3397
+ 657 3398
+ 618 3399
+ 3400 101
= 3401 8
+ 51 3400
+ 3403 760
= 3404 382
imp 3402 3405
imp 901 3406
all 3407
all 3408
all 3409
spec 923 2839 924
spec 3410 610 3411
spec 3396 1 3412
spec 3385 2839 3413
spec 3375 0 3414
mp 888 3415 930
+ 2838 609
= 3417 2838
+ 2854 625
= 3419 2854
+ 2899 732
= 3421 2899
imp 3420 3422
imp 888 3423
+ 3376 644
= 3425 8
+ 51 3376
+ 3427 740
= 3428 896
imp 3426 3429
imp 888 3430
all 3431
+ 3386 666
= 3433 8
+ 51 3386
+ 3435 750
= 3436 382
imp 3434 3437
imp 901 3438
all 3439
all 3440
+ 3399 101
= 3442 8
+ 51 3399
+ 3444 760
= 3445 382
imp 3443 3446
imp 901 3447
all 3448
all 3449
all 3450
spec 923 2838 924
spec 3451 609 3452
spec 3441 1 3453
spec 3432 2838 3454
spec 3424 8 3455
mp 888 3456 930
+ 2837 608
= 3458 2837
+ 2850 624
= 3460 2850
+ 2931 802
= 3462 2931
imp 3461 3463
imp 728 3464
+ 2864 643
= 3466 8
+ 55 2864
+ 3468 810
= 3469 651
imp 3467 3470
imp 728 3471
all 3472
+ 2876 665
= 3474 8
+ 55 2876
+ 3476 819
= 3477 382
imp 3475 3478
imp 746 3479
all 3480
all 3481
+ 3398 101
= 3483 8
+ 55 3398
+ 3485 760
= 3486 382
imp 3484 3487
imp 746 3488
all 3489
all 3490
all 3491
spec 776 2837 789
spec 3492 608 3493
spec 3482 54 3494
spec 3473 2837 3495
spec 3465 20 3496
mp 728 3497 795
+ 2836 607
= 3499 2836
+ 2849 623
= 3501 2849
+ 2961 847
= 3503 2961
imp 3502 3504
imp 888 3505
+ 2863 642
= 3507 8
+ 2968 855
= 3509 896
imp 3508 3510
imp 888 3511
all 3512
+ 2875 664
= 3514 8
+ 2976 864
= 3516 382
imp 3515 3517
imp 901 3518
all 3519
all 3520
+ 3397 101
= 3522 8
+ 51 3397
+ 3524 760
= 3525 382
imp 3523 3526
imp 901 3527
all 3528
all 3529
all 3530
spec 923 2836 924
spec 3531 607 3532
spec 3521 1 3533
spec 3513 2836 3534
spec 3506 101 3535
mp 888 3536 930
+ 2996 890
= 3538 2996
imp 728 3539
imp 728 3540
= 3538 651
imp 895 3542
imp 728 3543
all 3544
= 3538 382
imp 895 3546
imp 746 3547
all 3548
all 3549
+ 2996 760
= 3551 382
imp 908 3552
imp 746 3553
all 3554
all 3555
all 3556
spec 776 54 789
spec 3557 1 3558
spec 3550 54 3559
spec 3545 54 3560
spec 3541 116 3561
mp 728 3562 795
mp 728 3563 795
mp 3500 3537 3564
mp 3459 3498 3565
mp 3418 3457 3566
mp 3369 3416 3567
= 2827 2840
+ 605 2855
= 2776 3570
+ 3570 0
= 2834 3572
imp 1865 3573
imp 3571 3574
= 2794 8
+ 2794 1
= 3577 11
imp 1865 3578
imp 3576 3579
all 3580
= 2813 8
+ 2813 20
= 3583 11
imp 340 3584
imp 3582 3585
all 3586
all 3587
spec 432 2827 514
spec 3588 1 3589
spec 3581 2840 3590
spec 3575 1824 3591
= 2776 0
+ 54 122
+ 54 2775
= 3595 0
+ 594 3044
+ 605 3597
+ 51 3598
+ 1302 3599
+ 1301 3598
= 3601 2839
+ 595 3052
+ 436 3603
+ 1312 3604
= 3605 2855
+ 51 3604
+ 1318 3607
= 3608 2859
imp 3606 3609
imp 888 3610
+ 617 3063
+ 606 3612
+ 1326 3613
= 3614 8
+ 51 3613
+ 1332 3616
= 3617 896
imp 3615 3618
imp 888 3619
all 3620
+ 636 3075
+ 596 3622
+ 1341 3623
= 3624 8
+ 51 3623
+ 1347 3626
= 3627 382
imp 3625 3628
imp 901 3629
all 3630
all 3631
spec 1367 3598 1368
spec 3632 1 3633
spec 3621 2839 3634
spec 3611 0 3635
mp 888 3636 930
+ 1300 3597
= 3638 2838
+ 1311 3603
= 3640 2854
+ 51 3603
+ 1378 3642
= 3643 2899
imp 3641 3644
imp 888 3645
+ 1325 3612
= 3647 8
+ 51 3612
+ 1386 3649
= 3650 896
imp 3648 3651
imp 888 3652
all 3653
+ 1340 3622
= 3655 8
+ 51 3622
+ 1395 3657
= 3658 382
imp 3656 3659
imp 901 3660
all 3661
all 3662
spec 1412 3597 1413
spec 3663 1 3664
spec 3654 2838 3665
spec 3646 8 3666
mp 888 3667 930
+ 1299 3044
= 3669 2837
+ 1310 3052
= 3671 2850
+ 55 3052
+ 1423 3673
= 3674 2931
imp 3672 3675
imp 616 3676
+ 1324 3063
= 3678 8
+ 55 3063
+ 1431 3680
= 3681 651
imp 3679 3682
imp 616 3683
all 3684
+ 1339 3075
= 3686 8
+ 55 3075
+ 1440 3688
= 3689 382
imp 3687 3690
imp 656 3691
all 3692
all 3693
spec 2003 3044 2004
spec 3694 54 3695
spec 3685 2837 3696
spec 3677 20 3697
mp 616 3698 723
+ 597 3043
= 3700 2836
+ 619 3051
= 3702 2849
+ 1464 3196
= 3704 2961
imp 3703 3705
imp 888 3706
+ 638 3062
= 3708 8
+ 1470 3203
= 3710 896
imp 3709 3711
imp 888 3712
all 3713
+ 660 3074
= 3715 8
+ 1477 3211
= 3717 382
imp 3716 3718
imp 901 3719
all 3720
all 3721
+ 1485 760
= 3723 382
imp 872 3724
imp 901 3725
all 3726
all 3727
all 3728
spec 923 597 924
spec 3729 3043 3730
spec 3722 1 3731
spec 3714 2836 3732
spec 3707 101 3733
mp 888 3734 930
+ 889 3234
= 3736 2996
imp 728 3737
imp 616 3738
= 3736 651
imp 895 3740
imp 616 3741
all 3742
= 3736 382
imp 895 3744
imp 656 3745
all 3746
all 3747
+ 889 688
= 3749 382
imp 908 3750
imp 656 3751
all 3752
all 3753
all 3754
spec 704 54 717
spec 3755 1 3756
spec 3748 54 3757
spec 3743 54 3758
spec 3739 116 3759
mp 616 3760 723
mp 728 3761 795
mp 3701 3735 3762
mp 3670 3699 3763
mp 3639 3668 3764
mp 3602 3637 3765
= 122 3599
= 2775 0
= 3595 1507
imp 3768 3769
imp 1506 3770
= 2793 0
+ 54 2793
= 3773 11
imp 3772 3774
imp 1511 3775
all 3776
spec 1522 122 1523
spec 3777 1302 3778
spec 3771 3599 3779
mp 1504 3780 1581
+ 3047 970
+ 3046 969
= 3783 3598
+ 3054 977
= 3785 3604
+ 3057 981
= 3787 3607
imp 3786 3788
imp 888 3789
+ 3065 989
= 3791 8
+ 3068 993
= 3793 896
imp 3792 3794
imp 888 3795
all 3796
+ 3077 1002
= 3798 8
+ 3080 1006
= 3800 382
imp 3799 3801
imp 901 3802
all 3803
all 3804
spec 3101 969 3102
spec 3805 1 3806
spec 3797 3598 3807
spec 3790 0 3808
mp 888 3809 930
+ 3045 968
= 3811 3597
+ 3053 976
= 3813 3603
+ 3112 1036
= 3815 3642
imp 3814 3816
imp 888 3817
+ 3064 988
= 3819 8
+ 3119 1044
= 3821 896
imp 3820 3822
imp 888 3823
all 3824
+ 3076 1001
= 3826 8
+ 3127 1053
= 3828 382
imp 3827 3829
imp 901 3830
all 3831
all 3832
spec 3143 968 3144
spec 3833 1 3834
spec 3825 3597 3835
spec 3818 8 3836
mp 888 3837 930
+ 3044 608
= 3839 3044
+ 3052 624
= 3841 3052
+ 3154 1077
= 3843 3673
imp 3842 3844
imp 616 3845
+ 3063 643
= 3847 8
+ 3161 1083
= 3849 651
imp 3848 3850
imp 616 3851
all 3852
+ 3075 665
= 3854 8
+ 3169 1090
= 3856 382
imp 3855 3857
imp 656 3858
all 3859
all 3860
+ 3178 688
= 3862 382
imp 3177 3863
imp 656 3864
all 3865
all 3866
all 3867
spec 704 3044 717
spec 3868 608 3869
spec 3861 54 3870
spec 3853 3044 3871
spec 3846 20 3872
mp 616 3873 723
+ 3043 607
= 3875 3043
+ 3051 623
= 3877 3051
+ 3196 847
= 3879 3196
imp 3878 3880
imp 888 3881
+ 3062 642
= 3883 8
+ 3203 855
= 3885 896
imp 3884 3886
imp 888 3887
all 3888
+ 3074 664
= 3890 8
+ 3211 864
= 3892 382
imp 3891 3893
imp 901 3894
all 3895
all 3896
spec 3227 607 3228
spec 3897 1 3898
spec 3889 3043 3899
spec 3882 101 3900
mp 888 3901 930
+ 3234 890
= 3903 3234
imp 888 3904
imp 728 3905
= 3903 651
imp 2204 3907
imp 728 3908
all 3909
= 3903 382
imp 2204 3911
imp 746 3912
all 3913
all 3914
spec 3254 1 3255
spec 3915 54 3916
spec 3910 1 3917
spec 3906 116 3918
mp 728 3919 795
mp 888 3920 930
mp 3876 3902 3921
mp 3840 3874 3922
mp 3812 3838 3923
mp 3784 3810 3924
= 2775 3269
imp 1118 3926
imp 3268 3927
= 2793 11
imp 1124 3929
imp 3273 3930
all 3931
spec 3284 20 3285
spec 3932 3047 3933
spec 3928 970 3934
mp 3266 3935 3358
mp 1114 3936 1782
subst 3768 3782 3599 3925 3937
mp 3767 3781 3938
subst 3596 3600 2840 3766 3939
spec 434 122 514
subst 3593 3594 2840 3940 3941
mp 3569 3592 3942
mp 1861 3943 2573
subst 2835 3367 2840 3568 3944
subst 2835 2840 2826 3366 3945
mp 2832 2833 3946
intro 3947
mp 2792 2830 3948
= 102 297
imp 3950 83
all 3951
imp 3952 83
= 117 443
imp 3954 83
all 3955
imp 3956 83
+ 443 8
= 2801 3958
imp 3959 83
all 3960
imp 3961 83
imp 2766 3962
imp 3957 3963
+ 297 0
= 3965 658
imp 3966 83
all 3967
imp 3968 83
+ 2518 0
+ 658 8
= 3970 3971
imp 3972 83
all 3973
imp 3974 83
imp 97 3975
imp 3969 3976
all 3977
+ 443 0
= 3979 101
imp 3980 83
all 3981
imp 3982 83
+ 443 20
+ 3984 0
= 3985 124
imp 3986 83
all 3987
imp 3988 83
imp 97 3989
imp 3983 3990
all 3991
all 3992
spec 133 20 514
spec 3993 116 3994
spec 3978 478 3995
spec 3964 20 3996
mp 3953 3997 514
mp 2759 3998 514
mp 2788 3949 3999
mp 2781 2782 4000
intro 4001
mp 2760 2774 4002
mp 476 514 4003
mp 380 2754 4004
intro 4005
= 2755 116
imp 4007 83
all 4008
imp 4009 83
imp 4010 83
spec 2772 101 2773
+ 2775 116
s 4013
+ 4014 0
= 4015 4013
imp 4016 83
all 4017
imp 4018 83
+ 122 101
spec 161 4020 514
+ 101 295
+ 4022 467
+ 4023 0
= 4024 4013
imp 4025 83
all 4026
imp 4027 83
= 4015 4023
imp 4029 83
all 4030
imp 4031 83
+ 2793 297
s 4033
+ 4034 0
+ 116 298
+ 4036 2761
= 4035 4037
imp 4038 83
all 4039
imp 4040 83
+ 4037 0
= 4042 8
imp 4043 83
all 4044
imp 4045 83
= 4035 8
imp 4047 83
all 4048
imp 4049 83
imp 4046 4050
imp 4041 4051
+ 2812 443
s 4053
+ 4054 0
= 4055 20
imp 4056 83
all 4057
imp 4058 83
= 4055 8
imp 4060 83
all 4061
imp 4062 83
imp 97 4063
imp 4059 4064
all 4065
+ 20 208
+ 4067 478
s 4020
spec 114 4069 514
spec 4066 4068 4070
spec 4052 4020 4071
+ 4069 54
= 4073 4068
spec 4030 54 514
+ 4014 54
= 4076 0
s 54
+ 617 4078
+ 595 4079
+ 594 4080
+ 605 4081
+ 51 4082
= 0 4023
= 4023 0
+ 605 599
+ 51 4086
+ 4087 2845
+ 4086 2844
= 4089 4082
+ 436 621
+ 4091 2852
+ 636 4078
+ 617 4093
+ 595 4094
+ 436 4095
= 4092 4096
+ 51 4091
+ 4098 2857
+ 51 4096
= 4099 4100
imp 4097 4101
imp 888 4102
+ 606 640
+ 4104 2866
= 4105 8
+ 51 4104
+ 4107 2869
= 4108 896
imp 4106 4109
imp 888 4110
all 4111
+ 596 662
+ 4113 2878
= 4114 8
+ 51 4113
+ 4116 2881
= 4117 382
imp 4115 4118
imp 901 4119
all 4120
all 4121
+ 618 683
+ 4123 101
= 4124 8
+ 51 4123
+ 4126 760
= 4127 382
imp 4125 4128
imp 901 4129
all 4130
all 4131
all 4132
spec 923 4086 924
spec 4133 2844 4134
spec 4122 1 4135
spec 4112 4082 4136
spec 4103 0 4137
mp 888 4138 930
+ 599 2843
= 4140 4081
+ 621 2851
= 4142 4095
+ 51 621
+ 4144 2897
+ 51 4095
= 4145 4146
imp 4143 4147
imp 888 4148
+ 640 2865
= 4150 8
+ 51 640
+ 4152 2905
= 4153 896
imp 4151 4154
imp 888 4155
all 4156
+ 662 2877
= 4158 8
+ 51 662
+ 4160 2913
= 4161 382
imp 4159 4162
imp 901 4163
all 4164
all 4165
+ 51 683
+ 4167 760
= 4168 382
imp 758 4169
imp 901 4170
all 4171
all 4172
all 4173
spec 923 599 924
spec 4174 2843 4175
spec 4166 1 4176
spec 4157 4081 4177
spec 4149 8 4178
mp 888 4179 930
+ 598 2837
= 4181 4080
+ 620 2850
= 4183 4094
+ 801 2929
+ 55 4094
= 4185 4186
imp 4184 4187
imp 728 4188
+ 639 2864
= 4190 8
+ 809 2937
= 4192 651
imp 4191 4193
imp 728 4194
all 4195
+ 661 2876
= 4197 8
+ 818 2945
= 4199 382
imp 4198 4200
imp 746 4201
all 4202
all 4203
spec 835 2837 836
spec 4204 54 4205
spec 4196 4080 4206
spec 4189 20 4207
mp 728 4208 795
+ 597 2836
= 4210 4079
+ 619 2849
= 4212 4093
+ 846 2961
+ 55 4093
= 4214 4215
imp 4213 4216
imp 728 4217
+ 638 2863
= 4219 8
+ 854 2968
= 4221 651
imp 4220 4222
imp 728 4223
all 4224
+ 660 2875
= 4226 8
+ 863 2976
= 4228 382
imp 4227 4229
imp 746 4230
all 4231
all 4232
spec 880 2836 881
spec 4233 54 4234
spec 4225 4079 4235
spec 4218 101 4236
mp 728 4237 795
+ 54 54
= 4239 4078
+ 889 2996
+ 55 4078
= 4241 4242
imp 4240 4243
imp 616 4244
= 4239 8
= 4241 651
imp 4246 4247
imp 616 4248
all 4249
= 4241 382
imp 4246 4251
imp 656 4252
all 4253
all 4254
spec 3755 54 3756
spec 4255 54 4256
spec 4250 4078 4257
spec 4245 116 4258
mp 616 4259 723
= 4239 0
s 727
= 4262 173
refl 4262
law 4264
subst 4263 727 54 795 4265
addS 54 1
law 4267
subst 4261 4262 4078 4266 4268
mp 4240 4260 4269
mp 4211 4238 4270
mp 4182 4209 4271
mp 4141 4180 4272
mp 4090 4139 4273
= 4067 4087
+ 605 4091
= 4022 4276
+ 4276 0
= 4023 4278
imp 3030 4279
imp 4277 4280
= 4036 8
= 4037 11
imp 3034 4283
imp 4282 4284
all 4285
+ 297 950
= 4287 8
+ 4287 20
= 4289 11
imp 340 4290
imp 4288 4291
all 4292
all 4293
spec 432 4067 514
spec 4294 478 4295
spec 4286 4087 4296
spec 4281 2845 4297
= 4022 0
+ 970 1142
+ 969 1141
= 4301 4086
+ 977 1148
= 4303 4091
+ 981 1152
= 4305 4098
imp 4304 4306
imp 888 4307
+ 989 1158
= 4309 8
+ 993 1162
= 4311 896
imp 4310 4312
imp 888 4313
all 4314
+ 1002 1169
= 4316 8
+ 1006 1173
= 4318 382
imp 4317 4319
imp 901 4320
all 4321
all 4322
spec 2389 1141 2390
spec 4323 1 4324
spec 4315 4086 4325
spec 4308 0 4326
mp 888 4327 930
+ 968 965
= 4329 599
+ 976 974
= 4331 621
+ 1036 1202
= 4333 4144
imp 4332 4334
imp 888 4335
+ 988 986
= 4337 8
+ 1044 1210
= 4339 896
imp 4338 4340
imp 888 4341
all 4342
+ 1001 999
= 4344 8
+ 1053 1219
= 4346 382
imp 4345 4347
imp 901 4348
all 4349
all 4350
spec 2428 965 2429
spec 4351 1 4352
spec 4343 599 4353
spec 4336 8 4354
mp 888 4355 930
+ 608 598
= 4357 598
+ 624 620
= 4359 620
+ 1077 1076
= 4361 801
imp 4360 4362
imp 728 4363
+ 643 639
= 4365 8
+ 1083 1082
= 4367 651
imp 4366 4368
imp 728 4369
all 4370
+ 665 661
= 4372 8
+ 1090 1089
= 4374 382
imp 4373 4375
imp 746 4376
all 4377
all 4378
spec 2467 598 2468
spec 4379 54 4380
spec 4371 598 4381
spec 4364 20 4382
mp 728 4383 795
+ 607 597
= 4385 597
+ 623 619
= 4387 619
+ 847 846
= 4389 846
imp 4388 4390
imp 616 4391
+ 642 638
= 4393 8
+ 855 854
= 4395 651
imp 4394 4396
imp 616 4397
all 4398
+ 664 660
= 4400 8
+ 864 863
= 4402 382
imp 4401 4403
imp 656 4404
all 4405
all 4406
spec 2496 597 2497
spec 4407 54 4408
spec 4399 597 4409
spec 4392 101 4410
mp 616 4411 723
+ 890 889
= 4413 889
imp 616 4414
imp 888 4415
= 4413 896
imp 3001 4417
imp 888 4418
all 4419
= 4413 382
imp 3001 4421
imp 901 4422
all 4423
all 4424
spec 2221 54 2222
spec 4425 1 4426
spec 4420 54 4427
spec 4416 116 4428
mp 888 4429 930
mp 616 4430 723
mp 4386 4412 4431
mp 4358 4384 4432
mp 4330 4356 4433
mp 4302 4328 4434
= 4022 2508
imp 1296 4436
imp 2507 4437
= 298 0
= 4036 11
imp 4439 4440
imp 2512 4441
all 4442
spec 2523 208 2524
spec 4443 970 4444
spec 4438 1142 4445
mp 1114 4446 1782
mp 1273 4447 1663
subst 4299 4300 4087 4435 4448
mp 4275 4298 4449
mp 3029 4450 3361
subst 4085 4088 4083 4274 4451
refl 4068
law 4453
subst 4084 4068 4083 4452 4454
+ 595 2836
+ 594 4456
+ 605 4457
+ 51 4458
+ 4459 1302
+ 4458 1301
= 4461 4082
+ 617 2849
+ 595 4463
+ 436 4464
+ 4465 1312
= 4466 4096
+ 51 4465
+ 4468 1318
= 4469 4100
imp 4467 4470
imp 888 4471
+ 636 2863
+ 617 4473
+ 606 4474
+ 4475 1326
= 4476 8
+ 51 4475
+ 4478 1332
= 4479 896
imp 4477 4480
imp 888 4481
all 4482
+ 657 2875
+ 636 4484
+ 596 4485
+ 4486 1341
= 4487 8
+ 51 4486
+ 4489 1347
= 4490 382
imp 4488 4491
imp 901 4492
all 4493
all 4494
+ 678 3397
+ 657 4496
+ 618 4497
+ 4498 101
= 4499 8
+ 51 4498
+ 4501 760
= 4502 382
imp 4500 4503
imp 901 4504
all 4505
all 4506
all 4507
spec 923 4458 924
spec 4508 1301 4509
spec 4495 1 4510
spec 4483 4082 4511
spec 4472 0 4512
mp 888 4513 930
+ 4457 1300
= 4515 4081
+ 4464 1311
= 4517 4095
+ 51 4464
+ 4519 1378
= 4520 4146
imp 4518 4521
imp 888 4522
+ 4474 1325
= 4524 8
+ 51 4474
+ 4526 1386
= 4527 896
imp 4525 4528
imp 888 4529
all 4530
+ 4485 1340
= 4532 8
+ 51 4485
+ 4534 1395
= 4535 382
imp 4533 4536
imp 901 4537
all 4538
all 4539
+ 4497 101
= 4541 8
+ 51 4497
+ 4543 760
= 4544 382
imp 4542 4545
imp 901 4546
all 4547
all 4548
all 4549
spec 923 4457 924
spec 4550 1300 4551
spec 4540 1 4552
spec 4531 4081 4553
spec 4523 8 4554
mp 888 4555 930
+ 4456 1299
= 4557 4080
+ 4463 1310
= 4559 4094
+ 55 4463
+ 4561 1423
= 4562 4186
imp 4560 4563
imp 728 4564
+ 4473 1324
= 4566 8
+ 55 4473
+ 4568 1431
= 4569 651
imp 4567 4570
imp 728 4571
all 4572
+ 4484 1339
= 4574 8
+ 55 4484
+ 4576 1440
= 4577 382
imp 4575 4578
imp 746 4579
all 4580
all 4581
+ 4496 101
= 4583 8
+ 55 4496
+ 4585 760
= 4586 382
imp 4584 4587
imp 746 4588
all 4589
all 4590
all 4591
spec 776 4456 789
spec 4592 1299 4593
spec 4582 54 4594
spec 4573 4080 4595
spec 4565 20 4596
mp 728 4597 795
+ 2836 597
= 4599 4079
+ 2849 619
= 4601 4093
+ 55 2849
+ 4603 1464
= 4604 4215
imp 4602 4605
imp 728 4606
+ 2863 638
= 4608 8
+ 55 2863
+ 4610 1470
= 4611 651
imp 4609 4612
imp 728 4613
all 4614
+ 2875 660
= 4616 8
+ 55 2875
+ 4618 1477
= 4619 382
imp 4617 4620
imp 746 4621
all 4622
all 4623
+ 55 3397
+ 4625 760
= 4626 382
imp 3523 4627
imp 746 4628
all 4629
all 4630
all 4631
spec 776 2836 789
spec 4632 597 4633
spec 4624 54 4634
spec 4615 4079 4635
spec 4607 101 4636
mp 728 4637 795
+ 2996 889
= 4639 4242
imp 4240 4640
imp 728 4641
= 4639 651
imp 4246 4643
imp 728 4644
all 4645
= 4639 382
imp 4246 4647
imp 746 4648
all 4649
all 4650
spec 3557 54 3558
spec 4651 54 4652
spec 4646 4078 4653
spec 4642 116 4654
mp 728 4655 795
mp 4240 4656 4269
mp 4600 4638 4657
mp 4558 4598 4658
mp 4516 4556 4659
mp 4462 4514 4660
= 4069 4459
+ 605 4465
= 4014 4663
+ 4663 0
= 4076 4665
imp 1528 4666
imp 4664 4667
= 4034 8
+ 4034 54
= 4670 11
imp 1528 4671
imp 4669 4672
all 4673
= 4054 8
+ 4054 20
= 4676 11
imp 340 4677
imp 4675 4678
all 4679
all 4680
spec 432 4069 514
spec 4681 54 4682
spec 4674 4459 4683
spec 4668 1302 4684
= 4014 0
+ 54 4020
+ 54 4013
= 4688 0
+ 595 3043
+ 594 4690
+ 605 4691
+ 51 4692
+ 1302 4693
+ 1301 4692
= 4695 4458
+ 617 3051
+ 595 4697
+ 436 4698
+ 1312 4699
= 4700 4465
+ 51 4699
+ 1318 4702
= 4703 4468
imp 4701 4704
imp 888 4705
+ 636 3062
+ 617 4707
+ 606 4708
+ 1326 4709
= 4710 8
+ 51 4709
+ 1332 4712
= 4713 896
imp 4711 4714
imp 888 4715
all 4716
+ 657 3074
+ 636 4718
+ 596 4719
+ 1341 4720
= 4721 8
+ 51 4720
+ 1347 4723
= 4724 382
imp 4722 4725
imp 901 4726
all 4727
all 4728
spec 1367 4692 1368
spec 4729 1 4730
spec 4717 4458 4731
spec 4706 0 4732
mp 888 4733 930
+ 1300 4691
= 4735 4457
+ 1311 4698
= 4737 4464
+ 51 4698
+ 1378 4739
= 4740 4519
imp 4738 4741
imp 888 4742
+ 1325 4708
= 4744 8
+ 51 4708
+ 1386 4746
= 4747 896
imp 4745 4748
imp 888 4749
all 4750
+ 1340 4719
= 4752 8
+ 51 4719
+ 1395 4754
= 4755 382
imp 4753 4756
imp 901 4757
all 4758
all 4759
spec 1412 4691 1413
spec 4760 1 4761
spec 4751 4457 4762
spec 4743 8 4763
mp 888 4764 930
+ 1299 4690
= 4766 4456
+ 1310 4697
= 4768 4463
+ 55 4697
+ 1423 4770
= 4771 4561
imp 4769 4772
imp 616 4773
+ 1324 4707
= 4775 8
+ 55 4707
+ 1431 4777
= 4778 651
imp 4776 4779
imp 616 4780
all 4781
+ 1339 4718
= 4783 8
+ 55 4718
+ 1440 4785
= 4786 382
imp 4784 4787
imp 656 4788
all 4789
all 4790
spec 2003 4690 2004
spec 4791 54 4792
spec 4782 4456 4793
spec 4774 20 4794
mp 616 4795 723
+ 55 3051
+ 1464 4797
= 4798 4603
imp 3703 4799
imp 616 4800
+ 55 3062
+ 1470 4802
= 4803 651
imp 3709 4804
imp 616 4805
all 4806
+ 55 3074
+ 1477 4808
= 4809 382
imp 3716 4810
imp 656 4811
all 4812
all 4813
spec 1492 3043 1493
spec 4814 54 4815
spec 4807 2836 4816
spec 4801 101 4817
mp 616 4818 723
mp 3701 4819 3762
mp 4767 4796 4820
mp 4736 4765 4821
mp 4696 4734 4822
= 4020 4693
= 4013 0
= 4688 1507
imp 4825 4826
imp 1506 4827
= 4033 0
+ 54 4033
= 4830 11
imp 4829 4831
imp 1511 4832
all 4833
spec 1522 4020 1523
spec 4834 1302 4835
spec 4828 4693 4836
mp 1504 4837 1581
+ 3599 1306
+ 3598 1305
= 4840 4692
+ 3604 1315
= 4842 4699
+ 3607 1319
= 4844 4702
imp 4843 4845
imp 888 4846
+ 3613 1329
= 4848 8
+ 3616 1333
= 4850 896
imp 4849 4851
imp 888 4852
all 4853
+ 3623 1344
= 4855 8
+ 3626 1348
= 4857 382
imp 4856 4858
imp 901 4859
all 4860
all 4861
+ 657 3089
+ 618 4863
+ 4864 101
= 4865 8
+ 51 4864
+ 4867 760
= 4868 382
imp 4866 4869
imp 901 4870
all 4871
all 4872
all 4873
spec 923 3598 924
spec 4874 1305 4875
spec 4862 1 4876
spec 4854 4692 4877
spec 4847 0 4878
mp 888 4879 930
+ 3597 1304
= 4881 4691
+ 3603 1314
= 4883 4698
+ 3642 1379
= 4885 4739
imp 4884 4886
imp 888 4887
+ 3612 1328
= 4889 8
+ 3649 1387
= 4891 896
imp 4890 4892
imp 888 4893
all 4894
+ 3622 1343
= 4896 8
+ 3657 1396
= 4898 382
imp 4897 4899
imp 901 4900
all 4901
all 4902
+ 4863 101
= 4904 8
+ 51 4863
+ 4906 760
= 4907 382
imp 4905 4908
imp 901 4909
all 4910
all 4911
all 4912
spec 923 3597 924
spec 4913 1304 4914
spec 4903 1 4915
spec 4895 4691 4916
spec 4888 8 4917
mp 888 4918 930
+ 3044 1303
= 4920 4690
+ 3052 1313
= 4922 4697
+ 3673 1424
= 4924 4770
imp 4923 4925
imp 728 4926
+ 3063 1327
= 4928 8
+ 3680 1432
= 4930 651
imp 4929 4931
imp 728 4932
all 4933
+ 3075 1342
= 4935 8
+ 3688 1441
= 4937 382
imp 4936 4938
imp 746 4939
all 4940
all 4941
+ 55 3089
+ 4943 760
= 4944 382
imp 3177 4945
imp 746 4946
all 4947
all 4948
all 4949
spec 776 3044 789
spec 4950 1303 4951
spec 4942 54 4952
spec 4934 4690 4953
spec 4927 20 4954
mp 728 4955 795
+ 3196 1465
= 4957 4797
imp 3878 4958
imp 616 4959
+ 3203 1471
= 4961 651
imp 3884 4962
imp 616 4963
all 4964
+ 3211 1478
= 4966 382
imp 3891 4967
imp 656 4968
all 4969
all 4970
+ 3220 688
= 4972 382
imp 3219 4973
imp 656 4974
all 4975
all 4976
all 4977
spec 704 3043 717
spec 4978 607 4979
spec 4971 54 4980
spec 4965 3043 4981
spec 4960 101 4982
mp 616 4983 723
mp 3876 4984 3921
mp 4921 4956 4985
mp 4882 4919 4986
mp 4841 4880 4987
+ 605 3604
= 2775 4989
+ 4989 0
= 4013 4991
imp 1124 4992
imp 4990 4993
= 2793 8
= 4033 11
imp 1512 4996
imp 4995 4997
all 4998
= 2812 8
+ 2812 20
= 5001 11
imp 340 5002
imp 5000 5003
all 5004
all 5005
spec 432 122 514
spec 5006 101 5007
spec 4999 3599 5008
spec 4994 1306 5009
mp 3767 5010 3938
mp 1503 5011 1659
subst 4825 4839 4693 4988 5012
mp 4824 4838 5013
subst 4689 4694 4459 4823 5014
spec 434 4020 514
subst 4686 4687 4459 5015 5016
mp 4662 4685 5017
mp 1504 5018 1581
subst 4077 4460 4083 4661 5019
subst 4077 4083 4068 4455 5020
mp 4074 4075 5021
intro 5022
mp 4032 4072 5023
+ 4022 0
= 5025 2775
imp 5026 83
all 5027
imp 5028 83
+ 4036 0
= 5030 2793
imp 5031 83
all 5032
imp 5033 83
+ 2793 8
= 4042 5035
imp 5036 83
all 5037
imp 5038 83
imp 2766 5039
imp 5034 5040
+ 4287 0
= 5042 2812
imp 5043 83
all 5044
imp 5045 83
+ 4289 0
+ 2812 8
= 5047 5048
imp 5049 83
all 5050
imp 5051 83
imp 97 5052
imp 5046 5053
all 5054
+ 443 2611
+ 5056 0
= 5057 101
imp 5058 83
all 5059
imp 5060 83
+ 5056 20
+ 5062 0
= 5063 124
imp 5064 83
all 5065
imp 5066 83
imp 97 5067
imp 5061 5068
all 5069
all 5070
spec 133 4067 514
spec 5071 122 5072
spec 5055 478 5073
spec 5041 101 5074
= 2691 8
imp 5076 83
all 5077
imp 5078 83
= 5030 3958
imp 5080 83
all 5081
imp 5082 83
imp 5079 5083
imp 3957 5084
spec 3978 208 3995
spec 5085 20 5086
mp 3953 5087 514
mp 2690 5088 514
mp 5029 5075 5089
mp 4010 5090 514
mp 4028 5024 5091
mp 4019 4021 5092
intro 5093
mp 4011 4012 5094
mp 471 514 5095
mp 402 4006 5096
intro 5097
imp 512 83
imp 499 5099
mp 512 514 514
intro 5101
intro 5102
mp 5100 514 5103
intro 5104
dne 5105
mp 512 5098 5106
intro 5107
mp 499 514 514
intro 5109
intro 5110
mp 5100 514 5111
intro 5112
dne 5113
mp 499 5108 5114
intro 5115
imp 498 83
imp 480 5117
mp 498 514 514
intro 5119
intro 5120
mp 5118 514 5121
intro 5122
dne 5123
mp 498 5116 5124
intro 5125
mp 480 514 514
intro 5127
intro 5128
mp 5118 514 5129
intro 5130
dne 5131
mp 480 5126 5132
intro 5133
= 20 20
imp 479 5135
+ 489 101
= 5137 101
imp 5138 83
all 5139
imp 5140 83
imp 5141 83
imp 476 5142
imp 5143 83
imp 484 5144
imp 5145 83
imp 5136 5146
imp 5147 83
imp 5100 83
= 467 1
imp 5150 402
= 196 2761
imp 5152 83
all 5153
imp 5154 83
= 149 2761
imp 5156 83
all 5157
imp 5158 83
* 2761 0
+ 5160 20
= 5161 116
imp 5162 83
all 5163
imp 5164 83
imp 5165 83
imp 5159 5166
imp 5167 83
imp 5155 5168
imp 5169 83
imp 5151 5170
imp 5171 83
imp 5150 352
+ 5160 8
= 5174 116
imp 5175 83
all 5176
imp 5177 83
imp 5178 83
imp 2771 5179
imp 5180 83
imp 5155 5181
imp 5182 83
imp 5173 5183
imp 5184 83
imp 5185 93
imp 5172 5186
= 2761 1
= 8 116
imp 5188 5189
+ 658 54
= 196 5191
imp 5192 83
all 5193
imp 5194 83
= 149 5191
imp 5196 83
all 5197
imp 5198 83
* 5191 0
+ 5200 20
= 5201 297
imp 5202 83
all 5203
imp 5204 83
imp 5205 83
imp 5199 5206
imp 5207 83
imp 5195 5208
imp 5209 83
imp 5190 5210
imp 5211 83
= 0 116
imp 5188 5213
= 10 5191
imp 5215 83
all 5216
imp 5217 83
+ 5200 8
= 5219 297
imp 5220 83
all 5221
imp 5222 83
imp 5223 83
imp 5218 5224
imp 5225 83
imp 5195 5226
imp 5227 83
imp 5214 5228
imp 5229 83
imp 5230 93
imp 5212 5231
all 5232
= 8 297
imp 245 5234
= 408 443
imp 5236 83
all 5237
imp 5238 83
imp 5239 83
imp 407 5240
imp 5241 83
imp 251 5242
imp 5243 83
imp 5235 5244
imp 5245 83
= 0 297
imp 245 5247
= 355 443
imp 5249 83
all 5250
imp 5251 83
imp 5252 83
imp 230 5253
imp 5254 83
imp 251 5255
imp 5256 83
imp 5248 5257
imp 5258 83
imp 5259 93
imp 5246 5260
all 5261
all 5262
spec 424 20 514
spec 5263 478 5264
spec 5233 0 5265
spec 5187 20 5266
mp 5149 5267 514
refl 20
law 5269
intro 5270
mp 5136 514 5271
mp 476 514 514
* 478 1
+ 5274 20
= 5275 20
spec 5139 1 514
* 467 1
+ 5278 101
= 5279 0
+ 0 101
= 5279 5281
= 5278 0
* 1297 1
mul0 1297
law 5285
* 0 1
= 5278 5287
+ 0 297
= 3965 5289
spec 18 116 514
spec 5290 54 5291
refl 5274
law 5293
subst 5288 478 1297 5292 5294
subst 5283 5284 1 5286 5295
refl 5275
law 5297
subst 5282 5274 1 5296 5298
subst 5280 1736 20 1737 5299
mp 5276 5277 5300
intro 5301
mp 5141 5273 5302
intro 5303
intro 5304
mp 5145 5272 5305
intro 5306
mp 5148 5268 5307
intro 5308
mp 477 5134 5309
intro 5310
= 101 101
imp 479 5312
+ 489 116
= 5314 116
imp 5315 83
all 5316
imp 5317 83
imp 5318 83
imp 471 5319
imp 5320 83
imp 484 5321
imp 5322 83
imp 5313 5323
imp 5324 83
imp 5118 83
= 20 116
imp 5150 5327
= 318 2761
imp 5329 83
all 5330
imp 5331 83
+ 5160 101
= 5333 297
imp 5334 83
all 5335
imp 5336 83
imp 5337 83
imp 5332 5338
imp 5339 83
imp 5155 5340
imp 5341 83
imp 5328 5342
imp 5343 83
imp 5150 5213
= 5174 297
imp 5346 83
all 5347
imp 5348 83
imp 5349 83
imp 2771 5350
imp 5351 83
imp 5155 5352
imp 5353 83
imp 5345 5354
imp 5355 83
imp 5356 340
imp 5344 5357
imp 5188 5234
= 5201 443
imp 5360 83
all 5361
imp 5362 83
imp 5363 83
imp 5199 5364
imp 5365 83
imp 5195 5366
imp 5367 83
imp 5359 5368
imp 5369 83
imp 5188 5247
= 5219 443
imp 5372 83
all 5373
imp 5374 83
imp 5375 83
imp 5218 5376
imp 5377 83
imp 5195 5378
imp 5379 83
imp 5371 5380
imp 5381 83
imp 5382 93
imp 5370 5383
all 5384
= 8 443
imp 245 5386
= 408 658
imp 5388 83
all 5389
imp 5390 83
imp 5391 83
imp 407 5392
imp 5393 83
imp 251 5394
imp 5395 83
imp 5387 5396
imp 5397 83
= 0 443
imp 245 5399
= 355 658
imp 5401 83
all 5402
imp 5403 83
imp 5404 83
imp 230 5405
imp 5406 83
imp 251 5407
imp 5408 83
imp 5400 5409
imp 5410 83
imp 5411 93
imp 5398 5412
all 5413
all 5414
spec 424 101 514
spec 5415 478 5416
spec 5385 8 5417
spec 5358 101 5418
mp 5326 5419 514
refl 101
law 5421
intro 5422
mp 5313 514 5423
mp 471 514 514
+ 5274 101
= 5426 101
spec 5316 1 514
+ 5278 116
= 5429 0
+ 0 116
= 5429 5431
refl 5426
law 5433
subst 5432 5274 1 5296 5434
subst 5430 1586 101 1587 5435
mp 5427 5428 5436
intro 5437
mp 5318 5425 5438
intro 5439
intro 5440
mp 5322 5424 5441
intro 5442
mp 5325 5420 5443
intro 5444
mp 472 5311 5445
intro 5446
= 11 116
imp 5448 83
all 5449
imp 5450 83
imp 5185 5451
imp 246 5213
= 382 297
imp 5454 83
all 5455
imp 5456 83
imp 5457 83
imp 291 5458
imp 5459 83
imp 278 5460
imp 5461 83
imp 5453 5462
imp 5463 83
= 11 297
imp 5465 83
all 5466
imp 5467 83
imp 5464 5468
all 5469
spec 400 20 514
spec 5470 478 5471
spec 5452 0 5472
mp 5149 5473 514
mp 397 5447 5474
intro 5475
imp 5356 5468
imp 246 5247
= 382 443
imp 5479 83
all 5480
imp 5481 83
imp 5482 83
imp 291 5483
imp 5484 83
imp 278 5485
imp 5486 83
imp 5478 5487
imp 5488 83
= 11 443
imp 5490 83
all 5491
imp 5492 83
imp 5489 5493
all 5494
spec 400 101 514
spec 5495 478 5496
spec 5477 8 5497
mp 5326 5498 514
mp 466 5476 5499
intro 5500
intro 5501
intro 5502
intro 5503
gen 5504
gen 5505
gen 5506
gen 5507
gen 5508
intro 5509
* 658 8
+ 5511 297
* 443 8
+ 5513 116
+ 5512 5514
= 5515 0
* 444 0
+ 5517 446
+ 658 443
* 5519 8
+ 297 116
+ 5520 5521
= 5522 0
+ 70 446
+ 137 5521
+ 137 0
= 5525 5526
refl 5524
law 5528
subst 5527 446 8 514 5529
+ 64 5521
= 5522 5531
refl 5518
law 5533
subst 5532 444 20 514 5534
subst 5523 5524 382 5530 5535
* 0 297
* 0 443
+ 5538 517
+ 5537 5539
= 0 5522
+ 5537 5538
+ 5542 517
* 8 443
* 8 658
+ 5544 5545
+ 5546 0
+ 5545 0
+ 5544 5548
= 5547 5549
* 20 658
+ 5551 8
+ 5552 0
+ 5551 11
= 5553 5554
all 5555
spec 26 5537 514
spec 5556 5538 5557
spec 5550 517 5558
+ 5542 446
+ 5546 5521
= 5561 5547
spec 5290 101 5291
refl 5560
law 5564
subst 5562 446 517 5563 5565
+ 0 5521
= 5522 5567
= 5520 0
* 565 0
+ 443 658
* 5571 8
= 5572 0
+ 450 448
+ 5513 5511
= 5575 0
+ 5537 448
+ 5544 5511
+ 5544 0
= 5578 5579
* 658 0
* 0 658
= 5581 5582
spec 66 443 514
spec 5583 0 5584
refl 5577
law 5586
subst 5580 448 5538 5585 5587
+ 0 5511
= 5575 5589
= 448 5538
spec 66 297 514
spec 5591 0 5592
refl 5574
law 5594
subst 5590 450 5537 5593 5595
subst 5576 5577 5542 5588 5596
* 5571 0
+ 448 5581
= 5598 5599
* 3971 0
+ 5581 59
= 5601 5602
all 5603
spec 80 297 514
spec 5604 443 5605
spec 5600 0 5606
subst 5573 5574 5542 5597 5607
= 5520 64
+ 658 0
+ 0 658
= 5610 5611
spec 18 443 514
spec 5612 297 5613
refl 5517
law 5615
subst 5609 444 565 5614 5616
subst 5569 5570 5542 5608 5617
subst 5568 5517 5542 5618 5534
subst 5523 5560 5543 5566 5619
subst 5523 5543 5540 5559 5620
subst 5541 5518 5540 5621 5534
+ 5538 116
+ 5537 101
+ 5623 5624
+ 5545 297
+ 5544 116
+ 5626 5627
= 5628 0
+ 5537 517
+ 5538 5630
+ 5545 5579
= 5632 5549
* 20 679
+ 5634 11
+ 5634 0
+ 8 5636
= 5635 5637
all 5638
spec 37 5538 514
spec 5639 5537 5640
spec 5633 517 5641
+ 116 5624
+ 5538 5643
+ 297 5627
+ 5545 5645
= 5646 5548
= 5645 0
+ 5537 446
+ 5544 5521
= 5650 5579
refl 5649
law 5652
subst 5651 446 517 5563 5653
+ 297 5579
+ 5544 3965
= 5655 5656
+ 443 11
+ 8 3979
= 5658 5659
all 5660
spec 37 116 514
spec 5661 5537 5662
spec 5657 101 5663
subst 5648 5649 5630 5654 5664
refl 5644
law 5666
subst 5647 5643 5630 5665 5667
+ 5626 0
+ 5545 3965
= 5669 5670
+ 5634 8
+ 5672 0
= 5673 5635
all 5674
spec 26 5538 514
spec 5675 116 5676
spec 5671 5624 5677
subst 5629 5644 5631 5668 5678
subst 5629 5631 5540 5642 5679
+ 5623 451
+ 5626 5514
= 5682 5669
= 5514 5431
refl 451
law 5685
subst 5684 450 5537 5593 5686
refl 5681
law 5688
subst 5683 451 5624 5687 5689
+ 0 5514
= 5515 5691
= 5512 5289
refl 449
law 5694
subst 5693 448 5538 5585 5695
refl 452
law 5697
subst 5692 449 5623 5696 5698
subst 5516 5681 5625 5690 5699
subst 5516 5625 5540 5680 5700
subst 5516 5540 5518 5622 5701
subst 5516 5518 382 5536 5702
intro 5703
intro 5704
gen 5705
gen 5706
gen 5707
gen 5708
gen 5709
gen 5710
gen 5711
mp 462 5510 5712
intro 5713
+ 606 8
= 0 5715
= 5715 0
spec 6 0 514
= 5715 16
refl 437
law 5720
subst 5719 436 1 1631 5721
subst 5717 5 0 5718 5722
subst 5716 437 0 5723 5721
subst 340 0 437 5724 514
intro 5725
gen 5726
gen 5727
gen 5728
mp 442 5714 5729
intro 5730
= 9 0
+ 0 54
spec 18 0 514
spec 17 54 5734
+ 8 54
= 0 5736
= 5736 0
s 2
s 1674
= 5740 173
refl 5739
law 5742
subst 5741 2 0 1790 5743
addS 0 1
law 5745
subst 5738 5739 173 5744 5746
refl 5733
law 5748
subst 5737 5733 173 5747 5749
subst 5732 5733 196 5735 5750
gen 5751
mp 435 5731 5752
intro 5753
= 446 0
+ 8 20
= 526 28
refl 5756
law 5758
subst 5757 20 0 514 5759
= 446 5281
refl 426
law 5762
subst 5761 101 8 514 5763
subst 5755 5756 11 5760 5764
intro 5765
intro 5766
gen 5767
gen 5768
gen 5769
gen 5770
mp 433 5754 5771
intro 5772
imp 245 83
= 318 116
imp 5775 83
all 5776
imp 5777 83
imp 5778 410
imp 5779 83
= 149 116
imp 5781 83
all 5782
imp 5783 83
* 116 0
+ 5785 20
= 5786 297
imp 5787 83
all 5788
imp 5789 83
imp 5790 83
imp 5784 5791
imp 5792 83
= 101 20
imp 322 5788
imp 5795 83
imp 5794 83
imp 93 5797
= 296 297
imp 5799 83
all 5800
imp 5801 83
+ 333 101
= 5803 297
imp 5804 83
imp 5802 5805
imp 5806 83
= 2691 443
imp 5808 83
all 5809
imp 5810 83
* 297 20
+ 5812 116
= 5813 443
imp 5814 83
imp 5811 5815
imp 5816 83
= 10 443
imp 5818 83
all 5819
imp 5820 83
* 297 8
+ 5822 0
= 5823 443
imp 5824 83
imp 5821 5825
imp 5826 83
imp 1124 83
imp 40 5828
imp 5829 83
imp 5827 5830
imp 5817 5831
= 2703 658
imp 5833 83
all 5834
imp 5835 83
* 443 101
+ 5837 297
= 5838 658
imp 5839 83
imp 5836 5840
imp 5841 83
= 10 658
imp 5843 83
all 5844
imp 5845 83
+ 5513 0
= 5847 658
imp 5848 83
imp 5846 5849
imp 5850 83
imp 1512 83
imp 339 5852
imp 5853 83
imp 5851 5854
imp 5842 5855
all 5856
= 318 679
imp 5858 83
all 5859
imp 5860 83
* 658 116
+ 5862 20
= 5863 679
imp 5864 83
imp 5861 5865
imp 5866 83
= 10 679
imp 5868 83
all 5869
imp 5870 83
+ 5511 0
= 5872 679
imp 5873 83
imp 5871 5874
imp 5875 83
imp 2512 341
imp 5877 83
imp 5876 5878
imp 5867 5879
all 5880
all 5881
v n9
= 318 5883
imp 5884 83
all 5885
imp 5886 83
* 679 101
+ 5888 20
= 5889 5883
imp 5890 83
imp 5887 5891
imp 5892 83
= 10 5883
imp 5894 83
all 5895
imp 5896 83
* 679 8
+ 5898 0
= 5899 5883
imp 5900 83
imp 5897 5901
imp 5902 83
imp 5903 343
imp 5893 5904
all 5905
all 5906
all 5907
v n10
= 324 5909
imp 5910 83
imp 322 5911
imp 5912 83
= 334 5909
imp 5914 83
imp 332 5915
imp 5916 83
imp 5917 343
imp 5913 5918
all 5919
all 5920
all 5921
all 5922
spec 350 297 514
spec 5923 116 5924
spec 5908 8 5925
spec 5882 101 5926
spec 5857 0 5927
spec 5832 20 5928
mp 5807 5929 514
mp 5796 5930 514
mp 5794 514 514
intro 5932
intro 5933
mp 5798 5931 5934
intro 5935
dne 5936
intro 5937
mp 322 514 514
mp 5787 5939 514
intro 5940
mp 5796 5938 5941
mp 5794 514 5942
intro 5943
gen 5944
mp 5789 514 5945
intro 5946
dne 5947
intro 5948
mp 5790 514 514
intro 5950
intro 5951
mp 5792 514 5952
intro 5953
dne 5954
mp 5790 5949 5955
intro 5956
mp 5784 514 514
intro 5958
intro 5959
mp 5792 514 5960
intro 5961
dne 5962
mp 5784 5957 5963
intro 5964
= 196 116
imp 5966 83
all 5967
imp 5968 83
= 101 1
imp 5970 5189
imp 5969 5793
imp 5972 83
imp 5971 5973
mp 5972 514 514
intro 5975
intro 5976
mp 5974 514 5977
intro 5978
dne 5979
= 1 101
imp 5981 83
= 5 116
imp 5983 83
all 5984
imp 5985 83
imp 1865 83
imp 5987 200
imp 91 5988
spec 190 1 514
spec 5989 101 5990
spec 91 101 514
mp 5986 5991 5992
subst 171 1 101 514 2568
mp 5970 514 5994
intro 5995
mp 5982 5993 5996
mp 5969 5980 5997
mp 5793 5965 5998
intro 5999
mp 5778 514 514
mp 409 6001 514
intro 6002
mp 5780 6000 6003
mp 40 514 6004
intro 6005
gen 6006
mp 411 514 6007
intro 6008
dne 6009
intro 6010
mp 412 514 514
intro 6012
intro 6013
mp 414 514 6014
intro 6015
dne 6016
mp 412 6011 6017
intro 6018
mp 407 514 514
intro 6020
intro 6021
mp 414 514 6022
intro 6023
dne 6024
mp 407 6019 6025
intro 6026
mp 416 514 514
intro 6028
intro 6029
mp 418 514 6030
intro 6031
dne 6032
= 1 20
imp 6034 83
= 5 101
imp 6036 83
all 6037
imp 6038 83
spec 5989 20 5990
spec 91 20 514
mp 6039 6040 6041
subst 171 1 20 514 2568
mp 245 514 6043
intro 6044
mp 6035 6042 6045
mp 251 6033 6046
mp 415 6027 6047
mp 93 514 6048
intro 6049
mp 353 514 514
intro 6051
intro 6052
mp 365 514 6053
intro 6054
dne 6055
mp 245 6056 514
subst 2742 0 101 6057 2744
mp 403 514 514
intro 6059
intro 6060
mp 418 514 6061
intro 6062
dne 6063
mp 245 6064 514
subst 340 101 0 6058 6065
mp 93 514 6066
intro 6067
mp 5774 6050 6068
intro 6069
dne 6070
intro 6071
intro 6072
gen 6073
gen 6074
gen 6075
gen 6076
mp 425 5773 6077
intro 6078
imp 245 171
= 5526 116
imp 6081 83
imp 255 6082
imp 6083 83
imp 6084 83
all 6085
imp 6086 83
imp 251 6087
imp 6088 83
imp 6080 6089
imp 6090 83
imp 6091 83
all 6092
= 231 297
imp 6094 83
imp 230 6095
imp 6096 83
imp 6097 83
all 6098
imp 6099 83
imp 278 6100
imp 6101 83
imp 274 6102
imp 6103 83
imp 6104 83
all 6105
imp 6106 83
spec 286 20 514
spec 6107 8 6108
+ 8 70
= 6110 101
spec 464 70 514
+ 20 137
= 6113 0
imp 5970 246
= 136 297
imp 6116 83
imp 332 6117
imp 6118 83
imp 6119 83
all 6120
imp 6121 83
imp 5969 6122
imp 6123 83
imp 6115 6124
imp 6125 83
imp 5970 5213
+ 5785 8
= 6128 297
imp 6129 83
all 6130
imp 6131 83
imp 6132 83
imp 255 6133
imp 6134 83
imp 5969 6135
imp 6136 83
imp 6127 6137
imp 6138 83
imp 6139 6081
imp 6126 6140
= 116 1
imp 6142 246
= 196 297
imp 6144 83
all 6145
imp 6146 83
+ 5812 0
= 6148 443
imp 6149 83
imp 5821 6150
imp 6151 83
imp 6152 83
all 6153
imp 6154 83
imp 6147 6155
imp 6156 83
imp 6143 6157
imp 6158 83
imp 6142 5247
+ 450 8
= 6161 443
imp 6162 83
all 6163
imp 6164 83
imp 6165 83
imp 332 6166
imp 6167 83
imp 6147 6168
imp 6169 83
imp 6160 6170
imp 6171 83
imp 6172 335
imp 6159 6173
all 6174
= 257 658
imp 6176 83
imp 255 6177
imp 6178 83
imp 6179 83
all 6180
imp 6181 83
imp 251 6182
imp 6183 83
imp 247 6184
imp 6185 83
= 231 443
imp 5411 6187
imp 6186 6188
all 6189
all 6190
spec 378 101 514
spec 6191 20 6192
spec 6175 0 6193
spec 6141 8 6194
mp 6091 6195 514
mp 419 6196 514
* 0 20
+ 6198 8
+ 137 20
= 0 6200
= 6200 45
* 0 101
= 354 6203
spec 66 20 514
spec 6204 0 6205
refl 382
law 6207
subst 6202 70 6198 6206 6208
subst 6201 382 6199 6209 6208
+ 8 6198
= 28 45
spec 18 8 514
spec 6212 6198 6213
= 6113 28
refl 6110
law 6216
subst 6215 70 6198 6206 6217
subst 6114 6211 6199 6214 6218
subst 6114 6199 382 6210 6219
subst 6114 382 101 6197 6220
mp 6111 6112 6221
intro 6222
mp 466 514 6223
intro 6224
gen 6225
mp 6093 6109 6226
intro 6227
dne 6228
intro 6229
gen 6230
gen 6231
gen 6232
mp 401 6079 6233
intro 6234
imp 5970 245
+ 323 0
= 6237 297
imp 6238 83
imp 332 6239
imp 6240 83
imp 6241 83
all 6242
imp 6243 83
imp 5969 6244
imp 6245 83
imp 6236 6246
imp 6247 83
imp 6139 261
imp 6248 6249
imp 5969 6250
imp 6172 338
imp 6159 6252
imp 6147 6253
all 6254
imp 6187 83
imp 230 6256
imp 6257 83
imp 5411 6258
imp 6186 6259
imp 251 6260
all 6261
all 6262
spec 372 101 514
spec 6263 20 6264
spec 6255 8 6265
spec 6251 0 6266
mp 251 6267 6046
mp 268 6268 514
mp 366 6269 514
mp 232 514 514
intro 6271
intro 6272
mp 234 6270 6273
intro 6274
dne 6275
mp 232 514 6276
intro 6277
+ 256 8
= 6279 0
= 6279 16
= 256 0
= 256 6198
refl 69
law 6284
subst 6283 20 1 514 6285
subst 6282 605 1 1642 6286
refl 231
law 6288
subst 6281 69 1 6287 6289
subst 6280 5 0 5718 6290
subst 6280 0 101 6057 6291
mp 232 514 6292
intro 6293
mp 5774 6278 6294
intro 6295
dne 6296
intro 6297
intro 6298
gen 6299
gen 6300
gen 6301
gen 6302
mp 379 6235 6303
intro 6304
mp 265 514 514
intro 6306
intro 6307
mp 267 514 6308
intro 6309
dne 6310
mp 251 6311 514
= 6279 116
imp 6313 83
imp 5784 6314
imp 6315 83
* 297 116
+ 6317 0
= 6318 443
imp 6319 83
imp 5821 6320
imp 6321 83
= 8 20
imp 6323 83
imp 1118 6324
= 149 297
imp 6326 83
all 6327
imp 6328 83
+ 323 8
= 6330 297
imp 6331 83
imp 6329 6332
imp 6333 83
= 318 443
imp 6335 83
all 6336
imp 6337 83
+ 6317 20
= 6339 443
imp 6340 83
imp 6338 6341
imp 6342 83
imp 5827 5878
imp 6343 6344
= 296 658
imp 6346 83
all 6347
imp 6348 83
* 443 297
+ 6350 101
= 6351 658
imp 6352 83
imp 6349 6353
imp 6354 83
imp 1118 83
imp 2517 6356
imp 6357 83
imp 5851 6358
imp 6355 6359
all 6360
* 658 443
+ 6362 20
= 6363 679
imp 6364 83
imp 5861 6365
imp 6366 83
imp 3273 341
imp 6368 83
imp 5876 6369
imp 6367 6370
all 6371
all 6372
spec 5908 101 5925
spec 6373 8 6374
spec 6361 0 6375
spec 6345 20 6376
mp 6334 6377 514
mp 5796 6378 514
mp 6323 514 514
intro 6380
intro 6381
mp 6325 6379 6382
intro 6383
dne 6384
subst 6322 8 20 6385 514
intro 6386
mp 5796 6387 5941
mp 328 514 6388
intro 6389
gen 6390
mp 5789 514 6391
intro 6392
dne 6393
intro 6394
mp 5790 6395 5955
intro 6396
mp 5784 6397 5963
intro 6398
mp 5969 5980 514
mp 5793 6399 6400
intro 6401
mp 258 514 514
intro 6403
intro 6404
mp 260 514 6405
intro 6406
dne 6407
mp 258 6402 6408
intro 6409
mp 255 514 514
intro 6411
intro 6412
mp 260 514 6413
intro 6414
dne 6415
mp 255 6410 6416
intro 6417
mp 261 6418 514
mp 6316 514 6419
intro 6420
gen 6421
mp 263 6312 6422
intro 6423
dne 6424
intro 6425
intro 6426
intro 6427
gen 6428
gen 6429
gen 6430
gen 6431
mp 373 6305 6432
intro 6433
= 297 173
imp 6435 83
all 6436
spec 201 116 514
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
imp 97 200
imp 278 6453
all 6454
spec 114 54 514
spec 6455 148 6456
spec 6452 116 6457
imp 91 206
spec 155 1 514
spec 6459 20 6460
mp 6039 6461 6041
mp 6442 6458 6462
intro 5939
intro 6464
mp 327 514 6465
intro 6466
dne 6467
mp 322 6463 6468
mp 6147 6438 6469
= 116 20
imp 339 83
imp 6471 6472
imp 6473 83
= 296 9
imp 6475 83
all 6476
imp 6477 83
* 173 116
+ 6479 101
= 6480 443
imp 6481 83
imp 6478 6482
imp 6483 83
* 173 20
+ 6485 8
= 6486 443
imp 6487 83
imp 153 6488
imp 6489 83
= 3965 101
imp 6491 83
all 6492
imp 6493 83
= 3979 8
imp 6495 83
all 6496
imp 6497 83
imp 5493 1512
imp 6498 6499
spec 194 116 514
spec 6500 20 6501
= 318 148
imp 6503 83
all 6504
imp 6505 83
* 9 101
+ 6507 20
= 6508 658
+ 58 116
= 6510 658
imp 6511 5451
imp 6509 6512
imp 6506 6513
= 296 208
imp 6515 83
all 6516
imp 6517 83
* 148 8
+ 6519 101
= 6520 679
* 148 0
+ 6522 297
= 6523 679
imp 6524 184
imp 6521 6525
imp 6518 6526
all 6527
= 2691 295
imp 6529 83
all 6530
imp 6531 83
* 208 8
+ 6533 116
= 6534 5883
+ 213 20
= 6536 5883
imp 6537 184
imp 6535 6538
imp 6532 6539
all 6540
all 6541
= 304 5909
= 307 5909
imp 6544 184
imp 6543 6545
imp 302 6546
all 6547
all 6548
all 6549
v n11
= 304 6551
= 307 6551
imp 6553 184
imp 6552 6554
imp 302 6555
all 6556
all 6557
all 6558
all 6559
spec 316 443 514
spec 6560 0 6561
spec 6550 8 6562
spec 6542 101 6563
spec 6528 20 6564
spec 6514 116 6565
mp 153 6566 514
mp 6487 6567 514
mp 6481 6568 514
mp 6494 6502 6569
= 2691 148
imp 6571 83
all 6572
imp 6573 83
* 9 297
+ 6575 116
= 6576 658
+ 58 20
= 6578 658
imp 6579 5493
imp 6577 6580
imp 6574 6581
= 2703 208
imp 6583 83
all 6584
imp 6585 83
+ 6519 297
= 6587 679
+ 6522 101
= 6589 679
imp 6590 184
imp 6588 6591
imp 6586 6592
all 6593
= 2717 295
imp 6595 83
all 6596
imp 6597 83
+ 6533 443
= 6599 5883
imp 6600 6538
imp 6598 6601
all 6602
all 6603
spec 6550 101 6562
spec 6604 8 6605
spec 6594 116 6606
spec 6582 20 6607
mp 6478 6608 514
mp 6481 6609 514
mp 6487 6610 514
mp 3953 6570 6611
mp 6471 514 6612
+ 6479 8
= 6480 6614
= 5431 45
imp 6616 6471
= 5289 16
imp 6618 2517
all 6619
spec 49 101 514
spec 6620 8 6621
spec 6617 6479 6622
= 6576 0
= 658 0
= 6508 6578
refl 116
law 6627
subst 5247 116 20 6612 6628
refl 6486
law 6630
subst 6626 20 116 6629 6631
= 0 6508
subst 6633 6486 443 514 6631
subst 6625 6486 6614 6632 6634
subst 6624 443 6614 6635 514
mp 6615 6623 6636
mp 339 6613 6637
intro 6638
intro 6639
mp 6487 514 514
intro 6641
intro 6642
mp 6489 514 6643
intro 6644
dne 6645
mp 6487 6640 6646
intro 6647
mp 153 514 514
intro 6649
intro 6650
mp 6489 514 6651
intro 6652
dne 6653
mp 153 6648 6654
intro 6655
= 318 8
imp 6657 83
all 6658
imp 6659 83
+ 6203 20
= 6661 658
imp 6662 83
imp 6660 6663
imp 6664 83
subst 6665 297 173 514 514
mp 6490 6656 6666
intro 6667
mp 6481 514 514
intro 6669
intro 6670
mp 6483 514 6671
intro 6672
dne 6673
mp 6481 6668 6674
intro 6675
mp 6478 514 514
intro 6677
intro 6678
mp 6483 514 6679
intro 6680
dne 6681
mp 6478 6676 6682
intro 6683
+ 5537 116
= 6685 658
imp 6686 83
imp 5079 6687
imp 6688 83
subst 6689 297 173 514 514
mp 6484 6684 6690
mp 6474 514 6691
intro 6692
gen 6693
mp 6437 6470 6694
intro 6695
dne 6696
intro 6697
intro 6698
gen 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
mp 351 6434 6705
intro 6706
* 298 20
+ 6708 116
s 6709
+ 6710 0
= 6711 6709
imp 6712 83
all 6713
imp 6714 83
spec 161 304 514
* 298 8
+ 6717 101
+ 6718 0
= 6719 6709
imp 6720 83
all 6721
imp 6722 83
= 6711 6718
imp 6724 83
all 6725
imp 6726 83
* 950 101
+ 6728 297
s 6729
+ 6730 0
* 950 20
+ 6732 116
= 6731 6733
imp 6734 83
all 6735
imp 6736 83
+ 6733 0
= 6738 8
imp 6739 83
all 6740
imp 6741 83
= 6731 8
imp 6743 83
all 6744
imp 6745 83
imp 6742 6746
imp 6737 6747
* 2611 116
+ 6749 443
s 6750
+ 6751 0
= 6752 20
imp 6753 83
all 6754
imp 6755 83
= 6752 8
imp 6757 83
all 6758
imp 6759 83
imp 97 6760
imp 6756 6761
all 6762
s 304
spec 114 6764 514
spec 6763 307 6765
spec 6748 304 6766
+ 6708 298
+ 6768 0
= 6769 6718
imp 6770 83
all 6771
imp 6772 83
= 6711 6768
imp 6774 83
all 6775
imp 6776 83
+ 6728 950
= 6731 6778
imp 6779 83
all 6780
imp 6781 83
+ 6778 0
= 6783 8
imp 6784 83
all 6785
imp 6786 83
imp 6787 6746
imp 6782 6788
+ 303 295
spec 6763 6790 6765
spec 6789 307 6791
+ 6708 295
+ 6793 0
= 6794 6768
imp 6795 83
all 6796
imp 6797 83
= 6711 6793
imp 6799 83
all 6800
imp 6801 83
+ 6728 298
= 6731 6803
imp 6804 83
all 6805
imp 6806 83
+ 6803 0
= 6808 8
imp 6809 83
all 6810
imp 6811 83
imp 6812 6746
imp 6807 6813
+ 303 208
spec 6763 6815 6765
spec 6814 6790 6816
= 6764 6815
= 6710 0
imp 6819 6746
spec 99 6764 514
spec 6820 6815 6821
= 0 6793
addS 303 101
law 6824
refl 6815
law 6826
subst 6823 6815 6764 6825 6827
mp 6818 6822 6828
mp 6802 6817 6829
+ 6708 0
= 6831 6708
imp 6832 83
all 6833
imp 6834 83
+ 6728 0
= 6836 6728
imp 6837 83
all 6838
imp 6839 83
+ 6728 8
= 6808 6841
imp 6842 83
all 6843
imp 6844 83
imp 5079 6845
imp 6840 6846
+ 6749 0
= 6848 6749
imp 6849 83
all 6850
imp 6851 83
+ 6749 20
+ 6853 0
+ 6749 8
= 6854 6855
imp 6856 83
all 6857
imp 6858 83
imp 97 6859
imp 6852 6860
all 6861
s 679
* 6863 297
+ 6864 0
= 6865 101
imp 6866 83
all 6867
imp 6868 83
+ 6864 20
+ 6870 0
= 6871 124
imp 6872 83
all 6873
imp 6874 83
imp 97 6875
imp 6869 6876
all 6877
all 6878
spec 133 303 514
spec 6879 303 6880
spec 6862 208 6881
spec 6847 295 6882
spec 86 303 514
mp 6835 6883 6884
mp 302 6885 514
mp 6798 6830 6886
mp 6777 6792 6887
+ 6717 0
= 6889 6718
imp 6890 83
all 6891
imp 6892 83
= 6769 6717
imp 6894 83
all 6895
imp 6896 83
= 6783 6732
imp 6898 83
all 6899
imp 6900 83
+ 6732 0
= 6902 8
imp 6903 83
all 6904
imp 6905 83
imp 6906 6787
imp 6901 6907
+ 6749 2611
+ 6909 0
= 6910 20
imp 6911 83
all 6912
imp 6913 83
= 6910 8
imp 6915 83
all 6916
imp 6917 83
imp 97 6918
imp 6914 6919
all 6920
spec 114 6790 514
spec 6921 306 6922
spec 6908 307 6923
* 298 148
+ 6925 0
= 6926 6717
imp 6927 83
all 6928
imp 6929 83
= 6769 6925
imp 6931 83
all 6932
imp 6933 83
* 950 208
= 6783 6935
imp 6936 83
all 6937
imp 6938 83
+ 6935 0
= 6940 8
imp 6941 83
all 6942
imp 6943 83
imp 6944 6787
imp 6939 6945
* 295 9
spec 6921 6947 6922
spec 6946 306 6948
= 6790 6947
= 6768 0
imp 6951 6787
spec 99 6790 514
spec 6952 6947 6953
= 0 6925
mulS 295 8
law 6956
refl 6947
law 6958
subst 6955 6947 6790 6957 6959
mp 6950 6954 6960
mp 6934 6949 6961
= 2691 298
imp 6963 83
all 6964
imp 6965 83
= 2703 950
imp 6967 83
all 6968
imp 6969 83
* 950 8
= 6940 6971
imp 6972 83
all 6973
imp 6974 83
imp 6660 6975
imp 6970 6976
= 2717 2611
imp 6978 83
all 6979
imp 6980 83
* 2611 20
+ 6982 0
* 2611 8
= 6983 6984
imp 6985 83
all 6986
imp 6987 83
imp 97 6988
imp 6981 6989
all 6990
+ 6863 0
= 6992 101
imp 6993 83
all 6994
imp 6995 83
* 6863 20
+ 6997 0
= 6998 137
imp 6999 83
all 7000
imp 7001 83
imp 97 7002
imp 6996 7003
all 7004
all 7005
spec 146 295 514
spec 7006 295 7007
spec 6991 9 7008
spec 6977 0 7009
spec 86 295 514
mp 6966 7010 7011
mp 166 7012 514
mp 6930 6962 7013
mp 6897 6924 7014
= 307 307
spec 6891 20 514
refl 307
law 7018
mp 7016 7017 7019
intro 7020
mp 6893 7015 7021
mp 6773 6888 7022
mp 6727 6767 7023
= 307 304
= 6718 0
imp 7026 6742
spec 99 307 514
spec 7027 304 7028
= 0 6709
refl 304
law 7031
subst 7030 304 297 514 7032
subst 7026 297 304 7033 514
mp 7025 7029 7034
mp 6723 7024 7035
mp 6715 6716 7036
intro 7037
mp 513 516 514
mp 166 7038 7039
intro 7040
dne 7041
intro 7042
intro 7043
intro 7044
gen 7045
gen 7046
gen 7047
gen 7048
gen 7049
gen 7050
mp 317 6707 7051
intro 7052
imp 2742 83
spec 190 0 514
spec 189 8 7055
imp 110 83
imp 7057 397
spec 186 8 514
spec 7058 0 7059
mp 180 7060 514
mp 184 7056 7061
imp 340 110
spec 99 8 514
spec 7063 0 7064
subst 2742 0 8 514 2744
mp 93 7065 7066
mp 97 514 7067
intro 7068
mp 7054 7062 7069
intro 7070
gen 7071
gen 7072
mp 294 7053 7073
intro 7074
= 231 116
imp 7076 83
imp 230 7077
imp 7078 83
imp 7079 83
all 7080
imp 7081 83
imp 7082 83
all 7083
imp 7084 83
imp 200 7085
spec 243 8 514
spec 7086 0 7087
spec 5989 0 5990
spec 91 0 514
mp 91 7089 7090
subst 171 1 0 514 2568
mp 171 514 7092
intro 7093
mp 5987 7091 7094
mp 200 7088 7095
imp 6093 83
imp 5970 171
imp 338 83
all 7099
imp 7100 83
imp 5969 7101
imp 7102 83
imp 7098 7103
imp 7104 83
imp 7105 83
all 7106
imp 7107 83
spec 7106 8 514
imp 261 6248
imp 338 6159
all 7111
imp 6258 6186
all 7113
all 7114
spec 272 101 514
spec 7115 20 7116
spec 7112 8 7117
spec 7110 0 7118
mp 235 7119 514
mp 268 7109 7120
intro 7121
mp 7108 514 7122
intro 7123
gen 7124
mp 237 514 7125
intro 7126
dne 7127
mp 7097 514 7128
intro 7129
gen 7130
mp 240 7096 7131
intro 7132
dne 7133
mp 285 514 7134
intro 7135
imp 171 2562
* 8 1
+ 7138 0
= 7139 20
imp 7140 83
imp 291 7141
imp 7142 83
imp 7143 83
all 7144
imp 7145 83
imp 200 7146
imp 7147 83
imp 7137 7148
imp 7149 83
spec 283 1 514
intro 2568
mp 7137 514 7152
imp 200 5987
spec 169 1 514
spec 7154 0 7155
mp 200 7156 514
subst 2742 0 1 514 2744
mp 1865 7157 7158
intro 7159
dne 7160
intro 7161
mp 7147 7153 7162
intro 7163
mp 7150 7151 7164
intro 7165
mp 285 514 7166
intro 7167
mp 172 7136 7168
intro 7169
dne 7170
gen 7171
gen 7172
mp 287 7075 7173
intro 7174
spec 7154 20 7155
= 196 148
imp 7177 83
all 7178
imp 7179 83
imp 166 200
imp 7180 7181
spec 6455 173 6456
spec 7182 20 7183
spec 6459 0 6460
mp 91 7185 7090
mp 206 7184 7186
mp 230 514 514
intro 7188
intro 7189
mp 234 514 7190
intro 7191
dne 7192
mp 230 7187 7193
mp 251 7176 7194
subst 352 20 1 514 5270
mp 6034 7195 7196
intro 7197
dne 7198
intro 7199
mp 247 514 7200
spec 262 0 514
mp 235 7202 514
intro 7203
intro 7204
mp 265 7201 7205
intro 7206
intro 7207
gen 7208
gen 7209
gen 7210
gen 7211
mp 273 7175 7212
intro 7213
spec 201 0 514
mp 200 7215 514
imp 6087 83
all 7217
imp 7218 83
imp 6100 83
all 7220
imp 7221 83
refl 8
law 7223
subst 380 8 173 514 7224
= 10 148
imp 7226 83
all 7227
imp 7228 83
+ 6522 8
= 7230 116
imp 7231 83
all 7232
imp 7233 83
imp 7234 83
imp 7229 7235
imp 7236 83
imp 7237 83
all 7238
spec 225 0 514
spec 224 20 7240
= 10 295
imp 7242 83
all 7243
imp 7244 83
+ 6533 0
= 7246 297
imp 7247 83
imp 7245 7248
imp 7249 83
imp 7250 83
all 7251
imp 7252 83
imp 7253 83
all 7254
imp 7255 83
= 10 298
imp 7257 83
all 7258
imp 7259 83
+ 303 0
= 7261 443
imp 7262 83
imp 7260 7263
imp 7264 83
imp 7265 83
all 7266
imp 7267 83
imp 7268 83
all 7269
imp 7270 83
spec 7269 0 514
= 149 208
imp 7273 83
all 7274
imp 7275 83
imp 7276 7232
imp 7277 83
spec 7251 8 514
mp 7276 514 514
mp 7231 7280 514
intro 7281
mp 7278 7279 7282
intro 7283
mp 7253 7272 7284
intro 7285
mp 7271 514 7286
intro 7287
gen 7288
mp 7233 514 7289
intro 7290
dne 7291
intro 7292
mp 7234 514 514
intro 7294
intro 7295
mp 7236 514 7296
intro 7297
dne 7298
mp 7234 7293 7299
intro 7300
mp 7229 514 514
intro 7302
intro 7303
mp 7236 514 7304
intro 7305
dne 7306
mp 7229 7301 7307
intro 7308
mp 7237 7309 514
mp 7256 514 7310
intro 7311
gen 7312
mp 7239 7241 7313
intro 7314
dne 7315
subst 7222 173 8 7225 7316
mp 7219 514 7317
intro 7318
gen 7319
mp 176 7216 7320
intro 7321
dne 7322
intro 7323
gen 7324
gen 7325
mp 244 7214 7326
intro 7327
= 214 148
imp 7329 83
all 7330
imp 7331 83
imp 7332 83
imp 212 7333
imp 7334 83
imp 7335 83
all 7336
imp 7337 83
imp 224 7338
all 7339
= 7230 1
imp 7341 83
all 7342
imp 7343 83
imp 7344 83
imp 7229 7345
imp 7346 83
imp 7347 83
all 7348
imp 7349 83
ind 224
+ 58 1
= 7352 1
imp 7353 83
all 7354
imp 7355 83
imp 7356 83
imp 206 7357
imp 7358 83
spec 7348 1 514
spec 206 0 514
mp 206 514 7361
* 173 1
+ 7363 1
= 7364 1
spec 7354 1 514
* 9 1
+ 7367 1
= 7368 0
mul0 173
law 7370
add0 7363
law 7372
subst 7369 7363 1 7371 7373
mp 7365 7366 7374
intro 7375
mp 7356 7362 7376
intro 7377
mp 7359 7360 7378
intro 7379
mp 7350 7351 7380
+ 306 8
= 7382 208
imp 7383 83
all 7384
imp 7385 83
imp 7386 83
imp 7245 7387
imp 7388 83
imp 7389 83
all 7390
imp 7391 83
mp 218 514 514
intro 7393
intro 7394
mp 220 514 7395
intro 7396
dne 7397
* 298 0
+ 7399 8
= 7400 295
imp 7401 83
all 7402
imp 7403 83
imp 7404 83
imp 7260 7405
imp 7406 83
imp 7407 83
all 7408
imp 7409 83
= 9 208
imp 7411 83
s 148
+ 7413 0
= 7414 295
imp 7415 83
all 7416
imp 7417 83
+ 306 148
= 7419 208
imp 7420 83
all 7421
imp 7422 83
imp 7423 83
imp 7418 7424
imp 7425 83
spec 7408 9 514
= 149 295
imp 7428 83
all 7429
imp 7430 83
= 148 0
imp 7432 83
s 208
+ 7434 0
= 7435 8
imp 7436 83
all 7437
imp 7438 83
imp 7433 7439
imp 6660 7440
spec 190 9 514
spec 7441 208 7442
mp 7431 7443 514
mp 7412 7444 514
mp 7418 514 7445
+ 213 9
= 7447 148
spec 7421 0 514
+ 303 148
= 7450 0
s 214
+ 303 20
s 7453
= 7454 173
refl 7452
law 7456
subst 7455 214 20 514 7457
addS 213 8
law 7459
subst 7451 7452 148 7458 7460
mp 7448 7449 7461
intro 7462
mp 7423 7446 7463
intro 7464
mp 7426 7427 7465
intro 7466
mp 7410 514 7467
intro 7468
+ 306 1
= 7470 208
imp 7471 83
all 7472
imp 7473 83
imp 7474 83
imp 6446 7475
imp 7476 83
spec 7408 1 514
spec 206 101 514
mp 6446 514 7479
* 208 173
+ 7481 1
= 7482 148
spec 7472 173 514
+ 6947 1
= 7485 0
+ 213 208
= 6790 0
+ 64 0
+ 64 148
= 7489 7490
= 0 295
= 0 148
refl 9
law 7494
subst 7493 9 208 514 7495
refl 208
law 7497
subst 7492 208 9 7496 7498
+ 58 9
refl 7500
law 7501
subst 7491 9 208 7499 7502
subst 7488 7447 148 7461 7503
mulS 208 0
law 7505
add0 7481
law 7507
subst 7486 7481 7487 7506 7508
subst 7486 7487 148 7504 7509
mp 7483 7484 7510
intro 7511
mp 7474 7480 7512
intro 7513
mp 7477 7478 7514
intro 7515
mp 7410 514 7516
intro 7517
mp 7412 7469 7518
intro 7519
dne 7520
mp 7410 514 7521
intro 7522
gen 7523
mp 217 7398 7524
intro 7525
dne 7526
intro 7527
mp 212 514 514
intro 7529
intro 7530
mp 220 514 7531
intro 7532
dne 7533
mp 212 7528 7534
mp 7392 514 7535
intro 7536
gen 7537
mp 223 514 7538
intro 7539
dne 7540
intro 7541
gen 7542
mp 7340 7381 7543
gen 7544
mp 226 7328 7545
intro 7546
gen 7186
mp 207 7547 7548
intro 7549
spec 178 0 514
mp 172 7551 7160
intro 7552
gen 7553
mp 202 7550 7554
intro 7555
= 149 20
imp 7557 83
all 7558
imp 7559 83
spec 161 8 514
= 318 20
imp 7562 83
all 7563
imp 7564 83
imp 97 6660
imp 7565 7566
= 296 20
imp 7568 83
all 7569
imp 7570 83
imp 97 6450
imp 7571 7572
all 7573
spec 114 9 514
spec 7574 0 7575
spec 7567 8 7576
imp 341 6660
imp 110 7578
spec 190 8 514
spec 7579 0 7580
mp 97 7581 514
mp 167 7582 514
mp 166 7577 7583
mp 184 7584 514
mp 7560 7561 7585
intro 7586
dne 7587
intro 7588
intro 7589
gen 7590
gen 7591
mp 195 7556 7592
intro 7593
mp 172 7551 514
spec 2688 0 514
+ 295 8
= 7597 0
= 0 122
refl 124
law 7600
subst 7599 124 20 514 7601
subst 352 20 124 7602 5270
= 7597 117
+ 54 5281
+ 101 173
+ 116 9
= 0 7607
= 7607 0
+ 101 196
+ 54 8
+ 116 7611
= 7612 0
+ 54 102
+ 54 2696
= 7615 196
= 117 5431
spec 18 101 514
spec 7617 0 7618
refl 7614
law 7620
subst 7616 102 5281 7619 7621
+ 116 196
+ 54 117
= 7623 7624
+ 297 11
+ 8 3965
= 7626 7627
all 7628
spec 37 101 514
spec 7629 54 7630
spec 7625 0 7631
subst 7613 7614 7605 7622 7632
= 7607 117
refl 7606
law 7635
subst 7634 173 196 5751 7636
subst 7609 7610 7605 7633 7637
subst 7608 7606 7605 7638 7636
+ 907 0
+ 1297 8
= 7641 0
+ 1297 0
= 7643 7624
+ 7611 0
+ 54 11
= 7645 7646
all 7647
spec 26 54 514
spec 7648 101 7649
spec 7644 0 7650
subst 7642 7614 7605 7622 7651
= 7597 16
+ 101 54
spec 7617 54 7618
= 0 478
= 478 0
s 1600
s 3309
= 7659 173
refl 7658
law 7661
subst 7660 1600 101 1602 7662
addS 101 1
law 7664
subst 7657 7658 208 7663 7665
refl 7654
law 7667
subst 7656 7654 208 7666 7668
subst 1296 7654 907 7655 7669
refl 318
law 7671
subst 7653 208 907 7670 7672
subst 7598 7640 7605 7652 7673
subst 7598 7605 7606 7639 7674
subst 7604 173 8 7225 7675
subst 7598 124 20 7603 7676
mp 7562 7596 7677
intro 7678
mp 2690 514 7679
intro 7680
gen 7681
mp 176 7595 7682
intro 7683
dne 7684
mp 7565 514 7685
intro 7686
= 101 102
= 0 1600
refl 1746
law 7690
subst 7689 1746 20 1748 7691
subst 7688 1 0 7158 7692
subst 1118 28 8 514 7693
mp 40 514 7694
intro 7695
dne 7696
mp 7565 514 7697
intro 7698
mp 172 7687 7699
intro 7700
dne 7701
mp 7565 514 7702
intro 7703
gen 7704
mp 96 514 7705
intro 7706
dne 7707
intro 7708
intro 7709
gen 7710
gen 7711
mp 191 7594 7712
intro 7713
imp 166 83
= 11 148
imp 7716 83
all 7717
imp 7718 83
imp 7715 7719
all 7720
imp 186 7721
all 7722
imp 91 83
= 11 1
imp 7725 83
all 7726
imp 7727 83
imp 7724 7728
all 7729
ind 186
mp 91 514 7090
intro 7732
dne 7733
intro 7734
gen 7735
mp 7730 7731 7736
= 28 208
imp 7738 83
all 7739
imp 7740 83
= 11 295
imp 7742 83
all 7743
imp 7744 83
spec 155 0 514
spec 154 20 7746
imp 2646 83
imp 7748 5451
spec 7749 0 514
imp 2646 6478
spec 155 20 514
spec 7751 0 7752
mp 110 7753 514
subst 6450 173 8 7225 7754
mp 7565 514 7755
intro 7756
mp 7057 7750 7757
mp 397 7747 7758
subst 7745 173 8 7225 7759
mp 7741 514 7760
intro 7761
gen 7762
mp 176 7595 7763
intro 7764
dne 7765
mp 7719 514 7766
intro 7767
= 11 208
imp 7769 83
all 7770
imp 7771 83
spec 91 9 514
subst 7772 1 0 7158 7773
mp 7719 514 7774
intro 7775
mp 172 7768 7776
intro 7777
dne 7778
intro 7779
gen 7780
intro 7781
gen 7782
mp 7723 7737 7783
mp 187 7714 7784
intro 7785
= 173 1
imp 7787 83
= 9 173
imp 7789 83
all 7790
imp 7791 83
imp 7788 7792
imp 178 7793
all 7794
imp 2562 83
= 1 173
imp 7797 83
all 7798
imp 7799 83
imp 7796 7800
ind 178
mp 2562 514 2568
intro 7803
dne 7804
intro 7805
mp 7801 7802 7806
= 173 173
spec 7790 0 514
refl 173
law 7810
mp 7808 7809 7811
intro 7812
intro 7813
intro 7814
gen 7815
mp 7795 7807 7816
mp 179 7786 7817
intro 7818
mp 166 7577 514
spec 99 0 514
spec 98 8 7821
subst 380 8 0 514 7224
mp 2742 7822 7823
mp 184 7820 7824
mp 7560 7561 7825
intro 7826
intro 7827
gen 7828
gen 7829
mp 170 7819 7830
intro 7831
nz 0
law 7833
+ 8 173
= 7835 1674
+ 0 9
= 7837 2
= 9 1
imp 7838 7839
+ 0 148
= 7841 16
= 148 8
imp 7842 7843
all 7844
spec 49 173 514
spec 7845 1 7846
spec 7840 8 7847
+ 20 9
= 7849 0
+ 148 8
= 7851 0
= 0 1746
refl 1674
law 7854
subst 7853 1674 8 1676 7855
subst 7852 8 1674 7856 514
+ 54 16
= 0 7851
+ 1517 8
= 7860 0
+ 54 21
= 7862 196
spec 6212 0 6213
refl 7646
law 7865
subst 7863 11 16 7864 7866
+ 1517 0
+ 54 28
= 7868 7869
spec 7648 8 7649
spec 7870 0 7871
subst 7861 7646 7858 7867 7872
= 7851 16
spec 6212 54 6213
+ 20 54
= 0 7876
= 7876 0
s 1746
= 7879 173
refl 5740
law 7881
subst 7880 1674 8 1676 7882
addS 8 1
law 7884
subst 7878 5740 9 7883 7885
refl 5736
law 7887
subst 7877 5736 9 7886 7888
subst 7432 5736 7611 7875 7889
refl 10
law 7891
subst 7874 9 7611 7890 7892
subst 7852 7645 7858 7873 7893
subst 7859 10 7858 7894 7892
+ 8 196
+ 20 7611
= 7897 0
+ 20 196
= 7899 7869
+ 101 11
+ 8 102
= 7901 7902
all 7903
spec 37 8 514
spec 7904 54 7905
spec 7900 0 7906
subst 7898 7646 7858 7867 7907
= 7849 28
refl 7835
law 7910
subst 7909 173 196 5751 7911
subst 7850 7896 7858 7908 7912
subst 7850 7858 10 7895 7913
subst 7850 10 1674 7857 7914
mp 7836 7848 7915
mp 7787 7834 7916
mp 83 514 7917
intro 7918
gen 7919
mp 159 514 7920
intro 7921
dne 7922
intro 7923
gen 7924
mp 162 7832 7925
intro 7926
spec 6504 0 514
= 581 173
= 0 124
refl 28
law 7931
subst 7930 28 8 514 7932
subst 380 8 28 7933 7224
= 581 0
+ 54 45
s 28
s 124
= 0 7938
= 7938 0
+ 45 54
+ 8 101
+ 7942 54
= 7943 0
+ 0 1517
= 7896 7646
spec 37 0 514
spec 36 54 7947
spec 7946 20 7948
+ 0 7876
+ 8 7654
= 7951 11
= 102 5281
spec 18 20 514
spec 7953 54 7954
refl 7950
law 7956
subst 7952 7876 1517 7955 7957
+ 7942 0
= 7959 7902
spec 26 0 514
spec 25 20 7961
spec 7960 54 7962
subst 7944 7950 7945 7958 7963
subst 7944 7945 7936 7949 7964
s 45
= 0 7943
+ 45 1
s 7968
+ 7942 1
s 7970
= 7971 173
add0 45
law 7973
refl 7969
law 7975
subst 7972 7968 45 7974 7976
addS 45 1
law 7978
subst 7944 7969 7966 7977 7979
refl 7941
law 7981
subst 7967 7941 7966 7980 7982
= 7938 173
spec 7953 0 7954
refl 7937
law 7986
subst 7984 28 45 7985 7987
subst 7940 7966 7941 7983 7988
subst 7940 7941 7936 7965 7989
subst 7939 7937 7936 7990 7987
+ 907 8
= 7992 0
+ 54 124
= 7994 196
refl 7869
law 7996
subst 7995 28 45 7985 7997
= 7640 7614
spec 7648 20 7649
spec 7999 0 8000
subst 7993 7869 7936 7998 8001
= 581 16
= 208 0
= 0 7654
= 7654 0
= 7658 173
refl 7879
law 8008
subst 8007 1746 20 1748 8009
addS 20 1
law 8011
subst 8006 7879 148 8010 8012
refl 7876
law 8014
subst 8005 7876 148 8013 8015
subst 8004 7876 1517 7955 8016
refl 149
law 8018
subst 8003 148 1517 8017 8019
subst 7935 7868 7936 8002 8020
subst 7935 7936 7937 7991 8021
subst 7929 28 8 7934 8022
mp 150 7928 8023
intro 8024
mp 6506 514 8025
intro 8026
gen 8027
mp 96 514 8028
intro 8029
dne 8030
intro 8031
gen 8032
gen 8033
mp 156 7927 8034
intro 8035
* 297 101
+ 8037 0
= 8038 135
imp 8039 83
all 8040
imp 8041 83
* 443 116
+ 8043 0
= 8044 8037
imp 8045 83
all 8046
imp 8047 83
* 8 101
+ 8049 5785
+ 8037 8050
= 8051 135
spec 8046 8050 514
* 20 116
+ 8054 64
+ 8043 8055
= 8056 6203
= 0 3984
refl 2709
law 8059
subst 8058 2709 116 514 8060
subst 5247 116 2709 8061 6628
* 3984 8
+ 8054 8063
+ 8043 8064
* 3984 0
= 8065 8066
= 0 2696
refl 102
law 8069
subst 8068 102 20 514 8070
subst 352 20 102 8071 5270
= 8065 0
* 101 297
+ 8049 8074
+ 5537 8075
+ 64 8076
* 2709 102
* 3984 2696
= 0 8079
= 8079 0
+ 8 297
* 8082 5281
+ 20 443
+ 8 116
* 8084 8085
= 8086 0
+ 64 8049
+ 5537 8074
+ 8088 8089
* 8 20
+ 8091 8054
* 116 443
+ 5544 8093
+ 8092 8094
= 8095 0
+ 8049 8089
+ 64 8097
+ 8054 8094
+ 8091 8099
+ 8091 0
= 8100 8101
+ 8054 5579
+ 8054 0
+ 5544 8104
= 8103 8105
+ 8074 11
+ 8074 0
+ 8 8108
= 8107 8109
all 8110
spec 37 8049 514
spec 8111 5537 8112
spec 8106 8074 8113
refl 8098
law 8115
subst 8102 8097 8076 8114 8116
+ 8092 0
+ 8091 8104
= 8118 8119
* 20 101
+ 8121 8
+ 8122 0
+ 8121 11
= 8123 8124
all 8125
spec 26 64 514
spec 8126 8049 8127
spec 8120 8089 8128
subst 8096 8098 8077 8117 8129
* 8 5281
* 297 5281
+ 8131 8132
* 20 8085
* 443 8085
+ 8134 8135
= 8136 0
+ 8088 8132
+ 8092 8135
= 8139 8118
= 8135 0
+ 450 8037
+ 5513 8043
= 8143 0
+ 5537 8037
+ 5544 8043
= 8146 5579
spec 5591 101 5592
refl 8145
law 8149
subst 8147 8037 8074 8148 8150
+ 0 8043
= 8143 8152
refl 8142
law 8154
subst 8153 450 5537 5593 8155
subst 8144 8145 8089 8151 8156
* 443 11
+ 5513 448
= 8158 8159
* 658 11
+ 5511 5581
= 8161 8162
all 8163
spec 74 297 514
spec 8164 0 8165
spec 8160 101 8166
subst 8141 8142 8089 8157 8167
refl 8138
law 8169
subst 8140 8132 8089 8168 8170
+ 0 8135
= 8136 8172
= 8134 0
+ 59 8049
+ 69 8054
+ 0 8054
= 8176 8177
= 70 6198
spec 66 8 514
spec 8179 0 8180
refl 8175
law 8182
subst 8178 59 64 8181 8183
* 101 11
+ 137 354
= 8185 8186
all 8187
spec 74 8 514
spec 8188 0 8189
spec 72 101 8190
subst 8174 8175 8088 8184 8191
refl 8133
law 8193
subst 8173 8131 8088 8192 8194
subst 8137 8138 8090 8171 8195
* 8084 0
+ 70 448
= 8197 8198
* 124 0
+ 354 59
= 8200 8201
all 8202
spec 80 8 514
spec 8203 297 8204
spec 8199 5281 8205
subst 8087 8133 8090 8196 8206
subst 8087 8090 8077 8130 8207
* 8082 102
* 8084 2696
= 8210 8197
refl 8209
law 8212
subst 8211 102 5281 7619 8213
* 0 2696
= 8079 8215
+ 0 443
= 3979 8217
spec 18 297 514
spec 8218 8 8219
refl 8078
law 8221
subst 8216 2709 8082 8220 8222
subst 8081 8209 8083 8214 8223
subst 8081 8083 8077 8208 8224
subst 8080 8078 8077 8225 8222
+ 5537 8049
+ 64 8227
+ 8074 8228
+ 5544 8054
+ 8091 8230
+ 8093 8231
= 8232 0
+ 8074 8227
+ 64 8234
+ 8093 8230
+ 8091 8236
= 8237 8101
= 8236 0
+ 8074 8049
+ 5537 8240
+ 8093 8054
+ 5544 8242
= 8243 5579
+ 8093 0
+ 0 8093
= 8245 8246
spec 18 8074 514
spec 8247 8049 8248
refl 8241
law 8250
subst 8244 8240 8075 8249 8251
+ 8093 5579
+ 5544 8245
= 8253 8254
* 297 658
+ 8256 11
+ 8256 0
+ 8 8258
= 8257 8259
all 8260
spec 37 8074 514
spec 8261 5537 8262
spec 8255 8049 8263
subst 8239 8241 8076 8252 8264
refl 8235
law 8266
subst 8238 8234 8076 8265 8267
+ 8093 8101
+ 8091 8245
= 8269 8270
spec 8261 64 8262
spec 8271 8227 8272
subst 8233 8235 8077 8268 8273
* 2709 0
+ 8049 8275
+ 8074 8276
+ 8093 8064
= 8278 8245
= 8064 0
+ 64 5537
+ 8049 8281
+ 8091 5544
+ 8054 8283
= 8284 0
+ 8049 5537
+ 64 8286
+ 8054 5544
+ 8091 8288
= 8289 8101
= 8104 8177
spec 18 8049 514
spec 8291 5537 8292
refl 8287
law 8294
subst 8290 8286 8227 8293 8295
+ 8054 8101
= 8297 8119
spec 8111 64 8112
spec 8298 5537 8299
subst 8285 8287 8228 8296 8300
= 8064 8104
= 8063 0
* 8082 0
* 8084 8
= 8305 0
+ 59 450
+ 69 5513
= 8308 0
+ 64 450
+ 8091 5513
= 8311 8101
refl 8310
law 8313
subst 8312 450 5537 5593 8314
+ 0 5513
= 8308 8316
refl 8307
law 8318
subst 8317 59 64 8181 8319
subst 8309 8310 8281 8315 8320
spec 8199 0 8205
subst 8306 8307 8281 8321 8322
= 8063 64
refl 8275
law 8325
subst 8324 2709 8082 8220 8326
subst 8303 8304 8281 8323 8327
refl 8276
law 8329
subst 8302 8275 8281 8328 8330
subst 8280 8282 8228 8301 8331
refl 8277
law 8333
subst 8279 8276 8228 8332 8334
+ 0 8064
= 8065 8336
+ 8037 8276
refl 8338
law 8339
subst 8337 8037 8074 8148 8340
subst 8073 8277 8229 8335 8341
subst 8073 8229 8077 8274 8342
subst 8073 8077 8078 8226 8343
subst 8067 102 20 8072 8344
subst 8057 2709 116 8062 8345
mp 8052 8053 8346
intro 8347
mp 8048 514 8348
intro 8349
gen 8350
mp 105 514 8351
intro 8352
dne 8353
mp 8042 514 8354
intro 8355
gen 8356
mp 120 514 8357
intro 8358
dne 8359
intro 8360
intro 8361
gen 8362
gen 8363
gen 8364
gen 8365
mp 147 8036 8366
intro 8367
+ 2775 0
= 8369 122
imp 8370 83
all 8371
imp 8372 83
+ 2793 0
= 8374 2775
imp 8375 83
all 8376
imp 8377 83
+ 2775 11
= 8379 122
spec 8376 11 514
+ 2793 21
= 8382 5281
= 8382 3985
= 8382 0
+ 101 297
+ 8 8386
+ 0 8387
+ 2709 102
+ 3984 2696
= 0 8390
= 8390 0
+ 8082 5281
+ 8084 8085
= 8394 0
+ 0 8386
+ 8 8396
spec 7904 0 7905
spec 35 8386 8398
+ 297 5281
+ 8 8400
+ 443 8085
+ 20 8402
= 8403 28
= 8402 0
+ 0 2775
+ 8 2793
= 8407 11
spec 8218 101 8219
refl 8406
law 8410
subst 8408 2775 8386 8409 8411
+ 658 11
+ 8 5610
= 8413 8414
all 8415
spec 37 297 514
spec 8416 0 8417
spec 5660 101 8418
subst 8405 8406 8396 8412 8419
refl 8401
law 8421
subst 8404 8400 8396 8420 8422
+ 8084 0
+ 20 3979
= 8424 8425
+ 124 0
= 8427 7901
all 8428
spec 26 8 514
spec 8429 297 8430
spec 8426 5281 8431
subst 8395 8401 8397 8423 8432
subst 8395 8397 8388 8399 8433
+ 8082 102
+ 8084 2696
= 8436 8424
refl 8435
law 8438
subst 8437 102 5281 7619 8439
+ 0 2696
= 8390 8441
refl 8389
law 8443
subst 8442 2709 8082 8220 8444
subst 8392 8435 8393 8440 8445
subst 8392 8393 8388 8434 8446
subst 8391 8389 8388 8447 8444
+ 8386 16
+ 116 443
+ 8450 5756
= 8451 0
+ 0 8082
+ 101 8453
+ 8 8084
+ 116 8455
= 8456 0
+ 101 8082
+ 0 8458
+ 116 8084
+ 8 8460
= 8461 11
+ 116 28
+ 20 117
= 8463 8464
spec 7629 8 7630
spec 8465 297 8466
refl 8459
law 8468
subst 8462 8458 8387 8467 8469
+ 116 11
+ 8 117
= 8471 8472
spec 7629 0 7630
spec 8473 8082 8474
subst 8457 8459 8388 8470 8475
+ 297 16
+ 101 8477
+ 443 5756
+ 116 8479
= 8480 117
= 8479 0
+ 0 2709
+ 8 3984
= 8484 11
refl 8483
law 8486
subst 8485 2709 8082 8220 8487
spec 5660 8 8418
subst 8482 8483 8453 8488 8489
refl 8478
law 8491
subst 8481 8477 8453 8490 8492
+ 8450 0
+ 116 3979
= 8494 8495
+ 2709 0
= 8497 7626
all 8498
spec 26 101 514
spec 8499 297 8500
spec 8496 16 8501
subst 8452 8478 8454 8493 8502
subst 8452 8454 8388 8476 8503
+ 8386 11
+ 8450 21
= 8506 8494
refl 8505
law 8508
subst 8507 11 16 7864 8509
+ 0 21
= 8382 8511
refl 8379
law 8513
subst 8512 2775 8386 8409 8514
subst 8385 8505 8449 8510 8515
subst 8385 8449 8388 8504 8516
subst 8385 8388 8389 8448 8517
subst 8384 102 20 8072 8518
subst 8383 2709 116 8062 8519
mp 8380 8381 8520
intro 8521
mp 8378 514 8522
intro 8523
gen 8524
mp 105 514 8525
intro 8526
dne 8527
mp 8373 514 8528
intro 8529
gen 8530
mp 120 514 8531
intro 8532
dne 8533
intro 8534
intro 8535
gen 8536
gen 8537
gen 8538
gen 8539
mp 134 8368 8540
intro 8541
= 117 20
imp 8543 83
all 8544
imp 8545 83
= 8471 20
spec 6492 11 514
+ 297 21
= 8549 0
= 8549 16
= 0 2518
refl 2696
law 8553
subst 8552 2696 101 514 8554
subst 5213 101 2696 8555 5422
+ 0 8085
+ 2696 0
+ 2518 8
= 0 8559
= 8559 0
+ 8085 0
+ 20 297
+ 8563 8
= 8564 0
+ 8 5431
spec 35 116 8398
+ 20 2709
= 8568 28
spec 5290 0 5291
refl 8472
law 8571
subst 8569 117 5431 8570 8572
+ 8563 0
+ 20 3965
= 8574 8575
spec 8429 116 8430
spec 8576 0 8577
subst 8565 8472 8566 8573 8578
subst 8565 8566 8557 8567 8579
= 8559 16
spec 5290 8 5291
refl 8558
law 8583
subst 8581 2696 8085 8582 8584
subst 8561 8562 8557 8580 8585
subst 8560 8558 8557 8586 8584
+ 116 16
+ 297 5756
= 8589 0
+ 8 2518
= 8591 11
refl 8441
law 8593
subst 8592 2696 8085 8582 8594
spec 5661 0 5662
spec 7628 8 8596
subst 8590 8441 8557 8595 8597
= 8549 3965
refl 8471
law 8600
subst 8599 11 16 7864 8601
subst 8550 8588 8557 8598 8602
subst 8550 8557 8558 8587 8603
subst 8551 2696 101 8556 8604
subst 8550 102 20 8072 8605
mp 8547 8548 8606
intro 8607
mp 6494 514 8608
intro 8609
gen 8610
mp 105 514 8611
intro 8612
dne 8613
mp 8546 514 8614
intro 8615
gen 8616
mp 105 514 8617
intro 8618
dne 8619
intro 8620
intro 8621
gen 8622
gen 8623
gen 8624
mp 115 8542 8625
intro 8626
= 1674 0
spec 95 1 514
= 1746 0
subst 8630 8 0 514 1676
mp 8628 8629 8631
intro 8632
intro 8633
gen 8634
gen 8635
mp 100 8627 8636
intro 8637
spec 89 0 514
mp 6 8639 5718
intro 8640
gen 8641
mp 92 8638 8642
intro 8643
spec 84 1 514
mp 3 8645 1790
intro 8646
gen 8647
mp 87 8644 8648
intro 8649
* 426 8
= 8651 0
* 0 21
* 8 426
= 8654 0
+ 6198 64
+ 8049 8091
= 8657 0
+ 70 64
+ 137 8091
= 8660 5526
spec 66 0 514
spec 65 8 8662
refl 8659
law 8664
subst 8661 64 59 8663 8665
+ 0 8091
= 8657 8667
spec 65 20 8662
refl 8656
law 8670
subst 8668 6198 70 8669 8671
subst 8658 8659 77 8666 8672
* 8 102
+ 8049 59
= 8674 8675
spec 74 0 514
spec 73 20 8677
spec 8676 8 8678
subst 8655 8656 77 8673 8679
* 426 0
* 0 426
= 8681 8682
spec 66 21 514
spec 8683 0 8684
subst 8652 8653 77 8680 8685
gen 8686
gen 8687
gen 8688
mp 81 8650 8689
intro 8690
* 20 7835
* 20 173
+ 69 8693
= 8692 8694
imp 72 8695
all 8696
* 8 2
+ 59 7138
= 8698 8699
ind 72
* 20 1674
= 8702 0
= 69 0
+ 59 1
+ 69 1
= 8706 231
* 20 1
= 0 8708
mul0 8
law 8710
refl 7138
law 8712
subst 8709 7138 1 8711 8713
refl 8705
law 8715
subst 8707 1 7138 8714 8716
= 0 8706
add0 59
law 8719
subst 8718 8705 59 8720 8716
subst 8704 8705 8699 8717 8721
= 8702 70
refl 8698
law 8724
subst 8723 2 0 1790 8725
subst 8703 59 8699 8722 8726
mp 8700 8701 8727
* 101 7849
= 8729 0
* 20 12
s 21
* 101 8732
= 8733 0
+ 68 20
* 101 21
+ 8736 101
= 8737 0
+ 71 20
+ 256 137
+ 8740 101
= 8741 0
+ 70 20
+ 69 8743
+ 137 101
+ 256 8745
= 8746 257
* 101 9
= 0 8748
mulS 20 0
law 8750
refl 8693
law 8752
subst 8749 8693 8743 8751 8753
refl 8744
law 8755
subst 8747 8743 8693 8754 8756
+ 8740 0
+ 256 5526
= 8758 8759
+ 6330 0
+ 323 11
= 8761 8762
all 8763
spec 26 69 514
spec 8764 70 8765
spec 8760 20 8766
subst 8742 8744 8694 8757 8767
= 8737 5281
refl 8735
law 8770
subst 8769 68 71 514 8771
subst 8738 8739 8694 8768 8772
mulS 20 11
law 8774
subst 8734 8735 8694 8773 8775
= 8729 354
addS 8 0
law 8778
refl 8692
law 8780
subst 8777 7835 12 8779 8781
subst 8730 8731 8694 8776 8782
intro 8783
gen 8784
mp 8697 8728 8785
gen 8786
gen 8787
mp 75 8691 8788
intro 8789
* 8 173
* 173 8
= 8791 8792
imp 65 8793
all 8794
= 5287 51
ind 65
= 7138 0
= 0 605
refl 51
law 8800
subst 8799 51 1 1653 8801
mul0 0
law 8803
subst 8798 1 51 8802 8804
mp 8796 8797 8805
* 20 9
= 8807 0
+ 59 8
+ 69 20
= 8810 0
+ 64 8
* 9 20
= 0 8813
spec 62 0 514
spec 61 8 8815
refl 8792
law 8817
subst 8814 8792 8812 8816 8818
= 8810 45
refl 8809
law 8821
subst 8820 59 64 514 8822
subst 8811 8812 8792 8819 8823
mulS 8 0
law 8825
subst 8808 8809 8792 8824 8826
intro 8827
gen 8828
mp 8795 8806 8829
gen 8830
mp 67 8790 8831
intro 8832
* 9 173
+ 8791 173
= 8834 8835
imp 61 8836
all 8837
+ 5287 1
= 7363 8839
ind 61
= 7367 0
+ 7138 1
= 0 8843
add0 5287
law 8845
refl 8839
law 8847
subst 8844 8839 5287 8846 8848
= 0 7138
refl 5287
law 8851
subst 8850 5287 1 8804 8852
subst 1865 5287 8839 8849 8853
subst 8842 1 8839 8854 7371
mp 8840 8841 8855
* 148 9
= 8857 0
+ 6519 148
= 8859 0
+ 60 9
+ 69 8
+ 8862 148
= 8863 0
+ 60 8
s 8865
+ 8862 20
s 8867
= 8868 0
+ 8809 0
s 8870
+ 8810 8
s 8872
= 8873 0
+ 8809 173
+ 8810 9
= 8876 7837
= 0 8807
refl 8791
law 8879
subst 8878 8791 8809 8826 8880
refl 8875
law 8882
subst 8877 8809 8791 8881 8883
= 0 8876
addS 8809 0
law 8886
subst 8885 8875 8871 8887 8883
subst 8874 8875 8835 8884 8888
= 8868 173
+ 8862 0
+ 231 8
= 8891 8892
+ 6279 0
+ 257 8
= 8894 8895
all 8896
spec 32 59 514
spec 8897 0 8898
spec 8893 8 8899
refl 8866
law 8901
subst 8890 8865 8870 8900 8902
subst 8869 8871 8835 8889 8903
addS 60 8
law 8905
subst 8864 8866 8835 8904 8906
= 8859 7841
subst 8908 58 60 514 7502
subst 8860 8861 8835 8907 8909
mulS 9 0
law 8911
subst 8858 7500 8835 8910 8912
intro 8913
gen 8914
mp 8838 8856 8915
gen 8916
mp 63 8833 8917
intro 8918
* 54 173
= 8920 173
imp 56 8921
all 8922
* 54 1
= 8924 1
ind 56
mul0 54
law 8927
mp 8925 8926 8928
* 54 9
= 8930 0
+ 593 54
= 8932 0
s 3234
+ 593 1
s 8935
= 8936 0
s 55
s 593
= 8939 173
refl 8938
law 8941
subst 8940 55 0 514 8942
= 8936 173
add0 55
law 8945
refl 8934
law 8947
subst 8944 3234 55 8946 8948
subst 8937 8938 173 8943 8949
addS 55 1
law 8951
subst 8933 8934 173 8950 8952
mulS 54 0
law 8954
subst 8931 2996 173 8953 8955
intro 8956
gen 8957
mp 8923 8929 8958
mp 57 8919 8959
intro 8960
* 1 173
= 8962 1
imp 52 8963
all 8964
* 1 1
= 8966 1
ind 52
mul0 1
law 8969
mp 8967 8968 8970
* 1 9
= 8972 0
+ 605 1
= 8974 0
add0 51
law 8976
subst 8975 51 1 514 8977
mulS 1 0
law 8979
subst 8973 890 1 8978 8980
intro 8981
gen 8982
mp 8965 8971 8983
mp 53 8961 8984
intro 8985
= 102 28
imp 8987 5794
= 117 11
imp 8989 2512
all 8990
spec 43 20 514
spec 8991 8 8992
spec 8988 0 8993
= 124 0
= 7942 0
spec 17 8 5734
subst 8996 16 11 8997 514
subst 8995 45 11 8998 7985
mp 39 8994 8999
intro 9000
gen 9001
gen 9002
gen 9003
mp 50 8986 9004
intro 9005
+ 20 173
= 9007 7835
imp 9008 40
imp 41 9009
all 9010
= 1674 2
imp 9012 93
ind 41
subst 8630 2 0 1790 514
subst 340 1674 0 9015 7856
intro 9016
mp 9013 9014 9017
= 7937 12
inj 28 11
law 9020
+ 101 9
= 9022 0
subst 9023 7835 12 8779 514
= 0 9022
addS 20 0
law 9026
refl 9007
law 9028
subst 9025 9007 7937 9027 9029
subst 7940 9007 12 9024 9030
mp 9019 9021 9031
mp 39 514 9032
intro 9033
intro 9034
gen 9035
mp 9011 9018 9036
gen 9037
gen 9038
mp 44 9006 9039
intro 9040
+ 101 21
= 9042 0
+ 426 8
= 9044 0
+ 5756 0
+ 20 102
= 527 9047
spec 8429 20 8430
spec 9048 0 9049
= 9044 16
spec 7953 8 7954
refl 22
law 9053
subst 9051 21 5756 9052 9054
subst 9045 9046 34 9050 9055
= 0 9044
+ 426 0
+ 101 28
= 9058 9059
= 8558 8471
all 9061
spec 26 20 514
spec 9062 8 9063
spec 9060 0 9064
subst 9057 22 23 9065 9054
subst 9043 22 34 9056 9066
gen 9067
gen 9068
gen 9069
mp 38 9041 9070
intro 9071
+ 20 16
+ 124 20
= 0 9074
spec 9062 0 9063
spec 8428 8 9076
refl 29
law 9078
subst 9075 29 9073 9077 9079
= 9042 102
refl 23
law 9082
subst 9081 11 16 7864 9083
subst 9043 9073 29 9080 9084
subst 9045 23 29 9085 9065
gen 9086
gen 9087
gen 9088
mp 33 9072 9089
intro 9090
+ 21 173
+ 20 7835
= 9092 9093
imp 24 9094
all 9095
+ 11 1
+ 8 2
= 9097 9098
ind 24
+ 21 1
= 9101 0
= 21 28
= 0 1674
refl 2
law 9105
subst 9104 2 0 1790 9106
refl 11
law 9108
subst 9103 0 2 9107 9109
add0 11
law 9111
subst 9102 11 9098 9110 9112
mp 9099 9100 9113
+ 426 9
= 9115 0
s 22
s 9044
= 9118 0
s 23
s 9042
= 9121 0
+ 20 12
+ 101 8732
= 9124 102
= 0 7849
subst 9126 7835 12 8779 7911
refl 9123
law 9128
subst 9125 12 7835 9127 9129
= 0 9124
addS 20 11
law 9132
subst 9131 9123 9120 9133 9129
subst 9122 9123 9093 9130 9134
= 9118 173
refl 9117
law 9137
subst 9136 22 23 514 9138
subst 9119 9120 9093 9135 9139
addS 21 0
law 9141
subst 9116 9117 9093 9140 9142
intro 9143
gen 9144
mp 9096 9114 9145
gen 9146
gen 9147
mp 27 9091 9148
intro 9149
+ 173 8
= 7835 9151
imp 17 9152
all 9153
= 2 5
ind 17
= 0 1668
refl 5
law 9158
subst 9157 5 0 5718 9159
subst 8628 0 5 9160 1790
mp 9155 9156 9161
= 8732 0
s 16
+ 9 20
= 0 9165
spec 14 0 514
spec 13 8 9167
refl 9151
law 9169
subst 9166 9151 9164 9168 9170
= 8732 173
refl 12
law 9173
subst 9172 11 16 514 9174
subst 9163 9164 9151 9171 9175
subst 7850 12 9151 9176 8779
intro 9177
gen 9178
mp 9154 9162 9179
gen 9180
mp 19 9150 9181
intro 9182
+ 9 173
s 7835
= 9184 9185
imp 13 9186
all 9187
+ 173 1
= 9189 5739
ind 13
+ 9 1
= 9192 0
subst 7789 0 2 9107 7811
add0 173
law 9195
subst 9193 173 5739 9194 9196
mp 9190 9191 9197
+ 148 9
= 9199 0
s 10
s 7851
= 9202 0
s 12
s 8732
= 9205 173
refl 9204
law 9207
subst 9206 12 7835 9127 9208
= 9202 173
refl 9201
law 9211
subst 9210 10 12 514 9212
subst 9203 9204 9185 9209 9213
addS 9 0
law 9215
subst 9200 9201 9185 9214 9216
intro 9217
gen 9218
mp 9188 9198 9219
gen 9220
mp 15 9183 9221
intro 9222
+ 1 173
= 9224 173
imp 6 9225
all 9226
ind 6
mp 888 9228 1608
+ 1 9
= 9230 0
s 5
s 1668
= 9233 173
refl 9232
law 9235
subst 9234 5 0 514 9236
addS 1 0
law 9238
subst 9231 9232 173 9237 9239
intro 9240
gen 9241
mp 9227 9229 9242
mp 7 9223 9243
intro 9244
gen 1790
mp 4 9245 9246"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n3) = n1))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n4) = n2))))) → ((∃ n5 : Nat, ((n2 + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) :=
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
