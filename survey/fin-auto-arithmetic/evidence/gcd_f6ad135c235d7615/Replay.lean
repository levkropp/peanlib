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
v n3
= 5 0
imp 4 6
v n0
+ 2 8
v n5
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
= 24 10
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
v n2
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
v n1
= 55 41
imp 4 56
s 41
+ 58 8
= 59 11
imp 60 13
all 61
imp 62 13
+ 23 41
= 64 5
imp 65 13
all 66
imp 67 13
imp 68 13
imp 63 69
imp 70 13
imp 16 71
imp 72 13
imp 57 73
imp 74 13
= 8 2
imp 4 76
s 55
+ 78 8
= 79 11
imp 80 13
all 81
imp 82 13
+ 23 55
= 84 2
imp 85 13
all 86
imp 87 13
imp 88 13
imp 83 89
imp 90 13
imp 16 91
imp 92 13
imp 77 93
imp 94 13
= 55 8
imp 95 96
imp 75 97
imp 54 98
imp 35 99
all 100
all 101
all 102
all 103
all 104"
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
= 117 297
imp 497 83
all 498
imp 499 83
+ 297 54
= 102 501
imp 502 83
all 503
imp 504 83
= 11 54
imp 506 83
all 507
imp 508 83
+ 298 0
= 510 501
imp 511 83
all 512
imp 513 83
= 101 116
imp 514 515
= 318 501
imp 517 83
all 518
imp 519 83
= 8 20
imp 520 521
s 54
+ 523 0
= 524 501
imp 525 83
all 526
imp 527 83
= 0 54
imp 528 529
+ 1 8
= 531 0
imp 91 532
= 11 1
imp 534 83
all 535
imp 536 83
imp 537 246
imp 538 83
imp 533 539
imp 540 83
hyp
spec 454 0 542
spec 453 8 543
+ 116 54
= 545 1
imp 546 515
= 196 501
imp 548 83
all 549
imp 550 83
= 296 501
imp 552 83
all 553
imp 554 83
* 501 0
+ 556 116
= 557 297
imp 558 83
all 559
imp 560 83
imp 561 83
imp 555 562
imp 563 83
imp 551 564
= 117 501
imp 566 83
all 567
imp 568 83
= 456 545
imp 569 570
+ 501 0
= 572 116
imp 573 83
all 574
imp 575 83
imp 576 245
imp 546 521
= 149 501
imp 579 83
all 580
imp 581 83
+ 556 20
= 583 101
imp 584 83
all 585
imp 586 83
imp 587 83
imp 582 588
imp 589 83
imp 551 590
imp 546 529
= 10 501
imp 593 83
all 594
imp 595 83
+ 556 8
= 597 54
imp 598 83
all 599
imp 600 83
imp 601 83
imp 596 602
imp 603 83
imp 551 604
+ 1 20
= 606 8
+ 473 54
* 608 0
+ 609 101
= 610 116
imp 611 83
all 612
+ 1 101
= 614 20
v n7
+ 616 54
= 510 617
imp 618 83
all 619
imp 620 83
imp 621 83
* 617 0
+ 623 101
= 624 54
imp 625 83
all 626
+ 1 116
= 628 101
v n8
+ 630 54
+ 631 0
= 632 473
imp 633 83
all 634
imp 635 83
+ 1 297
= 117 637
imp 638 83
all 639
imp 640 83
+ 637 0
= 642 116
imp 643 83
all 644
imp 645 83
+ 1 473
+ 647 0
= 648 8
imp 649 83
all 650
imp 651 83
= 11 647
imp 653 83
all 654
imp 655 83
= 637 0
imp 656 657
imp 652 658
spec 194 628 542
spec 659 101 660
= 296 637
imp 662 83
all 663
imp 664 83
imp 665 83
= 510 8
imp 667 83
all 668
imp 669 83
imp 670 83
= 11 297
imp 672 83
all 673
imp 674 83
imp 671 675
spec 495 101 542
spec 676 628 677
+ 616 631
+ 679 631
+ 680 473
+ 681 637
s 682
+ 683 0
= 684 682
imp 685 83
all 686
imp 687 83
+ 473 617
+ 689 617
+ 690 297
+ 691 628
spec 161 692 542
+ 616 473
+ 630 694
+ 695 298
+ 696 631
+ 697 295
+ 698 0
= 699 682
imp 700 83
all 701
imp 702 83
= 684 698
imp 704 83
all 705
imp 706 83
v n9
+ 708 54
+ 630 709
+ 710 709
+ 711 616
+ 712 647
s 713
+ 714 0
+ 630 616
+ 708 716
s 473
+ 717 718
+ 719 709
+ 720 298
= 715 721
imp 722 83
all 723
imp 724 83
+ 721 0
= 726 8
imp 727 83
all 728
imp 729 83
= 715 8
imp 731 83
all 732
imp 733 83
imp 730 734
imp 725 735
v n10
+ 737 54
+ 708 738
+ 739 738
+ 740 630
+ 1 616
+ 741 742
s 743
+ 744 0
= 745 20
imp 746 83
all 747
imp 748 83
= 745 8
imp 750 83
all 751
imp 752 83
imp 97 753
imp 749 754
all 755
+ 616 474
+ 757 295
+ 758 617
+ 759 208
s 692
spec 114 761 542
spec 756 760 762
spec 736 692 763
+ 761 101
= 765 760
spec 705 101 542
+ 683 116
= 768 0
* 1 8
* 54 101
* 54 116
* 54 297
* 54 473
* 523 616
s 523
+ 775 776
+ 774 777
+ 773 778
+ 772 779
+ 771 780
+ 466 781
+ 770 782
+ 51 783
= 0 698
= 698 0
* 1 101
+ 775 523
+ 774 788
+ 773 789
+ 772 790
+ 787 791
+ 466 792
+ 770 793
+ 51 794
* 1 116
* 1 297
* 1 473
* 1 616
+ 799 54
+ 798 800
+ 797 801
+ 796 802
+ 771 803
+ 466 804
+ 770 805
+ 51 806
+ 795 807
+ 794 806
= 809 783
+ 1 1
= 811 1
* 54 616
* 523 630
+ 814 523
+ 813 815
+ 774 816
+ 773 817
+ 796 818
+ 787 819
+ 466 820
* 1 630
+ 822 54
+ 799 823
+ 798 824
+ 797 825
+ 772 826
+ 787 827
+ 466 828
+ 821 829
+ 814 776
+ 813 831
+ 774 832
+ 773 833
+ 772 834
+ 787 835
+ 466 836
= 830 837
+ 51 821
+ 51 829
+ 839 840
+ 51 837
= 841 842
imp 838 843
imp 812 844
* 54 630
* 523 708
+ 847 523
+ 846 848
+ 813 849
+ 774 850
+ 797 851
+ 796 852
+ 787 853
* 1 708
+ 855 54
+ 822 856
+ 799 857
+ 798 858
+ 773 859
+ 796 860
+ 787 861
+ 854 862
= 863 8
+ 51 854
+ 51 862
+ 865 866
+ 51 8
= 867 868
imp 864 869
imp 812 870
all 871
= 811 20
* 54 708
* 523 737
+ 875 523
+ 874 876
+ 846 877
+ 813 878
+ 798 879
+ 797 880
+ 796 881
* 1 737
+ 883 54
+ 855 884
+ 822 885
+ 799 886
+ 774 887
+ 797 888
+ 796 889
+ 882 890
= 891 8
+ 51 882
+ 51 890
+ 893 894
= 895 382
imp 892 896
imp 873 897
all 898
all 899
* 54 737
v n11
* 523 902
+ 903 523
+ 901 904
+ 874 905
+ 846 906
+ 799 907
+ 798 908
+ 797 909
+ 910 101
= 911 8
+ 51 910
+ 51 101
+ 913 914
= 915 382
imp 912 916
imp 873 917
all 918
all 919
all 920
+ 51 116
+ 922 914
= 923 382
imp 477 924
imp 873 925
all 926
all 927
all 928
all 929
= 637 20
+ 922 481
= 932 382
imp 477 933
imp 931 934
all 935
all 936
all 937
all 938
all 939
spec 491 1 542
spec 940 1 941
spec 930 794 942
spec 921 806 943
spec 900 1 944
spec 872 783 945
spec 845 0 946
spec 3 1 542
mp 812 947 948
+ 793 805
= 950 782
+ 820 828
= 952 836
+ 51 820
+ 51 828
+ 954 955
+ 51 836
= 956 957
imp 953 958
imp 812 959
+ 853 861
= 961 8
+ 51 853
+ 51 861
+ 963 964
= 965 868
imp 962 966
imp 812 967
all 968
+ 881 889
= 970 8
+ 51 881
+ 51 889
+ 972 973
= 974 382
imp 971 975
imp 873 976
all 977
all 978
+ 909 101
= 980 8
+ 51 909
+ 982 914
= 983 382
imp 981 984
imp 873 985
all 986
all 987
all 988
spec 930 793 942
spec 989 805 990
spec 979 1 991
spec 969 782 992
spec 960 8 993
mp 812 994 948
+ 792 804
= 996 781
+ 819 827
= 998 835
+ 51 819
+ 51 827
+ 1000 1001
+ 51 835
= 1002 1003
imp 999 1004
imp 812 1005
+ 852 860
= 1007 8
+ 51 852
+ 51 860
+ 1009 1010
= 1011 868
imp 1008 1012
imp 812 1013
all 1014
+ 880 888
= 1016 8
+ 51 880
+ 51 888
+ 1018 1019
= 1020 382
imp 1017 1021
imp 873 1022
all 1023
all 1024
+ 908 101
= 1026 8
+ 51 908
+ 1028 914
= 1029 382
imp 1027 1030
imp 873 1031
all 1032
all 1033
all 1034
spec 930 792 942
spec 1035 804 1036
spec 1025 1 1037
spec 1015 781 1038
spec 1006 20 1039
mp 812 1040 948
+ 791 803
= 1042 780
+ 1 54
= 1044 54
+ 818 826
= 1046 834
+ 51 818
+ 55 826
+ 1048 1049
+ 55 834
= 1050 1051
imp 1047 1052
imp 1045 1053
+ 851 859
= 1055 8
+ 51 851
+ 55 859
+ 1057 1058
+ 55 8
= 1059 1060
imp 1056 1061
imp 1045 1062
all 1063
= 1044 20
+ 879 887
= 1066 8
+ 51 879
+ 55 887
+ 1068 1069
= 1070 382
imp 1067 1071
imp 1065 1072
all 1073
all 1074
+ 907 101
= 1076 8
+ 51 907
+ 55 101
+ 1078 1079
= 1080 382
imp 1077 1081
imp 1065 1082
all 1083
all 1084
all 1085
+ 922 1079
= 1087 382
imp 477 1088
imp 1065 1089
all 1090
all 1091
all 1092
all 1093
spec 940 54 941
spec 1094 791 1095
spec 1086 803 1096
spec 1075 54 1097
spec 1064 780 1098
spec 1054 101 1099
spec 6 54 542
mp 1045 1100 1101
+ 790 802
= 1103 779
+ 54 1
= 1105 54
+ 817 825
= 1107 833
+ 55 817
+ 51 825
+ 1109 1110
+ 55 833
= 1111 1112
imp 1108 1113
imp 1106 1114
+ 850 858
= 1116 8
+ 55 850
+ 51 858
+ 1118 1119
= 1120 1060
imp 1117 1121
imp 1106 1122
all 1123
= 1105 20
+ 878 886
= 1126 8
+ 55 878
+ 51 886
+ 1128 1129
= 1130 382
imp 1127 1131
imp 1125 1132
all 1133
all 1134
+ 906 101
= 1136 8
+ 55 906
+ 1138 914
= 1139 382
imp 1137 1140
imp 1125 1141
all 1142
all 1143
all 1144
+ 55 116
+ 1146 914
= 1147 382
imp 477 1148
imp 1125 1149
all 1150
all 1151
all 1152
all 1153
+ 54 297
= 1155 20
+ 1146 481
= 1157 382
imp 477 1158
imp 1156 1159
all 1160
all 1161
all 1162
all 1163
all 1164
spec 491 54 542
spec 1165 1 1166
spec 1154 790 1167
spec 1145 802 1168
spec 1135 54 1169
spec 1124 779 1170
spec 1115 116 1171
spec 3 54 542
mp 1106 1172 1173
+ 789 801
= 1175 778
+ 816 824
= 1177 832
+ 55 816
+ 51 824
+ 1179 1180
+ 55 832
= 1181 1182
imp 1178 1183
imp 1106 1184
+ 849 857
= 1186 8
+ 55 849
+ 51 857
+ 1188 1189
= 1190 1060
imp 1187 1191
imp 1106 1192
all 1193
+ 877 885
= 1195 8
+ 55 877
+ 51 885
+ 1197 1198
= 1199 382
imp 1196 1200
imp 1125 1201
all 1202
all 1203
+ 905 101
= 1205 8
+ 55 905
+ 1207 914
= 1208 382
imp 1206 1209
imp 1125 1210
all 1211
all 1212
all 1213
spec 1154 789 1167
spec 1214 801 1215
spec 1204 54 1216
spec 1194 778 1217
spec 1185 297 1218
mp 1106 1219 1173
+ 788 800
= 1221 777
+ 815 823
= 1223 831
+ 55 815
+ 51 823
+ 1225 1226
+ 55 831
= 1227 1228
imp 1224 1229
imp 1106 1230
+ 848 856
= 1232 8
+ 55 848
+ 51 856
+ 1234 1235
= 1236 1060
imp 1233 1237
imp 1106 1238
all 1239
+ 876 884
= 1241 8
+ 55 876
+ 51 884
+ 1243 1244
= 1245 382
imp 1242 1246
imp 1125 1247
all 1248
all 1249
+ 904 101
= 1251 8
+ 55 904
+ 1253 914
= 1254 382
imp 1252 1255
imp 1125 1256
all 1257
all 1258
all 1259
spec 1154 788 1167
spec 1260 800 1261
spec 1250 54 1262
spec 1240 777 1263
spec 1231 473 1264
mp 1106 1265 1173
+ 523 54
= 1267 776
+ 523 1
= 1269 523
* 523 0
+ 1271 523
+ 51 54
+ 1272 1273
+ 1271 776
= 1274 1275
imp 1268 1276
imp 1270 1277
= 1267 8
+ 1271 8
= 1274 1280
imp 1279 1281
imp 1270 1282
all 1283
= 1269 20
= 1274 382
imp 1279 1286
imp 1285 1287
all 1288
all 1289
+ 523 101
= 1291 8
+ 1272 914
= 1293 382
imp 1292 1294
imp 1285 1295
all 1296
all 1297
all 1298
+ 1271 116
+ 1300 914
= 1301 382
imp 477 1302
imp 1285 1303
all 1304
all 1305
all 1306
all 1307
+ 523 297
= 1309 20
+ 1300 481
= 1311 382
imp 477 1312
imp 1310 1313
all 1314
all 1315
all 1316
all 1317
all 1318
spec 491 523 542
spec 1319 1 1320
spec 1308 523 1321
spec 1299 54 1322
spec 1290 523 1323
spec 1284 776 1324
spec 1278 616 1325
spec 3 523 542
mp 1270 1326 1327
= 1267 0
s 1269
= 1330 173
refl 1330
law 1332
subst 1331 1269 523 1327 1333
addS 523 1
law 1335
subst 1329 1330 776 1334 1336
mp 1268 1328 1337
mp 1222 1266 1338
mp 1176 1220 1339
mp 1104 1174 1340
mp 1043 1102 1341
mp 997 1041 1342
mp 951 995 1343
mp 810 949 1344
= 208 807
= 759 795
+ 770 821
= 697 1348
= 295 0
+ 1348 0
= 698 1351
imp 1350 1352
imp 1349 1353
= 720 8
= 298 0
= 721 11
imp 1356 1357
imp 1355 1358
all 1359
+ 708 630
+ 737 1361
s 616
+ 1362 1363
+ 1364 738
= 1365 8
+ 1365 20
= 1367 11
imp 340 1368
imp 1366 1369
all 1370
all 1371
spec 462 759 542
spec 1372 208 1373
spec 1360 795 1374
spec 1354 807 1375
= 697 0
+ 813 54
+ 774 1378
+ 773 1379
+ 772 1380
+ 787 1381
+ 466 1382
+ 770 1383
+ 51 1384
+ 798 1378
+ 797 1386
+ 796 1387
+ 787 1388
+ 466 1389
+ 770 1390
+ 51 1391
+ 1385 1392
+ 1384 1391
= 1394 794
+ 846 54
+ 813 1396
+ 774 1397
+ 773 1398
+ 796 1399
+ 787 1400
+ 466 1401
+ 799 1396
+ 798 1403
+ 797 1404
+ 796 1405
+ 787 1406
+ 466 1407
+ 1402 1408
= 1409 821
+ 51 1402
+ 51 1408
+ 1411 1412
= 1413 839
imp 1410 1414
imp 812 1415
+ 874 54
+ 846 1417
+ 813 1418
+ 774 1419
+ 797 1420
+ 796 1421
+ 787 1422
+ 822 1417
+ 799 1424
+ 798 1425
+ 797 1426
+ 796 1427
+ 787 1428
+ 1423 1429
= 1430 8
+ 51 1423
+ 51 1429
+ 1432 1433
= 1434 868
imp 1431 1435
imp 812 1436
all 1437
+ 901 54
+ 874 1439
+ 846 1440
+ 813 1441
+ 798 1442
+ 797 1443
+ 796 1444
+ 855 1439
+ 822 1446
+ 799 1447
+ 798 1448
+ 797 1449
+ 796 1450
+ 1445 1451
= 1452 8
+ 51 1445
+ 51 1451
+ 1454 1455
= 1456 382
imp 1453 1457
imp 873 1458
all 1459
all 1460
* 54 902
+ 1462 54
+ 901 1463
+ 874 1464
+ 846 1465
+ 799 1466
+ 798 1467
+ 797 1468
+ 1469 101
= 1470 8
+ 51 1469
+ 1472 914
= 1473 382
imp 1471 1474
imp 873 1475
all 1476
all 1477
all 1478
spec 930 1384 942
spec 1479 1391 1480
spec 1461 1 1481
spec 1438 794 1482
spec 1416 0 1483
mp 812 1484 948
+ 1383 1390
= 1486 793
+ 1401 1407
= 1488 820
+ 51 1401
+ 51 1407
+ 1490 1491
= 1492 954
imp 1489 1493
imp 812 1494
+ 1422 1428
= 1496 8
+ 51 1422
+ 51 1428
+ 1498 1499
= 1500 868
imp 1497 1501
imp 812 1502
all 1503
+ 1444 1450
= 1505 8
+ 51 1444
+ 51 1450
+ 1507 1508
= 1509 382
imp 1506 1510
imp 873 1511
all 1512
all 1513
+ 1468 101
= 1515 8
+ 51 1468
+ 1517 914
= 1518 382
imp 1516 1519
imp 873 1520
all 1521
all 1522
all 1523
spec 930 1383 942
spec 1524 1390 1525
spec 1514 1 1526
spec 1504 793 1527
spec 1495 8 1528
mp 812 1529 948
+ 1382 1389
= 1531 792
+ 1400 1406
= 1533 819
+ 51 1400
+ 51 1406
+ 1535 1536
= 1537 1000
imp 1534 1538
imp 812 1539
+ 1421 1427
= 1541 8
+ 51 1421
+ 51 1427
+ 1543 1544
= 1545 868
imp 1542 1546
imp 812 1547
all 1548
+ 1443 1449
= 1550 8
+ 51 1443
+ 51 1449
+ 1552 1553
= 1554 382
imp 1551 1555
imp 873 1556
all 1557
all 1558
+ 1467 101
= 1560 8
+ 51 1467
+ 1562 914
= 1563 382
imp 1561 1564
imp 873 1565
all 1566
all 1567
all 1568
spec 930 1382 942
spec 1569 1389 1570
spec 1559 1 1571
spec 1549 792 1572
spec 1540 20 1573
mp 812 1574 948
+ 1381 1388
= 1576 791
+ 1399 1405
= 1578 818
+ 51 1399
+ 51 1405
+ 1580 1581
= 1582 1048
imp 1579 1583
imp 812 1584
+ 1420 1426
= 1586 8
+ 51 1420
+ 51 1426
+ 1588 1589
= 1590 868
imp 1587 1591
imp 812 1592
all 1593
+ 1442 1448
= 1595 8
+ 51 1442
+ 51 1448
+ 1597 1598
= 1599 382
imp 1596 1600
imp 873 1601
all 1602
all 1603
+ 1466 101
= 1605 8
+ 51 1466
+ 1607 914
= 1608 382
imp 1606 1609
imp 873 1610
all 1611
all 1612
all 1613
spec 930 1381 942
spec 1614 1388 1615
spec 1604 1 1616
spec 1594 791 1617
spec 1585 101 1618
mp 812 1619 948
+ 1380 1387
= 1621 790
+ 1398 1404
= 1623 817
+ 55 1398
+ 51 1404
+ 1625 1626
= 1627 1109
imp 1624 1628
imp 1106 1629
+ 1419 1425
= 1631 8
+ 55 1419
+ 51 1425
+ 1633 1634
= 1635 1060
imp 1632 1636
imp 1106 1637
all 1638
+ 1441 1447
= 1640 8
+ 55 1441
+ 51 1447
+ 1642 1643
= 1644 382
imp 1641 1645
imp 1125 1646
all 1647
all 1648
+ 1465 101
= 1650 8
+ 55 1465
+ 1652 914
= 1653 382
imp 1651 1654
imp 1125 1655
all 1656
all 1657
all 1658
spec 1154 1380 1167
spec 1659 1387 1660
spec 1649 54 1661
spec 1639 790 1662
spec 1630 116 1663
mp 1106 1664 1173
+ 1379 1386
= 1666 789
+ 1397 1403
= 1668 816
+ 55 1397
+ 51 1403
+ 1670 1671
= 1672 1179
imp 1669 1673
imp 1106 1674
+ 1418 1424
= 1676 8
+ 55 1418
+ 51 1424
+ 1678 1679
= 1680 1060
imp 1677 1681
imp 1106 1682
all 1683
+ 1440 1446
= 1685 8
+ 55 1440
+ 51 1446
+ 1687 1688
= 1689 382
imp 1686 1690
imp 1125 1691
all 1692
all 1693
+ 1464 101
= 1695 8
+ 55 1464
+ 1697 914
= 1698 382
imp 1696 1699
imp 1125 1700
all 1701
all 1702
all 1703
spec 1154 1379 1167
spec 1704 1386 1705
spec 1694 54 1706
spec 1684 789 1707
spec 1675 297 1708
mp 1106 1709 1173
+ 1378 1378
= 1711 788
+ 1396 1396
= 1713 815
+ 55 1396
+ 51 1396
+ 1715 1716
= 1717 1225
imp 1714 1718
imp 1106 1719
+ 1417 1417
= 1721 8
+ 55 1417
+ 51 1417
+ 1723 1724
= 1725 1060
imp 1722 1726
imp 1106 1727
all 1728
+ 1439 1439
= 1730 8
+ 55 1439
+ 51 1439
+ 1732 1733
= 1734 382
imp 1731 1735
imp 1125 1736
all 1737
all 1738
+ 1463 101
= 1740 8
+ 55 1463
+ 1742 914
= 1743 382
imp 1741 1744
imp 1125 1745
all 1746
all 1747
all 1748
spec 1154 1378 1167
spec 1749 1378 1750
spec 1739 54 1751
spec 1729 788 1752
spec 1720 473 1753
mp 1106 1754 1173
+ 54 54
= 1756 523
+ 55 54
+ 1758 1758
= 1759 1272
imp 1757 1760
imp 1757 1761
= 1756 8
= 1759 1280
imp 1763 1764
imp 1757 1765
all 1766
= 1756 20
= 1759 382
imp 1763 1769
imp 1768 1770
all 1771
all 1772
+ 54 101
= 1774 8
+ 1758 1079
= 1776 382
imp 1775 1777
imp 1768 1778
all 1779
all 1780
all 1781
+ 1146 1079
= 1783 382
imp 477 1784
imp 1768 1785
all 1786
all 1787
all 1788
all 1789
spec 1165 54 1166
spec 1790 54 1791
spec 1782 54 1792
spec 1773 523 1793
spec 1767 523 1794
spec 1762 616 1795
= 1756 0
s 1105
= 1798 173
refl 1798
law 1800
subst 1799 1105 54 1173 1801
addS 54 1
law 1803
subst 1797 1798 523 1802 1804
mp 1757 1796 1805
mp 1757 1806 1805
mp 1712 1755 1807
mp 1667 1710 1808
mp 1622 1665 1809
mp 1577 1620 1810
mp 1532 1575 1811
mp 1487 1530 1812
mp 1395 1485 1813
= 617 1392
= 758 1385
+ 770 1402
= 696 1817
= 631 0
+ 1817 0
= 697 1820
imp 1819 1821
imp 1818 1822
= 719 8
= 709 0
= 720 11
imp 1825 1826
imp 1824 1827
all 1828
= 1364 8
+ 1364 20
= 1831 11
imp 340 1832
imp 1830 1833
all 1834
all 1835
spec 462 758 542
spec 1836 617 1837
spec 1829 1385 1838
spec 1823 1392 1839
= 696 0
+ 813 1
+ 774 1842
+ 773 1843
+ 796 1844
+ 787 1845
+ 466 1846
+ 770 1847
+ 51 1848
+ 772 802
+ 787 1850
+ 466 1851
+ 770 1852
+ 51 1853
+ 1849 1854
+ 1848 1853
= 1856 1384
+ 846 1
+ 813 1858
+ 774 1859
+ 797 1860
+ 796 1861
+ 787 1862
+ 466 1863
+ 773 825
+ 796 1865
+ 787 1866
+ 466 1867
+ 1864 1868
= 1869 1402
+ 51 1864
+ 51 1868
+ 1871 1872
= 1873 1411
imp 1870 1874
imp 812 1875
+ 874 1
+ 846 1877
+ 813 1878
+ 798 1879
+ 797 1880
+ 796 1881
+ 787 1882
+ 774 858
+ 797 1884
+ 796 1885
+ 787 1886
+ 1883 1887
= 1888 8
+ 51 1883
+ 51 1887
+ 1890 1891
= 1892 868
imp 1889 1893
imp 812 1894
all 1895
+ 901 1
+ 874 1897
+ 846 1898
+ 799 1899
+ 798 1900
+ 797 1901
+ 796 1902
+ 813 886
+ 798 1904
+ 797 1905
+ 796 1906
+ 1903 1907
= 1908 8
+ 51 1903
+ 51 1907
+ 1910 1911
= 1912 382
imp 1909 1913
imp 873 1914
all 1915
all 1916
+ 1462 1
+ 901 1918
+ 874 1919
+ 822 1920
+ 799 1921
+ 798 1922
+ 797 1923
+ 1924 101
= 1925 8
+ 51 1924
+ 1927 914
= 1928 382
imp 1926 1929
imp 873 1930
all 1931
all 1932
all 1933
spec 930 1848 942
spec 1934 1853 1935
spec 1917 1 1936
spec 1896 1384 1937
spec 1876 0 1938
mp 812 1939 948
+ 1847 1852
= 1941 1383
+ 1863 1867
= 1943 1401
+ 51 1863
+ 51 1867
+ 1945 1946
= 1947 1490
imp 1944 1948
imp 812 1949
+ 1882 1886
= 1951 8
+ 51 1882
+ 51 1886
+ 1953 1954
= 1955 868
imp 1952 1956
imp 812 1957
all 1958
+ 1902 1906
= 1960 8
+ 51 1902
+ 51 1906
+ 1962 1963
= 1964 382
imp 1961 1965
imp 873 1966
all 1967
all 1968
+ 1923 101
= 1970 8
+ 51 1923
+ 1972 914
= 1973 382
imp 1971 1974
imp 873 1975
all 1976
all 1977
all 1978
spec 930 1847 942
spec 1979 1852 1980
spec 1969 1 1981
spec 1959 1383 1982
spec 1950 8 1983
mp 812 1984 948
+ 1846 1851
= 1986 1382
+ 1862 1866
= 1988 1400
+ 51 1862
+ 51 1866
+ 1990 1991
= 1992 1535
imp 1989 1993
imp 812 1994
+ 1881 1885
= 1996 8
+ 51 1881
+ 51 1885
+ 1998 1999
= 2000 868
imp 1997 2001
imp 812 2002
all 2003
+ 1901 1905
= 2005 8
+ 51 1901
+ 51 1905
+ 2007 2008
= 2009 382
imp 2006 2010
imp 873 2011
all 2012
all 2013
+ 1922 101
= 2015 8
+ 51 1922
+ 2017 914
= 2018 382
imp 2016 2019
imp 873 2020
all 2021
all 2022
all 2023
spec 930 1846 942
spec 2024 1851 2025
spec 2014 1 2026
spec 2004 1382 2027
spec 1995 20 2028
mp 812 2029 948
+ 1845 1850
= 2031 1381
+ 1861 1865
= 2033 1399
+ 51 1861
+ 51 1865
+ 2035 2036
= 2037 1580
imp 2034 2038
imp 812 2039
+ 1880 1884
= 2041 8
+ 51 1880
+ 51 1884
+ 2043 2044
= 2045 868
imp 2042 2046
imp 812 2047
all 2048
+ 1900 1904
= 2050 8
+ 51 1900
+ 51 1904
+ 2052 2053
= 2054 382
imp 2051 2055
imp 873 2056
all 2057
all 2058
+ 1921 101
= 2060 8
+ 51 1921
+ 2062 914
= 2063 382
imp 2061 2064
imp 873 2065
all 2066
all 2067
all 2068
spec 930 1845 942
spec 2069 1850 2070
spec 2059 1 2071
spec 2049 1381 2072
spec 2040 101 2073
mp 812 2074 948
+ 1844 802
= 2076 1380
+ 1860 825
= 2078 1398
+ 51 1860
+ 55 825
+ 2080 2081
= 2082 1625
imp 2079 2083
imp 1045 2084
+ 1879 858
= 2086 8
+ 51 1879
+ 55 858
+ 2088 2089
= 2090 1060
imp 2087 2091
imp 1045 2092
all 2093
+ 1899 886
= 2095 8
+ 51 1899
+ 55 886
+ 2097 2098
= 2099 382
imp 2096 2100
imp 1065 2101
all 2102
all 2103
+ 1920 101
= 2105 8
+ 51 1920
+ 2107 1079
= 2108 382
imp 2106 2109
imp 1065 2110
all 2111
all 2112
all 2113
spec 1094 1844 1095
spec 2114 802 2115
spec 2104 54 2116
spec 2094 1380 2117
spec 2085 116 2118
mp 1045 2119 1101
+ 1843 801
= 2121 1379
+ 1859 824
= 2123 1397
+ 55 1859
+ 2125 1180
= 2126 1670
imp 2124 2127
imp 1106 2128
+ 1878 857
= 2130 8
+ 55 1878
+ 2132 1189
= 2133 1060
imp 2131 2134
imp 1106 2135
all 2136
+ 1898 885
= 2138 8
+ 55 1898
+ 2140 1198
= 2141 382
imp 2139 2142
imp 1125 2143
all 2144
all 2145
+ 1919 101
= 2147 8
+ 55 1919
+ 2149 914
= 2150 382
imp 2148 2151
imp 1125 2152
all 2153
all 2154
all 2155
spec 1154 1843 1167
spec 2156 801 2157
spec 2146 54 2158
spec 2137 1379 2159
spec 2129 297 2160
mp 1106 2161 1173
+ 1842 800
= 2163 1378
+ 1858 823
= 2165 1396
+ 55 1858
+ 2167 1226
= 2168 1715
imp 2166 2169
imp 1106 2170
+ 1877 856
= 2172 8
+ 55 1877
+ 2174 1235
= 2175 1060
imp 2173 2176
imp 1106 2177
all 2178
+ 1897 884
= 2180 8
+ 55 1897
+ 2182 1244
= 2183 382
imp 2181 2184
imp 1125 2185
all 2186
all 2187
+ 1918 101
= 2189 8
+ 55 1918
+ 2191 914
= 2192 382
imp 2190 2193
imp 1125 2194
all 2195
all 2196
all 2197
spec 1154 1842 1167
spec 2198 800 2199
spec 2188 54 2200
spec 2179 1378 2201
spec 2171 473 2202
mp 1106 2203 1173
+ 55 1
+ 2205 1273
= 2206 1758
imp 1045 2207
imp 1106 2208
= 1044 8
= 2206 1060
imp 2210 2211
imp 1106 2212
all 2213
= 2206 382
imp 2210 2215
imp 1125 2216
all 2217
all 2218
= 614 8
+ 2205 914
= 2221 382
imp 2220 2222
imp 1125 2223
all 2224
all 2225
all 2226
spec 1154 1 1167
spec 2227 54 2228
spec 2219 54 2229
spec 2214 54 2230
spec 2209 616 2231
mp 1106 2232 1173
mp 1045 2233 1101
mp 2164 2204 2234
mp 2122 2162 2235
mp 2077 2120 2236
mp 2032 2075 2237
mp 1987 2030 2238
mp 1942 1985 2239
mp 1857 1940 2240
= 295 1854
= 757 1849
+ 770 1864
= 695 2244
+ 2244 0
= 696 2246
imp 1356 2247
imp 2245 2248
= 717 8
= 718 0
= 719 11
imp 2251 2252
imp 2250 2253
all 2254
= 1362 8
+ 1362 20
= 2257 11
imp 340 2258
imp 2256 2259
all 2260
all 2261
spec 462 757 542
spec 2262 295 2263
spec 2255 1849 2264
spec 2249 1854 2265
= 695 0
+ 798 1842
+ 797 2268
+ 796 2269
+ 787 2270
+ 466 2271
+ 770 2272
+ 51 2273
+ 799 1
+ 774 2275
+ 773 2276
+ 796 2277
+ 787 2278
+ 466 2279
+ 770 2280
+ 51 2281
+ 2274 2282
+ 2273 2281
= 2284 1848
+ 799 1858
+ 798 2286
+ 797 2287
+ 796 2288
+ 787 2289
+ 466 2290
+ 822 1
+ 813 2292
+ 774 2293
+ 797 2294
+ 796 2295
+ 787 2296
+ 466 2297
+ 2291 2298
= 2299 1864
+ 51 2291
+ 51 2298
+ 2301 2302
= 2303 1871
imp 2300 2304
imp 812 2305
+ 822 1877
+ 799 2307
+ 798 2308
+ 797 2309
+ 796 2310
+ 787 2311
+ 855 1
+ 846 2313
+ 813 2314
+ 798 2315
+ 797 2316
+ 796 2317
+ 787 2318
+ 2312 2319
= 2320 8
+ 51 2312
+ 51 2319
+ 2322 2323
= 2324 868
imp 2321 2325
imp 812 2326
all 2327
+ 855 1897
+ 822 2329
+ 799 2330
+ 798 2331
+ 797 2332
+ 796 2333
+ 883 1
+ 874 2335
+ 846 2336
+ 799 2337
+ 798 2338
+ 797 2339
+ 796 2340
+ 2334 2341
= 2342 8
+ 51 2334
+ 51 2341
+ 2344 2345
= 2346 382
imp 2343 2347
imp 873 2348
all 2349
all 2350
+ 883 1918
+ 855 2352
+ 822 2353
+ 799 2354
+ 798 2355
+ 797 2356
+ 2357 101
= 2358 8
+ 51 2357
+ 2360 914
= 2361 382
imp 2359 2362
imp 873 2363
all 2364
all 2365
all 2366
spec 930 2273 942
spec 2367 2281 2368
spec 2351 1 2369
spec 2328 1848 2370
spec 2306 0 2371
mp 812 2372 948
+ 2272 2280
= 2374 1847
+ 2290 2297
= 2376 1863
+ 51 2290
+ 51 2297
+ 2378 2379
= 2380 1945
imp 2377 2381
imp 812 2382
+ 2311 2318
= 2384 8
+ 51 2311
+ 51 2318
+ 2386 2387
= 2388 868
imp 2385 2389
imp 812 2390
all 2391
+ 2333 2340
= 2393 8
+ 51 2333
+ 51 2340
+ 2395 2396
= 2397 382
imp 2394 2398
imp 873 2399
all 2400
all 2401
+ 2356 101
= 2403 8
+ 51 2356
+ 2405 914
= 2406 382
imp 2404 2407
imp 873 2408
all 2409
all 2410
all 2411
spec 930 2272 942
spec 2412 2280 2413
spec 2402 1 2414
spec 2392 1847 2415
spec 2383 8 2416
mp 812 2417 948
+ 2271 2279
= 2419 1846
+ 2289 2296
= 2421 1862
+ 51 2289
+ 51 2296
+ 2423 2424
= 2425 1990
imp 2422 2426
imp 812 2427
+ 2310 2317
= 2429 8
+ 51 2310
+ 51 2317
+ 2431 2432
= 2433 868
imp 2430 2434
imp 812 2435
all 2436
+ 2332 2339
= 2438 8
+ 51 2332
+ 51 2339
+ 2440 2441
= 2442 382
imp 2439 2443
imp 873 2444
all 2445
all 2446
+ 2355 101
= 2448 8
+ 51 2355
+ 2450 914
= 2451 382
imp 2449 2452
imp 873 2453
all 2454
all 2455
all 2456
spec 930 2271 942
spec 2457 2279 2458
spec 2447 1 2459
spec 2437 1846 2460
spec 2428 20 2461
mp 812 2462 948
+ 2270 2278
= 2464 1845
+ 2288 2295
= 2466 1861
+ 51 2288
+ 51 2295
+ 2468 2469
= 2470 2035
imp 2467 2471
imp 812 2472
+ 2309 2316
= 2474 8
+ 51 2309
+ 51 2316
+ 2476 2477
= 2478 868
imp 2475 2479
imp 812 2480
all 2481
+ 2331 2338
= 2483 8
+ 51 2331
+ 51 2338
+ 2485 2486
= 2487 382
imp 2484 2488
imp 873 2489
all 2490
all 2491
+ 2354 101
= 2493 8
+ 51 2354
+ 2495 914
= 2496 382
imp 2494 2497
imp 873 2498
all 2499
all 2500
all 2501
spec 930 2270 942
spec 2502 2278 2503
spec 2492 1 2504
spec 2482 1845 2505
spec 2473 101 2506
mp 812 2507 948
+ 2269 2277
= 2509 1844
+ 2287 2294
= 2511 1860
+ 51 2287
+ 51 2294
+ 2513 2514
= 2515 2080
imp 2512 2516
imp 812 2517
+ 2308 2315
= 2519 8
+ 51 2308
+ 51 2315
+ 2521 2522
= 2523 868
imp 2520 2524
imp 812 2525
all 2526
+ 2330 2337
= 2528 8
+ 51 2330
+ 51 2337
+ 2530 2531
= 2532 382
imp 2529 2533
imp 873 2534
all 2535
all 2536
+ 2353 101
= 2538 8
+ 51 2353
+ 2540 914
= 2541 382
imp 2539 2542
imp 873 2543
all 2544
all 2545
all 2546
spec 930 2269 942
spec 2547 2277 2548
spec 2537 1 2549
spec 2527 1844 2550
spec 2518 116 2551
mp 812 2552 948
+ 2268 2276
= 2554 1843
+ 2286 2293
= 2556 1859
+ 51 2286
+ 55 2293
+ 2558 2559
= 2560 2125
imp 2557 2561
imp 1045 2562
+ 2307 2314
= 2564 8
+ 51 2307
+ 55 2314
+ 2566 2567
= 2568 1060
imp 2565 2569
imp 1045 2570
all 2571
+ 2329 2336
= 2573 8
+ 51 2329
+ 55 2336
+ 2575 2576
= 2577 382
imp 2574 2578
imp 1065 2579
all 2580
all 2581
+ 2352 101
= 2583 8
+ 51 2352
+ 2585 1079
= 2586 382
imp 2584 2587
imp 1065 2588
all 2589
all 2590
all 2591
spec 1094 2268 1095
spec 2592 2276 2593
spec 2582 54 2594
spec 2572 1843 2595
spec 2563 297 2596
mp 1045 2597 1101
+ 1842 2275
= 2599 1842
+ 1858 2292
= 2601 1858
+ 51 1858
+ 55 2292
+ 2603 2604
= 2605 2167
imp 2602 2606
imp 1045 2607
+ 1877 2313
= 2609 8
+ 51 1877
+ 55 2313
+ 2611 2612
= 2613 1060
imp 2610 2614
imp 1045 2615
all 2616
+ 1897 2335
= 2618 8
+ 51 1897
+ 55 2335
+ 2620 2621
= 2622 382
imp 2619 2623
imp 1065 2624
all 2625
all 2626
+ 51 1918
+ 2628 1079
= 2629 382
imp 2190 2630
imp 1065 2631
all 2632
all 2633
all 2634
spec 1094 1842 1095
spec 2635 2275 2636
spec 2627 54 2637
spec 2617 1842 2638
spec 2608 473 2639
mp 1045 2640 1101
+ 51 1
+ 2205 2642
= 2643 2205
imp 812 2644
imp 1106 2645
= 811 8
= 2643 1060
imp 2647 2648
imp 1106 2649
all 2650
= 2643 382
imp 2647 2652
imp 1125 2653
all 2654
all 2655
spec 2227 1 2228
spec 2656 54 2657
spec 2651 1 2658
spec 2646 616 2659
mp 1106 2660 1173
mp 812 2661 948
mp 2600 2641 2662
mp 2555 2598 2663
mp 2510 2553 2664
mp 2465 2508 2665
mp 2420 2463 2666
mp 2375 2418 2667
mp 2285 2373 2668
= 474 2282
= 616 2274
+ 770 2291
= 630 2672
= 694 0
+ 2672 0
= 695 2675
imp 2674 2676
imp 2673 2677
= 708 8
= 716 0
= 717 11
imp 2680 2681
imp 2679 2682
all 2683
= 737 8
+ 737 20
= 2686 11
imp 340 2687
imp 2685 2688
all 2689
all 2690
spec 462 616 542
spec 2691 474 2692
spec 2684 2274 2693
spec 2678 2282 2694
= 0 2672
= 2672 0
spec 6 616 542
+ 1 2273
+ 1 2291
= 2700 5
= 2291 0
+ 1 2272
+ 1 2290
= 2704 5
= 2290 0
+ 1 2271
+ 1 2289
= 2708 5
= 2289 0
+ 1 2270
+ 1 2288
= 2712 5
= 2288 0
+ 1 2269
+ 1 2287
= 2716 5
= 2287 0
+ 1 2268
+ 1 2286
= 2720 5
= 2286 0
+ 1 1842
+ 1 1858
= 2724 5
= 1858 0
+ 616 1
add0 616
law 2728
= 1858 2
spec 56 616 542
refl 1842
law 2732
subst 2730 813 616 2731 2733
subst 2726 2727 616 2729 2734
refl 2723
law 2736
subst 2725 1842 616 2735 2737
+ 0 1858
= 2286 2739
spec 52 473 542
refl 2268
law 2742
subst 2740 798 1 2741 2743
subst 2722 2723 742 2738 2744
subst 2722 742 616 2698 2745
refl 2719
law 2747
subst 2721 2268 616 2746 2748
+ 0 2286
= 2287 2750
spec 52 297 542
refl 2269
law 2753
subst 2751 797 1 2752 2754
subst 2718 2719 742 2749 2755
subst 2718 742 616 2698 2756
refl 2715
law 2758
subst 2717 2269 616 2757 2759
+ 0 2287
= 2288 2761
spec 52 116 542
refl 2270
law 2764
subst 2762 796 1 2763 2765
subst 2714 2715 742 2760 2766
subst 2714 742 616 2698 2767
refl 2711
law 2769
subst 2713 2270 616 2768 2770
+ 0 2288
= 2289 2772
spec 52 101 542
refl 2271
law 2775
subst 2773 787 1 2774 2776
subst 2710 2711 742 2771 2777
subst 2710 742 616 2698 2778
refl 2707
law 2780
subst 2709 2271 616 2779 2781
+ 0 2289
= 2290 2783
spec 52 20 542
refl 2272
law 2786
subst 2784 466 1 2785 2787
subst 2706 2707 742 2782 2788
subst 2706 742 616 2698 2789
refl 2703
law 2791
subst 2705 2272 616 2790 2792
+ 0 2290
= 2291 2794
spec 52 8 542
refl 2273
law 2797
subst 2795 770 1 2796 2798
subst 2702 2703 742 2793 2799
subst 2702 742 616 2698 2800
refl 2699
law 2802
subst 2701 2273 616 2801 2803
+ 0 2291
= 2672 2805
spec 52 0 542
refl 2274
law 2808
subst 2806 51 1 2807 2809
subst 2697 2699 742 2804 2810
subst 2697 742 616 2698 2811
subst 2696 2274 616 2812 2809
mp 2671 2695 2813
+ 797 2276
+ 796 2815
+ 787 2816
+ 466 2817
+ 770 2818
+ 51 2819
+ 798 2275
+ 773 2821
+ 796 2822
+ 787 2823
+ 466 2824
+ 770 2825
+ 51 2826
+ 2820 2827
+ 2819 2826
= 2829 2281
+ 798 2293
+ 797 2831
+ 796 2832
+ 787 2833
+ 466 2834
+ 799 2292
+ 774 2836
+ 797 2837
+ 796 2838
+ 787 2839
+ 466 2840
+ 2835 2841
= 2842 2298
+ 51 2835
+ 51 2841
+ 2844 2845
= 2846 2302
imp 2843 2847
imp 812 2848
+ 799 2314
+ 798 2850
+ 797 2851
+ 796 2852
+ 787 2853
+ 822 2313
+ 813 2855
+ 798 2856
+ 797 2857
+ 796 2858
+ 787 2859
+ 2854 2860
= 2861 8
+ 51 2854
+ 51 2860
+ 2863 2864
= 2865 868
imp 2862 2866
imp 812 2867
all 2868
+ 822 2336
+ 799 2870
+ 798 2871
+ 797 2872
+ 796 2873
+ 855 2335
+ 846 2875
+ 799 2876
+ 798 2877
+ 797 2878
+ 796 2879
+ 2874 2880
= 2881 8
+ 51 2874
+ 51 2880
+ 2883 2884
= 2885 382
imp 2882 2886
imp 873 2887
all 2888
all 2889
* 1 902
+ 2891 1
+ 901 2892
+ 855 2893
+ 822 2894
+ 799 2895
+ 798 2896
+ 797 2897
+ 2898 101
= 2899 8
+ 51 2898
+ 2901 914
= 2902 382
imp 2900 2903
imp 873 2904
all 2905
all 2906
all 2907
spec 930 2819 942
spec 2908 2826 2909
spec 2890 1 2910
spec 2869 2281 2911
spec 2849 0 2912
mp 812 2913 948
+ 2818 2825
= 2915 2280
+ 2834 2840
= 2917 2297
+ 51 2834
+ 51 2840
+ 2919 2920
= 2921 2379
imp 2918 2922
imp 812 2923
+ 2853 2859
= 2925 8
+ 51 2853
+ 51 2859
+ 2927 2928
= 2929 868
imp 2926 2930
imp 812 2931
all 2932
+ 2873 2879
= 2934 8
+ 51 2873
+ 51 2879
+ 2936 2937
= 2938 382
imp 2935 2939
imp 873 2940
all 2941
all 2942
+ 2897 101
= 2944 8
+ 51 2897
+ 2946 914
= 2947 382
imp 2945 2948
imp 873 2949
all 2950
all 2951
all 2952
spec 930 2818 942
spec 2953 2825 2954
spec 2943 1 2955
spec 2933 2280 2956
spec 2924 8 2957
mp 812 2958 948
+ 2817 2824
= 2960 2279
+ 2833 2839
= 2962 2296
+ 51 2833
+ 51 2839
+ 2964 2965
= 2966 2424
imp 2963 2967
imp 812 2968
+ 2852 2858
= 2970 8
+ 51 2852
+ 51 2858
+ 2972 2973
= 2974 868
imp 2971 2975
imp 812 2976
all 2977
+ 2872 2878
= 2979 8
+ 51 2872
+ 51 2878
+ 2981 2982
= 2983 382
imp 2980 2984
imp 873 2985
all 2986
all 2987
+ 2896 101
= 2989 8
+ 51 2896
+ 2991 914
= 2992 382
imp 2990 2993
imp 873 2994
all 2995
all 2996
all 2997
spec 930 2817 942
spec 2998 2824 2999
spec 2988 1 3000
spec 2978 2279 3001
spec 2969 20 3002
mp 812 3003 948
+ 2816 2823
= 3005 2278
+ 2832 2838
= 3007 2295
+ 51 2832
+ 51 2838
+ 3009 3010
= 3011 2469
imp 3008 3012
imp 812 3013
+ 2851 2857
= 3015 8
+ 51 2851
+ 51 2857
+ 3017 3018
= 3019 868
imp 3016 3020
imp 812 3021
all 3022
+ 2871 2877
= 3024 8
+ 51 2871
+ 51 2877
+ 3026 3027
= 3028 382
imp 3025 3029
imp 873 3030
all 3031
all 3032
+ 2895 101
= 3034 8
+ 51 2895
+ 3036 914
= 3037 382
imp 3035 3038
imp 873 3039
all 3040
all 3041
all 3042
spec 930 2816 942
spec 3043 2823 3044
spec 3033 1 3045
spec 3023 2278 3046
spec 3014 101 3047
mp 812 3048 948
+ 2815 2822
= 3050 2277
+ 2831 2837
= 3052 2294
+ 51 2831
+ 51 2837
+ 3054 3055
= 3056 2514
imp 3053 3057
imp 812 3058
+ 2850 2856
= 3060 8
+ 51 2850
+ 51 2856
+ 3062 3063
= 3064 868
imp 3061 3065
imp 812 3066
all 3067
+ 2870 2876
= 3069 8
+ 51 2870
+ 51 2876
+ 3071 3072
= 3073 382
imp 3070 3074
imp 873 3075
all 3076
all 3077
+ 2894 101
= 3079 8
+ 51 2894
+ 3081 914
= 3082 382
imp 3080 3083
imp 873 3084
all 3085
all 3086
all 3087
spec 930 2815 942
spec 3088 2822 3089
spec 3078 1 3090
spec 3068 2277 3091
spec 3059 116 3092
mp 812 3093 948
+ 2276 2821
= 3095 2276
+ 2293 2836
= 3097 2293
+ 51 2293
+ 55 2836
+ 3099 3100
= 3101 2559
imp 3098 3102
imp 1045 3103
+ 2314 2855
= 3105 8
+ 51 2314
+ 55 2855
+ 3107 3108
= 3109 1060
imp 3106 3110
imp 1045 3111
all 3112
+ 2336 2875
= 3114 8
+ 51 2336
+ 55 2875
+ 3116 3117
= 3118 382
imp 3115 3119
imp 1065 3120
all 3121
all 3122
+ 2893 101
= 3124 8
+ 51 2893
+ 3126 1079
= 3127 382
imp 3125 3128
imp 1065 3129
all 3130
all 3131
all 3132
spec 1094 2276 1095
spec 3133 2821 3134
spec 3123 54 3135
spec 3113 2276 3136
spec 3104 297 3137
mp 1045 3138 1101
+ 2275 2275
= 3140 2275
+ 2292 2292
= 3142 2292
+ 51 2292
+ 2604 3144
= 3145 2604
imp 3143 3146
imp 1106 3147
+ 2313 2313
= 3149 8
+ 51 2313
+ 2612 3151
= 3152 1060
imp 3150 3153
imp 1106 3154
all 3155
+ 2335 2335
= 3157 8
+ 51 2335
+ 2621 3159
= 3160 382
imp 3158 3161
imp 1125 3162
all 3163
all 3164
+ 2892 101
= 3166 8
+ 55 2892
+ 3168 914
= 3169 382
imp 3167 3170
imp 1125 3171
all 3172
all 3173
all 3174
spec 1154 2275 1167
spec 3175 2275 3176
spec 3165 54 3177
spec 3156 2275 3178
spec 3148 473 3179
mp 1106 3180 1173
+ 2642 2642
= 3182 2642
imp 812 3183
imp 812 3184
= 3182 868
imp 2647 3186
imp 812 3187
all 3188
= 3182 382
imp 2647 3190
imp 873 3191
all 3192
all 3193
+ 2642 914
= 3195 382
imp 2220 3196
imp 873 3197
all 3198
all 3199
all 3200
spec 930 1 942
spec 3201 1 3202
spec 3194 1 3203
spec 3189 1 3204
spec 3185 616 3205
mp 812 3206 948
mp 812 3207 948
mp 3141 3181 3208
mp 3096 3139 3209
mp 3051 3094 3210
mp 3006 3049 3211
mp 2961 3004 3212
mp 2916 2959 3213
mp 2830 2914 3214
= 297 2827
= 473 2820
+ 770 2835
= 616 3218
= 473 0
+ 3218 0
= 694 3221
imp 3220 3222
imp 3219 3223
= 630 8
= 616 0
= 716 11
imp 3226 3227
imp 3225 3228
all 3229
+ 708 20
= 3231 11
imp 340 3232
imp 2679 3233
all 3234
all 3235
spec 462 473 542
spec 3236 297 3237
spec 3230 2820 3238
spec 3224 2827 3239
= 0 3218
= 3218 0
spec 6 473 542
+ 1 2819
+ 1 2835
= 3245 5
= 2835 0
+ 1 2818
+ 1 2834
= 3249 5
= 2834 0
+ 1 2817
+ 1 2833
= 3253 5
= 2833 0
+ 1 2816
+ 1 2832
= 3257 5
= 2832 0
+ 1 2815
+ 1 2831
= 3261 5
= 2831 0
+ 1 2276
+ 1 2293
= 3265 5
= 2293 0
+ 473 1
add0 473
law 3269
+ 473 2275
+ 616 2292
+ 616 0
= 3272 3273
= 2292 0
add0 1
law 3276
= 2292 2
spec 52 616 542
refl 2275
law 3280
subst 3278 799 1 3279 3281
subst 3275 811 1 3277 3282
refl 3271
law 3284
subst 3274 2275 1 3283 3285
+ 0 2292
= 2293 3287
spec 56 473 542
refl 2276
law 3290
subst 3288 774 473 3289 3291
subst 3267 3271 3268 3286 3292
subst 3267 3268 473 3270 3293
refl 3264
law 3295
subst 3266 2276 473 3294 3296
+ 0 2293
= 2831 3298
refl 2815
law 3300
subst 3299 797 1 2752 3301
subst 3263 3264 647 3297 3302
subst 3263 647 473 3243 3303
refl 3260
law 3305
subst 3262 2815 473 3304 3306
+ 0 2831
= 2832 3308
refl 2816
law 3310
subst 3309 796 1 2763 3311
subst 3259 3260 647 3307 3312
subst 3259 647 473 3243 3313
refl 3256
law 3315
subst 3258 2816 473 3314 3316
+ 0 2832
= 2833 3318
refl 2817
law 3320
subst 3319 787 1 2774 3321
subst 3255 3256 647 3317 3322
subst 3255 647 473 3243 3323
refl 3252
law 3325
subst 3254 2817 473 3324 3326
+ 0 2833
= 2834 3328
refl 2818
law 3330
subst 3329 466 1 2785 3331
subst 3251 3252 647 3327 3332
subst 3251 647 473 3243 3333
refl 3248
law 3335
subst 3250 2818 473 3334 3336
+ 0 2834
= 2835 3338
refl 2819
law 3340
subst 3339 770 1 2796 3341
subst 3247 3248 647 3337 3342
subst 3247 647 473 3243 3343
refl 3244
law 3345
subst 3246 2819 473 3344 3346
+ 0 2835
= 3218 3348
refl 2820
law 3350
subst 3349 51 1 2807 3351
subst 3242 3244 647 3347 3352
subst 3242 647 473 3243 3353
subst 3241 2820 473 3354 3351
mp 3217 3240 3355
+ 770 2841
= 0 3357
= 3357 0
spec 6 297 542
+ 1 2826
+ 1 2841
= 3362 5
= 2841 0
+ 1 2825
+ 1 2840
= 3366 5
= 2840 0
+ 1 2824
+ 1 2839
= 3370 5
= 2839 0
+ 1 2823
+ 1 2838
= 3374 5
= 2838 0
+ 1 2822
+ 1 2837
= 3378 5
= 2837 0
+ 297 1
add0 297
law 3382
+ 297 2821
+ 473 2836
+ 473 0
= 3385 3386
= 2836 0
+ 1 2275
+ 1 2292
= 3390 5
refl 3389
law 3392
subst 3391 2275 1 3283 3393
= 2836 3287
refl 2821
law 3396
subst 3395 798 1 2741 3397
subst 3388 3389 811 3394 3398
subst 3388 811 1 3277 3399
refl 3384
law 3401
subst 3387 2821 1 3400 3402
+ 0 2836
= 2837 3404
spec 56 297 542
refl 2822
law 3407
subst 3405 773 297 3406 3408
subst 3380 3384 3381 3403 3409
subst 3380 3381 297 3383 3410
refl 3377
law 3412
subst 3379 2822 297 3411 3413
+ 0 2837
= 2838 3415
refl 2823
law 3417
subst 3416 796 1 2763 3418
subst 3376 3377 637 3414 3419
subst 3376 637 297 3360 3420
refl 3373
law 3422
subst 3375 2823 297 3421 3423
+ 0 2838
= 2839 3425
refl 2824
law 3427
subst 3426 787 1 2774 3428
subst 3372 3373 637 3424 3429
subst 3372 637 297 3360 3430
refl 3369
law 3432
subst 3371 2824 297 3431 3433
+ 0 2839
= 2840 3435
refl 2825
law 3437
subst 3436 466 1 2785 3438
subst 3368 3369 637 3434 3439
subst 3368 637 297 3360 3440
refl 3365
law 3442
subst 3367 2825 297 3441 3443
+ 0 2840
= 2841 3445
refl 2826
law 3447
subst 3446 770 1 2796 3448
subst 3364 3365 637 3444 3449
subst 3364 637 297 3360 3450
refl 3361
law 3452
subst 3363 2826 297 3451 3453
+ 0 2841
= 3357 3455
refl 2827
law 3457
subst 3456 51 1 2807 3458
subst 3359 3361 637 3454 3459
subst 3359 637 297 3360 3460
subst 3358 2827 297 3461 3458
mp 3216 3356 3462
subst 2674 2828 2282 3215 3463
mp 2670 2814 3464
subst 2267 2283 1849 2669 3465
mp 2243 2266 3466
+ 54 116
= 1155 0
+ 787 803
+ 466 3470
+ 770 3471
+ 51 3472
+ 797 2821
+ 772 3474
+ 787 3475
+ 466 3476
+ 770 3477
+ 51 3478
+ 3473 3479
+ 3472 3478
= 3481 1853
+ 796 826
+ 787 3483
+ 466 3484
+ 798 2836
+ 773 3486
+ 796 3487
+ 787 3488
+ 466 3489
+ 3485 3490
= 3491 1868
+ 51 3485
+ 51 3490
+ 3493 3494
= 3495 1872
imp 3492 3496
imp 812 3497
+ 797 859
+ 796 3499
+ 787 3500
+ 799 2855
+ 774 3502
+ 797 3503
+ 796 3504
+ 787 3505
+ 3501 3506
= 3507 8
+ 51 3501
+ 51 3506
+ 3509 3510
= 3511 868
imp 3508 3512
imp 812 3513
all 3514
+ 798 887
+ 797 3516
+ 796 3517
+ 822 2875
+ 813 3519
+ 798 3520
+ 797 3521
+ 796 3522
+ 3518 3523
= 3524 8
+ 51 3518
+ 51 3523
+ 3526 3527
= 3528 382
imp 3525 3529
imp 873 3530
all 3531
all 3532
+ 2891 54
+ 883 3534
+ 855 3535
+ 822 3536
+ 799 3537
+ 798 3538
+ 797 3539
+ 3540 101
= 3541 8
+ 51 3540
+ 3543 914
= 3544 382
imp 3542 3545
imp 873 3546
all 3547
all 3548
all 3549
spec 930 3472 942
spec 3550 3478 3551
spec 3533 1 3552
spec 3515 1853 3553
spec 3498 0 3554
mp 812 3555 948
+ 3471 3477
= 3557 1852
+ 3484 3489
= 3559 1867
+ 51 3484
+ 51 3489
+ 3561 3562
= 3563 1946
imp 3560 3564
imp 812 3565
+ 3500 3505
= 3567 8
+ 51 3500
+ 51 3505
+ 3569 3570
= 3571 868
imp 3568 3572
imp 812 3573
all 3574
+ 3517 3522
= 3576 8
+ 51 3517
+ 51 3522
+ 3578 3579
= 3580 382
imp 3577 3581
imp 873 3582
all 3583
all 3584
+ 3539 101
= 3586 8
+ 51 3539
+ 3588 914
= 3589 382
imp 3587 3590
imp 873 3591
all 3592
all 3593
all 3594
spec 930 3471 942
spec 3595 3477 3596
spec 3585 1 3597
spec 3575 1852 3598
spec 3566 8 3599
mp 812 3600 948
+ 3470 3476
= 3602 1851
+ 3483 3488
= 3604 1866
+ 51 3483
+ 51 3488
+ 3606 3607
= 3608 1991
imp 3605 3609
imp 812 3610
+ 3499 3504
= 3612 8
+ 51 3499
+ 51 3504
+ 3614 3615
= 3616 868
imp 3613 3617
imp 812 3618
all 3619
+ 3516 3521
= 3621 8
+ 51 3516
+ 51 3521
+ 3623 3624
= 3625 382
imp 3622 3626
imp 873 3627
all 3628
all 3629
+ 3538 101
= 3631 8
+ 51 3538
+ 3633 914
= 3634 382
imp 3632 3635
imp 873 3636
all 3637
all 3638
all 3639
spec 930 3470 942
spec 3640 3476 3641
spec 3630 1 3642
spec 3620 1851 3643
spec 3611 20 3644
mp 812 3645 948
+ 803 3475
= 3647 1850
+ 826 3487
= 3649 1865
+ 51 826
+ 51 3487
+ 3651 3652
= 3653 2036
imp 3650 3654
imp 812 3655
+ 859 3503
= 3657 8
+ 51 859
+ 51 3503
+ 3659 3660
= 3661 868
imp 3658 3662
imp 812 3663
all 3664
+ 887 3520
= 3666 8
+ 51 887
+ 51 3520
+ 3668 3669
= 3670 382
imp 3667 3671
imp 873 3672
all 3673
all 3674
+ 3537 101
= 3676 8
+ 51 3537
+ 3678 914
= 3679 382
imp 3677 3680
imp 873 3681
all 3682
all 3683
all 3684
spec 930 803 942
spec 3685 3475 3686
spec 3675 1 3687
spec 3665 1850 3688
spec 3656 101 3689
mp 812 3690 948
+ 802 3474
= 3692 802
+ 825 3486
= 3694 825
+ 55 3486
+ 1110 3696
= 3697 2081
imp 3695 3698
imp 1045 3699
+ 858 3502
= 3701 8
+ 55 3502
+ 1119 3703
= 3704 1060
imp 3702 3705
imp 1045 3706
all 3707
+ 886 3519
= 3709 8
+ 55 3519
+ 1129 3711
= 3712 382
imp 3710 3713
imp 1065 3714
all 3715
all 3716
+ 3536 101
= 3718 8
+ 51 3536
+ 3720 1079
= 3721 382
imp 3719 3722
imp 1065 3723
all 3724
all 3725
all 3726
spec 1094 802 1095
spec 3727 3474 3728
spec 3717 54 3729
spec 3708 802 3730
spec 3700 116 3731
mp 1045 3732 1101
+ 801 2821
= 3734 801
+ 824 2836
= 3736 824
+ 51 2836
+ 1180 3738
= 3739 1180
imp 3737 3740
imp 812 3741
+ 857 2855
= 3743 8
+ 51 2855
+ 1189 3745
= 3746 868
imp 3744 3747
imp 812 3748
all 3749
+ 885 2875
= 3751 8
+ 51 2875
+ 1198 3753
= 3754 382
imp 3752 3755
imp 873 3756
all 3757
all 3758
+ 3535 101
= 3760 8
+ 51 3535
+ 3762 914
= 3763 382
imp 3761 3764
imp 873 3765
all 3766
all 3767
all 3768
spec 930 801 942
spec 3769 2821 3770
spec 3759 1 3771
spec 3750 801 3772
spec 3742 297 3773
mp 812 3774 948
+ 800 2275
= 3776 800
+ 823 2292
= 3778 823
+ 1226 3144
= 3780 1226
imp 3779 3781
imp 812 3782
+ 856 2313
= 3784 8
+ 1235 3151
= 3786 868
imp 3785 3787
imp 812 3788
all 3789
+ 884 2335
= 3791 8
+ 1244 3159
= 3793 382
imp 3792 3794
imp 873 3795
all 3796
all 3797
+ 3534 101
= 3799 8
+ 51 3534
+ 3801 914
= 3802 382
imp 3800 3803
imp 873 3804
all 3805
all 3806
all 3807
spec 930 800 942
spec 3808 2275 3809
spec 3798 1 3810
spec 3790 800 3811
spec 3783 473 3812
mp 812 3813 948
+ 1273 2642
= 3815 1273
imp 1106 3816
imp 812 3817
= 1105 8
= 3815 868
imp 3819 3820
imp 812 3821
all 3822
= 3815 382
imp 3819 3824
imp 873 3825
all 3826
all 3827
+ 1273 914
= 3829 382
imp 1775 3830
imp 873 3831
all 3832
all 3833
all 3834
spec 930 54 942
spec 3835 1 3836
spec 3828 1 3837
spec 3823 54 3838
spec 3818 616 3839
mp 812 3840 948
mp 1106 3841 1173
mp 3777 3814 3842
mp 3735 3775 3843
mp 3693 3733 3844
mp 3648 3691 3845
mp 3603 3646 3846
mp 3558 3601 3847
mp 3482 3556 3848
= 116 3479
= 54 3473
+ 770 3485
= 54 3852
= 297 0
+ 3852 0
= 1155 3855
imp 3854 3856
imp 3853 3857
= 54 8
+ 54 473
= 3860 11
imp 3220 3861
imp 3859 3862
all 3863
+ 54 20
= 3865 11
imp 340 3866
imp 3859 3867
all 3868
all 3869
spec 462 54 542
spec 3870 116 3871
spec 3864 3473 3872
spec 3858 3479 3873
= 54 3472
= 54 0
+ 770 0
= 54 3877
imp 3876 3878
spec 471 0 542
spec 470 54 3880
spec 3879 3472 3881
= 54 3471
= 54 467
imp 3876 3884
+ 787 0
= 8 3886
imp 93 3887
all 3888
spec 471 8 542
spec 3889 54 3890
spec 3885 3471 3891
= 54 3470
= 54 3886
imp 3876 3894
+ 796 0
= 8 3896
imp 93 3897
all 3898
spec 471 20 542
spec 3899 54 3900
spec 3895 3470 3901
= 54 803
= 54 3896
imp 3876 3904
+ 797 0
= 8 3906
imp 93 3907
all 3908
spec 471 101 542
spec 3909 54 3910
spec 3905 803 3911
= 54 802
= 54 3906
imp 3876 3914
+ 798 0
= 8 3916
imp 93 3917
all 3918
spec 471 116 542
spec 3919 54 3920
spec 3915 802 3921
= 54 801
= 54 3916
imp 3876 3924
+ 799 0
= 8 3926
imp 93 3927
all 3928
spec 471 297 542
spec 3929 54 3930
spec 3925 801 3931
= 54 800
= 54 3926
imp 3876 3934
+ 822 0
= 8 3936
imp 93 3937
all 3938
spec 471 473 542
spec 3939 54 3940
spec 3935 800 3941
= 54 54
= 54 3936
imp 3876 3944
+ 855 0
= 8 3946
imp 93 3947
all 3948
spec 471 616 542
spec 3949 54 3950
spec 3945 54 3951
refl 54
law 3953
mp 3943 3952 3954
mp 3933 3942 3955
mp 3923 3932 3956
mp 3913 3922 3957
mp 3903 3912 3958
mp 3893 3902 3959
mp 3883 3892 3960
mp 3875 3882 3961
mp 3851 3874 3962
+ 770 3490
= 0 3964
= 3964 0
spec 6 116 542
+ 1 3478
+ 1 3490
= 3969 5
= 3490 0
+ 1 3477
+ 1 3489
= 3973 5
= 3489 0
+ 1 3476
+ 1 3488
= 3977 5
= 3488 0
+ 1 3475
+ 1 3487
= 3981 5
= 3487 0
+ 116 1
add0 116
law 3985
+ 116 3474
+ 297 3486
+ 297 0
= 3988 3989
= 3486 0
+ 1 2821
+ 1 2836
= 3993 5
refl 3992
law 3995
subst 3994 2821 1 3400 3996
= 3486 3404
refl 3474
law 3999
subst 3998 797 1 2752 4000
subst 3991 3992 811 3997 4001
subst 3991 811 1 3277 4002
refl 3987
law 4004
subst 3990 3474 1 4003 4005
+ 0 3486
= 3487 4007
spec 56 116 542
refl 3475
law 4010
subst 4008 772 116 4009 4011
subst 3983 3987 3984 4006 4012
subst 3983 3984 116 3986 4013
refl 3980
law 4015
subst 3982 3475 116 4014 4016
+ 0 3487
= 3488 4018
refl 3476
law 4020
subst 4019 787 1 2774 4021
subst 3979 3980 628 4017 4022
subst 3979 628 116 3967 4023
refl 3976
law 4025
subst 3978 3476 116 4024 4026
+ 0 3488
= 3489 4028
refl 3477
law 4030
subst 4029 466 1 2785 4031
subst 3975 3976 628 4027 4032
subst 3975 628 116 3967 4033
refl 3972
law 4035
subst 3974 3477 116 4034 4036
+ 0 3489
= 3490 4038
refl 3478
law 4040
subst 4039 770 1 2796 4041
subst 3971 3972 628 4037 4042
subst 3971 628 116 3967 4043
refl 3968
law 4045
subst 3970 3478 116 4044 4046
+ 0 3490
= 3964 4048
refl 3479
law 4050
subst 4049 51 1 2807 4051
subst 3966 3968 628 4047 4052
subst 3966 628 116 3967 4053
subst 3965 3479 116 4054 4051
mp 3850 3963 4055
subst 3469 3480 1854 3849 4056
spec 464 116 542
subst 1356 3468 1854 4057 4058
mp 2242 3467 4059
subst 1841 1855 1385 2241 4060
mp 1816 1840 4061
+ 2274 3473
+ 2273 3472
= 4064 1391
+ 2291 3485
= 4066 1408
+ 2301 3493
= 4068 1412
imp 4067 4069
imp 812 4070
+ 2312 3501
= 4072 8
+ 2322 3509
= 4074 868
imp 4073 4075
imp 812 4076
all 4077
+ 2334 3518
= 4079 8
+ 2344 3526
= 4081 382
imp 4080 4082
imp 873 4083
all 4084
all 4085
spec 2367 3472 2368
spec 4086 1 4087
spec 4078 1391 4088
spec 4071 0 4089
mp 812 4090 948
+ 2272 3471
= 4092 1390
+ 2290 3484
= 4094 1407
+ 2378 3561
= 4096 1491
imp 4095 4097
imp 812 4098
+ 2311 3500
= 4100 8
+ 2386 3569
= 4102 868
imp 4101 4103
imp 812 4104
all 4105
+ 2333 3517
= 4107 8
+ 2395 3578
= 4109 382
imp 4108 4110
imp 873 4111
all 4112
all 4113
spec 2412 3471 2413
spec 4114 1 4115
spec 4106 1390 4116
spec 4099 8 4117
mp 812 4118 948
+ 2271 3470
= 4120 1389
+ 2289 3483
= 4122 1406
+ 2423 3606
= 4124 1536
imp 4123 4125
imp 812 4126
+ 2310 3499
= 4128 8
+ 2431 3614
= 4130 868
imp 4129 4131
imp 812 4132
all 4133
+ 2332 3516
= 4135 8
+ 2440 3623
= 4137 382
imp 4136 4138
imp 873 4139
all 4140
all 4141
spec 2457 3470 2458
spec 4142 1 4143
spec 4134 1389 4144
spec 4127 20 4145
mp 812 4146 948
+ 2270 803
= 4148 1388
+ 2288 826
= 4150 1405
+ 2468 3651
= 4152 1581
imp 4151 4153
imp 812 4154
+ 2309 859
= 4156 8
+ 2476 3659
= 4158 868
imp 4157 4159
imp 812 4160
all 4161
+ 2331 887
= 4163 8
+ 2485 3668
= 4165 382
imp 4164 4166
imp 873 4167
all 4168
all 4169
spec 2502 803 2503
spec 4170 1 4171
spec 4162 1388 4172
spec 4155 101 4173
mp 812 4174 948
+ 2269 802
= 4176 1387
+ 2287 825
= 4178 1404
+ 2513 1110
= 4180 1626
imp 4179 4181
imp 812 4182
+ 2308 858
= 4184 8
+ 2521 1119
= 4186 868
imp 4185 4187
imp 812 4188
all 4189
+ 2330 886
= 4191 8
+ 2530 1129
= 4193 382
imp 4192 4194
imp 873 4195
all 4196
all 4197
spec 2547 802 2548
spec 4198 1 4199
spec 4190 1387 4200
spec 4183 116 4201
mp 812 4202 948
+ 2268 801
= 4204 1386
+ 2286 824
= 4206 1403
+ 2558 1180
= 4208 1671
imp 4207 4209
imp 812 4210
+ 2307 857
= 4212 8
+ 2566 1189
= 4214 868
imp 4213 4215
imp 812 4216
all 4217
+ 2329 885
= 4219 8
+ 2575 1198
= 4221 382
imp 4220 4222
imp 873 4223
all 4224
all 4225
+ 2585 914
= 4227 382
imp 2584 4228
imp 873 4229
all 4230
all 4231
all 4232
spec 930 2268 942
spec 4233 801 4234
spec 4226 1 4235
spec 4218 1386 4236
spec 4211 297 4237
mp 812 4238 948
+ 2603 1226
= 4240 1716
imp 2166 4241
imp 812 4242
+ 2611 1235
= 4244 868
imp 2173 4245
imp 812 4246
all 4247
+ 2620 1244
= 4249 382
imp 2181 4250
imp 873 4251
all 4252
all 4253
+ 2628 914
= 4255 382
imp 2190 4256
imp 873 4257
all 4258
all 4259
all 4260
spec 930 1842 942
spec 4261 800 4262
spec 4254 1 4263
spec 4248 1378 4264
spec 4243 473 4265
mp 812 4266 948
mp 2164 4267 2234
mp 4205 4239 4268
mp 4177 4203 4269
mp 4149 4175 4270
mp 4121 4147 4271
mp 4093 4119 4272
mp 4065 4091 4273
= 631 2675
imp 3876 4275
imp 2673 4276
= 709 11
imp 3876 4278
imp 2679 4279
all 4280
spec 2691 54 2692
spec 4281 2274 4282
spec 4277 3473 4283
mp 2671 4284 2813
mp 3851 4285 3962
subst 1819 4063 1392 4274 4286
mp 1815 4062 4287
subst 1377 1393 795 1814 4288
mp 1347 1376 4289
= 3468 0
+ 796 3474
+ 771 4292
+ 466 4293
+ 770 4294
+ 51 4295
+ 3473 4296
+ 3472 4295
= 4298 806
+ 797 3486
+ 772 4300
+ 787 4301
+ 466 4302
+ 3485 4303
= 4304 829
+ 51 4303
+ 3493 4306
= 4307 840
imp 4305 4308
imp 812 4309
+ 798 3502
+ 773 4311
+ 796 4312
+ 787 4313
+ 3501 4314
= 4315 8
+ 51 4314
+ 3509 4317
= 4318 868
imp 4316 4319
imp 812 4320
all 4321
+ 799 3519
+ 774 4323
+ 797 4324
+ 796 4325
+ 3518 4326
= 4327 8
+ 51 4326
+ 3526 4329
= 4330 382
imp 4328 4331
imp 873 4332
all 4333
all 4334
spec 3550 4295 3551
spec 4335 1 4336
spec 4322 806 4337
spec 4310 0 4338
mp 812 4339 948
+ 3471 4294
= 4341 805
+ 3484 4302
= 4343 828
+ 51 4302
+ 3561 4345
= 4346 955
imp 4344 4347
imp 812 4348
+ 3500 4313
= 4350 8
+ 51 4313
+ 3569 4352
= 4353 868
imp 4351 4354
imp 812 4355
all 4356
+ 3517 4325
= 4358 8
+ 51 4325
+ 3578 4360
= 4361 382
imp 4359 4362
imp 873 4363
all 4364
all 4365
spec 3595 4294 3596
spec 4366 1 4367
spec 4357 805 4368
spec 4349 8 4369
mp 812 4370 948
+ 3470 4293
= 4372 804
+ 3483 4301
= 4374 827
+ 51 4301
+ 3606 4376
= 4377 1001
imp 4375 4378
imp 812 4379
+ 3499 4312
= 4381 8
+ 51 4312
+ 3614 4383
= 4384 868
imp 4382 4385
imp 812 4386
all 4387
+ 3516 4324
= 4389 8
+ 51 4324
+ 3623 4391
= 4392 382
imp 4390 4393
imp 873 4394
all 4395
all 4396
spec 3640 4293 3641
spec 4397 1 4398
spec 4388 804 4399
spec 4380 20 4400
mp 812 4401 948
+ 803 4292
= 4403 803
+ 826 4300
= 4405 826
+ 55 4300
+ 3651 4407
= 4408 1049
imp 4406 4409
imp 1045 4410
+ 859 4311
= 4412 8
+ 55 4311
+ 3659 4414
= 4415 1060
imp 4413 4416
imp 1045 4417
all 4418
+ 887 4323
= 4420 8
+ 55 4323
+ 3668 4422
= 4423 382
imp 4421 4424
imp 1065 4425
all 4426
all 4427
+ 3678 1079
= 4429 382
imp 3677 4430
imp 1065 4431
all 4432
all 4433
all 4434
spec 1094 803 1095
spec 4435 4292 4436
spec 4428 54 4437
spec 4419 803 4438
spec 4411 101 4439
mp 1045 4440 1101
+ 51 3486
+ 1110 4442
= 4443 1110
imp 3695 4444
imp 812 4445
+ 51 3502
+ 1119 4447
= 4448 868
imp 3702 4449
imp 812 4450
all 4451
+ 51 3519
+ 1129 4453
= 4454 382
imp 3710 4455
imp 873 4456
all 4457
all 4458
+ 3720 914
= 4460 382
imp 3719 4461
imp 873 4462
all 4463
all 4464
all 4465
spec 930 802 942
spec 4466 3474 4467
spec 4459 1 4468
spec 4452 802 4469
spec 4446 116 4470
mp 812 4471 948
mp 3693 4472 3844
mp 4404 4441 4473
mp 4373 4402 4474
mp 4342 4371 4475
mp 4299 4340 4476
= 101 4296
= 116 0
= 3468 3855
imp 4479 4480
imp 3853 4481
= 1155 11
imp 3854 4483
imp 3859 4484
all 4485
spec 3870 101 3871
spec 4486 3473 4487
spec 4482 4296 4488
mp 3851 4489 3962
+ 770 4303
= 0 4491
= 4491 0
spec 6 101 542
+ 1 4295
+ 1 4303
= 4496 5
= 4303 0
+ 1 4294
+ 1 4302
= 4500 5
= 4302 0
+ 1 4293
+ 1 4301
= 4504 5
= 4301 0
+ 101 1
add0 101
law 4508
+ 101 4292
+ 116 4300
= 4511 117
= 4300 0
+ 1 3474
+ 1 3486
= 4515 5
refl 4514
law 4517
subst 4516 3474 1 4003 4518
= 4300 4007
refl 4292
law 4521
subst 4520 796 1 2763 4522
subst 4513 4514 811 4519 4523
subst 4513 811 1 3277 4524
refl 4510
law 4526
subst 4512 4292 1 4525 4527
+ 0 4300
= 4301 4529
spec 56 101 542
refl 4293
law 4532
subst 4530 771 101 4531 4533
subst 4506 4510 4507 4528 4534
subst 4506 4507 101 4509 4535
refl 4503
law 4537
subst 4505 4293 101 4536 4538
+ 0 4301
= 4302 4540
refl 4294
law 4542
subst 4541 466 1 2785 4543
subst 4502 4503 614 4539 4544
subst 4502 614 101 4494 4545
refl 4499
law 4547
subst 4501 4294 101 4546 4548
+ 0 4302
= 4303 4550
refl 4295
law 4552
subst 4551 770 1 2796 4553
subst 4498 4499 614 4549 4554
subst 4498 614 101 4494 4555
refl 4495
law 4557
subst 4497 4295 101 4556 4558
+ 0 4303
= 4491 4560
refl 4296
law 4562
subst 4561 51 1 2807 4563
subst 4493 4495 614 4559 4564
subst 4493 614 101 4494 4565
subst 4492 4296 101 4566 4563
mp 4478 4490 4567
subst 4291 4297 807 4477 4568
spec 464 101 542
subst 1350 1774 807 4569 4570
mp 1346 4290 4571
subst 786 808 784 1345 4572
refl 760
law 4574
subst 785 760 784 4573 4575
+ 787 780
+ 466 4577
+ 770 4578
+ 51 4579
+ 4580 4296
+ 4579 4295
= 4582 783
+ 796 834
+ 787 4584
+ 466 4585
+ 4586 4303
= 4587 837
+ 51 4586
+ 4589 4306
= 4590 842
imp 4588 4591
imp 812 4592
+ 847 776
+ 846 4594
+ 813 4595
+ 774 4596
+ 797 4597
+ 796 4598
+ 787 4599
+ 4600 4314
= 4601 8
+ 51 4600
+ 4603 4317
= 4604 868
imp 4602 4605
imp 812 4606
all 4607
+ 875 776
+ 874 4609
+ 846 4610
+ 813 4611
+ 798 4612
+ 797 4613
+ 796 4614
+ 4615 4326
= 4616 8
+ 51 4615
+ 4618 4329
= 4619 382
imp 4617 4620
imp 873 4621
all 4622
all 4623
+ 903 776
+ 901 4625
+ 874 4626
+ 846 4627
+ 799 4628
+ 798 4629
+ 797 4630
+ 4631 101
= 4632 8
+ 51 4631
+ 4634 914
= 4635 382
imp 4633 4636
imp 873 4637
all 4638
all 4639
all 4640
spec 930 4579 942
spec 4641 4295 4642
spec 4624 1 4643
spec 4608 783 4644
spec 4593 0 4645
mp 812 4646 948
+ 4578 4294
= 4648 782
+ 4585 4302
= 4650 836
+ 51 4585
+ 4652 4345
= 4653 957
imp 4651 4654
imp 812 4655
+ 4599 4313
= 4657 8
+ 51 4599
+ 4659 4352
= 4660 868
imp 4658 4661
imp 812 4662
all 4663
+ 4614 4325
= 4665 8
+ 51 4614
+ 4667 4360
= 4668 382
imp 4666 4669
imp 873 4670
all 4671
all 4672
+ 4630 101
= 4674 8
+ 51 4630
+ 4676 914
= 4677 382
imp 4675 4678
imp 873 4679
all 4680
all 4681
all 4682
spec 930 4578 942
spec 4683 4294 4684
spec 4673 1 4685
spec 4664 782 4686
spec 4656 8 4687
mp 812 4688 948
+ 4577 4293
= 4690 781
+ 4584 4301
= 4692 835
+ 51 4584
+ 4694 4376
= 4695 1003
imp 4693 4696
imp 812 4697
+ 4598 4312
= 4699 8
+ 51 4598
+ 4701 4383
= 4702 868
imp 4700 4703
imp 812 4704
all 4705
+ 4613 4324
= 4707 8
+ 51 4613
+ 4709 4391
= 4710 382
imp 4708 4711
imp 873 4712
all 4713
all 4714
+ 4629 101
= 4716 8
+ 51 4629
+ 4718 914
= 4719 382
imp 4717 4720
imp 873 4721
all 4722
all 4723
all 4724
spec 930 4577 942
spec 4725 4293 4726
spec 4715 1 4727
spec 4706 781 4728
spec 4698 20 4729
mp 812 4730 948
+ 780 4292
= 4732 780
+ 834 4300
= 4734 834
+ 51 834
+ 4736 4407
= 4737 1051
imp 4735 4738
imp 1045 4739
+ 4597 4311
= 4741 8
+ 51 4597
+ 4743 4414
= 4744 1060
imp 4742 4745
imp 1045 4746
all 4747
+ 4612 4323
= 4749 8
+ 51 4612
+ 4751 4422
= 4752 382
imp 4750 4753
imp 1065 4754
all 4755
all 4756
+ 4628 101
= 4758 8
+ 51 4628
+ 4760 1079
= 4761 382
imp 4759 4762
imp 1065 4763
all 4764
all 4765
all 4766
spec 1094 780 1095
spec 4767 4292 4768
spec 4757 54 4769
spec 4748 780 4770
spec 4740 101 4771
mp 1045 4772 1101
+ 779 3474
= 4774 779
+ 833 3486
= 4776 833
+ 1112 4442
= 4778 1112
imp 4777 4779
imp 1106 4780
+ 4596 3502
= 4782 8
+ 55 4596
+ 4784 4447
= 4785 1060
imp 4783 4786
imp 1106 4787
all 4788
+ 4611 3519
= 4790 8
+ 55 4611
+ 4792 4453
= 4793 382
imp 4791 4794
imp 1125 4795
all 4796
all 4797
+ 4627 101
= 4799 8
+ 55 4627
+ 4801 914
= 4802 382
imp 4800 4803
imp 1125 4804
all 4805
all 4806
all 4807
spec 1154 779 1167
spec 4808 3474 4809
spec 4798 54 4810
spec 4789 779 4811
spec 4781 116 4812
mp 1106 4813 1173
+ 778 2821
= 4815 778
+ 832 2836
= 4817 832
+ 1182 3738
= 4819 1182
imp 4818 4820
imp 1106 4821
+ 4595 2855
= 4823 8
+ 55 4595
+ 4825 3745
= 4826 1060
imp 4824 4827
imp 1106 4828
all 4829
+ 4610 2875
= 4831 8
+ 55 4610
+ 4833 3753
= 4834 382
imp 4832 4835
imp 1125 4836
all 4837
all 4838
+ 4626 101
= 4840 8
+ 55 4626
+ 4842 914
= 4843 382
imp 4841 4844
imp 1125 4845
all 4846
all 4847
all 4848
spec 1154 778 1167
spec 4849 2821 4850
spec 4839 54 4851
spec 4830 778 4852
spec 4822 297 4853
mp 1106 4854 1173
+ 777 2275
= 4856 777
+ 831 2292
= 4858 831
+ 1228 3144
= 4860 1228
imp 4859 4861
imp 1106 4862
+ 4594 2313
= 4864 8
+ 55 4594
+ 4866 3151
= 4867 1060
imp 4865 4868
imp 1106 4869
all 4870
+ 4609 2335
= 4872 8
+ 55 4609
+ 4874 3159
= 4875 382
imp 4873 4876
imp 1125 4877
all 4878
all 4879
+ 4625 101
= 4881 8
+ 55 4625
+ 4883 914
= 4884 382
imp 4882 4885
imp 1125 4886
all 4887
all 4888
all 4889
spec 1154 777 1167
spec 4890 2275 4891
spec 4880 54 4892
spec 4871 777 4893
spec 4863 473 4894
mp 1106 4895 1173
+ 776 1
= 4897 776
+ 1275 2642
= 4899 1275
imp 4898 4900
imp 1270 4901
= 4897 8
= 4899 1280
imp 4903 4904
imp 1270 4905
all 4906
= 4899 382
imp 4903 4908
imp 1285 4909
all 4910
all 4911
+ 776 101
= 4913 8
+ 1275 914
= 4915 382
imp 4914 4916
imp 1285 4917
all 4918
all 4919
all 4920
spec 1308 776 1321
spec 4921 1 4922
spec 4912 523 4923
spec 4907 776 4924
spec 4902 616 4925
mp 1270 4926 1327
spec 3 776 542
mp 4898 4927 4928
mp 4857 4896 4929
mp 4816 4855 4930
mp 4775 4814 4931
mp 4733 4773 4932
mp 4691 4731 4933
mp 4649 4689 4934
mp 4583 4647 4935
= 761 4580
+ 770 4586
= 683 4938
+ 4938 0
= 768 4940
imp 4479 4941
imp 4939 4942
= 714 8
+ 714 297
= 4945 11
imp 3854 4946
imp 4944 4947
all 4948
= 744 8
+ 744 20
= 4951 11
imp 340 4952
imp 4950 4953
all 4954
all 4955
spec 462 761 542
spec 4956 101 4957
spec 4949 4580 4958
spec 4943 4296 4959
= 683 0
+ 54 692
+ 54 682
= 4963 0
+ 3473 795
+ 3472 794
= 4966 4579
+ 3485 821
= 4968 4586
+ 3493 839
= 4970 4589
imp 4969 4971
imp 812 4972
+ 3501 854
= 4974 8
+ 3509 865
= 4976 868
imp 4975 4977
imp 812 4978
all 4979
+ 3518 882
= 4981 8
+ 3526 893
= 4983 382
imp 4982 4984
imp 873 4985
all 4986
all 4987
spec 3550 794 3551
spec 4988 1 4989
spec 4980 4579 4990
spec 4973 0 4991
mp 812 4992 948
+ 3471 793
= 4994 4578
+ 3484 820
= 4996 4585
+ 3561 954
= 4998 4652
imp 4997 4999
imp 812 5000
+ 3500 853
= 5002 8
+ 3569 963
= 5004 868
imp 5003 5005
imp 812 5006
all 5007
+ 3517 881
= 5009 8
+ 3578 972
= 5011 382
imp 5010 5012
imp 873 5013
all 5014
all 5015
spec 3595 793 3596
spec 5016 1 5017
spec 5008 4578 5018
spec 5001 8 5019
mp 812 5020 948
+ 3470 792
= 5022 4577
+ 3483 819
= 5024 4584
+ 3606 1000
= 5026 4694
imp 5025 5027
imp 812 5028
+ 3499 852
= 5030 8
+ 3614 1009
= 5032 868
imp 5031 5033
imp 812 5034
all 5035
+ 3516 880
= 5037 8
+ 3623 1018
= 5039 382
imp 5038 5040
imp 873 5041
all 5042
all 5043
spec 3640 792 3641
spec 5044 1 5045
spec 5036 4577 5046
spec 5029 20 5047
mp 812 5048 948
+ 803 791
= 5050 780
+ 826 818
= 5052 834
+ 3651 1048
= 5054 4736
imp 5053 5055
imp 812 5056
+ 859 851
= 5058 8
+ 3659 1057
= 5060 868
imp 5059 5061
imp 812 5062
all 5063
+ 887 879
= 5065 8
+ 3668 1068
= 5067 382
imp 5066 5068
imp 873 5069
all 5070
all 5071
spec 3685 791 3686
spec 5072 1 5073
spec 5064 780 5074
spec 5057 101 5075
mp 812 5076 948
+ 802 790
= 5078 779
+ 825 817
= 5080 833
+ 1110 1109
= 5082 1112
imp 5081 5083
imp 1045 5084
+ 858 850
= 5086 8
+ 1119 1118
= 5088 1060
imp 5087 5089
imp 1045 5090
all 5091
+ 886 878
= 5093 8
+ 1129 1128
= 5095 382
imp 5094 5096
imp 1065 5097
all 5098
all 5099
spec 3727 790 3728
spec 5100 54 5101
spec 5092 779 5102
spec 5085 116 5103
mp 1045 5104 1101
+ 801 789
= 5106 778
+ 824 816
= 5108 832
+ 1180 1179
= 5110 1182
imp 5109 5111
imp 1045 5112
+ 857 849
= 5114 8
+ 1189 1188
= 5116 1060
imp 5115 5117
imp 1045 5118
all 5119
+ 885 877
= 5121 8
+ 1198 1197
= 5123 382
imp 5122 5124
imp 1065 5125
all 5126
all 5127
+ 3762 1079
= 5129 382
imp 3761 5130
imp 1065 5131
all 5132
all 5133
all 5134
spec 1094 801 1095
spec 5135 789 5136
spec 5128 54 5137
spec 5120 778 5138
spec 5113 297 5139
mp 1045 5140 1101
+ 800 788
= 5142 777
+ 823 815
= 5144 831
+ 1226 1225
= 5146 1228
imp 5145 5147
imp 1045 5148
+ 856 848
= 5150 8
+ 1235 1234
= 5152 1060
imp 5151 5153
imp 1045 5154
all 5155
+ 884 876
= 5157 8
+ 1244 1243
= 5159 382
imp 5158 5160
imp 1065 5161
all 5162
all 5163
+ 3801 1079
= 5165 382
imp 3800 5166
imp 1065 5167
all 5168
all 5169
all 5170
spec 1094 800 1095
spec 5171 788 5172
spec 5164 54 5173
spec 5156 777 5174
spec 5149 473 5175
mp 1045 5176 1101
+ 54 523
= 5178 776
+ 1 523
= 5180 523
+ 1273 1272
= 5182 1275
imp 5179 5183
imp 5181 5184
= 5178 8
= 5182 1280
imp 5186 5187
imp 5181 5188
all 5189
= 5180 20
= 5182 382
imp 5186 5192
imp 5191 5193
all 5194
all 5195
+ 1271 101
+ 1273 5197
= 5198 382
imp 1775 5199
imp 5191 5200
all 5201
all 5202
all 5203
+ 922 5197
= 5205 382
imp 477 5206
imp 5191 5207
all 5208
all 5209
all 5210
all 5211
spec 940 523 941
spec 5212 54 5213
spec 5204 523 5214
spec 5196 523 5215
spec 5190 776 5216
spec 5185 616 5217
spec 6 523 542
mp 5181 5218 5219
= 5178 0
+ 0 54
= 196 5222
spec 18 54 542
spec 5223 523 5224
subst 5221 1267 776 1337 5225
mp 5179 5220 5226
mp 5143 5177 5227
mp 5107 5141 5228
mp 5079 5105 5229
mp 5051 5077 5230
mp 5023 5049 5231
mp 4995 5021 5232
mp 4967 4993 5233
= 692 795
= 682 0
= 4963 3855
imp 5236 5237
imp 3853 5238
= 713 0
+ 54 713
= 5241 11
imp 5240 5242
imp 3859 5243
all 5244
spec 3870 692 3871
spec 5245 3473 5246
spec 5239 795 5247
mp 3851 5248 3962
+ 796 790
+ 787 5250
+ 466 5251
+ 770 5252
+ 51 5253
+ 5254 3479
+ 5253 3478
= 5256 794
+ 797 817
+ 796 5258
+ 787 5259
+ 466 5260
+ 5261 3490
= 5262 821
+ 51 5261
+ 5264 3494
= 5265 839
imp 5263 5266
imp 812 5267
+ 798 850
+ 797 5269
+ 796 5270
+ 787 5271
+ 5272 3506
= 5273 8
+ 51 5272
+ 5275 3510
= 5276 868
imp 5274 5277
imp 812 5278
all 5279
+ 799 878
+ 798 5281
+ 797 5282
+ 796 5283
+ 5284 3523
= 5285 8
+ 51 5284
+ 5287 3527
= 5288 382
imp 5286 5289
imp 873 5290
all 5291
all 5292
+ 822 906
+ 799 5294
+ 798 5295
+ 797 5296
+ 5297 101
= 5298 8
+ 51 5297
+ 5300 914
= 5301 382
imp 5299 5302
imp 873 5303
all 5304
all 5305
all 5306
spec 930 5253 942
spec 5307 3478 5308
spec 5293 1 5309
spec 5280 794 5310
spec 5268 0 5311
mp 812 5312 948
+ 5252 3477
= 5314 793
+ 5260 3489
= 5316 820
+ 51 5260
+ 5318 3562
= 5319 954
imp 5317 5320
imp 812 5321
+ 5271 3505
= 5323 8
+ 51 5271
+ 5325 3570
= 5326 868
imp 5324 5327
imp 812 5328
all 5329
+ 5283 3522
= 5331 8
+ 51 5283
+ 5333 3579
= 5334 382
imp 5332 5335
imp 873 5336
all 5337
all 5338
+ 5296 101
= 5340 8
+ 51 5296
+ 5342 914
= 5343 382
imp 5341 5344
imp 873 5345
all 5346
all 5347
all 5348
spec 930 5252 942
spec 5349 3477 5350
spec 5339 1 5351
spec 5330 793 5352
spec 5322 8 5353
mp 812 5354 948
+ 5251 3476
= 5356 792
+ 5259 3488
= 5358 819
+ 51 5259
+ 5360 3607
= 5361 1000
imp 5359 5362
imp 812 5363
+ 5270 3504
= 5365 8
+ 51 5270
+ 5367 3615
= 5368 868
imp 5366 5369
imp 812 5370
all 5371
+ 5282 3521
= 5373 8
+ 51 5282
+ 5375 3624
= 5376 382
imp 5374 5377
imp 873 5378
all 5379
all 5380
+ 5295 101
= 5382 8
+ 51 5295
+ 5384 914
= 5385 382
imp 5383 5386
imp 873 5387
all 5388
all 5389
all 5390
spec 930 5251 942
spec 5391 3476 5392
spec 5381 1 5393
spec 5372 792 5394
spec 5364 20 5395
mp 812 5396 948
+ 5250 3475
= 5398 791
+ 5258 3487
= 5400 818
+ 51 5258
+ 5402 3652
= 5403 1048
imp 5401 5404
imp 812 5405
+ 5269 3503
= 5407 8
+ 51 5269
+ 5409 3660
= 5410 868
imp 5408 5411
imp 812 5412
all 5413
+ 5281 3520
= 5415 8
+ 51 5281
+ 5417 3669
= 5418 382
imp 5416 5419
imp 873 5420
all 5421
all 5422
+ 5294 101
= 5424 8
+ 51 5294
+ 5426 914
= 5427 382
imp 5425 5428
imp 873 5429
all 5430
all 5431
all 5432
spec 930 5250 942
spec 5433 3475 5434
spec 5423 1 5435
spec 5414 791 5436
spec 5406 101 5437
mp 812 5438 948
+ 790 3474
= 5440 790
+ 817 3486
= 5442 817
+ 51 817
+ 5444 3696
= 5445 1109
imp 5443 5446
imp 1045 5447
+ 850 3502
= 5449 8
+ 51 850
+ 5451 3703
= 5452 1060
imp 5450 5453
imp 1045 5454
all 5455
+ 878 3519
= 5457 8
+ 51 878
+ 5459 3711
= 5460 382
imp 5458 5461
imp 1065 5462
all 5463
all 5464
+ 51 906
+ 5466 1079
= 5467 382
imp 1137 5468
imp 1065 5469
all 5470
all 5471
all 5472
spec 1094 790 1095
spec 5473 3474 5474
spec 5465 54 5475
spec 5456 790 5476
spec 5448 116 5477
mp 1045 5478 1101
+ 789 2821
= 5480 789
+ 816 2836
= 5482 816
+ 1179 3738
= 5484 1179
imp 5483 5485
imp 1106 5486
+ 849 2855
= 5488 8
+ 1188 3745
= 5490 1060
imp 5489 5491
imp 1106 5492
all 5493
+ 877 2875
= 5495 8
+ 1197 3753
= 5497 382
imp 5496 5498
imp 1125 5499
all 5500
all 5501
spec 1214 2821 1215
spec 5502 54 5503
spec 5494 789 5504
spec 5487 297 5505
mp 1106 5506 1173
+ 788 2275
= 5508 788
+ 815 2292
= 5510 815
+ 1225 3144
= 5512 1225
imp 5511 5513
imp 1106 5514
+ 848 2313
= 5516 8
+ 1234 3151
= 5518 1060
imp 5517 5519
imp 1106 5520
all 5521
+ 876 2335
= 5523 8
+ 1243 3159
= 5525 382
imp 5524 5526
imp 1125 5527
all 5528
all 5529
spec 1260 2275 1261
spec 5530 54 5531
spec 5522 788 5532
spec 5515 473 5533
mp 1106 5534 1173
+ 1272 2642
= 5536 1272
imp 1270 5537
imp 1270 5538
= 1269 8
= 5536 1280
imp 5540 5541
imp 1270 5542
all 5543
= 5536 382
imp 5540 5545
imp 1285 5546
all 5547
all 5548
spec 1299 1 1322
spec 5549 523 5550
spec 5544 523 5551
spec 5539 616 5552
mp 1270 5553 1327
mp 1270 5554 1327
mp 5509 5535 5555
mp 5481 5507 5556
mp 5441 5479 5557
mp 5399 5439 5558
mp 5357 5397 5559
mp 5315 5355 5560
mp 5257 5313 5561
= 628 3479
= 691 5254
+ 770 5261
= 681 5565
+ 5565 0
= 682 5567
imp 657 5568
imp 5566 5569
= 712 8
= 647 0
= 713 11
imp 5572 5573
imp 5571 5574
all 5575
= 741 8
+ 741 20
= 5578 11
imp 340 5579
imp 5577 5580
all 5581
all 5582
spec 462 691 542
spec 5583 628 5584
spec 5576 5254 5585
spec 5570 3479 5586
= 681 0
+ 797 789
+ 796 5589
+ 787 5590
+ 466 5591
+ 770 5592
+ 51 5593
+ 5594 2827
+ 5593 2826
= 5596 5253
+ 798 816
+ 797 5598
+ 796 5599
+ 787 5600
+ 466 5601
+ 5602 2841
= 5603 5261
+ 51 5602
+ 5605 2845
= 5606 5264
imp 5604 5607
imp 812 5608
+ 799 849
+ 798 5610
+ 797 5611
+ 796 5612
+ 787 5613
+ 5614 2860
= 5615 8
+ 51 5614
+ 5617 2864
= 5618 868
imp 5616 5619
imp 812 5620
all 5621
+ 822 877
+ 799 5623
+ 798 5624
+ 797 5625
+ 796 5626
+ 5627 2880
= 5628 8
+ 51 5627
+ 5630 2884
= 5631 382
imp 5629 5632
imp 873 5633
all 5634
all 5635
+ 855 905
+ 822 5637
+ 799 5638
+ 798 5639
+ 797 5640
+ 5641 101
= 5642 8
+ 51 5641
+ 5644 914
= 5645 382
imp 5643 5646
imp 873 5647
all 5648
all 5649
all 5650
spec 930 5593 942
spec 5651 2826 5652
spec 5636 1 5653
spec 5622 5253 5654
spec 5609 0 5655
mp 812 5656 948
+ 5592 2825
= 5658 5252
+ 5601 2840
= 5660 5260
+ 51 5601
+ 5662 2920
= 5663 5318
imp 5661 5664
imp 812 5665
+ 5613 2859
= 5667 8
+ 51 5613
+ 5669 2928
= 5670 868
imp 5668 5671
imp 812 5672
all 5673
+ 5626 2879
= 5675 8
+ 51 5626
+ 5677 2937
= 5678 382
imp 5676 5679
imp 873 5680
all 5681
all 5682
+ 5640 101
= 5684 8
+ 51 5640
+ 5686 914
= 5687 382
imp 5685 5688
imp 873 5689
all 5690
all 5691
all 5692
spec 930 5592 942
spec 5693 2825 5694
spec 5683 1 5695
spec 5674 5252 5696
spec 5666 8 5697
mp 812 5698 948
+ 5591 2824
= 5700 5251
+ 5600 2839
= 5702 5259
+ 51 5600
+ 5704 2965
= 5705 5360
imp 5703 5706
imp 812 5707
+ 5612 2858
= 5709 8
+ 51 5612
+ 5711 2973
= 5712 868
imp 5710 5713
imp 812 5714
all 5715
+ 5625 2878
= 5717 8
+ 51 5625
+ 5719 2982
= 5720 382
imp 5718 5721
imp 873 5722
all 5723
all 5724
+ 5639 101
= 5726 8
+ 51 5639
+ 5728 914
= 5729 382
imp 5727 5730
imp 873 5731
all 5732
all 5733
all 5734
spec 930 5591 942
spec 5735 2824 5736
spec 5725 1 5737
spec 5716 5251 5738
spec 5708 20 5739
mp 812 5740 948
+ 5590 2823
= 5742 5250
+ 5599 2838
= 5744 5258
+ 51 5599
+ 5746 3010
= 5747 5402
imp 5745 5748
imp 812 5749
+ 5611 2857
= 5751 8
+ 51 5611
+ 5753 3018
= 5754 868
imp 5752 5755
imp 812 5756
all 5757
+ 5624 2877
= 5759 8
+ 51 5624
+ 5761 3027
= 5762 382
imp 5760 5763
imp 873 5764
all 5765
all 5766
+ 5638 101
= 5768 8
+ 51 5638
+ 5770 914
= 5771 382
imp 5769 5772
imp 873 5773
all 5774
all 5775
all 5776
spec 930 5590 942
spec 5777 2823 5778
spec 5767 1 5779
spec 5758 5250 5780
spec 5750 101 5781
mp 812 5782 948
+ 5589 2822
= 5784 790
+ 5598 2837
= 5786 817
+ 51 5598
+ 5788 3055
= 5789 5444
imp 5787 5790
imp 812 5791
+ 5610 2856
= 5793 8
+ 51 5610
+ 5795 3063
= 5796 868
imp 5794 5797
imp 812 5798
all 5799
+ 5623 2876
= 5801 8
+ 51 5623
+ 5803 3072
= 5804 382
imp 5802 5805
imp 873 5806
all 5807
all 5808
+ 5637 101
= 5810 8
+ 51 5637
+ 5812 914
= 5813 382
imp 5811 5814
imp 873 5815
all 5816
all 5817
all 5818
spec 930 5589 942
spec 5819 2822 5820
spec 5809 1 5821
spec 5800 790 5822
spec 5792 116 5823
mp 812 5824 948
+ 51 816
+ 5826 3100
= 5827 1179
imp 5483 5828
imp 1045 5829
+ 51 849
+ 5831 3108
= 5832 1060
imp 5489 5833
imp 1045 5834
all 5835
+ 51 877
+ 5837 3117
= 5838 382
imp 5496 5839
imp 1065 5840
all 5841
all 5842
+ 51 905
+ 5844 1079
= 5845 382
imp 1206 5846
imp 1065 5847
all 5848
all 5849
all 5850
spec 1094 789 1095
spec 5851 2821 5852
spec 5843 54 5853
spec 5836 789 5854
spec 5830 297 5855
mp 1045 5856 1101
mp 5481 5857 5556
mp 5785 5825 5858
mp 5743 5783 5859
mp 5701 5741 5860
mp 5659 5699 5861
mp 5597 5657 5862
= 690 5594
+ 770 5602
= 680 5865
+ 5865 0
= 681 5867
imp 3220 5868
imp 5866 5869
= 711 8
= 712 11
imp 3226 5872
imp 5871 5873
all 5874
= 740 8
+ 740 20
= 5877 11
imp 340 5878
imp 5876 5879
all 5880
all 5881
spec 462 690 542
spec 5882 297 5883
spec 5875 5594 5884
spec 5870 2827 5885
= 680 0
+ 797 1379
+ 796 5888
+ 787 5889
+ 466 5890
+ 770 5891
+ 51 5892
+ 5893 1392
+ 5892 1391
= 5895 5593
+ 798 1397
+ 797 5897
+ 796 5898
+ 787 5899
+ 466 5900
+ 5901 1408
= 5902 5602
+ 51 5901
+ 5904 1412
= 5905 5605
imp 5903 5906
imp 812 5907
+ 799 1418
+ 798 5909
+ 797 5910
+ 796 5911
+ 787 5912
+ 5913 1429
= 5914 8
+ 51 5913
+ 5916 1433
= 5917 868
imp 5915 5918
imp 812 5919
all 5920
+ 822 1440
+ 799 5922
+ 798 5923
+ 797 5924
+ 796 5925
+ 5926 1451
= 5927 8
+ 51 5926
+ 5929 1455
= 5930 382
imp 5928 5931
imp 873 5932
all 5933
all 5934
+ 855 1464
+ 822 5936
+ 799 5937
+ 798 5938
+ 797 5939
+ 5940 101
= 5941 8
+ 51 5940
+ 5943 914
= 5944 382
imp 5942 5945
imp 873 5946
all 5947
all 5948
all 5949
spec 930 5892 942
spec 5950 1391 5951
spec 5935 1 5952
spec 5921 5593 5953
spec 5908 0 5954
mp 812 5955 948
+ 5891 1390
= 5957 5592
+ 5900 1407
= 5959 5601
+ 51 5900
+ 5961 1491
= 5962 5662
imp 5960 5963
imp 812 5964
+ 5912 1428
= 5966 8
+ 51 5912
+ 5968 1499
= 5969 868
imp 5967 5970
imp 812 5971
all 5972
+ 5925 1450
= 5974 8
+ 51 5925
+ 5976 1508
= 5977 382
imp 5975 5978
imp 873 5979
all 5980
all 5981
+ 5939 101
= 5983 8
+ 51 5939
+ 5985 914
= 5986 382
imp 5984 5987
imp 873 5988
all 5989
all 5990
all 5991
spec 930 5891 942
spec 5992 1390 5993
spec 5982 1 5994
spec 5973 5592 5995
spec 5965 8 5996
mp 812 5997 948
+ 5890 1389
= 5999 5591
+ 5899 1406
= 6001 5600
+ 51 5899
+ 6003 1536
= 6004 5704
imp 6002 6005
imp 812 6006
+ 5911 1427
= 6008 8
+ 51 5911
+ 6010 1544
= 6011 868
imp 6009 6012
imp 812 6013
all 6014
+ 5924 1449
= 6016 8
+ 51 5924
+ 6018 1553
= 6019 382
imp 6017 6020
imp 873 6021
all 6022
all 6023
+ 5938 101
= 6025 8
+ 51 5938
+ 6027 914
= 6028 382
imp 6026 6029
imp 873 6030
all 6031
all 6032
all 6033
spec 930 5890 942
spec 6034 1389 6035
spec 6024 1 6036
spec 6015 5591 6037
spec 6007 20 6038
mp 812 6039 948
+ 5889 1388
= 6041 5590
+ 5898 1405
= 6043 5599
+ 51 5898
+ 6045 1581
= 6046 5746
imp 6044 6047
imp 812 6048
+ 5910 1426
= 6050 8
+ 51 5910
+ 6052 1589
= 6053 868
imp 6051 6054
imp 812 6055
all 6056
+ 5923 1448
= 6058 8
+ 51 5923
+ 6060 1598
= 6061 382
imp 6059 6062
imp 873 6063
all 6064
all 6065
+ 5937 101
= 6067 8
+ 51 5937
+ 6069 914
= 6070 382
imp 6068 6071
imp 873 6072
all 6073
all 6074
all 6075
spec 930 5889 942
spec 6076 1388 6077
spec 6066 1 6078
spec 6057 5590 6079
spec 6049 101 6080
mp 812 6081 948
+ 5888 1387
= 6083 5589
+ 5897 1404
= 6085 5598
+ 51 5897
+ 6087 1626
= 6088 5788
imp 6086 6089
imp 812 6090
+ 5909 1425
= 6092 8
+ 51 5909
+ 6094 1634
= 6095 868
imp 6093 6096
imp 812 6097
all 6098
+ 5922 1447
= 6100 8
+ 51 5922
+ 6102 1643
= 6103 382
imp 6101 6104
imp 873 6105
all 6106
all 6107
+ 5936 101
= 6109 8
+ 51 5936
+ 6111 914
= 6112 382
imp 6110 6113
imp 873 6114
all 6115
all 6116
all 6117
spec 930 5888 942
spec 6118 1387 6119
spec 6108 1 6120
spec 6099 5589 6121
spec 6091 116 6122
mp 812 6123 948
+ 51 1397
+ 6125 1671
= 6126 5826
imp 1669 6127
imp 812 6128
+ 51 1418
+ 6130 1679
= 6131 868
imp 1677 6132
imp 812 6133
all 6134
+ 51 1440
+ 6136 1688
= 6137 382
imp 1686 6138
imp 873 6139
all 6140
all 6141
+ 51 1464
+ 6143 914
= 6144 382
imp 1696 6145
imp 873 6146
all 6147
all 6148
all 6149
spec 930 1379 942
spec 6150 1386 6151
spec 6142 1 6152
spec 6135 789 6153
spec 6129 297 6154
mp 812 6155 948
mp 1667 6156 1808
mp 6084 6124 6157
mp 6042 6082 6158
mp 6000 6040 6159
mp 5958 5998 6160
mp 5896 5956 6161
= 689 5893
+ 770 5901
= 679 6164
+ 6164 0
= 680 6166
imp 1819 6167
imp 6165 6168
= 710 8
= 711 11
imp 1825 6171
imp 6170 6172
all 6173
= 739 8
+ 739 20
= 6176 11
imp 340 6177
imp 6175 6178
all 6179
all 6180
spec 462 689 542
spec 6181 617 6182
spec 6174 5893 6183
spec 6169 1392 6184
= 679 0
+ 2820 1392
+ 2819 1391
= 6188 5892
+ 2835 1408
= 6190 5901
+ 2844 1412
= 6192 5904
imp 6191 6193
imp 812 6194
+ 2854 1429
= 6196 8
+ 2863 1433
= 6198 868
imp 6197 6199
imp 812 6200
all 6201
+ 2874 1451
= 6203 8
+ 2883 1455
= 6205 382
imp 6204 6206
imp 873 6207
all 6208
all 6209
spec 2908 1391 2909
spec 6210 1 6211
spec 6202 5892 6212
spec 6195 0 6213
mp 812 6214 948
+ 2818 1390
= 6216 5891
+ 2834 1407
= 6218 5900
+ 2919 1491
= 6220 5961
imp 6219 6221
imp 812 6222
+ 2853 1428
= 6224 8
+ 2927 1499
= 6226 868
imp 6225 6227
imp 812 6228
all 6229
+ 2873 1450
= 6231 8
+ 2936 1508
= 6233 382
imp 6232 6234
imp 873 6235
all 6236
all 6237
spec 2953 1390 2954
spec 6238 1 6239
spec 6230 5891 6240
spec 6223 8 6241
mp 812 6242 948
+ 2817 1389
= 6244 5890
+ 2833 1406
= 6246 5899
+ 2964 1536
= 6248 6003
imp 6247 6249
imp 812 6250
+ 2852 1427
= 6252 8
+ 2972 1544
= 6254 868
imp 6253 6255
imp 812 6256
all 6257
+ 2872 1449
= 6259 8
+ 2981 1553
= 6261 382
imp 6260 6262
imp 873 6263
all 6264
all 6265
spec 2998 1389 2999
spec 6266 1 6267
spec 6258 5890 6268
spec 6251 20 6269
mp 812 6270 948
+ 2816 1388
= 6272 5889
+ 2832 1405
= 6274 5898
+ 3009 1581
= 6276 6045
imp 6275 6277
imp 812 6278
+ 2851 1426
= 6280 8
+ 3017 1589
= 6282 868
imp 6281 6283
imp 812 6284
all 6285
+ 2871 1448
= 6287 8
+ 3026 1598
= 6289 382
imp 6288 6290
imp 873 6291
all 6292
all 6293
spec 3043 1388 3044
spec 6294 1 6295
spec 6286 5889 6296
spec 6279 101 6297
mp 812 6298 948
+ 2815 1387
= 6300 5888
+ 2831 1404
= 6302 5897
+ 3054 1626
= 6304 6087
imp 6303 6305
imp 812 6306
+ 2850 1425
= 6308 8
+ 3062 1634
= 6310 868
imp 6309 6311
imp 812 6312
all 6313
+ 2870 1447
= 6315 8
+ 3071 1643
= 6317 382
imp 6316 6318
imp 873 6319
all 6320
all 6321
spec 3088 1387 3089
spec 6322 1 6323
spec 6314 5888 6324
spec 6307 116 6325
mp 812 6326 948
+ 2276 1386
= 6328 1379
+ 2293 1403
= 6330 1397
+ 3099 1671
= 6332 6125
imp 6331 6333
imp 812 6334
+ 2314 1424
= 6336 8
+ 3107 1679
= 6338 868
imp 6337 6339
imp 812 6340
all 6341
+ 2336 1446
= 6343 8
+ 3116 1688
= 6345 382
imp 6344 6346
imp 873 6347
all 6348
all 6349
+ 3126 914
= 6351 382
imp 3125 6352
imp 873 6353
all 6354
all 6355
all 6356
spec 930 2276 942
spec 6357 1386 6358
spec 6350 1 6359
spec 6342 1379 6360
spec 6335 297 6361
mp 812 6362 948
+ 2275 1378
= 6364 1378
+ 2292 1396
= 6366 1396
+ 2604 1716
= 6368 1715
imp 6367 6369
imp 1106 6370
+ 2313 1417
= 6372 8
+ 2612 1724
= 6374 1060
imp 6373 6375
imp 1106 6376
all 6377
+ 2335 1439
= 6379 8
+ 2621 1733
= 6381 382
imp 6380 6382
imp 1125 6383
all 6384
all 6385
spec 3175 1378 3176
spec 6386 54 6387
spec 6378 1378 6388
spec 6371 473 6389
mp 1106 6390 1173
+ 2642 1758
= 6392 1758
imp 1045 6393
imp 1045 6394
= 6392 1060
imp 2210 6396
imp 1045 6397
all 6398
= 6392 382
imp 2210 6400
imp 1065 6401
all 6402
all 6403
+ 2642 1079
= 6405 382
imp 2220 6406
imp 1065 6407
all 6408
all 6409
all 6410
spec 1094 1 1095
spec 6411 54 6412
spec 6404 54 6413
spec 6399 54 6414
spec 6395 616 6415
mp 1045 6416 1101
mp 1045 6417 1101
mp 6365 6391 6418
mp 6329 6363 6419
mp 6301 6327 6420
mp 6273 6299 6421
mp 6245 6271 6422
mp 6217 6243 6423
mp 6189 6215 6424
= 679 3221
imp 1819 6426
imp 3219 6427
= 710 11
imp 1825 6429
imp 3225 6430
all 6431
spec 3236 617 3237
spec 6432 2820 6433
spec 6428 1392 6434
mp 3217 6435 3355
mp 1815 6436 4287
subst 6186 6187 5893 6425 6437
mp 6163 6185 6438
mp 1815 6439 4287
subst 5887 5894 5594 6162 6440
mp 5864 5886 6441
mp 3216 6442 3462
subst 5588 5595 5254 5863 6443
mp 5564 5587 6444
+ 787 4292
+ 466 6446
+ 770 6447
+ 51 6448
+ 6449 3479
+ 6448 3478
= 6451 3478
+ 796 4300
+ 787 6453
+ 466 6454
+ 6455 3490
= 6456 3490
+ 51 6455
+ 6458 3494
= 6459 3494
imp 6457 6460
imp 812 6461
+ 797 4311
+ 796 6463
+ 787 6464
+ 6465 3506
= 6466 8
+ 51 6465
+ 6468 3510
= 6469 868
imp 6467 6470
imp 812 6471
all 6472
+ 798 4323
+ 797 6474
+ 796 6475
+ 6476 3523
= 6477 8
+ 51 6476
+ 6479 3527
= 6480 382
imp 6478 6481
imp 873 6482
all 6483
all 6484
+ 883 2892
+ 855 6486
+ 822 6487
+ 799 6488
+ 798 6489
+ 797 6490
+ 6491 101
= 6492 8
+ 51 6491
+ 6494 914
= 6495 382
imp 6493 6496
imp 873 6497
all 6498
all 6499
all 6500
spec 930 6448 942
spec 6501 3478 6502
spec 6485 1 6503
spec 6473 3478 6504
spec 6462 0 6505
mp 812 6506 948
+ 6447 3477
= 6508 3477
+ 6454 3489
= 6510 3489
+ 51 6454
+ 6512 3562
= 6513 3562
imp 6511 6514
imp 812 6515
+ 6464 3505
= 6517 8
+ 51 6464
+ 6519 3570
= 6520 868
imp 6518 6521
imp 812 6522
all 6523
+ 6475 3522
= 6525 8
+ 51 6475
+ 6527 3579
= 6528 382
imp 6526 6529
imp 873 6530
all 6531
all 6532
+ 6490 101
= 6534 8
+ 51 6490
+ 6536 914
= 6537 382
imp 6535 6538
imp 873 6539
all 6540
all 6541
all 6542
spec 930 6447 942
spec 6543 3477 6544
spec 6533 1 6545
spec 6524 3477 6546
spec 6516 8 6547
mp 812 6548 948
+ 6446 3476
= 6550 3476
+ 6453 3488
= 6552 3488
+ 51 6453
+ 6554 3607
= 6555 3607
imp 6553 6556
imp 812 6557
+ 6463 3504
= 6559 8
+ 51 6463
+ 6561 3615
= 6562 868
imp 6560 6563
imp 812 6564
all 6565
+ 6474 3521
= 6567 8
+ 51 6474
+ 6569 3624
= 6570 382
imp 6568 6571
imp 873 6572
all 6573
all 6574
+ 6489 101
= 6576 8
+ 51 6489
+ 6578 914
= 6579 382
imp 6577 6580
imp 873 6581
all 6582
all 6583
all 6584
spec 930 6446 942
spec 6585 3476 6586
spec 6575 1 6587
spec 6566 3476 6588
spec 6558 20 6589
mp 812 6590 948
+ 4292 3475
= 6592 3475
+ 4300 3487
= 6594 3487
+ 51 4300
+ 6596 3652
= 6597 3652
imp 6595 6598
imp 812 6599
+ 4311 3503
= 6601 8
+ 51 4311
+ 6603 3660
= 6604 868
imp 6602 6605
imp 812 6606
all 6607
+ 4323 3520
= 6609 8
+ 51 4323
+ 6611 3669
= 6612 382
imp 6610 6613
imp 873 6614
all 6615
all 6616
+ 6488 101
= 6618 8
+ 51 6488
+ 6620 914
= 6621 382
imp 6619 6622
imp 873 6623
all 6624
all 6625
all 6626
spec 930 4292 942
spec 6627 3475 6628
spec 6617 1 6629
spec 6608 3475 6630
spec 6600 101 6631
mp 812 6632 948
+ 3474 3474
= 6634 3474
+ 3486 3486
= 6636 3486
+ 4442 3696
= 6638 3696
imp 6637 6639
imp 1045 6640
+ 3502 3502
= 6642 8
+ 4447 3703
= 6644 1060
imp 6643 6645
imp 1045 6646
all 6647
+ 3519 3519
= 6649 8
+ 4453 3711
= 6651 382
imp 6650 6652
imp 1065 6653
all 6654
all 6655
+ 6487 101
= 6657 8
+ 51 6487
+ 6659 1079
= 6660 382
imp 6658 6661
imp 1065 6662
all 6663
all 6664
all 6665
spec 1094 3474 1095
spec 6666 3474 6667
spec 6656 54 6668
spec 6648 3474 6669
spec 6641 116 6670
mp 1045 6671 1101
+ 2821 2821
= 6673 2821
+ 2836 2836
= 6675 2836
+ 3738 3738
= 6677 3738
imp 6676 6678
imp 812 6679
+ 2855 2855
= 6681 8
+ 3745 3745
= 6683 868
imp 6682 6684
imp 812 6685
all 6686
+ 2875 2875
= 6688 8
+ 3753 3753
= 6690 382
imp 6689 6691
imp 873 6692
all 6693
all 6694
+ 6486 101
= 6696 8
+ 51 6486
+ 6698 914
= 6699 382
imp 6697 6700
imp 873 6701
all 6702
all 6703
all 6704
spec 930 2821 942
spec 6705 2821 6706
spec 6695 1 6707
spec 6687 2821 6708
spec 6680 297 6709
mp 812 6710 948
+ 3144 3144
= 6712 3144
imp 3143 6713
imp 812 6714
+ 3151 3151
= 6716 868
imp 3150 6717
imp 812 6718
all 6719
+ 3159 3159
= 6721 382
imp 3158 6722
imp 873 6723
all 6724
all 6725
+ 51 2892
+ 6727 914
= 6728 382
imp 3167 6729
imp 873 6730
all 6731
all 6732
all 6733
spec 930 2275 942
spec 6734 2275 6735
spec 6726 1 6736
spec 6720 2275 6737
spec 6715 473 6738
mp 812 6739 948
mp 3141 6740 3208
mp 6674 6711 6741
mp 6635 6672 6742
mp 6593 6633 6743
mp 6551 6591 6744
mp 6509 6549 6745
mp 6452 6507 6746
= 1 6449
+ 770 6455
= 1 6749
+ 6749 0
= 637 6751
imp 3854 6752
imp 6750 6753
= 1 8
= 647 11
imp 3220 6756
imp 6755 6757
all 6758
= 606 11
imp 340 6760
imp 6755 6761
all 6762
all 6763
spec 462 1 542
spec 6764 116 6765
spec 6759 6449 6766
spec 6754 3479 6767
= 1 6448
= 1 0
= 1 3877
imp 6770 6771
spec 470 1 3880
spec 6772 6448 6773
= 1 6447
= 1 467
imp 6770 6776
spec 3889 1 3890
spec 6777 6447 6778
= 1 6446
= 1 3886
imp 6770 6781
spec 3899 1 3900
spec 6782 6446 6783
= 1 4292
= 1 3896
imp 6770 6786
spec 3909 1 3910
spec 6787 4292 6788
= 1 3474
= 1 3906
imp 6770 6791
spec 3919 1 3920
spec 6792 3474 6793
= 1 2821
= 1 3916
imp 6770 6796
spec 3929 1 3930
spec 6797 2821 6798
= 1 2275
= 1 3926
imp 6770 6801
spec 3939 1 3940
spec 6802 2275 6803
= 1 1
= 1 3936
imp 6770 6806
spec 3949 1 3950
spec 6807 1 6808
refl 1
law 6810
mp 6805 6809 6811
mp 6800 6804 6812
mp 6795 6799 6813
mp 6790 6794 6814
mp 6785 6789 6815
mp 6780 6784 6816
mp 6775 6779 6817
mp 6769 6774 6818
mp 6748 6768 6819
mp 3850 6820 4055
subst 657 6450 3479 6747 6821
mp 5563 6445 6822
subst 5236 5255 795 5562 6823
mp 5235 5249 6824
subst 4964 4965 4580 5234 6825
spec 464 692 542
subst 4961 4962 4580 6826 6827
mp 4937 4960 6828
mp 4478 6829 4567
subst 769 4581 784 4936 6830
subst 769 784 760 4576 6831
mp 766 767 6832
intro 6833
mp 707 764 6834
+ 697 0
= 6836 681
imp 6837 83
all 6838
imp 6839 83
+ 720 0
= 6841 712
imp 6842 83
all 6843
imp 6844 83
+ 712 8
= 726 6846
imp 6847 83
all 6848
imp 6849 83
imp 670 6850
imp 6845 6851
+ 1365 0
= 6853 741
imp 6854 83
all 6855
imp 6856 83
+ 1367 0
+ 741 8
= 6858 6859
imp 6860 83
all 6861
imp 6862 83
imp 97 6863
imp 6857 6864
all 6865
+ 737 708
+ 902 6867
s 630
+ 6868 6869
+ 902 54
+ 6870 6871
+ 6872 0
= 6873 101
imp 6874 83
all 6875
imp 6876 83
+ 6872 20
+ 6878 0
= 6879 124
imp 6880 83
all 6881
imp 6882 83
imp 97 6883
imp 6877 6884
all 6885
all 6886
spec 133 759 542
spec 6887 691 6888
spec 6866 208 6889
spec 6852 628 6890
+ 696 0
= 6892 680
imp 6893 83
all 6894
imp 6895 83
+ 719 0
= 6897 711
imp 6898 83
all 6899
imp 6900 83
+ 709 0
= 6902 8
imp 6903 83
all 6904
imp 6905 83
+ 711 8
= 6841 6907
imp 6908 83
all 6909
imp 6910 83
imp 6906 6911
imp 6901 6912
+ 1364 0
= 6914 740
imp 6915 83
all 6916
imp 6917 83
+ 1831 0
+ 740 8
= 6919 6920
imp 6921 83
all 6922
imp 6923 83
imp 97 6924
imp 6918 6925
all 6926
+ 6870 0
= 6928 101
imp 6929 83
all 6930
imp 6931 83
+ 6870 20
+ 6933 0
= 6934 124
imp 6935 83
all 6936
imp 6937 83
imp 97 6938
imp 6932 6939
all 6940
all 6941
spec 133 758 542
spec 6942 690 6943
spec 6927 617 6944
spec 6913 297 6945
= 510 631
imp 6947 83
all 6948
imp 6949 83
+ 695 0
= 6951 679
imp 6952 83
all 6953
imp 6954 83
+ 717 0
= 6956 710
imp 6957 83
all 6958
imp 6959 83
+ 718 0
= 6961 8
imp 6962 83
all 6963
imp 6964 83
+ 710 8
= 6897 6966
imp 6967 83
all 6968
imp 6969 83
imp 6965 6970
imp 6960 6971
+ 1362 0
= 6973 739
imp 6974 83
all 6975
imp 6976 83
+ 2257 0
+ 739 8
= 6978 6979
imp 6980 83
all 6981
imp 6982 83
imp 97 6983
imp 6977 6984
all 6985
+ 6868 0
= 6987 101
imp 6988 83
all 6989
imp 6990 83
+ 6868 20
+ 6992 0
= 6993 124
imp 6994 83
all 6995
imp 6996 83
imp 97 6997
imp 6991 6998
all 6999
all 7000
spec 133 757 542
spec 7001 689 7002
spec 6986 295 7003
spec 6972 617 7004
+ 694 0
= 7006 631
imp 7007 83
all 7008
imp 7009 83
+ 630 0
= 7011 616
imp 7012 83
all 7013
imp 7014 83
+ 708 0
= 7016 630
imp 7017 83
all 7018
imp 7019 83
+ 716 0
= 7021 8
imp 7022 83
all 7023
imp 7024 83
+ 630 8
= 6956 7026
imp 7027 83
all 7028
imp 7029 83
imp 7025 7030
imp 7020 7031
+ 737 0
= 7033 708
imp 7034 83
all 7035
imp 7036 83
+ 2686 0
+ 708 8
= 7038 7039
imp 7040 83
all 7041
imp 7042 83
imp 97 7043
imp 7037 7044
all 7045
+ 902 0
= 7047 101
imp 7048 83
all 7049
imp 7050 83
+ 902 20
+ 7052 0
= 7053 124
imp 7054 83
all 7055
imp 7056 83
imp 97 7057
imp 7051 7058
all 7059
all 7060
spec 133 616 542
spec 7061 473 7062
spec 7046 474 7063
spec 7032 617 7064
= 616 473
= 630 0
= 7016 8
imp 7068 83
all 7069
imp 7070 83
imp 7067 7071
spec 99 616 542
spec 7072 473 7073
= 0 616
refl 473
law 7076
subst 7075 473 616 542 7077
mp 7066 7074 7078
mp 7015 7065 7079
= 474 617
imp 2674 7025
spec 99 474 542
spec 7082 617 7083
mp 7081 7084 542
mp 7010 7080 7085
mp 6955 7005 7086
mp 6950 7087 542
mp 6896 6946 7088
mp 636 7089 542
mp 6840 6891 7090
mp 665 7091 542
mp 703 6835 7092
mp 688 693 7093
intro 7094
mp 666 678 7095
mp 646 661 7096
s 637
+ 7098 0
= 7099 116
imp 7100 83
all 7101
imp 7102 83
imp 7103 83
s 647
+ 7105 0
= 7106 8
imp 7107 83
all 7108
imp 7109 83
imp 7110 83
imp 7111 656
spec 495 628 542
spec 7112 101 7113
+ 681 116
s 7115
+ 7116 0
= 7117 7115
imp 7118 83
all 7119
imp 7120 83
+ 691 101
spec 161 7122 542
+ 695 295
+ 7124 631
+ 7125 7098
+ 7126 0
= 7127 7115
imp 7128 83
all 7129
imp 7130 83
= 7117 7126
imp 7132 83
all 7133
imp 7134 83
+ 712 297
s 7136
+ 7137 0
+ 717 298
+ 7139 709
+ 7140 7105
= 7138 7141
imp 7142 83
all 7143
imp 7144 83
+ 7141 0
= 7146 8
imp 7147 83
all 7148
imp 7149 83
= 7138 8
imp 7151 83
all 7152
imp 7153 83
imp 7150 7154
imp 7145 7155
+ 741 473
s 7157
+ 7158 0
= 7159 20
imp 7160 83
all 7161
imp 7162 83
= 7159 8
imp 7164 83
all 7165
imp 7166 83
imp 97 7167
imp 7163 7168
all 7169
+ 757 208
+ 7171 617
s 628
+ 7172 7173
s 7122
spec 114 7175 542
spec 7170 7174 7176
spec 7156 7122 7177
+ 7175 116
= 7179 7174
spec 7133 116 542
+ 7116 297
= 7182 0
= 0 7126
= 7126 0
+ 771 5250
+ 466 7186
+ 770 7187
+ 51 7188
+ 7189 1854
+ 7188 1853
= 7191 783
+ 772 5258
+ 787 7193
+ 466 7194
+ 7195 1868
= 7196 837
+ 51 7195
+ 7198 1872
= 7199 842
imp 7197 7200
imp 812 7201
+ 773 5269
+ 796 7203
+ 787 7204
+ 7205 1887
= 7206 8
+ 51 7205
+ 7208 1891
= 7209 868
imp 7207 7210
imp 812 7211
all 7212
+ 774 5281
+ 797 7214
+ 796 7215
+ 7216 1907
= 7217 8
+ 51 7216
+ 7219 1911
= 7220 382
imp 7218 7221
imp 873 7222
all 7223
all 7224
+ 813 5294
+ 798 7226
+ 797 7227
+ 7228 101
= 7229 8
+ 51 7228
+ 7231 914
= 7232 382
imp 7230 7233
imp 873 7234
all 7235
all 7236
all 7237
spec 930 7188 942
spec 7238 1853 7239
spec 7225 1 7240
spec 7213 783 7241
spec 7202 0 7242
mp 812 7243 948
+ 7187 1852
= 7245 782
+ 7194 1867
= 7247 836
+ 51 7194
+ 7249 1946
= 7250 957
imp 7248 7251
imp 812 7252
+ 7204 1886
= 7254 8
+ 51 7204
+ 7256 1954
= 7257 868
imp 7255 7258
imp 812 7259
all 7260
+ 7215 1906
= 7262 8
+ 51 7215
+ 7264 1963
= 7265 382
imp 7263 7266
imp 873 7267
all 7268
all 7269
+ 7227 101
= 7271 8
+ 51 7227
+ 7273 914
= 7274 382
imp 7272 7275
imp 873 7276
all 7277
all 7278
all 7279
spec 930 7187 942
spec 7280 1852 7281
spec 7270 1 7282
spec 7261 782 7283
spec 7253 8 7284
mp 812 7285 948
+ 7186 1851
= 7287 781
+ 7193 1866
= 7289 835
+ 51 7193
+ 7291 1991
= 7292 1003
imp 7290 7293
imp 812 7294
+ 7203 1885
= 7296 8
+ 51 7203
+ 7298 1999
= 7299 868
imp 7297 7300
imp 812 7301
all 7302
+ 7214 1905
= 7304 8
+ 51 7214
+ 7306 2008
= 7307 382
imp 7305 7308
imp 873 7309
all 7310
all 7311
+ 7226 101
= 7313 8
+ 51 7226
+ 7315 914
= 7316 382
imp 7314 7317
imp 873 7318
all 7319
all 7320
all 7321
spec 930 7186 942
spec 7322 1851 7323
spec 7312 1 7324
spec 7303 781 7325
spec 7295 20 7326
mp 812 7327 948
+ 5250 1850
= 7329 780
+ 5258 1865
= 7331 834
+ 55 5258
+ 7333 2036
= 7334 1051
imp 7332 7335
imp 1106 7336
+ 5269 1884
= 7338 8
+ 55 5269
+ 7340 2044
= 7341 1060
imp 7339 7342
imp 1106 7343
all 7344
+ 5281 1904
= 7346 8
+ 55 5281
+ 7348 2053
= 7349 382
imp 7347 7350
imp 1125 7351
all 7352
all 7353
+ 55 5294
+ 7355 914
= 7356 382
imp 5425 7357
imp 1125 7358
all 7359
all 7360
all 7361
spec 1154 5250 1167
spec 7362 1850 7363
spec 7354 54 7364
spec 7345 780 7365
spec 7337 101 7366
mp 1106 7367 1173
+ 5444 2081
= 7369 1112
imp 1108 7370
imp 1045 7371
+ 5451 2089
= 7373 1060
imp 1117 7374
imp 1045 7375
all 7376
+ 5459 2098
= 7378 382
imp 1127 7379
imp 1065 7380
all 7381
all 7382
spec 5473 802 5474
spec 7383 54 7384
spec 7377 779 7385
spec 7372 116 7386
mp 1045 7387 1101
mp 1104 7388 1340
mp 7330 7368 7389
mp 7288 7328 7390
mp 7246 7286 7391
mp 7192 7244 7392
= 7173 1854
= 7172 7189
+ 770 7195
= 7125 7396
= 7098 0
+ 7396 0
= 7126 7399
imp 7398 7400
imp 7397 7401
= 7140 8
= 7105 0
= 7141 11
imp 7404 7405
imp 7403 7406
all 7407
+ 1362 718
+ 7409 738
= 7410 8
+ 7410 20
= 7412 11
imp 340 7413
imp 7411 7414
all 7415
all 7416
spec 462 7172 542
spec 7417 7173 7418
spec 7408 7189 7419
spec 7402 1854 7420
= 7125 0
+ 796 1380
+ 771 7423
+ 466 7424
+ 770 7425
+ 51 7426
+ 7427 1392
+ 7426 1391
= 7429 7188
+ 797 1398
+ 772 7431
+ 787 7432
+ 466 7433
+ 7434 1408
= 7435 7195
+ 51 7434
+ 7437 1412
= 7438 7198
imp 7436 7439
imp 812 7440
+ 798 1419
+ 773 7442
+ 796 7443
+ 787 7444
+ 7445 1429
= 7446 8
+ 51 7445
+ 7448 1433
= 7449 868
imp 7447 7450
imp 812 7451
all 7452
+ 799 1441
+ 774 7454
+ 797 7455
+ 796 7456
+ 7457 1451
= 7458 8
+ 51 7457
+ 7460 1455
= 7461 382
imp 7459 7462
imp 873 7463
all 7464
all 7465
+ 822 1465
+ 813 7467
+ 798 7468
+ 797 7469
+ 7470 101
= 7471 8
+ 51 7470
+ 7473 914
= 7474 382
imp 7472 7475
imp 873 7476
all 7477
all 7478
all 7479
spec 930 7426 942
spec 7480 1391 7481
spec 7466 1 7482
spec 7453 7188 7483
spec 7441 0 7484
mp 812 7485 948
+ 7425 1390
= 7487 7187
+ 7433 1407
= 7489 7194
+ 51 7433
+ 7491 1491
= 7492 7249
imp 7490 7493
imp 812 7494
+ 7444 1428
= 7496 8
+ 51 7444
+ 7498 1499
= 7499 868
imp 7497 7500
imp 812 7501
all 7502
+ 7456 1450
= 7504 8
+ 51 7456
+ 7506 1508
= 7507 382
imp 7505 7508
imp 873 7509
all 7510
all 7511
+ 7469 101
= 7513 8
+ 51 7469
+ 7515 914
= 7516 382
imp 7514 7517
imp 873 7518
all 7519
all 7520
all 7521
spec 930 7425 942
spec 7522 1390 7523
spec 7512 1 7524
spec 7503 7187 7525
spec 7495 8 7526
mp 812 7527 948
+ 7424 1389
= 7529 7186
+ 7432 1406
= 7531 7193
+ 51 7432
+ 7533 1536
= 7534 7291
imp 7532 7535
imp 812 7536
+ 7443 1427
= 7538 8
+ 51 7443
+ 7540 1544
= 7541 868
imp 7539 7542
imp 812 7543
all 7544
+ 7455 1449
= 7546 8
+ 51 7455
+ 7548 1553
= 7549 382
imp 7547 7550
imp 873 7551
all 7552
all 7553
+ 7468 101
= 7555 8
+ 51 7468
+ 7557 914
= 7558 382
imp 7556 7559
imp 873 7560
all 7561
all 7562
all 7563
spec 930 7424 942
spec 7564 1389 7565
spec 7554 1 7566
spec 7545 7186 7567
spec 7537 20 7568
mp 812 7569 948
+ 7423 1388
= 7571 5250
+ 7431 1405
= 7573 5258
+ 55 7431
+ 7575 1581
= 7576 7333
imp 7574 7577
imp 1106 7578
+ 7442 1426
= 7580 8
+ 55 7442
+ 7582 1589
= 7583 1060
imp 7581 7584
imp 1106 7585
all 7586
+ 7454 1448
= 7588 8
+ 55 7454
+ 7590 1598
= 7591 382
imp 7589 7592
imp 1125 7593
all 7594
all 7595
+ 7467 101
= 7597 8
+ 55 7467
+ 7599 914
= 7600 382
imp 7598 7601
imp 1125 7602
all 7603
all 7604
all 7605
spec 1154 7423 1167
spec 7606 1388 7607
spec 7596 54 7608
spec 7587 5250 7609
spec 7579 101 7610
mp 1106 7611 1173
+ 51 1398
+ 7613 1626
= 7614 5444
imp 1624 7615
imp 812 7616
+ 51 1419
+ 7618 1634
= 7619 868
imp 1632 7620
imp 812 7621
all 7622
+ 51 1441
+ 7624 1643
= 7625 382
imp 1641 7626
imp 873 7627
all 7628
all 7629
+ 51 1465
+ 7631 914
= 7632 382
imp 1651 7633
imp 873 7634
all 7635
all 7636
all 7637
spec 930 1380 942
spec 7638 1387 7639
spec 7630 1 7640
spec 7623 790 7641
spec 7617 116 7642
mp 812 7643 948
mp 1622 7644 1809
mp 7572 7612 7645
mp 7530 7570 7646
mp 7488 7528 7647
mp 7430 7486 7648
= 7171 7427
+ 770 7434
= 7124 7651
+ 7651 0
= 7125 7653
imp 1819 7654
imp 7652 7655
= 7139 8
= 7140 11
imp 1825 7658
imp 7657 7659
all 7660
= 7409 8
+ 7409 20
= 7663 11
imp 340 7664
imp 7662 7665
all 7666
all 7667
spec 462 7171 542
spec 7668 617 7669
spec 7661 7427 7670
spec 7656 1392 7671
= 7124 0
+ 1849 807
+ 1848 806
= 7675 7426
+ 1864 829
= 7677 7434
+ 1871 840
= 7679 7437
imp 7678 7680
imp 812 7681
+ 1883 862
= 7683 8
+ 1890 866
= 7685 868
imp 7684 7686
imp 812 7687
all 7688
+ 1903 890
= 7690 8
+ 1910 894
= 7692 382
imp 7691 7693
imp 873 7694
all 7695
all 7696
spec 1934 806 1935
spec 7697 1 7698
spec 7689 7426 7699
spec 7682 0 7700
mp 812 7701 948
+ 1847 805
= 7703 7425
+ 1863 828
= 7705 7433
+ 1945 955
= 7707 7491
imp 7706 7708
imp 812 7709
+ 1882 861
= 7711 8
+ 1953 964
= 7713 868
imp 7712 7714
imp 812 7715
all 7716
+ 1902 889
= 7718 8
+ 1962 973
= 7720 382
imp 7719 7721
imp 873 7722
all 7723
all 7724
spec 1979 805 1980
spec 7725 1 7726
spec 7717 7425 7727
spec 7710 8 7728
mp 812 7729 948
+ 1846 804
= 7731 7424
+ 1862 827
= 7733 7432
+ 1990 1001
= 7735 7533
imp 7734 7736
imp 812 7737
+ 1881 860
= 7739 8
+ 1998 1010
= 7741 868
imp 7740 7742
imp 812 7743
all 7744
+ 1901 888
= 7746 8
+ 2007 1019
= 7748 382
imp 7747 7749
imp 873 7750
all 7751
all 7752
spec 2024 804 2025
spec 7753 1 7754
spec 7745 7424 7755
spec 7738 20 7756
mp 812 7757 948
+ 1845 803
= 7759 7423
+ 1861 826
= 7761 7431
+ 2035 1049
= 7763 7575
imp 7762 7764
imp 1045 7765
+ 1880 859
= 7767 8
+ 2043 1058
= 7769 1060
imp 7768 7770
imp 1045 7771
all 7772
+ 1900 887
= 7774 8
+ 2052 1069
= 7776 382
imp 7775 7777
imp 1065 7778
all 7779
all 7780
+ 2062 1079
= 7782 382
imp 2061 7783
imp 1065 7784
all 7785
all 7786
all 7787
spec 1094 1845 1095
spec 7788 803 7789
spec 7781 54 7790
spec 7773 7423 7791
spec 7766 101 7792
mp 1045 7793 1101
+ 2080 1110
= 7795 7613
imp 2079 7796
imp 812 7797
+ 2088 1119
= 7799 868
imp 2087 7800
imp 812 7801
all 7802
+ 2097 1129
= 7804 382
imp 2096 7805
imp 873 7806
all 7807
all 7808
+ 2107 914
= 7810 382
imp 2106 7811
imp 873 7812
all 7813
all 7814
all 7815
spec 930 1844 942
spec 7816 802 7817
spec 7809 1 7818
spec 7803 1380 7819
spec 7798 116 7820
mp 812 7821 948
mp 2077 7822 2236
mp 7760 7794 7823
mp 7732 7758 7824
mp 7704 7730 7825
mp 7676 7702 7826
= 7124 2246
imp 1350 7828
imp 2245 7829
= 7139 11
imp 1356 7831
imp 2250 7832
all 7833
spec 2262 208 2263
spec 7834 1849 7835
spec 7830 807 7836
mp 2243 7837 3466
mp 1346 7838 4571
subst 7673 7674 7427 7827 7839
mp 7650 7672 7840
mp 1815 7841 4287
subst 7422 7428 7189 7649 7842
mp 7395 7421 7843
+ 54 628
+ 54 637
= 7846 0
= 7846 3855
imp 657 7848
imp 3853 7849
+ 54 647
= 7851 11
imp 5572 7852
imp 3859 7853
all 7854
spec 3870 628 3871
spec 7855 3473 7856
spec 7850 3479 7857
mp 3851 7858 3962
mp 5563 7859 6822
subst 7847 3480 1854 3849 7860
spec 464 628 542
subst 7398 7845 1854 7861 7862
mp 7394 7844 7863
subst 7185 7190 784 7393 7864
refl 7174
law 7866
subst 7184 7174 784 7865 7867
+ 796 779
+ 771 7869
+ 466 7870
+ 770 7871
+ 51 7872
+ 7873 3479
+ 7872 3478
= 7875 783
+ 797 833
+ 772 7877
+ 787 7878
+ 466 7879
+ 7880 3490
= 7881 837
+ 51 7880
+ 7883 3494
= 7884 842
imp 7882 7885
imp 812 7886
+ 798 4596
+ 773 7888
+ 796 7889
+ 787 7890
+ 7891 3506
= 7892 8
+ 51 7891
+ 7894 3510
= 7895 868
imp 7893 7896
imp 812 7897
all 7898
+ 799 4611
+ 774 7900
+ 797 7901
+ 796 7902
+ 7903 3523
= 7904 8
+ 51 7903
+ 7906 3527
= 7907 382
imp 7905 7908
imp 873 7909
all 7910
all 7911
+ 822 4627
+ 813 7913
+ 798 7914
+ 797 7915
+ 7916 101
= 7917 8
+ 51 7916
+ 7919 914
= 7920 382
imp 7918 7921
imp 873 7922
all 7923
all 7924
all 7925
spec 930 7872 942
spec 7926 3478 7927
spec 7912 1 7928
spec 7899 783 7929
spec 7887 0 7930
mp 812 7931 948
+ 7871 3477
= 7933 782
+ 7879 3489
= 7935 836
+ 51 7879
+ 7937 3562
= 7938 957
imp 7936 7939
imp 812 7940
+ 7890 3505
= 7942 8
+ 51 7890
+ 7944 3570
= 7945 868
imp 7943 7946
imp 812 7947
all 7948
+ 7902 3522
= 7950 8
+ 51 7902
+ 7952 3579
= 7953 382
imp 7951 7954
imp 873 7955
all 7956
all 7957
+ 7915 101
= 7959 8
+ 51 7915
+ 7961 914
= 7962 382
imp 7960 7963
imp 873 7964
all 7965
all 7966
all 7967
spec 930 7871 942
spec 7968 3477 7969
spec 7958 1 7970
spec 7949 782 7971
spec 7941 8 7972
mp 812 7973 948
+ 7870 3476
= 7975 781
+ 7878 3488
= 7977 835
+ 51 7878
+ 7979 3607
= 7980 1003
imp 7978 7981
imp 812 7982
+ 7889 3504
= 7984 8
+ 51 7889
+ 7986 3615
= 7987 868
imp 7985 7988
imp 812 7989
all 7990
+ 7901 3521
= 7992 8
+ 51 7901
+ 7994 3624
= 7995 382
imp 7993 7996
imp 873 7997
all 7998
all 7999
+ 7914 101
= 8001 8
+ 51 7914
+ 8003 914
= 8004 382
imp 8002 8005
imp 873 8006
all 8007
all 8008
all 8009
spec 930 7870 942
spec 8010 3476 8011
spec 8000 1 8012
spec 7991 781 8013
spec 7983 20 8014
mp 812 8015 948
+ 7869 3475
= 8017 780
+ 7877 3487
= 8019 834
+ 55 7877
+ 8021 3652
= 8022 1051
imp 8020 8023
imp 1106 8024
+ 7888 3503
= 8026 8
+ 55 7888
+ 8028 3660
= 8029 1060
imp 8027 8030
imp 1106 8031
all 8032
+ 7900 3520
= 8034 8
+ 55 7900
+ 8036 3669
= 8037 382
imp 8035 8038
imp 1125 8039
all 8040
all 8041
+ 7913 101
= 8043 8
+ 55 7913
+ 8045 914
= 8046 382
imp 8044 8047
imp 1125 8048
all 8049
all 8050
all 8051
spec 1154 7869 1167
spec 8052 3475 8053
spec 8042 54 8054
spec 8033 780 8055
spec 8025 101 8056
mp 1106 8057 1173
+ 51 833
+ 8059 3696
= 8060 1112
imp 4777 8061
imp 1045 8062
+ 51 4596
+ 8064 3703
= 8065 1060
imp 4783 8066
imp 1045 8067
all 8068
+ 51 4611
+ 8070 3711
= 8071 382
imp 4791 8072
imp 1065 8073
all 8074
all 8075
+ 51 4627
+ 8077 1079
= 8078 382
imp 4800 8079
imp 1065 8080
all 8081
all 8082
all 8083
spec 1094 779 1095
spec 8084 3474 8085
spec 8076 54 8086
spec 8069 779 8087
spec 8063 116 8088
mp 1045 8089 1101
mp 4775 8090 4931
mp 8018 8058 8091
mp 7976 8016 8092
mp 7934 7974 8093
mp 7876 7932 8094
= 7175 7873
+ 770 7880
= 7116 8097
+ 8097 0
= 7182 8099
imp 3854 8100
imp 8098 8101
= 7137 8
+ 7137 473
= 8104 11
imp 3220 8105
imp 8103 8106
all 8107
= 7158 8
+ 7158 20
= 8110 11
imp 340 8111
imp 8109 8112
all 8113
all 8114
spec 462 7175 542
spec 8115 116 8116
spec 8108 7873 8117
spec 8102 3479 8118
= 7116 0
+ 54 7122
+ 54 7115
= 8122 0
+ 3473 7189
+ 3472 7188
= 8125 7872
+ 3485 7195
= 8127 7880
+ 3493 7198
= 8129 7883
imp 8128 8130
imp 812 8131
+ 3501 7205
= 8133 8
+ 3509 7208
= 8135 868
imp 8134 8136
imp 812 8137
all 8138
+ 3518 7216
= 8140 8
+ 3526 7219
= 8142 382
imp 8141 8143
imp 873 8144
all 8145
all 8146
spec 3550 7188 3551
spec 8147 1 8148
spec 8139 7872 8149
spec 8132 0 8150
mp 812 8151 948
+ 3471 7187
= 8153 7871
+ 3484 7194
= 8155 7879
+ 3561 7249
= 8157 7937
imp 8156 8158
imp 812 8159
+ 3500 7204
= 8161 8
+ 3569 7256
= 8163 868
imp 8162 8164
imp 812 8165
all 8166
+ 3517 7215
= 8168 8
+ 3578 7264
= 8170 382
imp 8169 8171
imp 873 8172
all 8173
all 8174
spec 3595 7187 3596
spec 8175 1 8176
spec 8167 7871 8177
spec 8160 8 8178
mp 812 8179 948
+ 3470 7186
= 8181 7870
+ 3483 7193
= 8183 7878
+ 3606 7291
= 8185 7979
imp 8184 8186
imp 812 8187
+ 3499 7203
= 8189 8
+ 3614 7298
= 8191 868
imp 8190 8192
imp 812 8193
all 8194
+ 3516 7214
= 8196 8
+ 3623 7306
= 8198 382
imp 8197 8199
imp 873 8200
all 8201
all 8202
spec 3640 7186 3641
spec 8203 1 8204
spec 8195 7870 8205
spec 8188 20 8206
mp 812 8207 948
+ 803 5250
= 8209 7869
+ 826 5258
= 8211 7877
+ 3651 7333
= 8213 8021
imp 8212 8214
imp 1045 8215
+ 859 5269
= 8217 8
+ 3659 7340
= 8219 1060
imp 8218 8220
imp 1045 8221
all 8222
+ 887 5281
= 8224 8
+ 3668 7348
= 8226 382
imp 8225 8227
imp 1065 8228
all 8229
all 8230
spec 4435 5250 4436
spec 8231 54 8232
spec 8223 7869 8233
spec 8216 101 8234
mp 1045 8235 1101
+ 1110 5444
= 8237 8059
imp 5081 8238
imp 812 8239
+ 1119 5451
= 8241 868
imp 5087 8242
imp 812 8243
all 8244
+ 1129 5459
= 8246 382
imp 5094 8247
imp 873 8248
all 8249
all 8250
spec 4466 790 4467
spec 8251 1 8252
spec 8245 779 8253
spec 8240 116 8254
mp 812 8255 948
mp 5079 8256 5229
mp 8210 8236 8257
mp 8182 8208 8258
mp 8154 8180 8259
mp 8126 8152 8260
= 7122 7189
= 7115 0
= 8122 3855
imp 8263 8264
imp 3853 8265
= 7136 0
+ 54 7136
= 8268 11
imp 8267 8269
imp 3859 8270
all 8271
spec 3870 7122 3871
spec 8272 3473 8273
spec 8266 7189 8274
mp 3851 8275 3962
+ 5254 4296
+ 5253 4295
= 8278 7188
+ 5261 4303
= 8280 7195
+ 5264 4306
= 8282 7198
imp 8281 8283
imp 812 8284
+ 5272 4314
= 8286 8
+ 5275 4317
= 8288 868
imp 8287 8289
imp 812 8290
all 8291
+ 5284 4326
= 8293 8
+ 5287 4329
= 8295 382
imp 8294 8296
imp 873 8297
all 8298
all 8299
spec 5307 4295 5308
spec 8300 1 8301
spec 8292 7188 8302
spec 8285 0 8303
mp 812 8304 948
+ 5252 4294
= 8306 7187
+ 5260 4302
= 8308 7194
+ 5318 4345
= 8310 7249
imp 8309 8311
imp 812 8312
+ 5271 4313
= 8314 8
+ 5325 4352
= 8316 868
imp 8315 8317
imp 812 8318
all 8319
+ 5283 4325
= 8321 8
+ 5333 4360
= 8323 382
imp 8322 8324
imp 873 8325
all 8326
all 8327
spec 5349 4294 5350
spec 8328 1 8329
spec 8320 7187 8330
spec 8313 8 8331
mp 812 8332 948
+ 5251 4293
= 8334 7186
+ 5259 4301
= 8336 7193
+ 5360 4376
= 8338 7291
imp 8337 8339
imp 812 8340
+ 5270 4312
= 8342 8
+ 5367 4383
= 8344 868
imp 8343 8345
imp 812 8346
all 8347
+ 5282 4324
= 8349 8
+ 5375 4391
= 8351 382
imp 8350 8352
imp 873 8353
all 8354
all 8355
spec 5391 4293 5392
spec 8356 1 8357
spec 8348 7186 8358
spec 8341 20 8359
mp 812 8360 948
+ 5250 4292
= 8362 5250
+ 5258 4300
= 8364 5258
+ 5402 4407
= 8366 7333
imp 8365 8367
imp 1045 8368
+ 5269 4311
= 8370 8
+ 5409 4414
= 8372 1060
imp 8371 8373
imp 1045 8374
all 8375
+ 5281 4323
= 8377 8
+ 5417 4422
= 8379 382
imp 8378 8380
imp 1065 8381
all 8382
all 8383
+ 5426 1079
= 8385 382
imp 5425 8386
imp 1065 8387
all 8388
all 8389
all 8390
spec 1094 5250 1095
spec 8391 4292 8392
spec 8384 54 8393
spec 8376 5250 8394
spec 8369 101 8395
mp 1045 8396 1101
+ 5444 4442
= 8398 5444
imp 5443 8399
imp 812 8400
+ 5451 4447
= 8402 868
imp 5450 8403
imp 812 8404
all 8405
+ 5459 4453
= 8407 382
imp 5458 8408
imp 873 8409
all 8410
all 8411
+ 5466 914
= 8413 382
imp 1137 8414
imp 873 8415
all 8416
all 8417
all 8418
spec 930 790 942
spec 8419 3474 8420
spec 8412 1 8421
spec 8406 790 8422
spec 8401 116 8423
mp 812 8424 948
mp 5441 8425 5557
mp 8363 8397 8426
mp 8335 8361 8427
mp 8307 8333 8428
mp 8279 8305 8429
= 7115 5567
imp 4479 8431
imp 5566 8432
= 7136 11
imp 3854 8434
imp 5571 8435
all 8436
spec 5583 101 5584
spec 8437 5254 8438
spec 8433 4296 8439
mp 5564 8440 6444
mp 4478 8441 4567
subst 8263 8277 7189 8430 8442
mp 8262 8276 8443
subst 8123 8124 7873 8261 8444
spec 464 7122 542
subst 8120 8121 7873 8445 8446
mp 8096 8119 8447
mp 3850 8448 4055
subst 7183 7874 784 8095 8449
subst 7183 784 7174 7868 8450
mp 7180 7181 8451
intro 8452
mp 7135 7178 8453
+ 7125 0
= 8455 681
imp 8456 83
all 8457
imp 8458 83
+ 7140 0
= 8460 712
imp 8461 83
all 8462
imp 8463 83
= 7146 6846
imp 8465 83
all 8466
imp 8467 83
imp 7110 8468
imp 8464 8469
+ 7410 0
= 8471 741
imp 8472 83
all 8473
imp 8474 83
+ 7412 0
= 8476 6859
imp 8477 83
all 8478
imp 8479 83
imp 97 8480
imp 8475 8481
all 8482
+ 6868 1363
+ 8484 6871
+ 8485 0
= 8486 101
imp 8487 83
all 8488
imp 8489 83
+ 8485 20
+ 8491 0
= 8492 124
imp 8493 83
all 8494
imp 8495 83
imp 97 8496
imp 8490 8497
all 8498
all 8499
spec 133 7172 542
spec 8500 691 8501
spec 8483 7173 8502
spec 8470 101 8503
+ 7124 0
= 8505 680
imp 8506 83
all 8507
imp 8508 83
+ 7139 0
= 8510 711
imp 8511 83
all 8512
imp 8513 83
= 8460 6907
imp 8515 83
all 8516
imp 8517 83
imp 6906 8518
imp 8514 8519
+ 7409 0
= 8521 740
imp 8522 83
all 8523
imp 8524 83
+ 7663 0
= 8526 6920
imp 8527 83
all 8528
imp 8529 83
imp 97 8530
imp 8525 8531
all 8532
+ 8484 0
= 8534 101
imp 8535 83
all 8536
imp 8537 83
+ 8484 20
+ 8539 0
= 8540 124
imp 8541 83
all 8542
imp 8543 83
imp 97 8544
imp 8538 8545
all 8546
all 8547
spec 133 7171 542
spec 8548 690 8549
spec 8533 617 8550
spec 8520 297 8551
= 296 631
imp 8553 83
all 8554
imp 8555 83
= 8510 6966
imp 8557 83
all 8558
imp 8559 83
imp 670 8560
imp 6960 8561
spec 6986 208 7003
spec 8562 617 8563
mp 6955 8564 7086
mp 8556 8565 542
mp 8509 8552 8566
mp 636 8567 542
mp 8459 8504 8568
mp 7103 8569 542
mp 7131 8454 8570
mp 7121 7123 8571
intro 8572
mp 7104 7114 8573
mp 641 7097 8574
intro 8575
= 6961 631
imp 8577 83
all 8578
imp 8579 83
imp 8580 83
+ 1363 0
= 8582 8
imp 8583 83
all 8584
imp 8585 83
imp 8586 83
= 11 616
imp 8588 83
all 8589
imp 8590 83
imp 8587 8591
spec 495 297 542
spec 8592 617 8593
mp 8581 8594 542
mp 636 8576 8595
mp 629 542 8596
intro 8597
gen 8598
mp 627 542 8599
intro 8600
dne 8601
mp 615 542 8602
intro 8603
= 20 54
= 102 628
imp 8606 83
all 8607
imp 8608 83
+ 628 0
= 8610 101
imp 8611 83
all 8612
imp 8613 83
= 642 8
imp 8615 83
all 8616
imp 8617 83
= 11 637
imp 8619 83
all 8620
imp 8621 83
= 628 0
imp 8622 8623
imp 8618 8624
spec 194 614 542
spec 8625 20 8626
= 318 628
imp 8628 83
all 8629
imp 8630 83
imp 8631 83
= 296 8
imp 8633 83
all 8634
imp 8635 83
imp 8636 83
= 11 116
imp 8638 83
all 8639
imp 8640 83
imp 8637 8641
spec 495 20 542
spec 8642 614 8643
+ 297 473
+ 8645 617
+ 8646 101
+ 8647 628
s 8648
+ 8649 0
= 8650 8648
imp 8651 83
all 8652
imp 8653 83
+ 116 297
+ 8655 608
+ 8656 20
+ 8657 614
spec 161 8658 542
+ 116 616
+ 8660 474
+ 8661 54
+ 8662 208
+ 8663 0
= 8664 8648
imp 8665 83
all 8666
imp 8667 83
= 8650 8663
imp 8669 83
all 8670
imp 8671 83
+ 473 616
+ 8673 631
+ 8674 116
+ 8675 637
s 8676
+ 8677 0
+ 297 630
+ 8679 694
+ 8680 54
+ 8681 295
= 8678 8682
imp 8683 83
all 8684
imp 8685 83
+ 8682 0
= 8687 8
imp 8688 83
all 8689
imp 8690 83
= 8678 8
imp 8692 83
all 8693
imp 8694 83
imp 8691 8695
imp 8686 8696
+ 616 630
+ 8698 709
+ 8699 297
+ 8700 647
s 8701
+ 8702 0
= 8703 20
imp 8704 83
all 8705
imp 8706 83
= 8703 8
imp 8708 83
all 8709
imp 8710 83
imp 97 8711
imp 8707 8712
all 8713
+ 101 473
+ 297 116
+ 8715 8716
+ 8717 54
+ 8718 148
s 8658
spec 114 8720 542
spec 8714 8719 8721
spec 8697 8658 8722
+ 8720 1
= 8724 8719
spec 8670 1 542
+ 8649 1
= 8727 0
* 54 20
+ 774 523
+ 773 8730
+ 772 8731
+ 771 8732
+ 8729 8733
+ 770 8734
+ 51 8735
= 0 8663
= 8663 0
+ 774 54
+ 773 8739
+ 772 8740
+ 771 8741
+ 466 8742
+ 770 8743
+ 51 8744
+ 798 54
+ 797 8746
+ 796 8747
+ 787 8748
+ 8729 8749
+ 770 8750
+ 51 8751
+ 8745 8752
+ 8744 8751
= 8754 8735
+ 1383 805
+ 813 523
+ 774 8757
+ 773 8758
+ 772 8759
+ 771 8760
+ 466 8761
= 8756 8762
+ 51 1383
+ 51 805
+ 8764 8765
+ 51 8762
= 8766 8767
imp 8763 8768
imp 812 8769
+ 1401 828
= 8771 8
+ 1490 955
= 8773 868
imp 8772 8774
imp 812 8775
all 8776
+ 1422 861
= 8778 8
+ 1498 964
= 8780 382
imp 8779 8781
imp 873 8782
all 8783
all 8784
+ 1444 101
= 8786 8
+ 1507 914
= 8788 382
imp 8787 8789
imp 873 8790
all 8791
all 8792
all 8793
spec 930 8744 942
spec 8794 8751 8795
spec 8785 1 8796
spec 8777 8735 8797
spec 8770 0 8798
mp 812 8799 948
+ 8743 8750
= 8801 8734
+ 1382 804
= 8803 8761
+ 51 1382
+ 51 804
+ 8805 8806
+ 51 8761
= 8807 8808
imp 8804 8809
imp 812 8810
+ 1400 827
= 8812 8
+ 1535 1001
= 8814 868
imp 8813 8815
imp 812 8816
all 8817
+ 1421 860
= 8819 8
+ 1543 1010
= 8821 382
imp 8820 8822
imp 873 8823
all 8824
all 8825
+ 1443 101
= 8827 8
+ 1552 914
= 8829 382
imp 8828 8830
imp 873 8831
all 8832
all 8833
all 8834
spec 930 8743 942
spec 8835 8750 8836
spec 8826 1 8837
spec 8818 8734 8838
spec 8811 8 8839
mp 812 8840 948
+ 8742 8749
= 8842 8733
+ 1381 803
= 8844 8760
+ 51 1381
+ 55 803
+ 8846 8847
+ 55 8760
= 8848 8849
imp 8845 8850
imp 1045 8851
+ 1399 826
= 8853 8
+ 1580 1049
= 8855 1060
imp 8854 8856
imp 1045 8857
all 8858
+ 1420 859
= 8860 8
+ 1588 1058
= 8862 382
imp 8861 8863
imp 1065 8864
all 8865
all 8866
+ 1442 101
= 8868 8
+ 1597 1079
= 8870 382
imp 8869 8871
imp 1065 8872
all 8873
all 8874
all 8875
spec 1094 8742 1095
spec 8876 8749 8877
spec 8867 54 8878
spec 8859 8733 8879
spec 8852 20 8880
mp 1045 8881 1101
+ 8741 8748
= 8883 8732
+ 1380 802
= 8885 8759
+ 55 1380
+ 51 802
+ 8887 8888
+ 55 8759
= 8889 8890
imp 8886 8891
imp 1106 8892
+ 1398 825
= 8894 8
+ 1625 1110
= 8896 1060
imp 8895 8897
imp 1106 8898
all 8899
+ 1419 858
= 8901 8
+ 1633 1119
= 8903 382
imp 8902 8904
imp 1125 8905
all 8906
all 8907
+ 1441 101
= 8909 8
+ 1642 914
= 8911 382
imp 8910 8912
imp 1125 8913
all 8914
all 8915
all 8916
spec 1154 8741 1167
spec 8917 8748 8918
spec 8908 54 8919
spec 8900 8732 8920
spec 8893 101 8921
mp 1106 8922 1173
+ 8740 8747
= 8924 8731
+ 1379 801
= 8926 8758
+ 55 1379
+ 51 801
+ 8928 8929
+ 55 8758
= 8930 8931
imp 8927 8932
imp 1106 8933
+ 1397 824
= 8935 8
+ 1670 1180
= 8937 1060
imp 8936 8938
imp 1106 8939
all 8940
+ 1418 857
= 8942 8
+ 1678 1189
= 8944 382
imp 8943 8945
imp 1125 8946
all 8947
all 8948
+ 1440 101
= 8950 8
+ 1687 914
= 8952 382
imp 8951 8953
imp 1125 8954
all 8955
all 8956
all 8957
spec 1154 8740 1167
spec 8958 8747 8959
spec 8949 54 8960
spec 8941 8731 8961
spec 8934 116 8962
mp 1106 8963 1173
+ 8739 8746
= 8965 8730
+ 1378 800
= 8967 8757
+ 55 1378
+ 51 800
+ 8969 8970
+ 55 8757
= 8971 8972
imp 8968 8973
imp 1106 8974
+ 1396 823
= 8976 8
+ 1715 1226
= 8978 1060
imp 8977 8979
imp 1106 8980
all 8981
+ 1417 856
= 8983 8
+ 1723 1235
= 8985 382
imp 8984 8986
imp 1125 8987
all 8988
all 8989
+ 1439 101
= 8991 8
+ 1732 914
= 8993 382
imp 8992 8994
imp 1125 8995
all 8996
all 8997
all 8998
spec 1154 8739 1167
spec 8999 8746 9000
spec 8990 54 9001
spec 8982 8730 9002
spec 8975 297 9003
mp 1106 9004 1173
+ 1758 1273
+ 55 523
= 9006 9007
imp 1757 9008
imp 1106 9009
= 9006 1060
imp 1763 9011
imp 1106 9012
all 9013
= 9006 382
imp 1763 9015
imp 1125 9016
all 9017
all 9018
+ 1758 914
= 9020 382
imp 1775 9021
imp 1125 9022
all 9023
all 9024
all 9025
spec 1154 54 1167
spec 9026 54 9027
spec 9019 54 9028
spec 9014 523 9029
spec 9010 473 9030
mp 1106 9031 1173
mp 1757 9032 1805
mp 8966 9005 9033
mp 8925 8964 9034
mp 8884 8923 9035
mp 8843 8882 9036
mp 8802 8841 9037
mp 8755 8800 9038
= 148 8752
= 8718 8745
= 8662 1384
= 208 0
+ 1384 0
= 8663 9044
imp 9043 9045
imp 9042 9046
= 8681 8
= 8682 11
imp 1350 9049
imp 9048 9050
all 9051
+ 473 708
+ 9053 716
+ 9054 54
= 9055 8
+ 9055 20
= 9057 11
imp 340 9058
imp 9056 9059
all 9060
all 9061
spec 462 8718 542
spec 9062 148 9063
spec 9052 8745 9064
spec 9047 8752 9065
= 8662 0
+ 774 1
+ 773 9068
+ 772 9069
+ 771 9070
+ 466 9071
+ 770 9072
+ 51 9073
+ 466 8749
+ 770 9075
+ 51 9076
+ 9074 9077
+ 9073 9076
= 9079 8744
+ 772 1844
+ 787 9081
+ 466 9082
+ 9083 3471
= 9084 1383
+ 51 9083
+ 51 3471
+ 9086 9087
= 9088 8764
imp 9085 9089
imp 812 9090
+ 773 1860
+ 796 9092
+ 787 9093
+ 9094 3484
= 9095 8
+ 51 9094
+ 9097 3561
= 9098 868
imp 9096 9099
imp 812 9100
all 9101
+ 774 1879
+ 797 9103
+ 796 9104
+ 9105 3500
= 9106 8
+ 51 9105
+ 9108 3569
= 9109 382
imp 9107 9110
imp 873 9111
all 9112
all 9113
+ 813 1899
+ 798 9115
+ 797 9116
+ 9117 101
= 9118 8
+ 51 9117
+ 9120 914
= 9121 382
imp 9119 9122
imp 873 9123
all 9124
all 9125
all 9126
spec 930 9073 942
spec 9127 9076 9128
spec 9114 1 9129
spec 9102 8744 9130
spec 9091 0 9131
mp 812 9132 948
+ 9072 9075
= 9134 8743
+ 9082 3470
= 9136 1382
+ 51 9082
+ 51 3470
+ 9138 9139
= 9140 8805
imp 9137 9141
imp 812 9142
+ 9093 3483
= 9144 8
+ 51 9093
+ 9146 3606
= 9147 868
imp 9145 9148
imp 812 9149
all 9150
+ 9104 3499
= 9152 8
+ 51 9104
+ 9154 3614
= 9155 382
imp 9153 9156
imp 873 9157
all 9158
all 9159
+ 9116 101
= 9161 8
+ 51 9116
+ 9163 914
= 9164 382
imp 9162 9165
imp 873 9166
all 9167
all 9168
all 9169
spec 930 9072 942
spec 9170 9075 9171
spec 9160 1 9172
spec 9151 8743 9173
spec 9143 8 9174
mp 812 9175 948
+ 9071 8749
= 9177 8742
+ 9081 803
= 9179 1381
+ 51 9081
+ 51 803
+ 9181 9182
= 9183 8846
imp 9180 9184
imp 812 9185
+ 9092 826
= 9187 8
+ 51 9092
+ 9189 3651
= 9190 868
imp 9188 9191
imp 812 9192
all 9193
+ 9103 859
= 9195 8
+ 51 9103
+ 9197 3659
= 9198 382
imp 9196 9199
imp 873 9200
all 9201
all 9202
+ 9115 101
= 9204 8
+ 51 9115
+ 9206 914
= 9207 382
imp 9205 9208
imp 873 9209
all 9210
all 9211
all 9212
spec 930 9071 942
spec 9213 8749 9214
spec 9203 1 9215
spec 9194 8742 9216
spec 9186 20 9217
mp 812 9218 948
+ 9070 8748
= 9220 8741
+ 55 1844
+ 9222 8888
= 9223 8887
imp 2077 9224
imp 1106 9225
= 2078 8
+ 55 1860
+ 9228 1110
= 9229 1060
imp 9227 9230
imp 1106 9231
all 9232
+ 55 1879
+ 9234 1119
= 9235 382
imp 2087 9236
imp 1125 9237
all 9238
all 9239
+ 1899 101
= 9241 8
+ 55 1899
+ 9243 914
= 9244 382
imp 9242 9245
imp 1125 9246
all 9247
all 9248
all 9249
spec 1154 9070 1167
spec 9250 8748 9251
spec 9240 54 9252
spec 9233 8741 9253
spec 9226 101 9254
mp 1106 9255 1173
+ 9069 8747
= 9257 8740
+ 55 1843
+ 9259 8929
= 9260 8928
imp 2122 9261
imp 1106 9262
= 2123 8
= 2126 1060
imp 9264 9265
imp 1106 9266
all 9267
= 2133 382
imp 2131 9269
imp 1125 9270
all 9271
all 9272
+ 1898 101
= 9274 8
+ 2140 914
= 9276 382
imp 9275 9277
imp 1125 9278
all 9279
all 9280
all 9281
spec 1154 9069 1167
spec 9282 8747 9283
spec 9273 54 9284
spec 9268 8740 9285
spec 9263 116 9286
mp 1106 9287 1173
+ 9068 8746
= 9289 8739
+ 55 1842
+ 9291 8970
= 9292 8969
imp 2164 9293
imp 1106 9294
= 2165 8
= 2168 1060
imp 9296 9297
imp 1106 9298
all 9299
= 2175 382
imp 2173 9301
imp 1125 9302
all 9303
all 9304
+ 1897 101
= 9306 8
+ 2182 914
= 9308 382
imp 9307 9309
imp 1125 9310
all 9311
all 9312
all 9313
spec 1154 9068 1167
spec 9314 8746 9315
spec 9305 54 9316
spec 9300 8739 9317
spec 9295 297 9318
mp 1106 9319 1173
spec 2209 473 2231
mp 1106 9321 1173
mp 1045 9322 1101
mp 9290 9320 9323
mp 9258 9288 9324
mp 9221 9256 9325
mp 9178 9219 9326
mp 9135 9176 9327
mp 9080 9133 9328
= 54 9077
= 8717 9074
+ 770 9083
= 8661 9332
+ 9332 0
= 8662 9334
imp 3876 9335
imp 9333 9336
= 8680 8
= 8681 11
imp 3876 9339
imp 9338 9340
all 9341
= 9054 8
+ 9054 20
= 9344 11
imp 340 9345
imp 9343 9346
all 9347
all 9348
spec 462 8717 542
spec 9349 54 9350
spec 9342 9074 9351
spec 9337 9077 9352
= 8661 0
+ 797 9068
+ 796 9355
+ 771 9356
+ 466 9357
+ 770 9358
+ 51 9359
+ 798 1
+ 773 9361
+ 772 9362
+ 787 9363
+ 466 9364
+ 770 9365
+ 51 9366
+ 9360 9367
+ 9359 9366
= 9369 9073
+ 772 2269
+ 787 9371
+ 466 9372
+ 9373 2280
= 9374 9083
+ 51 9373
+ 51 2280
+ 9376 9377
= 9378 9086
imp 9375 9379
imp 812 9380
+ 773 2287
+ 796 9382
+ 787 9383
+ 9384 2297
= 9385 8
+ 51 9384
+ 9387 2379
= 9388 868
imp 9386 9389
imp 812 9390
all 9391
+ 774 2308
+ 797 9393
+ 796 9394
+ 9395 2318
= 9396 8
+ 51 9395
+ 9398 2387
= 9399 382
imp 9397 9400
imp 873 9401
all 9402
all 9403
+ 813 2330
+ 798 9405
+ 797 9406
+ 9407 101
= 9408 8
+ 51 9407
+ 9410 914
= 9411 382
imp 9409 9412
imp 873 9413
all 9414
all 9415
all 9416
spec 930 9359 942
spec 9417 9366 9418
spec 9404 1 9419
spec 9392 9073 9420
spec 9381 0 9421
mp 812 9422 948
+ 9358 9365
= 9424 9072
+ 9372 2279
= 9426 9082
+ 51 9372
+ 51 2279
+ 9428 9429
= 9430 9138
imp 9427 9431
imp 812 9432
+ 9383 2296
= 9434 8
+ 51 9383
+ 9436 2424
= 9437 868
imp 9435 9438
imp 812 9439
all 9440
+ 9394 2317
= 9442 8
+ 51 9394
+ 9444 2432
= 9445 382
imp 9443 9446
imp 873 9447
all 9448
all 9449
+ 9406 101
= 9451 8
+ 51 9406
+ 9453 914
= 9454 382
imp 9452 9455
imp 873 9456
all 9457
all 9458
all 9459
spec 930 9358 942
spec 9460 9365 9461
spec 9450 1 9462
spec 9441 9072 9463
spec 9433 8 9464
mp 812 9465 948
+ 9357 9364
= 9467 9071
+ 9371 2278
= 9469 9081
+ 51 9371
+ 51 2278
+ 9471 9472
= 9473 9181
imp 9470 9474
imp 812 9475
+ 9382 2295
= 9477 8
+ 51 9382
+ 9479 2469
= 9480 868
imp 9478 9481
imp 812 9482
all 9483
+ 9393 2316
= 9485 8
+ 51 9393
+ 9487 2477
= 9488 382
imp 9486 9489
imp 873 9490
all 9491
all 9492
+ 9405 101
= 9494 8
+ 51 9405
+ 9496 914
= 9497 382
imp 9495 9498
imp 873 9499
all 9500
all 9501
all 9502
spec 930 9357 942
spec 9503 9364 9504
spec 9493 1 9505
spec 9484 9071 9506
spec 9476 20 9507
mp 812 9508 948
+ 9356 9363
= 9510 9070
+ 55 2269
+ 51 2277
+ 9512 9513
= 9514 9222
imp 2510 9515
imp 1106 9516
= 2511 8
+ 55 2287
+ 9519 2514
= 9520 1060
imp 9518 9521
imp 1106 9522
all 9523
+ 55 2308
+ 9525 2522
= 9526 382
imp 2520 9527
imp 1125 9528
all 9529
all 9530
+ 2330 101
= 9532 8
+ 55 2330
+ 9534 914
= 9535 382
imp 9533 9536
imp 1125 9537
all 9538
all 9539
all 9540
spec 1154 9356 1167
spec 9541 9363 9542
spec 9531 54 9543
spec 9524 9070 9544
spec 9517 101 9545
mp 1106 9546 1173
+ 9355 9362
= 9548 9069
+ 51 2268
+ 55 2276
+ 9550 9551
= 9552 9259
imp 2555 9553
imp 1045 9554
= 2556 8
= 2560 1060
imp 9556 9557
imp 1045 9558
all 9559
= 2568 382
imp 2565 9561
imp 1065 9562
all 9563
all 9564
+ 2329 101
= 9566 8
+ 2575 1079
= 9568 382
imp 9567 9569
imp 1065 9570
all 9571
all 9572
all 9573
spec 1094 9355 1095
spec 9574 9362 9575
spec 9565 54 9576
spec 9560 9069 9577
spec 9555 116 9578
mp 1045 9579 1101
+ 9068 9361
= 9581 9068
+ 51 1842
+ 55 2275
+ 9583 9584
= 9585 9291
imp 2600 9586
imp 1045 9587
= 2601 8
= 2605 1060
imp 9589 9590
imp 1045 9591
all 9592
= 2613 382
imp 2610 9594
imp 1065 9595
all 9596
all 9597
+ 2620 1079
= 9599 382
imp 9307 9600
imp 1065 9601
all 9602
all 9603
all 9604
spec 1094 9068 1095
spec 9605 9361 9606
spec 9598 54 9607
spec 9593 9068 9608
spec 9588 297 9609
mp 1045 9610 1101
spec 2646 473 2659
mp 1106 9612 1173
mp 812 9613 948
mp 9582 9611 9614
mp 9549 9580 9615
mp 9511 9547 9616
mp 9468 9509 9617
mp 9425 9466 9618
mp 9370 9423 9619
= 8716 9367
= 8715 9360
+ 770 9373
= 8660 9623
= 474 0
+ 9623 0
= 8661 9626
imp 9625 9627
imp 9624 9628
= 8679 8
= 8680 11
imp 2674 9631
imp 9630 9632
all 9633
= 9053 8
+ 9053 20
= 9636 11
imp 340 9637
imp 9635 9638
all 9639
all 9640
spec 462 8715 542
spec 9641 8716 9642
spec 9634 9360 9643
spec 9629 9367 9644
= 8660 0
+ 797 9361
+ 796 9647
+ 771 9648
+ 466 9649
+ 770 9650
+ 51 9651
+ 787 9356
+ 466 9653
+ 770 9654
+ 51 9655
+ 9652 9656
+ 9651 9655
= 9658 9359
+ 3477 2272
= 9660 9373
+ 51 3477
+ 51 2272
+ 9662 9663
= 9664 9376
imp 9661 9665
imp 812 9666
+ 3489 2290
= 9668 8
+ 3562 2378
= 9670 868
imp 9669 9671
imp 812 9672
all 9673
+ 3505 2311
= 9675 8
+ 3570 2386
= 9677 382
imp 9676 9678
imp 873 9679
all 9680
all 9681
+ 3522 101
= 9683 8
+ 3579 914
= 9685 382
imp 9684 9686
imp 873 9687
all 9688
all 9689
all 9690
spec 930 9651 942
spec 9691 9655 9692
spec 9682 1 9693
spec 9674 9359 9694
spec 9667 0 9695
mp 812 9696 948
+ 9650 9654
= 9698 9358
+ 3476 2271
= 9700 9372
+ 51 3476
+ 51 2271
+ 9702 9703
= 9704 9428
imp 9701 9705
imp 812 9706
+ 3488 2289
= 9708 8
+ 3607 2423
= 9710 868
imp 9709 9711
imp 812 9712
all 9713
+ 3504 2310
= 9715 8
+ 3615 2431
= 9717 382
imp 9716 9718
imp 873 9719
all 9720
all 9721
+ 3521 101
= 9723 8
+ 3624 914
= 9725 382
imp 9724 9726
imp 873 9727
all 9728
all 9729
all 9730
spec 930 9650 942
spec 9731 9654 9732
spec 9722 1 9733
spec 9714 9358 9734
spec 9707 8 9735
mp 812 9736 948
+ 9649 9653
= 9738 9357
+ 3475 2270
= 9740 9371
+ 51 3475
+ 51 2270
+ 9742 9743
= 9744 9471
imp 9741 9745
imp 812 9746
+ 3487 2288
= 9748 8
+ 3652 2468
= 9750 868
imp 9749 9751
imp 812 9752
all 9753
+ 3503 2309
= 9755 8
+ 3660 2476
= 9757 382
imp 9756 9758
imp 873 9759
all 9760
all 9761
+ 3520 101
= 9763 8
+ 3669 914
= 9765 382
imp 9764 9766
imp 873 9767
all 9768
all 9769
all 9770
spec 930 9649 942
spec 9771 9653 9772
spec 9762 1 9773
spec 9754 9357 9774
spec 9747 20 9775
mp 812 9776 948
+ 9648 9356
= 9778 9356
+ 3474 2269
= 9780 2269
+ 55 3474
+ 51 2269
+ 9782 9783
= 9784 9512
imp 9781 9785
imp 1106 9786
+ 3486 2287
= 9788 8
+ 3696 2513
= 9790 1060
imp 9789 9791
imp 1106 9792
all 9793
+ 3502 2308
= 9795 8
+ 3703 2521
= 9797 382
imp 9796 9798
imp 1125 9799
all 9800
all 9801
+ 3519 101
= 9803 8
+ 3711 914
= 9805 382
imp 9804 9806
imp 1125 9807
all 9808
all 9809
all 9810
spec 1154 9648 1167
spec 9811 9356 9812
spec 9802 54 9813
spec 9794 9356 9814
spec 9787 101 9815
mp 1106 9816 1173
+ 9647 9355
= 9818 9355
+ 2821 2268
= 9820 2268
+ 51 2821
+ 9822 9550
= 9823 9550
imp 9821 9824
imp 812 9825
+ 2836 2286
= 9827 8
+ 3738 2558
= 9829 868
imp 9828 9830
imp 812 9831
all 9832
+ 2855 2307
= 9834 8
+ 3745 2566
= 9836 382
imp 9835 9837
imp 873 9838
all 9839
all 9840
+ 2875 101
= 9842 8
+ 3753 914
= 9844 382
imp 9843 9845
imp 873 9846
all 9847
all 9848
all 9849
spec 930 9647 942
spec 9850 9355 9851
spec 9841 1 9852
spec 9833 9355 9853
spec 9826 116 9854
mp 812 9855 948
+ 9361 9068
= 9857 9068
+ 2275 1842
= 9859 1842
+ 51 2275
+ 9861 9583
= 9862 9583
imp 9860 9863
imp 812 9864
+ 2292 1858
= 9866 8
+ 3144 2603
= 9868 868
imp 9867 9869
imp 812 9870
all 9871
+ 2313 1877
= 9873 8
+ 3151 2611
= 9875 382
imp 9874 9876
imp 873 9877
all 9878
all 9879
+ 2335 101
= 9881 8
+ 3159 914
= 9883 382
imp 9882 9884
imp 873 9885
all 9886
all 9887
all 9888
spec 930 9361 942
spec 9889 9068 9890
spec 9880 1 9891
spec 9872 9068 9892
spec 9865 297 9893
mp 812 9894 948
+ 2642 2205
= 9896 2205
imp 812 9897
imp 1045 9898
= 9896 1060
imp 2647 9900
imp 1045 9901
all 9902
= 9896 382
imp 2647 9904
imp 1065 9905
all 9906
all 9907
spec 6411 1 6412
spec 9908 54 9909
spec 9903 1 9910
spec 9899 473 9911
mp 1045 9912 1101
mp 812 9913 948
mp 9858 9895 9914
mp 9819 9856 9915
mp 9779 9817 9916
mp 9739 9777 9917
mp 9699 9737 9918
mp 9659 9697 9919
= 473 9656
= 101 9652
= 116 3478
+ 3478 0
= 8660 9924
imp 3226 9925
imp 9923 9926
= 297 8
= 8679 11
imp 7067 9929
imp 9928 9930
all 9931
= 473 8
+ 473 20
= 9934 11
imp 340 9935
imp 9933 9936
all 9937
all 9938
spec 462 101 542
spec 9939 473 9940
spec 9932 9652 9941
spec 9927 9656 9942
= 0 3478
= 3478 0
+ 1 9651
= 3972 5
= 3477 0
+ 1 9650
= 3976 5
= 3476 0
+ 1 9649
= 3980 5
= 3475 0
+ 101 9648
= 3987 117
= 3474 0
+ 1 9647
= 3992 5
= 2821 0
+ 1 9361
= 3389 5
= 2275 0
= 2275 2
refl 9361
law 9965
subst 9964 798 1 2741 9966
subst 9963 811 1 3277 9967
refl 9961
law 9969
subst 9962 9361 1 9968 9970
+ 0 2275
= 2821 9972
refl 9647
law 9974
subst 9973 797 1 2752 9975
subst 9960 9961 811 9971 9976
subst 9960 811 1 3277 9977
refl 9958
law 9979
subst 9959 9647 1 9978 9980
+ 0 2821
= 3474 9982
refl 9648
law 9984
subst 9983 796 1 2763 9985
subst 9957 9958 811 9981 9986
subst 9957 811 1 3277 9987
refl 9955
law 9989
subst 9956 9648 1 9988 9990
+ 0 3474
= 3475 9992
refl 9649
law 9994
subst 9993 771 101 4531 9995
subst 9954 9955 4507 9991 9996
subst 9954 4507 101 4509 9997
refl 9952
law 9999
subst 9953 9649 101 9998 10000
+ 0 3475
= 3476 10002
refl 9650
law 10004
subst 10003 466 1 2785 10005
subst 9951 9952 614 10001 10006
subst 9951 614 101 4494 10007
refl 9949
law 10009
subst 9950 9650 101 10008 10010
+ 0 3476
= 3477 10012
refl 9651
law 10014
subst 10013 770 1 2796 10015
subst 9948 9949 614 10011 10016
subst 9948 614 101 4494 10017
refl 9946
law 10019
subst 9947 9651 101 10018 10020
+ 0 3477
= 3478 10022
refl 9652
law 10024
subst 10023 51 1 2807 10025
subst 9945 9946 614 10021 10026
subst 9945 614 101 4494 10027
subst 9944 9652 101 10028 10025
mp 9922 9943 10029
= 0 2273
= 2273 0
+ 1 9655
= 2703 5
= 2272 0
+ 1 9654
= 2707 5
= 2271 0
+ 1 9653
= 2711 5
= 2270 0
+ 1 9356
= 2715 5
= 2269 0
+ 1 9355
= 2719 5
= 2268 0
+ 1 9068
= 2723 5
= 1842 0
= 1842 2
refl 9068
law 10052
subst 10051 774 473 3289 10053
subst 10050 3268 473 3270 10054
refl 10048
law 10056
subst 10049 9068 473 10055 10057
+ 0 1842
= 2268 10059
refl 9355
law 10061
subst 10060 797 1 2752 10062
subst 10047 10048 647 10058 10063
subst 10047 647 473 3243 10064
refl 10045
law 10066
subst 10046 9355 473 10065 10067
+ 0 2268
= 2269 10069
refl 9356
law 10071
subst 10070 796 1 2763 10072
subst 10044 10045 647 10068 10073
subst 10044 647 473 3243 10074
refl 10042
law 10076
subst 10043 9356 473 10075 10077
+ 0 2269
= 2270 10079
refl 9653
law 10081
subst 10080 787 1 2774 10082
subst 10041 10042 647 10078 10083
subst 10041 647 473 3243 10084
refl 10039
law 10086
subst 10040 9653 473 10085 10087
+ 0 2270
= 2271 10089
refl 9654
law 10091
subst 10090 466 1 2785 10092
subst 10038 10039 647 10088 10093
subst 10038 647 473 3243 10094
refl 10036
law 10096
subst 10037 9654 473 10095 10097
+ 0 2271
= 2272 10099
refl 9655
law 10101
subst 10100 770 1 2796 10102
subst 10035 10036 647 10098 10103
subst 10035 647 473 3243 10104
refl 10033
law 10106
subst 10034 9655 473 10105 10107
+ 0 2272
= 2273 10109
refl 9656
law 10111
subst 10110 51 1 2807 10112
subst 10032 10033 647 10108 10113
subst 10032 647 473 3243 10114
subst 10031 9656 473 10115 10112
mp 9921 10030 10116
subst 9646 9657 9360 9920 10117
mp 9622 9645 10118
+ 796 9362
+ 787 10120
+ 466 10121
+ 770 10122
+ 51 10123
+ 772 9647
+ 787 10125
+ 466 10126
+ 770 10127
+ 51 10128
+ 10124 10129
+ 10123 10128
= 10131 9366
+ 51 2818
+ 51 2825
+ 10133 10134
= 10135 9377
imp 2916 10136
imp 812 10137
= 2917 8
= 2921 868
imp 10139 10140
imp 812 10141
all 10142
= 2929 382
imp 2926 10144
imp 873 10145
all 10146
all 10147
+ 2873 101
= 10149 8
+ 2936 914
= 10151 382
imp 10150 10152
imp 873 10153
all 10154
all 10155
all 10156
spec 930 10123 942
spec 10157 10128 10158
spec 10148 1 10159
spec 10143 9366 10160
spec 10138 0 10161
mp 812 10162 948
+ 10122 10127
= 10164 9365
+ 51 2817
+ 51 2824
+ 10166 10167
= 10168 9429
imp 2961 10169
imp 812 10170
= 2962 8
= 2966 868
imp 10172 10173
imp 812 10174
all 10175
= 2974 382
imp 2971 10177
imp 873 10178
all 10179
all 10180
+ 2872 101
= 10182 8
+ 2981 914
= 10184 382
imp 10183 10185
imp 873 10186
all 10187
all 10188
all 10189
spec 930 10122 942
spec 10190 10127 10191
spec 10181 1 10192
spec 10176 9365 10193
spec 10171 8 10194
mp 812 10195 948
+ 10121 10126
= 10197 9364
+ 51 2816
+ 51 2823
+ 10199 10200
= 10201 9472
imp 3006 10202
imp 812 10203
= 3007 8
= 3011 868
imp 10205 10206
imp 812 10207
all 10208
= 3019 382
imp 3016 10210
imp 873 10211
all 10212
all 10213
+ 2871 101
= 10215 8
+ 3026 914
= 10217 382
imp 10216 10218
imp 873 10219
all 10220
all 10221
all 10222
spec 930 10121 942
spec 10223 10126 10224
spec 10214 1 10225
spec 10209 9364 10226
spec 10204 20 10227
mp 812 10228 948
+ 10120 10125
= 10230 9363
+ 51 2815
+ 51 2822
+ 10232 10233
= 10234 9513
imp 3051 10235
imp 812 10236
= 3052 8
= 3056 868
imp 10238 10239
imp 812 10240
all 10241
= 3064 382
imp 3061 10243
imp 873 10244
all 10245
all 10246
+ 2870 101
= 10248 8
+ 3071 914
= 10250 382
imp 10249 10251
imp 873 10252
all 10253
all 10254
all 10255
spec 930 10120 942
spec 10256 10125 10257
spec 10247 1 10258
spec 10242 9363 10259
spec 10237 101 10260
mp 812 10261 948
+ 9362 9647
= 10263 9362
+ 51 2276
+ 55 2821
+ 10265 10266
= 10267 9551
imp 3096 10268
imp 1045 10269
= 3097 8
= 3101 1060
imp 10271 10272
imp 1045 10273
all 10274
= 3109 382
imp 3106 10276
imp 1065 10277
all 10278
all 10279
+ 2336 101
= 10281 8
+ 3116 1079
= 10283 382
imp 10282 10284
imp 1065 10285
all 10286
all 10287
all 10288
spec 1094 9362 1095
spec 10289 9647 10290
spec 10280 54 10291
spec 10275 9362 10292
spec 10270 116 10293
mp 1045 10294 1101
+ 9361 9361
= 10296 9361
+ 9584 9861
= 10298 9584
imp 3141 10299
imp 1106 10300
= 3142 8
= 3145 1060
imp 10302 10303
imp 1106 10304
all 10305
= 3152 382
imp 3150 10307
imp 1125 10308
all 10309
all 10310
+ 2621 914
= 10312 382
imp 9882 10313
imp 1125 10314
all 10315
all 10316
all 10317
spec 1154 9361 1167
spec 10318 9361 10319
spec 10311 54 10320
spec 10306 9361 10321
spec 10301 297 10322
mp 1106 10323 1173
spec 3185 473 3205
mp 812 10325 948
mp 812 10326 948
mp 10297 10324 10327
mp 10264 10295 10328
mp 10231 10262 10329
mp 10198 10229 10330
mp 10165 10196 10331
mp 10132 10163 10332
= 116 10129
= 297 10124
= 473 2819
+ 2819 0
= 474 10337
imp 3854 10338
imp 10336 10339
= 616 8
= 694 11
imp 3220 10342
imp 10341 10343
all 10344
+ 630 20
= 10346 11
imp 340 10347
imp 3225 10348
all 10349
all 10350
spec 462 297 542
spec 10351 116 10352
spec 10345 10124 10353
spec 10340 10129 10354
= 0 2819
= 2819 0
+ 1 10123
= 3248 5
= 2818 0
+ 1 10122
= 3252 5
= 2817 0
+ 1 10121
= 3256 5
= 2816 0
+ 1 10120
= 3260 5
= 2815 0
+ 1 9362
= 3264 5
= 2276 0
+ 297 9361
= 3271 3386
refl 10373
law 10375
subst 10374 9361 1 9968 10376
= 2276 9972
refl 9362
law 10379
subst 10378 773 297 3406 10380
subst 10372 10373 3381 10377 10381
subst 10372 3381 297 3383 10382
refl 10370
law 10384
subst 10371 9362 297 10383 10385
+ 0 2276
= 2815 10387
refl 10120
law 10389
subst 10388 796 1 2763 10390
subst 10369 10370 637 10386 10391
subst 10369 637 297 3360 10392
refl 10367
law 10394
subst 10368 10120 297 10393 10395
+ 0 2815
= 2816 10397
refl 10121
law 10399
subst 10398 787 1 2774 10400
subst 10366 10367 637 10396 10401
subst 10366 637 297 3360 10402
refl 10364
law 10404
subst 10365 10121 297 10403 10405
+ 0 2816
= 2817 10407
refl 10122
law 10409
subst 10408 466 1 2785 10410
subst 10363 10364 637 10406 10411
subst 10363 637 297 3360 10412
refl 10361
law 10414
subst 10362 10122 297 10413 10415
+ 0 2817
= 2818 10417
refl 10123
law 10419
subst 10418 770 1 2796 10420
subst 10360 10361 637 10416 10421
subst 10360 637 297 3360 10422
refl 10358
law 10424
subst 10359 10123 297 10423 10425
+ 0 2818
= 2819 10427
refl 10124
law 10429
subst 10428 51 1 2807 10430
subst 10357 10358 637 10426 10431
subst 10357 637 297 3360 10432
subst 10356 10124 297 10433 10430
mp 10335 10355 10434
= 0 2826
= 2826 0
+ 1 10128
= 3365 5
= 2825 0
+ 1 10127
= 3369 5
= 2824 0
+ 1 10126
= 3373 5
= 2823 0
+ 1 10125
= 3377 5
= 2822 0
+ 116 9647
= 3384 3989
refl 10450
law 10452
subst 10451 9647 1 9978 10453
= 2822 9982
refl 10125
law 10456
subst 10455 772 116 4009 10457
subst 10449 10450 3984 10454 10458
subst 10449 3984 116 3986 10459
refl 10447
law 10461
subst 10448 10125 116 10460 10462
+ 0 2822
= 2823 10464
refl 10126
law 10466
subst 10465 787 1 2774 10467
subst 10446 10447 628 10463 10468
subst 10446 628 116 3967 10469
refl 10444
law 10471
subst 10445 10126 116 10470 10472
+ 0 2823
= 2824 10474
refl 10127
law 10476
subst 10475 466 1 2785 10477
subst 10443 10444 628 10473 10478
subst 10443 628 116 3967 10479
refl 10441
law 10481
subst 10442 10127 116 10480 10482
+ 0 2824
= 2825 10484
refl 10128
law 10486
subst 10485 770 1 2796 10487
subst 10440 10441 628 10483 10488
subst 10440 628 116 3967 10489
refl 10438
law 10491
subst 10439 10128 116 10490 10492
+ 0 2825
= 2826 10494
refl 10129
law 10496
subst 10495 51 1 2807 10497
subst 10437 10438 628 10493 10498
subst 10437 628 116 3967 10499
subst 10436 10129 116 10500 10497
mp 10334 10435 10501
subst 9625 10130 9367 10333 10502
mp 9621 10119 10503
subst 9354 9368 9074 9620 10504
mp 9331 9353 10505
= 54 9076
spec 3879 9076 3881
= 54 9075
spec 3885 9075 3891
= 54 8749
spec 3895 8749 3901
= 54 8748
spec 3905 8748 3911
= 54 8747
spec 3915 8747 3921
= 54 8746
spec 3925 8746 3931
spec 3935 54 3941
mp 3943 10519 3954
mp 10517 10518 10520
mp 10515 10516 10521
mp 10513 10514 10522
mp 10511 10512 10523
mp 10509 10510 10524
mp 10507 10508 10525
mp 9330 10506 10526
subst 9067 9078 8745 9329 10527
mp 9041 9066 10528
= 1774 0
+ 787 9648
+ 8729 10531
+ 770 10532
+ 51 10533
+ 9077 10534
+ 9076 10533
= 10536 8751
+ 51 4294
+ 9087 10538
= 10539 8765
imp 4342 10540
imp 812 10541
= 4343 8
= 4346 868
imp 10543 10544
imp 812 10545
all 10546
= 4353 382
imp 4351 10548
imp 873 10549
all 10550
all 10551
+ 3517 101
= 10553 8
+ 3578 914
= 10555 382
imp 10554 10556
imp 873 10557
all 10558
all 10559
all 10560
spec 930 9076 942
spec 10561 10533 10562
spec 10552 1 10563
spec 10547 8751 10564
spec 10542 0 10565
mp 812 10566 948
+ 9075 10532
= 10568 8750
+ 51 4293
+ 9139 10570
= 10571 8806
imp 4373 10572
imp 812 10573
= 4374 8
= 4377 868
imp 10575 10576
imp 812 10577
all 10578
= 4384 382
imp 4382 10580
imp 873 10581
all 10582
all 10583
+ 3516 101
= 10585 8
+ 3623 914
= 10587 382
imp 10586 10588
imp 873 10589
all 10590
all 10591
all 10592
spec 930 9075 942
spec 10593 10532 10594
spec 10584 1 10595
spec 10579 8750 10596
spec 10574 8 10597
mp 812 10598 948
+ 8749 10531
= 10600 8749
+ 55 4292
+ 9182 10602
= 10603 8847
imp 4404 10604
imp 1045 10605
= 4405 8
= 4408 1060
imp 10607 10608
imp 1045 10609
all 10610
= 4415 382
imp 4413 10612
imp 1065 10613
all 10614
all 10615
+ 887 101
= 10617 8
+ 3668 1079
= 10619 382
imp 10618 10620
imp 1065 10621
all 10622
all 10623
all 10624
spec 1094 8749 1095
spec 10625 10531 10626
spec 10616 54 10627
spec 10611 8749 10628
spec 10606 20 10629
mp 1045 10630 1101
+ 8748 9648
= 10632 8748
+ 51 3474
+ 8888 10634
= 10635 8888
imp 3693 10636
imp 812 10637
= 3694 8
= 4443 868
imp 10639 10640
imp 812 10641
all 10642
= 4448 382
imp 3702 10644
imp 873 10645
all 10646
all 10647
+ 886 101
= 10649 8
+ 1129 914
= 10651 382
imp 10650 10652
imp 873 10653
all 10654
all 10655
all 10656
spec 930 8748 942
spec 10657 9648 10658
spec 10648 1 10659
spec 10643 8748 10660
spec 10638 101 10661
mp 812 10662 948
+ 8747 9647
= 10664 8747
+ 8929 9822
= 10666 8929
imp 3735 10667
imp 812 10668
= 3736 8
= 3739 868
imp 10670 10671
imp 812 10672
all 10673
= 3746 382
imp 3744 10675
imp 873 10676
all 10677
all 10678
+ 885 101
= 10680 8
+ 1198 914
= 10682 382
imp 10681 10683
imp 873 10684
all 10685
all 10686
all 10687
spec 930 8747 942
spec 10688 9647 10689
spec 10679 1 10690
spec 10674 8747 10691
spec 10669 116 10692
mp 812 10693 948
+ 8746 9361
= 10695 8746
+ 8970 9861
= 10697 8970
imp 3777 10698
imp 812 10699
= 3778 8
= 3780 868
imp 10701 10702
imp 812 10703
all 10704
= 3786 382
imp 3785 10706
imp 873 10707
all 10708
all 10709
+ 884 101
= 10711 8
+ 1244 914
= 10713 382
imp 10712 10714
imp 873 10715
all 10716
all 10717
all 10718
spec 930 8746 942
spec 10719 9361 10720
spec 10710 1 10721
spec 10705 8746 10722
spec 10700 297 10723
mp 812 10724 948
spec 3818 473 3839
mp 812 10726 948
mp 1106 10727 1173
mp 10696 10725 10728
mp 10665 10694 10729
mp 10633 10663 10730
mp 10601 10631 10731
mp 10569 10599 10732
mp 10537 10567 10733
= 20 10534
= 101 0
+ 3472 0
= 1774 10737
imp 10736 10738
imp 3875 10739
= 3468 11
imp 4479 10741
imp 3859 10742
all 10743
spec 3870 20 3871
spec 10744 9077 10745
spec 10740 10534 10746
mp 9330 10747 10526
= 0 4295
= 4295 0
spec 6 20 542
+ 1 10533
= 4499 5
= 4294 0
+ 1 10532
= 4503 5
= 4293 0
+ 20 1
add0 20
law 10759
+ 20 10531
= 4510 102
= 4292 0
+ 1 9648
= 4514 5
refl 10764
law 10766
subst 10765 9648 1 9988 10767
= 4292 9992
refl 10531
law 10770
subst 10769 787 1 2774 10771
subst 10763 10764 811 10768 10772
subst 10763 811 1 3277 10773
refl 10761
law 10775
subst 10762 10531 1 10774 10776
+ 0 4292
= 4293 10778
spec 56 20 542
refl 10532
law 10781
subst 10779 8729 20 10780 10782
subst 10757 10761 10758 10777 10783
subst 10757 10758 20 10760 10784
refl 10755
law 10786
subst 10756 10532 20 10785 10787
+ 0 4293
= 4294 10789
refl 10533
law 10791
subst 10790 770 1 2796 10792
subst 10754 10755 606 10788 10793
subst 10754 606 20 10751 10794
refl 10752
law 10796
subst 10753 10533 20 10795 10797
+ 0 4294
= 4295 10799
refl 10534
law 10801
subst 10800 51 1 2807 10802
subst 10750 10752 606 10798 10803
subst 10750 606 20 10751 10804
subst 10749 10534 20 10805 10802
mp 10735 10748 10806
subst 10530 10535 8752 10734 10807
spec 464 20 542
subst 9043 3865 8752 10808 10809
mp 9040 10529 10810
subst 8738 8753 8736 9039 10811
refl 8719
law 10813
subst 8737 8719 8736 10812 10814
+ 466 10531
+ 770 10816
+ 51 10817
+ 8736 10818
+ 8735 10817
= 10820 8735
+ 8762 6447
= 10822 8762
+ 51 6447
+ 8767 10824
= 10825 8767
imp 10823 10826
imp 812 10827
+ 846 523
+ 813 10829
+ 774 10830
+ 773 10831
+ 772 10832
+ 787 10833
+ 10834 6454
= 10835 8
+ 51 10834
+ 10837 6512
= 10838 868
imp 10836 10839
imp 812 10840
all 10841
+ 874 523
+ 846 10843
+ 813 10844
+ 774 10845
+ 773 10846
+ 796 10847
+ 10848 6464
= 10849 8
+ 51 10848
+ 10851 6519
= 10852 382
imp 10850 10853
imp 873 10854
all 10855
all 10856
+ 901 523
+ 874 10858
+ 846 10859
+ 813 10860
+ 774 10861
+ 797 10862
+ 10863 101
= 10864 8
+ 51 10863
+ 10866 914
= 10867 382
imp 10865 10868
imp 873 10869
all 10870
all 10871
all 10872
spec 930 8735 942
spec 10873 10817 10874
spec 10857 1 10875
spec 10842 8735 10876
spec 10828 0 10877
mp 812 10878 948
+ 8734 10816
= 10880 8734
+ 8761 6446
= 10882 8761
+ 51 6446
+ 8808 10884
= 10885 8808
imp 10883 10886
imp 812 10887
+ 10833 6453
= 10889 8
+ 51 10833
+ 10891 6554
= 10892 868
imp 10890 10893
imp 812 10894
all 10895
+ 10847 6463
= 10897 8
+ 51 10847
+ 10899 6561
= 10900 382
imp 10898 10901
imp 873 10902
all 10903
all 10904
+ 10862 101
= 10906 8
+ 51 10862
+ 10908 914
= 10909 382
imp 10907 10910
imp 873 10911
all 10912
all 10913
all 10914
spec 930 8734 942
spec 10915 10816 10916
spec 10905 1 10917
spec 10896 8734 10918
spec 10888 8 10919
mp 812 10920 948
+ 8733 10531
= 10922 8733
+ 8760 4292
= 10924 8760
+ 51 4292
+ 8849 10926
= 10927 8849
imp 10925 10928
imp 1106 10929
+ 10832 4300
= 10931 8
+ 55 10832
+ 10933 6596
= 10934 1060
imp 10932 10935
imp 1106 10936
all 10937
+ 10846 4311
= 10939 8
+ 55 10846
+ 10941 6603
= 10942 382
imp 10940 10943
imp 1125 10944
all 10945
all 10946
+ 10861 101
= 10948 8
+ 55 10861
+ 10950 914
= 10951 382
imp 10949 10952
imp 1125 10953
all 10954
all 10955
all 10956
spec 1154 8733 1167
spec 10957 10531 10958
spec 10947 54 10959
spec 10938 8733 10960
spec 10930 20 10961
mp 1106 10962 1173
+ 8732 9648
= 10964 8732
+ 8759 3474
= 10966 8759
+ 8890 10634
= 10968 8890
imp 10967 10969
imp 1106 10970
+ 10831 3486
= 10972 8
+ 55 10831
+ 10974 4442
= 10975 1060
imp 10973 10976
imp 1106 10977
all 10978
+ 10845 3502
= 10980 8
+ 55 10845
+ 10982 4447
= 10983 382
imp 10981 10984
imp 1125 10985
all 10986
all 10987
+ 10860 101
= 10989 8
+ 55 10860
+ 10991 914
= 10992 382
imp 10990 10993
imp 1125 10994
all 10995
all 10996
all 10997
spec 1154 8732 1167
spec 10998 9648 10999
spec 10988 54 11000
spec 10979 8732 11001
spec 10971 101 11002
mp 1106 11003 1173
+ 8731 9647
= 11005 8731
+ 8758 2821
= 11007 8758
+ 8931 9822
= 11009 8931
imp 11008 11010
imp 1106 11011
+ 10830 2836
= 11013 8
+ 55 10830
+ 11015 3738
= 11016 1060
imp 11014 11017
imp 1106 11018
all 11019
+ 10844 2855
= 11021 8
+ 55 10844
+ 11023 3745
= 11024 382
imp 11022 11025
imp 1125 11026
all 11027
all 11028
+ 10859 101
= 11030 8
+ 55 10859
+ 11032 914
= 11033 382
imp 11031 11034
imp 1125 11035
all 11036
all 11037
all 11038
spec 1154 8731 1167
spec 11039 9647 11040
spec 11029 54 11041
spec 11020 8731 11042
spec 11012 116 11043
mp 1106 11044 1173
+ 8730 9361
= 11046 8730
+ 8757 2275
= 11048 8757
+ 8972 9861
= 11050 8972
imp 11049 11051
imp 1106 11052
+ 10829 2292
= 11054 8
+ 55 10829
+ 11056 3144
= 11057 1060
imp 11055 11058
imp 1106 11059
all 11060
+ 10843 2313
= 11062 8
+ 55 10843
+ 11064 3151
= 11065 382
imp 11063 11066
imp 1125 11067
all 11068
all 11069
+ 10858 101
= 11071 8
+ 55 10858
+ 11073 914
= 11074 382
imp 11072 11075
imp 1125 11076
all 11077
all 11078
all 11079
spec 1154 8730 1167
spec 11080 9361 11081
spec 11070 54 11082
spec 11061 8730 11083
spec 11053 297 11084
mp 1106 11085 1173
+ 9007 2642
= 11087 9007
imp 1270 11088
imp 1106 11089
= 11087 1060
imp 5540 11091
imp 1106 11092
all 11093
= 11087 382
imp 5540 11095
imp 1125 11096
all 11097
all 11098
+ 9007 914
= 11100 382
imp 1292 11101
imp 1125 11102
all 11103
all 11104
all 11105
spec 1154 523 1167
spec 11106 1 11107
spec 11099 54 11108
spec 11094 523 11109
spec 11090 473 11110
mp 1106 11111 1173
mp 1270 11112 1327
mp 11047 11086 11113
mp 11006 11045 11114
mp 10965 11004 11115
mp 10923 10963 11116
mp 10881 10921 11117
mp 10821 10879 11118
= 1 10818
= 8720 8736
+ 770 8762
= 8649 11122
+ 11122 0
= 8727 11124
imp 6770 11125
imp 11123 11126
= 8677 8
+ 8677 1
= 11129 11
imp 6770 11130
imp 11128 11131
all 11132
= 8702 8
+ 8702 20
= 11135 11
imp 340 11136
imp 11134 11137
all 11138
all 11139
spec 462 8720 542
spec 11140 1 11141
spec 11133 8736 11142
spec 11127 10818 11143
= 8649 0
+ 54 8658
+ 54 8648
= 11147 0
+ 8729 8742
+ 770 11149
+ 51 11150
+ 9077 11151
+ 9076 11150
= 11153 8735
+ 771 1381
+ 466 11155
+ 3471 11156
= 11157 8762
+ 51 11156
+ 9087 11159
= 11160 8767
imp 11158 11161
imp 812 11162
+ 772 1399
+ 787 11164
+ 3484 11165
= 11166 8
+ 51 11165
+ 3561 11168
= 11169 868
imp 11167 11170
imp 812 11171
all 11172
+ 773 1420
+ 796 11174
+ 3500 11175
= 11176 8
+ 51 11175
+ 3569 11178
= 11179 382
imp 11177 11180
imp 873 11181
all 11182
all 11183
spec 10561 11150 10562
spec 11184 1 11185
spec 11173 8735 11186
spec 11163 0 11187
mp 812 11188 948
+ 9075 11149
= 11190 8734
+ 3470 11155
= 11192 8761
+ 51 11155
+ 9139 11194
= 11195 8808
imp 11193 11196
imp 812 11197
+ 3483 11164
= 11199 8
+ 51 11164
+ 3606 11201
= 11202 868
imp 11200 11203
imp 812 11204
all 11205
+ 3499 11174
= 11207 8
+ 51 11174
+ 3614 11209
= 11210 382
imp 11208 11211
imp 873 11212
all 11213
all 11214
spec 10593 11149 10594
spec 11215 1 11216
spec 11206 8734 11217
spec 11198 8 11218
mp 812 11219 948
+ 8749 8742
= 11221 8733
+ 803 1381
= 11223 8760
+ 55 1381
+ 9182 11225
= 11226 8849
imp 11224 11227
imp 1045 11228
+ 826 1399
= 11230 8
+ 55 1399
+ 3651 11232
= 11233 1060
imp 11231 11234
imp 1045 11235
all 11236
+ 859 1420
= 11238 8
+ 55 1420
+ 3659 11240
= 11241 382
imp 11239 11242
imp 1065 11243
all 11244
all 11245
spec 10625 8742 10626
spec 11246 54 11247
spec 11237 8733 11248
spec 11229 20 11249
mp 1045 11250 1101
+ 8748 8741
= 11252 8732
+ 802 1380
= 11254 8759
+ 8888 8887
= 11256 8890
imp 11255 11257
imp 1045 11258
+ 825 1398
= 11260 8
+ 1110 1625
= 11262 1060
imp 11261 11263
imp 1045 11264
all 11265
+ 858 1419
= 11267 8
+ 1119 1633
= 11269 382
imp 11268 11270
imp 1065 11271
all 11272
all 11273
+ 1129 1079
= 11275 382
imp 10650 11276
imp 1065 11277
all 11278
all 11279
all 11280
spec 1094 8748 1095
spec 11281 8741 11282
spec 11274 54 11283
spec 11266 8732 11284
spec 11259 101 11285
mp 1045 11286 1101
+ 8747 8740
= 11288 8731
+ 801 1379
= 11290 8758
+ 8929 8928
= 11292 8931
imp 11291 11293
imp 1045 11294
+ 824 1397
= 11296 8
+ 1180 1670
= 11298 1060
imp 11297 11299
imp 1045 11300
all 11301
+ 857 1418
= 11303 8
+ 1189 1678
= 11305 382
imp 11304 11306
imp 1065 11307
all 11308
all 11309
+ 1198 1079
= 11311 382
imp 10681 11312
imp 1065 11313
all 11314
all 11315
all 11316
spec 1094 8747 1095
spec 11317 8740 11318
spec 11310 54 11319
spec 11302 8731 11320
spec 11295 116 11321
mp 1045 11322 1101
+ 8746 8739
= 11324 8730
+ 800 1378
= 11326 8757
+ 8970 8969
= 11328 8972
imp 11327 11329
imp 1045 11330
+ 823 1396
= 11332 8
+ 1226 1715
= 11334 1060
imp 11333 11335
imp 1045 11336
all 11337
+ 856 1417
= 11339 8
+ 1235 1723
= 11341 382
imp 11340 11342
imp 1065 11343
all 11344
all 11345
+ 1244 1079
= 11347 382
imp 10712 11348
imp 1065 11349
all 11350
all 11351
all 11352
spec 1094 8746 1095
spec 11353 8739 11354
spec 11346 54 11355
spec 11338 8730 11356
spec 11331 297 11357
mp 1045 11358 1101
+ 1273 1758
= 11360 9007
imp 1757 11361
imp 1045 11362
= 11360 1060
imp 1763 11364
imp 1045 11365
all 11366
= 11360 382
imp 1763 11368
imp 1065 11369
all 11370
all 11371
+ 1273 1079
= 11373 382
imp 1775 11374
imp 1065 11375
all 11376
all 11377
all 11378
spec 1094 54 1095
spec 11379 54 11380
spec 11372 54 11381
spec 11367 523 11382
spec 11363 473 11383
mp 1045 11384 1101
mp 1757 11385 1805
mp 11325 11359 11386
mp 11289 11323 11387
mp 11253 11287 11388
mp 11222 11251 11389
mp 11191 11220 11390
mp 11154 11189 11391
= 8658 11151
= 8648 0
= 11147 10737
imp 11394 11395
imp 3875 11396
= 8676 0
+ 54 8676
= 11399 11
imp 11398 11400
imp 3859 11401
all 11402
spec 3870 8658 3871
spec 11403 9077 11404
spec 11397 11151 11405
mp 9330 11406 10526
+ 787 8741
+ 8729 11408
+ 770 11409
+ 51 11410
+ 11411 9652
+ 11410 9651
= 11413 11150
+ 7425 3477
= 11415 11156
+ 51 7425
+ 11417 9662
= 11418 11159
imp 11416 11419
imp 812 11420
+ 7433 3489
= 11422 8
+ 7491 3562
= 11424 868
imp 11423 11425
imp 812 11426
all 11427
+ 7444 3505
= 11429 8
+ 7498 3570
= 11431 382
imp 11430 11432
imp 873 11433
all 11434
all 11435
+ 7456 101
= 11437 8
+ 7506 914
= 11439 382
imp 11438 11440
imp 873 11441
all 11442
all 11443
all 11444
spec 930 11410 942
spec 11445 9651 11446
spec 11436 1 11447
spec 11428 11150 11448
spec 11421 0 11449
mp 812 11450 948
+ 11409 9650
= 11452 11149
+ 7424 3476
= 11454 11155
+ 51 7424
+ 11456 9702
= 11457 11194
imp 11455 11458
imp 812 11459
+ 7432 3488
= 11461 8
+ 7533 3607
= 11463 868
imp 11462 11464
imp 812 11465
all 11466
+ 7443 3504
= 11468 8
+ 7540 3615
= 11470 382
imp 11469 11471
imp 873 11472
all 11473
all 11474
+ 7455 101
= 11476 8
+ 7548 914
= 11478 382
imp 11477 11479
imp 873 11480
all 11481
all 11482
all 11483
spec 930 11409 942
spec 11484 9650 11485
spec 11475 1 11486
spec 11467 11149 11487
spec 11460 8 11488
mp 812 11489 948
+ 11408 9649
= 11491 8742
+ 7423 3475
= 11493 1381
+ 55 7423
+ 11495 9742
= 11496 11225
imp 11494 11497
imp 1106 11498
+ 7431 3487
= 11500 8
+ 7575 3652
= 11502 1060
imp 11501 11503
imp 1106 11504
all 11505
+ 7442 3503
= 11507 8
+ 7582 3660
= 11509 382
imp 11508 11510
imp 1125 11511
all 11512
all 11513
+ 7454 101
= 11515 8
+ 7590 914
= 11517 382
imp 11516 11518
imp 1125 11519
all 11520
all 11521
all 11522
spec 1154 11408 1167
spec 11523 9649 11524
spec 11514 54 11525
spec 11506 8742 11526
spec 11499 20 11527
mp 1106 11528 1173
+ 8741 9648
= 11530 8741
+ 1380 3474
= 11532 1380
+ 51 1380
+ 11534 9782
= 11535 8887
imp 11533 11536
imp 1045 11537
+ 1398 3486
= 11539 8
+ 7613 3696
= 11541 1060
imp 11540 11542
imp 1045 11543
all 11544
+ 1419 3502
= 11546 8
+ 7618 3703
= 11548 382
imp 11547 11549
imp 1065 11550
all 11551
all 11552
+ 7624 1079
= 11554 382
imp 8910 11555
imp 1065 11556
all 11557
all 11558
all 11559
spec 1094 8741 1095
spec 11560 9648 11561
spec 11553 54 11562
spec 11545 8741 11563
spec 11538 101 11564
mp 1045 11565 1101
+ 8740 9647
= 11567 8740
+ 1379 2821
= 11569 1379
+ 8928 9822
= 11571 8928
imp 11570 11572
imp 1106 11573
+ 1397 2836
= 11575 8
+ 1670 3738
= 11577 1060
imp 11576 11578
imp 1106 11579
all 11580
+ 1418 2855
= 11582 8
+ 1678 3745
= 11584 382
imp 11583 11585
imp 1125 11586
all 11587
all 11588
spec 8958 9647 8959
spec 11589 54 11590
spec 11581 8740 11591
spec 11574 116 11592
mp 1106 11593 1173
+ 8739 9361
= 11595 8739
+ 1378 2275
= 11597 1378
+ 8969 9861
= 11599 8969
imp 11598 11600
imp 1106 11601
+ 1396 2292
= 11603 8
+ 1715 3144
= 11605 1060
imp 11604 11606
imp 1106 11607
all 11608
+ 1417 2313
= 11610 8
+ 1723 3151
= 11612 382
imp 11611 11613
imp 1125 11614
all 11615
all 11616
spec 8999 9361 9000
spec 11617 54 11618
spec 11609 8739 11619
spec 11602 297 11620
mp 1106 11621 1173
+ 1758 2642
= 11623 1758
imp 1106 11624
imp 1106 11625
= 11623 1060
imp 3819 11627
imp 1106 11628
all 11629
= 11623 382
imp 3819 11631
imp 1125 11632
all 11633
all 11634
spec 9026 1 9027
spec 11635 54 11636
spec 11630 54 11637
spec 11626 473 11638
mp 1106 11639 1173
mp 1106 11640 1173
mp 11596 11622 11641
mp 11568 11594 11642
mp 11531 11566 11643
mp 11492 11529 11644
mp 11453 11490 11645
mp 11414 11451 11646
= 614 9652
= 8657 11411
= 8647 7426
+ 7426 0
= 8648 11651
imp 8623 11652
imp 11650 11653
= 8675 8
= 8676 11
imp 657 11656
imp 11655 11657
all 11658
= 8700 8
+ 8700 20
= 11661 11
imp 340 11662
imp 11660 11663
all 11664
all 11665
spec 462 8657 542
spec 11666 614 11667
spec 11659 11411 11668
spec 11654 9652 11669
= 8647 0
+ 466 11408
+ 770 11672
+ 51 11673
+ 11674 10534
+ 11673 10533
= 11676 11410
+ 787 7423
+ 466 11678
+ 11679 4294
= 11680 7425
+ 51 11679
+ 11682 10538
= 11683 11417
imp 11681 11684
imp 812 11685
+ 796 7431
+ 787 11687
+ 11688 4302
= 11689 8
+ 51 11688
+ 11691 4345
= 11692 868
imp 11690 11693
imp 812 11694
all 11695
+ 797 7442
+ 796 11697
+ 11698 4313
= 11699 8
+ 51 11698
+ 11701 4352
= 11702 382
imp 11700 11703
imp 873 11704
all 11705
all 11706
+ 798 7454
+ 797 11708
+ 11709 101
= 11710 8
+ 51 11709
+ 11712 914
= 11713 382
imp 11711 11714
imp 873 11715
all 11716
all 11717
all 11718
spec 930 11673 942
spec 11719 10533 11720
spec 11707 1 11721
spec 11696 11410 11722
spec 11686 0 11723
mp 812 11724 948
+ 11672 10532
= 11726 11409
+ 11678 4293
= 11728 7424
+ 51 11678
+ 11730 10570
= 11731 11456
imp 11729 11732
imp 812 11733
+ 11687 4301
= 11735 8
+ 51 11687
+ 11737 4376
= 11738 868
imp 11736 11739
imp 812 11740
all 11741
+ 11697 4312
= 11743 8
+ 51 11697
+ 11745 4383
= 11746 382
imp 11744 11747
imp 873 11748
all 11749
all 11750
+ 11708 101
= 11752 8
+ 51 11708
+ 11754 914
= 11755 382
imp 11753 11756
imp 873 11757
all 11758
all 11759
all 11760
spec 930 11672 942
spec 11761 10532 11762
spec 11751 1 11763
spec 11742 11409 11764
spec 11734 8 11765
mp 812 11766 948
+ 11408 10531
= 11768 11408
+ 7423 4292
= 11770 7423
+ 51 7423
+ 11772 10602
= 11773 11495
imp 11771 11774
imp 1045 11775
+ 7431 4300
= 11777 8
+ 51 7431
+ 11779 4407
= 11780 1060
imp 11778 11781
imp 1045 11782
all 11783
+ 7442 4311
= 11785 8
+ 51 7442
+ 11787 4414
= 11788 382
imp 11786 11789
imp 1065 11790
all 11791
all 11792
+ 51 7454
+ 11794 1079
= 11795 382
imp 11516 11796
imp 1065 11797
all 11798
all 11799
all 11800
spec 1094 11408 1095
spec 11801 10531 11802
spec 11793 54 11803
spec 11784 11408 11804
spec 11776 20 11805
mp 1045 11806 1101
+ 11534 10634
= 11808 11534
imp 11533 11809
imp 812 11810
+ 7613 4442
= 11812 868
imp 11540 11813
imp 812 11814
all 11815
+ 7618 4447
= 11817 382
imp 11547 11818
imp 873 11819
all 11820
all 11821
+ 7624 914
= 11823 382
imp 8910 11824
imp 873 11825
all 11826
all 11827
all 11828
spec 930 8741 942
spec 11829 9648 11830
spec 11822 1 11831
spec 11816 8741 11832
spec 11811 101 11833
mp 812 11834 948
mp 11531 11835 11643
mp 11769 11807 11836
mp 11727 11767 11837
mp 11677 11725 11838
= 8656 11674
+ 770 11679
= 8646 11841
+ 11841 0
= 8647 11843
imp 10736 11844
imp 11842 11845
= 8674 8
= 8675 11
imp 4479 11848
imp 11847 11849
all 11850
= 8699 8
+ 8699 20
= 11853 11
imp 340 11854
imp 11852 11855
all 11856
all 11857
spec 462 8656 542
spec 11858 20 11859
spec 11851 11674 11860
spec 11846 10534 11861
= 8646 0
+ 797 8739
+ 796 11864
+ 787 11865
+ 466 11866
+ 770 11867
+ 51 11868
+ 9367 11869
+ 9366 11868
= 11871 11673
+ 2280 1390
= 11873 11679
+ 51 1390
+ 9377 11875
= 11876 11682
imp 11874 11877
imp 812 11878
+ 2297 1407
= 11880 8
+ 2379 1491
= 11882 868
imp 11881 11883
imp 812 11884
all 11885
+ 2318 1428
= 11887 8
+ 2387 1499
= 11889 382
imp 11888 11890
imp 873 11891
all 11892
all 11893
+ 2340 101
= 11895 8
+ 2396 914
= 11897 382
imp 11896 11898
imp 873 11899
all 11900
all 11901
all 11902
spec 930 9366 942
spec 11903 11868 11904
spec 11894 1 11905
spec 11886 11673 11906
spec 11879 0 11907
mp 812 11908 948
+ 9365 11867
= 11910 11672
+ 2279 1389
= 11912 11678
+ 51 1389
+ 9429 11914
= 11915 11730
imp 11913 11916
imp 812 11917
+ 2296 1406
= 11919 8
+ 2424 1536
= 11921 868
imp 11920 11922
imp 812 11923
all 11924
+ 2317 1427
= 11926 8
+ 2432 1544
= 11928 382
imp 11927 11929
imp 873 11930
all 11931
all 11932
+ 2339 101
= 11934 8
+ 2441 914
= 11936 382
imp 11935 11937
imp 873 11938
all 11939
all 11940
all 11941
spec 930 9365 942
spec 11942 11867 11943
spec 11933 1 11944
spec 11925 11672 11945
spec 11918 8 11946
mp 812 11947 948
+ 9364 11866
= 11949 11408
+ 2278 1388
= 11951 7423
+ 51 1388
+ 9472 11953
= 11954 11772
imp 11952 11955
imp 812 11956
+ 2295 1405
= 11958 8
+ 2469 1581
= 11960 868
imp 11959 11961
imp 812 11962
all 11963
+ 2316 1426
= 11965 8
+ 2477 1589
= 11967 382
imp 11966 11968
imp 873 11969
all 11970
all 11971
+ 2338 101
= 11973 8
+ 2486 914
= 11975 382
imp 11974 11976
imp 873 11977
all 11978
all 11979
all 11980
spec 930 9364 942
spec 11981 11866 11982
spec 11972 1 11983
spec 11964 11408 11984
spec 11957 20 11985
mp 812 11986 948
+ 9363 11865
= 11988 8741
+ 2277 1387
= 11990 1380
+ 51 1387
+ 9513 11992
= 11993 11534
imp 11991 11994
imp 812 11995
+ 2294 1404
= 11997 8
+ 2514 1626
= 11999 868
imp 11998 12000
imp 812 12001
all 12002
+ 2315 1425
= 12004 8
+ 2522 1634
= 12006 382
imp 12005 12007
imp 873 12008
all 12009
all 12010
+ 2337 101
= 12012 8
+ 2531 914
= 12014 382
imp 12013 12015
imp 873 12016
all 12017
all 12018
all 12019
spec 930 9363 942
spec 12020 11865 12021
spec 12011 1 12022
spec 12003 8741 12023
spec 11996 101 12024
mp 812 12025 948
+ 9362 11864
= 12027 8740
+ 51 1386
+ 9551 12029
= 12030 8928
imp 6329 12031
imp 1106 12032
= 6330 8
+ 2559 1671
= 12035 1060
imp 12034 12036
imp 1106 12037
all 12038
+ 2567 1679
= 12040 382
imp 6337 12041
imp 1125 12042
all 12043
all 12044
+ 2576 914
= 12046 382
imp 10282 12047
imp 1125 12048
all 12049
all 12050
all 12051
spec 1154 9362 1167
spec 12052 11864 12053
spec 12045 54 12054
spec 12039 8740 12055
spec 12033 116 12056
mp 1106 12057 1173
+ 9361 8739
= 12059 8739
+ 51 1378
+ 9584 12061
= 12062 8969
imp 6365 12063
imp 1106 12064
= 6366 8
= 6368 1060
imp 12066 12067
imp 1106 12068
all 12069
= 6374 382
imp 6373 12071
imp 1125 12072
all 12073
all 12074
spec 10318 8739 10319
spec 12075 54 12076
spec 12070 8739 12077
spec 12065 297 12078
mp 1106 12079 1173
spec 6395 473 6415
mp 1045 12081 1101
mp 1045 12082 1101
mp 12060 12080 12083
mp 12028 12058 12084
mp 11989 12026 12085
mp 11950 11987 12086
mp 11911 11948 12087
mp 11872 11909 12088
= 608 11869
= 8655 9367
= 8645 2281
= 617 0
+ 2281 0
= 8646 12094
imp 12093 12095
imp 12092 12096
= 8673 8
= 8674 11
imp 1819 12099
imp 12098 12100
all 12101
= 8698 8
+ 8698 20
= 12104 11
imp 340 12105
imp 12103 12106
all 12107
all 12108
spec 462 8655 542
spec 12109 608 12110
spec 12102 9367 12111
spec 12097 11869 12112
= 8645 0
+ 10129 10124
+ 10128 10123
= 12116 9366
+ 2825 2818
= 12118 2280
+ 10134 10133
= 12120 9377
imp 12119 12121
imp 812 12122
+ 2840 2834
= 12124 8
+ 2920 2919
= 12126 868
imp 12125 12127
imp 812 12128
all 12129
+ 2859 2853
= 12131 8
+ 2928 2927
= 12133 382
imp 12132 12134
imp 873 12135
all 12136
all 12137
+ 2879 101
= 12139 8
+ 2937 914
= 12141 382
imp 12140 12142
imp 873 12143
all 12144
all 12145
all 12146
spec 930 10128 942
spec 12147 10123 12148
spec 12138 1 12149
spec 12130 9366 12150
spec 12123 0 12151
mp 812 12152 948
+ 10127 10122
= 12154 9365
+ 2824 2817
= 12156 2279
+ 10167 10166
= 12158 9429
imp 12157 12159
imp 812 12160
+ 2839 2833
= 12162 8
+ 2965 2964
= 12164 868
imp 12163 12165
imp 812 12166
all 12167
+ 2858 2852
= 12169 8
+ 2973 2972
= 12171 382
imp 12170 12172
imp 873 12173
all 12174
all 12175
+ 2878 101
= 12177 8
+ 2982 914
= 12179 382
imp 12178 12180
imp 873 12181
all 12182
all 12183
all 12184
spec 930 10127 942
spec 12185 10122 12186
spec 12176 1 12187
spec 12168 9365 12188
spec 12161 8 12189
mp 812 12190 948
+ 10126 10121
= 12192 9364
+ 2823 2816
= 12194 2278
+ 10200 10199
= 12196 9472
imp 12195 12197
imp 812 12198
+ 2838 2832
= 12200 8
+ 3010 3009
= 12202 868
imp 12201 12203
imp 812 12204
all 12205
+ 2857 2851
= 12207 8
+ 3018 3017
= 12209 382
imp 12208 12210
imp 873 12211
all 12212
all 12213
+ 2877 101
= 12215 8
+ 3027 914
= 12217 382
imp 12216 12218
imp 873 12219
all 12220
all 12221
all 12222
spec 930 10126 942
spec 12223 10121 12224
spec 12214 1 12225
spec 12206 9364 12226
spec 12199 20 12227
mp 812 12228 948
+ 10125 10120
= 12230 9363
+ 2822 2815
= 12232 2277
+ 10233 10232
= 12234 9513
imp 12233 12235
imp 812 12236
+ 2837 2831
= 12238 8
+ 3055 3054
= 12240 868
imp 12239 12241
imp 812 12242
all 12243
+ 2856 2850
= 12245 8
+ 3063 3062
= 12247 382
imp 12246 12248
imp 873 12249
all 12250
all 12251
+ 2876 101
= 12253 8
+ 3072 914
= 12255 382
imp 12254 12256
imp 873 12257
all 12258
all 12259
all 12260
spec 930 10125 942
spec 12261 10120 12262
spec 12252 1 12263
spec 12244 9363 12264
spec 12237 101 12265
mp 812 12266 948
+ 9647 9362
= 12268 9362
+ 2821 2276
= 12270 2276
+ 10266 10265
= 12272 9551
imp 12271 12273
imp 1106 12274
+ 2836 2293
= 12276 8
+ 3100 3099
= 12278 1060
imp 12277 12279
imp 1106 12280
all 12281
+ 2855 2314
= 12283 8
+ 3108 3107
= 12285 382
imp 12284 12286
imp 1125 12287
all 12288
all 12289
+ 3117 914
= 12291 382
imp 9843 12292
imp 1125 12293
all 12294
all 12295
all 12296
spec 1154 9647 1167
spec 12297 9362 12298
spec 12290 54 12299
spec 12282 9362 12300
spec 12275 116 12301
mp 1106 12302 1173
+ 9861 9584
= 12304 9584
imp 3141 12305
imp 1045 12306
+ 3144 2604
= 12308 1060
imp 10302 12309
imp 1045 12310
all 12311
+ 3151 2612
= 12313 382
imp 3150 12314
imp 1065 12315
all 12316
all 12317
+ 3159 1079
= 12319 382
imp 9882 12320
imp 1065 12321
all 12322
all 12323
all 12324
spec 1094 9361 1095
spec 12325 9361 12326
spec 12318 54 12327
spec 12312 9361 12328
spec 12307 297 12329
mp 1045 12330 1101
mp 10297 12331 10327
mp 12269 12303 12332
mp 12231 12267 12333
mp 12193 12229 12334
mp 12155 12191 12335
mp 12117 12153 12336
= 297 2826
+ 2826 0
= 8645 12339
imp 3220 12340
imp 12338 12341
= 8673 11
imp 3226 12343
imp 9933 12344
all 12345
+ 616 20
= 12347 11
imp 340 12348
imp 10341 12349
all 12350
all 12351
spec 462 116 542
spec 12352 297 12353
spec 12346 10129 12354
spec 12342 10124 12355
mp 10334 12356 10501
mp 10335 12357 10434
subst 12114 12115 9367 12337 12358
mp 12091 12113 12359
+ 9656 9077
+ 9655 9076
= 12362 11868
+ 9663 9087
= 12364 11875
imp 4093 12365
imp 812 12366
= 4094 8
= 4096 868
imp 12368 12369
imp 812 12370
all 12371
= 4102 382
imp 4101 12373
imp 873 12374
all 12375
all 12376
+ 2333 101
= 12378 8
+ 2395 914
= 12380 382
imp 12379 12381
imp 873 12382
all 12383
all 12384
all 12385
spec 930 9655 942
spec 12386 9076 12387
spec 12377 1 12388
spec 12372 11868 12389
spec 12367 0 12390
mp 812 12391 948
+ 9654 9075
= 12393 11867
+ 9703 9139
= 12395 11914
imp 4121 12396
imp 812 12397
= 4122 8
= 4124 868
imp 12399 12400
imp 812 12401
all 12402
= 4130 382
imp 4129 12404
imp 873 12405
all 12406
all 12407
+ 2332 101
= 12409 8
+ 2440 914
= 12411 382
imp 12410 12412
imp 873 12413
all 12414
all 12415
all 12416
spec 930 9654 942
spec 12417 9075 12418
spec 12408 1 12419
spec 12403 11867 12420
spec 12398 8 12421
mp 812 12422 948
+ 9653 8749
= 12424 11866
+ 9743 9182
= 12426 11953
imp 4149 12427
imp 812 12428
= 4150 8
= 4152 868
imp 12430 12431
imp 812 12432
all 12433
= 4158 382
imp 4157 12435
imp 873 12436
all 12437
all 12438
+ 2331 101
= 12440 8
+ 2485 914
= 12442 382
imp 12441 12443
imp 873 12444
all 12445
all 12446
all 12447
spec 930 9653 942
spec 12448 8749 12449
spec 12439 1 12450
spec 12434 11866 12451
spec 12429 20 12452
mp 812 12453 948
+ 9356 8748
= 12455 11865
+ 9783 8888
= 12457 11992
imp 4177 12458
imp 812 12459
= 4178 8
= 4180 868
imp 12461 12462
imp 812 12463
all 12464
= 4186 382
imp 4185 12466
imp 873 12467
all 12468
all 12469
+ 2530 914
= 12471 382
imp 9533 12472
imp 873 12473
all 12474
all 12475
all 12476
spec 930 9356 942
spec 12477 8748 12478
spec 12470 1 12479
spec 12465 11865 12480
spec 12460 101 12481
mp 812 12482 948
+ 9355 8747
= 12484 11864
+ 9550 8929
= 12486 12029
imp 4205 12487
imp 812 12488
= 4206 8
= 4208 868
imp 12490 12491
imp 812 12492
all 12493
= 4214 382
imp 4213 12495
imp 873 12496
all 12497
all 12498
+ 2575 914
= 12500 382
imp 9567 12501
imp 873 12502
all 12503
all 12504
all 12505
spec 930 9355 942
spec 12506 8747 12507
spec 12499 1 12508
spec 12494 11864 12509
spec 12489 116 12510
mp 812 12511 948
+ 9583 8970
= 12513 12061
imp 2164 12514
imp 812 12515
= 4240 868
imp 9296 12517
imp 812 12518
all 12519
= 4244 382
imp 2173 12521
imp 873 12522
all 12523
all 12524
+ 2620 914
= 12526 382
imp 9307 12527
imp 873 12528
all 12529
all 12530
all 12531
spec 930 9068 942
spec 12532 8746 12533
spec 12525 1 12534
spec 12520 8739 12535
spec 12516 297 12536
mp 812 12537 948
mp 9290 12538 9323
mp 12485 12512 12539
mp 12456 12483 12540
mp 12425 12454 12541
mp 12394 12423 12542
mp 12363 12392 12543
= 616 2273
+ 2273 0
= 617 12546
imp 3876 12547
imp 12545 12548
= 631 11
imp 3876 12550
imp 3225 12551
all 12552
spec 3236 54 3237
spec 12553 9656 12554
spec 12549 9077 12555
mp 9921 12556 10116
mp 9330 12557 10526
subst 12093 12361 11869 12544 12558
mp 12090 12360 12559
subst 11863 11870 11674 12089 12560
mp 11840 11862 12561
mp 10735 12562 10806
subst 11671 11675 11411 11839 12563
mp 11649 11670 12564
+ 10818 9652
+ 10817 9651
= 12567 9651
+ 10824 9662
= 12569 9662
imp 6509 12570
imp 812 12571
= 6510 8
= 6513 868
imp 12573 12574
imp 812 12575
all 12576
= 6520 382
imp 6518 12578
imp 873 12579
all 12580
all 12581
+ 6475 101
= 12583 8
+ 6527 914
= 12585 382
imp 12584 12586
imp 873 12587
all 12588
all 12589
all 12590
spec 930 10817 942
spec 12591 9651 12592
spec 12582 1 12593
spec 12577 9651 12594
spec 12572 0 12595
mp 812 12596 948
+ 10816 9650
= 12598 9650
+ 10884 9702
= 12600 9702
imp 6551 12601
imp 812 12602
= 6552 8
= 6555 868
imp 12604 12605
imp 812 12606
all 12607
= 6562 382
imp 6560 12609
imp 873 12610
all 12611
all 12612
+ 6474 101
= 12614 8
+ 6569 914
= 12616 382
imp 12615 12617
imp 873 12618
all 12619
all 12620
all 12621
spec 930 10816 942
spec 12622 9650 12623
spec 12613 1 12624
spec 12608 9650 12625
spec 12603 8 12626
mp 812 12627 948
+ 10531 9649
= 12629 9649
+ 10926 9742
= 12631 9742
imp 6593 12632
imp 812 12633
= 6594 8
= 6597 868
imp 12635 12636
imp 812 12637
all 12638
= 6604 382
imp 6602 12640
imp 873 12641
all 12642
all 12643
+ 4323 101
= 12645 8
+ 6611 914
= 12647 382
imp 12646 12648
imp 873 12649
all 12650
all 12651
all 12652
spec 930 10531 942
spec 12653 9649 12654
spec 12644 1 12655
spec 12639 9649 12656
spec 12634 20 12657
mp 812 12658 948
+ 9648 9648
= 12660 9648
+ 10634 9782
= 12662 9782
imp 6635 12663
imp 1045 12664
= 6636 8
= 6638 1060
imp 12666 12667
imp 1045 12668
all 12669
= 6644 382
imp 6643 12671
imp 1065 12672
all 12673
all 12674
+ 4453 1079
= 12676 382
imp 9804 12677
imp 1065 12678
all 12679
all 12680
all 12681
spec 1094 9648 1095
spec 12682 9648 12683
spec 12675 54 12684
spec 12670 9648 12685
spec 12665 101 12686
mp 1045 12687 1101
+ 9647 9647
= 12689 9647
+ 9822 9822
= 12691 9822
imp 6674 12692
imp 812 12693
= 6675 8
= 6677 868
imp 12695 12696
imp 812 12697
all 12698
= 6683 382
imp 6682 12700
imp 873 12701
all 12702
all 12703
spec 9850 9647 9851
spec 12704 1 12705
spec 12699 9647 12706
spec 12694 116 12707
mp 812 12708 948
+ 9861 9861
= 12710 9861
imp 3141 12711
imp 812 12712
= 6712 868
imp 10302 12714
imp 812 12715
all 12716
= 6716 382
imp 3150 12718
imp 873 12719
all 12720
all 12721
spec 9889 9361 9890
spec 12722 1 12723
spec 12717 9361 12724
spec 12713 297 12725
mp 812 12726 948
mp 10297 12727 10327
mp 12690 12709 12728
mp 12661 12688 12729
mp 12630 12659 12730
mp 12599 12628 12731
mp 12568 12597 12732
+ 6448 0
= 628 12734
imp 4479 12735
imp 6769 12736
= 637 11
imp 3854 12738
imp 6755 12739
all 12740
spec 6764 101 6765
spec 12741 10818 12742
spec 12737 9652 12743
= 1 10817
spec 6772 10817 6773
= 1 10816
spec 6777 10816 6778
= 1 10531
spec 6782 10531 6783
= 1 9648
spec 6787 9648 6788
= 1 9647
spec 6792 9647 6793
= 1 9361
spec 6797 9361 6798
spec 6802 1 6803
mp 6805 12757 6811
mp 12755 12756 12758
mp 12753 12754 12759
mp 12751 12752 12760
mp 12749 12750 12761
mp 12747 12748 12762
mp 12745 12746 12763
mp 11120 12744 12764
mp 9922 12765 10029
subst 8623 12566 9652 12733 12766
mp 11648 12565 12767
subst 11394 11412 11151 11647 12768
mp 11393 11407 12769
subst 11148 11152 8736 11392 12770
spec 464 8658 542
subst 11145 11146 8736 12771 12772
mp 11121 11144 12773
mp 11120 12774 12764
subst 8728 10819 8736 11119 12775
subst 8728 8736 8719 10815 12776
mp 8725 8726 12777
intro 12778
mp 8672 8723 12779
+ 8662 0
= 12781 8647
imp 12782 83
all 12783
imp 12784 83
+ 8681 0
= 12786 8675
imp 12787 83
all 12788
imp 12789 83
+ 8675 8
= 8687 12791
imp 12792 83
all 12793
imp 12794 83
imp 8636 12795
imp 12790 12796
+ 9055 0
= 12798 8700
imp 12799 83
all 12800
imp 12801 83
+ 9057 0
+ 8700 8
= 12803 12804
imp 12805 83
all 12806
imp 12807 83
imp 97 12808
imp 12802 12809
all 12810
+ 616 737
+ 12812 1361
+ 12813 54
+ 12814 0
= 12815 101
imp 12816 83
all 12817
imp 12818 83
+ 12814 20
+ 12820 0
= 12821 124
imp 12822 83
all 12823
imp 12824 83
imp 97 12825
imp 12819 12826
all 12827
all 12828
spec 133 8718 542
spec 12829 8657 12830
spec 12811 148 12831
spec 12797 614 12832
+ 8661 0
= 12834 8646
imp 12835 83
all 12836
imp 12837 83
+ 8680 0
= 12839 8674
imp 12840 83
all 12841
imp 12842 83
+ 8674 8
= 12786 12844
imp 12845 83
all 12846
imp 12847 83
imp 200 12848
imp 12843 12849
+ 9054 0
= 12851 8699
imp 12852 83
all 12853
imp 12854 83
+ 9344 0
+ 8699 8
= 12856 12857
imp 12858 83
all 12859
imp 12860 83
imp 97 12861
imp 12855 12862
all 12863
+ 12813 0
= 12865 101
imp 12866 83
all 12867
imp 12868 83
+ 12813 20
+ 12870 0
= 12871 124
imp 12872 83
all 12873
imp 12874 83
imp 97 12875
imp 12869 12876
all 12877
all 12878
spec 133 8717 542
spec 12879 8656 12880
spec 12864 54 12881
spec 12850 20 12882
+ 474 0
= 12884 617
imp 12885 83
all 12886
imp 12887 83
+ 8660 0
= 12889 8645
imp 12890 83
all 12891
imp 12892 83
+ 8679 0
= 12894 8673
imp 12895 83
all 12896
imp 12897 83
= 7006 8
imp 12899 83
all 12900
imp 12901 83
+ 8673 8
= 12839 12903
imp 12904 83
all 12905
imp 12906 83
imp 12902 12907
imp 12898 12908
+ 9053 0
= 12910 8698
imp 12911 83
all 12912
imp 12913 83
+ 9636 0
+ 8698 8
= 12915 12916
imp 12917 83
all 12918
imp 12919 83
imp 97 12920
imp 12914 12921
all 12922
+ 12812 0
= 12924 101
imp 12925 83
all 12926
imp 12927 83
+ 12812 20
+ 12929 0
= 12930 124
imp 12931 83
all 12932
imp 12933 83
imp 97 12934
imp 12928 12935
all 12936
all 12937
spec 133 8715 542
spec 12938 8655 12939
spec 12923 8716 12940
spec 12909 608 12941
= 3273 473
imp 12943 83
all 12944
imp 12945 83
= 3989 473
imp 12947 83
all 12948
imp 12949 83
= 7011 8
imp 12951 83
all 12952
imp 12953 83
+ 473 8
= 12894 12955
imp 12956 83
all 12957
imp 12958 83
imp 12954 12959
imp 12950 12960
= 3386 616
imp 12962 83
all 12963
imp 12964 83
+ 9934 0
+ 616 8
= 12966 12967
imp 12968 83
all 12969
imp 12970 83
imp 97 12971
imp 12965 12972
all 12973
= 3273 101
imp 12975 83
all 12976
imp 12977 83
+ 12347 0
= 12979 124
imp 12980 83
all 12981
imp 12982 83
imp 97 12983
imp 12978 12984
all 12985
all 12986
spec 133 101 542
spec 12987 116 12988
spec 12974 473 12989
spec 12961 297 12990
mp 500 12991 542
= 473 297
imp 3226 12954
spec 99 473 542
spec 12994 297 12995
= 0 473
refl 297
law 12998
subst 12997 297 473 542 12999
mp 12993 12996 13000
mp 12946 12992 13001
mp 12893 12942 13002
= 8716 608
imp 9625 12902
spec 99 8716 542
spec 13005 608 13006
mp 13004 13007 542
mp 12888 13003 13008
mp 12838 12883 13009
= 54 20
imp 3876 200
spec 99 54 542
spec 13012 20 13013
refl 20
law 13015
subst 352 20 54 542 13016
mp 13011 13014 13017
mp 251 13010 13018
mp 12785 12833 13019
mp 8631 13020 542
mp 8668 12780 13021
mp 8654 8659 13022
intro 13023
mp 8632 8644 13024
mp 8614 8627 13025
+ 7173 0
= 13027 101
imp 13028 83
all 13029
imp 13030 83
imp 13031 83
= 7099 8
imp 13033 83
all 13034
imp 13035 83
imp 13036 83
imp 13037 8622
spec 495 614 542
spec 13038 20 13039
+ 617 474
+ 13041 116
+ 13042 101
s 13043
+ 13044 0
= 13045 13043
imp 13046 83
all 13047
imp 13048 83
+ 608 8716
+ 13050 101
+ 13051 20
spec 161 13052 542
+ 473 101
+ 13054 617
+ 13055 297
+ 13056 7173
+ 13057 0
= 13058 13043
imp 13059 83
all 13060
imp 13061 83
= 13045 13057
imp 13063 83
all 13064
imp 13065 83
+ 631 694
+ 13067 297
+ 13068 116
s 13069
+ 13070 0
+ 616 116
+ 13072 631
+ 13073 473
+ 13074 7098
= 13071 13075
imp 13076 83
all 13077
imp 13078 83
+ 13075 0
= 13080 8
imp 13081 83
all 13082
imp 13083 83
= 13071 8
imp 13085 83
all 13086
imp 13087 83
imp 13084 13088
imp 13079 13089
+ 709 716
+ 13091 473
+ 13092 297
s 13093
+ 13094 0
= 13095 20
imp 13096 83
all 13097
imp 13098 83
= 13095 8
imp 13100 83
all 13101
imp 13102 83
imp 97 13103
imp 13099 13104
all 13105
+ 297 20
+ 13107 608
+ 13108 116
s 614
+ 13109 13110
s 13052
spec 114 13112 542
spec 13106 13111 13113
spec 13090 13052 13114
+ 13112 1
= 13116 13111
spec 13064 1 542
+ 13044 1
= 13119 0
= 0 13057
= 13057 0
+ 771 8748
+ 466 13123
+ 770 13124
+ 51 13125
+ 11411 13126
+ 11410 13125
= 13128 8735
+ 7425 1852
= 13130 8762
+ 51 1852
+ 11417 13132
= 13133 8767
imp 13131 13134
imp 812 13135
+ 7433 1867
= 13137 8
+ 7491 1946
= 13139 868
imp 13138 13140
imp 812 13141
all 13142
+ 7444 1886
= 13144 8
+ 7498 1954
= 13146 382
imp 13145 13147
imp 873 13148
all 13149
all 13150
spec 11445 13125 11446
spec 13151 1 13152
spec 13143 8735 13153
spec 13136 0 13154
mp 812 13155 948
+ 11409 13124
= 13157 8734
+ 7424 1851
= 13159 8761
+ 51 1851
+ 11456 13161
= 13162 8808
imp 13160 13163
imp 812 13164
+ 7432 1866
= 13166 8
+ 7533 1991
= 13168 868
imp 13167 13169
imp 812 13170
all 13171
+ 7443 1885
= 13173 8
+ 7540 1999
= 13175 382
imp 13174 13176
imp 873 13177
all 13178
all 13179
spec 11484 13124 11485
spec 13180 1 13181
spec 13172 8734 13182
spec 13165 8 13183
mp 812 13184 948
+ 11408 13123
= 13186 8733
+ 7423 1850
= 13188 8760
+ 51 1850
+ 11495 13190
= 13191 8849
imp 13189 13192
imp 1106 13193
+ 7431 1865
= 13195 8
+ 7575 2036
= 13197 1060
imp 13196 13198
imp 1106 13199
all 13200
+ 7442 1884
= 13202 8
+ 7582 2044
= 13204 382
imp 13203 13205
imp 1125 13206
all 13207
all 13208
spec 11523 13123 11524
spec 13209 54 13210
spec 13201 8733 13211
spec 13194 20 13212
mp 1106 13213 1173
+ 55 802
+ 11534 13215
= 13216 8890
imp 8886 13217
imp 1045 13218
+ 7613 2081
= 13220 1060
imp 8895 13221
imp 1045 13222
all 13223
+ 7618 2089
= 13225 382
imp 8902 13226
imp 1065 13227
all 13228
all 13229
spec 11560 8748 11561
spec 13230 54 13231
spec 13224 8732 13232
spec 13219 101 13233
mp 1045 13234 1101
mp 8884 13235 9035
mp 13187 13214 13236
mp 13158 13185 13237
mp 13129 13156 13238
= 13110 13126
= 13109 11411
= 13056 7426
= 7173 0
= 13057 11651
imp 13243 13244
imp 13242 13245
= 13074 8
= 13075 11
imp 7398 13248
imp 13247 13249
all 13250
+ 630 297
+ 13252 709
+ 13253 616
= 13254 8
+ 13254 20
= 13256 11
imp 340 13257
imp 13255 13258
all 13259
all 13260
spec 462 13109 542
spec 13261 13110 13262
spec 13251 11411 13263
spec 13246 13126 13264
= 13056 0
+ 796 8740
+ 787 13267
+ 8729 13268
+ 770 13269
+ 51 13270
+ 13271 10129
+ 13270 10128
= 13273 11410
+ 771 5889
+ 466 13275
+ 13276 2825
= 13277 7425
+ 51 13276
+ 13279 10134
= 13280 11417
imp 13278 13281
imp 812 13282
+ 772 5898
+ 787 13284
+ 13285 2840
= 13286 8
+ 51 13285
+ 13288 2920
= 13289 868
imp 13287 13290
imp 812 13291
all 13292
+ 773 5910
+ 796 13294
+ 13295 2859
= 13296 8
+ 51 13295
+ 13298 2928
= 13299 382
imp 13297 13300
imp 873 13301
all 13302
all 13303
+ 774 5923
+ 797 13305
+ 13306 101
= 13307 8
+ 51 13306
+ 13309 914
= 13310 382
imp 13308 13311
imp 873 13312
all 13313
all 13314
all 13315
spec 930 13270 942
spec 13316 10128 13317
spec 13304 1 13318
spec 13293 11410 13319
spec 13283 0 13320
mp 812 13321 948
+ 13269 10127
= 13323 11409
+ 13275 2824
= 13325 7424
+ 51 13275
+ 13327 10167
= 13328 11456
imp 13326 13329
imp 812 13330
+ 13284 2839
= 13332 8
+ 51 13284
+ 13334 2965
= 13335 868
imp 13333 13336
imp 812 13337
all 13338
+ 13294 2858
= 13340 8
+ 51 13294
+ 13342 2973
= 13343 382
imp 13341 13344
imp 873 13345
all 13346
all 13347
+ 13305 101
= 13349 8
+ 51 13305
+ 13351 914
= 13352 382
imp 13350 13353
imp 873 13354
all 13355
all 13356
all 13357
spec 930 13269 942
spec 13358 10127 13359
spec 13348 1 13360
spec 13339 11409 13361
spec 13331 8 13362
mp 812 13363 948
+ 13268 10126
= 13365 11408
+ 5889 2823
= 13367 7423
+ 55 5889
+ 13369 10200
= 13370 11495
imp 13368 13371
imp 1106 13372
+ 5898 2838
= 13374 8
+ 55 5898
+ 13376 3010
= 13377 1060
imp 13375 13378
imp 1106 13379
all 13380
+ 5910 2857
= 13382 8
+ 55 5910
+ 13384 3018
= 13385 382
imp 13383 13386
imp 1125 13387
all 13388
all 13389
+ 5923 101
= 13391 8
+ 55 5923
+ 13393 914
= 13394 382
imp 13392 13395
imp 1125 13396
all 13397
all 13398
all 13399
spec 1154 13268 1167
spec 13400 10126 13401
spec 13390 54 13402
spec 13381 11408 13403
spec 13373 20 13404
mp 1106 13405 1173
+ 13267 10125
= 13407 8741
+ 5888 2822
= 13409 1380
+ 51 5888
+ 13411 10233
= 13412 11534
imp 13410 13413
imp 812 13414
+ 5897 2837
= 13416 8
+ 6087 3055
= 13418 868
imp 13417 13419
imp 812 13420
all 13421
+ 5909 2856
= 13423 8
+ 6094 3063
= 13425 382
imp 13424 13426
imp 873 13427
all 13428
all 13429
+ 5922 101
= 13431 8
+ 6102 914
= 13433 382
imp 13432 13434
imp 873 13435
all 13436
all 13437
all 13438
spec 930 13267 942
spec 13439 10125 13440
spec 13430 1 13441
spec 13422 8741 13442
spec 13415 101 13443
mp 812 13444 948
+ 51 1379
+ 13446 10266
= 13447 8928
imp 11570 13448
imp 1045 13449
+ 6125 3100
= 13451 1060
imp 11576 13452
imp 1045 13453
all 13454
+ 6130 3108
= 13456 382
imp 11583 13457
imp 1065 13458
all 13459
all 13460
+ 6136 1079
= 13462 382
imp 8951 13463
imp 1065 13464
all 13465
all 13466
all 13467
spec 1094 8740 1095
spec 13468 9647 13469
spec 13461 54 13470
spec 13455 8740 13471
spec 13450 116 13472
mp 1045 13473 1101
mp 11568 13474 11642
mp 13408 13445 13475
mp 13366 13406 13476
mp 13324 13364 13477
mp 13274 13322 13478
= 13108 13271
+ 770 13276
= 13055 13481
+ 13481 0
= 13056 13483
imp 3854 13484
imp 13482 13485
= 13073 8
= 13074 11
imp 3220 13488
imp 13487 13489
all 13490
= 13253 8
+ 13253 20
= 13493 11
imp 340 13494
imp 13492 13495
all 13496
all 13497
spec 462 13108 542
spec 13498 116 13499
spec 13491 13271 13500
spec 13486 10129 13501
= 13055 0
+ 8729 10121
+ 770 13504
+ 51 13505
+ 13506 11869
+ 13505 11868
= 13508 13270
+ 771 2816
+ 466 13510
+ 13511 1390
= 13512 13276
+ 51 13511
+ 13514 11875
= 13515 13279
imp 13513 13516
imp 812 13517
+ 772 2832
+ 787 13519
+ 13520 1407
= 13521 8
+ 51 13520
+ 13523 1491
= 13524 868
imp 13522 13525
imp 812 13526
all 13527
+ 773 2851
+ 796 13529
+ 13530 1428
= 13531 8
+ 51 13530
+ 13533 1499
= 13534 382
imp 13532 13535
imp 873 13536
all 13537
all 13538
+ 774 2871
+ 797 13540
+ 13541 101
= 13542 8
+ 51 13541
+ 13544 914
= 13545 382
imp 13543 13546
imp 873 13547
all 13548
all 13549
all 13550
spec 930 13505 942
spec 13551 11868 13552
spec 13539 1 13553
spec 13528 13270 13554
spec 13518 0 13555
mp 812 13556 948
+ 13504 11867
= 13558 13269
+ 13510 1389
= 13560 13275
+ 51 13510
+ 13562 11914
= 13563 13327
imp 13561 13564
imp 812 13565
+ 13519 1406
= 13567 8
+ 51 13519
+ 13569 1536
= 13570 868
imp 13568 13571
imp 812 13572
all 13573
+ 13529 1427
= 13575 8
+ 51 13529
+ 13577 1544
= 13578 382
imp 13576 13579
imp 873 13580
all 13581
all 13582
+ 13540 101
= 13584 8
+ 51 13540
+ 13586 914
= 13587 382
imp 13585 13588
imp 873 13589
all 13590
all 13591
all 13592
spec 930 13504 942
spec 13593 11867 13594
spec 13583 1 13595
spec 13574 13269 13596
spec 13566 8 13597
mp 812 13598 948
+ 10121 11866
= 13600 13268
+ 55 2816
+ 13602 11953
= 13603 13369
imp 6273 13604
imp 1106 13605
= 6274 8
+ 55 2832
+ 13608 1581
= 13609 1060
imp 13607 13610
imp 1106 13611
all 13612
+ 55 2851
+ 13614 1589
= 13615 382
imp 6281 13616
imp 1125 13617
all 13618
all 13619
+ 55 2871
+ 13621 914
= 13622 382
imp 10216 13623
imp 1125 13624
all 13625
all 13626
all 13627
spec 1154 10121 1167
spec 13628 11866 13629
spec 13620 54 13630
spec 13613 13268 13631
spec 13606 20 13632
mp 1106 13633 1173
+ 10120 11865
= 13635 13267
+ 10232 11992
= 13637 13411
imp 6301 13638
imp 812 13639
= 6302 8
= 6304 868
imp 13641 13642
imp 812 13643
all 13644
= 6310 382
imp 6309 13646
imp 873 13647
all 13648
all 13649
spec 10256 11865 10257
spec 13650 1 13651
spec 13645 13267 13652
spec 13640 101 13653
mp 812 13654 948
+ 10265 12029
= 13656 13446
imp 6329 13657
imp 812 13658
= 6332 868
imp 12034 13660
imp 812 13661
all 13662
= 6338 382
imp 6337 13664
imp 873 13665
all 13666
all 13667
+ 3116 914
= 13669 382
imp 10282 13670
imp 873 13671
all 13672
all 13673
all 13674
spec 930 9362 942
spec 13675 11864 13676
spec 13668 1 13677
spec 13663 8740 13678
spec 13659 116 13679
mp 812 13680 948
mp 12028 13681 12084
mp 13636 13655 13682
mp 13601 13634 13683
mp 13559 13599 13684
mp 13509 13557 13685
= 13107 13506
+ 770 13511
= 13054 13688
+ 13688 0
= 13055 13690
imp 12093 13691
imp 13689 13692
= 13072 8
= 13073 11
imp 1819 13695
imp 13694 13696
all 13697
= 13252 8
+ 13252 20
= 13700 11
imp 340 13701
imp 13699 13702
all 13703
all 13704
spec 462 13107 542
spec 13705 608 13706
spec 13698 13506 13707
spec 13693 11869 13708
= 13054 0
+ 10124 10534
+ 10123 10533
= 13712 13505
+ 2818 4294
= 13714 13511
+ 10133 10538
= 13716 13514
imp 13715 13717
imp 812 13718
+ 2834 4302
= 13720 8
+ 2919 4345
= 13722 868
imp 13721 13723
imp 812 13724
all 13725
+ 2853 4313
= 13727 8
+ 2927 4352
= 13729 382
imp 13728 13730
imp 873 13731
all 13732
all 13733
spec 10157 10533 10158
spec 13734 1 13735
spec 13726 13505 13736
spec 13719 0 13737
mp 812 13738 948
+ 10122 10532
= 13740 13504
+ 2817 4293
= 13742 13510
+ 10166 10570
= 13744 13562
imp 13743 13745
imp 812 13746
+ 2833 4301
= 13748 8
+ 2964 4376
= 13750 868
imp 13749 13751
imp 812 13752
all 13753
+ 2852 4312
= 13755 8
+ 2972 4383
= 13757 382
imp 13756 13758
imp 873 13759
all 13760
all 13761
spec 10190 10532 10191
spec 13762 1 13763
spec 13754 13504 13764
spec 13747 8 13765
mp 812 13766 948
+ 10121 10531
= 13768 10121
+ 2816 4292
= 13770 2816
+ 10199 10602
= 13772 13602
imp 13771 13773
imp 1045 13774
+ 2832 4300
= 13776 8
+ 3009 4407
= 13778 1060
imp 13777 13779
imp 1045 13780
all 13781
+ 2851 4311
= 13783 8
+ 3017 4414
= 13785 382
imp 13784 13786
imp 1065 13787
all 13788
all 13789
+ 3026 1079
= 13791 382
imp 10216 13792
imp 1065 13793
all 13794
all 13795
all 13796
spec 1094 10121 1095
spec 13797 10531 13798
spec 13790 54 13799
spec 13782 10121 13800
spec 13775 20 13801
mp 1045 13802 1101
+ 10120 9648
= 13804 10120
+ 2815 3474
= 13806 2815
+ 10232 10634
= 13808 10232
imp 13807 13809
imp 812 13810
+ 2831 3486
= 13812 8
+ 3054 4442
= 13814 868
imp 13813 13815
imp 812 13816
all 13817
+ 2850 3502
= 13819 8
+ 3062 4447
= 13821 382
imp 13820 13822
imp 873 13823
all 13824
all 13825
spec 10256 9648 10257
spec 13826 1 13827
spec 13818 10120 13828
spec 13811 101 13829
mp 812 13830 948
+ 10265 9822
= 13832 10265
imp 3096 13833
imp 812 13834
+ 3099 3738
= 13836 868
imp 10271 13837
imp 812 13838
all 13839
+ 3107 3745
= 13841 382
imp 3106 13842
imp 873 13843
all 13844
all 13845
spec 13675 9647 13676
spec 13846 1 13847
spec 13840 9362 13848
spec 13835 116 13849
mp 812 13850 948
mp 10264 13851 10328
mp 13805 13831 13852
mp 13769 13803 13853
mp 13741 13767 13854
mp 13713 13739 13855
= 13054 10337
imp 10736 13857
imp 10336 13858
= 13072 11
imp 4479 13860
imp 10341 13861
all 13862
spec 10351 20 10352
spec 13863 10124 13864
spec 13859 10534 13865
mp 10335 13866 10434
mp 10735 13867 10806
subst 13710 13711 13506 13856 13868
mp 13687 13709 13869
mp 12090 13870 12559
subst 13503 13507 13271 13686 13871
mp 13480 13502 13872
mp 10334 13873 10501
subst 13266 13272 11411 13479 13874
mp 13241 13265 13875
+ 54 614
= 7845 0
+ 9077 9652
+ 9076 9651
= 13880 13125
+ 9087 9662
= 13882 13132
imp 3558 13883
imp 812 13884
= 3559 8
= 3563 868
imp 13886 13887
imp 812 13888
all 13889
= 3571 382
imp 3568 13891
imp 873 13892
all 13893
all 13894
spec 10561 9651 10562
spec 13895 1 13896
spec 13890 13125 13897
spec 13885 0 13898
mp 812 13899 948
+ 9075 9650
= 13901 13124
+ 9139 9702
= 13903 13161
imp 3603 13904
imp 812 13905
= 3604 8
= 3608 868
imp 13907 13908
imp 812 13909
all 13910
= 3616 382
imp 3613 13912
imp 873 13913
all 13914
all 13915
spec 10593 9650 10594
spec 13916 1 13917
spec 13911 13124 13918
spec 13906 8 13919
mp 812 13920 948
+ 8749 9649
= 13922 13123
+ 9182 9742
= 13924 13190
imp 3648 13925
imp 812 13926
= 3649 8
= 3653 868
imp 13928 13929
imp 812 13930
all 13931
= 3661 382
imp 3658 13933
imp 873 13934
all 13935
all 13936
+ 3668 914
= 13938 382
imp 10618 13939
imp 873 13940
all 13941
all 13942
all 13943
spec 930 8749 942
spec 13944 9649 13945
spec 13937 1 13946
spec 13932 13123 13947
spec 13927 20 13948
mp 812 13949 948
+ 8888 9782
= 13951 13215
imp 3693 13952
imp 1045 13953
= 3697 1060
imp 10639 13955
imp 1045 13956
all 13957
= 3704 382
imp 3702 13959
imp 1065 13960
all 13961
all 13962
spec 11281 9648 11282
spec 13963 54 13964
spec 13958 8748 13965
spec 13954 101 13966
mp 1045 13967 1101
mp 10633 13968 10730
mp 13923 13950 13969
mp 13902 13921 13970
mp 13881 13900 13971
= 7845 10737
imp 8623 13973
imp 3875 13974
= 7846 11
imp 657 13976
imp 3859 13977
all 13978
spec 3870 614 3871
spec 13979 9077 13980
spec 13975 9652 13981
mp 9330 13982 10526
mp 11648 13983 12767
subst 13878 13879 13126 13972 13984
spec 464 614 542
subst 13243 13877 13126 13985 13986
mp 13240 13876 13987
subst 13122 13127 8736 13239 13988
refl 13111
law 13990
subst 13121 13111 8736 13989 13991
= 13112 8736
= 13044 11122
= 13119 11124
imp 6770 13995
imp 13994 13996
= 13070 8
+ 13070 1
= 13999 11
imp 6770 14000
imp 13998 14001
all 14002
= 13094 8
+ 13094 20
= 14005 11
imp 340 14006
imp 14004 14007
all 14008
all 14009
spec 462 13112 542
spec 14010 1 14011
spec 14003 8736 14012
spec 13997 10818 14013
= 13044 0
+ 54 13052
+ 54 13043
= 14017 0
= 13052 11151
= 13043 0
= 14017 10737
imp 14020 14021
imp 3875 14022
= 13069 0
+ 54 13069
= 14025 11
imp 14024 14026
imp 3859 14027
all 14028
spec 3870 13052 3871
spec 14029 9077 14030
spec 14023 11151 14031
mp 9330 14032 10526
+ 8745 10534
+ 8744 10533
= 14035 11150
+ 1383 4294
= 14037 11156
+ 8764 10538
= 14039 11159
imp 14038 14040
imp 812 14041
+ 1401 4302
= 14043 8
+ 1490 4345
= 14045 868
imp 14044 14046
imp 812 14047
all 14048
+ 1422 4313
= 14050 8
+ 1498 4352
= 14052 382
imp 14051 14053
imp 873 14054
all 14055
all 14056
spec 8794 10533 8795
spec 14057 1 14058
spec 14049 11150 14059
spec 14042 0 14060
mp 812 14061 948
+ 8743 10532
= 14063 11149
+ 1382 4293
= 14065 11155
+ 8805 10570
= 14067 11194
imp 14066 14068
imp 812 14069
+ 1400 4301
= 14071 8
+ 1535 4376
= 14073 868
imp 14072 14074
imp 812 14075
all 14076
+ 1421 4312
= 14078 8
+ 1543 4383
= 14080 382
imp 14079 14081
imp 873 14082
all 14083
all 14084
spec 8835 10532 8836
spec 14085 1 14086
spec 14077 11149 14087
spec 14070 8 14088
mp 812 14089 948
+ 8742 10531
= 14091 8742
+ 1381 4292
= 14093 1381
+ 8846 10602
= 14095 11225
imp 14094 14096
imp 1045 14097
+ 1399 4300
= 14099 8
+ 1580 4407
= 14101 1060
imp 14100 14102
imp 1045 14103
all 14104
+ 1420 4311
= 14106 8
+ 1588 4414
= 14108 382
imp 14107 14109
imp 1065 14110
all 14111
all 14112
spec 8876 10531 8877
spec 14113 54 14114
spec 14105 8742 14115
spec 14098 20 14116
mp 1045 14117 1101
+ 8887 10634
= 14119 8887
imp 11533 14120
imp 1106 14121
+ 1625 4442
= 14123 1060
imp 11540 14124
imp 1106 14125
all 14126
+ 1633 4447
= 14128 382
imp 11547 14129
imp 1125 14130
all 14131
all 14132
spec 8917 9648 8918
spec 14133 54 14134
spec 14127 8741 14135
spec 14122 101 14136
mp 1106 14137 1173
mp 11531 14138 11643
mp 14092 14118 14139
mp 14064 14090 14140
mp 14036 14062 14141
= 13051 8745
= 13042 1384
= 13043 9044
imp 10736 14145
imp 14144 14146
= 13068 8
= 13069 11
imp 4479 14149
imp 14148 14150
all 14151
= 13092 8
+ 13092 20
= 14154 11
imp 340 14155
imp 14153 14156
all 14157
all 14158
spec 462 13051 542
spec 14159 20 14160
spec 14152 8745 14161
spec 14147 10534 14162
= 13042 0
+ 11674 9652
+ 11673 9651
= 14166 8744
+ 11679 3477
= 14168 1383
+ 11682 9662
= 14170 8764
imp 14169 14171
imp 812 14172
+ 11688 3489
= 14174 8
+ 11691 3562
= 14176 868
imp 14175 14177
imp 812 14178
all 14179
+ 11698 3505
= 14181 8
+ 11701 3570
= 14183 382
imp 14182 14184
imp 873 14185
all 14186
all 14187
spec 11719 9651 11720
spec 14188 1 14189
spec 14180 8744 14190
spec 14173 0 14191
mp 812 14192 948
+ 11672 9650
= 14194 8743
+ 11678 3476
= 14196 1382
+ 11730 9702
= 14198 8805
imp 14197 14199
imp 812 14200
+ 11687 3488
= 14202 8
+ 11737 3607
= 14204 868
imp 14203 14205
imp 812 14206
all 14207
+ 11697 3504
= 14209 8
+ 11745 3615
= 14211 382
imp 14210 14212
imp 873 14213
all 14214
all 14215
spec 11761 9650 11762
spec 14216 1 14217
spec 14208 8743 14218
spec 14201 8 14219
mp 812 14220 948
+ 11772 9742
= 14222 8846
imp 11494 14223
imp 812 14224
+ 11779 3652
= 14226 868
imp 11501 14227
imp 812 14228
all 14229
+ 11787 3660
= 14231 382
imp 11508 14232
imp 873 14233
all 14234
all 14235
+ 11794 914
= 14237 382
imp 11516 14238
imp 873 14239
all 14240
all 14241
all 14242
spec 930 11408 942
spec 14243 9649 14244
spec 14236 1 14245
spec 14230 8742 14246
spec 14225 20 14247
mp 812 14248 948
mp 11492 14249 11644
mp 14195 14221 14250
mp 14167 14193 14251
= 13050 11674
= 13041 11841
= 13042 11843
imp 4479 14255
imp 14254 14256
= 13067 8
= 13068 11
imp 3854 14259
imp 14258 14260
all 14261
= 13091 8
+ 13091 20
= 14264 11
imp 340 14265
imp 14263 14266
all 14267
all 14268
spec 462 13050 542
spec 14269 101 14270
spec 14262 11674 14271
spec 14257 9652 14272
= 13041 0
+ 11869 9367
+ 11868 9366
= 14276 11673
+ 1390 2280
= 14278 11679
+ 11875 9377
= 14280 11682
imp 14279 14281
imp 812 14282
+ 1407 2297
= 14284 8
+ 1491 2379
= 14286 868
imp 14285 14287
imp 812 14288
all 14289
+ 1428 2318
= 14291 8
+ 1499 2387
= 14293 382
imp 14292 14294
imp 873 14295
all 14296
all 14297
+ 1450 101
= 14299 8
+ 1508 914
= 14301 382
imp 14300 14302
imp 873 14303
all 14304
all 14305
all 14306
spec 930 11868 942
spec 14307 9366 14308
spec 14298 1 14309
spec 14290 11673 14310
spec 14283 0 14311
mp 812 14312 948
+ 11867 9365
= 14314 11672
+ 1389 2279
= 14316 11678
+ 11914 9429
= 14318 11730
imp 14317 14319
imp 812 14320
+ 1406 2296
= 14322 8
+ 1536 2424
= 14324 868
imp 14323 14325
imp 812 14326
all 14327
+ 1427 2317
= 14329 8
+ 1544 2432
= 14331 382
imp 14330 14332
imp 873 14333
all 14334
all 14335
+ 1449 101
= 14337 8
+ 1553 914
= 14339 382
imp 14338 14340
imp 873 14341
all 14342
all 14343
all 14344
spec 930 11867 942
spec 14345 9365 14346
spec 14336 1 14347
spec 14328 11672 14348
spec 14321 8 14349
mp 812 14350 948
+ 11866 9364
= 14352 11408
+ 1388 2278
= 14354 7423
+ 11953 9472
= 14356 11772
imp 14355 14357
imp 812 14358
+ 1405 2295
= 14360 8
+ 1581 2469
= 14362 868
imp 14361 14363
imp 812 14364
all 14365
+ 1426 2316
= 14367 8
+ 1589 2477
= 14369 382
imp 14368 14370
imp 873 14371
all 14372
all 14373
+ 1448 101
= 14375 8
+ 1598 914
= 14377 382
imp 14376 14378
imp 873 14379
all 14380
all 14381
all 14382
spec 930 11866 942
spec 14383 9364 14384
spec 14374 1 14385
spec 14366 11408 14386
spec 14359 20 14387
mp 812 14388 948
+ 11865 9363
= 14390 8741
+ 1387 2277
= 14392 1380
+ 11992 9513
= 14394 11534
imp 14393 14395
imp 812 14396
+ 1404 2294
= 14398 8
+ 1626 2514
= 14400 868
imp 14399 14401
imp 812 14402
all 14403
+ 1425 2315
= 14405 8
+ 1634 2522
= 14407 382
imp 14406 14408
imp 873 14409
all 14410
all 14411
+ 1447 101
= 14413 8
+ 1643 914
= 14415 382
imp 14414 14416
imp 873 14417
all 14418
all 14419
all 14420
spec 930 11865 942
spec 14421 9363 14422
spec 14412 1 14423
spec 14404 8741 14424
spec 14397 101 14425
mp 812 14426 948
+ 11864 9362
= 14428 8740
+ 1386 2276
= 14430 1379
+ 12029 9551
= 14432 8928
imp 14431 14433
imp 1045 14434
+ 1403 2293
= 14436 8
+ 1671 2559
= 14438 1060
imp 14437 14439
imp 1045 14440
all 14441
+ 1424 2314
= 14443 8
+ 1679 2567
= 14445 382
imp 14444 14446
imp 1065 14447
all 14448
all 14449
+ 1446 101
= 14451 8
+ 1688 1079
= 14453 382
imp 14452 14454
imp 1065 14455
all 14456
all 14457
all 14458
spec 1094 11864 1095
spec 14459 9362 14460
spec 14450 54 14461
spec 14442 8740 14462
spec 14435 116 14463
mp 1045 14464 1101
+ 12061 9584
= 14466 8969
imp 11598 14467
imp 1045 14468
+ 1716 2604
= 14470 1060
imp 11604 14471
imp 1045 14472
all 14473
+ 1724 2612
= 14475 382
imp 11611 14476
imp 1065 14477
all 14478
all 14479
+ 1733 1079
= 14481 382
imp 8992 14482
imp 1065 14483
all 14484
all 14485
all 14486
spec 1094 8739 1095
spec 14487 9361 14488
spec 14480 54 14489
spec 14474 8739 14490
spec 14469 297 14491
mp 1045 14492 1101
mp 11596 14493 11641
mp 14429 14465 14494
mp 14391 14427 14495
mp 14353 14389 14496
mp 14315 14351 14497
mp 14277 14313 14498
= 617 1391
+ 1391 0
= 13041 14501
imp 9625 14502
imp 14500 14503
= 631 8
= 13067 11
imp 2674 14506
imp 14505 14507
all 14508
= 709 8
+ 709 20
= 14511 11
imp 340 14512
imp 14510 14513
all 14514
all 14515
spec 462 608 542
spec 14516 8716 14517
spec 14509 11869 14518
spec 14504 9367 14519
mp 12090 14520 12559
mp 9621 14521 10503
subst 14274 14275 11674 14499 14522
mp 14253 14273 14523
mp 9922 14524 10029
subst 14164 14165 8745 14252 14525
mp 14143 14163 14526
mp 10735 14527 10806
subst 14020 14034 11151 14142 14528
mp 14019 14033 14529
subst 14018 11152 8736 11392 14530
spec 464 13052 542
subst 14015 14016 8736 14531 14532
mp 13993 14014 14533
mp 11120 14534 12764
subst 13120 10819 8736 11119 14535
subst 13120 8736 13111 13992 14536
mp 13117 13118 14537
intro 14538
mp 13066 13115 14539
+ 13056 0
= 14541 13042
imp 14542 83
all 14543
imp 14544 83
+ 13074 0
= 14546 13068
imp 14547 83
all 14548
imp 14549 83
+ 13068 8
= 13080 14551
imp 14552 83
all 14553
imp 14554 83
imp 13036 14555
imp 14550 14556
+ 13254 0
= 14558 13092
imp 14559 83
all 14560
imp 14561 83
+ 13256 0
+ 13092 8
= 14563 14564
imp 14565 83
all 14566
imp 14567 83
imp 97 14568
imp 14562 14569
all 14570
+ 708 473
+ 14572 738
+ 14573 630
+ 14574 0
= 14575 101
imp 14576 83
all 14577
imp 14578 83
+ 14574 20
+ 14580 0
= 14581 124
imp 14582 83
all 14583
imp 14584 83
imp 97 14585
imp 14579 14586
all 14587
all 14588
spec 133 13109 542
spec 14589 13051 14590
spec 14571 13110 14591
spec 14557 20 14592
= 3989 116
imp 14594 83
all 14595
imp 14596 83
+ 13055 0
= 14598 13041
imp 14599 83
all 14600
imp 14601 83
+ 13073 0
= 14603 13067
imp 14604 83
all 14605
imp 14606 83
= 3386 8
imp 14608 83
all 14609
imp 14610 83
+ 13067 8
= 14546 14612
imp 14613 83
all 14614
imp 14615 83
imp 14611 14616
imp 14607 14617
+ 13253 0
= 14619 13091
imp 14620 83
all 14621
imp 14622 83
+ 13493 0
+ 13091 8
= 14624 14625
imp 14626 83
all 14627
imp 14628 83
imp 97 14629
imp 14623 14630
all 14631
+ 14573 0
= 14633 101
imp 14634 83
all 14635
imp 14636 83
+ 14573 20
+ 14638 0
= 14639 124
imp 14640 83
all 14641
imp 14642 83
imp 97 14643
imp 14637 14644
all 14645
all 14646
spec 133 13108 542
spec 14647 13050 14648
spec 14632 116 14649
spec 14618 101 14650
+ 617 0
= 14652 474
imp 14653 83
all 14654
imp 14655 83
+ 13054 0
= 14657 617
imp 14658 83
all 14659
imp 14660 83
+ 13072 0
= 14662 631
imp 14663 83
all 14664
imp 14665 83
= 632 8
imp 14667 83
all 14668
imp 14669 83
+ 631 8
= 14603 14671
imp 14672 83
all 14673
imp 14674 83
imp 14670 14675
imp 14666 14676
+ 13252 0
= 14678 709
imp 14679 83
all 14680
imp 14681 83
+ 13700 0
+ 709 8
= 14683 14684
imp 14685 83
all 14686
imp 14687 83
imp 97 14688
imp 14682 14689
all 14690
+ 14572 0
= 14692 101
imp 14693 83
all 14694
imp 14695 83
+ 14572 20
+ 14697 0
= 14698 124
imp 14699 83
all 14700
imp 14701 83
imp 97 14702
imp 14696 14703
all 14704
all 14705
spec 133 13107 542
spec 14706 608 14707
spec 14691 608 14708
spec 14677 8716 14709
= 102 54
imp 14711 83
all 14712
imp 14713 83
= 3273 630
imp 14715 83
all 14716
imp 14717 83
= 117 8
imp 14719 83
all 14720
imp 14721 83
= 14662 7026
imp 14723 83
all 14724
imp 14725 83
imp 14722 14726
imp 14718 14727
= 7011 708
imp 14729 83
all 14730
imp 14731 83
+ 10346 0
= 14733 7039
imp 14734 83
all 14735
imp 14736 83
imp 97 14737
imp 14732 14738
all 14739
= 7016 101
imp 14741 83
all 14742
imp 14743 83
+ 3231 0
= 14745 124
imp 14746 83
all 14747
imp 14748 83
imp 97 14749
imp 14744 14750
all 14751
all 14752
spec 133 297 542
spec 14753 473 14754
spec 14740 20 14755
spec 14728 54 14756
mp 12965 14757 542
mp 14714 14758 542
mp 14661 14710 14759
= 608 8716
imp 12093 14670
spec 99 608 542
spec 14762 8716 14763
= 0 474
refl 8716
law 14766
subst 14765 8716 608 542 14767
mp 14761 14764 14768
mp 14656 14760 14769
mp 14602 14651 14770
= 116 101
imp 3854 14611
spec 99 116 542
spec 14773 101 14774
= 0 116
refl 101
law 14777
subst 14776 101 116 542 14778
mp 14772 14775 14779
mp 14597 14771 14780
mp 14545 14593 14781
mp 13031 14782 542
mp 13062 14540 14783
mp 13049 13053 14784
intro 14785
mp 13032 13040 14786
mp 8609 13026 14787
intro 14788
= 524 617
imp 14790 83
all 14791
imp 14792 83
= 14652 54
imp 14794 83
all 14795
imp 14796 83
imp 14797 83
imp 14670 83
= 10 631
imp 14800 83
all 14801
imp 14802 83
imp 14799 14803
spec 293 608 542
spec 14804 54 14805
+ 757 617
+ 14807 54
s 14808
+ 14809 0
= 14810 14808
imp 14811 83
all 14812
imp 14813 83
+ 473 8716
+ 14815 608
+ 14816 54
spec 161 14817 542
+ 689 298
+ 14819 617
+ 14820 0
= 14821 14808
imp 14822 83
all 14823
imp 14824 83
= 14810 14820
imp 14826 83
all 14827
imp 14828 83
+ 695 631
+ 14830 54
s 14831
+ 14832 0
+ 679 718
+ 14834 631
= 14833 14835
imp 14836 83
all 14837
imp 14838 83
+ 14835 0
= 14840 8
imp 14841 83
all 14842
imp 14843 83
= 14833 8
imp 14845 83
all 14846
imp 14847 83
imp 14844 14848
imp 14839 14849
+ 717 709
+ 14851 54
s 14852
+ 14853 0
= 14854 20
imp 14855 83
all 14856
imp 14857 83
= 14854 8
imp 14859 83
all 14860
imp 14861 83
imp 97 14862
imp 14858 14863
all 14864
+ 297 608
+ 14866 295
+ 14867 608
s 14817
spec 114 14869 542
spec 14865 14868 14870
spec 14850 14817 14871
+ 14869 1
= 14873 14868
spec 14827 1 542
+ 14809 1
= 14876 0
* 523 473
+ 14878 776
+ 773 14879
+ 772 14880
+ 787 14881
+ 466 14882
+ 770 14883
+ 51 14884
= 0 14820
= 14820 0
+ 787 8732
+ 466 14888
+ 770 14889
+ 51 14890
+ 14891 11869
+ 14890 11868
= 14893 14884
+ 796 8759
+ 787 14895
+ 466 14896
+ 14897 1390
+ 787 7869
+ 466 14899
= 14898 14900
+ 51 14897
+ 14902 11875
+ 51 14900
= 14903 14904
imp 14901 14905
imp 812 14906
+ 797 10831
+ 796 14908
+ 787 14909
+ 14910 1407
= 14911 8
+ 51 14910
+ 14913 1491
= 14914 868
imp 14912 14915
imp 812 14916
all 14917
+ 798 10845
+ 797 14919
+ 796 14920
+ 14921 1428
= 14922 8
+ 51 14921
+ 14924 1499
= 14925 382
imp 14923 14926
imp 873 14927
all 14928
all 14929
+ 799 10860
+ 798 14931
+ 797 14932
+ 14933 101
= 14934 8
+ 51 14933
+ 14936 914
= 14937 382
imp 14935 14938
imp 873 14939
all 14940
all 14941
all 14942
spec 930 14890 942
spec 14943 11868 14944
spec 14930 1 14945
spec 14918 14884 14946
spec 14907 0 14947
mp 812 14948 948
+ 14889 11867
= 14950 14883
+ 14896 1389
= 14952 14899
+ 51 14896
+ 14954 11914
+ 51 14899
= 14955 14956
imp 14953 14957
imp 812 14958
+ 14909 1406
= 14960 8
+ 51 14909
+ 14962 1536
= 14963 868
imp 14961 14964
imp 812 14965
all 14966
+ 14920 1427
= 14968 8
+ 51 14920
+ 14970 1544
= 14971 382
imp 14969 14972
imp 873 14973
all 14974
all 14975
+ 14932 101
= 14977 8
+ 51 14932
+ 14979 914
= 14980 382
imp 14978 14981
imp 873 14982
all 14983
all 14984
all 14985
spec 930 14889 942
spec 14986 11867 14987
spec 14976 1 14988
spec 14967 14883 14989
spec 14959 8 14990
mp 812 14991 948
+ 14888 11866
= 14993 14882
+ 14895 1388
= 14995 7869
+ 51 14895
+ 14997 11953
+ 51 7869
= 14998 14999
imp 14996 15000
imp 812 15001
+ 14908 1405
= 15003 8
+ 51 14908
+ 15005 1581
= 15006 868
imp 15004 15007
imp 812 15008
all 15009
+ 14919 1426
= 15011 8
+ 51 14919
+ 15013 1589
= 15014 382
imp 15012 15015
imp 873 15016
all 15017
all 15018
+ 14931 101
= 15020 8
+ 51 14931
+ 15022 914
= 15023 382
imp 15021 15024
imp 873 15025
all 15026
all 15027
all 15028
spec 930 14888 942
spec 15029 11866 15030
spec 15019 1 15031
spec 15010 14882 15032
spec 15002 20 15033
mp 812 15034 948
+ 8732 11865
= 15036 14881
+ 8759 1387
= 15038 779
+ 51 8759
+ 15040 11992
+ 51 779
= 15041 15042
imp 15039 15043
imp 812 15044
+ 10831 1404
= 15046 8
+ 51 10831
+ 15048 1626
= 15049 868
imp 15047 15050
imp 812 15051
all 15052
+ 10845 1425
= 15054 8
+ 51 10845
+ 15056 1634
= 15057 382
imp 15055 15058
imp 873 15059
all 15060
all 15061
+ 51 10860
+ 15063 914
= 15064 382
imp 10990 15065
imp 873 15066
all 15067
all 15068
all 15069
spec 930 8732 942
spec 15070 11865 15071
spec 15062 1 15072
spec 15053 14881 15073
spec 15045 101 15074
mp 812 15075 948
+ 8731 11864
= 15077 14880
+ 8758 1386
= 15079 778
+ 8931 12029
+ 55 778
= 15081 15082
imp 15080 15083
imp 1106 15084
+ 10830 1403
= 15086 8
+ 11015 1671
= 15088 1060
imp 15087 15089
imp 1106 15090
all 15091
+ 10844 1424
= 15093 8
+ 11023 1679
= 15095 382
imp 15094 15096
imp 1125 15097
all 15098
all 15099
spec 11039 11864 11040
spec 15100 54 15101
spec 15092 14880 15102
spec 15085 116 15103
mp 1106 15104 1173
+ 8730 8739
= 15106 14879
+ 8757 1378
= 15108 777
+ 8972 12061
+ 55 777
= 15110 15111
imp 15109 15112
imp 1106 15113
+ 10829 1396
= 15115 8
+ 11056 1716
= 15117 1060
imp 15116 15118
imp 1106 15119
all 15120
+ 10843 1417
= 15122 8
+ 11064 1724
= 15124 382
imp 15123 15125
imp 1125 15126
all 15127
all 15128
spec 11080 8739 11081
spec 15129 54 15130
spec 15121 14879 15131
spec 15114 297 15132
mp 1106 15133 1173
+ 9007 1758
= 15135 1275
imp 1268 15136
imp 1757 15137
= 15135 1280
imp 1279 15139
imp 1757 15140
all 15141
= 15135 382
imp 1279 15143
imp 1768 15144
all 15145
all 15146
+ 9007 1079
= 15148 382
imp 1292 15149
imp 1768 15150
all 15151
all 15152
all 15153
spec 1790 523 1791
spec 15154 54 15155
spec 15147 523 15156
spec 15142 776 15157
spec 15138 473 15158
mp 1757 15159 1805
mp 1268 15160 1337
mp 15107 15134 15161
mp 15078 15105 15162
mp 15037 15076 15163
mp 14994 15035 15164
mp 14951 14992 15165
mp 14894 14949 15166
= 14867 14891
+ 770 14897
= 14819 15169
+ 15169 0
= 14820 15171
imp 12093 15172
imp 15170 15173
= 14834 8
= 14835 11
imp 1819 15176
imp 15175 15177
all 15178
+ 710 1363
= 15180 8
+ 15180 20
= 15182 11
imp 340 15183
imp 15181 15184
all 15185
all 15186
spec 462 14867 542
spec 15187 608 15188
spec 15179 14891 15189
spec 15174 11869 15190
= 14819 0
+ 466 13268
+ 770 15193
+ 51 15194
+ 772 8747
+ 787 15196
+ 466 15197
+ 770 15198
+ 51 15199
+ 15195 15200
+ 15194 15199
= 15202 14890
+ 773 801
+ 796 15204
+ 787 15205
+ 466 15206
+ 5891 15207
= 15208 14897
+ 51 5891
+ 51 15207
+ 15210 15211
= 15212 14902
imp 15209 15213
imp 812 15214
+ 774 824
+ 797 15216
+ 796 15217
+ 787 15218
+ 5900 15219
= 15220 8
+ 51 15219
+ 5961 15222
= 15223 868
imp 15221 15224
imp 812 15225
all 15226
+ 813 857
+ 798 15228
+ 797 15229
+ 796 15230
+ 5912 15231
= 15232 8
+ 51 15231
+ 5968 15234
= 15235 382
imp 15233 15236
imp 873 15237
all 15238
all 15239
+ 5925 101
= 15241 8
+ 5976 914
= 15243 382
imp 15242 15244
imp 873 15245
all 15246
all 15247
all 15248
spec 930 15194 942
spec 15249 15199 15250
spec 15240 1 15251
spec 15227 14890 15252
spec 15215 0 15253
mp 812 15254 948
+ 15193 15198
= 15256 14889
+ 5890 15206
= 15258 14896
+ 51 5890
+ 51 15206
+ 15260 15261
= 15262 14954
imp 15259 15263
imp 812 15264
+ 5899 15218
= 15266 8
+ 51 15218
+ 6003 15268
= 15269 868
imp 15267 15270
imp 812 15271
all 15272
+ 5911 15230
= 15274 8
+ 51 15230
+ 6010 15276
= 15277 382
imp 15275 15278
imp 873 15279
all 15280
all 15281
+ 5924 101
= 15283 8
+ 6018 914
= 15285 382
imp 15284 15286
imp 873 15287
all 15288
all 15289
all 15290
spec 930 15193 942
spec 15291 15198 15292
spec 15282 1 15293
spec 15273 14889 15294
spec 15265 8 15295
mp 812 15296 948
+ 13268 15197
= 15298 14888
+ 5889 15205
= 15300 14895
+ 51 5889
+ 51 15205
+ 15302 15303
= 15304 14997
imp 15301 15305
imp 812 15306
+ 5898 15217
= 15308 8
+ 51 15217
+ 6045 15310
= 15311 868
imp 15309 15312
imp 812 15313
all 15314
+ 5910 15229
= 15316 8
+ 51 15229
+ 6052 15318
= 15319 382
imp 15317 15320
imp 873 15321
all 15322
all 15323
+ 6060 914
= 15325 382
imp 13392 15326
imp 873 15327
all 15328
all 15329
all 15330
spec 930 13268 942
spec 15331 15197 15332
spec 15324 1 15333
spec 15315 14888 15334
spec 15307 20 15335
mp 812 15336 948
+ 13267 15196
= 15338 8732
+ 5888 15204
= 15340 8759
+ 51 15204
+ 13411 15342
= 15343 15040
imp 15341 15344
imp 812 15345
+ 5897 15216
= 15347 8
+ 51 15216
+ 6087 15349
= 15350 868
imp 15348 15351
imp 812 15352
all 15353
+ 5909 15228
= 15355 8
+ 51 15228
+ 6094 15357
= 15358 382
imp 15356 15359
imp 873 15360
all 15361
all 15362
spec 13439 15196 13440
spec 15363 1 15364
spec 15354 8732 15365
spec 15346 101 15366
mp 812 15367 948
+ 55 801
+ 13446 15369
= 15370 8931
imp 8927 15371
imp 1045 15372
+ 55 824
+ 6125 15374
= 15375 1060
imp 8936 15376
imp 1045 15377
all 15378
+ 55 857
+ 6130 15380
= 15381 382
imp 8943 15382
imp 1065 15383
all 15384
all 15385
spec 13468 8747 13469
spec 15386 54 15387
spec 15379 8731 15388
spec 15373 116 15389
mp 1045 15390 1101
mp 8925 15391 9034
mp 15339 15368 15392
mp 15299 15337 15393
mp 15257 15297 15394
mp 15203 15255 15395
= 295 15200
= 14866 15195
= 689 5892
+ 5892 0
= 14819 15400
imp 1356 15401
imp 15399 15402
= 679 8
= 14834 11
imp 2251 15405
imp 15404 15406
all 15407
+ 710 20
= 15409 11
imp 340 15410
imp 6170 15411
all 15412
all 15413
spec 462 14866 542
spec 15414 295 15415
spec 15408 15195 15416
spec 15403 15200 15417
= 689 0
+ 10124 11869
+ 10123 11868
= 15421 15194
+ 10133 11875
= 15423 15210
imp 6217 15424
imp 812 15425
= 6218 8
= 6220 868
imp 15427 15428
imp 812 15429
all 15430
= 6226 382
imp 6225 15432
imp 873 15433
all 15434
all 15435
spec 10157 11868 10158
spec 15436 1 15437
spec 15431 15194 15438
spec 15426 0 15439
mp 812 15440 948
+ 10122 11867
= 15442 15193
+ 10166 11914
= 15444 15260
imp 6245 15445
imp 812 15446
= 6246 8
= 6248 868
imp 15448 15449
imp 812 15450
all 15451
= 6254 382
imp 6253 15453
imp 873 15454
all 15455
all 15456
spec 10190 11867 10191
spec 15457 1 15458
spec 15452 15193 15459
spec 15447 8 15460
mp 812 15461 948
+ 10199 11953
= 15463 15302
imp 6273 15464
imp 812 15465
= 6276 868
imp 13607 15467
imp 812 15468
all 15469
= 6282 382
imp 6281 15471
imp 873 15472
all 15473
all 15474
spec 10223 11866 10224
spec 15475 1 15476
spec 15470 13268 15477
spec 15466 20 15478
mp 812 15479 948
mp 13601 15480 13683
mp 15443 15462 15481
mp 15422 15441 15482
= 689 10337
imp 12093 15484
imp 10336 15485
= 679 11
imp 1819 15487
imp 10341 15488
all 15489
spec 10351 608 10352
spec 15490 10124 15491
spec 15486 11869 15492
mp 10335 15493 10434
mp 12090 15494 12559
subst 15419 15420 15195 15483 15495
mp 15398 15418 15496
+ 9077 10129
+ 9076 10128
= 15499 15199
+ 3471 2825
= 15501 15207
+ 9087 10134
= 15503 15211
imp 15502 15504
imp 812 15505
+ 3484 2840
= 15507 8
+ 3561 2920
= 15509 868
imp 15508 15510
imp 812 15511
all 15512
+ 3500 2859
= 15514 8
+ 3569 2928
= 15516 382
imp 15515 15517
imp 873 15518
all 15519
all 15520
spec 10561 10128 10562
spec 15521 1 15522
spec 15513 15199 15523
spec 15506 0 15524
mp 812 15525 948
+ 9075 10127
= 15527 15198
+ 3470 2824
= 15529 15206
+ 9139 10167
= 15531 15261
imp 15530 15532
imp 812 15533
+ 3483 2839
= 15535 8
+ 3606 2965
= 15537 868
imp 15536 15538
imp 812 15539
all 15540
+ 3499 2858
= 15542 8
+ 3614 2973
= 15544 382
imp 15543 15545
imp 873 15546
all 15547
all 15548
spec 10593 10127 10594
spec 15549 1 15550
spec 15541 15198 15551
spec 15534 8 15552
mp 812 15553 948
+ 8749 10126
= 15555 15197
+ 803 2823
= 15557 15205
+ 9182 10200
= 15559 15303
imp 15558 15560
imp 812 15561
+ 826 2838
= 15563 8
+ 3651 3010
= 15565 868
imp 15564 15566
imp 812 15567
all 15568
+ 859 2857
= 15570 8
+ 3659 3018
= 15572 382
imp 15571 15573
imp 873 15574
all 15575
all 15576
spec 13944 10126 13945
spec 15577 1 15578
spec 15569 15197 15579
spec 15562 20 15580
mp 812 15581 948
+ 8748 10125
= 15583 15196
+ 802 2822
= 15585 15204
+ 8888 10233
= 15587 15342
imp 15586 15588
imp 812 15589
+ 825 2837
= 15591 8
+ 1110 3055
= 15593 868
imp 15592 15594
imp 812 15595
all 15596
+ 858 2856
= 15598 8
+ 1119 3063
= 15600 382
imp 15599 15601
imp 873 15602
all 15603
all 15604
spec 10657 10125 10658
spec 15605 1 15606
spec 15597 15196 15607
spec 15590 101 15608
mp 812 15609 948
+ 8929 10266
= 15611 15369
imp 3735 15612
imp 1045 15613
+ 1180 3100
= 15615 1060
imp 10670 15616
imp 1045 15617
all 15618
+ 1189 3108
= 15620 382
imp 3744 15621
imp 1065 15622
all 15623
all 15624
spec 11317 9647 11318
spec 15625 54 15626
spec 15619 8747 15627
spec 15614 116 15628
mp 1045 15629 1101
mp 10665 15630 10729
mp 15584 15610 15631
mp 15556 15582 15632
mp 15528 15554 15633
mp 15500 15526 15634
= 1155 10737
imp 3854 15636
imp 3875 15637
spec 3864 9077 3872
spec 15638 10129 15639
mp 9330 15640 10526
mp 10334 15641 10501
subst 3469 15498 15200 15635 15642
subst 1356 3468 15200 15643 4058
mp 15397 15497 15644
subst 15192 15201 14891 15396 15645
mp 15168 15191 15646
mp 12090 15647 12559
subst 14887 14892 14885 15167 15648
refl 14868
law 15650
subst 14886 14868 14885 15649 15651
+ 14885 10818
+ 14884 10817
= 15654 14884
+ 14900 6447
= 15656 14900
+ 14904 10824
= 15658 14904
imp 15657 15659
imp 812 15660
+ 796 7877
+ 787 15662
+ 15663 6454
= 15664 8
+ 51 15663
+ 15666 6512
= 15667 868
imp 15665 15668
imp 812 15669
all 15670
+ 797 7888
+ 796 15672
+ 15673 6464
= 15674 8
+ 51 15673
+ 15676 6519
= 15677 382
imp 15675 15678
imp 873 15679
all 15680
all 15681
+ 798 7900
+ 797 15683
+ 15684 101
= 15685 8
+ 51 15684
+ 15687 914
= 15688 382
imp 15686 15689
imp 873 15690
all 15691
all 15692
all 15693
spec 930 14884 942
spec 15694 10817 15695
spec 15682 1 15696
spec 15671 14884 15697
spec 15661 0 15698
mp 812 15699 948
+ 14883 10816
= 15701 14883
+ 14899 6446
= 15703 14899
+ 14956 10884
= 15705 14956
imp 15704 15706
imp 812 15707
+ 15662 6453
= 15709 8
+ 51 15662
+ 15711 6554
= 15712 868
imp 15710 15713
imp 812 15714
all 15715
+ 15672 6463
= 15717 8
+ 51 15672
+ 15719 6561
= 15720 382
imp 15718 15721
imp 873 15722
all 15723
all 15724
+ 15683 101
= 15726 8
+ 51 15683
+ 15728 914
= 15729 382
imp 15727 15730
imp 873 15731
all 15732
all 15733
all 15734
spec 930 14883 942
spec 15735 10816 15736
spec 15725 1 15737
spec 15716 14883 15738
spec 15708 8 15739
mp 812 15740 948
+ 14882 10531
= 15742 14882
+ 7869 4292
= 15744 7869
+ 14999 10926
= 15746 14999
imp 15745 15747
imp 812 15748
+ 7877 4300
= 15750 8
+ 51 7877
+ 15752 6596
= 15753 868
imp 15751 15754
imp 812 15755
all 15756
+ 7888 4311
= 15758 8
+ 51 7888
+ 15760 6603
= 15761 382
imp 15759 15762
imp 873 15763
all 15764
all 15765
+ 7900 101
= 15767 8
+ 51 7900
+ 15769 914
= 15770 382
imp 15768 15771
imp 873 15772
all 15773
all 15774
all 15775
spec 930 14882 942
spec 15776 10531 15777
spec 15766 1 15778
spec 15757 14882 15779
spec 15749 20 15780
mp 812 15781 948
+ 14881 9648
= 15783 14881
+ 15042 10634
= 15785 15042
imp 4775 15786
imp 812 15787
= 4776 8
+ 8059 4442
= 15790 868
imp 15789 15791
imp 812 15792
all 15793
+ 8064 4447
= 15795 382
imp 4783 15796
imp 873 15797
all 15798
all 15799
+ 4611 101
= 15801 8
+ 8070 914
= 15803 382
imp 15802 15804
imp 873 15805
all 15806
all 15807
all 15808
spec 930 14881 942
spec 15809 9648 15810
spec 15800 1 15811
spec 15794 14881 15812
spec 15788 101 15813
mp 812 15814 948
+ 14880 9647
= 15816 14880
+ 15082 9822
= 15818 15082
imp 4816 15819
imp 1106 15820
= 4817 8
= 4819 1060
imp 15822 15823
imp 1106 15824
all 15825
= 4826 382
imp 4824 15827
imp 1125 15828
all 15829
all 15830
+ 4610 101
= 15832 8
+ 4833 914
= 15834 382
imp 15833 15835
imp 1125 15836
all 15837
all 15838
all 15839
spec 1154 14880 1167
spec 15840 9647 15841
spec 15831 54 15842
spec 15826 14880 15843
spec 15821 116 15844
mp 1106 15845 1173
+ 14879 9361
= 15847 14879
+ 15111 9861
= 15849 15111
imp 4857 15850
imp 1106 15851
= 4858 8
= 4860 1060
imp 15853 15854
imp 1106 15855
all 15856
= 4867 382
imp 4865 15858
imp 1125 15859
all 15860
all 15861
+ 4609 101
= 15863 8
+ 4874 914
= 15865 382
imp 15864 15866
imp 1125 15867
all 15868
all 15869
all 15870
spec 1154 14879 1167
spec 15871 9361 15872
spec 15862 54 15873
spec 15857 14879 15874
spec 15852 297 15875
mp 1106 15876 1173
spec 4902 473 4925
mp 1270 15878 1327
mp 4898 15879 4928
mp 15848 15877 15880
mp 15817 15846 15881
mp 15784 15815 15882
mp 15743 15782 15883
mp 15702 15741 15884
mp 15655 15700 15885
= 14869 14885
+ 770 14900
= 14809 15888
+ 15888 0
= 14876 15890
imp 6770 15891
imp 15889 15892
= 14832 8
+ 14832 1
= 15895 11
imp 6770 15896
imp 15894 15897
all 15898
= 14853 8
+ 14853 20
= 15901 11
imp 340 15902
imp 15900 15903
all 15904
all 15905
spec 462 14869 542
spec 15906 1 15907
spec 15899 14885 15908
spec 15893 10818 15909
= 14809 0
+ 54 14817
+ 54 14808
= 15913 0
+ 14878 523
+ 773 15915
+ 772 15916
+ 787 15917
+ 466 15918
+ 770 15919
+ 51 15920
+ 9077 15921
+ 9076 15920
= 15923 14884
+ 3471 5252
= 15925 14900
+ 51 5252
+ 9087 15927
= 15928 14904
imp 15926 15929
imp 812 15930
+ 3484 5260
= 15932 8
+ 3561 5318
= 15934 868
imp 15933 15935
imp 812 15936
all 15937
+ 3500 5271
= 15939 8
+ 3569 5325
= 15941 382
imp 15940 15942
imp 873 15943
all 15944
all 15945
spec 10561 15920 10562
spec 15946 1 15947
spec 15938 14884 15948
spec 15931 0 15949
mp 812 15950 948
+ 9075 15919
= 15952 14883
+ 3470 5251
= 15954 14899
+ 51 5251
+ 9139 15956
= 15957 14956
imp 15955 15958
imp 812 15959
+ 3483 5259
= 15961 8
+ 3606 5360
= 15963 868
imp 15962 15964
imp 812 15965
all 15966
+ 3499 5270
= 15968 8
+ 3614 5367
= 15970 382
imp 15969 15971
imp 873 15972
all 15973
all 15974
spec 10593 15919 10594
spec 15975 1 15976
spec 15967 14883 15977
spec 15960 8 15978
mp 812 15979 948
+ 8749 15918
= 15981 14882
+ 51 5250
+ 9182 15983
= 15984 14999
imp 8210 15985
imp 812 15986
= 8211 8
+ 3651 5402
= 15989 868
imp 15988 15990
imp 812 15991
all 15992
+ 3659 5409
= 15994 382
imp 8218 15995
imp 873 15996
all 15997
all 15998
spec 13944 15918 13945
spec 15999 1 16000
spec 15993 14882 16001
spec 15987 20 16002
mp 812 16003 948
+ 8748 15917
= 16005 14881
+ 51 790
+ 8888 16007
= 16008 15042
imp 5079 16009
imp 812 16010
= 5080 8
= 8237 868
imp 16012 16013
imp 812 16014
all 16015
= 8241 382
imp 5087 16017
imp 873 16018
all 16019
all 16020
spec 10657 15917 10658
spec 16021 1 16022
spec 16016 14881 16023
spec 16011 101 16024
mp 812 16025 948
+ 8747 15916
= 16027 14880
+ 55 789
+ 8929 16029
= 16030 15082
imp 5107 16031
imp 1045 16032
= 5108 8
= 5110 1060
imp 16034 16035
imp 1045 16036
all 16037
= 5116 382
imp 5115 16039
imp 1065 16040
all 16041
all 16042
spec 11317 15916 11318
spec 16043 54 16044
spec 16038 14880 16045
spec 16033 116 16046
mp 1045 16047 1101
+ 8746 15915
= 16049 14879
+ 55 788
+ 8970 16051
= 16052 15111
imp 5143 16053
imp 1045 16054
= 5144 8
= 5146 1060
imp 16056 16057
imp 1045 16058
all 16059
= 5152 382
imp 5151 16061
imp 1065 16062
all 16063
all 16064
spec 11353 15915 11354
spec 16065 54 16066
spec 16060 14879 16067
spec 16055 297 16068
mp 1045 16069 1101
spec 5185 473 5217
mp 5181 16071 5219
mp 5179 16072 5226
mp 16050 16070 16073
mp 16028 16048 16074
mp 16006 16026 16075
mp 15982 16004 16076
mp 15953 15980 16077
mp 15924 15951 16078
= 14817 15921
= 14808 0
= 15913 10737
imp 16081 16082
imp 3875 16083
= 14831 0
+ 54 14831
= 16086 11
imp 16085 16087
imp 3859 16088
all 16089
spec 3870 14817 3871
spec 16090 9077 16091
spec 16084 15921 16092
mp 9330 16093 10526
+ 14878 54
+ 773 16095
+ 772 16096
+ 787 16097
+ 466 16098
+ 770 16099
+ 51 16100
+ 16101 9077
+ 16100 9076
= 16103 15920
+ 775 54
+ 774 16105
+ 773 16106
+ 796 16107
+ 787 16108
+ 466 16109
+ 16110 3471
= 16111 5252
+ 51 16110
+ 16113 9087
= 16114 15927
imp 16112 16115
imp 812 16116
+ 814 54
+ 813 16118
+ 774 16119
+ 797 16120
+ 796 16121
+ 787 16122
+ 16123 3484
= 16124 8
+ 51 16123
+ 16126 3561
= 16127 868
imp 16125 16128
imp 812 16129
all 16130
+ 847 54
+ 846 16132
+ 813 16133
+ 798 16134
+ 797 16135
+ 796 16136
+ 16137 3500
= 16138 8
+ 51 16137
+ 16140 3569
= 16141 382
imp 16139 16142
imp 873 16143
all 16144
all 16145
+ 875 54
+ 874 16147
+ 846 16148
+ 799 16149
+ 798 16150
+ 797 16151
+ 16152 101
= 16153 8
+ 51 16152
+ 16155 914
= 16156 382
imp 16154 16157
imp 873 16158
all 16159
all 16160
all 16161
spec 930 16100 942
spec 16162 9076 16163
spec 16146 1 16164
spec 16131 15920 16165
spec 16117 0 16166
mp 812 16167 948
+ 16099 9075
= 16169 15919
+ 16109 3470
= 16171 5251
+ 51 16109
+ 16173 9139
= 16174 15956
imp 16172 16175
imp 812 16176
+ 16122 3483
= 16178 8
+ 51 16122
+ 16180 3606
= 16181 868
imp 16179 16182
imp 812 16183
all 16184
+ 16136 3499
= 16186 8
+ 51 16136
+ 16188 3614
= 16189 382
imp 16187 16190
imp 873 16191
all 16192
all 16193
+ 16151 101
= 16195 8
+ 51 16151
+ 16197 914
= 16198 382
imp 16196 16199
imp 873 16200
all 16201
all 16202
all 16203
spec 930 16099 942
spec 16204 9075 16205
spec 16194 1 16206
spec 16185 15919 16207
spec 16177 8 16208
mp 812 16209 948
+ 16098 8749
= 16211 15918
+ 16108 803
= 16213 5250
+ 51 16108
+ 16215 9182
= 16216 15983
imp 16214 16217
imp 812 16218
+ 16121 826
= 16220 8
+ 51 16121
+ 16222 3651
= 16223 868
imp 16221 16224
imp 812 16225
all 16226
+ 16135 859
= 16228 8
+ 51 16135
+ 16230 3659
= 16231 382
imp 16229 16232
imp 873 16233
all 16234
all 16235
+ 16150 101
= 16237 8
+ 51 16150
+ 16239 914
= 16240 382
imp 16238 16241
imp 873 16242
all 16243
all 16244
all 16245
spec 930 16098 942
spec 16246 8749 16247
spec 16236 1 16248
spec 16227 15918 16249
spec 16219 20 16250
mp 812 16251 948
+ 16097 8748
= 16253 15917
+ 16107 802
= 16255 790
+ 51 16107
+ 16257 8888
= 16258 16007
imp 16256 16259
imp 812 16260
+ 16120 825
= 16262 8
+ 51 16120
+ 16264 1110
= 16265 868
imp 16263 16266
imp 812 16267
all 16268
+ 16134 858
= 16270 8
+ 51 16134
+ 16272 1119
= 16273 382
imp 16271 16274
imp 873 16275
all 16276
all 16277
+ 16149 101
= 16279 8
+ 51 16149
+ 16281 914
= 16282 382
imp 16280 16283
imp 873 16284
all 16285
all 16286
all 16287
spec 930 16097 942
spec 16288 8748 16289
spec 16278 1 16290
spec 16269 15917 16291
spec 16261 101 16292
mp 812 16293 948
+ 16096 8747
= 16295 15916
+ 16106 801
= 16297 789
+ 55 16106
+ 16299 8929
= 16300 16029
imp 16298 16301
imp 1106 16302
+ 16119 824
= 16304 8
+ 55 16119
+ 16306 1180
= 16307 1060
imp 16305 16308
imp 1106 16309
all 16310
+ 16133 857
= 16312 8
+ 55 16133
+ 16314 1189
= 16315 382
imp 16313 16316
imp 1125 16317
all 16318
all 16319
+ 16148 101
= 16321 8
+ 55 16148
+ 16323 914
= 16324 382
imp 16322 16325
imp 1125 16326
all 16327
all 16328
all 16329
spec 1154 16096 1167
spec 16330 8747 16331
spec 16320 54 16332
spec 16311 15916 16333
spec 16303 116 16334
mp 1106 16335 1173
+ 16095 8746
= 16337 15915
+ 16105 800
= 16339 788
+ 55 16105
+ 16341 8970
= 16342 16051
imp 16340 16343
imp 1106 16344
+ 16118 823
= 16346 8
+ 55 16118
+ 16348 1226
= 16349 1060
imp 16347 16350
imp 1106 16351
all 16352
+ 16132 856
= 16354 8
+ 55 16132
+ 16356 1235
= 16357 382
imp 16355 16358
imp 1125 16359
all 16360
all 16361
+ 16147 101
= 16363 8
+ 55 16147
+ 16365 914
= 16366 382
imp 16364 16367
imp 1125 16368
all 16369
all 16370
all 16371
spec 1154 16095 1167
spec 16372 8746 16373
spec 16362 54 16374
spec 16353 15915 16375
spec 16345 297 16376
mp 1106 16377 1173
+ 1271 54
+ 16379 1273
= 16380 1272
imp 1757 16381
imp 1270 16382
= 16380 1280
imp 1763 16384
imp 1270 16385
all 16386
= 16380 382
imp 1763 16388
imp 1285 16389
all 16390
all 16391
+ 16379 914
= 16393 382
imp 1775 16394
imp 1285 16395
all 16396
all 16397
all 16398
spec 1308 54 1321
spec 16399 54 16400
spec 16392 523 16401
spec 16387 523 16402
spec 16383 473 16403
mp 1270 16404 1327
mp 1757 16405 1805
mp 16338 16378 16406
mp 16296 16336 16407
mp 16254 16294 16408
mp 16212 16252 16409
mp 16170 16210 16410
mp 16104 16168 16411
= 14816 16101
+ 770 16110
= 14807 16414
+ 16414 0
= 14808 16416
imp 3876 16417
imp 16415 16418
= 14830 8
= 14831 11
imp 3876 16421
imp 16420 16422
all 16423
= 14851 8
+ 14851 20
= 16426 11
imp 340 16427
imp 16425 16428
all 16429
all 16430
spec 462 14816 542
spec 16431 54 16432
spec 16424 16101 16433
spec 16419 9077 16434
= 14807 0
+ 787 9070
+ 466 16437
+ 770 16438
+ 51 16439
+ 16440 11869
+ 16439 11868
= 16442 16100
+ 1847 1390
= 16444 16110
+ 51 1847
+ 16446 11875
= 16447 16113
imp 16445 16448
imp 812 16449
+ 1863 1407
= 16451 8
+ 1945 1491
= 16453 868
imp 16452 16454
imp 812 16455
all 16456
+ 1882 1428
= 16458 8
+ 1953 1499
= 16460 382
imp 16459 16461
imp 873 16462
all 16463
all 16464
+ 1902 101
= 16466 8
+ 1962 914
= 16468 382
imp 16467 16469
imp 873 16470
all 16471
all 16472
all 16473
spec 930 16439 942
spec 16474 11868 16475
spec 16465 1 16476
spec 16457 16100 16477
spec 16450 0 16478
mp 812 16479 948
+ 16438 11867
= 16481 16099
+ 1846 1389
= 16483 16109
+ 51 1846
+ 16485 11914
= 16486 16173
imp 16484 16487
imp 812 16488
+ 1862 1406
= 16490 8
+ 1990 1536
= 16492 868
imp 16491 16493
imp 812 16494
all 16495
+ 1881 1427
= 16497 8
+ 1998 1544
= 16499 382
imp 16498 16500
imp 873 16501
all 16502
all 16503
+ 1901 101
= 16505 8
+ 2007 914
= 16507 382
imp 16506 16508
imp 873 16509
all 16510
all 16511
all 16512
spec 930 16438 942
spec 16513 11867 16514
spec 16504 1 16515
spec 16496 16099 16516
spec 16489 8 16517
mp 812 16518 948
+ 16437 11866
= 16520 16098
+ 1845 1388
= 16522 16108
+ 51 1845
+ 16524 11953
= 16525 16215
imp 16523 16526
imp 812 16527
+ 1861 1405
= 16529 8
+ 2035 1581
= 16531 868
imp 16530 16532
imp 812 16533
all 16534
+ 1880 1426
= 16536 8
+ 2043 1589
= 16538 382
imp 16537 16539
imp 873 16540
all 16541
all 16542
+ 1900 101
= 16544 8
+ 2052 914
= 16546 382
imp 16545 16547
imp 873 16548
all 16549
all 16550
all 16551
spec 930 16437 942
spec 16552 11866 16553
spec 16543 1 16554
spec 16535 16098 16555
spec 16528 20 16556
mp 812 16557 948
+ 9070 11865
= 16559 16097
+ 1844 1387
= 16561 16107
+ 51 1844
+ 16563 11992
= 16564 16257
imp 16562 16565
imp 812 16566
+ 1860 1404
= 16568 8
+ 2080 1626
= 16570 868
imp 16569 16571
imp 812 16572
all 16573
+ 1879 1425
= 16575 8
+ 2088 1634
= 16577 382
imp 16576 16578
imp 873 16579
all 16580
all 16581
+ 2097 914
= 16583 382
imp 9242 16584
imp 873 16585
all 16586
all 16587
all 16588
spec 930 9070 942
spec 16589 11865 16590
spec 16582 1 16591
spec 16574 16097 16592
spec 16567 101 16593
mp 812 16594 948
+ 9069 11864
= 16596 16096
+ 1843 1386
= 16598 16106
+ 9259 12029
= 16600 16299
imp 16599 16601
imp 1106 16602
+ 1859 1403
= 16604 8
+ 2125 1671
= 16606 1060
imp 16605 16607
imp 1106 16608
all 16609
+ 1878 1424
= 16611 8
+ 2132 1679
= 16613 382
imp 16612 16614
imp 1125 16615
all 16616
all 16617
spec 9282 11864 9283
spec 16618 54 16619
spec 16610 16096 16620
spec 16603 116 16621
mp 1106 16622 1173
+ 9068 8739
= 16624 16095
+ 1842 1378
= 16626 16105
+ 9291 12061
= 16628 16341
imp 16627 16629
imp 1106 16630
+ 1858 1396
= 16632 8
+ 2167 1716
= 16634 1060
imp 16633 16635
imp 1106 16636
all 16637
+ 1877 1417
= 16639 8
+ 2174 1724
= 16641 382
imp 16640 16642
imp 1125 16643
all 16644
all 16645
spec 9314 8739 9315
spec 16646 54 16647
spec 16638 16095 16648
spec 16631 297 16649
mp 1106 16650 1173
+ 2205 1758
= 16652 16379
imp 1045 16653
imp 1757 16654
= 16652 1280
imp 2210 16656
imp 1757 16657
all 16658
= 16652 382
imp 2210 16660
imp 1768 16661
all 16662
all 16663
+ 2205 1079
= 16665 382
imp 2220 16666
imp 1768 16667
all 16668
all 16669
all 16670
spec 1790 1 1791
spec 16671 54 16672
spec 16664 523 16673
spec 16659 54 16674
spec 16655 473 16675
mp 1757 16676 1805
mp 1045 16677 1101
mp 16625 16651 16678
mp 16597 16623 16679
mp 16560 16595 16680
mp 16521 16558 16681
mp 16482 16519 16682
mp 16443 16480 16683
= 14815 16440
= 757 1848
+ 1848 0
= 14807 16687
imp 12093 16688
imp 16686 16689
= 695 8
= 14830 11
imp 1819 16692
imp 16691 16693
all 16694
+ 717 20
= 16696 11
imp 340 16697
imp 2250 16698
all 16699
all 16700
spec 462 14815 542
spec 16701 608 16702
spec 16695 16440 16703
spec 16690 11869 16704
= 757 0
+ 9656 9367
+ 9655 9366
= 16708 16439
+ 9663 9377
= 16710 16446
imp 2375 16711
imp 812 16712
= 2376 8
= 2380 868
imp 16714 16715
imp 812 16716
all 16717
= 2388 382
imp 2385 16719
imp 873 16720
all 16721
all 16722
spec 12386 9366 12387
spec 16723 1 16724
spec 16718 16439 16725
spec 16713 0 16726
mp 812 16727 948
+ 9654 9365
= 16729 16438
+ 9703 9429
= 16731 16485
imp 2420 16732
imp 812 16733
= 2421 8
= 2425 868
imp 16735 16736
imp 812 16737
all 16738
= 2433 382
imp 2430 16740
imp 873 16741
all 16742
all 16743
spec 12417 9365 12418
spec 16744 1 16745
spec 16739 16438 16746
spec 16734 8 16747
mp 812 16748 948
+ 9653 9364
= 16750 16437
+ 9743 9472
= 16752 16524
imp 2465 16753
imp 812 16754
= 2466 8
= 2470 868
imp 16756 16757
imp 812 16758
all 16759
= 2478 382
imp 2475 16761
imp 873 16762
all 16763
all 16764
spec 12448 9364 12449
spec 16765 1 16766
spec 16760 16437 16767
spec 16755 20 16768
mp 812 16769 948
+ 9783 9513
= 16771 16563
imp 2510 16772
imp 812 16773
= 2515 868
imp 9518 16775
imp 812 16776
all 16777
= 2523 382
imp 2520 16779
imp 873 16780
all 16781
all 16782
spec 12477 9363 12478
spec 16783 1 16784
spec 16778 9070 16785
spec 16774 101 16786
mp 812 16787 948
mp 9511 16788 9616
mp 16751 16770 16789
mp 16730 16749 16790
mp 16709 16728 16791
= 757 12546
imp 9625 16793
imp 12545 16794
= 695 11
imp 2674 16796
imp 3225 16797
all 16798
spec 3236 8716 3237
spec 16799 9656 16800
spec 16795 9367 16801
mp 9921 16802 10116
mp 9621 16803 10503
subst 16706 16707 16440 16792 16804
mp 16685 16705 16805
mp 12090 16806 12559
subst 16436 16441 16101 16684 16807
mp 16413 16435 16808
mp 9330 16809 10526
subst 16081 16102 15921 16412 16810
mp 16080 16094 16811
subst 15914 15922 14885 16079 16812
spec 464 14817 542
subst 15911 15912 14885 16813 16814
mp 15887 15910 16815
mp 11120 16816 12764
subst 14877 15653 14885 15886 16817
subst 14877 14885 14868 15652 16818
mp 14874 14875 16819
intro 16820
mp 14829 14872 16821
+ 14819 0
= 16823 14807
imp 16824 83
all 16825
imp 16826 83
+ 14834 0
= 16828 14830
imp 16829 83
all 16830
imp 16831 83
+ 14830 8
= 14840 16833
imp 16834 83
all 16835
imp 16836 83
imp 14670 16837
imp 16832 16838
+ 15180 0
= 16840 14851
imp 16841 83
all 16842
imp 16843 83
+ 15182 0
+ 14851 8
= 16845 16846
imp 16847 83
all 16848
imp 16849 83
imp 97 16850
imp 16844 16851
all 16852
+ 739 6869
+ 16854 0
= 16855 101
imp 16856 83
all 16857
imp 16858 83
+ 16854 20
+ 16860 0
= 16861 124
imp 16862 83
all 16863
imp 16864 83
imp 97 16865
imp 16859 16866
all 16867
all 16868
spec 133 14867 542
spec 16869 14816 16870
spec 16853 608 16871
spec 16839 54 16872
+ 689 0
= 16874 757
imp 16875 83
all 16876
imp 16877 83
+ 679 0
= 16879 695
imp 16880 83
all 16881
imp 16882 83
+ 695 8
= 16828 16884
imp 16885 83
all 16886
imp 16887 83
imp 6965 16888
imp 16883 16889
+ 710 0
= 16891 717
imp 16892 83
all 16893
imp 16894 83
+ 15409 0
+ 717 8
= 16896 16897
imp 16898 83
all 16899
imp 16900 83
imp 97 16901
imp 16895 16902
all 16903
+ 739 0
= 16905 101
imp 16906 83
all 16907
imp 16908 83
+ 6176 0
= 16910 124
imp 16911 83
all 16912
imp 16913 83
imp 97 16914
imp 16909 16915
all 16916
all 16917
spec 133 14866 542
spec 16918 14815 16919
spec 16904 295 16920
spec 16890 608 16921
= 16879 7026
imp 16923 83
all 16924
imp 16925 83
imp 14670 16926
imp 14718 16927
spec 14740 608 14755
spec 16928 8716 16929
mp 12965 16930 542
mp 14656 16931 14769
mp 16878 16922 16932
mp 621 16933 542
mp 16827 16873 16934
mp 14797 16935 542
mp 14825 16822 16936
mp 14814 14818 16937
intro 16938
mp 14798 14806 16939
mp 14793 542 16940
mp 8605 14789 16941
intro 16942
= 14652 297
imp 16944 83
all 16945
imp 16946 83
imp 16947 83
spec 14804 116 14805
+ 617 297
s 16950
+ 16951 0
= 16952 16950
imp 16953 83
all 16954
imp 16955 83
+ 608 116
spec 161 16957 542
+ 298 617
+ 16959 0
= 16960 16950
imp 16961 83
all 16962
imp 16963 83
= 16952 16959
imp 16965 83
all 16966
imp 16967 83
+ 631 473
s 16969
+ 16970 0
+ 718 631
= 16971 16972
imp 16973 83
all 16974
imp 16975 83
+ 16972 0
= 16977 8
imp 16978 83
all 16979
imp 16980 83
= 16971 8
imp 16982 83
all 16983
imp 16984 83
imp 16981 16985
imp 16976 16986
+ 709 616
s 16988
+ 16989 0
= 16990 20
imp 16991 83
all 16992
imp 16993 83
= 16990 8
imp 16995 83
all 16996
imp 16997 83
imp 97 16998
imp 16994 16999
all 17000
+ 295 608
s 16957
spec 114 17003 542
spec 17001 17002 17004
spec 16987 16957 17005
+ 17003 1
= 17007 17002
spec 16966 1 542
+ 16951 1
= 17010 0
+ 797 8730
+ 772 17012
+ 787 17013
+ 466 17014
+ 770 17015
+ 51 17016
= 0 16959
= 16959 0
+ 15200 11869
+ 15199 11868
= 17021 17016
+ 15207 1390
+ 798 8757
+ 773 17024
+ 796 17025
+ 787 17026
+ 466 17027
= 17023 17028
+ 15211 11875
+ 51 17028
= 17030 17031
imp 17029 17032
imp 812 17033
+ 15219 1407
= 17035 8
+ 15222 1491
= 17037 868
imp 17036 17038
imp 812 17039
all 17040
+ 15231 1428
= 17042 8
+ 15234 1499
= 17044 382
imp 17043 17045
imp 873 17046
all 17047
all 17048
+ 846 885
+ 799 17050
+ 798 17051
+ 797 17052
+ 17053 101
= 17054 8
+ 51 17053
+ 17056 914
= 17057 382
imp 17055 17058
imp 873 17059
all 17060
all 17061
all 17062
spec 930 15199 942
spec 17063 11868 17064
spec 17049 1 17065
spec 17041 17016 17066
spec 17034 0 17067
mp 812 17068 948
+ 15198 11867
= 17070 17015
+ 15206 1389
= 17072 17027
+ 15261 11914
+ 51 17027
= 17074 17075
imp 17073 17076
imp 812 17077
+ 15218 1406
= 17079 8
+ 15268 1536
= 17081 868
imp 17080 17082
imp 812 17083
all 17084
+ 15230 1427
= 17086 8
+ 15276 1544
= 17088 382
imp 17087 17089
imp 873 17090
all 17091
all 17092
+ 17052 101
= 17094 8
+ 51 17052
+ 17096 914
= 17097 382
imp 17095 17098
imp 873 17099
all 17100
all 17101
all 17102
spec 930 15198 942
spec 17103 11867 17104
spec 17093 1 17105
spec 17085 17015 17106
spec 17078 8 17107
mp 812 17108 948
+ 15197 11866
= 17110 17014
+ 15205 1388
= 17112 17026
+ 15303 11953
+ 51 17026
= 17114 17115
imp 17113 17116
imp 812 17117
+ 15217 1405
= 17119 8
+ 15310 1581
= 17121 868
imp 17120 17122
imp 812 17123
all 17124
+ 15229 1426
= 17126 8
+ 15318 1589
= 17128 382
imp 17127 17129
imp 873 17130
all 17131
all 17132
+ 17051 101
= 17134 8
+ 51 17051
+ 17136 914
= 17137 382
imp 17135 17138
imp 873 17139
all 17140
all 17141
all 17142
spec 930 15197 942
spec 17143 11866 17144
spec 17133 1 17145
spec 17125 17014 17146
spec 17118 20 17147
mp 812 17148 948
+ 15196 11865
= 17150 17013
+ 15204 1387
= 17152 17025
+ 15342 11992
+ 51 17025
= 17154 17155
imp 17153 17156
imp 812 17157
+ 15216 1404
= 17159 8
+ 15349 1626
= 17161 868
imp 17160 17162
imp 812 17163
all 17164
+ 15228 1425
= 17166 8
+ 15357 1634
= 17168 382
imp 17167 17169
imp 873 17170
all 17171
all 17172
+ 17050 101
= 17174 8
+ 51 17050
+ 17176 914
= 17177 382
imp 17175 17178
imp 873 17179
all 17180
all 17181
all 17182
spec 930 15196 942
spec 17183 11865 17184
spec 17173 1 17185
spec 17165 17013 17186
spec 17158 101 17187
mp 812 17188 948
+ 8747 11864
= 17190 17012
+ 801 1386
= 17192 17024
+ 15369 12029
+ 55 17024
= 17194 17195
imp 17193 17196
imp 1106 17197
+ 824 1403
= 17199 8
+ 15374 1671
= 17201 1060
imp 17200 17202
imp 1106 17203
all 17204
+ 857 1424
= 17206 8
+ 15380 1679
= 17208 382
imp 17207 17209
imp 1125 17210
all 17211
all 17212
+ 55 885
+ 17214 914
= 17215 382
imp 10681 17216
imp 1125 17217
all 17218
all 17219
all 17220
spec 1154 8747 1167
spec 17221 11864 17222
spec 17213 54 17223
spec 17205 17012 17224
spec 17198 116 17225
mp 1106 17226 1173
+ 8970 12061
+ 51 8757
= 17228 17229
imp 11327 17230
imp 812 17231
+ 1226 1716
= 17233 868
imp 11333 17234
imp 812 17235
all 17236
+ 1235 1724
= 17238 382
imp 11340 17239
imp 873 17240
all 17241
all 17242
spec 10719 8739 10720
spec 17243 1 17244
spec 17237 8730 17245
spec 17232 297 17246
mp 812 17247 948
mp 11325 17248 11386
mp 17191 17227 17249
mp 17151 17189 17250
mp 17111 17149 17251
mp 17071 17109 17252
mp 17022 17069 17253
+ 770 15207
= 298 17255
+ 17255 0
= 16959 17257
imp 12093 17258
imp 17256 17259
= 718 8
= 16972 11
imp 1819 17262
imp 17261 17263
all 17264
= 1363 8
+ 1363 20
= 17267 11
imp 340 17268
imp 17266 17269
all 17270
all 17271
spec 462 295 542
spec 17272 608 17273
spec 17265 15200 17274
spec 17260 11869 17275
mp 15397 17276 15644
mp 12090 17277 12559
subst 17019 17020 17017 17254 17278
refl 17002
law 17280
subst 17018 17002 17017 17279 17281
+ 17017 10818
+ 17016 10817
= 17284 17016
+ 17028 6447
= 17286 17028
+ 17031 10824
= 17288 17031
imp 17287 17289
imp 812 17290
+ 799 10829
+ 774 17292
+ 797 17293
+ 796 17294
+ 787 17295
+ 17296 6454
= 17297 8
+ 51 17296
+ 17299 6512
= 17300 868
imp 17298 17301
imp 812 17302
all 17303
+ 822 10843
+ 813 17305
+ 798 17306
+ 797 17307
+ 796 17308
+ 17309 6464
= 17310 8
+ 51 17309
+ 17312 6519
= 17313 382
imp 17311 17314
imp 873 17315
all 17316
all 17317
+ 855 10858
+ 846 17319
+ 799 17320
+ 798 17321
+ 797 17322
+ 17323 101
= 17324 8
+ 51 17323
+ 17326 914
= 17327 382
imp 17325 17328
imp 873 17329
all 17330
all 17331
all 17332
spec 930 17016 942
spec 17333 10817 17334
spec 17318 1 17335
spec 17304 17016 17336
spec 17291 0 17337
mp 812 17338 948
+ 17015 10816
= 17340 17015
+ 17027 6446
= 17342 17027
+ 17075 10884
= 17344 17075
imp 17343 17345
imp 812 17346
+ 17295 6453
= 17348 8
+ 51 17295
+ 17350 6554
= 17351 868
imp 17349 17352
imp 812 17353
all 17354
+ 17308 6463
= 17356 8
+ 51 17308
+ 17358 6561
= 17359 382
imp 17357 17360
imp 873 17361
all 17362
all 17363
+ 17322 101
= 17365 8
+ 51 17322
+ 17367 914
= 17368 382
imp 17366 17369
imp 873 17370
all 17371
all 17372
all 17373
spec 930 17015 942
spec 17374 10816 17375
spec 17364 1 17376
spec 17355 17015 17377
spec 17347 8 17378
mp 812 17379 948
+ 17014 10531
= 17381 17014
+ 17026 4292
= 17383 17026
+ 17115 10926
= 17385 17115
imp 17384 17386
imp 812 17387
+ 17294 4300
= 17389 8
+ 51 17294
+ 17391 6596
= 17392 868
imp 17390 17393
imp 812 17394
all 17395
+ 17307 4311
= 17397 8
+ 51 17307
+ 17399 6603
= 17400 382
imp 17398 17401
imp 873 17402
all 17403
all 17404
+ 17321 101
= 17406 8
+ 51 17321
+ 17408 914
= 17409 382
imp 17407 17410
imp 873 17411
all 17412
all 17413
all 17414
spec 930 17014 942
spec 17415 10531 17416
spec 17405 1 17417
spec 17396 17014 17418
spec 17388 20 17419
mp 812 17420 948
+ 17013 9648
= 17422 17013
+ 17025 3474
= 17424 17025
+ 17155 10634
= 17426 17155
imp 17425 17427
imp 812 17428
+ 17293 3486
= 17430 8
+ 51 17293
+ 17432 4442
= 17433 868
imp 17431 17434
imp 812 17435
all 17436
+ 17306 3502
= 17438 8
+ 51 17306
+ 17440 4447
= 17441 382
imp 17439 17442
imp 873 17443
all 17444
all 17445
+ 17320 101
= 17447 8
+ 51 17320
+ 17449 914
= 17450 382
imp 17448 17451
imp 873 17452
all 17453
all 17454
all 17455
spec 930 17013 942
spec 17456 9648 17457
spec 17446 1 17458
spec 17437 17013 17459
spec 17429 101 17460
mp 812 17461 948
+ 17012 9647
= 17463 17012
+ 17024 2821
= 17465 17024
+ 17195 9822
= 17467 17195
imp 17466 17468
imp 1106 17469
+ 17292 2836
= 17471 8
+ 55 17292
+ 17473 3738
= 17474 1060
imp 17472 17475
imp 1106 17476
all 17477
+ 17305 2855
= 17479 8
+ 55 17305
+ 17481 3745
= 17482 382
imp 17480 17483
imp 1125 17484
all 17485
all 17486
+ 17319 101
= 17488 8
+ 55 17319
+ 17490 914
= 17491 382
imp 17489 17492
imp 1125 17493
all 17494
all 17495
all 17496
spec 1154 17012 1167
spec 17497 9647 17498
spec 17487 54 17499
spec 17478 17012 17500
spec 17470 116 17501
mp 1106 17502 1173
+ 17229 9861
= 17504 17229
imp 11049 17505
imp 812 17506
+ 51 10829
+ 17508 3144
= 17509 868
imp 11055 17510
imp 812 17511
all 17512
+ 51 10843
+ 17514 3151
= 17515 382
imp 11063 17516
imp 873 17517
all 17518
all 17519
+ 51 10858
+ 17521 914
= 17522 382
imp 11072 17523
imp 873 17524
all 17525
all 17526
all 17527
spec 930 8730 942
spec 17528 9361 17529
spec 17520 1 17530
spec 17513 8730 17531
spec 17507 297 17532
mp 812 17533 948
mp 11047 17534 11113
mp 17464 17503 17535
mp 17423 17462 17536
mp 17382 17421 17537
mp 17341 17380 17538
mp 17285 17339 17539
= 17003 17017
+ 770 17028
= 16951 17542
+ 17542 0
= 17010 17544
imp 6770 17545
imp 17543 17546
= 16970 8
+ 16970 1
= 17549 11
imp 6770 17550
imp 17548 17551
all 17552
= 16989 8
+ 16989 20
= 17555 11
imp 340 17556
imp 17554 17557
all 17558
all 17559
spec 462 17003 542
spec 17560 1 17561
spec 17553 17017 17562
spec 17547 10818 17563
= 16951 0
+ 54 16957
+ 54 16950
= 17567 0
+ 772 11864
+ 787 17569
+ 466 17570
+ 770 17571
+ 51 17572
+ 9077 17573
+ 9076 17572
= 17575 17016
+ 773 1386
+ 796 17577
+ 787 17578
+ 466 17579
+ 3471 17580
= 17581 17028
+ 51 17580
+ 9087 17583
= 17584 17031
imp 17582 17585
imp 812 17586
+ 774 1403
+ 797 17588
+ 796 17589
+ 787 17590
+ 3484 17591
= 17592 8
+ 51 17591
+ 3561 17594
= 17595 868
imp 17593 17596
imp 812 17597
all 17598
+ 813 1424
+ 798 17600
+ 797 17601
+ 796 17602
+ 3500 17603
= 17604 8
+ 51 17603
+ 3569 17606
= 17607 382
imp 17605 17608
imp 873 17609
all 17610
all 17611
spec 10561 17572 10562
spec 17612 1 17613
spec 17599 17016 17614
spec 17587 0 17615
mp 812 17616 948
+ 9075 17571
= 17618 17015
+ 3470 17579
= 17620 17027
+ 51 17579
+ 9139 17622
= 17623 17075
imp 17621 17624
imp 812 17625
+ 3483 17590
= 17627 8
+ 51 17590
+ 3606 17629
= 17630 868
imp 17628 17631
imp 812 17632
all 17633
+ 3499 17602
= 17635 8
+ 51 17602
+ 3614 17637
= 17638 382
imp 17636 17639
imp 873 17640
all 17641
all 17642
spec 10593 17571 10594
spec 17643 1 17644
spec 17634 17015 17645
spec 17626 8 17646
mp 812 17647 948
+ 8749 17570
= 17649 17014
+ 803 17578
= 17651 17026
+ 51 17578
+ 9182 17653
= 17654 17115
imp 17652 17655
imp 812 17656
+ 826 17589
= 17658 8
+ 51 17589
+ 3651 17660
= 17661 868
imp 17659 17662
imp 812 17663
all 17664
+ 859 17601
= 17666 8
+ 51 17601
+ 3659 17668
= 17669 382
imp 17667 17670
imp 873 17671
all 17672
all 17673
spec 13944 17570 13945
spec 17674 1 17675
spec 17665 17014 17676
spec 17657 20 17677
mp 812 17678 948
+ 8748 17569
= 17680 17013
+ 802 17577
= 17682 17025
+ 51 17577
+ 8888 17684
= 17685 17155
imp 17683 17686
imp 812 17687
+ 825 17588
= 17689 8
+ 51 17588
+ 1110 17691
= 17692 868
imp 17690 17693
imp 812 17694
all 17695
+ 858 17600
= 17697 8
+ 51 17600
+ 1119 17699
= 17700 382
imp 17698 17701
imp 873 17702
all 17703
all 17704
spec 10657 17569 10658
spec 17705 1 17706
spec 17696 17013 17707
spec 17688 101 17708
mp 812 17709 948
+ 55 1386
+ 8929 17711
= 17712 17195
imp 17193 17713
imp 1045 17714
+ 55 1403
+ 1180 17716
= 17717 1060
imp 17200 17718
imp 1045 17719
all 17720
+ 55 1424
+ 1189 17722
= 17723 382
imp 17207 17724
imp 1065 17725
all 17726
all 17727
spec 11317 11864 11318
spec 17728 54 17729
spec 17721 17012 17730
spec 17715 116 17731
mp 1045 17732 1101
mp 17191 17733 17249
mp 17681 17710 17734
mp 17650 17679 17735
mp 17619 17648 17736
mp 17576 17617 17737
= 16957 17573
= 16950 0
= 17567 10737
imp 17740 17741
imp 3875 17742
= 16969 0
+ 54 16969
= 17745 11
imp 17744 17746
imp 3859 17747
all 17748
spec 3870 16957 3871
spec 17749 9077 17750
spec 17743 17573 17751
mp 9330 17752 10526
+ 11869 10129
+ 11868 10128
= 17755 17572
+ 1390 2825
= 17757 17580
+ 11875 10134
= 17759 17583
imp 17758 17760
imp 812 17761
+ 1407 2840
= 17763 8
+ 1491 2920
= 17765 868
imp 17764 17766
imp 812 17767
all 17768
+ 1428 2859
= 17770 8
+ 1499 2928
= 17772 382
imp 17771 17773
imp 873 17774
all 17775
all 17776
spec 14307 10128 14308
spec 17777 1 17778
spec 17769 17572 17779
spec 17762 0 17780
mp 812 17781 948
+ 11867 10127
= 17783 17571
+ 1389 2824
= 17785 17579
+ 11914 10167
= 17787 17622
imp 17786 17788
imp 812 17789
+ 1406 2839
= 17791 8
+ 1536 2965
= 17793 868
imp 17792 17794
imp 812 17795
all 17796
+ 1427 2858
= 17798 8
+ 1544 2973
= 17800 382
imp 17799 17801
imp 873 17802
all 17803
all 17804
spec 14345 10127 14346
spec 17805 1 17806
spec 17797 17571 17807
spec 17790 8 17808
mp 812 17809 948
+ 11866 10126
= 17811 17570
+ 1388 2823
= 17813 17578
+ 11953 10200
= 17815 17653
imp 17814 17816
imp 812 17817
+ 1405 2838
= 17819 8
+ 1581 3010
= 17821 868
imp 17820 17822
imp 812 17823
all 17824
+ 1426 2857
= 17826 8
+ 1589 3018
= 17828 382
imp 17827 17829
imp 873 17830
all 17831
all 17832
spec 14383 10126 14384
spec 17833 1 17834
spec 17825 17570 17835
spec 17818 20 17836
mp 812 17837 948
+ 11865 10125
= 17839 17569
+ 1387 2822
= 17841 17577
+ 11992 10233
= 17843 17684
imp 17842 17844
imp 812 17845
+ 1404 2837
= 17847 8
+ 1626 3055
= 17849 868
imp 17848 17850
imp 812 17851
all 17852
+ 1425 2856
= 17854 8
+ 1634 3063
= 17856 382
imp 17855 17857
imp 873 17858
all 17859
all 17860
spec 14421 10125 14422
spec 17861 1 17862
spec 17853 17569 17863
spec 17846 101 17864
mp 812 17865 948
+ 11864 9647
= 17867 11864
+ 1386 2821
= 17869 1386
+ 12029 10266
= 17871 17711
imp 17870 17872
imp 1045 17873
+ 1403 2836
= 17875 8
+ 1671 3100
= 17877 1060
imp 17876 17878
imp 1045 17879
all 17880
+ 1424 2855
= 17882 8
+ 1679 3108
= 17884 382
imp 17883 17885
imp 1065 17886
all 17887
all 17888
spec 14459 9647 14460
spec 17889 54 17890
spec 17881 11864 17891
spec 17874 116 17892
mp 1045 17893 1101
+ 12061 9861
= 17895 12061
imp 11598 17896
imp 812 17897
+ 1716 3144
= 17899 868
imp 11604 17900
imp 812 17901
all 17902
+ 1724 3151
= 17904 382
imp 11611 17905
imp 873 17906
all 17907
all 17908
+ 1733 914
= 17910 382
imp 8992 17911
imp 873 17912
all 17913
all 17914
all 17915
spec 930 8739 942
spec 17916 9361 17917
spec 17909 1 17918
spec 17903 8739 17919
spec 17898 297 17920
mp 812 17921 948
mp 11596 17922 11641
mp 17868 17894 17923
mp 17840 17866 17924
mp 17812 17838 17925
mp 17784 17810 17926
mp 17756 17782 17927
= 16950 14501
imp 3854 17929
imp 14500 17930
= 16969 11
imp 3220 17932
imp 14505 17933
all 17934
spec 14516 116 14517
spec 17935 11869 17936
spec 17931 10129 17937
mp 12090 17938 12559
mp 10334 17939 10501
subst 17740 17754 17573 17928 17940
mp 17739 17753 17941
subst 17568 17574 17017 17738 17942
spec 464 16957 542
subst 17565 17566 17017 17943 17944
mp 17541 17564 17945
mp 11120 17946 12764
subst 17011 17283 17017 17540 17947
subst 17011 17017 17002 17282 17948
mp 17008 17009 17949
intro 17950
mp 16968 17006 17951
= 16977 14671
imp 17953 83
all 17954
imp 17955 83
imp 14670 17956
imp 8580 17957
= 8582 709
imp 17959 83
all 17960
imp 17961 83
+ 17267 0
= 17963 14684
imp 17964 83
all 17965
imp 17966 83
imp 97 17967
imp 17962 17968
all 17969
+ 6869 0
= 17971 101
imp 17972 83
all 17973
imp 17974 83
+ 6869 20
+ 17976 0
= 17977 124
imp 17978 83
all 17979
imp 17980 83
imp 97 17981
imp 17975 17982
all 17983
all 17984
spec 133 295 542
spec 17985 608 17986
spec 17970 608 17987
spec 17958 116 17988
mp 621 17989 542
mp 16947 17990 542
mp 16964 17952 17991
mp 16956 16958 17992
intro 17993
mp 16948 16949 17994
mp 621 542 17995
mp 515 16943 17996
mp 615 542 17997
intro 17998
mp 622 8604 17999
intro 18000
dne 18001
mp 615 542 18002
intro 18003
gen 18004
mp 613 542 18005
intro 18006
dne 18007
mp 607 542 18008
intro 18009
gen 18010
mp 560 542 18011
intro 18012
dne 18013
intro 18014
mp 601 542 542
intro 18016
intro 18017
mp 603 542 18018
intro 18019
dne 18020
mp 601 18015 18021
intro 18022
mp 596 542 542
intro 18024
intro 18025
mp 603 542 18026
intro 18027
dne 18028
mp 596 18023 18029
intro 18030
mp 587 542 542
intro 18032
intro 18033
mp 589 542 18034
intro 18035
dne 18036
mp 587 18031 18037
intro 18038
mp 582 542 542
intro 18040
intro 18041
mp 589 542 18042
intro 18043
dne 18044
mp 582 18039 18045
intro 18046
mp 561 542 542
intro 18048
intro 18049
mp 563 542 18050
intro 18051
dne 18052
mp 561 18047 18053
intro 18054
mp 555 542 542
intro 18056
intro 18057
mp 563 542 18058
intro 18059
dne 18060
mp 555 18055 18061
intro 18062
= 572 1
imp 18064 83
all 18065
imp 18066 83
imp 18067 83
+ 608 0
= 18069 8
imp 18070 83
all 18071
imp 18072 83
imp 18073 83
= 10 608
imp 18075 83
all 18076
imp 18077 83
imp 18074 18078
spec 293 545 542
spec 18079 1 18080
= 196 1
imp 18082 83
all 18083
imp 18084 83
spec 161 1 542
= 196 608
imp 18087 83
all 18088
imp 18089 83
imp 18073 200
imp 18090 18091
imp 97 200
imp 278 18093
all 18094
spec 114 54 542
spec 18095 545 18096
spec 18092 1 18097
= 3468 545
spec 549 116 542
+ 772 54
+ 787 18101
+ 466 18102
+ 770 18103
+ 51 18104
= 0 501
= 501 0
+ 772 1
+ 787 18108
+ 466 18109
+ 770 18110
+ 51 18111
+ 796 54
+ 787 18113
+ 466 18114
+ 770 18115
+ 51 18116
+ 18112 18117
+ 18111 18116
= 18119 18104
+ 773 1
+ 796 18121
+ 787 18122
+ 466 18123
+ 797 54
+ 796 18125
+ 787 18126
+ 466 18127
+ 18124 18128
+ 773 54
+ 796 18130
+ 787 18131
+ 466 18132
= 18129 18133
+ 51 18124
+ 51 18128
+ 18135 18136
+ 51 18133
= 18137 18138
imp 18134 18139
imp 812 18140
= 12424 8
+ 51 9653
+ 51 8749
+ 18143 18144
= 18145 868
imp 18142 18146
imp 812 18147
all 18148
= 4148 8
= 12426 382
imp 18150 18151
imp 873 18152
all 18153
all 18154
+ 2288 101
= 18156 8
+ 2468 914
= 18158 382
imp 18157 18159
imp 873 18160
all 18161
all 18162
all 18163
spec 930 18111 942
spec 18164 18116 18165
spec 18155 1 18166
spec 18149 18104 18167
spec 18141 0 18168
mp 812 18169 948
+ 18110 18115
= 18171 18103
+ 18123 18127
= 18173 18132
+ 51 18123
+ 51 18127
+ 18175 18176
+ 51 18132
= 18177 18178
imp 18174 18179
imp 812 18180
= 12455 8
+ 51 9356
+ 51 8748
+ 18183 18184
= 18185 868
imp 18182 18186
imp 812 18187
all 18188
= 4176 8
= 12457 382
imp 18190 18191
imp 873 18192
all 18193
all 18194
+ 2287 101
= 18196 8
+ 2513 914
= 18198 382
imp 18197 18199
imp 873 18200
all 18201
all 18202
all 18203
spec 930 18110 942
spec 18204 18115 18205
spec 18195 1 18206
spec 18189 18103 18207
spec 18181 8 18208
mp 812 18209 948
+ 18109 18114
= 18211 18102
+ 18122 18126
= 18213 18131
+ 51 18122
+ 51 18126
+ 18215 18216
+ 51 18131
= 18217 18218
imp 18214 18219
imp 812 18220
= 12484 8
+ 51 9355
+ 51 8747
+ 18223 18224
= 18225 868
imp 18222 18226
imp 812 18227
all 18228
= 4204 8
= 12486 382
imp 18230 18231
imp 873 18232
all 18233
all 18234
+ 2286 101
= 18236 8
+ 2558 914
= 18238 382
imp 18237 18239
imp 873 18240
all 18241
all 18242
all 18243
spec 930 18109 942
spec 18244 18114 18245
spec 18235 1 18246
spec 18229 18102 18247
spec 18221 20 18248
mp 812 18249 948
+ 18108 18113
= 18251 18101
+ 18121 18125
= 18253 18130
+ 51 18121
+ 51 18125
+ 18255 18256
+ 51 18130
= 18257 18258
imp 18254 18259
imp 812 18260
= 9289 8
+ 51 9068
+ 51 8746
+ 18263 18264
= 18265 868
imp 18262 18266
imp 812 18267
all 18268
= 2163 8
= 12513 382
imp 18270 18271
imp 873 18272
all 18273
all 18274
+ 1858 101
= 18276 8
+ 2603 914
= 18278 382
imp 18277 18279
imp 873 18280
all 18281
all 18282
all 18283
spec 930 18108 942
spec 18284 18113 18285
spec 18275 1 18286
spec 18269 18101 18287
spec 18261 101 18288
mp 812 18289 948
spec 2209 116 2231
mp 1106 18291 1173
mp 1045 18292 1101
mp 18252 18290 18293
mp 18212 18250 18294
mp 18172 18210 18295
mp 18120 18170 18296
= 54 18117
= 116 18112
+ 770 18124
= 297 18300
+ 18300 0
= 501 18302
imp 3876 18303
imp 18301 18304
= 608 11
imp 3876 18306
imp 9933 18307
all 18308
spec 12352 54 12353
spec 18309 18112 18310
spec 18305 18117 18311
= 0 18300
= 18300 0
+ 1 18111
+ 1 18124
= 18316 5
= 18124 0
+ 1 18110
+ 1 18123
= 18320 5
= 18123 0
+ 1 18109
+ 1 18122
= 18324 5
= 18122 0
+ 1 18108
+ 1 18121
= 18328 5
= 18121 0
= 18121 2
refl 18108
law 18332
subst 18331 772 116 4009 18333
subst 18330 3984 116 3986 18334
refl 18327
law 18336
subst 18329 18108 116 18335 18337
+ 0 18121
= 18122 18339
refl 18109
law 18341
subst 18340 787 1 2774 18342
subst 18326 18327 628 18338 18343
subst 18326 628 116 3967 18344
refl 18323
law 18346
subst 18325 18109 116 18345 18347
+ 0 18122
= 18123 18349
refl 18110
law 18351
subst 18350 466 1 2785 18352
subst 18322 18323 628 18348 18353
subst 18322 628 116 3967 18354
refl 18319
law 18356
subst 18321 18110 116 18355 18357
+ 0 18123
= 18124 18359
refl 18111
law 18361
subst 18360 770 1 2796 18362
subst 18318 18319 628 18358 18363
subst 18318 628 116 3967 18364
refl 18315
law 18366
subst 18317 18111 116 18365 18367
+ 0 18124
= 18300 18369
refl 18112
law 18371
subst 18370 51 1 2807 18372
subst 18314 18315 628 18368 18373
subst 18314 628 116 3967 18374
subst 18313 18112 116 18375 18372
mp 18299 18312 18376
= 54 18116
spec 3879 18116 3881
= 54 18115
spec 3885 18115 3891
= 54 18114
spec 3895 18114 3901
= 54 18113
spec 3905 18113 3911
spec 3915 54 3921
mp 3943 18386 3954
mp 18384 18385 18387
mp 18382 18383 18388
mp 18380 18381 18389
mp 18378 18379 18390
mp 18298 18377 18391
subst 18107 18118 18105 18297 18392
refl 545
law 18394
subst 18106 545 18105 18393 18395
+ 18117 18112
+ 18116 18111
= 18398 18104
+ 18128 18124
= 18400 18133
+ 18136 18135
= 18402 18138
imp 18401 18403
imp 812 18404
+ 8749 9653
= 18406 8
+ 18144 18143
= 18408 868
imp 18407 18409
imp 812 18410
all 18411
+ 803 2270
= 18413 8
+ 9182 9743
= 18415 382
imp 18414 18416
imp 873 18417
all 18418
all 18419
+ 826 101
= 18421 8
+ 3651 914
= 18423 382
imp 18422 18424
imp 873 18425
all 18426
all 18427
all 18428
spec 930 18116 942
spec 18429 18111 18430
spec 18420 1 18431
spec 18412 18104 18432
spec 18405 0 18433
mp 812 18434 948
+ 18115 18110
= 18436 18103
+ 18127 18123
= 18438 18132
+ 18176 18175
= 18440 18178
imp 18439 18441
imp 812 18442
+ 8748 9356
= 18444 8
+ 18184 18183
= 18446 868
imp 18445 18447
imp 812 18448
all 18449
+ 802 2269
= 18451 8
+ 8888 9783
= 18453 382
imp 18452 18454
imp 873 18455
all 18456
all 18457
+ 825 101
= 18459 8
+ 1110 914
= 18461 382
imp 18460 18462
imp 873 18463
all 18464
all 18465
all 18466
spec 930 18115 942
spec 18467 18110 18468
spec 18458 1 18469
spec 18450 18103 18470
spec 18443 8 18471
mp 812 18472 948
+ 18114 18109
= 18474 18102
+ 18126 18122
= 18476 18131
+ 18216 18215
= 18478 18218
imp 18477 18479
imp 812 18480
+ 8747 9355
= 18482 8
+ 18224 18223
= 18484 868
imp 18483 18485
imp 812 18486
all 18487
+ 801 2268
= 18489 8
+ 8929 9550
= 18491 382
imp 18490 18492
imp 873 18493
all 18494
all 18495
+ 824 101
= 18497 8
+ 1180 914
= 18499 382
imp 18498 18500
imp 873 18501
all 18502
all 18503
all 18504
spec 930 18114 942
spec 18505 18109 18506
spec 18496 1 18507
spec 18488 18102 18508
spec 18481 20 18509
mp 812 18510 948
+ 18113 18108
= 18512 18101
+ 18125 18121
= 18514 18130
+ 18256 18255
= 18516 18258
imp 18515 18517
imp 812 18518
+ 8746 9068
= 18520 8
+ 18264 18263
= 18522 868
imp 18521 18523
imp 812 18524
all 18525
+ 800 1842
= 18527 8
+ 8970 9583
= 18529 382
imp 18528 18530
imp 873 18531
all 18532
all 18533
+ 823 101
= 18535 8
+ 1226 914
= 18537 382
imp 18536 18538
imp 873 18539
all 18540
all 18541
all 18542
spec 930 18113 942
spec 18543 18108 18544
spec 18534 1 18545
spec 18526 18101 18546
spec 18519 101 18547
mp 812 18548 948
+ 1273 2205
= 18550 1758
imp 1106 18551
imp 1045 18552
= 18550 1060
imp 3819 18554
imp 1045 18555
all 18556
= 18550 382
imp 3819 18558
imp 1065 18559
all 18560
all 18561
spec 11379 1 11380
spec 18562 54 18563
spec 18557 54 18564
spec 18553 116 18565
mp 1045 18566 1101
mp 1106 18567 1173
mp 18513 18549 18568
mp 18475 18511 18569
mp 18437 18473 18570
mp 18399 18435 18571
+ 770 18128
= 54 18573
+ 18573 0
= 1155 18575
imp 3854 18576
imp 18574 18577
spec 3864 18117 3872
spec 18578 18112 18579
= 1105 0
+ 796 1
+ 787 18582
+ 466 18583
+ 770 18584
+ 51 18585
+ 18117 18586
+ 18116 18585
= 18588 18116
+ 797 1
+ 796 18590
+ 787 18591
+ 466 18592
+ 18128 18593
= 18594 18128
+ 51 18593
+ 18136 18596
= 18597 18136
imp 18595 18598
imp 812 18599
= 10600 8
+ 51 10531
+ 18144 18602
= 18603 868
imp 18601 18604
imp 812 18605
all 18606
= 4403 8
+ 9182 10926
= 18609 382
imp 18608 18610
imp 873 18611
all 18612
all 18613
spec 18429 18585 18430
spec 18614 1 18615
spec 18607 18116 18616
spec 18600 0 18617
mp 812 18618 948
+ 18115 18584
= 18620 18115
+ 18127 18592
= 18622 18127
+ 51 18592
+ 18176 18624
= 18625 18176
imp 18623 18626
imp 812 18627
= 10632 8
+ 51 9648
+ 18184 18630
= 18631 868
imp 18629 18632
imp 812 18633
all 18634
= 3692 8
= 10635 382
imp 18636 18637
imp 873 18638
all 18639
all 18640
spec 18467 18584 18468
spec 18641 1 18642
spec 18635 18115 18643
spec 18628 8 18644
mp 812 18645 948
+ 18114 18583
= 18647 18114
+ 18126 18591
= 18649 18126
+ 51 18591
+ 18216 18651
= 18652 18216
imp 18650 18653
imp 812 18654
= 10664 8
+ 51 9647
+ 18224 18657
= 18658 868
imp 18656 18659
imp 812 18660
all 18661
= 3734 8
= 10666 382
imp 18663 18664
imp 873 18665
all 18666
all 18667
spec 18505 18583 18506
spec 18668 1 18669
spec 18662 18114 18670
spec 18655 20 18671
mp 812 18672 948
+ 18113 18582
= 18674 18113
+ 18125 18590
= 18676 18125
+ 51 18590
+ 18256 18678
= 18679 18256
imp 18677 18680
imp 812 18681
= 10695 8
+ 51 9361
+ 18264 18684
= 18685 868
imp 18683 18686
imp 812 18687
all 18688
= 3776 8
= 10697 382
imp 18690 18691
imp 873 18692
all 18693
all 18694
spec 18543 18582 18544
spec 18695 1 18696
spec 18689 18113 18697
spec 18682 101 18698
mp 812 18699 948
spec 3818 116 3839
mp 812 18701 948
mp 1106 18702 1173
mp 18675 18700 18703
mp 18648 18673 18704
mp 18621 18646 18705
mp 18589 18619 18706
= 1 18586
= 1105 18575
imp 6770 18709
imp 18574 18710
= 1105 11
imp 6770 18712
imp 3859 18713
all 18714
spec 3870 1 3871
spec 18715 18117 18716
spec 18711 18586 18717
mp 18298 18718 18391
= 1 18585
spec 6772 18585 6773
= 1 18584
spec 6777 18584 6778
= 1 18583
spec 6782 18583 6783
= 1 18582
spec 6787 18582 6788
spec 6792 1 6793
mp 6805 18728 6811
mp 18726 18727 18729
mp 18724 18725 18730
mp 18722 18723 18731
mp 18720 18721 18732
mp 18708 18719 18733
subst 18581 18587 18117 18707 18734
spec 464 1 542
subst 3876 1105 18117 18735 18736
mp 18298 18580 18737
mp 18299 18738 18376
subst 3469 18397 18105 18572 18739
subst 3469 18105 545 18396 18740
mp 18099 18100 18741
intro 18742
mp 551 18098 18743
mp 18067 18744 542
mp 18085 18086 18745
intro 18746
mp 18068 18081 18747
mp 551 542 18748
mp 604 18063 18749
intro 18750
mp 590 18751 18749
intro 18752
s 501
+ 18754 0
= 18755 116
imp 18756 83
all 18757
imp 18758 83
imp 18759 83
s 608
+ 18761 0
= 18762 8
imp 18763 83
all 18764
imp 18765 83
imp 18766 83
= 11 608
imp 18768 83
all 18769
imp 18770 83
imp 18767 18771
spec 495 545 542
spec 18772 101 18773
s 8716
+ 18775 0
= 18776 8716
imp 18777 83
all 18778
imp 18779 83
spec 161 476 542
+ 116 18754
+ 18782 0
= 18783 8716
imp 18784 83
all 18785
imp 18786 83
= 18776 18782
imp 18788 83
all 18789
imp 18790 83
s 474
+ 18792 0
+ 297 18761
= 18793 18794
imp 18795 83
all 18796
imp 18797 83
+ 18794 0
= 18799 8
imp 18800 83
all 18801
imp 18802 83
= 18793 8
imp 18804 83
all 18805
imp 18806 83
imp 18803 18807
imp 18798 18808
s 694
+ 18810 0
= 18811 20
imp 18812 83
all 18813
imp 18814 83
= 18811 8
imp 18816 83
all 18817
imp 18818 83
imp 97 18819
imp 18815 18820
all 18821
s 545
+ 101 18823
s 476
spec 114 18825 542
spec 18822 18824 18826
spec 18809 476 18827
+ 18825 54
= 18829 18824
spec 18789 54 542
+ 18775 54
= 18832 0
+ 772 523
+ 771 18834
+ 466 18835
+ 770 18836
+ 51 18837
= 0 18782
= 18782 0
+ 771 18582
+ 466 18841
+ 770 18842
+ 51 18843
+ 787 18834
+ 466 18845
+ 770 18846
+ 51 18847
+ 18844 18848
+ 18843 18847
= 18850 18837
+ 772 18590
+ 787 18852
+ 466 18853
+ 773 523
+ 796 18855
+ 787 18856
+ 466 18857
+ 18854 18858
+ 772 18855
+ 787 18860
+ 466 18861
= 18859 18862
+ 51 18854
+ 51 18858
+ 18864 18865
+ 51 18862
= 18866 18867
imp 18863 18868
imp 812 18869
+ 796 17012
+ 787 18871
+ 10121 18872
= 18873 8
+ 51 10121
+ 51 18872
+ 18875 18876
= 18877 868
imp 18874 18878
imp 812 18879
all 18880
+ 797 17024
+ 796 18882
+ 2816 18883
= 18884 8
+ 51 18883
+ 10199 18886
= 18887 382
imp 18885 18888
imp 873 18889
all 18890
all 18891
+ 2832 101
= 18893 8
+ 3009 914
= 18895 382
imp 18894 18896
imp 873 18897
all 18898
all 18899
all 18900
spec 930 18843 942
spec 18901 18847 18902
spec 18892 1 18903
spec 18881 18837 18904
spec 18870 0 18905
mp 812 18906 948
+ 18842 18846
= 18908 18836
+ 18853 18857
= 18910 18861
+ 51 18853
+ 51 18857
+ 18912 18913
+ 51 18861
= 18914 18915
imp 18911 18916
imp 812 18917
+ 10120 18871
= 18919 8
+ 51 10120
+ 51 18871
+ 18921 18922
= 18923 868
imp 18920 18924
imp 812 18925
all 18926
+ 2815 18882
= 18928 8
+ 51 18882
+ 10232 18930
= 18931 382
imp 18929 18932
imp 873 18933
all 18934
all 18935
+ 2831 101
= 18937 8
+ 3054 914
= 18939 382
imp 18938 18940
imp 873 18941
all 18942
all 18943
all 18944
spec 930 18842 942
spec 18945 18846 18946
spec 18936 1 18947
spec 18927 18836 18948
spec 18918 8 18949
mp 812 18950 948
+ 18841 18845
= 18952 18835
+ 18852 18856
= 18954 18860
+ 51 18852
+ 51 18856
+ 18956 18957
+ 51 18860
= 18958 18959
imp 18955 18960
imp 812 18961
+ 9362 17012
= 18963 8
+ 51 9362
+ 51 17012
+ 18965 18966
= 18967 868
imp 18964 18968
imp 812 18969
all 18970
+ 2276 17024
= 18972 8
+ 51 17024
+ 10265 18974
= 18975 382
imp 18973 18976
imp 873 18977
all 18978
all 18979
+ 2293 101
= 18981 8
+ 3099 914
= 18983 382
imp 18982 18984
imp 873 18985
all 18986
all 18987
all 18988
spec 930 18841 942
spec 18989 18845 18990
spec 18980 1 18991
spec 18971 18835 18992
spec 18962 20 18993
mp 812 18994 948
+ 18582 18834
= 18996 18834
+ 18590 18855
= 18998 18855
+ 55 18590
+ 51 18855
+ 19000 19001
+ 55 18855
= 19002 19003
imp 18999 19004
imp 1106 19005
+ 9361 8730
= 19007 8
+ 55 9361
+ 51 8730
+ 19009 19010
= 19011 1060
imp 19008 19012
imp 1106 19013
all 19014
+ 2275 8757
= 19016 8
+ 9584 17229
= 19018 382
imp 19017 19019
imp 1125 19020
all 19021
all 19022
+ 2292 101
= 19024 8
+ 2604 914
= 19026 382
imp 19025 19027
imp 1125 19028
all 19029
all 19030
all 19031
spec 1154 18582 1167
spec 19032 18834 19033
spec 19023 54 19034
spec 19015 18834 19035
spec 19006 101 19036
mp 1106 19037 1173
+ 2642 9007
= 19039 9007
imp 5181 19040
imp 1045 19041
= 5180 8
= 19039 1060
imp 19043 19044
imp 1045 19045
all 19046
= 19039 382
imp 19043 19048
imp 1065 19049
all 19050
all 19051
spec 6411 523 6412
spec 19052 54 19053
spec 19047 523 19054
spec 19042 116 19055
mp 1045 19056 1101
mp 5181 19057 5219
mp 18997 19038 19058
mp 18953 18995 19059
mp 18909 18951 19060
mp 18851 18907 19061
= 18823 18848
= 101 18844
+ 770 18854
= 116 19065
= 18754 0
+ 19065 0
= 18782 19068
imp 19067 19069
imp 19066 19070
= 18761 0
= 18794 11
imp 19072 19073
imp 9928 19074
all 19075
spec 9939 18823 9940
spec 19076 18844 19077
spec 19071 18848 19078
= 0 19065
= 19065 0
+ 1 18843
+ 1 18854
= 19083 5
= 18854 0
+ 1 18842
+ 1 18853
= 19087 5
= 18853 0
+ 1 18841
+ 1 18852
= 19091 5
= 18852 0
+ 101 18582
+ 116 18590
= 19095 117
= 18590 0
= 18590 2
refl 18582
law 19099
subst 19098 796 1 2763 19100
subst 19097 811 1 3277 19101
refl 19094
law 19103
subst 19096 18582 1 19102 19104
+ 0 18590
= 18852 19106
refl 18841
law 19108
subst 19107 771 101 4531 19109
subst 19093 19094 4507 19105 19110
subst 19093 4507 101 4509 19111
refl 19090
law 19113
subst 19092 18841 101 19112 19114
+ 0 18852
= 18853 19116
refl 18842
law 19118
subst 19117 466 1 2785 19119
subst 19089 19090 614 19115 19120
subst 19089 614 101 4494 19121
refl 19086
law 19123
subst 19088 18842 101 19122 19124
+ 0 18853
= 18854 19126
refl 18843
law 19128
subst 19127 770 1 2796 19129
subst 19085 19086 614 19125 19130
subst 19085 614 101 4494 19131
refl 19082
law 19133
subst 19084 18843 101 19132 19134
+ 0 18854
= 19065 19136
refl 18844
law 19138
subst 19137 51 1 2807 19139
subst 19081 19082 614 19135 19140
subst 19081 614 101 4494 19141
subst 19080 18844 101 19142 19139
mp 19064 19079 19143
+ 54 545
+ 54 501
= 19146 0
+ 18117 18105
+ 18116 18104
= 19149 18847
+ 18128 18133
= 19151 18858
+ 18136 18138
= 19153 18865
imp 19152 19154
imp 812 19155
+ 8749 11866
= 19157 8
+ 51 11866
+ 18144 19159
= 19160 868
imp 19158 19161
imp 812 19162
all 19163
+ 803 1388
= 19165 8
+ 9182 11953
= 19167 382
imp 19166 19168
imp 873 19169
all 19170
all 19171
spec 18429 18104 18430
spec 19172 1 19173
spec 19164 18847 19174
spec 19156 0 19175
mp 812 19176 948
+ 18115 18103
= 19178 18846
+ 18127 18132
= 19180 18857
+ 18176 18178
= 19182 18913
imp 19181 19183
imp 812 19184
+ 8748 11865
= 19186 8
+ 51 11865
+ 18184 19188
= 19189 868
imp 19187 19190
imp 812 19191
all 19192
+ 802 1387
= 19194 8
+ 8888 11992
= 19196 382
imp 19195 19197
imp 873 19198
all 19199
all 19200
spec 18467 18103 18468
spec 19201 1 19202
spec 19193 18846 19203
spec 19185 8 19204
mp 812 19205 948
+ 18114 18102
= 19207 18845
+ 18126 18131
= 19209 18856
+ 18216 18218
= 19211 18957
imp 19210 19212
imp 812 19213
= 17190 8
+ 51 11864
+ 18224 19216
= 19217 868
imp 19215 19218
imp 812 19219
all 19220
= 17192 8
+ 8929 12029
= 19223 382
imp 19222 19224
imp 873 19225
all 19226
all 19227
spec 18505 18102 18506
spec 19228 1 19229
spec 19221 18845 19230
spec 19214 20 19231
mp 812 19232 948
+ 18113 18101
= 19234 18834
+ 18125 18130
= 19236 18855
+ 18256 18258
= 19238 19001
imp 19237 19239
imp 812 19240
= 11324 8
+ 51 8739
+ 18264 19243
= 19244 868
imp 19242 19245
imp 812 19246
all 19247
= 11326 8
= 17228 382
imp 19249 19250
imp 873 19251
all 19252
all 19253
spec 18543 18101 18544
spec 19254 1 19255
spec 19248 18834 19256
spec 19241 101 19257
mp 812 19258 948
spec 11363 116 11383
mp 1045 19260 1101
mp 1757 19261 1805
mp 19235 19259 19262
mp 19208 19233 19263
mp 19179 19206 19264
mp 19150 19177 19265
= 545 18105
= 19146 18575
imp 18107 19268
imp 18574 19269
= 608 0
+ 54 608
= 19272 11
imp 19271 19273
imp 3859 19274
all 19275
spec 3870 545 3871
spec 19276 18117 19277
spec 19270 18105 19278
mp 18298 19279 18391
mp 19267 19280 18393
subst 19147 19148 18848 19266 19281
spec 464 545 542
subst 19067 19145 18848 19282 19283
mp 19063 19144 19284
subst 18840 18849 18838 19062 19285
refl 18824
law 19287
subst 18839 18824 18838 19286 19288
+ 771 18101
+ 466 19290
+ 770 19291
+ 51 19292
+ 19293 18117
+ 19292 18116
= 19295 18837
+ 772 18130
+ 787 19297
+ 466 19298
+ 19299 18128
= 19300 18862
+ 51 19299
+ 19302 18136
= 19303 18867
imp 19301 19304
imp 812 19305
+ 13268 8749
= 19307 8
+ 51 13268
+ 19309 18144
= 19310 868
imp 19308 19311
imp 812 19312
all 19313
+ 5889 803
= 19315 8
+ 15302 9182
= 19317 382
imp 19316 19318
imp 873 19319
all 19320
all 19321
+ 5898 101
= 19323 8
+ 6045 914
= 19325 382
imp 19324 19326
imp 873 19327
all 19328
all 19329
all 19330
spec 930 19292 942
spec 19331 18116 19332
spec 19322 1 19333
spec 19314 18837 19334
spec 19306 0 19335
mp 812 19336 948
+ 19291 18115
= 19338 18836
+ 19298 18127
= 19340 18861
+ 51 19298
+ 19342 18176
= 19343 18915
imp 19341 19344
imp 812 19345
+ 13267 8748
= 19347 8
+ 51 13267
+ 19349 18184
= 19350 868
imp 19348 19351
imp 812 19352
all 19353
+ 5888 802
= 19355 8
+ 13411 8888
= 19357 382
imp 19356 19358
imp 873 19359
all 19360
all 19361
+ 5897 101
= 19363 8
+ 6087 914
= 19365 382
imp 19364 19366
imp 873 19367
all 19368
all 19369
all 19370
spec 930 19291 942
spec 19371 18115 19372
spec 19362 1 19373
spec 19354 18836 19374
spec 19346 8 19375
mp 812 19376 948
+ 19290 18114
= 19378 18835
+ 19297 18126
= 19380 18860
+ 51 19297
+ 19382 18216
= 19383 18959
imp 19381 19384
imp 812 19385
= 8924 8
+ 51 8740
+ 19388 18224
= 19389 868
imp 19387 19390
imp 812 19391
all 19392
= 8926 8
+ 13446 8929
= 19395 382
imp 19394 19396
imp 873 19397
all 19398
all 19399
+ 1397 101
= 19401 8
+ 6125 914
= 19403 382
imp 19402 19404
imp 873 19405
all 19406
all 19407
all 19408
spec 930 19290 942
spec 19409 18114 19410
spec 19400 1 19411
spec 19393 18835 19412
spec 19386 20 19413
mp 812 19414 948
+ 18101 18113
= 19416 18834
+ 18130 18125
= 19418 18855
+ 55 18130
+ 19420 18256
= 19421 19003
imp 19419 19422
imp 1106 19423
= 8965 8
+ 55 8739
+ 19426 18264
= 19427 1060
imp 19425 19428
imp 1106 19429
all 19430
= 8967 8
= 8971 382
imp 19432 19433
imp 1125 19434
all 19435
all 19436
+ 1396 101
= 19438 8
+ 1715 914
= 19440 382
imp 19439 19441
imp 1125 19442
all 19443
all 19444
all 19445
spec 1154 18101 1167
spec 19446 18113 19447
spec 19437 54 19448
spec 19431 18834 19449
spec 19424 101 19450
mp 1106 19451 1173
spec 9010 116 9030
mp 1106 19453 1173
mp 1757 19454 1805
mp 19417 19452 19455
mp 19379 19415 19456
mp 19339 19377 19457
mp 19296 19337 19458
= 18825 19293
+ 770 19299
= 18775 19461
+ 19461 0
= 18832 19463
imp 3876 19464
imp 19462 19465
= 18792 8
+ 18792 54
= 19468 11
imp 3876 19469
imp 19467 19470
all 19471
= 18810 8
+ 18810 20
= 19474 11
imp 340 19475
imp 19473 19476
all 19477
all 19478
spec 462 18825 542
spec 19479 54 19480
spec 19472 19293 19481
spec 19466 18117 19482
= 18775 0
+ 54 476
+ 54 8716
= 19486 0
+ 771 18108
+ 466 19488
+ 770 19489
+ 51 19490
+ 18117 19491
+ 18116 19490
= 19493 19292
+ 772 18121
+ 787 19495
+ 466 19496
+ 18128 19497
= 19498 19299
+ 51 19497
+ 18136 19500
= 19501 19302
imp 19499 19502
imp 812 19503
+ 796 9069
+ 787 19505
+ 8749 19506
= 19507 8
+ 51 19506
+ 18144 19509
= 19510 868
imp 19508 19511
imp 812 19512
all 19513
+ 797 1843
+ 796 19515
+ 803 19516
= 19517 8
+ 51 19516
+ 9182 19519
= 19520 382
imp 19518 19521
imp 873 19522
all 19523
all 19524
spec 18429 19490 18430
spec 19525 1 19526
spec 19514 19292 19527
spec 19504 0 19528
mp 812 19529 948
+ 18115 19489
= 19531 19291
+ 18127 19496
= 19533 19298
+ 51 19496
+ 18176 19535
= 19536 19342
imp 19534 19537
imp 812 19538
+ 8748 19505
= 19540 8
+ 51 19505
+ 18184 19542
= 19543 868
imp 19541 19544
imp 812 19545
all 19546
+ 802 19515
= 19548 8
+ 51 19515
+ 8888 19550
= 19551 382
imp 19549 19552
imp 873 19553
all 19554
all 19555
spec 18467 19489 18468
spec 19556 1 19557
spec 19547 19291 19558
spec 19539 8 19559
mp 812 19560 948
+ 18114 19488
= 19562 19290
+ 18126 19495
= 19564 19297
+ 51 19495
+ 18216 19566
= 19567 19382
imp 19565 19568
imp 812 19569
+ 8747 9069
= 19571 8
+ 51 9069
+ 18224 19573
= 19574 868
imp 19572 19575
imp 812 19576
all 19577
+ 801 1843
= 19579 8
+ 51 1843
+ 8929 19581
= 19582 382
imp 19580 19583
imp 873 19584
all 19585
all 19586
spec 18505 19488 18506
spec 19587 1 19588
spec 19578 19290 19589
spec 19570 20 19590
mp 812 19591 948
+ 55 18121
+ 18256 19593
= 19594 19420
imp 18515 19595
imp 1045 19596
+ 55 9068
+ 18264 19598
= 19599 1060
imp 18521 19600
imp 1045 19601
all 19602
+ 8970 9291
= 19604 382
imp 18528 19605
imp 1065 19606
all 19607
all 19608
+ 1226 1079
= 19610 382
imp 18536 19611
imp 1065 19612
all 19613
all 19614
all 19615
spec 1094 18113 1095
spec 19616 18108 19617
spec 19609 54 19618
spec 19603 18101 19619
spec 19597 101 19620
mp 1045 19621 1101
mp 18513 19622 18568
mp 19563 19592 19623
mp 19532 19561 19624
mp 19494 19530 19625
= 476 19491
= 8716 0
= 19486 18575
imp 19628 19629
imp 18574 19630
+ 54 474
= 19632 11
imp 9625 19633
imp 3859 19634
all 19635
spec 3870 476 3871
spec 19636 18117 19637
spec 19631 19491 19638
mp 18298 19639 18391
+ 18112 18844
+ 18111 18843
= 19642 19490
+ 18124 18854
= 19644 19497
+ 18135 18864
= 19646 19500
imp 19645 19647
imp 812 19648
+ 9653 10121
= 19650 8
+ 18143 18875
= 19652 868
imp 19651 19653
imp 812 19654
all 19655
+ 2270 2816
= 19657 8
+ 9743 10199
= 19659 382
imp 19658 19660
imp 873 19661
all 19662
all 19663
spec 18164 18843 18165
spec 19664 1 19665
spec 19656 19490 19666
spec 19649 0 19667
mp 812 19668 948
+ 18110 18842
= 19670 19489
+ 18123 18853
= 19672 19496
+ 18175 18912
= 19674 19535
imp 19673 19675
imp 812 19676
+ 9356 10120
= 19678 8
+ 18183 18921
= 19680 868
imp 19679 19681
imp 812 19682
all 19683
+ 2269 2815
= 19685 8
+ 9783 10232
= 19687 382
imp 19686 19688
imp 873 19689
all 19690
all 19691
spec 18204 18842 18205
spec 19692 1 19693
spec 19684 19489 19694
spec 19677 8 19695
mp 812 19696 948
+ 18109 18841
= 19698 19488
+ 18122 18852
= 19700 19495
+ 18215 18956
= 19702 19566
imp 19701 19703
imp 812 19704
= 9548 8
+ 18223 18965
= 19707 868
imp 19706 19708
imp 812 19709
all 19710
= 2554 8
+ 9550 10265
= 19713 382
imp 19712 19714
imp 873 19715
all 19716
all 19717
spec 18244 18841 18245
spec 19718 1 19719
spec 19711 19488 19720
spec 19705 20 19721
mp 812 19722 948
+ 18108 18582
= 19724 18108
+ 18121 18590
= 19726 18121
+ 18255 19000
= 19728 19593
imp 19727 19729
imp 1045 19730
= 9581 8
+ 18263 19009
= 19733 1060
imp 19732 19734
imp 1045 19735
all 19736
= 2599 8
= 9585 382
imp 19738 19739
imp 1065 19740
all 19741
all 19742
+ 2603 1079
= 19744 382
imp 18277 19745
imp 1065 19746
all 19747
all 19748
all 19749
spec 1094 18108 1095
spec 19750 18582 19751
spec 19743 54 19752
spec 19737 18108 19753
spec 19731 101 19754
mp 1045 19755 1101
spec 2646 116 2659
mp 1106 19757 1173
mp 812 19758 948
mp 19725 19756 19759
mp 19699 19723 19760
mp 19671 19697 19761
mp 19643 19669 19762
= 8716 18302
imp 4479 19764
imp 18301 19765
= 474 11
imp 3854 19767
imp 9933 19768
all 19769
spec 12352 101 12353
spec 19770 18112 19771
spec 19766 18844 19772
mp 18299 19773 18376
mp 19064 19774 19143
subst 19628 19641 19491 19763 19775
mp 19627 19640 19776
subst 19487 19492 19293 19626 19777
spec 464 476 542
subst 19484 19485 19293 19778 19779
mp 19460 19483 19780
mp 18298 19781 18391
subst 18833 19294 18838 19459 19782
subst 18833 18838 18824 19289 19783
mp 18830 18831 19784
intro 19785
mp 18791 18828 19786
= 18799 12955
imp 19788 83
all 19789
imp 19790 83
imp 18766 19791
imp 12950 19792
spec 12974 18823 12989
spec 19793 101 19794
mp 500 19795 542
mp 18759 19796 542
mp 18787 19787 19797
mp 18780 18781 19798
intro 19799
mp 18760 18774 19800
mp 569 542 19801
mp 570 18753 19802
intro 19803
mp 564 19804 18749
intro 19805
= 572 297
imp 19807 83
all 19808
imp 19809 83
imp 19810 83
spec 18079 116 18080
= 510 297
imp 19813 83
all 19814
imp 19815 83
spec 161 116 542
= 6961 608
imp 19818 83
all 19819
imp 19820 83
imp 18073 6965
imp 19821 19822
= 8582 20
imp 19824 83
all 19825
imp 19826 83
imp 97 8586
imp 19827 19828
all 19829
spec 114 295 542
spec 19830 545 19831
spec 19823 116 19832
+ 295 1
= 19834 545
spec 512 1 542
+ 298 1
= 19837 0
+ 18105 18586
+ 18104 18585
= 19840 18104
+ 18133 18593
= 19842 18133
+ 18138 18596
= 19844 18138
imp 19843 19845
imp 812 19846
+ 11866 10531
= 19848 8
+ 19159 18602
= 19850 868
imp 19849 19851
imp 812 19852
all 19853
+ 1388 4292
= 19855 8
+ 11953 10926
= 19857 382
imp 19856 19858
imp 873 19859
all 19860
all 19861
+ 1405 101
= 19863 8
+ 1581 914
= 19865 382
imp 19864 19866
imp 873 19867
all 19868
all 19869
all 19870
spec 930 18104 942
spec 19871 18585 19872
spec 19862 1 19873
spec 19854 18104 19874
spec 19847 0 19875
mp 812 19876 948
+ 18103 18584
= 19878 18103
+ 18132 18592
= 19880 18132
+ 18178 18624
= 19882 18178
imp 19881 19883
imp 812 19884
+ 11865 9648
= 19886 8
+ 19188 18630
= 19888 868
imp 19887 19889
imp 812 19890
all 19891
+ 1387 3474
= 19893 8
+ 11992 10634
= 19895 382
imp 19894 19896
imp 873 19897
all 19898
all 19899
+ 1404 101
= 19901 8
+ 1626 914
= 19903 382
imp 19902 19904
imp 873 19905
all 19906
all 19907
all 19908
spec 930 18103 942
spec 19909 18584 19910
spec 19900 1 19911
spec 19892 18103 19912
spec 19885 8 19913
mp 812 19914 948
+ 18102 18583
= 19916 18102
+ 18131 18591
= 19918 18131
+ 18218 18651
= 19920 18218
imp 19919 19921
imp 812 19922
= 17867 8
+ 19216 18657
= 19925 868
imp 19924 19926
imp 812 19927
all 19928
= 17869 8
+ 12029 9822
= 19931 382
imp 19930 19932
imp 873 19933
all 19934
all 19935
+ 1403 101
= 19937 8
+ 1671 914
= 19939 382
imp 19938 19940
imp 873 19941
all 19942
all 19943
all 19944
spec 930 18102 942
spec 19945 18583 19946
spec 19936 1 19947
spec 19929 18102 19948
spec 19923 20 19949
mp 812 19950 948
+ 18101 18582
= 19952 18101
+ 18130 18590
= 19954 18130
+ 18258 18678
= 19956 18258
imp 19955 19957
imp 812 19958
= 11595 8
+ 19243 18684
= 19961 868
imp 19960 19962
imp 812 19963
all 19964
= 11597 8
= 17895 382
imp 19966 19967
imp 873 19968
all 19969
all 19970
+ 1716 914
= 19972 382
imp 19439 19973
imp 873 19974
all 19975
all 19976
all 19977
spec 930 18101 942
spec 19978 18582 19979
spec 19971 1 19980
spec 19965 18101 19981
spec 19959 101 19982
mp 812 19983 948
spec 11626 116 11638
mp 1106 19985 1173
mp 1106 19986 1173
mp 19953 19984 19987
mp 19917 19951 19988
mp 19879 19915 19989
mp 19841 19877 19990
= 295 18105
+ 770 18133
= 298 19993
+ 19993 0
= 19837 19995
imp 6770 19996
imp 19994 19997
+ 718 1
= 19999 11
imp 6770 20000
imp 17261 20001
all 20002
spec 17272 1 17273
spec 20003 18105 20004
spec 19998 18586 20005
mp 18298 18580 18391
mp 18299 20007 18376
subst 3469 18397 18105 18572 20008
subst 1356 3468 18105 20009 4058
mp 19992 20006 20010
mp 18708 20011 18733
subst 19838 19839 18105 19991 20012
subst 19838 18105 545 18396 20013
mp 19835 19836 20014
intro 20015
mp 514 19833 20016
mp 19810 20017 542
mp 19816 19817 20018
intro 20019
mp 19811 19812 20020
mp 514 542 20021
mp 515 19806 20022
intro 20023
imp 605 83
imp 592 20025
mp 605 542 542
intro 20027
intro 20028
mp 20026 542 20029
intro 20030
dne 20031
mp 605 20024 20032
intro 20033
mp 592 542 542
intro 20035
intro 20036
mp 20026 542 20037
intro 20038
dne 20039
mp 592 20034 20040
intro 20041
imp 591 83
imp 578 20043
mp 591 542 542
intro 20045
intro 20046
mp 20044 542 20047
intro 20048
dne 20049
mp 591 20042 20050
intro 20051
mp 578 542 542
intro 20053
intro 20054
mp 20044 542 20055
intro 20056
dne 20057
mp 578 20052 20058
intro 20059
imp 577 83
imp 571 20061
mp 577 542 542
intro 20063
intro 20064
mp 20062 542 20065
intro 20066
dne 20067
mp 577 20060 20068
intro 20069
mp 571 542 542
intro 20071
intro 20072
mp 20062 542 20073
intro 20074
dne 20075
mp 571 20070 20076
intro 20077
imp 565 83
imp 547 20079
mp 565 542 542
intro 20081
intro 20082
mp 20080 542 20083
intro 20084
dne 20085
mp 565 20078 20086
intro 20087
mp 547 542 542
intro 20089
intro 20090
mp 20080 542 20091
intro 20092
dne 20093
mp 547 20088 20094
intro 20095
mp 533 542 20096
= 101 1
= 116 1
= 5 297
imp 20100 83
all 20101
imp 20102 83
= 3989 1
imp 20104 83
all 20105
imp 20106 83
= 11 473
imp 20108 83
all 20109
imp 20110 83
imp 20111 3854
imp 14611 20112
spec 194 116 542
spec 20113 1 20114
= 196 297
imp 20116 83
all 20117
imp 20118 83
imp 20119 83
imp 200 83
imp 20121 537
spec 495 1 542
spec 20122 116 20123
+ 681 297
s 20125
+ 20126 0
= 20127 20125
imp 20128 83
all 20129
imp 20130 83
+ 691 116
spec 161 20132 542
+ 697 54
+ 20134 0
= 20135 20125
imp 20136 83
all 20137
imp 20138 83
= 20127 20134
imp 20140 83
all 20141
imp 20142 83
+ 712 473
s 20144
+ 20145 0
+ 720 54
= 20146 20147
imp 20148 83
all 20149
imp 20150 83
+ 20147 0
= 20152 8
imp 20153 83
all 20154
imp 20155 83
= 20146 8
imp 20157 83
all 20158
imp 20159 83
imp 20156 20160
imp 20151 20161
+ 741 616
s 20163
+ 20164 0
= 20165 20
imp 20166 83
all 20167
imp 20168 83
= 20165 8
imp 20170 83
all 20171
imp 20172 83
imp 97 20173
imp 20169 20174
all 20175
+ 759 54
s 20132
spec 114 20178 542
spec 20176 20177 20179
spec 20162 20132 20180
+ 20178 1
= 20182 20177
spec 20141 1 542
+ 20126 1
= 20185 0
= 0 20134
= 20134 0
+ 795 3473
+ 794 3472
= 20190 4579
+ 821 3485
= 20192 4586
+ 839 3493
= 20194 4589
imp 20193 20195
imp 812 20196
+ 854 3501
= 20198 8
+ 865 3509
= 20200 868
imp 20199 20201
imp 812 20202
all 20203
+ 882 3518
= 20205 8
+ 893 3526
= 20207 382
imp 20206 20208
imp 873 20209
all 20210
all 20211
spec 921 3472 943
spec 20212 1 20213
spec 20204 4579 20214
spec 20197 0 20215
mp 812 20216 948
+ 793 3471
= 20218 4578
+ 820 3484
= 20220 4585
+ 954 3561
= 20222 4652
imp 20221 20223
imp 812 20224
+ 853 3500
= 20226 8
+ 963 3569
= 20228 868
imp 20227 20229
imp 812 20230
all 20231
+ 881 3517
= 20233 8
+ 972 3578
= 20235 382
imp 20234 20236
imp 873 20237
all 20238
all 20239
spec 989 3471 990
spec 20240 1 20241
spec 20232 4578 20242
spec 20225 8 20243
mp 812 20244 948
+ 792 3470
= 20246 4577
+ 819 3483
= 20248 4584
+ 1000 3606
= 20250 4694
imp 20249 20251
imp 812 20252
+ 852 3499
= 20254 8
+ 1009 3614
= 20256 868
imp 20255 20257
imp 812 20258
all 20259
+ 880 3516
= 20261 8
+ 1018 3623
= 20263 382
imp 20262 20264
imp 873 20265
all 20266
all 20267
spec 1035 3470 1036
spec 20268 1 20269
spec 20260 4577 20270
spec 20253 20 20271
mp 812 20272 948
+ 1048 3651
= 20274 4736
imp 1047 20275
imp 812 20276
+ 1057 3659
= 20278 868
imp 1056 20279
imp 812 20280
all 20281
+ 1068 3668
= 20283 382
imp 1067 20284
imp 873 20285
all 20286
all 20287
+ 1078 914
= 20289 382
imp 1077 20290
imp 873 20291
all 20292
all 20293
all 20294
spec 930 791 942
spec 20295 803 20296
spec 20288 1 20297
spec 20282 780 20298
spec 20277 101 20299
mp 812 20300 948
mp 1043 20301 1341
mp 20247 20273 20302
mp 20219 20245 20303
mp 20191 20217 20304
= 20134 1351
imp 3876 20306
imp 1349 20307
= 20147 11
imp 3876 20309
imp 1355 20310
all 20311
spec 1372 54 1373
spec 20312 795 20313
spec 20308 3473 20314
mp 1347 20315 4289
+ 3473 6449
+ 3472 6448
= 20318 3472
+ 3485 6455
= 20320 3485
+ 3493 6458
= 20322 3493
imp 20321 20323
imp 812 20324
+ 3501 6465
= 20326 8
+ 3509 6468
= 20328 868
imp 20327 20329
imp 812 20330
all 20331
+ 3518 6476
= 20333 8
+ 3526 6479
= 20335 382
imp 20334 20336
imp 873 20337
all 20338
all 20339
spec 3550 6448 3551
spec 20340 1 20341
spec 20332 3472 20342
spec 20325 0 20343
mp 812 20344 948
+ 3471 6447
= 20346 3471
+ 3484 6454
= 20348 3484
+ 3561 6512
= 20350 3561
imp 20349 20351
imp 812 20352
+ 3500 6464
= 20354 8
+ 3569 6519
= 20356 868
imp 20355 20357
imp 812 20358
all 20359
+ 3517 6475
= 20361 8
+ 3578 6527
= 20363 382
imp 20362 20364
imp 873 20365
all 20366
all 20367
spec 3595 6447 3596
spec 20368 1 20369
spec 20360 3471 20370
spec 20353 8 20371
mp 812 20372 948
+ 3470 6446
= 20374 3470
+ 3483 6453
= 20376 3483
+ 3606 6554
= 20378 3606
imp 20377 20379
imp 812 20380
+ 3499 6463
= 20382 8
+ 3614 6561
= 20384 868
imp 20383 20385
imp 812 20386
all 20387
+ 3516 6474
= 20389 8
+ 3623 6569
= 20391 382
imp 20390 20392
imp 873 20393
all 20394
all 20395
spec 3640 6446 3641
spec 20396 1 20397
spec 20388 3470 20398
spec 20381 20 20399
mp 812 20400 948
+ 3651 6596
= 20402 3651
imp 4406 20403
imp 812 20404
+ 3659 6603
= 20406 868
imp 4413 20407
imp 812 20408
all 20409
+ 3668 6611
= 20411 382
imp 4421 20412
imp 873 20413
all 20414
all 20415
spec 3685 4292 3686
spec 20416 1 20417
spec 20410 803 20418
spec 20405 101 20419
mp 812 20420 948
mp 4404 20421 4473
mp 20375 20401 20422
mp 20347 20373 20423
mp 20319 20345 20424
= 1105 3855
imp 6770 20426
imp 3853 20427
spec 18715 3473 18716
spec 20428 6449 20429
mp 3851 20430 3962
mp 6748 20431 6819
subst 18581 20317 3473 20425 20432
subst 3876 1105 3473 20433 18736
mp 3851 20316 20434
subst 20188 20189 4580 20305 20435
refl 20177
law 20437
subst 20187 20177 4580 20436 20438
+ 4580 6449
+ 4579 6448
= 20441 4579
+ 4586 6455
= 20443 4586
+ 4589 6458
= 20445 4589
imp 20444 20446
imp 812 20447
+ 4600 6465
= 20449 8
+ 4603 6468
= 20451 868
imp 20450 20452
imp 812 20453
all 20454
+ 4615 6476
= 20456 8
+ 4618 6479
= 20458 382
imp 20457 20459
imp 873 20460
all 20461
all 20462
spec 4641 6448 4642
spec 20463 1 20464
spec 20455 4579 20465
spec 20448 0 20466
mp 812 20467 948
+ 4578 6447
= 20469 4578
+ 4585 6454
= 20471 4585
+ 4652 6512
= 20473 4652
imp 20472 20474
imp 812 20475
+ 4599 6464
= 20477 8
+ 4659 6519
= 20479 868
imp 20478 20480
imp 812 20481
all 20482
+ 4614 6475
= 20484 8
+ 4667 6527
= 20486 382
imp 20485 20487
imp 873 20488
all 20489
all 20490
spec 4683 6447 4684
spec 20491 1 20492
spec 20483 4578 20493
spec 20476 8 20494
mp 812 20495 948
+ 4577 6446
= 20497 4577
+ 4584 6453
= 20499 4584
+ 4694 6554
= 20501 4694
imp 20500 20502
imp 812 20503
+ 4598 6463
= 20505 8
+ 4701 6561
= 20507 868
imp 20506 20508
imp 812 20509
all 20510
+ 4613 6474
= 20512 8
+ 4709 6569
= 20514 382
imp 20513 20515
imp 873 20516
all 20517
all 20518
spec 4725 6446 4726
spec 20519 1 20520
spec 20511 4577 20521
spec 20504 20 20522
mp 812 20523 948
+ 4736 6596
= 20525 4736
imp 4735 20526
imp 812 20527
+ 4743 6603
= 20529 868
imp 4742 20530
imp 812 20531
all 20532
+ 4751 6611
= 20534 382
imp 4750 20535
imp 873 20536
all 20537
all 20538
+ 4760 914
= 20540 382
imp 4759 20541
imp 873 20542
all 20543
all 20544
all 20545
spec 930 780 942
spec 20546 4292 20547
spec 20539 1 20548
spec 20533 780 20549
spec 20528 101 20550
mp 812 20551 948
mp 4733 20552 4932
mp 20498 20524 20553
mp 20470 20496 20554
mp 20442 20468 20555
= 20178 4580
= 20126 4938
= 20185 4940
imp 6770 20559
imp 20558 20560
= 20145 8
+ 20145 1
= 20563 11
imp 6770 20564
imp 20562 20565
all 20566
= 20164 8
+ 20164 20
= 20569 11
imp 340 20570
imp 20568 20571
all 20572
all 20573
spec 462 20178 542
spec 20574 1 20575
spec 20567 4580 20576
spec 20561 6449 20577
= 20126 0
+ 54 20132
+ 54 20125
= 20581 0
= 20132 795
= 20125 0
= 20581 3855
imp 20584 20585
imp 3853 20586
= 20144 0
+ 54 20144
= 20589 11
imp 20588 20590
imp 3859 20591
all 20592
spec 3870 20132 3871
spec 20593 3473 20594
spec 20587 795 20595
mp 3851 20596 3962
= 20125 5567
imp 3854 20598
imp 5566 20599
= 20144 11
imp 3220 20601
imp 5571 20602
all 20603
spec 5583 116 5584
spec 20604 5254 20605
spec 20600 3479 20606
mp 5564 20607 6444
mp 3850 20608 4055
subst 20584 5255 795 5562 20609
mp 20583 20597 20610
subst 20582 4965 4580 5234 20611
spec 464 20132 542
subst 20579 20580 4580 20612 20613
mp 20557 20578 20614
mp 6748 20615 6819
subst 20186 20440 4580 20556 20616
subst 20186 4580 20177 20439 20617
mp 20183 20184 20618
intro 20619
mp 20143 20181 20620
= 20152 6846
imp 20622 83
all 20623
imp 20624 83
imp 200 20625
imp 6845 20626
spec 6866 54 6889
spec 20627 116 20628
mp 6840 20629 7090
mp 20119 20630 542
mp 20139 20621 20631
mp 20131 20133 20632
intro 20633
mp 20120 20124 20634
mp 20107 20115 20635
= 510 1
imp 20637 83
all 20638
imp 20639 83
imp 20640 83
imp 6965 83
imp 20642 20111
spec 495 116 542
spec 20643 1 20644
= 196 298
imp 20646 83
all 20647
imp 20648 83
= 196 718
imp 20650 83
all 20651
imp 20652 83
imp 6965 200
imp 20653 20654
spec 18095 295 18096
spec 20655 1 20656
= 3468 295
spec 20647 116 542
= 0 298
refl 295
law 20661
subst 20660 295 1854 4059 20662
mp 3851 3874 20434
mp 3850 20664 4055
subst 3469 3480 1854 3849 20665
subst 3469 1854 295 20663 20666
mp 20658 20659 20667
intro 20668
mp 20649 20657 20669
mp 20640 20670 542
mp 18085 18086 20671
intro 20672
mp 20641 20645 20673
mp 20103 20636 20674
intro 20675
mp 636 20676 8595
mp 20099 542 20677
intro 20678
= 101 54
= 13027 628
imp 20681 83
all 20682
imp 20683 83
spec 161 614 542
+ 545 0
= 20686 628
imp 20687 83
all 20688
imp 20689 83
= 13027 545
imp 20691 83
all 20692
imp 20693 83
= 7099 501
imp 20695 83
all 20696
imp 20697 83
= 572 8
imp 20699 83
all 20700
imp 20701 83
imp 20702 13036
imp 20698 20703
= 7106 20
imp 20705 83
all 20706
imp 20707 83
imp 97 7110
imp 20708 20709
all 20710
+ 101 54
spec 114 13110 542
spec 20711 20712 20713
spec 20704 614 20714
+ 13110 1
= 20716 20712
spec 20692 1 542
+ 7173 1
= 20719 0
= 0 545
= 545 0
+ 4296 3473
+ 4295 3472
= 20724 806
+ 4303 3485
= 20726 829
+ 4306 3493
= 20728 840
imp 20727 20729
imp 812 20730
+ 4314 3501
= 20732 8
+ 4317 3509
= 20734 868
imp 20733 20735
imp 812 20736
all 20737
+ 4326 3518
= 20739 8
+ 4329 3526
= 20741 382
imp 20740 20742
imp 873 20743
all 20744
all 20745
+ 813 6488
+ 798 20747
+ 797 20748
+ 20749 101
= 20750 8
+ 51 20749
+ 20752 914
= 20753 382
imp 20751 20754
imp 873 20755
all 20756
all 20757
all 20758
spec 930 4295 942
spec 20759 3472 20760
spec 20746 1 20761
spec 20738 806 20762
spec 20731 0 20763
mp 812 20764 948
+ 4294 3471
= 20766 805
+ 4302 3484
= 20768 828
+ 4345 3561
= 20770 955
imp 20769 20771
imp 812 20772
+ 4313 3500
= 20774 8
+ 4352 3569
= 20776 868
imp 20775 20777
imp 812 20778
all 20779
+ 4325 3517
= 20781 8
+ 4360 3578
= 20783 382
imp 20782 20784
imp 873 20785
all 20786
all 20787
+ 20748 101
= 20789 8
+ 51 20748
+ 20791 914
= 20792 382
imp 20790 20793
imp 873 20794
all 20795
all 20796
all 20797
spec 930 4294 942
spec 20798 3471 20799
spec 20788 1 20800
spec 20780 805 20801
spec 20773 8 20802
mp 812 20803 948
+ 4293 3470
= 20805 804
+ 4301 3483
= 20807 827
+ 4376 3606
= 20809 1001
imp 20808 20810
imp 812 20811
+ 4312 3499
= 20813 8
+ 4383 3614
= 20815 868
imp 20814 20816
imp 812 20817
all 20818
+ 4324 3516
= 20820 8
+ 4391 3623
= 20822 382
imp 20821 20823
imp 873 20824
all 20825
all 20826
+ 20747 101
= 20828 8
+ 51 20747
+ 20830 914
= 20831 382
imp 20829 20832
imp 873 20833
all 20834
all 20835
all 20836
spec 930 4293 942
spec 20837 3470 20838
spec 20827 1 20839
spec 20819 804 20840
spec 20812 20 20841
mp 812 20842 948
+ 4292 803
= 20844 803
+ 4300 826
= 20846 826
+ 4407 3651
= 20848 1049
imp 20847 20849
imp 1106 20850
+ 4311 859
= 20852 8
+ 4414 3659
= 20854 1060
imp 20853 20855
imp 1106 20856
all 20857
+ 4323 887
= 20859 8
+ 4422 3668
= 20861 382
imp 20860 20862
imp 1125 20863
all 20864
all 20865
+ 55 6488
+ 20867 914
= 20868 382
imp 6619 20869
imp 1125 20870
all 20871
all 20872
all 20873
spec 1154 4292 1167
spec 20874 803 20875
spec 20866 54 20876
spec 20858 803 20877
spec 20851 101 20878
mp 1106 20879 1173
+ 3474 802
= 20881 802
+ 3486 825
= 20883 825
+ 4442 1110
= 20885 1110
imp 20884 20886
imp 812 20887
+ 3502 858
= 20889 8
+ 4447 1119
= 20891 868
imp 20890 20892
imp 812 20893
all 20894
+ 3519 886
= 20896 8
+ 4453 1129
= 20898 382
imp 20897 20899
imp 873 20900
all 20901
all 20902
+ 6659 914
= 20904 382
imp 6658 20905
imp 873 20906
all 20907
all 20908
all 20909
spec 930 3474 942
spec 20910 802 20911
spec 20903 1 20912
spec 20895 802 20913
spec 20888 116 20914
mp 812 20915 948
+ 2821 801
= 20917 801
+ 2836 824
= 20919 824
+ 3738 1180
= 20921 1180
imp 20920 20922
imp 812 20923
+ 2855 857
= 20925 8
+ 3745 1189
= 20927 868
imp 20926 20928
imp 812 20929
all 20930
+ 2875 885
= 20932 8
+ 3753 1198
= 20934 382
imp 20933 20935
imp 873 20936
all 20937
all 20938
spec 6705 801 6706
spec 20939 1 20940
spec 20931 801 20941
spec 20924 297 20942
mp 812 20943 948
+ 2275 800
= 20945 800
+ 2292 823
= 20947 823
+ 3144 1226
= 20949 1226
imp 20948 20950
imp 812 20951
+ 2313 856
= 20953 8
+ 3151 1235
= 20955 868
imp 20954 20956
imp 812 20957
all 20958
+ 2335 884
= 20960 8
+ 3159 1244
= 20962 382
imp 20961 20963
imp 873 20964
all 20965
all 20966
spec 6734 800 6735
spec 20967 1 20968
spec 20959 800 20969
spec 20952 473 20970
mp 812 20971 948
+ 2642 1273
= 20973 1273
imp 1045 20974
imp 812 20975
= 20973 868
imp 2210 20977
imp 812 20978
all 20979
= 20973 382
imp 2210 20981
imp 873 20982
all 20983
all 20984
spec 3201 54 3202
spec 20985 1 20986
spec 20980 54 20987
spec 20976 616 20988
mp 812 20989 948
mp 1045 20990 1101
mp 20946 20972 20991
mp 20918 20944 20992
mp 20882 20916 20993
mp 20845 20880 20994
mp 20806 20843 20995
mp 20767 20804 20996
mp 20725 20765 20997
= 116 4491
+ 4491 0
= 545 21000
imp 3876 21001
imp 20999 21002
= 501 11
imp 3876 21004
imp 9928 21005
all 21006
spec 9939 54 9940
spec 21007 4296 21008
spec 21003 3473 21009
mp 4478 21010 4567
mp 3851 21011 3962
subst 20722 20723 807 20998 21012
refl 20712
law 21014
subst 20721 20712 807 21013 21015
+ 807 6449
+ 806 6448
= 21018 806
+ 829 6455
= 21020 829
+ 840 6458
= 21022 840
imp 21021 21023
imp 812 21024
+ 862 6465
= 21026 8
+ 866 6468
= 21028 868
imp 21027 21029
imp 812 21030
all 21031
+ 890 6476
= 21033 8
+ 894 6479
= 21035 382
imp 21034 21036
imp 873 21037
all 21038
all 21039
+ 813 3537
+ 798 21041
+ 797 21042
+ 21043 101
= 21044 8
+ 51 21043
+ 21046 914
= 21047 382
imp 21045 21048
imp 873 21049
all 21050
all 21051
all 21052
spec 930 806 942
spec 21053 6448 21054
spec 21040 1 21055
spec 21032 806 21056
spec 21025 0 21057
mp 812 21058 948
+ 805 6447
= 21060 805
+ 828 6454
= 21062 828
+ 955 6512
= 21064 955
imp 21063 21065
imp 812 21066
+ 861 6464
= 21068 8
+ 964 6519
= 21070 868
imp 21069 21071
imp 812 21072
all 21073
+ 889 6475
= 21075 8
+ 973 6527
= 21077 382
imp 21076 21078
imp 873 21079
all 21080
all 21081
+ 21042 101
= 21083 8
+ 51 21042
+ 21085 914
= 21086 382
imp 21084 21087
imp 873 21088
all 21089
all 21090
all 21091
spec 930 805 942
spec 21092 6447 21093
spec 21082 1 21094
spec 21074 805 21095
spec 21067 8 21096
mp 812 21097 948
+ 804 6446
= 21099 804
+ 827 6453
= 21101 827
+ 1001 6554
= 21103 1001
imp 21102 21104
imp 812 21105
+ 860 6463
= 21107 8
+ 1010 6561
= 21109 868
imp 21108 21110
imp 812 21111
all 21112
+ 888 6474
= 21114 8
+ 1019 6569
= 21116 382
imp 21115 21117
imp 873 21118
all 21119
all 21120
+ 21041 101
= 21122 8
+ 51 21041
+ 21124 914
= 21125 382
imp 21123 21126
imp 873 21127
all 21128
all 21129
all 21130
spec 930 804 942
spec 21131 6446 21132
spec 21121 1 21133
spec 21113 804 21134
spec 21106 20 21135
mp 812 21136 948
+ 1049 6596
= 21138 1049
imp 4406 21139
imp 1106 21140
+ 1058 6603
= 21142 1060
imp 4413 21143
imp 1106 21144
all 21145
+ 1069 6611
= 21147 382
imp 4421 21148
imp 1125 21149
all 21150
all 21151
+ 55 3537
+ 21153 914
= 21154 382
imp 3677 21155
imp 1125 21156
all 21157
all 21158
all 21159
spec 1154 803 1167
spec 21160 4292 21161
spec 21152 54 21162
spec 21146 803 21163
spec 21141 101 21164
mp 1106 21165 1173
mp 4404 21166 4473
mp 21100 21137 21167
mp 21061 21098 21168
mp 21019 21059 21169
= 13110 807
+ 770 829
= 7173 21172
+ 21172 0
= 20719 21174
imp 6770 21175
imp 21173 21176
= 7098 8
+ 7098 1
= 21179 11
imp 6770 21180
imp 21178 21181
all 21182
= 7105 8
+ 7105 20
= 21185 11
imp 340 21186
imp 21184 21187
all 21188
all 21189
spec 462 13110 542
spec 21190 1 21191
spec 21183 807 21192
spec 21177 6449 21193
= 614 4296
= 7845 3855
imp 8623 21196
imp 3853 21197
spec 13979 3473 13980
spec 21198 4296 21199
mp 3851 21200 3962
+ 6449 4296
+ 6448 4295
= 21203 4295
+ 6455 4303
= 21205 4303
+ 6458 4306
= 21207 4306
imp 21206 21208
imp 812 21209
+ 6465 4314
= 21211 8
+ 6468 4317
= 21213 868
imp 21212 21214
imp 812 21215
all 21216
+ 6476 4326
= 21218 8
+ 6479 4329
= 21220 382
imp 21219 21221
imp 873 21222
all 21223
all 21224
spec 6501 4295 6502
spec 21225 1 21226
spec 21217 4295 21227
spec 21210 0 21228
mp 812 21229 948
+ 6447 4294
= 21231 4294
+ 6454 4302
= 21233 4302
+ 6512 4345
= 21235 4345
imp 21234 21236
imp 812 21237
+ 6464 4313
= 21239 8
+ 6519 4352
= 21241 868
imp 21240 21242
imp 812 21243
all 21244
+ 6475 4325
= 21246 8
+ 6527 4360
= 21248 382
imp 21247 21249
imp 873 21250
all 21251
all 21252
spec 6543 4294 6544
spec 21253 1 21254
spec 21245 4294 21255
spec 21238 8 21256
mp 812 21257 948
+ 6446 4293
= 21259 4293
+ 6453 4301
= 21261 4301
+ 6554 4376
= 21263 4376
imp 21262 21264
imp 812 21265
+ 6463 4312
= 21267 8
+ 6561 4383
= 21269 868
imp 21268 21270
imp 812 21271
all 21272
+ 6474 4324
= 21274 8
+ 6569 4391
= 21276 382
imp 21275 21277
imp 873 21278
all 21279
all 21280
spec 6585 4293 6586
spec 21281 1 21282
spec 21273 4293 21283
spec 21266 20 21284
mp 812 21285 948
+ 4292 4292
= 21287 4292
+ 4300 4300
= 21289 4300
+ 6596 4407
= 21291 4407
imp 21290 21292
imp 1045 21293
+ 4311 4311
= 21295 8
+ 6603 4414
= 21297 1060
imp 21296 21298
imp 1045 21299
all 21300
+ 4323 4323
= 21302 8
+ 6611 4422
= 21304 382
imp 21303 21305
imp 1065 21306
all 21307
all 21308
+ 6620 1079
= 21310 382
imp 6619 21311
imp 1065 21312
all 21313
all 21314
all 21315
spec 1094 4292 1095
spec 21316 4292 21317
spec 21309 54 21318
spec 21301 4292 21319
spec 21294 101 21320
mp 1045 21321 1101
+ 4442 4442
= 21323 4442
imp 6637 21324
imp 812 21325
+ 4447 4447
= 21327 868
imp 6643 21328
imp 812 21329
all 21330
+ 4453 4453
= 21332 382
imp 6650 21333
imp 873 21334
all 21335
all 21336
spec 20910 3474 20911
spec 21337 1 21338
spec 21331 3474 21339
spec 21326 116 21340
mp 812 21341 948
mp 6635 21342 6742
mp 21288 21322 21343
mp 21260 21286 21344
mp 21232 21258 21345
mp 21204 21230 21346
= 628 6751
imp 4479 21348
imp 6750 21349
spec 12741 6449 12742
spec 21350 4296 21351
mp 6748 21352 6819
mp 4478 21353 4567
subst 8623 21202 4296 21347 21354
mp 21195 21201 21355
subst 13878 4297 807 4477 21356
subst 13243 13877 807 21357 13986
mp 21171 21194 21358
mp 6748 21359 6819
subst 20720 21017 807 21170 21360
subst 20720 807 20712 21016 21361
mp 20717 20718 21362
intro 21363
mp 20694 20715 21364
= 196 116
imp 21366 83
all 21367
imp 21368 83
= 117 1
imp 21370 83
all 21371
imp 21372 83
= 572 531
imp 21374 83
all 21375
imp 21376 83
imp 200 21377
imp 20107 21378
= 3386 1
imp 21380 83
all 21381
imp 21382 83
= 12966 531
imp 21384 83
all 21385
imp 21386 83
imp 97 21387
imp 21383 21388
all 21389
spec 12987 1 12988
spec 21390 54 21391
spec 21379 101 21392
mp 21373 21393 542
= 54 101
spec 13012 101 13013
subst 14776 101 54 542 14778
mp 21395 21396 21397
mp 21369 21394 21398
mp 20690 21365 21399
mp 20684 20685 21400
intro 21401
mp 20120 20124 21402
mp 20107 20115 21403
mp 20103 21404 20674
intro 21405
= 524 631
imp 21407 83
all 21408
imp 21409 83
= 632 54
imp 21411 83
all 21412
imp 21413 83
imp 21414 83
imp 6906 83
= 10 709
imp 21417 83
all 21418
imp 21419 83
imp 21416 21420
spec 293 617 542
spec 21421 54 21422
= 14833 14831
imp 21424 83
all 21425
imp 21426 83
spec 161 14808 542
= 14840 14831
imp 21429 83
all 21430
imp 21431 83
+ 15180 709
= 14854 21433
imp 21434 83
all 21435
imp 21436 83
+ 21433 0
= 21438 8
imp 21439 83
all 21440
imp 21441 83
imp 21442 14862
imp 21437 21443
+ 1362 738
+ 21445 54
s 21446
+ 21447 0
= 21448 20
imp 21449 83
all 21450
imp 21451 83
= 21448 8
imp 21453 83
all 21454
imp 21455 83
imp 97 21456
imp 21452 21457
all 21458
spec 114 14809 542
spec 21459 14820 21460
spec 21444 14808 21461
= 14876 14820
spec 14837 1 542
= 15895 0
+ 51 15888
= 0 14835
= 14835 0
+ 51 15169
+ 21469 1392
+ 15169 1391
= 21471 15888
+ 466 14910
+ 21473 1408
+ 466 15663
= 21474 21475
+ 51 21473
+ 21477 1412
+ 51 21475
= 21478 21479
imp 21476 21480
imp 812 21481
+ 787 14921
+ 21483 1429
= 21484 8
+ 51 21483
+ 21486 1433
= 21487 868
imp 21485 21488
imp 812 21489
all 21490
+ 796 14933
+ 21492 1451
= 21493 8
+ 51 21492
+ 21495 1455
= 21496 382
imp 21494 21497
imp 873 21498
all 21499
all 21500
+ 1462 523
+ 901 21502
+ 874 21503
+ 822 21504
+ 799 21505
+ 798 21506
+ 797 21507
+ 21508 101
= 21509 8
+ 51 21508
+ 21511 914
= 21512 382
imp 21510 21513
imp 873 21514
all 21515
all 21516
all 21517
spec 930 15169 942
spec 21518 1391 21519
spec 21501 1 21520
spec 21491 15888 21521
spec 21482 0 21522
mp 812 21523 948
= 14911 15663
= 14914 15666
imp 21525 21526
imp 812 21527
= 14925 868
imp 14923 21529
imp 812 21530
all 21531
+ 14933 1450
= 21533 8
+ 14936 1508
= 21535 382
imp 21534 21536
imp 873 21537
all 21538
all 21539
+ 21507 101
= 21541 8
+ 51 21507
+ 21543 914
= 21544 382
imp 21542 21545
imp 873 21546
all 21547
all 21548
all 21549
spec 930 14897 942
spec 21550 1390 21551
spec 21540 1 21552
spec 21532 14900 21553
spec 21528 8 21554
mp 812 21555 948
= 14960 15662
= 14963 15711
imp 21557 21558
imp 812 21559
= 14971 868
imp 14969 21561
imp 812 21562
all 21563
+ 14932 1449
= 21565 8
+ 14979 1553
= 21567 382
imp 21566 21568
imp 873 21569
all 21570
all 21571
+ 21506 101
= 21573 8
+ 51 21506
+ 21575 914
= 21576 382
imp 21574 21577
imp 873 21578
all 21579
all 21580
all 21581
spec 930 14896 942
spec 21582 1389 21583
spec 21572 1 21584
spec 21564 14899 21585
spec 21560 20 21586
mp 812 21587 948
= 15003 7877
= 15006 15752
imp 21589 21590
imp 812 21591
= 15014 868
imp 15012 21593
imp 812 21594
all 21595
+ 14931 1448
= 21597 8
+ 15022 1598
= 21599 382
imp 21598 21600
imp 873 21601
all 21602
all 21603
+ 21505 101
= 21605 8
+ 51 21505
+ 21607 914
= 21608 382
imp 21606 21609
imp 873 21610
all 21611
all 21612
all 21613
spec 930 14895 942
spec 21614 1388 21615
spec 21604 1 21616
spec 21596 7869 21617
spec 21592 101 21618
mp 812 21619 948
= 15046 833
= 15049 8059
imp 21621 21622
imp 812 21623
= 15057 868
imp 15055 21625
imp 812 21626
all 21627
+ 10860 1447
= 21629 8
+ 15063 1643
= 21631 382
imp 21630 21632
imp 873 21633
all 21634
all 21635
+ 21504 101
= 21637 8
+ 51 21504
+ 21639 914
= 21640 382
imp 21638 21641
imp 873 21642
all 21643
all 21644
all 21645
spec 930 8759 942
spec 21646 1387 21647
spec 21636 1 21648
spec 21628 779 21649
spec 21624 116 21650
mp 812 21651 948
= 15086 832
= 15088 1182
imp 21653 21654
imp 1106 21655
= 15095 1060
imp 15094 21657
imp 1106 21658
all 21659
+ 10859 1446
= 21661 8
+ 11032 1688
= 21663 382
imp 21662 21664
imp 1125 21665
all 21666
all 21667
+ 21503 101
= 21669 8
+ 55 21503
+ 21671 914
= 21672 382
imp 21670 21673
imp 1125 21674
all 21675
all 21676
all 21677
spec 1154 8758 1167
spec 21678 1386 21679
spec 21668 54 21680
spec 21660 778 21681
spec 21656 297 21682
mp 1106 21683 1173
= 15115 831
= 15117 1228
imp 21685 21686
imp 1106 21687
= 15124 1060
imp 15123 21689
imp 1106 21690
all 21691
+ 10858 1439
= 21693 8
+ 11073 1733
= 21695 382
imp 21694 21696
imp 1125 21697
all 21698
all 21699
+ 21502 101
= 21701 8
+ 55 21502
+ 21703 914
= 21704 382
imp 21702 21705
imp 1125 21706
all 21707
all 21708
all 21709
spec 1154 8757 1167
spec 21710 1378 21711
spec 21700 54 21712
spec 21692 777 21713
spec 21688 473 21714
mp 1106 21715 1173
spec 15138 616 15158
mp 1757 21717 1805
mp 1268 21718 1337
mp 15109 21716 21719
mp 15080 21684 21720
mp 15039 21652 21721
mp 14996 21620 21722
mp 14953 21588 21723
mp 14901 21556 21724
mp 21472 21524 21725
= 14819 21469
+ 770 21473
= 14834 21728
+ 21728 0
= 14835 21730
imp 1819 21731
imp 21729 21732
= 21433 11
imp 1825 21734
imp 15181 21735
all 21736
= 16854 8
= 16860 11
imp 340 21739
imp 21738 21740
all 21741
all 21742
spec 462 14819 542
spec 21743 617 21744
spec 21737 21469 21745
spec 21733 1392 21746
= 14834 0
+ 51 17255
+ 5893 21749
+ 5892 17255
= 21751 15169
+ 466 15219
+ 5901 21753
= 21754 21473
+ 51 21753
+ 5904 21756
= 21757 21477
imp 21755 21758
imp 812 21759
+ 787 15231
+ 5913 21761
= 21762 8
+ 51 21761
+ 5916 21764
= 21765 868
imp 21763 21766
imp 812 21767
all 21768
+ 796 17053
+ 5926 21770
= 21771 8
+ 51 21770
+ 5929 21773
= 21774 382
imp 21772 21775
imp 873 21776
all 21777
all 21778
spec 5950 17255 5951
spec 21779 1 21780
spec 21769 15169 21781
spec 21760 0 21782
mp 812 21783 948
= 15220 14910
= 15223 14913
imp 21785 21786
imp 812 21787
= 15235 868
imp 15233 21789
imp 812 21790
all 21791
+ 5925 17053
= 21793 8
+ 5976 17056
= 21795 382
imp 21794 21796
imp 873 21797
all 21798
all 21799
spec 5992 15207 5993
spec 21800 1 21801
spec 21792 14897 21802
spec 21788 8 21803
mp 812 21804 948
= 15266 14909
= 15269 14962
imp 21806 21807
imp 812 21808
= 15277 868
imp 15275 21810
imp 812 21811
all 21812
+ 5924 17052
= 21814 8
+ 6018 17096
= 21816 382
imp 21815 21817
imp 873 21818
all 21819
all 21820
spec 6034 15206 6035
spec 21821 1 21822
spec 21813 14896 21823
spec 21809 20 21824
mp 812 21825 948
= 15308 14908
= 15311 15005
imp 21827 21828
imp 812 21829
= 15319 868
imp 15317 21831
imp 812 21832
all 21833
+ 5923 17051
= 21835 8
+ 6060 17136
= 21837 382
imp 21836 21838
imp 873 21839
all 21840
all 21841
spec 6076 15205 6077
spec 21842 1 21843
spec 21834 14895 21844
spec 21830 101 21845
mp 812 21846 948
= 15347 10831
= 15350 15048
imp 21848 21849
imp 812 21850
= 15358 868
imp 15356 21852
imp 812 21853
all 21854
+ 5922 17050
= 21856 8
+ 6102 17176
= 21858 382
imp 21857 21859
imp 873 21860
all 21861
all 21862
spec 6118 15204 6119
spec 21863 1 21864
spec 21855 8759 21865
spec 21851 116 21866
mp 812 21867 948
= 8935 10830
= 15375 11015
imp 21869 21870
imp 1045 21871
= 15381 1060
imp 8943 21873
imp 1045 21874
all 21875
+ 1440 885
= 21877 8
+ 6136 17214
= 21879 382
imp 21878 21880
imp 1065 21881
all 21882
all 21883
+ 6143 1079
= 21885 382
imp 1696 21886
imp 1065 21887
all 21888
all 21889
all 21890
spec 1094 1379 1095
spec 21891 801 21892
spec 21884 54 21893
spec 21876 8758 21894
spec 21872 297 21895
mp 1045 21896 1101
= 8976 10829
= 8978 11056
imp 21898 21899
imp 1106 21900
= 8985 1060
imp 8984 21902
imp 1106 21903
all 21904
+ 1439 884
= 21906 8
+ 1732 1244
= 21908 382
imp 21907 21909
imp 1125 21910
all 21911
all 21912
spec 1749 800 1750
spec 21913 54 21914
spec 21905 8757 21915
spec 21901 473 21916
mp 1106 21917 1173
spec 9010 616 9030
mp 1106 21919 1173
mp 1757 21920 1805
mp 8968 21918 21921
mp 8927 21897 21922
mp 15341 21868 21923
mp 15301 21847 21924
mp 15259 21826 21925
mp 15209 21805 21926
mp 21752 21784 21927
= 298 21749
= 14834 6166
imp 2251 21930
imp 6165 21931
= 1363 0
= 15180 11
imp 21933 21934
imp 6170 21935
all 21936
spec 6181 298 6182
spec 21937 5893 21938
spec 21932 21749 21939
mp 6163 21940 6438
= 3860 0
+ 3473 2827
+ 3472 2826
= 21944 17255
+ 3485 2841
= 21946 21753
+ 3493 2845
= 21948 21756
imp 21947 21949
imp 812 21950
+ 3501 2860
= 21952 8
+ 3509 2864
= 21954 868
imp 21953 21955
imp 812 21956
all 21957
+ 3518 2880
= 21959 8
+ 3526 2884
= 21961 382
imp 21960 21962
imp 873 21963
all 21964
all 21965
spec 3550 2826 3551
spec 21966 1 21967
spec 21958 17255 21968
spec 21951 0 21969
mp 812 21970 948
= 15507 15219
= 15509 15222
imp 21972 21973
imp 812 21974
= 15516 868
imp 15515 21976
imp 812 21977
all 21978
+ 3517 2879
= 21980 8
+ 3578 2937
= 21982 382
imp 21981 21983
imp 873 21984
all 21985
all 21986
spec 3595 2825 3596
spec 21987 1 21988
spec 21979 15207 21989
spec 21975 8 21990
mp 812 21991 948
= 15535 15218
= 15537 15268
imp 21993 21994
imp 812 21995
= 15544 868
imp 15543 21997
imp 812 21998
all 21999
+ 3516 2878
= 22001 8
+ 3623 2982
= 22003 382
imp 22002 22004
imp 873 22005
all 22006
all 22007
spec 3640 2824 3641
spec 22008 1 22009
spec 22000 15206 22010
spec 21996 20 22011
mp 812 22012 948
= 15563 15217
= 15565 15310
imp 22014 22015
imp 812 22016
= 15572 868
imp 15571 22018
imp 812 22019
all 22020
+ 887 2877
= 22022 8
+ 3668 3027
= 22024 382
imp 22023 22025
imp 873 22026
all 22027
all 22028
spec 3685 2823 3686
spec 22029 1 22030
spec 22021 15205 22031
spec 22017 101 22032
mp 812 22033 948
= 15591 15216
= 15593 15349
imp 22035 22036
imp 812 22037
= 15600 868
imp 15599 22039
imp 812 22040
all 22041
+ 886 2876
= 22043 8
+ 1129 3072
= 22045 382
imp 22044 22046
imp 873 22047
all 22048
all 22049
spec 4466 2822 4467
spec 22050 1 22051
spec 22042 15204 22052
spec 22038 116 22053
mp 812 22054 948
= 15615 15374
imp 3737 22056
imp 1045 22057
= 15620 1060
imp 3744 22059
imp 1045 22060
all 22061
+ 1198 3117
= 22063 382
imp 3752 22064
imp 1065 22065
all 22066
all 22067
spec 5135 2821 5136
spec 22068 54 22069
spec 22062 801 22070
spec 22058 297 22071
mp 1045 22072 1101
mp 3735 22073 3843
mp 15586 22055 22074
mp 15558 22034 22075
mp 15530 22013 22076
mp 15502 21992 22077
mp 21945 21971 22078
= 3860 3855
imp 3220 22080
imp 3853 22081
+ 54 616
= 22083 11
imp 3226 22084
imp 3859 22085
all 22086
spec 3870 297 3871
spec 22087 3473 22088
spec 22082 2827 22089
mp 3851 22090 3962
mp 3216 22091 3462
subst 21942 21943 21749 22079 22092
spec 464 297 542
subst 2251 1155 21749 22093 22094
mp 21929 21941 22095
subst 21748 21750 21469 21928 22096
mp 21727 21747 22097
mp 1815 22098 4287
subst 21468 21470 21466 21726 22099
refl 14820
law 22101
subst 21467 14820 21466 22100 22102
+ 21466 6449
+ 15888 6448
= 22105 15888
+ 21475 6455
= 22107 21475
+ 21479 6458
= 22109 21479
imp 22108 22110
imp 812 22111
+ 787 15673
+ 22113 6465
= 22114 8
+ 51 22113
+ 22116 6468
= 22117 868
imp 22115 22118
imp 812 22119
all 22120
+ 796 15684
+ 22122 6476
= 22123 8
+ 51 22122
+ 22125 6479
= 22126 382
imp 22124 22127
imp 873 22128
all 22129
all 22130
+ 799 7913
+ 798 22132
+ 797 22133
+ 22134 101
= 22135 8
+ 51 22134
+ 22137 914
= 22138 382
imp 22136 22139
imp 873 22140
all 22141
all 22142
all 22143
spec 930 15888 942
spec 22144 6448 22145
spec 22131 1 22146
spec 22121 15888 22147
spec 22112 0 22148
mp 812 22149 948
= 15664 15663
= 15667 15666
imp 22151 22152
imp 812 22153
= 15677 868
imp 15675 22155
imp 812 22156
all 22157
+ 15684 6475
= 22159 8
+ 15687 6527
= 22161 382
imp 22160 22162
imp 873 22163
all 22164
all 22165
+ 22133 101
= 22167 8
+ 51 22133
+ 22169 914
= 22170 382
imp 22168 22171
imp 873 22172
all 22173
all 22174
all 22175
spec 930 14900 942
spec 22176 6447 22177
spec 22166 1 22178
spec 22158 14900 22179
spec 22154 8 22180
mp 812 22181 948
= 15709 15662
= 15712 15711
imp 22183 22184
imp 812 22185
= 15720 868
imp 15718 22187
imp 812 22188
all 22189
+ 15683 6474
= 22191 8
+ 15728 6569
= 22193 382
imp 22192 22194
imp 873 22195
all 22196
all 22197
+ 22132 101
= 22199 8
+ 51 22132
+ 22201 914
= 22202 382
imp 22200 22203
imp 873 22204
all 22205
all 22206
all 22207
spec 930 14899 942
spec 22208 6446 22209
spec 22198 1 22210
spec 22190 14899 22211
spec 22186 20 22212
mp 812 22213 948
= 15750 7877
= 15753 15752
imp 22215 22216
imp 812 22217
= 15761 868
imp 15759 22219
imp 812 22220
all 22221
+ 7900 4323
= 22223 8
+ 15769 6611
= 22225 382
imp 22224 22226
imp 873 22227
all 22228
all 22229
+ 51 7913
+ 22231 914
= 22232 382
imp 8044 22233
imp 873 22234
all 22235
all 22236
all 22237
spec 930 7869 942
spec 22238 4292 22239
spec 22230 1 22240
spec 22222 7869 22241
spec 22218 101 22242
mp 812 22243 948
= 15790 8059
imp 4777 22245
imp 812 22246
= 15795 868
imp 4783 22248
imp 812 22249
all 22250
+ 8070 4453
= 22252 382
imp 4791 22253
imp 873 22254
all 22255
all 22256
+ 8077 914
= 22258 382
imp 4800 22259
imp 873 22260
all 22261
all 22262
all 22263
spec 930 779 942
spec 22264 3474 22265
spec 22257 1 22266
spec 22251 779 22267
spec 22247 116 22268
mp 812 22269 948
mp 4775 22270 4931
mp 15745 22244 22271
mp 15704 22214 22272
mp 15657 22182 22273
mp 22106 22150 22274
= 14809 21466
+ 770 21475
= 14832 22277
+ 22277 0
= 15895 22279
imp 6770 22280
imp 22278 22281
+ 14853 1
= 22283 11
imp 6770 22284
imp 15900 22285
all 22286
= 21447 8
+ 21447 20
= 22289 11
imp 340 22290
imp 22288 22291
all 22292
all 22293
spec 462 14809 542
spec 22294 1 22295
spec 22287 21466 22296
spec 22282 6449 22297
= 14832 0
= 16086 0
+ 3473 5254
+ 3472 5253
= 22302 15888
+ 3485 5261
= 22304 21475
+ 3493 5264
= 22306 21479
imp 22305 22307
imp 812 22308
+ 3501 5272
= 22310 8
+ 3509 5275
= 22312 868
imp 22311 22313
imp 812 22314
all 22315
+ 3518 5284
= 22317 8
+ 3526 5287
= 22319 382
imp 22318 22320
imp 873 22321
all 22322
all 22323
spec 3550 5253 3551
spec 22324 1 22325
spec 22316 15888 22326
spec 22309 0 22327
mp 812 22328 948
= 15932 15663
= 15934 15666
imp 22330 22331
imp 812 22332
= 15941 868
imp 15940 22334
imp 812 22335
all 22336
+ 3517 5283
= 22338 8
+ 3578 5333
= 22340 382
imp 22339 22341
imp 873 22342
all 22343
all 22344
spec 3595 5252 3596
spec 22345 1 22346
spec 22337 14900 22347
spec 22333 8 22348
mp 812 22349 948
= 15961 15662
= 15963 15711
imp 22351 22352
imp 812 22353
= 15970 868
imp 15969 22355
imp 812 22356
all 22357
+ 3516 5282
= 22359 8
+ 3623 5375
= 22361 382
imp 22360 22362
imp 873 22363
all 22364
all 22365
spec 3640 5251 3641
spec 22366 1 22367
spec 22358 14899 22368
spec 22354 20 22369
mp 812 22370 948
= 15989 15752
imp 8212 22372
imp 812 22373
= 15994 868
imp 8218 22375
imp 812 22376
all 22377
+ 3668 5417
= 22379 382
imp 8225 22380
imp 873 22381
all 22382
all 22383
spec 3685 5250 3686
spec 22384 1 22385
spec 22378 7869 22386
spec 22374 101 22387
mp 812 22388 948
mp 8210 22389 8257
mp 15955 22371 22390
mp 15926 22350 22391
mp 22303 22329 22392
= 14808 5254
= 16086 3855
imp 16085 22395
imp 3853 22396
= 14852 0
+ 54 14852
= 22399 11
imp 22398 22400
imp 3859 22401
all 22402
spec 3870 14808 3871
spec 22403 3473 22404
spec 22397 5254 22405
mp 3851 22406 3962
+ 51 16414
+ 22408 3473
+ 16414 3472
= 22410 5253
+ 466 16123
+ 22412 3485
= 22413 5261
+ 51 22412
+ 22415 3493
= 22416 5264
imp 22414 22417
imp 812 22418
+ 787 16137
+ 22420 3501
= 22421 8
+ 51 22420
+ 22423 3509
= 22424 868
imp 22422 22425
imp 812 22426
all 22427
+ 796 16152
+ 22429 3518
= 22430 8
+ 51 22429
+ 22432 3526
= 22433 382
imp 22431 22434
imp 873 22435
all 22436
all 22437
+ 903 54
+ 901 22439
+ 874 22440
+ 822 22441
+ 799 22442
+ 798 22443
+ 797 22444
+ 22445 101
= 22446 8
+ 51 22445
+ 22448 914
= 22449 382
imp 22447 22450
imp 873 22451
all 22452
all 22453
all 22454
spec 930 16414 942
spec 22455 3472 22456
spec 22438 1 22457
spec 22428 5253 22458
spec 22419 0 22459
mp 812 22460 948
= 16124 5260
= 16127 5318
imp 22462 22463
imp 812 22464
= 16141 868
imp 16139 22466
imp 812 22467
all 22468
+ 16152 3517
= 22470 8
+ 16155 3578
= 22472 382
imp 22471 22473
imp 873 22474
all 22475
all 22476
+ 22444 101
= 22478 8
+ 51 22444
+ 22480 914
= 22481 382
imp 22479 22482
imp 873 22483
all 22484
all 22485
all 22486
spec 930 16110 942
spec 22487 3471 22488
spec 22477 1 22489
spec 22469 5252 22490
spec 22465 8 22491
mp 812 22492 948
= 16178 5259
= 16181 5360
imp 22494 22495
imp 812 22496
= 16189 868
imp 16187 22498
imp 812 22499
all 22500
+ 16151 3516
= 22502 8
+ 16197 3623
= 22504 382
imp 22503 22505
imp 873 22506
all 22507
all 22508
+ 22443 101
= 22510 8
+ 51 22443
+ 22512 914
= 22513 382
imp 22511 22514
imp 873 22515
all 22516
all 22517
all 22518
spec 930 16109 942
spec 22519 3470 22520
spec 22509 1 22521
spec 22501 5251 22522
spec 22497 20 22523
mp 812 22524 948
= 16220 5258
= 16223 5402
imp 22526 22527
imp 812 22528
= 16231 868
imp 16229 22530
imp 812 22531
all 22532
+ 16150 887
= 22534 8
+ 16239 3668
= 22536 382
imp 22535 22537
imp 873 22538
all 22539
all 22540
+ 22442 101
= 22542 8
+ 51 22442
+ 22544 914
= 22545 382
imp 22543 22546
imp 873 22547
all 22548
all 22549
all 22550
spec 930 16108 942
spec 22551 803 22552
spec 22541 1 22553
spec 22533 5250 22554
spec 22529 101 22555
mp 812 22556 948
= 16262 817
= 16265 5444
imp 22558 22559
imp 812 22560
= 16273 868
imp 16271 22562
imp 812 22563
all 22564
+ 16149 886
= 22566 8
+ 16281 1129
= 22568 382
imp 22567 22569
imp 873 22570
all 22571
all 22572
+ 22441 101
= 22574 8
+ 51 22441
+ 22576 914
= 22577 382
imp 22575 22578
imp 873 22579
all 22580
all 22581
all 22582
spec 930 16107 942
spec 22583 802 22584
spec 22573 1 22585
spec 22565 790 22586
spec 22561 116 22587
mp 812 22588 948
= 16304 816
= 16307 1179
imp 22590 22591
imp 1106 22592
= 16315 1060
imp 16313 22594
imp 1106 22595
all 22596
+ 16148 885
= 22598 8
+ 16323 1198
= 22600 382
imp 22599 22601
imp 1125 22602
all 22603
all 22604
+ 22440 101
= 22606 8
+ 55 22440
+ 22608 914
= 22609 382
imp 22607 22610
imp 1125 22611
all 22612
all 22613
all 22614
spec 1154 16106 1167
spec 22615 801 22616
spec 22605 54 22617
spec 22597 789 22618
spec 22593 297 22619
mp 1106 22620 1173
= 16346 815
= 16349 1225
imp 22622 22623
imp 1106 22624
= 16357 1060
imp 16355 22626
imp 1106 22627
all 22628
+ 16147 884
= 22630 8
+ 16365 1244
= 22632 382
imp 22631 22633
imp 1125 22634
all 22635
all 22636
+ 22439 101
= 22638 8
+ 55 22439
+ 22640 914
= 22641 382
imp 22639 22642
imp 1125 22643
all 22644
all 22645
all 22646
spec 1154 16105 1167
spec 22647 800 22648
spec 22637 54 22649
spec 22629 788 22650
spec 22625 473 22651
mp 1106 22652 1173
spec 16383 616 16403
mp 1270 22654 1327
mp 1757 22655 1805
mp 16340 22653 22656
mp 16298 22621 22657
mp 16256 22589 22658
mp 16214 22557 22659
mp 16172 22525 22660
mp 16112 22493 22661
mp 22411 22461 22662
= 14807 22408
+ 770 22412
= 14830 22665
+ 22665 0
= 14831 22667
imp 3876 22668
imp 22666 22669
= 14852 11
imp 3876 22671
imp 16425 22672
all 22673
= 21445 8
+ 21445 20
= 22676 11
imp 340 22677
imp 22675 22678
all 22679
all 22680
spec 462 14807 542
spec 22681 54 22682
spec 22674 22408 22683
spec 22670 3473 22684
= 14830 0
+ 1849 1392
+ 1848 1391
= 22688 16414
+ 1864 1408
= 22690 22412
+ 1871 1412
= 22692 22415
imp 22691 22693
imp 812 22694
+ 1883 1429
= 22696 8
+ 1890 1433
= 22698 868
imp 22697 22699
imp 812 22700
all 22701
+ 1903 1451
= 22703 8
+ 1910 1455
= 22705 382
imp 22704 22706
imp 873 22707
all 22708
all 22709
spec 1934 1391 1935
spec 22710 1 22711
spec 22702 16414 22712
spec 22695 0 22713
mp 812 22714 948
= 16451 16123
= 16453 16126
imp 22716 22717
imp 812 22718
= 16460 868
imp 16459 22720
imp 812 22721
all 22722
+ 1902 1450
= 22724 8
+ 1962 1508
= 22726 382
imp 22725 22727
imp 873 22728
all 22729
all 22730
spec 1979 1390 1980
spec 22731 1 22732
spec 22723 16110 22733
spec 22719 8 22734
mp 812 22735 948
= 16490 16122
= 16492 16180
imp 22737 22738
imp 812 22739
= 16499 868
imp 16498 22741
imp 812 22742
all 22743
+ 1901 1449
= 22745 8
+ 2007 1553
= 22747 382
imp 22746 22748
imp 873 22749
all 22750
all 22751
spec 2024 1389 2025
spec 22752 1 22753
spec 22744 16109 22754
spec 22740 20 22755
mp 812 22756 948
= 16529 16121
= 16531 16222
imp 22758 22759
imp 812 22760
= 16538 868
imp 16537 22762
imp 812 22763
all 22764
+ 1900 1448
= 22766 8
+ 2052 1598
= 22768 382
imp 22767 22769
imp 873 22770
all 22771
all 22772
spec 2069 1388 2070
spec 22773 1 22774
spec 22765 16108 22775
spec 22761 101 22776
mp 812 22777 948
= 16568 16120
= 16570 16264
imp 22779 22780
imp 812 22781
= 16577 868
imp 16576 22783
imp 812 22784
all 22785
+ 1899 1447
= 22787 8
+ 2097 1643
= 22789 382
imp 22788 22790
imp 873 22791
all 22792
all 22793
spec 7816 1387 7817
spec 22794 1 22795
spec 22786 16107 22796
spec 22782 116 22797
mp 812 22798 948
= 16604 16119
= 16606 16306
imp 22800 22801
imp 1106 22802
= 16613 1060
imp 16612 22804
imp 1106 22805
all 22806
+ 1898 1446
= 22808 8
+ 2140 1688
= 22810 382
imp 22809 22811
imp 1125 22812
all 22813
all 22814
spec 2156 1386 2157
spec 22815 54 22816
spec 22807 16106 22817
spec 22803 297 22818
mp 1106 22819 1173
= 16632 16118
= 16634 16348
imp 22821 22822
imp 1106 22823
= 16641 1060
imp 16640 22825
imp 1106 22826
all 22827
+ 1897 1439
= 22829 8
+ 2182 1733
= 22831 382
imp 22830 22832
imp 1125 22833
all 22834
all 22835
spec 2198 1378 2199
spec 22836 54 22837
spec 22828 16105 22838
spec 22824 473 22839
mp 1106 22840 1173
spec 16655 616 16675
mp 1757 22842 1805
mp 1045 22843 1101
mp 16627 22841 22844
mp 16599 22820 22845
mp 16562 22799 22846
mp 16523 22778 22847
mp 16484 22757 22848
mp 16445 22736 22849
mp 22689 22715 22850
= 14830 2246
imp 1819 22852
imp 2245 22853
= 14851 11
imp 1825 22855
imp 2250 22856
all 22857
spec 2262 617 2263
spec 22858 1849 22859
spec 22854 1392 22860
mp 2243 22861 3466
mp 1815 22862 4287
subst 22686 22687 22408 22851 22863
mp 22664 22685 22864
mp 3851 22865 3962
subst 16085 22409 5254 22663 22866
mp 22394 22407 22867
subst 22300 22301 21466 22393 22868
spec 464 14808 542
subst 22299 15913 21466 22869 22870
mp 22276 22298 22871
mp 6748 22872 6819
subst 21465 22104 21466 22275 22873
subst 21465 21466 14820 22103 22874
mp 21463 21464 22875
intro 22876
mp 14839 21462 22877
= 21438 16846
imp 22879 83
all 22880
imp 22881 83
imp 6906 22882
imp 16844 22883
= 16855 21445
imp 22885 83
all 22886
imp 22887 83
+ 21445 8
= 16861 22889
imp 22890 83
all 22891
imp 22892 83
imp 97 22893
imp 22888 22894
all 22895
+ 737 6871
s 708
+ 22897 22898
+ 22899 0
= 22900 101
imp 22901 83
all 22902
imp 22903 83
+ 22899 20
+ 22905 0
= 22906 124
imp 22907 83
all 22908
imp 22909 83
imp 97 22910
imp 22904 22911
all 22912
all 22913
spec 133 14819 542
spec 22914 14807 22915
spec 22896 617 22916
spec 22884 54 22917
= 16840 16897
imp 22919 83
all 22920
imp 22921 83
imp 8586 22922
imp 16895 22923
= 16905 1362
imp 22925 83
all 22926
imp 22927 83
+ 1362 8
= 16910 22929
imp 22930 83
all 22931
imp 22932 83
imp 97 22933
imp 22928 22934
all 22935
+ 22897 0
= 22937 101
imp 22938 83
all 22939
imp 22940 83
+ 22897 20
+ 22942 0
= 22943 124
imp 22944 83
all 22945
imp 22946 83
imp 97 22947
imp 22941 22948
all 22949
all 22950
spec 133 689 542
spec 22951 757 22952
spec 22936 298 22953
spec 22924 617 22954
= 632 694
imp 22956 83
all 22957
imp 22958 83
= 16891 7039
imp 22960 83
all 22961
imp 22962 83
imp 6906 22963
imp 14732 22964
= 7016 737
imp 22966 83
all 22967
imp 22968 83
+ 737 8
= 14745 22970
imp 22971 83
all 22972
imp 22973 83
imp 97 22974
imp 22969 22975
all 22976
= 7033 101
imp 22978 83
all 22979
imp 22980 83
= 7038 124
imp 22982 83
all 22983
imp 22984 83
imp 97 22985
imp 22981 22986
all 22987
all 22988
spec 133 473 542
spec 22989 616 22990
spec 22977 617 22991
spec 22965 474 22992
mp 14718 22993 542
= 617 474
imp 1819 6906
spec 99 617 542
spec 22996 474 22997
= 0 694
refl 474
law 23000
subst 22999 474 617 542 23001
mp 22995 22998 23002
mp 22959 22994 23003
mp 16883 22955 23004
mp 8580 23005 542
mp 16832 22918 23006
mp 21414 23007 542
mp 21432 22878 23008
mp 21427 21428 23009
intro 23010
mp 21415 21423 23011
mp 21410 542 23012
mp 20680 21406 23013
mp 20099 542 23014
intro 23015
mp 8581 20679 23016
intro 23017
dne 23018
mp 20099 542 23019
intro 23020
gen 23021
mp 627 542 23022
intro 23023
dne 23024
mp 20098 542 23025
intro 23026
gen 23027
mp 613 542 23028
intro 23029
dne 23030
mp 245 542 23031
intro 23032
gen 23033
mp 560 542 23034
intro 23035
dne 23036
intro 23037
mp 601 23038 18021
intro 23039
mp 596 23040 18029
intro 23041
mp 587 23042 18037
intro 23043
mp 582 23044 18045
intro 23045
mp 561 23046 18053
intro 23047
mp 555 23048 18061
intro 23049
mp 604 23050 18749
intro 23051
mp 590 23052 18749
intro 23053
mp 570 23054 19802
intro 23055
mp 564 23056 18749
intro 23057
mp 515 23058 20022
intro 23059
mp 605 23060 20032
intro 23061
mp 592 23062 20040
intro 23063
mp 591 23064 20050
intro 23065
mp 578 23066 20058
intro 23067
mp 577 23068 20068
intro 23069
mp 571 23070 20076
intro 23071
mp 565 23072 20086
intro 23073
mp 547 23074 20094
intro 23075
mp 538 20097 23076
intro 23077
mp 541 544 23078
intro 23079
imp 546 3943
+ 556 54
= 23082 54
imp 23083 83
all 23084
imp 23085 83
imp 23086 83
imp 528 23087
imp 23088 83
imp 551 23089
imp 23090 83
imp 23081 23091
imp 23092 83
imp 20026 83
= 501 1
= 8 54
imp 23095 23096
= 149 608
imp 23098 83
all 23099
imp 23100 83
+ 609 20
= 23102 54
imp 23103 83
all 23104
imp 23105 83
imp 23106 83
imp 23101 23107
imp 23108 83
imp 18090 23109
imp 23110 83
imp 23097 23111
imp 23112 83
imp 23095 529
+ 609 8
= 23115 54
imp 23116 83
all 23117
imp 23118 83
imp 23119 83
imp 18078 23120
imp 23121 83
imp 18090 23122
imp 23123 83
imp 23114 23124
imp 23125 83
imp 23126 93
imp 23113 23127
= 608 1
imp 23129 23096
= 196 617
imp 23131 83
all 23132
imp 23133 83
= 149 617
imp 23135 83
all 23136
imp 23137 83
+ 623 20
= 23139 54
imp 23140 83
all 23141
imp 23142 83
imp 23143 83
imp 23138 23144
imp 23145 83
imp 23134 23146
imp 23147 83
imp 23130 23148
imp 23149 83
imp 23129 529
= 10 617
imp 23152 83
all 23153
imp 23154 83
+ 623 8
= 23156 54
imp 23157 83
all 23158
imp 23159 83
imp 23160 83
imp 23155 23161
imp 23162 83
imp 23134 23163
imp 23164 83
imp 23151 23165
imp 23166 83
imp 23167 93
imp 23150 23168
all 23169
imp 245 23096
= 421 54
imp 23172 83
all 23173
imp 23174 83
imp 23175 83
imp 420 23176
imp 23177 83
imp 251 23178
imp 23179 83
imp 23171 23180
imp 23181 83
imp 245 529
= 355 54
imp 23184 83
all 23185
imp 23186 83
imp 23187 83
imp 230 23188
imp 23189 83
imp 251 23190
imp 23191 83
imp 23183 23192
imp 23193 83
imp 23194 93
imp 23182 23195
all 23196
all 23197
spec 437 54 542
spec 23198 545 23199
spec 23170 0 23200
spec 23128 54 23201
mp 23094 23202 542
intro 3954
mp 23081 542 23204
mp 528 542 542
* 545 1
+ 23207 54
= 23208 54
spec 23084 1 542
* 501 1
+ 23211 54
= 23212 0
= 23212 5222
= 23211 0
* 3468 1
mul0 3468
law 23217
* 0 1
= 23211 23219
+ 0 297
= 3989 23221
spec 18 116 542
spec 23222 54 23223
refl 23207
law 23225
subst 23220 545 3468 23224 23226
subst 23215 23216 1 23218 23227
refl 23208
law 23229
subst 23214 23207 1 23228 23230
subst 23213 1044 54 1101 23231
mp 23209 23210 23232
intro 23233
mp 23086 23206 23234
intro 23235
intro 23236
mp 23090 23205 23237
intro 23238
mp 23093 23203 23239
intro 23240
mp 530 23080 23241
intro 23242
= 20 20
imp 546 23244
+ 556 101
= 23246 101
imp 23247 83
all 23248
imp 23249 83
imp 23250 83
imp 520 23251
imp 23252 83
imp 551 23253
imp 23254 83
imp 23245 23255
imp 23256 83
imp 20044 83
= 20 101
imp 23095 23259
= 318 608
imp 23261 83
all 23262
imp 23263 83
imp 613 83
imp 23265 83
imp 23264 23266
imp 23267 83
imp 18090 23268
imp 23269 83
imp 23260 23270
imp 23271 83
imp 23095 352
= 23115 116
imp 23274 83
all 23275
imp 23276 83
imp 23277 83
imp 18078 23278
imp 23279 83
imp 18090 23280
imp 23281 83
imp 23273 23282
imp 23283 83
imp 23284 340
imp 23272 23285
= 8 116
imp 23129 23287
= 23139 297
imp 23289 83
all 23290
imp 23291 83
imp 23292 83
imp 23138 23293
imp 23294 83
imp 23134 23295
imp 23296 83
imp 23288 23297
imp 23298 83
imp 23129 14776
= 23156 297
imp 23301 83
all 23302
imp 23303 83
imp 23304 83
imp 23155 23305
imp 23306 83
imp 23134 23307
imp 23308 83
imp 23300 23309
imp 23310 83
imp 23311 93
imp 23299 23312
all 23313
= 8 297
imp 245 23315
= 421 473
imp 23317 83
all 23318
imp 23319 83
imp 23320 83
imp 420 23321
imp 23322 83
imp 251 23323
imp 23324 83
imp 23316 23325
imp 23326 83
= 0 297
imp 245 23328
= 355 473
imp 23330 83
all 23331
imp 23332 83
imp 23333 83
imp 230 23334
imp 23335 83
imp 251 23336
imp 23337 83
imp 23329 23338
imp 23339 83
imp 23340 93
imp 23327 23341
all 23342
all 23343
spec 437 20 542
spec 23344 545 23345
spec 23314 8 23346
spec 23286 20 23347
mp 23258 23348 542
intro 13016
mp 23245 542 23350
mp 520 542 542
+ 23207 20
= 23353 20
spec 23248 1 542
+ 23211 101
= 23356 0
+ 0 101
= 23356 23358
refl 23353
law 23360
subst 23359 23207 1 23228 23361
subst 23357 606 20 10751 23362
mp 23354 23355 23363
intro 23364
mp 23250 23352 23365
intro 23366
intro 23367
mp 23254 23351 23368
intro 23369
mp 23257 23349 23370
intro 23371
mp 522 23243 23372
intro 23373
= 116 116
imp 546 23375
+ 556 297
= 23377 297
imp 23378 83
all 23379
imp 23380 83
imp 23381 83
imp 514 23382
imp 23383 83
imp 551 23384
imp 23385 83
imp 23376 23386
imp 23387 83
imp 20080 83
= 116 297
imp 23095 23390
= 510 608
imp 23392 83
all 23393
imp 23394 83
+ 609 297
= 23396 473
imp 23397 83
all 23398
imp 23399 83
imp 23400 83
imp 23395 23401
imp 23402 83
imp 18090 23403
imp 23404 83
imp 23391 23405
imp 23406 83
imp 23095 23328
= 23115 473
imp 23409 83
all 23410
imp 23411 83
imp 23412 83
imp 18078 23413
imp 23414 83
imp 18090 23415
imp 23416 83
imp 23408 23417
imp 23418 83
imp 23419 4479
imp 23407 23420
= 8 473
imp 23129 23422
= 23139 616
imp 23424 83
all 23425
imp 23426 83
imp 23427 83
imp 23138 23428
imp 23429 83
imp 23134 23430
imp 23431 83
imp 23423 23432
imp 23433 83
imp 23129 12997
= 23156 616
imp 23436 83
all 23437
imp 23438 83
imp 23439 83
imp 23155 23440
imp 23441 83
imp 23134 23442
imp 23443 83
imp 23435 23444
imp 23445 83
imp 23446 93
imp 23434 23447
all 23448
= 8 616
imp 245 23450
= 421 630
imp 23452 83
all 23453
imp 23454 83
imp 23455 83
imp 420 23456
imp 23457 83
imp 251 23458
imp 23459 83
imp 23451 23460
imp 23461 83
imp 245 7075
= 355 630
imp 23464 83
all 23465
imp 23466 83
imp 23467 83
imp 230 23468
imp 23469 83
imp 251 23470
imp 23471 83
imp 23463 23472
imp 23473 83
imp 23474 93
imp 23462 23475
all 23476
all 23477
spec 437 116 542
spec 23478 545 23479
spec 23449 101 23480
spec 23421 116 23481
mp 23389 23482 542
refl 116
law 23484
intro 23485
mp 23376 542 23486
mp 514 542 542
+ 23207 116
= 23489 116
spec 23379 1 542
+ 23211 297
= 23492 0
= 23492 23221
refl 23489
law 23495
subst 23494 23207 1 23228 23496
subst 23493 628 116 3967 23497
mp 23490 23491 23498
intro 23499
mp 23381 23488 23500
intro 23501
intro 23502
mp 23385 23487 23503
intro 23504
mp 23388 23483 23505
intro 23506
mp 516 23374 23507
intro 23508
imp 23126 509
imp 246 529
= 382 54
imp 23512 83
all 23513
imp 23514 83
imp 23515 83
imp 291 23516
imp 23517 83
imp 278 23518
imp 23519 83
imp 23511 23520
imp 23521 83
imp 23522 509
all 23523
spec 400 54 542
spec 23524 545 23525
spec 23510 0 23526
mp 23094 23527 542
mp 509 23509 23528
intro 23529
imp 23284 8641
imp 246 14776
= 382 297
imp 23533 83
all 23534
imp 23535 83
imp 23536 83
imp 291 23537
imp 23538 83
imp 278 23539
imp 23540 83
imp 23532 23541
imp 23542 83
imp 23543 675
all 23544
spec 400 20 542
spec 23545 545 23546
spec 23531 8 23547
mp 23258 23548 542
mp 405 23530 23549
intro 23550
imp 20062 83
= 3989 608
imp 23553 83
all 23554
imp 23555 83
imp 23556 566
= 18069 297
imp 23558 83
all 23559
imp 23560 83
imp 23561 171
imp 23562 83
imp 23557 23563
imp 23564 83
imp 23565 18771
= 28 617
imp 23567 83
all 23568
imp 23569 83
imp 23570 18768
= 14652 20
imp 23572 83
all 23573
imp 23574 83
imp 23575 171
imp 23576 83
imp 23571 23577
imp 23578 83
= 11 617
imp 23580 83
all 23581
imp 23582 83
imp 23579 23583
all 23584
spec 413 545 542
spec 23585 101 23586
spec 23566 20 23587
mp 23552 23588 542
mp 505 23551 23589
intro 23590
imp 23419 20111
imp 246 12997
= 382 616
imp 23594 83
all 23595
imp 23596 83
imp 23597 83
imp 291 23598
imp 23599 83
imp 278 23600
imp 23601 83
imp 23593 23602
imp 23603 83
imp 23604 8591
all 23605
spec 400 116 542
spec 23606 545 23607
spec 23592 101 23608
mp 23389 23609 542
mp 500 23591 23610
intro 23611
intro 23612
intro 23613
intro 23614
gen 23615
gen 23616
gen 23617
gen 23618
gen 23619
intro 23620
imp 184 83
spec 293 0 542
spec 292 8 23623
mp 23622 23624 542
mp 166 542 23625
intro 23626
dne 23627
intro 23628
gen 23629
gen 23630
mp 496 23621 23631
intro 23632
* 616 8
+ 23634 297
* 473 8
+ 23636 116
+ 23635 23637
= 23638 0
* 474 0
+ 23640 476
* 694 8
+ 23642 8716
= 23643 0
+ 70 476
+ 137 8716
+ 137 0
= 23646 23647
refl 23645
law 23649
subst 23648 476 8 542 23650
+ 64 8716
= 23643 23652
refl 23641
law 23654
subst 23653 474 20 542 23655
subst 23644 23645 382 23651 23656
* 0 297
* 0 473
+ 101 116
+ 23659 23660
+ 23658 23661
= 0 23643
+ 23658 23659
+ 23664 23660
* 8 473
* 8 616
+ 23666 23667
+ 23668 0
+ 23667 0
+ 23666 23670
= 23669 23671
* 20 616
+ 23673 8
+ 23674 0
+ 23673 11
= 23675 23676
all 23677
spec 26 23658 542
spec 23678 23659 23679
spec 23672 23660 23680
+ 23664 476
+ 23668 8716
= 23683 23669
spec 23222 101 23223
refl 23682
law 23686
subst 23684 476 23660 23685 23687
+ 0 8716
= 23643 23689
= 23642 0
* 8645 0
* 8673 8
= 23693 0
+ 480 478
+ 23636 23634
= 23696 0
+ 23658 478
+ 23666 23634
+ 23666 0
= 23699 23700
* 616 0
* 0 616
= 23702 23703
spec 66 473 542
spec 23704 0 23705
refl 23698
law 23707
subst 23701 478 23659 23706 23708
+ 0 23634
= 23696 23710
= 478 23659
spec 66 297 542
spec 23712 0 23713
refl 23695
law 23715
subst 23711 480 23658 23714 23716
subst 23697 23698 23664 23709 23717
* 8673 0
+ 478 23702
= 23719 23720
* 12967 0
+ 23702 59
= 23722 23723
all 23724
spec 80 297 542
spec 23725 473 23726
spec 23721 0 23727
subst 23694 23695 23664 23718 23728
= 23642 64
+ 0 616
= 3273 23731
spec 18 473 542
spec 23732 297 23733
refl 23640
law 23735
subst 23730 474 8645 23734 23736
subst 23691 23692 23664 23729 23737
subst 23690 23640 23664 23738 23655
subst 23644 23682 23665 23688 23739
subst 23644 23665 23662 23681 23740
subst 23663 23641 23662 23741 23655
+ 23659 116
+ 23658 101
+ 23743 23744
+ 23667 297
+ 23666 116
+ 23746 23747
= 23748 0
+ 23658 23660
+ 23659 23750
+ 23667 23700
= 23752 23671
* 20 630
+ 23754 11
+ 23754 0
+ 8 23756
= 23755 23757
all 23758
spec 37 23659 542
spec 23759 23658 23760
spec 23753 23660 23761
+ 116 23744
+ 23659 23763
+ 297 23747
+ 23667 23765
= 23766 23670
= 23765 0
+ 23658 476
+ 23666 8716
= 23770 23700
refl 23769
law 23772
subst 23771 476 23660 23685 23773
+ 297 23700
+ 23666 3989
= 23775 23776
+ 473 11
+ 8 3386
= 23778 23779
all 23780
spec 37 116 542
spec 23781 23658 23782
spec 23777 101 23783
subst 23768 23769 23750 23774 23784
refl 23764
law 23786
subst 23767 23763 23750 23785 23787
+ 23746 0
+ 23667 3989
= 23789 23790
+ 23754 8
+ 23792 0
= 23793 23755
all 23794
spec 26 23659 542
spec 23795 116 23796
spec 23791 23744 23797
subst 23749 23764 23751 23788 23798
subst 23749 23751 23662 23762 23799
+ 23743 481
+ 23746 23637
= 23802 23789
+ 0 116
= 23637 23804
refl 481
law 23806
subst 23805 480 23658 23714 23807
refl 23801
law 23809
subst 23803 481 23744 23808 23810
+ 0 23637
= 23638 23812
= 23635 23221
refl 479
law 23815
subst 23814 478 23659 23706 23816
refl 482
law 23818
subst 23813 479 23743 23817 23819
subst 23639 23801 23745 23811 23820
subst 23639 23745 23662 23800 23821
subst 23639 23662 23641 23742 23822
subst 23639 23641 382 23657 23823
intro 23824
intro 23825
gen 23826
gen 23827
gen 23828
gen 23829
gen 23830
gen 23831
gen 23832
mp 492 23633 23833
intro 23834
+ 787 8
= 0 23836
= 23836 0
spec 6 0 542
= 23836 16
refl 467
law 23841
subst 23840 466 1 2785 23842
subst 23838 5 0 23839 23843
subst 23837 467 0 23844 23842
subst 340 0 467 23845 542
intro 23846
gen 23847
gen 23848
gen 23849
mp 472 23835 23850
intro 23851
= 9 0
spec 18 0 542
spec 17 54 23854
+ 8 54
= 0 23856
= 23856 0
s 2
+ 8 1
s 23860
= 23861 173
add0 0
law 23863
refl 23859
law 23865
subst 23862 2 0 23864 23866
addS 0 1
law 23868
subst 23858 23859 173 23867 23869
refl 5222
law 23871
subst 23857 5222 173 23870 23872
subst 23853 5222 196 23855 23873
gen 23874
mp 465 23852 23875
intro 23876
= 476 0
+ 8 20
+ 20 101
= 23880 28
refl 23879
law 23882
subst 23881 20 0 542 23883
= 476 23358
refl 456
law 23886
subst 23885 101 8 542 23887
subst 23878 23879 11 23884 23888
intro 23889
intro 23890
gen 23891
gen 23892
gen 23893
gen 23894
mp 463 23877 23895
intro 23896
mp 443 542 542
intro 23898
intro 23899
mp 450 542 23900
intro 23901
dne 23902
spec 91 8 542
mp 442 23903 23904
= 0 531
refl 5
law 23907
subst 23906 5 0 23839 23908
subst 93 5 8 23905 23909
intro 23910
gen 23911
gen 23912
mp 455 23897 23913
intro 23914
imp 245 83
= 318 116
imp 23917 83
all 23918
imp 23919 83
imp 23920 423
imp 23921 83
= 149 116
imp 23923 83
all 23924
imp 23925 83
* 116 0
+ 23927 20
= 23928 297
imp 23929 83
all 23930
imp 23931 83
imp 23932 83
imp 23926 23933
imp 23934 83
= 101 20
imp 322 23930
imp 23937 83
imp 23936 83
imp 93 23939
= 296 297
imp 23941 83
all 23942
imp 23943 83
+ 333 101
= 23945 297
imp 23946 83
imp 23944 23947
imp 23948 83
= 510 473
imp 23950 83
all 23951
imp 23952 83
* 297 20
+ 23954 116
= 23955 473
imp 23956 83
imp 23953 23957
imp 23958 83
= 10 473
imp 23960 83
all 23961
imp 23962 83
* 297 8
+ 23964 0
= 23965 473
imp 23966 83
imp 23963 23967
imp 23968 83
imp 4479 83
imp 40 23970
imp 23971 83
imp 23969 23972
imp 23959 23973
= 6961 616
imp 23975 83
all 23976
imp 23977 83
* 473 101
+ 23979 297
= 23980 616
imp 23981 83
imp 23978 23982
imp 23983 83
= 10 616
imp 23985 83
all 23986
imp 23987 83
+ 23636 0
= 23989 616
imp 23990 83
imp 23988 23991
imp 23992 83
imp 3854 83
imp 339 23994
imp 23995 83
imp 23993 23996
imp 23984 23997
all 23998
= 318 630
imp 24000 83
all 24001
imp 24002 83
* 616 116
+ 24004 20
= 24005 630
imp 24006 83
imp 24003 24007
imp 24008 83
= 10 630
imp 24010 83
all 24011
imp 24012 83
+ 23634 0
= 24014 630
imp 24015 83
imp 24013 24016
imp 24017 83
= 116 8
imp 24019 341
imp 24020 83
imp 24018 24021
imp 24009 24022
all 24023
all 24024
= 318 708
imp 24026 83
all 24027
imp 24028 83
* 630 101
+ 24030 20
= 24031 708
imp 24032 83
imp 24029 24033
imp 24034 83
= 10 708
imp 24036 83
all 24037
imp 24038 83
* 630 8
+ 24040 0
= 24041 708
imp 24042 83
imp 24039 24043
imp 24044 83
imp 24045 343
imp 24035 24046
all 24047
all 24048
all 24049
= 324 737
imp 24051 83
imp 322 24052
imp 24053 83
= 334 737
imp 24055 83
imp 332 24056
imp 24057 83
imp 24058 343
imp 24054 24059
all 24060
all 24061
all 24062
all 24063
spec 350 297 542
spec 24064 116 24065
spec 24050 8 24066
spec 24025 101 24067
spec 23999 0 24068
spec 23974 20 24069
mp 23949 24070 542
mp 23938 24071 542
mp 23936 542 542
intro 24073
intro 24074
mp 23940 24072 24075
intro 24076
dne 24077
intro 24078
mp 322 542 542
mp 23929 24080 542
intro 24081
mp 23938 24079 24082
mp 23936 542 24083
intro 24084
gen 24085
mp 23931 542 24086
intro 24087
dne 24088
intro 24089
mp 23932 542 542
intro 24091
intro 24092
mp 23934 542 24093
intro 24094
dne 24095
mp 23932 24090 24096
intro 24097
mp 23926 542 542
intro 24099
intro 24100
mp 23934 542 24101
intro 24102
dne 24103
mp 23926 24098 24104
intro 24105
imp 20098 23287
imp 21369 23935
imp 24108 83
imp 24107 24109
mp 24108 542 542
intro 24111
intro 24112
mp 24110 542 24113
intro 24114
dne 24115
= 1 101
imp 24117 83
= 5 116
imp 24119 83
all 24120
imp 24121 83
imp 6770 83
imp 24123 200
imp 91 24124
spec 190 1 542
spec 24125 101 24126
spec 91 101 542
mp 24122 24127 24128
subst 171 1 101 542 6811
mp 20098 542 24130
intro 24131
mp 24118 24129 24132
mp 21369 24116 24133
mp 23935 24106 24134
intro 24135
mp 23920 542 542
mp 422 24137 542
intro 24138
mp 23922 24136 24139
mp 40 542 24140
intro 24141
gen 24142
mp 424 542 24143
intro 24144
dne 24145
intro 24146
mp 425 542 542
intro 24148
intro 24149
mp 427 542 24150
intro 24151
dne 24152
mp 425 24147 24153
intro 24154
mp 420 542 542
intro 24156
intro 24157
mp 427 542 24158
intro 24159
dne 24160
mp 420 24155 24161
intro 24162
mp 429 542 542
intro 24164
intro 24165
mp 431 542 24166
intro 24167
dne 24168
= 1 20
imp 24170 83
= 5 101
imp 24172 83
all 24173
imp 24174 83
spec 24125 20 24126
spec 91 20 542
mp 24175 24176 24177
subst 171 1 20 542 6811
mp 245 542 24179
intro 24180
mp 24171 24178 24181
mp 251 24169 24182
mp 428 24163 24183
mp 93 542 24184
intro 24185
mp 353 542 542
intro 24187
intro 24188
mp 365 542 24189
intro 24190
dne 24191
mp 245 24192 542
refl 0
law 24194
subst 452 0 101 24193 24195
mp 416 542 542
intro 24197
intro 24198
mp 431 542 24199
intro 24200
dne 24201
mp 245 24202 542
subst 340 101 0 24196 24203
mp 93 542 24204
intro 24205
mp 23916 24186 24206
intro 24207
dne 24208
intro 24209
intro 24210
gen 24211
gen 24212
gen 24213
gen 24214
mp 438 23915 24215
intro 24216
imp 106 83
= 16 20
spec 395 8 542
= 23879 0
mp 406 542 542
intro 24222
intro 24223
mp 409 542 24224
intro 24225
dne 24226
imp 14722 83
imp 24228 8641
spec 186 20 542
spec 24229 8 24230
mp 24218 24231 542
mp 405 24227 24232
spec 17 8 23854
subst 24221 11 20 24233 24234
mp 24219 24220 24235
intro 24236
mp 397 542 24237
intro 24238
mp 407 542 542
intro 24240
intro 24241
mp 409 542 24242
intro 24243
dne 24244
mp 106 24245 542
subst 452 0 1 24246 24195
subst 8641 1 0 24247 24177
mp 397 542 24248
intro 24249
mp 24218 24239 24250
intro 24251
dne 24252
intro 24253
gen 24254
gen 24255
gen 24256
mp 414 24217 24257
intro 24258
imp 245 171
= 23647 116
imp 24261 83
imp 255 24262
imp 24263 83
imp 24264 83
all 24265
imp 24266 83
imp 251 24267
imp 24268 83
imp 24260 24269
imp 24270 83
imp 24271 83
all 24272
= 231 297
imp 24274 83
imp 230 24275
imp 24276 83
imp 24277 83
all 24278
imp 24279 83
imp 278 24280
imp 24281 83
imp 274 24282
imp 24283 83
imp 24284 83
all 24285
imp 24286 83
spec 286 20 542
spec 24287 8 24288
= 28 116
imp 24290 83
all 24291
imp 24292 83
+ 8 70
= 24294 101
spec 24291 70 542
+ 20 137
= 24297 0
imp 20098 246
= 136 297
imp 24300 83
imp 332 24301
imp 24302 83
imp 24303 83
all 24304
imp 24305 83
imp 21369 24306
imp 24307 83
imp 24299 24308
imp 24309 83
imp 20098 14776
+ 23927 8
= 24312 297
imp 24313 83
all 24314
imp 24315 83
imp 24316 83
imp 255 24317
imp 24318 83
imp 21369 24319
imp 24320 83
imp 24311 24321
imp 24322 83
imp 24323 24261
imp 24310 24324
imp 20099 246
+ 23954 0
= 24327 473
imp 24328 83
imp 23963 24329
imp 24330 83
imp 24331 83
all 24332
imp 24333 83
imp 20119 24334
imp 24335 83
imp 24326 24336
imp 24337 83
imp 20099 23328
+ 480 8
= 24340 473
imp 24341 83
all 24342
imp 24343 83
imp 24344 83
imp 332 24345
imp 24346 83
imp 20119 24347
imp 24348 83
imp 24339 24349
imp 24350 83
imp 24351 335
imp 24338 24352
all 24353
= 257 616
imp 24355 83
imp 255 24356
imp 24357 83
imp 24358 83
all 24359
imp 24360 83
imp 251 24361
imp 24362 83
imp 247 24363
imp 24364 83
imp 245 12997
= 355 616
imp 24367 83
all 24368
imp 24369 83
imp 24370 83
imp 230 24371
imp 24372 83
imp 251 24373
imp 24374 83
imp 24366 24375
imp 24376 83
= 231 473
imp 24377 24378
imp 24365 24379
all 24380
all 24381
spec 378 101 542
spec 24382 20 24383
spec 24354 0 24384
spec 24325 8 24385
mp 24271 24386 542
mp 432 24387 542
* 0 20
+ 24389 8
+ 137 20
= 0 24391
= 24391 45
* 0 101
= 354 24394
spec 66 20 542
spec 24395 0 24396
refl 382
law 24398
subst 24393 70 24389 24397 24399
subst 24392 382 24390 24400 24399
+ 8 24389
= 28 45
spec 18 8 542
spec 24403 24389 24404
= 24297 28
refl 24294
law 24407
subst 24406 70 24389 24397 24408
subst 24298 24402 24390 24405 24409
subst 24298 24390 382 24401 24410
subst 24298 382 101 24388 24411
mp 24295 24296 24412
intro 24413
mp 24293 542 24414
intro 24415
gen 24416
mp 24273 24289 24417
intro 24418
dne 24419
intro 24420
gen 24421
gen 24422
gen 24423
mp 401 24259 24424
intro 24425
imp 20098 245
+ 323 0
= 24428 297
imp 24429 83
imp 332 24430
imp 24431 83
imp 24432 83
all 24433
imp 24434 83
imp 21369 24435
imp 24436 83
imp 24427 24437
imp 24438 83
imp 24323 261
imp 24439 24440
imp 21369 24441
imp 24351 338
imp 24338 24443
imp 20119 24444
all 24445
imp 24378 83
imp 230 24447
imp 24448 83
imp 24377 24449
imp 24365 24450
imp 251 24451
all 24452
all 24453
spec 372 101 542
spec 24454 20 24455
spec 24446 8 24456
spec 24442 0 24457
mp 251 24458 24182
mp 268 24459 542
mp 366 24460 542
mp 232 542 542
intro 24462
intro 24463
mp 234 24461 24464
intro 24465
dne 24466
mp 232 542 24467
intro 24468
+ 256 8
= 24470 0
= 24470 16
= 256 0
= 256 24389
refl 69
law 24475
subst 24474 20 1 542 24476
subst 24473 770 1 2796 24477
refl 231
law 24479
subst 24472 69 1 24478 24480
subst 24471 5 0 23839 24481
subst 24471 0 101 24193 24482
mp 232 542 24483
intro 24484
mp 23916 24469 24485
intro 24486
dne 24487
intro 24488
intro 24489
gen 24490
gen 24491
gen 24492
gen 24493
mp 379 24426 24494
intro 24495
mp 265 542 542
intro 24497
intro 24498
mp 267 542 24499
intro 24500
dne 24501
mp 251 24502 542
= 24470 116
imp 24504 83
imp 23926 24505
imp 24506 83
* 297 116
+ 24508 0
= 24509 473
imp 24510 83
imp 23963 24511
imp 24512 83
imp 521 83
imp 10736 24514
= 149 297
imp 24516 83
all 24517
imp 24518 83
+ 323 8
= 24520 297
imp 24521 83
imp 24519 24522
imp 24523 83
= 318 473
imp 24525 83
all 24526
imp 24527 83
+ 24508 20
= 24529 473
imp 24530 83
imp 24528 24531
imp 24532 83
imp 23969 24021
imp 24533 24534
= 296 616
imp 24536 83
all 24537
imp 24538 83
* 473 297
+ 24540 101
= 24541 616
imp 24542 83
imp 24539 24543
imp 24544 83
imp 10736 83
imp 9928 24546
imp 24547 83
imp 23993 24548
imp 24545 24549
all 24550
* 616 473
+ 24552 20
= 24553 630
imp 24554 83
imp 24003 24555
imp 24556 83
imp 9933 341
imp 24558 83
imp 24018 24559
imp 24557 24560
all 24561
all 24562
spec 24050 101 24066
spec 24563 8 24564
spec 24551 0 24565
spec 24535 20 24566
mp 24524 24567 542
mp 23938 24568 542
mp 521 542 542
intro 24570
intro 24571
mp 24515 24569 24572
intro 24573
dne 24574
subst 24513 8 20 24575 542
intro 24576
mp 23938 24577 24082
mp 328 542 24578
intro 24579
gen 24580
mp 23931 542 24581
intro 24582
dne 24583
intro 24584
mp 23932 24585 24096
intro 24586
mp 23926 24587 24104
intro 24588
mp 21369 24116 542
mp 23935 24589 24590
intro 24591
mp 258 542 542
intro 24593
intro 24594
mp 260 542 24595
intro 24596
dne 24597
mp 258 24592 24598
intro 24599
mp 255 542 542
intro 24601
intro 24602
mp 260 542 24603
intro 24604
dne 24605
mp 255 24600 24606
intro 24607
mp 261 24608 542
mp 24507 542 24609
intro 24610
gen 24611
mp 263 24503 24612
intro 24613
dne 24614
intro 24615
intro 24616
intro 24617
gen 24618
gen 24619
gen 24620
gen 24621
mp 373 24496 24622
intro 24623
= 297 173
imp 24625 83
all 24626
spec 201 116 542
= 196 208
imp 24629 83
all 24630
imp 24631 83
= 196 295
imp 24633 83
all 24634
imp 24635 83
imp 8636 200
imp 24636 24637
spec 18095 148 18096
spec 24638 116 24639
imp 91 206
spec 155 1 542
spec 24641 20 24642
mp 24175 24643 24177
mp 24632 24640 24644
intro 24080
intro 24646
mp 327 542 24647
intro 24648
dne 24649
mp 322 24645 24650
mp 20119 24628 24651
= 116 20
imp 339 83
imp 24653 24654
imp 24655 83
= 296 9
imp 24657 83
all 24658
imp 24659 83
* 173 116
+ 24661 101
= 24662 473
imp 24663 83
imp 24660 24664
imp 24665 83
* 173 20
+ 24667 8
= 24668 473
imp 24669 83
imp 153 24670
imp 24671 83
= 102 297
imp 24673 83
all 24674
imp 24675 83
= 3989 101
imp 24677 83
all 24678
imp 24679 83
spec 20113 20 20114
= 318 148
imp 24682 83
all 24683
imp 24684 83
* 9 101
+ 24686 20
= 24687 616
+ 58 116
= 24689 616
imp 24690 8641
imp 24688 24691
imp 24685 24692
= 296 208
imp 24694 83
all 24695
imp 24696 83
* 148 8
+ 24698 101
= 24699 630
* 148 0
+ 24701 297
= 24702 630
imp 24703 184
imp 24700 24704
imp 24697 24705
all 24706
= 510 295
imp 24708 83
all 24709
imp 24710 83
* 208 8
+ 24712 116
= 24713 708
+ 213 20
= 24715 708
imp 24716 184
imp 24714 24717
imp 24711 24718
all 24719
all 24720
= 304 737
= 307 737
imp 24723 184
imp 24722 24724
imp 302 24725
all 24726
all 24727
all 24728
= 304 902
= 307 902
imp 24731 184
imp 24730 24732
imp 302 24733
all 24734
all 24735
all 24736
all 24737
spec 316 473 542
spec 24738 0 24739
spec 24729 8 24740
spec 24721 101 24741
spec 24707 20 24742
spec 24693 116 24743
mp 153 24744 542
mp 24669 24745 542
mp 24663 24746 542
mp 24680 24681 24747
= 510 148
imp 24749 83
all 24750
imp 24751 83
* 9 297
+ 24753 116
= 24754 616
+ 58 20
= 24756 616
imp 24757 20111
imp 24755 24758
imp 24752 24759
= 6961 208
imp 24761 83
all 24762
imp 24763 83
+ 24698 297
= 24765 630
+ 24701 101
= 24767 630
imp 24768 184
imp 24766 24769
imp 24764 24770
all 24771
= 8582 295
imp 24773 83
all 24774
imp 24775 83
+ 24712 473
= 24777 708
imp 24778 24717
imp 24776 24779
all 24780
all 24781
spec 24729 101 24740
spec 24782 8 24783
spec 24772 116 24784
spec 24760 20 24785
mp 24660 24786 542
mp 24663 24787 542
mp 24669 24788 542
mp 24676 24748 24789
mp 24653 542 24790
+ 24661 8
= 24662 24792
= 23804 45
imp 24794 24653
= 23221 16
imp 24796 9928
all 24797
spec 49 101 542
spec 24798 8 24799
spec 24795 24661 24800
= 24754 0
= 24687 24756
subst 23328 116 20 24790 23485
refl 24668
law 24805
subst 24803 20 116 24804 24806
= 0 24687
subst 24808 24668 473 542 24806
subst 3226 24668 24792 24807 24809
subst 24802 473 24792 24810 542
mp 24793 24801 24811
mp 339 24791 24812
intro 24813
intro 24814
mp 24669 542 542
intro 24816
intro 24817
mp 24671 542 24818
intro 24819
dne 24820
mp 24669 24815 24821
intro 24822
mp 153 542 542
intro 24824
intro 24825
mp 24671 542 24826
intro 24827
dne 24828
mp 153 24823 24829
intro 24830
= 318 8
imp 24832 83
all 24833
imp 24834 83
+ 24394 20
= 24836 616
imp 24837 83
imp 24835 24838
imp 24839 83
subst 24840 297 173 542 542
mp 24672 24831 24841
intro 24842
mp 24663 542 542
intro 24844
intro 24845
mp 24665 542 24846
intro 24847
dne 24848
mp 24663 24843 24849
intro 24850
mp 24660 542 542
intro 24852
intro 24853
mp 24665 542 24854
intro 24855
dne 24856
mp 24660 24851 24857
intro 24858
+ 23658 116
= 24860 616
imp 24861 83
imp 670 24862
imp 24863 83
subst 24864 297 173 542 542
mp 24666 24859 24865
mp 24656 542 24866
intro 24867
gen 24868
mp 24627 24652 24869
intro 24870
dne 24871
intro 24872
intro 24873
gen 24874
gen 24875
gen 24876
gen 24877
gen 24878
gen 24879
mp 351 24624 24880
intro 24881
* 298 20
+ 24883 116
s 24884
+ 24885 0
= 24886 24884
imp 24887 83
all 24888
imp 24889 83
spec 161 304 542
* 298 8
+ 24892 101
+ 24893 0
= 24894 24884
imp 24895 83
all 24896
imp 24897 83
= 24886 24893
imp 24899 83
all 24900
imp 24901 83
* 718 101
+ 24903 297
s 24904
+ 24905 0
* 718 20
+ 24907 116
= 24906 24908
imp 24909 83
all 24910
imp 24911 83
+ 24908 0
= 24913 8
imp 24914 83
all 24915
imp 24916 83
= 24906 8
imp 24918 83
all 24919
imp 24920 83
imp 24917 24921
imp 24912 24922
* 1363 116
+ 24924 473
s 24925
+ 24926 0
= 24927 20
imp 24928 83
all 24929
imp 24930 83
= 24927 8
imp 24932 83
all 24933
imp 24934 83
imp 97 24935
imp 24931 24936
all 24937
s 304
spec 114 24939 542
spec 24938 307 24940
spec 24923 304 24941
+ 24883 298
+ 24943 0
= 24944 24893
imp 24945 83
all 24946
imp 24947 83
= 24886 24943
imp 24949 83
all 24950
imp 24951 83
+ 24903 718
= 24906 24953
imp 24954 83
all 24955
imp 24956 83
+ 24953 0
= 24958 8
imp 24959 83
all 24960
imp 24961 83
imp 24962 24921
imp 24957 24963
+ 303 295
spec 24938 24965 24940
spec 24964 307 24966
+ 24883 295
+ 24968 0
= 24969 24943
imp 24970 83
all 24971
imp 24972 83
= 24886 24968
imp 24974 83
all 24975
imp 24976 83
+ 24903 298
= 24906 24978
imp 24979 83
all 24980
imp 24981 83
+ 24978 0
= 24983 8
imp 24984 83
all 24985
imp 24986 83
imp 24987 24921
imp 24982 24988
+ 303 208
spec 24938 24990 24940
spec 24989 24965 24991
= 24939 24990
= 24885 0
imp 24994 24921
spec 99 24939 542
spec 24995 24990 24996
= 0 24968
addS 303 101
law 24999
refl 24990
law 25001
subst 24998 24990 24939 25000 25002
mp 24993 24997 25003
mp 24977 24992 25004
+ 24883 0
= 25006 24883
imp 25007 83
all 25008
imp 25009 83
+ 24903 0
= 25011 24903
imp 25012 83
all 25013
imp 25014 83
+ 24903 8
= 24983 25016
imp 25017 83
all 25018
imp 25019 83
imp 670 25020
imp 25015 25021
+ 24924 0
= 25023 24924
imp 25024 83
all 25025
imp 25026 83
+ 24924 20
+ 25028 0
+ 24924 8
= 25029 25030
imp 25031 83
all 25032
imp 25033 83
imp 97 25034
imp 25027 25035
all 25036
* 6869 297
+ 25038 0
= 25039 101
imp 25040 83
all 25041
imp 25042 83
+ 25038 20
+ 25044 0
= 25045 124
imp 25046 83
all 25047
imp 25048 83
imp 97 25049
imp 25043 25050
all 25051
all 25052
spec 133 303 542
spec 25053 303 25054
spec 25037 208 25055
spec 25022 295 25056
spec 86 303 542
mp 25010 25057 25058
mp 302 25059 542
mp 24973 25005 25060
mp 24952 24967 25061
+ 24892 0
= 25063 24893
imp 25064 83
all 25065
imp 25066 83
= 24944 24892
imp 25068 83
all 25069
imp 25070 83
= 24958 24907
imp 25072 83
all 25073
imp 25074 83
+ 24907 0
= 25076 8
imp 25077 83
all 25078
imp 25079 83
imp 25080 24962
imp 25075 25081
+ 24924 1363
+ 25083 0
= 25084 20
imp 25085 83
all 25086
imp 25087 83
= 25084 8
imp 25089 83
all 25090
imp 25091 83
imp 97 25092
imp 25088 25093
all 25094
spec 114 24965 542
spec 25095 306 25096
spec 25082 307 25097
* 298 148
+ 25099 0
= 25100 24892
imp 25101 83
all 25102
imp 25103 83
= 24944 25099
imp 25105 83
all 25106
imp 25107 83
* 718 208
= 24958 25109
imp 25110 83
all 25111
imp 25112 83
+ 25109 0
= 25114 8
imp 25115 83
all 25116
imp 25117 83
imp 25118 24962
imp 25113 25119
* 295 9
spec 25095 25121 25096
spec 25120 306 25122
= 24965 25121
= 24943 0
imp 25125 24962
spec 99 24965 542
spec 25126 25121 25127
= 0 25099
mulS 295 8
law 25130
refl 25121
law 25132
subst 25129 25121 24965 25131 25133
mp 25124 25128 25134
mp 25108 25123 25135
= 510 298
imp 25137 83
all 25138
imp 25139 83
= 6961 718
imp 25141 83
all 25142
imp 25143 83
* 718 8
= 25114 25145
imp 25146 83
all 25147
imp 25148 83
imp 24835 25149
imp 25144 25150
= 8582 1363
imp 25152 83
all 25153
imp 25154 83
* 1363 20
+ 25156 0
* 1363 8
= 25157 25158
imp 25159 83
all 25160
imp 25161 83
imp 97 25162
imp 25155 25163
all 25164
* 6869 20
+ 25166 0
= 25167 137
imp 25168 83
all 25169
imp 25170 83
imp 97 25171
imp 17975 25172
all 25173
all 25174
spec 146 295 542
spec 25175 295 25176
spec 25165 9 25177
spec 25151 0 25178
spec 86 295 542
mp 25140 25179 25180
mp 166 25181 542
mp 25104 25136 25182
mp 25071 25098 25183
= 307 307
spec 25065 20 542
refl 307
law 25187
mp 25185 25186 25188
intro 25189
mp 25067 25184 25190
mp 24948 25062 25191
mp 24902 24942 25192
= 307 304
= 24893 0
imp 25195 24917
spec 99 307 542
spec 25196 304 25197
= 0 24884
refl 304
law 25200
subst 25199 304 297 542 25201
subst 25195 297 304 25202 542
mp 25194 25198 25203
mp 24898 25193 25204
mp 24890 24891 25205
intro 25206
mp 166 25207 23625
intro 25208
dne 25209
intro 25210
intro 25211
intro 25212
gen 25213
gen 25214
gen 25215
gen 25216
gen 25217
gen 25218
mp 317 24882 25219
intro 25220
imp 452 83
spec 190 0 542
spec 189 8 25223
imp 110 83
imp 25225 397
spec 186 8 542
spec 25226 0 25227
mp 180 25228 542
mp 184 25224 25229
imp 340 110
spec 99 8 542
spec 25231 0 25232
subst 452 0 8 542 24195
mp 93 25233 25234
mp 97 542 25235
intro 25236
mp 25222 25230 25237
intro 25238
gen 25239
gen 25240
mp 294 25221 25241
intro 25242
= 231 116
imp 25244 83
imp 230 25245
imp 25246 83
imp 25247 83
all 25248
imp 25249 83
imp 25250 83
all 25251
imp 25252 83
imp 200 25253
spec 243 8 542
spec 25254 0 25255
spec 24125 0 24126
spec 91 0 542
mp 91 25257 25258
subst 171 1 0 542 6811
mp 171 542 25260
intro 25261
mp 24123 25259 25262
mp 200 25256 25263
imp 24273 83
imp 20098 171
imp 338 83
all 25267
imp 25268 83
imp 21369 25269
imp 25270 83
imp 25266 25271
imp 25272 83
imp 25273 83
all 25274
imp 25275 83
spec 25274 8 542
imp 261 24439
imp 338 24338
all 25279
imp 24449 24365
all 25281
all 25282
spec 272 101 542
spec 25283 20 25284
spec 25280 8 25285
spec 25278 0 25286
mp 235 25287 542
mp 268 25277 25288
intro 25289
mp 25276 542 25290
intro 25291
gen 25292
mp 237 542 25293
intro 25294
dne 25295
mp 25265 542 25296
intro 25297
gen 25298
mp 240 25264 25299
intro 25300
dne 25301
mp 285 542 25302
intro 25303
imp 171 6805
* 8 1
+ 25306 0
= 25307 20
imp 25308 83
imp 291 25309
imp 25310 83
imp 25311 83
all 25312
imp 25313 83
imp 200 25314
imp 25315 83
imp 25305 25316
imp 25317 83
spec 283 1 542
intro 6811
mp 25305 542 25320
imp 200 24123
spec 169 1 542
spec 25322 0 25323
mp 200 25324 542
subst 452 0 1 542 24195
mp 6770 25325 25326
intro 25327
dne 25328
intro 25329
mp 25315 25321 25330
intro 25331
mp 25318 25319 25332
intro 25333
mp 285 542 25334
intro 25335
mp 172 25304 25336
intro 25337
dne 25338
gen 25339
gen 25340
mp 287 25243 25341
intro 25342
spec 25322 20 25323
= 196 148
imp 25345 83
all 25346
imp 25347 83
imp 166 200
imp 25348 25349
spec 18095 173 18096
spec 25350 20 25351
spec 24641 0 24642
mp 91 25353 25258
mp 206 25352 25354
mp 230 542 542
intro 25356
intro 25357
mp 234 542 25358
intro 25359
dne 25360
mp 230 25355 25361
mp 251 25344 25362
subst 352 20 1 542 13016
mp 24170 25363 25364
intro 25365
dne 25366
intro 25367
mp 247 542 25368
spec 262 0 542
mp 235 25370 542
intro 25371
intro 25372
mp 265 25369 25373
intro 25374
intro 25375
gen 25376
gen 25377
gen 25378
gen 25379
mp 273 25343 25380
intro 25381
spec 201 0 542
mp 200 25383 542
imp 24267 83
all 25385
imp 25386 83
imp 24280 83
all 25388
imp 25389 83
refl 8
law 25391
subst 380 8 173 542 25392
= 10 148
imp 25394 83
all 25395
imp 25396 83
+ 24701 8
= 25398 116
imp 25399 83
all 25400
imp 25401 83
imp 25402 83
imp 25397 25403
imp 25404 83
imp 25405 83
all 25406
spec 225 0 542
spec 224 20 25408
= 10 295
imp 25410 83
all 25411
imp 25412 83
+ 24712 0
= 25414 297
imp 25415 83
imp 25413 25416
imp 25417 83
imp 25418 83
all 25419
imp 25420 83
imp 25421 83
all 25422
imp 25423 83
= 10 298
imp 25425 83
all 25426
imp 25427 83
+ 303 0
= 25429 473
imp 25430 83
imp 25428 25431
imp 25432 83
imp 25433 83
all 25434
imp 25435 83
imp 25436 83
all 25437
imp 25438 83
spec 25437 0 542
= 149 208
imp 25441 83
all 25442
imp 25443 83
imp 25444 25400
imp 25445 83
spec 25419 8 542
mp 25444 542 542
mp 25399 25448 542
intro 25449
mp 25446 25447 25450
intro 25451
mp 25421 25440 25452
intro 25453
mp 25439 542 25454
intro 25455
gen 25456
mp 25401 542 25457
intro 25458
dne 25459
intro 25460
mp 25402 542 542
intro 25462
intro 25463
mp 25404 542 25464
intro 25465
dne 25466
mp 25402 25461 25467
intro 25468
mp 25397 542 542
intro 25470
intro 25471
mp 25404 542 25472
intro 25473
dne 25474
mp 25397 25469 25475
intro 25476
mp 25405 25477 542
mp 25424 542 25478
intro 25479
gen 25480
mp 25407 25409 25481
intro 25482
dne 25483
subst 25390 173 8 25393 25484
mp 25387 542 25485
intro 25486
gen 25487
mp 176 25384 25488
intro 25489
dne 25490
intro 25491
gen 25492
gen 25493
mp 244 25382 25494
intro 25495
= 214 148
imp 25497 83
all 25498
imp 25499 83
imp 25500 83
imp 212 25501
imp 25502 83
imp 25503 83
all 25504
imp 25505 83
imp 224 25506
all 25507
= 25398 1
imp 25509 83
all 25510
imp 25511 83
imp 25512 83
imp 25397 25513
imp 25514 83
imp 25515 83
all 25516
imp 25517 83
ind 224
+ 58 1
= 25520 1
imp 25521 83
all 25522
imp 25523 83
imp 25524 83
imp 206 25525
imp 25526 83
spec 25516 1 542
spec 206 0 542
mp 206 542 25529
* 173 1
+ 25531 1
= 25532 1
spec 25522 1 542
* 9 1
+ 25535 1
= 25536 0
mul0 173
law 25538
add0 25531
law 25540
subst 25537 25531 1 25539 25541
mp 25533 25534 25542
intro 25543
mp 25524 25530 25544
intro 25545
mp 25527 25528 25546
intro 25547
mp 25518 25519 25548
+ 306 8
= 25550 208
imp 25551 83
all 25552
imp 25553 83
imp 25554 83
imp 25413 25555
imp 25556 83
imp 25557 83
all 25558
imp 25559 83
mp 218 542 542
intro 25561
intro 25562
mp 220 542 25563
intro 25564
dne 25565
* 298 0
+ 25567 8
= 25568 295
imp 25569 83
all 25570
imp 25571 83
imp 25572 83
imp 25428 25573
imp 25574 83
imp 25575 83
all 25576
imp 25577 83
= 9 208
imp 25579 83
s 148
+ 25581 0
= 25582 295
imp 25583 83
all 25584
imp 25585 83
+ 306 148
= 25587 208
imp 25588 83
all 25589
imp 25590 83
imp 25591 83
imp 25586 25592
imp 25593 83
spec 25576 9 542
= 149 295
imp 25596 83
all 25597
imp 25598 83
= 148 0
imp 25600 83
s 208
+ 25602 0
= 25603 8
imp 25604 83
all 25605
imp 25606 83
imp 25601 25607
imp 24835 25608
spec 190 9 542
spec 25609 208 25610
mp 25599 25611 542
mp 25580 25612 542
mp 25586 542 25613
+ 213 9
= 25615 148
spec 25589 0 542
+ 303 148
= 25618 0
s 214
+ 303 20
s 25621
= 25622 173
refl 25620
law 25624
subst 25623 214 20 542 25625
addS 213 8
law 25627
subst 25619 25620 148 25626 25628
mp 25616 25617 25629
intro 25630
mp 25591 25614 25631
intro 25632
mp 25594 25595 25633
intro 25634
mp 25578 542 25635
intro 25636
+ 306 1
= 25638 208
imp 25639 83
all 25640
imp 25641 83
imp 25642 83
imp 24636 25643
imp 25644 83
spec 25576 1 542
spec 206 101 542
mp 24636 542 25647
* 208 173
+ 25649 1
= 25650 148
spec 25640 173 542
+ 25121 1
= 25653 0
+ 213 208
= 24965 0
+ 64 0
+ 64 148
= 25657 25658
= 0 295
= 0 148
refl 9
law 25662
subst 25661 9 208 542 25663
refl 208
law 25665
subst 25660 208 9 25664 25666
+ 58 9
refl 25668
law 25669
subst 25659 9 208 25667 25670
subst 25656 25615 148 25629 25671
mulS 208 0
law 25673
add0 25649
law 25675
subst 25654 25649 25655 25674 25676
subst 25654 25655 148 25672 25677
mp 25651 25652 25678
intro 25679
mp 25642 25648 25680
intro 25681
mp 25645 25646 25682
intro 25683
mp 25578 542 25684
intro 25685
mp 25580 25637 25686
intro 25687
dne 25688
mp 25578 542 25689
intro 25690
gen 25691
mp 217 25566 25692
intro 25693
dne 25694
intro 25695
mp 212 542 542
intro 25697
intro 25698
mp 220 542 25699
intro 25700
dne 25701
mp 212 25696 25702
mp 25560 542 25703
intro 25704
gen 25705
mp 223 542 25706
intro 25707
dne 25708
intro 25709
gen 25710
mp 25508 25549 25711
gen 25712
mp 226 25496 25713
intro 25714
gen 25354
mp 207 25715 25716
intro 25717
spec 178 0 542
mp 172 25719 25328
intro 25720
gen 25721
mp 202 25718 25722
intro 25723
= 149 20
imp 25725 83
all 25726
imp 25727 83
spec 161 8 542
= 318 20
imp 25730 83
all 25731
imp 25732 83
imp 97 24835
imp 25733 25734
= 296 20
imp 25736 83
all 25737
imp 25738 83
imp 97 8636
imp 25739 25740
all 25741
spec 114 9 542
spec 25742 0 25743
spec 25735 8 25744
imp 341 24835
imp 110 25746
spec 190 8 542
spec 25747 0 25748
mp 97 25749 542
mp 167 25750 542
mp 166 25745 25751
mp 184 25752 542
mp 25728 25729 25753
intro 25754
dne 25755
intro 25756
intro 25757
gen 25758
gen 25759
mp 195 25724 25760
intro 25761
mp 172 25719 542
= 296 101
imp 25764 83
all 25765
imp 25766 83
spec 25765 0 542
+ 295 8
= 25769 0
= 0 122
refl 124
law 25772
subst 25771 124 20 542 25773
subst 352 20 124 25774 13016
= 25769 117
+ 54 23358
+ 101 173
+ 116 9
= 0 25779
= 25779 0
+ 101 196
+ 54 8
+ 116 25783
= 25784 0
+ 54 102
+ 116 8
+ 54 25787
= 25788 196
= 117 23804
spec 18 101 542
spec 25790 0 25791
refl 25786
law 25793
subst 25789 102 23358 25792 25794
+ 116 196
+ 54 117
= 25796 25797
+ 297 11
+ 8 3989
= 25799 25800
all 25801
spec 37 101 542
spec 25802 54 25803
spec 25798 0 25804
subst 25785 25786 25777 25795 25805
= 25779 117
refl 25778
law 25808
subst 25807 173 196 23874 25809
subst 25781 25782 25777 25806 25810
subst 25780 25778 25777 25811 25809
+ 1774 0
+ 3468 8
= 25814 0
+ 3468 0
= 25816 25797
+ 25783 0
+ 54 11
= 25818 25819
all 25820
spec 26 54 542
spec 25821 101 25822
spec 25817 0 25823
subst 25815 25786 25777 25795 25824
= 25769 16
spec 25790 54 25791
s 4507
s 3984
= 25829 173
refl 25828
law 25831
subst 25830 4507 101 4509 25832
addS 101 1
law 25834
subst 20722 25828 208 25833 25835
subst 20721 20712 208 25836 21015
subst 1350 20712 1774 25827 25837
refl 318
law 25839
subst 25826 208 1774 25838 25840
subst 25770 25813 25777 25825 25841
subst 25770 25777 25778 25812 25842
subst 25776 173 8 25393 25843
subst 25770 124 20 25775 25844
mp 25730 25768 25845
intro 25846
mp 25767 542 25847
intro 25848
gen 25849
mp 176 25763 25850
intro 25851
dne 25852
mp 25733 542 25853
intro 25854
= 101 102
= 0 4507
refl 10758
law 25858
subst 25857 10758 20 10760 25859
subst 25856 1 0 25326 25860
subst 10736 28 8 542 25861
mp 40 542 25862
intro 25863
dne 25864
mp 25733 542 25865
intro 25866
mp 172 25855 25867
intro 25868
dne 25869
mp 25733 542 25870
intro 25871
gen 25872
mp 96 542 25873
intro 25874
dne 25875
intro 25876
intro 25877
gen 25878
gen 25879
mp 191 25762 25880
intro 25881
= 11 148
imp 25883 83
all 25884
imp 25885 83
imp 493 25886
all 25887
imp 186 25888
all 25889
imp 91 83
imp 25891 537
all 25892
ind 186
mp 91 542 25258
intro 25895
dne 25896
intro 25897
gen 25898
mp 25893 25894 25899
= 28 208
imp 25901 83
all 25902
imp 25903 83
= 11 295
imp 25905 83
all 25906
imp 25907 83
spec 155 0 542
spec 154 20 25909
spec 24229 0 542
imp 14722 24660
spec 155 20 542
spec 25912 0 25913
mp 110 25914 542
subst 8636 173 8 25393 25915
mp 25733 542 25916
intro 25917
mp 25225 25911 25918
mp 397 25910 25919
subst 25908 173 8 25393 25920
mp 25904 542 25921
intro 25922
gen 25923
mp 176 25763 25924
intro 25925
dne 25926
mp 25886 542 25927
intro 25928
= 11 208
imp 25930 83
all 25931
imp 25932 83
spec 91 9 542
subst 25933 1 0 25326 25934
mp 25886 542 25935
intro 25936
mp 172 25929 25937
intro 25938
dne 25939
intro 25940
gen 25941
intro 25942
gen 25943
mp 25890 25900 25944
mp 187 25882 25945
intro 25946
= 173 1
imp 25948 83
= 9 173
imp 25950 83
all 25951
imp 25952 83
imp 25949 25953
imp 178 25954
all 25955
imp 6805 83
= 1 173
imp 25958 83
all 25959
imp 25960 83
imp 25957 25961
ind 178
mp 6805 542 6811
intro 25964
dne 25965
intro 25966
mp 25962 25963 25967
= 173 173
spec 25951 0 542
refl 173
law 25971
mp 25969 25970 25972
intro 25973
intro 25974
intro 25975
gen 25976
mp 25956 25968 25977
mp 179 25947 25978
intro 25979
mp 166 25745 542
spec 99 0 542
spec 98 8 25982
subst 380 8 0 542 25392
mp 452 25983 25984
mp 184 25981 25985
mp 25728 25729 25986
intro 25987
intro 25988
gen 25989
gen 25990
mp 170 25980 25991
intro 25992
nz 0
law 25994
+ 8 173
= 25996 23860
+ 0 9
= 25998 2
= 9 1
imp 25999 26000
+ 0 148
= 26002 16
= 148 8
imp 26003 26004
all 26005
spec 49 173 542
spec 26006 1 26007
spec 26001 8 26008
+ 20 9
= 26010 0
+ 148 8
= 26012 0
= 0 10758
add0 8
law 26015
refl 23860
law 26017
subst 26014 23860 8 26016 26018
subst 26013 8 23860 26019 542
+ 54 16
= 0 26012
+ 3865 8
= 26023 0
+ 54 21
= 26025 196
spec 24403 0 24404
refl 25819
law 26028
subst 26026 11 16 26027 26029
+ 3865 0
+ 54 28
= 26031 26032
spec 25821 8 25822
spec 26033 0 26034
subst 26024 25819 26021 26030 26035
= 26012 16
spec 24403 54 24404
+ 20 54
= 0 26039
= 26039 0
s 10758
= 26042 173
refl 23861
law 26044
subst 26043 23860 8 26016 26045
addS 8 1
law 26047
subst 26041 23861 9 26046 26048
refl 23856
law 26050
subst 26040 23856 9 26049 26051
subst 25600 23856 25783 26038 26052
refl 10
law 26054
subst 26037 9 25783 26053 26055
subst 26013 25818 26021 26036 26056
subst 26022 10 26021 26057 26055
+ 8 196
+ 20 25783
= 26060 0
+ 20 196
= 26062 26032
+ 101 11
+ 8 102
= 26064 26065
all 26066
spec 37 8 542
spec 26067 54 26068
spec 26063 0 26069
subst 26061 25819 26021 26030 26070
= 26010 28
refl 25996
law 26073
subst 26072 173 196 23874 26074
subst 26011 26059 26021 26071 26075
subst 26011 26021 10 26058 26076
subst 26011 10 23860 26020 26077
mp 25997 26009 26078
mp 25948 25995 26079
mp 83 542 26080
intro 26081
gen 26082
mp 159 542 26083
intro 26084
dne 26085
intro 26086
gen 26087
mp 162 25993 26088
intro 26089
spec 24683 0 542
+ 208 8
= 26092 173
= 0 124
refl 28
law 26095
subst 26094 28 8 542 26096
subst 380 8 28 26097 25392
= 26092 0
+ 54 45
s 28
s 124
= 0 26102
= 26102 0
+ 45 54
+ 8 101
+ 26106 54
= 26107 0
+ 0 3865
= 26059 25819
spec 37 0 542
spec 36 54 26111
spec 26110 20 26112
+ 0 26039
+ 8 20712
= 26115 11
= 102 23358
spec 18 20 542
spec 26117 54 26118
refl 26114
law 26120
subst 26116 26039 3865 26119 26121
+ 26106 0
= 26123 26065
spec 26 0 542
spec 25 20 26125
spec 26124 54 26126
subst 26108 26114 26109 26122 26127
subst 26108 26109 26100 26113 26128
s 45
= 0 26107
+ 45 1
s 26132
+ 26106 1
s 26134
= 26135 173
add0 45
law 26137
refl 26133
law 26139
subst 26136 26132 45 26138 26140
addS 45 1
law 26142
subst 26108 26133 26130 26141 26143
refl 26105
law 26145
subst 26131 26105 26130 26144 26146
= 26102 173
spec 26117 0 26118
refl 26101
law 26150
subst 26148 28 45 26149 26151
subst 26104 26130 26105 26147 26152
subst 26104 26105 26100 26129 26153
subst 26103 26101 26100 26154 26151
+ 1774 8
= 26156 0
+ 54 124
= 26158 196
refl 26032
law 26160
subst 26159 28 45 26149 26161
= 25813 25786
spec 25821 20 25822
spec 26163 0 26164
subst 26157 26032 26100 26162 26165
= 26092 16
= 0 20712
= 20712 0
= 25828 173
refl 26042
law 26171
subst 26170 10758 20 10760 26172
addS 20 1
law 26174
subst 26169 26042 148 26173 26175
refl 26039
law 26177
subst 26168 26039 148 26176 26178
subst 9043 26039 3865 26119 26179
refl 149
law 26181
subst 26167 148 3865 26180 26182
subst 26099 26031 26100 26166 26183
subst 26099 26100 26101 26155 26184
subst 26093 28 8 26098 26185
mp 150 26091 26186
intro 26187
mp 24685 542 26188
intro 26189
gen 26190
mp 96 542 26191
intro 26192
dne 26193
intro 26194
gen 26195
gen 26196
mp 156 26090 26197
intro 26198
* 297 101
+ 26200 0
= 26201 135
imp 26202 83
all 26203
imp 26204 83
* 473 116
+ 26206 0
= 26207 26200
imp 26208 83
all 26209
imp 26210 83
* 8 101
+ 26212 23927
+ 26200 26213
= 26214 135
spec 26209 26213 542
* 20 116
+ 26217 64
+ 26206 26218
= 26219 24394
+ 297 8
= 0 9934
refl 26221
law 26223
subst 26222 26221 116 542 26224
subst 23328 116 26221 26225 23485
* 9934 8
+ 26217 26227
+ 26206 26228
* 9934 0
= 26229 26230
= 0 25787
refl 102
law 26233
subst 26232 102 20 542 26234
subst 352 20 102 26235 13016
= 26229 0
* 101 297
+ 26212 26238
+ 23658 26239
+ 64 26240
* 26221 102
* 9934 25787
= 0 26243
= 26243 0
+ 8 297
* 26246 23358
+ 20 473
+ 8 116
* 26248 26249
= 26250 0
+ 64 26212
+ 23658 26238
+ 26252 26253
* 8 20
+ 26255 26217
* 116 473
+ 23666 26257
+ 26256 26258
= 26259 0
+ 26212 26253
+ 64 26261
+ 26217 26258
+ 26255 26263
+ 26255 0
= 26264 26265
+ 26217 23700
+ 26217 0
+ 23666 26268
= 26267 26269
+ 26238 11
+ 26238 0
+ 8 26272
= 26271 26273
all 26274
spec 37 26212 542
spec 26275 23658 26276
spec 26270 26238 26277
refl 26262
law 26279
subst 26266 26261 26240 26278 26280
+ 26256 0
+ 26255 26268
= 26282 26283
* 20 101
+ 26285 8
+ 26286 0
+ 26285 11
= 26287 26288
all 26289
spec 26 64 542
spec 26290 26212 26291
spec 26284 26253 26292
subst 26260 26262 26241 26281 26293
* 8 23358
* 297 23358
+ 26295 26296
* 20 26249
* 473 26249
+ 26298 26299
= 26300 0
+ 26252 26296
+ 26256 26299
= 26303 26282
= 26299 0
+ 480 26200
+ 23636 26206
= 26307 0
+ 23658 26200
+ 23666 26206
= 26310 23700
spec 23712 101 23713
refl 26309
law 26313
subst 26311 26200 26238 26312 26314
+ 0 26206
= 26307 26316
refl 26306
law 26318
subst 26317 480 23658 23714 26319
subst 26308 26309 26253 26315 26320
* 473 11
+ 23636 478
= 26322 26323
* 616 11
+ 23634 23702
= 26325 26326
all 26327
spec 74 297 542
spec 26328 0 26329
spec 26324 101 26330
subst 26305 26306 26253 26321 26331
refl 26302
law 26333
subst 26304 26296 26253 26332 26334
+ 0 26299
= 26300 26336
= 26298 0
+ 59 26212
+ 69 26217
+ 0 26217
= 26340 26341
= 70 24389
spec 66 8 542
spec 26343 0 26344
refl 26339
law 26346
subst 26342 59 64 26345 26347
* 101 11
+ 137 354
= 26349 26350
all 26351
spec 74 8 542
spec 26352 0 26353
spec 72 101 26354
subst 26338 26339 26252 26348 26355
refl 26297
law 26357
subst 26337 26295 26252 26356 26358
subst 26301 26302 26254 26335 26359
* 26248 0
+ 70 478
= 26361 26362
* 124 0
+ 354 59
= 26364 26365
all 26366
spec 80 8 542
spec 26367 297 26368
spec 26363 23358 26369
subst 26251 26297 26254 26360 26370
subst 26251 26254 26241 26294 26371
* 26246 102
* 26248 25787
= 26374 26361
refl 26373
law 26376
subst 26375 102 23358 25792 26377
* 0 25787
= 26243 26379
+ 0 473
= 3386 26381
spec 18 297 542
spec 26382 8 26383
refl 26242
law 26385
subst 26380 26221 26246 26384 26386
subst 26245 26373 26247 26378 26387
subst 26245 26247 26241 26372 26388
subst 26244 26242 26241 26389 26386
+ 23658 26212
+ 64 26391
+ 26238 26392
+ 23666 26217
+ 26255 26394
+ 26257 26395
= 26396 0
+ 26238 26391
+ 64 26398
+ 26257 26394
+ 26255 26400
= 26401 26265
= 26400 0
+ 26238 26212
+ 23658 26404
+ 26257 26217
+ 23666 26406
= 26407 23700
+ 26257 0
+ 0 26257
= 26409 26410
spec 18 26238 542
spec 26411 26212 26412
refl 26405
law 26414
subst 26408 26404 26239 26413 26415
+ 26257 23700
+ 23666 26409
= 26417 26418
* 297 616
+ 26420 11
+ 26420 0
+ 8 26422
= 26421 26423
all 26424
spec 37 26238 542
spec 26425 23658 26426
spec 26419 26212 26427
subst 26403 26405 26240 26416 26428
refl 26399
law 26430
subst 26402 26398 26240 26429 26431
+ 26257 26265
+ 26255 26409
= 26433 26434
spec 26425 64 26426
spec 26435 26391 26436
subst 26397 26399 26241 26432 26437
* 26221 0
+ 26212 26439
+ 26238 26440
+ 26257 26228
= 26442 26409
= 26228 0
+ 64 23658
+ 26212 26445
+ 26255 23666
+ 26217 26447
= 26448 0
+ 26212 23658
+ 64 26450
+ 26217 23666
+ 26255 26452
= 26453 26265
= 26268 26341
spec 18 26212 542
spec 26455 23658 26456
refl 26451
law 26458
subst 26454 26450 26391 26457 26459
+ 26217 26265
= 26461 26283
spec 26275 64 26276
spec 26462 23658 26463
subst 26449 26451 26392 26460 26464
= 26228 26268
= 26227 0
* 26246 0
* 26248 8
= 26469 0
+ 59 480
+ 69 23636
= 26472 0
+ 64 480
+ 26255 23636
= 26475 26265
refl 26474
law 26477
subst 26476 480 23658 23714 26478
+ 0 23636
= 26472 26480
refl 26471
law 26482
subst 26481 59 64 26345 26483
subst 26473 26474 26445 26479 26484
spec 26363 0 26369
subst 26470 26471 26445 26485 26486
= 26227 64
refl 26439
law 26489
subst 26488 26221 26246 26384 26490
subst 26467 26468 26445 26487 26491
refl 26440
law 26493
subst 26466 26439 26445 26492 26494
subst 26444 26446 26392 26465 26495
refl 26441
law 26497
subst 26443 26440 26392 26496 26498
+ 0 26228
= 26229 26500
+ 26200 26440
refl 26502
law 26503
subst 26501 26200 26238 26312 26504
subst 26237 26441 26393 26499 26505
subst 26237 26393 26241 26438 26506
subst 26237 26241 26242 26390 26507
subst 26231 102 20 26236 26508
subst 26220 26221 116 26226 26509
mp 26215 26216 26510
intro 26511
mp 26211 542 26512
intro 26513
gen 26514
mp 105 542 26515
intro 26516
dne 26517
mp 26205 542 26518
intro 26519
gen 26520
mp 120 542 26521
intro 26522
dne 26523
intro 26524
intro 26525
gen 26526
gen 26527
gen 26528
gen 26529
mp 147 26199 26530
intro 26531
+ 297 101
+ 26533 0
= 26534 122
imp 26535 83
all 26536
imp 26537 83
+ 473 116
+ 26539 0
= 26540 26533
imp 26541 83
all 26542
imp 26543 83
+ 26533 11
= 26545 122
spec 26542 11 542
+ 26539 21
= 26548 23358
= 26548 12966
= 26548 0
+ 101 297
+ 8 26552
+ 0 26553
+ 26221 102
+ 9934 25787
= 0 26556
= 26556 0
+ 26246 23358
+ 26248 26249
= 26560 0
+ 0 26552
+ 8 26562
spec 26067 0 26068
spec 35 26552 26564
+ 297 23358
+ 8 26566
+ 473 26249
+ 20 26568
= 26569 28
= 26568 0
+ 0 26533
+ 8 26539
= 26573 11
spec 26382 101 26383
refl 26572
law 26576
subst 26574 26533 26552 26575 26577
+ 616 11
+ 8 3273
= 26579 26580
all 26581
spec 37 297 542
spec 26582 0 26583
spec 23780 101 26584
subst 26571 26572 26562 26578 26585
refl 26567
law 26587
subst 26570 26566 26562 26586 26588
+ 26248 0
+ 20 3386
= 26590 26591
+ 124 0
= 26593 26064
all 26594
spec 26 8 542
spec 26595 297 26596
spec 26592 23358 26597
subst 26561 26567 26563 26589 26598
subst 26561 26563 26554 26565 26599
+ 26246 102
+ 26248 25787
= 26602 26590
refl 26601
law 26604
subst 26603 102 23358 25792 26605
+ 0 25787
= 26556 26607
refl 26555
law 26609
subst 26608 26221 26246 26384 26610
subst 26558 26601 26559 26606 26611
subst 26558 26559 26554 26600 26612
subst 26557 26555 26554 26613 26610
+ 26552 16
+ 116 473
+ 26616 23879
= 26617 0
+ 0 26246
+ 101 26619
+ 8 26248
+ 116 26621
= 26622 0
+ 101 26246
+ 0 26624
+ 116 26248
+ 8 26626
= 26627 11
+ 116 28
+ 20 117
= 26629 26630
spec 25802 8 25803
spec 26631 297 26632
refl 26625
law 26634
subst 26628 26624 26553 26633 26635
+ 116 11
+ 8 117
= 26637 26638
spec 25802 0 25803
spec 26639 26246 26640
subst 26623 26625 26554 26636 26641
+ 297 16
+ 101 26643
+ 473 23879
+ 116 26645
= 26646 117
= 26645 0
+ 0 26221
+ 8 9934
= 26650 11
refl 26649
law 26652
subst 26651 26221 26246 26384 26653
spec 23780 8 26584
subst 26648 26649 26619 26654 26655
refl 26644
law 26657
subst 26647 26643 26619 26656 26658
+ 26616 0
+ 116 3386
= 26660 26661
+ 26221 0
= 26663 25799
all 26664
spec 26 101 542
spec 26665 297 26666
spec 26662 16 26667
subst 26618 26644 26620 26659 26668
subst 26618 26620 26554 26642 26669
+ 26552 11
+ 26616 21
= 26672 26660
refl 26671
law 26674
subst 26673 11 16 26027 26675
+ 0 21
= 26548 26677
refl 26545
law 26679
subst 26678 26533 26552 26575 26680
subst 26551 26671 26615 26676 26681
subst 26551 26615 26554 26670 26682
subst 26551 26554 26555 26614 26683
subst 26550 102 20 26236 26684
subst 26549 26221 116 26226 26685
mp 26546 26547 26686
intro 26687
mp 26544 542 26688
intro 26689
gen 26690
mp 105 542 26691
intro 26692
dne 26693
mp 26538 542 26694
intro 26695
gen 26696
mp 120 542 26697
intro 26698
dne 26699
intro 26700
intro 26701
gen 26702
gen 26703
gen 26704
gen 26705
mp 134 26532 26706
intro 26707
= 117 20
imp 26709 83
all 26710
imp 26711 83
= 26637 20
spec 24678 11 542
+ 297 21
= 26715 0
= 26715 16
= 0 13107
refl 25787
law 26719
subst 26718 25787 101 542 26720
subst 14776 101 25787 26721 14778
+ 0 26249
+ 25787 0
+ 13107 8
= 0 26725
= 26725 0
+ 26249 0
+ 20 297
+ 26729 8
= 26730 0
+ 8 23804
spec 35 116 26564
+ 20 26221
= 26734 28
spec 23222 0 23223
refl 26638
law 26737
subst 26735 117 23804 26736 26738
+ 26729 0
+ 20 3989
= 26740 26741
spec 26595 116 26596
spec 26742 0 26743
subst 26731 26638 26732 26739 26744
subst 26731 26732 26723 26733 26745
= 26725 16
spec 23222 8 23223
refl 26724
law 26749
subst 26747 25787 26249 26748 26750
subst 26727 26728 26723 26746 26751
subst 26726 26724 26723 26752 26750
+ 116 16
+ 297 23879
= 26755 0
+ 8 13107
= 26757 11
refl 26607
law 26759
subst 26758 25787 26249 26748 26760
spec 23781 0 23782
spec 25801 8 26762
subst 26756 26607 26723 26761 26763
= 26715 3989
refl 26637
law 26766
subst 26765 11 16 26027 26767
subst 26716 26754 26723 26764 26768
subst 26716 26723 26724 26753 26769
subst 26717 25787 101 26722 26770
subst 26716 102 20 26236 26771
mp 26713 26714 26772
intro 26773
mp 24680 542 26774
intro 26775
gen 26776
mp 105 542 26777
intro 26778
dne 26779
mp 26712 542 26780
intro 26781
gen 26782
mp 105 542 26783
intro 26784
dne 26785
intro 26786
intro 26787
gen 26788
gen 26789
gen 26790
mp 115 26708 26791
intro 26792
= 23860 0
spec 95 1 542
= 10758 0
subst 26796 8 0 542 26016
mp 26794 26795 26797
intro 26798
intro 26799
gen 26800
gen 26801
mp 100 26793 26802
intro 26803
spec 89 0 542
mp 6 26805 23839
intro 26806
gen 26807
mp 92 26804 26808
intro 26809
spec 84 1 542
mp 3 26811 23864
intro 26812
gen 26813
mp 87 26810 26814
intro 26815
* 456 8
= 26817 0
* 0 21
* 8 456
= 26820 0
+ 24389 64
+ 26212 26255
= 26823 0
+ 70 64
+ 137 26255
= 26826 23647
spec 66 0 542
spec 65 8 26828
refl 26825
law 26830
subst 26827 64 59 26829 26831
+ 0 26255
= 26823 26833
spec 65 20 26828
refl 26822
law 26836
subst 26834 24389 70 26835 26837
subst 26824 26825 77 26832 26838
* 8 102
+ 26212 59
= 26840 26841
spec 74 0 542
spec 73 20 26843
spec 26842 8 26844
subst 26821 26822 77 26839 26845
* 456 0
* 0 456
= 26847 26848
spec 66 21 542
spec 26849 0 26850
subst 26818 26819 77 26846 26851
gen 26852
gen 26853
gen 26854
mp 81 26816 26855
intro 26856
* 20 25996
* 20 173
+ 69 26859
= 26858 26860
imp 72 26861
all 26862
* 8 2
+ 59 25306
= 26864 26865
ind 72
* 20 23860
= 26868 0
= 69 0
+ 59 1
+ 69 1
= 26872 231
* 20 1
= 0 26874
mul0 8
law 26876
refl 25306
law 26878
subst 26875 25306 1 26877 26879
refl 26871
law 26881
subst 26873 1 25306 26880 26882
= 0 26872
add0 59
law 26885
subst 26884 26871 59 26886 26882
subst 26870 26871 26865 26883 26887
= 26868 70
refl 26864
law 26890
subst 26889 2 0 23864 26891
subst 26869 59 26865 26888 26892
mp 26866 26867 26893
* 101 26010
= 26895 0
* 20 12
s 21
* 101 26898
= 26899 0
+ 68 20
* 101 21
+ 26902 101
= 26903 0
+ 71 20
+ 256 137
+ 26906 101
= 26907 0
+ 70 20
+ 69 26909
+ 137 101
+ 256 26911
= 26912 257
* 101 9
= 0 26914
mulS 20 0
law 26916
refl 26859
law 26918
subst 26915 26859 26909 26917 26919
refl 26910
law 26921
subst 26913 26909 26859 26920 26922
+ 26906 0
+ 256 23647
= 26924 26925
+ 24520 0
+ 323 11
= 26927 26928
all 26929
spec 26 69 542
spec 26930 70 26931
spec 26926 20 26932
subst 26908 26910 26860 26923 26933
= 26903 23358
refl 26901
law 26936
subst 26935 68 71 542 26937
subst 26904 26905 26860 26934 26938
mulS 20 11
law 26940
subst 26900 26901 26860 26939 26941
= 26895 354
addS 8 0
law 26944
refl 26858
law 26946
subst 26943 25996 12 26945 26947
subst 26896 26897 26860 26942 26948
intro 26949
gen 26950
mp 26863 26894 26951
gen 26952
gen 26953
mp 75 26857 26954
intro 26955
* 8 173
* 173 8
= 26957 26958
imp 65 26959
all 26960
= 23219 51
ind 65
= 25306 0
= 0 770
refl 51
law 26966
subst 26965 51 1 2807 26967
mul0 0
law 26969
subst 26964 1 51 26968 26970
mp 26962 26963 26971
* 20 9
= 26973 0
+ 59 8
+ 69 20
= 26976 0
+ 64 8
* 9 20
= 0 26979
spec 62 0 542
spec 61 8 26981
refl 26958
law 26983
subst 26980 26958 26978 26982 26984
= 26976 45
refl 26975
law 26987
subst 26986 59 64 542 26988
subst 26977 26978 26958 26985 26989
mulS 8 0
law 26991
subst 26974 26975 26958 26990 26992
intro 26993
gen 26994
mp 26961 26972 26995
gen 26996
mp 67 26956 26997
intro 26998
* 9 173
+ 26957 173
= 27000 27001
imp 61 27002
all 27003
+ 23219 1
= 25531 27005
ind 61
= 25535 0
+ 25306 1
= 0 27009
add0 23219
law 27011
refl 27005
law 27013
subst 27010 27005 23219 27012 27014
= 0 25306
refl 23219
law 27017
subst 27016 23219 1 26970 27018
subst 6770 23219 27005 27015 27019
subst 27008 1 27005 27020 25539
mp 27006 27007 27021
* 148 9
= 27023 0
+ 24698 148
= 27025 0
+ 60 9
+ 69 8
+ 27028 148
= 27029 0
+ 60 8
s 27031
+ 27028 20
s 27033
= 27034 0
+ 26975 0
s 27036
+ 26976 8
s 27038
= 27039 0
+ 26975 173
+ 26976 9
= 27042 25998
= 0 26973
refl 26957
law 27045
subst 27044 26957 26975 26992 27046
refl 27041
law 27048
subst 27043 26975 26957 27047 27049
= 0 27042
addS 26975 0
law 27052
subst 27051 27041 27037 27053 27049
subst 27040 27041 27001 27050 27054
= 27034 173
+ 27028 0
+ 231 8
= 27057 27058
+ 24470 0
+ 257 8
= 27060 27061
all 27062
spec 32 59 542
spec 27063 0 27064
spec 27059 8 27065
refl 27032
law 27067
subst 27056 27031 27036 27066 27068
subst 27035 27037 27001 27055 27069
addS 60 8
law 27071
subst 27030 27032 27001 27070 27072
= 27025 26002
subst 27074 58 60 542 25670
subst 27026 27027 27001 27073 27075
mulS 9 0
law 27077
subst 27024 25668 27001 27076 27078
intro 27079
gen 27080
mp 27004 27022 27081
gen 27082
mp 63 26999 27083
intro 27084
* 54 173
= 27086 173
imp 56 27087
all 27088
* 54 1
= 27090 1
ind 56
mul0 54
law 27093
mp 27091 27092 27094
* 54 9
= 27096 0
* 54 8
+ 27098 54
= 27099 0
s 2205
+ 27098 1
s 27102
= 27103 0
s 55
s 27098
= 27106 173
refl 27105
law 27108
subst 27107 55 0 542 27109
= 27103 173
add0 55
law 27112
refl 27101
law 27114
subst 27111 2205 55 27113 27115
subst 27104 27105 173 27110 27116
addS 55 1
law 27118
subst 27100 27101 173 27117 27119
mulS 54 0
law 27121
subst 27097 1758 173 27120 27122
intro 27123
gen 27124
mp 27089 27095 27125
mp 57 27085 27126
intro 27127
* 1 173
= 27129 1
imp 52 27130
all 27131
* 1 1
= 27133 1
ind 52
mul0 1
law 27136
mp 27134 27135 27137
* 1 9
= 27139 0
+ 770 1
= 27141 0
add0 51
law 27143
subst 27142 51 1 542 27144
mulS 1 0
law 27146
subst 27140 2642 1 27145 27147
intro 27148
gen 27149
mp 27132 27138 27150
mp 53 27128 27151
intro 27152
= 102 28
imp 27154 23936
= 117 11
imp 27156 24019
all 27157
spec 43 20 542
spec 27158 8 27159
spec 27155 0 27160
= 124 0
= 26106 0
subst 27163 16 11 24234 542
subst 27162 45 11 27164 26149
mp 39 27161 27165
intro 27166
gen 27167
gen 27168
gen 27169
mp 50 27153 27170
intro 27171
+ 20 173
= 27173 25996
imp 27174 40
imp 41 27175
all 27176
= 23860 2
imp 27178 93
ind 41
subst 26796 2 0 23864 542
subst 340 23860 0 27181 26019
intro 27182
mp 27179 27180 27183
= 26101 12
inj 28 11
law 27186
+ 101 9
= 27188 0
subst 27189 25996 12 26945 542
= 0 27188
addS 20 0
law 27192
refl 27173
law 27194
subst 27191 27173 26101 27193 27195
subst 26104 27173 12 27190 27196
mp 27185 27187 27197
mp 39 542 27198
intro 27199
intro 27200
gen 27201
mp 27177 27184 27202
gen 27203
gen 27204
mp 44 27172 27205
intro 27206
+ 101 21
= 27208 0
+ 456 8
= 27210 0
+ 23879 0
+ 23880 0
+ 20 102
= 27213 27214
spec 26595 20 26596
spec 27215 0 27216
= 27210 16
spec 26117 8 26118
refl 22
law 27220
subst 27218 21 23879 27219 27221
subst 27211 27212 34 27217 27222
= 0 27210
+ 456 0
+ 101 28
= 27225 27226
= 26724 26637
all 27228
spec 26 20 542
spec 27229 8 27230
spec 27227 0 27231
subst 27224 22 23 27232 27221
subst 27209 22 34 27223 27233
gen 27234
gen 27235
gen 27236
mp 38 27207 27237
intro 27238
+ 20 16
+ 124 20
= 0 27241
spec 27229 0 27230
spec 26594 8 27243
refl 29
law 27245
subst 27242 29 27240 27244 27246
= 27208 102
refl 23
law 27249
subst 27248 11 16 26027 27250
subst 27209 27240 29 27247 27251
subst 27211 23 29 27252 27232
gen 27253
gen 27254
gen 27255
mp 33 27239 27256
intro 27257
+ 21 173
+ 20 25996
= 27259 27260
imp 24 27261
all 27262
+ 11 1
+ 8 2
= 27264 27265
ind 24
+ 21 1
= 27268 0
= 21 28
= 0 23860
refl 2
law 27272
subst 27271 2 0 23864 27273
refl 11
law 27275
subst 27270 0 2 27274 27276
add0 11
law 27278
subst 27269 11 27265 27277 27279
mp 27266 27267 27280
+ 456 9
= 27282 0
s 22
s 27210
= 27285 0
s 23
s 27208
= 27288 0
+ 20 12
+ 101 26898
= 27291 102
= 0 26010
subst 27293 25996 12 26945 26074
refl 27290
law 27295
subst 27292 12 25996 27294 27296
= 0 27291
addS 20 11
law 27299
subst 27298 27290 27287 27300 27296
subst 27289 27290 27260 27297 27301
= 27285 173
refl 27284
law 27304
subst 27303 22 23 542 27305
subst 27286 27287 27260 27302 27306
addS 21 0
law 27308
subst 27283 27284 27260 27307 27309
intro 27310
gen 27311
mp 27263 27281 27312
gen 27313
gen 27314
mp 27 27258 27315
intro 27316
+ 173 8
= 25996 27318
imp 17 27319
all 27320
= 2 5
ind 17
subst 26794 0 5 23909 23864
mp 27322 27323 27324
= 26898 0
s 16
+ 9 20
= 0 27328
spec 14 0 542
spec 13 8 27330
refl 27318
law 27332
subst 27329 27318 27327 27331 27333
= 26898 173
refl 12
law 27336
subst 27335 11 16 542 27337
subst 27326 27327 27318 27334 27338
subst 26011 12 27318 27339 26945
intro 27340
gen 27341
mp 27321 27325 27342
gen 27343
mp 19 27317 27344
intro 27345
+ 9 173
s 25996
= 27347 27348
imp 13 27349
all 27350
+ 173 1
= 27352 23859
ind 13
+ 9 1
= 27355 0
subst 25950 0 2 27274 25972
add0 173
law 27358
subst 27356 173 23859 27357 27359
mp 27353 27354 27360
+ 148 9
= 27362 0
s 10
s 26012
= 27365 0
s 12
s 26898
= 27368 173
refl 27367
law 27370
subst 27369 12 25996 27294 27371
= 27365 173
refl 27364
law 27374
subst 27373 10 12 542 27375
subst 27366 27367 27348 27372 27376
addS 9 0
law 27378
subst 27363 27364 27348 27377 27379
intro 27380
gen 27381
mp 27351 27361 27382
gen 27383
mp 15 27346 27384
intro 27385
+ 1 173
= 27387 173
imp 6 27388
all 27389
ind 6
mp 812 27391 3277
+ 1 9
= 27393 0
s 5
s 531
= 27396 173
refl 27395
law 27398
subst 27397 5 0 542 27399
addS 1 0
law 27401
subst 27394 27395 173 27400 27402
intro 27403
gen 27404
mp 27390 27392 27405
mp 7 27386 27406
intro 27407
gen 23864
mp 4 27408 27409"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = (Nat.succ 0))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n4) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n1) = n0))))) → ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n2 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n3) = n2))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = (Nat.succ 0))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n4) = (Nat.succ 0)))))) → (n3 = n4)))))))))) :=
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
