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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 2
= 15 4
imp 16 9
all 17
imp 18 9
= 15 0
imp 20 9
all 21
imp 22 9
imp 23 9
+ 13 5
s 25
= 3 26
imp 27 9
all 28
imp 29 9
imp 24 30
imp 19 31
imp 12 32
all 33
all 34
all 35"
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
+ 8 1
s 224
+ 225 0
= 226 20
imp 227 83
all 228
imp 229 83
imp 230 83
+ 20 1
s 232
+ 233 0
= 234 8
imp 235 83
all 236
imp 237 83
imp 238 83
= 10 233
imp 240 83
all 241
imp 242 83
imp 239 243
s 2
hyp
spec 176 245 246
spec 244 8 247
+ 8 20
s 249
+ 250 0
= 251 249
imp 252 83
all 253
imp 254 83
spec 143 16 246
+ 20 225
+ 257 0
= 258 249
imp 259 83
all 260
imp 261 83
= 251 257
imp 263 83
all 264
imp 265 83
+ 20 96
s 267
+ 268 0
+ 96 233
= 269 270
imp 271 83
all 272
imp 273 83
+ 270 0
= 275 8
imp 276 83
all 277
imp 278 83
= 269 8
imp 280 83
all 281
imp 282 83
imp 279 283
imp 274 284
+ 96 111
s 286
+ 287 0
= 288 20
imp 289 83
all 290
imp 291 83
= 288 8
imp 293 83
all 294
imp 295 83
imp 92 296
imp 292 297
all 298
+ 8 245
s 16
spec 109 301 246
spec 299 300 302
spec 285 16 303
+ 301 1
= 305 300
spec 264 1 246
+ 250 1
= 308 0
* 54 8
+ 195 54
+ 310 311
+ 55 312
= 0 257
= 257 0
+ 195 1
+ 310 316
+ 51 317
* 1 8
+ 319 311
+ 55 320
+ 318 321
+ 317 320
= 323 312
+ 1 54
= 325 54
* 54 20
* 1 96
+ 328 1
+ 327 329
+ 328 54
+ 195 331
+ 330 332
+ 327 331
= 333 334
+ 51 330
+ 55 332
+ 336 337
+ 55 334
= 338 339
imp 335 340
imp 326 341
* 54 96
* 1 111
+ 344 1
+ 343 345
+ 344 54
+ 328 347
+ 346 348
= 349 8
+ 51 346
+ 55 348
+ 351 352
+ 55 8
= 353 354
imp 350 355
imp 326 356
all 357
= 325 20
* 54 111
* 1 203
+ 361 1
+ 360 362
+ 361 54
+ 344 364
+ 363 365
= 366 8
+ 51 363
+ 55 365
+ 368 369
= 370 213
imp 367 371
imp 359 372
all 373
all 374
* 54 203
* 1 202
+ 377 1
+ 376 378
+ 379 96
= 380 8
+ 51 379
+ 55 96
+ 382 383
= 384 213
imp 381 385
imp 359 386
all 387
all 388
all 389
+ 51 111
+ 391 383
= 392 213
imp 207 393
imp 359 394
all 395
all 396
all 397
all 398
+ 1 203
= 400 20
+ 391 211
= 402 213
imp 207 403
imp 401 404
all 405
all 406
all 407
all 408
all 409
spec 222 1 246
spec 410 54 411
spec 399 317 412
spec 390 320 413
spec 375 54 414
spec 358 312 415
spec 342 0 416
spec 6 54 246
mp 326 417 418
+ 316 311
= 420 311
+ 54 1
= 422 54
+ 329 331
= 424 331
+ 55 329
+ 51 331
+ 426 427
+ 55 331
= 428 429
imp 425 430
imp 423 431
+ 345 347
= 433 8
+ 55 345
+ 51 347
+ 435 436
= 437 354
imp 434 438
imp 423 439
all 440
= 422 20
+ 362 364
= 443 8
+ 55 362
+ 51 364
+ 445 446
= 447 213
imp 444 448
imp 442 449
all 450
all 451
+ 378 96
= 453 8
+ 55 378
+ 51 96
+ 455 456
= 457 213
imp 454 458
imp 442 459
all 460
all 461
all 462
+ 55 111
+ 464 456
= 465 213
imp 207 466
imp 442 467
all 468
all 469
all 470
all 471
+ 54 203
= 473 20
+ 464 211
= 475 213
imp 207 476
imp 474 477
all 478
all 479
all 480
all 481
all 482
spec 222 54 246
spec 483 1 484
spec 472 316 485
spec 463 311 486
spec 452 54 487
spec 441 311 488
spec 432 8 489
spec 3 54 246
mp 423 490 491
+ 1 1
= 493 1
+ 51 1
+ 51 54
+ 495 496
= 497 496
imp 326 498
imp 494 499
= 325 8
+ 51 8
= 497 502
imp 501 503
imp 494 504
all 505
= 493 20
= 497 213
imp 501 508
imp 507 509
all 510
all 511
+ 1 96
= 513 8
+ 495 456
= 515 213
imp 514 516
imp 507 517
all 518
all 519
all 520
+ 391 456
= 522 213
imp 207 523
imp 507 524
all 525
all 526
all 527
all 528
spec 410 1 411
spec 529 1 530
spec 521 54 531
spec 512 1 532
spec 506 54 533
spec 500 20 534
spec 3 1 246
mp 494 535 536
mp 326 537 418
mp 421 492 538
mp 324 419 539
= 245 321
= 8 318
+ 319 330
= 20 543
= 225 0
+ 543 0
= 257 546
imp 545 547
imp 544 548
= 233 0
= 270 11
imp 550 551
imp 182 552
all 553
= 111 8
= 117 11
imp 183 556
imp 555 557
all 558
all 559
spec 190 8 246
spec 560 245 561
spec 554 318 562
spec 549 321 563
= 0 543
= 543 0
+ 1 8
spec 6 8 246
+ 1 317
+ 1 330
= 570 5
= 330 0
add0 8
law 573
+ 8 316
+ 20 329
= 576 28
= 329 0
add0 1
law 579
= 329 2
spec 52 20 246
refl 316
law 583
subst 581 195 1 582 584
subst 578 493 1 580 585
refl 575
law 587
subst 577 316 1 586 588
+ 0 329
= 330 590
spec 56 8 246
refl 317
law 593
subst 591 310 8 592 594
subst 572 575 224 589 595
subst 572 224 8 574 596
refl 569
law 598
subst 571 317 8 597 599
+ 0 330
= 543 601
spec 52 0 246
refl 318
law 604
subst 602 51 1 603 605
subst 566 569 567 600 606
subst 566 567 8 568 607
subst 565 318 8 608 605
mp 542 564 609
+ 54 2
+ 54 224
= 612 0
+ 51 320
+ 319 316
+ 55 615
+ 614 616
+ 320 615
= 618 320
+ 195 329
+ 332 620
= 621 332
+ 51 332
+ 55 620
+ 623 624
= 625 337
imp 622 626
imp 326 627
+ 328 345
+ 348 629
= 630 8
+ 51 348
+ 55 629
+ 632 633
= 634 354
imp 631 635
imp 326 636
all 637
+ 344 362
+ 365 639
= 640 8
+ 51 365
+ 55 639
+ 642 643
= 644 213
imp 641 645
imp 359 646
all 647
all 648
+ 377 54
+ 361 650
+ 651 96
= 652 8
+ 51 651
+ 654 383
= 655 213
imp 653 656
imp 359 657
all 658
all 659
all 660
spec 399 320 412
spec 661 615 662
spec 649 54 663
spec 638 320 664
spec 628 0 665
mp 326 666 418
+ 311 316
= 668 311
+ 331 329
= 670 331
+ 51 329
+ 427 672
= 673 427
imp 671 674
imp 494 675
+ 347 345
= 677 8
+ 51 345
+ 436 679
= 680 502
imp 678 681
imp 494 682
all 683
+ 364 362
= 685 8
+ 51 362
+ 446 687
= 688 213
imp 686 689
imp 507 690
all 691
all 692
+ 650 96
= 694 8
+ 51 650
+ 696 456
= 697 213
imp 695 698
imp 507 699
all 700
all 701
all 702
spec 529 311 530
spec 703 316 704
spec 693 1 705
spec 684 311 706
spec 676 8 707
mp 494 708 536
+ 496 495
= 710 496
imp 423 711
imp 494 712
= 422 8
= 710 502
imp 714 715
imp 494 716
all 717
= 710 213
imp 714 719
imp 507 720
all 721
all 722
+ 54 96
= 724 8
+ 496 456
= 726 213
imp 725 727
imp 507 728
all 729
all 730
all 731
spec 529 54 530
spec 732 1 733
spec 723 1 734
spec 718 54 735
spec 713 20 736
mp 494 737 536
mp 423 738 491
mp 669 709 739
mp 619 667 740
= 2 616
= 54 614
+ 319 332
= 54 744
= 224 0
+ 744 0
= 612 747
imp 746 748
imp 745 749
= 54 8
= 232 0
+ 54 232
= 753 11
imp 752 754
imp 751 755
all 756
+ 54 20
= 758 11
imp 183 759
imp 751 760
all 761
all 762
spec 190 54 246
spec 763 2 764
spec 757 614 765
spec 750 616 766
= 54 320
= 54 0
+ 319 0
= 54 770
imp 769 771
spec 200 0 246
spec 199 54 773
spec 772 320 774
= 54 311
= 54 196
imp 769 777
+ 328 0
= 8 779
imp 88 780
all 781
spec 200 8 246
spec 782 54 783
spec 778 311 784
= 54 54
= 54 779
imp 769 787
+ 344 0
= 8 789
imp 88 790
all 791
spec 200 20 246
spec 792 54 793
spec 788 54 794
refl 54
law 796
mp 786 795 797
mp 776 785 798
mp 768 775 799
mp 743 767 800
+ 51 615
+ 616 802
+ 615 615
= 804 615
+ 620 620
= 806 620
+ 51 620
+ 624 808
= 809 624
imp 807 810
imp 423 811
+ 629 629
= 813 8
+ 51 629
+ 633 815
= 816 354
imp 814 817
imp 423 818
all 819
+ 639 639
= 821 8
+ 51 639
+ 643 823
= 824 213
imp 822 825
imp 442 826
all 827
all 828
+ 361 378
+ 830 96
= 831 8
+ 55 830
+ 833 456
= 834 213
imp 832 835
imp 442 836
all 837
all 838
all 839
spec 472 615 485
spec 840 615 841
spec 829 54 842
spec 820 615 843
spec 812 0 844
mp 423 845 491
+ 316 316
= 847 316
+ 329 329
= 849 329
+ 672 672
= 851 672
imp 850 852
imp 494 853
+ 345 345
= 855 8
+ 679 679
= 857 502
imp 856 858
imp 494 859
all 860
+ 362 362
= 862 8
+ 687 687
= 864 213
imp 863 865
imp 507 866
all 867
all 868
+ 51 378
+ 870 456
= 871 213
imp 454 872
imp 507 873
all 874
all 875
all 876
spec 529 316 530
spec 877 316 878
spec 869 1 879
spec 861 316 880
spec 854 8 881
mp 494 882 536
+ 495 495
= 884 495
imp 494 885
imp 494 886
= 493 8
= 884 502
imp 888 889
imp 494 890
all 891
= 884 213
imp 888 893
imp 507 894
all 895
all 896
spec 521 1 531
spec 897 1 898
spec 892 1 899
spec 887 20 900
mp 494 901 536
mp 494 902 536
mp 848 883 903
mp 805 846 904
= 1 802
= 0 616
+ 310 620
= 8 908
= 1 0
+ 908 0
= 224 911
imp 910 912
imp 909 913
= 232 11
imp 910 915
imp 40 916
all 917
spec 190 0 246
spec 189 1 919
spec 918 616 920
spec 914 802 921
= 0 908
= 908 0
add0 0
law 925
+ 0 615
+ 8 620
= 928 11
= 620 0
+ 1 316
+ 1 329
= 932 5
refl 931
law 934
subst 933 316 1 586 935
= 620 590
spec 52 8 246
refl 615
law 939
subst 937 319 1 938 940
subst 930 931 493 936 941
subst 930 493 1 580 942
refl 927
law 944
subst 929 615 1 943 945
+ 0 620
= 908 947
spec 56 0 246
refl 616
law 950
subst 948 55 0 949 951
subst 924 927 2 946 952
subst 924 2 0 926 953
subst 923 616 0 954 951
mp 907 922 955
= 1 615
= 1 770
imp 910 958
spec 199 1 773
spec 959 615 960
= 1 316
= 1 196
imp 910 963
spec 782 1 783
spec 964 316 965
= 1 1
= 1 779
imp 910 968
spec 792 1 793
spec 969 1 970
refl 1
law 972
mp 967 971 973
mp 962 966 974
mp 957 961 975
mp 906 956 976
subst 746 803 616 905 977
mp 742 801 978
subst 613 617 321 741 979
spec 193 2 246
subst 545 611 321 980 981
mp 541 610 982
subst 315 322 313 540 983
refl 300
law 985
subst 314 300 313 984 986
+ 313 802
+ 312 615
= 989 312
+ 334 620
= 991 334
+ 339 808
= 993 339
imp 992 994
imp 423 995
+ 343 347
+ 997 629
= 998 8
+ 55 997
+ 1000 815
= 1001 354
imp 999 1002
imp 423 1003
all 1004
+ 360 364
+ 1006 639
= 1007 8
+ 55 1006
+ 1009 823
= 1010 213
imp 1008 1011
imp 442 1012
all 1013
all 1014
+ 376 650
+ 1016 96
= 1017 8
+ 55 1016
+ 1019 456
= 1020 213
imp 1018 1021
imp 442 1022
all 1023
all 1024
all 1025
spec 472 312 485
spec 1026 615 1027
spec 1015 54 1028
spec 1005 312 1029
spec 996 0 1030
mp 423 1031 491
+ 429 672
= 1033 429
imp 671 1034
imp 423 1035
+ 55 347
+ 1037 679
= 1038 354
imp 678 1039
imp 423 1040
all 1041
+ 55 364
+ 1043 687
= 1044 213
imp 686 1045
imp 442 1046
all 1047
all 1048
+ 55 650
+ 1050 456
= 1051 213
imp 695 1052
imp 442 1053
all 1054
all 1055
all 1056
spec 472 311 485
spec 1057 316 1058
spec 1049 54 1059
spec 1042 311 1060
spec 1036 8 1061
mp 423 1062 491
mp 669 1063 739
mp 990 1032 1064
= 301 313
+ 310 334
= 250 1067
+ 1067 0
= 308 1069
imp 910 1070
imp 1068 1071
= 268 8
+ 268 1
= 1074 11
imp 910 1075
imp 1073 1076
all 1077
= 287 8
+ 287 20
= 1080 11
imp 183 1081
imp 1079 1082
all 1083
all 1084
spec 190 301 246
spec 1085 1 1086
spec 1078 313 1087
spec 1072 802 1088
= 250 0
+ 54 16
+ 54 249
= 1092 0
+ 55 317
+ 614 1094
+ 320 317
= 1096 312
+ 332 330
= 1098 334
+ 55 330
+ 623 1100
= 1101 339
imp 1099 1102
imp 326 1103
+ 348 346
= 1105 8
+ 55 346
+ 632 1107
= 1108 354
imp 1106 1109
imp 326 1110
all 1111
+ 365 363
= 1113 8
+ 55 363
+ 642 1115
= 1116 213
imp 1114 1117
imp 359 1118
all 1119
all 1120
spec 661 317 662
spec 1121 54 1122
spec 1112 312 1123
spec 1104 0 1124
mp 326 1125 418
+ 427 426
= 1127 429
imp 671 1128
imp 326 1129
+ 436 435
= 1131 354
imp 678 1132
imp 326 1133
all 1134
+ 446 445
= 1136 213
imp 686 1137
imp 359 1138
all 1139
all 1140
+ 696 383
= 1142 213
imp 695 1143
imp 359 1144
all 1145
all 1146
all 1147
spec 399 311 412
spec 1148 316 1149
spec 1141 54 1150
spec 1135 311 1151
spec 1130 8 1152
mp 326 1153 418
mp 669 1154 739
mp 1097 1126 1155
= 16 1094
= 249 0
= 1092 747
imp 1158 1159
imp 745 1160
= 267 0
+ 54 267
= 1163 11
imp 1162 1164
imp 751 1165
all 1166
spec 763 16 764
spec 1167 614 1168
spec 1161 1094 1169
mp 743 1170 800
+ 616 318
+ 615 317
= 1173 317
+ 620 330
= 1175 330
+ 624 336
= 1177 1100
imp 1176 1178
imp 423 1179
+ 629 346
= 1181 8
+ 633 351
= 1183 354
imp 1182 1184
imp 423 1185
all 1186
+ 639 363
= 1188 8
+ 643 368
= 1190 213
imp 1189 1191
imp 442 1192
all 1193
all 1194
spec 840 317 841
spec 1195 54 1196
spec 1187 317 1197
spec 1180 0 1198
mp 423 1199 491
+ 672 426
= 1201 426
imp 850 1202
imp 326 1203
+ 679 435
= 1205 354
imp 856 1206
imp 326 1207
all 1208
+ 687 445
= 1210 213
imp 863 1211
imp 359 1212
all 1213
all 1214
+ 870 383
= 1216 213
imp 454 1217
imp 359 1218
all 1219
all 1220
all 1221
spec 399 316 412
spec 1222 316 1223
spec 1215 54 1224
spec 1209 316 1225
spec 1204 8 1226
mp 326 1227 418
mp 848 1228 903
mp 1174 1200 1229
= 249 911
imp 183 1231
imp 909 1232
= 96 0
= 267 11
imp 1234 1235
imp 40 1236
all 1237
spec 189 8 919
spec 1238 616 1239
spec 1233 318 1240
mp 907 1241 955
mp 542 1242 609
subst 1158 1172 1094 1230 1243
mp 1157 1171 1244
subst 1093 1095 313 1156 1245
spec 193 16 246
subst 1090 1091 313 1246 1247
mp 1066 1089 1248
mp 906 1249 976
subst 309 988 313 1065 1250
subst 309 313 300 987 1251
mp 306 307 1252
intro 1253
mp 266 304 1254
= 275 21
imp 1256 83
all 1257
imp 1258 83
imp 238 1259
imp 101 1260
+ 203 0
= 1262 96
imp 1263 83
all 1264
imp 1265 83
+ 203 20
+ 1267 0
= 1268 119
imp 1269 83
all 1270
imp 1271 83
imp 92 1272
imp 1266 1273
all 1274
all 1275
spec 128 8 246
spec 1276 0 1277
spec 126 245 1278
spec 1261 8 1279
mp 92 1280 246
mp 230 1281 246
mp 262 1255 1282
mp 255 256 1283
intro 1284
mp 231 248 1285
intro 1286
imp 174 83
spec 180 0 246
spec 179 8 1289
mp 1288 1290 246
mp 92 1287 1291
intro 1292
intro 1293
intro 1294
gen 1295
gen 1296
gen 1297
intro 1298
v n7
* 1300 8
+ 1301 203
* 202 8
+ 1303 111
+ 1302 1304
= 1305 0
* 204 0
+ 1307 206
+ 1300 202
* 1309 8
+ 203 111
+ 1310 1311
= 1312 0
+ 70 206
* 96 8
+ 1315 1311
+ 1315 0
= 1316 1317
refl 1314
law 1319
subst 1318 206 8 246 1320
+ 64 1311
= 1312 1322
refl 1308
law 1324
subst 1323 204 20 246 1325
subst 1313 1314 213 1321 1326
* 0 203
* 0 202
+ 1329 286
+ 1328 1330
= 0 1312
+ 1328 1329
+ 1333 286
* 8 202
* 8 1300
+ 1335 1336
+ 1337 0
+ 1336 0
+ 1335 1339
= 1338 1340
* 20 1300
+ 1342 8
+ 1343 0
+ 1342 11
= 1344 1345
all 1346
spec 26 1328 246
spec 1347 1329 1348
spec 1341 286 1349
+ 1333 206
+ 1337 1311
= 1352 1338
+ 0 203
= 1262 1354
spec 18 111 246
spec 1355 96 1356
refl 1351
law 1358
subst 1353 206 286 1357 1359
+ 0 1311
= 1312 1361
= 1310 0
+ 203 202
* 1364 0
+ 202 1300
* 1366 8
= 1367 0
+ 210 208
+ 1303 1301
= 1370 0
+ 1328 208
+ 1335 1301
+ 1335 0
= 1373 1374
* 1300 0
* 0 1300
= 1376 1377
spec 66 202 246
spec 1378 0 1379
refl 1372
law 1381
subst 1375 208 1329 1380 1382
+ 0 1301
= 1370 1384
= 208 1329
spec 66 203 246
spec 1386 0 1387
refl 1369
law 1389
subst 1385 210 1328 1388 1390
subst 1371 1372 1333 1383 1391
* 1366 0
+ 208 1376
= 1393 1394
+ 1300 8
* 1396 0
+ 1376 59
= 1397 1398
all 1399
spec 80 203 246
spec 1400 202 1401
spec 1395 0 1402
subst 1368 1369 1333 1392 1403
= 1310 64
+ 1300 0
+ 0 1300
= 1406 1407
spec 18 202 246
spec 1408 203 1409
refl 1307
law 1411
subst 1405 204 1364 1410 1412
subst 1363 1365 1333 1404 1413
subst 1362 1307 1333 1414 1325
subst 1313 1351 1334 1360 1415
subst 1313 1334 1331 1350 1416
subst 1332 1308 1331 1417 1325
+ 1329 111
+ 1328 96
+ 1419 1420
+ 1336 203
+ 1335 111
+ 1422 1423
= 1424 0
+ 1328 286
+ 1329 1426
+ 1336 1374
= 1428 1340
v n8
* 20 1430
+ 1431 11
+ 1431 0
+ 8 1433
= 1432 1434
all 1435
spec 37 1329 246
spec 1436 1328 1437
spec 1429 286 1438
+ 111 1420
+ 1329 1440
+ 203 1423
+ 1336 1442
= 1443 1339
= 1442 0
+ 1328 206
+ 1335 1311
= 1447 1374
refl 1446
law 1449
subst 1448 206 286 1357 1450
+ 203 1374
+ 1335 1262
= 1452 1453
+ 202 11
+ 202 0
+ 8 1456
= 1455 1457
all 1458
spec 37 111 246
spec 1459 1328 1460
spec 1454 96 1461
subst 1445 1446 1426 1451 1462
refl 1441
law 1464
subst 1444 1440 1426 1463 1465
+ 1422 0
+ 1336 1262
= 1467 1468
+ 1431 8
+ 1470 0
= 1471 1432
all 1472
spec 26 1329 246
spec 1473 111 1474
spec 1469 1420 1475
subst 1425 1441 1427 1466 1476
subst 1425 1427 1331 1439 1477
+ 1419 211
+ 1422 1304
= 1480 1467
+ 0 111
= 1304 1482
refl 211
law 1484
subst 1483 210 1328 1388 1485
refl 1479
law 1487
subst 1481 211 1420 1486 1488
+ 0 1304
= 1305 1490
= 1302 1354
refl 209
law 1493
subst 1492 208 1329 1380 1494
refl 212
law 1496
subst 1491 209 1419 1495 1497
subst 1306 1479 1421 1489 1498
subst 1306 1421 1331 1478 1499
subst 1306 1331 1308 1418 1500
subst 1306 1308 213 1327 1501
intro 1502
intro 1503
gen 1504
gen 1505
gen 1506
gen 1507
gen 1508
gen 1509
gen 1510
mp 223 1299 1511
intro 1512
+ 328 8
= 0 1514
= 1514 0
spec 6 0 246
= 1514 16
refl 196
law 1519
subst 1518 195 1 582 1520
subst 1516 5 0 1517 1521
subst 1515 196 0 1522 1520
subst 183 0 196 1523 246
intro 1524
gen 1525
gen 1526
gen 1527
mp 201 1513 1528
intro 1529
= 9 0
+ 0 54
spec 18 0 246
spec 17 54 1533
+ 8 54
= 0 1535
= 1535 0
= 225 147
refl 245
law 1539
subst 1538 2 0 926 1540
addS 0 1
law 1542
subst 1537 245 147 1541 1543
refl 1532
law 1545
subst 1536 1532 147 1544 1546
subst 1531 1532 192 1534 1547
gen 1548
mp 194 1530 1549
intro 1550
= 206 0
= 267 28
refl 249
law 1554
subst 1553 20 0 246 1555
+ 0 96
= 206 1557
refl 184
law 1559
subst 1558 96 8 246 1560
subst 1552 249 11 1556 1561
intro 1562
intro 1563
gen 1564
gen 1565
gen 1566
gen 1567
mp 191 1551 1568
intro 1569
imp 158 83
spec 176 0 246
spec 175 8 1572
mp 1571 1573 246
mp 166 246 1574
intro 1575
dne 1576
intro 1577
gen 1578
gen 1579
mp 181 1570 1580
intro 1581
= 0 8
imp 1583 83
spec 169 0 246
spec 168 8 1585
imp 105 83
= 11 96
imp 1588 83
all 1589
imp 1590 83
imp 1587 1591
spec 160 8 246
spec 1592 0 1593
mp 154 1594 246
mp 158 1586 1595
imp 183 105
spec 94 8 246
spec 1597 0 1598
refl 0
law 1600
subst 1583 0 8 246 1601
mp 88 1599 1602
mp 92 246 1603
intro 1604
mp 1584 1596 1605
intro 1606
gen 1607
gen 1608
mp 177 1582 1609
intro 1610
s 96
+ 1612 0
= 1613 20
imp 1614 83
all 1615
imp 1616 83
spec 152 0 246
mp 146 1618 246
s 111
+ 1620 0
= 1621 96
imp 1622 83
all 1623
imp 1624 83
spec 1623 0 246
+ 1620 8
= 1627 0
= 0 96
= 0 117
refl 119
law 1631
subst 1630 119 20 246 1632
refl 20
law 1634
subst 1629 20 119 1633 1635
= 1627 112
= 0 20
refl 8
law 1639
subst 1638 8 147 246 1640
+ 54 1557
+ 96 147
+ 111 9
= 0 1644
= 1644 0
+ 96 192
+ 54 8
+ 111 1648
= 1649 0
+ 54 97
+ 111 8
+ 54 1652
= 1653 192
= 112 1482
spec 18 96 246
spec 1655 0 1656
refl 1651
law 1658
subst 1654 97 1557 1657 1659
+ 111 192
+ 54 112
= 1661 1662
+ 203 11
+ 8 1262
= 1664 1665
all 1666
spec 37 96 246
spec 1667 54 1668
spec 1663 0 1669
subst 1650 1651 1642 1660 1670
= 1644 112
refl 1643
law 1673
subst 1672 147 192 1548 1674
subst 1646 1647 1642 1671 1675
subst 1645 1643 1642 1676 1674
+ 724 0
+ 54 111
+ 1679 8
= 1680 0
+ 1679 0
= 1682 1662
+ 1648 0
+ 54 11
= 1684 1685
all 1686
spec 26 54 246
spec 1687 96 1688
spec 1683 0 1689
subst 1681 1651 1642 1660 1690
= 1627 16
= 1620 0
+ 96 54
spec 1655 54 1656
+ 111 54
= 0 1696
= 1696 0
+ 96 1
s 1699
+ 111 1
s 1701
= 1702 147
add0 96
law 1704
refl 1700
law 1706
subst 1703 1699 96 1705 1707
addS 96 1
law 1709
subst 1698 1700 1612 1708 1710
refl 1694
law 1712
subst 1697 1694 1612 1711 1713
subst 1693 1694 724 1695 1714
refl 1613
law 1716
subst 1692 1612 724 1715 1717
subst 1628 1678 1642 1691 1718
subst 1628 1642 1643 1677 1719
subst 1637 147 8 1641 1720
subst 1628 119 20 1636 1721
mp 1614 1626 1722
intro 1723
mp 1625 246 1724
intro 1725
gen 1726
mp 150 1619 1727
intro 1728
dne 1729
mp 1617 246 1730
intro 1731
= 96 97
subst 1583 0 1 246 1601
= 0 1699
add0 20
law 1736
refl 232
law 1738
subst 1735 232 20 1737 1739
subst 1733 1 0 1734 1740
subst 1234 28 8 246 1741
mp 40 246 1742
intro 1743
dne 1744
mp 1617 246 1745
intro 1746
mp 146 1732 1747
intro 1748
dne 1749
mp 1617 246 1750
intro 1751
gen 1752
mp 91 246 1753
intro 1754
dne 1755
intro 1756
intro 1757
gen 1758
gen 1759
mp 170 1611 1760
intro 1761
= 11 130
imp 1763 83
all 1764
imp 1765 83
imp 178 1766
all 1767
imp 160 1768
all 1769
imp 86 83
= 11 1
imp 1772 83
all 1773
imp 1774 83
imp 1771 1775
all 1776
ind 160
spec 86 0 246
mp 86 246 1779
intro 1780
dne 1781
intro 1782
gen 1783
mp 1777 1778 1784
= 28 1612
imp 1786 83
all 1787
imp 1788 83
= 11 1620
imp 1790 83
all 1791
imp 1792 83
spec 137 0 246
spec 136 20 1794
= 112 8
imp 1796 83
all 1797
imp 1798 83
imp 1799 83
= 11 111
imp 1801 83
all 1802
imp 1803 83
imp 1800 1804
spec 1805 0 246
= 1621 8
imp 1807 83
all 1808
imp 1809 83
= 1621 9
imp 1811 83
all 1812
imp 1813 83
imp 1799 1814
spec 137 20 246
spec 1815 0 1816
mp 105 1817 246
subst 1810 147 8 1641 1818
mp 1617 246 1819
intro 1820
mp 1587 1806 1821
mp 1591 1795 1822
subst 1793 147 8 1641 1823
mp 1789 246 1824
intro 1825
gen 1826
mp 150 1619 1827
intro 1828
dne 1829
mp 1766 246 1830
intro 1831
= 11 1612
imp 1833 83
all 1834
imp 1835 83
spec 86 9 246
subst 1836 1 0 1734 1837
mp 1766 246 1838
intro 1839
mp 146 1832 1840
intro 1841
dne 1842
intro 1843
gen 1844
intro 1845
gen 1846
mp 1770 1785 1847
mp 161 1762 1848
intro 1849
= 147 1
imp 1851 83
= 9 147
imp 1853 83
all 1854
imp 1855 83
imp 1852 1856
imp 152 1857
all 1858
imp 967 83
= 1 147
imp 1861 83
all 1862
imp 1863 83
imp 1860 1864
ind 152
mp 967 246 973
intro 1867
dne 1868
intro 1869
mp 1865 1866 1870
= 147 147
spec 1854 0 246
refl 147
law 1874
mp 1872 1873 1875
intro 1876
intro 1877
intro 1878
gen 1879
mp 1859 1871 1880
mp 153 1850 1881
intro 1882
nz 0
law 1884
+ 8 147
= 1886 224
+ 0 9
= 1888 2
= 9 1
imp 1889 1890
+ 0 130
= 1892 16
= 130 8
imp 1893 1894
all 1895
spec 49 147 246
spec 1896 1 1897
spec 1891 8 1898
+ 20 9
= 1900 0
+ 130 8
= 1902 0
= 0 232
refl 224
law 1905
subst 1904 224 8 574 1906
subst 1903 8 224 1907 246
= 0 1902
+ 758 8
= 1910 0
+ 54 21
= 1912 192
= 28 45
spec 18 8 246
spec 1914 0 1915
refl 1685
law 1917
subst 1913 11 16 1916 1918
+ 758 0
+ 54 28
= 1920 1921
spec 1687 8 1688
spec 1922 0 1923
subst 1911 1685 1091 1919 1924
= 1902 16
= 130 0
spec 1914 54 1915
+ 20 54
= 0 1929
= 1929 0
= 233 147
refl 225
law 1933
subst 1932 224 8 574 1934
addS 8 1
law 1936
subst 1931 225 9 1935 1937
refl 1535
law 1939
subst 1930 1535 9 1938 1940
subst 1927 1535 1648 1928 1941
refl 10
law 1943
subst 1926 9 1648 1942 1944
subst 1903 1684 1091 1925 1945
subst 1909 10 1091 1946 1944
+ 8 192
+ 20 1648
= 1949 0
+ 20 192
= 1951 1921
+ 96 11
+ 8 97
= 1953 1954
all 1955
spec 37 8 246
spec 1956 54 1957
spec 1952 0 1958
subst 1950 1685 1091 1919 1959
= 1900 28
refl 1886
law 1962
subst 1961 147 192 1548 1963
subst 1901 1948 1091 1960 1964
subst 1901 1091 10 1947 1965
subst 1901 10 224 1908 1966
mp 1887 1899 1967
mp 1851 1885 1968
mp 83 246 1969
intro 1970
gen 1971
mp 141 246 1972
intro 1973
dne 1974
intro 1975
gen 1976
mp 144 1883 1977
intro 1978
= 1613 130
imp 1980 83
all 1981
imp 1982 83
spec 1981 0 246
+ 1612 8
= 1985 147
= 0 119
refl 28
law 1988
subst 1987 28 8 246 1989
subst 1638 8 28 1990 1640
= 1985 0
+ 54 45
s 28
s 119
= 0 1995
= 1995 0
+ 45 54
+ 8 96
+ 1999 54
= 2000 0
+ 0 758
= 1948 1685
spec 37 0 246
spec 36 54 2004
spec 2003 20 2005
+ 0 1929
+ 8 1694
= 2008 11
= 97 1557
spec 18 20 246
spec 2010 54 2011
refl 2007
law 2013
subst 2009 1929 758 2012 2014
+ 1999 0
= 2016 1954
spec 26 0 246
spec 25 20 2018
spec 2017 54 2019
subst 2001 2007 2002 2015 2020
subst 2001 2002 1993 2006 2021
s 45
= 0 2000
+ 45 1
s 2025
+ 1999 1
s 2027
= 2028 147
add0 45
law 2030
refl 2026
law 2032
subst 2029 2025 45 2031 2033
addS 45 1
law 2035
subst 2001 2026 2023 2034 2036
refl 1998
law 2038
subst 2024 1998 2023 2037 2039
= 1995 147
spec 2010 0 2011
refl 1994
law 2043
subst 2041 28 45 2042 2044
subst 1997 2023 1998 2040 2045
subst 1997 1998 1993 2022 2046
subst 1996 1994 1993 2047 2044
+ 724 8
= 2049 0
+ 54 119
= 2051 192
refl 1921
law 2053
subst 2052 28 45 2042 2054
= 1678 1651
spec 1687 20 1688
spec 2056 0 2057
subst 2050 1921 1993 2055 2058
= 1985 16
= 1612 0
= 0 1694
= 1694 0
= 1700 147
refl 233
law 2065
subst 2064 232 20 1737 2066
addS 20 1
law 2068
subst 2063 233 130 2067 2069
refl 1929
law 2071
subst 2062 1929 130 2070 2072
subst 2061 1929 758 2012 2073
refl 131
law 2075
subst 2060 130 758 2074 2076
subst 1992 1920 1993 2059 2077
subst 1992 1993 1994 2048 2078
subst 1986 28 8 1991 2079
mp 132 1984 2080
intro 2081
mp 1983 246 2082
intro 2083
gen 2084
mp 91 246 2085
intro 2086
dne 2087
intro 2088
gen 2089
gen 2090
mp 138 1979 2091
intro 2092
+ 203 96
+ 2094 0
= 2095 117
imp 2096 83
all 2097
imp 2098 83
+ 202 111
+ 2100 0
= 2101 2094
imp 2102 83
all 2103
imp 2104 83
+ 2094 11
= 2106 117
spec 2103 11 246
+ 2100 21
= 2109 1557
+ 203 8
= 0 203
+ 202 20
= 0 2113
refl 2111
law 2115
subst 2114 2111 111 246 2116
refl 111
law 2118
subst 2112 111 2111 2117 2119
+ 2113 0
= 2109 2121
= 0 1652
refl 97
law 2124
subst 2123 97 20 246 2125
subst 1629 20 97 2126 1635
= 2109 0
+ 96 203
+ 8 2129
+ 0 2130
+ 2111 97
+ 2113 1652
= 0 2133
= 2133 0
+ 8 203
+ 2136 1557
+ 20 202
+ 8 111
+ 2138 2139
= 2140 0
+ 0 2129
+ 8 2142
spec 1956 0 1957
spec 35 2129 2144
+ 203 1557
+ 8 2146
+ 202 2139
+ 20 2148
= 2149 28
= 2148 0
+ 0 2094
+ 8 2100
= 2153 11
+ 0 202
= 1456 2155
spec 18 203 246
spec 2156 96 2157
refl 2152
law 2159
subst 2154 2094 2129 2158 2160
+ 1300 11
+ 8 1406
= 2162 2163
all 2164
spec 37 203 246
spec 2165 0 2166
spec 1458 96 2167
subst 2151 2152 2142 2161 2168
refl 2147
law 2170
subst 2150 2146 2142 2169 2171
+ 2138 0
+ 20 1456
= 2173 2174
+ 119 0
= 2176 1953
all 2177
spec 26 8 246
spec 2178 203 2179
spec 2175 1557 2180
subst 2141 2147 2143 2172 2181
subst 2141 2143 2131 2145 2182
+ 2136 97
+ 2138 1652
= 2185 2173
refl 2184
law 2187
subst 2186 97 1557 1657 2188
+ 0 1652
= 2133 2190
spec 2156 8 2157
refl 2132
law 2193
subst 2191 2111 2136 2192 2194
subst 2135 2184 2137 2189 2195
subst 2135 2137 2131 2183 2196
subst 2134 2132 2131 2197 2194
+ 2129 16
+ 111 202
+ 2200 249
= 2201 0
+ 0 2136
+ 96 2203
+ 8 2138
+ 111 2205
= 2206 0
+ 96 2136
+ 0 2208
+ 111 2138
+ 8 2210
= 2211 11
+ 111 28
+ 20 112
= 2213 2214
spec 1667 8 1668
spec 2215 203 2216
refl 2209
law 2218
subst 2212 2208 2130 2217 2219
+ 111 11
+ 8 112
= 2221 2222
spec 1667 0 1668
spec 2223 2136 2224
subst 2207 2209 2131 2220 2225
+ 203 16
+ 96 2227
+ 202 249
+ 111 2229
= 2230 112
= 2229 0
+ 0 2111
+ 8 2113
= 2234 11
refl 2233
law 2236
subst 2235 2111 2136 2192 2237
spec 1458 8 2167
subst 2232 2233 2203 2238 2239
refl 2228
law 2241
subst 2231 2227 2203 2240 2242
+ 2200 0
+ 111 1456
= 2244 2245
+ 2111 0
= 2247 1664
all 2248
spec 26 96 246
spec 2249 203 2250
spec 2246 16 2251
subst 2202 2228 2204 2243 2252
subst 2202 2204 2131 2226 2253
+ 2129 11
+ 2200 21
= 2256 2244
refl 2255
law 2258
subst 2257 11 16 1916 2259
+ 0 21
= 2109 2261
refl 2106
law 2263
subst 2262 2094 2129 2158 2264
subst 2128 2255 2199 2260 2265
subst 2128 2199 2131 2254 2266
subst 2128 2131 2132 2198 2267
subst 2122 97 20 2127 2268
subst 2110 2111 111 2120 2269
mp 2107 2108 2270
intro 2271
mp 2105 246 2272
intro 2273
gen 2274
mp 100 246 2275
intro 2276
dne 2277
mp 2099 246 2278
intro 2279
gen 2280
mp 115 246 2281
intro 2282
dne 2283
intro 2284
intro 2285
gen 2286
gen 2287
gen 2288
gen 2289
mp 129 2093 2290
intro 2291
= 112 20
imp 2293 83
all 2294
imp 2295 83
= 2221 20
spec 1264 11 246
+ 203 21
= 2299 0
= 2299 16
= 0 111
= 0 1267
refl 1652
law 2304
subst 2303 1652 96 246 2305
refl 96
law 2307
subst 2302 96 1652 2306 2308
+ 0 2139
+ 1652 0
+ 1267 8
= 0 2312
= 2312 0
+ 2139 0
+ 20 203
+ 2316 8
= 2317 0
+ 8 1482
spec 35 111 2144
+ 20 2111
= 2321 28
spec 1355 0 1356
refl 2222
law 2324
subst 2322 112 1482 2323 2325
+ 2316 0
+ 20 1262
= 2327 2328
spec 2178 111 2179
spec 2329 0 2330
subst 2318 2222 2319 2326 2331
subst 2318 2319 2310 2320 2332
= 2312 16
spec 1355 8 1356
refl 2311
law 2336
subst 2334 1652 2139 2335 2337
subst 2314 2315 2310 2333 2338
subst 2313 2311 2310 2339 2337
+ 111 16
+ 203 249
= 2342 0
+ 8 1267
= 2344 11
refl 2190
law 2346
subst 2345 1652 2139 2335 2347
spec 1459 0 1460
spec 1666 8 2349
subst 2343 2190 2310 2348 2350
= 2299 1262
refl 2221
law 2353
subst 2352 11 16 1916 2354
subst 2300 2341 2310 2351 2355
subst 2300 2310 2311 2340 2356
subst 2301 1652 96 2309 2357
subst 2300 97 20 2127 2358
mp 2297 2298 2359
intro 2360
mp 1266 246 2361
intro 2362
gen 2363
mp 100 246 2364
intro 2365
dne 2366
mp 2296 246 2367
intro 2368
gen 2369
mp 100 246 2370
intro 2371
dne 2372
intro 2373
intro 2374
gen 2375
gen 2376
gen 2377
mp 110 2292 2378
intro 2379
spec 90 1 246
subst 752 8 0 246 574
mp 746 2381 2382
intro 2383
intro 2384
gen 2385
gen 2386
mp 95 2380 2387
intro 2388
spec 84 0 246
mp 6 2390 1517
intro 2391
gen 2392
mp 87 2389 2393
intro 2394
* 184 8
= 2396 0
* 0 21
* 8 184
= 2399 0
* 0 20
+ 2401 64
* 8 96
* 8 20
+ 2403 2404
= 2405 0
+ 70 64
+ 1315 2404
= 2408 1317
spec 66 0 246
spec 65 8 2410
refl 2407
law 2412
subst 2409 64 59 2411 2413
+ 0 2404
= 2405 2415
spec 65 20 2410
refl 2402
law 2418
subst 2416 2401 70 2417 2419
subst 2406 2407 77 2414 2420
* 8 97
+ 2403 59
= 2422 2423
spec 74 0 246
spec 73 20 2425
spec 2424 8 2426
subst 2400 2402 77 2421 2427
* 184 0
* 0 184
= 2429 2430
spec 66 21 246
spec 2431 0 2432
subst 2397 2398 77 2428 2433
gen 2434
gen 2435
gen 2436
mp 81 2395 2437
intro 2438
* 20 1886
* 20 147
+ 69 2441
= 2440 2442
imp 72 2443
all 2444
* 8 2
* 8 1
+ 59 2447
= 2446 2448
ind 72
* 20 224
= 2451 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2455 2456
* 20 1
= 0 2458
mul0 8
law 2460
refl 2447
law 2462
subst 2459 2447 1 2461 2463
refl 2454
law 2465
subst 2457 1 2447 2464 2466
= 0 2455
add0 59
law 2469
subst 2468 2454 59 2470 2466
subst 2453 2454 2448 2467 2471
= 2451 70
refl 2446
law 2474
subst 2473 2 0 926 2475
subst 2452 59 2448 2472 2476
mp 2449 2450 2477
* 96 1900
= 2479 0
* 20 12
s 21
* 96 2482
= 2483 0
+ 68 20
* 96 21
+ 2486 96
= 2487 0
+ 71 20
* 96 20
+ 2490 1315
+ 2491 96
= 2492 0
+ 70 20
+ 69 2494
+ 1315 96
+ 2490 2496
+ 2490 0
= 2497 2498
* 96 9
= 0 2500
mulS 20 0
law 2502
refl 2441
law 2504
subst 2501 2441 2494 2503 2505
refl 2495
law 2507
subst 2499 2494 2441 2506 2508
+ 2491 0
+ 2490 1317
= 2510 2511
* 111 96
+ 2513 8
+ 2514 0
+ 2513 11
= 2515 2516
all 2517
spec 26 69 246
spec 2518 70 2519
spec 2512 20 2520
subst 2493 2495 2442 2509 2521
= 2487 1557
refl 2485
law 2524
subst 2523 68 71 246 2525
subst 2488 2489 2442 2522 2526
mulS 20 11
law 2528
subst 2484 2485 2442 2527 2529
* 96 0
= 2479 2531
addS 8 0
law 2533
refl 2440
law 2535
subst 2532 1886 12 2534 2536
subst 2480 2481 2442 2530 2537
intro 2538
gen 2539
mp 2445 2478 2540
gen 2541
gen 2542
mp 75 2439 2543
intro 2544
* 8 147
* 147 8
= 2546 2547
imp 65 2548
all 2549
* 0 1
= 2551 51
ind 65
= 2447 0
= 0 319
refl 51
law 2556
subst 2555 51 1 603 2557
mul0 0
law 2559
subst 2554 1 51 2558 2560
mp 2552 2553 2561
* 20 9
= 2563 0
+ 59 8
+ 69 20
= 2566 0
+ 64 8
* 9 20
= 0 2569
spec 62 0 246
spec 61 8 2571
refl 2547
law 2573
subst 2570 2547 2568 2572 2574
= 2566 45
refl 2565
law 2577
subst 2576 59 64 246 2578
subst 2567 2568 2547 2575 2579
mulS 8 0
law 2581
subst 2564 2565 2547 2580 2582
intro 2583
gen 2584
mp 2550 2562 2585
gen 2586
mp 67 2545 2587
intro 2588
* 9 147
+ 2546 147
= 2590 2591
imp 61 2592
all 2593
* 147 1
+ 2551 1
= 2595 2596
ind 61
* 9 1
= 2599 0
+ 2447 1
= 0 2601
add0 2551
law 2603
refl 2596
law 2605
subst 2602 2596 2551 2604 2606
= 0 2447
refl 2551
law 2609
subst 2608 2551 1 2560 2610
subst 910 2551 2596 2607 2611
mul0 147
law 2613
subst 2600 1 2596 2612 2614
mp 2597 2598 2615
* 130 9
= 2617 0
+ 58 9
* 130 8
+ 2620 130
= 2621 0
+ 60 9
+ 69 8
+ 2624 130
= 2625 0
+ 60 8
s 2627
+ 2624 20
s 2629
= 2630 0
+ 2565 0
s 2632
+ 2566 8
s 2634
= 2635 0
+ 2565 147
+ 2566 9
= 2638 1888
= 0 2563
refl 2546
law 2641
subst 2640 2546 2565 2582 2642
refl 2637
law 2644
subst 2639 2565 2546 2643 2645
= 0 2638
addS 2565 0
law 2648
subst 2647 2637 2633 2649 2645
subst 2636 2637 2591 2646 2650
= 2630 147
+ 2624 0
+ 2456 8
= 2653 2654
+ 2490 8
+ 2656 0
+ 2498 8
= 2657 2658
all 2659
spec 32 59 246
spec 2660 0 2661
spec 2655 8 2662
refl 2628
law 2664
subst 2652 2627 2632 2663 2665
subst 2631 2633 2591 2651 2666
addS 60 8
law 2668
subst 2626 2628 2591 2667 2669
= 2621 1892
refl 2619
law 2672
subst 2671 58 60 246 2673
subst 2622 2623 2591 2670 2674
mulS 9 0
law 2676
subst 2618 2619 2591 2675 2677
intro 2678
gen 2679
mp 2594 2616 2680
gen 2681
mp 63 2589 2682
intro 2683
* 54 147
= 2685 147
imp 56 2686
all 2687
* 54 1
= 2689 1
ind 56
mul0 54
law 2692
mp 2690 2691 2693
* 54 9
= 2695 0
+ 55 54
+ 310 54
= 2698 0
+ 55 1
s 2700
+ 310 1
s 2702
= 2703 0
s 55
s 310
= 2706 147
refl 2705
law 2708
subst 2707 55 0 246 2709
= 2703 147
add0 55
law 2712
refl 2701
law 2714
subst 2711 2700 55 2713 2715
subst 2704 2705 147 2710 2716
addS 55 1
law 2718
subst 2699 2701 147 2717 2719
mulS 54 0
law 2721
subst 2696 2697 147 2720 2722
intro 2723
gen 2724
mp 2688 2694 2725
mp 57 2684 2726
intro 2727
* 1 147
= 2729 1
imp 52 2730
all 2731
* 1 1
= 2733 1
ind 52
mul0 1
law 2736
mp 2734 2735 2737
* 1 9
= 2739 0
+ 319 1
= 2741 0
add0 51
law 2743
subst 2742 51 1 246 2744
mulS 1 0
law 2746
subst 2740 495 1 2745 2747
intro 2748
gen 2749
mp 2732 2738 2750
mp 53 2728 2751
intro 2752
= 97 28
= 96 20
imp 2754 2755
= 112 11
imp 2757 555
all 2758
spec 43 20 246
spec 2759 8 2760
spec 2756 0 2761
= 119 0
= 1999 0
spec 17 8 1533
subst 2764 16 11 2765 246
subst 2763 45 11 2766 2042
mp 39 2762 2767
intro 2768
gen 2769
gen 2770
gen 2771
mp 50 2753 2772
intro 2773
+ 20 147
= 2775 1886
imp 2776 40
imp 41 2777
all 2778
= 224 2
imp 2780 88
ind 41
subst 752 2 0 926 246
subst 183 224 0 2783 1907
intro 2784
mp 2781 2782 2785
= 1994 12
inj 28 11
law 2788
+ 96 9
= 2790 0
subst 2791 1886 12 2534 246
= 0 2790
addS 20 0
law 2794
refl 2775
law 2796
subst 2793 2775 1994 2795 2797
subst 1997 2775 12 2792 2798
mp 2787 2789 2799
mp 39 246 2800
intro 2801
intro 2802
gen 2803
mp 2779 2786 2804
gen 2805
gen 2806
mp 44 2774 2807
intro 2808
+ 96 21
= 2810 0
+ 184 8
= 2812 0
+ 249 0
+ 267 0
+ 20 97
= 2815 2816
spec 2178 20 2179
spec 2817 0 2818
= 2812 16
spec 2010 8 2011
refl 22
law 2822
subst 2820 21 249 2821 2823
subst 2813 2814 34 2819 2824
= 0 2812
+ 184 0
+ 96 28
= 2827 2828
= 2311 2221
all 2830
spec 26 20 246
spec 2831 8 2832
spec 2829 0 2833
subst 2826 22 23 2834 2823
subst 2811 22 34 2825 2835
gen 2836
gen 2837
gen 2838
mp 38 2809 2839
intro 2840
+ 20 16
+ 119 20
= 0 2843
spec 2831 0 2832
spec 2177 8 2845
refl 29
law 2847
subst 2844 29 2842 2846 2848
= 2810 97
refl 23
law 2851
subst 2850 11 16 1916 2852
subst 2811 2842 29 2849 2853
subst 2813 23 29 2854 2834
gen 2855
gen 2856
gen 2857
mp 33 2841 2858
intro 2859
+ 21 147
+ 20 1886
= 2861 2862
imp 24 2863
all 2864
+ 11 1
+ 8 2
= 2866 2867
ind 24
+ 21 1
= 2870 0
= 21 28
= 0 224
refl 2
law 2874
subst 2873 2 0 926 2875
refl 11
law 2877
subst 2872 0 2 2876 2878
add0 11
law 2880
subst 2871 11 2867 2879 2881
mp 2868 2869 2882
+ 184 9
= 2884 0
s 22
s 2812
= 2887 0
s 23
s 2810
= 2890 0
+ 20 12
+ 96 2482
= 2893 97
= 0 1900
subst 2895 1886 12 2534 1963
refl 2892
law 2897
subst 2894 12 1886 2896 2898
= 0 2893
addS 20 11
law 2901
subst 2900 2892 2889 2902 2898
subst 2891 2892 2862 2899 2903
= 2887 147
refl 2886
law 2906
subst 2905 22 23 246 2907
subst 2888 2889 2862 2904 2908
addS 21 0
law 2910
subst 2885 2886 2862 2909 2911
intro 2912
gen 2913
mp 2865 2883 2914
gen 2915
gen 2916
mp 27 2860 2917
intro 2918
+ 147 8
= 1886 2920
imp 17 2921
all 2922
= 2 5
ind 17
= 0 567
refl 5
law 2927
subst 2926 5 0 1517 2928
subst 746 0 5 2929 926
mp 2924 2925 2930
= 2482 0
+ 9 20
= 0 2933
spec 14 0 246
spec 13 8 2935
refl 2920
law 2937
subst 2934 2920 301 2936 2938
= 2482 147
refl 12
law 2941
subst 2940 11 16 246 2942
subst 2932 301 2920 2939 2943
subst 1901 12 2920 2944 2534
intro 2945
gen 2946
mp 2923 2931 2947
gen 2948
mp 19 2919 2949
intro 2950
+ 9 147
s 1886
= 2952 2953
imp 13 2954
all 2955
+ 147 1
= 2957 245
ind 13
+ 9 1
= 2960 0
subst 1853 0 2 2876 1875
add0 147
law 2963
subst 2961 147 245 2962 2964
mp 2958 2959 2965
+ 130 9
= 2967 0
s 10
s 1902
= 2970 0
s 12
s 2482
= 2973 147
refl 2972
law 2975
subst 2974 12 1886 2896 2976
= 2970 147
refl 2969
law 2979
subst 2978 10 12 246 2980
subst 2971 2972 2953 2977 2981
addS 9 0
law 2983
subst 2968 2969 2953 2982 2984
intro 2985
gen 2986
mp 2956 2966 2987
gen 2988
mp 15 2951 2989
intro 2990
+ 1 147
= 2992 147
imp 6 2993
all 2994
ind 6
mp 494 2996 580
+ 1 9
= 2998 0
s 5
s 567
= 3001 147
refl 3000
law 3003
subst 3002 5 0 246 3004
addS 1 0
law 3006
subst 2999 3000 147 3005 3007
intro 3008
gen 3009
mp 2995 2997 3010
mp 7 2991 3011
intro 3012
gen 926
mp 4 3013 3014"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (n2 + 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → False) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (n2 + 0)))))))))) :=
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
