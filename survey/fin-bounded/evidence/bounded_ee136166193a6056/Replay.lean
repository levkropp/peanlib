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
+ 13 5
s 20
+ 21 2
= 22 0
imp 23 9
all 24
imp 25 9
imp 26 9
+ 0 2
= 28 13
imp 29 9
all 30
imp 31 9
imp 27 32
imp 19 33
imp 12 34
all 35
all 36
all 37"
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
= 131 225
imp 226 83
all 227
imp 228 83
imp 174 83
hyp
spec 180 0 231
spec 179 8 232
+ 225 20
s 234
+ 235 0
= 236 234
imp 237 83
all 238
imp 239 83
s 2
+ 241 8
spec 143 242 231
+ 130 9
+ 244 0
= 245 234
imp 246 83
all 247
imp 248 83
= 236 244
imp 250 83
all 251
imp 252 83
+ 20 1
s 254
+ 255 96
s 256
+ 257 0
s 96
+ 259 130
= 258 260
imp 261 83
all 262
imp 263 83
+ 260 0
= 265 8
imp 266 83
all 267
imp 268 83
= 258 8
imp 270 83
all 271
imp 272 83
imp 269 273
imp 264 274
+ 96 1
s 276
+ 277 111
s 278
+ 279 0
= 280 20
imp 281 83
all 282
imp 283 83
= 280 8
imp 285 83
all 286
imp 287 83
imp 92 288
imp 284 289
all 290
+ 9 147
s 242
spec 109 293 231
spec 291 292 294
spec 275 242 295
+ 293 1
= 297 292
spec 251 1 231
+ 235 1
= 300 0
* 54 8
s 54
+ 195 303
+ 302 304
+ 55 305
= 0 244
= 244 0
+ 195 54
+ 302 309
+ 51 310
* 1 8
+ 312 309
+ 55 313
+ 311 314
+ 310 313
= 316 305
+ 1 54
= 318 54
* 54 20
* 1 96
+ 321 54
+ 320 322
+ 195 322
+ 323 324
+ 321 303
+ 320 326
= 325 327
+ 51 323
+ 55 324
+ 329 330
+ 55 327
= 331 332
imp 328 333
imp 319 334
* 54 96
* 1 111
+ 337 54
+ 336 338
+ 321 338
+ 339 340
= 341 8
+ 51 339
+ 55 340
+ 343 344
+ 55 8
= 345 346
imp 342 347
imp 319 348
all 349
= 318 20
* 54 111
* 1 203
+ 353 54
+ 352 354
+ 337 354
+ 355 356
= 357 8
+ 51 355
+ 55 356
+ 359 360
= 361 213
imp 358 362
imp 351 363
all 364
all 365
* 54 203
* 1 202
+ 368 54
+ 367 369
+ 370 96
= 371 8
+ 51 370
+ 55 96
+ 373 374
= 375 213
imp 372 376
imp 351 377
all 378
all 379
all 380
+ 51 111
+ 382 374
= 383 213
imp 207 384
imp 351 385
all 386
all 387
all 388
all 389
+ 1 203
= 391 20
+ 382 211
= 393 213
imp 207 394
imp 392 395
all 396
all 397
all 398
all 399
all 400
spec 222 1 231
spec 401 54 402
spec 390 310 403
spec 381 313 404
spec 366 54 405
spec 350 305 406
spec 335 0 407
spec 6 54 231
mp 319 408 409
+ 309 309
= 411 304
+ 54 1
= 413 54
+ 322 322
= 415 326
+ 55 322
+ 51 322
+ 417 418
+ 55 326
= 419 420
imp 416 421
imp 414 422
+ 338 338
= 424 8
+ 55 338
+ 51 338
+ 426 427
= 428 346
imp 425 429
imp 414 430
all 431
= 413 20
+ 354 354
= 434 8
+ 55 354
+ 51 354
+ 436 437
= 438 213
imp 435 439
imp 433 440
all 441
all 442
+ 369 96
= 444 8
+ 55 369
+ 51 96
+ 446 447
= 448 213
imp 445 449
imp 433 450
all 451
all 452
all 453
+ 55 111
+ 455 447
= 456 213
imp 207 457
imp 433 458
all 459
all 460
all 461
all 462
+ 54 203
= 464 20
+ 455 211
= 466 213
imp 207 467
imp 465 468
all 469
all 470
all 471
all 472
all 473
spec 222 54 231
spec 474 1 475
spec 463 309 476
spec 454 309 477
spec 443 54 478
spec 432 304 479
spec 423 8 480
spec 3 54 231
mp 414 481 482
+ 54 54
= 484 303
+ 1 1
= 486 1
+ 51 54
+ 488 488
+ 51 303
= 489 490
imp 485 491
imp 487 492
= 484 8
+ 51 8
= 489 495
imp 494 496
imp 487 497
all 498
= 486 20
= 489 213
imp 494 501
imp 500 502
all 503
all 504
+ 54 96
= 506 8
+ 488 447
= 508 213
imp 507 509
imp 500 510
all 511
all 512
all 513
+ 382 447
= 515 213
imp 207 516
imp 500 517
all 518
all 519
all 520
all 521
spec 401 1 402
spec 522 54 523
spec 514 54 524
spec 505 1 525
spec 499 303 526
spec 493 20 527
spec 3 1 231
mp 487 528 529
= 484 0
s 413
= 532 147
refl 532
law 534
subst 533 413 54 482 535
addS 54 1
law 537
subst 531 532 303 536 538
mp 485 530 539
mp 412 483 540
mp 317 410 541
= 147 314
= 9 311
+ 312 323
= 130 545
= 9 0
+ 545 0
= 244 548
imp 547 549
imp 546 550
= 259 8
= 130 0
= 260 11
imp 553 554
imp 552 555
all 556
s 111
= 558 8
+ 558 20
= 560 11
imp 183 561
imp 559 562
all 563
all 564
spec 190 9 231
spec 565 147 566
spec 557 311 567
spec 551 314 568
+ 54 8
+ 54 20
= 571 0
+ 51 313
+ 195 1
+ 302 574
+ 51 575
+ 573 576
+ 313 575
= 578 310
+ 321 1
+ 320 580
+ 324 581
= 582 323
+ 51 324
+ 51 581
+ 584 585
= 586 329
imp 583 587
imp 487 588
+ 337 1
+ 336 590
+ 340 591
= 592 8
+ 51 340
+ 51 591
+ 594 595
= 596 495
imp 593 597
imp 487 598
all 599
+ 353 1
+ 352 601
+ 356 602
= 603 8
+ 51 356
+ 51 602
+ 605 606
= 607 213
imp 604 608
imp 500 609
all 610
all 611
+ 353 369
+ 613 96
= 614 8
+ 51 613
+ 616 447
= 617 213
imp 615 618
imp 500 619
all 620
all 621
all 622
spec 522 313 523
spec 623 575 624
spec 612 1 625
spec 600 310 626
spec 589 0 627
mp 487 628 529
+ 309 574
= 630 309
+ 322 580
= 632 322
+ 55 580
+ 418 634
= 635 417
imp 633 636
imp 319 637
+ 338 590
= 639 8
+ 55 590
+ 427 641
= 642 346
imp 640 643
imp 319 644
all 645
+ 354 601
= 647 8
+ 55 601
+ 437 649
= 650 213
imp 648 651
imp 351 652
all 653
all 654
+ 51 369
+ 656 374
= 657 213
imp 445 658
imp 351 659
all 660
all 661
all 662
spec 390 309 403
spec 663 574 664
spec 655 54 665
spec 646 309 666
spec 638 8 667
mp 319 668 409
+ 51 1
+ 488 670
= 671 488
imp 414 672
imp 487 673
= 413 8
= 671 495
imp 675 676
imp 487 677
all 678
= 671 213
imp 675 680
imp 500 681
all 682
all 683
spec 514 1 524
spec 684 1 685
spec 679 54 686
spec 674 20 687
mp 487 688 529
mp 414 689 482
mp 631 669 690
mp 579 629 691
= 8 576
= 54 573
+ 312 324
= 54 695
+ 695 0
= 571 697
imp 183 698
imp 696 699
= 54 8
= 96 0
= 506 11
imp 702 703
imp 701 704
all 705
= 571 11
imp 183 707
imp 701 708
all 709
all 710
spec 190 54 231
spec 711 8 712
spec 706 573 713
spec 700 576 714
= 54 313
= 54 0
+ 312 0
= 54 718
imp 717 719
spec 200 0 231
spec 199 54 721
spec 720 313 722
= 54 309
= 54 196
imp 717 725
+ 321 0
= 8 727
imp 88 728
all 729
spec 200 8 231
spec 730 54 731
spec 726 309 732
= 54 54
= 54 727
imp 717 735
+ 337 0
= 8 737
imp 88 738
all 739
spec 200 20 231
spec 740 54 741
spec 736 54 742
refl 54
law 744
mp 734 743 745
mp 724 733 746
mp 716 723 747
mp 694 715 748
+ 312 581
= 0 750
= 750 0
+ 1 8
spec 6 8 231
+ 1 575
+ 1 581
= 756 5
= 581 0
add0 8
law 759
+ 8 574
+ 20 580
= 762 28
= 580 0
add0 1
law 765
= 580 2
spec 52 20 231
refl 574
law 769
subst 767 195 1 768 770
subst 764 486 1 766 771
refl 761
law 773
subst 763 574 1 772 774
+ 0 580
= 581 776
spec 56 8 231
refl 575
law 779
subst 777 302 8 778 780
subst 758 761 224 775 781
subst 758 224 8 760 782
refl 755
law 784
subst 757 575 8 783 785
+ 0 581
= 750 787
spec 52 0 231
refl 576
law 790
subst 788 51 1 789 791
subst 752 755 753 786 792
subst 752 753 8 754 793
subst 751 576 8 794 791
mp 693 749 795
subst 572 577 311 692 796
spec 193 8 231
subst 553 570 311 797 798
mp 544 569 799
= 570 0
+ 312 574
+ 55 802
+ 573 803
+ 313 802
= 805 313
+ 195 580
+ 324 807
= 808 324
+ 55 807
+ 584 810
= 811 330
imp 809 812
imp 319 813
+ 321 590
+ 340 815
= 816 8
+ 55 815
+ 594 818
= 819 346
imp 817 820
imp 319 821
all 822
+ 337 601
+ 356 824
= 825 8
+ 55 824
+ 605 827
= 828 213
imp 826 829
imp 351 830
all 831
all 832
+ 616 374
= 834 213
imp 615 835
imp 351 836
all 837
all 838
all 839
spec 390 313 403
spec 840 802 841
spec 833 54 842
spec 823 313 843
spec 814 0 844
mp 319 845 409
+ 51 580
+ 418 847
= 848 418
imp 633 849
imp 487 850
+ 51 590
+ 427 852
= 853 495
imp 640 854
imp 487 855
all 856
+ 51 601
+ 437 858
= 859 213
imp 648 860
imp 500 861
all 862
all 863
+ 656 447
= 865 213
imp 445 866
imp 500 867
all 868
all 869
all 870
spec 522 309 523
spec 871 574 872
spec 864 1 873
spec 857 309 874
spec 851 8 875
mp 487 876 529
mp 631 877 690
mp 806 846 878
= 0 803
= 570 697
imp 88 881
imp 696 882
spec 711 0 712
spec 710 573 884
spec 883 803 885
mp 694 886 748
+ 302 807
= 0 888
= 888 0
add0 0
law 891
+ 0 802
+ 8 807
= 894 11
= 807 0
+ 1 574
+ 1 580
= 898 5
refl 897
law 900
subst 899 574 1 772 901
= 807 776
spec 52 8 231
refl 802
law 905
subst 903 312 1 904 906
subst 896 897 486 902 907
subst 896 486 1 766 908
refl 893
law 910
subst 895 802 1 909 911
+ 0 807
= 888 913
spec 56 0 231
refl 803
law 916
subst 914 55 0 915 917
subst 890 893 2 912 918
subst 890 2 0 892 919
subst 889 803 0 920 917
mp 880 887 921
subst 801 804 314 879 922
spec 193 0 231
subst 547 192 314 923 924
mp 543 800 925
subst 308 315 306 542 926
refl 292
law 928
subst 307 292 306 927 929
+ 51 802
+ 306 931
+ 305 802
= 933 305
+ 327 807
= 935 327
+ 51 807
+ 332 937
= 938 332
imp 936 939
imp 414 940
+ 337 303
+ 336 942
+ 943 815
= 944 8
+ 55 943
+ 51 815
+ 946 947
= 948 346
imp 945 949
imp 414 950
all 951
+ 353 303
+ 352 953
+ 954 824
= 955 8
+ 55 954
+ 51 824
+ 957 958
= 959 213
imp 956 960
imp 433 961
all 962
all 963
+ 368 303
+ 367 965
+ 966 96
= 967 8
+ 55 966
+ 969 447
= 970 213
imp 968 971
imp 433 972
all 973
all 974
all 975
spec 463 305 476
spec 976 802 977
spec 964 54 978
spec 952 305 979
spec 941 0 980
mp 414 981 482
+ 304 574
= 983 304
+ 326 580
= 985 326
+ 420 847
= 987 420
imp 986 988
imp 414 989
+ 942 590
= 991 8
+ 55 942
+ 993 852
= 994 346
imp 992 995
imp 414 996
all 997
+ 953 601
= 999 8
+ 55 953
+ 1001 858
= 1002 213
imp 1000 1003
imp 433 1004
all 1005
all 1006
+ 965 96
= 1008 8
+ 55 965
+ 1010 447
= 1011 213
imp 1009 1012
imp 433 1013
all 1014
all 1015
all 1016
spec 463 304 476
spec 1017 574 1018
spec 1007 54 1019
spec 998 304 1020
spec 990 8 1021
mp 414 1022 482
+ 303 1
= 1024 303
+ 490 670
= 1026 490
imp 1025 1027
imp 487 1028
= 1024 8
= 1026 495
imp 1030 1031
imp 487 1032
all 1033
= 1026 213
imp 1030 1035
imp 500 1036
all 1037
all 1038
+ 303 96
= 1040 8
+ 490 447
= 1042 213
imp 1041 1043
imp 500 1044
all 1045
all 1046
all 1047
spec 522 303 523
spec 1048 1 1049
spec 1039 1 1050
spec 1034 303 1051
spec 1029 20 1052
mp 487 1053 529
spec 3 303 231
mp 1025 1054 1055
mp 984 1023 1056
mp 934 982 1057
= 1 931
= 293 306
+ 302 327
= 235 1061
= 1 0
+ 1061 0
= 300 1064
imp 1063 1065
imp 1062 1066
= 257 8
+ 257 1
= 1069 11
imp 1063 1070
imp 1068 1071
all 1072
= 279 8
+ 279 20
= 1075 11
imp 183 1076
imp 1074 1077
all 1078
all 1079
spec 190 293 231
spec 1080 1 1081
spec 1073 306 1082
spec 1067 931 1083
= 235 0
+ 54 242
+ 54 234
= 1087 0
+ 55 310
+ 573 1089
+ 313 310
= 1091 305
+ 324 323
= 1093 327
+ 55 323
+ 584 1095
= 1096 332
imp 1094 1097
imp 319 1098
+ 340 339
= 1100 8
+ 55 339
+ 594 1102
= 1103 346
imp 1101 1104
imp 319 1105
all 1106
+ 356 355
= 1108 8
+ 55 355
+ 605 1110
= 1111 213
imp 1109 1112
imp 351 1113
all 1114
all 1115
spec 840 310 841
spec 1116 54 1117
spec 1107 305 1118
spec 1099 0 1119
mp 319 1120 409
+ 418 417
= 1122 420
imp 416 1123
imp 319 1124
+ 427 426
= 1126 346
imp 425 1127
imp 319 1128
all 1129
+ 437 436
= 1131 213
imp 435 1132
imp 351 1133
all 1134
all 1135
spec 663 309 664
spec 1136 54 1137
spec 1130 304 1138
spec 1125 8 1139
mp 319 1140 409
mp 412 1141 540
mp 1092 1121 1142
= 242 1089
= 234 0
= 1087 697
imp 1145 1146
imp 696 1147
= 256 0
+ 54 256
= 1150 11
imp 1149 1151
imp 701 1152
all 1153
spec 711 242 712
spec 1154 573 1155
spec 1148 1089 1156
mp 694 1157 748
+ 314 576
+ 330 585
= 1160 1095
imp 583 1161
imp 414 1162
+ 344 595
= 1164 346
imp 593 1165
imp 414 1166
all 1167
+ 360 606
= 1169 213
imp 604 1170
imp 433 1171
all 1172
all 1173
+ 55 613
+ 1175 447
= 1176 213
imp 615 1177
imp 433 1178
all 1179
all 1180
all 1181
spec 463 313 476
spec 1182 575 1183
spec 1174 54 1184
spec 1168 310 1185
spec 1163 0 1186
mp 414 1187 482
mp 579 1188 691
= 241 314
+ 302 324
= 225 1191
+ 1191 0
= 234 1193
imp 183 1194
imp 1192 1195
= 255 8
= 256 11
imp 702 1198
imp 1197 1199
all 1200
= 277 8
+ 277 20
= 1203 11
imp 183 1204
imp 1202 1205
all 1206
all 1207
spec 190 241 231
spec 1208 8 1209
spec 1201 314 1210
spec 1196 576 1211
= 225 0
+ 54 2
+ 54 224
= 1215 0
= 2 803
= 224 0
= 1215 697
imp 1218 1219
imp 696 1220
= 254 0
+ 54 254
= 1223 11
imp 1222 1224
imp 701 1225
all 1226
spec 711 2 712
spec 1227 573 1228
spec 1221 803 1229
mp 694 1230 748
+ 803 931
+ 802 802
= 1233 802
+ 807 807
= 1235 807
+ 810 937
= 1237 810
imp 1236 1238
imp 414 1239
+ 815 815
= 1241 8
+ 818 947
= 1243 346
imp 1242 1244
imp 414 1245
all 1246
+ 824 824
= 1248 8
+ 827 958
= 1250 213
imp 1249 1251
imp 433 1252
all 1253
all 1254
+ 368 1
+ 353 1256
+ 1257 96
= 1258 8
+ 55 1257
+ 1260 447
= 1261 213
imp 1259 1262
imp 433 1263
all 1264
all 1265
all 1266
spec 463 802 476
spec 1267 802 1268
spec 1255 54 1269
spec 1247 802 1270
spec 1240 0 1271
mp 414 1272 482
+ 574 574
= 1274 574
+ 580 580
= 1276 580
+ 847 847
= 1278 847
imp 1277 1279
imp 487 1280
+ 590 590
= 1282 8
+ 852 852
= 1284 495
imp 1283 1285
imp 487 1286
all 1287
+ 601 601
= 1289 8
+ 858 858
= 1291 213
imp 1290 1292
imp 500 1293
all 1294
all 1295
+ 1256 96
= 1297 8
+ 51 1256
+ 1299 447
= 1300 213
imp 1298 1301
imp 500 1302
all 1303
all 1304
all 1305
spec 522 574 523
spec 1306 574 1307
spec 1296 1 1308
spec 1288 574 1309
spec 1281 8 1310
mp 487 1311 529
+ 670 670
= 1313 670
imp 487 1314
imp 487 1315
= 486 8
= 1313 495
imp 1317 1318
imp 487 1319
all 1320
= 1313 213
imp 1317 1322
imp 500 1323
all 1324
all 1325
+ 1 96
= 1327 8
+ 670 447
= 1329 213
imp 1328 1330
imp 500 1331
all 1332
all 1333
all 1334
spec 522 1 523
spec 1335 1 1336
spec 1326 1 1337
spec 1321 1 1338
spec 1316 20 1339
mp 487 1340 529
mp 487 1341 529
mp 1275 1312 1342
mp 1234 1273 1343
= 8 888
+ 888 0
= 224 1346
imp 1063 1347
imp 1345 1348
= 254 11
imp 1063 1350
imp 40 1351
all 1352
spec 190 0 231
spec 189 1 1354
spec 1353 803 1355
spec 1349 931 1356
mp 880 1357 921
= 1 802
= 1 718
imp 1063 1360
spec 199 1 721
spec 1361 802 1362
= 1 574
= 1 196
imp 1063 1365
spec 730 1 731
spec 1366 574 1367
= 1 1
= 1 727
imp 1063 1370
spec 740 1 741
spec 1371 1 1372
refl 1
law 1374
mp 1369 1373 1375
mp 1364 1368 1376
mp 1359 1363 1377
mp 1059 1358 1378
subst 1218 1232 803 1344 1379
mp 1217 1231 1380
subst 1216 804 314 879 1381
spec 193 2 231
subst 1213 1214 314 1382 1383
mp 1190 1212 1384
mp 693 1385 795
subst 1145 1159 1089 1189 1386
mp 1144 1158 1387
subst 1088 1090 306 1143 1388
spec 193 242 231
subst 1085 1086 306 1389 1390
mp 1060 1084 1391
mp 1059 1392 1378
subst 301 932 306 1058 1393
subst 301 306 292 930 1394
mp 298 299 1395
intro 1396
mp 253 296 1397
+ 259 0
= 1399 255
imp 1400 83
all 1401
imp 1402 83
+ 255 8
= 265 1404
imp 1405 83
all 1406
imp 1407 83
imp 166 1408
imp 1403 1409
+ 558 0
= 1411 277
imp 1412 83
all 1413
imp 1414 83
+ 560 0
+ 277 8
= 1416 1417
imp 1418 83
all 1419
imp 1420 83
imp 92 1421
imp 1415 1422
all 1423
s 203
+ 1425 0
= 1426 96
imp 1427 83
all 1428
imp 1429 83
+ 1425 20
+ 1431 0
= 1432 119
imp 1433 83
all 1434
imp 1435 83
imp 92 1436
imp 1430 1437
all 1438
all 1439
spec 128 9 231
spec 1440 241 1441
spec 1424 147 1442
spec 1410 8 1443
mp 229 1444 231
mp 174 1445 231
mp 249 1398 1446
mp 240 243 1447
intro 1448
mp 230 233 1449
intro 1450
+ 225 0
= 1452 20
imp 1453 83
all 1454
imp 1455 83
imp 1456 83
+ 255 0
= 1458 8
imp 1459 83
all 1460
imp 1461 83
imp 1462 83
= 10 255
imp 1464 83
all 1465
imp 1466 83
imp 1463 1467
spec 176 241 231
spec 1468 8 1469
mp 1457 1470 231
mp 229 1451 1471
intro 1472
intro 1473
intro 1474
gen 1475
gen 1476
gen 1477
intro 1478
v n7
* 1480 8
+ 1481 203
* 202 8
+ 1483 111
+ 1482 1484
= 1485 0
* 204 0
+ 1487 206
+ 1480 202
* 1489 8
+ 203 111
+ 1490 1491
= 1492 0
+ 70 206
* 96 8
+ 1495 1491
+ 1495 0
= 1496 1497
refl 1494
law 1499
subst 1498 206 8 231 1500
+ 64 1491
= 1492 1502
refl 1488
law 1504
subst 1503 204 20 231 1505
subst 1493 1494 213 1501 1506
* 0 203
* 0 202
+ 96 111
+ 1509 1510
+ 1508 1511
= 0 1492
+ 1508 1509
+ 1514 1510
* 8 202
* 8 1480
+ 1516 1517
+ 1518 0
+ 1517 0
+ 1516 1520
= 1519 1521
* 20 1480
+ 1523 8
+ 1524 0
+ 1523 11
= 1525 1526
all 1527
spec 26 1508 231
spec 1528 1509 1529
spec 1522 1510 1530
+ 1514 206
+ 1518 1491
= 1533 1519
+ 203 0
+ 0 203
= 1535 1536
spec 18 111 231
spec 1537 96 1538
refl 1532
law 1540
subst 1534 206 1510 1539 1541
+ 0 1491
= 1492 1543
= 1490 0
+ 203 202
* 1546 0
+ 202 1480
* 1548 8
= 1549 0
+ 210 208
+ 1483 1481
= 1552 0
+ 1508 208
+ 1516 1481
+ 1516 0
= 1555 1556
* 1480 0
* 0 1480
= 1558 1559
spec 66 202 231
spec 1560 0 1561
refl 1554
law 1563
subst 1557 208 1509 1562 1564
+ 0 1481
= 1552 1566
= 208 1509
spec 66 203 231
spec 1568 0 1569
refl 1551
law 1571
subst 1567 210 1508 1570 1572
subst 1553 1554 1514 1565 1573
* 1548 0
+ 208 1558
= 1575 1576
+ 1480 8
* 1578 0
+ 1558 59
= 1579 1580
all 1581
spec 80 203 231
spec 1582 202 1583
spec 1577 0 1584
subst 1550 1551 1514 1574 1585
= 1490 64
+ 1480 0
+ 0 1480
= 1588 1589
spec 18 202 231
spec 1590 203 1591
refl 1487
law 1593
subst 1587 204 1546 1592 1594
subst 1545 1547 1514 1586 1595
subst 1544 1487 1514 1596 1505
subst 1493 1532 1515 1542 1597
subst 1493 1515 1512 1531 1598
subst 1513 1488 1512 1599 1505
+ 1509 111
+ 1508 96
+ 1601 1602
+ 1517 203
+ 1516 111
+ 1604 1605
= 1606 0
+ 1508 1510
+ 1509 1608
+ 1517 1556
= 1610 1521
v n8
* 20 1612
+ 1613 11
+ 1613 0
+ 8 1615
= 1614 1616
all 1617
spec 37 1509 231
spec 1618 1508 1619
spec 1611 1510 1620
+ 111 1602
+ 1509 1622
+ 203 1605
+ 1517 1624
= 1625 1520
= 1624 0
+ 1508 206
+ 1516 1491
= 1629 1556
refl 1628
law 1631
subst 1630 206 1510 1539 1632
+ 203 1556
+ 1516 1535
= 1634 1635
+ 202 11
+ 202 0
+ 8 1638
= 1637 1639
all 1640
spec 37 111 231
spec 1641 1508 1642
spec 1636 96 1643
subst 1627 1628 1608 1633 1644
refl 1623
law 1646
subst 1626 1622 1608 1645 1647
+ 1604 0
+ 1517 1535
= 1649 1650
+ 1613 8
+ 1652 0
= 1653 1614
all 1654
spec 26 1509 231
spec 1655 111 1656
spec 1651 1602 1657
subst 1607 1623 1609 1648 1658
subst 1607 1609 1512 1621 1659
+ 1601 211
+ 1604 1484
= 1662 1649
+ 0 111
= 1484 1664
refl 211
law 1666
subst 1665 210 1508 1570 1667
refl 1661
law 1669
subst 1663 211 1602 1668 1670
+ 0 1484
= 1485 1672
= 1482 1536
refl 209
law 1675
subst 1674 208 1509 1562 1676
refl 212
law 1678
subst 1673 209 1601 1677 1679
subst 1486 1661 1603 1671 1680
subst 1486 1603 1512 1660 1681
subst 1486 1512 1488 1600 1682
subst 1486 1488 213 1507 1683
intro 1684
intro 1685
gen 1686
gen 1687
gen 1688
gen 1689
gen 1690
gen 1691
gen 1692
mp 223 1479 1693
intro 1694
+ 321 8
= 0 1696
= 1696 0
spec 6 0 231
= 1696 16
refl 196
law 1701
subst 1700 195 1 768 1702
subst 1698 5 0 1699 1703
subst 1697 196 0 1704 1702
subst 183 0 196 1705 231
intro 1706
gen 1707
gen 1708
gen 1709
mp 201 1695 1710
intro 1711
+ 0 54
spec 18 0 231
spec 17 54 1714
+ 8 54
= 0 1716
= 1716 0
= 225 147
refl 241
law 1720
subst 1719 2 0 892 1721
addS 0 1
law 1723
subst 1718 241 147 1722 1724
refl 1713
law 1726
subst 1717 1713 147 1725 1727
subst 547 1713 192 1715 1728
gen 1729
mp 194 1712 1730
intro 1731
= 206 0
+ 8 20
+ 20 96
= 1735 28
refl 1734
law 1737
subst 1736 20 0 231 1738
+ 0 96
= 206 1740
refl 184
law 1742
subst 1741 96 8 231 1743
subst 1733 1734 11 1739 1744
intro 1745
intro 1746
gen 1747
gen 1748
gen 1749
gen 1750
mp 191 1732 1751
intro 1752
imp 158 83
spec 176 0 231
spec 175 8 1755
mp 1754 1756 231
mp 166 231 1757
intro 1758
dne 1759
intro 1760
gen 1761
gen 1762
mp 181 1753 1763
intro 1764
= 0 8
imp 1766 83
spec 169 0 231
spec 168 8 1768
imp 105 83
= 11 96
imp 1771 83
all 1772
imp 1773 83
imp 1770 1774
spec 160 8 231
spec 1775 0 1776
mp 154 1777 231
mp 158 1769 1778
imp 183 105
spec 94 8 231
spec 1780 0 1781
refl 0
law 1783
subst 1766 0 8 231 1784
mp 88 1782 1785
mp 92 231 1786
intro 1787
mp 1767 1779 1788
intro 1789
gen 1790
gen 1791
mp 177 1765 1792
intro 1793
= 1399 20
imp 1795 83
all 1796
imp 1797 83
spec 152 0 231
mp 146 1799 231
= 1411 96
imp 1801 83
all 1802
imp 1803 83
spec 1802 0 231
+ 558 8
= 1806 0
= 0 96
= 0 117
refl 119
law 1810
subst 1809 119 20 231 1811
refl 20
law 1813
subst 1808 20 119 1812 1814
= 1806 112
= 0 20
refl 8
law 1818
subst 1817 8 147 231 1819
+ 54 1740
+ 96 147
+ 111 9
= 0 1823
= 1823 0
+ 96 192
+ 111 570
= 1827 0
+ 54 97
+ 111 8
+ 54 1830
= 1831 192
= 112 1664
spec 18 96 231
spec 1833 0 1834
refl 1829
law 1836
subst 1832 97 1740 1835 1837
+ 111 192
+ 54 112
= 1839 1840
+ 203 11
+ 8 1535
= 1842 1843
all 1844
spec 37 96 231
spec 1845 54 1846
spec 1841 0 1847
subst 1828 1829 1821 1838 1848
= 1823 112
refl 1822
law 1851
subst 1850 147 192 1729 1852
subst 1825 1826 1821 1849 1853
subst 1824 1822 1821 1854 1852
+ 506 0
+ 54 111
+ 1857 8
= 1858 0
+ 1857 0
= 1860 1840
+ 570 0
+ 54 11
= 1862 1863
all 1864
spec 26 54 231
spec 1865 96 1866
spec 1861 0 1867
subst 1859 1829 1821 1838 1868
= 1806 16
= 558 0
+ 96 54
spec 1833 54 1834
+ 111 54
= 0 1874
= 1874 0
+ 111 1
s 1877
= 1878 147
add0 96
law 1880
refl 277
law 1882
subst 1879 276 96 1881 1883
addS 96 1
law 1885
subst 1876 277 259 1884 1886
refl 1872
law 1888
subst 1875 1872 259 1887 1889
subst 1871 1872 506 1873 1890
refl 1399
law 1892
subst 1870 259 506 1891 1893
subst 1807 1856 1821 1869 1894
subst 1807 1821 1822 1855 1895
subst 1816 147 8 1820 1896
subst 1807 119 20 1815 1897
mp 1795 1805 1898
intro 1899
mp 1804 231 1900
intro 1901
gen 1902
mp 150 1800 1903
intro 1904
dne 1905
mp 1798 231 1906
intro 1907
= 96 97
subst 1766 0 1 231 1784
= 0 276
add0 20
law 1912
refl 254
law 1914
subst 1911 254 20 1913 1915
subst 1909 1 0 1910 1916
subst 702 28 8 231 1917
mp 40 231 1918
intro 1919
dne 1920
mp 1798 231 1921
intro 1922
mp 146 1908 1923
intro 1924
dne 1925
mp 1798 231 1926
intro 1927
gen 1928
mp 91 231 1929
intro 1930
dne 1931
intro 1932
intro 1933
gen 1934
gen 1935
mp 170 1794 1936
intro 1937
= 11 130
imp 1939 83
all 1940
imp 1941 83
imp 178 1942
all 1943
imp 160 1944
all 1945
imp 86 83
= 11 1
imp 1948 83
all 1949
imp 1950 83
imp 1947 1951
all 1952
ind 160
spec 86 0 231
mp 86 231 1955
intro 1956
dne 1957
intro 1958
gen 1959
mp 1953 1954 1960
= 28 259
imp 1962 83
all 1963
imp 1964 83
= 11 558
imp 1966 83
all 1967
imp 1968 83
spec 137 0 231
spec 136 20 1970
= 112 8
imp 1972 83
all 1973
imp 1974 83
imp 1975 83
= 11 111
imp 1977 83
all 1978
imp 1979 83
imp 1976 1980
spec 1981 0 231
= 1411 8
imp 1983 83
all 1984
imp 1985 83
= 1411 9
imp 1987 83
all 1988
imp 1989 83
imp 1975 1990
spec 137 20 231
spec 1991 0 1992
mp 105 1993 231
subst 1986 147 8 1820 1994
mp 1798 231 1995
intro 1996
mp 1770 1982 1997
mp 1774 1971 1998
subst 1969 147 8 1820 1999
mp 1965 231 2000
intro 2001
gen 2002
mp 150 1800 2003
intro 2004
dne 2005
mp 1942 231 2006
intro 2007
= 11 259
imp 2009 83
all 2010
imp 2011 83
spec 86 9 231
subst 2012 1 0 1910 2013
mp 1942 231 2014
intro 2015
mp 146 2008 2016
intro 2017
dne 2018
intro 2019
gen 2020
intro 2021
gen 2022
mp 1946 1961 2023
mp 161 1938 2024
intro 2025
= 147 1
imp 2027 83
= 9 147
imp 2029 83
all 2030
imp 2031 83
imp 2028 2032
imp 152 2033
all 2034
imp 1369 83
= 1 147
imp 2037 83
all 2038
imp 2039 83
imp 2036 2040
ind 152
mp 1369 231 1375
intro 2043
dne 2044
intro 2045
mp 2041 2042 2046
= 147 147
spec 2030 0 231
refl 147
law 2050
mp 2048 2049 2051
intro 2052
intro 2053
intro 2054
gen 2055
mp 2035 2047 2056
mp 153 2026 2057
intro 2058
nz 0
law 2060
+ 8 147
= 2062 224
+ 0 9
= 2064 2
= 9 1
imp 2065 2066
+ 0 130
= 2068 16
= 130 8
imp 2069 2070
all 2071
spec 49 147 231
spec 2072 1 2073
spec 2067 8 2074
+ 20 9
= 2076 0
+ 130 8
= 2078 0
= 0 254
refl 224
law 2081
subst 2080 224 8 760 2082
subst 2079 8 224 2083 231
+ 54 16
= 0 2078
+ 571 8
= 2087 0
+ 54 21
= 2089 192
= 28 45
spec 18 8 231
spec 2091 0 2092
refl 1863
law 2094
subst 2090 11 16 2093 2095
+ 571 0
+ 54 28
= 2097 2098
spec 1865 8 1866
spec 2099 0 2100
subst 2088 1863 2085 2096 2101
= 2078 16
spec 2091 54 2092
+ 20 54
= 0 2105
= 2105 0
= 255 147
refl 225
law 2109
subst 2108 224 8 760 2110
addS 8 1
law 2112
subst 2107 225 9 2111 2113
refl 1716
law 2115
subst 2106 1716 9 2114 2116
subst 553 1716 570 2104 2117
refl 10
law 2119
subst 2103 9 570 2118 2120
subst 2079 1862 2085 2102 2121
subst 2086 10 2085 2122 2120
+ 8 192
+ 20 570
= 2125 0
+ 20 192
= 2127 2098
+ 96 11
+ 8 97
= 2129 2130
all 2131
spec 37 8 231
spec 2132 54 2133
spec 2128 0 2134
subst 2126 1863 2085 2096 2135
= 2076 28
refl 2062
law 2138
subst 2137 147 192 1729 2139
subst 2077 2124 2085 2136 2140
subst 2077 2085 10 2123 2141
subst 2077 10 224 2084 2142
mp 2063 2075 2143
mp 2027 2061 2144
mp 83 231 2145
intro 2146
gen 2147
mp 141 231 2148
intro 2149
dne 2150
intro 2151
gen 2152
mp 144 2059 2153
intro 2154
= 1399 130
imp 2156 83
all 2157
imp 2158 83
spec 2157 0 231
+ 259 8
= 2161 147
= 0 119
refl 28
law 2164
subst 2163 28 8 231 2165
subst 1817 8 28 2166 1819
= 2161 0
+ 54 45
s 28
s 119
= 0 2171
= 2171 0
+ 45 54
+ 8 96
+ 2175 54
= 2176 0
+ 0 571
= 2124 1863
spec 37 0 231
spec 36 54 2180
spec 2179 20 2181
+ 0 2105
+ 8 1872
= 2184 11
= 97 1740
spec 18 20 231
spec 2186 54 2187
refl 2183
law 2189
subst 2185 2105 571 2188 2190
+ 2175 0
= 2192 2130
spec 26 0 231
spec 25 20 2194
spec 2193 54 2195
subst 2177 2183 2178 2191 2196
subst 2177 2178 2169 2182 2197
s 45
= 0 2176
+ 45 1
s 2201
+ 2175 1
s 2203
= 2204 147
add0 45
law 2206
refl 2202
law 2208
subst 2205 2201 45 2207 2209
addS 45 1
law 2211
subst 2177 2202 2199 2210 2212
refl 2174
law 2214
subst 2200 2174 2199 2213 2215
= 2171 147
spec 2186 0 2187
refl 2170
law 2219
subst 2217 28 45 2218 2220
subst 2173 2199 2174 2216 2221
subst 2173 2174 2169 2198 2222
subst 2172 2170 2169 2223 2220
+ 506 8
= 2225 0
+ 54 119
= 2227 192
refl 2098
law 2229
subst 2228 28 45 2218 2230
= 1856 1829
spec 1865 20 1866
spec 2232 0 2233
subst 2226 2098 2169 2231 2234
= 2161 16
= 259 0
= 0 1872
= 1872 0
= 277 147
refl 255
law 2241
subst 2240 254 20 1913 2242
addS 20 1
law 2244
subst 2239 255 130 2243 2245
refl 2105
law 2247
subst 2238 2105 130 2246 2248
subst 2237 2105 571 2188 2249
refl 131
law 2251
subst 2236 130 571 2250 2252
subst 2168 2097 2169 2235 2253
subst 2168 2169 2170 2224 2254
subst 2162 28 8 2167 2255
mp 132 2160 2256
intro 2257
mp 2159 231 2258
intro 2259
gen 2260
mp 91 231 2261
intro 2262
dne 2263
intro 2264
gen 2265
gen 2266
mp 138 2155 2267
intro 2268
+ 203 96
+ 2270 0
= 2271 117
imp 2272 83
all 2273
imp 2274 83
+ 202 111
+ 2276 0
= 2277 2270
imp 2278 83
all 2279
imp 2280 83
+ 2270 11
= 2282 117
spec 2279 11 231
+ 2276 21
= 2285 1740
+ 203 8
= 0 203
+ 202 20
= 0 2289
refl 2287
law 2291
subst 2290 2287 111 231 2292
refl 111
law 2294
subst 2288 111 2287 2293 2295
+ 2289 0
= 2285 2297
= 0 1830
refl 97
law 2300
subst 2299 97 20 231 2301
subst 1808 20 97 2302 1814
= 2285 0
+ 96 203
+ 8 2305
+ 0 2306
+ 2287 97
+ 2289 1830
= 0 2309
= 2309 0
+ 8 203
+ 2312 1740
+ 20 202
+ 8 111
+ 2314 2315
= 2316 0
+ 0 2305
+ 8 2318
spec 2132 0 2133
spec 35 2305 2320
+ 203 1740
+ 8 2322
+ 202 2315
+ 20 2324
= 2325 28
= 2324 0
+ 0 2270
+ 8 2276
= 2329 11
+ 0 202
= 1638 2331
spec 18 203 231
spec 2332 96 2333
refl 2328
law 2335
subst 2330 2270 2305 2334 2336
+ 1480 11
+ 8 1588
= 2338 2339
all 2340
spec 37 203 231
spec 2341 0 2342
spec 1640 96 2343
subst 2327 2328 2318 2337 2344
refl 2323
law 2346
subst 2326 2322 2318 2345 2347
+ 2314 0
+ 20 1638
= 2349 2350
+ 119 0
= 2352 2129
all 2353
spec 26 8 231
spec 2354 203 2355
spec 2351 1740 2356
subst 2317 2323 2319 2348 2357
subst 2317 2319 2307 2321 2358
+ 2312 97
+ 2314 1830
= 2361 2349
refl 2360
law 2363
subst 2362 97 1740 1835 2364
+ 0 1830
= 2309 2366
spec 2332 8 2333
refl 2308
law 2369
subst 2367 2287 2312 2368 2370
subst 2311 2360 2313 2365 2371
subst 2311 2313 2307 2359 2372
subst 2310 2308 2307 2373 2370
+ 2305 16
+ 111 202
+ 2376 1734
= 2377 0
+ 0 2312
+ 96 2379
+ 8 2314
+ 111 2381
= 2382 0
+ 96 2312
+ 0 2384
+ 111 2314
+ 8 2386
= 2387 11
+ 111 28
+ 20 112
= 2389 2390
spec 1845 8 1846
spec 2391 203 2392
refl 2385
law 2394
subst 2388 2384 2306 2393 2395
+ 111 11
+ 8 112
= 2397 2398
spec 1845 0 1846
spec 2399 2312 2400
subst 2383 2385 2307 2396 2401
+ 203 16
+ 96 2403
+ 202 1734
+ 111 2405
= 2406 112
= 2405 0
+ 0 2287
+ 8 2289
= 2410 11
refl 2409
law 2412
subst 2411 2287 2312 2368 2413
spec 1640 8 2343
subst 2408 2409 2379 2414 2415
refl 2404
law 2417
subst 2407 2403 2379 2416 2418
+ 2376 0
+ 111 1638
= 2420 2421
+ 2287 0
= 2423 1842
all 2424
spec 26 96 231
spec 2425 203 2426
spec 2422 16 2427
subst 2378 2404 2380 2419 2428
subst 2378 2380 2307 2402 2429
+ 2305 11
+ 2376 21
= 2432 2420
refl 2431
law 2434
subst 2433 11 16 2093 2435
+ 0 21
= 2285 2437
refl 2282
law 2439
subst 2438 2270 2305 2334 2440
subst 2304 2431 2375 2436 2441
subst 2304 2375 2307 2430 2442
subst 2304 2307 2308 2374 2443
subst 2298 97 20 2303 2444
subst 2286 2287 111 2296 2445
mp 2283 2284 2446
intro 2447
mp 2281 231 2448
intro 2449
gen 2450
mp 100 231 2451
intro 2452
dne 2453
mp 2275 231 2454
intro 2455
gen 2456
mp 115 231 2457
intro 2458
dne 2459
intro 2460
intro 2461
gen 2462
gen 2463
gen 2464
gen 2465
mp 129 2269 2466
intro 2467
= 112 20
imp 2469 83
all 2470
imp 2471 83
= 1535 96
imp 2473 83
all 2474
imp 2475 83
= 2397 20
spec 2474 11 231
+ 203 21
= 2479 0
= 2479 16
= 0 111
+ 203 20
= 0 2483
refl 1830
law 2485
subst 2484 1830 96 231 2486
refl 96
law 2488
subst 2482 96 1830 2487 2489
+ 0 2315
+ 1830 0
+ 2483 8
= 0 2493
= 2493 0
+ 2315 0
+ 20 203
+ 2497 8
= 2498 0
+ 8 1664
spec 35 111 2320
+ 20 2287
= 2502 28
spec 1537 0 1538
refl 2398
law 2505
subst 2503 112 1664 2504 2506
+ 2497 0
+ 20 1535
= 2508 2509
spec 2354 111 2355
spec 2510 0 2511
subst 2499 2398 2500 2507 2512
subst 2499 2500 2491 2501 2513
= 2493 16
spec 1537 8 1538
refl 2492
law 2517
subst 2515 1830 2315 2516 2518
subst 2495 2496 2491 2514 2519
subst 2494 2492 2491 2520 2518
+ 111 16
+ 203 1734
= 2523 0
+ 8 2483
= 2525 11
refl 2366
law 2527
subst 2526 1830 2315 2516 2528
spec 1641 0 1642
spec 1844 8 2530
subst 2524 2366 2491 2529 2531
= 2479 1535
refl 2397
law 2534
subst 2533 11 16 2093 2535
subst 2480 2522 2491 2532 2536
subst 2480 2491 2492 2521 2537
subst 2481 1830 96 2490 2538
subst 2480 97 20 2303 2539
mp 2477 2478 2540
intro 2541
mp 2476 231 2542
intro 2543
gen 2544
mp 100 231 2545
intro 2546
dne 2547
mp 2472 231 2548
intro 2549
gen 2550
mp 100 231 2551
intro 2552
dne 2553
intro 2554
intro 2555
gen 2556
gen 2557
gen 2558
mp 110 2468 2559
intro 2560
spec 90 1 231
subst 1222 8 0 231 760
mp 1218 2562 2563
intro 2564
intro 2565
gen 2566
gen 2567
mp 95 2561 2568
intro 2569
spec 84 0 231
mp 6 2571 1699
intro 2572
gen 2573
mp 87 2570 2574
intro 2575
* 184 8
= 2577 0
* 0 21
* 8 184
= 2580 0
* 0 20
+ 2582 64
* 8 96
* 8 20
+ 2584 2585
= 2586 0
+ 70 64
+ 1495 2585
= 2589 1497
spec 66 0 231
spec 65 8 2591
refl 2588
law 2593
subst 2590 64 59 2592 2594
+ 0 2585
= 2586 2596
spec 65 20 2591
refl 2583
law 2599
subst 2597 2582 70 2598 2600
subst 2587 2588 77 2595 2601
* 8 97
+ 2584 59
= 2603 2604
spec 74 0 231
spec 73 20 2606
spec 2605 8 2607
subst 2581 2583 77 2602 2608
* 184 0
* 0 184
= 2610 2611
spec 66 21 231
spec 2612 0 2613
subst 2578 2579 77 2609 2614
gen 2615
gen 2616
gen 2617
mp 81 2576 2618
intro 2619
* 20 2062
* 20 147
+ 69 2622
= 2621 2623
imp 72 2624
all 2625
* 8 2
* 8 1
+ 59 2628
= 2627 2629
ind 72
* 20 224
= 2632 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2636 2637
* 20 1
= 0 2639
mul0 8
law 2641
refl 2628
law 2643
subst 2640 2628 1 2642 2644
refl 2635
law 2646
subst 2638 1 2628 2645 2647
= 0 2636
add0 59
law 2650
subst 2649 2635 59 2651 2647
subst 2634 2635 2629 2648 2652
= 2632 70
refl 2627
law 2655
subst 2654 2 0 892 2656
subst 2633 59 2629 2653 2657
mp 2630 2631 2658
* 96 2076
= 2660 0
* 20 12
s 21
* 96 2663
= 2664 0
+ 68 20
* 96 21
+ 2667 96
= 2668 0
+ 71 20
* 96 20
+ 2671 1495
+ 2672 96
= 2673 0
+ 70 20
+ 69 2675
+ 1495 96
+ 2671 2677
+ 2671 0
= 2678 2679
* 96 9
= 0 2681
mulS 20 0
law 2683
refl 2622
law 2685
subst 2682 2622 2675 2684 2686
refl 2676
law 2688
subst 2680 2675 2622 2687 2689
+ 2672 0
+ 2671 1497
= 2691 2692
* 111 96
+ 2694 8
+ 2695 0
+ 2694 11
= 2696 2697
all 2698
spec 26 69 231
spec 2699 70 2700
spec 2693 20 2701
subst 2674 2676 2623 2690 2702
= 2668 1740
refl 2666
law 2705
subst 2704 68 71 231 2706
subst 2669 2670 2623 2703 2707
mulS 20 11
law 2709
subst 2665 2666 2623 2708 2710
* 96 0
= 2660 2712
addS 8 0
law 2714
refl 2621
law 2716
subst 2713 2062 12 2715 2717
subst 2661 2662 2623 2711 2718
intro 2719
gen 2720
mp 2626 2659 2721
gen 2722
gen 2723
mp 75 2620 2724
intro 2725
* 8 147
* 147 8
= 2727 2728
imp 65 2729
all 2730
* 0 1
= 2732 51
ind 65
= 2628 0
= 0 312
refl 51
law 2737
subst 2736 51 1 789 2738
mul0 0
law 2740
subst 2735 1 51 2739 2741
mp 2733 2734 2742
* 20 9
= 2744 0
+ 59 8
+ 69 20
= 2747 0
+ 64 8
* 9 20
= 0 2750
spec 62 0 231
spec 61 8 2752
refl 2728
law 2754
subst 2751 2728 2749 2753 2755
= 2747 45
refl 2746
law 2758
subst 2757 59 64 231 2759
subst 2748 2749 2728 2756 2760
mulS 8 0
law 2762
subst 2745 2746 2728 2761 2763
intro 2764
gen 2765
mp 2731 2743 2766
gen 2767
mp 67 2726 2768
intro 2769
* 9 147
+ 2727 147
= 2771 2772
imp 61 2773
all 2774
* 147 1
+ 2732 1
= 2776 2777
ind 61
* 9 1
= 2780 0
+ 2628 1
= 0 2782
add0 2732
law 2784
refl 2777
law 2786
subst 2783 2777 2732 2785 2787
= 0 2628
refl 2732
law 2790
subst 2789 2732 1 2741 2791
subst 1063 2732 2777 2788 2792
mul0 147
law 2794
subst 2781 1 2777 2793 2795
mp 2778 2779 2796
* 130 9
= 2798 0
+ 58 9
* 130 8
+ 2801 130
= 2802 0
+ 60 9
+ 69 8
+ 2805 130
= 2806 0
+ 60 8
s 2808
+ 2805 20
s 2810
= 2811 0
+ 2746 0
s 2813
+ 2747 8
s 2815
= 2816 0
+ 2746 147
+ 2747 9
= 2819 2064
= 0 2744
refl 2727
law 2822
subst 2821 2727 2746 2763 2823
refl 2818
law 2825
subst 2820 2746 2727 2824 2826
= 0 2819
addS 2746 0
law 2829
subst 2828 2818 2814 2830 2826
subst 2817 2818 2772 2827 2831
= 2811 147
+ 2805 0
+ 2637 8
= 2834 2835
+ 2671 8
+ 2837 0
+ 2679 8
= 2838 2839
all 2840
spec 32 59 231
spec 2841 0 2842
spec 2836 8 2843
refl 2809
law 2845
subst 2833 2808 2813 2844 2846
subst 2812 2814 2772 2832 2847
addS 60 8
law 2849
subst 2807 2809 2772 2848 2850
= 2802 2068
refl 2800
law 2853
subst 2852 58 60 231 2854
subst 2803 2804 2772 2851 2855
mulS 9 0
law 2857
subst 2799 2800 2772 2856 2858
intro 2859
gen 2860
mp 2775 2797 2861
gen 2862
mp 63 2770 2863
intro 2864
* 54 147
= 2866 147
imp 56 2867
all 2868
* 54 1
= 2870 1
ind 56
mul0 54
law 2873
mp 2871 2872 2874
* 54 9
= 2876 0
+ 55 54
+ 302 54
= 2879 0
+ 55 1
s 2881
+ 302 1
s 2883
= 2884 0
s 55
s 302
= 2887 147
refl 2886
law 2889
subst 2888 55 0 231 2890
= 2884 147
add0 55
law 2893
refl 2882
law 2895
subst 2892 2881 55 2894 2896
subst 2885 2886 147 2891 2897
addS 55 1
law 2899
subst 2880 2882 147 2898 2900
mulS 54 0
law 2902
subst 2877 2878 147 2901 2903
intro 2904
gen 2905
mp 2869 2875 2906
mp 57 2865 2907
intro 2908
* 1 147
= 2910 1
imp 52 2911
all 2912
* 1 1
= 2914 1
ind 52
mul0 1
law 2917
mp 2915 2916 2918
* 1 9
= 2920 0
+ 312 1
= 2922 0
add0 51
law 2924
subst 2923 51 1 231 2925
mulS 1 0
law 2927
subst 2921 670 1 2926 2928
intro 2929
gen 2930
mp 2913 2919 2931
mp 53 2909 2932
intro 2933
= 97 28
= 96 20
imp 2935 2936
= 112 11
= 111 8
imp 2938 2939
all 2940
spec 43 20 231
spec 2941 8 2942
spec 2937 0 2943
= 119 0
= 2175 0
spec 17 8 1714
subst 2946 16 11 2947 231
subst 2945 45 11 2948 2218
mp 39 2944 2949
intro 2950
gen 2951
gen 2952
gen 2953
mp 50 2934 2954
intro 2955
+ 20 147
= 2957 2062
imp 2958 40
imp 41 2959
all 2960
= 224 2
imp 2962 88
ind 41
subst 1222 2 0 892 231
subst 183 224 0 2965 2083
intro 2966
mp 2963 2964 2967
= 2170 12
inj 28 11
law 2970
+ 96 9
= 2972 0
subst 2973 2062 12 2715 231
= 0 2972
addS 20 0
law 2976
refl 2957
law 2978
subst 2975 2957 2170 2977 2979
subst 2173 2957 12 2974 2980
mp 2969 2971 2981
mp 39 231 2982
intro 2983
intro 2984
gen 2985
mp 2961 2968 2986
gen 2987
gen 2988
mp 44 2956 2989
intro 2990
+ 96 21
= 2992 0
+ 184 8
= 2994 0
+ 1734 0
+ 1735 0
+ 20 97
= 2997 2998
spec 2354 20 2355
spec 2999 0 3000
= 2994 16
spec 2186 8 2187
refl 22
law 3004
subst 3002 21 1734 3003 3005
subst 2995 2996 34 3001 3006
= 0 2994
+ 184 0
+ 96 28
= 3009 3010
= 2492 2397
all 3012
spec 26 20 231
spec 3013 8 3014
spec 3011 0 3015
subst 3008 22 23 3016 3005
subst 2993 22 34 3007 3017
gen 3018
gen 3019
gen 3020
mp 38 2991 3021
intro 3022
+ 20 16
+ 119 20
= 0 3025
spec 3013 0 3014
spec 2353 8 3027
refl 29
law 3029
subst 3026 29 3024 3028 3030
= 2992 97
refl 23
law 3033
subst 3032 11 16 2093 3034
subst 2993 3024 29 3031 3035
subst 2995 23 29 3036 3016
gen 3037
gen 3038
gen 3039
mp 33 3023 3040
intro 3041
+ 21 147
+ 20 2062
= 3043 3044
imp 24 3045
all 3046
+ 11 1
+ 8 2
= 3048 3049
ind 24
+ 21 1
= 3052 0
= 21 28
= 0 224
refl 2
law 3056
subst 3055 2 0 892 3057
refl 11
law 3059
subst 3054 0 2 3058 3060
add0 11
law 3062
subst 3053 11 3049 3061 3063
mp 3050 3051 3064
+ 184 9
= 3066 0
s 22
s 2994
= 3069 0
s 23
s 2992
= 3072 0
+ 20 12
+ 96 2663
= 3075 97
= 0 2076
subst 3077 2062 12 2715 2139
refl 3074
law 3079
subst 3076 12 2062 3078 3080
= 0 3075
addS 20 11
law 3083
subst 3082 3074 3071 3084 3080
subst 3073 3074 3044 3081 3085
= 3069 147
refl 3068
law 3088
subst 3087 22 23 231 3089
subst 3070 3071 3044 3086 3090
addS 21 0
law 3092
subst 3067 3068 3044 3091 3093
intro 3094
gen 3095
mp 3047 3065 3096
gen 3097
gen 3098
mp 27 3042 3099
intro 3100
+ 147 8
= 2062 3102
imp 17 3103
all 3104
= 2 5
ind 17
= 0 753
refl 5
law 3109
subst 3108 5 0 1699 3110
subst 1218 0 5 3111 892
mp 3106 3107 3112
= 2663 0
s 16
+ 9 20
= 0 3116
spec 14 0 231
spec 13 8 3118
refl 3102
law 3120
subst 3117 3102 3115 3119 3121
= 2663 147
refl 12
law 3124
subst 3123 11 16 231 3125
subst 3114 3115 3102 3122 3126
subst 2077 12 3102 3127 2715
intro 3128
gen 3129
mp 3105 3113 3130
gen 3131
mp 19 3101 3132
intro 3133
s 2062
= 292 3135
imp 13 3136
all 3137
+ 147 1
= 3139 241
ind 13
+ 9 1
= 3142 0
subst 2029 0 2 3058 2051
add0 147
law 3145
subst 3143 147 241 3144 3146
mp 3140 3141 3147
s 10
s 2078
= 3150 0
s 12
s 2663
= 3153 147
refl 3152
law 3155
subst 3154 12 2062 3078 3156
= 3150 147
refl 3149
law 3159
subst 3158 10 12 231 3160
subst 3151 3152 3135 3157 3161
addS 9 0
law 3163
subst 308 3149 3135 3162 3164
intro 3165
gen 3166
mp 3138 3148 3167
gen 3168
mp 15 3134 3169
intro 3170
+ 1 147
= 3172 147
imp 6 3173
all 3174
ind 6
mp 487 3176 766
+ 1 9
= 3178 0
s 5
s 753
= 3181 147
refl 3180
law 3183
subst 3182 5 0 231 3184
addS 1 0
law 3186
subst 3179 3180 147 3185 3187
intro 3188
gen 3189
mp 3175 3177 3190
mp 7 3171 3191
intro 3192
gen 892
mp 4 3193 3194"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (n2 + 0)) + n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ (n2 + 0)) + n3) = n1)) → False) → (∃ n3 : Nat, ((n1 + n3) = n2)))))))) :=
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
