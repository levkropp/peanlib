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
  peanis_table% "v n1
s 0
v n2
= 1 2
s 2
v n0
+ 4 5
v n4
= 6 7
bot
imp 8 9
all 10
imp 11 9
= 5 0
imp 12 13
+ 7 5
= 15 2
imp 16 9
all 17
imp 18 9
= 5 1
imp 19 20
imp 21 9
imp 14 22
imp 23 9
v n3
+ 25 5
= 26 7
imp 27 9
all 28
imp 29 9
imp 30 13
imp 24 31
imp 3 32
all 33
all 34
all 35
all 36"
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
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
= 131 111
imp 220 83
all 221
imp 222 83
= 0 8
imp 223 224
= 112 20
imp 226 83
all 227
imp 228 83
= 0 9
imp 229 230
hyp
intro 232
= 97 111
imp 234 83
all 235
imp 236 83
= 9 20
= 147 96
= 112 199
imp 240 83
all 241
imp 242 83
= 10 199
imp 244 83
all 245
imp 246 83
imp 243 247
imp 239 248
= 147 8
= 28 198
imp 251 83
all 252
imp 253 83
= 10 198
imp 255 83
all 256
imp 257 83
imp 254 258
imp 250 259
all 260
= 28 96
imp 262 83
all 263
imp 264 83
= 10 96
imp 266 83
all 267
imp 268 83
imp 265 269
imp 250 270
all 271
all 272
imp 105 83
= 112 8
imp 275 83
all 276
imp 277 83
imp 278 83
= 10 111
imp 280 83
all 281
imp 282 83
imp 279 283
spec 176 20 232
spec 284 0 285
+ 20 96
+ 287 8
s 288
+ 289 0
= 290 288
imp 291 83
all 292
imp 293 83
+ 8 20
+ 295 0
spec 143 296 232
+ 9 20
+ 298 96
+ 299 0
= 300 288
imp 301 83
all 302
imp 303 83
= 290 299
imp 305 83
all 306
imp 307 83
+ 96 111
+ 309 20
s 310
+ 311 0
+ 130 96
+ 313 111
= 312 314
imp 315 83
all 316
imp 317 83
+ 314 0
= 319 8
imp 320 83
all 321
imp 322 83
= 312 8
imp 324 83
all 325
imp 326 83
imp 323 327
imp 318 328
+ 111 199
+ 330 96
s 331
+ 332 0
= 333 20
imp 334 83
all 335
imp 336 83
= 333 8
imp 338 83
all 339
imp 340 83
imp 92 341
imp 337 342
all 343
+ 147 8
+ 345 20
s 296
spec 109 347 232
spec 344 346 348
spec 329 296 349
+ 347 1
= 351 346
spec 306 1 232
+ 289 1
= 354 0
* 54 8
* 54 20
+ 357 54
+ 356 358
+ 55 359
= 0 299
= 299 0
+ 191 54
+ 356 363
+ 55 364
* 1 8
+ 357 1
+ 366 367
+ 51 368
+ 365 369
+ 364 368
= 371 359
+ 54 1
= 373 54
* 1 96
+ 375 54
+ 357 376
* 54 96
+ 378 1
+ 191 379
+ 377 380
+ 378 54
+ 357 382
= 381 383
+ 55 377
+ 51 380
+ 385 386
+ 55 383
= 387 388
imp 384 389
imp 374 390
* 1 111
+ 392 54
+ 378 393
* 54 111
+ 395 1
+ 375 396
+ 394 397
= 398 8
+ 55 394
+ 51 397
+ 400 401
+ 55 8
= 402 403
imp 399 404
imp 374 405
all 406
= 373 20
* 1 199
+ 409 54
+ 395 410
* 54 199
+ 412 1
+ 392 413
+ 411 414
= 415 8
+ 55 411
+ 51 414
+ 417 418
= 419 209
imp 416 420
imp 408 421
all 422
all 423
* 1 198
+ 425 54
+ 412 426
+ 427 96
= 428 8
+ 55 427
+ 51 96
+ 430 431
= 432 209
imp 429 433
imp 408 434
all 435
all 436
all 437
+ 55 111
+ 439 431
= 440 209
imp 203 441
imp 408 442
all 443
all 444
all 445
all 446
+ 54 199
= 448 20
+ 439 207
= 450 209
imp 203 451
imp 449 452
all 453
all 454
all 455
all 456
all 457
spec 218 54 232
spec 458 1 459
spec 447 364 460
spec 438 368 461
spec 424 54 462
spec 407 359 463
spec 391 0 464
spec 3 54 232
mp 374 465 466
+ 363 367
= 468 358
+ 376 379
= 470 382
+ 55 376
+ 51 379
+ 472 473
+ 55 382
= 474 475
imp 471 476
imp 374 477
+ 393 396
= 479 8
+ 55 393
+ 51 396
+ 481 482
= 483 403
imp 480 484
imp 374 485
all 486
+ 410 413
= 488 8
+ 55 410
+ 51 413
+ 490 491
= 492 209
imp 489 493
imp 408 494
all 495
all 496
+ 426 96
= 498 8
+ 55 426
+ 500 431
= 501 209
imp 499 502
imp 408 503
all 504
all 505
all 506
spec 447 363 460
spec 507 367 508
spec 497 54 509
spec 487 358 510
spec 478 8 511
mp 374 512 466
+ 1 54
= 514 54
+ 51 54
+ 55 1
+ 516 517
+ 55 54
= 518 519
imp 374 520
imp 515 521
= 373 8
= 518 403
imp 523 524
imp 515 525
all 526
= 514 20
= 518 209
imp 523 529
imp 528 530
all 531
all 532
+ 54 96
= 534 8
+ 55 96
+ 516 536
= 537 209
imp 535 538
imp 528 539
all 540
all 541
all 542
+ 51 111
+ 544 536
= 545 209
imp 203 546
imp 528 547
all 548
all 549
all 550
all 551
+ 1 199
= 553 20
+ 544 207
= 555 209
imp 203 556
imp 554 557
all 558
all 559
all 560
all 561
all 562
spec 218 1 232
spec 563 54 564
spec 552 54 565
spec 543 1 566
spec 533 54 567
spec 527 54 568
spec 522 20 569
spec 6 54 232
mp 515 570 571
mp 374 572 466
mp 469 513 573
mp 372 467 574
= 20 369
= 345 365
+ 356 377
= 298 578
= 96 0
+ 578 0
= 299 581
imp 580 582
imp 579 583
= 313 8
= 111 0
= 314 11
imp 586 587
imp 585 588
all 589
s 96
+ 591 111
= 592 8
+ 592 20
= 594 11
imp 179 595
imp 593 596
all 597
all 598
spec 186 345 232
spec 599 20 600
spec 590 365 601
spec 584 369 602
= 298 0
+ 366 363
+ 55 605
+ 191 1
+ 356 607
+ 51 608
+ 606 609
+ 605 608
= 611 364
+ 191 376
+ 375 1
+ 357 614
+ 613 615
= 616 377
+ 55 613
+ 51 615
+ 618 619
= 620 385
imp 617 621
imp 374 622
+ 375 393
+ 392 1
+ 378 625
+ 624 626
= 627 8
+ 55 624
+ 51 626
+ 629 630
= 631 403
imp 628 632
imp 374 633
all 634
+ 392 410
+ 409 1
+ 395 637
+ 636 638
= 639 8
+ 55 636
+ 51 638
+ 641 642
= 643 209
imp 640 644
imp 408 645
all 646
all 647
+ 409 426
+ 649 96
= 650 8
+ 55 649
+ 652 431
= 653 209
imp 651 654
imp 408 655
all 656
all 657
all 658
spec 447 605 460
spec 659 608 660
spec 648 54 661
spec 635 364 662
spec 623 0 663
mp 374 664 466
+ 363 607
= 666 363
+ 376 614
= 668 376
+ 51 376
+ 55 614
+ 670 671
= 672 472
imp 669 673
imp 515 674
+ 393 625
= 676 8
+ 51 393
+ 55 625
+ 678 679
= 680 403
imp 677 681
imp 515 682
all 683
+ 410 637
= 685 8
+ 51 410
+ 55 637
+ 687 688
= 689 209
imp 686 690
imp 528 691
all 692
all 693
+ 51 426
+ 695 536
= 696 209
imp 499 697
imp 528 698
all 699
all 700
all 701
spec 552 363 565
spec 702 607 703
spec 694 54 704
spec 684 363 705
spec 675 8 706
mp 515 707 571
+ 1 1
= 709 1
+ 51 1
+ 516 711
= 712 516
imp 374 713
imp 710 714
+ 51 8
= 712 716
imp 523 717
imp 710 718
all 719
= 709 20
= 712 209
imp 523 722
imp 721 723
all 724
all 725
+ 516 431
= 727 209
imp 535 728
imp 721 729
all 730
all 731
all 732
+ 544 431
= 734 209
imp 203 735
imp 721 736
all 737
all 738
all 739
all 740
spec 563 1 564
spec 741 54 742
spec 733 1 743
spec 726 1 744
spec 720 54 745
spec 715 20 746
spec 3 1 232
mp 710 747 748
mp 374 749 466
mp 667 708 750
mp 612 665 751
= 8 609
= 147 606
+ 356 613
= 9 755
+ 755 0
= 298 757
imp 179 758
imp 756 759
= 130 8
= 313 11
imp 580 762
imp 761 763
all 764
= 591 8
+ 591 20
= 767 11
imp 179 768
imp 766 769
all 770
all 771
spec 186 147 232
spec 772 8 773
spec 765 606 774
spec 760 609 775
= 9 0
+ 54 8
= 778 0
+ 51 605
+ 366 607
+ 55 781
+ 780 782
+ 605 781
= 784 605
+ 191 614
+ 613 786
= 787 613
+ 51 613
+ 55 786
+ 789 790
= 791 618
imp 788 792
imp 515 793
+ 375 625
+ 624 795
= 796 8
+ 51 624
+ 55 795
+ 798 799
= 800 403
imp 797 801
imp 515 802
all 803
+ 392 637
+ 636 805
= 806 8
+ 51 636
+ 55 805
+ 808 809
= 810 209
imp 807 811
imp 528 812
all 813
all 814
+ 51 649
+ 816 536
= 817 209
imp 651 818
imp 528 819
all 820
all 821
all 822
spec 552 605 565
spec 823 781 824
spec 815 54 825
spec 804 605 826
spec 794 0 827
mp 515 828 571
+ 51 614
+ 670 830
= 831 670
imp 669 832
imp 710 833
+ 51 625
+ 678 835
= 836 716
imp 677 837
imp 710 838
all 839
+ 51 637
+ 687 841
= 842 209
imp 686 843
imp 721 844
all 845
all 846
+ 695 431
= 848 209
imp 499 849
imp 721 850
all 851
all 852
all 853
spec 741 363 742
spec 854 607 855
spec 847 1 856
spec 840 363 857
spec 834 8 858
mp 710 859 748
mp 667 860 750
mp 785 829 861
= 0 782
= 54 780
+ 366 613
= 54 865
+ 865 0
= 778 867
imp 88 868
imp 866 869
= 54 8
+ 54 20
= 872 11
imp 179 873
imp 871 874
all 875
all 876
spec 186 54 232
spec 877 0 878
spec 876 780 879
spec 870 782 880
= 54 605
= 54 0
+ 366 0
= 54 884
imp 883 885
spec 196 0 232
spec 195 54 887
spec 886 605 888
= 54 363
= 54 192
imp 883 891
+ 375 0
= 8 893
imp 88 894
all 895
spec 196 8 232
spec 896 54 897
spec 892 363 898
= 54 54
= 54 893
imp 883 901
+ 392 0
= 8 903
imp 88 904
all 905
spec 196 20 232
spec 906 54 907
spec 902 54 908
refl 54
law 910
mp 900 909 911
mp 890 899 912
mp 882 889 913
mp 864 881 914
+ 356 786
= 0 916
= 916 0
add0 0
law 919
+ 0 781
+ 8 786
= 922 11
= 786 0
add0 1
law 925
+ 1 607
+ 1 614
= 928 5
= 614 0
= 614 2
spec 52 20 232
refl 607
law 933
subst 931 191 1 932 934
subst 930 709 1 926 935
refl 927
law 937
subst 929 607 1 936 938
+ 0 614
= 786 940
spec 52 8 232
refl 781
law 943
subst 941 366 1 942 944
subst 924 927 709 939 945
subst 924 709 1 926 946
refl 921
law 948
subst 923 781 1 947 949
+ 0 786
= 916 951
spec 56 0 232
refl 782
law 954
subst 952 55 0 953 955
subst 918 921 2 950 956
subst 918 2 0 920 957
subst 917 782 0 958 955
mp 863 915 959
subst 779 783 606 862 960
spec 189 0 232
subst 777 188 606 961 962
mp 754 776 963
+ 366 615
= 0 965
= 965 0
+ 1 8
spec 6 8 232
+ 1 608
+ 1 615
= 971 5
= 615 0
+ 8 1
add0 8
law 975
+ 8 607
+ 20 614
= 978 28
refl 977
law 980
subst 979 607 1 936 981
= 615 940
spec 56 8 232
refl 608
law 985
subst 983 356 8 984 986
subst 973 977 974 982 987
subst 973 974 8 976 988
refl 970
law 990
subst 972 608 8 989 991
+ 0 615
= 965 993
spec 52 0 232
refl 609
law 996
subst 994 51 1 995 997
subst 967 970 968 992 998
subst 967 968 8 969 999
subst 966 609 8 1000 997
mp 753 964 1001
subst 604 610 365 752 1002
mp 577 603 1003
+ 366 380
= 0 1005
= 1005 0
+ 1 20
spec 6 20 232
+ 1 368
+ 1 380
= 1011 5
= 380 0
+ 1 367
+ 1 379
= 1015 5
= 379 0
+ 20 1
add0 20
law 1019
= 379 2
spec 56 20 232
refl 367
law 1023
subst 1021 357 20 1022 1024
subst 1017 1018 20 1020 1025
refl 1014
law 1027
subst 1016 367 20 1026 1028
+ 0 379
= 380 1030
refl 368
law 1032
subst 1031 366 1 942 1033
subst 1013 1014 1008 1029 1034
subst 1013 1008 20 1009 1035
refl 1010
law 1037
subst 1012 368 20 1036 1038
+ 0 380
= 1005 1040
refl 369
law 1042
subst 1041 51 1 995 1043
subst 1007 1010 1008 1039 1044
subst 1007 1008 20 1009 1045
subst 1006 369 20 1046 1043
mp 576 1004 1047
subst 362 370 360 575 1048
refl 346
law 1050
subst 361 346 360 1049 1051
+ 51 781
+ 360 1053
+ 359 781
= 1055 359
+ 383 786
= 1057 383
+ 51 786
+ 388 1059
= 1060 388
imp 1058 1061
imp 374 1062
+ 395 54
+ 378 1064
+ 1065 795
= 1066 8
+ 55 1065
+ 51 795
+ 1068 1069
= 1070 403
imp 1067 1071
imp 374 1072
all 1073
+ 412 54
+ 395 1075
+ 1076 805
= 1077 8
+ 55 1076
+ 51 805
+ 1079 1080
= 1081 209
imp 1078 1082
imp 408 1083
all 1084
all 1085
* 54 198
+ 1087 54
+ 412 1088
+ 1089 96
= 1090 8
+ 55 1089
+ 1092 431
= 1093 209
imp 1091 1094
imp 408 1095
all 1096
all 1097
all 1098
spec 447 359 460
spec 1099 781 1100
spec 1086 54 1101
spec 1074 359 1102
spec 1063 0 1103
mp 374 1104 466
+ 358 607
= 1106 358
+ 382 614
= 1108 382
+ 475 830
= 1110 475
imp 1109 1111
imp 374 1112
+ 1064 625
= 1114 8
+ 55 1064
+ 1116 835
= 1117 403
imp 1115 1118
imp 374 1119
all 1120
+ 1075 637
= 1122 8
+ 55 1075
+ 1124 841
= 1125 209
imp 1123 1126
imp 408 1127
all 1128
all 1129
+ 1088 96
= 1131 8
+ 55 1088
+ 1133 431
= 1134 209
imp 1132 1135
imp 408 1136
all 1137
all 1138
all 1139
spec 447 358 460
spec 1140 607 1141
spec 1130 54 1142
spec 1121 358 1143
spec 1113 8 1144
mp 374 1145 466
+ 519 711
= 1147 519
imp 374 1148
imp 374 1149
= 1147 403
imp 523 1151
imp 374 1152
all 1153
= 1147 209
imp 523 1155
imp 408 1156
all 1157
all 1158
+ 519 431
= 1160 209
imp 535 1161
imp 408 1162
all 1163
all 1164
all 1165
spec 447 54 460
spec 1166 1 1167
spec 1159 54 1168
spec 1154 54 1169
spec 1150 20 1170
mp 374 1171 466
mp 374 1172 466
mp 1107 1146 1173
mp 1056 1105 1174
= 1 1053
= 347 360
+ 356 383
= 289 1178
= 1 0
+ 1178 0
= 354 1181
imp 1180 1182
imp 1179 1183
= 311 8
+ 311 1
= 1186 11
imp 1180 1187
imp 1185 1188
all 1189
= 332 8
+ 332 20
= 1192 11
imp 179 1193
imp 1191 1194
all 1195
all 1196
spec 186 347 232
spec 1197 1 1198
spec 1190 360 1199
spec 1184 1053 1200
= 289 0
+ 54 296
+ 54 288
= 1204 0
+ 356 367
+ 55 1206
+ 780 1207
+ 605 1206
= 1209 359
+ 357 379
+ 613 1211
= 1212 383
+ 55 1211
+ 789 1214
= 1215 388
imp 1213 1216
imp 515 1217
+ 378 396
+ 624 1219
= 1220 8
+ 55 1219
+ 798 1222
= 1223 403
imp 1221 1224
imp 515 1225
all 1226
+ 395 413
+ 636 1228
= 1229 8
+ 55 1228
+ 808 1231
= 1232 209
imp 1230 1233
imp 528 1234
all 1235
all 1236
spec 823 1206 824
spec 1237 54 1238
spec 1227 359 1239
spec 1218 0 1240
mp 515 1241 571
+ 55 379
+ 670 1243
= 1244 475
imp 471 1245
imp 515 1246
+ 55 396
+ 678 1248
= 1249 403
imp 480 1250
imp 515 1251
all 1252
+ 55 413
+ 687 1254
= 1255 209
imp 489 1256
imp 528 1257
all 1258
all 1259
spec 702 367 703
spec 1260 54 1261
spec 1253 358 1262
spec 1247 8 1263
mp 515 1264 571
mp 469 1265 573
mp 1210 1242 1266
= 296 1207
= 288 0
= 1204 867
imp 1269 1270
imp 866 1271
= 310 0
+ 54 310
= 1274 11
imp 1273 1275
imp 871 1276
all 1277
spec 877 296 878
spec 1278 780 1279
spec 1272 1207 1280
mp 864 1281 914
+ 51 1206
+ 1283 782
+ 1206 781
= 1285 1206
+ 1211 786
= 1287 1211
+ 51 1211
+ 1289 790
= 1290 1214
imp 1288 1291
imp 515 1292
+ 1219 795
= 1294 8
+ 51 1219
+ 1296 799
= 1297 403
imp 1295 1298
imp 515 1299
all 1300
+ 1228 805
= 1302 8
+ 51 1228
+ 1304 809
= 1305 209
imp 1303 1306
imp 528 1307
all 1308
all 1309
+ 1087 1
+ 412 1311
+ 1312 96
= 1313 8
+ 51 1312
+ 1315 536
= 1316 209
imp 1314 1317
imp 528 1318
all 1319
all 1320
all 1321
spec 552 1206 565
spec 1322 781 1323
spec 1310 54 1324
spec 1301 1206 1325
spec 1293 0 1326
mp 515 1327 571
+ 367 607
= 1329 367
+ 379 614
= 1331 379
+ 1243 830
= 1333 1243
imp 1332 1334
imp 374 1335
+ 396 625
= 1337 8
+ 1248 835
= 1339 403
imp 1338 1340
imp 374 1341
all 1342
+ 413 637
= 1344 8
+ 1254 841
= 1346 209
imp 1345 1347
imp 408 1348
all 1349
all 1350
+ 1311 96
= 1352 8
+ 55 1311
+ 1354 431
= 1355 209
imp 1353 1356
imp 408 1357
all 1358
all 1359
all 1360
spec 447 367 460
spec 1361 607 1362
spec 1351 54 1363
spec 1343 367 1364
spec 1336 8 1365
mp 374 1366 466
+ 517 711
= 1368 517
imp 710 1369
imp 374 1370
= 709 8
= 1368 403
imp 1372 1373
imp 374 1374
all 1375
= 1368 209
imp 1372 1377
imp 408 1378
all 1379
all 1380
+ 1 96
= 1382 8
+ 517 431
= 1384 209
imp 1383 1385
imp 408 1386
all 1387
all 1388
all 1389
spec 447 1 460
spec 1390 1 1391
spec 1381 54 1392
spec 1376 1 1393
spec 1371 20 1394
mp 374 1395 466
mp 710 1396 748
mp 1330 1367 1397
mp 1286 1328 1398
= 295 1283
+ 366 1211
= 287 1401
+ 1401 0
= 288 1403
imp 88 1404
imp 1402 1405
= 309 8
= 310 11
imp 179 1408
imp 1407 1409
all 1410
= 330 8
+ 330 20
= 1413 11
imp 179 1414
imp 1412 1415
all 1416
all 1417
spec 186 295 232
spec 1418 0 1419
spec 1411 1283 1420
spec 1406 782 1421
= 287 0
+ 609 369
+ 608 368
= 1425 1206
+ 615 380
= 1427 1211
+ 619 386
= 1429 1289
imp 1428 1430
imp 710 1431
+ 626 397
= 1433 8
+ 630 401
= 1435 716
imp 1434 1436
imp 710 1437
all 1438
+ 638 414
= 1440 8
+ 642 418
= 1442 209
imp 1441 1443
imp 721 1444
all 1445
all 1446
+ 425 1
+ 412 1448
+ 1449 96
= 1450 8
+ 51 1449
+ 1452 431
= 1453 209
imp 1451 1454
imp 721 1455
all 1456
all 1457
all 1458
spec 741 608 742
spec 1459 368 1460
spec 1447 1 1461
spec 1439 1206 1462
spec 1432 0 1463
mp 710 1464 748
+ 607 367
= 1466 367
+ 614 379
= 1468 379
+ 671 473
= 1470 1243
imp 1469 1471
imp 374 1472
+ 625 396
= 1474 8
+ 679 482
= 1476 403
imp 1475 1477
imp 374 1478
all 1479
+ 637 413
= 1481 8
+ 688 491
= 1483 209
imp 1482 1484
imp 408 1485
all 1486
all 1487
+ 1448 96
= 1489 8
+ 55 1448
+ 1491 431
= 1492 209
imp 1490 1493
imp 408 1494
all 1495
all 1496
all 1497
spec 447 607 460
spec 1498 367 1499
spec 1488 54 1500
spec 1480 367 1501
spec 1473 8 1502
mp 374 1503 466
+ 711 517
= 1505 517
imp 710 1506
imp 515 1507
= 1505 403
imp 1372 1509
imp 515 1510
all 1511
= 1505 209
imp 1372 1513
imp 528 1514
all 1515
all 1516
+ 711 536
= 1518 209
imp 1383 1519
imp 528 1520
all 1521
all 1522
all 1523
spec 552 1 565
spec 1524 1 1525
spec 1517 54 1526
spec 1512 1 1527
spec 1508 20 1528
mp 515 1529 571
mp 710 1530 748
mp 1467 1504 1531
mp 1426 1465 1532
= 20 965
+ 965 0
= 287 1535
imp 580 1536
imp 1534 1537
= 309 11
imp 586 1539
imp 178 1540
all 1541
= 111 8
= 117 11
imp 179 1544
imp 1543 1545
all 1546
all 1547
spec 186 8 232
spec 1548 20 1549
spec 1542 609 1550
spec 1538 369 1551
mp 753 1552 1001
mp 576 1553 1047
subst 1423 1424 1283 1533 1554
mp 1400 1422 1555
mp 863 1556 959
subst 1269 1284 1207 1399 1557
mp 1268 1282 1558
subst 1205 1208 360 1267 1559
spec 189 296 232
subst 1202 1203 360 1560 1561
mp 1177 1201 1562
= 1 781
= 1 884
imp 1180 1565
spec 195 1 887
spec 1566 781 1567
= 1 607
= 1 192
imp 1180 1570
spec 896 1 897
spec 1571 607 1572
= 1 1
= 1 893
imp 1180 1575
spec 906 1 907
spec 1576 1 1577
refl 1
law 1579
mp 1574 1578 1580
mp 1569 1573 1581
mp 1564 1568 1582
mp 1176 1563 1583
subst 355 1054 360 1175 1584
subst 355 360 346 1052 1585
mp 352 353 1586
intro 1587
mp 308 350 1588
+ 298 0
= 1590 287
imp 1591 83
all 1592
imp 1593 83
+ 313 0
= 1595 309
imp 1596 83
all 1597
imp 1598 83
+ 309 8
= 319 1600
imp 1601 83
all 1602
imp 1603 83
imp 278 1604
imp 1599 1605
+ 592 0
= 1607 330
imp 1608 83
all 1609
imp 1610 83
+ 594 0
+ 330 8
= 1612 1613
imp 1614 83
all 1615
imp 1616 83
imp 92 1617
imp 1611 1618
all 1619
s 111
+ 1621 199
+ 1622 0
= 1623 96
imp 1624 83
all 1625
imp 1626 83
+ 1622 20
+ 1628 0
= 1629 119
imp 1630 83
all 1631
imp 1632 83
imp 92 1633
imp 1627 1634
all 1635
all 1636
spec 128 345 232
spec 1637 295 1638
spec 1620 20 1639
spec 1606 0 1640
= 131 96
imp 1642 83
all 1643
imp 1644 83
= 1595 119
imp 1646 83
all 1647
imp 1648 83
imp 105 1649
imp 1645 1650
+ 591 0
= 1652 111
imp 1653 83
all 1654
imp 1655 83
+ 767 0
+ 111 8
= 1657 1658
imp 1659 83
all 1660
imp 1661 83
imp 92 1662
imp 1656 1663
all 1664
+ 1621 0
= 1666 96
imp 1667 83
all 1668
imp 1669 83
+ 1621 20
+ 1671 0
= 1672 119
imp 1673 83
all 1674
imp 1675 83
imp 92 1676
imp 1670 1677
all 1678
all 1679
spec 128 147 232
spec 1680 8 1681
spec 1665 8 1682
spec 1651 20 1683
imp 777 166
spec 94 147 232
spec 1685 8 1686
mp 250 1687 232
mp 174 1684 1688
mp 265 1689 232
mp 1594 1641 1690
mp 105 1691 232
mp 304 1589 1692
mp 294 297 1693
intro 1694
mp 274 286 1695
intro 1696
intro 1697
gen 1698
gen 1699
gen 1700
spec 273 96 1701
spec 261 20 1702
spec 249 8 1703
mp 238 1704 232
mp 237 1705 232
mp 223 232 1706
mp 224 233 1707
intro 1708
imp 231 83
imp 225 1710
mp 231 232 232
intro 1712
intro 1713
mp 1711 232 1714
intro 1715
dne 1716
mp 231 1709 1717
intro 1718
mp 225 232 232
intro 1720
intro 1721
mp 1711 232 1722
intro 1723
dne 1724
mp 225 1719 1725
intro 1726
intro 1727
intro 1728
gen 1729
gen 1730
gen 1731
gen 1732
intro 1733
v n7
* 1735 8
+ 1736 199
* 198 8
+ 1738 111
+ 1737 1739
= 1740 0
* 200 0
+ 1742 202
+ 1735 198
* 1744 8
+ 199 111
+ 1745 1746
= 1747 0
+ 70 202
* 96 8
+ 1750 1746
+ 1750 0
= 1751 1752
refl 1749
law 1754
subst 1753 202 8 232 1755
+ 64 1746
= 1747 1757
refl 1743
law 1759
subst 1758 200 20 232 1760
subst 1748 1749 209 1756 1761
* 0 199
* 0 198
+ 1764 309
+ 1763 1765
= 0 1747
+ 1763 1764
+ 1768 309
* 8 198
* 8 1735
+ 1770 1771
+ 1772 0
+ 1771 0
+ 1770 1774
= 1773 1775
* 20 1735
+ 1777 8
+ 1778 0
+ 1777 11
= 1779 1780
all 1781
spec 26 1763 232
spec 1782 1764 1783
spec 1776 309 1784
+ 1768 202
+ 1772 1746
= 1787 1773
+ 199 0
+ 0 199
= 1789 1790
spec 18 111 232
spec 1791 96 1792
refl 1786
law 1794
subst 1788 202 309 1793 1795
+ 0 1746
= 1747 1797
= 1745 0
+ 199 198
* 1800 0
+ 198 1735
* 1802 8
= 1803 0
+ 206 204
+ 1738 1736
= 1806 0
+ 1763 204
+ 1770 1736
+ 1770 0
= 1809 1810
* 1735 0
* 0 1735
= 1812 1813
spec 66 198 232
spec 1814 0 1815
refl 1808
law 1817
subst 1811 204 1764 1816 1818
+ 0 1736
= 1806 1820
= 204 1764
spec 66 199 232
spec 1822 0 1823
refl 1805
law 1825
subst 1821 206 1763 1824 1826
subst 1807 1808 1768 1819 1827
* 1802 0
+ 204 1812
= 1829 1830
+ 1735 8
* 1832 0
+ 1812 59
= 1833 1834
all 1835
spec 80 199 232
spec 1836 198 1837
spec 1831 0 1838
subst 1804 1805 1768 1828 1839
= 1745 64
+ 1735 0
+ 0 1735
= 1842 1843
spec 18 198 232
spec 1844 199 1845
refl 1742
law 1847
subst 1841 200 1800 1846 1848
subst 1799 1801 1768 1840 1849
subst 1798 1742 1768 1850 1760
subst 1748 1786 1769 1796 1851
subst 1748 1769 1766 1785 1852
subst 1767 1743 1766 1853 1760
+ 1764 111
+ 1763 96
+ 1855 1856
+ 1771 199
+ 1770 111
+ 1858 1859
= 1860 0
+ 1763 309
+ 1764 1862
+ 1771 1810
= 1864 1775
v n8
* 20 1866
+ 1867 11
+ 1867 0
+ 8 1869
= 1868 1870
all 1871
spec 37 1764 232
spec 1872 1763 1873
spec 1865 309 1874
+ 111 1856
+ 1764 1876
+ 199 1859
+ 1771 1878
= 1879 1774
= 1878 0
+ 1763 202
+ 1770 1746
= 1883 1810
refl 1882
law 1885
subst 1884 202 309 1793 1886
+ 199 1810
+ 1770 1789
= 1888 1889
+ 198 11
+ 198 0
+ 8 1892
= 1891 1893
all 1894
spec 37 111 232
spec 1895 1763 1896
spec 1890 96 1897
subst 1881 1882 1862 1887 1898
refl 1877
law 1900
subst 1880 1876 1862 1899 1901
+ 1858 0
+ 1771 1789
= 1903 1904
+ 1867 8
+ 1906 0
= 1907 1868
all 1908
spec 26 1764 232
spec 1909 111 1910
spec 1905 1856 1911
subst 1861 1877 1863 1902 1912
subst 1861 1863 1766 1875 1913
+ 1855 207
+ 1858 1739
= 1916 1903
+ 0 111
= 1739 1918
refl 207
law 1920
subst 1919 206 1763 1824 1921
refl 1915
law 1923
subst 1917 207 1856 1922 1924
+ 0 1739
= 1740 1926
= 1737 1790
refl 205
law 1929
subst 1928 204 1764 1816 1930
refl 208
law 1932
subst 1927 205 1855 1931 1933
subst 1741 1915 1857 1925 1934
subst 1741 1857 1766 1914 1935
subst 1741 1766 1743 1854 1936
subst 1741 1743 209 1762 1937
intro 1938
intro 1939
gen 1940
gen 1941
gen 1942
gen 1943
gen 1944
gen 1945
gen 1946
mp 219 1734 1947
intro 1948
+ 375 8
= 0 1950
= 1950 0
spec 6 0 232
= 1950 16
refl 192
law 1955
subst 1954 191 1 932 1956
subst 1952 5 0 1953 1957
subst 1951 192 0 1958 1956
subst 179 0 192 1959 232
intro 1960
gen 1961
gen 1962
gen 1963
mp 197 1949 1964
intro 1965
+ 0 54
spec 18 0 232
spec 17 54 1968
+ 8 54
= 0 1970
= 1970 0
s 2
s 974
= 1974 147
refl 1973
law 1976
subst 1975 2 0 920 1977
addS 0 1
law 1979
subst 1972 1973 147 1978 1980
refl 1967
law 1982
subst 1971 1967 147 1981 1983
subst 777 1967 188 1969 1984
gen 1985
mp 190 1966 1986
intro 1987
= 202 0
= 287 28
refl 295
law 1991
subst 1990 20 0 232 1992
+ 0 96
= 202 1994
refl 180
law 1996
subst 1995 96 8 232 1997
subst 1989 295 11 1993 1998
intro 1999
intro 2000
gen 2001
gen 2002
gen 2003
gen 2004
mp 187 1988 2005
intro 2006
imp 224 83
spec 169 0 232
spec 168 8 2009
= 11 96
imp 2011 83
all 2012
imp 2013 83
imp 274 2014
spec 160 8 232
spec 2015 0 2016
mp 154 2017 232
mp 158 2010 2018
imp 179 105
spec 94 8 232
spec 2020 0 2021
refl 0
law 2023
subst 224 0 8 232 2024
mp 88 2022 2025
mp 92 232 2026
intro 2027
mp 2008 2019 2028
intro 2029
gen 2030
gen 2031
mp 177 2007 2032
intro 2033
= 1652 20
imp 2035 83
all 2036
imp 2037 83
spec 152 0 232
mp 146 2039 232
spec 1668 0 232
+ 1621 8
= 2042 0
= 0 96
= 0 117
refl 119
law 2046
subst 2045 119 20 232 2047
refl 20
law 2049
subst 2044 20 119 2048 2050
= 2042 112
= 0 20
refl 8
law 2054
subst 2053 8 147 232 2055
+ 54 1994
+ 96 147
+ 111 9
= 0 2059
= 2059 0
+ 96 188
+ 111 778
= 2063 0
+ 54 97
+ 54 1658
= 2066 188
= 112 1918
spec 18 96 232
spec 2068 0 2069
refl 2065
law 2071
subst 2067 97 1994 2070 2072
+ 111 188
+ 54 112
= 2074 2075
+ 199 11
+ 8 1789
= 2077 2078
all 2079
spec 37 96 232
spec 2080 54 2081
spec 2076 0 2082
subst 2064 2065 2057 2073 2083
= 2059 112
refl 2058
law 2086
subst 2085 147 188 1985 2087
subst 2061 2062 2057 2084 2088
subst 2060 2058 2057 2089 2087
+ 534 0
+ 54 111
+ 2092 8
= 2093 0
+ 2092 0
= 2095 2075
+ 778 0
+ 54 11
= 2097 2098
all 2099
spec 26 54 232
spec 2100 96 2101
spec 2096 0 2102
subst 2094 2065 2057 2073 2103
= 2042 16
= 1621 0
+ 96 54
spec 2068 54 2069
+ 111 54
= 0 2109
= 2109 0
+ 96 1
s 2112
+ 111 1
s 2114
= 2115 147
add0 96
law 2117
refl 2113
law 2119
subst 2116 2112 96 2118 2120
addS 96 1
law 2122
subst 2111 2113 591 2121 2123
refl 2107
law 2125
subst 2110 2107 591 2124 2126
subst 2106 2107 534 2108 2127
refl 1652
law 2129
subst 2105 591 534 2128 2130
subst 2043 2091 2057 2104 2131
subst 2043 2057 2058 2090 2132
subst 2052 147 8 2056 2133
subst 2043 119 20 2051 2134
mp 2035 2041 2135
intro 2136
mp 1670 232 2137
intro 2138
gen 2139
mp 150 2040 2140
intro 2141
dne 2142
mp 2038 232 2143
intro 2144
= 96 97
subst 224 0 1 232 2024
= 0 2112
refl 1018
law 2149
subst 2148 1018 20 1020 2150
subst 2146 1 0 2147 2151
subst 580 28 8 232 2152
mp 40 232 2153
intro 2154
dne 2155
mp 2038 232 2156
intro 2157
mp 146 2145 2158
intro 2159
dne 2160
mp 2038 232 2161
intro 2162
gen 2163
mp 91 232 2164
intro 2165
dne 2166
intro 2167
intro 2168
gen 2169
gen 2170
mp 170 2034 2171
intro 2172
imp 166 83
= 11 130
imp 2175 83
all 2176
imp 2177 83
imp 2174 2178
all 2179
imp 160 2180
all 2181
imp 86 83
= 11 1
imp 2184 83
all 2185
imp 2186 83
imp 2183 2187
all 2188
ind 160
spec 86 0 232
mp 86 232 2191
intro 2192
dne 2193
intro 2194
gen 2195
mp 2189 2190 2196
= 28 591
imp 2198 83
all 2199
imp 2200 83
= 11 1621
imp 2202 83
all 2203
imp 2204 83
spec 137 0 232
spec 136 20 2206
= 11 111
imp 2208 83
all 2209
imp 2210 83
imp 279 2211
spec 2212 0 232
= 1666 8
imp 2214 83
all 2215
imp 2216 83
= 1666 9
imp 2218 83
all 2219
imp 2220 83
imp 278 2221
spec 137 20 232
spec 2222 0 2223
mp 105 2224 232
subst 2217 147 8 2056 2225
mp 2038 232 2226
intro 2227
mp 274 2213 2228
mp 2014 2207 2229
subst 2205 147 8 2056 2230
mp 2201 232 2231
intro 2232
gen 2233
mp 150 2040 2234
intro 2235
dne 2236
mp 2178 232 2237
intro 2238
= 11 591
imp 2240 83
all 2241
imp 2242 83
spec 86 9 232
subst 2243 1 0 2147 2244
mp 2178 232 2245
intro 2246
mp 146 2239 2247
intro 2248
dne 2249
intro 2250
gen 2251
intro 2252
gen 2253
mp 2182 2197 2254
mp 161 2173 2255
intro 2256
= 147 1
imp 2258 83
= 9 147
imp 2260 83
all 2261
imp 2262 83
imp 2259 2263
imp 152 2264
all 2265
imp 1574 83
= 1 147
imp 2268 83
all 2269
imp 2270 83
imp 2267 2271
ind 152
mp 1574 232 1580
intro 2274
dne 2275
intro 2276
mp 2272 2273 2277
= 147 147
spec 2261 0 232
refl 147
law 2281
mp 2279 2280 2282
intro 2283
intro 2284
intro 2285
gen 2286
mp 2266 2278 2287
mp 153 2257 2288
intro 2289
nz 0
law 2291
+ 8 147
= 2293 974
+ 0 9
= 2295 2
= 9 1
imp 2296 2297
+ 0 130
= 2299 16
imp 2300 761
all 2301
spec 49 147 232
spec 2302 1 2303
spec 2298 8 2304
+ 20 9
= 2306 0
+ 130 8
= 2308 0
= 0 1018
refl 974
law 2311
subst 2310 974 8 976 2312
subst 2309 8 974 2313 232
+ 54 16
= 0 2308
+ 872 8
= 2317 0
+ 54 21
= 2319 188
= 28 45
spec 18 8 232
spec 2321 0 2322
refl 2098
law 2324
subst 2320 11 16 2323 2325
+ 872 0
+ 54 28
= 2327 2328
spec 2100 8 2101
spec 2329 0 2330
subst 2318 2098 2315 2326 2331
= 2308 16
= 130 0
spec 2321 54 2322
+ 20 54
= 0 2336
= 2336 0
s 1018
= 2339 147
refl 1974
law 2341
subst 2340 974 8 976 2342
addS 8 1
law 2344
subst 2338 1974 9 2343 2345
refl 1970
law 2347
subst 2337 1970 9 2346 2348
subst 2334 1970 778 2335 2349
refl 10
law 2351
subst 2333 9 778 2350 2352
subst 2309 2097 2315 2332 2353
subst 2316 10 2315 2354 2352
+ 8 188
+ 20 778
= 2357 0
+ 20 188
= 2359 2328
+ 96 11
+ 8 97
= 2361 2362
all 2363
spec 37 8 232
spec 2364 54 2365
spec 2360 0 2366
subst 2358 2098 2315 2326 2367
= 2306 28
refl 2293
law 2370
subst 2369 147 188 1985 2371
subst 2307 2356 2315 2368 2372
subst 2307 2315 10 2355 2373
subst 2307 10 974 2314 2374
mp 2294 2305 2375
mp 2258 2292 2376
mp 83 232 2377
intro 2378
gen 2379
mp 141 232 2380
intro 2381
dne 2382
intro 2383
gen 2384
mp 144 2290 2385
intro 2386
= 1652 130
imp 2388 83
all 2389
imp 2390 83
spec 2389 0 232
+ 591 8
= 2393 147
= 0 119
refl 28
law 2396
subst 2395 28 8 232 2397
subst 2053 8 28 2398 2055
= 2393 0
+ 54 45
s 28
s 119
= 0 2403
= 2403 0
+ 45 54
+ 8 96
+ 2407 54
= 2408 0
+ 0 872
= 2356 2098
spec 37 0 232
spec 36 54 2412
spec 2411 20 2413
+ 0 2336
+ 8 2107
= 2416 11
= 97 1994
spec 18 20 232
spec 2418 54 2419
refl 2415
law 2421
subst 2417 2336 872 2420 2422
+ 2407 0
= 2424 2362
spec 26 0 232
spec 25 20 2426
spec 2425 54 2427
subst 2409 2415 2410 2423 2428
subst 2409 2410 2401 2414 2429
s 45
= 0 2408
+ 45 1
s 2433
+ 2407 1
s 2435
= 2436 147
add0 45
law 2438
refl 2434
law 2440
subst 2437 2433 45 2439 2441
addS 45 1
law 2443
subst 2409 2434 2431 2442 2444
refl 2406
law 2446
subst 2432 2406 2431 2445 2447
= 2403 147
spec 2418 0 2419
refl 2402
law 2451
subst 2449 28 45 2450 2452
subst 2405 2431 2406 2448 2453
subst 2405 2406 2401 2430 2454
subst 2404 2402 2401 2455 2452
+ 534 8
= 2457 0
+ 54 119
= 2459 188
refl 2328
law 2461
subst 2460 28 45 2450 2462
= 2091 2065
spec 2100 20 2101
spec 2464 0 2465
subst 2458 2328 2401 2463 2466
= 2393 16
= 591 0
= 0 2107
= 2107 0
= 2113 147
refl 2339
law 2473
subst 2472 1018 20 1020 2474
addS 20 1
law 2476
subst 2471 2339 130 2475 2477
refl 2336
law 2479
subst 2470 2336 130 2478 2480
subst 2469 2336 872 2420 2481
refl 131
law 2483
subst 2468 130 872 2482 2484
subst 2400 2327 2401 2467 2485
subst 2400 2401 2402 2456 2486
subst 2394 28 8 2399 2487
mp 132 2392 2488
intro 2489
mp 2391 232 2490
intro 2491
gen 2492
mp 91 232 2493
intro 2494
dne 2495
intro 2496
gen 2497
gen 2498
mp 138 2387 2499
intro 2500
+ 199 96
+ 2502 0
= 2503 117
imp 2504 83
all 2505
imp 2506 83
+ 198 111
+ 2508 0
= 2509 2502
imp 2510 83
all 2511
imp 2512 83
+ 2502 11
= 2514 117
spec 2511 11 232
+ 2508 21
= 2517 1994
+ 199 8
= 0 199
+ 198 20
= 0 2521
refl 2519
law 2523
subst 2522 2519 111 232 2524
refl 111
law 2526
subst 2520 111 2519 2525 2527
+ 2521 0
= 2517 2529
= 0 1658
refl 97
law 2532
subst 2531 97 20 232 2533
subst 2044 20 97 2534 2050
= 2517 0
+ 96 199
+ 8 2537
+ 0 2538
+ 2519 97
+ 2521 1658
= 0 2541
= 2541 0
+ 8 199
+ 2544 1994
+ 20 198
+ 8 111
+ 2546 2547
= 2548 0
+ 0 2537
+ 8 2550
spec 2364 0 2365
spec 35 2537 2552
+ 199 1994
+ 8 2554
+ 198 2547
+ 20 2556
= 2557 28
= 2556 0
+ 0 2502
+ 8 2508
= 2561 11
+ 0 198
= 1892 2563
spec 18 199 232
spec 2564 96 2565
refl 2560
law 2567
subst 2562 2502 2537 2566 2568
+ 1735 11
+ 8 1842
= 2570 2571
all 2572
spec 37 199 232
spec 2573 0 2574
spec 1894 96 2575
subst 2559 2560 2550 2569 2576
refl 2555
law 2578
subst 2558 2554 2550 2577 2579
+ 2546 0
+ 20 1892
= 2581 2582
+ 119 0
= 2584 2361
all 2585
spec 26 8 232
spec 2586 199 2587
spec 2583 1994 2588
subst 2549 2555 2551 2580 2589
subst 2549 2551 2539 2553 2590
+ 2544 97
+ 2546 1658
= 2593 2581
refl 2592
law 2595
subst 2594 97 1994 2070 2596
+ 0 1658
= 2541 2598
spec 2564 8 2565
refl 2540
law 2601
subst 2599 2519 2544 2600 2602
subst 2543 2592 2545 2597 2603
subst 2543 2545 2539 2591 2604
subst 2542 2540 2539 2605 2602
+ 2537 16
+ 111 198
+ 2608 295
= 2609 0
+ 0 2544
+ 96 2611
+ 8 2546
+ 111 2613
= 2614 0
+ 96 2544
+ 0 2616
+ 111 2546
+ 8 2618
= 2619 11
+ 111 28
+ 20 112
= 2621 2622
spec 2080 8 2081
spec 2623 199 2624
refl 2617
law 2626
subst 2620 2616 2538 2625 2627
+ 111 11
+ 8 112
= 2629 2630
spec 2080 0 2081
spec 2631 2544 2632
subst 2615 2617 2539 2628 2633
+ 199 16
+ 96 2635
+ 198 295
+ 111 2637
= 2638 112
= 2637 0
+ 0 2519
+ 8 2521
= 2642 11
refl 2641
law 2644
subst 2643 2519 2544 2600 2645
spec 1894 8 2575
subst 2640 2641 2611 2646 2647
refl 2636
law 2649
subst 2639 2635 2611 2648 2650
+ 2608 0
+ 111 1892
= 2652 2653
+ 2519 0
= 2655 2077
all 2656
spec 26 96 232
spec 2657 199 2658
spec 2654 16 2659
subst 2610 2636 2612 2651 2660
subst 2610 2612 2539 2634 2661
+ 2537 11
+ 2608 21
= 2664 2652
refl 2663
law 2666
subst 2665 11 16 2323 2667
+ 0 21
= 2517 2669
refl 2514
law 2671
subst 2670 2502 2537 2566 2672
subst 2536 2663 2607 2668 2673
subst 2536 2607 2539 2662 2674
subst 2536 2539 2540 2606 2675
subst 2530 97 20 2535 2676
subst 2518 2519 111 2528 2677
mp 2515 2516 2678
intro 2679
mp 2513 232 2680
intro 2681
gen 2682
mp 100 232 2683
intro 2684
dne 2685
mp 2507 232 2686
intro 2687
gen 2688
mp 115 232 2689
intro 2690
dne 2691
intro 2692
intro 2693
gen 2694
gen 2695
gen 2696
gen 2697
mp 129 2501 2698
intro 2699
= 1789 96
imp 2701 83
all 2702
imp 2703 83
= 2629 20
spec 2702 11 232
+ 199 21
= 2707 0
= 2707 16
= 0 111
+ 199 20
= 0 2711
refl 1658
law 2713
subst 2712 1658 96 232 2714
refl 96
law 2716
subst 2710 96 1658 2715 2717
+ 0 2547
+ 1658 0
+ 2711 8
= 0 2721
= 2721 0
+ 2547 0
+ 20 199
+ 2725 8
= 2726 0
+ 8 1918
spec 35 111 2552
+ 20 2519
= 2730 28
spec 1791 0 1792
refl 2630
law 2733
subst 2731 112 1918 2732 2734
+ 2725 0
+ 20 1789
= 2736 2737
spec 2586 111 2587
spec 2738 0 2739
subst 2727 2630 2728 2735 2740
subst 2727 2728 2719 2729 2741
= 2721 16
spec 1791 8 1792
refl 2720
law 2745
subst 2743 1658 2547 2744 2746
subst 2723 2724 2719 2742 2747
subst 2722 2720 2719 2748 2746
+ 111 16
+ 199 295
= 2751 0
+ 8 2711
= 2753 11
refl 2598
law 2755
subst 2754 1658 2547 2744 2756
spec 1895 0 1896
spec 2079 8 2758
subst 2752 2598 2719 2757 2759
= 2707 1789
refl 2629
law 2762
subst 2761 11 16 2323 2763
subst 2708 2750 2719 2760 2764
subst 2708 2719 2720 2749 2765
subst 2709 1658 96 2718 2766
subst 2708 97 20 2535 2767
mp 2705 2706 2768
intro 2769
mp 2704 232 2770
intro 2771
gen 2772
mp 100 232 2773
intro 2774
dne 2775
mp 229 232 2776
intro 2777
gen 2778
mp 100 232 2779
intro 2780
dne 2781
intro 2782
intro 2783
gen 2784
gen 2785
gen 2786
mp 110 2700 2787
intro 2788
= 974 0
spec 90 1 232
= 1018 0
subst 2792 8 0 232 976
mp 2790 2791 2793
intro 2794
intro 2795
gen 2796
gen 2797
mp 95 2789 2798
intro 2799
spec 84 0 232
mp 6 2801 1953
intro 2802
gen 2803
mp 87 2800 2804
intro 2805
* 180 8
= 2807 0
* 0 21
* 8 180
= 2810 0
* 0 20
+ 2812 64
* 8 96
* 8 20
+ 2814 2815
= 2816 0
+ 70 64
+ 1750 2815
= 2819 1752
spec 66 0 232
spec 65 8 2821
refl 2818
law 2823
subst 2820 64 59 2822 2824
+ 0 2815
= 2816 2826
spec 65 20 2821
refl 2813
law 2829
subst 2827 2812 70 2828 2830
subst 2817 2818 77 2825 2831
* 8 97
+ 2814 59
= 2833 2834
spec 74 0 232
spec 73 20 2836
spec 2835 8 2837
subst 2811 2813 77 2832 2838
* 180 0
* 0 180
= 2840 2841
spec 66 21 232
spec 2842 0 2843
subst 2808 2809 77 2839 2844
gen 2845
gen 2846
gen 2847
mp 81 2806 2848
intro 2849
* 20 2293
* 20 147
+ 69 2852
= 2851 2853
imp 72 2854
all 2855
* 8 2
* 8 1
+ 59 2858
= 2857 2859
ind 72
* 20 974
= 2862 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2866 2867
* 20 1
= 0 2869
mul0 8
law 2871
refl 2858
law 2873
subst 2870 2858 1 2872 2874
refl 2865
law 2876
subst 2868 1 2858 2875 2877
= 0 2866
add0 59
law 2880
subst 2879 2865 59 2881 2877
subst 2864 2865 2859 2878 2882
= 2862 70
refl 2857
law 2885
subst 2884 2 0 920 2886
subst 2863 59 2859 2883 2887
mp 2860 2861 2888
* 96 2306
= 2890 0
* 20 12
s 21
* 96 2893
= 2894 0
+ 68 20
* 96 21
+ 2897 96
= 2898 0
+ 71 20
* 96 20
+ 2901 1750
+ 2902 96
= 2903 0
+ 70 20
+ 69 2905
+ 1750 96
+ 2901 2907
+ 2901 0
= 2908 2909
* 96 9
= 0 2911
mulS 20 0
law 2913
refl 2852
law 2915
subst 2912 2852 2905 2914 2916
refl 2906
law 2918
subst 2910 2905 2852 2917 2919
+ 2902 0
+ 2901 1752
= 2921 2922
* 111 96
+ 2924 8
+ 2925 0
+ 2924 11
= 2926 2927
all 2928
spec 26 69 232
spec 2929 70 2930
spec 2923 20 2931
subst 2904 2906 2853 2920 2932
= 2898 1994
refl 2896
law 2935
subst 2934 68 71 232 2936
subst 2899 2900 2853 2933 2937
mulS 20 11
law 2939
subst 2895 2896 2853 2938 2940
* 96 0
= 2890 2942
addS 8 0
law 2944
refl 2851
law 2946
subst 2943 2293 12 2945 2947
subst 2891 2892 2853 2941 2948
intro 2949
gen 2950
mp 2856 2889 2951
gen 2952
gen 2953
mp 75 2850 2954
intro 2955
* 8 147
* 147 8
= 2957 2958
imp 65 2959
all 2960
* 0 1
= 2962 51
ind 65
= 2858 0
= 0 366
refl 51
law 2967
subst 2966 51 1 995 2968
mul0 0
law 2970
subst 2965 1 51 2969 2971
mp 2963 2964 2972
* 20 9
= 2974 0
+ 59 8
+ 69 20
= 2977 0
+ 64 8
* 9 20
= 0 2980
spec 62 0 232
spec 61 8 2982
refl 2958
law 2984
subst 2981 2958 2979 2983 2985
= 2977 45
refl 2976
law 2988
subst 2987 59 64 232 2989
subst 2978 2979 2958 2986 2990
mulS 8 0
law 2992
subst 2975 2976 2958 2991 2993
intro 2994
gen 2995
mp 2961 2973 2996
gen 2997
mp 67 2956 2998
intro 2999
* 9 147
+ 2957 147
= 3001 3002
imp 61 3003
all 3004
* 147 1
+ 2962 1
= 3006 3007
ind 61
* 9 1
= 3010 0
+ 2858 1
= 0 3012
add0 2962
law 3014
refl 3007
law 3016
subst 3013 3007 2962 3015 3017
= 0 2858
refl 2962
law 3020
subst 3019 2962 1 2971 3021
subst 1180 2962 3007 3018 3022
mul0 147
law 3024
subst 3011 1 3007 3023 3025
mp 3008 3009 3026
* 130 9
= 3028 0
+ 58 9
* 130 8
+ 3031 130
= 3032 0
+ 60 9
+ 69 8
+ 3035 130
= 3036 0
+ 60 8
s 3038
+ 3035 20
s 3040
= 3041 0
+ 2976 0
s 3043
+ 2977 8
s 3045
= 3046 0
+ 2976 147
+ 2977 9
= 3049 2295
= 0 2974
refl 2957
law 3052
subst 3051 2957 2976 2993 3053
refl 3048
law 3055
subst 3050 2976 2957 3054 3056
= 0 3049
addS 2976 0
law 3059
subst 3058 3048 3044 3060 3056
subst 3047 3048 3002 3057 3061
= 3041 147
+ 3035 0
+ 2867 8
= 3064 3065
+ 2901 8
+ 3067 0
+ 2909 8
= 3068 3069
all 3070
spec 32 59 232
spec 3071 0 3072
spec 3066 8 3073
refl 3039
law 3075
subst 3063 3038 3043 3074 3076
subst 3042 3044 3002 3062 3077
addS 60 8
law 3079
subst 3037 3039 3002 3078 3080
= 3032 2299
refl 3030
law 3083
subst 3082 58 60 232 3084
subst 3033 3034 3002 3081 3085
mulS 9 0
law 3087
subst 3029 3030 3002 3086 3088
intro 3089
gen 3090
mp 3005 3027 3091
gen 3092
mp 63 3000 3093
intro 3094
* 54 147
= 3096 147
imp 56 3097
all 3098
* 54 1
= 3100 1
ind 56
mul0 54
law 3103
mp 3101 3102 3104
* 54 9
= 3106 0
+ 356 54
= 3108 0
s 517
+ 356 1
s 3111
= 3112 0
s 55
s 356
= 3115 147
refl 3114
law 3117
subst 3116 55 0 232 3118
= 3112 147
add0 55
law 3121
refl 3110
law 3123
subst 3120 517 55 3122 3124
subst 3113 3114 147 3119 3125
addS 55 1
law 3127
subst 3109 3110 147 3126 3128
mulS 54 0
law 3130
subst 3107 519 147 3129 3131
intro 3132
gen 3133
mp 3099 3105 3134
mp 57 3095 3135
intro 3136
* 1 147
= 3138 1
imp 52 3139
all 3140
* 1 1
= 3142 1
ind 52
mul0 1
law 3145
mp 3143 3144 3146
* 1 9
= 3148 0
+ 366 1
= 3150 0
add0 51
law 3152
subst 3151 51 1 232 3153
mulS 1 0
law 3155
subst 3149 711 1 3154 3156
intro 3157
gen 3158
mp 3141 3147 3159
mp 53 3137 3160
intro 3161
= 97 28
= 96 20
imp 3163 3164
= 112 11
imp 3166 1543
all 3167
spec 43 20 232
spec 3168 8 3169
spec 3165 0 3170
= 119 0
= 2407 0
spec 17 8 1968
subst 3173 16 11 3174 232
subst 3172 45 11 3175 2450
mp 39 3171 3176
intro 3177
gen 3178
gen 3179
gen 3180
mp 50 3162 3181
intro 3182
+ 20 147
= 3184 2293
imp 3185 40
imp 41 3186
all 3187
= 974 2
imp 3189 88
ind 41
subst 2792 2 0 920 232
subst 179 974 0 3192 2313
intro 3193
mp 3190 3191 3194
= 2402 12
inj 28 11
law 3197
+ 96 9
= 3199 0
subst 3200 2293 12 2945 232
= 0 3199
addS 20 0
law 3203
refl 3184
law 3205
subst 3202 3184 2402 3204 3206
subst 2405 3184 12 3201 3207
mp 3196 3198 3208
mp 39 232 3209
intro 3210
intro 3211
gen 3212
mp 3188 3195 3213
gen 3214
gen 3215
mp 44 3183 3216
intro 3217
+ 96 21
= 3219 0
+ 180 8
= 3221 0
+ 287 0
+ 20 97
= 3223 3224
spec 2586 20 2587
spec 3225 0 3226
= 3221 16
spec 2418 8 2419
refl 22
law 3230
subst 3228 21 295 3229 3231
subst 3222 296 34 3227 3232
= 0 3221
+ 180 0
+ 96 28
= 3235 3236
= 2720 2629
all 3238
spec 26 20 232
spec 3239 8 3240
spec 3237 0 3241
subst 3234 22 23 3242 3231
subst 3220 22 34 3233 3243
gen 3244
gen 3245
gen 3246
mp 38 3218 3247
intro 3248
+ 20 16
+ 119 20
= 0 3251
spec 3239 0 3240
spec 2585 8 3253
refl 29
law 3255
subst 3252 29 3250 3254 3256
= 3219 97
refl 23
law 3259
subst 3258 11 16 2323 3260
subst 3220 3250 29 3257 3261
subst 3222 23 29 3262 3242
gen 3263
gen 3264
gen 3265
mp 33 3249 3266
intro 3267
+ 21 147
+ 20 2293
= 3269 3270
imp 24 3271
all 3272
+ 11 1
+ 8 2
= 3274 3275
ind 24
+ 21 1
= 3278 0
= 21 28
= 0 974
refl 2
law 3282
subst 3281 2 0 920 3283
refl 11
law 3285
subst 3280 0 2 3284 3286
add0 11
law 3288
subst 3279 11 3275 3287 3289
mp 3276 3277 3290
+ 180 9
= 3292 0
s 22
s 3221
= 3295 0
s 23
s 3219
= 3298 0
+ 20 12
+ 96 2893
= 3301 97
= 0 2306
subst 3303 2293 12 2945 2371
refl 3300
law 3305
subst 3302 12 2293 3304 3306
= 0 3301
addS 20 11
law 3309
subst 3308 3300 3297 3310 3306
subst 3299 3300 3270 3307 3311
= 3295 147
refl 3294
law 3314
subst 3313 22 23 232 3315
subst 3296 3297 3270 3312 3316
addS 21 0
law 3318
subst 3293 3294 3270 3317 3319
intro 3320
gen 3321
mp 3273 3291 3322
gen 3323
gen 3324
mp 27 3268 3325
intro 3326
= 2293 345
imp 17 3328
all 3329
= 2 5
ind 17
= 0 968
refl 5
law 3334
subst 3333 5 0 1953 3335
subst 2790 0 5 3336 920
mp 3331 3332 3337
= 2893 0
s 16
= 0 298
spec 14 0 232
spec 13 8 3342
refl 345
law 3344
subst 3341 345 3340 3343 3345
= 2893 147
refl 12
law 3348
subst 3347 11 16 232 3349
subst 3339 3340 345 3346 3350
subst 2307 12 345 3351 2945
intro 3352
gen 3353
mp 3330 3338 3354
gen 3355
mp 19 3327 3356
intro 3357
+ 9 147
s 2293
= 3359 3360
imp 13 3361
all 3362
+ 147 1
= 3364 1973
ind 13
+ 9 1
= 3367 0
subst 2260 0 2 3284 2282
add0 147
law 3370
subst 3368 147 1973 3369 3371
mp 3365 3366 3372
+ 130 9
= 3374 0
s 10
s 2308
= 3377 0
s 12
s 2893
= 3380 147
refl 3379
law 3382
subst 3381 12 2293 3304 3383
= 3377 147
refl 3376
law 3386
subst 3385 10 12 232 3387
subst 3378 3379 3360 3384 3388
addS 9 0
law 3390
subst 3375 3376 3360 3389 3391
intro 3392
gen 3393
mp 3363 3373 3394
gen 3395
mp 15 3358 3396
intro 3397
+ 1 147
= 3399 147
imp 6 3400
all 3401
ind 6
mp 710 3403 926
+ 1 9
= 3405 0
s 5
s 968
= 3408 147
refl 3407
law 3410
subst 3409 5 0 232 3411
addS 1 0
law 3413
subst 3406 3407 147 3412 3414
intro 3415
gen 3416
mp 3402 3404 3417
mp 7 3398 3418
intro 3419
gen 920
mp 4 3420 3421"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((Nat.succ n2) = n1) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((Nat.succ n2) = n1) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n2)) → (n3 = (Nat.succ n2)))) → ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = n2)))))))) :=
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
