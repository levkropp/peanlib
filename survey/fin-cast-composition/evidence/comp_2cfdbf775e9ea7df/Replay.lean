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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 2 11
v n1
= 12 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
= 2 13
imp 20 21
imp 22 6
imp 15 23
imp 24 6
= 4 10
+ 11 2
= 27 4
imp 28 6
all 29
imp 30 6
s 2
= 32 13
imp 31 33
imp 26 34
imp 25 35
all 36
all 37
all 38"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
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
imp 166 83
imp 224 158
all 225
all 226
s 96
+ 228 0
= 229 20
imp 230 83
all 231
imp 232 83
+ 0 54
= 234 8
imp 233 235
= 28 96
imp 237 83
all 238
imp 239 83
= 0 8
imp 240 241
= 234 20
= 147 20
imp 243 244
= 147 8
imp 235 246
all 247
= 28 9
imp 249 83
all 250
imp 251 83
= 11 130
imp 253 83
all 254
imp 255 83
= 9 0
imp 256 257
imp 166 258
hyp
spec 173 147 260
spec 259 8 261
imp 135 83
= 229 8
imp 264 83
all 265
imp 266 83
imp 267 83
= 11 96
imp 269 83
all 270
imp 271 83
imp 268 272
spec 226 8 260
spec 273 147 274
+ 20 9
s 276
+ 277 0
= 278 276
imp 279 83
all 280
imp 281 83
+ 8 147
spec 143 283 260
+ 8 54
+ 285 130
+ 286 0
= 287 276
imp 288 83
all 289
imp 290 83
= 278 286
imp 292 83
all 293
imp 294 83
+ 96 130
s 296
+ 297 0
+ 20 54
+ 299 228
= 298 300
imp 301 83
all 302
imp 303 83
+ 300 0
= 305 8
imp 306 83
all 307
imp 308 83
= 298 8
imp 310 83
all 311
imp 312 83
imp 309 313
imp 304 314
+ 111 228
s 316
+ 317 0
= 318 20
imp 319 83
all 320
imp 321 83
= 318 8
imp 323 83
all 324
imp 325 83
imp 92 326
imp 322 327
all 328
+ 234 9
s 283
spec 109 331 260
spec 329 330 332
spec 315 283 333
+ 331 1
= 335 330
spec 293 1 260
+ 277 1
= 338 0
* 54 8
s 54
+ 340 341
+ 55 342
= 0 286
= 286 0
* 1 8
+ 346 54
+ 55 347
+ 340 54
+ 51 349
+ 348 350
+ 347 349
= 352 342
+ 54 1
= 354 54
+ 195 54
* 54 20
+ 357 54
+ 356 358
+ 357 341
= 359 360
+ 55 356
+ 51 358
+ 362 363
+ 55 360
= 364 365
imp 361 366
imp 355 367
* 1 96
+ 369 54
* 54 96
+ 371 54
+ 370 372
= 373 8
+ 55 370
+ 51 372
+ 375 376
+ 55 8
= 377 378
imp 374 379
imp 355 380
all 381
= 354 20
* 1 111
+ 384 54
* 54 111
+ 386 54
+ 385 387
= 388 8
+ 55 385
+ 51 387
+ 390 391
= 392 213
imp 389 393
imp 383 394
all 395
all 396
* 1 203
+ 398 54
+ 399 96
= 400 8
+ 55 399
+ 51 96
+ 402 403
= 404 213
imp 401 405
imp 383 406
all 407
all 408
all 409
+ 55 111
+ 411 403
= 412 213
imp 207 413
imp 383 414
all 415
all 416
all 417
all 418
+ 54 203
= 420 20
+ 411 211
= 422 213
imp 207 423
imp 421 424
all 425
all 426
all 427
all 428
all 429
spec 222 54 260
spec 430 1 431
spec 419 347 432
spec 410 349 433
spec 397 54 434
spec 382 342 435
spec 368 0 436
spec 3 54 260
mp 355 437 438
+ 54 54
= 440 341
+ 1 54
= 442 54
+ 51 54
+ 55 54
+ 444 445
+ 55 341
= 446 447
imp 441 448
imp 443 449
= 440 8
= 446 378
imp 451 452
imp 443 453
all 454
= 442 20
= 446 213
imp 451 457
imp 456 458
all 459
all 460
+ 54 96
= 462 8
+ 55 96
+ 444 464
= 465 213
imp 463 466
imp 456 467
all 468
all 469
all 470
+ 51 111
+ 472 464
= 473 213
imp 207 474
imp 456 475
all 476
all 477
all 478
all 479
+ 1 203
= 481 20
+ 472 211
= 483 213
imp 207 484
imp 482 485
all 486
all 487
all 488
all 489
all 490
spec 222 1 260
spec 491 54 492
spec 480 54 493
spec 471 54 494
spec 461 54 495
spec 455 341 496
spec 450 8 497
spec 6 54 260
mp 443 498 499
= 440 0
s 354
= 502 147
refl 502
law 504
subst 503 354 54 438 505
addS 54 1
law 507
subst 501 502 341 506 508
mp 441 500 509
mp 353 439 510
= 9 350
= 234 348
+ 340 356
= 285 514
= 130 0
+ 514 0
= 286 517
imp 516 518
imp 515 519
= 299 8
= 228 0
= 300 11
imp 522 523
imp 521 524
all 525
+ 96 54
= 527 8
+ 527 20
= 529 11
imp 183 530
imp 528 531
all 532
all 533
spec 190 234 260
spec 534 9 535
spec 526 348 536
spec 520 350 537
= 285 0
+ 346 1
+ 55 540
+ 51 347
+ 541 542
+ 540 347
= 544 347
+ 195 1
+ 546 356
= 547 356
+ 55 546
+ 51 356
+ 549 550
= 551 362
imp 548 552
imp 355 553
+ 369 1
+ 555 370
= 556 8
+ 55 555
+ 51 370
+ 558 559
= 560 378
imp 557 561
imp 355 562
all 563
+ 384 1
+ 565 385
= 566 8
+ 55 565
+ 51 385
+ 568 569
= 570 213
imp 567 571
imp 383 572
all 573
all 574
+ 398 1
+ 576 96
= 577 8
+ 55 576
+ 579 403
= 580 213
imp 578 581
imp 383 582
all 583
all 584
all 585
spec 419 540 432
spec 586 347 587
spec 575 54 588
spec 564 347 589
spec 554 0 590
mp 355 591 438
+ 1 1
= 593 1
+ 51 1
+ 595 444
= 596 444
imp 443 597
imp 594 598
= 442 8
+ 51 8
= 596 601
imp 600 602
imp 594 603
all 604
= 593 20
= 596 213
imp 600 607
imp 606 608
all 609
all 610
+ 1 96
= 612 8
+ 595 403
= 614 213
imp 613 615
imp 606 616
all 617
all 618
all 619
+ 472 403
= 621 213
imp 207 622
imp 606 623
all 624
all 625
all 626
all 627
spec 491 1 492
spec 628 1 629
spec 620 54 630
spec 611 1 631
spec 605 54 632
spec 599 8 633
spec 3 1 260
mp 594 634 635
mp 443 636 499
mp 545 592 637
= 54 542
= 0 541
+ 340 546
= 8 641
= 54 0
+ 641 0
= 285 644
imp 643 645
imp 642 646
= 299 11
imp 643 648
imp 40 649
all 650
spec 190 0 260
spec 189 54 652
spec 651 541 653
spec 647 542 654
= 0 641
= 641 0
add0 0
law 658
+ 0 540
+ 8 546
= 661 11
= 546 0
add0 1
law 664
= 546 2
spec 52 8 260
refl 540
law 668
subst 666 346 1 667 669
subst 663 593 1 665 670
refl 660
law 672
subst 662 540 1 671 673
+ 0 546
= 641 675
spec 56 0 260
refl 541
law 678
subst 676 55 0 677 679
subst 657 660 2 674 680
subst 657 2 0 659 681
subst 656 541 0 682 679
mp 640 655 683
= 54 347
+ 346 0
= 54 686
imp 643 687
spec 200 0 260
spec 199 54 689
spec 688 347 690
= 54 54
= 54 196
imp 643 693
+ 369 0
= 8 695
imp 88 696
all 697
spec 200 8 260
spec 698 54 699
spec 694 54 700
refl 54
law 702
mp 692 701 703
mp 685 691 704
mp 639 684 705
subst 539 543 348 638 706
mp 513 538 707
+ 54 8
+ 54 20
= 710 0
+ 340 1
+ 51 712
+ 542 713
+ 347 712
= 715 349
+ 357 1
+ 356 717
= 718 358
+ 51 717
+ 550 720
= 721 363
imp 719 722
imp 594 723
+ 371 1
+ 370 725
= 726 8
+ 51 725
+ 559 728
= 729 601
imp 727 730
imp 594 731
all 732
+ 386 1
+ 385 734
= 735 8
+ 51 734
+ 569 737
= 738 213
imp 736 739
imp 606 740
all 741
all 742
+ 51 399
+ 744 403
= 745 213
imp 401 746
imp 606 747
all 748
all 749
all 750
spec 628 347 629
spec 751 712 752
spec 743 1 753
spec 733 349 754
spec 724 0 755
mp 594 756 635
+ 55 1
+ 444 758
= 759 445
imp 355 760
imp 443 761
= 354 8
= 759 378
imp 763 764
imp 443 765
all 766
= 759 213
imp 763 768
imp 456 769
all 770
all 771
spec 471 1 494
spec 772 54 773
spec 767 54 774
spec 762 8 775
mp 443 776 499
mp 355 777 438
mp 716 757 778
= 8 713
+ 346 356
= 54 781
+ 781 0
= 710 783
imp 183 784
imp 782 785
= 54 8
= 96 0
= 462 11
imp 788 789
imp 787 790
all 791
= 710 11
imp 183 793
imp 787 794
all 795
all 796
spec 190 54 260
spec 797 8 798
spec 792 542 799
spec 786 713 800
mp 639 801 705
+ 346 717
= 0 803
= 803 0
+ 1 8
spec 6 8 260
+ 1 712
+ 1 717
= 809 5
= 717 0
+ 8 1
add0 8
law 813
= 717 2
spec 56 8 260
refl 712
law 817
subst 815 340 8 816 818
subst 811 812 8 814 819
refl 808
law 821
subst 810 712 8 820 822
+ 0 717
= 803 824
spec 52 0 260
refl 713
law 827
subst 825 51 1 826 828
subst 805 808 806 823 829
subst 805 806 8 807 830
subst 804 713 8 831 828
mp 780 802 832
subst 711 714 350 779 833
spec 193 8 260
subst 516 709 350 834 835
mp 512 708 836
subst 345 351 343 511 837
refl 330
law 839
subst 344 330 343 838 840
+ 51 540
+ 343 842
+ 342 540
= 844 342
+ 360 546
= 846 360
+ 51 546
+ 365 848
= 849 365
imp 847 850
imp 355 851
+ 371 341
+ 853 555
= 854 8
+ 55 853
+ 51 555
+ 856 857
= 858 378
imp 855 859
imp 355 860
all 861
+ 386 341
+ 863 565
= 864 8
+ 55 863
+ 51 565
+ 866 867
= 868 213
imp 865 869
imp 383 870
all 871
all 872
* 54 203
+ 874 341
+ 875 96
= 876 8
+ 55 875
+ 878 403
= 879 213
imp 877 880
imp 383 881
all 882
all 883
all 884
spec 419 342 432
spec 885 540 886
spec 873 54 887
spec 862 342 888
spec 852 0 889
mp 355 890 438
+ 341 1
= 892 341
+ 447 595
= 894 447
imp 893 895
imp 355 896
= 892 8
= 894 378
imp 898 899
imp 355 900
all 901
= 894 213
imp 898 903
imp 383 904
all 905
all 906
+ 341 96
= 908 8
+ 447 403
= 910 213
imp 909 911
imp 383 912
all 913
all 914
all 915
spec 419 341 432
spec 916 1 917
spec 907 54 918
spec 902 341 919
spec 897 8 920
mp 355 921 438
spec 3 341 260
mp 893 922 923
mp 845 891 924
= 1 842
= 331 343
+ 340 360
= 277 928
= 1 0
+ 928 0
= 338 931
imp 930 932
imp 929 933
= 297 8
+ 297 1
= 936 11
imp 930 937
imp 935 938
all 939
= 317 8
+ 317 20
= 942 11
imp 183 943
imp 941 944
all 945
all 946
spec 190 331 260
spec 947 1 948
spec 940 343 949
spec 934 842 950
= 277 0
+ 54 283
+ 54 276
= 954 0
+ 55 349
+ 542 956
+ 55 358
+ 550 958
= 959 365
imp 361 960
imp 443 961
+ 55 372
+ 559 963
= 964 378
imp 374 965
imp 443 966
all 967
+ 55 387
+ 569 969
= 970 213
imp 389 971
imp 456 972
all 973
all 974
+ 744 464
= 976 213
imp 401 977
imp 456 978
all 979
all 980
all 981
spec 480 347 493
spec 982 349 983
spec 975 54 984
spec 968 342 985
spec 962 0 986
mp 443 987 499
mp 353 988 510
= 283 956
= 276 0
= 954 783
imp 991 992
imp 782 993
= 296 0
+ 54 296
= 996 11
imp 995 997
imp 787 998
all 999
spec 797 283 798
spec 1000 542 1001
spec 994 956 1002
mp 639 1003 705
+ 713 348
+ 712 347
= 1006 349
+ 717 356
= 1008 358
+ 720 362
= 1010 958
imp 1009 1011
imp 443 1012
+ 725 370
= 1014 8
+ 728 375
= 1016 378
imp 1015 1017
imp 443 1018
all 1019
+ 734 385
= 1021 8
+ 737 390
= 1023 213
imp 1022 1024
imp 456 1025
all 1026
all 1027
+ 874 1
+ 1029 96
= 1030 8
+ 51 1029
+ 1032 464
= 1033 213
imp 1031 1034
imp 456 1035
all 1036
all 1037
all 1038
spec 480 712 493
spec 1039 347 1040
spec 1028 54 1041
spec 1020 349 1042
spec 1013 0 1043
mp 443 1044 499
+ 758 444
= 1046 445
imp 443 1047
imp 355 1048
= 1046 378
imp 600 1050
imp 355 1051
all 1052
= 1046 213
imp 600 1054
imp 383 1055
all 1056
all 1057
+ 758 403
= 1059 213
imp 613 1060
imp 383 1061
all 1062
all 1063
all 1064
spec 419 1 432
spec 1065 54 1066
spec 1058 54 1067
spec 1053 54 1068
spec 1049 8 1069
mp 355 1070 438
mp 443 1071 499
mp 1007 1045 1072
= 147 348
= 20 803
+ 803 0
= 276 1076
imp 257 1077
imp 1075 1078
= 296 11
imp 516 1080
imp 182 1081
all 1082
= 111 8
= 117 11
imp 183 1085
imp 1084 1086
all 1087
all 1088
spec 190 8 260
spec 1089 147 1090
spec 1083 713 1091
spec 1079 348 1092
mp 780 1093 832
= 709 0
+ 542 541
+ 347 540
= 1097 347
+ 356 546
= 1099 356
+ 550 549
= 1101 362
imp 1100 1102
imp 443 1103
+ 370 555
= 1105 8
+ 559 558
= 1107 378
imp 1106 1108
imp 443 1109
all 1110
+ 385 565
= 1112 8
+ 569 568
= 1114 213
imp 1113 1115
imp 456 1116
all 1117
all 1118
spec 982 540 983
spec 1119 54 1120
spec 1111 347 1121
spec 1104 0 1122
mp 443 1123 499
+ 444 595
= 1125 444
imp 355 1126
imp 594 1127
= 1125 601
imp 763 1129
imp 594 1130
all 1131
= 1125 213
imp 763 1133
imp 606 1134
all 1135
all 1136
+ 444 403
= 1138 213
imp 463 1139
imp 606 1140
all 1141
all 1142
all 1143
spec 628 54 629
spec 1144 1 1145
spec 1137 1 1146
spec 1132 54 1147
spec 1128 8 1148
mp 594 1149 635
mp 355 1150 438
mp 1098 1124 1151
= 709 783
imp 88 1153
imp 782 1154
spec 797 0 798
spec 796 542 1156
spec 1155 541 1157
mp 639 1158 705
mp 640 1159 683
subst 1095 1096 348 1152 1160
spec 193 0 260
subst 257 192 348 1161 1162
mp 1074 1094 1163
subst 991 1005 956 1073 1164
mp 990 1004 1165
subst 955 957 343 989 1166
spec 193 283 260
subst 952 953 343 1167 1168
mp 927 951 1169
= 1 540
= 1 686
imp 930 1172
spec 199 1 689
spec 1173 540 1174
= 1 1
= 1 196
imp 930 1177
spec 698 1 699
spec 1178 1 1179
refl 1
law 1181
mp 1176 1180 1182
mp 1171 1175 1183
mp 926 1170 1184
subst 339 843 343 925 1185
subst 339 343 330 841 1186
mp 336 337 1187
intro 1188
mp 295 334 1189
+ 285 0
= 1191 20
imp 1192 83
all 1193
imp 1194 83
+ 299 0
= 1196 96
imp 1197 83
all 1198
imp 1199 83
= 305 119
imp 1201 83
all 1202
imp 1203 83
imp 267 1204
imp 1200 1205
+ 527 0
= 1207 111
imp 1208 83
all 1209
imp 1210 83
+ 529 0
+ 111 8
= 1212 1213
imp 1214 83
all 1215
imp 1216 83
imp 92 1217
imp 1211 1218
all 1219
+ 111 54
+ 1221 0
= 1222 96
imp 1223 83
all 1224
imp 1225 83
+ 1221 20
+ 1227 0
= 1228 119
imp 1229 83
all 1230
imp 1231 83
imp 92 1232
imp 1226 1233
all 1234
all 1235
spec 128 234 260
spec 1236 8 1237
spec 1220 9 1238
spec 1206 147 1239
= 1196 8
imp 1241 83
all 1242
imp 1243 83
imp 539 1244
spec 94 234 260
spec 1245 8 1246
mp 235 1247 260
mp 1195 1240 1248
mp 135 1249 260
mp 291 1190 1250
mp 282 284 1251
intro 1252
mp 263 275 1253
mp 178 262 1254
s 9
+ 1256 0
= 1257 20
imp 1258 83
all 1259
imp 1260 83
imp 1261 83
s 130
+ 1263 0
= 1264 8
imp 1265 83
all 1266
imp 1267 83
imp 1268 83
imp 1269 256
spec 226 147 260
spec 1270 8 1271
+ 285 20
s 1273
+ 1274 0
= 1275 1273
imp 1276 83
all 1277
imp 1278 83
+ 234 8
spec 143 1280 260
+ 20 1256
+ 1282 0
= 1283 1273
imp 1284 83
all 1285
imp 1286 83
= 1275 1282
imp 1288 83
all 1289
imp 1290 83
+ 299 96
s 1292
+ 1293 0
+ 96 1263
= 1294 1295
imp 1296 83
all 1297
imp 1298 83
+ 1295 0
= 1300 8
imp 1301 83
all 1302
imp 1303 83
= 1294 8
imp 1305 83
all 1306
imp 1307 83
imp 1304 1308
imp 1299 1309
+ 527 111
s 1311
+ 1312 0
= 1313 20
imp 1314 83
all 1315
imp 1316 83
= 1313 8
imp 1318 83
all 1319
imp 1320 83
imp 92 1321
imp 1317 1322
all 1323
s 147
+ 8 1325
s 1280
spec 109 1327 260
spec 1324 1326 1328
spec 1310 1280 1329
+ 1327 1
= 1331 1326
spec 1289 1 260
+ 1274 1
= 1334 0
= 0 1282
= 1282 0
+ 346 341
+ 55 1338
+ 713 1339
+ 712 1338
= 1341 342
+ 195 341
+ 717 1343
= 1344 360
+ 55 1343
+ 720 1346
= 1347 365
imp 1345 1348
imp 443 1349
+ 369 341
+ 725 1351
= 1352 8
+ 55 1351
+ 728 1354
= 1355 378
imp 1353 1356
imp 443 1357
all 1358
+ 384 341
+ 734 1360
= 1361 8
+ 55 1360
+ 737 1363
= 1364 213
imp 1362 1365
imp 456 1366
all 1367
all 1368
spec 1039 1338 1040
spec 1369 54 1370
spec 1359 342 1371
spec 1350 0 1372
mp 443 1373 499
+ 1 341
= 1375 341
+ 51 341
+ 758 1377
= 1378 447
imp 1376 1379
imp 355 1380
= 1375 8
= 1378 378
imp 1382 1383
imp 355 1384
all 1385
= 1378 213
imp 1382 1387
imp 383 1388
all 1389
all 1390
spec 1065 341 1066
spec 1391 54 1392
spec 1386 341 1393
spec 1381 8 1394
mp 355 1395 438
spec 6 341 260
mp 1376 1396 1397
mp 1342 1374 1398
= 1325 1339
= 1256 0
= 1282 1076
imp 1401 1402
imp 1075 1403
= 1263 0
= 1295 11
imp 1405 1406
imp 182 1407
all 1408
spec 1089 1325 1090
spec 1409 713 1410
spec 1404 1339 1411
mp 780 1412 832
+ 54 147
+ 54 9
= 1415 0
+ 542 348
+ 347 347
= 1418 1338
+ 356 356
= 1420 1343
+ 550 362
= 1422 1346
imp 1421 1423
imp 443 1424
+ 370 370
= 1426 8
+ 559 375
= 1428 378
imp 1427 1429
imp 443 1430
all 1431
+ 385 385
= 1433 8
+ 569 390
= 1435 213
imp 1434 1436
imp 456 1437
all 1438
all 1439
spec 982 347 983
spec 1440 54 1441
spec 1432 1338 1442
spec 1425 0 1443
mp 443 1444 499
+ 444 444
= 1446 1377
imp 441 1447
imp 594 1448
= 1446 601
imp 451 1450
imp 594 1451
all 1452
= 1446 213
imp 451 1454
imp 606 1455
all 1456
all 1457
spec 1144 54 1145
spec 1458 1 1459
spec 1453 341 1460
spec 1449 8 1461
mp 594 1462 635
mp 441 1463 509
mp 1419 1445 1464
= 1415 783
imp 257 1466
imp 782 1467
+ 54 130
= 1469 11
imp 516 1470
imp 787 1471
all 1472
spec 797 147 798
spec 1473 542 1474
spec 1468 348 1475
mp 639 1476 705
mp 1074 1477 1163
subst 1416 1417 1339 1465 1478
spec 193 147 260
subst 1401 1414 1339 1479 1480
mp 1400 1413 1481
subst 1337 1340 343 1399 1482
refl 1326
law 1484
subst 1336 1326 343 1483 1485
= 1327 343
= 1274 928
= 1334 931
imp 930 1489
imp 1488 1490
= 1293 8
+ 1293 1
= 1493 11
imp 930 1494
imp 1492 1495
all 1496
= 1312 8
+ 1312 20
= 1499 11
imp 183 1500
imp 1498 1501
all 1502
all 1503
spec 190 1327 260
spec 1504 1 1505
spec 1497 343 1506
spec 1491 842 1507
= 1274 0
+ 54 1280
+ 54 1273
= 1511 0
= 1280 956
= 1273 0
= 1511 783
imp 1514 1515
imp 782 1516
= 1292 0
+ 54 1292
= 1519 11
imp 1518 1520
imp 787 1521
all 1522
spec 797 1280 798
spec 1523 542 1524
spec 1517 956 1525
mp 639 1526 705
+ 348 713
+ 362 720
= 1529 958
imp 719 1530
imp 355 1531
+ 375 728
= 1533 378
imp 727 1534
imp 355 1535
all 1536
+ 390 737
= 1538 213
imp 736 1539
imp 383 1540
all 1541
all 1542
spec 410 712 433
spec 1543 54 1544
spec 1537 349 1545
spec 1532 0 1546
mp 355 1547 438
mp 716 1548 778
= 1273 517
imp 183 1550
imp 515 1551
= 1292 11
imp 788 1553
imp 521 1554
all 1555
spec 534 8 535
spec 1556 348 1557
spec 1552 713 1558
mp 513 1559 707
mp 780 1560 832
subst 1514 1528 956 1549 1561
mp 1513 1527 1562
subst 1512 957 343 989 1563
spec 193 1280 260
subst 1509 1510 343 1564 1565
mp 1487 1508 1566
mp 926 1567 1184
subst 1335 843 343 925 1568
subst 1335 343 1326 1486 1569
mp 1332 1333 1570
intro 1571
mp 1291 1330 1572
= 28 285
imp 1574 83
all 1575
imp 1576 83
= 97 299
imp 1578 83
all 1579
imp 1580 83
+ 299 8
= 1300 1582
imp 1583 83
all 1584
imp 1585 83
imp 1268 1586
imp 1581 1587
= 112 527
imp 1589 83
all 1590
imp 1591 83
+ 527 8
= 118 1593
imp 1594 83
all 1595
imp 1596 83
imp 92 1597
imp 1592 1598
all 1599
+ 203 0
= 1601 96
imp 1602 83
all 1603
imp 1604 83
+ 203 20
+ 1606 0
= 1607 119
imp 1608 83
all 1609
imp 1610 83
imp 92 1611
imp 1605 1612
all 1613
all 1614
spec 128 8 260
spec 1615 234 1616
spec 1600 1325 1617
spec 1588 8 1618
= 8 234
imp 183 105
spec 94 8 260
spec 1621 234 1622
= 0 285
refl 234
law 1625
subst 1624 234 8 260 1626
mp 1620 1623 1627
mp 1577 1619 1628
mp 1261 1629 260
mp 1287 1573 1630
mp 1279 1281 1631
intro 1632
mp 1262 1272 1633
mp 252 1255 1634
intro 1635
gen 1636
gen 1637
spec 248 8 1638
spec 245 0 1639
mp 235 1640 260
intro 1641
= 192 20
imp 1643 83
all 1644
imp 1645 83
= 20 1
= 96 1
= 192 8
imp 1649 83
all 1650
imp 1651 83
s 111
+ 1653 0
= 1654 8
imp 1655 83
all 1656
imp 1657 83
imp 1652 1658
imp 1648 1659
= 8 1
imp 1652 166
imp 1661 1662
all 1663
imp 158 83
spec 180 0 260
spec 179 8 1666
+ 806 20
s 1668
+ 1669 0
= 1670 1668
imp 1671 83
all 1672
imp 1673 83
+ 5 8
spec 143 1675 260
+ 1582 0
= 1677 1668
imp 1678 83
all 1679
imp 1680 83
= 1670 1582
imp 1682 83
all 1683
imp 1684 83
+ 1 20
+ 1686 96
s 1687
+ 1688 0
= 1689 529
imp 1690 83
all 1691
imp 1692 83
= 1212 8
imp 1694 83
all 1695
imp 1696 83
= 1689 8
imp 1698 83
all 1699
imp 1700 83
imp 1697 1701
imp 1693 1702
+ 612 111
s 1704
+ 1705 0
= 1706 20
imp 1707 83
all 1708
imp 1709 83
= 1706 8
imp 1711 83
all 1712
imp 1713 83
imp 92 1714
imp 1710 1715
all 1716
s 1675
spec 109 1718 260
spec 1717 1191 1719
spec 1703 1675 1720
+ 1718 1
= 1722 1191
spec 1683 1 260
+ 1669 1
= 1725 0
= 0 1582
= 1582 0
+ 350 541
+ 349 540
= 1730 349
+ 358 546
= 1732 358
+ 363 549
= 1734 958
imp 1733 1735
imp 443 1736
+ 372 555
= 1738 8
+ 376 558
= 1740 378
imp 1739 1741
imp 443 1742
all 1743
+ 387 565
= 1745 8
+ 391 568
= 1747 213
imp 1746 1748
imp 456 1749
all 1750
all 1751
+ 874 54
+ 1753 96
= 1754 8
+ 51 1753
+ 1756 464
= 1757 213
imp 1755 1758
imp 456 1759
all 1760
all 1761
all 1762
spec 480 349 493
spec 1763 540 1764
spec 1752 54 1765
spec 1744 349 1766
spec 1737 0 1767
mp 443 1768 499
+ 445 595
= 1770 445
imp 355 1771
imp 355 1772
= 1770 378
imp 763 1774
imp 355 1775
all 1776
= 1770 213
imp 763 1778
imp 383 1779
all 1780
all 1781
+ 445 403
= 1783 213
imp 463 1784
imp 383 1785
all 1786
all 1787
all 1788
spec 419 54 432
spec 1789 1 1790
spec 1782 54 1791
spec 1777 54 1792
spec 1773 8 1793
mp 355 1794 438
mp 355 1795 438
mp 1731 1769 1796
= 285 350
+ 346 358
= 299 1799
+ 1799 0
= 1582 1801
imp 88 1802
imp 1800 1803
= 1221 8
= 1227 11
imp 183 1806
imp 1805 1807
all 1808
all 1809
spec 190 285 260
spec 1810 0 1811
spec 533 350 1812
spec 1804 541 1813
= 299 0
+ 713 542
+ 720 550
= 1817 363
imp 1009 1818
imp 594 1819
+ 728 559
= 1821 601
imp 1015 1822
imp 594 1823
all 1824
+ 737 569
= 1826 213
imp 1022 1827
imp 606 1828
all 1829
all 1830
+ 1032 403
= 1832 213
imp 1031 1833
imp 606 1834
all 1835
all 1836
all 1837
spec 628 712 629
spec 1838 347 1839
spec 1831 1 1840
spec 1825 349 1841
spec 1820 0 1842
mp 594 1843 635
mp 1007 1844 1072
= 299 1076
imp 643 1846
imp 1075 1847
= 527 11
imp 643 1849
imp 182 1850
all 1851
spec 1089 54 1090
spec 1852 713 1853
spec 1848 542 1854
mp 780 1855 832
= 354 0
+ 542 842
+ 550 848
= 1859 550
imp 1100 1860
imp 594 1861
+ 559 857
= 1863 601
imp 1106 1864
imp 594 1865
all 1866
+ 569 867
= 1868 213
imp 1113 1869
imp 606 1870
all 1871
all 1872
spec 751 540 752
spec 1873 1 1874
spec 1867 347 1875
spec 1862 0 1876
mp 594 1877 635
mp 1098 1878 1151
= 354 783
imp 930 1880
imp 782 1881
= 354 11
imp 930 1883
imp 787 1884
all 1885
spec 797 1 798
spec 1886 542 1887
spec 1882 842 1888
mp 639 1889 705
mp 926 1890 1184
subst 1857 1858 542 1879 1891
spec 193 1 260
subst 643 354 542 1892 1893
mp 639 1856 1894
subst 1815 1816 350 1845 1895
mp 1798 1814 1896
mp 640 1897 683
subst 1728 1729 956 1797 1898
refl 1191
law 1900
subst 1727 1191 956 1899 1901
+ 956 842
+ 958 848
= 1904 958
imp 1733 1905
imp 355 1906
+ 963 857
= 1908 378
imp 1739 1909
imp 355 1910
all 1911
+ 969 867
= 1913 213
imp 1746 1914
imp 383 1915
all 1916
all 1917
+ 55 1753
+ 1919 403
= 1920 213
imp 1755 1921
imp 383 1922
all 1923
all 1924
all 1925
spec 419 349 432
spec 1926 540 1927
spec 1918 54 1928
spec 1912 349 1929
spec 1907 0 1930
mp 355 1931 438
mp 1731 1932 1796
= 1718 956
+ 340 358
= 1669 1935
+ 1935 0
= 1725 1937
imp 930 1938
imp 1936 1939
= 1688 8
+ 1688 1
= 1942 11
imp 930 1943
imp 1941 1944
all 1945
= 1705 8
+ 1705 20
= 1948 11
imp 183 1949
imp 1947 1950
all 1951
all 1952
spec 190 1718 260
spec 1953 1 1954
spec 1946 956 1955
spec 1940 842 1956
= 1669 0
+ 54 1675
+ 54 1668
= 1960 0
+ 55 712
+ 542 1962
+ 55 717
+ 550 1964
= 1965 958
imp 719 1966
imp 443 1967
+ 55 725
+ 559 1969
= 1970 378
imp 727 1971
imp 443 1972
all 1973
+ 55 734
+ 569 1975
= 1976 213
imp 736 1977
imp 456 1978
all 1979
all 1980
spec 982 712 983
spec 1981 54 1982
spec 1974 349 1983
spec 1968 0 1984
mp 443 1985 499
mp 716 1986 778
= 1675 1962
= 1668 0
= 1960 783
imp 1989 1990
imp 782 1991
= 1687 0
+ 54 1687
= 1994 11
imp 1993 1995
imp 787 1996
all 1997
spec 797 1675 798
spec 1998 542 1999
spec 1992 1962 2000
mp 639 2001 705
+ 541 713
+ 540 712
= 2004 712
+ 546 717
= 2006 717
+ 549 720
= 2008 1964
imp 2007 2009
imp 355 2010
+ 555 725
= 2012 8
+ 558 728
= 2014 378
imp 2013 2015
imp 355 2016
all 2017
+ 565 734
= 2019 8
+ 568 737
= 2021 213
imp 2020 2022
imp 383 2023
all 2024
all 2025
spec 586 712 587
spec 2026 54 2027
spec 2018 712 2028
spec 2011 0 2029
mp 355 2030 438
+ 595 758
= 2032 758
imp 594 2033
imp 443 2034
= 593 8
= 2032 378
imp 2036 2037
imp 443 2038
all 2039
= 2032 213
imp 2036 2041
imp 456 2042
all 2043
all 2044
+ 595 464
= 2046 213
imp 613 2047
imp 456 2048
all 2049
all 2050
all 2051
spec 480 1 493
spec 2052 1 2053
spec 2045 54 2054
spec 2040 1 2055
spec 2035 8 2056
mp 443 2057 499
mp 594 2058 635
mp 2005 2031 2059
= 5 541
= 806 641
= 1668 644
imp 183 2063
imp 2062 2064
= 1686 8
= 1687 11
imp 788 2067
imp 2066 2068
all 2069
+ 612 20
= 2071 11
imp 183 2072
imp 613 2073
all 2074
all 2075
spec 190 5 260
spec 2076 8 2077
spec 2070 541 2078
spec 2065 713 2079
= 806 0
+ 842 541
+ 540 540
= 2083 540
+ 546 546
= 2085 546
+ 848 549
= 2087 549
imp 2086 2088
imp 443 2089
+ 555 555
= 2091 8
+ 857 558
= 2093 378
imp 2092 2094
imp 443 2095
all 2096
+ 565 565
= 2098 8
+ 867 568
= 2100 213
imp 2099 2101
imp 456 2102
all 2103
all 2104
+ 51 576
+ 2106 464
= 2107 213
imp 578 2108
imp 456 2109
all 2110
all 2111
all 2112
spec 480 540 493
spec 2113 540 2114
spec 2105 54 2115
spec 2097 540 2116
spec 2090 0 2117
mp 443 2118 499
+ 595 595
= 2120 595
imp 594 2121
imp 594 2122
= 2120 601
imp 2036 2124
imp 594 2125
all 2126
= 2120 213
imp 2036 2128
imp 606 2129
all 2130
all 2131
spec 620 1 630
spec 2132 1 2133
spec 2127 1 2134
spec 2123 8 2135
mp 594 2136 635
mp 594 2137 635
mp 2084 2119 2138
+ 346 546
= 1 2140
+ 2140 0
= 806 2142
imp 88 2143
imp 2141 2144
= 1 8
= 1686 11
imp 183 2147
imp 2146 2148
all 2149
all 2150
spec 190 1 260
spec 2151 0 2152
spec 2150 842 2153
spec 2145 541 2154
mp 926 2155 1184
mp 640 2156 683
subst 2081 2082 541 2139 2157
mp 2061 2080 2158
mp 780 2159 832
subst 1989 2003 1962 2060 2160
mp 1988 2002 2161
subst 1961 1963 956 1987 2162
spec 193 1675 260
subst 1958 1959 956 2163 2164
mp 1934 1957 2165
mp 926 2166 1184
subst 1726 1903 956 1933 2167
subst 1726 956 1191 1902 2168
mp 1723 1724 2169
intro 2170
mp 1685 1721 2171
= 1196 806
imp 2173 83
all 2174
imp 2175 83
= 1207 1686
imp 2177 83
all 2178
imp 2179 83
+ 1686 8
= 1212 2181
imp 2182 83
all 2183
imp 2184 83
imp 92 2185
imp 2180 2186
= 1222 612
imp 2188 83
all 2189
imp 2190 83
+ 612 8
= 1228 2192
imp 2193 83
all 2194
imp 2195 83
imp 92 2196
imp 2191 2197
all 2198
+ 203 54
+ 2200 0
= 2201 96
imp 2202 83
all 2203
imp 2204 83
+ 2200 20
+ 2206 0
= 2207 119
imp 2208 83
all 2209
imp 2210 83
imp 92 2211
imp 2205 2212
all 2213
all 2214
spec 128 285 260
spec 2215 5 2216
spec 2199 0 2217
spec 2187 8 2218
= 28 1
imp 2220 83
all 2221
imp 2222 83
= 97 1
imp 2224 83
all 2225
imp 2226 83
= 1207 806
imp 2228 83
all 2229
imp 2230 83
imp 1652 2231
imp 2227 2232
= 112 1
imp 2234 83
all 2235
imp 2236 83
= 118 806
imp 2238 83
all 2239
imp 2240 83
imp 92 2241
imp 2237 2242
all 2243
spec 1615 1 1616
spec 2244 54 2245
spec 2233 0 2246
spec 1621 1 1622
mp 1661 2248 260
mp 2223 2247 2249
mp 1652 2250 260
mp 2176 2219 2251
mp 158 2252 260
mp 1681 2172 2253
mp 1674 1676 2254
intro 2255
mp 1665 1667 2256
intro 2257
intro 2258
gen 2259
gen 2260
spec 1664 20 2261
spec 1660 8 2262
mp 1647 2263 260
mp 1646 2264 260
mp 233 260 2265
mp 235 1642 2266
intro 2267
imp 242 83
imp 236 2269
mp 242 260 260
intro 2271
intro 2272
mp 2270 260 2273
intro 2274
dne 2275
mp 242 2268 2276
intro 2277
mp 236 260 260
intro 2279
intro 2280
mp 2270 260 2281
intro 2282
dne 2283
mp 236 2278 2284
intro 2285
intro 2286
intro 2287
gen 2288
gen 2289
gen 2290
intro 2291
mp 1665 1667 260
mp 166 260 2293
intro 2294
dne 2295
intro 2296
gen 2297
gen 2298
mp 227 2292 2299
intro 2300
v n7
* 2302 8
+ 2303 203
* 202 8
+ 2305 111
+ 2304 2306
= 2307 0
* 204 0
+ 2309 206
+ 2302 202
* 2311 8
+ 203 111
+ 2312 2313
= 2314 0
+ 70 206
* 96 8
+ 2317 2313
+ 2317 0
= 2318 2319
refl 2316
law 2321
subst 2320 206 8 260 2322
+ 64 2313
= 2314 2324
refl 2310
law 2326
subst 2325 204 20 260 2327
subst 2315 2316 213 2323 2328
* 0 203
* 0 202
+ 96 111
+ 2331 2332
+ 2330 2333
= 0 2314
+ 2330 2331
+ 2336 2332
* 8 202
* 8 2302
+ 2338 2339
+ 2340 0
+ 2339 0
+ 2338 2342
= 2341 2343
* 20 2302
+ 2345 8
+ 2346 0
+ 2345 11
= 2347 2348
all 2349
spec 26 2330 260
spec 2350 2331 2351
spec 2344 2332 2352
+ 2336 206
+ 2340 2313
= 2355 2341
+ 0 203
= 1601 2357
spec 18 111 260
spec 2358 96 2359
refl 2354
law 2361
subst 2356 206 2332 2360 2362
+ 0 2313
= 2314 2364
= 2312 0
+ 203 202
* 2367 0
+ 202 2302
* 2369 8
= 2370 0
+ 210 208
+ 2305 2303
= 2373 0
+ 2330 208
+ 2338 2303
+ 2338 0
= 2376 2377
* 2302 0
* 0 2302
= 2379 2380
spec 66 202 260
spec 2381 0 2382
refl 2375
law 2384
subst 2378 208 2331 2383 2385
+ 0 2303
= 2373 2387
= 208 2331
spec 66 203 260
spec 2389 0 2390
refl 2372
law 2392
subst 2388 210 2330 2391 2393
subst 2374 2375 2336 2386 2394
* 2369 0
+ 208 2379
= 2396 2397
+ 2302 8
* 2399 0
+ 2379 59
= 2400 2401
all 2402
spec 80 203 260
spec 2403 202 2404
spec 2398 0 2405
subst 2371 2372 2336 2395 2406
= 2312 64
+ 2302 0
+ 0 2302
= 2409 2410
spec 18 202 260
spec 2411 203 2412
refl 2309
law 2414
subst 2408 204 2367 2413 2415
subst 2366 2368 2336 2407 2416
subst 2365 2309 2336 2417 2327
subst 2315 2354 2337 2363 2418
subst 2315 2337 2334 2353 2419
subst 2335 2310 2334 2420 2327
+ 2331 111
+ 2330 96
+ 2422 2423
+ 2339 203
+ 2338 111
+ 2425 2426
= 2427 0
+ 2330 2332
+ 2331 2429
+ 2339 2377
= 2431 2343
v n8
* 20 2433
+ 2434 11
+ 2434 0
+ 8 2436
= 2435 2437
all 2438
spec 37 2331 260
spec 2439 2330 2440
spec 2432 2332 2441
+ 111 2423
+ 2331 2443
+ 203 2426
+ 2339 2445
= 2446 2342
= 2445 0
+ 2330 206
+ 2338 2313
= 2450 2377
refl 2449
law 2452
subst 2451 206 2332 2360 2453
+ 203 2377
+ 2338 1601
= 2455 2456
+ 202 11
+ 202 0
+ 8 2459
= 2458 2460
all 2461
spec 37 111 260
spec 2462 2330 2463
spec 2457 96 2464
subst 2448 2449 2429 2454 2465
refl 2444
law 2467
subst 2447 2443 2429 2466 2468
+ 2425 0
+ 2339 1601
= 2470 2471
+ 2434 8
+ 2473 0
= 2474 2435
all 2475
spec 26 2331 260
spec 2476 111 2477
spec 2472 2423 2478
subst 2428 2444 2430 2469 2479
subst 2428 2430 2334 2442 2480
+ 2422 211
+ 2425 2306
= 2483 2470
+ 0 111
= 2306 2485
refl 211
law 2487
subst 2486 210 2330 2391 2488
refl 2482
law 2490
subst 2484 211 2423 2489 2491
+ 0 2306
= 2307 2493
= 2304 2357
refl 209
law 2496
subst 2495 208 2331 2383 2497
refl 212
law 2499
subst 2494 209 2422 2498 2500
subst 2308 2482 2424 2492 2501
subst 2308 2424 2334 2481 2502
subst 2308 2334 2310 2421 2503
subst 2308 2310 213 2329 2504
intro 2505
intro 2506
gen 2507
gen 2508
gen 2509
gen 2510
gen 2511
gen 2512
gen 2513
mp 223 2301 2514
intro 2515
+ 369 8
= 0 2517
= 2517 0
spec 6 0 260
= 2517 16
spec 52 20 260
refl 196
law 2523
subst 2521 195 1 2522 2524
subst 2519 5 0 2520 2525
subst 2518 196 0 2526 2524
subst 183 0 196 2527 260
intro 2528
gen 2529
gen 2530
gen 2531
mp 201 2516 2532
intro 2533
spec 18 0 260
spec 17 54 2535
s 2
s 812
= 2538 147
refl 2537
law 2540
subst 2539 2 0 659 2541
addS 0 1
law 2543
subst 539 2537 147 2542 2544
subst 1624 234 147 2545 1626
subst 257 234 192 2536 2546
gen 2547
mp 194 2534 2548
intro 2549
= 206 0
+ 8 20
+ 20 96
= 2553 28
refl 2552
law 2555
subst 2554 20 0 260 2556
+ 0 96
= 206 2558
refl 184
law 2560
subst 2559 96 8 260 2561
subst 2551 2552 11 2557 2562
intro 2563
intro 2564
gen 2565
gen 2566
gen 2567
gen 2568
mp 191 2550 2569
intro 2570
imp 241 83
spec 169 0 260
spec 168 8 2573
imp 105 83
imp 2575 272
spec 160 8 260
spec 2576 0 2577
mp 154 2578 260
mp 158 2574 2579
spec 1621 0 1622
refl 0
law 2582
subst 241 0 8 260 2583
mp 88 2581 2584
mp 92 260 2585
intro 2586
mp 2572 2580 2587
intro 2588
gen 2589
gen 2590
mp 181 2571 2591
intro 2592
= 131 20
imp 2594 83
all 2595
imp 2596 83
spec 143 8 260
imp 92 267
imp 233 2599
= 1654 20
imp 2601 83
all 2602
imp 2603 83
imp 92 1658
imp 2604 2605
all 2606
spec 109 9 260
spec 2607 0 2608
spec 2600 8 2609
imp 183 83
imp 2611 267
imp 105 2612
spec 169 8 260
spec 2613 0 2614
mp 92 2615 260
mp 162 2616 260
mp 166 2610 2617
mp 158 2618 260
mp 2597 2598 2619
intro 2620
dne 2621
intro 2622
intro 2623
gen 2624
gen 2625
mp 174 2593 2626
intro 2627
spec 152 0 260
mp 146 2629 260
= 1654 96
imp 2631 83
all 2632
imp 2633 83
spec 2632 0 260
+ 1653 8
= 2636 0
= 0 96
= 0 117
refl 119
law 2640
subst 2639 119 20 260 2641
refl 20
law 2643
subst 2638 20 119 2642 2644
= 2636 112
= 0 20
refl 8
law 2648
subst 2647 8 147 260 2649
+ 54 2558
+ 96 147
+ 111 9
= 0 2653
= 2653 0
+ 96 192
+ 111 709
= 2657 0
+ 54 97
+ 54 1213
= 2660 192
= 112 2485
spec 18 96 260
spec 2662 0 2663
refl 2659
law 2665
subst 2661 97 2558 2664 2666
+ 111 192
+ 54 112
= 2668 2669
+ 203 11
+ 8 1601
= 2671 2672
all 2673
spec 37 96 260
spec 2674 54 2675
spec 2670 0 2676
subst 2658 2659 2651 2667 2677
= 2653 112
refl 2652
law 2680
subst 2679 147 192 2547 2681
subst 2655 2656 2651 2678 2682
subst 2654 2652 2651 2683 2681
+ 462 0
+ 54 111
+ 2686 8
= 2687 0
+ 2686 0
= 2689 2669
+ 709 0
+ 54 11
= 2691 2692
all 2693
spec 26 54 260
spec 2694 96 2695
spec 2690 0 2696
subst 2688 2659 2651 2667 2697
= 2636 16
= 1653 0
spec 2662 54 2663
= 0 1221
= 1221 0
+ 96 1
s 2704
+ 111 1
s 2706
= 2707 147
add0 96
law 2709
refl 2705
law 2711
subst 2708 2704 96 2710 2712
addS 96 1
law 2714
subst 2703 2705 228 2713 2715
refl 527
law 2717
subst 2702 527 228 2716 2718
subst 2700 527 462 2701 2719
refl 229
law 2721
subst 2699 228 462 2720 2722
subst 2637 2685 2651 2698 2723
subst 2637 2651 2652 2684 2724
subst 2646 147 8 2650 2725
subst 2637 119 20 2645 2726
mp 230 2635 2727
intro 2728
mp 2634 260 2729
intro 2730
gen 2731
mp 150 2630 2732
intro 2733
dne 2734
mp 233 260 2735
intro 2736
= 96 97
subst 241 0 1 260 2583
= 0 2704
+ 20 1
add0 20
law 2742
refl 2741
law 2744
subst 2740 2741 20 2743 2745
subst 2738 1 0 2739 2746
subst 788 28 8 260 2747
mp 40 260 2748
intro 2749
dne 2750
mp 233 260 2751
intro 2752
mp 146 2737 2753
intro 2754
dne 2755
mp 233 260 2756
intro 2757
gen 2758
mp 91 260 2759
intro 2760
dne 2761
intro 2762
intro 2763
gen 2764
gen 2765
mp 170 2628 2766
intro 2767
imp 224 256
all 2769
imp 160 2770
all 2771
imp 86 83
= 11 1
imp 2774 83
all 2775
imp 2776 83
imp 2773 2777
all 2778
ind 160
spec 86 0 260
mp 86 260 2781
intro 2782
dne 2783
intro 2784
gen 2785
mp 2779 2780 2786
= 28 228
imp 2788 83
all 2789
imp 2790 83
= 11 1653
imp 2792 83
all 2793
imp 2794 83
spec 137 0 260
spec 136 20 2796
= 112 8
imp 2798 83
all 2799
imp 2800 83
imp 2801 83
= 11 111
imp 2803 83
all 2804
imp 2805 83
imp 2802 2806
spec 2807 0 260
= 1654 9
imp 2809 83
all 2810
imp 2811 83
imp 2801 2812
spec 137 20 260
spec 2813 0 2814
mp 105 2815 260
subst 1658 147 8 2650 2816
mp 233 260 2817
intro 2818
mp 2575 2808 2819
mp 272 2797 2820
subst 2795 147 8 2650 2821
mp 2791 260 2822
intro 2823
gen 2824
mp 150 2630 2825
intro 2826
dne 2827
mp 256 260 2828
intro 2829
= 11 228
imp 2831 83
all 2832
imp 2833 83
spec 86 9 260
subst 2834 1 0 2739 2835
mp 256 260 2836
intro 2837
mp 146 2830 2838
intro 2839
dne 2840
intro 2841
gen 2842
intro 2843
gen 2844
mp 2772 2787 2845
mp 161 2768 2846
intro 2847
= 147 1
imp 2849 83
= 9 147
imp 2851 83
all 2852
imp 2853 83
imp 2850 2854
imp 152 2855
all 2856
imp 1176 83
= 1 147
imp 2859 83
all 2860
imp 2861 83
imp 2858 2862
ind 152
mp 1176 260 1182
intro 2865
dne 2866
intro 2867
mp 2863 2864 2868
= 147 147
spec 2852 0 260
refl 147
law 2872
mp 2870 2871 2873
intro 2874
intro 2875
intro 2876
gen 2877
mp 2857 2869 2878
mp 153 2848 2879
intro 2880
nz 0
law 2882
= 283 812
+ 0 9
= 2885 2
= 9 1
imp 2886 2887
+ 0 130
= 2889 16
= 130 8
imp 2890 2891
all 2892
spec 49 147 260
spec 2893 1 2894
spec 2888 8 2895
+ 130 8
= 2897 0
= 0 2741
refl 812
law 2900
subst 2899 812 8 814 2901
subst 2898 8 812 2902 260
+ 54 16
= 0 2897
+ 710 8
= 2906 0
+ 54 21
= 2908 192
= 28 45
spec 18 8 260
spec 2910 0 2911
refl 2692
law 2913
subst 2909 11 16 2912 2914
+ 710 0
+ 54 28
= 2916 2917
spec 2694 8 2695
spec 2918 0 2919
subst 2907 2692 2904 2915 2920
= 2897 16
spec 2910 54 2911
= 0 299
s 2741
= 2925 147
refl 2538
law 2927
subst 2926 812 8 814 2928
addS 8 1
law 2930
subst 1815 2538 9 2929 2931
refl 285
law 2933
subst 2924 285 9 2932 2934
subst 516 285 709 2923 2935
refl 10
law 2937
subst 2922 9 709 2936 2938
subst 2898 2691 2904 2921 2939
subst 2905 10 2904 2940 2938
+ 8 192
+ 20 709
= 2943 0
+ 20 192
= 2945 2917
+ 96 11
+ 8 97
= 2947 2948
all 2949
spec 37 8 260
spec 2950 54 2951
spec 2946 0 2952
subst 2944 2692 2904 2915 2953
= 276 28
refl 283
law 2956
subst 2955 147 192 2547 2957
subst 991 2942 2904 2954 2958
subst 991 2904 10 2941 2959
subst 991 10 812 2903 2960
mp 2884 2896 2961
mp 2849 2883 2962
mp 83 260 2963
intro 2964
gen 2965
mp 141 260 2966
intro 2967
dne 2968
intro 2969
gen 2970
mp 144 2881 2971
intro 2972
= 229 130
imp 2974 83
all 2975
imp 2976 83
spec 2975 0 260
+ 228 8
= 2979 147
= 0 119
refl 28
law 2982
subst 2981 28 8 260 2983
subst 2647 8 28 2984 2649
= 2979 0
+ 54 45
s 28
s 119
= 0 2989
= 2989 0
+ 45 54
+ 8 96
+ 2993 54
= 2994 0
+ 0 710
= 2942 2692
spec 37 0 260
spec 36 54 2998
spec 2997 20 2999
+ 0 299
+ 8 527
= 3002 11
= 97 2558
spec 18 20 260
spec 3004 54 3005
refl 3001
law 3007
subst 3003 299 710 3006 3008
+ 2993 0
= 3010 2948
spec 26 0 260
spec 25 20 3012
spec 3011 54 3013
subst 2995 3001 2996 3009 3014
subst 2995 2996 2987 3000 3015
s 45
= 0 2994
+ 45 1
s 3019
+ 2993 1
s 3021
= 3022 147
add0 45
law 3024
refl 3020
law 3026
subst 3023 3019 45 3025 3027
addS 45 1
law 3029
subst 2995 3020 3017 3028 3030
refl 2992
law 3032
subst 3018 2992 3017 3031 3033
= 2989 147
spec 3004 0 3005
refl 2988
law 3037
subst 3035 28 45 3036 3038
subst 2991 3017 2992 3034 3039
subst 2991 2992 2987 3016 3040
subst 2990 2988 2987 3041 3038
+ 462 8
= 3043 0
+ 54 119
= 3045 192
refl 2917
law 3047
subst 3046 28 45 3036 3048
= 2685 2659
spec 2694 20 2695
spec 3050 0 3051
subst 3044 2917 2987 3049 3052
= 2979 16
= 0 527
= 527 0
= 2705 147
refl 2925
law 3058
subst 3057 2741 20 2743 3059
addS 20 1
law 3061
subst 3056 2925 130 3060 3062
refl 299
law 3064
subst 3055 299 130 3063 3065
subst 522 299 710 3006 3066
refl 131
law 3068
subst 3054 130 710 3067 3069
subst 2986 2916 2987 3053 3070
subst 2986 2987 2988 3042 3071
subst 2980 28 8 2985 3072
mp 132 2978 3073
intro 3074
mp 2977 260 3075
intro 3076
gen 3077
mp 91 260 3078
intro 3079
dne 3080
intro 3081
gen 3082
gen 3083
mp 138 2973 3084
intro 3085
+ 203 96
+ 3087 0
= 3088 117
imp 3089 83
all 3090
imp 3091 83
+ 202 111
+ 3093 0
= 3094 3087
imp 3095 83
all 3096
imp 3097 83
+ 3087 11
= 3099 117
spec 3096 11 260
+ 3093 21
= 3102 2558
+ 203 8
= 0 203
+ 202 20
= 0 3106
refl 3104
law 3108
subst 3107 3104 111 260 3109
refl 111
law 3111
subst 3105 111 3104 3110 3112
+ 3106 0
= 3102 3114
= 0 1213
refl 97
law 3117
subst 3116 97 20 260 3118
subst 2638 20 97 3119 2644
= 3102 0
+ 96 203
+ 8 3122
+ 0 3123
+ 3104 97
+ 3106 1213
= 0 3126
= 3126 0
+ 8 203
+ 3129 2558
+ 20 202
+ 8 111
+ 3131 3132
= 3133 0
+ 0 3122
+ 8 3135
spec 2950 0 2951
spec 35 3122 3137
+ 203 2558
+ 8 3139
+ 202 3132
+ 20 3141
= 3142 28
= 3141 0
+ 0 3087
+ 8 3093
= 3146 11
+ 0 202
= 2459 3148
spec 18 203 260
spec 3149 96 3150
refl 3145
law 3152
subst 3147 3087 3122 3151 3153
+ 2302 11
+ 8 2409
= 3155 3156
all 3157
spec 37 203 260
spec 3158 0 3159
spec 2461 96 3160
subst 3144 3145 3135 3154 3161
refl 3140
law 3163
subst 3143 3139 3135 3162 3164
+ 3131 0
+ 20 2459
= 3166 3167
+ 119 0
= 3169 2947
all 3170
spec 26 8 260
spec 3171 203 3172
spec 3168 2558 3173
subst 3134 3140 3136 3165 3174
subst 3134 3136 3124 3138 3175
+ 3129 97
+ 3131 1213
= 3178 3166
refl 3177
law 3180
subst 3179 97 2558 2664 3181
+ 0 1213
= 3126 3183
spec 3149 8 3150
refl 3125
law 3186
subst 3184 3104 3129 3185 3187
subst 3128 3177 3130 3182 3188
subst 3128 3130 3124 3176 3189
subst 3127 3125 3124 3190 3187
+ 3122 16
+ 111 202
+ 3193 2552
= 3194 0
+ 0 3129
+ 96 3196
+ 8 3131
+ 111 3198
= 3199 0
+ 96 3129
+ 0 3201
+ 111 3131
+ 8 3203
= 3204 11
+ 111 28
+ 20 112
= 3206 3207
spec 2674 8 2675
spec 3208 203 3209
refl 3202
law 3211
subst 3205 3201 3123 3210 3212
+ 111 11
+ 8 112
= 3214 3215
spec 2674 0 2675
spec 3216 3129 3217
subst 3200 3202 3124 3213 3218
+ 203 16
+ 96 3220
+ 202 2552
+ 111 3222
= 3223 112
= 3222 0
+ 0 3104
+ 8 3106
= 3227 11
refl 3226
law 3229
subst 3228 3104 3129 3185 3230
spec 2461 8 3160
subst 3225 3226 3196 3231 3232
refl 3221
law 3234
subst 3224 3220 3196 3233 3235
+ 3193 0
+ 111 2459
= 3237 3238
+ 3104 0
= 3240 2671
all 3241
spec 26 96 260
spec 3242 203 3243
spec 3239 16 3244
subst 3195 3221 3197 3236 3245
subst 3195 3197 3124 3219 3246
+ 3122 11
+ 3193 21
= 3249 3237
refl 3248
law 3251
subst 3250 11 16 2912 3252
+ 0 21
= 3102 3254
refl 3099
law 3256
subst 3255 3087 3122 3151 3257
subst 3121 3248 3192 3253 3258
subst 3121 3192 3124 3247 3259
subst 3121 3124 3125 3191 3260
subst 3115 97 20 3120 3261
subst 3103 3104 111 3113 3262
mp 3100 3101 3263
intro 3264
mp 3098 260 3265
intro 3266
gen 3267
mp 100 260 3268
intro 3269
dne 3270
mp 3092 260 3271
intro 3272
gen 3273
mp 115 260 3274
intro 3275
dne 3276
intro 3277
intro 3278
gen 3279
gen 3280
gen 3281
gen 3282
mp 129 3086 3283
intro 3284
= 112 20
imp 3286 83
all 3287
imp 3288 83
= 3214 20
spec 1603 11 260
+ 203 21
= 3292 0
= 3292 16
= 0 111
= 0 1606
refl 1213
law 3297
subst 3296 1213 96 260 3298
refl 96
law 3300
subst 3295 96 1213 3299 3301
+ 0 3132
+ 1213 0
+ 1606 8
= 0 3305
= 3305 0
+ 3132 0
+ 20 203
+ 3309 8
= 3310 0
+ 8 2485
spec 35 111 3137
+ 20 3104
= 3314 28
spec 2358 0 2359
refl 3215
law 3317
subst 3315 112 2485 3316 3318
+ 3309 0
+ 20 1601
= 3320 3321
spec 3171 111 3172
spec 3322 0 3323
subst 3311 3215 3312 3319 3324
subst 3311 3312 3303 3313 3325
= 3305 16
spec 2358 8 2359
refl 3304
law 3329
subst 3327 1213 3132 3328 3330
subst 3307 3308 3303 3326 3331
subst 3306 3304 3303 3332 3330
+ 111 16
+ 203 2552
= 3335 0
+ 8 1606
= 3337 11
refl 3183
law 3339
subst 3338 1213 3132 3328 3340
spec 2462 0 2463
spec 2673 8 3342
subst 3336 3183 3303 3341 3343
= 3292 1601
refl 3214
law 3346
subst 3345 11 16 2912 3347
subst 3293 3334 3303 3344 3348
subst 3293 3303 3304 3333 3349
subst 3294 1213 96 3302 3350
subst 3293 97 20 3120 3351
mp 3290 3291 3352
intro 3353
mp 1605 260 3354
intro 3355
gen 3356
mp 100 260 3357
intro 3358
dne 3359
mp 3289 260 3360
intro 3361
gen 3362
mp 100 260 3363
intro 3364
dne 3365
intro 3366
intro 3367
gen 3368
gen 3369
gen 3370
mp 110 3285 3371
intro 3372
= 812 0
spec 90 1 260
= 2741 0
subst 3376 8 0 260 814
mp 3374 3375 3377
intro 3378
intro 3379
gen 3380
gen 3381
mp 95 3373 3382
intro 3383
spec 84 0 260
mp 6 3385 2520
intro 3386
gen 3387
mp 87 3384 3388
intro 3389
* 184 8
= 3391 0
* 0 21
* 8 184
= 3394 0
* 0 20
+ 3396 64
* 8 96
* 8 20
+ 3398 3399
= 3400 0
+ 70 64
+ 2317 3399
= 3403 2319
spec 66 0 260
spec 65 8 3405
refl 3402
law 3407
subst 3404 64 59 3406 3408
+ 0 3399
= 3400 3410
spec 65 20 3405
refl 3397
law 3413
subst 3411 3396 70 3412 3414
subst 3401 3402 77 3409 3415
* 8 97
+ 3398 59
= 3417 3418
spec 74 0 260
spec 73 20 3420
spec 3419 8 3421
subst 3395 3397 77 3416 3422
* 184 0
* 0 184
= 3424 3425
spec 66 21 260
spec 3426 0 3427
subst 3392 3393 77 3423 3428
gen 3429
gen 3430
gen 3431
mp 81 3390 3432
intro 3433
* 20 283
* 20 147
+ 69 3436
= 3435 3437
imp 72 3438
all 3439
* 8 2
* 8 1
+ 59 3442
= 3441 3443
ind 72
* 20 812
= 3446 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3450 3451
* 20 1
= 0 3453
mul0 8
law 3455
refl 3442
law 3457
subst 3454 3442 1 3456 3458
refl 3449
law 3460
subst 3452 1 3442 3459 3461
= 0 3450
add0 59
law 3464
subst 3463 3449 59 3465 3461
subst 3448 3449 3443 3462 3466
= 3446 70
refl 3441
law 3469
subst 3468 2 0 659 3470
subst 3447 59 3443 3467 3471
mp 3444 3445 3472
* 96 276
= 3474 0
* 20 12
s 21
* 96 3477
= 3478 0
+ 68 20
* 96 21
+ 3481 96
= 3482 0
+ 71 20
* 96 20
+ 3485 2317
+ 3486 96
= 3487 0
+ 70 20
+ 69 3489
+ 2317 96
+ 3485 3491
+ 3485 0
= 3492 3493
* 96 9
= 0 3495
mulS 20 0
law 3497
refl 3436
law 3499
subst 3496 3436 3489 3498 3500
refl 3490
law 3502
subst 3494 3489 3436 3501 3503
+ 3486 0
+ 3485 2319
= 3505 3506
* 111 96
+ 3508 8
+ 3509 0
+ 3508 11
= 3510 3511
all 3512
spec 26 69 260
spec 3513 70 3514
spec 3507 20 3515
subst 3488 3490 3437 3504 3516
= 3482 2558
refl 3480
law 3519
subst 3518 68 71 260 3520
subst 3483 3484 3437 3517 3521
mulS 20 11
law 3523
subst 3479 3480 3437 3522 3524
* 96 0
= 3474 3526
addS 8 0
law 3528
refl 3435
law 3530
subst 3527 283 12 3529 3531
subst 3475 3476 3437 3525 3532
intro 3533
gen 3534
mp 3440 3473 3535
gen 3536
gen 3537
mp 75 3434 3538
intro 3539
* 8 147
* 147 8
= 3541 3542
imp 65 3543
all 3544
* 0 1
= 3546 51
ind 65
= 3442 0
= 0 346
refl 51
law 3551
subst 3550 51 1 826 3552
mul0 0
law 3554
subst 3549 1 51 3553 3555
mp 3547 3548 3556
* 20 9
= 3558 0
+ 59 8
+ 69 20
= 3561 0
+ 64 8
* 9 20
= 0 3564
spec 62 0 260
spec 61 8 3566
refl 3542
law 3568
subst 3565 3542 3563 3567 3569
= 3561 45
refl 3560
law 3572
subst 3571 59 64 260 3573
subst 3562 3563 3542 3570 3574
mulS 8 0
law 3576
subst 3559 3560 3542 3575 3577
intro 3578
gen 3579
mp 3545 3557 3580
gen 3581
mp 67 3540 3582
intro 3583
* 9 147
+ 3541 147
= 3585 3586
imp 61 3587
all 3588
* 147 1
+ 3546 1
= 3590 3591
ind 61
* 9 1
= 3594 0
+ 3442 1
= 0 3596
add0 3546
law 3598
refl 3591
law 3600
subst 3597 3591 3546 3599 3601
= 0 3442
refl 3546
law 3604
subst 3603 3546 1 3555 3605
subst 930 3546 3591 3602 3606
mul0 147
law 3608
subst 3595 1 3591 3607 3609
mp 3592 3593 3610
* 130 9
= 3612 0
+ 58 9
* 130 8
+ 3615 130
= 3616 0
+ 60 9
+ 69 8
+ 3619 130
= 3620 0
+ 60 8
s 3622
+ 3619 20
s 3624
= 3625 0
+ 3560 0
s 3627
+ 3561 8
s 3629
= 3630 0
+ 3560 147
+ 3561 9
= 3633 2885
= 0 3558
refl 3541
law 3636
subst 3635 3541 3560 3577 3637
refl 3632
law 3639
subst 3634 3560 3541 3638 3640
= 0 3633
addS 3560 0
law 3643
subst 3642 3632 3628 3644 3640
subst 3631 3632 3586 3641 3645
= 3625 147
+ 3619 0
+ 3451 8
= 3648 3649
+ 3485 8
+ 3651 0
+ 3493 8
= 3652 3653
all 3654
spec 32 59 260
spec 3655 0 3656
spec 3650 8 3657
refl 3623
law 3659
subst 3647 3622 3627 3658 3660
subst 3626 3628 3586 3646 3661
addS 60 8
law 3663
subst 3621 3623 3586 3662 3664
= 3616 2889
refl 3614
law 3667
subst 3666 58 60 260 3668
subst 3617 3618 3586 3665 3669
mulS 9 0
law 3671
subst 3613 3614 3586 3670 3672
intro 3673
gen 3674
mp 3589 3611 3675
gen 3676
mp 63 3584 3677
intro 3678
* 54 147
= 3680 147
imp 56 3681
all 3682
* 54 1
= 3684 1
ind 56
mul0 54
law 3687
mp 3685 3686 3688
* 54 9
= 3690 0
= 349 0
s 758
s 712
= 3694 0
s 55
s 340
= 3697 147
refl 3696
law 3699
subst 3698 55 0 260 3700
= 3694 147
add0 55
law 3703
refl 3693
law 3705
subst 3702 758 55 3704 3706
subst 3695 3696 147 3701 3707
addS 55 1
law 3709
subst 3692 3693 147 3708 3710
mulS 54 0
law 3712
subst 3691 445 147 3711 3713
intro 3714
gen 3715
mp 3683 3689 3716
mp 57 3679 3717
intro 3718
* 1 147
= 3720 1
imp 52 3721
all 3722
* 1 1
= 3724 1
ind 52
mul0 1
law 3727
mp 3725 3726 3728
* 1 9
= 3730 0
= 540 0
add0 51
law 3733
subst 3732 51 1 260 3734
mulS 1 0
law 3736
subst 3731 595 1 3735 3737
intro 3738
gen 3739
mp 3723 3729 3740
mp 53 3719 3741
intro 3742
= 97 28
= 96 20
imp 3744 3745
= 112 11
imp 3747 1084
all 3748
spec 43 20 260
spec 3749 8 3750
spec 3746 0 3751
= 119 0
= 2993 0
spec 17 8 2535
subst 3754 16 11 3755 260
subst 3753 45 11 3756 3036
mp 39 3752 3757
intro 3758
gen 3759
gen 3760
gen 3761
mp 50 3743 3762
intro 3763
+ 20 147
= 3765 283
imp 3766 40
imp 41 3767
all 3768
= 812 2
imp 3770 88
ind 41
subst 3376 2 0 659 260
subst 183 812 0 3773 2902
intro 3774
mp 3771 3772 3775
= 2988 12
inj 28 11
law 3778
+ 96 9
= 3780 0
subst 3781 283 12 3529 260
= 0 3780
addS 20 0
law 3784
refl 3765
law 3786
subst 3783 3765 2988 3785 3787
subst 2991 3765 12 3782 3788
mp 3777 3779 3789
mp 39 260 3790
intro 3791
intro 3792
gen 3793
mp 3769 3776 3794
gen 3795
gen 3796
mp 44 3764 3797
intro 3798
+ 96 21
= 3800 0
+ 184 8
= 3802 0
+ 2552 0
+ 2553 0
+ 20 97
= 3805 3806
spec 3171 20 3172
spec 3807 0 3808
= 3802 16
spec 3004 8 3005
refl 22
law 3812
subst 3810 21 2552 3811 3813
subst 3803 3804 34 3809 3814
= 0 3802
+ 184 0
+ 96 28
= 3817 3818
= 3304 3214
all 3820
spec 26 20 260
spec 3821 8 3822
spec 3819 0 3823
subst 3816 22 23 3824 3813
subst 3801 22 34 3815 3825
gen 3826
gen 3827
gen 3828
mp 38 3799 3829
intro 3830
+ 20 16
+ 119 20
= 0 3833
spec 3821 0 3822
spec 3170 8 3835
refl 29
law 3837
subst 3834 29 3832 3836 3838
= 3800 97
refl 23
law 3841
subst 3840 11 16 2912 3842
subst 3801 3832 29 3839 3843
subst 3803 23 29 3844 3824
gen 3845
gen 3846
gen 3847
mp 33 3831 3848
intro 3849
+ 21 147
+ 20 283
= 3851 3852
imp 24 3853
all 3854
+ 11 1
+ 8 2
= 3856 3857
ind 24
+ 21 1
= 3860 0
= 21 28
= 0 812
refl 2
law 3864
subst 3863 2 0 659 3865
refl 11
law 3867
subst 3862 0 2 3866 3868
add0 11
law 3870
subst 3861 11 3857 3869 3871
mp 3858 3859 3872
+ 184 9
= 3874 0
s 22
s 3802
= 3877 0
s 23
s 3800
= 3880 0
+ 20 12
+ 96 3477
= 3883 97
= 0 276
subst 3885 283 12 3529 2957
refl 3882
law 3887
subst 3884 12 283 3886 3888
= 0 3883
addS 20 11
law 3891
subst 3890 3882 3879 3892 3888
subst 3881 3882 3852 3889 3893
= 3877 147
refl 3876
law 3896
subst 3895 22 23 260 3897
subst 3878 3879 3852 3894 3898
addS 21 0
law 3900
subst 3875 3876 3852 3899 3901
intro 3902
gen 3903
mp 3855 3873 3904
gen 3905
gen 3906
mp 27 3850 3907
intro 3908
+ 147 8
= 283 3910
imp 17 3911
all 3912
= 2 5
ind 17
= 0 806
refl 5
law 3917
subst 3916 5 0 2520 3918
subst 3374 0 5 3919 659
mp 3914 3915 3920
= 3477 0
s 16
+ 9 20
= 0 3924
spec 14 0 260
spec 13 8 3926
refl 3910
law 3928
subst 3925 3910 3923 3927 3929
= 3477 147
refl 12
law 3932
subst 3931 11 16 260 3933
subst 3922 3923 3910 3930 3934
subst 991 12 3910 3935 3529
intro 3936
gen 3937
mp 3913 3921 3938
gen 3939
mp 19 3909 3940
intro 3941
+ 9 147
= 3943 331
imp 13 3944
all 3945
+ 147 1
= 3947 2537
ind 13
+ 9 1
= 3950 0
subst 2851 0 2 3866 2873
add0 147
law 3953
subst 3951 147 2537 3952 3954
mp 3948 3949 3955
+ 130 9
= 3957 0
s 10
s 2897
= 3960 0
s 12
s 3477
= 3963 147
refl 3962
law 3965
subst 3964 12 283 3886 3966
= 3960 147
refl 3959
law 3969
subst 3968 10 12 260 3970
subst 3961 3962 331 3967 3971
addS 9 0
law 3973
subst 3958 3959 331 3972 3974
intro 3975
gen 3976
mp 3946 3956 3977
gen 3978
mp 15 3942 3979
intro 3980
+ 1 147
= 3982 147
imp 6 3983
all 3984
ind 6
mp 594 3986 665
+ 1 9
= 3988 0
s 5
s 806
= 3991 147
refl 3990
law 3993
subst 3992 5 0 260 3994
addS 1 0
law 3996
subst 3989 3990 147 3995 3997
intro 3998
gen 3999
mp 3985 3987 4000
mp 7 3981 4001
intro 4002
gen 659
mp 4 4003 4004"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((n0 = 0) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((Nat.succ n2) = n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((n0 = 0) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((Nat.succ n2) = n1))))))) :=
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
