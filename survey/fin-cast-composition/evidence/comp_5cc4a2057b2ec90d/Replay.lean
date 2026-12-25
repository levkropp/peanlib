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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n2
= 13 14
imp 9 15
+ 4 2
= 17 0
imp 18 6
all 19
imp 20 6
= 10 14
imp 21 22
imp 23 6
imp 16 24
imp 25 6
+ 2 12
= 27 14
imp 9 28
= 2 14
imp 21 30
imp 31 6
imp 29 32
imp 33 6
= 2 10
imp 34 35
imp 26 36
all 37
all 38
all 39
all 40"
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
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
s 111
+ 228 0
= 229 96
imp 230 83
all 231
imp 232 83
+ 8 54
= 234 20
imp 233 235
= 97 111
imp 237 83
all 238
imp 239 83
= 8 20
imp 240 241
+ 0 54
= 243 20
imp 233 244
= 0 20
imp 240 246
imp 233 83
= 0 8
hyp
= 20 96
= 0 96
imp 252 246
imp 251 253
= 8 111
= 0 111
imp 256 249
imp 255 257
all 258
imp 246 249
imp 241 260
all 261
all 262
spec 173 0 250
spec 172 8 264
s 96
+ 266 0
= 267 8
imp 268 83
all 269
imp 270 83
imp 271 83
= 11 96
imp 273 83
all 274
imp 275 83
imp 272 276
spec 184 8 250
spec 277 0 278
+ 20 96
+ 280 8
s 281
+ 282 0
= 283 281
imp 284 83
all 285
imp 286 83
+ 8 20
+ 288 0
spec 143 289 250
+ 119 130
+ 291 0
= 292 281
imp 293 83
all 294
imp 295 83
= 283 291
imp 297 83
all 298
imp 299 83
+ 96 111
+ 301 20
s 302
+ 303 0
+ 117 266
= 304 305
imp 306 83
all 307
imp 308 83
+ 305 0
= 310 8
imp 311 83
all 312
imp 313 83
= 304 8
imp 315 83
all 316
imp 317 83
imp 314 318
imp 309 319
+ 111 207
+ 321 96
s 322
+ 323 0
= 324 20
imp 325 83
all 326
imp 327 83
= 324 8
imp 329 83
all 330
imp 331 83
imp 92 332
imp 328 333
all 334
+ 28 9
s 289
spec 109 337 250
spec 335 336 338
spec 320 289 339
+ 337 1
= 341 336
spec 298 1 250
+ 282 1
= 344 0
* 54 8
* 54 20
+ 347 54
+ 346 348
+ 55 349
= 0 291
= 291 0
* 1 8
+ 347 1
+ 353 354
+ 55 355
+ 199 54
+ 346 357
+ 51 358
+ 356 359
+ 355 358
= 361 349
+ 54 1
= 363 54
* 54 96
+ 365 1
+ 199 366
* 1 96
+ 368 54
+ 347 369
+ 367 370
+ 365 54
+ 347 372
= 371 373
+ 55 367
+ 51 370
+ 375 376
+ 55 373
= 377 378
imp 374 379
imp 364 380
* 54 111
+ 382 1
+ 368 383
* 1 111
+ 385 54
+ 365 386
+ 384 387
= 388 8
+ 55 384
+ 51 387
+ 390 391
+ 55 8
= 392 393
imp 389 394
imp 364 395
all 396
= 363 20
* 54 207
+ 399 1
+ 385 400
* 1 207
+ 402 54
+ 382 403
+ 401 404
= 405 8
+ 55 401
+ 51 404
+ 407 408
= 409 217
imp 406 410
imp 398 411
all 412
all 413
* 54 206
+ 415 1
+ 402 416
+ 417 96
= 418 8
+ 55 417
+ 51 96
+ 420 421
= 422 217
imp 419 423
imp 398 424
all 425
all 426
all 427
+ 55 111
+ 429 421
= 430 217
imp 211 431
imp 398 432
all 433
all 434
all 435
all 436
+ 54 207
= 438 20
+ 429 215
= 440 217
imp 211 441
imp 439 442
all 443
all 444
all 445
all 446
all 447
spec 226 54 250
spec 448 1 449
spec 437 355 450
spec 428 358 451
spec 414 54 452
spec 397 349 453
spec 381 0 454
spec 3 54 250
mp 364 455 456
+ 354 357
= 458 348
+ 1 54
= 460 54
+ 366 369
= 462 372
+ 51 366
+ 55 369
+ 464 465
+ 55 372
= 466 467
imp 463 468
imp 461 469
+ 383 386
= 471 8
+ 51 383
+ 55 386
+ 473 474
= 475 393
imp 472 476
imp 461 477
all 478
= 460 20
+ 400 403
= 481 8
+ 51 400
+ 55 403
+ 483 484
= 485 217
imp 482 486
imp 480 487
all 488
all 489
+ 416 96
= 491 8
+ 51 416
+ 55 96
+ 493 494
= 495 217
imp 492 496
imp 480 497
all 498
all 499
all 500
+ 51 111
+ 502 494
= 503 217
imp 211 504
imp 480 505
all 506
all 507
all 508
all 509
+ 1 207
= 511 20
+ 502 215
= 513 217
imp 211 514
imp 512 515
all 516
all 517
all 518
all 519
all 520
spec 226 1 250
spec 521 54 522
spec 510 354 523
spec 501 357 524
spec 490 54 525
spec 479 348 526
spec 470 8 527
spec 6 54 250
mp 461 528 529
+ 55 1
+ 51 54
+ 531 532
+ 55 54
= 533 534
imp 461 535
imp 364 536
= 460 8
= 533 393
imp 538 539
imp 364 540
all 541
= 533 217
imp 538 543
imp 398 544
all 545
all 546
+ 1 96
= 548 8
+ 531 421
= 550 217
imp 549 551
imp 398 552
all 553
all 554
all 555
spec 437 1 450
spec 556 54 557
spec 547 54 558
spec 542 54 559
spec 537 20 560
mp 364 561 456
mp 461 562 529
mp 459 530 563
mp 362 457 564
= 9 359
= 28 356
+ 346 367
= 119 568
= 130 0
+ 568 0
= 291 571
imp 570 572
imp 569 573
= 117 8
= 266 0
= 305 11
imp 576 577
imp 575 578
all 579
+ 207 96
= 581 8
+ 581 20
= 583 11
imp 187 584
imp 582 585
all 586
all 587
spec 194 28 250
spec 588 9 589
spec 580 356 590
spec 574 359 591
= 119 0
+ 51 355
+ 199 1
+ 353 595
+ 55 596
+ 594 597
+ 355 596
= 599 355
+ 368 1
+ 199 601
+ 367 602
= 603 367
+ 51 367
+ 55 602
+ 605 606
= 607 375
imp 604 608
imp 461 609
+ 385 1
+ 368 611
+ 384 612
= 613 8
+ 51 384
+ 55 612
+ 615 616
= 617 393
imp 614 618
imp 461 619
all 620
+ 402 1
+ 385 622
+ 401 623
= 624 8
+ 51 401
+ 55 623
+ 626 627
= 628 217
imp 625 629
imp 480 630
all 631
all 632
+ 51 417
+ 634 494
= 635 217
imp 419 636
imp 480 637
all 638
all 639
all 640
spec 510 355 523
spec 641 596 642
spec 633 54 643
spec 621 355 644
spec 610 0 645
mp 461 646 529
+ 354 595
= 648 354
+ 1 1
= 650 1
+ 366 601
= 652 366
+ 51 601
+ 464 654
= 655 464
imp 653 656
imp 651 657
+ 383 611
= 659 8
+ 51 611
+ 473 661
+ 51 8
= 662 663
imp 660 664
imp 651 665
all 666
= 650 20
+ 400 622
= 669 8
+ 51 622
+ 483 671
= 672 217
imp 670 673
imp 668 674
all 675
all 676
+ 493 421
= 678 217
imp 492 679
imp 668 680
all 681
all 682
all 683
+ 502 421
= 685 217
imp 211 686
imp 668 687
all 688
all 689
all 690
all 691
spec 521 1 522
spec 692 354 693
spec 684 595 694
spec 677 1 695
spec 667 354 696
spec 658 8 697
spec 3 1 250
mp 651 698 699
+ 51 1
+ 531 701
= 702 531
imp 651 703
imp 364 704
= 650 8
= 702 393
imp 706 707
imp 364 708
all 709
= 702 217
imp 706 711
imp 398 712
all 713
all 714
spec 556 1 557
spec 715 54 716
spec 710 1 717
spec 705 20 718
mp 364 719 456
mp 651 720 699
mp 649 700 721
mp 600 647 722
= 0 597
= 20 594
+ 353 367
= 96 726
+ 726 0
= 119 728
imp 88 729
imp 727 730
= 111 8
= 117 11
imp 187 733
imp 732 734
all 735
= 207 8
+ 207 20
= 738 11
imp 187 739
imp 737 740
all 741
all 742
spec 194 20 250
spec 743 0 744
spec 736 594 745
spec 731 597 746
= 0 726
= 726 0
+ 1 20
spec 6 20 250
+ 1 355
+ 1 367
= 753 5
= 367 0
+ 1 354
+ 1 366
= 757 5
= 366 0
+ 20 1
add0 20
law 761
= 366 2
spec 56 20 250
refl 354
law 765
subst 763 347 20 764 766
subst 759 760 20 762 767
refl 756
law 769
subst 758 354 20 768 770
+ 0 366
= 367 772
spec 52 8 250
refl 355
law 775
subst 773 353 1 774 776
subst 755 756 750 771 777
subst 755 750 20 751 778
refl 752
law 780
subst 754 355 20 779 781
+ 0 367
= 726 783
spec 52 0 250
refl 594
law 786
subst 784 51 1 785 787
subst 749 752 750 782 788
subst 749 750 20 751 789
subst 748 594 20 790 787
mp 725 747 791
+ 346 602
= 0 793
= 793 0
add0 0
law 796
+ 0 596
+ 8 602
= 799 11
= 602 0
add0 1
law 802
+ 1 595
+ 1 601
= 805 5
= 601 0
= 601 2
spec 52 20 250
refl 595
law 810
subst 808 199 1 809 811
subst 807 650 1 803 812
refl 804
law 814
subst 806 595 1 813 815
+ 0 601
= 602 817
refl 596
law 819
subst 818 353 1 774 820
subst 801 804 650 816 821
subst 801 650 1 803 822
refl 798
law 824
subst 800 596 1 823 825
+ 0 602
= 793 827
spec 56 0 250
refl 597
law 830
subst 828 55 0 829 831
subst 795 798 2 826 832
subst 795 2 0 797 833
subst 794 597 0 834 831
mp 724 792 835
subst 593 598 356 723 836
mp 567 592 837
+ 54 8
+ 54 20
= 840 0
+ 353 357
+ 51 842
+ 346 595
+ 51 844
+ 843 845
+ 842 844
= 847 358
+ 199 369
+ 347 601
+ 849 850
= 851 370
+ 51 849
+ 51 850
+ 853 854
= 855 376
imp 852 856
imp 651 857
+ 368 386
+ 365 611
+ 859 860
= 861 8
+ 51 859
+ 51 860
+ 863 864
= 865 663
imp 862 866
imp 651 867
all 868
+ 385 403
+ 382 622
+ 870 871
= 872 8
+ 51 870
+ 51 871
+ 874 875
= 876 217
imp 873 877
imp 668 878
all 879
all 880
* 1 206
+ 882 54
+ 402 883
+ 884 96
= 885 8
+ 51 884
+ 887 421
= 888 217
imp 886 889
imp 668 890
all 891
all 892
all 893
spec 692 842 693
spec 894 844 895
spec 881 1 896
spec 869 358 897
spec 858 0 898
mp 651 899 699
+ 357 595
= 901 357
+ 369 601
= 903 369
+ 51 369
+ 55 601
+ 905 906
= 907 465
imp 904 908
imp 461 909
+ 386 611
= 911 8
+ 51 386
+ 55 611
+ 913 914
= 915 393
imp 912 916
imp 461 917
all 918
+ 403 622
= 920 8
+ 51 403
+ 55 622
+ 922 923
= 924 217
imp 921 925
imp 480 926
all 927
all 928
+ 883 96
= 930 8
+ 51 883
+ 932 494
= 933 217
imp 931 934
imp 480 935
all 936
all 937
all 938
spec 510 357 523
spec 939 595 940
spec 929 54 941
spec 919 357 942
spec 910 8 943
mp 461 944 529
+ 532 701
= 946 532
imp 364 947
imp 651 948
= 363 8
= 946 663
imp 950 951
imp 651 952
all 953
= 946 217
imp 950 955
imp 668 956
all 957
all 958
+ 54 96
= 960 8
+ 532 421
= 962 217
imp 961 963
imp 668 964
all 965
all 966
all 967
spec 692 54 693
spec 968 1 969
spec 959 1 970
spec 954 54 971
spec 949 20 972
mp 651 973 699
mp 364 974 456
mp 902 945 975
mp 848 900 976
= 8 845
= 54 843
+ 353 849
= 54 980
+ 980 0
= 840 982
imp 187 983
imp 981 984
= 54 8
= 96 0
= 960 11
imp 987 988
imp 986 989
all 990
= 840 11
imp 187 992
imp 986 993
all 994
all 995
spec 194 54 250
spec 996 8 997
spec 991 843 998
spec 985 845 999
= 54 842
= 54 0
+ 353 0
= 54 1003
imp 1002 1004
spec 204 0 250
spec 203 54 1006
spec 1005 842 1007
= 54 357
= 54 200
imp 1002 1010
+ 368 0
= 8 1012
imp 88 1013
all 1014
spec 204 8 250
spec 1015 54 1016
spec 1011 357 1017
= 54 54
= 54 1012
imp 1002 1020
+ 385 0
= 8 1022
imp 88 1023
all 1024
spec 204 20 250
spec 1025 54 1026
spec 1021 54 1027
refl 54
law 1029
mp 1019 1028 1030
mp 1009 1018 1031
mp 1001 1008 1032
mp 979 1000 1033
+ 353 850
= 0 1035
= 1035 0
+ 1 8
spec 6 8 250
+ 1 844
+ 1 850
= 1041 5
= 850 0
+ 8 1
add0 8
law 1045
+ 8 595
+ 20 601
= 1048 28
refl 1047
law 1050
subst 1049 595 1 813 1051
= 850 817
spec 56 8 250
refl 844
law 1055
subst 1053 346 8 1054 1056
subst 1043 1047 1044 1052 1057
subst 1043 1044 8 1046 1058
refl 1040
law 1060
subst 1042 844 8 1059 1061
+ 0 850
= 1035 1063
refl 845
law 1065
subst 1064 51 1 785 1066
subst 1037 1040 1038 1062 1067
subst 1037 1038 8 1039 1068
subst 1036 845 8 1069 1066
mp 978 1034 1070
subst 841 846 359 977 1071
spec 197 8 250
subst 570 839 359 1072 1073
mp 566 838 1074
subst 352 360 350 565 1075
refl 336
law 1077
subst 351 336 350 1076 1078
+ 51 596
+ 350 1080
+ 349 596
= 1082 349
+ 373 602
= 1084 373
+ 51 602
+ 378 1086
= 1087 378
imp 1085 1088
imp 364 1089
+ 382 54
+ 365 1091
+ 1092 612
= 1093 8
+ 55 1092
+ 51 612
+ 1095 1096
= 1097 393
imp 1094 1098
imp 364 1099
all 1100
+ 399 54
+ 382 1102
+ 1103 623
= 1104 8
+ 55 1103
+ 51 623
+ 1106 1107
= 1108 217
imp 1105 1109
imp 398 1110
all 1111
all 1112
+ 415 54
+ 399 1114
+ 1115 96
= 1116 8
+ 55 1115
+ 1118 421
= 1119 217
imp 1117 1120
imp 398 1121
all 1122
all 1123
all 1124
spec 437 349 450
spec 1125 596 1126
spec 1113 54 1127
spec 1101 349 1128
spec 1090 0 1129
mp 364 1130 456
+ 348 595
= 1132 348
+ 372 601
= 1134 372
+ 467 654
= 1136 467
imp 1135 1137
imp 364 1138
+ 1091 611
= 1140 8
+ 55 1091
+ 1142 661
= 1143 393
imp 1141 1144
imp 364 1145
all 1146
+ 1102 622
= 1148 8
+ 55 1102
+ 1150 671
= 1151 217
imp 1149 1152
imp 398 1153
all 1154
all 1155
+ 1114 96
= 1157 8
+ 55 1114
+ 1159 421
= 1160 217
imp 1158 1161
imp 398 1162
all 1163
all 1164
all 1165
spec 437 348 450
spec 1166 595 1167
spec 1156 54 1168
spec 1147 348 1169
spec 1139 8 1170
mp 364 1171 456
+ 534 701
= 1173 534
imp 364 1174
imp 364 1175
= 1173 393
imp 950 1177
imp 364 1178
all 1179
= 1173 217
imp 950 1181
imp 398 1182
all 1183
all 1184
+ 534 421
= 1186 217
imp 961 1187
imp 398 1188
all 1189
all 1190
all 1191
spec 437 54 450
spec 1192 1 1193
spec 1185 54 1194
spec 1180 54 1195
spec 1176 20 1196
mp 364 1197 456
mp 364 1198 456
mp 1133 1172 1199
mp 1083 1131 1200
= 1 1080
= 337 350
+ 346 373
= 282 1204
= 1 0
+ 1204 0
= 344 1207
imp 1206 1208
imp 1205 1209
= 303 8
+ 303 1
= 1212 11
imp 1206 1213
imp 1211 1214
all 1215
= 323 8
+ 323 20
= 1218 11
imp 187 1219
imp 1217 1220
all 1221
all 1222
spec 194 337 250
spec 1223 1 1224
spec 1216 350 1225
spec 1210 1080 1226
= 282 0
+ 54 289
+ 54 281
= 1230 0
+ 346 354
+ 55 1232
+ 843 1233
+ 842 1232
= 1235 349
+ 347 366
+ 849 1237
= 1238 373
+ 55 1237
+ 853 1240
= 1241 378
imp 1239 1242
imp 461 1243
+ 365 383
+ 859 1245
= 1246 8
+ 55 1245
+ 863 1248
= 1249 393
imp 1247 1250
imp 461 1251
all 1252
+ 382 400
+ 870 1254
= 1255 8
+ 55 1254
+ 874 1257
= 1258 217
imp 1256 1259
imp 480 1260
all 1261
all 1262
+ 887 494
= 1264 217
imp 886 1265
imp 480 1266
all 1267
all 1268
all 1269
spec 510 842 523
spec 1270 1232 1271
spec 1263 54 1272
spec 1253 349 1273
spec 1244 0 1274
mp 461 1275 529
+ 357 354
= 1277 348
+ 369 366
= 1279 372
+ 55 366
+ 905 1281
= 1282 467
imp 1280 1283
imp 461 1284
+ 386 383
= 1286 8
+ 55 383
+ 913 1288
= 1289 393
imp 1287 1290
imp 461 1291
all 1292
+ 403 400
= 1294 8
+ 55 400
+ 922 1296
= 1297 217
imp 1295 1298
imp 480 1299
all 1300
all 1301
spec 939 354 940
spec 1302 54 1303
spec 1293 348 1304
spec 1285 8 1305
mp 461 1306 529
+ 532 531
= 1308 534
imp 364 1309
imp 461 1310
= 1308 393
imp 950 1312
imp 461 1313
all 1314
= 1308 217
imp 950 1316
imp 480 1317
all 1318
all 1319
+ 532 494
= 1321 217
imp 961 1322
imp 480 1323
all 1324
all 1325
all 1326
spec 510 54 523
spec 1327 1 1328
spec 1320 54 1329
spec 1315 54 1330
spec 1311 20 1331
mp 461 1332 529
mp 364 1333 456
mp 1278 1307 1334
mp 1236 1276 1335
= 289 1233
= 281 0
= 1230 982
imp 1338 1339
imp 981 1340
= 302 0
+ 54 302
= 1343 11
imp 1342 1344
imp 986 1345
all 1346
spec 996 289 997
spec 1347 843 1348
spec 1341 1233 1349
mp 979 1350 1033
+ 51 1232
+ 1352 597
+ 1232 596
= 1354 1232
+ 1237 602
= 1356 1237
+ 51 1237
+ 1358 606
= 1359 1240
imp 1357 1360
imp 461 1361
+ 1245 612
= 1363 8
+ 51 1245
+ 1365 616
= 1366 393
imp 1364 1367
imp 461 1368
all 1369
+ 1254 623
= 1371 8
+ 51 1254
+ 1373 627
= 1374 217
imp 1372 1375
imp 480 1376
all 1377
all 1378
+ 399 416
+ 1380 96
= 1381 8
+ 51 1380
+ 1383 494
= 1384 217
imp 1382 1385
imp 480 1386
all 1387
all 1388
all 1389
spec 510 1232 523
spec 1390 596 1391
spec 1379 54 1392
spec 1370 1232 1393
spec 1362 0 1394
mp 461 1395 529
+ 1281 654
= 1397 1281
imp 653 1398
imp 364 1399
+ 1288 661
= 1401 393
imp 660 1402
imp 364 1403
all 1404
+ 1296 671
= 1406 217
imp 670 1407
imp 398 1408
all 1409
all 1410
+ 55 416
+ 1412 421
= 1413 217
imp 492 1414
imp 398 1415
all 1416
all 1417
all 1418
spec 437 354 450
spec 1419 595 1420
spec 1411 54 1421
spec 1405 354 1422
spec 1400 8 1423
mp 364 1424 456
mp 649 1425 721
mp 1355 1396 1426
= 288 1352
+ 353 1237
= 280 1429
+ 1429 0
= 281 1431
imp 88 1432
imp 1430 1433
= 301 8
= 302 11
imp 187 1436
imp 1435 1437
all 1438
= 321 8
+ 321 20
= 1441 11
imp 187 1442
imp 1440 1443
all 1444
all 1445
spec 194 288 250
spec 1446 0 1447
spec 1439 1352 1448
spec 1434 597 1449
= 280 0
+ 845 594
+ 844 355
= 1453 1232
+ 850 367
= 1455 1237
+ 854 605
= 1457 1358
imp 1456 1458
imp 651 1459
+ 860 384
= 1461 8
+ 864 615
= 1463 663
imp 1462 1464
imp 651 1465
all 1466
+ 871 401
= 1468 8
+ 875 626
= 1470 217
imp 1469 1471
imp 668 1472
all 1473
all 1474
+ 882 1
+ 399 1476
+ 1477 96
= 1478 8
+ 51 1477
+ 1480 421
= 1481 217
imp 1479 1482
imp 668 1483
all 1484
all 1485
all 1486
spec 692 844 693
spec 1487 355 1488
spec 1475 1 1489
spec 1467 1232 1490
spec 1460 0 1491
mp 651 1492 699
+ 595 354
= 1494 354
+ 601 366
= 1496 366
+ 906 464
= 1498 1281
imp 1497 1499
imp 364 1500
+ 611 383
= 1502 8
+ 914 473
= 1504 393
imp 1503 1505
imp 364 1506
all 1507
+ 622 400
= 1509 8
+ 923 483
= 1511 217
imp 1510 1512
imp 398 1513
all 1514
all 1515
+ 1476 96
= 1517 8
+ 55 1476
+ 1519 421
= 1520 217
imp 1518 1521
imp 398 1522
all 1523
all 1524
all 1525
spec 437 595 450
spec 1526 354 1527
spec 1516 54 1528
spec 1508 354 1529
spec 1501 8 1530
mp 364 1531 456
+ 701 531
= 1533 531
imp 651 1534
imp 461 1535
= 1533 393
imp 706 1537
imp 461 1538
all 1539
= 1533 217
imp 706 1541
imp 480 1542
all 1543
all 1544
+ 701 494
= 1546 217
imp 549 1547
imp 480 1548
all 1549
all 1550
all 1551
spec 510 1 523
spec 1552 1 1553
spec 1545 54 1554
spec 1540 1 1555
spec 1536 20 1556
mp 461 1557 529
mp 651 1558 699
mp 1495 1532 1559
mp 1454 1493 1560
= 20 1035
+ 1035 0
= 280 1563
imp 987 1564
imp 1562 1565
= 111 0
= 301 11
imp 1567 1568
imp 186 1569
all 1570
all 736
spec 194 8 250
spec 1572 20 1573
spec 1571 845 1574
spec 1566 594 1575
mp 978 1576 1070
mp 725 1577 791
subst 1451 1452 1352 1561 1578
mp 1428 1450 1579
mp 724 1580 835
subst 1338 1353 1233 1427 1581
mp 1337 1351 1582
subst 1231 1234 350 1336 1583
spec 197 289 250
subst 1228 1229 350 1584 1585
mp 1203 1227 1586
= 1 596
= 1 1003
imp 1206 1589
spec 203 1 1006
spec 1590 596 1591
= 1 595
= 1 200
imp 1206 1594
spec 1015 1 1016
spec 1595 595 1596
= 1 1
= 1 1012
imp 1206 1599
spec 1025 1 1026
spec 1600 1 1601
refl 1
law 1603
mp 1598 1602 1604
mp 1593 1597 1605
mp 1588 1592 1606
mp 1202 1587 1607
subst 345 1081 350 1201 1608
subst 345 350 336 1079 1609
mp 342 343 1610
intro 1611
mp 300 340 1612
+ 119 0
= 1614 280
imp 1615 83
all 1616
imp 1617 83
= 118 301
imp 1619 83
all 1620
imp 1621 83
+ 301 8
= 310 1623
imp 1624 83
all 1625
imp 1626 83
imp 271 1627
imp 1622 1628
+ 581 0
= 1630 321
imp 1631 83
all 1632
imp 1633 83
+ 583 0
+ 321 8
= 1635 1636
imp 1637 83
all 1638
imp 1639 83
imp 92 1640
imp 1634 1641
all 1642
+ 206 111
+ 1644 0
= 1645 96
imp 1646 83
all 1647
imp 1648 83
+ 1644 20
+ 1650 0
= 1651 119
imp 1652 83
all 1653
imp 1654 83
imp 92 1655
imp 1649 1656
all 1657
all 1658
spec 128 28 250
spec 1659 288 1660
spec 1643 9 1661
spec 1629 0 1662
+ 207 0
= 1664 111
imp 1665 83
all 1666
imp 1667 83
+ 738 0
+ 111 8
= 1669 1670
imp 1671 83
all 1672
imp 1673 83
imp 92 1674
imp 1668 1675
all 1676
+ 206 0
= 1678 96
imp 1679 83
all 1680
imp 1681 83
+ 206 20
+ 1683 0
= 1684 119
imp 1685 83
all 1686
imp 1687 83
imp 92 1688
imp 1682 1689
all 1690
all 1691
spec 128 20 250
spec 1692 8 1693
spec 1677 0 1694
spec 125 20 1695
= 112 8
imp 1697 83
all 1698
imp 1699 83
imp 987 1700
spec 94 20 250
spec 1701 8 1702
refl 8
law 1704
subst 246 8 20 250 1705
mp 40 1703 1706
mp 101 1696 1707
spec 94 0 250
spec 93 20 1709
mp 246 1710 250
mp 276 1708 1711
mp 1618 1663 1712
mp 166 1713 250
mp 296 1613 1714
mp 287 290 1715
intro 1716
mp 182 279 1717
mp 158 265 1718
imp 178 83
spec 184 0 250
spec 183 8 1721
+ 119 20
s 1723
+ 1724 0
= 1725 1723
imp 1726 83
all 1727
imp 1728 83
spec 143 29 250
+ 280 9
+ 1731 0
= 1732 1723
imp 1733 83
all 1734
imp 1735 83
= 1725 1731
imp 1737 83
all 1738
imp 1739 83
+ 117 96
s 1741
+ 1742 0
+ 301 130
= 1743 1744
imp 1745 83
all 1746
imp 1747 83
+ 1744 0
= 1749 8
imp 1750 83
all 1751
imp 1752 83
= 1743 8
imp 1754 83
all 1755
imp 1756 83
imp 1753 1757
imp 1748 1758
+ 581 111
s 1760
+ 1761 0
= 1762 20
imp 1763 83
all 1764
imp 1765 83
= 1762 8
imp 1767 83
all 1768
imp 1769 83
imp 92 1770
imp 1766 1771
all 1772
+ 288 147
s 29
spec 109 1775 250
spec 1773 1774 1776
spec 1759 29 1777
+ 1775 1
= 1779 1774
spec 1738 1 250
+ 1724 1
= 1782 0
= 0 1731
= 1731 0
+ 55 842
+ 1352 1786
+ 1232 842
= 1788 349
+ 1237 849
= 1790 373
+ 55 849
+ 1358 1792
= 1793 378
imp 1791 1794
imp 461 1795
+ 1245 859
= 1797 8
+ 55 859
+ 1365 1799
= 1800 393
imp 1798 1801
imp 461 1802
all 1803
+ 1254 870
= 1805 8
+ 55 870
+ 1373 1807
= 1808 217
imp 1806 1809
imp 480 1810
all 1811
all 1812
spec 1390 842 1391
spec 1813 54 1814
spec 1804 349 1815
spec 1796 0 1816
mp 461 1817 529
+ 1281 905
= 1819 467
imp 463 1820
imp 364 1821
+ 1288 913
= 1823 393
imp 472 1824
imp 364 1825
all 1826
+ 1296 922
= 1828 217
imp 482 1829
imp 398 1830
all 1831
all 1832
spec 1419 357 1420
spec 1833 54 1834
spec 1827 348 1835
spec 1822 8 1836
mp 364 1837 456
mp 459 1838 563
mp 1789 1818 1839
= 147 1786
= 9 0
= 1731 1431
imp 1842 1843
imp 1430 1844
= 1744 11
imp 570 1846
imp 1435 1847
all 1848
spec 1446 147 1447
spec 1849 1352 1850
spec 1845 1786 1851
mp 1428 1852 1579
= 839 0
+ 843 597
+ 842 596
= 1856 842
+ 849 602
= 1858 849
+ 853 606
= 1860 1792
imp 1859 1861
imp 461 1862
+ 859 612
= 1864 8
+ 863 616
= 1866 393
imp 1865 1867
imp 461 1868
all 1869
+ 870 623
= 1871 8
+ 874 627
= 1873 217
imp 1872 1874
imp 480 1875
all 1876
all 1877
spec 1270 596 1271
spec 1878 54 1879
spec 1870 842 1880
spec 1863 0 1881
mp 461 1882 529
+ 905 654
= 1884 905
imp 904 1885
imp 651 1886
+ 913 661
= 1888 663
imp 912 1889
imp 651 1890
all 1891
+ 922 671
= 1893 217
imp 921 1894
imp 668 1895
all 1896
all 1897
+ 932 421
= 1899 217
imp 931 1900
imp 668 1901
all 1902
all 1903
all 1904
spec 692 357 693
spec 1905 595 1906
spec 1898 1 1907
spec 1892 357 1908
spec 1887 8 1909
mp 651 1910 699
mp 902 1911 975
mp 1857 1883 1912
= 839 982
imp 88 1914
imp 981 1915
spec 996 0 997
spec 995 843 1917
spec 1916 597 1918
mp 979 1919 1033
mp 724 1920 835
subst 1854 1855 1786 1913 1921
spec 197 0 250
subst 1842 196 1786 1922 1923
mp 1841 1853 1924
subst 1785 1787 350 1840 1925
refl 1774
law 1927
subst 1784 1774 350 1926 1928
= 1775 350
= 1724 1204
= 1782 1207
imp 1206 1932
imp 1931 1933
= 1742 8
+ 1742 1
= 1936 11
imp 1206 1937
imp 1935 1938
all 1939
= 1761 8
+ 1761 20
= 1942 11
imp 187 1943
imp 1941 1944
all 1945
all 1946
spec 194 1775 250
spec 1947 1 1948
spec 1940 350 1949
spec 1934 1080 1950
= 1724 0
+ 54 29
+ 54 1723
= 1954 0
= 29 1233
= 1723 0
= 1954 982
imp 1957 1958
imp 981 1959
= 1741 0
+ 54 1741
= 1962 11
imp 1961 1963
imp 986 1964
all 1965
spec 996 29 997
spec 1966 843 1967
spec 1960 1233 1968
mp 979 1969 1033
+ 356 845
+ 355 844
= 1972 1232
+ 367 850
= 1974 1237
+ 375 854
= 1976 1240
imp 1975 1977
imp 364 1978
+ 384 860
= 1980 8
+ 390 864
= 1982 393
imp 1981 1983
imp 364 1984
all 1985
+ 401 871
= 1987 8
+ 407 875
= 1989 217
imp 1988 1990
imp 398 1991
all 1992
all 1993
spec 428 844 451
spec 1994 54 1995
spec 1986 1232 1996
spec 1979 0 1997
mp 364 1998 456
+ 464 906
= 2000 1281
imp 653 2001
imp 461 2002
+ 473 914
= 2004 393
imp 660 2005
imp 461 2006
all 2007
+ 483 923
= 2009 217
imp 670 2010
imp 480 2011
all 2012
all 2013
spec 501 595 524
spec 2014 54 2015
spec 2008 354 2016
spec 2003 8 2017
mp 461 2018 529
mp 649 2019 721
mp 1973 1999 2020
= 1723 571
imp 187 2022
imp 569 2023
= 1741 11
imp 987 2025
imp 575 2026
all 2027
spec 588 8 589
spec 2028 356 2029
spec 2024 845 2030
mp 567 2031 837
mp 978 2032 1070
subst 1957 1971 1233 2021 2033
mp 1956 1970 2034
subst 1955 1234 350 1336 2035
spec 197 29 250
subst 1952 1953 350 2036 2037
mp 1930 1951 2038
mp 1202 2039 1607
subst 1783 1081 350 1201 2040
subst 1783 350 1774 1929 2041
mp 1780 1781 2042
intro 2043
mp 1740 1778 2044
+ 280 0
= 2046 119
imp 2047 83
all 2048
imp 2049 83
+ 301 0
= 2051 117
imp 2052 83
all 2053
imp 2054 83
+ 117 8
= 1749 2056
imp 2057 83
all 2058
imp 2059 83
imp 166 2060
imp 2055 2061
+ 321 0
= 2063 581
imp 2064 83
all 2065
imp 2066 83
+ 1441 0
+ 581 8
= 2068 2069
imp 2070 83
all 2071
imp 2072 83
imp 92 2073
imp 2067 2074
all 2075
+ 207 206
+ 2077 0
= 2078 96
imp 2079 83
all 2080
imp 2081 83
+ 2077 20
+ 2083 0
= 2084 119
imp 2085 83
all 2086
imp 2087 83
imp 92 2088
imp 2082 2089
all 2090
all 2091
spec 128 288 250
spec 2092 28 2093
spec 2076 147 2094
spec 2062 8 2095
= 28 96
imp 2097 83
all 2098
imp 2099 83
= 2051 1670
imp 2101 83
all 2102
imp 2103 83
imp 1700 2104
imp 240 2105
= 112 207
imp 2107 83
all 2108
imp 2109 83
+ 207 8
= 118 2111
imp 2112 83
all 2113
imp 2114 83
imp 92 2115
imp 2110 2116
all 2117
= 1664 96
imp 2119 83
all 2120
imp 2121 83
= 1669 119
imp 2123 83
all 2124
imp 2125 83
imp 92 2126
imp 2122 2127
all 2128
all 2129
spec 128 8 250
spec 2130 20 2131
spec 2118 20 2132
spec 2106 0 2133
imp 187 105
spec 94 8 250
spec 2135 20 2136
mp 241 2137 250
mp 2100 2134 2138
spec 1701 0 1702
refl 0
law 2141
subst 249 0 20 250 2142
mp 187 2140 2143
mp 105 2139 2144
mp 2050 2096 2145
mp 178 2146 250
mp 1736 2045 2147
mp 1729 1730 2148
intro 2149
mp 1720 1722 2150
mp 92 1719 2151
intro 2152
intro 2153
gen 2154
gen 2155
gen 2156
spec 263 20 2157
spec 259 8 2158
spec 254 0 2159
mp 241 2160 250
mp 246 2161 250
intro 2162
mp 240 250 250
mp 246 2163 2164
intro 2165
mp 241 2166 2164
intro 2167
s 207
+ 2169 0
= 2170 8
imp 2171 83
all 2172
imp 2173 83
imp 2174 83
= 11 207
imp 2176 83
all 2177
imp 2178 83
imp 2175 2179
spec 184 96 250
spec 2180 20 2181
mp 248 2182 250
mp 240 2168 2183
mp 249 250 2184
intro 2185
+ 20 54
= 2187 96
= 243 96
imp 2189 246
imp 2188 2190
= 234 111
= 243 111
imp 2193 249
imp 2192 2194
all 2195
imp 244 249
imp 235 2197
all 2198
all 2199
+ 2187 96
+ 2201 8
s 2202
+ 2203 0
= 2204 2202
imp 2205 83
all 2206
imp 2207 83
+ 234 20
+ 2209 0
spec 143 2210 250
+ 96 234
+ 2212 130
+ 2213 0
= 2214 2202
imp 2215 83
all 2216
imp 2217 83
= 2204 2213
imp 2219 83
all 2220
imp 2221 83
+ 96 54
+ 2223 111
+ 2224 20
s 2225
+ 2226 0
+ 111 2187
+ 2228 266
= 2227 2229
imp 2230 83
all 2231
imp 2232 83
+ 2229 0
= 2234 8
imp 2235 83
all 2236
imp 2237 83
= 2227 8
imp 2239 83
all 2240
imp 2241 83
imp 2238 2242
imp 2233 2243
+ 111 54
+ 2245 207
+ 2246 96
s 2247
+ 2248 0
= 2249 20
imp 2250 83
all 2251
imp 2252 83
= 2249 8
imp 2254 83
all 2255
imp 2256 83
imp 92 2257
imp 2253 2258
all 2259
+ 20 243
+ 2261 9
s 2210
spec 109 2263 250
spec 2260 2262 2264
spec 2244 2210 2265
+ 2263 1
= 2267 2262
spec 2220 1 250
+ 2203 1
= 2270 0
s 54
+ 347 2272
+ 346 2273
+ 55 2274
= 0 2213
= 2213 0
+ 353 348
+ 55 2278
+ 2279 359
+ 2278 358
= 2281 2274
+ 199 372
+ 2283 370
+ 365 2272
+ 347 2285
= 2284 2286
+ 55 2283
+ 2288 376
+ 55 2286
= 2289 2290
imp 2287 2291
imp 364 2292
+ 368 1091
+ 2294 387
= 2295 8
+ 55 2294
+ 2297 391
= 2298 393
imp 2296 2299
imp 364 2300
all 2301
+ 385 1102
+ 2303 404
= 2304 8
+ 55 2303
+ 2306 408
= 2307 217
imp 2305 2308
imp 398 2309
all 2310
all 2311
+ 402 1114
+ 2313 96
= 2314 8
+ 55 2313
+ 2316 421
= 2317 217
imp 2315 2318
imp 398 2319
all 2320
all 2321
all 2322
spec 437 2278 450
spec 2323 358 2324
spec 2312 54 2325
spec 2302 2274 2326
spec 2293 0 2327
mp 364 2328 456
+ 348 357
= 2330 2273
+ 372 369
= 2332 2285
+ 51 372
+ 2334 465
+ 55 2285
= 2335 2336
imp 2333 2337
imp 461 2338
+ 1091 386
= 2340 8
+ 51 1091
+ 2342 474
= 2343 393
imp 2341 2344
imp 461 2345
all 2346
+ 1102 403
= 2348 8
+ 51 1102
+ 2350 484
= 2351 217
imp 2349 2352
imp 480 2353
all 2354
all 2355
+ 51 1114
+ 2357 494
= 2358 217
imp 1158 2359
imp 480 2360
all 2361
all 2362
all 2363
spec 510 348 523
spec 2364 357 2365
spec 2356 54 2366
spec 2347 2273 2367
spec 2339 8 2368
mp 461 2369 529
+ 54 54
= 2371 2272
+ 534 532
+ 55 2272
= 2373 2374
imp 2372 2375
imp 364 2376
= 2371 8
= 2373 393
imp 2378 2379
imp 364 2380
all 2381
= 2373 217
imp 2378 2383
imp 398 2384
all 2385
all 2386
spec 1192 54 1193
spec 2387 54 2388
spec 2382 2272 2389
spec 2377 20 2390
mp 364 2391 456
= 2371 0
s 363
= 2394 147
refl 2394
law 2396
subst 2395 363 54 456 2397
addS 54 1
law 2399
subst 2393 2394 2272 2398 2400
mp 2372 2392 2401
mp 2331 2370 2402
mp 2282 2329 2403
= 2261 2279
+ 346 2283
= 2212 2406
+ 2406 0
= 2213 2408
imp 570 2409
imp 2407 2410
= 2228 8
= 2229 11
imp 576 2413
imp 2412 2414
all 2415
+ 207 2223
= 2417 8
+ 2417 20
= 2419 11
imp 187 2420
imp 2418 2421
all 2422
all 2423
spec 194 2261 250
spec 2424 9 2425
spec 2416 2279 2426
spec 2411 359 2427
= 2212 0
+ 594 1786
+ 355 842
= 2431 2278
+ 367 849
= 2433 2283
+ 605 1792
= 2435 2288
imp 2434 2436
imp 461 2437
+ 384 859
= 2439 8
+ 615 1799
= 2441 393
imp 2440 2442
imp 461 2443
all 2444
+ 401 870
= 2446 8
+ 626 1807
= 2448 217
imp 2447 2449
imp 480 2450
all 2451
all 2452
spec 641 842 642
spec 2453 54 2454
spec 2445 2278 2455
spec 2438 0 2456
mp 461 2457 529
+ 464 905
= 2459 2334
imp 463 2460
imp 651 2461
+ 473 913
= 2463 663
imp 472 2464
imp 651 2465
all 2466
+ 483 922
= 2468 217
imp 482 2469
imp 668 2470
all 2471
all 2472
spec 684 357 694
spec 2473 1 2474
spec 2467 348 2475
spec 2462 8 2476
mp 651 2477 699
mp 459 2478 563
mp 2432 2458 2479
= 243 1786
= 234 0
= 2212 728
imp 2482 2483
imp 727 2484
= 2187 0
= 2228 11
imp 2486 2487
imp 732 2488
all 2489
spec 743 243 744
spec 2490 594 2491
spec 2485 1786 2492
mp 725 2493 791
+ 597 843
+ 596 842
= 2496 842
+ 602 849
= 2498 849
+ 606 853
= 2500 1792
imp 2499 2501
imp 364 2502
+ 612 859
= 2504 8
+ 616 863
= 2506 393
imp 2505 2507
imp 364 2508
all 2509
+ 623 870
= 2511 8
+ 627 874
= 2513 217
imp 2512 2514
imp 398 2515
all 2516
all 2517
+ 402 1476
+ 2519 96
= 2520 8
+ 55 2519
+ 2522 421
= 2523 217
imp 2521 2524
imp 398 2525
all 2526
all 2527
all 2528
spec 437 596 450
spec 2529 842 2530
spec 2518 54 2531
spec 2510 842 2532
spec 2503 0 2533
mp 364 2534 456
+ 595 357
= 2536 357
+ 601 369
= 2538 369
+ 654 905
= 2540 905
imp 2539 2541
imp 651 2542
+ 611 386
= 2544 8
+ 661 913
= 2546 663
imp 2545 2547
imp 651 2548
all 2549
+ 622 403
= 2551 8
+ 671 922
= 2553 217
imp 2552 2554
imp 668 2555
all 2556
all 2557
+ 51 1476
+ 2559 421
= 2560 217
imp 1518 2561
imp 668 2562
all 2563
all 2564
all 2565
spec 692 595 693
spec 2566 357 2567
spec 2558 1 2568
spec 2550 357 2569
spec 2543 8 2570
mp 651 2571 699
+ 701 532
= 2573 532
imp 461 2574
imp 651 2575
= 2573 663
imp 538 2577
imp 651 2578
all 2579
= 2573 217
imp 538 2581
imp 668 2582
all 2583
all 2584
+ 701 421
= 2586 217
imp 549 2587
imp 668 2588
all 2589
all 2590
all 2591
spec 692 1 693
spec 2592 54 2593
spec 2585 1 2594
spec 2580 54 2595
spec 2576 20 2596
mp 651 2597 699
mp 461 2598 529
mp 2537 2572 2599
mp 2497 2535 2600
= 8 793
+ 793 0
= 234 2603
imp 1002 2604
imp 2602 2605
= 2187 11
imp 1002 2607
imp 40 2608
all 2609
spec 194 0 250
spec 193 54 2611
spec 2610 597 2612
spec 2606 843 2613
mp 724 2614 835
mp 979 2615 1033
subst 2482 2495 1786 2601 2616
mp 2481 2494 2617
subst 2429 2430 2279 2480 2618
mp 2405 2428 2619
mp 566 2620 1074
subst 2277 2280 2275 2404 2621
refl 2262
law 2623
subst 2276 2262 2275 2622 2624
+ 2275 1080
+ 2274 596
= 2627 2274
+ 2286 602
= 2629 2286
+ 2290 1086
= 2631 2290
imp 2630 2632
imp 364 2633
+ 382 2272
+ 365 2635
+ 2636 612
= 2637 8
+ 55 2636
+ 2639 1096
= 2640 393
imp 2638 2641
imp 364 2642
all 2643
+ 399 2272
+ 382 2645
+ 2646 623
= 2647 8
+ 55 2646
+ 2649 1107
= 2650 217
imp 2648 2651
imp 398 2652
all 2653
all 2654
+ 415 2272
+ 399 2656
+ 2657 96
= 2658 8
+ 55 2657
+ 2660 421
= 2661 217
imp 2659 2662
imp 398 2663
all 2664
all 2665
all 2666
spec 437 2274 450
spec 2667 596 2668
spec 2655 54 2669
spec 2644 2274 2670
spec 2634 0 2671
mp 364 2672 456
+ 2273 595
= 2674 2273
+ 2285 601
= 2676 2285
+ 2336 654
= 2678 2336
imp 2677 2679
imp 364 2680
+ 2635 611
= 2682 8
+ 55 2635
+ 2684 661
= 2685 393
imp 2683 2686
imp 364 2687
all 2688
+ 2645 622
= 2690 8
+ 55 2645
+ 2692 671
= 2693 217
imp 2691 2694
imp 398 2695
all 2696
all 2697
+ 2656 96
= 2699 8
+ 55 2656
+ 2701 421
= 2702 217
imp 2700 2703
imp 398 2704
all 2705
all 2706
all 2707
spec 437 2273 450
spec 2708 595 2709
spec 2698 54 2710
spec 2689 2273 2711
spec 2681 8 2712
mp 364 2713 456
+ 2272 1
= 2715 2272
+ 2374 701
= 2717 2374
imp 2716 2718
imp 364 2719
= 2715 8
= 2717 393
imp 2721 2722
imp 364 2723
all 2724
= 2717 217
imp 2721 2726
imp 398 2727
all 2728
all 2729
+ 2272 96
= 2731 8
+ 2374 421
= 2733 217
imp 2732 2734
imp 398 2735
all 2736
all 2737
all 2738
spec 437 2272 450
spec 2739 1 2740
spec 2730 54 2741
spec 2725 2272 2742
spec 2720 20 2743
mp 364 2744 456
spec 3 2272 250
mp 2716 2745 2746
mp 2675 2714 2747
mp 2628 2673 2748
= 2263 2275
+ 346 2286
= 2203 2751
+ 2751 0
= 2270 2753
imp 1206 2754
imp 2752 2755
= 2226 8
+ 2226 1
= 2758 11
imp 1206 2759
imp 2757 2760
all 2761
= 2248 8
+ 2248 20
= 2764 11
imp 187 2765
imp 2763 2766
all 2767
all 2768
spec 194 2263 250
spec 2769 1 2770
spec 2762 2275 2771
spec 2756 1080 2772
= 2203 0
+ 54 2210
+ 54 2202
= 2776 0
+ 843 350
+ 842 349
= 2779 2274
+ 849 373
= 2781 2286
+ 853 378
= 2783 2290
imp 2782 2784
imp 461 2785
+ 859 1092
= 2787 8
+ 863 1095
= 2789 393
imp 2788 2790
imp 461 2791
all 2792
+ 870 1103
= 2794 8
+ 874 1106
= 2796 217
imp 2795 2797
imp 480 2798
all 2799
all 2800
spec 1270 349 1271
spec 2801 54 2802
spec 2793 2274 2803
spec 2786 0 2804
mp 461 2805 529
+ 357 348
= 2807 2273
+ 369 372
= 2809 2285
+ 905 467
= 2811 2336
imp 2810 2812
imp 461 2813
+ 386 1091
= 2815 8
+ 913 1142
= 2817 393
imp 2816 2818
imp 461 2819
all 2820
+ 403 1102
= 2822 8
+ 922 1150
= 2824 217
imp 2823 2825
imp 480 2826
all 2827
all 2828
spec 939 348 940
spec 2829 54 2830
spec 2821 2273 2831
spec 2814 8 2832
mp 461 2833 529
+ 532 534
= 2835 2374
imp 2372 2836
imp 461 2837
= 2835 393
imp 2378 2839
imp 461 2840
all 2841
= 2835 217
imp 2378 2843
imp 480 2844
all 2845
all 2846
spec 1327 54 1328
spec 2847 54 2848
spec 2842 2272 2849
spec 2838 20 2850
mp 461 2851 529
mp 2372 2852 2401
mp 2808 2834 2853
mp 2780 2806 2854
= 2210 350
= 2202 0
= 2776 982
imp 2857 2858
imp 981 2859
= 2225 0
+ 54 2225
= 2862 11
imp 2861 2863
imp 986 2864
all 2865
spec 996 2210 997
spec 2866 843 2867
spec 2860 350 2868
mp 979 2869 1033
+ 51 349
+ 2871 597
+ 51 373
+ 2873 606
= 2874 378
imp 1085 2875
imp 461 2876
+ 51 1092
+ 2878 616
= 2879 393
imp 1094 2880
imp 461 2881
all 2882
+ 51 1103
+ 2884 627
= 2885 217
imp 1105 2886
imp 480 2887
all 2888
all 2889
+ 51 1115
+ 2891 494
= 2892 217
imp 1117 2893
imp 480 2894
all 2895
all 2896
all 2897
spec 510 349 523
spec 2898 596 2899
spec 2890 54 2900
spec 2883 349 2901
spec 2877 0 2902
mp 461 2903 529
mp 1083 2904 1200
= 2209 2871
+ 353 373
= 2201 2907
+ 2907 0
= 2202 2909
imp 88 2910
imp 2908 2911
= 2224 8
= 2225 11
imp 187 2914
imp 2913 2915
all 2916
= 2246 8
+ 2246 20
= 2919 11
imp 187 2920
imp 2918 2921
all 2922
all 2923
spec 194 2209 250
spec 2924 0 2925
spec 2917 2871 2926
spec 2912 597 2927
= 2201 0
+ 359 594
+ 358 355
= 2931 349
+ 370 367
= 2933 373
+ 376 605
= 2935 2873
imp 2934 2936
imp 651 2937
+ 387 384
= 2939 8
+ 391 615
= 2941 663
imp 2940 2942
imp 651 2943
all 2944
+ 404 401
= 2946 8
+ 408 626
= 2948 217
imp 2947 2949
imp 668 2950
all 2951
all 2952
+ 399 883
+ 2954 96
= 2955 8
+ 51 2954
+ 2957 421
= 2958 217
imp 2956 2959
imp 668 2960
all 2961
all 2962
all 2963
spec 692 358 693
spec 2964 355 2965
spec 2953 1 2966
spec 2945 349 2967
spec 2938 0 2968
mp 651 2969 699
+ 465 464
= 2971 467
imp 1280 2972
imp 364 2973
+ 474 473
= 2975 393
imp 1287 2976
imp 364 2977
all 2978
+ 484 483
= 2980 217
imp 1295 2981
imp 398 2982
all 2983
all 2984
+ 55 883
+ 2986 421
= 2987 217
imp 931 2988
imp 398 2989
all 2990
all 2991
all 2992
spec 437 357 450
spec 2993 354 2994
spec 2985 54 2995
spec 2979 348 2996
spec 2974 8 2997
mp 364 2998 456
mp 1278 2999 1334
mp 2932 2970 3000
= 234 359
+ 353 370
= 2187 3003
+ 3003 0
= 2201 3005
imp 987 3006
imp 3004 3007
= 2223 8
= 2224 11
imp 1567 3010
imp 3009 3011
all 3012
= 2245 8
+ 2245 20
= 3015 11
imp 187 3016
imp 3014 3017
all 3018
all 3019
spec 194 234 250
spec 3020 20 3021
spec 3013 359 3022
spec 3008 594 3023
+ 845 843
+ 844 842
= 3026 358
+ 850 849
= 3028 370
+ 854 853
= 3030 376
imp 3029 3031
imp 651 3032
+ 860 859
= 3034 8
+ 864 863
= 3036 663
imp 3035 3037
imp 651 3038
all 3039
+ 871 870
= 3041 8
+ 875 874
= 3043 217
imp 3042 3044
imp 668 3045
all 3046
all 3047
spec 1487 842 1488
spec 3048 1 3049
spec 3040 358 3050
spec 3033 0 3051
mp 651 3052 699
+ 906 905
= 3054 465
imp 2539 3055
imp 364 3056
+ 914 913
= 3058 393
imp 2545 3059
imp 364 3060
all 3061
+ 923 922
= 3063 217
imp 2552 3064
imp 398 3065
all 3066
all 3067
spec 1526 357 1527
spec 3068 54 3069
spec 3062 357 3070
spec 3057 8 3071
mp 364 3072 456
mp 2537 3073 2599
mp 3027 3053 3074
= 2187 1563
imp 1002 3076
imp 1562 3077
= 2223 11
imp 1002 3079
imp 186 3080
all 3081
spec 1572 54 1573
spec 3082 845 3083
spec 3078 843 3084
mp 978 3085 1070
mp 979 3086 1033
subst 2486 3025 359 3075 3087
mp 3002 3024 3088
mp 725 3089 791
subst 2929 2930 2871 3001 3090
mp 2906 2928 3091
mp 724 3092 835
subst 2857 2872 350 2905 3093
mp 2856 2870 3094
subst 2777 2778 2275 2855 3095
spec 197 2210 250
subst 2774 2775 2275 3096 3097
mp 2750 2773 3098
mp 1202 3099 1607
subst 2271 2626 2275 2749 3100
subst 2271 2275 2262 2625 3101
mp 2268 2269 3102
intro 3103
mp 2222 2266 3104
+ 2212 0
= 3106 2201
imp 3107 83
all 3108
imp 3109 83
+ 2228 0
= 3111 2224
imp 3112 83
all 3113
imp 3114 83
+ 2224 8
= 2234 3116
imp 3117 83
all 3118
imp 3119 83
imp 271 3120
imp 3115 3121
+ 2417 0
= 3123 2246
imp 3124 83
all 3125
imp 3126 83
+ 2419 0
+ 2246 8
= 3128 3129
imp 3130 83
all 3131
imp 3132 83
imp 92 3133
imp 3127 3134
all 3135
+ 206 2245
+ 3137 0
= 3138 96
imp 3139 83
all 3140
imp 3141 83
+ 3137 20
+ 3143 0
= 3144 119
imp 3145 83
all 3146
imp 3147 83
imp 92 3148
imp 3142 3149
all 3150
all 3151
spec 128 2261 250
spec 3152 2209 3153
spec 3136 9 3154
spec 3122 0 3155
+ 234 0
= 3157 96
imp 3158 83
all 3159
imp 3160 83
= 97 2187
imp 3162 83
all 3163
imp 3164 83
= 112 2223
imp 3166 83
all 3167
imp 3168 83
+ 2187 0
= 3170 8
imp 3171 83
all 3172
imp 3173 83
+ 2223 8
= 3111 3175
imp 3176 83
all 3177
imp 3178 83
imp 3174 3179
imp 3169 3180
= 1664 2245
imp 3182 83
all 3183
imp 3184 83
+ 2245 8
= 1669 3186
imp 3187 83
all 3188
imp 3189 83
imp 92 3190
imp 3185 3191
all 3192
spec 1692 234 1693
spec 3193 243 3194
spec 3181 20 3195
= 20 234
spec 1701 234 1702
= 0 2187
refl 234
law 3200
subst 3199 234 20 250 3201
mp 3197 3198 3202
mp 3165 3196 3203
imp 2482 3174
spec 94 243 250
spec 3205 20 3206
mp 244 3207 250
mp 3161 3204 3208
mp 3110 3156 3209
mp 166 3210 250
mp 2218 3105 3211
mp 2208 2211 3212
intro 3213
mp 182 279 3214
mp 158 265 3215
+ 2212 20
s 3217
+ 3218 0
= 3219 3217
imp 3220 83
all 3221
imp 3222 83
+ 2261 8
spec 143 3224 250
+ 2201 9
+ 3226 0
= 3227 3217
imp 3228 83
all 3229
imp 3230 83
= 3219 3226
imp 3232 83
all 3233
imp 3234 83
+ 2228 96
s 3236
+ 3237 0
+ 2224 130
= 3238 3239
imp 3240 83
all 3241
imp 3242 83
+ 3239 0
= 3244 8
imp 3245 83
all 3246
imp 3247 83
= 3238 8
imp 3249 83
all 3250
imp 3251 83
imp 3248 3252
imp 3243 3253
+ 2417 111
s 3255
+ 3256 0
= 3257 20
imp 3258 83
all 3259
imp 3260 83
= 3257 8
imp 3262 83
all 3263
imp 3264 83
imp 92 3265
imp 3261 3266
all 3267
+ 2209 147
s 3224
spec 109 3270 250
spec 3268 3269 3271
spec 3254 3224 3272
+ 3270 1
= 3274 3269
spec 3233 1 250
+ 3218 1
= 3277 0
= 0 3226
= 3226 0
+ 2871 1786
+ 349 842
= 3282 2274
+ 373 849
= 3284 2286
+ 2873 1792
= 3286 2290
imp 3285 3287
imp 461 3288
+ 1092 859
= 3290 8
+ 2878 1799
= 3292 393
imp 3291 3293
imp 461 3294
all 3295
+ 1103 870
= 3297 8
+ 2884 1807
= 3299 217
imp 3298 3300
imp 480 3301
all 3302
all 3303
spec 2898 842 2899
spec 3304 54 3305
spec 3296 2274 3306
spec 3289 0 3307
mp 461 3308 529
+ 467 905
= 3310 2336
imp 2333 3311
imp 364 3312
+ 1142 913
= 3314 393
imp 2341 3315
imp 364 3316
all 3317
+ 1150 922
= 3319 217
imp 2349 3320
imp 398 3321
all 3322
all 3323
spec 1166 357 1167
spec 3324 54 3325
spec 3318 2273 3326
spec 3313 8 3327
mp 364 3328 456
mp 2331 3329 2402
mp 3283 3309 3330
= 3226 2909
imp 1842 3332
imp 2908 3333
= 3239 11
imp 570 3335
imp 2913 3336
all 3337
spec 2924 147 2925
spec 3338 2871 3339
spec 3334 1786 3340
mp 2906 3341 3091
mp 1841 3342 1924
subst 3280 3281 2275 3331 3343
refl 3269
law 3345
subst 3279 3269 2275 3344 3346
= 3270 2275
= 3218 2751
= 3277 2753
imp 1206 3350
imp 3349 3351
= 3237 8
+ 3237 1
= 3354 11
imp 1206 3355
imp 3353 3356
all 3357
= 3256 8
+ 3256 20
= 3360 11
imp 187 3361
imp 3359 3362
all 3363
all 3364
spec 194 3270 250
spec 3365 1 3366
spec 3358 2275 3367
spec 3352 1080 3368
= 3218 0
+ 54 3224
+ 54 3217
= 3372 0
= 3224 350
= 3217 0
= 3372 982
imp 3375 3376
imp 981 3377
= 3236 0
+ 54 3236
= 3380 11
imp 3379 3381
imp 986 3382
all 3383
spec 996 3224 997
spec 3384 843 3385
spec 3378 350 3386
mp 979 3387 1033
+ 2279 845
+ 2278 844
= 3390 349
+ 2283 850
= 3392 373
+ 2288 854
= 3394 378
imp 3393 3395
imp 364 3396
+ 2294 860
= 3398 8
+ 2297 864
= 3400 393
imp 3399 3401
imp 364 3402
all 3403
+ 2303 871
= 3405 8
+ 2306 875
= 3407 217
imp 3406 3408
imp 398 3409
all 3410
all 3411
spec 2323 844 2324
spec 3412 54 3413
spec 3404 349 3414
spec 3397 0 3415
mp 364 3416 456
+ 2334 906
= 3418 467
imp 1135 3419
imp 461 3420
+ 2342 914
= 3422 393
imp 1141 3423
imp 461 3424
all 3425
+ 2350 923
= 3427 217
imp 1149 3428
imp 480 3429
all 3430
all 3431
spec 2364 595 2365
spec 3432 54 3433
spec 3426 348 3434
spec 3421 8 3435
mp 461 3436 529
mp 1133 3437 1199
mp 3391 3417 3438
= 3217 2408
imp 187 3440
imp 2407 3441
= 3236 11
imp 987 3443
imp 2412 3444
all 3445
spec 2424 8 2425
spec 3446 2279 3447
spec 3442 845 3448
mp 2405 3449 2619
mp 978 3450 1070
subst 3375 3389 350 3439 3451
mp 3374 3388 3452
subst 3373 2778 2275 2855 3453
spec 197 3224 250
subst 3370 3371 2275 3454 3455
mp 3348 3369 3456
mp 1202 3457 1607
subst 3278 2626 2275 2749 3458
subst 3278 2275 3269 3347 3459
mp 3275 3276 3460
intro 3461
mp 3235 3273 3462
+ 2201 0
= 3464 2212
imp 3465 83
all 3466
imp 3467 83
+ 2224 0
= 3469 2228
imp 3470 83
all 3471
imp 3472 83
+ 2228 8
= 3244 3474
imp 3475 83
all 3476
imp 3477 83
imp 166 3478
imp 3473 3479
+ 2246 0
= 3481 2417
imp 3482 83
all 3483
imp 3484 83
+ 2919 0
+ 2417 8
= 3486 3487
imp 3488 83
all 3489
imp 3490 83
imp 92 3491
imp 3485 3492
all 3493
+ 207 54
+ 3495 206
+ 3496 0
= 3497 96
imp 3498 83
all 3499
imp 3500 83
+ 3496 20
+ 3502 0
= 3503 119
imp 3504 83
all 3505
imp 3506 83
imp 92 3507
imp 3501 3508
all 3509
all 3510
spec 128 2209 250
spec 3511 2261 3512
spec 3494 147 3513
spec 3480 8 3514
= 97 234
imp 3516 83
all 3517
imp 3518 83
= 3170 96
imp 3520 83
all 3521
imp 3522 83
+ 2223 0
= 3524 111
imp 3525 83
all 3526
imp 3527 83
= 3469 1670
imp 3529 83
all 3530
imp 3531 83
imp 1700 3532
imp 3528 3533
+ 2245 0
= 3535 207
imp 3536 83
all 3537
imp 3538 83
+ 3015 0
= 3540 2111
imp 3541 83
all 3542
imp 3543 83
imp 92 3544
imp 3539 3545
all 3546
+ 3495 0
= 3548 96
imp 3549 83
all 3550
imp 3551 83
+ 3495 20
+ 3553 0
= 3554 119
imp 3555 83
all 3556
imp 3557 83
imp 92 3558
imp 3552 3559
all 3560
all 3561
spec 128 234 250
spec 3562 20 3563
spec 3547 20 3564
spec 3534 243 3565
= 3524 8
imp 3567 83
all 3568
imp 3569 83
imp 2486 3570
spec 94 234 250
spec 3571 20 3572
mp 235 3573 250
mp 3523 3566 3574
= 20 243
spec 1701 243 1702
= 0 234
refl 243
law 3579
subst 3578 243 20 250 3580
mp 3576 3577 3581
mp 3519 3575 3582
mp 3468 3515 3583
mp 178 3584 250
mp 3231 3463 3585
mp 3223 3225 3586
intro 3587
mp 1720 1722 3588
mp 92 3216 3589
intro 3590
intro 3591
gen 3592
gen 3593
gen 3594
spec 2200 20 3595
spec 2196 8 3596
spec 2191 0 3597
mp 235 3598 250
mp 244 3599 250
intro 3600
mp 233 250 250
mp 244 3601 3602
intro 3603
mp 235 3604 3602
mp 249 250 3605
intro 3606
mp 248 2186 3607
intro 3608
dne 3609
intro 3610
imp 247 83
imp 245 3612
mp 247 250 250
intro 3614
intro 3615
mp 3613 250 3616
intro 3617
dne 3618
mp 247 3611 3619
intro 3620
mp 245 250 250
intro 3622
intro 3623
mp 3613 250 3624
intro 3625
dne 3626
mp 245 3621 3627
intro 3628
imp 242 83
imp 236 3630
mp 242 250 250
intro 3632
intro 3633
mp 3631 250 3634
intro 3635
dne 3636
mp 242 3629 3637
intro 3638
mp 236 250 250
intro 3640
intro 3641
mp 3631 250 3642
intro 3643
dne 3644
mp 236 3639 3645
intro 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
intro 3652
v n7
* 3654 8
+ 3655 207
* 206 8
+ 3657 111
+ 3656 3658
= 3659 0
* 208 0
+ 3661 210
+ 3654 206
* 3663 8
+ 207 111
+ 3664 3665
= 3666 0
+ 70 210
* 96 8
+ 3669 3665
+ 3669 0
= 3670 3671
refl 3668
law 3673
subst 3672 210 8 250 3674
+ 64 3665
= 3666 3676
refl 3662
law 3678
subst 3677 208 20 250 3679
subst 3667 3668 217 3675 3680
* 0 207
* 0 206
+ 3683 301
+ 3682 3684
= 0 3666
+ 3682 3683
+ 3687 301
* 8 206
* 8 3654
+ 3689 3690
+ 3691 0
+ 3690 0
+ 3689 3693
= 3692 3694
* 20 3654
+ 3696 8
+ 3697 0
+ 3696 11
= 3698 3699
all 3700
spec 26 3682 250
spec 3701 3683 3702
spec 3695 301 3703
+ 3687 210
+ 3691 3665
= 3706 3692
+ 0 207
= 1664 3708
spec 18 111 250
spec 3709 96 3710
refl 3705
law 3712
subst 3707 210 301 3711 3713
+ 0 3665
= 3666 3715
= 3664 0
* 2077 0
+ 206 3654
* 3719 8
= 3720 0
+ 214 212
+ 3657 3655
= 3723 0
+ 3682 212
+ 3689 3655
+ 3689 0
= 3726 3727
* 3654 0
* 0 3654
= 3729 3730
spec 66 206 250
spec 3731 0 3732
refl 3725
law 3734
subst 3728 212 3683 3733 3735
+ 0 3655
= 3723 3737
= 212 3683
spec 66 207 250
spec 3739 0 3740
refl 3722
law 3742
subst 3738 214 3682 3741 3743
subst 3724 3725 3687 3736 3744
* 3719 0
+ 212 3729
= 3746 3747
+ 3654 8
* 3749 0
+ 3729 59
= 3750 3751
all 3752
spec 80 207 250
spec 3753 206 3754
spec 3748 0 3755
subst 3721 3722 3687 3745 3756
= 3664 64
+ 3654 0
+ 0 3654
= 3759 3760
spec 18 206 250
spec 3761 207 3762
refl 3661
law 3764
subst 3758 208 2077 3763 3765
subst 3717 3718 3687 3757 3766
subst 3716 3661 3687 3767 3679
subst 3667 3705 3688 3714 3768
subst 3667 3688 3685 3704 3769
subst 3686 3662 3685 3770 3679
+ 3683 111
+ 3682 96
+ 3772 3773
+ 3690 207
+ 3689 111
+ 3775 3776
= 3777 0
+ 3682 301
+ 3683 3779
+ 3690 3727
= 3781 3694
v n8
* 20 3783
+ 3784 11
+ 3784 0
+ 8 3786
= 3785 3787
all 3788
spec 37 3683 250
spec 3789 3682 3790
spec 3782 301 3791
+ 111 3773
+ 3683 3793
+ 207 3776
+ 3690 3795
= 3796 3693
= 3795 0
+ 3682 210
+ 3689 3665
= 3800 3727
refl 3799
law 3802
subst 3801 210 301 3711 3803
+ 207 3727
+ 3689 1664
= 3805 3806
+ 206 11
+ 8 1678
= 3808 3809
all 3810
spec 37 111 250
spec 3811 3682 3812
spec 3807 96 3813
subst 3798 3799 3779 3804 3814
refl 3794
law 3816
subst 3797 3793 3779 3815 3817
+ 3775 0
+ 3690 1664
= 3819 3820
+ 3784 8
+ 3822 0
= 3823 3785
all 3824
spec 26 3683 250
spec 3825 111 3826
spec 3821 3773 3827
subst 3778 3794 3780 3818 3828
subst 3778 3780 3685 3792 3829
+ 3772 215
+ 3775 3658
= 3832 3819
+ 0 111
= 3658 3834
refl 215
law 3836
subst 3835 214 3682 3741 3837
refl 3831
law 3839
subst 3833 215 3773 3838 3840
+ 0 3658
= 3659 3842
= 3656 3708
refl 213
law 3845
subst 3844 212 3683 3733 3846
refl 216
law 3848
subst 3843 213 3772 3847 3849
subst 3660 3831 3774 3841 3850
subst 3660 3774 3685 3830 3851
subst 3660 3685 3662 3771 3852
subst 3660 3662 217 3681 3853
intro 3854
intro 3855
gen 3856
gen 3857
gen 3858
gen 3859
gen 3860
gen 3861
gen 3862
mp 227 3653 3863
intro 3864
+ 368 8
= 0 3866
= 3866 0
spec 6 0 250
= 3866 16
refl 200
law 3871
subst 3870 199 1 809 3872
subst 3868 5 0 3869 3873
subst 3867 200 0 3874 3872
subst 187 0 200 3875 250
intro 3876
gen 3877
gen 3878
gen 3879
mp 205 3865 3880
intro 3881
spec 18 0 250
spec 17 54 3883
s 2
s 1044
= 3886 147
refl 3885
law 3888
subst 3887 2 0 797 3889
addS 0 1
law 3891
subst 2482 3885 147 3890 3892
subst 3578 243 147 3893 3580
subst 1842 243 196 3884 3894
gen 3895
mp 198 3882 3896
intro 3897
= 210 0
= 280 28
refl 288
law 3901
subst 3900 20 0 250 3902
+ 0 96
= 210 3904
refl 188
law 3906
subst 3905 96 8 250 3907
subst 3899 288 11 3903 3908
intro 3909
intro 3910
gen 3911
gen 3912
gen 3913
gen 3914
mp 195 3898 3915
intro 3916
imp 158 83
spec 180 0 250
spec 179 8 3919
mp 3918 3920 250
mp 166 250 3921
intro 3922
dne 3923
intro 3924
gen 3925
gen 3926
mp 185 3917 3927
intro 3928
imp 249 83
spec 169 0 250
spec 168 8 3931
imp 105 83
imp 3933 276
spec 160 8 250
spec 3934 0 3935
mp 154 3936 250
mp 158 3932 3937
spec 2135 0 2136
subst 249 0 8 250 2142
mp 88 3939 3940
mp 92 250 3941
intro 3942
mp 3930 3938 3943
intro 3944
gen 3945
gen 3946
mp 181 3929 3947
intro 3948
= 131 20
imp 3950 83
all 3951
imp 3952 83
spec 143 8 250
= 267 20
imp 3955 83
all 3956
imp 3957 83
imp 92 271
imp 3958 3959
= 229 20
imp 3961 83
all 3962
imp 3963 83
= 229 8
imp 3965 83
all 3966
imp 3967 83
imp 92 3968
imp 3964 3969
all 3970
spec 109 9 250
spec 3971 0 3972
spec 3960 8 3973
imp 187 83
imp 3975 271
imp 105 3976
spec 169 8 250
spec 3977 0 3978
mp 92 3979 250
mp 162 3980 250
mp 166 3974 3981
mp 158 3982 250
mp 3953 3954 3983
intro 3984
dne 3985
intro 3986
intro 3987
gen 3988
gen 3989
mp 174 3949 3990
intro 3991
spec 152 0 250
mp 146 3993 250
spec 231 0 250
+ 228 8
= 3996 0
= 0 117
refl 119
law 3999
subst 3998 119 20 250 4000
refl 20
law 4002
subst 252 20 119 4001 4003
= 3996 112
subst 246 8 147 250 1705
+ 54 3904
+ 96 147
+ 111 9
= 0 4009
= 4009 0
+ 96 196
+ 111 839
= 4013 0
+ 54 97
+ 54 1670
= 4016 196
= 112 3834
spec 18 96 250
spec 4018 0 4019
refl 4015
law 4021
subst 4017 97 3904 4020 4022
+ 111 196
+ 54 112
= 4024 4025
+ 207 11
+ 8 1664
= 4027 4028
all 4029
spec 37 96 250
spec 4030 54 4031
spec 4026 0 4032
subst 4014 4015 4007 4023 4033
= 4009 112
refl 4008
law 4036
subst 4035 147 196 3895 4037
subst 4011 4012 4007 4034 4038
subst 4010 4008 4007 4039 4037
+ 960 0
+ 54 111
+ 4042 8
= 4043 0
+ 4042 0
= 4045 4025
+ 839 0
+ 54 11
= 4047 4048
all 4049
spec 26 54 250
spec 4050 96 4051
spec 4046 0 4052
subst 4044 4015 4007 4023 4053
= 3996 16
= 228 0
spec 4018 54 4019
= 0 2245
= 2245 0
+ 96 1
s 4060
+ 111 1
s 4062
= 4063 147
add0 96
law 4065
refl 4061
law 4067
subst 4064 4060 96 4066 4068
addS 96 1
law 4070
subst 4059 4061 266 4069 4071
refl 2223
law 4073
subst 4058 2223 266 4072 4074
subst 4056 2223 960 4057 4075
refl 267
law 4077
subst 4055 266 960 4076 4078
subst 3997 4041 4007 4054 4079
subst 3997 4007 4008 4040 4080
subst 4005 147 8 4006 4081
subst 3997 119 20 4004 4082
mp 3955 3995 4083
intro 4084
mp 233 250 4085
intro 4086
gen 4087
mp 150 3994 4088
intro 4089
dne 4090
mp 3958 250 4091
intro 4092
= 96 97
subst 249 0 1 250 2142
= 0 4060
refl 760
law 4097
subst 4096 760 20 762 4098
subst 4094 1 0 4095 4099
subst 987 28 8 250 4100
mp 40 250 4101
intro 4102
dne 4103
mp 3958 250 4104
intro 4105
mp 146 4093 4106
intro 4107
dne 4108
mp 3958 250 4109
intro 4110
gen 4111
mp 91 250 4112
intro 4113
dne 4114
intro 4115
intro 4116
gen 4117
gen 4118
mp 170 3992 4119
intro 4120
= 11 130
imp 4122 83
all 4123
imp 4124 83
imp 182 4125
all 4126
imp 160 4127
all 4128
imp 86 83
= 11 1
imp 4131 83
all 4132
imp 4133 83
imp 4130 4134
all 4135
ind 160
spec 86 0 250
mp 86 250 4138
intro 4139
dne 4140
intro 4141
gen 4142
mp 4136 4137 4143
= 28 266
imp 4145 83
all 4146
imp 4147 83
= 11 228
imp 4149 83
all 4150
imp 4151 83
spec 137 0 250
spec 136 20 4153
imp 1700 83
= 11 111
imp 4156 83
all 4157
imp 4158 83
imp 4155 4159
spec 4160 0 250
= 229 9
imp 4162 83
all 4163
imp 4164 83
imp 1700 4165
spec 137 20 250
spec 4166 0 4167
mp 105 4168 250
subst 3968 147 8 4006 4169
mp 3958 250 4170
intro 4171
mp 3933 4161 4172
mp 276 4154 4173
subst 4152 147 8 4006 4174
mp 4148 250 4175
intro 4176
gen 4177
mp 150 3994 4178
intro 4179
dne 4180
mp 4125 250 4181
intro 4182
= 11 266
imp 4184 83
all 4185
imp 4186 83
spec 86 9 250
subst 4187 1 0 4095 4188
mp 4125 250 4189
intro 4190
mp 146 4183 4191
intro 4192
dne 4193
intro 4194
gen 4195
intro 4196
gen 4197
mp 4129 4144 4198
mp 161 4121 4199
intro 4200
= 147 1
imp 4202 83
= 9 147
imp 4204 83
all 4205
imp 4206 83
imp 4203 4207
imp 152 4208
all 4209
imp 1598 83
= 1 147
imp 4212 83
all 4213
imp 4214 83
imp 4211 4215
ind 152
mp 1598 250 1604
intro 4218
dne 4219
intro 4220
mp 4216 4217 4221
= 147 147
spec 4205 0 250
refl 147
law 4225
mp 4223 4224 4226
intro 4227
intro 4228
intro 4229
gen 4230
mp 4210 4222 4231
mp 153 4201 4232
intro 4233
nz 0
law 4235
+ 8 147
= 4237 1044
+ 0 9
= 4239 2
= 9 1
imp 4240 4241
+ 0 130
= 4243 16
= 130 8
imp 4244 4245
all 4246
spec 49 147 250
spec 4247 1 4248
spec 4242 8 4249
+ 20 9
= 4251 0
+ 130 8
= 4253 0
= 0 760
refl 1044
law 4256
subst 4255 1044 8 1046 4257
subst 4254 8 1044 4258 250
+ 54 16
= 0 4253
+ 840 8
= 4262 0
+ 54 21
= 4264 196
= 28 45
spec 18 8 250
spec 4266 0 4267
refl 4048
law 4269
subst 4265 11 16 4268 4270
+ 840 0
+ 54 28
= 4272 4273
spec 4050 8 4051
spec 4274 0 4275
subst 4263 4048 4260 4271 4276
= 4253 16
spec 4266 54 4267
s 760
= 4280 147
refl 3886
law 4282
subst 4281 1044 8 1046 4283
addS 8 1
law 4285
subst 2486 3886 9 4284 4286
subst 3199 234 9 4287 3201
subst 570 234 839 4279 4288
refl 10
law 4290
subst 4278 9 839 4289 4291
subst 4254 4047 4260 4277 4292
subst 4261 10 4260 4293 4291
+ 8 196
+ 20 839
= 4296 0
+ 20 196
= 4298 4273
+ 96 11
+ 8 97
= 4300 4301
all 4302
spec 37 8 250
spec 4303 54 4304
spec 4299 0 4305
subst 4297 4048 4260 4271 4306
= 4251 28
refl 4237
law 4309
subst 4308 147 196 3895 4310
subst 4252 4295 4260 4307 4311
subst 4252 4260 10 4294 4312
subst 4252 10 1044 4259 4313
mp 4238 4250 4314
mp 4202 4236 4315
mp 83 250 4316
intro 4317
gen 4318
mp 141 250 4319
intro 4320
dne 4321
intro 4322
gen 4323
mp 144 4234 4324
intro 4325
= 267 130
imp 4327 83
all 4328
imp 4329 83
spec 4328 0 250
+ 266 8
= 4332 147
= 0 119
refl 28
law 4335
subst 4334 28 8 250 4336
subst 246 8 28 4337 1705
= 4332 0
+ 54 45
s 28
s 119
= 0 4342
= 4342 0
+ 45 54
+ 8 96
+ 4346 54
= 4347 0
+ 0 840
= 4295 4048
spec 37 0 250
spec 36 54 4351
spec 4350 20 4352
+ 0 2187
+ 8 2223
= 4355 11
= 97 3904
spec 18 20 250
spec 4357 54 4358
refl 4354
law 4360
subst 4356 2187 840 4359 4361
+ 4346 0
= 4363 4301
spec 26 0 250
spec 25 20 4365
spec 4364 54 4366
subst 4348 4354 4349 4362 4367
subst 4348 4349 4340 4353 4368
s 45
= 0 4347
+ 45 1
s 4372
+ 4346 1
s 4374
= 4375 147
add0 45
law 4377
refl 4373
law 4379
subst 4376 4372 45 4378 4380
addS 45 1
law 4382
subst 4348 4373 4370 4381 4383
refl 4345
law 4385
subst 4371 4345 4370 4384 4386
= 4342 147
spec 4357 0 4358
refl 4341
law 4390
subst 4388 28 45 4389 4391
subst 4344 4370 4345 4387 4392
subst 4344 4345 4340 4369 4393
subst 4343 4341 4340 4394 4391
+ 960 8
= 4396 0
+ 54 119
= 4398 196
refl 4273
law 4400
subst 4399 28 45 4389 4401
= 4041 4015
spec 4050 20 4051
spec 4403 0 4404
subst 4397 4273 4340 4402 4405
= 4332 16
= 0 2223
= 2223 0
= 4061 147
refl 4280
law 4411
subst 4410 760 20 762 4412
addS 20 1
law 4414
subst 4409 4280 130 4413 4415
refl 2187
law 4417
subst 4408 2187 130 4416 4418
subst 576 2187 840 4359 4419
refl 131
law 4421
subst 4407 130 840 4420 4422
subst 4339 4272 4340 4406 4423
subst 4339 4340 4341 4395 4424
subst 4333 28 8 4338 4425
mp 132 4331 4426
intro 4427
mp 4330 250 4428
intro 4429
gen 4430
mp 91 250 4431
intro 4432
dne 4433
intro 4434
gen 4435
gen 4436
mp 138 4326 4437
intro 4438
= 1630 117
imp 4440 83
all 4441
imp 4442 83
= 1645 581
imp 4444 83
all 4445
imp 4446 83
+ 581 11
= 4448 117
spec 4445 11 250
+ 1644 21
= 4451 3904
= 0 207
= 0 1683
refl 2111
law 4455
subst 4454 2111 111 250 4456
refl 111
law 4458
subst 4453 111 2111 4457 4459
= 4451 1684
= 0 1670
refl 97
law 4463
subst 4462 97 20 250 4464
subst 252 20 97 4465 4003
= 4451 0
+ 96 207
+ 8 4468
+ 0 4469
+ 2111 97
+ 1683 1670
= 0 4472
= 4472 0
+ 8 207
+ 4475 3904
+ 20 206
+ 8 111
+ 4477 4478
= 4479 0
+ 0 4468
+ 8 4481
spec 4303 0 4304
spec 35 4468 4483
+ 207 3904
+ 8 4485
+ 206 4478
+ 20 4487
= 4488 28
= 4487 0
+ 0 581
+ 8 1644
= 4492 11
+ 0 206
= 1678 4494
spec 18 207 250
spec 4495 96 4496
refl 4491
law 4498
subst 4493 581 4468 4497 4499
+ 3654 11
+ 8 3759
= 4501 4502
all 4503
spec 37 207 250
spec 4504 0 4505
spec 3810 96 4506
subst 4490 4491 4481 4500 4507
refl 4486
law 4509
subst 4489 4485 4481 4508 4510
+ 4477 0
+ 20 1678
= 4512 4513
= 1614 4300
all 4515
spec 26 8 250
spec 4516 207 4517
spec 4514 3904 4518
subst 4480 4486 4482 4511 4519
subst 4480 4482 4470 4484 4520
+ 4475 97
+ 4477 1670
= 4523 4512
refl 4522
law 4525
subst 4524 97 3904 4020 4526
+ 0 1670
= 4472 4528
spec 4495 8 4496
refl 4471
law 4531
subst 4529 2111 4475 4530 4532
subst 4474 4522 4476 4527 4533
subst 4474 4476 4470 4521 4534
subst 4473 4471 4470 4535 4532
+ 4468 16
+ 111 206
+ 4538 288
= 4539 0
+ 0 4475
+ 96 4541
+ 8 4477
+ 111 4543
= 4544 0
+ 96 4475
+ 0 4546
+ 111 4477
+ 8 4548
= 4549 11
+ 111 28
+ 20 112
= 4551 4552
spec 4030 8 4031
spec 4553 207 4554
refl 4547
law 4556
subst 4550 4546 4469 4555 4557
+ 111 11
+ 8 112
= 4559 4560
spec 4030 0 4031
spec 4561 4475 4562
subst 4545 4547 4470 4558 4563
+ 207 16
+ 96 4565
+ 206 288
+ 111 4567
= 4568 112
= 4567 0
+ 0 2111
+ 8 1683
= 4572 11
refl 4571
law 4574
subst 4573 2111 4475 4530 4575
spec 3810 8 4506
subst 4570 4571 4541 4576 4577
refl 4566
law 4579
subst 4569 4565 4541 4578 4580
+ 4538 0
+ 111 1678
= 4582 4583
+ 2111 0
= 4585 4027
all 4586
spec 26 96 250
spec 4587 207 4588
spec 4584 16 4589
subst 4540 4566 4542 4581 4590
subst 4540 4542 4470 4564 4591
+ 4468 11
+ 4538 21
= 4594 4582
refl 4593
law 4596
subst 4595 11 16 4268 4597
+ 0 21
= 4451 4599
refl 4448
law 4601
subst 4600 581 4468 4497 4602
subst 4467 4593 4537 4598 4603
subst 4467 4537 4470 4592 4604
subst 4467 4470 4471 4536 4605
subst 4461 97 20 4466 4606
subst 4452 2111 111 4460 4607
mp 4449 4450 4608
intro 4609
mp 4447 250 4610
intro 4611
gen 4612
mp 100 250 4613
intro 4614
dne 4615
mp 4443 250 4616
intro 4617
gen 4618
mp 115 250 4619
intro 4620
dne 4621
intro 4622
intro 4623
gen 4624
gen 4625
gen 4626
gen 4627
mp 129 4439 4628
intro 4629
= 112 20
imp 4631 83
all 4632
imp 4633 83
= 4559 20
spec 2120 11 250
+ 207 21
= 4637 0
= 4637 16
= 0 738
refl 1670
law 4641
subst 4640 1670 96 250 4642
refl 96
law 4644
subst 256 96 1670 4643 4645
+ 0 4478
+ 1670 0
+ 738 8
= 0 4649
= 4649 0
+ 4478 0
+ 20 207
+ 4653 8
= 4654 0
+ 8 3834
spec 35 111 4483
+ 20 2111
= 4658 28
spec 3709 0 3710
refl 4560
law 4661
subst 4659 112 3834 4660 4662
+ 4653 0
+ 20 1664
= 4664 4665
spec 4516 111 4517
spec 4666 0 4667
subst 4655 4560 4656 4663 4668
subst 4655 4656 4647 4657 4669
= 4649 16
spec 3709 8 3710
refl 4648
law 4673
subst 4671 1670 4478 4672 4674
subst 4651 4652 4647 4670 4675
subst 4650 4648 4647 4676 4674
+ 111 16
+ 207 288
= 4679 0
+ 8 738
= 4681 11
refl 4528
law 4683
subst 4682 1670 4478 4672 4684
spec 3811 0 3812
spec 4029 8 4686
subst 4680 4528 4647 4685 4687
= 4637 1664
refl 4559
law 4690
subst 4689 11 16 4268 4691
subst 4638 4678 4647 4688 4692
subst 4638 4647 4648 4677 4693
subst 4639 1670 96 4646 4694
subst 4638 97 20 4466 4695
mp 4635 4636 4696
intro 4697
mp 2122 250 4698
intro 4699
gen 4700
mp 100 250 4701
intro 4702
dne 4703
mp 4634 250 4704
intro 4705
gen 4706
mp 100 250 4707
intro 4708
dne 4709
intro 4710
intro 4711
gen 4712
gen 4713
gen 4714
mp 110 4630 4715
intro 4716
= 1044 0
spec 90 1 250
= 760 0
subst 4720 8 0 250 1046
mp 4718 4719 4721
intro 4722
intro 4723
gen 4724
gen 4725
mp 95 4717 4726
intro 4727
spec 84 0 250
mp 6 4729 3869
intro 4730
gen 4731
mp 87 4728 4732
intro 4733
* 188 8
= 4735 0
* 0 21
* 8 188
= 4738 0
* 0 20
+ 4740 64
* 8 96
* 8 20
+ 4742 4743
= 4744 0
+ 70 64
+ 3669 4743
= 4747 3671
spec 66 0 250
spec 65 8 4749
refl 4746
law 4751
subst 4748 64 59 4750 4752
+ 0 4743
= 4744 4754
spec 65 20 4749
refl 4741
law 4757
subst 4755 4740 70 4756 4758
subst 4745 4746 77 4753 4759
* 8 97
+ 4742 59
= 4761 4762
spec 74 0 250
spec 73 20 4764
spec 4763 8 4765
subst 4739 4741 77 4760 4766
* 188 0
* 0 188
= 4768 4769
spec 66 21 250
spec 4770 0 4771
subst 4736 4737 77 4767 4772
gen 4773
gen 4774
gen 4775
mp 81 4734 4776
intro 4777
* 20 4237
* 20 147
+ 69 4780
= 4779 4781
imp 72 4782
all 4783
* 8 2
* 8 1
+ 59 4786
= 4785 4787
ind 72
* 20 1044
= 4790 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4794 4795
* 20 1
= 0 4797
mul0 8
law 4799
refl 4786
law 4801
subst 4798 4786 1 4800 4802
refl 4793
law 4804
subst 4796 1 4786 4803 4805
= 0 4794
add0 59
law 4808
subst 4807 4793 59 4809 4805
subst 4792 4793 4787 4806 4810
= 4790 70
refl 4785
law 4813
subst 4812 2 0 797 4814
subst 4791 59 4787 4811 4815
mp 4788 4789 4816
* 96 4251
= 4818 0
* 20 12
s 21
* 96 4821
= 4822 0
+ 68 20
* 96 21
+ 4825 96
= 4826 0
+ 71 20
* 96 20
+ 4829 3669
+ 4830 96
= 4831 0
+ 70 20
+ 69 4833
+ 3669 96
+ 4829 4835
+ 4829 0
= 4836 4837
* 96 9
= 0 4839
mulS 20 0
law 4841
refl 4780
law 4843
subst 4840 4780 4833 4842 4844
refl 4834
law 4846
subst 4838 4833 4780 4845 4847
+ 4830 0
+ 4829 3671
= 4849 4850
* 111 96
+ 4852 8
+ 4853 0
+ 4852 11
= 4854 4855
all 4856
spec 26 69 250
spec 4857 70 4858
spec 4851 20 4859
subst 4832 4834 4781 4848 4860
= 4826 3904
refl 4824
law 4863
subst 4862 68 71 250 4864
subst 4827 4828 4781 4861 4865
mulS 20 11
law 4867
subst 4823 4824 4781 4866 4868
* 96 0
= 4818 4870
addS 8 0
law 4872
refl 4779
law 4874
subst 4871 4237 12 4873 4875
subst 4819 4820 4781 4869 4876
intro 4877
gen 4878
mp 4784 4817 4879
gen 4880
gen 4881
mp 75 4778 4882
intro 4883
* 8 147
* 147 8
= 4885 4886
imp 65 4887
all 4888
* 0 1
= 4890 51
ind 65
= 4786 0
= 0 353
refl 51
law 4895
subst 4894 51 1 785 4896
mul0 0
law 4898
subst 4893 1 51 4897 4899
mp 4891 4892 4900
* 20 9
= 4902 0
+ 59 8
+ 69 20
= 4905 0
+ 64 8
* 9 20
= 0 4908
spec 62 0 250
spec 61 8 4910
refl 4886
law 4912
subst 4909 4886 4907 4911 4913
= 4905 45
refl 4904
law 4916
subst 4915 59 64 250 4917
subst 4906 4907 4886 4914 4918
mulS 8 0
law 4920
subst 4903 4904 4886 4919 4921
intro 4922
gen 4923
mp 4889 4901 4924
gen 4925
mp 67 4884 4926
intro 4927
* 9 147
+ 4885 147
= 4929 4930
imp 61 4931
all 4932
* 147 1
+ 4890 1
= 4934 4935
ind 61
* 9 1
= 4938 0
+ 4786 1
= 0 4940
add0 4890
law 4942
refl 4935
law 4944
subst 4941 4935 4890 4943 4945
= 0 4786
refl 4890
law 4948
subst 4947 4890 1 4899 4949
subst 1206 4890 4935 4946 4950
mul0 147
law 4952
subst 4939 1 4935 4951 4953
mp 4936 4937 4954
* 130 9
= 4956 0
+ 58 9
* 130 8
+ 4959 130
= 4960 0
+ 60 9
+ 69 8
+ 4963 130
= 4964 0
+ 60 8
s 4966
+ 4963 20
s 4968
= 4969 0
+ 4904 0
s 4971
+ 4905 8
s 4973
= 4974 0
+ 4904 147
+ 4905 9
= 4977 4239
= 0 4902
refl 4885
law 4980
subst 4979 4885 4904 4921 4981
refl 4976
law 4983
subst 4978 4904 4885 4982 4984
= 0 4977
addS 4904 0
law 4987
subst 4986 4976 4972 4988 4984
subst 4975 4976 4930 4985 4989
= 4969 147
+ 4963 0
+ 4795 8
= 4992 4993
+ 4829 8
+ 4995 0
+ 4837 8
= 4996 4997
all 4998
spec 32 59 250
spec 4999 0 5000
spec 4994 8 5001
refl 4967
law 5003
subst 4991 4966 4971 5002 5004
subst 4970 4972 4930 4990 5005
addS 60 8
law 5007
subst 4965 4967 4930 5006 5008
= 4960 4243
refl 4958
law 5011
subst 5010 58 60 250 5012
subst 4961 4962 4930 5009 5013
mulS 9 0
law 5015
subst 4957 4958 4930 5014 5016
intro 5017
gen 5018
mp 4933 4955 5019
gen 5020
mp 63 4928 5021
intro 5022
* 54 147
= 5024 147
imp 56 5025
all 5026
* 54 1
= 5028 1
ind 56
mul0 54
law 5031
mp 5029 5030 5032
* 54 9
= 5034 0
+ 346 54
= 5036 0
s 531
+ 346 1
s 5039
= 5040 0
s 55
s 346
= 5043 147
refl 5042
law 5045
subst 5044 55 0 250 5046
= 5040 147
add0 55
law 5049
refl 5038
law 5051
subst 5048 531 55 5050 5052
subst 5041 5042 147 5047 5053
addS 55 1
law 5055
subst 5037 5038 147 5054 5056
mulS 54 0
law 5058
subst 5035 534 147 5057 5059
intro 5060
gen 5061
mp 5027 5033 5062
mp 57 5023 5063
intro 5064
* 1 147
= 5066 1
imp 52 5067
all 5068
* 1 1
= 5070 1
ind 52
mul0 1
law 5073
mp 5071 5072 5074
* 1 9
= 5076 0
+ 353 1
= 5078 0
add0 51
law 5080
subst 5079 51 1 250 5081
mulS 1 0
law 5083
subst 5077 701 1 5082 5084
intro 5085
gen 5086
mp 5069 5075 5087
mp 53 5065 5088
intro 5089
= 97 28
= 96 20
imp 5091 5092
= 112 11
imp 5094 732
all 5095
spec 43 20 250
spec 5096 8 5097
spec 5093 0 5098
= 4346 0
spec 17 8 3883
subst 5100 16 11 5101 250
subst 593 45 11 5102 4389
mp 39 5099 5103
intro 5104
gen 5105
gen 5106
gen 5107
mp 50 5090 5108
intro 5109
+ 20 147
= 5111 4237
imp 5112 40
imp 41 5113
all 5114
= 1044 2
imp 5116 88
ind 41
subst 4720 2 0 797 250
subst 187 1044 0 5119 4258
intro 5120
mp 5117 5118 5121
= 4341 12
inj 28 11
law 5124
+ 96 9
= 5126 0
subst 5127 4237 12 4873 250
= 0 5126
addS 20 0
law 5130
refl 5111
law 5132
subst 5129 5111 4341 5131 5133
subst 4344 5111 12 5128 5134
mp 5123 5125 5135
mp 39 250 5136
intro 5137
intro 5138
gen 5139
mp 5115 5122 5140
gen 5141
gen 5142
mp 44 5110 5143
intro 5144
+ 96 21
= 5146 0
+ 188 8
= 5148 0
+ 20 97
= 2046 5150
spec 4516 20 4517
spec 5151 0 5152
= 5148 16
spec 4357 8 4358
refl 22
law 5156
subst 5154 21 288 5155 5157
subst 5149 289 34 5153 5158
= 0 5148
+ 188 0
+ 96 28
= 5161 5162
= 4648 4559
all 5164
spec 26 20 250
spec 5165 8 5166
spec 5163 0 5167
subst 5160 22 23 5168 5157
subst 5147 22 34 5159 5169
gen 5170
gen 5171
gen 5172
mp 38 5145 5173
intro 5174
+ 20 16
= 0 1723
spec 5165 0 5166
spec 4515 8 5178
refl 29
law 5180
subst 5177 29 5176 5179 5181
= 5146 97
refl 23
law 5184
subst 5183 11 16 4268 5185
subst 5147 5176 29 5182 5186
subst 5149 23 29 5187 5168
gen 5188
gen 5189
gen 5190
mp 33 5175 5191
intro 5192
+ 21 147
+ 20 4237
= 5194 5195
imp 24 5196
all 5197
+ 11 1
+ 8 2
= 5199 5200
ind 24
+ 21 1
= 5203 0
= 21 28
= 0 1044
refl 2
law 5207
subst 5206 2 0 797 5208
refl 11
law 5210
subst 5205 0 2 5209 5211
add0 11
law 5213
subst 5204 11 5200 5212 5214
mp 5201 5202 5215
+ 188 9
= 5217 0
s 22
s 5148
= 5220 0
s 23
s 5146
= 5223 0
+ 20 12
+ 96 4821
= 5226 97
= 0 4251
subst 5228 4237 12 4873 4310
refl 5225
law 5230
subst 5227 12 4237 5229 5231
= 0 5226
addS 20 11
law 5234
subst 5233 5225 5222 5235 5231
subst 5224 5225 5195 5232 5236
= 5220 147
refl 5219
law 5239
subst 5238 22 23 250 5240
subst 5221 5222 5195 5237 5241
addS 21 0
law 5243
subst 5218 5219 5195 5242 5244
intro 5245
gen 5246
mp 5198 5216 5247
gen 5248
gen 5249
mp 27 5193 5250
intro 5251
+ 147 8
= 4237 5253
imp 17 5254
all 5255
= 2 5
ind 17
= 0 1038
refl 5
law 5260
subst 5259 5 0 3869 5261
subst 4718 0 5 5262 797
mp 5257 5258 5263
= 4821 0
s 16
+ 9 20
= 0 5267
spec 14 0 250
spec 13 8 5269
refl 5253
law 5271
subst 5268 5253 5266 5270 5272
= 4821 147
refl 12
law 5275
subst 5274 11 16 250 5276
subst 5265 5266 5253 5273 5277
subst 4252 12 5253 5278 4873
intro 5279
gen 5280
mp 5256 5264 5281
gen 5282
mp 19 5252 5283
intro 5284
+ 9 147
s 4237
= 5286 5287
imp 13 5288
all 5289
+ 147 1
= 5291 3885
ind 13
+ 9 1
= 5294 0
subst 4204 0 2 5209 4226
add0 147
law 5297
subst 5295 147 3885 5296 5298
mp 5292 5293 5299
+ 130 9
= 5301 0
s 10
s 4253
= 5304 0
s 12
s 4821
= 5307 147
refl 5306
law 5309
subst 5308 12 4237 5229 5310
= 5304 147
refl 5303
law 5313
subst 5312 10 12 250 5314
subst 5305 5306 5287 5311 5315
addS 9 0
law 5317
subst 5302 5303 5287 5316 5318
intro 5319
gen 5320
mp 5290 5300 5321
gen 5322
mp 15 5285 5323
intro 5324
+ 1 147
= 5326 147
imp 6 5327
all 5328
ind 6
mp 651 5330 803
+ 1 9
= 5332 0
s 5
s 1038
= 5335 147
refl 5334
law 5337
subst 5336 5 0 250 5338
addS 1 0
law 5340
subst 5333 5334 147 5339 5341
intro 5342
gen 5343
mp 5329 5331 5344
mp 7 5325 5345
intro 5346
gen 797
mp 4 5347 5348"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n3 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = n1)) → False)) → False) → (n3 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n1))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n3 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = n1))) → (n3 = n2))))))) :=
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
