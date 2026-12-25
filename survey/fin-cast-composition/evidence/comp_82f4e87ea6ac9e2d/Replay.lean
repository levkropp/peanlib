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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
z
s 25
+ 2 26
= 27 10
= 2 11
imp 28 29
imp 18 30
imp 24 31
all 32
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
s 96
+ 228 0
= 229 111
imp 230 83
all 231
imp 232 83
= 8 20
imp 233 234
= 8 130
imp 116 236
+ 0 54
= 238 8
= 238 20
= 20 228
= 0 96
imp 241 242
imp 240 243
s 111
= 8 245
= 0 111
imp 246 247
imp 239 248
all 249
= 0 20
imp 236 251
imp 239 252
all 253
all 254
= 11 96
imp 256 83
all 257
imp 258 83
hyp
spec 173 0 260
spec 172 20 261
= 229 8
imp 263 83
all 264
imp 265 83
imp 266 83
+ 245 0
= 268 8
imp 269 83
all 270
imp 271 83
imp 272 83
= 11 111
imp 274 83
all 275
imp 276 83
imp 273 277
spec 184 20 260
spec 278 0 279
+ 20 228
+ 281 8
s 282
+ 283 0
= 284 282
imp 285 83
all 286
imp 287 83
+ 8 130
+ 289 0
spec 143 290 260
+ 8 54
+ 292 20
+ 293 228
+ 294 0
= 295 282
imp 296 83
all 297
imp 298 83
= 284 294
imp 300 83
all 301
imp 302 83
+ 96 245
+ 304 20
s 305
+ 306 0
+ 20 54
+ 308 96
+ 309 245
= 307 310
imp 311 83
all 312
imp 313 83
+ 310 0
= 315 8
imp 316 83
all 317
imp 318 83
= 307 8
imp 320 83
all 321
imp 322 83
imp 319 323
imp 314 324
s 207
+ 111 326
+ 327 96
s 328
+ 329 0
= 330 20
imp 331 83
all 332
imp 333 83
= 330 8
imp 335 83
all 336
imp 337 83
imp 92 338
imp 334 339
all 340
+ 238 8
+ 342 130
s 290
spec 109 344 260
spec 341 343 345
spec 325 290 346
+ 344 1
= 348 343
spec 301 1 260
+ 283 1
= 351 0
* 54 8
* 54 20
s 54
+ 354 355
+ 353 356
+ 55 357
= 0 294
= 294 0
+ 199 54
+ 353 361
+ 55 362
* 1 8
+ 354 54
+ 364 365
+ 51 366
+ 363 367
+ 362 366
= 369 357
+ 54 1
= 371 54
* 1 96
+ 373 54
+ 354 374
* 54 96
+ 376 54
+ 199 377
+ 375 378
+ 376 355
+ 354 380
= 379 381
+ 55 375
+ 51 378
+ 383 384
+ 55 381
= 385 386
imp 382 387
imp 372 388
* 1 111
+ 390 54
+ 376 391
* 54 111
+ 393 54
+ 373 394
+ 392 395
= 396 8
+ 55 392
+ 51 395
+ 398 399
+ 55 8
= 400 401
imp 397 402
imp 372 403
all 404
= 371 20
* 1 207
+ 407 54
+ 393 408
* 54 207
+ 410 54
+ 390 411
+ 409 412
= 413 8
+ 55 409
+ 51 412
+ 415 416
= 417 217
imp 414 418
imp 406 419
all 420
all 421
* 1 206
+ 423 54
+ 410 424
+ 425 96
= 426 8
+ 55 425
+ 51 96
+ 428 429
= 430 217
imp 427 431
imp 406 432
all 433
all 434
all 435
+ 55 111
+ 437 429
= 438 217
imp 211 439
imp 406 440
all 441
all 442
all 443
all 444
+ 54 207
= 446 20
+ 437 215
= 448 217
imp 211 449
imp 447 450
all 451
all 452
all 453
all 454
all 455
spec 226 54 260
spec 456 1 457
spec 445 362 458
spec 436 366 459
spec 422 54 460
spec 405 357 461
spec 389 0 462
spec 3 54 260
mp 372 463 464
+ 361 365
= 466 356
+ 374 377
= 468 380
+ 55 374
+ 51 377
+ 470 471
+ 55 380
= 472 473
imp 469 474
imp 372 475
+ 391 394
= 477 8
+ 55 391
+ 51 394
+ 479 480
= 481 401
imp 478 482
imp 372 483
all 484
+ 408 411
= 486 8
+ 55 408
+ 51 411
+ 488 489
= 490 217
imp 487 491
imp 406 492
all 493
all 494
+ 424 96
= 496 8
+ 55 424
+ 498 429
= 499 217
imp 497 500
imp 406 501
all 502
all 503
all 504
spec 445 361 458
spec 505 365 506
spec 495 54 507
spec 485 356 508
spec 476 8 509
mp 372 510 464
+ 54 54
= 512 355
+ 1 54
= 514 54
+ 51 54
+ 55 54
+ 516 517
+ 55 355
= 518 519
imp 513 520
imp 515 521
= 512 8
= 518 401
imp 523 524
imp 515 525
all 526
= 514 20
= 518 217
imp 523 529
imp 528 530
all 531
all 532
+ 54 96
= 534 8
+ 55 96
+ 516 536
= 537 217
imp 535 538
imp 528 539
all 540
all 541
all 542
+ 51 111
+ 544 536
= 545 217
imp 211 546
imp 528 547
all 548
all 549
all 550
all 551
+ 1 207
= 553 20
+ 544 215
= 555 217
imp 211 556
imp 554 557
all 558
all 559
all 560
all 561
all 562
spec 226 1 260
spec 563 54 564
spec 552 54 565
spec 543 54 566
spec 533 54 567
spec 527 355 568
spec 522 20 569
spec 6 54 260
mp 515 570 571
= 512 0
s 371
= 574 147
refl 574
law 576
subst 575 371 54 464 577
addS 54 1
law 579
subst 573 574 355 578 580
mp 513 572 581
mp 467 511 582
mp 370 465 583
= 130 367
= 342 363
+ 353 375
= 293 587
= 228 0
+ 587 0
= 294 590
imp 589 591
imp 588 592
= 309 8
= 245 0
= 310 11
imp 595 596
imp 594 597
all 598
+ 96 54
+ 600 111
= 601 8
+ 601 20
= 603 11
imp 187 604
imp 602 605
all 606
all 607
spec 194 342 260
spec 608 130 609
spec 599 363 610
spec 593 367 611
= 293 0
+ 364 361
+ 55 614
+ 199 1
+ 353 616
+ 51 617
+ 615 618
+ 614 617
= 620 362
+ 199 374
+ 373 1
+ 354 623
+ 622 624
= 625 375
+ 55 622
+ 51 624
+ 627 628
= 629 383
imp 626 630
imp 372 631
+ 373 391
+ 390 1
+ 376 634
+ 633 635
= 636 8
+ 55 633
+ 51 635
+ 638 639
= 640 401
imp 637 641
imp 372 642
all 643
+ 390 408
+ 407 1
+ 393 646
+ 645 647
= 648 8
+ 55 645
+ 51 647
+ 650 651
= 652 217
imp 649 653
imp 406 654
all 655
all 656
+ 407 424
+ 658 96
= 659 8
+ 55 658
+ 661 429
= 662 217
imp 660 663
imp 406 664
all 665
all 666
all 667
spec 445 614 458
spec 668 617 669
spec 657 54 670
spec 644 362 671
spec 632 0 672
mp 372 673 464
+ 361 616
= 675 361
+ 374 623
= 677 374
+ 51 374
+ 55 623
+ 679 680
= 681 470
imp 678 682
imp 515 683
+ 391 634
= 685 8
+ 51 391
+ 55 634
+ 687 688
= 689 401
imp 686 690
imp 515 691
all 692
+ 408 646
= 694 8
+ 51 408
+ 55 646
+ 696 697
= 698 217
imp 695 699
imp 528 700
all 701
all 702
+ 51 424
+ 704 536
= 705 217
imp 497 706
imp 528 707
all 708
all 709
all 710
spec 552 361 565
spec 711 616 712
spec 703 54 713
spec 693 361 714
spec 684 8 715
mp 515 716 571
+ 1 1
= 718 1
+ 51 1
+ 516 720
= 721 516
imp 372 722
imp 719 723
= 371 8
+ 51 8
= 721 726
imp 725 727
imp 719 728
all 729
= 718 20
= 721 217
imp 725 732
imp 731 733
all 734
all 735
+ 516 429
= 737 217
imp 535 738
imp 731 739
all 740
all 741
all 742
+ 544 429
= 744 217
imp 211 745
imp 731 746
all 747
all 748
all 749
all 750
spec 563 1 564
spec 751 54 752
spec 743 1 753
spec 736 1 754
spec 730 54 755
spec 724 20 756
spec 3 1 260
mp 719 757 758
mp 372 759 464
mp 676 717 760
mp 621 674 761
= 8 618
= 238 615
+ 353 622
= 292 765
+ 765 0
= 293 767
imp 187 768
imp 766 769
= 308 8
= 96 0
= 309 11
imp 772 773
imp 771 774
all 775
= 600 8
+ 600 20
= 778 11
imp 187 779
imp 777 780
all 781
all 782
spec 194 238 260
spec 783 8 784
spec 776 615 785
spec 770 618 786
= 292 0
+ 364 616
+ 55 789
+ 51 614
+ 790 791
+ 789 614
= 793 614
+ 199 623
+ 795 622
= 796 622
+ 55 795
+ 51 622
+ 798 799
= 800 627
imp 797 801
imp 372 802
+ 373 634
+ 804 633
= 805 8
+ 55 804
+ 51 633
+ 807 808
= 809 401
imp 806 810
imp 372 811
all 812
+ 390 646
+ 814 645
= 815 8
+ 55 814
+ 51 645
+ 817 818
= 819 217
imp 816 820
imp 406 821
all 822
all 823
+ 423 1
+ 407 825
+ 826 96
= 827 8
+ 55 826
+ 829 429
= 830 217
imp 828 831
imp 406 832
all 833
all 834
all 835
spec 445 789 458
spec 836 614 837
spec 824 54 838
spec 813 614 839
spec 803 0 840
mp 372 841 464
+ 616 361
= 843 361
+ 623 374
= 845 374
+ 51 623
+ 847 679
= 848 679
imp 846 849
imp 719 850
+ 634 391
= 852 8
+ 51 634
+ 854 687
= 855 726
imp 853 856
imp 719 857
all 858
+ 646 408
= 860 8
+ 51 646
+ 862 696
= 863 217
imp 861 864
imp 731 865
all 866
all 867
+ 825 96
= 869 8
+ 51 825
+ 871 429
= 872 217
imp 870 873
imp 731 874
all 875
all 876
all 877
spec 751 616 752
spec 878 361 879
spec 868 1 880
spec 859 361 881
spec 851 8 882
mp 719 883 758
+ 720 516
= 885 516
imp 515 886
imp 719 887
= 514 8
= 885 726
imp 889 890
imp 719 891
all 892
= 885 217
imp 889 894
imp 731 895
all 896
all 897
+ 1 96
= 899 8
+ 720 429
= 901 217
imp 900 902
imp 731 903
all 904
all 905
all 906
spec 751 1 752
spec 907 54 908
spec 898 1 909
spec 893 54 910
spec 888 20 911
mp 719 912 758
mp 515 913 571
mp 844 884 914
mp 794 842 915
= 54 791
= 0 790
+ 353 795
= 8 919
= 54 0
+ 919 0
= 292 922
imp 921 923
imp 920 924
= 308 11
imp 921 926
imp 40 927
all 928
spec 194 0 260
spec 193 54 930
spec 929 790 931
spec 925 791 932
= 0 919
= 919 0
add0 0
law 936
+ 0 789
+ 8 795
= 939 11
= 795 0
add0 1
law 942
+ 1 616
+ 1 623
= 945 5
= 623 0
= 623 2
spec 52 20 260
refl 616
law 950
subst 948 199 1 949 951
subst 947 718 1 943 952
refl 944
law 954
subst 946 616 1 953 955
+ 0 623
= 795 957
spec 52 8 260
refl 789
law 960
subst 958 364 1 959 961
subst 941 944 718 956 962
subst 941 718 1 943 963
refl 938
law 965
subst 940 789 1 964 966
+ 0 795
= 919 968
spec 56 0 260
refl 790
law 971
subst 969 55 0 970 972
subst 935 938 2 967 973
subst 935 2 0 937 974
subst 934 790 0 975 972
mp 918 933 976
= 54 614
+ 364 0
= 54 979
imp 921 980
spec 204 0 260
spec 203 54 982
spec 981 614 983
= 54 361
= 54 200
imp 921 986
+ 373 0
= 8 988
imp 88 989
all 990
spec 204 8 260
spec 991 54 992
spec 987 361 993
= 54 54
= 54 988
imp 921 996
+ 390 0
= 8 998
imp 88 999
all 1000
spec 204 20 260
spec 1001 54 1002
spec 997 54 1003
refl 54
law 1005
mp 995 1004 1006
mp 985 994 1007
mp 978 984 1008
mp 917 977 1009
subst 788 792 615 916 1010
mp 764 787 1011
+ 364 624
= 0 1013
= 1013 0
+ 1 8
spec 6 8 260
+ 1 617
+ 1 624
= 1019 5
= 624 0
+ 8 1
add0 8
law 1023
+ 8 616
+ 20 623
= 1026 28
refl 1025
law 1028
subst 1027 616 1 953 1029
= 624 957
spec 56 8 260
refl 617
law 1033
subst 1031 353 8 1032 1034
subst 1021 1025 1022 1030 1035
subst 1021 1022 8 1024 1036
refl 1018
law 1038
subst 1020 617 8 1037 1039
+ 0 624
= 1013 1041
spec 52 0 260
refl 618
law 1044
subst 1042 51 1 1043 1045
subst 1015 1018 1016 1040 1046
subst 1015 1016 8 1017 1047
subst 1014 618 8 1048 1045
mp 763 1012 1049
subst 613 619 363 762 1050
mp 586 612 1051
+ 54 20
= 534 0
+ 354 1
+ 364 1055
+ 51 1056
+ 791 1057
+ 614 1056
= 1059 366
+ 376 1
+ 199 1061
+ 622 1062
= 1063 378
+ 51 1062
+ 799 1065
= 1066 384
imp 1064 1067
imp 719 1068
+ 393 1
+ 373 1070
+ 633 1071
= 1072 8
+ 51 1071
+ 808 1074
= 1075 726
imp 1073 1076
imp 719 1077
all 1078
+ 410 1
+ 390 1080
+ 645 1081
= 1082 8
+ 51 1081
+ 818 1084
= 1085 217
imp 1083 1086
imp 731 1087
all 1088
all 1089
+ 51 658
+ 1091 429
= 1092 217
imp 660 1093
imp 731 1094
all 1095
all 1096
all 1097
spec 751 614 752
spec 1098 1056 1099
spec 1090 1 1100
spec 1079 366 1101
spec 1069 0 1102
mp 719 1103 758
+ 361 1055
= 1105 365
+ 374 1061
= 1107 377
+ 51 1061
+ 679 1109
= 1110 471
imp 1108 1111
imp 719 1112
+ 391 1070
= 1114 8
+ 51 1070
+ 687 1116
= 1117 726
imp 1115 1118
imp 719 1119
all 1120
+ 408 1080
= 1122 8
+ 51 1080
+ 696 1124
= 1125 217
imp 1123 1126
imp 731 1127
all 1128
all 1129
+ 704 429
= 1131 217
imp 497 1132
imp 731 1133
all 1134
all 1135
all 1136
spec 751 361 752
spec 1137 1055 1138
spec 1130 1 1139
spec 1121 365 1140
spec 1113 8 1141
mp 719 1142 758
+ 55 1
+ 516 1144
= 1145 517
imp 372 1146
imp 515 1147
= 1145 401
imp 725 1149
imp 515 1150
all 1151
= 1145 217
imp 725 1153
imp 528 1154
all 1155
all 1156
spec 543 1 566
spec 1157 54 1158
spec 1152 54 1159
spec 1148 20 1160
mp 515 1161 571
mp 372 1162 464
mp 1106 1143 1163
mp 1060 1104 1164
= 20 1057
+ 364 622
= 54 1167
+ 1167 0
= 534 1169
imp 772 1170
imp 1168 1171
= 54 8
= 111 0
+ 54 111
= 1175 11
imp 1174 1176
imp 1173 1177
all 1178
= 1053 11
imp 187 1180
imp 1173 1181
all 1182
all 1183
spec 194 54 260
spec 1184 20 1185
spec 1179 791 1186
spec 1172 1057 1187
mp 917 1188 1009
+ 364 1062
= 0 1190
= 1190 0
+ 1 20
spec 6 20 260
+ 1 1056
+ 1 1062
= 1196 5
= 1062 0
+ 1 1055
+ 1 1061
= 1200 5
= 1061 0
+ 20 1
add0 20
law 1204
= 1061 2
spec 56 20 260
refl 1055
law 1208
subst 1206 354 20 1207 1209
subst 1202 1203 20 1205 1210
refl 1199
law 1212
subst 1201 1055 20 1211 1213
+ 0 1061
= 1062 1215
refl 1056
law 1217
subst 1216 364 1 959 1218
subst 1198 1199 1193 1214 1219
subst 1198 1193 20 1194 1220
refl 1195
law 1222
subst 1197 1056 20 1221 1223
+ 0 1062
= 1190 1225
refl 1057
law 1227
subst 1226 51 1 1043 1228
subst 1192 1195 1193 1224 1229
subst 1192 1193 20 1194 1230
subst 1191 1057 20 1231 1228
mp 1166 1189 1232
subst 1054 1058 367 1165 1233
spec 197 20 260
subst 589 1053 367 1234 1235
mp 585 1052 1236
subst 360 368 358 584 1237
refl 343
law 1239
subst 359 343 358 1238 1240
+ 51 789
+ 358 1242
+ 357 789
= 1244 357
+ 381 795
= 1246 381
+ 51 795
+ 386 1248
= 1249 386
imp 1247 1250
imp 372 1251
+ 393 355
+ 376 1253
+ 1254 804
= 1255 8
+ 55 1254
+ 51 804
+ 1257 1258
= 1259 401
imp 1256 1260
imp 372 1261
all 1262
+ 410 355
+ 393 1264
+ 1265 814
= 1266 8
+ 55 1265
+ 51 814
+ 1268 1269
= 1270 217
imp 1267 1271
imp 406 1272
all 1273
all 1274
* 54 206
+ 1276 355
+ 410 1277
+ 1278 96
= 1279 8
+ 55 1278
+ 1281 429
= 1282 217
imp 1280 1283
imp 406 1284
all 1285
all 1286
all 1287
spec 445 357 458
spec 1288 789 1289
spec 1275 54 1290
spec 1263 357 1291
spec 1252 0 1292
mp 372 1293 464
+ 356 616
= 1295 356
+ 380 623
= 1297 380
+ 473 847
= 1299 473
imp 1298 1300
imp 372 1301
+ 1253 634
= 1303 8
+ 55 1253
+ 1305 854
= 1306 401
imp 1304 1307
imp 372 1308
all 1309
+ 1264 646
= 1311 8
+ 55 1264
+ 1313 862
= 1314 217
imp 1312 1315
imp 406 1316
all 1317
all 1318
+ 1277 96
= 1320 8
+ 55 1277
+ 1322 429
= 1323 217
imp 1321 1324
imp 406 1325
all 1326
all 1327
all 1328
spec 445 356 458
spec 1329 616 1330
spec 1319 54 1331
spec 1310 356 1332
spec 1302 8 1333
mp 372 1334 464
+ 355 1
= 1336 355
+ 519 720
= 1338 519
imp 1337 1339
imp 372 1340
= 1336 8
= 1338 401
imp 1342 1343
imp 372 1344
all 1345
= 1338 217
imp 1342 1347
imp 406 1348
all 1349
all 1350
+ 355 96
= 1352 8
+ 519 429
= 1354 217
imp 1353 1355
imp 406 1356
all 1357
all 1358
all 1359
spec 445 355 458
spec 1360 1 1361
spec 1351 54 1362
spec 1346 355 1363
spec 1341 20 1364
mp 372 1365 464
spec 3 355 260
mp 1337 1366 1367
mp 1296 1335 1368
mp 1245 1294 1369
= 1 1242
= 344 358
+ 353 381
= 283 1373
= 1 0
+ 1373 0
= 351 1376
imp 1375 1377
imp 1374 1378
= 306 8
+ 306 1
= 1381 11
imp 1375 1382
imp 1380 1383
all 1384
= 329 8
+ 329 20
= 1387 11
imp 187 1388
imp 1386 1389
all 1390
all 1391
spec 194 344 260
spec 1392 1 1393
spec 1385 358 1394
spec 1379 1242 1395
= 283 0
+ 54 290
+ 54 282
= 1399 0
+ 353 365
+ 55 1401
+ 791 1402
+ 614 1401
= 1404 357
+ 354 377
+ 622 1406
= 1407 381
+ 55 1406
+ 799 1409
= 1410 386
imp 1408 1411
imp 515 1412
+ 376 394
+ 633 1414
= 1415 8
+ 55 1414
+ 808 1417
= 1418 401
imp 1416 1419
imp 515 1420
all 1421
+ 393 411
+ 645 1423
= 1424 8
+ 55 1423
+ 818 1426
= 1427 217
imp 1425 1428
imp 528 1429
all 1430
all 1431
+ 1091 536
= 1433 217
imp 660 1434
imp 528 1435
all 1436
all 1437
all 1438
spec 552 614 565
spec 1439 1401 1440
spec 1432 54 1441
spec 1422 357 1442
spec 1413 0 1443
mp 515 1444 571
+ 55 377
+ 679 1446
= 1447 473
imp 469 1448
imp 515 1449
+ 55 394
+ 687 1451
= 1452 401
imp 478 1453
imp 515 1454
all 1455
+ 55 411
+ 696 1457
= 1458 217
imp 487 1459
imp 528 1460
all 1461
all 1462
spec 711 365 712
spec 1463 54 1464
spec 1456 356 1465
spec 1450 8 1466
mp 515 1467 571
mp 467 1468 582
mp 1405 1445 1469
= 290 1402
= 282 0
= 1399 1169
imp 1472 1473
imp 1168 1474
= 305 0
+ 54 305
= 1477 11
imp 1476 1478
imp 1173 1479
all 1480
spec 1184 290 1185
spec 1481 791 1482
spec 1475 1402 1483
mp 917 1484 1009
+ 51 1401
+ 1486 790
+ 1401 789
= 1488 1401
+ 1406 795
= 1490 1406
+ 51 1406
+ 1492 798
= 1493 1409
imp 1491 1494
imp 515 1495
+ 1414 804
= 1497 8
+ 51 1414
+ 1499 807
= 1500 401
imp 1498 1501
imp 515 1502
all 1503
+ 1423 814
= 1505 8
+ 51 1423
+ 1507 817
= 1508 217
imp 1506 1509
imp 528 1510
all 1511
all 1512
+ 1276 54
+ 410 1514
+ 1515 96
= 1516 8
+ 51 1515
+ 1518 536
= 1519 217
imp 1517 1520
imp 528 1521
all 1522
all 1523
all 1524
spec 552 1401 565
spec 1525 789 1526
spec 1513 54 1527
spec 1504 1401 1528
spec 1496 0 1529
mp 515 1530 571
+ 365 616
= 1532 365
+ 377 623
= 1534 377
+ 1446 847
= 1536 1446
imp 1535 1537
imp 372 1538
+ 394 634
= 1540 8
+ 1451 854
= 1542 401
imp 1541 1543
imp 372 1544
all 1545
+ 411 646
= 1547 8
+ 1457 862
= 1549 217
imp 1548 1550
imp 406 1551
all 1552
all 1553
+ 1514 96
= 1555 8
+ 55 1514
+ 1557 429
= 1558 217
imp 1556 1559
imp 406 1560
all 1561
all 1562
all 1563
spec 445 365 458
spec 1564 616 1565
spec 1554 54 1566
spec 1546 365 1567
spec 1539 8 1568
mp 372 1569 464
+ 517 720
= 1571 517
imp 372 1572
imp 372 1573
= 1571 401
imp 725 1575
imp 372 1576
all 1577
= 1571 217
imp 725 1579
imp 406 1580
all 1581
all 1582
+ 517 429
= 1584 217
imp 535 1585
imp 406 1586
all 1587
all 1588
all 1589
spec 445 54 458
spec 1590 1 1591
spec 1583 54 1592
spec 1578 54 1593
spec 1574 20 1594
mp 372 1595 464
mp 372 1596 464
mp 1533 1570 1597
mp 1489 1531 1598
= 289 1486
+ 364 1406
= 281 1601
+ 1601 0
= 282 1603
imp 88 1604
imp 1602 1605
= 304 8
= 305 11
imp 187 1608
imp 1607 1609
all 1610
= 327 8
+ 327 20
= 1613 11
imp 187 1614
imp 1612 1615
all 1616
all 1617
spec 194 289 260
spec 1618 0 1619
spec 1611 1486 1620
spec 1606 790 1621
= 281 0
+ 618 367
+ 617 366
= 1625 1401
+ 624 378
= 1627 1406
+ 628 384
= 1629 1492
imp 1628 1630
imp 719 1631
+ 635 395
= 1633 8
+ 639 399
= 1635 726
imp 1634 1636
imp 719 1637
all 1638
+ 647 412
= 1640 8
+ 651 416
= 1642 217
imp 1641 1643
imp 731 1644
all 1645
all 1646
+ 410 825
+ 1648 96
= 1649 8
+ 51 1648
+ 1651 429
= 1652 217
imp 1650 1653
imp 731 1654
all 1655
all 1656
all 1657
spec 751 617 752
spec 1658 366 1659
spec 1647 1 1660
spec 1639 1401 1661
spec 1632 0 1662
mp 719 1663 758
+ 616 365
= 1665 365
+ 623 377
= 1667 377
+ 680 471
= 1669 1446
imp 1668 1670
imp 372 1671
+ 634 394
= 1673 8
+ 688 480
= 1675 401
imp 1674 1676
imp 372 1677
all 1678
+ 646 411
= 1680 8
+ 697 489
= 1682 217
imp 1681 1683
imp 406 1684
all 1685
all 1686
+ 55 825
+ 1688 429
= 1689 217
imp 870 1690
imp 406 1691
all 1692
all 1693
all 1694
spec 445 616 458
spec 1695 365 1696
spec 1687 54 1697
spec 1679 365 1698
spec 1672 8 1699
mp 372 1700 464
+ 720 517
= 1702 517
imp 515 1703
imp 515 1704
= 1702 401
imp 889 1706
imp 515 1707
all 1708
= 1702 217
imp 889 1710
imp 528 1711
all 1712
all 1713
+ 720 536
= 1715 217
imp 900 1716
imp 528 1717
all 1718
all 1719
all 1720
spec 552 1 565
spec 1721 54 1722
spec 1714 54 1723
spec 1709 54 1724
spec 1705 20 1725
mp 515 1726 571
mp 515 1727 571
mp 1666 1701 1728
mp 1626 1664 1729
= 20 1013
+ 1013 0
= 281 1732
imp 589 1733
imp 1731 1734
= 304 11
imp 595 1736
imp 186 1737
all 1738
= 111 8
= 117 11
imp 187 1741
imp 1740 1742
all 1743
all 1744
spec 194 8 260
spec 1745 130 1746
spec 1739 618 1747
spec 1735 367 1748
mp 763 1749 1049
mp 585 1750 1236
subst 1623 1624 1486 1730 1751
mp 1600 1622 1752
mp 918 1753 976
subst 1472 1487 1402 1599 1754
mp 1471 1485 1755
subst 1400 1403 358 1470 1756
spec 197 290 260
subst 1397 1398 358 1757 1758
mp 1372 1396 1759
= 1 789
= 1 979
imp 1375 1762
spec 203 1 982
spec 1763 789 1764
= 1 616
= 1 200
imp 1375 1767
spec 991 1 992
spec 1768 616 1769
= 1 1
= 1 988
imp 1375 1772
spec 1001 1 1002
spec 1773 1 1774
refl 1
law 1776
mp 1771 1775 1777
mp 1766 1770 1778
mp 1761 1765 1779
mp 1371 1760 1780
subst 352 1243 358 1370 1781
subst 352 358 343 1241 1782
mp 349 350 1783
intro 1784
mp 303 347 1785
+ 293 0
= 1787 281
imp 1788 83
all 1789
imp 1790 83
+ 309 0
= 1792 304
imp 1793 83
all 1794
imp 1795 83
+ 304 8
= 315 1797
imp 1798 83
all 1799
imp 1800 83
imp 272 1801
imp 1796 1802
+ 601 0
= 1804 327
imp 1805 83
all 1806
imp 1807 83
+ 603 0
+ 327 8
= 1809 1810
imp 1811 83
all 1812
imp 1813 83
imp 92 1814
imp 1808 1815
all 1816
+ 111 54
+ 1818 207
+ 1819 0
= 1820 96
imp 1821 83
all 1822
imp 1823 83
+ 1819 20
+ 1825 0
= 1826 119
imp 1827 83
all 1828
imp 1829 83
imp 92 1830
imp 1824 1831
all 1832
all 1833
spec 128 342 260
spec 1834 289 1835
spec 1817 130 1836
spec 1803 0 1837
= 28 228
imp 1839 83
all 1840
imp 1841 83
+ 292 0
= 1843 20
imp 1844 83
all 1845
imp 1846 83
+ 308 0
= 1848 96
imp 1849 83
all 1850
imp 1851 83
= 1792 119
imp 1853 83
all 1854
imp 1855 83
imp 105 1856
imp 1852 1857
+ 600 0
= 1859 111
imp 1860 83
all 1861
imp 1862 83
+ 778 0
+ 111 8
= 1864 1865
imp 1866 83
all 1867
imp 1868 83
imp 92 1869
imp 1863 1870
all 1871
+ 1818 0
= 1873 96
imp 1874 83
all 1875
imp 1876 83
+ 1818 20
+ 1878 0
= 1879 119
imp 1880 83
all 1881
imp 1882 83
imp 92 1883
imp 1877 1884
all 1885
all 1886
spec 128 238 260
spec 1887 8 1888
spec 1872 8 1889
spec 1858 130 1890
= 1848 8
imp 1892 83
all 1893
imp 1894 83
imp 788 1895
spec 94 238 260
spec 1896 8 1897
mp 239 1898 260
mp 1847 1891 1899
imp 187 105
spec 94 8 260
spec 1901 130 1902
mp 236 1903 260
mp 1842 1900 1904
mp 1791 1838 1905
mp 266 1906 260
mp 299 1786 1907
mp 288 291 1908
intro 1909
mp 267 280 1910
mp 259 262 1911
= 10 96
imp 1913 83
all 1914
imp 1915 83
imp 1916 83
spec 184 0 260
spec 183 20 1918
+ 293 96
s 1920
+ 1921 0
= 1922 1920
imp 1923 83
all 1924
imp 1925 83
+ 342 20
spec 143 1927 260
+ 281 9
+ 1929 0
= 1930 1920
imp 1931 83
all 1932
imp 1933 83
= 1922 1929
imp 1935 83
all 1936
imp 1937 83
+ 309 111
s 1939
+ 1940 0
+ 304 130
= 1941 1942
imp 1943 83
all 1944
imp 1945 83
+ 1942 0
= 1947 8
imp 1948 83
all 1949
imp 1950 83
= 1941 8
imp 1952 83
all 1953
imp 1954 83
imp 1951 1955
imp 1946 1956
+ 601 207
s 1958
+ 1959 0
= 1960 20
imp 1961 83
all 1962
imp 1963 83
= 1960 8
imp 1965 83
all 1966
imp 1967 83
imp 92 1968
imp 1964 1969
all 1970
+ 289 147
s 1927
spec 109 1973 260
spec 1971 1972 1974
spec 1957 1927 1975
+ 1973 1
= 1977 1972
spec 1936 1 260
+ 1921 1
= 1980 0
= 0 1929
= 1929 0
+ 1486 615
+ 1401 614
= 1985 357
+ 1406 622
= 1987 381
+ 1492 627
= 1989 386
imp 1988 1990
imp 515 1991
+ 1414 633
= 1993 8
+ 1499 638
= 1995 401
imp 1994 1996
imp 515 1997
all 1998
+ 1423 645
= 2000 8
+ 1507 650
= 2002 217
imp 2001 2003
imp 528 2004
all 2005
all 2006
spec 1525 614 1526
spec 2007 54 2008
spec 1999 357 2009
spec 1992 0 2010
mp 515 2011 571
+ 365 361
= 2013 356
+ 377 374
= 2015 380
+ 1446 679
= 2017 473
imp 2016 2018
imp 372 2019
+ 394 391
= 2021 8
+ 1451 687
= 2023 401
imp 2022 2024
imp 372 2025
all 2026
+ 411 408
= 2028 8
+ 1457 696
= 2030 217
imp 2029 2031
imp 406 2032
all 2033
all 2034
spec 1564 361 1565
spec 2035 54 2036
spec 2027 356 2037
spec 2020 8 2038
mp 372 2039 464
+ 517 516
= 2041 519
imp 513 2042
imp 372 2043
= 2041 401
imp 523 2045
imp 372 2046
all 2047
= 2041 217
imp 523 2049
imp 406 2050
all 2051
all 2052
spec 1590 54 1591
spec 2053 54 2054
spec 2048 355 2055
spec 2044 20 2056
mp 372 2057 464
mp 513 2058 581
mp 2014 2040 2059
mp 1986 2012 2060
= 147 615
= 9 0
= 1929 1603
imp 2063 2064
imp 1602 2065
= 130 0
= 1942 11
imp 2067 2068
imp 1607 2069
all 2070
spec 1618 147 1619
spec 2071 1486 2072
spec 2066 615 2073
mp 1600 2074 1752
+ 54 8
= 2076 0
+ 791 790
+ 614 789
= 2079 614
+ 622 795
= 2081 622
+ 799 798
= 2083 627
imp 2082 2084
imp 515 2085
+ 633 804
= 2087 8
+ 808 807
= 2089 401
imp 2088 2090
imp 515 2091
all 2092
+ 645 814
= 2094 8
+ 818 817
= 2096 217
imp 2095 2097
imp 528 2098
all 2099
all 2100
spec 1439 789 1440
spec 2101 54 2102
spec 2093 614 2103
spec 2086 0 2104
mp 515 2105 571
+ 679 847
= 2107 679
imp 678 2108
imp 719 2109
+ 687 854
= 2111 726
imp 686 2112
imp 719 2113
all 2114
+ 696 862
= 2116 217
imp 695 2117
imp 731 2118
all 2119
all 2120
spec 1137 616 1138
spec 2121 1 2122
spec 2115 361 2123
spec 2110 8 2124
mp 719 2125 758
mp 676 2126 760
mp 2080 2106 2127
= 2076 1169
imp 88 2129
imp 1168 2130
spec 1184 0 1185
spec 1183 791 2132
spec 2131 790 2133
mp 917 2134 1009
mp 918 2135 976
subst 2077 2078 615 2128 2136
spec 197 0 260
subst 2063 196 615 2137 2138
mp 2062 2075 2139
subst 1983 1984 358 2061 2140
refl 1972
law 2142
subst 1982 1972 358 2141 2143
= 1973 358
= 1921 1373
= 1980 1376
imp 1375 2147
imp 2146 2148
= 1940 8
+ 1940 1
= 2151 11
imp 1375 2152
imp 2150 2153
all 2154
= 1959 8
+ 1959 20
= 2157 11
imp 187 2158
imp 2156 2159
all 2160
all 2161
spec 194 1973 260
spec 2162 1 2163
spec 2155 358 2164
spec 2149 1242 2165
= 1921 0
+ 54 1927
+ 54 1920
= 2169 0
= 1927 1402
= 1920 0
= 2169 1169
imp 2172 2173
imp 1168 2174
= 1939 0
+ 54 1939
= 2177 11
imp 2176 2178
imp 1173 2179
all 2180
spec 1184 1927 1185
spec 2181 791 2182
spec 2175 1402 2183
mp 917 2184 1009
+ 363 1057
+ 362 1056
= 2187 1401
+ 375 1062
= 2189 1406
+ 383 1065
= 2191 1409
imp 2190 2192
imp 372 2193
+ 392 1071
= 2195 8
+ 398 1074
= 2197 401
imp 2196 2198
imp 372 2199
all 2200
+ 409 1081
= 2202 8
+ 415 1084
= 2204 217
imp 2203 2205
imp 406 2206
all 2207
all 2208
spec 436 1056 459
spec 2209 54 2210
spec 2201 1401 2211
spec 2194 0 2212
mp 372 2213 464
+ 470 1109
= 2215 1446
imp 1108 2216
imp 372 2217
+ 479 1116
= 2219 401
imp 1115 2220
imp 372 2221
all 2222
+ 488 1124
= 2224 217
imp 1123 2225
imp 406 2226
all 2227
all 2228
spec 505 1055 506
spec 2229 54 2230
spec 2223 365 2231
spec 2218 8 2232
mp 372 2233 464
mp 1106 2234 1163
mp 2188 2214 2235
= 1920 590
imp 772 2237
imp 588 2238
= 1939 11
imp 1174 2240
imp 594 2241
all 2242
spec 608 20 609
spec 2243 363 2244
spec 2239 1057 2245
mp 586 2246 1051
mp 1166 2247 1232
subst 2172 2186 1402 2236 2248
mp 2171 2185 2249
subst 2170 1403 358 1470 2250
spec 197 1927 260
subst 2167 2168 358 2251 2252
mp 2145 2166 2253
mp 1371 2254 1780
subst 1981 1243 358 1370 2255
subst 1981 358 1972 2144 2256
mp 1978 1979 2257
intro 2258
mp 1938 1976 2259
+ 281 0
= 2261 293
imp 2262 83
all 2263
imp 2264 83
+ 304 0
= 2266 309
imp 2267 83
all 2268
imp 2269 83
+ 309 8
= 1947 2271
imp 2272 83
all 2273
imp 2274 83
imp 166 2275
imp 2270 2276
+ 327 0
= 2278 601
imp 2279 83
all 2280
imp 2281 83
+ 1613 0
+ 601 8
= 2283 2284
imp 2285 83
all 2286
imp 2287 83
imp 92 2288
imp 2282 2289
all 2290
s 206
+ 207 2292
+ 2293 0
= 2294 96
imp 2295 83
all 2296
imp 2297 83
+ 2293 20
+ 2299 0
= 2300 119
imp 2301 83
all 2302
imp 2303 83
imp 92 2304
imp 2298 2305
all 2306
all 2307
spec 128 289 260
spec 2308 342 2309
spec 2291 147 2310
spec 2277 20 2311
= 229 20
imp 2313 83
all 2314
imp 2315 83
= 28 292
imp 2317 83
all 2318
imp 2319 83
= 97 308
imp 2321 83
all 2322
imp 2323 83
+ 308 8
= 2266 2325
imp 2326 83
all 2327
imp 2328 83
imp 272 2329
imp 2324 2330
= 112 600
imp 2332 83
all 2333
imp 2334 83
+ 600 8
= 118 2336
imp 2337 83
all 2338
imp 2339 83
imp 92 2340
imp 2335 2341
all 2342
+ 207 0
= 2344 96
imp 2345 83
all 2346
imp 2347 83
+ 207 20
+ 2349 0
= 2350 119
imp 2351 83
all 2352
imp 2353 83
imp 92 2354
imp 2348 2355
all 2356
all 2357
spec 128 8 260
spec 2358 238 2359
spec 2343 130 2360
spec 2331 8 2361
= 8 238
spec 1901 238 1902
= 0 292
refl 238
law 2366
subst 2365 238 8 260 2367
mp 2363 2364 2368
mp 2320 2362 2369
= 130 8
imp 589 272
spec 94 130 260
spec 2372 8 2373
refl 8
law 2375
subst 251 8 130 260 2376
mp 2371 2374 2377
mp 2316 2370 2378
mp 2265 2312 2379
mp 1916 2380 260
mp 1934 2260 2381
mp 1926 1928 2382
intro 2383
mp 1917 1919 2384
mp 105 1912 2385
intro 2386
intro 2387
gen 2388
gen 2389
gen 2390
spec 255 20 2391
spec 250 8 2392
spec 244 0 2393
mp 239 2394 260
mp 236 2395 260
intro 2396
mp 116 260 260
mp 236 2397 2398
intro 2399
imp 237 83
imp 235 2401
mp 237 260 260
intro 2403
intro 2404
mp 2402 260 2405
intro 2406
dne 2407
mp 237 2400 2408
intro 2409
mp 235 260 260
intro 2411
intro 2412
mp 2402 260 2413
intro 2414
dne 2415
mp 235 2410 2416
intro 2417
intro 2418
intro 2419
gen 2420
gen 2421
gen 2422
gen 2423
intro 2424
v n7
* 2426 8
+ 2427 207
* 206 8
+ 2429 111
+ 2428 2430
= 2431 0
* 208 0
+ 2433 210
+ 2426 206
* 2435 8
+ 207 111
+ 2436 2437
= 2438 0
+ 70 210
* 96 8
+ 2441 2437
+ 2441 0
= 2442 2443
refl 2440
law 2445
subst 2444 210 8 260 2446
+ 64 2437
= 2438 2448
refl 2434
law 2450
subst 2449 208 20 260 2451
subst 2439 2440 217 2447 2452
* 0 207
* 0 206
+ 96 111
+ 2455 2456
+ 2454 2457
= 0 2438
+ 2454 2455
+ 2460 2456
* 8 206
* 8 2426
+ 2462 2463
+ 2464 0
+ 2463 0
+ 2462 2466
= 2465 2467
* 20 2426
+ 2469 8
+ 2470 0
+ 2469 11
= 2471 2472
all 2473
spec 26 2454 260
spec 2474 2455 2475
spec 2468 2456 2476
+ 2460 210
+ 2464 2437
= 2479 2465
+ 0 207
= 2344 2481
spec 18 111 260
spec 2482 96 2483
refl 2478
law 2485
subst 2480 210 2456 2484 2486
+ 0 2437
= 2438 2488
= 2436 0
+ 207 206
* 2491 0
+ 206 2426
* 2493 8
= 2494 0
+ 214 212
+ 2429 2427
= 2497 0
+ 2454 212
+ 2462 2427
+ 2462 0
= 2500 2501
* 2426 0
* 0 2426
= 2503 2504
spec 66 206 260
spec 2505 0 2506
refl 2499
law 2508
subst 2502 212 2455 2507 2509
+ 0 2427
= 2497 2511
= 212 2455
spec 66 207 260
spec 2513 0 2514
refl 2496
law 2516
subst 2512 214 2454 2515 2517
subst 2498 2499 2460 2510 2518
* 2493 0
+ 212 2503
= 2520 2521
+ 2426 8
* 2523 0
+ 2503 59
= 2524 2525
all 2526
spec 80 207 260
spec 2527 206 2528
spec 2522 0 2529
subst 2495 2496 2460 2519 2530
= 2436 64
+ 2426 0
+ 0 2426
= 2533 2534
spec 18 206 260
spec 2535 207 2536
refl 2433
law 2538
subst 2532 208 2491 2537 2539
subst 2490 2492 2460 2531 2540
subst 2489 2433 2460 2541 2451
subst 2439 2478 2461 2487 2542
subst 2439 2461 2458 2477 2543
subst 2459 2434 2458 2544 2451
+ 2455 111
+ 2454 96
+ 2546 2547
+ 2463 207
+ 2462 111
+ 2549 2550
= 2551 0
+ 2454 2456
+ 2455 2553
+ 2463 2501
= 2555 2467
v n8
* 20 2557
+ 2558 11
+ 2558 0
+ 8 2560
= 2559 2561
all 2562
spec 37 2455 260
spec 2563 2454 2564
spec 2556 2456 2565
+ 111 2547
+ 2455 2567
+ 207 2550
+ 2463 2569
= 2570 2466
= 2569 0
+ 2454 210
+ 2462 2437
= 2574 2501
refl 2573
law 2576
subst 2575 210 2456 2484 2577
+ 207 2501
+ 2462 2344
= 2579 2580
+ 206 11
+ 206 0
+ 8 2583
= 2582 2584
all 2585
spec 37 111 260
spec 2586 2454 2587
spec 2581 96 2588
subst 2572 2573 2553 2578 2589
refl 2568
law 2591
subst 2571 2567 2553 2590 2592
+ 2549 0
+ 2463 2344
= 2594 2595
+ 2558 8
+ 2597 0
= 2598 2559
all 2599
spec 26 2455 260
spec 2600 111 2601
spec 2596 2547 2602
subst 2552 2568 2554 2593 2603
subst 2552 2554 2458 2566 2604
+ 2546 215
+ 2549 2430
= 2607 2594
+ 0 111
= 2430 2609
refl 215
law 2611
subst 2610 214 2454 2515 2612
refl 2606
law 2614
subst 2608 215 2547 2613 2615
+ 0 2430
= 2431 2617
= 2428 2481
refl 213
law 2620
subst 2619 212 2455 2507 2621
refl 216
law 2623
subst 2618 213 2546 2622 2624
subst 2432 2606 2548 2616 2625
subst 2432 2548 2458 2605 2626
subst 2432 2458 2434 2545 2627
subst 2432 2434 217 2453 2628
intro 2629
intro 2630
gen 2631
gen 2632
gen 2633
gen 2634
gen 2635
gen 2636
gen 2637
mp 227 2425 2638
intro 2639
+ 373 8
= 0 2641
= 2641 0
spec 6 0 260
= 2641 16
refl 200
law 2646
subst 2645 199 1 949 2647
subst 2643 5 0 2644 2648
subst 2642 200 0 2649 2647
subst 187 0 200 2650 260
intro 2651
gen 2652
gen 2653
gen 2654
mp 205 2640 2655
intro 2656
spec 18 0 260
spec 17 54 2658
s 2
s 1022
= 2661 147
refl 2660
law 2663
subst 2662 2 0 937 2664
addS 0 1
law 2666
subst 788 2660 147 2665 2667
subst 2365 238 147 2668 2367
subst 2063 238 196 2659 2669
gen 2670
mp 198 2657 2671
intro 2672
= 210 0
+ 8 20
+ 20 96
= 2676 28
refl 2675
law 2678
subst 2677 20 0 260 2679
+ 0 96
= 210 2681
refl 188
law 2683
subst 2682 96 8 260 2684
subst 2674 2675 11 2680 2685
intro 2686
intro 2687
gen 2688
gen 2689
gen 2690
gen 2691
mp 195 2673 2692
intro 2693
imp 158 83
spec 180 0 260
spec 179 8 2696
mp 2695 2697 260
mp 166 260 2698
intro 2699
dne 2700
intro 2701
gen 2702
gen 2703
mp 185 2694 2704
intro 2705
= 0 8
imp 2707 83
spec 169 0 260
spec 168 8 2709
imp 105 83
imp 2711 259
spec 160 8 260
spec 2712 0 2713
mp 154 2714 260
mp 158 2710 2715
spec 1901 0 1902
refl 0
law 2718
subst 2707 0 8 260 2719
mp 88 2717 2720
mp 92 260 2721
intro 2722
mp 2708 2716 2723
intro 2724
gen 2725
gen 2726
mp 181 2706 2727
intro 2728
= 131 20
imp 2730 83
all 2731
imp 2732 83
spec 143 8 260
imp 92 266
imp 2316 2735
= 268 20
imp 2737 83
all 2738
imp 2739 83
imp 92 272
imp 2740 2741
all 2742
spec 109 9 260
spec 2743 0 2744
spec 2736 8 2745
imp 187 83
imp 2747 266
imp 105 2748
spec 169 8 260
spec 2749 0 2750
mp 92 2751 260
mp 162 2752 260
mp 166 2746 2753
mp 158 2754 260
mp 2733 2734 2755
intro 2756
dne 2757
intro 2758
intro 2759
gen 2760
gen 2761
mp 174 2729 2762
intro 2763
spec 152 0 260
mp 146 2765 260
= 268 96
imp 2767 83
all 2768
imp 2769 83
spec 2768 0 260
+ 245 8
= 2772 0
= 0 117
refl 119
law 2775
subst 2774 119 20 260 2776
refl 20
law 2778
subst 242 20 119 2777 2779
= 2772 112
subst 251 8 147 260 2376
+ 54 2681
+ 96 147
+ 111 9
= 0 2785
= 2785 0
+ 96 196
+ 111 2076
= 2789 0
+ 54 97
+ 54 1865
= 2792 196
= 112 2609
spec 18 96 260
spec 2794 0 2795
refl 2791
law 2797
subst 2793 97 2681 2796 2798
+ 111 196
+ 54 112
= 2800 2801
+ 207 11
+ 8 2344
= 2803 2804
all 2805
spec 37 96 260
spec 2806 54 2807
spec 2802 0 2808
subst 2790 2791 2783 2799 2809
= 2785 112
refl 2784
law 2812
subst 2811 147 196 2670 2813
subst 2787 2788 2783 2810 2814
subst 2786 2784 2783 2815 2813
+ 534 0
+ 1175 8
= 2818 0
+ 1175 0
= 2820 2801
+ 2076 0
+ 54 11
= 2822 2823
all 2824
spec 26 54 260
spec 2825 96 2826
spec 2821 0 2827
subst 2819 2791 2783 2799 2828
= 2772 16
spec 2794 54 2795
= 0 1818
= 1818 0
+ 96 1
s 2834
+ 111 1
s 2836
= 2837 147
add0 96
law 2839
refl 2835
law 2841
subst 2838 2834 96 2840 2842
addS 96 1
law 2844
subst 2833 2835 228 2843 2845
refl 600
law 2847
subst 2832 600 228 2846 2848
subst 595 600 534 2831 2849
refl 229
law 2851
subst 2830 228 534 2850 2852
subst 2773 2817 2783 2829 2853
subst 2773 2783 2784 2816 2854
subst 2781 147 8 2782 2855
subst 2773 119 20 2780 2856
mp 2313 2771 2857
intro 2858
mp 2770 260 2859
intro 2860
gen 2861
mp 150 2766 2862
intro 2863
dne 2864
mp 2316 260 2865
intro 2866
= 96 97
subst 2707 0 1 260 2719
= 0 2834
refl 1203
law 2871
subst 2870 1203 20 1205 2872
subst 2868 1 0 2869 2873
subst 772 28 8 260 2874
mp 40 260 2875
intro 2876
dne 2877
mp 2316 260 2878
intro 2879
mp 146 2867 2880
intro 2881
dne 2882
mp 2316 260 2883
intro 2884
gen 2885
mp 91 260 2886
intro 2887
dne 2888
intro 2889
intro 2890
gen 2891
gen 2892
mp 170 2764 2893
intro 2894
= 11 130
imp 2896 83
all 2897
imp 2898 83
imp 182 2899
all 2900
imp 160 2901
all 2902
imp 86 83
= 11 1
imp 2905 83
all 2906
imp 2907 83
imp 2904 2908
all 2909
ind 160
spec 86 0 260
mp 86 260 2912
intro 2913
dne 2914
intro 2915
gen 2916
mp 2910 2911 2917
= 11 245
imp 2919 83
all 2920
imp 2921 83
spec 137 0 260
spec 136 20 2923
= 112 8
imp 2925 83
all 2926
imp 2927 83
imp 2928 83
imp 2929 277
spec 2930 0 260
= 268 9
imp 2932 83
all 2933
imp 2934 83
imp 2928 2935
spec 137 20 260
spec 2936 0 2937
mp 105 2938 260
subst 272 147 8 2782 2939
mp 2316 260 2940
intro 2941
mp 2711 2931 2942
mp 259 2924 2943
subst 2922 147 8 2782 2944
mp 1842 260 2945
intro 2946
gen 2947
mp 150 2766 2948
intro 2949
dne 2950
mp 2899 260 2951
intro 2952
= 11 228
imp 2954 83
all 2955
imp 2956 83
spec 86 9 260
subst 2957 1 0 2869 2958
mp 2899 260 2959
intro 2960
mp 146 2953 2961
intro 2962
dne 2963
intro 2964
gen 2965
intro 2966
gen 2967
mp 2903 2918 2968
mp 161 2895 2969
intro 2970
= 147 1
imp 2972 83
= 9 147
imp 2974 83
all 2975
imp 2976 83
imp 2973 2977
imp 152 2978
all 2979
imp 1771 83
= 1 147
imp 2982 83
all 2983
imp 2984 83
imp 2981 2985
ind 152
mp 1771 260 1777
intro 2988
dne 2989
intro 2990
mp 2986 2987 2991
= 147 147
spec 2975 0 260
refl 147
law 2995
mp 2993 2994 2996
intro 2997
intro 2998
intro 2999
gen 3000
mp 2980 2992 3001
mp 153 2971 3002
intro 3003
nz 0
law 3005
+ 8 147
= 3007 1022
+ 0 9
= 3009 2
= 9 1
imp 3010 3011
+ 0 130
= 3013 16
imp 3014 2371
all 3015
spec 49 147 260
spec 3016 1 3017
spec 3012 8 3018
+ 20 9
= 3020 0
+ 130 8
= 3022 0
= 0 1203
refl 1022
law 3025
subst 3024 1022 8 1024 3026
subst 3023 8 1022 3027 260
+ 54 16
= 0 3022
+ 1053 8
= 3031 0
+ 54 21
= 3033 196
= 28 45
spec 18 8 260
spec 3035 0 3036
refl 2823
law 3038
subst 3034 11 16 3037 3039
+ 1053 0
+ 54 28
= 3041 3042
spec 2825 8 2826
spec 3043 0 3044
subst 3032 2823 3029 3040 3045
= 3022 16
spec 3035 54 3036
= 0 308
= 308 0
s 1203
= 3051 147
refl 2661
law 3053
subst 3052 1022 8 1024 3054
addS 8 1
law 3056
subst 3050 2661 9 3055 3057
refl 292
law 3059
subst 3049 292 9 3058 3060
subst 2067 292 2076 3048 3061
refl 10
law 3063
subst 3047 9 2076 3062 3064
subst 3023 2822 3029 3046 3065
subst 3030 10 3029 3066 3064
+ 8 196
+ 20 2076
= 3069 0
+ 20 196
= 3071 3042
+ 96 11
+ 8 97
= 3073 3074
all 3075
spec 37 8 260
spec 3076 54 3077
spec 3072 0 3078
subst 3070 2823 3029 3040 3079
= 3020 28
refl 3007
law 3082
subst 3081 147 196 2670 3083
subst 3021 3068 3029 3080 3084
subst 3021 3029 10 3067 3085
subst 3021 10 1022 3028 3086
mp 3008 3019 3087
mp 2972 3006 3088
mp 83 260 3089
intro 3090
gen 3091
mp 141 260 3092
intro 3093
dne 3094
intro 3095
gen 3096
mp 144 3004 3097
intro 3098
= 229 130
imp 3100 83
all 3101
imp 3102 83
spec 3101 0 260
+ 228 8
= 3105 147
= 0 119
refl 28
law 3108
subst 3107 28 8 260 3109
subst 251 8 28 3110 2376
= 3105 0
+ 54 45
s 28
s 119
= 0 3115
= 3115 0
+ 45 54
+ 8 96
+ 3119 54
= 3120 0
+ 0 1053
= 3068 2823
spec 37 0 260
spec 36 54 3124
spec 3123 20 3125
+ 0 308
+ 8 600
= 3128 11
= 97 2681
spec 18 20 260
spec 3130 54 3131
refl 3127
law 3133
subst 3129 308 1053 3132 3134
+ 3119 0
= 3136 3074
spec 26 0 260
spec 25 20 3138
spec 3137 54 3139
subst 3121 3127 3122 3135 3140
subst 3121 3122 3113 3126 3141
s 45
= 0 3120
+ 45 1
s 3145
+ 3119 1
s 3147
= 3148 147
add0 45
law 3150
refl 3146
law 3152
subst 3149 3145 45 3151 3153
addS 45 1
law 3155
subst 3121 3146 3143 3154 3156
refl 3118
law 3158
subst 3144 3118 3143 3157 3159
= 3115 147
spec 3130 0 3131
refl 3114
law 3163
subst 3161 28 45 3162 3164
subst 3117 3143 3118 3160 3165
subst 3117 3118 3113 3142 3166
subst 3116 3114 3113 3167 3164
+ 534 8
= 3169 0
+ 54 119
= 3171 196
refl 3042
law 3173
subst 3172 28 45 3162 3174
= 2817 2791
spec 2825 20 2826
spec 3176 0 3177
subst 3170 3042 3113 3175 3178
= 3105 16
= 0 600
= 600 0
= 2835 147
refl 3051
law 3184
subst 3183 1203 20 1205 3185
addS 20 1
law 3187
subst 3182 3051 130 3186 3188
refl 308
law 3190
subst 3181 308 130 3189 3191
subst 589 308 1053 3132 3192
refl 131
law 3194
subst 3180 130 1053 3193 3195
subst 3112 3041 3113 3179 3196
subst 3112 3113 3114 3168 3197
subst 3106 28 8 3111 3198
mp 132 3104 3199
intro 3200
mp 3103 260 3201
intro 3202
gen 3203
mp 91 260 3204
intro 3205
dne 3206
intro 3207
gen 3208
gen 3209
mp 138 3099 3210
intro 3211
+ 207 96
+ 3213 0
= 3214 117
imp 3215 83
all 3216
imp 3217 83
+ 206 111
+ 3219 0
= 3220 3213
imp 3221 83
all 3222
imp 3223 83
+ 3213 11
= 3225 117
spec 3222 11 260
+ 3219 21
= 3228 2681
+ 207 8
= 0 207
+ 206 20
= 0 3232
refl 3230
law 3234
subst 3233 3230 111 260 3235
refl 111
law 3237
subst 3231 111 3230 3236 3238
+ 3232 0
= 3228 3240
= 0 1865
refl 97
law 3243
subst 3242 97 20 260 3244
subst 242 20 97 3245 2779
= 3228 0
+ 96 207
+ 8 3248
+ 0 3249
+ 3230 97
+ 3232 1865
= 0 3252
= 3252 0
+ 8 207
+ 3255 2681
+ 20 206
+ 8 111
+ 3257 3258
= 3259 0
+ 0 3248
+ 8 3261
spec 3076 0 3077
spec 35 3248 3263
+ 207 2681
+ 8 3265
+ 206 3258
+ 20 3267
= 3268 28
= 3267 0
+ 0 3213
+ 8 3219
= 3272 11
+ 0 206
= 2583 3274
spec 18 207 260
spec 3275 96 3276
refl 3271
law 3278
subst 3273 3213 3248 3277 3279
+ 2426 11
+ 8 2533
= 3281 3282
all 3283
spec 37 207 260
spec 3284 0 3285
spec 2585 96 3286
subst 3270 3271 3261 3280 3287
refl 3266
law 3289
subst 3269 3265 3261 3288 3290
+ 3257 0
+ 20 2583
= 3292 3293
+ 119 0
= 3295 3073
all 3296
spec 26 8 260
spec 3297 207 3298
spec 3294 2681 3299
subst 3260 3266 3262 3291 3300
subst 3260 3262 3250 3264 3301
+ 3255 97
+ 3257 1865
= 3304 3292
refl 3303
law 3306
subst 3305 97 2681 2796 3307
+ 0 1865
= 3252 3309
spec 3275 8 3276
refl 3251
law 3312
subst 3310 3230 3255 3311 3313
subst 3254 3303 3256 3308 3314
subst 3254 3256 3250 3302 3315
subst 3253 3251 3250 3316 3313
+ 3248 16
+ 111 206
+ 3319 2675
= 3320 0
+ 0 3255
+ 96 3322
+ 8 3257
+ 111 3324
= 3325 0
+ 96 3255
+ 0 3327
+ 111 3257
+ 8 3329
= 3330 11
+ 111 28
+ 20 112
= 3332 3333
spec 2806 8 2807
spec 3334 207 3335
refl 3328
law 3337
subst 3331 3327 3249 3336 3338
+ 111 11
+ 8 112
= 3340 3341
spec 2806 0 2807
spec 3342 3255 3343
subst 3326 3328 3250 3339 3344
+ 207 16
+ 96 3346
+ 206 2675
+ 111 3348
= 3349 112
= 3348 0
+ 0 3230
+ 8 3232
= 3353 11
refl 3352
law 3355
subst 3354 3230 3255 3311 3356
spec 2585 8 3286
subst 3351 3352 3322 3357 3358
refl 3347
law 3360
subst 3350 3346 3322 3359 3361
+ 3319 0
+ 111 2583
= 3363 3364
+ 3230 0
= 3366 2803
all 3367
spec 26 96 260
spec 3368 207 3369
spec 3365 16 3370
subst 3321 3347 3323 3362 3371
subst 3321 3323 3250 3345 3372
+ 3248 11
+ 3319 21
= 3375 3363
refl 3374
law 3377
subst 3376 11 16 3037 3378
+ 0 21
= 3228 3380
refl 3225
law 3382
subst 3381 3213 3248 3277 3383
subst 3247 3374 3318 3379 3384
subst 3247 3318 3250 3373 3385
subst 3247 3250 3251 3317 3386
subst 3241 97 20 3246 3387
subst 3229 3230 111 3239 3388
mp 3226 3227 3389
intro 3390
mp 3224 260 3391
intro 3392
gen 3393
mp 100 260 3394
intro 3395
dne 3396
mp 3218 260 3397
intro 3398
gen 3399
mp 115 260 3400
intro 3401
dne 3402
intro 3403
intro 3404
gen 3405
gen 3406
gen 3407
gen 3408
mp 129 3212 3409
intro 3410
= 112 20
imp 3412 83
all 3413
imp 3414 83
= 3340 20
spec 2346 11 260
+ 207 21
= 3418 0
= 3418 16
= 0 2349
refl 1865
law 3422
subst 3421 1865 96 260 3423
refl 96
law 3425
subst 247 96 1865 3424 3426
+ 0 3258
+ 1865 0
+ 2349 8
= 0 3430
= 3430 0
+ 3258 0
+ 20 207
+ 3434 8
= 3435 0
+ 8 2609
spec 35 111 3263
+ 20 3230
= 3439 28
spec 2482 0 2483
refl 3341
law 3442
subst 3440 112 2609 3441 3443
+ 3434 0
+ 20 2344
= 3445 3446
spec 3297 111 3298
spec 3447 0 3448
subst 3436 3341 3437 3444 3449
subst 3436 3437 3428 3438 3450
= 3430 16
spec 2482 8 2483
refl 3429
law 3454
subst 3452 1865 3258 3453 3455
subst 3432 3433 3428 3451 3456
subst 3431 3429 3428 3457 3455
+ 111 16
+ 207 2675
= 3460 0
+ 8 2349
= 3462 11
refl 3309
law 3464
subst 3463 1865 3258 3453 3465
spec 2586 0 2587
spec 2805 8 3467
subst 3461 3309 3428 3466 3468
= 3418 2344
refl 3340
law 3471
subst 3470 11 16 3037 3472
subst 3419 3459 3428 3469 3473
subst 3419 3428 3429 3458 3474
subst 3420 1865 96 3427 3475
subst 3419 97 20 3246 3476
mp 3416 3417 3477
intro 3478
mp 2348 260 3479
intro 3480
gen 3481
mp 100 260 3482
intro 3483
dne 3484
mp 3415 260 3485
intro 3486
gen 3487
mp 100 260 3488
intro 3489
dne 3490
intro 3491
intro 3492
gen 3493
gen 3494
gen 3495
mp 110 3411 3496
intro 3497
= 1022 0
spec 90 1 260
= 1203 0
subst 3501 8 0 260 1024
mp 3499 3500 3502
intro 3503
intro 3504
gen 3505
gen 3506
mp 95 3498 3507
intro 3508
spec 84 0 260
mp 6 3510 2644
intro 3511
gen 3512
mp 87 3509 3513
intro 3514
* 188 8
= 3516 0
* 0 21
* 8 188
= 3519 0
* 0 20
+ 3521 64
* 8 96
* 8 20
+ 3523 3524
= 3525 0
+ 70 64
+ 2441 3524
= 3528 2443
spec 66 0 260
spec 65 8 3530
refl 3527
law 3532
subst 3529 64 59 3531 3533
+ 0 3524
= 3525 3535
spec 65 20 3530
refl 3522
law 3538
subst 3536 3521 70 3537 3539
subst 3526 3527 77 3534 3540
* 8 97
+ 3523 59
= 3542 3543
spec 74 0 260
spec 73 20 3545
spec 3544 8 3546
subst 3520 3522 77 3541 3547
* 188 0
* 0 188
= 3549 3550
spec 66 21 260
spec 3551 0 3552
subst 3517 3518 77 3548 3553
gen 3554
gen 3555
gen 3556
mp 81 3515 3557
intro 3558
* 20 3007
* 20 147
+ 69 3561
= 3560 3562
imp 72 3563
all 3564
* 8 2
* 8 1
+ 59 3567
= 3566 3568
ind 72
* 20 1022
= 3571 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3575 3576
* 20 1
= 0 3578
mul0 8
law 3580
refl 3567
law 3582
subst 3579 3567 1 3581 3583
refl 3574
law 3585
subst 3577 1 3567 3584 3586
= 0 3575
add0 59
law 3589
subst 3588 3574 59 3590 3586
subst 3573 3574 3568 3587 3591
= 3571 70
refl 3566
law 3594
subst 3593 2 0 937 3595
subst 3572 59 3568 3592 3596
mp 3569 3570 3597
* 96 3020
= 3599 0
* 20 12
s 21
* 96 3602
= 3603 0
+ 68 20
* 96 21
+ 3606 96
= 3607 0
+ 71 20
* 96 20
+ 3610 2441
+ 3611 96
= 3612 0
+ 70 20
+ 69 3614
+ 2441 96
+ 3610 3616
+ 3610 0
= 3617 3618
* 96 9
= 0 3620
mulS 20 0
law 3622
refl 3561
law 3624
subst 3621 3561 3614 3623 3625
refl 3615
law 3627
subst 3619 3614 3561 3626 3628
+ 3611 0
+ 3610 2443
= 3630 3631
* 111 96
+ 3633 8
+ 3634 0
+ 3633 11
= 3635 3636
all 3637
spec 26 69 260
spec 3638 70 3639
spec 3632 20 3640
subst 3613 3615 3562 3629 3641
= 3607 2681
refl 3605
law 3644
subst 3643 68 71 260 3645
subst 3608 3609 3562 3642 3646
mulS 20 11
law 3648
subst 3604 3605 3562 3647 3649
* 96 0
= 3599 3651
addS 8 0
law 3653
refl 3560
law 3655
subst 3652 3007 12 3654 3656
subst 3600 3601 3562 3650 3657
intro 3658
gen 3659
mp 3565 3598 3660
gen 3661
gen 3662
mp 75 3559 3663
intro 3664
* 8 147
* 147 8
= 3666 3667
imp 65 3668
all 3669
* 0 1
= 3671 51
ind 65
= 3567 0
= 0 364
refl 51
law 3676
subst 3675 51 1 1043 3677
mul0 0
law 3679
subst 3674 1 51 3678 3680
mp 3672 3673 3681
* 20 9
= 3683 0
+ 59 8
+ 69 20
= 3686 0
+ 64 8
* 9 20
= 0 3689
spec 62 0 260
spec 61 8 3691
refl 3667
law 3693
subst 3690 3667 3688 3692 3694
= 3686 45
refl 3685
law 3697
subst 3696 59 64 260 3698
subst 3687 3688 3667 3695 3699
mulS 8 0
law 3701
subst 3684 3685 3667 3700 3702
intro 3703
gen 3704
mp 3670 3682 3705
gen 3706
mp 67 3665 3707
intro 3708
* 9 147
+ 3666 147
= 3710 3711
imp 61 3712
all 3713
* 147 1
+ 3671 1
= 3715 3716
ind 61
* 9 1
= 3719 0
+ 3567 1
= 0 3721
add0 3671
law 3723
refl 3716
law 3725
subst 3722 3716 3671 3724 3726
= 0 3567
refl 3671
law 3729
subst 3728 3671 1 3680 3730
subst 1375 3671 3716 3727 3731
mul0 147
law 3733
subst 3720 1 3716 3732 3734
mp 3717 3718 3735
* 130 9
= 3737 0
+ 58 9
* 130 8
+ 3740 130
= 3741 0
+ 60 9
+ 69 8
+ 3744 130
= 3745 0
+ 60 8
s 3747
+ 3744 20
s 3749
= 3750 0
+ 3685 0
s 3752
+ 3686 8
s 3754
= 3755 0
+ 3685 147
+ 3686 9
= 3758 3009
= 0 3683
refl 3666
law 3761
subst 3760 3666 3685 3702 3762
refl 3757
law 3764
subst 3759 3685 3666 3763 3765
= 0 3758
addS 3685 0
law 3768
subst 3767 3757 3753 3769 3765
subst 3756 3757 3711 3766 3770
= 3750 147
+ 3744 0
+ 3576 8
= 3773 3774
+ 3610 8
+ 3776 0
+ 3618 8
= 3777 3778
all 3779
spec 32 59 260
spec 3780 0 3781
spec 3775 8 3782
refl 3748
law 3784
subst 3772 3747 3752 3783 3785
subst 3751 3753 3711 3771 3786
addS 60 8
law 3788
subst 3746 3748 3711 3787 3789
= 3741 3013
refl 3739
law 3792
subst 3791 58 60 260 3793
subst 3742 3743 3711 3790 3794
mulS 9 0
law 3796
subst 3738 3739 3711 3795 3797
intro 3798
gen 3799
mp 3714 3736 3800
gen 3801
mp 63 3709 3802
intro 3803
* 54 147
= 3805 147
imp 56 3806
all 3807
* 54 1
= 3809 1
ind 56
mul0 54
law 3812
mp 3810 3811 3813
* 54 9
= 3815 0
+ 353 54
= 3817 0
s 1144
+ 353 1
s 3820
= 3821 0
s 55
s 353
= 3824 147
refl 3823
law 3826
subst 3825 55 0 260 3827
= 3821 147
add0 55
law 3830
refl 3819
law 3832
subst 3829 1144 55 3831 3833
subst 3822 3823 147 3828 3834
addS 55 1
law 3836
subst 3818 3819 147 3835 3837
mulS 54 0
law 3839
subst 3816 517 147 3838 3840
intro 3841
gen 3842
mp 3808 3814 3843
mp 57 3804 3844
intro 3845
* 1 147
= 3847 1
imp 52 3848
all 3849
* 1 1
= 3851 1
ind 52
mul0 1
law 3854
mp 3852 3853 3855
* 1 9
= 3857 0
+ 364 1
= 3859 0
add0 51
law 3861
subst 3860 51 1 260 3862
mulS 1 0
law 3864
subst 3858 720 1 3863 3865
intro 3866
gen 3867
mp 3850 3856 3868
mp 53 3846 3869
intro 3870
= 97 28
= 96 20
imp 3872 3873
= 112 11
imp 3875 1740
all 3876
spec 43 20 260
spec 3877 8 3878
spec 3874 0 3879
= 119 0
= 3119 0
spec 17 8 2658
subst 3882 16 11 3883 260
subst 3881 45 11 3884 3162
mp 39 3880 3885
intro 3886
gen 3887
gen 3888
gen 3889
mp 50 3871 3890
intro 3891
+ 20 147
= 3893 3007
imp 3894 40
imp 41 3895
all 3896
= 1022 2
imp 3898 88
ind 41
subst 3501 2 0 937 260
subst 187 1022 0 3901 3027
intro 3902
mp 3899 3900 3903
= 3114 12
inj 28 11
law 3906
+ 96 9
= 3908 0
subst 3909 3007 12 3654 260
= 0 3908
addS 20 0
law 3912
refl 3893
law 3914
subst 3911 3893 3114 3913 3915
subst 3117 3893 12 3910 3916
mp 3905 3907 3917
mp 39 260 3918
intro 3919
intro 3920
gen 3921
mp 3897 3904 3922
gen 3923
gen 3924
mp 44 3892 3925
intro 3926
+ 96 21
= 3928 0
+ 188 8
= 3930 0
+ 2675 0
+ 2676 0
+ 20 97
= 3933 3934
spec 3297 20 3298
spec 3935 0 3936
= 3930 16
spec 3130 8 3131
refl 22
law 3940
subst 3938 21 2675 3939 3941
subst 3931 3932 34 3937 3942
= 0 3930
+ 188 0
+ 96 28
= 3945 3946
= 3429 3340
all 3948
spec 26 20 260
spec 3949 8 3950
spec 3947 0 3951
subst 3944 22 23 3952 3941
subst 3929 22 34 3943 3953
gen 3954
gen 3955
gen 3956
mp 38 3927 3957
intro 3958
+ 20 16
+ 119 20
= 0 3961
spec 3949 0 3950
spec 3296 8 3963
refl 29
law 3965
subst 3962 29 3960 3964 3966
= 3928 97
refl 23
law 3969
subst 3968 11 16 3037 3970
subst 3929 3960 29 3967 3971
subst 3931 23 29 3972 3952
gen 3973
gen 3974
gen 3975
mp 33 3959 3976
intro 3977
+ 21 147
+ 20 3007
= 3979 3980
imp 24 3981
all 3982
+ 11 1
+ 8 2
= 3984 3985
ind 24
+ 21 1
= 3988 0
= 21 28
= 0 1022
refl 2
law 3992
subst 3991 2 0 937 3993
refl 11
law 3995
subst 3990 0 2 3994 3996
add0 11
law 3998
subst 3989 11 3985 3997 3999
mp 3986 3987 4000
+ 188 9
= 4002 0
s 22
s 3930
= 4005 0
s 23
s 3928
= 4008 0
+ 20 12
+ 96 3602
= 4011 97
= 0 3020
subst 4013 3007 12 3654 3083
refl 4010
law 4015
subst 4012 12 3007 4014 4016
= 0 4011
addS 20 11
law 4019
subst 4018 4010 4007 4020 4016
subst 4009 4010 3980 4017 4021
= 4005 147
refl 4004
law 4024
subst 4023 22 23 260 4025
subst 4006 4007 3980 4022 4026
addS 21 0
law 4028
subst 4003 4004 3980 4027 4029
intro 4030
gen 4031
mp 3983 4001 4032
gen 4033
gen 4034
mp 27 3978 4035
intro 4036
+ 147 8
= 3007 4038
imp 17 4039
all 4040
= 2 5
ind 17
= 0 1016
refl 5
law 4045
subst 4044 5 0 2644 4046
subst 3499 0 5 4047 937
mp 4042 4043 4048
= 3602 0
s 16
+ 9 20
= 0 4052
spec 14 0 260
spec 13 8 4054
refl 4038
law 4056
subst 4053 4038 4051 4055 4057
= 3602 147
refl 12
law 4060
subst 4059 11 16 260 4061
subst 4050 4051 4038 4058 4062
subst 3021 12 4038 4063 3654
intro 4064
gen 4065
mp 4041 4049 4066
gen 4067
mp 19 4037 4068
intro 4069
+ 9 147
s 3007
= 4071 4072
imp 13 4073
all 4074
+ 147 1
= 4076 2660
ind 13
+ 9 1
= 4079 0
subst 2974 0 2 3994 2996
add0 147
law 4082
subst 4080 147 2660 4081 4083
mp 4077 4078 4084
+ 130 9
= 4086 0
s 10
s 3022
= 4089 0
s 12
s 3602
= 4092 147
refl 4091
law 4094
subst 4093 12 3007 4014 4095
= 4089 147
refl 4088
law 4098
subst 4097 10 12 260 4099
subst 4090 4091 4072 4096 4100
addS 9 0
law 4102
subst 4087 4088 4072 4101 4103
intro 4104
gen 4105
mp 4075 4085 4106
gen 4107
mp 15 4070 4108
intro 4109
+ 1 147
= 4111 147
imp 6 4112
all 4113
ind 6
mp 719 4115 943
+ 1 9
= 4117 0
s 5
s 1016
= 4120 147
refl 4119
law 4122
subst 4121 5 0 260 4123
addS 1 0
law 4125
subst 4118 4119 147 4124 4126
intro 4127
gen 4128
mp 4114 4116 4129
mp 7 4110 4130
intro 4131
gen 937
mp 4 4132 4133"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (((n3 + (Nat.succ 0)) = n2) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n4 : Nat, ((n0 + n4) = n1)) → (((n3 + (Nat.succ 0)) = n2) → (n3 = n1)))))))) :=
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
