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
v n3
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
imp 24 13
imp 3 25
all 26
all 27
all 28"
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
= 131 96
imp 220 83
all 221
imp 222 83
= 0 8
imp 223 224
= 0 9
imp 101 226
hyp
intro 228
= 9 20
= 147 96
= 10 111
imp 232 83
all 233
imp 234 83
imp 231 235
= 147 8
imp 237 174
all 238
imp 105 83
= 10 96
imp 241 83
all 242
imp 243 83
imp 240 244
spec 176 8 228
spec 245 0 246
s 21
+ 248 0
= 249 21
imp 250 83
all 251
imp 252 83
spec 143 11 228
+ 9 20
+ 255 0
= 256 21
imp 257 83
all 258
imp 259 83
= 249 255
imp 261 83
all 262
imp 263 83
s 180
+ 265 0
+ 130 96
= 266 267
imp 268 83
all 269
imp 270 83
+ 267 0
= 272 8
imp 273 83
all 274
imp 275 83
= 266 8
imp 277 83
all 278
imp 279 83
imp 276 280
imp 271 281
s 202
+ 283 0
= 284 20
imp 285 83
all 286
imp 287 83
= 284 8
imp 289 83
all 290
imp 291 83
imp 92 292
imp 288 293
all 294
+ 147 8
spec 109 12 228
spec 295 296 297
spec 282 11 298
+ 12 1
= 300 296
spec 262 1 228
+ 248 1
= 303 0
* 54 8
+ 305 54
+ 55 306
= 0 255
= 255 0
* 1 8
+ 310 54
+ 55 311
+ 305 1
+ 51 313
+ 312 314
+ 311 313
= 316 306
+ 54 1
= 318 54
+ 191 54
* 54 20
+ 321 1
+ 320 322
+ 321 54
= 323 324
+ 55 320
+ 51 322
+ 326 327
+ 55 324
= 328 329
imp 325 330
imp 319 331
* 1 96
+ 333 54
* 54 96
+ 335 1
+ 334 336
= 337 8
+ 55 334
+ 51 336
+ 339 340
+ 55 8
= 341 342
imp 338 343
imp 319 344
all 345
= 318 20
* 1 111
+ 348 54
* 54 111
+ 350 1
+ 349 351
= 352 8
+ 55 349
+ 51 351
+ 354 355
= 356 209
imp 353 357
imp 347 358
all 359
all 360
* 1 199
+ 362 54
+ 363 96
= 364 8
+ 55 363
+ 51 96
+ 366 367
= 368 209
imp 365 369
imp 347 370
all 371
all 372
all 373
+ 55 111
+ 375 367
= 376 209
imp 203 377
imp 347 378
all 379
all 380
all 381
all 382
+ 54 199
= 384 20
+ 375 207
= 386 209
imp 203 387
imp 385 388
all 389
all 390
all 391
all 392
all 393
spec 218 54 228
spec 394 1 395
spec 383 311 396
spec 374 313 397
spec 361 54 398
spec 346 306 399
spec 332 0 400
spec 3 54 228
mp 319 401 402
+ 1 54
= 404 54
+ 51 54
+ 55 1
+ 406 407
+ 55 54
= 408 409
imp 319 410
imp 405 411
= 318 8
= 408 342
imp 413 414
imp 405 415
all 416
= 404 20
= 408 209
imp 413 419
imp 418 420
all 421
all 422
+ 54 96
= 424 8
+ 55 96
+ 406 426
= 427 209
imp 425 428
imp 418 429
all 430
all 431
all 432
+ 51 111
+ 434 426
= 435 209
imp 203 436
imp 418 437
all 438
all 439
all 440
all 441
+ 1 199
= 443 20
+ 434 207
= 445 209
imp 203 446
imp 444 447
all 448
all 449
all 450
all 451
all 452
spec 218 1 228
spec 453 54 454
spec 442 54 455
spec 433 1 456
spec 423 54 457
spec 417 54 458
spec 412 8 459
spec 6 54 228
mp 405 460 461
mp 319 462 402
mp 317 403 463
= 8 314
= 147 312
+ 305 320
= 9 467
+ 467 0
= 255 469
imp 179 470
imp 468 471
= 130 8
= 96 0
= 267 11
imp 474 475
imp 473 476
all 477
s 96
= 479 8
+ 479 20
= 481 11
imp 179 482
imp 480 483
all 484
all 485
spec 186 147 228
spec 486 8 487
spec 478 312 488
spec 472 314 489
= 9 0
+ 54 8
= 492 0
+ 51 311
+ 310 1
+ 55 495
+ 494 496
+ 311 495
= 498 311
+ 191 1
+ 320 500
= 501 320
+ 51 320
+ 55 500
+ 503 504
= 505 326
imp 502 506
imp 405 507
+ 333 1
+ 334 509
= 510 8
+ 51 334
+ 55 509
+ 512 513
= 514 342
imp 511 515
imp 405 516
all 517
+ 348 1
+ 349 519
= 520 8
+ 51 349
+ 55 519
+ 522 523
= 524 209
imp 521 525
imp 418 526
all 527
all 528
+ 51 363
+ 530 426
= 531 209
imp 365 532
imp 418 533
all 534
all 535
all 536
spec 442 311 455
spec 537 495 538
spec 529 54 539
spec 518 311 540
spec 508 0 541
mp 405 542 461
+ 1 1
= 544 1
+ 51 1
+ 406 546
= 547 406
imp 319 548
imp 545 549
+ 51 8
= 547 551
imp 413 552
imp 545 553
all 554
= 544 20
= 547 209
imp 413 557
imp 556 558
all 559
all 560
+ 406 367
= 562 209
imp 425 563
imp 556 564
all 565
all 566
all 567
+ 434 367
= 569 209
imp 203 570
imp 556 571
all 572
all 573
all 574
all 575
spec 453 1 454
spec 576 54 577
spec 568 1 578
spec 561 1 579
spec 555 54 580
spec 550 8 581
spec 3 1 228
mp 545 582 583
mp 319 584 402
mp 499 543 585
= 0 496
= 54 494
+ 310 320
= 54 589
+ 589 0
= 492 591
imp 88 592
imp 590 593
= 54 8
+ 54 20
= 596 11
imp 179 597
imp 595 598
all 599
all 600
spec 186 54 228
spec 601 0 602
spec 600 494 603
spec 594 496 604
= 54 311
= 54 0
+ 310 0
= 54 608
imp 607 609
spec 196 0 228
spec 195 54 611
spec 610 311 612
= 54 54
= 54 192
imp 607 615
+ 333 0
= 8 617
imp 88 618
all 619
spec 196 8 228
spec 620 54 621
spec 616 54 622
refl 54
law 624
mp 614 623 625
mp 606 613 626
mp 588 605 627
+ 305 500
= 0 629
= 629 0
add0 0
law 632
+ 0 495
+ 8 500
= 635 11
= 500 0
add0 1
law 638
= 500 2
spec 52 8 228
refl 495
law 642
subst 640 310 1 641 643
subst 637 544 1 639 644
refl 634
law 646
subst 636 495 1 645 647
+ 0 500
= 629 649
spec 56 0 228
refl 496
law 652
subst 650 55 0 651 653
subst 631 634 2 648 654
subst 631 2 0 633 655
subst 630 496 0 656 653
mp 587 628 657
subst 493 497 312 586 658
spec 189 0 228
subst 491 188 312 659 660
mp 466 490 661
+ 310 322
= 0 663
= 663 0
+ 1 8
spec 6 8 228
+ 1 313
+ 1 322
= 669 5
= 322 0
+ 8 1
add0 8
law 673
= 322 2
spec 56 8 228
refl 313
law 677
subst 675 305 8 676 678
subst 671 672 8 674 679
refl 668
law 681
subst 670 313 8 680 682
+ 0 322
= 663 684
spec 52 0 228
refl 314
law 687
subst 685 51 1 686 688
subst 665 668 666 683 689
subst 665 666 8 667 690
subst 664 314 8 691 688
mp 465 662 692
subst 309 315 307 464 693
refl 296
law 695
subst 308 296 307 694 696
+ 51 495
+ 307 698
+ 306 495
= 700 306
+ 324 500
= 702 324
+ 51 500
+ 329 704
= 705 329
imp 703 706
imp 319 707
+ 335 54
+ 709 509
= 710 8
+ 55 709
+ 51 509
+ 712 713
= 714 342
imp 711 715
imp 319 716
all 717
+ 350 54
+ 719 519
= 720 8
+ 55 719
+ 51 519
+ 722 723
= 724 209
imp 721 725
imp 347 726
all 727
all 728
* 54 199
+ 730 54
+ 731 96
= 732 8
+ 55 731
+ 734 367
= 735 209
imp 733 736
imp 347 737
all 738
all 739
all 740
spec 383 306 396
spec 741 495 742
spec 729 54 743
spec 718 306 744
spec 708 0 745
mp 319 746 402
+ 409 546
= 748 409
imp 319 749
imp 319 750
= 748 342
imp 413 752
imp 319 753
all 754
= 748 209
imp 413 756
imp 347 757
all 758
all 759
+ 409 367
= 761 209
imp 425 762
imp 347 763
all 764
all 765
all 766
spec 383 54 396
spec 767 1 768
spec 760 54 769
spec 755 54 770
spec 751 8 771
mp 319 772 402
mp 319 773 402
mp 701 747 774
= 1 698
= 12 307
+ 305 324
= 248 778
= 1 0
+ 778 0
= 303 781
imp 780 782
imp 779 783
= 265 8
+ 265 1
= 786 11
imp 780 787
imp 785 788
all 789
= 283 8
+ 283 20
= 792 11
imp 179 793
imp 791 794
all 795
all 796
spec 186 12 228
spec 797 1 798
spec 790 307 799
spec 784 698 800
= 248 0
+ 54 11
+ 54 21
= 804 0
+ 55 313
+ 494 806
+ 55 322
+ 503 808
= 809 329
imp 325 810
imp 405 811
+ 55 336
+ 512 813
= 814 342
imp 338 815
imp 405 816
all 817
+ 55 351
+ 522 819
= 820 209
imp 353 821
imp 418 822
all 823
all 824
spec 537 313 538
spec 825 54 826
spec 818 306 827
spec 812 0 828
mp 405 829 461
mp 317 830 463
= 11 806
= 21 0
= 804 591
imp 833 834
imp 590 835
= 180 0
+ 54 180
= 838 11
imp 837 839
imp 595 840
all 841
spec 601 11 602
spec 842 494 843
spec 836 806 844
mp 588 845 627
+ 314 496
+ 313 495
= 848 313
+ 322 500
= 850 322
+ 327 504
= 852 808
imp 851 853
imp 405 854
+ 336 509
= 856 8
+ 340 513
= 858 342
imp 857 859
imp 405 860
all 861
+ 351 519
= 863 8
+ 355 523
= 865 209
imp 864 866
imp 418 867
all 868
all 869
+ 730 1
+ 871 96
= 872 8
+ 51 871
+ 874 426
= 875 209
imp 873 876
imp 418 877
all 878
all 879
all 880
spec 442 313 455
spec 881 495 882
spec 870 54 883
spec 862 313 884
spec 855 0 885
mp 405 886 461
+ 407 546
= 888 407
imp 545 889
imp 319 890
= 544 8
= 888 342
imp 892 893
imp 319 894
all 895
= 888 209
imp 892 897
imp 347 898
all 899
all 900
+ 1 96
= 902 8
+ 407 367
= 904 209
imp 903 905
imp 347 906
all 907
all 908
all 909
spec 383 1 396
spec 910 1 911
spec 901 54 912
spec 896 1 913
spec 891 8 914
mp 319 915 402
mp 545 916 583
mp 849 887 917
= 20 663
+ 663 0
= 21 920
imp 88 921
imp 919 922
= 111 8
= 117 11
imp 179 925
imp 924 926
all 927
all 928
spec 186 8 228
spec 929 0 930
spec 184 314 931
spec 923 496 932
mp 465 933 692
mp 587 934 657
subst 833 847 806 918 935
mp 832 846 936
subst 805 807 307 831 937
spec 189 11 228
subst 802 803 307 938 939
mp 777 801 940
= 1 495
= 1 608
imp 780 943
spec 195 1 611
spec 944 495 945
= 1 1
= 1 192
imp 780 948
spec 620 1 621
spec 949 1 950
refl 1
law 952
mp 947 951 953
mp 942 946 954
mp 776 941 955
subst 304 699 307 775 956
subst 304 307 296 697 957
mp 301 302 958
intro 959
mp 264 299 960
= 272 119
imp 962 83
all 963
imp 964 83
imp 105 965
imp 223 966
+ 479 0
= 968 111
imp 969 83
all 970
imp 971 83
+ 481 0
+ 111 8
= 973 974
imp 975 83
all 976
imp 977 83
imp 92 978
imp 972 979
all 980
s 111
+ 982 0
= 983 96
imp 984 83
all 985
imp 986 83
+ 982 20
+ 988 0
= 989 119
imp 990 83
all 991
imp 992 83
imp 92 993
imp 987 994
all 995
all 996
spec 128 147 228
spec 997 8 998
spec 981 8 999
spec 967 0 1000
imp 491 166
spec 94 147 228
spec 1002 8 1003
mp 237 1004 228
mp 174 1001 1005
mp 92 1006 228
mp 260 961 1007
mp 253 254 1008
intro 1009
mp 154 247 1010
intro 1011
gen 1012
gen 1013
spec 239 20 1014
spec 236 8 1015
mp 230 1016 228
mp 223 228 1017
mp 224 229 1018
intro 1019
imp 227 83
imp 225 1021
mp 227 228 228
intro 1023
intro 1024
mp 1022 228 1025
intro 1026
dne 1027
mp 227 1020 1028
intro 1029
mp 225 228 228
intro 1031
intro 1032
mp 1022 228 1033
intro 1034
dne 1035
mp 225 1030 1036
intro 1037
intro 1038
gen 1039
gen 1040
gen 1041
intro 1042
v n7
* 1044 8
+ 1045 199
* 198 8
+ 1047 111
+ 1046 1048
= 1049 0
* 200 0
+ 1051 202
+ 1044 198
* 1053 8
+ 199 111
+ 1054 1055
= 1056 0
+ 70 202
* 96 8
+ 1059 1055
+ 1059 0
= 1060 1061
refl 1058
law 1063
subst 1062 202 8 228 1064
+ 64 1055
= 1056 1066
refl 1052
law 1068
subst 1067 200 20 228 1069
subst 1057 1058 209 1065 1070
* 0 199
* 0 198
+ 96 111
+ 1073 1074
+ 1072 1075
= 0 1056
+ 1072 1073
+ 1078 1074
* 8 198
* 8 1044
+ 1080 1081
+ 1082 0
+ 1081 0
+ 1080 1084
= 1083 1085
* 20 1044
+ 1087 8
+ 1088 0
+ 1087 11
= 1089 1090
all 1091
spec 26 1072 228
spec 1092 1073 1093
spec 1086 1074 1094
+ 1078 202
+ 1082 1055
= 1097 1083
+ 199 0
+ 0 199
= 1099 1100
spec 18 111 228
spec 1101 96 1102
refl 1096
law 1104
subst 1098 202 1074 1103 1105
+ 0 1055
= 1056 1107
= 1054 0
+ 199 198
* 1110 0
+ 198 1044
* 1112 8
= 1113 0
+ 206 204
+ 1047 1045
= 1116 0
+ 1072 204
+ 1080 1045
+ 1080 0
= 1119 1120
* 1044 0
* 0 1044
= 1122 1123
spec 66 198 228
spec 1124 0 1125
refl 1118
law 1127
subst 1121 204 1073 1126 1128
+ 0 1045
= 1116 1130
= 204 1073
spec 66 199 228
spec 1132 0 1133
refl 1115
law 1135
subst 1131 206 1072 1134 1136
subst 1117 1118 1078 1129 1137
* 1112 0
+ 204 1122
= 1139 1140
+ 1044 8
* 1142 0
+ 1122 59
= 1143 1144
all 1145
spec 80 199 228
spec 1146 198 1147
spec 1141 0 1148
subst 1114 1115 1078 1138 1149
= 1054 64
+ 1044 0
+ 0 1044
= 1152 1153
spec 18 198 228
spec 1154 199 1155
refl 1051
law 1157
subst 1151 200 1110 1156 1158
subst 1109 1111 1078 1150 1159
subst 1108 1051 1078 1160 1069
subst 1057 1096 1079 1106 1161
subst 1057 1079 1076 1095 1162
subst 1077 1052 1076 1163 1069
+ 1073 111
+ 1072 96
+ 1165 1166
+ 1081 199
+ 1080 111
+ 1168 1169
= 1170 0
+ 1072 1074
+ 1073 1172
+ 1081 1120
= 1174 1085
v n8
* 20 1176
+ 1177 11
+ 1177 0
+ 8 1179
= 1178 1180
all 1181
spec 37 1073 228
spec 1182 1072 1183
spec 1175 1074 1184
+ 111 1166
+ 1073 1186
+ 199 1169
+ 1081 1188
= 1189 1084
= 1188 0
+ 1072 202
+ 1080 1055
= 1193 1120
refl 1192
law 1195
subst 1194 202 1074 1103 1196
+ 199 1120
+ 1080 1099
= 1198 1199
+ 198 11
+ 198 0
+ 8 1202
= 1201 1203
all 1204
spec 37 111 228
spec 1205 1072 1206
spec 1200 96 1207
subst 1191 1192 1172 1197 1208
refl 1187
law 1210
subst 1190 1186 1172 1209 1211
+ 1168 0
+ 1081 1099
= 1213 1214
+ 1177 8
+ 1216 0
= 1217 1178
all 1218
spec 26 1073 228
spec 1219 111 1220
spec 1215 1166 1221
subst 1171 1187 1173 1212 1222
subst 1171 1173 1076 1185 1223
+ 1165 207
+ 1168 1048
= 1226 1213
+ 0 111
= 1048 1228
refl 207
law 1230
subst 1229 206 1072 1134 1231
refl 1225
law 1233
subst 1227 207 1166 1232 1234
+ 0 1048
= 1049 1236
= 1046 1100
refl 205
law 1239
subst 1238 204 1073 1126 1240
refl 208
law 1242
subst 1237 205 1165 1241 1243
subst 1050 1225 1167 1235 1244
subst 1050 1167 1076 1224 1245
subst 1050 1076 1052 1164 1246
subst 1050 1052 209 1071 1247
intro 1248
intro 1249
gen 1250
gen 1251
gen 1252
gen 1253
gen 1254
gen 1255
gen 1256
mp 219 1043 1257
intro 1258
+ 333 8
= 0 1260
= 1260 0
spec 6 0 228
= 1260 16
spec 52 20 228
refl 192
law 1266
subst 1264 191 1 1265 1267
subst 1262 5 0 1263 1268
subst 1261 192 0 1269 1267
subst 179 0 192 1270 228
intro 1271
gen 1272
gen 1273
gen 1274
mp 197 1259 1275
intro 1276
+ 0 54
spec 18 0 228
spec 17 54 1279
+ 8 54
= 0 1281
= 1281 0
s 2
s 672
= 1285 147
refl 1284
law 1287
subst 1286 2 0 633 1288
addS 0 1
law 1290
subst 1283 1284 147 1289 1291
refl 1278
law 1293
subst 1282 1278 147 1292 1294
subst 491 1278 188 1280 1295
gen 1296
mp 190 1277 1297
intro 1298
= 202 0
+ 8 20
+ 20 96
= 1302 28
refl 1301
law 1304
subst 1303 20 0 228 1305
+ 0 96
= 202 1307
refl 180
law 1309
subst 1308 96 8 228 1310
subst 1300 1301 11 1306 1311
intro 1312
intro 1313
gen 1314
gen 1315
gen 1316
gen 1317
mp 187 1299 1318
intro 1319
imp 224 83
spec 169 0 228
spec 168 8 1322
= 11 96
imp 1324 83
all 1325
imp 1326 83
imp 240 1327
spec 160 8 228
spec 1328 0 1329
mp 154 1330 228
mp 158 1323 1331
imp 179 105
spec 94 8 228
spec 1333 0 1334
refl 0
law 1336
subst 224 0 8 228 1337
mp 88 1335 1338
mp 92 228 1339
intro 1340
mp 1321 1332 1341
intro 1342
gen 1343
gen 1344
mp 177 1320 1345
intro 1346
= 968 20
imp 1348 83
all 1349
imp 1350 83
spec 152 0 228
mp 146 1352 228
spec 985 0 228
+ 982 8
= 1355 0
= 0 96
= 0 117
refl 119
law 1359
subst 1358 119 20 228 1360
refl 20
law 1362
subst 1357 20 119 1361 1363
= 1355 112
= 0 20
refl 8
law 1367
subst 1366 8 147 228 1368
+ 54 1307
+ 96 147
+ 111 9
= 0 1372
= 1372 0
+ 96 188
+ 111 492
= 1376 0
+ 54 97
+ 54 974
= 1379 188
= 112 1228
spec 18 96 228
spec 1381 0 1382
refl 1378
law 1384
subst 1380 97 1307 1383 1385
+ 111 188
+ 54 112
= 1387 1388
+ 199 11
+ 8 1099
= 1390 1391
all 1392
spec 37 96 228
spec 1393 54 1394
spec 1389 0 1395
subst 1377 1378 1370 1386 1396
= 1372 112
refl 1371
law 1399
subst 1398 147 188 1296 1400
subst 1374 1375 1370 1397 1401
subst 1373 1371 1370 1402 1400
+ 424 0
+ 54 111
+ 1405 8
= 1406 0
+ 1405 0
= 1408 1388
+ 492 0
= 1410 803
all 1411
spec 26 54 228
spec 1412 96 1413
spec 1409 0 1414
subst 1407 1378 1370 1386 1415
= 1355 16
= 982 0
+ 96 54
spec 1381 54 1382
+ 111 54
= 0 1421
= 1421 0
+ 96 1
s 1424
+ 111 1
s 1426
= 1427 147
add0 96
law 1429
refl 1425
law 1431
subst 1428 1424 96 1430 1432
addS 96 1
law 1434
subst 1423 1425 479 1433 1435
refl 1419
law 1437
subst 1422 1419 479 1436 1438
subst 1418 1419 424 1420 1439
refl 968
law 1441
subst 1417 479 424 1440 1442
subst 1356 1404 1370 1416 1443
subst 1356 1370 1371 1403 1444
subst 1365 147 8 1369 1445
subst 1356 119 20 1364 1446
mp 1348 1354 1447
intro 1448
mp 987 228 1449
intro 1450
gen 1451
mp 150 1353 1452
intro 1453
dne 1454
mp 1351 228 1455
intro 1456
= 96 97
subst 224 0 1 228 1337
= 0 1424
+ 20 1
add0 20
law 1462
refl 1461
law 1464
subst 1460 1461 20 1463 1465
subst 1458 1 0 1459 1466
subst 474 28 8 228 1467
mp 40 228 1468
intro 1469
dne 1470
mp 1351 228 1471
intro 1472
mp 146 1457 1473
intro 1474
dne 1475
mp 1351 228 1476
intro 1477
gen 1478
mp 91 228 1479
intro 1480
dne 1481
intro 1482
intro 1483
gen 1484
gen 1485
mp 170 1347 1486
intro 1487
imp 166 83
= 11 130
imp 1490 83
all 1491
imp 1492 83
imp 1489 1493
all 1494
imp 160 1495
all 1496
imp 86 83
= 11 1
imp 1499 83
all 1500
imp 1501 83
imp 1498 1502
all 1503
ind 160
spec 86 0 228
mp 86 228 1506
intro 1507
dne 1508
intro 1509
gen 1510
mp 1504 1505 1511
= 28 479
imp 1513 83
all 1514
imp 1515 83
= 11 982
imp 1517 83
all 1518
imp 1519 83
spec 137 0 228
spec 136 20 1521
= 112 8
imp 1523 83
all 1524
imp 1525 83
imp 1526 83
= 11 111
imp 1528 83
all 1529
imp 1530 83
imp 1527 1531
spec 1532 0 228
= 983 8
imp 1534 83
all 1535
imp 1536 83
= 983 9
imp 1538 83
all 1539
imp 1540 83
imp 1526 1541
spec 137 20 228
spec 1542 0 1543
mp 105 1544 228
subst 1537 147 8 1369 1545
mp 1351 228 1546
intro 1547
mp 240 1533 1548
mp 1327 1522 1549
subst 1520 147 8 1369 1550
mp 1516 228 1551
intro 1552
gen 1553
mp 150 1353 1554
intro 1555
dne 1556
mp 1493 228 1557
intro 1558
= 11 479
imp 1560 83
all 1561
imp 1562 83
spec 86 9 228
subst 1563 1 0 1459 1564
mp 1493 228 1565
intro 1566
mp 146 1559 1567
intro 1568
dne 1569
intro 1570
gen 1571
intro 1572
gen 1573
mp 1497 1512 1574
mp 161 1488 1575
intro 1576
= 147 1
imp 1578 83
= 9 147
imp 1580 83
all 1581
imp 1582 83
imp 1579 1583
imp 152 1584
all 1585
imp 947 83
= 1 147
imp 1588 83
all 1589
imp 1590 83
imp 1587 1591
ind 152
mp 947 228 953
intro 1594
dne 1595
intro 1596
mp 1592 1593 1597
= 147 147
spec 1581 0 228
refl 147
law 1601
mp 1599 1600 1602
intro 1603
intro 1604
intro 1605
gen 1606
mp 1586 1598 1607
mp 153 1577 1608
intro 1609
nz 0
law 1611
+ 8 147
= 1613 672
+ 0 9
= 1615 2
= 9 1
imp 1616 1617
+ 0 130
= 1619 16
imp 1620 473
all 1621
spec 49 147 228
spec 1622 1 1623
spec 1618 8 1624
+ 20 9
= 1626 0
+ 130 8
= 1628 0
= 0 1461
refl 672
law 1631
subst 1630 672 8 674 1632
subst 1629 8 672 1633 228
+ 54 16
= 0 1628
+ 596 8
= 1637 0
= 804 188
= 28 45
spec 18 8 228
spec 1640 0 1641
refl 803
law 1643
subst 1639 11 16 1642 1644
+ 596 0
+ 54 28
= 1646 1647
spec 1412 8 1413
spec 1648 0 1649
subst 1638 803 1635 1645 1650
= 1628 16
= 130 0
spec 1640 54 1641
+ 20 54
= 0 1655
= 1655 0
s 1461
= 1658 147
refl 1285
law 1660
subst 1659 672 8 674 1661
addS 8 1
law 1663
subst 1657 1285 9 1662 1664
refl 1281
law 1666
subst 1656 1281 9 1665 1667
subst 1653 1281 492 1654 1668
refl 10
law 1670
subst 1652 9 492 1669 1671
subst 1629 1410 1635 1651 1672
subst 1636 10 1635 1673 1671
+ 8 188
+ 20 492
= 1676 0
+ 20 188
= 1678 1647
+ 96 11
+ 8 97
= 1680 1681
all 1682
spec 37 8 228
spec 1683 54 1684
spec 1679 0 1685
subst 1677 803 1635 1645 1686
= 1626 28
refl 1613
law 1689
subst 1688 147 188 1296 1690
subst 1627 1675 1635 1687 1691
subst 1627 1635 10 1674 1692
subst 1627 10 672 1634 1693
mp 1614 1625 1694
mp 1578 1612 1695
mp 83 228 1696
intro 1697
gen 1698
mp 141 228 1699
intro 1700
dne 1701
intro 1702
gen 1703
mp 144 1610 1704
intro 1705
= 968 130
imp 1707 83
all 1708
imp 1709 83
spec 1708 0 228
+ 479 8
= 1712 147
= 0 119
refl 28
law 1715
subst 1714 28 8 228 1716
subst 1366 8 28 1717 1368
= 1712 0
+ 54 45
s 28
s 119
= 0 1722
= 1722 0
+ 45 54
+ 8 96
+ 1726 54
= 1727 0
+ 0 596
= 1675 803
spec 37 0 228
spec 36 54 1731
spec 1730 20 1732
+ 0 1655
+ 8 1419
= 1735 11
= 97 1307
spec 18 20 228
spec 1737 54 1738
refl 1734
law 1740
subst 1736 1655 596 1739 1741
+ 1726 0
= 1743 1681
spec 26 0 228
spec 25 20 1745
spec 1744 54 1746
subst 1728 1734 1729 1742 1747
subst 1728 1729 1720 1733 1748
s 45
= 0 1727
+ 45 1
s 1752
+ 1726 1
s 1754
= 1755 147
add0 45
law 1757
refl 1753
law 1759
subst 1756 1752 45 1758 1760
addS 45 1
law 1762
subst 1728 1753 1750 1761 1763
refl 1725
law 1765
subst 1751 1725 1750 1764 1766
= 1722 147
spec 1737 0 1738
refl 1721
law 1770
subst 1768 28 45 1769 1771
subst 1724 1750 1725 1767 1772
subst 1724 1725 1720 1749 1773
subst 1723 1721 1720 1774 1771
+ 424 8
= 1776 0
+ 54 119
= 1778 188
refl 1647
law 1780
subst 1779 28 45 1769 1781
= 1404 1378
spec 1412 20 1413
spec 1783 0 1784
subst 1777 1647 1720 1782 1785
= 1712 16
= 479 0
= 0 1419
= 1419 0
= 1425 147
refl 1658
law 1792
subst 1791 1461 20 1463 1793
addS 20 1
law 1795
subst 1790 1658 130 1794 1796
refl 1655
law 1798
subst 1789 1655 130 1797 1799
subst 1788 1655 596 1739 1800
refl 131
law 1802
subst 1787 130 596 1801 1803
subst 1719 1646 1720 1786 1804
subst 1719 1720 1721 1775 1805
subst 1713 28 8 1718 1806
mp 132 1711 1807
intro 1808
mp 1710 228 1809
intro 1810
gen 1811
mp 91 228 1812
intro 1813
dne 1814
intro 1815
gen 1816
gen 1817
mp 138 1706 1818
intro 1819
+ 199 96
+ 1821 0
= 1822 117
imp 1823 83
all 1824
imp 1825 83
+ 198 111
+ 1827 0
= 1828 1821
imp 1829 83
all 1830
imp 1831 83
+ 1821 11
= 1833 117
spec 1830 11 228
+ 1827 21
= 1836 1307
+ 199 8
= 0 199
+ 198 20
= 0 1840
refl 1838
law 1842
subst 1841 1838 111 228 1843
refl 111
law 1845
subst 1839 111 1838 1844 1846
+ 1840 0
= 1836 1848
= 0 974
refl 97
law 1851
subst 1850 97 20 228 1852
subst 1357 20 97 1853 1363
= 1836 0
+ 96 199
+ 8 1856
+ 0 1857
+ 1838 97
+ 1840 974
= 0 1860
= 1860 0
+ 8 199
+ 1863 1307
+ 20 198
+ 8 111
+ 1865 1866
= 1867 0
+ 0 1856
+ 8 1869
spec 1683 0 1684
spec 35 1856 1871
+ 199 1307
+ 8 1873
+ 198 1866
+ 20 1875
= 1876 28
= 1875 0
+ 0 1821
+ 8 1827
= 1880 11
+ 0 198
= 1202 1882
spec 18 199 228
spec 1883 96 1884
refl 1879
law 1886
subst 1881 1821 1856 1885 1887
+ 1044 11
+ 8 1152
= 1889 1890
all 1891
spec 37 199 228
spec 1892 0 1893
spec 1204 96 1894
subst 1878 1879 1869 1888 1895
refl 1874
law 1897
subst 1877 1873 1869 1896 1898
+ 1865 0
+ 20 1202
= 1900 1901
+ 119 0
= 1903 1680
all 1904
spec 26 8 228
spec 1905 199 1906
spec 1902 1307 1907
subst 1868 1874 1870 1899 1908
subst 1868 1870 1858 1872 1909
+ 1863 97
+ 1865 974
= 1912 1900
refl 1911
law 1914
subst 1913 97 1307 1383 1915
+ 0 974
= 1860 1917
spec 1883 8 1884
refl 1859
law 1920
subst 1918 1838 1863 1919 1921
subst 1862 1911 1864 1916 1922
subst 1862 1864 1858 1910 1923
subst 1861 1859 1858 1924 1921
+ 1856 16
+ 111 198
+ 1927 1301
= 1928 0
+ 0 1863
+ 96 1930
+ 8 1865
+ 111 1932
= 1933 0
+ 96 1863
+ 0 1935
+ 111 1865
+ 8 1937
= 1938 11
+ 111 28
+ 20 112
= 1940 1941
spec 1393 8 1394
spec 1942 199 1943
refl 1936
law 1945
subst 1939 1935 1857 1944 1946
+ 111 11
+ 8 112
= 1948 1949
spec 1393 0 1394
spec 1950 1863 1951
subst 1934 1936 1858 1947 1952
+ 199 16
+ 96 1954
+ 198 1301
+ 111 1956
= 1957 112
= 1956 0
+ 0 1838
+ 8 1840
= 1961 11
refl 1960
law 1963
subst 1962 1838 1863 1919 1964
spec 1204 8 1894
subst 1959 1960 1930 1965 1966
refl 1955
law 1968
subst 1958 1954 1930 1967 1969
+ 1927 0
+ 111 1202
= 1971 1972
+ 1838 0
= 1974 1390
all 1975
spec 26 96 228
spec 1976 199 1977
spec 1973 16 1978
subst 1929 1955 1931 1970 1979
subst 1929 1931 1858 1953 1980
+ 1856 11
+ 1927 21
= 1983 1971
refl 1982
law 1985
subst 1984 11 16 1642 1986
+ 0 21
= 1836 1988
refl 1833
law 1990
subst 1989 1821 1856 1885 1991
subst 1855 1982 1926 1987 1992
subst 1855 1926 1858 1981 1993
subst 1855 1858 1859 1925 1994
subst 1849 97 20 1854 1995
subst 1837 1838 111 1847 1996
mp 1834 1835 1997
intro 1998
mp 1832 228 1999
intro 2000
gen 2001
mp 100 228 2002
intro 2003
dne 2004
mp 1826 228 2005
intro 2006
gen 2007
mp 115 228 2008
intro 2009
dne 2010
intro 2011
intro 2012
gen 2013
gen 2014
gen 2015
gen 2016
mp 129 1820 2017
intro 2018
= 112 20
imp 2020 83
all 2021
imp 2022 83
= 1099 96
imp 2024 83
all 2025
imp 2026 83
= 1948 20
spec 2025 11 228
+ 199 21
= 2030 0
= 2030 16
= 0 111
+ 199 20
= 0 2034
refl 974
law 2036
subst 2035 974 96 228 2037
refl 96
law 2039
subst 2033 96 974 2038 2040
+ 0 1866
+ 974 0
+ 2034 8
= 0 2044
= 2044 0
+ 1866 0
+ 20 199
+ 2048 8
= 2049 0
+ 8 1228
spec 35 111 1871
+ 20 1838
= 2053 28
spec 1101 0 1102
refl 1949
law 2056
subst 2054 112 1228 2055 2057
+ 2048 0
+ 20 1099
= 2059 2060
spec 1905 111 1906
spec 2061 0 2062
subst 2050 1949 2051 2058 2063
subst 2050 2051 2042 2052 2064
= 2044 16
spec 1101 8 1102
refl 2043
law 2068
subst 2066 974 1866 2067 2069
subst 2046 2047 2042 2065 2070
subst 2045 2043 2042 2071 2069
+ 111 16
+ 199 1301
= 2074 0
+ 8 2034
= 2076 11
refl 1917
law 2078
subst 2077 974 1866 2067 2079
spec 1205 0 1206
spec 1392 8 2081
subst 2075 1917 2042 2080 2082
= 2030 1099
refl 1948
law 2085
subst 2084 11 16 1642 2086
subst 2031 2073 2042 2083 2087
subst 2031 2042 2043 2072 2088
subst 2032 974 96 2041 2089
subst 2031 97 20 1854 2090
mp 2028 2029 2091
intro 2092
mp 2027 228 2093
intro 2094
gen 2095
mp 100 228 2096
intro 2097
dne 2098
mp 2023 228 2099
intro 2100
gen 2101
mp 100 228 2102
intro 2103
dne 2104
intro 2105
intro 2106
gen 2107
gen 2108
gen 2109
mp 110 2019 2110
intro 2111
= 672 0
spec 90 1 228
= 1461 0
subst 2115 8 0 228 674
mp 2113 2114 2116
intro 2117
intro 2118
gen 2119
gen 2120
mp 95 2112 2121
intro 2122
spec 84 0 228
mp 6 2124 1263
intro 2125
gen 2126
mp 87 2123 2127
intro 2128
* 180 8
= 2130 0
* 0 21
* 8 180
= 2133 0
* 0 20
+ 2135 64
* 8 96
* 8 20
+ 2137 2138
= 2139 0
+ 70 64
+ 1059 2138
= 2142 1061
spec 66 0 228
spec 65 8 2144
refl 2141
law 2146
subst 2143 64 59 2145 2147
+ 0 2138
= 2139 2149
spec 65 20 2144
refl 2136
law 2152
subst 2150 2135 70 2151 2153
subst 2140 2141 77 2148 2154
* 8 97
+ 2137 59
= 2156 2157
spec 74 0 228
spec 73 20 2159
spec 2158 8 2160
subst 2134 2136 77 2155 2161
* 180 0
* 0 180
= 2163 2164
spec 66 21 228
spec 2165 0 2166
subst 2131 2132 77 2162 2167
gen 2168
gen 2169
gen 2170
mp 81 2129 2171
intro 2172
* 20 1613
* 20 147
+ 69 2175
= 2174 2176
imp 72 2177
all 2178
* 8 2
* 8 1
+ 59 2181
= 2180 2182
ind 72
* 20 672
= 2185 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2189 2190
* 20 1
= 0 2192
mul0 8
law 2194
refl 2181
law 2196
subst 2193 2181 1 2195 2197
refl 2188
law 2199
subst 2191 1 2181 2198 2200
= 0 2189
add0 59
law 2203
subst 2202 2188 59 2204 2200
subst 2187 2188 2182 2201 2205
= 2185 70
refl 2180
law 2208
subst 2207 2 0 633 2209
subst 2186 59 2182 2206 2210
mp 2183 2184 2211
* 96 1626
= 2213 0
* 20 12
* 96 248
= 2216 0
+ 68 20
* 96 21
+ 2219 96
= 2220 0
+ 71 20
* 96 20
+ 2223 1059
+ 2224 96
= 2225 0
+ 70 20
+ 69 2227
+ 1059 96
+ 2223 2229
+ 2223 0
= 2230 2231
* 96 9
= 0 2233
mulS 20 0
law 2235
refl 2175
law 2237
subst 2234 2175 2227 2236 2238
refl 2228
law 2240
subst 2232 2227 2175 2239 2241
+ 2224 0
+ 2223 1061
= 2243 2244
* 111 96
+ 2246 8
+ 2247 0
+ 2246 11
= 2248 2249
all 2250
spec 26 69 228
spec 2251 70 2252
spec 2245 20 2253
subst 2226 2228 2176 2242 2254
= 2220 1307
refl 2218
law 2257
subst 2256 68 71 228 2258
subst 2221 2222 2176 2255 2259
mulS 20 11
law 2261
subst 2217 2218 2176 2260 2262
* 96 0
= 2213 2264
addS 8 0
law 2266
refl 2174
law 2268
subst 2265 1613 12 2267 2269
subst 2214 2215 2176 2263 2270
intro 2271
gen 2272
mp 2179 2212 2273
gen 2274
gen 2275
mp 75 2173 2276
intro 2277
* 8 147
* 147 8
= 2279 2280
imp 65 2281
all 2282
* 0 1
= 2284 51
ind 65
= 2181 0
= 0 310
refl 51
law 2289
subst 2288 51 1 686 2290
mul0 0
law 2292
subst 2287 1 51 2291 2293
mp 2285 2286 2294
* 20 9
= 2296 0
+ 59 8
+ 69 20
= 2299 0
+ 64 8
* 9 20
= 0 2302
spec 62 0 228
spec 61 8 2304
refl 2280
law 2306
subst 2303 2280 2301 2305 2307
= 2299 45
refl 2298
law 2310
subst 2309 59 64 228 2311
subst 2300 2301 2280 2308 2312
mulS 8 0
law 2314
subst 2297 2298 2280 2313 2315
intro 2316
gen 2317
mp 2283 2295 2318
gen 2319
mp 67 2278 2320
intro 2321
* 9 147
+ 2279 147
= 2323 2324
imp 61 2325
all 2326
* 147 1
+ 2284 1
= 2328 2329
ind 61
* 9 1
= 2332 0
+ 2181 1
= 0 2334
add0 2284
law 2336
refl 2329
law 2338
subst 2335 2329 2284 2337 2339
= 0 2181
refl 2284
law 2342
subst 2341 2284 1 2293 2343
subst 780 2284 2329 2340 2344
mul0 147
law 2346
subst 2333 1 2329 2345 2347
mp 2330 2331 2348
* 130 9
= 2350 0
+ 58 9
* 130 8
+ 2353 130
= 2354 0
+ 60 9
+ 69 8
+ 2357 130
= 2358 0
+ 60 8
s 2360
+ 2357 20
s 2362
= 2363 0
+ 2298 0
s 2365
+ 2299 8
s 2367
= 2368 0
+ 2298 147
+ 2299 9
= 2371 1615
= 0 2296
refl 2279
law 2374
subst 2373 2279 2298 2315 2375
refl 2370
law 2377
subst 2372 2298 2279 2376 2378
= 0 2371
addS 2298 0
law 2381
subst 2380 2370 2366 2382 2378
subst 2369 2370 2324 2379 2383
= 2363 147
+ 2357 0
+ 2190 8
= 2386 2387
+ 2223 8
+ 2389 0
+ 2231 8
= 2390 2391
all 2392
spec 32 59 228
spec 2393 0 2394
spec 2388 8 2395
refl 2361
law 2397
subst 2385 2360 2365 2396 2398
subst 2364 2366 2324 2384 2399
addS 60 8
law 2401
subst 2359 2361 2324 2400 2402
= 2354 1619
refl 2352
law 2405
subst 2404 58 60 228 2406
subst 2355 2356 2324 2403 2407
mulS 9 0
law 2409
subst 2351 2352 2324 2408 2410
intro 2411
gen 2412
mp 2327 2349 2413
gen 2414
mp 63 2322 2415
intro 2416
* 54 147
= 2418 147
imp 56 2419
all 2420
* 54 1
= 2422 1
ind 56
mul0 54
law 2425
mp 2423 2424 2426
* 54 9
= 2428 0
= 306 0
s 407
s 313
= 2432 0
s 55
s 305
= 2435 147
refl 2434
law 2437
subst 2436 55 0 228 2438
= 2432 147
add0 55
law 2441
refl 2431
law 2443
subst 2440 407 55 2442 2444
subst 2433 2434 147 2439 2445
addS 55 1
law 2447
subst 2430 2431 147 2446 2448
mulS 54 0
law 2450
subst 2429 409 147 2449 2451
intro 2452
gen 2453
mp 2421 2427 2454
mp 57 2417 2455
intro 2456
* 1 147
= 2458 1
imp 52 2459
all 2460
* 1 1
= 2462 1
ind 52
mul0 1
law 2465
mp 2463 2464 2466
* 1 9
= 2468 0
= 495 0
add0 51
law 2471
subst 2470 51 1 228 2472
mulS 1 0
law 2474
subst 2469 546 1 2473 2475
intro 2476
gen 2477
mp 2461 2467 2478
mp 53 2457 2479
intro 2480
= 97 28
= 96 20
imp 2482 2483
= 112 11
imp 2485 924
all 2486
spec 43 20 228
spec 2487 8 2488
spec 2484 0 2489
= 119 0
= 1726 0
spec 17 8 1279
subst 2492 16 11 2493 228
subst 2491 45 11 2494 1769
mp 39 2490 2495
intro 2496
gen 2497
gen 2498
gen 2499
mp 50 2481 2500
intro 2501
+ 20 147
= 2503 1613
imp 2504 40
imp 41 2505
all 2506
= 672 2
imp 2508 88
ind 41
subst 2115 2 0 633 228
subst 179 672 0 2511 1633
intro 2512
mp 2509 2510 2513
= 1721 12
inj 28 11
law 2516
+ 96 9
= 2518 0
subst 2519 1613 12 2267 228
= 0 2518
addS 20 0
law 2522
refl 2503
law 2524
subst 2521 2503 1721 2523 2525
subst 1724 2503 12 2520 2526
mp 2515 2517 2527
mp 39 228 2528
intro 2529
intro 2530
gen 2531
mp 2507 2514 2532
gen 2533
gen 2534
mp 44 2502 2535
intro 2536
+ 96 21
= 2538 0
+ 180 8
= 2540 0
+ 1301 0
+ 1302 0
+ 20 97
= 2543 2544
spec 1905 20 1906
spec 2545 0 2546
= 2540 16
spec 1737 8 1738
refl 22
law 2550
subst 2548 21 1301 2549 2551
subst 2541 2542 34 2547 2552
= 0 2540
+ 180 0
+ 96 28
= 2555 2556
= 2043 1948
all 2558
spec 26 20 228
spec 2559 8 2560
spec 2557 0 2561
subst 2554 22 23 2562 2551
subst 2539 22 34 2553 2563
gen 2564
gen 2565
gen 2566
mp 38 2537 2567
intro 2568
+ 20 16
+ 119 20
= 0 2571
spec 2559 0 2560
spec 1904 8 2573
refl 29
law 2575
subst 2572 29 2570 2574 2576
= 2538 97
refl 23
law 2579
subst 2578 11 16 1642 2580
subst 2539 2570 29 2577 2581
subst 2541 23 29 2582 2562
gen 2583
gen 2584
gen 2585
mp 33 2569 2586
intro 2587
+ 21 147
+ 20 1613
= 2589 2590
imp 24 2591
all 2592
+ 11 1
+ 8 2
= 2594 2595
ind 24
+ 21 1
= 2598 0
= 21 28
= 0 672
refl 2
law 2602
subst 2601 2 0 633 2603
refl 11
law 2605
subst 2600 0 2 2604 2606
add0 11
law 2608
subst 2599 11 2595 2607 2609
mp 2596 2597 2610
+ 180 9
= 2612 0
s 22
s 2540
= 2615 0
s 23
s 2538
= 2618 0
+ 20 12
+ 96 248
= 2621 97
= 0 1626
subst 2623 1613 12 2267 1690
refl 2620
law 2625
subst 2622 12 1613 2624 2626
= 0 2621
addS 20 11
law 2629
subst 2628 2620 2617 2630 2626
subst 2619 2620 2590 2627 2631
= 2615 147
refl 2614
law 2634
subst 2633 22 23 228 2635
subst 2616 2617 2590 2632 2636
addS 21 0
law 2638
subst 2613 2614 2590 2637 2639
intro 2640
gen 2641
mp 2593 2611 2642
gen 2643
gen 2644
mp 27 2588 2645
intro 2646
= 1613 296
imp 17 2648
all 2649
= 2 5
ind 17
= 0 666
refl 5
law 2654
subst 2653 5 0 1263 2655
subst 2113 0 5 2656 633
mp 2651 2652 2657
s 16
spec 14 0 228
spec 13 8 2660
subst 308 296 2659 2661 696
= 248 147
refl 12
law 2664
subst 2663 11 16 228 2665
subst 802 2659 296 2662 2666
subst 1627 12 296 2667 2267
intro 2668
gen 2669
mp 2650 2658 2670
gen 2671
mp 19 2647 2672
intro 2673
+ 9 147
s 1613
= 2675 2676
imp 13 2677
all 2678
+ 147 1
= 2680 1284
ind 13
+ 9 1
= 2683 0
subst 1580 0 2 2604 1602
add0 147
law 2686
subst 2684 147 1284 2685 2687
mp 2681 2682 2688
+ 130 9
= 2690 0
s 10
s 1628
= 2693 0
s 12
s 248
= 2696 147
refl 2695
law 2698
subst 2697 12 1613 2624 2699
= 2693 147
refl 2692
law 2702
subst 2701 10 12 228 2703
subst 2694 2695 2676 2700 2704
addS 9 0
law 2706
subst 2691 2692 2676 2705 2707
intro 2708
gen 2709
mp 2679 2689 2710
gen 2711
mp 15 2674 2712
intro 2713
+ 1 147
= 2715 147
imp 6 2716
all 2717
ind 6
mp 545 2719 639
+ 1 9
= 2721 0
s 5
s 666
= 2724 147
refl 2723
law 2726
subst 2725 5 0 228 2727
addS 1 0
law 2729
subst 2722 2723 147 2728 2730
intro 2731
gen 2732
mp 2718 2720 2733
mp 7 2714 2734
intro 2735
gen 633
mp 4 2736 2737"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ n1) = n0) → ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ n1) = n0) → ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → (n2 = n1)))))) :=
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
