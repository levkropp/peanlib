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
v n2
+ 1 2
v n4
s 4
= 3 5
v n1
+ 1 7
= 8 4
v n0
s 10
= 11 2
= 7 10
imp 12 13
imp 9 14
imp 6 15
all 16
all 17
all 18
all 19
all 20"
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
= 147 20
s 96
+ 229 8
= 230 111
+ 229 20
s 111
= 232 233
+ 233 96
s 207
= 235 236
+ 233 20
= 238 207
= 147 96
imp 240 187
imp 239 241
imp 237 242
+ 236 111
s 206
= 244 245
+ 236 8
= 247 206
= 147 111
imp 249 88
imp 248 250
imp 246 251
all 252
+ 245 20
v n7
s 255
= 254 256
+ 245 8
= 258 255
imp 228 88
imp 259 260
imp 257 261
all 262
all 263
v n8
s 265
= 232 266
= 230 265
imp 268 260
imp 267 269
all 270
all 271
all 272
imp 231 260
imp 234 274
all 275
all 276
all 277
all 278
= 11 96
imp 280 83
all 281
imp 282 83
imp 283 187
imp 105 284
hyp
spec 173 8 286
spec 285 0 287
imp 178 83
spec 184 0 286
spec 183 8 290
+ 235 207
+ 292 9
+ 293 20
s 294
+ 295 0
= 296 294
imp 297 83
all 298
imp 299 83
+ 232 111
+ 301 147
+ 302 8
spec 143 303 286
+ 236 238
+ 305 96
+ 306 9
+ 307 0
= 308 294
imp 309 83
all 310
imp 311 83
= 296 307
imp 313 83
all 314
imp 315 83
+ 244 206
+ 317 130
+ 318 96
s 319
+ 320 0
+ 236 96
+ 245 322
+ 323 111
+ 324 130
= 321 325
imp 326 83
all 327
imp 328 83
+ 325 0
= 330 8
imp 331 83
all 332
imp 333 83
= 321 8
imp 335 83
all 336
imp 337 83
imp 334 338
imp 329 339
+ 245 207
+ 341 255
+ 342 229
+ 343 111
s 344
+ 345 0
= 346 20
imp 347 83
all 348
imp 349 83
= 346 8
imp 351 83
all 352
imp 353 83
imp 92 354
imp 350 355
all 356
+ 233 230
+ 358 20
+ 359 147
s 303
spec 109 361 286
spec 357 360 362
spec 340 303 363
+ 361 1
= 365 360
spec 314 1 286
+ 295 1
= 368 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
s 374
+ 373 375
+ 372 376
+ 371 377
+ 370 378
+ 55 379
= 0 307
= 307 0
+ 373 374
+ 372 383
+ 371 384
+ 370 385
+ 51 386
* 1 8
* 1 96
* 1 111
+ 390 54
+ 389 391
+ 199 392
+ 388 393
+ 55 394
+ 387 395
+ 386 394
= 397 379
+ 1 54
= 399 54
* 54 207
+ 401 374
+ 373 402
+ 372 403
+ 371 404
* 1 207
+ 406 54
+ 390 407
+ 389 408
+ 199 409
+ 405 410
+ 401 375
+ 373 412
+ 372 413
+ 371 414
= 411 415
+ 51 405
+ 55 410
+ 417 418
+ 55 415
= 419 420
imp 416 421
imp 400 422
* 54 206
+ 424 374
+ 401 425
+ 373 426
+ 372 427
* 1 206
+ 429 54
+ 406 430
+ 390 431
+ 389 432
+ 428 433
= 434 8
+ 51 428
+ 55 433
+ 436 437
+ 55 8
= 438 439
imp 435 440
imp 400 441
all 442
= 399 20
* 54 255
+ 445 374
+ 424 446
+ 401 447
+ 373 448
* 1 255
+ 450 54
+ 429 451
+ 406 452
+ 390 453
+ 449 454
= 455 8
+ 51 449
+ 55 454
+ 457 458
= 459 217
imp 456 460
imp 444 461
all 462
all 463
* 54 265
+ 465 374
+ 445 466
+ 424 467
+ 401 468
+ 469 96
= 470 8
+ 51 469
+ 55 96
+ 472 473
= 474 217
imp 471 475
imp 444 476
all 477
all 478
all 479
+ 51 111
+ 481 473
= 482 217
imp 211 483
imp 444 484
all 485
all 486
all 487
all 488
+ 1 207
= 490 20
+ 481 215
= 492 217
imp 211 493
imp 491 494
all 495
all 496
all 497
all 498
all 499
spec 226 1 286
spec 500 54 501
spec 489 386 502
spec 480 394 503
spec 464 54 504
spec 443 379 505
spec 423 0 506
spec 6 54 286
mp 400 507 508
+ 385 393
= 510 378
+ 54 1
= 512 54
+ 404 409
= 514 414
+ 55 404
+ 51 409
+ 516 517
+ 55 414
= 518 519
imp 515 520
imp 513 521
+ 427 432
= 523 8
+ 55 427
+ 51 432
+ 525 526
= 527 439
imp 524 528
imp 513 529
all 530
= 512 20
+ 448 453
= 533 8
+ 55 448
+ 51 453
+ 535 536
= 537 217
imp 534 538
imp 532 539
all 540
all 541
+ 468 96
= 543 8
+ 55 468
+ 51 96
+ 545 546
= 547 217
imp 544 548
imp 532 549
all 550
all 551
all 552
+ 55 111
+ 554 546
= 555 217
imp 211 556
imp 532 557
all 558
all 559
all 560
all 561
+ 54 207
= 563 20
+ 554 215
= 565 217
imp 211 566
imp 564 567
all 568
all 569
all 570
all 571
all 572
spec 226 54 286
spec 573 1 574
spec 562 385 575
spec 553 393 576
spec 542 54 577
spec 531 378 578
spec 522 8 579
spec 3 54 286
mp 513 580 581
+ 384 392
= 583 377
+ 403 408
= 585 413
+ 55 403
+ 51 408
+ 587 588
+ 55 413
= 589 590
imp 586 591
imp 513 592
+ 426 431
= 594 8
+ 55 426
+ 51 431
+ 596 597
= 598 439
imp 595 599
imp 513 600
all 601
+ 447 452
= 603 8
+ 55 447
+ 51 452
+ 605 606
= 607 217
imp 604 608
imp 532 609
all 610
all 611
+ 467 96
= 613 8
+ 55 467
+ 615 546
= 616 217
imp 614 617
imp 532 618
all 619
all 620
all 621
spec 562 384 575
spec 622 392 623
spec 612 54 624
spec 602 377 625
spec 593 20 626
mp 513 627 581
+ 383 391
= 629 376
+ 402 407
= 631 412
+ 55 402
+ 51 407
+ 633 634
+ 55 412
= 635 636
imp 632 637
imp 513 638
+ 425 430
= 640 8
+ 55 425
+ 51 430
+ 642 643
= 644 439
imp 641 645
imp 513 646
all 647
+ 446 451
= 649 8
+ 55 446
+ 51 451
+ 651 652
= 653 217
imp 650 654
imp 532 655
all 656
all 657
+ 466 96
= 659 8
+ 55 466
+ 661 546
= 662 217
imp 660 663
imp 532 664
all 665
all 666
all 667
spec 562 383 575
spec 668 391 669
spec 658 54 670
spec 648 376 671
spec 639 96 672
mp 513 673 581
+ 374 54
= 675 375
+ 55 374
+ 51 54
+ 677 678
+ 55 375
= 679 680
imp 676 681
imp 513 682
= 675 8
= 679 439
imp 684 685
imp 513 686
all 687
= 679 217
imp 684 689
imp 532 690
all 691
all 692
+ 374 96
= 694 8
+ 677 546
= 696 217
imp 695 697
imp 532 698
all 699
all 700
all 701
spec 562 374 575
spec 702 54 703
spec 693 54 704
spec 688 375 705
spec 683 111 706
mp 513 707 581
= 675 0
+ 374 1
s 710
= 711 147
spec 3 374 286
refl 711
law 714
subst 712 710 374 713 715
addS 374 1
law 717
subst 709 711 375 716 718
mp 676 708 719
mp 630 674 720
mp 584 628 721
mp 511 582 722
mp 398 509 723
= 147 395
= 359 387
+ 388 405
= 306 727
= 9 0
+ 727 0
= 307 730
imp 729 731
imp 728 732
= 324 8
= 130 0
= 325 11
imp 735 736
imp 734 737
all 738
+ 245 111
+ 256 740
+ 741 207
= 742 8
+ 742 20
= 744 11
imp 187 745
imp 743 746
all 747
all 748
spec 194 359 286
spec 749 147 750
spec 739 387 751
spec 733 395 752
= 306 0
+ 199 384
+ 370 755
+ 51 756
+ 390 1
+ 389 758
+ 371 759
+ 388 760
+ 51 761
+ 757 762
+ 756 761
= 764 386
+ 1 1
= 766 1
+ 389 403
+ 371 768
+ 406 1
+ 390 770
+ 372 771
+ 199 772
+ 769 773
= 774 405
+ 51 769
+ 51 773
+ 776 777
= 778 417
imp 775 779
imp 767 780
+ 390 426
+ 372 782
+ 429 1
+ 406 784
+ 373 785
+ 389 786
+ 783 787
= 788 8
+ 51 783
+ 51 787
+ 790 791
+ 51 8
= 792 793
imp 789 794
imp 767 795
all 796
= 766 20
+ 406 447
+ 373 799
+ 450 1
+ 429 801
+ 401 802
+ 390 803
+ 800 804
= 805 8
+ 51 800
+ 51 804
+ 807 808
= 809 217
imp 806 810
imp 798 811
all 812
all 813
+ 429 467
+ 401 815
+ 816 96
= 817 8
+ 51 816
+ 819 546
= 820 217
imp 818 821
imp 798 822
all 823
all 824
all 825
+ 481 546
= 827 217
imp 211 828
imp 798 829
all 830
all 831
all 832
all 833
spec 500 1 501
spec 834 756 835
spec 826 761 836
spec 814 1 837
spec 797 386 838
spec 781 0 839
spec 3 1 286
mp 767 840 841
+ 755 760
= 843 385
+ 768 772
= 845 404
+ 55 768
+ 51 772
+ 847 848
= 849 516
imp 846 850
imp 513 851
+ 782 786
= 853 8
+ 55 782
+ 51 786
+ 855 856
= 857 439
imp 854 858
imp 513 859
all 860
+ 799 803
= 862 8
+ 55 799
+ 51 803
+ 864 865
= 866 217
imp 863 867
imp 532 868
all 869
all 870
+ 815 96
= 872 8
+ 55 815
+ 874 546
= 875 217
imp 873 876
imp 532 877
all 878
all 879
all 880
spec 562 755 575
spec 881 760 882
spec 871 54 883
spec 861 385 884
spec 852 8 885
mp 513 886 581
+ 384 759
= 888 384
+ 403 771
= 890 403
+ 51 403
+ 55 771
+ 892 893
= 894 587
imp 891 895
imp 400 896
+ 426 785
= 898 8
+ 51 426
+ 55 785
+ 900 901
= 902 439
imp 899 903
imp 400 904
all 905
+ 447 802
= 907 8
+ 51 447
+ 55 802
+ 909 910
= 911 217
imp 908 912
imp 444 913
all 914
all 915
+ 51 467
+ 917 473
= 918 217
imp 614 919
imp 444 920
all 921
all 922
all 923
spec 489 384 502
spec 924 759 925
spec 916 54 926
spec 906 384 927
spec 897 20 928
mp 400 929 508
+ 383 758
= 931 383
+ 402 770
= 933 402
+ 51 770
+ 633 935
= 936 633
imp 934 937
imp 513 938
+ 425 784
= 940 8
+ 51 784
+ 642 942
= 943 439
imp 941 944
imp 513 945
all 946
+ 446 801
= 948 8
+ 51 801
+ 651 950
= 951 217
imp 949 952
imp 532 953
all 954
all 955
spec 668 758 669
spec 956 54 957
spec 947 383 958
spec 939 96 959
mp 513 960 581
= 710 374
+ 51 1
+ 677 963
= 964 677
imp 962 965
imp 513 966
= 710 8
= 964 439
imp 968 969
imp 513 970
all 971
= 964 217
imp 968 973
imp 532 974
all 975
all 976
spec 702 1 703
spec 977 54 978
spec 972 374 979
spec 967 111 980
mp 513 981 581
mp 962 982 713
mp 932 961 983
mp 889 930 984
mp 844 887 985
mp 765 842 986
= 20 762
= 358 757
+ 388 769
= 305 990
= 96 0
+ 990 0
= 306 993
imp 992 994
imp 991 995
= 323 8
= 111 0
= 324 11
imp 998 999
imp 997 1000
all 1001
= 741 8
+ 741 20
= 1004 11
imp 187 1005
imp 1003 1006
all 1007
all 1008
spec 194 358 286
spec 1009 20 1010
spec 1002 757 1011
spec 996 762 1012
= 305 0
+ 373 54
+ 389 1015
+ 199 1016
+ 388 1017
+ 51 1018
+ 372 391
+ 199 1020
+ 370 1021
+ 51 1022
+ 1019 1023
+ 1018 1022
= 1025 756
+ 401 54
+ 390 1027
+ 389 1028
+ 199 1029
+ 373 407
+ 389 1031
+ 371 1032
+ 1030 1033
= 1034 769
+ 51 1030
+ 51 1033
+ 1036 1037
= 1038 776
imp 1035 1039
imp 767 1040
+ 424 54
+ 406 1042
+ 390 1043
+ 389 1044
+ 401 430
+ 390 1046
+ 372 1047
+ 1045 1048
= 1049 8
+ 51 1045
+ 51 1048
+ 1051 1052
= 1053 793
imp 1050 1054
imp 767 1055
all 1056
+ 445 54
+ 429 1058
+ 406 1059
+ 390 1060
+ 424 451
+ 406 1062
+ 373 1063
+ 1061 1064
= 1065 8
+ 51 1061
+ 51 1064
+ 1067 1068
= 1069 217
imp 1066 1070
imp 798 1071
all 1072
all 1073
+ 465 54
+ 450 1075
+ 429 1076
+ 406 1077
+ 1078 96
= 1079 8
+ 51 1078
+ 1081 546
= 1082 217
imp 1080 1083
imp 798 1084
all 1085
all 1086
all 1087
spec 834 1018 835
spec 1088 1022 1089
spec 1074 1 1090
spec 1057 756 1091
spec 1041 0 1092
mp 767 1093 841
+ 1017 1021
= 1095 755
+ 1029 1032
= 1097 768
+ 51 1029
+ 55 1032
+ 1099 1100
= 1101 847
imp 1098 1102
imp 400 1103
+ 1044 1047
= 1105 8
+ 51 1044
+ 55 1047
+ 1107 1108
= 1109 439
imp 1106 1110
imp 400 1111
all 1112
+ 1060 1063
= 1114 8
+ 51 1060
+ 55 1063
+ 1116 1117
= 1118 217
imp 1115 1119
imp 444 1120
all 1121
all 1122
+ 1077 96
= 1124 8
+ 51 1077
+ 1126 473
= 1127 217
imp 1125 1128
imp 444 1129
all 1130
all 1131
all 1132
spec 489 1017 502
spec 1133 1021 1134
spec 1123 54 1135
spec 1113 755 1136
spec 1104 8 1137
mp 400 1138 508
+ 1016 1020
= 1140 384
+ 1028 1031
= 1142 403
+ 51 1028
+ 51 1031
+ 1144 1145
= 1146 892
imp 1143 1147
imp 767 1148
+ 1043 1046
= 1150 8
+ 51 1043
+ 51 1046
+ 1152 1153
= 1154 793
imp 1151 1155
imp 767 1156
all 1157
+ 1059 1062
= 1159 8
+ 51 1059
+ 51 1062
+ 1161 1162
= 1163 217
imp 1160 1164
imp 798 1165
all 1166
all 1167
+ 1076 96
= 1169 8
+ 51 1076
+ 1171 546
= 1172 217
imp 1170 1173
imp 798 1174
all 1175
all 1176
all 1177
spec 834 1016 835
spec 1178 1020 1179
spec 1168 1 1180
spec 1158 384 1181
spec 1149 20 1182
mp 767 1183 841
+ 1015 391
= 1185 383
+ 1027 407
= 1187 402
+ 51 1027
+ 55 407
+ 1189 1190
= 1191 633
imp 1188 1192
imp 400 1193
+ 1042 430
= 1195 8
+ 51 1042
+ 55 430
+ 1197 1198
= 1199 439
imp 1196 1200
imp 400 1201
all 1202
+ 1058 451
= 1204 8
+ 51 1058
+ 55 451
+ 1206 1207
= 1208 217
imp 1205 1209
imp 444 1210
all 1211
all 1212
+ 1075 96
= 1214 8
+ 51 1075
+ 1216 473
= 1217 217
imp 1215 1218
imp 444 1219
all 1220
all 1221
all 1222
spec 489 1015 502
spec 1223 391 1224
spec 1213 54 1225
spec 1203 383 1226
spec 1194 96 1227
mp 400 1228 508
+ 54 54
= 1230 374
+ 55 54
+ 1232 678
= 1233 677
imp 1231 1234
imp 513 1235
= 1230 8
= 1233 439
imp 1237 1238
imp 513 1239
all 1240
= 1233 217
imp 1237 1242
imp 532 1243
all 1244
all 1245
+ 54 96
= 1247 8
+ 1232 546
= 1249 217
imp 1248 1250
imp 532 1251
all 1252
all 1253
all 1254
spec 562 54 575
spec 1255 54 1256
spec 1246 54 1257
spec 1241 374 1258
spec 1236 111 1259
mp 513 1260 581
= 1230 0
s 512
= 1263 147
refl 1263
law 1265
subst 1264 512 54 581 1266
addS 54 1
law 1268
subst 1262 1263 374 1267 1269
mp 1231 1261 1270
mp 1186 1229 1271
mp 1141 1184 1272
mp 1096 1139 1273
mp 1026 1094 1274
= 230 1023
= 233 1019
+ 388 1030
= 236 1278
= 238 0
+ 1278 0
= 305 1281
imp 1280 1282
imp 1279 1283
= 245 8
= 322 0
= 323 11
imp 1286 1287
imp 1285 1288
all 1289
= 256 8
+ 256 20
= 1292 11
imp 187 1293
imp 1291 1294
all 1295
all 1296
spec 194 233 286
spec 1297 230 1298
spec 1290 1019 1299
spec 1284 1023 1300
= 236 0
+ 54 111
= 563 0
+ 51 394
+ 373 1
+ 389 1306
+ 199 1307
+ 388 1308
+ 51 1309
+ 1305 1310
+ 394 1309
= 1312 1018
+ 401 1
+ 390 1314
+ 389 1315
+ 199 1316
+ 410 1317
= 1318 1030
+ 51 410
+ 51 1317
+ 1320 1321
= 1322 1036
imp 1319 1323
imp 767 1324
+ 424 1
+ 406 1326
+ 390 1327
+ 389 1328
+ 433 1329
= 1330 8
+ 51 433
+ 51 1329
+ 1332 1333
= 1334 793
imp 1331 1335
imp 767 1336
all 1337
+ 445 1
+ 429 1339
+ 406 1340
+ 390 1341
+ 454 1342
= 1343 8
+ 51 454
+ 51 1342
+ 1345 1346
= 1347 217
imp 1344 1348
imp 798 1349
all 1350
all 1351
* 1 265
+ 1353 54
+ 450 1354
+ 429 1355
+ 406 1356
+ 1357 96
= 1358 8
+ 51 1357
+ 1360 546
= 1361 217
imp 1359 1362
imp 798 1363
all 1364
all 1365
all 1366
spec 834 394 835
spec 1367 1309 1368
spec 1352 1 1369
spec 1338 1018 1370
spec 1325 0 1371
mp 767 1372 841
+ 393 1308
= 1374 1017
+ 409 1316
= 1376 1029
+ 51 1316
+ 517 1378
= 1379 1099
imp 1377 1380
imp 767 1381
+ 432 1328
= 1383 8
+ 51 1328
+ 526 1385
= 1386 793
imp 1384 1387
imp 767 1388
all 1389
+ 453 1341
= 1391 8
+ 51 1341
+ 536 1393
= 1394 217
imp 1392 1395
imp 798 1396
all 1397
all 1398
+ 1356 96
= 1400 8
+ 51 1356
+ 1402 546
= 1403 217
imp 1401 1404
imp 798 1405
all 1406
all 1407
all 1408
spec 834 393 835
spec 1409 1308 1410
spec 1399 1 1411
spec 1390 1017 1412
spec 1382 8 1413
mp 767 1414 841
+ 392 1307
= 1416 1016
+ 408 1315
= 1418 1028
+ 51 1315
+ 588 1420
= 1421 1144
imp 1419 1422
imp 767 1423
+ 431 1327
= 1425 8
+ 51 1327
+ 597 1427
= 1428 793
imp 1426 1429
imp 767 1430
all 1431
+ 452 1340
= 1433 8
+ 51 1340
+ 606 1435
= 1436 217
imp 1434 1437
imp 798 1438
all 1439
all 1440
+ 1355 96
= 1442 8
+ 51 1355
+ 1444 546
= 1445 217
imp 1443 1446
imp 798 1447
all 1448
all 1449
all 1450
spec 834 392 835
spec 1451 1307 1452
spec 1441 1 1453
spec 1432 1016 1454
spec 1424 20 1455
mp 767 1456 841
+ 391 1306
= 1458 1015
+ 407 1314
= 1460 1027
+ 51 1314
+ 634 1462
= 1463 1189
imp 1461 1464
imp 767 1465
+ 430 1326
= 1467 8
+ 51 1326
+ 643 1469
= 1470 793
imp 1468 1471
imp 767 1472
all 1473
+ 451 1339
= 1475 8
+ 51 1339
+ 652 1477
= 1478 217
imp 1476 1479
imp 798 1480
all 1481
all 1482
+ 1354 96
= 1484 8
+ 51 1354
+ 1486 546
= 1487 217
imp 1485 1488
imp 798 1489
all 1490
all 1491
all 1492
spec 834 391 835
spec 1493 1306 1494
spec 1483 1 1495
spec 1474 1015 1496
spec 1466 96 1497
mp 767 1498 841
+ 55 1
+ 678 1500
= 1501 1232
imp 513 1502
imp 400 1503
= 512 8
= 1501 439
imp 1505 1506
imp 400 1507
all 1508
= 1501 217
imp 1505 1510
imp 444 1511
all 1512
all 1513
+ 678 473
= 1515 217
imp 1248 1516
imp 444 1517
all 1518
all 1519
all 1520
spec 489 54 502
spec 1521 1 1522
spec 1514 54 1523
spec 1509 54 1524
spec 1504 111 1525
mp 400 1526 508
mp 513 1527 581
mp 1459 1499 1528
mp 1417 1457 1529
mp 1375 1415 1530
mp 1313 1373 1531
= 111 1310
= 54 1305
+ 388 410
= 54 1535
= 207 0
+ 1535 0
= 563 1538
imp 1537 1539
imp 1536 1540
= 54 8
= 206 0
+ 54 206
= 1544 11
imp 1543 1545
imp 1542 1546
all 1547
+ 54 20
= 1549 11
imp 187 1550
imp 1542 1551
all 1552
all 1553
spec 194 54 286
spec 1554 111 1555
spec 1548 1305 1556
spec 1541 1310 1557
= 54 394
= 54 0
+ 388 0
= 54 1561
imp 1560 1562
spec 204 0 286
spec 203 54 1564
spec 1563 394 1565
= 54 393
= 54 200
imp 1560 1568
+ 389 0
= 8 1570
imp 88 1571
all 1572
spec 204 8 286
spec 1573 54 1574
spec 1569 393 1575
= 54 392
= 54 1570
imp 1560 1578
+ 390 0
= 8 1580
imp 88 1581
all 1582
spec 204 20 286
spec 1583 54 1584
spec 1579 392 1585
= 54 391
= 54 1580
imp 1560 1588
+ 406 0
= 8 1590
imp 88 1591
all 1592
spec 204 96 286
spec 1593 54 1594
spec 1589 391 1595
= 54 54
= 54 1590
imp 1560 1598
+ 429 0
= 8 1600
imp 88 1601
all 1602
spec 204 111 286
spec 1603 54 1604
spec 1599 54 1605
refl 54
law 1607
mp 1597 1606 1608
mp 1587 1596 1609
mp 1577 1586 1610
mp 1567 1576 1611
mp 1559 1566 1612
mp 1534 1558 1613
+ 388 1317
= 0 1615
= 1615 0
+ 1 111
spec 6 111 286
+ 1 1309
+ 1 1317
= 1621 5
= 1317 0
+ 1 1308
+ 1 1316
= 1625 5
= 1316 0
+ 1 1307
+ 1 1315
= 1629 5
= 1315 0
+ 1 1306
+ 1 1314
= 1633 5
= 1314 0
+ 111 1
add0 111
law 1637
= 1314 2
spec 56 111 286
refl 1306
law 1641
subst 1639 373 111 1640 1642
subst 1635 1636 111 1638 1643
refl 1632
law 1645
subst 1634 1306 111 1644 1646
+ 0 1314
= 1315 1648
spec 52 96 286
refl 1307
law 1651
subst 1649 389 1 1650 1652
subst 1631 1632 1618 1647 1653
subst 1631 1618 111 1619 1654
refl 1628
law 1656
subst 1630 1307 111 1655 1657
+ 0 1315
= 1316 1659
spec 52 20 286
refl 1308
law 1662
subst 1660 199 1 1661 1663
subst 1627 1628 1618 1658 1664
subst 1627 1618 111 1619 1665
refl 1624
law 1667
subst 1626 1308 111 1666 1668
+ 0 1316
= 1317 1670
spec 52 8 286
refl 1309
law 1673
subst 1671 388 1 1672 1674
subst 1623 1624 1618 1669 1675
subst 1623 1618 111 1619 1676
refl 1620
law 1678
subst 1622 1309 111 1677 1679
+ 0 1317
= 1615 1681
spec 52 0 286
refl 1310
law 1684
subst 1682 51 1 1683 1685
subst 1617 1620 1618 1680 1686
subst 1617 1618 111 1619 1687
subst 1616 1310 111 1688 1685
mp 1533 1614 1689
subst 1304 1311 1019 1532 1690
spec 197 111 286
subst 1302 1303 1019 1691 1692
mp 1277 1301 1693
+ 388 1021
+ 51 1695
+ 199 759
+ 370 1697
+ 51 1698
+ 1696 1699
+ 1695 1698
= 1701 1022
+ 199 1032
+ 389 771
+ 371 1704
+ 1703 1705
= 1706 1033
+ 51 1703
+ 51 1705
+ 1708 1709
= 1710 1037
imp 1707 1711
imp 767 1712
+ 389 1047
+ 390 785
+ 372 1715
+ 1714 1716
= 1717 8
+ 51 1714
+ 51 1716
+ 1719 1720
= 1721 793
imp 1718 1722
imp 767 1723
all 1724
+ 390 1063
+ 406 802
+ 373 1727
+ 1726 1728
= 1729 8
+ 51 1726
+ 51 1728
+ 1731 1732
= 1733 217
imp 1730 1734
imp 798 1735
all 1736
all 1737
+ 445 1354
+ 429 1739
+ 406 1740
+ 1741 96
= 1742 8
+ 51 1741
+ 1744 546
= 1745 217
imp 1743 1746
imp 798 1747
all 1748
all 1749
all 1750
spec 834 1695 835
spec 1751 1698 1752
spec 1738 1 1753
spec 1725 1022 1754
spec 1713 0 1755
mp 767 1756 841
+ 1021 1697
= 1758 1021
+ 1032 1704
= 1760 1032
+ 51 1032
+ 55 1704
+ 1762 1763
= 1764 1100
imp 1761 1765
imp 400 1766
+ 1047 1715
= 1768 8
+ 51 1047
+ 55 1715
+ 1770 1771
= 1772 439
imp 1769 1773
imp 400 1774
all 1775
+ 1063 1727
= 1777 8
+ 51 1063
+ 55 1727
+ 1779 1780
= 1781 217
imp 1778 1782
imp 444 1783
all 1784
all 1785
+ 1740 96
= 1787 8
+ 51 1740
+ 1789 473
= 1790 217
imp 1788 1791
imp 444 1792
all 1793
all 1794
all 1795
spec 489 1021 502
spec 1796 1697 1797
spec 1786 54 1798
spec 1776 1021 1799
spec 1767 8 1800
mp 400 1801 508
+ 1020 759
= 1803 1020
+ 1031 771
= 1805 1031
+ 51 771
+ 1145 1807
= 1808 1145
imp 1806 1809
imp 767 1810
+ 1046 785
= 1812 8
+ 51 785
+ 1153 1814
= 1815 793
imp 1813 1816
imp 767 1817
all 1818
+ 1062 802
= 1820 8
+ 51 802
+ 1162 1822
= 1823 217
imp 1821 1824
imp 798 1825
all 1826
all 1827
+ 1739 96
= 1829 8
+ 51 1739
+ 1831 546
= 1832 217
imp 1830 1833
imp 798 1834
all 1835
all 1836
all 1837
spec 834 1020 835
spec 1838 759 1839
spec 1828 1 1840
spec 1819 1020 1841
spec 1811 20 1842
mp 767 1843 841
+ 391 758
= 1845 391
+ 407 770
= 1847 407
+ 1190 935
= 1849 1190
imp 1848 1850
imp 513 1851
+ 430 784
= 1853 8
+ 1198 942
= 1855 439
imp 1854 1856
imp 513 1857
all 1858
+ 451 801
= 1860 8
+ 1207 950
= 1862 217
imp 1861 1863
imp 532 1864
all 1865
all 1866
+ 55 1354
+ 1868 546
= 1869 217
imp 1485 1870
imp 532 1871
all 1872
all 1873
all 1874
spec 562 391 575
spec 1875 758 1876
spec 1867 54 1877
spec 1859 391 1878
spec 1852 96 1879
mp 513 1880 581
+ 678 963
= 1882 678
imp 513 1883
imp 767 1884
= 1882 793
imp 1505 1886
imp 767 1887
all 1888
= 1882 217
imp 1505 1890
imp 798 1891
all 1892
all 1893
+ 678 546
= 1895 217
imp 1248 1896
imp 798 1897
all 1898
all 1899
all 1900
spec 834 54 835
spec 1901 1 1902
spec 1894 1 1903
spec 1889 54 1904
spec 1885 111 1905
mp 767 1906 841
mp 513 1907 581
mp 1846 1881 1908
mp 1804 1844 1909
mp 1759 1802 1910
mp 1702 1757 1911
= 8 1699
= 229 1696
+ 388 1703
= 233 1915
+ 1915 0
= 238 1917
imp 187 1918
imp 1916 1919
= 236 8
= 322 11
imp 992 1922
imp 1921 1923
all 1924
= 254 11
imp 187 1926
imp 1285 1927
all 1928
all 1929
spec 194 229 286
spec 1930 8 1931
spec 1925 1696 1932
spec 1920 1699 1933
= 233 0
= 1303 0
+ 372 758
+ 199 1937
+ 388 1938
+ 51 1939
+ 1305 1940
+ 394 1939
= 1942 1695
+ 373 770
+ 389 1944
+ 199 1945
+ 410 1946
= 1947 1703
+ 51 1946
+ 1320 1949
= 1950 1708
imp 1948 1951
imp 767 1952
+ 401 784
+ 390 1954
+ 389 1955
+ 433 1956
= 1957 8
+ 51 1956
+ 1332 1959
= 1960 793
imp 1958 1961
imp 767 1962
all 1963
+ 424 801
+ 406 1965
+ 390 1966
+ 454 1967
= 1968 8
+ 51 1967
+ 1345 1970
= 1971 217
imp 1969 1972
imp 798 1973
all 1974
all 1975
spec 1367 1939 1368
spec 1976 1 1977
spec 1964 1695 1978
spec 1953 0 1979
mp 767 1980 841
+ 393 1938
= 1982 1021
+ 409 1945
= 1984 1032
+ 51 1945
+ 517 1986
= 1987 1762
imp 1985 1988
imp 767 1989
+ 432 1955
= 1991 8
+ 51 1955
+ 526 1993
= 1994 793
imp 1992 1995
imp 767 1996
all 1997
+ 453 1966
= 1999 8
+ 51 1966
+ 536 2001
= 2002 217
imp 2000 2003
imp 798 2004
all 2005
all 2006
spec 1409 1938 1410
spec 2007 1 2008
spec 1998 1021 2009
spec 1990 8 2010
mp 767 2011 841
+ 392 1937
= 2013 1020
+ 408 1944
= 2015 1031
+ 51 1944
+ 588 2017
= 2018 1145
imp 2016 2019
imp 767 2020
+ 431 1954
= 2022 8
+ 51 1954
+ 597 2024
= 2025 793
imp 2023 2026
imp 767 2027
all 2028
+ 452 1965
= 2030 8
+ 51 1965
+ 606 2032
= 2033 217
imp 2031 2034
imp 798 2035
all 2036
all 2037
spec 1451 1937 1452
spec 2038 1 2039
spec 2029 1020 2040
spec 2021 20 2041
mp 767 2042 841
+ 55 770
+ 634 2044
= 2045 1190
imp 1848 2046
imp 400 2047
+ 55 784
+ 643 2049
= 2050 439
imp 1854 2051
imp 400 2052
all 2053
+ 55 801
+ 652 2055
= 2056 217
imp 1861 2057
imp 444 2058
all 2059
all 2060
+ 1486 473
= 2062 217
imp 1485 2063
imp 444 2064
all 2065
all 2066
all 2067
spec 489 391 502
spec 2068 758 2069
spec 2061 54 2070
spec 2054 391 2071
spec 2048 96 2072
mp 400 2073 508
mp 1846 2074 1908
mp 2014 2043 2075
mp 1983 2012 2076
mp 1943 1981 2077
= 96 1940
= 1303 1538
imp 998 2080
imp 1536 2081
= 563 11
imp 1537 2083
imp 1542 2084
all 2085
spec 1554 96 1555
spec 2086 1305 2087
spec 2082 1940 2088
mp 1534 2089 1613
+ 388 1946
= 0 2091
= 2091 0
+ 1 96
spec 6 96 286
+ 1 1939
+ 1 1946
= 2097 5
= 1946 0
+ 1 1938
+ 1 1945
= 2101 5
= 1945 0
+ 1 1937
+ 1 1944
= 2105 5
= 1944 0
+ 96 1
add0 96
law 2109
+ 96 758
+ 111 770
= 2112 112
= 770 0
add0 1
law 2115
= 770 2
spec 52 111 286
refl 758
law 2119
subst 2117 390 1 2118 2120
subst 2114 766 1 2116 2121
refl 2111
law 2123
subst 2113 758 1 2122 2124
+ 0 770
= 1944 2126
spec 56 96 286
refl 1937
law 2129
subst 2127 372 96 2128 2130
subst 2107 2111 2108 2125 2131
subst 2107 2108 96 2110 2132
refl 2104
law 2134
subst 2106 1937 96 2133 2135
+ 0 1944
= 1945 2137
refl 1938
law 2139
subst 2138 199 1 1661 2140
subst 2103 2104 2094 2136 2141
subst 2103 2094 96 2095 2142
refl 2100
law 2144
subst 2102 1938 96 2143 2145
+ 0 1945
= 1946 2147
refl 1939
law 2149
subst 2148 388 1 1672 2150
subst 2099 2100 2094 2146 2151
subst 2099 2094 96 2095 2152
refl 2096
law 2154
subst 2098 1939 96 2153 2155
+ 0 1946
= 2091 2157
refl 1940
law 2159
subst 2158 51 1 1683 2160
subst 2093 2096 2094 2156 2161
subst 2093 2094 96 2095 2162
subst 2092 1940 96 2163 2160
mp 2079 2090 2164
subst 1936 1941 1696 2078 2165
spec 197 96 286
subst 1935 1247 1696 2166 2167
mp 1914 1934 2168
+ 388 1705
= 0 2170
= 2170 0
+ 1 8
spec 6 8 286
+ 1 1698
+ 1 1705
= 2176 5
= 1705 0
+ 8 1
add0 8
law 2180
+ 8 1697
+ 20 1704
= 2183 28
= 1704 0
+ 1 759
+ 1 771
= 2187 5
= 771 0
+ 1 758
+ 1 770
= 2191 5
refl 2190
law 2193
subst 2192 758 1 2122 2194
= 771 2126
refl 759
law 2197
subst 2196 389 1 1650 2198
subst 2189 2190 766 2195 2199
subst 2189 766 1 2116 2200
refl 2186
law 2202
subst 2188 759 1 2201 2203
+ 0 771
= 1704 2205
refl 1697
law 2207
subst 2206 199 1 1661 2208
subst 2185 2186 766 2204 2209
subst 2185 766 1 2116 2210
refl 2182
law 2212
subst 2184 1697 1 2211 2213
+ 0 1704
= 1705 2215
spec 56 8 286
refl 1698
law 2218
subst 2216 370 8 2217 2219
subst 2178 2182 2179 2214 2220
subst 2178 2179 8 2181 2221
refl 2175
law 2223
subst 2177 1698 8 2222 2224
+ 0 1705
= 2170 2226
refl 1699
law 2228
subst 2227 51 1 1683 2229
subst 2172 2175 2173 2225 2230
subst 2172 2173 8 2174 2231
subst 2171 1699 8 2232 2229
mp 1913 2169 2233
subst 1280 1700 1023 1912 2234
mp 1276 1694 2235
subst 1014 1024 757 1275 2236
mp 989 1013 2237
+ 388 773
= 0 2239
= 2239 0
+ 1 20
spec 6 20 286
+ 1 761
+ 1 773
= 2245 5
= 773 0
+ 1 760
+ 1 772
= 2249 5
= 772 0
+ 20 1
add0 20
law 2253
+ 20 759
+ 96 771
= 2256 97
refl 2255
law 2258
subst 2257 759 1 2201 2259
= 772 2205
spec 56 20 286
refl 760
law 2263
subst 2261 371 20 2262 2264
subst 2251 2255 2252 2260 2265
subst 2251 2252 20 2254 2266
refl 2248
law 2268
subst 2250 760 20 2267 2269
+ 0 772
= 773 2271
refl 761
law 2273
subst 2272 388 1 1672 2274
subst 2247 2248 2242 2270 2275
subst 2247 2242 20 2243 2276
refl 2244
law 2278
subst 2246 761 20 2277 2279
+ 0 773
= 2239 2281
refl 762
law 2283
subst 2282 51 1 1683 2284
subst 2241 2244 2242 2280 2285
subst 2241 2242 20 2243 2286
subst 2240 762 20 2287 2284
mp 988 2238 2288
subst 754 763 387 987 2289
mp 726 753 2290
+ 54 8
= 2292 0
+ 388 1697
+ 55 2294
+ 1305 2295
+ 394 2294
= 2297 394
+ 199 1704
+ 410 2299
= 2300 410
+ 55 2299
+ 1320 2302
= 2303 418
imp 2301 2304
imp 400 2305
+ 389 1715
+ 433 2307
= 2308 8
+ 55 2307
+ 1332 2310
= 2311 439
imp 2309 2312
imp 400 2313
all 2314
+ 390 1727
+ 454 2316
= 2317 8
+ 55 2316
+ 1345 2319
= 2320 217
imp 2318 2321
imp 444 2322
all 2323
all 2324
+ 1360 473
= 2326 217
imp 1359 2327
imp 444 2328
all 2329
all 2330
all 2331
spec 489 394 502
spec 2332 2294 2333
spec 2325 54 2334
spec 2315 394 2335
spec 2306 0 2336
mp 400 2337 508
+ 393 1697
= 2339 393
+ 409 1704
= 2341 409
+ 51 1704
+ 517 2343
= 2344 517
imp 2342 2345
imp 767 2346
+ 432 1715
= 2348 8
+ 51 1715
+ 526 2350
= 2351 793
imp 2349 2352
imp 767 2353
all 2354
+ 453 1727
= 2356 8
+ 51 1727
+ 536 2358
= 2359 217
imp 2357 2360
imp 798 2361
all 2362
all 2363
spec 1409 1697 1410
spec 2364 1 2365
spec 2355 393 2366
spec 2347 8 2367
mp 767 2368 841
+ 392 759
= 2370 392
+ 408 771
= 2372 408
+ 588 1807
= 2374 588
imp 2373 2375
imp 767 2376
+ 431 785
= 2378 8
+ 597 1814
= 2380 793
imp 2379 2381
imp 767 2382
all 2383
+ 452 802
= 2385 8
+ 606 1822
= 2387 217
imp 2386 2388
imp 798 2389
all 2390
all 2391
spec 1451 759 1452
spec 2392 1 2393
spec 2384 392 2394
spec 2377 20 2395
mp 767 2396 841
+ 634 935
= 2398 634
imp 1848 2399
imp 767 2400
+ 643 942
= 2402 793
imp 1854 2403
imp 767 2404
all 2405
+ 652 950
= 2407 217
imp 1861 2408
imp 798 2409
all 2410
all 2411
spec 1493 758 1494
spec 2412 1 2413
spec 2406 391 2414
spec 2401 96 2415
mp 767 2416 841
mp 1846 2417 1908
mp 2371 2397 2418
mp 2340 2369 2419
mp 2298 2338 2420
= 0 2295
= 2292 1538
imp 88 2423
imp 1536 2424
spec 1554 0 1555
spec 1553 1305 2426
spec 2425 2295 2427
mp 1534 2428 1613
+ 370 2299
= 0 2430
= 2430 0
add0 0
law 2433
+ 0 2294
+ 8 2299
= 2436 11
= 2299 0
+ 1 1697
+ 1 1704
= 2440 5
refl 2439
law 2442
subst 2441 1697 1 2211 2443
= 2299 2215
refl 2294
law 2446
subst 2445 388 1 1672 2447
subst 2438 2439 766 2444 2448
subst 2438 766 1 2116 2449
refl 2435
law 2451
subst 2437 2294 1 2450 2452
+ 0 2299
= 2430 2454
spec 56 0 286
refl 2295
law 2457
subst 2455 55 0 2456 2458
subst 2432 2435 2 2453 2459
subst 2432 2 0 2434 2460
subst 2431 2295 0 2461 2458
mp 2422 2429 2462
subst 2293 2296 395 2421 2463
spec 197 0 286
subst 729 196 395 2464 2465
mp 725 2291 2466
subst 382 396 380 724 2467
refl 360
law 2469
subst 381 360 380 2468 2470
+ 51 2294
+ 380 2472
+ 379 2294
= 2474 379
+ 415 2299
= 2476 415
+ 51 2299
+ 420 2478
= 2479 420
imp 2477 2480
imp 513 2481
+ 424 375
+ 401 2483
+ 373 2484
+ 372 2485
+ 2486 2307
= 2487 8
+ 55 2486
+ 51 2307
+ 2489 2490
= 2491 439
imp 2488 2492
imp 513 2493
all 2494
+ 445 375
+ 424 2496
+ 401 2497
+ 373 2498
+ 2499 2316
= 2500 8
+ 55 2499
+ 51 2316
+ 2502 2503
= 2504 217
imp 2501 2505
imp 532 2506
all 2507
all 2508
+ 465 375
+ 445 2510
+ 424 2511
+ 401 2512
+ 2513 96
= 2514 8
+ 55 2513
+ 2516 546
= 2517 217
imp 2515 2518
imp 532 2519
all 2520
all 2521
all 2522
spec 562 379 575
spec 2523 2294 2524
spec 2509 54 2525
spec 2495 379 2526
spec 2482 0 2527
mp 513 2528 581
+ 378 1697
= 2530 378
+ 414 1704
= 2532 414
+ 519 2343
= 2534 519
imp 2533 2535
imp 513 2536
+ 2485 1715
= 2538 8
+ 55 2485
+ 2540 2350
= 2541 439
imp 2539 2542
imp 513 2543
all 2544
+ 2498 1727
= 2546 8
+ 55 2498
+ 2548 2358
= 2549 217
imp 2547 2550
imp 532 2551
all 2552
all 2553
+ 2512 96
= 2555 8
+ 55 2512
+ 2557 546
= 2558 217
imp 2556 2559
imp 532 2560
all 2561
all 2562
all 2563
spec 562 378 575
spec 2564 1697 2565
spec 2554 54 2566
spec 2545 378 2567
spec 2537 8 2568
mp 513 2569 581
+ 377 759
= 2571 377
+ 413 771
= 2573 413
+ 590 1807
= 2575 590
imp 2574 2576
imp 513 2577
+ 2484 785
= 2579 8
+ 55 2484
+ 2581 1814
= 2582 439
imp 2580 2583
imp 513 2584
all 2585
+ 2497 802
= 2587 8
+ 55 2497
+ 2589 1822
= 2590 217
imp 2588 2591
imp 532 2592
all 2593
all 2594
+ 2511 96
= 2596 8
+ 55 2511
+ 2598 546
= 2599 217
imp 2597 2600
imp 532 2601
all 2602
all 2603
all 2604
spec 562 377 575
spec 2605 759 2606
spec 2595 54 2607
spec 2586 377 2608
spec 2578 20 2609
mp 513 2610 581
+ 376 758
= 2612 376
+ 412 770
= 2614 412
+ 636 935
= 2616 636
imp 2615 2617
imp 513 2618
+ 2483 784
= 2620 8
+ 55 2483
+ 2622 942
= 2623 439
imp 2621 2624
imp 513 2625
all 2626
+ 2496 801
= 2628 8
+ 55 2496
+ 2630 950
= 2631 217
imp 2629 2632
imp 532 2633
all 2634
all 2635
+ 2510 96
= 2637 8
+ 55 2510
+ 2639 546
= 2640 217
imp 2638 2641
imp 532 2642
all 2643
all 2644
all 2645
spec 562 376 575
spec 2646 758 2647
spec 2636 54 2648
spec 2627 376 2649
spec 2619 96 2650
mp 513 2651 581
+ 375 1
= 2653 375
+ 680 963
= 2655 680
imp 2654 2656
imp 513 2657
= 2653 8
= 2655 439
imp 2659 2660
imp 513 2661
all 2662
= 2655 217
imp 2659 2664
imp 532 2665
all 2666
all 2667
+ 375 96
= 2669 8
+ 680 546
= 2671 217
imp 2670 2672
imp 532 2673
all 2674
all 2675
all 2676
spec 562 375 575
spec 2677 1 2678
spec 2668 54 2679
spec 2663 375 2680
spec 2658 111 2681
mp 513 2682 581
spec 3 375 286
mp 2654 2683 2684
mp 2613 2652 2685
mp 2572 2611 2686
mp 2531 2570 2687
mp 2475 2529 2688
= 1 2472
= 361 380
+ 370 415
= 295 2692
= 1 0
+ 2692 0
= 368 2695
imp 2694 2696
imp 2693 2697
= 320 8
+ 320 1
= 2700 11
imp 2694 2701
imp 2699 2702
all 2703
= 345 8
+ 345 20
= 2706 11
imp 187 2707
imp 2705 2708
all 2709
all 2710
spec 194 361 286
spec 2711 1 2712
spec 2704 380 2713
spec 2698 2472 2714
= 295 0
+ 54 303
+ 54 294
= 2718 0
+ 55 386
+ 1305 2720
+ 394 386
= 2722 379
+ 410 405
= 2724 415
+ 55 405
+ 1320 2726
= 2727 420
imp 2725 2728
imp 400 2729
+ 433 428
= 2731 8
+ 55 428
+ 1332 2733
= 2734 439
imp 2732 2735
imp 400 2736
all 2737
+ 454 449
= 2739 8
+ 55 449
+ 1345 2741
= 2742 217
imp 2740 2743
imp 444 2744
all 2745
all 2746
spec 2332 386 2333
spec 2747 54 2748
spec 2738 379 2749
spec 2730 0 2750
mp 400 2751 508
+ 393 385
= 2753 378
+ 409 404
= 2755 414
+ 517 516
= 2757 519
imp 2756 2758
imp 400 2759
+ 432 427
= 2761 8
+ 526 525
= 2763 439
imp 2762 2764
imp 400 2765
all 2766
+ 453 448
= 2768 8
+ 536 535
= 2770 217
imp 2769 2771
imp 444 2772
all 2773
all 2774
+ 1402 473
= 2776 217
imp 1401 2777
imp 444 2778
all 2779
all 2780
all 2781
spec 489 393 502
spec 2782 385 2783
spec 2775 54 2784
spec 2767 378 2785
spec 2760 8 2786
mp 400 2787 508
+ 392 384
= 2789 377
+ 408 403
= 2791 413
+ 588 587
= 2793 590
imp 2792 2794
imp 400 2795
+ 431 426
= 2797 8
+ 597 596
= 2799 439
imp 2798 2800
imp 400 2801
all 2802
+ 452 447
= 2804 8
+ 606 605
= 2806 217
imp 2805 2807
imp 444 2808
all 2809
all 2810
+ 1444 473
= 2812 217
imp 1443 2813
imp 444 2814
all 2815
all 2816
all 2817
spec 489 392 502
spec 2818 384 2819
spec 2811 54 2820
spec 2803 377 2821
spec 2796 20 2822
mp 400 2823 508
+ 391 383
= 2825 376
+ 407 402
= 2827 412
+ 634 633
= 2829 636
imp 2828 2830
imp 400 2831
+ 430 425
= 2833 8
+ 643 642
= 2835 439
imp 2834 2836
imp 400 2837
all 2838
+ 451 446
= 2840 8
+ 652 651
= 2842 217
imp 2841 2843
imp 444 2844
all 2845
all 2846
spec 2068 383 2069
spec 2847 54 2848
spec 2839 376 2849
spec 2832 96 2850
mp 400 2851 508
+ 54 374
= 2853 375
+ 678 677
= 2855 680
imp 2854 2856
imp 400 2857
= 2853 8
= 2855 439
imp 2859 2860
imp 400 2861
all 2862
= 2855 217
imp 2859 2864
imp 444 2865
all 2866
all 2867
spec 1521 374 1522
spec 2868 54 2869
spec 2863 375 2870
spec 2858 111 2871
mp 400 2872 508
= 2853 0
+ 0 54
= 196 2875
spec 18 54 286
spec 2876 374 2877
subst 2874 675 375 719 2878
mp 2854 2873 2879
mp 2826 2852 2880
mp 2790 2824 2881
mp 2754 2788 2882
mp 2723 2752 2883
= 303 2720
= 294 0
= 2718 1538
imp 2886 2887
imp 1536 2888
= 319 0
+ 54 319
= 2891 11
imp 2890 2892
imp 1542 2893
all 2894
spec 1554 303 1555
spec 2895 1305 2896
spec 2889 2720 2897
mp 1534 2898 1613
+ 388 385
+ 55 2900
+ 2901 1699
+ 2900 1698
= 2903 386
+ 199 404
+ 2905 1705
= 2906 405
+ 55 2905
+ 2908 1709
= 2909 2726
imp 2907 2910
imp 513 2911
+ 389 427
+ 2913 1716
= 2914 8
+ 55 2913
+ 2916 1720
= 2917 439
imp 2915 2918
imp 513 2919
all 2920
+ 390 448
+ 2922 1728
= 2923 8
+ 55 2922
+ 2925 1732
= 2926 217
imp 2924 2927
imp 532 2928
all 2929
all 2930
+ 406 468
+ 2932 96
= 2933 8
+ 55 2932
+ 2935 546
= 2936 217
imp 2934 2937
imp 532 2938
all 2939
all 2940
all 2941
spec 562 2900 575
spec 2942 1698 2943
spec 2931 54 2944
spec 2921 386 2945
spec 2912 0 2946
mp 513 2947 581
+ 385 1697
= 2949 385
+ 404 1704
= 2951 404
+ 51 404
+ 2953 1763
= 2954 516
imp 2952 2955
imp 400 2956
+ 427 1715
= 2958 8
+ 51 427
+ 2960 1771
= 2961 439
imp 2959 2962
imp 400 2963
all 2964
+ 448 1727
= 2966 8
+ 51 448
+ 2968 1780
= 2969 217
imp 2967 2970
imp 444 2971
all 2972
all 2973
+ 51 468
+ 2975 473
= 2976 217
imp 544 2977
imp 444 2978
all 2979
all 2980
all 2981
spec 489 385 502
spec 2982 1697 2983
spec 2974 54 2984
spec 2965 385 2985
spec 2957 8 2986
mp 400 2987 508
+ 587 1807
= 2989 587
imp 891 2990
imp 513 2991
+ 596 1814
= 2993 439
imp 899 2994
imp 513 2995
all 2996
+ 605 1822
= 2998 217
imp 908 2999
imp 532 3000
all 3001
all 3002
spec 622 759 623
spec 3003 54 3004
spec 2997 384 3005
spec 2992 20 3006
mp 513 3007 581
mp 889 3008 984
mp 2950 2988 3009
mp 2904 2948 3010
= 302 2901
+ 370 2905
= 293 3013
+ 3013 0
= 294 3015
imp 187 3016
imp 3014 3017
= 318 8
= 319 11
imp 992 3020
imp 3019 3021
all 3022
= 343 8
+ 343 20
= 3025 11
imp 187 3026
imp 3024 3027
all 3028
all 3029
spec 194 302 286
spec 3030 8 3031
spec 3023 2901 3032
spec 3018 1699 3033
= 293 0
+ 372 1015
+ 371 3036
+ 388 3037
+ 51 3038
+ 3039 395
+ 3038 394
= 3041 2900
+ 373 1027
+ 372 3043
+ 199 3044
+ 3045 410
= 3046 2905
+ 51 3045
+ 3048 418
= 3049 2908
imp 3047 3050
imp 400 3051
+ 401 1042
+ 373 3053
+ 389 3054
+ 3055 433
= 3056 8
+ 51 3055
+ 3058 437
= 3059 439
imp 3057 3060
imp 400 3061
all 3062
+ 424 1058
+ 401 3064
+ 390 3065
+ 3066 454
= 3067 8
+ 51 3066
+ 3069 458
= 3070 217
imp 3068 3071
imp 444 3072
all 3073
all 3074
+ 445 1075
+ 424 3076
+ 406 3077
+ 3078 96
= 3079 8
+ 51 3078
+ 3081 473
= 3082 217
imp 3080 3083
imp 444 3084
all 3085
all 3086
all 3087
spec 489 3038 502
spec 3088 394 3089
spec 3075 54 3090
spec 3063 2900 3091
spec 3052 0 3092
mp 400 3093 508
+ 3037 393
= 3095 385
+ 3044 409
= 3097 404
+ 51 3044
+ 3099 517
= 3100 2953
imp 3098 3101
imp 767 3102
+ 3054 432
= 3104 8
+ 51 3054
+ 3106 526
= 3107 793
imp 3105 3108
imp 767 3109
all 3110
+ 3065 453
= 3112 8
+ 51 3065
+ 3114 536
= 3115 217
imp 3113 3116
imp 798 3117
all 3118
all 3119
+ 3077 96
= 3121 8
+ 51 3077
+ 3123 546
= 3124 217
imp 3122 3125
imp 798 3126
all 3127
all 3128
all 3129
spec 834 3037 835
spec 3130 393 3131
spec 3120 1 3132
spec 3111 385 3133
spec 3103 8 3134
mp 767 3135 841
+ 3036 392
= 3137 384
+ 3043 408
= 3139 403
+ 55 3043
+ 3141 588
= 3142 587
imp 3140 3143
imp 513 3144
+ 3053 431
= 3146 8
+ 55 3053
+ 3148 597
= 3149 439
imp 3147 3150
imp 513 3151
all 3152
+ 3064 452
= 3154 8
+ 55 3064
+ 3156 606
= 3157 217
imp 3155 3158
imp 532 3159
all 3160
all 3161
+ 3076 96
= 3163 8
+ 55 3076
+ 3165 546
= 3166 217
imp 3164 3167
imp 532 3168
all 3169
all 3170
all 3171
spec 562 3036 575
spec 3172 392 3173
spec 3162 54 3174
spec 3153 384 3175
spec 3145 20 3176
mp 513 3177 581
+ 55 1027
+ 3179 634
= 3180 633
imp 1188 3181
imp 513 3182
+ 55 1042
+ 3184 643
= 3185 439
imp 1196 3186
imp 513 3187
all 3188
+ 55 1058
+ 3190 652
= 3191 217
imp 1205 3192
imp 532 3193
all 3194
all 3195
+ 55 1075
+ 3197 546
= 3198 217
imp 1215 3199
imp 532 3200
all 3201
all 3202
all 3203
spec 562 1015 575
spec 3204 391 3205
spec 3196 54 3206
spec 3189 383 3207
spec 3183 96 3208
mp 513 3209 581
mp 1186 3210 1271
mp 3138 3178 3211
mp 3096 3136 3212
mp 3042 3094 3213
= 301 3039
+ 388 3045
= 292 3216
+ 3216 0
= 293 3218
imp 729 3219
imp 3217 3220
= 317 8
= 318 11
imp 735 3223
imp 3222 3224
all 3225
= 342 8
+ 342 20
= 3228 11
imp 187 3229
imp 3227 3230
all 3231
all 3232
spec 194 301 286
spec 3233 147 3234
spec 3226 3039 3235
spec 3221 395 3236
= 292 0
+ 371 1020
+ 388 3239
+ 51 3240
+ 3241 1310
+ 3240 1309
= 3243 3038
+ 372 1031
+ 199 3245
+ 3246 1317
= 3247 3045
+ 51 3246
+ 3249 1321
= 3250 3048
imp 3248 3251
imp 767 3252
+ 373 1046
+ 389 3254
+ 3255 1329
= 3256 8
+ 51 3255
+ 3258 1333
= 3259 793
imp 3257 3260
imp 767 3261
all 3262
+ 401 1062
+ 390 3264
+ 3265 1342
= 3266 8
+ 51 3265
+ 3268 1346
= 3269 217
imp 3267 3270
imp 798 3271
all 3272
all 3273
+ 424 1739
+ 406 3275
+ 3276 96
= 3277 8
+ 51 3276
+ 3279 546
= 3280 217
imp 3278 3281
imp 798 3282
all 3283
all 3284
all 3285
spec 834 3240 835
spec 3286 1309 3287
spec 3274 1 3288
spec 3263 3038 3289
spec 3253 0 3290
mp 767 3291 841
+ 3239 1308
= 3293 3037
+ 3245 1316
= 3295 3044
+ 51 3245
+ 3297 1378
= 3298 3099
imp 3296 3299
imp 767 3300
+ 3254 1328
= 3302 8
+ 51 3254
+ 3304 1385
= 3305 793
imp 3303 3306
imp 767 3307
all 3308
+ 3264 1341
= 3310 8
+ 51 3264
+ 3312 1393
= 3313 217
imp 3311 3314
imp 798 3315
all 3316
all 3317
+ 3275 96
= 3319 8
+ 51 3275
+ 3321 546
= 3322 217
imp 3320 3323
imp 798 3324
all 3325
all 3326
all 3327
spec 834 3239 835
spec 3328 1308 3329
spec 3318 1 3330
spec 3309 3037 3331
spec 3301 8 3332
mp 767 3333 841
+ 1020 1307
= 3335 3036
+ 1031 1315
= 3337 3043
+ 55 1031
+ 3339 1420
= 3340 3141
imp 3338 3341
imp 513 3342
+ 1046 1327
= 3344 8
+ 55 1046
+ 3346 1427
= 3347 439
imp 3345 3348
imp 513 3349
all 3350
+ 1062 1340
= 3352 8
+ 55 1062
+ 3354 1435
= 3355 217
imp 3353 3356
imp 532 3357
all 3358
all 3359
+ 55 1739
+ 3361 546
= 3362 217
imp 1830 3363
imp 532 3364
all 3365
all 3366
all 3367
spec 562 1020 575
spec 3368 1307 3369
spec 3360 54 3370
spec 3351 3036 3371
spec 3343 20 3372
mp 513 3373 581
+ 1190 1462
= 3375 3179
imp 1461 3376
imp 513 3377
+ 1198 1469
= 3379 439
imp 1468 3380
imp 513 3381
all 3382
+ 1207 1477
= 3384 217
imp 1476 3385
imp 532 3386
all 3387
all 3388
spec 1875 1306 1876
spec 3389 54 3390
spec 3383 1015 3391
spec 3378 96 3392
mp 513 3393 581
mp 1459 3394 1528
mp 3336 3374 3395
mp 3294 3334 3396
mp 3244 3292 3397
= 232 3241
+ 388 3246
= 235 3400
+ 3400 0
= 292 3402
imp 1537 3403
imp 3401 3404
= 244 8
= 317 11
imp 1543 3407
imp 3406 3408
all 3409
= 341 8
+ 341 20
= 3412 11
imp 187 3413
imp 3411 3414
all 3415
all 3416
spec 194 232 286
spec 3417 111 3418
spec 3410 3241 3419
spec 3405 1310 3420
= 235 0
+ 1696 762
+ 1695 761
= 3424 3240
+ 1703 773
= 3426 3246
+ 1708 777
= 3428 3249
imp 3427 3429
imp 767 3430
+ 1714 787
= 3432 8
+ 1719 791
= 3434 793
imp 3433 3435
imp 767 3436
all 3437
+ 1726 804
= 3439 8
+ 1731 808
= 3441 217
imp 3440 3442
imp 798 3443
all 3444
all 3445
spec 1751 761 1752
spec 3446 1 3447
spec 3438 3240 3448
spec 3431 0 3449
mp 767 3450 841
+ 1021 760
= 3452 3239
+ 1032 772
= 3454 3245
+ 1762 848
= 3456 3297
imp 3455 3457
imp 767 3458
+ 1047 786
= 3460 8
+ 1770 856
= 3462 793
imp 3461 3463
imp 767 3464
all 3465
+ 1063 803
= 3467 8
+ 1779 865
= 3469 217
imp 3468 3470
imp 798 3471
all 3472
all 3473
+ 1789 546
= 3475 217
imp 1788 3476
imp 798 3477
all 3478
all 3479
all 3480
spec 834 1021 835
spec 3481 760 3482
spec 3474 1 3483
spec 3466 3239 3484
spec 3459 8 3485
mp 767 3486 841
+ 1145 893
= 3488 3339
imp 1806 3489
imp 400 3490
+ 1153 901
= 3492 439
imp 1813 3493
imp 400 3494
all 3495
+ 1162 910
= 3497 217
imp 1821 3498
imp 444 3499
all 3500
all 3501
+ 1831 473
= 3503 217
imp 1830 3504
imp 444 3505
all 3506
all 3507
all 3508
spec 489 1020 502
spec 3509 759 3510
spec 3502 54 3511
spec 3496 1020 3512
spec 3491 20 3513
mp 400 3514 508
mp 1804 3515 1909
mp 3453 3487 3516
mp 3425 3451 3517
= 235 1917
imp 992 3519
imp 1916 3520
= 244 11
imp 998 3522
imp 1921 3523
all 3524
spec 1930 20 1931
spec 3525 1696 3526
spec 3521 762 3527
mp 1914 3528 2168
mp 988 3529 2288
subst 3422 3423 3241 3518 3530
mp 3399 3421 3531
mp 1533 3532 1689
subst 3238 3242 3039 3398 3533
mp 3215 3237 3534
mp 725 3535 2466
subst 3035 3040 2901 3214 3536
mp 3012 3034 3537
mp 1913 3538 2233
subst 2886 2902 2720 3011 3539
mp 2885 2899 3540
subst 2719 2721 380 2884 3541
spec 197 303 286
subst 2716 2717 380 3542 3543
mp 2691 2715 3544
= 1 2294
= 1 1561
imp 2694 3547
spec 203 1 1564
spec 3548 2294 3549
= 1 1697
= 1 200
imp 2694 3552
spec 1573 1 1574
spec 3553 1697 3554
= 1 759
= 1 1570
imp 2694 3557
spec 1583 1 1584
spec 3558 759 3559
= 1 758
= 1 1580
imp 2694 3562
spec 1593 1 1594
spec 3563 758 3564
= 1 1
= 1 1590
imp 2694 3567
spec 1603 1 1604
spec 3568 1 3569
refl 1
law 3571
mp 3566 3570 3572
mp 3561 3565 3573
mp 3556 3560 3574
mp 3551 3555 3575
mp 3546 3550 3576
mp 2690 3545 3577
subst 369 2473 380 2689 3578
subst 369 380 360 2471 3579
mp 366 367 3580
intro 3581
mp 316 364 3582
+ 306 0
= 3584 293
imp 3585 83
all 3586
imp 3587 83
+ 324 0
= 3589 318
imp 3590 83
all 3591
imp 3592 83
+ 318 8
= 330 3594
imp 3595 83
all 3596
imp 3597 83
imp 166 3598
imp 3593 3599
+ 742 0
= 3601 343
imp 3602 83
all 3603
imp 3604 83
+ 744 0
+ 343 8
= 3606 3607
imp 3608 83
all 3609
imp 3610 83
imp 92 3611
imp 3605 3612
all 3613
+ 256 207
+ 266 3615
+ 3616 206
+ 3617 0
= 3618 96
imp 3619 83
all 3620
imp 3621 83
+ 3617 20
+ 3623 0
= 3624 119
imp 3625 83
all 3626
imp 3627 83
imp 92 3628
imp 3622 3629
all 3630
all 3631
spec 128 359 286
spec 3632 302 3633
spec 3614 147 3634
spec 3600 8 3635
= 97 9
imp 3637 83
all 3638
imp 3639 83
+ 305 0
= 3641 292
imp 3642 83
all 3643
imp 3644 83
+ 323 0
= 3646 317
imp 3647 83
all 3648
imp 3649 83
= 112 8
imp 3651 83
all 3652
imp 3653 83
+ 317 8
= 3589 3655
imp 3656 83
all 3657
imp 3658 83
imp 3654 3659
imp 3650 3660
+ 741 0
= 3662 342
imp 3663 83
all 3664
imp 3665 83
+ 1004 0
+ 342 8
= 3667 3668
imp 3669 83
all 3670
imp 3671 83
imp 92 3672
imp 3666 3673
all 3674
+ 3616 0
= 3676 96
imp 3677 83
all 3678
imp 3679 83
+ 3616 20
+ 3681 0
= 3682 119
imp 3683 83
all 3684
imp 3685 83
imp 92 3686
imp 3680 3687
all 3688
all 3689
spec 128 358 286
spec 3690 301 3691
spec 3675 20 3692
spec 3661 147 3693
+ 238 0
= 3695 207
imp 3696 83
all 3697
imp 3698 83
+ 236 0
= 3700 235
imp 3701 83
all 3702
imp 3703 83
+ 245 0
= 3705 244
imp 3706 83
all 3707
imp 3708 83
+ 322 0
= 3710 8
imp 3711 83
all 3712
imp 3713 83
+ 244 8
= 3646 3715
imp 3716 83
all 3717
imp 3718 83
imp 3714 3719
imp 3709 3720
+ 256 0
= 3722 341
imp 3723 83
all 3724
imp 3725 83
+ 1292 0
+ 341 8
= 3727 3728
imp 3729 83
all 3730
imp 3731 83
imp 92 3732
imp 3726 3733
all 3734
+ 266 0
= 3736 96
imp 3737 83
all 3738
imp 3739 83
+ 266 20
+ 3741 0
= 3742 119
imp 3743 83
all 3744
imp 3745 83
imp 92 3746
imp 3740 3747
all 3748
all 3749
spec 128 233 286
spec 3750 232 3751
spec 3735 230 3752
spec 3721 111 3753
= 233 232
= 3705 8
imp 3756 83
all 3757
imp 3758 83
imp 1302 3759
spec 94 233 286
spec 3760 232 3761
= 0 235
refl 232
law 3764
subst 3763 232 233 286 3765
mp 3755 3762 3766
mp 3704 3754 3767
imp 1280 3714
spec 94 230 286
spec 3769 111 3770
mp 231 3771 286
mp 3699 3768 3772
mp 3645 3694 3773
= 20 147
imp 992 3654
spec 94 20 286
spec 3776 147 3777
= 0 9
refl 147
law 3780
subst 3779 147 20 286 3781
mp 3775 3778 3782
mp 3640 3774 3783
mp 3588 3636 3784
mp 178 3785 286
mp 312 3583 3786
mp 300 304 3787
intro 3788
mp 289 291 3789
mp 92 288 3790
+ 229 0
= 3792 8
imp 3793 83
all 3794
imp 3795 83
imp 3796 83
imp 3797 283
spec 184 8 286
spec 3798 0 3799
+ 306 8
s 3801
+ 3802 0
= 3803 3801
imp 3804 83
all 3805
imp 3806 83
+ 359 0
spec 143 3808 286
+ 293 130
+ 3810 0
= 3811 3801
imp 3812 83
all 3813
imp 3814 83
= 3803 3810
imp 3816 83
all 3817
imp 3818 83
+ 324 20
s 3820
+ 3821 0
+ 318 229
= 3822 3823
imp 3824 83
all 3825
imp 3826 83
+ 3823 0
= 3828 8
imp 3829 83
all 3830
imp 3831 83
= 3822 8
imp 3833 83
all 3834
imp 3835 83
imp 3832 3836
imp 3827 3837
+ 742 96
s 3839
+ 3840 0
= 3841 20
imp 3842 83
all 3843
imp 3844 83
= 3841 8
imp 3846 83
all 3847
imp 3848 83
imp 92 3849
imp 3845 3850
all 3851
+ 302 9
s 3808
spec 109 3854 286
spec 3852 3853 3855
spec 3838 3808 3856
+ 3854 1
= 3858 3853
spec 3817 1 286
+ 3802 1
= 3861 0
= 0 3810
= 3810 0
+ 370 393
+ 51 3865
+ 2901 3866
+ 2900 3865
= 3868 379
+ 371 409
+ 2905 3870
= 3871 415
+ 51 3870
+ 2908 3873
= 3874 420
imp 3872 3875
imp 513 3876
+ 372 432
+ 2913 3878
= 3879 8
+ 51 3878
+ 2916 3881
= 3882 439
imp 3880 3883
imp 513 3884
all 3885
+ 373 453
+ 2922 3887
= 3888 8
+ 51 3887
+ 2925 3890
= 3891 217
imp 3889 3892
imp 532 3893
all 3894
all 3895
spec 2942 3865 2943
spec 3896 54 3897
spec 3886 379 3898
spec 3877 0 3899
mp 513 3900 581
+ 55 409
+ 2953 3902
= 3903 519
imp 515 3904
imp 400 3905
+ 55 432
+ 2960 3907
= 3908 439
imp 524 3909
imp 400 3910
all 3911
+ 55 453
+ 2968 3913
= 3914 217
imp 534 3915
imp 444 3916
all 3917
all 3918
spec 2982 393 2983
spec 3919 54 3920
spec 3912 378 3921
spec 3906 8 3922
mp 400 3923 508
mp 511 3924 722
mp 3869 3901 3925
= 9 3866
= 3810 3015
imp 735 3928
imp 3014 3929
= 229 0
= 3823 11
imp 3931 3932
imp 3019 3933
all 3934
spec 3030 9 3031
spec 3935 2901 3936
spec 3930 3866 3937
mp 3012 3938 3537
= 1549 0
+ 1305 1699
+ 394 1698
= 3942 3865
+ 410 1705
= 3944 3870
+ 1320 1709
= 3946 3873
imp 3945 3947
imp 767 3948
+ 433 1716
= 3950 8
+ 1332 1720
= 3952 793
imp 3951 3953
imp 767 3954
all 3955
+ 454 1728
= 3957 8
+ 1345 1732
= 3959 217
imp 3958 3960
imp 798 3961
all 3962
all 3963
spec 1367 1698 1368
spec 3964 1 3965
spec 3956 3865 3966
spec 3949 0 3967
mp 767 3968 841
+ 517 1763
= 3970 3902
imp 2342 3971
imp 400 3972
+ 526 1771
= 3974 439
imp 2349 3975
imp 400 3976
all 3977
+ 536 1780
= 3979 217
imp 2357 3980
imp 444 3981
all 3982
all 3983
spec 2782 1697 2783
spec 3984 54 3985
spec 3978 393 3986
spec 3973 8 3987
mp 400 3988 508
mp 2340 3989 2419
mp 3943 3969 3990
= 1549 1538
imp 187 3992
imp 1536 3993
= 1247 11
imp 992 3995
imp 1542 3996
all 3997
spec 1554 8 1555
spec 3998 1305 3999
spec 3994 1699 4000
mp 1534 4001 1613
mp 1913 4002 2233
subst 3940 3941 3866 3991 4003
spec 197 8 286
subst 735 2292 3866 4004 4005
mp 3927 3939 4006
subst 3864 3867 380 3926 4007
refl 3853
law 4009
subst 3863 3853 380 4008 4010
= 3854 380
= 3802 2692
= 3861 2695
imp 2694 4014
imp 4013 4015
= 3821 8
+ 3821 1
= 4018 11
imp 2694 4019
imp 4017 4020
all 4021
= 3840 8
+ 3840 20
= 4024 11
imp 187 4025
imp 4023 4026
all 4027
all 4028
spec 194 3854 286
spec 4029 1 4030
spec 4022 380 4031
spec 4016 2472 4032
= 3802 0
+ 54 3808
+ 54 3801
= 4036 0
= 3808 2720
= 3801 0
= 4036 1538
imp 4039 4040
imp 1536 4041
= 3820 0
+ 54 3820
= 4044 11
imp 4043 4045
imp 1542 4046
all 4047
spec 1554 3808 1555
spec 4048 1305 4049
spec 4042 2720 4050
mp 1534 4051 1613
+ 387 2295
+ 386 2294
= 4054 386
+ 405 2299
= 4056 405
+ 417 2302
= 4058 2726
imp 4057 4059
imp 400 4060
+ 428 2307
= 4062 8
+ 436 2310
= 4064 439
imp 4063 4065
imp 400 4066
all 4067
+ 449 2316
= 4069 8
+ 457 2319
= 4071 217
imp 4070 4072
imp 444 4073
all 4074
all 4075
spec 480 2294 503
spec 4076 54 4077
spec 4068 386 4078
spec 4061 0 4079
mp 400 4080 508
+ 516 2343
= 4082 516
imp 2952 4083
imp 513 4084
+ 525 2350
= 4086 439
imp 2959 4087
imp 513 4088
all 4089
+ 535 2358
= 4091 217
imp 2967 4092
imp 532 4093
all 4094
all 4095
spec 553 1697 576
spec 4096 54 4097
spec 4090 385 4098
spec 4085 8 4099
mp 513 4100 581
mp 2950 4101 3009
mp 4055 4081 4102
= 3801 730
imp 88 4104
imp 728 4105
= 3820 11
imp 187 4107
imp 734 4108
all 4109
spec 749 0 750
spec 4110 387 4111
spec 4106 2295 4112
mp 726 4113 2290
mp 2422 4114 2462
subst 4039 4053 2720 4103 4115
mp 4038 4052 4116
subst 4037 2721 380 2884 4117
spec 197 3808 286
subst 4034 4035 380 4118 4119
mp 4012 4033 4120
mp 2690 4121 3577
subst 3862 2473 380 2689 4122
subst 3862 380 3853 4011 4123
mp 3859 3860 4124
intro 4125
mp 3819 3857 4126
+ 293 0
= 4128 306
imp 4129 83
all 4130
imp 4131 83
+ 318 0
= 4133 324
imp 4134 83
all 4135
imp 4136 83
+ 324 8
= 3828 4138
imp 4139 83
all 4140
imp 4141 83
imp 3796 4142
imp 4137 4143
+ 343 0
= 4145 742
imp 4146 83
all 4147
imp 4148 83
+ 3025 0
+ 742 8
= 4150 4151
imp 4152 83
all 4153
imp 4154 83
imp 92 4155
imp 4149 4156
all 4157
+ 256 206
+ 4159 265
+ 4160 233
+ 4161 0
= 4162 96
imp 4163 83
all 4164
imp 4165 83
+ 4161 20
+ 4167 0
= 4168 119
imp 4169 83
all 4170
imp 4171 83
imp 92 4172
imp 4166 4173
all 4174
all 4175
spec 128 302 286
spec 4176 359 4177
spec 4158 9 4178
spec 4144 0 4179
= 10 96
imp 4181 83
all 4182
imp 4183 83
+ 292 0
= 4185 305
imp 4186 83
all 4187
imp 4188 83
+ 317 0
= 4190 323
imp 4191 83
all 4192
imp 4193 83
+ 323 8
= 4133 4195
imp 4196 83
all 4197
imp 4198 83
imp 166 4199
imp 4194 4200
+ 342 0
= 4202 741
imp 4203 83
all 4204
imp 4205 83
+ 3228 0
+ 741 8
= 4207 4208
imp 4209 83
all 4210
imp 4211 83
imp 92 4212
imp 4206 4213
all 4214
+ 4160 0
= 4216 96
imp 4217 83
all 4218
imp 4219 83
+ 4160 20
+ 4221 0
= 4222 119
imp 4223 83
all 4224
imp 4225 83
imp 92 4226
imp 4220 4227
all 4228
all 4229
spec 128 301 286
spec 4230 358 4231
spec 4215 147 4232
spec 4201 20 4233
+ 207 0
= 4235 238
imp 4236 83
all 4237
imp 4238 83
+ 235 0
= 4240 236
imp 4241 83
all 4242
imp 4243 83
+ 244 0
= 4245 245
imp 4246 83
all 4247
imp 4248 83
+ 206 0
= 4250 8
imp 4251 83
all 4252
imp 4253 83
= 4190 258
imp 4255 83
all 4256
imp 4257 83
imp 4254 4258
imp 4249 4259
+ 341 0
= 4261 256
imp 4262 83
all 4263
imp 4264 83
+ 3412 0
+ 256 8
= 4266 4267
imp 4268 83
all 4269
imp 4270 83
imp 92 4271
imp 4265 4272
all 4273
+ 4159 0
= 4275 96
imp 4276 83
all 4277
imp 4278 83
+ 4159 20
+ 4280 0
= 4281 119
imp 4282 83
all 4283
imp 4284 83
imp 92 4285
imp 4279 4286
all 4287
all 4288
spec 128 232 286
spec 4289 233 4290
spec 4274 111 4291
spec 4260 230 4292
= 4245 8
imp 4294 83
all 4295
imp 4296 83
imp 3422 4297
spec 94 232 286
spec 4298 233 4299
mp 234 4300 286
mp 4244 4293 4301
= 111 230
imp 1537 4254
spec 94 111 286
spec 4304 230 4305
= 0 238
refl 230
law 4308
subst 4307 230 111 286 4309
mp 4303 4306 4310
mp 4239 4302 4311
mp 4189 4234 4312
imp 729 166
spec 94 147 286
spec 4314 20 4315
mp 228 4316 286
mp 4184 4313 4317
mp 4132 4180 4318
mp 166 4319 286
mp 3815 4127 4320
mp 3807 3809 4321
intro 4322
mp 182 3800 4323
mp 158 3791 4324
intro 4325
intro 4326
intro 4327
gen 4328
gen 4329
gen 4330
gen 4331
gen 4332
spec 279 111 4333
spec 273 96 4334
spec 264 20 4335
spec 253 8 4336
spec 243 0 4337
mp 234 4338 286
mp 231 4339 286
mp 228 4340 286
intro 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
intro 4349
* 255 8
+ 4351 207
* 206 8
+ 4353 111
+ 4352 4354
= 4355 0
* 208 0
+ 4357 210
+ 255 206
* 4359 8
+ 207 111
+ 4360 4361
= 4362 0
+ 70 210
* 96 8
+ 4365 4361
+ 4365 0
= 4366 4367
refl 4364
law 4369
subst 4368 210 8 286 4370
+ 64 4361
= 4362 4372
refl 4358
law 4374
subst 4373 208 20 286 4375
subst 4363 4364 217 4371 4376
* 0 207
* 0 206
+ 96 111
+ 4379 4380
+ 4378 4381
= 0 4362
+ 4378 4379
+ 4384 4380
* 8 206
* 8 255
+ 4386 4387
+ 4388 0
+ 4387 0
+ 4386 4390
= 4389 4391
* 20 255
+ 4393 8
+ 4394 0
+ 4393 11
= 4395 4396
all 4397
spec 26 4378 286
spec 4398 4379 4399
spec 4392 4380 4400
+ 4384 210
+ 4388 4361
= 4403 4389
+ 0 207
= 4235 4405
spec 18 111 286
spec 4406 96 4407
refl 4402
law 4409
subst 4404 210 4380 4408 4410
+ 0 4361
= 4362 4412
= 4360 0
+ 207 206
* 4415 0
+ 206 255
* 4417 8
= 4418 0
+ 214 212
+ 4353 4351
= 4421 0
+ 4378 212
+ 4386 4351
+ 4386 0
= 4424 4425
* 255 0
* 0 255
= 4427 4428
spec 66 206 286
spec 4429 0 4430
refl 4423
law 4432
subst 4426 212 4379 4431 4433
+ 0 4351
= 4421 4435
= 212 4379
spec 66 207 286
spec 4437 0 4438
refl 4420
law 4440
subst 4436 214 4378 4439 4441
subst 4422 4423 4384 4434 4442
* 4417 0
+ 212 4427
= 4444 4445
+ 255 8
* 4447 0
+ 4427 59
= 4448 4449
all 4450
spec 80 207 286
spec 4451 206 4452
spec 4446 0 4453
subst 4419 4420 4384 4443 4454
= 4360 64
+ 255 0
+ 0 255
= 4457 4458
spec 18 206 286
spec 4459 207 4460
refl 4357
law 4462
subst 4456 208 4415 4461 4463
subst 4414 4416 4384 4455 4464
subst 4413 4357 4384 4465 4375
subst 4363 4402 4385 4411 4466
subst 4363 4385 4382 4401 4467
subst 4383 4358 4382 4468 4375
+ 4379 111
+ 4378 96
+ 4470 4471
+ 4387 207
+ 4386 111
+ 4473 4474
= 4475 0
+ 4378 4380
+ 4379 4477
+ 4387 4425
= 4479 4391
* 20 265
+ 4481 11
+ 4481 0
+ 8 4483
= 4482 4484
all 4485
spec 37 4379 286
spec 4486 4378 4487
spec 4480 4380 4488
+ 111 4471
+ 4379 4490
+ 207 4474
+ 4387 4492
= 4493 4390
= 4492 0
+ 4378 210
+ 4386 4361
= 4497 4425
refl 4496
law 4499
subst 4498 210 4380 4408 4500
+ 207 4425
+ 4386 4235
= 4502 4503
+ 206 11
+ 8 4250
= 4505 4506
all 4507
spec 37 111 286
spec 4508 4378 4509
spec 4504 96 4510
subst 4495 4496 4477 4501 4511
refl 4491
law 4513
subst 4494 4490 4477 4512 4514
+ 4473 0
+ 4387 4235
= 4516 4517
+ 4481 8
+ 4519 0
= 4520 4482
all 4521
spec 26 4379 286
spec 4522 111 4523
spec 4518 4471 4524
subst 4476 4491 4478 4515 4525
subst 4476 4478 4382 4489 4526
+ 4470 215
+ 4473 4354
= 4529 4516
+ 0 111
= 4354 4531
refl 215
law 4533
subst 4532 214 4378 4439 4534
refl 4528
law 4536
subst 4530 215 4471 4535 4537
+ 0 4354
= 4355 4539
= 4352 4405
refl 213
law 4542
subst 4541 212 4379 4431 4543
refl 216
law 4545
subst 4540 213 4470 4544 4546
subst 4356 4528 4472 4538 4547
subst 4356 4472 4382 4527 4548
subst 4356 4382 4358 4469 4549
subst 4356 4358 217 4377 4550
intro 4551
intro 4552
gen 4553
gen 4554
gen 4555
gen 4556
gen 4557
gen 4558
gen 4559
mp 227 4350 4560
intro 4561
+ 389 8
= 0 4563
= 4563 0
spec 6 0 286
= 4563 16
refl 200
law 4568
subst 4567 199 1 1661 4569
subst 4565 5 0 4566 4570
subst 4564 200 0 4571 4569
subst 187 0 200 4572 286
intro 4573
gen 4574
gen 4575
gen 4576
mp 205 4562 4577
intro 4578
spec 18 0 286
spec 17 54 4580
+ 8 54
= 0 4582
= 4582 0
s 2
s 2179
= 4586 147
refl 4585
law 4588
subst 4587 2 0 2434 4589
addS 0 1
law 4591
subst 4584 4585 147 4590 4592
refl 2875
law 4594
subst 4583 2875 147 4593 4595
subst 729 2875 196 4581 4596
gen 4597
mp 198 4579 4598
intro 4599
= 210 0
+ 8 20
+ 20 96
= 4603 28
refl 4602
law 4605
subst 4604 20 0 286 4606
+ 0 96
= 210 4608
refl 188
law 4610
subst 4609 96 8 286 4611
subst 4601 4602 11 4607 4612
intro 4613
intro 4614
gen 4615
gen 4616
gen 4617
gen 4618
mp 195 4600 4619
intro 4620
imp 158 83
spec 180 0 286
spec 179 8 4623
mp 4622 4624 286
mp 166 286 4625
intro 4626
dne 4627
intro 4628
gen 4629
gen 4630
mp 185 4621 4631
intro 4632
= 0 8
imp 4634 83
spec 169 0 286
spec 168 8 4636
imp 105 83
imp 4638 283
spec 160 8 286
spec 4639 0 4640
mp 154 4641 286
mp 158 4637 4642
imp 187 105
spec 94 8 286
spec 4644 0 4645
refl 0
law 4647
subst 4634 0 8 286 4648
mp 88 4646 4649
mp 92 286 4650
intro 4651
mp 4635 4643 4652
intro 4653
gen 4654
gen 4655
mp 181 4633 4656
intro 4657
= 131 20
imp 4659 83
all 4660
imp 4661 83
spec 143 8 286
= 3792 20
imp 4664 83
all 4665
imp 4666 83
imp 92 3796
imp 4667 4668
+ 233 0
= 4670 20
imp 4671 83
all 4672
imp 4673 83
= 4670 8
imp 4675 83
all 4676
imp 4677 83
imp 92 4678
imp 4674 4679
all 4680
spec 109 9 286
spec 4681 0 4682
spec 4669 8 4683
imp 187 83
imp 4685 3796
imp 105 4686
spec 169 8 286
spec 4687 0 4688
mp 92 4689 286
mp 162 4690 286
mp 166 4684 4691
mp 158 4692 286
mp 4662 4663 4693
intro 4694
dne 4695
intro 4696
intro 4697
gen 4698
gen 4699
mp 174 4658 4700
intro 4701
spec 152 0 286
mp 146 4703 286
= 4670 96
imp 4705 83
all 4706
imp 4707 83
spec 4706 0 286
+ 233 8
= 4710 0
= 0 96
= 0 117
refl 119
law 4714
subst 4713 119 20 286 4715
refl 20
law 4717
subst 4712 20 119 4716 4718
= 4710 112
= 0 20
refl 8
law 4722
subst 4721 8 147 286 4723
+ 54 4608
+ 96 147
+ 111 9
= 0 4727
= 4727 0
+ 96 196
+ 111 2292
= 4731 0
+ 54 97
+ 111 8
+ 54 4734
= 4735 196
= 112 4531
spec 18 96 286
spec 4737 0 4738
refl 4733
law 4740
subst 4736 97 4608 4739 4741
+ 111 196
+ 54 112
= 4743 4744
+ 207 11
+ 8 4235
= 4746 4747
all 4748
spec 37 96 286
spec 4749 54 4750
spec 4745 0 4751
subst 4732 4733 4725 4742 4752
= 4727 112
refl 4726
law 4755
subst 4754 147 196 4597 4756
subst 4729 4730 4725 4753 4757
subst 4728 4726 4725 4758 4756
+ 1247 0
+ 1303 8
= 4761 0
+ 1303 0
= 4763 4744
+ 2292 0
+ 54 11
= 4765 4766
all 4767
spec 26 54 286
spec 4768 96 4769
spec 4764 0 4770
subst 4762 4733 4725 4742 4771
= 4710 16
+ 96 54
spec 4737 54 4738
+ 111 54
= 0 4776
= 4776 0
s 2108
s 1636
= 4780 147
refl 4779
law 4782
subst 4781 2108 96 2110 4783
addS 96 1
law 4785
subst 4778 4779 229 4784 4786
refl 4774
law 4788
subst 4777 4774 229 4787 4789
subst 1935 4774 1247 4775 4790
refl 3792
law 4792
subst 4773 229 1247 4791 4793
subst 4711 4760 4725 4772 4794
subst 4711 4725 4726 4759 4795
subst 4720 147 8 4724 4796
subst 4711 119 20 4719 4797
mp 4664 4709 4798
intro 4799
mp 4708 286 4800
intro 4801
gen 4802
mp 150 4704 4803
intro 4804
dne 4805
mp 4667 286 4806
intro 4807
= 96 97
subst 4634 0 1 286 4648
= 0 2108
refl 2252
law 4812
subst 4811 2252 20 2254 4813
subst 4809 1 0 4810 4814
subst 992 28 8 286 4815
mp 40 286 4816
intro 4817
dne 4818
mp 4667 286 4819
intro 4820
mp 146 4808 4821
intro 4822
dne 4823
mp 4667 286 4824
intro 4825
gen 4826
mp 91 286 4827
intro 4828
dne 4829
intro 4830
intro 4831
gen 4832
gen 4833
mp 170 4702 4834
intro 4835
= 11 130
imp 4837 83
all 4838
imp 4839 83
imp 182 4840
all 4841
imp 160 4842
all 4843
imp 86 83
= 11 1
imp 4846 83
all 4847
imp 4848 83
imp 4845 4849
all 4850
ind 160
spec 86 0 286
mp 86 286 4853
intro 4854
dne 4855
intro 4856
gen 4857
mp 4851 4852 4858
= 28 229
imp 4860 83
all 4861
imp 4862 83
= 11 233
imp 4864 83
all 4865
imp 4866 83
spec 137 0 286
spec 136 20 4868
imp 3654 83
= 11 111
imp 4871 83
all 4872
imp 4873 83
imp 4870 4874
spec 4875 0 286
= 4670 9
imp 4877 83
all 4878
imp 4879 83
imp 3654 4880
spec 137 20 286
spec 4881 0 4882
mp 105 4883 286
subst 4678 147 8 4724 4884
mp 4667 286 4885
intro 4886
mp 4638 4876 4887
mp 283 4869 4888
subst 4867 147 8 4724 4889
mp 4863 286 4890
intro 4891
gen 4892
mp 150 4704 4893
intro 4894
dne 4895
mp 4840 286 4896
intro 4897
= 11 229
imp 4899 83
all 4900
imp 4901 83
spec 86 9 286
subst 4902 1 0 4810 4903
mp 4840 286 4904
intro 4905
mp 146 4898 4906
intro 4907
dne 4908
intro 4909
gen 4910
intro 4911
gen 4912
mp 4844 4859 4913
mp 161 4836 4914
intro 4915
= 147 1
imp 4917 83
= 9 147
imp 4919 83
all 4920
imp 4921 83
imp 4918 4922
imp 152 4923
all 4924
imp 3566 83
= 1 147
imp 4927 83
all 4928
imp 4929 83
imp 4926 4930
ind 152
mp 3566 286 3572
intro 4933
dne 4934
intro 4935
mp 4931 4932 4936
= 147 147
spec 4920 0 286
mp 4938 4939 3781
intro 4940
intro 4941
intro 4942
gen 4943
mp 4925 4937 4944
mp 153 4916 4945
intro 4946
nz 0
law 4948
+ 8 147
= 4950 2179
+ 0 9
= 4952 2
= 9 1
imp 4953 4954
+ 0 130
= 4956 16
= 130 8
imp 4957 4958
all 4959
spec 49 147 286
spec 4960 1 4961
spec 4955 8 4962
+ 20 9
= 4964 0
+ 130 8
= 4966 0
= 0 2252
refl 2179
law 4969
subst 4968 2179 8 2181 4970
subst 4967 8 2179 4971 286
+ 54 16
= 0 4966
+ 1549 8
= 4975 0
+ 54 21
= 4977 196
= 28 45
spec 18 8 286
spec 4979 0 4980
refl 4766
law 4982
subst 4978 11 16 4981 4983
+ 1549 0
+ 54 28
= 4985 4986
spec 4768 8 4769
spec 4987 0 4988
subst 4976 4766 4973 4984 4989
= 4966 16
spec 4979 54 4980
+ 20 54
= 0 4993
= 4993 0
s 2252
= 4996 147
refl 4586
law 4998
subst 4997 2179 8 2181 4999
addS 8 1
law 5001
subst 4995 4586 9 5000 5002
refl 4582
law 5004
subst 4994 4582 9 5003 5005
subst 735 4582 2292 4992 5006
refl 10
law 5008
subst 4991 9 2292 5007 5009
subst 4967 4765 4973 4990 5010
subst 4974 10 4973 5011 5009
+ 8 196
+ 20 2292
= 5014 0
+ 20 196
= 5016 4986
+ 96 11
+ 8 97
= 5018 5019
all 5020
spec 37 8 286
spec 5021 54 5022
spec 5017 0 5023
subst 5015 4766 4973 4984 5024
= 4964 28
refl 4950
law 5027
subst 5026 147 196 4597 5028
subst 4965 5013 4973 5025 5029
subst 4965 4973 10 5012 5030
subst 4965 10 2179 4972 5031
mp 4951 4963 5032
mp 4917 4949 5033
mp 83 286 5034
intro 5035
gen 5036
mp 141 286 5037
intro 5038
dne 5039
intro 5040
gen 5041
mp 144 4947 5042
intro 5043
= 3792 130
imp 5045 83
all 5046
imp 5047 83
spec 5046 0 286
= 230 147
= 0 119
refl 28
law 5052
subst 5051 28 8 286 5053
subst 4721 8 28 5054 4723
= 230 0
+ 54 45
s 28
s 119
= 0 5059
= 5059 0
+ 45 54
+ 8 96
+ 5063 54
= 5064 0
+ 0 1549
= 5013 4766
spec 37 0 286
spec 36 54 5068
spec 5067 20 5069
+ 0 4993
+ 8 4774
= 5072 11
= 97 4608
spec 18 20 286
spec 5074 54 5075
refl 5071
law 5077
subst 5073 4993 1549 5076 5078
+ 5063 0
= 5080 5019
spec 26 0 286
spec 25 20 5082
spec 5081 54 5083
subst 5065 5071 5066 5079 5084
subst 5065 5066 5057 5070 5085
s 45
= 0 5064
+ 45 1
s 5089
+ 5063 1
s 5091
= 5092 147
add0 45
law 5094
refl 5090
law 5096
subst 5093 5089 45 5095 5097
addS 45 1
law 5099
subst 5065 5090 5087 5098 5100
refl 5062
law 5102
subst 5088 5062 5087 5101 5103
= 5059 147
spec 5074 0 5075
refl 5058
law 5107
subst 5105 28 45 5106 5108
subst 5061 5087 5062 5104 5109
subst 5061 5062 5057 5086 5110
subst 5060 5058 5057 5111 5108
+ 1247 8
= 5113 0
+ 54 119
= 5115 196
refl 4986
law 5117
subst 5116 28 45 5106 5118
= 4760 4733
spec 4768 20 4769
spec 5120 0 5121
subst 5114 4986 5057 5119 5122
= 230 16
= 0 4774
= 4774 0
= 4779 147
refl 4996
law 5128
subst 5127 2252 20 2254 5129
addS 20 1
law 5131
subst 5126 4996 130 5130 5132
refl 4993
law 5134
subst 5125 4993 130 5133 5135
subst 3931 4993 1549 5076 5136
refl 131
law 5138
subst 5124 130 1549 5137 5139
subst 5056 4985 5057 5123 5140
subst 5056 5057 5058 5112 5141
subst 5050 28 8 5055 5142
mp 132 5049 5143
intro 5144
mp 5048 286 5145
intro 5146
gen 5147
mp 91 286 5148
intro 5149
dne 5150
intro 5151
gen 5152
gen 5153
mp 138 5044 5154
intro 5155
+ 207 96
+ 5157 0
= 5158 117
imp 5159 83
all 5160
imp 5161 83
+ 206 111
+ 5163 0
= 5164 5157
imp 5165 83
all 5166
imp 5167 83
+ 5157 11
= 5169 117
spec 5166 11 286
+ 5163 21
= 5172 4608
+ 207 8
= 0 207
+ 206 20
= 0 5176
refl 5174
law 5178
subst 5177 5174 111 286 5179
refl 111
law 5181
subst 5175 111 5174 5180 5182
+ 5176 0
= 5172 5184
= 0 4734
refl 97
law 5187
subst 5186 97 20 286 5188
subst 4712 20 97 5189 4718
= 5172 0
+ 96 207
+ 8 5192
+ 0 5193
+ 5174 97
+ 5176 4734
= 0 5196
= 5196 0
+ 8 207
+ 5199 4608
+ 20 206
+ 8 111
+ 5201 5202
= 5203 0
+ 0 5192
+ 8 5205
spec 5021 0 5022
spec 35 5192 5207
+ 207 4608
+ 8 5209
+ 206 5202
+ 20 5211
= 5212 28
= 5211 0
+ 0 5157
+ 8 5163
= 5216 11
+ 0 206
= 4250 5218
spec 18 207 286
spec 5219 96 5220
refl 5215
law 5222
subst 5217 5157 5192 5221 5223
+ 255 11
+ 8 4457
= 5225 5226
all 5227
spec 37 207 286
spec 5228 0 5229
spec 4507 96 5230
subst 5214 5215 5205 5224 5231
refl 5210
law 5233
subst 5213 5209 5205 5232 5234
+ 5201 0
+ 20 4250
= 5236 5237
+ 119 0
= 5239 5018
all 5240
spec 26 8 286
spec 5241 207 5242
spec 5238 4608 5243
subst 5204 5210 5206 5235 5244
subst 5204 5206 5194 5208 5245
+ 5199 97
+ 5201 4734
= 5248 5236
refl 5247
law 5250
subst 5249 97 4608 4739 5251
+ 0 4734
= 5196 5253
spec 5219 8 5220
refl 5195
law 5256
subst 5254 5174 5199 5255 5257
subst 5198 5247 5200 5252 5258
subst 5198 5200 5194 5246 5259
subst 5197 5195 5194 5260 5257
+ 5192 16
+ 111 206
+ 5263 4602
= 5264 0
+ 0 5199
+ 96 5266
+ 8 5201
+ 111 5268
= 5269 0
+ 96 5199
+ 0 5271
+ 111 5201
+ 8 5273
= 5274 11
+ 111 28
+ 20 112
= 5276 5277
spec 4749 8 4750
spec 5278 207 5279
refl 5272
law 5281
subst 5275 5271 5193 5280 5282
+ 111 11
+ 8 112
= 5284 5285
spec 4749 0 4750
spec 5286 5199 5287
subst 5270 5272 5194 5283 5288
+ 207 16
+ 96 5290
+ 206 4602
+ 111 5292
= 5293 112
= 5292 0
+ 0 5174
+ 8 5176
= 5297 11
refl 5296
law 5299
subst 5298 5174 5199 5255 5300
spec 4507 8 5230
subst 5295 5296 5266 5301 5302
refl 5291
law 5304
subst 5294 5290 5266 5303 5305
+ 5263 0
+ 111 4250
= 5307 5308
+ 5174 0
= 5310 4746
all 5311
spec 26 96 286
spec 5312 207 5313
spec 5309 16 5314
subst 5265 5291 5267 5306 5315
subst 5265 5267 5194 5289 5316
+ 5192 11
+ 5263 21
= 5319 5307
refl 5318
law 5321
subst 5320 11 16 4981 5322
+ 0 21
= 5172 5324
refl 5169
law 5326
subst 5325 5157 5192 5221 5327
subst 5191 5318 5262 5323 5328
subst 5191 5262 5194 5317 5329
subst 5191 5194 5195 5261 5330
subst 5185 97 20 5190 5331
subst 5173 5174 111 5183 5332
mp 5170 5171 5333
intro 5334
mp 5168 286 5335
intro 5336
gen 5337
mp 100 286 5338
intro 5339
dne 5340
mp 5162 286 5341
intro 5342
gen 5343
mp 115 286 5344
intro 5345
dne 5346
intro 5347
intro 5348
gen 5349
gen 5350
gen 5351
gen 5352
mp 129 5156 5353
intro 5354
= 112 20
imp 5356 83
all 5357
imp 5358 83
= 4235 96
imp 5360 83
all 5361
imp 5362 83
= 5284 20
spec 5361 11 286
+ 207 21
= 5366 0
= 5366 16
= 0 111
+ 207 20
= 0 5370
refl 4734
law 5372
subst 5371 4734 96 286 5373
refl 96
law 5375
subst 5369 96 4734 5374 5376
+ 0 5202
+ 4734 0
+ 5370 8
= 0 5380
= 5380 0
+ 5202 0
+ 20 207
+ 5384 8
= 5385 0
+ 8 4531
spec 35 111 5207
+ 20 5174
= 5389 28
spec 4406 0 4407
refl 5285
law 5392
subst 5390 112 4531 5391 5393
+ 5384 0
+ 20 4235
= 5395 5396
spec 5241 111 5242
spec 5397 0 5398
subst 5386 5285 5387 5394 5399
subst 5386 5387 5378 5388 5400
= 5380 16
spec 4406 8 4407
refl 5379
law 5404
subst 5402 4734 5202 5403 5405
subst 5382 5383 5378 5401 5406
subst 5381 5379 5378 5407 5405
+ 111 16
+ 207 4602
= 5410 0
+ 8 5370
= 5412 11
refl 5253
law 5414
subst 5413 4734 5202 5403 5415
spec 4508 0 4509
spec 4748 8 5417
subst 5411 5253 5378 5416 5418
= 5366 4235
refl 5284
law 5421
subst 5420 11 16 4981 5422
subst 5367 5409 5378 5419 5423
subst 5367 5378 5379 5408 5424
subst 5368 4734 96 5377 5425
subst 5367 97 20 5190 5426
mp 5364 5365 5427
intro 5428
mp 5363 286 5429
intro 5430
gen 5431
mp 100 286 5432
intro 5433
dne 5434
mp 5359 286 5435
intro 5436
gen 5437
mp 100 286 5438
intro 5439
dne 5440
intro 5441
intro 5442
gen 5443
gen 5444
gen 5445
mp 110 5355 5446
intro 5447
= 2179 0
spec 90 1 286
= 2252 0
subst 5451 8 0 286 2181
mp 5449 5450 5452
intro 5453
intro 5454
gen 5455
gen 5456
mp 95 5448 5457
intro 5458
spec 84 0 286
mp 6 5460 4566
intro 5461
gen 5462
mp 87 5459 5463
intro 5464
* 188 8
= 5466 0
* 0 21
* 8 188
= 5469 0
* 0 20
+ 5471 64
* 8 96
* 8 20
+ 5473 5474
= 5475 0
+ 70 64
+ 4365 5474
= 5478 4367
spec 66 0 286
spec 65 8 5480
refl 5477
law 5482
subst 5479 64 59 5481 5483
+ 0 5474
= 5475 5485
spec 65 20 5480
refl 5472
law 5488
subst 5486 5471 70 5487 5489
subst 5476 5477 77 5484 5490
* 8 97
+ 5473 59
= 5492 5493
spec 74 0 286
spec 73 20 5495
spec 5494 8 5496
subst 5470 5472 77 5491 5497
* 188 0
* 0 188
= 5499 5500
spec 66 21 286
spec 5501 0 5502
subst 5467 5468 77 5498 5503
gen 5504
gen 5505
gen 5506
mp 81 5465 5507
intro 5508
* 20 4950
* 20 147
+ 69 5511
= 5510 5512
imp 72 5513
all 5514
* 8 2
* 8 1
+ 59 5517
= 5516 5518
ind 72
* 20 2179
= 5521 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5525 5526
* 20 1
= 0 5528
mul0 8
law 5530
refl 5517
law 5532
subst 5529 5517 1 5531 5533
refl 5524
law 5535
subst 5527 1 5517 5534 5536
= 0 5525
add0 59
law 5539
subst 5538 5524 59 5540 5536
subst 5523 5524 5518 5537 5541
= 5521 70
refl 5516
law 5544
subst 5543 2 0 2434 5545
subst 5522 59 5518 5542 5546
mp 5519 5520 5547
* 96 4964
= 5549 0
* 20 12
s 21
* 96 5552
= 5553 0
+ 68 20
* 96 21
+ 5556 96
= 5557 0
+ 71 20
* 96 20
+ 5560 4365
+ 5561 96
= 5562 0
+ 70 20
+ 69 5564
+ 4365 96
+ 5560 5566
+ 5560 0
= 5567 5568
* 96 9
= 0 5570
mulS 20 0
law 5572
refl 5511
law 5574
subst 5571 5511 5564 5573 5575
refl 5565
law 5577
subst 5569 5564 5511 5576 5578
+ 5561 0
+ 5560 4367
= 5580 5581
* 111 96
+ 5583 8
+ 5584 0
+ 5583 11
= 5585 5586
all 5587
spec 26 69 286
spec 5588 70 5589
spec 5582 20 5590
subst 5563 5565 5512 5579 5591
= 5557 4608
refl 5555
law 5594
subst 5593 68 71 286 5595
subst 5558 5559 5512 5592 5596
mulS 20 11
law 5598
subst 5554 5555 5512 5597 5599
* 96 0
= 5549 5601
addS 8 0
law 5603
refl 5510
law 5605
subst 5602 4950 12 5604 5606
subst 5550 5551 5512 5600 5607
intro 5608
gen 5609
mp 5515 5548 5610
gen 5611
gen 5612
mp 75 5509 5613
intro 5614
* 8 147
* 147 8
= 5616 5617
imp 65 5618
all 5619
* 0 1
= 5621 51
ind 65
= 5517 0
= 0 388
refl 51
law 5626
subst 5625 51 1 1683 5627
mul0 0
law 5629
subst 5624 1 51 5628 5630
mp 5622 5623 5631
* 20 9
= 5633 0
+ 59 8
+ 69 20
= 5636 0
+ 64 8
* 9 20
= 0 5639
spec 62 0 286
spec 61 8 5641
refl 5617
law 5643
subst 5640 5617 5638 5642 5644
= 5636 45
refl 5635
law 5647
subst 5646 59 64 286 5648
subst 5637 5638 5617 5645 5649
mulS 8 0
law 5651
subst 5634 5635 5617 5650 5652
intro 5653
gen 5654
mp 5620 5632 5655
gen 5656
mp 67 5615 5657
intro 5658
* 9 147
+ 5616 147
= 5660 5661
imp 61 5662
all 5663
* 147 1
+ 5621 1
= 5665 5666
ind 61
* 9 1
= 5669 0
+ 5517 1
= 0 5671
add0 5621
law 5673
refl 5666
law 5675
subst 5672 5666 5621 5674 5676
= 0 5517
refl 5621
law 5679
subst 5678 5621 1 5630 5680
subst 2694 5621 5666 5677 5681
mul0 147
law 5683
subst 5670 1 5666 5682 5684
mp 5667 5668 5685
* 130 9
= 5687 0
+ 58 9
* 130 8
+ 5690 130
= 5691 0
+ 60 9
+ 69 8
+ 5694 130
= 5695 0
+ 60 8
s 5697
+ 5694 20
s 5699
= 5700 0
+ 5635 0
s 5702
+ 5636 8
s 5704
= 5705 0
+ 5635 147
+ 5636 9
= 5708 4952
= 0 5633
refl 5616
law 5711
subst 5710 5616 5635 5652 5712
refl 5707
law 5714
subst 5709 5635 5616 5713 5715
= 0 5708
addS 5635 0
law 5718
subst 5717 5707 5703 5719 5715
subst 5706 5707 5661 5716 5720
= 5700 147
+ 5694 0
+ 5526 8
= 5723 5724
+ 5560 8
+ 5726 0
+ 5568 8
= 5727 5728
all 5729
spec 32 59 286
spec 5730 0 5731
spec 5725 8 5732
refl 5698
law 5734
subst 5722 5697 5702 5733 5735
subst 5701 5703 5661 5721 5736
addS 60 8
law 5738
subst 5696 5698 5661 5737 5739
= 5691 4956
refl 5689
law 5742
subst 5741 58 60 286 5743
subst 5692 5693 5661 5740 5744
mulS 9 0
law 5746
subst 5688 5689 5661 5745 5747
intro 5748
gen 5749
mp 5664 5686 5750
gen 5751
mp 63 5659 5752
intro 5753
* 54 147
= 5755 147
imp 56 5756
all 5757
* 54 1
= 5759 1
ind 56
mul0 54
law 5762
mp 5760 5761 5763
* 54 9
= 5765 0
+ 370 54
= 5767 0
s 1500
+ 370 1
s 5770
= 5771 0
s 55
s 370
= 5774 147
refl 5773
law 5776
subst 5775 55 0 286 5777
= 5771 147
add0 55
law 5780
refl 5769
law 5782
subst 5779 1500 55 5781 5783
subst 5772 5773 147 5778 5784
addS 55 1
law 5786
subst 5768 5769 147 5785 5787
mulS 54 0
law 5789
subst 5766 1232 147 5788 5790
intro 5791
gen 5792
mp 5758 5764 5793
mp 57 5754 5794
intro 5795
* 1 147
= 5797 1
imp 52 5798
all 5799
* 1 1
= 5801 1
ind 52
mul0 1
law 5804
mp 5802 5803 5805
* 1 9
= 5807 0
+ 388 1
= 5809 0
add0 51
law 5811
subst 5810 51 1 286 5812
mulS 1 0
law 5814
subst 5808 963 1 5813 5815
intro 5816
gen 5817
mp 5800 5806 5818
mp 53 5796 5819
intro 5820
= 97 28
= 96 20
imp 5822 5823
= 112 11
= 111 8
imp 5825 5826
all 5827
spec 43 20 286
spec 5828 8 5829
spec 5824 0 5830
= 119 0
= 5063 0
spec 17 8 4580
subst 5833 16 11 5834 286
subst 5832 45 11 5835 5106
mp 39 5831 5836
intro 5837
gen 5838
gen 5839
gen 5840
mp 50 5821 5841
intro 5842
+ 20 147
= 5844 4950
imp 5845 40
imp 41 5846
all 5847
= 2179 2
imp 5849 88
ind 41
subst 5451 2 0 2434 286
subst 187 2179 0 5852 4971
intro 5853
mp 5850 5851 5854
= 5058 12
inj 28 11
law 5857
+ 96 9
= 5859 0
subst 5860 4950 12 5604 286
= 0 5859
addS 20 0
law 5863
refl 5844
law 5865
subst 5862 5844 5058 5864 5866
subst 5061 5844 12 5861 5867
mp 5856 5858 5868
mp 39 286 5869
intro 5870
intro 5871
gen 5872
mp 5848 5855 5873
gen 5874
gen 5875
mp 44 5843 5876
intro 5877
+ 96 21
= 5879 0
+ 188 8
= 5881 0
+ 4602 0
+ 4603 0
+ 20 97
= 5884 5885
spec 5241 20 5242
spec 5886 0 5887
= 5881 16
spec 5074 8 5075
refl 22
law 5891
subst 5889 21 4602 5890 5892
subst 5882 5883 34 5888 5893
= 0 5881
+ 188 0
+ 96 28
= 5896 5897
= 5379 5284
all 5899
spec 26 20 286
spec 5900 8 5901
spec 5898 0 5902
subst 5895 22 23 5903 5892
subst 5880 22 34 5894 5904
gen 5905
gen 5906
gen 5907
mp 38 5878 5908
intro 5909
+ 20 16
+ 119 20
= 0 5912
spec 5900 0 5901
spec 5240 8 5914
refl 29
law 5916
subst 5913 29 5911 5915 5917
= 5879 97
refl 23
law 5920
subst 5919 11 16 4981 5921
subst 5880 5911 29 5918 5922
subst 5882 23 29 5923 5903
gen 5924
gen 5925
gen 5926
mp 33 5910 5927
intro 5928
+ 21 147
+ 20 4950
= 5930 5931
imp 24 5932
all 5933
+ 11 1
+ 8 2
= 5935 5936
ind 24
+ 21 1
= 5939 0
= 21 28
= 0 2179
refl 2
law 5943
subst 5942 2 0 2434 5944
refl 11
law 5946
subst 5941 0 2 5945 5947
add0 11
law 5949
subst 5940 11 5936 5948 5950
mp 5937 5938 5951
+ 188 9
= 5953 0
s 22
s 5881
= 5956 0
s 23
s 5879
= 5959 0
+ 20 12
+ 96 5552
= 5962 97
= 0 4964
subst 5964 4950 12 5604 5028
refl 5961
law 5966
subst 5963 12 4950 5965 5967
= 0 5962
addS 20 11
law 5970
subst 5969 5961 5958 5971 5967
subst 5960 5961 5931 5968 5972
= 5956 147
refl 5955
law 5975
subst 5974 22 23 286 5976
subst 5957 5958 5931 5973 5977
addS 21 0
law 5979
subst 5954 5955 5931 5978 5980
intro 5981
gen 5982
mp 5934 5952 5983
gen 5984
gen 5985
mp 27 5929 5986
intro 5987
+ 147 8
= 4950 5989
imp 17 5990
all 5991
= 2 5
ind 17
= 0 2173
refl 5
law 5996
subst 5995 5 0 4566 5997
subst 5449 0 5 5998 2434
mp 5993 5994 5999
= 5552 0
s 16
+ 9 20
= 0 6003
spec 14 0 286
spec 13 8 6005
refl 5989
law 6007
subst 6004 5989 6002 6006 6008
= 5552 147
refl 12
law 6011
subst 6010 11 16 286 6012
subst 6001 6002 5989 6009 6013
subst 4965 12 5989 6014 5604
intro 6015
gen 6016
mp 5992 6000 6017
gen 6018
mp 19 5988 6019
intro 6020
+ 9 147
s 4950
= 6022 6023
imp 13 6024
all 6025
+ 147 1
= 6027 4585
ind 13
+ 9 1
= 6030 0
subst 4919 0 2 5945 3781
add0 147
law 6033
subst 6031 147 4585 6032 6034
mp 6028 6029 6035
+ 130 9
= 6037 0
s 10
s 4966
= 6040 0
s 12
s 5552
= 6043 147
refl 6042
law 6045
subst 6044 12 4950 5965 6046
= 6040 147
refl 6039
law 6049
subst 6048 10 12 286 6050
subst 6041 6042 6023 6047 6051
addS 9 0
law 6053
subst 6038 6039 6023 6052 6054
intro 6055
gen 6056
mp 6026 6036 6057
gen 6058
mp 15 6021 6059
intro 6060
+ 1 147
= 6062 147
imp 6 6063
all 6064
ind 6
mp 767 6066 2116
+ 1 9
= 6068 0
s 5
s 2173
= 6071 147
refl 6070
law 6073
subst 6072 5 0 286 6074
addS 1 0
law 6076
subst 6069 6070 147 6075 6077
intro 6078
gen 6079
mp 6065 6067 6080
mp 7 6061 6081
intro 6082
gen 2434
mp 4 6083 6084"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → ((((Nat.succ n1) + n3) = n0) → (((Nat.succ n4) = n2) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → ((((Nat.succ n1) + n3) = n0) → (((Nat.succ n4) = n2) → (n3 = n4))))))))) :=
  exportedNegative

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
