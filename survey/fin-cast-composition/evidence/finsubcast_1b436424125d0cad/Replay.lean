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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n9
= 11 12
imp 13 6
all 14
imp 15 6
v n8
= 11 17
imp 18 6
all 19
imp 20 6
v n5
v n4
+ 22 23
= 24 17
v n3
+ 22 26
= 27 0
z
= 17 29
v n1
+ 23 4
= 31 32
imp 30 33
s 29
+ 35 2
= 36 12
imp 37 6
all 38
imp 39 6
v n2
s 41
+ 42 2
= 43 12
imp 44 6
all 45
imp 46 6
* 12 2
+ 48 41
+ 22 0
= 49 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
imp 40 57
imp 58 6
imp 34 59
imp 60 6
= 0 29
+ 26 4
= 2 63
imp 62 64
= 36 17
imp 66 6
all 67
imp 68 6
s 31
+ 70 2
= 71 17
imp 72 6
all 73
imp 74 6
* 17 2
+ 76 31
+ 23 0
= 77 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 75 83
imp 84 6
imp 69 85
imp 86 6
imp 65 87
imp 88 6
+ 12 2
+ 41 17
= 90 91
imp 92 6
all 93
imp 94 6
+ 17 41
+ 31 0
= 96 97
imp 95 98
+ 91 2
= 100 12
imp 101 6
all 102
imp 103 6
= 41 29
imp 104 105
imp 106 6
imp 99 107
imp 108 6
= 2 41
imp 109 110
imp 89 111
imp 61 112
imp 28 113
imp 25 114
imp 21 115
imp 16 116
imp 9 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126"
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
= 10 20
imp 196 83
all 197
imp 198 83
imp 180 199
all 200
all 201
= 101 8
= 20 0
+ 101 20
= 205 11
imp 204 206
imp 203 207
all 208
all 209
all 210
all 211
+ 54 0
= 173 213
all 214
* 1 20
+ 216 0
= 8 217
imp 93 218
all 219
all 220
all 221
v n6
v n5
+ 223 224
= 225 20
+ 116 101
= 227 8
* 223 0
+ 229 116
* 224 0
+ 231 101
+ 230 232
+ 70 8
= 233 234
imp 228 235
imp 226 236
all 237
all 238
all 239
all 240
all 241
all 242
all 243
= 213 8
imp 245 83
all 246
imp 247 83
imp 248 177
all 249
s 116
+ 251 0
s 224
= 252 253
imp 254 83
all 255
imp 256 83
* 251 8
+ 258 101
= 259 224
* 251 0
+ 261 20
= 262 224
imp 263 184
imp 260 264
imp 257 265
all 266
all 267
all 268
all 269
all 270
all 271
s 101
+ 273 0
= 274 224
imp 275 83
all 276
imp 277 83
* 116 101
+ 279 20
= 280 224
imp 281 83
imp 278 282
imp 283 83
= 10 224
imp 285 83
all 286
imp 287 83
* 116 8
+ 289 0
= 290 224
imp 291 83
imp 288 292
imp 293 83
imp 204 83
imp 203 295
imp 296 83
imp 294 297
imp 284 298
all 299
all 300
all 301
all 302
all 303
all 304
= 20 1
= 8 101
imp 306 307
= 213 101
imp 309 83
all 310
imp 311 83
= 149 101
imp 313 83
all 314
imp 315 83
* 101 0
+ 317 20
= 318 116
imp 319 83
all 320
imp 321 83
imp 322 83
imp 316 323
imp 324 83
imp 312 325
imp 326 83
imp 308 327
imp 328 83
= 0 101
imp 306 330
= 10 101
imp 332 83
all 333
imp 334 83
+ 317 8
= 336 116
imp 337 83
all 338
imp 339 83
imp 340 83
imp 335 341
imp 342 83
imp 312 343
imp 344 83
imp 331 345
imp 346 83
imp 347 93
imp 329 348
all 349
all 350
all 351
all 352
imp 166 83
imp 354 184
all 355
all 356
+ 116 223
= 8 358
+ 101 223
= 0 360
v n9
+ 362 0
v n8
+ 20 364
= 363 365
imp 366 83
all 367
imp 368 83
+ 364 20
v n7
+ 8 371
= 370 372
= 11 101
imp 374 83
all 375
imp 376 83
hyp
spec 194 0 378
spec 193 20 379
= 274 8
imp 381 83
all 382
imp 383 83
imp 384 83
= 252 8
imp 386 83
all 387
imp 388 83
imp 389 83
= 11 116
imp 391 83
all 392
imp 393 83
imp 390 394
spec 356 20 378
spec 395 0 396
+ 116 371
+ 20 398
+ 399 225
+ 400 364
+ 362 101
+ 401 402
+ 403 8
s 404
+ 405 0
= 406 404
imp 407 83
all 408
imp 409 83
+ 8 360
+ 224 116
+ 411 412
+ 413 371
+ 414 370
+ 415 0
spec 161 416 378
+ 224 371
+ 418 8
+ 419 362
+ 223 116
+ 420 421
+ 422 365
+ 423 273
+ 424 0
= 425 404
imp 426 83
all 427
imp 428 83
= 406 424
imp 430 83
all 431
imp 432 83
+ 224 364
+ 101 434
+ 371 223
+ 435 436
+ 437 362
v n10
+ 439 116
+ 438 440
+ 441 20
s 442
+ 443 0
+ 223 364
+ 445 20
+ 446 439
+ 371 224
+ 447 448
+ 101 362
+ 449 450
+ 451 251
= 444 452
imp 453 83
all 454
imp 455 83
+ 452 0
= 457 8
imp 458 83
all 459
imp 460 83
= 444 8
imp 462 83
all 463
imp 464 83
imp 461 465
imp 456 466
+ 223 362
+ 116 468
+ 364 371
+ 469 470
+ 471 439
v n11
+ 473 224
+ 472 474
+ 475 101
s 476
+ 477 0
= 478 20
imp 479 83
all 480
imp 481 83
= 478 8
imp 483 83
all 484
imp 485 83
imp 97 486
imp 482 487
all 488
+ 358 0
+ 490 364
+ 224 101
+ 491 492
+ 493 372
+ 494 148
s 416
spec 114 496 378
spec 489 495 497
spec 467 416 498
+ 496 1
= 500 495
spec 431 1 378
+ 405 1
= 503 0
* 54 8
* 54 20
* 54 101
* 54 116
* 54 224
* 54 223
* 54 371
* 54 364
+ 512 54
+ 511 513
+ 510 514
+ 509 515
+ 508 516
+ 507 517
+ 506 518
+ 505 519
+ 55 520
= 0 424
= 424 0
+ 512 1
+ 511 524
+ 510 525
+ 509 526
+ 508 527
+ 507 528
+ 216 529
+ 505 530
+ 55 531
* 1 8
* 1 101
* 1 116
* 1 224
* 1 223
* 1 371
* 1 364
+ 539 54
+ 538 540
+ 537 541
+ 536 542
+ 535 543
+ 534 544
+ 506 545
+ 533 546
+ 51 547
+ 532 548
+ 531 547
= 550 520
+ 54 1
= 552 54
* 54 362
+ 554 1
+ 512 555
+ 511 556
+ 510 557
+ 509 558
+ 508 559
+ 534 560
+ 506 561
* 1 362
+ 563 54
+ 539 564
+ 538 565
+ 537 566
+ 536 567
+ 535 568
+ 507 569
+ 216 570
+ 562 571
+ 554 54
+ 512 573
+ 511 574
+ 510 575
+ 509 576
+ 508 577
+ 507 578
+ 506 579
= 572 580
+ 55 562
+ 51 571
+ 582 583
+ 55 580
= 584 585
imp 581 586
imp 553 587
* 54 439
+ 589 1
+ 554 590
+ 512 591
+ 511 592
+ 510 593
+ 509 594
+ 535 595
+ 507 596
* 1 439
+ 598 54
+ 563 599
+ 539 600
+ 538 601
+ 537 602
+ 536 603
+ 508 604
+ 534 605
+ 597 606
= 607 8
+ 55 597
+ 51 606
+ 609 610
+ 55 8
= 611 612
imp 608 613
imp 553 614
all 615
= 552 20
* 54 473
+ 618 1
+ 589 619
+ 554 620
+ 512 621
+ 511 622
+ 510 623
+ 536 624
+ 508 625
* 1 473
+ 627 54
+ 598 628
+ 563 629
+ 539 630
+ 538 631
+ 537 632
+ 509 633
+ 535 634
+ 626 635
= 636 8
+ 55 626
+ 51 635
+ 638 639
= 640 234
imp 637 641
imp 617 642
all 643
all 644
v n12
* 54 646
+ 647 1
+ 618 648
+ 589 649
+ 554 650
+ 512 651
+ 511 652
+ 537 653
+ 509 654
+ 655 101
= 656 8
+ 55 655
+ 51 101
+ 658 659
= 660 234
imp 657 661
imp 617 662
all 663
all 664
all 665
+ 55 116
+ 667 659
= 668 234
imp 228 669
imp 617 670
all 671
all 672
all 673
all 674
+ 54 224
= 676 20
+ 667 232
= 678 234
imp 228 679
imp 677 680
all 681
all 682
all 683
all 684
all 685
spec 243 54 378
spec 686 1 687
spec 675 531 688
spec 666 547 689
spec 645 54 690
spec 616 520 691
spec 588 0 692
spec 3 54 378
mp 553 693 694
+ 530 546
= 696 519
+ 561 570
= 698 579
+ 55 561
+ 51 570
+ 700 701
+ 55 579
= 702 703
imp 699 704
imp 553 705
+ 596 605
= 707 8
+ 55 596
+ 51 605
+ 709 710
= 711 612
imp 708 712
imp 553 713
all 714
+ 625 634
= 716 8
+ 55 625
+ 51 634
+ 718 719
= 720 234
imp 717 721
imp 617 722
all 723
all 724
+ 654 101
= 726 8
+ 55 654
+ 728 659
= 729 234
imp 727 730
imp 617 731
all 732
all 733
all 734
spec 675 530 688
spec 735 546 736
spec 725 54 737
spec 715 519 738
spec 706 8 739
mp 553 740 694
+ 529 545
= 742 518
+ 1 54
= 744 54
+ 560 569
= 746 578
+ 51 560
+ 55 569
+ 748 749
+ 55 578
= 750 751
imp 747 752
imp 745 753
+ 595 604
= 755 8
+ 51 595
+ 55 604
+ 757 758
= 759 612
imp 756 760
imp 745 761
all 762
= 744 20
+ 624 633
= 765 8
+ 51 624
+ 55 633
+ 767 768
= 769 234
imp 766 770
imp 764 771
all 772
all 773
+ 653 101
= 775 8
+ 51 653
+ 55 101
+ 777 778
= 779 234
imp 776 780
imp 764 781
all 782
all 783
all 784
+ 51 116
+ 786 778
= 787 234
imp 228 788
imp 764 789
all 790
all 791
all 792
all 793
+ 1 224
= 795 20
+ 786 232
= 797 234
imp 228 798
imp 796 799
all 800
all 801
all 802
all 803
all 804
spec 243 1 378
spec 805 54 806
spec 794 529 807
spec 785 545 808
spec 774 54 809
spec 763 518 810
spec 754 20 811
spec 6 54 378
mp 745 812 813
+ 528 544
= 815 517
+ 559 568
= 817 577
+ 55 559
+ 51 568
+ 819 820
+ 55 577
= 821 822
imp 818 823
imp 553 824
+ 594 603
= 826 8
+ 55 594
+ 51 603
+ 828 829
= 830 612
imp 827 831
imp 553 832
all 833
+ 623 632
= 835 8
+ 55 623
+ 51 632
+ 837 838
= 839 234
imp 836 840
imp 617 841
all 842
all 843
+ 652 101
= 845 8
+ 55 652
+ 847 659
= 848 234
imp 846 849
imp 617 850
all 851
all 852
all 853
spec 675 528 688
spec 854 544 855
spec 844 54 856
spec 834 517 857
spec 825 101 858
mp 553 859 694
+ 527 543
= 861 516
+ 558 567
= 863 576
+ 55 558
+ 51 567
+ 865 866
+ 55 576
= 867 868
imp 864 869
imp 553 870
+ 593 602
= 872 8
+ 55 593
+ 51 602
+ 874 875
= 876 612
imp 873 877
imp 553 878
all 879
+ 622 631
= 881 8
+ 55 622
+ 51 631
+ 883 884
= 885 234
imp 882 886
imp 617 887
all 888
all 889
+ 651 101
= 891 8
+ 55 651
+ 893 659
= 894 234
imp 892 895
imp 617 896
all 897
all 898
all 899
spec 675 527 688
spec 900 543 901
spec 890 54 902
spec 880 516 903
spec 871 116 904
mp 553 905 694
+ 526 542
= 907 515
+ 557 566
= 909 575
+ 55 557
+ 51 566
+ 911 912
+ 55 575
= 913 914
imp 910 915
imp 553 916
+ 592 601
= 918 8
+ 55 592
+ 51 601
+ 920 921
= 922 612
imp 919 923
imp 553 924
all 925
+ 621 630
= 927 8
+ 55 621
+ 51 630
+ 929 930
= 931 234
imp 928 932
imp 617 933
all 934
all 935
+ 650 101
= 937 8
+ 55 650
+ 939 659
= 940 234
imp 938 941
imp 617 942
all 943
all 944
all 945
spec 675 526 688
spec 946 542 947
spec 936 54 948
spec 926 515 949
spec 917 224 950
mp 553 951 694
+ 525 541
= 953 514
+ 556 565
= 955 574
+ 55 556
+ 51 565
+ 957 958
+ 55 574
= 959 960
imp 956 961
imp 553 962
+ 591 600
= 964 8
+ 55 591
+ 51 600
+ 966 967
= 968 612
imp 965 969
imp 553 970
all 971
+ 620 629
= 973 8
+ 55 620
+ 51 629
+ 975 976
= 977 234
imp 974 978
imp 617 979
all 980
all 981
+ 649 101
= 983 8
+ 55 649
+ 985 659
= 986 234
imp 984 987
imp 617 988
all 989
all 990
all 991
spec 675 525 688
spec 992 541 993
spec 982 54 994
spec 972 514 995
spec 963 223 996
mp 553 997 694
+ 524 540
= 999 513
+ 555 564
= 1001 573
+ 55 555
+ 51 564
+ 1003 1004
+ 55 573
= 1005 1006
imp 1002 1007
imp 553 1008
+ 590 599
= 1010 8
+ 55 590
+ 51 599
+ 1012 1013
= 1014 612
imp 1011 1015
imp 553 1016
all 1017
+ 619 628
= 1019 8
+ 55 619
+ 51 628
+ 1021 1022
= 1023 234
imp 1020 1024
imp 617 1025
all 1026
all 1027
+ 648 101
= 1029 8
+ 55 648
+ 1031 659
= 1032 234
imp 1030 1033
imp 617 1034
all 1035
all 1036
all 1037
spec 675 524 688
spec 1038 540 1039
spec 1028 54 1040
spec 1018 513 1041
spec 1009 371 1042
mp 553 1043 694
+ 55 1
+ 51 54
+ 1045 1046
+ 55 54
= 1047 1048
imp 745 1049
imp 553 1050
= 744 8
= 1047 612
imp 1052 1053
imp 553 1054
all 1055
= 1047 234
imp 1052 1057
imp 617 1058
all 1059
all 1060
+ 1 101
= 1062 8
+ 1045 659
= 1064 234
imp 1063 1065
imp 617 1066
all 1067
all 1068
all 1069
spec 675 1 688
spec 1070 54 1071
spec 1061 54 1072
spec 1056 54 1073
spec 1051 364 1074
mp 553 1075 694
mp 745 1076 813
mp 1000 1044 1077
mp 954 998 1078
mp 908 952 1079
mp 862 906 1080
mp 816 860 1081
mp 743 814 1082
mp 697 741 1083
mp 551 695 1084
= 148 548
= 494 532
+ 505 562
= 423 1088
= 273 0
+ 1088 0
= 424 1091
imp 1090 1092
imp 1089 1093
= 451 8
= 251 0
= 452 11
imp 1096 1097
imp 1095 1098
all 1099
+ 371 362
+ 1101 101
+ 1102 473
+ 364 223
+ 1103 1104
+ 116 439
+ 1105 1106
= 1107 8
+ 1107 20
= 1109 11
imp 204 1110
imp 1108 1111
all 1112
all 1113
spec 211 494 378
spec 1114 148 1115
spec 1100 532 1116
spec 1094 548 1117
= 423 0
+ 538 524
+ 510 1120
+ 509 1121
+ 508 1122
+ 507 1123
+ 216 1124
+ 533 1125
+ 55 1126
+ 539 1
+ 511 1128
+ 537 1129
+ 536 1130
+ 535 1131
+ 534 1132
+ 216 1133
+ 505 1134
+ 51 1135
+ 1127 1136
+ 1126 1135
= 1138 531
+ 539 555
+ 511 1140
+ 510 1141
+ 509 1142
+ 508 1143
+ 534 1144
+ 216 1145
+ 563 1
+ 512 1147
+ 538 1148
+ 537 1149
+ 536 1150
+ 535 1151
+ 534 1152
+ 506 1153
+ 1146 1154
= 1155 562
+ 55 1146
+ 51 1154
+ 1157 1158
= 1159 582
imp 1156 1160
imp 553 1161
+ 563 590
+ 512 1163
+ 511 1164
+ 510 1165
+ 509 1166
+ 535 1167
+ 534 1168
+ 598 1
+ 554 1170
+ 539 1171
+ 538 1172
+ 537 1173
+ 536 1174
+ 535 1175
+ 507 1176
+ 1169 1177
= 1178 8
+ 55 1169
+ 51 1177
+ 1180 1181
= 1182 612
imp 1179 1183
imp 553 1184
all 1185
+ 598 619
+ 554 1187
+ 512 1188
+ 511 1189
+ 510 1190
+ 536 1191
+ 535 1192
+ 627 1
+ 589 1194
+ 563 1195
+ 539 1196
+ 538 1197
+ 537 1198
+ 536 1199
+ 508 1200
+ 1193 1201
= 1202 8
+ 55 1193
+ 51 1201
+ 1204 1205
= 1206 234
imp 1203 1207
imp 617 1208
all 1209
all 1210
+ 627 648
+ 589 1212
+ 554 1213
+ 512 1214
+ 511 1215
+ 537 1216
+ 536 1217
+ 1218 101
= 1219 8
+ 55 1218
+ 1221 659
= 1222 234
imp 1220 1223
imp 617 1224
all 1225
all 1226
all 1227
spec 675 1126 688
spec 1228 1135 1229
spec 1211 54 1230
spec 1186 531 1231
spec 1162 0 1232
mp 553 1233 694
+ 1125 1134
= 1235 530
+ 1145 1153
= 1237 561
+ 51 1145
+ 55 1153
+ 1239 1240
= 1241 700
imp 1238 1242
imp 745 1243
+ 1168 1176
= 1245 8
+ 51 1168
+ 55 1176
+ 1247 1248
= 1249 612
imp 1246 1250
imp 745 1251
all 1252
+ 1192 1200
= 1254 8
+ 51 1192
+ 55 1200
+ 1256 1257
= 1258 234
imp 1255 1259
imp 764 1260
all 1261
all 1262
+ 1217 101
= 1264 8
+ 51 1217
+ 1266 778
= 1267 234
imp 1265 1268
imp 764 1269
all 1270
all 1271
all 1272
spec 794 1125 807
spec 1273 1134 1274
spec 1263 54 1275
spec 1253 530 1276
spec 1244 8 1277
mp 745 1278 813
+ 1124 1133
= 1280 529
+ 1 1
= 1282 1
+ 1144 1152
= 1284 560
+ 51 1144
+ 51 1152
+ 1286 1287
= 1288 748
imp 1285 1289
imp 1283 1290
+ 1167 1175
= 1292 8
+ 51 1167
+ 51 1175
+ 1294 1295
+ 51 8
= 1296 1297
imp 1293 1298
imp 1283 1299
all 1300
= 1282 20
+ 1191 1199
= 1303 8
+ 51 1191
+ 51 1199
+ 1305 1306
= 1307 234
imp 1304 1308
imp 1302 1309
all 1310
all 1311
+ 1216 101
= 1313 8
+ 51 1216
+ 1315 659
= 1316 234
imp 1314 1317
imp 1302 1318
all 1319
all 1320
all 1321
+ 786 659
= 1323 234
imp 228 1324
imp 1302 1325
all 1326
all 1327
all 1328
all 1329
spec 805 1 806
spec 1330 1124 1331
spec 1322 1133 1332
spec 1312 1 1333
spec 1301 529 1334
spec 1291 20 1335
spec 3 1 378
mp 1283 1336 1337
+ 1123 1132
= 1339 528
+ 1143 1151
= 1341 559
+ 55 1143
+ 51 1151
+ 1343 1344
= 1345 819
imp 1342 1346
imp 553 1347
+ 1166 1174
= 1349 8
+ 55 1166
+ 51 1174
+ 1351 1352
= 1353 612
imp 1350 1354
imp 553 1355
all 1356
+ 1190 1198
= 1358 8
+ 55 1190
+ 51 1198
+ 1360 1361
= 1362 234
imp 1359 1363
imp 617 1364
all 1365
all 1366
+ 1215 101
= 1368 8
+ 55 1215
+ 1370 659
= 1371 234
imp 1369 1372
imp 617 1373
all 1374
all 1375
all 1376
spec 675 1123 688
spec 1377 1132 1378
spec 1367 54 1379
spec 1357 528 1380
spec 1348 101 1381
mp 553 1382 694
+ 1122 1131
= 1384 527
+ 1142 1150
= 1386 558
+ 55 1142
+ 51 1150
+ 1388 1389
= 1390 865
imp 1387 1391
imp 553 1392
+ 1165 1173
= 1394 8
+ 55 1165
+ 51 1173
+ 1396 1397
= 1398 612
imp 1395 1399
imp 553 1400
all 1401
+ 1189 1197
= 1403 8
+ 55 1189
+ 51 1197
+ 1405 1406
= 1407 234
imp 1404 1408
imp 617 1409
all 1410
all 1411
+ 1214 101
= 1413 8
+ 55 1214
+ 1415 659
= 1416 234
imp 1414 1417
imp 617 1418
all 1419
all 1420
all 1421
spec 675 1122 688
spec 1422 1131 1423
spec 1412 54 1424
spec 1402 527 1425
spec 1393 116 1426
mp 553 1427 694
+ 1121 1130
= 1429 526
+ 1141 1149
= 1431 557
+ 55 1141
+ 51 1149
+ 1433 1434
= 1435 911
imp 1432 1436
imp 553 1437
+ 1164 1172
= 1439 8
+ 55 1164
+ 51 1172
+ 1441 1442
= 1443 612
imp 1440 1444
imp 553 1445
all 1446
+ 1188 1196
= 1448 8
+ 55 1188
+ 51 1196
+ 1450 1451
= 1452 234
imp 1449 1453
imp 617 1454
all 1455
all 1456
+ 1213 101
= 1458 8
+ 55 1213
+ 1460 659
= 1461 234
imp 1459 1462
imp 617 1463
all 1464
all 1465
all 1466
spec 675 1121 688
spec 1467 1130 1468
spec 1457 54 1469
spec 1447 526 1470
spec 1438 224 1471
mp 553 1472 694
+ 1120 1129
= 1474 525
+ 1140 1148
= 1476 556
+ 55 1140
+ 51 1148
+ 1478 1479
= 1480 957
imp 1477 1481
imp 553 1482
+ 1163 1171
= 1484 8
+ 55 1163
+ 51 1171
+ 1486 1487
= 1488 612
imp 1485 1489
imp 553 1490
all 1491
+ 1187 1195
= 1493 8
+ 55 1187
+ 51 1195
+ 1495 1496
= 1497 234
imp 1494 1498
imp 617 1499
all 1500
all 1501
+ 1212 101
= 1503 8
+ 55 1212
+ 1505 659
= 1506 234
imp 1504 1507
imp 617 1508
all 1509
all 1510
all 1511
spec 675 1120 688
spec 1512 1129 1513
spec 1502 54 1514
spec 1492 525 1515
spec 1483 223 1516
mp 553 1517 694
+ 524 1128
= 1519 524
+ 555 1147
= 1521 555
+ 51 555
+ 55 1147
+ 1523 1524
= 1525 1003
imp 1522 1526
imp 745 1527
+ 590 1170
= 1529 8
+ 51 590
+ 55 1170
+ 1531 1532
= 1533 612
imp 1530 1534
imp 745 1535
all 1536
+ 619 1194
= 1538 8
+ 51 619
+ 55 1194
+ 1540 1541
= 1542 234
imp 1539 1543
imp 764 1544
all 1545
all 1546
+ 51 648
+ 1548 778
= 1549 234
imp 1030 1550
imp 764 1551
all 1552
all 1553
all 1554
spec 794 524 807
spec 1555 1128 1556
spec 1547 54 1557
spec 1537 524 1558
spec 1528 371 1559
mp 745 1560 813
+ 51 1
+ 1045 1562
= 1563 1045
imp 1283 1564
imp 553 1565
= 1282 8
= 1563 612
imp 1567 1568
imp 553 1569
all 1570
= 1563 234
imp 1567 1572
imp 617 1573
all 1574
all 1575
spec 1070 1 1071
spec 1576 54 1577
spec 1571 1 1578
spec 1566 364 1579
mp 553 1580 694
mp 1283 1581 1337
mp 1520 1561 1582
mp 1475 1518 1583
mp 1430 1473 1584
mp 1385 1428 1585
mp 1340 1383 1586
mp 1281 1338 1587
mp 1236 1279 1588
mp 1139 1234 1589
= 372 1136
= 493 1127
+ 505 1146
= 422 1593
= 365 0
+ 1593 0
= 423 1596
imp 1595 1597
imp 1594 1598
= 449 8
= 450 0
= 451 11
imp 1601 1602
imp 1600 1603
all 1604
= 1105 8
+ 1105 20
= 1607 11
imp 204 1608
imp 1606 1609
all 1610
all 1611
spec 211 493 378
spec 1612 372 1613
spec 1605 1127 1614
spec 1599 1136 1615
= 422 0
+ 536 1121
+ 508 1618
+ 534 1619
+ 216 1620
+ 533 1621
+ 55 1622
+ 538 1128
+ 537 1624
+ 509 1625
+ 535 1626
+ 507 1627
+ 216 1628
+ 533 1629
+ 51 1630
+ 1623 1631
+ 1622 1630
= 1633 1126
+ 537 1141
+ 509 1635
+ 535 1636
+ 534 1637
+ 216 1638
+ 539 1147
+ 538 1640
+ 510 1641
+ 536 1642
+ 508 1643
+ 534 1644
+ 216 1645
+ 1639 1646
= 1647 1146
+ 55 1639
+ 51 1646
+ 1649 1650
= 1651 1157
imp 1648 1652
imp 553 1653
+ 538 1164
+ 510 1655
+ 536 1656
+ 535 1657
+ 534 1658
+ 563 1170
+ 539 1660
+ 511 1661
+ 537 1662
+ 509 1663
+ 535 1664
+ 534 1665
+ 1659 1666
= 1667 8
+ 55 1659
+ 51 1666
+ 1669 1670
= 1671 612
imp 1668 1672
imp 553 1673
all 1674
+ 539 1188
+ 511 1676
+ 537 1677
+ 536 1678
+ 535 1679
+ 598 1194
+ 563 1681
+ 512 1682
+ 538 1683
+ 510 1684
+ 536 1685
+ 535 1686
+ 1680 1687
= 1688 8
+ 55 1680
+ 51 1687
+ 1690 1691
= 1692 234
imp 1689 1693
imp 617 1694
all 1695
all 1696
+ 563 1213
+ 512 1698
+ 538 1699
+ 537 1700
+ 536 1701
+ 1702 101
= 1703 8
+ 55 1702
+ 1705 659
= 1706 234
imp 1704 1707
imp 617 1708
all 1709
all 1710
all 1711
spec 675 1622 688
spec 1712 1630 1713
spec 1697 54 1714
spec 1675 1126 1715
spec 1654 0 1716
mp 553 1717 694
+ 1621 1629
= 1719 1125
+ 1638 1645
= 1721 1145
+ 51 1638
+ 51 1645
+ 1723 1724
= 1725 1239
imp 1722 1726
imp 1283 1727
+ 1658 1665
= 1729 8
+ 51 1658
+ 51 1665
+ 1731 1732
= 1733 1297
imp 1730 1734
imp 1283 1735
all 1736
+ 1679 1686
= 1738 8
+ 51 1679
+ 51 1686
+ 1740 1741
= 1742 234
imp 1739 1743
imp 1302 1744
all 1745
all 1746
+ 1701 101
= 1748 8
+ 51 1701
+ 1750 659
= 1751 234
imp 1749 1752
imp 1302 1753
all 1754
all 1755
all 1756
spec 1330 1621 1331
spec 1757 1629 1758
spec 1747 1 1759
spec 1737 1125 1760
spec 1728 8 1761
mp 1283 1762 1337
+ 1620 1628
= 1764 1124
+ 1637 1644
= 1766 1144
+ 51 1637
+ 51 1644
+ 1768 1769
= 1770 1286
imp 1767 1771
imp 1283 1772
+ 1657 1664
= 1774 8
+ 51 1657
+ 51 1664
+ 1776 1777
= 1778 1297
imp 1775 1779
imp 1283 1780
all 1781
+ 1678 1685
= 1783 8
+ 51 1678
+ 51 1685
+ 1785 1786
= 1787 234
imp 1784 1788
imp 1302 1789
all 1790
all 1791
+ 1700 101
= 1793 8
+ 51 1700
+ 1795 659
= 1796 234
imp 1794 1797
imp 1302 1798
all 1799
all 1800
all 1801
spec 1330 1620 1331
spec 1802 1628 1803
spec 1792 1 1804
spec 1782 1124 1805
spec 1773 20 1806
mp 1283 1807 1337
+ 1619 1627
= 1809 1123
+ 1636 1643
= 1811 1143
+ 51 1636
+ 55 1643
+ 1813 1814
= 1815 1343
imp 1812 1816
imp 745 1817
+ 1656 1663
= 1819 8
+ 51 1656
+ 55 1663
+ 1821 1822
= 1823 612
imp 1820 1824
imp 745 1825
all 1826
+ 1677 1684
= 1828 8
+ 51 1677
+ 55 1684
+ 1830 1831
= 1832 234
imp 1829 1833
imp 764 1834
all 1835
all 1836
+ 1699 101
= 1838 8
+ 51 1699
+ 1840 778
= 1841 234
imp 1839 1842
imp 764 1843
all 1844
all 1845
all 1846
spec 794 1619 807
spec 1847 1627 1848
spec 1837 54 1849
spec 1827 1123 1850
spec 1818 101 1851
mp 745 1852 813
+ 1618 1626
= 1854 1122
+ 1635 1642
= 1856 1142
+ 55 1635
+ 51 1642
+ 1858 1859
= 1860 1388
imp 1857 1861
imp 553 1862
+ 1655 1662
= 1864 8
+ 55 1655
+ 51 1662
+ 1866 1867
= 1868 612
imp 1865 1869
imp 553 1870
all 1871
+ 1676 1683
= 1873 8
+ 55 1676
+ 51 1683
+ 1875 1876
= 1877 234
imp 1874 1878
imp 617 1879
all 1880
all 1881
+ 1698 101
= 1883 8
+ 55 1698
+ 1885 659
= 1886 234
imp 1884 1887
imp 617 1888
all 1889
all 1890
all 1891
spec 675 1618 688
spec 1892 1626 1893
spec 1882 54 1894
spec 1872 1122 1895
spec 1863 116 1896
mp 553 1897 694
+ 1121 1625
= 1899 1121
+ 1141 1641
= 1901 1141
+ 51 1141
+ 55 1641
+ 1903 1904
= 1905 1433
imp 1902 1906
imp 745 1907
+ 1164 1661
= 1909 8
+ 51 1164
+ 55 1661
+ 1911 1912
= 1913 612
imp 1910 1914
imp 745 1915
all 1916
+ 1188 1682
= 1918 8
+ 51 1188
+ 55 1682
+ 1920 1921
= 1922 234
imp 1919 1923
imp 764 1924
all 1925
all 1926
+ 51 1213
+ 1928 778
= 1929 234
imp 1459 1930
imp 764 1931
all 1932
all 1933
all 1934
spec 794 1121 807
spec 1935 1625 1936
spec 1927 54 1937
spec 1917 1121 1938
spec 1908 224 1939
mp 745 1940 813
+ 1120 1624
= 1942 1120
+ 1140 1640
= 1944 1140
+ 51 1640
+ 1478 1946
= 1947 1478
imp 1945 1948
imp 553 1949
+ 1163 1660
= 1951 8
+ 51 1660
+ 1486 1953
= 1954 612
imp 1952 1955
imp 553 1956
all 1957
+ 1187 1681
= 1959 8
+ 51 1681
+ 1495 1961
= 1962 234
imp 1960 1963
imp 617 1964
all 1965
all 1966
spec 1512 1624 1513
spec 1967 54 1968
spec 1958 1120 1969
spec 1950 223 1970
mp 553 1971 694
+ 51 1147
+ 1523 1973
= 1974 1523
imp 1522 1975
imp 1283 1976
+ 51 1170
+ 1531 1978
= 1979 1297
imp 1530 1980
imp 1283 1981
all 1982
+ 51 1194
+ 1540 1984
= 1985 234
imp 1539 1986
imp 1302 1987
all 1988
all 1989
+ 1548 659
= 1991 234
imp 1030 1992
imp 1302 1993
all 1994
all 1995
all 1996
spec 1330 524 1331
spec 1997 1128 1998
spec 1990 1 1999
spec 1983 524 2000
spec 1977 371 2001
mp 1283 2002 1337
mp 1520 2003 1582
mp 1943 1972 2004
mp 1900 1941 2005
mp 1855 1898 2006
mp 1810 1853 2007
mp 1765 1808 2008
mp 1720 1763 2009
mp 1634 1718 2010
= 492 1631
= 491 1623
+ 505 1639
= 420 2014
= 421 0
+ 2014 0
= 422 2017
imp 2016 2018
imp 2015 2019
= 447 8
= 448 0
= 449 11
imp 2022 2023
imp 2021 2024
all 2025
= 1103 8
+ 1103 20
= 2028 11
imp 204 2029
imp 2027 2030
all 2031
all 2032
spec 211 491 378
spec 2033 492 2034
spec 2026 1623 2035
spec 2020 1631 2036
= 420 0
+ 510 1624
+ 536 2039
+ 508 2040
+ 534 2041
+ 216 2042
+ 533 2043
+ 55 2044
+ 537 1120
+ 536 2046
+ 535 2047
+ 534 2048
+ 216 2049
+ 533 2050
+ 51 2051
+ 2045 2052
+ 2044 2051
= 2054 1622
+ 511 1640
+ 537 2056
+ 509 2057
+ 535 2058
+ 534 2059
+ 216 2060
+ 538 1140
+ 537 2062
+ 536 2063
+ 535 2064
+ 534 2065
+ 216 2066
+ 2061 2067
= 2068 1639
+ 55 2061
+ 51 2067
+ 2070 2071
= 2072 1649
imp 2069 2073
imp 553 2074
+ 512 1660
+ 538 2076
+ 510 2077
+ 536 2078
+ 535 2079
+ 534 2080
+ 539 1163
+ 538 2082
+ 537 2083
+ 536 2084
+ 535 2085
+ 534 2086
+ 2081 2087
= 2088 8
+ 55 2081
+ 51 2087
+ 2090 2091
= 2092 612
imp 2089 2093
imp 553 2094
all 2095
+ 554 1681
+ 539 2097
+ 511 2098
+ 537 2099
+ 536 2100
+ 535 2101
+ 563 1187
+ 539 2103
+ 538 2104
+ 537 2105
+ 536 2106
+ 535 2107
+ 2102 2108
= 2109 8
+ 55 2102
+ 51 2108
+ 2111 2112
= 2113 234
imp 2110 2114
imp 617 2115
all 2116
all 2117
* 1 646
+ 2119 1
+ 627 2120
+ 589 2121
+ 563 2122
+ 512 2123
+ 538 2124
+ 537 2125
+ 536 2126
+ 2127 101
= 2128 8
+ 55 2127
+ 2130 659
= 2131 234
imp 2129 2132
imp 617 2133
all 2134
all 2135
all 2136
spec 675 2044 688
spec 2137 2051 2138
spec 2118 54 2139
spec 2096 1622 2140
spec 2075 0 2141
mp 553 2142 694
+ 2043 2050
= 2144 1621
+ 2060 2066
= 2146 1638
+ 51 2060
+ 51 2066
+ 2148 2149
= 2150 1723
imp 2147 2151
imp 1283 2152
+ 2080 2086
= 2154 8
+ 51 2080
+ 51 2086
+ 2156 2157
= 2158 1297
imp 2155 2159
imp 1283 2160
all 2161
+ 2101 2107
= 2163 8
+ 51 2101
+ 51 2107
+ 2165 2166
= 2167 234
imp 2164 2168
imp 1302 2169
all 2170
all 2171
+ 2126 101
= 2173 8
+ 51 2126
+ 2175 659
= 2176 234
imp 2174 2177
imp 1302 2178
all 2179
all 2180
all 2181
spec 1330 2043 1331
spec 2182 2050 2183
spec 2172 1 2184
spec 2162 1621 2185
spec 2153 8 2186
mp 1283 2187 1337
+ 2042 2049
= 2189 1620
+ 2059 2065
= 2191 1637
+ 51 2059
+ 51 2065
+ 2193 2194
= 2195 1768
imp 2192 2196
imp 1283 2197
+ 2079 2085
= 2199 8
+ 51 2079
+ 51 2085
+ 2201 2202
= 2203 1297
imp 2200 2204
imp 1283 2205
all 2206
+ 2100 2106
= 2208 8
+ 51 2100
+ 51 2106
+ 2210 2211
= 2212 234
imp 2209 2213
imp 1302 2214
all 2215
all 2216
+ 2125 101
= 2218 8
+ 51 2125
+ 2220 659
= 2221 234
imp 2219 2222
imp 1302 2223
all 2224
all 2225
all 2226
spec 1330 2042 1331
spec 2227 2049 2228
spec 2217 1 2229
spec 2207 1620 2230
spec 2198 20 2231
mp 1283 2232 1337
+ 2041 2048
= 2234 1619
+ 2058 2064
= 2236 1636
+ 51 2058
+ 51 2064
+ 2238 2239
= 2240 1813
imp 2237 2241
imp 1283 2242
+ 2078 2084
= 2244 8
+ 51 2078
+ 51 2084
+ 2246 2247
= 2248 1297
imp 2245 2249
imp 1283 2250
all 2251
+ 2099 2105
= 2253 8
+ 51 2099
+ 51 2105
+ 2255 2256
= 2257 234
imp 2254 2258
imp 1302 2259
all 2260
all 2261
+ 2124 101
= 2263 8
+ 51 2124
+ 2265 659
= 2266 234
imp 2264 2267
imp 1302 2268
all 2269
all 2270
all 2271
spec 1330 2041 1331
spec 2272 2048 2273
spec 2262 1 2274
spec 2252 1619 2275
spec 2243 101 2276
mp 1283 2277 1337
+ 2040 2047
= 2279 1618
+ 2057 2063
= 2281 1635
+ 55 2057
+ 51 2063
+ 2283 2284
= 2285 1858
imp 2282 2286
imp 553 2287
+ 2077 2083
= 2289 8
+ 55 2077
+ 51 2083
+ 2291 2292
= 2293 612
imp 2290 2294
imp 553 2295
all 2296
+ 2098 2104
= 2298 8
+ 55 2098
+ 51 2104
+ 2300 2301
= 2302 234
imp 2299 2303
imp 617 2304
all 2305
all 2306
+ 2123 101
= 2308 8
+ 55 2123
+ 2310 659
= 2311 234
imp 2309 2312
imp 617 2313
all 2314
all 2315
all 2316
spec 675 2040 688
spec 2317 2047 2318
spec 2307 54 2319
spec 2297 1618 2320
spec 2288 116 2321
mp 553 2322 694
+ 2039 2046
= 2324 1121
+ 2056 2062
= 2326 1141
+ 51 2056
+ 51 2062
+ 2328 2329
= 2330 1903
imp 2327 2331
imp 1283 2332
+ 2076 2082
= 2334 8
+ 51 2076
+ 51 2082
+ 2336 2337
= 2338 1297
imp 2335 2339
imp 1283 2340
all 2341
+ 2097 2103
= 2343 8
+ 51 2097
+ 51 2103
+ 2345 2346
= 2347 234
imp 2344 2348
imp 1302 2349
all 2350
all 2351
+ 2122 101
= 2353 8
+ 51 2122
+ 2355 659
= 2356 234
imp 2354 2357
imp 1302 2358
all 2359
all 2360
all 2361
spec 1330 2039 1331
spec 2362 2046 2363
spec 2352 1 2364
spec 2342 1121 2365
spec 2333 224 2366
mp 1283 2367 1337
+ 1624 1120
= 2369 1120
+ 1640 1140
= 2371 1140
+ 55 1640
+ 51 1140
+ 2373 2374
= 2375 1478
imp 2372 2376
imp 553 2377
+ 1660 1163
= 2379 8
+ 55 1660
+ 51 1163
+ 2381 2382
= 2383 612
imp 2380 2384
imp 553 2385
all 2386
+ 1681 1187
= 2388 8
+ 55 1681
+ 51 1187
+ 2390 2391
= 2392 234
imp 2389 2393
imp 617 2394
all 2395
all 2396
+ 2121 101
= 2398 8
+ 55 2121
+ 2400 659
= 2401 234
imp 2399 2402
imp 617 2403
all 2404
all 2405
all 2406
spec 675 1624 688
spec 2407 1120 2408
spec 2397 54 2409
spec 2387 1120 2410
spec 2378 223 2411
mp 553 2412 694
+ 1128 524
= 2414 524
+ 1147 555
= 2416 555
+ 1973 1523
= 2418 1523
imp 2417 2419
imp 1283 2420
+ 1170 590
= 2422 8
+ 1978 1531
= 2424 1297
imp 2423 2425
imp 1283 2426
all 2427
+ 1194 619
= 2429 8
+ 1984 1540
= 2431 234
imp 2430 2432
imp 1302 2433
all 2434
all 2435
+ 2120 101
= 2437 8
+ 51 2120
+ 2439 659
= 2440 234
imp 2438 2441
imp 1302 2442
all 2443
all 2444
all 2445
spec 1330 1128 1331
spec 2446 524 2447
spec 2436 1 2448
spec 2428 524 2449
spec 2421 371 2450
mp 1283 2451 1337
+ 1562 1045
= 2453 1045
imp 1283 2454
imp 745 2455
= 2453 612
imp 1567 2457
imp 745 2458
all 2459
= 2453 234
imp 1567 2461
imp 764 2462
all 2463
all 2464
+ 1562 778
= 2466 234
imp 1063 2467
imp 764 2468
all 2469
all 2470
all 2471
spec 794 1 807
spec 2472 1 2473
spec 2465 54 2474
spec 2460 1 2475
spec 2456 364 2476
mp 745 2477 813
mp 1283 2478 1337
mp 2415 2452 2479
mp 2370 2413 2480
mp 2325 2368 2481
mp 2280 2323 2482
mp 2235 2278 2483
mp 2190 2233 2484
mp 2145 2188 2485
mp 2055 2143 2486
= 364 2052
= 490 2045
+ 505 2061
= 419 2490
= 362 0
+ 2490 0
= 420 2493
imp 2492 2494
imp 2491 2495
= 446 8
= 439 0
= 447 11
imp 2498 2499
imp 2497 2500
all 2501
= 1102 8
+ 1102 20
= 2504 11
imp 204 2505
imp 2503 2506
all 2507
all 2508
spec 211 490 378
spec 2509 364 2510
spec 2502 2045 2511
spec 2496 2052 2512
= 419 0
+ 51 2044
+ 536 1625
+ 535 2516
+ 534 2517
+ 216 2518
+ 533 2519
+ 55 2520
+ 2515 2521
+ 2044 2520
= 2523 2044
+ 537 1641
+ 536 2525
+ 535 2526
+ 534 2527
+ 216 2528
+ 2061 2529
= 2530 2061
+ 51 2061
+ 55 2529
+ 2532 2533
= 2534 2070
imp 2531 2535
imp 745 2536
+ 538 1661
+ 537 2538
+ 536 2539
+ 535 2540
+ 534 2541
+ 2081 2542
= 2543 8
+ 51 2081
+ 55 2542
+ 2545 2546
= 2547 612
imp 2544 2548
imp 745 2549
all 2550
+ 539 1682
+ 538 2552
+ 537 2553
+ 536 2554
+ 535 2555
+ 2102 2556
= 2557 8
+ 51 2102
+ 55 2556
+ 2559 2560
= 2561 234
imp 2558 2562
imp 764 2563
all 2564
all 2565
+ 51 2127
+ 2567 778
= 2568 234
imp 2129 2569
imp 764 2570
all 2571
all 2572
all 2573
spec 794 2044 807
spec 2574 2520 2575
spec 2566 54 2576
spec 2551 2044 2577
spec 2537 0 2578
mp 745 2579 813
+ 2043 2519
= 2581 2043
+ 2060 2528
= 2583 2060
+ 51 2528
+ 2148 2585
= 2586 2148
imp 2584 2587
imp 1283 2588
+ 2080 2541
= 2590 8
+ 51 2541
+ 2156 2592
= 2593 1297
imp 2591 2594
imp 1283 2595
all 2596
+ 2101 2555
= 2598 8
+ 51 2555
+ 2165 2600
= 2601 234
imp 2599 2602
imp 1302 2603
all 2604
all 2605
spec 2182 2519 2183
spec 2606 1 2607
spec 2597 2043 2608
spec 2589 8 2609
mp 1283 2610 1337
+ 2042 2518
= 2612 2042
+ 2059 2527
= 2614 2059
+ 51 2527
+ 2193 2616
= 2617 2193
imp 2615 2618
imp 1283 2619
+ 2079 2540
= 2621 8
+ 51 2540
+ 2201 2623
= 2624 1297
imp 2622 2625
imp 1283 2626
all 2627
+ 2100 2554
= 2629 8
+ 51 2554
+ 2210 2631
= 2632 234
imp 2630 2633
imp 1302 2634
all 2635
all 2636
spec 2227 2518 2228
spec 2637 1 2638
spec 2628 2042 2639
spec 2620 20 2640
mp 1283 2641 1337
+ 2041 2517
= 2643 2041
+ 2058 2526
= 2645 2058
+ 51 2526
+ 2238 2647
= 2648 2238
imp 2646 2649
imp 1283 2650
+ 2078 2539
= 2652 8
+ 51 2539
+ 2246 2654
= 2655 1297
imp 2653 2656
imp 1283 2657
all 2658
+ 2099 2553
= 2660 8
+ 51 2553
+ 2255 2662
= 2663 234
imp 2661 2664
imp 1302 2665
all 2666
all 2667
spec 2272 2517 2273
spec 2668 1 2669
spec 2659 2041 2670
spec 2651 101 2671
mp 1283 2672 1337
+ 2040 2516
= 2674 2040
+ 2057 2525
= 2676 2057
+ 51 2525
+ 2283 2678
= 2679 2283
imp 2677 2680
imp 553 2681
+ 2077 2538
= 2683 8
+ 51 2538
+ 2291 2685
= 2686 612
imp 2684 2687
imp 553 2688
all 2689
+ 2098 2552
= 2691 8
+ 51 2552
+ 2300 2693
= 2694 234
imp 2692 2695
imp 617 2696
all 2697
all 2698
spec 2317 2516 2318
spec 2699 54 2700
spec 2690 2040 2701
spec 2682 116 2702
mp 553 2703 694
+ 2039 1625
= 2705 2039
+ 2056 1641
= 2707 2056
+ 51 1641
+ 2328 2709
= 2710 2328
imp 2708 2711
imp 1283 2712
+ 2076 1661
= 2714 8
+ 51 1661
+ 2336 2716
= 2717 1297
imp 2715 2718
imp 1283 2719
all 2720
+ 2097 1682
= 2722 8
+ 51 1682
+ 2345 2724
= 2725 234
imp 2723 2726
imp 1302 2727
all 2728
all 2729
spec 2362 1625 2363
spec 2730 1 2731
spec 2721 2039 2732
spec 2713 224 2733
mp 1283 2734 1337
+ 1624 1624
= 2736 1624
+ 1640 1640
= 2738 1640
+ 2373 1946
= 2740 2373
imp 2739 2741
imp 553 2742
+ 1660 1660
= 2744 8
+ 2381 1953
= 2746 612
imp 2745 2747
imp 553 2748
all 2749
+ 1681 1681
= 2751 8
+ 2390 1961
= 2753 234
imp 2752 2754
imp 617 2755
all 2756
all 2757
spec 2407 1624 2408
spec 2758 54 2759
spec 2750 1624 2760
spec 2743 223 2761
mp 553 2762 694
+ 1128 1128
= 2764 1128
+ 1147 1147
= 2766 1147
+ 1973 1973
= 2768 1973
imp 2767 2769
imp 1283 2770
+ 1170 1170
= 2772 8
+ 1978 1978
= 2774 1297
imp 2773 2775
imp 1283 2776
all 2777
+ 1194 1194
= 2779 8
+ 1984 1984
= 2781 234
imp 2780 2782
imp 1302 2783
all 2784
all 2785
spec 2446 1128 2447
spec 2786 1 2787
spec 2778 1128 2788
spec 2771 371 2789
mp 1283 2790 1337
+ 1562 1562
= 2792 1562
imp 1283 2793
imp 1283 2794
= 2792 1297
imp 1567 2796
imp 1283 2797
all 2798
= 2792 234
imp 1567 2800
imp 1302 2801
all 2802
all 2803
+ 1562 659
= 2805 234
imp 1063 2806
imp 1302 2807
all 2808
all 2809
all 2810
spec 1330 1 1331
spec 2811 1 2812
spec 2804 1 2813
spec 2799 1 2814
spec 2795 364 2815
mp 1283 2816 1337
mp 1283 2817 1337
mp 2765 2791 2818
mp 2737 2763 2819
mp 2706 2735 2820
mp 2675 2704 2821
mp 2644 2673 2822
mp 2613 2642 2823
mp 2582 2611 2824
mp 2524 2580 2825
= 0 2521
= 358 2515
+ 533 2061
= 418 2829
+ 2829 0
= 419 2831
imp 93 2832
imp 2830 2833
= 445 8
= 446 11
imp 204 2836
imp 2835 2837
all 2838
= 1101 8
+ 1101 20
= 2841 11
imp 204 2842
imp 2840 2843
all 2844
all 2845
spec 211 358 378
spec 2846 0 2847
spec 2839 2515 2848
spec 2834 2521 2849
= 418 0
+ 508 2516
+ 534 2852
+ 216 2853
+ 533 2854
+ 51 2855
+ 535 2040
+ 534 2857
+ 216 2858
+ 533 2859
+ 51 2860
+ 2856 2861
+ 2855 2860
= 2863 2044
+ 509 2525
+ 535 2865
+ 534 2866
+ 216 2867
+ 536 2057
+ 535 2869
+ 534 2870
+ 216 2871
+ 2868 2872
= 2873 2061
+ 51 2868
+ 51 2872
+ 2875 2876
= 2877 2532
imp 2874 2878
imp 1283 2879
+ 510 2538
+ 536 2881
+ 535 2882
+ 534 2883
+ 537 2077
+ 536 2885
+ 535 2886
+ 534 2887
+ 2884 2888
= 2889 8
+ 51 2884
+ 51 2888
+ 2891 2892
= 2893 1297
imp 2890 2894
imp 1283 2895
all 2896
+ 511 2552
+ 537 2898
+ 536 2899
+ 535 2900
+ 538 2098
+ 537 2902
+ 536 2903
+ 535 2904
+ 2901 2905
= 2906 8
+ 51 2901
+ 51 2905
+ 2908 2909
= 2910 234
imp 2907 2911
imp 1302 2912
all 2913
all 2914
+ 598 2121
+ 563 2916
+ 512 2917
+ 538 2918
+ 537 2919
+ 536 2920
+ 2921 101
= 2922 8
+ 51 2921
+ 2924 659
= 2925 234
imp 2923 2926
imp 1302 2927
all 2928
all 2929
all 2930
spec 1330 2855 1331
spec 2931 2860 2932
spec 2915 1 2933
spec 2897 2044 2934
spec 2880 0 2935
mp 1283 2936 1337
+ 2854 2859
= 2938 2043
+ 2867 2871
= 2940 2060
+ 51 2867
+ 51 2871
+ 2942 2943
= 2944 2148
imp 2941 2945
imp 1283 2946
+ 2883 2887
= 2948 8
+ 51 2883
+ 51 2887
+ 2950 2951
= 2952 1297
imp 2949 2953
imp 1283 2954
all 2955
+ 2900 2904
= 2957 8
+ 51 2900
+ 51 2904
+ 2959 2960
= 2961 234
imp 2958 2962
imp 1302 2963
all 2964
all 2965
+ 2920 101
= 2967 8
+ 51 2920
+ 2969 659
= 2970 234
imp 2968 2971
imp 1302 2972
all 2973
all 2974
all 2975
spec 1330 2854 1331
spec 2976 2859 2977
spec 2966 1 2978
spec 2956 2043 2979
spec 2947 8 2980
mp 1283 2981 1337
+ 2853 2858
= 2983 2042
+ 2866 2870
= 2985 2059
+ 51 2866
+ 51 2870
+ 2987 2988
= 2989 2193
imp 2986 2990
imp 1283 2991
+ 2882 2886
= 2993 8
+ 51 2882
+ 51 2886
+ 2995 2996
= 2997 1297
imp 2994 2998
imp 1283 2999
all 3000
+ 2899 2903
= 3002 8
+ 51 2899
+ 51 2903
+ 3004 3005
= 3006 234
imp 3003 3007
imp 1302 3008
all 3009
all 3010
+ 2919 101
= 3012 8
+ 51 2919
+ 3014 659
= 3015 234
imp 3013 3016
imp 1302 3017
all 3018
all 3019
all 3020
spec 1330 2853 1331
spec 3021 2858 3022
spec 3011 1 3023
spec 3001 2042 3024
spec 2992 20 3025
mp 1283 3026 1337
+ 2852 2857
= 3028 2041
+ 2865 2869
= 3030 2058
+ 51 2865
+ 51 2869
+ 3032 3033
= 3034 2238
imp 3031 3035
imp 1283 3036
+ 2881 2885
= 3038 8
+ 51 2881
+ 51 2885
+ 3040 3041
= 3042 1297
imp 3039 3043
imp 1283 3044
all 3045
+ 2898 2902
= 3047 8
+ 51 2898
+ 51 2902
+ 3049 3050
= 3051 234
imp 3048 3052
imp 1302 3053
all 3054
all 3055
+ 2918 101
= 3057 8
+ 51 2918
+ 3059 659
= 3060 234
imp 3058 3061
imp 1302 3062
all 3063
all 3064
all 3065
spec 1330 2852 1331
spec 3066 2857 3067
spec 3056 1 3068
spec 3046 2041 3069
spec 3037 101 3070
mp 1283 3071 1337
+ 2516 2040
= 3073 2040
+ 2525 2057
= 3075 2057
+ 55 2525
+ 51 2057
+ 3077 3078
= 3079 2283
imp 3076 3080
imp 553 3081
+ 2538 2077
= 3083 8
+ 55 2538
+ 51 2077
+ 3085 3086
= 3087 612
imp 3084 3088
imp 553 3089
all 3090
+ 2552 2098
= 3092 8
+ 55 2552
+ 51 2098
+ 3094 3095
= 3096 234
imp 3093 3097
imp 617 3098
all 3099
all 3100
+ 2917 101
= 3102 8
+ 55 2917
+ 3104 659
= 3105 234
imp 3103 3106
imp 617 3107
all 3108
all 3109
all 3110
spec 675 2516 688
spec 3111 2040 3112
spec 3101 54 3113
spec 3091 2040 3114
spec 3082 116 3115
mp 553 3116 694
+ 1625 2039
= 3118 2039
+ 1641 2056
= 3120 2056
+ 2709 2328
= 3122 2328
imp 3121 3123
imp 1283 3124
+ 1661 2076
= 3126 8
+ 2716 2336
= 3128 1297
imp 3127 3129
imp 1283 3130
all 3131
+ 1682 2097
= 3133 8
+ 2724 2345
= 3135 234
imp 3134 3136
imp 1302 3137
all 3138
all 3139
+ 2916 101
= 3141 8
+ 51 2916
+ 3143 659
= 3144 234
imp 3142 3145
imp 1302 3146
all 3147
all 3148
all 3149
spec 1330 1625 1331
spec 3150 2039 3151
spec 3140 1 3152
spec 3132 2039 3153
spec 3125 224 3154
mp 1283 3155 1337
+ 1946 2373
= 3157 2373
imp 2739 3158
imp 745 3159
+ 1953 2381
= 3161 612
imp 2745 3162
imp 745 3163
all 3164
+ 1961 2390
= 3166 234
imp 2752 3167
imp 764 3168
all 3169
all 3170
+ 51 2121
+ 3172 778
= 3173 234
imp 2399 3174
imp 764 3175
all 3176
all 3177
all 3178
spec 794 1624 807
spec 3179 1624 3180
spec 3171 54 3181
spec 3165 1624 3182
spec 3160 223 3183
mp 745 3184 813
mp 2737 3185 2819
mp 3119 3156 3186
mp 3074 3117 3187
mp 3029 3072 3188
mp 2984 3027 3189
mp 2939 2982 3190
mp 2864 2937 3191
= 223 2861
= 116 2856
+ 533 2868
= 224 3195
= 371 0
+ 3195 0
= 418 3198
imp 3197 3199
imp 3196 3200
= 223 8
= 364 0
= 445 11
imp 3203 3204
imp 3202 3205
all 3206
= 371 8
+ 371 20
= 3209 11
imp 204 3210
imp 3208 3211
all 3212
all 3213
spec 211 116 378
spec 3214 223 3215
spec 3207 2856 3216
spec 3201 2861 3217
= 0 3195
= 3195 0
+ 1 116
spec 6 116 378
+ 1 2855
+ 1 2868
= 3224 5
= 2868 0
+ 1 2854
+ 1 2867
= 3228 5
= 2867 0
+ 1 2853
+ 1 2866
= 3232 5
= 2866 0
+ 1 2852
+ 1 2865
= 3236 5
= 2865 0
+ 116 1
add0 116
law 3240
+ 116 2516
+ 224 2525
+ 224 0
= 3243 3244
= 2525 0
add0 1
law 3247
+ 1 1625
+ 1 1641
= 3250 5
= 1641 0
+ 1 1624
+ 1 1640
= 3254 5
= 1640 0
+ 1 1128
+ 1 1147
= 3258 5
= 1147 0
= 1147 2
spec 52 364 378
refl 1128
law 3263
subst 3261 539 1 3262 3264
subst 3260 1282 1 3248 3265
refl 3257
law 3267
subst 3259 1128 1 3266 3268
+ 0 1147
= 1640 3270
spec 52 371 378
refl 1624
law 3273
subst 3271 538 1 3272 3274
subst 3256 3257 1282 3269 3275
subst 3256 1282 1 3248 3276
refl 3253
law 3278
subst 3255 1624 1 3277 3279
+ 0 1640
= 1641 3281
spec 52 223 378
refl 1625
law 3284
subst 3282 537 1 3283 3285
subst 3252 3253 1282 3280 3286
subst 3252 1282 1 3248 3287
refl 3249
law 3289
subst 3251 1625 1 3288 3290
+ 0 1641
= 2525 3292
spec 52 224 378
refl 2516
law 3295
subst 3293 536 1 3294 3296
subst 3246 3249 1282 3291 3297
subst 3246 1282 1 3248 3298
refl 3242
law 3300
subst 3245 2516 1 3299 3301
+ 0 2525
= 2865 3303
spec 56 116 378
refl 2852
law 3306
subst 3304 508 116 3305 3307
subst 3238 3242 3239 3302 3308
subst 3238 3239 116 3241 3309
refl 3235
law 3311
subst 3237 2852 116 3310 3312
+ 0 2865
= 2866 3314
spec 52 101 378
refl 2853
law 3317
subst 3315 534 1 3316 3318
subst 3234 3235 3221 3313 3319
subst 3234 3221 116 3222 3320
refl 3231
law 3322
subst 3233 2853 116 3321 3323
+ 0 2866
= 2867 3325
spec 52 20 378
refl 2854
law 3328
subst 3326 216 1 3327 3329
subst 3230 3231 3221 3324 3330
subst 3230 3221 116 3222 3331
refl 3227
law 3333
subst 3229 2854 116 3332 3334
+ 0 2867
= 2868 3336
spec 52 8 378
refl 2855
law 3339
subst 3337 533 1 3338 3340
subst 3226 3227 3221 3335 3341
subst 3226 3221 116 3222 3342
refl 3223
law 3344
subst 3225 2855 116 3343 3345
+ 0 2868
= 3195 3347
spec 52 0 378
refl 2856
law 3350
subst 3348 51 1 3349 3351
subst 3220 3223 3221 3346 3352
subst 3220 3221 116 3222 3353
subst 3219 2856 116 3354 3351
mp 3194 3218 3355
+ 533 2872
= 0 3357
= 3357 0
+ 1 223
spec 6 223 378
+ 1 2860
+ 1 2872
= 3363 5
= 2872 0
+ 1 2859
+ 1 2871
= 3367 5
= 2871 0
+ 1 2858
+ 1 2870
= 3371 5
= 2870 0
+ 1 2857
+ 1 2869
= 3375 5
= 2869 0
+ 1 2040
+ 1 2057
= 3379 5
= 2057 0
+ 1 2039
+ 1 2056
= 3383 5
= 2056 0
+ 223 1
add0 223
law 3387
+ 223 1624
+ 371 1640
+ 371 0
= 3390 3391
refl 3389
law 3393
subst 3392 1624 1 3277 3394
= 2056 3281
spec 56 223 378
refl 2039
law 3398
subst 3396 510 223 3397 3399
subst 3385 3389 3386 3395 3400
subst 3385 3386 223 3388 3401
refl 3382
law 3403
subst 3384 2039 223 3402 3404
+ 0 2056
= 2057 3406
refl 2040
law 3408
subst 3407 536 1 3294 3409
subst 3381 3382 3360 3405 3410
subst 3381 3360 223 3361 3411
refl 3378
law 3413
subst 3380 2040 223 3412 3414
+ 0 2057
= 2869 3416
spec 52 116 378
refl 2857
law 3419
subst 3417 535 1 3418 3420
subst 3377 3378 3360 3415 3421
subst 3377 3360 223 3361 3422
refl 3374
law 3424
subst 3376 2857 223 3423 3425
+ 0 2869
= 2870 3427
refl 2858
law 3429
subst 3428 534 1 3316 3430
subst 3373 3374 3360 3426 3431
subst 3373 3360 223 3361 3432
refl 3370
law 3434
subst 3372 2858 223 3433 3435
+ 0 2870
= 2871 3437
refl 2859
law 3439
subst 3438 216 1 3327 3440
subst 3369 3370 3360 3436 3441
subst 3369 3360 223 3361 3442
refl 3366
law 3444
subst 3368 2859 223 3443 3445
+ 0 2871
= 2872 3447
refl 2860
law 3449
subst 3448 533 1 3338 3450
subst 3365 3366 3360 3446 3451
subst 3365 3360 223 3361 3452
refl 3362
law 3454
subst 3364 2860 223 3453 3455
+ 0 2872
= 3357 3457
refl 2861
law 3459
subst 3458 51 1 3349 3460
subst 3359 3362 3360 3456 3461
subst 3359 3360 223 3361 3462
subst 3358 2861 223 3463 3460
mp 3193 3356 3464
subst 2851 2862 2515 3192 3465
mp 2828 2850 3466
+ 505 2529
= 0 3468
= 3468 0
add0 0
law 3471
+ 0 2520
+ 8 2529
= 3474 11
= 2529 0
+ 1 2519
+ 1 2528
= 3478 5
= 2528 0
+ 1 2518
+ 1 2527
= 3482 5
= 2527 0
+ 1 2517
+ 1 2526
= 3486 5
= 2526 0
+ 1 2516
+ 1 2525
= 3490 5
refl 3489
law 3492
subst 3491 2516 1 3299 3493
= 2526 3303
refl 2517
law 3496
subst 3495 535 1 3418 3497
subst 3488 3489 1282 3494 3498
subst 3488 1282 1 3248 3499
refl 3485
law 3501
subst 3487 2517 1 3500 3502
+ 0 2526
= 2527 3504
refl 2518
law 3506
subst 3505 534 1 3316 3507
subst 3484 3485 1282 3503 3508
subst 3484 1282 1 3248 3509
refl 3481
law 3511
subst 3483 2518 1 3510 3512
+ 0 2527
= 2528 3514
refl 2519
law 3516
subst 3515 216 1 3327 3517
subst 3480 3481 1282 3513 3518
subst 3480 1282 1 3248 3519
refl 3477
law 3521
subst 3479 2519 1 3520 3522
+ 0 2528
= 2529 3524
refl 2520
law 3526
subst 3525 533 1 3338 3527
subst 3476 3477 1282 3523 3528
subst 3476 1282 1 3248 3529
refl 3473
law 3531
subst 3475 2520 1 3530 3532
+ 0 2529
= 3468 3534
spec 56 0 378
refl 2521
law 3537
subst 3535 55 0 3536 3538
subst 3470 3473 2 3533 3539
subst 3470 2 0 3472 3540
subst 3469 2521 0 3541 3538
mp 2827 3467 3542
subst 2514 2522 2045 2826 3543
mp 2489 2513 3544
+ 533 2067
= 0 3546
= 3546 0
+ 1 364
spec 6 364 378
+ 1 2051
+ 1 2067
= 3552 5
= 2067 0
+ 1 2050
+ 1 2066
= 3556 5
= 2066 0
+ 1 2049
+ 1 2065
= 3560 5
= 2065 0
+ 1 2048
+ 1 2064
= 3564 5
= 2064 0
+ 1 2047
+ 1 2063
= 3568 5
= 2063 0
+ 1 2046
+ 1 2062
= 3572 5
= 2062 0
+ 1 1120
+ 1 1140
= 3576 5
= 1140 0
+ 1 524
+ 1 555
= 3580 5
= 555 0
+ 364 1
add0 364
law 3584
= 555 2
spec 56 364 378
refl 524
law 3588
subst 3586 512 364 3587 3589
subst 3582 3583 364 3585 3590
refl 3579
law 3592
subst 3581 524 364 3591 3593
+ 0 555
= 1140 3595
refl 1120
law 3597
subst 3596 538 1 3272 3598
subst 3578 3579 3549 3594 3599
subst 3578 3549 364 3550 3600
refl 3575
law 3602
subst 3577 1120 364 3601 3603
+ 0 1140
= 2062 3605
refl 2046
law 3607
subst 3606 537 1 3283 3608
subst 3574 3575 3549 3604 3609
subst 3574 3549 364 3550 3610
refl 3571
law 3612
subst 3573 2046 364 3611 3613
+ 0 2062
= 2063 3615
refl 2047
law 3617
subst 3616 536 1 3294 3618
subst 3570 3571 3549 3614 3619
subst 3570 3549 364 3550 3620
refl 3567
law 3622
subst 3569 2047 364 3621 3623
+ 0 2063
= 2064 3625
refl 2048
law 3627
subst 3626 535 1 3418 3628
subst 3566 3567 3549 3624 3629
subst 3566 3549 364 3550 3630
refl 3563
law 3632
subst 3565 2048 364 3631 3633
+ 0 2064
= 2065 3635
refl 2049
law 3637
subst 3636 534 1 3316 3638
subst 3562 3563 3549 3634 3639
subst 3562 3549 364 3550 3640
refl 3559
law 3642
subst 3561 2049 364 3641 3643
+ 0 2065
= 2066 3645
refl 2050
law 3647
subst 3646 216 1 3327 3648
subst 3558 3559 3549 3644 3649
subst 3558 3549 364 3550 3650
refl 3555
law 3652
subst 3557 2050 364 3651 3653
+ 0 2066
= 2067 3655
refl 2051
law 3657
subst 3656 533 1 3338 3658
subst 3554 3555 3549 3654 3659
subst 3554 3549 364 3550 3660
refl 3551
law 3662
subst 3553 2051 364 3661 3663
+ 0 2067
= 3546 3665
refl 2052
law 3667
subst 3666 51 1 3349 3668
subst 3548 3551 3549 3664 3669
subst 3548 3549 364 3550 3670
subst 3547 2052 364 3671 3668
mp 2488 3545 3672
subst 2038 2053 1623 2487 3673
mp 2013 2037 3674
+ 534 1627
+ 216 3676
+ 533 3677
+ 51 3678
+ 507 2517
+ 216 3680
+ 533 3681
+ 51 3682
+ 3679 3683
+ 3678 3682
= 3685 1630
+ 535 1643
+ 534 3687
+ 216 3688
+ 508 2526
+ 534 3690
+ 216 3691
+ 3689 3692
= 3693 1646
+ 51 3689
+ 51 3692
+ 3695 3696
= 3697 1650
imp 3694 3698
imp 1283 3699
+ 536 1663
+ 535 3701
+ 534 3702
+ 509 2539
+ 535 3704
+ 534 3705
+ 3703 3706
= 3707 8
+ 51 3703
+ 51 3706
+ 3709 3710
= 3711 1297
imp 3708 3712
imp 1283 3713
all 3714
+ 537 1684
+ 536 3716
+ 535 3717
+ 510 2553
+ 536 3719
+ 535 3720
+ 3718 3721
= 3722 8
+ 51 3718
+ 51 3721
+ 3724 3725
= 3726 234
imp 3723 3727
imp 1302 3728
all 3729
all 3730
+ 554 2916
+ 539 3732
+ 538 3733
+ 537 3734
+ 536 3735
+ 3736 101
= 3737 8
+ 51 3736
+ 3739 659
= 3740 234
imp 3738 3741
imp 1302 3742
all 3743
all 3744
all 3745
spec 1330 3678 1331
spec 3746 3682 3747
spec 3731 1 3748
spec 3715 1630 3749
spec 3700 0 3750
mp 1283 3751 1337
+ 3677 3681
= 3753 1629
+ 3688 3691
= 3755 1645
+ 51 3688
+ 51 3691
+ 3757 3758
= 3759 1724
imp 3756 3760
imp 1283 3761
+ 3702 3705
= 3763 8
+ 51 3702
+ 51 3705
+ 3765 3766
= 3767 1297
imp 3764 3768
imp 1283 3769
all 3770
+ 3717 3720
= 3772 8
+ 51 3717
+ 51 3720
+ 3774 3775
= 3776 234
imp 3773 3777
imp 1302 3778
all 3779
all 3780
+ 3735 101
= 3782 8
+ 51 3735
+ 3784 659
= 3785 234
imp 3783 3786
imp 1302 3787
all 3788
all 3789
all 3790
spec 1330 3677 1331
spec 3791 3681 3792
spec 3781 1 3793
spec 3771 1629 3794
spec 3762 8 3795
mp 1283 3796 1337
+ 3676 3680
= 3798 1628
+ 3687 3690
= 3800 1644
+ 51 3687
+ 51 3690
+ 3802 3803
= 3804 1769
imp 3801 3805
imp 1283 3806
+ 3701 3704
= 3808 8
+ 51 3701
+ 51 3704
+ 3810 3811
= 3812 1297
imp 3809 3813
imp 1283 3814
all 3815
+ 3716 3719
= 3817 8
+ 51 3716
+ 51 3719
+ 3819 3820
= 3821 234
imp 3818 3822
imp 1302 3823
all 3824
all 3825
+ 3734 101
= 3827 8
+ 51 3734
+ 3829 659
= 3830 234
imp 3828 3831
imp 1302 3832
all 3833
all 3834
all 3835
spec 1330 3676 1331
spec 3836 3680 3837
spec 3826 1 3838
spec 3816 1628 3839
spec 3807 20 3840
mp 1283 3841 1337
+ 1627 2517
= 3843 1627
+ 1643 2526
= 3845 1643
+ 51 1643
+ 55 2526
+ 3847 3848
= 3849 1814
imp 3846 3850
imp 745 3851
+ 1663 2539
= 3853 8
+ 51 1663
+ 55 2539
+ 3855 3856
= 3857 612
imp 3854 3858
imp 745 3859
all 3860
+ 1684 2553
= 3862 8
+ 51 1684
+ 55 2553
+ 3864 3865
= 3866 234
imp 3863 3867
imp 764 3868
all 3869
all 3870
+ 3733 101
= 3872 8
+ 51 3733
+ 3874 778
= 3875 234
imp 3873 3876
imp 764 3877
all 3878
all 3879
all 3880
spec 794 1627 807
spec 3881 2517 3882
spec 3871 54 3883
spec 3861 1627 3884
spec 3852 101 3885
mp 745 3886 813
+ 1626 2516
= 3888 1626
+ 1642 2525
= 3890 1642
+ 1859 2678
= 3892 1859
imp 3891 3893
imp 1283 3894
+ 1662 2538
= 3896 8
+ 1867 2685
= 3898 1297
imp 3897 3899
imp 1283 3900
all 3901
+ 1683 2552
= 3903 8
+ 1876 2693
= 3905 234
imp 3904 3906
imp 1302 3907
all 3908
all 3909
+ 3732 101
= 3911 8
+ 51 3732
+ 3913 659
= 3914 234
imp 3912 3915
imp 1302 3916
all 3917
all 3918
all 3919
spec 1330 1626 1331
spec 3920 2516 3921
spec 3910 1 3922
spec 3902 1626 3923
spec 3895 116 3924
mp 1283 3925 1337
+ 1625 1625
= 3927 1625
+ 1641 1641
= 3929 1641
+ 1904 2709
= 3931 1904
imp 3930 3932
imp 553 3933
+ 1661 1661
= 3935 8
+ 1912 2716
= 3937 612
imp 3936 3938
imp 553 3939
all 3940
+ 1682 1682
= 3942 8
+ 1921 2724
= 3944 234
imp 3943 3945
imp 617 3946
all 3947
all 3948
+ 55 2916
+ 3950 659
= 3951 234
imp 3142 3952
imp 617 3953
all 3954
all 3955
all 3956
spec 675 1625 688
spec 3957 1625 3958
spec 3949 54 3959
spec 3941 1625 3960
spec 3934 224 3961
mp 553 3962 694
+ 1946 1946
= 3964 1946
imp 2739 3965
imp 1283 3966
+ 1953 1953
= 3968 1297
imp 2745 3969
imp 1283 3970
all 3971
+ 1961 1961
= 3973 234
imp 2752 3974
imp 1302 3975
all 3976
all 3977
+ 3172 659
= 3979 234
imp 2399 3980
imp 1302 3981
all 3982
all 3983
all 3984
spec 1330 1624 1331
spec 3985 1624 3986
spec 3978 1 3987
spec 3972 1624 3988
spec 3967 223 3989
mp 1283 3990 1337
mp 2737 3991 2819
mp 3928 3963 3992
mp 3889 3926 3993
mp 3844 3887 3994
mp 3799 3842 3995
mp 3754 3797 3996
mp 3686 3752 3997
= 101 3683
= 224 3679
+ 533 3689
= 223 4001
= 116 0
+ 4001 0
= 421 4004
imp 4003 4005
imp 4002 4006
= 224 0
= 448 11
imp 4008 4009
imp 3208 4010
all 4011
= 364 8
= 370 11
imp 204 4014
imp 4013 4015
all 4016
all 4017
spec 211 224 378
spec 4018 101 4019
spec 4012 3679 4020
spec 4007 3683 4021
= 0 4001
= 4001 0
spec 6 224 378
+ 1 3678
+ 1 3689
= 4027 5
= 3689 0
+ 1 3677
+ 1 3688
= 4031 5
= 3688 0
+ 1 3676
+ 1 3687
= 4035 5
= 3687 0
+ 1 1627
+ 1 1643
= 4039 5
= 1643 0
+ 1 1626
+ 1 1642
= 4043 5
= 1642 0
+ 224 1
add0 224
law 4047
+ 224 1625
+ 223 1641
+ 223 0
= 4050 4051
refl 4049
law 4053
subst 4052 1625 1 3288 4054
= 1642 3292
spec 56 224 378
refl 1626
law 4058
subst 4056 509 224 4057 4059
subst 4045 4049 4046 4055 4060
subst 4045 4046 224 4048 4061
refl 4042
law 4063
subst 4044 1626 224 4062 4064
+ 0 1642
= 1643 4066
refl 1627
law 4068
subst 4067 535 1 3418 4069
subst 4041 4042 795 4065 4070
subst 4041 795 224 4025 4071
refl 4038
law 4073
subst 4040 1627 224 4072 4074
+ 0 1643
= 3687 4076
refl 3676
law 4078
subst 4077 534 1 3316 4079
subst 4037 4038 795 4075 4080
subst 4037 795 224 4025 4081
refl 4034
law 4083
subst 4036 3676 224 4082 4084
+ 0 3687
= 3688 4086
refl 3677
law 4088
subst 4087 216 1 3327 4089
subst 4033 4034 795 4085 4090
subst 4033 795 224 4025 4091
refl 4030
law 4093
subst 4032 3677 224 4092 4094
+ 0 3688
= 3689 4096
refl 3678
law 4098
subst 4097 533 1 3338 4099
subst 4029 4030 795 4095 4100
subst 4029 795 224 4025 4101
refl 4026
law 4103
subst 4028 3678 224 4102 4104
+ 0 3689
= 4001 4106
refl 3679
law 4108
subst 4107 51 1 3349 4109
subst 4024 4026 795 4105 4110
subst 4024 795 224 4025 4111
subst 4023 3679 224 4112 4109
mp 4000 4022 4113
+ 533 3692
= 0 4115
= 4115 0
spec 6 101 378
+ 1 3682
+ 1 3692
= 4120 5
= 3692 0
+ 1 3681
+ 1 3691
= 4124 5
= 3691 0
+ 1 3680
+ 1 3690
= 4128 5
= 3690 0
+ 101 1
add0 101
law 4132
+ 101 2517
+ 116 2526
= 4135 117
refl 4134
law 4137
subst 4136 2517 1 3500 4138
= 3690 3504
spec 56 101 378
refl 3680
law 4142
subst 4140 507 101 4141 4143
subst 4130 4134 4131 4139 4144
subst 4130 4131 101 4133 4145
refl 4127
law 4147
subst 4129 3680 101 4146 4148
+ 0 3690
= 3691 4150
refl 3681
law 4152
subst 4151 216 1 3327 4153
subst 4126 4127 1062 4149 4154
subst 4126 1062 101 4118 4155
refl 4123
law 4157
subst 4125 3681 101 4156 4158
+ 0 3691
= 3692 4160
refl 3682
law 4162
subst 4161 533 1 3338 4163
subst 4122 4123 1062 4159 4164
subst 4122 1062 101 4118 4165
refl 4119
law 4167
subst 4121 3682 101 4166 4168
+ 0 3692
= 4115 4170
refl 3683
law 4172
subst 4171 51 1 3349 4173
subst 4117 4119 1062 4169 4174
subst 4117 1062 101 4118 4175
subst 4116 3683 101 4176 4173
mp 3999 4114 4177
subst 2016 3684 1631 3998 4178
mp 2012 3675 4179
subst 1617 1632 1127 2011 4180
mp 1592 1616 4181
+ 505 2519
+ 51 4183
+ 533 1134
+ 51 4185
+ 4184 4186
+ 4183 4185
= 4188 1135
+ 506 2528
+ 216 1153
+ 4190 4191
= 4192 1154
+ 51 4190
+ 51 4191
+ 4194 4195
= 4196 1158
imp 4193 4197
imp 1283 4198
+ 507 2541
+ 534 1176
+ 4200 4201
= 4202 8
+ 51 4200
+ 51 4201
+ 4204 4205
= 4206 1297
imp 4203 4207
imp 1283 4208
all 4209
+ 508 2555
+ 535 1200
+ 4211 4212
= 4213 8
+ 51 4211
+ 51 4212
+ 4215 4216
= 4217 234
imp 4214 4218
imp 1302 4219
all 4220
all 4221
+ 539 2917
+ 538 4223
+ 537 4224
+ 509 4225
+ 4226 101
= 4227 8
+ 51 4226
+ 4229 659
= 4230 234
imp 4228 4231
imp 1302 4232
all 4233
all 4234
all 4235
spec 1330 4183 1331
spec 4236 4185 4237
spec 4222 1 4238
spec 4210 1135 4239
spec 4199 0 4240
mp 1283 4241 1337
+ 2519 1134
= 4243 1134
+ 2528 1153
= 4245 1153
+ 55 2528
+ 51 1153
+ 4247 4248
= 4249 1240
imp 4246 4250
imp 553 4251
+ 2541 1176
= 4253 8
+ 55 2541
+ 51 1176
+ 4255 4256
= 4257 612
imp 4254 4258
imp 553 4259
all 4260
+ 2555 1200
= 4262 8
+ 55 2555
+ 51 1200
+ 4264 4265
= 4266 234
imp 4263 4267
imp 617 4268
all 4269
all 4270
+ 4225 101
= 4272 8
+ 55 4225
+ 4274 659
= 4275 234
imp 4273 4276
imp 617 4277
all 4278
all 4279
all 4280
spec 675 2519 688
spec 4281 1134 4282
spec 4271 54 4283
spec 4261 1134 4284
spec 4252 8 4285
mp 553 4286 694
+ 2518 1133
= 4288 1133
+ 2527 1152
= 4290 1152
+ 2616 1287
= 4292 1287
imp 4291 4293
imp 1283 4294
+ 2540 1175
= 4296 8
+ 2623 1295
= 4298 1297
imp 4297 4299
imp 1283 4300
all 4301
+ 2554 1199
= 4303 8
+ 2631 1306
= 4305 234
imp 4304 4306
imp 1302 4307
all 4308
all 4309
+ 4224 101
= 4311 8
+ 51 4224
+ 4313 659
= 4314 234
imp 4312 4315
imp 1302 4316
all 4317
all 4318
all 4319
spec 1330 2518 1331
spec 4320 1133 4321
spec 4310 1 4322
spec 4302 1133 4323
spec 4295 20 4324
mp 1283 4325 1337
+ 2517 1132
= 4327 1132
+ 2526 1151
= 4329 1151
+ 2647 1344
= 4331 1344
imp 4330 4332
imp 1283 4333
+ 2539 1174
= 4335 8
+ 2654 1352
= 4337 1297
imp 4336 4338
imp 1283 4339
all 4340
+ 2553 1198
= 4342 8
+ 2662 1361
= 4344 234
imp 4343 4345
imp 1302 4346
all 4347
all 4348
+ 4223 101
= 4350 8
+ 51 4223
+ 4352 659
= 4353 234
imp 4351 4354
imp 1302 4355
all 4356
all 4357
all 4358
spec 1330 2517 1331
spec 4359 1132 4360
spec 4349 1 4361
spec 4341 1132 4362
spec 4334 101 4363
mp 1283 4364 1337
+ 2516 1131
= 4366 1131
+ 2525 1150
= 4368 1150
+ 2678 1389
= 4370 1389
imp 4369 4371
imp 1283 4372
+ 2538 1173
= 4374 8
+ 2685 1397
= 4376 1297
imp 4375 4377
imp 1283 4378
all 4379
+ 2552 1197
= 4381 8
+ 2693 1406
= 4383 234
imp 4382 4384
imp 1302 4385
all 4386
all 4387
+ 51 2917
+ 4389 659
= 4390 234
imp 3103 4391
imp 1302 4392
all 4393
all 4394
all 4395
spec 1330 2516 1331
spec 4396 1131 4397
spec 4388 1 4398
spec 4380 1131 4399
spec 4373 116 4400
mp 1283 4401 1337
+ 1625 1130
= 4403 1130
+ 1641 1149
= 4405 1149
+ 2709 1434
= 4407 1434
imp 4406 4408
imp 1283 4409
+ 1661 1172
= 4411 8
+ 2716 1442
= 4413 1297
imp 4412 4414
imp 1283 4415
all 4416
+ 1682 1196
= 4418 8
+ 2724 1451
= 4420 234
imp 4419 4421
imp 1302 4422
all 4423
all 4424
spec 3150 1130 3151
spec 4425 1 4426
spec 4417 1130 4427
spec 4410 224 4428
mp 1283 4429 1337
+ 1624 1129
= 4431 1129
+ 1640 1148
= 4433 1148
+ 1946 1479
= 4435 1479
imp 4434 4436
imp 1283 4437
+ 1660 1171
= 4439 8
+ 1953 1487
= 4441 1297
imp 4440 4442
imp 1283 4443
all 4444
+ 1681 1195
= 4446 8
+ 1961 1496
= 4448 234
imp 4447 4449
imp 1302 4450
all 4451
all 4452
spec 3985 1129 3986
spec 4453 1 4454
spec 4445 1129 4455
spec 4438 223 4456
mp 1283 4457 1337
+ 1973 1524
= 4459 1524
imp 2767 4460
imp 745 4461
+ 1978 1532
= 4463 612
imp 2773 4464
imp 745 4465
all 4466
+ 1984 1541
= 4468 234
imp 2780 4469
imp 764 4470
all 4471
all 4472
+ 2439 778
= 4474 234
imp 2438 4475
imp 764 4476
all 4477
all 4478
all 4479
spec 794 1128 807
spec 4480 1128 4481
spec 4473 54 4482
spec 4467 1128 4483
spec 4462 371 4484
mp 745 4485 813
mp 2765 4486 2818
mp 4432 4458 4487
mp 4404 4430 4488
mp 4367 4402 4489
mp 4328 4365 4490
mp 4289 4326 4491
mp 4244 4287 4492
mp 4189 4242 4493
= 371 4186
= 8 4184
+ 533 4190
= 20 4497
+ 4497 0
= 365 4499
imp 3203 4500
imp 4498 4501
= 450 11
imp 2492 4503
imp 203 4504
all 4505
= 116 8
= 122 11
imp 204 4508
imp 4507 4509
all 4510
all 4511
spec 211 8 378
spec 4512 371 4513
spec 4506 4184 4514
spec 4502 4186 4515
= 0 4497
= 4497 0
+ 1 8
spec 6 8 378
+ 1 4183
+ 1 4190
= 4522 5
= 4190 0
+ 8 1
add0 8
law 4526
+ 8 2519
+ 20 2528
= 4529 28
refl 4528
law 4531
subst 4530 2519 1 3520 4532
= 4190 3524
spec 56 8 378
refl 4183
law 4536
subst 4534 505 8 4535 4537
subst 4524 4528 4525 4533 4538
subst 4524 4525 8 4527 4539
refl 4521
law 4541
subst 4523 4183 8 4540 4542
+ 0 4190
= 4497 4544
refl 4184
law 4546
subst 4545 51 1 3349 4547
subst 4518 4521 4519 4543 4548
subst 4518 4519 8 4520 4549
subst 4517 4184 8 4550 4547
mp 4496 4516 4551
+ 533 4191
= 0 4553
= 4553 0
+ 1 371
spec 6 371 378
+ 1 4185
+ 1 4191
= 4559 5
= 4191 0
+ 1 1134
+ 1 1153
= 4563 5
= 1153 0
+ 1 1133
+ 1 1152
= 4567 5
= 1152 0
+ 1 1132
+ 1 1151
= 4571 5
= 1151 0
+ 1 1131
+ 1 1150
= 4575 5
= 1150 0
+ 1 1130
+ 1 1149
= 4579 5
= 1149 0
+ 1 1129
+ 1 1148
= 4583 5
= 1148 0
+ 371 1
add0 371
law 4587
+ 371 1128
+ 364 1147
+ 364 0
= 4590 4591
refl 4589
law 4593
subst 4592 1128 1 3266 4594
= 1148 3270
spec 56 371 378
refl 1129
law 4598
subst 4596 511 371 4597 4599
subst 4585 4589 4586 4595 4600
subst 4585 4586 371 4588 4601
refl 4582
law 4603
subst 4584 1129 371 4602 4604
+ 0 1148
= 1149 4606
refl 1130
law 4608
subst 4607 537 1 3283 4609
subst 4581 4582 4556 4605 4610
subst 4581 4556 371 4557 4611
refl 4578
law 4613
subst 4580 1130 371 4612 4614
+ 0 1149
= 1150 4616
refl 1131
law 4618
subst 4617 536 1 3294 4619
subst 4577 4578 4556 4615 4620
subst 4577 4556 371 4557 4621
refl 4574
law 4623
subst 4576 1131 371 4622 4624
+ 0 1150
= 1151 4626
refl 1132
law 4628
subst 4627 535 1 3418 4629
subst 4573 4574 4556 4625 4630
subst 4573 4556 371 4557 4631
refl 4570
law 4633
subst 4572 1132 371 4632 4634
+ 0 1151
= 1152 4636
refl 1133
law 4638
subst 4637 534 1 3316 4639
subst 4569 4570 4556 4635 4640
subst 4569 4556 371 4557 4641
refl 4566
law 4643
subst 4568 1133 371 4642 4644
+ 0 1152
= 1153 4646
refl 1134
law 4648
subst 4647 216 1 3327 4649
subst 4565 4566 4556 4645 4650
subst 4565 4556 371 4557 4651
refl 4562
law 4653
subst 4564 1134 371 4652 4654
+ 0 1153
= 4191 4656
refl 4185
law 4658
subst 4657 533 1 3338 4659
subst 4561 4562 4556 4655 4660
subst 4561 4556 371 4557 4661
refl 4558
law 4663
subst 4560 4185 371 4662 4664
+ 0 4191
= 4553 4666
refl 4186
law 4668
subst 4667 51 1 3349 4669
subst 4555 4558 4556 4665 4670
subst 4555 4556 371 4557 4671
subst 4554 4186 371 4672 4669
mp 4495 4552 4673
subst 1595 4187 1136 4494 4674
mp 1591 4182 4675
subst 1119 1137 532 1590 4676
mp 1087 1118 4677
+ 54 20
+ 54 101
= 4680 0
+ 216 545
+ 533 4682
+ 51 4683
+ 506 2518
+ 533 4685
+ 51 4686
+ 4684 4687
+ 4683 4686
= 4689 547
+ 534 569
+ 216 4691
+ 507 2527
+ 216 4693
+ 4692 4694
= 4695 571
+ 51 4692
+ 51 4694
+ 4697 4698
= 4699 583
imp 4696 4700
imp 1283 4701
+ 535 604
+ 534 4703
+ 508 2540
+ 534 4705
+ 4704 4706
= 4707 8
+ 51 4704
+ 51 4706
+ 4709 4710
= 4711 1297
imp 4708 4712
imp 1283 4713
all 4714
+ 536 633
+ 535 4716
+ 509 2554
+ 535 4718
+ 4717 4719
= 4720 8
+ 51 4717
+ 51 4719
+ 4722 4723
= 4724 234
imp 4721 4725
imp 1302 4726
all 4727
all 4728
+ 2119 54
+ 627 4730
+ 598 4731
+ 563 4732
+ 539 4733
+ 538 4734
+ 537 4735
+ 536 4736
+ 4737 101
= 4738 8
+ 51 4737
+ 4740 659
= 4741 234
imp 4739 4742
imp 1302 4743
all 4744
all 4745
all 4746
spec 1330 4683 1331
spec 4747 4686 4748
spec 4729 1 4749
spec 4715 547 4750
spec 4702 0 4751
mp 1283 4752 1337
+ 4682 4685
= 4754 546
+ 4691 4693
= 4756 570
+ 51 4691
+ 51 4693
+ 4758 4759
= 4760 701
imp 4757 4761
imp 1283 4762
+ 4703 4705
= 4764 8
+ 51 4703
+ 51 4705
+ 4766 4767
= 4768 1297
imp 4765 4769
imp 1283 4770
all 4771
+ 4716 4718
= 4773 8
+ 51 4716
+ 51 4718
+ 4775 4776
= 4777 234
imp 4774 4778
imp 1302 4779
all 4780
all 4781
+ 4736 101
= 4783 8
+ 51 4736
+ 4785 659
= 4786 234
imp 4784 4787
imp 1302 4788
all 4789
all 4790
all 4791
spec 1330 4682 1331
spec 4792 4685 4793
spec 4782 1 4794
spec 4772 546 4795
spec 4763 8 4796
mp 1283 4797 1337
+ 545 2518
= 4799 545
+ 569 2527
= 4801 569
+ 51 569
+ 55 2527
+ 4803 4804
= 4805 749
imp 4802 4806
imp 745 4807
+ 604 2540
= 4809 8
+ 51 604
+ 55 2540
+ 4811 4812
= 4813 612
imp 4810 4814
imp 745 4815
all 4816
+ 633 2554
= 4818 8
+ 51 633
+ 55 2554
+ 4820 4821
= 4822 234
imp 4819 4823
imp 764 4824
all 4825
all 4826
+ 4735 101
= 4828 8
+ 51 4735
+ 4830 778
= 4831 234
imp 4829 4832
imp 764 4833
all 4834
all 4835
all 4836
spec 794 545 807
spec 4837 2518 4838
spec 4827 54 4839
spec 4817 545 4840
spec 4808 20 4841
mp 745 4842 813
+ 544 2517
= 4844 544
+ 568 2526
= 4846 568
+ 820 2647
= 4848 820
imp 4847 4849
imp 1283 4850
+ 603 2539
= 4852 8
+ 829 2654
= 4854 1297
imp 4853 4855
imp 1283 4856
all 4857
+ 632 2553
= 4859 8
+ 838 2662
= 4861 234
imp 4860 4862
imp 1302 4863
all 4864
all 4865
+ 4734 101
= 4867 8
+ 51 4734
+ 4869 659
= 4870 234
imp 4868 4871
imp 1302 4872
all 4873
all 4874
all 4875
spec 1330 544 1331
spec 4876 2517 4877
spec 4866 1 4878
spec 4858 544 4879
spec 4851 101 4880
mp 1283 4881 1337
+ 543 2516
= 4883 543
+ 567 2525
= 4885 567
+ 866 2678
= 4887 866
imp 4886 4888
imp 1283 4889
+ 602 2538
= 4891 8
+ 875 2685
= 4893 1297
imp 4892 4894
imp 1283 4895
all 4896
+ 631 2552
= 4898 8
+ 884 2693
= 4900 234
imp 4899 4901
imp 1302 4902
all 4903
all 4904
+ 4733 101
= 4906 8
+ 51 4733
+ 4908 659
= 4909 234
imp 4907 4910
imp 1302 4911
all 4912
all 4913
all 4914
spec 1330 543 1331
spec 4915 2516 4916
spec 4905 1 4917
spec 4897 543 4918
spec 4890 116 4919
mp 1283 4920 1337
+ 542 1625
= 4922 542
+ 566 1641
= 4924 566
+ 912 2709
= 4926 912
imp 4925 4927
imp 1283 4928
+ 601 1661
= 4930 8
+ 921 2716
= 4932 1297
imp 4931 4933
imp 1283 4934
all 4935
+ 630 1682
= 4937 8
+ 930 2724
= 4939 234
imp 4938 4940
imp 1302 4941
all 4942
all 4943
+ 4732 101
= 4945 8
+ 51 4732
+ 4947 659
= 4948 234
imp 4946 4949
imp 1302 4950
all 4951
all 4952
all 4953
spec 1330 542 1331
spec 4954 1625 4955
spec 4944 1 4956
spec 4936 542 4957
spec 4929 224 4958
mp 1283 4959 1337
+ 541 1624
= 4961 541
+ 565 1640
= 4963 565
+ 958 1946
= 4965 958
imp 4964 4966
imp 1283 4967
+ 600 1660
= 4969 8
+ 967 1953
= 4971 1297
imp 4970 4972
imp 1283 4973
all 4974
+ 629 1681
= 4976 8
+ 976 1961
= 4978 234
imp 4977 4979
imp 1302 4980
all 4981
all 4982
+ 4731 101
= 4984 8
+ 51 4731
+ 4986 659
= 4987 234
imp 4985 4988
imp 1302 4989
all 4990
all 4991
all 4992
spec 1330 541 1331
spec 4993 1624 4994
spec 4983 1 4995
spec 4975 541 4996
spec 4968 223 4997
mp 1283 4998 1337
+ 540 1128
= 5000 540
+ 564 1147
= 5002 564
+ 1004 1973
= 5004 1004
imp 5003 5005
imp 1283 5006
+ 599 1170
= 5008 8
+ 1013 1978
= 5010 1297
imp 5009 5011
imp 1283 5012
all 5013
+ 628 1194
= 5015 8
+ 1022 1984
= 5017 234
imp 5016 5018
imp 1302 5019
all 5020
all 5021
+ 4730 101
= 5023 8
+ 51 4730
+ 5025 659
= 5026 234
imp 5024 5027
imp 1302 5028
all 5029
all 5030
all 5031
spec 1330 540 1331
spec 5032 1128 5033
spec 5022 1 5034
spec 5014 540 5035
spec 5007 371 5036
mp 1283 5037 1337
+ 1046 1562
= 5039 1046
imp 553 5040
imp 1283 5041
= 552 8
= 5039 1297
imp 5043 5044
imp 1283 5045
all 5046
= 5039 234
imp 5043 5048
imp 1302 5049
all 5050
all 5051
= 4680 8
+ 1046 659
= 5054 234
imp 5053 5055
imp 1302 5056
all 5057
all 5058
all 5059
spec 1330 54 1331
spec 5060 1 5061
spec 5052 1 5062
spec 5047 54 5063
spec 5042 364 5064
mp 1283 5065 1337
mp 553 5066 694
mp 5001 5038 5067
mp 4962 4999 5068
mp 4923 4960 5069
mp 4884 4921 5070
mp 4845 4882 5071
mp 4800 4843 5072
mp 4755 4798 5073
mp 4690 4753 5074
= 20 4687
= 54 4684
+ 533 4692
= 54 5078
= 101 0
+ 5078 0
= 4680 5081
imp 5080 5082
imp 5079 5083
= 54 8
+ 54 116
= 5086 11
imp 4003 5087
imp 5085 5088
all 5089
= 4679 11
imp 204 5091
imp 5085 5092
all 5093
all 5094
spec 211 54 378
spec 5095 20 5096
spec 5090 4684 5097
spec 5084 4687 5098
= 54 4683
= 54 0
+ 533 0
= 54 5102
imp 5101 5103
spec 221 0 378
spec 220 54 5105
spec 5104 4683 5106
= 54 4682
= 54 217
imp 5101 5109
+ 534 0
= 8 5111
imp 93 5112
all 5113
spec 221 8 378
spec 5114 54 5115
spec 5110 4682 5116
= 54 545
= 54 5111
imp 5101 5119
+ 535 0
= 8 5121
imp 93 5122
all 5123
spec 221 20 378
spec 5124 54 5125
spec 5120 545 5126
= 54 544
= 54 5121
imp 5101 5129
+ 536 0
= 8 5131
imp 93 5132
all 5133
spec 221 101 378
spec 5134 54 5135
spec 5130 544 5136
= 54 543
= 54 5131
imp 5101 5139
+ 537 0
= 8 5141
imp 93 5142
all 5143
spec 221 116 378
spec 5144 54 5145
spec 5140 543 5146
= 54 542
= 54 5141
imp 5101 5149
+ 538 0
= 8 5151
imp 93 5152
all 5153
spec 221 224 378
spec 5154 54 5155
spec 5150 542 5156
= 54 541
= 54 5151
imp 5101 5159
+ 539 0
= 8 5161
imp 93 5162
all 5163
spec 221 223 378
spec 5164 54 5165
spec 5160 541 5166
= 54 540
= 54 5161
imp 5101 5169
+ 563 0
= 8 5171
imp 93 5172
all 5173
spec 221 371 378
spec 5174 54 5175
spec 5170 540 5176
= 54 54
= 54 5171
imp 5101 5179
+ 598 0
= 8 5181
imp 93 5182
all 5183
spec 221 364 378
spec 5184 54 5185
spec 5180 54 5186
refl 54
law 5188
mp 5178 5187 5189
mp 5168 5177 5190
mp 5158 5167 5191
mp 5148 5157 5192
mp 5138 5147 5193
mp 5128 5137 5194
mp 5118 5127 5195
mp 5108 5117 5196
mp 5100 5107 5197
mp 5077 5099 5198
+ 533 4694
= 0 5200
= 5200 0
+ 1 20
spec 6 20 378
+ 1 4686
+ 1 4694
= 5206 5
= 4694 0
+ 1 4685
+ 1 4693
= 5210 5
= 4693 0
+ 20 1
add0 20
law 5214
+ 20 2518
+ 101 2527
= 5217 102
refl 5216
law 5219
subst 5218 2518 1 3510 5220
= 4693 3514
spec 56 20 378
refl 4685
law 5224
subst 5222 506 20 5223 5225
subst 5212 5216 5213 5221 5226
subst 5212 5213 20 5215 5227
refl 5209
law 5229
subst 5211 4685 20 5228 5230
+ 0 4693
= 4694 5232
refl 4686
law 5234
subst 5233 533 1 3338 5235
subst 5208 5209 5203 5231 5236
subst 5208 5203 20 5204 5237
refl 5205
law 5239
subst 5207 4686 20 5238 5240
+ 0 4694
= 5200 5242
refl 4687
law 5244
subst 5243 51 1 3349 5245
subst 5202 5205 5203 5241 5246
subst 5202 5203 20 5204 5247
subst 5201 4687 20 5248 5245
mp 5076 5199 5249
subst 4681 4688 548 5075 5250
spec 214 20 378
subst 1090 4679 548 5251 5252
mp 1086 4678 5253
subst 523 549 521 1085 5254
refl 495
law 5256
subst 522 495 521 5255 5257
+ 51 2520
+ 521 5259
+ 520 2520
= 5261 520
+ 580 2529
= 5263 580
+ 51 2529
+ 585 5265
= 5266 585
imp 5264 5267
imp 553 5268
+ 589 54
+ 554 5270
+ 512 5271
+ 511 5272
+ 510 5273
+ 509 5274
+ 508 5275
+ 507 5276
+ 5277 2542
= 5278 8
+ 55 5277
+ 51 2542
+ 5280 5281
= 5282 612
imp 5279 5283
imp 553 5284
all 5285
+ 618 54
+ 589 5287
+ 554 5288
+ 512 5289
+ 511 5290
+ 510 5291
+ 509 5292
+ 508 5293
+ 5294 2556
= 5295 8
+ 55 5294
+ 51 2556
+ 5297 5298
= 5299 234
imp 5296 5300
imp 617 5301
all 5302
all 5303
+ 647 54
+ 618 5305
+ 589 5306
+ 554 5307
+ 512 5308
+ 511 5309
+ 510 5310
+ 509 5311
+ 5312 101
= 5313 8
+ 55 5312
+ 5315 659
= 5316 234
imp 5314 5317
imp 617 5318
all 5319
all 5320
all 5321
spec 675 520 688
spec 5322 2520 5323
spec 5304 54 5324
spec 5286 520 5325
spec 5269 0 5326
mp 553 5327 694
+ 519 2519
= 5329 519
+ 579 2528
= 5331 579
+ 703 2585
= 5333 703
imp 5332 5334
imp 553 5335
+ 5276 2541
= 5337 8
+ 55 5276
+ 5339 2592
= 5340 612
imp 5338 5341
imp 553 5342
all 5343
+ 5293 2555
= 5345 8
+ 55 5293
+ 5347 2600
= 5348 234
imp 5346 5349
imp 617 5350
all 5351
all 5352
+ 5311 101
= 5354 8
+ 55 5311
+ 5356 659
= 5357 234
imp 5355 5358
imp 617 5359
all 5360
all 5361
all 5362
spec 675 519 688
spec 5363 2519 5364
spec 5353 54 5365
spec 5344 519 5366
spec 5336 8 5367
mp 553 5368 694
+ 518 2518
= 5370 518
+ 578 2527
= 5372 578
+ 751 2616
= 5374 751
imp 5373 5375
imp 553 5376
+ 5275 2540
= 5378 8
+ 55 5275
+ 5380 2623
= 5381 612
imp 5379 5382
imp 553 5383
all 5384
+ 5292 2554
= 5386 8
+ 55 5292
+ 5388 2631
= 5389 234
imp 5387 5390
imp 617 5391
all 5392
all 5393
+ 5310 101
= 5395 8
+ 55 5310
+ 5397 659
= 5398 234
imp 5396 5399
imp 617 5400
all 5401
all 5402
all 5403
spec 675 518 688
spec 5404 2518 5405
spec 5394 54 5406
spec 5385 518 5407
spec 5377 20 5408
mp 553 5409 694
+ 517 2517
= 5411 517
+ 577 2526
= 5413 577
+ 822 2647
= 5415 822
imp 5414 5416
imp 553 5417
+ 5274 2539
= 5419 8
+ 55 5274
+ 5421 2654
= 5422 612
imp 5420 5423
imp 553 5424
all 5425
+ 5291 2553
= 5427 8
+ 55 5291
+ 5429 2662
= 5430 234
imp 5428 5431
imp 617 5432
all 5433
all 5434
+ 5309 101
= 5436 8
+ 55 5309
+ 5438 659
= 5439 234
imp 5437 5440
imp 617 5441
all 5442
all 5443
all 5444
spec 675 517 688
spec 5445 2517 5446
spec 5435 54 5447
spec 5426 517 5448
spec 5418 101 5449
mp 553 5450 694
+ 516 2516
= 5452 516
+ 576 2525
= 5454 576
+ 868 2678
= 5456 868
imp 5455 5457
imp 553 5458
+ 5273 2538
= 5460 8
+ 55 5273
+ 5462 2685
= 5463 612
imp 5461 5464
imp 553 5465
all 5466
+ 5290 2552
= 5468 8
+ 55 5290
+ 5470 2693
= 5471 234
imp 5469 5472
imp 617 5473
all 5474
all 5475
+ 5308 101
= 5477 8
+ 55 5308
+ 5479 659
= 5480 234
imp 5478 5481
imp 617 5482
all 5483
all 5484
all 5485
spec 675 516 688
spec 5486 2516 5487
spec 5476 54 5488
spec 5467 516 5489
spec 5459 116 5490
mp 553 5491 694
+ 515 1625
= 5493 515
+ 575 1641
= 5495 575
+ 914 2709
= 5497 914
imp 5496 5498
imp 553 5499
+ 5272 1661
= 5501 8
+ 55 5272
+ 5503 2716
= 5504 612
imp 5502 5505
imp 553 5506
all 5507
+ 5289 1682
= 5509 8
+ 55 5289
+ 5511 2724
= 5512 234
imp 5510 5513
imp 617 5514
all 5515
all 5516
+ 5307 101
= 5518 8
+ 55 5307
+ 5520 659
= 5521 234
imp 5519 5522
imp 617 5523
all 5524
all 5525
all 5526
spec 675 515 688
spec 5527 1625 5528
spec 5517 54 5529
spec 5508 515 5530
spec 5500 224 5531
mp 553 5532 694
+ 514 1624
= 5534 514
+ 574 1640
= 5536 574
+ 960 1946
= 5538 960
imp 5537 5539
imp 553 5540
+ 5271 1660
= 5542 8
+ 55 5271
+ 5544 1953
= 5545 612
imp 5543 5546
imp 553 5547
all 5548
+ 5288 1681
= 5550 8
+ 55 5288
+ 5552 1961
= 5553 234
imp 5551 5554
imp 617 5555
all 5556
all 5557
+ 5306 101
= 5559 8
+ 55 5306
+ 5561 659
= 5562 234
imp 5560 5563
imp 617 5564
all 5565
all 5566
all 5567
spec 675 514 688
spec 5568 1624 5569
spec 5558 54 5570
spec 5549 514 5571
spec 5541 223 5572
mp 553 5573 694
+ 513 1128
= 5575 513
+ 573 1147
= 5577 573
+ 1006 1973
= 5579 1006
imp 5578 5580
imp 553 5581
+ 5270 1170
= 5583 8
+ 55 5270
+ 5585 1978
= 5586 612
imp 5584 5587
imp 553 5588
all 5589
+ 5287 1194
= 5591 8
+ 55 5287
+ 5593 1984
= 5594 234
imp 5592 5595
imp 617 5596
all 5597
all 5598
+ 5305 101
= 5600 8
+ 55 5305
+ 5602 659
= 5603 234
imp 5601 5604
imp 617 5605
all 5606
all 5607
all 5608
spec 675 513 688
spec 5609 1128 5610
spec 5599 54 5611
spec 5590 513 5612
spec 5582 371 5613
mp 553 5614 694
+ 1048 1562
= 5616 1048
imp 553 5617
imp 553 5618
= 5616 612
imp 5043 5620
imp 553 5621
all 5622
= 5616 234
imp 5043 5624
imp 617 5625
all 5626
all 5627
+ 1048 659
= 5629 234
imp 5053 5630
imp 617 5631
all 5632
all 5633
all 5634
spec 675 54 688
spec 5635 1 5636
spec 5628 54 5637
spec 5623 54 5638
spec 5619 364 5639
mp 553 5640 694
mp 553 5641 694
mp 5576 5615 5642
mp 5535 5574 5643
mp 5494 5533 5644
mp 5453 5492 5645
mp 5412 5451 5646
mp 5371 5410 5647
mp 5330 5369 5648
mp 5262 5328 5649
= 1 5259
= 496 521
+ 505 580
= 405 5653
= 1 0
+ 5653 0
= 503 5656
imp 5655 5657
imp 5654 5658
= 443 8
+ 443 1
= 5661 11
imp 5655 5662
imp 5660 5663
all 5664
= 477 8
+ 477 20
= 5667 11
imp 204 5668
imp 5666 5669
all 5670
all 5671
spec 211 496 378
spec 5672 1 5673
spec 5665 521 5674
spec 5659 5259 5675
= 405 0
+ 54 416
+ 54 404
= 5679 0
+ 506 529
+ 505 5681
+ 55 5682
+ 4684 5683
+ 4683 5682
= 5685 520
+ 507 560
+ 506 5687
+ 4692 5688
= 5689 580
+ 55 5688
+ 4697 5691
= 5692 585
imp 5690 5693
imp 745 5694
+ 508 595
+ 507 5696
+ 4704 5697
= 5698 8
+ 55 5697
+ 4709 5700
= 5701 612
imp 5699 5702
imp 745 5703
all 5704
+ 509 624
+ 508 5706
+ 4717 5707
= 5708 8
+ 55 5707
+ 4722 5710
= 5711 234
imp 5709 5712
imp 764 5713
all 5714
all 5715
+ 4740 778
= 5717 234
imp 4739 5718
imp 764 5719
all 5720
all 5721
all 5722
spec 794 4683 807
spec 5723 5682 5724
spec 5716 54 5725
spec 5705 520 5726
spec 5695 0 5727
mp 745 5728 813
+ 4682 5681
= 5730 519
+ 4691 5687
= 5732 579
+ 55 5687
+ 4758 5734
= 5735 703
imp 5733 5736
imp 745 5737
+ 4703 5696
= 5739 8
+ 55 5696
+ 4766 5741
= 5742 612
imp 5740 5743
imp 745 5744
all 5745
+ 4716 5706
= 5747 8
+ 55 5706
+ 4775 5749
= 5750 234
imp 5748 5751
imp 764 5752
all 5753
all 5754
+ 4785 778
= 5756 234
imp 4784 5757
imp 764 5758
all 5759
all 5760
all 5761
spec 794 4682 807
spec 5762 5681 5763
spec 5755 54 5764
spec 5746 519 5765
spec 5738 8 5766
mp 745 5767 813
+ 545 529
= 5769 518
+ 569 560
= 5771 578
+ 55 560
+ 4803 5773
= 5774 751
imp 5772 5775
imp 745 5776
+ 604 595
= 5778 8
+ 55 595
+ 4811 5780
= 5781 612
imp 5779 5782
imp 745 5783
all 5784
+ 633 624
= 5786 8
+ 55 624
+ 4820 5788
= 5789 234
imp 5787 5790
imp 764 5791
all 5792
all 5793
spec 4837 529 4838
spec 5794 54 5795
spec 5785 518 5796
spec 5777 20 5797
mp 745 5798 813
+ 544 528
= 5800 517
+ 568 559
= 5802 577
+ 820 819
= 5804 822
imp 5803 5805
imp 745 5806
+ 603 594
= 5808 8
+ 829 828
= 5810 612
imp 5809 5811
imp 745 5812
all 5813
+ 632 623
= 5815 8
+ 838 837
= 5817 234
imp 5816 5818
imp 764 5819
all 5820
all 5821
+ 4869 778
= 5823 234
imp 4868 5824
imp 764 5825
all 5826
all 5827
all 5828
spec 794 544 807
spec 5829 528 5830
spec 5822 54 5831
spec 5814 517 5832
spec 5807 101 5833
mp 745 5834 813
+ 543 527
= 5836 516
+ 567 558
= 5838 576
+ 866 865
= 5840 868
imp 5839 5841
imp 745 5842
+ 602 593
= 5844 8
+ 875 874
= 5846 612
imp 5845 5847
imp 745 5848
all 5849
+ 631 622
= 5851 8
+ 884 883
= 5853 234
imp 5852 5854
imp 764 5855
all 5856
all 5857
+ 4908 778
= 5859 234
imp 4907 5860
imp 764 5861
all 5862
all 5863
all 5864
spec 794 543 807
spec 5865 527 5866
spec 5858 54 5867
spec 5850 516 5868
spec 5843 116 5869
mp 745 5870 813
+ 542 526
= 5872 515
+ 566 557
= 5874 575
+ 912 911
= 5876 914
imp 5875 5877
imp 745 5878
+ 601 592
= 5880 8
+ 921 920
= 5882 612
imp 5881 5883
imp 745 5884
all 5885
+ 630 621
= 5887 8
+ 930 929
= 5889 234
imp 5888 5890
imp 764 5891
all 5892
all 5893
+ 4947 778
= 5895 234
imp 4946 5896
imp 764 5897
all 5898
all 5899
all 5900
spec 794 542 807
spec 5901 526 5902
spec 5894 54 5903
spec 5886 515 5904
spec 5879 224 5905
mp 745 5906 813
+ 541 525
= 5908 514
+ 565 556
= 5910 574
+ 958 957
= 5912 960
imp 5911 5913
imp 745 5914
+ 600 591
= 5916 8
+ 967 966
= 5918 612
imp 5917 5919
imp 745 5920
all 5921
+ 629 620
= 5923 8
+ 976 975
= 5925 234
imp 5924 5926
imp 764 5927
all 5928
all 5929
+ 4986 778
= 5931 234
imp 4985 5932
imp 764 5933
all 5934
all 5935
all 5936
spec 794 541 807
spec 5937 525 5938
spec 5930 54 5939
spec 5922 514 5940
spec 5915 223 5941
mp 745 5942 813
+ 540 524
= 5944 513
+ 564 555
= 5946 573
+ 1004 1003
= 5948 1006
imp 5947 5949
imp 745 5950
+ 599 590
= 5952 8
+ 1013 1012
= 5954 612
imp 5953 5955
imp 745 5956
all 5957
+ 628 619
= 5959 8
+ 1022 1021
= 5961 234
imp 5960 5962
imp 764 5963
all 5964
all 5965
+ 5025 778
= 5967 234
imp 5024 5968
imp 764 5969
all 5970
all 5971
all 5972
spec 794 540 807
spec 5973 524 5974
spec 5966 54 5975
spec 5958 513 5976
spec 5951 371 5977
mp 745 5978 813
+ 1046 1045
= 5980 1048
imp 553 5981
imp 745 5982
= 5980 612
imp 5043 5984
imp 745 5985
all 5986
= 5980 234
imp 5043 5988
imp 764 5989
all 5990
all 5991
+ 1046 778
= 5993 234
imp 5053 5994
imp 764 5995
all 5996
all 5997
all 5998
spec 794 54 807
spec 5999 1 6000
spec 5992 54 6001
spec 5987 54 6002
spec 5983 364 6003
mp 745 6004 813
mp 553 6005 694
mp 5945 5979 6006
mp 5909 5943 6007
mp 5873 5907 6008
mp 5837 5871 6009
mp 5801 5835 6010
mp 5770 5799 6011
mp 5731 5768 6012
mp 5686 5729 6013
= 416 5683
= 404 0
= 5679 5081
imp 6016 6017
imp 5079 6018
= 442 0
+ 54 442
= 6021 11
imp 6020 6022
imp 5085 6023
all 6024
spec 5095 416 5096
spec 6025 4684 6026
spec 6019 5683 6027
mp 5077 6028 5198
+ 51 5682
+ 6030 2521
+ 5682 2520
= 6032 5682
+ 5688 2529
= 6034 5688
+ 51 5688
+ 6036 2533
= 6037 5691
imp 6035 6038
imp 745 6039
+ 5697 2542
= 6041 8
+ 51 5697
+ 6043 2546
= 6044 612
imp 6042 6045
imp 745 6046
all 6047
+ 5707 2556
= 6049 8
+ 51 5707
+ 6051 2560
= 6052 234
imp 6050 6053
imp 764 6054
all 6055
all 6056
+ 510 653
+ 509 6058
+ 6059 101
= 6060 8
+ 51 6059
+ 6062 778
= 6063 234
imp 6061 6064
imp 764 6065
all 6066
all 6067
all 6068
spec 794 5682 807
spec 6069 2520 6070
spec 6057 54 6071
spec 6048 5682 6072
spec 6040 0 6073
mp 745 6074 813
+ 5681 2519
= 6076 5681
+ 5687 2528
= 6078 5687
+ 5734 2585
= 6080 5734
imp 6079 6081
imp 553 6082
+ 5696 2541
= 6084 8
+ 5741 2592
= 6086 612
imp 6085 6087
imp 553 6088
all 6089
+ 5706 2555
= 6091 8
+ 5749 2600
= 6093 234
imp 6092 6094
imp 617 6095
all 6096
all 6097
+ 6058 101
= 6099 8
+ 55 6058
+ 6101 659
= 6102 234
imp 6100 6103
imp 617 6104
all 6105
all 6106
all 6107
spec 675 5681 688
spec 6108 2519 6109
spec 6098 54 6110
spec 6090 5681 6111
spec 6083 8 6112
mp 553 6113 694
+ 529 2518
= 6115 529
+ 560 2527
= 6117 560
+ 5773 2616
= 6119 5773
imp 6118 6120
imp 553 6121
+ 595 2540
= 6123 8
+ 5780 2623
= 6125 612
imp 6124 6126
imp 553 6127
all 6128
+ 624 2554
= 6130 8
+ 5788 2631
= 6132 234
imp 6131 6133
imp 617 6134
all 6135
all 6136
+ 55 653
+ 6138 659
= 6139 234
imp 776 6140
imp 617 6141
all 6142
all 6143
all 6144
spec 675 529 688
spec 6145 2518 6146
spec 6137 54 6147
spec 6129 529 6148
spec 6122 20 6149
mp 553 6150 694
+ 528 2517
= 6152 528
+ 559 2526
= 6154 559
+ 819 2647
= 6156 819
imp 6155 6157
imp 553 6158
+ 594 2539
= 6160 8
+ 828 2654
= 6162 612
imp 6161 6163
imp 553 6164
all 6165
+ 623 2553
= 6167 8
+ 837 2662
= 6169 234
imp 6168 6170
imp 617 6171
all 6172
all 6173
spec 854 2517 855
spec 6174 54 6175
spec 6166 528 6176
spec 6159 101 6177
mp 553 6178 694
+ 527 2516
= 6180 527
+ 558 2525
= 6182 558
+ 865 2678
= 6184 865
imp 6183 6185
imp 553 6186
+ 593 2538
= 6188 8
+ 874 2685
= 6190 612
imp 6189 6191
imp 553 6192
all 6193
+ 622 2552
= 6195 8
+ 883 2693
= 6197 234
imp 6196 6198
imp 617 6199
all 6200
all 6201
spec 900 2516 901
spec 6202 54 6203
spec 6194 527 6204
spec 6187 116 6205
mp 553 6206 694
+ 526 1625
= 6208 526
+ 557 1641
= 6210 557
+ 911 2709
= 6212 911
imp 6211 6213
imp 553 6214
+ 592 1661
= 6216 8
+ 920 2716
= 6218 612
imp 6217 6219
imp 553 6220
all 6221
+ 621 1682
= 6223 8
+ 929 2724
= 6225 234
imp 6224 6226
imp 617 6227
all 6228
all 6229
spec 946 1625 947
spec 6230 54 6231
spec 6222 526 6232
spec 6215 224 6233
mp 553 6234 694
+ 525 1624
= 6236 525
+ 556 1640
= 6238 556
+ 957 1946
= 6240 957
imp 6239 6241
imp 553 6242
+ 591 1660
= 6244 8
+ 966 1953
= 6246 612
imp 6245 6247
imp 553 6248
all 6249
+ 620 1681
= 6251 8
+ 975 1961
= 6253 234
imp 6252 6254
imp 617 6255
all 6256
all 6257
spec 992 1624 993
spec 6258 54 6259
spec 6250 525 6260
spec 6243 223 6261
mp 553 6262 694
+ 1003 1973
= 6264 1003
imp 1522 6265
imp 553 6266
+ 1012 1978
= 6268 612
imp 1530 6269
imp 553 6270
all 6271
+ 1021 1984
= 6273 234
imp 1539 6274
imp 617 6275
all 6276
all 6277
spec 1038 1128 1039
spec 6278 54 6279
spec 6272 524 6280
spec 6267 371 6281
mp 553 6282 694
mp 1520 6283 1582
mp 6237 6263 6284
mp 6209 6235 6285
mp 6181 6207 6286
mp 6153 6179 6287
mp 6116 6151 6288
mp 6077 6114 6289
mp 6033 6075 6290
= 415 6030
+ 533 5688
= 403 6293
+ 6293 0
= 404 6295
imp 93 6296
imp 6294 6297
= 441 8
= 442 11
imp 204 6300
imp 6299 6301
all 6302
= 475 8
+ 475 20
= 6305 11
imp 204 6306
imp 6304 6307
all 6308
all 6309
spec 211 415 378
spec 6310 0 6311
spec 6303 6030 6312
spec 6298 2521 6313
= 403 0
+ 510 1129
+ 509 6316
+ 508 6317
+ 507 6318
+ 216 6319
+ 505 6320
+ 51 6321
+ 506 2049
+ 533 6323
+ 51 6324
+ 6322 6325
+ 6321 6324
= 6327 5682
+ 511 1148
+ 510 6329
+ 509 6330
+ 508 6331
+ 534 6332
+ 506 6333
+ 507 2065
+ 216 6335
+ 6334 6336
= 6337 5688
+ 51 6334
+ 51 6336
+ 6339 6340
= 6341 6036
imp 6338 6342
imp 1283 6343
+ 512 1171
+ 511 6345
+ 510 6346
+ 509 6347
+ 535 6348
+ 507 6349
+ 508 2085
+ 534 6351
+ 6350 6352
= 6353 8
+ 51 6350
+ 51 6352
+ 6355 6356
= 6357 1297
imp 6354 6358
imp 1283 6359
all 6360
+ 554 1195
+ 512 6362
+ 511 6363
+ 510 6364
+ 536 6365
+ 508 6366
+ 509 2106
+ 535 6368
+ 6367 6369
= 6370 8
+ 51 6367
+ 51 6369
+ 6372 6373
= 6374 234
imp 6371 6375
imp 1302 6376
all 6377
all 6378
+ 618 2120
+ 589 6380
+ 554 6381
+ 512 6382
+ 511 6383
+ 537 6384
+ 509 6385
+ 6386 101
= 6387 8
+ 51 6386
+ 6389 659
= 6390 234
imp 6388 6391
imp 1302 6392
all 6393
all 6394
all 6395
spec 1330 6321 1331
spec 6396 6324 6397
spec 6379 1 6398
spec 6361 5682 6399
spec 6344 0 6400
mp 1283 6401 1337
+ 6320 6323
= 6403 5681
+ 6333 6335
= 6405 5687
+ 55 6333
+ 51 6335
+ 6407 6408
= 6409 5734
imp 6406 6410
imp 553 6411
+ 6349 6351
= 6413 8
+ 55 6349
+ 51 6351
+ 6415 6416
= 6417 612
imp 6414 6418
imp 553 6419
all 6420
+ 6366 6368
= 6422 8
+ 55 6366
+ 51 6368
+ 6424 6425
= 6426 234
imp 6423 6427
imp 617 6428
all 6429
all 6430
+ 6385 101
= 6432 8
+ 55 6385
+ 6434 659
= 6435 234
imp 6433 6436
imp 617 6437
all 6438
all 6439
all 6440
spec 675 6320 688
spec 6441 6323 6442
spec 6431 54 6443
spec 6421 5681 6444
spec 6412 8 6445
mp 553 6446 694
+ 6319 2049
= 6448 529
+ 6332 2065
= 6450 560
+ 51 6332
+ 55 2065
+ 6452 6453
= 6454 5773
imp 6451 6455
imp 745 6456
+ 6348 2085
= 6458 8
+ 51 6348
+ 55 2085
+ 6460 6461
= 6462 612
imp 6459 6463
imp 745 6464
all 6465
+ 6365 2106
= 6467 8
+ 51 6365
+ 55 2106
+ 6469 6470
= 6471 234
imp 6468 6472
imp 764 6473
all 6474
all 6475
+ 6384 101
= 6477 8
+ 51 6384
+ 6479 778
= 6480 234
imp 6478 6481
imp 764 6482
all 6483
all 6484
all 6485
spec 794 6319 807
spec 6486 2049 6487
spec 6476 54 6488
spec 6466 529 6489
spec 6457 20 6490
mp 745 6491 813
+ 6318 2048
= 6493 528
+ 6331 2064
= 6495 559
+ 55 6331
+ 6497 2239
= 6498 819
imp 6496 6499
imp 553 6500
+ 6347 2084
= 6502 8
+ 55 6347
+ 6504 2247
= 6505 612
imp 6503 6506
imp 553 6507
all 6508
+ 6364 2105
= 6510 8
+ 55 6364
+ 6512 2256
= 6513 234
imp 6511 6514
imp 617 6515
all 6516
all 6517
+ 6383 101
= 6519 8
+ 55 6383
+ 6521 659
= 6522 234
imp 6520 6523
imp 617 6524
all 6525
all 6526
all 6527
spec 675 6318 688
spec 6528 2048 6529
spec 6518 54 6530
spec 6509 528 6531
spec 6501 101 6532
mp 553 6533 694
+ 6317 2047
= 6535 527
+ 6330 2063
= 6537 558
+ 55 6330
+ 6539 2284
= 6540 865
imp 6538 6541
imp 553 6542
+ 6346 2083
= 6544 8
+ 55 6346
+ 6546 2292
= 6547 612
imp 6545 6548
imp 553 6549
all 6550
+ 6363 2104
= 6552 8
+ 55 6363
+ 6554 2301
= 6555 234
imp 6553 6556
imp 617 6557
all 6558
all 6559
+ 6382 101
= 6561 8
+ 55 6382
+ 6563 659
= 6564 234
imp 6562 6565
imp 617 6566
all 6567
all 6568
all 6569
spec 675 6317 688
spec 6570 2047 6571
spec 6560 54 6572
spec 6551 527 6573
spec 6543 116 6574
mp 553 6575 694
+ 6316 2046
= 6577 526
+ 6329 2062
= 6579 557
+ 55 6329
+ 6581 2329
= 6582 911
imp 6580 6583
imp 553 6584
+ 6345 2082
= 6586 8
+ 55 6345
+ 6588 2337
= 6589 612
imp 6587 6590
imp 553 6591
all 6592
+ 6362 2103
= 6594 8
+ 55 6362
+ 6596 2346
= 6597 234
imp 6595 6598
imp 617 6599
all 6600
all 6601
+ 6381 101
= 6603 8
+ 55 6381
+ 6605 659
= 6606 234
imp 6604 6607
imp 617 6608
all 6609
all 6610
all 6611
spec 675 6316 688
spec 6612 2046 6613
spec 6602 54 6614
spec 6593 526 6615
spec 6585 224 6616
mp 553 6617 694
+ 1129 1120
= 6619 525
+ 1148 1140
= 6621 556
+ 55 1148
+ 6623 2374
= 6624 957
imp 6622 6625
imp 553 6626
+ 1171 1163
= 6628 8
+ 55 1171
+ 6630 2382
= 6631 612
imp 6629 6632
imp 553 6633
all 6634
+ 1195 1187
= 6636 8
+ 55 1195
+ 6638 2391
= 6639 234
imp 6637 6640
imp 617 6641
all 6642
all 6643
+ 6380 101
= 6645 8
+ 55 6380
+ 6647 659
= 6648 234
imp 6646 6649
imp 617 6650
all 6651
all 6652
all 6653
spec 675 1129 688
spec 6654 1120 6655
spec 6644 54 6656
spec 6635 525 6657
spec 6627 223 6658
mp 553 6659 694
+ 1524 1523
= 6661 1003
imp 2417 6662
imp 553 6663
+ 1532 1531
= 6665 612
imp 2423 6666
imp 553 6667
all 6668
+ 1541 1540
= 6670 234
imp 2430 6671
imp 617 6672
all 6673
all 6674
+ 55 2120
+ 6676 659
= 6677 234
imp 2438 6678
imp 617 6679
all 6680
all 6681
all 6682
spec 675 1128 688
spec 6683 524 6684
spec 6675 54 6685
spec 6669 524 6686
spec 6664 371 6687
mp 553 6688 694
mp 2415 6689 2479
mp 6620 6660 6690
mp 6578 6618 6691
mp 6536 6576 6692
mp 6494 6534 6693
mp 6449 6492 6694
mp 6404 6447 6695
mp 6328 6402 6696
= 370 6325
= 414 6322
+ 533 6334
= 401 6700
= 402 0
+ 6700 0
= 403 6703
imp 6702 6704
imp 6701 6705
= 438 8
= 440 0
= 441 11
imp 6708 6709
imp 6707 6710
all 6711
= 472 8
+ 472 20
= 6714 11
imp 204 6715
imp 6713 6716
all 6717
all 6718
spec 211 414 378
spec 6719 370 6720
spec 6712 6322 6721
spec 6706 6325 6722
= 401 0
+ 509 2039
+ 508 6725
+ 507 6726
+ 216 6727
+ 505 6728
+ 51 6729
+ 6730 4186
+ 6729 4185
= 6732 6321
+ 510 2056
+ 509 6734
+ 508 6735
+ 534 6736
+ 506 6737
+ 6738 4191
= 6739 6334
+ 51 6738
+ 6741 4195
= 6742 6339
imp 6740 6743
imp 1283 6744
+ 511 2076
+ 510 6746
+ 509 6747
+ 535 6748
+ 507 6749
+ 6750 4201
= 6751 8
+ 51 6750
+ 6753 4205
= 6754 1297
imp 6752 6755
imp 1283 6756
all 6757
+ 512 2097
+ 511 6759
+ 510 6760
+ 536 6761
+ 508 6762
+ 6763 4212
= 6764 8
+ 51 6763
+ 6766 4216
= 6767 234
imp 6765 6768
imp 1302 6769
all 6770
all 6771
+ 554 2122
+ 512 6773
+ 511 6774
+ 537 6775
+ 509 6776
+ 6777 101
= 6778 8
+ 51 6777
+ 6780 659
= 6781 234
imp 6779 6782
imp 1302 6783
all 6784
all 6785
all 6786
spec 1330 6729 1331
spec 6787 4185 6788
spec 6772 1 6789
spec 6758 6321 6790
spec 6745 0 6791
mp 1283 6792 1337
+ 6728 1134
= 6794 6320
+ 6737 1153
= 6796 6333
+ 55 6737
+ 6798 4248
= 6799 6407
imp 6797 6800
imp 553 6801
+ 6749 1176
= 6803 8
+ 55 6749
+ 6805 4256
= 6806 612
imp 6804 6807
imp 553 6808
all 6809
+ 6762 1200
= 6811 8
+ 55 6762
+ 6813 4265
= 6814 234
imp 6812 6815
imp 617 6816
all 6817
all 6818
+ 6776 101
= 6820 8
+ 55 6776
+ 6822 659
= 6823 234
imp 6821 6824
imp 617 6825
all 6826
all 6827
all 6828
spec 675 6728 688
spec 6829 1134 6830
spec 6819 54 6831
spec 6810 6320 6832
spec 6802 8 6833
mp 553 6834 694
+ 6727 1133
= 6836 6319
+ 6736 1152
= 6838 6332
+ 51 6736
+ 6840 1287
= 6841 6452
imp 6839 6842
imp 1283 6843
+ 6748 1175
= 6845 8
+ 51 6748
+ 6847 1295
= 6848 1297
imp 6846 6849
imp 1283 6850
all 6851
+ 6761 1199
= 6853 8
+ 51 6761
+ 6855 1306
= 6856 234
imp 6854 6857
imp 1302 6858
all 6859
all 6860
+ 6775 101
= 6862 8
+ 51 6775
+ 6864 659
= 6865 234
imp 6863 6866
imp 1302 6867
all 6868
all 6869
all 6870
spec 1330 6727 1331
spec 6871 1133 6872
spec 6861 1 6873
spec 6852 6319 6874
spec 6844 20 6875
mp 1283 6876 1337
+ 6726 1132
= 6878 6318
+ 6735 1151
= 6880 6331
+ 55 6735
+ 6882 1344
= 6883 6497
imp 6881 6884
imp 553 6885
+ 6747 1174
= 6887 8
+ 55 6747
+ 6889 1352
= 6890 612
imp 6888 6891
imp 553 6892
all 6893
+ 6760 1198
= 6895 8
+ 55 6760
+ 6897 1361
= 6898 234
imp 6896 6899
imp 617 6900
all 6901
all 6902
+ 6774 101
= 6904 8
+ 55 6774
+ 6906 659
= 6907 234
imp 6905 6908
imp 617 6909
all 6910
all 6911
all 6912
spec 675 6726 688
spec 6913 1132 6914
spec 6903 54 6915
spec 6894 6318 6916
spec 6886 101 6917
mp 553 6918 694
+ 6725 1131
= 6920 6317
+ 6734 1150
= 6922 6330
+ 55 6734
+ 6924 1389
= 6925 6539
imp 6923 6926
imp 553 6927
+ 6746 1173
= 6929 8
+ 55 6746
+ 6931 1397
= 6932 612
imp 6930 6933
imp 553 6934
all 6935
+ 6759 1197
= 6937 8
+ 55 6759
+ 6939 1406
= 6940 234
imp 6938 6941
imp 617 6942
all 6943
all 6944
+ 6773 101
= 6946 8
+ 55 6773
+ 6948 659
= 6949 234
imp 6947 6950
imp 617 6951
all 6952
all 6953
all 6954
spec 675 6725 688
spec 6955 1131 6956
spec 6945 54 6957
spec 6936 6317 6958
spec 6928 116 6959
mp 553 6960 694
+ 2039 1130
= 6962 6316
+ 2056 1149
= 6964 6329
+ 55 2056
+ 6966 1434
= 6967 6581
imp 6965 6968
imp 553 6969
+ 2076 1172
= 6971 8
+ 55 2076
+ 6973 1442
= 6974 612
imp 6972 6975
imp 553 6976
all 6977
+ 2097 1196
= 6979 8
+ 55 2097
+ 6981 1451
= 6982 234
imp 6980 6983
imp 617 6984
all 6985
all 6986
+ 55 2122
+ 6988 659
= 6989 234
imp 2354 6990
imp 617 6991
all 6992
all 6993
all 6994
spec 675 2039 688
spec 6995 1130 6996
spec 6987 54 6997
spec 6978 6316 6998
spec 6970 224 6999
mp 553 7000 694
+ 2373 1479
= 7002 6623
imp 4434 7003
imp 553 7004
+ 2381 1487
= 7006 612
imp 4440 7007
imp 553 7008
all 7009
+ 2390 1496
= 7011 234
imp 4447 7012
imp 617 7013
all 7014
all 7015
spec 2407 1129 2408
spec 7016 54 7017
spec 7010 1129 7018
spec 7005 223 7019
mp 553 7020 694
mp 4432 7021 4487
mp 6963 7001 7022
mp 6921 6961 7023
mp 6879 6919 7024
mp 6837 6877 7025
mp 6795 6835 7026
mp 6733 6793 7027
= 413 6730
+ 533 6738
= 400 7030
+ 7030 0
= 401 7032
imp 3203 7033
imp 7031 7034
= 437 8
= 438 11
imp 2492 7037
imp 7036 7038
all 7039
= 471 8
+ 471 20
= 7042 11
imp 204 7043
imp 7041 7044
all 7045
all 7046
spec 211 413 378
spec 7047 371 7048
spec 7040 6730 7049
spec 7035 4186 7050
= 400 0
+ 507 2857
+ 216 7053
+ 505 7054
+ 51 7055
+ 508 1626
+ 534 7057
+ 216 7058
+ 533 7059
+ 51 7060
+ 7056 7061
+ 7055 7060
= 7063 6729
+ 508 2869
+ 534 7065
+ 506 7066
+ 509 1642
+ 535 7068
+ 534 7069
+ 216 7070
+ 7067 7071
= 7072 6738
+ 51 7067
+ 51 7071
+ 7074 7075
= 7076 6741
imp 7073 7077
imp 1283 7078
+ 509 2885
+ 535 7080
+ 507 7081
+ 510 1662
+ 536 7083
+ 535 7084
+ 534 7085
+ 7082 7086
= 7087 8
+ 51 7082
+ 51 7086
+ 7089 7090
= 7091 1297
imp 7088 7092
imp 1283 7093
all 7094
+ 510 2902
+ 536 7096
+ 508 7097
+ 511 1683
+ 537 7099
+ 536 7100
+ 535 7101
+ 7098 7102
= 7103 8
+ 51 7098
+ 51 7102
+ 7105 7106
= 7107 234
imp 7104 7108
imp 1302 7109
all 7110
all 7111
+ 539 2123
+ 511 7113
+ 537 7114
+ 509 7115
+ 7116 101
= 7117 8
+ 51 7116
+ 7119 659
= 7120 234
imp 7118 7121
imp 1302 7122
all 7123
all 7124
all 7125
spec 1330 7055 1331
spec 7126 7060 7127
spec 7112 1 7128
spec 7095 6729 7129
spec 7079 0 7130
mp 1283 7131 1337
+ 7054 7059
= 7133 6728
+ 7066 7070
= 7135 6737
+ 55 7066
+ 51 7070
+ 7137 7138
= 7139 6798
imp 7136 7140
imp 553 7141
+ 7081 7085
= 7143 8
+ 55 7081
+ 51 7085
+ 7145 7146
= 7147 612
imp 7144 7148
imp 553 7149
all 7150
+ 7097 7101
= 7152 8
+ 55 7097
+ 51 7101
+ 7154 7155
= 7156 234
imp 7153 7157
imp 617 7158
all 7159
all 7160
+ 7115 101
= 7162 8
+ 55 7115
+ 7164 659
= 7165 234
imp 7163 7166
imp 617 7167
all 7168
all 7169
all 7170
spec 675 7054 688
spec 7171 7059 7172
spec 7161 54 7173
spec 7151 6728 7174
spec 7142 8 7175
mp 553 7176 694
+ 7053 7058
= 7178 6727
+ 7065 7069
= 7180 6736
+ 51 7065
+ 51 7069
+ 7182 7183
= 7184 6840
imp 7181 7185
imp 1283 7186
+ 7080 7084
= 7188 8
+ 51 7080
+ 51 7084
+ 7190 7191
= 7192 1297
imp 7189 7193
imp 1283 7194
all 7195
+ 7096 7100
= 7197 8
+ 51 7096
+ 51 7100
+ 7199 7200
= 7201 234
imp 7198 7202
imp 1302 7203
all 7204
all 7205
+ 7114 101
= 7207 8
+ 51 7114
+ 7209 659
= 7210 234
imp 7208 7211
imp 1302 7212
all 7213
all 7214
all 7215
spec 1330 7053 1331
spec 7216 7058 7217
spec 7206 1 7218
spec 7196 6727 7219
spec 7187 20 7220
mp 1283 7221 1337
+ 2857 7057
= 7223 6726
+ 2869 7068
= 7225 6735
+ 55 2869
+ 51 7068
+ 7227 7228
= 7229 6882
imp 7226 7230
imp 553 7231
+ 2885 7083
= 7233 8
+ 55 2885
+ 51 7083
+ 7235 7236
= 7237 612
imp 7234 7238
imp 553 7239
all 7240
+ 2902 7099
= 7242 8
+ 55 2902
+ 51 7099
+ 7244 7245
= 7246 234
imp 7243 7247
imp 617 7248
all 7249
all 7250
+ 7113 101
= 7252 8
+ 55 7113
+ 7254 659
= 7255 234
imp 7253 7256
imp 617 7257
all 7258
all 7259
all 7260
spec 675 2857 688
spec 7261 7057 7262
spec 7251 54 7263
spec 7241 6726 7264
spec 7232 101 7265
mp 553 7266 694
+ 2040 1626
= 7268 6725
+ 2057 1642
= 7270 6734
+ 55 1642
+ 3078 7272
= 7273 6924
imp 7271 7274
imp 745 7275
+ 2077 1662
= 7277 8
+ 55 1662
+ 3086 7279
= 7280 612
imp 7278 7281
imp 745 7282
all 7283
+ 2098 1683
= 7285 8
+ 55 1683
+ 3095 7287
= 7288 234
imp 7286 7289
imp 764 7290
all 7291
all 7292
+ 51 2123
+ 7294 778
= 7295 234
imp 2309 7296
imp 764 7297
all 7298
all 7299
all 7300
spec 794 2040 807
spec 7301 1626 7302
spec 7293 54 7303
spec 7284 6725 7304
spec 7276 116 7305
mp 745 7306 813
+ 2328 1904
= 7308 6966
imp 2708 7309
imp 745 7310
+ 2336 1912
= 7312 612
imp 2715 7313
imp 745 7314
all 7315
+ 2345 1921
= 7317 234
imp 2723 7318
imp 764 7319
all 7320
all 7321
+ 2355 778
= 7323 234
imp 2354 7324
imp 764 7325
all 7326
all 7327
all 7328
spec 794 2039 807
spec 7329 1625 7330
spec 7322 54 7331
spec 7316 2039 7332
spec 7311 224 7333
mp 745 7334 813
mp 2706 7335 2820
mp 7269 7307 7336
mp 7224 7267 7337
mp 7179 7222 7338
mp 7134 7177 7339
mp 7064 7132 7340
= 412 7061
= 411 7056
+ 533 7067
= 399 7344
= 225 0
+ 7344 0
= 400 7347
imp 7346 7348
imp 7345 7349
= 435 8
= 436 0
= 437 11
imp 7352 7353
imp 7351 7354
all 7355
= 469 8
+ 469 20
= 7358 11
imp 204 7359
imp 7357 7360
all 7361
all 7362
spec 211 411 378
spec 7363 412 7364
spec 7356 7056 7365
spec 7350 7061 7366
= 399 0
+ 533 7054
+ 51 7369
+ 4184 7370
+ 4183 7369
= 7372 7055
+ 216 7066
+ 4190 7374
= 7375 7067
+ 51 7374
+ 4194 7377
= 7378 7074
imp 7376 7379
imp 1283 7380
+ 534 7081
+ 4200 7382
= 7383 8
+ 51 7382
+ 4204 7385
= 7386 1297
imp 7384 7387
imp 1283 7388
all 7389
+ 535 7097
+ 4211 7391
= 7392 8
+ 51 7391
+ 4215 7394
= 7395 234
imp 7393 7396
imp 1302 7397
all 7398
all 7399
spec 4236 7369 4237
spec 7400 1 7401
spec 7390 7055 7402
spec 7381 0 7403
mp 1283 7404 1337
+ 2519 7054
= 7406 7054
+ 2528 7066
= 7408 7066
+ 51 7066
+ 4247 7410
= 7411 7137
imp 7409 7412
imp 553 7413
+ 2541 7081
= 7415 8
+ 51 7081
+ 4255 7417
= 7418 612
imp 7416 7419
imp 553 7420
all 7421
+ 2555 7097
= 7423 8
+ 51 7097
+ 4264 7425
= 7426 234
imp 7424 7427
imp 617 7428
all 7429
all 7430
spec 4281 7054 4282
spec 7431 54 7432
spec 7422 7054 7433
spec 7414 8 7434
mp 553 7435 694
+ 2518 7053
= 7437 7053
+ 2527 7065
= 7439 7065
+ 2616 7182
= 7441 7182
imp 7440 7442
imp 1283 7443
+ 2540 7080
= 7445 8
+ 2623 7190
= 7447 1297
imp 7446 7448
imp 1283 7449
all 7450
+ 2554 7096
= 7452 8
+ 2631 7199
= 7454 234
imp 7453 7455
imp 1302 7456
all 7457
all 7458
spec 4320 7053 4321
spec 7459 1 7460
spec 7451 7053 7461
spec 7444 20 7462
mp 1283 7463 1337
+ 2517 2857
= 7465 2857
+ 2526 2869
= 7467 2869
+ 2647 7227
= 7469 7227
imp 7468 7470
imp 745 7471
+ 2539 2885
= 7473 8
+ 2654 7235
= 7475 612
imp 7474 7476
imp 745 7477
all 7478
+ 2553 2902
= 7480 8
+ 2662 7244
= 7482 234
imp 7481 7483
imp 764 7484
all 7485
all 7486
+ 4352 778
= 7488 234
imp 4351 7489
imp 764 7490
all 7491
all 7492
all 7493
spec 794 2517 807
spec 7494 2857 7495
spec 7487 54 7496
spec 7479 2857 7497
spec 7472 101 7498
mp 745 7499 813
+ 2678 3078
= 7501 3078
imp 3076 7502
imp 1283 7503
+ 2685 3086
= 7505 1297
imp 3084 7506
imp 1283 7507
all 7508
+ 2693 3095
= 7510 234
imp 3093 7511
imp 1302 7512
all 7513
all 7514
spec 4396 2040 4397
spec 7515 1 7516
spec 7509 2040 7517
spec 7504 116 7518
mp 1283 7519 1337
mp 3074 7520 3187
mp 7466 7500 7521
mp 7438 7464 7522
mp 7407 7436 7523
mp 7373 7405 7524
= 360 7370
= 398 0
= 399 4499
imp 7527 7528
imp 4498 7529
= 434 0
= 435 11
imp 7531 7532
imp 203 7533
all 7534
spec 4512 360 4513
spec 7535 4184 7536
spec 7530 7370 7537
mp 4496 7538 4551
+ 3683 2861
+ 3682 2860
= 7541 7369
+ 3692 2872
= 7543 7374
+ 3696 2876
= 7545 7377
imp 7544 7546
imp 1283 7547
+ 3706 2888
= 7549 8
+ 3710 2892
= 7551 1297
imp 7550 7552
imp 1283 7553
all 7554
+ 3721 2905
= 7556 8
+ 3725 2909
= 7558 234
imp 7557 7559
imp 1302 7560
all 7561
all 7562
+ 511 4223
+ 537 7564
+ 536 7565
+ 7566 101
= 7567 8
+ 51 7566
+ 7569 659
= 7570 234
imp 7568 7571
imp 1302 7572
all 7573
all 7574
all 7575
spec 1330 3682 1331
spec 7576 2860 7577
spec 7563 1 7578
spec 7555 7369 7579
spec 7548 0 7580
mp 1283 7581 1337
+ 3681 2859
= 7583 7054
+ 3691 2871
= 7585 7066
+ 3758 2943
= 7587 7410
imp 7586 7588
imp 1283 7589
+ 3705 2887
= 7591 8
+ 3766 2951
= 7593 1297
imp 7592 7594
imp 1283 7595
all 7596
+ 3720 2904
= 7598 8
+ 3775 2960
= 7600 234
imp 7599 7601
imp 1302 7602
all 7603
all 7604
+ 7565 101
= 7606 8
+ 51 7565
+ 7608 659
= 7609 234
imp 7607 7610
imp 1302 7611
all 7612
all 7613
all 7614
spec 1330 3681 1331
spec 7615 2859 7616
spec 7605 1 7617
spec 7597 7054 7618
spec 7590 8 7619
mp 1283 7620 1337
+ 3680 2858
= 7622 7053
+ 3690 2870
= 7624 7065
+ 3803 2988
= 7626 7182
imp 7625 7627
imp 1283 7628
+ 3704 2886
= 7630 8
+ 3811 2996
= 7632 1297
imp 7631 7633
imp 1283 7634
all 7635
+ 3719 2903
= 7637 8
+ 3820 3005
= 7639 234
imp 7638 7640
imp 1302 7641
all 7642
all 7643
+ 7564 101
= 7645 8
+ 51 7564
+ 7647 659
= 7648 234
imp 7646 7649
imp 1302 7650
all 7651
all 7652
all 7653
spec 1330 3680 1331
spec 7654 2858 7655
spec 7644 1 7656
spec 7636 7053 7657
spec 7629 20 7658
mp 1283 7659 1337
+ 3848 3033
= 7661 7227
imp 7468 7662
imp 553 7663
+ 3856 3041
= 7665 612
imp 7474 7666
imp 553 7667
all 7668
+ 3865 3050
= 7670 234
imp 7481 7671
imp 617 7672
all 7673
all 7674
+ 55 4223
+ 7676 659
= 7677 234
imp 4351 7678
imp 617 7679
all 7680
all 7681
all 7682
spec 675 2517 688
spec 7683 2857 7684
spec 7675 54 7685
spec 7669 2857 7686
spec 7664 101 7687
mp 553 7688 694
mp 7466 7689 7521
mp 7623 7660 7690
mp 7584 7621 7691
mp 7542 7582 7692
= 116 4115
+ 4115 0
= 398 7695
imp 3197 7696
imp 7694 7697
= 224 8
= 434 11
imp 3203 7700
imp 7699 7701
all 7702
+ 223 20
= 7704 11
imp 204 7705
imp 3202 7706
all 7707
all 7708
spec 211 101 378
spec 7709 223 7710
spec 7703 3683 7711
spec 7698 2861 7712
mp 3999 7713 4177
mp 3193 7714 3464
subst 7527 7540 7370 7693 7715
mp 7526 7539 7716
subst 7368 7371 7056 7525 7717
mp 7343 7367 7718
+ 3679 2856
+ 3678 2855
= 7721 7060
+ 3689 2868
= 7723 7071
+ 3695 2875
= 7725 7075
imp 7724 7726
imp 1283 7727
+ 3703 2884
= 7729 8
+ 3709 2891
= 7731 1297
imp 7730 7732
imp 1283 7733
all 7734
+ 3718 2901
= 7736 8
+ 3724 2908
= 7738 234
imp 7737 7739
imp 1302 7740
all 7741
all 7742
spec 3746 2855 3747
spec 7743 1 7744
spec 7735 7060 7745
spec 7728 0 7746
mp 1283 7747 1337
+ 3677 2854
= 7749 7059
+ 3688 2867
= 7751 7070
+ 3757 2942
= 7753 7138
imp 7752 7754
imp 1283 7755
+ 3702 2883
= 7757 8
+ 3765 2950
= 7759 1297
imp 7758 7760
imp 1283 7761
all 7762
+ 3717 2900
= 7764 8
+ 3774 2959
= 7766 234
imp 7765 7767
imp 1302 7768
all 7769
all 7770
spec 3791 2854 3792
spec 7771 1 7772
spec 7763 7059 7773
spec 7756 8 7774
mp 1283 7775 1337
+ 3676 2853
= 7777 7058
+ 3687 2866
= 7779 7069
+ 3802 2987
= 7781 7183
imp 7780 7782
imp 1283 7783
+ 3701 2882
= 7785 8
+ 3810 2995
= 7787 1297
imp 7786 7788
imp 1283 7789
all 7790
+ 3716 2899
= 7792 8
+ 3819 3004
= 7794 234
imp 7793 7795
imp 1302 7796
all 7797
all 7798
spec 3836 2853 3837
spec 7799 1 7800
spec 7791 7058 7801
spec 7784 20 7802
mp 1283 7803 1337
+ 1627 2852
= 7805 7057
+ 1643 2865
= 7807 7068
+ 3847 3032
= 7809 7228
imp 7808 7810
imp 1283 7811
+ 1663 2881
= 7813 8
+ 3855 3040
= 7815 1297
imp 7814 7816
imp 1283 7817
all 7818
+ 1684 2898
= 7820 8
+ 3864 3049
= 7822 234
imp 7821 7823
imp 1302 7824
all 7825
all 7826
+ 3874 659
= 7828 234
imp 3873 7829
imp 1302 7830
all 7831
all 7832
all 7833
spec 1330 1627 1331
spec 7834 2852 7835
spec 7827 1 7836
spec 7819 7057 7837
spec 7812 101 7838
mp 1283 7839 1337
+ 1859 3077
= 7841 7272
imp 3891 7842
imp 745 7843
+ 1867 3085
= 7845 612
imp 3897 7846
imp 745 7847
all 7848
+ 1876 3094
= 7850 234
imp 3904 7851
imp 764 7852
all 7853
all 7854
+ 3913 778
= 7856 234
imp 3912 7857
imp 764 7858
all 7859
all 7860
all 7861
spec 794 1626 807
spec 7862 2516 7863
spec 7855 54 7864
spec 7849 1626 7865
spec 7844 116 7866
mp 745 7867 813
mp 3889 7868 3993
mp 7806 7840 7869
mp 7778 7804 7870
mp 7750 7776 7871
mp 7722 7748 7872
= 225 4004
imp 4008 7874
imp 4002 7875
= 223 0
= 436 11
imp 7877 7878
imp 3208 7879
all 7880
spec 4018 116 4019
spec 7881 3679 7882
spec 7876 2856 7883
mp 4000 7884 4113
mp 3194 7885 3355
subst 7346 7720 7061 7873 7886
mp 7342 7719 7887
subst 7052 7062 6730 7341 7888
mp 7029 7051 7889
mp 4495 7890 4673
subst 6724 6731 6322 7028 7891
mp 6699 6723 7892
+ 2052 4687
+ 2051 4686
= 7895 6324
+ 2067 4694
= 7897 6336
+ 2071 4698
= 7899 6340
imp 7898 7900
imp 1283 7901
+ 2087 4706
= 7903 8
+ 2091 4710
= 7905 1297
imp 7904 7906
imp 1283 7907
all 7908
+ 2108 4719
= 7910 8
+ 2112 4723
= 7912 234
imp 7911 7913
imp 1302 7914
all 7915
all 7916
+ 598 1212
+ 563 7918
+ 539 7919
+ 538 7920
+ 537 7921
+ 536 7922
+ 7923 101
= 7924 8
+ 51 7923
+ 7926 659
= 7927 234
imp 7925 7928
imp 1302 7929
all 7930
all 7931
all 7932
spec 1330 2051 1331
spec 7933 4686 7934
spec 7917 1 7935
spec 7909 6324 7936
spec 7902 0 7937
mp 1283 7938 1337
+ 2050 4685
= 7940 6323
+ 2066 4693
= 7942 6335
+ 2149 4759
= 7944 6408
imp 7943 7945
imp 1283 7946
+ 2086 4705
= 7948 8
+ 2157 4767
= 7950 1297
imp 7949 7951
imp 1283 7952
all 7953
+ 2107 4718
= 7955 8
+ 2166 4776
= 7957 234
imp 7956 7958
imp 1302 7959
all 7960
all 7961
+ 7922 101
= 7963 8
+ 51 7922
+ 7965 659
= 7966 234
imp 7964 7967
imp 1302 7968
all 7969
all 7970
all 7971
spec 1330 2050 1331
spec 7972 4685 7973
spec 7962 1 7974
spec 7954 6323 7975
spec 7947 8 7976
mp 1283 7977 1337
+ 2049 2518
= 7979 2049
+ 2065 2527
= 7981 2065
+ 2194 4804
= 7983 6453
imp 7982 7984
imp 745 7985
+ 2085 2540
= 7987 8
+ 2202 4812
= 7989 612
imp 7988 7990
imp 745 7991
all 7992
+ 2106 2554
= 7994 8
+ 2211 4821
= 7996 234
imp 7995 7997
imp 764 7998
all 7999
all 8000
+ 7921 101
= 8002 8
+ 51 7921
+ 8004 778
= 8005 234
imp 8003 8006
imp 764 8007
all 8008
all 8009
all 8010
spec 794 2049 807
spec 8011 2518 8012
spec 8001 54 8013
spec 7993 2049 8014
spec 7986 20 8015
mp 745 8016 813
+ 2048 2517
= 8018 2048
+ 2064 2526
= 8020 2064
+ 2239 2647
= 8022 2239
imp 8021 8023
imp 1283 8024
+ 2084 2539
= 8026 8
+ 2247 2654
= 8028 1297
imp 8027 8029
imp 1283 8030
all 8031
+ 2105 2553
= 8033 8
+ 2256 2662
= 8035 234
imp 8034 8036
imp 1302 8037
all 8038
all 8039
+ 7920 101
= 8041 8
+ 51 7920
+ 8043 659
= 8044 234
imp 8042 8045
imp 1302 8046
all 8047
all 8048
all 8049
spec 1330 2048 1331
spec 8050 2517 8051
spec 8040 1 8052
spec 8032 2048 8053
spec 8025 101 8054
mp 1283 8055 1337
+ 2047 2516
= 8057 2047
+ 2063 2525
= 8059 2063
+ 2284 2678
= 8061 2284
imp 8060 8062
imp 1283 8063
+ 2083 2538
= 8065 8
+ 2292 2685
= 8067 1297
imp 8066 8068
imp 1283 8069
all 8070
+ 2104 2552
= 8072 8
+ 2301 2693
= 8074 234
imp 8073 8075
imp 1302 8076
all 8077
all 8078
+ 7919 101
= 8080 8
+ 51 7919
+ 8082 659
= 8083 234
imp 8081 8084
imp 1302 8085
all 8086
all 8087
all 8088
spec 1330 2047 1331
spec 8089 2516 8090
spec 8079 1 8091
spec 8071 2047 8092
spec 8064 116 8093
mp 1283 8094 1337
+ 2046 1625
= 8096 2046
+ 2062 1641
= 8098 2062
+ 2329 2709
= 8100 2329
imp 8099 8101
imp 1283 8102
+ 2082 1661
= 8104 8
+ 2337 2716
= 8106 1297
imp 8105 8107
imp 1283 8108
all 8109
+ 2103 1682
= 8111 8
+ 2346 2724
= 8113 234
imp 8112 8114
imp 1302 8115
all 8116
all 8117
+ 7918 101
= 8119 8
+ 51 7918
+ 8121 659
= 8122 234
imp 8120 8123
imp 1302 8124
all 8125
all 8126
all 8127
spec 1330 2046 1331
spec 8128 1625 8129
spec 8118 1 8130
spec 8110 2046 8131
spec 8103 224 8132
mp 1283 8133 1337
+ 2374 1946
= 8135 2374
imp 1945 8136
imp 1283 8137
+ 2382 1953
= 8139 1297
imp 1952 8140
imp 1283 8141
all 8142
+ 2391 1961
= 8144 234
imp 1960 8145
imp 1302 8146
all 8147
all 8148
+ 51 1212
+ 8150 659
= 8151 234
imp 1504 8152
imp 1302 8153
all 8154
all 8155
all 8156
spec 1330 1120 1331
spec 8157 1624 8158
spec 8149 1 8159
spec 8143 1120 8160
spec 8138 223 8161
mp 1283 8162 1337
mp 1943 8163 2004
mp 8097 8134 8164
mp 8058 8095 8165
mp 8019 8056 8166
mp 7980 8017 8167
mp 7941 7978 8168
mp 7896 7939 8169
= 362 3546
+ 3546 0
= 402 8172
imp 5080 8173
imp 8171 8174
= 439 8
= 440 11
imp 4003 8177
imp 8176 8178
all 8179
= 473 8
+ 473 20
= 8182 11
imp 204 8183
imp 8181 8184
all 8185
all 8186
spec 211 364 378
spec 8187 20 8188
spec 8180 2052 8189
spec 8175 4687 8190
mp 2488 8191 3672
mp 5076 8192 5249
subst 6702 7894 6325 8170 8193
mp 6698 7893 8194
subst 6315 6326 6030 6697 8195
mp 6292 6314 8196
mp 2827 8197 3542
subst 6016 6031 5683 6291 8198
mp 6015 6029 8199
subst 5680 5684 521 6014 8200
spec 214 416 378
subst 5677 5678 521 8201 8202
mp 5652 5676 8203
= 1 2520
= 1 5102
imp 5655 8206
spec 220 1 5105
spec 8207 2520 8208
= 1 2519
= 1 217
imp 5655 8211
spec 5114 1 5115
spec 8212 2519 8213
= 1 2518
= 1 5111
imp 5655 8216
spec 5124 1 5125
spec 8217 2518 8218
= 1 2517
= 1 5121
imp 5655 8221
spec 5134 1 5135
spec 8222 2517 8223
= 1 2516
= 1 5131
imp 5655 8226
spec 5144 1 5145
spec 8227 2516 8228
= 1 1625
= 1 5141
imp 5655 8231
spec 5154 1 5155
spec 8232 1625 8233
= 1 1624
= 1 5151
imp 5655 8236
spec 5164 1 5165
spec 8237 1624 8238
= 1 1128
= 1 5161
imp 5655 8241
spec 5174 1 5175
spec 8242 1128 8243
= 1 1
= 1 5171
imp 5655 8246
spec 5184 1 5185
spec 8247 1 8248
refl 1
law 8250
mp 8245 8249 8251
mp 8240 8244 8252
mp 8235 8239 8253
mp 8230 8234 8254
mp 8225 8229 8255
mp 8220 8224 8256
mp 8215 8219 8257
mp 8210 8214 8258
mp 8205 8209 8259
mp 5651 8204 8260
subst 504 5260 521 5650 8261
subst 504 521 495 5258 8262
mp 501 502 8263
intro 8264
mp 433 499 8265
+ 423 0
= 8267 403
imp 8268 83
all 8269
imp 8270 83
+ 451 0
= 8272 441
imp 8273 83
all 8274
imp 8275 83
+ 441 8
= 457 8277
imp 8278 83
all 8279
imp 8280 83
imp 389 8281
imp 8276 8282
+ 1107 0
= 8284 475
imp 8285 83
all 8286
imp 8287 83
+ 1109 0
+ 475 8
= 8289 8290
imp 8291 83
all 8292
imp 8293 83
imp 97 8294
imp 8288 8295
all 8296
+ 364 439
+ 8298 116
+ 8299 646
+ 362 371
+ 8300 8301
+ 224 473
+ 8302 8303
+ 8304 0
= 8305 101
imp 8306 83
all 8307
imp 8308 83
+ 8304 20
+ 8310 0
= 8311 124
imp 8312 83
all 8313
imp 8314 83
imp 97 8315
imp 8309 8316
all 8317
all 8318
spec 133 494 378
spec 8319 415 8320
spec 8297 148 8321
spec 8283 0 8322
+ 365 0
= 8324 402
imp 8325 83
all 8326
imp 8327 83
+ 422 0
= 8329 401
imp 8330 83
all 8331
imp 8332 83
+ 449 0
= 8334 438
imp 8335 83
all 8336
imp 8337 83
+ 450 0
= 8339 8
imp 8340 83
all 8341
imp 8342 83
+ 438 8
= 8272 8344
imp 8345 83
all 8346
imp 8347 83
imp 8343 8348
imp 8338 8349
+ 1105 0
= 8351 472
imp 8352 83
all 8353
imp 8354 83
+ 1607 0
+ 472 8
= 8356 8357
imp 8358 83
all 8359
imp 8360 83
imp 97 8361
imp 8355 8362
all 8363
+ 8302 0
= 8365 101
imp 8366 83
all 8367
imp 8368 83
+ 8302 20
+ 8370 0
= 8371 124
imp 8372 83
all 8373
imp 8374 83
imp 97 8375
imp 8369 8376
all 8377
all 8378
spec 133 493 378
spec 8379 414 8380
spec 8364 372 8381
spec 8350 370 8382
+ 421 0
= 8384 364
imp 8385 83
all 8386
imp 8387 83
+ 420 0
= 8389 400
imp 8390 83
all 8391
imp 8392 83
+ 447 0
= 8394 437
imp 8395 83
all 8396
imp 8397 83
+ 448 0
= 8399 8
imp 8400 83
all 8401
imp 8402 83
+ 437 8
= 8334 8404
imp 8405 83
all 8406
imp 8407 83
imp 8403 8408
imp 8398 8409
+ 1103 0
= 8411 471
imp 8412 83
all 8413
imp 8414 83
+ 2028 0
+ 471 8
= 8416 8417
imp 8418 83
all 8419
imp 8420 83
imp 97 8421
imp 8415 8422
all 8423
+ 8300 0
= 8425 101
imp 8426 83
all 8427
imp 8428 83
+ 8300 20
+ 8430 0
= 8431 124
imp 8432 83
all 8433
imp 8434 83
imp 97 8435
imp 8429 8436
all 8437
all 8438
spec 133 491 378
spec 8439 413 8440
spec 8424 492 8441
spec 8410 371 8442
= 363 225
imp 8444 83
all 8445
imp 8446 83
+ 419 0
= 8448 399
imp 8449 83
all 8450
imp 8451 83
+ 446 0
= 8453 435
imp 8454 83
all 8455
imp 8456 83
+ 439 0
= 8458 8
imp 8459 83
all 8460
imp 8461 83
+ 435 8
= 8394 8463
imp 8464 83
all 8465
imp 8466 83
imp 8462 8467
imp 8457 8468
+ 1102 0
= 8470 469
imp 8471 83
all 8472
imp 8473 83
+ 2504 0
+ 469 8
= 8475 8476
imp 8477 83
all 8478
imp 8479 83
imp 97 8480
imp 8474 8481
all 8482
+ 8299 0
= 8484 101
imp 8485 83
all 8486
imp 8487 83
+ 8299 20
+ 8489 0
= 8490 124
imp 8491 83
all 8492
imp 8493 83
imp 97 8494
imp 8488 8495
all 8496
all 8497
spec 133 490 378
spec 8498 411 8499
spec 8483 364 8500
spec 8469 412 8501
= 11 398
imp 8503 83
all 8504
imp 8505 83
+ 418 0
= 8507 20
imp 8508 83
all 8509
imp 8510 83
+ 445 0
= 8512 101
imp 8513 83
all 8514
imp 8515 83
= 8453 124
imp 8517 83
all 8518
imp 8519 83
imp 97 8520
imp 8516 8521
+ 1101 0
= 8523 116
imp 8524 83
all 8525
imp 8526 83
+ 2841 0
+ 116 8
= 8528 8529
imp 8530 83
all 8531
imp 8532 83
imp 97 8533
imp 8527 8534
all 8535
+ 8298 0
= 8537 101
imp 8538 83
all 8539
imp 8540 83
+ 8298 20
+ 8542 0
= 8543 124
imp 8544 83
all 8545
imp 8546 83
imp 97 8547
imp 8541 8548
all 8549
all 8550
spec 133 358 378
spec 8551 8 8552
spec 8536 0 8553
spec 8522 360 8554
= 358 8
= 8512 8
imp 8557 83
all 8558
imp 8559 83
imp 2851 8560
spec 99 358 378
spec 8561 8 8562
= 0 20
refl 8
law 8565
subst 8564 8 358 378 8566
mp 8556 8563 8567
mp 8511 8555 8568
spec 99 0 378
spec 98 360 8570
mp 361 8571 378
mp 8506 8569 8572
mp 8452 8502 8573
= 364 412
imp 2492 8462
spec 99 364 378
spec 8576 412 8577
= 0 225
refl 412
law 8580
subst 8579 412 364 378 8581
mp 8575 8578 8582
mp 8447 8574 8583
mp 8393 8443 8584
= 492 371
imp 2016 8403
spec 99 492 378
spec 8587 371 8588
mp 8586 8589 378
mp 8388 8585 8590
mp 8333 8383 8591
= 372 370
imp 1595 8343
spec 99 372 378
spec 8594 370 8595
= 0 402
refl 370
law 8598
subst 8597 370 372 378 8599
mp 8593 8596 8600
mp 8328 8592 8601
mp 8271 8323 8602
mp 384 8603 378
mp 429 8266 8604
mp 410 417 8605
intro 8606
mp 385 397 8607
mp 377 380 8608
imp 335 83
spec 356 0 378
spec 355 20 8611
+ 423 101
s 8613
+ 8614 0
= 8615 8613
imp 8616 83
all 8617
imp 8618 83
+ 494 20
spec 161 8620 378
+ 403 9
+ 8622 0
= 8623 8613
imp 8624 83
all 8625
imp 8626 83
= 8615 8622
imp 8628 83
all 8629
imp 8630 83
+ 451 116
s 8632
+ 8633 0
+ 441 148
= 8634 8635
imp 8636 83
all 8637
imp 8638 83
+ 8635 0
= 8640 8
imp 8641 83
all 8642
imp 8643 83
= 8634 8
imp 8645 83
all 8646
imp 8647 83
imp 8644 8648
imp 8639 8649
+ 1107 224
s 8651
+ 8652 0
= 8653 20
imp 8654 83
all 8655
imp 8656 83
= 8653 8
imp 8658 83
all 8659
imp 8660 83
imp 97 8661
imp 8657 8662
all 8663
+ 415 173
s 8620
spec 114 8666 378
spec 8664 8665 8667
spec 8650 8620 8668
+ 8666 1
= 8670 8665
spec 8629 1 378
+ 8614 1
= 8673 0
= 0 8622
= 8622 0
+ 55 4683
+ 6030 8677
+ 5682 4683
= 8679 520
+ 5688 4692
= 8681 580
+ 55 4692
+ 6036 8683
= 8684 585
imp 8682 8685
imp 745 8686
+ 5697 4704
= 8688 8
+ 55 4704
+ 6043 8690
= 8691 612
imp 8689 8692
imp 745 8693
all 8694
+ 5707 4717
= 8696 8
+ 55 4717
+ 6051 8698
= 8699 234
imp 8697 8700
imp 764 8701
all 8702
all 8703
spec 6069 4683 6070
spec 8704 54 8705
spec 8695 520 8706
spec 8687 0 8707
mp 745 8708 813
+ 5681 4682
= 8710 519
+ 5687 4691
= 8712 579
+ 5734 4758
= 8714 703
imp 8713 8715
imp 553 8716
+ 5696 4703
= 8718 8
+ 5741 4766
= 8720 612
imp 8719 8721
imp 553 8722
all 8723
+ 5706 4716
= 8725 8
+ 5749 4775
= 8727 234
imp 8726 8728
imp 617 8729
all 8730
all 8731
spec 6108 4682 6109
spec 8732 54 8733
spec 8724 519 8734
spec 8717 8 8735
mp 553 8736 694
+ 5773 4803
= 8738 751
imp 747 8739
imp 553 8740
+ 5780 4811
= 8742 612
imp 756 8743
imp 553 8744
all 8745
+ 5788 4820
= 8747 234
imp 766 8748
imp 617 8749
all 8750
all 8751
spec 6145 545 6146
spec 8752 54 8753
spec 8746 518 8754
spec 8741 20 8755
mp 553 8756 694
mp 743 8757 1082
mp 8711 8737 8758
mp 8680 8709 8759
= 173 8677
= 9 0
= 8622 6295
imp 8762 8763
imp 6294 8764
= 148 0
= 8635 11
imp 8766 8767
imp 6299 8768
all 8769
spec 6310 173 6311
spec 8770 6030 8771
spec 8765 8677 8772
mp 6292 8773 8196
+ 54 8
= 8775 0
+ 4684 2521
+ 4683 2520
= 8778 4683
+ 4692 2529
= 8780 4692
+ 4697 2533
= 8782 8683
imp 8781 8783
imp 745 8784
+ 4704 2542
= 8786 8
+ 4709 2546
= 8788 612
imp 8787 8789
imp 745 8790
all 8791
+ 4717 2556
= 8793 8
+ 4722 2560
= 8795 234
imp 8794 8796
imp 764 8797
all 8798
all 8799
spec 5723 2520 5724
spec 8800 54 8801
spec 8792 4683 8802
spec 8785 0 8803
mp 745 8804 813
+ 4682 2519
= 8806 4682
+ 4691 2528
= 8808 4691
+ 4758 2585
= 8810 4758
imp 8809 8811
imp 1283 8812
+ 4703 2541
= 8814 8
+ 4766 2592
= 8816 1297
imp 8815 8817
imp 1283 8818
all 8819
+ 4716 2555
= 8821 8
+ 4775 2600
= 8823 234
imp 8822 8824
imp 1302 8825
all 8826
all 8827
spec 4792 2519 4793
spec 8828 1 8829
spec 8820 4682 8830
spec 8813 8 8831
mp 1283 8832 1337
+ 4803 2616
= 8834 4803
imp 4802 8835
imp 1283 8836
+ 4811 2623
= 8838 1297
imp 4810 8839
imp 1283 8840
all 8841
+ 4820 2631
= 8843 234
imp 4819 8844
imp 1302 8845
all 8846
all 8847
+ 4830 659
= 8849 234
imp 4829 8850
imp 1302 8851
all 8852
all 8853
all 8854
spec 1330 545 1331
spec 8855 2518 8856
spec 8848 1 8857
spec 8842 545 8858
spec 8837 20 8859
mp 1283 8860 1337
mp 4800 8861 5072
mp 8807 8833 8862
mp 8779 8805 8863
= 8775 5081
imp 93 8865
imp 5079 8866
spec 5095 0 5096
spec 5094 4684 8868
spec 8867 2521 8869
mp 5077 8870 5198
mp 2827 8871 3542
subst 8776 8777 8677 8864 8872
spec 214 0 378
subst 8762 213 8677 8873 8874
mp 8761 8774 8875
subst 8676 8678 521 8760 8876
refl 8665
law 8878
subst 8675 8665 521 8877 8879
= 8666 521
= 8614 5653
= 8673 5656
imp 5655 8883
imp 8882 8884
= 8633 8
+ 8633 1
= 8887 11
imp 5655 8888
imp 8886 8889
all 8890
= 8652 8
+ 8652 20
= 8893 11
imp 204 8894
imp 8892 8895
all 8896
all 8897
spec 211 8666 378
spec 8898 1 8899
spec 8891 521 8900
spec 8885 5259 8901
= 8614 0
+ 54 8620
+ 54 8613
= 8905 0
= 8620 5683
= 8613 0
= 8905 5081
imp 8908 8909
imp 5079 8910
= 8632 0
+ 54 8632
= 8913 11
imp 8912 8914
imp 5085 8915
all 8916
spec 5095 8620 5096
spec 8917 4684 8918
spec 8911 5683 8919
mp 5077 8920 5198
+ 532 4687
+ 531 4686
= 8923 5682
+ 562 4694
= 8925 5688
+ 582 4698
= 8927 5691
imp 8926 8928
imp 553 8929
+ 597 4706
= 8931 8
+ 609 4710
= 8933 612
imp 8932 8934
imp 553 8935
all 8936
+ 626 4719
= 8938 8
+ 638 4723
= 8940 234
imp 8939 8941
imp 617 8942
all 8943
all 8944
spec 666 4686 689
spec 8945 54 8946
spec 8937 5682 8947
spec 8930 0 8948
mp 553 8949 694
+ 530 4685
= 8951 5681
+ 561 4693
= 8953 5687
+ 700 4759
= 8955 5734
imp 8954 8956
imp 553 8957
+ 596 4705
= 8959 8
+ 709 4767
= 8961 612
imp 8960 8962
imp 553 8963
all 8964
+ 625 4718
= 8966 8
+ 718 4776
= 8968 234
imp 8967 8969
imp 617 8970
all 8971
all 8972
spec 735 4685 736
spec 8973 54 8974
spec 8965 5681 8975
spec 8958 8 8976
mp 553 8977 694
+ 748 4804
= 8979 5773
imp 6118 8980
imp 745 8981
+ 757 4812
= 8983 612
imp 6124 8984
imp 745 8985
all 8986
+ 767 4821
= 8988 234
imp 6131 8989
imp 764 8990
all 8991
all 8992
spec 785 2518 808
spec 8993 54 8994
spec 8987 529 8995
spec 8982 20 8996
mp 745 8997 813
mp 6116 8998 6288
mp 8952 8978 8999
mp 8924 8950 9000
= 8613 1091
imp 5080 9002
imp 1089 9003
= 8632 11
imp 4003 9005
imp 1095 9006
all 9007
spec 1114 20 1115
spec 9008 532 9009
spec 9004 4687 9010
mp 1087 9011 4677
mp 5076 9012 5249
subst 8908 8922 5683 9001 9013
mp 8907 8921 9014
subst 8906 5684 521 6014 9015
spec 214 8620 378
subst 8903 8904 521 9016 9017
mp 8881 8902 9018
mp 5651 9019 8260
subst 8674 5260 521 5650 9020
subst 8674 521 8665 8880 9021
mp 8671 8672 9022
intro 9023
mp 8631 8669 9024
+ 403 0
= 9026 423
imp 9027 83
all 9028
imp 9029 83
+ 441 0
= 9031 451
imp 9032 83
all 9033
imp 9034 83
+ 451 8
= 8640 9036
imp 9037 83
all 9038
imp 9039 83
imp 166 9040
imp 9035 9041
+ 475 0
= 9043 1107
imp 9044 83
all 9045
imp 9046 83
+ 6305 0
+ 1107 8
= 9048 9049
imp 9050 83
all 9051
imp 9052 83
imp 97 9053
imp 9047 9054
all 9055
+ 371 439
+ 224 9057
+ 362 364
+ 9058 9059
+ 9060 473
+ 646 223
+ 9061 9062
+ 9063 0
= 9064 101
imp 9065 83
all 9066
imp 9067 83
+ 9063 20
+ 9069 0
= 9070 124
imp 9071 83
all 9072
imp 9073 83
imp 97 9074
imp 9068 9075
all 9076
all 9077
spec 133 415 378
spec 9078 494 9079
spec 9056 173 9080
spec 9042 20 9081
+ 402 0
= 9083 365
imp 9084 83
all 9085
imp 9086 83
+ 401 0
= 9088 422
imp 9089 83
all 9090
imp 9091 83
+ 438 0
= 9093 449
imp 9094 83
all 9095
imp 9096 83
+ 440 0
= 9098 8
imp 9099 83
all 9100
imp 9101 83
+ 449 8
= 9031 9103
imp 9104 83
all 9105
imp 9106 83
imp 9102 9107
imp 9097 9108
+ 472 0
= 9110 1105
imp 9111 83
all 9112
imp 9113 83
+ 6714 0
+ 1105 8
= 9115 9116
imp 9117 83
all 9118
imp 9119 83
imp 97 9120
imp 9114 9121
all 9122
+ 9061 0
= 9124 101
imp 9125 83
all 9126
imp 9127 83
+ 9061 20
+ 9129 0
= 9130 124
imp 9131 83
all 9132
imp 9133 83
imp 97 9134
imp 9128 9135
all 9136
all 9137
spec 133 414 378
spec 9138 493 9139
spec 9123 370 9140
spec 9109 372 9141
= 4591 421
imp 9143 83
all 9144
imp 9145 83
+ 400 0
= 9147 420
imp 9148 83
all 9149
imp 9150 83
+ 437 0
= 9152 447
imp 9153 83
all 9154
imp 9155 83
= 363 8
imp 9157 83
all 9158
imp 9159 83
+ 447 8
= 9093 9161
imp 9162 83
all 9163
imp 9164 83
imp 9160 9165
imp 9156 9166
+ 471 0
= 9168 1103
imp 9169 83
all 9170
imp 9171 83
+ 7042 0
+ 1103 8
= 9173 9174
imp 9175 83
all 9176
imp 9177 83
imp 97 9178
imp 9172 9179
all 9180
+ 9060 0
= 9182 101
imp 9183 83
all 9184
imp 9185 83
+ 9060 20
+ 9187 0
= 9188 124
imp 9189 83
all 9190
imp 9191 83
imp 97 9192
imp 9186 9193
all 9194
all 9195
spec 133 413 378
spec 9196 491 9197
spec 9181 371 9198
spec 9167 492 9199
+ 225 0
= 9201 362
imp 9202 83
all 9203
imp 9204 83
+ 399 0
= 9206 419
imp 9207 83
all 9208
imp 9209 83
+ 435 0
= 9211 446
imp 9212 83
all 9213
imp 9214 83
+ 436 0
= 9216 8
imp 9217 83
all 9218
imp 9219 83
+ 446 8
= 9152 9221
imp 9222 83
all 9223
imp 9224 83
imp 9220 9225
imp 9215 9226
+ 469 0
= 9228 1102
imp 9229 83
all 9230
imp 9231 83
+ 7358 0
+ 1102 8
= 9233 9234
imp 9235 83
all 9236
imp 9237 83
imp 97 9238
imp 9232 9239
all 9240
+ 9058 0
= 9242 101
imp 9243 83
all 9244
imp 9245 83
+ 9058 20
+ 9247 0
= 9248 124
imp 9249 83
all 9250
imp 9251 83
imp 97 9252
imp 9246 9253
all 9254
all 9255
spec 133 411 378
spec 9256 490 9257
spec 9241 412 9258
spec 9227 364 9259
+ 398 0
= 9261 8
imp 9262 83
all 9263
imp 9264 83
= 28 418
imp 9266 83
all 9267
imp 9268 83
= 102 445
imp 9270 83
all 9271
imp 9272 83
+ 434 0
= 9274 8
imp 9275 83
all 9276
imp 9277 83
+ 445 8
= 9211 9279
imp 9280 83
all 9281
imp 9282 83
imp 9278 9283
imp 9273 9284
= 117 1101
imp 9286 83
all 9287
imp 9288 83
+ 1101 8
= 123 9290
imp 9291 83
all 9292
imp 9293 83
imp 97 9294
imp 9289 9295
all 9296
= 3244 101
imp 9298 83
all 9299
imp 9300 83
+ 224 20
+ 9302 0
= 9303 124
imp 9304 83
all 9305
imp 9306 83
imp 97 9307
imp 9301 9308
all 9309
all 9310
spec 133 8 378
spec 9311 358 9312
spec 9297 360 9313
spec 9285 0 9314
imp 204 110
spec 99 8 378
spec 9316 358 9317
mp 359 9318 378
mp 9269 9315 9319
= 360 0
imp 7527 9278
spec 99 360 378
spec 9322 0 9323
= 0 8
refl 0
law 9326
subst 9325 0 360 378 9327
mp 9321 9324 9328
mp 9265 9320 9329
mp 9210 9260 9330
= 412 364
imp 7346 9220
spec 99 412 378
spec 9333 364 9334
mp 9332 9335 378
mp 9205 9331 9336
mp 9151 9200 9337
= 371 492
imp 3203 9160
spec 99 371 378
spec 9340 492 9341
= 0 421
refl 492
law 9344
subst 9343 492 371 378 9345
mp 9339 9342 9346
mp 9146 9338 9347
mp 9092 9142 9348
imp 6702 9102
spec 99 370 378
spec 9350 372 9351
mp 373 9352 378
mp 9087 9349 9353
mp 9030 9082 9354
mp 335 9355 378
mp 8627 9025 9356
mp 8619 8621 9357
intro 9358
mp 8610 8612 9359
mp 110 8609 9360
intro 9361
imp 369 373
= 8324 362
imp 9364 83
all 9365
imp 9366 83
imp 9367 306
imp 9368 83
imp 9363 9369
mp 9363 378 378
intro 9371
intro 9372
mp 9370 378 9373
intro 9374
dne 9375
mp 369 9376 378
mp 373 9362 9377
intro 9378
s 365
+ 9380 0
= 9381 362
imp 9382 83
all 9383
imp 9384 83
imp 9385 83
s 450
+ 9387 0
= 9388 8
imp 9389 83
all 9390
imp 9391 83
imp 9392 83
= 11 450
imp 9394 83
all 9395
imp 9396 83
imp 9393 9397
spec 356 372 378
spec 9398 364 9399
+ 20 225
+ 9401 364
+ 9402 362
s 9403
+ 9404 0
= 9405 9403
imp 9406 83
all 9407
imp 9408 83
+ 8 412
+ 9410 371
+ 9411 364
spec 161 9412 378
+ 418 362
+ 9414 421
+ 9415 9380
+ 9416 0
= 9417 9403
imp 9418 83
all 9419
imp 9420 83
= 9405 9416
imp 9422 83
all 9423
imp 9424 83
+ 101 436
+ 9426 362
+ 9427 439
s 9428
+ 9429 0
+ 445 439
+ 9431 448
+ 9432 9387
= 9430 9433
imp 9434 83
all 9435
imp 9436 83
+ 9433 0
= 9438 8
imp 9439 83
all 9440
imp 9441 83
= 9430 8
imp 9443 83
all 9444
imp 9445 83
imp 9442 9446
imp 9437 9447
+ 116 470
+ 9449 439
+ 9450 473
s 9451
+ 9452 0
= 9453 20
imp 9454 83
all 9455
imp 9456 83
= 9453 8
imp 9458 83
all 9459
imp 9460 83
imp 97 9461
imp 9457 9462
all 9463
+ 358 364
+ 9465 492
s 372
+ 9466 9467
s 9412
spec 114 9469 378
spec 9464 9468 9470
spec 9448 9412 9471
+ 9469 360
= 9473 9468
spec 9423 360 378
+ 9404 398
= 9476 0
+ 216 518
+ 505 9478
+ 51 9479
= 0 9416
= 9416 0
+ 51 1126
+ 511 540
+ 537 9484
+ 536 9485
+ 535 9486
+ 534 9487
+ 216 9488
+ 505 9489
+ 51 9490
+ 9483 9491
+ 1126 9490
= 9493 9479
+ 512 564
+ 538 9495
+ 537 9496
+ 536 9497
+ 535 9498
+ 534 9499
+ 506 9500
+ 1146 9501
+ 534 578
+ 506 9503
= 9502 9504
+ 51 1146
+ 51 9501
+ 9506 9507
+ 51 9504
= 9508 9509
imp 9505 9510
imp 1283 9511
+ 554 599
+ 539 9513
+ 538 9514
+ 537 9515
+ 536 9516
+ 535 9517
+ 507 9518
+ 1169 9519
= 9520 8
+ 51 1169
+ 51 9519
+ 9522 9523
= 9524 1297
imp 9521 9525
imp 1283 9526
all 9527
+ 589 628
+ 563 9529
+ 539 9530
+ 538 9531
+ 537 9532
+ 536 9533
+ 508 9534
+ 1193 9535
= 9536 8
+ 51 1193
+ 51 9535
+ 9538 9539
= 9540 234
imp 9537 9541
imp 1302 9542
all 9543
all 9544
+ 51 1218
+ 9546 659
= 9547 234
imp 1220 9548
imp 1302 9549
all 9550
all 9551
all 9552
spec 1330 1126 1331
spec 9553 9490 9554
spec 9545 1 9555
spec 9528 9479 9556
spec 9512 0 9557
mp 1283 9558 1337
+ 1125 9489
= 9560 9478
+ 1145 9500
= 9562 9503
+ 55 9500
+ 1239 9564
+ 55 9503
= 9565 9566
imp 9563 9567
imp 745 9568
+ 1168 9518
= 9570 8
+ 55 9518
+ 1247 9572
= 9573 612
imp 9571 9574
imp 745 9575
all 9576
+ 1192 9534
= 9578 8
+ 55 9534
+ 1256 9580
= 9581 234
imp 9579 9582
imp 764 9583
all 9584
all 9585
spec 1273 9489 1274
spec 9586 54 9587
spec 9577 9478 9588
spec 9569 8 9589
mp 745 9590 813
+ 1124 9488
= 9592 518
+ 1144 9499
= 9594 578
+ 51 9499
+ 1286 9596
+ 51 578
= 9597 9598
imp 9595 9599
imp 1283 9600
+ 1167 9517
= 9602 8
+ 51 9517
+ 1294 9604
= 9605 1297
imp 9603 9606
imp 1283 9607
all 9608
+ 1191 9533
= 9610 8
+ 51 9533
+ 1305 9612
= 9613 234
imp 9611 9614
imp 1302 9615
all 9616
all 9617
spec 1322 9488 1332
spec 9618 1 9619
spec 9609 518 9620
spec 9601 20 9621
mp 1283 9622 1337
+ 1123 9487
= 9624 517
+ 1143 9498
= 9626 577
+ 51 9498
+ 1343 9628
= 9629 822
imp 9627 9630
imp 553 9631
+ 1166 9516
= 9633 8
+ 51 9516
+ 1351 9635
= 9636 612
imp 9634 9637
imp 553 9638
all 9639
+ 1190 9532
= 9641 8
+ 51 9532
+ 1360 9643
= 9644 234
imp 9642 9645
imp 617 9646
all 9647
all 9648
spec 1377 9487 1378
spec 9649 54 9650
spec 9640 517 9651
spec 9632 101 9652
mp 553 9653 694
+ 1122 9486
= 9655 516
+ 1142 9497
= 9657 576
+ 51 9497
+ 1388 9659
= 9660 868
imp 9658 9661
imp 553 9662
+ 1165 9515
= 9664 8
+ 51 9515
+ 1396 9666
= 9667 612
imp 9665 9668
imp 553 9669
all 9670
+ 1189 9531
= 9672 8
+ 51 9531
+ 1405 9674
= 9675 234
imp 9673 9676
imp 617 9677
all 9678
all 9679
spec 1422 9486 1423
spec 9680 54 9681
spec 9671 516 9682
spec 9663 116 9683
mp 553 9684 694
+ 1121 9485
= 9686 515
+ 1141 9496
= 9688 575
+ 51 9496
+ 1433 9690
= 9691 914
imp 9689 9692
imp 553 9693
+ 1164 9514
= 9695 8
+ 51 9514
+ 1441 9697
= 9698 612
imp 9696 9699
imp 553 9700
all 9701
+ 1188 9530
= 9703 8
+ 51 9530
+ 1450 9705
= 9706 234
imp 9704 9707
imp 617 9708
all 9709
all 9710
spec 1467 9485 1468
spec 9711 54 9712
spec 9702 515 9713
spec 9694 224 9714
mp 553 9715 694
+ 1120 9484
= 9717 514
+ 1140 9495
= 9719 574
+ 51 9495
+ 1478 9721
= 9722 960
imp 9720 9723
imp 553 9724
+ 1163 9513
= 9726 8
+ 51 9513
+ 1486 9728
= 9729 612
imp 9727 9730
imp 553 9731
all 9732
+ 1187 9529
= 9734 8
+ 51 9529
+ 1495 9736
= 9737 234
imp 9735 9738
imp 617 9739
all 9740
all 9741
spec 1512 9484 1513
spec 9742 54 9743
spec 9733 514 9744
spec 9725 223 9745
mp 553 9746 694
+ 55 564
+ 1523 9748
= 9749 1006
imp 1002 9750
imp 745 9751
+ 55 599
+ 1531 9753
= 9754 612
imp 1011 9755
imp 745 9756
all 9757
+ 55 628
+ 1540 9759
= 9760 234
imp 1020 9761
imp 764 9762
all 9763
all 9764
spec 1555 540 1556
spec 9765 54 9766
spec 9758 513 9767
spec 9752 371 9768
mp 745 9769 813
mp 1000 9770 1077
mp 9718 9747 9771
mp 9687 9716 9772
mp 9656 9685 9773
mp 9625 9654 9774
mp 9593 9623 9775
mp 9561 9591 9776
mp 9494 9559 9777
= 9467 9491
= 9466 9483
+ 533 1146
= 9415 9781
= 9380 0
+ 9781 0
= 9416 9784
imp 9783 9785
imp 9782 9786
= 9432 8
= 9387 0
= 9433 11
imp 9789 9790
imp 9788 9791
all 9792
+ 1101 473
+ 9794 1104
= 9795 8
+ 9795 20
= 9797 11
imp 204 9798
imp 9796 9799
all 9800
all 9801
spec 211 9466 378
spec 9802 9467 9803
spec 9793 9483 9804
spec 9787 9491 9805
= 9415 0
+ 51 1622
+ 9808 1631
+ 51 1639
+ 9810 1650
= 9811 9506
imp 1648 9812
imp 1283 9813
+ 51 1659
+ 9815 1670
= 9816 1297
imp 1668 9817
imp 1283 9818
all 9819
+ 51 1680
+ 9821 1691
= 9822 234
imp 1689 9823
imp 1302 9824
all 9825
all 9826
+ 51 1702
+ 9828 659
= 9829 234
imp 1704 9830
imp 1302 9831
all 9832
all 9833
all 9834
spec 1330 1622 1331
spec 9835 1630 9836
spec 9827 1 9837
spec 9820 1126 9838
spec 9814 0 9839
mp 1283 9840 1337
mp 1634 9841 2010
= 9465 9808
+ 533 1639
= 9414 9844
+ 9844 0
= 9415 9846
imp 2016 9847
imp 9845 9848
= 9431 8
= 9432 11
imp 2022 9851
imp 9850 9852
all 9853
= 9794 8
+ 9794 20
= 9856 11
imp 204 9857
imp 9855 9858
all 9859
all 9860
spec 211 9465 378
spec 9861 492 9862
spec 9854 9808 9863
spec 9849 1631 9864
= 9414 0
+ 2515 2052
+ 2532 2071
= 9868 9810
imp 2069 9869
imp 1283 9870
+ 2545 2091
= 9872 1297
imp 2089 9873
imp 1283 9874
all 9875
+ 2559 2112
= 9877 234
imp 2110 9878
imp 1302 9879
all 9880
all 9881
+ 2567 659
= 9883 234
imp 2129 9884
imp 1302 9885
all 9886
all 9887
all 9888
spec 1330 2044 1331
spec 9889 2051 9890
spec 9882 1 9891
spec 9876 1622 9892
spec 9871 0 9893
mp 1283 9894 1337
mp 2055 9895 2486
= 9414 2831
imp 2492 9897
imp 2830 9898
= 9431 11
imp 2498 9900
imp 2835 9901
all 9902
spec 2846 364 2847
spec 9903 2515 9904
spec 9899 2052 9905
mp 2828 9906 3466
mp 2488 9907 3672
subst 9866 9867 9808 9896 9908
mp 9843 9865 9909
mp 2012 9910 4179
subst 9807 9809 9483 9842 9911
mp 9780 9806 9912
+ 54 372
+ 54 365
= 9915 0
+ 4684 1136
+ 4683 1135
= 9918 9490
+ 4692 1154
= 9920 9501
+ 4697 1158
= 9922 9507
imp 9921 9923
imp 1283 9924
+ 4704 1177
= 9926 8
+ 4709 1181
= 9928 1297
imp 9927 9929
imp 1283 9930
all 9931
+ 4717 1201
= 9933 8
+ 4722 1205
= 9935 234
imp 9934 9936
imp 1302 9937
all 9938
all 9939
spec 4747 1135 4748
spec 9940 1 9941
spec 9932 9490 9942
spec 9925 0 9943
mp 1283 9944 1337
+ 4682 1134
= 9946 9489
+ 4691 1153
= 9948 9500
+ 4758 1240
= 9950 9564
imp 9949 9951
imp 745 9952
+ 4703 1176
= 9954 8
+ 4766 1248
= 9956 612
imp 9955 9957
imp 745 9958
all 9959
+ 4716 1200
= 9961 8
+ 4775 1257
= 9963 234
imp 9962 9964
imp 764 9965
all 9966
all 9967
spec 5762 1134 5763
spec 9968 54 9969
spec 9960 9489 9970
spec 9953 8 9971
mp 745 9972 813
+ 545 1133
= 9974 9488
+ 569 1152
= 9976 9499
+ 4803 1287
= 9978 9596
imp 9977 9979
imp 1283 9980
+ 604 1175
= 9982 8
+ 4811 1295
= 9984 1297
imp 9983 9985
imp 1283 9986
all 9987
+ 633 1199
= 9989 8
+ 4820 1306
= 9991 234
imp 9990 9992
imp 1302 9993
all 9994
all 9995
spec 8855 1133 8856
spec 9996 1 9997
spec 9988 9488 9998
spec 9981 20 9999
mp 1283 10000 1337
+ 544 1132
= 10002 9487
+ 568 1151
= 10004 9498
+ 820 1344
= 10006 9628
imp 10005 10007
imp 1283 10008
+ 603 1174
= 10010 8
+ 829 1352
= 10012 1297
imp 10011 10013
imp 1283 10014
all 10015
+ 632 1198
= 10017 8
+ 838 1361
= 10019 234
imp 10018 10020
imp 1302 10021
all 10022
all 10023
spec 4876 1132 4877
spec 10024 1 10025
spec 10016 9487 10026
spec 10009 101 10027
mp 1283 10028 1337
+ 543 1131
= 10030 9486
+ 567 1150
= 10032 9497
+ 866 1389
= 10034 9659
imp 10033 10035
imp 1283 10036
+ 602 1173
= 10038 8
+ 875 1397
= 10040 1297
imp 10039 10041
imp 1283 10042
all 10043
+ 631 1197
= 10045 8
+ 884 1406
= 10047 234
imp 10046 10048
imp 1302 10049
all 10050
all 10051
spec 4915 1131 4916
spec 10052 1 10053
spec 10044 9486 10054
spec 10037 116 10055
mp 1283 10056 1337
+ 542 1130
= 10058 9485
+ 566 1149
= 10060 9496
+ 912 1434
= 10062 9690
imp 10061 10063
imp 1283 10064
+ 601 1172
= 10066 8
+ 921 1442
= 10068 1297
imp 10067 10069
imp 1283 10070
all 10071
+ 630 1196
= 10073 8
+ 930 1451
= 10075 234
imp 10074 10076
imp 1302 10077
all 10078
all 10079
spec 4954 1130 4955
spec 10080 1 10081
spec 10072 9485 10082
spec 10065 224 10083
mp 1283 10084 1337
+ 541 1129
= 10086 9484
+ 565 1148
= 10088 9495
+ 958 1479
= 10090 9721
imp 10089 10091
imp 1283 10092
+ 600 1171
= 10094 8
+ 967 1487
= 10096 1297
imp 10095 10097
imp 1283 10098
all 10099
+ 629 1195
= 10101 8
+ 976 1496
= 10103 234
imp 10102 10104
imp 1302 10105
all 10106
all 10107
spec 4993 1129 4994
spec 10108 1 10109
spec 10100 9484 10110
spec 10093 223 10111
mp 1283 10112 1337
+ 1004 1524
= 10114 9748
imp 5003 10115
imp 745 10116
+ 1013 1532
= 10118 612
imp 5009 10119
imp 745 10120
all 10121
+ 1022 1541
= 10123 234
imp 5016 10124
imp 764 10125
all 10126
all 10127
spec 5973 1128 5974
spec 10128 54 10129
spec 10122 540 10130
spec 10117 371 10131
mp 745 10132 813
mp 5001 10133 5067
mp 10087 10113 10134
mp 10059 10085 10135
mp 10031 10057 10136
mp 10003 10029 10137
mp 9975 10001 10138
mp 9947 9973 10139
mp 9919 9945 10140
= 9915 5081
imp 1595 10142
imp 5079 10143
+ 54 450
= 10145 11
imp 1601 10146
imp 5085 10147
all 10148
spec 5095 372 5096
spec 10149 4684 10150
spec 10144 1136 10151
mp 5077 10152 5198
mp 1591 10153 4675
subst 9916 9917 9491 10141 10154
spec 214 372 378
subst 9783 9914 9491 10155 10156
mp 9779 9913 10157
subst 9482 9492 9480 9778 10158
refl 9468
law 10160
subst 9481 9468 9480 10159 10161
+ 537 514
+ 509 10163
+ 508 10164
+ 534 10165
+ 216 10166
+ 505 10167
+ 51 10168
+ 10169 7370
+ 10168 7369
= 10171 9479
+ 538 574
+ 510 10173
+ 509 10174
+ 535 10175
+ 534 10176
+ 506 10177
+ 10178 7374
= 10179 9504
+ 51 10178
+ 10181 7377
= 10182 9509
imp 10180 10183
imp 1283 10184
+ 539 5271
+ 511 10186
+ 510 10187
+ 536 10188
+ 535 10189
+ 507 10190
+ 10191 7382
= 10192 8
+ 51 10191
+ 10194 7385
= 10195 1297
imp 10193 10196
imp 1283 10197
all 10198
+ 563 5288
+ 512 10200
+ 511 10201
+ 537 10202
+ 536 10203
+ 508 10204
+ 10205 7391
= 10206 8
+ 51 10205
+ 10208 7394
= 10209 234
imp 10207 10210
imp 1302 10211
all 10212
all 10213
+ 598 5306
+ 554 10215
+ 512 10216
+ 538 10217
+ 537 10218
+ 509 10219
+ 10220 101
= 10221 8
+ 51 10220
+ 10223 659
= 10224 234
imp 10222 10225
imp 1302 10226
all 10227
all 10228
all 10229
spec 1330 10168 1331
spec 10230 7369 10231
spec 10214 1 10232
spec 10199 9479 10233
spec 10185 0 10234
mp 1283 10235 1337
+ 10167 7054
= 10237 9478
+ 10177 7066
= 10239 9503
+ 55 10177
+ 10241 7410
= 10242 9566
imp 10240 10243
imp 553 10244
+ 10190 7081
= 10246 8
+ 55 10190
+ 10248 7417
= 10249 612
imp 10247 10250
imp 553 10251
all 10252
+ 10204 7097
= 10254 8
+ 55 10204
+ 10256 7425
= 10257 234
imp 10255 10258
imp 617 10259
all 10260
all 10261
+ 10219 101
= 10263 8
+ 55 10219
+ 10265 659
= 10266 234
imp 10264 10267
imp 617 10268
all 10269
all 10270
all 10271
spec 675 10167 688
spec 10272 7054 10273
spec 10262 54 10274
spec 10253 9478 10275
spec 10245 8 10276
mp 553 10277 694
+ 10166 7053
= 10279 518
+ 10176 7065
= 10281 578
+ 51 10176
+ 10283 7182
= 10284 9598
imp 10282 10285
imp 1283 10286
+ 10189 7080
= 10288 8
+ 51 10189
+ 10290 7190
= 10291 1297
imp 10289 10292
imp 1283 10293
all 10294
+ 10203 7096
= 10296 8
+ 51 10203
+ 10298 7199
= 10299 234
imp 10297 10300
imp 1302 10301
all 10302
all 10303
+ 10218 101
= 10305 8
+ 51 10218
+ 10307 659
= 10308 234
imp 10306 10309
imp 1302 10310
all 10311
all 10312
all 10313
spec 1330 10166 1331
spec 10314 7053 10315
spec 10304 1 10316
spec 10295 518 10317
spec 10287 20 10318
mp 1283 10319 1337
+ 10165 2857
= 10321 517
+ 10175 2869
= 10323 577
+ 51 10175
+ 10325 7227
= 10326 822
imp 10324 10327
imp 745 10328
+ 10188 2885
= 10330 8
+ 51 10188
+ 10332 7235
= 10333 612
imp 10331 10334
imp 745 10335
all 10336
+ 10202 2902
= 10338 8
+ 51 10202
+ 10340 7244
= 10341 234
imp 10339 10342
imp 764 10343
all 10344
all 10345
+ 10217 101
= 10347 8
+ 51 10217
+ 10349 778
= 10350 234
imp 10348 10351
imp 764 10352
all 10353
all 10354
all 10355
spec 794 10165 807
spec 10356 2857 10357
spec 10346 54 10358
spec 10337 517 10359
spec 10329 101 10360
mp 745 10361 813
+ 10164 2040
= 10363 516
+ 10174 2057
= 10365 576
+ 55 10174
+ 10367 3078
= 10368 868
imp 10366 10369
imp 553 10370
+ 10187 2077
= 10372 8
+ 55 10187
+ 10374 3086
= 10375 612
imp 10373 10376
imp 553 10377
all 10378
+ 10201 2098
= 10380 8
+ 55 10201
+ 10382 3095
= 10383 234
imp 10381 10384
imp 617 10385
all 10386
all 10387
+ 10216 101
= 10389 8
+ 55 10216
+ 10391 659
= 10392 234
imp 10390 10393
imp 617 10394
all 10395
all 10396
all 10397
spec 675 10164 688
spec 10398 2040 10399
spec 10388 54 10400
spec 10379 516 10401
spec 10371 116 10402
mp 553 10403 694
+ 10163 2039
= 10405 515
+ 10173 2056
= 10407 575
+ 55 10173
+ 10409 2328
= 10410 914
imp 10408 10411
imp 553 10412
+ 10186 2076
= 10414 8
+ 55 10186
+ 10416 2336
= 10417 612
imp 10415 10418
imp 553 10419
all 10420
+ 10200 2097
= 10422 8
+ 55 10200
+ 10424 2345
= 10425 234
imp 10423 10426
imp 617 10427
all 10428
all 10429
+ 10215 101
= 10431 8
+ 55 10215
+ 10433 659
= 10434 234
imp 10432 10435
imp 617 10436
all 10437
all 10438
all 10439
spec 675 10163 688
spec 10440 2039 10441
spec 10430 54 10442
spec 10421 515 10443
spec 10413 224 10444
mp 553 10445 694
+ 51 574
+ 10447 2373
= 10448 960
imp 5537 10449
imp 745 10450
+ 51 5271
+ 10452 2381
= 10453 612
imp 5543 10454
imp 745 10455
all 10456
+ 51 5288
+ 10458 2390
= 10459 234
imp 5551 10460
imp 764 10461
all 10462
all 10463
+ 51 5306
+ 10465 778
= 10466 234
imp 5560 10467
imp 764 10468
all 10469
all 10470
all 10471
spec 794 514 807
spec 10472 1624 10473
spec 10464 54 10474
spec 10457 514 10475
spec 10451 223 10476
mp 745 10477 813
mp 5535 10478 5643
mp 10406 10446 10479
mp 10364 10404 10480
mp 10322 10362 10481
mp 10280 10320 10482
mp 10238 10278 10483
mp 10172 10236 10484
= 9469 10169
+ 533 10178
= 9404 10487
+ 10487 0
= 9476 10489
imp 7527 10490
imp 10488 10491
= 9429 8
+ 9429 434
= 10494 11
imp 7531 10495
imp 10493 10496
all 10497
= 9452 8
+ 9452 20
= 10500 11
imp 204 10501
imp 10499 10502
all 10503
all 10504
spec 211 9469 378
spec 10505 360 10506
spec 10498 10169 10507
spec 10492 7370 10508
= 9404 0
+ 54 9412
+ 54 9403
= 10512 0
+ 537 525
+ 509 10514
+ 508 10515
+ 534 10516
+ 216 10517
+ 505 10518
+ 51 10519
+ 4684 10520
+ 4683 10519
= 10522 10168
+ 538 556
+ 510 10524
+ 509 10525
+ 535 10526
+ 534 10527
+ 506 10528
+ 4692 10529
= 10530 10178
+ 51 10529
+ 4697 10532
= 10533 10181
imp 10531 10534
imp 1283 10535
+ 539 591
+ 511 10537
+ 510 10538
+ 536 10539
+ 535 10540
+ 507 10541
+ 4704 10542
= 10543 8
+ 51 10542
+ 4709 10545
= 10546 1297
imp 10544 10547
imp 1283 10548
all 10549
+ 563 620
+ 512 10551
+ 511 10552
+ 537 10553
+ 536 10554
+ 508 10555
+ 4717 10556
= 10557 8
+ 51 10556
+ 4722 10559
= 10560 234
imp 10558 10561
imp 1302 10562
all 10563
all 10564
spec 4747 10519 4748
spec 10565 1 10566
spec 10550 10168 10567
spec 10536 0 10568
mp 1283 10569 1337
+ 4682 10518
= 10571 10167
+ 4691 10528
= 10573 10177
+ 55 10528
+ 4758 10575
= 10576 10241
imp 10574 10577
imp 745 10578
+ 4703 10541
= 10580 8
+ 55 10541
+ 4766 10582
= 10583 612
imp 10581 10584
imp 745 10585
all 10586
+ 4716 10555
= 10588 8
+ 55 10555
+ 4775 10590
= 10591 234
imp 10589 10592
imp 764 10593
all 10594
all 10595
spec 5762 10518 5763
spec 10596 54 10597
spec 10587 10167 10598
spec 10579 8 10599
mp 745 10600 813
+ 545 10517
= 10602 10166
+ 569 10527
= 10604 10176
+ 51 10527
+ 4803 10606
= 10607 10283
imp 10605 10608
imp 1283 10609
+ 604 10540
= 10611 8
+ 51 10540
+ 4811 10613
= 10614 1297
imp 10612 10615
imp 1283 10616
all 10617
+ 633 10554
= 10619 8
+ 51 10554
+ 4820 10621
= 10622 234
imp 10620 10623
imp 1302 10624
all 10625
all 10626
spec 8855 10517 8856
spec 10627 1 10628
spec 10618 10166 10629
spec 10610 20 10630
mp 1283 10631 1337
+ 544 10516
= 10633 10165
+ 568 10526
= 10635 10175
+ 51 10526
+ 820 10637
= 10638 10325
imp 10636 10639
imp 1283 10640
+ 603 10539
= 10642 8
+ 51 10539
+ 829 10644
= 10645 1297
imp 10643 10646
imp 1283 10647
all 10648
+ 632 10553
= 10650 8
+ 51 10553
+ 838 10652
= 10653 234
imp 10651 10654
imp 1302 10655
all 10656
all 10657
spec 4876 10516 4877
spec 10658 1 10659
spec 10649 10165 10660
spec 10641 101 10661
mp 1283 10662 1337
+ 543 10515
= 10664 10164
+ 567 10525
= 10666 10174
+ 55 10525
+ 866 10668
= 10669 10367
imp 10667 10670
imp 745 10671
+ 602 10538
= 10673 8
+ 55 10538
+ 875 10675
= 10676 612
imp 10674 10677
imp 745 10678
all 10679
+ 631 10552
= 10681 8
+ 55 10552
+ 884 10683
= 10684 234
imp 10682 10685
imp 764 10686
all 10687
all 10688
spec 5865 10515 5866
spec 10689 54 10690
spec 10680 10164 10691
spec 10672 116 10692
mp 745 10693 813
+ 542 10514
= 10695 10163
+ 566 10524
= 10697 10173
+ 55 10524
+ 912 10699
= 10700 10409
imp 10698 10701
imp 745 10702
+ 601 10537
= 10704 8
+ 55 10537
+ 921 10706
= 10707 612
imp 10705 10708
imp 745 10709
all 10710
+ 630 10551
= 10712 8
+ 55 10551
+ 930 10714
= 10715 234
imp 10713 10716
imp 764 10717
all 10718
all 10719
spec 5901 10514 5902
spec 10720 54 10721
spec 10711 10163 10722
spec 10703 224 10723
mp 745 10724 813
+ 51 556
+ 958 10726
= 10727 10447
imp 5911 10728
imp 1283 10729
+ 51 591
+ 967 10731
= 10732 1297
imp 5917 10733
imp 1283 10734
all 10735
+ 51 620
+ 976 10737
= 10738 234
imp 5924 10739
imp 1302 10740
all 10741
all 10742
spec 4993 525 4994
spec 10743 1 10744
spec 10736 514 10745
spec 10730 223 10746
mp 1283 10747 1337
mp 5909 10748 6007
mp 10696 10725 10749
mp 10665 10694 10750
mp 10634 10663 10751
mp 10603 10632 10752
mp 10572 10601 10753
mp 10523 10570 10754
= 9412 10520
= 9403 0
= 10512 5081
imp 10757 10758
imp 5079 10759
= 9428 0
+ 54 9428
= 10762 11
imp 10761 10763
imp 5085 10764
all 10765
spec 5095 9412 5096
spec 10766 4684 10767
spec 10760 10520 10768
mp 5077 10769 5198
+ 509 1130
+ 508 10771
+ 534 10772
+ 216 10773
+ 505 10774
+ 51 10775
+ 10776 2052
+ 10775 2051
= 10778 10519
+ 510 1149
+ 509 10780
+ 535 10781
+ 534 10782
+ 506 10783
+ 10784 2067
= 10785 10529
+ 51 10784
+ 10787 2071
= 10788 10532
imp 10786 10789
imp 1283 10790
+ 511 1172
+ 510 10792
+ 536 10793
+ 535 10794
+ 507 10795
+ 10796 2087
= 10797 8
+ 51 10796
+ 10799 2091
= 10800 1297
imp 10798 10801
imp 1283 10802
all 10803
+ 512 1196
+ 511 10805
+ 537 10806
+ 536 10807
+ 508 10808
+ 10809 2108
= 10810 8
+ 51 10809
+ 10812 2112
= 10813 234
imp 10811 10814
imp 1302 10815
all 10816
all 10817
+ 598 6380
+ 554 10819
+ 512 10820
+ 538 10821
+ 537 10822
+ 509 10823
+ 10824 101
= 10825 8
+ 51 10824
+ 10827 659
= 10828 234
imp 10826 10829
imp 1302 10830
all 10831
all 10832
all 10833
spec 1330 10775 1331
spec 10834 2051 10835
spec 10818 1 10836
spec 10804 10519 10837
spec 10791 0 10838
mp 1283 10839 1337
+ 10774 2050
= 10841 10518
+ 10783 2066
= 10843 10528
+ 55 10783
+ 10845 2149
= 10846 10575
imp 10844 10847
imp 553 10848
+ 10795 2086
= 10850 8
+ 55 10795
+ 10852 2157
= 10853 612
imp 10851 10854
imp 553 10855
all 10856
+ 10808 2107
= 10858 8
+ 55 10808
+ 10860 2166
= 10861 234
imp 10859 10862
imp 617 10863
all 10864
all 10865
+ 10823 101
= 10867 8
+ 55 10823
+ 10869 659
= 10870 234
imp 10868 10871
imp 617 10872
all 10873
all 10874
all 10875
spec 675 10774 688
spec 10876 2050 10877
spec 10866 54 10878
spec 10857 10518 10879
spec 10849 8 10880
mp 553 10881 694
+ 10773 2049
= 10883 10517
+ 10782 2065
= 10885 10527
+ 51 10782
+ 10887 2194
= 10888 10606
imp 10886 10889
imp 1283 10890
+ 10794 2085
= 10892 8
+ 51 10794
+ 10894 2202
= 10895 1297
imp 10893 10896
imp 1283 10897
all 10898
+ 10807 2106
= 10900 8
+ 51 10807
+ 10902 2211
= 10903 234
imp 10901 10904
imp 1302 10905
all 10906
all 10907
+ 10822 101
= 10909 8
+ 51 10822
+ 10911 659
= 10912 234
imp 10910 10913
imp 1302 10914
all 10915
all 10916
all 10917
spec 1330 10773 1331
spec 10918 2049 10919
spec 10908 1 10920
spec 10899 10517 10921
spec 10891 20 10922
mp 1283 10923 1337
+ 10772 2048
= 10925 10516
+ 10781 2064
= 10927 10526
+ 51 10781
+ 10929 2239
= 10930 10637
imp 10928 10931
imp 1283 10932
+ 10793 2084
= 10934 8
+ 51 10793
+ 10936 2247
= 10937 1297
imp 10935 10938
imp 1283 10939
all 10940
+ 10806 2105
= 10942 8
+ 51 10806
+ 10944 2256
= 10945 234
imp 10943 10946
imp 1302 10947
all 10948
all 10949
+ 10821 101
= 10951 8
+ 51 10821
+ 10953 659
= 10954 234
imp 10952 10955
imp 1302 10956
all 10957
all 10958
all 10959
spec 1330 10772 1331
spec 10960 2048 10961
spec 10950 1 10962
spec 10941 10516 10963
spec 10933 101 10964
mp 1283 10965 1337
+ 10771 2047
= 10967 10515
+ 10780 2063
= 10969 10525
+ 55 10780
+ 10971 2284
= 10972 10668
imp 10970 10973
imp 553 10974
+ 10792 2083
= 10976 8
+ 55 10792
+ 10978 2292
= 10979 612
imp 10977 10980
imp 553 10981
all 10982
+ 10805 2104
= 10984 8
+ 55 10805
+ 10986 2301
= 10987 234
imp 10985 10988
imp 617 10989
all 10990
all 10991
+ 10820 101
= 10993 8
+ 55 10820
+ 10995 659
= 10996 234
imp 10994 10997
imp 617 10998
all 10999
all 11000
all 11001
spec 675 10771 688
spec 11002 2047 11003
spec 10992 54 11004
spec 10983 10515 11005
spec 10975 116 11006
mp 553 11007 694
+ 1130 2046
= 11009 10514
+ 1149 2062
= 11011 10524
+ 55 1149
+ 11013 2329
= 11014 10699
imp 11012 11015
imp 553 11016
+ 1172 2082
= 11018 8
+ 55 1172
+ 11020 2337
= 11021 612
imp 11019 11022
imp 553 11023
all 11024
+ 1196 2103
= 11026 8
+ 55 1196
+ 11028 2346
= 11029 234
imp 11027 11030
imp 617 11031
all 11032
all 11033
+ 10819 101
= 11035 8
+ 55 10819
+ 11037 659
= 11038 234
imp 11036 11039
imp 617 11040
all 11041
all 11042
all 11043
spec 675 1130 688
spec 11044 2046 11045
spec 11034 54 11046
spec 11025 10514 11047
spec 11017 224 11048
mp 553 11049 694
+ 1479 2374
= 11051 10726
imp 6622 11052
imp 1283 11053
+ 1487 2382
= 11055 1297
imp 6629 11056
imp 1283 11057
all 11058
+ 1496 2391
= 11060 234
imp 6637 11061
imp 1302 11062
all 11063
all 11064
+ 51 6380
+ 11066 659
= 11067 234
imp 6646 11068
imp 1302 11069
all 11070
all 11071
all 11072
spec 1330 1129 1331
spec 11073 1120 11074
spec 11065 1 11075
spec 11059 525 11076
spec 11054 223 11077
mp 1283 11078 1337
mp 6620 11079 6690
mp 11010 11050 11080
mp 10968 11008 11081
mp 10926 10966 11082
mp 10884 10924 11083
mp 10842 10882 11084
mp 10779 10840 11085
= 9411 10776
+ 533 10784
= 9402 11088
+ 11088 0
= 9403 11090
imp 2492 11091
imp 11089 11092
= 9427 8
= 9428 11
imp 2498 11095
imp 11094 11096
all 11097
= 9450 8
+ 9450 20
= 11100 11
imp 204 11101
imp 11099 11102
all 11103
all 11104
spec 211 9411 378
spec 11105 364 11106
spec 11098 10776 11107
spec 11093 2052 11108
= 9402 0
+ 505 7059
+ 51 11111
+ 11112 4186
+ 11111 4185
= 11114 10775
+ 506 7070
+ 11116 4191
= 11117 10784
+ 51 11116
+ 11119 4195
= 11120 10787
imp 11118 11121
imp 1283 11122
+ 507 7085
+ 11124 4201
= 11125 8
+ 51 11124
+ 11127 4205
= 11128 1297
imp 11126 11129
imp 1283 11130
all 11131
+ 508 7101
+ 11133 4212
= 11134 8
+ 51 11133
+ 11136 4216
= 11137 234
imp 11135 11138
imp 1302 11139
all 11140
all 11141
+ 512 3732
+ 538 11143
+ 537 11144
+ 509 11145
+ 11146 101
= 11147 8
+ 51 11146
+ 11149 659
= 11150 234
imp 11148 11151
imp 1302 11152
all 11153
all 11154
all 11155
spec 1330 11111 1331
spec 11156 4185 11157
spec 11142 1 11158
spec 11132 10775 11159
spec 11123 0 11160
mp 1283 11161 1337
+ 7059 1134
= 11163 10774
+ 7070 1153
= 11165 10783
+ 55 7070
+ 11167 4248
= 11168 10845
imp 11166 11169
imp 553 11170
+ 7085 1176
= 11172 8
+ 55 7085
+ 11174 4256
= 11175 612
imp 11173 11176
imp 553 11177
all 11178
+ 7101 1200
= 11180 8
+ 55 7101
+ 11182 4265
= 11183 234
imp 11181 11184
imp 617 11185
all 11186
all 11187
+ 11145 101
= 11189 8
+ 55 11145
+ 11191 659
= 11192 234
imp 11190 11193
imp 617 11194
all 11195
all 11196
all 11197
spec 675 7059 688
spec 11198 1134 11199
spec 11188 54 11200
spec 11179 10774 11201
spec 11171 8 11202
mp 553 11203 694
+ 7058 1133
= 11205 10773
+ 7069 1152
= 11207 10782
+ 7183 1287
= 11209 10887
imp 11208 11210
imp 1283 11211
+ 7084 1175
= 11213 8
+ 7191 1295
= 11215 1297
imp 11214 11216
imp 1283 11217
all 11218
+ 7100 1199
= 11220 8
+ 7200 1306
= 11222 234
imp 11221 11223
imp 1302 11224
all 11225
all 11226
+ 11144 101
= 11228 8
+ 51 11144
+ 11230 659
= 11231 234
imp 11229 11232
imp 1302 11233
all 11234
all 11235
all 11236
spec 1330 7058 1331
spec 11237 1133 11238
spec 11227 1 11239
spec 11219 10773 11240
spec 11212 20 11241
mp 1283 11242 1337
+ 7057 1132
= 11244 10772
+ 7068 1151
= 11246 10781
+ 7228 1344
= 11248 10929
imp 11247 11249
imp 1283 11250
+ 7083 1174
= 11252 8
+ 7236 1352
= 11254 1297
imp 11253 11255
imp 1283 11256
all 11257
+ 7099 1198
= 11259 8
+ 7245 1361
= 11261 234
imp 11260 11262
imp 1302 11263
all 11264
all 11265
+ 11143 101
= 11267 8
+ 51 11143
+ 11269 659
= 11270 234
imp 11268 11271
imp 1302 11272
all 11273
all 11274
all 11275
spec 1330 7057 1331
spec 11276 1132 11277
spec 11266 1 11278
spec 11258 10772 11279
spec 11251 101 11280
mp 1283 11281 1337
+ 1626 1131
= 11283 10771
+ 1642 1150
= 11285 10780
+ 7272 1389
= 11287 10971
imp 11286 11288
imp 553 11289
+ 1662 1173
= 11291 8
+ 7279 1397
= 11293 612
imp 11292 11294
imp 553 11295
all 11296
+ 1683 1197
= 11298 8
+ 7287 1406
= 11300 234
imp 11299 11301
imp 617 11302
all 11303
all 11304
+ 55 3732
+ 11306 659
= 11307 234
imp 3912 11308
imp 617 11309
all 11310
all 11311
all 11312
spec 675 1626 688
spec 11313 1131 11314
spec 11305 54 11315
spec 11297 10771 11316
spec 11290 116 11317
mp 553 11318 694
+ 1904 1434
= 11320 11013
imp 4406 11321
imp 553 11322
+ 1912 1442
= 11324 612
imp 4412 11325
imp 553 11326
all 11327
+ 1921 1451
= 11329 234
imp 4419 11330
imp 617 11331
all 11332
all 11333
spec 3957 1130 3958
spec 11334 54 11335
spec 11328 1130 11336
spec 11323 224 11337
mp 553 11338 694
mp 4404 11339 4488
mp 11284 11319 11340
mp 11245 11282 11341
mp 11206 11243 11342
mp 11164 11204 11343
mp 11115 11162 11344
= 9410 11112
+ 533 11116
= 9401 11347
+ 11347 0
= 9402 11349
imp 3203 11350
imp 11348 11351
= 9426 8
= 9427 11
imp 2492 11354
imp 11353 11355
all 11356
= 9449 8
+ 9449 20
= 11359 11
imp 204 11360
imp 11358 11361
all 11362
all 11363
spec 211 9410 378
spec 11364 371 11365
spec 11357 11112 11366
spec 11352 4186 11367
= 9401 0
+ 4184 7061
+ 4183 7060
= 11371 11111
+ 4190 7071
= 11373 11116
+ 4194 7075
= 11375 11119
imp 11374 11376
imp 1283 11377
+ 4200 7086
= 11379 8
+ 4204 7090
= 11381 1297
imp 11380 11382
imp 1283 11383
all 11384
+ 4211 7102
= 11386 8
+ 4215 7106
= 11388 234
imp 11387 11389
imp 1302 11390
all 11391
all 11392
spec 4236 7060 4237
spec 11393 1 11394
spec 11385 11111 11395
spec 11378 0 11396
mp 1283 11397 1337
+ 2519 7059
= 11399 7059
+ 2528 7070
= 11401 7070
+ 4247 7138
= 11403 11167
imp 11402 11404
imp 553 11405
+ 2541 7085
= 11407 8
+ 4255 7146
= 11409 612
imp 11408 11410
imp 553 11411
all 11412
+ 2555 7101
= 11414 8
+ 4264 7155
= 11416 234
imp 11415 11417
imp 617 11418
all 11419
all 11420
spec 4281 7059 4282
spec 11421 54 11422
spec 11413 7059 11423
spec 11406 8 11424
mp 553 11425 694
+ 2518 7058
= 11427 7058
+ 2527 7069
= 11429 7069
+ 2616 7183
= 11431 7183
imp 11430 11432
imp 1283 11433
+ 2540 7084
= 11435 8
+ 2623 7191
= 11437 1297
imp 11436 11438
imp 1283 11439
all 11440
+ 2554 7100
= 11442 8
+ 2631 7200
= 11444 234
imp 11443 11445
imp 1302 11446
all 11447
all 11448
spec 4320 7058 4321
spec 11449 1 11450
spec 11441 7058 11451
spec 11434 20 11452
mp 1283 11453 1337
+ 2517 7057
= 11455 7057
+ 2526 7068
= 11457 7068
+ 2647 7228
= 11459 7228
imp 11458 11460
imp 1283 11461
+ 2539 7083
= 11463 8
+ 2654 7236
= 11465 1297
imp 11464 11466
imp 1283 11467
all 11468
+ 2553 7099
= 11470 8
+ 2662 7245
= 11472 234
imp 11471 11473
imp 1302 11474
all 11475
all 11476
spec 4359 7057 4360
spec 11477 1 11478
spec 11469 7057 11479
spec 11462 101 11480
mp 1283 11481 1337
+ 2516 1626
= 11483 1626
+ 2525 1642
= 11485 1642
+ 2678 7272
= 11487 7272
imp 11486 11488
imp 745 11489
+ 2538 1662
= 11491 8
+ 2685 7279
= 11493 612
imp 11492 11494
imp 745 11495
all 11496
+ 2552 1683
= 11498 8
+ 2693 7287
= 11500 234
imp 11499 11501
imp 764 11502
all 11503
all 11504
+ 4389 778
= 11506 234
imp 3103 11507
imp 764 11508
all 11509
all 11510
all 11511
spec 794 2516 807
spec 11512 1626 11513
spec 11505 54 11514
spec 11497 1626 11515
spec 11490 116 11516
mp 745 11517 813
+ 2709 1904
= 11519 1904
imp 3930 11520
imp 745 11521
+ 2716 1912
= 11523 612
imp 3936 11524
imp 745 11525
all 11526
+ 2724 1921
= 11528 234
imp 3943 11529
imp 764 11530
all 11531
all 11532
+ 3143 778
= 11534 234
imp 3142 11535
imp 764 11536
all 11537
all 11538
all 11539
spec 794 1625 807
spec 11540 1625 11541
spec 11533 54 11542
spec 11527 1625 11543
spec 11522 224 11544
mp 745 11545 813
mp 3928 11546 3992
mp 11484 11518 11547
mp 11456 11482 11548
mp 11428 11454 11549
mp 11400 11426 11550
mp 11372 11398 11551
= 9401 4499
imp 7346 11553
imp 4498 11554
= 9426 11
imp 7352 11556
imp 203 11557
all 11558
spec 4512 412 4513
spec 11559 4184 11560
spec 11555 7061 11561
mp 4496 11562 4551
mp 7342 11563 7887
subst 11369 11370 11112 11552 11564
mp 11346 11368 11565
mp 4495 11566 4673
subst 11110 11113 10776 11345 11567
mp 11087 11109 11568
mp 2488 11569 3672
subst 10757 10777 10520 11086 11570
mp 10756 10770 11571
subst 10513 10521 10169 10755 11572
spec 214 9412 378
subst 10510 10511 10169 11573 11574
mp 10486 10509 11575
mp 7526 11576 7716
subst 9477 10170 9480 10485 11577
subst 9477 9480 9468 10162 11578
mp 9474 9475 11579
intro 11580
mp 9425 9472 11581
+ 9415 0
= 11583 9402
imp 11584 83
all 11585
imp 11586 83
+ 9432 0
= 11588 9427
imp 11589 83
all 11590
imp 11591 83
+ 9427 8
= 9438 11593
imp 11594 83
all 11595
imp 11596 83
imp 9392 11597
imp 11592 11598
+ 9795 0
= 11600 9450
imp 11601 83
all 11602
imp 11603 83
+ 9797 0
+ 9450 8
= 11605 11606
imp 11607 83
all 11608
imp 11609 83
imp 97 11610
imp 11604 11611
all 11612
+ 8298 646
+ 11614 8301
+ 11615 0
= 11616 101
imp 11617 83
all 11618
imp 11619 83
+ 11615 20
+ 11621 0
= 11622 124
imp 11623 83
all 11624
imp 11625 83
imp 97 11626
imp 11620 11627
all 11628
all 11629
spec 133 9466 378
spec 11630 9411 11631
spec 11613 9467 11632
spec 11599 364 11633
+ 9414 0
= 11635 9401
imp 11636 83
all 11637
imp 11638 83
+ 9431 0
= 11640 9426
imp 11641 83
all 11642
imp 11643 83
+ 9426 8
= 11588 11645
imp 11646 83
all 11647
imp 11648 83
imp 8403 11649
imp 11644 11650
+ 9794 0
= 11652 9449
imp 11653 83
all 11654
imp 11655 83
+ 9856 0
+ 9449 8
= 11657 11658
imp 11659 83
all 11660
imp 11661 83
imp 97 11662
imp 11656 11663
all 11664
+ 11614 0
= 11666 101
imp 11667 83
all 11668
imp 11669 83
+ 11614 20
+ 11671 0
= 11672 124
imp 11673 83
all 11674
imp 11675 83
imp 97 11676
imp 11670 11677
all 11678
all 11679
spec 133 9465 378
spec 11680 9410 11681
spec 11665 492 11682
spec 11651 371 11683
= 11640 124
imp 11685 83
all 11686
imp 11687 83
imp 8462 11688
imp 8516 11689
spec 8536 364 8553
spec 11690 412 11691
mp 8511 11692 8568
mp 8447 11693 8583
mp 11639 11684 11694
mp 8388 11695 8590
mp 11587 11634 11696
mp 9385 11697 378
mp 9421 11582 11698
mp 9409 9413 11699
intro 11700
mp 9386 9400 11701
mp 369 9379 11702
intro 11703
s 398
+ 11705 0
= 11706 364
imp 11707 83
all 11708
imp 11709 83
= 371 1
= 360 360
imp 11711 11712
= 213 364
imp 11714 83
all 11715
imp 11716 83
* 364 0
+ 11718 398
= 11719 398
imp 11720 83
all 11721
imp 11722 83
imp 11723 83
imp 11710 11724
imp 11725 83
imp 11717 11726
imp 11727 83
imp 11713 11728
imp 11729 83
imp 11711 361
= 10 364
imp 11732 83
all 11733
imp 11734 83
+ 11718 8
= 11736 398
imp 11737 83
all 11738
imp 11739 83
imp 11740 83
imp 11735 11741
imp 11742 83
imp 11717 11743
imp 11744 83
imp 11731 11745
imp 11746 83
= 364 1
= 8 398
imp 11748 11749
= 213 362
imp 11751 83
all 11752
imp 11753 83
= 149 362
imp 11755 83
all 11756
imp 11757 83
* 362 0
+ 11759 20
= 11760 434
imp 11761 83
all 11762
imp 11763 83
imp 11764 83
imp 11758 11765
imp 11766 83
imp 11754 11767
imp 11768 83
imp 11750 11769
imp 11770 83
= 0 398
imp 11748 11772
= 10 362
imp 11774 83
all 11775
imp 11776 83
+ 11759 8
= 11778 434
imp 11779 83
all 11780
imp 11781 83
imp 11782 83
imp 11777 11783
imp 11784 83
imp 11754 11785
imp 11786 83
imp 11773 11787
imp 11788 83
imp 11789 93
imp 11771 11790
= 362 1
= 8 434
imp 11792 11793
= 213 439
imp 11795 83
all 11796
imp 11797 83
= 149 439
imp 11799 83
all 11800
imp 11801 83
* 439 0
+ 11803 20
= 11804 468
imp 11805 83
all 11806
imp 11807 83
imp 11808 83
imp 11802 11809
imp 11810 83
imp 11798 11811
imp 11812 83
imp 11794 11813
imp 11814 83
= 0 434
imp 11792 11816
= 10 439
imp 11818 83
all 11819
imp 11820 83
+ 11803 8
= 11822 468
imp 11823 83
all 11824
imp 11825 83
imp 11826 83
imp 11821 11827
imp 11828 83
imp 11798 11829
imp 11830 83
imp 11817 11831
imp 11832 83
imp 11833 93
imp 11815 11834
all 11835
= 8 468
imp 306 11837
= 318 9057
imp 11839 83
all 11840
imp 11841 83
imp 11842 83
imp 316 11843
imp 11844 83
imp 312 11845
imp 11846 83
imp 11838 11847
imp 11848 83
= 0 468
imp 306 11850
= 336 9057
imp 11852 83
all 11853
imp 11854 83
imp 11855 83
imp 335 11856
imp 11857 83
imp 312 11858
imp 11859 83
imp 11851 11860
imp 11861 83
imp 11862 93
imp 11849 11863
all 11864
all 11865
spec 352 360 378
spec 11866 371 11867
spec 11836 0 11868
spec 11791 360 11869
mp 11747 11870 378
mp 11730 11871 378
intro 11872
refl 360
law 11874
intro 11875
mp 11713 378 11876
mp 11710 378 378
* 371 1
+ 11879 360
= 11880 360
spec 11721 1 378
* 364 1
+ 11883 398
= 11884 0
+ 1 360
spec 6 360 378
+ 0 398
= 11884 11888
mul0 371
law 11890
refl 11880
law 11892
subst 11889 11879 1 11891 11893
subst 11885 11886 360 11887 11894
mp 11881 11882 11895
intro 11896
mp 11723 11878 11897
intro 11898
intro 11899
mp 11727 11877 11900
intro 11901
mp 11730 11873 11902
intro 11903
= 4591 398
imp 11905 83
all 11906
imp 11907 83
imp 11908 83
imp 9160 83
imp 11910 11777
spec 201 371 378
spec 11911 360 11912
+ 445 398
s 11914
+ 11915 0
= 11916 11914
imp 11917 83
all 11918
imp 11919 83
+ 418 360
spec 161 11921 378
s 371
+ 11923 421
+ 11924 364
+ 11925 0
= 11926 11914
imp 11927 83
all 11928
imp 11929 83
= 11916 11925
imp 11931 83
all 11932
imp 11933 83
+ 1101 434
s 11935
+ 11936 0
s 364
+ 11938 448
+ 11939 362
= 11937 11940
imp 11941 83
all 11942
imp 11943 83
+ 11940 0
= 11945 8
imp 11946 83
all 11947
imp 11948 83
= 11937 8
imp 11950 83
all 11951
imp 11952 83
imp 11949 11953
imp 11944 11954
+ 8298 468
s 11956
+ 11957 0
= 11958 20
imp 11959 83
all 11960
imp 11961 83
= 11958 8
imp 11963 83
all 11964
imp 11965 83
imp 97 11966
imp 11962 11967
all 11968
s 223
+ 11970 492
+ 11971 371
s 11921
spec 114 11973 378
spec 11969 11972 11974
spec 11955 11921 11975
+ 11973 1
= 11977 11972
spec 11932 1 378
+ 11915 1
= 11980 0
+ 510 9484
+ 509 11982
+ 535 11983
+ 507 11984
+ 216 11985
+ 533 11986
+ 51 11987
= 0 11925
= 11925 0
+ 510 541
+ 509 11991
+ 535 11992
+ 507 11993
+ 216 11994
+ 533 11995
+ 51 11996
+ 11997 4186
+ 11996 4185
= 11999 11987
+ 511 565
+ 510 12001
+ 536 12002
+ 508 12003
+ 534 12004
+ 216 12005
+ 12006 4191
+ 511 9495
+ 510 12008
+ 536 12009
+ 508 12010
+ 534 12011
+ 216 12012
= 12007 12013
+ 51 12006
+ 12015 4195
+ 51 12013
= 12016 12017
imp 12014 12018
imp 1283 12019
+ 512 600
+ 511 12021
+ 537 12022
+ 509 12023
+ 535 12024
+ 534 12025
+ 12026 4201
= 12027 8
+ 51 12026
+ 12029 4205
= 12030 1297
imp 12028 12031
imp 1283 12032
all 12033
+ 554 629
+ 512 12035
+ 538 12036
+ 510 12037
+ 536 12038
+ 535 12039
+ 12040 4212
= 12041 8
+ 51 12040
+ 12043 4216
= 12044 234
imp 12042 12045
imp 1302 12046
all 12047
all 12048
+ 589 4731
+ 554 12050
+ 539 12051
+ 511 12052
+ 537 12053
+ 536 12054
+ 12055 101
= 12056 8
+ 51 12055
+ 12058 659
= 12059 234
imp 12057 12060
imp 1302 12061
all 12062
all 12063
all 12064
spec 1330 11996 1331
spec 12065 4185 12066
spec 12049 1 12067
spec 12034 11987 12068
spec 12020 0 12069
mp 1283 12070 1337
+ 11995 1134
= 12072 11986
+ 12005 1153
= 12074 12012
+ 51 12005
+ 12076 4248
+ 51 12012
= 12077 12078
imp 12075 12079
imp 1283 12080
+ 12025 1176
= 12082 8
+ 51 12025
+ 12084 4256
= 12085 1297
imp 12083 12086
imp 1283 12087
all 12088
+ 12039 1200
= 12090 8
+ 51 12039
+ 12092 4265
= 12093 234
imp 12091 12094
imp 1302 12095
all 12096
all 12097
+ 12054 101
= 12099 8
+ 51 12054
+ 12101 659
= 12102 234
imp 12100 12103
imp 1302 12104
all 12105
all 12106
all 12107
spec 1330 11995 1331
spec 12108 1134 12109
spec 12098 1 12110
spec 12089 11986 12111
spec 12081 8 12112
mp 1283 12113 1337
+ 11994 1133
= 12115 11985
+ 12004 1152
= 12117 12011
+ 51 12004
+ 12119 1287
+ 51 12011
= 12120 12121
imp 12118 12122
imp 1283 12123
+ 12024 1175
= 12125 8
+ 51 12024
+ 12127 1295
= 12128 1297
imp 12126 12129
imp 1283 12130
all 12131
+ 12038 1199
= 12133 8
+ 51 12038
+ 12135 1306
= 12136 234
imp 12134 12137
imp 1302 12138
all 12139
all 12140
+ 12053 101
= 12142 8
+ 51 12053
+ 12144 659
= 12145 234
imp 12143 12146
imp 1302 12147
all 12148
all 12149
all 12150
spec 1330 11994 1331
spec 12151 1133 12152
spec 12141 1 12153
spec 12132 11985 12154
spec 12124 20 12155
mp 1283 12156 1337
+ 11993 1132
= 12158 11984
+ 12003 1151
= 12160 12010
+ 55 12003
+ 12162 1344
+ 55 12010
= 12163 12164
imp 12161 12165
imp 553 12166
+ 12023 1174
= 12168 8
+ 55 12023
+ 12170 1352
= 12171 612
imp 12169 12172
imp 553 12173
all 12174
+ 12037 1198
= 12176 8
+ 55 12037
+ 12178 1361
= 12179 234
imp 12177 12180
imp 617 12181
all 12182
all 12183
+ 12052 101
= 12185 8
+ 55 12052
+ 12187 659
= 12188 234
imp 12186 12189
imp 617 12190
all 12191
all 12192
all 12193
spec 675 11993 688
spec 12194 1132 12195
spec 12184 54 12196
spec 12175 11984 12197
spec 12167 101 12198
mp 553 12199 694
+ 11992 1131
= 12201 11983
+ 12002 1150
= 12203 12009
+ 51 12002
+ 12205 1389
+ 51 12009
= 12206 12207
imp 12204 12208
imp 1283 12209
+ 12022 1173
= 12211 8
+ 51 12022
+ 12213 1397
= 12214 1297
imp 12212 12215
imp 1283 12216
all 12217
+ 12036 1197
= 12219 8
+ 51 12036
+ 12221 1406
= 12222 234
imp 12220 12223
imp 1302 12224
all 12225
all 12226
+ 12051 101
= 12228 8
+ 51 12051
+ 12230 659
= 12231 234
imp 12229 12232
imp 1302 12233
all 12234
all 12235
all 12236
spec 1330 11992 1331
spec 12237 1131 12238
spec 12227 1 12239
spec 12218 11983 12240
spec 12210 116 12241
mp 1283 12242 1337
+ 11991 1130
= 12244 11982
+ 12001 1149
= 12246 12008
+ 55 12001
+ 12248 1434
+ 55 12008
= 12249 12250
imp 12247 12251
imp 553 12252
+ 12021 1172
= 12254 8
+ 55 12021
+ 12256 1442
= 12257 612
imp 12255 12258
imp 553 12259
all 12260
+ 12035 1196
= 12262 8
+ 55 12035
+ 12264 1451
= 12265 234
imp 12263 12266
imp 617 12267
all 12268
all 12269
+ 12050 101
= 12271 8
+ 55 12050
+ 12273 659
= 12274 234
imp 12272 12275
imp 617 12276
all 12277
all 12278
all 12279
spec 675 11991 688
spec 12280 1130 12281
spec 12270 54 12282
spec 12261 11982 12283
spec 12253 224 12284
mp 553 12285 694
+ 55 565
+ 12287 1479
+ 55 9495
= 12288 12289
imp 10089 12290
imp 553 12291
+ 55 600
+ 12293 1487
= 12294 612
imp 10095 12295
imp 553 12296
all 12297
+ 55 629
+ 12299 1496
= 12300 234
imp 10102 12301
imp 617 12302
all 12303
all 12304
+ 55 4731
+ 12306 659
= 12307 234
imp 4985 12308
imp 617 12309
all 12310
all 12311
all 12312
spec 675 541 688
spec 12313 1129 12314
spec 12305 54 12315
spec 12298 9484 12316
spec 12292 223 12317
mp 553 12318 694
mp 10087 12319 10134
mp 12245 12286 12320
mp 12202 12243 12321
mp 12159 12200 12322
mp 12116 12157 12323
mp 12073 12114 12324
mp 12000 12071 12325
= 11971 11997
+ 533 12006
= 11924 12328
+ 12328 0
= 11925 12330
imp 3203 12331
imp 12329 12332
= 11939 8
= 11940 11
imp 2492 12335
imp 12334 12336
all 12337
s 362
+ 12339 1104
= 12340 8
+ 12340 20
= 12342 11
imp 204 12343
imp 12341 12344
all 12345
all 12346
spec 211 11971 378
spec 12347 371 12348
spec 12338 11997 12349
spec 12333 4186 12350
= 11924 0
+ 536 11991
+ 535 12353
+ 534 12354
+ 216 12355
+ 533 12356
+ 51 12357
+ 12358 1631
+ 12357 1630
= 12360 11996
+ 537 12001
+ 536 12362
+ 535 12363
+ 534 12364
+ 216 12365
+ 12366 1646
= 12367 12006
+ 51 12366
+ 12369 1650
= 12370 12015
imp 12368 12371
imp 1283 12372
+ 538 12021
+ 537 12374
+ 536 12375
+ 535 12376
+ 534 12377
+ 12378 1666
= 12379 8
+ 51 12378
+ 12381 1670
= 12382 1297
imp 12380 12383
imp 1283 12384
all 12385
+ 539 12035
+ 538 12387
+ 537 12388
+ 536 12389
+ 535 12390
+ 12391 1687
= 12392 8
+ 51 12391
+ 12394 1691
= 12395 234
imp 12393 12396
imp 1302 12397
all 12398
all 12399
+ 563 12050
+ 539 12401
+ 538 12402
+ 537 12403
+ 536 12404
+ 12405 101
= 12406 8
+ 51 12405
+ 12408 659
= 12409 234
imp 12407 12410
imp 1302 12411
all 12412
all 12413
all 12414
spec 1330 12357 1331
spec 12415 1630 12416
spec 12400 1 12417
spec 12386 11996 12418
spec 12373 0 12419
mp 1283 12420 1337
+ 12356 1629
= 12422 11995
+ 12365 1645
= 12424 12005
+ 51 12365
+ 12426 1724
= 12427 12076
imp 12425 12428
imp 1283 12429
+ 12377 1665
= 12431 8
+ 51 12377
+ 12433 1732
= 12434 1297
imp 12432 12435
imp 1283 12436
all 12437
+ 12390 1686
= 12439 8
+ 51 12390
+ 12441 1741
= 12442 234
imp 12440 12443
imp 1302 12444
all 12445
all 12446
+ 12404 101
= 12448 8
+ 51 12404
+ 12450 659
= 12451 234
imp 12449 12452
imp 1302 12453
all 12454
all 12455
all 12456
spec 1330 12356 1331
spec 12457 1629 12458
spec 12447 1 12459
spec 12438 11995 12460
spec 12430 8 12461
mp 1283 12462 1337
+ 12355 1628
= 12464 11994
+ 12364 1644
= 12466 12004
+ 51 12364
+ 12468 1769
= 12469 12119
imp 12467 12470
imp 1283 12471
+ 12376 1664
= 12473 8
+ 51 12376
+ 12475 1777
= 12476 1297
imp 12474 12477
imp 1283 12478
all 12479
+ 12389 1685
= 12481 8
+ 51 12389
+ 12483 1786
= 12484 234
imp 12482 12485
imp 1302 12486
all 12487
all 12488
+ 12403 101
= 12490 8
+ 51 12403
+ 12492 659
= 12493 234
imp 12491 12494
imp 1302 12495
all 12496
all 12497
all 12498
spec 1330 12355 1331
spec 12499 1628 12500
spec 12489 1 12501
spec 12480 11994 12502
spec 12472 20 12503
mp 1283 12504 1337
+ 12354 1627
= 12506 11993
+ 12363 1643
= 12508 12003
+ 51 12363
+ 12510 1814
= 12511 12162
imp 12509 12512
imp 745 12513
+ 12375 1663
= 12515 8
+ 51 12375
+ 12517 1822
= 12518 612
imp 12516 12519
imp 745 12520
all 12521
+ 12388 1684
= 12523 8
+ 51 12388
+ 12525 1831
= 12526 234
imp 12524 12527
imp 764 12528
all 12529
all 12530
+ 12402 101
= 12532 8
+ 51 12402
+ 12534 778
= 12535 234
imp 12533 12536
imp 764 12537
all 12538
all 12539
all 12540
spec 794 12354 807
spec 12541 1627 12542
spec 12531 54 12543
spec 12522 11993 12544
spec 12514 101 12545
mp 745 12546 813
+ 12353 1626
= 12548 11992
+ 12362 1642
= 12550 12002
+ 51 12362
+ 12552 1859
= 12553 12205
imp 12551 12554
imp 1283 12555
+ 12374 1662
= 12557 8
+ 51 12374
+ 12559 1867
= 12560 1297
imp 12558 12561
imp 1283 12562
all 12563
+ 12387 1683
= 12565 8
+ 51 12387
+ 12567 1876
= 12568 234
imp 12566 12569
imp 1302 12570
all 12571
all 12572
+ 12401 101
= 12574 8
+ 51 12401
+ 12576 659
= 12577 234
imp 12575 12578
imp 1302 12579
all 12580
all 12581
all 12582
spec 1330 12353 1331
spec 12583 1626 12584
spec 12573 1 12585
spec 12564 11992 12586
spec 12556 116 12587
mp 1283 12588 1337
+ 11991 1625
= 12590 11991
+ 12001 1641
= 12592 12001
+ 51 12001
+ 12594 1904
= 12595 12248
imp 12593 12596
imp 745 12597
+ 12021 1661
= 12599 8
+ 51 12021
+ 12601 1912
= 12602 612
imp 12600 12603
imp 745 12604
all 12605
+ 12035 1682
= 12607 8
+ 51 12035
+ 12609 1921
= 12610 234
imp 12608 12611
imp 764 12612
all 12613
all 12614
+ 51 12050
+ 12616 778
= 12617 234
imp 12272 12618
imp 764 12619
all 12620
all 12621
all 12622
spec 794 11991 807
spec 12623 1625 12624
spec 12615 54 12625
spec 12606 11991 12626
spec 12598 224 12627
mp 745 12628 813
+ 12287 1946
= 12630 12287
imp 4964 12631
imp 553 12632
+ 12293 1953
= 12634 612
imp 4970 12635
imp 553 12636
all 12637
+ 12299 1961
= 12639 234
imp 4977 12640
imp 617 12641
all 12642
all 12643
spec 12313 1624 12314
spec 12644 54 12645
spec 12638 541 12646
spec 12633 223 12647
mp 553 12648 694
mp 4962 12649 5068
mp 12591 12629 12650
mp 12549 12589 12651
mp 12507 12547 12652
mp 12465 12505 12653
mp 12423 12463 12654
mp 12361 12421 12655
= 11970 12358
+ 533 12366
= 11923 12658
+ 12658 0
= 11924 12660
imp 2016 12661
imp 12659 12662
= 11938 8
= 11939 11
imp 2022 12665
imp 12664 12666
all 12667
= 12339 8
+ 12339 20
= 12670 11
imp 204 12671
imp 12669 12672
all 12673
all 12674
spec 211 11970 378
spec 12675 492 12676
spec 12668 12358 12677
spec 12663 1631 12678
= 11923 0
+ 54 223
+ 54 371
= 12682 0
+ 4684 2861
+ 4683 2860
= 12685 12357
+ 4692 2872
= 12687 12366
+ 4697 2876
= 12689 12369
imp 12688 12690
imp 1283 12691
+ 4704 2888
= 12693 8
+ 4709 2892
= 12695 1297
imp 12694 12696
imp 1283 12697
all 12698
+ 4717 2905
= 12700 8
+ 4722 2909
= 12702 234
imp 12701 12703
imp 1302 12704
all 12705
all 12706
spec 4747 2860 4748
spec 12707 1 12708
spec 12699 12357 12709
spec 12692 0 12710
mp 1283 12711 1337
+ 4682 2859
= 12713 12356
+ 4691 2871
= 12715 12365
+ 4758 2943
= 12717 12426
imp 12716 12718
imp 1283 12719
+ 4703 2887
= 12721 8
+ 4766 2951
= 12723 1297
imp 12722 12724
imp 1283 12725
all 12726
+ 4716 2904
= 12728 8
+ 4775 2960
= 12730 234
imp 12729 12731
imp 1302 12732
all 12733
all 12734
spec 4792 2859 4793
spec 12735 1 12736
spec 12727 12356 12737
spec 12720 8 12738
mp 1283 12739 1337
+ 545 2858
= 12741 12355
+ 569 2870
= 12743 12364
+ 4803 2988
= 12745 12468
imp 12744 12746
imp 1283 12747
+ 604 2886
= 12749 8
+ 4811 2996
= 12751 1297
imp 12750 12752
imp 1283 12753
all 12754
+ 633 2903
= 12756 8
+ 4820 3005
= 12758 234
imp 12757 12759
imp 1302 12760
all 12761
all 12762
spec 8855 2858 8856
spec 12763 1 12764
spec 12755 12355 12765
spec 12748 20 12766
mp 1283 12767 1337
+ 544 2857
= 12769 12354
+ 568 2869
= 12771 12363
+ 820 3033
= 12773 12510
imp 12772 12774
imp 1283 12775
+ 603 2885
= 12777 8
+ 829 3041
= 12779 1297
imp 12778 12780
imp 1283 12781
all 12782
+ 632 2902
= 12784 8
+ 838 3050
= 12786 234
imp 12785 12787
imp 1302 12788
all 12789
all 12790
spec 4876 2857 4877
spec 12791 1 12792
spec 12783 12354 12793
spec 12776 101 12794
mp 1283 12795 1337
+ 543 2040
= 12797 12353
+ 567 2057
= 12799 12362
+ 866 3078
= 12801 12552
imp 12800 12802
imp 1283 12803
+ 602 2077
= 12805 8
+ 875 3086
= 12807 1297
imp 12806 12808
imp 1283 12809
all 12810
+ 631 2098
= 12812 8
+ 884 3095
= 12814 234
imp 12813 12815
imp 1302 12816
all 12817
all 12818
spec 4915 2040 4916
spec 12819 1 12820
spec 12811 12353 12821
spec 12804 116 12822
mp 1283 12823 1337
+ 542 2039
= 12825 11991
+ 566 2056
= 12827 12001
+ 912 2328
= 12829 12594
imp 12828 12830
imp 1283 12831
+ 601 2076
= 12833 8
+ 921 2336
= 12835 1297
imp 12834 12836
imp 1283 12837
all 12838
+ 630 2097
= 12840 8
+ 930 2345
= 12842 234
imp 12841 12843
imp 1302 12844
all 12845
all 12846
spec 4954 2039 4955
spec 12847 1 12848
spec 12839 11991 12849
spec 12832 224 12850
mp 1283 12851 1337
+ 958 2373
= 12853 12287
imp 4964 12854
imp 745 12855
+ 967 2381
= 12857 612
imp 4970 12858
imp 745 12859
all 12860
+ 976 2390
= 12862 234
imp 4977 12863
imp 764 12864
all 12865
all 12866
spec 5937 1624 5938
spec 12867 54 12868
spec 12861 541 12869
spec 12856 223 12870
mp 745 12871 813
mp 4962 12872 5068
mp 12826 12852 12873
mp 12798 12824 12874
mp 12770 12796 12875
mp 12742 12768 12876
mp 12714 12740 12877
mp 12686 12712 12878
= 12682 5081
imp 3197 12880
imp 5079 12881
+ 54 364
= 12883 11
imp 3203 12884
imp 5085 12885
all 12886
spec 5095 223 5096
spec 12887 4684 12888
spec 12882 2861 12889
mp 5077 12890 5198
mp 3193 12891 3464
subst 12683 12684 12358 12879 12892
spec 214 223 378
subst 12680 12681 12358 12893 12894
mp 12657 12679 12895
mp 2012 12896 4179
subst 12352 12359 11997 12656 12897
mp 12327 12351 12898
mp 4495 12899 4673
subst 11990 11998 11988 12326 12900
refl 11972
law 12902
subst 11989 11972 11988 12901 12903
+ 11988 5259
+ 11987 2520
= 12906 11987
+ 12013 2529
= 12908 12013
+ 12017 5265
= 12910 12017
imp 12909 12911
imp 1283 12912
+ 512 9513
+ 511 12914
+ 537 12915
+ 509 12916
+ 535 12917
+ 534 12918
+ 12919 2542
= 12920 8
+ 51 12919
+ 12922 5281
= 12923 1297
imp 12921 12924
imp 1283 12925
all 12926
+ 554 9529
+ 512 12928
+ 538 12929
+ 510 12930
+ 536 12931
+ 535 12932
+ 12933 2556
= 12934 8
+ 51 12933
+ 12936 5298
= 12937 234
imp 12935 12938
imp 1302 12939
all 12940
all 12941
+ 618 4730
+ 589 12943
+ 554 12944
+ 539 12945
+ 511 12946
+ 537 12947
+ 536 12948
+ 12949 101
= 12950 8
+ 51 12949
+ 12952 659
= 12953 234
imp 12951 12954
imp 1302 12955
all 12956
all 12957
all 12958
spec 1330 11987 1331
spec 12959 2520 12960
spec 12942 1 12961
spec 12927 11987 12962
spec 12913 0 12963
mp 1283 12964 1337
+ 11986 2519
= 12966 11986
+ 12012 2528
= 12968 12012
+ 12078 2585
= 12970 12078
imp 12969 12971
imp 1283 12972
+ 12918 2541
= 12974 8
+ 51 12918
+ 12976 2592
= 12977 1297
imp 12975 12978
imp 1283 12979
all 12980
+ 12932 2555
= 12982 8
+ 51 12932
+ 12984 2600
= 12985 234
imp 12983 12986
imp 1302 12987
all 12988
all 12989
+ 12948 101
= 12991 8
+ 51 12948
+ 12993 659
= 12994 234
imp 12992 12995
imp 1302 12996
all 12997
all 12998
all 12999
spec 1330 11986 1331
spec 13000 2519 13001
spec 12990 1 13002
spec 12981 11986 13003
spec 12973 8 13004
mp 1283 13005 1337
+ 11985 2518
= 13007 11985
+ 12011 2527
= 13009 12011
+ 12121 2616
= 13011 12121
imp 13010 13012
imp 1283 13013
+ 12917 2540
= 13015 8
+ 51 12917
+ 13017 2623
= 13018 1297
imp 13016 13019
imp 1283 13020
all 13021
+ 12931 2554
= 13023 8
+ 51 12931
+ 13025 2631
= 13026 234
imp 13024 13027
imp 1302 13028
all 13029
all 13030
+ 12947 101
= 13032 8
+ 51 12947
+ 13034 659
= 13035 234
imp 13033 13036
imp 1302 13037
all 13038
all 13039
all 13040
spec 1330 11985 1331
spec 13041 2518 13042
spec 13031 1 13043
spec 13022 11985 13044
spec 13014 20 13045
mp 1283 13046 1337
+ 11984 2517
= 13048 11984
+ 12010 2526
= 13050 12010
+ 12164 2647
= 13052 12164
imp 13051 13053
imp 553 13054
+ 12916 2539
= 13056 8
+ 55 12916
+ 13058 2654
= 13059 612
imp 13057 13060
imp 553 13061
all 13062
+ 12930 2553
= 13064 8
+ 55 12930
+ 13066 2662
= 13067 234
imp 13065 13068
imp 617 13069
all 13070
all 13071
+ 12946 101
= 13073 8
+ 55 12946
+ 13075 659
= 13076 234
imp 13074 13077
imp 617 13078
all 13079
all 13080
all 13081
spec 675 11984 688
spec 13082 2517 13083
spec 13072 54 13084
spec 13063 11984 13085
spec 13055 101 13086
mp 553 13087 694
+ 11983 2516
= 13089 11983
+ 12009 2525
= 13091 12009
+ 12207 2678
= 13093 12207
imp 13092 13094
imp 1283 13095
+ 12915 2538
= 13097 8
+ 51 12915
+ 13099 2685
= 13100 1297
imp 13098 13101
imp 1283 13102
all 13103
+ 12929 2552
= 13105 8
+ 51 12929
+ 13107 2693
= 13108 234
imp 13106 13109
imp 1302 13110
all 13111
all 13112
+ 12945 101
= 13114 8
+ 51 12945
+ 13116 659
= 13117 234
imp 13115 13118
imp 1302 13119
all 13120
all 13121
all 13122
spec 1330 11983 1331
spec 13123 2516 13124
spec 13113 1 13125
spec 13104 11983 13126
spec 13096 116 13127
mp 1283 13128 1337
+ 11982 1625
= 13130 11982
+ 12008 1641
= 13132 12008
+ 12250 2709
= 13134 12250
imp 13133 13135
imp 553 13136
+ 12914 1661
= 13138 8
+ 55 12914
+ 13140 2716
= 13141 612
imp 13139 13142
imp 553 13143
all 13144
+ 12928 1682
= 13146 8
+ 55 12928
+ 13148 2724
= 13149 234
imp 13147 13150
imp 617 13151
all 13152
all 13153
+ 12944 101
= 13155 8
+ 55 12944
+ 13157 659
= 13158 234
imp 13156 13159
imp 617 13160
all 13161
all 13162
all 13163
spec 675 11982 688
spec 13164 1625 13165
spec 13154 54 13166
spec 13145 11982 13167
spec 13137 224 13168
mp 553 13169 694
+ 9484 1624
= 13171 9484
+ 9495 1640
= 13173 9495
+ 12289 1946
= 13175 12289
imp 13174 13176
imp 553 13177
+ 9513 1660
= 13179 8
+ 55 9513
+ 13181 1953
= 13182 612
imp 13180 13183
imp 553 13184
all 13185
+ 9529 1681
= 13187 8
+ 55 9529
+ 13189 1961
= 13190 234
imp 13188 13191
imp 617 13192
all 13193
all 13194
+ 12943 101
= 13196 8
+ 55 12943
+ 13198 659
= 13199 234
imp 13197 13200
imp 617 13201
all 13202
all 13203
all 13204
spec 675 9484 688
spec 13205 1624 13206
spec 13195 54 13207
spec 13186 9484 13208
spec 13178 223 13209
mp 553 13210 694
+ 9748 1973
= 13212 9748
imp 5003 13213
imp 553 13214
+ 9753 1978
= 13216 612
imp 5009 13217
imp 553 13218
all 13219
+ 9759 1984
= 13221 234
imp 5016 13222
imp 617 13223
all 13224
all 13225
+ 55 4730
+ 13227 659
= 13228 234
imp 5024 13229
imp 617 13230
all 13231
all 13232
all 13233
spec 675 540 688
spec 13234 1128 13235
spec 13226 54 13236
spec 13220 540 13237
spec 13215 371 13238
mp 553 13239 694
mp 5001 13240 5067
mp 13172 13211 13241
mp 13131 13170 13242
mp 13090 13129 13243
mp 13049 13088 13244
mp 13008 13047 13245
mp 12967 13006 13246
mp 12907 12965 13247
= 11973 11988
+ 533 12013
= 11915 13250
+ 13250 0
= 11980 13252
imp 5655 13253
imp 13251 13254
= 11936 8
+ 11936 1
= 13257 11
imp 5655 13258
imp 13256 13259
all 13260
= 11957 8
+ 11957 20
= 13263 11
imp 204 13264
imp 13262 13265
all 13266
all 13267
spec 211 11973 378
spec 13268 1 13269
spec 13261 11988 13270
spec 13255 5259 13271
= 11915 0
+ 54 11921
+ 54 11914
= 13275 0
+ 535 6317
+ 507 13277
+ 216 13278
+ 533 13279
+ 51 13280
+ 4684 13281
+ 4683 13280
= 13283 11987
+ 536 6330
+ 508 13285
+ 534 13286
+ 216 13287
+ 4692 13288
= 13289 12013
+ 51 13288
+ 4697 13291
= 13292 12017
imp 13290 13293
imp 1283 13294
+ 537 6346
+ 509 13296
+ 535 13297
+ 534 13298
+ 4704 13299
= 13300 8
+ 51 13299
+ 4709 13302
= 13303 1297
imp 13301 13304
imp 1283 13305
all 13306
+ 538 6363
+ 510 13308
+ 536 13309
+ 535 13310
+ 4717 13311
= 13312 8
+ 51 13311
+ 4722 13314
= 13315 234
imp 13313 13316
imp 1302 13317
all 13318
all 13319
spec 4747 13280 4748
spec 13320 1 13321
spec 13307 11987 13322
spec 13295 0 13323
mp 1283 13324 1337
+ 4682 13279
= 13326 11986
+ 4691 13287
= 13328 12012
+ 51 13287
+ 4758 13330
= 13331 12078
imp 13329 13332
imp 1283 13333
+ 4703 13298
= 13335 8
+ 51 13298
+ 4766 13337
= 13338 1297
imp 13336 13339
imp 1283 13340
all 13341
+ 4716 13310
= 13343 8
+ 51 13310
+ 4775 13345
= 13346 234
imp 13344 13347
imp 1302 13348
all 13349
all 13350
spec 4792 13279 4793
spec 13351 1 13352
spec 13342 11986 13353
spec 13334 8 13354
mp 1283 13355 1337
+ 545 13278
= 13357 11985
+ 569 13286
= 13359 12011
+ 51 13286
+ 4803 13361
= 13362 12121
imp 13360 13363
imp 1283 13364
+ 604 13297
= 13366 8
+ 51 13297
+ 4811 13368
= 13369 1297
imp 13367 13370
imp 1283 13371
all 13372
+ 633 13309
= 13374 8
+ 51 13309
+ 4820 13376
= 13377 234
imp 13375 13378
imp 1302 13379
all 13380
all 13381
spec 8855 13278 8856
spec 13382 1 13383
spec 13373 11985 13384
spec 13365 20 13385
mp 1283 13386 1337
+ 544 13277
= 13388 11984
+ 568 13285
= 13390 12010
+ 55 13285
+ 820 13392
= 13393 12164
imp 13391 13394
imp 745 13395
+ 603 13296
= 13397 8
+ 55 13296
+ 829 13399
= 13400 612
imp 13398 13401
imp 745 13402
all 13403
+ 632 13308
= 13405 8
+ 55 13308
+ 838 13407
= 13408 234
imp 13406 13409
imp 764 13410
all 13411
all 13412
spec 5829 13277 5830
spec 13413 54 13414
spec 13404 11984 13415
spec 13396 101 13416
mp 745 13417 813
+ 543 6317
= 13419 11983
+ 567 6330
= 13421 12009
+ 51 6330
+ 866 13423
= 13424 12207
imp 13422 13425
imp 1283 13426
+ 602 6346
= 13428 8
+ 51 6346
+ 875 13430
= 13431 1297
imp 13429 13432
imp 1283 13433
all 13434
+ 631 6363
= 13436 8
+ 51 6363
+ 884 13438
= 13439 234
imp 13437 13440
imp 1302 13441
all 13442
all 13443
spec 4915 6317 4916
spec 13444 1 13445
spec 13435 11983 13446
spec 13427 116 13447
mp 1283 13448 1337
+ 542 6316
= 13450 11982
+ 566 6329
= 13452 12008
+ 912 6581
= 13454 12250
imp 13453 13455
imp 745 13456
+ 601 6345
= 13458 8
+ 921 6588
= 13460 612
imp 13459 13461
imp 745 13462
all 13463
+ 630 6362
= 13465 8
+ 930 6596
= 13467 234
imp 13466 13468
imp 764 13469
all 13470
all 13471
spec 5901 6316 5902
spec 13472 54 13473
spec 13464 11982 13474
spec 13457 224 13475
mp 745 13476 813
+ 958 6623
= 13478 12289
imp 10089 13479
imp 745 13480
+ 967 6630
= 13482 612
imp 10095 13483
imp 745 13484
all 13485
+ 976 6638
= 13487 234
imp 10102 13488
imp 764 13489
all 13490
all 13491
spec 5937 1129 5938
spec 13492 54 13493
spec 13486 9484 13494
spec 13481 223 13495
mp 745 13496 813
mp 10087 13497 10134
mp 13451 13477 13498
mp 13420 13449 13499
mp 13389 13418 13500
mp 13358 13387 13501
mp 13327 13356 13502
mp 13284 13325 13503
= 11921 13281
= 11914 0
= 13275 5081
imp 13506 13507
imp 5079 13508
= 11935 0
+ 54 11935
= 13511 11
imp 13510 13512
imp 5085 13513
all 13514
spec 5095 11921 5096
spec 13515 4684 13516
spec 13509 13281 13517
mp 5077 13518 5198
+ 535 10771
+ 534 13520
+ 216 13521
+ 533 13522
+ 51 13523
+ 13524 7370
+ 13523 7369
= 13526 13280
+ 536 10780
+ 535 13528
+ 534 13529
+ 216 13530
+ 13531 7374
= 13532 13288
+ 51 13531
+ 13534 7377
= 13535 13291
imp 13533 13536
imp 1283 13537
+ 537 10792
+ 536 13539
+ 535 13540
+ 534 13541
+ 13542 7382
= 13543 8
+ 51 13542
+ 13545 7385
= 13546 1297
imp 13544 13547
imp 1283 13548
all 13549
+ 538 10805
+ 537 13551
+ 536 13552
+ 535 13553
+ 13554 7391
= 13555 8
+ 51 13554
+ 13557 7394
= 13558 234
imp 13556 13559
imp 1302 13560
all 13561
all 13562
+ 539 10820
+ 538 13564
+ 537 13565
+ 536 13566
+ 13567 101
= 13568 8
+ 51 13567
+ 13570 659
= 13571 234
imp 13569 13572
imp 1302 13573
all 13574
all 13575
all 13576
spec 1330 13523 1331
spec 13577 7369 13578
spec 13563 1 13579
spec 13550 13280 13580
spec 13538 0 13581
mp 1283 13582 1337
+ 13522 7054
= 13584 13279
+ 13530 7066
= 13586 13287
+ 51 13530
+ 13588 7410
= 13589 13330
imp 13587 13590
imp 1283 13591
+ 13541 7081
= 13593 8
+ 51 13541
+ 13595 7417
= 13596 1297
imp 13594 13597
imp 1283 13598
all 13599
+ 13553 7097
= 13601 8
+ 51 13553
+ 13603 7425
= 13604 234
imp 13602 13605
imp 1302 13606
all 13607
all 13608
+ 13566 101
= 13610 8
+ 51 13566
+ 13612 659
= 13613 234
imp 13611 13614
imp 1302 13615
all 13616
all 13617
all 13618
spec 1330 13522 1331
spec 13619 7054 13620
spec 13609 1 13621
spec 13600 13279 13622
spec 13592 8 13623
mp 1283 13624 1337
+ 13521 7053
= 13626 13278
+ 13529 7065
= 13628 13286
+ 51 13529
+ 13630 7182
= 13631 13361
imp 13629 13632
imp 1283 13633
+ 13540 7080
= 13635 8
+ 51 13540
+ 13637 7190
= 13638 1297
imp 13636 13639
imp 1283 13640
all 13641
+ 13552 7096
= 13643 8
+ 51 13552
+ 13645 7199
= 13646 234
imp 13644 13647
imp 1302 13648
all 13649
all 13650
+ 13565 101
= 13652 8
+ 51 13565
+ 13654 659
= 13655 234
imp 13653 13656
imp 1302 13657
all 13658
all 13659
all 13660
spec 1330 13521 1331
spec 13661 7053 13662
spec 13651 1 13663
spec 13642 13278 13664
spec 13634 20 13665
mp 1283 13666 1337
+ 13520 2857
= 13668 13277
+ 13528 2869
= 13670 13285
+ 51 13528
+ 13672 7227
= 13673 13392
imp 13671 13674
imp 745 13675
+ 13539 2885
= 13677 8
+ 51 13539
+ 13679 7235
= 13680 612
imp 13678 13681
imp 745 13682
all 13683
+ 13551 2902
= 13685 8
+ 51 13551
+ 13687 7244
= 13688 234
imp 13686 13689
imp 764 13690
all 13691
all 13692
+ 13564 101
= 13694 8
+ 51 13564
+ 13696 778
= 13697 234
imp 13695 13698
imp 764 13699
all 13700
all 13701
all 13702
spec 794 13520 807
spec 13703 2857 13704
spec 13693 54 13705
spec 13684 13277 13706
spec 13676 101 13707
mp 745 13708 813
+ 10771 2040
= 13710 6317
+ 10780 2057
= 13712 6330
+ 51 10780
+ 13714 3078
= 13715 13423
imp 13713 13716
imp 1283 13717
+ 10792 2077
= 13719 8
+ 51 10792
+ 13721 3086
= 13722 1297
imp 13720 13723
imp 1283 13724
all 13725
+ 10805 2098
= 13727 8
+ 51 10805
+ 13729 3095
= 13730 234
imp 13728 13731
imp 1302 13732
all 13733
all 13734
+ 51 10820
+ 13736 659
= 13737 234
imp 10994 13738
imp 1302 13739
all 13740
all 13741
all 13742
spec 1330 10771 1331
spec 13743 2040 13744
spec 13735 1 13745
spec 13726 6317 13746
spec 13718 116 13747
mp 1283 13748 1337
+ 1130 2039
= 13750 6316
+ 1149 2056
= 13752 6329
+ 11013 2328
= 13754 6581
imp 13753 13755
imp 553 13756
+ 1172 2076
= 13758 8
+ 11020 2336
= 13760 612
imp 13759 13761
imp 553 13762
all 13763
+ 1196 2097
= 13765 8
+ 11028 2345
= 13767 234
imp 13766 13768
imp 617 13769
all 13770
all 13771
spec 11044 2039 11045
spec 13772 54 13773
spec 13764 6316 13774
spec 13757 224 13775
mp 553 13776 694
+ 1129 1624
= 13778 1129
+ 1148 1640
= 13780 1148
+ 1479 2373
= 13782 6623
imp 13781 13783
imp 745 13784
+ 1171 1660
= 13786 8
+ 1487 2381
= 13788 612
imp 13787 13789
imp 745 13790
all 13791
+ 1195 1681
= 13793 8
+ 1496 2390
= 13795 234
imp 13794 13796
imp 764 13797
all 13798
all 13799
+ 11066 778
= 13801 234
imp 6646 13802
imp 764 13803
all 13804
all 13805
all 13806
spec 794 1129 807
spec 13807 1624 13808
spec 13800 54 13809
spec 13792 1129 13810
spec 13785 223 13811
mp 745 13812 813
+ 1524 1973
= 13814 1524
imp 2767 13815
imp 553 13816
+ 1532 1978
= 13818 612
imp 2773 13819
imp 553 13820
all 13821
+ 1541 1984
= 13823 234
imp 2780 13824
imp 617 13825
all 13826
all 13827
spec 6683 1128 6684
spec 13828 54 13829
spec 13822 1128 13830
spec 13817 371 13831
mp 553 13832 694
mp 2765 13833 2818
mp 13779 13813 13834
mp 13751 13777 13835
mp 13711 13749 13836
mp 13669 13709 13837
mp 13627 13667 13838
mp 13585 13625 13839
mp 13527 13583 13840
= 418 13524
+ 533 13531
= 445 13843
+ 13843 0
= 11914 13845
imp 7527 13846
imp 13844 13847
= 11935 11
imp 7531 13849
imp 2840 13850
all 13851
= 8298 8
= 8542 11
imp 204 13854
imp 13853 13855
all 13856
all 13857
spec 211 418 378
spec 13858 360 13859
spec 13852 13524 13860
spec 13848 7370 13861
= 445 0
+ 3679 4186
+ 3678 4185
= 13865 13523
+ 3689 4191
= 13867 13531
+ 3695 4195
= 13869 13534
imp 13868 13870
imp 1283 13871
+ 3703 4201
= 13873 8
+ 3709 4205
= 13875 1297
imp 13874 13876
imp 1283 13877
all 13878
+ 3718 4212
= 13880 8
+ 3724 4216
= 13882 234
imp 13881 13883
imp 1302 13884
all 13885
all 13886
spec 3746 4185 3747
spec 13887 1 13888
spec 13879 13523 13889
spec 13872 0 13890
mp 1283 13891 1337
+ 3677 1134
= 13893 13522
+ 3688 1153
= 13895 13530
+ 3757 4248
= 13897 13588
imp 13896 13898
imp 1283 13899
+ 3702 1176
= 13901 8
+ 3765 4256
= 13903 1297
imp 13902 13904
imp 1283 13905
all 13906
+ 3717 1200
= 13908 8
+ 3774 4265
= 13910 234
imp 13909 13911
imp 1302 13912
all 13913
all 13914
spec 3791 1134 3792
spec 13915 1 13916
spec 13907 13522 13917
spec 13900 8 13918
mp 1283 13919 1337
+ 3676 1133
= 13921 13521
+ 3687 1152
= 13923 13529
+ 3802 1287
= 13925 13630
imp 13924 13926
imp 1283 13927
+ 3701 1175
= 13929 8
+ 3810 1295
= 13931 1297
imp 13930 13932
imp 1283 13933
all 13934
+ 3716 1199
= 13936 8
+ 3819 1306
= 13938 234
imp 13937 13939
imp 1302 13940
all 13941
all 13942
spec 3836 1133 3837
spec 13943 1 13944
spec 13935 13521 13945
spec 13928 20 13946
mp 1283 13947 1337
+ 1627 1132
= 13949 13520
+ 1643 1151
= 13951 13528
+ 3847 1344
= 13953 13672
imp 13952 13954
imp 1283 13955
+ 1663 1174
= 13957 8
+ 3855 1352
= 13959 1297
imp 13958 13960
imp 1283 13961
all 13962
+ 1684 1198
= 13964 8
+ 3864 1361
= 13966 234
imp 13965 13967
imp 1302 13968
all 13969
all 13970
spec 7834 1132 7835
spec 13971 1 13972
spec 13963 13520 13973
spec 13956 101 13974
mp 1283 13975 1337
+ 1859 1389
= 13977 13714
imp 11286 13978
imp 1283 13979
+ 1867 1397
= 13981 1297
imp 11292 13982
imp 1283 13983
all 13984
+ 1876 1406
= 13986 234
imp 11299 13987
imp 1302 13988
all 13989
all 13990
spec 3920 1131 3921
spec 13991 1 13992
spec 13985 10771 13993
spec 13980 116 13994
mp 1283 13995 1337
mp 11284 13996 11340
mp 13950 13976 13997
mp 13922 13948 13998
mp 13894 13920 13999
mp 13866 13892 14000
= 445 4004
imp 3203 14002
imp 4002 14003
= 1101 11
imp 2492 14005
imp 3208 14006
all 14007
spec 4018 371 4019
spec 14008 3679 14009
spec 14004 4186 14010
mp 4000 14011 4113
mp 4495 14012 4673
subst 13863 13864 13524 14001 14013
mp 13842 13862 14014
mp 7526 14015 7716
subst 13506 13525 13281 13841 14016
mp 13505 13519 14017
subst 13276 13282 11988 13504 14018
spec 214 11921 378
subst 13273 13274 11988 14019 14020
mp 13249 13272 14021
mp 5651 14022 8260
subst 11981 12905 11988 13248 14023
subst 11981 11988 11972 12904 14024
mp 11978 11979 14025
intro 14026
mp 11934 11976 14027
+ 11924 0
= 14029 445
imp 14030 83
all 14031
imp 14032 83
+ 11939 0
= 14034 1101
imp 14035 83
all 14036
imp 14037 83
= 11945 9290
imp 14039 83
all 14040
imp 14041 83
imp 9160 14042
imp 14038 14043
+ 12340 0
= 14045 8298
imp 14046 83
all 14047
imp 14048 83
+ 12342 0
+ 8298 8
= 14050 14051
imp 14052 83
all 14053
imp 14054 83
imp 97 14055
imp 14049 14056
all 14057
s 439
+ 14059 8301
+ 14060 0
= 14061 101
imp 14062 83
all 14063
imp 14064 83
+ 14060 20
+ 14066 0
= 14067 124
imp 14068 83
all 14069
imp 14070 83
imp 97 14071
imp 14065 14072
all 14073
all 14074
spec 133 11971 378
spec 14075 418 14076
spec 14058 371 14077
spec 14044 360 14078
+ 11923 0
= 14080 223
imp 14081 83
all 14082
imp 14083 83
+ 11938 0
= 14085 371
imp 14086 83
all 14087
imp 14088 83
+ 371 8
= 14034 14090
imp 14091 83
all 14092
imp 14093 83
imp 8403 14094
imp 14089 14095
+ 12339 0
= 14097 364
imp 14098 83
all 14099
imp 14100 83
+ 12670 0
+ 364 8
= 14102 14103
imp 14104 83
all 14105
imp 14106 83
imp 97 14107
imp 14101 14108
all 14109
+ 14059 0
= 14111 101
imp 14112 83
all 14113
imp 14114 83
+ 14059 20
+ 14116 0
= 14117 124
imp 14118 83
all 14119
imp 14120 83
imp 97 14121
imp 14115 14122
all 14123
all 14124
spec 133 11970 378
spec 14125 224 14126
spec 14110 492 14127
spec 14096 371 14128
mp 14084 14129 378
mp 8388 14130 8590
mp 14033 14079 14131
mp 11908 14132 378
mp 11930 14028 14133
mp 11920 11922 14134
intro 14135
mp 11909 11913 14136
mp 11710 11904 14137
mp 361 11704 14138
intro 14139
s 418
+ 14141 0
= 14142 362
imp 14143 83
all 14144
imp 14145 83
= 358 358
imp 11748 14147
+ 11759 418
= 14149 418
imp 14150 83
all 14151
imp 14152 83
imp 14153 83
imp 14146 14154
imp 14155 83
imp 11754 14156
imp 14157 83
imp 14148 14158
imp 14159 83
imp 11748 359
= 11760 418
imp 14162 83
all 14163
imp 14164 83
imp 14165 83
imp 11758 14166
imp 14167 83
imp 11754 14168
imp 14169 83
imp 14161 14170
imp 14171 83
= 20 418
imp 11792 14173
= 274 439
imp 14175 83
all 14176
imp 14177 83
+ 11803 101
= 14179 445
imp 14180 83
all 14181
imp 14182 83
imp 14183 83
imp 14178 14184
imp 14185 83
imp 11798 14186
imp 14187 83
imp 14174 14188
imp 14189 83
= 0 418
imp 11792 14191
= 11822 445
imp 14193 83
all 14194
imp 14195 83
imp 14196 83
imp 11821 14197
imp 14198 83
imp 11798 14199
imp 14200 83
imp 14192 14201
imp 14202 83
imp 14203 204
imp 14190 14204
= 439 1
= 8 445
imp 14206 14207
= 213 473
imp 14209 83
all 14210
imp 14211 83
= 149 473
imp 14213 83
all 14214
imp 14215 83
* 473 0
+ 14217 20
= 14218 1101
imp 14219 83
all 14220
imp 14221 83
imp 14222 83
imp 14216 14223
imp 14224 83
imp 14212 14225
imp 14226 83
imp 14208 14227
imp 14228 83
= 0 445
imp 14206 14230
= 10 473
imp 14232 83
all 14233
imp 14234 83
+ 14217 8
= 14236 1101
imp 14237 83
all 14238
imp 14239 83
imp 14240 83
imp 14235 14241
imp 14242 83
imp 14212 14243
imp 14244 83
imp 14231 14245
imp 14246 83
imp 14247 93
imp 14229 14248
all 14249
= 8 1101
imp 306 14251
= 318 8298
imp 14253 83
all 14254
imp 14255 83
imp 14256 83
imp 316 14257
imp 14258 83
imp 312 14259
imp 14260 83
imp 14252 14261
imp 14262 83
= 0 1101
imp 306 14264
= 336 8298
imp 14266 83
all 14267
imp 14268 83
imp 14269 83
imp 335 14270
imp 14271 83
imp 312 14272
imp 14273 83
imp 14265 14274
imp 14275 83
imp 14276 93
imp 14263 14277
all 14278
all 14279
spec 352 358 378
spec 14280 364 14281
spec 14250 8 14282
spec 14205 358 14283
mp 14172 14284 378
mp 14160 14285 378
intro 14286
refl 358
law 14288
intro 14289
mp 14148 378 14290
mp 14146 378 378
+ 11883 358
= 14293 358
spec 14151 1 378
* 362 1
+ 14296 418
= 14297 0
+ 1 358
spec 6 358 378
+ 0 418
= 14297 14301
mul0 364
law 14303
refl 14293
law 14305
subst 14302 11883 1 14304 14306
subst 14298 14299 358 14300 14307
mp 14294 14295 14308
intro 14309
mp 14153 14292 14310
intro 14311
intro 14312
mp 14157 14291 14313
intro 14314
mp 14160 14287 14315
intro 14316
= 363 418
imp 14318 83
all 14319
imp 14320 83
imp 14321 83
imp 8462 83
imp 14323 11821
spec 201 364 378
spec 14324 358 14325
+ 468 418
s 14327
+ 14328 0
= 14329 14327
imp 14330 83
all 14331
imp 14332 83
+ 434 358
spec 161 14334 378
+ 11923 225
+ 14336 362
+ 14337 0
= 14338 14327
imp 14339 83
all 14340
imp 14341 83
= 14329 14337
imp 14343 83
all 14344
imp 14345 83
+ 9057 445
s 14347
+ 14348 0
+ 11938 436
+ 14350 439
= 14349 14351
imp 14352 83
all 14353
imp 14354 83
+ 14351 0
= 14356 8
imp 14357 83
all 14358
imp 14359 83
= 14349 8
imp 14361 83
all 14362
imp 14363 83
imp 14360 14364
imp 14355 14365
+ 364 473
+ 14367 1101
s 14368
+ 14369 0
= 14370 20
imp 14371 83
all 14372
imp 14373 83
= 14370 8
imp 14375 83
all 14376
imp 14377 83
imp 97 14378
imp 14374 14379
all 14380
+ 11970 412
+ 14382 364
s 14334
spec 114 14384 378
spec 14381 14383 14385
spec 14366 14334 14386
+ 14384 1
= 14388 14383
spec 14344 1 378
+ 14328 1
= 14391 0
+ 538 513
+ 510 14393
+ 509 14394
+ 508 14395
+ 534 14396
+ 216 14397
+ 533 14398
+ 51 14399
= 0 14337
= 14337 0
+ 508 11992
+ 534 14403
+ 216 14404
+ 533 14405
+ 51 14406
+ 14407 2052
+ 14406 2051
= 14409 14399
+ 509 12002
+ 535 14411
+ 534 14412
+ 216 14413
+ 14414 2067
+ 539 573
+ 511 14416
+ 510 14417
+ 509 14418
+ 535 14419
+ 534 14420
+ 216 14421
= 14415 14422
+ 51 14414
+ 14424 2071
+ 51 14422
= 14425 14426
imp 14423 14427
imp 1283 14428
+ 510 12022
+ 536 14430
+ 535 14431
+ 534 14432
+ 14433 2087
= 14434 8
+ 51 14433
+ 14436 2091
= 14437 1297
imp 14435 14438
imp 1283 14439
all 14440
+ 511 12036
+ 537 14442
+ 536 14443
+ 535 14444
+ 14445 2108
= 14446 8
+ 51 14445
+ 14448 2112
= 14449 234
imp 14447 14450
imp 1302 14451
all 14452
all 14453
+ 512 12051
+ 538 14455
+ 537 14456
+ 536 14457
+ 14458 101
= 14459 8
+ 51 14458
+ 14461 659
= 14462 234
imp 14460 14463
imp 1302 14464
all 14465
all 14466
all 14467
spec 1330 14406 1331
spec 14468 2051 14469
spec 14454 1 14470
spec 14441 14399 14471
spec 14429 0 14472
mp 1283 14473 1337
+ 14405 2050
= 14475 14398
+ 14413 2066
= 14477 14421
+ 51 14413
+ 14479 2149
+ 51 14421
= 14480 14481
imp 14478 14482
imp 1283 14483
+ 14432 2086
= 14485 8
+ 51 14432
+ 14487 2157
= 14488 1297
imp 14486 14489
imp 1283 14490
all 14491
+ 14444 2107
= 14493 8
+ 51 14444
+ 14495 2166
= 14496 234
imp 14494 14497
imp 1302 14498
all 14499
all 14500
+ 14457 101
= 14502 8
+ 51 14457
+ 14504 659
= 14505 234
imp 14503 14506
imp 1302 14507
all 14508
all 14509
all 14510
spec 1330 14405 1331
spec 14511 2050 14512
spec 14501 1 14513
spec 14492 14398 14514
spec 14484 8 14515
mp 1283 14516 1337
+ 14404 2049
= 14518 14397
+ 14412 2065
= 14520 14420
+ 51 14412
+ 14522 2194
+ 51 14420
= 14523 14524
imp 14521 14525
imp 1283 14526
+ 14431 2085
= 14528 8
+ 51 14431
+ 14530 2202
= 14531 1297
imp 14529 14532
imp 1283 14533
all 14534
+ 14443 2106
= 14536 8
+ 51 14443
+ 14538 2211
= 14539 234
imp 14537 14540
imp 1302 14541
all 14542
all 14543
+ 14456 101
= 14545 8
+ 51 14456
+ 14547 659
= 14548 234
imp 14546 14549
imp 1302 14550
all 14551
all 14552
all 14553
spec 1330 14404 1331
spec 14554 2049 14555
spec 14544 1 14556
spec 14535 14397 14557
spec 14527 20 14558
mp 1283 14559 1337
+ 14403 2048
= 14561 14396
+ 14411 2064
= 14563 14419
+ 51 14411
+ 14565 2239
+ 51 14419
= 14566 14567
imp 14564 14568
imp 1283 14569
+ 14430 2084
= 14571 8
+ 51 14430
+ 14573 2247
= 14574 1297
imp 14572 14575
imp 1283 14576
all 14577
+ 14442 2105
= 14579 8
+ 51 14442
+ 14581 2256
= 14582 234
imp 14580 14583
imp 1302 14584
all 14585
all 14586
+ 14455 101
= 14588 8
+ 51 14455
+ 14590 659
= 14591 234
imp 14589 14592
imp 1302 14593
all 14594
all 14595
all 14596
spec 1330 14403 1331
spec 14597 2048 14598
spec 14587 1 14599
spec 14578 14396 14600
spec 14570 101 14601
mp 1283 14602 1337
+ 11992 2047
= 14604 14395
+ 12002 2063
= 14606 14418
+ 55 12002
+ 14608 2284
+ 55 14418
= 14609 14610
imp 14607 14611
imp 553 14612
+ 12022 2083
= 14614 8
+ 55 12022
+ 14616 2292
= 14617 612
imp 14615 14618
imp 553 14619
all 14620
+ 12036 2104
= 14622 8
+ 55 12036
+ 14624 2301
= 14625 234
imp 14623 14626
imp 617 14627
all 14628
all 14629
+ 55 12051
+ 14631 659
= 14632 234
imp 12229 14633
imp 617 14634
all 14635
all 14636
all 14637
spec 675 11992 688
spec 14638 2047 14639
spec 14630 54 14640
spec 14621 14395 14641
spec 14613 116 14642
mp 553 14643 694
+ 11991 2046
= 14645 14394
+ 12001 2062
= 14647 14417
+ 12248 2329
+ 55 14417
= 14649 14650
imp 14648 14651
imp 553 14652
+ 12021 2082
= 14654 8
+ 12256 2337
= 14656 612
imp 14655 14657
imp 553 14658
all 14659
+ 12035 2103
= 14661 8
+ 12264 2346
= 14663 234
imp 14662 14664
imp 617 14665
all 14666
all 14667
spec 12280 2046 12281
spec 14668 54 14669
spec 14660 14394 14670
spec 14653 224 14671
mp 553 14672 694
+ 541 1120
= 14674 14393
+ 565 1140
= 14676 14416
+ 12287 2374
+ 55 14416
= 14678 14679
imp 14677 14680
imp 553 14681
+ 600 1163
= 14683 8
+ 12293 2382
= 14685 612
imp 14684 14686
imp 553 14687
all 14688
+ 629 1187
= 14690 8
+ 12299 2391
= 14692 234
imp 14691 14693
imp 617 14694
all 14695
all 14696
spec 12313 1120 12314
spec 14697 54 14698
spec 14689 14393 14699
spec 14682 223 14700
mp 553 14701 694
+ 1004 1523
+ 51 573
= 14703 14704
imp 5947 14705
imp 1283 14706
+ 1013 1531
= 14708 1297
imp 5953 14709
imp 1283 14710
all 14711
+ 1022 1540
= 14713 234
imp 5960 14714
imp 1302 14715
all 14716
all 14717
spec 5032 524 5033
spec 14718 1 14719
spec 14712 513 14720
spec 14707 371 14721
mp 1283 14722 1337
mp 5945 14723 6006
mp 14675 14702 14724
mp 14646 14673 14725
mp 14605 14644 14726
mp 14562 14603 14727
mp 14519 14560 14728
mp 14476 14517 14729
mp 14410 14474 14730
= 14382 14407
+ 533 14414
= 14336 14733
+ 14733 0
= 14337 14735
imp 2492 14736
imp 14734 14737
= 14350 8
= 14351 11
imp 2498 14740
imp 14739 14741
all 14742
+ 12339 470
= 14744 8
+ 14744 20
= 14746 11
imp 204 14747
imp 14745 14748
all 14749
all 14750
spec 211 14382 378
spec 14751 364 14752
spec 14743 14407 14753
spec 14738 2052 14754
= 14336 0
+ 12358 7061
+ 12357 7060
= 14758 14406
+ 12366 7071
= 14760 14414
+ 12369 7075
= 14762 14424
imp 14761 14763
imp 1283 14764
+ 12378 7086
= 14766 8
+ 12381 7090
= 14768 1297
imp 14767 14769
imp 1283 14770
all 14771
+ 12391 7102
= 14773 8
+ 12394 7106
= 14775 234
imp 14774 14776
imp 1302 14777
all 14778
all 14779
spec 12415 7060 12416
spec 14780 1 14781
spec 14772 14406 14782
spec 14765 0 14783
mp 1283 14784 1337
+ 12356 7059
= 14786 14405
+ 12365 7070
= 14788 14413
+ 12426 7138
= 14790 14479
imp 14789 14791
imp 1283 14792
+ 12377 7085
= 14794 8
+ 12433 7146
= 14796 1297
imp 14795 14797
imp 1283 14798
all 14799
+ 12390 7101
= 14801 8
+ 12441 7155
= 14803 234
imp 14802 14804
imp 1302 14805
all 14806
all 14807
spec 12457 7059 12458
spec 14808 1 14809
spec 14800 14405 14810
spec 14793 8 14811
mp 1283 14812 1337
+ 12355 7058
= 14814 14404
+ 12364 7069
= 14816 14412
+ 12468 7183
= 14818 14522
imp 14817 14819
imp 1283 14820
+ 12376 7084
= 14822 8
+ 12475 7191
= 14824 1297
imp 14823 14825
imp 1283 14826
all 14827
+ 12389 7100
= 14829 8
+ 12483 7200
= 14831 234
imp 14830 14832
imp 1302 14833
all 14834
all 14835
spec 12499 7058 12500
spec 14836 1 14837
spec 14828 14404 14838
spec 14821 20 14839
mp 1283 14840 1337
+ 12354 7057
= 14842 14403
+ 12363 7068
= 14844 14411
+ 12510 7228
= 14846 14565
imp 14845 14847
imp 1283 14848
+ 12375 7083
= 14850 8
+ 12517 7236
= 14852 1297
imp 14851 14853
imp 1283 14854
all 14855
+ 12388 7099
= 14857 8
+ 12525 7245
= 14859 234
imp 14858 14860
imp 1302 14861
all 14862
all 14863
+ 12534 659
= 14865 234
imp 12533 14866
imp 1302 14867
all 14868
all 14869
all 14870
spec 1330 12354 1331
spec 14871 7057 14872
spec 14864 1 14873
spec 14856 14403 14874
spec 14849 101 14875
mp 1283 14876 1337
+ 12552 7272
= 14878 14608
imp 12551 14879
imp 745 14880
+ 12559 7279
= 14882 612
imp 12558 14883
imp 745 14884
all 14885
+ 12567 7287
= 14887 234
imp 12566 14888
imp 764 14889
all 14890
all 14891
+ 12576 778
= 14893 234
imp 12575 14894
imp 764 14895
all 14896
all 14897
all 14898
spec 794 12353 807
spec 14899 1626 14900
spec 14892 54 14901
spec 14886 11992 14902
spec 14881 116 14903
mp 745 14904 813
mp 12549 14905 12651
mp 14843 14877 14906
mp 14815 14841 14907
mp 14787 14813 14908
mp 14759 14785 14909
= 14336 12660
imp 7346 14911
imp 12659 14912
= 14350 11
imp 7352 14914
imp 12664 14915
all 14916
spec 12675 412 12676
spec 14917 12358 14918
spec 14913 7061 14919
mp 12657 14920 12895
mp 7342 14921 7887
subst 14756 14757 14407 14910 14922
mp 14732 14755 14923
mp 2488 14924 3672
subst 14402 14408 14400 14731 14925
refl 14383
law 14927
subst 14401 14383 14400 14926 14928
+ 14400 5259
+ 14399 2520
= 14931 14399
+ 14422 2529
= 14933 14422
+ 14426 5265
= 14935 14426
imp 14934 14936
imp 1283 14937
+ 563 5270
+ 512 14939
+ 511 14940
+ 510 14941
+ 536 14942
+ 535 14943
+ 534 14944
+ 14945 2542
= 14946 8
+ 51 14945
+ 14948 5281
= 14949 1297
imp 14947 14950
imp 1283 14951
all 14952
+ 598 5287
+ 554 14954
+ 512 14955
+ 511 14956
+ 537 14957
+ 536 14958
+ 535 14959
+ 14960 2556
= 14961 8
+ 51 14960
+ 14963 5298
= 14964 234
imp 14962 14965
imp 1302 14966
all 14967
all 14968
+ 627 5305
+ 589 14970
+ 554 14971
+ 512 14972
+ 538 14973
+ 537 14974
+ 536 14975
+ 14976 101
= 14977 8
+ 51 14976
+ 14979 659
= 14980 234
imp 14978 14981
imp 1302 14982
all 14983
all 14984
all 14985
spec 1330 14399 1331
spec 14986 2520 14987
spec 14969 1 14988
spec 14953 14399 14989
spec 14938 0 14990
mp 1283 14991 1337
+ 14398 2519
= 14993 14398
+ 14421 2528
= 14995 14421
+ 14481 2585
= 14997 14481
imp 14996 14998
imp 1283 14999
+ 14944 2541
= 15001 8
+ 51 14944
+ 15003 2592
= 15004 1297
imp 15002 15005
imp 1283 15006
all 15007
+ 14959 2555
= 15009 8
+ 51 14959
+ 15011 2600
= 15012 234
imp 15010 15013
imp 1302 15014
all 15015
all 15016
+ 14975 101
= 15018 8
+ 51 14975
+ 15020 659
= 15021 234
imp 15019 15022
imp 1302 15023
all 15024
all 15025
all 15026
spec 1330 14398 1331
spec 15027 2519 15028
spec 15017 1 15029
spec 15008 14398 15030
spec 15000 8 15031
mp 1283 15032 1337
+ 14397 2518
= 15034 14397
+ 14420 2527
= 15036 14420
+ 14524 2616
= 15038 14524
imp 15037 15039
imp 1283 15040
+ 14943 2540
= 15042 8
+ 51 14943
+ 15044 2623
= 15045 1297
imp 15043 15046
imp 1283 15047
all 15048
+ 14958 2554
= 15050 8
+ 51 14958
+ 15052 2631
= 15053 234
imp 15051 15054
imp 1302 15055
all 15056
all 15057
+ 14974 101
= 15059 8
+ 51 14974
+ 15061 659
= 15062 234
imp 15060 15063
imp 1302 15064
all 15065
all 15066
all 15067
spec 1330 14397 1331
spec 15068 2518 15069
spec 15058 1 15070
spec 15049 14397 15071
spec 15041 20 15072
mp 1283 15073 1337
+ 14396 2517
= 15075 14396
+ 14419 2526
= 15077 14419
+ 14567 2647
= 15079 14567
imp 15078 15080
imp 1283 15081
+ 14942 2539
= 15083 8
+ 51 14942
+ 15085 2654
= 15086 1297
imp 15084 15087
imp 1283 15088
all 15089
+ 14957 2553
= 15091 8
+ 51 14957
+ 15093 2662
= 15094 234
imp 15092 15095
imp 1302 15096
all 15097
all 15098
+ 14973 101
= 15100 8
+ 51 14973
+ 15102 659
= 15103 234
imp 15101 15104
imp 1302 15105
all 15106
all 15107
all 15108
spec 1330 14396 1331
spec 15109 2517 15110
spec 15099 1 15111
spec 15090 14396 15112
spec 15082 101 15113
mp 1283 15114 1337
+ 14395 2516
= 15116 14395
+ 14418 2525
= 15118 14418
+ 14610 2678
= 15120 14610
imp 15119 15121
imp 553 15122
+ 14941 2538
= 15124 8
+ 55 14941
+ 15126 2685
= 15127 612
imp 15125 15128
imp 553 15129
all 15130
+ 14956 2552
= 15132 8
+ 55 14956
+ 15134 2693
= 15135 234
imp 15133 15136
imp 617 15137
all 15138
all 15139
+ 14972 101
= 15141 8
+ 55 14972
+ 15143 659
= 15144 234
imp 15142 15145
imp 617 15146
all 15147
all 15148
all 15149
spec 675 14395 688
spec 15150 2516 15151
spec 15140 54 15152
spec 15131 14395 15153
spec 15123 116 15154
mp 553 15155 694
+ 14394 1625
= 15157 14394
+ 14417 1641
= 15159 14417
+ 14650 2709
= 15161 14650
imp 15160 15162
imp 553 15163
+ 14940 1661
= 15165 8
+ 55 14940
+ 15167 2716
= 15168 612
imp 15166 15169
imp 553 15170
all 15171
+ 14955 1682
= 15173 8
+ 55 14955
+ 15175 2724
= 15176 234
imp 15174 15177
imp 617 15178
all 15179
all 15180
+ 14971 101
= 15182 8
+ 55 14971
+ 15184 659
= 15185 234
imp 15183 15186
imp 617 15187
all 15188
all 15189
all 15190
spec 675 14394 688
spec 15191 1625 15192
spec 15181 54 15193
spec 15172 14394 15194
spec 15164 224 15195
mp 553 15196 694
+ 14393 1624
= 15198 14393
+ 14416 1640
= 15200 14416
+ 14679 1946
= 15202 14679
imp 15201 15203
imp 553 15204
+ 14939 1660
= 15206 8
+ 55 14939
+ 15208 1953
= 15209 612
imp 15207 15210
imp 553 15211
all 15212
+ 14954 1681
= 15214 8
+ 55 14954
+ 15216 1961
= 15217 234
imp 15215 15218
imp 617 15219
all 15220
all 15221
+ 14970 101
= 15223 8
+ 55 14970
+ 15225 659
= 15226 234
imp 15224 15227
imp 617 15228
all 15229
all 15230
all 15231
spec 675 14393 688
spec 15232 1624 15233
spec 15222 54 15234
spec 15213 14393 15235
spec 15205 223 15236
mp 553 15237 694
+ 14704 1973
= 15239 14704
imp 5578 15240
imp 1283 15241
+ 51 5270
+ 15243 1978
= 15244 1297
imp 5584 15245
imp 1283 15246
all 15247
+ 51 5287
+ 15249 1984
= 15250 234
imp 5592 15251
imp 1302 15252
all 15253
all 15254
+ 51 5305
+ 15256 659
= 15257 234
imp 5601 15258
imp 1302 15259
all 15260
all 15261
all 15262
spec 1330 513 1331
spec 15263 1128 15264
spec 15255 1 15265
spec 15248 513 15266
spec 15242 371 15267
mp 1283 15268 1337
mp 5576 15269 5642
mp 15199 15238 15270
mp 15158 15197 15271
mp 15117 15156 15272
mp 15076 15115 15273
mp 15035 15074 15274
mp 14994 15033 15275
mp 14932 14992 15276
= 14384 14400
+ 533 14422
= 14328 15279
+ 15279 0
= 14391 15281
imp 5655 15282
imp 15280 15283
= 14348 8
+ 14348 1
= 15286 11
imp 5655 15287
imp 15285 15288
all 15289
= 14369 8
+ 14369 20
= 15292 11
imp 204 15293
imp 15291 15294
all 15295
all 15296
spec 211 14384 378
spec 15297 1 15298
spec 15290 14400 15299
spec 15284 5259 15300
= 14328 0
+ 54 14334
+ 54 14327
= 15304 0
+ 534 1123
+ 216 15306
+ 533 15307
+ 51 15308
+ 4684 15309
+ 4683 15308
= 15311 14399
+ 535 1143
+ 534 15313
+ 216 15314
+ 4692 15315
= 15316 14422
+ 51 15315
+ 4697 15318
= 15319 14426
imp 15317 15320
imp 1283 15321
+ 536 1166
+ 535 15323
+ 534 15324
+ 4704 15325
= 15326 8
+ 51 15325
+ 4709 15328
= 15329 1297
imp 15327 15330
imp 1283 15331
all 15332
+ 537 1190
+ 536 15334
+ 535 15335
+ 4717 15336
= 15337 8
+ 51 15336
+ 4722 15339
= 15340 234
imp 15338 15341
imp 1302 15342
all 15343
all 15344
spec 4747 15308 4748
spec 15345 1 15346
spec 15333 14399 15347
spec 15322 0 15348
mp 1283 15349 1337
+ 4682 15307
= 15351 14398
+ 4691 15314
= 15353 14421
+ 51 15314
+ 4758 15355
= 15356 14481
imp 15354 15357
imp 1283 15358
+ 4703 15324
= 15360 8
+ 51 15324
+ 4766 15362
= 15363 1297
imp 15361 15364
imp 1283 15365
all 15366
+ 4716 15335
= 15368 8
+ 51 15335
+ 4775 15370
= 15371 234
imp 15369 15372
imp 1302 15373
all 15374
all 15375
spec 4792 15307 4793
spec 15376 1 15377
spec 15367 14398 15378
spec 15359 8 15379
mp 1283 15380 1337
+ 545 15306
= 15382 14397
+ 569 15313
= 15384 14420
+ 51 15313
+ 4803 15386
= 15387 14524
imp 15385 15388
imp 1283 15389
+ 604 15323
= 15391 8
+ 51 15323
+ 4811 15393
= 15394 1297
imp 15392 15395
imp 1283 15396
all 15397
+ 633 15334
= 15399 8
+ 51 15334
+ 4820 15401
= 15402 234
imp 15400 15403
imp 1302 15404
all 15405
all 15406
spec 8855 15306 8856
spec 15407 1 15408
spec 15398 14397 15409
spec 15390 20 15410
mp 1283 15411 1337
+ 544 1123
= 15413 14396
+ 568 1143
= 15415 14419
+ 51 1143
+ 820 15417
= 15418 14567
imp 15416 15419
imp 1283 15420
+ 603 1166
= 15422 8
+ 51 1166
+ 829 15424
= 15425 1297
imp 15423 15426
imp 1283 15427
all 15428
+ 632 1190
= 15430 8
+ 51 1190
+ 838 15432
= 15433 234
imp 15431 15434
imp 1302 15435
all 15436
all 15437
spec 4876 1123 4877
spec 15438 1 15439
spec 15429 14396 15440
spec 15421 101 15441
mp 1283 15442 1337
+ 543 1122
= 15444 14395
+ 567 1142
= 15446 14418
+ 866 1388
= 15448 14610
imp 15447 15449
imp 745 15450
+ 602 1165
= 15452 8
+ 875 1396
= 15454 612
imp 15453 15455
imp 745 15456
all 15457
+ 631 1189
= 15459 8
+ 884 1405
= 15461 234
imp 15460 15462
imp 764 15463
all 15464
all 15465
spec 5865 1122 5866
spec 15466 54 15467
spec 15458 14395 15468
spec 15451 116 15469
mp 745 15470 813
+ 542 1121
= 15472 14394
+ 566 1141
= 15474 14417
+ 912 1433
= 15476 14650
imp 15475 15477
imp 745 15478
+ 601 1164
= 15480 8
+ 921 1441
= 15482 612
imp 15481 15483
imp 745 15484
all 15485
+ 630 1188
= 15487 8
+ 930 1450
= 15489 234
imp 15488 15490
imp 764 15491
all 15492
all 15493
spec 5901 1121 5902
spec 15494 54 15495
spec 15486 14394 15496
spec 15479 224 15497
mp 745 15498 813
+ 958 1478
= 15500 14679
imp 14677 15501
imp 745 15502
+ 967 1486
= 15504 612
imp 14684 15505
imp 745 15506
all 15507
+ 976 1495
= 15509 234
imp 14691 15510
imp 764 15511
all 15512
all 15513
spec 5937 1120 5938
spec 15514 54 15515
spec 15508 14393 15516
spec 15503 223 15517
mp 745 15518 813
mp 14675 15519 14724
mp 15473 15499 15520
mp 15445 15471 15521
mp 15414 15443 15522
mp 15383 15412 15523
mp 15352 15381 15524
mp 15312 15350 15525
= 14334 15309
= 14327 0
= 15304 5081
imp 15528 15529
imp 5079 15530
= 14347 0
+ 54 14347
= 15533 11
imp 15532 15534
imp 5085 15535
all 15536
spec 5095 14334 5096
spec 15537 4684 15538
spec 15531 15309 15539
mp 5077 15540 5198
+ 509 2046
+ 535 15542
+ 534 15543
+ 216 15544
+ 533 15545
+ 51 15546
+ 15547 2515
+ 15546 2044
= 15549 15308
+ 510 2062
+ 536 15551
+ 535 15552
+ 534 15553
+ 216 15554
+ 15555 2061
= 15556 15315
+ 51 15555
+ 15558 2532
= 15559 15318
imp 15557 15560
imp 1283 15561
+ 511 2082
+ 537 15563
+ 536 15564
+ 535 15565
+ 534 15566
+ 15567 2081
= 15568 8
+ 51 15567
+ 15570 2545
= 15571 1297
imp 15569 15572
imp 1283 15573
all 15574
+ 512 2103
+ 538 15576
+ 537 15577
+ 536 15578
+ 535 15579
+ 15580 2102
= 15581 8
+ 51 15580
+ 15583 2559
= 15584 234
imp 15582 15585
imp 1302 15586
all 15587
all 15588
+ 554 7918
+ 539 15590
+ 538 15591
+ 537 15592
+ 536 15593
+ 15594 101
= 15595 8
+ 51 15594
+ 15597 659
= 15598 234
imp 15596 15599
imp 1302 15600
all 15601
all 15602
all 15603
spec 1330 15546 1331
spec 15604 2044 15605
spec 15589 1 15606
spec 15575 15308 15607
spec 15562 0 15608
mp 1283 15609 1337
+ 15545 2043
= 15611 15307
+ 15554 2060
= 15613 15314
+ 51 15554
+ 15615 2148
= 15616 15355
imp 15614 15617
imp 1283 15618
+ 15566 2080
= 15620 8
+ 51 15566
+ 15622 2156
= 15623 1297
imp 15621 15624
imp 1283 15625
all 15626
+ 15579 2101
= 15628 8
+ 51 15579
+ 15630 2165
= 15631 234
imp 15629 15632
imp 1302 15633
all 15634
all 15635
+ 15593 101
= 15637 8
+ 51 15593
+ 15639 659
= 15640 234
imp 15638 15641
imp 1302 15642
all 15643
all 15644
all 15645
spec 1330 15545 1331
spec 15646 2043 15647
spec 15636 1 15648
spec 15627 15307 15649
spec 15619 8 15650
mp 1283 15651 1337
+ 15544 2042
= 15653 15306
+ 15553 2059
= 15655 15313
+ 51 15553
+ 15657 2193
= 15658 15386
imp 15656 15659
imp 1283 15660
+ 15565 2079
= 15662 8
+ 51 15565
+ 15664 2201
= 15665 1297
imp 15663 15666
imp 1283 15667
all 15668
+ 15578 2100
= 15670 8
+ 51 15578
+ 15672 2210
= 15673 234
imp 15671 15674
imp 1302 15675
all 15676
all 15677
+ 15592 101
= 15679 8
+ 51 15592
+ 15681 659
= 15682 234
imp 15680 15683
imp 1302 15684
all 15685
all 15686
all 15687
spec 1330 15544 1331
spec 15688 2042 15689
spec 15678 1 15690
spec 15669 15306 15691
spec 15661 20 15692
mp 1283 15693 1337
+ 15543 2041
= 15695 1123
+ 15552 2058
= 15697 1143
+ 51 15552
+ 15699 2238
= 15700 15417
imp 15698 15701
imp 1283 15702
+ 15564 2078
= 15704 8
+ 51 15564
+ 15706 2246
= 15707 1297
imp 15705 15708
imp 1283 15709
all 15710
+ 15577 2099
= 15712 8
+ 51 15577
+ 15714 2255
= 15715 234
imp 15713 15716
imp 1302 15717
all 15718
all 15719
+ 15591 101
= 15721 8
+ 51 15591
+ 15723 659
= 15724 234
imp 15722 15725
imp 1302 15726
all 15727
all 15728
all 15729
spec 1330 15543 1331
spec 15730 2041 15731
spec 15720 1 15732
spec 15711 1123 15733
spec 15703 101 15734
mp 1283 15735 1337
+ 15542 2040
= 15737 1122
+ 15551 2057
= 15739 1142
+ 51 15551
+ 15741 2283
= 15742 1388
imp 15740 15743
imp 745 15744
+ 15563 2077
= 15746 8
+ 51 15563
+ 15748 2291
= 15749 612
imp 15747 15750
imp 745 15751
all 15752
+ 15576 2098
= 15754 8
+ 51 15576
+ 15756 2300
= 15757 234
imp 15755 15758
imp 764 15759
all 15760
all 15761
+ 15590 101
= 15763 8
+ 51 15590
+ 15765 778
= 15766 234
imp 15764 15767
imp 764 15768
all 15769
all 15770
all 15771
spec 794 15542 807
spec 15772 2040 15773
spec 15762 54 15774
spec 15753 1122 15775
spec 15745 116 15776
mp 745 15777 813
+ 2046 2039
= 15779 1121
+ 2062 2056
= 15781 1141
+ 55 2062
+ 15783 2328
= 15784 1433
imp 15782 15785
imp 553 15786
+ 2082 2076
= 15788 8
+ 55 2082
+ 15790 2336
= 15791 612
imp 15789 15792
imp 553 15793
all 15794
+ 2103 2097
= 15796 8
+ 55 2103
+ 15798 2345
= 15799 234
imp 15797 15800
imp 617 15801
all 15802
all 15803
+ 55 7918
+ 15805 659
= 15806 234
imp 8120 15807
imp 617 15808
all 15809
all 15810
all 15811
spec 675 2046 688
spec 15812 2039 15813
spec 15804 54 15814
spec 15795 1121 15815
spec 15787 224 15816
mp 553 15817 694
+ 2374 2373
= 15819 1478
imp 1945 15820
imp 745 15821
+ 2382 2381
= 15823 612
imp 1952 15824
imp 745 15825
all 15826
+ 2391 2390
= 15828 234
imp 1960 15829
imp 764 15830
all 15831
all 15832
+ 8150 778
= 15834 234
imp 1504 15835
imp 764 15836
all 15837
all 15838
all 15839
spec 794 1120 807
spec 15840 1624 15841
spec 15833 54 15842
spec 15827 1120 15843
spec 15822 223 15844
mp 745 15845 813
mp 1943 15846 2004
mp 15780 15818 15847
mp 15738 15778 15848
mp 15696 15736 15849
mp 15654 15694 15850
mp 15612 15652 15851
mp 15550 15610 15852
= 434 15547
+ 533 15555
= 468 15855
+ 15855 0
= 14327 15857
imp 2851 15858
imp 15856 15859
= 9057 8
= 14347 11
imp 13863 15862
imp 15861 15863
all 15864
= 14367 8
+ 14367 20
= 15867 11
imp 204 15868
imp 15866 15869
all 15870
all 15871
spec 211 434 378
spec 15872 358 15873
spec 15865 15547 15874
spec 15860 2515 15875
= 468 0
+ 3679 2052
+ 3678 2051
= 15879 15546
+ 3689 2067
= 15881 15555
+ 3695 2071
= 15883 15558
imp 15882 15884
imp 1283 15885
+ 3703 2087
= 15887 8
+ 3709 2091
= 15889 1297
imp 15888 15890
imp 1283 15891
all 15892
+ 3718 2108
= 15894 8
+ 3724 2112
= 15896 234
imp 15895 15897
imp 1302 15898
all 15899
all 15900
spec 3746 2051 3747
spec 15901 1 15902
spec 15893 15546 15903
spec 15886 0 15904
mp 1283 15905 1337
+ 3677 2050
= 15907 15545
+ 3688 2066
= 15909 15554
+ 3757 2149
= 15911 15615
imp 15910 15912
imp 1283 15913
+ 3702 2086
= 15915 8
+ 3765 2157
= 15917 1297
imp 15916 15918
imp 1283 15919
all 15920
+ 3717 2107
= 15922 8
+ 3774 2166
= 15924 234
imp 15923 15925
imp 1302 15926
all 15927
all 15928
spec 3791 2050 3792
spec 15929 1 15930
spec 15921 15545 15931
spec 15914 8 15932
mp 1283 15933 1337
+ 3676 2049
= 15935 15544
+ 3687 2065
= 15937 15553
+ 3802 2194
= 15939 15657
imp 15938 15940
imp 1283 15941
+ 3701 2085
= 15943 8
+ 3810 2202
= 15945 1297
imp 15944 15946
imp 1283 15947
all 15948
+ 3716 2106
= 15950 8
+ 3819 2211
= 15952 234
imp 15951 15953
imp 1302 15954
all 15955
all 15956
spec 3836 2049 3837
spec 15957 1 15958
spec 15949 15544 15959
spec 15942 20 15960
mp 1283 15961 1337
+ 1627 2048
= 15963 15543
+ 1643 2064
= 15965 15552
+ 3847 2239
= 15967 15699
imp 15966 15968
imp 1283 15969
+ 1663 2084
= 15971 8
+ 3855 2247
= 15973 1297
imp 15972 15974
imp 1283 15975
all 15976
+ 1684 2105
= 15978 8
+ 3864 2256
= 15980 234
imp 15979 15981
imp 1302 15982
all 15983
all 15984
spec 7834 2048 7835
spec 15985 1 15986
spec 15977 15543 15987
spec 15970 101 15988
mp 1283 15989 1337
+ 1626 2047
= 15991 15542
+ 1642 2063
= 15993 15551
+ 1859 2284
= 15995 15741
imp 15994 15996
imp 1283 15997
+ 1662 2083
= 15999 8
+ 1867 2292
= 16001 1297
imp 16000 16002
imp 1283 16003
all 16004
+ 1683 2104
= 16006 8
+ 1876 2301
= 16008 234
imp 16007 16009
imp 1302 16010
all 16011
all 16012
spec 3920 2047 3921
spec 16013 1 16014
spec 16005 15542 16015
spec 15998 116 16016
mp 1283 16017 1337
+ 1625 2046
= 16019 2046
+ 1641 2062
= 16021 2062
+ 1904 2329
= 16023 15783
imp 16022 16024
imp 553 16025
+ 1661 2082
= 16027 8
+ 1912 2337
= 16029 612
imp 16028 16030
imp 553 16031
all 16032
+ 1682 2103
= 16034 8
+ 1921 2346
= 16036 234
imp 16035 16037
imp 617 16038
all 16039
all 16040
spec 3957 2046 3958
spec 16041 54 16042
spec 16033 2046 16043
spec 16026 224 16044
mp 553 16045 694
+ 1946 2374
= 16047 2374
imp 2372 16048
imp 1283 16049
+ 1953 2382
= 16051 1297
imp 2380 16052
imp 1283 16053
all 16054
+ 1961 2391
= 16056 234
imp 2389 16057
imp 1302 16058
all 16059
all 16060
spec 3985 1120 3986
spec 16061 1 16062
spec 16055 1120 16063
spec 16050 223 16064
mp 1283 16065 1337
mp 2370 16066 2480
mp 16020 16046 16067
mp 15992 16018 16068
mp 15964 15990 16069
mp 15936 15962 16070
mp 15908 15934 16071
mp 15880 15906 16072
= 468 4004
imp 2492 16074
imp 4002 16075
= 9057 11
imp 2498 16077
imp 3208 16078
all 16079
spec 4018 364 4019
spec 16080 3679 16081
spec 16076 2052 16082
mp 4000 16083 4113
mp 2488 16084 3672
subst 15877 15878 15547 16073 16085
mp 15854 15876 16086
mp 2828 16087 3466
subst 15528 15548 15309 15853 16088
mp 15527 15541 16089
subst 15305 15310 14400 15526 16090
spec 214 14334 378
subst 15302 15303 14400 16091 16092
mp 15278 15301 16093
mp 5651 16094 8260
subst 14392 14930 14400 15277 16095
subst 14392 14400 14383 14929 16096
mp 14389 14390 16097
intro 16098
mp 14346 14387 16099
+ 14336 0
= 16101 468
imp 16102 83
all 16103
imp 16104 83
+ 14350 0
= 16106 9057
imp 16107 83
all 16108
imp 16109 83
+ 9057 8
= 14356 16111
imp 16112 83
all 16113
imp 16114 83
imp 8462 16115
imp 16110 16116
+ 14744 0
= 16118 14367
imp 16119 83
all 16120
imp 16121 83
+ 14746 0
+ 14367 8
= 16123 16124
imp 16125 83
all 16126
imp 16127 83
imp 97 16128
imp 16122 16129
all 16130
+ 14059 9059
+ 16132 0
= 16133 101
imp 16134 83
all 16135
imp 16136 83
+ 16132 20
+ 16138 0
= 16139 124
imp 16140 83
all 16141
imp 16142 83
imp 97 16143
imp 16137 16144
all 16145
all 16146
spec 133 14382 378
spec 16147 434 16148
spec 16131 364 16149
spec 16117 358 16150
= 16106 14090
imp 16152 83
all 16153
imp 16154 83
imp 9220 16155
imp 14089 16156
spec 14110 412 14127
spec 16157 364 16158
mp 14084 16159 378
mp 9205 16160 9336
mp 16105 16151 16161
mp 14321 16162 378
mp 14342 16100 16163
mp 14333 14335 16164
intro 16165
mp 14322 14326 16166
mp 14146 14317 16167
mp 359 14140 16168
intro 16169
intro 16170
intro 16171
intro 16172
intro 16173
intro 16174
intro 16175
intro 16176
gen 16177
gen 16178
gen 16179
gen 16180
gen 16181
gen 16182
gen 16183
gen 16184
gen 16185
intro 16186
imp 184 83
spec 201 0 378
spec 200 8 16189
mp 16188 16190 378
mp 166 378 16191
intro 16192
dne 16193
intro 16194
gen 16195
gen 16196
mp 357 16187 16197
intro 16198
imp 306 83
= 274 116
imp 16201 83
all 16202
imp 16203 83
imp 16204 320
imp 16205 83
= 149 116
imp 16207 83
all 16208
imp 16209 83
* 116 0
+ 16211 20
= 16212 224
imp 16213 83
all 16214
imp 16215 83
imp 16216 83
imp 16210 16217
imp 16218 83
= 101 20
imp 278 16214
imp 16221 83
imp 16220 83
imp 93 16223
= 252 224
imp 16225 83
all 16226
imp 16227 83
+ 289 101
= 16229 224
imp 16230 83
imp 16228 16231
imp 16232 83
+ 253 0
= 16234 223
imp 16235 83
all 16236
imp 16237 83
* 224 20
+ 16239 116
= 16240 223
imp 16241 83
imp 16238 16242
imp 16243 83
= 10 223
imp 16245 83
all 16246
imp 16247 83
* 224 8
+ 16249 0
= 16250 223
imp 16251 83
imp 16248 16252
imp 16253 83
imp 4003 83
imp 40 16255
imp 16256 83
imp 16254 16257
imp 16244 16258
+ 11970 0
= 16260 371
imp 16261 83
all 16262
imp 16263 83
* 223 101
+ 16265 224
= 16266 371
imp 16267 83
imp 16264 16268
imp 16269 83
= 10 371
imp 16271 83
all 16272
imp 16273 83
* 223 8
+ 16275 0
= 16276 371
imp 16277 83
imp 16274 16278
imp 16279 83
imp 4008 83
imp 203 16281
imp 16282 83
imp 16280 16283
imp 16270 16284
all 16285
= 274 364
imp 16287 83
all 16288
imp 16289 83
* 371 116
+ 16291 20
= 16292 364
imp 16293 83
imp 16290 16294
imp 16295 83
* 371 8
+ 16297 0
= 16298 364
imp 16299 83
imp 11735 16300
imp 16301 83
imp 4507 295
imp 16303 83
imp 16302 16304
imp 16296 16305
all 16306
all 16307
= 274 362
imp 16309 83
all 16310
imp 16311 83
* 364 101
+ 16313 20
= 16314 362
imp 16315 83
imp 16312 16316
imp 16317 83
* 364 8
+ 16319 0
= 16320 362
imp 16321 83
imp 11777 16322
imp 16323 83
imp 16324 297
imp 16318 16325
all 16326
all 16327
all 16328
= 280 439
imp 16330 83
imp 278 16331
imp 16332 83
= 290 439
imp 16334 83
imp 288 16335
imp 16336 83
imp 16337 297
imp 16333 16338
all 16339
all 16340
all 16341
all 16342
spec 304 224 378
spec 16343 116 16344
spec 16329 8 16345
spec 16308 101 16346
spec 16286 0 16347
spec 16259 20 16348
mp 16233 16349 378
mp 16222 16350 378
mp 16220 378 378
intro 16352
intro 16353
mp 16224 16351 16354
intro 16355
dne 16356
intro 16357
mp 278 378 378
mp 16213 16359 378
intro 16360
mp 16222 16358 16361
mp 16220 378 16362
intro 16363
gen 16364
mp 16215 378 16365
intro 16366
dne 16367
intro 16368
mp 16216 378 378
intro 16370
intro 16371
mp 16218 378 16372
intro 16373
dne 16374
mp 16216 16369 16375
intro 16376
mp 16210 378 378
intro 16378
intro 16379
mp 16218 378 16380
intro 16381
dne 16382
mp 16210 16377 16383
intro 16384
= 213 116
imp 16386 83
all 16387
imp 16388 83
= 101 1
= 8 116
imp 16390 16391
imp 16389 16219
imp 16393 83
imp 16392 16394
mp 16393 378 378
intro 16396
intro 16397
mp 16395 378 16398
intro 16399
dne 16400
= 1 101
imp 16402 83
= 5 116
imp 16404 83
all 16405
imp 16406 83
imp 5655 83
imp 16408 248
imp 91 16409
spec 190 1 378
spec 16410 101 16411
spec 91 101 378
mp 16407 16412 16413
subst 171 1 101 378 8251
mp 16390 378 16415
intro 16416
mp 16403 16414 16417
mp 16389 16401 16418
mp 16219 16385 16419
intro 16420
mp 16204 378 378
mp 319 16422 378
intro 16423
mp 16206 16421 16424
mp 40 378 16425
intro 16426
gen 16427
mp 321 378 16428
intro 16429
dne 16430
intro 16431
mp 322 378 378
intro 16433
intro 16434
mp 324 378 16435
intro 16436
dne 16437
mp 322 16432 16438
intro 16439
mp 316 378 378
intro 16441
intro 16442
mp 324 378 16443
intro 16444
dne 16445
mp 316 16440 16446
intro 16447
mp 326 378 378
intro 16449
intro 16450
mp 328 378 16451
intro 16452
dne 16453
= 1 20
imp 16455 83
= 5 101
imp 16457 83
all 16458
imp 16459 83
spec 16410 20 16411
spec 91 20 378
mp 16460 16461 16462
subst 171 1 20 378 8251
mp 306 378 16464
intro 16465
mp 16456 16463 16466
mp 312 16454 16467
mp 325 16448 16468
mp 93 378 16469
intro 16470
mp 331 378 378
intro 16472
intro 16473
mp 346 378 16474
intro 16475
dne 16476
mp 306 16477 378
subst 9325 0 101 16478 9327
mp 308 378 378
intro 16480
intro 16481
mp 328 378 16482
intro 16483
dne 16484
mp 306 16485 378
subst 204 101 0 16479 16486
mp 93 378 16487
intro 16488
mp 16200 16471 16489
intro 16490
dne 16491
intro 16492
intro 16493
gen 16494
gen 16495
gen 16496
gen 16497
mp 353 16199 16498
intro 16499
= 224 173
imp 16501 83
all 16502
= 213 224
imp 16504 83
all 16505
imp 16506 83
spec 249 116 378
= 213 273
imp 16509 83
all 16510
imp 16511 83
= 213 251
imp 16513 83
all 16514
imp 16515 83
imp 389 248
imp 16516 16517
= 213 20
imp 16519 83
all 16520
imp 16521 83
imp 97 248
imp 16522 16523
all 16524
spec 114 54 378
spec 16525 148 16526
spec 16518 116 16527
= 213 9
imp 16529 83
all 16530
imp 16531 83
imp 91 16532
spec 155 1 378
spec 16533 20 16534
mp 16460 16535 16462
mp 16512 16528 16536
intro 16359
intro 16538
mp 283 378 16539
intro 16540
dne 16541
mp 278 16537 16542
mp 16507 16508 16543
= 116 20
imp 203 83
imp 16545 16546
imp 16547 83
= 252 9
imp 16549 83
all 16550
imp 16551 83
* 173 116
+ 16553 101
= 16554 223
imp 16555 83
imp 16552 16556
imp 16557 83
* 173 20
+ 16559 8
= 16560 223
imp 16561 83
imp 153 16562
imp 16563 83
= 102 224
imp 16565 83
all 16566
imp 16567 83
= 4051 8
imp 16569 83
all 16570
imp 16571 83
= 11 223
imp 16573 83
all 16574
imp 16575 83
imp 16576 4008
imp 16572 16577
spec 194 116 378
spec 16578 20 16579
= 274 148
imp 16581 83
all 16582
imp 16583 83
* 9 101
+ 16585 20
= 16586 371
+ 58 116
= 16588 371
imp 16589 394
imp 16587 16590
imp 16584 16591
= 252 273
imp 16593 83
all 16594
imp 16595 83
* 148 8
+ 16597 101
= 16598 364
* 148 0
+ 16600 224
= 16601 364
imp 16602 184
imp 16599 16603
imp 16596 16604
all 16605
= 16234 251
imp 16607 83
all 16608
imp 16609 83
* 273 8
+ 16611 116
= 16612 362
* 273 0
+ 16614 20
= 16615 362
imp 16616 184
imp 16613 16617
imp 16610 16618
all 16619
all 16620
= 259 439
= 262 439
imp 16623 184
imp 16622 16624
imp 257 16625
all 16626
all 16627
all 16628
= 259 473
= 262 473
imp 16631 184
imp 16630 16632
imp 257 16633
all 16634
all 16635
all 16636
all 16637
spec 271 223 378
spec 16638 0 16639
spec 16629 8 16640
spec 16621 101 16641
spec 16606 20 16642
spec 16592 116 16643
mp 153 16644 378
mp 16561 16645 378
mp 16555 16646 378
mp 9301 16580 16647
= 16234 148
imp 16649 83
all 16650
imp 16651 83
* 9 224
+ 16653 116
= 16654 371
+ 58 20
= 16656 371
imp 16657 16576
imp 16655 16658
imp 16652 16659
= 16260 273
imp 16661 83
all 16662
imp 16663 83
+ 16597 224
= 16665 364
+ 16600 101
= 16667 364
imp 16668 184
imp 16666 16669
imp 16664 16670
all 16671
= 14080 251
imp 16673 83
all 16674
imp 16675 83
+ 16611 223
= 16677 362
imp 16678 16617
imp 16676 16679
all 16680
all 16681
spec 16629 101 16640
spec 16682 8 16683
spec 16672 116 16684
spec 16660 20 16685
mp 16552 16686 378
mp 16555 16687 378
mp 16561 16688 378
mp 16568 16648 16689
mp 16545 378 16690
+ 16553 8
= 16554 16692
+ 0 116
= 16694 45
imp 16695 16545
+ 0 224
= 16697 16
imp 16698 7699
all 16699
spec 49 101 378
spec 16700 8 16701
spec 16696 16553 16702
= 16654 0
= 16586 16656
= 0 224
refl 116
law 16707
subst 16706 116 20 16690 16708
refl 16560
law 16710
subst 16705 20 116 16709 16711
= 0 16586
subst 16713 16560 223 378 16711
subst 3197 16560 16692 16712 16714
subst 16704 223 16692 16715 378
mp 16693 16703 16716
mp 203 16691 16717
intro 16718
intro 16719
mp 16561 378 378
intro 16721
intro 16722
mp 16563 378 16723
intro 16724
dne 16725
mp 16561 16720 16726
intro 16727
mp 153 378 378
intro 16729
intro 16730
mp 16563 378 16731
intro 16732
dne 16733
mp 153 16728 16734
intro 16735
* 0 101
+ 16737 20
= 16738 371
imp 16739 83
imp 384 16740
imp 16741 83
subst 16742 224 173 378 378
mp 16564 16736 16743
intro 16744
mp 16555 378 378
intro 16746
intro 16747
mp 16557 378 16748
intro 16749
dne 16750
mp 16555 16745 16751
intro 16752
mp 16552 378 378
intro 16754
intro 16755
mp 16557 378 16756
intro 16757
dne 16758
mp 16552 16753 16759
intro 16760
= 16234 8
imp 16762 83
all 16763
imp 16764 83
* 0 224
+ 16766 116
= 16767 371
imp 16768 83
imp 16765 16769
imp 16770 83
subst 16771 224 173 378 378
mp 16558 16761 16772
mp 16548 378 16773
intro 16774
gen 16775
mp 16503 16544 16776
intro 16777
dne 16778
intro 16779
intro 16780
gen 16781
gen 16782
gen 16783
gen 16784
gen 16785
gen 16786
mp 305 16500 16787
intro 16788
* 253 20
+ 16790 116
s 16791
+ 16792 0
= 16793 16791
imp 16794 83
all 16795
imp 16796 83
spec 161 259 378
* 253 8
+ 16799 101
+ 16800 0
= 16801 16791
imp 16802 83
all 16803
imp 16804 83
= 16793 16800
imp 16806 83
all 16807
imp 16808 83
* 11970 101
+ 16810 224
s 16811
+ 16812 0
* 11970 20
+ 16814 116
= 16813 16815
imp 16816 83
all 16817
imp 16818 83
+ 16815 0
= 16820 8
imp 16821 83
all 16822
imp 16823 83
= 16813 8
imp 16825 83
all 16826
imp 16827 83
imp 16824 16828
imp 16819 16829
* 11923 116
+ 16831 223
s 16832
+ 16833 0
= 16834 20
imp 16835 83
all 16836
imp 16837 83
= 16834 8
imp 16839 83
all 16840
imp 16841 83
imp 97 16842
imp 16838 16843
all 16844
s 259
spec 114 16846 378
spec 16845 262 16847
spec 16830 259 16848
+ 16790 253
+ 16850 0
= 16851 16800
imp 16852 83
all 16853
imp 16854 83
= 16793 16850
imp 16856 83
all 16857
imp 16858 83
+ 16810 11970
= 16813 16860
imp 16861 83
all 16862
imp 16863 83
+ 16860 0
= 16865 8
imp 16866 83
all 16867
imp 16868 83
imp 16869 16828
imp 16864 16870
+ 258 251
spec 16845 16872 16847
spec 16871 262 16873
+ 16790 251
+ 16875 0
= 16876 16850
imp 16877 83
all 16878
imp 16879 83
= 16793 16875
imp 16881 83
all 16882
imp 16883 83
+ 16810 253
= 16813 16885
imp 16886 83
all 16887
imp 16888 83
+ 16885 0
= 16890 8
imp 16891 83
all 16892
imp 16893 83
imp 16894 16828
imp 16889 16895
+ 258 273
spec 16845 16897 16847
spec 16896 16872 16898
= 16846 16897
= 16792 0
imp 16901 16828
spec 99 16846 378
spec 16902 16897 16903
= 0 16875
addS 258 101
law 16906
refl 16897
law 16908
subst 16905 16897 16846 16907 16909
mp 16900 16904 16910
mp 16884 16899 16911
+ 16790 0
= 16913 16790
imp 16914 83
all 16915
imp 16916 83
+ 16810 0
= 16918 16810
imp 16919 83
all 16920
imp 16921 83
+ 16810 8
= 16890 16923
imp 16924 83
all 16925
imp 16926 83
imp 16765 16927
imp 16922 16928
+ 16831 0
= 16930 16831
imp 16931 83
all 16932
imp 16933 83
+ 16831 20
+ 16935 0
+ 16831 8
= 16936 16937
imp 16938 83
all 16939
imp 16940 83
imp 97 16941
imp 16934 16942
all 16943
* 11938 224
+ 16945 0
= 16946 101
imp 16947 83
all 16948
imp 16949 83
+ 16945 20
+ 16951 0
= 16952 124
imp 16953 83
all 16954
imp 16955 83
imp 97 16956
imp 16950 16957
all 16958
all 16959
spec 133 258 378
spec 16960 258 16961
spec 16944 273 16962
spec 16929 251 16963
spec 86 258 378
mp 16917 16964 16965
mp 257 16966 378
mp 16880 16912 16967
mp 16859 16874 16968
+ 16799 0
= 16970 16800
imp 16971 83
all 16972
imp 16973 83
= 16851 16799
imp 16975 83
all 16976
imp 16977 83
= 16865 16814
imp 16979 83
all 16980
imp 16981 83
+ 16814 0
= 16983 8
imp 16984 83
all 16985
imp 16986 83
imp 16987 16869
imp 16982 16988
+ 16831 11923
+ 16990 0
= 16991 20
imp 16992 83
all 16993
imp 16994 83
= 16991 8
imp 16996 83
all 16997
imp 16998 83
imp 97 16999
imp 16995 17000
all 17001
spec 114 16872 378
spec 17002 261 17003
spec 16989 262 17004
* 253 148
+ 17006 0
= 17007 16799
imp 17008 83
all 17009
imp 17010 83
= 16851 17006
imp 17012 83
all 17013
imp 17014 83
* 11970 273
= 16865 17016
imp 17017 83
all 17018
imp 17019 83
+ 17016 0
= 17021 8
imp 17022 83
all 17023
imp 17024 83
imp 17025 16869
imp 17020 17026
* 251 9
spec 17002 17028 17003
spec 17027 261 17029
= 16872 17028
= 16850 0
imp 17032 16869
spec 99 16872 378
spec 17033 17028 17034
= 0 17006
mulS 251 8
law 17037
refl 17028
law 17039
subst 17036 17028 16872 17038 17040
mp 17031 17035 17041
mp 17015 17030 17042
= 16234 253
imp 17044 83
all 17045
imp 17046 83
= 16260 11970
imp 17048 83
all 17049
imp 17050 83
* 11970 8
= 17021 17052
imp 17053 83
all 17054
imp 17055 83
imp 384 17056
imp 17051 17057
= 14080 11923
imp 17059 83
all 17060
imp 17061 83
* 11923 20
+ 17063 0
* 11923 8
= 17064 17065
imp 17066 83
all 17067
imp 17068 83
imp 97 17069
imp 17062 17070
all 17071
= 14085 101
imp 17073 83
all 17074
imp 17075 83
* 11938 20
+ 17077 0
= 17078 137
imp 17079 83
all 17080
imp 17081 83
imp 97 17082
imp 17076 17083
all 17084
all 17085
spec 146 251 378
spec 17086 251 17087
spec 17072 9 17088
spec 17058 0 17089
spec 86 251 378
mp 17047 17090 17091
mp 166 17092 378
mp 17011 17043 17093
mp 16978 17005 17094
= 262 262
spec 16972 20 378
refl 262
law 17098
mp 17096 17097 17099
intro 17100
mp 16974 17095 17101
mp 16855 16969 17102
mp 16809 16849 17103
= 262 259
= 16800 0
imp 17106 16824
spec 99 262 378
spec 17107 259 17108
= 0 16791
refl 259
law 17111
subst 17110 259 224 378 17112
subst 17106 224 259 17113 378
mp 17105 17109 17114
mp 16805 17104 17115
mp 16797 16798 17116
intro 17117
mp 166 17118 16191
intro 17119
dne 17120
intro 17121
intro 17122
intro 17123
gen 17124
gen 17125
gen 17126
gen 17127
gen 17128
gen 17129
mp 272 16789 17130
intro 17131
spec 178 0 378
imp 248 16408
spec 169 1 378
spec 17134 0 17135
mp 248 17136 378
subst 9325 0 1 378 9327
mp 5655 17137 17138
intro 17139
mp 172 17133 17140
intro 17141
gen 17142
mp 250 17132 17143
intro 17144
+ 16297 224
+ 16275 116
+ 17146 17147
= 17148 0
* 225 0
+ 17150 227
* 436 8
+ 17152 412
= 17153 0
+ 70 227
+ 137 412
+ 137 0
= 17156 17157
refl 17155
law 17159
subst 17158 227 8 378 17160
+ 64 412
= 17153 17162
refl 17151
law 17164
subst 17163 225 20 378 17165
subst 17154 17155 234 17161 17166
* 0 223
+ 101 116
+ 17168 17169
+ 16766 17170
= 0 17153
+ 16766 17168
+ 17173 17169
* 8 223
* 8 371
+ 17175 17176
+ 17177 0
+ 17176 0
+ 17175 17179
= 17178 17180
* 20 371
+ 17182 8
+ 17183 0
+ 17182 11
= 17184 17185
all 17186
spec 26 16766 378
spec 17187 17168 17188
spec 17181 17169 17189
+ 17173 227
+ 17177 412
= 17192 17178
= 3244 16697
spec 18 116 378
spec 17194 101 17195
refl 17191
law 17197
subst 17193 227 17169 17196 17198
+ 0 412
= 17153 17200
= 17152 0
+ 224 223
* 17203 0
+ 223 371
* 17205 8
= 17206 0
+ 231 229
+ 16275 16297
= 17209 0
+ 16766 229
+ 17175 16297
+ 17175 0
= 17212 17213
* 371 0
* 0 371
= 17215 17216
spec 66 223 378
spec 17217 0 17218
refl 17211
law 17220
subst 17214 229 17168 17219 17221
+ 0 16297
= 17209 17223
= 229 17168
spec 66 224 378
spec 17225 0 17226
refl 17208
law 17228
subst 17224 231 16766 17227 17229
subst 17210 17211 17173 17222 17230
* 17205 0
+ 229 17215
= 17232 17233
* 14090 0
+ 17215 59
= 17235 17236
all 17237
spec 80 224 378
spec 17238 223 17239
spec 17234 0 17240
subst 17207 17208 17173 17231 17241
= 17152 64
+ 0 371
= 3391 17244
spec 18 223 378
spec 17245 224 17246
refl 17150
law 17248
subst 17243 225 17203 17247 17249
subst 17202 17204 17173 17242 17250
subst 17201 17150 17173 17251 17165
subst 17154 17191 17174 17199 17252
subst 17154 17174 17171 17190 17253
subst 17172 17151 17171 17254 17165
+ 17168 116
+ 16766 101
+ 17256 17257
+ 17176 224
+ 17175 116
+ 17259 17260
= 17261 0
+ 16766 17169
+ 17168 17263
+ 17176 17213
= 17265 17180
* 20 364
+ 17267 11
+ 17267 0
+ 8 17269
= 17268 17270
all 17271
spec 37 17168 378
spec 17272 16766 17273
spec 17266 17169 17274
+ 116 17257
+ 17168 17276
+ 224 17260
+ 17176 17278
= 17279 17179
= 17278 0
+ 16766 227
+ 17175 412
= 17283 17213
refl 17282
law 17285
subst 17284 227 17169 17196 17286
+ 224 17213
+ 17175 3244
= 17288 17289
+ 223 11
+ 8 4051
= 17291 17292
all 17293
spec 37 116 378
spec 17294 16766 17295
spec 17290 101 17296
subst 17281 17282 17263 17287 17297
refl 17277
law 17299
subst 17280 17276 17263 17298 17300
+ 17259 0
+ 17176 3244
= 17302 17303
+ 17267 8
+ 17305 0
= 17306 17268
all 17307
spec 26 17168 378
spec 17308 116 17309
spec 17304 17257 17310
subst 17262 17277 17264 17301 17311
subst 17262 17264 17171 17275 17312
+ 17256 232
+ 17259 17147
= 17315 17302
= 17147 16694
refl 232
law 17318
subst 17317 231 16766 17227 17319
refl 17314
law 17321
subst 17316 232 17257 17320 17322
+ 0 17147
= 17148 17324
= 17146 16697
refl 230
law 17327
subst 17326 229 17168 17219 17328
refl 233
law 17330
subst 17325 230 17256 17329 17331
subst 17149 17314 17258 17323 17332
subst 17149 17258 17171 17313 17333
subst 17149 17171 17151 17255 17334
subst 17149 17151 234 17167 17335
intro 17336
intro 17337
gen 17338
gen 17339
gen 17340
gen 17341
gen 17342
gen 17343
gen 17344
mp 244 17145 17345
intro 17346
+ 534 8
= 0 17348
= 17348 0
spec 6 0 378
= 17348 16
refl 217
law 17353
subst 17352 216 1 3327 17354
subst 17350 5 0 17351 17355
subst 17349 217 0 17356 17354
subst 204 0 217 17357 378
intro 17358
gen 17359
gen 17360
gen 17361
mp 222 17347 17362
intro 17363
+ 0 54
spec 18 0 378
spec 17 54 17366
+ 8 54
= 0 17368
= 17368 0
s 2
s 4525
= 17372 173
refl 17371
law 17374
subst 17373 2 0 3472 17375
addS 0 1
law 17377
subst 17370 17371 173 17376 17378
refl 17365
law 17380
subst 17369 17365 173 17379 17381
subst 8762 17365 213 17367 17382
gen 17383
mp 215 17364 17384
intro 17385
= 227 0
+ 8 20
+ 20 101
= 17389 28
refl 17388
law 17391
subst 17390 20 0 378 17392
+ 0 101
= 227 17394
refl 205
law 17396
subst 17395 101 8 378 17397
subst 17387 17388 11 17393 17398
intro 17399
intro 17400
gen 17401
gen 17402
gen 17403
gen 17404
mp 212 17386 17405
intro 17406
imp 9325 83
spec 190 0 378
spec 189 8 17409
imp 110 83
imp 17411 377
spec 186 8 378
spec 17412 0 17413
mp 180 17414 378
mp 184 17410 17415
spec 9316 0 9317
subst 9325 0 8 378 9327
mp 93 17417 17418
mp 97 378 17419
intro 17420
mp 17408 17416 17421
intro 17422
gen 17423
gen 17424
mp 202 17407 17425
intro 17426
= 149 20
imp 17428 83
all 17429
imp 17430 83
spec 161 8 378
= 274 20
imp 17433 83
all 17434
imp 17435 83
imp 97 384
imp 17436 17437
= 252 20
imp 17439 83
all 17440
imp 17441 83
imp 97 389
imp 17442 17443
all 17444
spec 114 9 378
spec 17445 0 17446
spec 17438 8 17447
imp 295 384
imp 110 17449
spec 190 8 378
spec 17450 0 17451
mp 97 17452 378
mp 167 17453 378
mp 166 17448 17454
mp 184 17455 378
mp 17431 17432 17456
intro 17457
dne 17458
intro 17459
intro 17460
gen 17461
gen 17462
mp 195 17427 17463
intro 17464
mp 172 17133 378
= 252 101
imp 17467 83
all 17468
imp 17469 83
spec 17468 0 378
+ 251 8
= 17472 0
= 0 122
refl 124
law 17475
subst 17474 124 20 378 17476
refl 20
law 17478
subst 330 20 124 17477 17479
= 17472 117
subst 8564 8 173 378 8566
+ 54 17394
+ 101 173
+ 116 9
= 0 17485
= 17485 0
+ 101 213
+ 116 8775
= 17489 0
+ 54 102
+ 54 8529
= 17492 213
= 117 16694
spec 18 101 378
spec 17494 0 17495
refl 17491
law 17497
subst 17493 102 17394 17496 17498
+ 116 213
+ 54 117
= 17500 17501
+ 224 11
+ 8 3244
= 17503 17504
all 17505
spec 37 101 378
spec 17506 54 17507
spec 17502 0 17508
subst 17490 17491 17483 17499 17509
= 17485 117
refl 17484
law 17512
subst 17511 173 213 17383 17513
subst 17487 17488 17483 17510 17514
subst 17486 17484 17483 17515 17513
+ 4680 0
+ 5086 8
= 17518 0
+ 5086 0
= 17520 17501
+ 8775 0
+ 54 11
= 17522 17523
all 17524
spec 26 54 378
spec 17525 101 17526
spec 17521 0 17527
subst 17519 17491 17483 17499 17528
= 17472 16
+ 101 54
spec 17494 54 17495
+ 116 54
= 0 17533
= 17533 0
s 4131
s 3239
= 17537 173
refl 17536
law 17539
subst 17538 4131 101 4133 17540
addS 101 1
law 17542
subst 17535 17536 273 17541 17543
refl 17531
law 17545
subst 17534 17531 273 17544 17546
subst 1096 17531 4680 17532 17547
refl 274
law 17549
subst 17530 273 4680 17548 17550
subst 17473 17517 17483 17529 17551
subst 17473 17483 17484 17516 17552
subst 17481 173 8 17482 17553
subst 17473 124 20 17480 17554
mp 17433 17471 17555
intro 17556
mp 17470 378 17557
intro 17558
gen 17559
mp 176 17466 17560
intro 17561
dne 17562
mp 17436 378 17563
intro 17564
= 101 102
= 0 4131
refl 5213
law 17568
subst 17567 5213 20 5215 17569
subst 17566 1 0 17138 17570
subst 5080 28 8 378 17571
mp 40 378 17572
intro 17573
dne 17574
mp 17436 378 17575
intro 17576
mp 172 17565 17577
intro 17578
dne 17579
mp 17436 378 17580
intro 17581
gen 17582
mp 96 378 17583
intro 17584
dne 17585
intro 17586
intro 17587
gen 17588
gen 17589
mp 191 17465 17590
intro 17591
= 11 148
imp 17593 83
all 17594
imp 17595 83
imp 354 17596
all 17597
imp 186 17598
all 17599
imp 91 83
= 11 1
imp 17602 83
all 17603
imp 17604 83
imp 17601 17605
all 17606
ind 186
spec 91 0 378
mp 91 378 17609
intro 17610
dne 17611
intro 17612
gen 17613
mp 17607 17608 17614
= 28 273
imp 17616 83
all 17617
imp 17618 83
= 11 251
imp 17620 83
all 17621
imp 17622 83
spec 155 0 378
spec 154 20 17624
= 117 8
imp 17626 83
all 17627
imp 17628 83
imp 17629 83
imp 17630 394
spec 17631 0 378
imp 17629 16552
spec 155 20 378
spec 17633 0 17634
mp 110 17635 378
subst 389 173 8 17482 17636
mp 17436 378 17637
intro 17638
mp 17411 17632 17639
mp 377 17625 17640
subst 17623 173 8 17482 17641
mp 17619 378 17642
intro 17643
gen 17644
mp 176 17466 17645
intro 17646
dne 17647
mp 17596 378 17648
intro 17649
= 11 273
imp 17651 83
all 17652
imp 17653 83
spec 91 9 378
subst 17654 1 0 17138 17655
mp 17596 378 17656
intro 17657
mp 172 17650 17658
intro 17659
dne 17660
intro 17661
gen 17662
intro 17663
gen 17664
mp 17600 17615 17665
mp 187 17592 17666
intro 17667
= 173 1
imp 17669 83
= 9 173
imp 17671 83
all 17672
imp 17673 83
imp 17670 17674
imp 178 17675
all 17676
imp 8245 83
= 1 173
imp 17679 83
all 17680
imp 17681 83
imp 17678 17682
ind 178
mp 8245 378 8251
intro 17685
dne 17686
intro 17687
mp 17683 17684 17688
= 173 173
spec 17672 0 378
refl 173
law 17692
mp 17690 17691 17693
intro 17694
intro 17695
intro 17696
gen 17697
mp 17677 17689 17698
mp 179 17668 17699
intro 17700
mp 166 17448 378
spec 98 8 8570
subst 8564 8 0 378 8566
mp 9325 17703 17704
mp 184 17702 17705
mp 17431 17432 17706
intro 17707
intro 17708
gen 17709
gen 17710
mp 170 17701 17711
intro 17712
nz 0
law 17714
+ 8 173
= 17716 4525
+ 0 9
= 17718 2
= 9 1
imp 17719 17720
+ 0 148
= 17722 16
= 148 8
imp 17723 17724
all 17725
spec 49 173 378
spec 17726 1 17727
spec 17721 8 17728
+ 20 9
= 17730 0
+ 148 8
= 17732 0
= 0 5213
refl 4525
law 17735
subst 17734 4525 8 4527 17736
subst 17733 8 4525 17737 378
+ 54 16
= 0 17732
+ 4679 8
= 17741 0
+ 54 21
= 17743 213
= 28 45
spec 18 8 378
spec 17745 0 17746
refl 17523
law 17748
subst 17744 11 16 17747 17749
+ 4679 0
+ 54 28
= 17751 17752
spec 17525 8 17526
spec 17753 0 17754
subst 17742 17523 17739 17750 17755
= 17732 16
spec 17745 54 17746
+ 20 54
= 0 17759
= 17759 0
s 5213
= 17762 173
refl 17372
law 17764
subst 17763 4525 8 4527 17765
addS 8 1
law 17767
subst 17761 17372 9 17766 17768
refl 17368
law 17770
subst 17760 17368 9 17769 17771
subst 8766 17368 8775 17758 17772
refl 10
law 17774
subst 17757 9 8775 17773 17775
subst 17733 17522 17739 17756 17776
subst 17740 10 17739 17777 17775
+ 8 213
+ 20 8775
= 17780 0
+ 20 213
= 17782 17752
+ 101 11
+ 8 102
= 17784 17785
all 17786
spec 37 8 378
spec 17787 54 17788
spec 17783 0 17789
subst 17781 17523 17739 17750 17790
= 17730 28
refl 17716
law 17793
subst 17792 173 213 17383 17794
subst 17731 17779 17739 17791 17795
subst 17731 17739 10 17778 17796
subst 17731 10 4525 17738 17797
mp 17717 17729 17798
mp 17669 17715 17799
mp 83 378 17800
intro 17801
gen 17802
mp 159 378 17803
intro 17804
dne 17805
intro 17806
gen 17807
mp 162 17713 17808
intro 17809
spec 16582 0 378
+ 273 8
= 17812 173
= 0 124
refl 28
law 17815
subst 17814 28 8 378 17816
subst 8564 8 28 17817 8566
= 17812 0
+ 54 45
s 28
s 124
= 0 17822
= 17822 0
+ 45 54
+ 8 101
+ 17826 54
= 17827 0
+ 0 4679
= 17779 17523
spec 37 0 378
spec 36 54 17831
spec 17830 20 17832
+ 0 17759
+ 8 17531
= 17835 11
= 102 17394
spec 18 20 378
spec 17837 54 17838
refl 17834
law 17840
subst 17836 17759 4679 17839 17841
+ 17826 0
= 17843 17785
spec 26 0 378
spec 25 20 17845
spec 17844 54 17846
subst 17828 17834 17829 17842 17847
subst 17828 17829 17820 17833 17848
s 45
= 0 17827
+ 45 1
s 17852
+ 17826 1
s 17854
= 17855 173
add0 45
law 17857
refl 17853
law 17859
subst 17856 17852 45 17858 17860
addS 45 1
law 17862
subst 17828 17853 17850 17861 17863
refl 17825
law 17865
subst 17851 17825 17850 17864 17866
= 17822 173
spec 17837 0 17838
refl 17821
law 17870
subst 17868 28 45 17869 17871
subst 17824 17850 17825 17867 17872
subst 17824 17825 17820 17849 17873
subst 17823 17821 17820 17874 17871
+ 4680 8
= 17876 0
+ 54 124
= 17878 213
refl 17752
law 17880
subst 17879 28 45 17869 17881
= 17517 17491
spec 17525 20 17526
spec 17883 0 17884
subst 17877 17752 17820 17882 17885
= 17812 16
= 0 17531
= 17531 0
= 17536 173
refl 17762
law 17891
subst 17890 5213 20 5215 17892
addS 20 1
law 17894
subst 17889 17762 148 17893 17895
refl 17759
law 17897
subst 17888 17759 148 17896 17898
subst 1090 17759 4679 17839 17899
refl 149
law 17901
subst 17887 148 4679 17900 17902
subst 17819 17751 17820 17886 17903
subst 17819 17820 17821 17875 17904
subst 17813 28 8 17818 17905
mp 150 17811 17906
intro 17907
mp 16584 378 17908
intro 17909
gen 17910
mp 96 378 17911
intro 17912
dne 17913
intro 17914
gen 17915
gen 17916
mp 156 17810 17917
intro 17918
* 224 101
+ 17920 0
= 17921 135
imp 17922 83
all 17923
imp 17924 83
* 223 116
+ 17926 0
= 17927 17920
imp 17928 83
all 17929
imp 17930 83
* 8 101
+ 17932 16211
+ 17920 17933
= 17934 135
spec 17929 17933 378
* 20 116
+ 17937 64
+ 17926 17938
= 17939 16737
+ 224 8
= 0 7704
refl 17941
law 17943
subst 17942 17941 116 378 17944
subst 16706 116 17941 17945 16708
* 7704 8
+ 17937 17947
+ 17926 17948
* 7704 0
= 17949 17950
= 0 8529
refl 102
law 17953
subst 17952 102 20 378 17954
subst 330 20 102 17955 17479
= 17949 0
* 101 224
+ 17932 17958
+ 16766 17959
+ 64 17960
* 17941 102
* 7704 8529
= 0 17963
= 17963 0
+ 8 224
* 17966 17394
+ 20 223
+ 8 116
* 17968 17969
= 17970 0
+ 64 17932
+ 16766 17958
+ 17972 17973
* 8 20
+ 17975 17937
* 116 223
+ 17175 17977
+ 17976 17978
= 17979 0
+ 17932 17973
+ 64 17981
+ 17937 17978
+ 17975 17983
+ 17975 0
= 17984 17985
+ 17937 17213
+ 17937 0
+ 17175 17988
= 17987 17989
+ 17958 11
+ 17958 0
+ 8 17992
= 17991 17993
all 17994
spec 37 17932 378
spec 17995 16766 17996
spec 17990 17958 17997
refl 17982
law 17999
subst 17986 17981 17960 17998 18000
+ 17976 0
+ 17975 17988
= 18002 18003
* 20 101
+ 18005 8
+ 18006 0
+ 18005 11
= 18007 18008
all 18009
spec 26 64 378
spec 18010 17932 18011
spec 18004 17973 18012
subst 17980 17982 17961 18001 18013
* 8 17394
* 224 17394
+ 18015 18016
* 20 17969
* 223 17969
+ 18018 18019
= 18020 0
+ 17972 18016
+ 17976 18019
= 18023 18002
= 18019 0
+ 231 17920
+ 16275 17926
= 18027 0
+ 16766 17920
+ 17175 17926
= 18030 17213
spec 17225 101 17226
refl 18029
law 18033
subst 18031 17920 17958 18032 18034
+ 0 17926
= 18027 18036
refl 18026
law 18038
subst 18037 231 16766 17227 18039
subst 18028 18029 17973 18035 18040
* 223 11
+ 16275 229
= 18042 18043
* 371 11
+ 16297 17215
= 18045 18046
all 18047
spec 74 224 378
spec 18048 0 18049
spec 18044 101 18050
subst 18025 18026 17973 18041 18051
refl 18022
law 18053
subst 18024 18016 17973 18052 18054
+ 0 18019
= 18020 18056
= 18018 0
+ 59 17932
+ 69 17937
+ 0 17937
= 18060 18061
* 0 20
= 70 18063
spec 66 8 378
spec 18064 0 18065
refl 18059
law 18067
subst 18062 59 64 18066 18068
* 101 11
+ 137 317
= 18070 18071
all 18072
spec 74 8 378
spec 18073 0 18074
spec 72 101 18075
subst 18058 18059 17972 18069 18076
refl 18017
law 18078
subst 18057 18015 17972 18077 18079
subst 18021 18022 17974 18055 18080
* 17968 0
+ 70 229
= 18082 18083
* 124 0
+ 317 59
= 18085 18086
all 18087
spec 80 8 378
spec 18088 224 18089
spec 18084 17394 18090
subst 17971 18017 17974 18081 18091
subst 17971 17974 17961 18014 18092
* 17966 102
* 17968 8529
= 18095 18082
refl 18094
law 18097
subst 18096 102 17394 17496 18098
* 0 8529
= 17963 18100
+ 0 223
= 4051 18102
spec 18 224 378
spec 18103 8 18104
refl 17962
law 18106
subst 18101 17941 17966 18105 18107
subst 17965 18094 17967 18099 18108
subst 17965 17967 17961 18093 18109
subst 17964 17962 17961 18110 18107
+ 16766 17932
+ 64 18112
+ 17958 18113
+ 17175 17937
+ 17975 18115
+ 17977 18116
= 18117 0
+ 17958 18112
+ 64 18119
+ 17977 18115
+ 17975 18121
= 18122 17985
= 18121 0
+ 17958 17932
+ 16766 18125
+ 17977 17937
+ 17175 18127
= 18128 17213
+ 17977 0
+ 0 17977
= 18130 18131
spec 18 17958 378
spec 18132 17932 18133
refl 18126
law 18135
subst 18129 18125 17959 18134 18136
+ 17977 17213
+ 17175 18130
= 18138 18139
* 224 371
+ 18141 11
+ 18141 0
+ 8 18143
= 18142 18144
all 18145
spec 37 17958 378
spec 18146 16766 18147
spec 18140 17932 18148
subst 18124 18126 17960 18137 18149
refl 18120
law 18151
subst 18123 18119 17960 18150 18152
+ 17977 17985
+ 17975 18130
= 18154 18155
spec 18146 64 18147
spec 18156 18112 18157
subst 18118 18120 17961 18153 18158
* 17941 0
+ 17932 18160
+ 17958 18161
+ 17977 17948
= 18163 18130
= 17948 0
+ 64 16766
+ 17932 18166
+ 17975 17175
+ 17937 18168
= 18169 0
+ 17932 16766
+ 64 18171
+ 17937 17175
+ 17975 18173
= 18174 17985
= 17988 18061
spec 18 17932 378
spec 18176 16766 18177
refl 18172
law 18179
subst 18175 18171 18112 18178 18180
+ 17937 17985
= 18182 18003
spec 17995 64 17996
spec 18183 16766 18184
subst 18170 18172 18113 18181 18185
= 17948 17988
= 17947 0
* 17966 0
* 17968 8
= 18190 0
+ 59 231
+ 69 16275
= 18193 0
+ 64 231
+ 17975 16275
= 18196 17985
refl 18195
law 18198
subst 18197 231 16766 17227 18199
+ 0 16275
= 18193 18201
refl 18192
law 18203
subst 18202 59 64 18066 18204
subst 18194 18195 18166 18200 18205
spec 18084 0 18090
subst 18191 18192 18166 18206 18207
= 17947 64
refl 18160
law 18210
subst 18209 17941 17966 18105 18211
subst 18188 18189 18166 18208 18212
refl 18161
law 18214
subst 18187 18160 18166 18213 18215
subst 18165 18167 18113 18186 18216
refl 18162
law 18218
subst 18164 18161 18113 18217 18219
+ 0 17948
= 17949 18221
+ 17920 18161
refl 18223
law 18224
subst 18222 17920 17958 18032 18225
subst 17957 18162 18114 18220 18226
subst 17957 18114 17961 18159 18227
subst 17957 17961 17962 18111 18228
subst 17951 102 20 17956 18229
subst 17940 17941 116 17946 18230
mp 17935 17936 18231
intro 18232
mp 17931 378 18233
intro 18234
gen 18235
mp 105 378 18236
intro 18237
dne 18238
mp 17925 378 18239
intro 18240
gen 18241
mp 120 378 18242
intro 18243
dne 18244
intro 18245
intro 18246
gen 18247
gen 18248
gen 18249
gen 18250
mp 147 17919 18251
intro 18252
+ 492 0
= 18254 122
imp 18255 83
all 18256
imp 18257 83
= 8384 492
imp 18259 83
all 18260
imp 18261 83
+ 492 11
= 18263 122
spec 18260 11 378
+ 421 21
= 18266 17394
+ 7704 0
= 18266 18268
= 18266 0
+ 101 224
+ 8 18271
+ 0 18272
+ 17941 102
+ 7704 8529
= 0 18275
= 18275 0
+ 17966 17394
+ 17968 17969
= 18279 0
+ 0 18271
+ 8 18281
spec 17787 0 17788
spec 35 18271 18283
+ 224 17394
+ 8 18285
+ 223 17969
+ 20 18287
= 18288 28
= 18287 0
+ 0 492
+ 8 421
= 18292 11
spec 18103 101 18104
refl 18291
law 18295
subst 18293 492 18271 18294 18296
+ 371 11
+ 8 3391
= 18298 18299
all 18300
spec 37 224 378
spec 18301 0 18302
spec 17293 101 18303
subst 18290 18291 18281 18297 18304
refl 18286
law 18306
subst 18289 18285 18281 18305 18307
+ 17968 0
+ 20 4051
= 18309 18310
+ 124 0
= 18312 17784
all 18313
spec 26 8 378
spec 18314 224 18315
spec 18311 17394 18316
subst 18280 18286 18282 18308 18317
subst 18280 18282 18273 18284 18318
+ 17966 102
+ 17968 8529
= 18321 18309
refl 18320
law 18323
subst 18322 102 17394 17496 18324
+ 0 8529
= 18275 18326
refl 18274
law 18328
subst 18327 17941 17966 18105 18329
subst 18277 18320 18278 18325 18330
subst 18277 18278 18273 18319 18331
subst 18276 18274 18273 18332 18329
+ 18271 16
+ 358 17388
= 18335 0
+ 0 17966
+ 101 18337
+ 8 17968
+ 116 18339
= 18340 0
+ 101 17966
+ 0 18342
+ 116 17968
+ 8 18344
= 18345 11
+ 116 28
+ 20 117
= 18347 18348
spec 17506 8 17507
spec 18349 224 18350
refl 18343
law 18352
subst 18346 18342 18272 18351 18353
+ 116 11
+ 8 117
= 18355 18356
spec 17506 0 17507
spec 18357 17966 18358
subst 18341 18343 18273 18354 18359
+ 224 16
+ 101 18361
+ 223 17388
+ 116 18363
= 18364 117
= 18363 0
+ 0 17941
+ 8 7704
= 18368 11
refl 18367
law 18370
subst 18369 17941 17966 18105 18371
spec 17293 8 18303
subst 18366 18367 18337 18372 18373
refl 18362
law 18375
subst 18365 18361 18337 18374 18376
+ 116 4051
= 490 18378
+ 17941 0
= 18380 17503
all 18381
spec 26 101 378
spec 18382 224 18383
spec 18379 16 18384
subst 18336 18362 18338 18377 18385
subst 18336 18338 18273 18360 18386
+ 18271 11
+ 358 21
= 18389 490
refl 18388
law 18391
subst 18390 11 16 17747 18392
+ 0 21
= 18266 18394
refl 18263
law 18396
subst 18395 492 18271 18294 18397
subst 18270 18388 18334 18393 18398
subst 18270 18334 18273 18387 18399
subst 18270 18273 18274 18333 18400
subst 18269 102 20 17956 18401
subst 18267 17941 116 17946 18402
mp 18264 18265 18403
intro 18404
mp 18262 378 18405
intro 18406
gen 18407
mp 105 378 18408
intro 18409
dne 18410
mp 18258 378 18411
intro 18412
gen 18413
mp 120 378 18414
intro 18415
dne 18416
intro 18417
intro 18418
gen 18419
gen 18420
gen 18421
gen 18422
mp 134 18253 18423
intro 18424
= 117 20
imp 18426 83
all 18427
imp 18428 83
= 18355 20
spec 9299 11 378
+ 224 21
= 18432 0
= 18432 16
= 0 116
= 0 9302
refl 8529
law 18437
subst 18436 8529 101 378 18438
refl 101
law 18440
subst 18435 101 8529 18439 18441
+ 0 17969
+ 8529 0
+ 9302 8
= 0 18445
= 18445 0
+ 17969 0
+ 20 224
+ 18449 8
= 18450 0
+ 8 16694
spec 35 116 18283
+ 20 17941
= 18454 28
spec 17194 0 17195
refl 18356
law 18457
subst 18455 117 16694 18456 18458
+ 18449 0
+ 20 3244
= 18460 18461
spec 18314 116 18315
spec 18462 0 18463
subst 18451 18356 18452 18459 18464
subst 18451 18452 18443 18453 18465
= 18445 16
spec 17194 8 17195
refl 18444
law 18469
subst 18467 8529 17969 18468 18470
subst 18447 18448 18443 18466 18471
subst 18446 18444 18443 18472 18470
+ 116 16
+ 224 17388
= 18475 0
+ 8 9302
= 18477 11
refl 18326
law 18479
subst 18478 8529 17969 18468 18480
spec 17294 0 17295
spec 17505 8 18482
subst 18476 18326 18443 18481 18483
= 18432 3244
refl 18355
law 18486
subst 18485 11 16 17747 18487
subst 18433 18474 18443 18484 18488
subst 18433 18443 18444 18473 18489
subst 18434 8529 101 18442 18490
subst 18433 102 20 17956 18491
mp 18430 18431 18492
intro 18493
mp 9301 378 18494
intro 18495
gen 18496
mp 105 378 18497
intro 18498
dne 18499
mp 18429 378 18500
intro 18501
gen 18502
mp 105 378 18503
intro 18504
dne 18505
intro 18506
intro 18507
gen 18508
gen 18509
gen 18510
mp 115 18425 18511
intro 18512
= 4525 0
spec 95 1 378
= 5213 0
subst 18516 8 0 378 4527
mp 18514 18515 18517
intro 18518
intro 18519
gen 18520
gen 18521
mp 100 18513 18522
intro 18523
spec 89 0 378
mp 6 18525 17351
intro 18526
gen 18527
mp 92 18524 18528
intro 18529
spec 84 1 378
mp 3 18531 3472
intro 18532
gen 18533
mp 87 18530 18534
intro 18535
* 205 8
= 18537 0
* 0 21
* 8 205
= 18540 0
+ 18063 64
+ 17932 17975
= 18543 0
+ 70 64
+ 137 17975
= 18546 17157
spec 66 0 378
spec 65 8 18548
refl 18545
law 18550
subst 18547 64 59 18549 18551
+ 0 17975
= 18543 18553
spec 65 20 18548
refl 18542
law 18556
subst 18554 18063 70 18555 18557
subst 18544 18545 77 18552 18558
* 8 102
+ 17932 59
= 18560 18561
spec 74 0 378
spec 73 20 18563
spec 18562 8 18564
subst 18541 18542 77 18559 18565
* 205 0
* 0 205
= 18567 18568
spec 66 21 378
spec 18569 0 18570
subst 18538 18539 77 18566 18571
gen 18572
gen 18573
gen 18574
mp 81 18536 18575
intro 18576
* 20 17716
* 20 173
+ 69 18579
= 18578 18580
imp 72 18581
all 18582
* 8 2
* 8 1
+ 59 18585
= 18584 18586
ind 72
* 20 4525
= 18589 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 18593 18594
* 20 1
= 0 18596
mul0 8
law 18598
refl 18585
law 18600
subst 18597 18585 1 18599 18601
refl 18592
law 18603
subst 18595 1 18585 18602 18604
= 0 18593
add0 59
law 18607
subst 18606 18592 59 18608 18604
subst 18591 18592 18586 18605 18609
= 18589 70
refl 18584
law 18612
subst 18611 2 0 3472 18613
subst 18590 59 18586 18610 18614
mp 18587 18588 18615
* 101 17730
= 18617 0
* 20 12
s 21
* 101 18620
= 18621 0
+ 68 20
* 101 21
+ 18624 101
= 18625 0
+ 71 20
* 101 20
+ 18628 137
+ 18629 101
= 18630 0
+ 70 20
+ 69 18632
+ 137 101
+ 18628 18634
+ 18628 0
= 18635 18636
* 101 9
= 0 18638
mulS 20 0
law 18640
refl 18579
law 18642
subst 18639 18579 18632 18641 18643
refl 18633
law 18645
subst 18637 18632 18579 18644 18646
+ 18629 0
+ 18628 17157
= 18648 18649
+ 279 8
+ 18651 0
+ 279 11
= 18652 18653
all 18654
spec 26 69 378
spec 18655 70 18656
spec 18650 20 18657
subst 18631 18633 18580 18647 18658
= 18625 17394
refl 18623
law 18661
subst 18660 68 71 378 18662
subst 18626 18627 18580 18659 18663
mulS 20 11
law 18665
subst 18622 18623 18580 18664 18666
= 18617 317
addS 8 0
law 18669
refl 18578
law 18671
subst 18668 17716 12 18670 18672
subst 18618 18619 18580 18667 18673
intro 18674
gen 18675
mp 18583 18616 18676
gen 18677
gen 18678
mp 75 18577 18679
intro 18680
* 8 173
* 173 8
= 18682 18683
imp 65 18684
all 18685
* 0 1
= 18687 51
ind 65
= 18585 0
= 0 533
refl 51
law 18692
subst 18691 51 1 3349 18693
mul0 0
law 18695
subst 18690 1 51 18694 18696
mp 18688 18689 18697
* 20 9
= 18699 0
+ 59 8
+ 69 20
= 18702 0
+ 64 8
* 9 20
= 0 18705
spec 62 0 378
spec 61 8 18707
refl 18683
law 18709
subst 18706 18683 18704 18708 18710
= 18702 45
refl 18701
law 18713
subst 18712 59 64 378 18714
subst 18703 18704 18683 18711 18715
mulS 8 0
law 18717
subst 18700 18701 18683 18716 18718
intro 18719
gen 18720
mp 18686 18698 18721
gen 18722
mp 67 18681 18723
intro 18724
* 9 173
+ 18682 173
= 18726 18727
imp 61 18728
all 18729
* 173 1
+ 18687 1
= 18731 18732
ind 61
* 9 1
= 18735 0
+ 18585 1
= 0 18737
add0 18687
law 18739
refl 18732
law 18741
subst 18738 18732 18687 18740 18742
= 0 18585
refl 18687
law 18745
subst 18744 18687 1 18696 18746
subst 5655 18687 18732 18743 18747
mul0 173
law 18749
subst 18736 1 18732 18748 18750
mp 18733 18734 18751
* 148 9
= 18753 0
+ 58 9
+ 16597 148
= 18756 0
+ 60 9
+ 69 8
+ 18759 148
= 18760 0
+ 60 8
s 18762
+ 18759 20
s 18764
= 18765 0
+ 18701 0
s 18767
+ 18702 8
s 18769
= 18770 0
+ 18701 173
+ 18702 9
= 18773 17718
= 0 18699
refl 18682
law 18776
subst 18775 18682 18701 18718 18777
refl 18772
law 18779
subst 18774 18701 18682 18778 18780
= 0 18773
addS 18701 0
law 18783
subst 18782 18772 18768 18784 18780
subst 18771 18772 18727 18781 18785
= 18765 173
+ 18759 0
+ 18594 8
= 18788 18789
+ 18628 8
+ 18791 0
+ 18636 8
= 18792 18793
all 18794
spec 32 59 378
spec 18795 0 18796
spec 18790 8 18797
refl 18763
law 18799
subst 18787 18762 18767 18798 18800
subst 18766 18768 18727 18786 18801
addS 60 8
law 18803
subst 18761 18763 18727 18802 18804
= 18756 17722
refl 18755
law 18807
subst 18806 58 60 378 18808
subst 18757 18758 18727 18805 18809
mulS 9 0
law 18811
subst 18754 18755 18727 18810 18812
intro 18813
gen 18814
mp 18730 18752 18815
gen 18816
mp 63 18725 18817
intro 18818
* 54 173
= 18820 173
imp 56 18821
all 18822
* 54 1
= 18824 1
ind 56
mul0 54
law 18827
mp 18825 18826 18828
* 54 9
= 18830 0
+ 505 54
= 18832 0
s 1045
+ 505 1
s 18835
= 18836 0
s 55
s 505
= 18839 173
refl 18838
law 18841
subst 18840 55 0 378 18842
= 18836 173
add0 55
law 18845
refl 18834
law 18847
subst 18844 1045 55 18846 18848
subst 18837 18838 173 18843 18849
addS 55 1
law 18851
subst 18833 18834 173 18850 18852
mulS 54 0
law 18854
subst 18831 1048 173 18853 18855
intro 18856
gen 18857
mp 18823 18829 18858
mp 57 18819 18859
intro 18860
* 1 173
= 18862 1
imp 52 18863
all 18864
* 1 1
= 18866 1
ind 52
mul0 1
law 18869
mp 18867 18868 18870
* 1 9
= 18872 0
+ 533 1
= 18874 0
add0 51
law 18876
subst 18875 51 1 378 18877
mulS 1 0
law 18879
subst 18873 1562 1 18878 18880
intro 18881
gen 18882
mp 18865 18871 18883
mp 53 18861 18884
intro 18885
= 102 28
imp 18887 16220
= 117 11
imp 18889 4507
all 18890
spec 43 20 378
spec 18891 8 18892
spec 18888 0 18893
= 124 0
= 17826 0
spec 17 8 17366
subst 18896 16 11 18897 378
subst 18895 45 11 18898 17869
mp 39 18894 18899
intro 18900
gen 18901
gen 18902
gen 18903
mp 50 18886 18904
intro 18905
+ 20 173
= 18907 17716
imp 18908 40
imp 41 18909
all 18910
= 4525 2
imp 18912 93
ind 41
subst 18516 2 0 3472 378
subst 204 4525 0 18915 17737
intro 18916
mp 18913 18914 18917
= 17821 12
inj 28 11
law 18920
+ 101 9
= 18922 0
subst 18923 17716 12 18670 378
= 0 18922
addS 20 0
law 18926
refl 18907
law 18928
subst 18925 18907 17821 18927 18929
subst 17824 18907 12 18924 18930
mp 18919 18921 18931
mp 39 378 18932
intro 18933
intro 18934
gen 18935
mp 18911 18918 18936
gen 18937
gen 18938
mp 44 18906 18939
intro 18940
+ 101 21
= 18942 0
+ 205 8
= 18944 0
+ 17388 0
+ 17389 0
+ 20 102
= 18947 18948
spec 18314 20 18315
spec 18949 0 18950
= 18944 16
spec 17837 8 17838
refl 22
law 18954
subst 18952 21 17388 18953 18955
subst 18945 18946 34 18951 18956
= 0 18944
+ 205 0
+ 101 28
= 18959 18960
= 18444 18355
all 18962
spec 26 20 378
spec 18963 8 18964
spec 18961 0 18965
subst 18958 22 23 18966 18955
subst 18943 22 34 18957 18967
gen 18968
gen 18969
gen 18970
mp 38 18941 18971
intro 18972
+ 20 16
+ 124 20
= 0 18975
spec 18963 0 18964
spec 18313 8 18977
refl 29
law 18979
subst 18976 29 18974 18978 18980
= 18942 102
refl 23
law 18983
subst 18982 11 16 17747 18984
subst 18943 18974 29 18981 18985
subst 18945 23 29 18986 18966
gen 18987
gen 18988
gen 18989
mp 33 18973 18990
intro 18991
+ 21 173
+ 20 17716
= 18993 18994
imp 24 18995
all 18996
+ 11 1
+ 8 2
= 18998 18999
ind 24
+ 21 1
= 19002 0
= 21 28
= 0 4525
refl 2
law 19006
subst 19005 2 0 3472 19007
refl 11
law 19009
subst 19004 0 2 19008 19010
add0 11
law 19012
subst 19003 11 18999 19011 19013
mp 19000 19001 19014
+ 205 9
= 19016 0
s 22
s 18944
= 19019 0
s 23
s 18942
= 19022 0
+ 20 12
+ 101 18620
= 19025 102
= 0 17730
subst 19027 17716 12 18670 17794
refl 19024
law 19029
subst 19026 12 17716 19028 19030
= 0 19025
addS 20 11
law 19033
subst 19032 19024 19021 19034 19030
subst 19023 19024 18994 19031 19035
= 19019 173
refl 19018
law 19038
subst 19037 22 23 378 19039
subst 19020 19021 18994 19036 19040
addS 21 0
law 19042
subst 19017 19018 18994 19041 19043
intro 19044
gen 19045
mp 18997 19015 19046
gen 19047
gen 19048
mp 27 18992 19049
intro 19050
+ 173 8
= 17716 19052
imp 17 19053
all 19054
= 2 5
ind 17
= 0 4519
refl 5
law 19059
subst 19058 5 0 17351 19060
subst 18514 0 5 19061 3472
mp 19056 19057 19062
= 18620 0
s 16
+ 9 20
= 0 19066
spec 14 0 378
spec 13 8 19068
refl 19052
law 19070
subst 19067 19052 19065 19069 19071
= 18620 173
refl 12
law 19074
subst 19073 11 16 378 19075
subst 19064 19065 19052 19072 19076
subst 17731 12 19052 19077 18670
intro 19078
gen 19079
mp 19055 19063 19080
gen 19081
mp 19 19051 19082
intro 19083
+ 9 173
s 17716
= 19085 19086
imp 13 19087
all 19088
+ 173 1
= 19090 17371
ind 13
+ 9 1
= 19093 0
subst 17671 0 2 19008 17693
add0 173
law 19096
subst 19094 173 17371 19095 19097
mp 19091 19092 19098
+ 148 9
= 19100 0
s 10
s 17732
= 19103 0
s 12
s 18620
= 19106 173
refl 19105
law 19108
subst 19107 12 17716 19028 19109
= 19103 173
refl 19102
law 19112
subst 19111 10 12 378 19113
subst 19104 19105 19086 19110 19114
addS 9 0
law 19116
subst 19101 19102 19086 19115 19117
intro 19118
gen 19119
mp 19089 19099 19120
gen 19121
mp 15 19084 19122
intro 19123
+ 1 173
= 19125 173
imp 6 19126
all 19127
ind 6
mp 1283 19129 3248
+ 1 9
= 19131 0
s 5
s 4519
= 19134 173
refl 19133
law 19136
subst 19135 5 0 378 19137
addS 1 0
law 19139
subst 19132 19133 173 19138 19140
intro 19141
gen 19142
mp 19128 19130 19143
mp 7 19124 19144
intro 19145
gen 3472
mp 4 19146 19147"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n1) → False)) → False) → (((n3 + n4) = n0) → (((n3 + n5) = n1) → (((((n0 = 0) → (n7 = (n4 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n7) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n8 = (n5 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((n1 * n9) + n8) = (n5 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n0 + n9) = (n7 + n1)) → False)) → False) → ((n0 + n6) = (n7 + n1))) → ((((∀ n9 : Nat, ((((n7 + n1) + n9) = n0) → False)) → False) → (n6 = 0)) → False)) → False) → (n8 = n6)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n1)) → (((n3 + n4) = n0) → (((n3 + n5) = n1) → ((((n0 = 0) → (n7 = (n4 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n7) = (n4 + n2)))))) → ((((n1 = 0) → (n8 = (n5 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) ∧ (∃ n9 : Nat, (((n1 * n9) + n8) = (n5 + n2)))))) → ((((∃ n9 : Nat, ((n0 + n9) = (n7 + n1))) → ((n0 + n6) = (n7 + n1))) ∧ ((∃ n9 : Nat, (((n7 + n1) + n9) = n0)) → (n6 = 0))) → (n8 = n6)))))))))))))))))) :=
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
