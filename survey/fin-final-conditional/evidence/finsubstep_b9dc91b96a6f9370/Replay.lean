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
  peanis_table% "v n9
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n10
= 11 12
imp 13 6
all 14
imp 15 6
z
= 0 17
v n6
= 19 10
imp 18 20
s 17
+ 22 2
= 23 12
imp 24 6
all 25
imp 26 6
v n7
s 28
+ 29 2
= 30 12
imp 31 6
all 32
imp 33 6
* 12 2
+ 35 28
= 36 1
imp 37 6
all 38
imp 39 6
imp 40 6
imp 34 41
imp 42 6
imp 27 43
imp 44 6
imp 21 45
imp 46 6
v n5
+ 4 48
= 49 0
v n4
+ 19 51
= 52 0
v n3
+ 4 54
= 55 28
+ 28 2
= 57 4
imp 58 6
all 59
imp 60 6
v n2
+ 19 62
= 63 28
imp 61 64
+ 4 2
= 66 28
imp 67 6
all 68
imp 69 6
= 62 17
imp 70 71
imp 72 6
imp 65 73
imp 74 6
v n1
+ 48 28
= 76 77
imp 18 78
s 62
+ 80 2
= 81 12
imp 82 6
all 83
imp 84 6
+ 35 62
+ 19 4
= 86 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 27 94
imp 95 6
imp 79 96
imp 97 6
+ 51 28
= 2 99
imp 18 100
s 76
+ 102 2
= 103 12
imp 104 6
all 105
imp 106 6
+ 35 76
+ 48 4
= 108 109
imp 110 6
all 111
imp 112 6
imp 113 6
imp 107 114
imp 115 6
imp 27 116
imp 117 6
imp 101 118
imp 119 6
= 103 62
imp 121 6
all 122
imp 123 6
imp 120 124
imp 98 125
imp 75 126
imp 56 127
imp 53 128
imp 50 129
imp 47 130
imp 16 131
imp 9 132
all 133
all 134
all 135
all 136
all 137
all 138
all 139
all 140
all 141
all 142"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
= 104 8
= 20 0
+ 104 20
= 208 11
imp 207 209
imp 206 210
all 211
all 212
all 213
all 214
+ 54 0
= 176 216
all 217
* 1 20
+ 219 0
= 8 220
imp 96 221
all 222
all 223
all 224
v n6
v n5
+ 226 227
= 228 20
+ 119 104
= 230 8
* 226 0
+ 232 119
* 227 0
+ 234 104
+ 233 235
+ 73 8
= 236 237
imp 231 238
imp 229 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
= 216 8
imp 248 86
all 249
imp 250 86
imp 251 180
all 252
s 119
+ 254 0
s 227
= 255 256
imp 257 86
all 258
imp 259 86
* 254 8
+ 261 104
= 262 227
* 254 0
+ 264 20
= 265 227
imp 266 187
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 104
+ 276 0
= 277 227
imp 278 86
all 279
imp 280 86
* 119 104
+ 282 20
= 283 227
imp 284 86
imp 281 285
imp 286 86
= 10 227
imp 288 86
all 289
imp 290 86
* 119 8
+ 292 0
= 293 227
imp 294 86
imp 291 295
imp 296 86
imp 207 86
imp 206 298
imp 299 86
imp 297 300
imp 287 301
all 302
all 303
all 304
all 305
all 306
all 307
= 20 1
= 8 104
imp 309 310
= 216 104
imp 312 86
all 313
imp 314 86
= 152 104
imp 316 86
all 317
imp 318 86
* 104 0
+ 320 20
= 321 119
imp 322 86
all 323
imp 324 86
imp 325 86
imp 319 326
imp 327 86
imp 315 328
imp 329 86
imp 311 330
imp 331 86
= 0 104
imp 309 333
= 10 104
imp 335 86
all 336
imp 337 86
+ 320 8
= 339 119
imp 340 86
all 341
imp 342 86
imp 343 86
imp 338 344
imp 345 86
imp 315 346
imp 347 86
imp 334 348
imp 349 86
imp 350 96
imp 332 351
all 352
all 353
all 354
all 355
imp 169 86
imp 357 187
all 358
all 359
v n8
s 361
= 226 362
+ 226 20
v n7
= 364 365
= 0 20
+ 361 104
= 368 365
v n9
s 370
= 0 371
+ 370 119
= 373 361
+ 0 104
= 375 361
= 20 119
imp 310 319
imp 377 378
imp 376 379
imp 374 380
imp 372 381
= 0 9
+ 8 227
= 384 370
+ 0 119
= 386 370
= 104 227
= 277 119
imp 389 86
all 390
imp 391 86
imp 377 392
imp 388 393
imp 387 394
imp 385 395
imp 383 396
all 397
+ 8 20
v n10
= 399 400
+ 0 227
= 402 400
= 119 20
= 255 227
imp 405 86
all 406
imp 407 86
imp 388 408
imp 404 409
imp 403 410
imp 401 411
imp 383 412
all 413
all 414
= 399 104
+ 0 226
= 417 104
= 227 20
= 119 226
+ 256 0
= 421 226
imp 422 86
all 423
imp 424 86
imp 420 425
imp 419 426
imp 418 427
imp 416 428
imp 383 429
all 430
all 431
all 432
= 386 104
= 226 20
= 227 119
s 226
+ 437 0
= 438 365
imp 439 86
all 440
imp 441 86
imp 436 442
imp 435 443
imp 434 444
imp 416 445
imp 383 446
all 447
all 448
all 449
all 450
= 226 119
s 365
+ 453 0
= 454 226
imp 455 86
all 456
imp 457 86
imp 452 458
imp 419 459
imp 434 460
imp 416 461
imp 383 462
all 463
all 464
all 465
all 466
all 467
all 468
+ 226 0
= 470 365
imp 471 86
all 472
imp 473 86
imp 474 86
+ 365 0
= 476 8
imp 477 86
all 478
imp 479 86
imp 480 86
= 10 365
imp 482 86
all 483
imp 484 86
imp 481 485
hyp
spec 204 227 487
spec 486 226 488
+ 20 104
+ 8 490
+ 491 119
+ 492 226
+ 493 227
+ 494 365
s 495
+ 496 0
= 497 495
imp 498 86
all 499
imp 500 86
+ 0 399
+ 502 104
+ 503 227
+ 504 119
+ 505 226
spec 164 506 487
+ 151 119
+ 508 384
+ 509 104
+ 510 365
+ 511 226
+ 512 0
= 513 495
imp 514 86
all 515
imp 516 86
= 497 512
imp 518 86
all 519
imp 520 86
+ 104 119
+ 20 522
+ 523 227
+ 524 365
+ 525 226
+ 526 361
s 527
+ 528 0
+ 276 227
+ 20 226
+ 530 531
+ 532 119
+ 533 361
+ 534 365
= 529 535
imp 536 86
all 537
imp 538 86
+ 535 0
= 540 8
imp 541 86
all 542
imp 543 86
= 529 8
imp 545 86
all 546
imp 547 86
imp 544 548
imp 539 549
+ 119 227
+ 104 551
+ 552 226
+ 553 361
+ 554 365
+ 555 370
s 556
+ 557 0
= 558 20
imp 559 86
all 560
imp 561 86
= 558 8
imp 563 86
all 564
imp 565 86
imp 100 566
imp 562 567
all 568
+ 9 104
+ 570 386
+ 571 20
+ 572 226
+ 573 227
s 506
spec 117 575 487
spec 569 574 576
spec 550 506 577
+ 575 1
= 579 574
spec 519 1 487
+ 496 1
= 582 0
* 54 8
* 54 20
* 54 104
* 54 119
* 54 227
* 54 226
+ 589 54
+ 588 590
+ 587 591
+ 586 592
+ 585 593
+ 584 594
+ 58 595
= 0 512
= 512 0
* 1 227
+ 599 590
+ 587 600
+ 586 601
+ 585 602
+ 584 603
+ 58 604
* 1 8
* 1 104
* 1 119
* 1 226
+ 609 1
+ 588 610
+ 608 611
+ 607 612
+ 219 613
+ 606 614
+ 51 615
+ 605 616
+ 604 615
= 618 595
+ 54 1
= 620 54
* 54 365
+ 622 54
+ 609 623
+ 588 624
+ 587 625
+ 586 626
+ 585 627
* 1 365
+ 629 1
+ 589 630
+ 599 631
+ 608 632
+ 607 633
+ 219 634
+ 628 635
+ 589 623
+ 588 637
+ 587 638
+ 586 639
+ 585 640
= 636 641
+ 58 628
+ 51 635
+ 643 644
+ 58 641
= 645 646
imp 642 647
imp 621 648
* 54 361
+ 650 54
+ 629 651
+ 589 652
+ 588 653
+ 587 654
+ 586 655
* 1 361
+ 657 1
+ 622 658
+ 609 659
+ 599 660
+ 608 661
+ 607 662
+ 656 663
= 664 8
+ 58 656
+ 51 663
+ 666 667
+ 58 8
= 668 669
imp 665 670
imp 621 671
all 672
= 620 20
* 54 370
+ 675 54
+ 657 676
+ 622 677
+ 589 678
+ 588 679
+ 587 680
* 1 370
+ 682 1
+ 650 683
+ 629 684
+ 609 685
+ 599 686
+ 608 687
+ 681 688
= 689 8
+ 58 681
+ 51 688
+ 691 692
= 693 237
imp 690 694
imp 674 695
all 696
all 697
* 54 400
+ 699 54
+ 682 700
+ 650 701
+ 622 702
+ 589 703
+ 588 704
+ 705 104
= 706 8
+ 58 705
+ 51 104
+ 708 709
= 710 237
imp 707 711
imp 674 712
all 713
all 714
all 715
+ 58 119
+ 717 709
= 718 237
imp 231 719
imp 674 720
all 721
all 722
all 723
all 724
+ 54 227
= 726 20
+ 717 235
= 728 237
imp 231 729
imp 727 730
all 731
all 732
all 733
all 734
all 735
spec 246 54 487
spec 736 1 737
spec 725 604 738
spec 716 615 739
spec 698 54 740
spec 673 595 741
spec 649 0 742
spec 3 54 487
mp 621 743 744
+ 603 614
= 746 594
+ 627 634
= 748 640
+ 58 627
+ 51 634
+ 750 751
+ 58 640
= 752 753
imp 749 754
imp 621 755
+ 655 662
= 757 8
+ 58 655
+ 51 662
+ 759 760
= 761 669
imp 758 762
imp 621 763
all 764
+ 680 687
= 766 8
+ 58 680
+ 51 687
+ 768 769
= 770 237
imp 767 771
imp 674 772
all 773
all 774
+ 704 104
= 776 8
+ 58 704
+ 778 709
= 779 237
imp 777 780
imp 674 781
all 782
all 783
all 784
spec 725 603 738
spec 785 614 786
spec 775 54 787
spec 765 594 788
spec 756 8 789
mp 621 790 744
+ 602 613
= 792 593
+ 626 633
= 794 639
+ 58 626
+ 51 633
+ 796 797
+ 58 639
= 798 799
imp 795 800
imp 621 801
+ 654 661
= 803 8
+ 58 654
+ 51 661
+ 805 806
= 807 669
imp 804 808
imp 621 809
all 810
+ 679 686
= 812 8
+ 58 679
+ 51 686
+ 814 815
= 816 237
imp 813 817
imp 674 818
all 819
all 820
+ 703 104
= 822 8
+ 58 703
+ 824 709
= 825 237
imp 823 826
imp 674 827
all 828
all 829
all 830
spec 725 602 738
spec 831 613 832
spec 821 54 833
spec 811 593 834
spec 802 20 835
mp 621 836 744
+ 601 612
= 838 592
+ 625 632
= 840 638
+ 58 625
+ 51 632
+ 842 843
+ 58 638
= 844 845
imp 841 846
imp 621 847
+ 653 660
= 849 8
+ 58 653
+ 51 660
+ 851 852
= 853 669
imp 850 854
imp 621 855
all 856
+ 678 685
= 858 8
+ 58 678
+ 51 685
+ 860 861
= 862 237
imp 859 863
imp 674 864
all 865
all 866
+ 702 104
= 868 8
+ 58 702
+ 870 709
= 871 237
imp 869 872
imp 674 873
all 874
all 875
all 876
spec 725 601 738
spec 877 612 878
spec 867 54 879
spec 857 592 880
spec 848 104 881
mp 621 882 744
+ 600 611
= 884 591
+ 624 631
= 886 637
+ 58 624
+ 51 631
+ 888 889
+ 58 637
= 890 891
imp 887 892
imp 621 893
+ 652 659
= 895 8
+ 58 652
+ 51 659
+ 897 898
= 899 669
imp 896 900
imp 621 901
all 902
+ 677 684
= 904 8
+ 58 677
+ 51 684
+ 906 907
= 908 237
imp 905 909
imp 674 910
all 911
all 912
+ 701 104
= 914 8
+ 58 701
+ 916 709
= 917 237
imp 915 918
imp 674 919
all 920
all 921
all 922
spec 725 600 738
spec 923 611 924
spec 913 54 925
spec 903 591 926
spec 894 119 927
mp 621 928 744
+ 590 610
= 930 590
+ 1 54
= 932 54
+ 623 630
= 934 623
+ 51 623
+ 58 630
+ 936 937
+ 58 623
= 938 939
imp 935 940
imp 933 941
+ 651 658
= 943 8
+ 51 651
+ 58 658
+ 945 946
= 947 669
imp 944 948
imp 933 949
all 950
= 932 20
+ 676 683
= 953 8
+ 51 676
+ 58 683
+ 955 956
= 957 237
imp 954 958
imp 952 959
all 960
all 961
+ 700 104
= 963 8
+ 51 700
+ 58 104
+ 965 966
= 967 237
imp 964 968
imp 952 969
all 970
all 971
all 972
+ 51 119
+ 974 966
= 975 237
imp 231 976
imp 952 977
all 978
all 979
all 980
all 981
+ 1 227
= 983 20
+ 974 235
= 985 237
imp 231 986
imp 984 987
all 988
all 989
all 990
all 991
all 992
spec 246 1 487
spec 993 54 994
spec 982 590 995
spec 973 610 996
spec 962 54 997
spec 951 590 998
spec 942 227 999
spec 6 54 487
mp 933 1000 1001
+ 58 54
+ 51 1
+ 1003 1004
= 1005 1003
imp 621 1006
imp 621 1007
= 620 8
= 1005 669
imp 1009 1010
imp 621 1011
all 1012
= 1005 237
imp 1009 1014
imp 674 1015
all 1016
all 1017
+ 54 104
= 1019 8
+ 1003 709
= 1021 237
imp 1020 1022
imp 674 1023
all 1024
all 1025
all 1026
spec 725 54 738
spec 1027 1 1028
spec 1018 54 1029
spec 1013 54 1030
spec 1008 226 1031
mp 621 1032 744
mp 621 1033 744
mp 931 1002 1034
mp 885 929 1035
mp 839 883 1036
mp 793 837 1037
mp 747 791 1038
mp 619 745 1039
= 227 616
= 573 605
+ 584 628
= 511 1043
= 226 0
+ 1043 0
= 512 1046
imp 1045 1047
imp 1044 1048
= 534 8
= 365 0
= 535 11
imp 1051 1052
imp 1050 1053
all 1054
+ 254 226
+ 104 365
+ 1056 1057
+ 1058 227
+ 1059 370
= 1060 8
+ 1060 20
= 1062 11
imp 207 1063
imp 1061 1064
all 1065
all 1066
spec 214 573 487
spec 1067 227 1068
spec 1055 605 1069
spec 1049 616 1070
= 511 0
+ 609 54
+ 599 1073
+ 587 1074
+ 586 1075
+ 585 1076
+ 584 1077
+ 58 1078
+ 589 1
+ 599 1080
+ 608 1081
+ 607 1082
+ 219 1083
+ 606 1084
+ 51 1085
+ 1079 1086
+ 1078 1085
= 1088 604
+ 629 54
+ 609 1090
+ 588 1091
+ 587 1092
+ 586 1093
+ 585 1094
+ 622 1
+ 609 1096
+ 599 1097
+ 608 1098
+ 607 1099
+ 219 1100
+ 1095 1101
= 1102 628
+ 58 1095
+ 51 1101
+ 1104 1105
= 1106 643
imp 1103 1107
imp 621 1108
+ 657 54
+ 629 1110
+ 589 1111
+ 588 1112
+ 587 1113
+ 586 1114
+ 650 1
+ 629 1116
+ 609 1117
+ 599 1118
+ 608 1119
+ 607 1120
+ 1115 1121
= 1122 8
+ 58 1115
+ 51 1121
+ 1124 1125
= 1126 669
imp 1123 1127
imp 621 1128
all 1129
+ 682 54
+ 657 1131
+ 622 1132
+ 589 1133
+ 588 1134
+ 587 1135
+ 675 1
+ 657 1137
+ 629 1138
+ 609 1139
+ 599 1140
+ 608 1141
+ 1136 1142
= 1143 8
+ 58 1136
+ 51 1142
+ 1145 1146
= 1147 237
imp 1144 1148
imp 674 1149
all 1150
all 1151
* 1 400
+ 1153 54
+ 682 1154
+ 650 1155
+ 622 1156
+ 589 1157
+ 588 1158
+ 1159 104
= 1160 8
+ 58 1159
+ 1162 709
= 1163 237
imp 1161 1164
imp 674 1165
all 1166
all 1167
all 1168
spec 725 1078 738
spec 1169 1085 1170
spec 1152 54 1171
spec 1130 604 1172
spec 1109 0 1173
mp 621 1174 744
+ 1077 1084
= 1176 603
+ 1094 1100
= 1178 627
+ 58 1094
+ 51 1100
+ 1180 1181
= 1182 750
imp 1179 1183
imp 621 1184
+ 1114 1120
= 1186 8
+ 58 1114
+ 51 1120
+ 1188 1189
= 1190 669
imp 1187 1191
imp 621 1192
all 1193
+ 1135 1141
= 1195 8
+ 58 1135
+ 51 1141
+ 1197 1198
= 1199 237
imp 1196 1200
imp 674 1201
all 1202
all 1203
+ 1158 104
= 1205 8
+ 58 1158
+ 1207 709
= 1208 237
imp 1206 1209
imp 674 1210
all 1211
all 1212
all 1213
spec 725 1077 738
spec 1214 1084 1215
spec 1204 54 1216
spec 1194 603 1217
spec 1185 8 1218
mp 621 1219 744
+ 1076 1083
= 1221 602
+ 1093 1099
= 1223 626
+ 58 1093
+ 51 1099
+ 1225 1226
= 1227 796
imp 1224 1228
imp 621 1229
+ 1113 1119
= 1231 8
+ 58 1113
+ 51 1119
+ 1233 1234
= 1235 669
imp 1232 1236
imp 621 1237
all 1238
+ 1134 1140
= 1240 8
+ 58 1134
+ 51 1140
+ 1242 1243
= 1244 237
imp 1241 1245
imp 674 1246
all 1247
all 1248
+ 1157 104
= 1250 8
+ 58 1157
+ 1252 709
= 1253 237
imp 1251 1254
imp 674 1255
all 1256
all 1257
all 1258
spec 725 1076 738
spec 1259 1083 1260
spec 1249 54 1261
spec 1239 602 1262
spec 1230 20 1263
mp 621 1264 744
+ 1075 1082
= 1266 601
+ 1092 1098
= 1268 625
+ 58 1092
+ 51 1098
+ 1270 1271
= 1272 842
imp 1269 1273
imp 621 1274
+ 1112 1118
= 1276 8
+ 58 1112
+ 51 1118
+ 1278 1279
= 1280 669
imp 1277 1281
imp 621 1282
all 1283
+ 1133 1139
= 1285 8
+ 58 1133
+ 51 1139
+ 1287 1288
= 1289 237
imp 1286 1290
imp 674 1291
all 1292
all 1293
+ 1156 104
= 1295 8
+ 58 1156
+ 1297 709
= 1298 237
imp 1296 1299
imp 674 1300
all 1301
all 1302
all 1303
spec 725 1075 738
spec 1304 1082 1305
spec 1294 54 1306
spec 1284 601 1307
spec 1275 104 1308
mp 621 1309 744
+ 1074 1081
= 1311 600
+ 1091 1097
= 1313 624
+ 58 1091
+ 51 1097
+ 1315 1316
= 1317 888
imp 1314 1318
imp 621 1319
+ 1111 1117
= 1321 8
+ 58 1111
+ 51 1117
+ 1323 1324
= 1325 669
imp 1322 1326
imp 621 1327
all 1328
+ 1132 1138
= 1330 8
+ 58 1132
+ 51 1138
+ 1332 1333
= 1334 237
imp 1331 1335
imp 674 1336
all 1337
all 1338
+ 1155 104
= 1340 8
+ 58 1155
+ 1342 709
= 1343 237
imp 1341 1344
imp 674 1345
all 1346
all 1347
all 1348
spec 725 1074 738
spec 1349 1081 1350
spec 1339 54 1351
spec 1329 600 1352
spec 1320 119 1353
mp 621 1354 744
+ 1073 1080
= 1356 590
+ 1 1
= 1358 1
+ 1090 1096
= 1360 623
+ 51 1090
+ 51 1096
+ 1362 1363
= 1364 936
imp 1361 1365
imp 1359 1366
+ 1110 1116
= 1368 8
+ 51 1110
+ 51 1116
+ 1370 1371
+ 51 8
= 1372 1373
imp 1369 1374
imp 1359 1375
all 1376
= 1358 20
+ 1131 1137
= 1379 8
+ 51 1131
+ 51 1137
+ 1381 1382
= 1383 237
imp 1380 1384
imp 1378 1385
all 1386
all 1387
+ 1154 104
= 1389 8
+ 51 1154
+ 1391 709
= 1392 237
imp 1390 1393
imp 1378 1394
all 1395
all 1396
all 1397
+ 974 709
= 1399 237
imp 231 1400
imp 1378 1401
all 1402
all 1403
all 1404
all 1405
spec 993 1 994
spec 1406 1073 1407
spec 1398 1080 1408
spec 1388 1 1409
spec 1377 590 1410
spec 1367 227 1411
spec 3 1 487
mp 1359 1412 1413
+ 51 54
+ 58 1
+ 1415 1416
= 1417 1003
imp 621 1418
imp 933 1419
= 1417 669
imp 1009 1421
imp 933 1422
all 1423
= 1417 237
imp 1009 1425
imp 952 1426
all 1427
all 1428
+ 1415 966
= 1430 237
imp 1020 1431
imp 952 1432
all 1433
all 1434
all 1435
spec 982 54 995
spec 1436 1 1437
spec 1429 54 1438
spec 1424 54 1439
spec 1420 226 1440
mp 933 1441 1001
mp 621 1442 744
mp 1357 1414 1443
mp 1312 1355 1444
mp 1267 1310 1445
mp 1222 1265 1446
mp 1177 1220 1447
mp 1089 1175 1448
= 226 1086
= 572 1079
+ 584 1095
= 510 1452
+ 1452 0
= 511 1454
imp 1051 1455
imp 1453 1456
= 533 8
= 361 0
= 534 11
imp 1459 1460
imp 1458 1461
all 1462
= 1059 8
+ 1059 20
= 1465 11
imp 207 1466
imp 1464 1467
all 1468
all 1469
spec 214 572 487
spec 1470 226 1471
spec 1463 1079 1472
spec 1457 1086 1473
= 510 0
+ 219 1076
+ 584 1476
+ 58 1477
+ 599 610
+ 608 1479
+ 607 1480
+ 585 1481
+ 606 1482
+ 51 1483
+ 1478 1484
+ 1477 1483
= 1486 1078
+ 607 1093
+ 585 1488
+ 609 630
+ 599 1490
+ 608 1491
+ 586 1492
+ 219 1493
+ 1489 1494
= 1495 1095
+ 58 1489
+ 51 1494
+ 1497 1498
= 1499 1104
imp 1496 1500
imp 621 1501
+ 608 1113
+ 586 1503
+ 629 658
+ 609 1505
+ 599 1506
+ 587 1507
+ 607 1508
+ 1504 1509
= 1510 8
+ 58 1504
+ 51 1509
+ 1512 1513
= 1514 669
imp 1511 1515
imp 621 1516
all 1517
+ 599 1134
+ 587 1519
+ 657 683
+ 629 1521
+ 609 1522
+ 588 1523
+ 608 1524
+ 1520 1525
= 1526 8
+ 58 1520
+ 51 1525
+ 1528 1529
= 1530 237
imp 1527 1531
imp 674 1532
all 1533
all 1534
+ 609 1157
+ 588 1536
+ 1537 104
= 1538 8
+ 58 1537
+ 1540 709
= 1541 237
imp 1539 1542
imp 674 1543
all 1544
all 1545
all 1546
spec 725 1477 738
spec 1547 1483 1548
spec 1535 54 1549
spec 1518 1078 1550
spec 1502 0 1551
mp 621 1552 744
+ 1476 1482
= 1554 1077
+ 1488 1493
= 1556 1094
+ 58 1488
+ 51 1493
+ 1558 1559
= 1560 1180
imp 1557 1561
imp 621 1562
+ 1503 1508
= 1564 8
+ 58 1503
+ 51 1508
+ 1566 1567
= 1568 669
imp 1565 1569
imp 621 1570
all 1571
+ 1519 1524
= 1573 8
+ 58 1519
+ 51 1524
+ 1575 1576
= 1577 237
imp 1574 1578
imp 674 1579
all 1580
all 1581
+ 1536 104
= 1583 8
+ 58 1536
+ 1585 709
= 1586 237
imp 1584 1587
imp 674 1588
all 1589
all 1590
all 1591
spec 725 1476 738
spec 1592 1482 1593
spec 1582 54 1594
spec 1572 1077 1595
spec 1563 8 1596
mp 621 1597 744
+ 1076 1481
= 1599 1076
+ 1093 1492
= 1601 1093
+ 51 1093
+ 58 1492
+ 1603 1604
= 1605 1225
imp 1602 1606
imp 933 1607
+ 1113 1507
= 1609 8
+ 51 1113
+ 58 1507
+ 1611 1612
= 1613 669
imp 1610 1614
imp 933 1615
all 1616
+ 1134 1523
= 1618 8
+ 51 1134
+ 58 1523
+ 1620 1621
= 1622 237
imp 1619 1623
imp 952 1624
all 1625
all 1626
+ 51 1157
+ 1628 966
= 1629 237
imp 1251 1630
imp 952 1631
all 1632
all 1633
all 1634
spec 982 1076 995
spec 1635 1481 1636
spec 1627 54 1637
spec 1617 1076 1638
spec 1608 20 1639
mp 933 1640 1001
+ 1075 1480
= 1642 1075
+ 1092 1491
= 1644 1092
+ 51 1491
+ 1270 1646
= 1647 1270
imp 1645 1648
imp 621 1649
+ 1112 1506
= 1651 8
+ 51 1506
+ 1278 1653
= 1654 669
imp 1652 1655
imp 621 1656
all 1657
+ 1133 1522
= 1659 8
+ 51 1522
+ 1287 1661
= 1662 237
imp 1660 1663
imp 674 1664
all 1665
all 1666
spec 1304 1480 1305
spec 1667 54 1668
spec 1658 1075 1669
spec 1650 104 1670
mp 621 1671 744
+ 1074 1479
= 1673 1074
+ 1091 1490
= 1675 1091
+ 51 1490
+ 1315 1677
= 1678 1315
imp 1676 1679
imp 621 1680
+ 1111 1505
= 1682 8
+ 51 1505
+ 1323 1684
= 1685 669
imp 1683 1686
imp 621 1687
all 1688
+ 1132 1521
= 1690 8
+ 51 1521
+ 1332 1692
= 1693 237
imp 1691 1694
imp 674 1695
all 1696
all 1697
spec 1349 1479 1350
spec 1698 54 1699
spec 1689 1074 1700
spec 1681 119 1701
mp 621 1702 744
+ 1073 610
= 1704 1073
+ 1090 630
= 1706 1090
+ 51 630
+ 1362 1708
= 1709 1362
imp 1707 1710
imp 1359 1711
+ 1110 658
= 1713 8
+ 51 658
+ 1370 1715
= 1716 1373
imp 1714 1717
imp 1359 1718
all 1719
+ 1131 683
= 1721 8
+ 51 683
+ 1381 1723
= 1724 237
imp 1722 1725
imp 1378 1726
all 1727
all 1728
spec 1398 610 1408
spec 1729 1 1730
spec 1720 1073 1731
spec 1712 227 1732
mp 1359 1733 1413
+ 1415 1004
= 1735 1415
imp 621 1736
imp 1359 1737
= 1735 1373
imp 1009 1739
imp 1359 1740
all 1741
= 1735 237
imp 1009 1743
imp 1378 1744
all 1745
all 1746
+ 1415 709
= 1748 237
imp 1020 1749
imp 1378 1750
all 1751
all 1752
all 1753
spec 1406 54 1407
spec 1754 1 1755
spec 1747 1 1756
spec 1742 54 1757
spec 1738 226 1758
mp 1359 1759 1413
mp 621 1760 744
mp 1705 1734 1761
mp 1674 1703 1762
mp 1643 1672 1763
mp 1600 1641 1764
mp 1555 1598 1765
mp 1487 1553 1766
= 20 1484
= 571 1478
+ 584 1489
= 509 1770
= 104 0
+ 1770 0
= 510 1773
imp 1772 1774
imp 1771 1775
= 532 8
= 119 0
= 533 11
imp 1778 1779
imp 1777 1780
all 1781
= 1058 8
+ 1058 20
= 1784 11
imp 207 1785
imp 1783 1786
all 1787
all 1788
spec 214 571 487
spec 1789 20 1790
spec 1782 1478 1791
spec 1776 1484 1792
= 509 0
+ 608 1074
+ 586 1795
+ 219 1796
+ 584 1797
+ 51 1798
+ 587 1479
+ 607 1800
+ 219 1801
+ 606 1802
+ 58 1803
+ 1799 1804
+ 1798 1803
= 1806 1477
+ 599 1091
+ 587 1808
+ 607 1809
+ 585 1810
+ 588 1490
+ 608 1812
+ 607 1813
+ 219 1814
+ 1811 1815
= 1816 1489
+ 51 1811
+ 58 1815
+ 1818 1819
= 1820 1497
imp 1817 1821
imp 933 1822
+ 609 1111
+ 588 1824
+ 608 1825
+ 586 1826
+ 589 1505
+ 599 1828
+ 608 1829
+ 607 1830
+ 1827 1831
= 1832 8
+ 51 1827
+ 58 1831
+ 1834 1835
= 1836 669
imp 1833 1837
imp 933 1838
all 1839
+ 629 1132
+ 589 1841
+ 599 1842
+ 587 1843
+ 622 1521
+ 609 1845
+ 599 1846
+ 608 1847
+ 1844 1848
= 1849 8
+ 51 1844
+ 58 1848
+ 1851 1852
= 1853 237
imp 1850 1854
imp 952 1855
all 1856
all 1857
+ 657 1155
+ 622 1859
+ 609 1860
+ 588 1861
+ 1862 104
= 1863 8
+ 51 1862
+ 1865 966
= 1866 237
imp 1864 1867
imp 952 1868
all 1869
all 1870
all 1871
spec 982 1798 995
spec 1872 1803 1873
spec 1858 54 1874
spec 1840 1477 1875
spec 1823 0 1876
mp 933 1877 1001
+ 1797 1802
= 1879 1476
+ 1810 1814
= 1881 1488
+ 58 1810
+ 51 1814
+ 1883 1884
= 1885 1558
imp 1882 1886
imp 621 1887
+ 1826 1830
= 1889 8
+ 58 1826
+ 51 1830
+ 1891 1892
= 1893 669
imp 1890 1894
imp 621 1895
all 1896
+ 1843 1847
= 1898 8
+ 58 1843
+ 51 1847
+ 1900 1901
= 1902 237
imp 1899 1903
imp 674 1904
all 1905
all 1906
+ 1861 104
= 1908 8
+ 58 1861
+ 1910 709
= 1911 237
imp 1909 1912
imp 674 1913
all 1914
all 1915
all 1916
spec 725 1797 738
spec 1917 1802 1918
spec 1907 54 1919
spec 1897 1476 1920
spec 1888 8 1921
mp 621 1922 744
+ 1796 1801
= 1924 1076
+ 1809 1813
= 1926 1093
+ 51 1809
+ 51 1813
+ 1928 1929
= 1930 1603
imp 1927 1931
imp 1359 1932
+ 1825 1829
= 1934 8
+ 51 1825
+ 51 1829
+ 1936 1937
= 1938 1373
imp 1935 1939
imp 1359 1940
all 1941
+ 1842 1846
= 1943 8
+ 51 1842
+ 51 1846
+ 1945 1946
= 1947 237
imp 1944 1948
imp 1378 1949
all 1950
all 1951
+ 1860 104
= 1953 8
+ 51 1860
+ 1955 709
= 1956 237
imp 1954 1957
imp 1378 1958
all 1959
all 1960
all 1961
spec 1406 1796 1407
spec 1962 1801 1963
spec 1952 1 1964
spec 1942 1076 1965
spec 1933 20 1966
mp 1359 1967 1413
+ 1795 1800
= 1969 1075
+ 1808 1812
= 1971 1092
+ 58 1808
+ 51 1812
+ 1973 1974
= 1975 1270
imp 1972 1976
imp 621 1977
+ 1824 1828
= 1979 8
+ 58 1824
+ 51 1828
+ 1981 1982
= 1983 669
imp 1980 1984
imp 621 1985
all 1986
+ 1841 1845
= 1988 8
+ 58 1841
+ 51 1845
+ 1990 1991
= 1992 237
imp 1989 1993
imp 674 1994
all 1995
all 1996
+ 1859 104
= 1998 8
+ 58 1859
+ 2000 709
= 2001 237
imp 1999 2002
imp 674 2003
all 2004
all 2005
all 2006
spec 725 1795 738
spec 2007 1800 2008
spec 1997 54 2009
spec 1987 1075 2010
spec 1978 104 2011
mp 621 2012 744
+ 51 1091
+ 58 1490
+ 2014 2015
= 2016 1315
imp 1676 2017
imp 933 2018
+ 51 1111
+ 58 1505
+ 2020 2021
= 2022 669
imp 1683 2023
imp 933 2024
all 2025
+ 51 1132
+ 58 1521
+ 2027 2028
= 2029 237
imp 1691 2030
imp 952 2031
all 2032
all 2033
+ 51 1155
+ 2035 966
= 2036 237
imp 1341 2037
imp 952 2038
all 2039
all 2040
all 2041
spec 982 1074 995
spec 2042 1479 2043
spec 2034 54 2044
spec 2026 1074 2045
spec 2019 119 2046
mp 933 2047 1001
mp 1674 2048 1762
mp 1970 2013 2049
mp 1925 1968 2050
mp 1880 1923 2051
mp 1807 1878 2052
= 386 1804
= 570 1799
+ 606 1811
= 508 2056
= 384 0
+ 2056 0
= 509 2059
imp 2058 2060
imp 2057 2061
= 530 8
= 531 0
= 532 11
imp 2064 2065
imp 2063 2066
all 2067
= 1056 8
+ 1056 20
= 2070 11
imp 207 2071
imp 2069 2072
all 2073
all 2074
spec 214 570 487
spec 2075 386 2076
spec 2068 1799 2077
spec 2062 1804 2078
= 508 0
+ 607 1795
+ 219 2081
+ 584 2082
+ 51 2083
+ 586 1480
+ 219 2085
+ 606 2086
+ 51 2087
+ 2084 2088
+ 2083 2087
= 2090 1798
+ 608 1808
+ 607 2092
+ 585 2093
+ 587 1491
+ 607 2095
+ 219 2096
+ 2094 2097
= 2098 1811
+ 51 2094
+ 51 2097
+ 2100 2101
= 2102 1818
imp 2099 2103
imp 1359 2104
+ 599 1824
+ 608 2106
+ 586 2107
+ 588 1506
+ 608 2109
+ 607 2110
+ 2108 2111
= 2112 8
+ 51 2108
+ 51 2111
+ 2114 2115
= 2116 1373
imp 2113 2117
imp 1359 2118
all 2119
+ 609 1841
+ 599 2121
+ 587 2122
+ 589 1522
+ 599 2124
+ 608 2125
+ 2123 2126
= 2127 8
+ 51 2123
+ 51 2126
+ 2129 2130
= 2131 237
imp 2128 2132
imp 1378 2133
all 2134
all 2135
+ 629 1859
+ 609 2137
+ 588 2138
+ 2139 104
= 2140 8
+ 51 2139
+ 2142 709
= 2143 237
imp 2141 2144
imp 1378 2145
all 2146
all 2147
all 2148
spec 1406 2083 1407
spec 2149 2087 2150
spec 2136 1 2151
spec 2120 1798 2152
spec 2105 0 2153
mp 1359 2154 1413
+ 2082 2086
= 2156 1797
+ 2093 2096
= 2158 1810
+ 58 2093
+ 51 2096
+ 2160 2161
= 2162 1883
imp 2159 2163
imp 621 2164
+ 2107 2110
= 2166 8
+ 58 2107
+ 51 2110
+ 2168 2169
= 2170 669
imp 2167 2171
imp 621 2172
all 2173
+ 2122 2125
= 2175 8
+ 58 2122
+ 51 2125
+ 2177 2178
= 2179 237
imp 2176 2180
imp 674 2181
all 2182
all 2183
+ 2138 104
= 2185 8
+ 58 2138
+ 2187 709
= 2188 237
imp 2186 2189
imp 674 2190
all 2191
all 2192
all 2193
spec 725 2082 738
spec 2194 2086 2195
spec 2184 54 2196
spec 2174 1797 2197
spec 2165 8 2198
mp 621 2199 744
+ 2081 2085
= 2201 1796
+ 2092 2095
= 2203 1809
+ 51 2092
+ 51 2095
+ 2205 2206
= 2207 1928
imp 2204 2208
imp 1359 2209
+ 2106 2109
= 2211 8
+ 51 2106
+ 51 2109
+ 2213 2214
= 2215 1373
imp 2212 2216
imp 1359 2217
all 2218
+ 2121 2124
= 2220 8
+ 51 2121
+ 51 2124
+ 2222 2223
= 2224 237
imp 2221 2225
imp 1378 2226
all 2227
all 2228
+ 2137 104
= 2230 8
+ 51 2137
+ 2232 709
= 2233 237
imp 2231 2234
imp 1378 2235
all 2236
all 2237
all 2238
spec 1406 2081 1407
spec 2239 2085 2240
spec 2229 1 2241
spec 2219 1796 2242
spec 2210 20 2243
mp 1359 2244 1413
+ 1795 1480
= 2246 1795
+ 1808 1491
= 2248 1808
+ 51 1808
+ 58 1491
+ 2250 2251
= 2252 1973
imp 2249 2253
imp 933 2254
+ 1824 1506
= 2256 8
+ 51 1824
+ 58 1506
+ 2258 2259
= 2260 669
imp 2257 2261
imp 933 2262
all 2263
+ 1841 1522
= 2265 8
+ 51 1841
+ 58 1522
+ 2267 2268
= 2269 237
imp 2266 2270
imp 952 2271
all 2272
all 2273
+ 51 1859
+ 2275 966
= 2276 237
imp 1999 2277
imp 952 2278
all 2279
all 2280
all 2281
spec 982 1795 995
spec 2282 1480 2283
spec 2274 54 2284
spec 2264 1795 2285
spec 2255 104 2286
mp 933 2287 1001
+ 2014 1677
= 2289 2014
imp 1676 2290
imp 1359 2291
+ 2020 1684
= 2293 1373
imp 1683 2294
imp 1359 2295
all 2296
+ 2027 1692
= 2298 237
imp 1691 2299
imp 1378 2300
all 2301
all 2302
+ 2035 709
= 2304 237
imp 1341 2305
imp 1378 2306
all 2307
all 2308
all 2309
spec 1406 1074 1407
spec 2310 1479 2311
spec 2303 1 2312
spec 2297 1074 2313
spec 2292 119 2314
mp 1359 2315 1413
mp 1674 2316 1762
mp 2247 2288 2317
mp 2202 2245 2318
mp 2157 2200 2319
mp 2091 2155 2320
= 104 2088
= 9 2084
+ 606 2094
= 151 2324
+ 2324 0
= 508 2326
imp 1778 2327
imp 2325 2328
= 276 8
= 227 0
= 530 11
imp 2331 2332
imp 2330 2333
all 2334
= 254 8
+ 254 20
= 2337 11
imp 207 2338
imp 2336 2339
all 2340
all 2341
spec 214 9 487
spec 2342 104 2343
spec 2335 2084 2344
spec 2329 2088 2345
= 151 0
+ 54 8
+ 54 20
= 2349 0
+ 606 2082
+ 51 2351
+ 219 1481
+ 584 2353
+ 51 2354
+ 2352 2355
+ 2351 2354
= 2357 2083
+ 219 2093
+ 607 1492
+ 585 2360
+ 2359 2361
= 2362 2094
+ 51 2359
+ 51 2361
+ 2364 2365
= 2366 2100
imp 2363 2367
imp 1359 2368
+ 607 2107
+ 608 1507
+ 586 2371
+ 2370 2372
= 2373 8
+ 51 2370
+ 51 2372
+ 2375 2376
= 2377 1373
imp 2374 2378
imp 1359 2379
all 2380
+ 608 2122
+ 599 1523
+ 587 2383
+ 2382 2384
= 2385 8
+ 51 2382
+ 51 2384
+ 2387 2388
= 2389 237
imp 2386 2390
imp 1378 2391
all 2392
all 2393
+ 599 2138
+ 2395 104
= 2396 8
+ 51 2395
+ 2398 709
= 2399 237
imp 2397 2400
imp 1378 2401
all 2402
all 2403
all 2404
spec 1406 2351 1407
spec 2405 2354 2406
spec 2394 1 2407
spec 2381 2083 2408
spec 2369 0 2409
mp 1359 2410 1413
+ 2082 2353
= 2412 2082
+ 2093 2360
= 2414 2093
+ 51 2093
+ 58 2360
+ 2416 2417
= 2418 2160
imp 2415 2419
imp 933 2420
+ 2107 2371
= 2422 8
+ 51 2107
+ 58 2371
+ 2424 2425
= 2426 669
imp 2423 2427
imp 933 2428
all 2429
+ 2122 2383
= 2431 8
+ 51 2122
+ 58 2383
+ 2433 2434
= 2435 237
imp 2432 2436
imp 952 2437
all 2438
all 2439
+ 51 2138
+ 2441 966
= 2442 237
imp 2186 2443
imp 952 2444
all 2445
all 2446
all 2447
spec 982 2082 995
spec 2448 2353 2449
spec 2440 54 2450
spec 2430 2082 2451
spec 2421 8 2452
mp 933 2453 1001
+ 2081 1481
= 2455 2081
+ 2092 1492
= 2457 2092
+ 51 1492
+ 2205 2459
= 2460 2205
imp 2458 2461
imp 1359 2462
+ 2106 1507
= 2464 8
+ 51 1507
+ 2213 2466
= 2467 1373
imp 2465 2468
imp 1359 2469
all 2470
+ 2121 1523
= 2472 8
+ 51 1523
+ 2222 2474
= 2475 237
imp 2473 2476
imp 1378 2477
all 2478
all 2479
spec 2239 1481 2240
spec 2480 1 2481
spec 2471 2081 2482
spec 2463 20 2483
mp 1359 2484 1413
+ 2250 1646
= 2486 2250
imp 2249 2487
imp 1359 2488
+ 2258 1653
= 2490 1373
imp 2257 2491
imp 1359 2492
all 2493
+ 2267 1661
= 2495 237
imp 2266 2496
imp 1378 2497
all 2498
all 2499
+ 2275 709
= 2501 237
imp 1999 2502
imp 1378 2503
all 2504
all 2505
all 2506
spec 1406 1795 1407
spec 2507 1480 2508
spec 2500 1 2509
spec 2494 1795 2510
spec 2489 104 2511
mp 1359 2512 1413
mp 2247 2513 2317
mp 2456 2485 2514
mp 2413 2454 2515
mp 2358 2411 2516
= 8 2355
= 54 2352
+ 606 2359
= 54 2520
+ 2520 0
= 2349 2522
imp 207 2523
imp 2521 2524
= 54 8
= 1019 11
imp 1772 2527
imp 2526 2528
all 2529
= 2349 11
imp 207 2531
imp 2526 2532
all 2533
all 2534
spec 214 54 487
spec 2535 8 2536
spec 2530 2352 2537
spec 2525 2355 2538
= 54 2351
= 54 0
+ 606 0
= 54 2542
imp 2541 2543
spec 224 0 487
spec 223 54 2545
spec 2544 2351 2546
= 54 2082
= 54 220
imp 2541 2549
+ 607 0
= 8 2551
imp 96 2552
all 2553
spec 224 8 487
spec 2554 54 2555
spec 2550 2082 2556
= 54 2081
= 54 2551
imp 2541 2559
+ 608 0
= 8 2561
imp 96 2562
all 2563
spec 224 20 487
spec 2564 54 2565
spec 2560 2081 2566
= 54 1795
= 54 2561
imp 2541 2569
+ 599 0
= 8 2571
imp 96 2572
all 2573
spec 224 104 487
spec 2574 54 2575
spec 2570 1795 2576
= 54 1074
= 54 2571
imp 2541 2579
+ 609 0
= 8 2581
imp 96 2582
all 2583
spec 224 119 487
spec 2584 54 2585
spec 2580 1074 2586
= 54 1073
= 54 2581
imp 2541 2589
+ 629 0
= 8 2591
imp 96 2592
all 2593
spec 224 227 487
spec 2594 54 2595
spec 2590 1073 2596
= 54 54
= 54 2591
imp 2541 2599
+ 657 0
= 8 2601
imp 96 2602
all 2603
spec 224 226 487
spec 2604 54 2605
spec 2600 54 2606
refl 54
law 2608
mp 2598 2607 2609
mp 2588 2597 2610
mp 2578 2587 2611
mp 2568 2577 2612
mp 2558 2567 2613
mp 2548 2557 2614
mp 2540 2547 2615
mp 2519 2539 2616
+ 606 2361
= 0 2618
= 2618 0
+ 1 8
spec 6 8 487
+ 1 2354
+ 1 2361
= 2624 5
= 2361 0
+ 8 1
add0 8
law 2628
+ 8 2353
+ 20 2360
= 2631 28
= 2360 0
add0 1
law 2634
+ 1 1481
+ 1 1492
= 2637 5
= 1492 0
+ 1 1480
+ 1 1491
= 2641 5
= 1491 0
+ 1 1479
+ 1 1490
= 2645 5
= 1490 0
+ 1 610
+ 1 630
= 2649 5
= 630 0
= 630 2
spec 52 226 487
refl 610
law 2654
subst 2652 609 1 2653 2655
subst 2651 1358 1 2635 2656
refl 2648
law 2658
subst 2650 610 1 2657 2659
+ 0 630
= 1490 2661
spec 52 227 487
refl 1479
law 2664
subst 2662 599 1 2663 2665
subst 2647 2648 1358 2660 2666
subst 2647 1358 1 2635 2667
refl 2644
law 2669
subst 2646 1479 1 2668 2670
+ 0 1490
= 1491 2672
spec 52 119 487
refl 1480
law 2675
subst 2673 608 1 2674 2676
subst 2643 2644 1358 2671 2677
subst 2643 1358 1 2635 2678
refl 2640
law 2680
subst 2642 1480 1 2679 2681
+ 0 1491
= 1492 2683
spec 52 104 487
refl 1481
law 2686
subst 2684 607 1 2685 2687
subst 2639 2640 1358 2682 2688
subst 2639 1358 1 2635 2689
refl 2636
law 2691
subst 2638 1481 1 2690 2692
+ 0 1492
= 2360 2694
spec 52 20 487
refl 2353
law 2697
subst 2695 219 1 2696 2698
subst 2633 2636 1358 2693 2699
subst 2633 1358 1 2635 2700
refl 2630
law 2702
subst 2632 2353 1 2701 2703
+ 0 2360
= 2361 2705
spec 59 8 487
refl 2354
law 2708
subst 2706 584 8 2707 2709
subst 2626 2630 2627 2704 2710
subst 2626 2627 8 2629 2711
refl 2623
law 2713
subst 2625 2354 8 2712 2714
+ 0 2361
= 2618 2716
spec 52 0 487
refl 2355
law 2719
subst 2717 51 1 2718 2720
subst 2620 2623 2621 2715 2721
subst 2620 2621 8 2622 2722
subst 2619 2355 8 2723 2720
mp 2518 2617 2724
subst 2350 2356 2084 2517 2725
spec 217 8 487
subst 2347 2348 2084 2726 2727
mp 2323 2346 2728
+ 606 2097
= 0 2730
= 2730 0
+ 1 104
spec 6 104 487
+ 1 2087
+ 1 2097
= 2736 5
= 2097 0
+ 1 2086
+ 1 2096
= 2740 5
= 2096 0
+ 1 2085
+ 1 2095
= 2744 5
= 2095 0
+ 104 1
add0 104
law 2748
+ 104 1480
+ 119 1491
= 2751 120
refl 2750
law 2753
subst 2752 1480 1 2679 2754
= 2095 2683
spec 59 104 487
refl 2085
law 2758
subst 2756 586 104 2757 2759
subst 2746 2750 2747 2755 2760
subst 2746 2747 104 2749 2761
refl 2743
law 2763
subst 2745 2085 104 2762 2764
+ 0 2095
= 2096 2766
refl 2086
law 2768
subst 2767 219 1 2696 2769
subst 2742 2743 2733 2765 2770
subst 2742 2733 104 2734 2771
refl 2739
law 2773
subst 2741 2086 104 2772 2774
+ 0 2096
= 2097 2776
spec 52 8 487
refl 2087
law 2779
subst 2777 606 1 2778 2780
subst 2738 2739 2733 2775 2781
subst 2738 2733 104 2734 2782
refl 2735
law 2784
subst 2737 2087 104 2783 2785
+ 0 2097
= 2730 2787
refl 2088
law 2789
subst 2788 51 1 2718 2790
subst 2732 2735 2733 2786 2791
subst 2732 2733 104 2734 2792
subst 2731 2088 104 2793 2790
mp 2322 2729 2794
subst 2080 2089 1799 2321 2795
mp 2055 2079 2796
+ 606 2353
+ 58 2798
+ 51 1803
+ 2799 2800
+ 2798 1803
= 2802 1803
+ 219 2360
+ 2804 1815
= 2805 1815
+ 58 2804
+ 51 1815
+ 2807 2808
= 2809 1819
imp 2806 2810
imp 621 2811
+ 607 2371
+ 2813 1831
= 2814 8
+ 58 2813
+ 51 1831
+ 2816 2817
= 2818 669
imp 2815 2819
imp 621 2820
all 2821
+ 608 2383
+ 2823 1848
= 2824 8
+ 58 2823
+ 51 1848
+ 2826 2827
= 2828 237
imp 2825 2829
imp 674 2830
all 2831
all 2832
+ 1153 1
+ 682 2834
+ 657 2835
+ 629 2836
+ 609 2837
+ 599 2838
+ 2839 104
= 2840 8
+ 58 2839
+ 2842 709
= 2843 237
imp 2841 2844
imp 674 2845
all 2846
all 2847
all 2848
spec 725 2798 738
spec 2849 1803 2850
spec 2833 54 2851
spec 2822 1803 2852
spec 2812 0 2853
mp 621 2854 744
+ 2353 1802
= 2856 1802
+ 2360 1814
= 2858 1814
+ 51 2360
+ 2860 1884
= 2861 1884
imp 2859 2862
imp 1359 2863
+ 2371 1830
= 2865 8
+ 51 2371
+ 2867 1892
= 2868 1373
imp 2866 2869
imp 1359 2870
all 2871
+ 2383 1847
= 2873 8
+ 51 2383
+ 2875 1901
= 2876 237
imp 2874 2877
imp 1378 2878
all 2879
all 2880
+ 2838 104
= 2882 8
+ 51 2838
+ 2884 709
= 2885 237
imp 2883 2886
imp 1378 2887
all 2888
all 2889
all 2890
spec 1406 2353 1407
spec 2891 1802 2892
spec 2881 1 2893
spec 2872 1802 2894
spec 2864 8 2895
mp 1359 2896 1413
+ 1481 1801
= 2898 1801
+ 1492 1813
= 2900 1813
+ 2459 1929
= 2902 1929
imp 2901 2903
imp 1359 2904
+ 1507 1829
= 2906 8
+ 2466 1937
= 2908 1373
imp 2907 2909
imp 1359 2910
all 2911
+ 1523 1846
= 2913 8
+ 2474 1946
= 2915 237
imp 2914 2916
imp 1378 2917
all 2918
all 2919
+ 2837 104
= 2921 8
+ 51 2837
+ 2923 709
= 2924 237
imp 2922 2925
imp 1378 2926
all 2927
all 2928
all 2929
spec 1406 1481 1407
spec 2930 1801 2931
spec 2920 1 2932
spec 2912 1801 2933
spec 2905 20 2934
mp 1359 2935 1413
+ 1480 1800
= 2937 1800
+ 1491 1812
= 2939 1812
+ 1646 1974
= 2941 1974
imp 2940 2942
imp 1359 2943
+ 1506 1828
= 2945 8
+ 1653 1982
= 2947 1373
imp 2946 2948
imp 1359 2949
all 2950
+ 1522 1845
= 2952 8
+ 1661 1991
= 2954 237
imp 2953 2955
imp 1378 2956
all 2957
all 2958
+ 2836 104
= 2960 8
+ 51 2836
+ 2962 709
= 2963 237
imp 2961 2964
imp 1378 2965
all 2966
all 2967
all 2968
spec 1406 1480 1407
spec 2969 1800 2970
spec 2959 1 2971
spec 2951 1800 2972
spec 2944 104 2973
mp 1359 2974 1413
+ 1479 1479
= 2976 1479
+ 1490 1490
= 2978 1490
+ 1677 2015
= 2980 2015
imp 2979 2981
imp 933 2982
+ 1505 1505
= 2984 8
+ 1684 2021
= 2986 669
imp 2985 2987
imp 933 2988
all 2989
+ 1521 1521
= 2991 8
+ 1692 2028
= 2993 237
imp 2992 2994
imp 952 2995
all 2996
all 2997
+ 2835 104
= 2999 8
+ 51 2835
+ 3001 966
= 3002 237
imp 3000 3003
imp 952 3004
all 3005
all 3006
all 3007
spec 982 1479 995
spec 3008 1479 3009
spec 2998 54 3010
spec 2990 1479 3011
spec 2983 119 3012
mp 933 3013 1001
+ 610 610
= 3015 610
+ 630 630
= 3017 630
+ 1708 1708
= 3019 1708
imp 3018 3020
imp 1359 3021
+ 658 658
= 3023 8
+ 1715 1715
= 3025 1373
imp 3024 3026
imp 1359 3027
all 3028
+ 683 683
= 3030 8
+ 1723 1723
= 3032 237
imp 3031 3033
imp 1378 3034
all 3035
all 3036
+ 2834 104
= 3038 8
+ 51 2834
+ 3040 709
= 3041 237
imp 3039 3042
imp 1378 3043
all 3044
all 3045
all 3046
spec 1406 610 1407
spec 3047 610 3048
spec 3037 1 3049
spec 3029 610 3050
spec 3022 227 3051
mp 1359 3052 1413
+ 1004 1004
= 3054 1004
imp 1359 3055
imp 1359 3056
= 1358 8
= 3054 1373
imp 3058 3059
imp 1359 3060
all 3061
= 3054 237
imp 3058 3063
imp 1378 3064
all 3065
all 3066
= 2733 8
+ 1004 709
= 3069 237
imp 3068 3070
imp 1378 3071
all 3072
all 3073
all 3074
spec 1406 1 1407
spec 3075 1 3076
spec 3067 1 3077
spec 3062 1 3078
spec 3057 226 3079
mp 1359 3080 1413
mp 1359 3081 1413
mp 3016 3053 3082
mp 2977 3014 3083
mp 2938 2975 3084
mp 2899 2936 3085
mp 2857 2897 3086
mp 2803 2855 3087
= 119 2800
= 0 2799
+ 584 2804
= 8 3091
+ 3091 0
= 384 3093
imp 2331 3094
imp 3092 3095
= 531 11
imp 1045 3097
imp 40 3098
all 3099
spec 214 0 487
spec 213 119 3101
spec 3100 2799 3102
spec 3096 2800 3103
= 0 3091
= 3091 0
add0 0
law 3107
+ 0 2798
+ 8 2804
= 3110 11
= 2804 0
+ 1 2353
+ 1 2360
= 3114 5
refl 3113
law 3116
subst 3115 2353 1 2701 3117
= 2804 2705
refl 2798
law 3120
subst 3119 606 1 2778 3121
subst 3112 3113 1358 3118 3122
subst 3112 1358 1 2635 3123
refl 3109
law 3125
subst 3111 2798 1 3124 3126
+ 0 2804
= 3091 3128
spec 59 0 487
refl 2799
law 3131
subst 3129 58 0 3130 3132
subst 3106 3109 2 3127 3133
subst 3106 2 0 3108 3134
subst 3105 2799 0 3135 3132
mp 3090 3104 3136
+ 606 1815
= 0 3138
= 3138 0
+ 1 119
spec 6 119 487
+ 1 1803
+ 1 1815
= 3144 5
= 1815 0
+ 1 1802
+ 1 1814
= 3148 5
= 1814 0
+ 1 1801
+ 1 1813
= 3152 5
= 1813 0
+ 1 1800
+ 1 1812
= 3156 5
= 1812 0
+ 119 1
add0 119
law 3160
+ 119 1479
+ 227 1490
+ 227 0
= 3163 3164
refl 3162
law 3166
subst 3165 1479 1 2668 3167
= 1812 2672
spec 59 119 487
refl 1800
law 3171
subst 3169 587 119 3170 3172
subst 3158 3162 3159 3168 3173
subst 3158 3159 119 3161 3174
refl 3155
law 3176
subst 3157 1800 119 3175 3177
+ 0 1812
= 1813 3179
refl 1801
law 3181
subst 3180 607 1 2685 3182
subst 3154 3155 3141 3178 3183
subst 3154 3141 119 3142 3184
refl 3151
law 3186
subst 3153 1801 119 3185 3187
+ 0 1813
= 1814 3189
refl 1802
law 3191
subst 3190 219 1 2696 3192
subst 3150 3151 3141 3188 3193
subst 3150 3141 119 3142 3194
refl 3147
law 3196
subst 3149 1802 119 3195 3197
+ 0 1814
= 1815 3199
refl 1803
law 3201
subst 3200 606 1 2778 3202
subst 3146 3147 3141 3198 3203
subst 3146 3141 119 3142 3204
refl 3143
law 3206
subst 3145 1803 119 3205 3207
+ 0 1815
= 3138 3209
refl 2800
law 3211
subst 3210 51 1 2718 3212
subst 3140 3143 3141 3208 3213
subst 3140 3141 119 3142 3214
subst 3139 2800 119 3215 3212
mp 3089 3137 3216
subst 2058 2801 1804 3088 3217
mp 2054 2797 3218
subst 1794 1805 1478 2053 3219
mp 1769 1793 3220
+ 606 1494
= 0 3222
= 3222 0
+ 1 20
spec 6 20 487
+ 1 1483
+ 1 1494
= 3228 5
= 1494 0
+ 1 1482
+ 1 1493
= 3232 5
= 1493 0
+ 20 1
add0 20
law 3236
+ 20 1481
+ 104 1492
= 3239 105
refl 3238
law 3241
subst 3240 1481 1 2690 3242
= 1493 2694
spec 59 20 487
refl 1482
law 3246
subst 3244 585 20 3245 3247
subst 3234 3238 3235 3243 3248
subst 3234 3235 20 3237 3249
refl 3231
law 3251
subst 3233 1482 20 3250 3252
+ 0 1493
= 1494 3254
refl 1483
law 3256
subst 3255 606 1 2778 3257
subst 3230 3231 3225 3253 3258
subst 3230 3225 20 3226 3259
refl 3227
law 3261
subst 3229 1483 20 3260 3262
+ 0 1494
= 3222 3264
refl 1484
law 3266
subst 3265 51 1 2718 3267
subst 3224 3227 3225 3263 3268
subst 3224 3225 20 3226 3269
subst 3223 1484 20 3270 3267
mp 1768 3221 3271
subst 1475 1485 1079 1767 3272
mp 1451 1474 3273
+ 606 1101
= 0 3275
= 3275 0
+ 1 226
spec 6 226 487
+ 1 1085
+ 1 1101
= 3281 5
= 1101 0
+ 1 1084
+ 1 1100
= 3285 5
= 1100 0
+ 1 1083
+ 1 1099
= 3289 5
= 1099 0
+ 1 1082
+ 1 1098
= 3293 5
= 1098 0
+ 1 1081
+ 1 1097
= 3297 5
= 1097 0
+ 1 1080
+ 1 1096
= 3301 5
= 1096 0
+ 226 1
add0 226
law 3305
= 1096 2
spec 59 226 487
refl 1080
law 3309
subst 3307 589 226 3308 3310
subst 3303 3304 226 3306 3311
refl 3300
law 3313
subst 3302 1080 226 3312 3314
+ 0 1096
= 1097 3316
refl 1081
law 3318
subst 3317 599 1 2663 3319
subst 3299 3300 3278 3315 3320
subst 3299 3278 226 3279 3321
refl 3296
law 3323
subst 3298 1081 226 3322 3324
+ 0 1097
= 1098 3326
refl 1082
law 3328
subst 3327 608 1 2674 3329
subst 3295 3296 3278 3325 3330
subst 3295 3278 226 3279 3331
refl 3292
law 3333
subst 3294 1082 226 3332 3334
+ 0 1098
= 1099 3336
refl 1083
law 3338
subst 3337 607 1 2685 3339
subst 3291 3292 3278 3335 3340
subst 3291 3278 226 3279 3341
refl 3288
law 3343
subst 3290 1083 226 3342 3344
+ 0 1099
= 1100 3346
refl 1084
law 3348
subst 3347 219 1 2696 3349
subst 3287 3288 3278 3345 3350
subst 3287 3278 226 3279 3351
refl 3284
law 3353
subst 3286 1084 226 3352 3354
+ 0 1100
= 1101 3356
refl 1085
law 3358
subst 3357 606 1 2778 3359
subst 3283 3284 3278 3355 3360
subst 3283 3278 226 3279 3361
refl 3280
law 3363
subst 3282 1085 226 3362 3364
+ 0 1101
= 3275 3366
refl 1086
law 3368
subst 3367 51 1 2718 3369
subst 3277 3280 3278 3365 3370
subst 3277 3278 226 3279 3371
subst 3276 1086 226 3372 3369
mp 1450 3274 3373
subst 1072 1087 605 1449 3374
mp 1042 1071 3375
+ 606 635
= 0 3377
= 3377 0
spec 6 227 487
+ 1 615
+ 1 635
= 3382 5
= 635 0
+ 1 614
+ 1 634
= 3386 5
= 634 0
+ 1 613
+ 1 633
= 3390 5
= 633 0
+ 1 612
+ 1 632
= 3394 5
= 632 0
+ 1 611
+ 1 631
= 3398 5
= 631 0
+ 227 1
add0 227
law 3402
+ 227 610
+ 226 630
= 3405 470
refl 3404
law 3407
subst 3406 610 1 2657 3408
= 631 2661
spec 59 227 487
refl 611
law 3412
subst 3410 588 227 3411 3413
subst 3400 3404 3401 3409 3414
subst 3400 3401 227 3403 3415
refl 3397
law 3417
subst 3399 611 227 3416 3418
+ 0 631
= 632 3420
refl 612
law 3422
subst 3421 608 1 2674 3423
subst 3396 3397 983 3419 3424
subst 3396 983 227 3380 3425
refl 3393
law 3427
subst 3395 612 227 3426 3428
+ 0 632
= 633 3430
refl 613
law 3432
subst 3431 607 1 2685 3433
subst 3392 3393 983 3429 3434
subst 3392 983 227 3380 3435
refl 3389
law 3437
subst 3391 613 227 3436 3438
+ 0 633
= 634 3440
refl 614
law 3442
subst 3441 219 1 2696 3443
subst 3388 3389 983 3439 3444
subst 3388 983 227 3380 3445
refl 3385
law 3447
subst 3387 614 227 3446 3448
+ 0 634
= 635 3450
refl 615
law 3452
subst 3451 606 1 2778 3453
subst 3384 3385 983 3449 3454
subst 3384 983 227 3380 3455
refl 3381
law 3457
subst 3383 615 227 3456 3458
+ 0 635
= 3377 3460
refl 616
law 3462
subst 3461 51 1 2718 3463
subst 3379 3381 983 3459 3464
subst 3379 983 227 3380 3465
subst 3378 616 227 3466 3463
mp 1041 3376 3467
subst 598 617 596 1040 3468
refl 574
law 3470
subst 597 574 596 3469 3471
+ 51 2798
+ 596 3473
+ 595 2798
= 3475 595
+ 641 2804
= 3477 641
+ 51 2804
+ 646 3479
= 3480 646
imp 3478 3481
imp 621 3482
+ 622 651
+ 589 3484
+ 588 3485
+ 587 3486
+ 586 3487
+ 3488 2813
= 3489 8
+ 58 3488
+ 51 2813
+ 3491 3492
= 3493 669
imp 3490 3494
imp 621 3495
all 3496
+ 650 676
+ 622 3498
+ 589 3499
+ 588 3500
+ 587 3501
+ 3502 2823
= 3503 8
+ 58 3502
+ 51 2823
+ 3505 3506
= 3507 237
imp 3504 3508
imp 674 3509
all 3510
all 3511
+ 675 700
+ 650 3513
+ 622 3514
+ 589 3515
+ 588 3516
+ 3517 104
= 3518 8
+ 58 3517
+ 3520 709
= 3521 237
imp 3519 3522
imp 674 3523
all 3524
all 3525
all 3526
spec 725 595 738
spec 3527 2798 3528
spec 3512 54 3529
spec 3497 595 3530
spec 3483 0 3531
mp 621 3532 744
+ 594 2353
= 3534 594
+ 640 2360
= 3536 640
+ 753 2860
= 3538 753
imp 3537 3539
imp 621 3540
+ 3487 2371
= 3542 8
+ 58 3487
+ 3544 2867
= 3545 669
imp 3543 3546
imp 621 3547
all 3548
+ 3501 2383
= 3550 8
+ 58 3501
+ 3552 2875
= 3553 237
imp 3551 3554
imp 674 3555
all 3556
all 3557
+ 3516 104
= 3559 8
+ 58 3516
+ 3561 709
= 3562 237
imp 3560 3563
imp 674 3564
all 3565
all 3566
all 3567
spec 725 594 738
spec 3568 2353 3569
spec 3558 54 3570
spec 3549 594 3571
spec 3541 8 3572
mp 621 3573 744
+ 593 1481
= 3575 593
+ 639 1492
= 3577 639
+ 799 2459
= 3579 799
imp 3578 3580
imp 621 3581
+ 3486 1507
= 3583 8
+ 58 3486
+ 3585 2466
= 3586 669
imp 3584 3587
imp 621 3588
all 3589
+ 3500 1523
= 3591 8
+ 58 3500
+ 3593 2474
= 3594 237
imp 3592 3595
imp 674 3596
all 3597
all 3598
+ 3515 104
= 3600 8
+ 58 3515
+ 3602 709
= 3603 237
imp 3601 3604
imp 674 3605
all 3606
all 3607
all 3608
spec 725 593 738
spec 3609 1481 3610
spec 3599 54 3611
spec 3590 593 3612
spec 3582 20 3613
mp 621 3614 744
+ 592 1480
= 3616 592
+ 638 1491
= 3618 638
+ 845 1646
= 3620 845
imp 3619 3621
imp 621 3622
+ 3485 1506
= 3624 8
+ 58 3485
+ 3626 1653
= 3627 669
imp 3625 3628
imp 621 3629
all 3630
+ 3499 1522
= 3632 8
+ 58 3499
+ 3634 1661
= 3635 237
imp 3633 3636
imp 674 3637
all 3638
all 3639
+ 3514 104
= 3641 8
+ 58 3514
+ 3643 709
= 3644 237
imp 3642 3645
imp 674 3646
all 3647
all 3648
all 3649
spec 725 592 738
spec 3650 1480 3651
spec 3640 54 3652
spec 3631 592 3653
spec 3623 104 3654
mp 621 3655 744
+ 591 1479
= 3657 591
+ 637 1490
= 3659 637
+ 891 1677
= 3661 891
imp 3660 3662
imp 621 3663
+ 3484 1505
= 3665 8
+ 58 3484
+ 3667 1684
= 3668 669
imp 3666 3669
imp 621 3670
all 3671
+ 3498 1521
= 3673 8
+ 58 3498
+ 3675 1692
= 3676 237
imp 3674 3677
imp 674 3678
all 3679
all 3680
+ 3513 104
= 3682 8
+ 58 3513
+ 3684 709
= 3685 237
imp 3683 3686
imp 674 3687
all 3688
all 3689
all 3690
spec 725 591 738
spec 3691 1479 3692
spec 3681 54 3693
spec 3672 591 3694
spec 3664 119 3695
mp 621 3696 744
+ 939 1708
= 3698 939
imp 935 3699
imp 621 3700
+ 58 651
+ 3702 1715
= 3703 669
imp 944 3704
imp 621 3705
all 3706
+ 58 676
+ 3708 1723
= 3709 237
imp 954 3710
imp 674 3711
all 3712
all 3713
+ 58 700
+ 3715 709
= 3716 237
imp 964 3717
imp 674 3718
all 3719
all 3720
all 3721
spec 725 590 738
spec 3722 610 3723
spec 3714 54 3724
spec 3707 590 3725
spec 3701 227 3726
mp 621 3727 744
mp 931 3728 1034
mp 3658 3697 3729
mp 3617 3656 3730
mp 3576 3615 3731
mp 3535 3574 3732
mp 3476 3533 3733
= 1 3473
= 575 596
+ 584 641
= 496 3737
= 1 0
+ 3737 0
= 582 3740
imp 3739 3741
imp 3738 3742
= 528 8
+ 528 1
= 3745 11
imp 3739 3746
imp 3744 3747
all 3748
= 557 8
+ 557 20
= 3751 11
imp 207 3752
imp 3750 3753
all 3754
all 3755
spec 214 575 487
spec 3756 1 3757
spec 3749 596 3758
spec 3743 3473 3759
= 496 0
+ 54 506
+ 54 495
= 3763 0
+ 588 1080
+ 587 3765
+ 586 3766
+ 585 3767
+ 584 3768
+ 58 3769
+ 2352 3770
+ 2351 3769
= 3772 595
+ 589 1096
+ 588 3774
+ 587 3775
+ 586 3776
+ 585 3777
+ 2359 3778
= 3779 641
+ 58 3778
+ 2364 3781
= 3782 646
imp 3780 3783
imp 933 3784
+ 622 1116
+ 589 3786
+ 588 3787
+ 587 3788
+ 586 3789
+ 2370 3790
= 3791 8
+ 58 3790
+ 2375 3793
= 3794 669
imp 3792 3795
imp 933 3796
all 3797
+ 650 1137
+ 622 3799
+ 589 3800
+ 588 3801
+ 587 3802
+ 2382 3803
= 3804 8
+ 58 3803
+ 2387 3806
= 3807 237
imp 3805 3808
imp 952 3809
all 3810
all 3811
+ 2398 966
= 3813 237
imp 2397 3814
imp 952 3815
all 3816
all 3817
all 3818
spec 982 2351 995
spec 3819 3769 3820
spec 3812 54 3821
spec 3798 595 3822
spec 3785 0 3823
mp 933 3824 1001
+ 2082 3768
= 3826 594
+ 2093 3777
= 3828 640
+ 58 3777
+ 2416 3830
= 3831 753
imp 3829 3832
imp 933 3833
+ 2107 3789
= 3835 8
+ 58 3789
+ 2424 3837
= 3838 669
imp 3836 3839
imp 933 3840
all 3841
+ 2122 3802
= 3843 8
+ 58 3802
+ 2433 3845
= 3846 237
imp 3844 3847
imp 952 3848
all 3849
all 3850
spec 2448 3768 2449
spec 3851 54 3852
spec 3842 594 3853
spec 3834 8 3854
mp 933 3855 1001
+ 2081 3767
= 3857 593
+ 2092 3776
= 3859 639
+ 58 3776
+ 2205 3861
= 3862 799
imp 3860 3863
imp 933 3864
+ 2106 3788
= 3866 8
+ 58 3788
+ 2213 3868
= 3869 669
imp 3867 3870
imp 933 3871
all 3872
+ 2121 3801
= 3874 8
+ 58 3801
+ 2222 3876
= 3877 237
imp 3875 3878
imp 952 3879
all 3880
all 3881
+ 2232 966
= 3883 237
imp 2231 3884
imp 952 3885
all 3886
all 3887
all 3888
spec 982 2081 995
spec 3889 3767 3890
spec 3882 54 3891
spec 3873 593 3892
spec 3865 20 3893
mp 933 3894 1001
+ 1795 3766
= 3896 592
+ 1808 3775
= 3898 638
+ 58 3775
+ 2250 3900
= 3901 845
imp 3899 3902
imp 933 3903
+ 1824 3787
= 3905 8
+ 58 3787
+ 2258 3907
= 3908 669
imp 3906 3909
imp 933 3910
all 3911
+ 1841 3800
= 3913 8
+ 58 3800
+ 2267 3915
= 3916 237
imp 3914 3917
imp 952 3918
all 3919
all 3920
spec 2282 3766 2283
spec 3921 54 3922
spec 3912 592 3923
spec 3904 104 3924
mp 933 3925 1001
+ 1074 3765
= 3927 591
+ 1091 3774
= 3929 637
+ 58 3774
+ 2014 3931
= 3932 891
imp 3930 3933
imp 933 3934
+ 1111 3786
= 3936 8
+ 58 3786
+ 2020 3938
= 3939 669
imp 3937 3940
imp 933 3941
all 3942
+ 1132 3799
= 3944 8
+ 58 3799
+ 2027 3946
= 3947 237
imp 3945 3948
imp 952 3949
all 3950
all 3951
spec 2042 3765 2043
spec 3952 54 3953
spec 3943 591 3954
spec 3935 119 3955
mp 933 3956 1001
+ 58 1096
+ 1362 3958
= 3959 939
imp 1361 3960
imp 933 3961
+ 58 1116
+ 1370 3963
= 3964 669
imp 1369 3965
imp 933 3966
all 3967
+ 58 1137
+ 1381 3969
= 3970 237
imp 1380 3971
imp 952 3972
all 3973
all 3974
+ 1391 966
= 3976 237
imp 1390 3977
imp 952 3978
all 3979
all 3980
all 3981
spec 982 1073 995
spec 3982 1080 3983
spec 3975 54 3984
spec 3968 590 3985
spec 3962 227 3986
mp 933 3987 1001
mp 1357 3988 1443
mp 3928 3957 3989
mp 3897 3926 3990
mp 3858 3895 3991
mp 3827 3856 3992
mp 3773 3825 3993
= 506 3770
= 495 0
= 3763 2522
imp 3996 3997
imp 2521 3998
= 527 0
+ 54 527
= 4001 11
imp 4000 4002
imp 2526 4003
all 4004
spec 2535 506 2536
spec 4005 2352 4006
spec 3999 3770 4007
mp 2519 4008 2616
+ 587 611
+ 586 4010
+ 585 4011
+ 584 4012
+ 58 4013
+ 4014 1086
+ 4013 1085
= 4016 3769
+ 588 631
+ 587 4018
+ 586 4019
+ 585 4020
+ 4021 1101
= 4022 3778
+ 58 4021
+ 4024 1105
= 4025 3781
imp 4023 4026
imp 621 4027
+ 589 659
+ 588 4029
+ 587 4030
+ 586 4031
+ 4032 1121
= 4033 8
+ 58 4032
+ 4035 1125
= 4036 669
imp 4034 4037
imp 621 4038
all 4039
+ 622 684
+ 589 4041
+ 588 4042
+ 587 4043
+ 4044 1142
= 4045 8
+ 58 4044
+ 4047 1146
= 4048 237
imp 4046 4049
imp 674 4050
all 4051
all 4052
+ 675 2834
+ 650 4054
+ 622 4055
+ 589 4056
+ 588 4057
+ 4058 104
= 4059 8
+ 58 4058
+ 4061 709
= 4062 237
imp 4060 4063
imp 674 4064
all 4065
all 4066
all 4067
spec 725 4013 738
spec 4068 1085 4069
spec 4053 54 4070
spec 4040 3769 4071
spec 4028 0 4072
mp 621 4073 744
+ 4012 1084
= 4075 3768
+ 4020 1100
= 4077 3777
+ 58 4020
+ 4079 1181
= 4080 3830
imp 4078 4081
imp 621 4082
+ 4031 1120
= 4084 8
+ 58 4031
+ 4086 1189
= 4087 669
imp 4085 4088
imp 621 4089
all 4090
+ 4043 1141
= 4092 8
+ 58 4043
+ 4094 1198
= 4095 237
imp 4093 4096
imp 674 4097
all 4098
all 4099
+ 4057 104
= 4101 8
+ 58 4057
+ 4103 709
= 4104 237
imp 4102 4105
imp 674 4106
all 4107
all 4108
all 4109
spec 725 4012 738
spec 4110 1084 4111
spec 4100 54 4112
spec 4091 3768 4113
spec 4083 8 4114
mp 621 4115 744
+ 4011 1083
= 4117 3767
+ 4019 1099
= 4119 3776
+ 58 4019
+ 4121 1226
= 4122 3861
imp 4120 4123
imp 621 4124
+ 4030 1119
= 4126 8
+ 58 4030
+ 4128 1234
= 4129 669
imp 4127 4130
imp 621 4131
all 4132
+ 4042 1140
= 4134 8
+ 58 4042
+ 4136 1243
= 4137 237
imp 4135 4138
imp 674 4139
all 4140
all 4141
+ 4056 104
= 4143 8
+ 58 4056
+ 4145 709
= 4146 237
imp 4144 4147
imp 674 4148
all 4149
all 4150
all 4151
spec 725 4011 738
spec 4152 1083 4153
spec 4142 54 4154
spec 4133 3767 4155
spec 4125 20 4156
mp 621 4157 744
+ 4010 1082
= 4159 3766
+ 4018 1098
= 4161 3775
+ 58 4018
+ 4163 1271
= 4164 3900
imp 4162 4165
imp 621 4166
+ 4029 1118
= 4168 8
+ 58 4029
+ 4170 1279
= 4171 669
imp 4169 4172
imp 621 4173
all 4174
+ 4041 1139
= 4176 8
+ 58 4041
+ 4178 1288
= 4179 237
imp 4177 4180
imp 674 4181
all 4182
all 4183
+ 4055 104
= 4185 8
+ 58 4055
+ 4187 709
= 4188 237
imp 4186 4189
imp 674 4190
all 4191
all 4192
all 4193
spec 725 4010 738
spec 4194 1082 4195
spec 4184 54 4196
spec 4175 3766 4197
spec 4167 104 4198
mp 621 4199 744
+ 611 1081
= 4201 3765
+ 631 1097
= 4203 3774
+ 58 631
+ 4205 1316
= 4206 3931
imp 4204 4207
imp 621 4208
+ 659 1117
= 4210 8
+ 58 659
+ 4212 1324
= 4213 669
imp 4211 4214
imp 621 4215
all 4216
+ 684 1138
= 4218 8
+ 58 684
+ 4220 1333
= 4221 237
imp 4219 4222
imp 674 4223
all 4224
all 4225
+ 4054 104
= 4227 8
+ 58 4054
+ 4229 709
= 4230 237
imp 4228 4231
imp 674 4232
all 4233
all 4234
all 4235
spec 725 611 738
spec 4236 1081 4237
spec 4226 54 4238
spec 4217 3765 4239
spec 4209 119 4240
mp 621 4241 744
+ 610 1080
= 4243 1080
+ 630 1096
= 4245 1096
+ 937 1363
= 4247 3958
imp 4246 4248
imp 621 4249
+ 658 1116
= 4251 8
+ 946 1371
= 4253 669
imp 4252 4254
imp 621 4255
all 4256
+ 683 1137
= 4258 8
+ 956 1382
= 4260 237
imp 4259 4261
imp 674 4262
all 4263
all 4264
+ 58 2834
+ 4266 709
= 4267 237
imp 3039 4268
imp 674 4269
all 4270
all 4271
all 4272
spec 725 610 738
spec 4273 1080 4274
spec 4265 54 4275
spec 4257 1080 4276
spec 4250 227 4277
mp 621 4278 744
+ 1004 1416
= 4280 1416
imp 1359 4281
imp 933 4282
= 4280 669
imp 3058 4284
imp 933 4285
all 4286
= 4280 237
imp 3058 4288
imp 952 4289
all 4290
all 4291
+ 1004 966
= 4293 237
imp 3068 4294
imp 952 4295
all 4296
all 4297
all 4298
spec 982 1 995
spec 4299 1 4300
spec 4292 54 4301
spec 4287 1 4302
spec 4283 226 4303
mp 933 4304 1001
mp 1359 4305 1413
mp 4244 4279 4306
mp 4202 4242 4307
mp 4160 4200 4308
mp 4118 4158 4309
mp 4076 4116 4310
mp 4017 4074 4311
= 505 4014
+ 584 4021
= 494 4314
+ 4314 0
= 495 4316
imp 1051 4317
imp 4315 4318
= 526 8
= 527 11
imp 1459 4321
imp 4320 4322
all 4323
= 555 8
+ 555 20
= 4326 11
imp 207 4327
imp 4325 4328
all 4329
all 4330
spec 214 505 487
spec 4331 226 4332
spec 4324 4014 4333
spec 4319 1086 4334
= 494 0
+ 586 612
+ 585 4337
+ 584 4338
+ 58 4339
+ 4340 2800
+ 4339 1803
= 4342 4013
+ 587 632
+ 586 4344
+ 585 4345
+ 4346 1815
= 4347 4021
+ 58 4346
+ 4349 2808
= 4350 4024
imp 4348 4351
imp 621 4352
+ 588 660
+ 587 4354
+ 586 4355
+ 4356 1831
= 4357 8
+ 58 4356
+ 4359 2817
= 4360 669
imp 4358 4361
imp 621 4362
all 4363
+ 589 685
+ 588 4365
+ 587 4366
+ 4367 1848
= 4368 8
+ 58 4367
+ 4370 2827
= 4371 237
imp 4369 4372
imp 674 4373
all 4374
all 4375
+ 657 4054
+ 622 4377
+ 589 4378
+ 588 4379
+ 4380 104
= 4381 8
+ 58 4380
+ 4383 709
= 4384 237
imp 4382 4385
imp 674 4386
all 4387
all 4388
all 4389
spec 725 4339 738
spec 4390 1803 4391
spec 4376 54 4392
spec 4364 4013 4393
spec 4353 0 4394
mp 621 4395 744
+ 4338 1802
= 4397 4012
+ 4345 1814
= 4399 4020
+ 58 4345
+ 4401 1884
= 4402 4079
imp 4400 4403
imp 621 4404
+ 4355 1830
= 4406 8
+ 58 4355
+ 4408 1892
= 4409 669
imp 4407 4410
imp 621 4411
all 4412
+ 4366 1847
= 4414 8
+ 58 4366
+ 4416 1901
= 4417 237
imp 4415 4418
imp 674 4419
all 4420
all 4421
+ 4379 104
= 4423 8
+ 58 4379
+ 4425 709
= 4426 237
imp 4424 4427
imp 674 4428
all 4429
all 4430
all 4431
spec 725 4338 738
spec 4432 1802 4433
spec 4422 54 4434
spec 4413 4012 4435
spec 4405 8 4436
mp 621 4437 744
+ 4337 1801
= 4439 4011
+ 4344 1813
= 4441 4019
+ 58 4344
+ 4443 1929
= 4444 4121
imp 4442 4445
imp 621 4446
+ 4354 1829
= 4448 8
+ 58 4354
+ 4450 1937
= 4451 669
imp 4449 4452
imp 621 4453
all 4454
+ 4365 1846
= 4456 8
+ 58 4365
+ 4458 1946
= 4459 237
imp 4457 4460
imp 674 4461
all 4462
all 4463
+ 4378 104
= 4465 8
+ 58 4378
+ 4467 709
= 4468 237
imp 4466 4469
imp 674 4470
all 4471
all 4472
all 4473
spec 725 4337 738
spec 4474 1801 4475
spec 4464 54 4476
spec 4455 4011 4477
spec 4447 20 4478
mp 621 4479 744
+ 612 1800
= 4481 4010
+ 632 1812
= 4483 4018
+ 58 632
+ 4485 1974
= 4486 4163
imp 4484 4487
imp 621 4488
+ 660 1828
= 4490 8
+ 58 660
+ 4492 1982
= 4493 669
imp 4491 4494
imp 621 4495
all 4496
+ 685 1845
= 4498 8
+ 58 685
+ 4500 1991
= 4501 237
imp 4499 4502
imp 674 4503
all 4504
all 4505
+ 4377 104
= 4507 8
+ 58 4377
+ 4509 709
= 4510 237
imp 4508 4511
imp 674 4512
all 4513
all 4514
all 4515
spec 725 612 738
spec 4516 1800 4517
spec 4506 54 4518
spec 4497 4010 4519
spec 4489 104 4520
mp 621 4521 744
+ 611 1479
= 4523 611
+ 631 1490
= 4525 631
+ 889 2015
= 4527 4205
imp 4526 4528
imp 933 4529
+ 659 1505
= 4531 8
+ 898 2021
= 4533 669
imp 4532 4534
imp 933 4535
all 4536
+ 684 1521
= 4538 8
+ 907 2028
= 4540 237
imp 4539 4541
imp 952 4542
all 4543
all 4544
+ 51 4054
+ 4546 966
= 4547 237
imp 4228 4548
imp 952 4549
all 4550
all 4551
all 4552
spec 982 611 995
spec 4553 1479 4554
spec 4545 54 4555
spec 4537 611 4556
spec 4530 119 4557
mp 933 4558 1001
+ 937 1708
= 4560 937
imp 3018 4561
imp 621 4562
+ 946 1715
= 4564 669
imp 3024 4565
imp 621 4566
all 4567
+ 956 1723
= 4569 237
imp 3031 4570
imp 674 4571
all 4572
all 4573
spec 4273 610 4274
spec 4574 54 4575
spec 4568 610 4576
spec 4563 227 4577
mp 621 4578 744
mp 3016 4579 3082
mp 4524 4559 4580
mp 4482 4522 4581
mp 4440 4480 4582
mp 4398 4438 4583
mp 4343 4396 4584
= 504 4340
+ 584 4346
= 493 4587
+ 4587 0
= 494 4589
imp 2331 4590
imp 4588 4591
= 525 8
= 526 11
imp 1045 4594
imp 4593 4595
all 4596
= 554 8
+ 554 20
= 4599 11
imp 207 4600
imp 4598 4601
all 4602
all 4603
spec 214 504 487
spec 4604 119 4605
spec 4597 4340 4606
spec 4592 2800 4607
= 493 0
+ 585 2085
+ 584 4610
+ 58 4611
+ 4612 616
+ 4611 615
= 4614 4339
+ 586 2095
+ 585 4616
+ 4617 635
= 4618 4346
+ 58 4617
+ 4620 644
= 4621 4349
imp 4619 4622
imp 621 4623
+ 587 2109
+ 586 4625
+ 4626 663
= 4627 8
+ 58 4626
+ 4629 667
= 4630 669
imp 4628 4631
imp 621 4632
all 4633
+ 588 2124
+ 587 4635
+ 4636 688
= 4637 8
+ 58 4636
+ 4639 692
= 4640 237
imp 4638 4641
imp 674 4642
all 4643
all 4644
+ 622 2836
+ 589 4646
+ 588 4647
+ 4648 104
= 4649 8
+ 58 4648
+ 4651 709
= 4652 237
imp 4650 4653
imp 674 4654
all 4655
all 4656
all 4657
spec 725 4611 738
spec 4658 615 4659
spec 4645 54 4660
spec 4634 4339 4661
spec 4624 0 4662
mp 621 4663 744
+ 4610 614
= 4665 4338
+ 4616 634
= 4667 4345
+ 58 4616
+ 4669 751
= 4670 4401
imp 4668 4671
imp 621 4672
+ 4625 662
= 4674 8
+ 58 4625
+ 4676 760
= 4677 669
imp 4675 4678
imp 621 4679
all 4680
+ 4635 687
= 4682 8
+ 58 4635
+ 4684 769
= 4685 237
imp 4683 4686
imp 674 4687
all 4688
all 4689
+ 4647 104
= 4691 8
+ 58 4647
+ 4693 709
= 4694 237
imp 4692 4695
imp 674 4696
all 4697
all 4698
all 4699
spec 725 4610 738
spec 4700 614 4701
spec 4690 54 4702
spec 4681 4338 4703
spec 4673 8 4704
mp 621 4705 744
+ 2085 613
= 4707 4337
+ 2095 633
= 4709 4344
+ 58 2095
+ 4711 797
= 4712 4443
imp 4710 4713
imp 621 4714
+ 2109 661
= 4716 8
+ 58 2109
+ 4718 806
= 4719 669
imp 4717 4720
imp 621 4721
all 4722
+ 2124 686
= 4724 8
+ 58 2124
+ 4726 815
= 4727 237
imp 4725 4728
imp 674 4729
all 4730
all 4731
+ 4646 104
= 4733 8
+ 58 4646
+ 4735 709
= 4736 237
imp 4734 4737
imp 674 4738
all 4739
all 4740
all 4741
spec 725 2085 738
spec 4742 613 4743
spec 4732 54 4744
spec 4723 4337 4745
spec 4715 20 4746
mp 621 4747 744
+ 1480 612
= 4749 612
+ 1491 632
= 4751 632
+ 2251 843
= 4753 4485
imp 4752 4754
imp 621 4755
+ 1506 660
= 4757 8
+ 2259 852
= 4759 669
imp 4758 4760
imp 621 4761
all 4762
+ 1522 685
= 4764 8
+ 2268 861
= 4766 237
imp 4765 4767
imp 674 4768
all 4769
all 4770
+ 58 2836
+ 4772 709
= 4773 237
imp 2961 4774
imp 674 4775
all 4776
all 4777
all 4778
spec 725 1480 738
spec 4779 612 4780
spec 4771 54 4781
spec 4763 612 4782
spec 4756 104 4783
mp 621 4784 744
+ 1479 611
= 4786 611
+ 1490 631
= 4788 631
+ 1677 889
= 4790 889
imp 4789 4791
imp 1359 4792
+ 1505 659
= 4794 8
+ 1684 898
= 4796 1373
imp 4795 4797
imp 1359 4798
all 4799
+ 1521 684
= 4801 8
+ 1692 907
= 4803 237
imp 4802 4804
imp 1378 4805
all 4806
all 4807
+ 3001 709
= 4809 237
imp 3000 4810
imp 1378 4811
all 4812
all 4813
all 4814
spec 1406 1479 1407
spec 4815 611 4816
spec 4808 1 4817
spec 4800 611 4818
spec 4793 119 4819
mp 1359 4820 1413
+ 1708 937
= 4822 937
imp 3018 4823
imp 933 4824
+ 1715 946
= 4826 669
imp 3024 4827
imp 933 4828
all 4829
+ 1723 956
= 4831 237
imp 3031 4832
imp 952 4833
all 4834
all 4835
+ 3040 966
= 4837 237
imp 3039 4838
imp 952 4839
all 4840
all 4841
all 4842
spec 982 610 995
spec 4843 610 4844
spec 4836 54 4845
spec 4830 610 4846
spec 4825 227 4847
mp 933 4848 1001
mp 3016 4849 3082
mp 4787 4821 4850
mp 4750 4785 4851
mp 4708 4748 4852
mp 4666 4706 4853
mp 4615 4664 4854
= 503 4612
+ 584 4617
= 492 4857
+ 4857 0
= 493 4859
imp 1045 4860
imp 4858 4861
= 524 8
= 525 11
imp 1051 4864
imp 4863 4865
all 4866
= 553 8
+ 553 20
= 4869 11
imp 207 4870
imp 4868 4871
all 4872
all 4873
spec 214 503 487
spec 4874 227 4875
spec 4867 4612 4876
spec 4862 616 4877
= 492 0
+ 584 1482
+ 58 4880
+ 4881 2088
+ 4880 2087
= 4883 4611
+ 585 1493
+ 4885 2097
= 4886 4617
+ 58 4885
+ 4888 2101
= 4889 4620
imp 4887 4890
imp 621 4891
+ 586 1508
+ 4893 2111
= 4894 8
+ 58 4893
+ 4896 2115
= 4897 669
imp 4895 4898
imp 621 4899
all 4900
+ 587 1524
+ 4902 2126
= 4903 8
+ 58 4902
+ 4905 2130
= 4906 237
imp 4904 4907
imp 674 4908
all 4909
all 4910
+ 589 2837
+ 588 4912
+ 4913 104
= 4914 8
+ 58 4913
+ 4916 709
= 4917 237
imp 4915 4918
imp 674 4919
all 4920
all 4921
all 4922
spec 725 4880 738
spec 4923 2087 4924
spec 4911 54 4925
spec 4901 4611 4926
spec 4892 0 4927
mp 621 4928 744
+ 1482 2086
= 4930 4610
+ 1493 2096
= 4932 4616
+ 58 1493
+ 4934 2161
= 4935 4669
imp 4933 4936
imp 621 4937
+ 1508 2110
= 4939 8
+ 58 1508
+ 4941 2169
= 4942 669
imp 4940 4943
imp 621 4944
all 4945
+ 1524 2125
= 4947 8
+ 58 1524
+ 4949 2178
= 4950 237
imp 4948 4951
imp 674 4952
all 4953
all 4954
+ 4912 104
= 4956 8
+ 58 4912
+ 4958 709
= 4959 237
imp 4957 4960
imp 674 4961
all 4962
all 4963
all 4964
spec 725 1482 738
spec 4965 2086 4966
spec 4955 54 4967
spec 4946 4610 4968
spec 4938 8 4969
mp 621 4970 744
+ 1481 2085
= 4972 2085
+ 1492 2095
= 4974 2095
+ 1604 2206
= 4976 4711
imp 4975 4977
imp 621 4978
+ 1507 2109
= 4980 8
+ 1612 2214
= 4982 669
imp 4981 4983
imp 621 4984
all 4985
+ 1523 2124
= 4987 8
+ 1621 2223
= 4989 237
imp 4988 4990
imp 674 4991
all 4992
all 4993
+ 58 2837
+ 4995 709
= 4996 237
imp 2922 4997
imp 674 4998
all 4999
all 5000
all 5001
spec 725 1481 738
spec 5002 2085 5003
spec 4994 54 5004
spec 4986 2085 5005
spec 4979 20 5006
mp 621 5007 744
+ 1480 1480
= 5009 1480
+ 1491 1491
= 5011 1491
+ 1646 2251
= 5013 2251
imp 5012 5014
imp 933 5015
+ 1506 1506
= 5017 8
+ 1653 2259
= 5019 669
imp 5018 5020
imp 933 5021
all 5022
+ 1522 1522
= 5024 8
+ 1661 2268
= 5026 237
imp 5025 5027
imp 952 5028
all 5029
all 5030
+ 2962 966
= 5032 237
imp 2961 5033
imp 952 5034
all 5035
all 5036
all 5037
spec 982 1480 995
spec 5038 1480 5039
spec 5031 54 5040
spec 5023 1480 5041
spec 5016 104 5042
mp 933 5043 1001
+ 1677 1677
= 5045 1677
imp 2979 5046
imp 1359 5047
+ 1684 1684
= 5049 1373
imp 2985 5050
imp 1359 5051
all 5052
+ 1692 1692
= 5054 237
imp 2992 5055
imp 1378 5056
all 5057
all 5058
spec 4815 1479 4816
spec 5059 1 5060
spec 5053 1479 5061
spec 5048 119 5062
mp 1359 5063 1413
mp 2977 5064 3083
mp 5010 5044 5065
mp 4973 5008 5066
mp 4931 4971 5067
mp 4884 4929 5068
= 502 4881
+ 584 4885
= 491 5071
+ 5071 0
= 492 5073
imp 1778 5074
imp 5072 5075
= 523 8
= 524 11
imp 2331 5078
imp 5077 5079
all 5080
= 552 8
+ 552 20
= 5083 11
imp 207 5084
imp 5082 5085
all 5086
all 5087
spec 214 502 487
spec 5088 104 5089
spec 5081 4881 5090
spec 5076 2088 5091
= 491 0
+ 51 4880
+ 2799 5094
+ 2798 4880
= 5096 4880
+ 2804 4885
= 5098 4885
+ 51 4885
+ 2807 5100
= 5101 4888
imp 5099 5102
imp 621 5103
+ 2813 4893
= 5105 8
+ 51 4893
+ 2816 5107
= 5108 669
imp 5106 5109
imp 621 5110
all 5111
+ 2823 4902
= 5113 8
+ 51 4902
+ 2826 5115
= 5116 237
imp 5114 5117
imp 674 5118
all 5119
all 5120
spec 2849 4880 2850
spec 5121 54 5122
spec 5112 4880 5123
spec 5104 0 5124
mp 621 5125 744
+ 2353 1482
= 5127 1482
+ 2360 1493
= 5129 1493
+ 2860 4934
= 5131 4934
imp 5130 5132
imp 933 5133
+ 2371 1508
= 5135 8
+ 2867 4941
= 5137 669
imp 5136 5138
imp 933 5139
all 5140
+ 2383 1524
= 5142 8
+ 2875 4949
= 5144 237
imp 5143 5145
imp 952 5146
all 5147
all 5148
+ 2884 966
= 5150 237
imp 2883 5151
imp 952 5152
all 5153
all 5154
all 5155
spec 982 2353 995
spec 5156 1482 5157
spec 5149 54 5158
spec 5141 1482 5159
spec 5134 8 5160
mp 933 5161 1001
+ 1481 1481
= 5163 1481
+ 1492 1492
= 5165 1492
+ 2459 1604
= 5167 1604
imp 5166 5168
imp 933 5169
+ 1507 1507
= 5171 8
+ 2466 1612
= 5173 669
imp 5172 5174
imp 933 5175
all 5176
+ 1523 1523
= 5178 8
+ 2474 1621
= 5180 237
imp 5179 5181
imp 952 5182
all 5183
all 5184
+ 2923 966
= 5186 237
imp 2922 5187
imp 952 5188
all 5189
all 5190
all 5191
spec 982 1481 995
spec 5192 1481 5193
spec 5185 54 5194
spec 5177 1481 5195
spec 5170 20 5196
mp 933 5197 1001
+ 1646 1646
= 5199 1646
imp 5012 5200
imp 1359 5201
+ 1653 1653
= 5203 1373
imp 5018 5204
imp 1359 5205
all 5206
+ 1661 1661
= 5208 237
imp 5025 5209
imp 1378 5210
all 5211
all 5212
spec 2969 1480 2970
spec 5213 1 5214
spec 5207 1480 5215
spec 5202 104 5216
mp 1359 5217 1413
mp 5010 5218 5065
mp 5164 5198 5219
mp 5128 5162 5220
mp 5097 5126 5221
= 399 5094
= 490 0
= 491 3093
imp 5224 5225
imp 3092 5226
= 522 0
= 523 11
imp 5228 5229
imp 40 5230
all 5231
spec 213 399 3101
spec 5232 2799 5233
spec 5227 5094 5234
mp 3090 5235 3136
+ 2355 1484
+ 2354 1483
= 5238 4880
+ 2361 1494
= 5240 4885
+ 2365 1498
= 5242 5100
imp 5241 5243
imp 1359 5244
+ 2372 1509
= 5246 8
+ 2376 1513
= 5248 1373
imp 5247 5249
imp 1359 5250
all 5251
+ 2384 1525
= 5253 8
+ 2388 1529
= 5255 237
imp 5254 5256
imp 1378 5257
all 5258
all 5259
+ 588 2838
+ 5261 104
= 5262 8
+ 51 5261
+ 5264 709
= 5265 237
imp 5263 5266
imp 1378 5267
all 5268
all 5269
all 5270
spec 1406 2354 1407
spec 5271 1483 5272
spec 5260 1 5273
spec 5252 4880 5274
spec 5245 0 5275
mp 1359 5276 1413
+ 2417 1559
= 5278 4934
imp 5130 5279
imp 621 5280
+ 2425 1567
= 5282 669
imp 5136 5283
imp 621 5284
all 5285
+ 2434 1576
= 5287 237
imp 5143 5288
imp 674 5289
all 5290
all 5291
+ 58 2838
+ 5293 709
= 5294 237
imp 2883 5295
imp 674 5296
all 5297
all 5298
all 5299
spec 725 2353 738
spec 5300 1482 5301
spec 5292 54 5302
spec 5286 1482 5303
spec 5281 8 5304
mp 621 5305 744
mp 5128 5306 5220
mp 5239 5277 5307
= 20 2618
+ 2618 0
= 490 5310
imp 1772 5311
imp 5309 5312
= 522 11
imp 1778 5314
imp 206 5315
all 5316
= 119 8
= 125 11
imp 207 5319
imp 5318 5320
all 5321
all 5322
spec 214 8 487
spec 5323 20 5324
spec 5317 2355 5325
spec 5313 1484 5326
mp 2518 5327 2724
mp 1768 5328 3271
subst 5224 5237 5094 5308 5329
mp 5223 5236 5330
subst 5093 5095 4881 5222 5331
mp 5070 5092 5332
mp 2322 5333 2794
subst 4879 4882 4612 5069 5334
mp 4856 4878 5335
mp 1041 5336 3467
subst 4609 4613 4340 4855 5337
mp 4586 4608 5338
mp 3089 5339 3216
subst 4336 4341 4014 4585 5340
mp 4313 4335 5341
mp 1450 5342 3373
subst 3996 4015 3770 4312 5343
mp 3995 4009 5344
subst 3764 3771 596 3994 5345
spec 217 506 487
subst 3761 3762 596 5346 5347
mp 3736 3760 5348
= 1 2798
= 1 2542
imp 3739 5351
spec 223 1 2545
spec 5352 2798 5353
= 1 2353
= 1 220
imp 3739 5356
spec 2554 1 2555
spec 5357 2353 5358
= 1 1481
= 1 2551
imp 3739 5361
spec 2564 1 2565
spec 5362 1481 5363
= 1 1480
= 1 2561
imp 3739 5366
spec 2574 1 2575
spec 5367 1480 5368
= 1 1479
= 1 2571
imp 3739 5371
spec 2584 1 2585
spec 5372 1479 5373
= 1 610
= 1 2581
imp 3739 5376
spec 2594 1 2595
spec 5377 610 5378
= 1 1
= 1 2591
imp 3739 5381
spec 2604 1 2605
spec 5382 1 5383
refl 1
law 5385
mp 5380 5384 5386
mp 5375 5379 5387
mp 5370 5374 5388
mp 5365 5369 5389
mp 5360 5364 5390
mp 5355 5359 5391
mp 5350 5354 5392
mp 3735 5349 5393
subst 583 3474 596 3734 5394
subst 583 596 574 3472 5395
mp 580 581 5396
intro 5397
mp 521 578 5398
+ 511 0
= 5400 494
imp 5401 86
all 5402
imp 5403 86
+ 534 0
= 5405 526
imp 5406 86
all 5407
imp 5408 86
+ 526 8
= 540 5410
imp 5411 86
all 5412
imp 5413 86
imp 480 5414
imp 5409 5415
+ 1060 0
= 5417 555
imp 5418 86
all 5419
imp 5420 86
+ 1062 0
+ 555 8
= 5422 5423
imp 5424 86
all 5425
imp 5426 86
imp 100 5427
imp 5421 5428
all 5429
+ 256 365
+ 119 361
+ 5431 5432
+ 5433 226
+ 5434 400
+ 5435 0
= 5436 104
imp 5437 86
all 5438
imp 5439 86
+ 5435 20
+ 5441 0
= 5442 127
imp 5443 86
all 5444
imp 5445 86
imp 100 5446
imp 5440 5447
all 5448
all 5449
spec 136 573 487
spec 5450 505 5451
spec 5430 227 5452
spec 5416 226 5453
= 476 227
imp 5455 86
all 5456
imp 5457 86
+ 510 0
= 5459 493
imp 5460 86
all 5461
imp 5462 86
+ 533 0
= 5464 525
imp 5465 86
all 5466
imp 5467 86
+ 361 0
= 5469 8
imp 5470 86
all 5471
imp 5472 86
+ 525 8
= 5405 5474
imp 5475 86
all 5476
imp 5477 86
imp 5473 5478
imp 5468 5479
+ 1059 0
= 5481 554
imp 5482 86
all 5483
imp 5484 86
+ 1465 0
+ 554 8
= 5486 5487
imp 5488 86
all 5489
imp 5490 86
imp 100 5491
imp 5485 5492
all 5493
+ 5434 0
= 5495 104
imp 5496 86
all 5497
imp 5498 86
+ 5434 20
+ 5500 0
= 5501 127
imp 5502 86
all 5503
imp 5504 86
imp 100 5505
imp 5499 5506
all 5507
all 5508
spec 136 572 487
spec 5509 504 5510
spec 5494 226 5511
spec 5480 119 5512
= 105 226
imp 5514 86
all 5515
imp 5516 86
+ 509 0
= 5518 492
imp 5519 86
all 5520
imp 5521 86
+ 532 0
= 5523 524
imp 5524 86
all 5525
imp 5526 86
= 120 8
imp 5528 86
all 5529
imp 5530 86
+ 524 8
= 5464 5532
imp 5533 86
all 5534
imp 5535 86
imp 5531 5536
imp 5527 5537
+ 1058 0
= 5539 553
imp 5540 86
all 5541
imp 5542 86
+ 1784 0
+ 553 8
= 5544 5545
imp 5546 86
all 5547
imp 5548 86
imp 100 5549
imp 5543 5550
all 5551
+ 5433 0
= 5553 104
imp 5554 86
all 5555
imp 5556 86
+ 5433 20
+ 5558 0
= 5559 127
imp 5560 86
all 5561
imp 5562 86
imp 100 5563
imp 5557 5564
all 5565
all 5566
spec 136 571 487
spec 5567 503 5568
spec 5552 20 5569
spec 5538 227 5570
+ 384 0
= 5572 119
imp 5573 86
all 5574
imp 5575 86
+ 508 0
= 5577 491
imp 5578 86
all 5579
imp 5580 86
+ 530 0
= 5582 523
imp 5583 86
all 5584
imp 5585 86
+ 531 0
= 5587 8
imp 5588 86
all 5589
imp 5590 86
+ 523 8
= 5523 5592
imp 5593 86
all 5594
imp 5595 86
imp 5591 5596
imp 5586 5597
+ 1056 0
= 5599 552
imp 5600 86
all 5601
imp 5602 86
+ 2070 0
+ 552 8
= 5604 5605
imp 5606 86
all 5607
imp 5608 86
imp 100 5609
imp 5603 5610
all 5611
+ 5431 0
= 5613 104
imp 5614 86
all 5615
imp 5616 86
+ 5431 20
+ 5618 0
= 5619 127
imp 5620 86
all 5621
imp 5622 86
imp 100 5623
imp 5617 5624
all 5625
all 5626
spec 136 570 487
spec 5627 502 5628
spec 5612 386 5629
spec 5598 104 5630
= 120 490
imp 5632 86
all 5633
imp 5634 86
= 277 20
imp 5636 86
all 5637
imp 5638 86
= 3164 8
imp 5640 86
all 5641
imp 5642 86
= 5582 21
imp 5644 86
all 5645
imp 5646 86
imp 5643 5647
imp 5639 5648
= 255 104
imp 5650 86
all 5651
imp 5652 86
+ 2337 0
= 5654 127
imp 5655 86
all 5656
imp 5657 86
imp 100 5658
imp 5653 5659
all 5660
= 421 104
imp 5662 86
all 5663
imp 5664 86
+ 256 20
+ 5666 0
= 5667 127
imp 5668 86
all 5669
imp 5670 86
imp 100 5671
imp 5665 5672
all 5673
all 5674
spec 136 9 487
spec 5675 0 5676
spec 5661 104 5677
spec 5649 399 5678
= 9 0
= 277 8
imp 5681 86
all 5682
imp 5683 86
imp 2347 5684
spec 102 9 487
spec 5685 0 5686
= 0 8
refl 0
law 5689
subst 5688 0 9 487 5690
mp 5680 5687 5691
mp 169 5679 5692
= 104 399
imp 1778 5643
spec 102 104 487
spec 5695 399 5696
= 0 490
refl 399
law 5699
subst 5698 399 104 487 5700
mp 5694 5697 5701
mp 5635 5693 5702
mp 5581 5631 5703
imp 2058 5591
spec 102 386 487
spec 5705 104 5706
mp 434 5707 487
mp 5576 5704 5708
mp 5522 5571 5709
= 20 227
imp 1772 5531
spec 102 20 487
spec 5712 227 5713
= 0 226
refl 227
law 5716
subst 5715 227 20 487 5717
mp 5711 5714 5718
mp 5517 5710 5719
mp 5463 5513 5720
imp 1051 5473
spec 102 226 487
spec 5722 119 5723
mp 452 5724 487
mp 5458 5721 5725
mp 5404 5454 5726
mp 474 5727 487
mp 517 5399 5728
mp 501 507 5729
intro 5730
mp 475 489 5731
intro 5732
intro 5733
intro 5734
intro 5735
intro 5736
gen 5737
gen 5738
gen 5739
gen 5740
gen 5741
gen 5742
gen 5743
spec 469 0 5744
spec 468 8 5745
spec 451 20 5746
spec 433 365 5747
spec 415 104 5748
spec 398 361 5749
spec 382 226 5750
mp 363 5751 487
mp 369 5752 487
mp 366 5753 487
mp 310 5754 487
mp 367 5755 487
intro 5756
= 277 400
imp 5758 86
all 5759
imp 5760 86
+ 370 20
+ 119 365
= 5762 5763
= 370 1
= 20 5763
imp 5765 5766
= 216 400
imp 5768 86
all 5769
imp 5770 86
* 400 0
+ 5772 104
+ 227 361
= 5773 5774
imp 5775 86
all 5776
imp 5777 86
imp 5778 86
imp 5761 5779
imp 5780 86
imp 5771 5781
imp 5782 86
imp 5767 5783
imp 5784 86
= 0 5763
imp 5765 5786
= 10 400
imp 5788 86
all 5789
imp 5790 86
+ 5772 8
= 5792 5774
imp 5793 86
all 5794
imp 5795 86
imp 5796 86
imp 5791 5797
imp 5798 86
imp 5771 5799
imp 5800 86
imp 5787 5801
imp 5802 86
= 400 1
= 8 5774
imp 5804 5805
v n11
= 216 5807
imp 5808 86
all 5809
imp 5810 86
= 152 5807
imp 5812 86
all 5813
imp 5814 86
* 5807 0
+ 5816 20
+ 226 370
= 5817 5818
imp 5819 86
all 5820
imp 5821 86
imp 5822 86
imp 5815 5823
imp 5824 86
imp 5811 5825
imp 5826 86
imp 5806 5827
imp 5828 86
= 0 5774
imp 5804 5830
= 10 5807
imp 5832 86
all 5833
imp 5834 86
+ 5816 8
= 5836 5818
imp 5837 86
all 5838
imp 5839 86
imp 5840 86
imp 5835 5841
imp 5842 86
imp 5811 5843
imp 5844 86
imp 5831 5845
imp 5846 86
imp 5847 96
imp 5829 5848
= 5807 1
= 8 5818
imp 5850 5851
v n12
= 216 5853
imp 5854 86
all 5855
imp 5856 86
= 152 5853
imp 5858 86
all 5859
imp 5860 86
* 5853 0
+ 5862 20
+ 365 400
= 5863 5864
imp 5865 86
all 5866
imp 5867 86
imp 5868 86
imp 5861 5869
imp 5870 86
imp 5857 5871
imp 5872 86
imp 5852 5873
imp 5874 86
= 0 5818
imp 5850 5876
= 10 5853
imp 5878 86
all 5879
imp 5880 86
+ 5862 8
= 5882 5864
imp 5883 86
all 5884
imp 5885 86
imp 5886 86
imp 5881 5887
imp 5888 86
imp 5857 5889
imp 5890 86
imp 5877 5891
imp 5892 86
imp 5893 96
imp 5875 5894
all 5895
= 8 5864
imp 309 5897
+ 361 5807
= 321 5899
imp 5900 86
all 5901
imp 5902 86
imp 5903 86
imp 319 5904
imp 5905 86
imp 315 5906
imp 5907 86
imp 5898 5908
imp 5909 86
= 0 5864
imp 309 5911
= 339 5899
imp 5913 86
all 5914
imp 5915 86
imp 5916 86
imp 338 5917
imp 5918 86
imp 315 5919
imp 5920 86
imp 5912 5921
imp 5922 86
imp 5923 96
imp 5910 5924
all 5925
all 5926
spec 355 5763 487
spec 5927 370 5928
spec 5896 0 5929
spec 5849 20 5930
mp 5803 5931 487
mp 5785 5932 487
intro 5933
= 375 5774
= 104 5774
imp 174 5936
imp 5935 5937
= 16 5818
imp 174 5851
imp 5939 5940
all 5941
+ 20 400
= 16 5943
= 8 5943
imp 174 5945
imp 5944 5946
all 5947
all 5948
= 16 490
= 8 490
imp 174 5951
imp 5950 5952
all 5953
all 5954
all 5955
+ 522 0
= 5957 20
imp 5958 86
all 5959
imp 5960 86
= 28 522
imp 5962 86
all 5963
imp 5964 86
= 11 104
imp 5966 86
all 5967
imp 5968 86
imp 5969 207
imp 113 5970
spec 197 8 487
spec 5971 490 5972
s 522
+ 5974 0
= 5975 20
imp 5976 86
all 5977
imp 5978 86
imp 5979 86
s 551
+ 5981 0
= 5982 8
imp 5983 86
all 5984
imp 5985 86
imp 5986 86
= 11 551
imp 5988 86
all 5989
imp 5990 86
imp 5987 5991
spec 359 490 487
spec 5992 8 5993
+ 522 20
s 5995
+ 5996 0
= 5997 5995
imp 5998 86
all 5999
imp 6000 86
+ 490 8
spec 164 6002 487
+ 399 5974
+ 6004 0
= 6005 5995
imp 6006 86
all 6007
imp 6008 86
= 5997 6004
imp 6010 86
all 6011
imp 6012 86
+ 551 104
s 6014
+ 6015 0
+ 490 5981
= 6016 6017
imp 6018 86
all 6019
imp 6020 86
+ 6017 0
= 6022 8
imp 6023 86
all 6024
imp 6025 86
= 6016 8
imp 6027 86
all 6028
imp 6029 86
imp 6026 6030
imp 6021 6031
+ 227 226
+ 6033 119
s 6034
+ 6035 0
= 6036 20
imp 6037 86
all 6038
imp 6039 86
= 6036 8
imp 6041 86
all 6042
imp 6043 86
imp 100 6044
imp 6040 6045
all 6046
s 490
+ 16 6048
s 6002
spec 117 6050 487
spec 6047 6049 6051
spec 6032 6002 6052
+ 6050 0
= 6054 6049
spec 6011 0 487
+ 5996 8
= 6057 0
+ 586 54
+ 585 6059
+ 584 6060
+ 58 6061
= 0 6004
= 6004 0
+ 607 1
+ 219 6065
+ 584 6066
+ 58 6067
+ 606 6060
+ 51 6069
+ 6068 6070
+ 6067 6069
= 6072 6061
+ 608 1
+ 607 6074
+ 585 6075
+ 587 54
+ 586 6077
+ 219 6078
+ 6076 6079
+ 585 6078
= 6080 6081
+ 58 6076
+ 51 6079
+ 6083 6084
+ 58 6081
= 6085 6086
imp 6082 6087
imp 621 6088
+ 599 1
+ 608 6090
+ 586 6091
+ 588 54
+ 587 6093
+ 607 6094
+ 6092 6095
= 6096 8
+ 58 6092
+ 51 6095
+ 6098 6099
= 6100 669
imp 6097 6101
imp 621 6102
all 6103
+ 608 591
+ 1800 6105
= 6106 8
+ 58 1800
+ 51 6105
+ 6108 6109
= 6110 237
imp 6107 6111
imp 674 6112
all 6113
all 6114
+ 1812 104
= 6116 8
+ 58 1812
+ 6118 709
= 6119 237
imp 6117 6120
imp 674 6121
all 6122
all 6123
all 6124
spec 725 6067 738
spec 6125 6069 6126
spec 6115 54 6127
spec 6104 6061 6128
spec 6089 0 6129
mp 621 6130 744
+ 6066 6060
= 6132 6060
+ 6075 6078
= 6134 6078
+ 58 6075
+ 51 6078
+ 6136 6137
+ 58 6078
= 6138 6139
imp 6135 6140
imp 621 6141
+ 6091 6094
= 6143 8
+ 58 6091
+ 51 6094
+ 6145 6146
= 6147 669
imp 6144 6148
imp 621 6149
all 6150
+ 1479 591
= 6152 8
+ 58 1479
+ 51 591
+ 6154 6155
= 6156 237
imp 6153 6157
imp 674 6158
all 6159
all 6160
+ 1490 104
= 6162 8
+ 2015 709
= 6164 237
imp 6163 6165
imp 674 6166
all 6167
all 6168
all 6169
spec 725 6066 738
spec 6170 6060 6171
spec 6161 54 6172
spec 6151 6060 6173
spec 6142 8 6174
mp 621 6175 744
+ 6065 6059
= 6177 6059
+ 6074 6077
= 6179 6077
+ 51 6074
+ 58 6077
+ 6181 6182
= 6183 6182
imp 6180 6184
imp 933 6185
+ 6090 6093
= 6187 8
+ 51 6090
+ 58 6093
+ 6189 6190
= 6191 669
imp 6188 6192
imp 933 6193
all 6194
+ 610 590
= 6196 8
+ 51 610
+ 58 590
+ 6198 6199
= 6200 237
imp 6197 6201
imp 952 6202
all 6203
all 6204
+ 630 104
= 6206 8
+ 1708 966
= 6208 237
imp 6207 6209
imp 952 6210
all 6211
all 6212
all 6213
spec 982 6065 995
spec 6214 6059 6215
spec 6205 54 6216
spec 6195 6059 6217
spec 6186 20 6218
mp 933 6219 1001
+ 1004 1003
= 6221 1003
imp 933 6222
imp 933 6223
= 932 8
= 6221 669
imp 6225 6226
imp 933 6227
all 6228
= 6221 237
imp 6225 6230
imp 952 6231
all 6232
all 6233
spec 4299 54 4300
spec 6234 54 6235
spec 6229 54 6236
spec 6224 104 6237
mp 933 6238 1001
mp 933 6239 1001
mp 6178 6220 6240
mp 6133 6176 6241
mp 6073 6131 6242
= 6048 6070
= 16 6068
+ 584 6076
= 399 6246
= 5974 0
+ 6246 0
= 6004 6249
imp 6248 6250
imp 6247 6251
= 490 8
= 5981 0
= 6017 11
imp 6254 6255
imp 6253 6256
all 6257
= 522 8
= 5995 11
imp 207 6260
imp 6259 6261
all 6262
all 6263
spec 214 16 487
spec 6264 6048 6265
spec 6258 6068 6266
spec 6252 6070 6267
= 399 0
+ 606 6066
+ 58 6270
+ 51 6067
+ 6271 6272
+ 6270 6067
= 6274 6067
+ 219 6075
+ 6276 6076
= 6277 6076
+ 58 6276
+ 51 6076
+ 6279 6280
= 6281 6083
imp 6278 6282
imp 621 6283
+ 607 6091
+ 6285 6092
= 6286 8
+ 58 6285
+ 51 6092
+ 6288 6289
= 6290 669
imp 6287 6291
imp 621 6292
all 6293
= 2937 8
+ 58 1480
+ 51 1800
+ 6296 6297
= 6298 237
imp 6295 6299
imp 674 6300
all 6301
all 6302
+ 1491 104
= 6304 8
+ 2251 709
= 6306 237
imp 6305 6307
imp 674 6308
all 6309
all 6310
all 6311
spec 725 6270 738
spec 6312 6067 6313
spec 6303 54 6314
spec 6294 6067 6315
spec 6284 0 6316
mp 621 6317 744
+ 6066 6066
= 6319 6066
+ 6075 6075
= 6321 6075
+ 51 6075
+ 6323 6136
= 6324 6136
imp 6322 6325
imp 933 6326
+ 6091 6091
= 6328 8
+ 51 6091
+ 6330 6145
= 6331 669
imp 6329 6332
imp 933 6333
all 6334
= 2976 8
+ 51 1479
+ 6337 6154
= 6338 237
imp 6336 6339
imp 952 6340
all 6341
all 6342
+ 1677 966
= 6344 237
imp 6163 6345
imp 952 6346
all 6347
all 6348
all 6349
spec 982 6066 995
spec 6350 6066 6351
spec 6343 54 6352
spec 6335 6066 6353
spec 6327 8 6354
mp 933 6355 1001
+ 6065 6065
= 6357 6065
+ 6074 6074
= 6359 6074
+ 6181 6181
= 6361 6181
imp 6360 6362
imp 1359 6363
+ 6090 6090
= 6365 8
+ 6189 6189
= 6367 1373
imp 6366 6368
imp 1359 6369
all 6370
= 3015 8
+ 6198 6198
= 6373 237
imp 6372 6374
imp 1378 6375
all 6376
all 6377
+ 1708 709
= 6379 237
imp 6207 6380
imp 1378 6381
all 6382
all 6383
all 6384
spec 1406 6065 1407
spec 6385 6065 6386
spec 6378 1 6387
spec 6371 6065 6388
spec 6364 20 6389
mp 1359 6390 1413
spec 3057 104 3079
mp 1359 6392 1413
mp 1359 6393 1413
mp 6358 6391 6394
mp 6320 6356 6395
mp 6275 6318 6396
= 8 6272
= 0 6271
+ 584 6276
= 8 6400
+ 6400 0
= 399 6402
imp 207 6403
imp 6401 6404
= 490 11
imp 1772 6406
imp 40 6407
all 6408
spec 213 8 3101
spec 6409 6271 6410
spec 6405 6272 6411
= 0 6400
= 6400 0
+ 0 6270
+ 8 6276
= 6416 11
= 6276 0
+ 1 6066
+ 1 6075
= 6420 5
= 6075 0
+ 1 6065
+ 1 6074
= 6424 5
= 6074 0
= 6074 2
refl 6065
law 6428
subst 6427 607 1 2685 6429
subst 6426 1358 1 2635 6430
refl 6423
law 6432
subst 6425 6065 1 6431 6433
+ 0 6074
= 6075 6435
refl 6066
law 6437
subst 6436 219 1 2696 6438
subst 6422 6423 1358 6434 6439
subst 6422 1358 1 2635 6440
refl 6419
law 6442
subst 6421 6066 1 6441 6443
+ 0 6075
= 6276 6445
refl 6270
law 6447
subst 6446 606 1 2778 6448
subst 6418 6419 1358 6444 6449
subst 6418 1358 1 2635 6450
refl 6415
law 6452
subst 6417 6270 1 6451 6453
+ 0 6276
= 6400 6455
refl 6271
law 6457
subst 6456 58 0 3130 6458
subst 6414 6415 2 6454 6459
subst 6414 2 0 3108 6460
subst 6413 6271 0 6461 6458
mp 6399 6412 6462
+ 606 6076
= 0 6464
= 6464 0
+ 1 6067
+ 1 6076
= 6468 5
= 6076 0
+ 8 6066
+ 20 6075
= 6472 28
refl 6471
law 6474
subst 6473 6066 1 6441 6475
= 6076 6445
refl 6067
law 6478
subst 6477 584 8 2707 6479
subst 6470 6471 2627 6476 6480
subst 6470 2627 8 2629 6481
refl 6467
law 6483
subst 6469 6067 8 6482 6484
+ 0 6076
= 6464 6486
refl 6272
law 6488
subst 6487 51 1 2718 6489
subst 6466 6467 2621 6485 6490
subst 6466 2621 8 2622 6491
subst 6465 6272 8 6492 6489
mp 6398 6463 6493
subst 6269 6273 6068 6397 6494
mp 6245 6268 6495
+ 54 490
+ 54 522
= 6498 0
+ 607 54
+ 219 6500
+ 606 6501
+ 51 6502
+ 586 1
+ 585 6504
+ 606 6505
+ 51 6506
+ 6503 6507
+ 6502 6506
= 6509 6069
+ 608 54
+ 607 6511
+ 219 6512
+ 587 1
+ 586 6514
+ 219 6515
+ 6513 6516
= 6517 6079
+ 51 6513
+ 51 6516
+ 6519 6520
= 6521 6084
imp 6518 6522
imp 1359 6523
+ 599 54
+ 608 6525
+ 607 6526
+ 588 1
+ 587 6528
+ 607 6529
+ 6527 6530
= 6531 8
+ 51 6527
+ 51 6530
+ 6533 6534
= 6535 1373
imp 6532 6536
imp 1359 6537
all 6538
+ 608 3765
+ 1795 6540
= 6541 8
+ 51 1795
+ 51 6540
+ 6543 6544
= 6545 237
imp 6542 6546
imp 1378 6547
all 6548
all 6549
+ 1808 104
= 6551 8
+ 2250 709
= 6553 237
imp 6552 6554
imp 1378 6555
all 6556
all 6557
all 6558
spec 1406 6502 1407
spec 6559 6506 6560
spec 6550 1 6561
spec 6539 6069 6562
spec 6524 0 6563
mp 1359 6564 1413
+ 6501 6505
= 6566 6060
+ 6512 6515
= 6568 6078
+ 51 6512
+ 51 6515
+ 6570 6571
= 6572 6137
imp 6569 6573
imp 1359 6574
+ 6526 6529
= 6576 8
+ 51 6526
+ 51 6529
+ 6578 6579
= 6580 1373
imp 6577 6581
imp 1359 6582
all 6583
= 3927 8
+ 51 1074
+ 51 3765
+ 6586 6587
= 6588 237
imp 6585 6589
imp 1378 6590
all 6591
all 6592
+ 1091 104
= 6594 8
+ 2014 709
= 6596 237
imp 6595 6597
imp 1378 6598
all 6599
all 6600
all 6601
spec 1406 6501 1407
spec 6602 6505 6603
spec 6593 1 6604
spec 6584 6060 6605
spec 6575 8 6606
mp 1359 6607 1413
+ 6500 6504
= 6609 6059
+ 6511 6514
= 6611 6077
+ 51 6511
+ 58 6514
+ 6613 6614
= 6615 6182
imp 6612 6616
imp 933 6617
+ 6525 6528
= 6619 8
+ 51 6525
+ 58 6528
+ 6621 6622
= 6623 669
imp 6620 6624
imp 933 6625
all 6626
= 1356 8
+ 51 1073
+ 58 1080
+ 6629 6630
= 6631 237
imp 6628 6632
imp 952 6633
all 6634
all 6635
+ 1090 104
= 6637 8
+ 1362 966
= 6639 237
imp 6638 6640
imp 952 6641
all 6642
all 6643
all 6644
spec 982 6500 995
spec 6645 6504 6646
spec 6636 54 6647
spec 6627 6059 6648
spec 6618 20 6649
mp 933 6650 1001
spec 1420 104 1440
mp 933 6652 1001
mp 621 6653 744
mp 6610 6651 6654
mp 6567 6608 6655
mp 6510 6565 6656
= 490 6507
= 54 6503
+ 606 6513
= 54 6660
+ 6660 0
= 6498 6662
imp 5228 6663
imp 6661 6664
= 551 0
+ 54 551
= 6667 11
imp 6666 6668
imp 2526 6669
all 6670
spec 2535 490 2536
spec 6671 6503 6672
spec 6665 6507 6673
= 54 6502
spec 2544 6502 2546
= 54 6501
spec 2550 6501 2556
= 54 6500
spec 2560 6500 2566
spec 2570 54 2576
mp 2598 6681 2609
mp 6679 6680 6682
mp 6677 6678 6683
mp 6675 6676 6684
mp 6659 6674 6685
+ 585 6065
+ 606 6687
+ 51 6688
+ 219 6504
+ 606 6690
+ 51 6691
+ 6689 6692
+ 6688 6691
= 6694 6506
+ 586 6074
+ 219 6696
+ 607 6514
+ 219 6698
+ 6697 6699
= 6700 6516
+ 51 6697
+ 51 6699
+ 6702 6703
= 6704 6520
imp 6701 6705
imp 1359 6706
+ 587 6090
+ 607 6708
+ 608 6528
+ 607 6710
+ 6709 6711
= 6712 8
+ 51 6709
+ 51 6711
+ 6714 6715
= 6716 1373
imp 6713 6717
imp 1359 6718
all 6719
+ 612 1082
= 6721 8
+ 51 612
+ 51 1082
+ 6723 6724
= 6725 237
imp 6722 6726
imp 1378 6727
all 6728
all 6729
+ 632 104
= 6731 8
+ 843 709
= 6733 237
imp 6732 6734
imp 1378 6735
all 6736
all 6737
all 6738
spec 1406 6688 1407
spec 6739 6691 6740
spec 6730 1 6741
spec 6720 6506 6742
spec 6707 0 6743
mp 1359 6744 1413
+ 6687 6690
= 6746 6505
+ 6696 6698
= 6748 6515
+ 51 6696
+ 51 6698
+ 6750 6751
= 6752 6571
imp 6749 6753
imp 1359 6754
+ 6708 6710
= 6756 8
+ 51 6708
+ 51 6710
+ 6758 6759
= 6760 1373
imp 6757 6761
imp 1359 6762
all 6763
= 4201 8
+ 51 611
+ 51 1081
+ 6766 6767
= 6768 237
imp 6765 6769
imp 1378 6770
all 6771
all 6772
+ 631 104
= 6774 8
+ 889 709
= 6776 237
imp 6775 6777
imp 1378 6778
all 6779
all 6780
all 6781
spec 1406 6687 1407
spec 6782 6690 6783
spec 6773 1 6784
spec 6764 6505 6785
spec 6755 8 6786
mp 1359 6787 1413
+ 6065 6504
= 6789 6504
+ 6074 6514
= 6791 6514
+ 58 6074
+ 51 6514
+ 6793 6794
= 6795 6614
imp 6792 6796
imp 621 6797
+ 6090 6528
= 6799 8
+ 58 6090
+ 51 6528
+ 6801 6802
= 6803 669
imp 6800 6804
imp 621 6805
all 6806
= 4243 8
+ 58 610
+ 51 1080
+ 6809 6810
= 6811 237
imp 6808 6812
imp 674 6813
all 6814
all 6815
+ 937 709
= 6817 237
imp 6207 6818
imp 674 6819
all 6820
all 6821
all 6822
spec 725 6065 738
spec 6823 6504 6824
spec 6816 54 6825
spec 6807 6504 6826
spec 6798 20 6827
mp 621 6828 744
spec 4283 104 4303
mp 933 6830 1001
mp 1359 6831 1413
mp 6790 6829 6832
mp 6747 6788 6833
mp 6695 6745 6834
= 104 6692
= 20 6689
+ 606 6697
= 104 6838
+ 6838 0
= 522 6840
imp 1778 6841
imp 6839 6842
= 551 11
imp 2331 6844
imp 5318 6845
all 6846
= 227 8
+ 227 20
= 6849 11
imp 207 6850
imp 6848 6851
all 6852
all 6853
spec 214 20 487
spec 6854 104 6855
spec 6847 6689 6856
spec 6843 6692 6857
= 0 6838
= 6838 0
+ 1 6688
+ 1 6697
= 6862 5
= 6697 0
+ 1 6687
+ 1 6696
= 6866 5
= 6696 0
+ 20 6065
+ 104 6074
= 6870 105
refl 6869
law 6872
subst 6871 6065 1 6431 6873
= 6696 6435
refl 6687
law 6876
subst 6875 585 20 3245 6877
subst 6868 6869 3235 6874 6878
subst 6868 3235 20 3237 6879
refl 6865
law 6881
subst 6867 6687 20 6880 6882
+ 0 6696
= 6697 6884
refl 6688
law 6886
subst 6885 606 1 2778 6887
subst 6864 6865 3225 6883 6888
subst 6864 3225 20 3226 6889
refl 6861
law 6891
subst 6863 6688 20 6890 6892
+ 0 6697
= 6838 6894
refl 6689
law 6896
subst 6895 51 1 2718 6897
subst 6860 6861 3225 6893 6898
subst 6860 3225 20 3226 6899
subst 6859 6689 20 6900 6897
mp 6837 6858 6901
+ 606 6699
= 0 6903
= 6903 0
+ 1 6691
+ 1 6699
= 6907 5
= 6699 0
+ 1 6690
+ 1 6698
= 6911 5
= 6698 0
+ 1 6504
+ 1 6514
= 6915 5
= 6514 0
= 6514 2
refl 6504
law 6919
subst 6918 586 104 2757 6920
subst 6917 2747 104 2749 6921
refl 6914
law 6923
subst 6916 6504 104 6922 6924
+ 0 6514
= 6698 6926
refl 6690
law 6928
subst 6927 219 1 2696 6929
subst 6913 6914 2733 6925 6930
subst 6913 2733 104 2734 6931
refl 6910
law 6933
subst 6912 6690 104 6932 6934
+ 0 6698
= 6699 6936
refl 6691
law 6938
subst 6937 606 1 2778 6939
subst 6909 6910 2733 6935 6940
subst 6909 2733 104 2734 6941
refl 6906
law 6943
subst 6908 6691 104 6942 6944
+ 0 6699
= 6903 6946
refl 6692
law 6948
subst 6947 51 1 2718 6949
subst 6905 6906 2733 6945 6950
subst 6905 2733 104 2734 6951
subst 6904 6692 104 6952 6949
mp 6836 6902 6953
subst 5228 6693 6507 6835 6954
mp 6658 6686 6955
subst 6499 6508 6070 6657 6956
spec 217 490 487
subst 6248 6497 6070 6957 6958
mp 6244 6496 6959
subst 6064 6071 6062 6243 6960
refl 6049
law 6962
subst 6063 6049 6062 6961 6963
+ 51 6061
+ 6965 6271
+ 6061 6270
= 6967 6061
+ 6081 6276
= 6969 6081
+ 51 6081
+ 6971 6279
= 6972 6086
imp 6970 6973
imp 933 6974
+ 586 6094
+ 6976 6285
= 6977 8
+ 51 6976
+ 6979 6288
= 6980 669
imp 6978 6981
imp 933 6982
all 6983
= 3616 8
+ 51 592
+ 6986 6296
= 6987 237
imp 6985 6988
imp 952 6989
all 6990
all 6991
+ 638 104
= 6993 8
+ 51 638
+ 6995 966
= 6996 237
imp 6994 6997
imp 952 6998
all 6999
all 7000
all 7001
spec 982 6061 995
spec 7002 6270 7003
spec 6992 54 7004
spec 6984 6061 7005
spec 6975 0 7006
mp 933 7007 1001
+ 6060 6066
= 7009 6060
+ 6078 6075
= 7011 6078
+ 6139 6323
= 7013 6139
imp 7012 7014
imp 621 7015
+ 6094 6091
= 7017 8
+ 58 6094
+ 7019 6330
= 7020 669
imp 7018 7021
imp 621 7022
all 7023
= 3657 8
+ 58 591
+ 7026 6337
= 7027 237
imp 7025 7028
imp 674 7029
all 7030
all 7031
+ 637 104
= 7033 8
+ 891 709
= 7035 237
imp 7034 7036
imp 674 7037
all 7038
all 7039
all 7040
spec 725 6060 738
spec 7041 6066 7042
spec 7032 54 7043
spec 7024 6060 7044
spec 7016 8 7045
mp 621 7046 744
+ 6059 6065
= 7048 6059
+ 6077 6074
= 7050 6077
+ 6182 6181
= 7052 6182
imp 7051 7053
imp 621 7054
+ 6093 6090
= 7056 8
+ 6190 6189
= 7058 669
imp 7057 7059
imp 621 7060
all 7061
= 930 8
+ 6199 6198
= 7064 237
imp 7063 7065
imp 674 7066
all 7067
all 7068
+ 623 104
= 7070 8
+ 939 709
= 7072 237
imp 7071 7073
imp 674 7074
all 7075
all 7076
all 7077
spec 725 6059 738
spec 7078 6065 7079
spec 7069 54 7080
spec 7062 6059 7081
spec 7055 20 7082
mp 621 7083 744
spec 1008 104 1031
mp 621 7085 744
mp 621 7086 744
mp 7049 7084 7087
mp 7010 7047 7088
mp 6968 7008 7089
= 6050 6965
+ 606 6081
= 5996 7092
+ 7092 0
= 6057 7094
imp 96 7095
imp 7093 7096
= 6015 8
+ 6015 20
= 7099 11
imp 207 7100
imp 7098 7101
all 7102
= 6035 8
+ 6035 20
= 7105 11
imp 207 7106
imp 7104 7107
all 7108
all 7109
spec 214 6050 487
spec 7110 0 7111
spec 7103 6965 7112
spec 7097 6271 7113
= 5996 0
+ 54 6002
+ 54 5995
= 7117 0
+ 584 6505
+ 51 7119
+ 6503 7120
+ 6502 7119
= 7122 6061
+ 585 6515
+ 6513 7124
= 7125 6081
+ 51 7124
+ 6519 7127
= 7128 6971
imp 7126 7129
imp 1359 7130
+ 586 6529
+ 6527 7132
= 7133 8
+ 51 7132
+ 6533 7135
= 7136 1373
imp 7134 7137
imp 1359 7138
all 7139
= 3896 8
+ 51 3766
+ 6543 7142
= 7143 237
imp 7141 7144
imp 1378 7145
all 7146
all 7147
spec 6559 7119 6560
spec 7148 1 7149
spec 7140 6061 7150
spec 7131 0 7151
mp 1359 7152 1413
+ 58 6515
+ 6570 7154
= 7155 6139
imp 6569 7156
imp 933 7157
+ 58 6529
+ 6578 7159
= 7160 669
imp 6577 7161
imp 933 7162
all 7163
+ 58 3765
+ 6586 7165
= 7166 237
imp 6585 7167
imp 952 7168
all 7169
all 7170
+ 2014 966
= 7172 237
imp 6595 7173
imp 952 7174
all 7175
all 7176
all 7177
spec 982 6501 995
spec 7178 6505 7179
spec 7171 54 7180
spec 7164 6060 7181
spec 7158 8 7182
mp 933 7183 1001
mp 6567 7184 6655
mp 7123 7153 7185
= 6002 7120
= 5995 0
= 7117 6662
imp 7188 7189
imp 6661 7190
= 6014 0
+ 54 6014
= 7193 11
imp 7192 7194
imp 2526 7195
all 7196
spec 2535 6002 2536
spec 7197 6503 7198
spec 7191 7120 7199
mp 6659 7200 6685
+ 6507 6272
+ 6506 6067
= 7203 7119
+ 6516 6076
= 7205 7124
+ 6520 6280
= 7207 7127
imp 7206 7208
imp 1359 7209
+ 6530 6092
= 7211 8
+ 6534 6289
= 7213 1373
imp 7212 7214
imp 1359 7215
all 7216
+ 6540 1800
= 7218 8
+ 6544 6297
= 7220 237
imp 7219 7221
imp 1378 7222
all 7223
all 7224
+ 599 3774
+ 7226 104
= 7227 8
+ 51 7226
+ 7229 709
= 7230 237
imp 7228 7231
imp 1378 7232
all 7233
all 7234
all 7235
spec 1406 6506 1407
spec 7236 6067 7237
spec 7225 1 7238
spec 7217 7119 7239
spec 7210 0 7240
mp 1359 7241 1413
+ 6505 6066
= 7243 6505
+ 6515 6075
= 7245 6515
+ 6571 6136
= 7247 7154
imp 7246 7248
imp 933 7249
+ 6529 6091
= 7251 8
+ 6579 6145
= 7253 669
imp 7252 7254
imp 933 7255
all 7256
+ 3765 1479
= 7258 8
+ 6587 6154
= 7260 237
imp 7259 7261
imp 952 7262
all 7263
all 7264
+ 3774 104
= 7266 8
+ 51 3774
+ 7268 966
= 7269 237
imp 7267 7270
imp 952 7271
all 7272
all 7273
all 7274
spec 982 6505 995
spec 7275 6066 7276
spec 7265 54 7277
spec 7257 6505 7278
spec 7250 8 7279
mp 933 7280 1001
+ 6504 6065
= 7282 6504
+ 6514 6074
= 7284 6514
+ 6614 6181
= 7286 6614
imp 7285 7287
imp 621 7288
+ 6528 6090
= 7290 8
+ 6622 6189
= 7292 669
imp 7291 7293
imp 621 7294
all 7295
+ 1080 610
= 7297 8
+ 6630 6198
= 7299 237
imp 7298 7300
imp 674 7301
all 7302
all 7303
+ 1096 104
= 7305 8
+ 3958 709
= 7307 237
imp 7306 7308
imp 674 7309
all 7310
all 7311
all 7312
spec 725 6504 738
spec 7313 6065 7314
spec 7304 54 7315
spec 7296 6504 7316
spec 7289 20 7317
mp 621 7318 744
+ 1416 1004
= 7320 1416
imp 1359 7321
imp 621 7322
= 7320 669
imp 3058 7324
imp 621 7325
all 7326
= 7320 237
imp 3058 7328
imp 674 7329
all 7330
all 7331
+ 1416 709
= 7333 237
imp 3068 7334
imp 674 7335
all 7336
all 7337
all 7338
spec 725 1 738
spec 7339 1 7340
spec 7332 54 7341
spec 7327 1 7342
spec 7323 104 7343
mp 621 7344 744
mp 1359 7345 1413
mp 7283 7319 7346
mp 7244 7281 7347
mp 7204 7242 7348
+ 606 6516
= 522 7350
+ 7350 0
= 5995 7352
imp 207 7353
imp 7351 7354
= 551 8
= 6014 11
imp 1772 7357
imp 7356 7358
all 7359
= 6033 8
+ 6033 20
= 7362 11
imp 207 7363
imp 7361 7364
all 7365
all 7366
spec 214 490 487
spec 7367 8 7368
spec 7360 6507 7369
spec 7355 6272 7370
mp 6658 7371 6955
mp 6398 7372 6493
subst 7188 7202 7120 7349 7373
mp 7187 7201 7374
subst 7118 7121 6965 7186 7375
spec 217 6002 487
subst 7115 7116 6965 7376 7377
mp 7091 7114 7378
mp 6399 7379 6462
subst 6058 6966 6062 7090 7380
subst 6058 6062 6049 6964 7381
mp 6055 6056 7382
intro 7383
mp 6013 6053 7384
+ 399 0
= 7386 522
imp 7387 86
all 7388
imp 7389 86
+ 490 0
= 7391 551
imp 7392 86
all 7393
imp 7394 86
+ 551 8
= 6022 7396
imp 7397 86
all 7398
imp 7399 86
imp 5986 7400
imp 7395 7401
= 5957 6033
imp 7403 86
all 7404
imp 7405 86
+ 5995 0
+ 6033 8
= 7407 7408
imp 7409 86
all 7410
imp 7411 86
imp 100 7412
imp 7406 7413
all 7414
+ 551 0
= 7416 104
imp 7417 86
all 7418
imp 7419 86
+ 551 20
+ 7421 0
= 7422 127
imp 7423 86
all 7424
imp 7425 86
imp 100 7426
imp 7420 7427
all 7428
all 7429
spec 136 16 487
spec 7430 490 7431
spec 7415 6048 7432
spec 7402 8 7433
= 7391 8
imp 7435 86
all 7436
imp 7437 86
imp 6269 7438
spec 102 16 487
spec 7439 490 7440
mp 5950 7441 487
mp 7390 7434 7442
mp 5979 7443 487
mp 6009 7385 7444
mp 6001 6003 7445
intro 7446
mp 5980 5994 7447
mp 5965 5973 7448
= 152 522
imp 7450 86
all 7451
imp 7452 86
imp 7453 86
imp 5684 86
imp 7455 5969
spec 359 8 487
spec 7456 490 7457
+ 399 1
+ 7459 522
s 7460
+ 7461 0
= 7462 7460
imp 7463 86
all 7464
imp 7465 86
+ 16 1
+ 7467 490
spec 164 7468 487
+ 522 8
+ 7470 151
+ 7471 0
= 7472 7460
imp 7473 86
all 7474
imp 7475 86
= 7462 7471
imp 7477 86
all 7478
imp 7479 86
+ 490 1
+ 7481 551
s 7482
+ 7483 0
+ 7421 276
= 7484 7485
imp 7486 86
all 7487
imp 7488 86
+ 7485 0
= 7490 8
imp 7491 86
all 7492
imp 7493 86
= 7484 8
imp 7495 86
all 7496
imp 7497 86
imp 7494 7498
imp 7489 7499
+ 522 1
+ 7501 6033
s 7502
+ 7503 0
= 7504 20
imp 7505 86
all 7506
imp 7507 86
= 7504 8
imp 7509 86
all 7510
imp 7511 86
imp 100 7512
imp 7508 7513
all 7514
+ 7391 9
s 7468
spec 117 7517 487
spec 7515 7516 7518
spec 7500 7468 7519
+ 7517 1
= 7521 7516
spec 7478 1 487
+ 7461 1
= 7524 0
= 0 7471
= 7471 0
+ 58 6506
+ 584 6501
+ 51 7529
+ 7528 7530
+ 6506 7529
= 7532 6061
+ 585 6512
+ 6516 7534
= 7535 6081
+ 58 6516
+ 51 7534
+ 7537 7538
= 7539 6086
imp 7536 7540
imp 621 7541
+ 586 6526
+ 6530 7543
= 7544 8
+ 58 6530
+ 51 7543
+ 7546 7547
= 7548 669
imp 7545 7549
imp 621 7550
all 7551
+ 6540 1075
= 7553 8
+ 58 6540
+ 51 1075
+ 7555 7556
= 7557 237
imp 7554 7558
imp 674 7559
all 7560
all 7561
+ 58 7226
+ 7563 709
= 7564 237
imp 7228 7565
imp 674 7566
all 7567
all 7568
all 7569
spec 725 6506 738
spec 7570 7529 7571
spec 7562 54 7572
spec 7552 6061 7573
spec 7542 0 7574
mp 621 7575 744
+ 6505 6501
= 7577 6060
+ 6515 6512
= 7579 6078
+ 58 6512
+ 6571 7581
= 7582 6139
imp 7580 7583
imp 933 7584
+ 6529 6526
= 7586 8
+ 58 6526
+ 6579 7588
= 7589 669
imp 7587 7590
imp 933 7591
all 7592
+ 3765 1074
= 7594 8
+ 58 1074
+ 6587 7596
= 7597 237
imp 7595 7598
imp 952 7599
all 7600
all 7601
spec 7275 6501 7276
spec 7602 54 7603
spec 7593 6060 7604
spec 7585 8 7605
mp 933 7606 1001
+ 6504 6500
= 7608 6059
+ 6514 6511
= 7610 6077
+ 6614 6613
= 7612 6182
imp 7611 7613
imp 621 7614
+ 6528 6525
= 7616 8
+ 6622 6621
= 7618 669
imp 7617 7619
imp 621 7620
all 7621
+ 1080 1073
= 7623 8
+ 6630 6629
= 7625 237
imp 7624 7626
imp 674 7627
all 7628
all 7629
spec 7313 6500 7314
spec 7630 54 7631
spec 7622 6059 7632
spec 7615 20 7633
mp 621 7634 744
+ 1416 1415
= 7636 1003
imp 933 7637
imp 621 7638
= 7636 669
imp 6225 7640
imp 621 7641
all 7642
= 7636 237
imp 6225 7644
imp 674 7645
all 7646
all 7647
spec 7339 54 7340
spec 7648 54 7649
spec 7643 54 7650
spec 7639 104 7651
mp 621 7652 744
mp 933 7653 1001
mp 7609 7635 7654
mp 7578 7607 7655
mp 7533 7576 7656
= 9 7530
= 7391 7528
+ 584 6516
= 7470 7660
+ 7660 0
= 7471 7662
imp 2347 7663
imp 7661 7664
= 7421 8
= 276 0
= 7485 11
imp 7667 7668
imp 7666 7669
all 7670
+ 6033 104
= 7672 8
+ 7672 20
= 7674 11
imp 207 7675
imp 7673 7676
all 7677
all 7678
spec 214 7391 487
spec 7679 9 7680
spec 7671 7528 7681
spec 7665 7530 7682
= 7470 0
+ 6507 6271
+ 6506 6270
= 7686 6506
+ 6516 6276
= 7688 6516
+ 6520 6279
= 7690 7537
imp 7689 7691
imp 933 7692
+ 6530 6285
= 7694 8
+ 6534 6288
= 7696 669
imp 7695 7697
imp 933 7698
all 7699
+ 6540 1480
= 7701 8
+ 6544 6296
= 7703 237
imp 7702 7704
imp 952 7705
all 7706
all 7707
+ 7229 966
= 7709 237
imp 7228 7710
imp 952 7711
all 7712
all 7713
all 7714
spec 982 6506 995
spec 7715 6270 7716
spec 7708 54 7717
spec 7700 6506 7718
spec 7693 0 7719
mp 933 7720 1001
+ 6571 6323
= 7722 6571
imp 7246 7723
imp 1359 7724
+ 6579 6330
= 7726 1373
imp 7252 7727
imp 1359 7728
all 7729
+ 6587 6337
= 7731 237
imp 7259 7732
imp 1378 7733
all 7734
all 7735
+ 7268 709
= 7737 237
imp 7267 7738
imp 1378 7739
all 7740
all 7741
all 7742
spec 1406 6505 1407
spec 7743 6066 7744
spec 7736 1 7745
spec 7730 6505 7746
spec 7725 8 7747
mp 1359 7748 1413
mp 7244 7749 7347
mp 7687 7721 7750
= 7470 7352
imp 96 7752
imp 7351 7753
= 7421 11
imp 207 7755
imp 7356 7756
all 7757
spec 7367 0 7368
spec 7758 6507 7759
spec 7754 6271 7760
mp 6658 7761 6955
mp 6399 7762 6462
subst 7684 7685 7528 7751 7763
mp 7659 7683 7764
+ 6503 6272
+ 6502 6067
= 7767 7529
+ 6513 6076
= 7769 7534
+ 6519 6280
= 7771 7538
imp 7770 7772
imp 1359 7773
+ 6527 6092
= 7775 8
+ 6533 6289
= 7777 1373
imp 7776 7778
imp 1359 7779
all 7780
= 1969 8
+ 6543 6297
= 7783 237
imp 7782 7784
imp 1378 7785
all 7786
all 7787
spec 6559 6067 6560
spec 7788 1 7789
spec 7781 7529 7790
spec 7774 0 7791
mp 1359 7792 1413
+ 6501 6066
= 7794 6501
+ 6512 6075
= 7796 6512
+ 6570 6136
= 7798 7581
imp 7797 7799
imp 933 7800
+ 6526 6091
= 7802 8
+ 6578 6145
= 7804 669
imp 7803 7805
imp 933 7806
all 7807
= 1673 8
+ 6586 6154
= 7810 237
imp 7809 7811
imp 952 7812
all 7813
all 7814
spec 7178 6066 7179
spec 7815 54 7816
spec 7808 6501 7817
spec 7801 8 7818
mp 933 7819 1001
+ 6500 6065
= 7821 6500
+ 6511 6074
= 7823 6511
+ 6613 6181
= 7825 6613
imp 7824 7826
imp 1359 7827
+ 6525 6090
= 7829 8
+ 6621 6189
= 7831 1373
imp 7830 7832
imp 1359 7833
all 7834
= 1704 8
+ 6629 6198
= 7837 237
imp 7836 7838
imp 1378 7839
all 7840
all 7841
+ 1362 709
= 7843 237
imp 6638 7844
imp 1378 7845
all 7846
all 7847
all 7848
spec 1406 6500 1407
spec 7849 6065 7850
spec 7842 1 7851
spec 7835 6500 7852
spec 7828 20 7853
mp 1359 7854 1413
spec 1738 104 1758
mp 1359 7856 1413
mp 621 7857 744
mp 7822 7855 7858
mp 7795 7820 7859
mp 7768 7793 7860
= 2349 6662
imp 207 7862
imp 6661 7863
spec 2530 6503 2537
spec 7864 6272 7865
mp 6659 7866 6685
mp 6398 7867 6493
subst 2350 7766 7530 7861 7868
subst 2347 2348 7530 7869 2727
mp 7658 7765 7870
subst 7527 7531 6062 7657 7871
refl 7516
law 7873
subst 7526 7516 6062 7872 7874
+ 51 6270
+ 6062 7876
+ 51 6276
+ 6086 7878
= 7879 6086
imp 6970 7880
imp 621 7881
+ 58 6976
+ 51 6285
+ 7883 7884
= 7885 669
imp 6978 7886
imp 621 7887
all 7888
+ 58 592
+ 51 1480
+ 7890 7891
= 7892 237
imp 6985 7893
imp 674 7894
all 7895
all 7896
+ 845 709
= 7898 237
imp 6994 7899
imp 674 7900
all 7901
all 7902
all 7903
spec 725 6061 738
spec 7904 6270 7905
spec 7897 54 7906
spec 7889 6061 7907
spec 7882 0 7908
mp 621 7909 744
mp 6968 7910 7089
= 1 7876
= 7517 6062
+ 584 6081
= 7461 7914
+ 7914 0
= 7524 7916
imp 3739 7917
imp 7915 7918
= 7483 8
+ 7483 1
= 7921 11
imp 3739 7922
imp 7920 7923
all 7924
= 7503 8
+ 7503 20
= 7927 11
imp 207 7928
imp 7926 7929
all 7930
all 7931
spec 214 7517 487
spec 7932 1 7933
spec 7925 6062 7934
spec 7919 7876 7935
= 7461 0
+ 54 7468
+ 54 7460
= 7939 0
+ 58 7119
+ 6503 7941
+ 58 7124
+ 6519 7943
= 7944 6086
imp 7126 7945
imp 933 7946
+ 58 7132
+ 6533 7948
= 7949 669
imp 7134 7950
imp 933 7951
all 7952
+ 58 3766
+ 6543 7954
= 7955 237
imp 7141 7956
imp 952 7957
all 7958
all 7959
+ 2250 966
= 7961 237
imp 6552 7962
imp 952 7963
all 7964
all 7965
all 7966
spec 982 6502 995
spec 7967 7119 7968
spec 7960 54 7969
spec 7953 6061 7970
spec 7947 0 7971
mp 933 7972 1001
mp 7123 7973 7185
= 7468 7941
= 7460 0
= 7939 6662
imp 7976 7977
imp 6661 7978
= 7482 0
+ 54 7482
= 7981 11
imp 7980 7982
imp 2526 7983
all 7984
spec 2535 7468 2536
spec 7985 6503 7986
spec 7979 7941 7987
mp 6659 7988 6685
+ 6068 6507
+ 6067 6506
= 7991 7119
+ 6076 6516
= 7993 7124
+ 6083 6520
= 7995 7943
imp 7994 7996
imp 621 7997
+ 6092 6530
= 7999 8
+ 6098 6534
= 8001 669
imp 8000 8002
imp 621 8003
all 8004
+ 1800 6540
= 8006 8
+ 6108 6544
= 8008 237
imp 8007 8009
imp 674 8010
all 8011
all 8012
spec 6125 6506 6126
spec 8013 54 8014
spec 8005 7119 8015
spec 7998 0 8016
mp 621 8017 744
+ 6066 6505
= 8019 6505
+ 6075 6515
= 8021 6515
+ 6136 6571
= 8023 7154
imp 8022 8024
imp 621 8025
+ 6091 6529
= 8027 8
+ 6145 6579
= 8029 669
imp 8028 8030
imp 621 8031
all 8032
+ 1479 3765
= 8034 8
+ 6154 6587
= 8036 237
imp 8035 8037
imp 674 8038
all 8039
all 8040
spec 6170 6505 6171
spec 8041 54 8042
spec 8033 6505 8043
spec 8026 8 8044
mp 621 8045 744
+ 6181 6614
= 8047 6614
imp 6792 8048
imp 933 8049
+ 6189 6622
= 8051 669
imp 6800 8052
imp 933 8053
all 8054
+ 6198 6630
= 8056 237
imp 6808 8057
imp 952 8058
all 8059
all 8060
spec 6214 6504 6215
spec 8061 54 8062
spec 8055 6504 8063
spec 8050 20 8064
mp 933 8065 1001
mp 6790 8066 6832
mp 8020 8046 8067
mp 7992 8018 8068
= 7467 6068
= 7459 6246
= 7460 6249
imp 5228 8072
imp 8071 8073
= 7481 8
= 7482 11
imp 6666 8076
imp 8075 8077
all 8078
= 7501 8
+ 7501 20
= 8081 11
imp 207 8082
imp 8080 8083
all 8084
all 8085
spec 214 7467 487
spec 8086 490 8087
spec 8079 6068 8088
spec 8074 6507 8089
= 7459 0
+ 6068 7876
+ 6067 6270
= 8093 6067
+ 6076 6276
= 8095 6076
+ 6083 7878
= 8097 6083
imp 8096 8098
imp 621 8099
+ 6092 6285
= 8101 8
+ 6098 7884
= 8103 669
imp 8102 8104
imp 621 8105
all 8106
+ 1800 1480
= 8108 8
+ 6108 7891
= 8110 237
imp 8109 8111
imp 674 8112
all 8113
all 8114
spec 6125 6270 6126
spec 8115 54 8116
spec 8107 6067 8117
spec 8100 0 8118
mp 621 8119 744
+ 6136 6323
= 8121 6136
imp 6322 8122
imp 621 8123
+ 6145 6330
= 8125 669
imp 6329 8126
imp 621 8127
all 8128
+ 6154 6337
= 8130 237
imp 6336 8131
imp 674 8132
all 8133
all 8134
spec 6170 6066 6171
spec 8135 54 8136
spec 8129 6066 8137
spec 8124 8 8138
mp 621 8139 744
mp 6320 8140 6395
mp 8094 8120 8141
= 7459 6249
imp 3739 8143
imp 6247 8144
= 7481 11
imp 3739 8146
imp 6253 8147
all 8148
spec 6264 1 6265
spec 8149 6068 8150
spec 8145 7876 8151
mp 6245 8152 6495
= 1 6270
spec 5352 6270 5353
= 1 6066
spec 5357 6066 5358
= 1 6065
spec 5362 6065 5363
spec 5367 1 5368
mp 5380 8160 5386
mp 8158 8159 8161
mp 8156 8157 8162
mp 8154 8155 8163
mp 7912 8153 8164
subst 8091 8092 6068 8142 8165
mp 8070 8090 8166
mp 6658 8167 6955
subst 7976 7990 7941 8069 8168
mp 7975 7989 8169
subst 7940 7942 6062 7974 8170
spec 217 7468 487
subst 7937 7938 6062 8171 8172
mp 7913 7936 8173
mp 7912 8174 8164
subst 7525 7877 6062 7911 8175
subst 7525 6062 7516 7875 8176
mp 7522 7523 8177
intro 8178
mp 7480 7520 8179
+ 7470 0
= 8181 7459
imp 8182 86
all 8183
imp 8184 86
= 7422 7481
imp 8186 86
all 8187
imp 8188 86
+ 7481 8
= 7490 8190
imp 8191 86
all 8192
imp 8193 86
imp 5684 8194
imp 8189 8195
+ 7672 0
= 8197 7501
imp 8198 86
all 8199
imp 8200 86
+ 7674 0
+ 7501 8
= 8202 8203
imp 8204 86
all 8205
imp 8206 86
imp 100 8207
imp 8201 8208
all 8209
+ 226 365
+ 8211 119
+ 8212 0
= 8213 104
imp 8214 86
all 8215
imp 8216 86
+ 8212 20
+ 8218 0
= 8219 127
imp 8220 86
all 8221
imp 8222 86
imp 100 8223
imp 8217 8224
all 8225
all 8226
spec 136 7391 487
spec 8227 7467 8228
spec 8210 9 8229
spec 8196 490 8230
= 11 1
imp 8232 86
all 8233
imp 8234 86
= 5957 399
imp 8236 86
all 8237
imp 8238 86
= 7416 490
imp 8240 86
all 8241
imp 8242 86
= 7422 6002
imp 8244 86
all 8245
imp 8246 86
imp 100 8247
imp 8243 8248
+ 6033 0
= 8250 522
imp 8251 86
all 8252
imp 8253 86
+ 7362 0
= 8255 7470
imp 8256 86
all 8257
imp 8258 86
imp 100 8259
imp 8254 8260
all 8261
+ 8211 0
= 8263 104
imp 8264 86
all 8265
imp 8266 86
+ 8211 20
+ 8268 0
= 8269 127
imp 8270 86
all 8271
imp 8272 86
imp 100 8273
imp 8267 8274
all 8275
all 8276
spec 136 490 487
spec 8277 16 8278
spec 8262 0 8279
spec 8249 1 8280
= 490 16
= 7416 8
imp 8283 86
all 8284
imp 8285 86
imp 5228 8286
spec 102 490 487
spec 8287 16 8288
= 0 399
refl 16
law 8291
subst 8290 16 490 487 8292
mp 8282 8289 8293
mp 8239 8281 8294
spec 102 0 487
spec 101 1 8296
mp 174 8297 487
mp 8235 8295 8298
mp 8185 8231 8299
mp 7453 8300 487
mp 7476 8180 8301
mp 7466 7469 8302
intro 8303
mp 7454 7458 8304
mp 5961 7449 8305
intro 8306
intro 8307
gen 8308
gen 8309
gen 8310
gen 8311
spec 5956 365 8312
spec 5949 119 8313
spec 5942 20 8314
spec 5938 370 8315
mp 5764 8316 487
mp 5765 8317 487
intro 8318
mp 5767 487 8319
mp 5761 487 487
* 370 54
+ 8322 20
= 8323 5763
spec 5776 54 487
* 400 54
+ 8326 104
= 8327 0
+ 20 370
+ 400 104
= 0 8330
+ 400 0
+ 0 400
= 8332 8333
spec 18 370 487
spec 8334 20 8335
refl 5762
law 8337
subst 8331 5762 8329 8336 8338
= 8327 375
spec 56 370 487
refl 8323
law 8342
subst 8340 8322 370 8341 8343
subst 8328 5762 8329 8336 8344
subst 8328 8329 5762 8339 8345
subst 8328 5762 5763 487 8346
mp 8324 8325 8347
intro 8348
mp 5778 8321 8349
intro 8350
intro 8351
mp 5782 8320 8352
intro 8353
mp 5785 5934 8354
intro 8355
+ 226 119
= 8357 370
= 8330 5774
imp 376 8359
imp 403 8360
= 16 5807
+ 5807 119
+ 8 370
= 8363 8364
imp 387 8365
imp 8362 8366
all 8367
= 16 20
+ 20 227
+ 8 400
= 8370 8371
imp 403 8372
imp 8369 8373
all 8374
all 8375
= 375 5807
+ 8 5807
= 490 8378
imp 8377 8379
imp 8369 8380
all 8381
all 8382
all 8383
= 375 119
+ 8 119
= 490 8386
imp 8385 8387
imp 8369 8388
all 8389
all 8390
all 8391
all 8392
+ 8370 0
= 8394 522
imp 8395 86
all 8396
imp 8397 86
= 5957 8370
imp 8399 86
all 8400
imp 8401 86
imp 5991 5228
imp 8286 8403
spec 197 490 487
spec 8404 8386 8405
s 8370
+ 8407 0
= 8408 522
imp 8409 86
all 8410
imp 8411 86
imp 8412 86
+ 104 226
s 8414
+ 8415 0
= 8416 8
imp 8417 86
all 8418
imp 8419 86
imp 8420 86
= 11 8414
imp 8422 86
all 8423
imp 8424 86
imp 8421 8425
spec 359 8386 487
spec 8426 490 8427
+ 399 227
+ 8429 522
s 8430
+ 8431 0
= 8432 8430
imp 8433 86
all 8434
imp 8435 86
+ 16 119
+ 8437 490
spec 164 8438 487
+ 104 8386
+ 8440 8407
+ 8441 0
= 8442 8430
imp 8443 86
all 8444
imp 8445 86
= 8432 8441
imp 8447 86
all 8448
imp 8449 86
+ 490 226
+ 8451 551
s 8452
+ 8453 0
+ 119 8370
+ 8455 8415
= 8454 8456
imp 8457 86
all 8458
imp 8459 86
+ 8456 0
= 8461 8
imp 8462 86
all 8463
imp 8464 86
= 8454 8
imp 8466 86
all 8467
imp 8468 86
imp 8465 8469
imp 8460 8470
+ 522 365
+ 8472 6033
s 8473
+ 8474 0
= 8475 20
imp 8476 86
all 8477
imp 8478 86
= 8475 8
imp 8480 86
all 8481
imp 8482 86
imp 100 8483
imp 8479 8484
all 8485
+ 20 375
s 8386
+ 8487 8488
s 8438
spec 117 8490 487
spec 8486 8489 8491
spec 8471 8438 8492
+ 8490 1
= 8494 8489
spec 8448 1 487
+ 8431 1
= 8497 0
+ 58 7914
= 0 8441
= 8441 0
+ 585 6696
+ 606 8502
+ 58 8503
+ 607 6077
+ 219 8505
+ 584 8506
+ 51 8507
+ 8504 8508
+ 8503 8507
= 8510 7914
+ 586 6708
+ 219 8512
+ 608 6093
+ 607 8514
+ 585 8515
+ 8513 8516
+ 585 6976
= 8517 8518
+ 58 8513
+ 51 8516
+ 8520 8521
+ 58 8518
= 8522 8523
imp 8519 8524
imp 621 8525
+ 607 4010
+ 608 600
+ 586 8528
+ 8527 8529
= 8530 8
+ 58 8527
+ 51 8529
+ 8532 8533
= 8534 669
imp 8531 8535
imp 621 8536
all 8537
+ 608 4018
+ 599 624
+ 587 8540
+ 8539 8541
= 8542 8
+ 58 8539
+ 51 8541
+ 8544 8545
= 8546 237
imp 8543 8547
imp 674 8548
all 8549
all 8550
+ 599 4029
+ 8552 104
= 8553 8
+ 58 8552
+ 8555 709
= 8556 237
imp 8554 8557
imp 674 8558
all 8559
all 8560
all 8561
spec 725 8503 738
spec 8562 8507 8563
spec 8551 54 8564
spec 8538 7914 8565
spec 8526 0 8566
mp 621 8567 744
+ 8502 8506
= 8569 6081
+ 8512 8515
= 8571 6976
+ 51 8512
+ 58 8515
+ 8573 8574
= 8575 7883
imp 8572 8576
imp 933 8577
+ 4010 8528
= 8579 8
+ 51 4010
+ 58 8528
+ 8581 8582
= 8583 669
imp 8580 8584
imp 933 8585
all 8586
+ 4018 8540
= 8588 8
+ 51 4018
+ 58 8540
+ 8590 8591
= 8592 237
imp 8589 8593
imp 952 8594
all 8595
all 8596
+ 4029 104
= 8598 8
+ 51 4029
+ 8600 966
= 8601 237
imp 8599 8602
imp 952 8603
all 8604
all 8605
all 8606
spec 982 8502 995
spec 8607 8506 8608
spec 8597 54 8609
spec 8587 6081 8610
spec 8578 8 8611
mp 933 8612 1001
+ 6696 8505
= 8614 6078
+ 6708 8514
= 8616 6094
+ 58 6708
+ 51 8514
+ 8618 8619
= 8620 7019
imp 8617 8621
imp 621 8622
+ 611 600
= 8624 8
+ 58 611
+ 51 600
+ 8626 8627
= 8628 669
imp 8625 8629
imp 621 8630
all 8631
+ 631 624
= 8633 8
+ 51 624
+ 4205 8635
= 8636 237
imp 8634 8637
imp 674 8638
all 8639
all 8640
+ 659 104
= 8642 8
+ 4212 709
= 8644 237
imp 8643 8645
imp 674 8646
all 8647
all 8648
all 8649
spec 725 6696 738
spec 8650 8505 8651
spec 8641 54 8652
spec 8632 6078 8653
spec 8623 20 8654
mp 621 8655 744
= 6187 6093
+ 51 6093
+ 6801 8658
= 8659 6190
imp 8657 8660
imp 621 8661
+ 51 590
+ 6809 8663
= 8664 669
imp 6197 8665
imp 621 8666
all 8667
+ 630 623
= 8669 8
+ 937 936
= 8671 237
imp 8670 8672
imp 674 8673
all 8674
all 8675
+ 658 104
= 8677 8
+ 946 709
= 8679 237
imp 8678 8680
imp 674 8681
all 8682
all 8683
all 8684
spec 725 6074 738
spec 8685 6077 8686
spec 8676 54 8687
spec 8668 6077 8688
spec 8662 104 8689
mp 621 8690 744
spec 6224 119 6237
mp 933 8692 1001
mp 933 8693 1001
mp 6180 8691 8694
mp 8615 8656 8695
mp 8570 8613 8696
mp 8511 8568 8697
= 8488 8508
= 8487 8504
+ 584 8513
= 8440 8701
= 8407 0
+ 8701 0
= 8441 8704
imp 8703 8705
imp 8702 8706
= 8455 8
= 8415 0
= 8456 11
imp 8709 8710
imp 8708 8711
all 8712
+ 227 8414
= 8714 8
+ 8714 20
= 8716 11
imp 207 8717
imp 8715 8718
all 8719
all 8720
spec 214 8487 487
spec 8721 8488 8722
spec 8713 8504 8723
spec 8707 8508 8724
= 8440 0
+ 51 6464
+ 58 6838
+ 8727 8728
+ 6464 6838
= 8730 8503
+ 219 6092
+ 219 6709
+ 8732 8733
= 8734 8513
+ 51 8732
+ 58 8733
+ 8736 8737
= 8738 8520
imp 8735 8739
imp 933 8740
+ 1801 613
= 8742 8
+ 51 1801
+ 58 613
+ 8744 8745
= 8746 669
imp 8743 8747
imp 933 8748
all 8749
+ 1813 633
= 8751 8
+ 58 633
+ 1929 8753
= 8754 237
imp 8752 8755
imp 952 8756
all 8757
all 8758
+ 1829 104
= 8760 8
+ 1937 966
= 8762 237
imp 8761 8763
imp 952 8764
all 8765
all 8766
all 8767
spec 982 6464 995
spec 8768 6838 8769
spec 8759 54 8770
spec 8750 8503 8771
spec 8741 0 8772
mp 933 8773 1001
+ 6076 6697
= 8775 8502
+ 6092 6709
= 8777 8512
+ 6289 6714
= 8779 8573
imp 8778 8780
imp 1359 8781
+ 1800 612
= 8783 8
+ 6297 6723
= 8785 1373
imp 8784 8786
imp 1359 8787
all 8788
+ 1812 632
= 8790 8
+ 1974 843
= 8792 237
imp 8791 8793
imp 1378 8794
all 8795
all 8796
+ 1828 104
= 8798 8
+ 1982 709
= 8800 237
imp 8799 8801
imp 1378 8802
all 8803
all 8804
all 8805
spec 1406 6076 1407
spec 8806 6697 8807
spec 8797 1 8808
spec 8789 8502 8809
spec 8782 8 8810
mp 1359 8811 1413
+ 6075 6696
= 8813 6696
+ 6091 6708
= 8815 6708
+ 6145 6758
= 8817 8618
imp 8816 8818
imp 621 8819
= 4786 8
+ 6154 6766
= 8822 669
imp 8821 8823
imp 621 8824
all 8825
= 4788 8
+ 2015 889
= 8828 237
imp 8827 8829
imp 674 8830
all 8831
all 8832
+ 1505 104
= 8834 8
+ 2021 709
= 8836 237
imp 8835 8837
imp 674 8838
all 8839
all 8840
all 8841
spec 725 6075 738
spec 8842 6696 8843
spec 8833 54 8844
spec 8826 6696 8845
spec 8820 20 8846
mp 621 8847 744
= 6365 6090
+ 6189 6801
= 8850 6801
imp 8849 8851
imp 933 8852
+ 6198 6809
= 8854 669
imp 6372 8855
imp 933 8856
all 8857
= 3017 8
= 4822 237
imp 8859 8860
imp 952 8861
all 8862
all 8863
+ 1715 966
= 8865 237
imp 8678 8866
imp 952 8867
all 8868
all 8869
all 8870
spec 982 6074 995
spec 8871 6074 8872
spec 8864 54 8873
spec 8858 6074 8874
spec 8853 104 8875
mp 933 8876 1001
spec 3057 119 3079
mp 1359 8878 1413
mp 1359 8879 1413
mp 6360 8877 8880
mp 8814 8848 8881
mp 8776 8812 8882
mp 8731 8774 8883
= 375 8728
= 20 8727
+ 606 8732
= 104 8887
= 8386 0
+ 8887 0
= 8440 8890
imp 8889 8891
imp 8888 8892
= 8370 0
= 8455 11
imp 8894 8895
imp 5318 8896
all 8897
spec 6854 375 6855
spec 8898 8727 8899
spec 8893 8728 8900
= 0 8887
= 8887 0
+ 1 6464
+ 1 8732
= 8905 5
= 8732 0
+ 1 6092
= 8908 5
= 6092 0
+ 104 6091
= 8911 105
= 6091 0
+ 1 6090
= 8914 5
= 6090 0
= 6090 2
refl 6074
law 8918
subst 8917 608 1 2674 8919
subst 8916 1358 1 2635 8920
refl 6424
law 8922
subst 8915 6074 1 8921 8923
+ 0 6090
= 6091 8925
refl 6075
law 8927
subst 8926 607 1 2685 8928
subst 8913 6424 1358 8924 8929
subst 8913 1358 1 2635 8930
refl 6472
law 8932
subst 8912 6075 1 8931 8933
+ 0 6091
= 6092 8935
refl 6076
law 8937
subst 8936 585 20 3245 8938
subst 8910 6472 3235 8934 8939
subst 8910 3235 20 3237 8940
refl 6468
law 8942
subst 8909 6076 20 8941 8943
+ 0 6092
= 8732 8945
refl 6464
law 8947
subst 8946 606 1 2778 8948
subst 8907 6468 3225 8944 8949
subst 8907 3225 20 3226 8950
refl 8904
law 8952
subst 8906 6464 20 8951 8953
+ 0 8732
= 8887 8955
refl 8727
law 8957
subst 8956 51 1 2718 8958
subst 8903 8904 3225 8954 8959
subst 8903 3225 20 3226 8960
subst 8902 8727 20 8961 8958
mp 8886 8901 8962
+ 606 6276
+ 58 8964
+ 51 6838
+ 8965 8966
+ 8964 6838
= 8968 6838
+ 219 6285
+ 8970 8733
= 8971 8733
+ 58 8970
+ 51 8733
+ 8973 8974
= 8975 8737
imp 8972 8976
imp 621 8977
+ 1481 613
= 8979 8
+ 58 1481
+ 51 613
+ 8981 8982
= 8983 669
imp 8980 8984
imp 621 8985
all 8986
+ 1492 633
= 8988 8
+ 1604 797
= 8990 237
imp 8989 8991
imp 674 8992
all 8993
all 8994
+ 1507 104
= 8996 8
+ 1612 709
= 8998 237
imp 8997 8999
imp 674 9000
all 9001
all 9002
all 9003
spec 725 8964 738
spec 9004 6838 9005
spec 8995 54 9006
spec 8987 6838 9007
spec 8978 0 9008
mp 621 9009 744
+ 6276 6697
= 9011 6697
+ 6285 6709
= 9013 6709
+ 7884 6714
= 9015 6714
imp 9014 9016
imp 1359 9017
= 4749 8
+ 7891 6723
= 9020 1373
imp 9019 9021
imp 1359 9022
all 9023
= 4751 8
+ 1646 843
= 9026 237
imp 9025 9027
imp 1378 9028
all 9029
all 9030
+ 1506 104
= 9032 8
+ 1653 709
= 9034 237
imp 9033 9035
imp 1378 9036
all 9037
all 9038
all 9039
spec 1406 6276 1407
spec 9040 6697 9041
spec 9031 1 9042
spec 9024 6697 9043
spec 9018 8 9044
mp 1359 9045 1413
+ 6330 6758
= 9047 6758
imp 8816 9048
imp 1359 9049
+ 6337 6766
= 9051 1373
imp 8821 9052
imp 1359 9053
all 9054
= 4790 237
imp 8827 9056
imp 1378 9057
all 9058
all 9059
+ 1684 709
= 9061 237
imp 8835 9062
imp 1378 9063
all 9064
all 9065
all 9066
spec 1406 6075 1407
spec 9067 6696 9068
spec 9060 1 9069
spec 9055 6696 9070
spec 9050 20 9071
mp 1359 9072 1413
mp 8814 9073 8881
mp 9012 9046 9074
mp 8969 9010 9075
= 104 8966
= 0 8965
+ 584 8970
= 8 9079
+ 9079 0
= 8386 9081
imp 1778 9082
imp 9080 9083
= 8370 11
imp 2331 9085
imp 40 9086
all 9087
spec 213 104 3101
spec 9088 8965 9089
spec 9084 8966 9090
= 0 9079
= 9079 0
+ 0 8964
+ 8 8970
= 9095 11
= 8970 0
+ 1 6276
+ 1 6285
= 9099 5
= 6285 0
+ 1 6091
= 9102 5
refl 6420
law 9104
subst 9103 6075 1 8931 9105
= 6285 8935
refl 6276
law 9108
subst 9107 219 1 2696 9109
subst 9101 6420 1358 9106 9110
subst 9101 1358 1 2635 9111
refl 9098
law 9113
subst 9100 6276 1 9112 9114
+ 0 6285
= 8970 9116
refl 8964
law 9118
subst 9117 606 1 2778 9119
subst 9097 9098 1358 9115 9120
subst 9097 1358 1 2635 9121
refl 9094
law 9123
subst 9096 8964 1 9122 9124
+ 0 8970
= 9079 9126
refl 8965
law 9128
subst 9127 58 0 3130 9129
subst 9093 9094 2 9125 9130
subst 9093 2 0 3108 9131
subst 9092 8965 0 9132 9129
mp 9078 9091 9133
+ 606 8733
= 0 9135
= 9135 0
+ 1 6838
+ 1 8733
= 9139 5
= 8733 0
+ 1 6709
= 9142 5
= 6709 0
+ 1 6708
= 9145 5
= 6708 0
+ 119 6090
= 9148 120
refl 6870
law 9150
subst 9149 6074 1 8921 9151
= 6708 8925
refl 6696
law 9154
subst 9153 586 104 2757 9155
subst 9147 6870 2747 9152 9156
subst 9147 2747 104 2749 9157
refl 6866
law 9159
subst 9146 6696 104 9158 9160
+ 0 6708
= 6709 9162
refl 6697
law 9164
subst 9163 219 1 2696 9165
subst 9144 6866 2733 9161 9166
subst 9144 2733 104 2734 9167
refl 6862
law 9169
subst 9143 6697 104 9168 9170
+ 0 6709
= 8733 9172
refl 6838
law 9174
subst 9173 606 1 2778 9175
subst 9141 6862 2733 9171 9176
subst 9141 2733 104 2734 9177
refl 9138
law 9179
subst 9140 6838 104 9178 9180
+ 0 8733
= 9135 9182
refl 8966
law 9184
subst 9183 51 1 2718 9185
subst 9137 9138 2733 9181 9186
subst 9137 2733 104 2734 9187
subst 9136 8966 104 9188 9185
mp 9077 9134 9189
subst 8889 8967 8728 9076 9190
mp 8885 8963 9191
subst 8726 8729 8504 8884 9192
mp 8700 8725 9193
+ 54 8386
+ 54 8370
= 9196 0
+ 51 6660
+ 584 6699
+ 51 9199
+ 9198 9200
+ 6660 9199
= 9202 8507
+ 219 6527
+ 585 6711
+ 9204 9205
= 9206 8516
+ 51 9204
+ 51 9205
+ 9208 9209
= 9210 8521
imp 9207 9211
imp 1359 9212
+ 586 1082
+ 2081 9214
= 9215 8
+ 51 2081
+ 51 9214
+ 9217 9218
= 9219 1373
imp 9216 9220
imp 1359 9221
all 9222
+ 587 1098
+ 2092 9224
= 9225 8
+ 51 9224
+ 2205 9227
= 9228 237
imp 9226 9229
imp 1378 9230
all 9231
all 9232
+ 2106 104
= 9234 8
+ 2213 709
= 9236 237
imp 9235 9237
imp 1378 9238
all 9239
all 9240
all 9241
spec 1406 6660 1407
spec 9242 9199 9243
spec 9233 1 9244
spec 9223 8507 9245
spec 9213 0 9246
mp 1359 9247 1413
+ 6513 6699
= 9249 8506
+ 6527 6711
= 9251 8515
+ 58 6711
+ 6533 9253
= 9254 8574
imp 9252 9255
imp 933 9256
+ 1795 1082
= 9258 8
+ 58 1082
+ 6543 9260
= 9261 669
imp 9259 9262
imp 933 9263
all 9264
+ 1808 1098
= 9266 8
+ 58 1098
+ 2250 9268
= 9269 237
imp 9267 9270
imp 952 9271
all 9272
all 9273
+ 1824 104
= 9275 8
+ 2258 966
= 9277 237
imp 9276 9278
imp 952 9279
all 9280
all 9281
all 9282
spec 982 6513 995
spec 9283 6699 9284
spec 9274 54 9285
spec 9265 8506 9286
spec 9257 8 9287
mp 933 9288 1001
+ 6512 6698
= 9290 8505
+ 6526 6710
= 9292 8514
+ 6578 6759
= 9294 8619
imp 9293 9295
imp 1359 9296
= 1311 8
+ 6586 6767
= 9299 1373
imp 9298 9300
imp 1359 9301
all 9302
= 1313 8
+ 2014 1316
= 9305 237
imp 9304 9306
imp 1378 9307
all 9308
all 9309
+ 1111 104
= 9311 8
+ 2020 709
= 9313 237
imp 9312 9314
imp 1378 9315
all 9316
all 9317
all 9318
spec 1406 6512 1407
spec 9319 6698 9320
spec 9310 1 9321
spec 9303 8505 9322
spec 9297 20 9323
mp 1359 9324 1413
= 6619 6093
+ 6621 6802
= 9327 8658
imp 9326 9328
imp 1359 9329
+ 6629 6810
= 9331 1373
imp 6628 9332
imp 1359 9333
all 9334
= 1360 8
= 1364 237
imp 9336 9337
imp 1378 9338
all 9339
all 9340
+ 1110 104
= 9342 8
+ 1370 709
= 9344 237
imp 9343 9345
imp 1378 9346
all 9347
all 9348
all 9349
spec 1406 6511 1407
spec 9350 6514 9351
spec 9341 1 9352
spec 9335 6077 9353
spec 9330 104 9354
mp 1359 9355 1413
spec 1420 119 1440
mp 933 9357 1001
mp 621 9358 744
mp 6612 9356 9359
mp 9291 9325 9360
mp 9250 9289 9361
mp 9203 9248 9362
= 8386 9200
= 54 9198
+ 606 9204
= 54 9366
+ 9366 0
= 9196 9368
imp 8894 9369
imp 9367 9370
= 8414 0
+ 54 8414
= 9373 11
imp 9372 9374
imp 2526 9375
all 9376
spec 2535 8386 2536
spec 9377 9198 9378
spec 9371 9200 9379
spec 2544 6660 2546
= 54 6513
spec 2550 6513 2556
= 54 6512
spec 2560 6512 2566
= 54 6511
spec 2570 6511 2576
spec 2580 54 2586
mp 2598 9388 2609
mp 9386 9387 9389
mp 9384 9385 9390
mp 9382 9383 9391
mp 6661 9381 9392
mp 9365 9380 9393
+ 51 6400
+ 51 6903
+ 9395 9396
+ 6400 6903
= 9398 9199
+ 585 6285
+ 219 6711
+ 9400 9401
= 9402 9205
+ 51 9400
+ 51 9401
+ 9404 9405
= 9406 9209
imp 9403 9407
imp 1359 9408
+ 2085 1083
= 9410 8
+ 51 2085
+ 51 1083
+ 9412 9413
= 9414 1373
imp 9411 9415
imp 1359 9416
all 9417
+ 2095 1099
= 9419 8
+ 2206 1226
= 9421 237
imp 9420 9422
imp 1378 9423
all 9424
all 9425
+ 2109 104
= 9427 8
+ 2214 709
= 9429 237
imp 9428 9430
imp 1378 9431
all 9432
all 9433
all 9434
spec 1406 6400 1407
spec 9435 6903 9436
spec 9426 1 9437
spec 9418 9199 9438
spec 9409 0 9439
mp 1359 9440 1413
+ 6276 6699
= 9442 6699
+ 6285 6711
= 9444 6711
+ 6288 6715
= 9446 9253
imp 9445 9447
imp 621 9448
+ 1480 1082
= 9450 8
+ 6296 6724
= 9452 669
imp 9451 9453
imp 621 9454
all 9455
+ 1491 1098
= 9457 8
+ 2251 1271
= 9459 237
imp 9458 9460
imp 674 9461
all 9462
all 9463
+ 2259 709
= 9465 237
imp 9033 9466
imp 674 9467
all 9468
all 9469
all 9470
spec 725 6276 738
spec 9471 6699 9472
spec 9464 54 9473
spec 9456 6699 9474
spec 9449 8 9475
mp 621 9476 744
+ 6075 6698
= 9478 6698
+ 6091 6710
= 9480 6710
+ 6330 6759
= 9482 6759
imp 9481 9483
imp 1359 9484
+ 1479 1081
= 9486 8
+ 6337 6767
= 9488 1373
imp 9487 9489
imp 1359 9490
all 9491
+ 1490 1097
= 9493 8
+ 1677 1316
= 9495 237
imp 9494 9496
imp 1378 9497
all 9498
all 9499
spec 9067 6698 9068
spec 9500 1 9501
spec 9492 6698 9502
spec 9485 20 9503
mp 1359 9504 1413
= 6799 6528
+ 6189 6802
= 9507 6802
imp 9506 9508
imp 1359 9509
+ 6198 6810
= 9511 1373
imp 6808 9512
imp 1359 9513
all 9514
= 4245 8
+ 1708 1363
= 9517 237
imp 9516 9518
imp 1378 9519
all 9520
all 9521
+ 1715 709
= 9523 237
imp 8678 9524
imp 1378 9525
all 9526
all 9527
all 9528
spec 1406 6074 1407
spec 9529 6514 9530
spec 9522 1 9531
spec 9515 6514 9532
spec 9510 104 9533
mp 1359 9534 1413
spec 4283 119 4303
mp 933 9536 1001
mp 1359 9537 1413
mp 6792 9535 9538
mp 9479 9505 9539
mp 9443 9477 9540
mp 9399 9441 9541
= 119 9396
= 8 9395
+ 606 9400
= 20 9545
+ 9545 0
= 8370 9547
imp 2331 9548
imp 9546 9549
= 8414 11
imp 1045 9551
imp 206 9552
all 9553
spec 5323 119 5324
spec 9554 9395 9555
spec 9550 9396 9556
= 0 9545
= 9545 0
+ 1 6400
+ 1 9400
= 9561 5
= 9400 0
+ 20 6285
= 9564 28
refl 6416
law 9566
subst 9565 6276 1 9112 9567
= 9400 9116
refl 6400
law 9570
subst 9569 584 8 2707 9571
subst 9563 6416 2627 9568 9572
subst 9563 2627 8 2629 9573
refl 9560
law 9575
subst 9562 6400 8 9574 9576
+ 0 9400
= 9545 9578
refl 9395
law 9580
subst 9579 51 1 2718 9581
subst 9559 9560 2621 9577 9582
subst 9559 2621 8 2622 9583
subst 9558 9395 8 9584 9581
mp 9544 9557 9585
+ 606 9401
= 0 9587
= 9587 0
+ 1 6903
+ 1 9401
= 9591 5
= 9401 0
+ 1 6711
= 9594 5
= 6711 0
+ 1 6710
= 9597 5
= 6710 0
+ 1 6528
= 9600 5
= 6528 0
= 6528 2
refl 6514
law 9604
subst 9603 587 119 3170 9605
subst 9602 3159 119 3161 9606
refl 6915
law 9608
subst 9601 6514 119 9607 9609
+ 0 6528
= 6710 9611
refl 6698
law 9613
subst 9612 607 1 2685 9614
subst 9599 6915 3141 9610 9615
subst 9599 3141 119 3142 9616
refl 6911
law 9618
subst 9598 6698 119 9617 9619
+ 0 6710
= 6711 9621
refl 6699
law 9623
subst 9622 219 1 2696 9624
subst 9596 6911 3141 9620 9625
subst 9596 3141 119 3142 9626
refl 6907
law 9628
subst 9595 6699 119 9627 9629
+ 0 6711
= 9401 9631
refl 6903
law 9633
subst 9632 606 1 2778 9634
subst 9593 6907 3141 9630 9635
subst 9593 3141 119 3142 9636
refl 9590
law 9638
subst 9592 6903 119 9637 9639
+ 0 9401
= 9587 9641
refl 9396
law 9643
subst 9642 51 1 2718 9644
subst 9589 9590 3141 9640 9645
subst 9589 3141 119 3142 9646
subst 9588 9396 119 9647 9644
mp 9543 9586 9648
subst 8894 9397 9200 9542 9649
mp 9364 9394 9650
subst 9197 9201 8508 9363 9651
spec 217 8386 487
subst 8703 9195 8508 9652 9653
mp 8699 9194 9654
subst 8501 8509 8499 8698 9655
refl 8489
law 9657
subst 8500 8489 8499 9656 9658
+ 51 8964
+ 8499 9660
+ 7914 8964
= 9662 7914
+ 8518 8970
= 9664 8518
+ 51 8970
+ 8523 9666
= 9667 8523
imp 9665 9668
imp 621 9669
= 3575 8
+ 58 593
+ 51 1481
+ 9672 9673
= 9674 669
imp 9671 9675
imp 621 9676
all 9677
= 3577 8
= 3579 237
imp 9679 9680
imp 674 9681
all 9682
all 9683
+ 3486 104
= 9685 8
+ 3585 709
= 9687 237
imp 9686 9688
imp 674 9689
all 9690
all 9691
all 9692
spec 725 7914 738
spec 9693 8964 9694
spec 9684 54 9695
spec 9678 7914 9696
spec 9670 0 9697
mp 621 9698 744
= 6977 6976
= 7885 7883
imp 9700 9701
imp 621 9702
= 7892 669
imp 6985 9704
imp 621 9705
all 9706
= 3618 8
= 3620 237
imp 9708 9709
imp 674 9710
all 9711
all 9712
+ 3485 104
= 9714 8
+ 3626 709
= 9716 237
imp 9715 9717
imp 674 9718
all 9719
all 9720
all 9721
spec 725 6081 738
spec 9722 6276 9723
spec 9713 54 9724
spec 9707 6081 9725
spec 9703 8 9726
mp 621 9727 744
= 7017 6094
= 7020 7019
imp 9729 9730
imp 621 9731
= 7027 669
imp 7025 9733
imp 621 9734
all 9735
= 3659 8
= 3661 237
imp 9737 9738
imp 674 9739
all 9740
all 9741
+ 3484 104
= 9743 8
+ 3667 709
= 9745 237
imp 9744 9746
imp 674 9747
all 9748
all 9749
all 9750
spec 725 6078 738
spec 9751 6075 9752
spec 9742 54 9753
spec 9736 6078 9754
spec 9732 20 9755
mp 621 9756 744
= 7056 6093
= 7058 6190
imp 9758 9759
imp 621 9760
= 7064 669
imp 7063 9762
imp 621 9763
all 9764
= 934 8
= 3698 237
imp 9766 9767
imp 674 9768
all 9769
all 9770
+ 651 104
= 9772 8
+ 3702 709
= 9774 237
imp 9773 9775
imp 674 9776
all 9777
all 9778
all 9779
spec 725 6077 738
spec 9780 6074 9781
spec 9771 54 9782
spec 9765 6077 9783
spec 9761 104 9784
mp 621 9785 744
spec 1008 119 1031
mp 621 9787 744
mp 621 9788 744
mp 7051 9786 9789
mp 7012 9757 9790
mp 6970 9728 9791
mp 9663 9699 9792
= 1 9660
= 8490 8499
+ 584 8518
= 8431 9796
+ 9796 0
= 8497 9798
imp 3739 9799
imp 9797 9800
= 8453 8
+ 8453 1
= 9803 11
imp 3739 9804
imp 9802 9805
all 9806
= 8474 8
+ 8474 20
= 9809 11
imp 207 9810
imp 9808 9811
all 9812
all 9813
spec 214 8490 487
spec 9814 1 9815
spec 9807 8499 9816
spec 9801 9660 9817
= 8431 0
+ 54 8438
+ 54 8430
= 9821 0
+ 584 7124
+ 58 9823
+ 9198 9824
+ 6660 9823
= 9826 7914
+ 585 7132
+ 9204 9828
= 9829 8518
+ 58 9828
+ 9208 9831
= 9832 8523
imp 9830 9833
imp 933 9834
= 3857 8
+ 58 3767
+ 9217 9837
= 9838 669
imp 9836 9839
imp 933 9840
all 9841
= 3859 8
= 3862 237
imp 9843 9844
imp 952 9845
all 9846
all 9847
+ 2213 966
= 9849 237
imp 9235 9850
imp 952 9851
all 9852
all 9853
all 9854
spec 982 6660 995
spec 9855 9823 9856
spec 9848 54 9857
spec 9842 7914 9858
spec 9835 0 9859
mp 933 9860 1001
= 7133 6976
= 7949 7883
imp 9862 9863
imp 933 9864
= 7955 669
imp 7141 9866
imp 933 9867
all 9868
= 3898 8
= 3901 237
imp 9870 9871
imp 952 9872
all 9873
all 9874
spec 9283 7124 9284
spec 9875 54 9876
spec 9869 6081 9877
spec 9865 8 9878
mp 933 9879 1001
= 6576 6094
= 7160 7019
imp 9881 9882
imp 933 9883
= 7166 669
imp 6585 9885
imp 933 9886
all 9887
= 3929 8
= 3932 237
imp 9889 9890
imp 952 9891
all 9892
all 9893
+ 2020 966
= 9895 237
imp 9312 9896
imp 952 9897
all 9898
all 9899
all 9900
spec 982 6512 995
spec 9901 6515 9902
spec 9894 54 9903
spec 9888 6078 9904
spec 9884 20 9905
mp 933 9906 1001
= 6623 6190
imp 9326 9908
imp 933 9909
= 6631 669
imp 6628 9911
imp 933 9912
all 9913
= 3959 237
imp 9336 9915
imp 952 9916
all 9917
all 9918
+ 1370 966
= 9920 237
imp 9343 9921
imp 952 9922
all 9923
all 9924
all 9925
spec 982 6511 995
spec 9926 6514 9927
spec 9919 54 9928
spec 9914 6077 9929
spec 9910 104 9930
mp 933 9931 1001
mp 6612 9932 9359
mp 6569 9907 9933
mp 7126 9880 9934
mp 9827 9861 9935
= 8438 9824
= 8430 0
= 9821 9368
imp 9938 9939
imp 9367 9940
= 8452 0
+ 54 8452
= 9943 11
imp 9942 9944
imp 2526 9945
all 9946
spec 2535 8438 2536
spec 9947 9198 9948
spec 9941 9824 9949
mp 9365 9950 9393
+ 58 9199
+ 51 8503
+ 9952 9953
+ 9199 8503
= 9955 9823
+ 9205 8513
= 9957 9828
+ 58 9205
+ 51 8513
+ 9959 9960
= 9961 9831
imp 9958 9962
imp 621 9963
+ 9214 8527
= 9965 8
+ 58 9214
+ 51 8527
+ 9967 9968
= 9969 669
imp 9966 9970
imp 621 9971
all 9972
+ 9224 8539
= 9974 8
+ 58 9224
+ 51 8539
+ 9976 9977
= 9978 237
imp 9975 9979
imp 674 9980
all 9981
all 9982
+ 588 1118
+ 9984 104
= 9985 8
+ 58 9984
+ 9987 709
= 9988 237
imp 9986 9989
imp 674 9990
all 9991
all 9992
all 9993
spec 725 9199 738
spec 9994 8503 9995
spec 9983 54 9996
spec 9973 9823 9997
spec 9964 0 9998
mp 621 9999 744
+ 6699 8502
= 10001 7124
+ 6711 8512
= 10003 7132
+ 9253 8573
= 10005 7948
imp 10004 10006
imp 621 10007
+ 1082 4010
= 10009 8
+ 9260 8581
= 10011 669
imp 10010 10012
imp 621 10013
all 10014
+ 1098 4018
= 10016 8
+ 9268 8590
= 10018 237
imp 10017 10019
imp 674 10020
all 10021
all 10022
+ 1118 104
= 10024 8
+ 58 1118
+ 10026 709
= 10027 237
imp 10025 10028
imp 674 10029
all 10030
all 10031
all 10032
spec 725 6699 738
spec 10033 8502 10034
spec 10023 54 10035
spec 10015 7124 10036
spec 10008 8 10037
mp 621 10038 744
+ 6698 6696
= 10040 6515
+ 6710 6708
= 10042 6529
+ 6759 8618
= 10044 7159
imp 10043 10045
imp 933 10046
+ 1081 611
= 10048 8
+ 6767 8626
= 10050 669
imp 10049 10051
imp 933 10052
all 10053
+ 1097 631
= 10055 8
+ 1316 4205
= 10057 237
imp 10056 10058
imp 952 10059
all 10060
all 10061
+ 1117 104
= 10063 8
+ 1324 966
= 10065 237
imp 10064 10066
imp 952 10067
all 10068
all 10069
all 10070
spec 982 6698 995
spec 10071 6696 10072
spec 10062 54 10073
spec 10054 6515 10074
spec 10047 20 10075
mp 933 10076 1001
= 7290 6528
+ 6802 6801
= 10079 6622
imp 10078 10080
imp 933 10081
+ 6810 6809
= 10083 669
imp 7298 10084
imp 933 10085
all 10086
+ 1096 630
= 10088 8
+ 1363 937
= 10090 237
imp 10089 10091
imp 952 10092
all 10093
all 10094
+ 1116 104
= 10096 8
+ 1371 966
= 10098 237
imp 10097 10099
imp 952 10100
all 10101
all 10102
all 10103
spec 982 6514 995
spec 10104 6074 10105
spec 10095 54 10106
spec 10087 6514 10107
spec 10082 104 10108
mp 933 10109 1001
spec 7323 119 7343
mp 621 10111 744
mp 1359 10112 1413
mp 7285 10110 10113
mp 10041 10077 10114
mp 10002 10039 10115
mp 9956 10000 10116
= 490 9953
= 8437 9952
+ 584 9205
= 8429 10120
+ 10120 0
= 8430 10122
imp 5228 10123
imp 10121 10124
= 8451 8
= 8452 11
imp 6666 10127
imp 10126 10128
all 10129
= 8472 8
+ 8472 20
= 10132 11
imp 207 10133
imp 10131 10134
all 10135
all 10136
spec 214 8437 487
spec 10137 490 10138
spec 10130 9952 10139
spec 10125 9953 10140
= 8429 0
+ 58 6400
+ 10143 9396
+ 58 9400
+ 10145 9405
= 10146 9959
imp 9403 10147
imp 621 10148
+ 58 2085
+ 10150 9413
= 10151 669
imp 9411 10152
imp 621 10153
all 10154
+ 4711 1226
= 10156 237
imp 9420 10157
imp 674 10158
all 10159
all 10160
+ 4718 709
= 10162 237
imp 9428 10163
imp 674 10164
all 10165
all 10166
all 10167
spec 725 6400 738
spec 10168 6903 10169
spec 10161 54 10170
spec 10155 9199 10171
spec 10149 0 10172
mp 621 10173 744
mp 9399 10174 9541
= 16 10143
+ 584 9400
= 399 10177
+ 10177 0
= 8429 10179
imp 2331 10180
imp 10178 10181
= 8451 11
imp 1045 10183
imp 6253 10184
all 10185
spec 6264 119 6265
spec 10186 10143 10187
spec 10182 9396 10188
+ 8965 9395
+ 8964 6400
= 10191 6400
+ 8970 9400
= 10193 9400
+ 8973 9404
= 10195 10145
imp 10194 10196
imp 621 10197
= 4972 8
+ 8981 9412
= 10200 669
imp 10199 10201
imp 621 10202
all 10203
= 4974 8
= 4976 237
imp 10205 10206
imp 674 10207
all 10208
all 10209
spec 9004 6400 9005
spec 10210 54 10211
spec 10204 6400 10212
spec 10198 0 10213
mp 621 10214 744
+ 6276 6276
= 10216 6276
+ 6285 6285
= 10218 6285
+ 7884 6288
= 10220 6288
imp 10219 10221
imp 933 10222
= 5009 8
+ 7891 6296
= 10225 669
imp 10224 10226
imp 933 10227
all 10228
= 5011 8
= 5013 237
imp 10230 10231
imp 952 10232
all 10233
all 10234
+ 1653 966
= 10236 237
imp 9033 10237
imp 952 10238
all 10239
all 10240
all 10241
spec 982 6276 995
spec 10242 6276 10243
spec 10235 54 10244
spec 10229 6276 10245
spec 10223 8 10246
mp 933 10247 1001
= 6328 6091
+ 6330 6330
= 10250 6330
imp 10249 10251
imp 1359 10252
+ 6337 6337
= 10254 1373
imp 6336 10255
imp 1359 10256
all 10257
= 2978 8
= 5045 237
imp 10259 10260
imp 1378 10261
all 10262
all 10263
spec 9067 6075 9068
spec 10264 1 10265
spec 10258 6075 10266
spec 10253 20 10267
mp 1359 10268 1413
= 6367 6189
imp 8849 10270
imp 1359 10271
= 6373 1373
imp 6372 10273
imp 1359 10274
all 10275
= 3019 237
imp 8859 10277
imp 1378 10278
all 10279
all 10280
spec 9529 6074 9530
spec 10281 1 10282
spec 10276 6074 10283
spec 10272 104 10284
mp 1359 10285 1413
mp 6360 10286 8880
mp 6322 10269 10287
mp 10217 10248 10288
mp 10192 10215 10289
= 399 9081
imp 207 10291
imp 9080 10292
spec 6409 8965 6410
spec 10293 9395 10294
mp 9078 10295 9133
mp 9544 10296 9585
subst 6269 10190 10143 10290 10297
mp 10176 10189 10298
mp 9543 10299 9648
subst 10142 10144 9952 10175 10300
mp 10119 10141 10301
+ 8727 8966
+ 8736 8974
= 10304 9960
imp 8735 10305
imp 1359 10306
+ 8744 8982
= 10308 1373
imp 8743 10309
imp 1359 10310
all 10311
+ 1929 797
= 10313 237
imp 8752 10314
imp 1378 10315
all 10316
all 10317
+ 1937 709
= 10319 237
imp 8761 10320
imp 1378 10321
all 10322
all 10323
all 10324
spec 1406 6464 1407
spec 10325 6838 10326
spec 10318 1 10327
spec 10312 8503 10328
spec 10307 0 10329
mp 1359 10330 1413
mp 8731 10331 8883
= 522 8890
imp 1778 10333
imp 8888 10334
spec 6847 8727 6856
spec 10335 8966 10336
mp 8886 10337 8962
mp 9077 10338 9189
subst 5228 10303 9953 10332 10339
mp 10118 10302 10340
subst 9938 9954 9824 10117 10341
mp 9937 9951 10342
subst 9822 9825 8499 9936 10343
spec 217 8438 487
subst 9819 9820 8499 10344 10345
mp 9795 9818 10346
= 1 8964
spec 5352 8964 5353
= 1 6276
spec 5357 6276 5358
= 1 6075
spec 5362 6075 5363
= 1 6074
spec 5367 6074 5368
spec 5372 1 5373
mp 5380 10356 5386
mp 10354 10355 10357
mp 10352 10353 10358
mp 10350 10351 10359
mp 10348 10349 10360
mp 9794 10347 10361
subst 8498 9661 8499 9793 10362
subst 8498 8499 8489 9659 10363
mp 8495 8496 10364
intro 10365
mp 8450 8493 10366
+ 8440 0
= 10368 8429
imp 10369 86
all 10370
imp 10371 86
+ 8455 0
= 10373 8451
imp 10374 86
all 10375
imp 10376 86
+ 8451 8
= 8461 10378
imp 10379 86
all 10380
imp 10381 86
imp 8420 10382
imp 10377 10383
+ 8714 0
= 10385 8472
imp 10386 86
all 10387
imp 10388 86
+ 8716 0
+ 8472 8
= 10390 10391
imp 10392 86
all 10393
imp 10394 86
imp 100 10395
imp 10389 10396
all 10397
+ 226 5763
+ 10399 0
= 10400 104
imp 10401 86
all 10402
imp 10403 86
+ 10399 20
+ 10405 0
= 10406 127
imp 10407 86
all 10408
imp 10409 86
imp 100 10410
imp 10404 10411
all 10412
all 10413
spec 136 8487 487
spec 10414 8437 10415
spec 10398 8488 10416
spec 10384 490 10417
+ 8386 0
= 10419 227
imp 10420 86
all 10421
imp 10422 86
= 105 399
imp 10424 86
all 10425
imp 10426 86
= 8394 8
imp 10428 86
all 10429
imp 10430 86
= 10373 6002
imp 10432 86
all 10433
imp 10434 86
imp 10431 10435
imp 5635 10436
= 3164 522
imp 10438 86
all 10439
imp 10440 86
+ 6849 0
= 10442 7470
imp 10443 86
all 10444
imp 10445 86
imp 100 10446
imp 10441 10447
all 10448
= 470 104
imp 10450 86
all 10451
imp 10452 86
+ 364 0
= 10454 127
imp 10455 86
all 10456
imp 10457 86
imp 100 10458
imp 10453 10459
all 10460
all 10461
spec 136 20 487
spec 10462 16 10463
spec 10449 375 10464
spec 10437 119 10465
= 20 16
spec 5712 16 5713
subst 8290 16 20 487 8292
mp 10467 10468 10469
mp 10427 10466 10470
imp 8889 10431
spec 102 375 487
spec 10472 119 10473
mp 8385 10474 487
mp 10423 10471 10475
mp 10372 10418 10476
mp 8412 10477 487
mp 8446 10367 10478
mp 8436 8439 10479
intro 10480
mp 8413 8428 10481
mp 8402 8406 10482
= 5975 8370
imp 10484 86
all 10485
imp 10486 86
imp 10487 86
spec 5992 8386 5993
+ 8440 8370
s 10490
+ 10491 0
= 10492 10490
imp 10493 86
all 10494
imp 10495 86
+ 8487 8386
spec 164 10497 487
+ 8429 5974
+ 10499 0
= 10500 10490
imp 10501 86
all 10502
imp 10503 86
= 10492 10499
imp 10505 86
all 10506
imp 10507 86
+ 8455 8414
s 10509
+ 10510 0
+ 8451 5981
= 10511 10512
imp 10513 86
all 10514
imp 10515 86
+ 10512 0
= 10517 8
imp 10518 86
all 10519
imp 10520 86
= 10511 8
imp 10522 86
all 10523
imp 10524 86
imp 10521 10525
imp 10516 10526
+ 8714 5763
s 10528
+ 10529 0
= 10530 20
imp 10531 86
all 10532
imp 10533 86
= 10530 8
imp 10535 86
all 10536
imp 10537 86
imp 100 10538
imp 10534 10539
all 10540
+ 8437 6048
s 10497
spec 117 10543 487
spec 10541 10542 10544
spec 10527 10497 10545
+ 10543 1
= 10547 10542
spec 10506 1 487
+ 10491 1
= 10550 0
= 0 10499
= 10499 0
+ 586 6511
+ 585 10554
+ 606 10555
+ 51 10556
+ 9952 10557
+ 9199 10556
= 10559 7914
+ 587 6525
+ 586 10561
+ 219 10562
+ 9205 10563
= 10564 8518
+ 51 10563
+ 9959 10566
= 10567 8523
imp 10565 10568
imp 621 10569
+ 588 1073
+ 587 10571
+ 607 10572
+ 9214 10573
= 10574 8
+ 51 10573
+ 9967 10576
= 10577 669
imp 10575 10578
imp 621 10579
all 10580
+ 589 1090
+ 588 10582
+ 608 10583
+ 9224 10584
= 10585 8
+ 51 10584
+ 9976 10587
= 10588 237
imp 10586 10589
imp 674 10590
all 10591
all 10592
spec 9994 10556 9995
spec 10593 54 10594
spec 10581 7914 10595
spec 10570 0 10596
mp 621 10597 744
+ 6699 10555
= 10599 6081
+ 6711 10562
= 10601 6976
+ 51 10562
+ 9253 10603
= 10604 7883
imp 10602 10605
imp 621 10606
+ 1082 10572
= 10608 8
+ 51 10572
+ 9260 10610
= 10611 669
imp 10609 10612
imp 621 10613
all 10614
+ 1098 10583
= 10616 8
+ 51 10583
+ 9268 10618
= 10619 237
imp 10617 10620
imp 674 10621
all 10622
all 10623
spec 10033 10555 10034
spec 10624 54 10625
spec 10615 6081 10626
spec 10607 8 10627
mp 621 10628 744
+ 6698 10554
= 10630 6078
+ 6710 10561
= 10632 6094
+ 58 10561
+ 6759 10634
= 10635 7019
imp 10633 10636
imp 933 10637
+ 1081 10571
= 10639 8
+ 58 10571
+ 6767 10641
= 10642 669
imp 10640 10643
imp 933 10644
all 10645
+ 1097 10582
= 10647 8
+ 58 10582
+ 1316 10649
= 10650 237
imp 10648 10651
imp 952 10652
all 10653
all 10654
spec 10071 10554 10072
spec 10655 54 10656
spec 10646 6078 10657
spec 10638 20 10658
mp 933 10659 1001
= 7616 6093
+ 58 6525
+ 6802 10662
= 10663 6190
imp 10661 10664
imp 933 10665
+ 58 1073
+ 6810 10667
= 10668 669
imp 7624 10669
imp 933 10670
all 10671
+ 1096 1090
= 10673 8
+ 58 1090
+ 1363 10675
= 10676 237
imp 10674 10677
imp 952 10678
all 10679
all 10680
spec 10104 6511 10105
spec 10681 54 10682
spec 10672 6077 10683
spec 10666 104 10684
mp 933 10685 1001
spec 7639 119 7651
mp 621 10687 744
mp 933 10688 1001
mp 7611 10686 10689
mp 10631 10660 10690
mp 10600 10629 10691
mp 10560 10598 10692
= 6048 10557
= 10499 10122
imp 6248 10695
imp 10121 10696
= 10512 11
imp 6254 10698
imp 10126 10699
all 10700
spec 10137 6048 10138
spec 10701 9952 10702
spec 10697 10557 10703
mp 10119 10704 10301
+ 9198 9953
+ 6660 8503
= 10707 10556
+ 9204 8513
= 10709 10563
+ 9208 9960
= 10711 10566
imp 10710 10712
imp 1359 10713
+ 2081 8527
= 10715 8
+ 9217 9968
= 10717 1373
imp 10716 10718
imp 1359 10719
all 10720
+ 2092 8539
= 10722 8
+ 2205 9977
= 10724 237
imp 10723 10725
imp 1378 10726
all 10727
all 10728
spec 9242 8503 9243
spec 10729 1 10730
spec 10721 10556 10731
spec 10714 0 10732
mp 1359 10733 1413
+ 6513 8502
= 10735 10555
+ 6527 8512
= 10737 10562
+ 6533 8573
= 10739 10603
imp 10738 10740
imp 1359 10741
+ 1795 4010
= 10743 8
+ 6543 8581
= 10745 1373
imp 10744 10746
imp 1359 10747
all 10748
+ 1808 4018
= 10750 8
+ 2250 8590
= 10752 237
imp 10751 10753
imp 1378 10754
all 10755
all 10756
+ 2258 709
= 10758 237
imp 9276 10759
imp 1378 10760
all 10761
all 10762
all 10763
spec 1406 6513 1407
spec 10764 8502 10765
spec 10757 1 10766
spec 10749 10555 10767
spec 10742 8 10768
mp 1359 10769 1413
+ 6512 6696
= 10771 10554
+ 6526 6708
= 10773 10561
+ 6578 8618
= 10775 10634
imp 10774 10776
imp 933 10777
+ 1074 611
= 10779 8
+ 6586 8626
= 10781 669
imp 10780 10782
imp 933 10783
all 10784
+ 1091 631
= 10786 8
+ 2014 4205
= 10788 237
imp 10787 10789
imp 952 10790
all 10791
all 10792
spec 9901 6696 9902
spec 10793 54 10794
spec 10785 10554 10795
spec 10778 20 10796
mp 933 10797 1001
= 7829 6525
+ 6621 6801
= 10800 10662
imp 10799 10801
imp 933 10802
+ 6629 6809
= 10804 669
imp 7836 10805
imp 933 10806
all 10807
= 1706 8
+ 1362 937
= 10810 237
imp 10809 10811
imp 952 10812
all 10813
all 10814
spec 9926 6074 9927
spec 10815 54 10816
spec 10808 6511 10817
spec 10803 104 10818
mp 933 10819 1001
spec 1738 119 1758
mp 1359 10821 1413
mp 621 10822 744
mp 7824 10820 10823
mp 10772 10798 10824
mp 10736 10770 10825
mp 10708 10734 10826
= 6498 9368
imp 5228 10828
imp 9367 10829
spec 6671 9198 6672
spec 10830 9953 10831
mp 9365 10832 9393
mp 10118 10833 10340
subst 6499 10706 10557 10827 10834
subst 6248 6497 10557 10835 6958
mp 10694 10705 10836
subst 10553 10558 8499 10693 10837
refl 10542
law 10839
subst 10552 10542 8499 10838 10840
= 10543 8499
= 10491 9796
= 10550 9798
imp 3739 10844
imp 10843 10845
= 10510 8
+ 10510 1
= 10848 11
imp 3739 10849
imp 10847 10850
all 10851
= 10529 8
+ 10529 20
= 10854 11
imp 207 10855
imp 10853 10856
all 10857
all 10858
spec 214 10543 487
spec 10859 1 10860
spec 10852 8499 10861
spec 10846 9660 10862
= 10491 0
+ 54 10497
+ 54 10490
= 10866 0
= 10497 9824
= 10490 0
= 10866 9368
imp 10869 10870
imp 9367 10871
= 10509 0
+ 54 10509
= 10874 11
imp 10873 10875
imp 2526 10876
all 10877
spec 2535 10497 2536
spec 10878 9198 10879
spec 10872 9824 10880
mp 9365 10881 9393
+ 8504 9200
+ 8503 9199
= 10884 9823
+ 8513 9205
= 10886 9828
+ 8520 9209
= 10888 9831
imp 10887 10889
imp 621 10890
+ 8527 9214
= 10892 8
+ 8532 9218
= 10894 669
imp 10893 10895
imp 621 10896
all 10897
+ 8539 9224
= 10899 8
+ 8544 9227
= 10901 237
imp 10900 10902
imp 674 10903
all 10904
all 10905
spec 8562 9199 8563
spec 10906 54 10907
spec 10898 9823 10908
spec 10891 0 10909
mp 621 10910 744
+ 8502 6699
= 10912 7124
+ 8512 6711
= 10914 7132
+ 8573 9253
= 10916 7948
imp 10915 10917
imp 933 10918
= 4159 8
+ 8581 9260
= 10921 669
imp 10920 10922
imp 933 10923
all 10924
= 4161 8
+ 8590 9268
= 10927 237
imp 10926 10928
imp 952 10929
all 10930
all 10931
spec 8607 6699 8608
spec 10932 54 10933
spec 10925 7124 10934
spec 10919 8 10935
mp 933 10936 1001
= 6756 6529
+ 8618 6759
= 10939 7159
imp 10938 10940
imp 621 10941
+ 8626 6767
= 10943 669
imp 6765 10944
imp 621 10945
all 10946
= 4203 8
= 4206 237
imp 10948 10949
imp 674 10950
all 10951
all 10952
spec 8650 6698 8651
spec 10953 54 10954
spec 10947 6515 10955
spec 10942 20 10956
mp 621 10957 744
= 6803 6622
imp 9506 10959
imp 621 10960
= 6811 669
imp 6808 10962
imp 621 10963
all 10964
= 4247 237
imp 9516 10966
imp 674 10967
all 10968
all 10969
spec 8685 6514 8686
spec 10970 54 10971
spec 10965 6514 10972
spec 10961 104 10973
mp 621 10974 744
mp 6792 10975 9538
mp 6749 10958 10976
mp 10913 10937 10977
mp 10885 10911 10978
= 10490 8704
imp 8894 10980
imp 8702 10981
= 10509 11
imp 9372 10983
imp 8708 10984
all 10985
spec 8721 8386 8722
spec 10986 8504 10987
spec 10982 9200 10988
mp 8700 10989 9193
mp 9364 10990 9650
subst 10869 10883 9824 10979 10991
mp 10868 10882 10992
subst 10867 9825 8499 9936 10993
spec 217 10497 487
subst 10864 10865 8499 10994 10995
mp 10842 10863 10996
mp 9794 10997 10361
subst 10551 9661 8499 9793 10998
subst 10551 8499 10542 10841 10999
mp 10548 10549 11000
intro 11001
mp 10508 10546 11002
+ 8429 0
= 11004 8440
imp 11005 86
all 11006
imp 11007 86
+ 8451 0
= 11009 8455
imp 11010 86
all 11011
imp 11012 86
+ 8455 8
= 10517 11014
imp 11015 86
all 11016
imp 11017 86
imp 5986 11018
imp 11013 11019
+ 8472 0
= 11021 8714
imp 11022 86
all 11023
imp 11024 86
+ 10132 0
+ 8714 8
= 11026 11027
imp 11028 86
all 11029
imp 11030 86
imp 100 11031
imp 11025 11032
all 11033
+ 551 361
+ 11035 0
= 11036 104
imp 11037 86
all 11038
imp 11039 86
+ 11035 20
+ 11041 0
= 11042 127
imp 11043 86
all 11044
imp 11045 86
imp 100 11046
imp 11040 11047
all 11048
all 11049
spec 136 8437 487
spec 11050 8487 11051
spec 11034 6048 11052
spec 11020 8386 11053
= 3164 8386
imp 11055 86
all 11056
imp 11057 86
= 7386 104
imp 11059 86
all 11060
imp 11061 86
= 7391 119
imp 11063 86
all 11064
imp 11065 86
= 470 8
imp 11067 86
all 11068
imp 11069 86
+ 119 8
= 11009 11071
imp 11072 86
all 11073
imp 11074 86
imp 11070 11075
imp 11066 11076
= 5957 227
imp 11078 86
all 11079
imp 11080 86
+ 227 8
= 7407 11082
imp 11083 86
all 11084
imp 11085 86
imp 100 11086
imp 11081 11087
all 11088
spec 7430 20 7431
spec 11089 119 11090
spec 11077 375 11091
spec 7439 20 7440
mp 8369 11093 487
mp 11062 11092 11094
= 119 375
imp 2331 11070
spec 102 119 487
spec 11097 375 11098
= 0 8386
refl 375
law 11101
subst 11100 375 119 487 11102
mp 11096 11099 11103
mp 11058 11095 11104
mp 11008 11054 11105
mp 10487 11106 487
mp 10504 11003 11107
mp 10496 10498 11108
intro 11109
mp 10488 10489 11110
mp 8398 10483 11111
intro 11112
intro 11113
gen 11114
gen 11115
gen 11116
gen 11117
gen 11118
spec 8393 365 11119
spec 8384 20 11120
spec 8376 370 11121
spec 8368 119 11122
spec 8361 226 11123
mp 8358 11124 487
mp 366 11125 487
mp 5764 8356 11126
intro 11127
+ 362 0
= 11129 400
imp 11130 86
all 11131
imp 11132 86
+ 365 104
= 11134 0
= 255 5807
imp 11136 86
all 11137
imp 11138 86
imp 11135 11139
imp 5835 11140
+ 361 119
= 11142 0
= 421 20
imp 11144 86
all 11145
imp 11146 86
imp 11143 11147
imp 202 11148
all 11149
= 438 20
imp 11151 86
all 11152
imp 11153 86
imp 8894 11154
imp 202 11155
all 11156
all 11157
= 255 20
imp 11159 86
all 11160
imp 11161 86
imp 5224 11162
imp 202 11163
all 11164
all 11165
all 11166
= 28 119
imp 11168 86
all 11169
imp 11170 86
imp 11171 86
imp 113 86
imp 11173 338
spec 204 8 487
spec 11174 104 11175
+ 21 119
s 11177
+ 11178 0
= 11179 11177
imp 11180 86
all 11181
imp 11182 86
+ 11 104
spec 164 11184 487
+ 9 522
+ 11186 20
+ 11187 0
= 11188 11177
imp 11189 86
all 11190
imp 11191 86
= 11179 11187
imp 11193 86
all 11194
imp 11195 86
+ 208 227
s 11197
+ 11198 0
+ 151 551
+ 11200 104
= 11199 11201
imp 11202 86
all 11203
imp 11204 86
+ 11201 0
= 11206 8
imp 11207 86
all 11208
imp 11209 86
= 11199 8
imp 11211 86
all 11212
imp 11213 86
imp 11210 11214
imp 11205 11215
+ 230 226
s 11217
+ 11218 0
= 11219 20
imp 11220 86
all 11221
imp 11222 86
= 11219 8
imp 11224 86
all 11225
imp 11226 86
imp 100 11227
imp 11223 11228
all 11229
+ 176 490
+ 11231 8
s 11184
spec 117 11233 487
spec 11230 11232 11234
spec 11216 11184 11235
+ 11233 20
= 11237 11232
spec 11194 20 487
+ 11178 104
= 11240 0
= 0 11187
= 11187 0
+ 58 6069
+ 11244 6272
+ 6069 6067
= 11246 6061
+ 6079 6076
= 11248 6081
+ 58 6079
+ 11250 6280
= 11251 6086
imp 11249 11252
imp 621 11253
+ 6095 6092
= 11255 8
+ 58 6095
+ 11257 6289
= 11258 669
imp 11256 11259
imp 621 11260
all 11261
+ 6105 1800
= 11263 8
+ 58 6105
+ 11265 6297
= 11266 237
imp 11264 11267
imp 674 11268
all 11269
all 11270
+ 599 637
+ 11272 104
= 11273 8
+ 58 11272
+ 11275 709
= 11276 237
imp 11274 11277
imp 674 11278
all 11279
all 11280
all 11281
spec 725 6069 738
spec 11282 6067 11283
spec 11271 54 11284
spec 11262 6061 11285
spec 11254 0 11286
mp 621 11287 744
+ 6137 6136
= 11289 6139
imp 7012 11290
imp 933 11291
+ 6146 6145
= 11293 669
imp 7018 11294
imp 933 11295
all 11296
+ 6155 6154
= 11298 237
imp 7025 11299
imp 952 11300
all 11301
all 11302
+ 51 637
+ 11304 966
= 11305 237
imp 7034 11306
imp 952 11307
all 11308
all 11309
all 11310
spec 982 6060 995
spec 11311 6066 11312
spec 11303 54 11313
spec 11297 6060 11314
spec 11292 8 11315
mp 933 11316 1001
mp 7010 11317 7088
mp 11247 11288 11318
= 11231 11244
+ 584 6079
= 11186 11321
+ 11321 0
= 11187 11323
imp 207 11324
imp 11322 11325
= 11200 8
= 11201 11
imp 1772 11328
imp 11327 11329
all 11330
+ 276 6033
= 11332 8
+ 11332 20
= 11334 11
imp 207 11335
imp 11333 11336
all 11337
all 11338
spec 214 11231 487
spec 11339 8 11340
spec 11331 11244 11341
spec 11326 6272 11342
= 11186 0
+ 58 6502
+ 11345 6507
+ 58 6513
+ 11347 6520
= 11348 11250
imp 6518 11349
imp 621 11350
+ 58 6527
+ 11352 6534
= 11353 669
imp 6532 11354
imp 621 11355
all 11356
+ 58 1795
+ 11358 6544
= 11359 237
imp 6542 11360
imp 674 11361
all 11362
all 11363
+ 1973 709
= 11365 237
imp 6552 11366
imp 674 11367
all 11368
all 11369
all 11370
spec 725 6502 738
spec 11371 6506 11372
spec 11364 54 11373
spec 11357 6069 11374
spec 11351 0 11375
mp 621 11376 744
mp 6510 11377 6656
= 176 11345
+ 584 6513
= 9 11380
+ 11380 0
= 11186 11382
imp 5228 11383
imp 11381 11384
= 151 8
= 11200 11
imp 6666 11387
imp 11386 11388
all 11389
+ 276 20
= 11391 11
imp 207 11392
imp 2330 11393
all 11394
all 11395
spec 214 176 487
spec 11396 490 11397
spec 11390 11345 11398
spec 11385 6507 11399
= 2348 0
+ 6503 6271
+ 6502 6270
= 11403 6502
+ 6513 6276
= 11405 6513
+ 6519 6279
= 11407 11347
imp 11406 11408
imp 933 11409
+ 6527 6285
= 11411 8
+ 6533 6288
= 11413 669
imp 11412 11414
imp 933 11415
all 11416
= 2246 8
+ 6543 6296
= 11419 237
imp 11418 11420
imp 952 11421
all 11422
all 11423
spec 7967 6270 7968
spec 11424 54 11425
spec 11417 6502 11426
spec 11410 0 11427
mp 933 11428 1001
+ 6570 6323
= 11430 6570
imp 7797 11431
imp 1359 11432
+ 6578 6330
= 11434 1373
imp 7803 11435
imp 1359 11436
all 11437
+ 6586 6337
= 11439 237
imp 7809 11440
imp 1378 11441
all 11442
all 11443
spec 6602 6066 6603
spec 11444 1 11445
spec 11438 6501 11446
spec 11433 8 11447
mp 1359 11448 1413
mp 7795 11449 7859
mp 11404 11429 11450
= 2348 6662
imp 96 11452
imp 6661 11453
spec 2535 0 2536
spec 2534 6503 11455
spec 11454 6271 11456
mp 6659 11457 6685
mp 6399 11458 6462
subst 11401 11402 11345 11451 11459
spec 217 0 487
subst 5680 216 11345 11460 11461
mp 11379 11400 11462
mp 6658 11463 6955
subst 11344 11346 11244 11378 11464
mp 11320 11343 11465
mp 6398 11466 6493
subst 11243 11245 6062 11319 11467
refl 11232
law 11469
subst 11242 11232 6062 11468 11470
+ 219 6059
+ 584 11472
+ 58 11473
+ 11474 6689
+ 11473 6688
= 11476 6061
+ 585 8505
+ 11478 6697
= 11479 6081
+ 58 11478
+ 11481 6702
= 11482 6086
imp 11480 11483
imp 621 11484
+ 586 8514
+ 11486 6709
= 11487 8
+ 58 11486
+ 11489 6714
= 11490 669
imp 11488 11491
imp 621 11492
all 11493
= 838 8
+ 58 601
+ 11496 6723
= 11497 237
imp 11495 11498
imp 674 11499
all 11500
all 11501
+ 625 104
= 11503 8
+ 842 709
= 11505 237
imp 11504 11506
imp 674 11507
all 11508
all 11509
all 11510
spec 725 11473 738
spec 11511 6688 11512
spec 11502 54 11513
spec 11494 6061 11514
spec 11485 0 11515
mp 621 11516 744
+ 11472 6687
= 11518 6060
+ 8505 6696
= 11520 6078
+ 58 8505
+ 11522 6750
= 11523 6139
imp 11521 11524
imp 621 11525
+ 8514 6708
= 11527 8
+ 58 8514
+ 11529 6758
= 11530 669
imp 11528 11531
imp 621 11532
all 11533
= 884 8
+ 58 600
+ 11536 6766
= 11537 237
imp 11535 11538
imp 674 11539
all 11540
all 11541
+ 624 104
= 11543 8
+ 888 709
= 11545 237
imp 11544 11546
imp 674 11547
all 11548
all 11549
all 11550
spec 725 11472 738
spec 11551 6687 11552
spec 11542 54 11553
spec 11534 6060 11554
spec 11526 8 11555
mp 621 11556 744
+ 51 6077
+ 11558 6793
= 11559 6182
imp 7051 11560
imp 933 11561
+ 8658 6801
= 11563 669
imp 7057 11564
imp 933 11565
all 11566
+ 8663 6809
= 11568 237
imp 7063 11569
imp 952 11570
all 11571
all 11572
+ 936 966
= 11574 237
imp 7071 11575
imp 952 11576
all 11577
all 11578
all 11579
spec 982 6059 995
spec 11580 6065 11581
spec 11573 54 11582
spec 11567 6059 11583
spec 11562 20 11584
mp 933 11585 1001
mp 7049 11586 7087
mp 11519 11557 11587
mp 11477 11517 11588
= 11233 11474
+ 584 11478
= 11178 11591
+ 11591 0
= 11240 11593
imp 1772 11594
imp 11592 11595
= 11198 8
+ 11198 119
= 11598 11
imp 1778 11599
imp 11597 11600
all 11601
= 11218 8
+ 11218 20
= 11604 11
imp 207 11605
imp 11603 11606
all 11607
all 11608
spec 214 11233 487
spec 11609 20 11610
spec 11602 11474 11611
spec 11596 6689 11612
= 11178 0
+ 54 11184
+ 54 11177
= 11616 0
+ 584 6690
+ 58 11618
+ 6503 11619
+ 6502 11618
= 11621 11473
+ 585 6698
+ 6513 11623
= 11624 11478
+ 58 11623
+ 6519 11626
= 11627 11481
imp 11625 11628
imp 933 11629
+ 586 6710
+ 6527 11631
= 11632 8
+ 58 11631
+ 6533 11634
= 11635 669
imp 11633 11636
imp 933 11637
all 11638
+ 587 1081
+ 1795 11640
= 11641 8
+ 58 11640
+ 6543 11643
= 11644 237
imp 11642 11645
imp 952 11646
all 11647
all 11648
spec 7967 11618 7968
spec 11649 54 11650
spec 11639 11473 11651
spec 11630 0 11652
mp 933 11653 1001
+ 6501 6690
= 11655 11472
+ 58 6698
+ 6570 11657
= 11658 11522
imp 9291 11659
imp 933 11660
= 9292 8
+ 58 6710
+ 6578 11663
= 11664 669
imp 11662 11665
imp 933 11666
all 11667
+ 58 1081
+ 6586 11669
= 11670 237
imp 9298 11671
imp 952 11672
all 11673
all 11674
spec 7178 6690 7179
spec 11675 54 11676
spec 11668 11472 11677
spec 11661 8 11678
mp 933 11679 1001
+ 6613 6794
= 11681 11558
imp 6612 11682
imp 1359 11683
= 9327 1373
imp 6620 11685
imp 1359 11686
all 11687
= 9331 237
imp 6628 11689
imp 1378 11690
all 11691
all 11692
spec 7849 6504 7850
spec 11693 1 11694
spec 11688 6059 11695
spec 11684 20 11696
mp 1359 11697 1413
mp 6610 11698 6654
mp 11656 11680 11699
mp 11622 11654 11700
= 11184 11619
= 11177 0
= 11616 6662
imp 11703 11704
imp 6661 11705
= 11197 0
+ 54 11197
= 11708 11
imp 11707 11709
imp 2526 11710
all 11711
spec 2535 11184 2536
spec 11712 6503 11713
spec 11706 11619 11714
mp 6659 11715 6685
+ 6068 6692
+ 6067 6691
= 11718 11618
+ 6076 6699
= 11720 11623
+ 6083 6703
= 11722 11626
imp 11721 11723
imp 621 11724
+ 6092 6711
= 11726 8
+ 6098 6715
= 11728 669
imp 11727 11729
imp 621 11730
all 11731
+ 1800 1082
= 11733 8
+ 6108 6724
= 11735 237
imp 11734 11736
imp 674 11737
all 11738
all 11739
spec 6125 6691 6126
spec 11740 54 11741
spec 11732 11618 11742
spec 11725 0 11743
mp 621 11744 744
+ 6066 6690
= 11746 6690
+ 6136 6751
= 11748 11657
imp 9479 11749
imp 621 11750
= 9480 8
+ 6145 6759
= 11753 669
imp 11752 11754
imp 621 11755
all 11756
+ 6154 6767
= 11758 237
imp 9487 11759
imp 674 11760
all 11761
all 11762
spec 6170 6690 6171
spec 11763 54 11764
spec 11757 6690 11765
spec 11751 8 11766
mp 621 11767 744
+ 6181 6794
= 11769 6794
imp 6792 11770
imp 1359 11771
= 9507 1373
imp 6800 11773
imp 1359 11774
all 11775
= 9511 237
imp 6808 11777
imp 1378 11778
all 11779
all 11780
spec 6385 6504 6386
spec 11781 1 11782
spec 11776 6504 11783
spec 11772 20 11784
mp 1359 11785 1413
mp 6790 11786 6832
mp 11747 11768 11787
mp 11719 11745 11788
= 11 6068
= 21 6246
= 11177 6249
imp 1778 11792
imp 11791 11793
= 208 8
= 11197 11
imp 2331 11796
imp 11795 11797
all 11798
+ 230 20
= 11800 11
imp 207 11801
imp 231 11802
all 11803
all 11804
spec 214 11 487
spec 11805 104 11806
spec 11799 6068 11807
spec 11794 6692 11808
= 21 0
+ 6272 6271
+ 6280 6279
= 11812 6083
imp 8096 11813
imp 933 11814
+ 6289 6288
= 11816 669
imp 8102 11817
imp 933 11818
all 11819
+ 6297 6296
= 11821 237
imp 8109 11822
imp 952 11823
all 11824
all 11825
+ 1974 966
= 11827 237
imp 6117 11828
imp 952 11829
all 11830
all 11831
all 11832
spec 982 6067 995
spec 11833 6270 11834
spec 11826 54 11835
spec 11820 6067 11836
spec 11815 0 11837
mp 933 11838 1001
mp 8094 11839 8141
= 20 6464
+ 6464 0
= 21 11842
imp 96 11843
imp 11841 11844
spec 5323 0 5324
spec 212 6272 11846
spec 11845 6271 11847
mp 6398 11848 6493
mp 6399 11849 6462
subst 11810 11811 6068 11840 11850
mp 11790 11809 11851
mp 6836 11852 6953
subst 11703 11717 11619 11789 11853
mp 11702 11716 11854
subst 11617 11620 11474 11701 11855
spec 217 11184 487
subst 11614 11615 11474 11856 11857
mp 11590 11613 11858
mp 6837 11859 6901
subst 11241 11475 6062 11589 11860
subst 11241 6062 11232 11471 11861
mp 11238 11239 11862
intro 11863
mp 11196 11236 11864
+ 11186 0
= 11866 21
imp 11867 86
all 11868
imp 11869 86
+ 11200 0
= 11871 208
imp 11872 86
all 11873
imp 11874 86
+ 208 8
= 11206 11876
imp 11877 86
all 11878
imp 11879 86
imp 113 11880
imp 11875 11881
+ 11332 0
= 11883 230
imp 11884 86
all 11885
imp 11886 86
+ 11334 0
+ 230 8
= 11888 11889
imp 11890 86
all 11891
imp 11892 86
imp 100 11893
imp 11887 11894
all 11895
+ 254 8211
+ 11897 0
= 11898 104
imp 11899 86
all 11900
imp 11901 86
+ 11897 20
+ 11903 0
= 11904 127
imp 11905 86
all 11906
imp 11907 86
imp 100 11908
imp 11902 11909
all 11910
all 11911
spec 136 11231 487
spec 11912 11 11913
spec 11896 8 11914
spec 11882 104 11915
= 5957 8
imp 11917 86
all 11918
imp 11919 86
= 11871 127
imp 11921 86
all 11922
imp 11923 86
imp 8286 11924
imp 319 11925
+ 11391 0
= 11927 11071
imp 11928 86
all 11929
imp 11930 86
imp 100 11931
imp 392 11932
all 11933
all 5661
spec 136 176 487
spec 11935 8 11936
spec 11934 490 11937
spec 11926 0 11938
mp 202 11939 487
spec 8287 0 8288
mp 5224 11941 487
mp 11920 11940 11942
mp 11870 11916 11943
mp 11171 11944 487
mp 11192 11865 11945
mp 11183 11185 11946
intro 11947
mp 11172 11176 11948
intro 11949
intro 11950
gen 11951
gen 11952
gen 11953
gen 11954
spec 11167 20 11955
spec 11158 226 11956
spec 11150 370 11957
spec 11141 365 11958
mp 11133 11959 487
mp 366 11960 487
mp 5761 11128 11961
mp 367 5757 11962
intro 11963
= 255 400
imp 11965 86
all 11966
imp 11967 86
+ 370 104
+ 227 365
= 11969 11970
= 104 11970
imp 5765 11972
+ 5772 119
+ 226 361
= 11974 11975
imp 11976 86
all 11977
imp 11978 86
imp 11979 86
imp 11968 11980
imp 11981 86
imp 5771 11982
imp 11983 86
imp 11973 11984
imp 11985 86
= 8 11970
imp 5765 11987
= 152 400
imp 11989 86
all 11990
imp 11991 86
+ 5772 20
= 11993 11975
imp 11994 86
all 11995
imp 11996 86
imp 11997 86
imp 11992 11998
imp 11999 86
imp 5771 12000
imp 12001 86
imp 11988 12002
imp 12003 86
= 20 11975
imp 5804 12005
= 277 5807
imp 12007 86
all 12008
imp 12009 86
+ 5816 104
+ 365 370
= 12011 12012
imp 12013 86
all 12014
imp 12015 86
imp 12016 86
imp 12010 12017
imp 12018 86
imp 5811 12019
imp 12020 86
imp 12006 12021
imp 12022 86
= 0 11975
imp 5804 12024
= 5836 12012
imp 12026 86
all 12027
imp 12028 86
imp 12029 86
imp 5835 12030
imp 12031 86
imp 5811 12032
imp 12033 86
imp 12025 12034
imp 12035 86
imp 12036 207
imp 12023 12037
= 8 12012
imp 5850 12039
+ 361 400
= 5863 12041
imp 12042 86
all 12043
imp 12044 86
imp 12045 86
imp 5861 12046
imp 12047 86
imp 5857 12048
imp 12049 86
imp 12040 12050
imp 12051 86
= 0 12012
imp 5850 12053
= 5882 12041
imp 12055 86
all 12056
imp 12057 86
imp 12058 86
imp 5881 12059
imp 12060 86
imp 5857 12061
imp 12062 86
imp 12054 12063
imp 12064 86
imp 12065 96
imp 12052 12066
all 12067
= 8 12041
imp 309 12069
+ 370 5807
= 321 12071
imp 12072 86
all 12073
imp 12074 86
imp 12075 86
imp 319 12076
imp 12077 86
imp 315 12078
imp 12079 86
imp 12070 12080
imp 12081 86
= 0 12041
imp 309 12083
= 339 12071
imp 12085 86
all 12086
imp 12087 86
imp 12088 86
imp 338 12089
imp 12090 86
imp 315 12091
imp 12092 86
imp 12084 12093
imp 12094 86
imp 12095 96
imp 12082 12096
all 12097
all 12098
spec 355 11970 487
spec 12099 370 12100
spec 12068 8 12101
spec 12038 104 12102
mp 12004 12103 487
mp 11986 12104 487
intro 12105
= 386 11975
= 119 11975
imp 174 12108
imp 12107 12109
= 16 12012
imp 174 12039
imp 12111 12112
all 12113
spec 5949 227 8313
spec 12114 104 12115
spec 12110 370 12116
mp 11971 12117 487
mp 5765 12118 487
intro 12119
mp 11973 487 12120
mp 11968 487 487
+ 8322 104
= 12123 11970
spec 11977 54 487
+ 8326 119
= 12126 0
+ 104 370
+ 400 119
= 0 12129
spec 8334 104 8335
refl 11969
law 12132
subst 12130 11969 12128 12131 12133
= 12126 386
refl 12123
law 12136
subst 12135 8322 370 8341 12137
subst 12127 11969 12128 12131 12138
subst 12127 12128 11969 12134 12139
subst 12127 11969 11970 487 12140
mp 12124 12125 12141
intro 12142
mp 11979 12122 12143
intro 12144
intro 12145
mp 11983 12121 12146
intro 12147
mp 11986 12106 12148
intro 12149
+ 361 227
= 12151 370
= 417 400
= 386 361
= 12129 11975
imp 12154 12155
imp 12153 12156
= 402 370
+ 5807 227
= 12159 8364
imp 12158 12160
imp 8362 12161
all 12162
= 531 8371
imp 12153 12164
imp 8369 12165
all 12166
all 12167
spec 8384 104 11120
spec 12168 370 12169
spec 12163 227 12170
spec 12157 361 12171
mp 12152 12172 487
mp 369 12173 487
mp 11971 12150 12174
intro 12175
= 373 0
= 421 5807
imp 12178 86
all 12179
imp 12180 86
imp 12177 12181
imp 5835 12182
+ 400 227
= 12184 0
imp 12185 11154
imp 202 12186
all 12187
= 454 20
imp 12189 86
all 12190
imp 12191 86
imp 2064 12192
imp 202 12193
all 12194
all 12195
spec 11167 104 11955
spec 12196 361 12197
spec 12188 370 12198
spec 12183 365 12199
mp 11133 12200 487
mp 369 12201 487
mp 11968 12176 12202
mp 310 11964 12203
intro 12204
= 476 361
imp 12206 86
all 12207
imp 12208 86
imp 12209 366
= 5469 365
imp 12211 86
all 12212
imp 12213 86
imp 12214 309
imp 12215 86
imp 12210 12216
mp 12210 487 487
intro 12218
intro 12219
mp 12217 487 12220
intro 12221
dne 12222
mp 12209 12223 487
intro 12224
+ 371 0
= 12226 361
imp 12227 86
all 12228
imp 12229 86
= 10 370
imp 12231 86
all 12232
imp 12233 86
= 365 176
= 5469 370
imp 12236 86
all 12237
imp 12238 86
imp 12235 12239
imp 12234 12240
= 361 176
+ 370 0
= 12243 20
imp 12244 86
all 12245
imp 12246 86
imp 12242 12247
imp 202 12248
all 12249
= 20 176
imp 12251 109
imp 202 12252
all 12253
all 12254
imp 319 86
spec 7456 20 7457
+ 20 9
+ 12258 104
s 12259
+ 12260 0
= 12261 12259
imp 12262 86
all 12263
imp 12264 86
+ 8 176
+ 12266 20
spec 164 12267 487
+ 570 151
+ 12269 0
= 12270 12259
imp 12271 86
all 12272
imp 12273 86
= 12261 12269
imp 12275 86
all 12276
imp 12277 86
+ 104 151
+ 12279 119
s 12280
+ 12281 0
+ 508 276
= 12282 12283
imp 12284 86
all 12285
imp 12286 86
+ 12283 0
= 12288 8
imp 12289 86
all 12290
imp 12291 86
= 12282 8
imp 12293 86
all 12294
imp 12295 86
imp 12292 12296
imp 12287 12297
+ 119 276
+ 12299 227
s 12300
+ 12301 0
= 12302 20
imp 12303 86
all 12304
imp 12305 86
= 12302 8
imp 12307 86
all 12308
imp 12309 86
imp 100 12310
imp 12306 12311
all 12312
+ 176 20
+ 12314 9
s 12267
spec 117 12316 487
spec 12313 12315 12317
spec 12298 12267 12318
+ 12316 1
= 12320 12315
spec 12276 1 487
+ 12260 1
= 12323 0
s 54
+ 585 12325
+ 584 12326
+ 58 12327
= 0 12269
= 12269 0
+ 585 54
+ 606 12331
+ 58 12332
+ 219 54
+ 584 12334
+ 51 12335
+ 12333 12336
+ 12332 12335
= 12338 12327
+ 585 6500
+ 11472 12340
+ 586 12325
+ 585 12342
= 12341 12343
+ 58 11472
+ 51 12340
+ 12345 12346
+ 58 12343
= 12347 12348
imp 12344 12349
imp 621 12350
+ 8505 10554
= 12352 8
+ 51 10554
+ 11522 12354
= 12355 669
imp 12353 12356
imp 621 12357
all 12358
+ 8514 10561
= 12360 8
+ 51 10561
+ 11529 12362
= 12363 237
imp 12361 12364
imp 674 12365
all 12366
all 12367
+ 600 104
= 12369 8
+ 11536 709
= 12371 237
imp 12370 12372
imp 674 12373
all 12374
all 12375
all 12376
spec 725 12332 738
spec 12377 12335 12378
spec 12368 54 12379
spec 12359 12327 12380
spec 12351 0 12381
mp 621 12382 744
+ 12331 12334
= 12384 12326
+ 6059 6500
= 12386 12342
+ 51 6059
+ 58 6500
+ 12388 12389
+ 58 12342
= 12390 12391
imp 12387 12392
imp 933 12393
+ 6077 6511
= 12395 8
+ 58 6511
+ 11558 12397
= 12398 669
imp 12396 12399
imp 933 12400
all 12401
+ 6093 6525
= 12403 8
+ 8658 10662
= 12405 237
imp 12404 12406
imp 952 12407
all 12408
all 12409
+ 590 104
= 12411 8
+ 8663 966
= 12413 237
imp 12412 12414
imp 952 12415
all 12416
all 12417
all 12418
spec 982 12331 995
spec 12419 12334 12420
spec 12410 54 12421
spec 12402 12326 12422
spec 12394 8 12423
mp 933 12424 1001
+ 54 54
= 12426 12325
+ 1003 1415
+ 58 12325
= 12428 12429
imp 12427 12430
imp 621 12431
= 12426 8
= 12428 669
imp 12433 12434
imp 621 12435
all 12436
= 12428 237
imp 12433 12438
imp 674 12439
all 12440
all 12441
spec 1027 54 1028
spec 12442 54 12443
spec 12437 12325 12444
spec 12432 20 12445
mp 621 12446 744
= 12426 0
s 620
= 12449 176
refl 12449
law 12451
subst 12450 620 54 744 12452
addS 54 1
law 12454
subst 12448 12449 12325 12453 12455
mp 12427 12447 12456
mp 12385 12425 12457
mp 12339 12383 12458
= 9 12336
= 12314 12333
= 570 11473
+ 11473 0
= 12269 12463
imp 2347 12464
imp 12462 12465
= 508 8
= 12283 11
imp 7667 12468
imp 12467 12469
all 12470
+ 530 20
= 12472 11
imp 207 12473
imp 2063 12474
all 12475
all 12476
spec 214 12314 487
spec 12477 9 12478
spec 12471 12333 12479
spec 12466 12336 12480
= 570 0
+ 606 12334
+ 58 12483
+ 585 1
+ 606 12485
+ 51 12486
+ 12484 12487
+ 12483 12486
= 12489 12332
+ 58 6501
+ 51 6690
+ 12491 12492
= 12493 12345
imp 11656 12494
imp 621 12495
= 9290 8
+ 7581 6751
= 12498 669
imp 12497 12499
imp 621 12500
all 12501
+ 7588 6759
= 12503 237
imp 11662 12504
imp 674 12505
all 12506
all 12507
+ 1074 104
= 12509 8
+ 7596 709
= 12511 237
imp 12510 12512
imp 674 12513
all 12514
all 12515
all 12516
spec 725 12483 738
spec 12517 12486 12518
spec 12508 54 12519
spec 12502 12332 12520
spec 12496 0 12521
mp 621 12522 744
+ 12334 12485
= 12524 12331
+ 51 6500
+ 51 6504
+ 12526 12527
= 12528 12388
imp 6610 12529
imp 1359 12530
= 6611 8
= 11681 1373
imp 12532 12533
imp 1359 12534
all 12535
= 9327 237
imp 6620 12537
imp 1378 12538
all 12539
all 12540
+ 1073 104
= 12542 8
+ 6629 709
= 12544 237
imp 12543 12545
imp 1378 12546
all 12547
all 12548
all 12549
spec 1406 12334 1407
spec 12550 12485 12551
spec 12541 1 12552
spec 12536 12331 12553
spec 12531 8 12554
mp 1359 12555 1413
spec 1420 20 1440
mp 933 12557 1001
mp 621 12558 744
mp 12525 12556 12559
mp 12490 12523 12560
= 20 12487
= 176 12484
= 9 7529
+ 7529 0
= 570 12565
imp 1772 12566
imp 12564 12567
= 508 11
imp 1778 12569
imp 11386 12570
all 12571
spec 11396 20 11397
spec 12572 12484 12573
spec 12568 12487 12574
+ 51 12483
+ 219 1
+ 606 12577
+ 58 12578
+ 12576 12579
+ 12483 12578
= 12581 12483
+ 51 6501
+ 58 6066
+ 12583 12584
= 12585 12491
imp 7795 12586
imp 933 12587
= 7796 8
= 7798 669
imp 12589 12590
imp 933 12591
all 12592
= 7804 237
imp 7803 12594
imp 952 12595
all 12596
all 12597
+ 6586 966
= 12599 237
imp 12510 12600
imp 952 12601
all 12602
all 12603
all 12604
spec 982 12483 995
spec 12605 12578 12606
spec 12598 54 12607
spec 12593 12483 12608
spec 12588 0 12609
mp 933 12610 1001
+ 12334 12577
= 12612 12334
+ 51 6065
+ 12526 12614
= 12615 12526
imp 7822 12616
imp 1359 12617
= 7823 8
= 7825 1373
imp 12619 12620
imp 1359 12621
all 12622
= 7831 237
imp 7830 12624
imp 1378 12625
all 12626
all 12627
spec 12550 12577 12551
spec 12628 1 12629
spec 12623 12334 12630
spec 12618 8 12631
mp 1359 12632 1413
spec 1738 20 1758
mp 1359 12634 1413
mp 621 12635 744
mp 12613 12633 12636
mp 12582 12611 12637
= 0 12579
= 54 12576
+ 6502 0
= 2348 12641
imp 96 12642
imp 6675 12643
spec 2534 12576 11455
spec 12644 12579 12645
= 54 12483
spec 2544 12483 2546
= 54 12334
spec 2550 12334 2556
spec 2560 54 2566
mp 2598 12651 2609
mp 12649 12650 12652
mp 12647 12648 12653
mp 12640 12646 12654
= 0 6067
= 6067 0
+ 0 12578
= 6471 11
= 6066 0
+ 1 12577
= 6423 5
= 6065 0
= 6065 2
refl 12577
law 12665
subst 12664 219 1 2696 12666
subst 12663 1358 1 2635 12667
refl 12661
law 12669
subst 12662 12577 1 12668 12670
+ 0 6065
= 6066 12672
refl 12578
law 12674
subst 12673 606 1 2778 12675
subst 12660 12661 1358 12671 12676
subst 12660 1358 1 2635 12677
refl 12658
law 12679
subst 12659 12578 1 12678 12680
+ 0 6066
= 6067 12682
refl 12579
law 12684
subst 12683 58 0 3130 12685
subst 12657 12658 2 12681 12686
subst 12657 2 0 3108 12687
subst 12656 12579 0 12688 12685
mp 12639 12655 12689
subst 11401 12580 12484 12638 12690
subst 5680 216 12484 12691 11461
mp 12563 12575 12692
= 0 6691
= 6691 0
+ 1 12486
= 6910 5
= 6690 0
+ 1 12485
= 6914 5
= 6504 0
= 6504 2
refl 12485
law 12703
subst 12702 585 20 3245 12704
subst 12701 3235 20 3237 12705
refl 12699
law 12707
subst 12700 12485 20 12706 12708
+ 0 6504
= 6690 12710
refl 12486
law 12712
subst 12711 606 1 2778 12713
subst 12698 12699 3225 12709 12714
subst 12698 3225 20 3226 12715
refl 12696
law 12717
subst 12697 12486 20 12716 12718
+ 0 6690
= 6691 12720
refl 12487
law 12722
subst 12721 51 1 2718 12723
subst 12695 12696 3225 12719 12724
subst 12695 3225 20 3226 12725
subst 12694 12487 20 12726 12723
mp 12562 12693 12727
subst 12482 12488 12333 12561 12728
mp 12461 12481 12729
+ 584 12577
+ 51 12731
+ 12576 12732
+ 12483 12731
= 12734 12335
+ 6501 6687
= 12736 12340
+ 51 6687
+ 12583 12738
= 12739 12346
imp 12737 12740
imp 1359 12741
= 10771 8
+ 6570 6750
= 12744 1373
imp 12743 12745
imp 1359 12746
all 12747
= 10773 8
+ 6578 6758
= 12750 237
imp 12749 12751
imp 1378 12752
all 12753
all 12754
+ 6586 709
= 12756 237
imp 12510 12757
imp 1378 12758
all 12759
all 12760
all 12761
spec 1406 12483 1407
spec 12762 12731 12763
spec 12755 1 12764
spec 12748 12335 12765
spec 12742 0 12766
mp 1359 12767 1413
+ 58 6065
+ 12526 12769
= 12770 12389
imp 7822 12771
imp 933 12772
+ 6613 6793
= 12774 669
imp 12619 12775
imp 933 12776
all 12777
= 10800 237
imp 7830 12779
imp 952 12780
all 12781
all 12782
+ 6629 966
= 12784 237
imp 12543 12785
imp 952 12786
all 12787
all 12788
all 12789
spec 982 12334 995
spec 12790 12577 12791
spec 12783 54 12792
spec 12778 12334 12793
spec 12773 8 12794
mp 933 12795 1001
mp 12613 12796 12636
mp 12735 12768 12797
= 8 12732
= 2349 12641
imp 207 12800
imp 6675 12801
spec 2530 12576 2537
spec 12802 12732 12803
mp 12640 12804 12654
= 0 6688
= 6688 0
+ 1 12731
= 6865 5
= 6687 0
+ 8 12577
= 6869 28
refl 12811
law 12813
subst 12812 12577 1 12668 12814
= 6687 12672
refl 12731
law 12817
subst 12816 584 8 2707 12818
subst 12810 12811 2627 12815 12819
subst 12810 2627 8 2629 12820
refl 12808
law 12822
subst 12809 12731 8 12821 12823
+ 0 6687
= 6688 12825
refl 12732
law 12827
subst 12826 51 1 2718 12828
subst 12807 12808 2621 12824 12829
subst 12807 2621 8 2622 12830
subst 12806 12732 8 12831 12828
mp 12799 12805 12832
subst 2350 12733 12336 12798 12833
subst 2347 2348 12336 12834 2727
mp 12460 12730 12835
subst 12330 12337 12328 12459 12836
refl 12315
law 12838
subst 12329 12315 12328 12837 12839
+ 51 12578
+ 12328 12841
+ 12327 12578
= 12843 12327
+ 12343 6066
= 12845 12343
+ 51 6066
+ 12348 12847
= 12848 12348
imp 12846 12849
imp 621 12850
+ 587 12325
+ 586 12852
+ 12853 6075
= 12854 8
+ 58 12853
+ 12856 6323
= 12857 669
imp 12855 12858
imp 621 12859
all 12860
+ 588 12325
+ 587 12862
+ 12863 6091
= 12864 8
+ 58 12863
+ 12866 6330
= 12867 237
imp 12865 12868
imp 674 12869
all 12870
all 12871
+ 589 12325
+ 588 12873
+ 12874 104
= 12875 8
+ 58 12874
+ 12877 709
= 12878 237
imp 12876 12879
imp 674 12880
all 12881
all 12882
all 12883
spec 725 12327 738
spec 12884 12578 12885
spec 12872 54 12886
spec 12861 12327 12887
spec 12851 0 12888
mp 621 12889 744
+ 12326 12577
= 12891 12326
+ 12342 6065
= 12893 12342
+ 12391 12614
= 12895 12391
imp 12894 12896
imp 621 12897
+ 12852 6074
= 12899 8
+ 58 12852
+ 12901 6181
= 12902 669
imp 12900 12903
imp 621 12904
all 12905
+ 12862 6090
= 12907 8
+ 58 12862
+ 12909 6189
= 12910 237
imp 12908 12911
imp 674 12912
all 12913
all 12914
+ 12873 104
= 12916 8
+ 58 12873
+ 12918 709
= 12919 237
imp 12917 12920
imp 674 12921
all 12922
all 12923
all 12924
spec 725 12326 738
spec 12925 12577 12926
spec 12915 54 12927
spec 12906 12326 12928
spec 12898 8 12929
mp 621 12930 744
+ 12325 1
= 12932 12325
+ 12429 1004
= 12934 12429
imp 12933 12935
imp 621 12936
= 12932 8
= 12934 669
imp 12938 12939
imp 621 12940
all 12941
= 12934 237
imp 12938 12943
imp 674 12944
all 12945
all 12946
+ 12325 104
= 12948 8
+ 12429 709
= 12950 237
imp 12949 12951
imp 674 12952
all 12953
all 12954
all 12955
spec 725 12325 738
spec 12956 1 12957
spec 12947 54 12958
spec 12942 12325 12959
spec 12937 20 12960
mp 621 12961 744
spec 3 12325 487
mp 12933 12962 12963
mp 12892 12931 12964
mp 12844 12890 12965
= 1 12841
= 12316 12328
+ 584 12343
= 12260 12969
+ 12969 0
= 12323 12971
imp 3739 12972
imp 12970 12973
= 12281 8
+ 12281 1
= 12976 11
imp 3739 12977
imp 12975 12978
all 12979
= 12301 8
+ 12301 20
= 12982 11
imp 207 12983
imp 12981 12984
all 12985
all 12986
spec 214 12316 487
spec 12987 1 12988
spec 12980 12328 12989
spec 12974 12841 12990
= 12260 0
+ 54 12267
+ 54 12259
= 12994 0
+ 584 12331
+ 58 12996
+ 12576 12997
+ 12483 12996
= 12999 12327
+ 6501 6060
= 13001 12343
+ 58 6060
+ 12583 13003
= 13004 12348
imp 13002 13005
imp 933 13006
+ 6512 6078
= 13008 8
+ 6570 6139
= 13010 669
imp 13009 13011
imp 933 13012
all 13013
+ 6526 6094
= 13015 8
+ 6578 7019
= 13017 237
imp 13016 13018
imp 952 13019
all 13020
all 13021
spec 12605 12996 12606
spec 13022 54 13023
spec 13014 12327 13024
spec 13007 0 13025
mp 933 13026 1001
+ 12334 12331
= 13028 12326
+ 6500 6059
= 13030 12342
+ 58 6059
+ 12526 13032
= 13033 12391
imp 13031 13034
imp 933 13035
+ 6511 6077
= 13037 8
+ 6613 6182
= 13039 669
imp 13038 13040
imp 933 13041
all 13042
+ 6525 6093
= 13044 8
+ 6621 6190
= 13046 237
imp 13045 13047
imp 952 13048
all 13049
all 13050
spec 12790 12331 12791
spec 13051 54 13052
spec 13043 12326 13053
spec 13036 8 13054
mp 933 13055 1001
+ 1415 1003
= 13057 12429
imp 12427 13058
imp 933 13059
= 13057 669
imp 12433 13061
imp 933 13062
all 13063
= 13057 237
imp 12433 13065
imp 952 13066
all 13067
all 13068
spec 1436 54 1437
spec 13069 54 13070
spec 13064 12325 13071
spec 13060 20 13072
mp 933 13073 1001
mp 12427 13074 12456
mp 13029 13056 13075
mp 13000 13027 13076
= 12267 12997
= 12259 0
= 12994 12641
imp 13079 13080
imp 6675 13081
= 12280 0
+ 54 12280
= 13084 11
imp 13083 13085
imp 2526 13086
all 13087
spec 2535 12267 2536
spec 13088 12576 13089
spec 13082 12997 13090
mp 12640 13091 12654
+ 58 12335
+ 13093 12487
+ 12335 12486
= 13095 12996
+ 12340 6690
= 13097 6060
+ 58 12340
+ 13099 12492
= 13100 13003
imp 13098 13101
imp 621 13102
+ 10554 6698
= 13104 8
+ 58 10554
+ 13106 6751
= 13107 669
imp 13105 13108
imp 621 13109
all 13110
+ 10561 6710
= 13112 8
+ 10634 6759
= 13114 237
imp 13113 13115
imp 674 13116
all 13117
all 13118
+ 10571 104
= 13120 8
+ 10641 709
= 13122 237
imp 13121 13123
imp 674 13124
all 13125
all 13126
all 13127
spec 725 12335 738
spec 13128 12486 13129
spec 13119 54 13130
spec 13111 12996 13131
spec 13103 0 13132
mp 621 13133 744
+ 12389 12527
= 13135 13032
imp 6610 13136
imp 621 13137
+ 12397 6794
= 13139 669
imp 12532 13140
imp 621 13141
all 13142
+ 10662 6802
= 13144 237
imp 6620 13145
imp 674 13146
all 13147
all 13148
+ 10667 709
= 13150 237
imp 12543 13151
imp 674 13152
all 13153
all 13154
all 13155
spec 725 12334 738
spec 13156 12485 13157
spec 13149 54 13158
spec 13143 12331 13159
spec 13138 8 13160
mp 621 13161 744
mp 12525 13162 12559
mp 13096 13134 13163
= 12266 13093
+ 584 12340
= 12258 13166
+ 13166 0
= 12259 13168
imp 1772 13169
imp 13167 13170
= 12279 8
= 12280 11
imp 1778 13173
imp 13172 13174
all 13175
= 12299 8
+ 12299 20
= 13178 11
imp 207 13179
imp 13177 13180
all 13181
all 13182
spec 214 12266 487
spec 13183 20 13184
spec 13176 13093 13185
spec 13171 12487 13186
= 12258 0
+ 12732 12484
+ 12731 12483
= 13190 12335
+ 6687 6501
= 13192 12340
+ 12738 12491
= 13194 13099
imp 13193 13195
imp 933 13196
+ 6696 6512
= 13198 8
+ 6750 7581
= 13200 669
imp 13199 13201
imp 933 13202
all 13203
+ 6708 6526
= 13205 8
+ 6758 7588
= 13207 237
imp 13206 13208
imp 952 13209
all 13210
all 13211
+ 611 104
= 13213 8
+ 6766 966
= 13215 237
imp 13214 13216
imp 952 13217
all 13218
all 13219
all 13220
spec 982 12731 995
spec 13221 12483 13222
spec 13212 54 13223
spec 13204 12335 13224
spec 13197 0 13225
mp 933 13226 1001
+ 12577 12334
= 13228 12334
+ 6065 6500
= 13230 6500
+ 12769 12526
= 13232 12389
imp 13231 13233
imp 621 13234
+ 6074 6511
= 13236 8
+ 6793 6613
= 13238 669
imp 13237 13239
imp 621 13240
all 13241
+ 6090 6525
= 13243 8
+ 6801 6621
= 13245 237
imp 13244 13246
imp 674 13247
all 13248
all 13249
+ 610 104
= 13251 8
+ 6809 709
= 13253 237
imp 13252 13254
imp 674 13255
all 13256
all 13257
all 13258
spec 725 12577 738
spec 13259 12334 13260
spec 13250 54 13261
spec 13242 12334 13262
spec 13235 8 13263
mp 621 13264 744
+ 1004 1415
= 13266 1415
imp 933 13267
imp 1359 13268
= 13266 1373
imp 6225 13270
imp 1359 13271
all 13272
= 13266 237
imp 6225 13274
imp 1378 13275
all 13276
all 13277
spec 3075 54 3076
spec 13278 1 13279
spec 13273 54 13280
spec 13269 20 13281
mp 1359 13282 1413
mp 933 13283 1001
mp 13229 13265 13284
mp 13191 13227 13285
= 20 6688
+ 6688 0
= 12258 13288
imp 5680 13289
imp 13287 13290
= 12279 11
imp 2347 13292
imp 206 13293
all 13294
spec 5323 176 5324
spec 13295 12732 13296
spec 13291 12484 13297
mp 12799 13298 12832
mp 12563 13299 12692
subst 13188 13189 13093 13286 13300
mp 13165 13187 13301
mp 12562 13302 12727
subst 13079 13094 12997 13164 13303
mp 13078 13092 13304
subst 12995 12998 12328 13077 13305
spec 217 12267 487
subst 12992 12993 12328 13306 13307
mp 12968 12991 13308
= 1 12578
spec 5352 12578 5353
= 1 12577
spec 5357 12577 5358
spec 5362 1 5363
mp 5380 13314 5386
mp 13312 13313 13315
mp 13310 13311 13316
mp 12967 13309 13317
subst 12324 12842 12328 12966 13318
subst 12324 12328 12315 12840 13319
mp 12321 12322 13320
intro 13321
mp 12278 12319 13322
+ 570 0
= 13324 12258
imp 13325 86
all 13326
imp 13327 86
= 5577 12279
imp 13329 86
all 13330
imp 13331 86
+ 12279 8
= 12288 13333
imp 13334 86
all 13335
imp 13336 86
imp 5684 13337
imp 13332 13338
= 5582 12299
imp 13340 86
all 13341
imp 13342 86
+ 12472 0
+ 12299 8
= 13344 13345
imp 13346 86
all 13347
imp 13348 86
imp 100 13349
imp 13343 13350
all 13351
= 5599 104
imp 13353 86
all 13354
imp 13355 86
= 5604 127
imp 13357 86
all 13358
imp 13359 86
imp 100 13360
imp 13356 13361
all 13362
all 13363
spec 136 12314 487
spec 13364 12266 13365
spec 13352 9 13366
spec 13339 20 13367
= 105 9
imp 13369 86
all 13370
imp 13371 86
= 5577 127
imp 13373 86
all 13374
imp 13375 86
imp 5531 13376
imp 319 13377
spec 11934 20 11937
spec 13378 176 13379
mp 202 13380 487
spec 5712 176 5713
mp 12251 13382 487
mp 13372 13381 13383
mp 13328 13368 13384
mp 319 13385 487
mp 12274 13323 13386
mp 12265 12268 13387
intro 13388
mp 12256 12257 13389
intro 13390
intro 13391
gen 13392
gen 13393
gen 13394
spec 12255 226 13395
spec 12250 365 13396
spec 12241 361 13397
mp 12230 13398 487
mp 363 13399 487
mp 12209 12225 13400
mp 366 12205 13401
intro 13402
s 371
+ 13404 0
= 13405 400
imp 13406 86
all 13407
imp 13408 86
= 362 362
imp 5765 13410
+ 5772 371
= 13412 371
imp 13413 86
all 13414
imp 13415 86
imp 13416 86
imp 13409 13417
imp 13418 86
imp 5771 13419
imp 13420 86
imp 13411 13421
imp 13422 86
imp 5765 363
= 454 400
imp 13425 86
all 13426
imp 13427 86
+ 5772 365
= 13429 371
imp 13430 86
all 13431
imp 13432 86
imp 13433 86
imp 13428 13434
imp 13435 86
imp 5771 13436
imp 13437 86
imp 13424 13438
imp 13439 86
= 365 371
imp 5804 13441
= 11129 5807
imp 13443 86
all 13444
imp 13445 86
+ 5816 361
s 400
= 13447 13448
imp 13449 86
all 13450
imp 13451 86
imp 13452 86
imp 13446 13453
imp 13454 86
imp 5811 13455
imp 13456 86
imp 13442 13457
imp 13458 86
imp 5804 372
= 5836 13448
imp 13461 86
all 13462
imp 13463 86
imp 13464 86
imp 5835 13465
imp 13466 86
imp 5811 13467
imp 13468 86
imp 13460 13469
imp 13470 86
imp 13471 1051
imp 13459 13472
= 8 13448
imp 5850 13474
s 5807
= 5863 13476
imp 13477 86
all 13478
imp 13479 86
imp 13480 86
imp 5861 13481
imp 13482 86
imp 5857 13483
imp 13484 86
imp 13475 13485
imp 13486 86
= 0 13448
imp 5850 13488
= 5882 13476
imp 13490 86
all 13491
imp 13492 86
imp 13493 86
imp 5881 13494
imp 13495 86
imp 5857 13496
imp 13497 86
imp 13489 13498
imp 13499 86
imp 13500 96
imp 13487 13501
all 13502
= 8 13476
imp 309 13504
s 5853
= 321 13506
imp 13507 86
all 13508
imp 13509 86
imp 13510 86
imp 319 13511
imp 13512 86
imp 315 13513
imp 13514 86
imp 13505 13515
imp 13516 86
= 0 13476
imp 309 13518
= 339 13506
imp 13520 86
all 13521
imp 13522 86
imp 13523 86
imp 338 13524
imp 13525 86
imp 315 13526
imp 13527 86
imp 13519 13528
imp 13529 86
imp 13530 96
imp 13517 13531
all 13532
all 13533
spec 355 362 487
spec 13534 370 13535
spec 13503 226 13536
spec 13473 362 13537
mp 13440 13538 487
mp 13423 13539 487
intro 13540
refl 362
law 13542
intro 13543
mp 13411 487 13544
mp 13409 487 487
* 370 1
+ 13547 362
= 13548 362
spec 13414 1 487
* 400 1
+ 13551 371
= 13552 0
+ 54 361
= 371 0
+ 361 54
+ 0 370
= 12243 13557
spec 18 361 487
spec 13558 54 13559
+ 370 54
= 0 13561
= 13561 0
+ 361 1
s 13564
+ 370 1
s 13566
= 13567 176
add0 361
law 13569
refl 13565
law 13571
subst 13568 13564 361 13570 13572
addS 361 1
law 13574
subst 13563 13565 362 13573 13575
refl 13556
law 13577
subst 13562 13556 362 13576 13578
subst 13555 13556 13554 13560 13579
subst 372 362 13554 13580 13543
+ 1 13554
spec 6 13554 487
+ 1 362
+ 1 371
= 13585 5
refl 13584
law 13587
subst 13586 362 13554 13580 13588
+ 0 371
= 13552 13590
mul0 370
law 13592
refl 13548
law 13594
subst 13591 13547 1 13593 13595
subst 13553 13584 13582 13589 13596
subst 13553 13582 13554 13583 13597
subst 13553 13554 362 13581 13598
mp 13549 13550 13599
intro 13600
mp 13416 13546 13601
intro 13602
intro 13603
mp 13420 13545 13604
intro 13605
mp 13423 13541 13606
intro 13607
= 12226 5807
imp 13609 86
all 13610
imp 13611 86
s 9
+ 13613 0
= 13614 5807
imp 13615 86
all 13616
imp 13617 86
imp 13612 13618
imp 12234 13619
= 13614 5853
imp 13621 86
all 13622
imp 13623 86
imp 5861 13624
imp 202 13625
all 13626
= 13614 104
imp 13628 86
all 13629
imp 13630 86
imp 319 13631
imp 202 13632
all 13633
all 13634
imp 13372 86
imp 5531 86
= 10 119
imp 13638 86
all 13639
imp 13640 86
imp 13637 13641
spec 204 20 487
spec 13642 176 13643
+ 490 9
s 13645
+ 13646 0
= 13647 13645
imp 13648 86
all 13649
imp 13650 86
+ 399 176
spec 164 13652 487
+ 9 151
+ 13654 104
+ 13655 0
= 13656 13645
imp 13657 86
all 13658
imp 13659 86
= 13647 13655
imp 13661 86
all 13662
imp 13663 86
+ 522 151
s 13665
+ 13666 0
+ 151 276
+ 13668 119
= 13667 13669
imp 13670 86
all 13671
imp 13672 86
+ 13669 0
= 13674 8
imp 13675 86
all 13676
imp 13677 86
= 13667 8
imp 13679 86
all 13680
imp 13681 86
imp 13678 13682
imp 13673 13683
+ 551 276
s 13685
+ 13686 0
= 13687 20
imp 13688 86
all 13689
imp 13690 86
= 13687 8
imp 13692 86
all 13693
imp 13694 86
imp 100 13695
imp 13691 13696
all 13697
+ 176 9
+ 13699 20
s 13652
spec 117 13701 487
spec 13698 13700 13702
spec 13684 13652 13703
+ 13701 1
= 13705 13700
spec 13662 1 487
+ 13646 1
= 13708 0
= 0 13655
= 13655 0
+ 219 12325
+ 584 13712
+ 58 13713
+ 13714 12487
+ 13713 12486
= 13716 12327
+ 607 12325
+ 585 13718
+ 13719 6690
= 13720 12343
+ 58 13719
+ 13722 12492
= 13723 12348
imp 13721 13724
imp 621 13725
+ 608 12325
+ 586 13727
+ 13728 6698
= 13729 8
+ 58 13728
+ 13731 6751
= 13732 669
imp 13730 13733
imp 621 13734
all 13735
+ 599 12325
+ 587 13737
+ 13738 6710
= 13739 8
+ 58 13738
+ 13741 6759
= 13742 237
imp 13740 13743
imp 674 13744
all 13745
all 13746
+ 609 12325
+ 588 13748
+ 13749 104
= 13750 8
+ 58 13749
+ 13752 709
= 13753 237
imp 13751 13754
imp 674 13755
all 13756
all 13757
all 13758
spec 725 13713 738
spec 13759 12486 13760
spec 13747 54 13761
spec 13736 12327 13762
spec 13726 0 13763
mp 621 13764 744
+ 13712 12485
= 13766 12326
+ 13718 6504
= 13768 12342
+ 58 13718
+ 13770 12527
= 13771 12391
imp 13769 13772
imp 621 13773
+ 13727 6514
= 13775 8
+ 58 13727
+ 13777 6794
= 13778 669
imp 13776 13779
imp 621 13780
all 13781
+ 13737 6528
= 13783 8
+ 58 13737
+ 13785 6802
= 13786 237
imp 13784 13787
imp 674 13788
all 13789
all 13790
+ 13748 104
= 13792 8
+ 58 13748
+ 13794 709
= 13795 237
imp 13793 13796
imp 674 13797
all 13798
all 13799
all 13800
spec 725 13712 738
spec 13801 12485 13802
spec 13791 54 13803
spec 13782 12326 13804
spec 13774 8 13805
mp 621 13806 744
+ 51 12325
+ 13808 1416
= 13809 12429
imp 12933 13810
imp 933 13811
= 13809 669
imp 12938 13813
imp 933 13814
all 13815
= 13809 237
imp 12938 13817
imp 952 13818
all 13819
all 13820
+ 13808 966
= 13822 237
imp 12949 13823
imp 952 13824
all 13825
all 13826
all 13827
spec 982 12325 995
spec 13828 1 13829
spec 13821 54 13830
spec 13816 12325 13831
spec 13812 20 13832
mp 933 13833 1001
mp 12933 13834 12963
mp 13767 13807 13835
mp 13717 13765 13836
= 13699 13714
+ 584 13719
= 13654 13839
+ 13839 0
= 13655 13841
imp 1772 13842
imp 13840 13843
= 13668 8
= 13669 11
imp 1778 13846
imp 13845 13847
all 13848
+ 276 254
= 13850 8
+ 13850 20
= 13852 11
imp 207 13853
imp 13851 13854
all 13855
all 13856
spec 214 13699 487
spec 13857 20 13858
spec 13849 13714 13859
spec 13844 12487 13860
= 13654 0
+ 12484 12336
+ 12483 12335
= 13864 13713
+ 6501 12340
= 13866 13719
+ 12491 12346
= 13868 13722
imp 13867 13869
imp 621 13870
+ 6512 10554
= 13872 8
+ 7581 12354
= 13874 669
imp 13873 13875
imp 621 13876
all 13877
+ 6526 10561
= 13879 8
+ 7588 12362
= 13881 237
imp 13880 13882
imp 674 13883
all 13884
all 13885
spec 12517 12335 12518
spec 13886 54 13887
spec 13878 13713 13888
spec 13871 0 13889
mp 621 13890 744
+ 12334 12334
= 13892 13712
+ 6500 6500
= 13894 13718
+ 12526 12389
= 13896 13770
imp 13895 13897
imp 933 13898
+ 6511 6511
= 13900 8
+ 6613 12397
= 13902 669
imp 13901 13903
imp 933 13904
all 13905
+ 6525 6525
= 13907 8
+ 6621 10662
= 13909 237
imp 13908 13910
imp 952 13911
all 13912
all 13913
spec 12790 12334 12791
spec 13914 54 13915
spec 13906 13712 13916
spec 13899 8 13917
mp 933 13918 1001
+ 1415 1415
= 13920 13808
imp 12427 13921
imp 1359 13922
= 13920 1373
imp 12433 13924
imp 1359 13925
all 13926
= 13920 237
imp 12433 13928
imp 1378 13929
all 13930
all 13931
spec 1754 54 1755
spec 13932 1 13933
spec 13927 12325 13934
spec 13923 20 13935
mp 1359 13936 1413
mp 12427 13937 12456
mp 13893 13919 13938
mp 13865 13891 13939
= 13654 12565
imp 2347 13941
imp 12564 13942
= 13668 11
imp 7667 13944
imp 11386 13945
all 13946
spec 11396 9 11397
spec 13947 12484 13948
spec 13943 12336 13949
mp 12563 13950 12692
mp 12460 13951 12835
subst 13862 13863 13714 13940 13952
mp 13838 13861 13953
mp 12562 13954 12727
subst 13711 13715 12328 13837 13955
refl 13700
law 13957
subst 13710 13700 12328 13956 13958
= 13701 12328
= 13646 12969
= 13708 12971
imp 3739 13962
imp 13961 13963
= 13666 8
+ 13666 1
= 13966 11
imp 3739 13967
imp 13965 13968
all 13969
= 13686 8
+ 13686 20
= 13972 11
imp 207 13973
imp 13971 13974
all 13975
all 13976
spec 214 13701 487
spec 13977 1 13978
spec 13970 12328 13979
spec 13964 12841 13980
= 13646 0
+ 54 13652
+ 54 13645
= 13984 0
= 13652 12997
= 13645 0
= 13984 12641
imp 13987 13988
imp 6675 13989
= 13665 0
+ 54 13665
= 13992 11
imp 13991 13993
imp 2526 13994
all 13995
spec 2535 13652 2536
spec 13996 12576 13997
spec 13990 12997 13998
mp 12640 13999 12654
+ 584 12485
+ 51 14001
+ 14002 12484
+ 14001 12483
= 14004 12996
+ 51 6505
+ 14006 12491
= 14007 13003
imp 7578 14008
imp 933 14009
= 7579 8
= 7582 669
imp 14011 14012
imp 933 14013
all 14014
= 7589 237
imp 7587 14016
imp 952 14017
all 14018
all 14019
+ 3765 104
= 14021 8
+ 6587 966
= 14023 237
imp 14022 14024
imp 952 14025
all 14026
all 14027
all 14028
spec 982 14001 995
spec 14029 12483 14030
spec 14020 54 14031
spec 14015 12996 14032
spec 14010 0 14033
mp 933 14034 1001
+ 12485 12334
= 14036 12331
+ 58 6504
+ 14038 12526
= 14039 13032
imp 7609 14040
imp 621 14041
= 7610 8
= 7612 669
imp 14043 14044
imp 621 14045
all 14046
= 7618 237
imp 7617 14048
imp 674 14049
all 14050
all 14051
+ 1080 104
= 14053 8
+ 6630 709
= 14055 237
imp 14054 14056
imp 674 14057
all 14058
all 14059
all 14060
spec 725 12485 738
spec 14061 12334 14062
spec 14052 54 14063
spec 14047 12331 14064
spec 14042 8 14065
mp 621 14066 744
spec 7639 20 7651
mp 621 14068 744
mp 933 14069 1001
mp 14037 14067 14070
mp 14005 14035 14071
= 399 14002
= 490 6506
+ 6506 0
= 13645 14075
imp 5680 14076
imp 14074 14077
= 13665 11
imp 2347 14079
imp 6259 14080
all 14081
all 7758
spec 214 399 487
spec 14083 176 14084
spec 14082 14002 14085
spec 14078 12484 14086
+ 12732 12487
+ 12731 12486
= 14089 14001
+ 12738 12492
= 14091 14006
imp 6747 14092
imp 1359 14093
= 6748 8
= 6752 1373
imp 14095 14096
imp 1359 14097
all 14098
= 6760 237
imp 6757 14100
imp 1378 14101
all 14102
all 14103
+ 6766 709
= 14105 237
imp 13214 14106
imp 1378 14107
all 14108
all 14109
all 14110
spec 1406 12731 1407
spec 14111 12486 14112
spec 14104 1 14113
spec 14099 14001 14114
spec 14094 0 14115
mp 1359 14116 1413
+ 12577 12485
= 14118 12485
+ 12769 12527
= 14120 14038
imp 6790 14121
imp 621 14122
= 6791 8
= 6795 669
imp 14124 14125
imp 621 14126
all 14127
= 6803 237
imp 6800 14129
imp 674 14130
all 14131
all 14132
spec 13259 12485 13260
spec 14133 54 14134
spec 14128 12485 14135
spec 14123 8 14136
mp 621 14137 744
spec 4283 20 4303
mp 933 14139 1001
mp 1359 14140 1413
mp 14119 14138 14141
mp 14090 14117 14142
= 490 13288
imp 1772 14144
imp 13287 14145
spec 5317 12732 5325
spec 14146 12487 14147
mp 12799 14148 12832
mp 12562 14149 12727
subst 5224 14088 14002 14143 14150
mp 14073 14087 14151
mp 12563 14152 12692
subst 13987 14003 12997 14072 14153
mp 13986 14000 14154
subst 13985 12998 12328 13077 14155
spec 217 13652 487
subst 13982 13983 12328 14156 14157
mp 13960 13981 14158
mp 12967 14159 13317
subst 13709 12842 12328 12966 14160
subst 13709 12328 13700 13959 14161
mp 13706 13707 14162
intro 14163
mp 13664 13704 14164
+ 13654 0
= 14166 490
imp 14167 86
all 14168
imp 14169 86
+ 13668 0
= 14171 522
imp 14172 86
all 14173
imp 14174 86
= 13674 7470
imp 14176 86
all 14177
imp 14178 86
imp 5531 14179
imp 14175 14180
+ 13850 0
= 14182 551
imp 14183 86
all 14184
imp 14185 86
+ 13852 0
= 14187 7396
imp 14188 86
all 14189
imp 14190 86
imp 100 14191
imp 14186 14192
all 14193
+ 254 256
+ 14195 0
= 14196 104
imp 14197 86
all 14198
imp 14199 86
+ 14195 20
+ 14201 0
= 14202 127
imp 14203 86
all 14204
imp 14205 86
imp 100 14206
imp 14200 14207
all 14208
all 14209
spec 136 13699 487
spec 14210 399 14211
spec 14194 20 14212
spec 14181 176 14213
= 14171 127
imp 14215 86
all 14216
imp 14217 86
imp 5684 14218
imp 319 14219
spec 11934 9 11937
spec 14220 20 14221
mp 202 14222 487
mp 319 14223 487
mp 14170 14214 14224
mp 13372 14225 487
mp 13660 14165 14226
mp 13651 13653 14227
intro 14228
mp 13636 13644 14229
intro 14230
intro 14231
gen 14232
gen 14233
gen 14234
spec 13635 370 14235
spec 13627 365 14236
spec 13620 361 14237
mp 12230 14238 487
mp 11133 14239 487
mp 13409 13608 14240
mp 363 13403 14241
intro 14242
intro 14243
intro 14244
intro 14245
intro 14246
intro 14247
intro 14248
intro 14249
intro 14250
gen 14251
gen 14252
gen 14253
gen 14254
gen 14255
gen 14256
gen 14257
gen 14258
gen 14259
gen 14260
intro 14261
imp 187 86
spec 204 0 487
spec 203 8 14264
mp 14263 14265 487
mp 169 487 14266
intro 14267
dne 14268
intro 14269
gen 14270
gen 14271
mp 360 14262 14272
intro 14273
imp 309 86
imp 392 323
imp 14276 86
= 152 119
imp 14278 86
all 14279
imp 14280 86
* 119 0
+ 14282 20
= 14283 227
imp 14284 86
all 14285
imp 14286 86
imp 14287 86
imp 14281 14288
imp 14289 86
= 104 20
imp 281 14285
imp 14292 86
imp 14291 86
imp 96 14294
+ 292 104
= 14296 227
imp 14297 86
imp 408 14298
imp 14299 86
* 227 20
+ 14301 119
= 14302 226
imp 14303 86
imp 425 14304
imp 14305 86
= 10 226
imp 14307 86
all 14308
imp 14309 86
* 227 8
+ 14311 0
= 14312 226
imp 14313 86
imp 14310 14314
imp 14315 86
imp 1778 86
imp 40 14317
imp 14318 86
imp 14316 14319
imp 14306 14320
* 226 104
+ 14322 227
= 14323 365
imp 14324 86
imp 442 14325
imp 14326 86
* 226 8
+ 14328 0
= 14329 365
imp 14330 86
imp 485 14331
imp 14332 86
imp 2331 86
imp 206 14334
imp 14335 86
imp 14333 14336
imp 14327 14337
all 14338
= 277 361
imp 14340 86
all 14341
imp 14342 86
* 365 119
+ 14344 20
= 14345 361
imp 14346 86
imp 14343 14347
imp 14348 86
= 10 361
imp 14350 86
all 14351
imp 14352 86
* 365 8
+ 14354 0
= 14355 361
imp 14356 86
imp 14353 14357
imp 14358 86
imp 5318 298
imp 14360 86
imp 14359 14361
imp 14349 14362
all 14363
all 14364
= 277 370
imp 14366 86
all 14367
imp 14368 86
* 361 104
+ 14370 20
= 14371 370
imp 14372 86
imp 14369 14373
imp 14374 86
* 361 8
+ 14376 0
= 14377 370
imp 14378 86
imp 12234 14379
imp 14380 86
imp 14381 300
imp 14375 14382
all 14383
all 14384
all 14385
= 283 400
imp 14387 86
imp 281 14388
imp 14389 86
= 293 400
imp 14391 86
imp 291 14392
imp 14393 86
imp 14394 300
imp 14390 14395
all 14396
all 14397
all 14398
all 14399
spec 307 227 487
spec 14400 119 14401
spec 14386 8 14402
spec 14365 104 14403
spec 14339 0 14404
spec 14321 20 14405
mp 14300 14406 487
mp 14293 14407 487
mp 14291 487 487
intro 14409
intro 14410
mp 14295 14408 14411
intro 14412
dne 14413
intro 14414
mp 281 487 487
mp 14284 14416 487
intro 14417
mp 14293 14415 14418
mp 14291 487 14419
intro 14420
gen 14421
mp 14286 487 14422
intro 14423
dne 14424
intro 14425
mp 14287 487 487
intro 14427
intro 14428
mp 14289 487 14429
intro 14430
dne 14431
mp 14287 14426 14432
intro 14433
mp 14281 487 487
intro 14435
intro 14436
mp 14289 487 14437
intro 14438
dne 14439
mp 14281 14434 14440
intro 14441
= 216 119
imp 14443 86
all 14444
imp 14445 86
= 104 1
= 8 119
imp 14447 14448
imp 14446 14290
imp 14450 86
imp 14449 14451
mp 14450 487 487
intro 14453
intro 14454
mp 14452 487 14455
intro 14456
dne 14457
= 1 104
imp 14459 86
= 5 119
imp 14461 86
all 14462
imp 14463 86
imp 3739 86
imp 14465 251
imp 94 14466
spec 193 1 487
spec 14467 104 14468
spec 94 104 487
mp 14464 14469 14470
subst 174 1 104 487 5386
mp 14447 487 14472
intro 14473
mp 14460 14471 14474
mp 14446 14458 14475
mp 14290 14442 14476
intro 14477
mp 392 487 487
mp 322 14479 487
intro 14480
mp 14277 14478 14481
mp 40 487 14482
intro 14483
gen 14484
mp 324 487 14485
intro 14486
dne 14487
intro 14488
mp 325 487 487
intro 14490
intro 14491
mp 327 487 14492
intro 14493
dne 14494
mp 325 14489 14495
intro 14496
mp 319 487 487
intro 14498
intro 14499
mp 327 487 14500
intro 14501
dne 14502
mp 319 14497 14503
intro 14504
mp 329 487 487
intro 14506
intro 14507
mp 331 487 14508
intro 14509
dne 14510
= 1 20
imp 14512 86
= 5 104
imp 14514 86
all 14515
imp 14516 86
spec 14467 20 14468
spec 94 20 487
mp 14517 14518 14519
subst 174 1 20 487 5386
mp 309 487 14521
intro 14522
mp 14513 14520 14523
mp 315 14511 14524
mp 328 14505 14525
mp 96 487 14526
intro 14527
mp 334 487 487
intro 14529
intro 14530
mp 349 487 14531
intro 14532
dne 14533
mp 309 14534 487
subst 5688 0 104 14535 5690
mp 311 487 487
intro 14537
intro 14538
mp 331 487 14539
intro 14540
dne 14541
mp 309 14542 487
subst 207 104 0 14536 14543
mp 96 487 14544
intro 14545
mp 14275 14528 14546
intro 14547
dne 14548
intro 14549
intro 14550
gen 14551
gen 14552
gen 14553
gen 14554
mp 356 14274 14555
intro 14556
= 227 176
imp 14558 86
all 14559
= 216 227
imp 14561 86
all 14562
imp 14563 86
spec 252 119 487
= 216 276
imp 14566 86
all 14567
imp 14568 86
= 216 254
imp 14570 86
all 14571
imp 14572 86
= 255 8
imp 14574 86
all 14575
imp 14576 86
imp 14577 251
imp 14573 14578
= 216 20
imp 14580 86
all 14581
imp 14582 86
imp 100 251
imp 14583 14584
all 14585
spec 117 54 487
spec 14586 151 14587
spec 14579 119 14588
= 216 9
imp 14590 86
all 14591
imp 14592 86
imp 94 14593
spec 158 1 487
spec 14594 20 14595
mp 14517 14596 14519
mp 14569 14589 14597
intro 14416
intro 14599
mp 286 487 14600
intro 14601
dne 14602
mp 281 14598 14603
mp 14564 14565 14604
imp 206 86
imp 404 14606
imp 14607 86
= 255 9
imp 14609 86
all 14610
imp 14611 86
* 176 119
+ 14613 104
= 14614 226
imp 14615 86
imp 14612 14616
imp 14617 86
* 176 20
+ 14619 8
= 14620 226
imp 14621 86
imp 156 14622
imp 14623 86
= 105 227
imp 14625 86
all 14626
imp 14627 86
= 3164 104
imp 14629 86
all 14630
imp 14631 86
= 11 226
imp 14633 86
all 14634
imp 14635 86
imp 14636 2331
imp 11070 14637
spec 197 119 487
spec 14638 20 14639
= 277 151
imp 14641 86
all 14642
imp 14643 86
* 9 104
+ 14645 20
= 14646 365
+ 61 119
= 14648 365
= 11 119
imp 14650 86
all 14651
imp 14652 86
imp 14649 14653
imp 14647 14654
imp 14644 14655
= 255 276
imp 14657 86
all 14658
imp 14659 86
* 151 8
+ 14661 104
= 14662 361
* 151 0
+ 14664 227
= 14665 361
imp 14666 187
imp 14663 14667
imp 14660 14668
all 14669
= 421 254
imp 14671 86
all 14672
imp 14673 86
* 276 8
+ 14675 119
= 14676 370
* 276 0
+ 14678 20
= 14679 370
imp 14680 187
imp 14677 14681
imp 14674 14682
all 14683
all 14684
= 262 400
= 265 400
imp 14687 187
imp 14686 14688
imp 260 14689
all 14690
all 14691
all 14692
= 262 5807
= 265 5807
imp 14695 187
imp 14694 14696
imp 260 14697
all 14698
all 14699
all 14700
all 14701
spec 274 226 487
spec 14702 0 14703
spec 14693 8 14704
spec 14685 104 14705
spec 14670 20 14706
spec 14656 119 14707
mp 156 14708 487
mp 14621 14709 487
mp 14615 14710 487
mp 14632 14640 14711
= 421 151
imp 14713 86
all 14714
imp 14715 86
* 9 227
+ 14717 119
= 14718 365
+ 61 20
= 14720 365
imp 14721 14636
imp 14719 14722
imp 14716 14723
= 438 276
imp 14725 86
all 14726
imp 14727 86
+ 14661 227
= 14729 361
+ 14664 104
= 14731 361
imp 14732 187
imp 14730 14733
imp 14728 14734
all 14735
= 454 254
imp 14737 86
all 14738
imp 14739 86
+ 14675 226
= 14741 370
imp 14742 14681
imp 14740 14743
all 14744
all 14745
spec 14693 104 14704
spec 14746 8 14747
spec 14736 119 14748
spec 14724 20 14749
mp 14612 14750 487
mp 14615 14751 487
mp 14621 14752 487
mp 14628 14712 14753
mp 404 487 14754
+ 14613 8
= 14614 14756
= 386 45
imp 14758 404
= 402 16
imp 14760 6848
all 14761
spec 49 104 487
spec 14762 8 14763
spec 14759 14613 14764
= 14718 0
= 14646 14720
= 0 227
refl 119
law 14769
subst 14768 119 20 14754 14770
refl 14620
law 14772
subst 14767 20 119 14771 14773
= 0 14646
subst 14775 14620 226 487 14773
subst 1051 14620 14756 14774 14776
subst 14766 226 14756 14777 487
mp 14757 14765 14778
mp 206 14755 14779
intro 14780
intro 14781
mp 14621 487 487
intro 14783
intro 14784
mp 14623 487 14785
intro 14786
dne 14787
mp 14621 14782 14788
intro 14789
mp 156 487 487
intro 14791
intro 14792
mp 14623 487 14793
intro 14794
dne 14795
mp 156 14790 14796
intro 14797
* 0 104
+ 14799 20
= 14800 365
imp 14801 86
imp 5684 14802
imp 14803 86
subst 14804 227 176 487 487
mp 14624 14798 14805
intro 14806
mp 14615 487 487
intro 14808
intro 14809
mp 14617 487 14810
intro 14811
dne 14812
mp 14615 14807 14813
intro 14814
mp 14612 487 487
intro 14816
intro 14817
mp 14617 487 14818
intro 14819
dne 14820
mp 14612 14815 14821
intro 14822
= 421 8
imp 14824 86
all 14825
imp 14826 86
* 0 227
+ 14828 119
= 14829 365
imp 14830 86
imp 14827 14831
imp 14832 86
subst 14833 227 176 487 487
mp 14618 14823 14834
mp 14608 487 14835
intro 14836
gen 14837
mp 14560 14605 14838
intro 14839
dne 14840
intro 14841
intro 14842
gen 14843
gen 14844
gen 14845
gen 14846
gen 14847
gen 14848
mp 308 14557 14849
intro 14850
* 256 20
+ 14852 119
s 14853
+ 14854 0
= 14855 14853
imp 14856 86
all 14857
imp 14858 86
spec 164 262 487
* 256 8
+ 14861 104
+ 14862 0
= 14863 14853
imp 14864 86
all 14865
imp 14866 86
= 14855 14862
imp 14868 86
all 14869
imp 14870 86
* 437 104
+ 14872 227
s 14873
+ 14874 0
* 437 20
+ 14876 119
= 14875 14877
imp 14878 86
all 14879
imp 14880 86
+ 14877 0
= 14882 8
imp 14883 86
all 14884
imp 14885 86
= 14875 8
imp 14887 86
all 14888
imp 14889 86
imp 14886 14890
imp 14881 14891
* 453 119
+ 14893 226
s 14894
+ 14895 0
= 14896 20
imp 14897 86
all 14898
imp 14899 86
= 14896 8
imp 14901 86
all 14902
imp 14903 86
imp 100 14904
imp 14900 14905
all 14906
s 262
spec 117 14908 487
spec 14907 265 14909
spec 14892 262 14910
+ 14852 256
+ 14912 0
= 14913 14862
imp 14914 86
all 14915
imp 14916 86
= 14855 14912
imp 14918 86
all 14919
imp 14920 86
+ 14872 437
= 14875 14922
imp 14923 86
all 14924
imp 14925 86
+ 14922 0
= 14927 8
imp 14928 86
all 14929
imp 14930 86
imp 14931 14890
imp 14926 14932
+ 261 254
spec 14907 14934 14909
spec 14933 265 14935
+ 14852 254
+ 14937 0
= 14938 14912
imp 14939 86
all 14940
imp 14941 86
= 14855 14937
imp 14943 86
all 14944
imp 14945 86
+ 14872 256
= 14875 14947
imp 14948 86
all 14949
imp 14950 86
+ 14947 0
= 14952 8
imp 14953 86
all 14954
imp 14955 86
imp 14956 14890
imp 14951 14957
+ 261 276
spec 14907 14959 14909
spec 14958 14934 14960
= 14908 14959
= 14854 0
imp 14963 14890
spec 102 14908 487
spec 14964 14959 14965
= 0 14937
addS 261 104
law 14968
refl 14959
law 14970
subst 14967 14959 14908 14969 14971
mp 14962 14966 14972
mp 14946 14961 14973
+ 14852 0
= 14975 14852
imp 14976 86
all 14977
imp 14978 86
+ 14872 0
= 14980 14872
imp 14981 86
all 14982
imp 14983 86
+ 14872 8
= 14952 14985
imp 14986 86
all 14987
imp 14988 86
imp 14827 14989
imp 14984 14990
+ 14893 0
= 14992 14893
imp 14993 86
all 14994
imp 14995 86
+ 14893 20
+ 14997 0
+ 14893 8
= 14998 14999
imp 15000 86
all 15001
imp 15002 86
imp 100 15003
imp 14996 15004
all 15005
* 362 227
+ 15007 0
= 15008 104
imp 15009 86
all 15010
imp 15011 86
+ 15007 20
+ 15013 0
= 15014 127
imp 15015 86
all 15016
imp 15017 86
imp 100 15018
imp 15012 15019
all 15020
all 15021
spec 136 261 487
spec 15022 261 15023
spec 15006 276 15024
spec 14991 254 15025
spec 89 261 487
mp 14979 15026 15027
mp 260 15028 487
mp 14942 14974 15029
mp 14921 14936 15030
+ 14861 0
= 15032 14862
imp 15033 86
all 15034
imp 15035 86
= 14913 14861
imp 15037 86
all 15038
imp 15039 86
= 14927 14876
imp 15041 86
all 15042
imp 15043 86
+ 14876 0
= 15045 8
imp 15046 86
all 15047
imp 15048 86
imp 15049 14931
imp 15044 15050
+ 14893 453
+ 15052 0
= 15053 20
imp 15054 86
all 15055
imp 15056 86
= 15053 8
imp 15058 86
all 15059
imp 15060 86
imp 100 15061
imp 15057 15062
all 15063
spec 117 14934 487
spec 15064 264 15065
spec 15051 265 15066
* 256 151
+ 15068 0
= 15069 14861
imp 15070 86
all 15071
imp 15072 86
= 14913 15068
imp 15074 86
all 15075
imp 15076 86
* 437 276
= 14927 15078
imp 15079 86
all 15080
imp 15081 86
+ 15078 0
= 15083 8
imp 15084 86
all 15085
imp 15086 86
imp 15087 14931
imp 15082 15088
* 254 9
spec 15064 15090 15065
spec 15089 264 15091
= 14934 15090
= 14912 0
imp 15094 14931
spec 102 14934 487
spec 15095 15090 15096
= 0 15068
mulS 254 8
law 15099
refl 15090
law 15101
subst 15098 15090 14934 15100 15102
mp 15093 15097 15103
mp 15077 15092 15104
= 421 256
imp 15106 86
all 15107
imp 15108 86
= 438 437
imp 15110 86
all 15111
imp 15112 86
* 437 8
= 15083 15114
imp 15115 86
all 15116
imp 15117 86
imp 5684 15118
imp 15113 15119
= 454 453
imp 15121 86
all 15122
imp 15123 86
* 453 20
+ 15125 0
* 453 8
= 15126 15127
imp 15128 86
all 15129
imp 15130 86
imp 100 15131
imp 15124 15132
all 15133
= 11129 104
imp 15135 86
all 15136
imp 15137 86
* 362 20
+ 15139 0
= 15140 140
imp 15141 86
all 15142
imp 15143 86
imp 100 15144
imp 15138 15145
all 15146
all 15147
spec 149 254 487
spec 15148 254 15149
spec 15134 9 15150
spec 15120 0 15151
spec 89 254 487
mp 15109 15152 15153
mp 169 15154 487
mp 15073 15105 15155
mp 15040 15067 15156
= 265 265
spec 15034 20 487
refl 265
law 15160
mp 15158 15159 15161
intro 15162
mp 15036 15157 15163
mp 14917 15031 15164
mp 14871 14911 15165
= 265 262
= 14862 0
imp 15168 14886
spec 102 265 487
spec 15169 262 15170
= 0 14853
refl 262
law 15173
subst 15172 262 227 487 15174
subst 15168 227 262 15175 487
mp 15167 15171 15176
mp 14867 15166 15177
mp 14859 14860 15178
intro 15179
mp 169 15180 14266
intro 15181
dne 15182
intro 15183
intro 15184
intro 15185
gen 15186
gen 15187
gen 15188
gen 15189
gen 15190
gen 15191
mp 275 14851 15192
intro 15193
spec 181 0 487
imp 251 14465
spec 172 1 487
spec 15196 0 15197
mp 251 15198 487
subst 5688 0 1 487 5690
mp 3739 15199 15200
intro 15201
mp 175 15195 15202
intro 15203
gen 15204
mp 253 15194 15205
intro 15206
+ 14354 227
+ 14328 119
+ 15208 15209
= 15210 0
* 228 0
+ 15212 230
+ 365 226
* 15214 8
+ 227 119
+ 15215 15216
= 15217 0
+ 73 230
+ 140 15216
+ 140 0
= 15220 15221
refl 15219
law 15223
subst 15222 230 8 487 15224
+ 67 15216
= 15217 15226
refl 15213
law 15228
subst 15227 228 20 487 15229
subst 15218 15219 237 15225 15230
* 0 226
+ 15232 522
+ 14828 15233
= 0 15217
+ 14828 15232
+ 15236 522
* 8 226
* 8 365
+ 15238 15239
+ 15240 0
+ 15239 0
+ 15238 15242
= 15241 15243
* 20 365
+ 15245 8
+ 15246 0
+ 15245 11
= 15247 15248
all 15249
spec 26 14828 487
spec 15250 15232 15251
spec 15244 522 15252
+ 15236 230
+ 15240 15216
= 15255 15241
= 3164 402
spec 18 119 487
spec 15257 104 15258
refl 15254
law 15260
subst 15256 230 522 15259 15261
+ 0 15216
= 15217 15263
= 15215 0
* 6033 0
* 8211 8
= 15267 0
+ 234 232
+ 14328 14354
= 15270 0
+ 14828 232
+ 15238 14354
+ 15238 0
= 15273 15274
* 365 0
* 0 365
= 15276 15277
spec 69 226 487
spec 15278 0 15279
refl 15272
law 15281
subst 15275 232 15232 15280 15282
+ 0 14354
= 15270 15284
= 232 15232
spec 69 227 487
spec 15286 0 15287
refl 15269
law 15289
subst 15285 234 14828 15288 15290
subst 15271 15272 15236 15283 15291
* 8211 0
+ 232 15276
= 15293 15294
+ 365 8
* 15296 0
+ 15276 62
= 15297 15298
all 15299
spec 83 227 487
spec 15300 226 15301
spec 15295 0 15302
subst 15268 15269 15236 15292 15303
= 15215 67
+ 0 365
= 476 15306
spec 18 226 487
spec 15307 227 15308
refl 15212
law 15310
subst 15305 228 6033 15309 15311
subst 15265 15266 15236 15304 15312
subst 15264 15212 15236 15313 15229
subst 15218 15254 15237 15262 15314
subst 15218 15237 15234 15253 15315
subst 15235 15213 15234 15316 15229
+ 15232 119
+ 14828 104
+ 15318 15319
+ 15239 227
+ 15238 119
+ 15321 15322
= 15323 0
+ 14828 522
+ 15232 15325
+ 15239 15274
= 15327 15243
* 20 361
+ 15329 11
+ 15329 0
+ 8 15331
= 15330 15332
all 15333
spec 37 15232 487
spec 15334 14828 15335
spec 15328 522 15336
+ 119 15319
+ 15232 15338
+ 227 15322
+ 15239 15340
= 15341 15242
= 15340 0
+ 14828 230
+ 15238 15216
= 15345 15274
refl 15344
law 15347
subst 15346 230 522 15259 15348
+ 227 15274
+ 15238 3164
= 15350 15351
+ 226 11
+ 8 470
= 15353 15354
all 15355
spec 37 119 487
spec 15356 14828 15357
spec 15352 104 15358
subst 15343 15344 15325 15349 15359
refl 15339
law 15361
subst 15342 15338 15325 15360 15362
+ 15321 0
+ 15239 3164
= 15364 15365
+ 15329 8
+ 15367 0
= 15368 15330
all 15369
spec 26 15232 487
spec 15370 119 15371
spec 15366 15319 15372
subst 15324 15339 15326 15363 15373
subst 15324 15326 15234 15337 15374
+ 15318 235
+ 15321 15209
= 15377 15364
= 15209 386
refl 235
law 15380
subst 15379 234 14828 15288 15381
refl 15376
law 15383
subst 15378 235 15319 15382 15384
+ 0 15209
= 15210 15386
= 15208 402
refl 233
law 15389
subst 15388 232 15232 15280 15390
refl 236
law 15392
subst 15387 233 15318 15391 15393
subst 15211 15376 15320 15385 15394
subst 15211 15320 15234 15375 15395
subst 15211 15234 15213 15317 15396
subst 15211 15213 237 15231 15397
intro 15398
intro 15399
gen 15400
gen 15401
gen 15402
gen 15403
gen 15404
gen 15405
gen 15406
mp 247 15207 15407
intro 15408
+ 607 8
= 0 15410
= 15410 0
spec 6 0 487
= 15410 16
refl 220
law 15415
subst 15414 219 1 2696 15416
subst 15412 5 0 15413 15417
subst 15411 220 0 15418 15416
subst 207 0 220 15419 487
intro 15420
gen 15421
gen 15422
gen 15423
mp 225 15409 15424
intro 15425
+ 0 54
spec 18 0 487
spec 17 54 15428
+ 8 54
= 0 15430
= 15430 0
s 2
s 2627
= 15434 176
refl 15433
law 15436
subst 15435 2 0 3108 15437
addS 0 1
law 15439
subst 15432 15433 176 15438 15440
refl 15427
law 15442
subst 15431 15427 176 15441 15443
subst 5680 15427 216 15429 15444
gen 15445
mp 218 15426 15446
intro 15447
= 230 0
= 490 28
subst 15450 20 0 487 5700
= 230 375
refl 208
law 15453
subst 15452 104 8 487 15454
subst 15449 399 11 15451 15455
intro 15456
intro 15457
gen 15458
gen 15459
gen 15460
gen 15461
mp 215 15448 15462
intro 15463
imp 5688 86
spec 193 0 487
spec 192 8 15466
imp 11173 5969
spec 189 8 487
spec 15468 0 15469
mp 183 15470 487
mp 187 15467 15471
imp 207 113
spec 102 8 487
spec 15473 0 15474
subst 5688 0 8 487 5690
mp 96 15475 15476
mp 100 487 15477
intro 15478
mp 15465 15472 15479
intro 15480
gen 15481
gen 15482
mp 205 15464 15483
intro 15484
= 152 20
imp 15486 86
all 15487
imp 15488 86
spec 164 8 487
imp 100 5684
imp 5639 15491
imp 100 14577
imp 11162 15493
all 15494
spec 117 9 487
spec 15495 0 15496
spec 15492 8 15497
imp 298 5684
imp 113 15499
spec 193 8 487
spec 15500 0 15501
mp 100 15502 487
mp 170 15503 487
mp 169 15498 15504
mp 187 15505 487
mp 15489 15490 15506
intro 15507
dne 15508
intro 15509
intro 15510
gen 15511
gen 15512
mp 198 15485 15513
intro 15514
mp 175 15195 487
spec 5651 0 487
+ 254 8
= 15518 0
= 0 125
refl 127
law 15521
subst 15520 127 20 487 15522
refl 20
law 15524
subst 333 20 127 15523 15525
= 15518 120
refl 8
law 15528
subst 367 8 176 487 15529
+ 54 375
+ 104 176
+ 119 9
= 0 15533
= 15533 0
+ 104 216
+ 119 2348
= 15537 0
+ 54 105
+ 54 11071
= 15540 216
= 120 386
spec 18 104 487
spec 15542 0 15543
refl 15539
law 15545
subst 15541 105 375 15544 15546
+ 119 216
+ 54 120
= 15548 15549
+ 227 11
+ 8 3164
= 15551 15552
all 15553
spec 37 104 487
spec 15554 54 15555
spec 15550 0 15556
subst 15538 15539 15531 15547 15557
= 15533 120
refl 15532
law 15560
subst 15559 176 216 15445 15561
subst 15535 15536 15531 15558 15562
subst 15534 15532 15531 15563 15561
+ 1019 0
+ 54 119
+ 15566 8
= 15567 0
+ 15566 0
= 15569 15549
+ 2348 0
+ 54 11
= 15571 15572
all 15573
spec 26 54 487
spec 15574 104 15575
spec 15570 0 15576
subst 15568 15539 15531 15547 15577
= 15518 16
= 254 0
+ 104 54
spec 15542 54 15543
+ 119 54
= 0 15583
= 15583 0
s 2747
s 3159
= 15587 176
refl 15586
law 15589
subst 15588 2747 104 2749 15590
addS 104 1
law 15592
subst 15585 15586 276 15591 15593
refl 15581
law 15595
subst 15584 15581 276 15594 15596
subst 15580 15581 1019 15582 15597
refl 277
law 15599
subst 15579 276 1019 15598 15600
subst 15519 15565 15531 15578 15601
subst 15519 15531 15532 15564 15602
subst 15527 176 8 15530 15603
subst 15519 127 20 15526 15604
mp 5636 15517 15605
intro 15606
mp 5653 487 15607
intro 15608
gen 15609
mp 179 15516 15610
intro 15611
dne 15612
mp 5639 487 15613
intro 15614
= 104 105
= 0 2747
refl 3235
law 15618
subst 15617 3235 20 3237 15619
subst 15616 1 0 15200 15620
subst 1772 28 8 487 15621
mp 40 487 15622
intro 15623
dne 15624
mp 5639 487 15625
intro 15626
mp 175 15615 15627
intro 15628
dne 15629
mp 5639 487 15630
intro 15631
gen 15632
mp 99 487 15633
intro 15634
dne 15635
intro 15636
intro 15637
gen 15638
gen 15639
mp 194 15515 15640
intro 15641
= 11 151
imp 15643 86
all 15644
imp 15645 86
imp 357 15646
all 15647
imp 189 15648
all 15649
imp 94 86
imp 15651 8235
all 15652
ind 189
spec 94 0 487
mp 94 487 15655
intro 15656
dne 15657
intro 15658
gen 15659
mp 15653 15654 15660
= 28 276
imp 15662 86
all 15663
imp 15664 86
= 11 254
imp 15666 86
all 15667
imp 15668 86
spec 158 0 487
spec 157 20 15670
imp 13637 14653
spec 15672 0 487
imp 5531 14612
spec 158 20 487
spec 15674 0 15675
mp 113 15676 487
subst 14577 176 8 15530 15677
mp 5639 487 15678
intro 15679
mp 11173 15673 15680
mp 5969 15671 15681
subst 15669 176 8 15530 15682
mp 15665 487 15683
intro 15684
gen 15685
mp 179 15516 15686
intro 15687
dne 15688
mp 15646 487 15689
intro 15690
= 11 276
imp 15692 86
all 15693
imp 15694 86
spec 94 9 487
subst 15695 1 0 15200 15696
mp 15646 487 15697
intro 15698
mp 175 15691 15699
intro 15700
dne 15701
intro 15702
gen 15703
intro 15704
gen 15705
mp 15650 15661 15706
mp 190 15642 15707
intro 15708
= 176 1
imp 15710 86
= 9 176
imp 15712 86
all 15713
imp 15714 86
imp 15711 15715
imp 181 15716
all 15717
imp 5380 86
= 1 176
imp 15720 86
all 15721
imp 15722 86
imp 15719 15723
ind 181
mp 5380 487 5386
intro 15726
dne 15727
intro 15728
mp 15724 15725 15729
= 176 176
spec 15713 0 487
refl 176
law 15733
mp 15731 15732 15734
intro 15735
intro 15736
intro 15737
gen 15738
mp 15718 15730 15739
mp 182 15709 15740
intro 15741
mp 169 15498 487
spec 101 8 8296
subst 367 8 0 487 15529
mp 5688 15744 15745
mp 187 15743 15746
mp 15489 15490 15747
intro 15748
intro 15749
gen 15750
gen 15751
mp 173 15742 15752
intro 15753
nz 0
law 15755
= 12266 2627
+ 0 9
= 15758 2
= 9 1
imp 15759 15760
+ 0 151
= 15762 16
imp 15763 11386
all 15764
spec 49 176 487
spec 15765 1 15766
spec 15761 8 15767
+ 151 8
= 15769 0
= 0 3235
refl 2627
law 15772
subst 15771 2627 8 2629 15773
subst 15770 8 2627 15774 487
+ 54 16
= 0 15769
+ 2349 8
= 15778 0
+ 54 21
= 15780 216
= 28 45
spec 18 8 487
spec 15782 0 15783
refl 15572
law 15785
subst 15781 11 16 15784 15786
+ 2349 0
+ 54 28
= 15788 15789
spec 15574 8 15575
spec 15790 0 15791
subst 15779 15572 15776 15787 15792
= 15769 16
spec 15782 54 15783
+ 20 54
= 0 15796
= 15796 0
s 3235
= 15799 176
refl 15434
law 15801
subst 15800 2627 8 2629 15802
addS 8 1
law 15804
subst 15798 15434 9 15803 15805
refl 15430
law 15807
subst 15797 15430 9 15806 15808
subst 2347 15430 2348 15795 15809
refl 10
law 15811
subst 15794 9 2348 15810 15812
subst 15770 15571 15776 15793 15813
subst 15777 10 15776 15814 15812
+ 8 216
+ 20 2348
= 15817 0
+ 20 216
= 15819 15789
+ 104 11
+ 8 105
= 15821 15822
all 15823
spec 37 8 487
spec 15824 54 15825
spec 15820 0 15826
subst 15818 15572 15776 15787 15827
= 12258 28
refl 12266
law 15830
subst 15829 176 216 15445 15831
subst 13188 15816 15776 15828 15832
subst 13188 15776 10 15815 15833
subst 13188 10 2627 15775 15834
mp 15757 15768 15835
mp 15710 15756 15836
mp 86 487 15837
intro 15838
gen 15839
mp 162 487 15840
intro 15841
dne 15842
intro 15843
gen 15844
mp 165 15754 15845
intro 15846
spec 14642 0 487
+ 276 8
= 15849 176
= 0 127
refl 28
law 15852
subst 15851 28 8 487 15853
subst 367 8 28 15854 15529
= 15849 0
+ 54 45
s 28
s 127
= 0 15859
= 15859 0
+ 45 54
+ 8 104
+ 15863 54
= 15864 0
+ 0 2349
= 15816 15572
spec 37 0 487
spec 36 54 15868
spec 15867 20 15869
+ 0 15796
+ 8 15581
= 15872 11
= 105 375
spec 18 20 487
spec 15874 54 15875
refl 15871
law 15877
subst 15873 15796 2349 15876 15878
+ 15863 0
= 15880 15822
spec 26 0 487
spec 25 20 15882
spec 15881 54 15883
subst 15865 15871 15866 15879 15884
subst 15865 15866 15857 15870 15885
s 45
= 0 15864
+ 45 1
s 15889
+ 15863 1
s 15891
= 15892 176
add0 45
law 15894
refl 15890
law 15896
subst 15893 15889 45 15895 15897
addS 45 1
law 15899
subst 15865 15890 15887 15898 15900
refl 15862
law 15902
subst 15888 15862 15887 15901 15903
= 15859 176
spec 15874 0 15875
refl 15858
law 15907
subst 15905 28 45 15906 15908
subst 15861 15887 15862 15904 15909
subst 15861 15862 15857 15886 15910
subst 15860 15858 15857 15911 15908
+ 1019 8
= 15913 0
+ 54 127
= 15915 216
refl 15789
law 15917
subst 15916 28 45 15906 15918
= 15565 15539
spec 15574 20 15575
spec 15920 0 15921
subst 15914 15789 15857 15919 15922
= 15849 16
= 0 15581
= 15581 0
= 15586 176
refl 15799
law 15928
subst 15927 3235 20 3237 15929
addS 20 1
law 15931
subst 15926 15799 151 15930 15932
refl 15796
law 15934
subst 15925 15796 151 15933 15935
subst 7667 15796 2349 15876 15936
refl 152
law 15938
subst 15924 151 2349 15937 15939
subst 15856 15788 15857 15923 15940
subst 15856 15857 15858 15912 15941
subst 15850 28 8 15855 15942
mp 153 15848 15943
intro 15944
mp 14644 487 15945
intro 15946
gen 15947
mp 99 487 15948
intro 15949
dne 15950
intro 15951
gen 15952
gen 15953
mp 159 15847 15954
intro 15955
* 227 104
+ 15957 0
= 15958 138
imp 15959 86
all 15960
imp 15961 86
* 226 119
+ 15963 0
= 15964 15957
imp 15965 86
all 15966
imp 15967 86
* 8 104
+ 15969 14282
+ 15957 15970
= 15971 138
spec 15966 15970 487
* 20 119
+ 15974 67
+ 15963 15975
= 15976 14799
= 0 364
refl 11082
law 15979
subst 15978 11082 119 487 15980
subst 14768 119 11082 15981 14770
* 364 8
+ 15974 15983
+ 15963 15984
* 364 0
= 15985 15986
= 0 11071
refl 105
law 15989
subst 15988 105 20 487 15990
subst 333 20 105 15991 15525
= 15985 0
* 104 227
+ 15969 15994
+ 14828 15995
+ 67 15996
* 11082 105
* 364 11071
= 0 15999
= 15999 0
* 384 375
* 531 8386
= 16003 0
+ 67 15969
+ 14828 15994
+ 16005 16006
* 8 20
+ 16008 15974
* 119 226
+ 15238 16010
+ 16009 16011
= 16012 0
+ 15969 16006
+ 67 16014
+ 15974 16011
+ 16008 16016
+ 16008 0
= 16017 16018
+ 15974 15274
+ 15974 0
+ 15238 16021
= 16020 16022
+ 15994 11
+ 15994 0
+ 8 16025
= 16024 16026
all 16027
spec 37 15969 487
spec 16028 14828 16029
spec 16023 15994 16030
refl 16015
law 16032
subst 16019 16014 15996 16031 16033
+ 16009 0
+ 16008 16021
= 16035 16036
* 20 104
+ 16038 8
+ 16039 0
+ 16038 11
= 16040 16041
all 16042
spec 26 67 487
spec 16043 15969 16044
spec 16037 16006 16045
subst 16013 16015 15997 16034 16046
* 8 375
* 227 375
+ 16048 16049
* 20 8386
* 226 8386
+ 16051 16052
= 16053 0
+ 16005 16049
+ 16009 16052
= 16056 16035
= 16052 0
+ 234 15957
+ 14328 15963
= 16060 0
+ 14828 15957
+ 15238 15963
= 16063 15274
spec 15286 104 15287
refl 16062
law 16066
subst 16064 15957 15994 16065 16067
+ 0 15963
= 16060 16069
refl 16059
law 16071
subst 16070 234 14828 15288 16072
subst 16061 16062 16006 16068 16073
* 226 11
+ 14328 232
= 16075 16076
* 365 11
+ 14354 15276
= 16078 16079
all 16080
spec 77 227 487
spec 16081 0 16082
spec 16077 104 16083
subst 16058 16059 16006 16074 16084
refl 16055
law 16086
subst 16057 16049 16006 16085 16087
+ 0 16052
= 16053 16089
= 16051 0
+ 62 15969
+ 72 15974
+ 0 15974
= 16093 16094
* 0 20
= 73 16096
spec 69 8 487
spec 16097 0 16098
refl 16092
law 16100
subst 16095 62 67 16099 16101
* 104 11
+ 140 320
= 16103 16104
all 16105
spec 77 8 487
spec 16106 0 16107
spec 75 104 16108
subst 16091 16092 16005 16102 16109
refl 16050
law 16111
subst 16090 16048 16005 16110 16112
subst 16054 16055 16007 16088 16113
* 531 0
+ 73 232
= 16115 16116
* 127 0
+ 320 62
= 16118 16119
all 16120
spec 83 8 487
spec 16121 227 16122
spec 16117 375 16123
subst 16004 16050 16007 16114 16124
subst 16004 16007 15997 16047 16125
* 384 105
* 531 11071
= 16128 16115
refl 16127
law 16130
subst 16129 105 375 15544 16131
* 0 11071
= 15999 16133
= 470 417
spec 18 227 487
spec 16135 8 16136
refl 15998
law 16138
subst 16134 11082 384 16137 16139
subst 16001 16127 16002 16132 16140
subst 16001 16002 15997 16126 16141
subst 16000 15998 15997 16142 16139
+ 14828 15969
+ 67 16144
+ 15994 16145
+ 15238 15974
+ 16008 16147
+ 16010 16148
= 16149 0
+ 15994 16144
+ 67 16151
+ 16010 16147
+ 16008 16153
= 16154 16018
= 16153 0
+ 15994 15969
+ 14828 16157
+ 16010 15974
+ 15238 16159
= 16160 15274
+ 16010 0
+ 0 16010
= 16162 16163
spec 18 15994 487
spec 16164 15969 16165
refl 16158
law 16167
subst 16161 16157 15995 16166 16168
+ 16010 15274
+ 15238 16162
= 16170 16171
* 227 365
+ 16173 11
+ 16173 0
+ 8 16175
= 16174 16176
all 16177
spec 37 15994 487
spec 16178 14828 16179
spec 16172 15969 16180
subst 16156 16158 15996 16169 16181
refl 16152
law 16183
subst 16155 16151 15996 16182 16184
+ 16010 16018
+ 16008 16162
= 16186 16187
spec 16178 67 16179
spec 16188 16144 16189
subst 16150 16152 15997 16185 16190
* 11082 0
+ 15969 16192
+ 15994 16193
+ 16010 15984
= 16195 16162
= 15984 0
+ 67 14828
+ 15969 16198
+ 16008 15238
+ 15974 16200
= 16201 0
+ 15969 14828
+ 67 16203
+ 15974 15238
+ 16008 16205
= 16206 16018
= 16021 16094
spec 18 15969 487
spec 16208 14828 16209
refl 16204
law 16211
subst 16207 16203 16144 16210 16212
+ 15974 16018
= 16214 16036
spec 16028 67 16029
spec 16215 14828 16216
subst 16202 16204 16145 16213 16217
= 15984 16021
= 15983 0
* 384 0
* 531 8
= 16222 0
+ 62 234
+ 72 14328
= 16225 0
+ 67 234
+ 16008 14328
= 16228 16018
refl 16227
law 16230
subst 16229 234 14828 15288 16231
+ 0 14328
= 16225 16233
refl 16224
law 16235
subst 16234 62 67 16099 16236
subst 16226 16227 16198 16232 16237
spec 16117 0 16123
subst 16223 16224 16198 16238 16239
= 15983 67
refl 16192
law 16242
subst 16241 11082 384 16137 16243
subst 16220 16221 16198 16240 16244
refl 16193
law 16246
subst 16219 16192 16198 16245 16247
subst 16197 16199 16145 16218 16248
refl 16194
law 16250
subst 16196 16193 16145 16249 16251
+ 0 15984
= 15985 16253
+ 15957 16193
refl 16255
law 16256
subst 16254 15957 15994 16065 16257
subst 15993 16194 16146 16252 16258
subst 15993 16146 15997 16191 16259
subst 15993 15997 15998 16143 16260
subst 15987 105 20 15992 16261
subst 15977 11082 119 15982 16262
mp 15972 15973 16263
intro 16264
mp 15968 487 16265
intro 16266
gen 16267
mp 108 487 16268
intro 16269
dne 16270
mp 15962 487 16271
intro 16272
gen 16273
mp 123 487 16274
intro 16275
dne 16276
intro 16277
intro 16278
gen 16279
gen 16280
gen 16281
gen 16282
mp 150 15956 16283
intro 16284
+ 227 104
+ 16286 0
= 16287 125
imp 16288 86
all 16289
imp 16290 86
+ 8357 0
= 16292 16286
imp 16293 86
all 16294
imp 16295 86
+ 16286 11
= 16297 125
spec 16294 11 487
+ 8357 21
= 16300 375
= 16300 10454
= 16300 0
+ 104 227
+ 8 16304
+ 0 16305
+ 11082 105
+ 364 11071
= 0 16308
= 16308 0
+ 384 375
+ 531 8386
= 16312 0
+ 0 16304
+ 8 16314
spec 15824 0 15825
spec 35 16304 16316
+ 227 375
+ 8 16318
+ 226 8386
+ 20 16320
= 16321 28
= 16320 0
+ 0 16286
+ 8 8357
= 16325 11
spec 16135 104 16136
refl 16324
law 16328
subst 16326 16286 16304 16327 16329
+ 365 11
+ 8 476
= 16331 16332
all 16333
spec 37 227 487
spec 16334 0 16335
spec 15355 104 16336
subst 16323 16324 16314 16330 16337
refl 16319
law 16339
subst 16322 16318 16314 16338 16340
+ 20 470
= 5587 16342
+ 127 0
= 16344 15821
all 16345
spec 26 8 487
spec 16346 227 16347
spec 16343 375 16348
subst 16313 16319 16315 16341 16349
subst 16313 16315 16306 16317 16350
+ 384 105
+ 531 11071
= 16353 5587
refl 16352
law 16355
subst 16354 105 375 15544 16356
+ 0 11071
= 16308 16358
refl 16307
law 16360
subst 16359 11082 384 16137 16361
subst 16310 16352 16311 16357 16362
subst 16310 16311 16306 16351 16363
subst 16309 16307 16306 16364 16361
+ 16304 16
+ 119 226
+ 16367 399
= 16368 0
+ 0 384
+ 104 16370
+ 8 531
+ 119 16372
= 16373 0
+ 104 384
+ 0 16375
+ 119 531
+ 8 16377
= 16378 11
+ 119 28
+ 20 120
= 16380 16381
spec 15554 8 15555
spec 16382 227 16383
refl 16376
law 16385
subst 16379 16375 16305 16384 16386
+ 119 11
+ 8 120
= 16388 16389
spec 15554 0 15555
spec 16390 384 16391
subst 16374 16376 16306 16387 16392
+ 227 16
+ 104 16394
+ 226 399
+ 119 16396
= 16397 120
= 16396 0
+ 0 11082
+ 8 364
= 16401 11
refl 16400
law 16403
subst 16402 11082 384 16137 16404
spec 15355 8 16336
subst 16399 16400 16370 16405 16406
refl 16395
law 16408
subst 16398 16394 16370 16407 16409
+ 16367 0
+ 119 470
= 16411 16412
+ 11082 0
= 16414 15551
all 16415
spec 26 104 487
spec 16416 227 16417
spec 16413 16 16418
subst 16369 16395 16371 16410 16419
subst 16369 16371 16306 16393 16420
+ 16304 11
+ 16367 21
= 16423 16411
refl 16422
law 16425
subst 16424 11 16 15784 16426
+ 0 21
= 16300 16428
refl 16297
law 16430
subst 16429 16286 16304 16327 16431
subst 16303 16422 16366 16427 16432
subst 16303 16366 16306 16421 16433
subst 16303 16306 16307 16365 16434
subst 16302 105 20 15992 16435
subst 16301 11082 119 15982 16436
mp 16298 16299 16437
intro 16438
mp 16296 487 16439
intro 16440
gen 16441
mp 108 487 16442
intro 16443
dne 16444
mp 16291 487 16445
intro 16446
gen 16447
mp 123 487 16448
intro 16449
dne 16450
intro 16451
intro 16452
gen 16453
gen 16454
gen 16455
gen 16456
mp 137 16285 16457
intro 16458
= 120 20
imp 16460 86
all 16461
imp 16462 86
= 16388 20
spec 14630 11 487
+ 227 21
= 16466 0
= 16466 16
= 0 119
= 0 6849
refl 11071
law 16471
subst 16470 11071 104 487 16472
refl 104
law 16474
subst 16469 104 11071 16473 16475
+ 0 8386
+ 11071 0
+ 6849 8
= 0 16479
= 16479 0
+ 8370 8
= 16482 0
+ 8 386
spec 35 119 16316
+ 20 11082
= 16486 28
spec 15257 0 15258
refl 16389
law 16489
subst 16487 120 386 16488 16490
+ 20 3164
= 8394 16492
spec 16346 119 16347
spec 16493 0 16494
subst 16483 16389 16484 16491 16495
subst 16483 16484 16477 16485 16496
= 16479 16
spec 15257 8 15258
refl 16478
law 16500
subst 16498 11071 8386 16499 16501
subst 16481 10419 16477 16497 16502
subst 16480 16478 16477 16503 16501
+ 119 16
+ 227 399
= 16506 0
+ 8 6849
= 16508 11
refl 16358
law 16510
subst 16509 11071 8386 16499 16511
spec 15356 0 15357
spec 15553 8 16513
subst 16507 16358 16477 16512 16514
= 16466 3164
refl 16388
law 16517
subst 16516 11 16 15784 16518
subst 16467 16505 16477 16515 16519
subst 16467 16477 16478 16504 16520
subst 16468 11071 104 16476 16521
subst 16467 105 20 15992 16522
mp 16464 16465 16523
intro 16524
mp 14632 487 16525
intro 16526
gen 16527
mp 108 487 16528
intro 16529
dne 16530
mp 16463 487 16531
intro 16532
gen 16533
mp 108 487 16534
intro 16535
dne 16536
intro 16537
intro 16538
gen 16539
gen 16540
gen 16541
mp 118 16459 16542
intro 16543
= 2627 0
spec 98 1 487
= 3235 0
subst 16547 8 0 487 2629
mp 16545 16546 16548
intro 16549
intro 16550
gen 16551
gen 16552
mp 103 16544 16553
intro 16554
spec 92 0 487
mp 6 16556 15413
intro 16557
gen 16558
mp 95 16555 16559
intro 16560
spec 87 1 487
mp 3 16562 3108
intro 16563
gen 16564
mp 90 16561 16565
intro 16566
* 208 8
= 16568 0
* 0 21
* 8 208
= 16571 0
+ 16096 67
+ 15969 16008
= 16574 0
+ 73 67
+ 140 16008
= 16577 15221
spec 69 0 487
spec 68 8 16579
refl 16576
law 16581
subst 16578 67 62 16580 16582
+ 0 16008
= 16574 16584
spec 68 20 16579
refl 16573
law 16587
subst 16585 16096 73 16586 16588
subst 16575 16576 80 16583 16589
* 8 105
+ 15969 62
= 16591 16592
spec 77 0 487
spec 76 20 16594
spec 16593 8 16595
subst 16572 16573 80 16590 16596
* 208 0
* 0 208
= 16598 16599
spec 69 21 487
spec 16600 0 16601
subst 16569 16570 80 16597 16602
gen 16603
gen 16604
gen 16605
mp 84 16567 16606
intro 16607
* 20 12266
* 20 176
+ 72 16610
= 16609 16611
imp 75 16612
all 16613
* 8 2
* 8 1
+ 62 16616
= 16615 16617
ind 75
* 20 2627
= 16620 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 16624 16625
* 20 1
= 0 16627
mul0 8
law 16629
refl 16616
law 16631
subst 16628 16616 1 16630 16632
refl 16623
law 16634
subst 16626 1 16616 16633 16635
= 0 16624
add0 62
law 16638
subst 16637 16623 62 16639 16635
subst 16622 16623 16617 16636 16640
= 16620 73
refl 16615
law 16643
subst 16642 2 0 3108 16644
subst 16621 62 16617 16641 16645
mp 16618 16619 16646
* 104 12258
= 16648 0
* 20 12
s 21
* 104 16651
= 16652 0
+ 71 20
* 104 21
+ 16655 104
= 16656 0
+ 74 20
* 104 20
+ 16659 140
+ 16660 104
= 16661 0
+ 73 20
+ 72 16663
+ 140 104
+ 16659 16665
+ 16659 0
= 16666 16667
* 104 9
= 0 16669
mulS 20 0
law 16671
refl 16610
law 16673
subst 16670 16610 16663 16672 16674
refl 16664
law 16676
subst 16668 16663 16610 16675 16677
+ 16660 0
+ 16659 15221
= 16679 16680
+ 282 8
+ 16682 0
+ 282 11
= 16683 16684
all 16685
spec 26 72 487
spec 16686 73 16687
spec 16681 20 16688
subst 16662 16664 16611 16678 16689
= 16656 375
refl 16654
law 16692
subst 16691 71 74 487 16693
subst 16657 16658 16611 16690 16694
mulS 20 11
law 16696
subst 16653 16654 16611 16695 16697
= 16648 320
addS 8 0
law 16700
refl 16609
law 16702
subst 16699 12266 12 16701 16703
subst 16649 16650 16611 16698 16704
intro 16705
gen 16706
mp 16614 16647 16707
gen 16708
gen 16709
mp 78 16608 16710
intro 16711
* 8 176
* 176 8
= 16713 16714
imp 68 16715
all 16716
* 0 1
= 16718 51
ind 68
= 16616 0
= 0 606
refl 51
law 16723
subst 16722 51 1 2718 16724
mul0 0
law 16726
subst 16721 1 51 16725 16727
mp 16719 16720 16728
* 20 9
= 16730 0
+ 62 8
+ 72 20
= 16733 0
+ 67 8
* 9 20
= 0 16736
spec 65 0 487
spec 64 8 16738
refl 16714
law 16740
subst 16737 16714 16735 16739 16741
= 16733 45
refl 16732
law 16744
subst 16743 62 67 487 16745
subst 16734 16735 16714 16742 16746
mulS 8 0
law 16748
subst 16731 16732 16714 16747 16749
intro 16750
gen 16751
mp 16717 16729 16752
gen 16753
mp 70 16712 16754
intro 16755
* 9 176
+ 16713 176
= 16757 16758
imp 64 16759
all 16760
* 176 1
+ 16718 1
= 16762 16763
ind 64
* 9 1
= 16766 0
+ 16616 1
= 0 16768
add0 16718
law 16770
refl 16763
law 16772
subst 16769 16763 16718 16771 16773
= 0 16616
refl 16718
law 16776
subst 16775 16718 1 16727 16777
subst 3739 16718 16763 16774 16778
mul0 176
law 16780
subst 16767 1 16763 16779 16781
mp 16764 16765 16782
* 151 9
= 16784 0
+ 61 9
+ 14661 151
= 16787 0
+ 63 9
+ 72 8
+ 16790 151
= 16791 0
+ 63 8
s 16793
+ 16790 20
s 16795
= 16796 0
+ 16732 0
s 16798
+ 16733 8
s 16800
= 16801 0
+ 16732 176
+ 16733 9
= 16804 15758
= 0 16730
refl 16713
law 16807
subst 16806 16713 16732 16749 16808
refl 16803
law 16810
subst 16805 16732 16713 16809 16811
= 0 16804
addS 16732 0
law 16814
subst 16813 16803 16799 16815 16811
subst 16802 16803 16758 16812 16816
= 16796 176
+ 16790 0
+ 16625 8
= 16819 16820
+ 16659 8
+ 16822 0
+ 16667 8
= 16823 16824
all 16825
spec 32 62 487
spec 16826 0 16827
spec 16821 8 16828
refl 16794
law 16830
subst 16818 16793 16798 16829 16831
subst 16797 16799 16758 16817 16832
addS 63 8
law 16834
subst 16792 16794 16758 16833 16835
= 16787 15762
refl 16786
law 16838
subst 16837 61 63 487 16839
subst 16788 16789 16758 16836 16840
mulS 9 0
law 16842
subst 16785 16786 16758 16841 16843
intro 16844
gen 16845
mp 16761 16783 16846
gen 16847
mp 66 16756 16848
intro 16849
* 54 176
= 16851 176
imp 59 16852
all 16853
* 54 1
= 16855 1
ind 59
mul0 54
law 16858
mp 16856 16857 16859
* 54 9
= 16861 0
+ 584 54
= 16863 0
s 1416
+ 584 1
s 16866
= 16867 0
s 58
s 584
= 16870 176
refl 16869
law 16872
subst 16871 58 0 487 16873
= 16867 176
add0 58
law 16876
refl 16865
law 16878
subst 16875 1416 58 16877 16879
subst 16868 16869 176 16874 16880
addS 58 1
law 16882
subst 16864 16865 176 16881 16883
mulS 54 0
law 16885
subst 16862 1003 176 16884 16886
intro 16887
gen 16888
mp 16854 16860 16889
mp 60 16850 16890
intro 16891
* 8 54
= 16893 0
+ 16718 0
+ 16616 8
= 16896 0
= 16896 16
refl 16895
law 16899
subst 16898 16718 1 16727 16900
subst 16897 5 0 15413 16901
mulS 0 1
law 16903
subst 16894 16895 0 16902 16904
gen 16905
mp 57 16892 16906
intro 16907
* 1 176
= 16909 1
imp 52 16910
all 16911
* 1 1
= 16913 1
ind 52
mul0 1
law 16916
mp 16914 16915 16917
* 1 9
= 16919 0
+ 606 1
= 16921 0
add0 51
law 16923
subst 16922 51 1 487 16924
mulS 1 0
law 16926
subst 16920 1004 1 16925 16927
intro 16928
gen 16929
mp 16912 16918 16930
mp 53 16908 16931
intro 16932
= 105 28
imp 16934 14291
= 120 11
imp 16936 5318
all 16937
spec 43 20 487
spec 16938 8 16939
spec 16935 0 16940
= 127 0
= 15863 0
spec 17 8 15428
subst 16943 16 11 16944 487
subst 16942 45 11 16945 15906
mp 39 16941 16946
intro 16947
gen 16948
gen 16949
gen 16950
mp 50 16933 16951
intro 16952
+ 20 176
= 16954 12266
imp 16955 40
imp 41 16956
all 16957
= 2627 2
imp 16959 96
ind 41
subst 16547 2 0 3108 487
subst 207 2627 0 16962 15774
intro 16963
mp 16960 16961 16964
= 15858 12
inj 28 11
law 16967
+ 104 9
= 16969 0
subst 16970 12266 12 16701 487
= 0 16969
addS 20 0
law 16973
refl 16954
law 16975
subst 16972 16954 15858 16974 16976
subst 15861 16954 12 16971 16977
mp 16966 16968 16978
mp 39 487 16979
intro 16980
intro 16981
gen 16982
mp 16958 16965 16983
gen 16984
gen 16985
mp 44 16953 16986
intro 16987
+ 104 21
= 16989 0
= 11876 0
+ 20 105
= 7391 16992
spec 16346 20 16347
spec 16993 0 16994
= 11876 16
spec 15874 8 15875
refl 22
law 16998
subst 16996 21 399 16997 16999
subst 16991 7386 34 16995 17000
= 0 11876
+ 208 0
+ 104 28
= 17003 17004
= 16478 16388
all 17006
spec 26 20 487
spec 17007 8 17008
spec 17005 0 17009
subst 17002 22 23 17010 16999
subst 16990 22 34 17001 17011
gen 17012
gen 17013
gen 17014
mp 38 16988 17015
intro 17016
+ 20 16
+ 127 20
= 0 17019
spec 17007 0 17008
spec 16345 8 17021
refl 29
law 17023
subst 17020 29 17018 17022 17024
= 16989 105
refl 23
law 17027
subst 17026 11 16 15784 17028
subst 16990 17018 29 17025 17029
subst 16991 23 29 17030 17010
gen 17031
gen 17032
gen 17033
mp 33 17017 17034
intro 17035
+ 21 176
+ 20 12266
= 17037 17038
imp 24 17039
all 17040
+ 11 1
+ 8 2
= 17042 17043
ind 24
+ 21 1
= 17046 0
= 21 28
= 0 2627
refl 2
law 17050
subst 17049 2 0 3108 17051
refl 11
law 17053
subst 17048 0 2 17052 17054
add0 11
law 17056
subst 17047 11 17043 17055 17057
mp 17044 17045 17058
+ 208 9
= 17060 0
s 22
s 11876
= 17063 0
s 23
s 16989
= 17066 0
+ 20 12
+ 104 16651
= 17069 105
= 0 12258
subst 17071 12266 12 16701 15831
refl 17068
law 17073
subst 17070 12 12266 17072 17074
= 0 17069
addS 20 11
law 17077
subst 17076 17068 17065 17078 17074
subst 17067 17068 17038 17075 17079
= 17063 176
refl 17062
law 17082
subst 17081 22 23 487 17083
subst 17064 17065 17038 17080 17084
addS 21 0
law 17086
subst 17061 17062 17038 17085 17087
intro 17088
gen 17089
mp 17041 17059 17090
gen 17091
gen 17092
mp 27 17036 17093
intro 17094
+ 176 8
= 12266 17096
imp 17 17097
all 17098
= 2 5
ind 17
= 0 2621
refl 5
law 17103
subst 17102 5 0 15413 17104
subst 16545 0 5 17105 3108
mp 17100 17101 17106
= 16651 0
s 16
+ 9 20
= 0 17110
spec 14 0 487
spec 13 8 17112
refl 17096
law 17114
subst 17111 17096 17109 17113 17115
= 16651 176
refl 12
law 17118
subst 17117 11 16 487 17119
subst 17108 17109 17096 17116 17120
subst 13188 12 17096 17121 16701
intro 17122
gen 17123
mp 17099 17107 17124
gen 17125
mp 19 17095 17126
intro 17127
+ 9 176
s 12266
= 17129 17130
imp 13 17131
all 17132
+ 176 1
= 17134 15433
ind 13
+ 9 1
= 17137 0
subst 15712 0 2 17052 15734
add0 176
law 17140
subst 17138 176 15433 17139 17141
mp 17135 17136 17142
+ 151 9
= 17144 0
s 10
s 15769
= 17147 0
s 12
s 16651
= 17150 176
refl 17149
law 17152
subst 17151 12 12266 17072 17153
= 17147 176
refl 17146
law 17156
subst 17155 10 12 487 17157
subst 17148 17149 17130 17154 17158
addS 9 0
law 17160
subst 17145 17146 17130 17159 17161
intro 17162
gen 17163
mp 17133 17143 17164
gen 17165
mp 15 17128 17166
intro 17167
+ 1 176
= 17169 176
imp 6 17170
all 17171
ind 6
mp 1359 17173 2635
+ 1 9
= 17175 0
s 5
s 2621
= 17178 176
refl 17177
law 17180
subst 17179 5 0 487 17181
addS 1 0
law 17183
subst 17176 17177 176 17182 17184
intro 17185
gen 17186
mp 17172 17174 17187
mp 7 17168 17188
intro 17189
gen 3108
mp 4 17190 17191"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n1) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n0) → False)) → False) → (((((n0 = 0) → (n3 = (Nat.succ n1))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n3) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False) → (((n1 + n4) = n0) → (((n3 + n5) = n0) → (((n1 + n6) = n2) → ((((((∀ n10 : Nat, (((n3 + n10) = n2) → False)) → False) → ((n3 + n7) = n2)) → ((((∀ n10 : Nat, (((n2 + n10) = n3) → False)) → False) → (n7 = 0)) → False)) → False) → (((((n0 = 0) → (n8 = (n4 + n2))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n8) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n9 = (n5 + n2))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n9) = (n5 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n1) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n2) + n10) = n0)) → ((((n0 = 0) → (n3 = (Nat.succ n1))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n3) = (Nat.succ n1)))))) → (((n1 + n4) = n0) → (((n3 + n5) = n0) → (((n1 + n6) = n2) → ((((∃ n10 : Nat, ((n3 + n10) = n2)) → ((n3 + n7) = n2)) ∧ ((∃ n10 : Nat, ((n2 + n10) = n3)) → (n7 = 0))) → ((((n0 = 0) → (n8 = (n4 + n2))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n8) = (n4 + n2)))))) → ((((n0 = 0) → (n9 = (n5 + n2))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n9) = (n5 + n2)))))) → (∃ n10 : Nat, (((Nat.succ n9) + n10) = n8))))))))))))))))))))) :=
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
