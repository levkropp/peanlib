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
= 13 10
= 2 10
imp 27 28
imp 27 6
imp 30 14
imp 31 6
imp 29 32
imp 33 6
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
= 8 1
imp 228 83
+ 0 54
= 230 8
imp 229 231
imp 228 145
hyp
= 28 96
imp 235 83
all 236
imp 237 83
= 0 8
= 11 1
imp 240 83
all 241
imp 242 83
spec 173 0 234
spec 172 1 244
= 196 8
imp 246 83
all 247
imp 248 83
imp 249 83
imp 250 243
spec 184 1 234
spec 251 0 252
+ 20 1
+ 254 8
s 255
+ 256 0
= 257 255
imp 258 83
all 259
imp 260 83
+ 8 1
+ 262 0
spec 143 263 234
+ 8 20
+ 265 54
+ 266 0
= 267 255
imp 268 83
all 269
imp 270 83
= 257 266
imp 272 83
all 273
imp 274 83
+ 96 1
+ 276 20
s 277
+ 278 0
+ 20 96
+ 280 54
= 279 281
imp 282 83
all 283
imp 284 83
+ 281 0
= 286 8
imp 287 83
all 288
imp 289 83
= 279 8
imp 291 83
all 292
imp 293 83
imp 290 294
imp 285 295
+ 111 1
+ 297 96
s 298
+ 299 0
= 300 20
imp 301 83
all 302
imp 303 83
= 300 8
imp 305 83
all 306
imp 307 83
imp 92 308
imp 304 309
all 310
+ 16 54
s 263
spec 109 313 234
spec 311 312 314
spec 296 263 315
+ 313 1
= 317 312
spec 273 1 234
+ 256 1
= 320 0
* 54 8
+ 199 54
+ 322 323
+ 55 324
= 0 266
= 266 0
+ 199 1
+ 322 328
+ 55 329
* 1 8
+ 331 323
+ 51 332
+ 330 333
+ 329 332
= 335 324
+ 54 1
= 337 54
* 54 20
* 1 96
+ 340 1
+ 339 341
+ 340 54
+ 199 343
+ 342 344
+ 339 343
= 345 346
+ 55 342
+ 51 344
+ 348 349
+ 55 346
= 350 351
imp 347 352
imp 338 353
* 54 96
* 1 111
+ 356 1
+ 355 357
+ 356 54
+ 340 359
+ 358 360
= 361 8
+ 55 358
+ 51 360
+ 363 364
+ 55 8
= 365 366
imp 362 367
imp 338 368
all 369
= 337 20
* 54 111
* 1 207
+ 373 1
+ 372 374
+ 373 54
+ 356 376
+ 375 377
= 378 8
+ 55 375
+ 51 377
+ 380 381
= 382 217
imp 379 383
imp 371 384
all 385
all 386
* 54 207
* 1 206
+ 389 1
+ 388 390
+ 391 96
= 392 8
+ 55 391
+ 51 96
+ 394 395
= 396 217
imp 393 397
imp 371 398
all 399
all 400
all 401
+ 55 111
+ 403 395
= 404 217
imp 211 405
imp 371 406
all 407
all 408
all 409
all 410
+ 54 207
= 412 20
+ 403 215
= 414 217
imp 211 415
imp 413 416
all 417
all 418
all 419
all 420
all 421
spec 226 54 234
spec 422 1 423
spec 411 329 424
spec 402 332 425
spec 387 54 426
spec 370 324 427
spec 354 0 428
spec 3 54 234
mp 338 429 430
+ 328 323
= 432 323
+ 341 343
= 434 343
+ 55 341
+ 51 343
+ 436 437
+ 55 343
= 438 439
imp 435 440
imp 338 441
+ 357 359
= 443 8
+ 55 357
+ 51 359
+ 445 446
= 447 366
imp 444 448
imp 338 449
all 450
+ 374 376
= 452 8
+ 55 374
+ 51 376
+ 454 455
= 456 217
imp 453 457
imp 371 458
all 459
all 460
+ 390 96
= 462 8
+ 55 390
+ 464 395
= 465 217
imp 463 466
imp 371 467
all 468
all 469
all 470
spec 411 328 424
spec 471 323 472
spec 461 54 473
spec 451 323 474
spec 442 8 475
mp 338 476 430
+ 1 54
= 478 54
+ 1 1
= 480 1
+ 51 1
+ 51 54
+ 482 483
= 484 483
imp 479 485
imp 481 486
= 478 8
+ 51 8
= 484 489
imp 488 490
imp 481 491
all 492
= 480 20
= 484 217
imp 488 495
imp 494 496
all 497
all 498
+ 1 96
= 500 8
+ 482 395
= 502 217
imp 501 503
imp 494 504
all 505
all 506
all 507
+ 51 111
+ 509 395
= 510 217
imp 211 511
imp 494 512
all 513
all 514
all 515
all 516
+ 1 207
= 518 20
+ 509 215
= 520 217
imp 211 521
imp 519 522
all 523
all 524
all 525
all 526
all 527
spec 226 1 234
spec 528 1 529
spec 517 1 530
spec 508 54 531
spec 499 1 532
spec 493 54 533
spec 487 20 534
spec 3 1 234
mp 481 535 536
spec 6 54 234
mp 479 537 538
mp 433 477 539
mp 336 431 540
= 54 333
= 16 330
+ 322 342
= 265 544
= 54 0
+ 544 0
= 266 547
imp 546 548
imp 545 549
= 280 8
= 281 11
imp 546 552
imp 551 553
all 554
+ 96 111
= 556 8
+ 556 20
= 558 11
imp 187 559
imp 557 560
all 561
all 562
spec 194 16 234
spec 563 54 564
spec 555 330 565
spec 550 333 566
= 265 0
+ 331 328
+ 55 569
+ 51 329
+ 570 571
+ 569 329
= 573 329
+ 199 341
+ 575 342
= 576 342
+ 55 575
+ 51 342
+ 578 579
= 580 348
imp 577 581
imp 338 582
+ 340 357
+ 584 358
= 585 8
+ 55 584
+ 51 358
+ 587 588
= 589 366
imp 586 590
imp 338 591
all 592
+ 356 374
+ 594 375
= 595 8
+ 55 594
+ 51 375
+ 597 598
= 599 217
imp 596 600
imp 371 601
all 602
all 603
+ 373 390
+ 605 96
= 606 8
+ 55 605
+ 608 395
= 609 217
imp 607 610
imp 371 611
all 612
all 613
all 614
spec 411 569 424
spec 615 329 616
spec 604 54 617
spec 593 329 618
spec 583 0 619
mp 338 620 430
+ 328 328
= 622 328
+ 341 341
= 624 341
+ 51 341
+ 626 436
= 627 436
imp 625 628
imp 479 629
+ 357 357
= 631 8
+ 51 357
+ 633 445
= 634 366
imp 632 635
imp 479 636
all 637
= 478 20
+ 374 374
= 640 8
+ 51 374
+ 642 454
= 643 217
imp 641 644
imp 639 645
all 646
all 647
+ 51 390
+ 55 96
+ 649 650
= 651 217
imp 463 652
imp 639 653
all 654
all 655
all 656
+ 509 650
= 658 217
imp 211 659
imp 639 660
all 661
all 662
all 663
all 664
spec 528 54 529
spec 665 328 666
spec 657 328 667
spec 648 54 668
spec 638 328 669
spec 630 8 670
mp 479 671 538
+ 482 482
= 673 482
imp 481 674
imp 481 675
= 480 8
= 673 489
imp 677 678
imp 481 679
all 680
= 673 217
imp 677 682
imp 494 683
all 684
all 685
spec 508 1 531
spec 686 1 687
spec 681 1 688
spec 676 20 689
mp 481 690 536
mp 481 691 536
mp 623 672 692
mp 574 621 693
= 8 571
= 0 570
+ 322 575
= 8 697
+ 697 0
= 265 699
imp 187 700
imp 698 701
= 96 0
= 280 11
imp 703 704
imp 40 705
all 706
spec 194 0 234
spec 193 8 708
spec 707 570 709
spec 702 571 710
= 0 697
= 697 0
add0 0
law 714
+ 0 569
+ 8 575
= 717 11
= 575 0
add0 1
law 720
+ 1 328
+ 1 341
= 723 5
= 341 0
= 341 2
spec 52 20 234
refl 328
law 728
subst 726 199 1 727 729
subst 725 480 1 721 730
refl 722
law 732
subst 724 328 1 731 733
+ 0 341
= 575 735
spec 52 8 234
refl 569
law 738
subst 736 331 1 737 739
subst 719 722 480 734 740
subst 719 480 1 721 741
refl 716
law 743
subst 718 569 1 742 744
+ 0 575
= 697 746
spec 56 0 234
refl 570
law 749
subst 747 55 0 748 750
subst 713 716 2 745 751
subst 713 2 0 715 752
subst 712 570 0 753 750
mp 696 711 754
+ 331 342
= 0 756
= 756 0
+ 1 8
spec 6 8 234
+ 1 329
+ 1 342
= 762 5
= 342 0
add0 8
law 765
+ 8 328
+ 20 341
= 768 28
refl 767
law 770
subst 769 328 1 731 771
= 342 735
spec 56 8 234
refl 329
law 775
subst 773 322 8 774 776
subst 764 767 262 772 777
subst 764 262 8 766 778
refl 761
law 780
subst 763 329 8 779 781
+ 0 342
= 756 783
spec 52 0 234
refl 571
law 786
subst 784 51 1 785 787
subst 758 761 759 782 788
subst 758 759 8 760 789
subst 757 571 8 790 787
mp 695 755 791
subst 568 572 330 694 792
mp 543 567 793
= 337 0
+ 51 569
+ 333 796
+ 332 569
= 798 332
+ 344 575
= 800 344
+ 51 575
+ 349 802
= 803 349
imp 801 804
imp 481 805
+ 360 584
= 807 8
+ 51 584
+ 364 809
= 810 489
imp 808 811
imp 481 812
all 813
+ 377 594
= 815 8
+ 51 594
+ 381 817
= 818 217
imp 816 819
imp 494 820
all 821
all 822
+ 389 54
+ 373 824
+ 825 96
= 826 8
+ 51 825
+ 828 395
= 829 217
imp 827 830
imp 494 831
all 832
all 833
all 834
spec 517 332 530
spec 835 569 836
spec 823 1 837
spec 814 332 838
spec 806 0 839
mp 481 840 536
+ 323 328
= 842 323
+ 343 341
= 844 343
+ 437 626
= 846 437
imp 845 847
imp 481 848
+ 359 357
= 850 8
+ 446 633
= 852 489
imp 851 853
imp 481 854
all 855
+ 376 374
= 857 8
+ 455 642
= 859 217
imp 858 860
imp 494 861
all 862
all 863
+ 824 96
= 865 8
+ 51 824
+ 867 395
= 868 217
imp 866 869
imp 494 870
all 871
all 872
all 873
spec 517 323 530
spec 874 328 875
spec 864 1 876
spec 856 323 877
spec 849 8 878
mp 481 879 536
+ 483 482
= 881 483
imp 338 882
imp 481 883
= 337 8
= 881 489
imp 885 886
imp 481 887
all 888
= 881 217
imp 885 890
imp 494 891
all 892
all 893
+ 54 96
= 895 8
+ 483 395
= 897 217
imp 896 898
imp 494 899
all 900
all 901
all 902
spec 517 54 530
spec 903 1 904
spec 894 1 905
spec 889 54 906
spec 884 20 907
mp 481 908 536
mp 338 909 430
mp 843 880 910
mp 799 841 911
= 1 796
+ 331 344
= 54 914
= 1 0
+ 914 0
= 337 917
imp 916 918
imp 915 919
= 54 8
= 337 11
imp 916 922
imp 921 923
all 924
+ 54 20
= 926 11
imp 187 927
imp 921 928
all 929
all 930
spec 194 54 234
spec 931 1 932
spec 925 333 933
spec 920 796 934
= 54 332
+ 331 0
= 54 937
imp 546 938
spec 204 0 234
spec 203 54 940
spec 939 332 941
= 54 323
= 54 200
imp 546 944
+ 340 0
= 8 946
imp 88 947
all 948
spec 204 8 234
spec 949 54 950
spec 945 323 951
= 54 54
= 54 946
imp 546 954
+ 356 0
= 8 956
imp 88 957
all 958
spec 204 20 234
spec 959 54 960
spec 955 54 961
refl 54
law 963
mp 953 962 964
mp 943 952 965
mp 936 942 966
mp 542 935 967
= 1 569
= 1 937
imp 916 970
spec 203 1 940
spec 971 569 972
= 1 328
= 1 200
imp 916 975
spec 949 1 950
spec 976 328 977
= 1 1
= 1 946
imp 916 980
spec 959 1 960
spec 981 1 982
refl 1
law 984
mp 979 983 985
mp 974 978 986
mp 969 973 987
mp 913 968 988
subst 795 797 333 912 989
spec 197 1 234
subst 546 337 333 990 991
mp 542 794 992
subst 327 334 325 541 993
refl 312
law 995
subst 326 312 325 994 996
+ 325 796
+ 324 569
= 999 324
+ 346 575
= 1001 346
+ 351 802
= 1003 351
imp 1002 1004
imp 338 1005
+ 355 359
+ 1007 584
= 1008 8
+ 55 1007
+ 1010 809
= 1011 366
imp 1009 1012
imp 338 1013
all 1014
+ 372 376
+ 1016 594
= 1017 8
+ 55 1016
+ 1019 817
= 1020 217
imp 1018 1021
imp 371 1022
all 1023
all 1024
+ 388 824
+ 1026 96
= 1027 8
+ 55 1026
+ 1029 395
= 1030 217
imp 1028 1031
imp 371 1032
all 1033
all 1034
all 1035
spec 411 324 424
spec 1036 569 1037
spec 1025 54 1038
spec 1015 324 1039
spec 1006 0 1040
mp 338 1041 430
+ 439 626
= 1043 439
imp 845 1044
imp 338 1045
+ 55 359
+ 1047 633
= 1048 366
imp 851 1049
imp 338 1050
all 1051
+ 55 376
+ 1053 642
= 1054 217
imp 858 1055
imp 371 1056
all 1057
all 1058
+ 55 824
+ 1060 395
= 1061 217
imp 866 1062
imp 371 1063
all 1064
all 1065
all 1066
spec 411 323 424
spec 1067 328 1068
spec 1059 54 1069
spec 1052 323 1070
spec 1046 8 1071
mp 338 1072 430
mp 843 1073 910
mp 1000 1042 1074
= 313 325
+ 322 346
= 256 1077
+ 1077 0
= 320 1079
imp 916 1080
imp 1078 1081
= 278 8
+ 278 1
= 1084 11
imp 916 1085
imp 1083 1086
all 1087
= 299 8
+ 299 20
= 1090 11
imp 187 1091
imp 1089 1092
all 1093
all 1094
spec 194 313 234
spec 1095 1 1096
spec 1088 325 1097
spec 1082 796 1098
= 256 0
+ 54 263
+ 54 255
= 1102 0
+ 333 330
+ 332 329
= 1105 324
+ 344 342
= 1107 346
+ 349 348
= 1109 351
imp 1108 1110
imp 479 1111
+ 360 358
= 1113 8
+ 364 363
= 1115 366
imp 1114 1116
imp 479 1117
all 1118
+ 377 375
= 1120 8
+ 381 380
= 1122 217
imp 1121 1123
imp 639 1124
all 1125
all 1126
+ 828 650
= 1128 217
imp 827 1129
imp 639 1130
all 1131
all 1132
all 1133
spec 665 332 666
spec 1134 329 1135
spec 1127 54 1136
spec 1119 324 1137
spec 1112 0 1138
mp 479 1139 538
+ 437 436
= 1141 439
imp 845 1142
imp 479 1143
+ 446 445
= 1145 366
imp 851 1146
imp 479 1147
all 1148
+ 455 454
= 1150 217
imp 858 1151
imp 639 1152
all 1153
all 1154
+ 867 650
= 1156 217
imp 866 1157
imp 639 1158
all 1159
all 1160
all 1161
spec 665 323 666
spec 1162 328 1163
spec 1155 54 1164
spec 1149 323 1165
spec 1144 8 1166
mp 479 1167 538
mp 843 1168 910
mp 1106 1140 1169
= 263 330
= 255 0
= 1102 917
imp 1172 1173
imp 915 1174
= 277 0
+ 54 277
= 1177 11
imp 1176 1178
imp 921 1179
all 1180
spec 931 263 932
spec 1181 333 1182
spec 1175 330 1183
mp 542 1184 967
+ 571 570
+ 329 569
= 1187 329
+ 342 575
= 1189 342
+ 579 578
= 1191 348
imp 1190 1192
imp 479 1193
+ 358 584
= 1195 8
+ 588 587
= 1197 366
imp 1196 1198
imp 479 1199
all 1200
+ 375 594
= 1202 8
+ 598 597
= 1204 217
imp 1203 1205
imp 639 1206
all 1207
all 1208
+ 51 391
+ 1210 650
= 1211 217
imp 393 1212
imp 639 1213
all 1214
all 1215
all 1216
spec 665 329 666
spec 1217 569 1218
spec 1209 54 1219
spec 1201 329 1220
spec 1194 0 1221
mp 479 1222 538
+ 436 626
= 1224 436
imp 625 1225
imp 338 1226
+ 445 633
= 1228 366
imp 632 1229
imp 338 1230
all 1231
+ 454 642
= 1233 217
imp 641 1234
imp 371 1235
all 1236
all 1237
spec 471 328 472
spec 1238 54 1239
spec 1232 328 1240
spec 1227 8 1241
mp 338 1242 430
mp 623 1243 692
mp 1188 1223 1244
= 262 571
= 254 756
+ 756 0
= 255 1248
imp 88 1249
imp 1247 1250
= 276 8
= 277 11
imp 187 1253
imp 1252 1254
all 1255
= 297 8
+ 297 20
= 1258 11
imp 187 1259
imp 1257 1260
all 1261
all 1262
spec 194 262 234
spec 1263 0 1264
spec 1256 571 1265
spec 1251 570 1266
= 254 0
+ 571 796
+ 579 802
= 1270 579
imp 1190 1271
imp 481 1272
+ 588 809
= 1274 489
imp 1196 1275
imp 481 1276
all 1277
+ 598 817
= 1279 217
imp 1203 1280
imp 494 1281
all 1282
all 1283
+ 1210 395
= 1285 217
imp 393 1286
imp 494 1287
all 1288
all 1289
all 1290
spec 517 329 530
spec 1291 569 1292
spec 1284 1 1293
spec 1278 329 1294
spec 1273 0 1295
mp 481 1296 536
mp 1188 1297 1244
= 20 756
= 254 1248
imp 916 1300
imp 1299 1301
= 276 11
imp 916 1303
imp 186 1304
all 1305
= 111 8
= 117 11
imp 187 1308
imp 1307 1309
all 1310
all 1311
spec 194 8 234
spec 1312 1 1313
spec 1306 571 1314
spec 1302 796 1315
mp 695 1316 791
mp 913 1317 988
subst 1268 1269 571 1298 1318
mp 1246 1267 1319
mp 696 1320 754
subst 1172 1186 330 1245 1321
mp 1171 1185 1322
subst 1103 1104 325 1170 1323
spec 197 263 234
subst 1100 1101 325 1324 1325
mp 1076 1099 1326
mp 913 1327 988
subst 321 998 325 1075 1328
subst 321 325 312 997 1329
mp 318 319 1330
intro 1331
mp 275 316 1332
+ 265 0
= 1334 254
imp 1335 83
all 1336
imp 1337 83
+ 280 0
= 1339 276
imp 1340 83
all 1341
imp 1342 83
+ 276 8
= 286 1344
imp 1345 83
all 1346
imp 1347 83
imp 249 1348
imp 1343 1349
+ 556 0
= 1351 297
imp 1352 83
all 1353
imp 1354 83
+ 558 0
+ 297 8
= 1356 1357
imp 1358 83
all 1359
imp 1360 83
imp 92 1361
imp 1355 1362
all 1363
+ 111 207
+ 1365 0
= 1366 96
imp 1367 83
all 1368
imp 1369 83
+ 1365 20
+ 1371 0
= 1372 119
imp 1373 83
all 1374
imp 1375 83
imp 92 1376
imp 1370 1377
all 1378
all 1379
spec 128 16 234
spec 1380 262 1381
spec 1364 54 1382
spec 1350 0 1383
= 28 1
imp 1385 83
all 1386
imp 1387 83
= 1339 119
imp 1389 83
all 1390
imp 1391 83
imp 105 1392
imp 238 1393
= 97 111
imp 1395 83
all 1396
imp 1397 83
+ 188 0
+ 111 8
= 1399 1400
imp 1401 83
all 1402
imp 1403 83
imp 92 1404
imp 1398 1405
all 1406
spec 128 0 234
spec 127 8 1408
spec 1407 8 1409
spec 1394 1 1410
spec 94 0 234
spec 93 8 1412
mp 239 1413 234
mp 158 1411 1414
imp 187 105
spec 94 8 234
spec 1416 1 1417
mp 228 1418 234
mp 1388 1415 1419
mp 1338 1384 1420
mp 249 1421 234
mp 271 1333 1422
mp 261 264 1423
intro 1424
mp 250 253 1425
mp 243 245 1426
= 10 1
imp 1428 83
all 1429
imp 1430 83
imp 1431 83
spec 184 0 234
spec 183 1 1433
= 196 1
imp 1435 83
all 1436
imp 1437 83
spec 143 1 234
= 196 9
imp 1440 83
all 1441
imp 1442 83
= 196 130
imp 1444 83
all 1445
imp 1446 83
imp 166 249
imp 1447 1448
= 196 20
imp 1450 83
all 1451
imp 1452 83
imp 92 249
imp 1453 1454
all 1455
spec 109 54 234
spec 1456 147 1457
spec 1449 1 1458
= 196 147
spec 1441 0 234
+ 54 8
= 1462 0
+ 55 332
= 0 9
= 9 0
+ 333 570
+ 349 578
+ 55 344
= 1468 1469
imp 801 1470
imp 479 1471
+ 364 587
= 1473 366
imp 808 1474
imp 479 1475
all 1476
+ 381 597
= 1478 217
imp 816 1479
imp 639 1480
all 1481
all 1482
spec 1134 569 1135
spec 1483 54 1484
spec 1477 332 1485
spec 1472 0 1486
mp 479 1487 538
mp 799 1488 911
= 1462 917
imp 88 1490
imp 915 1491
spec 931 0 932
spec 930 333 1493
spec 1492 570 1494
mp 542 1495 967
mp 696 1496 754
subst 1463 1467 1464 1489 1497
spec 197 0 234
subst 1466 196 1464 1498 1499
refl 147
law 1501
subst 1465 147 1464 1500 1502
mp 542 1495 992
mp 696 1504 754
subst 1463 1467 1464 1489 1505
subst 1463 1464 147 1503 1506
mp 1460 1461 1507
intro 1508
mp 1443 1459 1509
mp 1431 1510 234
mp 1438 1439 1511
intro 1512
mp 1432 1434 1513
mp 86 1427 1514
intro 1515
s 96
+ 1517 0
= 1518 20
imp 1519 83
all 1520
imp 1521 83
imp 1522 231
imp 238 239
imp 1524 83
imp 1523 1525
mp 1524 234 234
intro 1527
intro 1528
mp 1526 234 1529
intro 1530
dne 1531
mp 238 1532 234
mp 239 1516 1533
intro 1534
imp 1522 83
s 111
+ 1537 0
= 1538 8
imp 1539 83
all 1540
imp 1541 83
imp 1542 83
= 11 111
imp 1544 83
all 1545
imp 1546 83
imp 1543 1547
spec 184 20 234
spec 1548 8 1549
+ 1 20
s 1551
+ 1552 0
= 1553 1551
imp 1554 83
all 1555
imp 1556 83
spec 143 759 234
+ 20 1517
+ 1559 0
= 1560 1551
imp 1561 83
all 1562
imp 1563 83
= 1553 1559
imp 1565 83
all 1566
imp 1567 83
s 500
+ 1569 0
+ 96 1537
= 1570 1571
imp 1572 83
all 1573
imp 1574 83
+ 1571 0
= 1576 8
imp 1577 83
all 1578
imp 1579 83
= 1570 8
imp 1581 83
all 1582
imp 1583 83
imp 1580 1584
imp 1575 1585
+ 1 111
s 1587
+ 1588 0
= 1589 20
imp 1590 83
all 1591
imp 1592 83
= 1589 8
imp 1594 83
all 1595
imp 1596 83
imp 92 1597
imp 1593 1598
all 1599
+ 8 130
s 759
spec 109 1602 234
spec 1600 1601 1603
spec 1586 759 1604
+ 1602 20
= 1606 1601
spec 1566 20 234
+ 1552 96
= 1609 0
+ 339 54
+ 322 1611
+ 51 1612
= 0 1559
= 1559 0
+ 331 1611
+ 51 1616
+ 571 1617
+ 329 1616
= 1619 1612
+ 355 54
+ 199 1621
+ 342 1622
+ 339 1621
= 1623 1624
+ 51 1622
+ 579 1626
+ 51 1624
= 1627 1628
imp 1625 1629
imp 481 1630
+ 372 54
+ 340 1632
+ 358 1633
= 1634 8
+ 51 1633
+ 588 1636
= 1637 489
imp 1635 1638
imp 481 1639
all 1640
+ 388 54
+ 356 1642
+ 375 1643
= 1644 8
+ 51 1643
+ 598 1646
= 1647 217
imp 1645 1648
imp 494 1649
all 1650
all 1651
spec 1291 1616 1292
spec 1652 1 1653
spec 1641 1612 1654
spec 1631 0 1655
mp 481 1656 536
+ 328 1611
= 1658 1611
+ 341 1621
= 1660 1621
+ 51 1621
+ 436 1662
+ 55 1621
= 1663 1664
imp 1661 1665
imp 338 1666
+ 357 1632
= 1668 8
+ 51 1632
+ 445 1670
= 1671 366
imp 1669 1672
imp 338 1673
all 1674
+ 374 1642
= 1676 8
+ 51 1642
+ 454 1678
= 1679 217
imp 1677 1680
imp 371 1681
all 1682
all 1683
spec 471 1611 472
spec 1684 54 1685
spec 1675 1611 1686
spec 1667 8 1687
mp 338 1688 430
+ 55 54
+ 482 1690
= 1691 1690
imp 479 1692
imp 479 1693
= 1691 366
imp 488 1695
imp 479 1696
all 1697
= 1691 217
imp 488 1699
imp 639 1700
all 1701
all 1702
+ 482 650
= 1704 217
imp 501 1705
imp 639 1706
all 1707
all 1708
all 1709
spec 665 1 666
spec 1710 54 1711
spec 1703 54 1712
spec 1698 54 1713
spec 1694 20 1714
mp 479 1715 538
mp 479 1716 538
mp 1659 1689 1717
mp 1620 1657 1718
= 130 1617
= 1517 0
= 1559 1248
imp 1721 1722
imp 1299 1723
= 1537 0
= 1571 11
imp 1725 1726
imp 186 1727
all 1728
spec 1312 130 1313
spec 1729 571 1730
spec 1724 1617 1731
mp 695 1732 791
= 895 0
+ 339 1
+ 331 1735
+ 51 1736
+ 333 1737
+ 332 1736
= 1739 1616
+ 355 1
+ 199 1741
+ 344 1742
= 1743 1622
+ 51 1742
+ 349 1745
= 1746 1626
imp 1744 1747
imp 481 1748
+ 372 1
+ 340 1750
+ 360 1751
= 1752 8
+ 51 1751
+ 364 1754
= 1755 489
imp 1753 1756
imp 481 1757
all 1758
+ 388 1
+ 356 1760
+ 377 1761
= 1762 8
+ 51 1761
+ 381 1764
= 1765 217
imp 1763 1766
imp 494 1767
all 1768
all 1769
spec 835 1736 836
spec 1770 1 1771
spec 1759 1616 1772
spec 1749 0 1773
mp 481 1774 536
+ 323 1735
= 1776 1611
+ 343 1741
= 1778 1621
+ 51 1741
+ 437 1780
= 1781 1662
imp 1779 1782
imp 481 1783
+ 359 1750
= 1785 8
+ 51 1750
+ 446 1787
= 1788 489
imp 1786 1789
imp 481 1790
all 1791
+ 376 1760
= 1793 8
+ 51 1760
+ 455 1795
= 1796 217
imp 1794 1797
imp 494 1798
all 1799
all 1800
spec 874 1735 875
spec 1801 1 1802
spec 1792 1611 1803
spec 1784 8 1804
mp 481 1805 536
+ 55 1
+ 483 1807
= 1808 1690
imp 338 1809
imp 479 1810
= 1808 366
imp 885 1812
imp 479 1813
all 1814
= 1808 217
imp 885 1816
imp 639 1817
all 1818
all 1819
+ 483 650
= 1821 217
imp 896 1822
imp 639 1823
all 1824
all 1825
all 1826
spec 665 54 666
spec 1827 1 1828
spec 1820 54 1829
spec 1815 54 1830
spec 1811 20 1831
mp 479 1832 538
mp 338 1833 430
mp 1777 1806 1834
mp 1740 1775 1835
= 20 1737
= 895 917
imp 703 1838
imp 915 1839
= 111 0
+ 54 111
= 1842 11
imp 1841 1843
imp 921 1844
all 1845
spec 931 20 932
spec 1846 333 1847
spec 1840 1737 1848
mp 542 1849 967
+ 331 1742
= 0 1851
= 1851 0
spec 6 20 234
+ 1 1736
+ 1 1742
= 1856 5
= 1742 0
+ 1 1735
+ 1 1741
= 1860 5
= 1741 0
add0 20
law 1863
= 1741 2
spec 56 20 234
refl 1735
law 1867
subst 1865 339 20 1866 1868
subst 1862 254 20 1864 1869
refl 1859
law 1871
subst 1861 1735 20 1870 1872
+ 0 1741
= 1742 1874
refl 1736
law 1876
subst 1875 331 1 737 1877
subst 1858 1859 1551 1873 1878
subst 1858 1551 20 1854 1879
refl 1855
law 1881
subst 1857 1736 20 1880 1882
+ 0 1742
= 1851 1884
refl 1737
law 1886
subst 1885 51 1 785 1887
subst 1853 1855 1551 1883 1888
subst 1853 1551 20 1854 1889
subst 1852 1737 20 1890 1887
mp 1837 1850 1891
subst 1734 1738 1617 1836 1892
spec 197 20 234
subst 1721 926 1617 1893 1894
mp 1720 1733 1895
subst 1615 1618 1613 1719 1896
refl 1601
law 1898
subst 1614 1601 1613 1897 1899
+ 51 324
+ 1901 1737
+ 324 1736
= 1903 1612
+ 346 1742
= 1905 1624
+ 51 346
+ 1907 1745
= 1908 1628
imp 1906 1909
imp 481 1910
+ 1007 1751
= 1912 8
+ 51 1007
+ 1914 1754
= 1915 489
imp 1913 1916
imp 481 1917
all 1918
+ 1016 1761
= 1920 8
+ 51 1016
+ 1922 1764
= 1923 217
imp 1921 1924
imp 494 1925
all 1926
all 1927
+ 51 1026
+ 1929 395
= 1930 217
imp 1028 1931
imp 494 1932
all 1933
all 1934
all 1935
spec 517 324 530
spec 1936 1736 1937
spec 1928 1 1938
spec 1919 1612 1939
spec 1911 0 1940
mp 481 1941 536
+ 439 1780
= 1943 1664
imp 1779 1944
imp 338 1945
+ 1047 1787
= 1947 366
imp 1786 1948
imp 338 1949
all 1950
+ 1053 1795
= 1952 217
imp 1794 1953
imp 371 1954
all 1955
all 1956
spec 1067 1735 1068
spec 1957 54 1958
spec 1951 1611 1959
spec 1946 8 1960
mp 338 1961 430
mp 1777 1962 1834
mp 1904 1942 1963
= 1602 1901
+ 331 346
= 1552 1966
+ 1966 0
= 1609 1968
imp 703 1969
imp 1967 1970
= 1569 8
+ 1569 111
= 1973 11
imp 1841 1974
imp 1972 1975
all 1976
= 1588 8
+ 1588 20
= 1979 11
imp 187 1980
imp 1978 1981
all 1982
all 1983
spec 194 1602 234
spec 1984 20 1985
spec 1977 1901 1986
spec 1971 1737 1987
= 1552 0
+ 54 759
+ 54 1551
= 1991 0
+ 333 571
+ 349 579
= 1994 1907
imp 1108 1995
imp 481 1996
+ 364 588
= 1998 489
imp 1114 1999
imp 481 2000
all 2001
+ 381 598
= 2003 217
imp 1121 2004
imp 494 2005
all 2006
all 2007
spec 835 329 836
spec 2008 1 2009
spec 2002 324 2010
spec 1997 0 2011
mp 481 2012 536
mp 1106 2013 1169
= 759 571
= 1551 0
= 1991 917
imp 2016 2017
imp 915 2018
= 500 0
+ 54 500
= 2021 11
imp 2020 2022
imp 921 2023
all 2024
spec 931 759 932
spec 2025 333 2026
spec 2019 571 2027
mp 542 2028 967
+ 796 571
+ 802 579
= 2031 579
imp 577 2032
imp 481 2033
+ 809 588
= 2035 489
imp 586 2036
imp 481 2037
all 2038
+ 817 598
= 2040 217
imp 596 2041
imp 494 2042
all 2043
all 2044
+ 51 605
+ 2046 395
= 2047 217
imp 607 2048
imp 494 2049
all 2050
all 2051
all 2052
spec 517 569 530
spec 2053 329 2054
spec 2045 1 2055
spec 2039 329 2056
spec 2034 0 2057
mp 481 2058 536
mp 574 2059 693
+ 331 575
= 1 2061
+ 2061 0
= 1551 2063
imp 187 2064
imp 2062 2065
= 1 8
= 500 11
imp 703 2068
imp 2067 2069
all 2070
= 1551 11
imp 187 2072
imp 2067 2073
all 2074
all 2075
spec 194 1 234
spec 2076 8 2077
spec 2071 796 2078
spec 2066 571 2079
mp 913 2080 988
mp 695 2081 791
subst 2016 2030 571 2060 2082
mp 2015 2029 2083
subst 1992 1993 1901 2014 2084
spec 197 759 234
subst 1989 1990 1901 2085 2086
mp 1965 1988 2087
mp 1837 2088 1891
subst 1610 1902 1613 1964 2089
subst 1610 1613 1601 1900 2090
mp 1607 1608 2091
intro 2092
mp 1568 1605 2093
= 97 1
imp 2095 83
all 2096
imp 2097 83
= 1576 759
imp 2099 83
all 2100
imp 2101 83
imp 1542 2102
imp 2098 2103
= 112 1
imp 2105 83
all 2106
imp 2107 83
= 118 759
imp 2109 83
all 2110
imp 2111 83
imp 92 2112
imp 2108 2113
all 2114
+ 207 0
= 2116 96
imp 2117 83
all 2118
imp 2119 83
+ 207 20
+ 2121 0
= 2122 119
imp 2123 83
all 2124
imp 2125 83
imp 92 2126
imp 2120 2127
all 2128
all 2129
spec 128 8 234
spec 2130 1 2131
spec 2115 130 2132
spec 2104 8 2133
mp 1388 2134 1419
mp 1522 2135 234
mp 1564 2094 2136
mp 1557 1558 2137
intro 2138
mp 1536 1550 2139
mp 238 1535 2140
intro 2141
mp 233 234 2142
mp 1523 234 234
intro 2144
intro 2145
mp 1526 234 2146
intro 2147
dne 2148
mp 1522 2149 234
intro 2150
imp 238 83
imp 105 83
= 10 96
imp 2154 83
all 2155
imp 2156 83
imp 2153 2157
spec 180 8 234
spec 2158 20 2159
+ 1551 96
s 2161
+ 2162 0
= 2163 2161
imp 2164 83
all 2165
imp 2166 83
+ 759 20
spec 143 2168 234
+ 96 54
+ 2170 20
+ 2171 0
= 2172 2161
imp 2173 83
all 2174
imp 2175 83
= 2163 2171
imp 2177 83
all 2178
imp 2179 83
+ 500 111
s 2181
+ 2182 0
+ 111 54
+ 2184 96
= 2183 2185
imp 2186 83
all 2187
imp 2188 83
+ 2185 0
= 2190 8
imp 2191 83
all 2192
imp 2193 83
= 2183 8
imp 2195 83
all 2196
imp 2197 83
imp 2194 2198
imp 2189 2199
+ 1587 207
s 2201
+ 2202 0
= 2203 20
imp 2204 83
all 2205
imp 2206 83
= 2203 8
imp 2208 83
all 2209
imp 2210 83
imp 92 2211
imp 2207 2212
all 2213
+ 20 54
+ 2215 8
s 2168
spec 109 2217 234
spec 2214 2216 2218
spec 2200 2168 2219
+ 2217 1
= 2221 2216
spec 2178 1 234
+ 2162 1
= 2224 0
= 0 2171
= 2171 0
+ 1617 571
+ 1616 329
= 2229 1612
+ 1622 342
= 2231 1624
+ 1626 579
= 2233 1628
imp 2232 2234
imp 481 2235
+ 1633 358
= 2237 8
+ 1636 588
= 2239 489
imp 2238 2240
imp 481 2241
all 2242
+ 1643 375
= 2244 8
+ 1646 598
= 2246 217
imp 2245 2247
imp 494 2248
all 2249
all 2250
* 54 206
+ 2252 54
+ 373 2253
+ 2254 96
= 2255 8
+ 51 2254
+ 2257 395
= 2258 217
imp 2256 2259
imp 494 2260
all 2261
all 2262
all 2263
spec 517 1616 530
spec 2264 329 2265
spec 2251 1 2266
spec 2243 1612 2267
spec 2236 0 2268
mp 481 2269 536
+ 1611 328
= 2271 1611
+ 1621 341
= 2273 1621
+ 1662 436
= 2275 1664
imp 2274 2276
imp 479 2277
+ 1632 357
= 2279 8
+ 1670 445
= 2281 366
imp 2280 2282
imp 479 2283
all 2284
+ 1642 374
= 2286 8
+ 1678 454
= 2288 217
imp 2287 2289
imp 639 2290
all 2291
all 2292
+ 2253 96
= 2294 8
+ 51 2253
+ 2296 650
= 2297 217
imp 2295 2298
imp 639 2299
all 2300
all 2301
all 2302
spec 665 1611 666
spec 2303 328 2304
spec 2293 54 2305
spec 2285 1611 2306
spec 2278 8 2307
mp 479 2308 538
+ 1690 482
= 2310 1690
imp 338 2311
imp 338 2312
= 2310 366
imp 885 2314
imp 338 2315
all 2316
= 2310 217
imp 885 2318
imp 371 2319
all 2320
all 2321
+ 1690 395
= 2323 217
imp 896 2324
imp 371 2325
all 2326
all 2327
all 2328
spec 411 54 424
spec 2329 1 2330
spec 2322 54 2331
spec 2317 54 2332
spec 2313 20 2333
mp 338 2334 430
mp 338 2335 430
mp 2272 2309 2336
mp 2230 2270 2337
= 2215 1617
+ 331 1622
= 2170 2340
+ 2340 0
= 2171 2342
imp 187 2343
imp 2341 2344
= 2184 8
= 2185 11
imp 703 2347
imp 2346 2348
all 2349
+ 207 54
= 2351 8
+ 2351 20
= 2353 11
imp 187 2354
imp 2352 2355
all 2356
all 2357
spec 194 2215 234
spec 2358 8 2359
spec 2350 1617 2360
spec 2345 571 2361
= 2170 0
+ 1737 333
+ 1736 332
= 2365 1616
+ 1742 344
= 2367 1622
+ 1745 349
= 2369 1626
imp 2368 2370
imp 481 2371
+ 1751 360
= 2373 8
+ 1754 364
= 2375 489
imp 2374 2376
imp 481 2377
all 2378
+ 1761 377
= 2380 8
+ 1764 381
= 2382 217
imp 2381 2383
imp 494 2384
all 2385
all 2386
+ 2252 1
+ 373 2388
+ 2389 96
= 2390 8
+ 51 2389
+ 2392 395
= 2393 217
imp 2391 2394
imp 494 2395
all 2396
all 2397
all 2398
spec 517 1736 530
spec 2399 332 2400
spec 2387 1 2401
spec 2379 1616 2402
spec 2372 0 2403
mp 481 2404 536
+ 1735 323
= 2406 1611
+ 1741 343
= 2408 1621
+ 1780 437
= 2410 1662
imp 2409 2411
imp 481 2412
+ 1750 359
= 2414 8
+ 1787 446
= 2416 489
imp 2415 2417
imp 481 2418
all 2419
+ 1760 376
= 2421 8
+ 1795 455
= 2423 217
imp 2422 2424
imp 494 2425
all 2426
all 2427
+ 2388 96
= 2429 8
+ 51 2388
+ 2431 395
= 2432 217
imp 2430 2433
imp 494 2434
all 2435
all 2436
all 2437
spec 517 1735 530
spec 2438 323 2439
spec 2428 1 2440
spec 2420 1611 2441
spec 2413 8 2442
mp 481 2443 536
+ 1807 483
= 2445 1690
imp 479 2446
imp 338 2447
= 2445 366
imp 488 2449
imp 338 2450
all 2451
= 2445 217
imp 488 2453
imp 371 2454
all 2455
all 2456
+ 1807 395
= 2458 217
imp 501 2459
imp 371 2460
all 2461
all 2462
all 2463
spec 411 1 424
spec 2464 54 2465
spec 2457 54 2466
spec 2452 54 2467
spec 2448 20 2468
mp 338 2469 430
mp 479 2470 538
mp 2407 2444 2471
mp 2366 2405 2472
= 96 1851
+ 1851 0
= 2170 2475
imp 546 2476
imp 2474 2477
= 2184 11
imp 546 2479
imp 1307 2480
all 2481
= 207 8
= 2121 11
imp 187 2484
imp 2483 2485
all 2486
all 2487
spec 194 20 234
spec 2488 54 2489
spec 2482 1737 2490
spec 2478 333 2491
mp 1837 2492 1891
mp 542 2493 992
subst 2363 2364 1617 2473 2494
mp 2339 2362 2495
mp 695 2496 791
subst 2227 2228 1613 2338 2497
refl 2216
law 2499
subst 2226 2216 1613 2498 2500
+ 1613 796
+ 1612 569
= 2503 1612
+ 1624 575
= 2505 1624
+ 1628 802
= 2507 1628
imp 2506 2508
imp 481 2509
+ 355 1632
+ 2511 584
= 2512 8
+ 51 2511
+ 2514 809
= 2515 489
imp 2513 2516
imp 481 2517
all 2518
+ 372 1642
+ 2520 594
= 2521 8
+ 51 2520
+ 2523 817
= 2524 217
imp 2522 2525
imp 494 2526
all 2527
all 2528
+ 388 2253
+ 2530 96
= 2531 8
+ 51 2530
+ 2533 395
= 2534 217
imp 2532 2535
imp 494 2536
all 2537
all 2538
all 2539
spec 517 1612 530
spec 2540 569 2541
spec 2529 1 2542
spec 2519 1612 2543
spec 2510 0 2544
mp 481 2545 536
+ 1664 626
= 2547 1664
imp 2274 2548
imp 338 2549
+ 55 1632
+ 2551 633
= 2552 366
imp 2280 2553
imp 338 2554
all 2555
+ 55 1642
+ 2557 642
= 2558 217
imp 2287 2559
imp 371 2560
all 2561
all 2562
+ 55 2253
+ 2564 395
= 2565 217
imp 2295 2566
imp 371 2567
all 2568
all 2569
all 2570
spec 411 1611 424
spec 2571 328 2572
spec 2563 54 2573
spec 2556 1611 2574
spec 2550 8 2575
mp 338 2576 430
mp 2272 2577 2336
mp 2504 2546 2578
= 2217 1613
+ 331 1624
= 2162 2581
+ 2581 0
= 2224 2583
imp 916 2584
imp 2582 2585
= 2182 8
+ 2182 1
= 2588 11
imp 916 2589
imp 2587 2590
all 2591
= 2202 8
+ 2202 20
= 2594 11
imp 187 2595
imp 2593 2596
all 2597
all 2598
spec 194 2217 234
spec 2599 1 2600
spec 2592 1613 2601
spec 2586 796 2602
= 2162 0
+ 54 2168
+ 54 2161
= 2606 0
+ 322 1735
+ 51 2608
+ 333 2609
+ 332 2608
= 2611 1612
+ 339 1741
+ 344 2613
= 2614 1624
+ 51 2613
+ 349 2616
= 2617 1628
imp 2615 2618
imp 481 2619
+ 355 1750
+ 360 2621
= 2622 8
+ 51 2621
+ 364 2624
= 2625 489
imp 2623 2626
imp 481 2627
all 2628
+ 372 1760
+ 377 2630
= 2631 8
+ 51 2630
+ 381 2633
= 2634 217
imp 2632 2635
imp 494 2636
all 2637
all 2638
spec 835 2608 836
spec 2639 1 2640
spec 2629 1612 2641
spec 2620 0 2642
mp 481 2643 536
+ 55 1741
+ 437 2645
= 2646 1664
imp 1779 2647
imp 479 2648
+ 55 1750
+ 446 2650
= 2651 366
imp 1786 2652
imp 479 2653
all 2654
+ 55 1760
+ 455 2656
= 2657 217
imp 1794 2658
imp 639 2659
all 2660
all 2661
spec 1162 1735 1163
spec 2662 54 2663
spec 2655 1611 2664
spec 2649 8 2665
mp 479 2666 538
mp 1777 2667 1834
mp 2612 2644 2668
= 2168 2609
= 2161 0
= 2606 917
imp 2671 2672
imp 915 2673
= 2181 0
+ 54 2181
= 2676 11
imp 2675 2677
imp 921 2678
all 2679
spec 931 2168 932
spec 2680 333 2681
spec 2674 2609 2682
mp 542 2683 967
+ 571 1737
+ 329 1736
= 2686 2608
+ 342 1742
= 2688 2613
+ 579 1745
= 2690 2616
imp 2689 2691
imp 481 2692
+ 358 1751
= 2694 8
+ 588 1754
= 2696 489
imp 2695 2697
imp 481 2698
all 2699
+ 375 1761
= 2701 8
+ 598 1764
= 2703 217
imp 2702 2704
imp 494 2705
all 2706
all 2707
spec 1291 1736 1292
spec 2708 1 2709
spec 2700 2608 2710
spec 2693 0 2711
mp 481 2712 536
+ 328 1735
= 2714 1735
+ 341 1741
= 2716 1741
+ 436 1780
= 2718 2645
imp 2717 2719
imp 338 2720
+ 357 1750
= 2722 8
+ 445 1787
= 2724 366
imp 2723 2725
imp 338 2726
all 2727
+ 374 1760
= 2729 8
+ 454 1795
= 2731 217
imp 2730 2732
imp 371 2733
all 2734
all 2735
spec 471 1735 472
spec 2736 54 2737
spec 2728 1735 2738
spec 2721 8 2739
mp 338 2740 430
+ 482 1807
= 2742 1807
imp 481 2743
imp 479 2744
= 2742 366
imp 677 2746
imp 479 2747
all 2748
= 2742 217
imp 677 2750
imp 639 2751
all 2752
all 2753
spec 1710 1 1711
spec 2754 54 2755
spec 2749 1 2756
spec 2745 20 2757
mp 479 2758 538
mp 481 2759 536
mp 2715 2741 2760
mp 2687 2713 2761
= 1551 756
= 2161 1248
imp 703 2764
imp 2763 2765
= 2181 11
imp 1841 2767
imp 501 2768
all 2769
= 1587 8
+ 1587 20
= 2772 11
imp 187 2773
imp 2771 2774
all 2775
all 2776
spec 194 759 234
spec 2777 20 2778
spec 2770 571 2779
spec 2766 1737 2780
mp 2015 2781 2083
mp 1837 2782 1891
subst 2671 2685 2609 2762 2783
mp 2670 2684 2784
subst 2607 2610 1613 2669 2785
spec 197 2168 234
subst 2604 2605 1613 2786 2787
mp 2580 2603 2788
mp 913 2789 988
subst 2225 2502 1613 2579 2790
subst 2225 1613 2216 2501 2791
mp 2222 2223 2792
intro 2793
mp 2180 2220 2794
+ 2170 0
= 2796 1551
imp 2797 83
all 2798
imp 2799 83
+ 2184 0
= 2801 500
imp 2802 83
all 2803
imp 2804 83
+ 500 8
= 2190 2806
imp 2807 83
all 2808
imp 2809 83
imp 105 2810
imp 2805 2811
+ 2351 0
= 2813 1587
imp 2814 83
all 2815
imp 2816 83
+ 2353 0
+ 1587 8
= 2818 2819
imp 2820 83
all 2821
imp 2822 83
imp 92 2823
imp 2817 2824
all 2825
+ 206 54
+ 2827 0
= 2828 96
imp 2829 83
all 2830
imp 2831 83
+ 2827 20
+ 2833 0
= 2834 119
imp 2835 83
all 2836
imp 2837 83
imp 92 2838
imp 2832 2839
all 2840
all 2841
spec 128 2215 234
spec 2842 759 2843
spec 2826 8 2844
spec 2812 20 2845
= 2801 759
imp 2847 83
all 2848
imp 2849 83
imp 249 2850
imp 2108 2851
= 2116 1
imp 2853 83
all 2854
imp 2855 83
= 2122 759
imp 2857 83
all 2858
imp 2859 83
imp 92 2860
imp 2856 2861
all 2862
+ 206 0
= 2864 96
imp 2865 83
all 2866
imp 2867 83
+ 206 20
+ 2869 0
= 2870 119
imp 2871 83
all 2872
imp 2873 83
imp 92 2874
imp 2868 2875
all 2876
all 2877
spec 128 20 234
spec 2878 1 2879
spec 2863 54 2880
spec 2852 8 2881
= 20 1
= 112 8
imp 2884 83
all 2885
imp 2886 83
imp 703 2887
spec 94 20 234
spec 2888 1 2889
mp 2883 2890 234
mp 2098 2882 2891
mp 1453 2892 234
mp 2800 2846 2893
mp 238 2894 234
mp 2176 2795 2895
mp 2167 2169 2896
intro 2897
mp 2152 2160 2898
mp 1522 2151 2899
intro 2900
imp 1388 83
spec 2158 1 2159
= 5 20
imp 2904 83
all 2905
imp 2906 83
= 11 96
imp 2908 83
all 2909
imp 2910 83
imp 2911 187
imp 105 2912
spec 173 8 234
spec 2913 1 2914
imp 1453 83
spec 251 8 252
+ 2215 0
= 2918 1551
imp 2919 83
all 2920
imp 2921 83
= 1553 2215
imp 2923 83
all 2924
imp 2925 83
= 1570 2170
imp 2927 83
all 2928
imp 2929 83
= 2796 8
imp 2931 83
all 2932
imp 2933 83
imp 2934 1584
imp 2930 2935
+ 8 54
spec 1600 2937 1603
spec 2936 759 2938
+ 1602 1
= 2940 2937
spec 2924 1 234
+ 1552 1
= 2943 0
= 0 2215
= 2215 0
+ 571 333
+ 579 349
= 2948 1907
imp 347 2949
imp 481 2950
+ 588 364
= 2952 489
imp 362 2953
imp 481 2954
all 2955
+ 598 381
= 2957 217
imp 379 2958
imp 494 2959
all 2960
all 2961
spec 1291 332 1292
spec 2962 1 2963
spec 2956 324 2964
spec 2951 0 2965
mp 481 2966 536
mp 336 2967 540
= 2215 1248
imp 546 2969
imp 1299 2970
= 2170 11
imp 546 2972
imp 186 2973
all 2974
spec 1312 54 1313
spec 2975 571 2976
spec 2971 333 2977
mp 695 2978 791
mp 542 2979 992
subst 2946 2947 1901 2968 2980
refl 2937
law 2982
subst 2945 2937 1901 2981 2983
+ 1901 796
+ 1907 802
= 2986 1907
imp 1002 2987
imp 481 2988
+ 1914 809
= 2990 489
imp 1009 2991
imp 481 2992
all 2993
+ 1922 817
= 2995 217
imp 1018 2996
imp 494 2997
all 2998
all 2999
spec 1936 569 1937
spec 3000 1 3001
spec 2994 324 3002
spec 2989 0 3003
mp 481 3004 536
mp 1000 3005 1074
= 2943 1968
imp 916 3007
imp 1967 3008
+ 1569 1
= 3010 11
imp 916 3011
imp 1972 3012
all 3013
spec 1984 1 1985
spec 3014 1901 3015
spec 3009 796 3016
mp 1965 3017 2087
mp 913 3018 988
subst 2944 2985 1901 3006 3019
subst 2944 1901 2937 2984 3020
mp 2941 2942 3021
intro 3022
mp 2926 2939 3023
= 2796 759
imp 3025 83
all 3026
imp 3027 83
imp 249 3028
imp 2098 3029
spec 2115 54 2132
spec 3030 8 3031
mp 1388 3032 234
mp 1453 3033 234
mp 2922 3024 3034
mp 1557 1558 3035
intro 3036
mp 2916 2917 3037
mp 1388 2915 3038
= 131 1
imp 3040 83
all 3041
imp 3042 83
imp 3043 83
= 1518 8
imp 3045 83
all 3046
imp 3047 83
imp 3048 83
imp 3049 2911
spec 184 8 234
spec 3050 1 3051
= 196 1517
imp 3053 83
all 3054
imp 3055 83
imp 3048 249
imp 3056 3057
spec 1456 9 1457
spec 3058 1 3059
= 1462 9
spec 1445 8 234
= 926 0
= 0 130
= 130 0
= 926 917
imp 187 3066
imp 915 3067
= 895 11
imp 703 3069
imp 921 3070
all 3071
spec 931 8 932
spec 3072 333 3073
spec 3068 571 3074
mp 542 3075 967
mp 695 3076 791
subst 3063 1993 1901 2014 3077
spec 197 8 234
subst 3065 1462 1901 3078 3079
refl 9
law 3081
subst 3064 9 1901 3080 3082
mp 542 3075 992
mp 695 3084 791
subst 3063 1993 1901 2014 3085
subst 3063 1901 9 3083 3086
mp 3061 3062 3087
intro 3088
mp 1447 3060 3089
mp 3043 3090 234
mp 1438 1439 3091
intro 3092
mp 3044 3052 3093
mp 2907 3039 3094
mp 228 234 3095
intro 3096
mp 2902 2903 3097
mp 1453 2901 3098
intro 3099
mp 232 2143 3100
intro 3101
intro 3102
intro 3103
gen 3104
gen 3105
gen 3106
intro 3107
v n7
* 3109 8
+ 3110 207
* 206 8
+ 3112 111
+ 3111 3113
= 3114 0
* 208 0
+ 3116 210
+ 3109 206
* 3118 8
+ 207 111
+ 3119 3120
= 3121 0
+ 70 210
* 96 8
+ 3124 3120
+ 3124 0
= 3125 3126
refl 3123
law 3128
subst 3127 210 8 234 3129
+ 64 3120
= 3121 3131
refl 3117
law 3133
subst 3132 208 20 234 3134
subst 3122 3123 217 3130 3135
* 0 207
* 0 206
+ 3138 556
+ 3137 3139
= 0 3121
+ 3137 3138
+ 3142 556
* 8 206
* 8 3109
+ 3144 3145
+ 3146 0
+ 3145 0
+ 3144 3148
= 3147 3149
* 20 3109
+ 3151 8
+ 3152 0
+ 3151 11
= 3153 3154
all 3155
spec 26 3137 234
spec 3156 3138 3157
spec 3150 556 3158
+ 3142 210
+ 3146 3120
= 3161 3147
+ 0 207
= 2116 3163
spec 18 111 234
spec 3164 96 3165
refl 3160
law 3167
subst 3162 210 556 3166 3168
+ 0 3120
= 3121 3170
= 3119 0
+ 207 206
* 3173 0
+ 206 3109
* 3175 8
= 3176 0
+ 214 212
+ 3112 3110
= 3179 0
+ 3137 212
+ 3144 3110
+ 3144 0
= 3182 3183
* 3109 0
* 0 3109
= 3185 3186
spec 66 206 234
spec 3187 0 3188
refl 3181
law 3190
subst 3184 212 3138 3189 3191
+ 0 3110
= 3179 3193
= 212 3138
spec 66 207 234
spec 3195 0 3196
refl 3178
law 3198
subst 3194 214 3137 3197 3199
subst 3180 3181 3142 3192 3200
* 3175 0
+ 212 3185
= 3202 3203
+ 3109 8
* 3205 0
+ 3185 59
= 3206 3207
all 3208
spec 80 207 234
spec 3209 206 3210
spec 3204 0 3211
subst 3177 3178 3142 3201 3212
= 3119 64
+ 3109 0
+ 0 3109
= 3215 3216
spec 18 206 234
spec 3217 207 3218
refl 3116
law 3220
subst 3214 208 3173 3219 3221
subst 3172 3174 3142 3213 3222
subst 3171 3116 3142 3223 3134
subst 3122 3160 3143 3169 3224
subst 3122 3143 3140 3159 3225
subst 3141 3117 3140 3226 3134
+ 3138 111
+ 3137 96
+ 3228 3229
+ 3145 207
+ 3144 111
+ 3231 3232
= 3233 0
+ 3137 556
+ 3138 3235
+ 3145 3183
= 3237 3149
v n8
* 20 3239
+ 3240 11
+ 3240 0
+ 8 3242
= 3241 3243
all 3244
spec 37 3138 234
spec 3245 3137 3246
spec 3238 556 3247
+ 111 3229
+ 3138 3249
+ 207 3232
+ 3145 3251
= 3252 3148
= 3251 0
+ 3137 210
+ 3144 3120
= 3256 3183
refl 3255
law 3258
subst 3257 210 556 3166 3259
+ 207 3183
+ 3144 2116
= 3261 3262
+ 206 11
+ 8 2864
= 3264 3265
all 3266
spec 37 111 234
spec 3267 3137 3268
spec 3263 96 3269
subst 3254 3255 3235 3260 3270
refl 3250
law 3272
subst 3253 3249 3235 3271 3273
+ 3231 0
+ 3145 2116
= 3275 3276
+ 3240 8
+ 3278 0
= 3279 3241
all 3280
spec 26 3138 234
spec 3281 111 3282
spec 3277 3229 3283
subst 3234 3250 3236 3274 3284
subst 3234 3236 3140 3248 3285
+ 3228 215
+ 3231 3113
= 3288 3275
+ 0 111
= 3113 3290
refl 215
law 3292
subst 3291 214 3137 3197 3293
refl 3287
law 3295
subst 3289 215 3229 3294 3296
+ 0 3113
= 3114 3298
= 3111 3163
refl 213
law 3301
subst 3300 212 3138 3189 3302
refl 216
law 3304
subst 3299 213 3228 3303 3305
subst 3115 3287 3230 3297 3306
subst 3115 3230 3140 3286 3307
subst 3115 3140 3117 3227 3308
subst 3115 3117 217 3136 3309
intro 3310
intro 3311
gen 3312
gen 3313
gen 3314
gen 3315
gen 3316
gen 3317
gen 3318
mp 227 3108 3319
intro 3320
+ 340 8
= 0 3322
= 3322 0
spec 6 0 234
= 3322 16
refl 200
law 3327
subst 3326 199 1 727 3328
subst 3324 5 0 3325 3329
subst 3323 200 0 3330 3328
subst 187 0 200 3331 234
intro 3332
gen 3333
gen 3334
gen 3335
mp 205 3321 3336
intro 3337
spec 18 0 234
spec 17 54 3339
= 0 2937
= 2937 0
s 2
s 262
= 3344 147
refl 3343
law 3346
subst 3345 2 0 715 3347
addS 0 1
law 3349
subst 3342 3343 147 3348 3350
refl 230
law 3352
subst 3341 230 147 3351 3353
subst 1466 230 196 3340 3354
gen 3355
mp 198 3338 3356
intro 3357
= 210 0
= 280 28
refl 265
law 3361
subst 3360 20 0 234 3362
+ 0 96
= 210 3364
refl 188
law 3366
subst 3365 96 8 234 3367
subst 3359 265 11 3363 3368
intro 3369
intro 3370
gen 3371
gen 3372
gen 3373
gen 3374
mp 195 3358 3375
intro 3376
imp 158 83
spec 180 0 234
spec 179 8 3379
mp 3378 3380 234
mp 166 234 3381
intro 3382
dne 3383
intro 3384
gen 3385
gen 3386
mp 185 3377 3387
intro 3388
imp 239 83
spec 169 0 234
spec 168 8 3391
imp 2153 2911
spec 160 8 234
spec 3393 0 3394
mp 154 3395 234
mp 158 3392 3396
spec 1416 0 1417
refl 0
law 3399
subst 239 0 8 234 3400
mp 88 3398 3401
mp 92 234 3402
intro 3403
mp 3390 3397 3404
intro 3405
gen 3406
gen 3407
mp 181 3389 3408
intro 3409
= 131 20
imp 3411 83
all 3412
imp 3413 83
spec 143 8 234
imp 92 3048
imp 1522 3416
= 1538 20
imp 3418 83
all 3419
imp 3420 83
imp 92 1542
imp 3421 3422
all 3423
spec 109 9 234
spec 3424 0 3425
spec 3417 8 3426
imp 187 83
imp 3428 3048
imp 105 3429
spec 169 8 234
spec 3430 0 3431
mp 92 3432 234
mp 162 3433 234
mp 166 3427 3434
mp 158 3435 234
mp 3414 3415 3436
intro 3437
dne 3438
intro 3439
intro 3440
gen 3441
gen 3442
mp 174 3410 3443
intro 3444
spec 152 0 234
mp 146 3446 234
= 1538 96
imp 3448 83
all 3449
imp 3450 83
spec 3449 0 234
+ 1537 8
= 3453 0
= 0 96
= 0 117
refl 119
law 3457
subst 3456 119 20 234 3458
refl 20
law 3460
subst 3455 20 119 3459 3461
= 3453 112
= 0 20
refl 8
law 3465
subst 3464 8 147 234 3466
+ 54 3364
+ 96 147
+ 111 9
= 0 3470
= 3470 0
+ 96 196
+ 111 1462
= 3474 0
+ 54 97
+ 54 1400
= 3477 196
= 112 3290
spec 18 96 234
spec 3479 0 3480
refl 3476
law 3482
subst 3478 97 3364 3481 3483
+ 111 196
+ 54 112
= 3485 3486
+ 207 11
+ 8 2116
= 3488 3489
all 3490
spec 37 96 234
spec 3491 54 3492
spec 3487 0 3493
subst 3475 3476 3468 3484 3494
= 3470 112
refl 3469
law 3497
subst 3496 147 196 3355 3498
subst 3472 3473 3468 3495 3499
subst 3471 3469 3468 3500 3498
+ 895 0
+ 1842 8
= 3503 0
+ 1842 0
= 3505 3486
+ 1462 0
+ 54 11
= 3507 3508
all 3509
spec 26 54 234
spec 3510 96 3511
spec 3506 0 3512
subst 3504 3476 3468 3484 3513
= 3453 16
spec 3479 54 3480
= 0 2184
= 2184 0
s 276
s 297
= 3520 147
add0 96
law 3522
refl 3519
law 3524
subst 3521 276 96 3523 3525
addS 96 1
law 3527
subst 3518 3519 1517 3526 3528
refl 2170
law 3530
subst 3517 2170 1517 3529 3531
subst 1725 2170 895 3516 3532
refl 1518
law 3534
subst 3515 1517 895 3533 3535
subst 3454 3502 3468 3514 3536
subst 3454 3468 3469 3501 3537
subst 3463 147 8 3467 3538
subst 3454 119 20 3462 3539
mp 1519 3452 3540
intro 3541
mp 3451 234 3542
intro 3543
gen 3544
mp 150 3447 3545
intro 3546
dne 3547
mp 1522 234 3548
intro 3549
= 96 97
subst 239 0 1 234 3400
= 0 276
refl 254
law 3554
subst 3553 254 20 1864 3555
subst 3551 1 0 3552 3556
subst 703 28 8 234 3557
mp 40 234 3558
intro 3559
dne 3560
mp 1522 234 3561
intro 3562
mp 146 3550 3563
intro 3564
dne 3565
mp 1522 234 3566
intro 3567
gen 3568
mp 91 234 3569
intro 3570
dne 3571
intro 3572
intro 3573
gen 3574
gen 3575
mp 170 3445 3576
intro 3577
= 11 130
imp 3579 83
all 3580
imp 3581 83
imp 182 3582
all 3583
imp 160 3584
all 3585
imp 86 83
imp 3587 243
all 3588
ind 160
spec 86 0 234
mp 86 234 3591
intro 3592
dne 3593
intro 3594
gen 3595
mp 3589 3590 3596
= 28 1517
imp 3598 83
all 3599
imp 3600 83
= 11 1537
imp 3602 83
all 3603
imp 3604 83
spec 137 0 234
spec 136 20 3606
imp 2887 83
imp 3608 1547
spec 3609 0 234
= 1538 9
imp 3611 83
all 3612
imp 3613 83
imp 2887 3614
spec 137 20 234
spec 3615 0 3616
mp 105 3617 234
subst 1542 147 8 3467 3618
mp 1522 234 3619
intro 3620
mp 2153 3610 3621
mp 2911 3607 3622
subst 3605 147 8 3467 3623
mp 3601 234 3624
intro 3625
gen 3626
mp 150 3447 3627
intro 3628
dne 3629
mp 3582 234 3630
intro 3631
= 11 1517
imp 3633 83
all 3634
imp 3635 83
spec 86 9 234
subst 3636 1 0 3552 3637
mp 3582 234 3638
intro 3639
mp 146 3632 3640
intro 3641
dne 3642
intro 3643
gen 3644
intro 3645
gen 3646
mp 3586 3597 3647
mp 161 3578 3648
intro 3649
= 147 1
imp 3651 83
= 9 147
imp 3653 83
all 3654
imp 3655 83
imp 3652 3656
imp 152 3657
all 3658
imp 979 83
= 1 147
imp 3661 83
all 3662
imp 3663 83
imp 3660 3664
ind 152
mp 979 234 985
intro 3667
dne 3668
intro 3669
mp 3665 3666 3670
= 147 147
spec 3654 0 234
mp 3672 3673 1502
intro 3674
intro 3675
intro 3676
gen 3677
mp 3659 3671 3678
mp 153 3650 3679
intro 3680
nz 0
law 3682
+ 8 147
= 3684 262
+ 0 9
= 3686 2
= 9 1
imp 3687 3688
+ 0 130
= 3690 16
= 130 8
imp 3691 3692
all 3693
spec 49 147 234
spec 3694 1 3695
spec 3689 8 3696
+ 20 9
= 3698 0
+ 130 8
= 3700 0
= 0 254
refl 262
law 3703
subst 3702 262 8 766 3704
subst 3701 8 262 3705 234
+ 54 16
= 0 3700
+ 926 8
= 3709 0
+ 54 21
= 3711 196
= 28 45
spec 18 8 234
spec 3713 0 3714
refl 3508
law 3716
subst 3712 11 16 3715 3717
+ 926 0
+ 54 28
= 3719 3720
spec 3510 8 3511
spec 3721 0 3722
subst 3710 3508 3707 3718 3723
= 3700 16
spec 3713 54 3714
s 254
= 3727 147
refl 3344
law 3729
subst 3728 262 8 766 3730
addS 8 1
law 3732
subst 2946 3344 9 3731 3733
subst 2945 2937 9 3734 2983
subst 3065 2937 1462 3726 3735
refl 10
law 3737
subst 3725 9 1462 3736 3738
subst 3701 3507 3707 3724 3739
subst 3708 10 3707 3740 3738
+ 8 196
+ 20 1462
= 3743 0
+ 20 196
= 3745 3720
+ 96 11
+ 8 97
= 3747 3748
all 3749
spec 37 8 234
spec 3750 54 3751
spec 3746 0 3752
subst 3744 3508 3707 3718 3753
= 3698 28
refl 3684
law 3756
subst 3755 147 196 3355 3757
subst 3699 3742 3707 3754 3758
subst 3699 3707 10 3741 3759
subst 3699 10 262 3706 3760
mp 3685 3697 3761
mp 3651 3683 3762
mp 83 234 3763
intro 3764
gen 3765
mp 141 234 3766
intro 3767
dne 3768
intro 3769
gen 3770
mp 144 3681 3771
intro 3772
= 1518 130
imp 3774 83
all 3775
imp 3776 83
spec 3775 0 234
+ 1517 8
= 3779 147
= 0 119
refl 28
law 3782
subst 3781 28 8 234 3783
subst 3464 8 28 3784 3466
= 3779 0
+ 54 45
s 28
s 119
= 0 3789
= 3789 0
+ 45 54
+ 8 96
+ 3793 54
= 3794 0
+ 0 926
= 3742 3508
spec 37 0 234
spec 36 54 3798
spec 3797 20 3799
+ 0 2215
+ 8 2170
= 3802 11
= 97 3364
spec 18 20 234
spec 3804 54 3805
refl 3801
law 3807
subst 3803 2215 926 3806 3808
+ 3793 0
= 3810 3748
spec 26 0 234
spec 25 20 3812
spec 3811 54 3813
subst 3795 3801 3796 3809 3814
subst 3795 3796 3787 3800 3815
s 45
= 0 3794
+ 45 1
s 3819
+ 3793 1
s 3821
= 3822 147
add0 45
law 3824
refl 3820
law 3826
subst 3823 3819 45 3825 3827
addS 45 1
law 3829
subst 3795 3820 3817 3828 3830
refl 3792
law 3832
subst 3818 3792 3817 3831 3833
= 3789 147
spec 3804 0 3805
refl 3788
law 3837
subst 3835 28 45 3836 3838
subst 3791 3817 3792 3834 3839
subst 3791 3792 3787 3816 3840
subst 3790 3788 3787 3841 3838
+ 895 8
= 3843 0
+ 54 119
= 3845 196
refl 3720
law 3847
subst 3846 28 45 3836 3848
= 3502 3476
spec 3510 20 3511
spec 3850 0 3851
subst 3844 3720 3787 3849 3852
= 3779 16
= 0 2170
= 3519 147
refl 3727
law 3857
subst 3856 254 20 1864 3858
addS 20 1
law 3860
subst 2363 3727 130 3859 3861
refl 2215
law 3863
subst 3855 2215 130 3862 3864
subst 1721 2215 926 3806 3865
refl 131
law 3867
subst 3854 130 926 3866 3868
subst 3786 3719 3787 3853 3869
subst 3786 3787 3788 3842 3870
subst 3780 28 8 3785 3871
mp 132 3778 3872
intro 3873
mp 3777 234 3874
intro 3875
gen 3876
mp 91 234 3877
intro 3878
dne 3879
intro 3880
gen 3881
gen 3882
mp 138 3773 3883
intro 3884
+ 207 96
+ 3886 0
= 3887 117
imp 3888 83
all 3889
imp 3890 83
+ 206 111
+ 3892 0
= 3893 3886
imp 3894 83
all 3895
imp 3896 83
+ 3886 11
= 3898 117
spec 3895 11 234
+ 3892 21
= 3901 3364
+ 207 8
= 0 207
= 0 2869
refl 3903
law 3906
subst 3905 3903 111 234 3907
refl 111
law 3909
subst 3904 111 3903 3908 3910
= 3901 2870
= 0 1400
refl 97
law 3914
subst 3913 97 20 234 3915
subst 3455 20 97 3916 3461
= 3901 0
+ 96 207
+ 8 3919
+ 0 3920
+ 3903 97
+ 2869 1400
= 0 3923
= 3923 0
+ 8 207
+ 3926 3364
+ 20 206
+ 8 111
+ 3928 3929
= 3930 0
+ 0 3919
+ 8 3932
spec 3750 0 3751
spec 35 3919 3934
+ 207 3364
+ 8 3936
+ 206 3929
+ 20 3938
= 3939 28
= 3938 0
+ 0 3886
+ 8 3892
= 3943 11
+ 0 206
= 2864 3945
spec 18 207 234
spec 3946 96 3947
refl 3942
law 3949
subst 3944 3886 3919 3948 3950
+ 3109 11
+ 8 3215
= 3952 3953
all 3954
spec 37 207 234
spec 3955 0 3956
spec 3266 96 3957
subst 3941 3942 3932 3951 3958
refl 3937
law 3960
subst 3940 3936 3932 3959 3961
+ 3928 0
+ 20 2864
= 3963 3964
+ 119 0
= 3966 3747
all 3967
spec 26 8 234
spec 3968 207 3969
spec 3965 3364 3970
subst 3931 3937 3933 3962 3971
subst 3931 3933 3921 3935 3972
+ 3926 97
+ 3928 1400
= 3975 3963
refl 3974
law 3977
subst 3976 97 3364 3481 3978
+ 0 1400
= 3923 3980
spec 3946 8 3947
refl 3922
law 3983
subst 3981 3903 3926 3982 3984
subst 3925 3974 3927 3979 3985
subst 3925 3927 3921 3973 3986
subst 3924 3922 3921 3987 3984
+ 3919 16
+ 111 206
+ 3990 265
= 3991 0
+ 0 3926
+ 96 3993
+ 8 3928
+ 111 3995
= 3996 0
+ 96 3926
+ 0 3998
+ 111 3928
+ 8 4000
= 4001 11
+ 111 28
+ 20 112
= 4003 4004
spec 3491 8 3492
spec 4005 207 4006
refl 3999
law 4008
subst 4002 3998 3920 4007 4009
+ 111 11
+ 8 112
= 4011 4012
spec 3491 0 3492
spec 4013 3926 4014
subst 3997 3999 3921 4010 4015
+ 207 16
+ 96 4017
+ 206 265
+ 111 4019
= 4020 112
= 4019 0
+ 0 3903
+ 8 2869
= 4024 11
refl 4023
law 4026
subst 4025 3903 3926 3982 4027
spec 3266 8 3957
subst 4022 4023 3993 4028 4029
refl 4018
law 4031
subst 4021 4017 3993 4030 4032
+ 3990 0
+ 111 2864
= 4034 4035
+ 3903 0
= 4037 3488
all 4038
spec 26 96 234
spec 4039 207 4040
spec 4036 16 4041
subst 3992 4018 3994 4033 4042
subst 3992 3994 3921 4016 4043
+ 3919 11
+ 3990 21
= 4046 4034
refl 4045
law 4048
subst 4047 11 16 3715 4049
+ 0 21
= 3901 4051
refl 3898
law 4053
subst 4052 3886 3919 3948 4054
subst 3918 4045 3989 4050 4055
subst 3918 3989 3921 4044 4056
subst 3918 3921 3922 3988 4057
subst 3912 97 20 3917 4058
subst 3902 3903 111 3911 4059
mp 3899 3900 4060
intro 4061
mp 3897 234 4062
intro 4063
gen 4064
mp 100 234 4065
intro 4066
dne 4067
mp 3891 234 4068
intro 4069
gen 4070
mp 115 234 4071
intro 4072
dne 4073
intro 4074
intro 4075
gen 4076
gen 4077
gen 4078
gen 4079
mp 129 3885 4080
intro 4081
= 112 20
imp 4083 83
all 4084
imp 4085 83
= 4011 20
spec 2118 11 234
+ 207 21
= 4089 0
= 4089 16
= 0 111
= 0 2121
refl 1400
law 4094
subst 4093 1400 96 234 4095
refl 96
law 4097
subst 4092 96 1400 4096 4098
+ 0 3929
+ 1400 0
+ 2121 8
= 0 4102
= 4102 0
+ 3929 0
+ 20 207
+ 4106 8
= 4107 0
+ 8 3290
spec 35 111 3934
+ 20 3903
= 4111 28
spec 3164 0 3165
refl 4012
law 4114
subst 4112 112 3290 4113 4115
+ 4106 0
+ 20 2116
= 4117 4118
spec 3968 111 3969
spec 4119 0 4120
subst 4108 4012 4109 4116 4121
subst 4108 4109 4100 4110 4122
= 4102 16
spec 3164 8 3165
refl 4101
law 4126
subst 4124 1400 3929 4125 4127
subst 4104 4105 4100 4123 4128
subst 4103 4101 4100 4129 4127
+ 111 16
+ 207 265
= 4132 0
+ 8 2121
= 4134 11
refl 3980
law 4136
subst 4135 1400 3929 4125 4137
spec 3267 0 3268
spec 3490 8 4139
subst 4133 3980 4100 4138 4140
= 4089 2116
refl 4011
law 4143
subst 4142 11 16 3715 4144
subst 4090 4131 4100 4141 4145
subst 4090 4100 4101 4130 4146
subst 4091 1400 96 4099 4147
subst 4090 97 20 3917 4148
mp 4087 4088 4149
intro 4150
mp 2120 234 4151
intro 4152
gen 4153
mp 100 234 4154
intro 4155
dne 4156
mp 4086 234 4157
intro 4158
gen 4159
mp 100 234 4160
intro 4161
dne 4162
intro 4163
intro 4164
gen 4165
gen 4166
gen 4167
mp 110 4082 4168
intro 4169
= 262 0
spec 90 1 234
subst 1268 8 0 234 766
mp 4171 4172 4173
intro 4174
intro 4175
gen 4176
gen 4177
mp 95 4170 4178
intro 4179
spec 84 0 234
mp 6 4181 3325
intro 4182
gen 4183
mp 87 4180 4184
intro 4185
* 188 8
= 4187 0
* 0 21
* 8 188
= 4190 0
* 0 20
+ 4192 64
* 8 96
* 8 20
+ 4194 4195
= 4196 0
+ 70 64
+ 3124 4195
= 4199 3126
spec 66 0 234
spec 65 8 4201
refl 4198
law 4203
subst 4200 64 59 4202 4204
+ 0 4195
= 4196 4206
spec 65 20 4201
refl 4193
law 4209
subst 4207 4192 70 4208 4210
subst 4197 4198 77 4205 4211
* 8 97
+ 4194 59
= 4213 4214
spec 74 0 234
spec 73 20 4216
spec 4215 8 4217
subst 4191 4193 77 4212 4218
* 188 0
* 0 188
= 4220 4221
spec 66 21 234
spec 4222 0 4223
subst 4188 4189 77 4219 4224
gen 4225
gen 4226
gen 4227
mp 81 4186 4228
intro 4229
* 20 3684
* 20 147
+ 69 4232
= 4231 4233
imp 72 4234
all 4235
* 8 2
* 8 1
+ 59 4238
= 4237 4239
ind 72
* 20 262
= 4242 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4246 4247
* 20 1
= 0 4249
mul0 8
law 4251
refl 4238
law 4253
subst 4250 4238 1 4252 4254
refl 4245
law 4256
subst 4248 1 4238 4255 4257
= 0 4246
add0 59
law 4260
subst 4259 4245 59 4261 4257
subst 4244 4245 4239 4258 4262
= 4242 70
refl 4237
law 4265
subst 4264 2 0 715 4266
subst 4243 59 4239 4263 4267
mp 4240 4241 4268
* 96 3698
= 4270 0
* 20 12
s 21
* 96 4273
= 4274 0
+ 68 20
* 96 21
+ 4277 96
= 4278 0
+ 71 20
* 96 20
+ 4281 3124
+ 4282 96
= 4283 0
+ 70 20
+ 69 4285
+ 3124 96
+ 4281 4287
+ 4281 0
= 4288 4289
* 96 9
= 0 4291
mulS 20 0
law 4293
refl 4232
law 4295
subst 4292 4232 4285 4294 4296
refl 4286
law 4298
subst 4290 4285 4232 4297 4299
+ 4282 0
+ 4281 3126
= 4301 4302
* 111 96
+ 4304 8
+ 4305 0
+ 4304 11
= 4306 4307
all 4308
spec 26 69 234
spec 4309 70 4310
spec 4303 20 4311
subst 4284 4286 4233 4300 4312
= 4278 3364
refl 4276
law 4315
subst 4314 68 71 234 4316
subst 4279 4280 4233 4313 4317
mulS 20 11
law 4319
subst 4275 4276 4233 4318 4320
* 96 0
= 4270 4322
addS 8 0
law 4324
refl 4231
law 4326
subst 4323 3684 12 4325 4327
subst 4271 4272 4233 4321 4328
intro 4329
gen 4330
mp 4236 4269 4331
gen 4332
gen 4333
mp 75 4230 4334
intro 4335
* 8 147
* 147 8
= 4337 4338
imp 65 4339
all 4340
* 0 1
= 4342 51
ind 65
= 4238 0
= 0 331
refl 51
law 4347
subst 4346 51 1 785 4348
mul0 0
law 4350
subst 4345 1 51 4349 4351
mp 4343 4344 4352
* 20 9
= 4354 0
+ 59 8
+ 69 20
= 4357 0
+ 64 8
* 9 20
= 0 4360
spec 62 0 234
spec 61 8 4362
refl 4338
law 4364
subst 4361 4338 4359 4363 4365
= 4357 45
refl 4356
law 4368
subst 4367 59 64 234 4369
subst 4358 4359 4338 4366 4370
mulS 8 0
law 4372
subst 4355 4356 4338 4371 4373
intro 4374
gen 4375
mp 4341 4353 4376
gen 4377
mp 67 4336 4378
intro 4379
* 9 147
+ 4337 147
= 4381 4382
imp 61 4383
all 4384
* 147 1
+ 4342 1
= 4386 4387
ind 61
* 9 1
= 4390 0
+ 4238 1
= 0 4392
add0 4342
law 4394
refl 4387
law 4396
subst 4393 4387 4342 4395 4397
= 0 4238
refl 4342
law 4400
subst 4399 4342 1 4351 4401
subst 916 4342 4387 4398 4402
mul0 147
law 4404
subst 4391 1 4387 4403 4405
mp 4388 4389 4406
* 130 9
= 4408 0
+ 58 9
* 130 8
+ 4411 130
= 4412 0
+ 60 9
+ 69 8
+ 4415 130
= 4416 0
+ 60 8
s 4418
+ 4415 20
s 4420
= 4421 0
+ 4356 0
s 4423
+ 4357 8
s 4425
= 4426 0
+ 4356 147
+ 4357 9
= 4429 3686
= 0 4354
refl 4337
law 4432
subst 4431 4337 4356 4373 4433
refl 4428
law 4435
subst 4430 4356 4337 4434 4436
= 0 4429
addS 4356 0
law 4439
subst 4438 4428 4424 4440 4436
subst 4427 4428 4382 4437 4441
= 4421 147
+ 4415 0
+ 4247 8
= 4444 4445
+ 4281 8
+ 4447 0
+ 4289 8
= 4448 4449
all 4450
spec 32 59 234
spec 4451 0 4452
spec 4446 8 4453
refl 4419
law 4455
subst 4443 4418 4423 4454 4456
subst 4422 4424 4382 4442 4457
addS 60 8
law 4459
subst 4417 4419 4382 4458 4460
= 4412 3690
refl 4410
law 4463
subst 4462 58 60 234 4464
subst 4413 4414 4382 4461 4465
mulS 9 0
law 4467
subst 4409 4410 4382 4466 4468
intro 4469
gen 4470
mp 4385 4407 4471
gen 4472
mp 63 4380 4473
intro 4474
* 54 147
= 4476 147
imp 56 4477
all 4478
* 54 1
= 4480 1
ind 56
mul0 54
law 4483
mp 4481 4482 4484
* 54 9
= 4486 0
+ 322 54
= 4488 0
s 1807
+ 322 1
s 4491
= 4492 0
s 55
s 322
= 4495 147
refl 4494
law 4497
subst 4496 55 0 234 4498
= 4492 147
add0 55
law 4501
refl 4490
law 4503
subst 4500 1807 55 4502 4504
subst 4493 4494 147 4499 4505
addS 55 1
law 4507
subst 4489 4490 147 4506 4508
mulS 54 0
law 4510
subst 4487 1690 147 4509 4511
intro 4512
gen 4513
mp 4479 4485 4514
mp 57 4475 4515
intro 4516
* 1 147
= 4518 1
imp 52 4519
all 4520
* 1 1
= 4522 1
ind 52
mul0 1
law 4525
mp 4523 4524 4526
* 1 9
= 4528 0
+ 331 1
= 4530 0
add0 51
law 4532
subst 4531 51 1 234 4533
mulS 1 0
law 4535
subst 4529 482 1 4534 4536
intro 4537
gen 4538
mp 4521 4527 4539
mp 53 4517 4540
intro 4541
= 97 28
= 96 20
imp 4543 4544
= 112 11
imp 4546 1307
all 4547
spec 43 20 234
spec 4548 8 4549
spec 4545 0 4550
= 119 0
= 3793 0
spec 17 8 3339
subst 4553 16 11 4554 234
subst 4552 45 11 4555 3836
mp 39 4551 4556
intro 4557
gen 4558
gen 4559
gen 4560
mp 50 4542 4561
intro 4562
+ 20 147
= 4564 3684
imp 4565 40
imp 41 4566
all 4567
= 262 2
imp 4569 88
ind 41
subst 1268 2 0 715 234
subst 187 262 0 4572 3705
intro 4573
mp 4570 4571 4574
= 3788 12
inj 28 11
law 4577
+ 96 9
= 4579 0
subst 4580 3684 12 4325 234
= 0 4579
addS 20 0
law 4583
refl 4564
law 4585
subst 4582 4564 3788 4584 4586
subst 3791 4564 12 4581 4587
mp 4576 4578 4588
mp 39 234 4589
intro 4590
intro 4591
gen 4592
mp 4568 4575 4593
gen 4594
gen 4595
mp 44 4563 4596
intro 4597
+ 96 21
= 4599 0
+ 188 8
= 4601 0
+ 20 97
= 1339 4603
spec 3968 20 3969
spec 4604 0 4605
= 4601 16
spec 3804 8 3805
refl 22
law 4609
subst 4607 21 265 4608 4610
subst 4602 1334 34 4606 4611
= 0 4601
+ 96 28
= 1399 4614
= 4101 4011
all 4616
spec 26 20 234
spec 4617 8 4618
spec 4615 0 4619
subst 4613 22 23 4620 4610
subst 4600 22 34 4612 4621
gen 4622
gen 4623
gen 4624
mp 38 4598 4625
intro 4626
+ 20 16
+ 119 20
= 0 4629
spec 4617 0 4618
spec 3967 8 4631
refl 29
law 4633
subst 4630 29 4628 4632 4634
= 4599 97
refl 23
law 4637
subst 4636 11 16 3715 4638
subst 4600 4628 29 4635 4639
subst 4602 23 29 4640 4620
gen 4641
gen 4642
gen 4643
mp 33 4627 4644
intro 4645
+ 21 147
+ 20 3684
= 4647 4648
imp 24 4649
all 4650
+ 11 1
+ 8 2
= 4652 4653
ind 24
+ 21 1
= 4656 0
= 21 28
= 0 262
refl 2
law 4660
subst 4659 2 0 715 4661
refl 11
law 4663
subst 4658 0 2 4662 4664
add0 11
law 4666
subst 4657 11 4653 4665 4667
mp 4654 4655 4668
+ 188 9
= 4670 0
s 22
s 4601
= 4673 0
s 23
s 4599
= 4676 0
+ 20 12
+ 96 4273
= 4679 97
= 0 3698
subst 4681 3684 12 4325 3757
refl 4678
law 4683
subst 4680 12 3684 4682 4684
= 0 4679
addS 20 11
law 4687
subst 4686 4678 4675 4688 4684
subst 4677 4678 4648 4685 4689
= 4673 147
refl 4672
law 4692
subst 4691 22 23 234 4693
subst 4674 4675 4648 4690 4694
addS 21 0
law 4696
subst 4671 4672 4648 4695 4697
intro 4698
gen 4699
mp 4651 4669 4700
gen 4701
gen 4702
mp 27 4646 4703
intro 4704
+ 147 8
= 3684 4706
imp 17 4707
all 4708
= 2 5
ind 17
= 0 759
refl 5
law 4713
subst 4712 5 0 3325 4714
subst 4171 0 5 4715 715
mp 4710 4711 4716
= 4273 0
s 16
+ 9 20
= 0 4720
spec 14 0 234
spec 13 8 4722
refl 4706
law 4724
subst 4721 4706 4719 4723 4725
= 4273 147
refl 12
law 4728
subst 4727 11 16 234 4729
subst 4718 4719 4706 4726 4730
subst 3699 12 4706 4731 4325
intro 4732
gen 4733
mp 4709 4717 4734
gen 4735
mp 19 4705 4736
intro 4737
+ 9 147
s 3684
= 4739 4740
imp 13 4741
all 4742
+ 147 1
= 4744 3343
ind 13
+ 9 1
= 4747 0
subst 3653 0 2 4662 1502
add0 147
law 4750
subst 4748 147 3343 4749 4751
mp 4745 4746 4752
+ 130 9
= 4754 0
s 10
s 3700
= 4757 0
s 12
s 4273
= 4760 147
refl 4759
law 4762
subst 4761 12 3684 4682 4763
= 4757 147
refl 4756
law 4766
subst 4765 10 12 234 4767
subst 4758 4759 4740 4764 4768
addS 9 0
law 4770
subst 4755 4756 4740 4769 4771
intro 4772
gen 4773
mp 4743 4753 4774
gen 4775
mp 15 4738 4776
intro 4777
+ 1 147
= 4779 147
imp 6 4780
all 4781
ind 6
mp 481 4783 721
+ 1 9
= 4785 0
s 5
= 1602 147
refl 4787
law 4789
subst 4788 5 0 234 4790
addS 1 0
law 4792
subst 4786 4787 147 4791 4793
intro 4794
gen 4795
mp 4782 4784 4796
mp 7 4778 4797
intro 4798
gen 715
mp 4 4799 4800"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → ((n2 + (Nat.succ 0)) = n1)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → ((n2 + (Nat.succ 0)) = n1)))))))) :=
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
