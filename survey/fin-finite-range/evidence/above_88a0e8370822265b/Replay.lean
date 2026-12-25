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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n3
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
+ 19 2
= 25 4
imp 26 6
all 27
imp 28 6
v n2
= 2 30
imp 29 31
= 14 11
imp 33 6
all 34
imp 35 6
s 30
= 2 37
imp 36 38
imp 39 6
imp 32 40
imp 41 6
+ 30 2
= 43 10
imp 44 6
all 45
imp 46 6
+ 0 2
= 48 11
imp 49 6
all 50
imp 51 6
imp 47 52
imp 52 47
imp 54 6
imp 53 55
imp 56 6
imp 42 57
imp 24 58
all 59
all 60
all 61
all 62
all 63"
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
imp 116 92
imp 92 116
hyp
s 111
+ 227 0
= 228 203
imp 229 83
all 230
imp 231 83
= 8 96
imp 232 233
+ 203 0
= 235 111
imp 236 83
all 237
imp 238 83
s 96
= 8 240
imp 239 241
+ 240 0
= 243 203
imp 244 83
all 245
imp 246 83
= 0 20
imp 247 248
= 235 96
imp 250 83
all 251
imp 252 83
= 0 130
imp 253 254
imp 232 83
imp 247 83
= 243 111
imp 258 83
all 259
imp 260 83
imp 261 83
= 228 8
imp 263 83
all 264
imp 265 83
imp 266 83
= 11 111
imp 268 83
all 269
imp 270 83
imp 267 271
spec 180 20 226
spec 272 96 273
+ 8 20
+ 275 240
+ 276 111
s 277
+ 278 0
= 279 277
imp 280 83
all 281
imp 282 83
+ 16 130
+ 284 96
spec 143 285 226
+ 20 227
+ 287 8
+ 288 240
+ 289 0
= 290 277
imp 291 83
all 292
imp 293 83
= 279 289
imp 295 83
all 296
imp 297 83
+ 20 96
+ 299 227
+ 300 203
s 301
+ 302 0
s 203
+ 96 304
+ 305 20
+ 306 227
= 303 307
imp 308 83
all 309
imp 310 83
+ 307 0
= 312 8
imp 313 83
all 314
imp 315 83
= 303 8
imp 317 83
all 318
imp 319 83
imp 316 320
imp 311 321
+ 96 111
+ 323 304
+ 324 202
s 325
+ 326 0
= 327 20
imp 328 83
all 329
imp 330 83
= 327 8
imp 332 83
all 333
imp 334 83
imp 92 335
imp 331 336
all 337
+ 8 240
+ 339 0
+ 340 130
s 285
spec 109 342 226
spec 338 341 343
spec 322 285 344
+ 342 1
= 346 341
spec 296 1 226
+ 278 1
= 349 0
* 54 8
* 54 20
* 54 96
* 1 111
s 54
+ 354 355
+ 353 356
+ 352 357
+ 351 358
+ 55 359
= 0 289
= 289 0
+ 354 54
+ 353 363
+ 195 364
+ 351 365
+ 55 366
* 1 8
* 1 96
+ 369 363
+ 352 370
+ 368 371
+ 51 372
+ 367 373
+ 366 372
= 375 359
+ 54 1
= 377 54
* 54 111
* 1 203
+ 380 54
+ 379 381
+ 369 382
+ 352 383
+ 354 381
+ 353 385
+ 195 386
+ 384 387
+ 380 355
+ 379 389
+ 353 390
+ 352 391
= 388 392
+ 55 384
+ 51 387
+ 394 395
+ 55 392
= 396 397
imp 393 398
imp 378 399
* 54 203
* 1 202
+ 402 54
+ 401 403
+ 354 404
+ 353 405
+ 380 403
+ 379 407
+ 369 408
+ 406 409
= 410 8
+ 55 406
+ 51 409
+ 412 413
+ 55 8
= 414 415
imp 411 416
imp 378 417
all 418
= 377 20
* 54 202
v n7
* 1 422
+ 423 54
+ 421 424
+ 380 425
+ 379 426
+ 402 424
+ 401 428
+ 354 429
+ 427 430
= 431 8
+ 55 427
+ 51 430
+ 433 434
= 435 213
imp 432 436
imp 420 437
all 438
all 439
* 54 422
v n8
* 1 442
+ 443 54
+ 441 444
+ 402 445
+ 401 446
+ 447 96
= 448 8
+ 55 447
+ 51 96
+ 450 451
= 452 213
imp 449 453
imp 420 454
all 455
all 456
all 457
+ 55 111
+ 459 451
= 460 213
imp 207 461
imp 420 462
all 463
all 464
all 465
all 466
+ 54 203
= 468 20
+ 459 211
= 470 213
imp 207 471
imp 469 472
all 473
all 474
all 475
all 476
all 477
spec 222 54 226
spec 478 1 479
spec 467 366 480
spec 458 372 481
spec 440 54 482
spec 419 359 483
spec 400 0 484
spec 3 54 226
mp 378 485 486
+ 365 371
= 488 358
+ 383 386
= 490 391
+ 55 383
+ 51 386
+ 492 493
+ 55 391
= 494 495
imp 491 496
imp 378 497
+ 405 408
= 499 8
+ 55 405
+ 51 408
+ 501 502
= 503 415
imp 500 504
imp 378 505
all 506
+ 426 429
= 508 8
+ 55 426
+ 51 429
+ 510 511
= 512 213
imp 509 513
imp 420 514
all 515
all 516
+ 446 96
= 518 8
+ 55 446
+ 520 451
= 521 213
imp 519 522
imp 420 523
all 524
all 525
all 526
spec 467 365 480
spec 527 371 528
spec 517 54 529
spec 507 358 530
spec 498 8 531
mp 378 532 486
+ 364 370
= 534 357
+ 1 54
= 536 54
+ 382 385
= 538 390
+ 51 382
+ 55 385
+ 540 541
+ 55 390
= 542 543
imp 539 544
imp 537 545
+ 404 407
= 547 8
+ 51 404
+ 55 407
+ 549 550
= 551 415
imp 548 552
imp 537 553
all 554
= 536 20
+ 425 428
= 557 8
+ 51 425
+ 55 428
+ 559 560
= 561 213
imp 558 562
imp 556 563
all 564
all 565
+ 445 96
= 567 8
+ 51 445
+ 55 96
+ 569 570
= 571 213
imp 568 572
imp 556 573
all 574
all 575
all 576
+ 51 111
+ 578 570
= 579 213
imp 207 580
imp 556 581
all 582
all 583
all 584
all 585
+ 1 203
= 587 20
+ 578 211
= 589 213
imp 207 590
imp 588 591
all 592
all 593
all 594
all 595
all 596
spec 222 1 226
spec 597 54 598
spec 586 364 599
spec 577 370 600
spec 566 54 601
spec 555 357 602
spec 546 20 603
spec 6 54 226
mp 537 604 605
+ 363 363
= 607 356
+ 381 381
= 609 389
+ 55 381
+ 51 381
+ 611 612
+ 55 389
= 613 614
imp 610 615
imp 378 616
+ 403 403
= 618 8
+ 55 403
+ 51 403
+ 620 621
= 622 415
imp 619 623
imp 378 624
all 625
+ 424 424
= 627 8
+ 55 424
+ 51 424
+ 629 630
= 631 213
imp 628 632
imp 420 633
all 634
all 635
+ 444 96
= 637 8
+ 55 444
+ 639 451
= 640 213
imp 638 641
imp 420 642
all 643
all 644
all 645
spec 467 363 480
spec 646 363 647
spec 636 54 648
spec 626 356 649
spec 617 96 650
mp 378 651 486
+ 54 54
= 653 355
+ 1 1
= 655 1
+ 51 54
+ 657 657
+ 51 355
= 658 659
imp 654 660
imp 656 661
= 653 8
+ 51 8
= 658 664
imp 663 665
imp 656 666
all 667
= 655 20
= 658 213
imp 663 670
imp 669 671
all 672
all 673
+ 54 96
= 675 8
+ 657 451
= 677 213
imp 676 678
imp 669 679
all 680
all 681
all 682
+ 578 451
= 684 213
imp 207 685
imp 669 686
all 687
all 688
all 689
all 690
spec 597 1 598
spec 691 54 692
spec 683 54 693
spec 674 1 694
spec 668 355 695
spec 662 111 696
spec 3 1 226
mp 656 697 698
= 653 0
s 377
= 701 147
refl 701
law 703
subst 702 377 54 486 704
addS 54 1
law 706
subst 700 701 355 705 707
mp 654 699 708
mp 608 652 709
mp 535 606 710
mp 489 533 711
mp 376 487 712
= 130 373
= 340 367
+ 351 384
= 288 716
= 240 0
+ 716 0
= 289 719
imp 718 720
imp 717 721
= 306 8
= 227 0
= 307 11
imp 724 725
imp 723 726
all 727
s 202
+ 111 729
+ 730 96
= 731 8
+ 731 20
= 733 11
imp 183 734
imp 732 735
all 736
all 737
spec 190 340 226
spec 738 130 739
spec 728 367 740
spec 722 373 741
= 288 0
+ 51 366
+ 354 1
+ 369 745
+ 195 746
+ 368 747
+ 55 748
+ 744 749
+ 366 748
= 751 366
+ 380 1
+ 354 753
+ 369 754
+ 195 755
+ 384 756
= 757 384
+ 51 384
+ 55 756
+ 759 760
= 761 394
imp 758 762
imp 537 763
+ 402 1
+ 380 765
+ 354 766
+ 369 767
+ 406 768
= 769 8
+ 51 406
+ 55 768
+ 771 772
= 773 415
imp 770 774
imp 537 775
all 776
+ 423 1
+ 402 778
+ 380 779
+ 354 780
+ 427 781
= 782 8
+ 51 427
+ 55 781
+ 784 785
= 786 213
imp 783 787
imp 556 788
all 789
all 790
+ 51 447
+ 792 570
= 793 213
imp 449 794
imp 556 795
all 796
all 797
all 798
spec 586 366 599
spec 799 748 800
spec 791 54 801
spec 777 366 802
spec 764 0 803
mp 537 804 605
+ 365 747
= 806 365
+ 383 755
= 808 383
+ 51 755
+ 492 810
= 811 492
imp 809 812
imp 378 813
+ 405 767
= 815 8
+ 51 767
+ 501 817
= 818 415
imp 816 819
imp 378 820
all 821
+ 426 780
= 823 8
+ 51 780
+ 510 825
= 826 213
imp 824 827
imp 420 828
all 829
all 830
spec 527 747 528
spec 831 54 832
spec 822 365 833
spec 814 8 834
mp 378 835 486
+ 364 746
= 837 364
+ 382 754
= 839 382
+ 51 754
+ 540 841
= 842 540
imp 840 843
imp 656 844
+ 404 766
= 846 8
+ 51 766
+ 549 848
= 849 664
imp 847 850
imp 656 851
all 852
+ 425 779
= 854 8
+ 51 779
+ 559 856
= 857 213
imp 855 858
imp 669 859
all 860
all 861
+ 569 451
= 863 213
imp 568 864
imp 669 865
all 866
all 867
all 868
spec 691 364 692
spec 869 746 870
spec 862 1 871
spec 853 364 872
spec 845 20 873
mp 656 874 698
+ 363 745
= 876 363
+ 381 753
= 878 381
+ 51 753
+ 611 880
= 881 611
imp 879 882
imp 378 883
+ 403 765
= 885 8
+ 51 765
+ 620 887
= 888 415
imp 886 889
imp 378 890
all 891
+ 424 778
= 893 8
+ 51 778
+ 629 895
= 896 213
imp 894 897
imp 420 898
all 899
all 900
spec 646 745 647
spec 901 54 902
spec 892 363 903
spec 884 96 904
mp 378 905 486
+ 51 1
+ 657 907
= 908 657
imp 378 909
imp 656 910
= 377 8
= 908 664
imp 912 913
imp 656 914
all 915
= 908 213
imp 912 917
imp 669 918
all 919
all 920
spec 683 1 693
spec 921 1 922
spec 916 54 923
spec 911 111 924
mp 656 925 698
mp 378 926 486
mp 877 906 927
mp 838 875 928
mp 807 836 929
mp 752 805 930
= 0 749
= 339 744
+ 368 384
= 287 934
+ 934 0
= 288 936
imp 88 937
imp 935 938
= 305 8
= 306 11
imp 183 941
imp 940 942
all 943
= 730 8
+ 730 20
= 946 11
imp 183 947
imp 945 948
all 949
all 950
spec 190 339 226
spec 951 0 952
spec 944 744 953
spec 939 749 954
= 287 0
+ 351 747
+ 51 957
+ 368 365
+ 51 959
+ 958 960
+ 957 959
= 962 366
+ 352 755
+ 195 383
+ 964 965
= 966 384
+ 51 964
+ 51 965
+ 968 969
= 970 759
imp 967 971
imp 656 972
+ 353 767
+ 369 405
+ 974 975
= 976 8
+ 51 974
+ 51 975
+ 978 979
= 980 664
imp 977 981
imp 656 982
all 983
+ 379 780
+ 354 426
+ 985 986
= 987 8
+ 51 985
+ 51 986
+ 989 990
= 991 213
imp 988 992
imp 669 993
all 994
all 995
+ 443 1
+ 423 997
+ 402 998
+ 401 999
+ 1000 96
= 1001 8
+ 51 1000
+ 1003 451
= 1004 213
imp 1002 1005
imp 669 1006
all 1007
all 1008
all 1009
spec 691 957 692
spec 1010 959 1011
spec 996 1 1012
spec 984 366 1013
spec 973 0 1014
mp 656 1015 698
+ 747 365
= 1017 365
+ 755 383
= 1019 383
+ 55 755
+ 51 383
+ 1021 1022
= 1023 492
imp 1020 1024
imp 378 1025
+ 767 405
= 1027 8
+ 55 767
+ 51 405
+ 1029 1030
= 1031 415
imp 1028 1032
imp 378 1033
all 1034
+ 780 426
= 1036 8
+ 55 780
+ 51 426
+ 1038 1039
= 1040 213
imp 1037 1041
imp 420 1042
all 1043
all 1044
+ 999 96
= 1046 8
+ 55 999
+ 1048 451
= 1049 213
imp 1047 1050
imp 420 1051
all 1052
all 1053
all 1054
spec 467 747 480
spec 1055 365 1056
spec 1045 54 1057
spec 1035 365 1058
spec 1026 8 1059
mp 378 1060 486
+ 746 364
= 1062 364
+ 754 382
= 1064 382
+ 841 540
= 1066 540
imp 1065 1067
imp 656 1068
+ 766 404
= 1070 8
+ 848 549
= 1072 664
imp 1071 1073
imp 656 1074
all 1075
+ 779 425
= 1077 8
+ 856 559
= 1079 213
imp 1078 1080
imp 669 1081
all 1082
all 1083
+ 998 96
= 1085 8
+ 51 998
+ 1087 451
= 1088 213
imp 1086 1089
imp 669 1090
all 1091
all 1092
all 1093
spec 691 746 692
spec 1094 364 1095
spec 1084 1 1096
spec 1076 364 1097
spec 1069 20 1098
mp 656 1099 698
+ 745 363
= 1101 363
+ 753 381
= 1103 381
+ 880 611
= 1105 611
imp 1104 1106
imp 537 1107
+ 765 403
= 1109 8
+ 887 620
= 1111 415
imp 1110 1112
imp 537 1113
all 1114
+ 778 424
= 1116 8
+ 895 629
= 1118 213
imp 1117 1119
imp 556 1120
all 1121
all 1122
+ 997 96
= 1124 8
+ 51 997
+ 1126 570
= 1127 213
imp 1125 1128
imp 556 1129
all 1130
all 1131
all 1132
spec 586 745 599
spec 1133 363 1134
spec 1123 54 1135
spec 1115 363 1136
spec 1108 96 1137
mp 537 1138 605
+ 907 657
= 1140 657
imp 537 1141
imp 656 1142
= 536 8
= 1140 664
imp 1144 1145
imp 656 1146
all 1147
= 1140 213
imp 1144 1149
imp 669 1150
all 1151
all 1152
+ 1 96
= 1154 8
+ 907 451
= 1156 213
imp 1155 1157
imp 669 1158
all 1159
all 1160
all 1161
spec 691 1 692
spec 1162 54 1163
spec 1153 1 1164
spec 1148 54 1165
spec 1143 111 1166
mp 656 1167 698
mp 537 1168 605
mp 1102 1139 1169
mp 1063 1100 1170
mp 1018 1061 1171
mp 963 1016 1172
= 240 960
= 8 958
+ 368 964
= 20 1176
+ 1176 0
= 287 1178
imp 724 1179
imp 1177 1180
= 304 0
= 305 11
imp 1182 1183
imp 182 1184
all 1185
= 111 8
= 117 11
imp 183 1188
imp 1187 1189
all 1190
all 1191
spec 190 8 226
spec 1192 240 1193
spec 1186 958 1194
spec 1181 960 1195
= 0 1176
= 1176 0
+ 1 8
spec 6 8 226
+ 1 957
+ 1 964
= 1202 5
= 964 0
+ 8 1
add0 8
law 1206
+ 8 747
+ 20 755
= 1209 28
= 755 0
add0 1
law 1212
+ 1 746
+ 1 754
= 1215 5
= 754 0
+ 1 745
+ 1 753
= 1219 5
= 753 0
= 753 2
spec 52 111 226
refl 745
law 1224
subst 1222 354 1 1223 1225
subst 1221 655 1 1213 1226
refl 1218
law 1228
subst 1220 745 1 1227 1229
+ 0 753
= 754 1231
spec 52 96 226
refl 746
law 1234
subst 1232 369 1 1233 1235
subst 1217 1218 655 1230 1236
subst 1217 655 1 1213 1237
refl 1214
law 1239
subst 1216 746 1 1238 1240
+ 0 754
= 755 1242
spec 52 20 226
refl 747
law 1245
subst 1243 195 1 1244 1246
subst 1211 1214 655 1241 1247
subst 1211 655 1 1213 1248
refl 1208
law 1250
subst 1210 747 1 1249 1251
+ 0 755
= 964 1253
spec 56 8 226
refl 957
law 1256
subst 1254 351 8 1255 1257
subst 1204 1208 1205 1252 1258
subst 1204 1205 8 1207 1259
refl 1201
law 1261
subst 1203 957 8 1260 1262
+ 0 964
= 1176 1264
spec 52 0 226
refl 958
law 1267
subst 1265 51 1 1266 1268
subst 1198 1201 1199 1263 1269
subst 1198 1199 8 1200 1270
subst 1197 958 8 1271 1268
mp 1175 1196 1272
+ 54 111
= 1274 0
+ 195 370
+ 368 1276
+ 51 1277
+ 353 745
+ 195 1279
+ 368 1280
+ 51 1281
+ 1278 1282
+ 1277 1281
= 1284 959
+ 369 385
+ 195 1286
+ 379 753
+ 369 1288
+ 195 1289
+ 1287 1290
= 1291 965
+ 51 1287
+ 51 1290
+ 1293 1294
= 1295 969
imp 1292 1296
imp 656 1297
+ 354 407
+ 369 1299
+ 401 765
+ 354 1301
+ 369 1302
+ 1300 1303
= 1304 8
+ 51 1300
+ 51 1303
+ 1306 1307
= 1308 664
imp 1305 1309
imp 656 1310
all 1311
+ 380 428
+ 354 1313
+ 421 778
+ 380 1315
+ 354 1316
+ 1314 1317
= 1318 8
+ 51 1314
+ 51 1317
+ 1320 1321
= 1322 213
imp 1319 1323
imp 669 1324
all 1325
all 1326
+ 423 444
+ 402 1328
+ 380 1329
+ 1330 96
= 1331 8
+ 51 1330
+ 1333 451
= 1334 213
imp 1332 1335
imp 669 1336
all 1337
all 1338
all 1339
spec 691 1277 692
spec 1340 1281 1341
spec 1327 1 1342
spec 1312 959 1343
spec 1298 0 1344
mp 656 1345 698
+ 1276 1280
= 1347 365
+ 1286 1289
= 1349 383
+ 51 1286
+ 51 1289
+ 1351 1352
= 1353 1022
imp 1350 1354
imp 656 1355
+ 1299 1302
= 1357 8
+ 51 1299
+ 51 1302
+ 1359 1360
= 1361 664
imp 1358 1362
imp 656 1363
all 1364
+ 1313 1316
= 1366 8
+ 51 1313
+ 51 1316
+ 1368 1369
= 1370 213
imp 1367 1371
imp 669 1372
all 1373
all 1374
+ 1329 96
= 1376 8
+ 51 1329
+ 1378 451
= 1379 213
imp 1377 1380
imp 669 1381
all 1382
all 1383
all 1384
spec 691 1276 692
spec 1385 1280 1386
spec 1375 1 1387
spec 1365 365 1388
spec 1356 8 1389
mp 656 1390 698
+ 370 1279
= 1392 364
+ 385 1288
= 1394 382
+ 51 385
+ 51 1288
+ 1396 1397
= 1398 540
imp 1395 1399
imp 656 1400
+ 407 1301
= 1402 8
+ 51 407
+ 51 1301
+ 1404 1405
= 1406 664
imp 1403 1407
imp 656 1408
all 1409
+ 428 1315
= 1411 8
+ 51 428
+ 51 1315
+ 1413 1414
= 1415 213
imp 1412 1416
imp 669 1417
all 1418
all 1419
+ 1328 96
= 1421 8
+ 51 1328
+ 1423 451
= 1424 213
imp 1422 1425
imp 669 1426
all 1427
all 1428
all 1429
spec 691 370 692
spec 1430 1279 1431
spec 1420 1 1432
spec 1410 364 1433
spec 1401 20 1434
mp 656 1435 698
+ 55 753
+ 612 1437
= 1438 611
imp 879 1439
imp 537 1440
+ 55 765
+ 621 1442
= 1443 415
imp 886 1444
imp 537 1445
all 1446
+ 55 778
+ 630 1448
= 1449 213
imp 894 1450
imp 556 1451
all 1452
all 1453
+ 51 444
+ 1455 570
= 1456 213
imp 638 1457
imp 556 1458
all 1459
all 1460
all 1461
spec 586 363 599
spec 1462 745 1463
spec 1454 54 1464
spec 1447 363 1465
spec 1441 96 1466
mp 537 1467 605
mp 877 1468 927
mp 1393 1436 1469
mp 1348 1391 1470
mp 1285 1346 1471
= 96 1282
= 54 1278
+ 368 1287
= 54 1475
= 111 0
+ 1475 0
= 1274 1478
imp 1477 1479
imp 1476 1480
= 54 8
= 203 0
= 468 11
imp 1483 1484
imp 1482 1485
all 1486
+ 54 20
= 1488 11
imp 183 1489
imp 1482 1490
all 1491
all 1492
spec 190 54 226
spec 1493 96 1494
spec 1487 1278 1495
spec 1481 1282 1496
= 54 1277
= 54 0
+ 368 0
= 54 1500
imp 1499 1501
spec 200 0 226
spec 199 54 1503
spec 1502 1277 1504
= 54 1276
= 54 196
imp 1499 1507
+ 369 0
= 8 1509
imp 88 1510
all 1511
spec 200 8 226
spec 1512 54 1513
spec 1508 1276 1514
= 54 370
= 54 1509
imp 1499 1517
+ 354 0
= 8 1519
imp 88 1520
all 1521
spec 200 20 226
spec 1522 54 1523
spec 1518 370 1524
= 54 363
= 54 1519
imp 1499 1527
+ 380 0
= 8 1529
imp 88 1530
all 1531
spec 200 96 226
spec 1532 54 1533
spec 1528 363 1534
= 54 54
= 54 1529
imp 1499 1537
+ 402 0
= 8 1539
imp 88 1540
all 1541
spec 200 111 226
spec 1542 54 1543
spec 1538 54 1544
refl 54
law 1546
mp 1536 1545 1547
mp 1526 1535 1548
mp 1516 1525 1549
mp 1506 1515 1550
mp 1498 1505 1551
mp 1474 1497 1552
+ 368 1290
= 0 1554
= 1554 0
spec 6 96 226
+ 1 1281
+ 1 1290
= 1559 5
= 1290 0
+ 1 1280
+ 1 1289
= 1563 5
= 1289 0
+ 1 1279
+ 1 1288
= 1567 5
= 1288 0
+ 96 1
add0 96
law 1571
+ 96 745
+ 111 753
= 1574 112
refl 1573
law 1576
subst 1575 745 1 1227 1577
= 1288 1231
spec 56 96 226
refl 1279
law 1581
subst 1579 353 96 1580 1582
subst 1569 1573 1570 1578 1583
subst 1569 1570 96 1572 1584
refl 1566
law 1586
subst 1568 1279 96 1585 1587
+ 0 1288
= 1289 1589
refl 1280
law 1591
subst 1590 195 1 1244 1592
subst 1565 1566 1154 1588 1593
subst 1565 1154 96 1557 1594
refl 1562
law 1596
subst 1564 1280 96 1595 1597
+ 0 1289
= 1290 1599
spec 52 8 226
refl 1281
law 1602
subst 1600 368 1 1601 1603
subst 1561 1562 1154 1598 1604
subst 1561 1154 96 1557 1605
refl 1558
law 1607
subst 1560 1281 96 1606 1608
+ 0 1290
= 1554 1610
refl 1282
law 1612
subst 1611 51 1 1266 1613
subst 1556 1558 1154 1609 1614
subst 1556 1154 96 1557 1615
subst 1555 1282 96 1616 1613
mp 1473 1553 1617
subst 1275 1283 960 1472 1618
spec 193 96 226
subst 724 675 960 1619 1620
mp 1174 1273 1621
subst 956 961 744 1173 1622
mp 933 955 1623
+ 351 756
= 0 1625
= 1625 0
add0 0
law 1628
+ 0 748
+ 8 756
= 1631 11
= 756 0
+ 1 747
+ 1 755
= 1635 5
refl 1634
law 1637
subst 1636 747 1 1249 1638
= 756 1253
refl 748
law 1641
subst 1640 368 1 1601 1642
subst 1633 1634 655 1639 1643
subst 1633 655 1 1213 1644
refl 1630
law 1646
subst 1632 748 1 1645 1647
+ 0 756
= 1625 1649
spec 56 0 226
refl 749
law 1652
subst 1650 55 0 1651 1653
subst 1627 1630 2 1648 1654
subst 1627 2 0 1629 1655
subst 1626 749 0 1656 1653
mp 932 1624 1657
subst 743 750 367 931 1658
mp 715 742 1659
= 675 0
+ 352 746
+ 368 1662
+ 51 1663
+ 1278 1664
+ 1277 1663
= 1666 372
+ 353 754
+ 195 1668
+ 1287 1669
= 1670 387
+ 51 1669
+ 1293 1672
= 1673 395
imp 1671 1674
imp 656 1675
+ 379 766
+ 369 1677
+ 1300 1678
= 1679 8
+ 51 1678
+ 1306 1681
= 1682 664
imp 1680 1683
imp 656 1684
all 1685
+ 401 779
+ 354 1687
+ 1314 1688
= 1689 8
+ 51 1688
+ 1320 1691
= 1692 213
imp 1690 1693
imp 669 1694
all 1695
all 1696
spec 1340 1663 1341
spec 1697 1 1698
spec 1686 372 1699
spec 1676 0 1700
mp 656 1701 698
+ 1276 1662
= 1703 371
+ 1286 1668
= 1705 386
+ 51 1668
+ 1351 1707
= 1708 493
imp 1706 1709
imp 656 1710
+ 1299 1677
= 1712 8
+ 51 1677
+ 1359 1714
= 1715 664
imp 1713 1716
imp 656 1717
all 1718
+ 1313 1687
= 1720 8
+ 51 1687
+ 1368 1722
= 1723 213
imp 1721 1724
imp 669 1725
all 1726
all 1727
spec 1385 1662 1386
spec 1728 1 1729
spec 1719 371 1730
spec 1711 8 1731
mp 656 1732 698
+ 370 746
= 1734 370
+ 385 754
= 1736 385
+ 55 754
+ 1396 1738
= 1739 541
imp 1737 1740
imp 537 1741
+ 407 766
= 1743 8
+ 55 766
+ 1404 1745
= 1746 415
imp 1744 1747
imp 537 1748
all 1749
+ 428 779
= 1751 8
+ 55 779
+ 1413 1753
= 1754 213
imp 1752 1755
imp 556 1756
all 1757
all 1758
+ 1423 570
= 1760 213
imp 1422 1761
imp 556 1762
all 1763
all 1764
all 1765
spec 586 370 599
spec 1766 746 1767
spec 1759 54 1768
spec 1750 370 1769
spec 1742 20 1770
mp 537 1771 605
+ 612 880
= 1773 612
imp 879 1774
imp 656 1775
+ 621 887
= 1777 664
imp 886 1778
imp 656 1779
all 1780
+ 630 895
= 1782 213
imp 894 1783
imp 669 1784
all 1785
all 1786
+ 1455 451
= 1788 213
imp 638 1789
imp 669 1790
all 1791
all 1792
all 1793
spec 691 363 692
spec 1794 745 1795
spec 1787 1 1796
spec 1781 363 1797
spec 1776 96 1798
mp 656 1799 698
mp 877 1800 927
mp 1735 1772 1801
mp 1704 1733 1802
mp 1667 1702 1803
= 20 1664
= 96 0
= 675 1478
imp 1806 1807
imp 1476 1808
= 1274 11
imp 1477 1810
imp 1482 1811
all 1812
spec 1493 20 1494
spec 1813 1278 1814
spec 1809 1664 1815
mp 1474 1816 1552
+ 368 1669
= 0 1818
= 1818 0
+ 1 20
spec 6 20 226
+ 1 1663
+ 1 1669
= 1824 5
= 1669 0
+ 1 1662
+ 1 1668
= 1828 5
= 1668 0
+ 20 1
add0 20
law 1832
+ 20 746
+ 96 754
= 1835 97
refl 1834
law 1837
subst 1836 746 1 1238 1838
= 1668 1242
spec 56 20 226
refl 1662
law 1842
subst 1840 352 20 1841 1843
subst 1830 1834 1831 1839 1844
subst 1830 1831 20 1833 1845
refl 1827
law 1847
subst 1829 1662 20 1846 1848
+ 0 1668
= 1669 1850
refl 1663
law 1852
subst 1851 368 1 1601 1853
subst 1826 1827 1821 1849 1854
subst 1826 1821 20 1822 1855
refl 1823
law 1857
subst 1825 1663 20 1856 1858
+ 0 1669
= 1818 1860
refl 1664
law 1862
subst 1861 51 1 1266 1863
subst 1820 1823 1821 1859 1864
subst 1820 1821 20 1822 1865
subst 1819 1664 20 1866 1863
mp 1805 1817 1867
subst 1661 1665 373 1804 1868
spec 193 20 226
subst 718 1488 373 1869 1870
mp 714 1660 1871
subst 362 374 360 713 1872
refl 341
law 1874
subst 361 341 360 1873 1875
+ 51 748
+ 360 1877
+ 359 748
= 1879 359
+ 392 756
= 1881 392
+ 51 756
+ 397 1883
= 1884 397
imp 1882 1885
imp 378 1886
+ 402 355
+ 401 1888
+ 379 1889
+ 353 1890
+ 1891 768
= 1892 8
+ 55 1891
+ 51 768
+ 1894 1895
= 1896 415
imp 1893 1897
imp 378 1898
all 1899
+ 423 355
+ 421 1901
+ 401 1902
+ 379 1903
+ 1904 781
= 1905 8
+ 55 1904
+ 51 781
+ 1907 1908
= 1909 213
imp 1906 1910
imp 420 1911
all 1912
all 1913
+ 443 355
+ 441 1915
+ 421 1916
+ 401 1917
+ 1918 96
= 1919 8
+ 55 1918
+ 1921 451
= 1922 213
imp 1920 1923
imp 420 1924
all 1925
all 1926
all 1927
spec 467 359 480
spec 1928 748 1929
spec 1914 54 1930
spec 1900 359 1931
spec 1887 0 1932
mp 378 1933 486
+ 358 747
= 1935 358
+ 391 755
= 1937 391
+ 495 810
= 1939 495
imp 1938 1940
imp 378 1941
+ 1890 767
= 1943 8
+ 55 1890
+ 1945 817
= 1946 415
imp 1944 1947
imp 378 1948
all 1949
+ 1903 780
= 1951 8
+ 55 1903
+ 1953 825
= 1954 213
imp 1952 1955
imp 420 1956
all 1957
all 1958
+ 1917 96
= 1960 8
+ 55 1917
+ 1962 451
= 1963 213
imp 1961 1964
imp 420 1965
all 1966
all 1967
all 1968
spec 467 358 480
spec 1969 747 1970
spec 1959 54 1971
spec 1950 358 1972
spec 1942 8 1973
mp 378 1974 486
+ 357 746
= 1976 357
+ 390 754
= 1978 390
+ 543 841
= 1980 543
imp 1979 1981
imp 378 1982
+ 1889 766
= 1984 8
+ 55 1889
+ 1986 848
= 1987 415
imp 1985 1988
imp 378 1989
all 1990
+ 1902 779
= 1992 8
+ 55 1902
+ 1994 856
= 1995 213
imp 1993 1996
imp 420 1997
all 1998
all 1999
+ 1916 96
= 2001 8
+ 55 1916
+ 2003 451
= 2004 213
imp 2002 2005
imp 420 2006
all 2007
all 2008
all 2009
spec 467 357 480
spec 2010 746 2011
spec 2000 54 2012
spec 1991 357 2013
spec 1983 20 2014
mp 378 2015 486
+ 356 745
= 2017 356
+ 389 753
= 2019 389
+ 614 880
= 2021 614
imp 2020 2022
imp 378 2023
+ 1888 765
= 2025 8
+ 55 1888
+ 2027 887
= 2028 415
imp 2026 2029
imp 378 2030
all 2031
+ 1901 778
= 2033 8
+ 55 1901
+ 2035 895
= 2036 213
imp 2034 2037
imp 420 2038
all 2039
all 2040
+ 1915 96
= 2042 8
+ 55 1915
+ 2044 451
= 2045 213
imp 2043 2046
imp 420 2047
all 2048
all 2049
all 2050
spec 467 356 480
spec 2051 745 2052
spec 2041 54 2053
spec 2032 356 2054
spec 2024 96 2055
mp 378 2056 486
+ 355 1
= 2058 355
+ 659 907
= 2060 659
imp 2059 2061
imp 656 2062
= 2058 8
= 2060 664
imp 2064 2065
imp 656 2066
all 2067
= 2060 213
imp 2064 2069
imp 669 2070
all 2071
all 2072
+ 355 96
= 2074 8
+ 659 451
= 2076 213
imp 2075 2077
imp 669 2078
all 2079
all 2080
all 2081
spec 691 355 692
spec 2082 1 2083
spec 2073 1 2084
spec 2068 355 2085
spec 2063 111 2086
mp 656 2087 698
spec 3 355 226
mp 2059 2088 2089
mp 2018 2057 2090
mp 1977 2016 2091
mp 1936 1975 2092
mp 1880 1934 2093
= 1 1877
= 342 360
+ 351 392
= 278 2097
= 1 0
+ 2097 0
= 349 2100
imp 2099 2101
imp 2098 2102
= 302 8
+ 302 1
= 2105 11
imp 2099 2106
imp 2104 2107
all 2108
= 326 8
+ 326 20
= 2111 11
imp 183 2112
imp 2110 2113
all 2114
all 2115
spec 190 342 226
spec 2116 1 2117
spec 2109 360 2118
spec 2103 1877 2119
= 278 0
+ 54 285
+ 54 277
= 2123 0
+ 352 364
+ 351 2125
+ 55 2126
+ 1278 2127
+ 1277 2126
= 2129 359
+ 353 382
+ 352 2131
+ 1287 2132
= 2133 392
+ 55 2132
+ 1293 2135
= 2136 397
imp 2134 2137
imp 537 2138
+ 379 404
+ 353 2140
+ 1300 2141
= 2142 8
+ 55 2141
+ 1306 2144
= 2145 415
imp 2143 2146
imp 537 2147
all 2148
+ 401 425
+ 379 2150
+ 1314 2151
= 2152 8
+ 55 2151
+ 1320 2154
= 2155 213
imp 2153 2156
imp 556 2157
all 2158
all 2159
+ 1333 570
= 2161 213
imp 1332 2162
imp 556 2163
all 2164
all 2165
all 2166
spec 586 1277 599
spec 2167 2126 2168
spec 2160 54 2169
spec 2149 359 2170
spec 2139 0 2171
mp 537 2172 605
+ 1276 2125
= 2174 358
+ 1286 2131
= 2176 391
+ 55 2131
+ 1351 2178
= 2179 495
imp 2177 2180
imp 537 2181
+ 1299 2140
= 2183 8
+ 55 2140
+ 1359 2185
= 2186 415
imp 2184 2187
imp 537 2188
all 2189
+ 1313 2150
= 2191 8
+ 55 2150
+ 1368 2193
= 2194 213
imp 2192 2195
imp 556 2196
all 2197
all 2198
+ 1378 570
= 2200 213
imp 1377 2201
imp 556 2202
all 2203
all 2204
all 2205
spec 586 1276 599
spec 2206 2125 2207
spec 2199 54 2208
spec 2190 358 2209
spec 2182 8 2210
mp 537 2211 605
+ 370 364
= 2213 357
+ 385 382
= 2215 390
+ 55 382
+ 1396 2217
= 2218 543
imp 2216 2219
imp 537 2220
+ 407 404
= 2222 8
+ 55 404
+ 1404 2224
= 2225 415
imp 2223 2226
imp 537 2227
all 2228
+ 428 425
= 2230 8
+ 55 425
+ 1413 2232
= 2233 213
imp 2231 2234
imp 556 2235
all 2236
all 2237
spec 1766 364 1767
spec 2238 54 2239
spec 2229 357 2240
spec 2221 20 2241
mp 537 2242 605
+ 612 611
= 2244 614
imp 610 2245
imp 537 2246
+ 621 620
= 2248 415
imp 619 2249
imp 537 2250
all 2251
+ 630 629
= 2253 213
imp 628 2254
imp 556 2255
all 2256
all 2257
spec 1462 363 1463
spec 2258 54 2259
spec 2252 356 2260
spec 2247 96 2261
mp 537 2262 605
mp 608 2263 709
mp 2214 2243 2264
mp 2175 2212 2265
mp 2130 2173 2266
= 285 2127
= 277 0
= 2123 1478
imp 2269 2270
imp 1476 2271
= 301 0
+ 54 301
= 2274 11
imp 2273 2275
imp 1482 2276
all 2277
spec 1493 285 1494
spec 2278 1278 2279
spec 2272 2127 2280
mp 1474 2281 1552
+ 351 371
+ 55 2283
+ 2284 1282
+ 2283 1281
= 2286 2126
+ 352 386
+ 2288 1290
= 2289 2132
+ 55 2288
+ 2291 1294
= 2292 2135
imp 2290 2293
imp 378 2294
+ 353 408
+ 2296 1303
= 2297 8
+ 55 2296
+ 2299 1307
= 2300 415
imp 2298 2301
imp 378 2302
all 2303
+ 379 429
+ 2305 1317
= 2306 8
+ 55 2305
+ 2308 1321
= 2309 213
imp 2307 2310
imp 420 2311
all 2312
all 2313
+ 421 1328
+ 401 2315
+ 2316 96
= 2317 8
+ 55 2316
+ 2319 451
= 2320 213
imp 2318 2321
imp 420 2322
all 2323
all 2324
all 2325
spec 467 2283 480
spec 2326 1281 2327
spec 2314 54 2328
spec 2304 2126 2329
spec 2295 0 2330
mp 378 2331 486
+ 371 1280
= 2333 2125
+ 386 1289
= 2335 2131
+ 55 386
+ 2337 1352
= 2338 2178
imp 2336 2339
imp 378 2340
+ 408 1302
= 2342 8
+ 55 408
+ 2344 1360
= 2345 415
imp 2343 2346
imp 378 2347
all 2348
+ 429 1316
= 2350 8
+ 55 429
+ 2352 1369
= 2353 213
imp 2351 2354
imp 420 2355
all 2356
all 2357
+ 2315 96
= 2359 8
+ 55 2315
+ 2361 451
= 2362 213
imp 2360 2363
imp 420 2364
all 2365
all 2366
all 2367
spec 467 371 480
spec 2368 1280 2369
spec 2358 54 2370
spec 2349 2125 2371
spec 2341 8 2372
mp 378 2373 486
+ 541 1397
= 2375 2217
imp 1395 2376
imp 378 2377
+ 550 1405
= 2379 415
imp 1403 2380
imp 378 2381
all 2382
+ 560 1414
= 2384 213
imp 1412 2385
imp 420 2386
all 2387
all 2388
+ 55 1328
+ 2390 451
= 2391 213
imp 1422 2392
imp 420 2393
all 2394
all 2395
all 2396
spec 467 370 480
spec 2397 1279 2398
spec 2389 54 2399
spec 2383 364 2400
spec 2378 20 2401
mp 378 2402 486
mp 1393 2403 1469
mp 2334 2374 2404
mp 2287 2332 2405
= 284 2284
+ 351 2288
= 276 2408
+ 2408 0
= 277 2410
imp 1477 2411
imp 2409 2412
= 300 8
= 301 11
imp 1483 2415
imp 2414 2416
all 2417
= 324 8
+ 324 20
= 2420 11
imp 183 2421
imp 2419 2422
all 2423
all 2424
spec 190 284 226
spec 2425 96 2426
spec 2418 2284 2427
spec 2413 1282 2428
= 276 0
+ 55 957
+ 2431 373
+ 957 372
= 2433 2283
+ 964 387
= 2435 2288
+ 55 964
+ 2437 395
= 2438 2291
imp 2436 2439
imp 378 2440
+ 974 409
= 2442 8
+ 55 974
+ 2444 413
= 2445 415
imp 2443 2446
imp 378 2447
all 2448
+ 985 430
= 2450 8
+ 55 985
+ 2452 434
= 2453 213
imp 2451 2454
imp 420 2455
all 2456
all 2457
+ 55 1000
+ 2459 451
= 2460 213
imp 1002 2461
imp 420 2462
all 2463
all 2464
all 2465
spec 467 957 480
spec 2466 372 2467
spec 2458 54 2468
spec 2449 2283 2469
spec 2441 0 2470
mp 378 2471 486
+ 747 371
= 2473 371
+ 755 386
= 2475 386
+ 1021 493
= 2477 2337
imp 2476 2478
imp 378 2479
+ 767 408
= 2481 8
+ 1029 502
= 2483 415
imp 2482 2484
imp 378 2485
all 2486
+ 780 429
= 2488 8
+ 1038 511
= 2490 213
imp 2489 2491
imp 420 2492
all 2493
all 2494
spec 1055 371 1056
spec 2495 54 2496
spec 2487 371 2497
spec 2480 8 2498
mp 378 2499 486
+ 746 370
= 2501 370
+ 754 385
= 2503 385
+ 841 541
= 2505 541
imp 2504 2506
imp 537 2507
+ 766 407
= 2509 8
+ 848 550
= 2511 415
imp 2510 2512
imp 537 2513
all 2514
+ 779 428
= 2516 8
+ 856 560
= 2518 213
imp 2517 2519
imp 556 2520
all 2521
all 2522
+ 1087 570
= 2524 213
imp 1086 2525
imp 556 2526
all 2527
all 2528
all 2529
spec 586 746 599
spec 2530 370 2531
spec 2523 54 2532
spec 2515 370 2533
spec 2508 20 2534
mp 537 2535 605
+ 880 612
= 2537 612
imp 1104 2538
imp 656 2539
+ 887 621
= 2541 664
imp 1110 2542
imp 656 2543
all 2544
+ 895 630
= 2546 213
imp 1117 2547
imp 669 2548
all 2549
all 2550
+ 1126 451
= 2552 213
imp 1125 2553
imp 669 2554
all 2555
all 2556
all 2557
spec 691 745 692
spec 2558 363 2559
spec 2551 1 2560
spec 2545 363 2561
spec 2540 96 2562
mp 656 2563 698
mp 1102 2564 1169
mp 2502 2536 2565
mp 2474 2500 2566
mp 2434 2472 2567
= 16 2431
+ 351 964
= 275 2570
+ 2570 0
= 276 2572
imp 718 2573
imp 2571 2574
= 299 8
= 300 11
imp 724 2577
imp 2576 2578
all 2579
= 323 8
+ 323 20
= 2582 11
imp 183 2583
imp 2581 2584
all 2585
all 2586
spec 190 16 226
spec 2587 130 2588
spec 2580 2431 2589
spec 2575 373 2590
= 275 0
+ 749 958
+ 748 957
= 2594 957
+ 756 964
= 2596 964
+ 760 968
= 2598 2437
imp 2597 2599
imp 378 2600
+ 768 974
= 2602 8
+ 772 978
= 2604 415
imp 2603 2605
imp 378 2606
all 2607
+ 781 985
= 2609 8
+ 785 989
= 2611 213
imp 2610 2612
imp 420 2613
all 2614
all 2615
+ 380 999
+ 2617 96
= 2618 8
+ 55 2617
+ 2620 451
= 2621 213
imp 2619 2622
imp 420 2623
all 2624
all 2625
all 2626
spec 467 748 480
spec 2627 957 2628
spec 2616 54 2629
spec 2608 957 2630
spec 2601 0 2631
mp 378 2632 486
+ 747 747
= 2634 747
+ 755 755
= 2636 755
+ 810 1021
= 2638 1021
imp 2637 2639
imp 537 2640
+ 767 767
= 2642 8
+ 817 1029
= 2644 415
imp 2643 2645
imp 537 2646
all 2647
+ 780 780
= 2649 8
+ 825 1038
= 2651 213
imp 2650 2652
imp 556 2653
all 2654
all 2655
+ 51 999
+ 2657 570
= 2658 213
imp 1047 2659
imp 556 2660
all 2661
all 2662
all 2663
spec 586 747 599
spec 2664 747 2665
spec 2656 54 2666
spec 2648 747 2667
spec 2641 8 2668
mp 537 2669 605
+ 746 746
= 2671 746
+ 754 754
= 2673 754
+ 841 841
= 2675 841
imp 2674 2676
imp 656 2677
+ 766 766
= 2679 8
+ 848 848
= 2681 664
imp 2680 2682
imp 656 2683
all 2684
+ 779 779
= 2686 8
+ 856 856
= 2688 213
imp 2687 2689
imp 669 2690
all 2691
all 2692
spec 1094 746 1095
spec 2693 1 2694
spec 2685 746 2695
spec 2678 20 2696
mp 656 2697 698
+ 745 745
= 2699 745
+ 753 753
= 2701 753
+ 880 880
= 2703 880
imp 2702 2704
imp 656 2705
+ 765 765
= 2707 8
+ 887 887
= 2709 664
imp 2708 2710
imp 656 2711
all 2712
+ 778 778
= 2714 8
+ 895 895
= 2716 213
imp 2715 2717
imp 669 2718
all 2719
all 2720
spec 2558 745 2559
spec 2721 1 2722
spec 2713 745 2723
spec 2706 96 2724
mp 656 2725 698
+ 907 907
= 2727 907
imp 656 2728
imp 656 2729
= 655 8
= 2727 664
imp 2731 2732
imp 656 2733
all 2734
= 2727 213
imp 2731 2736
imp 669 2737
all 2738
all 2739
spec 1162 1 1163
spec 2740 1 2741
spec 2735 1 2742
spec 2730 111 2743
mp 656 2744 698
mp 656 2745 698
mp 2700 2726 2746
mp 2672 2698 2747
mp 2635 2670 2748
mp 2595 2633 2749
= 8 1625
+ 1625 0
= 275 2752
imp 183 2753
imp 2751 2754
= 299 11
imp 1806 2756
imp 40 2757
all 2758
spec 190 0 226
spec 189 8 2760
spec 2759 749 2761
spec 2755 958 2762
mp 932 2763 1657
mp 1175 2764 1272
subst 2592 2593 2431 2750 2765
mp 2569 2591 2766
mp 714 2767 1871
subst 2430 2432 2284 2568 2768
mp 2407 2429 2769
mp 1473 2770 1617
subst 2269 2285 2127 2406 2771
mp 2268 2282 2772
subst 2124 2128 360 2267 2773
spec 193 285 226
subst 2121 2122 360 2774 2775
mp 2096 2120 2776
= 1 748
= 1 1500
imp 2099 2779
spec 199 1 1503
spec 2780 748 2781
= 1 747
= 1 196
imp 2099 2784
spec 1512 1 1513
spec 2785 747 2786
= 1 746
= 1 1509
imp 2099 2789
spec 1522 1 1523
spec 2790 746 2791
= 1 745
= 1 1519
imp 2099 2794
spec 1532 1 1533
spec 2795 745 2796
= 1 1
= 1 1529
imp 2099 2799
spec 1542 1 1543
spec 2800 1 2801
refl 1
law 2803
mp 2798 2802 2804
mp 2793 2797 2805
mp 2788 2792 2806
mp 2783 2787 2807
mp 2778 2782 2808
mp 2095 2777 2809
subst 350 1878 360 2094 2810
subst 350 360 341 1876 2811
mp 347 348 2812
intro 2813
mp 298 345 2814
+ 288 0
= 2816 276
imp 2817 83
all 2818
imp 2819 83
+ 306 0
= 2821 300
imp 2822 83
all 2823
imp 2824 83
+ 300 8
= 312 2826
imp 2827 83
all 2828
imp 2829 83
imp 266 2830
imp 2825 2831
+ 731 0
= 2833 324
imp 2834 83
all 2835
imp 2836 83
+ 733 0
+ 324 8
= 2838 2839
imp 2840 83
all 2841
imp 2842 83
imp 92 2843
imp 2837 2844
all 2845
s 422
+ 203 2847
+ 2848 111
+ 2849 0
= 2850 96
imp 2851 83
all 2852
imp 2853 83
+ 2849 20
+ 2855 0
= 2856 119
imp 2857 83
all 2858
imp 2859 83
imp 92 2860
imp 2854 2861
all 2862
all 2863
spec 128 340 226
spec 2864 284 2865
spec 2846 130 2866
spec 2832 96 2867
= 11 240
imp 2869 83
all 2870
imp 2871 83
+ 287 0
= 2873 275
imp 2874 83
all 2875
imp 2876 83
+ 305 0
= 2878 299
imp 2879 83
all 2880
imp 2881 83
+ 299 8
= 2821 2883
imp 2884 83
all 2885
imp 2886 83
imp 92 2887
imp 2882 2888
+ 730 0
= 2890 323
imp 2891 83
all 2892
imp 2893 83
+ 946 0
+ 323 8
= 2895 2896
imp 2897 83
all 2898
imp 2899 83
imp 92 2900
imp 2894 2901
all 2902
+ 2848 0
= 2904 96
imp 2905 83
all 2906
imp 2907 83
+ 2848 20
+ 2909 0
= 2910 119
imp 2911 83
all 2912
imp 2913 83
imp 92 2914
imp 2908 2915
all 2916
all 2917
spec 128 339 226
spec 2918 16 2919
spec 2903 0 2920
spec 2889 130 2921
= 228 20
imp 2923 83
all 2924
imp 2925 83
+ 304 0
= 2927 8
imp 2928 83
all 2929
imp 2930 83
= 2878 21
imp 2932 83
all 2933
imp 2934 83
imp 2931 2935
imp 101 2936
+ 203 20
+ 2938 0
= 2939 119
imp 2940 83
all 2941
imp 2942 83
imp 92 2943
imp 253 2944
all 2945
all 2946
spec 128 8 226
spec 2947 0 2948
spec 126 240 2949
spec 2937 8 2950
mp 92 2951 226
= 240 8
imp 724 2931
spec 94 240 226
spec 2954 8 2955
refl 8
law 2957
subst 248 8 240 226 2958
mp 2953 2956 2959
mp 2926 2952 2960
mp 2877 2922 2961
spec 94 0 226
spec 93 130 2963
mp 254 2964 226
mp 2872 2962 2965
mp 2820 2868 2966
mp 261 2967 226
mp 294 2815 2968
mp 283 286 2969
intro 2970
mp 262 274 2971
intro 2972
spec 272 111 273
+ 96 203
s 2975
+ 2976 0
= 2977 2975
imp 2978 83
all 2979
imp 2980 83
+ 20 111
spec 143 2982 226
+ 203 240
+ 2984 0
= 2985 2975
imp 2986 83
all 2987
imp 2988 83
= 2977 2984
imp 2990 83
all 2991
imp 2992 83
+ 111 202
s 2994
+ 2995 0
+ 202 227
= 2996 2997
imp 2998 83
all 2999
imp 3000 83
+ 2997 0
= 3002 8
imp 3003 83
all 3004
imp 3005 83
= 2996 8
imp 3007 83
all 3008
imp 3009 83
imp 3006 3010
imp 3001 3011
+ 203 422
s 3013
+ 3014 0
= 3015 20
imp 3016 83
all 3017
imp 3018 83
= 3015 8
imp 3020 83
all 3021
imp 3022 83
imp 92 3023
imp 3019 3024
all 3025
+ 111 130
s 2982
spec 109 3028 226
spec 3026 3027 3029
spec 3012 2982 3030
+ 3028 1
= 3032 3027
spec 2991 1 226
+ 2976 1
= 3035 0
+ 379 54
+ 369 3037
+ 352 3038
+ 368 3039
+ 51 3040
= 0 2984
= 2984 0
+ 379 1
+ 369 3044
+ 195 3045
+ 368 3046
+ 51 3047
+ 3048 373
+ 3047 372
= 3050 3040
+ 401 1
+ 354 3052
+ 369 3053
+ 195 3054
+ 3055 387
+ 401 54
+ 354 3057
+ 353 3058
+ 195 3059
= 3056 3060
+ 51 3055
+ 3062 395
+ 51 3060
= 3063 3064
imp 3061 3065
imp 656 3066
+ 421 1
+ 380 3068
+ 354 3069
+ 369 3070
+ 3071 409
= 3072 8
+ 51 3071
+ 3074 413
= 3075 664
imp 3073 3076
imp 656 3077
all 3078
+ 441 1
+ 402 3080
+ 380 3081
+ 354 3082
+ 3083 430
= 3084 8
+ 51 3083
+ 3086 434
= 3087 213
imp 3085 3088
imp 669 3089
all 3090
all 3091
* 54 442
+ 3093 1
+ 423 3094
+ 402 3095
+ 380 3096
+ 3097 96
= 3098 8
+ 51 3097
+ 3100 451
= 3101 213
imp 3099 3102
imp 669 3103
all 3104
all 3105
all 3106
spec 691 3047 692
spec 3107 372 3108
spec 3092 1 3109
spec 3079 3040 3110
spec 3067 0 3111
mp 656 3112 698
+ 3046 371
= 3114 3039
+ 3054 386
= 3116 3059
+ 51 3054
+ 3118 493
+ 51 3059
= 3119 3120
imp 3117 3121
imp 656 3122
+ 3070 408
= 3124 8
+ 51 3070
+ 3126 502
= 3127 664
imp 3125 3128
imp 656 3129
all 3130
+ 3082 429
= 3132 8
+ 51 3082
+ 3134 511
= 3135 213
imp 3133 3136
imp 669 3137
all 3138
all 3139
+ 3096 96
= 3141 8
+ 51 3096
+ 3143 451
= 3144 213
imp 3142 3145
imp 669 3146
all 3147
all 3148
all 3149
spec 691 3046 692
spec 3150 371 3151
spec 3140 1 3152
spec 3131 3039 3153
spec 3123 8 3154
mp 656 3155 698
+ 3045 370
= 3157 3038
+ 3053 385
= 3159 3058
+ 51 3053
+ 3161 541
+ 55 3058
= 3162 3163
imp 3160 3164
imp 537 3165
+ 3069 407
= 3167 8
+ 51 3069
+ 3169 550
= 3170 415
imp 3168 3171
imp 537 3172
all 3173
+ 3081 428
= 3175 8
+ 51 3081
+ 3177 560
= 3178 213
imp 3176 3179
imp 556 3180
all 3181
all 3182
+ 3095 96
= 3184 8
+ 51 3095
+ 3186 570
= 3187 213
imp 3185 3188
imp 556 3189
all 3190
all 3191
all 3192
spec 586 3045 599
spec 3193 370 3194
spec 3183 54 3195
spec 3174 3038 3196
spec 3166 20 3197
mp 537 3198 605
+ 3044 363
= 3200 3037
+ 3052 381
= 3202 3057
+ 51 3052
+ 3204 612
+ 51 3057
= 3205 3206
imp 3203 3207
imp 656 3208
+ 3068 403
= 3210 8
+ 51 3068
+ 3212 621
= 3213 664
imp 3211 3214
imp 656 3215
all 3216
+ 3080 424
= 3218 8
+ 51 3080
+ 3220 630
= 3221 213
imp 3219 3222
imp 669 3223
all 3224
all 3225
+ 3094 96
= 3227 8
+ 51 3094
+ 3229 451
= 3230 213
imp 3228 3231
imp 669 3232
all 3233
all 3234
all 3235
spec 691 3044 692
spec 3236 363 3237
spec 3226 1 3238
spec 3217 3037 3239
spec 3209 96 3240
mp 656 3241 698
+ 55 1
+ 3243 657
+ 55 54
= 3244 3245
imp 537 3246
imp 378 3247
= 3244 415
imp 1144 3249
imp 378 3250
all 3251
= 3244 213
imp 1144 3253
imp 420 3254
all 3255
all 3256
+ 3243 451
= 3258 213
imp 1155 3259
imp 420 3260
all 3261
all 3262
all 3263
spec 467 1 480
spec 3264 54 3265
spec 3257 54 3266
spec 3252 54 3267
spec 3248 111 3268
mp 378 3269 486
mp 537 3270 605
mp 3201 3242 3271
mp 3158 3199 3272
mp 3115 3156 3273
mp 3051 3113 3274
= 111 3048
+ 368 3055
= 203 3277
+ 3277 0
= 2984 3279
imp 718 3280
imp 3278 3281
= 202 8
= 2997 11
imp 724 3284
imp 3283 3285
all 3286
= 422 8
+ 422 20
= 3289 11
imp 183 3290
imp 3288 3291
all 3292
all 3293
spec 190 111 226
spec 3294 130 3295
spec 3287 3048 3296
spec 3282 373 3297
= 0 3277
= 3277 0
+ 1 111
spec 6 111 226
+ 1 3047
+ 1 3055
= 3304 5
= 3055 0
+ 1 3046
+ 1 3054
= 3308 5
= 3054 0
+ 1 3045
+ 1 3053
= 3312 5
= 3053 0
+ 1 3044
+ 1 3052
= 3316 5
= 3052 0
+ 111 1
add0 111
law 3320
= 3052 2
spec 56 111 226
refl 3044
law 3324
subst 3322 379 111 3323 3325
subst 3318 3319 111 3321 3326
refl 3315
law 3328
subst 3317 3044 111 3327 3329
+ 0 3052
= 3053 3331
refl 3045
law 3333
subst 3332 369 1 1233 3334
subst 3314 3315 3301 3330 3335
subst 3314 3301 111 3302 3336
refl 3311
law 3338
subst 3313 3045 111 3337 3339
+ 0 3053
= 3054 3341
refl 3046
law 3343
subst 3342 195 1 1244 3344
subst 3310 3311 3301 3340 3345
subst 3310 3301 111 3302 3346
refl 3307
law 3348
subst 3309 3046 111 3347 3349
+ 0 3054
= 3055 3351
refl 3047
law 3353
subst 3352 368 1 1601 3354
subst 3306 3307 3301 3350 3355
subst 3306 3301 111 3302 3356
refl 3303
law 3358
subst 3305 3047 111 3357 3359
+ 0 3055
= 3277 3361
refl 3048
law 3363
subst 3362 51 1 1266 3364
subst 3300 3303 3301 3360 3365
subst 3300 3301 111 3302 3366
subst 3299 3048 111 3367 3364
mp 3276 3298 3368
mp 714 3369 1871
subst 3043 3049 3041 3275 3370
refl 3027
law 3372
subst 3042 3027 3041 3371 3373
+ 3041 1877
+ 3040 748
= 3376 3040
+ 3060 756
= 3378 3060
+ 3064 1883
= 3380 3064
imp 3379 3381
imp 656 3382
+ 421 54
+ 380 3384
+ 379 3385
+ 369 3386
+ 3387 768
= 3388 8
+ 51 3387
+ 3390 1895
= 3391 664
imp 3389 3392
imp 656 3393
all 3394
+ 441 54
+ 402 3396
+ 401 3397
+ 354 3398
+ 3399 781
= 3400 8
+ 51 3399
+ 3402 1908
= 3403 213
imp 3401 3404
imp 669 3405
all 3406
all 3407
+ 3093 54
+ 423 3409
+ 421 3410
+ 380 3411
+ 3412 96
= 3413 8
+ 51 3412
+ 3415 451
= 3416 213
imp 3414 3417
imp 669 3418
all 3419
all 3420
all 3421
spec 691 3040 692
spec 3422 748 3423
spec 3408 1 3424
spec 3395 3040 3425
spec 3383 0 3426
mp 656 3427 698
+ 3039 747
= 3429 3039
+ 3059 755
= 3431 3059
+ 3120 810
= 3433 3120
imp 3432 3434
imp 656 3435
+ 3386 767
= 3437 8
+ 51 3386
+ 3439 817
= 3440 664
imp 3438 3441
imp 656 3442
all 3443
+ 3398 780
= 3445 8
+ 51 3398
+ 3447 825
= 3448 213
imp 3446 3449
imp 669 3450
all 3451
all 3452
+ 3411 96
= 3454 8
+ 51 3411
+ 3456 451
= 3457 213
imp 3455 3458
imp 669 3459
all 3460
all 3461
all 3462
spec 691 3039 692
spec 3463 747 3464
spec 3453 1 3465
spec 3444 3039 3466
spec 3436 8 3467
mp 656 3468 698
+ 3038 746
= 3470 3038
+ 3058 754
= 3472 3058
+ 3163 841
= 3474 3163
imp 3473 3475
imp 378 3476
+ 3385 766
= 3478 8
+ 55 3385
+ 3480 848
= 3481 415
imp 3479 3482
imp 378 3483
all 3484
+ 3397 779
= 3486 8
+ 55 3397
+ 3488 856
= 3489 213
imp 3487 3490
imp 420 3491
all 3492
all 3493
+ 3410 96
= 3495 8
+ 55 3410
+ 3497 451
= 3498 213
imp 3496 3499
imp 420 3500
all 3501
all 3502
all 3503
spec 467 3038 480
spec 3504 746 3505
spec 3494 54 3506
spec 3485 3038 3507
spec 3477 20 3508
mp 378 3509 486
+ 3037 745
= 3511 3037
+ 3057 753
= 3513 3057
+ 3206 880
= 3515 3206
imp 3514 3516
imp 656 3517
+ 3384 765
= 3519 8
+ 51 3384
+ 3521 887
= 3522 664
imp 3520 3523
imp 656 3524
all 3525
+ 3396 778
= 3527 8
+ 51 3396
+ 3529 895
= 3530 213
imp 3528 3531
imp 669 3532
all 3533
all 3534
+ 3409 96
= 3536 8
+ 51 3409
+ 3538 451
= 3539 213
imp 3537 3540
imp 669 3541
all 3542
all 3543
all 3544
spec 691 3037 692
spec 3545 745 3546
spec 3535 1 3547
spec 3526 3037 3548
spec 3518 96 3549
mp 656 3550 698
+ 3245 907
= 3552 3245
imp 378 3553
imp 378 3554
= 3552 415
imp 912 3556
imp 378 3557
all 3558
= 3552 213
imp 912 3560
imp 420 3561
all 3562
all 3563
+ 3245 451
= 3565 213
imp 676 3566
imp 420 3567
all 3568
all 3569
all 3570
spec 467 54 480
spec 3571 1 3572
spec 3564 54 3573
spec 3559 54 3574
spec 3555 111 3575
mp 378 3576 486
mp 378 3577 486
mp 3512 3551 3578
mp 3471 3510 3579
mp 3430 3469 3580
mp 3377 3428 3581
= 3028 3041
+ 368 3060
= 2976 3584
+ 3584 0
= 3035 3586
imp 2099 3587
imp 3585 3588
= 2995 8
+ 2995 1
= 3591 11
imp 2099 3592
imp 3590 3593
all 3594
= 3014 8
+ 3014 20
= 3597 11
imp 183 3598
imp 3596 3599
all 3600
all 3601
spec 190 3028 226
spec 3602 1 3603
spec 3595 3041 3604
spec 3589 1877 3605
= 2976 0
+ 54 2982
+ 54 2975
= 3609 0
+ 352 3045
+ 368 3611
+ 51 3612
+ 1278 3613
+ 1277 3612
= 3615 3040
+ 353 3053
+ 195 3617
+ 1287 3618
= 3619 3060
+ 51 3618
+ 1293 3621
= 3622 3064
imp 3620 3623
imp 656 3624
+ 379 3069
+ 369 3626
+ 1300 3627
= 3628 8
+ 51 3627
+ 1306 3630
= 3631 664
imp 3629 3632
imp 656 3633
all 3634
+ 401 3081
+ 354 3636
+ 1314 3637
= 3638 8
+ 51 3637
+ 1320 3640
= 3641 213
imp 3639 3642
imp 669 3643
all 3644
all 3645
spec 1340 3612 1341
spec 3646 1 3647
spec 3635 3040 3648
spec 3625 0 3649
mp 656 3650 698
+ 1276 3611
= 3652 3039
+ 1286 3617
= 3654 3059
+ 51 3617
+ 1351 3656
= 3657 3120
imp 3655 3658
imp 656 3659
+ 1299 3626
= 3661 8
+ 51 3626
+ 1359 3663
= 3664 664
imp 3662 3665
imp 656 3666
all 3667
+ 1313 3636
= 3669 8
+ 51 3636
+ 1368 3671
= 3672 213
imp 3670 3673
imp 669 3674
all 3675
all 3676
spec 1385 3611 1386
spec 3677 1 3678
spec 3668 3039 3679
spec 3660 8 3680
mp 656 3681 698
+ 370 3045
= 3683 3038
+ 385 3053
= 3685 3058
+ 55 3053
+ 1396 3687
= 3688 3163
imp 3686 3689
imp 537 3690
+ 407 3069
= 3692 8
+ 55 3069
+ 1404 3694
= 3695 415
imp 3693 3696
imp 537 3697
all 3698
+ 428 3081
= 3700 8
+ 55 3081
+ 1413 3702
= 3703 213
imp 3701 3704
imp 556 3705
all 3706
all 3707
spec 1766 3045 1767
spec 3708 54 3709
spec 3699 3038 3710
spec 3691 20 3711
mp 537 3712 605
+ 363 3044
= 3714 3037
+ 381 3052
= 3716 3057
+ 612 3204
= 3718 3206
imp 3717 3719
imp 656 3720
+ 403 3068
= 3722 8
+ 621 3212
= 3724 664
imp 3723 3725
imp 656 3726
all 3727
+ 424 3080
= 3729 8
+ 630 3220
= 3731 213
imp 3730 3732
imp 669 3733
all 3734
all 3735
spec 1794 3044 1795
spec 3736 1 3737
spec 3728 3037 3738
spec 3721 96 3739
mp 656 3740 698
+ 657 3243
= 3742 3245
imp 378 3743
imp 537 3744
= 3742 415
imp 912 3746
imp 537 3747
all 3748
= 3742 213
imp 912 3750
imp 556 3751
all 3752
all 3753
+ 657 570
= 3755 213
imp 676 3756
imp 556 3757
all 3758
all 3759
all 3760
spec 586 54 599
spec 3761 1 3762
spec 3754 54 3763
spec 3749 54 3764
spec 3745 111 3765
mp 537 3766 605
mp 378 3767 486
mp 3715 3741 3768
mp 3684 3713 3769
mp 3653 3682 3770
mp 3616 3651 3771
= 2982 3613
= 2975 0
= 3609 1478
imp 3774 3775
imp 1476 3776
= 2994 0
+ 54 2994
= 3779 11
imp 3778 3780
imp 1482 3781
all 3782
spec 1493 2982 1494
spec 3783 1278 3784
spec 3777 3613 3785
mp 1474 3786 1552
+ 1664 3048
+ 1663 3047
= 3789 3612
+ 1669 3055
= 3791 3618
+ 1672 3062
= 3793 3621
imp 3792 3794
imp 656 3795
+ 1678 3071
= 3797 8
+ 1681 3074
= 3799 664
imp 3798 3800
imp 656 3801
all 3802
+ 1688 3083
= 3804 8
+ 1691 3086
= 3806 213
imp 3805 3807
imp 669 3808
all 3809
all 3810
+ 421 998
+ 380 3812
+ 3813 96
= 3814 8
+ 51 3813
+ 3816 451
= 3817 213
imp 3815 3818
imp 669 3819
all 3820
all 3821
all 3822
spec 691 1663 692
spec 3823 3047 3824
spec 3811 1 3825
spec 3803 3612 3826
spec 3796 0 3827
mp 656 3828 698
+ 1662 3046
= 3830 3611
+ 1668 3054
= 3832 3617
+ 1707 3118
= 3834 3656
imp 3833 3835
imp 656 3836
+ 1677 3070
= 3838 8
+ 1714 3126
= 3840 664
imp 3839 3841
imp 656 3842
all 3843
+ 1687 3082
= 3845 8
+ 1722 3134
= 3847 213
imp 3846 3848
imp 669 3849
all 3850
all 3851
+ 3812 96
= 3853 8
+ 51 3812
+ 3855 451
= 3856 213
imp 3854 3857
imp 669 3858
all 3859
all 3860
all 3861
spec 691 1662 692
spec 3862 3046 3863
spec 3852 1 3864
spec 3844 3611 3865
spec 3837 8 3866
mp 656 3867 698
+ 746 3045
= 3869 3045
+ 754 3053
= 3871 3053
+ 1738 3161
= 3873 3687
imp 3872 3874
imp 378 3875
+ 766 3069
= 3877 8
+ 1745 3169
= 3879 415
imp 3878 3880
imp 378 3881
all 3882
+ 779 3081
= 3884 8
+ 1753 3177
= 3886 213
imp 3885 3887
imp 420 3888
all 3889
all 3890
+ 55 998
+ 3892 451
= 3893 213
imp 1086 3894
imp 420 3895
all 3896
all 3897
all 3898
spec 467 746 480
spec 3899 3045 3900
spec 3891 54 3901
spec 3883 3045 3902
spec 3876 20 3903
mp 378 3904 486
+ 745 3044
= 3906 3044
+ 753 3052
= 3908 3052
+ 880 3204
= 3910 3204
imp 3909 3911
imp 656 3912
+ 765 3068
= 3914 8
+ 887 3212
= 3916 664
imp 3915 3917
imp 656 3918
all 3919
+ 778 3080
= 3921 8
+ 895 3220
= 3923 213
imp 3922 3924
imp 669 3925
all 3926
all 3927
spec 2558 3044 2559
spec 3928 1 3929
spec 3920 3044 3930
spec 3913 96 3931
mp 656 3932 698
+ 907 3243
= 3934 3243
imp 656 3935
imp 537 3936
= 3934 415
imp 2731 3938
imp 537 3939
all 3940
= 3934 213
imp 2731 3942
imp 556 3943
all 3944
all 3945
+ 907 570
= 3947 213
imp 1155 3948
imp 556 3949
all 3950
all 3951
all 3952
spec 586 1 599
spec 3953 1 3954
spec 3946 54 3955
spec 3941 1 3956
spec 3937 111 3957
mp 537 3958 605
mp 656 3959 698
mp 3907 3933 3960
mp 3870 3905 3961
mp 3831 3868 3962
mp 3790 3829 3963
= 96 1818
+ 1818 0
= 2975 3966
imp 1483 3967
imp 3965 3968
= 202 0
= 2994 11
imp 3970 3971
imp 1187 3972
all 3973
= 203 8
= 2938 11
imp 183 3976
imp 3975 3977
all 3978
all 3979
spec 190 20 226
spec 3980 111 3981
spec 3974 1664 3982
spec 3969 3048 3983
mp 1805 3984 1867
mp 3276 3985 3368
subst 3774 3788 3613 3964 3986
mp 3773 3787 3987
subst 3610 3614 3041 3772 3988
spec 193 2982 226
subst 3607 3608 3041 3989 3990
mp 3583 3606 3991
mp 2095 3992 2809
subst 3036 3375 3041 3582 3993
subst 3036 3041 3027 3374 3994
mp 3033 3034 3995
intro 3996
mp 2993 3031 3997
+ 202 0
= 3999 111
imp 4000 83
all 4001
imp 4002 83
+ 111 8
= 3002 4004
imp 4005 83
all 4006
imp 4007 83
imp 266 4008
imp 4003 4009
+ 422 0
= 4011 203
imp 4012 83
all 4013
imp 4014 83
+ 3289 0
+ 203 8
= 4016 4017
imp 4018 83
all 4019
imp 4020 83
imp 92 4021
imp 4015 4022
all 4023
+ 442 0
= 4025 96
imp 4026 83
all 4027
imp 4028 83
+ 442 20
+ 4030 0
= 4031 119
imp 4032 83
all 4033
imp 4034 83
imp 92 4035
imp 4029 4036
all 4037
all 4038
spec 128 111 226
spec 4039 20 4040
spec 4024 130 4041
spec 4010 111 4042
mp 253 4043 226
mp 247 4044 226
mp 2989 3998 4045
mp 2981 2983 4046
intro 4047
mp 257 2974 4048
mp 253 226 4049
mp 254 2973 4050
intro 4051
mp 257 2974 226
mp 253 4052 4053
mp 116 226 4054
intro 4055
+ 275 96
+ 4057 111
s 4058
+ 4059 0
= 4060 4058
imp 4061 83
all 4062
imp 4063 83
+ 16 20
+ 4065 96
spec 143 4066 226
= 290 4058
imp 4068 83
all 4069
imp 4070 83
= 4060 289
imp 4072 83
all 4073
imp 4074 83
+ 299 111
+ 4076 203
s 4077
+ 4078 0
= 4079 307
imp 4080 83
all 4081
imp 4082 83
= 4079 8
imp 4084 83
all 4085
imp 4086 83
imp 316 4087
imp 4083 4088
+ 323 203
+ 4090 202
s 4091
+ 4092 0
= 4093 20
imp 4094 83
all 4095
imp 4096 83
= 4093 8
imp 4098 83
all 4099
imp 4100 83
imp 92 4101
imp 4097 4102
all 4103
s 4066
spec 109 4105 226
spec 4104 341 4106
spec 4089 4066 4107
+ 4105 54
= 4109 341
spec 4073 54 226
+ 4059 54
= 4112 0
+ 2127 1278
+ 2126 1277
= 4115 359
+ 2132 1287
= 4117 392
+ 2135 1293
= 4119 397
imp 4118 4120
imp 378 4121
+ 2141 1300
= 4123 8
+ 2144 1306
= 4125 415
imp 4124 4126
imp 378 4127
all 4128
+ 2151 1314
= 4130 8
+ 2154 1320
= 4132 213
imp 4131 4133
imp 420 4134
all 4135
all 4136
+ 421 445
+ 401 4138
+ 4139 96
= 4140 8
+ 55 4139
+ 4142 451
= 4143 213
imp 4141 4144
imp 420 4145
all 4146
all 4147
all 4148
spec 467 2126 480
spec 4149 1277 4150
spec 4137 54 4151
spec 4129 359 4152
spec 4122 0 4153
mp 378 4154 486
+ 2125 1276
= 4156 358
+ 2131 1286
= 4158 391
+ 2178 1351
= 4160 495
imp 4159 4161
imp 378 4162
+ 2140 1299
= 4164 8
+ 2185 1359
= 4166 415
imp 4165 4167
imp 378 4168
all 4169
+ 2150 1313
= 4171 8
+ 2193 1368
= 4173 213
imp 4172 4174
imp 420 4175
all 4176
all 4177
+ 4138 96
= 4179 8
+ 55 4138
+ 4181 451
= 4182 213
imp 4180 4183
imp 420 4184
all 4185
all 4186
all 4187
spec 467 2125 480
spec 4188 1276 4189
spec 4178 54 4190
spec 4170 358 4191
spec 4163 8 4192
mp 378 4193 486
+ 2217 1396
= 4195 543
imp 539 4196
imp 378 4197
+ 2224 1404
= 4199 415
imp 548 4200
imp 378 4201
all 4202
+ 2232 1413
= 4204 213
imp 558 4205
imp 420 4206
all 4207
all 4208
+ 55 445
+ 4210 451
= 4211 213
imp 568 4212
imp 420 4213
all 4214
all 4215
all 4216
spec 467 364 480
spec 4217 370 4218
spec 4209 54 4219
spec 4203 357 4220
spec 4198 20 4221
mp 378 4222 486
mp 535 4223 710
mp 4157 4194 4224
mp 4116 4155 4225
= 4105 2127
+ 351 2132
= 4059 4228
+ 4228 0
= 4112 4230
imp 1499 4231
imp 4229 4232
= 4078 8
+ 4078 54
= 4235 11
imp 1499 4236
imp 4234 4237
all 4238
= 4092 8
+ 4092 20
= 4241 11
imp 183 4242
imp 4240 4243
all 4244
all 4245
spec 190 4105 226
spec 4246 54 4247
spec 4239 2127 4248
spec 4233 1278 4249
= 4059 0
+ 54 4066
+ 54 4058
= 4253 0
+ 352 1279
+ 351 4255
+ 55 4256
+ 1278 4257
+ 1277 4256
= 4259 2126
+ 353 1288
+ 352 4261
+ 1287 4262
= 4263 2132
+ 55 4262
+ 1293 4265
= 4266 2135
imp 4264 4267
imp 537 4268
+ 379 1301
+ 353 4270
+ 1300 4271
= 4272 8
+ 55 4271
+ 1306 4274
= 4275 415
imp 4273 4276
imp 537 4277
all 4278
+ 401 1315
+ 379 4280
+ 1314 4281
= 4282 8
+ 55 4281
+ 1320 4284
= 4285 213
imp 4283 4286
imp 556 4287
all 4288
all 4289
spec 2167 4256 2168
spec 4290 54 4291
spec 4279 2126 4292
spec 4269 0 4293
mp 537 4294 605
+ 1276 4255
= 4296 2125
+ 1286 4261
= 4298 2131
+ 55 4261
+ 1351 4300
= 4301 2178
imp 4299 4302
imp 537 4303
+ 1299 4270
= 4305 8
+ 55 4270
+ 1359 4307
= 4308 415
imp 4306 4309
imp 537 4310
all 4311
+ 1313 4280
= 4313 8
+ 55 4280
+ 1368 4315
= 4316 213
imp 4314 4317
imp 556 4318
all 4319
all 4320
spec 2206 4255 2207
spec 4321 54 4322
spec 4312 2125 4323
spec 4304 8 4324
mp 537 4325 605
+ 55 1288
+ 1396 4327
= 4328 2217
imp 1395 4329
imp 537 4330
+ 55 1301
+ 1404 4332
= 4333 415
imp 1403 4334
imp 537 4335
all 4336
+ 55 1315
+ 1413 4338
= 4339 213
imp 1412 4340
imp 556 4341
all 4342
all 4343
spec 1766 1279 1767
spec 4344 54 4345
spec 4337 364 4346
spec 4331 20 4347
mp 537 4348 605
mp 1393 4349 1469
mp 4297 4326 4350
mp 4260 4295 4351
= 4066 4257
= 4058 0
= 4253 1478
imp 4354 4355
imp 1476 4356
= 4077 0
+ 54 4077
= 4359 11
imp 4358 4360
imp 1482 4361
all 4362
spec 1493 4066 1494
spec 4363 1278 4364
spec 4357 4257 4365
mp 1474 4366 1552
+ 351 1662
+ 55 4368
+ 4369 1282
+ 4368 1281
= 4371 4256
+ 352 1668
+ 4373 1290
= 4374 4262
+ 55 4373
+ 4376 1294
= 4377 4265
imp 4375 4378
imp 378 4379
+ 353 1677
+ 4381 1303
= 4382 8
+ 55 4381
+ 4384 1307
= 4385 415
imp 4383 4386
imp 378 4387
all 4388
+ 379 1687
+ 4390 1317
= 4391 8
+ 55 4390
+ 4393 1321
= 4394 213
imp 4392 4395
imp 420 4396
all 4397
all 4398
+ 401 3812
+ 4400 96
= 4401 8
+ 55 4400
+ 4403 451
= 4404 213
imp 4402 4405
imp 420 4406
all 4407
all 4408
all 4409
spec 467 4368 480
spec 4410 1281 4411
spec 4399 54 4412
spec 4389 4256 4413
spec 4380 0 4414
mp 378 4415 486
+ 1662 1280
= 4417 4255
+ 1668 1289
= 4419 4261
+ 55 1668
+ 4421 1352
= 4422 4300
imp 4420 4423
imp 378 4424
+ 1677 1302
= 4426 8
+ 55 1677
+ 4428 1360
= 4429 415
imp 4427 4430
imp 378 4431
all 4432
+ 1687 1316
= 4434 8
+ 55 1687
+ 4436 1369
= 4437 213
imp 4435 4438
imp 420 4439
all 4440
all 4441
+ 55 3812
+ 4443 451
= 4444 213
imp 3854 4445
imp 420 4446
all 4447
all 4448
all 4449
spec 467 1662 480
spec 4450 1280 4451
spec 4442 54 4452
spec 4433 4255 4453
spec 4425 8 4454
mp 378 4455 486
+ 746 1279
= 4457 1279
+ 754 1288
= 4459 1288
+ 1738 1397
= 4461 4327
imp 4460 4462
imp 378 4463
+ 766 1301
= 4465 8
+ 1745 1405
= 4467 415
imp 4466 4468
imp 378 4469
all 4470
+ 779 1315
= 4472 8
+ 1753 1414
= 4474 213
imp 4473 4475
imp 420 4476
all 4477
all 4478
spec 3899 1279 3900
spec 4479 54 4480
spec 4471 1279 4481
spec 4464 20 4482
mp 378 4483 486
+ 880 1437
= 4485 1437
imp 2702 4486
imp 537 4487
+ 887 1442
= 4489 415
imp 2708 4490
imp 537 4491
all 4492
+ 895 1448
= 4494 213
imp 2715 4495
imp 556 4496
all 4497
all 4498
spec 1133 745 1134
spec 4499 54 4500
spec 4493 745 4501
spec 4488 96 4502
mp 537 4503 605
mp 2700 4504 2746
mp 4458 4484 4505
mp 4418 4456 4506
mp 4372 4416 4507
= 4065 4369
+ 351 4373
= 4057 4510
+ 4510 0
= 4058 4512
imp 1477 4513
imp 4511 4514
= 4076 8
= 4077 11
imp 1483 4517
imp 4516 4518
all 4519
= 4090 8
+ 4090 20
= 4522 11
imp 183 4523
imp 4521 4524
all 4525
all 4526
spec 190 4065 226
spec 4527 96 4528
spec 4520 4369 4529
spec 4515 1282 4530
= 4057 0
+ 2431 1664
+ 957 1663
= 4534 4368
+ 964 1669
= 4536 4373
+ 2437 1672
= 4538 4376
imp 4537 4539
imp 378 4540
+ 974 1678
= 4542 8
+ 2444 1681
= 4544 415
imp 4543 4545
imp 378 4546
all 4547
+ 985 1688
= 4549 8
+ 2452 1691
= 4551 213
imp 4550 4552
imp 420 4553
all 4554
all 4555
spec 2466 1663 2467
spec 4556 54 4557
spec 4548 4368 4558
spec 4541 0 4559
mp 378 4560 486
+ 747 1662
= 4562 1662
+ 755 1668
= 4564 1668
+ 1021 1707
= 4566 4421
imp 4565 4567
imp 378 4568
+ 767 1677
= 4570 8
+ 1029 1714
= 4572 415
imp 4571 4573
imp 378 4574
all 4575
+ 780 1687
= 4577 8
+ 1038 1722
= 4579 213
imp 4578 4580
imp 420 4581
all 4582
all 4583
spec 1055 1662 1056
spec 4584 54 4585
spec 4576 1662 4586
spec 4569 8 4587
mp 378 4588 486
+ 841 1738
= 4590 1738
imp 2674 4591
imp 537 4592
+ 848 1745
= 4594 415
imp 2680 4595
imp 537 4596
all 4597
+ 856 1753
= 4599 213
imp 2687 4600
imp 556 4601
all 4602
all 4603
spec 2530 746 2531
spec 4604 54 4605
spec 4598 746 4606
spec 4593 20 4607
mp 537 4608 605
mp 2672 4609 2747
mp 4563 4589 4610
mp 4535 4561 4611
= 4057 2572
imp 1806 4613
imp 2571 4614
= 4076 11
imp 1477 4616
imp 2576 4617
all 4618
spec 2587 20 2588
spec 4619 2431 4620
spec 4615 1664 4621
mp 2569 4622 2766
mp 1805 4623 1867
subst 4532 4533 4369 4612 4624
mp 4509 4531 4625
mp 1473 4626 1617
subst 4354 4370 4257 4508 4627
mp 4353 4367 4628
subst 4254 4258 2127 4352 4629
spec 193 4066 226
subst 4251 4252 2127 4630 4631
mp 4227 4250 4632
mp 1474 4633 1552
subst 4113 4114 360 4226 4634
subst 4113 360 341 1876 4635
mp 4110 4111 4636
intro 4637
mp 4075 4108 4638
= 2816 4057
imp 4640 83
all 4641
imp 4642 83
= 2821 4076
imp 4644 83
all 4645
imp 4646 83
+ 4076 8
= 312 4648
imp 4649 83
all 4650
imp 4651 83
imp 266 4652
imp 4647 4653
= 2833 4090
imp 4655 83
all 4656
imp 4657 83
+ 4090 8
= 2838 4659
imp 4660 83
all 4661
imp 4662 83
imp 92 4663
imp 4658 4664
all 4665
spec 2864 4065 2865
spec 4666 130 4667
spec 4654 96 4668
= 11 96
imp 4670 83
all 4671
imp 4672 83
spec 2889 20 2921
mp 2877 4674 2961
spec 93 20 2963
mp 248 4676 226
mp 4673 4675 4677
mp 4643 4669 4678
mp 261 4679 226
mp 4071 4639 4680
mp 4064 4067 4681
intro 4682
mp 262 274 4683
intro 4684
imp 253 83
= 3999 8
imp 4687 83
all 4688
imp 4689 83
imp 4690 83
= 10 202
imp 4692 83
all 4693
imp 4694 83
imp 4691 4695
spec 176 111 226
spec 4696 20 4697
+ 203 96
s 4699
+ 4700 0
= 4701 4699
imp 4702 83
all 4703
imp 4704 83
spec 143 117 226
+ 240 203
+ 4707 0
= 4708 4699
imp 4709 83
all 4710
imp 4711 83
= 4701 4707
imp 4713 83
all 4714
imp 4715 83
+ 202 111
s 4717
+ 4718 0
+ 227 202
= 4719 4720
imp 4721 83
all 4722
imp 4723 83
+ 4720 0
= 4725 8
imp 4726 83
all 4727
imp 4728 83
= 4719 8
imp 4730 83
all 4731
imp 4732 83
imp 4729 4733
imp 4724 4734
+ 422 203
s 4736
+ 4737 0
= 4738 20
imp 4739 83
all 4740
imp 4741 83
= 4738 8
imp 4743 83
all 4744
imp 4745 83
imp 92 4746
imp 4742 4747
all 4748
+ 130 111
s 117
spec 109 4751 226
spec 4749 4750 4752
spec 4735 117 4753
+ 4751 1
= 4755 4750
spec 4714 1 226
+ 4700 1
= 4758 0
= 0 4707
= 4707 0
+ 373 3048
+ 372 3047
= 4763 3040
+ 387 3055
= 4765 3060
+ 395 3062
= 4767 3064
imp 4766 4768
imp 656 4769
+ 409 3071
= 4771 8
+ 413 3074
= 4773 664
imp 4772 4774
imp 656 4775
all 4776
+ 430 3083
= 4778 8
+ 434 3086
= 4780 213
imp 4779 4781
imp 669 4782
all 4783
all 4784
+ 380 2315
+ 4786 96
= 4787 8
+ 51 4786
+ 4789 451
= 4790 213
imp 4788 4791
imp 669 4792
all 4793
all 4794
all 4795
spec 691 372 692
spec 4796 3047 4797
spec 4785 1 4798
spec 4777 3040 4799
spec 4770 0 4800
mp 656 4801 698
+ 371 3046
= 4803 3039
+ 386 3054
= 4805 3059
+ 493 3118
= 4807 3120
imp 4806 4808
imp 656 4809
+ 408 3070
= 4811 8
+ 502 3126
= 4813 664
imp 4812 4814
imp 656 4815
all 4816
+ 429 3082
= 4818 8
+ 511 3134
= 4820 213
imp 4819 4821
imp 669 4822
all 4823
all 4824
+ 51 2315
+ 4826 451
= 4827 213
imp 2360 4828
imp 669 4829
all 4830
all 4831
all 4832
spec 691 371 692
spec 4833 3046 4834
spec 4825 1 4835
spec 4817 3039 4836
spec 4810 8 4837
mp 656 4838 698
+ 541 3161
= 4840 3163
imp 3686 4841
imp 378 4842
+ 550 3169
= 4844 415
imp 3693 4845
imp 378 4846
all 4847
+ 560 3177
= 4849 213
imp 3701 4850
imp 420 4851
all 4852
all 4853
spec 2397 3045 2398
spec 4854 54 4855
spec 4848 3038 4856
spec 4843 20 4857
mp 378 4858 486
mp 3684 4859 3769
mp 4804 4839 4860
mp 4764 4802 4861
+ 368 387
= 240 4863
+ 4863 0
= 4707 4865
imp 1483 4866
imp 4864 4867
= 227 8
= 4720 11
imp 3970 4870
imp 4869 4871
all 4872
= 304 8
+ 304 20
= 4875 11
imp 183 4876
imp 4874 4877
all 4878
all 4879
spec 190 130 226
spec 4880 111 4881
spec 4873 373 4882
spec 4868 3048 4883
mp 714 4884 1871
mp 3276 4885 3368
subst 4761 4762 3041 4862 4886
refl 4750
law 4888
subst 4760 4750 3041 4887 4889
= 4751 3041
= 4700 3584
= 4758 3586
imp 2099 4893
imp 4892 4894
= 4718 8
+ 4718 1
= 4897 11
imp 2099 4898
imp 4896 4899
all 4900
= 4737 8
+ 4737 20
= 4903 11
imp 183 4904
imp 4902 4905
all 4906
all 4907
spec 190 4751 226
spec 4908 1 4909
spec 4901 3041 4910
spec 4895 1877 4911
= 4700 0
+ 54 117
+ 54 4699
= 4915 0
= 117 3613
= 4699 0
= 4915 1478
imp 4918 4919
imp 1476 4920
= 4717 0
+ 54 4717
= 4923 11
imp 4922 4924
imp 1482 4925
all 4926
spec 1493 117 1494
spec 4927 1278 4928
spec 4921 3613 4929
mp 1474 4930 1552
+ 3048 1664
+ 3047 1663
= 4933 3612
+ 3055 1669
= 4935 3618
+ 3062 1672
= 4937 3621
imp 4936 4938
imp 656 4939
+ 3071 1678
= 4941 8
+ 3074 1681
= 4943 664
imp 4942 4944
imp 656 4945
all 4946
+ 3083 1688
= 4948 8
+ 3086 1691
= 4950 213
imp 4949 4951
imp 669 4952
all 4953
all 4954
spec 3107 1663 3108
spec 4955 1 4956
spec 4947 3612 4957
spec 4940 0 4958
mp 656 4959 698
+ 3046 1662
= 4961 3611
+ 3054 1668
= 4963 3617
+ 3118 1707
= 4965 3656
imp 4964 4966
imp 656 4967
+ 3070 1677
= 4969 8
+ 3126 1714
= 4971 664
imp 4970 4972
imp 656 4973
all 4974
+ 3082 1687
= 4976 8
+ 3134 1722
= 4978 213
imp 4977 4979
imp 669 4980
all 4981
all 4982
spec 3150 1662 3151
spec 4983 1 4984
spec 4975 3611 4985
spec 4968 8 4986
mp 656 4987 698
+ 3045 746
= 4989 3045
+ 3053 754
= 4991 3053
+ 3161 1738
= 4993 3687
imp 4992 4994
imp 537 4995
+ 3069 766
= 4997 8
+ 3169 1745
= 4999 415
imp 4998 5000
imp 537 5001
all 5002
+ 3081 779
= 5004 8
+ 3177 1753
= 5006 213
imp 5005 5007
imp 556 5008
all 5009
all 5010
spec 3193 746 3194
spec 5011 54 5012
spec 5003 3045 5013
spec 4996 20 5014
mp 537 5015 605
+ 3044 745
= 5017 3044
+ 3052 753
= 5019 3052
+ 3204 880
= 5021 3204
imp 5020 5022
imp 656 5023
+ 3068 765
= 5025 8
+ 3212 887
= 5027 664
imp 5026 5028
imp 656 5029
all 5030
+ 3080 778
= 5032 8
+ 3220 895
= 5034 213
imp 5033 5035
imp 669 5036
all 5037
all 5038
spec 3236 745 3237
spec 5039 1 5040
spec 5031 3044 5041
spec 5024 96 5042
mp 656 5043 698
+ 3243 907
= 5045 3243
imp 656 5046
imp 378 5047
= 5045 415
imp 2731 5049
imp 378 5050
all 5051
= 5045 213
imp 2731 5053
imp 420 5054
all 5055
all 5056
spec 3264 1 3265
spec 5057 54 5058
spec 5052 1 5059
spec 5048 111 5060
mp 378 5061 486
mp 656 5062 698
mp 5018 5044 5063
mp 4990 5016 5064
mp 4962 4988 5065
mp 4934 4960 5066
= 4699 3279
imp 1806 5068
imp 3278 5069
= 4717 11
imp 1477 5071
imp 3283 5072
all 5073
spec 3294 20 3295
spec 5074 3048 5075
spec 5070 1664 5076
mp 3276 5077 3368
mp 1805 5078 1867
subst 4918 4932 3613 5067 5079
mp 4917 4931 5080
subst 4916 3614 3041 3772 5081
spec 193 117 226
subst 4913 4914 3041 5082 5083
mp 4891 4912 5084
mp 2095 5085 2809
subst 4759 3375 3041 3582 5086
subst 4759 3041 4750 4890 5087
mp 4756 4757 5088
intro 5089
mp 4716 4754 5090
= 228 202
imp 5092 83
all 5093
imp 5094 83
+ 202 8
= 4725 5096
imp 5097 83
all 5098
imp 5099 83
imp 4690 5100
imp 5095 5101
= 2927 422
imp 5103 83
all 5104
imp 5105 83
+ 4875 0
+ 422 8
= 5107 5108
imp 5109 83
all 5110
imp 5111 83
imp 92 5112
imp 5106 5113
all 5114
+ 729 0
= 5116 96
imp 5117 83
all 5118
imp 5119 83
+ 729 20
+ 5121 0
= 5122 119
imp 5123 83
all 5124
imp 5125 83
imp 92 5126
imp 5120 5127
all 5128
all 5129
spec 128 130 226
spec 5130 111 5131
spec 5115 111 5132
spec 5102 20 5133
mp 247 5134 226
mp 253 5135 226
mp 4712 5091 5136
mp 4705 4706 5137
intro 5138
mp 4686 4698 5139
mp 247 226 5140
mp 248 4685 5141
mp 116 226 5142
intro 5143
mp 257 4056 5144
intro 5145
dne 5146
intro 5147
imp 2931 83
= 11 203
imp 5150 83
all 5151
imp 5152 83
imp 5149 5153
spec 180 96 226
spec 5154 111 5155
+ 111 203
s 5157
+ 5158 0
= 5159 5157
imp 5160 83
all 5161
imp 5162 83
spec 143 323 226
+ 203 227
+ 5165 0
= 5166 5157
imp 5167 83
all 5168
imp 5169 83
= 5159 5165
imp 5171 83
all 5172
imp 5173 83
+ 203 202
s 5175
+ 5176 0
+ 202 304
= 5177 5178
imp 5179 83
all 5180
imp 5181 83
+ 5178 0
= 5183 8
imp 5184 83
all 5185
imp 5186 83
= 5177 8
imp 5188 83
all 5189
imp 5190 83
imp 5187 5191
imp 5182 5192
+ 202 422
s 5194
+ 5195 0
= 5196 20
imp 5197 83
all 5198
imp 5199 83
= 5196 8
imp 5201 83
all 5202
imp 5203 83
imp 92 5204
imp 5200 5205
all 5206
+ 111 240
s 323
spec 109 5209 226
spec 5207 5208 5210
spec 5193 323 5211
+ 5209 1
= 5213 5208
spec 5172 1 226
+ 5158 1
= 5216 0
+ 353 3037
+ 195 5218
+ 368 5219
+ 51 5220
= 0 5165
= 5165 0
+ 3048 960
+ 3047 959
= 5225 5220
+ 3055 965
+ 379 3057
+ 369 5228
+ 195 5229
= 5227 5230
+ 3062 969
+ 51 5230
= 5232 5233
imp 5231 5234
imp 656 5235
+ 3071 975
= 5237 8
+ 3074 979
= 5239 664
imp 5238 5240
imp 656 5241
all 5242
+ 3083 986
= 5244 8
+ 3086 990
= 5246 213
imp 5245 5247
imp 669 5248
all 5249
all 5250
spec 3107 959 3108
spec 5251 1 5252
spec 5243 5220 5253
spec 5236 0 5254
mp 656 5255 698
+ 3046 365
= 5257 5219
+ 3054 383
= 5259 5229
+ 3118 1022
+ 51 5229
= 5261 5262
imp 5260 5263
imp 656 5264
+ 3070 405
= 5266 8
+ 3126 1030
= 5268 664
imp 5267 5269
imp 656 5270
all 5271
+ 3082 426
= 5273 8
+ 3134 1039
= 5275 213
imp 5274 5276
imp 669 5277
all 5278
all 5279
spec 3150 365 3151
spec 5280 1 5281
spec 5272 5219 5282
spec 5265 8 5283
mp 656 5284 698
+ 3045 364
= 5286 5218
+ 3053 382
= 5288 5228
+ 3161 540
+ 51 5228
= 5290 5291
imp 5289 5292
imp 656 5293
+ 3069 404
= 5295 8
+ 3169 549
= 5297 664
imp 5296 5298
imp 656 5299
all 5300
+ 3081 425
= 5302 8
+ 3177 559
= 5304 213
imp 5303 5305
imp 669 5306
all 5307
all 5308
+ 3186 451
= 5310 213
imp 3185 5311
imp 669 5312
all 5313
all 5314
all 5315
spec 691 3045 692
spec 5316 364 5317
spec 5309 1 5318
spec 5301 5218 5319
spec 5294 20 5320
mp 656 5321 698
+ 3204 611
+ 55 3057
= 5323 5324
imp 3203 5325
imp 537 5326
+ 3212 620
= 5328 415
imp 3211 5329
imp 537 5330
all 5331
+ 3220 629
= 5333 213
imp 3219 5334
imp 556 5335
all 5336
all 5337
+ 3229 570
= 5339 213
imp 3228 5340
imp 556 5341
all 5342
all 5343
all 5344
spec 586 3044 599
spec 5345 363 5346
spec 5338 54 5347
spec 5332 3037 5348
spec 5327 96 5349
mp 537 5350 605
mp 3201 5351 3271
mp 5287 5322 5352
mp 5258 5285 5353
mp 5226 5256 5354
= 5165 3279
imp 724 5356
imp 3278 5357
= 5178 11
imp 1182 5359
imp 3283 5360
all 5361
spec 3294 240 3295
spec 5362 3048 5363
spec 5358 960 5364
mp 3276 5365 3368
mp 1174 5366 1621
subst 5223 5224 5221 5355 5367
refl 5208
law 5369
subst 5222 5208 5221 5368 5370
+ 5221 1877
+ 5220 748
= 5373 5220
+ 5230 756
= 5375 5230
+ 5233 1883
= 5377 5233
imp 5376 5378
imp 656 5379
+ 401 3384
+ 354 5381
+ 369 5382
+ 5383 768
= 5384 8
+ 51 5383
+ 5386 1895
= 5387 664
imp 5385 5388
imp 656 5389
all 5390
+ 421 3396
+ 380 5392
+ 354 5393
+ 5394 781
= 5395 8
+ 51 5394
+ 5397 1908
= 5398 213
imp 5396 5399
imp 669 5400
all 5401
all 5402
+ 441 3409
+ 402 5404
+ 380 5405
+ 5406 96
= 5407 8
+ 51 5406
+ 5409 451
= 5410 213
imp 5408 5411
imp 669 5412
all 5413
all 5414
all 5415
spec 691 5220 692
spec 5416 748 5417
spec 5403 1 5418
spec 5391 5220 5419
spec 5380 0 5420
mp 656 5421 698
+ 5219 747
= 5423 5219
+ 5229 755
= 5425 5229
+ 5262 810
= 5427 5262
imp 5426 5428
imp 656 5429
+ 5382 767
= 5431 8
+ 51 5382
+ 5433 817
= 5434 664
imp 5432 5435
imp 656 5436
all 5437
+ 5393 780
= 5439 8
+ 51 5393
+ 5441 825
= 5442 213
imp 5440 5443
imp 669 5444
all 5445
all 5446
+ 5405 96
= 5448 8
+ 51 5405
+ 5450 451
= 5451 213
imp 5449 5452
imp 669 5453
all 5454
all 5455
all 5456
spec 691 5219 692
spec 5457 747 5458
spec 5447 1 5459
spec 5438 5219 5460
spec 5430 8 5461
mp 656 5462 698
+ 5218 746
= 5464 5218
+ 5228 754
= 5466 5228
+ 5291 841
= 5468 5291
imp 5467 5469
imp 656 5470
+ 5381 766
= 5472 8
+ 51 5381
+ 5474 848
= 5475 664
imp 5473 5476
imp 656 5477
all 5478
+ 5392 779
= 5480 8
+ 51 5392
+ 5482 856
= 5483 213
imp 5481 5484
imp 669 5485
all 5486
all 5487
+ 5404 96
= 5489 8
+ 51 5404
+ 5491 451
= 5492 213
imp 5490 5493
imp 669 5494
all 5495
all 5496
all 5497
spec 691 5218 692
spec 5498 746 5499
spec 5488 1 5500
spec 5479 5218 5501
spec 5471 20 5502
mp 656 5503 698
+ 5324 880
= 5505 5324
imp 3514 5506
imp 378 5507
+ 55 3384
+ 5509 887
= 5510 415
imp 3520 5511
imp 378 5512
all 5513
+ 55 3396
+ 5515 895
= 5516 213
imp 3528 5517
imp 420 5518
all 5519
all 5520
+ 55 3409
+ 5522 451
= 5523 213
imp 3537 5524
imp 420 5525
all 5526
all 5527
all 5528
spec 467 3037 480
spec 5529 745 5530
spec 5521 54 5531
spec 5514 3037 5532
spec 5508 96 5533
mp 378 5534 486
mp 3512 5535 3578
mp 5465 5504 5536
mp 5424 5463 5537
mp 5374 5422 5538
= 5209 5221
+ 368 5230
= 5158 5541
+ 5541 0
= 5216 5543
imp 2099 5544
imp 5542 5545
= 5176 8
+ 5176 1
= 5548 11
imp 2099 5549
imp 5547 5550
all 5551
= 5195 8
+ 5195 20
= 5554 11
imp 183 5555
imp 5553 5556
all 5557
all 5558
spec 190 5209 226
spec 5559 1 5560
spec 5552 5221 5561
spec 5546 1877 5562
= 5158 0
+ 54 323
+ 54 5157
= 5566 0
+ 353 3044
+ 195 5568
+ 368 5569
+ 51 5570
+ 1278 5571
+ 1277 5570
= 5573 5220
+ 379 3052
+ 369 5575
+ 195 5576
+ 1287 5577
= 5578 5230
+ 51 5577
+ 1293 5580
= 5581 5233
imp 5579 5582
imp 656 5583
+ 401 3068
+ 354 5585
+ 369 5586
+ 1300 5587
= 5588 8
+ 51 5587
+ 1306 5590
= 5591 664
imp 5589 5592
imp 656 5593
all 5594
+ 421 3080
+ 380 5596
+ 354 5597
+ 1314 5598
= 5599 8
+ 51 5598
+ 1320 5601
= 5602 213
imp 5600 5603
imp 669 5604
all 5605
all 5606
spec 1340 5570 1341
spec 5607 1 5608
spec 5595 5220 5609
spec 5584 0 5610
mp 656 5611 698
+ 1276 5569
= 5613 5219
+ 1286 5576
= 5615 5229
+ 51 5576
+ 1351 5617
= 5618 5262
imp 5616 5619
imp 656 5620
+ 1299 5586
= 5622 8
+ 51 5586
+ 1359 5624
= 5625 664
imp 5623 5626
imp 656 5627
all 5628
+ 1313 5597
= 5630 8
+ 51 5597
+ 1368 5632
= 5633 213
imp 5631 5634
imp 669 5635
all 5636
all 5637
spec 1385 5569 1386
spec 5638 1 5639
spec 5629 5219 5640
spec 5621 8 5641
mp 656 5642 698
+ 370 5568
= 5644 5218
+ 385 5575
= 5646 5228
+ 51 5575
+ 1396 5648
= 5649 5291
imp 5647 5650
imp 656 5651
+ 407 5585
= 5653 8
+ 51 5585
+ 1404 5655
= 5656 664
imp 5654 5657
imp 656 5658
all 5659
+ 428 5596
= 5661 8
+ 51 5596
+ 1413 5663
= 5664 213
imp 5662 5665
imp 669 5666
all 5667
all 5668
spec 1430 5568 1431
spec 5669 1 5670
spec 5660 5218 5671
spec 5652 20 5672
mp 656 5673 698
+ 55 3052
+ 612 5675
= 5676 5324
imp 3717 5677
imp 537 5678
+ 55 3068
+ 621 5680
= 5681 415
imp 3723 5682
imp 537 5683
all 5684
+ 55 3080
+ 630 5686
= 5687 213
imp 3730 5688
imp 556 5689
all 5690
all 5691
spec 1462 3044 1463
spec 5692 54 5693
spec 5685 3037 5694
spec 5679 96 5695
mp 537 5696 605
mp 3715 5697 3768
mp 5645 5674 5698
mp 5614 5643 5699
mp 5574 5612 5700
= 323 5571
= 5157 0
= 5566 1478
imp 5703 5704
imp 1476 5705
= 5175 0
+ 54 5175
= 5708 11
imp 5707 5709
imp 1482 5710
all 5711
spec 1493 323 1494
spec 5712 1278 5713
spec 5706 5571 5714
mp 1474 5715 1552
+ 1282 3048
+ 1281 3047
= 5718 5570
+ 1290 3055
= 5720 5577
+ 1294 3062
= 5722 5580
imp 5721 5723
imp 656 5724
+ 1303 3071
= 5726 8
+ 1307 3074
= 5728 664
imp 5727 5729
imp 656 5730
all 5731
+ 1317 3083
= 5733 8
+ 1321 3086
= 5735 213
imp 5734 5736
imp 669 5737
all 5738
all 5739
+ 441 997
+ 402 5741
+ 380 5742
+ 5743 96
= 5744 8
+ 51 5743
+ 5746 451
= 5747 213
imp 5745 5748
imp 669 5749
all 5750
all 5751
all 5752
spec 691 1281 692
spec 5753 3047 5754
spec 5740 1 5755
spec 5732 5570 5756
spec 5725 0 5757
mp 656 5758 698
+ 1280 3046
= 5760 5569
+ 1289 3054
= 5762 5576
+ 1352 3118
= 5764 5617
imp 5763 5765
imp 656 5766
+ 1302 3070
= 5768 8
+ 1360 3126
= 5770 664
imp 5769 5771
imp 656 5772
all 5773
+ 1316 3082
= 5775 8
+ 1369 3134
= 5777 213
imp 5776 5778
imp 669 5779
all 5780
all 5781
+ 5742 96
= 5783 8
+ 51 5742
+ 5785 451
= 5786 213
imp 5784 5787
imp 669 5788
all 5789
all 5790
all 5791
spec 691 1280 692
spec 5792 3046 5793
spec 5782 1 5794
spec 5774 5569 5795
spec 5767 8 5796
mp 656 5797 698
+ 1279 3045
= 5799 5568
+ 1288 3053
= 5801 5575
+ 1397 3161
= 5803 5648
imp 5802 5804
imp 656 5805
+ 1301 3069
= 5807 8
+ 1405 3169
= 5809 664
imp 5808 5810
imp 656 5811
all 5812
+ 1315 3081
= 5814 8
+ 1414 3177
= 5816 213
imp 5815 5817
imp 669 5818
all 5819
all 5820
+ 5741 96
= 5822 8
+ 51 5741
+ 5824 451
= 5825 213
imp 5823 5826
imp 669 5827
all 5828
all 5829
all 5830
spec 691 1279 692
spec 5831 3045 5832
spec 5821 1 5833
spec 5813 5568 5834
spec 5806 20 5835
mp 656 5836 698
+ 1437 3204
= 5838 5675
imp 3909 5839
imp 378 5840
+ 1442 3212
= 5842 415
imp 3915 5843
imp 378 5844
all 5845
+ 1448 3220
= 5847 213
imp 3922 5848
imp 420 5849
all 5850
all 5851
+ 55 997
+ 5853 451
= 5854 213
imp 1125 5855
imp 420 5856
all 5857
all 5858
all 5859
spec 467 745 480
spec 5860 3044 5861
spec 5852 54 5862
spec 5846 3044 5863
spec 5841 96 5864
mp 378 5865 486
mp 3907 5866 3960
mp 5800 5837 5867
mp 5761 5798 5868
mp 5719 5759 5869
= 111 1554
+ 1554 0
= 5157 5872
imp 1483 5873
imp 5871 5874
= 5175 11
imp 3970 5876
imp 3975 5877
all 5878
+ 202 20
= 5880 11
imp 183 5881
imp 3283 5882
all 5883
all 5884
spec 190 96 226
spec 5885 111 5886
spec 5879 1282 5887
spec 5875 3048 5888
mp 1473 5889 1617
mp 3276 5890 3368
subst 5703 5717 5571 5870 5891
mp 5702 5716 5892
subst 5567 5572 5221 5701 5893
spec 193 323 226
subst 5564 5565 5221 5894 5895
mp 5540 5563 5896
mp 2095 5897 2809
subst 5217 5372 5221 5539 5898
subst 5217 5221 5208 5371 5899
mp 5214 5215 5900
intro 5901
mp 5174 5212 5902
= 3999 203
imp 5904 83
all 5905
imp 5906 83
= 5183 4017
imp 5908 83
all 5909
imp 5910 83
imp 2931 5911
imp 5907 5912
= 4011 202
imp 5914 83
all 5915
imp 5916 83
= 4016 5096
imp 5918 83
all 5919
imp 5920 83
imp 92 5921
imp 5917 5922
all 5923
spec 4039 96 4040
spec 5924 240 5925
spec 5913 111 5926
mp 239 5927 226
mp 232 5928 226
mp 5170 5903 5929
mp 5163 5164 5930
intro 5931
mp 256 5156 5932
mp 239 226 5933
mp 241 5148 5934
intro 5935
mp 256 5156 226
mp 239 5936 5937
mp 116 226 5938
intro 5939
+ 4699 111
s 5941
+ 5942 0
= 5943 5941
imp 5944 83
all 5945
imp 5946 83
+ 117 96
spec 143 5948 226
+ 227 203
+ 5950 240
+ 5951 0
= 5952 5941
imp 5953 83
all 5954
imp 5955 83
= 5943 5951
imp 5957 83
all 5958
imp 5959 83
+ 4717 203
s 5961
+ 5962 0
+ 304 202
+ 5964 227
= 5963 5965
imp 5966 83
all 5967
imp 5968 83
+ 5965 0
= 5970 8
imp 5971 83
all 5972
imp 5973 83
= 5963 8
imp 5975 83
all 5976
imp 5977 83
imp 5974 5978
imp 5969 5979
+ 4736 202
s 5981
+ 5982 0
= 5983 20
imp 5984 83
all 5985
imp 5986 83
= 5983 8
imp 5988 83
all 5989
imp 5990 83
imp 92 5991
imp 5987 5992
all 5993
+ 240 111
+ 5995 130
s 5948
spec 109 5997 226
spec 5994 5996 5998
spec 5980 5948 5999
+ 5997 54
= 6001 5996
spec 5958 54 226
+ 5942 54
= 6004 0
+ 379 355
+ 353 6006
+ 352 6007
+ 368 6008
+ 51 6009
= 0 5951
= 5951 0
+ 5221 373
+ 5220 372
= 6014 6009
+ 5230 387
+ 401 355
+ 379 6017
+ 353 6018
+ 195 6019
= 6016 6020
+ 5233 395
+ 51 6020
= 6022 6023
imp 6021 6024
imp 656 6025
+ 5383 409
= 6027 8
+ 5386 413
= 6029 664
imp 6028 6030
imp 656 6031
all 6032
+ 5394 430
= 6034 8
+ 5397 434
= 6036 213
imp 6035 6037
imp 669 6038
all 6039
all 6040
spec 5416 372 5417
spec 6041 1 6042
spec 6033 6009 6043
spec 6026 0 6044
mp 656 6045 698
+ 5219 371
= 6047 6008
+ 5229 386
= 6049 6019
+ 5262 493
+ 51 6019
= 6051 6052
imp 6050 6053
imp 656 6054
+ 5382 408
= 6056 8
+ 5433 502
= 6058 664
imp 6057 6059
imp 656 6060
all 6061
+ 5393 429
= 6063 8
+ 5441 511
= 6065 213
imp 6064 6066
imp 669 6067
all 6068
all 6069
spec 5457 371 5458
spec 6070 1 6071
spec 6062 6008 6072
spec 6055 8 6073
mp 656 6074 698
+ 5218 370
= 6076 6007
+ 5228 385
= 6078 6018
+ 5291 541
+ 55 6018
= 6080 6081
imp 6079 6082
imp 537 6083
+ 5381 407
= 6085 8
+ 5474 550
= 6087 415
imp 6086 6088
imp 537 6089
all 6090
+ 5392 428
= 6092 8
+ 5482 560
= 6094 213
imp 6093 6095
imp 556 6096
all 6097
all 6098
+ 5491 570
= 6100 213
imp 5490 6101
imp 556 6102
all 6103
all 6104
all 6105
spec 586 5218 599
spec 6106 370 6107
spec 6099 54 6108
spec 6091 6007 6109
spec 6084 20 6110
mp 537 6111 605
+ 3037 363
= 6113 6006
+ 3057 381
= 6115 6017
+ 5324 612
+ 55 6017
= 6117 6118
imp 6116 6119
imp 378 6120
+ 3384 403
= 6122 8
+ 5509 621
= 6124 415
imp 6123 6125
imp 378 6126
all 6127
+ 3396 424
= 6129 8
+ 5515 630
= 6131 213
imp 6130 6132
imp 420 6133
all 6134
all 6135
spec 5529 363 5530
spec 6136 54 6137
spec 6128 6006 6138
spec 6121 96 6139
mp 378 6140 486
+ 3245 657
+ 55 355
= 6142 6143
imp 654 6144
imp 378 6145
= 6142 415
imp 663 6147
imp 378 6148
all 6149
= 6142 213
imp 663 6151
imp 420 6152
all 6153
all 6154
spec 3571 54 3572
spec 6155 54 6156
spec 6150 355 6157
spec 6146 111 6158
mp 378 6159 486
mp 654 6160 708
mp 6114 6141 6161
mp 6077 6112 6162
mp 6048 6075 6163
mp 6015 6046 6164
= 5995 5221
= 5950 5541
= 5951 5543
imp 718 6168
imp 6167 6169
= 5964 8
= 5965 11
imp 724 6172
imp 6171 6173
all 6174
+ 729 422
= 6176 8
+ 6176 20
= 6178 11
imp 183 6179
imp 6177 6180
all 6181
all 6182
spec 190 5995 226
spec 6183 130 6184
spec 6175 5221 6185
spec 6170 373 6186
= 5950 0
+ 960 3048
+ 959 3047
= 6190 5220
+ 965 3055
= 6192 5230
+ 969 3062
= 6194 5233
imp 6193 6195
imp 656 6196
+ 975 3071
= 6198 8
+ 979 3074
= 6200 664
imp 6199 6201
imp 656 6202
all 6203
+ 986 3083
= 6205 8
+ 990 3086
= 6207 213
imp 6206 6208
imp 669 6209
all 6210
all 6211
+ 380 446
+ 6213 96
= 6214 8
+ 51 6213
+ 6216 451
= 6217 213
imp 6215 6218
imp 669 6219
all 6220
all 6221
all 6222
spec 691 959 692
spec 6223 3047 6224
spec 6212 1 6225
spec 6204 5220 6226
spec 6197 0 6227
mp 656 6228 698
+ 365 3046
= 6230 5219
+ 383 3054
= 6232 5229
+ 1022 3118
= 6234 5262
imp 6233 6235
imp 656 6236
+ 405 3070
= 6238 8
+ 1030 3126
= 6240 664
imp 6239 6241
imp 656 6242
all 6243
+ 426 3082
= 6245 8
+ 1039 3134
= 6247 213
imp 6246 6248
imp 669 6249
all 6250
all 6251
+ 51 446
+ 6253 451
= 6254 213
imp 519 6255
imp 669 6256
all 6257
all 6258
all 6259
spec 691 365 692
spec 6260 3046 6261
spec 6252 1 6262
spec 6244 5219 6263
spec 6237 8 6264
mp 656 6265 698
+ 364 3045
= 6267 5218
+ 382 3053
= 6269 5228
+ 540 3161
= 6271 5291
imp 6270 6272
imp 656 6273
+ 404 3069
= 6275 8
+ 549 3169
= 6277 664
imp 6276 6278
imp 656 6279
all 6280
+ 425 3081
= 6282 8
+ 559 3177
= 6284 213
imp 6283 6285
imp 669 6286
all 6287
all 6288
spec 869 3045 870
spec 6289 1 6290
spec 6281 5218 6291
spec 6274 20 6292
mp 656 6293 698
+ 611 3204
= 6295 5324
imp 3717 6296
imp 378 6297
+ 620 3212
= 6299 415
imp 3723 6300
imp 378 6301
all 6302
+ 629 3220
= 6304 213
imp 3730 6305
imp 420 6306
all 6307
all 6308
spec 646 3044 647
spec 6309 54 6310
spec 6303 3037 6311
spec 6298 96 6312
mp 378 6313 486
mp 3715 6314 3768
mp 6268 6294 6315
mp 6231 6266 6316
mp 6191 6229 6317
+ 368 965
= 227 6319
+ 6319 0
= 5950 6321
imp 1483 6322
imp 6320 6323
= 5964 11
imp 3970 6325
imp 4874 6326
all 6327
= 729 8
= 5121 11
imp 183 6330
imp 6329 6331
all 6332
all 6333
spec 190 240 226
spec 6334 111 6335
spec 6328 960 6336
spec 6324 3048 6337
mp 1174 6338 1621
mp 3276 6339 3368
subst 6188 6189 5221 6318 6340
mp 6166 6187 6341
mp 714 6342 1871
subst 6012 6013 6010 6165 6343
refl 5996
law 6345
subst 6011 5996 6010 6344 6346
+ 352 5218
+ 368 6348
+ 51 6349
+ 6350 1278
+ 6349 1277
= 6352 6009
+ 353 5228
+ 195 6354
+ 6355 1287
= 6356 6020
+ 51 6355
+ 6358 1293
= 6359 6023
imp 6357 6360
imp 656 6361
+ 379 5381
+ 369 6363
+ 6364 1300
= 6365 8
+ 51 6364
+ 6367 1306
= 6368 664
imp 6366 6369
imp 656 6370
all 6371
+ 401 5392
+ 354 6373
+ 6374 1314
= 6375 8
+ 51 6374
+ 6377 1320
= 6378 213
imp 6376 6379
imp 669 6380
all 6381
all 6382
+ 421 5404
+ 380 6384
+ 6385 96
= 6386 8
+ 51 6385
+ 6388 451
= 6389 213
imp 6387 6390
imp 669 6391
all 6392
all 6393
all 6394
spec 691 6349 692
spec 6395 1277 6396
spec 6383 1 6397
spec 6372 6009 6398
spec 6362 0 6399
mp 656 6400 698
+ 6348 1276
= 6402 6008
+ 6354 1286
= 6404 6019
+ 51 6354
+ 6406 1351
= 6407 6052
imp 6405 6408
imp 656 6409
+ 6363 1299
= 6411 8
+ 51 6363
+ 6413 1359
= 6414 664
imp 6412 6415
imp 656 6416
all 6417
+ 6373 1313
= 6419 8
+ 51 6373
+ 6421 1368
= 6422 213
imp 6420 6423
imp 669 6424
all 6425
all 6426
+ 6384 96
= 6428 8
+ 51 6384
+ 6430 451
= 6431 213
imp 6429 6432
imp 669 6433
all 6434
all 6435
all 6436
spec 691 6348 692
spec 6437 1276 6438
spec 6427 1 6439
spec 6418 6008 6440
spec 6410 8 6441
mp 656 6442 698
+ 55 5228
+ 6444 1396
= 6445 6081
imp 6079 6446
imp 378 6447
+ 55 5381
+ 6449 1404
= 6450 415
imp 6086 6451
imp 378 6452
all 6453
+ 55 5392
+ 6455 1413
= 6456 213
imp 6093 6457
imp 420 6458
all 6459
all 6460
+ 55 5404
+ 6462 451
= 6463 213
imp 5490 6464
imp 420 6465
all 6466
all 6467
all 6468
spec 467 5218 480
spec 6469 370 6470
spec 6461 54 6471
spec 6454 6007 6472
spec 6448 20 6473
mp 378 6474 486
mp 6077 6475 6162
mp 6403 6443 6476
mp 6353 6401 6477
= 5997 6350
+ 368 6355
= 5942 6480
+ 6480 0
= 6004 6482
imp 1499 6483
imp 6481 6484
= 5962 8
+ 5962 54
= 6487 11
imp 1499 6488
imp 6486 6489
all 6490
= 5982 8
+ 5982 20
= 6493 11
imp 183 6494
imp 6492 6495
all 6496
all 6497
spec 190 5997 226
spec 6498 54 6499
spec 6491 6350 6500
spec 6485 1278 6501
= 5942 0
+ 54 5948
+ 54 5941
= 6505 0
+ 352 5568
+ 368 6507
+ 51 6508
+ 1278 6509
+ 1277 6508
= 6511 6349
+ 353 5575
+ 195 6513
+ 1287 6514
= 6515 6355
+ 51 6514
+ 1293 6517
= 6518 6358
imp 6516 6519
imp 656 6520
+ 379 5585
+ 369 6522
+ 1300 6523
= 6524 8
+ 51 6523
+ 1306 6526
= 6527 664
imp 6525 6528
imp 656 6529
all 6530
+ 401 5596
+ 354 6532
+ 1314 6533
= 6534 8
+ 51 6533
+ 1320 6536
= 6537 213
imp 6535 6538
imp 669 6539
all 6540
all 6541
spec 1340 6508 1341
spec 6542 1 6543
spec 6531 6349 6544
spec 6521 0 6545
mp 656 6546 698
+ 1276 6507
= 6548 6348
+ 1286 6513
= 6550 6354
+ 51 6513
+ 1351 6552
= 6553 6406
imp 6551 6554
imp 656 6555
+ 1299 6522
= 6557 8
+ 51 6522
+ 1359 6559
= 6560 664
imp 6558 6561
imp 656 6562
all 6563
+ 1313 6532
= 6565 8
+ 51 6532
+ 1368 6567
= 6568 213
imp 6566 6569
imp 669 6570
all 6571
all 6572
spec 1385 6507 1386
spec 6573 1 6574
spec 6564 6348 6575
spec 6556 8 6576
mp 656 6577 698
+ 55 5575
+ 1396 6579
= 6580 6444
imp 5647 6581
imp 537 6582
+ 55 5585
+ 1404 6584
= 6585 415
imp 5654 6586
imp 537 6587
all 6588
+ 55 5596
+ 1413 6590
= 6591 213
imp 5662 6592
imp 556 6593
all 6594
all 6595
spec 1766 5568 1767
spec 6596 54 6597
spec 6589 5218 6598
spec 6583 20 6599
mp 537 6600 605
mp 5645 6601 5698
mp 6549 6578 6602
mp 6512 6547 6603
= 5948 6509
= 5941 0
= 6505 1478
imp 6606 6607
imp 1476 6608
= 5961 0
+ 54 5961
= 6611 11
imp 6610 6612
imp 1482 6613
all 6614
spec 1493 5948 1494
spec 6615 1278 6616
spec 6609 6509 6617
mp 1474 6618 1552
+ 3613 1282
+ 3612 1281
= 6621 6508
+ 3618 1290
= 6623 6514
+ 3621 1294
= 6625 6517
imp 6624 6626
imp 656 6627
+ 3627 1303
= 6629 8
+ 3630 1307
= 6631 664
imp 6630 6632
imp 656 6633
all 6634
+ 3637 1317
= 6636 8
+ 3640 1321
= 6638 213
imp 6637 6639
imp 669 6640
all 6641
all 6642
+ 421 3095
+ 380 6644
+ 6645 96
= 6646 8
+ 51 6645
+ 6648 451
= 6649 213
imp 6647 6650
imp 669 6651
all 6652
all 6653
all 6654
spec 691 3612 692
spec 6655 1281 6656
spec 6643 1 6657
spec 6635 6508 6658
spec 6628 0 6659
mp 656 6660 698
+ 3611 1280
= 6662 6507
+ 3617 1289
= 6664 6513
+ 3656 1352
= 6666 6552
imp 6665 6667
imp 656 6668
+ 3626 1302
= 6670 8
+ 3663 1360
= 6672 664
imp 6671 6673
imp 656 6674
all 6675
+ 3636 1316
= 6677 8
+ 3671 1369
= 6679 213
imp 6678 6680
imp 669 6681
all 6682
all 6683
+ 6644 96
= 6685 8
+ 51 6644
+ 6687 451
= 6688 213
imp 6686 6689
imp 669 6690
all 6691
all 6692
all 6693
spec 691 3611 692
spec 6694 1280 6695
spec 6684 1 6696
spec 6676 6507 6697
spec 6669 8 6698
mp 656 6699 698
+ 3045 1279
= 6701 5568
+ 3053 1288
= 6703 5575
+ 3687 1397
= 6705 6579
imp 6704 6706
imp 378 6707
+ 3069 1301
= 6709 8
+ 3694 1405
= 6711 415
imp 6710 6712
imp 378 6713
all 6714
+ 3081 1315
= 6716 8
+ 3702 1414
= 6718 213
imp 6717 6719
imp 420 6720
all 6721
all 6722
+ 55 3095
+ 6724 451
= 6725 213
imp 3185 6726
imp 420 6727
all 6728
all 6729
all 6730
spec 467 3045 480
spec 6731 1279 6732
spec 6723 54 6733
spec 6715 5568 6734
spec 6708 20 6735
mp 378 6736 486
+ 3204 1437
= 6738 5675
imp 5020 6739
imp 537 6740
+ 3212 1442
= 6742 415
imp 5026 6743
imp 537 6744
all 6745
+ 3220 1448
= 6747 213
imp 5033 6748
imp 556 6749
all 6750
all 6751
spec 5345 745 5346
spec 6752 54 6753
spec 6746 3044 6754
spec 6741 96 6755
mp 537 6756 605
mp 5018 6757 5063
mp 6702 6737 6758
mp 6663 6700 6759
mp 6622 6661 6760
+ 368 3618
= 4699 6762
+ 6762 0
= 5941 6764
imp 1477 6765
imp 6763 6766
= 4717 8
= 5961 11
imp 1483 6769
imp 6768 6770
all 6771
= 4736 8
+ 4736 20
= 6774 11
imp 183 6775
imp 6773 6776
all 6777
all 6778
spec 190 117 226
spec 6779 96 6780
spec 6772 3613 6781
spec 6767 1282 6782
mp 4917 6783 5080
mp 1473 6784 1617
subst 6606 6620 6509 6761 6785
mp 6605 6619 6786
subst 6506 6510 6350 6604 6787
spec 193 5948 226
subst 6503 6504 6350 6788 6789
mp 6479 6502 6790
mp 1474 6791 1552
subst 6005 6351 6010 6478 6792
subst 6005 6010 5996 6347 6793
mp 6002 6003 6794
intro 6795
mp 5960 6000 6796
+ 5950 0
= 6798 4699
imp 6799 83
all 6800
imp 6801 83
+ 5964 0
= 6803 4717
imp 6804 83
all 6805
imp 6806 83
+ 4717 8
= 5970 6808
imp 6809 83
all 6810
imp 6811 83
imp 266 6812
imp 6807 6813
+ 6176 0
= 6815 4736
imp 6816 83
all 6817
imp 6818 83
+ 6178 0
+ 4736 8
= 6820 6821
imp 6822 83
all 6823
imp 6824 83
imp 92 6825
imp 6819 6826
all 6827
+ 2847 442
+ 6829 0
= 6830 96
imp 6831 83
all 6832
imp 6833 83
+ 6829 20
+ 6835 0
= 6836 119
imp 6837 83
all 6838
imp 6839 83
imp 92 6840
imp 6834 6841
all 6842
all 6843
spec 128 5995 226
spec 6844 117 6845
spec 6828 130 6846
spec 6814 96 6847
= 2927 202
imp 6849 83
all 6850
imp 6851 83
= 6803 5096
imp 6853 83
all 6854
imp 6855 83
imp 4690 6856
imp 6852 6857
= 5116 422
imp 6859 83
all 6860
imp 6861 83
= 5122 5108
imp 6863 83
all 6864
imp 6865 83
imp 92 6866
imp 6862 6867
all 6868
+ 2847 0
= 6870 96
imp 6871 83
all 6872
imp 6873 83
+ 2847 20
+ 6875 0
= 6876 119
imp 6877 83
all 6878
imp 6879 83
imp 92 6880
imp 6874 6881
all 6882
all 6883
spec 128 240 226
spec 6884 111 6885
spec 6869 111 6886
spec 6858 20 6887
mp 232 6888 226
mp 253 6889 226
mp 6802 6848 6890
mp 261 6891 226
mp 5956 6797 6892
mp 5947 5949 6893
intro 6894
mp 262 274 6895
intro 6896
mp 253 6897 4053
mp 116 226 6898
intro 6899
+ 2982 8
+ 6901 240
+ 6902 0
= 6903 4058
imp 6904 83
all 6905
imp 6906 83
= 4060 6902
imp 6908 83
all 6909
imp 6910 83
+ 2975 20
+ 6912 227
= 4079 6913
imp 6914 83
all 6915
imp 6916 83
+ 6913 0
= 6918 8
imp 6919 83
all 6920
imp 6921 83
imp 6922 4087
imp 6917 6923
+ 8 96
+ 6925 0
+ 6926 130
spec 4104 6927 4106
spec 6924 4066 6928
+ 4105 1
= 6930 6927
spec 6909 1 226
+ 4059 1
= 6933 0
= 0 6902
= 6902 0
+ 351 1280
+ 55 6937
+ 6938 373
+ 6937 372
= 6940 2126
+ 352 1289
+ 6942 387
= 6943 2132
+ 55 6942
+ 6945 395
= 6946 2135
imp 6944 6947
imp 378 6948
+ 353 1302
+ 6950 409
= 6951 8
+ 55 6950
+ 6953 413
= 6954 415
imp 6952 6955
imp 378 6956
all 6957
+ 379 1316
+ 6959 430
= 6960 8
+ 55 6959
+ 6962 434
= 6963 213
imp 6961 6964
imp 420 6965
all 6966
all 6967
+ 401 5742
+ 6969 96
= 6970 8
+ 55 6969
+ 6972 451
= 6973 213
imp 6971 6974
imp 420 6975
all 6976
all 6977
all 6978
spec 467 6937 480
spec 6979 372 6980
spec 6968 54 6981
spec 6958 2126 6982
spec 6949 0 6983
mp 378 6984 486
+ 1280 371
= 6986 2125
+ 1289 386
= 6988 2131
+ 55 1289
+ 6990 493
= 6991 2178
imp 6989 6992
imp 378 6993
+ 1302 408
= 6995 8
+ 55 1302
+ 6997 502
= 6998 415
imp 6996 6999
imp 378 7000
all 7001
+ 1316 429
= 7003 8
+ 55 1316
+ 7005 511
= 7006 213
imp 7004 7007
imp 420 7008
all 7009
all 7010
+ 55 5742
+ 7012 451
= 7013 213
imp 5784 7014
imp 420 7015
all 7016
all 7017
all 7018
spec 467 1280 480
spec 7019 371 7020
spec 7011 54 7021
spec 7002 2125 7022
spec 6994 8 7023
mp 378 7024 486
+ 1279 370
= 7026 364
+ 1288 385
= 7028 382
+ 1397 541
= 7030 2217
imp 7029 7031
imp 537 7032
+ 1301 407
= 7034 8
+ 1405 550
= 7036 415
imp 7035 7037
imp 537 7038
all 7039
+ 1315 428
= 7041 8
+ 1414 560
= 7043 213
imp 7042 7044
imp 556 7045
all 7046
all 7047
+ 5824 570
= 7049 213
imp 5823 7050
imp 556 7051
all 7052
all 7053
all 7054
spec 586 1279 599
spec 7055 370 7056
spec 7048 54 7057
spec 7040 364 7058
spec 7033 20 7059
mp 537 7060 605
+ 1437 612
= 7062 611
imp 1104 7063
imp 378 7064
+ 1442 621
= 7066 415
imp 1110 7067
imp 378 7068
all 7069
+ 1448 630
= 7071 213
imp 1117 7072
imp 420 7073
all 7074
all 7075
spec 5860 363 5861
spec 7076 54 7077
spec 7070 363 7078
spec 7065 96 7079
mp 378 7080 486
mp 1102 7081 1169
mp 7027 7061 7082
mp 6987 7025 7083
mp 6941 6985 7084
= 6926 6938
+ 351 6942
= 6901 7087
+ 7087 0
= 6902 7089
imp 718 7090
imp 7088 7091
= 6912 8
= 6913 11
imp 724 7094
imp 7093 7095
all 7096
+ 2994 96
= 7098 8
+ 7098 20
= 7100 11
imp 183 7101
imp 7099 7102
all 7103
all 7104
spec 190 6926 226
spec 7105 130 7106
spec 7097 6938 7107
spec 7092 373 7108
= 6901 0
+ 51 6937
+ 7111 749
+ 6937 748
= 7113 6937
+ 6942 756
= 7115 6942
+ 51 6942
+ 7117 760
= 7118 6945
imp 7116 7119
imp 537 7120
+ 6950 768
= 7122 8
+ 51 6950
+ 7124 772
= 7125 415
imp 7123 7126
imp 537 7127
all 7128
+ 6959 781
= 7130 8
+ 51 6959
+ 7132 785
= 7133 213
imp 7131 7134
imp 556 7135
all 7136
all 7137
+ 51 6969
+ 7139 570
= 7140 213
imp 6971 7141
imp 556 7142
all 7143
all 7144
all 7145
spec 586 6937 599
spec 7146 748 7147
spec 7138 54 7148
spec 7129 6937 7149
spec 7121 0 7150
mp 537 7151 605
+ 1280 747
= 7153 1280
+ 1289 755
= 7155 1289
+ 6990 810
= 7157 6990
imp 7156 7158
imp 378 7159
+ 1302 767
= 7161 8
+ 6997 817
= 7163 415
imp 7162 7164
imp 378 7165
all 7166
+ 1316 780
= 7168 8
+ 7005 825
= 7170 213
imp 7169 7171
imp 420 7172
all 7173
all 7174
spec 7019 747 7020
spec 7175 54 7176
spec 7167 1280 7177
spec 7160 8 7178
mp 378 7179 486
+ 1279 746
= 7181 1279
+ 1288 754
= 7183 1288
+ 1397 841
= 7185 1397
imp 7184 7186
imp 656 7187
+ 1301 766
= 7189 8
+ 1405 848
= 7191 664
imp 7190 7192
imp 656 7193
all 7194
+ 1315 779
= 7196 8
+ 1414 856
= 7198 213
imp 7197 7199
imp 669 7200
all 7201
all 7202
spec 5831 746 5832
spec 7203 1 7204
spec 7195 1279 7205
spec 7188 20 7206
mp 656 7207 698
+ 1437 880
= 7209 1437
imp 2702 7210
imp 378 7211
+ 1442 887
= 7213 415
imp 2708 7214
imp 378 7215
all 7216
+ 1448 895
= 7218 213
imp 2715 7219
imp 420 7220
all 7221
all 7222
spec 5860 745 5861
spec 7223 54 7224
spec 7217 745 7225
spec 7212 96 7226
mp 378 7227 486
mp 2700 7228 2746
mp 7182 7208 7229
mp 7154 7180 7230
mp 7114 7152 7231
= 6925 7111
+ 368 6942
= 2982 7234
+ 7234 0
= 6901 7236
imp 88 7237
imp 7235 7238
= 2975 8
= 6912 11
imp 183 7241
imp 7240 7242
all 7243
= 2994 8
+ 2994 20
= 7246 11
imp 183 7247
imp 7245 7248
all 7249
all 7250
spec 190 6925 226
spec 7251 0 7252
spec 7244 7111 7253
spec 7239 749 7254
= 2982 0
+ 958 1282
+ 957 1281
= 7258 6937
+ 964 1290
= 7260 6942
+ 968 1294
= 7262 7117
imp 7261 7263
imp 656 7264
+ 974 1303
= 7266 8
+ 978 1307
= 7268 664
imp 7267 7269
imp 656 7270
all 7271
+ 985 1317
= 7273 8
+ 989 1321
= 7275 213
imp 7274 7276
imp 669 7277
all 7278
all 7279
spec 1010 1281 1011
spec 7280 1 7281
spec 7272 6937 7282
spec 7265 0 7283
mp 656 7284 698
+ 747 1280
= 7286 1280
+ 755 1289
= 7288 1289
+ 1021 1352
= 7290 6990
imp 7289 7291
imp 378 7292
+ 767 1302
= 7294 8
+ 1029 1360
= 7296 415
imp 7295 7297
imp 378 7298
all 7299
+ 780 1316
= 7301 8
+ 1038 1369
= 7303 213
imp 7302 7304
imp 420 7305
all 7306
all 7307
spec 1055 1280 1056
spec 7308 54 7309
spec 7300 1280 7310
spec 7293 8 7311
mp 378 7312 486
+ 841 1397
= 7314 1397
imp 4460 7315
imp 656 7316
+ 848 1405
= 7318 664
imp 4466 7319
imp 656 7320
all 7321
+ 856 1414
= 7323 213
imp 4473 7324
imp 669 7325
all 7326
all 7327
spec 1094 1279 1095
spec 7328 1 7329
spec 7322 1279 7330
spec 7317 20 7331
mp 656 7332 698
mp 4458 7333 4505
mp 7287 7313 7334
mp 7259 7285 7335
= 2982 1178
imp 1477 7337
imp 1177 7338
= 2975 11
imp 1483 7340
imp 182 7341
all 7342
spec 1192 96 1193
spec 7343 958 7344
spec 7339 1282 7345
mp 1175 7346 1272
mp 1473 7347 1617
subst 7256 7257 7111 7336 7348
mp 7233 7255 7349
mp 932 7350 1657
subst 7110 7112 6938 7232 7351
mp 7086 7109 7352
mp 714 7353 1871
subst 6936 6939 2127 7085 7354
refl 6927
law 7356
subst 6935 6927 2127 7355 7357
+ 2127 1877
+ 2126 748
= 7360 2126
+ 2132 756
= 7362 2132
+ 2135 1883
= 7364 2135
imp 7363 7365
imp 378 7366
+ 2141 768
= 7368 8
+ 2144 1895
= 7370 415
imp 7369 7371
imp 378 7372
all 7373
+ 2151 781
= 7375 8
+ 2154 1908
= 7377 213
imp 7376 7378
imp 420 7379
all 7380
all 7381
spec 4149 748 4150
spec 7382 54 7383
spec 7374 2126 7384
spec 7367 0 7385
mp 378 7386 486
+ 2125 747
= 7388 2125
+ 2131 755
= 7390 2131
+ 2178 810
= 7392 2178
imp 7391 7393
imp 378 7394
+ 2140 767
= 7396 8
+ 2185 817
= 7398 415
imp 7397 7399
imp 378 7400
all 7401
+ 2150 780
= 7403 8
+ 2193 825
= 7405 213
imp 7404 7406
imp 420 7407
all 7408
all 7409
spec 4188 747 4189
spec 7410 54 7411
spec 7402 2125 7412
spec 7395 8 7413
mp 378 7414 486
+ 2217 841
= 7416 2217
imp 840 7417
imp 378 7418
+ 2224 848
= 7420 415
imp 847 7421
imp 378 7422
all 7423
+ 2232 856
= 7425 213
imp 855 7426
imp 420 7427
all 7428
all 7429
spec 4217 746 4218
spec 7430 54 7431
spec 7424 364 7432
spec 7419 20 7433
mp 378 7434 486
mp 838 7435 928
mp 7389 7415 7436
mp 7361 7387 7437
= 6933 4230
imp 2099 7439
imp 4229 7440
+ 4078 1
= 7442 11
imp 2099 7443
imp 4234 7444
all 7445
spec 4246 1 4247
spec 7446 2127 7447
spec 7441 1877 7448
mp 4227 7449 4632
mp 2095 7450 2809
subst 6934 7359 2127 7438 7451
subst 6934 2127 6927 7358 7452
mp 6931 6932 7453
intro 7454
mp 6911 6929 7455
+ 6901 0
= 7457 4057
imp 7458 83
all 7459
imp 7460 83
+ 6912 0
= 7462 4076
imp 7463 83
all 7464
imp 7465 83
= 6918 4648
imp 7467 83
all 7468
imp 7469 83
imp 266 7470
imp 7466 7471
+ 7098 0
= 7473 4090
imp 7474 83
all 7475
imp 7476 83
+ 7100 0
= 7478 4659
imp 7479 83
all 7480
imp 7481 83
imp 92 7482
imp 7477 7483
all 7484
+ 3013 111
+ 7486 0
= 7487 96
imp 7488 83
all 7489
imp 7490 83
+ 7486 20
+ 7492 0
= 7493 119
imp 7494 83
all 7495
imp 7496 83
imp 92 7497
imp 7491 7498
all 7499
all 7500
spec 128 6926 226
spec 7501 4065 7502
spec 7485 130 7503
spec 7472 96 7504
+ 2982 0
= 7506 275
imp 7507 83
all 7508
imp 7509 83
+ 2975 0
= 7511 299
imp 7512 83
all 7513
imp 7514 83
= 7462 2883
imp 7516 83
all 7517
imp 7518 83
imp 92 7519
imp 7515 7520
+ 2994 0
= 7522 323
imp 7523 83
all 7524
imp 7525 83
+ 7246 0
= 7527 2896
imp 7528 83
all 7529
imp 7530 83
imp 92 7531
imp 7526 7532
all 7533
+ 3013 0
= 7535 96
imp 7536 83
all 7537
imp 7538 83
+ 3013 20
+ 7540 0
= 7541 119
imp 7542 83
all 7543
imp 7544 83
imp 92 7545
imp 7539 7546
all 7547
all 7548
spec 128 6925 226
spec 7549 16 7550
spec 7534 0 7551
spec 7521 20 7552
= 112 20
imp 7554 83
all 7555
imp 7556 83
= 235 8
imp 7558 83
all 7559
imp 7560 83
= 7511 21
imp 7562 83
all 7563
imp 7564 83
imp 7561 7565
imp 101 7566
spec 126 96 2949
spec 7567 8 7568
mp 92 7569 226
imp 1477 7561
spec 94 96 226
spec 7571 8 7572
subst 248 8 96 226 2958
mp 182 7573 7574
mp 7557 7570 7575
mp 7510 7553 7576
mp 4673 7577 4677
mp 7461 7505 7578
mp 261 7579 226
mp 6907 7456 7580
mp 4064 4067 7581
intro 7582
mp 262 274 7583
intro 7584
mp 248 7585 5141
mp 116 226 7586
intro 7587
mp 257 6900 7588
intro 7589
dne 7590
intro 7591
imp 239 83
spec 4696 96 4697
+ 203 111
s 7595
+ 7596 0
= 7597 7595
imp 7598 83
all 7599
imp 7600 83
spec 143 206 226
= 6798 7595
imp 7603 83
all 7604
imp 7605 83
= 7597 5950
imp 7607 83
all 7608
imp 7609 83
s 204
+ 7611 0
= 7612 5964
imp 7613 83
all 7614
imp 7615 83
= 6803 8
imp 7617 83
all 7618
imp 7619 83
= 7612 8
imp 7621 83
all 7622
imp 7623 83
imp 7620 7624
imp 7616 7625
+ 422 202
s 7627
+ 7628 0
= 7629 20
imp 7630 83
all 7631
imp 7632 83
= 7629 8
imp 7634 83
all 7635
imp 7636 83
imp 92 7637
imp 7633 7638
all 7639
s 206
spec 109 7641 226
spec 7640 5995 7642
spec 7626 206 7643
+ 7641 1
= 7645 5995
spec 7608 1 226
+ 7596 1
= 7648 0
= 0 5950
refl 5995
law 7651
subst 7650 5995 5221 6341 7652
= 7641 5221
= 7596 5541
= 7648 5543
imp 2099 7656
imp 7655 7657
= 7611 8
+ 7611 1
= 7660 11
imp 2099 7661
imp 7659 7662
all 7663
= 7628 8
+ 7628 20
= 7666 11
imp 183 7667
imp 7665 7668
all 7669
all 7670
spec 190 7641 226
spec 7671 1 7672
spec 7664 5221 7673
spec 7658 1877 7674
= 7596 0
+ 54 206
+ 54 7595
= 7678 0
= 206 5571
= 7595 0
= 7678 1478
imp 7681 7682
imp 1476 7683
= 204 0
+ 54 204
= 7686 11
imp 7685 7687
imp 1482 7688
all 7689
spec 1493 206 1494
spec 7690 1278 7691
spec 7684 5571 7692
mp 1474 7693 1552
+ 3048 1282
+ 3047 1281
= 7696 5570
+ 3055 1290
= 7698 5577
+ 3062 1294
= 7700 5580
imp 7699 7701
imp 656 7702
+ 3071 1303
= 7704 8
+ 3074 1307
= 7706 664
imp 7705 7707
imp 656 7708
all 7709
+ 3083 1317
= 7711 8
+ 3086 1321
= 7713 213
imp 7712 7714
imp 669 7715
all 7716
all 7717
spec 3107 1281 3108
spec 7718 1 7719
spec 7710 5570 7720
spec 7703 0 7721
mp 656 7722 698
+ 3046 1280
= 7724 5569
+ 3054 1289
= 7726 5576
+ 3118 1352
= 7728 5617
imp 7727 7729
imp 656 7730
+ 3070 1302
= 7732 8
+ 3126 1360
= 7734 664
imp 7733 7735
imp 656 7736
all 7737
+ 3082 1316
= 7739 8
+ 3134 1369
= 7741 213
imp 7740 7742
imp 669 7743
all 7744
all 7745
spec 3150 1280 3151
spec 7746 1 7747
spec 7738 5569 7748
spec 7731 8 7749
mp 656 7750 698
+ 3161 1397
= 7752 5648
imp 6704 7753
imp 656 7754
+ 3169 1405
= 7756 664
imp 6710 7757
imp 656 7758
all 7759
+ 3177 1414
= 7761 213
imp 6717 7762
imp 669 7763
all 7764
all 7765
spec 5316 1279 5317
spec 7766 1 7767
spec 7760 5568 7768
spec 7755 20 7769
mp 656 7770 698
mp 6702 7771 6758
mp 7725 7751 7772
mp 7697 7723 7773
= 7595 3279
imp 1477 7775
imp 3278 7776
= 204 11
imp 1483 7778
imp 3283 7779
all 7780
spec 3294 96 3295
spec 7781 3048 7782
spec 7777 1282 7783
mp 3276 7784 3368
mp 1473 7785 1617
subst 7681 7695 5571 7774 7786
mp 7680 7694 7787
subst 7679 5572 5221 5701 7788
spec 193 206 226
subst 7676 7677 5221 7789 7790
mp 7654 7675 7791
mp 2095 7792 2809
subst 7649 5372 5221 5539 7793
subst 7649 5221 5995 7653 7794
mp 7646 7647 7795
intro 7796
mp 7610 7644 7797
spec 6858 96 6887
mp 232 7799 226
mp 239 7800 226
mp 7606 7798 7801
mp 7601 7602 7802
intro 7803
mp 7593 7594 7804
mp 232 226 7805
mp 233 7592 7806
mp 116 226 7807
intro 7808
mp 256 5940 7809
intro 7810
dne 7811
intro 7812
imp 255 83
imp 249 7814
mp 255 226 226
intro 7816
intro 7817
mp 7815 226 7818
intro 7819
dne 7820
mp 255 7813 7821
intro 7822
mp 249 226 226
intro 7824
intro 7825
mp 7815 226 7826
intro 7827
dne 7828
mp 249 7823 7829
intro 7830
imp 242 83
imp 234 7832
mp 242 226 226
intro 7834
intro 7835
mp 7833 226 7836
intro 7837
dne 7838
mp 242 7831 7839
intro 7840
mp 234 226 226
intro 7842
intro 7843
mp 7833 226 7844
intro 7845
dne 7846
mp 234 7841 7847
intro 7848
mp 225 226 7849
imp 174 83
spec 180 0 226
spec 179 8 7852
+ 96 227
+ 7854 8
+ 7855 20
s 7856
+ 7857 0
= 7858 7856
imp 7859 83
all 7860
imp 7861 83
+ 20 240
+ 7863 0
+ 7864 8
spec 143 7865 226
+ 117 240
+ 7867 9
+ 7868 0
= 7869 7856
imp 7870 83
all 7871
imp 7872 83
= 7858 7868
imp 7874 83
all 7875
imp 7876 83
+ 111 304
+ 7878 20
+ 7879 96
s 7880
+ 7881 0
+ 4699 227
+ 7883 130
= 7882 7884
imp 7885 83
all 7886
imp 7887 83
+ 7884 0
= 7889 8
imp 7890 83
all 7891
imp 7892 83
= 7882 8
imp 7894 83
all 7895
imp 7896 83
imp 7893 7897
imp 7888 7898
+ 203 729
+ 7900 96
+ 7901 111
s 7902
+ 7903 0
= 7904 20
imp 7905 83
all 7906
imp 7907 83
= 7904 8
imp 7909 83
all 7910
imp 7911 83
imp 92 7912
imp 7908 7913
all 7914
+ 119 130
+ 7916 147
s 7865
spec 109 7918 226
spec 7915 7917 7919
spec 7899 7865 7920
+ 7918 1
= 7922 7917
spec 7875 1 226
+ 7857 1
= 7925 0
= 0 7868
= 7868 0
+ 51 2126
+ 55 1277
+ 7929 7930
+ 51 2132
+ 55 1287
+ 7932 7933
= 7934 397
imp 4118 7935
imp 537 7936
+ 51 2141
+ 55 1300
+ 7938 7939
= 7940 415
imp 4124 7941
imp 537 7942
all 7943
+ 51 2151
+ 55 1314
+ 7945 7946
= 7947 213
imp 4131 7948
imp 556 7949
all 7950
all 7951
+ 51 4139
+ 7953 570
= 7954 213
imp 4141 7955
imp 556 7956
all 7957
all 7958
all 7959
spec 586 2126 599
spec 7960 1277 7961
spec 7952 54 7962
spec 7944 359 7963
spec 7937 0 7964
mp 537 7965 605
mp 4116 7966 4225
= 147 7930
= 7916 7929
+ 368 2132
= 7867 7970
= 9 0
+ 7970 0
= 7868 7973
imp 7972 7974
imp 7971 7975
= 7883 8
= 130 0
= 7884 11
imp 7978 7979
imp 7977 7980
all 7981
+ 4717 304
= 7983 8
+ 7983 20
= 7985 11
imp 183 7986
imp 7984 7987
all 7988
all 7989
spec 190 7916 226
spec 7990 147 7991
spec 7982 7929 7992
spec 7976 7930 7993
= 7867 0
+ 7111 373
+ 7117 395
= 7997 7932
imp 6944 7998
imp 656 7999
+ 7124 413
= 8001 664
imp 6952 8002
imp 656 8003
all 8004
+ 7132 434
= 8006 213
imp 6961 8007
imp 669 8008
all 8009
all 8010
+ 7139 451
= 8012 213
imp 6971 8013
imp 669 8014
all 8015
all 8016
all 8017
spec 691 6937 692
spec 8018 372 8019
spec 8011 1 8020
spec 8005 2126 8021
spec 8000 0 8022
mp 656 8023 698
mp 6941 8024 7084
= 119 7111
= 117 7234
= 7867 7236
imp 718 8028
imp 8027 8029
= 4699 8
= 7883 11
imp 724 8032
imp 8031 8033
all 8034
+ 4717 20
= 8036 11
imp 183 8037
imp 6768 8038
all 8039
all 8040
spec 190 119 226
spec 8041 130 8042
spec 8035 7111 8043
spec 8030 373 8044
= 117 0
+ 1282 958
+ 1281 957
= 8048 6937
+ 1290 964
= 8050 6942
+ 1294 968
= 8052 7117
imp 8051 8053
imp 656 8054
+ 1303 974
= 8056 8
+ 1307 978
= 8058 664
imp 8057 8059
imp 656 8060
all 8061
+ 1317 985
= 8063 8
+ 1321 989
= 8065 213
imp 8064 8066
imp 669 8067
all 8068
all 8069
spec 5753 957 5754
spec 8070 1 8071
spec 8062 6937 8072
spec 8055 0 8073
mp 656 8074 698
+ 1352 1021
= 8076 6990
imp 7156 8077
imp 537 8078
+ 1360 1029
= 8080 415
imp 7162 8081
imp 537 8082
all 8083
+ 1369 1038
= 8085 213
imp 7169 8086
imp 556 8087
all 8088
all 8089
+ 5785 570
= 8091 213
imp 5784 8092
imp 556 8093
all 8094
all 8095
all 8096
spec 586 1280 599
spec 8097 747 8098
spec 8090 54 8099
spec 8084 1280 8100
spec 8079 8 8101
mp 537 8102 605
mp 7154 8103 7230
mp 8049 8075 8104
= 117 5872
imp 183 8106
imp 5871 8107
= 4699 11
imp 1806 8109
imp 3975 8110
all 8111
spec 5885 8 5886
spec 8112 1282 8113
spec 8108 958 8114
mp 1473 8115 1617
mp 1175 8116 1272
subst 8046 8047 7111 8105 8117
mp 8026 8045 8118
mp 714 8119 1871
subst 7995 7996 7929 8025 8120
mp 7969 7994 8121
+ 54 8
= 8123 0
+ 1278 749
+ 1277 748
= 8126 1277
+ 1287 756
= 8128 1287
+ 1293 760
= 8130 7933
imp 8129 8131
imp 537 8132
+ 1300 768
= 8134 8
+ 1306 772
= 8136 415
imp 8135 8137
imp 537 8138
all 8139
+ 1314 781
= 8141 8
+ 1320 785
= 8143 213
imp 8142 8144
imp 556 8145
all 8146
all 8147
spec 2167 748 2168
spec 8148 54 8149
spec 8140 1277 8150
spec 8133 0 8151
mp 537 8152 605
+ 1276 747
= 8154 1276
+ 1286 755
= 8156 1286
+ 1351 810
= 8158 1351
imp 8157 8159
imp 656 8160
+ 1299 767
= 8162 8
+ 1359 817
= 8164 664
imp 8163 8165
imp 656 8166
all 8167
+ 1313 780
= 8169 8
+ 1368 825
= 8171 213
imp 8170 8172
imp 669 8173
all 8174
all 8175
spec 1385 747 1386
spec 8176 1 8177
spec 8168 1276 8178
spec 8161 8 8179
mp 656 8180 698
+ 1396 841
= 8182 1396
imp 1737 8183
imp 656 8184
+ 1404 848
= 8186 664
imp 1744 8187
imp 656 8188
all 8189
+ 1413 856
= 8191 213
imp 1752 8192
imp 669 8193
all 8194
all 8195
spec 1430 746 1431
spec 8196 1 8197
spec 8190 370 8198
spec 8185 20 8199
mp 656 8200 698
mp 1735 8201 1801
mp 8155 8181 8202
mp 8127 8153 8203
= 8123 1478
imp 88 8205
imp 1476 8206
spec 1493 0 1494
spec 1492 1278 8208
spec 8207 749 8209
mp 1474 8210 1552
mp 932 8211 1657
subst 8124 8125 7930 8204 8212
spec 193 0 226
subst 7972 192 7930 8213 8214
mp 7968 8122 8215
subst 7928 7931 360 7967 8216
refl 7917
law 8218
subst 7927 7917 360 8217 8219
= 7918 360
= 7857 2097
= 7925 2100
imp 2099 8223
imp 8222 8224
= 7881 8
+ 7881 1
= 8227 11
imp 2099 8228
imp 8226 8229
all 8230
= 7903 8
+ 7903 20
= 8233 11
imp 183 8234
imp 8232 8235
all 8236
all 8237
spec 190 7918 226
spec 8238 1 8239
spec 8231 360 8240
spec 8225 1877 8241
= 7857 0
+ 54 7865
+ 54 7856
= 8245 0
= 7865 2127
= 7856 0
= 8245 1478
imp 8248 8249
imp 1476 8250
= 7880 0
+ 54 7880
= 8253 11
imp 8252 8254
imp 1482 8255
all 8256
spec 1493 7865 1494
spec 8257 1278 8258
spec 8251 2127 8259
mp 1474 8260 1552
+ 368 2125
+ 55 8262
+ 8263 958
+ 8262 957
= 8265 2126
+ 195 2131
+ 8267 964
= 8268 2132
+ 55 8267
+ 8270 968
= 8271 2135
imp 8269 8272
imp 378 8273
+ 369 2140
+ 8275 974
= 8276 8
+ 55 8275
+ 8278 978
= 8279 415
imp 8277 8280
imp 378 8281
all 8282
+ 354 2150
+ 8284 985
= 8285 8
+ 55 8284
+ 8287 989
= 8288 213
imp 8286 8289
imp 420 8290
all 8291
all 8292
+ 380 4138
+ 8294 96
= 8295 8
+ 55 8294
+ 8297 451
= 8298 213
imp 8296 8299
imp 420 8300
all 8301
all 8302
all 8303
spec 467 8262 480
spec 8304 957 8305
spec 8293 54 8306
spec 8283 2126 8307
spec 8274 0 8308
mp 378 8309 486
+ 51 2131
+ 8311 1021
= 8312 2178
imp 7391 8313
imp 537 8314
+ 51 2140
+ 8316 1029
= 8317 415
imp 7397 8318
imp 537 8319
all 8320
+ 51 2150
+ 8322 1038
= 8323 213
imp 7404 8324
imp 556 8325
all 8326
all 8327
+ 51 4138
+ 8329 570
= 8330 213
imp 4180 8331
imp 556 8332
all 8333
all 8334
all 8335
spec 586 2125 599
spec 8336 747 8337
spec 8328 54 8338
spec 8321 2125 8339
spec 8315 8 8340
mp 537 8341 605
mp 7389 8342 7436
mp 8266 8310 8343
= 7864 8263
+ 351 8267
= 7855 8346
+ 8346 0
= 7856 8348
imp 183 8349
imp 8347 8350
= 7879 8
= 7880 11
imp 1806 8353
imp 8352 8354
all 8355
= 7901 8
+ 7901 20
= 8358 11
imp 183 8359
imp 8357 8360
all 8361
all 8362
spec 190 7864 226
spec 8363 8 8364
spec 8356 8263 8365
spec 8351 958 8366
= 7855 0
+ 51 8262
+ 8369 749
+ 8262 748
= 8371 8262
+ 8267 756
= 8373 8267
+ 51 8267
+ 8375 760
= 8376 8270
imp 8374 8377
imp 537 8378
+ 8275 768
= 8380 8
+ 51 8275
+ 8382 772
= 8383 415
imp 8381 8384
imp 537 8385
all 8386
+ 8284 781
= 8388 8
+ 51 8284
+ 8390 785
= 8391 213
imp 8389 8392
imp 556 8393
all 8394
all 8395
+ 51 8294
+ 8397 570
= 8398 213
imp 8296 8399
imp 556 8400
all 8401
all 8402
all 8403
spec 586 8262 599
spec 8404 748 8405
spec 8396 54 8406
spec 8387 8262 8407
spec 8379 0 8408
mp 537 8409 605
+ 8311 810
= 8411 8311
imp 7391 8412
imp 656 8413
+ 8316 817
= 8415 664
imp 7397 8416
imp 656 8417
all 8418
+ 8322 825
= 8420 213
imp 7404 8421
imp 669 8422
all 8423
all 8424
+ 8329 451
= 8426 213
imp 4180 8427
imp 669 8428
all 8429
all 8430
all 8431
spec 691 2125 692
spec 8432 747 8433
spec 8425 1 8434
spec 8419 2125 8435
spec 8414 8 8436
mp 656 8437 698
mp 7389 8438 7436
mp 8372 8410 8439
= 7863 8369
+ 368 8267
= 7854 8442
+ 8442 0
= 7855 8444
imp 88 8445
imp 8443 8446
= 7878 8
= 7879 11
imp 183 8449
imp 8448 8450
all 8451
= 7900 8
+ 7900 20
= 8454 11
imp 183 8455
imp 8453 8456
all 8457
all 8458
spec 190 7863 226
spec 8459 0 8460
spec 8452 8369 8461
spec 8447 749 8462
= 7854 0
+ 1664 960
+ 1663 959
= 8466 8262
+ 1669 965
= 8468 8267
+ 1672 969
= 8470 8375
imp 8469 8471
imp 656 8472
+ 1678 975
= 8474 8
+ 1681 979
= 8476 664
imp 8475 8477
imp 656 8478
all 8479
+ 1688 986
= 8481 8
+ 1691 990
= 8483 213
imp 8482 8484
imp 669 8485
all 8486
all 8487
spec 3823 959 3824
spec 8488 1 8489
spec 8480 8262 8490
spec 8473 0 8491
mp 656 8492 698
+ 1662 365
= 8494 2125
+ 1668 383
= 8496 2131
+ 1707 1022
= 8498 8311
imp 8497 8499
imp 656 8500
+ 1677 405
= 8502 8
+ 1714 1030
= 8504 664
imp 8503 8505
imp 656 8506
all 8507
+ 1687 426
= 8509 8
+ 1722 1039
= 8511 213
imp 8510 8512
imp 669 8513
all 8514
all 8515
spec 3862 365 3863
spec 8516 1 8517
spec 8508 2125 8518
spec 8501 8 8519
mp 656 8520 698
+ 1738 540
= 8522 2217
imp 1065 8523
imp 378 8524
+ 1745 549
= 8526 415
imp 1071 8527
imp 378 8528
all 8529
+ 1753 559
= 8531 213
imp 1078 8532
imp 420 8533
all 8534
all 8535
spec 3899 364 3900
spec 8536 54 8537
spec 8530 364 8538
spec 8525 20 8539
mp 378 8540 486
mp 1063 8541 1170
mp 8495 8521 8542
mp 8467 8493 8543
= 7854 3966
imp 724 8545
imp 3965 8546
= 7878 11
imp 1182 8548
imp 1187 8549
all 8550
spec 3980 240 3981
spec 8551 1664 8552
spec 8547 960 8553
mp 1805 8554 1867
mp 1174 8555 1621
subst 8464 8465 8369 8544 8556
mp 8441 8463 8557
mp 932 8558 1657
subst 8368 8370 8263 8440 8559
mp 8345 8367 8560
mp 1175 8561 1272
subst 8248 8264 2127 8344 8562
mp 8247 8261 8563
subst 8246 2128 360 2267 8564
spec 193 7865 226
subst 8243 8244 360 8565 8566
mp 8221 8242 8567
mp 2095 8568 2809
subst 7926 1878 360 2094 8569
subst 7926 360 7917 8220 8570
mp 7923 7924 8571
intro 8572
mp 7877 7921 8573
+ 7867 0
= 8575 7855
imp 8576 83
all 8577
imp 8578 83
+ 7883 0
= 8580 7879
imp 8581 83
all 8582
imp 8583 83
+ 7879 8
= 7889 8585
imp 8586 83
all 8587
imp 8588 83
imp 166 8589
imp 8584 8590
+ 7983 0
= 8592 7901
imp 8593 83
all 8594
imp 8595 83
+ 7985 0
+ 7901 8
= 8597 8598
imp 8599 83
all 8600
imp 8601 83
imp 92 8602
imp 8596 8603
all 8604
+ 4736 729
+ 8606 0
= 8607 96
imp 8608 83
all 8609
imp 8610 83
+ 8606 20
+ 8612 0
= 8613 119
imp 8614 83
all 8615
imp 8616 83
imp 92 8617
imp 8611 8618
all 8619
all 8620
spec 128 7916 226
spec 8621 7864 8622
spec 8605 147 8623
spec 8591 8 8624
= 243 8
imp 8626 83
all 8627
imp 8628 83
= 118 7854
imp 8630 83
all 8631
imp 8632 83
+ 4699 0
= 8634 7878
imp 8635 83
all 8636
imp 8637 83
+ 7878 8
= 8580 8639
imp 8640 83
all 8641
imp 8642 83
imp 266 8643
imp 8638 8644
+ 4717 0
= 8646 7900
imp 8647 83
all 8648
imp 8649 83
+ 8036 0
+ 7900 8
= 8651 8652
imp 8653 83
all 8654
imp 8655 83
imp 92 8656
imp 8650 8657
all 8658
+ 4736 0
= 8660 96
imp 8661 83
all 8662
imp 8663 83
+ 6774 0
= 8665 119
imp 8666 83
all 8667
imp 8668 83
imp 92 8669
imp 8664 8670
all 8671
all 8672
spec 128 119 226
spec 8673 7863 8674
spec 8659 130 8675
spec 8645 0 8676
= 28 227
imp 8678 83
all 8679
imp 8680 83
= 8634 4004
imp 8682 83
all 8683
imp 8684 83
imp 105 8685
imp 239 8686
+ 5880 0
= 8688 4017
imp 8689 83
all 8690
imp 8691 83
imp 92 8692
imp 5907 8693
all 8694
= 4011 96
imp 8696 83
all 8697
imp 8698 83
= 4016 119
imp 8700 83
all 8701
imp 8702 83
imp 92 8703
imp 8699 8704
all 8705
all 8706
spec 128 96 226
spec 8707 20 8708
spec 8695 8 8709
spec 8687 240 8710
mp 116 8711 226
imp 183 105
spec 94 8 226
spec 8713 240 8714
mp 241 8715 226
mp 8681 8712 8716
mp 8633 8677 8717
imp 718 266
spec 94 130 226
spec 8719 0 8720
= 0 8
refl 0
law 8723
subst 8722 0 130 226 8724
mp 7978 8721 8725
mp 8629 8718 8726
mp 8579 8625 8727
mp 174 8728 226
mp 7873 8574 8729
mp 7862 7866 8730
intro 8731
mp 7851 7853 8732
intro 8733
s 4090
+ 8735 0
= 8736 4090
imp 8737 83
all 8738
imp 8739 83
spec 143 4076 226
+ 5157 240
+ 8742 0
= 8743 4090
imp 8744 83
all 8745
imp 8746 83
= 8736 8742
imp 8748 83
all 8749
imp 8750 83
+ 5157 202
s 8752
+ 8753 0
+ 5175 227
= 8754 8755
imp 8756 83
all 8757
imp 8758 83
+ 8755 0
= 8760 8
imp 8761 83
all 8762
imp 8763 83
= 8754 8
imp 8765 83
all 8766
imp 8767 83
imp 8764 8768
imp 8759 8769
+ 5175 422
s 8771
+ 8772 0
= 8773 20
imp 8774 83
all 8775
imp 8776 83
= 8773 8
imp 8778 83
all 8779
imp 8780 83
imp 92 8781
imp 8777 8782
all 8783
+ 323 130
s 4076
spec 109 8786 226
spec 8784 8785 8787
spec 8770 4076 8788
+ 8786 1
= 8790 8785
spec 8749 1 226
+ 8735 1
= 8793 0
= 0 8742
= 8742 0
+ 5571 373
+ 5570 372
= 8798 6349
+ 5577 387
= 8800 6355
+ 5580 395
= 8802 6358
imp 8801 8803
imp 656 8804
+ 5587 409
= 8806 8
+ 5590 413
= 8808 664
imp 8807 8809
imp 656 8810
all 8811
+ 5598 430
= 8813 8
+ 5601 434
= 8815 213
imp 8814 8816
imp 669 8817
all 8818
all 8819
+ 441 3094
+ 402 8821
+ 380 8822
+ 8823 96
= 8824 8
+ 51 8823
+ 8826 451
= 8827 213
imp 8825 8828
imp 669 8829
all 8830
all 8831
all 8832
spec 691 5570 692
spec 8833 372 8834
spec 8820 1 8835
spec 8812 6349 8836
spec 8805 0 8837
mp 656 8838 698
+ 5569 371
= 8840 6348
+ 5576 386
= 8842 6354
+ 5617 493
= 8844 6406
imp 8843 8845
imp 656 8846
+ 5586 408
= 8848 8
+ 5624 502
= 8850 664
imp 8849 8851
imp 656 8852
all 8853
+ 5597 429
= 8855 8
+ 5632 511
= 8857 213
imp 8856 8858
imp 669 8859
all 8860
all 8861
+ 8822 96
= 8863 8
+ 51 8822
+ 8865 451
= 8866 213
imp 8864 8867
imp 669 8868
all 8869
all 8870
all 8871
spec 691 5569 692
spec 8872 371 8873
spec 8862 1 8874
spec 8854 6348 8875
spec 8847 8 8876
mp 656 8877 698
+ 5568 370
= 8879 5218
+ 5575 385
= 8881 5228
+ 5648 541
= 8883 6444
imp 8882 8884
imp 537 8885
+ 5585 407
= 8887 8
+ 5655 550
= 8889 415
imp 8888 8890
imp 537 8891
all 8892
+ 5596 428
= 8894 8
+ 5663 560
= 8896 213
imp 8895 8897
imp 556 8898
all 8899
all 8900
+ 8821 96
= 8902 8
+ 51 8821
+ 8904 570
= 8905 213
imp 8903 8906
imp 556 8907
all 8908
all 8909
all 8910
spec 586 5568 599
spec 8911 370 8912
spec 8901 54 8913
spec 8893 5218 8914
spec 8886 20 8915
mp 537 8916 605
+ 5675 612
= 8918 5324
imp 3203 8919
imp 378 8920
+ 5680 621
= 8922 415
imp 3211 8923
imp 378 8924
all 8925
+ 5686 630
= 8927 213
imp 3219 8928
imp 420 8929
all 8930
all 8931
+ 55 3094
+ 8933 451
= 8934 213
imp 3228 8935
imp 420 8936
all 8937
all 8938
all 8939
spec 467 3044 480
spec 8940 363 8941
spec 8932 54 8942
spec 8926 3037 8943
spec 8921 96 8944
mp 378 8945 486
mp 3201 8946 3271
mp 8880 8917 8947
mp 8841 8878 8948
mp 8799 8839 8949
+ 368 5577
= 5157 8951
+ 8951 0
= 8742 8953
imp 718 8954
imp 8952 8955
= 5175 8
= 8755 11
imp 724 8958
imp 8957 8959
all 8960
= 5194 8
+ 5194 20
= 8963 11
imp 183 8964
imp 8962 8965
all 8966
all 8967
spec 190 323 226
spec 8968 130 8969
spec 8961 5571 8970
spec 8956 373 8971
mp 5702 8972 5892
mp 714 8973 1871
subst 8796 8797 6350 8950 8974
refl 8785
law 8976
subst 8795 8785 6350 8975 8977
+ 6350 1877
+ 6349 748
= 8980 6349
+ 6355 756
= 8982 6355
+ 6358 1883
= 8984 6358
imp 8983 8985
imp 656 8986
+ 6364 768
= 8988 8
+ 6367 1895
= 8990 664
imp 8989 8991
imp 656 8992
all 8993
+ 6374 781
= 8995 8
+ 6377 1908
= 8997 213
imp 8996 8998
imp 669 8999
all 9000
all 9001
spec 6395 748 6396
spec 9002 1 9003
spec 8994 6349 9004
spec 8987 0 9005
mp 656 9006 698
+ 6348 747
= 9008 6348
+ 6354 755
= 9010 6354
+ 6406 810
= 9012 6406
imp 9011 9013
imp 656 9014
+ 6363 767
= 9016 8
+ 6413 817
= 9018 664
imp 9017 9019
imp 656 9020
all 9021
+ 6373 780
= 9023 8
+ 6421 825
= 9025 213
imp 9024 9026
imp 669 9027
all 9028
all 9029
spec 6437 747 6438
spec 9030 1 9031
spec 9022 6348 9032
spec 9015 8 9033
mp 656 9034 698
+ 6444 841
= 9036 6444
imp 5467 9037
imp 378 9038
+ 6449 848
= 9040 415
imp 5473 9041
imp 378 9042
all 9043
+ 6455 856
= 9045 213
imp 5481 9046
imp 420 9047
all 9048
all 9049
spec 6469 746 6470
spec 9050 54 9051
spec 9044 5218 9052
spec 9039 20 9053
mp 378 9054 486
mp 5465 9055 5536
mp 9009 9035 9056
mp 8981 9007 9057
= 8786 6350
= 8735 6480
= 8793 6482
imp 2099 9061
imp 9060 9062
= 8753 8
+ 8753 1
= 9065 11
imp 2099 9066
imp 9064 9067
all 9068
= 8772 8
+ 8772 20
= 9071 11
imp 183 9072
imp 9070 9073
all 9074
all 9075
spec 190 8786 226
spec 9076 1 9077
spec 9069 6350 9078
spec 9063 1877 9079
= 8735 0
+ 54 4076
+ 54 4090
= 9083 0
= 4076 6509
= 4090 0
= 9083 1478
imp 9086 9087
imp 1476 9088
= 8752 0
+ 54 8752
= 9091 11
imp 9090 9092
imp 1482 9093
all 9094
spec 1493 4076 1494
spec 9095 1278 9096
spec 9089 6509 9097
mp 1474 9098 1552
+ 368 4255
+ 51 9100
+ 9101 3048
+ 9100 3047
= 9103 6508
+ 195 4261
+ 9105 3055
= 9106 6514
+ 51 9105
+ 9108 3062
= 9109 6517
imp 9107 9110
imp 656 9111
+ 369 4270
+ 9113 3071
= 9114 8
+ 51 9113
+ 9116 3074
= 9117 664
imp 9115 9118
imp 656 9119
all 9120
+ 354 4280
+ 9122 3083
= 9123 8
+ 51 9122
+ 9125 3086
= 9126 213
imp 9124 9127
imp 669 9128
all 9129
all 9130
+ 421 5741
+ 380 9132
+ 9133 96
= 9134 8
+ 51 9133
+ 9136 451
= 9137 213
imp 9135 9138
imp 669 9139
all 9140
all 9141
all 9142
spec 691 9100 692
spec 9143 3047 9144
spec 9131 1 9145
spec 9121 6508 9146
spec 9112 0 9147
mp 656 9148 698
+ 4255 3046
= 9150 6507
+ 4261 3054
= 9152 6513
+ 51 4261
+ 9154 3118
= 9155 6552
imp 9153 9156
imp 656 9157
+ 4270 3070
= 9159 8
+ 51 4270
+ 9161 3126
= 9162 664
imp 9160 9163
imp 656 9164
all 9165
+ 4280 3082
= 9167 8
+ 51 4280
+ 9169 3134
= 9170 213
imp 9168 9171
imp 669 9172
all 9173
all 9174
+ 9132 96
= 9176 8
+ 51 9132
+ 9178 451
= 9179 213
imp 9177 9180
imp 669 9181
all 9182
all 9183
all 9184
spec 691 4255 692
spec 9185 3046 9186
spec 9175 1 9187
spec 9166 6507 9188
spec 9158 8 9189
mp 656 9190 698
+ 4327 3161
= 9192 6579
imp 5802 9193
imp 378 9194
+ 4332 3169
= 9196 415
imp 5808 9197
imp 378 9198
all 9199
+ 4338 3177
= 9201 213
imp 5815 9202
imp 420 9203
all 9204
all 9205
+ 55 5741
+ 9207 451
= 9208 213
imp 5823 9209
imp 420 9210
all 9211
all 9212
all 9213
spec 467 1279 480
spec 9214 3045 9215
spec 9206 54 9216
spec 9200 5568 9217
spec 9195 20 9218
mp 378 9219 486
mp 5800 9220 5867
mp 9151 9191 9221
mp 9104 9149 9222
= 299 9101
+ 368 9105
= 323 9225
+ 9225 0
= 4090 9227
imp 1483 9228
imp 9226 9229
= 5157 8
= 8752 11
imp 3970 9232
imp 9231 9233
all 9234
+ 5175 20
= 9236 11
imp 183 9237
imp 8957 9238
all 9239
all 9240
spec 190 299 226
spec 9241 111 9242
spec 9235 9101 9243
spec 9230 3048 9244
= 323 0
+ 1664 1282
+ 1663 1281
= 9248 9100
+ 1669 1290
= 9250 9105
+ 1672 1294
= 9252 9108
imp 9251 9253
imp 656 9254
+ 1678 1303
= 9256 8
+ 1681 1307
= 9258 664
imp 9257 9259
imp 656 9260
all 9261
+ 1688 1317
= 9263 8
+ 1691 1321
= 9265 213
imp 9264 9266
imp 669 9267
all 9268
all 9269
spec 3823 1281 3824
spec 9270 1 9271
spec 9262 9100 9272
spec 9255 0 9273
mp 656 9274 698
+ 1707 1352
= 9276 9154
imp 4420 9277
imp 656 9278
+ 1714 1360
= 9280 664
imp 4427 9281
imp 656 9282
all 9283
+ 1722 1369
= 9285 213
imp 4435 9286
imp 669 9287
all 9288
all 9289
spec 3862 1280 3863
spec 9290 1 9291
spec 9284 4255 9292
spec 9279 8 9293
mp 656 9294 698
mp 4418 9295 4506
mp 9249 9275 9296
= 323 3966
imp 1477 9298
imp 3965 9299
= 5157 11
imp 1483 9301
imp 1187 9302
all 9303
spec 3980 96 3981
spec 9304 1664 9305
spec 9300 1282 9306
mp 1805 9307 1867
mp 1473 9308 1617
subst 9246 9247 9101 9297 9309
mp 9224 9245 9310
mp 3276 9311 3368
subst 9086 9102 6509 9223 9312
mp 9085 9099 9313
subst 9084 6510 6350 6604 9314
spec 193 4076 226
subst 9081 9082 6350 9315 9316
mp 9059 9080 9317
mp 2095 9318 2809
subst 8794 8979 6350 9058 9319
subst 8794 6350 8785 8978 9320
mp 8791 8792 9321
intro 9322
mp 8751 8789 9323
+ 5157 0
= 9325 323
imp 9326 83
all 9327
imp 9328 83
+ 5175 0
= 9330 5157
imp 9331 83
all 9332
imp 9333 83
+ 5157 8
= 8760 9335
imp 9336 83
all 9337
imp 9338 83
imp 266 9339
imp 9334 9340
+ 5194 0
= 9342 5175
imp 9343 83
all 9344
imp 9345 83
+ 8963 0
+ 5175 8
= 9347 9348
imp 9349 83
all 9350
imp 9351 83
imp 92 9352
imp 9346 9353
all 9354
+ 422 442
+ 9356 0
= 9357 96
imp 9358 83
all 9359
imp 9360 83
+ 9356 20
+ 9362 0
= 9363 119
imp 9364 83
all 9365
imp 9366 83
imp 92 9367
imp 9361 9368
all 9369
all 9370
spec 128 323 226
spec 9371 299 9372
spec 9355 130 9373
spec 9341 111 9374
= 9330 4004
imp 9376 83
all 9377
imp 9378 83
imp 4690 9379
imp 239 9380
spec 8695 111 8709
spec 9381 96 9382
mp 116 9383 226
mp 239 9384 226
mp 9329 9375 9385
mp 247 9386 226
mp 8747 9324 9387
mp 8740 8741 9388
intro 9389
mp 257 2974 9390
mp 253 226 9391
mp 254 8734 9392
intro 9393
mp 241 9394 5934
intro 9395
mp 239 9396 5937
mp 92 226 9397
intro 9398
+ 2896 20
s 9400
+ 9401 0
= 9402 9400
imp 9403 83
all 9404
imp 9405 83
+ 299 0
+ 9407 8
spec 143 9408 226
= 7869 9400
imp 9410 83
all 9411
imp 9412 83
= 9402 7868
imp 9414 83
all 9415
imp 9416 83
+ 5157 20
+ 9418 96
s 9419
+ 9420 0
= 9421 7884
imp 9422 83
all 9423
imp 9424 83
= 9421 8
imp 9426 83
all 9427
imp 9428 83
imp 7893 9429
imp 9425 9430
+ 5175 96
+ 9432 111
s 9433
+ 9434 0
= 9435 20
imp 9436 83
all 9437
imp 9438 83
= 9435 8
imp 9440 83
all 9441
imp 9442 83
imp 92 9443
imp 9439 9444
all 9445
s 9408
spec 109 9447 226
spec 9446 7917 9448
spec 9431 9408 9449
+ 9447 54
= 9451 7917
spec 9415 54 226
+ 9401 54
= 9454 0
= 9447 2127
= 9401 4228
= 9454 4230
imp 1499 9458
imp 9457 9459
= 9420 8
+ 9420 54
= 9462 11
imp 1499 9463
imp 9461 9464
all 9465
= 9434 8
+ 9434 20
= 9468 11
imp 183 9469
imp 9467 9470
all 9471
all 9472
spec 190 9447 226
spec 9473 54 9474
spec 9466 2127 9475
spec 9460 1278 9476
= 9401 0
+ 54 9408
+ 54 9400
= 9480 0
= 9408 4257
= 9400 0
= 9480 1478
imp 9483 9484
imp 1476 9485
= 9419 0
+ 54 9419
= 9488 11
imp 9487 9489
imp 1482 9490
all 9491
spec 1493 9408 1494
spec 9492 1278 9493
spec 9486 4257 9494
mp 1474 9495 1552
+ 55 9100
+ 9497 958
+ 9100 957
= 9499 4256
+ 9105 964
= 9501 4262
+ 55 9105
+ 9503 968
= 9504 4265
imp 9502 9505
imp 378 9506
+ 9113 974
= 9508 8
+ 55 9113
+ 9510 978
= 9511 415
imp 9509 9512
imp 378 9513
all 9514
+ 9122 985
= 9516 8
+ 55 9122
+ 9518 989
= 9519 213
imp 9517 9520
imp 420 9521
all 9522
all 9523
+ 55 9133
+ 9525 451
= 9526 213
imp 9135 9527
imp 420 9528
all 9529
all 9530
all 9531
spec 467 9100 480
spec 9532 957 9533
spec 9524 54 9534
spec 9515 4256 9535
spec 9507 0 9536
mp 378 9537 486
+ 4255 747
= 9539 4255
+ 4261 755
= 9541 4261
+ 9154 1021
= 9543 4300
imp 9542 9544
imp 537 9545
+ 4270 767
= 9547 8
+ 9161 1029
= 9549 415
imp 9548 9550
imp 537 9551
all 9552
+ 4280 780
= 9554 8
+ 9169 1038
= 9556 213
imp 9555 9557
imp 556 9558
all 9559
all 9560
+ 9178 570
= 9562 213
imp 9177 9563
imp 556 9564
all 9565
all 9566
all 9567
spec 586 4255 599
spec 9568 747 9569
spec 9561 54 9570
spec 9553 4255 9571
spec 9546 8 9572
mp 537 9573 605
+ 4327 841
= 9575 4327
imp 7184 9576
imp 378 9577
+ 4332 848
= 9579 415
imp 7190 9580
imp 378 9581
all 9582
+ 4338 856
= 9584 213
imp 7197 9585
imp 420 9586
all 9587
all 9588
spec 9214 746 9215
spec 9589 54 9590
spec 9583 1279 9591
spec 9578 20 9592
mp 378 9593 486
mp 7182 9594 7229
mp 9540 9574 9595
mp 9500 9538 9596
= 9407 9497
+ 351 9105
= 2896 9599
+ 9599 0
= 9400 9601
imp 183 9602
imp 9600 9603
= 9418 8
= 9419 11
imp 1806 9606
imp 9605 9607
all 9608
= 9432 8
+ 9432 20
= 9611 11
imp 183 9612
imp 9610 9613
all 9614
all 9615
spec 190 9407 226
spec 9616 8 9617
spec 9609 9497 9618
spec 9604 958 9619
= 2896 0
+ 9101 749
+ 9100 748
= 9623 9100
+ 9105 756
= 9625 9105
+ 9108 760
= 9627 9503
imp 9626 9628
imp 537 9629
+ 9113 768
= 9631 8
+ 9116 772
= 9633 415
imp 9632 9634
imp 537 9635
all 9636
+ 9122 781
= 9638 8
+ 9125 785
= 9640 213
imp 9639 9641
imp 556 9642
all 9643
all 9644
+ 9136 570
= 9646 213
imp 9135 9647
imp 556 9648
all 9649
all 9650
all 9651
spec 586 9100 599
spec 9652 748 9653
spec 9645 54 9654
spec 9637 9100 9655
spec 9630 0 9656
mp 537 9657 605
+ 9154 810
= 9659 9154
imp 9542 9660
imp 656 9661
+ 9161 817
= 9663 664
imp 9548 9664
imp 656 9665
all 9666
+ 9169 825
= 9668 213
imp 9555 9669
imp 669 9670
all 9671
all 9672
spec 9185 747 9186
spec 9673 1 9674
spec 9667 4255 9675
spec 9662 8 9676
mp 656 9677 698
mp 9540 9678 9595
mp 9624 9658 9679
= 2896 9227
imp 88 9681
imp 9226 9682
= 9418 11
imp 183 9684
imp 9231 9685
all 9686
spec 9241 0 9242
spec 9687 9101 9688
spec 9683 749 9689
mp 9224 9690 9310
mp 932 9691 1657
subst 9621 9622 9497 9680 9692
mp 9598 9620 9693
mp 1175 9694 1272
subst 9483 9498 4257 9597 9695
mp 9482 9496 9696
subst 9481 4258 2127 4352 9697
spec 193 9408 226
subst 9478 9479 2127 9698 9699
mp 9456 9477 9700
mp 1474 9701 1552
subst 9455 4114 360 4226 9702
subst 9455 360 7917 8220 9703
mp 9452 9453 9704
intro 9705
mp 9417 9450 9706
= 8575 2896
imp 9708 83
all 9709
imp 9710 83
= 8580 9418
imp 9712 83
all 9713
imp 9714 83
+ 9418 8
= 7889 9716
imp 9717 83
all 9718
imp 9719 83
imp 166 9720
imp 9715 9721
= 8592 9432
imp 9723 83
all 9724
imp 9725 83
+ 9432 8
= 8597 9727
imp 9728 83
all 9729
imp 9730 83
imp 92 9731
imp 9726 9732
all 9733
spec 8621 9407 8622
spec 9734 147 9735
spec 9722 8 9736
= 118 323
imp 9738 83
all 9739
imp 9740 83
= 8634 5157
imp 9742 83
all 9743
imp 9744 83
= 8580 9335
imp 9746 83
all 9747
imp 9748 83
imp 266 9749
imp 9745 9750
= 8646 5175
imp 9752 83
all 9753
imp 9754 83
= 8651 9348
imp 9756 83
all 9757
imp 9758 83
imp 92 9759
imp 9755 9760
all 9761
spec 8673 299 8674
spec 9762 130 9763
spec 9751 0 9764
= 28 111
imp 9766 83
all 9767
imp 9768 83
spec 8687 96 8710
mp 116 9770 226
spec 8713 96 8714
mp 233 9772 226
mp 9769 9771 9773
mp 9741 9765 9774
mp 8629 9775 8726
mp 9711 9737 9776
mp 174 9777 226
mp 9413 9707 9778
mp 9406 9409 9779
intro 9780
mp 7851 7853 9781
intro 9782
mp 254 9783 4050
intro 9784
mp 253 9785 4053
mp 92 226 9786
intro 9787
+ 5948 9
+ 9789 0
= 9790 9400
imp 9791 83
all 9792
imp 9793 83
= 9402 9789
imp 9795 83
all 9796
imp 9797 83
+ 5941 130
= 9421 9799
imp 9800 83
all 9801
imp 9802 83
+ 9799 0
= 9804 8
imp 9805 83
all 9806
imp 9807 83
imp 9808 9429
imp 9803 9809
+ 119 20
+ 9811 147
spec 9446 9812 9448
spec 9810 9408 9813
+ 9447 1
= 9815 9812
spec 9796 1 226
+ 9401 1
= 9818 0
= 0 9789
= 9789 0
+ 51 4256
+ 9822 7930
+ 4256 1277
= 9824 2126
+ 4262 1287
= 9826 2132
+ 51 4262
+ 9828 7933
= 9829 2135
imp 9827 9830
imp 537 9831
+ 4271 1300
= 9833 8
+ 51 4271
+ 9835 7939
= 9836 415
imp 9834 9837
imp 537 9838
all 9839
+ 4281 1314
= 9841 8
+ 51 4281
+ 9843 7946
= 9844 213
imp 9842 9845
imp 556 9846
all 9847
all 9848
+ 401 9132
+ 9850 96
= 9851 8
+ 51 9850
+ 9853 570
= 9854 213
imp 9852 9855
imp 556 9856
all 9857
all 9858
all 9859
spec 586 4256 599
spec 9860 1277 9861
spec 9849 54 9862
spec 9840 2126 9863
spec 9832 0 9864
mp 537 9865 605
+ 4255 1276
= 9867 2125
+ 4261 1286
= 9869 2131
+ 4300 1351
= 9871 2178
imp 9870 9872
imp 378 9873
+ 4270 1299
= 9875 8
+ 4307 1359
= 9877 415
imp 9876 9878
imp 378 9879
all 9880
+ 4280 1313
= 9882 8
+ 4315 1368
= 9884 213
imp 9883 9885
imp 420 9886
all 9887
all 9888
+ 55 9132
+ 9890 451
= 9891 213
imp 9177 9892
imp 420 9893
all 9894
all 9895
all 9896
spec 467 4255 480
spec 9897 1276 9898
spec 9889 54 9899
spec 9881 2125 9900
spec 9874 8 9901
mp 378 9902 486
+ 4327 1396
= 9904 2217
imp 7029 9905
imp 378 9906
+ 4332 1404
= 9908 415
imp 7035 9909
imp 378 9910
all 9911
+ 4338 1413
= 9913 213
imp 7042 9914
imp 420 9915
all 9916
all 9917
spec 9214 370 9215
spec 9918 54 9919
spec 9912 364 9920
spec 9907 20 9921
mp 378 9922 486
mp 7027 9923 7082
mp 9868 9903 9924
mp 9825 9866 9925
= 9811 9822
+ 368 4262
= 5948 9928
+ 9928 0
= 9789 9930
imp 7972 9931
imp 9929 9932
= 5941 8
= 9799 11
imp 7978 9935
imp 9934 9936
all 9937
= 5961 8
+ 5961 20
= 9940 11
imp 183 9941
imp 9939 9942
all 9943
all 9944
spec 190 9811 226
spec 9945 147 9946
spec 9938 9822 9947
spec 9933 7930 9948
= 5948 0
+ 7111 1664
+ 6937 1663
= 9952 4256
+ 6942 1669
= 9954 4262
+ 7117 1672
= 9956 9828
imp 9955 9957
imp 656 9958
+ 6950 1678
= 9960 8
+ 7124 1681
= 9962 664
imp 9961 9963
imp 656 9964
all 9965
+ 6959 1688
= 9967 8
+ 7132 1691
= 9969 213
imp 9968 9970
imp 669 9971
all 9972
all 9973
spec 8018 1663 8019
spec 9974 1 9975
spec 9966 4256 9976
spec 9959 0 9977
mp 656 9978 698
+ 1280 1662
= 9980 4255
+ 1289 1668
= 9982 4261
+ 6990 1707
= 9984 4300
imp 9983 9985
imp 378 9986
+ 1302 1677
= 9988 8
+ 6997 1714
= 9990 415
imp 9989 9991
imp 378 9992
all 9993
+ 1316 1687
= 9995 8
+ 7005 1722
= 9997 213
imp 9996 9998
imp 420 9999
all 10000
all 10001
spec 7019 1662 7020
spec 10002 54 10003
spec 9994 4255 10004
spec 9987 8 10005
mp 378 10006 486
+ 1397 1738
= 10008 4327
imp 7184 10009
imp 537 10010
+ 1405 1745
= 10012 415
imp 7190 10013
imp 537 10014
all 10015
+ 1414 1753
= 10017 213
imp 7197 10018
imp 556 10019
all 10020
all 10021
spec 7055 746 7056
spec 10022 54 10023
spec 10016 1279 10024
spec 10011 20 10025
mp 537 10026 605
mp 7182 10027 7229
mp 9981 10007 10028
mp 9953 9979 10029
= 5948 7236
imp 1806 10031
imp 8027 10032
= 5941 11
imp 1477 10034
imp 8031 10035
all 10036
spec 8041 20 8042
spec 10037 7111 10038
spec 10033 1664 10039
mp 8026 10040 8118
mp 1805 10041 1867
subst 9950 9951 9822 10030 10042
mp 9927 9949 10043
mp 7968 10044 8215
subst 9821 9823 2127 9926 10045
refl 9812
law 10047
subst 9820 9812 2127 10046 10048
= 9818 4230
imp 2099 10050
imp 9457 10051
+ 9420 1
= 10053 11
imp 2099 10054
imp 9461 10055
all 10056
spec 9473 1 9474
spec 10057 2127 10058
spec 10052 1877 10059
mp 9456 10060 9700
mp 2095 10061 2809
subst 9819 7359 2127 7438 10062
subst 9819 2127 9812 10049 10063
mp 9816 9817 10064
intro 10065
mp 9798 9814 10066
+ 5948 0
= 10068 2896
imp 10069 83
all 10070
imp 10071 83
+ 5941 0
= 10073 9418
imp 10074 83
all 10075
imp 10076 83
= 9804 9716
imp 10078 83
all 10079
imp 10080 83
imp 166 10081
imp 10077 10082
+ 5961 0
= 10084 9432
imp 10085 83
all 10086
imp 10087 83
+ 9940 0
= 10089 9727
imp 10090 83
all 10091
imp 10092 83
imp 92 10093
imp 10088 10094
all 10095
+ 5981 0
= 10097 96
imp 10098 83
all 10099
imp 10100 83
+ 5981 20
+ 10102 0
= 10103 119
imp 10104 83
all 10105
imp 10106 83
imp 92 10107
imp 10101 10108
all 10109
all 10110
spec 128 9811 226
spec 10111 9407 10112
spec 10096 147 10113
spec 10083 8 10114
= 112 8
imp 10116 83
all 10117
imp 10118 83
= 10073 9335
imp 10120 83
all 10121
imp 10122 83
imp 10119 10123
imp 9745 10124
spec 9762 20 9763
spec 10125 0 10126
mp 9741 10127 9774
imp 1806 10119
spec 94 20 226
spec 10129 0 10130
subst 8722 0 20 226 8724
mp 183 10131 10132
mp 105 10128 10133
mp 10072 10115 10134
mp 174 10135 226
mp 9794 10067 10136
mp 9406 9409 10137
intro 10138
mp 7851 7853 10139
intro 10140
mp 248 10141 5141
mp 92 226 10142
intro 10143
mp 257 9788 10144
intro 10145
dne 10146
intro 10147
mp 233 10148 7806
mp 92 226 10149
intro 10150
mp 256 9399 10151
intro 10152
dne 10153
intro 10154
mp 255 10155 7821
intro 10156
mp 249 10157 7829
intro 10158
mp 242 10159 7839
intro 10160
mp 234 10161 7847
intro 10162
mp 224 7850 10163
intro 10164
intro 10165
intro 10166
gen 10167
gen 10168
gen 10169
gen 10170
gen 10171
intro 10172
* 422 8
+ 10174 203
* 202 8
+ 10176 111
+ 10175 10177
= 10178 0
* 204 0
+ 10180 206
* 7627 8
+ 10182 7595
= 10183 0
+ 70 206
* 96 8
+ 10186 7595
+ 10186 0
= 10187 10188
refl 10185
law 10190
subst 10189 206 8 226 10191
+ 64 7595
= 10183 10193
refl 10181
law 10195
subst 10194 204 20 226 10196
subst 10184 10185 213 10192 10197
* 0 203
* 0 202
+ 10200 323
+ 10199 10201
= 0 10183
+ 10199 10200
+ 10204 323
* 8 202
* 8 422
+ 10206 10207
+ 10208 0
+ 10207 0
+ 10206 10210
= 10209 10211
* 20 422
+ 10213 8
+ 10214 0
+ 10213 11
= 10215 10216
all 10217
spec 26 10199 226
spec 10218 10200 10219
spec 10212 323 10220
+ 10204 206
+ 10208 7595
= 10223 10209
+ 0 203
= 235 10225
spec 18 111 226
spec 10226 96 10227
refl 10222
law 10229
subst 10224 206 323 10228 10230
+ 0 7595
= 10183 10232
= 10182 0
* 5175 0
* 5194 8
= 10236 0
+ 210 208
+ 10176 10174
= 10239 0
+ 10199 208
+ 10206 10174
+ 10206 0
= 10242 10243
* 422 0
* 0 422
= 10245 10246
spec 66 202 226
spec 10247 0 10248
refl 10241
law 10250
subst 10244 208 10200 10249 10251
+ 0 10174
= 10239 10253
= 208 10200
spec 66 203 226
spec 10255 0 10256
refl 10238
law 10258
subst 10254 210 10199 10257 10259
subst 10240 10241 10204 10252 10260
* 5194 0
+ 208 10245
= 10262 10263
* 5108 0
+ 10245 59
= 10265 10266
all 10267
spec 80 203 226
spec 10268 202 10269
spec 10264 0 10270
subst 10237 10238 10204 10261 10271
= 10182 64
+ 0 422
= 4011 10274
spec 18 202 226
spec 10275 203 10276
refl 10180
law 10278
subst 10273 204 5175 10277 10279
subst 10234 10235 10204 10272 10280
subst 10233 10180 10204 10281 10196
subst 10184 10222 10205 10231 10282
subst 10184 10205 10202 10221 10283
subst 10203 10181 10202 10284 10196
+ 10200 111
+ 10199 96
+ 10286 10287
+ 10207 203
+ 10206 111
+ 10289 10290
= 10291 0
+ 10199 323
+ 10200 10293
+ 10207 10243
= 10295 10211
* 20 442
+ 10297 11
+ 10297 0
+ 8 10299
= 10298 10300
all 10301
spec 37 10200 226
spec 10302 10199 10303
spec 10296 323 10304
+ 111 10287
+ 10200 10306
+ 203 10290
+ 10207 10308
= 10309 10210
= 10308 0
+ 10199 206
+ 10206 7595
= 10313 10243
refl 10312
law 10315
subst 10314 206 323 10228 10316
+ 203 10243
+ 10206 235
= 10318 10319
+ 202 11
+ 8 3999
= 10321 10322
all 10323
spec 37 111 226
spec 10324 10199 10325
spec 10320 96 10326
subst 10311 10312 10293 10317 10327
refl 10307
law 10329
subst 10310 10306 10293 10328 10330
+ 10289 0
+ 10207 235
= 10332 10333
+ 10297 8
+ 10335 0
= 10336 10298
all 10337
spec 26 10200 226
spec 10338 111 10339
spec 10334 10287 10340
subst 10292 10307 10294 10331 10341
subst 10292 10294 10202 10305 10342
+ 10286 211
+ 10289 10177
= 10345 10332
+ 0 111
= 10177 10347
refl 211
law 10349
subst 10348 210 10199 10257 10350
refl 10344
law 10352
subst 10346 211 10287 10351 10353
+ 0 10177
= 10178 10355
= 10175 10225
refl 209
law 10358
subst 10357 208 10200 10249 10359
refl 212
law 10361
subst 10356 209 10286 10360 10362
subst 10179 10344 10288 10354 10363
subst 10179 10288 10202 10343 10364
subst 10179 10202 10181 10285 10365
subst 10179 10181 213 10198 10366
intro 10367
intro 10368
gen 10369
gen 10370
gen 10371
gen 10372
gen 10373
gen 10374
gen 10375
mp 223 10173 10376
intro 10377
+ 369 8
= 0 10379
= 10379 0
spec 6 0 226
= 10379 16
refl 196
law 10384
subst 10383 195 1 1244 10385
subst 10381 5 0 10382 10386
subst 10380 196 0 10387 10385
subst 183 0 196 10388 226
intro 10389
gen 10390
gen 10391
gen 10392
mp 201 10378 10393
intro 10394
+ 0 54
spec 18 0 226
spec 17 54 10397
+ 8 54
= 0 10399
= 10399 0
s 2
s 1205
= 10403 147
refl 10402
law 10405
subst 10404 2 0 1629 10406
addS 0 1
law 10408
subst 10401 10402 147 10407 10409
refl 10396
law 10411
subst 10400 10396 147 10410 10412
subst 7972 10396 192 10398 10413
gen 10414
mp 194 10395 10415
intro 10416
= 206 0
= 299 28
refl 275
law 10420
subst 10419 20 0 226 10421
+ 0 96
= 206 10423
refl 184
law 10425
subst 10424 96 8 226 10426
subst 10418 275 11 10422 10427
intro 10428
intro 10429
gen 10430
gen 10431
gen 10432
gen 10433
mp 191 10417 10434
intro 10435
imp 158 83
spec 176 0 226
spec 175 8 10438
mp 10437 10439 226
mp 166 226 10440
intro 10441
dne 10442
intro 10443
gen 10444
gen 10445
mp 181 10436 10446
intro 10447
imp 8722 83
spec 169 0 226
spec 168 8 10450
imp 105 83
imp 10452 4673
spec 160 8 226
spec 10453 0 10454
mp 154 10455 226
mp 158 10451 10456
spec 8713 0 8714
subst 8722 0 8 226 8724
mp 88 10458 10459
mp 92 226 10460
intro 10461
mp 10449 10457 10462
intro 10463
gen 10464
gen 10465
mp 177 10448 10466
intro 10467
= 243 20
imp 10469 83
all 10470
imp 10471 83
spec 152 0 226
mp 146 10473 226
= 228 96
imp 10475 83
all 10476
imp 10477 83
spec 10476 0 226
+ 227 8
= 10480 0
= 0 96
= 0 117
refl 119
law 10484
subst 10483 119 20 226 10485
refl 20
law 10487
subst 10482 20 119 10486 10488
= 10480 112
subst 248 8 147 226 2958
+ 54 10423
+ 96 147
+ 111 9
= 0 10494
= 10494 0
+ 96 192
+ 111 8123
= 10498 0
+ 54 97
+ 54 4004
= 10501 192
= 112 10347
spec 18 96 226
spec 10503 0 10504
refl 10500
law 10506
subst 10502 97 10423 10505 10507
+ 111 192
+ 54 112
= 10509 10510
+ 203 11
+ 8 235
= 10512 10513
all 10514
spec 37 96 226
spec 10515 54 10516
spec 10511 0 10517
subst 10499 10500 10492 10508 10518
= 10494 112
refl 10493
law 10521
subst 10520 147 192 10414 10522
subst 10496 10497 10492 10519 10523
subst 10495 10493 10492 10524 10522
+ 675 0
+ 1274 8
= 10527 0
+ 1274 0
= 10529 10510
+ 8123 0
+ 54 11
= 10531 10532
all 10533
spec 26 54 226
spec 10534 96 10535
spec 10530 0 10536
subst 10528 10500 10492 10508 10537
= 10480 16
+ 96 54
spec 10503 54 10504
+ 111 54
= 0 10542
= 10542 0
s 1570
s 3319
= 10546 147
refl 10545
law 10548
subst 10547 1570 96 1572 10549
addS 96 1
law 10551
subst 10544 10545 240 10550 10552
refl 10540
law 10554
subst 10543 10540 240 10553 10555
subst 724 10540 675 10541 10556
refl 243
law 10558
subst 10539 240 675 10557 10559
subst 10481 10526 10492 10538 10560
subst 10481 10492 10493 10525 10561
subst 10490 147 8 10491 10562
subst 10481 119 20 10489 10563
mp 10469 10479 10564
intro 10565
mp 10478 226 10566
intro 10567
gen 10568
mp 150 10474 10569
intro 10570
dne 10571
mp 10472 226 10572
intro 10573
= 96 97
subst 8722 0 1 226 8724
= 0 1570
refl 1831
law 10578
subst 10577 1831 20 1833 10579
subst 10575 1 0 10576 10580
subst 1806 28 8 226 10581
mp 40 226 10582
intro 10583
dne 10584
mp 10472 226 10585
intro 10586
mp 146 10574 10587
intro 10588
dne 10589
mp 10472 226 10590
intro 10591
gen 10592
mp 91 226 10593
intro 10594
dne 10595
intro 10596
intro 10597
gen 10598
gen 10599
mp 170 10468 10600
intro 10601
= 11 130
imp 10603 83
all 10604
imp 10605 83
imp 178 10606
all 10607
imp 160 10608
all 10609
imp 86 83
= 11 1
imp 10612 83
all 10613
imp 10614 83
imp 10611 10615
all 10616
ind 160
spec 86 0 226
mp 86 226 10619
intro 10620
dne 10621
intro 10622
gen 10623
mp 10617 10618 10624
= 28 240
imp 10626 83
all 10627
imp 10628 83
= 11 227
imp 10630 83
all 10631
imp 10632 83
spec 137 0 226
spec 136 20 10634
imp 10119 83
imp 10636 271
spec 10637 0 226
= 228 9
imp 10639 83
all 10640
imp 10641 83
imp 10119 10642
spec 137 20 226
spec 10643 0 10644
mp 105 10645 226
subst 266 147 8 10491 10646
mp 10472 226 10647
intro 10648
mp 10452 10638 10649
mp 4673 10635 10650
subst 10633 147 8 10491 10651
mp 10629 226 10652
intro 10653
gen 10654
mp 150 10474 10655
intro 10656
dne 10657
mp 10606 226 10658
intro 10659
spec 86 9 226
subst 2872 1 0 10576 10661
mp 10606 226 10662
intro 10663
mp 146 10660 10664
intro 10665
dne 10666
intro 10667
gen 10668
intro 10669
gen 10670
mp 10610 10625 10671
mp 161 10602 10672
intro 10673
= 147 1
imp 10675 83
= 9 147
imp 10677 83
all 10678
imp 10679 83
imp 10676 10680
imp 152 10681
all 10682
imp 2798 83
= 1 147
imp 10685 83
all 10686
imp 10687 83
imp 10684 10688
ind 152
mp 2798 226 2804
intro 10691
dne 10692
intro 10693
mp 10689 10690 10694
= 147 147
spec 10678 0 226
refl 147
law 10698
mp 10696 10697 10699
intro 10700
intro 10701
intro 10702
gen 10703
mp 10683 10695 10704
mp 153 10674 10705
intro 10706
nz 0
law 10708
+ 8 147
= 10710 1205
+ 0 9
= 10712 2
= 9 1
imp 10713 10714
+ 0 130
= 10716 16
= 130 8
imp 10717 10718
all 10719
spec 49 147 226
spec 10720 1 10721
spec 10715 8 10722
+ 20 9
= 10724 0
+ 130 8
= 10726 0
= 0 1831
refl 1205
law 10729
subst 10728 1205 8 1207 10730
subst 10727 8 1205 10731 226
+ 54 16
= 0 10726
+ 1488 8
= 10735 0
+ 54 21
= 10737 192
= 28 45
spec 18 8 226
spec 10739 0 10740
refl 10532
law 10742
subst 10738 11 16 10741 10743
+ 1488 0
+ 54 28
= 10745 10746
spec 10534 8 10535
spec 10747 0 10748
subst 10736 10532 10733 10744 10749
= 10726 16
spec 10739 54 10740
+ 20 54
= 0 10753
= 10753 0
s 1831
= 10756 147
refl 10403
law 10758
subst 10757 1205 8 1207 10759
addS 8 1
law 10761
subst 10755 10403 9 10760 10762
refl 10399
law 10764
subst 10754 10399 9 10763 10765
subst 7978 10399 8123 10752 10766
refl 10
law 10768
subst 10751 9 8123 10767 10769
subst 10727 10531 10733 10750 10770
subst 10734 10 10733 10771 10769
+ 8 192
+ 20 8123
= 10774 0
+ 20 192
= 10776 10746
+ 96 11
+ 8 97
= 10778 10779
all 10780
spec 37 8 226
spec 10781 54 10782
spec 10777 0 10783
subst 10775 10532 10733 10744 10784
= 10724 28
refl 10710
law 10787
subst 10786 147 192 10414 10788
subst 10725 10773 10733 10785 10789
subst 10725 10733 10 10772 10790
subst 10725 10 1205 10732 10791
mp 10711 10723 10792
mp 10675 10709 10793
mp 83 226 10794
intro 10795
gen 10796
mp 141 226 10797
intro 10798
dne 10799
intro 10800
gen 10801
mp 144 10707 10802
intro 10803
= 243 130
imp 10805 83
all 10806
imp 10807 83
spec 10806 0 226
+ 240 8
= 10810 147
= 0 119
refl 28
law 10813
subst 10812 28 8 226 10814
subst 248 8 28 10815 2958
= 10810 0
+ 54 45
s 28
s 119
= 0 10820
= 10820 0
+ 45 54
+ 6925 54
= 10824 0
+ 0 1488
= 10773 10532
spec 37 0 226
spec 36 54 10828
spec 10827 20 10829
+ 0 10753
+ 8 10540
= 10832 11
= 97 10423
spec 18 20 226
spec 10834 54 10835
refl 10831
law 10837
subst 10833 10753 1488 10836 10838
= 6926 10779
spec 26 0 226
spec 25 20 10841
spec 10840 54 10842
subst 10825 10831 10826 10839 10843
subst 10825 10826 10818 10830 10844
s 45
= 0 10824
+ 45 1
s 10848
+ 6925 1
s 10850
= 10851 147
add0 45
law 10853
refl 10849
law 10855
subst 10852 10848 45 10854 10856
addS 45 1
law 10858
subst 10825 10849 10846 10857 10859
refl 10823
law 10861
subst 10847 10823 10846 10860 10862
= 10820 147
spec 10834 0 10835
refl 10819
law 10866
subst 10864 28 45 10865 10867
subst 10822 10846 10823 10863 10868
subst 10822 10823 10818 10845 10869
subst 10821 10819 10818 10870 10867
+ 675 8
= 10872 0
+ 54 119
= 10874 192
refl 10746
law 10876
subst 10875 28 45 10865 10877
= 10526 10500
spec 10534 20 10535
spec 10879 0 10880
subst 10873 10746 10818 10878 10881
= 10810 16
= 0 10540
= 10540 0
= 10545 147
refl 10756
law 10887
subst 10886 1831 20 1833 10888
addS 20 1
law 10890
subst 10885 10756 130 10889 10891
refl 10753
law 10893
subst 10884 10753 130 10892 10894
subst 718 10753 1488 10836 10895
refl 131
law 10897
subst 10883 130 1488 10896 10898
subst 10817 10745 10818 10882 10899
subst 10817 10818 10819 10871 10900
subst 10811 28 8 10816 10901
mp 132 10809 10902
intro 10903
mp 10808 226 10904
intro 10905
gen 10906
mp 91 226 10907
intro 10908
dne 10909
intro 10910
gen 10911
gen 10912
mp 138 10804 10913
intro 10914
= 8634 117
imp 10916 83
all 10917
imp 10918 83
= 8646 4699
imp 10920 83
all 10921
imp 10922 83
+ 4699 11
= 10924 117
spec 10921 11 226
+ 4717 21
= 10927 10423
= 0 203
= 0 5880
refl 4017
law 10931
subst 10930 4017 111 226 10932
refl 111
law 10934
subst 10929 111 4017 10933 10935
= 10927 8688
= 0 4004
refl 97
law 10939
subst 10938 97 20 226 10940
subst 10482 20 97 10941 10488
= 10927 0
+ 8 2975
+ 0 10944
+ 4017 97
+ 5880 4004
= 0 10947
= 10947 0
+ 8 203
+ 10950 10423
+ 20 202
+ 8 111
+ 10952 10953
= 10954 0
+ 0 2975
+ 8 10956
spec 10781 0 10782
spec 35 2975 10958
+ 203 10423
+ 8 10960
+ 202 10953
+ 20 10962
= 10963 28
= 10962 0
+ 0 4699
+ 8 4717
= 10967 11
+ 0 202
= 3999 10969
spec 18 203 226
spec 10970 96 10971
refl 10966
law 10973
subst 10968 4699 2975 10972 10974
+ 422 11
+ 8 4011
= 10976 10977
all 10978
spec 37 203 226
spec 10979 0 10980
spec 10323 96 10981
subst 10965 10966 10956 10975 10982
refl 10961
law 10984
subst 10964 10960 10956 10983 10985
+ 10952 0
+ 20 3999
= 10987 10988
+ 119 0
= 10990 10778
all 10991
spec 26 8 226
spec 10992 203 10993
spec 10989 10423 10994
subst 10955 10961 10957 10986 10995
subst 10955 10957 10945 10959 10996
+ 10950 97
+ 10952 4004
= 10999 10987
refl 10998
law 11001
subst 11000 97 10423 10505 11002
+ 0 4004
= 10947 11004
spec 10970 8 10971
refl 10946
law 11007
subst 11005 4017 10950 11006 11008
subst 10949 10998 10951 11003 11009
subst 10949 10951 10945 10997 11010
subst 10948 10946 10945 11011 11008
+ 2975 16
+ 2994 275
= 11014 0
+ 0 10950
+ 96 11016
+ 8 10952
+ 111 11018
= 11019 0
+ 96 10950
+ 0 11021
+ 111 10952
+ 8 11023
= 11024 11
+ 111 28
+ 20 112
= 11026 11027
spec 10515 8 10516
spec 11028 203 11029
refl 11022
law 11031
subst 11025 11021 10944 11030 11032
+ 111 11
+ 8 112
= 11034 11035
spec 10515 0 10516
spec 11036 10950 11037
subst 11020 11022 10945 11033 11038
+ 203 16
+ 96 11040
+ 202 275
+ 111 11042
= 11043 112
= 11042 0
+ 0 4017
+ 8 5880
= 11047 11
refl 11046
law 11049
subst 11048 4017 10950 11006 11050
spec 10323 8 10981
subst 11045 11046 11016 11051 11052
refl 11041
law 11054
subst 11044 11040 11016 11053 11055
+ 111 3999
= 7522 11057
+ 4017 0
= 11059 10512
all 11060
spec 26 96 226
spec 11061 203 11062
spec 11058 16 11063
subst 11015 11041 11017 11056 11064
subst 11015 11017 10945 11039 11065
+ 2975 11
+ 2994 21
= 11068 7522
refl 11067
law 11070
subst 11069 11 16 10741 11071
+ 0 21
= 10927 11073
refl 10924
law 11075
subst 11074 4699 2975 10972 11076
subst 10943 11067 11013 11072 11077
subst 10943 11013 10945 11066 11078
subst 10943 10945 10946 11012 11079
subst 10937 97 20 10942 11080
subst 10928 4017 111 10936 11081
mp 10925 10926 11082
intro 11083
mp 10923 226 11084
intro 11085
gen 11086
mp 100 226 11087
intro 11088
dne 11089
mp 10919 226 11090
intro 11091
gen 11092
mp 115 226 11093
intro 11094
dne 11095
intro 11096
intro 11097
gen 11098
gen 11099
gen 11100
gen 11101
mp 129 10915 11102
intro 11103
= 11034 20
spec 251 11 226
+ 203 21
= 11107 0
= 11107 16
= 0 111
= 0 2938
refl 4004
law 11112
subst 11111 4004 96 226 11113
refl 96
law 11115
subst 11110 96 4004 11114 11116
+ 0 10953
+ 4004 0
+ 2938 8
= 0 11120
= 11120 0
+ 10953 0
+ 20 203
+ 11124 8
= 11125 0
+ 8 10347
spec 35 111 10958
+ 20 4017
= 11129 28
spec 10226 0 10227
refl 11035
law 11132
subst 11130 112 10347 11131 11133
+ 11124 0
+ 20 235
= 11135 11136
spec 10992 111 10993
spec 11137 0 11138
subst 11126 11035 11127 11134 11139
subst 11126 11127 11118 11128 11140
= 11120 16
spec 10226 8 10227
refl 11119
law 11144
subst 11142 4004 10953 11143 11145
subst 11122 11123 11118 11141 11146
subst 11121 11119 11118 11147 11145
+ 111 16
+ 203 275
= 11150 0
+ 8 2938
= 11152 11
refl 11004
law 11154
subst 11153 4004 10953 11143 11155
spec 10324 0 10325
spec 10514 8 11157
subst 11151 11004 11118 11156 11158
= 11107 235
refl 11034
law 11161
subst 11160 11 16 10741 11162
subst 11108 11149 11118 11159 11163
subst 11108 11118 11119 11148 11164
subst 11109 4004 96 11117 11165
subst 11108 97 20 10942 11166
mp 11105 11106 11167
intro 11168
mp 253 226 11169
intro 11170
gen 11171
mp 100 226 11172
intro 11173
dne 11174
mp 7557 226 11175
intro 11176
gen 11177
mp 100 226 11178
intro 11179
dne 11180
intro 11181
intro 11182
gen 11183
gen 11184
gen 11185
mp 110 11104 11186
intro 11187
= 1205 0
spec 90 1 226
= 1831 0
subst 11191 8 0 226 1207
mp 11189 11190 11192
intro 11193
intro 11194
gen 11195
gen 11196
mp 95 11188 11197
intro 11198
spec 84 0 226
mp 6 11200 10382
intro 11201
gen 11202
mp 87 11199 11203
intro 11204
* 184 8
= 11206 0
* 0 21
* 8 184
= 11209 0
* 0 20
+ 11211 64
* 8 96
* 8 20
+ 11213 11214
= 11215 0
+ 70 64
+ 10186 11214
= 11218 10188
spec 66 0 226
spec 65 8 11220
refl 11217
law 11222
subst 11219 64 59 11221 11223
+ 0 11214
= 11215 11225
spec 65 20 11220
refl 11212
law 11228
subst 11226 11211 70 11227 11229
subst 11216 11217 77 11224 11230
* 8 97
+ 11213 59
= 11232 11233
spec 74 0 226
spec 73 20 11235
spec 11234 8 11236
subst 11210 11212 77 11231 11237
* 184 0
* 0 184
= 11239 11240
spec 66 21 226
spec 11241 0 11242
subst 11207 11208 77 11238 11243
gen 11244
gen 11245
gen 11246
mp 81 11205 11247
intro 11248
* 20 10710
* 20 147
+ 69 11251
= 11250 11252
imp 72 11253
all 11254
* 8 2
* 8 1
+ 59 11257
= 11256 11258
ind 72
* 20 1205
= 11261 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11265 11266
* 20 1
= 0 11268
mul0 8
law 11270
refl 11257
law 11272
subst 11269 11257 1 11271 11273
refl 11264
law 11275
subst 11267 1 11257 11274 11276
= 0 11265
add0 59
law 11279
subst 11278 11264 59 11280 11276
subst 11263 11264 11258 11277 11281
= 11261 70
refl 11256
law 11284
subst 11283 2 0 1629 11285
subst 11262 59 11258 11282 11286
mp 11259 11260 11287
* 96 10724
= 11289 0
* 20 12
s 21
* 96 11292
= 11293 0
+ 68 20
* 96 21
+ 11296 96
= 11297 0
+ 71 20
* 96 20
+ 11300 10186
+ 11301 96
= 11302 0
+ 70 20
+ 69 11304
+ 10186 96
+ 11300 11306
+ 11300 0
= 11307 11308
* 96 9
= 0 11310
mulS 20 0
law 11312
refl 11251
law 11314
subst 11311 11251 11304 11313 11315
refl 11305
law 11317
subst 11309 11304 11251 11316 11318
+ 11301 0
+ 11300 10188
= 11320 11321
* 111 96
+ 11323 8
+ 11324 0
+ 11323 11
= 11325 11326
all 11327
spec 26 69 226
spec 11328 70 11329
spec 11322 20 11330
subst 11303 11305 11252 11319 11331
= 11297 10423
refl 11295
law 11334
subst 11333 68 71 226 11335
subst 11298 11299 11252 11332 11336
mulS 20 11
law 11338
subst 11294 11295 11252 11337 11339
* 96 0
= 11289 11341
addS 8 0
law 11343
refl 11250
law 11345
subst 11342 10710 12 11344 11346
subst 11290 11291 11252 11340 11347
intro 11348
gen 11349
mp 11255 11288 11350
gen 11351
gen 11352
mp 75 11249 11353
intro 11354
* 8 147
* 147 8
= 11356 11357
imp 65 11358
all 11359
* 0 1
= 11361 51
ind 65
= 11257 0
= 0 368
refl 51
law 11366
subst 11365 51 1 1266 11367
mul0 0
law 11369
subst 11364 1 51 11368 11370
mp 11362 11363 11371
* 20 9
= 11373 0
+ 59 8
+ 69 20
= 11376 0
+ 64 8
* 9 20
= 0 11379
spec 62 0 226
spec 61 8 11381
refl 11357
law 11383
subst 11380 11357 11378 11382 11384
= 11376 45
refl 11375
law 11387
subst 11386 59 64 226 11388
subst 11377 11378 11357 11385 11389
mulS 8 0
law 11391
subst 11374 11375 11357 11390 11392
intro 11393
gen 11394
mp 11360 11372 11395
gen 11396
mp 67 11355 11397
intro 11398
* 9 147
+ 11356 147
= 11400 11401
imp 61 11402
all 11403
* 147 1
+ 11361 1
= 11405 11406
ind 61
* 9 1
= 11409 0
+ 11257 1
= 0 11411
add0 11361
law 11413
refl 11406
law 11415
subst 11412 11406 11361 11414 11416
= 0 11257
refl 11361
law 11419
subst 11418 11361 1 11370 11420
subst 2099 11361 11406 11417 11421
mul0 147
law 11423
subst 11410 1 11406 11422 11424
mp 11407 11408 11425
* 130 9
= 11427 0
+ 58 9
* 130 8
+ 11430 130
= 11431 0
+ 60 9
+ 69 8
+ 11434 130
= 11435 0
+ 60 8
s 11437
+ 11434 20
s 11439
= 11440 0
+ 11375 0
s 11442
+ 11376 8
s 11444
= 11445 0
+ 11375 147
+ 11376 9
= 11448 10712
= 0 11373
refl 11356
law 11451
subst 11450 11356 11375 11392 11452
refl 11447
law 11454
subst 11449 11375 11356 11453 11455
= 0 11448
addS 11375 0
law 11458
subst 11457 11447 11443 11459 11455
subst 11446 11447 11401 11456 11460
= 11440 147
+ 11434 0
+ 11266 8
= 11463 11464
+ 11300 8
+ 11466 0
+ 11308 8
= 11467 11468
all 11469
spec 32 59 226
spec 11470 0 11471
spec 11465 8 11472
refl 11438
law 11474
subst 11462 11437 11442 11473 11475
subst 11441 11443 11401 11461 11476
addS 60 8
law 11478
subst 11436 11438 11401 11477 11479
= 11431 10716
refl 11429
law 11482
subst 11481 58 60 226 11483
subst 11432 11433 11401 11480 11484
mulS 9 0
law 11486
subst 11428 11429 11401 11485 11487
intro 11488
gen 11489
mp 11404 11426 11490
gen 11491
mp 63 11399 11492
intro 11493
* 54 147
= 11495 147
imp 56 11496
all 11497
* 54 1
= 11499 1
ind 56
mul0 54
law 11502
mp 11500 11501 11503
* 54 9
= 11505 0
+ 351 54
= 11507 0
s 3243
+ 351 1
s 11510
= 11511 0
s 55
s 351
= 11514 147
refl 11513
law 11516
subst 11515 55 0 226 11517
= 11511 147
add0 55
law 11520
refl 11509
law 11522
subst 11519 3243 55 11521 11523
subst 11512 11513 147 11518 11524
addS 55 1
law 11526
subst 11508 11509 147 11525 11527
mulS 54 0
law 11529
subst 11506 3245 147 11528 11530
intro 11531
gen 11532
mp 11498 11504 11533
mp 57 11494 11534
intro 11535
* 1 147
= 11537 1
imp 52 11538
all 11539
* 1 1
= 11541 1
ind 52
mul0 1
law 11544
mp 11542 11543 11545
* 1 9
= 11547 0
+ 368 1
= 11549 0
add0 51
law 11551
subst 11550 51 1 226 11552
mulS 1 0
law 11554
subst 11548 907 1 11553 11555
intro 11556
gen 11557
mp 11540 11546 11558
mp 53 11536 11559
intro 11560
= 97 28
= 96 20
imp 11562 11563
= 112 11
imp 11565 1187
all 11566
spec 43 20 226
spec 11567 8 11568
spec 11564 0 11569
= 119 0
= 6925 0
spec 17 8 10397
subst 11572 16 11 11573 226
subst 11571 45 11 11574 10865
mp 39 11570 11575
intro 11576
gen 11577
gen 11578
gen 11579
mp 50 11561 11580
intro 11581
+ 20 147
= 11583 10710
imp 11584 40
imp 41 11585
all 11586
= 1205 2
imp 11588 88
ind 41
subst 11191 2 0 1629 226
subst 183 1205 0 11591 10731
intro 11592
mp 11589 11590 11593
= 10819 12
inj 28 11
law 11596
+ 96 9
= 11598 0
subst 11599 10710 12 11344 226
= 0 11598
addS 20 0
law 11602
refl 11583
law 11604
subst 11601 11583 10819 11603 11605
subst 10822 11583 12 11600 11606
mp 11595 11597 11607
mp 39 226 11608
intro 11609
intro 11610
gen 11611
mp 11587 11594 11612
gen 11613
gen 11614
mp 44 11582 11615
intro 11616
+ 96 21
= 11618 0
+ 184 8
= 11620 0
+ 275 0
+ 20 97
= 9407 11623
spec 10992 20 10993
spec 11624 0 11625
= 11620 16
spec 10834 8 10835
refl 22
law 11629
subst 11627 21 275 11628 11630
subst 11621 11622 34 11626 11631
= 0 11620
+ 184 0
+ 96 28
= 11634 11635
= 11119 11034
all 11637
spec 26 20 226
spec 11638 8 11639
spec 11636 0 11640
subst 11633 22 23 11641 11630
subst 11619 22 34 11632 11642
gen 11643
gen 11644
gen 11645
mp 38 11617 11646
intro 11647
+ 20 16
= 0 9811
spec 11638 0 11639
spec 10991 8 11651
refl 29
law 11653
subst 11650 29 11649 11652 11654
= 11618 97
refl 23
law 11657
subst 11656 11 16 10741 11658
subst 11619 11649 29 11655 11659
subst 11621 23 29 11660 11641
gen 11661
gen 11662
gen 11663
mp 33 11648 11664
intro 11665
+ 21 147
+ 20 10710
= 11667 11668
imp 24 11669
all 11670
+ 11 1
+ 8 2
= 11672 11673
ind 24
+ 21 1
= 11676 0
= 21 28
= 0 1205
refl 2
law 11680
subst 11679 2 0 1629 11681
refl 11
law 11683
subst 11678 0 2 11682 11684
add0 11
law 11686
subst 11677 11 11673 11685 11687
mp 11674 11675 11688
+ 184 9
= 11690 0
s 22
s 11620
= 11693 0
s 23
s 11618
= 11696 0
+ 20 12
+ 96 11292
= 11699 97
= 0 10724
subst 11701 10710 12 11344 10788
refl 11698
law 11703
subst 11700 12 10710 11702 11704
= 0 11699
addS 20 11
law 11707
subst 11706 11698 11695 11708 11704
subst 11697 11698 11668 11705 11709
= 11693 147
refl 11692
law 11712
subst 11711 22 23 226 11713
subst 11694 11695 11668 11710 11714
addS 21 0
law 11716
subst 11691 11692 11668 11715 11717
intro 11718
gen 11719
mp 11671 11689 11720
gen 11721
gen 11722
mp 27 11666 11723
intro 11724
+ 147 8
= 10710 11726
imp 17 11727
all 11728
= 2 5
ind 17
= 0 1199
refl 5
law 11733
subst 11732 5 0 10382 11734
subst 11189 0 5 11735 1629
mp 11730 11731 11736
= 11292 0
s 16
+ 9 20
= 0 11740
spec 14 0 226
spec 13 8 11742
refl 11726
law 11744
subst 11741 11726 11739 11743 11745
= 11292 147
refl 12
law 11748
subst 11747 11 16 226 11749
subst 11738 11739 11726 11746 11750
subst 10725 12 11726 11751 11344
intro 11752
gen 11753
mp 11729 11737 11754
gen 11755
mp 19 11725 11756
intro 11757
+ 9 147
s 10710
= 11759 11760
imp 13 11761
all 11762
+ 147 1
= 11764 10402
ind 13
+ 9 1
= 11767 0
subst 10677 0 2 11682 10699
add0 147
law 11770
subst 11768 147 10402 11769 11771
mp 11765 11766 11772
+ 130 9
= 11774 0
s 10
s 10726
= 11777 0
s 12
s 11292
= 11780 147
refl 11779
law 11782
subst 11781 12 10710 11702 11783
= 11777 147
refl 11776
law 11786
subst 11785 10 12 226 11787
subst 11778 11779 11760 11784 11788
addS 9 0
law 11790
subst 11775 11776 11760 11789 11791
intro 11792
gen 11793
mp 11763 11773 11794
gen 11795
mp 15 11758 11796
intro 11797
+ 1 147
= 11799 147
imp 6 11800
all 11801
ind 6
mp 656 11803 1213
+ 1 9
= 11805 0
s 5
s 1199
= 11808 147
refl 11807
law 11810
subst 11809 5 0 226 11811
addS 1 0
law 11813
subst 11806 11807 147 11812 11814
intro 11815
gen 11816
mp 11802 11804 11817
mp 7 11798 11818
intro 11819
gen 1629
mp 4 11820 11821"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → (((((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = (Nat.succ n2)))) → (((∃ n5 : Nat, ((n3 + n5) = n4)) → (∃ n5 : Nat, ((n1 + n5) = n2))) ∧ ((∃ n5 : Nat, ((n1 + n5) = n2)) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
