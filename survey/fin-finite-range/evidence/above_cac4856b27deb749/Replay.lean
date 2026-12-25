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
+ 37 2
= 43 10
imp 44 6
all 45
imp 46 6
= 3 11
imp 48 6
all 49
imp 50 6
imp 47 51
imp 51 47
imp 53 6
imp 52 54
imp 55 6
imp 42 56
imp 24 57
all 58
all 59
all 60
all 61
all 62"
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
s 111
+ 224 0
= 225 96
imp 226 83
all 227
imp 228 83
imp 229 166
imp 166 229
hyp
= 225 203
imp 233 83
all 234
imp 235 83
= 8 96
imp 236 237
+ 203 0
= 239 111
imp 240 83
all 241
imp 242 83
s 96
= 8 244
imp 243 245
+ 244 0
= 247 203
imp 248 83
all 249
imp 250 83
= 0 20
imp 251 252
= 239 96
imp 254 83
all 255
imp 256 83
= 0 130
imp 257 258
imp 236 83
imp 251 83
= 97 111
imp 262 83
all 263
imp 264 83
imp 265 83
= 112 8
imp 267 83
all 268
imp 269 83
imp 270 83
= 10 111
imp 272 83
all 273
imp 274 83
imp 271 275
spec 176 20 232
spec 276 96 277
+ 8 20
+ 279 244
+ 280 111
s 281
+ 282 0
= 283 281
imp 284 83
all 285
imp 286 83
+ 16 130
+ 288 96
spec 143 289 232
+ 130 224
+ 291 8
+ 292 96
+ 293 0
= 294 281
imp 295 83
all 296
imp 297 83
= 283 293
imp 299 83
all 300
imp 301 83
+ 20 96
+ 303 224
+ 304 203
s 305
+ 306 0
s 203
+ 244 308
+ 309 20
+ 310 111
= 307 311
imp 312 83
all 313
imp 314 83
+ 311 0
= 316 8
imp 317 83
all 318
imp 319 83
= 307 8
imp 321 83
all 322
imp 323 83
imp 320 324
imp 315 325
+ 96 111
+ 327 308
+ 328 202
s 329
+ 330 0
= 331 20
imp 332 83
all 333
imp 334 83
= 331 8
imp 336 83
all 337
imp 338 83
imp 92 339
imp 335 340
all 341
+ 9 244
+ 343 0
+ 344 20
s 289
spec 109 346 232
spec 342 345 347
spec 326 289 348
+ 346 1
= 350 345
spec 300 1 232
+ 282 1
= 353 0
* 54 8
* 54 20
* 54 96
* 1 111
s 54
+ 358 359
+ 357 360
+ 356 361
+ 355 362
+ 55 363
= 0 293
= 293 0
+ 195 361
+ 355 367
+ 55 368
* 1 8
* 1 96
+ 358 1
+ 371 372
+ 356 373
+ 370 374
+ 51 375
+ 369 376
+ 368 375
= 378 363
+ 54 1
= 380 54
* 54 111
* 1 203
+ 383 359
+ 382 384
+ 371 385
+ 356 386
+ 383 1
+ 358 388
+ 357 389
+ 195 390
+ 387 391
+ 357 385
+ 356 393
= 392 394
+ 55 387
+ 51 391
+ 396 397
+ 55 394
= 398 399
imp 395 400
imp 381 401
* 54 203
* 1 202
+ 404 359
+ 403 405
+ 358 406
+ 357 407
+ 404 1
+ 383 409
+ 382 410
+ 371 411
+ 408 412
= 413 8
+ 55 408
+ 51 412
+ 415 416
+ 55 8
= 417 418
imp 414 419
imp 381 420
all 421
= 380 20
* 54 202
v n7
* 1 425
+ 426 359
+ 424 427
+ 383 428
+ 382 429
+ 426 1
+ 404 431
+ 403 432
+ 358 433
+ 430 434
= 435 8
+ 55 430
+ 51 434
+ 437 438
= 439 213
imp 436 440
imp 423 441
all 442
all 443
* 54 425
v n8
* 1 446
+ 447 359
+ 445 448
+ 404 449
+ 403 450
+ 451 96
= 452 8
+ 55 451
+ 51 96
+ 454 455
= 456 213
imp 453 457
imp 423 458
all 459
all 460
all 461
+ 55 111
+ 463 455
= 464 213
imp 207 465
imp 423 466
all 467
all 468
all 469
all 470
+ 54 203
= 472 20
+ 463 211
= 474 213
imp 207 475
imp 473 476
all 477
all 478
all 479
all 480
all 481
spec 222 54 232
spec 482 1 483
spec 471 368 484
spec 462 375 485
spec 444 54 486
spec 422 363 487
spec 402 0 488
spec 3 54 232
mp 381 489 490
+ 367 374
= 492 362
+ 386 390
= 494 393
+ 55 386
+ 51 390
+ 496 497
+ 55 393
= 498 499
imp 495 500
imp 381 501
+ 407 411
= 503 8
+ 55 407
+ 51 411
+ 505 506
= 507 418
imp 504 508
imp 381 509
all 510
+ 429 433
= 512 8
+ 55 429
+ 51 433
+ 514 515
= 516 213
imp 513 517
imp 423 518
all 519
all 520
+ 450 96
= 522 8
+ 55 450
+ 524 455
= 525 213
imp 523 526
imp 423 527
all 528
all 529
all 530
spec 471 367 484
spec 531 374 532
spec 521 54 533
spec 511 362 534
spec 502 8 535
mp 381 536 490
+ 361 373
= 538 361
+ 1 54
= 540 54
+ 385 389
= 542 385
+ 51 385
+ 55 389
+ 544 545
+ 55 385
= 546 547
imp 543 548
imp 541 549
+ 406 410
= 551 8
+ 51 406
+ 55 410
+ 553 554
= 555 418
imp 552 556
imp 541 557
all 558
= 540 20
+ 428 432
= 561 8
+ 51 428
+ 55 432
+ 563 564
= 565 213
imp 562 566
imp 560 567
all 568
all 569
+ 449 96
= 571 8
+ 51 449
+ 55 96
+ 573 574
= 575 213
imp 572 576
imp 560 577
all 578
all 579
all 580
+ 51 111
+ 582 574
= 583 213
imp 207 584
imp 560 585
all 586
all 587
all 588
all 589
+ 1 203
= 591 20
+ 582 211
= 593 213
imp 207 594
imp 592 595
all 596
all 597
all 598
all 599
all 600
spec 222 1 232
spec 601 54 602
spec 590 361 603
spec 581 373 604
spec 570 54 605
spec 559 361 606
spec 550 20 607
spec 6 54 232
mp 541 608 609
+ 360 372
= 611 360
+ 384 388
= 613 384
+ 55 384
+ 51 388
+ 615 616
= 617 615
imp 614 618
imp 381 619
+ 405 409
= 621 8
+ 55 405
+ 51 409
+ 623 624
= 625 418
imp 622 626
imp 381 627
all 628
+ 427 431
= 630 8
+ 55 427
+ 51 431
+ 632 633
= 634 213
imp 631 635
imp 423 636
all 637
all 638
+ 448 96
= 640 8
+ 55 448
+ 642 455
= 643 213
imp 641 644
imp 423 645
all 646
all 647
all 648
spec 471 360 484
spec 649 372 650
spec 639 54 651
spec 629 360 652
spec 620 96 653
mp 381 654 490
+ 359 1
= 656 359
+ 1 1
= 658 1
+ 51 359
+ 51 1
+ 660 661
= 662 660
imp 657 663
imp 659 664
= 656 8
+ 51 8
= 662 667
imp 666 668
imp 659 669
all 670
= 658 20
= 662 213
imp 666 673
imp 672 674
all 675
all 676
+ 359 96
= 678 8
+ 660 455
= 680 213
imp 679 681
imp 672 682
all 683
all 684
all 685
+ 582 455
= 687 213
imp 207 688
imp 672 689
all 690
all 691
all 692
all 693
spec 601 1 602
spec 694 359 695
spec 686 1 696
spec 677 1 697
spec 671 359 698
spec 665 111 699
spec 3 1 232
mp 659 700 701
spec 3 359 232
mp 657 702 703
mp 612 655 704
mp 539 610 705
mp 493 537 706
mp 379 491 707
= 20 376
= 344 369
+ 355 387
= 292 711
= 96 0
+ 711 0
= 293 714
imp 713 715
imp 712 716
= 310 8
= 111 0
= 311 11
imp 719 720
imp 718 721
all 722
s 202
+ 224 724
+ 725 96
= 726 8
+ 726 20
= 728 11
imp 183 729
imp 727 730
all 731
all 732
spec 190 344 232
spec 733 20 734
spec 723 369 735
spec 717 376 736
= 292 0
+ 51 368
+ 195 373
+ 370 740
+ 55 741
+ 739 742
+ 368 741
= 744 368
+ 371 389
+ 195 746
+ 387 747
= 748 387
+ 51 387
+ 55 747
+ 750 751
= 752 396
imp 749 753
imp 541 754
+ 358 410
+ 371 756
+ 408 757
= 758 8
+ 51 408
+ 55 757
+ 760 761
= 762 418
imp 759 763
imp 541 764
all 765
+ 383 432
+ 358 767
+ 430 768
= 769 8
+ 51 430
+ 55 768
+ 771 772
= 773 213
imp 770 774
imp 560 775
all 776
all 777
+ 51 451
+ 779 574
= 780 213
imp 453 781
imp 560 782
all 783
all 784
all 785
spec 590 368 603
spec 786 741 787
spec 778 54 788
spec 766 368 789
spec 755 0 790
mp 541 791 609
+ 367 740
= 793 367
+ 386 746
= 795 386
+ 51 746
+ 496 797
= 798 496
imp 796 799
imp 381 800
+ 407 756
= 802 8
+ 51 756
+ 505 804
= 805 418
imp 803 806
imp 381 807
all 808
+ 429 767
= 810 8
+ 51 767
+ 514 812
= 813 213
imp 811 814
imp 423 815
all 816
all 817
spec 531 740 532
spec 818 54 819
spec 809 367 820
spec 801 8 821
mp 381 822 490
+ 51 389
+ 544 824
= 825 544
imp 543 826
imp 659 827
+ 51 410
+ 553 829
= 830 667
imp 552 831
imp 659 832
all 833
+ 51 432
+ 563 835
= 836 213
imp 562 837
imp 672 838
all 839
all 840
+ 573 455
= 842 213
imp 572 843
imp 672 844
all 845
all 846
all 847
spec 694 361 695
spec 848 373 849
spec 841 1 850
spec 834 361 851
spec 828 20 852
mp 659 853 701
mp 539 854 705
mp 794 823 855
mp 745 792 856
= 0 742
= 343 739
+ 370 387
= 291 860
+ 860 0
= 292 862
imp 88 863
imp 861 864
= 309 8
= 310 11
imp 183 867
imp 866 868
all 869
= 725 8
+ 725 20
= 872 11
imp 183 873
imp 871 874
all 875
all 876
spec 190 343 232
spec 877 0 878
spec 870 739 879
spec 865 742 880
= 291 0
+ 358 54
+ 371 883
+ 195 884
+ 355 885
+ 51 886
+ 357 883
+ 195 888
+ 370 889
+ 51 890
+ 887 891
+ 886 890
= 893 368
+ 383 54
+ 358 895
+ 371 896
+ 356 897
+ 382 895
+ 371 899
+ 195 900
+ 898 901
= 902 387
+ 51 898
+ 51 901
+ 904 905
= 906 750
imp 903 907
imp 659 908
+ 404 54
+ 383 910
+ 358 911
+ 357 912
+ 403 910
+ 358 914
+ 371 915
+ 913 916
= 917 8
+ 51 913
+ 51 916
+ 919 920
= 921 667
imp 918 922
imp 659 923
all 924
+ 426 54
+ 404 926
+ 383 927
+ 382 928
+ 424 926
+ 383 930
+ 358 931
+ 929 932
= 933 8
+ 51 929
+ 51 932
+ 935 936
= 937 213
imp 934 938
imp 672 939
all 940
all 941
+ 447 54
+ 426 943
+ 404 944
+ 403 945
+ 946 96
= 947 8
+ 51 946
+ 949 455
= 950 213
imp 948 951
imp 672 952
all 953
all 954
all 955
spec 694 886 695
spec 956 890 957
spec 942 1 958
spec 925 368 959
spec 909 0 960
mp 659 961 701
+ 885 889
= 963 367
+ 897 900
= 965 386
+ 55 897
+ 51 900
+ 967 968
= 969 496
imp 966 970
imp 381 971
+ 912 915
= 973 8
+ 55 912
+ 51 915
+ 975 976
= 977 418
imp 974 978
imp 381 979
all 980
+ 928 931
= 982 8
+ 55 928
+ 51 931
+ 984 985
= 986 213
imp 983 987
imp 423 988
all 989
all 990
+ 945 96
= 992 8
+ 55 945
+ 994 455
= 995 213
imp 993 996
imp 423 997
all 998
all 999
all 1000
spec 471 885 484
spec 1001 889 1002
spec 991 54 1003
spec 981 367 1004
spec 972 8 1005
mp 381 1006 490
+ 884 888
= 1008 361
+ 896 899
= 1010 385
+ 51 896
+ 51 899
+ 1012 1013
= 1014 544
imp 1011 1015
imp 659 1016
+ 911 914
= 1018 8
+ 51 911
+ 51 914
+ 1020 1021
= 1022 667
imp 1019 1023
imp 659 1024
all 1025
+ 927 930
= 1027 8
+ 51 927
+ 51 930
+ 1029 1030
= 1031 213
imp 1028 1032
imp 672 1033
all 1034
all 1035
+ 944 96
= 1037 8
+ 51 944
+ 1039 455
= 1040 213
imp 1038 1041
imp 672 1042
all 1043
all 1044
all 1045
spec 694 884 695
spec 1046 888 1047
spec 1036 1 1048
spec 1026 361 1049
spec 1017 20 1050
mp 659 1051 701
+ 883 883
= 1053 360
+ 895 895
= 1055 384
+ 51 895
+ 55 895
+ 1057 1058
= 1059 615
imp 1056 1060
imp 541 1061
+ 910 910
= 1063 8
+ 51 910
+ 55 910
+ 1065 1066
= 1067 418
imp 1064 1068
imp 541 1069
all 1070
+ 926 926
= 1072 8
+ 51 926
+ 55 926
+ 1074 1075
= 1076 213
imp 1073 1077
imp 560 1078
all 1079
all 1080
+ 943 96
= 1082 8
+ 51 943
+ 1084 574
= 1085 213
imp 1083 1086
imp 560 1087
all 1088
all 1089
all 1090
spec 590 883 603
spec 1091 883 1092
spec 1081 54 1093
spec 1071 360 1094
spec 1062 96 1095
mp 541 1096 609
+ 54 54
= 1098 359
+ 51 54
+ 1100 1100
= 1101 660
imp 1099 1102
imp 659 1103
= 1098 8
= 1101 667
imp 1105 1106
imp 659 1107
all 1108
= 1101 213
imp 1105 1110
imp 672 1111
all 1112
all 1113
+ 54 96
= 1115 8
+ 1100 455
= 1117 213
imp 1116 1118
imp 672 1119
all 1120
all 1121
all 1122
spec 694 54 695
spec 1123 54 1124
spec 1114 1 1125
spec 1109 359 1126
spec 1104 111 1127
mp 659 1128 701
= 1098 0
s 380
= 1131 147
refl 1131
law 1133
subst 1132 380 54 490 1134
addS 54 1
law 1136
subst 1130 1131 359 1135 1137
mp 1099 1129 1138
mp 1054 1097 1139
mp 1009 1052 1140
mp 964 1007 1141
mp 894 962 1142
= 244 891
= 9 887
+ 370 898
= 130 1146
= 224 0
+ 1146 0
= 291 1149
imp 1148 1150
imp 1147 1151
= 244 8
= 308 0
= 309 11
imp 1154 1155
imp 1153 1156
all 1157
= 224 8
+ 224 20
= 1160 11
imp 183 1161
imp 1159 1162
all 1163
all 1164
spec 190 9 232
spec 1165 244 1166
spec 1158 887 1167
spec 1152 891 1168
= 130 0
+ 54 8
+ 54 20
= 1172 0
+ 370 885
+ 51 1174
+ 355 740
+ 51 1176
+ 1175 1177
+ 1174 1176
= 1179 886
+ 195 897
+ 356 746
+ 1181 1182
= 1183 898
+ 51 1181
+ 51 1182
+ 1185 1186
= 1187 904
imp 1184 1188
imp 659 1189
+ 371 912
+ 357 756
+ 1191 1192
= 1193 8
+ 51 1191
+ 51 1192
+ 1195 1196
= 1197 667
imp 1194 1198
imp 659 1199
all 1200
+ 358 928
+ 382 767
+ 1202 1203
= 1204 8
+ 51 1202
+ 51 1203
+ 1206 1207
= 1208 213
imp 1205 1209
imp 672 1210
all 1211
all 1212
+ 383 945
+ 1214 96
= 1215 8
+ 51 1214
+ 1217 455
= 1218 213
imp 1216 1219
imp 672 1220
all 1221
all 1222
all 1223
spec 694 1174 695
spec 1224 1176 1225
spec 1213 1 1226
spec 1201 886 1227
spec 1190 0 1228
mp 659 1229 701
+ 885 740
= 1231 885
+ 897 746
= 1233 897
+ 51 897
+ 55 746
+ 1235 1236
= 1237 967
imp 1234 1238
imp 541 1239
+ 912 756
= 1241 8
+ 51 912
+ 55 756
+ 1243 1244
= 1245 418
imp 1242 1246
imp 541 1247
all 1248
+ 928 767
= 1250 8
+ 51 928
+ 55 767
+ 1252 1253
= 1254 213
imp 1251 1255
imp 560 1256
all 1257
all 1258
+ 51 945
+ 1260 574
= 1261 213
imp 993 1262
imp 560 1263
all 1264
all 1265
all 1266
spec 590 885 603
spec 1267 740 1268
spec 1259 54 1269
spec 1249 885 1270
spec 1240 8 1271
mp 541 1272 609
+ 884 373
= 1274 884
+ 896 389
= 1276 896
+ 1012 824
= 1278 1012
imp 1277 1279
imp 659 1280
+ 911 410
= 1282 8
+ 1020 829
= 1284 667
imp 1283 1285
imp 659 1286
all 1287
+ 927 432
= 1289 8
+ 1029 835
= 1291 213
imp 1290 1292
imp 672 1293
all 1294
all 1295
spec 1046 373 1047
spec 1296 1 1297
spec 1288 884 1298
spec 1281 20 1299
mp 659 1300 701
+ 883 372
= 1302 883
+ 895 388
= 1304 895
+ 1057 616
= 1306 1057
imp 1305 1307
imp 659 1308
+ 910 409
= 1310 8
+ 1065 624
= 1312 667
imp 1311 1313
imp 659 1314
all 1315
+ 926 431
= 1317 8
+ 1074 633
= 1319 213
imp 1318 1320
imp 672 1321
all 1322
all 1323
+ 1084 455
= 1325 213
imp 1083 1326
imp 672 1327
all 1328
all 1329
all 1330
spec 694 883 695
spec 1331 372 1332
spec 1324 1 1333
spec 1316 883 1334
spec 1309 96 1335
mp 659 1336 701
+ 1100 661
= 1338 1100
imp 381 1339
imp 659 1340
= 380 8
= 1338 667
imp 1342 1343
imp 659 1344
all 1345
= 1338 213
imp 1342 1347
imp 672 1348
all 1349
all 1350
spec 1123 1 1124
spec 1351 1 1352
spec 1346 54 1353
spec 1341 111 1354
mp 659 1355 701
mp 381 1356 490
mp 1303 1337 1357
mp 1275 1301 1358
mp 1232 1273 1359
mp 1180 1230 1360
= 8 1177
= 54 1175
+ 370 1181
= 54 1364
+ 1364 0
= 1172 1366
imp 183 1367
imp 1365 1368
= 54 8
= 1115 11
imp 713 1371
imp 1370 1372
all 1373
= 1172 11
imp 183 1375
imp 1370 1376
all 1377
all 1378
spec 190 54 232
spec 1379 8 1380
spec 1374 1175 1381
spec 1369 1177 1382
= 54 1174
= 54 0
+ 370 0
= 54 1386
imp 1385 1387
spec 200 0 232
spec 199 54 1389
spec 1388 1174 1390
= 54 885
= 54 196
imp 1385 1393
+ 371 0
= 8 1395
imp 88 1396
all 1397
spec 200 8 232
spec 1398 54 1399
spec 1394 885 1400
= 54 884
= 54 1395
imp 1385 1403
+ 358 0
= 8 1405
imp 88 1406
all 1407
spec 200 20 232
spec 1408 54 1409
spec 1404 884 1410
= 54 883
= 54 1405
imp 1385 1413
+ 383 0
= 8 1415
imp 88 1416
all 1417
spec 200 96 232
spec 1418 54 1419
spec 1414 883 1420
= 54 54
= 54 1415
imp 1385 1423
+ 404 0
= 8 1425
imp 88 1426
all 1427
spec 200 111 232
spec 1428 54 1429
spec 1424 54 1430
refl 54
law 1432
mp 1422 1431 1433
mp 1412 1421 1434
mp 1402 1411 1435
mp 1392 1401 1436
mp 1384 1391 1437
mp 1363 1383 1438
+ 370 1182
= 0 1440
= 1440 0
+ 1 8
spec 6 8 232
+ 1 1176
+ 1 1182
= 1446 5
= 1182 0
+ 8 1
add0 8
law 1450
+ 8 740
+ 20 746
= 1453 28
= 746 0
add0 1
law 1456
+ 1 373
+ 1 389
= 1459 5
= 389 0
+ 1 372
+ 1 388
= 1463 5
= 388 0
= 388 2
spec 52 111 232
refl 372
law 1468
subst 1466 358 1 1467 1469
subst 1465 658 1 1457 1470
refl 1462
law 1472
subst 1464 372 1 1471 1473
+ 0 388
= 389 1475
spec 52 96 232
refl 373
law 1478
subst 1476 371 1 1477 1479
subst 1461 1462 658 1474 1480
subst 1461 658 1 1457 1481
refl 1458
law 1483
subst 1460 373 1 1482 1484
+ 0 389
= 746 1486
spec 52 20 232
refl 740
law 1489
subst 1487 195 1 1488 1490
subst 1455 1458 658 1485 1491
subst 1455 658 1 1457 1492
refl 1452
law 1494
subst 1454 740 1 1493 1495
+ 0 746
= 1182 1497
spec 56 8 232
refl 1176
law 1500
subst 1498 355 8 1499 1501
subst 1448 1452 1449 1496 1502
subst 1448 1449 8 1451 1503
refl 1445
law 1505
subst 1447 1176 8 1504 1506
+ 0 1182
= 1440 1508
spec 52 0 232
refl 1177
law 1511
subst 1509 51 1 1510 1512
subst 1442 1445 1443 1507 1513
subst 1442 1443 8 1444 1514
subst 1441 1177 8 1515 1512
mp 1362 1439 1516
subst 1173 1178 887 1361 1517
spec 193 8 232
subst 1170 1171 887 1518 1519
mp 1145 1169 1520
+ 54 111
= 1522 0
+ 357 372
+ 195 1524
+ 370 1525
+ 51 1526
+ 1175 1527
+ 1174 1526
= 1529 890
+ 382 388
+ 371 1531
+ 195 1532
+ 1181 1533
= 1534 901
+ 51 1533
+ 1185 1536
= 1537 905
imp 1535 1538
imp 659 1539
+ 403 409
+ 358 1541
+ 371 1542
+ 1191 1543
= 1544 8
+ 51 1543
+ 1195 1546
= 1547 667
imp 1545 1548
imp 659 1549
all 1550
+ 424 431
+ 383 1552
+ 358 1553
+ 1202 1554
= 1555 8
+ 51 1554
+ 1206 1557
= 1558 213
imp 1556 1559
imp 672 1560
all 1561
all 1562
spec 1224 1526 1225
spec 1563 1 1564
spec 1551 890 1565
spec 1540 0 1566
mp 659 1567 701
+ 885 1525
= 1569 889
+ 897 1532
= 1571 900
+ 51 1532
+ 1235 1573
= 1574 968
imp 1572 1575
imp 659 1576
+ 912 1542
= 1578 8
+ 51 1542
+ 1243 1580
= 1581 667
imp 1579 1582
imp 659 1583
all 1584
+ 928 1553
= 1586 8
+ 51 1553
+ 1252 1588
= 1589 213
imp 1587 1590
imp 672 1591
all 1592
all 1593
+ 1260 455
= 1595 213
imp 993 1596
imp 672 1597
all 1598
all 1599
all 1600
spec 694 885 695
spec 1601 1525 1602
spec 1594 1 1603
spec 1585 889 1604
spec 1577 8 1605
mp 659 1606 701
+ 884 1524
= 1608 888
+ 896 1531
= 1610 899
+ 51 1531
+ 1012 1612
= 1613 1013
imp 1611 1614
imp 659 1615
+ 911 1541
= 1617 8
+ 51 1541
+ 1020 1619
= 1620 667
imp 1618 1621
imp 659 1622
all 1623
+ 927 1552
= 1625 8
+ 51 1552
+ 1029 1627
= 1628 213
imp 1626 1629
imp 672 1630
all 1631
all 1632
spec 1046 1524 1047
spec 1633 1 1634
spec 1624 888 1635
spec 1616 20 1636
mp 659 1637 701
+ 55 388
+ 1057 1639
= 1640 1058
imp 1305 1641
imp 541 1642
+ 55 409
+ 1065 1644
= 1645 418
imp 1311 1646
imp 541 1647
all 1648
+ 55 431
+ 1074 1650
= 1651 213
imp 1318 1652
imp 560 1653
all 1654
all 1655
spec 1091 372 1092
spec 1656 54 1657
spec 1649 883 1658
spec 1643 96 1659
mp 541 1660 609
mp 1303 1661 1357
mp 1609 1638 1662
mp 1570 1607 1663
mp 1530 1568 1664
= 96 1527
= 1522 1366
imp 719 1667
imp 1365 1668
= 203 0
= 472 11
imp 1670 1671
imp 1370 1672
all 1673
spec 1379 96 1380
spec 1674 1175 1675
spec 1669 1527 1676
mp 1363 1677 1438
+ 370 1533
= 0 1679
= 1679 0
+ 1 96
spec 6 96 232
+ 1 1526
+ 1 1533
= 1685 5
= 1533 0
+ 1 1525
+ 1 1532
= 1689 5
= 1532 0
+ 1 1524
+ 1 1531
= 1693 5
= 1531 0
+ 96 1
add0 96
law 1697
+ 96 372
+ 111 388
= 1700 112
refl 1699
law 1702
subst 1701 372 1 1471 1703
= 1531 1475
spec 56 96 232
refl 1524
law 1707
subst 1705 357 96 1706 1708
subst 1695 1699 1696 1704 1709
subst 1695 1696 96 1698 1710
refl 1692
law 1712
subst 1694 1524 96 1711 1713
+ 0 1531
= 1532 1715
refl 1525
law 1717
subst 1716 195 1 1488 1718
subst 1691 1692 1682 1714 1719
subst 1691 1682 96 1683 1720
refl 1688
law 1722
subst 1690 1525 96 1721 1723
+ 0 1532
= 1533 1725
spec 52 8 232
refl 1526
law 1728
subst 1726 370 1 1727 1729
subst 1687 1688 1682 1724 1730
subst 1687 1682 96 1683 1731
refl 1684
law 1733
subst 1686 1526 96 1732 1734
+ 0 1533
= 1679 1736
refl 1527
law 1738
subst 1737 51 1 1510 1739
subst 1681 1684 1682 1735 1740
subst 1681 1682 96 1683 1741
subst 1680 1527 96 1742 1739
mp 1666 1678 1743
subst 1523 1528 891 1665 1744
spec 193 96 232
subst 1148 1115 891 1745 1746
mp 1144 1521 1747
subst 882 892 739 1143 1748
mp 859 881 1749
+ 355 747
= 0 1751
= 1751 0
add0 0
law 1754
+ 0 741
+ 8 747
= 1757 11
= 747 0
+ 1 740
+ 1 746
= 1761 5
refl 1760
law 1763
subst 1762 740 1 1493 1764
= 747 1497
refl 741
law 1767
subst 1766 370 1 1727 1768
subst 1759 1760 658 1765 1769
subst 1759 658 1 1457 1770
refl 1756
law 1772
subst 1758 741 1 1771 1773
+ 0 747
= 1751 1775
spec 56 0 232
refl 742
law 1778
subst 1776 55 0 1777 1779
subst 1753 1756 2 1774 1780
subst 1753 2 0 1755 1781
subst 1752 742 0 1782 1779
mp 858 1750 1783
subst 738 743 369 857 1784
mp 710 737 1785
+ 370 391
= 0 1787
= 1787 0
+ 1 20
spec 6 20 232
+ 1 375
+ 1 391
= 1793 5
= 391 0
+ 1 374
+ 1 390
= 1797 5
= 390 0
+ 20 1
add0 20
law 1801
+ 20 373
+ 96 389
= 1804 97
refl 1803
law 1806
subst 1805 373 1 1482 1807
= 390 1486
spec 56 20 232
refl 374
law 1811
subst 1809 356 20 1810 1812
subst 1799 1803 1800 1808 1813
subst 1799 1800 20 1802 1814
refl 1796
law 1816
subst 1798 374 20 1815 1817
+ 0 390
= 391 1819
refl 375
law 1821
subst 1820 370 1 1727 1822
subst 1795 1796 1790 1818 1823
subst 1795 1790 20 1791 1824
refl 1792
law 1826
subst 1794 375 20 1825 1827
+ 0 391
= 1787 1829
refl 376
law 1831
subst 1830 51 1 1510 1832
subst 1789 1792 1790 1828 1833
subst 1789 1790 20 1791 1834
subst 1788 376 20 1835 1832
mp 709 1786 1836
subst 366 377 364 708 1837
refl 345
law 1839
subst 365 345 364 1838 1840
+ 51 741
+ 364 1842
+ 363 741
= 1844 363
+ 394 747
= 1846 394
+ 51 747
+ 399 1848
= 1849 399
imp 1847 1850
imp 381 1851
+ 382 406
+ 357 1853
+ 1854 757
= 1855 8
+ 55 1854
+ 51 757
+ 1857 1858
= 1859 418
imp 1856 1860
imp 381 1861
all 1862
+ 403 428
+ 382 1864
+ 1865 768
= 1866 8
+ 55 1865
+ 51 768
+ 1868 1869
= 1870 213
imp 1867 1871
imp 423 1872
all 1873
all 1874
+ 424 449
+ 403 1876
+ 1877 96
= 1878 8
+ 55 1877
+ 1880 455
= 1881 213
imp 1879 1882
imp 423 1883
all 1884
all 1885
all 1886
spec 471 363 484
spec 1887 741 1888
spec 1875 54 1889
spec 1863 363 1890
spec 1852 0 1891
mp 381 1892 490
+ 362 740
= 1894 362
+ 393 746
= 1896 393
+ 499 797
= 1898 499
imp 1897 1899
imp 381 1900
+ 1853 756
= 1902 8
+ 55 1853
+ 1904 804
= 1905 418
imp 1903 1906
imp 381 1907
all 1908
+ 1864 767
= 1910 8
+ 55 1864
+ 1912 812
= 1913 213
imp 1911 1914
imp 423 1915
all 1916
all 1917
+ 1876 96
= 1919 8
+ 55 1876
+ 1921 455
= 1922 213
imp 1920 1923
imp 423 1924
all 1925
all 1926
all 1927
spec 471 362 484
spec 1928 740 1929
spec 1918 54 1930
spec 1909 362 1931
spec 1901 8 1932
mp 381 1933 490
+ 547 824
= 1935 547
imp 543 1936
imp 381 1937
+ 55 406
+ 1939 829
= 1940 418
imp 552 1941
imp 381 1942
all 1943
+ 55 428
+ 1945 835
= 1946 213
imp 562 1947
imp 423 1948
all 1949
all 1950
+ 55 449
+ 1952 455
= 1953 213
imp 572 1954
imp 423 1955
all 1956
all 1957
all 1958
spec 471 361 484
spec 1959 373 1960
spec 1951 54 1961
spec 1944 361 1962
spec 1938 20 1963
mp 381 1964 490
mp 539 1965 705
mp 1895 1934 1966
mp 1845 1893 1967
= 1 1842
= 346 364
+ 355 394
= 282 1971
= 1 0
+ 1971 0
= 353 1974
imp 1973 1975
imp 1972 1976
= 306 8
+ 306 1
= 1979 11
imp 1973 1980
imp 1978 1981
all 1982
= 330 8
+ 330 20
= 1985 11
imp 183 1986
imp 1984 1987
all 1988
all 1989
spec 190 346 232
spec 1990 1 1991
spec 1983 364 1992
spec 1977 1842 1993
= 282 0
+ 54 289
+ 54 281
= 1997 0
+ 356 888
+ 355 1999
+ 55 2000
+ 1175 2001
+ 1174 2000
= 2003 363
+ 357 899
+ 356 2005
+ 1181 2006
= 2007 394
+ 55 2006
+ 1185 2009
= 2010 399
imp 2008 2011
imp 541 2012
+ 382 914
+ 357 2014
+ 1191 2015
= 2016 8
+ 55 2015
+ 1195 2018
= 2019 418
imp 2017 2020
imp 541 2021
all 2022
+ 403 930
+ 382 2024
+ 1202 2025
= 2026 8
+ 55 2025
+ 1206 2028
= 2029 213
imp 2027 2030
imp 560 2031
all 2032
all 2033
+ 1217 574
= 2035 213
imp 1216 2036
imp 560 2037
all 2038
all 2039
all 2040
spec 590 1174 603
spec 2041 2000 2042
spec 2034 54 2043
spec 2023 363 2044
spec 2013 0 2045
mp 541 2046 609
+ 885 1999
= 2048 362
+ 897 2005
= 2050 393
+ 55 2005
+ 1235 2052
= 2053 499
imp 2051 2054
imp 541 2055
+ 912 2014
= 2057 8
+ 55 2014
+ 1243 2059
= 2060 418
imp 2058 2061
imp 541 2062
all 2063
+ 928 2024
= 2065 8
+ 55 2024
+ 1252 2067
= 2068 213
imp 2066 2069
imp 560 2070
all 2071
all 2072
spec 1267 1999 1268
spec 2073 54 2074
spec 2064 362 2075
spec 2056 8 2076
mp 541 2077 609
+ 55 899
+ 1012 2079
= 2080 547
imp 1011 2081
imp 541 2082
+ 55 914
+ 1020 2084
= 2085 418
imp 1019 2086
imp 541 2087
all 2088
+ 55 930
+ 1029 2090
= 2091 213
imp 1028 2092
imp 560 2093
all 2094
all 2095
+ 1039 574
= 2097 213
imp 1038 2098
imp 560 2099
all 2100
all 2101
all 2102
spec 590 884 603
spec 2103 888 2104
spec 2096 54 2105
spec 2089 361 2106
spec 2083 20 2107
mp 541 2108 609
mp 1009 2109 1140
mp 2049 2078 2110
mp 2004 2047 2111
= 289 2001
= 281 0
= 1997 1366
imp 2114 2115
imp 1365 2116
= 305 0
+ 54 305
= 2119 11
imp 2118 2120
imp 1370 2121
all 2122
spec 1379 289 1380
spec 2123 1175 2124
spec 2117 2001 2125
mp 1363 2126 1438
+ 356 884
+ 355 2128
+ 55 2129
+ 2130 1527
+ 2129 1526
= 2132 2000
+ 357 896
+ 356 2134
+ 2135 1533
= 2136 2006
+ 55 2135
+ 2138 1536
= 2139 2009
imp 2137 2140
imp 381 2141
+ 382 911
+ 357 2143
+ 2144 1543
= 2145 8
+ 55 2144
+ 2147 1546
= 2148 418
imp 2146 2149
imp 381 2150
all 2151
+ 403 927
+ 382 2153
+ 2154 1554
= 2155 8
+ 55 2154
+ 2157 1557
= 2158 213
imp 2156 2159
imp 423 2160
all 2161
all 2162
+ 424 944
+ 403 2164
+ 2165 96
= 2166 8
+ 55 2165
+ 2168 455
= 2169 213
imp 2167 2170
imp 423 2171
all 2172
all 2173
all 2174
spec 471 2129 484
spec 2175 1526 2176
spec 2163 54 2177
spec 2152 2000 2178
spec 2142 0 2179
mp 381 2180 490
+ 2128 1525
= 2182 1999
+ 2134 1532
= 2184 2005
+ 55 2134
+ 2186 1573
= 2187 2052
imp 2185 2188
imp 381 2189
+ 2143 1542
= 2191 8
+ 55 2143
+ 2193 1580
= 2194 418
imp 2192 2195
imp 381 2196
all 2197
+ 2153 1553
= 2199 8
+ 55 2153
+ 2201 1588
= 2202 213
imp 2200 2203
imp 423 2204
all 2205
all 2206
+ 2164 96
= 2208 8
+ 55 2164
+ 2210 455
= 2211 213
imp 2209 2212
imp 423 2213
all 2214
all 2215
all 2216
spec 471 2128 484
spec 2217 1525 2218
spec 2207 54 2219
spec 2198 1999 2220
spec 2190 8 2221
mp 381 2222 490
+ 55 896
+ 2224 1612
= 2225 2079
imp 1611 2226
imp 381 2227
+ 55 911
+ 2229 1619
= 2230 418
imp 1618 2231
imp 381 2232
all 2233
+ 55 927
+ 2235 1627
= 2236 213
imp 1626 2237
imp 423 2238
all 2239
all 2240
+ 55 944
+ 2242 455
= 2243 213
imp 1038 2244
imp 423 2245
all 2246
all 2247
all 2248
spec 471 884 484
spec 2249 1524 2250
spec 2241 54 2251
spec 2234 888 2252
spec 2228 20 2253
mp 381 2254 490
mp 1609 2255 1662
mp 2183 2223 2256
mp 2133 2181 2257
= 288 2130
+ 355 2135
= 280 2260
+ 2260 0
= 281 2262
imp 719 2263
imp 2261 2264
= 304 8
= 305 11
imp 1670 2267
imp 2266 2268
all 2269
= 328 8
+ 328 20
= 2272 11
imp 183 2273
imp 2271 2274
all 2275
all 2276
spec 190 288 232
spec 2277 96 2278
spec 2270 2130 2279
spec 2265 1527 2280
= 280 0
+ 55 1176
+ 370 2128
+ 51 2284
+ 2283 2285
+ 1176 2284
= 2287 2129
+ 195 2134
+ 1182 2289
= 2290 2135
+ 55 1182
+ 51 2289
+ 2292 2293
= 2294 2138
imp 2291 2295
imp 381 2296
+ 371 2143
+ 1192 2298
= 2299 8
+ 55 1192
+ 51 2298
+ 2301 2302
= 2303 418
imp 2300 2304
imp 381 2305
all 2306
+ 358 2153
+ 1203 2308
= 2309 8
+ 55 1203
+ 51 2308
+ 2311 2312
= 2313 213
imp 2310 2314
imp 423 2315
all 2316
all 2317
+ 447 1
+ 426 2319
+ 404 2320
+ 403 2321
+ 2322 96
= 2323 8
+ 55 2322
+ 2325 455
= 2326 213
imp 2324 2327
imp 423 2328
all 2329
all 2330
all 2331
spec 471 1176 484
spec 2332 2284 2333
spec 2318 54 2334
spec 2307 2129 2335
spec 2297 0 2336
mp 381 2337 490
+ 740 2128
= 2339 2128
+ 746 2134
= 2341 2134
+ 51 2134
+ 1236 2343
= 2344 2186
imp 2342 2345
imp 381 2346
+ 756 2143
= 2348 8
+ 51 2143
+ 1244 2350
= 2351 418
imp 2349 2352
imp 381 2353
all 2354
+ 767 2153
= 2356 8
+ 51 2153
+ 1253 2358
= 2359 213
imp 2357 2360
imp 423 2361
all 2362
all 2363
+ 2321 96
= 2365 8
+ 55 2321
+ 2367 455
= 2368 213
imp 2366 2369
imp 423 2370
all 2371
all 2372
all 2373
spec 471 740 484
spec 2374 2128 2375
spec 2364 54 2376
spec 2355 2128 2377
spec 2347 8 2378
mp 381 2379 490
+ 373 884
= 2381 884
+ 389 896
= 2383 896
+ 824 2224
= 2385 2224
imp 2384 2386
imp 541 2387
+ 410 911
= 2389 8
+ 829 2229
= 2391 418
imp 2390 2392
imp 541 2393
all 2394
+ 432 927
= 2396 8
+ 835 2235
= 2398 213
imp 2397 2399
imp 560 2400
all 2401
all 2402
+ 2320 96
= 2404 8
+ 51 2320
+ 2406 574
= 2407 213
imp 2405 2408
imp 560 2409
all 2410
all 2411
all 2412
spec 590 373 603
spec 2413 884 2414
spec 2403 54 2415
spec 2395 884 2416
spec 2388 20 2417
mp 541 2418 609
+ 372 883
= 2420 883
+ 388 895
= 2422 895
+ 616 1057
= 2424 1057
imp 2423 2425
imp 659 2426
+ 409 910
= 2428 8
+ 624 1065
= 2430 667
imp 2429 2431
imp 659 2432
all 2433
+ 431 926
= 2435 8
+ 633 1074
= 2437 213
imp 2436 2438
imp 672 2439
all 2440
all 2441
+ 2319 96
= 2443 8
+ 51 2319
+ 2445 455
= 2446 213
imp 2444 2447
imp 672 2448
all 2449
all 2450
all 2451
spec 694 372 695
spec 2452 883 2453
spec 2442 1 2454
spec 2434 883 2455
spec 2427 96 2456
mp 659 2457 701
+ 661 1100
= 2459 1100
imp 541 2460
imp 659 2461
= 540 8
= 2459 667
imp 2463 2464
imp 659 2465
all 2466
= 2459 213
imp 2463 2468
imp 672 2469
all 2470
all 2471
= 1682 8
+ 661 455
= 2474 213
imp 2473 2475
imp 672 2476
all 2477
all 2478
all 2479
spec 694 1 695
spec 2480 54 2481
spec 2472 1 2482
spec 2467 54 2483
spec 2462 111 2484
mp 659 2485 701
mp 541 2486 609
mp 2421 2458 2487
mp 2382 2419 2488
mp 2340 2380 2489
mp 2288 2338 2490
= 130 2285
= 16 2283
+ 355 1182
= 279 2494
= 244 0
+ 2494 0
= 280 2497
imp 2496 2498
imp 2495 2499
= 303 8
= 304 11
imp 1148 2502
imp 2501 2503
all 2504
= 327 8
+ 327 20
= 2507 11
imp 183 2508
imp 2506 2509
all 2510
all 2511
spec 190 16 232
spec 2512 130 2513
spec 2505 2283 2514
spec 2500 2285 2515
= 279 0
+ 742 1177
+ 741 1176
= 2519 1176
+ 747 1182
= 2521 1182
+ 751 1186
= 2523 2292
imp 2522 2524
imp 381 2525
+ 757 1192
= 2527 8
+ 761 1196
= 2529 418
imp 2528 2530
imp 381 2531
all 2532
+ 768 1203
= 2534 8
+ 772 1207
= 2536 213
imp 2535 2537
imp 423 2538
all 2539
all 2540
+ 383 2321
+ 2542 96
= 2543 8
+ 55 2542
+ 2545 455
= 2546 213
imp 2544 2547
imp 423 2548
all 2549
all 2550
all 2551
spec 471 741 484
spec 2552 1176 2553
spec 2541 54 2554
spec 2533 1176 2555
spec 2526 0 2556
mp 381 2557 490
+ 740 740
= 2559 740
+ 746 746
= 2561 746
+ 797 1236
= 2563 1236
imp 2562 2564
imp 541 2565
+ 756 756
= 2567 8
+ 804 1244
= 2569 418
imp 2568 2570
imp 541 2571
all 2572
+ 767 767
= 2574 8
+ 812 1253
= 2576 213
imp 2575 2577
imp 560 2578
all 2579
all 2580
+ 51 2321
+ 2582 574
= 2583 213
imp 2366 2584
imp 560 2585
all 2586
all 2587
all 2588
spec 590 740 603
spec 2589 740 2590
spec 2581 54 2591
spec 2573 740 2592
spec 2566 8 2593
mp 541 2594 609
+ 373 373
= 2596 373
+ 389 389
= 2598 389
+ 824 824
= 2600 824
imp 2599 2601
imp 659 2602
+ 410 410
= 2604 8
+ 829 829
= 2606 667
imp 2605 2607
imp 659 2608
all 2609
+ 432 432
= 2611 8
+ 835 835
= 2613 213
imp 2612 2614
imp 672 2615
all 2616
all 2617
+ 2406 455
= 2619 213
imp 2405 2620
imp 672 2621
all 2622
all 2623
all 2624
spec 694 373 695
spec 2625 373 2626
spec 2618 1 2627
spec 2610 373 2628
spec 2603 20 2629
mp 659 2630 701
+ 372 372
= 2632 372
+ 388 388
= 2634 388
+ 616 616
= 2636 616
imp 2635 2637
imp 659 2638
+ 409 409
= 2640 8
+ 624 624
= 2642 667
imp 2641 2643
imp 659 2644
all 2645
+ 431 431
= 2647 8
+ 633 633
= 2649 213
imp 2648 2650
imp 672 2651
all 2652
all 2653
spec 2452 372 2453
spec 2654 1 2655
spec 2646 372 2656
spec 2639 96 2657
mp 659 2658 701
+ 661 661
= 2660 661
imp 659 2661
imp 659 2662
= 658 8
= 2660 667
imp 2664 2665
imp 659 2666
all 2667
= 2660 213
imp 2664 2669
imp 672 2670
all 2671
all 2672
spec 2480 1 2481
spec 2673 1 2674
spec 2668 1 2675
spec 2663 111 2676
mp 659 2677 701
mp 659 2678 701
mp 2633 2659 2679
mp 2597 2631 2680
mp 2560 2595 2681
mp 2520 2558 2682
= 8 1751
+ 1751 0
= 279 2685
imp 183 2686
imp 2684 2687
= 303 11
imp 713 2689
imp 40 2690
all 2691
spec 190 0 232
spec 189 8 2693
spec 2692 742 2694
spec 2688 1177 2695
mp 858 2696 1783
mp 1362 2697 1516
subst 2517 2518 2283 2683 2698
mp 2493 2516 2699
= 1115 0
+ 1175 376
+ 1174 375
= 2703 2284
+ 1181 391
= 2705 2289
+ 1185 397
= 2707 2293
imp 2706 2708
imp 659 2709
+ 1191 412
= 2711 8
+ 1195 416
= 2713 667
imp 2712 2714
imp 659 2715
all 2716
+ 1202 434
= 2718 8
+ 1206 438
= 2720 213
imp 2719 2721
imp 672 2722
all 2723
all 2724
spec 1224 375 1225
spec 2725 1 2726
spec 2717 2284 2727
spec 2710 0 2728
mp 659 2729 701
+ 885 374
= 2731 2128
+ 897 390
= 2733 2134
+ 1235 497
= 2735 2343
imp 2734 2736
imp 659 2737
+ 912 411
= 2739 8
+ 1243 506
= 2741 667
imp 2740 2742
imp 659 2743
all 2744
+ 928 433
= 2746 8
+ 1252 515
= 2748 213
imp 2747 2749
imp 672 2750
all 2751
all 2752
spec 1601 374 1602
spec 2753 1 2754
spec 2745 2128 2755
spec 2738 8 2756
mp 659 2757 701
+ 1012 545
= 2759 2224
imp 1277 2760
imp 541 2761
+ 1020 554
= 2763 418
imp 1283 2764
imp 541 2765
all 2766
+ 1029 564
= 2768 213
imp 1290 2769
imp 560 2770
all 2771
all 2772
spec 2103 373 2104
spec 2773 54 2774
spec 2767 884 2775
spec 2762 20 2776
mp 541 2777 609
mp 1275 2778 1358
mp 2732 2758 2779
mp 2704 2730 2780
= 1115 1366
imp 713 2782
imp 1365 2783
= 1522 11
imp 719 2785
imp 1370 2786
all 2787
spec 1379 20 1380
spec 2788 1175 2789
spec 2784 376 2790
mp 1363 2791 1438
mp 709 2792 1836
subst 2701 2702 2285 2781 2793
spec 193 20 232
subst 2496 1172 2285 2794 2795
mp 2492 2700 2796
subst 2282 2286 2130 2491 2797
mp 2259 2281 2798
mp 1666 2799 1743
subst 2114 2131 2001 2258 2800
mp 2113 2127 2801
subst 1998 2002 364 2112 2802
spec 193 289 232
subst 1995 1996 364 2803 2804
mp 1970 1994 2805
= 1 741
= 1 1386
imp 1973 2808
spec 199 1 1389
spec 2809 741 2810
= 1 740
= 1 196
imp 1973 2813
spec 1398 1 1399
spec 2814 740 2815
= 1 373
= 1 1395
imp 1973 2818
spec 1408 1 1409
spec 2819 373 2820
= 1 372
= 1 1405
imp 1973 2823
spec 1418 1 1419
spec 2824 372 2825
= 1 1
= 1 1415
imp 1973 2828
spec 1428 1 1429
spec 2829 1 2830
refl 1
law 2832
mp 2827 2831 2833
mp 2822 2826 2834
mp 2817 2821 2835
mp 2812 2816 2836
mp 2807 2811 2837
mp 1969 2806 2838
subst 354 1843 364 1968 2839
subst 354 364 345 1841 2840
mp 351 352 2841
intro 2842
mp 302 349 2843
+ 292 0
= 2845 280
imp 2846 83
all 2847
imp 2848 83
+ 310 0
= 2850 304
imp 2851 83
all 2852
imp 2853 83
+ 304 8
= 316 2855
imp 2856 83
all 2857
imp 2858 83
imp 270 2859
imp 2854 2860
+ 726 0
= 2862 328
imp 2863 83
all 2864
imp 2865 83
+ 728 0
+ 328 8
= 2867 2868
imp 2869 83
all 2870
imp 2871 83
imp 92 2872
imp 2866 2873
all 2874
s 425
+ 308 2876
+ 2877 111
+ 2878 0
= 2879 96
imp 2880 83
all 2881
imp 2882 83
+ 2878 20
+ 2884 0
= 2885 119
imp 2886 83
all 2887
imp 2888 83
imp 92 2889
imp 2883 2890
all 2891
all 2892
spec 128 344 232
spec 2893 288 2894
spec 2875 20 2895
spec 2861 96 2896
= 11 244
imp 2898 83
all 2899
imp 2900 83
+ 291 0
= 2902 279
imp 2903 83
all 2904
imp 2905 83
+ 309 0
= 2907 303
imp 2908 83
all 2909
imp 2910 83
+ 303 8
= 2850 2912
imp 2913 83
all 2914
imp 2915 83
imp 92 2916
imp 2911 2917
+ 725 0
= 2919 327
imp 2920 83
all 2921
imp 2922 83
+ 872 0
+ 327 8
= 2924 2925
imp 2926 83
all 2927
imp 2928 83
imp 92 2929
imp 2923 2930
all 2931
+ 2877 0
= 2933 96
imp 2934 83
all 2935
imp 2936 83
+ 2877 20
+ 2938 0
= 2939 119
imp 2940 83
all 2941
imp 2942 83
imp 92 2943
imp 2937 2944
all 2945
all 2946
spec 128 343 232
spec 2947 16 2948
spec 2932 0 2949
spec 2918 130 2950
= 225 20
imp 2952 83
all 2953
imp 2954 83
= 247 20
imp 2956 83
all 2957
imp 2958 83
+ 308 0
= 2960 8
imp 2961 83
all 2962
imp 2963 83
= 2907 21
imp 2965 83
all 2966
imp 2967 83
imp 2964 2968
imp 2959 2969
+ 1160 0
= 2971 119
imp 2972 83
all 2973
imp 2974 83
imp 92 2975
imp 229 2976
all 2977
= 2960 96
imp 2979 83
all 2980
imp 2981 83
+ 308 20
+ 2983 0
= 2984 119
imp 2985 83
all 2986
imp 2987 83
imp 92 2988
imp 2982 2989
all 2990
all 2991
spec 128 9 232
spec 2992 0 2993
spec 2978 244 2994
spec 2970 8 2995
mp 166 2996 232
imp 1148 2964
spec 94 244 232
spec 2998 8 2999
refl 8
law 3001
subst 252 8 244 232 3002
mp 1153 3000 3003
mp 2955 2997 3004
mp 2906 2951 3005
spec 94 0 232
spec 93 130 3007
mp 258 3008 232
mp 2901 3006 3009
mp 2849 2897 3010
mp 265 3011 232
mp 298 2844 3012
mp 287 290 3013
intro 3014
mp 266 278 3015
intro 3016
= 225 8
imp 3018 83
all 3019
imp 3020 83
imp 3021 83
= 11 111
imp 3023 83
all 3024
imp 3025 83
imp 3022 3026
spec 180 20 232
spec 3027 111 3028
+ 96 203
s 3030
+ 3031 0
= 3032 3030
imp 3033 83
all 3034
imp 3035 83
+ 20 111
spec 143 3037 232
+ 203 244
+ 3039 0
= 3040 3030
imp 3041 83
all 3042
imp 3043 83
= 3032 3039
imp 3045 83
all 3046
imp 3047 83
+ 111 202
s 3049
+ 3050 0
+ 202 224
= 3051 3052
imp 3053 83
all 3054
imp 3055 83
+ 3052 0
= 3057 8
imp 3058 83
all 3059
imp 3060 83
= 3051 8
imp 3062 83
all 3063
imp 3064 83
imp 3061 3065
imp 3056 3066
+ 203 425
s 3068
+ 3069 0
= 3070 20
imp 3071 83
all 3072
imp 3073 83
= 3070 8
imp 3075 83
all 3076
imp 3077 83
imp 92 3078
imp 3074 3079
all 3080
+ 111 130
s 3037
spec 109 3083 232
spec 3081 3082 3084
spec 3067 3037 3085
+ 3083 1
= 3087 3082
spec 3046 1 232
+ 3031 1
= 3090 0
+ 382 54
+ 371 3092
+ 356 3093
+ 370 3094
+ 51 3095
= 0 3039
= 3039 0
+ 382 1
+ 371 3099
+ 195 3100
+ 370 3101
+ 51 3102
+ 3103 2285
+ 3102 2284
= 3105 3095
+ 403 1
+ 358 3107
+ 371 3108
+ 195 3109
+ 3110 2289
+ 403 54
+ 358 3112
+ 357 3113
+ 195 3114
= 3111 3115
+ 51 3110
+ 3117 2293
+ 51 3115
= 3118 3119
imp 3116 3120
imp 659 3121
+ 424 1
+ 383 3123
+ 358 3124
+ 371 3125
+ 3126 2298
= 3127 8
+ 51 3126
+ 3129 2302
= 3130 667
imp 3128 3131
imp 659 3132
all 3133
+ 445 1
+ 404 3135
+ 383 3136
+ 358 3137
+ 3138 2308
= 3139 8
+ 51 3138
+ 3141 2312
= 3142 213
imp 3140 3143
imp 672 3144
all 3145
all 3146
* 54 446
+ 3148 1
+ 426 3149
+ 404 3150
+ 383 3151
+ 3152 96
= 3153 8
+ 51 3152
+ 3155 455
= 3156 213
imp 3154 3157
imp 672 3158
all 3159
all 3160
all 3161
spec 694 3102 695
spec 3162 2284 3163
spec 3147 1 3164
spec 3134 3095 3165
spec 3122 0 3166
mp 659 3167 701
+ 3101 2128
= 3169 3094
+ 3109 2134
= 3171 3114
+ 51 3109
+ 3173 2343
+ 51 3114
= 3174 3175
imp 3172 3176
imp 659 3177
+ 3125 2143
= 3179 8
+ 51 3125
+ 3181 2350
= 3182 667
imp 3180 3183
imp 659 3184
all 3185
+ 3137 2153
= 3187 8
+ 51 3137
+ 3189 2358
= 3190 213
imp 3188 3191
imp 672 3192
all 3193
all 3194
+ 3151 96
= 3196 8
+ 51 3151
+ 3198 455
= 3199 213
imp 3197 3200
imp 672 3201
all 3202
all 3203
all 3204
spec 694 3101 695
spec 3205 2128 3206
spec 3195 1 3207
spec 3186 3094 3208
spec 3178 8 3209
mp 659 3210 701
+ 3100 884
= 3212 3093
+ 3108 896
= 3214 3113
+ 51 3108
+ 3216 2224
+ 55 3113
= 3217 3218
imp 3215 3219
imp 541 3220
+ 3124 911
= 3222 8
+ 51 3124
+ 3224 2229
= 3225 418
imp 3223 3226
imp 541 3227
all 3228
+ 3136 927
= 3230 8
+ 51 3136
+ 3232 2235
= 3233 213
imp 3231 3234
imp 560 3235
all 3236
all 3237
+ 3150 96
= 3239 8
+ 51 3150
+ 3241 574
= 3242 213
imp 3240 3243
imp 560 3244
all 3245
all 3246
all 3247
spec 590 3100 603
spec 3248 884 3249
spec 3238 54 3250
spec 3229 3093 3251
spec 3221 20 3252
mp 541 3253 609
+ 3099 883
= 3255 3092
+ 3107 895
= 3257 3112
+ 51 3107
+ 3259 1057
+ 51 3112
= 3260 3261
imp 3258 3262
imp 659 3263
+ 3123 910
= 3265 8
+ 51 3123
+ 3267 1065
= 3268 667
imp 3266 3269
imp 659 3270
all 3271
+ 3135 926
= 3273 8
+ 51 3135
+ 3275 1074
= 3276 213
imp 3274 3277
imp 672 3278
all 3279
all 3280
+ 3149 96
= 3282 8
+ 51 3149
+ 3284 455
= 3285 213
imp 3283 3286
imp 672 3287
all 3288
all 3289
all 3290
spec 694 3099 695
spec 3291 883 3292
spec 3281 1 3293
spec 3272 3092 3294
spec 3264 96 3295
mp 659 3296 701
+ 55 1
+ 3298 1100
+ 55 54
= 3299 3300
imp 541 3301
imp 381 3302
= 3299 418
imp 2463 3304
imp 381 3305
all 3306
= 3299 213
imp 2463 3308
imp 423 3309
all 3310
all 3311
+ 3298 455
= 3313 213
imp 2473 3314
imp 423 3315
all 3316
all 3317
all 3318
spec 471 1 484
spec 3319 54 3320
spec 3312 54 3321
spec 3307 54 3322
spec 3303 111 3323
mp 381 3324 490
mp 541 3325 609
mp 3256 3297 3326
mp 3213 3254 3327
mp 3170 3211 3328
mp 3106 3168 3329
= 111 3103
+ 370 3110
= 203 3332
+ 3332 0
= 3039 3334
imp 2496 3335
imp 3333 3336
= 202 8
= 3052 11
imp 1148 3339
imp 3338 3340
all 3341
= 425 8
+ 425 20
= 3344 11
imp 183 3345
imp 3343 3346
all 3347
all 3348
spec 190 111 232
spec 3349 130 3350
spec 3342 3103 3351
spec 3337 2285 3352
= 0 3332
= 3332 0
+ 1 111
spec 6 111 232
+ 1 3102
+ 1 3110
= 3359 5
= 3110 0
+ 1 3101
+ 1 3109
= 3363 5
= 3109 0
+ 1 3100
+ 1 3108
= 3367 5
= 3108 0
+ 1 3099
+ 1 3107
= 3371 5
= 3107 0
+ 111 1
add0 111
law 3375
= 3107 2
spec 56 111 232
refl 3099
law 3379
subst 3377 382 111 3378 3380
subst 3373 3374 111 3376 3381
refl 3370
law 3383
subst 3372 3099 111 3382 3384
+ 0 3107
= 3108 3386
refl 3100
law 3388
subst 3387 371 1 1477 3389
subst 3369 3370 3356 3385 3390
subst 3369 3356 111 3357 3391
refl 3366
law 3393
subst 3368 3100 111 3392 3394
+ 0 3108
= 3109 3396
refl 3101
law 3398
subst 3397 195 1 1488 3399
subst 3365 3366 3356 3395 3400
subst 3365 3356 111 3357 3401
refl 3362
law 3403
subst 3364 3101 111 3402 3404
+ 0 3109
= 3110 3406
refl 3102
law 3408
subst 3407 370 1 1727 3409
subst 3361 3362 3356 3405 3410
subst 3361 3356 111 3357 3411
refl 3358
law 3413
subst 3360 3102 111 3412 3414
+ 0 3110
= 3332 3416
refl 3103
law 3418
subst 3417 51 1 1510 3419
subst 3355 3358 3356 3415 3420
subst 3355 3356 111 3357 3421
subst 3354 3103 111 3422 3419
mp 3331 3353 3423
mp 2492 3424 2796
subst 3098 3104 3096 3330 3425
refl 3082
law 3427
subst 3097 3082 3096 3426 3428
+ 3096 1842
+ 3095 741
= 3431 3095
+ 3115 747
= 3433 3115
+ 3119 1848
= 3435 3119
imp 3434 3436
imp 659 3437
+ 424 54
+ 383 3439
+ 382 3440
+ 371 3441
+ 3442 757
= 3443 8
+ 51 3442
+ 3445 1858
= 3446 667
imp 3444 3447
imp 659 3448
all 3449
+ 445 54
+ 404 3451
+ 403 3452
+ 358 3453
+ 3454 768
= 3455 8
+ 51 3454
+ 3457 1869
= 3458 213
imp 3456 3459
imp 672 3460
all 3461
all 3462
+ 3148 54
+ 426 3464
+ 424 3465
+ 383 3466
+ 3467 96
= 3468 8
+ 51 3467
+ 3470 455
= 3471 213
imp 3469 3472
imp 672 3473
all 3474
all 3475
all 3476
spec 694 3095 695
spec 3477 741 3478
spec 3463 1 3479
spec 3450 3095 3480
spec 3438 0 3481
mp 659 3482 701
+ 3094 740
= 3484 3094
+ 3114 746
= 3486 3114
+ 3175 797
= 3488 3175
imp 3487 3489
imp 659 3490
+ 3441 756
= 3492 8
+ 51 3441
+ 3494 804
= 3495 667
imp 3493 3496
imp 659 3497
all 3498
+ 3453 767
= 3500 8
+ 51 3453
+ 3502 812
= 3503 213
imp 3501 3504
imp 672 3505
all 3506
all 3507
+ 3466 96
= 3509 8
+ 51 3466
+ 3511 455
= 3512 213
imp 3510 3513
imp 672 3514
all 3515
all 3516
all 3517
spec 694 3094 695
spec 3518 740 3519
spec 3508 1 3520
spec 3499 3094 3521
spec 3491 8 3522
mp 659 3523 701
+ 3093 373
= 3525 3093
+ 3113 389
= 3527 3113
+ 3218 824
= 3529 3218
imp 3528 3530
imp 381 3531
+ 3440 410
= 3533 8
+ 55 3440
+ 3535 829
= 3536 418
imp 3534 3537
imp 381 3538
all 3539
+ 3452 432
= 3541 8
+ 55 3452
+ 3543 835
= 3544 213
imp 3542 3545
imp 423 3546
all 3547
all 3548
+ 3465 96
= 3550 8
+ 55 3465
+ 3552 455
= 3553 213
imp 3551 3554
imp 423 3555
all 3556
all 3557
all 3558
spec 471 3093 484
spec 3559 373 3560
spec 3549 54 3561
spec 3540 3093 3562
spec 3532 20 3563
mp 381 3564 490
+ 3092 372
= 3566 3092
+ 3112 388
= 3568 3112
+ 3261 616
= 3570 3261
imp 3569 3571
imp 659 3572
+ 3439 409
= 3574 8
+ 51 3439
+ 3576 624
= 3577 667
imp 3575 3578
imp 659 3579
all 3580
+ 3451 431
= 3582 8
+ 51 3451
+ 3584 633
= 3585 213
imp 3583 3586
imp 672 3587
all 3588
all 3589
+ 3464 96
= 3591 8
+ 51 3464
+ 3593 455
= 3594 213
imp 3592 3595
imp 672 3596
all 3597
all 3598
all 3599
spec 694 3092 695
spec 3600 372 3601
spec 3590 1 3602
spec 3581 3092 3603
spec 3573 96 3604
mp 659 3605 701
+ 3300 661
= 3607 3300
imp 381 3608
imp 381 3609
= 3607 418
imp 1342 3611
imp 381 3612
all 3613
= 3607 213
imp 1342 3615
imp 423 3616
all 3617
all 3618
+ 3300 455
= 3620 213
imp 1116 3621
imp 423 3622
all 3623
all 3624
all 3625
spec 471 54 484
spec 3626 1 3627
spec 3619 54 3628
spec 3614 54 3629
spec 3610 111 3630
mp 381 3631 490
mp 381 3632 490
mp 3567 3606 3633
mp 3526 3565 3634
mp 3485 3524 3635
mp 3432 3483 3636
= 3083 3096
+ 370 3115
= 3031 3639
+ 3639 0
= 3090 3641
imp 1973 3642
imp 3640 3643
= 3050 8
+ 3050 1
= 3646 11
imp 1973 3647
imp 3645 3648
all 3649
= 3069 8
+ 3069 20
= 3652 11
imp 183 3653
imp 3651 3654
all 3655
all 3656
spec 190 3083 232
spec 3657 1 3658
spec 3650 3096 3659
spec 3644 1842 3660
= 3031 0
+ 54 3037
+ 54 3030
= 3664 0
+ 356 3100
+ 370 3666
+ 51 3667
+ 1175 3668
+ 1174 3667
= 3670 3095
+ 357 3108
+ 195 3672
+ 1181 3673
= 3674 3115
+ 51 3673
+ 1185 3676
= 3677 3119
imp 3675 3678
imp 659 3679
+ 382 3124
+ 371 3681
+ 1191 3682
= 3683 8
+ 51 3682
+ 1195 3685
= 3686 667
imp 3684 3687
imp 659 3688
all 3689
+ 403 3136
+ 358 3691
+ 1202 3692
= 3693 8
+ 51 3692
+ 1206 3695
= 3696 213
imp 3694 3697
imp 672 3698
all 3699
all 3700
spec 1224 3667 1225
spec 3701 1 3702
spec 3690 3095 3703
spec 3680 0 3704
mp 659 3705 701
+ 885 3666
= 3707 3094
+ 897 3672
= 3709 3114
+ 51 3672
+ 1235 3711
= 3712 3175
imp 3710 3713
imp 659 3714
+ 912 3681
= 3716 8
+ 51 3681
+ 1243 3718
= 3719 667
imp 3717 3720
imp 659 3721
all 3722
+ 928 3691
= 3724 8
+ 51 3691
+ 1252 3726
= 3727 213
imp 3725 3728
imp 672 3729
all 3730
all 3731
spec 1601 3666 1602
spec 3732 1 3733
spec 3723 3094 3734
spec 3715 8 3735
mp 659 3736 701
+ 884 3100
= 3738 3093
+ 896 3108
= 3740 3113
+ 55 3108
+ 1012 3742
= 3743 3218
imp 3741 3744
imp 541 3745
+ 911 3124
= 3747 8
+ 55 3124
+ 1020 3749
= 3750 418
imp 3748 3751
imp 541 3752
all 3753
+ 927 3136
= 3755 8
+ 55 3136
+ 1029 3757
= 3758 213
imp 3756 3759
imp 560 3760
all 3761
all 3762
spec 2103 3100 2104
spec 3763 54 3764
spec 3754 3093 3765
spec 3746 20 3766
mp 541 3767 609
+ 883 3099
= 3769 3092
+ 895 3107
= 3771 3112
+ 1057 3259
= 3773 3261
imp 3772 3774
imp 659 3775
+ 910 3123
= 3777 8
+ 1065 3267
= 3779 667
imp 3778 3780
imp 659 3781
all 3782
+ 926 3135
= 3784 8
+ 1074 3275
= 3786 213
imp 3785 3787
imp 672 3788
all 3789
all 3790
spec 1331 3099 1332
spec 3791 1 3792
spec 3783 3092 3793
spec 3776 96 3794
mp 659 3795 701
+ 1100 3298
= 3797 3300
imp 381 3798
imp 541 3799
= 3797 418
imp 1342 3801
imp 541 3802
all 3803
= 3797 213
imp 1342 3805
imp 560 3806
all 3807
all 3808
+ 1100 574
= 3810 213
imp 1116 3811
imp 560 3812
all 3813
all 3814
all 3815
spec 590 54 603
spec 3816 1 3817
spec 3809 54 3818
spec 3804 54 3819
spec 3800 111 3820
mp 541 3821 609
mp 381 3822 490
mp 3770 3796 3823
mp 3739 3768 3824
mp 3708 3737 3825
mp 3671 3706 3826
= 3037 3668
= 3030 0
= 3664 1366
imp 3829 3830
imp 1365 3831
= 3049 0
+ 54 3049
= 3834 11
imp 3833 3835
imp 1370 3836
all 3837
spec 1379 3037 1380
spec 3838 1175 3839
spec 3832 3668 3840
mp 1363 3841 1438
+ 376 3103
+ 375 3102
= 3844 3667
+ 391 3110
= 3846 3673
+ 397 3117
= 3848 3676
imp 3847 3849
imp 659 3850
+ 412 3126
= 3852 8
+ 416 3129
= 3854 667
imp 3853 3855
imp 659 3856
all 3857
+ 434 3138
= 3859 8
+ 438 3141
= 3861 213
imp 3860 3862
imp 672 3863
all 3864
all 3865
+ 424 2320
+ 383 3867
+ 3868 96
= 3869 8
+ 51 3868
+ 3871 455
= 3872 213
imp 3870 3873
imp 672 3874
all 3875
all 3876
all 3877
spec 694 375 695
spec 3878 3102 3879
spec 3866 1 3880
spec 3858 3667 3881
spec 3851 0 3882
mp 659 3883 701
+ 374 3101
= 3885 3666
+ 390 3109
= 3887 3672
+ 497 3173
= 3889 3711
imp 3888 3890
imp 659 3891
+ 411 3125
= 3893 8
+ 506 3181
= 3895 667
imp 3894 3896
imp 659 3897
all 3898
+ 433 3137
= 3900 8
+ 515 3189
= 3902 213
imp 3901 3903
imp 672 3904
all 3905
all 3906
+ 3867 96
= 3908 8
+ 51 3867
+ 3910 455
= 3911 213
imp 3909 3912
imp 672 3913
all 3914
all 3915
all 3916
spec 694 374 695
spec 3917 3101 3918
spec 3907 1 3919
spec 3899 3666 3920
spec 3892 8 3921
mp 659 3922 701
+ 373 3100
= 3924 3100
+ 389 3108
= 3926 3108
+ 545 3216
= 3928 3742
imp 3927 3929
imp 381 3930
+ 410 3124
= 3932 8
+ 554 3224
= 3934 418
imp 3933 3935
imp 381 3936
all 3937
+ 432 3136
= 3939 8
+ 564 3232
= 3941 213
imp 3940 3942
imp 423 3943
all 3944
all 3945
+ 55 2320
+ 3947 455
= 3948 213
imp 2405 3949
imp 423 3950
all 3951
all 3952
all 3953
spec 471 373 484
spec 3954 3100 3955
spec 3946 54 3956
spec 3938 3100 3957
spec 3931 20 3958
mp 381 3959 490
+ 372 3099
= 3961 3099
+ 388 3107
= 3963 3107
+ 616 3259
= 3965 3259
imp 3964 3966
imp 659 3967
+ 409 3123
= 3969 8
+ 624 3267
= 3971 667
imp 3970 3972
imp 659 3973
all 3974
+ 431 3135
= 3976 8
+ 633 3275
= 3978 213
imp 3977 3979
imp 672 3980
all 3981
all 3982
spec 2452 3099 2453
spec 3983 1 3984
spec 3975 3099 3985
spec 3968 96 3986
mp 659 3987 701
+ 661 3298
= 3989 3298
imp 659 3990
imp 541 3991
= 3989 418
imp 2664 3993
imp 541 3994
all 3995
= 3989 213
imp 2664 3997
imp 560 3998
all 3999
all 4000
+ 661 574
= 4002 213
imp 2473 4003
imp 560 4004
all 4005
all 4006
all 4007
spec 590 1 603
spec 4008 1 4009
spec 4001 54 4010
spec 3996 1 4011
spec 3992 111 4012
mp 541 4013 609
mp 659 4014 701
mp 3962 3988 4015
mp 3925 3960 4016
mp 3886 3923 4017
mp 3845 3884 4018
= 96 1787
+ 1787 0
= 3030 4021
imp 1670 4022
imp 4020 4023
= 111 8
= 202 0
= 3049 11
imp 4026 4027
imp 4025 4028
all 4029
= 203 8
+ 203 20
= 4032 11
imp 183 4033
imp 4031 4034
all 4035
all 4036
spec 190 20 232
spec 4037 111 4038
spec 4030 376 4039
spec 4024 3103 4040
mp 709 4041 1836
mp 3331 4042 3423
subst 3829 3843 3668 4019 4043
mp 3828 3842 4044
subst 3665 3669 3096 3827 4045
spec 193 3037 232
subst 3662 3663 3096 4046 4047
mp 3638 3661 4048
mp 1969 4049 2838
subst 3091 3430 3096 3637 4050
subst 3091 3096 3082 3429 4051
mp 3088 3089 4052
intro 4053
mp 3048 3086 4054
+ 202 0
= 4056 111
imp 4057 83
all 4058
imp 4059 83
+ 111 8
= 3057 4061
imp 4062 83
all 4063
imp 4064 83
imp 3021 4065
imp 4060 4066
+ 425 0
= 4068 203
imp 4069 83
all 4070
imp 4071 83
+ 3344 0
+ 203 8
= 4073 4074
imp 4075 83
all 4076
imp 4077 83
imp 92 4078
imp 4072 4079
all 4080
+ 446 0
= 4082 96
imp 4083 83
all 4084
imp 4085 83
+ 446 20
+ 4087 0
= 4088 119
imp 4089 83
all 4090
imp 4091 83
imp 92 4092
imp 4086 4093
all 4094
all 4095
spec 128 111 232
spec 4096 20 4097
spec 4081 130 4098
spec 4067 111 4099
mp 257 4100 232
mp 251 4101 232
mp 3044 4055 4102
mp 3036 3038 4103
intro 4104
mp 261 3029 4105
mp 257 232 4106
mp 258 3017 4107
intro 4108
mp 261 3029 232
mp 257 4109 4110
mp 229 232 4111
intro 4112
+ 279 96
+ 4114 111
s 4115
+ 4116 0
= 4117 4115
imp 4118 83
all 4119
imp 4120 83
+ 16 20
+ 4122 96
spec 143 4123 232
= 294 4115
imp 4125 83
all 4126
imp 4127 83
= 4117 293
imp 4129 83
all 4130
imp 4131 83
+ 303 111
+ 4133 203
s 4134
+ 4135 0
= 4136 311
imp 4137 83
all 4138
imp 4139 83
= 4136 8
imp 4141 83
all 4142
imp 4143 83
imp 320 4144
imp 4140 4145
+ 327 203
+ 4147 202
s 4148
+ 4149 0
= 4150 20
imp 4151 83
all 4152
imp 4153 83
= 4150 8
imp 4155 83
all 4156
imp 4157 83
imp 92 4158
imp 4154 4159
all 4160
s 4123
spec 109 4162 232
spec 4161 345 4163
spec 4146 4123 4164
+ 4162 54
= 4166 345
spec 4130 54 232
+ 4116 54
= 4169 0
+ 2001 1175
+ 2000 1174
= 4172 363
+ 2006 1181
= 4174 394
+ 2009 1185
= 4176 399
imp 4175 4177
imp 381 4178
+ 2015 1191
= 4180 8
+ 2018 1195
= 4182 418
imp 4181 4183
imp 381 4184
all 4185
+ 2025 1202
= 4187 8
+ 2028 1206
= 4189 213
imp 4188 4190
imp 423 4191
all 4192
all 4193
+ 445 943
+ 424 4195
+ 403 4196
+ 4197 96
= 4198 8
+ 55 4197
+ 4200 455
= 4201 213
imp 4199 4202
imp 423 4203
all 4204
all 4205
all 4206
spec 471 2000 484
spec 4207 1174 4208
spec 4194 54 4209
spec 4186 363 4210
spec 4179 0 4211
mp 381 4212 490
+ 1999 885
= 4214 362
+ 2005 897
= 4216 393
+ 2052 1235
= 4218 499
imp 4217 4219
imp 381 4220
+ 2014 912
= 4222 8
+ 2059 1243
= 4224 418
imp 4223 4225
imp 381 4226
all 4227
+ 2024 928
= 4229 8
+ 2067 1252
= 4231 213
imp 4230 4232
imp 423 4233
all 4234
all 4235
+ 4196 96
= 4237 8
+ 55 4196
+ 4239 455
= 4240 213
imp 4238 4241
imp 423 4242
all 4243
all 4244
all 4245
spec 471 1999 484
spec 4246 885 4247
spec 4236 54 4248
spec 4228 362 4249
spec 4221 8 4250
mp 381 4251 490
+ 888 884
= 4253 361
+ 899 896
= 4255 385
+ 2079 1012
= 4257 547
imp 4256 4258
imp 381 4259
+ 914 911
= 4261 8
+ 2084 1020
= 4263 418
imp 4262 4264
imp 381 4265
all 4266
+ 930 927
= 4268 8
+ 2090 1029
= 4270 213
imp 4269 4271
imp 423 4272
all 4273
all 4274
+ 4195 96
= 4276 8
+ 55 4195
+ 4278 455
= 4279 213
imp 4277 4280
imp 423 4281
all 4282
all 4283
all 4284
spec 471 888 484
spec 4285 884 4286
spec 4275 54 4287
spec 4267 361 4288
spec 4260 20 4289
mp 381 4290 490
+ 1058 1057
= 4292 615
imp 1056 4293
imp 381 4294
+ 1066 1065
= 4296 418
imp 1064 4297
imp 381 4298
all 4299
+ 1075 1074
= 4301 213
imp 1073 4302
imp 423 4303
all 4304
all 4305
+ 55 943
+ 4307 455
= 4308 213
imp 1083 4309
imp 423 4310
all 4311
all 4312
all 4313
spec 471 883 484
spec 4314 883 4315
spec 4306 54 4316
spec 4300 360 4317
spec 4295 96 4318
mp 381 4319 490
mp 1054 4320 1139
mp 4254 4291 4321
mp 4215 4252 4322
mp 4173 4213 4323
= 4162 2001
+ 355 2006
= 4116 4326
+ 4326 0
= 4169 4328
imp 1385 4329
imp 4327 4330
= 4135 8
+ 4135 54
= 4333 11
imp 1385 4334
imp 4332 4335
all 4336
= 4149 8
+ 4149 20
= 4339 11
imp 183 4340
imp 4338 4341
all 4342
all 4343
spec 190 4162 232
spec 4344 54 4345
spec 4337 2001 4346
spec 4331 1175 4347
= 4116 0
+ 54 4123
+ 54 4115
= 4351 0
+ 356 1524
+ 355 4353
+ 55 4354
+ 1175 4355
+ 1174 4354
= 4357 2000
+ 357 1531
+ 356 4359
+ 1181 4360
= 4361 2006
+ 55 4360
+ 1185 4363
= 4364 2009
imp 4362 4365
imp 541 4366
+ 382 1541
+ 357 4368
+ 1191 4369
= 4370 8
+ 55 4369
+ 1195 4372
= 4373 418
imp 4371 4374
imp 541 4375
all 4376
+ 403 1552
+ 382 4378
+ 1202 4379
= 4380 8
+ 55 4379
+ 1206 4382
= 4383 213
imp 4381 4384
imp 560 4385
all 4386
all 4387
spec 2041 4354 2042
spec 4388 54 4389
spec 4377 2000 4390
spec 4367 0 4391
mp 541 4392 609
+ 885 4353
= 4394 1999
+ 897 4359
= 4396 2005
+ 55 4359
+ 1235 4398
= 4399 2052
imp 4397 4400
imp 541 4401
+ 912 4368
= 4403 8
+ 55 4368
+ 1243 4405
= 4406 418
imp 4404 4407
imp 541 4408
all 4409
+ 928 4378
= 4411 8
+ 55 4378
+ 1252 4413
= 4414 213
imp 4412 4415
imp 560 4416
all 4417
all 4418
spec 1267 4353 1268
spec 4419 54 4420
spec 4410 1999 4421
spec 4402 8 4422
mp 541 4423 609
+ 55 1531
+ 1012 4425
= 4426 2079
imp 1611 4427
imp 541 4428
+ 55 1541
+ 1020 4430
= 4431 418
imp 1618 4432
imp 541 4433
all 4434
+ 55 1552
+ 1029 4436
= 4437 213
imp 1626 4438
imp 560 4439
all 4440
all 4441
spec 2103 1524 2104
spec 4442 54 4443
spec 4435 888 4444
spec 4429 20 4445
mp 541 4446 609
mp 1609 4447 1662
mp 4395 4424 4448
mp 4358 4393 4449
= 4123 4355
= 4115 0
= 4351 1366
imp 4452 4453
imp 1365 4454
= 4134 0
+ 54 4134
= 4457 11
imp 4456 4458
imp 1370 4459
all 4460
spec 1379 4123 1380
spec 4461 1175 4462
spec 4455 4355 4463
mp 1363 4464 1438
+ 355 374
+ 55 4466
+ 4467 1527
+ 4466 1526
= 4469 4354
+ 356 390
+ 4471 1533
= 4472 4360
+ 55 4471
+ 4474 1536
= 4475 4363
imp 4473 4476
imp 381 4477
+ 357 411
+ 4479 1543
= 4480 8
+ 55 4479
+ 4482 1546
= 4483 418
imp 4481 4484
imp 381 4485
all 4486
+ 382 433
+ 4488 1554
= 4489 8
+ 55 4488
+ 4491 1557
= 4492 213
imp 4490 4493
imp 423 4494
all 4495
all 4496
+ 403 3867
+ 4498 96
= 4499 8
+ 55 4498
+ 4501 455
= 4502 213
imp 4500 4503
imp 423 4504
all 4505
all 4506
all 4507
spec 471 4466 484
spec 4508 1526 4509
spec 4497 54 4510
spec 4487 4354 4511
spec 4478 0 4512
mp 381 4513 490
+ 374 1525
= 4515 4353
+ 390 1532
= 4517 4359
+ 55 390
+ 4519 1573
= 4520 4398
imp 4518 4521
imp 381 4522
+ 411 1542
= 4524 8
+ 55 411
+ 4526 1580
= 4527 418
imp 4525 4528
imp 381 4529
all 4530
+ 433 1553
= 4532 8
+ 55 433
+ 4534 1588
= 4535 213
imp 4533 4536
imp 423 4537
all 4538
all 4539
+ 55 3867
+ 4541 455
= 4542 213
imp 3909 4543
imp 423 4544
all 4545
all 4546
all 4547
spec 471 374 484
spec 4548 1525 4549
spec 4540 54 4550
spec 4531 4353 4551
spec 4523 8 4552
mp 381 4553 490
+ 373 1524
= 4555 1524
+ 389 1531
= 4557 1531
+ 545 1612
= 4559 4425
imp 4558 4560
imp 381 4561
+ 410 1541
= 4563 8
+ 554 1619
= 4565 418
imp 4564 4566
imp 381 4567
all 4568
+ 432 1552
= 4570 8
+ 564 1627
= 4572 213
imp 4571 4573
imp 423 4574
all 4575
all 4576
spec 3954 1524 3955
spec 4577 54 4578
spec 4569 1524 4579
spec 4562 20 4580
mp 381 4581 490
+ 616 1639
= 4583 1639
imp 2635 4584
imp 541 4585
+ 624 1644
= 4587 418
imp 2641 4588
imp 541 4589
all 4590
+ 633 1650
= 4592 213
imp 2648 4593
imp 560 4594
all 4595
all 4596
+ 2445 574
= 4598 213
imp 2444 4599
imp 560 4600
all 4601
all 4602
all 4603
spec 590 372 603
spec 4604 372 4605
spec 4597 54 4606
spec 4591 372 4607
spec 4586 96 4608
mp 541 4609 609
mp 2633 4610 2679
mp 4556 4582 4611
mp 4516 4554 4612
mp 4470 4514 4613
= 4122 4467
+ 355 4471
= 4114 4616
+ 4616 0
= 4115 4618
imp 719 4619
imp 4617 4620
= 4133 8
= 4134 11
imp 1670 4623
imp 4622 4624
all 4625
= 4147 8
+ 4147 20
= 4628 11
imp 183 4629
imp 4627 4630
all 4631
all 4632
spec 190 4122 232
spec 4633 96 4634
spec 4626 4467 4635
spec 4621 1527 4636
= 4114 0
+ 2283 376
+ 1176 375
= 4640 4466
+ 1182 391
= 4642 4471
+ 2292 397
= 4644 4474
imp 4643 4645
imp 381 4646
+ 1192 412
= 4648 8
+ 2301 416
= 4650 418
imp 4649 4651
imp 381 4652
all 4653
+ 1203 434
= 4655 8
+ 2311 438
= 4657 213
imp 4656 4658
imp 423 4659
all 4660
all 4661
spec 2332 375 2333
spec 4662 54 4663
spec 4654 4466 4664
spec 4647 0 4665
mp 381 4666 490
+ 740 374
= 4668 374
+ 746 390
= 4670 390
+ 1236 497
= 4672 4519
imp 4671 4673
imp 381 4674
+ 756 411
= 4676 8
+ 1244 506
= 4678 418
imp 4677 4679
imp 381 4680
all 4681
+ 767 433
= 4683 8
+ 1253 515
= 4685 213
imp 4684 4686
imp 423 4687
all 4688
all 4689
spec 2374 374 2375
spec 4690 54 4691
spec 4682 374 4692
spec 4675 8 4693
mp 381 4694 490
+ 824 545
= 4696 545
imp 2599 4697
imp 541 4698
+ 829 554
= 4700 418
imp 2605 4701
imp 541 4702
all 4703
+ 835 564
= 4705 213
imp 2612 4706
imp 560 4707
all 4708
all 4709
spec 2413 373 2414
spec 4710 54 4711
spec 4704 373 4712
spec 4699 20 4713
mp 541 4714 609
mp 2597 4715 2680
mp 4669 4695 4716
mp 4641 4667 4717
= 4114 2497
imp 713 4719
imp 2495 4720
= 4133 11
imp 719 4722
imp 2501 4723
all 4724
spec 2512 20 2513
spec 4725 2283 4726
spec 4721 376 4727
mp 2493 4728 2699
mp 709 4729 1836
subst 4638 4639 4467 4718 4730
mp 4615 4637 4731
mp 1666 4732 1743
subst 4452 4468 4355 4614 4733
mp 4451 4465 4734
subst 4352 4356 2001 4450 4735
spec 193 4123 232
subst 4349 4350 2001 4736 4737
mp 4325 4348 4738
mp 1363 4739 1438
subst 4170 4171 364 4324 4740
subst 4170 364 345 1841 4741
mp 4167 4168 4742
intro 4743
mp 4132 4165 4744
= 2845 4114
imp 4746 83
all 4747
imp 4748 83
= 2850 4133
imp 4750 83
all 4751
imp 4752 83
+ 4133 8
= 316 4754
imp 4755 83
all 4756
imp 4757 83
imp 270 4758
imp 4753 4759
= 2862 4147
imp 4761 83
all 4762
imp 4763 83
+ 4147 8
= 2867 4765
imp 4766 83
all 4767
imp 4768 83
imp 92 4769
imp 4764 4770
all 4771
spec 2893 4122 2894
spec 4772 20 4773
spec 4760 96 4774
= 11 96
imp 4776 83
all 4777
imp 4778 83
spec 2918 20 2950
mp 2906 4780 3005
spec 93 20 3007
mp 252 4782 232
mp 4779 4781 4783
mp 4749 4775 4784
mp 265 4785 232
mp 4128 4745 4786
mp 4121 4124 4787
intro 4788
mp 266 278 4789
intro 4790
imp 257 83
= 4056 8
imp 4793 83
all 4794
imp 4795 83
imp 4796 83
= 10 202
imp 4798 83
all 4799
imp 4800 83
imp 4797 4801
spec 176 111 232
spec 4802 20 4803
+ 203 96
s 4805
+ 4806 0
= 4807 4805
imp 4808 83
all 4809
imp 4810 83
spec 143 117 232
+ 244 203
+ 4813 0
= 4814 4805
imp 4815 83
all 4816
imp 4817 83
= 4807 4813
imp 4819 83
all 4820
imp 4821 83
+ 202 111
s 4823
+ 4824 0
+ 224 202
= 4825 4826
imp 4827 83
all 4828
imp 4829 83
+ 4826 0
= 4831 8
imp 4832 83
all 4833
imp 4834 83
= 4825 8
imp 4836 83
all 4837
imp 4838 83
imp 4835 4839
imp 4830 4840
+ 425 203
s 4842
+ 4843 0
= 4844 20
imp 4845 83
all 4846
imp 4847 83
= 4844 8
imp 4849 83
all 4850
imp 4851 83
imp 92 4852
imp 4848 4853
all 4854
+ 130 111
s 117
spec 109 4857 232
spec 4855 4856 4858
spec 4841 117 4859
+ 4857 1
= 4861 4856
spec 4820 1 232
+ 4806 1
= 4864 0
= 0 4813
= 4813 0
+ 2285 3103
+ 2284 3102
= 4869 3095
+ 2289 3110
= 4871 3115
+ 2293 3117
= 4873 3119
imp 4872 4874
imp 659 4875
+ 2298 3126
= 4877 8
+ 2302 3129
= 4879 667
imp 4878 4880
imp 659 4881
all 4882
+ 2308 3138
= 4884 8
+ 2312 3141
= 4886 213
imp 4885 4887
imp 672 4888
all 4889
all 4890
+ 383 2164
+ 4892 96
= 4893 8
+ 51 4892
+ 4895 455
= 4896 213
imp 4894 4897
imp 672 4898
all 4899
all 4900
all 4901
spec 694 2284 695
spec 4902 3102 4903
spec 4891 1 4904
spec 4883 3095 4905
spec 4876 0 4906
mp 659 4907 701
+ 2128 3101
= 4909 3094
+ 2134 3109
= 4911 3114
+ 2343 3173
= 4913 3175
imp 4912 4914
imp 659 4915
+ 2143 3125
= 4917 8
+ 2350 3181
= 4919 667
imp 4918 4920
imp 659 4921
all 4922
+ 2153 3137
= 4924 8
+ 2358 3189
= 4926 213
imp 4925 4927
imp 672 4928
all 4929
all 4930
+ 51 2164
+ 4932 455
= 4933 213
imp 2209 4934
imp 672 4935
all 4936
all 4937
all 4938
spec 694 2128 695
spec 4939 3101 4940
spec 4931 1 4941
spec 4923 3094 4942
spec 4916 8 4943
mp 659 4944 701
+ 2224 3216
= 4946 3218
imp 3741 4947
imp 381 4948
+ 2229 3224
= 4950 418
imp 3748 4951
imp 381 4952
all 4953
+ 2235 3232
= 4955 213
imp 3756 4956
imp 423 4957
all 4958
all 4959
spec 2249 3100 2250
spec 4960 54 4961
spec 4954 3093 4962
spec 4949 20 4963
mp 381 4964 490
mp 3739 4965 3824
mp 4910 4945 4966
mp 4870 4908 4967
+ 370 2289
= 244 4969
+ 4969 0
= 4813 4971
imp 1670 4972
imp 4970 4973
= 4826 11
imp 4026 4975
imp 1159 4976
all 4977
= 308 8
= 2983 11
imp 183 4980
imp 4979 4981
all 4982
all 4983
spec 190 130 232
spec 4984 111 4985
spec 4978 2285 4986
spec 4974 3103 4987
mp 2492 4988 2796
mp 3331 4989 3423
subst 4867 4868 3096 4968 4990
refl 4856
law 4992
subst 4866 4856 3096 4991 4993
= 4857 3096
= 4806 3639
= 4864 3641
imp 1973 4997
imp 4996 4998
= 4824 8
+ 4824 1
= 5001 11
imp 1973 5002
imp 5000 5003
all 5004
= 4843 8
+ 4843 20
= 5007 11
imp 183 5008
imp 5006 5009
all 5010
all 5011
spec 190 4857 232
spec 5012 1 5013
spec 5005 3096 5014
spec 4999 1842 5015
= 4806 0
+ 54 117
+ 54 4805
= 5019 0
= 117 3668
= 4805 0
= 5019 1366
imp 5022 5023
imp 1365 5024
= 4823 0
+ 54 4823
= 5027 11
imp 5026 5028
imp 1370 5029
all 5030
spec 1379 117 1380
spec 5031 1175 5032
spec 5025 3668 5033
mp 1363 5034 1438
+ 3103 376
+ 3102 375
= 5037 3667
+ 3110 391
= 5039 3673
+ 3117 397
= 5041 3676
imp 5040 5042
imp 659 5043
+ 3126 412
= 5045 8
+ 3129 416
= 5047 667
imp 5046 5048
imp 659 5049
all 5050
+ 3138 434
= 5052 8
+ 3141 438
= 5054 213
imp 5053 5055
imp 672 5056
all 5057
all 5058
spec 3162 375 3163
spec 5059 1 5060
spec 5051 3667 5061
spec 5044 0 5062
mp 659 5063 701
+ 3101 374
= 5065 3666
+ 3109 390
= 5067 3672
+ 3173 497
= 5069 3711
imp 5068 5070
imp 659 5071
+ 3125 411
= 5073 8
+ 3181 506
= 5075 667
imp 5074 5076
imp 659 5077
all 5078
+ 3137 433
= 5080 8
+ 3189 515
= 5082 213
imp 5081 5083
imp 672 5084
all 5085
all 5086
spec 3205 374 3206
spec 5087 1 5088
spec 5079 3666 5089
spec 5072 8 5090
mp 659 5091 701
+ 3100 373
= 5093 3100
+ 3108 389
= 5095 3108
+ 3216 545
= 5097 3742
imp 5096 5098
imp 541 5099
+ 3124 410
= 5101 8
+ 3224 554
= 5103 418
imp 5102 5104
imp 541 5105
all 5106
+ 3136 432
= 5108 8
+ 3232 564
= 5110 213
imp 5109 5111
imp 560 5112
all 5113
all 5114
spec 3248 373 3249
spec 5115 54 5116
spec 5107 3100 5117
spec 5100 20 5118
mp 541 5119 609
+ 3099 372
= 5121 3099
+ 3107 388
= 5123 3107
+ 3259 616
= 5125 3259
imp 5124 5126
imp 659 5127
+ 3123 409
= 5129 8
+ 3267 624
= 5131 667
imp 5130 5132
imp 659 5133
all 5134
+ 3135 431
= 5136 8
+ 3275 633
= 5138 213
imp 5137 5139
imp 672 5140
all 5141
all 5142
spec 3291 372 3292
spec 5143 1 5144
spec 5135 3099 5145
spec 5128 96 5146
mp 659 5147 701
+ 3298 661
= 5149 3298
imp 659 5150
imp 381 5151
= 5149 418
imp 2664 5153
imp 381 5154
all 5155
= 5149 213
imp 2664 5157
imp 423 5158
all 5159
all 5160
spec 3319 1 3320
spec 5161 54 5162
spec 5156 1 5163
spec 5152 111 5164
mp 381 5165 490
mp 659 5166 701
mp 5122 5148 5167
mp 5094 5120 5168
mp 5066 5092 5169
mp 5038 5064 5170
= 4805 3334
imp 713 5172
imp 3333 5173
= 4823 11
imp 719 5175
imp 3338 5176
all 5177
spec 3349 20 3350
spec 5178 3103 5179
spec 5174 376 5180
mp 3331 5181 3423
mp 709 5182 1836
subst 5022 5036 3668 5171 5183
mp 5021 5035 5184
subst 5020 3669 3096 3827 5185
spec 193 117 232
subst 5017 5018 3096 5186 5187
mp 4995 5016 5188
mp 1969 5189 2838
subst 4865 3430 3096 3637 5190
subst 4865 3096 4856 4994 5191
mp 4862 4863 5192
intro 5193
mp 4822 4860 5194
= 225 202
imp 5196 83
all 5197
imp 5198 83
+ 202 8
= 4831 5200
imp 5201 83
all 5202
imp 5203 83
imp 4796 5204
imp 5199 5205
= 2960 425
imp 5207 83
all 5208
imp 5209 83
+ 425 8
= 2984 5211
imp 5212 83
all 5213
imp 5214 83
imp 92 5215
imp 5210 5216
all 5217
+ 724 0
= 5219 96
imp 5220 83
all 5221
imp 5222 83
+ 724 20
+ 5224 0
= 5225 119
imp 5226 83
all 5227
imp 5228 83
imp 92 5229
imp 5223 5230
all 5231
all 5232
spec 128 130 232
spec 5233 111 5234
spec 5218 111 5235
spec 5206 20 5236
mp 251 5237 232
mp 257 5238 232
mp 4818 5195 5239
mp 4811 4812 5240
intro 5241
mp 4792 4804 5242
mp 251 232 5243
mp 252 4791 5244
mp 229 232 5245
intro 5246
mp 261 4113 5247
intro 5248
dne 5249
intro 5250
imp 2964 83
= 11 203
imp 5253 83
all 5254
imp 5255 83
imp 5252 5256
spec 180 96 232
spec 5257 111 5258
+ 111 203
s 5260
+ 5261 0
= 5262 5260
imp 5263 83
all 5264
imp 5265 83
spec 143 327 232
+ 203 224
+ 5268 0
= 5269 5260
imp 5270 83
all 5271
imp 5272 83
= 5262 5268
imp 5274 83
all 5275
imp 5276 83
+ 203 202
s 5278
+ 5279 0
+ 202 308
= 5280 5281
imp 5282 83
all 5283
imp 5284 83
+ 5281 0
= 5286 8
imp 5287 83
all 5288
imp 5289 83
= 5280 8
imp 5291 83
all 5292
imp 5293 83
imp 5290 5294
imp 5285 5295
+ 202 425
s 5297
+ 5298 0
= 5299 20
imp 5300 83
all 5301
imp 5302 83
= 5299 8
imp 5304 83
all 5305
imp 5306 83
imp 92 5307
imp 5303 5308
all 5309
+ 111 244
s 327
spec 109 5312 232
spec 5310 5311 5313
spec 5296 327 5314
+ 5312 1
= 5316 5311
spec 5275 1 232
+ 5261 1
= 5319 0
+ 357 3092
+ 195 5321
+ 370 5322
+ 51 5323
= 0 5268
= 5268 0
+ 3103 891
+ 3102 890
= 5328 5323
+ 3110 901
+ 382 3112
+ 371 5331
+ 195 5332
= 5330 5333
+ 3117 905
+ 51 5333
= 5335 5336
imp 5334 5337
imp 659 5338
+ 3126 916
= 5340 8
+ 3129 920
= 5342 667
imp 5341 5343
imp 659 5344
all 5345
+ 3138 932
= 5347 8
+ 3141 936
= 5349 213
imp 5348 5350
imp 672 5351
all 5352
all 5353
spec 3162 890 3163
spec 5354 1 5355
spec 5346 5323 5356
spec 5339 0 5357
mp 659 5358 701
+ 3101 889
= 5360 5322
+ 3109 900
= 5362 5332
+ 3173 968
+ 51 5332
= 5364 5365
imp 5363 5366
imp 659 5367
+ 3125 915
= 5369 8
+ 3181 976
= 5371 667
imp 5370 5372
imp 659 5373
all 5374
+ 3137 931
= 5376 8
+ 3189 985
= 5378 213
imp 5377 5379
imp 672 5380
all 5381
all 5382
spec 3205 889 3206
spec 5383 1 5384
spec 5375 5322 5385
spec 5368 8 5386
mp 659 5387 701
+ 3100 888
= 5389 5321
+ 3108 899
= 5391 5331
+ 3216 1013
+ 51 5331
= 5393 5394
imp 5392 5395
imp 659 5396
+ 3124 914
= 5398 8
+ 3224 1021
= 5400 667
imp 5399 5401
imp 659 5402
all 5403
+ 3136 930
= 5405 8
+ 3232 1030
= 5407 213
imp 5406 5408
imp 672 5409
all 5410
all 5411
+ 3241 455
= 5413 213
imp 3240 5414
imp 672 5415
all 5416
all 5417
all 5418
spec 694 3100 695
spec 5419 888 5420
spec 5412 1 5421
spec 5404 5321 5422
spec 5397 20 5423
mp 659 5424 701
+ 3259 1058
+ 55 3112
= 5426 5427
imp 3258 5428
imp 541 5429
+ 3267 1066
= 5431 418
imp 3266 5432
imp 541 5433
all 5434
+ 3275 1075
= 5436 213
imp 3274 5437
imp 560 5438
all 5439
all 5440
+ 3284 574
= 5442 213
imp 3283 5443
imp 560 5444
all 5445
all 5446
all 5447
spec 590 3099 603
spec 5448 883 5449
spec 5441 54 5450
spec 5435 3092 5451
spec 5430 96 5452
mp 541 5453 609
mp 3256 5454 3326
mp 5390 5425 5455
mp 5361 5388 5456
mp 5329 5359 5457
= 5268 3334
imp 1148 5459
imp 3333 5460
= 5281 11
imp 1154 5462
imp 3338 5463
all 5464
spec 3349 244 3350
spec 5465 3103 5466
spec 5461 891 5467
mp 3331 5468 3423
mp 1144 5469 1747
subst 5326 5327 5324 5458 5470
refl 5311
law 5472
subst 5325 5311 5324 5471 5473
+ 5324 1842
+ 5323 741
= 5476 5323
+ 5333 747
= 5478 5333
+ 5336 1848
= 5480 5336
imp 5479 5481
imp 659 5482
+ 403 3439
+ 358 5484
+ 371 5485
+ 5486 757
= 5487 8
+ 51 5486
+ 5489 1858
= 5490 667
imp 5488 5491
imp 659 5492
all 5493
+ 424 3451
+ 383 5495
+ 358 5496
+ 5497 768
= 5498 8
+ 51 5497
+ 5500 1869
= 5501 213
imp 5499 5502
imp 672 5503
all 5504
all 5505
+ 445 3464
+ 404 5507
+ 383 5508
+ 5509 96
= 5510 8
+ 51 5509
+ 5512 455
= 5513 213
imp 5511 5514
imp 672 5515
all 5516
all 5517
all 5518
spec 694 5323 695
spec 5519 741 5520
spec 5506 1 5521
spec 5494 5323 5522
spec 5483 0 5523
mp 659 5524 701
+ 5322 740
= 5526 5322
+ 5332 746
= 5528 5332
+ 5365 797
= 5530 5365
imp 5529 5531
imp 659 5532
+ 5485 756
= 5534 8
+ 51 5485
+ 5536 804
= 5537 667
imp 5535 5538
imp 659 5539
all 5540
+ 5496 767
= 5542 8
+ 51 5496
+ 5544 812
= 5545 213
imp 5543 5546
imp 672 5547
all 5548
all 5549
+ 5508 96
= 5551 8
+ 51 5508
+ 5553 455
= 5554 213
imp 5552 5555
imp 672 5556
all 5557
all 5558
all 5559
spec 694 5322 695
spec 5560 740 5561
spec 5550 1 5562
spec 5541 5322 5563
spec 5533 8 5564
mp 659 5565 701
+ 5321 373
= 5567 5321
+ 5331 389
= 5569 5331
+ 5394 824
= 5571 5394
imp 5570 5572
imp 659 5573
+ 5484 410
= 5575 8
+ 51 5484
+ 5577 829
= 5578 667
imp 5576 5579
imp 659 5580
all 5581
+ 5495 432
= 5583 8
+ 51 5495
+ 5585 835
= 5586 213
imp 5584 5587
imp 672 5588
all 5589
all 5590
+ 5507 96
= 5592 8
+ 51 5507
+ 5594 455
= 5595 213
imp 5593 5596
imp 672 5597
all 5598
all 5599
all 5600
spec 694 5321 695
spec 5601 373 5602
spec 5591 1 5603
spec 5582 5321 5604
spec 5574 20 5605
mp 659 5606 701
+ 5427 616
= 5608 5427
imp 3569 5609
imp 381 5610
+ 55 3439
+ 5612 624
= 5613 418
imp 3575 5614
imp 381 5615
all 5616
+ 55 3451
+ 5618 633
= 5619 213
imp 3583 5620
imp 423 5621
all 5622
all 5623
+ 55 3464
+ 5625 455
= 5626 213
imp 3592 5627
imp 423 5628
all 5629
all 5630
all 5631
spec 471 3092 484
spec 5632 372 5633
spec 5624 54 5634
spec 5617 3092 5635
spec 5611 96 5636
mp 381 5637 490
mp 3567 5638 3633
mp 5568 5607 5639
mp 5527 5566 5640
mp 5477 5525 5641
= 5312 5324
+ 370 5333
= 5261 5644
+ 5644 0
= 5319 5646
imp 1973 5647
imp 5645 5648
= 5279 8
+ 5279 1
= 5651 11
imp 1973 5652
imp 5650 5653
all 5654
= 5298 8
+ 5298 20
= 5657 11
imp 183 5658
imp 5656 5659
all 5660
all 5661
spec 190 5312 232
spec 5662 1 5663
spec 5655 5324 5664
spec 5649 1842 5665
= 5261 0
+ 54 327
+ 54 5260
= 5669 0
+ 357 3099
+ 195 5671
+ 370 5672
+ 51 5673
+ 1175 5674
+ 1174 5673
= 5676 5323
+ 382 3107
+ 371 5678
+ 195 5679
+ 1181 5680
= 5681 5333
+ 51 5680
+ 1185 5683
= 5684 5336
imp 5682 5685
imp 659 5686
+ 403 3123
+ 358 5688
+ 371 5689
+ 1191 5690
= 5691 8
+ 51 5690
+ 1195 5693
= 5694 667
imp 5692 5695
imp 659 5696
all 5697
+ 424 3135
+ 383 5699
+ 358 5700
+ 1202 5701
= 5702 8
+ 51 5701
+ 1206 5704
= 5705 213
imp 5703 5706
imp 672 5707
all 5708
all 5709
spec 1224 5673 1225
spec 5710 1 5711
spec 5698 5323 5712
spec 5687 0 5713
mp 659 5714 701
+ 885 5672
= 5716 5322
+ 897 5679
= 5718 5332
+ 51 5679
+ 1235 5720
= 5721 5365
imp 5719 5722
imp 659 5723
+ 912 5689
= 5725 8
+ 51 5689
+ 1243 5727
= 5728 667
imp 5726 5729
imp 659 5730
all 5731
+ 928 5700
= 5733 8
+ 51 5700
+ 1252 5735
= 5736 213
imp 5734 5737
imp 672 5738
all 5739
all 5740
spec 1601 5672 1602
spec 5741 1 5742
spec 5732 5322 5743
spec 5724 8 5744
mp 659 5745 701
+ 884 5671
= 5747 5321
+ 896 5678
= 5749 5331
+ 51 5678
+ 1012 5751
= 5752 5394
imp 5750 5753
imp 659 5754
+ 911 5688
= 5756 8
+ 51 5688
+ 1020 5758
= 5759 667
imp 5757 5760
imp 659 5761
all 5762
+ 927 5699
= 5764 8
+ 51 5699
+ 1029 5766
= 5767 213
imp 5765 5768
imp 672 5769
all 5770
all 5771
spec 1046 5671 1047
spec 5772 1 5773
spec 5763 5321 5774
spec 5755 20 5775
mp 659 5776 701
+ 55 3107
+ 1057 5778
= 5779 5427
imp 3772 5780
imp 541 5781
+ 55 3123
+ 1065 5783
= 5784 418
imp 3778 5785
imp 541 5786
all 5787
+ 55 3135
+ 1074 5789
= 5790 213
imp 3785 5791
imp 560 5792
all 5793
all 5794
spec 1091 3099 1092
spec 5795 54 5796
spec 5788 3092 5797
spec 5782 96 5798
mp 541 5799 609
mp 3770 5800 3823
mp 5748 5777 5801
mp 5717 5746 5802
mp 5677 5715 5803
= 327 5674
= 5260 0
= 5669 1366
imp 5806 5807
imp 1365 5808
= 5278 0
+ 54 5278
= 5811 11
imp 5810 5812
imp 1370 5813
all 5814
spec 1379 327 1380
spec 5815 1175 5816
spec 5809 5674 5817
mp 1363 5818 1438
+ 1527 3103
+ 1526 3102
= 5821 5673
+ 1533 3110
= 5823 5680
+ 1536 3117
= 5825 5683
imp 5824 5826
imp 659 5827
+ 1543 3126
= 5829 8
+ 1546 3129
= 5831 667
imp 5830 5832
imp 659 5833
all 5834
+ 1554 3138
= 5836 8
+ 1557 3141
= 5838 213
imp 5837 5839
imp 672 5840
all 5841
all 5842
+ 445 2319
+ 404 5844
+ 383 5845
+ 5846 96
= 5847 8
+ 51 5846
+ 5849 455
= 5850 213
imp 5848 5851
imp 672 5852
all 5853
all 5854
all 5855
spec 694 1526 695
spec 5856 3102 5857
spec 5843 1 5858
spec 5835 5673 5859
spec 5828 0 5860
mp 659 5861 701
+ 1525 3101
= 5863 5672
+ 1532 3109
= 5865 5679
+ 1573 3173
= 5867 5720
imp 5866 5868
imp 659 5869
+ 1542 3125
= 5871 8
+ 1580 3181
= 5873 667
imp 5872 5874
imp 659 5875
all 5876
+ 1553 3137
= 5878 8
+ 1588 3189
= 5880 213
imp 5879 5881
imp 672 5882
all 5883
all 5884
+ 5845 96
= 5886 8
+ 51 5845
+ 5888 455
= 5889 213
imp 5887 5890
imp 672 5891
all 5892
all 5893
all 5894
spec 694 1525 695
spec 5895 3101 5896
spec 5885 1 5897
spec 5877 5672 5898
spec 5870 8 5899
mp 659 5900 701
+ 1524 3100
= 5902 5671
+ 1531 3108
= 5904 5678
+ 1612 3216
= 5906 5751
imp 5905 5907
imp 659 5908
+ 1541 3124
= 5910 8
+ 1619 3224
= 5912 667
imp 5911 5913
imp 659 5914
all 5915
+ 1552 3136
= 5917 8
+ 1627 3232
= 5919 213
imp 5918 5920
imp 672 5921
all 5922
all 5923
+ 5844 96
= 5925 8
+ 51 5844
+ 5927 455
= 5928 213
imp 5926 5929
imp 672 5930
all 5931
all 5932
all 5933
spec 694 1524 695
spec 5934 3100 5935
spec 5924 1 5936
spec 5916 5671 5937
spec 5909 20 5938
mp 659 5939 701
+ 1639 3259
= 5941 5778
imp 3964 5942
imp 381 5943
+ 1644 3267
= 5945 418
imp 3970 5946
imp 381 5947
all 5948
+ 1650 3275
= 5950 213
imp 3977 5951
imp 423 5952
all 5953
all 5954
+ 55 2319
+ 5956 455
= 5957 213
imp 2444 5958
imp 423 5959
all 5960
all 5961
all 5962
spec 471 372 484
spec 5963 3099 5964
spec 5955 54 5965
spec 5949 3099 5966
spec 5944 96 5967
mp 381 5968 490
mp 3962 5969 4015
mp 5903 5940 5970
mp 5864 5901 5971
mp 5822 5862 5972
= 111 1679
+ 1679 0
= 5260 5975
imp 1670 5976
imp 5974 5977
= 5278 11
imp 4026 5979
imp 4031 5980
all 5981
+ 202 20
= 5983 11
imp 183 5984
imp 3338 5985
all 5986
all 5987
spec 190 96 232
spec 5988 111 5989
spec 5982 1527 5990
spec 5978 3103 5991
mp 1666 5992 1743
mp 3331 5993 3423
subst 5806 5820 5674 5973 5994
mp 5805 5819 5995
subst 5670 5675 5324 5804 5996
spec 193 327 232
subst 5667 5668 5324 5997 5998
mp 5643 5666 5999
mp 1969 6000 2838
subst 5320 5475 5324 5642 6001
subst 5320 5324 5311 5474 6002
mp 5317 5318 6003
intro 6004
mp 5277 5315 6005
= 4056 203
imp 6007 83
all 6008
imp 6009 83
= 5286 4074
imp 6011 83
all 6012
imp 6013 83
imp 2964 6014
imp 6010 6015
= 4068 202
imp 6017 83
all 6018
imp 6019 83
= 4073 5200
imp 6021 83
all 6022
imp 6023 83
imp 92 6024
imp 6020 6025
all 6026
spec 4096 96 4097
spec 6027 244 6028
spec 6016 111 6029
mp 243 6030 232
mp 236 6031 232
mp 5273 6006 6032
mp 5266 5267 6033
intro 6034
mp 260 5259 6035
mp 243 232 6036
mp 245 5251 6037
intro 6038
mp 260 5259 232
mp 243 6039 6040
mp 229 232 6041
intro 6042
+ 4805 111
s 6044
+ 6045 0
= 6046 6044
imp 6047 83
all 6048
imp 6049 83
+ 117 96
spec 143 6051 232
+ 224 203
+ 6053 96
+ 6054 0
= 6055 6044
imp 6056 83
all 6057
imp 6058 83
= 6046 6054
imp 6060 83
all 6061
imp 6062 83
+ 4823 203
s 6064
+ 6065 0
+ 308 202
+ 6067 111
= 6066 6068
imp 6069 83
all 6070
imp 6071 83
+ 6068 0
= 6073 8
imp 6074 83
all 6075
imp 6076 83
= 6066 8
imp 6078 83
all 6079
imp 6080 83
imp 6077 6081
imp 6072 6082
+ 4842 202
s 6084
+ 6085 0
= 6086 20
imp 6087 83
all 6088
imp 6089 83
= 6086 8
imp 6091 83
all 6092
imp 6093 83
imp 92 6094
imp 6090 6095
all 6096
+ 244 111
+ 6098 20
s 6051
spec 109 6100 232
spec 6097 6099 6101
spec 6083 6051 6102
+ 6100 1
= 6104 6099
spec 6061 1 232
+ 6045 1
= 6107 0
+ 356 5321
+ 370 6109
+ 51 6110
= 0 6054
= 6054 0
+ 5324 376
+ 5323 375
= 6115 6110
+ 5333 391
+ 357 5331
+ 195 6118
= 6117 6119
+ 5336 397
+ 51 6119
= 6121 6122
imp 6120 6123
imp 659 6124
+ 5486 412
= 6126 8
+ 5489 416
= 6128 667
imp 6127 6129
imp 659 6130
all 6131
+ 5497 434
= 6133 8
+ 5500 438
= 6135 213
imp 6134 6136
imp 672 6137
all 6138
all 6139
spec 5519 375 5520
spec 6140 1 6141
spec 6132 6110 6142
spec 6125 0 6143
mp 659 6144 701
+ 5322 374
= 6146 6109
+ 5332 390
= 6148 6118
+ 5365 497
+ 51 6118
= 6150 6151
imp 6149 6152
imp 659 6153
+ 5485 411
= 6155 8
+ 5536 506
= 6157 667
imp 6156 6158
imp 659 6159
all 6160
+ 5496 433
= 6162 8
+ 5544 515
= 6164 213
imp 6163 6165
imp 672 6166
all 6167
all 6168
spec 5560 374 5561
spec 6169 1 6170
spec 6161 6109 6171
spec 6154 8 6172
mp 659 6173 701
+ 5394 545
+ 55 5331
= 6175 6176
imp 5570 6177
imp 541 6178
+ 5577 554
= 6180 418
imp 5576 6181
imp 541 6182
all 6183
+ 5585 564
= 6185 213
imp 5584 6186
imp 560 6187
all 6188
all 6189
+ 5594 574
= 6191 213
imp 5593 6192
imp 560 6193
all 6194
all 6195
all 6196
spec 590 5321 603
spec 6197 373 6198
spec 6190 54 6199
spec 6184 5321 6200
spec 6179 20 6201
mp 541 6202 609
mp 5568 6203 5639
mp 6147 6174 6204
mp 6116 6145 6205
= 6098 5324
= 6053 5644
= 6054 5646
imp 713 6209
imp 6208 6210
= 6067 8
= 6068 11
imp 719 6213
imp 6212 6214
all 6215
+ 724 425
= 6217 8
+ 6217 20
= 6219 11
imp 183 6220
imp 6218 6221
all 6222
all 6223
spec 190 6098 232
spec 6224 20 6225
spec 6216 5324 6226
spec 6211 376 6227
= 6053 0
+ 891 3103
+ 890 3102
= 6231 5323
+ 901 3110
= 6233 5333
+ 905 3117
= 6235 5336
imp 6234 6236
imp 659 6237
+ 916 3126
= 6239 8
+ 920 3129
= 6241 667
imp 6240 6242
imp 659 6243
all 6244
+ 932 3138
= 6246 8
+ 936 3141
= 6248 213
imp 6247 6249
imp 672 6250
all 6251
all 6252
+ 404 4195
+ 383 6254
+ 6255 96
= 6256 8
+ 51 6255
+ 6258 455
= 6259 213
imp 6257 6260
imp 672 6261
all 6262
all 6263
all 6264
spec 694 890 695
spec 6265 3102 6266
spec 6253 1 6267
spec 6245 5323 6268
spec 6238 0 6269
mp 659 6270 701
+ 889 3101
= 6272 5322
+ 900 3109
= 6274 5332
+ 968 3173
= 6276 5365
imp 6275 6277
imp 659 6278
+ 915 3125
= 6280 8
+ 976 3181
= 6282 667
imp 6281 6283
imp 659 6284
all 6285
+ 931 3137
= 6287 8
+ 985 3189
= 6289 213
imp 6288 6290
imp 672 6291
all 6292
all 6293
+ 6254 96
= 6295 8
+ 51 6254
+ 6297 455
= 6298 213
imp 6296 6299
imp 672 6300
all 6301
all 6302
all 6303
spec 694 889 695
spec 6304 3101 6305
spec 6294 1 6306
spec 6286 5322 6307
spec 6279 8 6308
mp 659 6309 701
+ 888 3100
= 6311 5321
+ 899 3108
= 6313 5331
+ 1013 3216
= 6315 5394
imp 6314 6316
imp 659 6317
+ 914 3124
= 6319 8
+ 1021 3224
= 6321 667
imp 6320 6322
imp 659 6323
all 6324
+ 930 3136
= 6326 8
+ 1030 3232
= 6328 213
imp 6327 6329
imp 672 6330
all 6331
all 6332
+ 51 4195
+ 6334 455
= 6335 213
imp 4277 6336
imp 672 6337
all 6338
all 6339
all 6340
spec 694 888 695
spec 6341 3100 6342
spec 6333 1 6343
spec 6325 5321 6344
spec 6318 20 6345
mp 659 6346 701
+ 1058 3259
= 6348 5427
imp 3772 6349
imp 381 6350
+ 1066 3267
= 6352 418
imp 3778 6353
imp 381 6354
all 6355
+ 1075 3275
= 6357 213
imp 3785 6358
imp 423 6359
all 6360
all 6361
spec 4314 3099 4315
spec 6362 54 6363
spec 6356 3092 6364
spec 6351 96 6365
mp 381 6366 490
mp 3770 6367 3823
mp 6312 6347 6368
mp 6273 6310 6369
mp 6232 6271 6370
+ 370 901
= 224 6372
+ 6372 0
= 6053 6374
imp 1670 6375
imp 6373 6376
= 6067 11
imp 4026 6378
imp 4979 6379
all 6380
= 724 8
= 5224 11
imp 183 6383
imp 6382 6384
all 6385
all 6386
spec 190 244 232
spec 6387 111 6388
spec 6381 891 6389
spec 6377 3103 6390
mp 1144 6391 1747
mp 3331 6392 3423
subst 6229 6230 5324 6371 6393
mp 6207 6228 6394
mp 709 6395 1836
subst 6113 6114 6111 6206 6396
refl 6099
law 6398
subst 6112 6099 6111 6397 6399
+ 6111 1842
+ 6110 741
= 6402 6110
+ 6119 747
= 6404 6119
+ 6122 1848
= 6406 6122
imp 6405 6407
imp 659 6408
+ 382 5484
+ 371 6410
+ 6411 757
= 6412 8
+ 51 6411
+ 6414 1858
= 6415 667
imp 6413 6416
imp 659 6417
all 6418
+ 403 5495
+ 358 6420
+ 6421 768
= 6422 8
+ 51 6421
+ 6424 1869
= 6425 213
imp 6423 6426
imp 672 6427
all 6428
all 6429
+ 424 5507
+ 383 6431
+ 6432 96
= 6433 8
+ 51 6432
+ 6435 455
= 6436 213
imp 6434 6437
imp 672 6438
all 6439
all 6440
all 6441
spec 694 6110 695
spec 6442 741 6443
spec 6430 1 6444
spec 6419 6110 6445
spec 6409 0 6446
mp 659 6447 701
+ 6109 740
= 6449 6109
+ 6118 746
= 6451 6118
+ 6151 797
= 6453 6151
imp 6452 6454
imp 659 6455
+ 6410 756
= 6457 8
+ 51 6410
+ 6459 804
= 6460 667
imp 6458 6461
imp 659 6462
all 6463
+ 6420 767
= 6465 8
+ 51 6420
+ 6467 812
= 6468 213
imp 6466 6469
imp 672 6470
all 6471
all 6472
+ 6431 96
= 6474 8
+ 51 6431
+ 6476 455
= 6477 213
imp 6475 6478
imp 672 6479
all 6480
all 6481
all 6482
spec 694 6109 695
spec 6483 740 6484
spec 6473 1 6485
spec 6464 6109 6486
spec 6456 8 6487
mp 659 6488 701
+ 6176 824
= 6490 6176
imp 5570 6491
imp 381 6492
+ 55 5484
+ 6494 829
= 6495 418
imp 5576 6496
imp 381 6497
all 6498
+ 55 5495
+ 6500 835
= 6501 213
imp 5584 6502
imp 423 6503
all 6504
all 6505
+ 55 5507
+ 6507 455
= 6508 213
imp 5593 6509
imp 423 6510
all 6511
all 6512
all 6513
spec 471 5321 484
spec 6514 373 6515
spec 6506 54 6516
spec 6499 5321 6517
spec 6493 20 6518
mp 381 6519 490
mp 5568 6520 5639
mp 6450 6489 6521
mp 6403 6448 6522
= 6100 6111
+ 370 6119
= 6045 6525
+ 6525 0
= 6107 6527
imp 1973 6528
imp 6526 6529
= 6065 8
+ 6065 1
= 6532 11
imp 1973 6533
imp 6531 6534
all 6535
= 6085 8
+ 6085 20
= 6538 11
imp 183 6539
imp 6537 6540
all 6541
all 6542
spec 190 6100 232
spec 6543 1 6544
spec 6536 6111 6545
spec 6530 1842 6546
= 6045 0
+ 54 6051
+ 54 6044
= 6550 0
+ 356 5671
+ 370 6552
+ 51 6553
+ 1175 6554
+ 1174 6553
= 6556 6110
+ 357 5678
+ 195 6558
+ 1181 6559
= 6560 6119
+ 51 6559
+ 1185 6562
= 6563 6122
imp 6561 6564
imp 659 6565
+ 382 5688
+ 371 6567
+ 1191 6568
= 6569 8
+ 51 6568
+ 1195 6571
= 6572 667
imp 6570 6573
imp 659 6574
all 6575
+ 403 5699
+ 358 6577
+ 1202 6578
= 6579 8
+ 51 6578
+ 1206 6581
= 6582 213
imp 6580 6583
imp 672 6584
all 6585
all 6586
spec 1224 6553 1225
spec 6587 1 6588
spec 6576 6110 6589
spec 6566 0 6590
mp 659 6591 701
+ 885 6552
= 6593 6109
+ 897 6558
= 6595 6118
+ 51 6558
+ 1235 6597
= 6598 6151
imp 6596 6599
imp 659 6600
+ 912 6567
= 6602 8
+ 51 6567
+ 1243 6604
= 6605 667
imp 6603 6606
imp 659 6607
all 6608
+ 928 6577
= 6610 8
+ 51 6577
+ 1252 6612
= 6613 213
imp 6611 6614
imp 672 6615
all 6616
all 6617
spec 1601 6552 1602
spec 6618 1 6619
spec 6609 6109 6620
spec 6601 8 6621
mp 659 6622 701
+ 55 5678
+ 1012 6624
= 6625 6176
imp 5750 6626
imp 541 6627
+ 55 5688
+ 1020 6629
= 6630 418
imp 5757 6631
imp 541 6632
all 6633
+ 55 5699
+ 1029 6635
= 6636 213
imp 5765 6637
imp 560 6638
all 6639
all 6640
spec 2103 5671 2104
spec 6641 54 6642
spec 6634 5321 6643
spec 6628 20 6644
mp 541 6645 609
mp 5748 6646 5801
mp 6594 6623 6647
mp 6557 6592 6648
= 6051 6554
= 6044 0
= 6550 1366
imp 6651 6652
imp 1365 6653
= 6064 0
+ 54 6064
= 6656 11
imp 6655 6657
imp 1370 6658
all 6659
spec 1379 6051 1380
spec 6660 1175 6661
spec 6654 6554 6662
mp 1363 6663 1438
+ 3668 1527
+ 3667 1526
= 6666 6553
+ 3673 1533
= 6668 6559
+ 3676 1536
= 6670 6562
imp 6669 6671
imp 659 6672
+ 3682 1543
= 6674 8
+ 3685 1546
= 6676 667
imp 6675 6677
imp 659 6678
all 6679
+ 3692 1554
= 6681 8
+ 3695 1557
= 6683 213
imp 6682 6684
imp 672 6685
all 6686
all 6687
+ 424 3150
+ 383 6689
+ 6690 96
= 6691 8
+ 51 6690
+ 6693 455
= 6694 213
imp 6692 6695
imp 672 6696
all 6697
all 6698
all 6699
spec 694 3667 695
spec 6700 1526 6701
spec 6688 1 6702
spec 6680 6553 6703
spec 6673 0 6704
mp 659 6705 701
+ 3666 1525
= 6707 6552
+ 3672 1532
= 6709 6558
+ 3711 1573
= 6711 6597
imp 6710 6712
imp 659 6713
+ 3681 1542
= 6715 8
+ 3718 1580
= 6717 667
imp 6716 6718
imp 659 6719
all 6720
+ 3691 1553
= 6722 8
+ 3726 1588
= 6724 213
imp 6723 6725
imp 672 6726
all 6727
all 6728
+ 6689 96
= 6730 8
+ 51 6689
+ 6732 455
= 6733 213
imp 6731 6734
imp 672 6735
all 6736
all 6737
all 6738
spec 694 3666 695
spec 6739 1525 6740
spec 6729 1 6741
spec 6721 6552 6742
spec 6714 8 6743
mp 659 6744 701
+ 3100 1524
= 6746 5671
+ 3108 1531
= 6748 5678
+ 3742 1612
= 6750 6624
imp 6749 6751
imp 381 6752
+ 3124 1541
= 6754 8
+ 3749 1619
= 6756 418
imp 6755 6757
imp 381 6758
all 6759
+ 3136 1552
= 6761 8
+ 3757 1627
= 6763 213
imp 6762 6764
imp 423 6765
all 6766
all 6767
+ 55 3150
+ 6769 455
= 6770 213
imp 3240 6771
imp 423 6772
all 6773
all 6774
all 6775
spec 471 3100 484
spec 6776 1524 6777
spec 6768 54 6778
spec 6760 5671 6779
spec 6753 20 6780
mp 381 6781 490
+ 3259 1639
= 6783 5778
imp 5124 6784
imp 541 6785
+ 3267 1644
= 6787 418
imp 5130 6788
imp 541 6789
all 6790
+ 3275 1650
= 6792 213
imp 5137 6793
imp 560 6794
all 6795
all 6796
spec 5448 372 5449
spec 6797 54 6798
spec 6791 3099 6799
spec 6786 96 6800
mp 541 6801 609
mp 5122 6802 5167
mp 6747 6782 6803
mp 6708 6745 6804
mp 6667 6706 6805
+ 370 3673
= 4805 6807
+ 6807 0
= 6044 6809
imp 719 6810
imp 6808 6811
= 4823 8
= 6064 11
imp 1670 6814
imp 6813 6815
all 6816
= 4842 8
+ 4842 20
= 6819 11
imp 183 6820
imp 6818 6821
all 6822
all 6823
spec 190 117 232
spec 6824 96 6825
spec 6817 3668 6826
spec 6812 1527 6827
mp 5021 6828 5184
mp 1666 6829 1743
subst 6651 6665 6554 6806 6830
mp 6650 6664 6831
subst 6551 6555 6111 6649 6832
spec 193 6051 232
subst 6548 6549 6111 6833 6834
mp 6524 6547 6835
mp 1969 6836 2838
subst 6108 6401 6111 6523 6837
subst 6108 6111 6099 6400 6838
mp 6105 6106 6839
intro 6840
mp 6063 6103 6841
+ 6053 0
= 6843 4805
imp 6844 83
all 6845
imp 6846 83
+ 6067 0
= 6848 4823
imp 6849 83
all 6850
imp 6851 83
+ 4823 8
= 6073 6853
imp 6854 83
all 6855
imp 6856 83
imp 270 6857
imp 6852 6858
+ 6217 0
= 6860 4842
imp 6861 83
all 6862
imp 6863 83
+ 6219 0
+ 4842 8
= 6865 6866
imp 6867 83
all 6868
imp 6869 83
imp 92 6870
imp 6864 6871
all 6872
+ 2876 446
+ 6874 0
= 6875 96
imp 6876 83
all 6877
imp 6878 83
+ 6874 20
+ 6880 0
= 6881 119
imp 6882 83
all 6883
imp 6884 83
imp 92 6885
imp 6879 6886
all 6887
all 6888
spec 128 6098 232
spec 6889 117 6890
spec 6873 20 6891
spec 6859 96 6892
= 2960 202
imp 6894 83
all 6895
imp 6896 83
= 6848 5200
imp 6898 83
all 6899
imp 6900 83
imp 4796 6901
imp 6897 6902
= 5219 425
imp 6904 83
all 6905
imp 6906 83
= 5225 5211
imp 6908 83
all 6909
imp 6910 83
imp 92 6911
imp 6907 6912
all 6913
+ 2876 0
= 6915 96
imp 6916 83
all 6917
imp 6918 83
+ 2876 20
+ 6920 0
= 6921 119
imp 6922 83
all 6923
imp 6924 83
imp 92 6925
imp 6919 6926
all 6927
all 6928
spec 128 244 232
spec 6929 111 6930
spec 6914 111 6931
spec 6903 20 6932
mp 236 6933 232
mp 257 6934 232
mp 6847 6893 6935
mp 265 6936 232
mp 6059 6842 6937
mp 6050 6052 6938
intro 6939
mp 266 278 6940
intro 6941
mp 257 6942 4110
mp 229 232 6943
intro 6944
+ 4856 8
+ 6946 96
+ 6947 0
= 6948 4115
imp 6949 83
all 6950
imp 6951 83
= 4117 6947
imp 6953 83
all 6954
imp 6955 83
+ 4813 20
+ 6957 111
= 4136 6958
imp 6959 83
all 6960
imp 6961 83
+ 6958 0
= 6963 8
imp 6964 83
all 6965
imp 6966 83
imp 6967 4144
imp 6962 6968
+ 9 96
+ 6970 0
+ 6971 20
spec 4161 6972 4163
spec 6969 4123 6973
+ 4162 1
= 6975 6972
spec 6954 1 232
+ 4116 1
= 6978 0
= 0 6947
= 6947 0
+ 355 889
+ 55 6982
+ 6983 376
+ 6982 375
= 6985 2000
+ 356 900
+ 6987 391
= 6988 2006
+ 55 6987
+ 6990 397
= 6991 2009
imp 6989 6992
imp 381 6993
+ 357 915
+ 6995 412
= 6996 8
+ 55 6995
+ 6998 416
= 6999 418
imp 6997 7000
imp 381 7001
all 7002
+ 382 931
+ 7004 434
= 7005 8
+ 55 7004
+ 7007 438
= 7008 213
imp 7006 7009
imp 423 7010
all 7011
all 7012
+ 403 6254
+ 7014 96
= 7015 8
+ 55 7014
+ 7017 455
= 7018 213
imp 7016 7019
imp 423 7020
all 7021
all 7022
all 7023
spec 471 6982 484
spec 7024 375 7025
spec 7013 54 7026
spec 7003 2000 7027
spec 6994 0 7028
mp 381 7029 490
+ 889 374
= 7031 1999
+ 900 390
= 7033 2005
+ 55 900
+ 7035 497
= 7036 2052
imp 7034 7037
imp 381 7038
+ 915 411
= 7040 8
+ 55 915
+ 7042 506
= 7043 418
imp 7041 7044
imp 381 7045
all 7046
+ 931 433
= 7048 8
+ 55 931
+ 7050 515
= 7051 213
imp 7049 7052
imp 423 7053
all 7054
all 7055
+ 55 6254
+ 7057 455
= 7058 213
imp 6296 7059
imp 423 7060
all 7061
all 7062
all 7063
spec 471 889 484
spec 7064 374 7065
spec 7056 54 7066
spec 7047 1999 7067
spec 7039 8 7068
mp 381 7069 490
+ 888 373
= 7071 888
+ 899 389
= 7073 899
+ 1013 545
= 7075 2079
imp 7074 7076
imp 541 7077
+ 914 410
= 7079 8
+ 1021 554
= 7081 418
imp 7080 7082
imp 541 7083
all 7084
+ 930 432
= 7086 8
+ 1030 564
= 7088 213
imp 7087 7089
imp 560 7090
all 7091
all 7092
+ 6334 574
= 7094 213
imp 4277 7095
imp 560 7096
all 7097
all 7098
all 7099
spec 590 888 603
spec 7100 373 7101
spec 7093 54 7102
spec 7085 888 7103
spec 7078 20 7104
mp 541 7105 609
+ 1058 616
= 7107 1058
imp 1305 7108
imp 381 7109
+ 1066 624
= 7111 418
imp 1311 7112
imp 381 7113
all 7114
+ 1075 633
= 7116 213
imp 1318 7117
imp 423 7118
all 7119
all 7120
spec 4314 372 4315
spec 7121 54 7122
spec 7115 883 7123
spec 7110 96 7124
mp 381 7125 490
mp 1303 7126 1357
mp 7072 7106 7127
mp 7032 7070 7128
mp 6986 7030 7129
= 6971 6983
+ 355 6987
= 6946 7132
+ 7132 0
= 6947 7134
imp 713 7135
imp 7133 7136
= 6957 8
= 6958 11
imp 719 7139
imp 7138 7140
all 7141
+ 4826 96
= 7143 8
+ 7143 20
= 7145 11
imp 183 7146
imp 7144 7147
all 7148
all 7149
spec 190 6971 232
spec 7150 20 7151
spec 7142 6983 7152
spec 7137 376 7153
= 6946 0
+ 51 6982
+ 7156 742
+ 6982 741
= 7158 6982
+ 6987 747
= 7160 6987
+ 51 6987
+ 7162 751
= 7163 6990
imp 7161 7164
imp 541 7165
+ 6995 757
= 7167 8
+ 51 6995
+ 7169 761
= 7170 418
imp 7168 7171
imp 541 7172
all 7173
+ 7004 768
= 7175 8
+ 51 7004
+ 7177 772
= 7178 213
imp 7176 7179
imp 560 7180
all 7181
all 7182
+ 51 7014
+ 7184 574
= 7185 213
imp 7016 7186
imp 560 7187
all 7188
all 7189
all 7190
spec 590 6982 603
spec 7191 741 7192
spec 7183 54 7193
spec 7174 6982 7194
spec 7166 0 7195
mp 541 7196 609
+ 889 740
= 7198 889
+ 900 746
= 7200 900
+ 7035 797
= 7202 7035
imp 7201 7203
imp 381 7204
+ 915 756
= 7206 8
+ 7042 804
= 7208 418
imp 7207 7209
imp 381 7210
all 7211
+ 931 767
= 7213 8
+ 7050 812
= 7215 213
imp 7214 7216
imp 423 7217
all 7218
all 7219
spec 7064 740 7065
spec 7220 54 7221
spec 7212 889 7222
spec 7205 8 7223
mp 381 7224 490
+ 1013 824
= 7226 1013
imp 7074 7227
imp 659 7228
+ 1021 829
= 7230 667
imp 7080 7231
imp 659 7232
all 7233
+ 1030 835
= 7235 213
imp 7087 7236
imp 672 7237
all 7238
all 7239
spec 6341 373 6342
spec 7240 1 7241
spec 7234 888 7242
spec 7229 20 7243
mp 659 7244 701
mp 7072 7245 7127
mp 7199 7225 7246
mp 7159 7197 7247
= 6970 7156
+ 370 6987
= 4856 7250
+ 7250 0
= 6946 7252
imp 88 7253
imp 7251 7254
= 4813 8
= 6957 11
imp 183 7257
imp 7256 7258
all 7259
= 4826 8
+ 4826 20
= 7262 11
imp 183 7263
imp 7261 7264
all 7265
all 7266
spec 190 6970 232
spec 7267 0 7268
spec 7260 7156 7269
spec 7255 742 7270
= 4856 0
+ 887 1527
+ 886 1526
= 7274 6982
+ 898 1533
= 7276 6987
+ 904 1536
= 7278 7162
imp 7277 7279
imp 659 7280
+ 913 1543
= 7282 8
+ 919 1546
= 7284 667
imp 7283 7285
imp 659 7286
all 7287
+ 929 1554
= 7289 8
+ 935 1557
= 7291 213
imp 7290 7292
imp 672 7293
all 7294
all 7295
spec 956 1526 957
spec 7296 1 7297
spec 7288 6982 7298
spec 7281 0 7299
mp 659 7300 701
+ 967 1573
= 7302 7035
imp 1572 7303
imp 381 7304
+ 975 1580
= 7306 418
imp 1579 7307
imp 381 7308
all 7309
+ 984 1588
= 7311 213
imp 1587 7312
imp 423 7313
all 7314
all 7315
spec 1001 1525 1002
spec 7316 54 7317
spec 7310 889 7318
spec 7305 8 7319
mp 381 7320 490
mp 1570 7321 1663
mp 7275 7301 7322
= 4856 1149
imp 719 7324
imp 1147 7325
= 4813 11
imp 1670 7327
imp 1153 7328
all 7329
spec 1165 96 1166
spec 7330 887 7331
spec 7326 1527 7332
mp 1145 7333 1520
mp 1666 7334 1743
subst 7272 7273 7156 7323 7335
mp 7249 7271 7336
mp 858 7337 1783
subst 7155 7157 6983 7248 7338
mp 7131 7154 7339
mp 709 7340 1836
subst 6981 6984 2001 7130 7341
refl 6972
law 7343
subst 6980 6972 2001 7342 7344
+ 2001 1842
+ 2000 741
= 7347 2000
+ 2006 747
= 7349 2006
+ 2009 1848
= 7351 2009
imp 7350 7352
imp 381 7353
+ 2015 757
= 7355 8
+ 2018 1858
= 7357 418
imp 7356 7358
imp 381 7359
all 7360
+ 2025 768
= 7362 8
+ 2028 1869
= 7364 213
imp 7363 7365
imp 423 7366
all 7367
all 7368
spec 4207 741 4208
spec 7369 54 7370
spec 7361 2000 7371
spec 7354 0 7372
mp 381 7373 490
+ 1999 740
= 7375 1999
+ 2005 746
= 7377 2005
+ 2052 797
= 7379 2052
imp 7378 7380
imp 381 7381
+ 2014 756
= 7383 8
+ 2059 804
= 7385 418
imp 7384 7386
imp 381 7387
all 7388
+ 2024 767
= 7390 8
+ 2067 812
= 7392 213
imp 7391 7393
imp 423 7394
all 7395
all 7396
spec 4246 740 4247
spec 7397 54 7398
spec 7389 1999 7399
spec 7382 8 7400
mp 381 7401 490
+ 2079 824
= 7403 2079
imp 7074 7404
imp 381 7405
+ 2084 829
= 7407 418
imp 7080 7408
imp 381 7409
all 7410
+ 2090 835
= 7412 213
imp 7087 7413
imp 423 7414
all 7415
all 7416
spec 4285 373 4286
spec 7417 54 7418
spec 7411 888 7419
spec 7406 20 7420
mp 381 7421 490
mp 7072 7422 7127
mp 7376 7402 7423
mp 7348 7374 7424
= 6978 4328
imp 1973 7426
imp 4327 7427
+ 4135 1
= 7429 11
imp 1973 7430
imp 4332 7431
all 7432
spec 4344 1 4345
spec 7433 2001 7434
spec 7428 1842 7435
mp 4325 7436 4738
mp 1969 7437 2838
subst 6979 7346 2001 7425 7438
subst 6979 2001 6972 7345 7439
mp 6976 6977 7440
intro 7441
mp 6956 6974 7442
+ 6946 0
= 7444 4114
imp 7445 83
all 7446
imp 7447 83
+ 6957 0
= 7449 4133
imp 7450 83
all 7451
imp 7452 83
= 6963 4754
imp 7454 83
all 7455
imp 7456 83
imp 270 7457
imp 7453 7458
+ 7143 0
= 7460 4147
imp 7461 83
all 7462
imp 7463 83
+ 7145 0
= 7465 4765
imp 7466 83
all 7467
imp 7468 83
imp 92 7469
imp 7464 7470
all 7471
+ 308 425
+ 7473 111
+ 7474 0
= 7475 96
imp 7476 83
all 7477
imp 7478 83
+ 7474 20
+ 7480 0
= 7481 119
imp 7482 83
all 7483
imp 7484 83
imp 92 7485
imp 7479 7486
all 7487
all 7488
spec 128 6971 232
spec 7489 4122 7490
spec 7472 20 7491
spec 7459 96 7492
+ 4856 0
= 7494 279
imp 7495 83
all 7496
imp 7497 83
= 4814 303
imp 7499 83
all 7500
imp 7501 83
= 7449 2912
imp 7503 83
all 7504
imp 7505 83
imp 92 7506
imp 7502 7507
= 4831 327
imp 7509 83
all 7510
imp 7511 83
+ 7262 0
= 7513 2925
imp 7514 83
all 7515
imp 7516 83
imp 92 7517
imp 7512 7518
all 7519
+ 7473 0
= 7521 96
imp 7522 83
all 7523
imp 7524 83
+ 7473 20
+ 7526 0
= 7527 119
imp 7528 83
all 7529
imp 7530 83
imp 92 7531
imp 7525 7532
all 7533
all 7534
spec 128 6970 232
spec 7535 16 7536
spec 7520 0 7537
spec 7508 20 7538
= 112 20
imp 7540 83
all 7541
imp 7542 83
= 239 8
imp 7544 83
all 7545
imp 7546 83
= 4814 21
imp 7548 83
all 7549
imp 7550 83
imp 7547 7551
imp 2959 7552
spec 2978 96 2994
spec 7553 8 7554
mp 166 7555 232
imp 719 7547
spec 94 96 232
spec 7557 8 7558
subst 252 8 96 232 3002
mp 182 7559 7560
mp 7543 7556 7561
mp 7498 7539 7562
mp 4779 7563 4783
mp 7448 7493 7564
mp 265 7565 232
mp 6952 7443 7566
mp 4121 4124 7567
intro 7568
mp 266 278 7569
intro 7570
mp 252 7571 5244
mp 229 232 7572
intro 7573
mp 261 6945 7574
intro 7575
dne 7576
intro 7577
imp 243 83
spec 4802 96 4803
+ 203 111
s 7581
+ 7582 0
= 7583 7581
imp 7584 83
all 7585
imp 7586 83
spec 143 206 232
= 6843 7581
imp 7589 83
all 7590
imp 7591 83
= 7583 6053
imp 7593 83
all 7594
imp 7595 83
s 204
+ 7597 0
= 7598 6067
imp 7599 83
all 7600
imp 7601 83
= 6848 8
imp 7603 83
all 7604
imp 7605 83
= 7598 8
imp 7607 83
all 7608
imp 7609 83
imp 7606 7610
imp 7602 7611
+ 425 202
s 7613
+ 7614 0
= 7615 20
imp 7616 83
all 7617
imp 7618 83
= 7615 8
imp 7620 83
all 7621
imp 7622 83
imp 92 7623
imp 7619 7624
all 7625
s 206
spec 109 7627 232
spec 7626 6098 7628
spec 7612 206 7629
+ 7627 1
= 7631 6098
spec 7594 1 232
+ 7582 1
= 7634 0
= 0 6053
refl 6098
law 7637
subst 7636 6098 5324 6394 7638
= 7627 5324
= 7582 5644
= 7634 5646
imp 1973 7642
imp 7641 7643
= 7597 8
+ 7597 1
= 7646 11
imp 1973 7647
imp 7645 7648
all 7649
= 7614 8
+ 7614 20
= 7652 11
imp 183 7653
imp 7651 7654
all 7655
all 7656
spec 190 7627 232
spec 7657 1 7658
spec 7650 5324 7659
spec 7644 1842 7660
= 7582 0
+ 54 206
+ 54 7581
= 7664 0
= 206 5674
= 7581 0
= 7664 1366
imp 7667 7668
imp 1365 7669
= 204 0
+ 54 204
= 7672 11
imp 7671 7673
imp 1370 7674
all 7675
spec 1379 206 1380
spec 7676 1175 7677
spec 7670 5674 7678
mp 1363 7679 1438
+ 3103 1527
+ 3102 1526
= 7682 5673
+ 3110 1533
= 7684 5680
+ 3117 1536
= 7686 5683
imp 7685 7687
imp 659 7688
+ 3126 1543
= 7690 8
+ 3129 1546
= 7692 667
imp 7691 7693
imp 659 7694
all 7695
+ 3138 1554
= 7697 8
+ 3141 1557
= 7699 213
imp 7698 7700
imp 672 7701
all 7702
all 7703
spec 3162 1526 3163
spec 7704 1 7705
spec 7696 5673 7706
spec 7689 0 7707
mp 659 7708 701
+ 3101 1525
= 7710 5672
+ 3109 1532
= 7712 5679
+ 3173 1573
= 7714 5720
imp 7713 7715
imp 659 7716
+ 3125 1542
= 7718 8
+ 3181 1580
= 7720 667
imp 7719 7721
imp 659 7722
all 7723
+ 3137 1553
= 7725 8
+ 3189 1588
= 7727 213
imp 7726 7728
imp 672 7729
all 7730
all 7731
spec 3205 1525 3206
spec 7732 1 7733
spec 7724 5672 7734
spec 7717 8 7735
mp 659 7736 701
+ 3216 1612
= 7738 5751
imp 6749 7739
imp 659 7740
+ 3224 1619
= 7742 667
imp 6755 7743
imp 659 7744
all 7745
+ 3232 1627
= 7747 213
imp 6762 7748
imp 672 7749
all 7750
all 7751
spec 5419 1524 5420
spec 7752 1 7753
spec 7746 5671 7754
spec 7741 20 7755
mp 659 7756 701
mp 6747 7757 6803
mp 7711 7737 7758
mp 7683 7709 7759
= 7581 3334
imp 719 7761
imp 3333 7762
= 204 11
imp 1670 7764
imp 3338 7765
all 7766
spec 3349 96 3350
spec 7767 3103 7768
spec 7763 1527 7769
mp 3331 7770 3423
mp 1666 7771 1743
subst 7667 7681 5674 7760 7772
mp 7666 7680 7773
subst 7665 5675 5324 5804 7774
spec 193 206 232
subst 7662 7663 5324 7775 7776
mp 7640 7661 7777
mp 1969 7778 2838
subst 7635 5475 5324 5642 7779
subst 7635 5324 6098 7639 7780
mp 7632 7633 7781
intro 7782
mp 7596 7630 7783
spec 6903 96 6932
mp 236 7785 232
mp 243 7786 232
mp 7592 7784 7787
mp 7587 7588 7788
intro 7789
mp 7579 7580 7790
mp 236 232 7791
mp 237 7578 7792
mp 229 232 7793
intro 7794
mp 260 6043 7795
intro 7796
dne 7797
intro 7798
imp 259 83
imp 253 7800
mp 259 232 232
intro 7802
intro 7803
mp 7801 232 7804
intro 7805
dne 7806
mp 259 7799 7807
intro 7808
mp 253 232 232
intro 7810
intro 7811
mp 7801 232 7812
intro 7813
dne 7814
mp 253 7809 7815
intro 7816
imp 246 83
imp 238 7818
mp 246 232 232
intro 7820
intro 7821
mp 7819 232 7822
intro 7823
dne 7824
mp 246 7817 7825
intro 7826
mp 238 232 232
intro 7828
intro 7829
mp 7819 232 7830
intro 7831
dne 7832
mp 238 7827 7833
intro 7834
mp 231 232 7835
imp 158 83
spec 176 0 232
spec 175 8 7838
+ 96 224
+ 7840 8
+ 7841 20
s 7842
+ 7843 0
= 7844 7842
imp 7845 83
all 7846
imp 7847 83
+ 20 244
+ 7849 0
+ 7850 8
spec 143 7851 232
+ 1160 244
+ 7853 8
+ 7854 0
= 7855 7842
imp 7856 83
all 7857
imp 7858 83
= 7844 7854
imp 7860 83
all 7861
imp 7862 83
+ 111 308
+ 7864 20
+ 7865 96
s 7866
+ 7867 0
+ 308 96
+ 7869 224
+ 7870 20
= 7868 7871
imp 7872 83
all 7873
imp 7874 83
+ 7871 0
= 7876 8
imp 7877 83
all 7878
imp 7879 83
= 7868 8
imp 7881 83
all 7882
imp 7883 83
imp 7880 7884
imp 7875 7885
+ 203 724
+ 7887 96
+ 7888 111
s 7889
+ 7890 0
= 7891 20
imp 7892 83
all 7893
imp 7894 83
= 7891 8
imp 7896 83
all 7897
imp 7898 83
imp 92 7899
imp 7895 7900
all 7901
+ 244 8
+ 7903 130
+ 7904 0
s 7851
spec 109 7906 232
spec 7902 7905 7907
spec 7886 7851 7908
+ 7906 1
= 7910 7905
spec 7861 1 232
+ 7843 1
= 7913 0
= 0 7854
= 7854 0
+ 51 363
+ 7917 742
+ 51 394
+ 7919 751
= 7920 399
imp 1847 7921
imp 541 7922
+ 51 1854
+ 7924 761
= 7925 418
imp 1856 7926
imp 541 7927
all 7928
+ 51 1865
+ 7930 772
= 7931 213
imp 1867 7932
imp 560 7933
all 7934
all 7935
+ 51 1877
+ 7937 574
= 7938 213
imp 1879 7939
imp 560 7940
all 7941
all 7942
all 7943
spec 590 363 603
spec 7944 741 7945
spec 7936 54 7946
spec 7929 363 7947
spec 7923 0 7948
mp 541 7949 609
mp 1845 7950 1967
= 7904 7917
+ 370 394
= 7853 7953
+ 7953 0
= 7854 7955
imp 88 7956
imp 7954 7957
= 7870 8
= 7871 11
imp 183 7960
imp 7959 7961
all 7962
+ 724 111
+ 7964 308
= 7965 8
+ 7965 20
= 7967 11
imp 183 7968
imp 7966 7969
all 7970
all 7971
spec 190 7904 232
spec 7972 0 7973
spec 7963 7917 7974
spec 7958 742 7975
= 7853 0
+ 7156 2285
+ 6982 2284
= 7979 363
+ 6987 2289
= 7981 394
+ 7162 2293
= 7983 7919
imp 7982 7984
imp 659 7985
+ 6995 2298
= 7987 8
+ 7169 2302
= 7989 667
imp 7988 7990
imp 659 7991
all 7992
+ 7004 2308
= 7994 8
+ 7177 2312
= 7996 213
imp 7995 7997
imp 672 7998
all 7999
all 8000
+ 7184 455
= 8002 213
imp 7016 8003
imp 672 8004
all 8005
all 8006
all 8007
spec 694 6982 695
spec 8008 2284 8009
spec 8001 1 8010
spec 7993 363 8011
spec 7986 0 8012
mp 659 8013 701
+ 889 2128
= 8015 362
+ 900 2134
= 8017 393
+ 7035 2343
= 8019 499
imp 8018 8020
imp 381 8021
+ 915 2143
= 8023 8
+ 7042 2350
= 8025 418
imp 8024 8026
imp 381 8027
all 8028
+ 931 2153
= 8030 8
+ 7050 2358
= 8032 213
imp 8031 8033
imp 423 8034
all 8035
all 8036
spec 7064 2128 7065
spec 8037 54 8038
spec 8029 362 8039
spec 8022 8 8040
mp 381 8041 490
+ 1013 2224
= 8043 547
imp 4256 8044
imp 541 8045
+ 1021 2229
= 8047 418
imp 4262 8048
imp 541 8049
all 8050
+ 1030 2235
= 8052 213
imp 4269 8053
imp 560 8054
all 8055
all 8056
spec 7100 884 7101
spec 8057 54 8058
spec 8051 361 8059
spec 8046 20 8060
mp 541 8061 609
mp 4254 8062 4321
mp 8016 8042 8063
mp 7980 8014 8064
= 7903 7156
= 1160 7250
= 7853 7252
imp 2496 8068
imp 8067 8069
= 7869 8
= 7870 11
imp 1148 8072
imp 8071 8073
all 8074
= 7964 8
+ 7964 20
= 8077 11
imp 183 8078
imp 8076 8079
all 8080
all 8081
spec 190 7903 232
spec 8082 130 8083
spec 8075 7156 8084
spec 8070 2285 8085
= 1160 0
+ 891 1177
+ 890 1176
= 8089 6982
+ 901 1182
= 8091 6987
+ 905 1186
= 8093 7162
imp 8092 8094
imp 659 8095
+ 916 1192
= 8097 8
+ 920 1196
= 8099 667
imp 8098 8100
imp 659 8101
all 8102
+ 932 1203
= 8104 8
+ 936 1207
= 8106 213
imp 8105 8107
imp 672 8108
all 8109
all 8110
spec 6265 1176 6266
spec 8111 1 8112
spec 8103 6982 8113
spec 8096 0 8114
mp 659 8115 701
+ 968 1236
= 8117 7035
imp 7201 8118
imp 541 8119
+ 976 1244
= 8121 418
imp 7207 8122
imp 541 8123
all 8124
+ 985 1253
= 8126 213
imp 7214 8127
imp 560 8128
all 8129
all 8130
+ 6297 574
= 8132 213
imp 6296 8133
imp 560 8134
all 8135
all 8136
all 8137
spec 590 889 603
spec 8138 740 8139
spec 8131 54 8140
spec 8125 889 8141
spec 8120 8 8142
mp 541 8143 609
mp 7199 8144 7246
mp 8090 8116 8145
= 1160 6374
imp 183 8147
imp 6373 8148
= 7869 11
imp 713 8150
imp 4979 8151
all 8152
spec 6387 8 6388
spec 8153 891 8154
spec 8149 1177 8155
mp 1144 8156 1747
mp 1362 8157 1516
subst 8087 8088 7156 8146 8158
mp 8066 8086 8159
mp 2492 8160 2796
subst 7977 7978 7917 8065 8161
mp 7952 7976 8162
mp 858 8163 1783
subst 7916 7918 364 7951 8164
refl 7905
law 8166
subst 7915 7905 364 8165 8167
= 7906 364
= 7843 1971
= 7913 1974
imp 1973 8171
imp 8170 8172
= 7867 8
+ 7867 1
= 8175 11
imp 1973 8176
imp 8174 8177
all 8178
= 7890 8
+ 7890 20
= 8181 11
imp 183 8182
imp 8180 8183
all 8184
all 8185
spec 190 7906 232
spec 8186 1 8187
spec 8179 364 8188
spec 8173 1842 8189
= 7843 0
+ 54 7851
+ 54 7842
= 8193 0
= 7851 2001
= 7842 0
= 8193 1366
imp 8196 8197
imp 1365 8198
= 7866 0
+ 54 7866
= 8201 11
imp 8200 8202
imp 1370 8203
all 8204
spec 1379 7851 1380
spec 8205 1175 8206
spec 8199 2001 8207
mp 1363 8208 1438
+ 370 1999
+ 55 8210
+ 8211 1177
+ 8210 1176
= 8213 2000
+ 195 2005
+ 8215 1182
= 8216 2006
+ 55 8215
+ 8218 1186
= 8219 2009
imp 8217 8220
imp 381 8221
+ 371 2014
+ 8223 1192
= 8224 8
+ 55 8223
+ 8226 1196
= 8227 418
imp 8225 8228
imp 381 8229
all 8230
+ 358 2024
+ 8232 1203
= 8233 8
+ 55 8232
+ 8235 1207
= 8236 213
imp 8234 8237
imp 423 8238
all 8239
all 8240
+ 383 4196
+ 8242 96
= 8243 8
+ 55 8242
+ 8245 455
= 8246 213
imp 8244 8247
imp 423 8248
all 8249
all 8250
all 8251
spec 471 8210 484
spec 8252 1176 8253
spec 8241 54 8254
spec 8231 2000 8255
spec 8222 0 8256
mp 381 8257 490
+ 51 2005
+ 8259 1236
= 8260 2052
imp 7378 8261
imp 541 8262
+ 51 2014
+ 8264 1244
= 8265 418
imp 7384 8266
imp 541 8267
all 8268
+ 51 2024
+ 8270 1253
= 8271 213
imp 7391 8272
imp 560 8273
all 8274
all 8275
+ 51 4196
+ 8277 574
= 8278 213
imp 4238 8279
imp 560 8280
all 8281
all 8282
all 8283
spec 590 1999 603
spec 8284 740 8285
spec 8276 54 8286
spec 8269 1999 8287
spec 8263 8 8288
mp 541 8289 609
mp 7376 8290 7423
mp 8214 8258 8291
= 7850 8211
+ 355 8215
= 7841 8294
+ 8294 0
= 7842 8296
imp 183 8297
imp 8295 8298
= 7865 8
= 7866 11
imp 713 8301
imp 8300 8302
all 8303
= 7888 8
+ 7888 20
= 8306 11
imp 183 8307
imp 8305 8308
all 8309
all 8310
spec 190 7850 232
spec 8311 8 8312
spec 8304 8211 8313
spec 8299 1177 8314
= 7841 0
+ 51 8210
+ 8317 742
+ 8210 741
= 8319 8210
+ 8215 747
= 8321 8215
+ 51 8215
+ 8323 751
= 8324 8218
imp 8322 8325
imp 541 8326
+ 8223 757
= 8328 8
+ 51 8223
+ 8330 761
= 8331 418
imp 8329 8332
imp 541 8333
all 8334
+ 8232 768
= 8336 8
+ 51 8232
+ 8338 772
= 8339 213
imp 8337 8340
imp 560 8341
all 8342
all 8343
+ 51 8242
+ 8345 574
= 8346 213
imp 8244 8347
imp 560 8348
all 8349
all 8350
all 8351
spec 590 8210 603
spec 8352 741 8353
spec 8344 54 8354
spec 8335 8210 8355
spec 8327 0 8356
mp 541 8357 609
+ 8259 797
= 8359 8259
imp 7378 8360
imp 659 8361
+ 8264 804
= 8363 667
imp 7384 8364
imp 659 8365
all 8366
+ 8270 812
= 8368 213
imp 7391 8369
imp 672 8370
all 8371
all 8372
+ 8277 455
= 8374 213
imp 4238 8375
imp 672 8376
all 8377
all 8378
all 8379
spec 694 1999 695
spec 8380 740 8381
spec 8373 1 8382
spec 8367 1999 8383
spec 8362 8 8384
mp 659 8385 701
mp 7376 8386 7423
mp 8320 8358 8387
= 7849 8317
+ 370 8215
= 7840 8390
+ 8390 0
= 7841 8392
imp 88 8393
imp 8391 8394
= 7864 8
= 7865 11
imp 183 8397
imp 8396 8398
all 8399
= 7887 8
+ 7887 20
= 8402 11
imp 183 8403
imp 8401 8404
all 8405
all 8406
spec 190 7849 232
spec 8407 0 8408
spec 8400 8317 8409
spec 8395 742 8410
= 7840 0
+ 376 891
+ 375 890
= 8414 8210
+ 391 901
= 8416 8215
+ 397 905
= 8418 8323
imp 8417 8419
imp 659 8420
+ 412 916
= 8422 8
+ 416 920
= 8424 667
imp 8423 8425
imp 659 8426
all 8427
+ 434 932
= 8429 8
+ 438 936
= 8431 213
imp 8430 8432
imp 672 8433
all 8434
all 8435
spec 3878 890 3879
spec 8436 1 8437
spec 8428 8210 8438
spec 8421 0 8439
mp 659 8440 701
+ 374 889
= 8442 1999
+ 390 900
= 8444 2005
+ 497 968
= 8446 8259
imp 8445 8447
imp 659 8448
+ 411 915
= 8450 8
+ 506 976
= 8452 667
imp 8451 8453
imp 659 8454
all 8455
+ 433 931
= 8457 8
+ 515 985
= 8459 213
imp 8458 8460
imp 672 8461
all 8462
all 8463
spec 3917 889 3918
spec 8464 1 8465
spec 8456 1999 8466
spec 8449 8 8467
mp 659 8468 701
+ 373 888
= 8470 888
+ 389 899
= 8472 899
+ 545 1013
= 8474 2079
imp 8473 8475
imp 381 8476
+ 410 914
= 8478 8
+ 554 1021
= 8480 418
imp 8479 8481
imp 381 8482
all 8483
+ 432 930
= 8485 8
+ 564 1030
= 8487 213
imp 8486 8488
imp 423 8489
all 8490
all 8491
spec 3954 888 3955
spec 8492 54 8493
spec 8484 888 8494
spec 8477 20 8495
mp 381 8496 490
+ 616 1058
= 8498 1058
imp 2423 8499
imp 541 8500
+ 624 1066
= 8502 418
imp 2429 8503
imp 541 8504
all 8505
+ 633 1075
= 8507 213
imp 2436 8508
imp 560 8509
all 8510
all 8511
spec 4604 883 4605
spec 8512 54 8513
spec 8506 883 8514
spec 8501 96 8515
mp 541 8516 609
mp 2421 8517 2487
mp 8471 8497 8518
mp 8443 8469 8519
mp 8415 8441 8520
= 7840 4021
imp 1148 8522
imp 4020 8523
= 7864 11
imp 1154 8525
imp 4025 8526
all 8527
spec 4037 244 4038
spec 8528 376 8529
spec 8524 891 8530
mp 709 8531 1836
mp 1144 8532 1747
subst 8412 8413 8317 8521 8533
mp 8389 8411 8534
mp 858 8535 1783
subst 8316 8318 8211 8388 8536
mp 8293 8315 8537
mp 1362 8538 1516
subst 8196 8212 2001 8292 8539
mp 8195 8209 8540
subst 8194 2002 364 2112 8541
spec 193 7851 232
subst 8191 8192 364 8542 8543
mp 8169 8190 8544
mp 1969 8545 2838
subst 7914 1843 364 1968 8546
subst 7914 364 7905 8168 8547
mp 7911 7912 8548
intro 8549
mp 7863 7909 8550
+ 7853 0
= 8552 7841
imp 8553 83
all 8554
imp 8555 83
+ 7870 0
= 8557 7865
imp 8558 83
all 8559
imp 8560 83
+ 7865 8
= 7876 8562
imp 8563 83
all 8564
imp 8565 83
imp 92 8566
imp 8561 8567
+ 7965 0
= 8569 7888
imp 8570 83
all 8571
imp 8572 83
+ 7967 0
+ 7888 8
= 8574 8575
imp 8576 83
all 8577
imp 8578 83
imp 92 8579
imp 8573 8580
all 8581
+ 2876 203
+ 8583 724
+ 8584 0
= 8585 96
imp 8586 83
all 8587
imp 8588 83
+ 8584 20
+ 8590 0
= 8591 119
imp 8592 83
all 8593
imp 8594 83
imp 92 8595
imp 8589 8596
all 8597
all 8598
spec 128 7904 232
spec 8599 7850 8600
spec 8582 0 8601
spec 8568 8 8602
= 247 8
imp 8604 83
all 8605
imp 8606 83
= 2971 7840
imp 8608 83
all 8609
imp 8610 83
+ 7869 0
= 8612 7864
imp 8613 83
all 8614
imp 8615 83
+ 7864 8
= 8557 8617
imp 8618 83
all 8619
imp 8620 83
imp 3021 8621
imp 8616 8622
+ 7964 0
= 8624 7887
imp 8625 83
all 8626
imp 8627 83
+ 8077 0
+ 7887 8
= 8629 8630
imp 8631 83
all 8632
imp 8633 83
imp 92 8634
imp 8628 8635
all 8636
+ 8583 0
= 8638 96
imp 8639 83
all 8640
imp 8641 83
+ 8583 20
+ 8643 0
= 8644 119
imp 8645 83
all 8646
imp 8647 83
imp 92 8648
imp 8642 8649
all 8650
all 8651
spec 128 7903 232
spec 8652 7849 8653
spec 8637 130 8654
spec 8623 0 8655
= 28 224
imp 8657 83
all 8658
imp 8659 83
= 2960 111
imp 8661 83
all 8662
imp 8663 83
= 8612 4061
imp 8665 83
all 8666
imp 8667 83
imp 105 8668
imp 8664 8669
= 5219 203
imp 8671 83
all 8672
imp 8673 83
= 5225 4074
imp 8675 83
all 8676
imp 8677 83
imp 92 8678
imp 8674 8679
all 8680
spec 6929 20 6930
spec 8681 8 8682
spec 8670 244 8683
mp 229 8684 232
imp 183 105
spec 94 8 232
spec 8686 244 8687
mp 245 8688 232
mp 8660 8685 8689
mp 8611 8656 8690
imp 2496 3021
spec 94 130 232
spec 8692 0 8693
= 0 8
refl 0
law 8696
subst 8695 0 130 232 8697
mp 1170 8694 8698
mp 8607 8691 8699
mp 8556 8603 8700
mp 158 8701 232
mp 7859 8551 8702
mp 7848 7852 8703
intro 8704
mp 7837 7839 8705
intro 8706
s 4147
+ 8708 0
= 8709 4147
imp 8710 83
all 8711
imp 8712 83
spec 143 4133 232
+ 6053 244
+ 8715 0
= 8716 4147
imp 8717 83
all 8718
imp 8719 83
= 8709 8715
imp 8721 83
all 8722
imp 8723 83
+ 5260 202
s 8725
+ 8726 0
+ 6067 224
= 8727 8728
imp 8729 83
all 8730
imp 8731 83
+ 8728 0
= 8733 8
imp 8734 83
all 8735
imp 8736 83
= 8727 8
imp 8738 83
all 8739
imp 8740 83
imp 8737 8741
imp 8732 8742
+ 5278 425
s 8744
+ 8745 0
= 8746 20
imp 8747 83
all 8748
imp 8749 83
= 8746 8
imp 8751 83
all 8752
imp 8753 83
imp 92 8754
imp 8750 8755
all 8756
+ 6098 130
s 4133
spec 109 8759 232
spec 8757 8758 8760
spec 8743 4133 8761
+ 8759 54
= 8763 8758
spec 8722 54 232
+ 8708 54
= 8766 0
+ 382 359
+ 357 8768
+ 356 8769
+ 370 8770
+ 51 8771
= 0 8715
= 8715 0
+ 5324 2285
+ 5323 2284
= 8776 8771
+ 5333 2289
+ 403 359
+ 382 8779
+ 357 8780
+ 195 8781
= 8778 8782
+ 5336 2293
+ 51 8782
= 8784 8785
imp 8783 8786
imp 659 8787
+ 5486 2298
= 8789 8
+ 5489 2302
= 8791 667
imp 8790 8792
imp 659 8793
all 8794
+ 5497 2308
= 8796 8
+ 5500 2312
= 8798 213
imp 8797 8799
imp 672 8800
all 8801
all 8802
spec 5519 2284 5520
spec 8803 1 8804
spec 8795 8771 8805
spec 8788 0 8806
mp 659 8807 701
+ 5322 2128
= 8809 8770
+ 5332 2134
= 8811 8781
+ 5365 2343
+ 51 8781
= 8813 8814
imp 8812 8815
imp 659 8816
+ 5485 2143
= 8818 8
+ 5536 2350
= 8820 667
imp 8819 8821
imp 659 8822
all 8823
+ 5496 2153
= 8825 8
+ 5544 2358
= 8827 213
imp 8826 8828
imp 672 8829
all 8830
all 8831
spec 5560 2128 5561
spec 8832 1 8833
spec 8824 8770 8834
spec 8817 8 8835
mp 659 8836 701
+ 5321 884
= 8838 8769
+ 5331 896
= 8840 8780
+ 5394 2224
+ 55 8780
= 8842 8843
imp 8841 8844
imp 541 8845
+ 5484 911
= 8847 8
+ 5577 2229
= 8849 418
imp 8848 8850
imp 541 8851
all 8852
+ 5495 927
= 8854 8
+ 5585 2235
= 8856 213
imp 8855 8857
imp 560 8858
all 8859
all 8860
spec 6197 884 6198
spec 8861 54 8862
spec 8853 8769 8863
spec 8846 20 8864
mp 541 8865 609
+ 3092 883
= 8867 8768
+ 3112 895
= 8869 8779
+ 5427 1057
+ 55 8779
= 8871 8872
imp 8870 8873
imp 381 8874
+ 3439 910
= 8876 8
+ 5612 1065
= 8878 418
imp 8877 8879
imp 381 8880
all 8881
+ 3451 926
= 8883 8
+ 5618 1074
= 8885 213
imp 8884 8886
imp 423 8887
all 8888
all 8889
spec 5632 883 5633
spec 8890 54 8891
spec 8882 8768 8892
spec 8875 96 8893
mp 381 8894 490
+ 3300 1100
+ 55 359
= 8896 8897
imp 1099 8898
imp 381 8899
= 8896 418
imp 1105 8901
imp 381 8902
all 8903
= 8896 213
imp 1105 8905
imp 423 8906
all 8907
all 8908
spec 3626 54 3627
spec 8909 54 8910
spec 8904 359 8911
spec 8900 111 8912
mp 381 8913 490
mp 1099 8914 1138
mp 8868 8895 8915
mp 8839 8866 8916
mp 8810 8837 8917
mp 8777 8808 8918
= 8715 5646
imp 2496 8920
imp 6208 8921
= 8728 11
imp 1148 8923
imp 6212 8924
all 8925
spec 6224 130 6225
spec 8926 5324 8927
spec 8922 2285 8928
mp 6207 8929 6394
mp 2492 8930 2796
subst 8774 8775 8772 8919 8931
refl 8758
law 8933
subst 8773 8758 8772 8932 8934
+ 6111 1175
+ 6110 1174
= 8937 8771
+ 6119 1181
= 8939 8782
+ 6122 1185
= 8941 8785
imp 8940 8942
imp 659 8943
+ 6411 1191
= 8945 8
+ 6414 1195
= 8947 667
imp 8946 8948
imp 659 8949
all 8950
+ 6421 1202
= 8952 8
+ 6424 1206
= 8954 213
imp 8953 8955
imp 672 8956
all 8957
all 8958
spec 6442 1174 6443
spec 8959 1 8960
spec 8951 8771 8961
spec 8944 0 8962
mp 659 8963 701
+ 6109 885
= 8965 8770
+ 6118 897
= 8967 8781
+ 6151 1235
= 8969 8814
imp 8968 8970
imp 659 8971
+ 6410 912
= 8973 8
+ 6459 1243
= 8975 667
imp 8974 8976
imp 659 8977
all 8978
+ 6420 928
= 8980 8
+ 6467 1252
= 8982 213
imp 8981 8983
imp 672 8984
all 8985
all 8986
spec 6483 885 6484
spec 8987 1 8988
spec 8979 8770 8989
spec 8972 8 8990
mp 659 8991 701
+ 6176 1012
= 8993 8843
imp 8841 8994
imp 381 8995
+ 6494 1020
= 8997 418
imp 8848 8998
imp 381 8999
all 9000
+ 6500 1029
= 9002 213
imp 8855 9003
imp 423 9004
all 9005
all 9006
spec 6514 884 6515
spec 9007 54 9008
spec 9001 8769 9009
spec 8996 20 9010
mp 381 9011 490
mp 8839 9012 8916
mp 8966 8992 9013
mp 8938 8964 9014
= 8759 6111
= 8708 6525
= 8766 6527
imp 1385 9018
imp 9017 9019
= 8726 8
+ 8726 54
= 9022 11
imp 1385 9023
imp 9021 9024
all 9025
= 8745 8
+ 8745 20
= 9028 11
imp 183 9029
imp 9027 9030
all 9031
all 9032
spec 190 8759 232
spec 9033 54 9034
spec 9026 6111 9035
spec 9020 1175 9036
= 8708 0
+ 54 4133
+ 54 4147
= 9040 0
= 4133 6554
= 4147 0
= 9040 1366
imp 9043 9044
imp 1365 9045
= 8725 0
+ 54 8725
= 9048 11
imp 9047 9049
imp 1370 9050
all 9051
spec 1379 4133 1380
spec 9052 1175 9053
spec 9046 6554 9054
mp 1363 9055 1438
+ 370 4353
+ 51 9057
+ 9058 3103
+ 9057 3102
= 9060 6553
+ 195 4359
+ 9062 3110
= 9063 6559
+ 51 9062
+ 9065 3117
= 9066 6562
imp 9064 9067
imp 659 9068
+ 371 4368
+ 9070 3126
= 9071 8
+ 51 9070
+ 9073 3129
= 9074 667
imp 9072 9075
imp 659 9076
all 9077
+ 358 4378
+ 9079 3138
= 9080 8
+ 51 9079
+ 9082 3141
= 9083 213
imp 9081 9084
imp 672 9085
all 9086
all 9087
+ 424 5844
+ 383 9089
+ 9090 96
= 9091 8
+ 51 9090
+ 9093 455
= 9094 213
imp 9092 9095
imp 672 9096
all 9097
all 9098
all 9099
spec 694 9057 695
spec 9100 3102 9101
spec 9088 1 9102
spec 9078 6553 9103
spec 9069 0 9104
mp 659 9105 701
+ 4353 3101
= 9107 6552
+ 4359 3109
= 9109 6558
+ 51 4359
+ 9111 3173
= 9112 6597
imp 9110 9113
imp 659 9114
+ 4368 3125
= 9116 8
+ 51 4368
+ 9118 3181
= 9119 667
imp 9117 9120
imp 659 9121
all 9122
+ 4378 3137
= 9124 8
+ 51 4378
+ 9126 3189
= 9127 213
imp 9125 9128
imp 672 9129
all 9130
all 9131
+ 9089 96
= 9133 8
+ 51 9089
+ 9135 455
= 9136 213
imp 9134 9137
imp 672 9138
all 9139
all 9140
all 9141
spec 694 4353 695
spec 9142 3101 9143
spec 9132 1 9144
spec 9123 6552 9145
spec 9115 8 9146
mp 659 9147 701
+ 4425 3216
= 9149 6624
imp 5905 9150
imp 381 9151
+ 4430 3224
= 9153 418
imp 5911 9154
imp 381 9155
all 9156
+ 4436 3232
= 9158 213
imp 5918 9159
imp 423 9160
all 9161
all 9162
+ 55 5844
+ 9164 455
= 9165 213
imp 5926 9166
imp 423 9167
all 9168
all 9169
all 9170
spec 471 1524 484
spec 9171 3100 9172
spec 9163 54 9173
spec 9157 5671 9174
spec 9152 20 9175
mp 381 9176 490
mp 5903 9177 5970
mp 9108 9148 9178
mp 9061 9106 9179
= 303 9058
+ 370 9062
= 327 9182
+ 9182 0
= 4147 9184
imp 1670 9185
imp 9183 9186
= 5260 8
= 8725 11
imp 4026 9189
imp 9188 9190
all 9191
= 5278 8
+ 5278 20
= 9194 11
imp 183 9195
imp 9193 9196
all 9197
all 9198
spec 190 303 232
spec 9199 111 9200
spec 9192 9058 9201
spec 9187 3103 9202
= 327 0
+ 376 1527
+ 375 1526
= 9206 9057
+ 391 1533
= 9208 9062
+ 397 1536
= 9210 9065
imp 9209 9211
imp 659 9212
+ 412 1543
= 9214 8
+ 416 1546
= 9216 667
imp 9215 9217
imp 659 9218
all 9219
+ 434 1554
= 9221 8
+ 438 1557
= 9223 213
imp 9222 9224
imp 672 9225
all 9226
all 9227
spec 3878 1526 3879
spec 9228 1 9229
spec 9220 9057 9230
spec 9213 0 9231
mp 659 9232 701
+ 497 1573
= 9234 9111
imp 4518 9235
imp 659 9236
+ 506 1580
= 9238 667
imp 4525 9239
imp 659 9240
all 9241
+ 515 1588
= 9243 213
imp 4533 9244
imp 672 9245
all 9246
all 9247
spec 3917 1525 3918
spec 9248 1 9249
spec 9242 4353 9250
spec 9237 8 9251
mp 659 9252 701
mp 4516 9253 4612
mp 9207 9233 9254
= 327 4021
imp 719 9256
imp 4020 9257
= 5260 11
imp 1670 9259
imp 4025 9260
all 9261
spec 4037 96 4038
spec 9262 376 9263
spec 9258 1527 9264
mp 709 9265 1836
mp 1666 9266 1743
subst 9204 9205 9058 9255 9267
mp 9181 9203 9268
mp 3331 9269 3423
subst 9043 9059 6554 9180 9270
mp 9042 9056 9271
subst 9041 6555 6111 6649 9272
spec 193 4133 232
subst 9038 9039 6111 9273 9274
mp 9016 9037 9275
mp 1363 9276 1438
subst 8767 8936 8772 9015 9277
subst 8767 8772 8758 8935 9278
mp 8764 8765 9279
intro 9280
mp 8724 8762 9281
= 6843 327
imp 9283 83
all 9284
imp 9285 83
= 6848 5260
imp 9287 83
all 9288
imp 9289 83
+ 5260 8
= 8733 9291
imp 9292 83
all 9293
imp 9294 83
imp 3021 9295
imp 9290 9296
= 6860 5278
imp 9298 83
all 9299
imp 9300 83
+ 5278 8
= 6865 9302
imp 9303 83
all 9304
imp 9305 83
imp 92 9306
imp 9301 9307
all 9308
spec 6889 303 6890
spec 9309 130 9310
spec 9297 111 9311
= 6848 4061
imp 9313 83
all 9314
imp 9315 83
imp 4796 9316
imp 8664 9317
spec 8681 111 8682
spec 9318 96 9319
mp 229 9320 232
mp 243 9321 232
mp 9286 9312 9322
mp 251 9323 232
mp 8720 9282 9324
mp 8713 8714 9325
intro 9326
mp 261 3029 9327
mp 257 232 9328
mp 258 8707 9329
intro 9330
mp 245 9331 6037
intro 9332
mp 243 9333 6040
mp 166 232 9334
intro 9335
+ 2925 20
s 9337
+ 9338 0
= 9339 9337
imp 9340 83
all 9341
imp 9342 83
+ 303 0
+ 9344 8
spec 143 9345 232
= 7855 9337
imp 9347 83
all 9348
imp 9349 83
= 9339 7854
imp 9351 83
all 9352
imp 9353 83
+ 5260 20
+ 9355 96
s 9356
+ 9357 0
= 9358 7871
imp 9359 83
all 9360
imp 9361 83
= 9358 8
imp 9363 83
all 9364
imp 9365 83
imp 7880 9366
imp 9362 9367
+ 5278 96
+ 9369 111
s 9370
+ 9371 0
= 9372 20
imp 9373 83
all 9374
imp 9375 83
= 9372 8
imp 9377 83
all 9378
imp 9379 83
imp 92 9380
imp 9376 9381
all 9382
s 9345
spec 109 9384 232
spec 9383 7905 9385
spec 9368 9345 9386
+ 9384 54
= 9388 7905
spec 9352 54 232
+ 9338 54
= 9391 0
= 9384 2001
= 9338 4326
= 9391 4328
imp 1385 9395
imp 9394 9396
= 9357 8
+ 9357 54
= 9399 11
imp 1385 9400
imp 9398 9401
all 9402
= 9371 8
+ 9371 20
= 9405 11
imp 183 9406
imp 9404 9407
all 9408
all 9409
spec 190 9384 232
spec 9410 54 9411
spec 9403 2001 9412
spec 9397 1175 9413
= 9338 0
+ 54 9345
+ 54 9337
= 9417 0
= 9345 4355
= 9337 0
= 9417 1366
imp 9420 9421
imp 1365 9422
= 9356 0
+ 54 9356
= 9425 11
imp 9424 9426
imp 1370 9427
all 9428
spec 1379 9345 1380
spec 9429 1175 9430
spec 9423 4355 9431
mp 1363 9432 1438
+ 55 9057
+ 9434 1177
+ 9057 1176
= 9436 4354
+ 9062 1182
= 9438 4360
+ 55 9062
+ 9440 1186
= 9441 4363
imp 9439 9442
imp 381 9443
+ 9070 1192
= 9445 8
+ 55 9070
+ 9447 1196
= 9448 418
imp 9446 9449
imp 381 9450
all 9451
+ 9079 1203
= 9453 8
+ 55 9079
+ 9455 1207
= 9456 213
imp 9454 9457
imp 423 9458
all 9459
all 9460
+ 55 9090
+ 9462 455
= 9463 213
imp 9092 9464
imp 423 9465
all 9466
all 9467
all 9468
spec 471 9057 484
spec 9469 1176 9470
spec 9461 54 9471
spec 9452 4354 9472
spec 9444 0 9473
mp 381 9474 490
+ 4353 740
= 9476 4353
+ 4359 746
= 9478 4359
+ 9111 1236
= 9480 4398
imp 9479 9481
imp 541 9482
+ 4368 756
= 9484 8
+ 9118 1244
= 9486 418
imp 9485 9487
imp 541 9488
all 9489
+ 4378 767
= 9491 8
+ 9126 1253
= 9493 213
imp 9492 9494
imp 560 9495
all 9496
all 9497
+ 9135 574
= 9499 213
imp 9134 9500
imp 560 9501
all 9502
all 9503
all 9504
spec 590 4353 603
spec 9505 740 9506
spec 9498 54 9507
spec 9490 4353 9508
spec 9483 8 9509
mp 541 9510 609
+ 1524 373
= 9512 1524
+ 1531 389
= 9514 1531
+ 4425 824
= 9516 4425
imp 9515 9517
imp 381 9518
+ 1541 410
= 9520 8
+ 4430 829
= 9522 418
imp 9521 9523
imp 381 9524
all 9525
+ 1552 432
= 9527 8
+ 4436 835
= 9529 213
imp 9528 9530
imp 423 9531
all 9532
all 9533
spec 9171 373 9172
spec 9534 54 9535
spec 9526 1524 9536
spec 9519 20 9537
mp 381 9538 490
+ 1639 616
= 9540 1639
imp 2635 9541
imp 381 9542
+ 1644 624
= 9544 418
imp 2641 9545
imp 381 9546
all 9547
+ 1650 633
= 9549 213
imp 2648 9550
imp 423 9551
all 9552
all 9553
spec 5963 372 5964
spec 9554 54 9555
spec 9548 372 9556
spec 9543 96 9557
mp 381 9558 490
mp 2633 9559 2679
mp 9513 9539 9560
mp 9477 9511 9561
mp 9437 9475 9562
= 9344 9434
+ 355 9062
= 2925 9565
+ 9565 0
= 9337 9567
imp 183 9568
imp 9566 9569
= 9355 8
= 9356 11
imp 713 9572
imp 9571 9573
all 9574
= 9369 8
+ 9369 20
= 9577 11
imp 183 9578
imp 9576 9579
all 9580
all 9581
spec 190 9344 232
spec 9582 8 9583
spec 9575 9434 9584
spec 9570 1177 9585
= 2925 0
+ 9058 742
+ 9057 741
= 9589 9057
+ 9062 747
= 9591 9062
+ 9065 751
= 9593 9440
imp 9592 9594
imp 541 9595
+ 9070 757
= 9597 8
+ 9073 761
= 9599 418
imp 9598 9600
imp 541 9601
all 9602
+ 9079 768
= 9604 8
+ 9082 772
= 9606 213
imp 9605 9607
imp 560 9608
all 9609
all 9610
+ 9093 574
= 9612 213
imp 9092 9613
imp 560 9614
all 9615
all 9616
all 9617
spec 590 9057 603
spec 9618 741 9619
spec 9611 54 9620
spec 9603 9057 9621
spec 9596 0 9622
mp 541 9623 609
+ 9111 797
= 9625 9111
imp 9479 9626
imp 659 9627
+ 9118 804
= 9629 667
imp 9485 9630
imp 659 9631
all 9632
+ 9126 812
= 9634 213
imp 9492 9635
imp 672 9636
all 9637
all 9638
spec 9142 740 9143
spec 9639 1 9640
spec 9633 4353 9641
spec 9628 8 9642
mp 659 9643 701
mp 9477 9644 9561
mp 9590 9624 9645
= 2925 9184
imp 88 9647
imp 9183 9648
= 9355 11
imp 183 9650
imp 9188 9651
all 9652
spec 9199 0 9200
spec 9653 9058 9654
spec 9649 742 9655
mp 9181 9656 9268
mp 858 9657 1783
subst 9587 9588 9434 9646 9658
mp 9564 9586 9659
mp 1362 9660 1516
subst 9420 9435 4355 9563 9661
mp 9419 9433 9662
subst 9418 4356 2001 4450 9663
spec 193 9345 232
subst 9415 9416 2001 9664 9665
mp 9393 9414 9666
mp 1363 9667 1438
subst 9392 4171 364 4324 9668
subst 9392 364 7905 8168 9669
mp 9389 9390 9670
intro 9671
mp 9354 9387 9672
= 8552 2925
imp 9674 83
all 9675
imp 9676 83
= 8557 9355
imp 9678 83
all 9679
imp 9680 83
+ 9355 8
= 7876 9682
imp 9683 83
all 9684
imp 9685 83
imp 92 9686
imp 9681 9687
= 8569 9369
imp 9689 83
all 9690
imp 9691 83
+ 9369 8
= 8574 9693
imp 9694 83
all 9695
imp 9696 83
imp 92 9697
imp 9692 9698
all 9699
spec 8599 9344 8600
spec 9700 0 9701
spec 9688 8 9702
= 2971 327
imp 9704 83
all 9705
imp 9706 83
= 8612 5260
imp 9708 83
all 9709
imp 9710 83
= 8557 9291
imp 9712 83
all 9713
imp 9714 83
imp 3021 9715
imp 9711 9716
= 8624 5278
imp 9718 83
all 9719
imp 9720 83
= 8629 9302
imp 9722 83
all 9723
imp 9724 83
imp 92 9725
imp 9721 9726
all 9727
spec 8652 303 8653
spec 9728 130 9729
spec 9717 0 9730
= 28 111
imp 9732 83
all 9733
imp 9734 83
spec 8670 96 8683
mp 229 9736 232
spec 8686 96 8687
mp 237 9738 232
mp 9735 9737 9739
mp 9707 9731 9740
mp 8607 9741 8699
mp 9677 9703 9742
mp 158 9743 232
mp 9350 9673 9744
mp 9343 9346 9745
intro 9746
mp 7837 7839 9747
intro 9748
mp 258 9749 4107
intro 9750
mp 257 9751 4110
mp 166 232 9752
intro 9753
+ 1160 96
+ 9755 8
+ 9756 0
= 9757 9337
imp 9758 83
all 9759
imp 9760 83
= 9339 9756
imp 9762 83
all 9763
imp 9764 83
+ 7869 111
+ 9766 20
= 9358 9767
imp 9768 83
all 9769
imp 9770 83
+ 9767 0
= 9772 8
imp 9773 83
all 9774
imp 9775 83
imp 9776 9366
imp 9771 9777
+ 7903 20
+ 9779 0
spec 9383 9780 9385
spec 9778 9345 9781
+ 9384 1
= 9783 9780
spec 9763 1 232
+ 9338 1
= 9786 0
= 0 9756
= 9756 0
+ 51 2000
+ 9790 742
+ 51 2006
+ 9792 751
= 9793 2009
imp 7350 9794
imp 541 9795
+ 51 2015
+ 9797 761
= 9798 418
imp 7356 9799
imp 541 9800
all 9801
+ 51 2025
+ 9803 772
= 9804 213
imp 7363 9805
imp 560 9806
all 9807
all 9808
+ 51 4197
+ 9810 574
= 9811 213
imp 4199 9812
imp 560 9813
all 9814
all 9815
all 9816
spec 590 2000 603
spec 9817 741 9818
spec 9809 54 9819
spec 9802 2000 9820
spec 9796 0 9821
mp 541 9822 609
mp 7348 9823 7424
= 9779 9790
+ 370 2006
= 9755 9826
+ 9826 0
= 9756 9828
imp 88 9829
imp 9827 9830
= 9766 8
= 9767 11
imp 183 9833
imp 9832 9834
all 9835
+ 7964 203
= 9837 8
+ 9837 20
= 9839 11
imp 183 9840
imp 9838 9841
all 9842
all 9843
spec 190 9779 232
spec 9844 0 9845
spec 9836 9790 9846
spec 9831 742 9847
= 9755 0
+ 7156 376
+ 7162 397
= 9851 9792
imp 6989 9852
imp 659 9853
+ 7169 416
= 9855 667
imp 6997 9856
imp 659 9857
all 9858
+ 7177 438
= 9860 213
imp 7006 9861
imp 672 9862
all 9863
all 9864
spec 8008 375 8009
spec 9865 1 9866
spec 9859 2000 9867
spec 9854 0 9868
mp 659 9869 701
mp 6986 9870 7129
= 9755 7252
imp 713 9872
imp 8067 9873
= 9766 11
imp 719 9875
imp 8071 9876
all 9877
spec 8082 20 8083
spec 9878 7156 9879
spec 9874 376 9880
mp 8066 9881 8159
mp 709 9882 1836
subst 9849 9850 9790 9871 9883
mp 9825 9848 9884
mp 858 9885 1783
subst 9789 9791 2001 9824 9886
refl 9780
law 9888
subst 9788 9780 2001 9887 9889
= 9786 4328
imp 1973 9891
imp 9394 9892
+ 9357 1
= 9894 11
imp 1973 9895
imp 9398 9896
all 9897
spec 9410 1 9411
spec 9898 2001 9899
spec 9893 1842 9900
mp 9393 9901 9666
mp 1969 9902 2838
subst 9787 7346 2001 7425 9903
subst 9787 2001 9780 9890 9904
mp 9784 9785 9905
intro 9906
mp 9765 9782 9907
+ 9755 0
= 9909 2925
imp 9910 83
all 9911
imp 9912 83
+ 9766 0
= 9914 9355
imp 9915 83
all 9916
imp 9917 83
= 9772 9682
imp 9919 83
all 9920
imp 9921 83
imp 92 9922
imp 9918 9923
+ 9837 0
= 9925 9369
imp 9926 83
all 9927
imp 9928 83
+ 9839 0
= 9930 9693
imp 9931 83
all 9932
imp 9933 83
imp 92 9934
imp 9929 9935
all 9936
+ 8583 202
+ 9938 0
= 9939 96
imp 9940 83
all 9941
imp 9942 83
+ 9938 20
+ 9944 0
= 9945 119
imp 9946 83
all 9947
imp 9948 83
imp 92 9949
imp 9943 9950
all 9951
all 9952
spec 128 9779 232
spec 9953 9344 9954
spec 9937 0 9955
spec 9924 8 9956
= 9914 9291
imp 9958 83
all 9959
imp 9960 83
imp 270 9961
imp 9711 9962
spec 9728 20 9729
spec 9963 0 9964
mp 9707 9965 9740
imp 713 270
spec 94 20 232
spec 9967 0 9968
subst 8695 0 20 232 8697
mp 183 9969 9970
mp 105 9966 9971
mp 9913 9957 9972
mp 158 9973 232
mp 9761 9908 9974
mp 9343 9346 9975
intro 9976
mp 7837 7839 9977
intro 9978
mp 252 9979 5244
mp 166 232 9980
intro 9981
mp 261 9754 9982
intro 9983
dne 9984
intro 9985
mp 237 9986 7792
mp 166 232 9987
intro 9988
mp 260 9336 9989
intro 9990
dne 9991
intro 9992
mp 259 9993 7807
intro 9994
mp 253 9995 7815
intro 9996
mp 246 9997 7825
intro 9998
mp 238 9999 7833
intro 10000
mp 230 7836 10001
intro 10002
intro 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
gen 10009
intro 10010
* 425 8
+ 10012 203
* 202 8
+ 10014 111
+ 10013 10015
= 10016 0
* 204 0
+ 10018 206
* 7613 8
+ 10020 7581
= 10021 0
+ 70 206
* 96 8
+ 10024 7581
+ 10024 0
= 10025 10026
refl 10023
law 10028
subst 10027 206 8 232 10029
+ 64 7581
= 10021 10031
refl 10019
law 10033
subst 10032 204 20 232 10034
subst 10022 10023 213 10030 10035
* 0 203
* 0 202
+ 10038 327
+ 10037 10039
= 0 10021
+ 10037 10038
+ 10042 327
* 8 202
* 8 425
+ 10044 10045
+ 10046 0
+ 10045 0
+ 10044 10048
= 10047 10049
* 20 425
+ 10051 8
+ 10052 0
+ 10051 11
= 10053 10054
all 10055
spec 26 10037 232
spec 10056 10038 10057
spec 10050 327 10058
+ 10042 206
+ 10046 7581
= 10061 10047
+ 0 203
= 239 10063
spec 18 111 232
spec 10064 96 10065
refl 10060
law 10067
subst 10062 206 327 10066 10068
+ 0 7581
= 10021 10070
= 10020 0
* 5278 0
* 5297 8
= 10074 0
+ 210 208
+ 10014 10012
= 10077 0
+ 10037 208
+ 10044 10012
+ 10044 0
= 10080 10081
* 425 0
* 0 425
= 10083 10084
spec 66 202 232
spec 10085 0 10086
refl 10079
law 10088
subst 10082 208 10038 10087 10089
+ 0 10012
= 10077 10091
= 208 10038
spec 66 203 232
spec 10093 0 10094
refl 10076
law 10096
subst 10092 210 10037 10095 10097
subst 10078 10079 10042 10090 10098
* 5297 0
+ 208 10083
= 10100 10101
* 5211 0
+ 10083 59
= 10103 10104
all 10105
spec 80 203 232
spec 10106 202 10107
spec 10102 0 10108
subst 10075 10076 10042 10099 10109
= 10020 64
+ 0 425
= 4068 10112
spec 18 202 232
spec 10113 203 10114
refl 10018
law 10116
subst 10111 204 5278 10115 10117
subst 10072 10073 10042 10110 10118
subst 10071 10018 10042 10119 10034
subst 10022 10060 10043 10069 10120
subst 10022 10043 10040 10059 10121
subst 10041 10019 10040 10122 10034
+ 10038 111
+ 10037 96
+ 10124 10125
+ 10045 203
+ 10044 111
+ 10127 10128
= 10129 0
+ 10037 327
+ 10038 10131
+ 10045 10081
= 10133 10049
* 20 446
+ 10135 11
+ 10135 0
+ 8 10137
= 10136 10138
all 10139
spec 37 10038 232
spec 10140 10037 10141
spec 10134 327 10142
+ 111 10125
+ 10038 10144
+ 203 10128
+ 10045 10146
= 10147 10048
= 10146 0
+ 10037 206
+ 10044 7581
= 10151 10081
refl 10150
law 10153
subst 10152 206 327 10066 10154
+ 203 10081
+ 10044 239
= 10156 10157
+ 202 11
+ 8 4056
= 10159 10160
all 10161
spec 37 111 232
spec 10162 10037 10163
spec 10158 96 10164
subst 10149 10150 10131 10155 10165
refl 10145
law 10167
subst 10148 10144 10131 10166 10168
+ 10127 0
+ 10045 239
= 10170 10171
+ 10135 8
+ 10173 0
= 10174 10136
all 10175
spec 26 10038 232
spec 10176 111 10177
spec 10172 10125 10178
subst 10130 10145 10132 10169 10179
subst 10130 10132 10040 10143 10180
+ 10124 211
+ 10127 10015
= 10183 10170
+ 0 111
= 10015 10185
refl 211
law 10187
subst 10186 210 10037 10095 10188
refl 10182
law 10190
subst 10184 211 10125 10189 10191
+ 0 10015
= 10016 10193
= 10013 10063
refl 209
law 10196
subst 10195 208 10038 10087 10197
refl 212
law 10199
subst 10194 209 10124 10198 10200
subst 10017 10182 10126 10192 10201
subst 10017 10126 10040 10181 10202
subst 10017 10040 10019 10123 10203
subst 10017 10019 213 10036 10204
intro 10205
intro 10206
gen 10207
gen 10208
gen 10209
gen 10210
gen 10211
gen 10212
gen 10213
mp 223 10011 10214
intro 10215
+ 371 8
= 0 10217
= 10217 0
spec 6 0 232
= 10217 16
refl 196
law 10222
subst 10221 195 1 1488 10223
subst 10219 5 0 10220 10224
subst 10218 196 0 10225 10223
subst 183 0 196 10226 232
intro 10227
gen 10228
gen 10229
gen 10230
mp 201 10216 10231
intro 10232
= 9 0
+ 0 54
spec 18 0 232
spec 17 54 10236
+ 8 54
= 0 10238
= 10238 0
s 2
s 1449
= 10242 147
refl 10241
law 10244
subst 10243 2 0 1755 10245
addS 0 1
law 10247
subst 10240 10241 147 10246 10248
refl 10235
law 10250
subst 10239 10235 147 10249 10251
subst 10234 10235 192 10237 10252
gen 10253
mp 194 10233 10254
intro 10255
= 206 0
= 303 28
refl 279
law 10259
subst 10258 20 0 232 10260
+ 0 96
= 206 10262
refl 184
law 10264
subst 10263 96 8 232 10265
subst 10257 279 11 10261 10266
intro 10267
intro 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 191 10256 10273
intro 10274
mp 7837 7839 232
mp 166 232 10276
intro 10277
dne 10278
intro 10279
gen 10280
gen 10281
mp 181 10275 10282
intro 10283
imp 8695 83
spec 169 0 232
spec 168 8 10286
imp 105 83
imp 10288 4779
spec 160 8 232
spec 10289 0 10290
mp 154 10291 232
mp 158 10287 10292
spec 8686 0 8687
subst 8695 0 8 232 8697
mp 88 10294 10295
mp 92 232 10296
intro 10297
mp 10285 10293 10298
intro 10299
gen 10300
gen 10301
mp 177 10284 10302
intro 10303
spec 152 0 232
mp 146 10305 232
spec 227 0 232
+ 224 8
= 10308 0
= 0 96
= 0 117
refl 119
law 10312
subst 10311 119 20 232 10313
refl 20
law 10315
subst 10310 20 119 10314 10316
= 10308 112
subst 252 8 147 232 3002
+ 54 10262
+ 96 147
+ 111 9
= 0 10322
= 10322 0
+ 96 192
+ 111 1171
= 10326 0
+ 54 97
+ 54 4061
= 10329 192
= 112 10185
spec 18 96 232
spec 10331 0 10332
refl 10328
law 10334
subst 10330 97 10262 10333 10335
+ 111 192
+ 54 112
= 10337 10338
+ 203 11
+ 8 239
= 10340 10341
all 10342
spec 37 96 232
spec 10343 54 10344
spec 10339 0 10345
subst 10327 10328 10320 10336 10346
= 10322 112
refl 10321
law 10349
subst 10348 147 192 10253 10350
subst 10324 10325 10320 10347 10351
subst 10323 10321 10320 10352 10350
+ 1115 0
+ 1522 8
= 10355 0
+ 1522 0
= 10357 10338
+ 1171 0
+ 54 11
= 10359 10360
all 10361
spec 26 54 232
spec 10362 96 10363
spec 10358 0 10364
subst 10356 10328 10320 10336 10365
= 10308 16
+ 96 54
spec 10331 54 10332
+ 111 54
= 0 10370
= 10370 0
s 1696
s 3374
= 10374 147
refl 10373
law 10376
subst 10375 1696 96 1698 10377
addS 96 1
law 10379
subst 10372 10373 244 10378 10380
refl 10368
law 10382
subst 10371 10368 244 10381 10383
subst 1148 10368 1115 10369 10384
refl 247
law 10386
subst 10367 244 1115 10385 10387
subst 10309 10354 10320 10366 10388
subst 10309 10320 10321 10353 10389
subst 10318 147 8 10319 10390
subst 10309 119 20 10317 10391
mp 2956 10307 10392
intro 10393
mp 229 232 10394
intro 10395
gen 10396
mp 150 10306 10397
intro 10398
dne 10399
mp 2959 232 10400
intro 10401
= 96 97
subst 8695 0 1 232 8697
= 0 1696
refl 1800
law 10406
subst 10405 1800 20 1802 10407
subst 10403 1 0 10404 10408
subst 713 28 8 232 10409
mp 40 232 10410
intro 10411
dne 10412
mp 2959 232 10413
intro 10414
mp 146 10402 10415
intro 10416
dne 10417
mp 2959 232 10418
intro 10419
gen 10420
mp 91 232 10421
intro 10422
dne 10423
intro 10424
intro 10425
gen 10426
gen 10427
mp 170 10304 10428
intro 10429
= 11 130
imp 10431 83
all 10432
imp 10433 83
imp 178 10434
all 10435
imp 160 10436
all 10437
imp 86 83
= 11 1
imp 10440 83
all 10441
imp 10442 83
imp 10439 10443
all 10444
ind 160
spec 86 0 232
mp 86 232 10447
intro 10448
dne 10449
intro 10450
gen 10451
mp 10445 10446 10452
= 28 244
imp 10454 83
all 10455
imp 10456 83
= 11 224
imp 10458 83
all 10459
imp 10460 83
spec 137 0 232
spec 136 20 10462
imp 271 3026
spec 10464 0 232
= 225 9
imp 10466 83
all 10467
imp 10468 83
imp 270 10469
spec 137 20 232
spec 10470 0 10471
mp 105 10472 232
subst 3021 147 8 10319 10473
mp 2959 232 10474
intro 10475
mp 10288 10465 10476
mp 4779 10463 10477
subst 10461 147 8 10319 10478
mp 10457 232 10479
intro 10480
gen 10481
mp 150 10306 10482
intro 10483
dne 10484
mp 10434 232 10485
intro 10486
spec 86 9 232
subst 2901 1 0 10404 10488
mp 10434 232 10489
intro 10490
mp 146 10487 10491
intro 10492
dne 10493
intro 10494
gen 10495
intro 10496
gen 10497
mp 10438 10453 10498
mp 161 10430 10499
intro 10500
= 147 1
imp 10502 83
= 9 147
imp 10504 83
all 10505
imp 10506 83
imp 10503 10507
imp 152 10508
all 10509
imp 2827 83
= 1 147
imp 10512 83
all 10513
imp 10514 83
imp 10511 10515
ind 152
mp 2827 232 2833
intro 10518
dne 10519
intro 10520
mp 10516 10517 10521
= 147 147
spec 10505 0 232
refl 147
law 10525
mp 10523 10524 10526
intro 10527
intro 10528
intro 10529
gen 10530
mp 10510 10522 10531
mp 153 10501 10532
intro 10533
nz 0
law 10535
+ 8 147
= 10537 1449
+ 0 9
= 10539 2
= 9 1
imp 10540 10541
+ 0 130
= 10543 16
= 130 8
imp 10544 10545
all 10546
spec 49 147 232
spec 10547 1 10548
spec 10542 8 10549
+ 20 9
= 10551 0
+ 130 8
= 10553 0
= 0 1800
refl 1449
law 10556
subst 10555 1449 8 1451 10557
subst 10554 8 1449 10558 232
+ 54 16
= 0 10553
+ 1172 8
= 10562 0
+ 54 21
= 10564 192
= 28 45
spec 18 8 232
spec 10566 0 10567
refl 10360
law 10569
subst 10565 11 16 10568 10570
+ 1172 0
+ 54 28
= 10572 10573
spec 10362 8 10363
spec 10574 0 10575
subst 10563 10360 10560 10571 10576
= 10553 16
spec 10566 54 10567
+ 20 54
= 0 10580
= 10580 0
s 1800
= 10583 147
refl 10242
law 10585
subst 10584 1449 8 1451 10586
addS 8 1
law 10588
subst 10582 10242 9 10587 10589
refl 10238
law 10591
subst 10581 10238 9 10590 10592
subst 1170 10238 1171 10579 10593
refl 10
law 10595
subst 10578 9 1171 10594 10596
subst 10554 10359 10560 10577 10597
subst 10561 10 10560 10598 10596
+ 8 192
+ 20 1171
= 10601 0
+ 20 192
= 10603 10573
+ 96 11
+ 8 97
= 10605 10606
all 10607
spec 37 8 232
spec 10608 54 10609
spec 10604 0 10610
subst 10602 10360 10560 10571 10611
= 10551 28
refl 10537
law 10614
subst 10613 147 192 10253 10615
subst 10552 10600 10560 10612 10616
subst 10552 10560 10 10599 10617
subst 10552 10 1449 10559 10618
mp 10538 10550 10619
mp 10502 10536 10620
mp 83 232 10621
intro 10622
gen 10623
mp 141 232 10624
intro 10625
dne 10626
intro 10627
gen 10628
mp 144 10534 10629
intro 10630
= 247 130
imp 10632 83
all 10633
imp 10634 83
spec 10633 0 232
= 7903 147
= 0 119
refl 28
law 10639
subst 10638 28 8 232 10640
subst 252 8 28 10641 3002
= 7903 0
+ 54 45
s 28
s 119
= 0 10646
= 10646 0
+ 45 54
+ 8 96
+ 10650 54
= 10651 0
+ 0 1172
= 10600 10360
spec 37 0 232
spec 36 54 10655
spec 10654 20 10656
+ 0 10580
+ 8 10368
= 10659 11
= 97 10262
spec 18 20 232
spec 10661 54 10662
refl 10658
law 10664
subst 10660 10580 1172 10663 10665
+ 10650 0
= 10667 10606
spec 26 0 232
spec 25 20 10669
spec 10668 54 10670
subst 10652 10658 10653 10666 10671
subst 10652 10653 10644 10657 10672
s 45
= 0 10651
+ 45 1
s 10676
+ 10650 1
s 10678
= 10679 147
add0 45
law 10681
refl 10677
law 10683
subst 10680 10676 45 10682 10684
addS 45 1
law 10686
subst 10652 10677 10674 10685 10687
refl 10649
law 10689
subst 10675 10649 10674 10688 10690
= 10646 147
spec 10661 0 10662
refl 10645
law 10694
subst 10692 28 45 10693 10695
subst 10648 10674 10649 10691 10696
subst 10648 10649 10644 10673 10697
subst 10647 10645 10644 10698 10695
+ 1115 8
= 10700 0
+ 54 119
= 10702 192
refl 10573
law 10704
subst 10703 28 45 10693 10705
= 10354 10328
spec 10362 20 10363
spec 10707 0 10708
subst 10701 10573 10644 10706 10709
= 7903 16
= 0 10368
= 10368 0
= 10373 147
refl 10583
law 10715
subst 10714 1800 20 1802 10716
addS 20 1
law 10718
subst 10713 10583 130 10717 10719
refl 10580
law 10721
subst 10712 10580 130 10720 10722
subst 2496 10580 1172 10663 10723
refl 131
law 10725
subst 10711 130 1172 10724 10726
subst 10643 10572 10644 10710 10727
subst 10643 10644 10645 10699 10728
subst 10637 28 8 10642 10729
mp 132 10636 10730
intro 10731
mp 10635 232 10732
intro 10733
gen 10734
mp 91 232 10735
intro 10736
dne 10737
intro 10738
gen 10739
gen 10740
mp 138 10631 10741
intro 10742
+ 4805 0
= 10744 117
imp 10745 83
all 10746
imp 10747 83
+ 4823 0
= 10749 4805
imp 10750 83
all 10751
imp 10752 83
+ 4805 11
= 10754 117
spec 10751 11 232
+ 4823 21
= 10757 10262
= 0 203
= 0 5983
refl 4074
law 10761
subst 10760 4074 111 232 10762
refl 111
law 10764
subst 10759 111 4074 10763 10765
+ 5983 0
= 10757 10767
= 0 4061
refl 97
law 10770
subst 10769 97 20 232 10771
subst 10310 20 97 10772 10316
= 10757 0
+ 8 3030
+ 0 10775
+ 4074 97
+ 5983 4061
= 0 10778
= 10778 0
+ 8 203
+ 10781 10262
+ 20 202
+ 8 111
+ 10783 10784
= 10785 0
+ 0 3030
+ 8 10787
spec 10608 0 10609
spec 35 3030 10789
+ 203 10262
+ 8 10791
+ 202 10784
+ 20 10793
= 10794 28
= 10793 0
+ 0 4805
+ 8 4823
= 10798 11
+ 0 202
= 4056 10800
spec 18 203 232
spec 10801 96 10802
refl 10797
law 10804
subst 10799 4805 3030 10803 10805
+ 425 11
+ 8 4068
= 10807 10808
all 10809
spec 37 203 232
spec 10810 0 10811
spec 10161 96 10812
subst 10796 10797 10787 10806 10813
refl 10792
law 10815
subst 10795 10791 10787 10814 10816
+ 10783 0
+ 20 4056
= 10818 10819
+ 119 0
= 10821 10605
all 10822
spec 26 8 232
spec 10823 203 10824
spec 10820 10262 10825
subst 10786 10792 10788 10817 10826
subst 10786 10788 10776 10790 10827
+ 10781 97
+ 10783 4061
= 10830 10818
refl 10829
law 10832
subst 10831 97 10262 10333 10833
+ 0 4061
= 10778 10835
spec 10801 8 10802
refl 10777
law 10838
subst 10836 4074 10781 10837 10839
subst 10780 10829 10782 10834 10840
subst 10780 10782 10776 10828 10841
subst 10779 10777 10776 10842 10839
+ 3030 16
+ 3049 279
= 10845 0
+ 0 10781
+ 96 10847
+ 8 10783
+ 111 10849
= 10850 0
+ 96 10781
+ 0 10852
+ 111 10783
+ 8 10854
= 10855 11
+ 111 28
+ 20 112
= 10857 10858
spec 10343 8 10344
spec 10859 203 10860
refl 10853
law 10862
subst 10856 10852 10775 10861 10863
+ 111 11
+ 8 112
= 10865 10866
spec 10343 0 10344
spec 10867 10781 10868
subst 10851 10853 10776 10864 10869
+ 203 16
+ 96 10871
+ 202 279
+ 111 10873
= 10874 112
= 10873 0
+ 0 4074
+ 8 5983
= 10878 11
refl 10877
law 10880
subst 10879 4074 10781 10837 10881
spec 10161 8 10812
subst 10876 10877 10847 10882 10883
refl 10872
law 10885
subst 10875 10871 10847 10884 10886
+ 3049 0
+ 111 4056
= 10888 10889
+ 4074 0
= 10891 10340
all 10892
spec 26 96 232
spec 10893 203 10894
spec 10890 16 10895
subst 10846 10872 10848 10887 10896
subst 10846 10848 10776 10870 10897
+ 3030 11
+ 3049 21
= 10900 10888
refl 10899
law 10902
subst 10901 11 16 10568 10903
+ 0 21
= 10757 10905
refl 10754
law 10907
subst 10906 4805 3030 10803 10908
subst 10774 10899 10844 10904 10909
subst 10774 10844 10776 10898 10910
subst 10774 10776 10777 10843 10911
subst 10768 97 20 10773 10912
subst 10758 4074 111 10766 10913
mp 10755 10756 10914
intro 10915
mp 10753 232 10916
intro 10917
gen 10918
mp 100 232 10919
intro 10920
dne 10921
mp 10748 232 10922
intro 10923
gen 10924
mp 115 232 10925
intro 10926
dne 10927
intro 10928
intro 10929
gen 10930
gen 10931
gen 10932
gen 10933
mp 129 10743 10934
intro 10935
= 10865 20
spec 255 11 232
+ 203 21
= 10939 0
= 10939 16
= 0 111
= 0 4032
refl 4061
law 10944
subst 10943 4061 96 232 10945
refl 96
law 10947
subst 10942 96 4061 10946 10948
+ 0 10784
+ 4061 0
+ 4032 8
= 0 10952
= 10952 0
+ 10784 0
+ 20 203
+ 10956 8
= 10957 0
+ 8 10185
spec 35 111 10789
+ 20 4074
= 10961 28
spec 10064 0 10065
refl 10866
law 10964
subst 10962 112 10185 10963 10965
+ 10956 0
+ 20 239
= 10967 10968
spec 10823 111 10824
spec 10969 0 10970
subst 10958 10866 10959 10966 10971
subst 10958 10959 10950 10960 10972
= 10952 16
spec 10064 8 10065
refl 10951
law 10976
subst 10974 4061 10784 10975 10977
subst 10954 10955 10950 10973 10978
subst 10953 10951 10950 10979 10977
+ 111 16
+ 203 279
= 10982 0
+ 8 4032
= 10984 11
refl 10835
law 10986
subst 10985 4061 10784 10975 10987
spec 10162 0 10163
spec 10342 8 10989
subst 10983 10835 10950 10988 10990
= 10939 239
refl 10865
law 10993
subst 10992 11 16 10568 10994
subst 10940 10981 10950 10991 10995
subst 10940 10950 10951 10980 10996
subst 10941 4061 96 10949 10997
subst 10940 97 20 10773 10998
mp 10937 10938 10999
intro 11000
mp 257 232 11001
intro 11002
gen 11003
mp 100 232 11004
intro 11005
dne 11006
mp 7543 232 11007
intro 11008
gen 11009
mp 100 232 11010
intro 11011
dne 11012
intro 11013
intro 11014
gen 11015
gen 11016
gen 11017
mp 110 10936 11018
intro 11019
= 1449 0
spec 90 1 232
= 1800 0
subst 11023 8 0 232 1451
mp 11021 11022 11024
intro 11025
intro 11026
gen 11027
gen 11028
mp 95 11020 11029
intro 11030
spec 84 0 232
mp 6 11032 10220
intro 11033
gen 11034
mp 87 11031 11035
intro 11036
* 184 8
= 11038 0
* 0 21
* 8 184
= 11041 0
* 0 20
+ 11043 64
* 8 96
* 8 20
+ 11045 11046
= 11047 0
+ 70 64
+ 10024 11046
= 11050 10026
spec 66 0 232
spec 65 8 11052
refl 11049
law 11054
subst 11051 64 59 11053 11055
+ 0 11046
= 11047 11057
spec 65 20 11052
refl 11044
law 11060
subst 11058 11043 70 11059 11061
subst 11048 11049 77 11056 11062
* 8 97
+ 11045 59
= 11064 11065
spec 74 0 232
spec 73 20 11067
spec 11066 8 11068
subst 11042 11044 77 11063 11069
* 184 0
* 0 184
= 11071 11072
spec 66 21 232
spec 11073 0 11074
subst 11039 11040 77 11070 11075
gen 11076
gen 11077
gen 11078
mp 81 11037 11079
intro 11080
* 20 10537
* 20 147
+ 69 11083
= 11082 11084
imp 72 11085
all 11086
* 8 2
* 8 1
+ 59 11089
= 11088 11090
ind 72
* 20 1449
= 11093 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11097 11098
* 20 1
= 0 11100
mul0 8
law 11102
refl 11089
law 11104
subst 11101 11089 1 11103 11105
refl 11096
law 11107
subst 11099 1 11089 11106 11108
= 0 11097
add0 59
law 11111
subst 11110 11096 59 11112 11108
subst 11095 11096 11090 11109 11113
= 11093 70
refl 11088
law 11116
subst 11115 2 0 1755 11117
subst 11094 59 11090 11114 11118
mp 11091 11092 11119
* 96 10551
= 11121 0
* 20 12
s 21
* 96 11124
= 11125 0
+ 68 20
* 96 21
+ 11128 96
= 11129 0
+ 71 20
* 96 20
+ 11132 10024
+ 11133 96
= 11134 0
+ 70 20
+ 69 11136
+ 10024 96
+ 11132 11138
+ 11132 0
= 11139 11140
* 96 9
= 0 11142
mulS 20 0
law 11144
refl 11083
law 11146
subst 11143 11083 11136 11145 11147
refl 11137
law 11149
subst 11141 11136 11083 11148 11150
+ 11133 0
+ 11132 10026
= 11152 11153
* 111 96
+ 11155 8
+ 11156 0
+ 11155 11
= 11157 11158
all 11159
spec 26 69 232
spec 11160 70 11161
spec 11154 20 11162
subst 11135 11137 11084 11151 11163
= 11129 10262
refl 11127
law 11166
subst 11165 68 71 232 11167
subst 11130 11131 11084 11164 11168
mulS 20 11
law 11170
subst 11126 11127 11084 11169 11171
* 96 0
= 11121 11173
addS 8 0
law 11175
refl 11082
law 11177
subst 11174 10537 12 11176 11178
subst 11122 11123 11084 11172 11179
intro 11180
gen 11181
mp 11087 11120 11182
gen 11183
gen 11184
mp 75 11081 11185
intro 11186
* 8 147
* 147 8
= 11188 11189
imp 65 11190
all 11191
* 0 1
= 11193 51
ind 65
= 11089 0
= 0 370
refl 51
law 11198
subst 11197 51 1 1510 11199
mul0 0
law 11201
subst 11196 1 51 11200 11202
mp 11194 11195 11203
* 20 9
= 11205 0
+ 59 8
+ 69 20
= 11208 0
+ 64 8
* 9 20
= 0 11211
spec 62 0 232
spec 61 8 11213
refl 11189
law 11215
subst 11212 11189 11210 11214 11216
= 11208 45
refl 11207
law 11219
subst 11218 59 64 232 11220
subst 11209 11210 11189 11217 11221
mulS 8 0
law 11223
subst 11206 11207 11189 11222 11224
intro 11225
gen 11226
mp 11192 11204 11227
gen 11228
mp 67 11187 11229
intro 11230
* 9 147
+ 11188 147
= 11232 11233
imp 61 11234
all 11235
* 147 1
+ 11193 1
= 11237 11238
ind 61
* 9 1
= 11241 0
+ 11089 1
= 0 11243
add0 11193
law 11245
refl 11238
law 11247
subst 11244 11238 11193 11246 11248
= 0 11089
refl 11193
law 11251
subst 11250 11193 1 11202 11252
subst 1973 11193 11238 11249 11253
mul0 147
law 11255
subst 11242 1 11238 11254 11256
mp 11239 11240 11257
* 130 9
= 11259 0
+ 58 9
* 130 8
+ 11262 130
= 11263 0
+ 60 9
+ 69 8
+ 11266 130
= 11267 0
+ 60 8
s 11269
+ 11266 20
s 11271
= 11272 0
+ 11207 0
s 11274
+ 11208 8
s 11276
= 11277 0
+ 11207 147
+ 11208 9
= 11280 10539
= 0 11205
refl 11188
law 11283
subst 11282 11188 11207 11224 11284
refl 11279
law 11286
subst 11281 11207 11188 11285 11287
= 0 11280
addS 11207 0
law 11290
subst 11289 11279 11275 11291 11287
subst 11278 11279 11233 11288 11292
= 11272 147
+ 11266 0
+ 11098 8
= 11295 11296
+ 11132 8
+ 11298 0
+ 11140 8
= 11299 11300
all 11301
spec 32 59 232
spec 11302 0 11303
spec 11297 8 11304
refl 11270
law 11306
subst 11294 11269 11274 11305 11307
subst 11273 11275 11233 11293 11308
addS 60 8
law 11310
subst 11268 11270 11233 11309 11311
= 11263 10543
refl 11261
law 11314
subst 11313 58 60 232 11315
subst 11264 11265 11233 11312 11316
mulS 9 0
law 11318
subst 11260 11261 11233 11317 11319
intro 11320
gen 11321
mp 11236 11258 11322
gen 11323
mp 63 11231 11324
intro 11325
* 54 147
= 11327 147
imp 56 11328
all 11329
* 54 1
= 11331 1
ind 56
mul0 54
law 11334
mp 11332 11333 11335
* 54 9
= 11337 0
+ 355 54
= 11339 0
s 3298
+ 355 1
s 11342
= 11343 0
s 55
s 355
= 11346 147
refl 11345
law 11348
subst 11347 55 0 232 11349
= 11343 147
add0 55
law 11352
refl 11341
law 11354
subst 11351 3298 55 11353 11355
subst 11344 11345 147 11350 11356
addS 55 1
law 11358
subst 11340 11341 147 11357 11359
mulS 54 0
law 11361
subst 11338 3300 147 11360 11362
intro 11363
gen 11364
mp 11330 11336 11365
mp 57 11326 11366
intro 11367
* 1 147
= 11369 1
imp 52 11370
all 11371
* 1 1
= 11373 1
ind 52
mul0 1
law 11376
mp 11374 11375 11377
* 1 9
= 11379 0
+ 370 1
= 11381 0
add0 51
law 11383
subst 11382 51 1 232 11384
mulS 1 0
law 11386
subst 11380 661 1 11385 11387
intro 11388
gen 11389
mp 11372 11378 11390
mp 53 11368 11391
intro 11392
= 97 28
= 96 20
imp 11394 11395
= 112 11
imp 11397 4025
all 11398
spec 43 20 232
spec 11399 8 11400
spec 11396 0 11401
= 119 0
= 10650 0
spec 17 8 10236
subst 11404 16 11 11405 232
subst 11403 45 11 11406 10693
mp 39 11402 11407
intro 11408
gen 11409
gen 11410
gen 11411
mp 50 11393 11412
intro 11413
+ 20 147
= 11415 10537
imp 11416 40
imp 41 11417
all 11418
= 1449 2
imp 11420 88
ind 41
subst 11023 2 0 1755 232
subst 183 1449 0 11423 10558
intro 11424
mp 11421 11422 11425
= 10645 12
inj 28 11
law 11428
+ 96 9
= 11430 0
subst 11431 10537 12 11176 232
= 0 11430
addS 20 0
law 11434
refl 11415
law 11436
subst 11433 11415 10645 11435 11437
subst 10648 11415 12 11432 11438
mp 11427 11429 11439
mp 39 232 11440
intro 11441
intro 11442
gen 11443
mp 11419 11426 11444
gen 11445
gen 11446
mp 44 11414 11447
intro 11448
+ 96 21
= 11450 0
+ 184 8
= 11452 0
+ 279 0
+ 20 97
= 9344 11455
spec 10823 20 10824
spec 11456 0 11457
= 11452 16
spec 10661 8 10662
refl 22
law 11461
subst 11459 21 279 11460 11462
subst 11453 11454 34 11458 11463
= 0 11452
+ 184 0
+ 96 28
= 11466 11467
= 10951 10865
all 11469
spec 26 20 232
spec 11470 8 11471
spec 11468 0 11472
subst 11465 22 23 11473 11462
subst 11451 22 34 11464 11474
gen 11475
gen 11476
gen 11477
mp 38 11449 11478
intro 11479
+ 20 16
+ 119 20
= 0 11482
spec 11470 0 11471
spec 10822 8 11484
refl 29
law 11486
subst 11483 29 11481 11485 11487
= 11450 97
refl 23
law 11490
subst 11489 11 16 10568 11491
subst 11451 11481 29 11488 11492
subst 11453 23 29 11493 11473
gen 11494
gen 11495
gen 11496
mp 33 11480 11497
intro 11498
+ 21 147
+ 20 10537
= 11500 11501
imp 24 11502
all 11503
+ 11 1
+ 8 2
= 11505 11506
ind 24
+ 21 1
= 11509 0
= 21 28
= 0 1449
refl 2
law 11513
subst 11512 2 0 1755 11514
refl 11
law 11516
subst 11511 0 2 11515 11517
add0 11
law 11519
subst 11510 11 11506 11518 11520
mp 11507 11508 11521
+ 184 9
= 11523 0
s 22
s 11452
= 11526 0
s 23
s 11450
= 11529 0
+ 20 12
+ 96 11124
= 11532 97
= 0 10551
subst 11534 10537 12 11176 10615
refl 11531
law 11536
subst 11533 12 10537 11535 11537
= 0 11532
addS 20 11
law 11540
subst 11539 11531 11528 11541 11537
subst 11530 11531 11501 11538 11542
= 11526 147
refl 11525
law 11545
subst 11544 22 23 232 11546
subst 11527 11528 11501 11543 11547
addS 21 0
law 11549
subst 11524 11525 11501 11548 11550
intro 11551
gen 11552
mp 11504 11522 11553
gen 11554
gen 11555
mp 27 11499 11556
intro 11557
+ 147 8
= 10537 11559
imp 17 11560
all 11561
= 2 5
ind 17
= 0 1443
refl 5
law 11566
subst 11565 5 0 10220 11567
subst 11021 0 5 11568 1755
mp 11563 11564 11569
= 11124 0
s 16
+ 9 20
= 0 11573
spec 14 0 232
spec 13 8 11575
refl 11559
law 11577
subst 11574 11559 11572 11576 11578
= 11124 147
refl 12
law 11581
subst 11580 11 16 232 11582
subst 11571 11572 11559 11579 11583
subst 10552 12 11559 11584 11176
intro 11585
gen 11586
mp 11562 11570 11587
gen 11588
mp 19 11558 11589
intro 11590
+ 9 147
s 10537
= 11592 11593
imp 13 11594
all 11595
+ 147 1
= 11597 10241
ind 13
+ 9 1
= 11600 0
subst 10504 0 2 11515 10526
add0 147
law 11603
subst 11601 147 10241 11602 11604
mp 11598 11599 11605
+ 130 9
= 11607 0
s 10
s 10553
= 11610 0
s 12
s 11124
= 11613 147
refl 11612
law 11615
subst 11614 12 10537 11535 11616
= 11610 147
refl 11609
law 11619
subst 11618 10 12 232 11620
subst 11611 11612 11593 11617 11621
addS 9 0
law 11623
subst 11608 11609 11593 11622 11624
intro 11625
gen 11626
mp 11596 11606 11627
gen 11628
mp 15 11591 11629
intro 11630
+ 1 147
= 11632 147
imp 6 11633
all 11634
ind 6
mp 659 11636 1457
+ 1 9
= 11638 0
s 5
s 1443
= 11641 147
refl 11640
law 11643
subst 11642 5 0 232 11644
addS 1 0
law 11646
subst 11639 11640 147 11645 11647
intro 11648
gen 11649
mp 11635 11637 11650
mp 7 11631 11651
intro 11652
gen 1755
mp 4 11653 11654"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = (Nat.succ n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) :=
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
