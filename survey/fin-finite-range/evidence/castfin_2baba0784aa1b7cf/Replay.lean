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
  peanis_table% "v n0
= 0 0
all 1"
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
s 20
+ 111 0
= 112 9
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 10 8
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 0 1
imp 126 83
s 0
= 8 128
imp 129 83
all 130
imp 131 83
imp 127 132
all 133
imp 92 83
= 11 20
imp 136 83
all 137
imp 138 83
imp 135 139
all 140
all 141
imp 88 83
= 112 8
imp 144 83
all 145
imp 146 83
imp 143 147
imp 92 148
all 149
all 150
imp 139 88
imp 92 152
all 153
all 154
= 10 20
imp 156 83
all 157
imp 158 83
imp 135 159
all 160
all 161
imp 147 83
imp 163 139
all 164
all 165
= 96 8
= 20 0
+ 96 20
= 169 11
imp 168 170
imp 167 171
all 172
all 173
all 174
all 175
+ 54 0
= 128 177
all 178
* 1 20
+ 180 0
= 8 181
imp 88 182
all 183
all 184
all 185
v n6
v n5
+ 187 188
= 189 20
v n4
+ 191 96
= 192 8
* 187 0
+ 194 191
* 188 0
+ 196 96
+ 195 197
+ 70 8
= 198 199
imp 193 200
imp 190 201
all 202
all 203
all 204
all 205
all 206
all 207
all 208
= 11 8
imp 210 83
all 211
imp 212 83
hyp
spec 154 0 214
spec 153 0 215
spec 165 0 214
spec 164 0 217
spec 124 0 214
= 10 9
imp 220 83
all 221
imp 222 83
= 112 111
imp 224 83
all 225
imp 226 83
imp 147 147
imp 227 228
s 96
+ 230 0
= 231 20
imp 232 83
all 233
imp 234 83
= 231 8
imp 236 83
all 237
imp 238 83
imp 92 239
imp 235 240
all 241
spec 109 128 214
spec 242 128 243
spec 229 0 244
+ 128 1
= 246 128
spec 221 1 214
+ 9 1
= 249 0
+ 55 54
= 0 9
= 9 0
+ 54 8
= 254 0
+ 51 54
+ 55 1
+ 256 257
+ 54 1
= 259 54
+ 1 54
= 261 54
= 258 251
imp 260 263
imp 262 264
= 259 8
+ 55 8
= 258 267
imp 266 268
imp 262 269
all 270
= 261 20
= 258 199
imp 266 273
imp 272 274
all 275
all 276
+ 54 96
= 278 8
+ 55 96
+ 256 280
= 281 199
imp 279 282
imp 272 283
all 284
all 285
all 286
+ 51 191
+ 288 280
= 289 199
imp 193 290
imp 272 291
all 292
all 293
all 294
all 295
+ 1 188
= 297 20
+ 288 197
= 299 199
imp 193 300
imp 298 301
all 302
all 303
all 304
all 305
all 306
spec 208 1 214
spec 307 54 308
spec 296 54 309
spec 287 1 310
spec 277 54 311
spec 271 54 312
spec 265 0 313
spec 6 54 214
mp 262 314 315
spec 3 54 214
mp 260 316 317
= 0 257
= 54 256
* 1 8
+ 321 54
= 54 322
+ 322 0
= 254 324
imp 88 325
imp 323 326
= 54 8
+ 54 20
= 329 11
imp 168 330
imp 328 331
all 332
all 333
spec 175 54 214
spec 334 0 335
spec 333 256 336
spec 327 257 337
= 54 54
= 54 0
+ 321 0
= 54 341
imp 340 342
spec 185 0 214
spec 184 54 344
spec 343 54 345
refl 54
law 347
mp 339 346 348
mp 320 338 349
* 54 8
+ 351 1
= 0 352
= 352 0
add0 0
law 355
= 352 2
spec 56 0 214
refl 257
law 359
subst 357 55 0 358 360
subst 354 2 0 356 361
subst 353 257 0 362 360
mp 319 350 363
subst 255 258 251 318 364
spec 178 0 214
subst 253 177 251 365 366
refl 128
law 368
subst 252 128 251 367 369
+ 51 1
+ 251 371
= 372 251
imp 260 373
imp 260 374
= 372 267
imp 266 376
imp 260 377
all 378
= 259 20
= 372 199
imp 266 381
imp 380 382
all 383
all 384
+ 51 96
+ 251 386
= 387 199
imp 279 388
imp 380 389
all 390
all 391
all 392
+ 55 191
+ 394 386
= 395 199
imp 193 396
imp 380 397
all 398
all 399
all 400
all 401
+ 54 188
= 403 20
+ 394 197
= 405 199
imp 193 406
imp 404 407
all 408
all 409
all 410
all 411
all 412
spec 208 54 214
spec 413 1 414
spec 402 54 415
spec 393 1 416
spec 385 54 417
spec 379 54 418
spec 375 0 419
mp 260 420 317
mp 260 421 317
= 1 371
= 128 251
+ 351 54
= 9 425
= 1 0
+ 425 0
= 249 428
imp 427 429
imp 426 430
= 111 8
+ 111 1
= 433 11
imp 427 434
imp 432 435
all 436
= 230 8
+ 230 20
= 439 11
imp 168 440
imp 438 441
all 442
all 443
spec 175 128 214
spec 444 1 445
spec 437 251 446
spec 431 371 447
mp 424 448 367
= 1 1
= 1 341
imp 427 451
spec 184 1 344
spec 452 1 453
refl 1
law 455
mp 450 454 456
mp 423 449 457
subst 250 372 251 422 458
subst 250 251 128 370 459
mp 247 248 460
intro 461
mp 223 245 462
mp 123 463 214
mp 123 219 464
intro 465
mp 124 218 466
mp 213 216 467
mp 213 468 467
gen 469
intro 470
v n7
* 472 8
+ 473 188
* 187 8
+ 475 191
+ 474 476
= 477 0
* 189 0
+ 479 192
+ 472 187
* 481 8
+ 188 191
+ 482 483
= 484 0
+ 70 192
* 96 8
+ 487 483
+ 487 0
= 488 489
refl 486
law 491
subst 490 192 8 214 492
+ 64 483
= 484 494
refl 480
law 496
subst 495 189 20 214 497
subst 485 486 199 493 498
* 0 188
* 0 187
+ 96 191
+ 501 502
+ 500 503
= 0 484
+ 500 501
+ 506 502
* 8 187
* 8 472
+ 508 509
+ 510 0
+ 509 0
+ 508 512
= 511 513
* 20 472
+ 515 8
+ 516 0
+ 515 11
= 517 518
all 519
spec 26 500 214
spec 520 501 521
spec 514 502 522
+ 506 192
+ 510 483
= 525 511
+ 188 0
+ 0 188
= 527 528
spec 18 191 214
spec 529 96 530
refl 524
law 532
subst 526 192 502 531 533
+ 0 483
= 484 535
= 482 0
+ 188 187
* 538 0
+ 187 472
* 540 8
= 541 0
+ 196 194
+ 475 473
= 544 0
+ 500 194
+ 508 473
+ 508 0
= 547 548
* 472 0
* 0 472
= 550 551
spec 66 187 214
spec 552 0 553
refl 546
law 555
subst 549 194 501 554 556
+ 0 473
= 544 558
= 194 501
spec 66 188 214
spec 560 0 561
refl 543
law 563
subst 559 196 500 562 564
subst 545 546 506 557 565
* 540 0
+ 194 550
= 567 568
+ 472 8
* 570 0
+ 550 59
= 571 572
all 573
spec 80 188 214
spec 574 187 575
spec 569 0 576
subst 542 543 506 566 577
= 482 64
+ 472 0
+ 0 472
= 580 581
spec 18 187 214
spec 582 188 583
refl 479
law 585
subst 579 189 538 584 586
subst 537 539 506 578 587
subst 536 479 506 588 497
subst 485 524 507 534 589
subst 485 507 504 523 590
subst 505 480 504 591 497
+ 501 191
+ 500 96
+ 593 594
+ 509 188
+ 508 191
+ 596 597
= 598 0
+ 500 502
+ 501 600
+ 509 548
= 602 513
v n8
* 20 604
+ 605 11
+ 605 0
+ 8 607
= 606 608
all 609
spec 37 501 214
spec 610 500 611
spec 603 502 612
+ 191 594
+ 501 614
+ 188 597
+ 509 616
= 617 512
= 616 0
+ 500 192
+ 508 483
= 621 548
refl 620
law 623
subst 622 192 502 531 624
+ 188 548
+ 508 527
= 626 627
+ 187 11
+ 187 0
+ 8 630
= 629 631
all 632
spec 37 191 214
spec 633 500 634
spec 628 96 635
subst 619 620 600 625 636
refl 615
law 638
subst 618 614 600 637 639
+ 596 0
+ 509 527
= 641 642
+ 605 8
+ 644 0
= 645 606
all 646
spec 26 501 214
spec 647 191 648
spec 643 594 649
subst 599 615 601 640 650
subst 599 601 504 613 651
+ 593 197
+ 596 476
= 654 641
+ 0 191
= 476 656
refl 197
law 658
subst 657 196 500 562 659
refl 653
law 661
subst 655 197 594 660 662
+ 0 476
= 477 664
= 474 528
refl 195
law 667
subst 666 194 501 554 668
refl 198
law 670
subst 665 195 593 669 671
subst 478 653 595 663 672
subst 478 595 504 652 673
subst 478 504 480 592 674
subst 478 480 199 499 675
intro 676
intro 677
gen 678
gen 679
gen 680
gen 681
gen 682
gen 683
gen 684
mp 209 471 685
intro 686
* 1 96
+ 688 8
= 0 689
= 689 0
spec 6 0 214
= 689 16
spec 52 20 214
refl 181
law 695
subst 693 180 1 694 696
subst 691 5 0 692 697
subst 690 181 0 698 696
subst 168 0 181 699 214
intro 700
gen 701
gen 702
gen 703
mp 186 687 704
intro 705
+ 0 54
spec 18 0 214
spec 17 54 708
+ 8 54
= 0 710
= 710 0
s 2
+ 8 1
s 714
= 715 128
refl 713
law 717
subst 716 2 0 356 718
addS 0 1
law 720
subst 712 713 128 719 721
refl 707
law 723
subst 711 707 128 722 724
subst 253 707 177 709 725
gen 726
mp 179 706 727
intro 728
= 192 0
+ 8 20
+ 20 96
= 732 28
refl 731
law 734
subst 733 20 0 214 735
+ 0 96
= 192 737
refl 169
law 739
subst 738 96 8 214 740
subst 730 731 11 736 741
intro 742
intro 743
gen 744
gen 745
gen 746
gen 747
mp 176 729 748
intro 749
imp 139 83
spec 161 0 214
spec 160 8 752
mp 751 753 214
mp 147 214 754
intro 755
dne 756
intro 757
gen 758
gen 759
mp 166 750 760
intro 761
= 0 8
imp 763 83
spec 150 0 214
spec 149 8 765
imp 105 83
= 11 96
imp 768 83
all 769
imp 770 83
imp 767 771
spec 141 8 214
spec 772 0 773
mp 135 774 214
mp 139 766 775
imp 168 105
spec 94 8 214
spec 777 0 778
refl 0
law 780
subst 763 0 8 214 781
mp 88 779 782
mp 92 214 783
intro 784
mp 764 776 785
intro 786
gen 787
gen 788
mp 162 762 789
intro 790
= 112 20
imp 792 83
all 793
imp 794 83
spec 124 8 214
s 191
+ 797 0
= 798 20
imp 799 83
all 800
imp 801 83
= 798 8
imp 803 83
all 804
imp 805 83
imp 92 806
imp 802 807
all 808
spec 109 9 214
spec 809 0 810
spec 241 8 811
imp 168 83
imp 813 239
imp 105 814
spec 150 8 214
spec 815 0 816
mp 92 817 214
mp 143 818 214
mp 147 812 819
mp 139 820 214
mp 795 796 821
intro 822
dne 823
intro 824
intro 825
gen 826
gen 827
mp 155 791 828
intro 829
spec 133 0 214
mp 127 831 214
= 798 96
imp 833 83
all 834
imp 835 83
spec 834 0 214
+ 797 8
= 838 0
+ 96 8
= 0 96
+ 191 20
= 0 842
refl 840
law 844
subst 843 840 20 214 845
refl 20
law 847
subst 841 20 840 846 848
+ 191 0
= 838 850
= 0 20
refl 8
law 853
subst 852 8 128 214 854
+ 54 737
+ 96 128
+ 191 9
= 0 858
= 858 0
+ 96 177
+ 191 254
= 862 0
+ 54 97
+ 191 8
+ 54 865
= 866 177
= 850 656
spec 18 96 214
spec 868 0 869
refl 864
law 871
subst 867 97 737 870 872
+ 191 177
+ 54 850
= 874 875
+ 188 11
+ 8 527
= 877 878
all 879
spec 37 96 214
spec 880 54 881
spec 876 0 882
subst 863 864 856 873 883
= 858 850
refl 857
law 886
subst 885 128 177 726 887
subst 860 861 856 884 888
subst 859 857 856 889 887
+ 278 0
+ 54 191
+ 892 8
= 893 0
+ 892 0
= 895 875
+ 254 0
+ 54 11
= 897 898
all 899
spec 26 54 214
spec 900 96 901
spec 896 0 902
subst 894 864 856 873 903
= 838 16
= 797 0
+ 96 54
spec 868 54 869
+ 191 54
= 0 909
= 909 0
+ 96 1
s 912
+ 191 1
s 914
= 915 128
add0 96
law 917
refl 913
law 919
subst 916 912 96 918 920
addS 96 1
law 922
subst 911 913 230 921 923
refl 907
law 925
subst 910 907 230 924 926
subst 906 907 278 908 927
refl 231
law 929
subst 905 230 278 928 930
subst 839 891 856 904 931
subst 839 856 857 890 932
subst 851 128 8 855 933
subst 839 840 20 849 934
mp 232 837 935
intro 936
mp 836 214 937
intro 938
gen 939
mp 131 832 940
intro 941
dne 942
mp 235 214 943
intro 944
= 96 0
= 96 97
subst 763 0 1 214 781
= 0 912
+ 20 1
add0 20
law 951
refl 950
law 953
subst 949 950 20 952 954
subst 947 1 0 948 955
subst 946 28 8 214 956
mp 40 214 957
intro 958
dne 959
mp 235 214 960
intro 961
mp 127 945 962
intro 963
dne 964
mp 235 214 965
intro 966
gen 967
mp 91 214 968
intro 969
dne 970
intro 971
intro 972
gen 973
gen 974
mp 151 830 975
intro 976
= 11 111
imp 978 83
all 979
imp 980 83
imp 163 981
all 982
imp 141 983
all 984
imp 86 83
= 11 1
imp 987 83
all 988
imp 989 83
imp 986 990
all 991
ind 141
spec 86 0 214
mp 86 214 994
intro 995
dne 996
intro 997
gen 998
mp 992 993 999
= 28 230
imp 1001 83
all 1002
imp 1003 83
= 11 797
imp 1005 83
all 1006
imp 1007 83
spec 118 0 214
spec 117 20 1009
= 850 8
imp 1011 83
all 1012
imp 1013 83
imp 1014 83
= 11 191
imp 1016 83
all 1017
imp 1018 83
imp 1015 1019
spec 1020 0 214
= 798 9
imp 1022 83
all 1023
imp 1024 83
imp 1014 1025
spec 118 20 214
spec 1026 0 1027
mp 105 1028 214
subst 806 128 8 855 1029
mp 235 214 1030
intro 1031
mp 767 1021 1032
mp 771 1010 1033
subst 1008 128 8 855 1034
mp 1004 214 1035
intro 1036
gen 1037
mp 131 832 1038
intro 1039
dne 1040
mp 981 214 1041
intro 1042
= 11 230
imp 1044 83
all 1045
imp 1046 83
spec 86 9 214
subst 1047 1 0 948 1048
mp 981 214 1049
intro 1050
mp 127 1043 1051
intro 1052
dne 1053
intro 1054
gen 1055
intro 1056
gen 1057
mp 985 1000 1058
mp 142 977 1059
intro 1060
= 128 1
imp 1062 83
= 9 128
imp 1064 83
all 1065
imp 1066 83
imp 1063 1067
imp 133 1068
all 1069
imp 450 83
= 1 128
imp 1072 83
all 1073
imp 1074 83
imp 1071 1075
ind 133
mp 450 214 456
intro 1078
dne 1079
intro 1080
mp 1076 1077 1081
= 128 128
spec 1065 0 214
mp 1083 1084 369
intro 1085
intro 1086
intro 1087
gen 1088
mp 1070 1082 1089
mp 134 1061 1090
intro 1091
nz 0
law 1093
+ 8 128
= 1095 714
+ 0 9
= 1097 2
= 9 1
imp 1098 1099
+ 0 111
= 1101 16
imp 1102 432
all 1103
spec 49 128 214
spec 1104 1 1105
spec 1100 8 1106
+ 20 9
= 1108 0
+ 111 8
= 1110 0
= 0 950
add0 8
law 1113
refl 714
law 1115
subst 1112 714 8 1114 1116
subst 1111 8 714 1117 214
+ 54 16
= 0 1110
+ 329 8
= 1121 0
+ 54 21
= 1123 177
= 28 45
spec 18 8 214
spec 1125 0 1126
refl 898
law 1128
subst 1124 11 16 1127 1129
+ 329 0
+ 54 28
= 1131 1132
spec 900 8 901
spec 1133 0 1134
subst 1122 898 1119 1130 1135
= 1110 16
= 111 0
spec 1125 54 1126
+ 20 54
= 0 1140
= 1140 0
s 950
= 1143 128
refl 715
law 1145
subst 1144 714 8 1114 1146
addS 8 1
law 1148
subst 1142 715 9 1147 1149
refl 710
law 1151
subst 1141 710 9 1150 1152
subst 1138 710 254 1139 1153
refl 10
law 1155
subst 1137 9 254 1154 1156
subst 1111 897 1119 1136 1157
subst 1120 10 1119 1158 1156
+ 8 177
+ 20 254
= 1161 0
+ 20 177
= 1163 1132
+ 96 11
+ 8 97
= 1165 1166
all 1167
spec 37 8 214
spec 1168 54 1169
spec 1164 0 1170
subst 1162 898 1119 1130 1171
= 1108 28
refl 1095
law 1174
subst 1173 128 177 726 1175
subst 1109 1160 1119 1172 1176
subst 1109 1119 10 1159 1177
subst 1109 10 714 1118 1178
mp 1096 1107 1179
mp 1062 1094 1180
mp 83 214 1181
intro 1182
gen 1183
mp 122 214 1184
intro 1185
dne 1186
intro 1187
gen 1188
mp 125 1092 1189
intro 1190
= 231 111
imp 1192 83
all 1193
imp 1194 83
spec 1193 0 214
+ 230 8
= 1197 128
= 0 840
refl 28
law 1200
subst 1199 28 8 214 1201
subst 852 8 28 1202 854
= 1197 0
+ 54 45
s 28
s 840
= 0 1207
= 1207 0
+ 45 54
+ 8 96
+ 1211 54
= 1212 0
+ 0 329
= 1160 898
spec 37 0 214
spec 36 54 1216
spec 1215 20 1217
+ 0 1140
+ 8 907
= 1220 11
= 97 737
spec 18 20 214
spec 1222 54 1223
refl 1219
law 1225
subst 1221 1140 329 1224 1226
+ 1211 0
= 1228 1166
spec 26 0 214
spec 25 20 1230
spec 1229 54 1231
subst 1213 1219 1214 1227 1232
subst 1213 1214 1205 1218 1233
s 45
= 0 1212
+ 45 1
s 1237
+ 1211 1
s 1239
= 1240 128
add0 45
law 1242
refl 1238
law 1244
subst 1241 1237 45 1243 1245
addS 45 1
law 1247
subst 1213 1238 1235 1246 1248
refl 1210
law 1250
subst 1236 1210 1235 1249 1251
= 1207 128
spec 1222 0 1223
refl 1206
law 1255
subst 1253 28 45 1254 1256
subst 1209 1235 1210 1252 1257
subst 1209 1210 1205 1234 1258
subst 1208 1206 1205 1259 1256
+ 278 8
= 1261 0
+ 54 840
= 1263 177
refl 1132
law 1265
subst 1264 28 45 1254 1266
= 891 864
spec 900 20 901
spec 1268 0 1269
subst 1262 1132 1205 1267 1270
= 1197 16
= 230 0
= 0 907
= 907 0
= 913 128
refl 1143
law 1277
subst 1276 950 20 952 1278
addS 20 1
law 1280
subst 1275 1143 111 1279 1281
refl 1140
law 1283
subst 1274 1140 111 1282 1284
subst 1273 1140 329 1224 1285
refl 112
law 1287
subst 1272 111 329 1286 1288
subst 1204 1131 1205 1271 1289
subst 1204 1205 1206 1260 1290
subst 1198 28 8 1203 1291
mp 113 1196 1292
intro 1293
mp 1195 214 1294
intro 1295
gen 1296
mp 91 214 1297
intro 1298
dne 1299
intro 1300
gen 1301
gen 1302
mp 119 1191 1303
intro 1304
= 850 20
imp 1306 83
all 1307
imp 1308 83
= 527 96
imp 1310 83
all 1311
imp 1312 83
+ 191 11
= 1314 20
spec 1311 11 214
+ 188 21
= 1317 0
= 0 865
refl 97
law 1320
subst 1319 97 20 214 1321
subst 841 20 97 1322 848
= 1317 16
= 0 191
+ 188 20
= 0 1326
refl 865
law 1328
subst 1327 865 96 214 1329
refl 96
law 1331
subst 1325 96 865 1330 1332
+ 8 191
+ 0 1334
+ 865 0
+ 1326 8
= 0 1337
= 1337 0
+ 1334 0
+ 20 188
+ 1341 8
= 1342 0
+ 8 656
spec 1168 0 1169
spec 35 191 1345
+ 8 850
+ 188 8
+ 20 1348
= 1349 28
spec 529 0 530
refl 1347
law 1352
subst 1350 850 656 1351 1353
+ 1341 0
+ 20 527
= 1355 1356
+ 840 0
= 1358 1165
all 1359
spec 26 8 214
spec 1360 191 1361
spec 1357 0 1362
subst 1343 1347 1344 1354 1363
subst 1343 1344 1335 1346 1364
= 1337 16
spec 529 8 530
refl 1336
law 1368
subst 1366 865 1334 1367 1369
subst 1339 1340 1335 1365 1370
subst 1338 1336 1335 1371 1369
+ 191 16
+ 188 731
= 1374 0
+ 0 865
+ 8 1326
= 1377 11
refl 1376
law 1379
subst 1378 865 1334 1367 1380
spec 633 0 634
spec 879 8 1382
subst 1375 1376 1335 1381 1383
= 1317 527
refl 1314
law 1386
subst 1385 11 16 1127 1387
subst 1318 1373 1335 1384 1388
subst 1318 1335 1336 1372 1389
subst 1324 865 96 1333 1390
subst 1318 97 20 1323 1391
mp 1315 1316 1392
intro 1393
mp 1313 214 1394
intro 1395
gen 1396
mp 100 214 1397
intro 1398
dne 1399
mp 1309 214 1400
intro 1401
gen 1402
mp 100 214 1403
intro 1404
dne 1405
intro 1406
intro 1407
gen 1408
gen 1409
gen 1410
mp 110 1305 1411
intro 1412
= 714 0
spec 90 1 214
= 950 0
subst 1416 8 0 214 1114
mp 1414 1415 1417
intro 1418
intro 1419
gen 1420
gen 1421
mp 95 1413 1422
intro 1423
spec 84 0 214
mp 6 1425 692
intro 1426
gen 1427
mp 87 1424 1428
intro 1429
* 169 8
= 1431 0
* 0 21
* 8 169
= 1434 0
* 0 20
+ 1436 64
* 8 96
* 8 20
+ 1438 1439
= 1440 0
+ 70 64
+ 487 1439
= 1443 489
spec 66 0 214
spec 65 8 1445
refl 1442
law 1447
subst 1444 64 59 1446 1448
+ 0 1439
= 1440 1450
spec 65 20 1445
refl 1437
law 1453
subst 1451 1436 70 1452 1454
subst 1441 1442 77 1449 1455
* 8 97
+ 1438 59
= 1457 1458
spec 74 0 214
spec 73 20 1460
spec 1459 8 1461
subst 1435 1437 77 1456 1462
* 169 0
* 0 169
= 1464 1465
spec 66 21 214
spec 1466 0 1467
subst 1432 1433 77 1463 1468
gen 1469
gen 1470
gen 1471
mp 81 1430 1472
intro 1473
* 20 1095
* 20 128
+ 69 1476
= 1475 1477
imp 72 1478
all 1479
* 8 2
* 8 1
+ 59 1482
= 1481 1483
ind 72
* 20 714
= 1486 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1490 1491
* 20 1
= 0 1493
mul0 8
law 1495
refl 1482
law 1497
subst 1494 1482 1 1496 1498
refl 1489
law 1500
subst 1492 1 1482 1499 1501
= 0 1490
add0 59
law 1504
subst 1503 1489 59 1505 1501
subst 1488 1489 1483 1502 1506
= 1486 70
refl 1481
law 1509
subst 1508 2 0 356 1510
subst 1487 59 1483 1507 1511
mp 1484 1485 1512
* 96 1108
= 1514 0
* 20 12
s 21
* 96 1517
= 1518 0
+ 68 20
* 96 21
+ 1521 96
= 1522 0
+ 71 20
* 96 20
+ 1525 487
+ 1526 96
= 1527 0
+ 70 20
+ 69 1529
+ 487 96
+ 1525 1531
+ 1525 0
= 1532 1533
* 96 9
= 0 1535
mulS 20 0
law 1537
refl 1476
law 1539
subst 1536 1476 1529 1538 1540
refl 1530
law 1542
subst 1534 1529 1476 1541 1543
+ 1526 0
+ 1525 489
= 1545 1546
* 191 96
+ 1548 8
+ 1549 0
+ 1548 11
= 1550 1551
all 1552
spec 26 69 214
spec 1553 70 1554
spec 1547 20 1555
subst 1528 1530 1477 1544 1556
= 1522 737
refl 1520
law 1559
subst 1558 68 71 214 1560
subst 1523 1524 1477 1557 1561
mulS 20 11
law 1563
subst 1519 1520 1477 1562 1564
* 96 0
= 1514 1566
addS 8 0
law 1568
refl 1475
law 1570
subst 1567 1095 12 1569 1571
subst 1515 1516 1477 1565 1572
intro 1573
gen 1574
mp 1480 1513 1575
gen 1576
gen 1577
mp 75 1474 1578
intro 1579
* 8 128
* 128 8
= 1581 1582
imp 65 1583
all 1584
* 0 1
= 1586 51
ind 65
= 1482 0
= 0 321
spec 52 0 214
refl 51
law 1592
subst 1590 51 1 1591 1593
mul0 0
law 1595
subst 1589 1 51 1594 1596
mp 1587 1588 1597
* 20 9
= 1599 0
+ 59 8
+ 69 20
= 1602 0
+ 64 8
* 9 20
= 0 1605
spec 62 0 214
spec 61 8 1607
refl 1582
law 1609
subst 1606 1582 1604 1608 1610
= 1602 45
refl 1601
law 1613
subst 1612 59 64 214 1614
subst 1603 1604 1582 1611 1615
mulS 8 0
law 1617
subst 1600 1601 1582 1616 1618
intro 1619
gen 1620
mp 1585 1598 1621
gen 1622
mp 67 1580 1623
intro 1624
* 9 128
+ 1581 128
= 1626 1627
imp 61 1628
all 1629
* 128 1
+ 1586 1
= 1631 1632
ind 61
* 9 1
= 1635 0
+ 1482 1
= 0 1637
add0 1586
law 1639
refl 1632
law 1641
subst 1638 1632 1586 1640 1642
= 0 1482
refl 1586
law 1645
subst 1644 1586 1 1596 1646
subst 427 1586 1632 1643 1647
mul0 128
law 1649
subst 1636 1 1632 1648 1650
mp 1633 1634 1651
* 111 9
= 1653 0
+ 58 9
* 111 8
+ 1656 111
= 1657 0
+ 60 9
+ 69 8
+ 1660 111
= 1661 0
+ 60 8
s 1663
+ 1660 20
s 1665
= 1666 0
+ 1601 0
s 1668
+ 1602 8
s 1670
= 1671 0
+ 1601 128
+ 1602 9
= 1674 1097
= 0 1599
refl 1581
law 1677
subst 1676 1581 1601 1618 1678
refl 1673
law 1680
subst 1675 1601 1581 1679 1681
= 0 1674
addS 1601 0
law 1684
subst 1683 1673 1669 1685 1681
subst 1672 1673 1627 1682 1686
= 1666 128
+ 1660 0
+ 1491 8
= 1689 1690
+ 1525 8
+ 1692 0
+ 1533 8
= 1693 1694
all 1695
spec 32 59 214
spec 1696 0 1697
spec 1691 8 1698
refl 1664
law 1700
subst 1688 1663 1668 1699 1701
subst 1667 1669 1627 1687 1702
addS 60 8
law 1704
subst 1662 1664 1627 1703 1705
= 1657 1101
refl 1655
law 1708
subst 1707 58 60 214 1709
subst 1658 1659 1627 1706 1710
mulS 9 0
law 1712
subst 1654 1655 1627 1711 1713
intro 1714
gen 1715
mp 1630 1652 1716
gen 1717
mp 63 1625 1718
intro 1719
* 54 128
= 1721 128
imp 56 1722
all 1723
* 54 1
= 1725 1
ind 56
mul0 54
law 1728
mp 1726 1727 1729
* 54 9
= 1731 0
= 425 0
s 257
s 352
= 1735 0
s 55
s 351
= 1738 128
refl 1737
law 1740
subst 1739 55 0 214 1741
= 1735 128
add0 55
law 1744
refl 1734
law 1746
subst 1743 257 55 1745 1747
subst 1736 1737 128 1742 1748
addS 55 1
law 1750
subst 1733 1734 128 1749 1751
mulS 54 0
law 1753
subst 1732 251 128 1752 1754
intro 1755
gen 1756
mp 1724 1730 1757
mp 57 1720 1758
intro 1759
* 1 128
= 1761 1
imp 52 1762
all 1763
* 1 1
= 1765 1
ind 52
mul0 1
law 1768
mp 1766 1767 1769
* 1 9
= 1771 0
+ 321 1
= 1773 0
add0 51
law 1775
subst 1774 51 1 214 1776
mulS 1 0
law 1778
subst 1772 371 1 1777 1779
intro 1780
gen 1781
mp 1764 1770 1782
mp 53 1760 1783
intro 1784
= 97 28
= 96 20
imp 1786 1787
= 850 11
= 191 8
imp 1789 1790
all 1791
spec 43 20 214
spec 1792 8 1793
spec 1788 0 1794
= 840 0
= 1211 0
spec 17 8 708
subst 1797 16 11 1798 214
subst 1796 45 11 1799 1254
mp 39 1795 1800
intro 1801
gen 1802
gen 1803
gen 1804
mp 50 1785 1805
intro 1806
+ 20 128
= 1808 1095
imp 1809 40
imp 41 1810
all 1811
= 714 2
imp 1813 88
ind 41
subst 1416 2 0 356 214
subst 168 714 0 1816 1117
intro 1817
mp 1814 1815 1818
= 1206 12
inj 28 11
law 1821
+ 96 9
= 1823 0
subst 1824 1095 12 1569 214
= 0 1823
addS 20 0
law 1827
refl 1808
law 1829
subst 1826 1808 1206 1828 1830
subst 1209 1808 12 1825 1831
mp 1820 1822 1832
mp 39 214 1833
intro 1834
intro 1835
gen 1836
mp 1812 1819 1837
gen 1838
gen 1839
mp 44 1807 1840
intro 1841
+ 96 21
= 1843 0
+ 169 8
= 1845 0
+ 731 0
+ 732 0
+ 20 97
= 1848 1849
spec 1360 20 1361
spec 1850 0 1851
= 1845 16
spec 1222 8 1223
refl 22
law 1855
subst 1853 21 731 1854 1856
subst 1846 1847 34 1852 1857
= 0 1845
+ 169 0
+ 96 28
= 1860 1861
= 1336 1314
all 1863
spec 26 20 214
spec 1864 8 1865
spec 1862 0 1866
subst 1859 22 23 1867 1856
subst 1844 22 34 1858 1868
gen 1869
gen 1870
gen 1871
mp 38 1842 1872
intro 1873
+ 20 16
+ 840 20
= 0 1876
spec 1864 0 1865
spec 1359 8 1878
refl 29
law 1880
subst 1877 29 1875 1879 1881
= 1843 97
refl 23
law 1884
subst 1883 11 16 1127 1885
subst 1844 1875 29 1882 1886
subst 1846 23 29 1887 1867
gen 1888
gen 1889
gen 1890
mp 33 1874 1891
intro 1892
+ 21 128
+ 20 1095
= 1894 1895
imp 24 1896
all 1897
+ 11 1
+ 8 2
= 1899 1900
ind 24
+ 21 1
= 1903 0
= 21 28
= 0 714
refl 2
law 1907
subst 1906 2 0 356 1908
refl 11
law 1910
subst 1905 0 2 1909 1911
add0 11
law 1913
subst 1904 11 1900 1912 1914
mp 1901 1902 1915
+ 169 9
= 1917 0
s 22
s 1845
= 1920 0
s 23
s 1843
= 1923 0
+ 20 12
+ 96 1517
= 1926 97
= 0 1108
subst 1928 1095 12 1569 1175
refl 1925
law 1930
subst 1927 12 1095 1929 1931
= 0 1926
addS 20 11
law 1934
subst 1933 1925 1922 1935 1931
subst 1924 1925 1895 1932 1936
= 1920 128
refl 1919
law 1939
subst 1938 22 23 214 1940
subst 1921 1922 1895 1937 1941
addS 21 0
law 1943
subst 1918 1919 1895 1942 1944
intro 1945
gen 1946
mp 1898 1916 1947
gen 1948
gen 1949
mp 27 1893 1950
intro 1951
+ 128 8
= 1095 1953
imp 17 1954
all 1955
= 2 5
ind 17
+ 1 8
= 0 1959
refl 5
law 1961
subst 1960 5 0 692 1962
subst 1414 0 5 1963 356
mp 1957 1958 1964
= 1517 0
s 16
+ 9 20
= 0 1968
spec 14 0 214
spec 13 8 1970
refl 1953
law 1972
subst 1969 1953 1967 1971 1973
= 1517 128
refl 12
law 1976
subst 1975 11 16 214 1977
subst 1966 1967 1953 1974 1978
subst 1109 12 1953 1979 1569
intro 1980
gen 1981
mp 1956 1965 1982
gen 1983
mp 19 1952 1984
intro 1985
+ 9 128
s 1095
= 1987 1988
imp 13 1989
all 1990
= 246 713
ind 13
subst 1064 0 2 1909 369
add0 128
law 1995
subst 250 128 713 1994 1996
mp 1992 1993 1997
+ 111 9
= 1999 0
s 10
s 1110
= 2002 0
s 12
s 1517
= 2005 128
refl 2004
law 2007
subst 2006 12 1095 1929 2008
= 2002 128
refl 2001
law 2011
subst 2010 10 12 214 2012
subst 2003 2004 1988 2009 2013
addS 9 0
law 2015
subst 2000 2001 1988 2014 2016
intro 2017
gen 2018
mp 1991 1998 2019
gen 2020
mp 15 1986 2021
intro 2022
+ 1 128
= 2024 128
imp 6 2025
all 2026
+ 1 1
= 2028 1
ind 6
add0 1
law 2031
mp 2029 2030 2032
+ 1 9
= 2034 0
s 5
s 1959
= 2037 128
refl 2036
law 2039
subst 2038 5 0 214 2040
addS 1 0
law 2042
subst 2035 2036 128 2041 2043
intro 2044
gen 2045
mp 2027 2033 2046
mp 7 2023 2047
intro 2048
gen 356
mp 4 2049 2050"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (n0 = n0)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (n0 = n0)) :=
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
