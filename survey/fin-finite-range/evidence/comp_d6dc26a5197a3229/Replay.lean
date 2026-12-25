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
  peanis_table% "v n6
s 0
v n0
+ 1 2
= 3 0
bot
imp 4 5
all 6
imp 7 5
v n3
z
s 10
+ 9 11
v n5
= 12 13
imp 8 14
+ 0 2
= 16 0
imp 17 5
all 18
imp 19 5
= 9 13
imp 20 21
imp 22 5
imp 15 23
imp 24 5
s 13
+ 26 2
= 27 0
imp 28 5
all 29
imp 30 5
v n2
+ 32 11
= 33 13
imp 31 34
= 16 13
imp 36 5
all 37
imp 38 5
= 32 13
imp 39 40
imp 41 5
imp 35 42
imp 43 5
= 3 13
imp 45 5
all 46
imp 47 5
v n1
+ 49 11
v n4
= 50 51
imp 48 52
+ 13 2
= 54 0
imp 55 5
all 56
imp 57 5
= 49 51
imp 58 59
imp 60 5
imp 53 61
imp 62 5
= 27 13
imp 64 5
all 65
imp 66 5
+ 2 11
= 68 51
imp 67 69
= 54 13
imp 71 5
all 72
imp 73 5
= 2 51
imp 74 75
imp 76 5
imp 70 77
imp 78 5
= 9 32
= 49 2
= 13 51
imp 81 82
imp 80 83
imp 79 84
imp 63 85
imp 44 86
imp 25 87
all 88
all 89
all 90
all 91
all 92
all 93"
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
s 206
+ 228 0
= 229 206
imp 230 83
all 231
imp 232 83
+ 96 54
= 234 207
imp 233 235
+ 206 0
= 237 206
imp 238 83
all 239
imp 240 83
= 96 207
imp 241 242
s 207
+ 244 0
= 245 206
imp 246 83
all 247
imp 248 83
+ 20 54
= 250 207
imp 249 251
= 237 207
imp 253 83
all 254
imp 255 83
= 20 207
imp 256 257
= 229 207
imp 259 83
all 260
imp 261 83
+ 8 54
= 263 111
imp 262 264
+ 207 0
= 266 206
imp 267 83
all 268
imp 269 83
= 8 111
imp 270 271
= 245 207
imp 273 83
all 274
imp 275 83
+ 0 54
= 277 111
imp 276 278
= 266 207
imp 280 83
all 281
imp 282 83
= 0 111
imp 283 284
imp 249 83
= 207 111
hyp
imp 262 83
v n7
+ 290 0
= 291 8
imp 292 83
all 293
imp 294 83
= 11 290
imp 296 83
all 297
imp 298 83
= 206 0
imp 299 300
imp 295 301
= 11 96
imp 303 83
all 304
imp 305 83
imp 306 187
imp 105 307
spec 173 8 288
spec 308 0 309
imp 178 83
spec 184 0 288
spec 183 8 312
+ 8 20
s 314
+ 315 0
= 316 314
imp 317 83
all 318
imp 319 83
spec 143 16 288
+ 20 9
+ 322 0
= 323 314
imp 324 83
all 325
imp 326 83
= 316 322
imp 328 83
all 329
imp 330 83
+ 20 96
s 332
+ 333 0
+ 96 130
= 334 335
imp 336 83
all 337
imp 338 83
+ 335 0
= 340 8
imp 341 83
all 342
imp 343 83
= 334 8
imp 345 83
all 346
imp 347 83
imp 344 348
imp 339 349
+ 96 111
s 351
+ 352 0
= 353 20
imp 354 83
all 355
imp 356 83
= 353 8
imp 358 83
all 359
imp 360 83
imp 92 361
imp 357 362
all 363
+ 8 147
s 16
spec 109 366 288
spec 364 365 367
spec 350 16 368
+ 366 1
= 370 365
spec 329 1 288
+ 315 1
= 373 0
* 54 8
+ 375 54
+ 55 376
= 0 322
= 322 0
+ 375 1
+ 51 380
* 1 8
+ 382 54
+ 55 383
+ 381 384
+ 380 383
= 386 376
+ 1 54
= 388 54
* 54 20
+ 390 1
+ 199 54
+ 391 392
+ 390 54
= 393 394
+ 51 391
+ 55 392
+ 396 397
+ 55 394
= 398 399
imp 395 400
imp 389 401
* 54 96
+ 403 1
* 1 96
+ 405 54
+ 404 406
= 407 8
+ 51 404
+ 55 406
+ 409 410
+ 55 8
= 411 412
imp 408 413
imp 389 414
all 415
= 388 20
* 54 111
+ 418 1
* 1 111
+ 420 54
+ 419 421
= 422 8
+ 51 419
+ 55 421
+ 424 425
= 426 217
imp 423 427
imp 417 428
all 429
all 430
* 54 207
+ 432 1
+ 433 96
= 434 8
+ 51 433
+ 55 96
+ 436 437
= 438 217
imp 435 439
imp 417 440
all 441
all 442
all 443
+ 51 111
+ 445 437
= 446 217
imp 211 447
imp 417 448
all 449
all 450
all 451
all 452
+ 1 207
= 454 20
+ 445 215
= 456 217
imp 211 457
imp 455 458
all 459
all 460
all 461
all 462
all 463
spec 226 1 288
spec 464 54 465
spec 453 380 466
spec 444 383 467
spec 431 54 468
spec 416 376 469
spec 402 0 470
spec 6 54 288
mp 389 471 472
+ 54 1
= 474 54
+ 55 1
+ 51 54
+ 476 477
+ 55 54
= 478 479
imp 389 480
imp 475 481
= 388 8
= 478 412
imp 483 484
imp 475 485
all 486
= 474 20
= 478 217
imp 483 489
imp 488 490
all 491
all 492
+ 1 96
= 494 8
+ 51 96
+ 476 496
= 497 217
imp 495 498
imp 488 499
all 500
all 501
all 502
+ 55 111
+ 504 496
= 505 217
imp 211 506
imp 488 507
all 508
all 509
all 510
all 511
+ 54 207
= 513 20
+ 504 215
= 515 217
imp 211 516
imp 514 517
all 518
all 519
all 520
all 521
all 522
spec 226 54 288
spec 523 1 524
spec 512 1 525
spec 503 54 526
spec 493 54 527
spec 487 54 528
spec 482 8 529
spec 3 54 288
mp 475 530 531
mp 389 532 472
mp 387 473 533
= 147 384
= 8 381
+ 382 391
= 20 537
= 9 0
+ 537 0
= 322 540
imp 539 541
imp 538 542
= 130 0
= 335 11
imp 544 545
imp 186 546
all 547
= 111 8
= 117 11
imp 187 550
imp 549 551
all 552
all 553
spec 194 8 288
spec 554 147 555
spec 548 381 556
spec 543 384 557
= 0 537
= 537 0
+ 1 8
spec 6 8 288
+ 1 380
+ 1 391
= 564 5
= 391 0
+ 8 1
add0 8
law 568
= 391 2
spec 56 8 288
refl 380
law 572
subst 570 375 8 571 573
subst 566 567 8 569 574
refl 563
law 576
subst 565 380 8 575 577
+ 0 391
= 537 579
spec 52 0 288
refl 381
law 582
subst 580 51 1 581 583
subst 560 563 561 578 584
subst 560 561 8 562 585
subst 559 381 8 586 583
mp 536 558 587
+ 54 8
= 589 0
+ 51 383
+ 382 1
+ 55 592
+ 591 593
+ 383 592
= 595 383
+ 199 1
+ 392 597
= 598 392
+ 51 392
+ 55 597
+ 600 601
= 602 397
imp 599 603
imp 389 604
+ 405 1
+ 406 606
= 607 8
+ 51 406
+ 55 606
+ 609 610
= 611 412
imp 608 612
imp 389 613
all 614
+ 420 1
+ 421 616
= 617 8
+ 51 421
+ 55 616
+ 619 620
= 621 217
imp 618 622
imp 417 623
all 624
all 625
* 1 207
+ 627 54
+ 628 96
= 629 8
+ 51 628
+ 631 437
= 632 217
imp 630 633
imp 417 634
all 635
all 636
all 637
spec 453 383 466
spec 638 592 639
spec 626 54 640
spec 615 383 641
spec 605 0 642
mp 389 643 472
+ 1 1
= 645 1
+ 51 1
+ 477 647
= 648 477
imp 475 649
imp 646 650
= 474 8
+ 51 8
= 648 653
imp 652 654
imp 646 655
all 656
= 645 20
= 648 217
imp 652 659
imp 658 660
all 661
all 662
+ 54 96
= 664 8
+ 477 496
= 666 217
imp 665 667
imp 658 668
all 669
all 670
all 671
+ 445 496
= 673 217
imp 211 674
imp 658 675
all 676
all 677
all 678
all 679
spec 464 1 465
spec 680 54 681
spec 672 1 682
spec 663 1 683
spec 657 54 684
spec 651 8 685
spec 3 1 288
mp 646 686 687
mp 475 688 531
mp 596 644 689
= 0 593
= 54 591
+ 382 392
= 54 693
+ 693 0
= 589 695
imp 88 696
imp 694 697
= 54 8
+ 54 20
= 700 11
imp 187 701
imp 699 702
all 703
all 704
spec 194 54 288
spec 705 0 706
spec 704 591 707
spec 698 593 708
= 54 383
= 54 0
+ 382 0
= 54 712
imp 711 713
spec 204 0 288
spec 203 54 715
spec 714 383 716
= 54 54
= 54 200
imp 711 719
+ 405 0
= 8 721
imp 88 722
all 723
spec 204 8 288
spec 724 54 725
spec 720 54 726
refl 54
law 728
mp 718 727 729
mp 710 717 730
mp 692 709 731
+ 375 597
= 0 733
= 733 0
add0 0
law 736
+ 0 592
+ 8 597
= 739 11
= 597 0
add0 1
law 742
= 597 2
spec 52 8 288
refl 592
law 746
subst 744 382 1 745 747
subst 741 645 1 743 748
refl 738
law 750
subst 740 592 1 749 751
+ 0 597
= 733 753
spec 56 0 288
refl 593
law 756
subst 754 55 0 755 757
subst 735 738 2 752 758
subst 735 2 0 737 759
subst 734 593 0 760 757
mp 691 732 761
subst 590 594 384 690 762
spec 197 0 288
subst 539 196 384 763 764
mp 535 588 765
subst 379 385 377 534 766
refl 365
law 768
subst 378 365 377 767 769
+ 51 592
+ 377 771
+ 376 592
= 773 376
+ 394 597
= 775 394
+ 51 597
+ 399 777
= 778 399
imp 776 779
imp 475 780
+ 403 54
+ 782 606
= 783 8
+ 55 782
+ 51 606
+ 785 786
= 787 412
imp 784 788
imp 475 789
all 790
+ 418 54
+ 792 616
= 793 8
+ 55 792
+ 51 616
+ 795 796
= 797 217
imp 794 798
imp 488 799
all 800
all 801
+ 432 54
+ 803 96
= 804 8
+ 55 803
+ 806 496
= 807 217
imp 805 808
imp 488 809
all 810
all 811
all 812
spec 512 376 525
spec 813 592 814
spec 802 54 815
spec 791 376 816
spec 781 0 817
mp 475 818 531
+ 479 647
= 820 479
imp 475 821
imp 475 822
= 820 412
imp 652 824
imp 475 825
all 826
= 820 217
imp 652 828
imp 488 829
all 830
all 831
+ 479 496
= 833 217
imp 665 834
imp 488 835
all 836
all 837
all 838
spec 512 54 525
spec 839 1 840
spec 832 54 841
spec 827 54 842
spec 823 8 843
mp 475 844 531
mp 475 845 531
mp 774 819 846
= 1 771
= 366 377
+ 375 394
= 315 850
= 1 0
+ 850 0
= 373 853
imp 852 854
imp 851 855
= 333 8
+ 333 1
= 858 11
imp 852 859
imp 857 860
all 861
= 352 8
+ 352 20
= 864 11
imp 187 865
imp 863 866
all 867
all 868
spec 194 366 288
spec 869 1 870
spec 862 377 871
spec 856 771 872
= 315 0
+ 54 16
+ 54 314
= 876 0
+ 55 380
+ 591 878
+ 383 380
= 880 376
+ 392 391
= 882 394
+ 55 391
+ 600 884
= 885 399
imp 883 886
imp 389 887
+ 406 404
= 889 8
+ 55 404
+ 609 891
= 892 412
imp 890 893
imp 389 894
all 895
+ 421 419
= 897 8
+ 55 419
+ 619 899
= 900 217
imp 898 901
imp 417 902
all 903
all 904
spec 638 380 639
spec 905 54 906
spec 896 376 907
spec 888 0 908
mp 389 909 472
+ 477 476
= 911 479
imp 475 912
imp 389 913
= 911 412
imp 652 915
imp 389 916
all 917
= 911 217
imp 652 919
imp 417 920
all 921
all 922
+ 477 437
= 924 217
imp 665 925
imp 417 926
all 927
all 928
all 929
spec 453 54 466
spec 930 1 931
spec 923 54 932
spec 918 54 933
spec 914 8 934
mp 389 935 472
mp 475 936 531
mp 881 910 937
= 16 878
= 314 0
= 876 695
imp 940 941
imp 694 942
= 332 0
+ 54 332
= 945 11
imp 944 946
imp 699 947
all 948
spec 705 16 706
spec 949 591 950
spec 943 878 951
mp 692 952 731
+ 593 381
+ 592 380
= 955 380
+ 597 391
= 957 391
+ 601 396
= 959 884
imp 958 960
imp 475 961
+ 606 404
= 963 8
+ 610 409
= 965 412
imp 964 966
imp 475 967
all 968
+ 616 419
= 970 8
+ 620 424
= 972 217
imp 971 973
imp 488 974
all 975
all 976
+ 627 1
+ 978 96
= 979 8
+ 55 978
+ 981 496
= 982 217
imp 980 983
imp 488 984
all 985
all 986
all 987
spec 512 592 525
spec 988 380 989
spec 977 54 990
spec 969 380 991
spec 962 0 992
mp 475 993 531
+ 647 476
= 995 476
imp 646 996
imp 389 997
= 645 8
= 995 412
imp 999 1000
imp 389 1001
all 1002
= 995 217
imp 999 1004
imp 417 1005
all 1006
all 1007
+ 647 437
= 1009 217
imp 495 1010
imp 417 1011
all 1012
all 1013
all 1014
spec 453 1 466
spec 1015 1 1016
spec 1008 54 1017
spec 1003 1 1018
spec 998 8 1019
mp 389 1020 472
mp 646 1021 687
mp 956 994 1022
= 8 733
+ 733 0
= 314 1025
imp 187 1026
imp 1024 1027
= 96 0
= 332 11
imp 1029 1030
imp 40 1031
all 1032
spec 194 0 288
spec 193 8 1034
spec 1033 593 1035
spec 1028 381 1036
mp 691 1037 761
mp 536 1038 587
subst 940 954 878 1023 1039
mp 939 953 1040
subst 877 879 377 938 1041
spec 197 16 288
subst 874 875 377 1042 1043
mp 849 873 1044
= 1 592
= 1 712
imp 852 1047
spec 203 1 715
spec 1048 592 1049
= 1 1
= 1 200
imp 852 1052
spec 724 1 725
spec 1053 1 1054
refl 1
law 1056
mp 1051 1055 1057
mp 1046 1050 1058
mp 848 1045 1059
subst 374 772 377 847 1060
subst 374 377 365 770 1061
mp 371 372 1062
intro 1063
mp 331 369 1064
= 340 21
imp 1066 83
all 1067
imp 1068 83
imp 166 1069
imp 101 1070
= 266 96
imp 1072 83
all 1073
imp 1074 83
+ 207 20
+ 1076 0
= 1077 119
imp 1078 83
all 1079
imp 1080 83
imp 92 1081
imp 1075 1082
all 1083
all 1084
spec 128 8 288
spec 1085 0 1086
spec 126 147 1087
spec 1071 8 1088
mp 92 1089 288
mp 178 1090 288
mp 327 1065 1091
mp 320 321 1092
intro 1093
mp 311 313 1094
mp 92 310 1095
s 96
+ 1097 0
= 1098 8
imp 1099 83
all 1100
imp 1101 83
imp 1102 83
imp 1103 306
spec 184 8 288
spec 1104 0 1105
s 21
+ 1107 0
= 1108 21
imp 1109 83
all 1110
imp 1111 83
spec 143 11 288
+ 8 130
+ 1114 0
= 1115 21
imp 1116 83
all 1117
imp 1118 83
= 1108 1114
imp 1120 83
all 1121
imp 1122 83
s 188
+ 1124 0
+ 20 1097
= 1125 1126
imp 1127 83
all 1128
imp 1129 83
+ 1126 0
= 1131 8
imp 1132 83
all 1133
imp 1134 83
= 1125 8
imp 1136 83
all 1137
imp 1138 83
imp 1135 1139
imp 1130 1140
s 210
+ 1142 0
= 1143 20
imp 1144 83
all 1145
imp 1146 83
= 1143 8
imp 1148 83
all 1149
imp 1150 83
imp 92 1151
imp 1147 1152
all 1153
+ 0 9
spec 109 12 288
spec 1154 1155 1156
spec 1141 11 1157
+ 12 1
= 1159 1155
spec 1121 1 288
+ 1107 1
= 1162 0
= 0 1114
= 1114 0
+ 51 376
+ 593 1166
+ 592 376
= 1168 376
+ 597 394
= 1170 394
+ 51 394
+ 601 1172
= 1173 399
imp 1171 1174
imp 475 1175
+ 606 782
= 1177 8
+ 51 782
+ 610 1179
= 1180 412
imp 1178 1181
imp 475 1182
all 1183
+ 616 792
= 1185 8
+ 51 792
+ 620 1187
= 1188 217
imp 1186 1189
imp 488 1190
all 1191
all 1192
spec 988 376 989
spec 1193 54 1194
spec 1184 376 1195
spec 1176 0 1196
mp 475 1197 531
+ 647 479
= 1199 479
imp 389 1200
imp 389 1201
= 1199 412
imp 483 1203
imp 389 1204
all 1205
= 1199 217
imp 483 1207
imp 417 1208
all 1209
all 1210
spec 1015 54 1016
spec 1211 54 1212
spec 1206 54 1213
spec 1202 8 1214
mp 389 1215 472
mp 389 1216 472
mp 1169 1198 1217
= 9 1166
= 1114 1025
imp 544 1220
imp 1024 1221
= 1097 0
= 1126 11
imp 1223 1224
imp 40 1225
all 1226
spec 193 9 1034
spec 1227 593 1228
spec 1222 1166 1229
mp 691 1230 761
= 700 0
+ 591 381
+ 600 396
= 1234 1172
imp 883 1235
imp 646 1236
+ 609 409
= 1238 653
imp 890 1239
imp 646 1240
all 1241
+ 619 424
= 1243 217
imp 898 1244
imp 658 1245
all 1246
all 1247
+ 631 496
= 1249 217
imp 630 1250
imp 658 1251
all 1252
all 1253
all 1254
spec 680 383 681
spec 1255 380 1256
spec 1248 1 1257
spec 1242 376 1258
spec 1237 0 1259
mp 646 1260 687
mp 881 1261 937
= 700 695
imp 187 1263
imp 694 1264
= 664 11
imp 1029 1266
imp 699 1267
all 1268
spec 705 8 706
spec 1269 591 1270
spec 1265 381 1271
mp 692 1272 731
mp 536 1273 587
subst 1232 1233 1166 1262 1274
spec 197 8 288
subst 544 589 1166 1275 1276
mp 1219 1231 1277
subst 1165 1167 377 1218 1278
refl 1155
law 1280
subst 1164 1155 377 1279 1281
= 12 377
= 1107 850
= 1162 853
imp 852 1285
imp 1284 1286
= 1124 8
+ 1124 1
= 1289 11
imp 852 1290
imp 1288 1291
all 1292
= 1142 8
+ 1142 20
= 1295 11
imp 187 1296
imp 1294 1297
all 1298
all 1299
spec 194 12 288
spec 1300 1 1301
spec 1293 377 1302
spec 1287 771 1303
= 1107 0
+ 54 11
+ 54 21
= 1307 0
= 11 878
= 21 0
= 1307 695
imp 1310 1311
imp 694 1312
= 188 0
+ 54 188
= 1315 11
imp 1314 1316
imp 699 1317
all 1318
spec 705 11 706
spec 1319 591 1320
spec 1313 878 1321
mp 692 1322 731
+ 381 593
+ 380 592
= 1325 380
+ 391 597
= 1327 391
+ 396 601
= 1329 884
imp 1328 1330
imp 389 1331
+ 404 606
= 1333 8
+ 409 610
= 1335 412
imp 1334 1336
imp 389 1337
all 1338
+ 419 616
= 1340 8
+ 424 620
= 1342 217
imp 1341 1343
imp 417 1344
all 1345
all 1346
spec 444 592 467
spec 1347 54 1348
spec 1339 380 1349
spec 1332 0 1350
mp 389 1351 472
+ 476 647
= 1353 476
imp 646 1354
imp 475 1355
= 1353 412
imp 999 1357
imp 475 1358
all 1359
= 1353 217
imp 999 1361
imp 488 1362
all 1363
all 1364
spec 503 1 526
spec 1365 54 1366
spec 1360 1 1367
spec 1356 8 1368
mp 475 1369 531
mp 646 1370 687
mp 1326 1352 1371
= 21 540
imp 88 1373
imp 538 1374
spec 554 0 555
spec 192 381 1376
spec 1375 593 1377
mp 536 1378 587
mp 691 1379 761
subst 1310 1324 878 1372 1380
mp 1309 1323 1381
subst 1308 879 377 938 1382
spec 197 11 288
subst 1305 1306 377 1383 1384
mp 1283 1304 1385
mp 848 1386 1059
subst 1163 772 377 847 1387
subst 1163 377 1155 1282 1388
mp 1160 1161 1389
intro 1390
mp 1123 1158 1391
= 28 96
imp 1393 83
all 1394
imp 1395 83
= 1131 119
imp 1397 83
all 1398
imp 1399 83
imp 1102 1400
imp 1396 1401
= 97 111
imp 1403 83
all 1404
imp 1405 83
+ 188 0
+ 111 8
= 1407 1408
imp 1409 83
all 1410
imp 1411 83
imp 92 1412
imp 1406 1413
all 1414
spec 128 0 288
spec 127 8 1416
spec 1415 9 1417
spec 1402 0 1418
mp 158 1419 288
mp 166 1420 288
mp 1119 1392 1421
mp 1112 1113 1422
intro 1423
mp 182 1106 1424
mp 158 1096 1425
intro 1426
intro 1427
gen 1428
gen 1429
spec 173 207 1430
spec 302 111 1431
mp 256 1432 288
mp 270 1433 288
intro 1434
s 290
+ 1436 0
= 1437 8
imp 1438 83
all 1439
imp 1440 83
imp 1441 83
imp 1442 299
spec 184 207 288
spec 1443 111 1444
mp 289 1445 288
mp 270 1435 1446
mp 287 288 1447
intro 1448
= 0 207
= 206 207
imp 251 1451
imp 1450 1452
imp 187 1453
= 0 206
= 263 206
= 290 206
imp 1456 1457
imp 1455 1458
imp 88 1459
all 1460
= 0 20
= 263 20
v n8
= 1464 20
imp 1463 1465
imp 1462 1466
imp 88 1467
all 1468
all 1469
= 96 20
imp 1463 1471
imp 1462 1472
imp 88 1473
all 1474
all 1475
all 1476
= 266 8
imp 1478 83
all 1479
imp 1480 83
= 11 207
imp 1482 83
all 1483
imp 1484 83
= 111 0
imp 1485 1486
imp 1481 1487
spec 173 96 288
spec 1488 20 1489
= 1098 111
imp 1491 83
all 1492
imp 1493 83
imp 1494 83
s 111
+ 1496 0
= 1497 8
imp 1498 83
all 1499
imp 1500 83
imp 1501 83
= 11 111
imp 1503 83
all 1504
imp 1505 83
imp 1502 1506
spec 184 20 288
spec 1507 96 1508
+ 21 96
s 1510
+ 1511 0
= 1512 1510
imp 1513 83
all 1514
imp 1515 83
+ 11 20
spec 143 1517 288
+ 8 96
+ 1519 250
+ 1520 0
= 1521 1510
imp 1522 83
all 1523
imp 1524 83
= 1512 1520
imp 1526 83
all 1527
imp 1528 83
+ 188 111
s 1530
+ 1531 0
+ 20 111
+ 1533 234
= 1532 1534
imp 1535 83
all 1536
imp 1537 83
+ 1534 0
= 1539 8
imp 1540 83
all 1541
imp 1542 83
= 1532 8
imp 1544 83
all 1545
imp 1546 83
imp 1543 1547
imp 1538 1548
+ 210 207
s 1550
+ 1551 0
= 1552 20
imp 1553 83
all 1554
imp 1555 83
= 1552 8
imp 1557 83
all 1558
imp 1559 83
imp 92 1560
imp 1556 1561
all 1562
+ 45 263
s 1517
spec 109 1565 288
spec 1563 1564 1566
spec 1549 1517 1567
+ 1565 1
= 1569 1564
spec 1527 1 288
+ 1511 1
= 1572 0
+ 390 406
+ 375 1574
+ 55 1575
= 0 1520
= 1520 0
+ 390 606
+ 382 1579
+ 55 1580
+ 199 406
+ 375 1582
+ 51 1583
+ 1581 1584
+ 1580 1583
= 1586 1575
+ 403 616
+ 199 1588
+ 405 421
+ 390 1590
+ 1589 1591
+ 403 421
+ 390 1593
= 1592 1594
+ 55 1589
+ 51 1591
+ 1596 1597
+ 55 1594
= 1598 1599
imp 1595 1600
imp 475 1601
+ 418 978
+ 405 1603
+ 420 628
+ 403 1605
+ 1604 1606
= 1607 8
+ 55 1604
+ 51 1606
+ 1609 1610
= 1611 412
imp 1608 1612
imp 475 1613
all 1614
* 1 206
+ 1616 1
+ 432 1617
+ 420 1618
+ 1616 54
+ 627 1620
+ 418 1621
+ 1619 1622
= 1623 8
+ 55 1619
+ 51 1622
+ 1625 1626
= 1627 217
imp 1624 1628
imp 488 1629
all 1630
all 1631
* 54 206
* 1 290
+ 1634 1
+ 1633 1635
+ 627 1636
+ 1637 96
= 1638 8
+ 55 1637
+ 1640 496
= 1641 217
imp 1639 1642
imp 488 1643
all 1644
all 1645
all 1646
spec 512 1580 525
spec 1647 1583 1648
spec 1632 54 1649
spec 1615 1575 1650
spec 1602 0 1651
mp 475 1652 531
+ 1579 1582
= 1654 1574
+ 1588 1590
= 1656 1593
+ 51 1588
+ 55 1590
+ 1658 1659
+ 55 1593
= 1660 1661
imp 1657 1662
imp 389 1663
+ 1603 1605
= 1665 8
+ 51 1603
+ 55 1605
+ 1667 1668
= 1669 412
imp 1666 1670
imp 389 1671
all 1672
+ 1618 1621
= 1674 8
+ 51 1618
+ 55 1621
+ 1676 1677
= 1678 217
imp 1675 1679
imp 417 1680
all 1681
all 1682
+ 1636 96
= 1684 8
+ 51 1636
+ 1686 437
= 1687 217
imp 1685 1688
imp 417 1689
all 1690
all 1691
all 1692
spec 453 1579 466
spec 1693 1582 1694
spec 1683 54 1695
spec 1673 1574 1696
spec 1664 8 1697
mp 389 1698 472
+ 606 406
= 1700 406
+ 616 421
= 1702 421
+ 620 619
= 1704 425
imp 1703 1705
imp 475 1706
+ 978 628
= 1708 8
+ 981 631
= 1710 412
imp 1709 1711
imp 475 1712
all 1713
+ 1617 1620
= 1715 8
+ 55 1617
+ 51 1620
+ 1717 1718
= 1719 217
imp 1716 1720
imp 488 1721
all 1722
all 1723
+ 1635 96
= 1725 8
+ 55 1635
+ 1727 496
= 1728 217
imp 1726 1729
imp 488 1730
all 1731
all 1732
all 1733
spec 512 606 525
spec 1734 406 1735
spec 1724 54 1736
spec 1714 406 1737
spec 1707 20 1738
mp 475 1739 531
+ 647 477
= 1741 477
imp 389 1742
imp 646 1743
= 1741 653
imp 483 1745
imp 646 1746
all 1747
= 1741 217
imp 483 1749
imp 658 1750
all 1751
all 1752
+ 647 496
= 1754 217
imp 495 1755
imp 658 1756
all 1757
all 1758
all 1759
spec 680 1 681
spec 1760 54 1761
spec 1753 1 1762
spec 1748 54 1763
spec 1744 96 1764
mp 646 1765 687
mp 389 1766 472
mp 1701 1740 1767
mp 1655 1699 1768
mp 1587 1653 1769
= 263 1584
= 45 1581
+ 375 1589
= 1519 1773
= 250 0
+ 1773 0
= 1520 1776
imp 1775 1777
imp 1774 1778
= 1533 8
= 234 0
= 1534 11
imp 1781 1782
imp 1780 1783
all 1784
+ 96 207
= 1786 8
+ 1786 20
= 1788 11
imp 187 1789
imp 1787 1790
all 1791
all 1792
spec 194 45 288
spec 1793 263 1794
spec 1785 1581 1795
spec 1779 1584 1796
= 1519 0
+ 199 606
+ 382 1799
+ 55 1800
+ 51 1580
+ 1801 1802
+ 1800 1580
= 1804 1580
+ 405 616
+ 199 1806
+ 1807 1589
= 1808 1589
+ 55 1807
+ 51 1589
+ 1810 1811
= 1812 1596
imp 1809 1813
imp 475 1814
+ 420 978
+ 405 1816
+ 1817 1604
= 1818 8
+ 55 1817
+ 51 1604
+ 1820 1821
= 1822 412
imp 1819 1823
imp 475 1824
all 1825
+ 627 1617
+ 420 1827
+ 1828 1619
= 1829 8
+ 55 1828
+ 51 1619
+ 1831 1832
= 1833 217
imp 1830 1834
imp 488 1835
all 1836
all 1837
+ 1616 1635
+ 627 1839
+ 1840 96
= 1841 8
+ 55 1840
+ 1843 496
= 1844 217
imp 1842 1845
imp 488 1846
all 1847
all 1848
all 1849
spec 512 1800 525
spec 1850 1580 1851
spec 1838 54 1852
spec 1826 1580 1853
spec 1815 0 1854
mp 475 1855 531
+ 1799 1579
= 1857 1579
+ 1806 1588
= 1859 1588
+ 51 1806
+ 1861 1658
= 1862 1658
imp 1860 1863
imp 646 1864
+ 1816 1603
= 1866 8
+ 51 1816
+ 1868 1667
= 1869 653
imp 1867 1870
imp 646 1871
all 1872
+ 1827 1618
= 1874 8
+ 51 1827
+ 1876 1676
= 1877 217
imp 1875 1878
imp 658 1879
all 1880
all 1881
+ 1839 96
= 1883 8
+ 51 1839
+ 1885 496
= 1886 217
imp 1884 1887
imp 658 1888
all 1889
all 1890
all 1891
spec 680 1799 681
spec 1892 1579 1893
spec 1882 1 1894
spec 1873 1579 1895
spec 1865 8 1896
mp 646 1897 687
+ 606 606
= 1899 606
+ 616 616
= 1901 616
+ 796 620
= 1903 620
imp 1902 1904
imp 389 1905
+ 978 978
= 1907 8
+ 51 978
+ 1909 981
= 1910 412
imp 1908 1911
imp 389 1912
all 1913
+ 1617 1617
= 1915 8
+ 51 1617
+ 1917 1717
= 1918 217
imp 1916 1919
imp 417 1920
all 1921
all 1922
+ 51 1635
+ 1924 437
= 1925 217
imp 1726 1926
imp 417 1927
all 1928
all 1929
all 1930
spec 453 606 466
spec 1931 606 1932
spec 1923 54 1933
spec 1914 606 1934
spec 1906 20 1935
mp 389 1936 472
+ 647 647
= 1938 647
imp 646 1939
imp 646 1940
= 1938 653
imp 999 1942
imp 646 1943
all 1944
= 1938 217
imp 999 1946
imp 658 1947
all 1948
all 1949
spec 1760 1 1761
spec 1950 1 1951
spec 1945 1 1952
spec 1941 96 1953
mp 646 1954 687
mp 646 1955 687
mp 1900 1937 1956
mp 1858 1898 1957
mp 1805 1856 1958
= 20 1802
= 0 1801
+ 375 1807
= 8 1962
+ 1962 0
= 1519 1964
imp 1029 1965
imp 1963 1966
= 1533 11
imp 1486 1968
imp 40 1969
all 1970
spec 193 20 1034
spec 1971 1801 1972
spec 1967 1802 1973
= 0 1962
= 1962 0
+ 0 1800
+ 8 1807
= 1978 11
= 1807 0
+ 1 1799
+ 1 1806
= 1982 5
= 1806 0
+ 1 606
+ 1 616
= 1986 5
= 616 0
= 616 2
spec 52 96 288
refl 606
law 1991
subst 1989 405 1 1990 1992
subst 1988 645 1 743 1993
refl 1985
law 1995
subst 1987 606 1 1994 1996
+ 0 616
= 1806 1998
spec 52 20 288
refl 1799
law 2001
subst 1999 199 1 2000 2002
subst 1984 1985 645 1997 2003
subst 1984 645 1 743 2004
refl 1981
law 2006
subst 1983 1799 1 2005 2007
+ 0 1806
= 1807 2009
refl 1800
law 2011
subst 2010 382 1 745 2012
subst 1980 1981 645 2008 2013
subst 1980 645 1 743 2014
refl 1977
law 2016
subst 1979 1800 1 2015 2017
+ 0 1807
= 1962 2019
refl 1801
law 2021
subst 2020 55 0 755 2022
subst 1976 1977 2 2018 2023
subst 1976 2 0 737 2024
subst 1975 1801 0 2025 2022
mp 1961 1974 2026
+ 382 1589
= 0 2028
= 2028 0
+ 1 20
spec 6 20 288
+ 1 1580
+ 1 1589
= 2034 5
= 1589 0
+ 1 1579
+ 1 1588
= 2038 5
= 1588 0
+ 20 1
add0 20
law 2042
+ 20 606
+ 96 616
= 2045 97
refl 2044
law 2047
subst 2046 606 1 1994 2048
= 1588 1998
spec 56 20 288
refl 1579
law 2052
subst 2050 390 20 2051 2053
subst 2040 2044 2041 2049 2054
subst 2040 2041 20 2043 2055
refl 2037
law 2057
subst 2039 1579 20 2056 2058
+ 0 1588
= 1589 2060
refl 1580
law 2062
subst 2061 382 1 745 2063
subst 2036 2037 2031 2059 2064
subst 2036 2031 20 2032 2065
refl 2033
law 2067
subst 2035 1580 20 2066 2068
+ 0 1589
= 2028 2070
refl 1802
law 2072
subst 2071 51 1 581 2073
subst 2030 2033 2031 2069 2074
subst 2030 2031 20 2032 2075
subst 2029 1802 20 2076 2073
mp 1960 2027 2077
subst 1798 1803 1581 1959 2078
mp 1772 1797 2079
+ 375 1799
+ 51 2081
+ 382 1582
+ 51 2083
+ 2082 2084
+ 2081 2083
= 2086 1583
+ 390 1806
+ 199 1590
+ 2088 2089
= 2090 1591
+ 51 2088
+ 51 2089
+ 2092 2093
= 2094 1597
imp 2091 2095
imp 646 2096
+ 403 1816
+ 405 1605
+ 2098 2099
= 2100 8
+ 51 2098
+ 51 2099
+ 2102 2103
= 2104 653
imp 2101 2105
imp 646 2106
all 2107
+ 418 1827
+ 420 1621
+ 2109 2110
= 2111 8
+ 51 2109
+ 51 2110
+ 2113 2114
= 2115 217
imp 2112 2116
imp 658 2117
all 2118
all 2119
+ 432 1839
+ 2121 96
= 2122 8
+ 51 2121
+ 2124 496
= 2125 217
imp 2123 2126
imp 658 2127
all 2128
all 2129
all 2130
spec 680 2081 681
spec 2131 2083 2132
spec 2120 1 2133
spec 2108 1583 2134
spec 2097 0 2135
mp 646 2136 687
+ 1799 1582
= 2138 1582
+ 1806 1590
= 2140 1590
+ 55 1806
+ 51 1590
+ 2142 2143
= 2144 1659
imp 2141 2145
imp 475 2146
+ 1816 1605
= 2148 8
+ 55 1816
+ 51 1605
+ 2150 2151
= 2152 412
imp 2149 2153
imp 475 2154
all 2155
+ 1827 1621
= 2157 8
+ 55 1827
+ 51 1621
+ 2159 2160
= 2161 217
imp 2158 2162
imp 488 2163
all 2164
all 2165
+ 55 1839
+ 2167 496
= 2168 217
imp 1884 2169
imp 488 2170
all 2171
all 2172
all 2173
spec 512 1799 525
spec 2174 1582 2175
spec 2166 54 2176
spec 2156 1582 2177
spec 2147 8 2178
mp 475 2179 531
+ 796 619
= 2181 619
imp 1703 2182
imp 646 2183
+ 1909 631
= 2185 653
imp 1709 2186
imp 646 2187
all 2188
+ 1917 1718
= 2190 217
imp 1716 2191
imp 658 2192
all 2193
all 2194
+ 1924 496
= 2196 217
imp 1726 2197
imp 658 2198
all 2199
all 2200
all 2201
spec 680 606 681
spec 2202 406 2203
spec 2195 1 2204
spec 2189 406 2205
spec 2184 20 2206
mp 646 2207 687
mp 1701 2208 1767
mp 2139 2180 2209
mp 2087 2137 2210
= 54 2084
= 8 2082
+ 382 2088
= 20 2214
+ 2214 0
= 250 2216
imp 711 2217
imp 2215 2218
= 234 11
imp 711 2220
imp 186 2221
all 2222
spec 554 54 555
spec 2223 2082 2224
spec 2219 2084 2225
= 0 2214
= 2214 0
+ 1 2081
+ 1 2088
= 2230 5
= 2088 0
+ 8 1799
+ 20 1806
= 2234 28
refl 2233
law 2236
subst 2235 1799 1 2005 2237
= 2088 2009
refl 2081
law 2240
subst 2239 375 8 571 2241
subst 2232 2233 567 2238 2242
subst 2232 567 8 569 2243
refl 2229
law 2245
subst 2231 2081 8 2244 2246
+ 0 2088
= 2214 2248
refl 2082
law 2250
subst 2249 51 1 581 2251
subst 2228 2229 561 2247 2252
subst 2228 561 8 562 2253
subst 2227 2082 8 2254 2251
mp 2213 2226 2255
= 54 2083
spec 714 2083 716
= 54 1582
spec 720 1582 726
= 54 406
= 54 721
imp 711 2262
+ 420 0
= 8 2264
imp 88 2265
all 2266
spec 204 20 288
spec 2267 54 2268
spec 2263 406 2269
= 54 2264
imp 711 2271
+ 627 0
= 8 2273
imp 88 2274
all 2275
spec 204 96 288
spec 2276 54 2277
spec 2272 54 2278
mp 718 2279 729
mp 2261 2270 2280
mp 2259 2260 2281
mp 2257 2258 2282
mp 2212 2256 2283
subst 1775 2085 1584 2211 2284
mp 1771 2080 2285
subst 1578 1585 1576 1770 2286
refl 1564
law 2288
subst 1577 1564 1576 2287 2289
+ 51 1800
+ 1576 2291
+ 1575 1800
= 2293 1575
+ 1594 1807
= 2295 1594
+ 51 1807
+ 1599 2297
= 2298 1599
imp 2296 2299
imp 475 2300
+ 418 628
+ 403 2302
+ 2303 1817
= 2304 8
+ 55 2303
+ 51 1817
+ 2306 2307
= 2308 412
imp 2305 2309
imp 475 2310
all 2311
+ 432 1620
+ 418 2313
+ 2314 1828
= 2315 8
+ 55 2314
+ 51 1828
+ 2317 2318
= 2319 217
imp 2316 2320
imp 488 2321
all 2322
all 2323
+ 1634 54
+ 1633 2325
+ 432 2326
+ 2327 96
= 2328 8
+ 55 2327
+ 2330 496
= 2331 217
imp 2329 2332
imp 488 2333
all 2334
all 2335
all 2336
spec 512 1575 525
spec 2337 1800 2338
spec 2324 54 2339
spec 2312 1575 2340
spec 2301 0 2341
mp 475 2342 531
+ 1574 1799
= 2344 1574
+ 1593 1806
= 2346 1593
+ 1661 1861
= 2348 1661
imp 2347 2349
imp 475 2350
+ 2302 1816
= 2352 8
+ 55 2302
+ 2354 1868
= 2355 412
imp 2353 2356
imp 475 2357
all 2358
+ 2313 1827
= 2360 8
+ 55 2313
+ 2362 1876
= 2363 217
imp 2361 2364
imp 488 2365
all 2366
all 2367
+ 2326 96
= 2369 8
+ 55 2326
+ 2371 496
= 2372 217
imp 2370 2373
imp 488 2374
all 2375
all 2376
all 2377
spec 512 1574 525
spec 2378 1799 2379
spec 2368 54 2380
spec 2359 1574 2381
spec 2351 8 2382
mp 475 2383 531
= 607 406
= 617 421
+ 425 796
= 2387 425
imp 2386 2388
imp 475 2389
+ 628 978
= 2391 8
+ 55 628
+ 2393 1909
= 2394 412
imp 2392 2395
imp 475 2396
all 2397
+ 1620 1617
= 2399 8
+ 55 1620
+ 2401 1917
= 2402 217
imp 2400 2403
imp 488 2404
all 2405
all 2406
+ 2325 96
= 2408 8
+ 55 2325
+ 2410 496
= 2411 217
imp 2409 2412
imp 488 2413
all 2414
all 2415
all 2416
spec 512 406 525
spec 2417 606 2418
spec 2407 54 2419
spec 2398 406 2420
spec 2390 20 2421
mp 475 2422 531
spec 651 96 685
mp 646 2424 687
mp 475 2425 531
mp 2385 2423 2426
mp 2345 2384 2427
mp 2294 2343 2428
= 1 2291
= 1565 1576
+ 375 1594
= 1511 2432
+ 2432 0
= 1572 2434
imp 852 2435
imp 2433 2436
= 1531 8
+ 1531 1
= 2439 11
imp 852 2440
imp 2438 2441
all 2442
= 1551 8
+ 1551 20
= 2445 11
imp 187 2446
imp 2444 2447
all 2448
all 2449
spec 194 1565 288
spec 2450 1 2451
spec 2443 1576 2452
spec 2437 2291 2453
= 1511 0
+ 54 1517
+ 54 1510
= 2457 0
+ 375 1579
+ 55 2459
+ 2084 2460
+ 2083 2459
= 2462 1575
+ 390 1588
+ 2089 2464
= 2465 1594
+ 55 2464
+ 2093 2467
= 2468 1599
imp 2466 2469
imp 389 2470
+ 403 1603
+ 2099 2472
= 2473 8
+ 55 2472
+ 2103 2475
= 2476 412
imp 2474 2477
imp 389 2478
all 2479
+ 418 1618
+ 2110 2481
= 2482 8
+ 55 2481
+ 2114 2484
= 2485 217
imp 2483 2486
imp 417 2487
all 2488
all 2489
+ 1616 2325
+ 627 2491
+ 2492 96
= 2493 8
+ 51 2492
+ 2495 437
= 2496 217
imp 2494 2497
imp 417 2498
all 2499
all 2500
all 2501
spec 453 2083 466
spec 2502 2459 2503
spec 2490 54 2504
spec 2480 1575 2505
spec 2471 0 2506
mp 389 2507 472
+ 1582 1579
= 2509 1574
+ 1590 1588
= 2511 1593
+ 55 1588
+ 2143 2513
= 2514 1661
imp 2512 2515
imp 389 2516
+ 1605 1603
= 2518 8
+ 55 1603
+ 2151 2520
= 2521 412
imp 2519 2522
imp 389 2523
all 2524
+ 1621 1618
= 2526 8
+ 55 1618
+ 2160 2528
= 2529 217
imp 2527 2530
imp 417 2531
all 2532
all 2533
+ 2491 96
= 2535 8
+ 51 2491
+ 2537 437
= 2538 217
imp 2536 2539
imp 417 2540
all 2541
all 2542
all 2543
spec 453 1582 466
spec 2544 1579 2545
spec 2534 54 2546
spec 2525 1574 2547
spec 2517 8 2548
mp 389 2549 472
= 621 425
imp 2386 2551
imp 389 2552
+ 631 981
= 2554 412
imp 2392 2555
imp 389 2556
all 2557
+ 1718 1717
= 2559 217
imp 2400 2560
imp 417 2561
all 2562
all 2563
+ 51 2325
+ 2565 437
= 2566 217
imp 2409 2567
imp 417 2568
all 2569
all 2570
all 2571
spec 453 406 466
spec 2572 606 2573
spec 2564 54 2574
spec 2558 406 2575
spec 2553 20 2576
mp 389 2577 472
mp 2385 2578 2426
mp 2510 2550 2579
mp 2463 2508 2580
= 1517 2460
+ 382 2089
= 54 2583
= 1510 0
+ 2583 0
= 2457 2586
imp 2585 2587
imp 2584 2588
= 1530 0
+ 54 1530
= 2591 11
imp 2590 2592
imp 699 2593
all 2594
spec 705 1517 706
spec 2595 2084 2596
spec 2589 2460 2597
mp 2212 2598 2283
+ 55 2081
+ 2600 1802
+ 2081 1580
= 2602 2459
+ 2088 1589
= 2604 2464
+ 55 2088
+ 2606 1811
= 2607 2467
imp 2605 2608
imp 475 2609
+ 2098 1604
= 2611 8
+ 55 2098
+ 2613 1821
= 2614 412
imp 2612 2615
imp 475 2616
all 2617
+ 2109 1619
= 2619 8
+ 55 2109
+ 2621 1832
= 2622 217
imp 2620 2623
imp 488 2624
all 2625
all 2626
+ 55 2121
+ 2628 496
= 2629 217
imp 2123 2630
imp 488 2631
all 2632
all 2633
all 2634
spec 512 2081 525
spec 2635 1580 2636
spec 2627 54 2637
spec 2618 2459 2638
spec 2610 0 2639
mp 475 2640 531
+ 2142 1658
= 2642 2513
imp 1860 2643
imp 475 2644
+ 2150 1667
= 2646 412
imp 1867 2647
imp 475 2648
all 2649
+ 2159 1676
= 2651 217
imp 1875 2652
imp 488 2653
all 2654
all 2655
spec 2174 1579 2175
spec 2656 54 2657
spec 2650 1579 2658
spec 2645 8 2659
mp 475 2660 531
mp 1858 2661 1957
mp 2603 2641 2662
= 11 2600
+ 375 2088
= 21 2665
+ 2665 0
= 1510 2667
imp 1029 2668
imp 2666 2669
= 188 8
= 1530 11
imp 1486 2672
imp 2671 2673
all 2674
+ 210 20
= 2676 11
imp 187 2677
imp 211 2678
all 2679
all 2680
spec 194 11 288
spec 2681 20 2682
spec 2675 2600 2683
spec 2670 1802 2684
+ 2082 1801
+ 2081 1800
= 2687 2081
+ 2088 1807
= 2689 2088
+ 2092 1810
= 2691 2606
imp 2690 2692
imp 389 2693
+ 2098 1817
= 2695 8
+ 2102 1820
= 2697 412
imp 2696 2698
imp 389 2699
all 2700
+ 2109 1828
= 2702 8
+ 2113 1831
= 2704 217
imp 2703 2705
imp 417 2706
all 2707
all 2708
+ 2124 437
= 2710 217
imp 2123 2711
imp 417 2712
all 2713
all 2714
all 2715
spec 453 2081 466
spec 2716 1800 2717
spec 2709 54 2718
spec 2701 2081 2719
spec 2694 0 2720
mp 389 2721 472
+ 1799 1799
= 2723 1799
+ 1806 1806
= 2725 1806
+ 2142 1861
= 2727 2142
imp 2726 2728
imp 475 2729
+ 1816 1816
= 2731 8
+ 2150 1868
= 2733 412
imp 2732 2734
imp 475 2735
all 2736
+ 1827 1827
= 2738 8
+ 2159 1876
= 2740 217
imp 2739 2741
imp 488 2742
all 2743
all 2744
spec 2174 1799 2175
spec 2745 54 2746
spec 2737 1799 2747
spec 2730 8 2748
mp 475 2749 531
+ 796 796
= 2751 796
imp 1902 2752
imp 646 2753
+ 1909 1909
= 2755 653
imp 1908 2756
imp 646 2757
all 2758
+ 1917 1917
= 2760 217
imp 1916 2761
imp 658 2762
all 2763
all 2764
spec 2202 606 2203
spec 2765 1 2766
spec 2759 606 2767
spec 2754 20 2768
mp 646 2769 687
mp 1900 2770 1956
mp 2724 2750 2771
mp 2688 2722 2772
= 21 2216
imp 88 2774
imp 2215 2775
spec 192 2082 1376
spec 2776 1801 2777
mp 2213 2778 2255
mp 1961 2779 2026
subst 1310 2686 2600 2773 2780
mp 2664 2685 2781
mp 1960 2782 2077
subst 2585 2601 2460 2663 2783
mp 2582 2599 2784
subst 2458 2461 1576 2581 2785
spec 197 1517 288
subst 2455 2456 1576 2786 2787
mp 2431 2454 2788
= 1 1800
spec 1048 1800 1049
= 1 1799
spec 1053 1799 1054
= 1 606
= 1 721
imp 852 2795
spec 2267 1 2268
spec 2796 606 2797
= 1 2264
imp 852 2799
spec 2276 1 2277
spec 2800 1 2801
mp 1051 2802 1057
mp 2794 2798 2803
mp 2792 2793 2804
mp 2790 2791 2805
mp 2430 2789 2806
subst 1573 2292 1576 2429 2807
subst 1573 1576 1564 2290 2808
mp 1570 1571 2809
intro 2810
mp 1529 1568 2811
+ 250 0
= 2813 96
imp 2814 83
all 2815
imp 2816 83
+ 1519 0
= 2818 21
imp 2819 83
all 2820
imp 2821 83
+ 1533 0
= 2823 188
imp 2824 83
all 2825
imp 2826 83
+ 234 0
= 2828 8
imp 2829 83
all 2830
imp 2831 83
+ 188 8
= 1539 2833
imp 2834 83
all 2835
imp 2836 83
imp 2832 2837
imp 2827 2838
+ 1786 0
= 2840 210
imp 2841 83
all 2842
imp 2843 83
+ 1788 0
+ 210 8
= 2845 2846
imp 2847 83
all 2848
imp 2849 83
imp 92 2850
imp 2844 2851
all 2852
+ 111 206
+ 2854 0
= 2855 96
imp 2856 83
all 2857
imp 2858 83
+ 2854 20
+ 2860 0
= 2861 119
imp 2862 83
all 2863
imp 2864 83
imp 92 2865
imp 2859 2866
all 2867
all 2868
spec 128 45 288
spec 2869 11 2870
spec 2853 263 2871
spec 2839 20 2872
= 112 8
imp 2874 83
all 2875
imp 2876 83
= 2823 119
imp 2878 83
all 2879
imp 2880 83
imp 2877 2881
imp 1396 2882
spec 1415 20 1417
spec 2883 0 2884
= 0 8
spec 94 0 288
spec 93 8 2887
refl 8
law 2889
subst 1462 8 0 288 2890
mp 2886 2888 2891
mp 158 2885 2892
imp 1029 2877
spec 94 20 288
spec 2894 0 2895
refl 0
law 2897
subst 2886 0 20 288 2898
mp 187 2896 2899
mp 105 2893 2900
mp 2822 2873 2901
imp 1775 2832
spec 94 263 288
spec 2903 20 2904
mp 1463 2905 288
mp 2817 2902 2906
mp 1525 2812 2907
mp 1516 1518 2908
intro 2909
mp 1495 1509 2910
mp 116 1490 2911
= 1497 96
imp 2913 83
all 2914
imp 2915 83
imp 2916 83
= 245 8
imp 2918 83
all 2919
imp 2920 83
imp 2921 83
imp 2922 1485
spec 184 96 288
spec 2923 20 2924
mp 2917 2925 2910
mp 1406 2912 2926
intro 2927
intro 2928
intro 2929
gen 2930
gen 2931
gen 2932
gen 2933
spec 1477 207 2934
spec 1470 111 2935
spec 1461 8 2936
spec 1454 0 2937
mp 88 2938 288
mp 284 2939 288
mp 264 2940 288
intro 2941
mp 262 288 288
mp 264 2942 2943
mp 287 288 2944
intro 2945
mp 289 1449 2946
intro 2947
dne 2948
intro 2949
mp 256 288 288
mp 257 2950 2951
intro 2952
= 229 8
imp 2954 83
all 2955
imp 2956 83
imp 2957 83
= 11 206
imp 2959 83
all 2960
imp 2961 83
imp 2958 2962
spec 184 111 288
spec 2963 207 2964
mp 286 2965 288
mp 256 2953 2966
mp 287 288 2967
intro 2968
= 111 206
= 277 206
imp 2971 1451
imp 2970 2972
imp 1486 2973
= 8 290
= 277 290
imp 2976 1457
imp 2975 2977
imp 88 2978
all 2979
= 8 1464
= 277 1464
imp 2982 1465
imp 2981 2983
imp 88 2984
all 2985
all 2986
= 8 96
= 277 96
imp 2989 1471
imp 2988 2990
imp 88 2991
all 2992
all 2993
all 2994
+ 314 111
s 2996
+ 2997 0
= 2998 2996
imp 2999 83
all 3000
imp 3001 83
+ 16 96
spec 143 3003 288
+ 1533 263
+ 3005 0
= 3006 2996
imp 3007 83
all 3008
imp 3009 83
= 2998 3005
imp 3011 83
all 3012
imp 3013 83
+ 332 207
s 3015
+ 3016 0
+ 1786 250
= 3017 3018
imp 3019 83
all 3020
imp 3021 83
+ 3018 0
= 3023 8
imp 3024 83
all 3025
imp 3026 83
= 3017 8
imp 3028 83
all 3029
imp 3030 83
imp 3027 3031
imp 3022 3032
+ 351 206
s 3034
+ 3035 0
= 3036 20
imp 3037 83
all 3038
imp 3039 83
= 3036 8
imp 3041 83
all 3042
imp 3043 83
imp 92 3044
imp 3040 3045
all 3046
+ 1519 277
s 3003
spec 109 3049 288
spec 3047 3048 3050
spec 3033 3003 3051
+ 3049 1
= 3053 3048
spec 3012 1 288
+ 2997 1
= 3056 0
+ 199 782
+ 375 3058
+ 55 3059
= 0 3005
= 3005 0
+ 199 404
+ 375 3063
+ 51 3064
+ 55 2083
+ 3065 3066
+ 3064 2083
= 3068 3059
+ 405 419
+ 390 3070
+ 3071 2089
+ 405 792
+ 390 3073
= 3072 3074
+ 51 3071
+ 55 2089
+ 3076 3077
+ 55 3074
= 3078 3079
imp 3075 3080
imp 389 3081
+ 420 433
+ 403 3083
+ 3084 2099
= 3085 8
+ 51 3084
+ 55 2099
+ 3087 3088
= 3089 412
imp 3086 3090
imp 389 3091
all 3092
+ 1633 1
+ 627 3094
+ 418 3095
+ 3096 2110
= 3097 8
+ 51 3096
+ 55 2110
+ 3099 3100
= 3101 217
imp 3098 3102
imp 417 3103
all 3104
all 3105
* 54 290
+ 3107 1
+ 1616 3108
+ 432 3109
+ 3110 96
= 3111 8
+ 51 3110
+ 3113 437
= 3114 217
imp 3112 3115
imp 417 3116
all 3117
all 3118
all 3119
spec 453 3064 466
spec 3120 2083 3121
spec 3106 54 3122
spec 3093 3059 3123
spec 3082 0 3124
mp 389 3125 472
+ 3063 1582
= 3127 3058
+ 3070 1590
= 3129 3073
+ 55 3070
+ 3131 2143
+ 55 3073
= 3132 3133
imp 3130 3134
imp 475 3135
+ 3083 1605
= 3137 8
+ 55 3083
+ 3139 2151
= 3140 412
imp 3138 3141
imp 475 3142
all 3143
+ 3095 1621
= 3145 8
+ 55 3095
+ 3147 2160
= 3148 217
imp 3146 3149
imp 488 3150
all 3151
all 3152
+ 3109 96
= 3154 8
+ 55 3109
+ 3156 496
= 3157 217
imp 3155 3158
imp 488 3159
all 3160
all 3161
all 3162
spec 512 3063 525
spec 3163 1582 3164
spec 3153 54 3165
spec 3144 3058 3166
spec 3136 8 3167
mp 475 3168 531
= 407 782
= 422 792
+ 424 619
= 3172 1187
imp 3171 3173
imp 646 3174
+ 433 628
= 3176 8
+ 436 631
= 3178 653
imp 3177 3179
imp 646 3180
all 3181
+ 3094 1620
= 3183 8
+ 51 3094
+ 3185 1718
= 3186 217
imp 3184 3187
imp 658 3188
all 3189
all 3190
+ 3108 96
= 3192 8
+ 51 3108
+ 3194 496
= 3195 217
imp 3193 3196
imp 658 3197
all 3198
all 3199
all 3200
spec 680 404 681
spec 3201 406 3202
spec 3191 1 3203
spec 3182 782 3204
spec 3175 20 3205
mp 646 3206 687
spec 482 96 529
mp 475 3208 531
mp 389 3209 472
mp 3170 3207 3210
mp 3128 3169 3211
mp 3069 3126 3212
= 277 3066
= 1519 3065
+ 382 3071
= 1533 3216
= 263 0
+ 3216 0
= 3005 3219
imp 3218 3220
imp 3217 3221
= 3018 11
imp 1775 3223
imp 1787 3224
all 3225
= 2854 8
= 2860 11
imp 187 3228
imp 3227 3229
all 3230
all 3231
spec 194 1519 288
spec 3232 277 3233
spec 3226 3065 3234
spec 3222 3066 3235
= 1533 0
+ 382 3063
+ 51 3238
+ 2082 3239
+ 2081 3238
= 3241 3064
+ 199 3070
+ 2088 3243
= 3244 3071
+ 51 3243
+ 2092 3246
= 3247 3076
imp 3245 3248
imp 646 3249
+ 405 3083
+ 2098 3251
= 3252 8
+ 51 3251
+ 2102 3254
= 3255 653
imp 3253 3256
imp 646 3257
all 3258
+ 420 3095
+ 2109 3260
= 3261 8
+ 51 3260
+ 2113 3263
= 3264 217
imp 3262 3265
imp 658 3266
all 3267
all 3268
spec 2131 3238 2132
spec 3269 1 3270
spec 3259 3064 3271
spec 3250 0 3272
mp 646 3273 687
+ 1799 3063
= 3275 3063
+ 1806 3070
= 3277 3070
+ 51 3070
+ 2142 3279
= 3280 3131
imp 3278 3281
imp 475 3282
+ 1816 3083
= 3284 8
+ 51 3083
+ 2150 3286
= 3287 412
imp 3285 3288
imp 475 3289
all 3290
+ 1827 3095
= 3292 8
+ 51 3095
+ 2159 3294
= 3295 217
imp 3293 3296
imp 488 3297
all 3298
all 3299
spec 2174 3063 2175
spec 3300 54 3301
spec 3291 3063 3302
spec 3283 8 3303
mp 475 3304 531
= 963 404
= 970 419
+ 796 424
= 3308 424
imp 3307 3309
imp 646 3310
+ 978 433
= 3312 8
+ 1909 436
= 3314 653
imp 3313 3315
imp 646 3316
all 3317
+ 1617 3094
= 3319 8
+ 1917 3185
= 3321 217
imp 3320 3322
imp 658 3323
all 3324
all 3325
spec 2202 404 2203
spec 3326 1 3327
spec 3318 404 3328
spec 3311 20 3329
mp 646 3330 687
spec 998 96 1019
mp 389 3332 472
mp 646 3333 687
mp 3306 3331 3334
mp 3276 3305 3335
mp 3242 3274 3336
= 96 3239
= 1533 2216
imp 1486 3339
imp 2215 3340
= 207 0
= 1786 11
imp 3342 3343
imp 186 3344
all 3345
spec 554 96 555
spec 3346 2082 3347
spec 3341 3239 3348
mp 2213 3349 2255
+ 382 3243
= 0 3351
= 3351 0
spec 6 96 288
+ 1 3238
+ 1 3243
= 3356 5
= 3243 0
+ 1 3063
+ 1 3070
= 3360 5
= 3070 0
+ 1 404
+ 1 419
= 3364 5
= 419 0
+ 96 1
add0 96
law 3368
= 419 2
spec 56 96 288
refl 404
law 3372
subst 3370 403 96 3371 3373
subst 3366 3367 96 3369 3374
refl 3363
law 3376
subst 3365 404 96 3375 3377
+ 0 419
= 3070 3379
refl 3063
law 3381
subst 3380 199 1 2000 3382
subst 3362 3363 494 3378 3383
subst 3362 494 96 3354 3384
refl 3359
law 3386
subst 3361 3063 96 3385 3387
+ 0 3070
= 3243 3389
refl 3238
law 3391
subst 3390 382 1 745 3392
subst 3358 3359 494 3388 3393
subst 3358 494 96 3354 3394
refl 3355
law 3396
subst 3357 3238 96 3395 3397
+ 0 3243
= 3351 3399
refl 3239
law 3401
subst 3400 51 1 581 3402
subst 3353 3355 494 3398 3403
subst 3353 494 96 3354 3404
subst 3352 3239 96 3405 3402
mp 3338 3350 3406
subst 3237 3240 3065 3337 3407
mp 3215 3236 3408
+ 1801 2084
+ 1800 2083
= 3411 2083
+ 1807 2089
= 3413 2089
+ 1810 2093
= 3415 3077
imp 3414 3416
imp 475 3417
+ 1817 2099
= 3419 8
+ 1820 2103
= 3421 412
imp 3420 3422
imp 475 3423
all 3424
+ 1828 2110
= 3426 8
+ 1831 2114
= 3428 217
imp 3427 3429
imp 488 3430
all 3431
all 3432
spec 1850 2083 1851
spec 3433 54 3434
spec 3425 2083 3435
spec 3418 0 3436
mp 475 3437 531
+ 1861 2143
= 3439 2143
imp 2141 3440
imp 646 3441
+ 1868 2151
= 3443 653
imp 2149 3444
imp 646 3445
all 3446
+ 1876 2160
= 3448 217
imp 2158 3449
imp 658 3450
all 3451
all 3452
spec 1892 1582 1893
spec 3453 1 3454
spec 3447 1582 3455
spec 3442 8 3456
mp 646 3457 687
mp 2139 3458 2209
mp 3412 3438 3459
= 263 1964
imp 711 3461
imp 1963 3462
= 250 11
imp 711 3464
imp 40 3465
all 3466
spec 193 54 1034
spec 3467 1801 3468
spec 3463 2084 3469
mp 1961 3470 2026
mp 2212 3471 2283
subst 3218 3410 3066 3460 3472
mp 3214 3409 3473
subst 3062 3067 3060 3213 3474
refl 3048
law 3476
subst 3061 3048 3060 3475 3477
+ 3060 2291
+ 3059 1800
= 3480 3059
+ 3074 1807
= 3482 3074
+ 3079 2297
= 3484 3079
imp 3483 3485
imp 475 3486
+ 420 803
+ 403 3488
+ 3489 1817
= 3490 8
+ 55 3489
+ 3492 2307
= 3493 412
imp 3491 3494
imp 475 3495
all 3496
+ 1633 54
+ 627 3498
+ 418 3499
+ 3500 1828
= 3501 8
+ 55 3500
+ 3503 2318
= 3504 217
imp 3502 3505
imp 488 3506
all 3507
all 3508
+ 3107 54
+ 1616 3510
+ 432 3511
+ 3512 96
= 3513 8
+ 55 3512
+ 3515 496
= 3516 217
imp 3514 3517
imp 488 3518
all 3519
all 3520
all 3521
spec 512 3059 525
spec 3522 1800 3523
spec 3509 54 3524
spec 3497 3059 3525
spec 3487 0 3526
mp 475 3527 531
+ 3058 1799
= 3529 3058
+ 3073 1806
= 3531 3073
+ 3133 1861
= 3533 3133
imp 3532 3534
imp 475 3535
+ 3488 1816
= 3537 8
+ 55 3488
+ 3539 1868
= 3540 412
imp 3538 3541
imp 475 3542
all 3543
+ 3499 1827
= 3545 8
+ 55 3499
+ 3547 1876
= 3548 217
imp 3546 3549
imp 488 3550
all 3551
all 3552
+ 3511 96
= 3554 8
+ 55 3511
+ 3556 496
= 3557 217
imp 3555 3558
imp 488 3559
all 3560
all 3561
all 3562
spec 512 3058 525
spec 3563 1799 3564
spec 3553 54 3565
spec 3544 3058 3566
spec 3536 8 3567
mp 475 3568 531
= 783 782
= 793 792
+ 1187 796
= 3572 1187
imp 3571 3573
imp 646 3574
+ 803 978
= 3576 8
+ 51 803
+ 3578 1909
= 3579 653
imp 3577 3580
imp 646 3581
all 3582
+ 3498 1617
= 3584 8
+ 51 3498
+ 3586 1917
= 3587 217
imp 3585 3588
imp 658 3589
all 3590
all 3591
+ 3510 96
= 3593 8
+ 51 3510
+ 3595 496
= 3596 217
imp 3594 3597
imp 658 3598
all 3599
all 3600
all 3601
spec 680 782 681
spec 3602 606 3603
spec 3592 1 3604
spec 3583 782 3605
spec 3575 20 3606
mp 646 3607 687
spec 823 96 843
mp 475 3609 531
mp 475 3610 531
mp 3570 3608 3611
mp 3530 3569 3612
mp 3481 3528 3613
= 3049 3060
+ 375 3074
= 2997 3616
+ 3616 0
= 3056 3618
imp 852 3619
imp 3617 3620
= 3016 8
+ 3016 1
= 3623 11
imp 852 3624
imp 3622 3625
all 3626
= 3035 8
+ 3035 20
= 3629 11
imp 187 3630
imp 3628 3631
all 3632
all 3633
spec 194 3049 288
spec 3634 1 3635
spec 3627 3060 3636
spec 3621 2291 3637
= 2997 0
+ 54 3003
+ 54 2996
= 3641 0
+ 55 3064
+ 2084 3643
+ 2083 3064
= 3645 3059
+ 2089 3071
= 3647 3074
+ 55 3071
+ 2093 3649
= 3650 3079
imp 3648 3651
imp 389 3652
+ 2099 3084
= 3654 8
+ 55 3084
+ 2103 3656
= 3657 412
imp 3655 3658
imp 389 3659
all 3660
+ 2110 3096
= 3662 8
+ 55 3096
+ 2114 3664
= 3665 217
imp 3663 3666
imp 417 3667
all 3668
all 3669
spec 2502 3064 2503
spec 3670 54 3671
spec 3661 3059 3672
spec 3653 0 3673
mp 389 3674 472
+ 1582 3063
= 3676 3058
+ 1590 3070
= 3678 3073
+ 2143 3131
= 3680 3133
imp 3679 3681
imp 389 3682
+ 1605 3083
= 3684 8
+ 2151 3139
= 3686 412
imp 3685 3687
imp 389 3688
all 3689
+ 1621 3095
= 3691 8
+ 2160 3147
= 3693 217
imp 3692 3694
imp 417 3695
all 3696
all 3697
spec 2544 3063 2545
spec 3698 54 3699
spec 3690 3058 3700
spec 3683 8 3701
mp 389 3702 472
= 889 782
= 897 792
= 1243 1187
imp 3705 3706
imp 646 3707
+ 628 433
= 3709 8
+ 631 436
= 3711 653
imp 3710 3712
imp 646 3713
all 3714
+ 1620 3094
= 3716 8
+ 1718 3185
= 3718 217
imp 3717 3719
imp 658 3720
all 3721
all 3722
+ 2565 496
= 3724 217
imp 2409 3725
imp 658 3726
all 3727
all 3728
all 3729
spec 680 406 681
spec 3730 404 3731
spec 3723 1 3732
spec 3715 782 3733
spec 3708 20 3734
mp 646 3735 687
spec 914 96 934
mp 389 3737 472
mp 475 3738 531
mp 3704 3736 3739
mp 3677 3703 3740
mp 3646 3675 3741
= 3003 3643
= 2996 0
= 3641 2586
imp 3744 3745
imp 2584 3746
= 3015 0
+ 54 3015
= 3749 11
imp 3748 3750
imp 699 3751
all 3752
spec 705 3003 706
spec 3753 2084 3754
spec 3747 3643 3755
mp 2212 3756 2283
+ 2600 3239
+ 2606 3246
= 3759 3649
imp 3245 3760
imp 475 3761
+ 2613 3254
= 3763 412
imp 3253 3764
imp 475 3765
all 3766
+ 2621 3263
= 3768 217
imp 3262 3769
imp 488 3770
all 3771
all 3772
spec 2635 3238 2636
spec 3773 54 3774
spec 3767 3064 3775
spec 3762 0 3776
mp 475 3777 531
mp 3242 3778 3336
= 16 2600
= 314 2665
= 2996 2667
imp 1486 3782
imp 3781 3783
= 332 8
= 3015 11
imp 3342 3786
imp 3785 3787
all 3788
= 351 8
+ 351 20
= 3791 11
imp 187 3792
imp 3790 3793
all 3794
all 3795
spec 194 16 288
spec 3796 96 3797
spec 3789 2600 3798
spec 3784 3239 3799
+ 1801 2082
+ 1800 2081
= 3802 2081
+ 1807 2088
= 3804 2088
+ 1810 2092
= 3806 2606
imp 3805 3807
imp 475 3808
+ 1817 2098
= 3810 8
+ 1820 2102
= 3812 412
imp 3811 3813
imp 475 3814
all 3815
+ 1828 2109
= 3817 8
+ 1831 2113
= 3819 217
imp 3818 3820
imp 488 3821
all 3822
all 3823
spec 1850 2081 1851
spec 3824 54 3825
spec 3816 2081 3826
spec 3809 0 3827
mp 475 3828 531
+ 1861 2142
= 3830 2142
imp 2726 3831
imp 389 3832
+ 1868 2150
= 3834 412
imp 2732 3835
imp 389 3836
all 3837
+ 1876 2159
= 3839 217
imp 2739 3840
imp 417 3841
all 3842
all 3843
+ 1885 437
= 3845 217
imp 1884 3846
imp 417 3847
all 3848
all 3849
all 3850
spec 453 1799 466
spec 3851 1799 3852
spec 3844 54 3853
spec 3838 1799 3854
spec 3833 8 3855
mp 389 3856 472
mp 2724 3857 2771
mp 3803 3829 3858
= 314 1964
imp 187 3860
imp 1963 3861
spec 1033 1801 1035
spec 3862 2082 3863
mp 1961 3864 2026
mp 2213 3865 2255
subst 940 3801 2600 3859 3866
mp 3780 3800 3867
mp 3338 3868 3406
subst 3744 3758 3643 3779 3869
mp 3743 3757 3870
subst 3642 3644 3060 3742 3871
spec 197 3003 288
subst 3639 3640 3060 3872 3873
mp 3615 3638 3874
mp 2430 3875 2806
subst 3057 3479 3060 3614 3876
subst 3057 3060 3048 3478 3877
mp 3054 3055 3878
intro 3879
mp 3014 3052 3880
+ 263 0
= 3882 111
imp 3883 83
all 3884
imp 3885 83
= 2823 314
imp 3887 83
all 3888
imp 3889 83
= 2840 332
imp 3891 83
all 3892
imp 3893 83
= 2813 8
imp 3895 83
all 3896
imp 3897 83
+ 332 8
= 3023 3899
imp 3900 83
all 3901
imp 3902 83
imp 3898 3903
imp 3894 3904
= 2855 351
imp 3906 83
all 3907
imp 3908 83
+ 351 8
= 2861 3910
imp 3911 83
all 3912
imp 3913 83
imp 92 3914
imp 3909 3915
all 3916
+ 207 290
+ 3918 0
= 3919 96
imp 3920 83
all 3921
imp 3922 83
+ 3918 20
+ 3924 0
= 3925 119
imp 3926 83
all 3927
imp 3928 83
imp 92 3929
imp 3923 3930
all 3931
all 3932
spec 128 1519 288
spec 3933 16 3934
spec 3917 277 3935
spec 3905 96 3936
= 112 20
imp 3938 83
all 3939
imp 3940 83
= 2840 21
imp 3942 83
all 3943
imp 3944 83
imp 1481 3945
imp 101 3946
spec 126 96 1087
spec 3947 8 3948
imp 187 105
spec 94 8 288
spec 3950 0 3951
mp 88 3952 288
mp 92 3949 3953
imp 1486 1481
spec 94 96 288
spec 3955 8 3956
subst 1462 8 96 288 2890
mp 186 3957 3958
mp 3941 3954 3959
mp 3890 3937 3960
imp 3218 3898
spec 94 277 288
spec 3962 96 3963
mp 2989 3964 288
mp 3886 3961 3965
mp 3010 3881 3966
mp 3002 3004 3967
intro 3968
mp 1495 1509 3969
mp 116 1490 3970
mp 2917 2925 3969
mp 1406 3971 3972
intro 3973
intro 3974
intro 3975
gen 3976
gen 3977
gen 3978
gen 3979
spec 2995 207 3980
spec 2987 111 3981
spec 2980 96 3982
spec 2974 20 3983
mp 1471 3984 288
mp 242 3985 288
mp 251 3986 288
intro 3987
mp 249 288 288
mp 251 3988 3989
mp 287 288 3990
intro 3991
mp 286 2969 3992
intro 3993
dne 3994
intro 3995
imp 1486 241
= 291 290
imp 3998 83
all 3999
imp 4000 83
imp 88 4001
all 4002
= 97 96
imp 4004 83
all 4005
imp 4006 83
imp 88 4007
all 4008
all 4009
= 1098 96
imp 4011 83
all 4012
imp 4013 83
imp 4014 83
spec 1507 20 1508
spec 143 20 288
= 1098 1097
imp 4018 83
all 4019
imp 4020 83
= 1497 1496
imp 4022 83
all 4023
imp 4024 83
imp 1501 1501
imp 4025 4026
= 245 20
imp 4028 83
all 4029
imp 4030 83
imp 92 2921
imp 4031 4032
all 4033
spec 109 130 288
spec 4034 130 4035
spec 4027 20 4036
+ 130 1
= 4038 130
spec 4019 1 288
+ 1097 1
= 4041 0
+ 382 394
+ 51 4043
= 0 1097
= 664 0
+ 51 693
+ 51 537
+ 4047 4048
+ 693 537
= 4050 4043
+ 51 1582
+ 51 3063
+ 4052 4053
+ 51 3058
= 4054 4055
imp 3677 4056
imp 646 4057
= 3678 8
+ 2143 3279
= 4060 653
imp 4059 4061
imp 646 4062
all 4063
+ 2151 3286
= 4065 217
imp 3685 4066
imp 658 4067
all 4068
all 4069
+ 1621 96
= 4071 8
+ 2160 496
= 4073 217
imp 4072 4074
imp 658 4075
all 4076
all 4077
all 4078
spec 680 693 681
spec 4079 537 4080
spec 4070 1 4081
spec 4064 4043 4082
spec 4058 0 4083
mp 646 4084 687
= 1238 1179
imp 3704 4086
imp 646 4087
= 1243 653
imp 898 4089
imp 646 4090
all 4091
= 3711 217
imp 3710 4093
imp 658 4094
all 4095
all 4096
+ 1620 96
= 4098 8
+ 1718 496
= 4100 217
imp 4099 4101
imp 658 4102
all 4103
all 4104
all 4105
spec 680 392 681
spec 4106 391 4107
spec 4097 1 4108
spec 4092 394 4109
spec 4088 8 4110
mp 646 4111 687
spec 914 20 934
mp 389 4113 472
mp 475 4114 531
mp 883 4112 4115
mp 4051 4085 4116
= 20 4048
= 54 4047
+ 2083 0
= 664 4120
imp 1029 4121
imp 2257 4122
+ 54 111
= 4124 11
imp 1486 4125
imp 699 4126
all 4127
spec 705 20 706
spec 4128 4047 4129
spec 4123 4048 4130
spec 714 693 716
= 54 392
spec 720 392 726
spec 2263 54 2269
mp 718 4135 729
mp 4133 4134 4136
mp 694 4132 4137
mp 4119 4131 4138
= 0 3238
= 3238 0
+ 1 537
= 3359 5
= 3063 0
= 3363 5
= 404 0
= 404 2
refl 391
law 4148
subst 4147 390 20 2051 4149
subst 4146 2041 20 2043 4150
refl 564
law 4152
subst 4145 391 20 4151 4153
+ 0 404
= 3063 4155
refl 537
law 4157
subst 4156 382 1 745 4158
subst 4144 564 2031 4154 4159
subst 4144 2031 20 2032 4160
refl 4142
law 4162
subst 4143 537 20 4161 4163
+ 0 3063
= 3238 4165
refl 4048
law 4167
subst 4166 51 1 581 4168
subst 4141 4142 2031 4164 4169
subst 4141 2031 20 2032 4170
subst 4140 4048 20 4171 4168
mp 4118 4139 4172
subst 4046 4049 4044 4117 4173
spec 197 20 288
subst 1223 700 4044 4174 4175
refl 130
law 4177
subst 4045 130 4044 4176 4178
+ 382 597
+ 51 4180
+ 4044 4181
+ 4043 4180
= 4183 4043
+ 51 1799
+ 4055 4185
= 4186 4055
imp 3530 4187
imp 646 4188
= 3531 8
+ 51 3073
+ 4191 1861
= 4192 653
imp 4190 4193
imp 646 4194
all 4195
+ 51 3488
+ 4197 1868
= 4198 217
imp 3538 4199
imp 658 4200
all 4201
all 4202
+ 3499 96
= 4204 8
+ 51 3499
+ 4206 496
= 4207 217
imp 4205 4208
imp 658 4209
all 4210
all 4211
all 4212
spec 680 4043 681
spec 4213 4180 4214
spec 4203 1 4215
spec 4196 4043 4216
spec 4189 0 4217
mp 646 4218 687
+ 1179 786
= 4220 1179
imp 3570 4221
imp 646 4222
= 3572 653
imp 794 4224
imp 646 4225
all 4226
= 3579 217
imp 3577 4228
imp 658 4229
all 4230
all 4231
+ 3498 96
= 4233 8
+ 3586 496
= 4235 217
imp 4234 4236
imp 658 4237
all 4238
all 4239
all 4240
spec 680 394 681
spec 4241 597 4242
spec 4232 1 4243
spec 4227 394 4244
spec 4223 8 4245
mp 646 4246 687
spec 823 20 843
mp 475 4248 531
mp 475 4249 531
mp 776 4247 4250
mp 4184 4219 4251
= 1 4181
= 130 4044
+ 382 3058
= 1097 4255
+ 4255 0
= 4041 4257
imp 852 4258
imp 4256 4259
= 1496 8
+ 1496 1
= 4262 11
imp 852 4263
imp 4261 4264
all 4265
= 244 8
+ 244 20
= 4268 11
imp 187 4269
imp 4267 4270
all 4271
all 4272
spec 194 130 288
spec 4273 1 4274
spec 4266 4044 4275
spec 4260 4181 4276
mp 4254 4277 4176
= 1 4180
spec 1048 4180 1049
= 1 597
spec 1053 597 1054
spec 2796 1 2797
mp 1051 4283 1057
mp 4281 4282 4284
mp 4279 4280 4285
mp 4253 4278 4286
subst 4042 4182 4044 4252 4287
subst 4042 4044 130 4179 4288
mp 4039 4040 4289
intro 4290
mp 4021 4037 4291
mp 4014 4292 288
mp 4014 4017 4293
intro 4294
mp 4015 4016 4295
intro 4296
gen 4297
gen 4298
gen 4299
spec 4010 111 4300
spec 4003 96 4301
spec 3997 20 4302
mp 1471 4303 288
mp 283 288 4304
mp 284 3996 4305
intro 4306
imp 1486 4001
+ 1464 0
= 4309 1464
imp 4310 83
all 4311
imp 4312 83
imp 88 4313
all 4314
spec 4010 207 4300
spec 4315 96 4316
spec 4308 20 4317
mp 1471 4318 288
mp 241 288 4319
mp 242 4307 4320
intro 4321
imp 285 83
imp 279 4323
mp 285 288 288
intro 4325
intro 4326
mp 4324 288 4327
intro 4328
dne 4329
mp 285 4322 4330
intro 4331
mp 279 288 288
intro 4333
intro 4334
mp 4324 288 4335
intro 4336
dne 4337
mp 279 4332 4338
intro 4339
imp 272 83
imp 265 4341
mp 272 288 288
intro 4343
intro 4344
mp 4342 288 4345
intro 4346
dne 4347
mp 272 4340 4348
intro 4349
mp 265 288 288
intro 4351
intro 4352
mp 4342 288 4353
intro 4354
dne 4355
mp 265 4350 4356
intro 4357
imp 258 83
imp 252 4359
mp 258 288 288
intro 4361
intro 4362
mp 4360 288 4363
intro 4364
dne 4365
mp 258 4358 4366
intro 4367
mp 252 288 288
intro 4369
intro 4370
mp 4360 288 4371
intro 4372
dne 4373
mp 252 4368 4374
intro 4375
imp 243 83
imp 236 4377
mp 243 288 288
intro 4379
intro 4380
mp 4378 288 4381
intro 4382
dne 4383
mp 243 4376 4384
intro 4385
mp 236 288 288
intro 4387
intro 4388
mp 4378 288 4389
intro 4390
dne 4391
mp 236 4386 4392
intro 4393
intro 4394
intro 4395
intro 4396
intro 4397
intro 4398
gen 4399
gen 4400
gen 4401
gen 4402
gen 4403
gen 4404
intro 4405
* 290 8
+ 4407 207
* 206 8
+ 4409 111
+ 4408 4410
= 4411 0
* 208 0
+ 4413 210
+ 290 206
* 4415 8
+ 207 111
+ 4416 4417
= 4418 0
+ 70 210
* 96 8
+ 4421 4417
+ 4421 0
= 4422 4423
refl 4420
law 4425
subst 4424 210 8 288 4426
+ 64 4417
= 4418 4428
refl 4414
law 4430
subst 4429 208 20 288 4431
subst 4419 4420 217 4427 4432
* 0 207
* 0 206
+ 4435 351
+ 4434 4436
= 0 4418
+ 4434 4435
+ 4439 351
* 8 206
* 8 290
+ 4441 4442
+ 4443 0
+ 4442 0
+ 4441 4445
= 4444 4446
* 20 290
+ 4448 8
+ 4449 0
+ 4448 11
= 4450 4451
all 4452
spec 26 4434 288
spec 4453 4435 4454
spec 4447 351 4455
+ 4439 210
+ 4443 4417
= 4458 4444
+ 0 207
= 266 4460
spec 18 111 288
spec 4461 96 4462
refl 4457
law 4464
subst 4459 210 351 4463 4465
+ 0 4417
= 4418 4467
= 4416 0
+ 207 206
* 4470 0
+ 206 290
* 4472 8
= 4473 0
+ 214 212
+ 4409 4407
= 4476 0
+ 4434 212
+ 4441 4407
+ 4441 0
= 4479 4480
* 290 0
* 0 290
= 4482 4483
spec 66 206 288
spec 4484 0 4485
refl 4478
law 4487
subst 4481 212 4435 4486 4488
+ 0 4407
= 4476 4490
= 212 4435
spec 66 207 288
spec 4492 0 4493
refl 4475
law 4495
subst 4491 214 4434 4494 4496
subst 4477 4478 4439 4489 4497
* 4472 0
+ 212 4482
= 4499 4500
+ 290 8
* 4502 0
+ 4482 59
= 4503 4504
all 4505
spec 80 207 288
spec 4506 206 4507
spec 4501 0 4508
subst 4474 4475 4439 4498 4509
= 4416 64
+ 0 290
= 291 4512
spec 18 206 288
spec 4513 207 4514
refl 4413
law 4516
subst 4511 208 4470 4515 4517
subst 4469 4471 4439 4510 4518
subst 4468 4413 4439 4519 4431
subst 4419 4457 4440 4466 4520
subst 4419 4440 4437 4456 4521
subst 4438 4414 4437 4522 4431
+ 4435 111
+ 4434 96
+ 4524 4525
+ 4442 207
+ 4441 111
+ 4527 4528
= 4529 0
+ 4434 351
+ 4435 4531
+ 4442 4480
= 4533 4446
* 20 1464
+ 4535 11
+ 4535 0
+ 8 4537
= 4536 4538
all 4539
spec 37 4435 288
spec 4540 4434 4541
spec 4534 351 4542
+ 111 4525
+ 4435 4544
+ 207 4528
+ 4442 4546
= 4547 4445
= 4546 0
+ 4434 210
+ 4441 4417
= 4551 4480
refl 4550
law 4553
subst 4552 210 351 4463 4554
+ 207 4480
+ 4441 266
= 4556 4557
+ 206 11
+ 8 237
= 4559 4560
all 4561
spec 37 111 288
spec 4562 4434 4563
spec 4558 96 4564
subst 4549 4550 4531 4555 4565
refl 4545
law 4567
subst 4548 4544 4531 4566 4568
+ 4527 0
+ 4442 266
= 4570 4571
+ 4535 8
+ 4573 0
= 4574 4536
all 4575
spec 26 4435 288
spec 4576 111 4577
spec 4572 4525 4578
subst 4530 4545 4532 4569 4579
subst 4530 4532 4437 4543 4580
+ 4524 215
+ 4527 4410
= 4583 4570
+ 0 111
= 4410 4585
refl 215
law 4587
subst 4586 214 4434 4494 4588
refl 4582
law 4590
subst 4584 215 4525 4589 4591
+ 0 4410
= 4411 4593
= 4408 4460
refl 213
law 4596
subst 4595 212 4435 4486 4597
refl 216
law 4599
subst 4594 213 4524 4598 4600
subst 4412 4582 4526 4592 4601
subst 4412 4526 4437 4581 4602
subst 4412 4437 4414 4523 4603
subst 4412 4414 217 4433 4604
intro 4605
intro 4606
gen 4607
gen 4608
gen 4609
gen 4610
gen 4611
gen 4612
gen 4613
mp 227 4406 4614
intro 4615
+ 405 8
= 0 4617
= 4617 0
spec 6 0 288
= 4617 16
refl 200
law 4622
subst 4621 199 1 2000 4623
subst 4619 5 0 4620 4624
subst 4618 200 0 4625 4623
subst 187 0 200 4626 288
intro 4627
gen 4628
gen 4629
gen 4630
mp 205 4616 4631
intro 4632
spec 18 0 288
spec 17 54 4634
= 0 263
s 2
s 567
= 4638 147
refl 4637
law 4640
subst 4639 2 0 737 4641
addS 0 1
law 4643
subst 3218 4637 147 4642 4644
refl 277
law 4646
subst 4636 277 147 4645 4647
subst 539 277 196 4635 4648
gen 4649
mp 198 4633 4650
intro 4651
= 210 0
= 332 28
refl 314
law 4655
subst 4654 20 0 288 4656
+ 0 96
= 210 4658
refl 188
law 4660
subst 4659 96 8 288 4661
subst 4653 314 11 4657 4662
intro 4663
intro 4664
gen 4665
gen 4666
gen 4667
gen 4668
mp 195 4652 4669
intro 4670
imp 158 83
spec 180 0 288
spec 179 8 4673
mp 4672 4674 288
mp 166 288 4675
intro 4676
dne 4677
intro 4678
gen 4679
gen 4680
mp 185 4671 4681
intro 4682
imp 2886 83
spec 169 0 288
spec 168 8 4685
imp 105 83
imp 4687 306
spec 160 8 288
spec 4688 0 4689
mp 154 4690 288
mp 158 4686 4691
subst 2886 0 8 288 2898
mp 88 3952 4693
mp 92 288 4694
intro 4695
mp 4684 4692 4696
intro 4697
gen 4698
gen 4699
mp 181 4683 4700
intro 4701
= 131 20
imp 4703 83
all 4704
imp 4705 83
spec 143 8 288
= 1098 20
imp 4708 83
all 4709
imp 4710 83
imp 92 1102
imp 4711 4712
= 1497 20
imp 4714 83
all 4715
imp 4716 83
imp 92 1501
imp 4717 4718
all 4719
spec 109 9 288
spec 4720 0 4721
spec 4713 8 4722
imp 187 83
imp 4724 1102
imp 105 4725
spec 169 8 288
spec 4726 0 4727
mp 92 4728 288
mp 162 4729 288
mp 166 4723 4730
mp 158 4731 288
mp 4706 4707 4732
intro 4733
dne 4734
intro 4735
intro 4736
gen 4737
gen 4738
mp 174 4702 4739
intro 4740
spec 152 0 288
mp 146 4742 288
spec 2914 0 288
+ 1496 8
= 4745 0
= 0 96
= 0 117
refl 119
law 4749
subst 4748 119 20 288 4750
refl 20
law 4752
subst 4747 20 119 4751 4753
= 4745 112
subst 1462 8 147 288 2890
+ 54 4658
+ 96 147
+ 111 9
= 0 4759
= 4759 0
+ 96 196
+ 111 589
= 4763 0
+ 54 97
+ 54 1408
= 4766 196
= 112 4585
spec 18 96 288
spec 4768 0 4769
refl 4765
law 4771
subst 4767 97 4658 4770 4772
+ 111 196
+ 54 112
= 4774 4775
+ 207 11
+ 8 266
= 4777 4778
all 4779
spec 37 96 288
spec 4780 54 4781
spec 4776 0 4782
subst 4764 4765 4757 4773 4783
= 4759 112
refl 4758
law 4786
subst 4785 147 196 4649 4787
subst 4761 4762 4757 4784 4788
subst 4760 4758 4757 4789 4787
+ 664 0
+ 4124 8
= 4792 0
+ 4124 0
= 4794 4775
+ 589 0
= 4796 1306
all 4797
spec 26 54 288
spec 4798 96 4799
spec 4795 0 4800
subst 4793 4765 4757 4773 4801
= 4745 16
= 1496 0
spec 4768 54 4769
+ 111 54
= 0 4806
= 4806 0
s 3367
+ 111 1
s 4810
= 4811 147
refl 4809
law 4813
subst 4812 3367 96 3369 4814
addS 96 1
law 4816
subst 4808 4809 1097 4815 4817
refl 234
law 4819
subst 4807 234 1097 4818 4820
subst 4804 234 664 4805 4821
refl 1098
law 4823
subst 4803 1097 664 4822 4824
subst 4746 4791 4757 4802 4825
subst 4746 4757 4758 4790 4826
subst 4755 147 8 4756 4827
subst 4746 119 20 4754 4828
mp 4708 4744 4829
intro 4830
mp 2916 288 4831
intro 4832
gen 4833
mp 150 4743 4834
intro 4835
dne 4836
mp 4711 288 4837
intro 4838
= 96 97
subst 2886 0 1 288 2898
= 0 3367
refl 2041
law 4843
subst 4842 2041 20 2043 4844
subst 4840 1 0 4841 4845
subst 1029 28 8 288 4846
mp 40 288 4847
intro 4848
dne 4849
mp 4711 288 4850
intro 4851
mp 146 4839 4852
intro 4853
dne 4854
mp 4711 288 4855
intro 4856
gen 4857
mp 91 288 4858
intro 4859
dne 4860
intro 4861
intro 4862
gen 4863
gen 4864
mp 170 4741 4865
intro 4866
= 11 130
imp 4868 83
all 4869
imp 4870 83
imp 182 4871
all 4872
imp 160 4873
all 4874
imp 86 83
= 11 1
imp 4877 83
all 4878
imp 4879 83
imp 4876 4880
all 4881
ind 160
spec 86 0 288
mp 86 288 4884
intro 4885
dne 4886
intro 4887
gen 4888
mp 4882 4883 4889
= 28 1097
imp 4891 83
all 4892
imp 4893 83
= 11 1496
imp 4895 83
all 4896
imp 4897 83
spec 137 0 288
spec 136 20 4899
imp 2877 83
imp 4901 1506
spec 4902 0 288
= 1497 9
imp 4904 83
all 4905
imp 4906 83
imp 2877 4907
spec 137 20 288
spec 4908 0 4909
mp 105 4910 288
subst 1501 147 8 4756 4911
mp 4711 288 4912
intro 4913
mp 4687 4903 4914
mp 306 4900 4915
subst 4898 147 8 4756 4916
mp 4894 288 4917
intro 4918
gen 4919
mp 150 4743 4920
intro 4921
dne 4922
mp 4871 288 4923
intro 4924
= 11 1097
imp 4926 83
all 4927
imp 4928 83
spec 86 9 288
subst 4929 1 0 4841 4930
mp 4871 288 4931
intro 4932
mp 146 4925 4933
intro 4934
dne 4935
intro 4936
gen 4937
intro 4938
gen 4939
mp 4875 4890 4940
mp 161 4867 4941
intro 4942
= 147 1
imp 4944 83
= 9 147
imp 4946 83
all 4947
imp 4948 83
imp 4945 4949
imp 152 4950
all 4951
imp 1051 83
= 1 147
imp 4954 83
all 4955
imp 4956 83
imp 4953 4957
ind 152
mp 1051 288 1057
intro 4960
dne 4961
intro 4962
mp 4958 4959 4963
= 147 147
spec 4947 0 288
refl 147
law 4967
mp 4965 4966 4968
intro 4969
intro 4970
intro 4971
gen 4972
mp 4952 4964 4973
mp 153 4943 4974
intro 4975
nz 0
law 4977
= 365 567
= 1155 2
= 9 1
imp 4980 4981
+ 0 130
= 4983 16
= 130 8
imp 4984 4985
all 4986
spec 49 147 288
spec 4987 1 4988
spec 4982 8 4989
+ 130 8
= 4991 0
= 0 2041
refl 567
law 4994
subst 4993 567 8 569 4995
subst 4992 8 567 4996 288
= 0 4991
+ 700 8
= 4999 0
= 1307 196
= 28 45
spec 18 8 288
spec 5002 0 5003
refl 1306
law 5005
subst 5001 11 16 5004 5006
+ 700 0
+ 54 28
= 5008 5009
spec 4798 8 4799
spec 5010 0 5011
subst 5000 1306 875 5007 5012
= 4991 16
spec 5002 54 5003
= 0 250
s 2041
= 5017 147
refl 4638
law 5019
subst 5018 567 8 569 5020
addS 8 1
law 5022
subst 1775 4638 9 5021 5023
refl 263
law 5025
subst 5016 263 9 5024 5026
subst 544 263 589 5015 5027
refl 10
law 5029
subst 5014 9 589 5028 5030
subst 4992 4796 875 5013 5031
subst 4998 10 875 5032 5030
+ 8 196
+ 20 589
= 5035 0
+ 20 196
= 5037 5009
+ 96 11
+ 8 97
= 5039 5040
all 5041
spec 37 8 288
spec 5042 54 5043
spec 5038 0 5044
subst 5036 1306 875 5007 5045
= 322 28
subst 5047 147 196 4649 769
subst 379 5034 875 5046 5048
subst 379 875 10 5033 5049
subst 379 10 567 4997 5050
mp 4979 4990 5051
mp 4944 4978 5052
mp 83 288 5053
intro 5054
gen 5055
mp 141 288 5056
intro 5057
dne 5058
intro 5059
gen 5060
mp 144 4976 5061
intro 5062
= 1098 130
imp 5064 83
all 5065
imp 5066 83
spec 5065 0 288
+ 1097 8
= 5069 147
= 0 119
refl 28
law 5072
subst 5071 28 8 288 5073
subst 1462 8 28 5074 2890
= 5069 0
+ 54 45
s 28
s 119
= 0 5079
= 5079 0
+ 45 54
+ 1519 54
= 5083 0
+ 0 700
= 5034 1306
spec 37 0 288
spec 36 54 5087
spec 5086 20 5088
+ 0 250
+ 8 234
= 5091 11
= 97 4658
spec 18 20 288
spec 5093 54 5094
refl 5090
law 5096
subst 5092 250 700 5095 5097
= 2818 5040
spec 26 0 288
spec 25 20 5100
spec 5099 54 5101
subst 5084 5090 5085 5098 5102
subst 5084 5085 5077 5089 5103
s 45
= 0 5083
+ 45 1
s 5107
+ 1519 1
s 5109
= 5110 147
add0 45
law 5112
refl 5108
law 5114
subst 5111 5107 45 5113 5115
addS 45 1
law 5117
subst 5084 5108 5105 5116 5118
refl 5082
law 5120
subst 5106 5082 5105 5119 5121
= 5079 147
spec 5093 0 5094
refl 5078
law 5125
subst 5123 28 45 5124 5126
subst 5081 5105 5082 5122 5127
subst 5081 5082 5077 5104 5128
subst 5080 5078 5077 5129 5126
+ 664 8
= 5131 0
+ 54 119
= 5133 196
refl 5009
law 5135
subst 5134 28 45 5124 5136
= 4791 4765
spec 4798 20 4799
spec 5138 0 5139
subst 5132 5009 5077 5137 5140
= 5069 16
= 0 234
= 4809 147
refl 5017
law 5145
subst 5144 2041 20 2043 5146
addS 20 1
law 5148
subst 1781 5017 130 5147 5149
refl 250
law 5151
subst 5143 250 130 5150 5152
subst 1223 250 700 5095 5153
refl 131
law 5155
subst 5142 130 700 5154 5156
subst 5076 5008 5077 5141 5157
subst 5076 5077 5078 5130 5158
subst 5070 28 8 5075 5159
mp 132 5068 5160
intro 5161
mp 5067 288 5162
intro 5163
gen 5164
mp 91 288 5165
intro 5166
dne 5167
intro 5168
gen 5169
gen 5170
mp 138 5063 5171
intro 5172
+ 207 96
+ 5174 0
= 5175 117
imp 5176 83
all 5177
imp 5178 83
+ 206 111
+ 5180 0
= 5181 5174
imp 5182 83
all 5183
imp 5184 83
+ 5174 11
= 5186 117
spec 5183 11 288
+ 5180 21
= 5189 4658
+ 207 8
+ 206 20
= 0 5192
refl 5191
law 5194
subst 5193 5191 111 288 5195
refl 111
law 5197
subst 1450 111 5191 5196 5198
+ 5192 0
= 5189 5200
= 0 1408
refl 97
law 5203
subst 5202 97 20 288 5204
subst 4747 20 97 5205 4753
= 5189 0
+ 8 1786
+ 0 5208
+ 5191 97
+ 5192 1408
= 0 5211
= 5211 0
+ 8 207
+ 5214 4658
+ 20 206
+ 8 111
+ 5216 5217
= 5218 0
+ 0 1786
+ 8 5220
spec 5042 0 5043
spec 35 1786 5222
+ 207 4658
+ 8 5224
+ 206 5217
+ 20 5226
= 5227 28
= 5226 0
+ 0 5174
+ 8 5180
= 5231 11
+ 0 206
= 237 5233
spec 18 207 288
spec 5234 96 5235
refl 5230
law 5237
subst 5232 5174 1786 5236 5238
+ 290 11
+ 8 291
= 5240 5241
all 5242
spec 37 207 288
spec 5243 0 5244
spec 4561 96 5245
subst 5229 5230 5220 5239 5246
refl 5225
law 5248
subst 5228 5224 5220 5247 5249
+ 5216 0
+ 20 237
= 5251 5252
+ 119 0
= 5254 5039
all 5255
spec 26 8 288
spec 5256 207 5257
spec 5253 4658 5258
subst 5219 5225 5221 5250 5259
subst 5219 5221 5209 5223 5260
+ 5214 97
+ 5216 1408
= 5263 5251
refl 5262
law 5265
subst 5264 97 4658 4770 5266
+ 0 1408
= 5211 5268
spec 5234 8 5235
refl 5210
law 5271
subst 5269 5191 5214 5270 5272
subst 5213 5262 5215 5267 5273
subst 5213 5215 5209 5261 5274
subst 5212 5210 5209 5275 5272
+ 1786 16
+ 2854 314
= 5278 0
+ 0 5214
+ 96 5280
+ 8 5216
+ 111 5282
= 5283 0
+ 96 5214
+ 0 5285
+ 111 5216
+ 8 5287
= 5288 11
+ 111 28
+ 20 112
= 5290 5291
spec 4780 8 4781
spec 5292 207 5293
refl 5286
law 5295
subst 5289 5285 5208 5294 5296
+ 111 11
+ 8 112
= 5298 5299
spec 4780 0 4781
spec 5300 5214 5301
subst 5284 5286 5209 5297 5302
+ 207 16
+ 96 5304
+ 206 314
+ 111 5306
= 5307 112
= 5306 0
+ 0 5191
+ 8 5192
= 5311 11
refl 5310
law 5313
subst 5312 5191 5214 5270 5314
spec 4561 8 5245
subst 5309 5310 5280 5315 5316
refl 5305
law 5318
subst 5308 5304 5280 5317 5319
+ 111 237
= 2855 5321
+ 5191 0
= 5323 4777
all 5324
spec 26 96 288
spec 5325 207 5326
spec 5322 16 5327
subst 5279 5305 5281 5320 5328
subst 5279 5281 5209 5303 5329
+ 1786 11
+ 2854 21
= 5332 2855
refl 5331
law 5334
subst 5333 11 16 5004 5335
+ 0 21
= 5189 5337
refl 5186
law 5339
subst 5338 5174 1786 5236 5340
subst 5207 5331 5277 5336 5341
subst 5207 5277 5209 5330 5342
subst 5207 5209 5210 5276 5343
subst 5201 97 20 5206 5344
subst 5190 5191 111 5199 5345
mp 5187 5188 5346
intro 5347
mp 5185 288 5348
intro 5349
gen 5350
mp 100 288 5351
intro 5352
dne 5353
mp 5179 288 5354
intro 5355
gen 5356
mp 115 288 5357
intro 5358
dne 5359
intro 5360
intro 5361
gen 5362
gen 5363
gen 5364
gen 5365
mp 129 5173 5366
intro 5367
= 5298 20
spec 1073 11 288
+ 207 21
= 5371 0
= 5371 16
= 0 1076
refl 1408
law 5375
subst 5374 1408 96 288 5376
refl 96
law 5378
subst 284 96 1408 5377 5379
+ 0 5217
+ 1408 0
+ 1076 8
= 0 5383
= 5383 0
+ 5217 0
+ 20 207
+ 5387 8
= 5388 0
+ 8 4585
spec 35 111 5222
+ 20 5191
= 5392 28
spec 4461 0 4462
refl 5299
law 5395
subst 5393 112 4585 5394 5396
+ 5387 0
+ 20 266
= 5398 5399
spec 5256 111 5257
spec 5400 0 5401
subst 5389 5299 5390 5397 5402
subst 5389 5390 5381 5391 5403
= 5383 16
spec 4461 8 4462
refl 5382
law 5407
subst 5405 1408 5217 5406 5408
subst 5385 5386 5381 5404 5409
subst 5384 5382 5381 5410 5408
+ 111 16
+ 207 314
= 5413 0
+ 8 1076
= 5415 11
refl 5268
law 5417
subst 5416 1408 5217 5406 5418
spec 4562 0 4563
spec 4779 8 5420
subst 5414 5268 5381 5419 5421
= 5371 266
refl 5298
law 5424
subst 5423 11 16 5004 5425
subst 5372 5412 5381 5422 5426
subst 5372 5381 5382 5411 5427
subst 5373 1408 96 5380 5428
subst 5372 97 20 5206 5429
mp 5369 5370 5430
intro 5431
mp 1075 288 5432
intro 5433
gen 5434
mp 100 288 5435
intro 5436
dne 5437
mp 3941 288 5438
intro 5439
gen 5440
mp 100 288 5441
intro 5442
dne 5443
intro 5444
intro 5445
gen 5446
gen 5447
gen 5448
mp 110 5368 5449
intro 5450
= 567 0
spec 90 1 288
= 2041 0
subst 5454 8 0 288 569
mp 5452 5453 5455
intro 5456
intro 5457
gen 5458
gen 5459
mp 95 5451 5460
intro 5461
spec 84 0 288
mp 6 5463 4620
intro 5464
gen 5465
mp 87 5462 5466
intro 5467
* 188 8
= 5469 0
* 0 21
* 8 188
= 5472 0
* 0 20
+ 5474 64
* 8 96
* 8 20
+ 5476 5477
= 5478 0
+ 70 64
+ 4421 5477
= 5481 4423
spec 66 0 288
spec 65 8 5483
refl 5480
law 5485
subst 5482 64 59 5484 5486
+ 0 5477
= 5478 5488
spec 65 20 5483
refl 5475
law 5491
subst 5489 5474 70 5490 5492
subst 5479 5480 77 5487 5493
* 8 97
+ 5476 59
= 5495 5496
spec 74 0 288
spec 73 20 5498
spec 5497 8 5499
subst 5473 5475 77 5494 5500
* 188 0
* 0 188
= 5502 5503
spec 66 21 288
spec 5504 0 5505
subst 5470 5471 77 5501 5506
gen 5507
gen 5508
gen 5509
mp 81 5468 5510
intro 5511
* 20 365
* 20 147
+ 69 5514
= 5513 5515
imp 72 5516
all 5517
* 8 2
* 8 1
+ 59 5520
= 5519 5521
ind 72
* 20 567
= 5524 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5528 5529
* 20 1
= 0 5531
mul0 8
law 5533
refl 5520
law 5535
subst 5532 5520 1 5534 5536
refl 5527
law 5538
subst 5530 1 5520 5537 5539
= 0 5528
add0 59
law 5542
subst 5541 5527 59 5543 5539
subst 5526 5527 5521 5540 5544
= 5524 70
refl 5519
law 5547
subst 5546 2 0 737 5548
subst 5525 59 5521 5545 5549
mp 5522 5523 5550
* 96 322
= 5552 0
* 20 12
* 96 1107
= 5555 0
+ 68 20
* 96 21
+ 5558 96
= 5559 0
+ 71 20
* 96 20
+ 5562 4421
+ 5563 96
= 5564 0
+ 70 20
+ 69 5566
+ 4421 96
+ 5562 5568
+ 5562 0
= 5569 5570
* 96 9
= 0 5572
mulS 20 0
law 5574
refl 5514
law 5576
subst 5573 5514 5566 5575 5577
refl 5567
law 5579
subst 5571 5566 5514 5578 5580
+ 5563 0
+ 5562 4423
= 5582 5583
* 111 96
+ 5585 8
+ 5586 0
+ 5585 11
= 5587 5588
all 5589
spec 26 69 288
spec 5590 70 5591
spec 5584 20 5592
subst 5565 5567 5515 5581 5593
= 5559 4658
refl 5557
law 5596
subst 5595 68 71 288 5597
subst 5560 5561 5515 5594 5598
mulS 20 11
law 5600
subst 5556 5557 5515 5599 5601
* 96 0
= 5552 5603
addS 8 0
law 5605
refl 5513
law 5607
subst 5604 365 12 5606 5608
subst 5553 5554 5515 5602 5609
intro 5610
gen 5611
mp 5518 5551 5612
gen 5613
gen 5614
mp 75 5512 5615
intro 5616
* 8 147
* 147 8
= 5618 5619
imp 65 5620
all 5621
* 0 1
= 5623 51
ind 65
= 5520 0
= 0 382
refl 51
law 5628
subst 5627 51 1 581 5629
mul0 0
law 5631
subst 5626 1 51 5630 5632
mp 5624 5625 5633
* 20 9
= 5635 0
+ 59 8
+ 69 20
= 5638 0
+ 64 8
* 9 20
= 0 5641
spec 62 0 288
spec 61 8 5643
refl 5619
law 5645
subst 5642 5619 5640 5644 5646
= 5638 45
refl 5637
law 5649
subst 5648 59 64 288 5650
subst 5639 5640 5619 5647 5651
mulS 8 0
law 5653
subst 5636 5637 5619 5652 5654
intro 5655
gen 5656
mp 5622 5634 5657
gen 5658
mp 67 5617 5659
intro 5660
* 9 147
+ 5618 147
= 5662 5663
imp 61 5664
all 5665
* 147 1
+ 5623 1
= 5667 5668
ind 61
* 9 1
= 5671 0
+ 5520 1
= 0 5673
add0 5623
law 5675
refl 5668
law 5677
subst 5674 5668 5623 5676 5678
= 0 5520
refl 5623
law 5681
subst 5680 5623 1 5632 5682
subst 852 5623 5668 5679 5683
mul0 147
law 5685
subst 5672 1 5668 5684 5686
mp 5669 5670 5687
* 130 9
= 5689 0
+ 58 9
* 130 8
+ 5692 130
= 5693 0
+ 60 9
+ 69 8
+ 5696 130
= 5697 0
+ 60 8
s 5699
+ 5696 20
s 5701
= 5702 0
+ 5637 0
s 5704
+ 5638 8
s 5706
= 5707 0
+ 5637 147
+ 5638 9
= 5710 1155
= 0 5635
refl 5618
law 5713
subst 5712 5618 5637 5654 5714
refl 5709
law 5716
subst 5711 5637 5618 5715 5717
= 0 5710
addS 5637 0
law 5720
subst 5719 5709 5705 5721 5717
subst 5708 5709 5663 5718 5722
= 5702 147
+ 5696 0
+ 5529 8
= 5725 5726
+ 5562 8
+ 5728 0
+ 5570 8
= 5729 5730
all 5731
spec 32 59 288
spec 5732 0 5733
spec 5727 8 5734
refl 5700
law 5736
subst 5724 5699 5704 5735 5737
subst 5703 5705 5663 5723 5738
addS 60 8
law 5740
subst 5698 5700 5663 5739 5741
= 5693 4983
refl 5691
law 5744
subst 5743 58 60 288 5745
subst 5694 5695 5663 5742 5746
mulS 9 0
law 5748
subst 5690 5691 5663 5747 5749
intro 5750
gen 5751
mp 5666 5688 5752
gen 5753
mp 63 5661 5754
intro 5755
* 54 147
= 5757 147
imp 56 5758
all 5759
* 54 1
= 5761 1
ind 56
mul0 54
law 5764
mp 5762 5763 5765
* 54 9
= 5767 0
= 376 0
s 476
s 380
= 5771 0
s 55
s 375
= 5774 147
refl 5773
law 5776
subst 5775 55 0 288 5777
= 5771 147
add0 55
law 5780
refl 5770
law 5782
subst 5779 476 55 5781 5783
subst 5772 5773 147 5778 5784
addS 55 1
law 5786
subst 5769 5770 147 5785 5787
mulS 54 0
law 5789
subst 5768 479 147 5788 5790
intro 5791
gen 5792
mp 5760 5766 5793
mp 57 5756 5794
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
= 592 0
add0 51
law 5810
subst 5809 51 1 288 5811
mulS 1 0
law 5813
subst 5808 647 1 5812 5814
intro 5815
gen 5816
mp 5800 5806 5817
mp 53 5796 5818
intro 5819
= 97 28
imp 5821 1471
= 112 11
imp 5823 549
all 5824
spec 43 20 288
spec 5825 8 5826
spec 5822 0 5827
= 119 0
spec 17 8 4634
subst 1798 16 11 5830 288
subst 5829 45 11 5831 5124
mp 39 5828 5832
intro 5833
gen 5834
gen 5835
gen 5836
mp 50 5820 5837
intro 5838
+ 20 147
= 5840 365
imp 5841 40
imp 41 5842
all 5843
= 567 2
imp 5845 88
ind 41
subst 5454 2 0 737 288
subst 187 567 0 5848 4996
intro 5849
mp 5846 5847 5850
= 5078 12
inj 28 11
law 5853
+ 96 9
= 5855 0
subst 5856 365 12 5606 288
= 0 5855
addS 20 0
law 5859
refl 5840
law 5861
subst 5858 5840 5078 5860 5862
subst 5081 5840 12 5857 5863
mp 5852 5854 5864
mp 39 288 5865
intro 5866
intro 5867
gen 5868
mp 5844 5851 5869
gen 5870
gen 5871
mp 44 5839 5872
intro 5873
+ 96 21
= 5875 0
= 2833 0
+ 314 0
+ 332 0
+ 20 97
= 5879 5880
spec 5256 20 5257
spec 5881 0 5882
= 2833 16
spec 5093 8 5094
refl 22
law 5886
subst 5884 21 314 5885 5887
subst 5877 5878 34 5883 5888
= 0 2833
+ 96 28
= 1407 5891
= 5382 5298
all 5893
spec 26 20 288
spec 5894 8 5895
spec 5892 0 5896
subst 5890 22 23 5897 5887
subst 5876 22 34 5889 5898
gen 5899
gen 5900
gen 5901
mp 38 5874 5902
intro 5903
+ 20 16
+ 119 20
= 0 5906
spec 5894 0 5895
spec 5255 8 5908
refl 29
law 5910
subst 5907 29 5905 5909 5911
= 5875 97
refl 23
law 5914
subst 5913 11 16 5004 5915
subst 5876 5905 29 5912 5916
subst 5877 23 29 5917 5897
gen 5918
gen 5919
gen 5920
mp 33 5904 5921
intro 5922
+ 21 147
+ 20 365
= 5924 5925
imp 24 5926
all 5927
+ 11 1
+ 8 2
= 5929 5930
ind 24
+ 21 1
= 5933 0
= 21 28
= 0 567
refl 2
law 5937
subst 5936 2 0 737 5938
refl 11
law 5940
subst 5935 0 2 5939 5941
add0 11
law 5943
subst 5934 11 5930 5942 5944
mp 5931 5932 5945
+ 188 9
= 5947 0
s 22
s 2833
= 5950 0
s 23
s 5875
= 5953 0
+ 20 12
+ 96 1107
= 5956 97
subst 378 365 12 5606 769
refl 5955
law 5959
subst 5957 12 365 5958 5960
= 0 5956
addS 20 11
law 5963
subst 5962 5955 5952 5964 5960
subst 5954 5955 5925 5961 5965
= 5950 147
refl 5949
law 5968
subst 5967 22 23 288 5969
subst 5951 5952 5925 5966 5970
addS 21 0
law 5972
subst 5948 5949 5925 5971 5973
intro 5974
gen 5975
mp 5928 5946 5976
gen 5977
gen 5978
mp 27 5923 5979
intro 5980
+ 147 8
= 365 5982
imp 17 5983
all 5984
= 2 5
ind 17
= 0 561
refl 5
law 5989
subst 5988 5 0 4620 5990
subst 5452 0 5 5991 737
mp 5986 5987 5992
+ 9 20
= 0 5994
spec 14 0 288
spec 13 8 5996
refl 5982
law 5998
subst 5995 5982 366 5997 5999
= 1107 147
refl 12
law 6002
subst 6001 11 16 288 6003
subst 1305 366 5982 6000 6004
subst 379 12 5982 6005 5606
intro 6006
gen 6007
mp 5985 5993 6008
gen 6009
mp 19 5981 6010
intro 6011
+ 9 147
s 365
= 6013 6014
imp 13 6015
all 6016
+ 147 1
= 6018 4637
ind 13
+ 9 1
= 6021 0
subst 4946 0 2 5939 4968
add0 147
law 6024
subst 6022 147 4637 6023 6025
mp 6019 6020 6026
+ 130 9
= 6028 0
s 10
s 4991
= 6031 0
s 12
s 1107
= 6034 147
refl 6033
law 6036
subst 6035 12 365 5958 6037
= 6031 147
refl 6030
law 6040
subst 6039 10 12 288 6041
subst 6032 6033 6014 6038 6042
addS 9 0
law 6044
subst 6029 6030 6014 6043 6045
intro 6046
gen 6047
mp 6017 6027 6048
gen 6049
mp 15 6012 6050
intro 6051
+ 1 147
= 6053 147
imp 6 6054
all 6055
ind 6
mp 646 6057 743
+ 1 9
= 6059 0
s 5
s 561
= 6062 147
refl 6061
law 6064
subst 6063 5 0 288 6065
addS 1 0
law 6067
subst 6060 6061 147 6066 6068
intro 6069
gen 6070
mp 6056 6058 6071
mp 7 6052 6072
intro 6073
gen 737
mp 4 6074 6075"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n0) → False)) → False) → ((n2 + (Nat.succ 0)) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n0) → False)) → False) → (n2 = n0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → ((n3 + (Nat.succ 0)) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n3 = n0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → ((n4 + (Nat.succ 0)) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n4 = n1)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n1) → False)) → False) → ((n5 + (Nat.succ 0)) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n1) → False)) → False) → (n5 = n1)) → False)) → False) → ((n2 = n3) → ((n4 = n5) → (n0 = n1))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n0)) → ((n2 + (Nat.succ 0)) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n0)) → (n2 = n0))) → ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((n3 + (Nat.succ 0)) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n3 = n0))) → ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → ((n4 + (Nat.succ 0)) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n4 = n1))) → ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n1)) → ((n5 + (Nat.succ 0)) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n1)) → (n5 = n1))) → ((n2 = n3) → ((n4 = n5) → (n0 = n1))))))))))))) :=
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
