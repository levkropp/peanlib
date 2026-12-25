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
= 13 10
= 2 10
imp 26 27
imp 25 28
all 29
all 30
all 31"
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
= 229 20
imp 230 83
all 231
imp 232 83
+ 0 54
= 234 8
imp 233 235
= 28 96
imp 237 83
all 238
imp 239 83
= 0 8
imp 240 241
= 11 1
imp 243 83
all 244
imp 245 83
hyp
spec 173 0 247
spec 172 1 248
= 196 8
imp 250 83
all 251
imp 252 83
imp 253 83
imp 254 246
spec 184 1 247
spec 255 0 256
+ 1 20
+ 258 8
s 259
+ 260 0
= 261 259
imp 262 83
all 263
imp 264 83
+ 1 8
+ 266 0
spec 143 267 247
+ 21 54
+ 269 0
= 270 259
imp 271 83
all 272
imp 273 83
= 261 269
imp 275 83
all 276
imp 277 83
+ 1 96
+ 279 20
s 280
+ 281 0
+ 188 54
= 282 283
imp 284 83
all 285
imp 286 83
+ 283 0
= 288 8
imp 289 83
all 290
imp 291 83
= 282 8
imp 293 83
all 294
imp 295 83
imp 292 296
imp 287 297
+ 1 111
+ 299 96
s 300
+ 301 0
= 302 20
imp 303 83
all 304
imp 305 83
= 302 8
imp 307 83
all 308
imp 309 83
imp 92 310
imp 306 311
all 312
+ 11 54
s 267
spec 109 315 247
spec 313 314 316
spec 298 267 317
+ 315 1
= 319 314
spec 276 1 247
+ 260 1
= 322 0
* 54 8
+ 199 54
+ 324 325
+ 55 326
= 0 269
= 269 0
+ 199 1
+ 324 330
+ 55 331
* 1 8
+ 333 325
+ 51 334
+ 332 335
+ 331 334
= 337 326
+ 54 1
= 339 54
* 54 20
* 1 96
+ 342 1
+ 341 343
+ 342 54
+ 199 345
+ 344 346
+ 341 345
= 347 348
+ 55 344
+ 51 346
+ 350 351
+ 55 348
= 352 353
imp 349 354
imp 340 355
* 54 96
* 1 111
+ 358 1
+ 357 359
+ 358 54
+ 342 361
+ 360 362
= 363 8
+ 55 360
+ 51 362
+ 365 366
+ 55 8
= 367 368
imp 364 369
imp 340 370
all 371
= 339 20
* 54 111
* 1 207
+ 375 1
+ 374 376
+ 375 54
+ 358 378
+ 377 379
= 380 8
+ 55 377
+ 51 379
+ 382 383
= 384 217
imp 381 385
imp 373 386
all 387
all 388
* 54 207
* 1 206
+ 391 1
+ 390 392
+ 393 96
= 394 8
+ 55 393
+ 51 96
+ 396 397
= 398 217
imp 395 399
imp 373 400
all 401
all 402
all 403
+ 55 111
+ 405 397
= 406 217
imp 211 407
imp 373 408
all 409
all 410
all 411
all 412
+ 54 207
= 414 20
+ 405 215
= 416 217
imp 211 417
imp 415 418
all 419
all 420
all 421
all 422
all 423
spec 226 54 247
spec 424 1 425
spec 413 331 426
spec 404 334 427
spec 389 54 428
spec 372 326 429
spec 356 0 430
spec 3 54 247
mp 340 431 432
+ 330 325
= 434 325
+ 343 345
= 436 345
+ 55 343
+ 51 345
+ 438 439
+ 55 345
= 440 441
imp 437 442
imp 340 443
+ 359 361
= 445 8
+ 55 359
+ 51 361
+ 447 448
= 449 368
imp 446 450
imp 340 451
all 452
+ 376 378
= 454 8
+ 55 376
+ 51 378
+ 456 457
= 458 217
imp 455 459
imp 373 460
all 461
all 462
+ 392 96
= 464 8
+ 55 392
+ 466 397
= 467 217
imp 465 468
imp 373 469
all 470
all 471
all 472
spec 413 330 426
spec 473 325 474
spec 463 54 475
spec 453 325 476
spec 444 8 477
mp 340 478 432
+ 1 54
= 480 54
+ 1 1
= 482 1
+ 51 1
+ 51 54
+ 484 485
= 486 485
imp 481 487
imp 483 488
= 480 8
+ 51 8
= 486 491
imp 490 492
imp 483 493
all 494
= 482 20
= 486 217
imp 490 497
imp 496 498
all 499
all 500
= 279 8
+ 484 397
= 503 217
imp 502 504
imp 496 505
all 506
all 507
all 508
+ 51 111
+ 510 397
= 511 217
imp 211 512
imp 496 513
all 514
all 515
all 516
all 517
+ 1 207
= 519 20
+ 510 215
= 521 217
imp 211 522
imp 520 523
all 524
all 525
all 526
all 527
all 528
spec 226 1 247
spec 529 1 530
spec 518 1 531
spec 509 54 532
spec 501 1 533
spec 495 54 534
spec 489 20 535
spec 3 1 247
mp 483 536 537
spec 6 54 247
mp 481 538 539
mp 435 479 540
mp 338 433 541
= 54 335
= 11 332
+ 324 344
= 21 545
= 54 0
+ 545 0
= 269 548
imp 547 549
imp 546 550
= 188 8
= 283 11
imp 547 553
imp 552 554
all 555
+ 210 20
= 557 11
imp 187 558
imp 211 559
all 560
all 561
spec 194 11 247
spec 562 54 563
spec 556 332 564
spec 551 335 565
= 21 0
+ 51 331
+ 333 330
+ 55 569
+ 568 570
+ 331 569
= 572 331
+ 199 343
+ 344 574
= 575 344
+ 51 344
+ 55 574
+ 577 578
= 579 350
imp 576 580
imp 481 581
+ 342 359
+ 360 583
= 584 8
+ 51 360
+ 55 583
+ 586 587
= 588 368
imp 585 589
imp 481 590
all 591
= 480 20
+ 358 376
+ 377 594
= 595 8
+ 51 377
+ 55 594
+ 597 598
= 599 217
imp 596 600
imp 593 601
all 602
all 603
+ 51 393
+ 55 96
+ 605 606
= 607 217
imp 395 608
imp 593 609
all 610
all 611
all 612
+ 510 606
= 614 217
imp 211 615
imp 593 616
all 617
all 618
all 619
all 620
spec 529 54 530
spec 621 331 622
spec 613 569 623
spec 604 54 624
spec 592 331 625
spec 582 0 626
mp 481 627 539
+ 330 330
= 629 330
+ 343 343
= 631 343
+ 51 343
+ 438 633
= 634 438
imp 632 635
imp 340 636
+ 359 359
= 638 8
+ 51 359
+ 447 640
= 641 368
imp 639 642
imp 340 643
all 644
+ 376 376
= 646 8
+ 51 376
+ 456 648
= 649 217
imp 647 650
imp 373 651
all 652
all 653
spec 473 330 474
spec 654 54 655
spec 645 330 656
spec 637 8 657
mp 340 658 432
+ 484 484
= 660 484
imp 483 661
imp 483 662
= 482 8
= 660 491
imp 664 665
imp 483 666
all 667
= 660 217
imp 664 669
imp 496 670
all 671
all 672
spec 509 1 532
spec 673 1 674
spec 668 1 675
spec 663 20 676
mp 483 677 537
mp 483 678 537
mp 630 659 679
mp 573 628 680
= 0 570
= 8 568
+ 333 344
= 20 684
+ 684 0
= 21 686
imp 88 687
imp 685 688
= 111 8
= 117 11
imp 187 691
imp 690 692
all 693
all 694
spec 194 8 247
spec 695 0 696
spec 192 568 697
spec 689 570 698
= 0 684
= 684 0
spec 6 8 247
+ 1 331
+ 1 344
= 704 5
= 344 0
+ 8 1
add0 8
law 708
+ 8 330
+ 20 343
= 711 28
= 343 0
add0 1
law 714
= 343 2
spec 52 20 247
refl 330
law 718
subst 716 199 1 717 719
subst 713 482 1 715 720
refl 710
law 722
subst 712 330 1 721 723
+ 0 343
= 344 725
spec 56 8 247
refl 331
law 728
subst 726 324 8 727 729
subst 706 710 707 724 730
subst 706 707 8 709 731
refl 703
law 733
subst 705 331 8 732 734
+ 0 344
= 684 736
spec 52 0 247
refl 568
law 739
subst 737 51 1 738 740
subst 701 703 266 735 741
subst 701 266 8 702 742
subst 700 568 8 743 740
mp 683 699 744
+ 324 574
= 0 746
= 746 0
add0 0
law 749
+ 0 569
+ 8 574
= 752 11
= 574 0
+ 1 330
+ 1 343
= 756 5
refl 755
law 758
subst 757 330 1 721 759
= 574 725
spec 52 8 247
refl 569
law 763
subst 761 333 1 762 764
subst 754 755 482 760 765
subst 754 482 1 715 766
refl 751
law 768
subst 753 569 1 767 769
+ 0 574
= 746 771
spec 56 0 247
refl 570
law 774
subst 772 55 0 773 775
subst 748 751 2 770 776
subst 748 2 0 750 777
subst 747 570 0 778 775
mp 682 745 779
subst 567 571 332 681 780
mp 544 566 781
= 339 0
+ 51 569
+ 335 784
+ 334 569
= 786 334
+ 346 574
= 788 346
+ 51 574
+ 351 790
= 791 351
imp 789 792
imp 483 793
+ 362 583
= 795 8
+ 51 583
+ 366 797
= 798 491
imp 796 799
imp 483 800
all 801
+ 379 594
= 803 8
+ 51 594
+ 383 805
= 806 217
imp 804 807
imp 496 808
all 809
all 810
+ 391 54
+ 375 812
+ 813 96
= 814 8
+ 51 813
+ 816 397
= 817 217
imp 815 818
imp 496 819
all 820
all 821
all 822
spec 518 334 531
spec 823 569 824
spec 811 1 825
spec 802 334 826
spec 794 0 827
mp 483 828 537
+ 325 330
= 830 325
+ 345 343
= 832 345
+ 439 633
= 834 439
imp 833 835
imp 483 836
+ 361 359
= 838 8
+ 448 640
= 840 491
imp 839 841
imp 483 842
all 843
+ 378 376
= 845 8
+ 457 648
= 847 217
imp 846 848
imp 496 849
all 850
all 851
+ 812 96
= 853 8
+ 51 812
+ 855 397
= 856 217
imp 854 857
imp 496 858
all 859
all 860
all 861
spec 518 325 531
spec 862 330 863
spec 852 1 864
spec 844 325 865
spec 837 8 866
mp 483 867 537
+ 485 484
= 869 485
imp 340 870
imp 483 871
= 339 8
= 869 491
imp 873 874
imp 483 875
all 876
= 869 217
imp 873 878
imp 496 879
all 880
all 881
+ 54 96
= 883 8
+ 485 397
= 885 217
imp 884 886
imp 496 887
all 888
all 889
all 890
spec 518 54 531
spec 891 1 892
spec 882 1 893
spec 877 54 894
spec 872 20 895
mp 483 896 537
mp 340 897 432
mp 831 868 898
mp 787 829 899
= 1 784
+ 333 346
= 54 902
= 1 0
+ 902 0
= 339 905
imp 904 906
imp 903 907
= 54 8
= 339 11
imp 904 910
imp 909 911
all 912
+ 54 20
= 914 11
imp 187 915
imp 909 916
all 917
all 918
spec 194 54 247
spec 919 1 920
spec 913 335 921
spec 908 784 922
= 54 334
+ 333 0
= 54 925
imp 547 926
spec 204 0 247
spec 203 54 928
spec 927 334 929
= 54 325
= 54 200
imp 547 932
+ 342 0
= 8 934
imp 88 935
all 936
spec 204 8 247
spec 937 54 938
spec 933 325 939
= 54 54
= 54 934
imp 547 942
+ 358 0
= 8 944
imp 88 945
all 946
spec 204 20 247
spec 947 54 948
spec 943 54 949
refl 54
law 951
mp 941 950 952
mp 931 940 953
mp 924 930 954
mp 543 923 955
= 1 569
= 1 925
imp 904 958
spec 203 1 928
spec 959 569 960
= 1 330
= 1 200
imp 904 963
spec 937 1 938
spec 964 330 965
= 1 1
= 1 934
imp 904 968
spec 947 1 948
spec 969 1 970
refl 1
law 972
mp 967 971 973
mp 962 966 974
mp 957 961 975
mp 901 956 976
subst 783 785 335 900 977
spec 197 1 247
subst 547 339 335 978 979
mp 543 782 980
subst 329 336 327 542 981
refl 314
law 983
subst 328 314 327 982 984
+ 327 784
+ 326 569
= 987 326
+ 348 574
= 989 348
+ 353 790
= 991 353
imp 990 992
imp 340 993
+ 357 361
+ 995 583
= 996 8
+ 55 995
+ 998 797
= 999 368
imp 997 1000
imp 340 1001
all 1002
+ 374 378
+ 1004 594
= 1005 8
+ 55 1004
+ 1007 805
= 1008 217
imp 1006 1009
imp 373 1010
all 1011
all 1012
+ 390 812
+ 1014 96
= 1015 8
+ 55 1014
+ 1017 397
= 1018 217
imp 1016 1019
imp 373 1020
all 1021
all 1022
all 1023
spec 413 326 426
spec 1024 569 1025
spec 1013 54 1026
spec 1003 326 1027
spec 994 0 1028
mp 340 1029 432
+ 441 633
= 1031 441
imp 833 1032
imp 340 1033
+ 55 361
+ 1035 640
= 1036 368
imp 839 1037
imp 340 1038
all 1039
+ 55 378
+ 1041 648
= 1042 217
imp 846 1043
imp 373 1044
all 1045
all 1046
+ 55 812
+ 1048 397
= 1049 217
imp 854 1050
imp 373 1051
all 1052
all 1053
all 1054
spec 413 325 426
spec 1055 330 1056
spec 1047 54 1057
spec 1040 325 1058
spec 1034 8 1059
mp 340 1060 432
mp 831 1061 898
mp 988 1030 1062
= 315 327
+ 324 348
= 260 1065
+ 1065 0
= 322 1067
imp 904 1068
imp 1066 1069
= 281 8
+ 281 1
= 1072 11
imp 904 1073
imp 1071 1074
all 1075
= 301 8
+ 301 20
= 1078 11
imp 187 1079
imp 1077 1080
all 1081
all 1082
spec 194 315 247
spec 1083 1 1084
spec 1076 327 1085
spec 1070 784 1086
= 260 0
+ 54 267
+ 54 259
= 1090 0
+ 335 332
+ 334 331
= 1093 326
+ 346 344
= 1095 348
+ 351 350
= 1097 353
imp 1096 1098
imp 481 1099
+ 362 360
= 1101 8
+ 366 365
= 1103 368
imp 1102 1104
imp 481 1105
all 1106
+ 379 377
= 1108 8
+ 383 382
= 1110 217
imp 1109 1111
imp 593 1112
all 1113
all 1114
+ 816 606
= 1116 217
imp 815 1117
imp 593 1118
all 1119
all 1120
all 1121
spec 621 334 622
spec 1122 331 1123
spec 1115 54 1124
spec 1107 326 1125
spec 1100 0 1126
mp 481 1127 539
+ 439 438
= 1129 441
imp 833 1130
imp 481 1131
+ 448 447
= 1133 368
imp 839 1134
imp 481 1135
all 1136
+ 457 456
= 1138 217
imp 846 1139
imp 593 1140
all 1141
all 1142
+ 855 606
= 1144 217
imp 854 1145
imp 593 1146
all 1147
all 1148
all 1149
spec 621 325 622
spec 1150 330 1151
spec 1143 54 1152
spec 1137 325 1153
spec 1132 8 1154
mp 481 1155 539
mp 831 1156 898
mp 1094 1128 1157
= 267 332
= 259 0
= 1090 905
imp 1160 1161
imp 903 1162
= 280 0
+ 54 280
= 1165 11
imp 1164 1166
imp 909 1167
all 1168
spec 919 267 920
spec 1169 335 1170
spec 1163 332 1171
mp 543 1172 955
= 266 568
= 258 684
= 259 686
imp 88 1176
imp 1175 1177
= 280 11
imp 187 1179
imp 502 1180
all 1181
= 299 8
+ 299 20
= 1184 11
imp 187 1185
imp 1183 1186
all 1187
all 1188
spec 194 266 247
spec 1189 0 1190
spec 1182 568 1191
spec 1178 570 1192
= 258 0
+ 784 568
+ 569 331
= 1196 331
+ 574 344
= 1198 344
+ 790 577
= 1200 577
imp 1199 1201
imp 483 1202
+ 583 360
= 1204 8
+ 797 586
= 1206 491
imp 1205 1207
imp 483 1208
all 1209
+ 594 377
= 1211 8
+ 805 597
= 1213 217
imp 1212 1214
imp 496 1215
all 1216
all 1217
+ 375 392
+ 1219 96
= 1220 8
+ 51 1219
+ 1222 397
= 1223 217
imp 1221 1224
imp 496 1225
all 1226
all 1227
all 1228
spec 518 569 531
spec 1229 331 1230
spec 1218 1 1231
spec 1210 331 1232
spec 1203 0 1233
mp 483 1234 537
+ 633 438
= 1236 438
imp 632 1237
imp 481 1238
+ 640 447
= 1240 368
imp 639 1241
imp 481 1242
all 1243
+ 648 456
= 1245 217
imp 647 1246
imp 593 1247
all 1248
all 1249
+ 51 392
+ 1251 606
= 1252 217
imp 465 1253
imp 593 1254
all 1255
all 1256
all 1257
spec 621 330 622
spec 1258 330 1259
spec 1250 54 1260
spec 1244 330 1261
spec 1239 8 1262
mp 481 1263 539
mp 630 1264 679
mp 1197 1235 1265
+ 333 574
= 1 1267
+ 1267 0
= 258 1269
imp 187 1270
imp 1268 1271
= 1 8
= 96 0
= 279 11
imp 1274 1275
imp 1273 1276
all 1277
= 258 11
imp 187 1279
imp 1273 1280
all 1281
all 1282
spec 194 1 247
spec 1283 8 1284
spec 1278 784 1285
spec 1272 568 1286
mp 901 1287 976
mp 683 1288 744
subst 1194 1195 568 1266 1289
mp 1174 1193 1290
mp 682 1291 779
subst 1160 571 332 681 1292
mp 1159 1173 1293
subst 1091 1092 327 1158 1294
spec 197 267 247
subst 1088 1089 327 1295 1296
mp 1064 1087 1297
mp 901 1298 976
subst 323 986 327 1063 1299
subst 323 327 314 985 1300
mp 320 321 1301
intro 1302
mp 278 318 1303
= 22 258
imp 1305 83
all 1306
imp 1307 83
+ 188 0
= 1309 279
imp 1310 83
all 1311
imp 1312 83
+ 279 8
= 288 1314
imp 1315 83
all 1316
imp 1317 83
imp 253 1318
imp 1313 1319
+ 210 0
= 1321 299
imp 1322 83
all 1323
imp 1324 83
+ 557 0
+ 299 8
= 1326 1327
imp 1328 83
all 1329
imp 1330 83
imp 92 1331
imp 1325 1332
all 1333
+ 207 111
+ 1335 0
= 1336 96
imp 1337 83
all 1338
imp 1339 83
+ 1335 20
+ 1341 0
= 1342 119
imp 1343 83
all 1344
imp 1345 83
imp 92 1346
imp 1340 1347
all 1348
all 1349
spec 128 11 247
spec 1350 266 1351
spec 1334 54 1352
spec 1320 0 1353
= 28 1
imp 1355 83
all 1356
imp 1357 83
= 97 1
imp 1359 83
all 1360
imp 1361 83
= 1309 266
imp 1363 83
all 1364
imp 1365 83
imp 92 1366
imp 1362 1367
= 112 1
imp 1369 83
all 1370
imp 1371 83
= 118 266
imp 1373 83
all 1374
imp 1375 83
imp 92 1376
imp 1372 1377
all 1378
+ 207 0
= 1380 96
imp 1381 83
all 1382
imp 1383 83
+ 207 20
+ 1385 0
= 1386 119
imp 1387 83
all 1388
imp 1389 83
imp 92 1390
imp 1384 1391
all 1392
all 1393
spec 128 8 247
spec 1394 1 1395
spec 1379 0 1396
spec 1368 8 1397
= 8 1
imp 187 105
spec 94 8 247
spec 1400 1 1401
mp 1399 1402 247
mp 1358 1398 1403
spec 94 0 247
spec 93 8 1405
mp 241 1406 247
mp 158 1404 1407
mp 1308 1354 1408
mp 253 1409 247
mp 274 1304 1410
mp 265 268 1411
intro 1412
mp 254 257 1413
mp 246 249 1414
= 10 1
imp 1416 83
all 1417
imp 1418 83
imp 1419 83
spec 184 0 247
spec 183 1 1421
= 196 1
imp 1423 83
all 1424
imp 1425 83
spec 143 1 247
= 196 9
imp 1428 83
all 1429
imp 1430 83
= 196 130
imp 1432 83
all 1433
imp 1434 83
imp 166 253
imp 1435 1436
= 196 20
imp 1438 83
all 1439
imp 1440 83
imp 92 253
imp 1441 1442
all 1443
spec 109 54 247
spec 1444 147 1445
spec 1437 1 1446
= 196 147
spec 1429 0 247
+ 54 8
= 1450 0
+ 55 334
= 0 9
= 9 0
+ 335 570
+ 351 578
+ 55 346
= 1456 1457
imp 789 1458
imp 481 1459
+ 366 587
= 1461 368
imp 796 1462
imp 481 1463
all 1464
+ 383 598
= 1466 217
imp 804 1467
imp 593 1468
all 1469
all 1470
spec 1122 569 1123
spec 1471 54 1472
spec 1465 334 1473
spec 1460 0 1474
mp 481 1475 539
mp 787 1476 899
= 1450 905
imp 88 1478
imp 903 1479
spec 919 0 920
spec 918 335 1481
spec 1480 570 1482
mp 543 1483 955
mp 682 1484 779
subst 1451 1455 1452 1477 1485
spec 197 0 247
subst 1454 196 1452 1486 1487
refl 147
law 1489
subst 1453 147 1452 1488 1490
mp 543 1483 980
mp 682 1492 779
subst 1451 1455 1452 1477 1493
subst 1451 1452 147 1491 1494
mp 1448 1449 1495
intro 1496
mp 1431 1447 1497
mp 1419 1498 247
mp 1426 1427 1499
intro 1500
mp 1420 1422 1501
mp 86 1415 1502
intro 1503
imp 233 83
s 111
+ 1506 0
= 1507 8
imp 1508 83
all 1509
imp 1510 83
imp 1511 83
= 11 111
imp 1513 83
all 1514
imp 1515 83
imp 1512 1516
spec 184 20 247
spec 1517 8 1518
s 258
+ 1520 0
= 1521 258
imp 1522 83
all 1523
imp 1524 83
spec 143 266 247
+ 20 228
+ 1527 0
= 1528 258
imp 1529 83
all 1530
imp 1531 83
= 1521 1527
imp 1533 83
all 1534
imp 1535 83
s 279
+ 1537 0
+ 96 1506
= 1538 1539
imp 1540 83
all 1541
imp 1542 83
+ 1539 0
= 1544 8
imp 1545 83
all 1546
imp 1547 83
= 1538 8
imp 1549 83
all 1550
imp 1551 83
imp 1548 1552
imp 1543 1553
s 299
+ 1555 0
= 1556 20
imp 1557 83
all 1558
imp 1559 83
= 1556 8
imp 1561 83
all 1562
imp 1563 83
imp 92 1564
imp 1560 1565
all 1566
+ 8 130
s 266
spec 109 1569 247
spec 1567 1568 1570
spec 1554 266 1571
+ 1569 20
= 1573 1568
spec 1534 20 247
+ 1520 96
= 1576 0
+ 341 54
+ 324 1578
+ 51 1579
= 0 1527
= 1527 0
+ 333 1578
+ 51 1583
+ 568 1584
+ 331 1583
= 1586 1579
+ 357 54
+ 199 1588
+ 344 1589
+ 341 1588
= 1590 1591
+ 51 1589
+ 577 1593
+ 51 1591
= 1594 1595
imp 1592 1596
imp 483 1597
+ 374 54
+ 342 1599
+ 360 1600
= 1601 8
+ 51 1600
+ 586 1603
= 1604 491
imp 1602 1605
imp 483 1606
all 1607
+ 390 54
+ 358 1609
+ 377 1610
= 1611 8
+ 51 1610
+ 597 1613
= 1614 217
imp 1612 1615
imp 496 1616
all 1617
all 1618
+ 605 397
= 1620 217
imp 395 1621
imp 496 1622
all 1623
all 1624
all 1625
spec 518 331 531
spec 1626 1583 1627
spec 1619 1 1628
spec 1608 1579 1629
spec 1598 0 1630
mp 483 1631 537
+ 330 1578
= 1633 1578
+ 343 1588
= 1635 1588
+ 51 1588
+ 438 1637
+ 55 1588
= 1638 1639
imp 1636 1640
imp 340 1641
+ 359 1599
= 1643 8
+ 51 1599
+ 447 1645
= 1646 368
imp 1644 1647
imp 340 1648
all 1649
+ 376 1609
= 1651 8
+ 51 1609
+ 456 1653
= 1654 217
imp 1652 1655
imp 373 1656
all 1657
all 1658
spec 473 1578 474
spec 1659 54 1660
spec 1650 1578 1661
spec 1642 8 1662
mp 340 1663 432
+ 55 54
+ 484 1665
= 1666 1665
imp 481 1667
imp 481 1668
= 1666 368
imp 490 1670
imp 481 1671
all 1672
= 1666 217
imp 490 1674
imp 593 1675
all 1676
all 1677
+ 484 606
= 1679 217
imp 502 1680
imp 593 1681
all 1682
all 1683
all 1684
spec 621 1 622
spec 1685 54 1686
spec 1678 54 1687
spec 1673 54 1688
spec 1669 20 1689
mp 481 1690 539
mp 481 1691 539
mp 1634 1664 1692
mp 1587 1632 1693
= 130 1584
= 228 0
= 1527 686
imp 1696 1697
imp 685 1698
= 1506 0
= 1539 11
imp 1700 1701
imp 186 1702
all 1703
spec 695 130 696
spec 1704 568 1705
spec 1699 1584 1706
mp 683 1707 744
= 883 0
+ 341 1
+ 333 1710
+ 51 1711
+ 335 1712
+ 334 1711
= 1714 1583
+ 357 1
+ 199 1716
+ 346 1717
= 1718 1589
+ 51 1717
+ 351 1720
= 1721 1593
imp 1719 1722
imp 483 1723
+ 374 1
+ 342 1725
+ 362 1726
= 1727 8
+ 51 1726
+ 366 1729
= 1730 491
imp 1728 1731
imp 483 1732
all 1733
+ 390 1
+ 358 1735
+ 379 1736
= 1737 8
+ 51 1736
+ 383 1739
= 1740 217
imp 1738 1741
imp 496 1742
all 1743
all 1744
spec 823 1711 824
spec 1745 1 1746
spec 1734 1583 1747
spec 1724 0 1748
mp 483 1749 537
+ 325 1710
= 1751 1578
+ 345 1716
= 1753 1588
+ 51 1716
+ 439 1755
= 1756 1637
imp 1754 1757
imp 483 1758
+ 361 1725
= 1760 8
+ 51 1725
+ 448 1762
= 1763 491
imp 1761 1764
imp 483 1765
all 1766
+ 378 1735
= 1768 8
+ 51 1735
+ 457 1770
= 1771 217
imp 1769 1772
imp 496 1773
all 1774
all 1775
spec 862 1710 863
spec 1776 1 1777
spec 1767 1578 1778
spec 1759 8 1779
mp 483 1780 537
+ 55 1
+ 485 1782
= 1783 1665
imp 340 1784
imp 481 1785
= 1783 368
imp 873 1787
imp 481 1788
all 1789
= 1783 217
imp 873 1791
imp 593 1792
all 1793
all 1794
+ 485 606
= 1796 217
imp 884 1797
imp 593 1798
all 1799
all 1800
all 1801
spec 621 54 622
spec 1802 1 1803
spec 1795 54 1804
spec 1790 54 1805
spec 1786 20 1806
mp 481 1807 539
mp 340 1808 432
mp 1752 1781 1809
mp 1715 1750 1810
= 20 1712
= 883 905
imp 1274 1813
imp 903 1814
= 111 0
+ 54 111
= 1817 11
imp 1816 1818
imp 909 1819
all 1820
spec 919 20 920
spec 1821 335 1822
spec 1815 1712 1823
mp 543 1824 955
+ 333 1717
= 0 1826
= 1826 0
spec 6 20 247
+ 1 1711
+ 1 1717
= 1831 5
= 1717 0
+ 1 1710
+ 1 1716
= 1835 5
= 1716 0
+ 20 1
add0 20
law 1839
= 1716 2
spec 56 20 247
refl 1710
law 1843
subst 1841 341 20 1842 1844
subst 1837 1838 20 1840 1845
refl 1834
law 1847
subst 1836 1710 20 1846 1848
+ 0 1716
= 1717 1850
refl 1711
law 1852
subst 1851 333 1 762 1853
subst 1833 1834 258 1849 1854
subst 1833 258 20 1829 1855
refl 1830
law 1857
subst 1832 1711 20 1856 1858
+ 0 1717
= 1826 1860
refl 1712
law 1862
subst 1861 51 1 738 1863
subst 1828 1830 258 1859 1864
subst 1828 258 20 1829 1865
subst 1827 1712 20 1866 1863
mp 1812 1825 1867
subst 1709 1713 1584 1811 1868
spec 197 20 247
subst 1696 914 1584 1869 1870
mp 1695 1708 1871
subst 1582 1585 1580 1694 1872
refl 1568
law 1874
subst 1581 1568 1580 1873 1875
+ 51 326
+ 1877 1712
+ 326 1711
= 1879 1579
+ 348 1717
= 1881 1591
+ 51 348
+ 1883 1720
= 1884 1595
imp 1882 1885
imp 483 1886
+ 995 1726
= 1888 8
+ 51 995
+ 1890 1729
= 1891 491
imp 1889 1892
imp 483 1893
all 1894
+ 1004 1736
= 1896 8
+ 51 1004
+ 1898 1739
= 1899 217
imp 1897 1900
imp 496 1901
all 1902
all 1903
+ 51 1014
+ 1905 397
= 1906 217
imp 1016 1907
imp 496 1908
all 1909
all 1910
all 1911
spec 518 326 531
spec 1912 1711 1913
spec 1904 1 1914
spec 1895 1579 1915
spec 1887 0 1916
mp 483 1917 537
+ 441 1755
= 1919 1639
imp 1754 1920
imp 340 1921
+ 1035 1762
= 1923 368
imp 1761 1924
imp 340 1925
all 1926
+ 1041 1770
= 1928 217
imp 1769 1929
imp 373 1930
all 1931
all 1932
spec 1055 1710 1056
spec 1933 54 1934
spec 1927 1578 1935
spec 1922 8 1936
mp 340 1937 432
mp 1752 1938 1809
mp 1880 1918 1939
= 1569 1877
+ 333 348
= 1520 1942
+ 1942 0
= 1576 1944
imp 1274 1945
imp 1943 1946
= 1537 8
+ 1537 111
= 1949 11
imp 1816 1950
imp 1948 1951
all 1952
= 1555 8
+ 1555 20
= 1955 11
imp 187 1956
imp 1954 1957
all 1958
all 1959
spec 194 1569 247
spec 1960 20 1961
spec 1953 1877 1962
spec 1947 1712 1963
= 1520 0
+ 54 266
+ 54 258
= 1967 0
+ 335 568
+ 351 577
= 1970 1883
imp 1096 1971
imp 483 1972
+ 366 586
= 1974 491
imp 1102 1975
imp 483 1976
all 1977
+ 383 597
= 1979 217
imp 1109 1980
imp 496 1981
all 1982
all 1983
spec 823 331 824
spec 1984 1 1985
spec 1978 326 1986
spec 1973 0 1987
mp 483 1988 537
mp 1094 1989 1157
= 1967 905
imp 1194 1991
imp 903 1992
= 279 0
+ 54 279
= 1995 11
imp 1994 1996
imp 909 1997
all 1998
spec 919 266 920
spec 1999 335 2000
spec 1993 568 2001
mp 543 2002 955
mp 1174 2003 1290
subst 1968 1969 1877 1990 2004
spec 197 266 247
subst 1965 1966 1877 2005 2006
mp 1941 1964 2007
mp 1812 2008 1867
subst 1577 1878 1580 1940 2009
subst 1577 1580 1568 1876 2010
mp 1574 1575 2011
intro 2012
mp 1536 1572 2013
= 1544 266
imp 2015 83
all 2016
imp 2017 83
imp 1511 2018
imp 1362 2019
spec 1379 130 1396
spec 2020 8 2021
mp 1358 2022 1403
mp 233 2023 247
mp 1532 2014 2024
mp 1525 1526 2025
intro 2026
mp 1505 1519 2027
mp 240 247 2028
mp 241 1504 2029
intro 2030
imp 242 83
imp 236 2032
mp 242 247 247
intro 2034
intro 2035
mp 2033 247 2036
intro 2037
dne 2038
mp 242 2031 2039
intro 2040
mp 236 247 247
intro 2042
intro 2043
mp 2033 247 2044
intro 2045
dne 2046
mp 236 2041 2047
intro 2048
intro 2049
gen 2050
gen 2051
gen 2052
intro 2053
v n7
* 2055 8
+ 2056 207
* 206 8
+ 2058 111
+ 2057 2059
= 2060 0
* 208 0
+ 2062 210
+ 2055 206
* 2064 8
+ 2065 1335
= 2066 0
+ 70 210
* 96 8
+ 2069 1335
+ 2069 0
= 2070 2071
refl 2068
law 2073
subst 2072 210 8 247 2074
+ 64 1335
= 2066 2076
refl 2063
law 2078
subst 2077 208 20 247 2079
subst 2067 2068 217 2075 2080
* 0 207
* 0 206
+ 96 111
+ 2083 2084
+ 2082 2085
= 0 2066
+ 2082 2083
+ 2088 2084
* 8 206
* 8 2055
+ 2090 2091
+ 2092 0
+ 2091 0
+ 2090 2094
= 2093 2095
* 20 2055
+ 2097 8
+ 2098 0
+ 2097 11
= 2099 2100
all 2101
spec 26 2082 247
spec 2102 2083 2103
spec 2096 2084 2104
+ 2088 210
+ 2092 1335
= 2107 2093
+ 0 207
= 1380 2109
spec 18 111 247
spec 2110 96 2111
refl 2106
law 2113
subst 2108 210 2084 2112 2114
+ 0 1335
= 2066 2116
= 2065 0
+ 207 206
* 2119 0
+ 206 2055
* 2121 8
= 2122 0
+ 214 212
+ 2058 2056
= 2125 0
+ 2082 212
+ 2090 2056
+ 2090 0
= 2128 2129
* 2055 0
* 0 2055
= 2131 2132
spec 66 206 247
spec 2133 0 2134
refl 2127
law 2136
subst 2130 212 2083 2135 2137
+ 0 2056
= 2125 2139
= 212 2083
spec 66 207 247
spec 2141 0 2142
refl 2124
law 2144
subst 2140 214 2082 2143 2145
subst 2126 2127 2088 2138 2146
* 2121 0
+ 212 2131
= 2148 2149
+ 2055 8
* 2151 0
+ 2131 59
= 2152 2153
all 2154
spec 80 207 247
spec 2155 206 2156
spec 2150 0 2157
subst 2123 2124 2088 2147 2158
= 2065 64
+ 2055 0
+ 0 2055
= 2161 2162
spec 18 206 247
spec 2163 207 2164
refl 2062
law 2166
subst 2160 208 2119 2165 2167
subst 2118 2120 2088 2159 2168
subst 2117 2062 2088 2169 2079
subst 2067 2106 2089 2115 2170
subst 2067 2089 2086 2105 2171
subst 2087 2063 2086 2172 2079
+ 2083 111
+ 2082 96
+ 2174 2175
+ 2091 207
+ 2090 111
+ 2177 2178
= 2179 0
+ 2082 2084
+ 2083 2181
+ 2091 2129
= 2183 2095
v n8
* 20 2185
+ 2186 11
+ 2186 0
+ 8 2188
= 2187 2189
all 2190
spec 37 2083 247
spec 2191 2082 2192
spec 2184 2084 2193
+ 111 2175
+ 2083 2195
+ 207 2178
+ 2091 2197
= 2198 2094
= 2197 0
+ 2082 210
+ 2090 1335
= 2202 2129
refl 2201
law 2204
subst 2203 210 2084 2112 2205
+ 207 2129
+ 2090 1380
= 2207 2208
+ 206 11
+ 206 0
+ 8 2211
= 2210 2212
all 2213
spec 37 111 247
spec 2214 2082 2215
spec 2209 96 2216
subst 2200 2201 2181 2206 2217
refl 2196
law 2219
subst 2199 2195 2181 2218 2220
+ 2177 0
+ 2091 1380
= 2222 2223
+ 2186 8
+ 2225 0
= 2226 2187
all 2227
spec 26 2083 247
spec 2228 111 2229
spec 2224 2175 2230
subst 2180 2196 2182 2221 2231
subst 2180 2182 2086 2194 2232
+ 2174 215
+ 2177 2059
= 2235 2222
+ 0 111
= 2059 2237
refl 215
law 2239
subst 2238 214 2082 2143 2240
refl 2234
law 2242
subst 2236 215 2175 2241 2243
+ 0 2059
= 2060 2245
= 2057 2109
refl 213
law 2248
subst 2247 212 2083 2135 2249
refl 216
law 2251
subst 2246 213 2174 2250 2252
subst 2061 2234 2176 2244 2253
subst 2061 2176 2086 2233 2254
subst 2061 2086 2063 2173 2255
subst 2061 2063 217 2081 2256
intro 2257
intro 2258
gen 2259
gen 2260
gen 2261
gen 2262
gen 2263
gen 2264
gen 2265
mp 227 2054 2266
intro 2267
+ 342 8
= 0 2269
= 2269 0
spec 6 0 247
= 2269 16
refl 200
law 2274
subst 2273 199 1 717 2275
subst 2271 5 0 2272 2276
subst 2270 200 0 2277 2275
subst 187 0 200 2278 247
intro 2279
gen 2280
gen 2281
gen 2282
mp 205 2268 2283
intro 2284
spec 18 0 247
spec 17 54 2286
+ 8 54
= 0 2288
= 2288 0
s 2
s 707
= 2292 147
refl 2291
law 2294
subst 2293 2 0 750 2295
addS 0 1
law 2297
subst 2290 2291 147 2296 2298
refl 234
law 2300
subst 2289 234 147 2299 2301
subst 1454 234 196 2287 2302
gen 2303
mp 198 2285 2304
intro 2305
= 210 0
+ 8 20
+ 20 96
= 2309 28
refl 2308
law 2311
subst 2310 20 0 247 2312
+ 0 96
= 210 2314
refl 188
law 2316
subst 2315 96 8 247 2317
subst 2307 2308 11 2313 2318
intro 2319
intro 2320
gen 2321
gen 2322
gen 2323
gen 2324
mp 195 2306 2325
intro 2326
imp 158 83
spec 180 0 247
spec 179 8 2329
mp 2328 2330 247
mp 166 247 2331
intro 2332
dne 2333
intro 2334
gen 2335
gen 2336
mp 185 2327 2337
intro 2338
imp 241 83
spec 169 0 247
spec 168 8 2341
imp 105 83
= 11 96
imp 2344 83
all 2345
imp 2346 83
imp 2343 2347
spec 160 8 247
spec 2348 0 2349
mp 154 2350 247
mp 158 2342 2351
spec 1400 0 1401
refl 0
law 2354
subst 241 0 8 247 2355
mp 88 2353 2356
mp 92 247 2357
intro 2358
mp 2340 2352 2359
intro 2360
gen 2361
gen 2362
mp 181 2339 2363
intro 2364
= 131 20
imp 2366 83
all 2367
imp 2368 83
spec 143 8 247
= 229 8
imp 2371 83
all 2372
imp 2373 83
imp 92 2374
imp 233 2375
= 1507 20
imp 2377 83
all 2378
imp 2379 83
imp 92 1511
imp 2380 2381
all 2382
spec 109 9 247
spec 2383 0 2384
spec 2376 8 2385
imp 187 83
imp 2387 2374
imp 105 2388
spec 169 8 247
spec 2389 0 2390
mp 92 2391 247
mp 162 2392 247
mp 166 2386 2393
mp 158 2394 247
mp 2369 2370 2395
intro 2396
dne 2397
intro 2398
intro 2399
gen 2400
gen 2401
mp 174 2365 2402
intro 2403
spec 152 0 247
mp 146 2405 247
= 1507 96
imp 2407 83
all 2408
imp 2409 83
spec 2408 0 247
+ 1506 8
= 2412 0
= 0 96
= 0 117
refl 119
law 2416
subst 2415 119 20 247 2417
refl 20
law 2419
subst 2414 20 119 2418 2420
= 2412 112
= 0 20
refl 8
law 2424
subst 2423 8 147 247 2425
+ 54 2314
+ 96 147
+ 111 9
= 0 2429
= 2429 0
+ 96 196
+ 111 1450
= 2433 0
+ 54 97
+ 111 8
+ 54 2436
= 2437 196
= 112 2237
spec 18 96 247
spec 2439 0 2440
refl 2435
law 2442
subst 2438 97 2314 2441 2443
+ 111 196
+ 54 112
= 2445 2446
+ 207 11
+ 8 1380
= 2448 2449
all 2450
spec 37 96 247
spec 2451 54 2452
spec 2447 0 2453
subst 2434 2435 2427 2444 2454
= 2429 112
refl 2428
law 2457
subst 2456 147 196 2303 2458
subst 2431 2432 2427 2455 2459
subst 2430 2428 2427 2460 2458
+ 883 0
+ 1817 8
= 2463 0
+ 1817 0
= 2465 2446
+ 1450 0
+ 54 11
= 2467 2468
all 2469
spec 26 54 247
spec 2470 96 2471
spec 2466 0 2472
subst 2464 2435 2427 2444 2473
= 2412 16
+ 96 54
spec 2439 54 2440
+ 111 54
= 0 2478
= 2478 0
+ 96 1
s 2481
+ 111 1
s 2483
= 2484 147
add0 96
law 2486
refl 2482
law 2488
subst 2485 2481 96 2487 2489
addS 96 1
law 2491
subst 2480 2482 228 2490 2492
refl 2476
law 2494
subst 2479 2476 228 2493 2495
subst 1700 2476 883 2477 2496
refl 229
law 2498
subst 2475 228 883 2497 2499
subst 2413 2462 2427 2474 2500
subst 2413 2427 2428 2461 2501
subst 2422 147 8 2426 2502
subst 2413 119 20 2421 2503
mp 230 2411 2504
intro 2505
mp 2410 247 2506
intro 2507
gen 2508
mp 150 2406 2509
intro 2510
dne 2511
mp 233 247 2512
intro 2513
= 96 97
subst 241 0 1 247 2355
= 0 2481
refl 1838
law 2518
subst 2517 1838 20 1840 2519
subst 2515 1 0 2516 2520
subst 1274 28 8 247 2521
mp 40 247 2522
intro 2523
dne 2524
mp 233 247 2525
intro 2526
mp 146 2514 2527
intro 2528
dne 2529
mp 233 247 2530
intro 2531
gen 2532
mp 91 247 2533
intro 2534
dne 2535
intro 2536
intro 2537
gen 2538
gen 2539
mp 170 2404 2540
intro 2541
= 11 130
imp 2543 83
all 2544
imp 2545 83
imp 182 2546
all 2547
imp 160 2548
all 2549
imp 86 83
imp 2551 246
all 2552
ind 160
spec 86 0 247
mp 86 247 2555
intro 2556
dne 2557
intro 2558
gen 2559
mp 2553 2554 2560
= 28 228
imp 2562 83
all 2563
imp 2564 83
= 11 1506
imp 2566 83
all 2567
imp 2568 83
spec 137 0 247
spec 136 20 2570
= 112 8
imp 2572 83
all 2573
imp 2574 83
imp 2575 83
imp 2576 1516
spec 2577 0 247
= 1507 9
imp 2579 83
all 2580
imp 2581 83
imp 2575 2582
spec 137 20 247
spec 2583 0 2584
mp 105 2585 247
subst 1511 147 8 2426 2586
mp 233 247 2587
intro 2588
mp 2343 2578 2589
mp 2347 2571 2590
subst 2569 147 8 2426 2591
mp 2565 247 2592
intro 2593
gen 2594
mp 150 2406 2595
intro 2596
dne 2597
mp 2546 247 2598
intro 2599
= 11 228
imp 2601 83
all 2602
imp 2603 83
spec 86 9 247
subst 2604 1 0 2516 2605
mp 2546 247 2606
intro 2607
mp 146 2600 2608
intro 2609
dne 2610
intro 2611
gen 2612
intro 2613
gen 2614
mp 2550 2561 2615
mp 161 2542 2616
intro 2617
= 147 1
imp 2619 83
= 9 147
imp 2621 83
all 2622
imp 2623 83
imp 2620 2624
imp 152 2625
all 2626
imp 967 83
= 1 147
imp 2629 83
all 2630
imp 2631 83
imp 2628 2632
ind 152
mp 967 247 973
intro 2635
dne 2636
intro 2637
mp 2633 2634 2638
= 147 147
spec 2622 0 247
mp 2640 2641 1490
intro 2642
intro 2643
intro 2644
gen 2645
mp 2627 2639 2646
mp 153 2618 2647
intro 2648
nz 0
law 2650
+ 8 147
= 2652 707
+ 0 9
= 2654 2
= 9 1
imp 2655 2656
+ 0 130
= 2658 16
= 130 8
imp 2659 2660
all 2661
spec 49 147 247
spec 2662 1 2663
spec 2657 8 2664
+ 20 9
= 2666 0
+ 130 8
= 2668 0
= 0 1838
refl 707
law 2671
subst 2670 707 8 709 2672
subst 2669 8 707 2673 247
+ 54 16
= 0 2668
+ 914 8
= 2677 0
+ 54 21
= 2679 196
= 28 45
spec 18 8 247
spec 2681 0 2682
refl 2468
law 2684
subst 2680 11 16 2683 2685
+ 914 0
+ 54 28
= 2687 2688
spec 2470 8 2471
spec 2689 0 2690
subst 2678 2468 2675 2686 2691
= 2668 16
= 130 0
spec 2681 54 2682
+ 20 54
= 0 2696
= 2696 0
s 1838
= 2699 147
refl 2292
law 2701
subst 2700 707 8 709 2702
addS 8 1
law 2704
subst 2698 2292 9 2703 2705
refl 2288
law 2707
subst 2697 2288 9 2706 2708
subst 2694 2288 1450 2695 2709
refl 10
law 2711
subst 2693 9 1450 2710 2712
subst 2669 2467 2675 2692 2713
subst 2676 10 2675 2714 2712
+ 8 196
+ 20 1450
= 2717 0
+ 20 196
= 2719 2688
+ 96 11
+ 8 97
= 2721 2722
all 2723
spec 37 8 247
spec 2724 54 2725
spec 2720 0 2726
subst 2718 2468 2675 2686 2727
= 2666 28
refl 2652
law 2730
subst 2729 147 196 2303 2731
subst 2667 2716 2675 2728 2732
subst 2667 2675 10 2715 2733
subst 2667 10 707 2674 2734
mp 2653 2665 2735
mp 2619 2651 2736
mp 83 247 2737
intro 2738
gen 2739
mp 141 247 2740
intro 2741
dne 2742
intro 2743
gen 2744
mp 144 2649 2745
intro 2746
= 229 130
imp 2748 83
all 2749
imp 2750 83
spec 2749 0 247
+ 228 8
= 2753 147
= 0 119
refl 28
law 2756
subst 2755 28 8 247 2757
subst 2423 8 28 2758 2425
= 2753 0
+ 54 45
s 28
s 119
= 0 2763
= 2763 0
+ 45 54
+ 8 96
+ 2767 54
= 2768 0
+ 0 914
= 2716 2468
spec 37 0 247
spec 36 54 2772
spec 2771 20 2773
+ 0 2696
+ 8 2476
= 2776 11
= 97 2314
spec 18 20 247
spec 2778 54 2779
refl 2775
law 2781
subst 2777 2696 914 2780 2782
+ 2767 0
= 2784 2722
spec 26 0 247
spec 25 20 2786
spec 2785 54 2787
subst 2769 2775 2770 2783 2788
subst 2769 2770 2761 2774 2789
s 45
= 0 2768
+ 45 1
s 2793
+ 2767 1
s 2795
= 2796 147
add0 45
law 2798
refl 2794
law 2800
subst 2797 2793 45 2799 2801
addS 45 1
law 2803
subst 2769 2794 2791 2802 2804
refl 2766
law 2806
subst 2792 2766 2791 2805 2807
= 2763 147
spec 2778 0 2779
refl 2762
law 2811
subst 2809 28 45 2810 2812
subst 2765 2791 2766 2808 2813
subst 2765 2766 2761 2790 2814
subst 2764 2762 2761 2815 2812
+ 883 8
= 2817 0
+ 54 119
= 2819 196
refl 2688
law 2821
subst 2820 28 45 2810 2822
= 2462 2435
spec 2470 20 2471
spec 2824 0 2825
subst 2818 2688 2761 2823 2826
= 2753 16
= 0 2476
= 2476 0
= 2482 147
refl 2699
law 2832
subst 2831 1838 20 1840 2833
addS 20 1
law 2835
subst 2830 2699 130 2834 2836
refl 2696
law 2838
subst 2829 2696 130 2837 2839
subst 1696 2696 914 2780 2840
refl 131
law 2842
subst 2828 130 914 2841 2843
subst 2760 2687 2761 2827 2844
subst 2760 2761 2762 2816 2845
subst 2754 28 8 2759 2846
mp 132 2752 2847
intro 2848
mp 2751 247 2849
intro 2850
gen 2851
mp 91 247 2852
intro 2853
dne 2854
intro 2855
gen 2856
gen 2857
mp 138 2747 2858
intro 2859
+ 207 96
+ 2861 0
= 2862 117
imp 2863 83
all 2864
imp 2865 83
+ 206 111
+ 2867 0
= 2868 2861
imp 2869 83
all 2870
imp 2871 83
+ 2861 11
= 2873 117
spec 2870 11 247
+ 2867 21
= 2876 2314
+ 207 8
= 0 207
+ 206 20
= 0 2880
refl 2878
law 2882
subst 2881 2878 111 247 2883
refl 111
law 2885
subst 2879 111 2878 2884 2886
+ 2880 0
= 2876 2888
= 0 2436
refl 97
law 2891
subst 2890 97 20 247 2892
subst 2414 20 97 2893 2420
= 2876 0
+ 96 207
+ 8 2896
+ 0 2897
+ 2878 97
+ 2880 2436
= 0 2900
= 2900 0
+ 8 207
+ 2903 2314
+ 20 206
+ 8 111
+ 2905 2906
= 2907 0
+ 0 2896
+ 8 2909
spec 2724 0 2725
spec 35 2896 2911
+ 207 2314
+ 8 2913
+ 206 2906
+ 20 2915
= 2916 28
= 2915 0
+ 0 2861
+ 8 2867
= 2920 11
+ 0 206
= 2211 2922
spec 18 207 247
spec 2923 96 2924
refl 2919
law 2926
subst 2921 2861 2896 2925 2927
+ 2055 11
+ 8 2161
= 2929 2930
all 2931
spec 37 207 247
spec 2932 0 2933
spec 2213 96 2934
subst 2918 2919 2909 2928 2935
refl 2914
law 2937
subst 2917 2913 2909 2936 2938
+ 2905 0
+ 20 2211
= 2940 2941
+ 119 0
= 2943 2721
all 2944
spec 26 8 247
spec 2945 207 2946
spec 2942 2314 2947
subst 2908 2914 2910 2939 2948
subst 2908 2910 2898 2912 2949
+ 2903 97
+ 2905 2436
= 2952 2940
refl 2951
law 2954
subst 2953 97 2314 2441 2955
+ 0 2436
= 2900 2957
spec 2923 8 2924
refl 2899
law 2960
subst 2958 2878 2903 2959 2961
subst 2902 2951 2904 2956 2962
subst 2902 2904 2898 2950 2963
subst 2901 2899 2898 2964 2961
+ 2896 16
+ 111 206
+ 2967 2308
= 2968 0
+ 0 2903
+ 96 2970
+ 8 2905
+ 111 2972
= 2973 0
+ 96 2903
+ 0 2975
+ 111 2905
+ 8 2977
= 2978 11
+ 111 28
+ 20 112
= 2980 2981
spec 2451 8 2452
spec 2982 207 2983
refl 2976
law 2985
subst 2979 2975 2897 2984 2986
+ 111 11
+ 8 112
= 2988 2989
spec 2451 0 2452
spec 2990 2903 2991
subst 2974 2976 2898 2987 2992
+ 207 16
+ 96 2994
+ 206 2308
+ 111 2996
= 2997 112
= 2996 0
+ 0 2878
+ 8 2880
= 3001 11
refl 3000
law 3003
subst 3002 2878 2903 2959 3004
spec 2213 8 2934
subst 2999 3000 2970 3005 3006
refl 2995
law 3008
subst 2998 2994 2970 3007 3009
+ 2967 0
+ 111 2211
= 3011 3012
+ 2878 0
= 3014 2448
all 3015
spec 26 96 247
spec 3016 207 3017
spec 3013 16 3018
subst 2969 2995 2971 3010 3019
subst 2969 2971 2898 2993 3020
+ 2896 11
+ 2967 21
= 3023 3011
refl 3022
law 3025
subst 3024 11 16 2683 3026
+ 0 21
= 2876 3028
refl 2873
law 3030
subst 3029 2861 2896 2925 3031
subst 2895 3022 2966 3027 3032
subst 2895 2966 2898 3021 3033
subst 2895 2898 2899 2965 3034
subst 2889 97 20 2894 3035
subst 2877 2878 111 2887 3036
mp 2874 2875 3037
intro 3038
mp 2872 247 3039
intro 3040
gen 3041
mp 100 247 3042
intro 3043
dne 3044
mp 2866 247 3045
intro 3046
gen 3047
mp 115 247 3048
intro 3049
dne 3050
intro 3051
intro 3052
gen 3053
gen 3054
gen 3055
gen 3056
mp 129 2860 3057
intro 3058
= 112 20
imp 3060 83
all 3061
imp 3062 83
= 2988 20
spec 1382 11 247
+ 207 21
= 3066 0
= 3066 16
= 0 111
= 0 1385
refl 2436
law 3071
subst 3070 2436 96 247 3072
refl 96
law 3074
subst 3069 96 2436 3073 3075
+ 0 2906
+ 2436 0
+ 1385 8
= 0 3079
= 3079 0
+ 2906 0
+ 20 207
+ 3083 8
= 3084 0
+ 8 2237
spec 35 111 2911
+ 20 2878
= 3088 28
spec 2110 0 2111
refl 2989
law 3091
subst 3089 112 2237 3090 3092
+ 3083 0
+ 20 1380
= 3094 3095
spec 2945 111 2946
spec 3096 0 3097
subst 3085 2989 3086 3093 3098
subst 3085 3086 3077 3087 3099
= 3079 16
spec 2110 8 2111
refl 3078
law 3103
subst 3101 2436 2906 3102 3104
subst 3081 3082 3077 3100 3105
subst 3080 3078 3077 3106 3104
+ 111 16
+ 207 2308
= 3109 0
+ 8 1385
= 3111 11
refl 2957
law 3113
subst 3112 2436 2906 3102 3114
spec 2214 0 2215
spec 2450 8 3116
subst 3110 2957 3077 3115 3117
= 3066 1380
refl 2988
law 3120
subst 3119 11 16 2683 3121
subst 3067 3108 3077 3118 3122
subst 3067 3077 3078 3107 3123
subst 3068 2436 96 3076 3124
subst 3067 97 20 2894 3125
mp 3064 3065 3126
intro 3127
mp 1384 247 3128
intro 3129
gen 3130
mp 100 247 3131
intro 3132
dne 3133
mp 3063 247 3134
intro 3135
gen 3136
mp 100 247 3137
intro 3138
dne 3139
intro 3140
intro 3141
gen 3142
gen 3143
gen 3144
mp 110 3059 3145
intro 3146
= 707 0
spec 90 1 247
= 1838 0
subst 3150 8 0 247 709
mp 3148 3149 3151
intro 3152
intro 3153
gen 3154
gen 3155
mp 95 3147 3156
intro 3157
spec 84 0 247
mp 6 3159 2272
intro 3160
gen 3161
mp 87 3158 3162
intro 3163
* 188 8
= 3165 0
* 0 21
* 8 188
= 3168 0
* 0 20
+ 3170 64
* 8 96
* 8 20
+ 3172 3173
= 3174 0
+ 70 64
+ 2069 3173
= 3177 2071
spec 66 0 247
spec 65 8 3179
refl 3176
law 3181
subst 3178 64 59 3180 3182
+ 0 3173
= 3174 3184
spec 65 20 3179
refl 3171
law 3187
subst 3185 3170 70 3186 3188
subst 3175 3176 77 3183 3189
* 8 97
+ 3172 59
= 3191 3192
spec 74 0 247
spec 73 20 3194
spec 3193 8 3195
subst 3169 3171 77 3190 3196
* 188 0
* 0 188
= 3198 3199
spec 66 21 247
spec 3200 0 3201
subst 3166 3167 77 3197 3202
gen 3203
gen 3204
gen 3205
mp 81 3164 3206
intro 3207
* 20 2652
* 20 147
+ 69 3210
= 3209 3211
imp 72 3212
all 3213
* 8 2
* 8 1
+ 59 3216
= 3215 3217
ind 72
* 20 707
= 3220 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3224 3225
* 20 1
= 0 3227
mul0 8
law 3229
refl 3216
law 3231
subst 3228 3216 1 3230 3232
refl 3223
law 3234
subst 3226 1 3216 3233 3235
= 0 3224
add0 59
law 3238
subst 3237 3223 59 3239 3235
subst 3222 3223 3217 3236 3240
= 3220 70
refl 3215
law 3243
subst 3242 2 0 750 3244
subst 3221 59 3217 3241 3245
mp 3218 3219 3246
* 96 2666
= 3248 0
* 20 12
s 21
* 96 3251
= 3252 0
+ 68 20
* 96 21
+ 3255 96
= 3256 0
+ 71 20
* 96 20
+ 3259 2069
+ 3260 96
= 3261 0
+ 70 20
+ 69 3263
+ 2069 96
+ 3259 3265
+ 3259 0
= 3266 3267
* 96 9
= 0 3269
mulS 20 0
law 3271
refl 3210
law 3273
subst 3270 3210 3263 3272 3274
refl 3264
law 3276
subst 3268 3263 3210 3275 3277
+ 3260 0
+ 3259 2071
= 3279 3280
* 111 96
+ 3282 8
+ 3283 0
+ 3282 11
= 3284 3285
all 3286
spec 26 69 247
spec 3287 70 3288
spec 3281 20 3289
subst 3262 3264 3211 3278 3290
= 3256 2314
refl 3254
law 3293
subst 3292 68 71 247 3294
subst 3257 3258 3211 3291 3295
mulS 20 11
law 3297
subst 3253 3254 3211 3296 3298
* 96 0
= 3248 3300
addS 8 0
law 3302
refl 3209
law 3304
subst 3301 2652 12 3303 3305
subst 3249 3250 3211 3299 3306
intro 3307
gen 3308
mp 3214 3247 3309
gen 3310
gen 3311
mp 75 3208 3312
intro 3313
* 8 147
* 147 8
= 3315 3316
imp 65 3317
all 3318
* 0 1
= 3320 51
ind 65
= 3216 0
= 0 333
refl 51
law 3325
subst 3324 51 1 738 3326
mul0 0
law 3328
subst 3323 1 51 3327 3329
mp 3321 3322 3330
* 20 9
= 3332 0
+ 59 8
+ 69 20
= 3335 0
+ 64 8
* 9 20
= 0 3338
spec 62 0 247
spec 61 8 3340
refl 3316
law 3342
subst 3339 3316 3337 3341 3343
= 3335 45
refl 3334
law 3346
subst 3345 59 64 247 3347
subst 3336 3337 3316 3344 3348
mulS 8 0
law 3350
subst 3333 3334 3316 3349 3351
intro 3352
gen 3353
mp 3319 3331 3354
gen 3355
mp 67 3314 3356
intro 3357
* 9 147
+ 3315 147
= 3359 3360
imp 61 3361
all 3362
* 147 1
+ 3320 1
= 3364 3365
ind 61
* 9 1
= 3368 0
+ 3216 1
= 0 3370
add0 3320
law 3372
refl 3365
law 3374
subst 3371 3365 3320 3373 3375
= 0 3216
refl 3320
law 3378
subst 3377 3320 1 3329 3379
subst 904 3320 3365 3376 3380
mul0 147
law 3382
subst 3369 1 3365 3381 3383
mp 3366 3367 3384
* 130 9
= 3386 0
+ 58 9
* 130 8
+ 3389 130
= 3390 0
+ 60 9
+ 69 8
+ 3393 130
= 3394 0
+ 60 8
s 3396
+ 3393 20
s 3398
= 3399 0
+ 3334 0
s 3401
+ 3335 8
s 3403
= 3404 0
+ 3334 147
+ 3335 9
= 3407 2654
= 0 3332
refl 3315
law 3410
subst 3409 3315 3334 3351 3411
refl 3406
law 3413
subst 3408 3334 3315 3412 3414
= 0 3407
addS 3334 0
law 3417
subst 3416 3406 3402 3418 3414
subst 3405 3406 3360 3415 3419
= 3399 147
+ 3393 0
+ 3225 8
= 3422 3423
+ 3259 8
+ 3425 0
+ 3267 8
= 3426 3427
all 3428
spec 32 59 247
spec 3429 0 3430
spec 3424 8 3431
refl 3397
law 3433
subst 3421 3396 3401 3432 3434
subst 3400 3402 3360 3420 3435
addS 60 8
law 3437
subst 3395 3397 3360 3436 3438
= 3390 2658
refl 3388
law 3441
subst 3440 58 60 247 3442
subst 3391 3392 3360 3439 3443
mulS 9 0
law 3445
subst 3387 3388 3360 3444 3446
intro 3447
gen 3448
mp 3363 3385 3449
gen 3450
mp 63 3358 3451
intro 3452
* 54 147
= 3454 147
imp 56 3455
all 3456
* 54 1
= 3458 1
ind 56
mul0 54
law 3461
mp 3459 3460 3462
* 54 9
= 3464 0
+ 324 54
= 3466 0
s 1782
+ 324 1
s 3469
= 3470 0
s 55
s 324
= 3473 147
refl 3472
law 3475
subst 3474 55 0 247 3476
= 3470 147
add0 55
law 3479
refl 3468
law 3481
subst 3478 1782 55 3480 3482
subst 3471 3472 147 3477 3483
addS 55 1
law 3485
subst 3467 3468 147 3484 3486
mulS 54 0
law 3488
subst 3465 1665 147 3487 3489
intro 3490
gen 3491
mp 3457 3463 3492
mp 57 3453 3493
intro 3494
* 1 147
= 3496 1
imp 52 3497
all 3498
* 1 1
= 3500 1
ind 52
mul0 1
law 3503
mp 3501 3502 3504
* 1 9
= 3506 0
+ 333 1
= 3508 0
add0 51
law 3510
subst 3509 51 1 247 3511
mulS 1 0
law 3513
subst 3507 484 1 3512 3514
intro 3515
gen 3516
mp 3499 3505 3517
mp 53 3495 3518
intro 3519
= 97 28
= 96 20
imp 3521 3522
= 112 11
imp 3524 690
all 3525
spec 43 20 247
spec 3526 8 3527
spec 3523 0 3528
= 119 0
= 2767 0
spec 17 8 2286
subst 3531 16 11 3532 247
subst 3530 45 11 3533 2810
mp 39 3529 3534
intro 3535
gen 3536
gen 3537
gen 3538
mp 50 3520 3539
intro 3540
+ 20 147
= 3542 2652
imp 3543 40
imp 41 3544
all 3545
= 707 2
imp 3547 88
ind 41
subst 3150 2 0 750 247
subst 187 707 0 3550 2673
intro 3551
mp 3548 3549 3552
= 2762 12
inj 28 11
law 3555
+ 96 9
= 3557 0
subst 3558 2652 12 3303 247
= 0 3557
addS 20 0
law 3561
refl 3542
law 3563
subst 3560 3542 2762 3562 3564
subst 2765 3542 12 3559 3565
mp 3554 3556 3566
mp 39 247 3567
intro 3568
intro 3569
gen 3570
mp 3546 3553 3571
gen 3572
gen 3573
mp 44 3541 3574
intro 3575
+ 96 21
= 3577 0
+ 188 8
= 3579 0
+ 2308 0
+ 2309 0
+ 20 97
= 3582 3583
spec 2945 20 2946
spec 3584 0 3585
= 3579 16
spec 2778 8 2779
refl 22
law 3589
subst 3587 21 2308 3588 3590
subst 3580 3581 34 3586 3591
= 0 3579
+ 96 28
= 1309 3594
= 3078 2988
all 3596
spec 26 20 247
spec 3597 8 3598
spec 3595 0 3599
subst 3593 22 23 3600 3590
subst 3578 22 34 3592 3601
gen 3602
gen 3603
gen 3604
mp 38 3576 3605
intro 3606
+ 20 16
+ 119 20
= 0 3609
spec 3597 0 3598
spec 2944 8 3611
refl 29
law 3613
subst 3610 29 3608 3612 3614
= 3577 97
refl 23
law 3617
subst 3616 11 16 2683 3618
subst 3578 3608 29 3615 3619
subst 3580 23 29 3620 3600
gen 3621
gen 3622
gen 3623
mp 33 3607 3624
intro 3625
+ 21 147
+ 20 2652
= 3627 3628
imp 24 3629
all 3630
+ 11 1
+ 8 2
= 3632 3633
ind 24
+ 21 1
= 3636 0
= 21 28
= 0 707
refl 2
law 3640
subst 3639 2 0 750 3641
refl 11
law 3643
subst 3638 0 2 3642 3644
add0 11
law 3646
subst 3637 11 3633 3645 3647
mp 3634 3635 3648
+ 188 9
= 3650 0
s 22
s 3579
= 3653 0
s 23
s 3577
= 3656 0
+ 20 12
+ 96 3251
= 3659 97
= 0 2666
subst 3661 2652 12 3303 2731
refl 3658
law 3663
subst 3660 12 2652 3662 3664
= 0 3659
addS 20 11
law 3667
subst 3666 3658 3655 3668 3664
subst 3657 3658 3628 3665 3669
= 3653 147
refl 3652
law 3672
subst 3671 22 23 247 3673
subst 3654 3655 3628 3670 3674
addS 21 0
law 3676
subst 3651 3652 3628 3675 3677
intro 3678
gen 3679
mp 3631 3649 3680
gen 3681
gen 3682
mp 27 3626 3683
intro 3684
+ 147 8
= 2652 3686
imp 17 3687
all 3688
= 2 5
ind 17
= 0 266
refl 5
law 3693
subst 3692 5 0 2272 3694
subst 3148 0 5 3695 750
mp 3690 3691 3696
= 3251 0
s 16
+ 9 20
= 0 3700
spec 14 0 247
spec 13 8 3702
refl 3686
law 3704
subst 3701 3686 3699 3703 3705
= 3251 147
refl 12
law 3708
subst 3707 11 16 247 3709
subst 3698 3699 3686 3706 3710
subst 2667 12 3686 3711 3303
intro 3712
gen 3713
mp 3689 3697 3714
gen 3715
mp 19 3685 3716
intro 3717
+ 9 147
s 2652
= 3719 3720
imp 13 3721
all 3722
+ 147 1
= 3724 2291
ind 13
+ 9 1
= 3727 0
subst 2621 0 2 3642 1490
add0 147
law 3730
subst 3728 147 2291 3729 3731
mp 3725 3726 3732
+ 130 9
= 3734 0
s 10
s 2668
= 3737 0
s 12
s 3251
= 3740 147
refl 3739
law 3742
subst 3741 12 2652 3662 3743
= 3737 147
refl 3736
law 3746
subst 3745 10 12 247 3747
subst 3738 3739 3720 3744 3748
addS 9 0
law 3750
subst 3735 3736 3720 3749 3751
intro 3752
gen 3753
mp 3723 3733 3754
gen 3755
mp 15 3718 3756
intro 3757
+ 1 147
= 3759 147
imp 6 3760
all 3761
ind 6
mp 483 3763 715
+ 1 9
= 3765 0
s 5
= 1569 147
refl 3767
law 3769
subst 3768 5 0 247 3770
addS 1 0
law 3772
subst 3766 3767 147 3771 3773
intro 3774
gen 3775
mp 3762 3764 3776
mp 7 3758 3777
intro 3778
gen 750
mp 4 3779 3780"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((n1 = 0) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((n1 = 0) → (n2 = 0)))))) :=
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
