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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n2
= 13 14
imp 9 15
+ 4 2
= 17 0
imp 18 6
all 19
imp 20 6
= 10 14
imp 21 22
imp 23 6
imp 16 24
imp 25 6
= 4 11
+ 12 2
= 28 4
imp 29 6
all 30
imp 31 6
+ 2 12
= 33 14
= 10 2
imp 34 35
imp 32 36
imp 27 37
imp 26 38
all 39
all 40
all 41
all 42"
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
imp 166 83
imp 224 158
all 225
all 226
s 111
+ 228 0
= 229 96
imp 230 83
all 231
imp 232 83
+ 8 54
= 234 20
imp 233 235
= 97 111
imp 237 83
all 238
imp 239 83
= 8 20
imp 240 241
= 11 96
imp 243 83
all 244
imp 245 83
imp 246 183
imp 105 247
hyp
spec 173 8 249
spec 248 0 250
imp 178 83
spec 226 0 249
spec 225 8 253
+ 234 96
+ 255 20
s 256
+ 257 0
= 258 256
imp 259 83
all 260
imp 261 83
+ 0 54
+ 263 20
+ 264 8
spec 143 265 249
+ 20 54
+ 96 267
+ 268 9
+ 269 0
= 270 256
imp 271 83
all 272
imp 273 83
= 258 269
imp 275 83
all 276
imp 277 83
+ 267 111
+ 279 96
s 280
+ 281 0
+ 96 54
+ 111 283
+ 284 130
= 282 285
imp 286 83
all 287
imp 288 83
+ 285 0
= 290 8
imp 291 83
all 292
imp 293 83
= 282 8
imp 295 83
all 296
imp 297 83
imp 294 298
imp 289 299
+ 283 203
+ 301 111
s 302
+ 303 0
= 304 20
imp 305 83
all 306
imp 307 83
= 304 8
imp 309 83
all 310
imp 311 83
imp 92 312
imp 308 313
all 314
+ 20 234
+ 316 147
s 265
spec 109 318 249
spec 315 317 319
spec 300 265 320
+ 318 1
= 322 317
spec 276 1 249
+ 257 1
= 325 0
* 54 8
* 54 20
* 1 96
s 54
+ 329 330
+ 328 331
+ 327 332
+ 55 333
= 0 269
= 269 0
+ 329 54
+ 328 337
+ 327 338
+ 51 339
* 1 8
+ 195 337
+ 341 342
+ 55 343
+ 340 344
+ 339 343
= 346 333
+ 1 54
= 348 54
* 54 96
* 1 111
+ 351 54
+ 350 352
+ 328 353
+ 329 352
+ 195 355
+ 354 356
+ 351 330
+ 350 358
+ 328 359
= 357 360
+ 51 354
+ 55 356
+ 362 363
+ 55 360
= 364 365
imp 361 366
imp 349 367
* 54 111
* 1 203
+ 370 54
+ 369 371
+ 350 372
+ 351 371
+ 329 374
+ 373 375
= 376 8
+ 51 373
+ 55 375
+ 378 379
+ 55 8
= 380 381
imp 377 382
imp 349 383
all 384
= 348 20
* 54 203
* 1 202
+ 388 54
+ 387 389
+ 369 390
+ 370 389
+ 351 392
+ 391 393
= 394 8
+ 51 391
+ 55 393
+ 396 397
= 398 213
imp 395 399
imp 386 400
all 401
all 402
* 54 202
v n7
* 1 405
+ 406 54
+ 404 407
+ 387 408
+ 409 96
= 410 8
+ 51 409
+ 55 96
+ 412 413
= 414 213
imp 411 415
imp 386 416
all 417
all 418
all 419
+ 51 111
+ 421 413
= 422 213
imp 207 423
imp 386 424
all 425
all 426
all 427
all 428
+ 1 203
= 430 20
+ 421 211
= 432 213
imp 207 433
imp 431 434
all 435
all 436
all 437
all 438
all 439
spec 222 1 249
spec 440 54 441
spec 429 339 442
spec 420 343 443
spec 403 54 444
spec 385 333 445
spec 368 0 446
spec 6 54 249
mp 349 447 448
+ 338 342
= 450 332
+ 54 1
= 452 54
+ 353 355
= 454 359
+ 55 353
+ 51 355
+ 456 457
+ 55 359
= 458 459
imp 455 460
imp 453 461
+ 372 374
= 463 8
+ 55 372
+ 51 374
+ 465 466
= 467 381
imp 464 468
imp 453 469
all 470
= 452 20
+ 390 392
= 473 8
+ 55 390
+ 51 392
+ 475 476
= 477 213
imp 474 478
imp 472 479
all 480
all 481
+ 408 96
= 483 8
+ 55 408
+ 51 96
+ 485 486
= 487 213
imp 484 488
imp 472 489
all 490
all 491
all 492
+ 55 111
+ 494 486
= 495 213
imp 207 496
imp 472 497
all 498
all 499
all 500
all 501
+ 54 203
= 503 20
+ 494 211
= 505 213
imp 207 506
imp 504 507
all 508
all 509
all 510
all 511
all 512
spec 222 54 249
spec 513 1 514
spec 502 338 515
spec 493 342 516
spec 482 54 517
spec 471 332 518
spec 462 8 519
spec 3 54 249
mp 453 520 521
+ 337 337
= 523 331
+ 352 352
= 525 358
+ 55 352
+ 51 352
+ 527 528
+ 55 358
= 529 530
imp 526 531
imp 453 532
+ 371 371
= 534 8
+ 55 371
+ 51 371
+ 536 537
= 538 381
imp 535 539
imp 453 540
all 541
+ 389 389
= 543 8
+ 55 389
+ 51 389
+ 545 546
= 547 213
imp 544 548
imp 472 549
all 550
all 551
+ 407 96
= 553 8
+ 55 407
+ 555 486
= 556 213
imp 554 557
imp 472 558
all 559
all 560
all 561
spec 502 337 515
spec 562 337 563
spec 552 54 564
spec 542 331 565
spec 533 20 566
mp 453 567 521
+ 54 54
= 569 330
+ 1 1
= 571 1
+ 51 54
+ 573 573
+ 51 330
= 574 575
imp 570 576
imp 572 577
= 569 8
+ 51 8
= 574 580
imp 579 581
imp 572 582
all 583
= 571 20
= 574 213
imp 579 586
imp 585 587
all 588
all 589
+ 54 96
= 591 8
+ 573 486
= 593 213
imp 592 594
imp 585 595
all 596
all 597
all 598
+ 421 486
= 600 213
imp 207 601
imp 585 602
all 603
all 604
all 605
all 606
spec 440 1 441
spec 607 54 608
spec 599 54 609
spec 590 1 610
spec 584 330 611
spec 578 96 612
spec 3 1 249
mp 572 613 614
= 569 0
s 452
= 617 147
refl 617
law 619
subst 618 452 54 521 620
addS 54 1
law 622
subst 616 617 330 621 623
mp 570 615 624
mp 524 568 625
mp 451 522 626
mp 347 449 627
= 147 344
= 316 340
+ 341 354
= 268 631
= 9 0
+ 631 0
= 269 634
imp 633 635
imp 632 636
= 284 8
= 130 0
= 285 11
imp 639 640
imp 638 641
all 642
+ 111 54
+ 203 644
= 645 8
+ 645 20
= 647 11
imp 183 648
imp 646 649
all 650
all 651
spec 190 316 249
spec 652 147 653
spec 643 340 654
spec 637 344 655
= 268 0
+ 329 1
+ 328 658
+ 341 659
+ 51 660
+ 327 342
+ 51 662
+ 661 663
+ 660 662
= 665 339
+ 351 1
+ 350 667
+ 195 668
+ 328 355
+ 669 670
= 671 354
+ 51 669
+ 51 670
+ 673 674
= 675 362
imp 672 676
imp 572 677
+ 370 1
+ 369 679
+ 329 680
+ 350 374
+ 681 682
= 683 8
+ 51 681
+ 51 682
+ 685 686
= 687 580
imp 684 688
imp 572 689
all 690
+ 388 1
+ 387 692
+ 351 693
+ 369 392
+ 694 695
= 696 8
+ 51 694
+ 51 695
+ 698 699
= 700 213
imp 697 701
imp 585 702
all 703
all 704
+ 406 1
+ 404 706
+ 370 707
+ 708 96
= 709 8
+ 51 708
+ 711 486
= 712 213
imp 710 713
imp 585 714
all 715
all 716
all 717
spec 607 660 608
spec 718 662 719
spec 705 1 720
spec 691 339 721
spec 678 0 722
mp 572 723 614
+ 659 342
= 725 338
+ 668 355
= 727 353
+ 51 668
+ 55 355
+ 729 730
= 731 456
imp 728 732
imp 349 733
+ 680 374
= 735 8
+ 51 680
+ 55 374
+ 737 738
= 739 381
imp 736 740
imp 349 741
all 742
+ 693 392
= 744 8
+ 51 693
+ 55 392
+ 746 747
= 748 213
imp 745 749
imp 386 750
all 751
all 752
+ 707 96
= 754 8
+ 51 707
+ 756 413
= 757 213
imp 755 758
imp 386 759
all 760
all 761
all 762
spec 429 659 442
spec 763 342 764
spec 753 54 765
spec 743 338 766
spec 734 8 767
mp 349 768 448
+ 658 337
= 770 337
+ 667 352
= 772 352
+ 55 667
+ 774 528
= 775 527
imp 773 776
imp 453 777
+ 679 371
= 779 8
+ 55 679
+ 781 537
= 782 381
imp 780 783
imp 453 784
all 785
+ 692 389
= 787 8
+ 55 692
+ 789 546
= 790 213
imp 788 791
imp 472 792
all 793
all 794
+ 706 96
= 796 8
+ 55 706
+ 798 486
= 799 213
imp 797 800
imp 472 801
all 802
all 803
all 804
spec 502 658 515
spec 805 337 806
spec 795 54 807
spec 786 337 808
spec 778 20 809
mp 453 810 521
+ 51 1
+ 812 573
= 813 573
imp 349 814
imp 572 815
= 348 8
= 813 580
imp 817 818
imp 572 819
all 820
= 813 213
imp 817 822
imp 585 823
all 824
all 825
+ 1 96
= 827 8
+ 812 486
= 829 213
imp 828 830
imp 585 831
all 832
all 833
all 834
spec 607 1 608
spec 835 54 836
spec 826 1 837
spec 821 54 838
spec 816 96 839
mp 572 840 614
mp 349 841 448
mp 771 811 842
mp 726 769 843
mp 666 724 844
= 234 663
= 20 661
+ 341 669
= 96 848
= 267 0
+ 848 0
= 268 851
imp 850 852
imp 849 853
= 111 8
= 283 0
= 284 11
imp 856 857
imp 855 858
all 859
= 203 8
+ 203 20
= 862 11
imp 183 863
imp 861 864
all 865
all 866
spec 190 20 249
spec 867 234 868
spec 860 661 869
spec 854 663 870
= 0 848
= 848 0
+ 1 20
spec 6 20 249
+ 1 660
+ 1 669
= 877 5
= 669 0
+ 1 659
+ 1 668
= 881 5
= 668 0
+ 20 1
add0 20
law 885
+ 20 658
+ 96 667
= 888 97
= 667 0
add0 1
law 891
= 667 2
spec 52 96 249
refl 658
law 895
subst 893 329 1 894 896
subst 890 571 1 892 897
refl 887
law 899
subst 889 658 1 898 900
+ 0 667
= 668 902
spec 56 20 249
refl 659
law 905
subst 903 328 20 904 906
subst 883 887 884 901 907
subst 883 884 20 886 908
refl 880
law 910
subst 882 659 20 909 911
+ 0 668
= 669 913
spec 52 8 249
refl 660
law 916
subst 914 341 1 915 917
subst 879 880 874 912 918
subst 879 874 20 875 919
refl 876
law 921
subst 878 660 20 920 922
+ 0 669
= 848 924
spec 52 0 249
refl 661
law 927
subst 925 51 1 926 928
subst 873 876 874 923 929
subst 873 874 20 875 930
subst 872 661 20 931 928
mp 847 871 932
+ 195 658
+ 327 934
+ 51 935
+ 51 343
+ 936 937
+ 935 343
= 939 662
+ 329 667
+ 328 941
+ 942 356
= 943 670
+ 51 942
+ 51 356
+ 945 946
= 947 674
imp 944 948
imp 572 949
+ 351 679
+ 350 951
+ 952 375
= 953 8
+ 51 952
+ 51 375
+ 955 956
= 957 580
imp 954 958
imp 572 959
all 960
+ 370 692
+ 369 962
+ 963 393
= 964 8
+ 51 963
+ 51 393
+ 966 967
= 968 213
imp 965 969
imp 585 970
all 971
all 972
+ 388 706
+ 387 974
+ 975 96
= 976 8
+ 51 975
+ 978 486
= 979 213
imp 977 980
imp 585 981
all 982
all 983
all 984
spec 607 935 608
spec 985 343 986
spec 973 1 987
spec 961 662 988
spec 950 0 989
mp 572 990 614
+ 934 342
= 992 342
+ 941 355
= 994 355
+ 55 941
+ 996 457
= 997 730
imp 995 998
imp 453 999
+ 951 374
= 1001 8
+ 55 951
+ 1003 466
= 1004 381
imp 1002 1005
imp 453 1006
all 1007
+ 962 392
= 1009 8
+ 55 962
+ 1011 476
= 1012 213
imp 1010 1013
imp 472 1014
all 1015
all 1016
+ 974 96
= 1018 8
+ 55 974
+ 1020 486
= 1021 213
imp 1019 1022
imp 472 1023
all 1024
all 1025
all 1026
spec 502 934 515
spec 1027 342 1028
spec 1017 54 1029
spec 1008 342 1030
spec 1000 8 1031
mp 453 1032 521
+ 51 667
+ 1034 528
= 1035 528
imp 773 1036
imp 572 1037
+ 51 679
+ 1039 537
= 1040 580
imp 780 1041
imp 572 1042
all 1043
+ 51 692
+ 1045 546
= 1046 213
imp 788 1047
imp 585 1048
all 1049
all 1050
+ 51 706
+ 1052 486
= 1053 213
imp 797 1054
imp 585 1055
all 1056
all 1057
all 1058
spec 607 658 608
spec 1059 337 1060
spec 1051 1 1061
spec 1044 337 1062
spec 1038 20 1063
mp 572 1064 614
mp 771 1065 842
mp 993 1033 1066
mp 940 991 1067
= 54 937
= 8 936
+ 341 942
= 20 1071
= 54 0
+ 1071 0
= 267 1074
imp 1073 1075
imp 1072 1076
= 283 11
imp 1073 1078
imp 182 1079
all 1080
= 117 11
imp 183 1082
imp 855 1083
all 1084
all 1085
spec 190 8 249
spec 1086 54 1087
spec 1081 936 1088
spec 1077 937 1089
= 0 1071
= 1071 0
+ 1 8
spec 6 8 249
+ 1 935
+ 1 942
= 1096 5
= 942 0
+ 8 1
add0 8
law 1100
+ 8 934
+ 20 941
= 1103 28
= 941 0
+ 1 658
+ 1 667
= 1107 5
refl 1106
law 1109
subst 1108 658 1 898 1110
= 941 902
spec 52 20 249
refl 934
law 1114
subst 1112 195 1 1113 1115
subst 1105 1106 571 1111 1116
subst 1105 571 1 892 1117
refl 1102
law 1119
subst 1104 934 1 1118 1120
+ 0 941
= 942 1122
spec 56 8 249
refl 935
law 1125
subst 1123 327 8 1124 1126
subst 1098 1102 1099 1121 1127
subst 1098 1099 8 1101 1128
refl 1095
law 1130
subst 1097 935 8 1129 1131
+ 0 942
= 1071 1133
refl 936
law 1135
subst 1134 51 1 926 1136
subst 1092 1095 1093 1132 1137
subst 1092 1093 8 1094 1138
subst 1091 936 8 1139 1136
mp 1070 1090 1140
= 54 343
+ 341 0
= 54 1143
imp 1073 1144
spec 200 0 249
spec 199 54 1146
spec 1145 343 1147
= 54 342
= 54 196
imp 1073 1150
+ 329 0
= 8 1152
imp 88 1153
all 1154
spec 200 8 249
spec 1155 54 1156
spec 1151 342 1157
= 54 337
= 54 1152
imp 1073 1160
+ 351 0
= 8 1162
imp 88 1163
all 1164
spec 200 20 249
spec 1165 54 1166
spec 1161 337 1167
= 54 54
= 54 1162
imp 1073 1170
+ 370 0
= 8 1172
imp 88 1173
all 1174
spec 200 96 249
spec 1175 54 1176
spec 1171 54 1177
refl 54
law 1179
mp 1169 1178 1180
mp 1159 1168 1181
mp 1149 1158 1182
mp 1142 1148 1183
mp 1069 1141 1184
subst 850 938 663 1068 1185
mp 846 933 1186
subst 657 664 340 845 1187
mp 630 656 1188
+ 54 8
= 1190 0
+ 341 934
+ 55 1192
+ 937 1193
+ 343 1192
= 1195 343
+ 195 941
+ 356 1197
= 1198 356
+ 55 1197
+ 946 1200
= 1201 363
imp 1199 1202
imp 349 1203
+ 329 951
+ 375 1205
= 1206 8
+ 55 1205
+ 956 1208
= 1209 381
imp 1207 1210
imp 349 1211
all 1212
+ 351 962
+ 393 1214
= 1215 8
+ 55 1214
+ 967 1217
= 1218 213
imp 1216 1219
imp 386 1220
all 1221
all 1222
+ 388 407
+ 370 1224
+ 1225 96
= 1226 8
+ 51 1225
+ 1228 413
= 1229 213
imp 1227 1230
imp 386 1231
all 1232
all 1233
all 1234
spec 429 343 442
spec 1235 1192 1236
spec 1223 54 1237
spec 1213 343 1238
spec 1204 0 1239
mp 349 1240 448
+ 342 934
= 1242 342
+ 355 941
= 1244 355
+ 51 941
+ 457 1246
= 1247 457
imp 1245 1248
imp 572 1249
+ 374 951
= 1251 8
+ 51 951
+ 466 1253
= 1254 580
imp 1252 1255
imp 572 1256
all 1257
+ 392 962
= 1259 8
+ 51 962
+ 476 1261
= 1262 213
imp 1260 1263
imp 585 1264
all 1265
all 1266
+ 1224 96
= 1268 8
+ 51 1224
+ 1270 486
= 1271 213
imp 1269 1272
imp 585 1273
all 1274
all 1275
all 1276
spec 607 342 608
spec 1277 934 1278
spec 1267 1 1279
spec 1258 342 1280
spec 1250 8 1281
mp 572 1282 614
+ 337 658
= 1284 337
+ 352 667
= 1286 352
+ 528 1034
= 1288 528
imp 1287 1289
imp 572 1290
+ 371 679
= 1292 8
+ 537 1039
= 1294 580
imp 1293 1295
imp 572 1296
all 1297
+ 389 692
= 1299 8
+ 546 1045
= 1301 213
imp 1300 1302
imp 585 1303
all 1304
all 1305
+ 51 407
+ 1307 486
= 1308 213
imp 554 1309
imp 585 1310
all 1311
all 1312
all 1313
spec 607 337 608
spec 1314 658 1315
spec 1306 1 1316
spec 1298 337 1317
spec 1291 20 1318
mp 572 1319 614
+ 573 812
= 1321 573
imp 453 1322
imp 572 1323
= 452 8
= 1321 580
imp 1325 1326
imp 572 1327
all 1328
= 1321 213
imp 1325 1330
imp 585 1331
all 1332
all 1333
spec 599 1 609
spec 1334 1 1335
spec 1329 54 1336
spec 1324 96 1337
mp 572 1338 614
mp 453 1339 521
mp 1285 1320 1340
mp 1243 1283 1341
mp 1196 1241 1342
= 0 1193
+ 341 356
= 54 1345
+ 1345 0
= 1190 1347
imp 88 1348
imp 1346 1349
= 54 8
+ 54 20
= 1352 11
imp 183 1353
imp 1351 1354
all 1355
all 1356
spec 190 54 249
spec 1357 0 1358
spec 1356 937 1359
spec 1350 1193 1360
mp 1069 1361 1184
+ 327 1197
= 0 1363
= 1363 0
add0 0
law 1366
+ 0 1192
+ 8 1197
= 1369 11
= 1197 0
+ 1 934
+ 1 941
= 1373 5
refl 1372
law 1375
subst 1374 934 1 1118 1376
= 1197 1122
refl 1192
law 1379
subst 1378 341 1 915 1380
subst 1371 1372 571 1377 1381
subst 1371 571 1 892 1382
refl 1368
law 1384
subst 1370 1192 1 1383 1385
+ 0 1197
= 1363 1387
spec 56 0 249
refl 1193
law 1390
subst 1388 55 0 1389 1391
subst 1365 1368 2 1386 1392
subst 1365 2 0 1367 1393
subst 1364 1193 0 1394 1391
mp 1344 1362 1395
subst 1191 1194 344 1343 1396
spec 193 0 249
subst 633 192 344 1397 1398
mp 629 1189 1399
subst 336 345 334 628 1400
refl 317
law 1402
subst 335 317 334 1401 1403
+ 51 1192
+ 334 1405
+ 333 1192
= 1407 333
+ 360 1197
= 1409 360
+ 51 1197
+ 365 1411
= 1412 365
imp 1410 1413
imp 453 1414
+ 370 330
+ 369 1416
+ 350 1417
+ 1418 1205
= 1419 8
+ 55 1418
+ 51 1205
+ 1421 1422
= 1423 381
imp 1420 1424
imp 453 1425
all 1426
+ 388 330
+ 387 1428
+ 369 1429
+ 1430 1214
= 1431 8
+ 55 1430
+ 51 1214
+ 1433 1434
= 1435 213
imp 1432 1436
imp 472 1437
all 1438
all 1439
+ 406 330
+ 404 1441
+ 387 1442
+ 1443 96
= 1444 8
+ 55 1443
+ 1446 486
= 1447 213
imp 1445 1448
imp 472 1449
all 1450
all 1451
all 1452
spec 502 333 515
spec 1453 1192 1454
spec 1440 54 1455
spec 1427 333 1456
spec 1415 0 1457
mp 453 1458 521
+ 332 934
= 1460 332
+ 359 941
= 1462 359
+ 459 1246
= 1464 459
imp 1463 1465
imp 453 1466
+ 1417 951
= 1468 8
+ 55 1417
+ 1470 1253
= 1471 381
imp 1469 1472
imp 453 1473
all 1474
+ 1429 962
= 1476 8
+ 55 1429
+ 1478 1261
= 1479 213
imp 1477 1480
imp 472 1481
all 1482
all 1483
+ 1442 96
= 1485 8
+ 55 1442
+ 1487 486
= 1488 213
imp 1486 1489
imp 472 1490
all 1491
all 1492
all 1493
spec 502 332 515
spec 1494 934 1495
spec 1484 54 1496
spec 1475 332 1497
spec 1467 8 1498
mp 453 1499 521
+ 331 658
= 1501 331
+ 358 667
= 1503 358
+ 530 1034
= 1505 530
imp 1504 1506
imp 453 1507
+ 1416 679
= 1509 8
+ 55 1416
+ 1511 1039
= 1512 381
imp 1510 1513
imp 453 1514
all 1515
+ 1428 692
= 1517 8
+ 55 1428
+ 1519 1045
= 1520 213
imp 1518 1521
imp 472 1522
all 1523
all 1524
+ 1441 96
= 1526 8
+ 55 1441
+ 1528 486
= 1529 213
imp 1527 1530
imp 472 1531
all 1532
all 1533
all 1534
spec 502 331 515
spec 1535 658 1536
spec 1525 54 1537
spec 1516 331 1538
spec 1508 20 1539
mp 453 1540 521
+ 330 1
= 1542 330
+ 575 812
= 1544 575
imp 1543 1545
imp 572 1546
= 1542 8
= 1544 580
imp 1548 1549
imp 572 1550
all 1551
= 1544 213
imp 1548 1553
imp 585 1554
all 1555
all 1556
+ 330 96
= 1558 8
+ 575 486
= 1560 213
imp 1559 1561
imp 585 1562
all 1563
all 1564
all 1565
spec 607 330 608
spec 1566 1 1567
spec 1557 1 1568
spec 1552 330 1569
spec 1547 96 1570
mp 572 1571 614
spec 3 330 249
mp 1543 1572 1573
mp 1502 1541 1574
mp 1461 1500 1575
mp 1408 1459 1576
= 1 1405
= 318 334
+ 327 360
= 257 1580
= 1 0
+ 1580 0
= 325 1583
imp 1582 1584
imp 1581 1585
= 281 8
+ 281 1
= 1588 11
imp 1582 1589
imp 1587 1590
all 1591
= 303 8
+ 303 20
= 1594 11
imp 183 1595
imp 1593 1596
all 1597
all 1598
spec 190 318 249
spec 1599 1 1600
spec 1592 334 1601
spec 1586 1405 1602
= 257 0
+ 54 265
+ 54 256
= 1606 0
+ 55 339
+ 937 1608
+ 343 339
= 1610 333
+ 356 354
= 1612 360
+ 55 354
+ 946 1614
= 1615 365
imp 1613 1616
imp 349 1617
+ 375 373
= 1619 8
+ 55 373
+ 956 1621
= 1622 381
imp 1620 1623
imp 349 1624
all 1625
+ 393 391
= 1627 8
+ 55 391
+ 967 1629
= 1630 213
imp 1628 1631
imp 386 1632
all 1633
all 1634
spec 1235 339 1236
spec 1635 54 1636
spec 1626 333 1637
spec 1618 0 1638
mp 349 1639 448
+ 342 338
= 1641 332
+ 355 353
= 1643 359
+ 457 456
= 1645 459
imp 1644 1646
imp 349 1647
+ 374 372
= 1649 8
+ 466 465
= 1651 381
imp 1650 1652
imp 349 1653
all 1654
+ 392 390
= 1656 8
+ 476 475
= 1658 213
imp 1657 1659
imp 386 1660
all 1661
all 1662
+ 1270 413
= 1664 213
imp 1269 1665
imp 386 1666
all 1667
all 1668
all 1669
spec 429 342 442
spec 1670 338 1671
spec 1663 54 1672
spec 1655 332 1673
spec 1648 8 1674
mp 349 1675 448
+ 528 527
= 1677 530
imp 526 1678
imp 349 1679
+ 537 536
= 1681 381
imp 535 1682
imp 349 1683
all 1684
+ 546 545
= 1686 213
imp 544 1687
imp 386 1688
all 1689
all 1690
+ 1307 413
= 1692 213
imp 554 1693
imp 386 1694
all 1695
all 1696
all 1697
spec 429 337 442
spec 1698 337 1699
spec 1691 54 1700
spec 1685 331 1701
spec 1680 20 1702
mp 349 1703 448
mp 524 1704 625
mp 1642 1676 1705
mp 1611 1640 1706
= 265 1608
= 256 0
= 1606 1347
imp 1709 1710
imp 1346 1711
= 280 0
+ 54 280
= 1714 11
imp 1713 1715
imp 1351 1716
all 1717
spec 1357 265 1358
spec 1718 937 1719
spec 1712 1608 1720
mp 1069 1721 1184
+ 341 338
+ 55 1723
+ 1724 936
+ 1723 935
= 1726 339
+ 195 353
+ 1728 942
= 1729 354
+ 55 1728
+ 1731 945
= 1732 1614
imp 1730 1733
imp 453 1734
+ 329 372
+ 1736 952
= 1737 8
+ 55 1736
+ 1739 955
= 1740 381
imp 1738 1741
imp 453 1742
all 1743
+ 351 390
+ 1745 963
= 1746 8
+ 55 1745
+ 1748 966
= 1749 213
imp 1747 1750
imp 472 1751
all 1752
all 1753
+ 370 408
+ 1755 96
= 1756 8
+ 55 1755
+ 1758 486
= 1759 213
imp 1757 1760
imp 472 1761
all 1762
all 1763
all 1764
spec 502 1723 515
spec 1765 935 1766
spec 1754 54 1767
spec 1744 339 1768
spec 1735 0 1769
mp 453 1770 521
+ 338 934
= 1772 338
+ 353 941
= 1774 353
+ 51 353
+ 1776 996
= 1777 456
imp 1775 1778
imp 349 1779
+ 372 951
= 1781 8
+ 51 372
+ 1783 1003
= 1784 381
imp 1782 1785
imp 349 1786
all 1787
+ 390 962
= 1789 8
+ 51 390
+ 1791 1011
= 1792 213
imp 1790 1793
imp 386 1794
all 1795
all 1796
+ 51 408
+ 1798 413
= 1799 213
imp 484 1800
imp 386 1801
all 1802
all 1803
all 1804
spec 429 338 442
spec 1805 934 1806
spec 1797 54 1807
spec 1788 338 1808
spec 1780 8 1809
mp 349 1810 448
+ 527 1034
= 1812 527
imp 1287 1813
imp 453 1814
+ 536 1039
= 1816 381
imp 1293 1817
imp 453 1818
all 1819
+ 545 1045
= 1821 213
imp 1300 1822
imp 472 1823
all 1824
all 1825
spec 562 658 563
spec 1826 54 1827
spec 1820 337 1828
spec 1815 20 1829
mp 453 1830 521
mp 1285 1831 1340
mp 1773 1811 1832
mp 1727 1771 1833
= 264 1724
+ 327 1728
= 255 1836
+ 1836 0
= 256 1838
imp 183 1839
imp 1837 1840
= 279 8
= 96 0
= 280 11
imp 1843 1844
imp 1842 1845
all 1846
= 301 8
+ 301 20
= 1849 11
imp 183 1850
imp 1848 1851
all 1852
all 1853
spec 190 264 249
spec 1854 8 1855
spec 1847 1724 1856
spec 1841 936 1857
= 255 0
+ 344 661
+ 343 660
= 1861 1723
+ 356 669
= 1863 1728
+ 363 673
= 1865 1731
imp 1864 1866
imp 453 1867
+ 375 681
= 1869 8
+ 379 685
= 1871 381
imp 1870 1872
imp 453 1873
all 1874
+ 393 694
= 1876 8
+ 397 698
= 1878 213
imp 1877 1879
imp 472 1880
all 1881
all 1882
+ 55 1225
+ 1884 486
= 1885 213
imp 1227 1886
imp 472 1887
all 1888
all 1889
all 1890
spec 502 343 515
spec 1891 660 1892
spec 1883 54 1893
spec 1875 1723 1894
spec 1868 0 1895
mp 453 1896 521
+ 342 659
= 1898 338
+ 355 668
= 1900 353
+ 457 729
= 1902 1776
imp 1901 1903
imp 572 1904
+ 374 680
= 1906 8
+ 466 737
= 1908 580
imp 1907 1909
imp 572 1910
all 1911
+ 392 693
= 1913 8
+ 476 746
= 1915 213
imp 1914 1916
imp 585 1917
all 1918
all 1919
spec 1277 659 1278
spec 1920 1 1921
spec 1912 338 1922
spec 1905 8 1923
mp 572 1924 614
+ 528 774
= 1926 527
imp 1287 1927
imp 349 1928
+ 537 781
= 1930 381
imp 1293 1931
imp 349 1932
all 1933
+ 546 789
= 1935 213
imp 1300 1936
imp 386 1937
all 1938
all 1939
spec 1698 658 1699
spec 1940 54 1941
spec 1934 337 1942
spec 1929 20 1943
mp 349 1944 448
mp 1285 1945 1340
mp 1899 1925 1946
mp 1862 1897 1947
= 263 344
+ 327 356
= 234 1950
+ 1950 0
= 255 1952
imp 1843 1953
imp 1951 1954
= 267 8
= 111 0
= 279 11
imp 1957 1958
imp 1956 1959
all 1960
= 283 8
+ 283 20
= 1963 11
imp 183 1964
imp 1962 1965
all 1966
all 1967
spec 190 263 249
spec 1968 20 1969
spec 1961 344 1970
spec 1955 661 1971
= 234 0
+ 1193 937
+ 1192 343
= 1975 343
+ 1197 356
= 1977 356
+ 1200 946
= 1979 363
imp 1978 1980
imp 453 1981
+ 1205 375
= 1983 8
+ 1208 956
= 1985 381
imp 1984 1986
imp 453 1987
all 1988
+ 1214 393
= 1990 8
+ 1217 967
= 1992 213
imp 1991 1993
imp 472 1994
all 1995
all 1996
+ 370 974
+ 1998 96
= 1999 8
+ 55 1998
+ 2001 486
= 2002 213
imp 2000 2003
imp 472 2004
all 2005
all 2006
all 2007
spec 502 1192 515
spec 2008 343 2009
spec 1997 54 2010
spec 1989 343 2011
spec 1982 0 2012
mp 453 2013 521
+ 1246 457
= 2015 457
imp 995 2016
imp 572 2017
+ 1253 466
= 2019 580
imp 1002 2020
imp 572 2021
all 2022
+ 1261 476
= 2024 213
imp 1010 2025
imp 585 2026
all 2027
all 2028
+ 51 974
+ 2030 486
= 2031 213
imp 1019 2032
imp 585 2033
all 2034
all 2035
all 2036
spec 607 934 608
spec 2037 342 2038
spec 2029 1 2039
spec 2023 342 2040
spec 2018 8 2041
mp 572 2042 614
mp 993 2043 1066
mp 1976 2014 2044
= 8 1363
+ 1363 0
= 234 2047
imp 1073 2048
imp 2046 2049
= 267 11
imp 1073 2051
imp 40 2052
all 2053
spec 190 0 249
spec 189 54 2055
spec 2054 1193 2056
spec 2050 937 2057
mp 1344 2058 1395
mp 1069 2059 1184
subst 1973 1974 344 2045 2060
mp 1949 1972 2061
mp 847 2062 932
subst 1859 1860 1724 1948 2063
mp 1835 1858 2064
mp 1070 2065 1140
subst 1709 1725 1608 1834 2066
mp 1708 1722 2067
subst 1607 1609 334 1707 2068
spec 193 265 249
subst 1604 1605 334 2069 2070
mp 1579 1603 2071
= 1 1192
= 1 1143
imp 1582 2074
spec 199 1 1146
spec 2075 1192 2076
= 1 934
= 1 196
imp 1582 2079
spec 1155 1 1156
spec 2080 934 2081
= 1 658
= 1 1152
imp 1582 2084
spec 1165 1 1166
spec 2085 658 2086
= 1 1
= 1 1162
imp 1582 2089
spec 1175 1 1176
spec 2090 1 2091
refl 1
law 2093
mp 2088 2092 2094
mp 2083 2087 2095
mp 2078 2082 2096
mp 2073 2077 2097
mp 1578 2072 2098
subst 326 1406 334 1577 2099
subst 326 334 317 1404 2100
mp 323 324 2101
intro 2102
mp 278 321 2103
+ 268 0
= 2105 255
imp 2106 83
all 2107
imp 2108 83
+ 284 0
= 2110 279
imp 2111 83
all 2112
imp 2113 83
+ 279 8
= 290 2115
imp 2116 83
all 2117
imp 2118 83
imp 166 2119
imp 2114 2120
+ 645 0
= 2122 301
imp 2123 83
all 2124
imp 2125 83
+ 647 0
+ 301 8
= 2127 2128
imp 2129 83
all 2130
imp 2131 83
imp 92 2132
imp 2126 2133
all 2134
+ 203 54
+ 202 2136
+ 2137 0
= 2138 96
imp 2139 83
all 2140
imp 2141 83
+ 2137 20
+ 2143 0
= 2144 119
imp 2145 83
all 2146
imp 2147 83
imp 92 2148
imp 2142 2149
all 2150
all 2151
spec 128 316 249
spec 2152 264 2153
spec 2135 147 2154
spec 2121 8 2155
+ 267 0
= 2157 96
imp 2158 83
all 2159
imp 2160 83
= 97 234
imp 2162 83
all 2163
imp 2164 83
= 112 267
imp 2166 83
all 2167
imp 2168 83
+ 283 0
= 2170 8
imp 2171 83
all 2172
imp 2173 83
+ 267 8
= 2110 2175
imp 2176 83
all 2177
imp 2178 83
imp 2174 2179
imp 2169 2180
+ 203 0
= 2182 283
imp 2183 83
all 2184
imp 2185 83
+ 862 0
+ 283 8
= 2187 2188
imp 2189 83
all 2190
imp 2191 83
imp 92 2192
imp 2186 2193
all 2194
+ 202 0
= 2196 96
imp 2197 83
all 2198
imp 2199 83
+ 202 20
+ 2201 0
= 2202 119
imp 2203 83
all 2204
imp 2205 83
imp 92 2206
imp 2200 2207
all 2208
all 2209
spec 128 20 249
spec 2210 263 2211
spec 2195 234 2212
spec 2181 20 2213
= 20 263
= 112 8
imp 2216 83
all 2217
imp 2218 83
imp 1843 2219
spec 94 20 249
spec 2220 263 2221
= 0 234
refl 263
law 2224
subst 2223 263 20 249 2225
mp 2215 2222 2226
mp 2165 2214 2227
imp 850 2174
spec 94 234 249
spec 2229 20 2230
mp 235 2231 249
mp 2161 2228 2232
mp 2109 2156 2233
mp 178 2234 249
mp 274 2104 2235
mp 262 266 2236
intro 2237
mp 252 254 2238
mp 92 251 2239
s 96
+ 2241 0
= 2242 8
imp 2243 83
all 2244
imp 2245 83
imp 2246 83
imp 2247 246
spec 226 8 249
spec 2248 0 2249
+ 268 8
s 2251
+ 2252 0
= 2253 2251
imp 2254 83
all 2255
imp 2256 83
+ 316 0
spec 143 2258 249
+ 255 130
+ 2260 0
= 2261 2251
imp 2262 83
all 2263
imp 2264 83
= 2253 2260
imp 2266 83
all 2267
imp 2268 83
+ 284 20
s 2270
+ 2271 0
+ 279 2241
= 2272 2273
imp 2274 83
all 2275
imp 2276 83
+ 2273 0
= 2278 8
imp 2279 83
all 2280
imp 2281 83
= 2272 8
imp 2283 83
all 2284
imp 2285 83
imp 2282 2286
imp 2277 2287
+ 645 96
s 2289
+ 2290 0
= 2291 20
imp 2292 83
all 2293
imp 2294 83
= 2291 8
imp 2296 83
all 2297
imp 2298 83
imp 92 2299
imp 2295 2300
all 2301
+ 264 9
s 2258
spec 109 2304 249
spec 2302 2303 2305
spec 2288 2258 2306
+ 2304 1
= 2308 2303
spec 2267 1 249
+ 2252 1
= 2311 0
= 0 2260
= 2260 0
+ 1724 663
+ 1723 662
= 2316 333
+ 1728 670
= 2318 360
+ 1731 674
= 2320 365
imp 2319 2321
imp 453 2322
+ 1736 682
= 2324 8
+ 1739 686
= 2326 381
imp 2325 2327
imp 453 2328
all 2329
+ 1745 695
= 2331 8
+ 1748 699
= 2333 213
imp 2332 2334
imp 472 2335
all 2336
all 2337
spec 1765 662 1766
spec 2338 54 2339
spec 2330 333 2340
spec 2323 0 2341
mp 453 2342 521
+ 1776 730
= 2344 459
imp 455 2345
imp 349 2346
+ 1783 738
= 2348 381
imp 464 2349
imp 349 2350
all 2351
+ 1791 747
= 2353 213
imp 474 2354
imp 386 2355
all 2356
all 2357
spec 1805 342 1806
spec 2358 54 2359
spec 2352 332 2360
spec 2347 8 2361
mp 349 2362 448
mp 451 2363 626
mp 2317 2343 2364
= 9 663
= 2260 1838
imp 639 2367
imp 1837 2368
= 2241 0
= 2273 11
imp 2370 2371
imp 1842 2372
all 2373
spec 1854 9 1855
spec 2374 1724 2375
spec 2369 663 2376
mp 1835 2377 2064
= 1352 0
+ 937 936
+ 343 935
= 2381 662
+ 356 942
= 2383 670
+ 946 945
= 2385 674
imp 2384 2386
imp 572 2387
+ 375 952
= 2389 8
+ 956 955
= 2391 580
imp 2390 2392
imp 572 2393
all 2394
+ 393 963
= 2396 8
+ 967 966
= 2398 213
imp 2397 2399
imp 585 2400
all 2401
all 2402
+ 1228 486
= 2404 213
imp 1227 2405
imp 585 2406
all 2407
all 2408
all 2409
spec 607 343 608
spec 2410 935 2411
spec 2403 1 2412
spec 2395 662 2413
spec 2388 0 2414
mp 572 2415 614
+ 457 996
= 2417 730
imp 1245 2418
imp 349 2419
+ 466 1003
= 2421 381
imp 1252 2422
imp 349 2423
all 2424
+ 476 1011
= 2426 213
imp 1260 2427
imp 386 2428
all 2429
all 2430
spec 1670 934 1671
spec 2431 54 2432
spec 2425 342 2433
spec 2420 8 2434
mp 349 2435 448
mp 1243 2436 1341
mp 2382 2416 2437
= 1352 1347
imp 183 2439
imp 1346 2440
= 591 11
imp 1843 2442
imp 1351 2443
all 2444
spec 1357 8 1358
spec 2445 937 2446
spec 2441 936 2447
mp 1069 2448 1184
mp 1070 2449 1140
subst 2379 2380 663 2438 2450
spec 193 8 249
subst 639 1190 663 2451 2452
mp 2366 2378 2453
subst 2314 2315 334 2365 2454
refl 2303
law 2456
subst 2313 2303 334 2455 2457
= 2304 334
= 2252 1580
= 2311 1583
imp 1582 2461
imp 2460 2462
= 2271 8
+ 2271 1
= 2465 11
imp 1582 2466
imp 2464 2467
all 2468
= 2290 8
+ 2290 20
= 2471 11
imp 183 2472
imp 2470 2473
all 2474
all 2475
spec 190 2304 249
spec 2476 1 2477
spec 2469 334 2478
spec 2463 1405 2479
= 2252 0
+ 54 2258
+ 54 2251
= 2483 0
= 2258 1608
= 2251 0
= 2483 1347
imp 2486 2487
imp 1346 2488
= 2270 0
+ 54 2270
= 2491 11
imp 2490 2492
imp 1351 2493
all 2494
spec 1357 2258 1358
spec 2495 937 2496
spec 2489 1608 2497
mp 1069 2498 1184
+ 340 1193
+ 339 1192
= 2501 339
+ 354 1197
= 2503 354
+ 362 1200
= 2505 1614
imp 2504 2506
imp 349 2507
+ 373 1205
= 2509 8
+ 378 1208
= 2511 381
imp 2510 2512
imp 349 2513
all 2514
+ 391 1214
= 2516 8
+ 396 1217
= 2518 213
imp 2517 2519
imp 386 2520
all 2521
all 2522
spec 420 1192 443
spec 2523 54 2524
spec 2515 339 2525
spec 2508 0 2526
mp 349 2527 448
+ 456 1246
= 2529 456
imp 1775 2530
imp 453 2531
+ 465 1253
= 2533 381
imp 1782 2534
imp 453 2535
all 2536
+ 475 1261
= 2538 213
imp 1790 2539
imp 472 2540
all 2541
all 2542
spec 493 934 516
spec 2543 54 2544
spec 2537 338 2545
spec 2532 8 2546
mp 453 2547 521
mp 1773 2548 1832
mp 2502 2528 2549
= 2251 634
imp 88 2551
imp 632 2552
= 2270 11
imp 183 2554
imp 638 2555
all 2556
spec 652 0 653
spec 2557 340 2558
spec 2553 1193 2559
mp 630 2560 1188
mp 1344 2561 1395
subst 2486 2500 1608 2550 2562
mp 2485 2499 2563
subst 2484 1609 334 1707 2564
spec 193 2258 249
subst 2481 2482 334 2565 2566
mp 2459 2480 2567
mp 1578 2568 2098
subst 2312 1406 334 1577 2569
subst 2312 334 2303 2458 2570
mp 2309 2310 2571
intro 2572
mp 2269 2307 2573
+ 255 0
= 2575 268
imp 2576 83
all 2577
imp 2578 83
+ 279 0
= 2580 284
imp 2581 83
all 2582
imp 2583 83
+ 284 8
= 2278 2585
imp 2586 83
all 2587
imp 2588 83
imp 2246 2589
imp 2584 2590
+ 301 0
= 2592 645
imp 2593 83
all 2594
imp 2595 83
+ 1849 0
+ 645 8
= 2597 2598
imp 2599 83
all 2600
imp 2601 83
imp 92 2602
imp 2596 2603
all 2604
+ 644 202
+ 2606 0
= 2607 96
imp 2608 83
all 2609
imp 2610 83
+ 2606 20
+ 2612 0
= 2613 119
imp 2614 83
all 2615
imp 2616 83
imp 92 2617
imp 2611 2618
all 2619
all 2620
spec 128 264 249
spec 2621 316 2622
spec 2605 9 2623
spec 2591 0 2624
= 97 267
imp 2626 83
all 2627
imp 2628 83
+ 234 0
= 2630 96
imp 2631 83
all 2632
imp 2633 83
= 2157 111
imp 2635 83
all 2636
imp 2637 83
+ 111 8
= 2580 2639
imp 2640 83
all 2641
imp 2642 83
imp 2219 2643
imp 2638 2644
= 2170 203
imp 2646 83
all 2647
imp 2648 83
+ 1963 0
+ 203 8
= 2650 2651
imp 2652 83
all 2653
imp 2654 83
imp 92 2655
imp 2649 2656
all 2657
+ 644 0
= 2659 96
imp 2660 83
all 2661
imp 2662 83
+ 644 20
+ 2664 0
= 2665 119
imp 2666 83
all 2667
imp 2668 83
imp 92 2669
imp 2663 2670
all 2671
all 2672
spec 128 263 249
spec 2673 20 2674
spec 2658 20 2675
spec 2645 234 2676
= 263 20
= 2157 8
imp 2679 83
all 2680
imp 2681 83
imp 1973 2682
spec 94 263 249
spec 2683 20 2684
mp 2678 2685 249
mp 2634 2677 2686
= 20 234
spec 2220 234 2221
= 0 267
refl 234
law 2691
subst 2690 234 20 249 2692
mp 2688 2689 2693
mp 2629 2687 2694
mp 2579 2625 2695
mp 166 2696 249
mp 2265 2574 2697
mp 2257 2259 2698
intro 2699
mp 224 2250 2700
mp 158 2240 2701
intro 2702
imp 240 83
imp 2219 83
= 10 111
imp 2706 83
all 2707
imp 2708 83
imp 2705 2709
spec 180 20 249
spec 2710 96 2711
+ 827 111
s 2713
+ 2714 0
= 2715 2713
imp 2716 83
all 2717
imp 2718 83
+ 874 96
spec 143 2720 249
+ 644 96
+ 2722 0
= 2723 2713
imp 2724 83
all 2725
imp 2726 83
= 2715 2722
imp 2728 83
all 2729
imp 2730 83
+ 1 111
+ 2732 203
s 2733
+ 2734 0
+ 2136 111
= 2735 2736
imp 2737 83
all 2738
imp 2739 83
+ 2736 0
= 2741 8
imp 2742 83
all 2743
imp 2744 83
= 2735 8
imp 2746 83
all 2747
imp 2748 83
imp 2745 2749
imp 2740 2750
+ 430 202
s 2752
+ 2753 0
= 2754 20
imp 2755 83
all 2756
imp 2757 83
= 2754 8
imp 2759 83
all 2760
imp 2761 83
imp 92 2762
imp 2758 2763
all 2764
s 2720
spec 109 2766 249
spec 2765 1963 2767
spec 2751 2720 2768
+ 2766 1
= 2770 1963
spec 2729 1 249
+ 2714 1
= 2773 0
+ 350 54
+ 328 2775
+ 341 2776
+ 51 2777
= 0 2722
= 2722 0
+ 195 2775
+ 341 2781
+ 51 2782
+ 2783 661
+ 2782 660
= 2785 2777
+ 369 54
+ 329 2787
+ 195 2788
+ 2789 669
+ 350 2787
+ 195 2791
= 2790 2792
+ 51 2789
+ 2794 673
+ 51 2792
= 2795 2796
imp 2793 2797
imp 572 2798
+ 387 54
+ 351 2800
+ 329 2801
+ 2802 681
= 2803 8
+ 51 2802
+ 2805 685
= 2806 580
imp 2804 2807
imp 572 2808
all 2809
+ 404 54
+ 370 2811
+ 351 2812
+ 2813 694
= 2814 8
+ 51 2813
+ 2816 698
= 2817 213
imp 2815 2818
imp 585 2819
all 2820
all 2821
* 54 405
+ 2823 54
+ 388 2824
+ 370 2825
+ 2826 96
= 2827 8
+ 51 2826
+ 2829 486
= 2830 213
imp 2828 2831
imp 585 2832
all 2833
all 2834
all 2835
spec 607 2782 608
spec 2836 660 2837
spec 2822 1 2838
spec 2810 2777 2839
spec 2799 0 2840
mp 572 2841 614
+ 2781 659
= 2843 2776
+ 2788 668
= 2845 2791
+ 51 2788
+ 2847 729
+ 51 2791
= 2848 2849
imp 2846 2850
imp 572 2851
+ 2801 680
= 2853 8
+ 51 2801
+ 2855 737
= 2856 580
imp 2854 2857
imp 572 2858
all 2859
+ 2812 693
= 2861 8
+ 51 2812
+ 2863 746
= 2864 213
imp 2862 2865
imp 585 2866
all 2867
all 2868
+ 2825 96
= 2870 8
+ 51 2825
+ 2872 486
= 2873 213
imp 2871 2874
imp 585 2875
all 2876
all 2877
all 2878
spec 607 2781 608
spec 2879 659 2880
spec 2869 1 2881
spec 2860 2776 2882
spec 2852 8 2883
mp 572 2884 614
+ 2775 658
= 2886 2775
+ 2787 667
= 2888 2787
+ 51 2787
+ 2890 774
+ 55 2787
= 2891 2892
imp 2889 2893
imp 349 2894
+ 2800 679
= 2896 8
+ 51 2800
+ 2898 781
= 2899 381
imp 2897 2900
imp 349 2901
all 2902
+ 2811 692
= 2904 8
+ 51 2811
+ 2906 789
= 2907 213
imp 2905 2908
imp 386 2909
all 2910
all 2911
+ 2824 96
= 2913 8
+ 51 2824
+ 2915 413
= 2916 213
imp 2914 2917
imp 386 2918
all 2919
all 2920
all 2921
spec 429 2775 442
spec 2922 658 2923
spec 2912 54 2924
spec 2903 2775 2925
spec 2895 20 2926
mp 349 2927 448
+ 55 54
+ 2929 812
= 2930 2929
imp 453 2931
imp 453 2932
= 2930 381
imp 1325 2934
imp 453 2935
all 2936
= 2930 213
imp 1325 2938
imp 472 2939
all 2940
all 2941
+ 2929 486
= 2943 213
imp 592 2944
imp 472 2945
all 2946
all 2947
all 2948
spec 502 54 515
spec 2949 1 2950
spec 2942 54 2951
spec 2937 54 2952
spec 2933 96 2953
mp 453 2954 521
mp 453 2955 521
mp 2887 2928 2956
mp 2844 2885 2957
mp 2786 2842 2958
= 283 2783
+ 341 2789
= 644 2961
+ 2961 0
= 2722 2963
imp 1843 2964
imp 2962 2965
= 2136 8
= 2736 11
imp 1957 2968
imp 2967 2969
all 2970
+ 202 54
= 2972 8
+ 2972 20
= 2974 11
imp 183 2975
imp 2973 2976
all 2977
all 2978
spec 190 283 249
spec 2979 20 2980
spec 2971 2783 2981
spec 2966 661 2982
= 644 0
+ 350 1
+ 195 2985
+ 341 2986
+ 51 2987
+ 2988 937
+ 2987 343
= 2990 2782
+ 369 1
+ 329 2992
+ 195 2993
+ 2994 356
= 2995 2789
+ 51 2994
+ 2997 946
= 2998 2794
imp 2996 2999
imp 572 3000
+ 387 1
+ 351 3002
+ 329 3003
+ 3004 375
= 3005 8
+ 51 3004
+ 3007 956
= 3008 580
imp 3006 3009
imp 572 3010
all 3011
+ 404 1
+ 370 3013
+ 351 3014
+ 3015 393
= 3016 8
+ 51 3015
+ 3018 967
= 3019 213
imp 3017 3020
imp 585 3021
all 3022
all 3023
+ 2823 1
+ 388 3025
+ 370 3026
+ 3027 96
= 3028 8
+ 51 3027
+ 3030 486
= 3031 213
imp 3029 3032
imp 585 3033
all 3034
all 3035
all 3036
spec 607 2987 608
spec 3037 343 3038
spec 3024 1 3039
spec 3012 2782 3040
spec 3001 0 3041
mp 572 3042 614
+ 2986 342
= 3044 2781
+ 2993 355
= 3046 2788
+ 51 2993
+ 3048 457
= 3049 2847
imp 3047 3050
imp 572 3051
+ 3003 374
= 3053 8
+ 51 3003
+ 3055 466
= 3056 580
imp 3054 3057
imp 572 3058
all 3059
+ 3014 392
= 3061 8
+ 51 3014
+ 3063 476
= 3064 213
imp 3062 3065
imp 585 3066
all 3067
all 3068
+ 3026 96
= 3070 8
+ 51 3026
+ 3072 486
= 3073 213
imp 3071 3074
imp 585 3075
all 3076
all 3077
all 3078
spec 607 2986 608
spec 3079 342 3080
spec 3069 1 3081
spec 3060 2781 3082
spec 3052 8 3083
mp 572 3084 614
+ 2985 337
= 3086 2775
+ 2992 352
= 3088 2787
+ 51 2992
+ 3090 528
= 3091 2890
imp 3089 3092
imp 572 3093
+ 3002 371
= 3095 8
+ 51 3002
+ 3097 537
= 3098 580
imp 3096 3099
imp 572 3100
all 3101
+ 3013 389
= 3103 8
+ 51 3013
+ 3105 546
= 3106 213
imp 3104 3107
imp 585 3108
all 3109
all 3110
+ 3025 96
= 3112 8
+ 51 3025
+ 3114 486
= 3115 213
imp 3113 3116
imp 585 3117
all 3118
all 3119
all 3120
spec 607 2985 608
spec 3121 337 3122
spec 3111 1 3123
spec 3102 2775 3124
spec 3094 20 3125
mp 572 3126 614
+ 55 1
+ 3128 573
= 3129 2929
imp 349 3130
imp 453 3131
= 3129 381
imp 817 3133
imp 453 3134
all 3135
= 3129 213
imp 817 3137
imp 472 3138
all 3139
all 3140
+ 3128 486
= 3142 213
imp 828 3143
imp 472 3144
all 3145
all 3146
all 3147
spec 502 1 515
spec 3148 54 3149
spec 3141 54 3150
spec 3136 54 3151
spec 3132 96 3152
mp 453 3153 521
mp 349 3154 448
mp 3087 3127 3155
mp 3045 3085 3156
mp 2991 3043 3157
= 96 2988
+ 341 2994
= 111 3160
+ 3160 0
= 644 3162
imp 1073 3163
imp 3161 3164
= 2136 11
imp 1073 3166
imp 861 3167
all 3168
= 202 8
= 2201 11
imp 183 3171
imp 3170 3172
all 3173
all 3174
spec 190 96 249
spec 3175 54 3176
spec 3169 2988 3177
spec 3165 937 3178
= 0 3160
= 3160 0
spec 6 96 249
+ 1 2987
+ 1 2994
= 3184 5
= 2994 0
+ 1 2986
+ 1 2993
= 3188 5
= 2993 0
+ 1 2985
+ 1 2992
= 3192 5
= 2992 0
+ 96 1
add0 96
law 3196
= 2992 2
spec 56 96 249
refl 2985
law 3200
subst 3198 350 96 3199 3201
subst 3194 3195 96 3197 3202
refl 3191
law 3204
subst 3193 2985 96 3203 3205
+ 0 2992
= 2993 3207
refl 2986
law 3209
subst 3208 195 1 1113 3210
subst 3190 3191 827 3206 3211
subst 3190 827 96 3182 3212
refl 3187
law 3214
subst 3189 2986 96 3213 3215
+ 0 2993
= 2994 3217
refl 2987
law 3219
subst 3218 341 1 915 3220
subst 3186 3187 827 3216 3221
subst 3186 827 96 3182 3222
refl 3183
law 3224
subst 3185 2987 96 3223 3225
+ 0 2994
= 3160 3227
refl 2988
law 3229
subst 3228 51 1 926 3230
subst 3181 3183 827 3226 3231
subst 3181 827 96 3182 3232
subst 3180 2988 96 3233 3230
mp 3159 3179 3234
= 452 0
+ 937 1405
+ 946 1411
= 3238 946
imp 1199 3239
imp 572 3240
+ 956 1422
= 3242 580
imp 1207 3243
imp 572 3244
all 3245
+ 967 1434
= 3247 213
imp 1216 3248
imp 585 3249
all 3250
all 3251
spec 2410 1192 2411
spec 3252 1 3253
spec 3246 343 3254
spec 3241 0 3255
mp 572 3256 614
mp 1196 3257 1342
= 452 1347
imp 1582 3259
imp 1346 3260
= 452 11
imp 1582 3262
imp 1351 3263
all 3264
spec 1357 1 1358
spec 3265 937 3266
spec 3261 1405 3267
mp 1069 3268 1184
mp 1578 3269 2098
subst 3236 3237 937 3258 3270
spec 193 1 249
subst 1073 452 937 3271 3272
mp 1069 3235 3273
subst 2984 2989 2783 3158 3274
mp 2960 2983 3275
mp 847 3276 932
subst 2780 2784 2778 2959 3277
refl 1963
law 3279
subst 2779 1963 2778 3278 3280
+ 2778 1405
+ 2777 1192
= 3283 2777
+ 2792 1197
= 3285 2792
+ 2796 1411
= 3287 2796
imp 3286 3288
imp 572 3289
+ 369 2800
+ 329 3291
+ 3292 1205
= 3293 8
+ 51 3292
+ 3295 1422
= 3296 580
imp 3294 3297
imp 572 3298
all 3299
+ 387 2811
+ 351 3301
+ 3302 1214
= 3303 8
+ 51 3302
+ 3305 1434
= 3306 213
imp 3304 3307
imp 585 3308
all 3309
all 3310
+ 404 2824
+ 370 3312
+ 3313 96
= 3314 8
+ 51 3313
+ 3316 486
= 3317 213
imp 3315 3318
imp 585 3319
all 3320
all 3321
all 3322
spec 607 2777 608
spec 3323 1192 3324
spec 3311 1 3325
spec 3300 2777 3326
spec 3290 0 3327
mp 572 3328 614
+ 2776 934
= 3330 2776
+ 2791 941
= 3332 2791
+ 2849 1246
= 3334 2849
imp 3333 3335
imp 572 3336
+ 3291 951
= 3338 8
+ 51 3291
+ 3340 1253
= 3341 580
imp 3339 3342
imp 572 3343
all 3344
+ 3301 962
= 3346 8
+ 51 3301
+ 3348 1261
= 3349 213
imp 3347 3350
imp 585 3351
all 3352
all 3353
+ 3312 96
= 3355 8
+ 51 3312
+ 3357 486
= 3358 213
imp 3356 3359
imp 585 3360
all 3361
all 3362
all 3363
spec 607 2776 608
spec 3364 934 3365
spec 3354 1 3366
spec 3345 2776 3367
spec 3337 8 3368
mp 572 3369 614
+ 2892 1034
= 3371 2892
imp 2889 3372
imp 453 3373
+ 55 2800
+ 3375 1039
= 3376 381
imp 2897 3377
imp 453 3378
all 3379
+ 55 2811
+ 3381 1045
= 3382 213
imp 2905 3383
imp 472 3384
all 3385
all 3386
+ 55 2824
+ 3388 486
= 3389 213
imp 2914 3390
imp 472 3391
all 3392
all 3393
all 3394
spec 502 2775 515
spec 3395 658 3396
spec 3387 54 3397
spec 3380 2775 3398
spec 3374 20 3399
mp 453 3400 521
mp 2887 3401 2956
mp 3331 3370 3402
mp 3284 3329 3403
= 2766 2778
+ 341 2792
= 2714 3406
+ 3406 0
= 2773 3408
imp 1582 3409
imp 3407 3410
= 2734 8
+ 2734 1
= 3413 11
imp 1582 3414
imp 3412 3415
all 3416
= 2753 8
+ 2753 20
= 3419 11
imp 183 3420
imp 3418 3421
all 3422
all 3423
spec 190 2766 249
spec 3424 1 3425
spec 3417 2778 3426
spec 3411 1405 3427
= 2714 0
+ 54 2720
+ 54 2713
= 3431 0
+ 328 2985
+ 341 3433
+ 51 3434
+ 937 3435
+ 343 3434
= 3437 2777
+ 350 2992
+ 195 3439
+ 356 3440
= 3441 2792
+ 51 3440
+ 946 3443
= 3444 2796
imp 3442 3445
imp 572 3446
+ 369 3002
+ 329 3448
+ 375 3449
= 3450 8
+ 51 3449
+ 956 3452
= 3453 580
imp 3451 3454
imp 572 3455
all 3456
+ 387 3013
+ 351 3458
+ 393 3459
= 3460 8
+ 51 3459
+ 967 3462
= 3463 213
imp 3461 3464
imp 585 3465
all 3466
all 3467
spec 2410 3434 2411
spec 3468 1 3469
spec 3457 2777 3470
spec 3447 0 3471
mp 572 3472 614
+ 342 3433
= 3474 2776
+ 355 3439
= 3476 2791
+ 51 3439
+ 457 3478
= 3479 2849
imp 3477 3480
imp 572 3481
+ 374 3448
= 3483 8
+ 51 3448
+ 466 3485
= 3486 580
imp 3484 3487
imp 572 3488
all 3489
+ 392 3458
= 3491 8
+ 51 3458
+ 476 3493
= 3494 213
imp 3492 3495
imp 585 3496
all 3497
all 3498
spec 1277 3433 1278
spec 3499 1 3500
spec 3490 2776 3501
spec 3482 8 3502
mp 572 3503 614
+ 337 2985
= 3505 2775
+ 352 2992
= 3507 2787
+ 55 2992
+ 528 3509
= 3510 2892
imp 3508 3511
imp 349 3512
+ 371 3002
= 3514 8
+ 55 3002
+ 537 3516
= 3517 381
imp 3515 3518
imp 349 3519
all 3520
+ 389 3013
= 3522 8
+ 55 3013
+ 546 3524
= 3525 213
imp 3523 3526
imp 386 3527
all 3528
all 3529
spec 1698 2985 1699
spec 3530 54 3531
spec 3521 2775 3532
spec 3513 20 3533
mp 349 3534 448
+ 573 3128
= 3536 2929
imp 453 3537
imp 349 3538
= 3536 381
imp 1325 3540
imp 349 3541
all 3542
= 3536 213
imp 1325 3544
imp 386 3545
all 3546
all 3547
+ 573 413
= 3549 213
imp 592 3550
imp 386 3551
all 3552
all 3553
all 3554
spec 429 54 442
spec 3555 1 3556
spec 3548 54 3557
spec 3543 54 3558
spec 3539 96 3559
mp 349 3560 448
mp 453 3561 521
mp 3506 3535 3562
mp 3475 3504 3563
mp 3438 3473 3564
= 2720 3435
= 2713 0
= 3431 1347
imp 3567 3568
imp 1346 3569
= 2733 0
+ 54 2733
= 3572 11
imp 3571 3573
imp 1351 3574
all 3575
spec 1357 2720 1358
spec 3576 937 3577
spec 3570 3435 3578
mp 1069 3579 1184
+ 661 2988
+ 660 2987
= 3582 3434
+ 669 2994
= 3584 3440
+ 673 2997
= 3586 3443
imp 3585 3587
imp 572 3588
+ 681 3004
= 3590 8
+ 685 3007
= 3592 580
imp 3591 3593
imp 572 3594
all 3595
+ 694 3015
= 3597 8
+ 698 3018
= 3599 213
imp 3598 3600
imp 585 3601
all 3602
all 3603
spec 718 2987 719
spec 3604 1 3605
spec 3596 3434 3606
spec 3589 0 3607
mp 572 3608 614
+ 659 2986
= 3610 3433
+ 668 2993
= 3612 3439
+ 729 3048
= 3614 3478
imp 3613 3615
imp 572 3616
+ 680 3003
= 3618 8
+ 737 3055
= 3620 580
imp 3619 3621
imp 572 3622
all 3623
+ 693 3014
= 3625 8
+ 746 3063
= 3627 213
imp 3626 3628
imp 585 3629
all 3630
all 3631
+ 756 486
= 3633 213
imp 755 3634
imp 585 3635
all 3636
all 3637
all 3638
spec 607 659 608
spec 3639 2986 3640
spec 3632 1 3641
spec 3624 3433 3642
spec 3617 8 3643
mp 572 3644 614
+ 658 2985
= 3646 2985
+ 667 2992
= 3648 2992
+ 774 3090
= 3650 3509
imp 3649 3651
imp 453 3652
+ 679 3002
= 3654 8
+ 781 3097
= 3656 381
imp 3655 3657
imp 453 3658
all 3659
+ 692 3013
= 3661 8
+ 789 3105
= 3663 213
imp 3662 3664
imp 472 3665
all 3666
all 3667
spec 805 2985 806
spec 3668 54 3669
spec 3660 2985 3670
spec 3653 20 3671
mp 453 3672 521
+ 812 3128
= 3674 3128
imp 572 3675
imp 349 3676
= 571 8
= 3674 381
imp 3678 3679
imp 349 3680
all 3681
= 3674 213
imp 3678 3683
imp 386 3684
all 3685
all 3686
+ 812 413
= 3688 213
imp 828 3689
imp 386 3690
all 3691
all 3692
all 3693
spec 429 1 442
spec 3694 1 3695
spec 3687 54 3696
spec 3682 1 3697
spec 3677 96 3698
mp 349 3699 448
mp 572 3700 614
mp 3647 3673 3701
mp 3611 3645 3702
mp 3583 3609 3703
= 874 661
= 827 848
= 2713 851
imp 1957 3707
imp 3706 3708
= 2732 8
= 203 0
= 2733 11
imp 3711 3712
imp 3710 3713
all 3714
= 430 8
+ 430 20
= 3717 11
imp 183 3718
imp 3716 3719
all 3720
all 3721
spec 190 874 249
spec 3722 96 3723
spec 3715 661 3724
spec 3709 2988 3725
= 827 0
+ 1405 661
+ 1192 660
= 3729 660
+ 1197 669
= 3731 669
+ 1411 673
= 3733 673
imp 3732 3734
imp 572 3735
+ 1205 681
= 3737 8
+ 1422 685
= 3739 580
imp 3738 3740
imp 572 3741
all 3742
+ 1214 694
= 3744 8
+ 1434 698
= 3746 213
imp 3745 3747
imp 585 3748
all 3749
all 3750
+ 51 1998
+ 3752 486
= 3753 213
imp 2000 3754
imp 585 3755
all 3756
all 3757
all 3758
spec 607 1192 608
spec 3759 660 3760
spec 3751 1 3761
spec 3743 660 3762
spec 3736 0 3763
mp 572 3764 614
+ 934 659
= 3766 659
+ 941 668
= 3768 668
+ 1246 729
= 3770 729
imp 3769 3771
imp 572 3772
+ 951 680
= 3774 8
+ 1253 737
= 3776 580
imp 3775 3777
imp 572 3778
all 3779
+ 962 693
= 3781 8
+ 1261 746
= 3783 213
imp 3782 3784
imp 585 3785
all 3786
all 3787
spec 2037 659 2038
spec 3788 1 3789
spec 3780 659 3790
spec 3773 8 3791
mp 572 3792 614
+ 658 658
= 3794 658
+ 667 667
= 3796 667
+ 1034 774
= 3798 774
imp 3797 3799
imp 349 3800
+ 679 679
= 3802 8
+ 1039 781
= 3804 381
imp 3803 3805
imp 349 3806
all 3807
+ 692 692
= 3809 8
+ 1045 789
= 3811 213
imp 3810 3812
imp 386 3813
all 3814
all 3815
+ 1052 413
= 3817 213
imp 797 3818
imp 386 3819
all 3820
all 3821
all 3822
spec 429 658 442
spec 3823 658 3824
spec 3816 54 3825
spec 3808 658 3826
spec 3801 20 3827
mp 349 3828 448
+ 812 812
= 3830 812
imp 572 3831
imp 572 3832
= 3830 580
imp 3678 3834
imp 572 3835
all 3836
= 3830 213
imp 3678 3838
imp 585 3839
all 3840
all 3841
spec 835 1 836
spec 3842 1 3843
spec 3837 1 3844
spec 3833 96 3845
mp 572 3846 614
mp 572 3847 614
mp 3795 3829 3848
mp 3767 3793 3849
mp 3730 3765 3850
+ 341 1197
= 1 3852
+ 3852 0
= 827 3854
imp 1843 3855
imp 3853 3856
= 1 8
= 2732 11
imp 1957 3859
imp 3858 3860
all 3861
= 874 11
imp 183 3863
imp 3858 3864
all 3865
all 3866
spec 190 1 249
spec 3867 20 3868
spec 3862 1405 3869
spec 3857 661 3870
mp 1578 3871 2098
mp 847 3872 932
subst 3727 3728 661 3851 3873
mp 3705 3726 3874
mp 3159 3875 3234
subst 3567 3581 3435 3704 3876
mp 3566 3580 3877
subst 3432 3436 2778 3565 3878
spec 193 2720 249
subst 3429 3430 2778 3879 3880
mp 3405 3428 3881
mp 1578 3882 2098
subst 2774 3282 2778 3404 3883
subst 2774 2778 1963 3281 3884
mp 2771 2772 3885
intro 3886
mp 2731 2769 3887
= 2659 827
imp 3889 83
all 3890
imp 3891 83
+ 2136 0
= 3893 2732
imp 3894 83
all 3895
imp 3896 83
+ 2732 8
= 2741 3898
imp 3899 83
all 3900
imp 3901 83
imp 2219 3902
imp 3897 3903
+ 2972 0
= 3905 430
imp 3906 83
all 3907
imp 3908 83
+ 2974 0
+ 430 8
= 3910 3911
imp 3912 83
all 3913
imp 3914 83
imp 92 3915
imp 3909 3916
all 3917
+ 405 54
+ 3919 0
= 3920 96
imp 3921 83
all 3922
imp 3923 83
+ 3919 20
+ 3925 0
= 3926 119
imp 3927 83
all 3928
imp 3929 83
imp 92 3930
imp 3924 3931
all 3932
all 3933
spec 128 283 249
spec 3934 874 3935
spec 3918 20 3936
spec 3904 96 3937
= 192 96
imp 3939 83
all 3940
imp 3941 83
= 112 1
imp 3943 83
all 3944
imp 3945 83
= 2182 1
imp 3947 83
all 3948
imp 3949 83
= 192 8
imp 3951 83
all 3952
imp 3953 83
= 3893 1093
imp 3955 83
all 3956
imp 3957 83
imp 3954 3958
imp 3950 3959
= 2196 1
imp 3961 83
all 3962
imp 3963 83
= 2202 1093
imp 3965 83
all 3966
imp 3967 83
imp 92 3968
imp 3964 3969
all 3970
+ 405 0
= 3972 96
imp 3973 83
all 3974
imp 3975 83
+ 405 20
+ 3977 0
= 3978 119
imp 3979 83
all 3980
imp 3981 83
imp 92 3982
imp 3976 3983
all 3984
all 3985
spec 128 96 249
spec 3986 1 3987
spec 3971 54 3988
spec 3960 20 3989
= 96 1
= 2182 8
imp 3992 83
all 3993
imp 3994 83
imp 1957 3995
spec 94 96 249
spec 3996 1 3997
mp 3991 3998 249
mp 3946 3990 3999
mp 3942 4000 249
mp 3892 3938 4001
mp 240 4002 249
mp 2727 3888 4003
mp 2719 2721 4004
intro 4005
mp 2704 2712 4006
mp 233 249 4007
mp 235 2703 4008
intro 4009
imp 242 83
imp 236 4011
mp 242 249 249
intro 4013
intro 4014
mp 4012 249 4015
intro 4016
dne 4017
mp 242 4010 4018
intro 4019
mp 236 249 249
intro 4021
intro 4022
mp 4012 249 4023
intro 4024
dne 4025
mp 236 4020 4026
intro 4027
intro 4028
intro 4029
intro 4030
gen 4031
gen 4032
gen 4033
gen 4034
intro 4035
imp 158 83
spec 180 0 249
spec 179 8 4038
mp 4037 4039 249
mp 166 249 4040
intro 4041
dne 4042
intro 4043
gen 4044
gen 4045
mp 227 4036 4046
intro 4047
* 405 8
+ 4049 203
* 202 8
+ 4051 111
+ 4050 4052
= 4053 0
* 204 0
+ 4055 206
+ 405 202
* 4057 8
+ 203 111
+ 4058 4059
= 4060 0
+ 70 206
* 96 8
+ 4063 4059
+ 4063 0
= 4064 4065
refl 4062
law 4067
subst 4066 206 8 249 4068
+ 64 4059
= 4060 4070
refl 4056
law 4072
subst 4071 204 20 249 4073
subst 4061 4062 213 4069 4074
* 0 203
* 0 202
+ 96 111
+ 4077 4078
+ 4076 4079
= 0 4060
+ 4076 4077
+ 4082 4078
* 8 202
* 8 405
+ 4084 4085
+ 4086 0
+ 4085 0
+ 4084 4088
= 4087 4089
* 20 405
+ 4091 8
+ 4092 0
+ 4091 11
= 4093 4094
all 4095
spec 26 4076 249
spec 4096 4077 4097
spec 4090 4078 4098
+ 4082 206
+ 4086 4059
= 4101 4087
+ 0 203
= 2182 4103
spec 18 111 249
spec 4104 96 4105
refl 4100
law 4107
subst 4102 206 4078 4106 4108
+ 0 4059
= 4060 4110
= 4058 0
+ 203 202
* 4113 0
+ 202 405
* 4115 8
= 4116 0
+ 210 208
+ 4051 4049
= 4119 0
+ 4076 208
+ 4084 4049
+ 4084 0
= 4122 4123
* 405 0
* 0 405
= 4125 4126
spec 66 202 249
spec 4127 0 4128
refl 4121
law 4130
subst 4124 208 4077 4129 4131
+ 0 4049
= 4119 4133
= 208 4077
spec 66 203 249
spec 4135 0 4136
refl 4118
law 4138
subst 4134 210 4076 4137 4139
subst 4120 4121 4082 4132 4140
* 4115 0
+ 208 4125
= 4142 4143
+ 405 8
* 4145 0
+ 4125 59
= 4146 4147
all 4148
spec 80 203 249
spec 4149 202 4150
spec 4144 0 4151
subst 4117 4118 4082 4141 4152
= 4058 64
+ 0 405
= 3972 4155
spec 18 202 249
spec 4156 203 4157
refl 4055
law 4159
subst 4154 204 4113 4158 4160
subst 4112 4114 4082 4153 4161
subst 4111 4055 4082 4162 4073
subst 4061 4100 4083 4109 4163
subst 4061 4083 4080 4099 4164
subst 4081 4056 4080 4165 4073
+ 4077 111
+ 4076 96
+ 4167 4168
+ 4085 203
+ 4084 111
+ 4170 4171
= 4172 0
+ 4076 4078
+ 4077 4174
+ 4085 4123
= 4176 4089
v n8
* 20 4178
+ 4179 11
+ 4179 0
+ 8 4181
= 4180 4182
all 4183
spec 37 4077 249
spec 4184 4076 4185
spec 4177 4078 4186
+ 111 4168
+ 4077 4188
+ 203 4171
+ 4085 4190
= 4191 4088
= 4190 0
+ 4076 206
+ 4084 4059
= 4195 4123
refl 4194
law 4197
subst 4196 206 4078 4106 4198
+ 203 4123
+ 4084 2182
= 4200 4201
+ 202 11
+ 8 2196
= 4203 4204
all 4205
spec 37 111 249
spec 4206 4076 4207
spec 4202 96 4208
subst 4193 4194 4174 4199 4209
refl 4189
law 4211
subst 4192 4188 4174 4210 4212
+ 4170 0
+ 4085 2182
= 4214 4215
+ 4179 8
+ 4217 0
= 4218 4180
all 4219
spec 26 4077 249
spec 4220 111 4221
spec 4216 4168 4222
subst 4173 4189 4175 4213 4223
subst 4173 4175 4080 4187 4224
+ 4167 211
+ 4170 4052
= 4227 4214
+ 0 111
= 4052 4229
refl 211
law 4231
subst 4230 210 4076 4137 4232
refl 4226
law 4234
subst 4228 211 4168 4233 4235
+ 0 4052
= 4053 4237
= 4050 4103
refl 209
law 4240
subst 4239 208 4077 4129 4241
refl 212
law 4243
subst 4238 209 4167 4242 4244
subst 4054 4226 4169 4236 4245
subst 4054 4169 4080 4225 4246
subst 4054 4080 4056 4166 4247
subst 4054 4056 213 4075 4248
intro 4249
intro 4250
gen 4251
gen 4252
gen 4253
gen 4254
gen 4255
gen 4256
gen 4257
mp 223 4048 4258
intro 4259
+ 329 8
= 0 4261
= 4261 0
spec 6 0 249
= 4261 16
refl 196
law 4266
subst 4265 195 1 1113 4267
subst 4263 5 0 4264 4268
subst 4262 196 0 4269 4267
subst 183 0 196 4270 249
intro 4271
gen 4272
gen 4273
gen 4274
mp 201 4260 4275
intro 4276
spec 18 0 249
spec 17 54 4278
s 2
s 1099
= 4281 147
refl 4280
law 4283
subst 4282 2 0 1367 4284
addS 0 1
law 4286
subst 1973 4280 147 4285 4287
subst 2223 263 147 4288 2225
subst 633 263 192 4279 4289
gen 4290
mp 194 4277 4291
intro 4292
= 206 0
+ 8 20
+ 20 96
= 4296 28
refl 4295
law 4298
subst 4297 20 0 249 4299
+ 0 96
= 206 4301
refl 184
law 4303
subst 4302 96 8 249 4304
subst 4294 4295 11 4300 4305
intro 4306
intro 4307
gen 4308
gen 4309
gen 4310
gen 4311
mp 191 4293 4312
intro 4313
= 0 8
imp 4315 83
spec 169 0 249
spec 168 8 4317
imp 105 83
imp 4319 246
spec 160 8 249
spec 4320 0 4321
mp 154 4322 249
mp 158 4318 4323
imp 183 105
spec 94 8 249
spec 4325 0 4326
refl 0
law 4328
subst 4315 0 8 249 4329
mp 88 4327 4330
mp 92 249 4331
intro 4332
mp 4316 4324 4333
intro 4334
gen 4335
gen 4336
mp 181 4314 4337
intro 4338
= 131 20
imp 4340 83
all 4341
imp 4342 83
spec 143 8 249
= 2242 20
imp 4345 83
all 4346
imp 4347 83
imp 92 2246
imp 4348 4349
= 229 20
imp 4351 83
all 4352
imp 4353 83
= 229 8
imp 4355 83
all 4356
imp 4357 83
imp 92 4358
imp 4354 4359
all 4360
spec 109 9 249
spec 4361 0 4362
spec 4350 8 4363
imp 183 83
imp 4365 2246
imp 105 4366
spec 169 8 249
spec 4367 0 4368
mp 92 4369 249
mp 162 4370 249
mp 166 4364 4371
mp 158 4372 249
mp 4343 4344 4373
intro 4374
dne 4375
intro 4376
intro 4377
gen 4378
gen 4379
mp 174 4339 4380
intro 4381
spec 152 0 249
mp 146 4383 249
spec 231 0 249
+ 228 8
= 4386 0
= 0 96
= 0 117
refl 119
law 4390
subst 4389 119 20 249 4391
refl 20
law 4393
subst 4388 20 119 4392 4394
= 4386 112
= 0 20
refl 8
law 4398
subst 4397 8 147 249 4399
+ 54 4301
+ 96 147
+ 111 9
= 0 4403
= 4403 0
+ 96 192
+ 111 1190
= 4407 0
+ 54 97
+ 54 2639
= 4410 192
= 112 4229
spec 18 96 249
spec 4412 0 4413
refl 4409
law 4415
subst 4411 97 4301 4414 4416
+ 111 192
+ 54 112
= 4418 4419
+ 203 11
+ 8 2182
= 4421 4422
all 4423
spec 37 96 249
spec 4424 54 4425
spec 4420 0 4426
subst 4408 4409 4401 4417 4427
= 4403 112
refl 4402
law 4430
subst 4429 147 192 4290 4431
subst 4405 4406 4401 4428 4432
subst 4404 4402 4401 4433 4431
+ 591 0
+ 54 111
+ 4436 8
= 4437 0
+ 4436 0
= 4439 4419
+ 1190 0
+ 54 11
= 4441 4442
all 4443
spec 26 54 249
spec 4444 96 4445
spec 4440 0 4446
subst 4438 4409 4401 4417 4447
= 4386 16
= 228 0
spec 4412 54 4413
= 0 644
s 3195
+ 111 1
s 4454
= 4455 147
refl 4453
law 4457
subst 4456 3195 96 3197 4458
addS 96 1
law 4460
subst 2984 4453 2241 4459 4461
refl 283
law 4463
subst 4452 283 2241 4462 4464
subst 4450 283 591 4451 4465
refl 2242
law 4467
subst 4449 2241 591 4466 4468
subst 4387 4435 4401 4448 4469
subst 4387 4401 4402 4434 4470
subst 4396 147 8 4400 4471
subst 4387 119 20 4395 4472
mp 4345 4385 4473
intro 4474
mp 233 249 4475
intro 4476
gen 4477
mp 150 4384 4478
intro 4479
dne 4480
mp 4348 249 4481
intro 4482
= 96 97
subst 4315 0 1 249 4329
= 0 3195
refl 884
law 4487
subst 4486 884 20 886 4488
subst 4484 1 0 4485 4489
subst 1843 28 8 249 4490
mp 40 249 4491
intro 4492
dne 4493
mp 4348 249 4494
intro 4495
mp 146 4483 4496
intro 4497
dne 4498
mp 4348 249 4499
intro 4500
gen 4501
mp 91 249 4502
intro 4503
dne 4504
intro 4505
intro 4506
gen 4507
gen 4508
mp 170 4382 4509
intro 4510
= 11 130
imp 4512 83
all 4513
imp 4514 83
imp 224 4515
all 4516
imp 160 4517
all 4518
imp 86 83
= 11 1
imp 4521 83
all 4522
imp 4523 83
imp 4520 4524
all 4525
ind 160
spec 86 0 249
mp 86 249 4528
intro 4529
dne 4530
intro 4531
gen 4532
mp 4526 4527 4533
= 28 2241
imp 4535 83
all 4536
imp 4537 83
= 11 228
imp 4539 83
all 4540
imp 4541 83
spec 137 0 249
spec 136 20 4543
= 11 111
imp 4545 83
all 4546
imp 4547 83
imp 2705 4548
spec 4549 0 249
= 229 9
imp 4551 83
all 4552
imp 4553 83
imp 2219 4554
spec 137 20 249
spec 4555 0 4556
mp 105 4557 249
subst 4358 147 8 4400 4558
mp 4348 249 4559
intro 4560
mp 4319 4550 4561
mp 246 4544 4562
subst 4542 147 8 4400 4563
mp 4538 249 4564
intro 4565
gen 4566
mp 150 4384 4567
intro 4568
dne 4569
mp 4515 249 4570
intro 4571
= 11 2241
imp 4573 83
all 4574
imp 4575 83
spec 86 9 249
subst 4576 1 0 4485 4577
mp 4515 249 4578
intro 4579
mp 146 4572 4580
intro 4581
dne 4582
intro 4583
gen 4584
intro 4585
gen 4586
mp 4519 4534 4587
mp 161 4511 4588
intro 4589
= 147 1
imp 4591 83
= 9 147
imp 4593 83
all 4594
imp 4595 83
imp 4592 4596
imp 152 4597
all 4598
imp 2088 83
= 1 147
imp 4601 83
all 4602
imp 4603 83
imp 4600 4604
ind 152
mp 2088 249 2094
intro 4607
dne 4608
intro 4609
mp 4605 4606 4610
= 147 147
spec 4594 0 249
refl 147
law 4614
mp 4612 4613 4615
intro 4616
intro 4617
intro 4618
gen 4619
mp 4599 4611 4620
mp 153 4590 4621
intro 4622
nz 0
law 4624
+ 8 147
= 4626 1099
+ 0 9
= 4628 2
= 9 1
imp 4629 4630
+ 0 130
= 4632 16
= 130 8
imp 4633 4634
all 4635
spec 49 147 249
spec 4636 1 4637
spec 4631 8 4638
+ 20 9
= 4640 0
+ 130 8
= 4642 0
= 0 884
refl 1099
law 4645
subst 4644 1099 8 1101 4646
subst 4643 8 1099 4647 249
+ 54 16
= 0 4642
+ 1352 8
= 4651 0
+ 54 21
= 4653 192
= 28 45
spec 18 8 249
spec 4655 0 4656
refl 4442
law 4658
subst 4654 11 16 4657 4659
+ 1352 0
+ 54 28
= 4661 4662
spec 4444 8 4445
spec 4663 0 4664
subst 4652 4442 4649 4660 4665
= 4642 16
spec 4655 54 4656
s 884
= 4669 147
refl 4281
law 4671
subst 4670 1099 8 1101 4672
addS 8 1
law 4674
subst 850 4281 9 4673 4675
subst 2690 234 9 4676 2692
subst 639 234 1190 4668 4677
refl 10
law 4679
subst 4667 9 1190 4678 4680
subst 4643 4441 4649 4666 4681
subst 4650 10 4649 4682 4680
+ 8 192
+ 20 1190
= 4685 0
+ 20 192
= 4687 4662
+ 96 11
+ 8 97
= 4689 4690
all 4691
spec 37 8 249
spec 4692 54 4693
spec 4688 0 4694
subst 4686 4442 4649 4660 4695
= 4640 28
refl 4626
law 4698
subst 4697 147 192 4290 4699
subst 4641 4684 4649 4696 4700
subst 4641 4649 10 4683 4701
subst 4641 10 1099 4648 4702
mp 4627 4639 4703
mp 4591 4625 4704
mp 83 249 4705
intro 4706
gen 4707
mp 141 249 4708
intro 4709
dne 4710
intro 4711
gen 4712
mp 144 4623 4713
intro 4714
= 2242 130
imp 4716 83
all 4717
imp 4718 83
spec 4717 0 249
+ 2241 8
= 4721 147
= 0 119
refl 28
law 4724
subst 4723 28 8 249 4725
subst 4397 8 28 4726 4399
= 4721 0
+ 54 45
s 28
s 119
= 0 4731
= 4731 0
+ 45 54
+ 8 96
+ 4735 54
= 4736 0
+ 0 1352
= 4684 4442
spec 37 0 249
spec 36 54 4740
spec 4739 20 4741
+ 0 267
+ 8 283
= 4744 11
= 97 4301
spec 18 20 249
spec 4746 54 4747
refl 4743
law 4749
subst 4745 267 1352 4748 4750
+ 4735 0
= 4752 4690
spec 26 0 249
spec 25 20 4754
spec 4753 54 4755
subst 4737 4743 4738 4751 4756
subst 4737 4738 4729 4742 4757
s 45
= 0 4736
+ 45 1
s 4761
+ 4735 1
s 4763
= 4764 147
add0 45
law 4766
refl 4762
law 4768
subst 4765 4761 45 4767 4769
addS 45 1
law 4771
subst 4737 4762 4759 4770 4772
refl 4734
law 4774
subst 4760 4734 4759 4773 4775
= 4731 147
spec 4746 0 4747
refl 4730
law 4779
subst 4777 28 45 4778 4780
subst 4733 4759 4734 4776 4781
subst 4733 4734 4729 4758 4782
subst 4732 4730 4729 4783 4780
+ 591 8
= 4785 0
+ 54 119
= 4787 192
refl 4662
law 4789
subst 4788 28 45 4778 4790
= 4435 4409
spec 4444 20 4445
spec 4792 0 4793
subst 4786 4662 4729 4791 4794
= 4721 16
= 0 283
= 4453 147
refl 4669
law 4799
subst 4798 884 20 886 4800
addS 20 1
law 4802
subst 856 4669 130 4801 4803
refl 267
law 4805
subst 4797 267 130 4804 4806
subst 2370 267 1352 4748 4807
refl 131
law 4809
subst 4796 130 1352 4808 4810
subst 4728 4661 4729 4795 4811
subst 4728 4729 4730 4784 4812
subst 4722 28 8 4727 4813
mp 132 4720 4814
intro 4815
mp 4719 249 4816
intro 4817
gen 4818
mp 91 249 4819
intro 4820
dne 4821
intro 4822
gen 4823
gen 4824
mp 138 4715 4825
intro 4826
+ 203 96
+ 4828 0
= 4829 117
imp 4830 83
all 4831
imp 4832 83
+ 202 111
+ 4834 0
= 4835 4828
imp 4836 83
all 4837
imp 4838 83
+ 4828 11
= 4840 117
spec 4837 11 249
+ 4834 21
= 4843 4301
= 0 203
= 0 2201
refl 2651
law 4847
subst 4846 2651 111 249 4848
refl 111
law 4850
subst 4845 111 2651 4849 4851
= 4843 2202
= 0 2639
refl 97
law 4855
subst 4854 97 20 249 4856
subst 4388 20 97 4857 4394
= 4843 0
+ 96 203
+ 8 4860
+ 0 4861
+ 2651 97
+ 2201 2639
= 0 4864
= 4864 0
+ 8 203
+ 4867 4301
+ 20 202
+ 8 111
+ 4869 4870
= 4871 0
+ 0 4860
+ 8 4873
spec 4692 0 4693
spec 35 4860 4875
+ 203 4301
+ 8 4877
+ 202 4870
+ 20 4879
= 4880 28
= 4879 0
+ 0 4828
+ 8 4834
= 4884 11
+ 0 202
= 2196 4886
spec 18 203 249
spec 4887 96 4888
refl 4883
law 4890
subst 4885 4828 4860 4889 4891
+ 405 11
+ 8 3972
= 4893 4894
all 4895
spec 37 203 249
spec 4896 0 4897
spec 4205 96 4898
subst 4882 4883 4873 4892 4899
refl 4878
law 4901
subst 4881 4877 4873 4900 4902
+ 4869 0
+ 20 2196
= 4904 4905
+ 119 0
= 4907 4689
all 4908
spec 26 8 249
spec 4909 203 4910
spec 4906 4301 4911
subst 4872 4878 4874 4903 4912
subst 4872 4874 4862 4876 4913
+ 4867 97
+ 4869 2639
= 4916 4904
refl 4915
law 4918
subst 4917 97 4301 4414 4919
+ 0 2639
= 4864 4921
spec 4887 8 4888
refl 4863
law 4924
subst 4922 2651 4867 4923 4925
subst 4866 4915 4868 4920 4926
subst 4866 4868 4862 4914 4927
subst 4865 4863 4862 4928 4925
+ 4860 16
+ 111 202
+ 4931 4295
= 4932 0
+ 0 4867
+ 96 4934
+ 8 4869
+ 111 4936
= 4937 0
+ 96 4867
+ 0 4939
+ 111 4869
+ 8 4941
= 4942 11
+ 111 28
+ 20 112
= 4944 4945
spec 4424 8 4425
spec 4946 203 4947
refl 4940
law 4949
subst 4943 4939 4861 4948 4950
+ 111 11
+ 8 112
= 4952 4953
spec 4424 0 4425
spec 4954 4867 4955
subst 4938 4940 4862 4951 4956
+ 203 16
+ 96 4958
+ 202 4295
+ 111 4960
= 4961 112
= 4960 0
+ 0 2651
+ 8 2201
= 4965 11
refl 4964
law 4967
subst 4966 2651 4867 4923 4968
spec 4205 8 4898
subst 4963 4964 4934 4969 4970
refl 4959
law 4972
subst 4962 4958 4934 4971 4973
+ 4931 0
+ 111 2196
= 4975 4976
+ 2651 0
= 4978 4421
all 4979
spec 26 96 249
spec 4980 203 4981
spec 4977 16 4982
subst 4933 4959 4935 4974 4983
subst 4933 4935 4862 4957 4984
+ 4860 11
+ 4931 21
= 4987 4975
refl 4986
law 4989
subst 4988 11 16 4657 4990
+ 0 21
= 4843 4992
refl 4840
law 4994
subst 4993 4828 4860 4889 4995
subst 4859 4986 4930 4991 4996
subst 4859 4930 4862 4985 4997
subst 4859 4862 4863 4929 4998
subst 4853 97 20 4858 4999
subst 4844 2651 111 4852 5000
mp 4841 4842 5001
intro 5002
mp 4839 249 5003
intro 5004
gen 5005
mp 100 249 5006
intro 5007
dne 5008
mp 4833 249 5009
intro 5010
gen 5011
mp 115 249 5012
intro 5013
dne 5014
intro 5015
intro 5016
gen 5017
gen 5018
gen 5019
gen 5020
mp 129 4827 5021
intro 5022
= 112 20
imp 5024 83
all 5025
imp 5026 83
= 2182 96
imp 5028 83
all 5029
imp 5030 83
= 4952 20
spec 5029 11 249
+ 203 21
= 5034 0
= 5034 16
= 0 111
= 0 862
refl 2639
law 5039
subst 5038 2639 96 249 5040
refl 96
law 5042
subst 5037 96 2639 5041 5043
+ 0 4870
+ 2639 0
+ 862 8
= 0 5047
= 5047 0
+ 4870 0
+ 20 203
+ 5051 8
= 5052 0
+ 8 4229
spec 35 111 4875
+ 20 2651
= 5056 28
spec 4104 0 4105
refl 4953
law 5059
subst 5057 112 4229 5058 5060
+ 5051 0
+ 20 2182
= 5062 5063
spec 4909 111 4910
spec 5064 0 5065
subst 5053 4953 5054 5061 5066
subst 5053 5054 5045 5055 5067
= 5047 16
spec 4104 8 4105
refl 5046
law 5071
subst 5069 2639 4870 5070 5072
subst 5049 5050 5045 5068 5073
subst 5048 5046 5045 5074 5072
+ 111 16
+ 203 4295
= 5077 0
+ 8 862
= 5079 11
refl 4921
law 5081
subst 5080 2639 4870 5070 5082
spec 4206 0 4207
spec 4423 8 5084
subst 5078 4921 5045 5083 5085
= 5034 2182
refl 4952
law 5088
subst 5087 11 16 4657 5089
subst 5035 5076 5045 5086 5090
subst 5035 5045 5046 5075 5091
subst 5036 2639 96 5044 5092
subst 5035 97 20 4858 5093
mp 5032 5033 5094
intro 5095
mp 5031 249 5096
intro 5097
gen 5098
mp 100 249 5099
intro 5100
dne 5101
mp 5027 249 5102
intro 5103
gen 5104
mp 100 249 5105
intro 5106
dne 5107
intro 5108
intro 5109
gen 5110
gen 5111
gen 5112
mp 110 5023 5113
intro 5114
= 1099 0
spec 90 1 249
= 884 0
subst 5118 8 0 249 1101
mp 5116 5117 5119
intro 5120
intro 5121
gen 5122
gen 5123
mp 95 5115 5124
intro 5125
spec 84 0 249
mp 6 5127 4264
intro 5128
gen 5129
mp 87 5126 5130
intro 5131
* 184 8
= 5133 0
* 0 21
* 8 184
= 5136 0
* 0 20
+ 5138 64
* 8 96
* 8 20
+ 5140 5141
= 5142 0
+ 70 64
+ 4063 5141
= 5145 4065
spec 66 0 249
spec 65 8 5147
refl 5144
law 5149
subst 5146 64 59 5148 5150
+ 0 5141
= 5142 5152
spec 65 20 5147
refl 5139
law 5155
subst 5153 5138 70 5154 5156
subst 5143 5144 77 5151 5157
* 8 97
+ 5140 59
= 5159 5160
spec 74 0 249
spec 73 20 5162
spec 5161 8 5163
subst 5137 5139 77 5158 5164
* 184 0
* 0 184
= 5166 5167
spec 66 21 249
spec 5168 0 5169
subst 5134 5135 77 5165 5170
gen 5171
gen 5172
gen 5173
mp 81 5132 5174
intro 5175
* 20 4626
* 20 147
+ 69 5178
= 5177 5179
imp 72 5180
all 5181
* 8 2
* 8 1
+ 59 5184
= 5183 5185
ind 72
* 20 1099
= 5188 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5192 5193
* 20 1
= 0 5195
mul0 8
law 5197
refl 5184
law 5199
subst 5196 5184 1 5198 5200
refl 5191
law 5202
subst 5194 1 5184 5201 5203
= 0 5192
add0 59
law 5206
subst 5205 5191 59 5207 5203
subst 5190 5191 5185 5204 5208
= 5188 70
refl 5183
law 5211
subst 5210 2 0 1367 5212
subst 5189 59 5185 5209 5213
mp 5186 5187 5214
* 96 4640
= 5216 0
* 20 12
s 21
* 96 5219
= 5220 0
+ 68 20
* 96 21
+ 5223 96
= 5224 0
+ 71 20
* 96 20
+ 5227 4063
+ 5228 96
= 5229 0
+ 70 20
+ 69 5231
+ 4063 96
+ 5227 5233
+ 5227 0
= 5234 5235
* 96 9
= 0 5237
mulS 20 0
law 5239
refl 5178
law 5241
subst 5238 5178 5231 5240 5242
refl 5232
law 5244
subst 5236 5231 5178 5243 5245
+ 5228 0
+ 5227 4065
= 5247 5248
* 111 96
+ 5250 8
+ 5251 0
+ 5250 11
= 5252 5253
all 5254
spec 26 69 249
spec 5255 70 5256
spec 5249 20 5257
subst 5230 5232 5179 5246 5258
= 5224 4301
refl 5222
law 5261
subst 5260 68 71 249 5262
subst 5225 5226 5179 5259 5263
mulS 20 11
law 5265
subst 5221 5222 5179 5264 5266
* 96 0
= 5216 5268
addS 8 0
law 5270
refl 5177
law 5272
subst 5269 4626 12 5271 5273
subst 5217 5218 5179 5267 5274
intro 5275
gen 5276
mp 5182 5215 5277
gen 5278
gen 5279
mp 75 5176 5280
intro 5281
* 8 147
* 147 8
= 5283 5284
imp 65 5285
all 5286
* 0 1
= 5288 51
ind 65
= 5184 0
= 0 341
refl 51
law 5293
subst 5292 51 1 926 5294
mul0 0
law 5296
subst 5291 1 51 5295 5297
mp 5289 5290 5298
* 20 9
= 5300 0
+ 59 8
+ 69 20
= 5303 0
+ 64 8
* 9 20
= 0 5306
spec 62 0 249
spec 61 8 5308
refl 5284
law 5310
subst 5307 5284 5305 5309 5311
= 5303 45
refl 5302
law 5314
subst 5313 59 64 249 5315
subst 5304 5305 5284 5312 5316
mulS 8 0
law 5318
subst 5301 5302 5284 5317 5319
intro 5320
gen 5321
mp 5287 5299 5322
gen 5323
mp 67 5282 5324
intro 5325
* 9 147
+ 5283 147
= 5327 5328
imp 61 5329
all 5330
* 147 1
+ 5288 1
= 5332 5333
ind 61
* 9 1
= 5336 0
+ 5184 1
= 0 5338
add0 5288
law 5340
refl 5333
law 5342
subst 5339 5333 5288 5341 5343
= 0 5184
refl 5288
law 5346
subst 5345 5288 1 5297 5347
subst 1582 5288 5333 5344 5348
mul0 147
law 5350
subst 5337 1 5333 5349 5351
mp 5334 5335 5352
* 130 9
= 5354 0
+ 58 9
* 130 8
+ 5357 130
= 5358 0
+ 60 9
+ 69 8
+ 5361 130
= 5362 0
+ 60 8
s 5364
+ 5361 20
s 5366
= 5367 0
+ 5302 0
s 5369
+ 5303 8
s 5371
= 5372 0
+ 5302 147
+ 5303 9
= 5375 4628
= 0 5300
refl 5283
law 5378
subst 5377 5283 5302 5319 5379
refl 5374
law 5381
subst 5376 5302 5283 5380 5382
= 0 5375
addS 5302 0
law 5385
subst 5384 5374 5370 5386 5382
subst 5373 5374 5328 5383 5387
= 5367 147
+ 5361 0
+ 5193 8
= 5390 5391
+ 5227 8
+ 5393 0
+ 5235 8
= 5394 5395
all 5396
spec 32 59 249
spec 5397 0 5398
spec 5392 8 5399
refl 5365
law 5401
subst 5389 5364 5369 5400 5402
subst 5368 5370 5328 5388 5403
addS 60 8
law 5405
subst 5363 5365 5328 5404 5406
= 5358 4632
refl 5356
law 5409
subst 5408 58 60 249 5410
subst 5359 5360 5328 5407 5411
mulS 9 0
law 5413
subst 5355 5356 5328 5412 5414
intro 5415
gen 5416
mp 5331 5353 5417
gen 5418
mp 63 5326 5419
intro 5420
* 54 147
= 5422 147
imp 56 5423
all 5424
* 54 1
= 5426 1
ind 56
mul0 54
law 5429
mp 5427 5428 5430
* 54 9
= 5432 0
+ 327 54
= 5434 0
s 3128
+ 327 1
s 5437
= 5438 0
s 55
s 327
= 5441 147
refl 5440
law 5443
subst 5442 55 0 249 5444
= 5438 147
add0 55
law 5447
refl 5436
law 5449
subst 5446 3128 55 5448 5450
subst 5439 5440 147 5445 5451
addS 55 1
law 5453
subst 5435 5436 147 5452 5454
mulS 54 0
law 5456
subst 5433 2929 147 5455 5457
intro 5458
gen 5459
mp 5425 5431 5460
mp 57 5421 5461
intro 5462
* 1 147
= 5464 1
imp 52 5465
all 5466
* 1 1
= 5468 1
ind 52
mul0 1
law 5471
mp 5469 5470 5472
* 1 9
= 5474 0
+ 341 1
= 5476 0
add0 51
law 5478
subst 5477 51 1 249 5479
mulS 1 0
law 5481
subst 5475 812 1 5480 5482
intro 5483
gen 5484
mp 5467 5473 5485
mp 53 5463 5486
intro 5487
= 97 28
= 96 20
imp 5489 5490
= 112 11
imp 5492 855
all 5493
spec 43 20 249
spec 5494 8 5495
spec 5491 0 5496
= 119 0
= 4735 0
spec 17 8 4278
subst 5499 16 11 5500 249
subst 5498 45 11 5501 4778
mp 39 5497 5502
intro 5503
gen 5504
gen 5505
gen 5506
mp 50 5488 5507
intro 5508
+ 20 147
= 5510 4626
imp 5511 40
imp 41 5512
all 5513
= 1099 2
imp 5515 88
ind 41
subst 5118 2 0 1367 249
subst 183 1099 0 5518 4647
intro 5519
mp 5516 5517 5520
= 4730 12
inj 28 11
law 5523
+ 96 9
= 5525 0
subst 5526 4626 12 5271 249
= 0 5525
addS 20 0
law 5529
refl 5510
law 5531
subst 5528 5510 4730 5530 5532
subst 4733 5510 12 5527 5533
mp 5522 5524 5534
mp 39 249 5535
intro 5536
intro 5537
gen 5538
mp 5514 5521 5539
gen 5540
gen 5541
mp 44 5509 5542
intro 5543
+ 96 21
= 5545 0
+ 184 8
= 5547 0
+ 4295 0
+ 4296 0
+ 20 97
= 5550 5551
spec 4909 20 4910
spec 5552 0 5553
= 5547 16
spec 4746 8 4747
refl 22
law 5557
subst 5555 21 4295 5556 5558
subst 5548 5549 34 5554 5559
= 0 5547
+ 184 0
+ 96 28
= 5562 5563
= 5046 4952
all 5565
spec 26 20 249
spec 5566 8 5567
spec 5564 0 5568
subst 5561 22 23 5569 5558
subst 5546 22 34 5560 5570
gen 5571
gen 5572
gen 5573
mp 38 5544 5574
intro 5575
+ 20 16
+ 119 20
= 0 5578
spec 5566 0 5567
spec 4908 8 5580
refl 29
law 5582
subst 5579 29 5577 5581 5583
= 5545 97
refl 23
law 5586
subst 5585 11 16 4657 5587
subst 5546 5577 29 5584 5588
subst 5548 23 29 5589 5569
gen 5590
gen 5591
gen 5592
mp 33 5576 5593
intro 5594
+ 21 147
+ 20 4626
= 5596 5597
imp 24 5598
all 5599
+ 11 1
+ 8 2
= 5601 5602
ind 24
+ 21 1
= 5605 0
= 21 28
= 0 1099
refl 2
law 5609
subst 5608 2 0 1367 5610
refl 11
law 5612
subst 5607 0 2 5611 5613
add0 11
law 5615
subst 5606 11 5602 5614 5616
mp 5603 5604 5617
+ 184 9
= 5619 0
s 22
s 5547
= 5622 0
s 23
s 5545
= 5625 0
+ 20 12
+ 96 5219
= 5628 97
= 0 4640
subst 5630 4626 12 5271 4699
refl 5627
law 5632
subst 5629 12 4626 5631 5633
= 0 5628
addS 20 11
law 5636
subst 5635 5627 5624 5637 5633
subst 5626 5627 5597 5634 5638
= 5622 147
refl 5621
law 5641
subst 5640 22 23 249 5642
subst 5623 5624 5597 5639 5643
addS 21 0
law 5645
subst 5620 5621 5597 5644 5646
intro 5647
gen 5648
mp 5600 5618 5649
gen 5650
gen 5651
mp 27 5595 5652
intro 5653
+ 147 8
= 4626 5655
imp 17 5656
all 5657
= 2 5
ind 17
= 0 1093
refl 5
law 5662
subst 5661 5 0 4264 5663
subst 5116 0 5 5664 1367
mp 5659 5660 5665
= 5219 0
s 16
+ 9 20
= 0 5669
spec 14 0 249
spec 13 8 5671
refl 5655
law 5673
subst 5670 5655 5668 5672 5674
= 5219 147
refl 12
law 5677
subst 5676 11 16 249 5678
subst 5667 5668 5655 5675 5679
subst 4641 12 5655 5680 5271
intro 5681
gen 5682
mp 5658 5666 5683
gen 5684
mp 19 5654 5685
intro 5686
+ 9 147
s 4626
= 5688 5689
imp 13 5690
all 5691
+ 147 1
= 5693 4280
ind 13
+ 9 1
= 5696 0
subst 4593 0 2 5611 4615
add0 147
law 5699
subst 5697 147 4280 5698 5700
mp 5694 5695 5701
+ 130 9
= 5703 0
s 10
s 4642
= 5706 0
s 12
s 5219
= 5709 147
refl 5708
law 5711
subst 5710 12 4626 5631 5712
= 5706 147
refl 5705
law 5715
subst 5714 10 12 249 5716
subst 5707 5708 5689 5713 5717
addS 9 0
law 5719
subst 5704 5705 5689 5718 5720
intro 5721
gen 5722
mp 5692 5702 5723
gen 5724
mp 15 5687 5725
intro 5726
+ 1 147
= 5728 147
imp 6 5729
all 5730
ind 6
mp 572 5732 892
+ 1 9
= 5734 0
s 5
s 1093
= 5737 147
refl 5736
law 5739
subst 5738 5 0 249 5740
addS 1 0
law 5742
subst 5735 5736 147 5741 5743
intro 5744
gen 5745
mp 5731 5733 5746
mp 7 5727 5747
intro 5748
gen 1367
mp 4 5749 5750"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((n0 = 0) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((n3 + (Nat.succ 0)) = n1) → (n2 = n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n1))) → ((n0 = 0) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((n3 + (Nat.succ 0)) = n1) → (n2 = n3))))))))) :=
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
