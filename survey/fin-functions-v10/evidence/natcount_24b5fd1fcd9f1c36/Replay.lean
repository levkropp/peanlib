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
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
+ 83 2
* 83 14
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 0 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
= 32 86
imp 100 10
all 101
imp 102 10
+ 91 6
= 0 104
imp 105 10
all 106
imp 107 10
imp 108 10
imp 103 109
imp 110 10
= 2 82
imp 111 112
imp 99 113
all 114
all 115
all 116
= 3 40
imp 118 10
all 119
imp 120 10
v n11
* 1 122
s 123
= 25 124
imp 125 10
all 126
imp 127 10
v n12
* 2 124
+ 130 14
= 129 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 128 136
imp 137 10
v n9
* 1 139
s 140
= 32 141
imp 142 10
all 143
imp 144 10
v n10
* 2 141
+ 147 6
= 146 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 145 153
imp 154 10
+ 6 14
s 156
+ 157 2
s 1
* 159 139
s 160
= 158 161
imp 162 10
all 163
imp 164 10
* 2 161
+ 166 156
= 146 167
imp 168 10
all 169
imp 170 10
imp 171 10
imp 165 172
imp 173 10
imp 155 174
imp 138 175
imp 121 176
all 177
all 178
all 179
+ 5 2
v n5
= 181 182
imp 183 10
all 184
imp 185 10
* 5 40
s 187
= 3 188
imp 189 10
all 190
imp 191 10
* 2 188
+ 193 0
= 139 194
imp 195 10
all 196
imp 197 10
imp 198 10
imp 192 199
imp 200 10
* 5 26
s 202
= 25 203
imp 204 10
all 205
imp 206 10
* 2 203
+ 208 14
= 33 209
imp 210 10
all 211
imp 212 10
imp 213 10
imp 207 214
imp 215 10
s 5
* 217 26
s 218
= 32 219
imp 220 10
all 221
imp 222 10
* 2 219
+ 224 6
= 33 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 223 230
imp 231 10
= 2 156
imp 232 233
imp 216 234
imp 201 235
imp 186 236
imp 180 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
= 3 4
imp 248 10
all 249
imp 250 10
* 1 33
s 252
= 25 253
imp 254 10
all 255
imp 256 10
* 2 253
+ 258 14
= 40 259
imp 260 10
all 261
imp 262 10
imp 263 10
imp 257 264
imp 265 10
* 1 182
s 267
= 32 268
imp 269 10
all 270
imp 271 10
* 2 268
+ 273 6
= 26 274
imp 275 10
all 276
imp 277 10
imp 278 10
imp 272 279
imp 280 10
* 159 182
s 282
= 158 283
imp 284 10
all 285
imp 286 10
* 2 283
+ 288 156
= 26 289
imp 290 10
all 291
imp 292 10
imp 293 10
imp 287 294
imp 295 10
imp 281 296
imp 266 297
imp 251 298
all 299
all 300
all 301
= 25 0
imp 303 10
all 304
imp 305 10
* 24 26
s 307
= 32 308
imp 309 10
all 310
imp 311 10
* 2 308
+ 313 6
= 33 314
imp 315 10
all 316
imp 317 10
imp 318 10
imp 312 319
imp 320 10
+ 6 2
= 322 83
imp 323 10
all 324
imp 325 10
imp 321 326
imp 306 327
all 328
all 329
+ 14 2
= 331 0
imp 332 10
all 333
imp 334 10
* 24 4
s 336
= 32 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 6
= 182 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
= 322 14
imp 351 10
all 352
imp 353 10
imp 350 354
imp 335 355
all 356
all 357
imp 330 358
imp 99 359
imp 302 360
all 361
all 362
all 363
all 364
all 365
= 331 4
imp 367 10
all 368
imp 369 10
= 322 0
imp 371 10
all 372
imp 373 10
imp 321 374
imp 370 375
all 376
all 377
imp 350 378
imp 335 379
all 380
all 381
imp 302 382
all 383
all 384
all 385
all 386
all 387
imp 388 10
imp 366 389
imp 390 10
imp 391 10
imp 247 392
imp 393 10
imp 394 10
imp 117 395
imp 396 10
imp 397 10
imp 81 398
imp 399 10"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
= 341 6
imp 342 89
all 343
imp 344 89
all 345
= 341 17
imp 347 89
all 348
imp 349 89
= 341 5
imp 351 89
all 352
imp 353 89
= 341 69
imp 355 89
all 356
imp 357 89
imp 354 358
imp 350 359
all 360
all 361
* 112 1
= 363 17
imp 364 89
all 365
imp 366 89
= 363 69
imp 368 89
all 369
imp 370 89
imp 367 371
all 372
all 373
all 374
imp 173 108
all 376
all 377
= 25 69
imp 379 89
all 380
imp 381 89
imp 354 382
all 383
all 384
= 8 112
imp 386 89
all 387
imp 388 89
= 59 17
imp 390 89
all 391
imp 392 89
imp 389 393
imp 354 394
all 395
imp 121 89
imp 396 397
imp 398 89
imp 399 89
imp 354 400
imp 401 89
imp 402 89
all 403
imp 404 89
all 405
all 406
= 264 17
imp 408 89
all 409
imp 410 89
imp 411 89
imp 263 412
imp 413 89
imp 414 89
all 415
imp 416 89
all 417
all 418
imp 301 292
all 420
all 421
all 422
all 423
imp 292 89
all 425
imp 426 89
all 427
all 428
all 429
imp 354 197
all 431
* 5 5
* 5 433
s 434
= 58 435
imp 436 89
all 437
imp 438 89
imp 354 439
all 440
* 112 17
* 442 59
* 148 70
= 443 444
all 445
all 446
all 447
all 448
= 341 127
imp 450 89
all 451
imp 452 89
= 8 127
imp 454 89
all 455
imp 456 89
= 59 225
imp 458 89
all 459
imp 460 89
imp 457 461
imp 354 462
all 463
= 25 112
imp 465 89
all 466
imp 467 89
* 168 225
s 469
* 470 5
* 246 225
s 472
* 473 1
s 474
= 471 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 219 482
imp 468 483
imp 464 484
imp 453 485
all 486
all 487
all 488
all 489
s 70
* 5 491
+ 492 1
* 17 493
s 494
s 69
* 496 491
= 495 497
all 498
all 499
all 500
= 59 112
imp 502 89
all 503
imp 504 89
imp 204 505
imp 354 506
all 507
= 7 112
imp 509 89
all 510
imp 511 89
* 6 127
s 513
* 514 1
* 308 17
s 516
= 515 517
imp 518 89
all 519
imp 520 89
imp 512 521
all 522
imp 523 89
all 524
imp 525 89
imp 508 526
imp 350 527
all 528
all 529
s 251
+ 442 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 246
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
* 308 1
= 544 5
imp 545 89
all 546
imp 547 89
+ 225 5
= 549 314
imp 550 89
all 551
imp 552 89
imp 553 89
imp 312 554
imp 555 89
imp 548 556
imp 321 557
all 558
all 559
all 560
all 561
all 562
= 341 112
imp 564 89
all 565
imp 566 89
= 59 127
imp 568 89
all 569
imp 570 89
imp 389 571
imp 354 572
all 573
= 5 314
imp 575 89
all 576
imp 577 89
imp 578 89
imp 312 579
imp 580 89
= 169 225
imp 582 89
all 583
imp 584 89
v n6
* 168 586
s 587
= 7 588
imp 589 89
all 590
imp 591 89
v n7
* 1 588
+ 594 5
= 593 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 592 600
imp 601 89
= 112 595
imp 603 89
all 604
imp 605 89
imp 606 89
imp 592 607
imp 608 89
imp 602 609
imp 585 610
all 611
all 612
imp 613 89
imp 581 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 389 619
imp 574 620
imp 567 621
all 622
all 623
all 624
all 625
imp 292 457
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 602 650
imp 585 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 396 658
imp 354 659
all 660
all 661
all 662
all 663
+ 246 1
s 231
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 586
imp 680 89
all 681
imp 682 89
* 168 593
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 292
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 690
imp 717 89
all 718
imp 719 89
v n11
* 246 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n12
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n9
* 246 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n10
* 1 740
+ 746 5
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
+ 5 17
s 755
+ 756 1
s 246
* 758 738
s 759
= 757 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 755
= 745 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 754 773
imp 737 774
imp 720 775
all 776
all 777
all 778
= 224 225
imp 780 89
all 781
imp 782 89
* 223 690
s 784
= 665 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 738 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 223 586
s 799
= 169 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 593 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
s 223
* 814 586
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 593 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 1 755
imp 829 830
imp 813 831
imp 798 832
imp 783 833
imp 779 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 51 17
s 845
= 341 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 0
= 112 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
= 7 846
imp 860 89
all 861
imp 862 89
+ 851 5
= 112 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 863 869
imp 870 89
imp 871 191
imp 859 872
all 873
all 874
all 875
= 665 127
imp 877 89
all 878
imp 879 89
* 246 593
s 881
= 169 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 17
= 690 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
= 7 473
imp 896 89
all 897
imp 898 89
* 1 473
+ 900 5
= 586 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
* 758 225
s 909
= 757 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 755
= 586 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 908 923
imp 895 924
imp 880 925
all 926
all 927
all 928
= 169 112
imp 930 89
all 931
imp 932 89
= 8 51
imp 934 89
all 935
imp 936 89
imp 602 937
imp 933 938
all 939
all 940
= 225 643
imp 942 89
all 943
imp 944 89
imp 945 89
imp 641 946
imp 947 89
imp 948 204
imp 468 949
all 950
all 951
imp 941 952
imp 859 953
imp 929 954
all 955
all 956
all 957
all 958
all 959
= 25 127
imp 961 89
all 962
imp 963 89
imp 602 389
imp 964 965
all 966
all 967
imp 948 968
imp 468 969
all 970
all 971
imp 929 972
all 973
all 974
all 975
all 976
all 977
imp 978 89
imp 960 979
imp 980 89
imp 981 89
imp 844 982
imp 983 89
imp 984 89
imp 876 985
imp 986 89
hyp
mp 716 988 988
* 51 112
s 990
= 169 991
imp 992 89
all 993
imp 994 89
* 1 991
+ 996 17
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
= 7 991
imp 1005 89
all 1006
imp 1007 89
+ 996 5
= 127 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 1016 104
imp 1004 1017
* 51 127
s 1019
= 169 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 17
= 225 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
= 7 1020
imp 1034 89
all 1035
imp 1036 89
+ 1025 5
= 225 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1037 1043
imp 1044 89
imp 1045 104
imp 1033 1046
all 1047
= 169 473
imp 1049 89
all 1050
imp 1051 89
+ 900 17
= 586 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
imp 908 104
imp 1060 1061
all 1062
all 1063
= 593 314
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 312 1069
imp 1070 89
= 593 326
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 325 1076
imp 1077 89
imp 1078 104
imp 1071 1079
all 1080
all 1081
all 1082
spec 339 17 988
spec 1083 5 1084
spec 1064 0 1085
spec 1048 1 1086
spec 1018 0 1087
mp 871 1088 988
mp 859 1089 988
intro 1090
intro 1091
gen 1092
gen 1093
gen 1094
mp 876 988 1095
+ 17 112
s 1097
+ 1098 1
= 1099 816
imp 1100 89
all 1101
imp 1102 89
+ 821 1097
= 593 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1103 1109
imp 1110 89
s 226
* 1112 593
s 1113
= 169 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 17
= 690 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
= 7 1114
imp 1128 89
all 1129
imp 1130 89
+ 1119 5
= 690 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 1139 104
imp 1127 1140
s 586
s 1142
* 1143 690
s 1144
= 169 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 17
= 738 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
= 7 1145
imp 1159 89
all 1160
imp 1161 89
+ 1150 5
= 738 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 1170 104
imp 1158 1171
all 1172
= 169 740
imp 1174 89
all 1175
imp 1176 89
+ 746 17
= 745 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 754 104
imp 1185 1186
all 1187
all 1188
= 721 314
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 312 1194
imp 1195 89
= 721 326
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 325 1201
imp 1202 89
imp 1203 104
imp 1196 1204
all 1205
all 1206
all 1207
spec 339 586 988
spec 1208 225 1209
spec 1189 246 1210
spec 1173 1 1211
spec 1141 755 1212
mp 829 1213 988
+ 226 1
= 1215 586
imp 1216 89
all 1217
imp 1218 89
* 226 738
s 1220
= 224 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 127
= 745 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
* 226 593
s 1235
= 7 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 5
= 690 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
+ 5 127
s 1250
+ 1251 1
= 1252 1114
imp 1253 89
all 1254
imp 1255 89
+ 1119 1250
= 690 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 1249 1264
imp 1234 1265
imp 1219 1266
+ 1142 1
= 1268 593
imp 1269 89
all 1270
imp 1271 89
* 1142 745
s 1273
= 169 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 17
= 721 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
* 1142 690
s 1288
= 7 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 5
= 738 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
= 757 1145
imp 1303 89
all 1304
imp 1305 89
+ 1150 755
= 738 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1302 1314
imp 1287 1315
imp 1272 1316
all 1317
spec 778 112 988
spec 1318 17 1319
spec 1267 5 1320
mp 783 1321 988
mp 798 1322 988
mp 813 1323 988
mp 1111 1214 1324
intro 1325
intro 1326
intro 1327
intro 1328
intro 1329
gen 1330
gen 1331
gen 1332
gen 1333
gen 1334
gen 1335
gen 1336
gen 1337
gen 1338
mp 844 988 1339
s 168
* 1341 127
s 1342
= 7 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 5
= 225 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
= 8 168
imp 1357 89
all 1358
imp 1359 89
imp 1356 1360
imp 933 1361
all 1362
imp 951 1363
all 1364
= 2 17
imp 1366 89
all 1367
imp 1368 89
= 8 0
imp 1370 89
all 1371
imp 1372 89
imp 1016 1373
imp 1369 1374
all 1375
ind 951
spec 110 1 988
spec 109 0 1378
= 341 991
imp 1380 89
all 1381
imp 1382 89
+ 996 0
= 127 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
* 51 225
s 1392
= 169 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 17
= 586 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
= 7 1393
imp 1407 89
all 1408
imp 1409 89
+ 1398 5
= 586 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 104
imp 1406 1419
all 1420
* 246 586
s 1422
= 169 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 17
= 593 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
= 7 1423
imp 1437 89
all 1438
imp 1439 89
+ 1428 5
= 593 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 1448 104
imp 1436 1449
all 1450
all 1451
= 690 314
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 312 1457
imp 1458 89
= 690 326
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 325 1464
imp 1465 89
imp 1466 104
imp 1459 1467
all 1468
all 1469
all 1470
spec 339 112 988
spec 1471 17 1472
spec 1452 0 1473
spec 1421 1 1474
spec 1047 0 1475
mp 1016 1476 988
mp 1391 1477 988
mp 191 1379 1478
intro 1479
intro 1480
gen 1481
mp 1376 1377 1482
= 7 882
imp 1484 89
all 1485
imp 1486 89
+ 887 5
= 690 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 1495 89
all 1496
* 168 690
s 1498
= 7 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 5
= 738 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
= 745 285
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 283 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
all 1525
spec 429 586 988
spec 1526 225 1527
spec 1515 5 1528
= 25 246
imp 1530 89
all 1531
imp 1532 89
= 7 800
imp 1534 89
all 1535
imp 1536 89
+ 805 5
= 593 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1537 1543
imp 1544 89
imp 1545 89
all 1546
imp 699 89
all 1548
imp 1549 89
= 738 285
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 283 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
all 1560
spec 429 225 988
spec 1561 127 1562
spec 1550 17 1563
= 113 223
imp 1565 89
all 1566
imp 1567 89
= 17 13
= 8 226
imp 1570 89
all 1571
imp 1572 89
= 1 112
refl 17
law 1575
subst 1574 17 13 988 1576
+ 1097 1
= 1578 5
imp 1579 89
all 1580
imp 1581 89
+ 112 51
+ 127 51
= 1584 1
+ 51 112
= 1 223
= 223 1
+ 1 127
= 128 1589
spec 15 112 988
spec 1590 51 1591
= 1 1584
+ 112 0
s 1594
+ 127 0
s 1596
= 1597 193
add0 112
law 1599
refl 1595
law 1601
subst 1598 1594 112 1600 1602
addS 112 0
law 1604
subst 1585 1595 246 1603 1605
refl 1583
law 1607
subst 1593 1583 246 1606 1608
subst 1588 1583 1586 1592 1609
refl 246
law 1611
subst 1587 246 1586 1610 1612
subst 1585 1586 246 1613 1592
= 25 51
imp 1615 89
all 1616
imp 1617 89
= 25 225
imp 1619 89
all 1620
imp 1621 89
= 1578 549
imp 1623 89
all 1624
imp 1625 89
imp 121 1626
imp 1622 1627
= 113 586
imp 1629 89
all 1630
imp 1631 89
+ 112 17
+ 1633 1
+ 586 5
= 1634 1635
imp 1636 89
all 1637
imp 1638 89
imp 108 1639
imp 1632 1640
all 1641
spec 144 1 988
spec 143 112 1643
spec 1642 5 1644
spec 1628 51 1645
= 128 225
imp 1647 89
all 1648
imp 1649 89
+ 225 1
= 1651 586
imp 1652 89
all 1653
imp 1654 89
= 8 225
imp 1656 89
all 1657
imp 1658 89
imp 1249 1659
imp 1655 1660
spec 1661 1 988
= 128 223
imp 1663 89
all 1664
imp 1665 89
= 1651 226
imp 1667 89
all 1668
imp 1669 89
= 1215 5
imp 1671 89
all 1672
imp 1673 89
= 1651 5
imp 1675 89
all 1676
imp 1677 89
imp 1674 1678
imp 1670 1679
+ 586 1
= 1681 17
imp 1682 89
all 1683
imp 1684 89
= 1681 5
imp 1686 89
all 1687
imp 1688 89
imp 108 1689
imp 1685 1690
all 1691
spec 125 112 988
spec 1692 246 1693
spec 1680 127 1694
spec 102 112 988
mp 1666 1695 1696
mp 783 1697 988
mp 1650 1662 1698
mp 1545 1699 988
mp 457 1646 1700
= 169 785
imp 1702 89
all 1703
imp 1704 89
+ 790 17
= 738 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
= 7 1221
imp 1714 89
all 1715
imp 1716 89
+ 1226 5
= 745 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 937
imp 1219 1726
= 169 593
imp 1728 89
all 1729
imp 1730 89
* 168 745
s 1732
= 7 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 5
= 721 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 937
imp 1731 1747
all 1748
spec 1749 112 988
spec 1727 5 1750
mp 783 1751 988
mp 1713 1752 988
mp 1618 1701 1753
subst 1582 1583 246 1614 1754
subst 1573 13 17 1577 1755
intro 1756
= 665 816
imp 1758 89
all 1759
imp 1760 89
+ 821 112
= 593 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1761 1767
imp 1768 89
= 665 738
imp 1770 89
all 1771
imp 1772 89
* 246 728
s 1774
= 169 1775
imp 1776 89
all 1777
imp 1778 89
v n13
* 1 1775
+ 1781 17
= 1780 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1779 1787
imp 1788 89
* 246 745
s 1790
= 7 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 5
= 721 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
* 758 745
s 1805
= 757 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 755
= 721 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
imp 1804 1819
imp 1789 1820
imp 1773 1821
all 1822
all 1823
all 1824
= 665 1221
imp 1826 89
all 1827
imp 1828 89
+ 1226 112
= 745 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
= 169 1236
imp 1838 89
all 1839
imp 1840 89
+ 1241 17
= 690 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1139 830
imp 1849 1850
imp 1837 1851
imp 1219 1852
imp 1825 1853
= 665 745
imp 1855 89
all 1856
imp 1857 89
* 246 1780
s 1859
= 169 1860
imp 1861 89
all 1862
imp 1863 89
v n14
* 1 1860
+ 1866 17
= 1865 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1864 1872
imp 1873 89
= 7 723
imp 1875 89
all 1876
imp 1877 89
+ 729 5
= 728 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
* 758 721
s 1887
= 757 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 755
= 728 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1886 1901
imp 1874 1902
imp 1858 1903
all 1904
all 1905
all 1906
= 224 1274
imp 1908 89
all 1909
imp 1910 89
+ 1279 127
= 721 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
= 169 1289
imp 1920 89
all 1921
imp 1922 89
+ 1294 17
= 738 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
+ 5 112
= 1 1932
imp 1170 1933
imp 1931 1934
imp 1919 1935
imp 1272 1936
imp 1907 1937
all 1938
= 665 721
imp 1940 89
all 1941
imp 1942 89
* 246 1865
s 1944
= 169 1945
imp 1946 89
all 1947
imp 1948 89
v n15
* 1 1945
+ 1951 17
= 1950 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1949 1957
imp 1958 89
= 7 1775
imp 1960 89
all 1961
imp 1962 89
+ 1781 5
= 1780 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
* 758 728
s 1972
= 757 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 755
= 1780 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
imp 1971 1986
imp 1959 1987
imp 1943 1988
all 1989
all 1990
all 1991
s 593
+ 1993 1
= 1994 690
imp 1995 89
all 1996
imp 1997 89
* 1993 721
s 1999
= 665 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 112
= 728 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
* 1993 738
s 2014
= 169 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 17
= 745 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
s 1993
* 2029 738
s 2030
= 7 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 5
= 745 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
imp 2044 830
imp 2028 2045
imp 2013 2046
imp 1998 2047
imp 1992 2048
all 2049
all 2050
= 665 728
imp 2052 89
all 2053
imp 2054 89
* 246 1950
s 2056
= 169 2057
imp 2058 89
all 2059
imp 2060 89
v n16
* 1 2057
+ 2063 17
= 2062 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2061 2069
imp 2070 89
= 7 1860
imp 2072 89
all 2073
imp 2074 89
+ 1866 5
= 1865 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
* 758 1780
s 2084
= 757 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 755
= 1865 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
imp 2083 2098
imp 2071 2099
imp 2055 2100
all 2101
all 2102
all 2103
= 224 738
imp 2105 89
all 2106
imp 2107 89
* 223 728
s 2109
= 665 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 112
= 1780 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
* 223 745
s 2124
= 169 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 17
= 721 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
* 814 745
s 2139
= 7 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 5
= 721 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 830
imp 2138 2154
imp 2123 2155
imp 2108 2156
imp 2104 2157
all 2158
all 2159
all 2160
* 246 2062
s 2162
= 169 2163
imp 2164 89
all 2165
imp 2166 89
v n17
* 1 2163
+ 2169 17
= 2168 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2167 2175
imp 2176 89
= 7 1945
imp 2178 89
all 2179
imp 2180 89
+ 1951 5
= 1950 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
* 758 1865
s 2190
= 757 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 755
= 1950 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2189 2204
imp 2177 2205
imp 720 2206
all 2207
all 2208
all 2209
* 223 1780
s 2211
= 665 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 112
= 1865 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
* 223 721
s 2226
= 169 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 17
= 728 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
* 814 721
s 2241
= 7 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 5
= 728 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 830
imp 2240 2256
imp 2225 2257
imp 783 2258
imp 2210 2259
all 2260
all 2261
all 2262
all 2263
* 246 2168
s 2265
= 169 2266
imp 2267 89
all 2268
imp 2269 89
v n18
* 1 2266
+ 2272 17
= 2271 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2270 2278
imp 2279 89
= 2062 747
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 744 2285
imp 2286 89
= 2062 766
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 764 2292
imp 2293 89
imp 2287 2294
imp 2280 2295
imp 720 2296
all 2297
all 2298
all 2299
* 223 1865
s 2301
= 665 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 112
= 1950 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
= 1780 806
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 804 2320
imp 2321 89
= 1780 822
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 820 2327
imp 2328 89
imp 2329 830
imp 2322 2330
imp 2315 2331
imp 783 2332
imp 2300 2333
all 2334
all 2335
all 2336
all 2337
all 2338
* 246 2271
s 2340
= 169 2341
imp 2342 89
all 2343
imp 2344 89
v n19
* 1 2341
+ 2347 17
= 2346 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2345 2353
imp 2354 89
imp 2355 774
imp 720 2356
all 2357
all 2358
all 2359
* 223 1950
s 2361
= 665 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 112
= 2062 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
imp 2375 832
imp 783 2376
imp 2360 2377
all 2378
all 2379
all 2380
all 2381
all 2382
all 2383
v n20
= 2385 730
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 727 2390
imp 2391 89
imp 2392 774
imp 720 2393
all 2394
all 2395
all 2396
= 2168 791
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 789 2402
imp 2403 89
imp 2404 832
imp 783 2405
imp 2397 2406
all 2407
all 2408
all 2409
all 2410
all 2411
all 2412
all 2413
spec 843 690 988
spec 2414 593 2415
spec 2384 586 2416
spec 2339 225 2417
spec 2264 127 2418
spec 2161 112 2419
spec 2051 5 2420
spec 1939 1 2421
spec 1854 17 2422
mp 779 2423 988
mp 783 2424 988
mp 1713 2425 988
mp 1545 2426 988
mp 1769 2427 988
mp 1569 1757 2428
mp 1568 988 2429
intro 2430
gen 2431
mp 1547 1564 2432
intro 2433
dne 2434
mp 1533 988 2435
intro 2436
gen 2437
mp 1497 1529 2438
intro 2439
dne 2440
intro 2441
intro 2442
gen 2443
intro 2444
gen 2445
mp 1365 1483 2446
intro 2447
intro 2448
intro 2449
gen 2450
gen 2451
gen 2452
gen 2453
gen 2454
mp 960 988 2455
= 25 223
imp 2457 89
all 2458
imp 2459 89
imp 2460 965
all 2461
all 2462
imp 1356 2463
imp 933 2464
all 2465
imp 971 2466
all 2467
= 25 0
imp 2469 89
all 2470
imp 2471 89
= 7 470
imp 2473 89
all 2474
imp 2475 89
* 1 470
+ 2477 5
= 586 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 389
imp 2472 2486
all 2487
all 2488
imp 1016 2489
imp 1369 2490
all 2491
ind 971
= 5 0
= 1 17
spec 109 17 1378
= 665 1393
imp 2497 89
all 2498
imp 2499 89
+ 1398 112
= 586 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
* 51 586
s 2509
= 169 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 17
= 593 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
= 7 2510
imp 2524 89
all 2525
imp 2526 89
+ 2515 5
= 593 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 104
imp 2523 2536
* 51 593
s 2538
= 169 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 17
= 690 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
= 7 2539
imp 2553 89
all 2554
imp 2555 89
+ 2544 5
= 690 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2556 2562
imp 2563 89
imp 2564 104
imp 2552 2565
all 2566
* 246 690
s 2568
= 169 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 17
= 738 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
= 7 2569
imp 2583 89
all 2584
imp 2585 89
+ 2574 5
= 738 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 2594 104
imp 2582 2595
all 2596
all 2597
= 745 314
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 312 2603
imp 2604 89
= 745 326
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 325 2610
imp 2611 89
imp 2612 104
imp 2605 2613
all 2614
all 2615
all 2616
spec 339 225 988
spec 2617 127 2618
spec 2598 0 2619
spec 2567 1 2620
spec 2537 17 2621
* 6 586
s 2623
= 169 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 17
= 593 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
subst 2637 5 0 988 988
mp 1418 2622 2638
mp 2508 2639 988
mp 2495 2496 2640
intro 2641
= 17 1
imp 389 2643
imp 121 2644
spec 214 5 988
spec 2645 0 2646
mp 2472 2647 988
spec 97 5 988
mp 1369 2648 2649
mp 2494 2642 2650
intro 2651
intro 2652
gen 2653
gen 2654
intro 2655
intro 2656
gen 2657
mp 2492 2493 2658
imp 908 89
all 2660
imp 602 89
all 2662
imp 2663 89
= 690 285
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 283 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
all 2674
spec 429 127 988
spec 2675 112 2676
spec 2664 5 2677
= 25 226
imp 2679 89
all 2680
imp 2681 89
imp 699 457
imp 2682 2683
all 2684
all 2685
= 7 785
imp 2687 89
all 2688
imp 2689 89
+ 790 5
= 738 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2690 2696
imp 2697 89
imp 2698 89
all 2699
* 168 738
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 5
= 745 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 721 285
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 283 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
all 2728
spec 429 593 988
spec 2729 586 2730
spec 2718 17 2731
= 25 1142
imp 2733 89
all 2734
imp 2735 89
imp 1512 1659
imp 2736 2737
all 2738
all 2739
= 17 8
= 5 226
imp 2742 89
imp 1678 108
imp 1622 2744
spec 125 1 988
spec 124 112 2746
spec 2745 127 2747
= 25 586
imp 2749 89
all 2750
imp 2751 89
= 113 593
imp 2753 89
all 2754
imp 2755 89
imp 754 1659
imp 2756 2757
= 25 690
imp 2759 89
all 2760
imp 2761 89
= 8 586
imp 2763 89
all 2764
imp 2765 89
imp 1746 2766
imp 2762 2767
all 2768
= 224 1289
imp 2770 89
all 2771
imp 2772 89
+ 1294 127
= 738 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
= 1681 593
imp 2782 89
all 2783
imp 2784 89
+ 593 1
= 2786 690
imp 2787 89
all 2788
imp 2789 89
= 7 2015
imp 2791 89
all 2792
imp 2793 89
+ 2020 5
= 745 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
= 25 738
imp 2803 89
all 2804
imp 2805 89
* 168 721
s 2807
= 7 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 5
= 728 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 389
imp 2806 2822
all 2823
all 2824
imp 2802 2825
imp 2790 2826
spec 2827 112 988
= 1681 1142
imp 2829 89
all 2830
imp 2831 89
= 2786 1993
imp 2833 89
all 2834
imp 2835 89
= 1994 5
imp 2837 89
all 2838
imp 2839 89
= 2786 5
imp 2841 89
all 2842
imp 2843 89
imp 2840 2844
imp 2836 2845
+ 690 1
= 2847 17
imp 2848 89
all 2849
imp 2850 89
= 2847 5
imp 2852 89
all 2853
imp 2854 89
imp 108 2855
imp 2851 2856
all 2857
spec 125 225 988
spec 2858 226 2859
spec 2846 586 2860
spec 102 225 988
mp 2832 2861 2862
mp 1272 2863 988
mp 2785 2828 2864
mp 2781 2865 988
spec 2769 5 2866
spec 2758 1 2867
= 169 1142
imp 2869 89
all 2870
imp 2871 89
= 665 6
imp 2873 89
all 2874
imp 2875 89
imp 2876 121
spec 377 5 988
spec 2877 225 2878
imp 2643 89
= 665 5
imp 2881 89
all 2882
imp 2883 89
imp 2880 2884
imp 121 2885
spec 210 5 988
spec 2886 226 2887
mp 2736 2888 988
mp 2743 2889 988
mp 2872 2879 2890
mp 2752 2868 2891
mp 1512 2892 988
mp 457 2748 2893
= 1 225
refl 127
law 2896
subst 2895 127 1633 988 2897
+ 225 127
= 8 2899
imp 2900 89
all 2901
imp 2902 89
= 2 112
imp 2904 89
all 2905
imp 2906 89
= 128 127
imp 2908 89
all 2909
imp 2910 89
= 1651 225
imp 2912 89
all 2913
imp 2914 89
+ 225 0
+ 2916 1
= 2917 549
imp 2918 89
all 2919
imp 2920 89
imp 97 2921
imp 2915 2922
= 1681 586
imp 2924 89
all 2925
imp 2926 89
+ 586 17
+ 2928 1
= 2929 1635
imp 2930 89
all 2931
imp 2932 89
imp 108 2933
imp 2927 2934
all 2935
= 2786 112
imp 2937 89
all 2938
imp 2939 89
+ 593 17
+ 2941 1
= 2942 135
imp 2943 89
all 2944
imp 2945 89
imp 108 2946
imp 2940 2947
all 2948
all 2949
spec 144 112 988
spec 2950 112 2951
spec 2936 0 2952
spec 2923 17 2953
spec 92 112 988
mp 2911 2954 2955
spec 97 17 988
mp 2907 2956 2957
subst 2903 1594 112 1600 2958
subst 1678 1633 127 2898 2959
mp 1650 2894 2960
mp 1659 988 2961
intro 2962
= 1 127
spec 109 127 1378
= 1215 1145
imp 2966 89
all 2967
imp 2968 89
+ 1150 225
= 738 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
= 169 2031
imp 2978 89
all 2979
imp 2980 89
+ 2036 17
= 745 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2981 2987
imp 2988 89
imp 2044 104
imp 2989 2990
s 690
s 2992
* 2993 745
s 2994
= 169 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 17
= 721 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
= 7 2995
imp 3009 89
all 3010
imp 3011 89
+ 3000 5
= 721 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 104
imp 3008 3021
all 3022
imp 1886 104
imp 737 3024
all 3025
all 3026
= 1780 314
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 312 3032
imp 3033 89
= 1780 326
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 325 3039
imp 3040 89
imp 3041 104
imp 3034 3042
all 3043
all 3044
all 3045
spec 339 690 988
spec 3046 593 3047
spec 3027 226 3048
spec 3023 1 3049
spec 2991 127 3050
* 6 738
s 3052
= 169 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 17
= 745 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
subst 3066 5 226 988 988
mp 1170 3051 3067
mp 2977 3068 988
mp 2964 2965 3069
mp 1659 988 3070
intro 3071
mp 2743 2963 3072
intro 3073
dne 3074
intro 3075
intro 3076
gen 3077
gen 3078
intro 3079
= 169 1221
imp 3081 89
all 3082
imp 3083 89
+ 1226 17
= 745 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
= 665 1236
imp 3093 89
all 3094
imp 3095 89
+ 1241 112
= 690 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
= 1 18
imp 1139 3105
imp 3104 3106
imp 3092 3107
imp 1219 3108
imp 1825 3109
= 665 1274
imp 3111 89
all 3112
imp 3113 89
+ 1279 112
= 721 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 1170 830
imp 1931 3123
imp 3122 3124
imp 1272 3125
imp 1907 3126
all 3127
spec 2051 1 2420
spec 3128 5 3129
spec 3110 17 3130
mp 779 3131 988
mp 783 3132 988
mp 2698 3133 988
mp 813 3134 988
mp 1769 3135 988
mp 2741 3080 3136
mp 2740 988 3137
intro 3138
gen 3139
mp 2700 2732 3140
intro 3141
dne 3142
mp 2686 988 3143
intro 3144
gen 3145
mp 2661 2678 3146
intro 3147
dne 3148
intro 3149
intro 3150
gen 3151
intro 3152
gen 3153
mp 2468 2659 3154
intro 3155
gen 3156
gen 3157
gen 3158
gen 3159
gen 3160
mp 978 2456 3161
intro 3162
mp 981 1340 3163
intro 3164
mp 984 1096 3165
intro 3166
mp 987 989 3167
intro 3168
intro 3169
mp 844 3170 1339
intro 3171
imp 457 393
imp 354 3173
all 3174
+ 225 17
+ 3176 1
= 3177 5
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 354 3185
imp 3186 89
imp 3187 89
all 3188
+ 586 112
+ 3190 1
= 3191 5
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 396 3196
imp 3197 89
imp 3198 89
imp 354 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
spec 406 113 988
spec 3204 5 3205
* 226 5
s 3207
= 224 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 127
= 17 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
imp 1512 292
imp 1731 3222
all 3223
all 3224
imp 3225 89
imp 3221 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 699 650
imp 683 3235
all 3236
all 3237
imp 3238 89
all 3239
imp 1659 393
imp 354 3241
all 3242
imp 1512 650
imp 1731 3244
all 3245
all 3246
imp 3247 89
all 3248
imp 3249 89
imp 1689 3250
imp 3243 3251
imp 354 3252
imp 2715 650
imp 585 3254
all 3255
all 3256
imp 3257 89
all 3258
imp 3259 89
imp 2844 3260
imp 396 3261
imp 354 3262
all 3263
= 721 595
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 592 3269
imp 3270 89
imp 3271 650
imp 585 3272
all 3273
all 3274
imp 3275 89
all 3276
imp 3277 89
imp 2855 3278
imp 396 3279
imp 354 3280
all 3281
all 3282
spec 663 127 988
spec 3283 112 3284
spec 3264 17 3285
spec 3253 1 3286
mp 354 3287 988
mp 3175 3288 988
= 1651 3176
imp 3290 89
all 3291
imp 3292 89
= 1681 3190
imp 3294 89
all 3295
imp 3296 89
imp 3195 1689
imp 3297 3298
= 2786 17
imp 3300 89
all 3301
imp 3302 89
imp 108 2844
imp 3303 3304
all 3305
+ 127 5
spec 125 127 988
spec 3306 3307 3308
spec 3299 1 3309
= 3307 3307
spec 3291 5 988
refl 3307
law 3313
mp 3311 3312 3314
intro 3315
mp 3293 3310 3316
mp 3181 3317 988
mp 1678 3289 3318
* 1142 5
s 3320
= 1215 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 225
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
= 169 690
imp 3335 89
all 3336
imp 3337 89
imp 2715 292
imp 3338 3339
all 3340
all 3341
imp 3342 89
imp 3334 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
* 226 112
s 3352
= 224 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 127
= 5 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
= 127 2478
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 2476 3371
imp 3372 89
= 112 2478
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 2476 3378
imp 3379 89
imp 3373 3380
imp 1731 3381
all 3382
all 3383
imp 3384 89
imp 3366 3385
imp 3386 89
imp 3387 89
all 3388
imp 1659 505
imp 354 3390
all 3391
imp 2766 571
imp 354 3393
all 3394
* 1142 127
s 3396
= 169 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 17
= 5 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
= 225 595
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 592 3415
imp 3416 89
imp 3417 609
imp 3338 3418
all 3419
all 3420
imp 3421 89
imp 3410 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 389 3427
imp 3395 3428
imp 567 3429
imp 389 461
imp 354 3431
all 3432
= 5 1053
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 1052 3438
imp 3439 89
= 586 692
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 689 3445
imp 3446 89
= 112 692
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 689 3452
imp 3453 89
imp 3447 3454
imp 585 3455
all 3456
all 3457
imp 3458 89
imp 3440 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 457 3464
imp 3433 3465
imp 453 3466
all 3467
spec 625 1 988
spec 624 5 3469
spec 3468 112 3470
spec 3430 17 3471
mp 350 3472 988
mp 3392 3473 988
= 3191 17
imp 3475 89
all 3476
imp 3477 89
= 113 3190
imp 3479 89
all 3480
imp 3481 89
+ 593 127
= 128 3483
imp 3484 89
all 3485
imp 3486 89
+ 3483 1
= 3488 5
imp 3489 89
all 3490
imp 3491 89
imp 3492 635
imp 3487 3493
= 1651 17
imp 3495 89
all 3496
imp 3497 89
imp 108 1678
imp 3498 3499
all 3500
spec 125 17 988
spec 3501 3176 3502
spec 3494 5 3503
+ 17 225
= 3505 3176
spec 3480 225 988
+ 1 112
= 113 3508
spec 15 17 988
spec 3509 225 3510
mp 3506 3507 3511
intro 3512
mp 3482 3504 3513
mp 3478 3514 988
mp 117 3474 3515
* 1993 5
s 3517
= 1268 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 586
= 17 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
= 169 738
imp 3532 89
all 3533
imp 3534 89
imp 1746 292
imp 3535 3536
all 3537
all 3538
imp 3539 89
imp 3531 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
spec 3546 1 988
imp 1512 3380
imp 1731 3550
all 3551
all 3552
imp 3553 89
imp 3366 3554
imp 3555 89
spec 3346 17 988
mp 3366 988 988
= 225 1441
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 1440 3563
imp 3564 89
= 127 1441
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 1440 3570
imp 3571 89
imp 3565 3572
imp 720 3573
= 225 692
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 689 3579
imp 3580 89
imp 3447 3581
imp 3535 3582
all 3583
spec 3584 5 988
spec 3574 1 3585
mp 1731 3586 988
imp 754 3565
imp 720 3588
imp 1746 3447
imp 3535 3590
all 3591
spec 3592 5 988
spec 3589 1 3593
mp 1731 3594 988
mp 1512 3595 988
mp 3373 3587 3596
intro 3597
intro 3598
gen 3599
gen 3600
mp 3553 3558 3601
intro 3602
mp 3556 3557 3603
intro 3604
mp 3348 3549 3605
intro 3606
intro 3607
mp 3384 988 988
intro 3609
intro 3610
mp 3386 988 3611
intro 3612
dne 3613
mp 3384 3608 3614
intro 3615
intro 3558
intro 3617
mp 3386 988 3618
intro 3619
dne 3620
mp 3366 3616 3621
intro 3622
mp 3387 3623 988
mp 3548 988 3624
intro 3625
gen 3626
mp 3389 3516 3627
intro 3628
dne 3629
mp 3351 988 3630
intro 3631
gen 3632
mp 3240 3319 3633
intro 3634
dne 3635
intro 3636
mp 3181 988 988
intro 3638
intro 3639
mp 3183 988 3640
intro 3641
dne 3642
mp 3181 3637 3643
intro 3644
mp 3175 988 988
intro 3646
intro 3647
mp 3183 988 3648
intro 3649
dne 3650
mp 3175 3645 3651
intro 3652
mp 3184 988 988
intro 3654
intro 3655
mp 3186 988 3656
intro 3657
dne 3658
mp 3184 3653 3659
intro 3660
mp 354 988 988
intro 3662
intro 3663
mp 3186 988 3664
intro 3665
dne 3666
mp 354 3661 3667
intro 3668
mp 3187 3669 988
mp 3234 988 3670
intro 3671
gen 3672
mp 3189 3206 3673
intro 3674
dne 3675
gen 3676
gen 3677
gen 3678
gen 3679
mp 716 3172 3680
intro 3681
= 169 127
imp 3683 89
all 3684
imp 3685 89
imp 699 3380
imp 3686 3687
all 3688
all 3689
imp 3690 89
all 3691
imp 3692 89
imp 389 3693
all 3694
= 25 17
imp 3696 89
all 3697
imp 3698 89
spec 3694 5 988
spec 92 5 988
mp 3699 3700 3701
intro 3702
= 169 223
imp 3704 89
all 3705
imp 3706 89
imp 3707 3687
all 3708
all 3709
imp 3710 89
all 3711
imp 3712 89
imp 512 3713
imp 3694 3714
all 3715
= 169 0
imp 3717 89
all 3718
imp 3719 89
imp 3720 651
all 3721
all 3722
imp 3723 89
all 3724
imp 3725 89
imp 1369 3726
ind 3694
= 0 285
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 283 3733
imp 3734 89
imp 2485 3735
imp 3720 3736
all 3737
all 3738
spec 3724 0 988
= 169 17
imp 3741 89
all 3742
imp 3743 89
spec 181 5 988
= 665 0
imp 3746 89
all 3747
imp 3748 89
imp 97 2884
imp 3749 3750
= 224 17
imp 3752 89
all 3753
imp 3754 89
= 224 5
imp 3756 89
all 3757
imp 3758 89
imp 108 3759
imp 3755 3760
all 3761
spec 125 6 988
spec 3762 0 3763
spec 3751 5 3764
mp 3720 3765 988
mp 1369 3766 2649
mp 3744 3745 3767
intro 3768
dne 3769
intro 3770
intro 3771
gen 3772
gen 3773
mp 3739 3740 3774
intro 3775
intro 3776
mp 3727 3728 3777
mp 389 988 988
= 169 226
imp 3780 89
all 3781
imp 3782 89
imp 1512 609
imp 3783 3784
all 3785
all 3786
imp 3787 89
all 3788
imp 3789 89
imp 1448 89
all 3791
spec 1550 5 1563
imp 2715 3454
imp 2872 3794
all 3795
all 3796
imp 3797 89
all 3798
imp 3799 89
* 223 225
s 3801
= 169 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 17
= 5 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3581 3454
imp 683 3816
all 3817
all 3818
imp 3819 89
imp 3815 3820
imp 3821 89
imp 3822 89
all 3823
= 341 225
imp 3825 89
all 3826
imp 3827 89
= 59 586
imp 3829 89
all 3830
imp 3831 89
imp 1659 3832
imp 354 3833
all 3834
* 226 586
s 3836
= 169 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 17
= 5 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
= 586 1505
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 1503 3855
imp 3856 89
= 112 1505
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 1503 3862
imp 3863 89
imp 3857 3864
imp 1731 3865
all 3866
all 3867
imp 3868 89
imp 3850 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 1659 3874
imp 3835 3875
imp 3828 3876
= 341 586
imp 3878 89
all 3879
imp 3880 89
= 59 593
imp 3882 89
all 3883
imp 3884 89
imp 389 3885
imp 354 3886
all 3887
= 5 888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 886 3893
imp 3894 89
= 593 2708
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 2706 3900
imp 3901 89
= 112 2708
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 2706 3907
imp 3908 89
imp 3902 3909
imp 585 3910
all 3911
all 3912
imp 3913 89
imp 3895 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 2766 3919
imp 3888 3920
imp 3881 3921
all 3922
= 690 595
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 592 3928
imp 3929 89
imp 3930 609
imp 585 3931
all 3932
all 3933
imp 3934 89
imp 581 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 389 3940
imp 574 3941
imp 567 3942
all 3943
all 3944
spec 625 5 988
spec 3945 112 3946
spec 3923 17 3947
spec 3877 1 3948
mp 453 3949 988
= 8 593
imp 3951 89
all 3952
imp 3953 89
imp 3954 3832
imp 354 3955
spec 3956 1 988
mp 354 3957 988
= 128 586
imp 3959 89
all 3960
imp 3961 89
spec 2745 225 2747
mp 457 3963 988
mp 3962 3964 988
mp 2766 3958 3965
intro 3966
intro 3967
gen 3968
mp 464 3950 3969
= 2786 127
imp 3971 89
all 3972
imp 3973 89
imp 2855 108
imp 2762 3975
spec 124 586 2746
spec 3976 112 3977
* 223 593
s 3979
= 7 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 5
= 690 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
= 8 690
imp 3994 89
all 3995
imp 3996 89
imp 3993 3997
= 8 738
imp 3999 89
all 4000
imp 4001 89
imp 1512 4002
all 4003
= 8 745
imp 4005 89
all 4006
imp 4007 89
imp 1522 4008
all 4009
all 4010
spec 630 586 988
spec 4011 225 4012
spec 4004 17 4013
spec 3998 1 4014
mp 1448 4015 988
mp 3954 3978 4016
mp 3974 4017 988
mp 457 3970 4018
= 169 1993
imp 4020 89
all 4021
imp 4022 89
imp 1746 3864
imp 4023 4024
all 4025
all 4026
imp 4027 89
all 4028
imp 4029 89
spec 4028 1 988
= 5 225
imp 4032 89
= 665 593
imp 4034 89
all 4035
imp 4036 89
= 586 2587
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 2586 4042
imp 4043 89
= 127 2587
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 2586 4049
imp 4050 89
imp 4044 4051
imp 4037 4052
= 225 2708
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 2706 4058
imp 4059 89
imp 3902 4060
imp 3338 4061
all 4062
spec 4063 5 988
spec 4053 1 4064
mp 683 4065 988
imp 1804 4044
imp 4037 4067
imp 2821 3902
imp 3338 4069
all 4070
spec 4071 5 988
spec 4068 1 4072
mp 683 4073 988
mp 2715 4074 988
mp 3581 4066 4075
intro 4076
spec 2886 225 2887
mp 2872 2879 988
mp 2752 4078 4079
mp 4033 4080 988
mp 683 4077 4081
mp 3454 988 4082
intro 4083
* 6 690
s 4085
= 169 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 17
= 127 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
refl 5
law 4100
subst 2495 5 225 988 4101
* 1142 738
s 4103
= 7 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 5
= 745 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
* 1993 690
s 4118
= 7 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 5
= 127 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
= 224 4104
imp 4133 89
all 4134
imp 4135 89
+ 4109 127
= 745 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4136 4142
imp 4143 89
* 1993 745
s 4145
= 1215 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 225
= 721 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
= 7 4146
imp 4160 89
all 4161
imp 4162 89
+ 4151 5
= 721 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
= 127 1
imp 4171 4172
imp 4159 4173
* 2992 721
s 4175
= 169 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 17
= 728 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
= 7 4176
imp 4190 89
all 4191
imp 4192 89
+ 4181 5
= 728 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 104
imp 4189 4202
all 4203
imp 1971 104
imp 1789 4205
all 4206
all 4207
= 1865 314
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 312 4213
imp 4214 89
= 1865 326
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 325 4220
imp 4221 89
imp 4222 104
imp 4215 4223
all 4224
all 4225
all 4226
spec 339 738 988
spec 4227 690 4228
spec 4208 225 4229
spec 4204 112 4230
spec 4174 1 4231
mp 4144 4232 988
mp 4117 4233 988
subst 4132 112 1 4234 988
intro 4235
* 6 745
s 4237
= 169 4238
imp 4239 89
all 4240
imp 4241 89
* 1 4238
+ 4243 17
= 721 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4242 4249
imp 4250 89
= 1 586
refl 225
law 4253
subst 4252 225 5 4102 4254
subst 4251 5 225 4255 988
mp 4117 4236 4256
subst 4099 225 5 4102 4257
mp 3454 988 4258
intro 4259
mp 4033 4084 4260
intro 4261
dne 4262
intro 4263
intro 4264
gen 4265
gen 4266
mp 3797 4031 4267
intro 4268
intro 4269
mp 3819 988 988
intro 4271
intro 4272
mp 3821 988 4273
intro 4274
dne 4275
mp 3819 4270 4276
intro 4277
mp 3815 988 988
intro 4279
intro 4280
mp 3821 988 4281
intro 4282
dne 4283
mp 3815 4278 4284
intro 4285
mp 3822 4286 988
mp 4030 988 4287
intro 4288
gen 4289
mp 3824 4019 4290
intro 4291
dne 4292
mp 3800 988 4293
intro 4294
gen 4295
mp 3792 3793 4296
intro 4297
dne 4298
mp 3790 988 4299
intro 4300
gen 4301
mp 3692 3779 4302
intro 4303
dne 4304
intro 4305
= 25 168
imp 4307 89
all 4308
imp 4309 89
imp 186 108
imp 4310 4311
spec 124 193 2746
spec 4312 17 4313
spec 102 1 988
mp 102 4314 4315
mp 512 4316 988
mp 389 4306 4317
intro 4318
intro 4319
gen 4320
mp 3716 3778 4321
mp 3695 3703 4322
intro 4323
intro 4324
intro 4325
gen 4326
gen 4327
gen 4328
gen 4329
mp 664 3682 4330
intro 4331
mp 289 988 988
intro 4333
intro 4334
mp 291 988 4335
intro 4336
dne 4337
+ 5 284
= 4339 127
spec 1620 284 988
* 5 308
+ 17 4342
= 4343 1
subst 2895 127 285 988 2897
= 25 42
spec 15 5 988
spec 4346 284 4347
subst 4344 285 127 4345 4348
mp 4340 4341 4349
intro 4350
mp 1622 988 4351
intro 4352
gen 4353
mp 288 4338 4354
intro 4355
dne 4356
intro 4357
gen 4358
gen 4359
gen 4360
gen 4361
mp 631 4332 4362
intro 4363
= 7 127
imp 4365 89
all 4366
imp 4367 89
* 6 225
s 4369
* 4370 1
* 3802 17
s 4372
= 4371 4373
imp 4374 89
all 4375
imp 4376 89
imp 4368 4377
all 4378
imp 4379 89
all 4380
imp 204 461
imp 354 4382
all 4383
* 2624 1
* 1423 17
s 4386
= 4385 4387
imp 4388 89
all 4389
imp 4390 89
imp 512 4391
all 4392
imp 4393 89
all 4394
imp 4395 89
imp 4384 4396
imp 453 4397
spec 529 17 988
spec 4398 5 4399
mp 567 4400 988
mp 574 4401 988
= 665 3802
imp 4403 89
all 4404
imp 4405 89
+ 3807 112
= 5 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 699 3454
imp 683 4415
all 4416
all 4417
imp 4418 89
imp 4414 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
* 308 5
s 4425
* 307 225
+ 4427 17
* 4426 4428
+ 225 4429
= 4430 314
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 312 4435
imp 4436 89
* 3837 112
s 4438
* 3836 593
+ 4440 127
* 4439 4441
+ 593 4442
= 4443 595
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 592 4448
imp 4449 89
imp 602 4450
imp 585 4451
all 4452
all 4453
imp 4454 89
imp 4437 4455
imp 4456 89
s 293
* 278 127
+ 4459 5
* 4458 4460
+ 127 4461
spec 4422 4462 988
= 25 307
imp 4464 89
all 4465
imp 4466 89
imp 121 2876
spec 175 5 988
spec 4468 278 4469
= 128 307
imp 4471 89
all 4472
imp 4473 89
= 113 225
imp 4475 89
all 4476
imp 4477 89
imp 1678 121
imp 4478 4479
= 128 17
imp 4481 89
all 4482
imp 4483 89
imp 108 635
imp 4484 4485
all 4486
spec 125 5 988
spec 4487 112 4488
spec 4480 278 4489
mp 964 4490 988
+ 1019 1
= 4492 307
imp 4493 89
all 4494
imp 4495 89
= 128 1019
imp 4497 89
all 4498
imp 4499 89
= 1651 1392
imp 4501 89
all 4502
imp 4503 89
+ 1392 1
= 4505 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 1678
imp 4504 4510
spec 1692 990 1693
spec 4511 278 4512
= 112 990
imp 4172 1678
spec 110 112 988
spec 4515 990 4516
= 1 1019
spec 56 112 988
refl 990
law 4520
subst 4518 990 112 4519 4521
mp 4514 4517 4522
mp 4500 4513 4523
= 341 246
imp 4525 89
all 4526
imp 4527 89
= 341 223
imp 4529 89
all 4530
imp 4531 89
= 4505 231
imp 4533 89
all 4534
imp 4535 89
imp 1678 4536
imp 4532 4537
= 341 226
imp 4539 89
all 4540
imp 4541 89
+ 845 1
= 4543 3207
imp 4544 89
all 4545
imp 4546 89
imp 108 4547
imp 4542 4548
all 4549
= 4543 148
imp 4551 89
all 4552
imp 4553 89
imp 108 4554
imp 567 4555
all 4556
all 4557
spec 157 51 988
spec 4558 168 4559
spec 4550 112 4560
spec 4538 112 4561
spec 345 17 988
mp 4528 4562 4563
mp 2911 4564 2955
mp 4496 4524 4565
mp 4474 4491 4566
mp 4467 4470 4567
mp 312 988 4568
* 1 4460
+ 4570 127
* 4571 279
+ 4572 5
= 4462 4573
spec 4432 4571 988
s 544
* 4576 4428
+ 225 4577
* 1 4428
+ 4579 225
* 4580 308
+ 4581 17
= 4578 4582
* 3802 1
s 4584
* 3801 586
+ 4586 5
* 4585 4587
+ 586 4588
* 1 4587
+ 4590 586
* 4591 3802
+ 4592 5
= 4589 4593
all 4594
* 3837 1
s 4596
* 3836 17
+ 4598 5
* 4597 4599
+ 17 4600
* 1 4599
+ 4602 17
* 4603 3837
+ 4604 5
= 4601 4605
all 4606
all 4607
spec 542 278 988
spec 4608 127 4609
spec 4595 5 4610
spec 4583 1 4611
mp 4574 4575 4612
intro 4613
mp 4434 4569 4614
intro 4615
mp 4437 988 4616
* 588 1
= 4618 4442
imp 4619 89
all 4620
imp 4621 89
* 882 1
= 4623 5
imp 4624 89
all 4625
imp 4626 89
+ 690 5
= 4628 888
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 886 4633
imp 4634 89
imp 4627 4635
imp 895 4636
+ 4586 112
* 4373 4638
* 785 1
= 4640 5
imp 4641 89
all 4642
imp 4643 89
+ 738 5
= 4645 1706
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 1705 4650
imp 4651 89
imp 4644 4652
imp 1713 4653
all 4654
* 740 1
= 4656 5
imp 4657 89
all 4658
imp 4659 89
+ 745 5
= 4661 1178
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 1177 4666
imp 4667 89
imp 4660 4668
imp 1185 4669
all 4670
all 4671
+ 721 5
= 4673 314
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 312 4678
imp 4679 89
imp 548 4680
imp 1196 4681
all 4682
all 4683
all 4684
spec 562 586 988
spec 4685 225 4686
spec 4672 5 4687
spec 4655 1 4688
spec 4637 4639 4689
mp 602 4690 988
= 4618 4439
imp 4692 89
all 4693
imp 4694 89
* 1142 593
s 4696
* 4697 127
s 4698
= 4623 4699
imp 4700 89
all 4701
imp 4702 89
* 4699 5
= 4623 4704
imp 4705 89
all 4706
imp 4707 89
imp 4703 4708
= 4640 17
imp 4710 89
all 4711
imp 4712 89
= 4640 69
imp 4714 89
all 4715
imp 4716 89
imp 4713 4717
all 4718
spec 374 4370 988
spec 4719 4373 4720
spec 4709 4638 4721
= 7 586
imp 4723 89
all 4724
imp 4725 89
* 6 593
s 4727
* 4728 1
= 4729 4699
imp 4730 89
all 4731
imp 4732 89
imp 4726 4733
spec 4734 5 988
mp 585 4735 988
mp 4695 4722 4736
mp 4622 4691 4737
intro 4738
intro 4739
gen 4740
gen 4741
mp 4454 4617 4742
intro 4743
mp 4457 4463 4744
intro 4745
mp 4424 988 4746
intro 4747
gen 4748
mp 4381 4402 4749
intro 4750
dne 4751
intro 4752
intro 4753
intro 4754
gen 4755
gen 4756
gen 4757
gen 4758
mp 626 4364 4759
intro 4760
mp 312 988 988
intro 4762
intro 4763
mp 320 988 4764
intro 4765
dne 4766
mp 312 988 4767
mp 318 988 988
intro 4769
intro 4770
mp 320 988 4771
intro 4772
dne 4773
= 2928 4407
imp 4775 89
all 4776
imp 4777 89
= 4584 17
imp 4779 89
all 4780
+ 593 112
+ 3842 127
= 4782 4783
imp 4784 89
all 4785
imp 4786 89
* 8 3802
+ 4788 112
= 2928 4789
spec 4785 8 988
* 18 3837
+ 4792 127
= 3508 4793
* 5 3802
+ 4795 112
= 1 593
refl 586
law 4798
subst 4797 586 4796 988 4799
* 17 3837
+ 4801 127
+ 4802 1
= 4803 4793
* 3837 5
= 1 4805
refl 4584
law 4807
subst 4806 4584 17 988 4808
subst 1574 17 4584 4809 1576
+ 4802 4805
= 4811 1
* 127 225
* 1 4813
* 1 225
* 5 4813
* 5 225
+ 4817 112
+ 4816 4818
+ 5 4819
+ 4815 4820
+ 4814 4821
+ 1 4822
= 1 4793
= 4793 1
+ 4816 4817
+ 5 4826
+ 4815 4827
+ 4814 4828
+ 1 4829
+ 4830 112
* 225 586
* 5 4832
* 5 586
* 17 4832
* 17 586
+ 4835 4836
+ 17 4837
+ 4834 4838
+ 4833 4839
+ 5 4840
+ 4841 127
= 4842 1
+ 4829 112
+ 1 4844
+ 4840 127
+ 5 4846
= 4847 8
= 4846 1
+ 4828 112
+ 4814 4850
+ 4839 127
+ 4833 4852
+ 4833 1
= 4853 4854
= 4852 1
+ 4827 112
+ 4815 4857
+ 4838 127
+ 4834 4859
+ 4834 1
= 4860 4861
= 4859 1
+ 4826 112
+ 5 4864
+ 4837 127
+ 17 4866
= 4867 25
+ 4837 1
+ 4836 1
+ 4835 4870
= 4869 4871
* 586 593
* 112 4873
+ 4874 5
+ 4875 1
+ 4874 8
= 4876 4877
all 4878
spec 23 4816 988
spec 4879 4817 4880
spec 4872 112 4881
refl 4865
law 4883
subst 4868 4864 4819 4882 4884
+ 4838 1
+ 17 4869
= 4886 4887
+ 112 8
= 159 4889
all 4890
spec 23 5 988
spec 4891 4826 4892
spec 4888 112 4893
subst 4863 4865 4820 4885 4894
refl 4858
law 4896
subst 4862 4857 4820 4895 4897
+ 4839 1
+ 4834 4886
= 4899 4900
* 17 593
+ 4902 5
+ 4903 1
+ 4902 8
= 4904 4905
all 4906
spec 23 4815 988
spec 4907 4827 4908
spec 4901 112 4909
subst 4856 4858 4821 4898 4910
refl 4851
law 4912
subst 4855 4850 4821 4911 4913
+ 4840 1
+ 4833 4899
= 4915 4916
* 17 4873
+ 4918 5
+ 4919 1
+ 4918 8
= 4920 4921
all 4922
spec 23 4814 988
spec 4923 4828 4924
spec 4917 112 4925
subst 4849 4851 4822 4914 4926
refl 4845
law 4928
subst 4848 4844 4822 4927 4929
+ 4841 1
+ 5 4915
= 4931 4932
spec 23 1 988
spec 22 4829 4934
spec 4933 112 4935
subst 4843 4845 4823 4930 4936
= 4793 1589
= 4792 1
+ 4813 225
+ 51 4940
* 13 4941
+ 4832 586
+ 51 4943
* 755 4944
= 4945 1
+ 4814 4815
+ 1 4947
+ 4948 4827
+ 4833 4834
+ 5 4950
+ 4951 4838
= 4952 1
+ 4947 4827
+ 1 4954
+ 4950 4838
+ 5 4956
= 4957 8
+ 4950 1
+ 4833 4861
= 4959 4960
spec 4923 4815 4924
spec 4961 4827 4962
refl 4955
law 4964
subst 4958 4954 4829 4963 4965
+ 4951 1
+ 5 4959
= 4967 4968
spec 22 4947 4934
spec 4969 4827 4970
subst 4953 4955 4830 4966 4971
* 1 4941
* 5 4941
+ 4973 4974
* 5 4944
* 17 4944
+ 4976 4977
= 4978 1
+ 4948 4974
+ 4951 4977
= 4981 4967
= 4977 1
* 5 51
* 5 4940
+ 4984 4985
* 17 51
* 17 4943
+ 4987 4988
= 4989 1
+ 5 4985
+ 17 4988
= 4992 25
+ 4832 1
* 17 4994
+ 4835 70
= 4995 4996
* 112 8
+ 148 363
= 4998 4999
all 5000
spec 74 5 988
spec 5001 4813 5002
spec 4997 225 5003
refl 4991
law 5005
subst 4993 4985 4826 5004 5006
+ 1 4988
= 4989 5008
spec 53 5 988
refl 4986
law 5011
subst 5009 4984 5 5010 5012
subst 4990 4991 4827 5007 5013
* 17 341
+ 4987 70
= 5015 5016
spec 5001 51 5002
spec 5017 4940 5018
subst 4983 4986 4827 5014 5019
refl 4980
law 5021
subst 4982 4974 4827 5020 5022
+ 1 4977
= 4978 5024
= 4976 1
* 1 4940
+ 52 5027
* 5 4943
+ 4984 5029
= 5030 1
+ 1 5027
+ 5 5029
= 5033 8
* 5 4994
+ 4833 59
= 5035 5036
spec 74 1 988
spec 73 4813 5038
spec 5037 225 5039
refl 5032
law 5041
subst 5034 5027 4947 5040 5042
+ 1 5029
= 5030 5044
spec 53 1 988
refl 5028
law 5047
subst 5045 52 1 5046 5048
subst 5031 5032 4948 5043 5049
* 5 341
+ 4984 59
= 5051 5052
spec 73 51 5038
spec 5053 4940 5054
subst 5026 5028 4948 5050 5055
refl 4975
law 5057
subst 5025 4973 4948 5056 5058
subst 4979 4980 4949 5023 5059
* 755 1
+ 59 70
= 5061 5062
spec 80 1 988
spec 79 5 5064
spec 5063 4941 5065
subst 4946 4975 4949 5060 5066
subst 4946 4949 4830 4972 5067
* 13 3802
* 755 3837
= 5070 5061
= 3837 1
+ 4940 51
+ 4943 51
= 5074 1
+ 51 225
+ 4813 5076
+ 4832 341
+ 51 4994
= 5078 5079
+ 4873 8
+ 4873 1
+ 5 5082
= 5081 5083
all 5084
spec 34 4813 988
spec 5085 51 5086
spec 5080 225 5087
+ 225 51
+ 4813 5089
+ 586 51
+ 4832 5091
= 5092 4994
+ 1 586
= 1681 5094
spec 15 225 988
spec 5095 51 5096
refl 5090
law 5098
subst 5093 5089 5076 5097 5099
+ 4943 1
+ 4832 1681
= 5101 5102
+ 4873 5
+ 5104 1
= 5105 5081
all 5106
spec 23 4813 988
spec 5107 225 5108
spec 5103 51 5109
subst 5075 5090 5077 5100 5110
subst 5075 5077 4941 5088 5111
s 4940
= 1 5074
+ 4940 0
s 5115
+ 4943 0
s 5117
= 5118 193
add0 4940
law 5120
refl 5116
law 5122
subst 5119 5115 4940 5121 5123
addS 4940 0
law 5125
subst 5075 5116 5113 5124 5126
refl 5073
law 5128
subst 5114 5073 5113 5127 5129
= 3837 193
= 3836 1
+ 51 127
* 5133 225
* 5076 586
= 5135 1
+ 225 4813
spec 5095 4813 5096
+ 1392 4813
+ 2509 4832
+ 1 4832
= 5140 5141
spec 56 225 988
refl 5139
law 5144
subst 5142 1392 225 5143 5145
* 5076 1
* 225 1
+ 55 5148
= 5147 5149
+ 51 5
* 5151 1
+ 55 59
= 5152 5153
all 5154
spec 80 51 988
spec 5155 127 5156
spec 5150 225 5157
subst 5136 5139 5137 5146 5158
subst 5136 5137 4940 5138 5159
* 1 586
= 3836 5161
= 226 1
+ 1 225
= 1651 5164
spec 15 127 988
spec 5165 51 5166
= 1 5089
= 5089 1
s 2916
= 5170 193
add0 127
law 5172
refl 1597
law 5174
subst 5171 1596 127 5173 5175
addS 127 0
law 5177
subst 5169 1597 223 5176 5178
refl 1584
law 5180
subst 5168 1584 223 5179 5181
subst 5163 1584 5133 5167 5182
refl 3801
law 5184
subst 5162 223 5133 5183 5185
subst 5132 5134 4940 5160 5186
refl 3802
law 5188
subst 5131 3801 4940 5187 5189
subst 5072 5113 5073 5130 5190
subst 5072 5073 4941 5112 5191
refl 5069
law 5193
subst 5071 3802 4941 5192 5194
= 4792 3842
spec 4346 1 4347
refl 4788
law 5198
subst 5196 8 13 5197 5199
subst 4939 5069 4942 5195 5200
subst 4939 4942 4830 5068 5201
refl 4789
law 5203
subst 4938 4788 4830 5202 5204
subst 4825 4831 4823 4937 5205
subst 4824 4789 4823 5206 5204
+ 4820 4948
+ 4836 127
+ 4835 5209
+ 17 5210
+ 5211 4951
= 5212 1
+ 4815 4819
+ 4814 5214
+ 1 5215
+ 5 5216
+ 4834 5210
+ 4833 5218
+ 5 5219
+ 17 5220
= 5221 1
+ 5 5215
+ 1 5223
+ 17 5219
+ 5 5225
= 5226 8
= 5225 1
+ 5 5214
+ 4814 5229
+ 17 5218
+ 4833 5231
= 5232 4854
+ 17 4861
+ 4834 25
= 5234 5235
+ 5 113
= 4889 5237
all 5238
spec 34 5 988
spec 5239 4815 5240
spec 5236 4819 5241
refl 5230
law 5243
subst 5233 5229 4821 5242 5244
+ 17 4854
+ 4833 25
= 5246 5247
spec 5239 4814 5240
spec 5248 5214 5249
subst 5228 5230 4822 5245 5250
refl 5224
law 5252
subst 5227 5223 4822 5251 5253
spec 5239 1 5240
spec 32 5215 5255
subst 5222 5224 4823 5254 5256
+ 4819 4948
+ 5 5258
+ 5210 4951
+ 17 5260
= 5261 25
= 5260 1
+ 4815 4818
+ 4814 5264
+ 1 5265
+ 4816 5266
+ 4834 5209
+ 4833 5268
+ 5 5269
+ 4835 5270
= 5271 1
+ 4816 5265
+ 1 5273
+ 4835 5269
+ 5 5275
= 5276 8
= 5275 1
+ 4816 5264
+ 4814 5279
+ 4835 5268
+ 4833 5281
= 5282 4854
+ 4835 4861
+ 4835 1
+ 4834 5285
= 5284 5286
+ 4874 1
+ 5 5288
= 4877 5289
all 5290
spec 34 4816 988
spec 5291 4815 5292
spec 5287 4818 5293
refl 5280
law 5295
subst 5283 5279 5214 5294 5296
+ 4835 4854
+ 4833 5285
= 5298 5299
spec 5291 4814 5292
spec 5300 5264 5301
subst 5278 5280 5215 5297 5302
refl 5274
law 5304
subst 5277 5273 5215 5303 5305
+ 4835 8
+ 5 5285
= 5307 5308
spec 5291 1 5292
spec 5309 5265 5310
subst 5272 5274 5216 5306 5311
+ 4818 4948
+ 4816 5313
+ 5209 4951
+ 4835 5315
= 5316 5285
= 5315 1
+ 4815 112
+ 4814 5319
+ 1 5320
+ 4817 5321
+ 4834 127
+ 4833 5323
+ 5 5324
+ 4836 5325
= 5326 1
+ 4817 5320
+ 1 5328
+ 4836 5324
+ 5 5330
= 5331 8
= 5330 1
+ 4817 5319
+ 4814 5334
+ 4836 5323
+ 4833 5336
= 5337 4854
+ 4836 4861
+ 4834 4870
= 5339 5340
* 112 593
+ 5342 8
+ 5342 1
+ 5 5344
= 5343 5345
all 5346
spec 34 4817 988
spec 5347 4815 5348
spec 5341 112 5349
refl 5335
law 5351
subst 5338 5334 5264 5350 5352
+ 4836 4854
+ 4833 4870
= 5354 5355
spec 5347 4814 5348
spec 5356 5319 5357
subst 5333 5335 5265 5353 5358
refl 5329
law 5360
subst 5332 5328 5265 5359 5361
+ 4836 8
+ 5 4870
= 5363 5364
spec 5347 1 5348
spec 5365 5320 5366
subst 5327 5329 5266 5362 5367
+ 112 4948
+ 4817 5369
+ 127 4951
+ 4836 5371
= 5372 4870
= 5371 1
+ 112 4947
+ 1 5375
+ 127 4950
+ 5 5377
= 5378 8
= 5377 1
+ 112 4815
+ 4814 5381
+ 127 4834
+ 4833 5383
= 5384 4854
spec 1590 4815 1591
refl 5382
law 5387
subst 5385 5381 5319 5386 5388
+ 127 4854
+ 4833 128
= 5390 5391
+ 225 8
+ 5 1651
= 5393 5394
all 5395
spec 34 112 988
spec 5396 4814 5397
spec 5392 4815 5398
subst 5380 5382 5320 5389 5399
refl 5376
law 5401
subst 5379 5375 5320 5400 5402
+ 127 8
+ 5 128
= 5404 5405
spec 5396 1 5397
spec 5406 4947 5407
subst 5374 5376 5321 5403 5408
refl 5370
law 5410
subst 5373 5369 5321 5409 5411
+ 5209 1
+ 4836 128
= 5413 5414
+ 5342 5
+ 5416 1
= 5417 5343
all 5418
spec 23 4817 988
spec 5419 112 5420
spec 5415 4948 5421
subst 5318 5370 5322 5412 5422
subst 5318 5322 5266 5368 5423
refl 5314
law 5425
subst 5317 5313 5266 5424 5426
+ 5210 1
+ 4835 5413
= 5428 5429
spec 4879 4818 4880
spec 5430 4948 5431
subst 5263 5314 5267 5427 5432
subst 5263 5267 5216 5312 5433
refl 5259
law 5435
subst 5262 5258 5216 5434 5436
+ 5211 1
+ 17 5428
= 5438 5439
spec 4891 4819 4892
spec 5440 4948 5441
subst 5213 5259 5217 5437 5442
subst 5213 5217 4823 5257 5443
+ 4820 4584
+ 5211 4805
= 5446 5438
= 4805 1
* 4941 1
* 4944 5
= 5450 1
* 4940 1
+ 55 5452
* 51 5
* 4943 5
+ 5454 5455
= 5456 1
+ 1 5452
+ 5 5455
= 5459 8
= 5455 1
* 4813 1
+ 5462 5148
* 4832 5
* 586 5
+ 5464 5465
= 5466 1
+ 4814 5148
+ 4833 5465
= 5469 4854
* 586 1
= 5471 5161
spec 66 225 988
spec 5472 1 5473
refl 5468
law 5475
subst 5470 5148 4815 5474 5476
+ 1 5465
= 5466 5478
= 5464 1
* 127 4815
* 225 4834
= 5482 1
* 1 127
* 5484 225
* 4817 1
* 5 5148
= 5486 5487
spec 86 1 988
spec 85 127 5489
spec 5488 225 5490
* 127 1
* 5492 225
* 225 5
* 5494 586
= 5495 5161
= 5148 4815
spec 66 127 988
spec 5497 1 5498
refl 5493
law 5500
subst 5496 5492 5484 5499 5501
= 1 5495
* 5494 1
* 225 59
= 5504 5505
* 5465 1
* 586 59
= 5507 5508
all 5509
spec 86 127 988
spec 5510 1 5511
spec 5506 225 5512
subst 5503 5493 5481 5513 5501
subst 5483 5493 5485 5502 5514
subst 5483 5485 4814 5491 5515
* 127 5148
* 225 5465
= 5518 5148
refl 5517
law 5520
subst 5519 5148 4815 5474 5521
* 4832 1
* 225 5471
= 5523 5524
spec 5510 225 5511
spec 5525 1 5526
subst 5480 5517 5481 5522 5527
subst 5480 5481 4814 5516 5528
refl 5463
law 5530
subst 5479 5462 4814 5529 5531
subst 5467 5468 4947 5477 5532
* 4943 1
+ 5523 5471
= 5534 5535
* 5104 1
* 4873 1
+ 5538 59
= 5537 5539
all 5540
spec 80 4813 988
spec 5541 225 5542
spec 5536 1 5543
subst 5461 5463 4947 5533 5544
refl 5458
law 5546
subst 5460 5452 4947 5545 5547
+ 1 5455
= 5456 5549
spec 56 1 988
refl 5453
law 5552
subst 5550 55 1 5551 5553
subst 5457 5458 4948 5548 5554
* 4944 1
+ 55 5534
= 5556 5557
spec 5155 4940 5156
spec 5558 1 5559
subst 5451 5453 4948 5555 5560
= 4805 64
subst 5562 3802 4941 5192 4808
subst 5448 5449 4948 5561 5563
refl 5445
law 5565
subst 5447 4584 4948 5564 5566
+ 1 4805
= 4811 5568
= 4802 1
= 4802 1589
= 4801 1
= 4801 70
refl 4795
law 5574
subst 5573 3802 4941 5192 5575
subst 5572 4974 4827 5020 5576
refl 4796
law 5578
subst 5571 4795 4827 5577 5579
subst 5570 4857 4820 4895 5580
+ 4796 4584
refl 5582
law 5583
subst 5569 4796 4820 5581 5584
subst 4812 5445 5208 5567 5585
subst 4812 5208 4823 5444 5586
subst 4812 4823 4789 5207 5587
subst 4804 4584 17 4810 5588
subst 4794 4796 586 4800 5589
mp 4790 4791 5590
intro 5591
mp 4787 988 5592
intro 5593
gen 5594
mp 4781 988 5595
intro 5596
dne 5597
mp 4778 988 5598
intro 5599
gen 5600
mp 317 4774 5601
intro 5602
dne 5603
mp 553 4768 5604
intro 5605
intro 5606
intro 5607
gen 5608
gen 5609
gen 5610
gen 5611
gen 5612
mp 563 4761 5613
intro 5614
* 127 112
+ 5616 17
* 666 5617
+ 112 5618
= 5619 1
* 5 112
* 1 5621
* 17 112
* 1 5623
* 112 112
* 17 5625
* 1 5626
+ 17 5623
+ 5 5628
+ 5627 5629
+ 5624 5630
+ 5622 5631
+ 64 5632
* 5 5617
+ 5634 112
* 5635 223
+ 5636 17
= 1 5637
= 5637 1
+ 5627 5628
+ 5624 5640
+ 5622 5641
+ 64 5642
+ 5643 5
* 5 17
* 17 127
* 5 5646
* 112 127
* 5 5648
* 127 127
* 112 5650
* 5 5651
+ 112 5648
+ 5652 5653
+ 5649 5654
+ 5647 5655
+ 5645 5656
+ 5657 17
= 5658 1
+ 5642 5
+ 64 5660
+ 5656 17
+ 5645 5662
+ 5645 1
= 5663 5664
= 5662 1
+ 5641 5
+ 5622 5667
+ 5655 17
+ 5647 5669
+ 5647 1
= 5670 5671
= 5669 1
+ 5640 5
+ 5624 5674
+ 5654 17
+ 5649 5676
+ 5649 1
= 5677 5678
= 5676 1
+ 5628 5
+ 5627 5681
+ 5653 17
+ 5652 5683
+ 5652 1
= 5684 5685
= 5683 1
+ 5 5623
+ 17 5688
+ 112 25
+ 17 113
= 5690 5691
all 5406
spec 34 17 988
spec 5693 5 5694
spec 5692 5623 5695
+ 5623 5
+ 17 5697
+ 5648 17
+ 112 5699
= 5700 113
+ 5648 1
+ 1 5648
= 5702 5703
spec 15 5623 988
spec 5704 5 5705
refl 5698
law 5707
subst 5701 5697 5688 5706 5708
+ 5653 1
+ 112 5702
= 5710 5711
+ 3307 1
= 5713 5404
all 5714
spec 23 17 988
spec 5715 5623 5716
spec 5712 5 5717
subst 5687 5698 5689 5709 5718
subst 5687 5689 5629 5696 5719
refl 5682
law 5721
subst 5686 5681 5629 5720 5722
+ 5654 1
+ 5652 5710
= 5724 5725
* 225 225
* 127 5727
* 17 5728
+ 5729 5
+ 5730 1
+ 5729 8
= 5731 5732
all 5733
spec 23 5627 988
spec 5734 5628 5735
spec 5726 5 5736
subst 5680 5682 5630 5723 5737
refl 5675
law 5739
subst 5679 5674 5630 5738 5740
+ 5655 1
+ 5649 5724
= 5742 5743
* 17 4813
+ 5745 5
+ 5746 1
+ 5745 8
= 5747 5748
all 5749
spec 23 5624 988
spec 5750 5640 5751
spec 5744 5 5752
subst 5673 5675 5631 5741 5753
refl 5668
law 5755
subst 5672 5667 5631 5754 5756
+ 5656 1
+ 5647 5742
= 5758 5759
* 112 225
* 17 5761
+ 5762 5
+ 5763 1
+ 5762 8
= 5764 5765
all 5766
spec 23 5622 988
spec 5767 5641 5768
spec 5760 5 5769
subst 5666 5668 5632 5757 5770
refl 5661
law 5772
subst 5665 5660 5632 5771 5773
+ 5657 1
+ 5645 5758
= 5775 5776
+ 5697 1
+ 5623 8
= 5778 5779
all 5780
spec 23 64 988
spec 5781 5642 5782
spec 5777 5 5783
subst 5659 5661 5633 5774 5784
= 5637 42
= 5636 1
+ 5624 17
+ 64 5788
* 5789 1586
+ 5649 112
+ 5645 5791
* 5792 5133
= 5793 1
+ 64 5622
+ 5795 5641
+ 5645 5647
+ 5797 1
+ 5645 5671
= 5798 5799
spec 5781 5622 5782
spec 5800 5641 5801
* 64 1586
* 5788 1586
+ 5803 5804
* 5645 5133
* 5791 5133
+ 5806 5807
= 5808 1
+ 5795 5804
+ 5797 5807
= 5811 5798
= 5807 1
+ 5624 5627
+ 5814 5628
+ 5649 5652
+ 5816 1
+ 5649 5685
= 5817 5818
spec 5750 5627 5751
spec 5819 5628 5820
* 5624 1586
* 17 1586
+ 5822 5823
* 5649 5133
* 112 5133
+ 5825 5826
= 5827 1
+ 5814 5823
+ 5816 5826
= 5830 5817
= 5826 1
+ 4987 5623
* 112 51
+ 5834 5648
= 5835 5703
spec 53 17 988
refl 5833
law 5838
subst 5836 4987 17 5837 5839
* 112 341
+ 5834 363
= 5841 5842
* 127 8
* 127 5
+ 5845 5492
= 5844 5846
all 5847
spec 74 17 988
spec 5848 51 5849
spec 5843 112 5850
subst 5832 5833 5628 5840 5851
refl 5829
law 5853
subst 5831 5823 5628 5852 5854
+ 1 5826
= 5827 5856
= 5825 1
* 5624 51
* 5624 112
+ 5859 5860
* 5649 51
* 5649 127
+ 5862 5863
= 5864 1
+ 5624 5860
+ 5649 5863
= 5867 5678
= 5863 1
* 5623 112
* 1 5870
* 5648 127
* 5 5872
= 5873 59
* 5648 1
* 112 5492
= 5875 5876
* 5845 1
* 127 59
= 5878 5879
all 5880
spec 86 17 988
spec 5881 112 5882
spec 5877 112 5883
refl 5871
law 5885
subst 5874 5870 5626 5884 5886
* 5649 1
* 5 5875
= 5888 5889
spec 85 5623 5489
spec 5890 112 5891
subst 5869 5871 5627 5887 5892
refl 5866
law 5894
subst 5868 5860 5627 5893 5895
+ 1 5863
= 5864 5897
spec 53 5624 988
refl 5861
law 5900
subst 5898 5859 5624 5899 5901
subst 5865 5866 5814 5896 5902
* 5649 341
+ 5862 5888
= 5904 5905
* 5745 8
* 5745 5
* 5745 1
+ 5908 5909
= 5907 5910
all 5911
spec 74 5624 988
spec 5912 51 5913
spec 5906 112 5914
subst 5858 5861 5814 5903 5915
refl 5824
law 5917
subst 5857 5822 5814 5916 5918
subst 5828 5829 5815 5855 5919
* 5791 1
+ 5888 363
= 5921 5922
* 5746 1
+ 5909 59
= 5924 5925
all 5926
spec 80 5624 988
spec 5927 17 5928
spec 5923 1586 5929
subst 5813 5824 5815 5920 5930
subst 5813 5815 5641 5821 5931
refl 5810
law 5933
subst 5812 5804 5641 5932 5934
+ 1 5807
= 5808 5936
= 5806 1
* 64 51
* 64 112
+ 5939 5940
* 5645 51
* 5645 127
+ 5942 5943
= 5944 1
+ 64 5940
+ 5645 5943
= 5947 5664
* 5645 1
* 5 70
= 5949 5950
spec 85 5 5489
spec 5951 112 5952
refl 5946
law 5954
subst 5948 5940 5622 5953 5955
+ 1 5943
= 5944 5957
spec 53 64 988
refl 5941
law 5960
subst 5958 5939 64 5959 5961
subst 5945 5946 5795 5956 5962
* 5645 341
+ 5942 5949
= 5964 5965
* 5623 8
* 5623 5
* 5623 1
+ 5968 5969
= 5967 5970
all 5971
spec 74 64 988
spec 5972 51 5973
spec 5966 112 5974
subst 5938 5941 5795 5963 5975
refl 5805
law 5977
subst 5937 5803 5795 5976 5978
subst 5809 5810 5796 5935 5979
* 5792 1
+ 5949 5921
= 5981 5982
* 5697 1
+ 5969 59
= 5984 5985
all 5986
spec 80 64 988
spec 5987 5788 5988
spec 5983 1586 5989
subst 5794 5805 5796 5980 5990
subst 5794 5796 5643 5802 5991
* 5789 246
* 5792 223
= 5994 5981
refl 5993
law 5996
subst 5995 246 1586 1610 5997
* 1 223
= 5636 5999
= 5635 1
+ 64 5624
+ 6002 17
+ 5645 5649
+ 6004 1
+ 5645 5678
= 6005 6006
spec 5781 5624 5782
spec 6007 17 6008
= 5635 3508
= 5634 1
* 1 5688
* 5 25
+ 5645 59
= 6013 6014
spec 73 5 5038
spec 6015 5623 6016
= 5634 59
= 5617 1
= 5617 42
= 5492 5484
spec 66 112 988
spec 6021 17 6022
refl 532
law 6024
subst 6020 442 5623 6023 6025
subst 6019 5697 5688 5706 6026
refl 535
law 6028
subst 6018 532 5688 6027 6029
subst 6011 6012 6002 6017 6030
refl 536
law 6032
subst 6010 535 6002 6031 6033
subst 6001 6003 5789 6009 6034
refl 537
law 6036
subst 6000 536 5789 6035 6037
subst 5787 5993 5790 5998 6038
subst 5787 5790 5643 5992 6039
refl 538
law 6041
subst 5786 537 5643 6040 6042
subst 5639 5644 5633 5785 6043
subst 5638 538 5633 6044 6042
+ 5627 5688
+ 5624 6046
+ 5622 6047
+ 64 6048
+ 17 6049
+ 17 5648
+ 5652 6051
+ 5649 6052
+ 5647 6053
+ 5645 6054
+ 112 6055
= 6056 1
+ 17 6048
+ 64 6058
+ 112 6054
+ 5645 6060
= 6061 5664
= 6060 1
+ 17 6047
+ 5622 6064
+ 112 6053
+ 5647 6066
= 6067 5671
= 6066 1
+ 17 6046
+ 5624 6070
+ 112 6052
+ 5649 6072
= 6073 5678
= 6072 1
+ 5627 5689
+ 112 6051
+ 5652 6077
= 6078 5685
refl 6076
law 6080
subst 6079 5689 5629 5696 6081
+ 112 5685
+ 5652 113
= 6083 6084
spec 5693 5627 5694
spec 6085 5688 6086
subst 6075 6076 5630 6082 6087
refl 6071
law 6089
subst 6074 6070 5630 6088 6090
+ 112 5678
+ 5649 113
= 6092 6093
spec 5693 5624 5694
spec 6094 6046 6095
subst 6069 6071 5631 6091 6096
refl 6065
law 6098
subst 6068 6064 5631 6097 6099
+ 112 5671
+ 5647 113
= 6101 6102
spec 5693 5622 5694
spec 6103 6047 6104
subst 6063 6065 5632 6100 6105
refl 6059
law 6107
subst 6062 6058 5632 6106 6108
+ 112 5664
+ 5645 113
= 6110 6111
spec 5693 64 5694
spec 6112 6048 6113
subst 6057 6059 5633 6109 6114
= 5619 113
= 5618 1
* 1 112
+ 1 6118
+ 51 6119
* 6120 5688
* 5 127
+ 5 6122
+ 51 6123
* 6124 6051
= 6125 1
+ 5622 5814
+ 64 6127
+ 5688 6128
+ 5647 5816
+ 5645 6130
+ 6051 6131
= 6132 1
+ 5627 5623
+ 5624 6134
+ 5622 6135
+ 64 6136
+ 5 6137
+ 5652 5648
+ 5649 6139
+ 5647 6140
+ 5645 6141
+ 17 6142
= 6143 1
+ 5 6136
+ 64 6145
+ 17 6141
+ 5645 6147
= 6148 5664
= 6147 1
+ 5 6135
+ 5622 6151
+ 17 6140
+ 5647 6153
= 6154 5671
= 6153 1
+ 5 6134
+ 5624 6157
+ 17 6139
+ 5649 6159
= 6160 5678
+ 17 5685
+ 5652 25
= 6162 6163
spec 5239 5627 5240
spec 6164 5623 6165
refl 6158
law 6167
subst 6161 6157 6046 6166 6168
+ 17 5678
+ 5649 25
= 6170 6171
spec 5239 5624 5240
spec 6172 6134 6173
subst 6156 6158 6047 6169 6174
refl 6152
law 6176
subst 6155 6151 6047 6175 6177
+ 17 5671
+ 5647 25
= 6179 6180
spec 5239 5622 5240
spec 6181 6135 6182
subst 6150 6152 6048 6178 6183
refl 6146
law 6185
subst 6149 6145 6048 6184 6186
+ 17 5664
+ 5645 25
= 6188 6189
spec 5239 64 5240
spec 6190 6136 6191
subst 6144 6146 6049 6187 6192
+ 5623 6128
+ 5 6194
+ 5648 6131
+ 17 6196
= 6197 25
= 6196 1
+ 5623 6127
+ 64 6200
+ 5648 6130
+ 5645 6202
= 6203 5664
= 6202 1
+ 5623 5814
+ 5622 6206
+ 5648 5816
+ 5647 6208
= 6209 5671
= 6208 1
+ 5623 5627
+ 5624 6212
+ 5648 5652
+ 5649 6214
= 6215 5678
spec 5704 5627 5705
refl 6213
law 6218
subst 6216 6212 6134 6217 6219
+ 5648 5678
+ 5649 5702
= 6221 6222
+ 4813 8
+ 4813 1
+ 5 6225
= 6224 6226
all 6227
spec 34 5623 988
spec 6228 5624 6229
spec 6223 5627 6230
subst 6211 6213 6135 6220 6231
refl 6207
law 6233
subst 6210 6206 6135 6232 6234
+ 5648 5671
+ 5647 5702
= 6236 6237
spec 6228 5622 6229
spec 6238 5814 6239
subst 6205 6207 6136 6235 6240
refl 6201
law 6242
subst 6204 6200 6136 6241 6243
+ 5648 5664
+ 5645 5702
= 6245 6246
spec 6228 64 6229
spec 6247 6127 6248
subst 6199 6201 6137 6244 6249
refl 6195
law 6251
subst 6198 6194 6137 6250 6252
+ 6051 1
+ 17 5702
= 6254 6255
spec 4891 5623 4892
spec 6256 6128 6257
subst 6133 6195 6138 6253 6258
subst 6133 6138 6049 6193 6259
* 51 5688
* 6119 5688
+ 6261 6262
* 51 6051
* 6123 6051
+ 6264 6265
= 6266 1
+ 5688 6262
+ 6051 6265
= 6269 6254
= 6265 1
+ 5622 5627
+ 6002 6272
+ 5647 5652
+ 6004 6274
= 6275 1
+ 5624 6272
+ 64 6277
+ 5649 6274
+ 5645 6279
= 6280 5664
+ 5649 5671
+ 5647 5678
= 6282 6283
+ 5745 1
+ 5 6285
= 5748 6286
all 6287
spec 34 5624 988
spec 6288 5622 6289
spec 6284 5627 6290
refl 6278
law 6292
subst 6281 6277 6127 6291 6293
spec 6007 6272 6008
subst 6276 6278 6128 6294 6295
* 6118 5688
+ 6012 6297
* 5 6051
* 6122 6051
+ 6299 6300
= 6301 1
+ 6002 6297
+ 6004 6300
= 6304 6005
= 6300 1
* 6118 5
* 6118 5623
+ 6307 6308
* 6122 17
* 6122 5648
+ 6310 6311
= 6312 1
+ 5622 6308
+ 5647 6311
= 6315 5671
= 6311 1
* 112 5623
* 1 6318
* 127 5648
* 5 6320
= 6321 59
= 6320 1
* 442 112
* 5616 127
= 6325 5484
refl 6324
law 6327
subst 6326 442 5623 6023 6328
= 1 6325
* 5616 1
* 127 363
= 6331 6332
all 5506
spec 86 112 988
spec 6334 17 6335
spec 6333 112 6336
subst 6330 6324 6318 6337 6328
subst 6323 6324 5870 6329 6338
subst 6323 5870 5626 5884 6339
refl 6319
law 6341
subst 6322 6318 5626 6340 6342
* 6122 1
* 5 5492
= 6344 6345
spec 85 112 5489
spec 6346 5623 6347
subst 6317 6319 5627 6343 6348
refl 6314
law 6350
subst 6316 6308 5627 6349 6351
+ 1 6311
= 6312 6353
= 6310 1
* 1 148
* 5 146
= 6357 59
spec 6021 5 6022
refl 6356
law 6360
subst 6358 148 5621 6359 6361
spec 6346 5 6347
subst 6355 6356 5622 6362 6363
refl 6309
law 6365
subst 6354 6307 5622 6364 6366
subst 6313 6314 6272 6352 6367
* 6122 25
+ 6310 6344
= 6369 6370
* 17 225
* 6372 8
* 6372 5
* 6372 1
+ 6374 6375
= 6373 6376
all 6377
spec 74 6118 988
spec 6378 5 6379
spec 6371 5623 6380
subst 6306 6309 6272 6368 6381
refl 6303
law 6383
subst 6305 6297 6272 6382 6384
+ 1 6300
= 6301 6386
refl 6298
law 6388
subst 6387 6012 6002 6017 6389
subst 6302 6303 6273 6385 6390
* 6123 1
+ 59 6344
= 6392 6393
spec 79 6118 5064
spec 6394 5688 6395
subst 6271 6298 6273 6391 6396
subst 6271 6273 6128 6296 6397
refl 6268
law 6399
subst 6270 6262 6128 6398 6400
+ 1 6265
= 6266 6402
= 6264 1
* 51 5623
+ 5454 6405
* 51 5648
+ 845 6407
= 6408 1
+ 5 6405
+ 17 6407
= 6411 25
spec 56 5623 988
refl 6410
law 6414
subst 6412 6405 5623 6413 6415
+ 1 6407
= 6408 6417
spec 56 5 988
refl 6406
law 6420
subst 6418 5454 5 6419 6421
subst 6409 6410 5688 6416 6422
* 51 25
+ 845 55
= 6424 6425
* 51 8
+ 5454 55
= 6427 6428
all 6429
spec 74 51 988
spec 6430 5 6431
spec 6426 5623 6432
subst 6404 6406 5688 6423 6433
refl 6263
law 6435
subst 6403 6261 5688 6434 6436
subst 6267 6268 6129 6401 6437
* 6124 1
+ 55 6392
= 6439 6440
spec 5155 6119 5156
spec 6441 5688 6442
subst 6126 6263 6129 6438 6443
subst 6126 6129 6049 6260 6444
* 6120 532
* 6124 5617
= 6447 6439
refl 6446
law 6449
subst 6448 532 5688 6027 6450
* 1 5617
= 5618 6452
= 666 1
+ 6119 51
+ 6123 51
= 6456 1
+ 51 6118
+ 1 6458
+ 5 341
+ 51 8
= 6460 6461
spec 34 1 988
spec 33 51 6463
spec 6462 6118 6464
+ 6118 51
+ 1 6466
+ 6122 51
+ 5 6468
= 6469 8
+ 6122 1
+ 1 6122
= 6471 6472
spec 15 6118 988
spec 6473 51 6474
refl 6467
law 6476
subst 6470 6466 6458 6475 6477
+ 6123 1
+ 5 6471
= 6479 6480
spec 22 6118 4934
spec 6481 51 6482
subst 6457 6467 6459 6478 6483
subst 6457 6459 6120 6465 6484
s 6119
= 1 6456
+ 6119 0
s 6488
+ 6123 0
s 6490
= 6491 193
add0 6119
law 6493
refl 6489
law 6495
subst 6492 6488 6119 6494 6496
addS 6119 0
law 6498
subst 6457 6489 6486 6497 6499
refl 6455
law 6501
subst 6487 6455 6486 6500 6502
= 666 193
= 231 1
* 1586 1
* 5133 5
= 6507 1
+ 55 363
+ 5454 5845
= 6510 1
+ 1 363
+ 5 5845
= 6513 8
spec 6021 1 6022
refl 6512
law 6516
subst 6514 363 6118 6515 6517
+ 1 5845
= 6510 6519
refl 6509
law 6521
subst 6520 55 1 5551 6522
subst 6511 6512 6119 6518 6523
* 5133 1
+ 55 5492
= 6525 6526
spec 5155 112 5156
spec 6527 1 6528
subst 6508 6509 6119 6524 6529
= 231 64
refl 251
law 6532
subst 6531 246 1586 1610 6533
subst 6505 6506 6119 6530 6534
refl 531
law 6536
subst 6504 251 6119 6535 6537
subst 6454 6486 6455 6503 6538
subst 6454 6455 6120 6485 6539
refl 533
law 6541
subst 6453 531 6120 6540 6542
subst 6117 6446 6121 6451 6543
subst 6117 6121 6049 6445 6544
refl 534
law 6546
subst 6116 533 6049 6545 6547
subst 5620 6050 5633 6115 6548
subst 5620 5633 538 6045 6549
gen 6550
gen 6551
gen 6552
gen 6553
mp 543 5615 6554
intro 6555
imp 512 4377
all 6557
imp 6558 89
all 6559
imp 6560 89
imp 204 6561
all 6562
spec 6562 1 988
spec 92 1 988
mp 92 6564 6565
intro 6566
imp 263 4377
all 6568
imp 6569 89
all 6570
imp 6571 89
imp 219 6572
imp 6562 6573
all 6574
= 7 0
imp 6576 89
all 6577
imp 6578 89
imp 6579 521
all 6580
imp 6581 89
all 6582
imp 6583 89
imp 97 6584
ind 6562
* 6 112
s 6587
* 6588 1
* 279 0
s 6590
= 6589 6591
imp 6592 89
all 6593
imp 6594 89
imp 6579 6595
all 6596
spec 6582 0 988
spec 181 1 988
imp 97 186
imp 3720 6600
= 665 17
imp 6602 89
all 6603
imp 6604 89
imp 108 2884
imp 6605 6606
all 6607
spec 125 193 988
spec 6608 0 6609
spec 6601 1 6610
mp 6579 6611 988
spec 97 1 988
mp 97 6612 6613
mp 180 6599 6614
intro 6615
dne 6616
intro 6617
gen 6618
mp 6597 6598 6619
intro 6620
intro 6621
mp 6585 6586 6622
spec 4312 5 4313
mp 102 6624 4315
mp 219 6625 988
mp 204 988 6626
= 7 223
imp 6628 89
all 6629
imp 6630 89
* 3837 17
s 6632
= 4385 6633
imp 6634 89
all 6635
imp 6636 89
imp 6631 6637
all 6638
imp 6639 89
all 6640
imp 6641 89
* 473 5
= 6643 4585
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
= 113 112
imp 6650 89
all 6651
imp 6652 89
* 588 5
= 6654 4597
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 4368 6661
imp 2911 6662
imp 3835 6663
imp 3828 6664
imp 2766 3885
imp 354 6666
all 6667
* 685 5
s 4623
= 6669 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 219 6677
imp 1622 6678
imp 6668 6679
imp 3881 6680
all 6681
= 341 593
imp 6683 89
all 6684
imp 6685 89
= 59 690
imp 6687 89
all 6688
imp 6689 89
imp 457 6690
imp 354 6691
all 6692
* 1499 5
* 2569 1
s 6695
= 6694 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 219 6703
imp 468 6704
imp 6693 6705
imp 6686 6706
all 6707
all 6708
spec 489 112 988
spec 6709 17 6710
spec 6682 17 6711
spec 6665 5 6712
mp 453 6713 988
mp 464 6714 988
spec 92 17 988
mp 6653 6715 6716
mp 933 6717 988
= 7 226
imp 6719 89
all 6720
imp 6721 89
* 4697 17
s 6723
= 4729 6724
imp 6725 89
all 6726
imp 6727 89
imp 6722 6728
all 6729
imp 6730 89
all 6731
imp 6732 89
= 7 1142
imp 6734 89
all 6735
imp 6736 89
* 4086 1
* 4119 17
s 6739
= 6738 6740
imp 6741 89
all 6742
imp 6743 89
imp 6737 6744
all 6745
imp 6746 89
all 6747
imp 6748 89
* 127 6724
+ 6750 17
* 4697 6751
s 6752
= 4729 6753
imp 6754 89
all 6755
imp 6756 89
imp 6722 6757
all 6758
* 17 4585
+ 6760 1
spec 6747 6761 988
* 1499 1
= 6763 5
imp 6764 89
all 6765
imp 6766 89
s 4805
* 4439 6768
* 112 6768
+ 6770 5
* 3837 6771
s 6772
= 1 6753
* 4697 1
s 6775
* 127 6776
+ 6777 1
* 4697 6778
s 6779
* 4699 6776
= 6780 6781
* 4119 1
s 6783
* 5 6784
+ 6785 1
* 4119 6786
s 6787
* 4119 5
s 6789
* 6790 6784
= 6788 6791
all 6792
spec 500 3837 988
spec 6793 112 6794
spec 6782 5 6795
refl 6773
law 6797
subst 6774 6773 6769 6796 6798
imp 2964 89
* 4699 6724
= 4729 6801
imp 6802 89
all 6803
imp 6804 89
* 4119 225
s 6806
= 6763 6807
imp 6808 89
all 6809
imp 6810 89
* 6807 5
= 6763 6812
imp 6813 89
all 6814
imp 6815 89
imp 6811 6816
= 4656 17
imp 6818 89
all 6819
imp 6820 89
= 4656 69
imp 6822 89
all 6823
imp 6824 89
imp 6821 6825
all 6826
* 193 586
s 6828
spec 374 6829 988
spec 6827 4439 6830
spec 6817 6768 6831
= 7 225
imp 6833 89
all 6834
imp 6835 89
= 6738 6807
imp 6837 89
all 6838
imp 6839 89
imp 4726 6840
spec 6841 1 988
spec 210 1 988
spec 209 127 6843
spec 377 1 988
spec 376 127 6845
mp 6722 6846 988
mp 1659 6844 6847
mp 6800 6848 988
mp 6836 6842 6849
mp 4733 6832 6850
mp 6805 988 6851
intro 6852
* 4119 112
s 6854
* 6807 6855
= 6738 6856
imp 6857 89
all 6858
imp 6859 89
= 1 5
refl 1
law 6862
subst 6861 1 127 988 6863
* 1289 1
= 6865 5
imp 6866 89
all 6867
imp 6868 89
* 6768 4439
= 1 6801
* 4699 1
* 1 4699
= 6872 6873
spec 66 4439 988
spec 6874 6768 6875
refl 6769
law 6877
subst 6871 6769 6870 6876 6878
* 1236 1
= 6880 6724
imp 6881 89
all 6882
imp 6883 89
= 6865 6855
imp 6885 89
all 6886
imp 6887 89
* 6855 5
= 6865 6889
imp 6890 89
all 6891
imp 6892 89
imp 6888 6893
* 2015 1
= 6895 17
imp 6896 89
all 6897
imp 6898 89
= 6895 69
imp 6900 89
all 6901
imp 6902 89
imp 6899 6903
all 6904
spec 374 800 988
spec 6905 6768 6906
spec 6894 4439 6907
* 800 17
= 6909 6768
spec 6882 17 988
mp 6910 6911 988
intro 6912
mp 6884 6908 6913
subst 6869 6870 6769 6879 6914
subst 6860 127 1 6864 6915
mp 6805 988 6916
intro 6917
mp 6800 6853 6918
intro 6919
dne 6920
subst 6767 6769 6773 6799 6921
intro 6922
gen 6923
mp 6759 6762 6924
intro 6925
mp 6749 988 6926
intro 6927
gen 6928
mp 6646 988 6929
intro 6930
dne 6931
mp 6733 988 6932
intro 6933
gen 6934
mp 6649 6718 6935
intro 6936
dne 6937
mp 6642 988 6938
intro 6939
gen 6940
mp 6560 6627 6941
intro 6942
dne 6943
intro 6944
intro 6945
gen 6946
mp 6575 6623 6947
mp 6563 6567 6948
intro 6949
intro 6950
gen 6951
gen 6952
mp 530 6556 6953
intro 6954
s 148
* 17 6956
+ 6957 5
* 112 6958
s 6959
= 6960 1
* 17 17
* 5 6962
* 1 6963
* 1 17
+ 6965 5645
+ 6964 6966
+ 51 6967
s 442
* 6969 6956
= 1 6970
= 6970 1
+ 51 5645
+ 51 6965
* 6973 6974
+ 51 5623
+ 51 5621
* 6976 6977
= 6978 1
+ 6964 5645
+ 6974 6980
* 5 5626
+ 6982 5623
+ 6977 6983
= 6984 1
+ 6965 6980
+ 51 6986
+ 5621 6983
+ 51 6988
= 6989 341
+ 6982 1
+ 5621 6991
+ 5621 1
+ 6982 6993
= 6992 6994
+ 5646 8
+ 5646 1
+ 5 6997
= 6996 6998
all 6999
spec 34 6965 988
spec 7000 6964 7001
spec 6995 5645 7002
refl 6987
law 7004
subst 6990 6986 6967 7003 7005
+ 6977 1
+ 51 6993
= 7007 7008
+ 5151 1
= 7010 6461
all 7011
spec 23 51 988
spec 7012 6965 7013
spec 7009 6980 7014
subst 6985 6987 6968 7006 7015
* 51 6974
* 5645 6974
+ 7017 7018
* 51 6977
* 5623 6977
+ 7020 7021
= 7022 1
+ 6974 7018
+ 6977 7021
= 7025 7007
= 7021 1
+ 5645 6964
+ 5623 1
+ 1 5623
= 7029 7030
spec 15 5645 988
spec 7031 6964 7032
* 5645 6965
+ 5942 7034
* 5623 51
* 5623 5621
+ 7036 7037
= 7038 1
+ 5645 7034
+ 5623 7037
= 7041 7029
= 7037 1
* 1 6962
* 5 7044
* 5 5625
* 17 7046
= 7047 1
* 64 6962
spec 5951 6962 5952
* 59 6962
* 69 5625
* 1 5625
= 7052 7053
= 70 6965
spec 66 5 988
spec 7055 1 7056
refl 7051
law 7058
subst 7054 59 64 7057 7059
= 1 7052
* 148 1
* 112 59
= 7062 7063
all 7064
spec 86 5 988
spec 7065 1 7066
spec 84 6962 7067
subst 7061 7051 7045 7068 7059
subst 7048 7051 7049 7060 7069
subst 7048 7049 6964 7050 7070
* 17 6965
* 5 7072
* 112 5621
* 17 7074
= 7075 70
= 7074 1
* 6965 17
* 5621 1
* 5 363
= 7079 7080
spec 85 17 5489
spec 7081 17 7082
* 70 17
* 148 112
= 7085 6118
= 363 6118
spec 66 17 988
spec 7087 1 7088
refl 7084
law 7090
subst 7086 70 6965 7089 7091
= 1 7085
spec 5881 1 5882
spec 7064 17 7094
subst 7093 7084 7072 7095 7091
subst 7077 7084 7078 7092 7096
subst 7077 7078 7044 7083 7097
refl 7073
law 7099
subst 7076 7072 7044 7098 7100
* 17 363
= 5969 7102
spec 7065 17 7066
spec 7103 6965 7104
subst 7043 7073 7045 7101 7105
subst 7043 7045 6964 7071 7106
refl 7040
law 7108
subst 7042 7034 6964 7107 7109
+ 1 7037
= 7038 7111
spec 53 5645 988
refl 7035
law 7114
subst 7112 5942 5645 7113 7115
subst 7039 7040 7028 7110 7116
* 5623 341
+ 7036 5969
= 7118 7119
* 5648 8
* 5648 5
+ 7122 5875
= 7121 7123
all 7124
spec 74 5645 988
spec 7125 51 7126
spec 7120 6965 7127
subst 7027 7035 7028 7117 7128
subst 7027 7028 6980 7033 7129
refl 7024
law 7131
subst 7026 7018 6980 7130 7132
+ 1 7021
= 7022 7134
= 7020 1
* 51 51
* 51 6965
+ 7137 7138
* 51 5621
+ 7137 7140
= 7141 1
+ 51 7138
+ 51 7140
= 7144 341
spec 56 6965 988
refl 7143
law 7147
subst 7145 7138 6965 7146 7148
+ 1 7140
= 7141 7150
spec 56 51 988
refl 7139
law 7153
subst 7151 7137 51 7152 7154
subst 7142 7143 6974 7149 7155
* 51 341
+ 7137 55
= 7157 7158
spec 6430 51 6431
spec 7159 6965 7160
subst 7136 7139 6974 7156 7161
refl 7019
law 7163
subst 7135 7017 6974 7162 7164
subst 7023 7024 6981 7133 7165
* 6976 1
+ 55 5969
= 7167 7168
spec 5155 5645 5156
spec 7169 6974 7170
subst 6979 7019 6981 7166 7171
subst 6979 6981 6968 7016 7172
* 6973 491
* 6976 6956
= 7175 7167
= 6956 1
+ 6965 51
+ 1 5621
= 6993 7179
spec 15 6965 988
spec 7180 51 7181
s 6965
+ 5621 51
= 1 7184
= 7184 1
+ 6965 0
s 7187
+ 5621 0
s 7189
= 7190 193
add0 6965
law 7192
refl 7188
law 7194
subst 7191 7187 6965 7193 7195
addS 6965 0
law 7197
subst 7186 7188 7183 7196 7198
refl 7178
law 7200
subst 7185 7178 7183 7199 7201
= 6956 193
refl 491
law 7204
subst 7203 70 6965 7089 7205
subst 7177 7183 7178 7202 7206
subst 7177 7178 6974 7182 7207
refl 7174
law 7209
subst 7176 491 6974 7208 7210
* 1 6956
= 6970 7212
= 6969 1
+ 5645 51
spec 7031 51 7032
s 5645
+ 5623 51
= 1 7218
= 7218 1
+ 5645 0
s 7221
+ 5623 0
s 7223
= 7224 193
add0 5645
law 7226
refl 7222
law 7228
subst 7225 7221 5645 7227 7229
addS 5645 0
law 7231
subst 7220 7222 7217 7230 7232
refl 7215
law 7234
subst 7219 7215 7217 7233 7235
= 6969 193
spec 7087 5 7088
refl 496
law 7239
subst 7237 69 5645 7238 7240
subst 7214 7217 7215 7236 7241
subst 7214 7215 6973 7216 7242
refl 497
law 7244
subst 7213 496 6973 7243 7245
subst 6972 7174 6975 7211 7246
subst 6972 6975 6968 7173 7247
subst 6971 497 6968 7248 7245
+ 6967 51
+ 5621 5623
+ 6982 7251
+ 7252 51
= 7253 1
+ 51 6966
+ 6964 7255
+ 6982 341
+ 51 6991
= 7257 7258
* 17 5651
+ 7260 8
+ 7260 1
+ 5 7262
= 7261 7263
all 7264
spec 34 6964 988
spec 7265 51 7266
spec 7259 6966 7267
+ 6966 51
+ 6964 7269
+ 7251 51
+ 6982 7271
= 7272 6991
= 7271 1
+ 6965 6973
+ 5621 341
= 7276 7008
spec 7000 51 7001
spec 7277 5645 7278
+ 6965 7215
+ 5621 7218
= 7281 6993
refl 7280
law 7283
subst 7282 7215 6973 7216 7284
+ 7251 1
+ 5621 7029
= 7286 7287
+ 5646 5
+ 7289 1
= 7290 6996
all 7291
spec 23 6965 988
spec 7292 5645 7293
spec 7288 51 7294
subst 7274 7280 7275 7285 7295
subst 7274 7275 7255 7279 7296
refl 7270
law 7298
subst 7273 7269 7255 7297 7299
+ 7252 1
+ 6982 7286
= 7301 7302
+ 7260 5
+ 7304 1
= 7305 7261
all 7306
spec 23 6964 988
spec 7307 6966 7308
spec 7303 51 7309
subst 7254 7270 7256 7300 7310
subst 7254 7256 6968 7268 7311
s 6967
= 1 7253
+ 6967 0
s 7315
+ 7252 0
s 7317
= 7318 193
add0 6967
law 7320
refl 7316
law 7322
subst 7319 7315 6967 7321 7323
addS 6967 0
law 7325
subst 7254 7316 7313 7324 7326
refl 7250
law 7328
subst 7314 7250 7313 7327 7329
= 6960 193
= 6959 1
* 1 5645
+ 7333 5
+ 1 7334
* 17 7335
* 5 5623
+ 7337 17
+ 5 7338
* 112 7339
= 7340 1
* 17 7334
+ 70 7342
* 112 7338
+ 148 7344
= 7345 1
+ 6965 7342
+ 5621 7344
= 7348 6993
= 7344 1
* 17 7333
+ 7351 69
* 112 7337
+ 7353 442
= 7354 1
+ 6964 69
+ 6982 442
= 7357 6991
refl 7356
law 7359
subst 7358 69 5645 7238 7360
+ 1 442
= 7354 7362
= 7353 1
* 17 5645
* 1 7365
* 5 6318
= 7367 59
= 6318 1
* 5645 17
spec 7103 17 7104
* 69 17
= 6324 6118
refl 7372
law 7374
subst 7373 69 5645 7238 7375
= 1 6324
* 442 1
* 112 70
= 7378 7379
spec 5881 5 5882
spec 7380 17 7381
subst 7377 7372 7365 7382 7375
subst 7369 7372 7370 7376 7383
subst 7369 7370 6963 7371 7384
refl 7366
law 7386
subst 7368 7365 6963 7385 7387
* 6965 5645
spec 7081 5645 7082
* 70 5645
* 148 5623
= 7392 5624
refl 7391
law 7394
subst 7393 70 6965 7089 7395
= 1 7392
spec 7064 5645 7094
subst 7397 7391 7351 7398 7395
subst 7364 7391 7389 7396 7399
subst 7364 7389 7366 7390 7400
subst 7364 7366 6964 7388 7401
refl 7352
law 7403
subst 7363 7351 6964 7402 7404
subst 7355 7356 6980 7361 7405
+ 7337 1
* 112 7407
+ 7353 363
= 7408 7409
spec 5848 7333 5849
spec 7410 5 7411
subst 7350 7352 6980 7406 7412
refl 7347
law 7414
subst 7349 7342 6980 7413 7415
+ 1 7344
= 7345 7417
refl 7343
law 7419
subst 7418 70 6965 7089 7420
subst 7346 7347 6986 7416 7421
spec 5848 1 5849
spec 5000 7334 7423
subst 7341 7343 6986 7422 7424
subst 7341 6986 6967 7003 7425
= 6959 363
= 6958 1
+ 7334 1
+ 7338 5
= 7430 1
+ 7333 13
+ 7337 8
+ 5 7407
= 7433 7434
* 17 5648
+ 7436 8
+ 7436 1
+ 5 7438
= 7437 7439
all 7440
spec 34 7333 988
spec 7441 1 7442
spec 7435 5 7443
+ 7333 8
+ 7337 18
= 7446 7407
refl 7445
law 7448
subst 7447 8 13 5197 7449
+ 7338 1
+ 7337 25
= 7451 7452
+ 7436 5
+ 7454 1
= 7455 7437
all 7456
spec 23 7333 988
spec 7457 5 7458
spec 7453 1 7459
subst 7431 7445 7432 7450 7460
subst 7431 7432 7335 7444 7461
= 6958 13
= 6957 1
* 5 6974
* 17 6977
= 7466 1
+ 5 7333
spec 4346 7333 4347
* 5 6965
+ 4984 7470
* 17 5621
+ 4987 7472
= 7473 1
+ 5 7470
+ 17 7472
= 7476 25
= 7472 1
* 64 17
spec 5951 17 5952
* 59 17
* 69 112
= 7482 6118
refl 7481
law 7484
subst 7483 59 64 7057 7485
= 1 7482
spec 84 17 7067
subst 7487 7481 7470 7488 7485
subst 7478 7481 7479 7486 7489
subst 7478 7479 7333 7480 7490
refl 7475
law 7492
subst 7477 7470 7333 7491 7493
+ 1 7472
= 7473 7495
refl 7471
law 7497
subst 7496 4984 5 5010 7498
subst 7474 7475 7468 7494 7499
spec 5017 6965 5018
subst 7467 7471 7468 7500 7501
subst 7467 7468 7334 7469 7502
= 6957 70
refl 492
law 7505
subst 7504 491 6974 7208 7506
subst 7464 7465 7334 7503 7507
refl 493
law 7509
subst 7463 492 7334 7508 7510
subst 7428 7429 7335 7462 7511
refl 494
law 7513
subst 7427 493 7335 7512 7514
subst 7332 7336 6967 7426 7515
refl 495
law 7517
subst 7331 494 6967 7516 7518
subst 6961 7313 7250 7330 7519
subst 6961 7250 6968 7312 7520
subst 6961 6968 497 7249 7521
gen 7522
gen 7523
gen 7524
mp 501 6955 7525
intro 7526
* 1423 5
* 800 1
s 7529
= 7528 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
= 58 225
imp 7538 89
all 7539
spec 3834 193 988
spec 345 1 988
mp 345 7541 7542
= 113 127
imp 7544 89
all 7545
imp 7546 89
imp 635 186
imp 3686 7548
spec 6608 17 6609
spec 7549 112 7550
+ 193 5
= 7552 17
spec 510 5 988
+ 6 17
= 7555 1
+ 51 13
+ 168 5
= 1 7558
= 7558 1
+ 51 17
+ 7561 5
= 7562 1
+ 51 18
= 7564 341
refl 6461
law 7566
subst 7565 8 13 5197 7567
+ 7561 1
+ 51 25
= 7569 7570
spec 7012 5 7013
spec 7571 1 7572
subst 7563 6461 7557 7568 7573
= 7558 13
= 168 1
+ 5 51
spec 4346 51 4347
+ 17 51
= 1 7579
= 7579 1
+ 5 0
s 7582
+ 17 0
s 7584
= 7585 193
add0 5
law 7587
refl 7583
law 7589
subst 7586 7582 5 7588 7590
addS 5 0
law 7592
subst 7581 7583 6 7591 7593
refl 7577
law 7595
subst 7580 7577 6 7594 7596
subst 7576 7577 5151 7578 7597
refl 7
law 7599
subst 7575 6 5151 7598 7600
subst 7560 7010 7557 7574 7601
subst 7559 7 7557 7602 7600
+ 341 5
spec 7012 1 7013
spec 7011 5 7605
= 7555 42
= 6 1
+ 1 51
spec 15 1 988
spec 14 51 7610
= 1 7577
= 7577 1
+ 1 0
s 7614
= 7583 193
add0 1
law 7617
refl 7615
law 7619
subst 7616 7614 1 7618 7620
addS 1 0
law 7622
subst 7613 7615 193 7621 7623
refl 7609
law 7625
subst 7612 7609 193 7624 7626
subst 7608 7609 341 7611 7627
refl 7552
law 7629
subst 7607 193 341 7628 7630
subst 7556 7604 7557 7606 7631
subst 7556 7557 7 7603 7632
subst 7556 7 17 988 7633
mp 7553 7554 7634
intro 7635
mp 512 7551 7636
mp 7547 7637 988
mp 4368 7543 7638
* 3980 5
s 6880
= 7640 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
* 1423 1
* 1422 1422
* 1422 7650
s 7651
= 7649 7652
imp 7653 89
all 7654
= 341 1422
imp 7656 89
all 7657
imp 7658 89
spec 440 469 988
= 341 231
imp 7661 89
all 7662
imp 7663 89
imp 354 7664
imp 4532 7665
spec 361 168 988
spec 7666 225 7667
mp 4528 7668 4563
mp 3881 7669 988
mp 7659 7660 7670
* 226 690
s 7672
* 7673 5
s 6865
= 7674 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
* 223 17
* 223 3979
* 7683 7684
+ 7685 5
* 3980 7686
= 7687 7641
imp 7688 89
all 7689
imp 7690 89
* 246 5
* 246 1422
* 7692 7693
+ 7694 1
spec 7680 7695 988
* 1423 7695
* 800 7694
s 7698
= 7697 7699
spec 7689 7694 988
= 7687 1
* 1423 7694
+ 7703 7649
* 3980 7685
+ 7705 7640
= 7706 1
+ 7703 7652
* 3979 3979
* 3979 7709
s 7710
+ 7705 7711
= 7712 1
* 587 7694
s 7714
+ 7703 7715
* 881 7685
s 7717
+ 7705 7718
= 7719 1
+ 1423 587
* 7721 7694
s 7722
+ 3980 881
* 7724 7685
s 7725
* 1 7685
s 7727
= 7726 7728
= 1 1236
= 1236 1
+ 246 168
* 7732 586
s 7733
+ 223 246
* 7735 593
s 7736
= 7737 1
+ 1422 587
s 7739
= 1 7724
+ 3980 1
+ 3979 1
s 7743
= 7742 7744
spec 11 1422 988
spec 7745 587 7746
refl 7721
law 7748
subst 7741 7721 7740 7747 7749
= 7737 193
* 7735 1
+ 234 251
= 7752 7753
+ 226 5
* 7755 1
* 226 1
+ 7757 59
= 7756 7758
all 7759
spec 80 246 988
spec 7760 168 7761
spec 7754 586 7762
refl 7734
law 7764
subst 7751 7733 7739 7763 7765
subst 7738 7740 7721 7750 7766
* 1 593
s 7768
= 1236 7769
+ 246 17
s 7771
= 1 7735
addS 246 17
law 7774
refl 7732
law 7776
subst 7773 7732 7772 7775 7777
= 226 193
+ 223 112
= 1 7780
refl 7771
law 7782
subst 7781 7771 127 988 7783
refl 223
law 7785
subst 7779 127 7771 7784 7786
subst 5163 7772 7732 7778 7787
refl 800
law 7789
subst 7770 223 7732 7788 7790
subst 7731 7734 7721 7767 7791
subst 7730 800 7721 7792 7790
refl 7723
law 7794
subst 7729 7721 800 7793 7795
+ 7703 7714
s 7797
+ 7705 7717
s 7799
= 7800 193
= 1 7725
* 7724 1
* 3980 1
* 881 1
+ 7804 7805
= 7803 7806
+ 7673 5
* 7808 1
* 7673 1
+ 7810 59
= 7809 7811
all 7812
spec 80 1423 988
spec 7813 587 7814
spec 7807 7694 7815
refl 7722
law 7817
subst 7802 7722 7797 7816 7818
refl 7798
law 7820
subst 7801 7797 7722 7819 7821
addS 7703 7714
law 7823
subst 7720 7798 7723 7822 7824
subst 7720 7723 7699 7796 7825
+ 7705 193
= 7712 7827
= 1 7717
= 7717 1
* 168 7692
* 586 7693
* 7831 7832
* 593 7684
* 1 7834
= 7835 7710
* 246 7683
= 1 7837
= 7837 1
* 168 5
* 246 7840
* 246 17
* 223 7842
= 7843 234
refl 7841
law 7845
subst 7844 7840 586 988 7846
+ 7337 5621
+ 5645 7848
+ 5 7849
= 1 7843
= 7843 1
+ 5 5645
* 1586 7853
* 5133 5628
= 7855 1
+ 7853 7848
+ 5628 1
+ 17 7029
= 7858 7859
spec 4891 5645 4892
spec 7860 7848 7861
* 51 7853
* 112 7853
+ 7863 7864
* 51 5628
* 127 5628
+ 7866 7867
= 7868 1
+ 7853 7864
+ 5628 7867
= 7871 7858
= 7867 1
+ 5621 7337
+ 1 5646
= 6997 7875
spec 15 5621 988
spec 7876 7337 7877
* 112 5645
+ 148 7879
* 127 5623
+ 146 7881
= 7882 1
+ 5621 7879
+ 5646 7881
= 7885 6997
= 7881 1
* 5 442
* 17 5616
= 7889 70
refl 7888
law 7891
subst 7890 442 5623 6023 7892
* 5621 17
* 5646 1
* 17 5492
= 7895 7896
spec 7065 112 7066
spec 7897 17 7898
* 148 17
* 146 112
= 7901 6118
refl 7900
law 7903
subst 7902 148 5621 6359 7904
= 1 7901
* 146 1
* 127 70
= 7907 7908
spec 6334 5 6335
spec 7909 17 7910
subst 7906 7900 7879 7911 7904
subst 7887 7900 7894 7905 7912
subst 7887 7894 7888 7899 7913
subst 7887 7888 7337 7893 7914
refl 7884
law 7916
subst 7886 7879 7337 7915 7917
+ 1 7881
= 7882 7919
refl 7880
law 7921
subst 7920 148 5621 6359 7922
subst 7883 7884 7874 7918 7923
* 127 25
+ 146 5492
= 7925 7926
* 225 8
+ 5494 5148
= 7928 7929
all 7930
spec 74 112 988
spec 7931 5 7932
spec 7927 5645 7933
subst 7873 7880 7874 7924 7934
subst 7873 7874 7848 7878 7935
refl 7870
law 7937
subst 7872 7864 7848 7936 7938
+ 1 7867
= 7868 7940
= 7866 1
* 51 5645
+ 5454 7943
+ 845 6405
= 7945 1
+ 5 7943
+ 17 6405
= 7948 25
spec 56 5645 988
refl 7947
law 7951
subst 7949 7943 5645 7950 7952
+ 1 6405
= 7945 7954
refl 7944
law 7956
subst 7955 5454 5 6419 7957
subst 7946 7947 7853 7953 7958
spec 6426 5645 6432
subst 7942 7944 7853 7959 7960
refl 7865
law 7962
subst 7941 7863 7853 7961 7963
subst 7869 7870 7857 7939 7964
spec 6527 7853 6528
subst 7856 7865 7857 7965 7966
subst 7856 7857 7850 7862 7967
* 1586 7840
* 5133 7842
= 7970 6525
= 7842 1
* 7561 5
* 1586 17
= 7974 1
+ 5454 69
+ 845 442
= 7977 1
+ 5 69
+ 17 442
= 7980 25
refl 7979
law 7982
subst 7981 69 5645 7238 7983
= 7977 7362
refl 7976
law 7986
subst 7985 5454 5 6419 7987
subst 7978 7979 7853 7984 7988
= 6506 6509
spec 5155 17 5156
spec 7990 5 7991
subst 7975 7976 7853 7989 7992
= 7842 6965
= 246 1
spec 3509 51 3510
= 1 1583
= 1583 1
= 1595 193
add0 17
law 8000
refl 7585
law 8002
subst 7999 7584 17 8001 8003
addS 17 0
law 8005
subst 7998 7585 168 8004 8006
refl 7579
law 8008
subst 7997 7579 168 8007 8009
subst 7995 7579 7561 7996 8010
refl 7840
law 8012
subst 7994 168 7561 8011 8013
subst 7972 7973 7853 7993 8014
refl 7969
law 8016
subst 7971 7840 7853 8015 8017
* 1 7842
= 7843 8019
subst 8020 246 1586 1610 7846
subst 7852 7969 7854 8018 8021
subst 7852 7854 7850 7968 8022
subst 7851 7841 7850 8023 7846
+ 5 5621
* 7561 8025
+ 17 5646
* 1586 8027
= 8028 1
+ 5645 7337
+ 8025 8030
+ 5623 7436
+ 8027 8032
= 8033 1
+ 5621 8030
+ 5 8035
+ 5646 8032
+ 17 8037
= 8038 25
= 8037 1
+ 5645 7874
+ 5646 7436
+ 5623 8042
= 8043 7029
refl 8041
law 8045
subst 8044 7874 7848 7878 8046
+ 5646 7029
+ 5623 6997
= 8048 8049
+ 5761 8
+ 5761 1
+ 5 8052
= 8051 8053
all 8054
spec 34 5621 988
spec 8055 5645 8056
spec 8050 7337 8057
subst 8040 8041 7849 8047 8058
refl 8036
law 8060
subst 8039 8035 7849 8059 8061
+ 8027 1
+ 17 6997
= 8063 8064
spec 4891 5621 4892
spec 8065 8030 8066
subst 8034 8036 7850 8062 8067
* 51 8025
* 17 8025
+ 8069 8070
* 51 8027
* 112 8027
+ 8072 8073
= 8074 1
+ 8025 8070
+ 8027 8073
= 8077 8063
= 8073 1
+ 69 7472
* 112 5646
+ 442 8081
= 8082 1
+ 5645 7472
+ 5623 8081
= 8085 7029
= 8081 1
* 5645 112
spec 7103 112 7104
* 442 127
= 8090 5484
refl 7482
law 8092
subst 8091 69 5645 7238 8093
= 1 8090
spec 7380 112 7381
subst 8095 7482 7472 8096 8093
subst 8087 7482 8088 8094 8097
subst 8087 8088 7337 8089 8098
refl 8084
law 8100
subst 8086 7472 7337 8099 8101
+ 1 8081
= 8082 8103
refl 8080
law 8105
subst 8104 69 5645 7238 8106
subst 8083 8084 8030 8102 8107
* 112 25
+ 442 363
= 8109 8110
spec 5848 5 5849
spec 8111 5621 8112
subst 8079 8080 8030 8108 8113
refl 8076
law 8115
subst 8078 8070 8030 8114 8116
+ 1 8073
= 8074 8118
= 8072 1
+ 5454 7140
* 51 5646
+ 845 8122
= 8123 1
+ 5 7140
+ 17 8122
= 8126 25
spec 56 5621 988
refl 8125
law 8129
subst 8127 7140 5621 8128 8130
+ 1 8122
= 8123 8132
refl 8121
law 8134
subst 8133 5454 5 6419 8135
subst 8124 8125 8025 8131 8136
spec 6426 5621 6432
subst 8120 8121 8025 8137 8138
refl 8071
law 8140
subst 8119 8069 8025 8139 8141
subst 8075 8076 8031 8117 8142
spec 7990 8025 7991
subst 8029 8071 8031 8143 8144
subst 8029 8031 7850 8068 8145
* 7561 7692
* 1586 7683
= 8148 6506
= 7683 1
* 1586 5
* 5133 17
= 8152 1
+ 5454 148
+ 845 146
= 8155 1
+ 5 148
+ 17 146
= 8158 25
refl 8157
law 8160
subst 8159 148 5621 6359 8161
+ 1 146
= 8155 8163
refl 8154
law 8165
subst 8164 5454 5 6419 8166
subst 8156 8157 8025 8162 8167
spec 6527 5 6528
subst 8153 8154 8025 8168 8169
= 7683 6965
refl 7692
law 8172
subst 8171 246 1586 1610 8173
subst 8150 8151 8025 8170 8174
refl 8147
law 8176
subst 8149 7692 8025 8175 8177
* 1 7683
= 7837 8179
refl 7831
law 8181
subst 8180 168 7561 8011 8182
subst 7839 8147 8026 8178 8183
subst 7839 8026 7850 8146 8184
subst 7839 7850 7841 8024 8185
subst 7839 7841 1422 7847 8186
subst 7838 7831 1422 8187 8182
* 3979 1
= 8189 7710
= 1 7834
= 7834 1
* 586 246
* 8193 1422
* 593 223
* 8195 3979
* 1 3979
= 8196 8197
* 593 1
= 8199 7768
spec 66 586 988
spec 8200 246 8201
refl 8194
law 8203
subst 8198 8193 1422 8202 8204
= 1 8196
* 8195 1
* 593 234
= 8207 8208
* 690 5
* 8210 1
* 690 59
= 8211 8212
all 8213
spec 86 586 988
spec 8214 246 8215
spec 8209 1422 8216
subst 8206 8194 7832 8217 8204
subst 8192 8194 7650 8205 8218
refl 7832
law 8220
subst 8191 7832 7650 8219 8221
refl 7651
law 8223
subst 8190 7650 7832 8222 8224
subst 7836 1422 7831 8188 8225
* 7683 1
* 881 8227
* 7837 8199
= 8228 8229
* 784 59
* 690 1
* 231 8232
= 8231 8233
all 8234
* 226 17
* 8236 59
* 3207 70
= 8237 8238
all 8239
all 8240
spec 448 168 988
spec 8241 586 8242
spec 8235 7692 8243
spec 8230 7693 8244
subst 7830 7833 7651 8226 8245
refl 7714
law 8247
subst 7829 7714 7651 8246 8248
refl 7708
law 8250
subst 7828 7651 7714 8249 8251
subst 7713 7716 7699 7826 8252
+ 7705 1
= 7706 8254
refl 7704
law 8256
subst 8255 7649 7652 988 8257
subst 7707 7708 7699 8253 8258
+ 7685 1
* 3980 8260
+ 7705 7804
= 8261 8262
* 7673 8
+ 7674 7810
= 8264 8265
all 8266
spec 74 1423 988
spec 8267 7694 8268
spec 8263 1 8269
subst 7702 7704 7699 8259 8270
mp 7700 7701 8271
intro 8272
mp 7691 7696 8273
intro 8274
mp 7682 988 8275
intro 8276
gen 8277
mp 7655 7671 8278
intro 8279
dne 8280
mp 7648 988 8281
intro 8282
gen 8283
mp 7540 7639 8284
intro 8285
dne 8286
mp 7537 988 8287
intro 8288
gen 8289
mp 218 988 8290
intro 8291
dne 8292
intro 8293
intro 8294
intro 8295
intro 8296
gen 8297
gen 8298
gen 8299
gen 8300
mp 490 7527 8301
intro 8302
* 5616 69
= 8304 1
* 112 83
* 112 69
* 127 8307
= 8308 1
* 112 5950
* 146 148
= 1 8311
spec 7909 70 7910
refl 444
law 8314
subst 8312 444 8310 8313 8315
= 8308 5492
= 8307 1
* 17 148
= 1 8319
= 8319 1
= 8319 70
refl 5950
law 8323
subst 8322 70 6965 7089 8324
subst 8321 7470 7333 7491 8325
subst 8320 5950 7333 8326 8324
* 17 64
= 7879 1
* 1 69
= 7888 59
refl 8330
law 8332
subst 8331 69 5645 7238 8333
* 6965 5
spec 7081 5 7082
* 70 5
= 7900 6965
refl 8337
law 8339
subst 8338 70 6965 7089 8340
= 1 7900
spec 7064 5 7094
subst 8342 8337 8328 8343 8340
subst 8329 8337 8335 8341 8344
subst 8329 8335 8330 8336 8345
subst 8329 8330 7333 8334 8346
= 8307 363
refl 83
law 8349
subst 8348 59 64 7057 8350
subst 8318 8328 7333 8347 8351
subst 8318 7333 5950 8327 8352
refl 8306
law 8354
subst 8317 83 5950 8353 8355
subst 8309 8310 444 8316 8356
spec 6333 59 6336
subst 8305 8306 444 8357 8358
gen 8359
gen 8360
gen 8361
gen 8362
mp 449 8303 8363
intro 8364
spec 431 1 988
mp 354 8366 988
* 168 1
* 17 6962
s 8369
= 8368 8370
imp 8371 89
all 8372
imp 8373 89
s 59
* 6 8375
= 8376 435
spec 8372 8375 988
s 64
* 193 8379
* 1 1
* 1 8381
s 8382
= 8380 8383
subst 2495 5 193 988 4101
s 6
* 6 5
s 8387
* 8386 8388
= 8389 1
+ 8381 8382
+ 8381 8391
+ 8381 8392
+ 1 8393
+ 1 8394
+ 1 8395
+ 51 8396
+ 51 8397
* 193 193
* 193 8399
s 8400
* 6 6
* 6 8402
s 8403
= 1 8404
= 8404 1
+ 8397 51
+ 433 434
+ 433 8408
+ 433 8409
+ 5 8410
+ 5 8411
+ 5 8412
+ 51 8413
+ 8414 51
= 8415 1
+ 8396 51
+ 51 8417
+ 8413 51
+ 51 8419
= 8420 341
= 8419 1
+ 51 8395
+ 1 8423
spec 6462 8395 6464
+ 8395 51
+ 1 8426
+ 8412 51
+ 5 8428
= 8429 8
= 8428 1
+ 51 8394
+ 1 8432
spec 6462 8394 6464
+ 8394 51
+ 1 8435
+ 8411 51
+ 5 8437
= 8438 8
= 8437 1
+ 51 8393
+ 1 8441
spec 6462 8393 6464
+ 8393 51
+ 1 8444
+ 8410 51
+ 5 8446
= 8447 8
= 8446 1
+ 51 8392
+ 8381 8450
+ 433 341
+ 433 1
+ 51 8453
= 8452 8454
+ 6962 8
+ 6962 1
+ 5 8457
= 8456 8458
all 8459
spec 34 8381 988
spec 8460 51 8461
spec 8455 8392 8462
+ 8392 51
+ 8381 8464
+ 8409 51
+ 433 8466
= 8467 8453
= 8466 1
+ 51 8391
+ 8381 8470
spec 8455 8391 8462
+ 8391 51
+ 8381 8473
+ 8408 51
+ 433 8475
= 8476 8453
= 8475 1
+ 51 8382
+ 8381 8479
spec 8455 8382 8462
+ 8382 51
+ 8381 8482
+ 434 51
+ 433 8484
= 8485 8453
+ 434 1
+ 1 434
= 8487 8488
spec 15 8382 988
spec 8489 51 8490
refl 8483
law 8492
subst 8486 8482 8479 8491 8493
+ 8408 1
+ 433 8487
= 8495 8496
+ 6962 5
+ 8498 1
= 8499 8456
all 8500
spec 23 8381 988
spec 8501 8382 8502
spec 8497 51 8503
subst 8478 8483 8480 8494 8504
subst 8478 8480 8470 8481 8505
refl 8474
law 8507
subst 8477 8473 8470 8506 8508
+ 8409 1
+ 433 8495
= 8510 8511
spec 8501 8391 8502
spec 8512 51 8513
subst 8469 8474 8471 8509 8514
subst 8469 8471 8450 8472 8515
refl 8465
law 8517
subst 8468 8464 8450 8516 8518
+ 8410 1
+ 433 8510
= 8520 8521
spec 8501 8392 8502
spec 8522 51 8523
subst 8449 8465 8451 8519 8524
subst 8449 8451 8441 8463 8525
refl 8445
law 8527
subst 8448 8444 8441 8526 8528
+ 8411 1
+ 5 8520
= 8530 8531
spec 22 8393 4934
spec 8532 51 8533
subst 8440 8445 8442 8529 8534
subst 8440 8442 8432 8443 8535
refl 8436
law 8537
subst 8439 8435 8432 8536 8538
+ 8412 1
+ 5 8530
= 8540 8541
spec 22 8394 4934
spec 8542 51 8543
subst 8431 8436 8433 8539 8544
subst 8431 8433 8423 8434 8545
refl 8427
law 8547
subst 8430 8426 8423 8546 8548
+ 8413 1
+ 5 8540
= 8550 8551
spec 22 8395 4934
spec 8552 51 8553
subst 8422 8427 8424 8549 8554
subst 8422 8424 8397 8425 8555
refl 8418
law 8557
subst 8421 8417 8397 8556 8558
+ 8414 1
+ 51 8550
= 8560 8561
spec 7012 8396 7013
spec 8562 51 8563
subst 8416 8418 8398 8559 8564
s 8397
= 1 8415
+ 8397 0
s 8568
+ 8414 0
s 8570
= 8571 193
add0 8397
law 8573
refl 8569
law 8575
subst 8572 8568 8397 8574 8576
addS 8397 0
law 8578
subst 8416 8569 8566 8577 8579
refl 8407
law 8581
subst 8567 8407 8566 8580 8582
= 8404 193
= 8403 1
+ 1 8381
+ 1 8586
+ 51 8587
* 341 8588
+ 5 433
+ 5 8590
+ 51 8591
* 5151 8592
= 8593 1
+ 1 8392
+ 8588 8595
+ 5 8409
+ 8592 8597
= 8598 1
+ 8587 8595
+ 51 8600
+ 8591 8597
+ 51 8602
= 8603 341
= 8602 1
+ 8586 8595
+ 1 8606
+ 8590 8597
+ 5 8608
= 8609 8
= 8608 1
+ 8381 8595
+ 1 8612
+ 433 8597
+ 5 8614
= 8615 8
+ 433 8
+ 5 8453
= 8617 8618
spec 8460 1 8461
spec 8619 8392 8620
refl 8613
law 8622
subst 8616 8612 8394 8621 8623
+ 8590 1
= 8625 8618
spec 22 8381 4934
spec 8626 8595 8627
subst 8611 8613 8395 8624 8628
refl 8607
law 8630
subst 8610 8606 8395 8629 8631
+ 8591 1
+ 5 8625
= 8633 8634
spec 22 8586 4934
spec 8635 8595 8636
subst 8605 8607 8396 8632 8637
refl 8601
law 8639
subst 8604 8600 8396 8638 8640
+ 8592 1
+ 51 8633
= 8642 8643
spec 7012 8587 7013
spec 8644 8595 8645
subst 8599 8601 8397 8641 8646
* 51 8588
* 1 8588
+ 8648 8649
* 51 8592
* 5 8592
+ 8651 8652
= 8653 1
+ 8588 8649
+ 8592 8652
= 8656 8642
= 8652 1
* 1 8587
+ 52 8659
* 5 8591
+ 4984 8661
= 8662 1
+ 1 8659
+ 5 8661
= 8665 8
= 8661 1
* 1 8586
+ 8381 8668
* 5 8590
+ 433 8670
= 8671 8453
* 5 8
+ 433 59
= 8673 8674
spec 73 1 5038
spec 8675 8381 8676
refl 8669
law 8678
subst 8672 8668 8391 8677 8679
spec 8675 8586 8676
subst 8667 8669 8392 8680 8681
refl 8664
law 8683
subst 8666 8659 8392 8682 8684
+ 1 8661
= 8662 8686
refl 8660
law 8688
subst 8687 52 1 5046 8689
subst 8663 8664 8595 8685 8690
spec 5053 8587 5054
subst 8658 8660 8595 8691 8692
refl 8655
law 8694
subst 8657 8649 8595 8693 8695
+ 1 8652
= 8653 8697
= 8651 1
* 51 8587
+ 7137 8700
* 51 8591
+ 7137 8702
= 8703 1
+ 51 8700
+ 51 8702
= 8706 341
= 8702 1
* 51 8586
+ 55 8709
* 51 8590
+ 5454 8711
= 8712 1
+ 1 8709
+ 5 8711
= 8715 8
= 8711 1
* 51 8381
+ 55 8718
* 51 433
+ 5454 8720
= 8721 1
+ 1 8718
+ 5 8720
= 8724 8
spec 56 8381 988
refl 8723
law 8727
subst 8725 8718 8381 8726 8728
+ 1 8720
= 8721 8730
refl 8719
law 8732
subst 8731 55 1 5551 8733
subst 8722 8723 8586 8729 8734
spec 6430 1 6431
spec 6429 8381 8736
subst 8717 8719 8586 8735 8737
refl 8714
law 8739
subst 8716 8709 8586 8738 8740
+ 1 8711
= 8712 8742
refl 8710
law 8744
subst 8743 55 1 5551 8745
subst 8713 8714 8587 8741 8746
spec 6429 8586 8736
subst 8708 8710 8587 8747 8748
refl 8705
law 8750
subst 8707 8700 8587 8749 8751
+ 1 8702
= 8703 8753
refl 8701
law 8755
subst 8754 7137 51 7152 8756
subst 8704 8705 8588 8752 8757
spec 7159 8587 7160
subst 8699 8701 8588 8758 8759
refl 8650
law 8761
subst 8698 8648 8588 8760 8762
subst 8654 8655 8596 8696 8763
spec 5155 1 5156
spec 5154 8588 8765
subst 8594 8650 8596 8764 8766
subst 8594 8596 8397 8647 8767
* 341 8399
* 5151 8402
= 8770 5152
= 8402 1
* 341 341
* 5151 5151
= 8774 1
+ 341 8586
spec 7011 8586 7605
* 1 341
+ 7157 8778
* 51 5151
* 5 5151
+ 8780 8781
= 8782 1
+ 341 8778
+ 5151 8781
= 8785 7010
= 8781 1
+ 52 8381
+ 4984 433
+ 1 433
= 8789 8790
refl 8788
law 8792
subst 8791 52 1 5046 8793
spec 5053 1 5054
subst 8787 8788 8586 8794 8795
refl 8784
law 8797
subst 8786 8778 8586 8796 8798
+ 1 8781
= 8782 8800
= 8780 1
+ 7137 5454
= 8803 1
+ 51 55
+ 51 5454
= 8806 341
refl 8805
law 8808
subst 8807 55 1 5551 8809
+ 1 5454
= 8803 8811
refl 7158
law 8813
subst 8812 7137 51 7152 8814
subst 8804 8805 341 8810 8815
spec 7159 1 7160
subst 8802 7158 341 8816 8817
refl 8779
law 8819
subst 8801 7157 341 8818 8820
subst 8783 8784 8776 8799 8821
spec 5154 341 8765
subst 8775 8779 8776 8822 8823
subst 8775 8776 8588 8777 8824
* 341 193
* 5151 6
= 8827 5152
refl 8826
law 8829
subst 8828 193 341 7628 8830
* 1 6
= 8402 8832
refl 8399
law 8834
subst 8833 193 341 7628 8835
subst 8772 8826 8773 8831 8836
subst 8772 8773 8588 8825 8837
refl 8769
law 8839
subst 8771 8399 8588 8838 8840
* 1 8402
= 8403 8842
refl 8400
law 8844
subst 8843 193 341 7628 8845
subst 8585 8769 8589 8841 8846
subst 8585 8589 8397 8768 8847
refl 8401
law 8849
subst 8584 8400 8397 8848 8850
subst 8406 8566 8407 8583 8851
subst 8406 8407 8398 8565 8852
subst 8405 8401 8398 8853 8850
+ 51 341
+ 51 8586
* 8855 8856
+ 51 5151
+ 51 8590
* 8858 8859
= 8860 1
+ 1 8595
+ 51 8862
+ 8856 8863
+ 5 8597
+ 51 8865
+ 8859 8866
= 8867 1
+ 8586 8863
+ 51 8869
+ 8590 8866
+ 51 8871
= 8872 341
= 8871 1
+ 8381 8863
+ 1 8875
+ 433 8866
+ 5 8877
= 8878 8
= 8877 1
+ 8381 8862
+ 51 8881
+ 433 8865
+ 51 8883
= 8884 341
= 8883 1
spec 8619 8595 8620
subst 8886 8613 8395 8624 8887
refl 8882
law 8889
subst 8885 8881 8395 8888 8890
spec 8455 8862 8462
subst 8880 8882 8423 8891 8892
refl 8876
law 8894
subst 8879 8875 8423 8893 8895
spec 8626 8863 8627
subst 8874 8876 8424 8896 8897
subst 8874 8424 8397 8425 8898
refl 8870
law 8900
subst 8873 8869 8397 8899 8901
+ 8859 1
+ 51 8625
= 8903 8904
spec 7012 8586 7013
spec 8905 8863 8906
subst 8868 8870 8398 8902 8907
* 51 8856
* 341 8856
+ 8909 8910
* 51 8859
* 5151 8859
+ 8912 8913
= 8914 1
+ 8856 8910
+ 8859 8913
= 8917 8903
= 8913 1
+ 1 8391
+ 8856 8920
+ 5 8408
+ 8859 8922
= 8923 1
+ 8586 8920
+ 51 8925
+ 8590 8922
+ 51 8927
= 8928 341
= 8927 1
+ 8381 8920
+ 1 8931
+ 433 8922
+ 5 8933
= 8934 8
spec 8619 8391 8620
refl 8932
law 8937
subst 8935 8931 8595 8936 8938
spec 8626 8920 8627
subst 8930 8932 8862 8939 8940
refl 8926
law 8942
subst 8929 8925 8862 8941 8943
spec 8905 8920 8906
subst 8924 8926 8863 8944 8945
* 1 8856
+ 8909 8947
* 5 8859
+ 8912 8949
= 8950 1
+ 8856 8947
+ 8859 8949
= 8953 8903
= 8949 1
+ 52 8668
+ 4984 8670
= 8957 1
+ 1 8668
+ 5 8670
= 8960 8
refl 8959
law 8962
subst 8961 8668 8391 8677 8963
+ 1 8670
= 8957 8965
refl 8956
law 8967
subst 8966 52 1 5046 8968
subst 8958 8959 8920 8964 8969
spec 5053 8586 5054
subst 8955 8956 8920 8970 8971
refl 8952
law 8973
subst 8954 8947 8920 8972 8974
+ 1 8949
= 8950 8976
= 8912 1
+ 7137 8709
+ 7137 8711
= 8980 1
+ 51 8709
+ 51 8711
= 8983 341
refl 8982
law 8985
subst 8984 8709 8586 8738 8986
= 8980 8742
refl 8979
law 8989
subst 8988 7137 51 7152 8990
subst 8981 8982 8856 8987 8991
spec 7159 8586 7160
subst 8978 8979 8856 8992 8993
refl 8948
law 8995
subst 8977 8909 8856 8994 8996
subst 8951 8952 8921 8975 8997
spec 5154 8856 8765
subst 8919 8948 8921 8998 8999
subst 8919 8921 8863 8946 9000
refl 8916
law 9002
subst 8918 8910 8863 9001 9003
+ 1 8913
= 8914 9005
refl 8911
law 9007
subst 9006 8909 8856 8994 9008
subst 8915 8916 8864 9004 9009
* 8858 1
+ 55 5152
= 9011 9012
spec 5155 341 5156
spec 9013 8856 9014
subst 8861 8911 8864 9010 9015
subst 8861 8864 8398 8908 9016
* 193 1
s 9018
* 8855 9019
* 8858 8388
= 9021 9011
= 8388 1
+ 8586 51
+ 8590 51
= 9025 1
+ 51 8381
+ 1 9027
spec 6462 8381 6464
+ 8381 51
+ 1 9030
+ 433 51
+ 5 9032
= 9033 8
= 8453 8790
spec 15 8381 988
spec 9035 51 9036
refl 9031
law 9038
subst 9034 9030 9027 9037 9039
spec 8626 51 8627
subst 9026 9031 9028 9040 9041
subst 9026 9028 8856 9029 9042
s 8586
= 1 9025
+ 8586 0
s 9046
+ 8590 0
s 9048
= 9049 193
add0 8586
law 9051
refl 9047
law 9053
subst 9050 9046 8586 9052 9054
addS 8586 0
law 9056
subst 9026 9047 9044 9055 9057
refl 9024
law 9059
subst 9045 9024 9044 9058 9060
= 8388 193
= 8387 1
* 341 1
* 5151 5
= 9065 1
+ 55 8381
+ 5454 433
= 9068 8790
refl 9067
law 9070
subst 9069 55 1 5551 9071
spec 5154 1 8765
subst 9066 9067 8586 9072 9073
= 8387 64
refl 9018
law 9076
subst 9075 193 341 7628 9077
subst 9063 9064 8586 9074 9078
refl 9019
law 9080
subst 9062 9018 8586 9079 9081
subst 9023 9044 9024 9061 9082
subst 9023 9024 8856 9043 9083
refl 9020
law 9085
subst 9022 9019 8856 9084 9086
* 1 8388
= 8389 9088
s 193
= 8386 1
+ 341 51
+ 5151 51
= 9093 1
+ 51 7609
+ 51 7577
= 9096 341
refl 9095
law 9098
subst 9097 7609 341 7611 9099
spec 7011 51 7605
subst 9094 9095 8855 9100 9101
s 341
= 1 9093
+ 341 0
s 9105
+ 5151 0
s 9107
= 9108 193
add0 341
law 9110
refl 9106
law 9112
subst 9109 9105 341 9111 9113
addS 341 0
law 9115
subst 9094 9106 9103 9114 9116
refl 9092
law 9118
subst 9104 9092 9103 9117 9119
= 8386 193
refl 9090
law 9122
subst 9121 193 341 7628 9123
subst 9091 9103 9092 9120 9124
subst 9091 9092 8855 9102 9125
* 9090 9019
refl 9127
law 9128
subst 9089 9090 8855 9126 9129
subst 8390 9020 8857 9087 9130
subst 8390 8857 8398 9017 9131
subst 8390 8398 8401 8854 9132
subst 8384 193 5 8385 9133
mp 8377 8378 9134
intro 9135
mp 8374 988 9136
intro 9137
gen 9138
mp 196 8367 9139
intro 9140
dne 9141
intro 9142
gen 9143
mp 441 8365 9144
intro 9145
spec 198 1 988
= 0 1
imp 9148 89
imp 354 9149
spec 189 0 988
spec 9150 1 9151
mp 354 9152 988
subst 6861 1 0 988 6863
mp 9148 9153 9154
intro 9155
mp 192 9147 9156
intro 9157
gen 9158
mp 432 9146 9159
intro 9160
imp 301 89
all 9162
+ 544 5
= 9164 17
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 325 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
* 193 5
spec 418 9175 988
spec 9174 17 9176
imp 333 89
all 9178
imp 9179 89
spec 9178 1 988
= 9164 225
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 325 9186
imp 9187 89
imp 9188 333
* 470 1
+ 9190 5
= 9191 586
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 2476 9196
imp 9197 89
imp 9198 2485
all 9199
= 294 593
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 283 9205
imp 9206 89
= 593 285
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 283 9212
imp 9213 89
imp 9207 9214
all 9215
all 9216
spec 423 112 988
spec 9217 17 9218
spec 9200 5 9219
spec 9189 1 9220
mp 301 9221 988
mp 292 9181 9222
intro 9223
mp 9180 988 9224
intro 9225
gen 9226
mp 9163 9177 9227
intro 9228
dne 9229
gen 9230
gen 9231
gen 9232
mp 430 9161 9233
intro 9234
mp 283 988 988
intro 9236
intro 9237
mp 300 988 9238
intro 9239
dne 9240
mp 283 988 9241
mp 298 988 988
intro 9243
intro 9244
mp 300 988 9245
intro 9246
dne 9247
spec 316 1 988
= 225 1
+ 4425 17
= 9251 42
= 544 313
spec 66 279 988
spec 9253 1 9254
refl 294
law 9256
subst 9252 293 284 9255 9257
= 1 9251
subst 9259 294 127 988 9257
subst 9250 294 285 9258 9260
mp 286 9249 9261
intro 9262
mp 318 988 9263
intro 9264
gen 9265
mp 297 9248 9266
intro 9267
dne 9268
mp 289 9242 9269
intro 9270
intro 9271
gen 9272
gen 9273
gen 9274
gen 9275
mp 424 9235 9276
intro 9277
= 264 168
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 263 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 417 9288
all 9289
= 7 168
imp 9291 89
all 9292
imp 9293 89
+ 8368 5
= 9295 0
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
ind 417
+ 58 0
= 9307 0
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 345 9312
imp 9313 89
spec 9303 0 988
mp 345 988 7542
* 193 0
+ 9317 0
= 9318 0
spec 9309 0 988
* 6 0
+ 9321 0
= 9322 1
mul0 193
law 9324
add0 9317
law 9326
subst 9323 9317 0 9325 9327
mp 9319 9320 9328
intro 9329
mp 9311 9316 9330
intro 9331
mp 9314 9315 9332
intro 9333
mp 9305 9306 9334
+ 234 5
= 9336 246
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 6631 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
mp 411 988 988
intro 9347
intro 9348
mp 413 988 9349
intro 9350
dne 9351
+ 7757 5
= 9353 223
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 6722 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
= 6 246
imp 9364 89
+ 1341 1
= 9366 223
imp 9367 89
all 9368
imp 9369 89
+ 234 168
= 9371 246
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9370 9376
imp 9377 89
spec 9361 6 988
imp 7576 89
+ 758 1
= 9381 5
imp 9382 89
all 9383
imp 9384 89
imp 9380 9385
imp 2884 9386
spec 210 6 988
spec 9387 246 9388
mp 3707 9389 988
mp 9365 9390 988
mp 9370 988 9391
+ 251 6
= 9393 168
spec 9373 1 988
+ 231 168
= 9396 1
s 264
+ 231 17
s 9399
= 9400 193
refl 9398
law 9402
subst 9401 264 17 988 9403
addS 251 5
law 9405
subst 9397 9398 168 9404 9406
mp 9394 9395 9407
intro 9408
mp 9375 9392 9409
intro 9410
mp 9378 9379 9411
intro 9412
mp 9363 988 9413
intro 9414
+ 234 0
= 9416 246
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 4532 9421
imp 9422 89
spec 9361 0 988
spec 345 112 988
mp 4532 988 9425
* 246 193
+ 9427 0
= 9428 168
spec 9418 193 988
* 223 6
+ 9431 0
= 9432 1
+ 251 246
+ 231 223
= 9435 1
+ 64 1
+ 64 168
= 9437 9438
= 1 168
refl 6
law 9441
subst 9440 6 246 988 9442
subst 1587 246 6 9443 1612
+ 58 6
refl 9445
law 9446
subst 9439 6 246 9444 9447
subst 9436 9393 168 9407 9448
mulS 246 1
law 9450
add0 9427
law 9452
subst 9433 9427 9434 9451 9453
subst 9433 9434 168 9449 9454
mp 9429 9430 9455
intro 9456
mp 9420 9426 9457
intro 9458
mp 9423 9424 9459
intro 9460
mp 9363 988 9461
intro 9462
mp 9365 9415 9463
intro 9464
dne 9465
mp 9363 988 9466
intro 9467
gen 9468
mp 410 9352 9469
intro 9470
dne 9471
intro 9472
mp 263 988 988
intro 9474
intro 9475
mp 413 988 9476
intro 9477
dne 9478
mp 263 9473 9479
mp 9346 988 9480
intro 9481
gen 9482
mp 416 988 9483
intro 9484
dne 9485
intro 9486
gen 9487
mp 9290 9335 9488
gen 9489
mp 419 9278 9490
intro 9491
= 8 246
imp 9493 89
all 9494
imp 9495 89
imp 9496 393
imp 354 9497
all 9498
imp 9499 397
imp 9500 89
imp 9501 89
imp 354 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 405 9507
all 9508
imp 1373 393
imp 354 9510
all 9511
imp 9512 200
imp 9513 89
imp 9514 89
imp 354 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
ind 405
= 59 168
imp 9522 89
all 9523
imp 9524 89
imp 1373 9525
imp 354 9526
all 9527
imp 102 89
imp 9528 9529
imp 9530 89
imp 9531 89
imp 345 9532
imp 9533 89
spec 9518 193 988
= 341 0
imp 9536 89
all 9537
imp 9538 89
spec 181 0 988
imp 108 354
imp 350 9541
all 9542
spec 125 51 988
spec 9543 1 9544
spec 9542 0 9545
mp 354 9546 988
mp 1373 9547 988
mp 9539 9540 9548
intro 9549
dne 9550
intro 9551
intro 9552
gen 9553
mp 9528 988 9554
mp 102 9555 4315
intro 9556
mp 9531 9316 9557
intro 9558
mp 9534 9535 9559
intro 9560
mp 9520 9521 9561
= 8 223
imp 9563 89
all 9564
imp 9565 89
imp 9566 393
imp 354 9567
all 9568
imp 635 89
imp 9569 9570
imp 9571 89
imp 9572 89
imp 354 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
* 5 168
= 341 9579
imp 9580 89
all 9581
imp 9582 89
* 17 246
= 59 9584
imp 9585 89
all 9586
imp 9587 89
imp 9496 9588
imp 354 9589
all 9590
= 113 9579
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9591 9596
imp 9597 89
imp 9598 89
imp 9583 9599
imp 9600 89
spec 9576 8832 988
= 341 168
imp 9603 89
all 9604
imp 9605 89
spec 361 1 988
spec 360 6 9607
mp 354 9608 988
spec 345 5 988
mp 9606 9609 9610
mp 9583 988 9611
imp 9440 89
= 70 112
imp 9614 89
all 9615
imp 9616 89
= 70 148
imp 9618 89
all 9619
imp 9620 89
imp 9617 9621
spec 374 1 988
spec 373 5 9623
spec 9622 168 9624
imp 457 505
imp 354 9626
spec 9627 1 988
mp 354 9628 988
spec 376 17 6845
spec 209 168 6843
mp 9496 9631 988
mp 9613 9632 988
mp 263 9630 9633
mp 389 9629 9634
mp 393 9625 9635
mp 9588 988 9636
intro 9637
= 64 9579
spec 9586 5 988
= 6965 9584
subst 6861 1 168 988 6863
* 1 246
= 251 9643
spec 66 168 988
spec 9644 5 9645
subst 9641 168 1 9642 9646
mp 9639 9640 9647
intro 9648
mp 9588 988 9649
intro 9650
mp 9613 9638 9651
intro 9652
dne 9653
intro 9654
intro 9655
gen 9656
mp 9591 988 9657
= 8 9579
imp 9659 89
all 9660
imp 9661 89
spec 3501 1 3502
spec 4486 8832 9663
mp 121 9664 988
spec 384 1 988
spec 383 6 9666
mp 9606 9667 9610
mp 9662 9665 9668
mp 9595 9658 9669
intro 9670
mp 9598 9612 9671
intro 9672
mp 9601 9602 9673
intro 9674
intro 9675
mp 121 988 988
intro 9677
intro 9678
mp 398 988 9679
intro 9680
dne 9681
mp 121 9676 9682
intro 9683
mp 396 988 988
intro 9685
intro 9686
mp 398 988 9687
intro 9688
dne 9689
mp 396 9684 9690
intro 9691
mp 399 988 988
intro 9693
intro 9694
mp 401 988 9695
intro 9696
dne 9697
mp 399 9692 9698
intro 9699
mp 401 988 3664
intro 9701
dne 9702
mp 354 9700 9703
intro 9704
mp 402 9705 988
mp 9578 988 9706
intro 9707
gen 9708
mp 404 988 9709
intro 9710
dne 9711
intro 9712
gen 9713
mp 9509 9562 9714
gen 9715
mp 407 9492 9716
intro 9717
+ 4987 1
= 9719 69
imp 9720 89
all 9721
imp 9722 89
= 25 4987
imp 9724 89
all 9725
imp 9726 89
= 113 5834
imp 9728 89
all 9729
imp 9730 89
+ 5834 1
= 9732 5
imp 9733 89
all 9734
imp 9735 89
imp 9736 121
imp 9731 9737
spec 4487 4984 4488
spec 9738 59 9739
= 5 4984
imp 2643 121
spec 110 5 988
spec 9742 4984 9743
= 1 4987
refl 4984
law 9746
subst 9745 4984 5 5010 9747
mp 9741 9744 9748
mp 9727 9740 9749
= 9732 148
imp 9751 89
all 9752
imp 9753 89
imp 354 9754
imp 6653 9755
= 147 5845
imp 9757 89
all 9758
imp 9759 89
imp 108 9760
imp 2911 9761
all 9762
= 1651 112
imp 9764 89
all 9765
imp 9766 89
* 225 17
+ 9768 1
= 9769 148
imp 9770 89
all 9771
imp 9772 89
imp 108 9773
imp 9767 9774
all 9775
all 9776
spec 157 5 988
spec 9777 5 9778
spec 9763 51 9779
spec 9756 1 9780
mp 3699 9781 3701
mp 354 9782 988
mp 9723 9750 9783
intro 9784
gen 9785
gen 9786
mp 385 9718 9787
intro 9788
+ 7579 1
= 9790 7577
imp 9791 89
all 9792
imp 9793 89
= 5713 18
imp 9795 89
all 9796
imp 9797 89
imp 9798 4484
all 9799
spec 166 5 988
spec 9800 1 9801
spec 164 51 9802
= 169 7577
imp 9804 89
all 9805
imp 9806 89
= 9790 168
imp 9808 89
all 9809
imp 9810 89
+ 1583 1
= 9812 246
imp 9813 89
all 9814
imp 9815 89
= 9812 5
imp 9817 89
all 9818
imp 9819 89
imp 2884 9820
imp 9816 9821
+ 1584 1
= 9823 17
imp 9824 89
all 9825
imp 9826 89
= 9823 5
imp 9828 89
all 9829
imp 9830 89
imp 108 9831
imp 9827 9832
all 9833
spec 125 7577 988
spec 9834 6 9835
spec 9822 7609 9836
= 7577 6
imp 7581 9820
spec 110 7577 988
spec 9839 6 9840
subst 9440 6 5151 7598 9442
subst 7581 5151 6 9842 7578
mp 9838 9841 9843
mp 9811 9837 9844
= 7 7577
imp 9846 89
all 9847
imp 9848 89
= 665 168
imp 9850 89
all 9851
imp 9852 89
imp 186 2884
imp 9853 9854
spec 3762 193 3763
spec 9855 7609 9856
mp 173 9857 988
= 193 7609
imp 7608 186
spec 110 193 988
spec 9860 7609 9861
subst 7612 7609 341 7611 7626
subst 7608 341 7609 9863 7628
mp 9859 9862 9864
mp 9849 9858 9865
mp 9807 9845 9866
mp 9794 9803 9867
intro 9868
gen 9869
gen 9870
mp 378 9789 9871
intro 9872
= 5492 442
imp 9874 89
all 9875
imp 9876 89
* 112 64
= 9878 69
spec 9875 64 988
* 127 5645
= 9881 1
* 363 5
* 5845 17
= 9884 6965
refl 9883
law 9886
subst 9885 363 17 988 9887
= 1 9884
spec 6334 1 6335
spec 5880 5 9890
subst 9889 9883 9878 9891 9887
subst 9882 9883 69 9888 9892
mp 9879 9880 9893
intro 9894
mp 9877 988 9895
intro 9896
gen 9897
mp 366 988 9898
intro 9899
dne 9900
intro 9901
gen 9902
gen 9903
gen 9904
mp 375 9873 9905
intro 9906
+ 7137 1
= 9908 69
imp 9909 89
all 9910
imp 9911 89
= 341 7137
imp 9913 89
all 9914
imp 9915 89
= 9908 5
imp 9917 89
all 9918
imp 9919 89
imp 9920 354
imp 9916 9921
spec 9543 7137 9544
spec 9922 59 9923
= 51 7137
= 51 1
imp 9926 354
spec 110 51 988
spec 9927 7137 9928
= 1 7137
refl 7137
law 9931
subst 9930 7137 51 7152 9932
mp 9925 9929 9933
mp 9916 9924 9934
= 9908 148
imp 9936 89
all 9937
imp 9938 89
imp 354 9939
imp 567 9940
= 4543 5845
imp 9942 89
all 9943
imp 9944 89
imp 108 9945
imp 453 9946
all 9947
spec 4558 5 4559
spec 9948 51 9949
spec 9941 1 9950
mp 350 9951 988
mp 354 9952 988
mp 9912 9935 9953
intro 9954
intro 9955
gen 9956
gen 9957
mp 362 9907 9958
intro 9959
imp 97 345
spec 175 0 988
spec 9961 1 9962
mp 97 9963 6613
gen 9964
mp 346 9960 9965
intro 9966
+ 544 17
= 9968 225
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 312 9973
imp 9974 89
+ 4584 112
= 9976 586
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 4406 9981
imp 9982 89
= 7 3802
imp 9984 89
all 9985
imp 9986 89
+ 4584 5
= 9988 586
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9987 9993
imp 9994 89
imp 9995 2643
imp 9983 9996
+ 4596 17
= 9998 593
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 3841 10003
imp 10004 89
= 7 3837
imp 10006 89
all 10007
imp 10008 89
+ 4596 5
= 10010 593
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10009 10015
imp 10016 89
imp 10017 104
imp 10005 10018
all 10019
= 252 690
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 250 10025
imp 10026 89
= 264 690
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 263 10032
imp 10033 89
imp 10034 104
imp 10027 10035
all 10036
all 10037
spec 276 127 988
spec 10038 278 10039
spec 10020 5 10040
spec 9997 1 10041
+ 3807 5
= 586 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 9987 10048
imp 10049 89
imp 10050 9995
+ 4618 5
= 10052 593
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 592 10057
imp 10058 89
imp 602 10059
all 10060
= 294 690
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 283 10066
imp 10067 89
imp 2671 10068
all 10069
all 10070
spec 305 127 988
spec 10071 112 10072
spec 10061 17 10073
spec 10051 5 10074
mp 321 10075 988
mp 9975 10042 10076
spec 10051 1 10074
mp 333 10078 988
mp 9188 10077 10079
intro 10080
intro 10081
gen 10082
gen 10083
gen 10084
gen 10085
gen 10086
mp 340 9967 10087
intro 10088
mp 291 988 9238
intro 10090
dne 10091
mp 283 988 10092
spec 9970 1 988
= 9251 1
subst 10095 285 127 4345 9258
mp 295 10094 10096
intro 10097
mp 9972 988 10098
intro 10099
gen 10100
mp 288 4338 10101
intro 10102
dne 10103
mp 298 10093 10104
intro 10105
intro 10106
gen 10107
gen 10108
gen 10109
gen 10110
mp 306 10089 10111
intro 10112
imp 236 89
all 10114
= 112 17
= 232 9399
= 1589 3508
= 127 112
imp 10118 10119
= 5164 13
= 225 5
imp 10121 10122
all 10123
spec 46 112 988
spec 10124 17 10125
spec 10120 231 10126
+ 8236 127
= 10128 1
= 586 1
+ 7757 112
+ 8236 112
= 10131 10132
spec 2645 1 2646
= 665 226
imp 10135 89
all 10136
imp 10137 89
= 224 1142
imp 10139 89
all 10140
imp 10141 89
+ 3207 112
= 10143 586
+ 7757 127
= 10145 586
imp 10146 204
imp 10144 10147
imp 10142 10148
= 1215 1993
imp 10150 89
all 10151
imp 10152 89
+ 3320 127
= 10154 593
* 1142 1
+ 10156 225
= 10157 593
imp 10158 204
imp 10155 10159
imp 10153 10160
all 10161
= 1268 2992
imp 10163 89
all 10164
imp 10165 89
+ 3517 225
= 10167 690
* 1993 1
+ 10169 17
= 10170 690
imp 10171 204
imp 10168 10172
imp 10166 10173
all 10174
all 10175
s 738
= 224 10177
imp 10178 89
all 10179
imp 10180 89
* 2992 5
+ 10182 112
= 10183 738
* 2992 1
+ 10185 17
= 10186 738
imp 10187 204
imp 10184 10188
imp 10181 10189
all 10190
all 10191
all 10192
= 232 745
= 235 745
imp 10195 204
imp 10194 10196
imp 230 10197
all 10198
all 10199
all 10200
all 10201
spec 244 225 988
spec 10202 127 10203
spec 10193 17 10204
spec 10176 112 10205
spec 10162 1 10206
spec 10149 5 10207
mp 10138 10208 988
mp 236 10209 988
mp 233 10210 988
mp 108 10134 10211
= 1215 1142
imp 10213 89
all 10214
imp 10215 89
= 10128 586
= 10131 586
imp 10218 389
imp 10217 10219
imp 10216 10220
= 1268 1993
imp 10222 89
all 10223
imp 10224 89
+ 3320 225
= 10226 593
+ 10156 127
= 10228 593
imp 10229 204
imp 10227 10230
imp 10225 10231
all 10232
= 1994 2992
imp 10234 89
all 10235
imp 10236 89
+ 3517 586
= 10238 690
imp 10239 10172
imp 10237 10240
all 10241
all 10242
spec 10193 112 10204
spec 10243 17 10244
spec 10233 5 10245
spec 10221 1 10246
mp 230 10247 988
mp 233 10248 988
mp 236 10249 988
mp 204 10212 10250
subst 2495 5 1 10251 4101
subst 6861 1 5 10252 6863
refl 9399
law 10254
subst 10133 5 1 10253 10255
= 1 10143
refl 235
law 10258
subst 10257 235 225 988 10259
subst 10130 235 9399 10256 10260
subst 10129 225 9399 10261 988
mp 10117 10127 10262
mp 10116 988 10263
intro 10264
gen 10265
mp 10115 988 10266
intro 10267
dne 10268
mp 37 988 10269
intro 10270
gen 10271
mp 255 988 10272
intro 10273
dne 10274
intro 10275
mp 268 988 988
intro 10277
intro 10278
mp 270 988 10279
intro 10280
dne 10281
mp 268 10276 10282
intro 10283
mp 270 988 9476
intro 10285
dne 10286
mp 263 10284 10287
intro 10288
mp 271 10289 988
intro 10290
mp 256 988 988
intro 10292
intro 10293
mp 258 988 10294
intro 10295
dne 10296
mp 256 10291 10297
intro 10298
mp 250 988 988
intro 10300
intro 10301
mp 258 988 10302
intro 10303
dne 10304
mp 250 10299 10305
intro 10306
mp 259 10307 988
intro 10308
intro 10309
gen 10310
gen 10311
gen 10312
gen 10313
mp 277 10113 10314
intro 10315
s 10128
+ 10317 1
= 10318 10128
imp 10319 89
all 10320
imp 10321 89
spec 181 232 988
+ 10143 1
= 10324 10128
imp 10325 89
all 10326
imp 10327 89
= 10318 10143
imp 10329 89
all 10330
imp 10331 89
* 1142 112
+ 10333 225
s 10334
+ 10335 1
* 1142 17
+ 10337 127
= 10336 10338
imp 10339 89
all 10340
imp 10341 89
+ 10338 1
= 10343 5
imp 10344 89
all 10345
imp 10346 89
= 10336 5
imp 10348 89
all 10349
imp 10350 89
imp 10347 10351
imp 10342 10352
* 1993 127
+ 10354 586
s 10355
+ 10356 1
= 10357 17
imp 10358 89
all 10359
imp 10360 89
= 10357 5
imp 10362 89
all 10363
imp 10364 89
imp 108 10365
imp 10361 10366
all 10367
s 232
spec 125 10369 988
spec 10368 235 10370
spec 10353 232 10371
+ 8236 226
+ 10373 1
= 10374 10143
imp 10375 89
all 10376
imp 10377 89
= 10318 10373
imp 10379 89
all 10380
imp 10381 89
+ 10333 1142
= 10336 10383
imp 10384 89
all 10385
imp 10386 89
+ 10383 1
= 10388 5
imp 10389 89
all 10390
imp 10391 89
imp 10392 10351
imp 10387 10393
spec 10368 9435 10370
spec 10394 235 10395
+ 8236 223
+ 10397 1
= 10398 10373
imp 10399 89
all 10400
imp 10401 89
= 10318 10397
imp 10403 89
all 10404
imp 10405 89
+ 10333 226
= 10336 10407
imp 10408 89
all 10409
imp 10410 89
+ 10407 1
= 10412 5
imp 10413 89
all 10414
imp 10415 89
imp 10416 10351
imp 10411 10417
+ 231 246
spec 10368 10419 10370
spec 10418 9435 10420
= 10369 10419
= 10317 1
imp 10423 10351
spec 110 10369 988
spec 10424 10419 10425
= 1 10397
addS 231 112
law 10428
refl 10419
law 10430
subst 10427 10419 10369 10429 10431
mp 10422 10426 10432
mp 10406 10421 10433
+ 8236 1
= 10435 8236
imp 10436 89
all 10437
imp 10438 89
+ 10333 1
= 10440 10333
imp 10441 89
all 10442
imp 10443 89
+ 10333 5
= 10412 10445
imp 10446 89
all 10447
imp 10448 89
imp 1674 10449
imp 10444 10450
+ 10354 1
= 10452 10354
imp 10453 89
all 10454
imp 10455 89
+ 10354 17
+ 10457 1
+ 10354 5
= 10458 10459
imp 10460 89
all 10461
imp 10462 89
imp 108 10463
imp 10456 10464
all 10465
* 2992 225
+ 10467 1
= 10468 112
imp 10469 89
all 10470
imp 10471 89
+ 10467 17
+ 10473 1
= 10474 135
imp 10475 89
all 10476
imp 10477 89
imp 108 10478
imp 10472 10479
all 10480
all 10481
spec 144 231 988
spec 10482 231 10483
spec 10466 246 10484
spec 10451 223 10485
spec 92 231 988
mp 10439 10486 10487
mp 230 10488 988
mp 10402 10434 10489
mp 10382 10396 10490
+ 3207 1
= 10492 10143
imp 10493 89
all 10494
imp 10495 89
= 10374 3207
imp 10497 89
all 10498
imp 10499 89
= 10388 10337
imp 10501 89
all 10502
imp 10503 89
+ 10337 1
= 10505 5
imp 10506 89
all 10507
imp 10508 89
imp 10509 10392
imp 10504 10510
+ 10354 1993
+ 10512 1
= 10513 17
imp 10514 89
all 10515
imp 10516 89
= 10513 5
imp 10518 89
all 10519
imp 10520 89
imp 108 10521
imp 10517 10522
all 10523
spec 125 9435 988
spec 10524 234 10525
spec 10511 235 10526
* 226 168
+ 10528 1
= 10529 3207
imp 10530 89
all 10531
imp 10532 89
= 10374 10528
imp 10534 89
all 10535
imp 10536 89
* 1142 246
= 10388 10538
imp 10539 89
all 10540
imp 10541 89
+ 10538 1
= 10543 5
imp 10544 89
all 10545
imp 10546 89
imp 10547 10392
imp 10542 10548
spec 10524 9431 10525
spec 10549 234 10550
= 9435 9431
= 10373 1
imp 10553 10392
spec 110 9435 988
spec 10554 9431 10555
= 1 10528
mulS 223 5
law 10558
refl 9431
law 10560
subst 10557 9431 9435 10559 10561
mp 10552 10556 10562
mp 10537 10551 10563
= 1215 226
imp 10565 89
all 10566
imp 10567 89
= 1268 1142
imp 10569 89
all 10570
imp 10571 89
= 10543 3320
imp 10573 89
all 10574
imp 10575 89
imp 2884 10576
imp 10572 10577
= 1994 1993
imp 10579 89
all 10580
imp 10581 89
* 1993 17
+ 10583 1
= 10584 3517
imp 10585 89
all 10586
imp 10587 89
imp 108 10588
imp 10582 10589
all 10590
+ 2992 1
= 10592 112
imp 10593 89
all 10594
imp 10595 89
* 2992 17
+ 10597 1
= 10598 148
imp 10599 89
all 10600
imp 10601 89
imp 108 10602
imp 10596 10603
all 10604
all 10605
spec 157 223 988
spec 10606 223 10607
spec 10591 6 10608
spec 10578 1 10609
spec 92 223 988
mp 10568 10610 10611
mp 186 10612 988
mp 10533 10564 10613
mp 10500 10527 10614
= 235 235
spec 10494 17 988
mp 10616 10617 10259
intro 10618
mp 10496 10615 10619
mp 10378 10491 10620
mp 10332 10372 10621
= 235 232
= 10143 1
imp 10624 10347
spec 110 235 988
spec 10625 232 10626
= 1 10128
refl 232
law 10629
subst 10628 232 225 988 10630
subst 10624 225 232 10631 988
mp 10623 10627 10632
mp 10328 10622 10633
mp 10322 10323 10634
intro 10635
imp 204 89
spec 221 1 988
spec 220 5 10638
mp 10637 10639 988
mp 186 10636 10640
intro 10641
dne 10642
intro 10643
intro 10644
intro 10645
gen 10646
gen 10647
gen 10648
gen 10649
gen 10650
gen 10651
mp 245 10316 10652
intro 10653
imp 6861 89
spec 209 5 6843
imp 397 389
spec 206 5 988
spec 10657 1 10658
mp 200 10659 988
mp 204 10656 10660
spec 9742 1 9743
subst 6861 1 5 988 6863
mp 104 10662 10663
mp 108 988 10664
intro 10665
mp 10655 10661 10666
intro 10667
gen 10668
gen 10669
mp 222 10654 10670
intro 10671
spec 3762 1 3763
spec 6607 5 10673
spec 2886 1 2887
mp 108 10675 988
mp 187 10676 988
mp 186 10674 10677
mp 204 10678 988
mp 3744 3745 10679
intro 10680
dne 10681
intro 10682
intro 10683
gen 10684
gen 10685
mp 215 10672 10686
intro 10687
mp 192 9147 988
= 224 112
imp 10690 89
all 10691
imp 10692 89
spec 10691 1 988
+ 223 5
= 10695 1
= 1 133
refl 135
law 10698
subst 10697 135 17 988 10699
subst 1574 17 135 10700 1576
= 10695 128
+ 51 3508
+ 112 193
+ 127 6
= 1 10705
= 10705 1
+ 112 341
+ 127 5151
= 10709 1
+ 51 113
+ 51 3307
= 10712 341
spec 1590 1 1591
refl 10711
law 10715
subst 10713 113 3508 10714 10716
+ 127 341
+ 51 128
= 10718 10719
spec 5396 51 5397
spec 10720 1 10721
subst 10710 10711 10703 10717 10722
= 10705 128
refl 10704
law 10725
subst 10724 193 341 7628 10726
subst 10707 10708 10703 10723 10727
subst 10706 10704 10703 10728 10726
+ 1586 1
+ 5133 5
= 10731 1
+ 5133 1
= 10733 10719
spec 7012 112 7013
spec 10734 1 10735
subst 10732 10711 10703 10717 10736
= 10695 13
refl 665
law 10739
subst 10738 246 1586 1610 10740
subst 10696 10730 10703 10737 10741
subst 10696 10703 10704 10729 10742
subst 10702 193 5 8385 10743
subst 10696 135 17 10701 10744
mp 6602 10694 10745
intro 10746
mp 10693 988 10747
intro 10748
gen 10749
mp 196 10689 10750
intro 10751
dne 10752
mp 6605 988 10753
intro 10754
= 112 1
= 112 113
= 1 1594
refl 7584
law 10759
subst 10758 7584 17 8001 10760
subst 10757 0 1 9154 10761
subst 10756 25 5 988 10762
mp 37 988 10763
intro 10764
dne 10765
mp 6605 988 10766
intro 10767
mp 192 10755 10768
intro 10769
dne 10770
mp 6605 988 10771
intro 10772
gen 10773
mp 107 988 10774
intro 10775
dne 10776
intro 10777
intro 10778
gen 10779
gen 10780
mp 211 10688 10781
intro 10782
imp 186 89
imp 10784 1360
all 10785
imp 206 10786
all 10787
imp 97 89
imp 10789 1373
all 10790
ind 206
mp 97 988 6613
intro 10793
dne 10794
intro 10795
gen 10796
mp 10791 10792 10797
spec 175 1 988
spec 174 17 10799
imp 9570 457
spec 10801 1 988
= 224 6
imp 10803 89
all 10804
imp 10805 89
imp 635 10806
spec 175 17 988
spec 10807 1 10808
mp 121 10809 988
subst 3759 193 5 8385 10810
mp 6605 988 10811
intro 10812
mp 397 10802 10813
mp 389 10800 10814
subst 9566 193 5 8385 10815
mp 1533 988 10816
intro 10817
gen 10818
mp 196 10689 10819
intro 10820
dne 10821
mp 1360 988 10822
intro 10823
spec 97 6 988
subst 9496 0 1 9154 10825
mp 1360 988 10826
intro 10827
mp 192 10824 10828
intro 10829
dne 10830
intro 10831
gen 10832
intro 10833
gen 10834
mp 10788 10798 10835
mp 207 10783 10836
intro 10837
= 193 0
imp 10839 89
= 6 193
imp 10841 89
all 10842
imp 10843 89
imp 10840 10844
imp 198 10845
all 10846
= 0 0
imp 10848 89
= 0 193
imp 10850 89
all 10851
imp 10852 89
imp 10849 10853
ind 198
refl 0
law 10856
mp 10848 988 10857
intro 10858
dne 10859
intro 10860
mp 10854 10855 10861
= 193 193
spec 10842 1 988
refl 193
law 10865
mp 10863 10864 10866
intro 10867
intro 10868
intro 10869
gen 10870
mp 10847 10862 10871
mp 199 10838 10872
intro 10873
mp 186 10674 988
spec 109 5 1378
subst 2495 5 1 988 4101
mp 6861 10876 10877
mp 204 10875 10878
mp 3744 3745 10879
intro 10880
intro 10881
gen 10882
gen 10883
mp 190 10874 10884
intro 10885
nz 1
law 10887
+ 5 193
= 10889 7582
+ 1 6
= 10891 7614
= 6 0
imp 10892 10893
+ 1 168
= 10895 13
= 168 5
imp 10896 10897
all 10898
spec 46 193 988
spec 10899 0 10900
spec 10894 5 10901
+ 17 6
= 10903 1
= 1 7584
refl 7582
law 10906
subst 10905 7582 5 7588 10907
subst 7560 5 7582 10908 988
+ 17 5151
= 10910 1
+ 17 341
= 10912 7570
spec 5239 51 5240
spec 10913 1 10914
subst 10911 6461 7557 7568 10915
= 10903 25
refl 10889
law 10918
subst 10917 193 341 7628 10919
subst 10904 6460 7557 10916 10920
subst 10904 7557 7 7603 10921
subst 10904 7 7582 10909 10922
mp 10890 10902 10923
mp 10839 10888 10924
mp 89 988 10925
intro 10926
gen 10927
mp 179 988 10928
intro 10929
dne 10930
intro 10931
gen 10932
mp 182 10886 10933
intro 10934
spec 9851 1 988
+ 246 5
= 10937 193
= 1 135
refl 25
law 10940
subst 10939 25 5 988 10941
subst 2495 5 25 10942 4101
= 10937 1
+ 51 42
s 25
s 135
= 1 10947
= 10947 1
+ 42 51
+ 1932 51
= 10951 1
+ 1 7561
spec 6462 17 6464
+ 1 7579
+ 5 1583
= 10956 8
refl 10955
law 10958
subst 10957 7579 7561 7996 10959
+ 1932 1
= 10961 5237
spec 22 17 4934
spec 10962 51 10963
subst 10952 10955 10953 10960 10964
subst 10952 10953 10945 10954 10965
s 42
= 1 10951
+ 42 0
s 10969
+ 1932 0
s 10971
= 10972 193
add0 42
law 10974
refl 10970
law 10976
subst 10973 10969 42 10975 10977
addS 42 0
law 10979
subst 10952 10970 10967 10978 10980
refl 10950
law 10982
subst 10968 10950 10967 10981 10983
= 10947 193
spec 3509 1 3510
refl 10946
law 10987
subst 10985 25 42 10986 10988
subst 10949 10967 10950 10984 10989
subst 10949 10950 10945 10966 10990
subst 10948 10946 10945 10991 10988
+ 1586 5
= 10993 1
+ 51 135
= 10995 341
refl 7570
law 10997
subst 10996 25 42 10986 10998
= 10730 10711
spec 7012 17 7013
spec 11000 1 11001
subst 10994 7570 10945 10999 11002
= 10937 13
refl 169
law 11005
subst 11004 168 7561 8011 11006
subst 10944 7569 10945 11003 11007
subst 10944 10945 10946 10992 11008
subst 10938 25 5 10943 11009
mp 170 10936 11010
intro 11011
mp 9853 988 11012
intro 11013
gen 11014
mp 107 988 11015
intro 11016
dne 11017
intro 11018
gen 11019
gen 11020
mp 176 10935 11021
intro 11022
spec 130 1 988
+ 113 5
= 11025 18
= 5713 113
= 3307 112
imp 11027 11028
= 3177 8
= 3176 5
imp 11030 11031
all 11032
spec 40 113 988
spec 11033 17 11034
spec 11029 5 11035
+ 3307 17
= 11037 1
+ 1 1932
+ 133 5
= 1 11040
= 11040 1
+ 17 127
+ 11043 5
= 11044 1
+ 5 3508
spec 32 112 5255
+ 17 3307
= 11048 25
refl 5237
law 11050
subst 11049 113 3508 10714 11051
+ 11043 1
+ 17 128
= 11053 11054
spec 4891 112 4892
spec 11055 1 11056
subst 11045 5237 11046 11052 11057
subst 11045 11046 11039 11047 11058
= 11040 13
spec 1590 5 1591
refl 159
law 11062
subst 11060 135 1932 11061 11063
subst 11042 10961 11039 11059 11064
subst 11041 159 11039 11065 11063
+ 3508 5
+ 1250 17
= 11068 1
+ 1 135
+ 5 133
= 11071 8
refl 11070
law 11073
subst 11072 135 1932 11061 11074
+ 1250 1
= 11076 5405
spec 22 112 4934
spec 11077 5 11078
subst 11069 11070 11039 11075 11079
= 11037 42
refl 11025
law 11082
subst 11081 113 3508 10714 11083
subst 11038 11067 11039 11080 11084
subst 11038 11039 159 11066 11085
subst 11038 159 18 988 11086
mp 11026 11036 11087
mp 114 11024 11088
intro 11089
mp 132 988 11090
intro 11091
gen 11092
mp 162 988 11093
intro 11094
dne 11095
intro 11096
gen 11097
gen 11098
gen 11099
mp 167 11023 11100
intro 11101
* 225 112
+ 11103 1
= 11104 146
imp 11105 89
all 11106
imp 11107 89
* 586 127
+ 11109 1
= 11110 11103
imp 11111 89
all 11112
imp 11113 89
+ 5621 5492
+ 11103 11115
= 11116 146
spec 11112 11115 988
+ 5646 64
+ 11109 11119
= 11120 6118
= 1 2928
refl 549
law 11123
subst 11122 549 127 988 11124
subst 2895 127 549 11125 2897
* 2928 5
+ 5646 11127
+ 11109 11128
* 2928 1
= 11129 11130
= 1 3307
refl 113
law 11133
subst 11132 113 17 988 11134
subst 1574 17 113 11135 1576
= 11129 1
+ 5621 5761
+ 4815 11138
+ 64 11139
* 549 113
* 2928 3307
= 1 11142
= 11142 1
+ 5 225
* 11145 3508
+ 17 586
* 11147 1250
= 11148 1
+ 64 5621
+ 4815 5761
+ 11150 11151
+ 5645 5646
* 127 586
+ 4834 11154
+ 11153 11155
= 11156 1
+ 5621 11151
+ 64 11158
+ 5646 11155
+ 5645 11160
= 11161 5664
+ 5646 4861
+ 4834 6997
= 11163 11164
spec 8055 4815 8056
spec 11165 5761 11166
refl 11159
law 11168
subst 11162 11158 11139 11167 11169
+ 11153 1
+ 5645 6997
= 11171 11172
spec 5781 5621 5782
spec 11173 11151 11174
subst 11157 11159 11140 11170 11175
* 5 3508
* 225 3508
+ 11177 11178
* 17 1250
* 586 1250
+ 11180 11181
= 11182 1
+ 11150 11178
+ 11153 11181
= 11185 11171
= 11181 1
+ 5148 11103
+ 5465 11109
= 11189 1
+ 4815 11103
+ 4834 11109
= 11192 4861
spec 5472 112 5473
refl 11191
law 11195
subst 11193 11103 5761 11194 11196
+ 1 11109
= 11189 11198
refl 11188
law 11200
subst 11199 5148 4815 5474 11201
subst 11190 11191 11151 11197 11202
* 586 8
+ 5465 5471
= 11204 11205
* 593 8
* 593 5
+ 11208 8199
= 11207 11209
all 11210
spec 74 225 988
spec 11211 1 11212
spec 11206 112 11213
subst 11187 11188 11151 11203 11214
refl 11184
law 11216
subst 11186 11178 11151 11215 11217
+ 1 11181
= 11182 11219
= 11180 1
+ 59 5621
+ 69 5646
= 11223 7875
refl 11222
law 11225
subst 11224 59 64 7057 11226
spec 5001 1 5002
spec 72 112 11228
subst 11221 11222 11150 11227 11229
refl 11179
law 11231
subst 11220 11177 11150 11230 11232
subst 11183 11184 11152 11218 11233
* 11147 1
+ 70 5471
= 11235 11236
* 135 1
+ 363 59
= 11238 11239
all 11240
spec 80 5 988
spec 11241 225 11242
spec 11237 3508 11243
subst 11149 11179 11152 11234 11244
subst 11149 11152 11140 11176 11245
* 11145 113
* 11147 3307
= 11248 11235
refl 11247
law 11250
subst 11249 113 3508 10714 11251
* 1 3307
= 11142 11253
spec 5095 5 5096
refl 11141
law 11256
subst 11254 549 11145 11255 11257
subst 11144 11247 11146 11252 11258
subst 11144 11146 11140 11246 11259
subst 11143 11141 11140 11260 11257
+ 4815 5621
+ 64 11262
+ 5761 11263
+ 4834 5646
+ 5645 11265
+ 11154 11266
= 11267 1
+ 5761 11262
+ 64 11269
+ 11154 11265
+ 5645 11271
= 11272 5664
= 11271 1
+ 5761 5621
+ 4815 11275
+ 11154 5646
+ 4834 11277
= 11278 4861
+ 11154 1
+ 1 11154
= 11280 11281
spec 15 5761 988
spec 11282 5621 11283
refl 11276
law 11285
subst 11279 11275 11138 11284 11286
+ 11154 4861
+ 4834 11280
= 11288 11289
* 225 593
+ 11291 8
+ 11291 1
+ 5 11293
= 11292 11294
all 11295
spec 34 5761 988
spec 11296 4815 11297
spec 11290 5621 11298
subst 11274 11276 11139 11287 11299
refl 11270
law 11301
subst 11273 11269 11139 11300 11302
+ 11154 5664
+ 5645 11280
= 11304 11305
spec 11296 64 11297
spec 11306 11262 11307
subst 11268 11270 11140 11303 11308
* 549 1
+ 5621 11310
+ 5761 11311
+ 11154 11128
= 11313 11280
= 11128 1
+ 64 4815
+ 5621 11316
+ 5645 4834
+ 5646 11318
= 11319 1
+ 5621 4815
+ 64 11321
+ 5646 4834
+ 5645 11323
= 11324 5664
spec 7876 4815 7877
refl 11322
law 11327
subst 11325 11321 11262 11326 11328
+ 5646 5664
= 11330 11172
spec 8055 64 8056
spec 11331 4815 11332
subst 11320 11322 11263 11329 11333
= 11128 6997
= 11127 1
* 11145 1
* 11147 5
= 11338 1
+ 59 5148
+ 69 5465
= 11341 1
+ 64 5148
+ 5645 5465
= 11344 5664
refl 11343
law 11346
subst 11345 5148 4815 5474 11347
= 11341 5478
refl 11340
law 11350
subst 11349 59 64 7057 11351
subst 11342 11343 11316 11348 11352
spec 11237 1 11243
subst 11339 11340 11316 11353 11354
= 11127 64
refl 11310
law 11357
subst 11356 549 11145 11255 11358
subst 11336 11337 11316 11355 11359
refl 11311
law 11361
subst 11335 11310 11316 11360 11362
subst 11315 11317 11263 11334 11363
refl 11312
law 11365
subst 11314 11311 11263 11364 11366
+ 1 11128
= 11129 11368
+ 11103 11311
refl 11370
law 11371
subst 11369 11103 5761 11194 11372
subst 11137 11312 11264 11367 11373
subst 11137 11264 11140 11309 11374
subst 11137 11140 11141 11261 11375
subst 11131 113 17 11136 11376
subst 11121 549 127 11126 11377
mp 11117 11118 11378
intro 11379
mp 11114 988 11380
intro 11381
gen 11382
mp 116 988 11383
intro 11384
dne 11385
mp 11108 988 11386
intro 11387
gen 11388
mp 131 988 11389
intro 11390
dne 11391
intro 11392
intro 11393
gen 11394
gen 11395
gen 11396
gen 11397
mp 158 11102 11398
intro 11399
+ 225 112
+ 11401 1
= 11402 133
imp 11403 89
all 11404
imp 11405 89
+ 586 127
+ 11407 1
= 11408 11401
imp 11409 89
all 11410
imp 11411 89
+ 11401 8
= 11413 133
spec 11410 8 988
+ 11407 18
= 11416 3508
= 11416 2929
= 11416 1
+ 112 225
+ 5 11420
+ 1 11421
+ 549 113
+ 2928 3307
= 1 11424
= 11424 1
+ 11145 3508
+ 11147 1250
= 11428 1
+ 1 11420
+ 5 11430
spec 32 11420 5255
+ 225 3508
+ 5 11433
+ 586 1250
+ 17 11435
= 11436 25
= 11435 1
+ 1 11401
+ 5 11407
= 11440 8
spec 5095 112 5096
refl 11439
law 11443
subst 11441 11401 11420 11442 11444
+ 586 8
+ 5 1681
= 11446 11447
+ 593 8
+ 5 2786
= 11449 11450
all 11451
spec 34 225 988
spec 11452 1 11453
spec 11448 112 11454
subst 11438 11439 11430 11445 11455
refl 11434
law 11457
subst 11437 11433 11430 11456 11458
+ 11147 1
+ 17 1681
= 11460 11461
spec 4891 225 4892
spec 11462 3508 11463
subst 11429 11434 11431 11459 11464
subst 11429 11431 11422 11432 11465
+ 11145 113
+ 11147 3307
= 11468 11460
refl 11467
law 11470
subst 11469 113 3508 10714 11471
+ 1 3307
= 11424 11473
refl 11423
law 11475
subst 11474 549 11145 11255 11476
subst 11426 11467 11427 11472 11477
subst 11426 11427 11422 11466 11478
subst 11425 11423 11422 11479 11476
+ 11420 13
+ 127 586
+ 11482 755
= 11483 1
+ 1 11145
+ 112 11485
+ 5 11147
+ 127 11487
= 11488 1
+ 112 11145
+ 1 11490
+ 127 11147
+ 5 11492
= 11493 8
+ 127 25
= 11495 11054
spec 5396 5 5397
spec 11496 225 11497
refl 11491
law 11499
subst 11494 11490 11421 11498 11500
spec 5406 11145 5407
subst 11489 11491 11422 11501 11502
+ 225 13
+ 112 11504
+ 586 755
+ 127 11506
= 11507 128
= 11506 1
+ 1 549
+ 5 2928
= 11511 8
refl 11510
law 11513
subst 11512 549 11145 11255 11514
spec 11448 5 11454
subst 11509 11510 11485 11515 11516
refl 11505
law 11518
subst 11508 11504 11485 11517 11519
+ 11482 1
+ 127 1681
= 11521 11522
+ 549 1
= 11524 5393
all 11525
spec 23 112 988
spec 11526 225 11527
spec 11523 13 11528
subst 11484 11505 11486 11520 11529
subst 11484 11486 11422 11503 11530
+ 11420 8
+ 11482 18
= 11533 11521
refl 11532
law 11535
subst 11534 8 13 5197 11536
+ 1 18
= 11416 11538
refl 11413
law 11540
subst 11539 11401 11420 11442 11541
subst 11419 11532 11481 11537 11542
subst 11419 11481 11422 11531 11543
subst 11419 11422 11423 11480 11544
subst 11418 113 17 11136 11545
subst 11417 549 127 11126 11546
mp 11414 11415 11547
intro 11548
mp 11412 988 11549
intro 11550
gen 11551
mp 116 988 11552
intro 11553
dne 11554
mp 11406 988 11555
intro 11556
gen 11557
mp 131 988 11558
intro 11559
dne 11560
intro 11561
intro 11562
gen 11563
gen 11564
gen 11565
gen 11566
mp 145 11400 11567
intro 11568
= 5404 17
spec 9765 8 988
+ 225 18
= 11572 1
= 11572 13
= 1 3176
subst 11575 3307 112 988 3314
refl 112
law 11577
subst 2964 112 3307 11576 11578
+ 1 1250
+ 3176 5
= 1 11581
= 11581 1
+ 3505 5
= 11584 1
+ 5 1589
spec 32 127 5255
+ 17 549
= 11588 25
spec 5165 1 5166
refl 5405
law 11591
subst 11589 128 1589 11590 11592
+ 3505 1
+ 17 1651
= 11594 11595
spec 4891 127 4892
spec 11596 1 11597
subst 11585 5405 11586 11593 11598
subst 11585 11586 11580 11587 11599
= 11581 13
spec 5165 5 5166
refl 5713
law 11603
subst 11601 3307 1250 11602 11604
subst 11583 11076 11580 11600 11605
subst 11582 5713 11580 11606 11604
+ 127 13
+ 225 755
= 11609 1
+ 5 3176
= 11611 8
refl 11473
law 11613
subst 11612 3307 1250 11602 11614
all 11448
spec 34 127 988
spec 11616 1 11617
spec 5395 5 11618
subst 11610 11473 11580 11615 11619
= 11572 1651
refl 5404
law 11622
subst 11621 8 13 5197 11623
subst 11573 11608 11580 11620 11624
subst 11573 11580 5713 11607 11625
subst 11574 3307 112 11579 11626
subst 11573 113 17 11136 11627
mp 11570 11571 11628
intro 11629
mp 9767 988 11630
intro 11631
gen 11632
mp 116 988 11633
intro 11634
dne 11635
mp 4484 988 11636
intro 11637
gen 11638
mp 116 988 11639
intro 11640
dne 11641
intro 11642
intro 11643
gen 11644
gen 11645
gen 11646
mp 126 11569 11647
intro 11648
= 7582 1
spec 106 0 988
= 7584 1
subst 11652 5 1 988 7588
mp 11650 11651 11653
intro 11654
intro 11655
gen 11656
gen 11657
mp 111 11649 11658
intro 11659
= 7609 193
spec 100 51 988
= 1 6
subst 11663 193 341 7628 10866
subst 7613 341 193 11664 7611
mp 11661 11662 11665
intro 11666
gen 11667
mp 103 11660 11668
intro 11669
spec 95 1 988
spec 3 1 988
mp 3 11671 11672
intro 11673
gen 11674
mp 98 11670 11675
intro 11676
= 7614 1
spec 90 0 988
mp 11678 11679 7618
intro 11680
gen 11681
mp 93 11677 11682
intro 11683
* 69 193
* 5 193
* 17 11686
= 11685 11687
imp 84 11688
all 11689
* 59 0
* 1 0
* 5 11692
= 11691 11693
ind 84
* 69 0
= 11696 1
* 5 0
* 17 0
= 11699 70
= 1 11698
mul0 1
law 11702
refl 11692
law 11704
subst 11701 11692 0 11703 11705
refl 11698
law 11707
subst 11700 0 11692 11706 11708
= 1 11699
mul0 5
law 11711
subst 11710 11698 0 11712 11708
subst 9148 11698 11693 11709 11713
mul0 59
law 11715
subst 11697 0 11693 11714 11716
mp 11694 11695 11717
* 442 6
= 11719 1
+ 82 69
* 442 5
+ 11722 442
= 11723 1
+ 83 69
+ 8307 442
= 11726 1
+ 59 5
* 17 11728
+ 69 17
* 112 11730
= 11731 363
* 17 6
= 1 11733
mulS 5 1
law 11735
refl 11686
law 11737
subst 11734 11686 11728 11736 11738
refl 11729
law 11740
subst 11732 11728 11686 11739 11741
= 1 11731
+ 69 1
* 112 11744
+ 8307 363
= 11745 11746
spec 5848 59 5849
spec 11747 5 11748
subst 11743 11729 11725 11749 11741
subst 11727 11729 11687 11742 11750
= 11723 7362
refl 11721
law 11753
subst 11752 82 83 988 11754
subst 11724 11725 11687 11751 11755
mulS 69 1
law 11757
subst 11720 11721 11687 11756 11758
intro 11759
gen 11760
mp 11690 11718 11761
gen 11762
gen 11763
mp 87 11684 11764
intro 11765
* 1633 5
= 11767 1
* 1 18
* 5 1633
= 11770 1
+ 6965 64
+ 5621 5645
= 11773 1
+ 70 64
+ 148 5645
+ 148 1
= 11776 11777
spec 66 1 988
spec 65 5 11779
refl 11775
law 11781
subst 11778 64 59 11780 11782
+ 1 5645
= 11773 11784
spec 65 17 11779
refl 11772
law 11787
subst 11785 6965 70 11786 11788
subst 11774 11775 77 11783 11789
* 5 113
+ 5621 59
= 11791 11792
spec 73 17 5038
spec 11793 5 11794
subst 11771 11772 77 11790 11795
* 1633 1
* 1 1633
= 11797 11798
spec 66 18 988
spec 11799 1 11800
subst 11768 11769 77 11796 11801
gen 11802
gen 11803
gen 11804
mp 81 11766 11805
intro 11806
* 17 10889
* 17 193
+ 69 11809
= 11808 11810
imp 72 11811
all 11812
* 5 7614
+ 59 11698
= 11814 11815
ind 72
* 17 7582
= 11818 1
= 69 1
+ 59 0
+ 69 0
= 11822 11744
refl 11821
law 11824
subst 11823 0 11698 11713 11825
= 1 11822
add0 59
law 11828
subst 11827 11821 59 11829 11825
subst 11820 11821 11815 11826 11830
= 11818 70
refl 11814
law 11833
subst 11832 7614 1 7618 11834
subst 11819 59 11815 11831 11835
mp 11816 11817 11836
* 112 10903
= 11838 1
* 17 9
s 18
* 112 11841
= 11842 1
+ 68 17
* 112 18
+ 11845 112
= 11846 1
+ 71 17
+ 442 148
+ 11849 112
= 11850 1
+ 70 17
+ 69 11852
+ 148 112
+ 442 11854
+ 442 1
= 11855 11856
* 112 6
= 1 11858
mulS 17 1
law 11860
refl 11809
law 11862
subst 11859 11809 11852 11861 11863
refl 11853
law 11865
subst 11857 11852 11809 11864 11866
+ 11849 1
+ 442 11777
= 11868 11869
+ 5616 5
+ 11871 1
+ 5616 8
= 11872 11873
all 11874
spec 23 69 988
spec 11875 70 11876
spec 11870 17 11877
subst 11851 11853 11810 11867 11878
= 11846 3508
refl 11844
law 11881
subst 11880 68 71 988 11882
subst 11847 11848 11810 11879 11883
mulS 17 8
law 11885
subst 11843 11844 11810 11884 11886
= 11838 363
addS 5 1
law 11889
refl 11808
law 11891
subst 11888 10889 9 11890 11892
subst 11839 11840 11810 11887 11893
intro 11894
gen 11895
mp 11813 11837 11896
gen 11897
gen 11898
mp 75 11807 11899
intro 11900
= 11686 9175
imp 65 11902
all 11903
= 11692 48
ind 65
= 11698 1
* 0 5
= 1 11908
spec 49 1 988
refl 48
law 11911
subst 11909 48 0 11910 11912
subst 11907 0 48 11913 11703
mp 11905 11906 11914
= 11733 1
= 11730 1
+ 64 5
* 6 17
= 1 11919
spec 62 1 988
spec 61 5 11921
refl 9175
law 11923
subst 11920 9175 11918 11922 11924
= 11730 42
refl 11728
law 11927
subst 11926 59 64 988 11928
subst 11917 11918 9175 11925 11929
subst 11916 11728 9175 11930 11736
intro 11931
gen 11932
mp 11904 11915 11933
gen 11934
mp 67 11901 11935
intro 11936
* 6 193
+ 11686 193
= 11938 11939
imp 61 11940
all 11941
+ 11692 0
= 9317 11943
ind 61
= 9321 1
+ 11698 0
= 1 11947
add0 11692
law 11949
refl 11943
law 11951
subst 11948 11943 11692 11950 11952
subst 9148 11692 11943 11953 11706
subst 11946 0 11943 11954 9325
mp 11944 11945 11955
* 168 6
= 11957 1
+ 7840 168
= 11959 1
+ 60 6
+ 69 5
+ 11962 168
= 11963 1
+ 60 5
s 11965
+ 11962 17
s 11967
= 11968 1
+ 11728 1
s 11970
+ 11730 5
s 11972
= 11973 1
+ 11728 193
+ 11730 6
= 11976 10891
refl 11975
law 11978
subst 11977 11728 11686 11739 11979
= 1 11976
addS 11728 1
law 11982
subst 11981 11975 11971 11983 11979
subst 11974 11975 11939 11980 11984
= 11968 193
+ 11962 1
+ 11744 5
= 11987 11988
+ 532 1
+ 11856 5
= 11990 11991
all 11992
spec 29 59 988
spec 11993 1 11994
spec 11989 5 11995
refl 11966
law 11997
subst 11986 11965 11970 11996 11998
subst 11969 11971 11939 11985 11999
addS 60 5
law 12001
subst 11964 11966 11939 12000 12002
= 11959 10895
subst 12004 58 60 988 9447
subst 11960 11961 11939 12003 12005
mulS 6 1
law 12007
subst 11958 9445 11939 12006 12008
intro 12009
gen 12010
mp 11942 11956 12011
gen 12012
mp 63 11937 12013
intro 12014
* 51 193
= 12016 193
imp 56 12017
all 12018
* 51 0
= 12020 0
ind 56
mul0 51
law 12023
mp 12021 12022 12024
* 51 6
= 12026 1
+ 55 51
+ 5454 51
= 12029 1
+ 55 0
s 12031
+ 5454 0
s 12033
= 12034 1
s 55
s 5454
= 12037 193
refl 12036
law 12039
subst 12038 55 1 988 12040
= 12034 193
add0 55
law 12043
refl 12032
law 12045
subst 12042 12031 55 12044 12046
subst 12035 12036 193 12041 12047
addS 55 0
law 12049
subst 12030 12032 193 12048 12050
mulS 51 1
law 12052
subst 12027 12028 193 12051 12053
intro 12054
gen 12055
mp 12019 12025 12056
mp 57 12015 12057
intro 12058
= 4984 1
+ 11692 1
+ 11698 5
= 12062 1
= 12062 13
refl 12061
law 12065
subst 12064 11692 0 11703 12066
subst 12063 2 1 11672 12067
mulS 1 0
law 12069
subst 12060 12061 1 12068 12070
gen 12071
mp 54 12059 12072
intro 12073
* 0 193
= 12075 0
imp 49 12076
all 12077
* 0 0
= 12079 0
ind 49
mul0 0
law 12082
mp 12080 12081 12083
* 0 6
= 12085 1
+ 48 0
+ 11908 0
= 12088 1
add0 48
law 12090
subst 12089 48 0 988 12091
mulS 0 1
law 12093
subst 12086 12087 0 12092 12094
intro 12095
gen 12096
mp 12078 12084 12097
mp 50 12074 12098
intro 12099
= 113 25
imp 12101 10116
= 128 8
= 127 5
imp 12103 12104
all 12105
spec 40 17 988
spec 12106 5 12107
spec 12102 1 12108
= 135 1
= 1932 1
spec 14 5 7610
subst 12111 13 8 12112 988
subst 12110 42 8 12113 10986
mp 36 12109 12114
intro 12115
gen 12116
gen 12117
gen 12118
mp 47 12100 12119
intro 12120
+ 17 193
= 12122 10889
imp 12123 37
imp 38 12124
all 12125
= 7582 7614
imp 12127 104
ind 38
subst 11652 7614 1 7618 988
subst 2643 7582 1 12130 10908
intro 12131
mp 12128 12129 12132
= 10946 9
inj 25 8
law 12135
+ 112 6
= 12137 1
subst 12138 10889 9 11890 988
= 1 12137
addS 17 1
law 12141
refl 12122
law 12143
subst 12140 12122 10946 12142 12144
subst 10949 12122 9 12139 12145
mp 12134 12136 12146
mp 36 988 12147
intro 12148
intro 12149
gen 12150
mp 12126 12133 12151
gen 12152
gen 12153
mp 41 12121 12154
intro 12155
+ 112 18
= 12157 1
+ 1633 5
= 12159 1
+ 755 1
= 1578 5691
spec 4891 17 4892
spec 12162 1 12163
= 12159 13
spec 3509 5 3510
refl 19
law 12167
subst 12165 18 755 12166 12168
subst 12160 12161 31 12164 12169
= 1 12159
= 1634 5690
spec 5715 5 5716
spec 12172 1 12173
subst 12171 19 20 12174 12168
subst 12158 19 31 12170 12175
gen 12176
gen 12177
gen 12178
mp 35 12156 12179
intro 12180
+ 17 13
+ 135 17
= 1 12183
spec 5715 1 5716
spec 4890 5 12185
refl 26
law 12187
subst 12184 26 12182 12186 12188
= 12157 113
refl 20
law 12191
subst 12190 8 13 5197 12192
subst 12158 12182 26 12189 12193
subst 12160 20 26 12194 12174
gen 12195
gen 12196
gen 12197
mp 30 12181 12198
intro 12199
+ 18 193
+ 17 10889
= 12201 12202
imp 21 12203
all 12204
+ 8 0
+ 5 7614
= 12206 12207
ind 21
+ 18 0
= 12210 1
= 18 25
= 1 7582
refl 7614
law 12214
subst 12213 7614 1 7618 12215
refl 8
law 12217
subst 12212 1 7614 12216 12218
add0 8
law 12220
subst 12211 8 12207 12219 12221
mp 12208 12209 12222
+ 1633 6
= 12224 1
s 19
s 12159
= 12227 1
s 20
s 12157
= 12230 1
+ 17 9
+ 112 11841
= 12233 113
= 1 10903
subst 12235 10889 9 11890 10919
refl 12232
law 12237
subst 12234 9 10889 12236 12238
= 1 12233
addS 17 8
law 12241
subst 12240 12232 12229 12242 12238
subst 12231 12232 12202 12239 12243
= 12227 193
refl 12226
law 12246
subst 12245 19 20 988 12247
subst 12228 12229 12202 12244 12248
addS 18 1
law 12250
subst 12225 12226 12202 12249 12251
intro 12252
gen 12253
mp 12205 12223 12254
gen 12255
gen 12256
mp 24 12200 12257
intro 12258
= 10889 7552
imp 14 12260
all 12261
= 7614 2
ind 14
+ 0 5
= 1 12265
refl 2
law 12267
subst 12266 2 1 11672 12268
subst 11650 1 2 12269 7618
mp 12263 12264 12270
= 11841 1
s 13
= 1 7555
spec 11 1 988
spec 10 5 12275
subst 12274 7552 12273 12276 7630
= 11841 193
refl 9
law 12279
subst 12278 8 13 988 12280
subst 12272 12273 7552 12277 12281
subst 10904 9 7552 12282 11890
intro 12283
gen 12284
mp 12262 12271 12285
gen 12286
mp 16 12259 12287
intro 12288
+ 6 193
s 10889
= 12290 12291
imp 10 12292
all 12293
+ 193 0
= 12295 7615
ind 10
+ 6 0
= 12298 1
subst 10841 1 7614 12216 10866
add0 193
law 12301
subst 12299 193 7615 12300 12302
mp 12296 12297 12303
+ 168 6
= 12305 1
s 7
s 7558
= 12308 1
s 9
s 11841
= 12311 193
refl 12310
law 12313
subst 12312 9 10889 12236 12314
= 12308 193
refl 12307
law 12317
subst 12316 7 9 988 12318
subst 12309 12310 12291 12315 12319
addS 6 1
law 12321
subst 12306 12307 12291 12320 12322
intro 12323
gen 12324
mp 12294 12304 12325
gen 12326
mp 12 12289 12327
intro 12328
+ 0 193
= 12330 193
imp 3 12331
all 12332
+ 0 0
= 12334 0
ind 3
add0 0
law 12337
mp 12335 12336 12338
+ 0 6
= 12340 1
s 2
s 12265
= 12343 193
refl 12342
law 12345
subst 12344 2 1 988 12346
addS 0 1
law 12348
subst 12341 12342 193 12347 12349
intro 12350
gen 12351
mp 12333 12339 12352
mp 4 12329 12353"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 3 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (n2 = 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)) → False)) → False) → False)) → False) → (n8 = (n7 + n6)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n8 + n9) = n6) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (n2 = 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))))))))))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)))) → (n8 = (n7 + n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = n5)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, ((n7 + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, ((n8 + n9) = n6)))))))))))))))))))) :=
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
