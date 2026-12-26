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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
s 0
+ 5 1
s 3
= 6 7
imp 4 8
all 9
all 10
all 11
s 1
+ 0 13
= 14 7
imp 4 15
all 16
all 17
all 18
z
s 20
s 21
= 22 20
= 0 3
imp 23 24
+ 21 1
= 26 22
bot
imp 27 28
all 29
imp 30 28
+ 7 1
= 32 22
imp 33 28
all 34
imp 35 28
* 22 1
+ 37 3
v n3
= 38 39
imp 40 28
all 41
imp 42 28
imp 43 28
imp 36 44
imp 45 28
imp 31 46
imp 47 28
imp 25 48
imp 49 28
+ 3 21
= 1 51
imp 23 52
= 6 22
imp 54 28
all 55
imp 56 28
+ 37 0
+ 39 21
= 58 59
imp 60 28
all 61
imp 62 28
imp 63 28
imp 57 64
imp 65 28
imp 31 66
imp 67 28
imp 53 68
imp 69 28
= 2 21
imp 70 71
imp 50 72
all 73
all 74
all 75
= 1 0
imp 23 77
= 58 3
imp 79 28
all 80
imp 81 28
imp 82 28
imp 57 83
imp 84 28
imp 31 85
imp 86 28
imp 78 87
imp 88 28
imp 71 28
all 90
imp 91 28
imp 89 92
all 93
all 94
+ 1 1
= 0 96
imp 97 28
all 98
imp 99 28
= 1 20
imp 89 101
all 102
imp 100 103
imp 103 100
imp 105 28
imp 104 106
imp 107 28
all 108
imp 100 28
= 1 21
imp 89 111
all 112
imp 110 113
imp 113 110
imp 115 28
imp 114 116
imp 117 28
all 118
= 0 20
imp 120 101
= 26 3
imp 122 28
all 123
imp 124 28
= 6 3
imp 126 28
all 127
imp 128 28
* 3 1
+ 130 0
= 131 20
imp 132 28
all 133
imp 134 28
imp 135 28
imp 129 136
imp 137 28
imp 125 138
imp 139 28
imp 121 140
imp 141 28
imp 142 101
all 143
all 144
+ 39 0
= 3 146
s 39
+ 3 1
= 148 149
imp 71 150
imp 147 151
all 152
all 153
all 154
all 155
= 0 149
= 149 148
imp 158 28
all 159
imp 160 28
imp 92 161
imp 157 162
all 163
all 164
all 165
+ 148 1
= 167 7
imp 168 28
all 169
imp 170 28
imp 157 171
all 172
all 173
all 174
= 0 1
* 22 0
= 177 3
imp 176 178
imp 4 179
all 180
all 181
all 182
= 0 13
= 177 7
imp 184 185
imp 4 186
all 187
all 188
all 189
= 1 5
s 177
= 192 3
imp 191 193
imp 4 194
all 195
all 196
all 197
= 2 7
imp 199 28
all 200
imp 201 28
+ 39 1
* 22 3
s 204
= 203 205
imp 206 28
all 207
imp 208 28
imp 202 209
imp 4 210
all 211
all 212
all 213
= 149 5
imp 215 28
all 216
imp 217 28
+ 204 1
= 219 148
imp 220 28
all 221
imp 222 28
imp 218 223
imp 4 224
all 225
all 226
all 227
+ 177 1
= 39 229
v n4
+ 231 1
* 22 39
s 233
= 232 234
imp 235 28
all 236
imp 237 28
= 149 39
imp 239 28
all 240
imp 241 28
imp 238 242
imp 230 243
all 244
all 245
all 246
all 247
imp 248 28
imp 228 249
imp 250 28
imp 251 28
imp 214 252
imp 253 28
imp 254 28
imp 198 255
imp 256 28
imp 257 28
imp 190 258
imp 259 28
imp 260 28
imp 183 261
imp 262 28
imp 263 28
imp 175 264
imp 265 28
imp 266 28
imp 166 267
imp 268 28
imp 269 28
imp 156 270
imp 271 28
imp 272 28
imp 145 273
imp 274 28
imp 275 28
imp 119 276
imp 277 28
imp 278 28
imp 109 279
imp 280 28
imp 281 28
imp 95 282
imp 283 28
imp 284 28
imp 76 285
imp 286 28
imp 287 28
imp 19 288
imp 289 28
imp 290 28
imp 12 291
imp 292 28"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 65 1
bot
imp 94 95
all 96
imp 97 95
all 98
= 11 8
imp 100 95
all 101
imp 102 95
all 103
= 5 8
imp 105 95
all 106
imp 107 95
all 108
= 11 9
imp 110 95
all 111
imp 112 95
all 113
= 8 0
= 28 8
imp 116 95
all 117
imp 118 95
imp 115 119
all 120
all 121
v n3
+ 123 0
= 124 20
imp 125 95
all 126
imp 127 95
= 124 8
imp 129 95
all 130
imp 131 95
imp 119 132
imp 128 133
all 134
all 135
all 136
v n4
+ 138 0
= 139 123
imp 140 95
all 141
imp 142 95
+ 138 20
+ 144 0
+ 123 8
= 145 146
imp 147 95
all 148
imp 149 95
imp 119 150
imp 143 151
all 152
all 153
all 154
all 155
* 138 20
+ 157 0
* 123 8
= 158 159
imp 160 95
all 161
imp 162 95
imp 119 163
imp 143 164
all 165
all 166
all 167
all 168
+ 146 0
= 170 21
imp 171 95
all 172
imp 173 95
imp 174 128
all 175
all 176
all 177
s 20
+ 179 0
= 180 9
imp 181 95
all 182
imp 183 95
imp 119 184
all 185
all 186
= 10 8
imp 188 95
all 189
imp 190 95
imp 191 95
all 192
= 180 8
imp 194 95
all 195
imp 196 95
imp 115 95
imp 197 198
all 199
all 200
= 0 1
imp 202 95
s 0
= 8 204
imp 205 95
all 206
imp 207 95
imp 203 208
all 209
imp 119 95
= 11 20
imp 212 95
all 213
imp 214 95
imp 211 215
all 216
all 217
imp 198 197
imp 119 219
all 220
all 221
imp 215 115
imp 119 223
all 224
all 225
= 10 20
imp 227 95
all 228
imp 229 95
imp 211 230
all 231
all 232
imp 197 95
imp 234 215
all 235
all 236
= 123 8
= 20 0
+ 123 20
= 240 11
imp 239 241
imp 238 242
all 243
all 244
all 245
all 246
+ 57 0
= 204 248
all 249
* 1 20
+ 251 0
= 8 252
imp 115 253
all 254
all 255
all 256
v n6
v n5
+ 258 259
= 260 20
+ 138 123
= 262 8
* 258 0
+ 264 138
* 259 0
+ 266 123
+ 265 267
+ 76 8
= 268 269
imp 263 270
imp 261 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
imp 184 119
all 280
all 281
= 248 9
imp 283 95
all 284
imp 285 95
all 286
s 57
= 288 1
= 0 8
imp 289 290
= 248 288
imp 292 95
all 293
imp 294 95
= 10 288
imp 296 95
all 297
imp 298 95
* 288 0
+ 300 8
= 301 20
imp 302 95
all 303
imp 304 95
imp 305 95
imp 299 306
imp 307 95
imp 295 308
imp 309 95
imp 291 310
imp 311 95
= 0 57
imp 203 313
imp 312 314
all 315
all 316
+ 0 0
= 8 318
imp 319 95
all 320
imp 321 95
= 300 8
imp 323 95
all 324
imp 325 95
imp 322 326
imp 326 322
imp 328 95
imp 327 329
imp 330 95
all 331
= 11 1
imp 333 95
all 334
imp 335 95
imp 336 202
all 337
* 123 0
= 339 20
imp 340 95
all 341
imp 342 95
= 339 21
imp 344 95
all 345
imp 346 95
= 339 8
imp 348 95
all 349
imp 350 95
imp 347 351
imp 343 352
all 353
all 354
all 355
imp 347 343
imp 351 357
all 358
all 359
all 360
+ 20 159
+ 1 339
= 362 363
imp 364 95
all 365
imp 366 95
imp 367 95
all 368
imp 369 95
= 76 8
imp 371 95
all 372
imp 373 95
imp 370 374
all 375
all 376
* 138 8
+ 123 378
* 138 0
+ 20 380
= 379 381
imp 382 95
all 383
imp 384 95
imp 385 95
all 386
imp 387 95
+ 20 378
+ 123 380
= 389 390
imp 391 95
all 392
imp 393 95
imp 394 95
all 395
imp 396 95
imp 388 397
all 398
all 399
all 400
= 248 8
imp 402 95
all 403
imp 404 95
imp 405 208
all 406
s 123
= 10 408
imp 409 95
all 410
imp 411 95
* 408 0
+ 413 8
= 414 20
imp 415 95
all 416
imp 417 95
imp 418 95
imp 412 419
imp 420 95
imp 421 95
all 422
imp 423 95
all 424
all 425
= 10 123
imp 427 95
all 428
imp 429 95
+ 75 0
= 431 123
imp 432 95
imp 430 433
imp 434 95
imp 435 95
all 436
imp 437 95
imp 438 95
all 439
imp 440 95
imp 405 441
all 442
all 443
= 20 1
= 8 1
imp 445 446
= 248 123
imp 448 95
all 449
imp 450 95
= 10 138
imp 452 95
all 453
imp 454 95
* 123 20
+ 456 0
= 457 138
imp 458 95
imp 455 459
imp 460 95
imp 461 95
all 462
imp 463 95
imp 451 464
imp 465 95
imp 447 466
imp 467 95
imp 435 468
all 469
all 470
all 471
all 472
imp 446 202
= 248 20
imp 475 95
all 476
imp 477 95
imp 478 438
imp 479 95
imp 474 480
imp 481 95
imp 482 95
all 483
imp 484 95
all 485
all 486
s 138
+ 488 0
s 259
= 489 490
imp 491 95
all 492
imp 493 95
* 488 8
+ 495 123
= 496 259
* 488 0
+ 498 20
= 499 259
imp 500 215
imp 497 501
imp 494 502
all 503
all 504
all 505
all 506
all 507
all 508
+ 408 0
= 510 259
imp 511 95
all 512
imp 513 95
* 138 123
+ 515 20
= 516 259
imp 517 95
imp 514 518
imp 519 95
= 10 259
imp 521 95
all 522
imp 523 95
+ 378 0
= 525 259
imp 526 95
imp 524 527
imp 528 95
imp 239 95
imp 238 530
imp 531 95
imp 529 532
imp 520 533
all 534
all 535
all 536
all 537
all 538
all 539
= 0 123
imp 445 541
+ 339 8
= 543 138
imp 544 95
all 545
imp 546 95
imp 547 95
imp 430 548
imp 549 95
imp 451 550
imp 551 95
imp 542 552
imp 553 95
imp 554 435
imp 468 555
imp 451 556
all 557
all 558
all 559
all 560
imp 554 432
imp 468 562
all 563
all 564
all 565
all 566
= 0 20
imp 446 568
= 269 123
imp 570 95
all 571
imp 572 95
imp 573 95
imp 230 574
imp 575 95
imp 478 576
imp 577 95
imp 569 578
imp 579 95
+ 138 339
= 362 581
imp 582 95
all 583
imp 584 95
imp 585 95
all 586
imp 587 95
imp 580 588
all 589
all 590
all 591
imp 435 554
all 593
all 594
all 595
all 596
imp 580 95
all 598
imp 599 95
all 600
all 601
= 28 75
imp 603 95
all 604
imp 605 95
imp 405 606
all 607
all 608
imp 203 119
imp 374 610
all 611
all 612
+ 20 138
* 259 8
+ 614 615
+ 20 123
+ 617 266
= 616 618
imp 619 95
all 620
imp 621 95
imp 622 95
all 623
imp 624 95
+ 138 615
+ 123 266
= 626 627
imp 628 95
all 629
imp 630 95
imp 631 95
all 632
imp 633 95
imp 625 634
all 635
all 636
all 637
all 638
imp 634 625
all 640
all 641
all 642
all 643
imp 374 370
all 645
all 646
+ 240 380
= 379 648
imp 649 95
all 650
imp 651 95
imp 652 95
all 653
imp 654 95
imp 655 351
imp 351 655
imp 657 95
imp 656 658
imp 659 95
all 660
all 661
all 662
+ 617 0
= 664 8
imp 665 95
all 666
imp 667 95
imp 197 668
imp 388 669
all 670
all 671
all 672
+ 8 123
= 180 674
imp 675 95
all 676
imp 677 95
imp 678 119
imp 388 679
all 680
all 681
all 682
= 180 123
imp 684 95
all 685
imp 686 95
imp 430 115
imp 687 688
imp 388 689
all 690
all 691
all 692
+ 123 615
+ 20 266
= 694 695
imp 696 95
all 697
imp 698 95
imp 699 95
all 700
imp 701 95
= 626 695
imp 703 95
all 704
imp 705 95
imp 706 95
all 707
imp 708 95
imp 702 709
imp 634 710
all 711
all 712
all 713
all 714
+ 20 339
= 362 716
imp 717 95
all 718
imp 719 95
imp 720 95
all 721
imp 722 95
all 723
all 724
* 1 8
+ 123 726
+ 20 54
= 727 728
imp 729 95
all 730
imp 731 95
imp 732 95
all 733
imp 734 95
imp 735 115
imp 115 735
imp 737 95
imp 736 738
imp 739 95
all 740
all 741
= 138 1
= 8 123
imp 743 744
= 248 259
imp 746 95
all 747
imp 748 95
= 180 259
imp 750 95
all 751
imp 752 95
+ 266 20
= 754 138
imp 755 95
all 756
imp 757 95
imp 758 95
imp 753 759
imp 760 95
imp 749 761
imp 762 95
imp 745 763
imp 764 95
imp 743 568
+ 266 8
= 767 123
imp 768 95
all 769
imp 770 95
imp 771 95
imp 524 772
imp 773 95
imp 749 774
imp 775 95
imp 766 776
imp 777 95
* 258 8
+ 259 779
+ 138 264
= 780 781
imp 782 95
all 783
imp 784 95
imp 785 95
all 786
imp 787 95
imp 788 115
imp 115 788
imp 790 95
imp 789 791
imp 792 95
imp 778 793
imp 765 794
all 795
all 796
all 797
all 798
all 799
imp 445 744
+ 339 20
= 802 138
imp 803 95
all 804
imp 805 95
imp 806 95
imp 687 807
imp 808 95
imp 451 809
imp 810 95
imp 801 811
imp 812 95
imp 554 115
imp 813 814
all 815
all 816
all 817
all 818
= 269 1
imp 820 95
all 821
imp 822 95
imp 823 95
imp 230 824
imp 825 95
imp 478 826
imp 827 95
imp 474 828
imp 829 95
imp 830 202
all 831
all 832
= 76 123
imp 834 95
all 835
imp 836 95
imp 202 837
imp 837 202
imp 839 95
imp 838 840
imp 841 95
imp 580 842
all 843
all 844
all 845
+ 138 75
+ 123 76
= 847 848
imp 849 95
all 850
imp 851 95
imp 852 95
all 853
imp 854 95
imp 446 541
= 269 138
imp 857 95
all 858
imp 859 95
imp 860 95
imp 230 861
imp 862 95
imp 478 863
imp 864 95
imp 856 865
imp 866 95
imp 867 568
all 868
imp 197 869
imp 855 870
all 871
all 872
all 873
imp 312 202
all 875
imp 322 876
imp 876 322
imp 878 95
imp 877 879
imp 880 95
all 881
imp 322 95
imp 312 313
all 884
imp 883 885
imp 885 883
imp 887 95
imp 886 888
imp 889 95
all 890
= 57 318
imp 892 95
all 893
imp 894 95
imp 895 95
* 288 8
+ 123 897
+ 20 300
= 898 899
imp 900 95
all 901
imp 902 95
imp 903 95
all 904
imp 905 95
= 20 318
imp 907 95
all 908
imp 909 95
imp 910 322
imp 322 910
imp 912 95
imp 911 913
imp 914 95
imp 906 915
imp 915 906
imp 917 95
imp 916 918
imp 919 95
all 920
all 921
+ 144 615
+ 240 266
= 923 924
imp 925 95
all 926
imp 927 95
imp 928 95
all 929
imp 930 95
imp 931 634
all 932
all 933
all 934
all 935
imp 634 931
all 937
all 938
all 939
all 940
= 21 318
imp 942 95
all 943
imp 944 95
imp 945 915
imp 915 945
imp 947 95
imp 946 948
imp 949 95
all 950
all 951
+ 8 57
= 953 318
imp 954 95
all 955
imp 956 95
imp 957 883
imp 883 957
imp 959 95
imp 958 960
imp 961 95
all 962
= 456 65
imp 239 964
imp 238 965
all 966
all 967
all 968
all 969
* 259 138
= 971 20
* 259 123
= 973 8
+ 380 123
* 259 975
= 976 269
imp 974 977
imp 972 978
all 979
all 980
all 981
all 982
all 983
all 984
+ 8 204
= 986 179
imp 212 987
all 988
all 989
all 990
= 8 20
imp 289 992
= 180 288
imp 994 95
all 995
imp 996 95
+ 300 20
= 998 123
imp 999 95
all 1000
imp 1001 95
imp 1002 95
imp 997 1003
imp 1004 95
imp 295 1005
imp 1006 95
imp 993 1007
imp 1008 95
+ 20 57
= 0 1010
imp 289 1011
+ 123 57
= 301 1013
imp 1014 95
all 1015
imp 1016 95
imp 1017 95
imp 299 1018
imp 1019 95
imp 295 1020
imp 1021 95
imp 1012 1022
imp 1023 95
= 11 57
imp 1024 1025
imp 1009 1026
all 1027
all 1028
all 1029
imp 1025 95
all 1031
imp 1032 95
imp 312 1033
all 1034
all 1035
= 20 146
= 408 28
imp 1025 1038
imp 1037 1039
all 1040
all 1041
all 1042
all 1043
= 8 28
= 28 408
imp 1046 95
all 1047
imp 1048 95
imp 1033 1049
imp 1045 1050
all 1051
all 1052
all 1053
= 510 179
imp 1055 95
all 1056
imp 1057 95
imp 1045 1058
all 1059
all 1060
all 1061
= 897 20
imp 115 1063
imp 212 1064
all 1065
all 1066
all 1067
= 897 179
imp 205 1069
imp 212 1070
all 1071
all 1072
all 1073
= 0 9
s 897
= 1076 20
imp 1075 1077
imp 212 1078
all 1079
all 1080
all 1081
= 11 179
imp 1083 95
all 1084
imp 1085 95
* 288 20
s 1087
= 124 1088
imp 1089 95
all 1090
imp 1091 95
imp 1086 1092
imp 212 1093
all 1094
all 1095
all 1096
= 28 9
imp 1098 95
all 1099
imp 1100 95
+ 1087 0
= 1102 408
imp 1103 95
all 1104
imp 1105 95
imp 1101 1106
imp 212 1107
all 1108
all 1109
all 1110
+ 897 0
= 123 1112
* 288 123
s 1114
= 139 1115
imp 1116 95
all 1117
imp 1118 95
= 28 123
imp 1120 95
all 1121
imp 1122 95
imp 1119 1123
imp 1113 1124
all 1125
all 1126
all 1127
all 1128
imp 1129 95
imp 1111 1130
imp 1131 95
imp 1132 95
imp 1097 1133
imp 1134 95
imp 1135 95
imp 1082 1136
imp 1137 95
imp 1138 95
imp 1074 1139
imp 1140 95
imp 1141 95
imp 1068 1142
imp 1143 95
imp 1144 95
imp 1062 1145
imp 1146 95
imp 1147 95
imp 1054 1148
imp 1149 95
imp 1150 95
imp 1044 1151
imp 1152 95
imp 1153 95
imp 833 1154
imp 1155 95
imp 1156 95
imp 891 1157
imp 1158 95
imp 1159 95
imp 882 1160
imp 1161 95
imp 1162 95
imp 1036 1163
imp 1164 95
imp 1165 95
imp 1030 1166
imp 1167 95
imp 1168 95
imp 991 1169
imp 1170 95
= 10 179
imp 212 1172
all 1173
all 1174
all 1175
hyp
+ 179 8
= 510 1178
imp 1179 95
all 1180
imp 1181 95
+ 1178 0
= 1183 408
imp 1184 95
all 1185
imp 1186 95
+ 408 20
+ 1188 0
= 1189 8
imp 1190 95
all 1191
imp 1192 95
= 11 1188
imp 1194 95
all 1195
imp 1196 95
= 1178 0
imp 1197 1198
imp 1193 1199
spec 225 10 1177
spec 1200 179 1201
s 408
+ 1203 0
= 1204 1178
imp 1205 95
all 1206
imp 1207 95
imp 1208 95
s 488
+ 1210 0
= 1211 8
imp 1212 95
all 1213
imp 1214 95
imp 1215 95
= 11 488
imp 1217 95
all 1218
imp 1219 95
imp 1216 1220
spec 236 179 1177
spec 1221 10 1222
+ 123 1178
s 1224
+ 1225 0
= 1226 1224
imp 1227 95
all 1228
imp 1229 95
+ 20 10
spec 192 1231 1177
+ 21 1203
+ 1233 0
= 1234 1224
imp 1235 95
all 1236
imp 1237 95
= 1226 1233
imp 1239 95
all 1240
imp 1241 95
+ 138 1188
s 1243
+ 1244 0
+ 240 1210
= 1245 1246
imp 1247 95
all 1248
imp 1249 95
+ 1246 0
= 1251 8
imp 1252 95
all 1253
imp 1254 95
= 1245 8
imp 1256 95
all 1257
imp 1258 95
imp 1255 1259
imp 1250 1260
+ 488 123
+ 259 1262
s 1263
+ 1264 0
= 1265 20
imp 1266 95
all 1267
imp 1268 95
= 1265 8
imp 1270 95
all 1271
imp 1272 95
imp 119 1273
imp 1269 1274
all 1275
s 179
+ 11 1277
s 1231
spec 136 1279 1177
spec 1276 1278 1280
spec 1261 1231 1281
+ 1279 1
= 1283 1278
spec 1240 1 1177
+ 1225 1
= 1286 0
* 57 8
* 57 20
+ 1289 288
+ 1288 1290
+ 61 1291
= 0 1233
= 1233 0
+ 251 1
+ 1288 1295
+ 61 1296
+ 726 1290
+ 54 1298
+ 1297 1299
+ 1296 1298
= 1301 1291
+ 57 1
= 1303 57
* 1 123
+ 1305 1
+ 1289 1306
* 57 123
+ 1308 288
+ 251 1309
+ 1307 1310
+ 1289 1309
= 1311 1312
+ 61 1307
+ 54 1310
+ 1314 1315
+ 61 1312
= 1316 1317
imp 1313 1318
imp 1304 1319
* 1 138
+ 1321 1
+ 1308 1322
* 57 138
+ 1324 288
+ 1305 1325
+ 1323 1326
= 1327 8
+ 61 1323
+ 54 1326
+ 1329 1330
+ 61 8
= 1331 1332
imp 1328 1333
imp 1304 1334
all 1335
= 1303 20
* 1 259
+ 1338 1
+ 1324 1339
* 57 259
+ 1341 288
+ 1321 1342
+ 1340 1343
= 1344 8
+ 61 1340
+ 54 1343
+ 1346 1347
= 1348 269
imp 1345 1349
imp 1337 1350
all 1351
all 1352
* 1 258
+ 1354 1
+ 1341 1355
+ 1356 123
= 1357 8
+ 61 1356
+ 54 123
+ 1359 1360
= 1361 269
imp 1358 1362
imp 1337 1363
all 1364
all 1365
all 1366
+ 61 138
+ 1368 1360
= 1369 269
imp 263 1370
imp 1337 1371
all 1372
all 1373
all 1374
all 1375
+ 57 259
= 1377 20
+ 1368 267
= 1379 269
imp 263 1380
imp 1378 1381
all 1382
all 1383
all 1384
all 1385
all 1386
spec 278 57 1177
spec 1387 1 1388
spec 1376 1296 1389
spec 1367 1298 1390
spec 1353 57 1391
spec 1336 1291 1392
spec 1320 0 1393
spec 3 57 1177
mp 1304 1394 1395
+ 1295 1290
= 1397 1290
+ 1306 1309
= 1399 1309
+ 61 1306
+ 54 1309
+ 1401 1402
+ 61 1309
= 1403 1404
imp 1400 1405
imp 1304 1406
+ 1322 1325
= 1408 8
+ 61 1322
+ 54 1325
+ 1410 1411
= 1412 1332
imp 1409 1413
imp 1304 1414
all 1415
+ 1339 1342
= 1417 8
+ 61 1339
+ 54 1342
+ 1419 1420
= 1421 269
imp 1418 1422
imp 1337 1423
all 1424
all 1425
+ 1355 123
= 1427 8
+ 61 1355
+ 1429 1360
= 1430 269
imp 1428 1431
imp 1337 1432
all 1433
all 1434
all 1435
spec 1376 1295 1389
spec 1436 1290 1437
spec 1426 57 1438
spec 1416 1290 1439
spec 1407 8 1440
mp 1304 1441 1395
+ 1 288
= 1443 288
+ 1 57
= 1445 57
+ 54 1
+ 61 288
+ 1447 1448
= 1449 1448
imp 1444 1450
imp 1446 1451
= 1443 8
= 1449 1332
imp 1453 1454
imp 1446 1455
all 1456
= 1445 20
= 1449 269
imp 1453 1459
imp 1458 1460
all 1461
all 1462
+ 1 123
= 1464 8
+ 61 123
+ 1447 1466
= 1467 269
imp 1465 1468
imp 1458 1469
all 1470
all 1471
all 1472
+ 54 138
+ 1474 1466
= 1475 269
imp 263 1476
imp 1458 1477
all 1478
all 1479
all 1480
all 1481
+ 1 259
= 1483 20
+ 1474 267
= 1485 269
imp 263 1486
imp 1484 1487
all 1488
all 1489
all 1490
all 1491
all 1492
spec 278 1 1177
spec 1493 57 1494
spec 1482 1 1495
spec 1473 288 1496
spec 1463 57 1497
spec 1457 288 1498
spec 1452 20 1499
spec 6 57 1177
mp 1446 1500 1501
spec 6 288 1177
mp 1444 1502 1503
mp 1398 1442 1504
mp 1302 1396 1505
= 1277 1299
= 11 1297
+ 1288 1307
= 21 1509
= 1203 0
+ 1509 0
= 1233 1512
imp 1511 1513
imp 1510 1514
= 240 8
= 1210 0
= 1246 11
imp 1517 1518
imp 1516 1519
all 1520
+ 262 20
= 1522 11
imp 239 1523
imp 263 1524
all 1525
all 1526
spec 246 11 1177
spec 1527 1277 1528
spec 1521 1297 1529
spec 1515 1299 1530
= 21 0
+ 54 1296
+ 726 1295
+ 61 1534
+ 1533 1535
+ 1296 1534
= 1537 1296
+ 251 1306
+ 1307 1539
= 1540 1307
+ 54 1307
+ 61 1539
+ 1542 1543
= 1544 1314
imp 1541 1545
imp 1446 1546
+ 1305 1322
+ 1323 1548
= 1549 8
+ 54 1323
+ 61 1548
+ 1551 1552
= 1553 1332
imp 1550 1554
imp 1446 1555
all 1556
+ 1321 1339
+ 1340 1558
= 1559 8
+ 54 1340
+ 61 1558
+ 1561 1562
= 1563 269
imp 1560 1564
imp 1458 1565
all 1566
all 1567
+ 54 1356
+ 1569 1466
= 1570 269
imp 1358 1571
imp 1458 1572
all 1573
all 1574
all 1575
spec 1482 1296 1495
spec 1576 1534 1577
spec 1568 57 1578
spec 1557 1296 1579
spec 1547 0 1580
mp 1446 1581 1501
+ 1295 1295
= 1583 1295
+ 1306 1306
= 1585 1306
+ 54 1306
+ 1401 1587
= 1588 1401
imp 1586 1589
imp 1304 1590
+ 1322 1322
= 1592 8
+ 54 1322
+ 1410 1594
= 1595 1332
imp 1593 1596
imp 1304 1597
all 1598
+ 1339 1339
= 1600 8
+ 54 1339
+ 1419 1602
= 1603 269
imp 1601 1604
imp 1337 1605
all 1606
all 1607
spec 1436 1295 1437
spec 1608 57 1609
spec 1599 1295 1610
spec 1591 8 1611
mp 1304 1612 1395
+ 1 1
= 1614 1
+ 1447 1447
= 1616 1447
imp 1615 1617
imp 1615 1618
= 1614 8
+ 54 8
= 1616 1621
imp 1620 1622
imp 1615 1623
all 1624
= 1614 20
= 1616 269
imp 1620 1627
imp 1626 1628
all 1629
all 1630
+ 1447 1360
= 1632 269
imp 1465 1633
imp 1626 1634
all 1635
all 1636
all 1637
+ 1474 1360
= 1639 269
imp 263 1640
imp 1626 1641
all 1642
all 1643
all 1644
all 1645
spec 1493 1 1494
spec 1646 1 1647
spec 1638 1 1648
spec 1631 1 1649
spec 1625 1 1650
spec 1619 20 1651
spec 3 1 1177
mp 1615 1652 1653
mp 1615 1654 1653
mp 1584 1613 1655
mp 1538 1582 1656
= 0 1535
= 8 1533
+ 726 1307
= 20 1660
+ 1660 0
= 21 1662
imp 115 1663
imp 1661 1664
= 138 8
= 144 11
imp 239 1667
imp 1666 1668
all 1669
all 1670
spec 246 8 1177
spec 1671 0 1672
spec 244 1533 1673
spec 1665 1535 1674
= 0 1660
= 1660 0
+ 1 8
spec 6 8 1177
+ 1 1296
+ 1 1307
= 1681 5
= 1307 0
+ 8 1
add0 8
law 1685
+ 8 1295
+ 20 1306
= 1688 28
= 1306 0
add0 1
law 1691
= 1306 2
spec 55 20 1177
refl 1295
law 1695
subst 1693 251 1 1694 1696
subst 1690 1614 1 1692 1697
refl 1687
law 1699
subst 1689 1295 1 1698 1700
+ 0 1306
= 1307 1702
spec 62 8 1177
refl 1296
law 1705
subst 1703 1288 8 1704 1706
subst 1683 1687 1684 1701 1707
subst 1683 1684 8 1686 1708
refl 1680
law 1710
subst 1682 1296 8 1709 1711
+ 0 1307
= 1660 1713
spec 55 0 1177
refl 1533
law 1716
subst 1714 54 1 1715 1717
subst 1677 1680 1678 1712 1718
subst 1677 1678 8 1679 1719
subst 1676 1533 8 1720 1717
mp 1659 1675 1721
+ 1288 1539
= 0 1723
= 1723 0
add0 0
law 1726
+ 0 1534
+ 8 1539
= 1729 11
= 1539 0
+ 1 1295
+ 1 1306
= 1733 5
refl 1732
law 1735
subst 1734 1295 1 1698 1736
= 1539 1702
spec 55 8 1177
refl 1534
law 1740
subst 1738 726 1 1739 1741
subst 1731 1732 1614 1737 1742
subst 1731 1614 1 1692 1743
refl 1728
law 1745
subst 1730 1534 1 1744 1746
+ 0 1539
= 1723 1748
spec 62 0 1177
refl 1535
law 1751
subst 1749 61 0 1750 1752
subst 1725 1728 2 1747 1753
subst 1725 2 0 1727 1754
subst 1724 1535 0 1755 1752
mp 1658 1722 1756
subst 1532 1536 1297 1657 1757
mp 1508 1531 1758
+ 57 179
+ 57 408
= 1761 0
+ 251 57
+ 726 1763
+ 54 1764
+ 1289 57
+ 726 1766
+ 54 1767
+ 1765 1768
+ 1764 1767
= 1770 1298
+ 1305 57
+ 251 1772
+ 1308 57
+ 251 1774
+ 1773 1775
= 1776 1310
+ 54 1773
+ 54 1775
+ 1778 1779
= 1780 1315
imp 1777 1781
imp 1615 1782
+ 1321 57
+ 1305 1784
+ 1324 57
+ 1305 1786
+ 1785 1787
= 1788 8
+ 54 1785
+ 54 1787
+ 1790 1791
= 1792 1621
imp 1789 1793
imp 1615 1794
all 1795
+ 1338 57
+ 1321 1797
+ 1341 57
+ 1321 1799
+ 1798 1800
= 1801 8
+ 54 1798
+ 54 1800
+ 1803 1804
= 1805 269
imp 1802 1806
imp 1626 1807
all 1808
all 1809
+ 1354 57
+ 1338 1811
+ 1812 123
= 1813 8
+ 54 1812
+ 1815 1360
= 1816 269
imp 1814 1817
imp 1626 1818
all 1819
all 1820
all 1821
spec 1646 1764 1647
spec 1822 1767 1823
spec 1810 1 1824
spec 1796 1298 1825
spec 1783 0 1826
mp 1615 1827 1653
+ 1763 1766
= 1829 1290
+ 1772 1774
= 1831 1309
+ 54 1772
+ 54 1774
+ 1833 1834
= 1835 1402
imp 1832 1836
imp 1615 1837
+ 1784 1786
= 1839 8
+ 54 1784
+ 54 1786
+ 1841 1842
= 1843 1621
imp 1840 1844
imp 1615 1845
all 1846
+ 1797 1799
= 1848 8
+ 54 1797
+ 54 1799
+ 1850 1851
= 1852 269
imp 1849 1853
imp 1626 1854
all 1855
all 1856
+ 1811 123
= 1858 8
+ 54 1811
+ 1860 1360
= 1861 269
imp 1859 1862
imp 1626 1863
all 1864
all 1865
all 1866
spec 1646 1763 1647
spec 1867 1766 1868
spec 1857 1 1869
spec 1847 1290 1870
spec 1838 8 1871
mp 1615 1872 1653
+ 57 57
= 1874 288
+ 54 57
+ 61 57
+ 1876 1877
= 1878 1448
imp 1875 1879
imp 1446 1880
= 1874 8
= 1878 1332
imp 1882 1883
imp 1446 1884
all 1885
= 1878 269
imp 1882 1887
imp 1458 1888
all 1889
all 1890
+ 57 123
= 1892 8
+ 1876 1466
= 1894 269
imp 1893 1895
imp 1458 1896
all 1897
all 1898
all 1899
spec 1482 57 1495
spec 1900 57 1901
spec 1891 57 1902
spec 1886 288 1903
spec 1881 20 1904
mp 1446 1905 1501
= 1874 0
s 1303
= 1908 204
refl 1908
law 1910
subst 1909 1303 57 1395 1911
addS 57 1
law 1913
subst 1907 1908 288 1912 1914
mp 1875 1906 1915
mp 1830 1873 1916
mp 1771 1828 1917
= 179 1768
= 57 1765
+ 726 1773
= 57 1921
= 408 0
+ 1921 0
= 1761 1924
imp 1923 1925
imp 1922 1926
= 57 8
= 488 0
+ 57 488
= 1930 11
imp 1929 1931
imp 1928 1932
all 1933
+ 57 20
= 1935 11
imp 239 1936
imp 1928 1937
all 1938
all 1939
spec 246 57 1177
spec 1940 179 1941
spec 1934 1765 1942
spec 1927 1768 1943
= 57 1764
= 57 0
+ 726 0
= 57 1947
imp 1946 1948
spec 256 0 1177
spec 255 57 1950
spec 1949 1764 1951
= 57 1763
= 57 252
imp 1946 1954
+ 1305 0
= 8 1956
imp 115 1957
all 1958
spec 256 8 1177
spec 1959 57 1960
spec 1955 1763 1961
= 57 57
= 57 1956
imp 1946 1964
+ 1321 0
= 8 1966
imp 115 1967
all 1968
spec 256 20 1177
spec 1969 57 1970
spec 1965 57 1971
refl 57
law 1973
mp 1963 1972 1974
mp 1953 1962 1975
mp 1945 1952 1976
mp 1920 1944 1977
= 1892 0
+ 1289 1
+ 726 1980
+ 54 1981
+ 1765 1982
+ 1764 1981
= 1984 1767
+ 1308 1
+ 251 1986
+ 1773 1987
= 1988 1775
+ 54 1987
+ 1778 1990
= 1991 1779
imp 1989 1992
imp 1615 1993
+ 1324 1
+ 1305 1995
+ 1785 1996
= 1997 8
+ 54 1996
+ 1790 1999
= 2000 1621
imp 1998 2001
imp 1615 2002
all 2003
+ 1341 1
+ 1321 2005
+ 1798 2006
= 2007 8
+ 54 2006
+ 1803 2009
= 2010 269
imp 2008 2011
imp 1626 2012
all 2013
all 2014
spec 1822 1981 1823
spec 2015 1 2016
spec 2004 1767 2017
spec 1994 0 2018
mp 1615 2019 1653
+ 1763 1980
= 2021 1766
+ 1772 1986
= 2023 1774
+ 54 1986
+ 1833 2025
= 2026 1834
imp 2024 2027
imp 1615 2028
+ 1784 1995
= 2030 8
+ 54 1995
+ 1841 2032
= 2033 1621
imp 2031 2034
imp 1615 2035
all 2036
+ 1797 2005
= 2038 8
+ 54 2005
+ 1850 2040
= 2041 269
imp 2039 2042
imp 1626 2043
all 2044
all 2045
spec 1867 1980 1868
spec 2046 1 2047
spec 2037 1766 2048
spec 2029 8 2049
mp 1615 2050 1653
+ 61 1
+ 1876 2052
= 2053 1877
imp 1304 2054
imp 1446 2055
= 1303 8
= 2053 1332
imp 2057 2058
imp 1446 2059
all 2060
= 2053 269
imp 2057 2062
imp 1458 2063
all 2064
all 2065
spec 1900 1 1901
spec 2066 57 2067
spec 2061 57 2068
spec 2056 20 2069
mp 1446 2070 1501
mp 1304 2071 1395
mp 2022 2051 2072
mp 1985 2020 2073
= 20 1982
= 123 0
= 1892 1924
imp 2076 2077
imp 1922 2078
= 138 0
+ 57 138
= 2081 11
imp 2080 2082
imp 1928 2083
all 2084
spec 1940 20 1941
spec 2085 1765 2086
spec 2079 1982 2087
mp 1920 2088 1977
+ 726 1987
= 0 2090
= 2090 0
+ 1 20
spec 6 20 1177
+ 1 1981
+ 1 1987
= 2096 5
= 1987 0
+ 1 1980
+ 1 1986
= 2100 5
= 1986 0
+ 20 1
add0 20
law 2104
= 1986 2
spec 62 20 1177
refl 1980
law 2108
subst 2106 1289 20 2107 2109
subst 2102 2103 20 2105 2110
refl 2099
law 2112
subst 2101 1980 20 2111 2113
+ 0 1986
= 1987 2115
refl 1981
law 2117
subst 2116 726 1 1739 2118
subst 2098 2099 2093 2114 2119
subst 2098 2093 20 2094 2120
refl 2095
law 2122
subst 2097 1981 20 2121 2123
+ 0 1987
= 2090 2125
refl 1982
law 2127
subst 2126 54 1 1715 2128
subst 2092 2095 2093 2124 2129
subst 2092 2093 20 2094 2130
subst 2091 1982 20 2131 2128
mp 2075 2089 2132
subst 1979 1983 1768 2074 2133
spec 249 20 1177
subst 1923 1935 1768 2134 2135
mp 1919 1978 2136
subst 1762 1769 1299 1918 2137
spec 249 179 1177
subst 1511 1760 1299 2138 2139
mp 1507 1759 2140
subst 1294 1300 1292 1506 2141
refl 1278
law 2143
subst 1293 1278 1292 2142 2144
+ 54 1534
+ 1292 2146
+ 1291 1534
= 2148 1291
+ 1312 1539
= 2150 1312
+ 54 1539
+ 1317 2152
= 2153 1317
imp 2151 2154
imp 1304 2155
+ 1308 1325
+ 2157 1548
= 2158 8
+ 61 2157
+ 54 1548
+ 2160 2161
= 2162 1332
imp 2159 2163
imp 1304 2164
all 2165
+ 1324 1342
+ 2167 1558
= 2168 8
+ 61 2167
+ 54 1558
+ 2170 2171
= 2172 269
imp 2169 2173
imp 1337 2174
all 2175
all 2176
* 57 258
+ 2178 288
+ 1341 2179
+ 2180 123
= 2181 8
+ 61 2180
+ 2183 1360
= 2184 269
imp 2182 2185
imp 1337 2186
all 2187
all 2188
all 2189
spec 1376 1291 1389
spec 2190 1534 2191
spec 2177 57 2192
spec 2166 1291 2193
spec 2156 0 2194
mp 1304 2195 1395
+ 1290 1295
= 2197 1290
+ 1309 1306
= 2199 1309
+ 1404 1587
= 2201 1404
imp 2200 2202
imp 1304 2203
+ 1325 1322
= 2205 8
+ 61 1325
+ 2207 1594
= 2208 1332
imp 2206 2209
imp 1304 2210
all 2211
+ 1342 1339
= 2213 8
+ 61 1342
+ 2215 1602
= 2216 269
imp 2214 2217
imp 1337 2218
all 2219
all 2220
+ 2179 123
= 2222 8
+ 61 2179
+ 2224 1360
= 2225 269
imp 2223 2226
imp 1337 2227
all 2228
all 2229
all 2230
spec 1376 1290 1389
spec 2231 1295 2232
spec 2221 57 2233
spec 2212 1290 2234
spec 2204 8 2235
mp 1304 2236 1395
+ 288 1
= 2238 288
+ 1448 1447
= 2240 1448
imp 2239 2241
imp 1304 2242
= 2238 8
= 2240 1332
imp 2244 2245
imp 1304 2246
all 2247
= 2240 269
imp 2244 2249
imp 1337 2250
all 2251
all 2252
+ 288 123
= 2254 8
+ 1448 1360
= 2256 269
imp 2255 2257
imp 1337 2258
all 2259
all 2260
all 2261
spec 1376 288 1389
spec 2262 1 2263
spec 2253 57 2264
spec 2248 288 2265
spec 2243 20 2266
mp 1304 2267 1395
spec 3 288 1177
mp 2239 2268 2269
mp 2198 2237 2270
mp 2149 2196 2271
= 1 2146
= 1279 1292
+ 1288 1312
= 1225 2275
= 1 0
+ 2275 0
= 1286 2278
imp 2277 2279
imp 2276 2280
= 1244 8
+ 1244 1
= 2283 11
imp 2277 2284
imp 2282 2285
all 2286
= 1264 8
+ 1264 20
= 2289 11
imp 239 2290
imp 2288 2291
all 2292
all 2293
spec 246 1279 1177
spec 2294 1 2295
spec 2287 1292 2296
spec 2281 2146 2297
= 1225 0
+ 57 1231
+ 57 1224
= 2301 0
+ 1288 1766
+ 61 2303
+ 1765 2304
+ 1764 2303
= 2306 1291
+ 1289 1774
+ 1773 2308
= 2309 1312
+ 61 2308
+ 1778 2311
= 2312 1317
imp 2310 2313
imp 1446 2314
+ 1308 1786
+ 1785 2316
= 2317 8
+ 61 2316
+ 1790 2319
= 2320 1332
imp 2318 2321
imp 1446 2322
all 2323
+ 1324 1799
+ 1798 2325
= 2326 8
+ 61 2325
+ 1803 2328
= 2329 269
imp 2327 2330
imp 1458 2331
all 2332
all 2333
+ 1815 1466
= 2335 269
imp 1814 2336
imp 1458 2337
all 2338
all 2339
all 2340
spec 1482 1764 1495
spec 2341 2303 2342
spec 2334 57 2343
spec 2324 1291 2344
spec 2315 0 2345
mp 1446 2346 1501
+ 61 1774
+ 1833 2348
= 2349 1404
imp 1832 2350
imp 1446 2351
+ 61 1786
+ 1841 2353
= 2354 1332
imp 1840 2355
imp 1446 2356
all 2357
+ 61 1799
+ 1850 2359
= 2360 269
imp 1849 2361
imp 1458 2362
all 2363
all 2364
+ 1860 1466
= 2366 269
imp 1859 2367
imp 1458 2368
all 2369
all 2370
all 2371
spec 1482 1763 1495
spec 2372 1766 2373
spec 2365 57 2374
spec 2358 1290 2375
spec 2352 8 2376
mp 1446 2377 1501
mp 1830 2378 1916
mp 2307 2347 2379
= 1231 2304
= 1224 0
= 2301 1924
imp 2382 2383
imp 1922 2384
= 1243 0
+ 57 1243
= 2387 11
imp 2386 2388
imp 1928 2389
all 2390
spec 1940 1231 1941
spec 2391 1765 2392
spec 2385 2304 2393
mp 1920 2394 1977
+ 1288 1763
+ 61 2396
+ 1982 2397
+ 1981 2396
= 2399 2303
+ 1289 1772
+ 1987 2401
= 2402 2308
+ 61 2401
+ 1990 2404
= 2405 2311
imp 2403 2406
imp 1446 2407
+ 1308 1784
+ 1996 2409
= 2410 8
+ 61 2409
+ 1999 2412
= 2413 1332
imp 2411 2414
imp 1446 2415
all 2416
+ 1324 1797
+ 2006 2418
= 2419 8
+ 61 2418
+ 2009 2421
= 2422 269
imp 2420 2423
imp 1458 2424
all 2425
all 2426
+ 2178 1
+ 1338 2428
+ 2429 123
= 2430 8
+ 54 2429
+ 2432 1466
= 2433 269
imp 2431 2434
imp 1458 2435
all 2436
all 2437
all 2438
spec 1482 1981 1495
spec 2439 2396 2440
spec 2427 57 2441
spec 2417 2303 2442
spec 2408 0 2443
mp 1446 2444 1501
+ 1980 1763
= 2446 1766
+ 1986 1772
= 2448 1774
+ 61 1772
+ 2025 2450
= 2451 2348
imp 2449 2452
imp 1446 2453
+ 1995 1784
= 2455 8
+ 61 1784
+ 2032 2457
= 2458 1332
imp 2456 2459
imp 1446 2460
all 2461
+ 2005 1797
= 2463 8
+ 61 1797
+ 2040 2465
= 2466 269
imp 2464 2467
imp 1458 2468
all 2469
all 2470
+ 2428 123
= 2472 8
+ 54 2428
+ 2474 1466
= 2475 269
imp 2473 2476
imp 1458 2477
all 2478
all 2479
all 2480
spec 1482 1980 1495
spec 2481 1763 2482
spec 2471 57 2483
spec 2462 1766 2484
spec 2454 8 2485
mp 1446 2486 1501
+ 2052 1876
= 2488 1877
imp 1446 2489
imp 1304 2490
= 1445 8
= 2488 1332
imp 2492 2493
imp 1304 2494
all 2495
= 2488 269
imp 2492 2497
imp 1337 2498
all 2499
all 2500
+ 2052 1360
= 2502 269
imp 1465 2503
imp 1337 2504
all 2505
all 2506
all 2507
spec 1376 1 1389
spec 2508 57 2509
spec 2501 57 2510
spec 2496 57 2511
spec 2491 20 2512
mp 1304 2513 1395
mp 1446 2514 1501
mp 2447 2487 2515
mp 2400 2445 2516
= 10 2397
= 123 2090
+ 2090 0
= 1224 2520
imp 1198 2521
imp 2519 2522
= 1188 0
= 1243 11
imp 2524 2525
imp 1666 2526
all 2527
= 259 8
+ 259 20
= 2530 11
imp 239 2531
imp 2529 2532
all 2533
all 2534
spec 246 20 1177
spec 2535 10 2536
spec 2528 1982 2537
spec 2523 2397 2538
mp 2075 2539 2132
+ 54 2396
+ 2541 1535
+ 2396 1534
= 2543 2396
+ 2401 1539
= 2545 2401
+ 54 2401
+ 2547 1543
= 2548 2404
imp 2546 2549
imp 1446 2550
+ 2409 1548
= 2552 8
+ 54 2409
+ 2554 1552
= 2555 1332
imp 2553 2556
imp 1446 2557
all 2558
+ 2418 1558
= 2560 8
+ 54 2418
+ 2562 1562
= 2563 269
imp 2561 2564
imp 1458 2565
all 2566
all 2567
+ 1341 1811
+ 2569 123
= 2570 8
+ 54 2569
+ 2572 1466
= 2573 269
imp 2571 2574
imp 1458 2575
all 2576
all 2577
all 2578
spec 1482 2396 1495
spec 2579 1534 2580
spec 2568 57 2581
spec 2559 2396 2582
spec 2551 0 2583
mp 1446 2584 1501
+ 1763 1295
= 2586 1763
+ 1772 1306
= 2588 1772
+ 2450 1587
= 2590 2450
imp 2589 2591
imp 1304 2592
+ 1784 1322
= 2594 8
+ 2457 1594
= 2596 1332
imp 2595 2597
imp 1304 2598
all 2599
+ 1797 1339
= 2601 8
+ 2465 1602
= 2603 269
imp 2602 2604
imp 1337 2605
all 2606
all 2607
+ 61 1811
+ 2609 1360
= 2610 269
imp 1859 2611
imp 1337 2612
all 2613
all 2614
all 2615
spec 1376 1763 1389
spec 2616 1295 2617
spec 2608 57 2618
spec 2600 1763 2619
spec 2593 8 2620
mp 1304 2621 1395
+ 1876 1447
= 2623 1876
imp 1304 2624
imp 1615 2625
= 2623 1621
imp 2057 2627
imp 1615 2628
all 2629
= 2623 269
imp 2057 2631
imp 1626 2632
all 2633
all 2634
+ 1876 1360
= 2636 269
imp 1893 2637
imp 1626 2638
all 2639
all 2640
all 2641
spec 1646 57 1647
spec 2642 1 2643
spec 2635 1 2644
spec 2630 57 2645
spec 2626 20 2646
mp 1615 2647 1653
mp 1304 2648 1395
mp 2587 2622 2649
mp 2544 2585 2650
= 9 2541
+ 726 2401
= 179 2653
+ 2653 0
= 1178 2655
imp 115 2656
imp 2654 2657
= 408 8
= 1188 11
imp 239 2660
imp 2659 2661
all 2662
= 488 8
+ 488 20
= 2665 11
imp 239 2666
imp 2664 2667
all 2668
all 2669
spec 246 9 1177
spec 2670 0 2671
spec 2663 2541 2672
spec 2658 1535 2673
= 179 0
+ 57 8
= 1935 0
+ 1765 1533
+ 1764 1296
= 2679 2396
+ 1773 1307
= 2681 2401
+ 1778 1542
= 2683 2547
imp 2682 2684
imp 1615 2685
+ 1785 1323
= 2687 8
+ 1790 1551
= 2689 1621
imp 2688 2690
imp 1615 2691
all 2692
+ 1798 1340
= 2694 8
+ 1803 1561
= 2696 269
imp 2695 2697
imp 1626 2698
all 2699
all 2700
spec 1822 1296 1823
spec 2701 1 2702
spec 2693 2396 2703
spec 2686 0 2704
mp 1615 2705 1653
+ 1833 1401
= 2707 2450
imp 2589 2708
imp 1446 2709
+ 1841 1410
= 2711 1332
imp 2595 2712
imp 1446 2713
all 2714
+ 1850 1419
= 2716 269
imp 2602 2717
imp 1458 2718
all 2719
all 2720
spec 2372 1295 2373
spec 2721 57 2722
spec 2715 1763 2723
spec 2710 8 2724
mp 1446 2725 1501
mp 2587 2726 2649
mp 2680 2706 2727
= 1935 1924
imp 239 2729
imp 1922 2730
= 1892 11
imp 2076 2732
imp 1928 2733
all 2734
spec 1940 8 1941
spec 2735 1765 2736
spec 2731 1533 2737
mp 1920 2738 1977
mp 1659 2739 1721
subst 2677 2678 2541 2728 2740
spec 249 8 1177
subst 2675 2676 2541 2741 2742
mp 2652 2674 2743
mp 1658 2744 1756
subst 1198 2542 2397 2651 2745
mp 2518 2540 2746
subst 2382 2398 2304 2517 2747
mp 2381 2395 2748
subst 2302 2305 1292 2380 2749
spec 249 1231 1177
subst 2299 2300 1292 2750 2751
mp 2274 2298 2752
= 1 1534
= 1 1947
imp 2277 2755
spec 255 1 1950
spec 2756 1534 2757
= 1 1295
= 1 252
imp 2277 2760
spec 1959 1 1960
spec 2761 1295 2762
= 1 1
= 1 1956
imp 2277 2765
spec 1969 1 1970
spec 2766 1 2767
refl 1
law 2769
mp 2764 2768 2770
mp 2759 2763 2771
mp 2754 2758 2772
mp 2273 2753 2773
subst 1287 2147 1292 2272 2774
subst 1287 1292 1278 2145 2775
mp 1284 1285 2776
intro 2777
mp 1242 1282 2778
= 22 123
imp 2780 95
all 2781
imp 2782 95
+ 240 0
= 2784 138
imp 2785 95
all 2786
imp 2787 95
+ 138 8
= 1251 2789
imp 2790 95
all 2791
imp 2792 95
imp 1215 2793
imp 2788 2794
+ 262 0
= 2796 259
imp 2797 95
all 2798
imp 2799 95
+ 1522 0
+ 259 8
= 2801 2802
imp 2803 95
all 2804
imp 2805 95
imp 119 2806
imp 2800 2807
all 2808
+ 259 138
+ 2810 0
= 2811 123
imp 2812 95
all 2813
imp 2814 95
+ 2810 20
+ 2816 0
= 2817 146
imp 2818 95
all 2819
imp 2820 95
imp 119 2821
imp 2815 2822
all 2823
all 2824
spec 155 11 1177
spec 2825 20 2826
spec 2809 1277 2827
spec 2795 10 2828
= 2784 8
imp 2830 95
all 2831
imp 2832 95
imp 1532 2833
spec 121 11 1177
spec 2834 20 2835
mp 212 2836 1177
mp 2783 2829 2837
mp 1208 2838 1177
mp 1238 2779 2839
mp 1230 1232 2840
intro 2841
mp 1209 1223 2842
mp 1187 1202 2843
s 1178
+ 2845 0
= 2846 408
imp 2847 95
all 2848
imp 2849 95
imp 2850 95
s 1188
+ 2852 0
= 2853 8
imp 2854 95
all 2855
imp 2856 95
imp 2857 95
imp 2858 1197
spec 236 10 1177
spec 2859 179 2860
+ 21 408
s 2862
+ 2863 0
= 2864 2862
imp 2865 95
all 2866
imp 2867 95
+ 11 179
spec 192 2869 1177
+ 123 2845
+ 2871 0
= 2872 2862
imp 2873 95
all 2874
imp 2875 95
= 2864 2871
imp 2877 95
all 2878
imp 2879 95
+ 240 488
s 2881
+ 2882 0
+ 138 2852
= 2883 2884
imp 2885 95
all 2886
imp 2887 95
+ 2884 0
= 2889 8
imp 2890 95
all 2891
imp 2892 95
= 2883 8
imp 2894 95
all 2895
imp 2896 95
imp 2893 2897
imp 2888 2898
+ 262 490
s 2900
+ 2901 0
= 2902 20
imp 2903 95
all 2904
imp 2905 95
= 2902 8
imp 2907 95
all 2908
imp 2909 95
imp 119 2910
imp 2906 2911
all 2912
s 10
+ 20 2914
s 2869
spec 136 2916 1177
spec 2913 2915 2917
spec 2899 2869 2918
+ 2916 1
= 2920 2915
spec 2878 1 1177
+ 2863 1
= 2923 0
= 0 2871
= 2871 0
+ 251 288
+ 1288 2927
+ 61 2928
+ 1982 2929
+ 1981 2928
= 2931 1291
+ 1305 288
+ 1289 2933
+ 1987 2934
= 2935 1312
+ 61 2934
+ 1990 2937
= 2938 1317
imp 2936 2939
imp 1446 2940
+ 1321 288
+ 1308 2942
+ 1996 2943
= 2944 8
+ 61 2943
+ 1999 2946
= 2947 1332
imp 2945 2948
imp 1446 2949
all 2950
+ 1338 288
+ 1324 2952
+ 2006 2953
= 2954 8
+ 61 2953
+ 2009 2956
= 2957 269
imp 2955 2958
imp 1458 2959
all 2960
all 2961
spec 2439 2928 2440
spec 2962 57 2963
spec 2951 1291 2964
spec 2941 0 2965
mp 1446 2966 1501
+ 1980 2927
= 2968 1290
+ 1986 2933
= 2970 1309
+ 61 2933
+ 2025 2972
= 2973 1404
imp 2971 2974
imp 1446 2975
+ 1995 2942
= 2977 8
+ 61 2942
+ 2032 2979
= 2980 1332
imp 2978 2981
imp 1446 2982
all 2983
+ 2005 2952
= 2985 8
+ 61 2952
+ 2040 2987
= 2988 269
imp 2986 2989
imp 1458 2990
all 2991
all 2992
spec 2481 2927 2482
spec 2993 57 2994
spec 2984 1290 2995
spec 2976 8 2996
mp 1446 2997 1501
+ 54 288
+ 2052 2999
= 3000 1448
imp 1444 3001
imp 1304 3002
= 3000 1332
imp 1453 3004
imp 1304 3005
all 3006
= 3000 269
imp 1453 3008
imp 1337 3009
all 3010
all 3011
spec 2508 288 2509
spec 3012 57 3013
spec 3007 288 3014
spec 3003 20 3015
mp 1304 3016 1395
mp 1444 3017 1503
mp 2969 2998 3018
mp 2932 2967 3019
= 2914 2929
= 2845 0
= 2871 2520
imp 3022 3023
imp 2519 3024
= 2852 0
= 2884 11
imp 3026 3027
imp 1666 3028
all 3029
spec 2535 2914 2536
spec 3030 1982 3031
spec 3025 2929 3032
mp 2075 3033 2132
+ 57 10
+ 57 1178
= 3036 0
+ 1765 2397
+ 1764 2396
= 3039 2928
+ 1773 2401
= 3041 2934
+ 1778 2404
= 3043 2937
imp 3042 3044
imp 1446 3045
+ 1785 2409
= 3047 8
+ 1790 2412
= 3049 1332
imp 3048 3050
imp 1446 3051
all 3052
+ 1798 2418
= 3054 8
+ 1803 2421
= 3056 269
imp 3055 3057
imp 1458 3058
all 3059
all 3060
spec 2341 2396 2342
spec 3061 57 3062
spec 3053 2928 3063
spec 3046 0 3064
mp 1446 3065 1501
+ 1763 1763
= 3067 2927
+ 1772 1772
= 3069 2933
+ 1833 2450
= 3071 2972
imp 3070 3072
imp 1446 3073
+ 1784 1784
= 3075 8
+ 1841 2457
= 3077 1332
imp 3076 3078
imp 1446 3079
all 3080
+ 1797 1797
= 3082 8
+ 1850 2465
= 3084 269
imp 3083 3085
imp 1458 3086
all 3087
all 3088
spec 2372 1763 2373
spec 3089 57 3090
spec 3081 2927 3091
spec 3074 8 3092
mp 1446 3093 1501
+ 1876 1876
= 3095 2999
imp 1875 3096
imp 1615 3097
= 3095 1621
imp 1882 3099
imp 1615 3100
all 3101
= 3095 269
imp 1882 3103
imp 1626 3104
all 3105
all 3106
spec 2642 57 2643
spec 3107 1 3108
spec 3102 288 3109
spec 3098 20 3110
mp 1615 3111 1653
mp 1875 3112 1915
mp 3068 3094 3113
mp 3040 3066 3114
= 3036 1924
imp 1198 3116
imp 1922 3117
+ 57 1188
= 3119 11
imp 2524 3120
imp 1928 3121
all 3122
spec 1940 10 1941
spec 3123 1765 3124
spec 3118 2397 3125
mp 1920 3126 1977
mp 2518 3127 2746
subst 3037 3038 2929 3115 3128
spec 249 10 1177
subst 3022 3035 2929 3129 3130
mp 3021 3034 3131
subst 2926 2930 1292 3020 3132
refl 2915
law 3134
subst 2925 2915 1292 3133 3135
= 2916 1292
= 2863 2275
= 2923 2278
imp 2277 3139
imp 3138 3140
= 2882 8
+ 2882 1
= 3143 11
imp 2277 3144
imp 3142 3145
all 3146
= 2901 8
+ 2901 20
= 3149 11
imp 239 3150
imp 3148 3151
all 3152
all 3153
spec 246 2916 1177
spec 3154 1 3155
spec 3147 1292 3156
spec 3141 2146 3157
= 2863 0
+ 57 2869
+ 57 2862
= 3161 0
= 2869 2304
= 2862 0
= 3161 1924
imp 3164 3165
imp 1922 3166
= 2881 0
+ 57 2881
= 3169 11
imp 3168 3170
imp 1928 3171
all 3172
spec 1940 2869 1941
spec 3173 1765 3174
spec 3167 2304 3175
mp 1920 3176 1977
+ 1297 1768
+ 1296 1767
= 3179 2303
+ 1307 1775
= 3181 2308
+ 1314 1779
= 3183 2311
imp 3182 3184
imp 1304 3185
+ 1323 1787
= 3187 8
+ 1329 1791
= 3189 1332
imp 3188 3190
imp 1304 3191
all 3192
+ 1340 1800
= 3194 8
+ 1346 1804
= 3196 269
imp 3195 3197
imp 1337 3198
all 3199
all 3200
spec 1367 1767 1390
spec 3201 57 3202
spec 3193 2303 3203
spec 3186 0 3204
mp 1304 3205 1395
+ 1295 1766
= 3207 1766
+ 1306 1774
= 3209 1774
+ 1401 1834
= 3211 2348
imp 3210 3212
imp 1304 3213
+ 1322 1786
= 3215 8
+ 1410 1842
= 3217 1332
imp 3216 3218
imp 1304 3219
all 3220
+ 1339 1799
= 3222 8
+ 1419 1851
= 3224 269
imp 3223 3225
imp 1337 3226
all 3227
all 3228
spec 1436 1766 1437
spec 3229 57 3230
spec 3221 1766 3231
spec 3214 8 3232
mp 1304 3233 1395
+ 1447 1877
= 3235 1877
imp 1446 3236
imp 1446 3237
= 3235 1332
imp 2492 3239
imp 1446 3240
all 3241
= 3235 269
imp 2492 3243
imp 1458 3244
all 3245
all 3246
spec 1473 57 1496
spec 3247 57 3248
spec 3242 57 3249
spec 3238 20 3250
mp 1446 3251 1501
mp 1446 3252 1501
mp 3208 3234 3253
mp 3180 3206 3254
= 2862 1512
imp 1923 3256
imp 1510 3257
= 2881 11
imp 1929 3259
imp 1516 3260
all 3261
spec 1527 179 1528
spec 3262 1297 3263
spec 3258 1768 3264
mp 1508 3265 1758
mp 1919 3266 2136
subst 3164 3178 2304 3255 3267
mp 3163 3177 3268
subst 3162 2305 1292 2380 3269
spec 249 2869 1177
subst 3159 3160 1292 3270 3271
mp 3137 3158 3272
mp 2273 3273 2773
subst 2924 2147 1292 2272 3274
subst 2924 1292 2915 3136 3275
mp 2921 2922 3276
intro 3277
mp 2880 2919 3278
= 124 21
imp 3280 95
all 3281
imp 3282 95
= 139 240
imp 3284 95
all 3285
imp 3286 95
+ 240 8
= 2889 3288
imp 3289 95
all 3290
imp 3291 95
imp 2857 3292
imp 3287 3293
+ 259 0
= 3295 262
imp 3296 95
all 3297
imp 3298 95
+ 2530 0
+ 262 8
= 3300 3301
imp 3302 95
all 3303
imp 3304 95
imp 119 3305
imp 3299 3306
all 3307
+ 258 0
= 3309 123
imp 3310 95
all 3311
imp 3312 95
+ 258 20
+ 3314 0
= 3315 146
imp 3316 95
all 3317
imp 3318 95
imp 119 3319
imp 3313 3320
all 3321
all 3322
spec 155 20 1177
spec 3323 11 3324
spec 3308 2914 3325
spec 3294 179 3326
= 20 11
= 139 8
imp 3329 95
all 3330
imp 3331 95
imp 2076 3332
spec 121 20 1177
spec 3333 11 3334
= 0 21
refl 11
law 3337
subst 3336 11 20 1177 3338
mp 3328 3335 3339
mp 3283 3327 3340
mp 2850 3341 1177
mp 2876 3279 3342
mp 2868 2870 3343
intro 3344
mp 2851 2861 3345
mp 1182 2844 3346
intro 3347
gen 3348
gen 3349
gen 3350
mp 1176 1177 3351
+ 20 9
= 510 3353
imp 3354 95
all 3355
imp 3356 95
+ 3353 0
= 3358 408
imp 3359 95
all 3360
imp 3361 95
+ 123 179
+ 3363 0
= 3364 8
imp 3365 95
all 3366
imp 3367 95
= 11 3363
imp 3369 95
all 3370
imp 3371 95
= 3353 0
imp 3372 3373
imp 3368 3374
spec 225 986 1177
spec 3375 179 3376
= 1204 3353
imp 3378 95
all 3379
imp 3380 95
imp 3381 95
spec 1221 986 1222
+ 123 3353
s 3384
+ 3385 0
= 3386 3384
imp 3387 95
all 3388
imp 3389 95
+ 20 986
spec 192 3391 1177
= 1234 3384
imp 3393 95
all 3394
imp 3395 95
= 3386 1233
imp 3397 95
all 3398
imp 3399 95
+ 138 3363
s 3401
+ 3402 0
= 3403 1246
imp 3404 95
all 3405
imp 3406 95
= 3403 8
imp 3408 95
all 3409
imp 3410 95
imp 1255 3411
imp 3407 3412
+ 138 408
+ 259 3414
s 3415
+ 3416 0
= 3417 20
imp 3418 95
all 3419
imp 3420 95
= 3417 8
imp 3422 95
all 3423
imp 3424 95
imp 119 3425
imp 3421 3426
all 3427
s 3391
spec 136 3429 1177
spec 3428 1278 3430
spec 3413 3391 3431
+ 3429 1
= 3433 1278
spec 3398 1 1177
+ 3385 1
= 3436 0
= 3429 1292
= 3385 2275
= 3436 2278
imp 2277 3440
imp 3439 3441
= 3402 8
+ 3402 1
= 3444 11
imp 2277 3445
imp 3443 3446
all 3447
= 3416 8
+ 3416 20
= 3450 11
imp 239 3451
imp 3449 3452
all 3453
all 3454
spec 246 3429 1177
spec 3455 1 3456
spec 3448 1292 3457
spec 3442 2146 3458
= 3385 0
+ 57 3391
+ 57 3384
= 3462 0
= 3391 2304
= 3384 0
= 3462 1924
imp 3465 3466
imp 1922 3467
= 3401 0
+ 57 3401
= 3470 11
imp 3469 3471
imp 1928 3472
all 3473
spec 1940 3391 1941
spec 3474 1765 3475
spec 3468 2304 3476
mp 1920 3477 1977
= 986 2397
= 3384 2520
imp 3373 3480
imp 2519 3481
= 3363 0
= 3401 11
imp 3483 3484
imp 1666 3485
all 3486
spec 2535 986 2536
spec 3487 1982 3488
spec 3482 2397 3489
mp 2075 3490 2132
+ 61 1764
+ 1533 3492
+ 1296 1764
= 3494 2396
+ 1307 1773
= 3496 2401
+ 61 1773
+ 1542 3498
= 3499 2404
imp 3497 3500
imp 1446 3501
+ 1323 1785
= 3503 8
+ 61 1785
+ 1551 3505
= 3506 1332
imp 3504 3507
imp 1446 3508
all 3509
+ 1340 1798
= 3511 8
+ 61 1798
+ 1561 3513
= 3514 269
imp 3512 3515
imp 1458 3516
all 3517
all 3518
spec 1576 1764 1577
spec 3519 57 3520
spec 3510 2396 3521
spec 3502 0 3522
mp 1446 3523 1501
+ 1295 1763
= 3525 1763
+ 1306 1772
= 3527 1772
+ 1401 1833
= 3529 2450
imp 3528 3530
imp 1304 3531
+ 1322 1784
= 3533 8
+ 1410 1841
= 3535 1332
imp 3534 3536
imp 1304 3537
all 3538
+ 1339 1797
= 3540 8
+ 1419 1850
= 3542 269
imp 3541 3543
imp 1337 3544
all 3545
all 3546
spec 1436 1763 1437
spec 3547 57 3548
spec 3539 1763 3549
spec 3532 8 3550
mp 1304 3551 1395
+ 1447 1876
= 3553 1876
imp 1446 3554
imp 1615 3555
= 3553 1621
imp 2492 3557
imp 1615 3558
all 3559
= 3553 269
imp 2492 3561
imp 1626 3562
all 3563
all 3564
spec 1638 57 1648
spec 3565 1 3566
spec 3560 57 3567
spec 3556 20 3568
mp 1615 3569 1653
mp 1446 3570 1501
mp 3526 3552 3571
mp 3495 3524 3572
= 204 3492
= 9 0
= 3353 1662
imp 3575 3576
imp 1661 3577
= 3363 11
imp 2675 3579
imp 238 3580
all 3581
spec 1671 204 1672
spec 3582 1533 3583
spec 3578 3492 3584
mp 1659 3585 1721
= 2676 0
+ 1765 1535
+ 1764 1534
= 3589 1764
+ 1773 1539
= 3591 1773
+ 1778 1543
= 3593 3498
imp 3592 3594
imp 1446 3595
+ 1785 1548
= 3597 8
+ 1790 1552
= 3599 1332
imp 3598 3600
imp 1446 3601
all 3602
+ 1798 1558
= 3604 8
+ 1803 1562
= 3606 269
imp 3605 3607
imp 1458 3608
all 3609
all 3610
spec 2341 1534 2342
spec 3611 57 3612
spec 3603 1764 3613
spec 3596 0 3614
mp 1446 3615 1501
+ 1833 1587
= 3617 1833
imp 2589 3618
imp 1615 3619
+ 1841 1594
= 3621 1621
imp 2595 3622
imp 1615 3623
all 3624
+ 1850 1602
= 3626 269
imp 2602 3627
imp 1626 3628
all 3629
all 3630
spec 1867 1295 1868
spec 3631 1 3632
spec 3625 1763 3633
spec 3620 8 3634
mp 1615 3635 1653
mp 2587 3636 2649
mp 3590 3616 3637
= 2676 1924
imp 115 3639
imp 1922 3640
spec 1940 0 1941
spec 1939 1765 3642
spec 3641 1535 3643
mp 1920 3644 1977
mp 1658 3645 1756
subst 3587 3588 3492 3638 3646
spec 249 0 1177
subst 3575 248 3492 3647 3648
mp 3574 3586 3649
subst 3373 3493 2397 3573 3650
mp 3479 3491 3651
subst 3465 2398 2304 2517 3652
mp 3464 3478 3653
subst 3463 2305 1292 2380 3654
spec 249 3391 1177
subst 3460 3461 1292 3655 3656
mp 3438 3459 3657
mp 2273 3658 2773
subst 3437 2147 1292 2272 3659
subst 3437 1292 1278 2145 3660
mp 3434 3435 3661
intro 3662
mp 3400 3432 3663
spec 2795 986 2828
mp 2783 3665 2837
mp 3381 3666 1177
mp 3396 3664 3667
mp 3390 3392 3668
intro 3669
mp 3382 3383 3670
mp 3362 3377 3671
s 3353
+ 3673 0
= 3674 408
imp 3675 95
all 3676
imp 3677 95
imp 3678 95
s 3363
+ 3680 0
= 3681 8
imp 3682 95
all 3683
imp 3684 95
imp 3685 95
imp 3686 3372
spec 236 986 1177
spec 3687 179 3688
+ 123 3673
+ 3690 0
= 3691 2862
imp 3692 95
all 3693
imp 3694 95
= 2864 3690
imp 3696 95
all 3697
imp 3698 95
+ 138 3680
= 2883 3700
imp 3701 95
all 3702
imp 3703 95
+ 3700 0
= 3705 8
imp 3706 95
all 3707
imp 3708 95
imp 3709 2897
imp 3704 3710
s 986
+ 20 3712
spec 2913 3713 2917
spec 3711 2869 3714
= 2920 3713
spec 3697 1 1177
= 0 3690
= 3690 0
= 3712 2929
= 3673 0
= 3690 2520
imp 3721 3722
imp 2519 3723
= 3680 0
= 3700 11
imp 3725 3726
imp 1666 3727
all 3728
spec 2535 3712 2536
spec 3729 1982 3730
spec 3724 2929 3731
mp 2075 3732 2132
+ 57 986
+ 57 3353
= 3735 0
= 3735 1924
imp 3373 3737
imp 1922 3738
+ 57 3363
= 3740 11
imp 3483 3741
imp 1928 3742
all 3743
spec 1940 986 1941
spec 3744 1765 3745
spec 3739 2397 3746
mp 1920 3747 1977
mp 3479 3748 3651
subst 3736 3038 2929 3115 3749
spec 249 986 1177
subst 3721 3734 2929 3750 3751
mp 3720 3733 3752
subst 3719 2930 1292 3020 3753
refl 3713
law 3755
subst 3718 3713 1292 3754 3756
subst 2924 1292 3713 3757 3275
mp 3716 3717 3758
intro 3759
mp 3699 3715 3760
= 3705 3288
imp 3762 95
all 3763
imp 3764 95
imp 3685 3765
imp 3287 3766
spec 3308 3712 3325
spec 3767 179 3768
mp 3283 3769 3340
mp 3678 3770 1177
mp 3695 3761 3771
mp 2868 2870 3772
intro 3773
mp 3679 3689 3774
mp 3357 3672 3775
intro 3776
gen 3777
gen 3778
gen 3779
mp 991 1177 3780
= 123 318
imp 3782 95
all 3783
imp 3784 95
imp 3785 95
add0 57
law 3787
= 8 57
= 20 57
= 21 248
imp 115 3791
imp 3790 3792
spec 244 57 1673
spec 3793 1 3794
imp 289 541
= 301 138
imp 3797 95
all 3798
imp 3799 95
imp 3800 95
imp 299 3801
imp 3802 95
imp 295 3803
imp 3804 95
imp 3796 3805
imp 3806 95
imp 3807 313
all 3808
imp 3786 3809
imp 3809 3786
imp 3811 95
imp 3810 3812
spec 890 20 1177
mp 3810 1177 1177
intro 3815
intro 3816
mp 3813 3814 3817
intro 3818
dne 3819
mp 3786 3820 1177
spec 3808 8 3821
mp 1009 3822 1177
mp 3789 3795 3823
= 0 1013
imp 289 3825
+ 138 57
= 301 3827
imp 3828 95
all 3829
imp 3830 95
imp 3831 95
imp 299 3832
imp 3833 95
imp 295 3834
imp 3835 95
imp 3826 3836
imp 3837 95
imp 3838 202
= 1013 318
imp 3840 95
all 3841
imp 3842 95
all 3839
imp 3843 3844
imp 3844 3843
imp 3846 95
imp 3845 3847
spec 881 1010 1177
mp 3845 1177 1177
intro 3850
intro 3851
mp 3848 3849 3852
intro 3853
dne 3854
imp 3843 3786
imp 3786 3843
imp 3857 95
imp 3856 3858
spec 962 20 1177
mp 3857 1177 1177
intro 3861
intro 3862
mp 3859 3860 3863
intro 3864
dne 3865
mp 3786 3866 1177
mp 3843 3855 3867
spec 3839 0 3868
mp 1024 3869 1177
mp 202 3824 3870
subst 1532 1303 57 3788 3871
mp 1025 1177 3872
intro 3873
= 21 5
imp 115 3875
imp 445 3876
spec 244 1 1673
spec 3877 57 3878
imp 3807 202
all 3880
imp 3785 3881
imp 3881 3785
imp 3883 95
imp 3882 3884
spec 881 20 1177
mp 3882 1177 1177
intro 3887
intro 3888
mp 3885 3886 3889
intro 3890
dne 3891
mp 3785 3892 1177
spec 3880 8 3893
mp 1009 3894 1177
mp 446 3879 3895
imp 3838 313
imp 3843 95
all 3897
imp 3898 3899
imp 3899 3898
imp 3901 95
imp 3900 3902
spec 890 1010 1177
mp 3900 1177 1177
intro 3905
intro 3906
mp 3903 3904 3907
intro 3908
dne 3909
mp 3856 1177 1177
intro 3911
intro 3912
mp 3859 3860 3913
intro 3914
dne 3915
mp 3843 3916 1177
mp 3785 3917 1177
intro 3918
mp 3898 3910 3919
spec 3897 0 3920
mp 1024 3921 1177
mp 313 3896 3922
subst 1532 1445 57 1501 3923
mp 1025 1177 3924
intro 3925
mp 3786 3874 3926
intro 3927
dne 3928
intro 3929
intro 3930
gen 3931
gen 3932
gen 3933
mp 1030 1177 3934
spec 281 0 1177
spec 280 57 3936
mp 309 1177 1177
intro 3938
intro 3939
mp 311 1177 3940
intro 3941
dne 3942
spec 286 57 1177
mp 295 3943 3944
mp 299 1177 1177
intro 3946
intro 3947
mp 307 3945 3948
intro 3949
dne 3950
mp 299 3937 3951
intro 3952
gen 3953
gen 3954
mp 1036 1177 3955
+ 20 897
+ 1 300
= 3957 3958
imp 3959 95
all 3960
imp 3961 95
imp 3962 95
all 3963
imp 3964 95
+ 123 75
+ 1 76
= 3966 3967
imp 3968 95
all 3969
imp 3970 95
imp 3971 95
all 3972
imp 3973 95
imp 580 202
all 3975
imp 405 3976
imp 3974 3977
spec 873 0 1177
spec 872 1 3979
spec 3978 288 3980
imp 326 3965
spec 646 288 1177
spec 3982 0 3983
spec 331 0 1177
mp 327 1177 1177
intro 3986
intro 3987
mp 330 3985 3988
intro 3989
dne 3990
mp 322 3991 1177
mp 326 3984 3992
mp 3965 3981 3993
spec 293 57 1177
= 0 288
= 0 1874
subst 1909 1303 57 3788 1911
subst 1907 1908 288 3998 1914
refl 1874
law 4000
subst 3997 1874 288 3999 4001
refl 288
law 4003
subst 3996 288 1874 4002 4004
mp 1875 3995 4005
intro 4006
mp 295 3994 4007
intro 4008
mp 877 1177 4009
mp 328 1177 1177
intro 4011
intro 4012
mp 330 3985 4013
intro 4014
dne 4015
imp 3965 326
spec 376 288 1177
spec 4017 0 4018
imp 312 95
all 4020
spec 601 0 1177
spec 600 288 4022
= 898 3958
imp 4024 95
all 4025
imp 4026 95
imp 4027 95
all 4028
imp 4029 95
+ 138 897
= 4031 899
imp 4032 95
all 4033
imp 4034 95
imp 4035 95
all 4036
imp 4037 95
imp 289 568
= 301 123
imp 4040 95
all 4041
imp 4042 95
imp 4043 95
imp 299 4044
imp 4045 95
imp 295 4046
imp 4047 95
imp 4039 4048
imp 4049 95
imp 4050 202
spec 4051 0 1177
mp 312 4052 1177
+ 123 300
= 3957 4054
imp 4055 95
all 4056
imp 4057 95
imp 4058 95
all 4059
imp 4060 95
imp 906 4061
all 4062
spec 400 288 1177
spec 4063 0 4064
spec 4062 8 4065
+ 138 300
= 3957 4067
imp 4068 95
all 4069
imp 4070 95
imp 4071 95
all 4072
imp 4073 95
imp 4050 4074
+ 259 339
= 362 4076
imp 4077 95
all 4078
imp 4079 95
imp 4080 95
all 4081
imp 4082 95
imp 867 4083
all 4084
spec 591 8 1177
spec 4085 288 4086
spec 4075 0 4087
mp 312 4088 1177
mp 4061 4066 4089
subst 4038 0 1 4053 4090
mp 4030 1177 4091
intro 4092
gen 4093
mp 4021 4023 4094
intro 4095
dne 4096
mp 3965 4019 4097
mp 326 4016 4098
intro 4099
mp 878 4010 4100
intro 4101
gen 4102
mp 882 1177 4103
imp 4050 314
spec 316 8 1177
spec 4105 0 4106
mp 312 4107 1177
= 300 20
imp 4109 95
all 4110
imp 4111 95
imp 910 4112
imp 4112 910
imp 4114 95
imp 4113 4115
spec 331 8 1177
mp 4114 1177 1177
intro 4118
intro 4119
mp 4116 4117 4120
intro 4121
dne 4122
imp 202 4112
imp 4112 202
imp 4125 95
imp 4124 4126
= 300 123
imp 4128 95
all 4129
imp 4130 95
imp 202 4131
imp 4131 202
imp 4133 95
imp 4132 4134
imp 4135 95
imp 4050 4136
= 76 138
imp 4138 95
all 4139
imp 4140 95
imp 202 4141
imp 4141 202
imp 4143 95
imp 4142 4144
imp 4145 95
imp 867 4146
all 4147
spec 845 8 1177
spec 4148 288 4149
spec 4137 0 4150
mp 312 4151 1177
mp 4124 1177 1177
intro 4153
intro 4154
mp 4127 4152 4155
intro 4156
dne 4157
mp 202 4158 1177
mp 4112 4123 4159
mp 910 1177 4160
intro 4161
mp 203 4108 4162
intro 4163
gen 4164
intro 4165
mp 886 1177 4166
= 1 57
= 248 57
imp 4169 95
all 4170
imp 4171 95
imp 2277 95
imp 405 4173
spec 200 1 1177
spec 4174 57 4175
spec 286 1 1177
mp 4172 4176 4177
imp 4050 313
spec 4179 0 1177
mp 312 4180 1177
all 4051
imp 910 4182
imp 4182 910
imp 4184 95
imp 4183 4185
spec 881 8 1177
mp 4183 1177 1177
intro 4188
intro 4189
mp 4186 4187 4190
intro 4191
dne 4192
mp 910 4193 1177
spec 4051 0 4194
mp 312 4195 1177
refl 0
law 4197
subst 290 0 1 4196 4198
subst 2277 0 57 4181 4199
mp 4168 4178 4200
mp 95 1177 4201
intro 4202
gen 4203
mp 4021 4023 4204
intro 4205
dne 4206
intro 4207
intro 4208
mp 887 4167 4209
intro 4210
gen 4211
mp 891 1177 4212
imp 446 2764
+ 76 1
= 4215 1
imp 4216 95
all 4217
imp 4218 95
imp 4219 95
imp 478 4220
imp 4221 95
imp 478 4222
imp 4223 95
imp 4214 4224
imp 4225 95
= 802 1
imp 4227 95
all 4228
imp 4229 95
imp 4230 95
imp 687 4231
imp 4232 95
imp 451 4233
imp 4234 95
imp 447 4235
imp 4236 95
imp 445 202
= 543 1
imp 4239 95
all 4240
imp 4241 95
imp 4242 95
imp 430 4243
imp 4244 95
imp 451 4245
imp 4246 95
imp 4238 4247
imp 4248 95
imp 4249 115
imp 4237 4250
= 123 1
imp 4252 446
= 248 138
imp 4254 95
all 4255
imp 4256 95
= 180 138
imp 4258 95
all 4259
imp 4260 95
+ 380 20
= 4262 1
imp 4263 95
all 4264
imp 4265 95
imp 4266 95
imp 4261 4267
imp 4268 95
imp 4257 4269
imp 4270 95
imp 4253 4271
imp 4272 95
imp 4252 202
+ 380 8
= 4275 1
imp 4276 95
all 4277
imp 4278 95
imp 4279 95
imp 455 4280
imp 4281 95
imp 4257 4282
imp 4283 95
imp 4274 4284
imp 4285 95
imp 4286 115
imp 4273 4287
all 4288
all 4251
all 4290
spec 818 1 1177
spec 4291 8 4292
spec 4289 0 4293
spec 4251 1 4294
mp 830 4295 1177
intro 2770
mp 4214 1177 4297
mp 478 1177 1177
* 8 1
+ 4300 1
= 4301 1
spec 4217 1 1177
* 20 1
+ 4304 1
= 4305 0
= 4305 2
mul0 8
law 4308
refl 4301
law 4310
subst 4307 4300 1 4309 4311
subst 4306 1614 1 1692 4312
mp 4302 4303 4313
intro 4314
mp 4219 4299 4315
intro 4316
intro 4317
mp 4223 4298 4318
intro 4319
mp 4226 4296 4320
intro 4321
gen 4322
gen 4323
mp 833 1177 4324
= 170 488
imp 4326 95
all 4327
imp 4328 95
= 489 146
imp 4330 95
all 4331
imp 4332 95
+ 490 0
= 4334 8
imp 4335 95
all 4336
imp 4337 95
= 11 490
imp 4339 95
all 4340
imp 4341 95
imp 4342 1929
imp 4338 4343
spec 225 408 1177
spec 4344 28 4345
s 146
+ 4347 0
= 4348 488
imp 4349 95
all 4350
imp 4351 95
imp 4352 95
s 144
+ 4354 0
= 4355 8
imp 4356 95
all 4357
imp 4358 95
imp 4359 95
= 11 144
imp 4361 95
all 4362
imp 4363 95
imp 4360 4364
spec 236 28 1177
spec 4365 408 4366
+ 123 21
+ 4368 488
s 4369
+ 4370 0
= 4371 4369
imp 4372 95
all 4373
imp 4374 95
+ 23 408
spec 192 4376 1177
+ 144 57
+ 4378 4347
+ 4379 0
= 4380 4369
imp 4381 95
all 4382
imp 4383 95
= 4371 4379
imp 4385 95
all 4386
imp 4387 95
+ 138 240
+ 4389 490
s 4390
+ 4391 0
+ 259 123
+ 4393 57
+ 4394 4354
= 4392 4395
imp 4396 95
all 4397
imp 4398 95
+ 4395 0
= 4400 8
imp 4401 95
all 4402
imp 4403 95
= 4392 8
imp 4405 95
all 4406
imp 4407 95
imp 4404 4408
imp 4399 4409
+ 259 262
s 258
+ 4411 4412
s 4413
+ 4414 0
= 4415 20
imp 4416 95
all 4417
imp 4418 95
= 4415 8
imp 4420 95
all 4421
imp 4422 95
imp 119 4423
imp 4419 4424
all 4425
+ 146 57
s 28
+ 4427 4428
s 4376
spec 136 4430 1177
spec 4426 4429 4431
spec 4410 4376 4432
+ 4430 1
= 4434 4429
spec 4386 1 1177
+ 4370 1
= 4437 0
+ 61 2275
= 0 4379
= 4379 0
+ 1288 1775
+ 54 4442
+ 61 2653
+ 4443 4444
+ 4442 2653
= 4446 2275
+ 1289 1787
+ 251 2409
+ 4448 4449
+ 1289 2157
= 4450 4451
+ 54 4448
+ 61 4449
+ 4453 4454
+ 61 4451
= 4455 4456
imp 4452 4457
imp 1446 4458
+ 1308 1800
+ 1305 2418
+ 4460 4461
= 4462 8
+ 54 4460
+ 61 4461
+ 4464 4465
= 4466 1332
imp 4463 4467
imp 1446 4468
all 4469
+ 2178 57
+ 1338 4471
+ 1324 4472
+ 1321 2569
+ 4473 4474
= 4475 8
+ 54 4473
+ 61 4474
+ 4477 4478
= 4479 269
imp 4476 4480
imp 1458 4481
all 4482
all 4483
v n7
* 57 4485
+ 4486 57
+ 1354 4487
+ 1341 4488
+ 4489 123
= 4490 8
+ 54 4489
+ 4492 1466
= 4493 269
imp 4491 4494
imp 1458 4495
all 4496
all 4497
all 4498
spec 1482 4442 1495
spec 4499 2653 4500
spec 4484 57 4501
spec 4470 2275 4502
spec 4459 0 4503
mp 1446 4504 1501
+ 1775 2401
= 4506 1312
+ 1787 2409
= 4508 2157
+ 61 1787
+ 4510 2554
= 4511 2160
imp 4509 4512
imp 1304 4513
+ 1800 2418
= 4515 8
+ 61 1800
+ 4517 2562
= 4518 1332
imp 4516 4519
imp 1304 4520
all 4521
+ 4472 2569
= 4523 8
+ 61 4472
+ 4525 2572
= 4526 269
imp 4524 4527
imp 1337 4528
all 4529
all 4530
+ 4488 123
= 4532 8
+ 61 4488
+ 4534 1360
= 4535 269
imp 4533 4536
imp 1337 4537
all 4538
all 4539
all 4540
spec 1376 1775 1389
spec 4541 2401 4542
spec 4531 57 4543
spec 4522 1312 4544
spec 4514 8 4545
mp 1304 4546 1395
+ 1774 1772
= 4548 1309
+ 1786 1784
= 4550 1325
+ 1842 2457
= 4552 2207
imp 4551 4553
imp 1446 4554
+ 1799 1797
= 4556 8
+ 1851 2465
= 4558 1332
imp 4557 4559
imp 1446 4560
all 4561
+ 4471 1811
= 4563 8
+ 54 4471
+ 4565 2609
= 4566 269
imp 4564 4567
imp 1458 4568
all 4569
all 4570
+ 4487 123
= 4572 8
+ 54 4487
+ 4574 1466
= 4575 269
imp 4573 4576
imp 1458 4577
all 4578
all 4579
all 4580
spec 1482 1774 1495
spec 4581 1772 4582
spec 4571 57 4583
spec 4562 1309 4584
spec 4555 20 4585
mp 1446 4586 1501
+ 1877 1876
= 4588 1448
imp 1875 4589
imp 1304 4590
= 4588 1332
imp 1882 4592
imp 1304 4593
all 4594
= 4588 269
imp 1882 4596
imp 1337 4597
all 4598
all 4599
+ 1877 1360
= 4601 269
imp 1893 4602
imp 1337 4603
all 4604
all 4605
all 4606
spec 1376 57 1389
spec 4607 57 4608
spec 4600 57 4609
spec 4595 288 4610
spec 4591 123 4611
mp 1304 4612 1395
mp 1875 4613 1915
mp 4549 4587 4614
mp 4507 4547 4615
mp 4447 4505 4616
= 4428 4444
= 4427 4443
+ 726 4448
= 4378 4620
= 4347 0
+ 4620 0
= 4379 4623
imp 4622 4624
imp 4621 4625
= 4394 8
= 4354 0
= 4395 11
imp 4628 4629
imp 4627 4630
all 4631
+ 258 138
+ 4633 57
= 4634 8
+ 4634 20
= 4636 11
imp 239 4637
imp 4635 4638
all 4639
all 4640
spec 246 4427 1177
spec 4641 4428 4642
spec 4632 4443 4643
spec 4626 4444 4644
= 4378 0
+ 1288 1987
+ 54 4647
+ 54 1921
+ 4648 4649
+ 4647 1921
= 4651 4442
+ 1289 1996
+ 251 1785
+ 4653 4654
= 4655 4448
+ 54 4653
+ 54 4654
+ 4657 4658
= 4659 4453
imp 4656 4660
imp 1615 4661
+ 1308 2006
+ 1305 1798
+ 4663 4664
= 4665 8
+ 54 4663
+ 54 4664
+ 4667 4668
= 4669 1621
imp 4666 4670
imp 1615 4671
all 4672
+ 1324 2429
+ 1321 1812
+ 4674 4675
= 4676 8
+ 54 4674
+ 54 4675
+ 4678 4679
= 4680 269
imp 4677 4681
imp 1626 4682
all 4683
all 4684
+ 4486 1
+ 1354 4686
+ 1341 4687
+ 4688 123
= 4689 8
+ 54 4688
+ 4691 1360
= 4692 269
imp 4690 4693
imp 1626 4694
all 4695
all 4696
all 4697
spec 1646 4647 1647
spec 4698 1921 4699
spec 4685 1 4700
spec 4673 4442 4701
spec 4662 0 4702
mp 1615 4703 1653
+ 1987 1773
= 4705 1775
+ 1996 1785
= 4707 1787
+ 61 1996
+ 4709 1790
= 4710 4510
imp 4708 4711
imp 1304 4712
+ 2006 1798
= 4714 8
+ 61 2006
+ 4716 1803
= 4717 1332
imp 4715 4718
imp 1304 4719
all 4720
+ 2429 1812
= 4722 8
+ 61 2429
+ 4724 1815
= 4725 269
imp 4723 4726
imp 1337 4727
all 4728
all 4729
+ 4687 123
= 4731 8
+ 61 4687
+ 4733 1360
= 4734 269
imp 4732 4735
imp 1337 4736
all 4737
all 4738
all 4739
spec 1376 1987 1389
spec 4740 1773 4741
spec 4730 57 4742
spec 4721 1775 4743
spec 4713 8 4744
mp 1304 4745 1395
= 2455 1786
+ 2032 1841
= 4748 1842
imp 4747 4749
imp 1615 4750
+ 2040 1850
= 4752 1621
imp 2464 4753
imp 1615 4754
all 4755
+ 2428 1811
= 4757 8
+ 2474 1860
= 4759 269
imp 4758 4760
imp 1626 4761
all 4762
all 4763
+ 4686 123
= 4765 8
+ 54 4686
+ 4767 1360
= 4768 269
imp 4766 4769
imp 1626 4770
all 4771
all 4772
all 4773
spec 1646 1986 1647
spec 4774 1772 4775
spec 4764 1 4776
spec 4756 1774 4777
spec 4751 20 4778
mp 1615 4779 1653
spec 2491 123 2512
mp 1304 4781 1395
mp 1446 4782 1501
mp 2449 4780 4783
mp 4706 4746 4784
mp 4652 4704 4785
= 57 4649
= 146 4648
+ 726 4653
= 144 4789
+ 4789 0
= 4378 4791
imp 1946 4792
imp 4790 4793
= 4393 8
= 4394 11
imp 1946 4796
imp 4795 4797
all 4798
= 4633 8
+ 4633 20
= 4801 11
imp 239 4802
imp 4800 4803
all 4804
all 4805
spec 246 146 1177
spec 4806 57 4807
spec 4799 4648 4808
spec 4794 4649 4809
= 144 0
+ 54 2090
+ 54 1723
+ 4812 4813
+ 2090 1723
= 4815 4647
+ 251 1996
+ 1289 1548
+ 4817 4818
= 4819 4653
+ 54 4817
+ 54 4818
+ 4821 4822
= 4823 4657
imp 4820 4824
imp 1615 4825
+ 1305 2006
+ 1308 1558
+ 4827 4828
= 4829 8
+ 54 4827
+ 54 4828
+ 4831 4832
= 4833 1621
imp 4830 4834
imp 1615 4835
all 4836
+ 1321 2429
+ 1338 1355
+ 1324 4839
+ 4838 4840
= 4841 8
+ 54 4838
+ 54 4840
+ 4843 4844
= 4845 269
imp 4842 4846
imp 1626 4847
all 4848
all 4849
+ 1338 4687
+ 4851 123
= 4852 8
+ 54 4851
+ 4854 1360
= 4855 269
imp 4853 4856
imp 1626 4857
all 4858
all 4859
all 4860
spec 1646 2090 1647
spec 4861 1723 4862
spec 4850 1 4863
spec 4837 4647 4864
spec 4826 0 4865
mp 1615 4866 1653
+ 1987 1539
= 4868 1987
+ 1996 1548
= 4870 1996
+ 1999 1552
= 4872 4709
imp 4871 4873
imp 1446 4874
+ 2006 1558
= 4876 8
+ 2009 1562
= 4878 1332
imp 4877 4879
imp 1446 4880
all 4881
+ 2429 4839
= 4883 8
+ 61 4839
+ 2432 4885
= 4886 269
imp 4884 4887
imp 1458 4888
all 4889
all 4890
+ 54 4687
+ 4892 1466
= 4893 269
imp 4732 4894
imp 1458 4895
all 4896
all 4897
all 4898
spec 1482 1987 1495
spec 4899 1539 4900
spec 4891 57 4901
spec 4882 1987 4902
spec 4875 8 4903
mp 1446 4904 1501
+ 1986 1306
= 4906 1986
+ 1995 1322
= 4908 1995
+ 2032 1594
= 4910 2032
imp 4909 4911
imp 1615 4912
+ 2005 1339
= 4914 8
+ 2040 1602
= 4916 1621
imp 4915 4917
imp 1615 4918
all 4919
+ 2428 1355
= 4921 8
+ 54 1355
+ 2474 4923
= 4924 269
imp 4922 4925
imp 1626 4926
all 4927
all 4928
spec 4774 1306 4775
spec 4929 1 4930
spec 4920 1986 4931
spec 4913 20 4932
mp 1615 4933 1653
+ 2052 1447
= 4935 2052
imp 1615 4936
imp 1304 4937
= 4935 1332
imp 1620 4939
imp 1304 4940
all 4941
= 4935 269
imp 1620 4943
imp 1337 4944
all 4945
all 4946
spec 2508 1 2509
spec 4947 57 4948
spec 4942 1 4949
spec 4938 123 4950
mp 1304 4951 1395
mp 1615 4952 1653
mp 4907 4934 4953
mp 4869 4905 4954
mp 4816 4867 4955
= 8 4813
= 123 4812
+ 726 4817
= 138 4959
+ 4959 0
= 144 4961
imp 239 4962
imp 4960 4963
= 4393 11
imp 2076 4965
imp 2529 4966
all 4967
= 258 8
= 3314 11
imp 239 4970
imp 4969 4971
all 4972
all 4973
spec 246 123 1177
spec 4974 8 4975
spec 4968 4812 4976
spec 4964 4813 4977
= 0 4959
= 4959 0
spec 6 123 1177
+ 1 2090
+ 1 4817
= 4983 5
= 4817 0
+ 1 1996
= 4986 5
= 1996 0
+ 1 1995
= 4989 5
= 1995 0
+ 123 1
add0 123
law 4993
= 1995 2
spec 62 123 1177
refl 1986
law 4997
subst 4995 1308 123 4996 4998
subst 4991 4992 123 4994 4999
refl 2100
law 5001
subst 4990 1986 123 5000 5002
+ 0 1995
= 1996 5004
refl 1987
law 5006
subst 5005 251 1 1694 5007
subst 4988 2100 1464 5003 5008
subst 4988 1464 123 4981 5009
refl 2096
law 5011
subst 4987 1987 123 5010 5012
+ 0 1996
= 4817 5014
refl 2090
law 5016
subst 5015 726 1 1739 5017
subst 4985 2096 1464 5013 5018
subst 4985 1464 123 4981 5019
refl 4982
law 5021
subst 4984 2090 123 5020 5022
+ 0 4817
= 4959 5024
refl 4812
law 5026
subst 5025 54 1 1715 5027
subst 4980 4982 1464 5023 5028
subst 4980 1464 123 4981 5029
subst 4979 4812 123 5030 5027
mp 4958 4978 5031
+ 726 4818
= 0 5033
= 5033 0
+ 1 1723
+ 1 4818
= 5037 5
= 4818 0
+ 20 1548
= 5040 28
= 1548 0
+ 1 1322
= 5043 5
= 1322 0
= 1322 2
spec 55 123 1177
refl 1306
law 5048
subst 5046 1305 1 5047 5049
subst 5045 1614 1 1692 5050
refl 1733
law 5052
subst 5044 1306 1 5051 5053
+ 0 1322
= 1548 5055
refl 1539
law 5057
subst 5056 251 1 1694 5058
subst 5042 1733 1614 5054 5059
subst 5042 1614 1 1692 5060
refl 1729
law 5062
subst 5041 1539 1 5061 5063
+ 0 1548
= 4818 5065
refl 1723
law 5067
subst 5066 1288 8 1704 5068
subst 5039 1729 1684 5064 5069
subst 5039 1684 8 1686 5070
refl 5036
law 5072
subst 5038 1723 8 5071 5073
+ 0 4818
= 5033 5075
refl 4813
law 5077
subst 5076 54 1 1715 5078
subst 5035 5036 1678 5074 5079
subst 5035 1678 8 1679 5080
subst 5034 4813 8 5081 5078
mp 4957 5032 5082
subst 4811 4814 4648 4956 5083
mp 4788 4810 5084
spec 1949 1921 1951
= 57 1773
spec 1955 1773 1961
= 57 1772
spec 1965 1772 1971
= 57 1966
imp 1946 5091
+ 1338 0
= 8 5093
imp 115 5094
all 5095
spec 256 123 1177
spec 5096 57 5097
spec 5092 57 5098
mp 1963 5099 1974
mp 5089 5090 5100
mp 5087 5088 5101
mp 1922 5086 5102
mp 4787 5085 5103
subst 4646 4650 4443 4786 5104
mp 4619 4645 5105
+ 57 28
+ 57 146
= 5108 0
+ 61 1660
+ 4649 5110
+ 1921 1660
= 5112 2653
+ 251 1323
+ 4654 5114
= 5115 4449
+ 61 5114
+ 4658 5117
= 5118 4454
imp 5116 5119
imp 1446 5120
+ 1305 1340
+ 4664 5122
= 5123 8
+ 61 5122
+ 4668 5125
= 5126 1332
imp 5124 5127
imp 1446 5128
all 5129
+ 1321 1356
+ 4675 5131
= 5132 8
+ 61 5131
+ 4679 5134
= 5135 269
imp 5133 5136
imp 1458 5137
all 5138
all 5139
* 1 4485
+ 5141 57
+ 1354 5142
+ 1338 5143
+ 5144 123
= 5145 8
+ 54 5144
+ 5147 1466
= 5148 269
imp 5146 5149
imp 1458 5150
all 5151
all 5152
all 5153
spec 1482 1921 1495
spec 5154 1660 5155
spec 5140 57 5156
spec 5130 2653 5157
spec 5121 0 5158
mp 1446 5159 1501
= 2687 2409
= 2689 2554
imp 5161 5162
imp 1615 5163
= 2696 1621
imp 2695 5165
imp 1615 5166
all 5167
+ 1812 1356
= 5169 8
+ 1815 1569
= 5171 269
imp 5170 5172
imp 1626 5173
all 5174
all 5175
+ 5143 123
= 5177 8
+ 54 5143
+ 5179 1360
= 5180 269
imp 5178 5181
imp 1626 5182
all 5183
all 5184
all 5185
spec 1646 1773 1647
spec 5186 1307 5187
spec 5176 1 5188
spec 5168 2401 5189
spec 5164 8 5190
mp 1615 5191 1653
= 2594 1784
= 2711 2457
imp 5193 5194
imp 1446 5195
= 2716 1332
imp 2602 5197
imp 1446 5198
all 5199
+ 1811 1355
= 5201 8
+ 1860 1429
= 5203 269
imp 5202 5204
imp 1458 5205
all 5206
all 5207
+ 5142 123
= 5209 8
+ 54 5142
+ 5211 1466
= 5212 269
imp 5210 5213
imp 1458 5214
all 5215
all 5216
all 5217
spec 1482 1772 1495
spec 5218 1306 5219
spec 5208 57 5220
spec 5200 1772 5221
spec 5196 20 5222
mp 1446 5223 1501
spec 2626 123 2646
mp 1615 5225 1653
mp 1304 5226 1395
mp 2589 5224 5227
mp 2682 5192 5228
mp 5113 5160 5229
= 28 5110
+ 726 4654
= 57 5232
= 146 0
+ 5232 0
= 5108 5235
imp 5234 5236
imp 5233 5237
+ 57 144
= 5239 11
imp 4811 5240
imp 1928 5241
all 5242
spec 1940 28 1941
spec 5243 4649 5244
spec 5238 5110 5245
mp 4787 5246 5103
+ 54 1660
+ 726 1539
+ 61 5249
+ 5248 5250
+ 1660 5249
= 5252 1660
+ 251 1548
+ 5114 5254
= 5255 5114
+ 54 5114
+ 61 5254
+ 5257 5258
= 5259 5117
imp 5256 5260
imp 1446 5261
+ 1305 1558
+ 5122 5263
= 5264 8
+ 54 5122
+ 61 5263
+ 5266 5267
= 5268 1332
imp 5265 5269
imp 1446 5270
all 5271
+ 1321 4839
+ 5131 5273
= 5274 8
+ 54 5131
+ 61 5273
+ 5276 5277
= 5278 269
imp 5275 5279
imp 1458 5280
all 5281
all 5282
+ 5141 1
+ 2178 5284
+ 1338 5285
+ 5286 123
= 5287 8
+ 54 5286
+ 5289 1466
= 5290 269
imp 5288 5291
imp 1458 5292
all 5293
all 5294
all 5295
spec 1482 1660 1495
spec 5296 5249 5297
spec 5283 57 5298
spec 5272 1660 5299
spec 5262 0 5300
mp 1446 5301 1501
= 1549 1323
+ 1551 2161
= 5304 1551
imp 5303 5305
imp 1615 5306
+ 1561 2171
= 5308 1621
imp 1560 5309
imp 1615 5310
all 5311
+ 1356 4839
= 5313 8
+ 54 4839
+ 1569 5315
= 5316 269
imp 5314 5317
imp 1626 5318
all 5319
all 5320
+ 5285 123
= 5322 8
+ 54 5285
+ 5324 1360
= 5325 269
imp 5323 5326
imp 1626 5327
all 5328
all 5329
all 5330
spec 1646 1307 1647
spec 5331 1539 5332
spec 5321 1 5333
spec 5312 1307 5334
spec 5307 8 5335
mp 1615 5336 1653
= 1592 1322
= 1595 1410
imp 5338 5339
imp 1304 5340
= 1603 1332
imp 1601 5342
imp 1304 5343
all 5344
+ 1355 1355
= 5346 8
+ 1429 4923
= 5348 269
imp 5347 5349
imp 1337 5350
all 5351
all 5352
+ 5284 123
= 5354 8
+ 61 5284
+ 5356 1360
= 5357 269
imp 5355 5358
imp 1337 5359
all 5360
all 5361
all 5362
spec 1376 1306 1389
spec 5363 1306 5364
spec 5353 57 5365
spec 5345 1306 5366
spec 5341 20 5367
mp 1304 5368 1395
spec 1619 123 1651
mp 1615 5370 1653
mp 1615 5371 1653
mp 1586 5369 5372
mp 1541 5337 5373
mp 5253 5302 5374
= 0 5250
= 20 5248
+ 726 5114
= 123 5378
+ 5378 0
= 146 5380
imp 115 5381
imp 5379 5382
spec 2535 0 2536
spec 1670 5248 5384
spec 5383 5250 5385
= 0 5378
= 5378 0
+ 1 1660
+ 1 5114
= 5390 5
= 5114 0
+ 1 1323
= 5393 5
= 1323 0
+ 123 1322
= 5396 124
refl 1688
law 5398
subst 5397 1306 1 5051 5399
= 1323 5055
refl 1307
law 5402
subst 5401 1289 20 2107 5403
subst 5395 1688 2103 5400 5404
subst 5395 2103 20 2105 5405
refl 1681
law 5407
subst 5394 1307 20 5406 5408
+ 0 1323
= 5114 5410
refl 1660
law 5412
subst 5411 726 1 1739 5413
subst 5392 1681 2093 5409 5414
subst 5392 2093 20 2094 5415
refl 5389
law 5417
subst 5391 1660 20 5416 5418
+ 0 5114
= 5378 5420
refl 5248
law 5422
subst 5421 54 1 1715 5423
subst 5388 5389 2093 5419 5424
subst 5388 2093 20 2094 5425
subst 5387 5248 20 5426 5423
mp 5377 5386 5427
+ 1288 5254
= 0 5429
= 5429 0
+ 0 5249
+ 8 5254
= 5433 11
= 5254 0
+ 1 1539
+ 1 1548
= 5437 5
refl 5436
law 5439
subst 5438 1539 1 5061 5440
= 5254 5065
refl 5249
law 5443
subst 5442 726 1 1739 5444
subst 5435 5436 1614 5441 5445
subst 5435 1614 1 1692 5446
refl 5432
law 5448
subst 5434 5249 1 5447 5449
+ 0 5254
= 5429 5451
refl 5250
law 5453
subst 5452 61 0 1750 5454
subst 5431 5432 2 5450 5455
subst 5431 2 0 1727 5456
subst 5430 5250 0 5457 5454
mp 5376 5428 5458
subst 5234 5251 5110 5375 5459
mp 5231 5247 5460
subst 5109 5111 4444 5230 5461
spec 249 28 1177
subst 4622 5107 4444 5462 5463
mp 4618 5106 5464
subst 4441 4445 4439 4617 5465
refl 4429
law 5467
subst 4440 4429 4439 5466 5468
+ 54 5249
+ 4439 5470
+ 2275 5249
= 5472 2275
+ 4451 5254
= 5474 4451
+ 54 5254
+ 4456 5476
= 5477 4456
imp 5475 5478
imp 1304 5479
+ 1308 2167
+ 5481 5263
= 5482 8
+ 61 5481
+ 54 5263
+ 5484 5485
= 5486 1332
imp 5483 5487
imp 1304 5488
all 5489
+ 1324 2180
+ 5491 5273
= 5492 8
+ 61 5491
+ 54 5273
+ 5494 5495
= 5496 269
imp 5493 5497
imp 1337 5498
all 5499
all 5500
+ 4486 288
+ 2178 5502
+ 1341 5503
+ 5504 123
= 5505 8
+ 61 5504
+ 5507 1360
= 5508 269
imp 5506 5509
imp 1337 5510
all 5511
all 5512
all 5513
spec 1376 2275 1389
spec 5514 5249 5515
spec 5501 57 5516
spec 5490 2275 5517
spec 5480 0 5518
mp 1304 5519 1395
= 2158 2157
= 2162 2160
imp 5521 5522
imp 1304 5523
= 2172 1332
imp 2169 5525
imp 1304 5526
all 5527
+ 2180 4839
= 5529 8
+ 2183 5315
= 5531 269
imp 5530 5532
imp 1337 5533
all 5534
all 5535
+ 5503 123
= 5537 8
+ 61 5503
+ 5539 1360
= 5540 269
imp 5538 5541
imp 1337 5542
all 5543
all 5544
all 5545
spec 1376 1312 1389
spec 5546 1539 5547
spec 5536 57 5548
spec 5528 1312 5549
spec 5524 8 5550
mp 1304 5551 1395
= 2205 1325
= 2208 2207
imp 5553 5554
imp 1304 5555
= 2216 1332
imp 2214 5557
imp 1304 5558
all 5559
+ 2179 1355
= 5561 8
+ 2224 4923
= 5563 269
imp 5562 5564
imp 1337 5565
all 5566
all 5567
+ 5502 123
= 5569 8
+ 61 5502
+ 5571 1360
= 5572 269
imp 5570 5573
imp 1337 5574
all 5575
all 5576
all 5577
spec 1376 1309 1389
spec 5578 1306 5579
spec 5568 57 5580
spec 5560 1309 5581
spec 5556 20 5582
mp 1304 5583 1395
spec 2243 123 2266
mp 1304 5585 1395
mp 2239 5586 2269
mp 2200 5584 5587
mp 2151 5552 5588
mp 5473 5520 5589
= 1 5470
= 4430 4439
+ 1288 4451
= 4370 5593
+ 5593 0
= 4437 5595
imp 2277 5596
imp 5594 5597
= 4391 8
+ 4391 1
= 5600 11
imp 2277 5601
imp 5599 5602
all 5603
= 4414 8
+ 4414 20
= 5606 11
imp 239 5607
imp 5605 5608
all 5609
all 5610
spec 246 4430 1177
spec 5611 1 5612
spec 5604 4439 5613
spec 5598 5470 5614
= 4370 0
+ 57 4376
+ 57 4369
= 5618 0
+ 1288 2308
+ 61 5620
+ 4649 5621
+ 1921 5620
= 5623 2275
+ 1289 2316
+ 4654 5625
= 5626 4451
+ 61 5625
+ 4658 5628
= 5629 4456
imp 5627 5630
imp 1446 5631
+ 1308 2325
+ 4664 5633
= 5634 8
+ 61 5633
+ 4668 5636
= 5637 1332
imp 5635 5638
imp 1446 5639
all 5640
+ 1341 4471
+ 1324 5642
+ 4675 5643
= 5644 8
+ 61 5643
+ 4679 5646
= 5647 269
imp 5645 5648
imp 1458 5649
all 5650
all 5651
spec 5154 5620 5155
spec 5652 57 5653
spec 5641 2275 5654
spec 5632 0 5655
mp 1446 5656 1501
= 2317 2157
= 2320 2160
imp 5658 5659
imp 1446 5660
= 2329 1332
imp 2327 5662
imp 1446 5663
all 5664
+ 1812 5642
= 5666 8
+ 61 5642
+ 1815 5668
= 5669 269
imp 5667 5670
imp 1458 5671
all 5672
all 5673
+ 5179 1466
= 5675 269
imp 5178 5676
imp 1458 5677
all 5678
all 5679
all 5680
spec 1482 1773 1495
spec 5681 2308 5682
spec 5674 57 5683
spec 5665 1312 5684
spec 5661 8 5685
mp 1446 5686 1501
= 1839 1325
= 2354 2207
imp 5688 5689
imp 1446 5690
= 2360 1332
imp 1849 5692
imp 1446 5693
all 5694
+ 1811 4471
= 5696 8
+ 61 4471
+ 1860 5698
= 5699 269
imp 5697 5700
imp 1458 5701
all 5702
all 5703
spec 5218 1774 5219
spec 5704 57 5705
spec 5695 1309 5706
spec 5691 20 5707
mp 1446 5708 1501
spec 1881 123 1904
mp 1446 5710 1501
mp 1875 5711 1915
mp 1832 5709 5712
mp 2310 5687 5713
mp 5624 5657 5714
= 4376 5621
= 4369 0
= 5618 5235
imp 5717 5718
imp 5233 5719
= 4390 0
+ 57 4390
= 5722 11
imp 5721 5723
imp 1928 5724
all 5725
spec 1940 4376 1941
spec 5726 4649 5727
spec 5720 5621 5728
mp 4787 5729 5103
+ 61 1509
+ 726 1775
+ 54 5732
+ 5731 5733
+ 1509 5732
= 5735 5620
+ 1289 1323
+ 251 1787
+ 5737 5738
= 5739 5625
+ 61 5737
+ 54 5738
+ 5741 5742
= 5743 5628
imp 5740 5744
imp 1304 5745
+ 1308 1340
+ 1305 1800
+ 5747 5748
= 5749 8
+ 61 5747
+ 54 5748
+ 5751 5752
= 5753 1332
imp 5750 5754
imp 1304 5755
all 5756
+ 1324 1356
+ 1321 4472
+ 5758 5759
= 5760 8
+ 61 5758
+ 54 5759
+ 5762 5763
= 5764 269
imp 5761 5765
imp 1337 5766
all 5767
all 5768
+ 1341 5285
+ 5770 123
= 5771 8
+ 61 5770
+ 5773 1360
= 5774 269
imp 5772 5775
imp 1337 5776
all 5777
all 5778
all 5779
spec 1376 1509 1389
spec 5780 5732 5781
spec 5769 57 5782
spec 5757 5620 5783
spec 5746 0 5784
mp 1304 5785 1395
= 3187 2316
= 3189 2319
imp 5787 5788
imp 1304 5789
= 3196 1332
imp 3195 5791
imp 1304 5792
all 5793
+ 1356 4472
= 5795 8
+ 54 4472
+ 1359 5797
= 5798 269
imp 5796 5799
imp 1337 5800
all 5801
all 5802
+ 61 5285
+ 5804 1360
= 5805 269
imp 5323 5806
imp 1337 5807
all 5808
all 5809
all 5810
spec 1376 1307 1389
spec 5811 1775 5812
spec 5803 57 5813
spec 5794 2308 5814
spec 5790 8 5815
mp 1304 5816 1395
= 3215 1786
= 3217 2353
imp 5818 5819
imp 1304 5820
= 3224 1332
imp 3223 5822
imp 1304 5823
all 5824
+ 1355 4471
= 5826 8
+ 1429 4565
= 5828 269
imp 5827 5829
imp 1337 5830
all 5831
all 5832
spec 5363 1774 5364
spec 5833 57 5834
spec 5825 1774 5835
spec 5821 20 5836
mp 1304 5837 1395
spec 3238 123 3250
mp 1446 5839 1501
mp 1446 5840 1501
mp 3210 5838 5841
mp 3182 5817 5842
mp 5736 5786 5843
= 408 5733
= 23 5731
+ 1288 5737
= 4368 5847
+ 5847 0
= 4369 5849
imp 1929 5850
imp 5848 5851
= 4389 8
= 490 0
= 4390 11
imp 5854 5855
imp 5853 5856
all 5857
= 4411 8
+ 4411 20
= 5860 11
imp 239 5861
imp 5859 5862
all 5863
all 5864
spec 246 23 1177
spec 5865 408 5866
spec 5858 5731 5867
spec 5852 5733 5868
= 4368 0
+ 61 1723
+ 5248 5871
+ 1660 1723
= 5873 1509
+ 5114 4818
= 5875 5737
+ 61 4818
+ 5257 5877
= 5878 5741
imp 5876 5879
imp 1446 5880
+ 5122 4828
= 5882 8
+ 61 4828
+ 5266 5884
= 5885 1332
imp 5883 5886
imp 1446 5887
all 5888
+ 5131 4840
= 5890 8
+ 61 4840
+ 5276 5892
= 5893 269
imp 5891 5894
imp 1458 5895
all 5896
all 5897
spec 5296 1723 5297
spec 5898 57 5899
spec 5889 1509 5900
spec 5881 0 5901
mp 1446 5902 1501
= 1553 1329
imp 5303 5904
imp 1446 5905
= 1563 1332
imp 1560 5907
imp 1446 5908
all 5909
+ 1569 4885
= 5911 269
imp 5314 5912
imp 1458 5913
all 5914
all 5915
+ 5324 1466
= 5917 269
imp 5323 5918
imp 1458 5919
all 5920
all 5921
all 5922
spec 1482 1307 1495
spec 5923 1539 5924
spec 5916 57 5925
spec 5910 1307 5926
spec 5906 8 5927
mp 1446 5928 1501
mp 1541 5929 5373
mp 5874 5903 5930
= 11 5871
= 4368 5380
imp 1532 5933
imp 5379 5934
= 240 0
= 4389 11
imp 5936 5937
imp 1666 5938
all 5939
spec 2535 11 2536
spec 5940 5248 5941
spec 5935 5871 5942
mp 5377 5943 5427
+ 4813 5250
+ 1723 5249
= 5946 1723
+ 4818 5254
= 5948 4818
+ 4822 5258
= 5950 5877
imp 5949 5951
imp 1446 5952
+ 4828 5263
= 5954 8
+ 4832 5267
= 5956 1332
imp 5955 5957
imp 1446 5958
all 5959
+ 4840 5273
= 5961 8
+ 4844 5277
= 5963 269
imp 5962 5964
imp 1458 5965
all 5966
all 5967
+ 1354 5284
+ 1341 5969
+ 5970 123
= 5971 8
+ 54 5970
+ 5973 1466
= 5974 269
imp 5972 5975
imp 1458 5976
all 5977
all 5978
all 5979
spec 1482 1723 1495
spec 5980 5249 5981
spec 5968 57 5982
spec 5960 1723 5983
spec 5953 0 5984
mp 1446 5985 1501
+ 1539 1539
= 5987 1539
+ 1548 1548
= 5989 1548
+ 1552 2161
= 5991 1552
imp 5990 5992
imp 1304 5993
+ 1558 1558
= 5995 8
+ 1562 2171
= 5997 1332
imp 5996 5998
imp 1304 5999
all 6000
+ 4839 4839
= 6002 8
+ 4885 5315
= 6004 269
imp 6003 6005
imp 1337 6006
all 6007
all 6008
+ 5969 123
= 6010 8
+ 61 5969
+ 6012 1360
= 6013 269
imp 6011 6014
imp 1337 6015
all 6016
all 6017
all 6018
spec 1376 1539 1389
spec 6019 1539 6020
spec 6009 57 6021
spec 6001 1539 6022
spec 5994 8 6023
mp 1304 6024 1395
+ 1594 1594
= 6026 1594
imp 5338 6027
imp 1615 6028
+ 1602 1602
= 6030 1621
imp 1601 6031
imp 1615 6032
all 6033
+ 4923 4923
= 6035 269
imp 5347 6036
imp 1626 6037
all 6038
all 6039
+ 54 5284
+ 6041 1360
= 6042 269
imp 5355 6043
imp 1626 6044
all 6045
all 6046
all 6047
spec 1646 1306 1647
spec 6048 1306 6049
spec 6040 1 6050
spec 6034 1306 6051
spec 6029 20 6052
mp 1615 6053 1653
mp 1586 6054 5372
mp 5988 6025 6055
mp 5947 5986 6056
= 20 5033
+ 5033 0
= 21 6059
imp 115 6060
imp 6058 6061
spec 244 4813 1673
spec 6062 5250 6063
mp 4957 6064 5082
mp 5376 6065 5458
subst 1532 5945 5871 6057 6066
mp 5932 5944 6067
subst 5870 5872 5731 5931 6068
mp 5846 5869 6069
= 2081 0
+ 4649 4812
+ 1921 2090
= 6073 5732
+ 4654 4817
= 6075 5738
+ 4658 4821
= 6077 5742
imp 6076 6078
imp 1615 6079
+ 4664 4827
= 6081 8
+ 4668 4831
= 6083 1621
imp 6082 6084
imp 1615 6085
all 6086
+ 4675 4838
= 6088 8
+ 4679 4843
= 6090 269
imp 6089 6091
imp 1626 6092
all 6093
all 6094
+ 5147 1360
= 6096 269
imp 5146 6097
imp 1626 6098
all 6099
all 6100
all 6101
spec 1646 1921 1647
spec 6102 2090 6103
spec 6095 1 6104
spec 6087 5732 6105
spec 6080 0 6106
mp 1615 6107 1653
= 1997 1787
= 2000 1791
imp 6109 6110
imp 1615 6111
= 2010 1621
imp 2008 6113
imp 1615 6114
all 6115
+ 1812 2429
= 6117 8
+ 1815 2432
= 6119 269
imp 6118 6120
imp 1626 6121
all 6122
all 6123
spec 5186 1987 5187
spec 6124 1 6125
spec 6116 1775 6126
spec 6112 8 6127
mp 1615 6128 1653
= 2030 1786
= 2033 1842
imp 6130 6131
imp 1615 6132
= 2041 1621
imp 2039 6134
imp 1615 6135
all 6136
+ 1811 2428
= 6138 8
+ 1860 2474
= 6140 269
imp 6139 6141
imp 1626 6142
all 6143
all 6144
+ 5211 1360
= 6146 269
imp 5210 6147
imp 1626 6148
all 6149
all 6150
all 6151
spec 1646 1772 1647
spec 6152 1986 6153
spec 6145 1 6154
spec 6137 1774 6155
spec 6133 20 6156
mp 1615 6157 1653
spec 2056 123 2069
mp 1446 6159 1501
mp 1304 6160 1395
mp 2024 6158 6161
mp 1989 6129 6162
mp 6074 6108 6163
= 2081 5235
imp 2080 6165
imp 5233 6166
= 259 0
= 1377 11
imp 6168 6169
imp 1928 6170
all 6171
spec 1940 123 1941
spec 6172 4649 6173
spec 6167 4812 6174
mp 4787 6175 5103
mp 4958 6176 5031
subst 6071 6072 5733 6164 6177
spec 249 123 1177
subst 1929 1892 5733 6178 6179
mp 5845 6070 6180
subst 5717 5734 5621 5844 6181
mp 5716 5730 6182
subst 5619 5622 4439 5715 6183
spec 249 4376 1177
subst 5616 5617 4439 6184 6185
mp 5592 5615 6186
= 1 5249
spec 2756 5249 2757
= 1 1539
spec 2761 1539 2762
= 1 1306
spec 2766 1306 2767
= 1 1966
imp 2277 6194
spec 5096 1 5097
spec 6195 1 6196
mp 2764 6197 2770
mp 6192 6193 6198
mp 6190 6191 6199
mp 6188 6189 6200
mp 5591 6187 6201
subst 4438 5471 4439 5590 6202
subst 4438 4439 4429 5469 6203
mp 4435 4436 6204
intro 6205
mp 4388 4433 6206
+ 4378 0
= 6208 4368
imp 6209 95
all 6210
imp 6211 95
+ 4394 0
= 6213 4389
imp 6214 95
all 6215
imp 6216 95
+ 4389 8
= 4400 6218
imp 6219 95
all 6220
imp 6221 95
imp 4359 6222
imp 6217 6223
+ 4634 0
= 6225 4411
imp 6226 95
all 6227
imp 6228 95
+ 4636 0
+ 4411 8
= 6230 6231
imp 6232 95
all 6233
imp 6234 95
imp 119 6235
imp 6229 6236
all 6237
+ 4485 259
+ 6239 57
+ 6240 0
= 6241 123
imp 6242 95
all 6243
imp 6244 95
+ 6240 20
+ 6246 0
= 6247 146
imp 6248 95
all 6249
imp 6250 95
imp 119 6251
imp 6245 6252
all 6253
all 6254
spec 155 4427 1177
spec 6255 23 6256
spec 6238 4428 6257
spec 6224 408 6258
= 248 21
imp 6260 95
all 6261
imp 6262 95
= 145 123
imp 6264 95
all 6265
imp 6266 95
+ 4393 0
= 6268 138
imp 6269 95
all 6270
imp 6271 95
= 6213 2789
imp 6273 95
all 6274
imp 6275 95
imp 405 6276
imp 6272 6277
+ 4633 0
= 6279 259
imp 6280 95
all 6281
imp 6282 95
+ 4801 0
= 6284 2802
imp 6285 95
all 6286
imp 6287 95
imp 119 6288
imp 6283 6289
all 6290
+ 6239 0
= 6292 123
imp 6293 95
all 6294
imp 6295 95
+ 6239 20
+ 6297 0
= 6298 146
imp 6299 95
all 6300
imp 6301 95
imp 119 6302
imp 6296 6303
all 6304
all 6305
spec 155 146 1177
spec 6306 20 6307
spec 6291 57 6308
spec 6278 11 6309
= 146 20
= 6268 8
imp 6312 95
all 6313
imp 6314 95
imp 4811 6315
spec 121 146 1177
spec 6316 20 6317
refl 20
law 6319
subst 541 20 146 1177 6320
mp 6311 6318 6321
mp 6267 6310 6322
= 57 11
imp 1946 405
spec 121 57 1177
spec 6325 11 6326
subst 3336 11 57 1177 3338
mp 6324 6327 6328
mp 6263 6323 6329
mp 6212 6259 6330
mp 4352 6331 1177
mp 4384 6207 6332
mp 4375 4377 6333
intro 6334
mp 4353 4367 6335
mp 4333 4346 6336
= 1211 146
imp 6338 95
all 6339
imp 6340 95
imp 6341 95
s 490
+ 6343 0
= 6344 8
imp 6345 95
all 6346
imp 6347 95
imp 6348 95
imp 6349 4342
spec 236 408 1177
spec 6350 28 6351
+ 4378 146
s 6353
+ 6354 0
= 6355 6353
imp 6356 95
all 6357
imp 6358 95
+ 4427 28
spec 192 6360 1177
+ 4368 1210
+ 6362 0
= 6363 6353
imp 6364 95
all 6365
imp 6366 95
= 6355 6362
imp 6368 95
all 6369
imp 6370 95
+ 4394 144
s 6372
+ 6373 0
+ 4389 6343
= 6374 6375
imp 6376 95
all 6377
imp 6378 95
+ 6375 0
= 6380 8
imp 6381 95
all 6382
imp 6383 95
= 6374 8
imp 6385 95
all 6386
imp 6387 95
imp 6384 6388
imp 6379 6389
+ 4634 4393
s 6391
+ 6392 0
= 6393 20
imp 6394 95
all 6395
imp 6396 95
= 6393 8
imp 6398 95
all 6399
imp 6400 95
imp 119 6401
imp 6397 6402
all 6403
+ 23 1203
s 6360
spec 136 6406 1177
spec 6404 6405 6407
spec 6390 6360 6408
+ 6406 1
= 6410 6405
spec 6369 1 1177
+ 6354 1
= 6413 0
= 0 6362
= 6362 0
+ 726 1310
+ 54 6417
+ 5731 6418
+ 1509 6417
= 6420 2275
+ 251 1326
+ 5737 6422
= 6423 4451
+ 54 6422
+ 5741 6425
= 6426 4456
imp 6424 6427
imp 1304 6428
+ 1305 1343
+ 5747 6430
= 6431 8
+ 54 6430
+ 5751 6433
= 6434 1332
imp 6432 6435
imp 1304 6436
all 6437
+ 1338 2179
+ 1321 6439
+ 5758 6440
= 6441 8
+ 54 6440
+ 5762 6443
= 6444 269
imp 6442 6445
imp 1337 6446
all 6447
all 6448
spec 5780 6417 5781
spec 6449 57 6450
spec 6438 2275 6451
spec 6429 0 6452
mp 1304 6453 1395
= 1327 2157
= 1331 2160
imp 6455 6456
imp 1304 6457
= 1348 1332
imp 1345 6459
imp 1304 6460
all 6461
+ 1356 6439
= 6463 8
+ 54 6439
+ 1359 6465
= 6466 269
imp 6464 6467
imp 1337 6468
all 6469
all 6470
spec 5811 1310 5812
spec 6471 57 6472
spec 6462 1312 6473
spec 6458 8 6474
mp 1304 6475 1395
= 1408 1325
= 1412 2207
imp 6477 6478
imp 1304 6479
= 1421 1332
imp 1418 6481
imp 1304 6482
all 6483
+ 1355 2179
= 6485 8
+ 54 2179
+ 1429 6487
= 6488 269
imp 6486 6489
imp 1337 6490
all 6491
all 6492
spec 5363 1309 5364
spec 6493 57 6494
spec 6484 1309 6495
spec 6480 20 6496
mp 1304 6497 1395
spec 1452 123 1499
mp 1446 6499 1501
mp 1444 6500 1503
mp 1400 6498 6501
mp 1313 6476 6502
mp 6421 6454 6503
= 1203 6418
= 6362 5849
imp 1517 6506
imp 5848 6507
= 6343 0
= 6375 11
imp 6509 6510
imp 5853 6511
all 6512
spec 5865 1203 5866
spec 6513 5731 6514
spec 6508 6418 6515
mp 5846 6516 6069
= 1930 0
+ 4649 5733
+ 1921 5732
= 6520 6417
+ 4654 5738
= 6522 6422
+ 4658 5742
= 6524 6425
imp 6523 6525
imp 1615 6526
+ 4664 5748
= 6528 8
+ 4668 5752
= 6530 1621
imp 6529 6531
imp 1615 6532
all 6533
+ 4675 5759
= 6535 8
+ 4679 5763
= 6537 269
imp 6536 6538
imp 1626 6539
all 6540
all 6541
spec 6102 5732 6103
spec 6542 1 6543
spec 6534 6417 6544
spec 6527 0 6545
mp 1615 6546 1653
= 1788 1326
= 1792 1330
imp 6548 6549
imp 1615 6550
= 1805 1621
imp 1802 6552
imp 1615 6553
all 6554
+ 1812 4472
= 6556 8
+ 1815 5797
= 6558 269
imp 6557 6559
imp 1626 6560
all 6561
all 6562
spec 5186 1775 5187
spec 6563 1 6564
spec 6555 1310 6565
spec 6551 8 6566
mp 1615 6567 1653
= 1843 1411
imp 5688 6569
imp 1615 6570
= 1852 1621
imp 1849 6572
imp 1615 6573
all 6574
+ 1860 4565
= 6576 269
imp 5697 6577
imp 1626 6578
all 6579
all 6580
spec 6152 1774 6153
spec 6581 1 6582
spec 6575 1309 6583
spec 6571 20 6584
mp 1615 6585 1653
mp 1832 6586 5712
mp 1777 6568 6587
mp 6521 6547 6588
= 1930 5235
imp 1929 6590
imp 5233 6591
+ 57 490
= 6593 11
imp 5854 6594
imp 1928 6595
all 6596
spec 1940 408 1941
spec 6597 4649 6598
spec 6592 5733 6599
mp 4787 6600 5103
mp 5845 6601 6180
subst 6518 6519 6418 6589 6602
spec 249 408 1177
subst 1517 1761 6418 6603 6604
mp 6505 6517 6605
subst 6416 6419 4439 6504 6606
refl 6405
law 6608
subst 6415 6405 4439 6607 6609
= 6406 4439
= 6354 5593
= 6413 5595
imp 2277 6613
imp 6612 6614
= 6373 8
+ 6373 1
= 6617 11
imp 2277 6618
imp 6616 6619
all 6620
= 6392 8
+ 6392 20
= 6623 11
imp 239 6624
imp 6622 6625
all 6626
all 6627
spec 246 6406 1177
spec 6628 1 6629
spec 6621 4439 6630
spec 6615 5470 6631
= 6354 0
+ 57 6360
+ 57 6353
= 6635 0
= 6360 5621
= 6353 0
= 6635 5235
imp 6638 6639
imp 5233 6640
= 6372 0
+ 57 6372
= 6643 11
imp 6642 6644
imp 1928 6645
all 6646
spec 1940 6360 1941
spec 6647 4649 6648
spec 6641 5621 6649
mp 4787 6650 5103
+ 4443 5110
+ 4442 1660
= 6653 5620
+ 4448 5114
= 6655 5625
+ 4453 5117
= 6657 5628
imp 6656 6658
imp 1446 6659
+ 4460 5122
= 6661 8
+ 4464 5125
= 6663 1332
imp 6662 6664
imp 1446 6665
all 6666
+ 4473 5131
= 6668 8
+ 4477 5134
= 6670 269
imp 6669 6671
imp 1458 6672
all 6673
all 6674
spec 4499 1660 4500
spec 6675 57 6676
spec 6667 5620 6677
spec 6660 0 6678
mp 1446 6679 1501
+ 1775 1307
= 6681 2308
+ 1787 1323
= 6683 2316
+ 4510 1551
= 6685 2319
imp 6684 6686
imp 1304 6687
+ 1800 1340
= 6689 8
+ 4517 1561
= 6691 1332
imp 6690 6692
imp 1304 6693
all 6694
+ 4472 1356
= 6696 8
+ 4525 1569
= 6698 269
imp 6697 6699
imp 1337 6700
all 6701
all 6702
spec 4541 1307 4542
spec 6703 57 6704
spec 6695 2308 6705
spec 6688 8 6706
mp 1304 6707 1395
+ 1774 1306
= 6709 1774
+ 1786 1322
= 6711 1786
+ 1842 1410
= 6713 2353
imp 6712 6714
imp 1446 6715
+ 1799 1339
= 6717 8
+ 1851 1419
= 6719 1332
imp 6718 6720
imp 1446 6721
all 6722
+ 4471 1355
= 6724 8
+ 4565 1429
= 6726 269
imp 6725 6727
imp 1458 6728
all 6729
all 6730
spec 4581 1306 4582
spec 6731 57 6732
spec 6723 1774 6733
spec 6716 20 6734
mp 1446 6735 1501
+ 1877 1447
= 6737 1877
imp 1304 6738
imp 1304 6739
= 6737 1332
imp 2057 6741
imp 1304 6742
all 6743
= 6737 269
imp 2057 6745
imp 1337 6746
all 6747
all 6748
spec 4607 1 4608
spec 6749 57 6750
spec 6744 57 6751
spec 6740 123 6752
mp 1304 6753 1395
mp 1304 6754 1395
mp 6710 6736 6755
mp 6682 6708 6756
mp 6654 6680 6757
= 6353 4623
imp 5234 6759
imp 4621 6760
= 6372 11
imp 4811 6762
imp 4627 6763
all 6764
spec 4641 28 4642
spec 6765 4443 6766
spec 6761 5110 6767
mp 4619 6768 5105
mp 5231 6769 5460
subst 6638 6652 5621 6758 6770
mp 6637 6651 6771
subst 6636 5622 4439 5715 6772
spec 249 6360 1177
subst 6633 6634 4439 6773 6774
mp 6611 6632 6775
mp 5591 6776 6201
subst 6414 5471 4439 5590 6777
subst 6414 4439 6405 6610 6778
mp 6411 6412 6779
intro 6780
mp 6371 6409 6781
+ 4368 0
= 6783 4378
imp 6784 95
all 6785
imp 6786 95
+ 4389 0
= 6788 4394
imp 6789 95
all 6790
imp 6791 95
+ 4394 8
= 6380 6793
imp 6794 95
all 6795
imp 6796 95
imp 6348 6797
imp 6792 6798
+ 4411 0
= 6800 4634
imp 6801 95
all 6802
imp 6803 95
+ 5860 0
+ 4634 8
= 6805 6806
imp 6807 95
all 6808
imp 6809 95
imp 119 6810
imp 6804 6811
all 6812
+ 258 2810
+ 6814 0
= 6815 123
imp 6816 95
all 6817
imp 6818 95
+ 6814 20
+ 6820 0
= 6821 146
imp 6822 95
all 6823
imp 6824 95
imp 119 6825
imp 6819 6826
all 6827
all 6828
spec 155 23 1177
spec 6829 4427 6830
spec 6813 1203 6831
spec 6799 28 6832
= 22 57
imp 6834 95
all 6835
imp 6836 95
= 124 144
imp 6838 95
all 6839
imp 6840 95
= 139 4393
imp 6842 95
all 6843
imp 6844 95
+ 4393 8
= 6788 6846
imp 6847 95
all 6848
imp 6849 95
imp 2833 6850
imp 6845 6851
= 3295 4633
imp 6853 95
all 6854
imp 6855 95
+ 4633 8
= 3300 6857
imp 6858 95
all 6859
imp 6860 95
imp 119 6861
imp 6856 6862
all 6863
spec 3323 146 3324
spec 6864 11 6865
spec 6852 57 6866
spec 3333 146 3334
mp 1037 6868 1177
mp 6841 6867 6869
spec 2834 57 2835
mp 1025 6871 1177
mp 6837 6870 6872
mp 6787 6833 6873
mp 6341 6874 1177
mp 6367 6782 6875
mp 6359 6361 6876
intro 6877
mp 6342 6352 6878
mp 4329 6337 6879
intro 6880
intro 6881
gen 6882
gen 6883
gen 6884
gen 6885
mp 1044 1177 6886
= 1204 20
imp 6888 95
all 6889
imp 6890 95
imp 6891 95
spec 1221 8 1222
+ 4427 20
s 6894
+ 6895 0
= 6896 6894
imp 6897 95
all 6898
imp 6899 95
+ 28 57
+ 6901 8
spec 192 6902 1177
= 1234 6894
imp 6904 95
all 6905
imp 6906 95
= 6896 1233
imp 6908 95
all 6909
imp 6910 95
+ 4378 123
s 6912
+ 6913 0
= 6914 1246
imp 6915 95
all 6916
imp 6917 95
= 6914 8
imp 6919 95
all 6920
imp 6921 95
imp 1255 6922
imp 6918 6923
+ 4394 138
s 6925
+ 6926 0
= 6927 20
imp 6928 95
all 6929
imp 6930 95
= 6927 8
imp 6932 95
all 6933
imp 6934 95
imp 119 6935
imp 6931 6936
all 6937
s 6902
spec 136 6939 1177
spec 6938 1278 6940
spec 6924 6902 6941
+ 6939 1
= 6943 1278
spec 6909 1 1177
+ 6895 1
= 6946 0
= 6939 1292
= 6895 2275
= 6946 2278
imp 2277 6950
imp 6949 6951
= 6913 8
+ 6913 1
= 6954 11
imp 2277 6955
imp 6953 6956
all 6957
= 6926 8
+ 6926 20
= 6960 11
imp 239 6961
imp 6959 6962
all 6963
all 6964
spec 246 6939 1177
spec 6965 1 6966
spec 6958 1292 6967
spec 6952 2146 6968
= 6895 0
+ 57 6902
+ 57 6894
= 6972 0
= 6902 2304
= 6894 0
= 6972 1924
imp 6975 6976
imp 1922 6977
= 6912 0
+ 57 6912
= 6980 11
imp 6979 6981
imp 1928 6982
all 6983
spec 1940 6902 1941
spec 6984 1765 6985
spec 6978 2304 6986
mp 1920 6987 1977
+ 61 1767
+ 6989 1533
+ 1767 1296
= 6991 2303
+ 61 1775
+ 6993 1542
= 6994 2311
imp 6682 6995
imp 1304 6996
= 6683 8
= 6685 1332
imp 6998 6999
imp 1304 7000
all 7001
= 6691 269
imp 6690 7003
imp 1337 7004
all 7005
all 7006
+ 4472 123
= 7008 8
+ 4525 1360
= 7010 269
imp 7009 7011
imp 1337 7012
all 7013
all 7014
all 7015
spec 1376 1767 1389
spec 7016 1296 7017
spec 7007 57 7018
spec 7002 2303 7019
spec 6997 0 7020
mp 1304 7021 1395
+ 1766 1295
= 7023 1766
+ 1834 1401
= 7025 2348
imp 6710 7026
imp 1446 7027
= 6711 8
= 6713 1332
imp 7029 7030
imp 1446 7031
all 7032
= 6719 269
imp 6718 7034
imp 1458 7035
all 7036
all 7037
+ 4471 123
= 7039 8
+ 4565 1466
= 7041 269
imp 7040 7042
imp 1458 7043
all 7044
all 7045
all 7046
spec 1482 1766 1495
spec 7047 1295 7048
spec 7038 57 7049
spec 7033 1766 7050
spec 7028 8 7051
mp 1446 7052 1501
spec 6740 20 6752
mp 1304 7054 1395
mp 1304 7055 1395
mp 7024 7053 7056
mp 6992 7022 7057
= 6901 6989
= 4427 4442
+ 4442 0
= 6894 7061
imp 239 7062
imp 7060 7063
= 4378 8
= 6912 11
imp 2076 7066
imp 7065 7067
all 7068
+ 4394 20
= 7070 11
imp 239 7071
imp 4627 7072
all 7073
all 7074
spec 246 6901 1177
spec 7075 8 7076
spec 7069 6989 7077
spec 7064 1533 7078
= 4427 0
+ 61 1981
+ 7081 1765
+ 1981 1764
= 7083 1767
+ 61 1987
+ 7085 1778
= 7086 6993
imp 4706 7087
imp 1304 7088
= 4707 8
= 4710 1332
imp 7090 7091
imp 1304 7092
all 7093
= 4717 269
imp 4715 7095
imp 1337 7096
all 7097
all 7098
+ 4724 1360
= 7100 269
imp 2431 7101
imp 1337 7102
all 7103
all 7104
all 7105
spec 1376 1981 1389
spec 7106 1764 7107
spec 7099 57 7108
spec 7094 1767 7109
spec 7089 0 7110
mp 1304 7111 1395
+ 2025 1833
= 7113 1834
imp 2449 7114
imp 1615 7115
= 4748 1621
imp 2456 7117
imp 1615 7118
all 7119
= 4752 269
imp 2464 7121
imp 1626 7122
all 7123
all 7124
+ 2474 1360
= 7126 269
imp 2473 7127
imp 1626 7128
all 7129
all 7130
all 7131
spec 1646 1980 1647
spec 7132 1763 7133
spec 7125 1 7134
spec 7120 1766 7135
spec 7116 8 7136
mp 1615 7137 1653
mp 2447 7138 2515
mp 7084 7112 7139
= 28 7081
= 146 4647
+ 4647 0
= 4427 7143
imp 1946 7144
imp 7142 7145
= 144 8
= 4378 11
imp 1946 7148
imp 7147 7149
all 7150
+ 4393 20
= 7152 11
imp 239 7153
imp 4795 7154
all 7155
all 7156
spec 246 28 1177
spec 7157 57 7158
spec 7151 7081 7159
spec 7146 1765 7160
+ 1982 1535
+ 1981 1534
= 7163 1981
+ 1990 1543
= 7165 7085
imp 4869 7166
imp 1446 7167
= 4870 8
= 4872 1332
imp 7169 7170
imp 1446 7171
all 7172
= 4878 269
imp 4877 7174
imp 1458 7175
all 7176
all 7177
spec 2439 1534 2440
spec 7178 57 7179
spec 7173 1981 7180
spec 7168 0 7181
mp 1446 7182 1501
+ 1980 1295
= 7184 1980
+ 2025 1587
= 7186 2025
imp 4907 7187
imp 1615 7188
= 4908 8
= 4910 1621
imp 7190 7191
imp 1615 7192
all 7193
= 4916 269
imp 4915 7195
imp 1626 7196
all 7197
all 7198
spec 7132 1295 7133
spec 7199 1 7200
spec 7194 1980 7201
spec 7189 8 7202
mp 1615 7203 1653
spec 4938 20 4950
mp 1304 7205 1395
mp 1615 7206 1653
mp 7185 7204 7207
mp 7164 7183 7208
= 146 2520
imp 115 7210
imp 2519 7211
spec 1670 1982 5384
spec 7212 1535 7213
mp 2075 7214 2132
mp 1658 7215 1756
subst 5234 7162 7081 7209 7216
mp 7141 7161 7217
mp 1920 7218 1977
subst 7080 7082 6989 7140 7219
mp 7059 7079 7220
mp 1659 7221 1721
subst 6975 6990 2304 7058 7222
mp 6974 6988 7223
subst 6973 2305 1292 2380 7224
spec 249 6902 1177
subst 6970 6971 1292 7225 7226
mp 6948 6969 7227
mp 2273 7228 2773
subst 6947 2147 1292 2272 7229
subst 6947 1292 1278 2145 7230
mp 6944 6945 7231
intro 7232
mp 6911 6942 7233
= 22 4427
imp 7235 95
all 7236
imp 7237 95
= 2784 4378
imp 7239 95
all 7240
imp 7241 95
+ 4378 8
= 1251 7243
imp 7244 95
all 7245
imp 7246 95
imp 1215 7247
imp 7242 7248
= 2796 4394
imp 7250 95
all 7251
imp 7252 95
= 2801 6793
imp 7254 95
all 7255
imp 7256 95
imp 119 7257
imp 7253 7258
all 7259
spec 2825 6901 2826
spec 7260 1277 7261
spec 7249 8 7262
= 28 146
imp 7264 95
all 7265
imp 7266 95
+ 144 8
= 2784 7268
imp 7269 95
all 7270
imp 7271 95
imp 119 7272
imp 6841 7273
= 145 6846
imp 7275 95
all 7276
imp 7277 95
imp 119 7278
imp 6845 7279
all 7280
= 3295 123
imp 7282 95
all 7283
imp 7284 95
= 3300 146
imp 7286 95
all 7287
imp 7288 95
imp 119 7289
imp 7285 7290
all 7291
all 7292
spec 155 8 1177
spec 7293 28 7294
spec 7281 0 7295
spec 7274 57 7296
imp 239 132
spec 121 8 1177
spec 7298 28 7299
mp 1045 7300 1177
mp 7267 7297 7301
mp 1033 7302 1177
mp 7238 7263 7303
mp 6891 7304 1177
mp 6907 7234 7305
mp 6900 6903 7306
intro 7307
mp 6892 6893 7308
intro 7309
intro 7310
gen 7311
gen 7312
gen 7313
mp 1054 1177 7314
+ 1277 0
= 7316 408
imp 7317 95
all 7318
imp 7319 95
imp 7320 95
= 1204 8
imp 7322 95
all 7323
imp 7324 95
imp 7325 95
= 11 408
imp 7327 95
all 7328
imp 7329 95
imp 7326 7330
spec 236 9 1177
spec 7331 179 7332
+ 20 408
s 7334
+ 7335 0
= 7336 7334
imp 7337 95
all 7338
imp 7339 95
+ 8 179
spec 192 7341 1177
+ 146 1277
+ 7343 0
= 7344 7334
imp 7345 95
all 7346
imp 7347 95
= 7336 7343
imp 7349 95
all 7350
imp 7351 95
+ 123 488
s 7353
+ 7354 0
+ 144 1203
= 7355 7356
imp 7357 95
all 7358
imp 7359 95
+ 7356 0
= 7361 8
imp 7362 95
all 7363
imp 7364 95
= 7355 8
imp 7366 95
all 7367
imp 7368 95
imp 7365 7369
imp 7360 7370
+ 138 490
s 7372
+ 7373 0
= 7374 20
imp 7375 95
all 7376
imp 7377 95
= 7374 8
imp 7379 95
all 7380
imp 7381 95
imp 119 7382
imp 7378 7383
all 7384
s 9
+ 28 7386
s 7341
spec 136 7388 1177
spec 7385 7387 7389
spec 7371 7341 7390
+ 7388 0
= 7392 7387
spec 7350 0 1177
+ 7335 8
= 7395 0
= 0 7343
= 7343 0
+ 54 2928
+ 7081 7399
+ 54 2934
+ 7085 7401
= 7402 1317
imp 2936 7403
imp 1304 7404
+ 54 2943
+ 4709 7406
= 7407 1332
imp 2945 7408
imp 1304 7409
all 7410
+ 54 2953
+ 4716 7412
= 7413 269
imp 2955 7414
imp 1337 7415
all 7416
all 7417
spec 7106 2928 7107
spec 7418 57 7419
spec 7411 1291 7420
spec 7405 0 7421
mp 1304 7422 1395
mp 2932 7423 3019
= 7386 7399
= 1277 0
= 7343 7143
imp 7426 7427
imp 7142 7428
= 7356 11
imp 1511 7430
imp 7147 7431
all 7432
spec 7157 7386 7158
spec 7433 7081 7434
spec 7429 7399 7435
mp 7141 7436 7217
+ 57 9
= 1760 0
+ 1765 2541
+ 1778 2547
= 7441 7401
imp 3042 7442
imp 1615 7443
+ 1790 2554
= 7445 1621
imp 3048 7446
imp 1615 7447
all 7448
+ 1803 2562
= 7450 269
imp 3055 7451
imp 1626 7452
all 7453
all 7454
spec 1822 2396 1823
spec 7455 1 7456
spec 7449 2928 7457
spec 7444 0 7458
mp 1615 7459 1653
mp 3040 7460 3114
= 1760 1924
imp 2675 7462
imp 1922 7463
= 1761 11
imp 1923 7465
imp 1928 7466
all 7467
spec 1940 9 1941
spec 7468 1765 7469
spec 7464 2541 7470
mp 1920 7471 1977
mp 2652 7472 2743
subst 7439 7440 7399 7461 7473
spec 249 9 1177
subst 7426 7438 7399 7474 7475
mp 7425 7437 7476
subst 7398 7400 1292 7424 7477
refl 7387
law 7479
subst 7397 7387 1292 7478 7480
+ 54 1291
+ 7482 1535
+ 54 1312
+ 7484 1543
= 7485 1317
imp 2151 7486
imp 1446 7487
+ 54 2157
+ 7489 1552
= 7490 1332
imp 2159 7491
imp 1446 7492
all 7493
+ 54 2167
+ 7495 1562
= 7496 269
imp 2169 7497
imp 1458 7498
all 7499
all 7500
+ 54 2180
+ 7502 1466
= 7503 269
imp 2182 7504
imp 1458 7505
all 7506
all 7507
all 7508
spec 1482 1291 1495
spec 7509 1534 7510
spec 7501 57 7511
spec 7494 1291 7512
spec 7488 0 7513
mp 1446 7514 1501
mp 2149 7515 2271
= 7388 7482
+ 726 1312
= 7335 7518
+ 7518 0
= 7395 7520
imp 115 7521
imp 7519 7522
= 7354 8
+ 7354 20
= 7525 11
imp 239 7526
imp 7524 7527
all 7528
= 7373 8
+ 7373 20
= 7531 11
imp 239 7532
imp 7530 7533
all 7534
all 7535
spec 246 7388 1177
spec 7536 0 7537
spec 7529 7482 7538
spec 7523 1535 7539
= 7335 0
+ 57 7341
+ 57 7334
= 7543 0
+ 54 2303
+ 1765 7545
+ 54 2308
+ 1778 7547
= 7548 7484
imp 2310 7549
imp 1615 7550
+ 54 2316
+ 1790 7552
= 7553 1621
imp 2318 7554
imp 1615 7555
all 7556
+ 54 2325
+ 1803 7558
= 7559 269
imp 2327 7560
imp 1626 7561
all 7562
all 7563
spec 1822 2303 1823
spec 7564 1 7565
spec 7557 1291 7566
spec 7551 0 7567
mp 1615 7568 1653
mp 2307 7569 2379
= 7341 7545
= 7334 0
= 7543 1924
imp 7572 7573
imp 1922 7574
= 7353 0
+ 57 7353
= 7577 11
imp 7576 7578
imp 1928 7579
all 7580
spec 1940 7341 1941
spec 7581 1765 7582
spec 7575 7545 7583
mp 1920 7584 1977
+ 1533 1768
+ 1542 1779
= 7587 7547
imp 3182 7588
imp 1615 7589
+ 1551 1791
= 7591 1621
imp 3188 7592
imp 1615 7593
all 7594
+ 1561 1804
= 7596 269
imp 3195 7597
imp 1626 7598
all 7599
all 7600
+ 1569 1360
= 7602 269
imp 1358 7603
imp 1626 7604
all 7605
all 7606
all 7607
spec 1646 1296 1647
spec 7608 1767 7609
spec 7601 1 7610
spec 7595 2303 7611
spec 7590 0 7612
mp 1615 7613 1653
mp 3180 7614 3254
= 7334 1662
imp 1923 7616
imp 1661 7617
= 7353 11
imp 1929 7619
imp 238 7620
all 7621
spec 1671 179 1672
spec 7622 1533 7623
spec 7618 1768 7624
mp 1659 7625 1721
mp 1919 7626 2136
subst 7572 7586 7545 7615 7627
mp 7571 7585 7628
subst 7544 7546 7482 7570 7629
spec 249 7341 1177
subst 7541 7542 7482 7630 7631
mp 7517 7540 7632
mp 1658 7633 1756
subst 7396 7483 1292 7516 7634
subst 7396 1292 7387 7481 7635
mp 7393 7394 7636
intro 7637
mp 7352 7391 7638
= 170 20
imp 7640 95
all 7641
imp 7642 95
= 7361 146
imp 7644 95
all 7645
imp 7646 95
imp 7325 7647
imp 6267 7648
+ 7152 0
= 7650 2789
imp 7651 95
all 7652
imp 7653 95
imp 119 7654
imp 6272 7655
all 7656
= 6279 123
imp 7658 95
all 7659
imp 7660 95
= 6284 146
imp 7662 95
all 7663
imp 7664 95
imp 119 7665
imp 7661 7666
all 7667
all 7668
spec 155 28 1177
spec 7669 8 7670
spec 7657 7386 7671
spec 7649 179 7672
= 145 8
imp 7674 95
all 7675
imp 7676 95
imp 5234 7677
spec 121 28 1177
spec 7678 8 7679
refl 8
law 7681
subst 568 8 28 1177 7682
mp 116 7680 7683
mp 7643 7673 7684
mp 7320 7685 1177
mp 7348 7639 7686
mp 7340 7342 7687
intro 7688
mp 7321 7333 7689
intro 7690
gen 7691
gen 7692
gen 7693
mp 1062 1177 7694
= 124 1087
imp 7696 95
all 7697
imp 7698 95
= 1102 123
imp 7700 95
all 7701
imp 7702 95
+ 1114 0
= 7704 8
imp 7705 95
all 7706
imp 7707 95
= 11 1114
imp 7709 95
all 7710
imp 7711 95
= 1087 0
imp 7712 7713
imp 7708 7714
spec 225 897 1177
spec 7715 20 7716
= 510 1087
imp 7718 95
all 7719
imp 7720 95
imp 7721 95
= 489 8
imp 7723 95
all 7724
imp 7725 95
imp 7726 95
= 11 138
imp 7728 95
all 7729
imp 7730 95
imp 7727 7731
spec 236 20 1177
spec 7732 897 7733
+ 146 1087
s 7735
+ 7736 0
= 7737 7735
imp 7738 95
all 7739
imp 7740 95
+ 28 897
spec 192 7742 1177
+ 21 20
+ 7744 408
+ 7745 0
= 7746 7735
imp 7747 95
all 7748
imp 7749 95
= 7737 7745
imp 7751 95
all 7752
imp 7753 95
+ 144 1114
s 7755
+ 7756 0
+ 240 123
+ 7758 488
= 7757 7759
imp 7760 95
all 7761
imp 7762 95
+ 7759 0
= 7764 8
imp 7765 95
all 7766
imp 7767 95
= 7757 8
imp 7769 95
all 7770
imp 7771 95
imp 7768 7772
imp 7763 7773
* 288 138
+ 4393 7775
s 7776
+ 7777 0
= 7778 20
imp 7779 95
all 7780
imp 7781 95
= 7778 8
imp 7783 95
all 7784
imp 7785 95
imp 119 7786
imp 7782 7787
all 7788
+ 11 8
+ 7790 179
s 7742
spec 136 7792 1177
spec 7789 7791 7793
spec 7774 7742 7794
+ 7792 1
= 7796 7791
spec 7752 1 1177
+ 7736 1
= 7799 0
+ 897 1766
+ 61 7801
= 0 7745
= 7745 0
+ 897 1295
+ 61 7805
+ 7806 1768
+ 7805 1767
= 7808 7801
+ 1087 1306
+ 7810 1775
+ 1087 1774
= 7811 7812
+ 61 7810
+ 7814 1779
+ 61 7812
= 7815 7816
imp 7813 7817
imp 1304 7818
+ 1114 1322
+ 7820 1787
= 7821 8
+ 61 7820
+ 7823 1791
= 7824 1332
imp 7822 7825
imp 1304 7826
all 7827
+ 7775 1339
+ 7829 1800
= 7830 8
+ 61 7829
+ 7832 1804
= 7833 269
imp 7831 7834
imp 1337 7835
all 7836
all 7837
* 288 259
+ 7839 1355
+ 7840 123
= 7841 8
+ 61 7840
+ 7843 1360
= 7844 269
imp 7842 7845
imp 1337 7846
all 7847
all 7848
all 7849
spec 1376 7805 1389
spec 7850 1767 7851
spec 7838 57 7852
spec 7828 7801 7853
spec 7819 0 7854
mp 1304 7855 1395
+ 300 1306
+ 7857 1834
+ 300 1774
= 7858 7859
imp 3210 7860
imp 2239 7861
+ 300 1322
+ 7863 1842
= 7864 301
imp 3216 7865
imp 2239 7866
all 7867
= 2238 20
+ 300 1339
+ 7870 1851
= 7871 269
imp 3223 7872
imp 7869 7873
all 7874
all 7875
+ 300 1355
+ 7877 1360
= 7878 269
imp 1428 7879
imp 7869 7880
all 7881
all 7882
all 7883
+ 300 138
+ 7885 1360
= 7886 269
imp 263 7887
imp 7869 7888
all 7889
all 7890
all 7891
all 7892
+ 288 259
= 7894 20
+ 7885 267
= 7896 269
imp 263 7897
imp 7895 7898
all 7899
all 7900
all 7901
all 7902
all 7903
spec 278 288 1177
spec 7904 1 7905
spec 7893 1295 7906
spec 7884 1766 7907
spec 7876 288 7908
spec 7868 1766 7909
spec 7862 8 7910
mp 2239 7911 2269
mp 3208 7912 3253
mp 7809 7856 7913
= 7790 7806
+ 1288 7810
= 7744 7916
+ 7916 0
= 7745 7918
imp 1923 7919
imp 7917 7920
= 7758 8
= 7759 11
imp 1929 7923
imp 7922 7924
all 7925
+ 262 138
= 7927 8
+ 7927 20
= 7929 11
imp 239 7930
imp 7928 7931
all 7932
all 7933
spec 246 7790 1177
spec 7934 179 7935
spec 7926 7806 7936
spec 7921 1768 7937
= 7744 0
+ 1297 1533
+ 1296 1296
= 7941 7805
+ 1307 1307
= 7943 7810
+ 1314 1542
= 7945 7814
imp 7944 7946
imp 1304 7947
+ 1323 1323
= 7949 8
+ 1329 1551
= 7951 1332
imp 7950 7952
imp 1304 7953
all 7954
+ 1340 1340
= 7956 8
+ 1346 1561
= 7958 269
imp 7957 7959
imp 1337 7960
all 7961
all 7962
spec 1367 1296 1390
spec 7963 57 7964
spec 7955 7805 7965
spec 7948 0 7966
mp 1304 7967 1395
+ 1401 1401
= 7969 7857
imp 1586 7970
imp 1875 7971
+ 1410 1410
= 7973 301
imp 1593 7974
imp 1875 7975
all 7976
= 1874 20
+ 1419 1419
= 7979 269
imp 1601 7980
imp 7978 7981
all 7982
all 7983
+ 1429 1466
= 7985 269
imp 1428 7986
imp 7978 7987
all 7988
all 7989
all 7990
+ 1368 1466
= 7992 269
imp 263 7993
imp 7978 7994
all 7995
all 7996
all 7997
all 7998
spec 1387 57 1388
spec 7999 1295 8000
spec 7991 1295 8001
spec 7984 288 8002
spec 7977 1295 8003
spec 7972 8 8004
mp 1875 8005 1915
mp 1584 8006 1655
mp 7942 7968 8007
= 7744 1512
imp 239 8009
imp 1510 8010
= 7758 11
imp 2076 8012
imp 1516 8013
all 8014
spec 1527 8 1528
spec 8015 1297 8016
spec 8011 1533 8017
mp 1508 8018 1758
mp 1659 8019 1721
subst 7939 7940 7806 8008 8020
mp 7915 7938 8021
mp 1919 8022 2136
subst 7804 7807 7802 7914 8023
refl 7791
law 8025
subst 7803 7791 7802 8024 8026
+ 7802 2146
+ 7801 1534
= 8029 7801
+ 7812 1539
= 8031 7812
+ 7816 2152
= 8033 7816
imp 8032 8034
imp 1304 8035
+ 1114 1786
+ 8037 1548
= 8038 8
+ 61 8037
+ 8040 2161
= 8041 1332
imp 8039 8042
imp 1304 8043
all 8044
+ 7775 1799
+ 8046 1558
= 8047 8
+ 61 8046
+ 8049 2171
= 8050 269
imp 8048 8051
imp 1337 8052
all 8053
all 8054
+ 7839 4471
+ 8056 123
= 8057 8
+ 61 8056
+ 8059 1360
= 8060 269
imp 8058 8061
imp 1337 8062
all 8063
all 8064
all 8065
spec 1376 7801 1389
spec 8066 1534 8067
spec 8055 57 8068
spec 8045 7801 8069
spec 8036 0 8070
mp 1304 8071 1395
+ 7859 1587
= 8073 7859
imp 6710 8074
imp 2239 8075
+ 300 1786
+ 8077 1594
= 8078 301
imp 7029 8079
imp 2239 8080
all 8081
+ 300 1799
+ 8083 1602
= 8084 269
imp 6718 8085
imp 7869 8086
all 8087
all 8088
+ 300 4471
+ 8090 1360
= 8091 269
imp 7040 8092
imp 7869 8093
all 8094
all 8095
all 8096
spec 7893 1766 7906
spec 8097 1295 8098
spec 8089 288 8099
spec 8082 1766 8100
spec 8076 8 8101
mp 2239 8102 2269
mp 7024 8103 7056
mp 8030 8072 8104
= 7792 7802
+ 1288 7812
= 7736 8107
+ 8107 0
= 7799 8109
imp 2277 8110
imp 8108 8111
= 7756 8
+ 7756 1
= 8114 11
imp 2277 8115
imp 8113 8116
all 8117
= 7777 8
+ 7777 20
= 8120 11
imp 239 8121
imp 8119 8122
all 8123
all 8124
spec 246 7792 1177
spec 8125 1 8126
spec 8118 7802 8127
spec 8112 2146 8128
= 7736 0
+ 57 7742
+ 57 7735
= 8132 0
+ 897 1980
+ 61 8134
+ 1765 8135
+ 1764 8134
= 8137 7801
+ 1087 1986
+ 1773 8139
= 8140 7812
+ 61 8139
+ 1778 8142
= 8143 7816
imp 8141 8144
imp 1446 8145
+ 1114 1995
+ 1785 8147
= 8148 8
+ 61 8147
+ 1790 8150
= 8151 1332
imp 8149 8152
imp 1446 8153
all 8154
+ 7775 2005
+ 1798 8156
= 8157 8
+ 61 8156
+ 1803 8159
= 8160 269
imp 8158 8161
imp 1458 8162
all 8163
all 8164
spec 2341 8134 2342
spec 8165 57 8166
spec 8155 7801 8167
spec 8146 0 8168
mp 1446 8169 1501
+ 300 1986
+ 1833 8171
= 8172 7859
imp 2024 8173
imp 1444 8174
+ 300 1995
+ 1841 8176
= 8177 301
imp 2031 8178
imp 1444 8179
all 8180
= 1443 20
+ 300 2005
+ 1850 8183
= 8184 269
imp 2039 8185
imp 8182 8186
all 8187
all 8188
+ 300 123
+ 1860 8190
= 8191 269
imp 1859 8192
imp 8182 8193
all 8194
all 8195
all 8196
+ 1474 8190
= 8198 269
imp 263 8199
imp 8182 8200
all 8201
all 8202
all 8203
all 8204
spec 1493 288 1494
spec 8205 1763 8206
spec 8197 1980 8207
spec 8189 288 8208
spec 8181 1766 8209
spec 8175 8 8210
mp 1444 8211 1503
mp 2022 8212 2072
mp 8138 8170 8213
= 7742 8135
= 7735 0
= 8132 1924
imp 8216 8217
imp 1922 8218
= 7755 0
+ 57 7755
= 8221 11
imp 8220 8222
imp 1928 8223
all 8224
spec 1940 7742 1941
spec 8225 1765 8226
spec 8219 8135 8227
mp 1920 8228 1977
+ 54 7805
+ 7081 8230
+ 1981 7805
= 8232 8134
+ 1987 7810
= 8234 8139
+ 54 7810
+ 7085 8236
= 8237 8142
imp 8235 8238
imp 1304 8239
+ 1996 7820
= 8241 8
+ 54 7820
+ 4709 8243
= 8244 1332
imp 8242 8245
imp 1304 8246
all 8247
+ 2006 7829
= 8249 8
+ 54 7829
+ 4716 8251
= 8252 269
imp 8250 8253
imp 1337 8254
all 8255
all 8256
spec 7106 7805 7107
spec 8257 57 8258
spec 8248 8134 8259
spec 8240 0 8260
mp 1304 8261 1395
+ 2025 7857
= 8263 8171
imp 4907 8264
imp 1444 8265
+ 2032 7863
= 8267 301
imp 7190 8268
imp 1444 8269
all 8270
+ 2040 7870
= 8272 269
imp 4915 8273
imp 8182 8274
all 8275
all 8276
+ 2474 8190
= 8278 269
imp 2473 8279
imp 8182 8280
all 8281
all 8282
all 8283
spec 8205 1980 8206
spec 8284 1295 8285
spec 8277 288 8286
spec 8271 1980 8287
spec 8266 8 8288
mp 1444 8289 1503
mp 7185 8290 7207
mp 8233 8262 8291
= 897 8230
= 7735 7143
imp 7713 8294
imp 7142 8295
= 1114 0
= 7755 11
imp 8297 8298
imp 7147 8299
all 8300
spec 7157 897 7158
spec 8301 7081 8302
spec 8296 8230 8303
mp 7141 8304 7217
* 288 1533
* 288 1296
= 8307 7805
* 288 1
= 8309 1
* 288 1307
= 8311 7810
* 288 1542
= 8313 8236
imp 8312 8314
imp 8310 8315
* 288 1323
= 8317 8
* 288 1551
= 8319 1621
imp 8318 8320
imp 8310 8321
all 8322
= 8309 20
* 288 1340
= 8325 8
* 288 1561
= 8327 269
imp 8326 8328
imp 8324 8329
all 8330
all 8331
= 1114 8
* 288 1360
= 8334 269
imp 8333 8335
imp 8324 8336
all 8337
all 8338
all 8339
= 7775 20
* 288 975
= 8342 269
imp 8333 8343
imp 8341 8344
all 8345
all 8346
all 8347
all 8348
spec 984 288 1177
spec 8349 1 8350
spec 8340 1296 8351
spec 8332 1 8352
spec 8323 7805 8353
spec 8316 0 8354
spec 52 288 1177
mp 8310 8355 8356
* 288 1295
= 8358 1295
* 288 57
= 8360 288
* 288 1306
= 8362 1306
* 288 1401
= 8364 7857
imp 8363 8365
imp 8361 8366
* 288 1322
= 8368 8
* 288 1410
= 8370 301
imp 8369 8371
imp 8361 8372
all 8373
= 8360 20
* 288 1339
= 8376 8
* 288 1419
= 8378 269
imp 8377 8379
imp 8375 8380
all 8381
all 8382
* 288 1466
= 8384 269
imp 8333 8385
imp 8375 8386
all 8387
all 8388
all 8389
spec 8349 57 8350
spec 8390 1295 8391
spec 8383 288 8392
spec 8374 1295 8393
spec 8367 8 8394
spec 59 288 1177
mp 8361 8395 8396
* 288 1447
= 8398 1447
imp 8310 8399
imp 8310 8400
= 8309 8
= 8398 1621
imp 8402 8403
imp 8310 8404
all 8405
= 8398 269
imp 8402 8407
imp 8324 8408
all 8409
all 8410
spec 8340 1 8351
spec 8411 1 8412
spec 8406 1 8413
spec 8401 20 8414
mp 8310 8415 8356
mp 8310 8416 8356
mp 8359 8397 8417
mp 8308 8357 8418
= 288 288
= 1087 300
imp 239 8421
imp 8420 8422
= 288 8
= 1114 65
imp 2076 8425
imp 8424 8426
all 8427
= 1087 65
imp 239 8429
imp 8424 8430
all 8431
all 8432
spec 969 288 1177
spec 8433 8 8434
spec 8428 288 8435
spec 8423 1533 8436
mp 8420 8437 4004
mp 1659 8438 1721
subst 7713 8306 8230 8419 8439
mp 8293 8305 8440
subst 8216 8231 8135 8292 8441
mp 8215 8229 8442
subst 8133 8136 7802 8214 8443
spec 249 7742 1177
subst 8130 8131 7802 8444 8445
mp 8106 8129 8446
mp 2273 8447 2773
subst 7800 8028 7802 8105 8448
subst 7800 7802 7791 8027 8449
mp 7797 7798 8450
intro 8451
mp 7754 7795 8452
+ 7744 0
= 8454 146
imp 8455 95
all 8456
imp 8457 95
+ 7758 0
= 8459 144
imp 8460 95
all 8461
imp 8462 95
= 7764 7268
imp 8464 95
all 8465
imp 8466 95
imp 7726 8467
imp 8463 8468
+ 7927 0
= 8470 4393
imp 8471 95
all 8472
imp 8473 95
+ 7929 0
= 8475 6846
imp 8476 95
all 8477
imp 8478 95
imp 119 8479
imp 8474 8480
all 8481
+ 2810 259
+ 8483 0
= 8484 123
imp 8485 95
all 8486
imp 8487 95
+ 8483 20
+ 8489 0
= 8490 146
imp 8491 95
all 8492
imp 8493 95
imp 119 8494
imp 8488 8495
all 8496
all 8497
spec 155 7790 1177
spec 8498 28 8499
spec 8482 179 8500
spec 8469 897 8501
= 8459 2789
imp 8503 95
all 8504
imp 8505 95
imp 132 8506
imp 2788 8507
spec 2809 8 2827
spec 8508 0 8509
mp 2783 8510 2837
spec 7298 0 7299
mp 115 8512 1177
mp 119 8511 8513
mp 8458 8502 8514
mp 7721 8515 1177
mp 7750 8453 8516
mp 7741 7743 8517
intro 8518
mp 7722 7734 8519
mp 7703 7717 8520
+ 1088 0
= 8522 123
imp 8523 95
all 8524
imp 8525 95
imp 8526 95
+ 1115 0
= 8528 8
imp 8529 95
all 8530
imp 8531 95
imp 8532 95
imp 8533 7712
spec 236 897 1177
spec 8534 20 8535
+ 7744 123
s 8537
+ 8538 0
= 8539 8537
imp 8540 95
all 8541
imp 8542 95
+ 7790 20
spec 192 8544 1177
+ 146 1088
+ 8546 0
= 8547 8537
imp 8548 95
all 8549
imp 8550 95
= 8539 8546
imp 8552 95
all 8553
imp 8554 95
+ 7758 138
s 8556
+ 8557 0
+ 144 1115
= 8558 8559
imp 8560 95
all 8561
imp 8562 95
+ 8559 0
= 8564 8
imp 8565 95
all 8566
imp 8567 95
= 8558 8
imp 8569 95
all 8570
imp 8571 95
imp 8568 8572
imp 8563 8573
+ 7927 259
s 8575
+ 8576 0
= 8577 20
imp 8578 95
all 8579
imp 8580 95
= 8577 8
imp 8582 95
all 8583
imp 8584 95
imp 119 8585
imp 8581 8586
all 8587
+ 28 1076
s 8544
spec 136 8590 1177
spec 8588 8589 8591
spec 8574 8544 8592
+ 8590 1
= 8594 8589
spec 8553 1 1177
+ 8538 1
= 8597 0
= 0 8546
= 8546 0
+ 897 1763
+ 54 8601
+ 7081 8602
+ 1981 8601
= 8604 7801
+ 1087 1772
+ 1987 8606
= 8607 7812
+ 54 8606
+ 7085 8609
= 8610 7816
imp 8608 8611
imp 1304 8612
+ 1114 1784
+ 1996 8614
= 8615 8
+ 54 8614
+ 4709 8617
= 8618 1332
imp 8616 8619
imp 1304 8620
all 8621
+ 7775 1797
+ 2006 8623
= 8624 8
+ 54 8623
+ 4716 8626
= 8627 269
imp 8625 8628
imp 1337 8629
all 8630
all 8631
spec 7106 8601 7107
spec 8632 57 8633
spec 8622 7801 8634
spec 8613 0 8635
mp 1304 8636 1395
+ 300 1772
+ 2025 8638
= 8639 7859
imp 2449 8640
imp 1444 8641
+ 300 1784
+ 2032 8643
= 8644 301
imp 2456 8645
imp 1444 8646
all 8647
+ 300 1797
+ 2040 8649
= 8650 269
imp 2464 8651
imp 8182 8652
all 8653
all 8654
spec 8284 1763 8285
spec 8655 288 8656
spec 8648 1766 8657
spec 8642 8 8658
mp 1444 8659 1503
mp 2447 8660 2515
mp 8605 8637 8661
= 1076 8602
= 1088 0
= 8546 7143
imp 8664 8665
imp 7142 8666
= 1115 0
= 8559 11
imp 8668 8669
imp 7147 8670
all 8671
spec 7157 1076 7158
spec 8672 7081 8673
spec 8667 8602 8674
mp 7141 8675 7217
+ 57 897
+ 57 1087
= 8678 0
+ 1765 8230
+ 1764 7805
= 8681 8601
+ 1773 7810
= 8683 8606
+ 1778 8236
= 8685 8609
imp 8684 8686
imp 1615 8687
+ 1785 7820
= 8689 8
+ 1790 8243
= 8691 1621
imp 8690 8692
imp 1615 8693
all 8694
+ 1798 7829
= 8696 8
+ 1803 8251
= 8698 269
imp 8697 8699
imp 1626 8700
all 8701
all 8702
spec 1822 7805 1823
spec 8703 1 8704
spec 8695 8601 8705
spec 8688 0 8706
mp 1615 8707 1653
+ 1833 7857
= 8709 8638
imp 2589 8710
imp 1444 8711
+ 1841 7863
= 8713 301
imp 2595 8714
imp 1444 8715
all 8716
+ 1850 7870
= 8718 269
imp 2602 8719
imp 8182 8720
all 8721
all 8722
spec 8197 1295 8207
spec 8723 288 8724
spec 8717 1763 8725
spec 8712 8 8726
mp 1444 8727 1503
mp 2587 8728 2649
mp 8682 8708 8729
= 8678 1924
imp 7713 8731
imp 1922 8732
+ 57 1114
= 8734 11
imp 8297 8735
imp 1928 8736
all 8737
spec 1940 897 1941
spec 8738 1765 8739
spec 8733 8230 8740
mp 1920 8741 1977
mp 8293 8742 8440
subst 8679 8680 8602 8730 8743
spec 249 897 1177
subst 8664 8677 8602 8744 8745
mp 8663 8676 8746
subst 8600 8603 7802 8662 8747
refl 8589
law 8749
subst 8599 8589 7802 8748 8750
= 8590 7802
= 8538 8107
= 8597 8109
imp 2277 8754
imp 8753 8755
= 8557 8
+ 8557 1
= 8758 11
imp 2277 8759
imp 8757 8760
all 8761
= 8576 8
+ 8576 20
= 8764 11
imp 239 8765
imp 8763 8766
all 8767
all 8768
spec 246 8590 1177
spec 8769 1 8770
spec 8762 7802 8771
spec 8756 2146 8772
= 8538 0
+ 57 8544
+ 57 8537
= 8776 0
= 8544 8135
= 8537 0
= 8776 1924
imp 8779 8780
imp 1922 8781
= 8556 0
+ 57 8556
= 8784 11
imp 8783 8785
imp 1928 8786
all 8787
spec 1940 8544 1941
spec 8788 1765 8789
spec 8782 8135 8790
mp 1920 8791 1977
+ 7806 1982
+ 7805 1981
= 8794 8134
+ 7810 1987
= 8796 8139
+ 7814 1990
= 8798 8142
imp 8797 8799
imp 1304 8800
+ 7820 1996
= 8802 8
+ 7823 1999
= 8804 1332
imp 8803 8805
imp 1304 8806
all 8807
+ 7829 2006
= 8809 8
+ 7832 2009
= 8811 269
imp 8810 8812
imp 1337 8813
all 8814
all 8815
spec 7850 1981 7851
spec 8816 57 8817
spec 8808 8134 8818
spec 8801 0 8819
mp 1304 8820 1395
+ 1295 1980
= 8822 1980
+ 1306 1986
= 8824 1986
+ 7857 2025
= 8826 8171
imp 8825 8827
imp 2239 8828
+ 1322 1995
= 8830 8
+ 7863 2032
= 8832 301
imp 8831 8833
imp 2239 8834
all 8835
+ 1339 2005
= 8837 8
+ 7870 2040
= 8839 269
imp 8838 8840
imp 7869 8841
all 8842
all 8843
spec 7884 1980 7907
spec 8844 288 8845
spec 8836 1980 8846
spec 8829 8 8847
mp 2239 8848 2269
+ 1447 2052
= 8850 2052
imp 1615 8851
imp 1446 8852
= 8850 1332
imp 1620 8854
imp 1446 8855
all 8856
= 8850 269
imp 1620 8858
imp 1458 8859
all 8860
all 8861
spec 1473 1 1496
spec 8862 57 8863
spec 8857 1 8864
spec 8853 20 8865
mp 1446 8866 1501
mp 1615 8867 1653
mp 8823 8849 8868
mp 8795 8821 8869
= 8537 7918
imp 2076 8871
imp 7917 8872
= 8556 11
imp 2080 8874
imp 7922 8875
all 8876
spec 7934 20 7935
spec 8877 7806 8878
spec 8873 1982 8879
mp 7915 8880 8021
mp 2075 8881 2132
subst 8779 8793 8135 8870 8882
mp 8778 8792 8883
subst 8777 8136 7802 8214 8884
spec 249 8544 1177
subst 8774 8775 7802 8885 8886
mp 8752 8773 8887
mp 2273 8888 2773
subst 8598 8028 7802 8105 8889
subst 8598 7802 8589 8751 8890
mp 8595 8596 8891
intro 8892
mp 8555 8593 8893
= 170 7744
imp 8895 95
all 8896
imp 8897 95
= 145 7758
imp 8899 95
all 8900
imp 8901 95
+ 7758 8
= 8564 8903
imp 8904 95
all 8905
imp 8906 95
imp 8532 8907
imp 8902 8908
= 6268 7927
imp 8910 95
all 8911
imp 8912 95
+ 7927 8
= 7650 8914
imp 8915 95
all 8916
imp 8917 95
imp 119 8918
imp 8913 8919
all 8920
spec 7669 7790 7670
spec 8921 1076 8922
spec 8909 20 8923
= 145 3288
imp 8925 95
all 8926
imp 8927 95
imp 119 8928
imp 3287 8929
spec 3308 0 3325
spec 8930 8 8931
mp 3283 8932 3340
spec 121 0 1177
spec 120 8 8934
subst 568 8 0 1177 7682
mp 290 8935 8936
mp 215 8933 8937
mp 8898 8924 8938
mp 8526 8939 1177
mp 8551 8894 8940
mp 8543 8545 8941
intro 8942
mp 8527 8536 8943
mp 7699 8521 8944
intro 8945
intro 8946
gen 8947
gen 8948
gen 8949
mp 1068 1177 8950
spec 7715 179 7716
= 1204 1087
imp 8953 95
all 8954
imp 8955 95
imp 8956 95
spec 1221 897 1222
+ 123 9
+ 8959 1087
s 8960
+ 8961 0
= 8962 8960
imp 8963 95
all 8964
imp 8965 95
+ 20 204
+ 8967 897
spec 192 8968 1177
+ 7744 1203
+ 8970 0
= 8971 8960
imp 8972 95
all 8973
imp 8974 95
= 8962 8970
imp 8976 95
all 8977
imp 8978 95
+ 138 179
+ 8980 1114
s 8981
+ 8982 0
+ 7758 1210
= 8983 8984
imp 8985 95
all 8986
imp 8987 95
+ 8984 0
= 8989 8
imp 8990 95
all 8991
imp 8992 95
= 8983 8
imp 8994 95
all 8995
imp 8996 95
imp 8993 8997
imp 8988 8998
+ 259 408
+ 9000 7775
s 9001
+ 9002 0
= 9003 20
imp 9004 95
all 9005
imp 9006 95
= 9003 8
imp 9008 95
all 9009
imp 9010 95
imp 119 9011
imp 9007 9012
all 9013
+ 7790 1277
s 8968
spec 136 9016 1177
spec 9014 9015 9017
spec 8999 8968 9018
+ 9016 1
= 9020 9015
spec 8977 1 1177
+ 8961 1
= 9023 0
+ 897 1290
+ 61 9025
= 0 8970
= 8970 0
+ 7806 1299
+ 7805 1298
= 9030 9025
+ 7810 1310
+ 1087 1309
= 9032 9033
+ 7814 1315
+ 61 9033
= 9035 9036
imp 9034 9037
imp 1304 9038
+ 7820 1326
= 9040 8
+ 7823 1330
= 9042 1332
imp 9041 9043
imp 1304 9044
all 9045
+ 7829 1343
= 9047 8
+ 7832 1347
= 9049 269
imp 9048 9050
imp 1337 9051
all 9052
all 9053
spec 7850 1298 7851
spec 9054 57 9055
spec 9046 9025 9056
spec 9039 0 9057
mp 1304 9058 1395
+ 7857 1402
+ 300 1309
= 9060 9061
imp 1400 9062
imp 2239 9063
+ 7863 1411
= 9065 301
imp 1409 9066
imp 2239 9067
all 9068
+ 7870 1420
= 9070 269
imp 1418 9071
imp 7869 9072
all 9073
all 9074
spec 7884 1290 7907
spec 9075 288 9076
spec 9069 1290 9077
spec 9064 8 9078
mp 2239 9079 2269
mp 1398 9080 1504
mp 9031 9059 9081
= 8970 7918
imp 1511 9083
imp 7917 9084
= 8984 11
imp 1517 9086
imp 7922 9087
all 9088
spec 7934 1277 7935
spec 9089 7806 9090
spec 9085 1299 9091
mp 7915 9092 8021
mp 1507 9093 2140
subst 9028 9029 9026 9082 9094
refl 9015
law 9096
subst 9027 9015 9026 9095 9097
+ 9026 2146
+ 9025 1534
= 9100 9025
+ 9033 1539
= 9102 9033
+ 9036 2152
= 9104 9036
imp 9103 9105
imp 1304 9106
+ 1114 1325
+ 9108 1548
= 9109 8
+ 61 9108
+ 9111 2161
= 9112 1332
imp 9110 9113
imp 1304 9114
all 9115
+ 7775 1342
+ 9117 1558
= 9118 8
+ 61 9117
+ 9120 2171
= 9121 269
imp 9119 9122
imp 1337 9123
all 9124
all 9125
+ 7839 2179
+ 9127 123
= 9128 8
+ 61 9127
+ 9130 1360
= 9131 269
imp 9129 9132
imp 1337 9133
all 9134
all 9135
all 9136
spec 1376 9025 1389
spec 9137 1534 9138
spec 9126 57 9139
spec 9116 9025 9140
spec 9107 0 9141
mp 1304 9142 1395
+ 9061 1587
= 9144 9061
imp 2200 9145
imp 2239 9146
+ 300 1325
+ 9148 1594
= 9149 301
imp 2206 9150
imp 2239 9151
all 9152
+ 300 1342
+ 9154 1602
= 9155 269
imp 2214 9156
imp 7869 9157
all 9158
all 9159
+ 300 2179
+ 9161 1360
= 9162 269
imp 2223 9163
imp 7869 9164
all 9165
all 9166
all 9167
spec 7893 1290 7906
spec 9168 1295 9169
spec 9160 288 9170
spec 9153 1290 9171
spec 9147 8 9172
mp 2239 9173 2269
mp 2198 9174 2270
mp 9101 9143 9175
= 9016 9026
+ 1288 9033
= 8961 9178
+ 9178 0
= 9023 9180
imp 2277 9181
imp 9179 9182
= 8982 8
+ 8982 1
= 9185 11
imp 2277 9186
imp 9184 9187
all 9188
= 9002 8
+ 9002 20
= 9191 11
imp 239 9192
imp 9190 9193
all 9194
all 9195
spec 246 9016 1177
spec 9196 1 9197
spec 9189 9026 9198
spec 9183 2146 9199
= 8961 0
+ 57 8968
+ 57 8960
= 9203 0
+ 1765 7802
+ 1764 7801
= 9206 9025
+ 1773 7812
= 9208 9033
+ 1778 7816
= 9210 9036
imp 9209 9211
imp 1446 9212
+ 1785 8037
= 9214 8
+ 1790 8040
= 9216 1332
imp 9215 9217
imp 1446 9218
all 9219
+ 1798 8046
= 9221 8
+ 1803 8049
= 9223 269
imp 9222 9224
imp 1458 9225
all 9226
all 9227
spec 2341 7801 2342
spec 9228 57 9229
spec 9220 9025 9230
spec 9213 0 9231
mp 1446 9232 1501
+ 1833 7859
= 9234 9061
imp 1832 9235
imp 1444 9236
+ 1841 8077
= 9238 301
imp 1840 9239
imp 1444 9240
all 9241
+ 1850 8083
= 9243 269
imp 1849 9244
imp 8182 9245
all 9246
all 9247
spec 8197 1766 8207
spec 9248 288 9249
spec 9242 1290 9250
spec 9237 8 9251
mp 1444 9252 1503
mp 1830 9253 1916
mp 9207 9233 9254
= 8968 7802
= 8960 0
= 9203 1924
imp 9257 9258
imp 1922 9259
= 8981 0
+ 57 8981
= 9262 11
imp 9261 9263
imp 1928 9264
all 9265
spec 1940 8968 1941
spec 9266 1765 9267
spec 9260 7802 9268
mp 1920 9269 1977
+ 6989 8230
+ 1767 7805
= 9272 7801
+ 1775 7810
= 9274 7812
+ 6993 8236
= 9276 7816
imp 9275 9277
imp 1304 9278
+ 1787 7820
= 9280 8
+ 4510 8243
= 9282 1332
imp 9281 9283
imp 1304 9284
all 9285
+ 1800 7829
= 9287 8
+ 4517 8251
= 9289 269
imp 9288 9290
imp 1337 9291
all 9292
all 9293
spec 7016 7805 7017
spec 9294 57 9295
spec 9286 7801 9296
spec 9279 0 9297
mp 1304 9298 1395
+ 1834 7857
= 9300 7859
imp 6710 9301
imp 1444 9302
+ 1842 7863
= 9304 301
imp 7029 9305
imp 1444 9306
all 9307
+ 1851 7870
= 9309 269
imp 6718 9310
imp 8182 9311
all 9312
all 9313
+ 4565 8190
= 9315 269
imp 7040 9316
imp 8182 9317
all 9318
all 9319
all 9320
spec 8205 1766 8206
spec 9321 1295 9322
spec 9314 288 9323
spec 9308 1766 9324
spec 9303 8 9325
mp 1444 9326 1503
mp 7024 9327 7056
mp 9273 9299 9328
= 8967 6989
= 8959 4442
= 8960 7061
imp 7713 9332
imp 9331 9333
= 8980 8
= 8981 11
imp 8297 9336
imp 9335 9337
all 9338
= 9000 8
+ 9000 20
= 9341 11
imp 239 9342
imp 9340 9343
all 9344
all 9345
spec 246 8967 1177
spec 9346 897 9347
spec 9339 6989 9348
spec 9334 8230 9349
= 8959 0
+ 1982 3492
+ 1990 3498
= 9353 6993
imp 4706 9354
imp 1446 9355
+ 1999 3505
= 9357 1332
imp 7090 9358
imp 1446 9359
all 9360
+ 2009 3513
= 9362 269
imp 4715 9363
imp 1458 9364
all 9365
all 9366
spec 2439 1764 2440
spec 9367 57 9368
spec 9361 1767 9369
spec 9356 0 9370
mp 1446 9371 1501
mp 7084 9372 7139
= 8959 2520
imp 3575 9374
imp 2519 9375
= 8980 11
imp 2675 9377
imp 1666 9378
all 9379
spec 2535 204 2536
spec 9380 1982 9381
spec 9376 3492 9382
mp 2075 9383 2132
mp 3574 9384 3649
subst 9351 9352 6989 9373 9385
mp 9330 9350 9386
mp 8293 9387 8440
subst 9257 9271 7802 9329 9388
mp 9256 9270 9389
subst 9204 9205 9026 9255 9390
spec 249 8968 1177
subst 9201 9202 9026 9391 9392
mp 9177 9200 9393
mp 2273 9394 2773
subst 9024 9099 9026 9176 9395
subst 9024 9026 9015 9098 9396
mp 9021 9022 9397
intro 9398
mp 8979 9019 9399
= 8454 8959
imp 9401 95
all 9402
imp 9403 95
= 8459 8980
imp 9405 95
all 9406
imp 9407 95
+ 8980 8
= 8989 9409
imp 9410 95
all 9411
imp 9412 95
imp 1215 9413
imp 9408 9414
= 8470 9000
imp 9416 95
all 9417
imp 9418 95
+ 9000 8
= 8475 9420
imp 9421 95
all 9422
imp 9423 95
imp 119 9424
imp 9419 9425
all 9426
spec 8498 8967 8499
spec 9427 1277 9428
spec 9415 897 9429
spec 8508 204 8509
mp 2783 9431 2837
spec 7298 204 7299
mp 205 9433 1177
mp 1101 9432 9434
mp 9404 9430 9435
mp 8956 9436 1177
mp 8975 9400 9437
mp 8966 8969 9438
intro 9439
mp 8957 8958 9440
mp 1106 8952 9441
= 8522 408
imp 9443 95
all 9444
imp 9445 95
imp 9446 95
spec 8534 179 8535
s 7745
+ 9449 0
= 9450 7745
imp 9451 95
all 9452
imp 9453 95
spec 192 7791 1177
+ 8959 1088
+ 9456 0
= 9457 7745
imp 9458 95
all 9459
imp 9460 95
= 9450 9456
imp 9462 95
all 9463
imp 9464 95
s 7759
+ 9466 0
+ 8980 1115
= 9467 9468
imp 9469 95
all 9470
imp 9471 95
+ 9468 0
= 9473 8
imp 9474 95
all 9475
imp 9476 95
= 9467 8
imp 9478 95
all 9479
imp 9480 95
imp 9477 9481
imp 9472 9482
+ 7927 490
s 9484
+ 9485 0
= 9486 20
imp 9487 95
all 9488
imp 9489 95
= 9486 8
imp 9491 95
all 9492
imp 9493 95
imp 119 9494
imp 9490 9495
all 9496
+ 8967 1076
s 7791
spec 136 9499 1177
spec 9497 9498 9500
spec 9483 7791 9501
+ 9499 1
= 9503 9498
spec 9463 1 1177
+ 9449 1
= 9506 0
= 0 9456
= 9456 0
+ 6989 8602
+ 1767 8601
= 9511 9025
+ 1775 8606
= 9513 9033
+ 6993 8609
= 9515 9036
imp 9514 9516
imp 1304 9517
+ 1787 8614
= 9519 8
+ 4510 8617
= 9521 1332
imp 9520 9522
imp 1304 9523
all 9524
+ 1800 8623
= 9526 8
+ 4517 8626
= 9528 269
imp 9527 9529
imp 1337 9530
all 9531
all 9532
spec 7016 8601 7017
spec 9533 57 9534
spec 9525 9025 9535
spec 9518 0 9536
mp 1304 9537 1395
+ 1766 1763
= 9539 1290
+ 1834 8638
= 9541 9061
imp 4549 9542
imp 1444 9543
= 4550 8
+ 1842 8643
= 9546 301
imp 9545 9547
imp 1444 9548
all 9549
+ 1851 8649
= 9551 269
imp 4557 9552
imp 8182 9553
all 9554
all 9555
spec 9321 1763 9322
spec 9556 288 9557
spec 9550 1290 9558
spec 9544 8 9559
mp 1444 9560 1503
spec 4591 20 4611
mp 1304 9562 1395
mp 1875 9563 1915
mp 9540 9561 9564
mp 9512 9538 9565
= 9456 7061
imp 8664 9567
imp 9331 9568
= 9468 11
imp 8668 9570
imp 9335 9571
all 9572
spec 9346 1076 9347
spec 9573 6989 9574
spec 9569 8602 9575
mp 9330 9576 9386
mp 8663 9577 8746
subst 9509 9510 9026 9566 9578
refl 9498
law 9580
subst 9508 9498 9026 9579 9581
= 9499 9026
= 9449 9178
= 9506 9180
imp 2277 9585
imp 9584 9586
= 9466 8
+ 9466 1
= 9589 11
imp 2277 9590
imp 9588 9591
all 9592
= 9485 8
+ 9485 20
= 9595 11
imp 239 9596
imp 9594 9597
all 9598
all 9599
spec 246 9499 1177
spec 9600 1 9601
spec 9593 9026 9602
spec 9587 2146 9603
= 9449 0
+ 57 7791
+ 57 7745
= 9607 0
= 7791 7802
= 9607 1924
imp 7804 9610
imp 1922 9611
= 7759 0
+ 57 7759
= 9614 11
imp 9613 9615
imp 1928 9616
all 9617
spec 1940 7791 1941
spec 9618 1765 9619
spec 9612 7802 9620
mp 1920 9621 1977
mp 9609 9622 8024
subst 9608 9205 9026 9255 9623
spec 249 7791 1177
subst 9605 9606 9026 9624 9625
mp 9583 9604 9626
mp 2273 9627 2773
subst 9507 9099 9026 9176 9628
subst 9507 9026 9498 9582 9629
mp 9504 9505 9630
intro 9631
mp 9465 9502 9632
+ 8959 0
= 9634 7744
imp 9635 95
all 9636
imp 9637 95
+ 8980 0
= 9639 7758
imp 9640 95
all 9641
imp 9642 95
= 9473 8903
imp 9644 95
all 9645
imp 9646 95
imp 8532 9647
imp 9643 9648
+ 9000 0
= 9650 7927
imp 9651 95
all 9652
imp 9653 95
+ 9341 0
= 9655 8914
imp 9656 95
all 9657
imp 9658 95
imp 119 9659
imp 9654 9660
all 9661
+ 258 488
+ 9663 0
= 9664 123
imp 9665 95
all 9666
imp 9667 95
+ 9663 20
+ 9669 0
= 9670 146
imp 9671 95
all 9672
imp 9673 95
imp 119 9674
imp 9668 9675
all 9676
all 9677
spec 155 8967 1177
spec 9678 7790 9679
spec 9662 1076 9680
spec 9649 179 9681
= 9639 3288
imp 9683 95
all 9684
imp 9685 95
imp 197 9686
imp 3287 9687
spec 3308 204 3325
spec 9688 8 9689
mp 3283 9690 3340
= 204 8
imp 3575 197
spec 121 204 1177
spec 9693 8 9694
subst 568 8 204 1177 7682
mp 9692 9695 9696
mp 230 9691 9697
mp 9638 9682 9698
mp 9446 9699 1177
mp 9461 9633 9700
mp 9454 9455 9701
intro 9702
mp 9447 9448 9703
mp 7721 9442 9704
intro 9705
intro 9706
gen 9707
gen 9708
gen 9709
mp 1074 1177 9710
= 11 1115
imp 9712 95
all 9713
imp 9714 95
imp 9715 8664
imp 8532 9716
spec 225 1076 1177
spec 9717 20 9718
= 510 1088
imp 9720 95
all 9721
imp 9722 95
imp 9723 95
spec 7732 1076 7733
s 8546
+ 9726 0
= 9727 8546
imp 9728 95
all 9729
imp 9730 95
spec 192 8589 1177
+ 21 179
+ 9733 408
+ 9734 0
= 9735 8546
imp 9736 95
all 9737
imp 9738 95
= 9727 9734
imp 9740 95
all 9741
imp 9742 95
s 8559
+ 9744 0
+ 240 408
+ 9746 488
= 9745 9747
imp 9748 95
all 9749
imp 9750 95
+ 9747 0
= 9752 8
imp 9753 95
all 9754
imp 9755 95
= 9745 8
imp 9757 95
all 9758
imp 9759 95
imp 9756 9760
imp 9751 9761
s 7775
+ 4393 9763
s 9764
+ 9765 0
= 9766 20
imp 9767 95
all 9768
imp 9769 95
= 9766 8
imp 9771 95
all 9772
imp 9773 95
imp 119 9774
imp 9770 9775
all 9776
+ 11 9
+ 9778 179
s 8589
spec 136 9780 1177
spec 9777 9779 9781
spec 9762 8589 9782
+ 9780 1
= 9784 9779
spec 9741 1 1177
+ 9726 1
= 9787 0
= 0 9734
= 9734 0
+ 61 8601
+ 9791 1768
+ 8601 1767
= 9793 9025
+ 8606 1775
= 9795 9033
+ 61 8606
+ 9797 1779
= 9798 9036
imp 9796 9799
imp 1304 9800
+ 8614 1787
= 9802 8
+ 61 8614
+ 9804 1791
= 9805 1332
imp 9803 9806
imp 1304 9807
all 9808
+ 8623 1800
= 9810 8
+ 61 8623
+ 9812 1804
= 9813 269
imp 9811 9814
imp 1337 9815
all 9816
all 9817
+ 7839 1811
+ 9819 123
= 9820 8
+ 61 9819
+ 9822 1360
= 9823 269
imp 9821 9824
imp 1337 9825
all 9826
all 9827
all 9828
spec 1376 8601 1389
spec 9829 1767 9830
spec 9818 57 9831
spec 9809 9025 9832
spec 9801 0 9833
mp 1304 9834 1395
+ 8638 1834
= 9836 9061
imp 1832 9837
imp 2239 9838
+ 8643 1842
= 9840 301
imp 1840 9841
imp 2239 9842
all 9843
+ 8649 1851
= 9845 269
imp 1849 9846
imp 7869 9847
all 9848
all 9849
+ 300 1811
+ 9851 1360
= 9852 269
imp 1859 9853
imp 7869 9854
all 9855
all 9856
all 9857
spec 7893 1763 7906
spec 9858 1766 9859
spec 9850 288 9860
spec 9844 1290 9861
spec 9839 8 9862
mp 2239 9863 2269
mp 1830 9864 1916
mp 9794 9835 9865
= 9778 9791
+ 1288 8606
= 9733 9868
+ 9868 0
= 9734 9870
imp 1923 9871
imp 9869 9872
= 9746 8
= 9747 11
imp 1929 9875
imp 9874 9876
all 9877
+ 262 488
= 9879 8
+ 9879 20
= 9881 11
imp 239 9882
imp 9880 9883
all 9884
all 9885
spec 246 9778 1177
spec 9886 179 9887
spec 9878 9791 9888
spec 9873 1768 9889
= 9733 0
+ 1297 2541
+ 1296 2396
= 9893 8601
+ 1307 2401
= 9895 8606
+ 1314 2547
= 9897 9797
imp 9896 9898
imp 1304 9899
+ 1323 2409
= 9901 8
+ 1329 2554
= 9903 1332
imp 9902 9904
imp 1304 9905
all 9906
+ 1340 2418
= 9908 8
+ 1346 2562
= 9910 269
imp 9909 9911
imp 1337 9912
all 9913
all 9914
spec 1367 2396 1390
spec 9915 57 9916
spec 9907 8601 9917
spec 9900 0 9918
mp 1304 9919 1395
+ 1401 2450
= 9921 8638
imp 3528 9922
imp 1875 9923
+ 1410 2457
= 9925 301
imp 3534 9926
imp 1875 9927
all 9928
+ 1419 2465
= 9930 269
imp 3541 9931
imp 7978 9932
all 9933
all 9934
spec 7991 1763 8001
spec 9935 288 9936
spec 9929 1763 9937
spec 9924 8 9938
mp 1875 9939 1915
mp 3526 9940 3571
mp 9894 9920 9941
= 9733 1512
imp 2675 9943
imp 1510 9944
= 9746 11
imp 1923 9946
imp 1516 9947
all 9948
spec 1527 9 1528
spec 9949 1297 9950
spec 9945 2541 9951
mp 1508 9952 1758
mp 2652 9953 2743
subst 9891 9892 9791 9942 9954
mp 9867 9890 9955
mp 1919 9956 2136
subst 9790 9792 9026 9866 9957
refl 9779
law 9959
subst 9789 9779 9026 9958 9960
= 9780 9026
= 9726 9178
= 9787 9180
imp 2277 9964
imp 9963 9965
= 9744 8
+ 9744 1
= 9968 11
imp 2277 9969
imp 9967 9970
all 9971
= 9765 8
+ 9765 20
= 9974 11
imp 239 9975
imp 9973 9976
all 9977
all 9978
spec 246 9780 1177
spec 9979 1 9980
spec 9972 9026 9981
spec 9966 2146 9982
= 9726 0
+ 57 8589
+ 57 8546
= 9986 0
= 8589 7802
= 9986 1924
imp 8600 9989
imp 1922 9990
= 8559 0
+ 57 8559
= 9993 11
imp 9992 9994
imp 1928 9995
all 9996
spec 1940 8589 1941
spec 9997 1765 9998
spec 9991 7802 9999
mp 1920 10000 1977
mp 9988 10001 8748
subst 9987 9205 9026 9255 10002
spec 249 8589 1177
subst 9984 9985 9026 10003 10004
mp 9962 9983 10005
mp 2273 10006 2773
subst 9788 9099 9026 9176 10007
subst 9788 9026 9779 9961 10008
mp 9785 9786 10009
intro 10010
mp 9743 9783 10011
+ 9733 0
= 10013 146
imp 10014 95
all 10015
imp 10016 95
+ 9746 0
= 10018 144
imp 10019 95
all 10020
imp 10021 95
= 9752 7268
imp 10023 95
all 10024
imp 10025 95
imp 7726 10026
imp 10022 10027
+ 9879 0
= 10029 4393
imp 10030 95
all 10031
imp 10032 95
+ 9881 0
= 10034 6846
imp 10035 95
all 10036
imp 10037 95
imp 119 10038
imp 10033 10039
all 10040
+ 2810 490
+ 10042 0
= 10043 123
imp 10044 95
all 10045
imp 10046 95
+ 10042 20
+ 10048 0
= 10049 146
imp 10050 95
all 10051
imp 10052 95
imp 119 10053
imp 10047 10054
all 10055
all 10056
spec 155 9778 1177
spec 10057 28 10058
spec 10041 179 10059
spec 10028 1076 10060
= 510 8
imp 10062 95
all 10063
imp 10064 95
= 10018 2789
imp 10066 95
all 10067
imp 10068 95
imp 10065 10069
imp 2788 10070
spec 2809 9 2827
spec 10071 0 10072
mp 2783 10073 2837
imp 2675 10065
spec 121 9 1177
spec 10075 0 10076
subst 290 0 9 1177 4198
mp 3575 10077 10078
mp 197 10074 10079
mp 10017 10061 10080
mp 9723 10081 1177
mp 9739 10012 10082
mp 9731 9732 10083
intro 10084
mp 9724 9725 10085
mp 8526 9719 10086
s 1088
+ 10088 0
= 10089 123
imp 10090 95
all 10091
imp 10092 95
imp 10093 95
s 1115
+ 10095 0
= 10096 8
imp 10097 95
all 10098
imp 10099 95
imp 10100 95
imp 10101 9715
spec 236 1076 1177
spec 10102 20 10103
+ 9733 123
s 10105
+ 10106 0
= 10107 10105
imp 10108 95
all 10109
imp 10110 95
+ 9778 20
spec 192 10112 1177
+ 146 10088
+ 10114 0
= 10115 10105
imp 10116 95
all 10117
imp 10118 95
= 10107 10114
imp 10120 95
all 10121
imp 10122 95
+ 9746 138
s 10124
+ 10125 0
+ 144 10095
= 10126 10127
imp 10128 95
all 10129
imp 10130 95
+ 10127 0
= 10132 8
imp 10133 95
all 10134
imp 10135 95
= 10126 8
imp 10137 95
all 10138
imp 10139 95
imp 10136 10140
imp 10131 10141
+ 9879 259
s 10143
+ 10144 0
= 10145 20
imp 10146 95
all 10147
imp 10148 95
= 10145 8
imp 10150 95
all 10151
imp 10152 95
imp 119 10153
imp 10149 10154
all 10155
s 1076
+ 28 10157
s 10112
spec 136 10159 1177
spec 10156 10158 10160
spec 10142 10112 10161
+ 10159 1
= 10163 10158
spec 10121 1 1177
+ 10106 1
= 10166 0
= 0 10114
= 10114 0
+ 897 2927
+ 54 10170
+ 7081 10171
+ 1981 10170
= 10173 9025
+ 1087 2933
+ 1987 10175
= 10176 9033
+ 54 10175
+ 7085 10178
= 10179 9036
imp 10177 10180
imp 1304 10181
+ 1114 2942
+ 1996 10183
= 10184 8
+ 54 10183
+ 4709 10186
= 10187 1332
imp 10185 10188
imp 1304 10189
all 10190
+ 7775 2952
+ 2006 10192
= 10193 8
+ 54 10192
+ 4716 10195
= 10196 269
imp 10194 10197
imp 1337 10198
all 10199
all 10200
spec 7106 10170 7107
spec 10201 57 10202
spec 10191 9025 10203
spec 10182 0 10204
mp 1304 10205 1395
+ 300 2933
+ 2025 10207
= 10208 9061
imp 2971 10209
imp 1444 10210
+ 300 2942
+ 2032 10212
= 10213 301
imp 2978 10214
imp 1444 10215
all 10216
+ 300 2952
+ 2040 10218
= 10219 269
imp 2986 10220
imp 8182 10221
all 10222
all 10223
spec 8284 2927 8285
spec 10224 288 10225
spec 10217 1290 10226
spec 10211 8 10227
mp 1444 10228 1503
mp 2969 10229 3018
mp 10174 10206 10230
= 10157 10171
= 10088 0
= 10114 7143
imp 10233 10234
imp 7142 10235
= 10095 0
= 10127 11
imp 10237 10238
imp 7147 10239
all 10240
spec 7157 10157 7158
spec 10241 7081 10242
spec 10236 10171 10243
mp 7141 10244 7217
+ 57 1076
+ 57 1088
= 10247 0
+ 1765 8602
+ 1764 8601
= 10250 10170
+ 1773 8606
= 10252 10175
+ 1778 8609
= 10254 10178
imp 10253 10255
imp 1615 10256
+ 1785 8614
= 10258 8
+ 1790 8617
= 10260 1621
imp 10259 10261
imp 1615 10262
all 10263
+ 1798 8623
= 10265 8
+ 1803 8626
= 10267 269
imp 10266 10268
imp 1626 10269
all 10270
all 10271
spec 1822 8601 1823
spec 10272 1 10273
spec 10264 10170 10274
spec 10257 0 10275
mp 1615 10276 1653
+ 1833 8638
= 10278 10207
imp 3070 10279
imp 1444 10280
+ 1841 8643
= 10282 301
imp 3076 10283
imp 1444 10284
all 10285
+ 1850 8649
= 10287 269
imp 3083 10288
imp 8182 10289
all 10290
all 10291
spec 8197 1763 8207
spec 10292 288 10293
spec 10286 2927 10294
spec 10281 8 10295
mp 1444 10296 1503
mp 3068 10297 3113
mp 10251 10277 10298
= 10247 1924
imp 8664 10300
imp 1922 10301
+ 57 1115
= 10303 11
imp 8668 10304
imp 1928 10305
all 10306
spec 1940 1076 1941
spec 10307 1765 10308
spec 10302 8602 10309
mp 1920 10310 1977
mp 8663 10311 8746
subst 10248 10249 10171 10299 10312
spec 249 1076 1177
subst 10233 10246 10171 10313 10314
mp 10232 10245 10315
subst 10169 10172 9026 10231 10316
refl 10158
law 10318
subst 10168 10158 9026 10317 10319
= 10159 9026
= 10106 9178
= 10166 9180
imp 2277 10323
imp 10322 10324
= 10125 8
+ 10125 1
= 10327 11
imp 2277 10328
imp 10326 10329
all 10330
= 10144 8
+ 10144 20
= 10333 11
imp 239 10334
imp 10332 10335
all 10336
all 10337
spec 246 10159 1177
spec 10338 1 10339
spec 10331 9026 10340
spec 10325 2146 10341
= 10106 0
+ 57 10112
+ 57 10105
= 10345 0
= 10112 7802
= 10105 0
= 10345 1924
imp 10348 10349
imp 1922 10350
= 10124 0
+ 57 10124
= 10353 11
imp 10352 10354
imp 1928 10355
all 10356
spec 1940 10112 1941
spec 10357 1765 10358
spec 10351 7802 10359
mp 1920 10360 1977
+ 9791 1982
+ 8601 1981
= 10363 7801
+ 8606 1987
= 10365 7812
+ 9797 1990
= 10367 7816
imp 10366 10368
imp 1304 10369
+ 8614 1996
= 10371 8
+ 9804 1999
= 10373 1332
imp 10372 10374
imp 1304 10375
all 10376
+ 8623 2006
= 10378 8
+ 9812 2009
= 10380 269
imp 10379 10381
imp 1337 10382
all 10383
all 10384
spec 9829 1981 9830
spec 10385 57 10386
spec 10377 7801 10387
spec 10370 0 10388
mp 1304 10389 1395
+ 8638 2025
= 10391 7859
imp 2024 10392
imp 2239 10393
+ 8643 2032
= 10395 301
imp 2031 10396
imp 2239 10397
all 10398
+ 8649 2040
= 10400 269
imp 2039 10401
imp 7869 10402
all 10403
all 10404
spec 9858 1980 9859
spec 10405 288 10406
spec 10399 1766 10407
spec 10394 8 10408
mp 2239 10409 2269
mp 2022 10410 2072
mp 10364 10390 10411
= 10105 9870
imp 2076 10413
imp 9869 10414
= 10124 11
imp 2080 10416
imp 9874 10417
all 10418
spec 9886 20 9887
spec 10419 9791 10420
spec 10415 1982 10421
mp 9867 10422 9955
mp 2075 10423 2132
subst 10348 10362 7802 10412 10424
mp 10347 10361 10425
subst 10346 9205 9026 9255 10426
spec 249 10112 1177
subst 10343 10344 9026 10427 10428
mp 10321 10342 10429
mp 2273 10430 2773
subst 10167 9099 9026 9176 10431
subst 10167 9026 10158 10320 10432
mp 10164 10165 10433
intro 10434
mp 10123 10162 10435
= 170 9733
imp 10437 95
all 10438
imp 10439 95
= 145 9746
imp 10441 95
all 10442
imp 10443 95
+ 9746 8
= 10132 10445
imp 10446 95
all 10447
imp 10448 95
imp 10100 10449
imp 10444 10450
= 6268 9879
imp 10452 95
all 10453
imp 10454 95
+ 9879 8
= 7650 10456
imp 10457 95
all 10458
imp 10459 95
imp 119 10460
imp 10455 10461
all 10462
spec 7669 9778 7670
spec 10463 10157 10464
spec 10451 20 10465
spec 8930 9 8931
mp 3283 10467 3340
spec 120 9 8934
mp 1075 10469 1177
mp 1086 10468 10470
mp 10440 10466 10471
mp 10093 10472 1177
mp 10119 10436 10473
mp 10111 10113 10474
intro 10475
mp 10094 10104 10476
mp 1092 10087 10477
intro 10478
intro 10479
gen 10480
gen 10481
gen 10482
mp 1082 1177 10483
mp 1086 10468 1177
mp 10440 10466 10485
mp 10093 10486 1177
mp 10119 10436 10487
mp 10111 10113 10488
intro 10489
mp 10094 10104 10490
intro 10491
intro 10492
gen 10493
gen 10494
gen 10495
mp 1097 1177 10496
mp 1101 9432 1177
mp 9404 9430 10498
mp 8956 10499 1177
mp 8975 9400 10500
mp 8966 8969 10501
intro 10502
mp 8957 8958 10503
intro 10504
intro 10505
gen 10506
gen 10507
gen 10508
mp 1111 1177 10509
= 510 20
imp 10511 95
all 10512
imp 10513 95
imp 10514 95
spec 7732 8 7733
+ 138 1115
* 20 288
+ 10517 10518
s 10519
+ 10520 0
= 10521 10519
imp 10522 95
all 10523
imp 10524 95
+ 123 1088
* 8 288
+ 10526 10527
spec 192 10528 1177
+ 1087 8
+ 10530 138
* 408 288
+ 10531 10532
+ 10533 0
= 10534 10519
imp 10535 95
all 10536
imp 10537 95
= 10521 10533
imp 10539 95
all 10540
imp 10541 95
+ 259 9763
* 123 288
+ 10543 10544
s 10545
+ 10546 0
+ 1114 20
+ 10548 259
* 488 288
+ 10549 10550
= 10547 10551
imp 10552 95
all 10553
imp 10554 95
+ 10551 0
= 10556 8
imp 10557 95
all 10558
imp 10559 95
= 10547 8
imp 10561 95
all 10562
imp 10563 95
imp 10560 10564
imp 10555 10565
s 7839
+ 258 10567
* 138 288
+ 10568 10569
s 10570
+ 10571 0
= 10572 20
imp 10573 95
all 10574
imp 10575 95
= 10572 8
imp 10577 95
all 10578
imp 10579 95
imp 119 10580
imp 10576 10581
all 10582
+ 1112 123
* 179 288
+ 10584 10585
s 10528
spec 136 10587 1177
spec 10583 10586 10588
spec 10566 10528 10589
+ 10587 0
= 10591 10586
spec 10540 0 1177
+ 10520 8
= 10594 0
+ 897 9033
+ 61 10596
= 0 10533
= 10533 0
+ 897 1987
+ 61 10600
+ 726 10175
+ 54 10602
+ 10601 10603
+ 10600 10602
= 10605 10596
+ 1087 1996
+ 251 10183
+ 10607 10608
+ 1087 9108
= 10609 10610
+ 61 10607
+ 54 10608
+ 10612 10613
+ 61 10610
= 10614 10615
imp 10611 10616
imp 1304 10617
+ 1114 2006
+ 1305 10192
+ 10619 10620
= 10621 8
+ 61 10619
+ 54 10620
+ 10623 10624
= 10625 1332
imp 10622 10626
imp 1304 10627
all 10628
+ 7775 2429
+ 1354 288
+ 7839 10631
+ 1321 10632
+ 10630 10633
= 10634 8
+ 61 10630
+ 54 10633
+ 10636 10637
= 10638 269
imp 10635 10639
imp 1337 10640
all 10641
all 10642
+ 7839 4687
+ 10644 123
= 10645 8
+ 61 10644
+ 10647 1360
= 10648 269
imp 10646 10649
imp 1337 10650
all 10651
all 10652
all 10653
spec 1376 10600 1389
spec 10654 10602 10655
spec 10643 57 10656
spec 10629 10596 10657
spec 10618 0 10658
mp 1304 10659 1395
= 10184 9108
+ 300 1996
+ 10662 10186
+ 300 9108
= 10663 10664
imp 10661 10665
imp 2239 10666
+ 300 2006
+ 10668 10195
= 10669 301
imp 10194 10670
imp 2239 10671
all 10672
+ 2429 10632
= 10674 8
+ 300 2429
+ 54 10632
+ 10676 10677
= 10678 269
imp 10675 10679
imp 7869 10680
all 10681
all 10682
+ 300 4687
+ 10684 1360
= 10685 269
imp 4732 10686
imp 7869 10687
all 10688
all 10689
all 10690
spec 7893 1987 7906
spec 10691 10175 10692
spec 10683 288 10693
spec 10673 9033 10694
spec 10667 8 10695
mp 2239 10696 2269
= 2977 1325
= 10213 9148
imp 10698 10699
imp 1444 10700
= 10219 301
imp 2986 10702
imp 1444 10703
all 10704
+ 2428 10631
= 10706 8
+ 300 10631
+ 2474 10708
= 10709 269
imp 10707 10710
imp 8182 10711
all 10712
all 10713
+ 4767 8190
= 10715 269
imp 4766 10716
imp 8182 10717
all 10718
all 10719
all 10720
spec 8205 1986 8206
spec 10721 2933 10722
spec 10714 288 10723
spec 10705 1309 10724
spec 10701 20 10725
mp 1444 10726 1503
spec 3003 123 3015
mp 1304 10728 1395
mp 1444 10729 1503
mp 2971 10727 10730
mp 10177 10697 10731
mp 10606 10660 10732
= 10585 10603
= 10584 10601
+ 1288 10607
= 10531 10736
= 10532 0
+ 10736 0
= 10533 10739
imp 10738 10740
imp 10737 10741
= 10549 8
= 10550 0
= 10551 11
imp 10744 10745
imp 10743 10746
all 10747
+ 7775 123
+ 10749 258
= 10750 8
+ 10750 20
= 10752 11
imp 239 10753
imp 10751 10754
all 10755
all 10756
spec 246 10584 1177
spec 10757 10585 10758
spec 10748 10601 10759
spec 10742 10603 10760
= 10531 0
+ 897 1539
+ 61 10763
+ 10764 4812
+ 10763 2090
= 10766 10600
+ 1087 1548
+ 10768 4817
= 10769 10607
+ 61 10768
+ 10771 4821
= 10772 10612
imp 10770 10773
imp 1304 10774
+ 1114 1558
+ 10776 4827
= 10777 8
+ 61 10776
+ 10779 4831
= 10780 1332
imp 10778 10781
imp 1304 10782
all 10783
+ 7775 4839
+ 10785 4838
= 10786 8
+ 61 10785
+ 10788 4843
= 10789 269
imp 10787 10790
imp 1337 10791
all 10792
all 10793
+ 7839 5969
+ 10795 123
= 10796 8
+ 61 10795
+ 10798 1360
= 10799 269
imp 10797 10800
imp 1337 10801
all 10802
all 10803
all 10804
spec 1376 10763 1389
spec 10805 2090 10806
spec 10794 57 10807
spec 10784 10600 10808
spec 10775 0 10809
mp 1304 10810 1395
+ 1539 1987
= 10812 1987
+ 1548 1996
= 10814 1996
+ 300 1548
+ 10816 1999
= 10817 10662
imp 10815 10818
imp 2239 10819
+ 1558 2006
= 10821 8
+ 300 1558
+ 10823 2009
= 10824 301
imp 10822 10825
imp 2239 10826
all 10827
+ 4839 2429
= 10829 8
+ 300 4839
+ 10831 2432
= 10832 269
imp 10830 10833
imp 7869 10834
all 10835
all 10836
+ 300 5969
+ 10838 1360
= 10839 269
imp 6011 10840
imp 7869 10841
all 10842
all 10843
all 10844
spec 7893 1539 7906
spec 10845 1987 10846
spec 10837 288 10847
spec 10828 1987 10848
spec 10820 8 10849
mp 2239 10850 2269
= 8830 1995
+ 1594 2032
= 10853 2032
imp 10852 10854
imp 1615 10855
+ 1602 2040
= 10857 1621
imp 8838 10858
imp 1615 10859
all 10860
+ 1355 2428
= 10862 8
+ 4923 2474
= 10864 269
imp 10863 10865
imp 1626 10866
all 10867
all 10868
spec 6048 1986 6049
spec 10869 1 10870
spec 10861 1986 10871
spec 10856 20 10872
mp 1615 10873 1653
spec 8853 123 8865
mp 1446 10875 1501
mp 1615 10876 1653
mp 8825 10874 10877
mp 10813 10851 10878
mp 10767 10811 10879
= 1112 10764
+ 1288 10768
= 10530 10882
+ 10882 0
= 10531 10884
imp 2080 10885
imp 10883 10886
= 10548 8
= 10549 11
imp 6168 10889
imp 10888 10890
all 10891
= 10749 8
+ 10749 20
= 10894 11
imp 239 10895
imp 10893 10896
all 10897
all 10898
spec 246 1112 1177
spec 10899 123 10900
spec 10892 10764 10901
spec 10887 4812 10902
= 10530 0
+ 54 10763
+ 10905 5250
+ 10763 5249
= 10907 10763
+ 10768 5254
= 10909 10768
+ 54 10768
+ 10911 5258
= 10912 10771
imp 10910 10913
imp 1446 10914
+ 10776 5263
= 10916 8
+ 54 10776
+ 10918 5267
= 10919 1332
imp 10917 10920
imp 1446 10921
all 10922
+ 10785 5273
= 10924 8
+ 54 10785
+ 10926 5277
= 10927 269
imp 10925 10928
imp 1458 10929
all 10930
all 10931
+ 54 10795
+ 10933 1466
= 10934 269
imp 10797 10935
imp 1458 10936
all 10937
all 10938
all 10939
spec 1482 10763 1495
spec 10940 5249 10941
spec 10932 57 10942
spec 10923 10763 10943
spec 10915 0 10944
mp 1446 10945 1501
+ 10816 2161
= 10947 10816
imp 5990 10948
imp 2239 10949
+ 10823 2171
= 10951 301
imp 5996 10952
imp 2239 10953
all 10954
+ 10831 5315
= 10956 269
imp 6003 10957
imp 7869 10958
all 10959
all 10960
spec 10845 1539 10846
spec 10961 288 10962
spec 10955 1539 10963
spec 10950 8 10964
mp 2239 10965 2269
mp 5988 10966 6055
mp 10908 10946 10967
= 897 10905
+ 726 10768
= 1087 10970
+ 10970 0
= 10530 10972
imp 115 10973
imp 10971 10974
= 10548 11
imp 239 10976
imp 8333 10977
all 10978
= 7775 8
+ 7775 20
= 10981 11
imp 239 10982
imp 10980 10983
all 10984
all 10985
spec 246 897 1177
spec 10986 0 10987
spec 10979 10905 10988
spec 10975 5250 10989
* 288 4813
* 288 1723
= 10992 10763
* 288 4818
= 10994 10768
* 288 4822
= 10996 10911
imp 10995 10997
imp 8310 10998
* 288 4828
= 11000 8
* 288 4832
= 11002 1621
imp 11001 11003
imp 8310 11004
all 11005
* 288 4840
= 11007 8
* 288 4844
= 11009 269
imp 11008 11010
imp 8324 11011
all 11012
all 11013
spec 8340 1723 8351
spec 11014 1 11015
spec 11006 10763 11016
spec 10999 0 11017
mp 8310 11018 8356
* 288 1539
= 11020 1539
* 288 1548
= 11022 1548
* 288 1552
= 11024 10816
imp 11023 11025
imp 8361 11026
* 288 1558
= 11028 8
* 288 1562
= 11030 301
imp 11029 11031
imp 8361 11032
all 11033
* 288 4839
= 11035 8
* 288 4885
= 11037 269
imp 11036 11038
imp 8375 11039
all 11040
all 11041
spec 8390 1539 8391
spec 11042 288 11043
spec 11034 1539 11044
spec 11027 8 11045
mp 8361 11046 8396
= 8368 1322
* 288 1594
= 11049 1594
imp 11048 11050
imp 8310 11051
* 288 1602
= 11053 1621
imp 8377 11054
imp 8310 11055
all 11056
* 288 1355
= 11058 8
* 288 4923
= 11060 269
imp 11059 11061
imp 8324 11062
all 11063
all 11064
spec 8340 1306 8351
spec 11065 1 11066
spec 11057 1306 11067
spec 11052 20 11068
mp 8310 11069 8356
spec 8401 123 8414
mp 8310 11071 8356
mp 8310 11072 8356
mp 8363 11070 11073
mp 11021 11047 11074
mp 10993 11019 11075
spec 8423 4813 8436
mp 8420 11077 4004
mp 4957 11078 5082
subst 7713 10991 10905 11076 11079
mp 10969 10990 11080
mp 5376 11081 5458
subst 10904 10906 10764 10968 11082
mp 10881 10903 11083
mp 4958 11084 5031
subst 10762 10765 10601 10880 11085
mp 10735 10761 11086
* 288 179
* 288 408
= 11089 0
+ 54 2653
* 288 11091
* 288 2653
= 11093 10602
* 288 4449
= 11095 10608
+ 54 4449
* 288 11097
= 11098 10613
imp 11096 11099
imp 8310 11100
* 288 4461
= 11102 8
+ 54 4461
* 288 11104
= 11105 1621
imp 11103 11106
imp 8310 11107
all 11108
* 288 4474
= 11110 8
+ 54 4474
* 288 11112
= 11113 269
imp 11111 11114
imp 8324 11115
all 11116
all 11117
spec 8340 2653 8351
spec 11118 1 11119
spec 11109 10602 11120
spec 11101 0 11121
mp 8310 11122 8356
* 288 2401
= 11124 10175
* 288 2409
= 11126 10183
* 288 2554
= 11128 10186
imp 11127 11129
imp 8310 11130
* 288 2418
= 11132 8
* 288 2562
= 11134 1621
imp 11133 11135
imp 8310 11136
all 11137
* 288 2569
= 11139 8
* 288 2572
= 11141 269
imp 11140 11142
imp 8324 11143
all 11144
all 11145
spec 8340 2401 8351
spec 11146 1 11147
spec 11138 10175 11148
spec 11131 8 11149
mp 8310 11150 8356
* 288 1772
= 11152 2933
* 288 1784
= 11154 2942
* 288 2457
= 11156 10212
imp 11155 11157
imp 8361 11158
* 288 1797
= 11160 8
* 288 2465
= 11162 301
imp 11161 11163
imp 8361 11164
all 11165
* 288 1811
= 11167 8
* 288 2609
= 11169 269
imp 11168 11170
imp 8375 11171
all 11172
all 11173
spec 8390 1772 8391
spec 11174 288 11175
spec 11166 2933 11176
spec 11159 20 11177
mp 8361 11178 8396
* 288 1876
= 11180 2999
imp 8361 11181
imp 8310 11182
= 8360 8
= 11180 1621
imp 11184 11185
imp 8310 11186
all 11187
= 11180 269
imp 11184 11189
imp 8324 11190
all 11191
all 11192
spec 8340 57 8351
spec 11193 1 11194
spec 11188 288 11195
spec 11183 123 11196
mp 8310 11197 8356
mp 8361 11198 8396
mp 11153 11179 11199
mp 11125 11151 11200
mp 11094 11123 11201
= 179 11091
= 11089 300
imp 1923 11204
imp 8420 11205
* 288 488
= 11207 65
imp 1929 11208
imp 8424 11209
all 11210
spec 8433 179 8434
spec 11211 288 11212
spec 11206 11091 11213
mp 8420 11214 4004
+ 4649 5248
+ 4658 5257
= 11217 11097
imp 5116 11218
imp 1615 11219
+ 4668 5266
= 11221 1621
imp 5124 11222
imp 1615 11223
all 11224
+ 4679 5276
= 11226 269
imp 5133 11227
imp 1626 11228
all 11229
all 11230
spec 6102 1660 6103
spec 11231 1 11232
spec 11225 2653 11233
spec 11220 0 11234
mp 1615 11235 1653
mp 5113 11236 5229
= 1892 5235
imp 2076 11238
imp 5233 11239
spec 2085 4649 2086
spec 11240 5248 11241
mp 4787 11242 5103
mp 5377 11243 5427
subst 1979 11216 11091 11237 11244
subst 1923 1935 11091 11245 2135
mp 11203 11215 11246
subst 11090 11092 10603 11202 11247
* 0 408
= 413 11249
spec 72 179 1177
spec 11250 288 11251
subst 10738 11088 10603 11248 11252
mp 10734 11087 11253
subst 10599 10604 10597 10733 11254
refl 10586
law 11256
subst 10598 10586 10597 11255 11257
+ 54 10596
+ 11259 5250
+ 10596 5249
= 11261 10596
+ 10610 5254
= 11263 10610
+ 54 10610
+ 11265 5258
= 11266 10615
imp 11264 11267
imp 1446 11268
+ 1114 9117
+ 11270 5263
= 11271 8
+ 54 11270
+ 11273 5267
= 11274 1332
imp 11272 11275
imp 1446 11276
all 11277
+ 7775 9127
+ 11279 5273
= 11280 8
+ 54 11279
+ 11282 5277
= 11283 269
imp 11281 11284
imp 1458 11285
all 11286
all 11287
* 288 258
+ 11289 5502
+ 7839 11290
+ 11291 123
= 11292 8
+ 54 11291
+ 11294 1466
= 11295 269
imp 11293 11296
imp 1458 11297
all 11298
all 11299
all 11300
spec 1482 10596 1495
spec 11301 5249 11302
spec 11288 57 11303
spec 11278 10596 11304
spec 11269 0 11305
mp 1446 11306 1501
= 9109 9108
+ 10664 2161
= 11309 10664
imp 11308 11310
imp 2239 11311
+ 300 9117
+ 11313 2171
= 11314 301
imp 9119 11315
imp 2239 11316
all 11317
+ 9127 4839
= 11319 8
+ 300 9127
+ 11321 5315
= 11322 269
imp 11320 11323
imp 7869 11324
all 11325
all 11326
+ 11290 123
= 11328 8
+ 300 11290
+ 11330 1360
= 11331 269
imp 11329 11332
imp 7869 11333
all 11334
all 11335
all 11336
spec 7893 9033 7906
spec 11337 1539 11338
spec 11327 288 11339
spec 11318 9033 11340
spec 11312 8 11341
mp 2239 11342 2269
= 9149 9148
imp 5553 11344
imp 2239 11345
= 9155 301
imp 2214 11347
imp 2239 11348
all 11349
+ 9161 4923
= 11351 269
imp 5562 11352
imp 7869 11353
all 11354
all 11355
+ 300 5502
+ 11357 1360
= 11358 269
imp 5570 11359
imp 7869 11360
all 11361
all 11362
all 11363
spec 7893 1309 7906
spec 11364 1306 11365
spec 11356 288 11366
spec 11350 1309 11367
spec 11346 20 11368
mp 2239 11369 2269
mp 2200 11370 5587
mp 9103 11343 11371
mp 11262 11307 11372
= 10587 11259
+ 726 10610
= 10520 11375
+ 11375 0
= 10594 11377
imp 115 11378
imp 11376 11379
= 10546 8
+ 10546 20
= 11382 11
imp 239 11383
imp 11381 11384
all 11385
= 10571 8
+ 10571 20
= 11388 11
imp 239 11389
imp 11387 11390
all 11391
all 11392
spec 246 10587 1177
spec 11393 0 11394
spec 11386 11259 11395
spec 11380 5250 11396
= 10520 0
+ 57 10528
+ 57 10519
= 11400 0
+ 897 7812
+ 54 11402
+ 4649 11403
+ 1921 11402
= 11405 10596
+ 1087 8037
+ 4654 11407
= 11408 10610
+ 54 11407
+ 4658 11410
= 11411 11265
imp 11409 11412
imp 1615 11413
+ 1114 8046
+ 4664 11415
= 11416 8
+ 54 11415
+ 4668 11418
= 11419 1621
imp 11417 11420
imp 1615 11421
all 11422
+ 7775 8056
+ 4675 11424
= 11425 8
+ 54 11424
+ 4679 11427
= 11428 269
imp 11426 11429
imp 1626 11430
all 11431
all 11432
spec 6102 11402 6103
spec 11433 1 11434
spec 11423 10596 11435
spec 11414 0 11436
mp 1615 11437 1653
= 9214 9108
+ 300 8037
+ 1790 11440
= 11441 10664
imp 11439 11442
imp 1444 11443
+ 300 8046
+ 1803 11445
= 11446 301
imp 9222 11447
imp 1444 11448
all 11449
+ 1812 8056
= 11451 8
+ 300 8056
+ 1815 11453
= 11454 269
imp 11452 11455
imp 8182 11456
all 11457
all 11458
+ 5179 8190
= 11460 269
imp 5178 11461
imp 8182 11462
all 11463
all 11464
all 11465
spec 8205 1773 8206
spec 11466 7812 11467
spec 11459 288 11468
spec 11450 9033 11469
spec 11444 8 11470
mp 1444 11471 1503
= 9238 9148
imp 5688 11473
imp 1444 11474
= 9243 301
imp 1849 11476
imp 1444 11477
all 11478
+ 1860 8090
= 11480 269
imp 5697 11481
imp 8182 11482
all 11483
all 11484
+ 5211 8190
= 11486 269
imp 5210 11487
imp 8182 11488
all 11489
all 11490
all 11491
spec 8205 1772 8206
spec 11492 1774 11493
spec 11485 288 11494
spec 11479 1309 11495
spec 11475 20 11496
mp 1444 11497 1503
mp 1832 11498 5712
mp 9209 11472 11499
mp 11406 11438 11500
= 10528 11403
= 10519 0
= 11400 5235
imp 11503 11504
imp 5233 11505
= 10545 0
+ 57 10545
= 11508 11
imp 11507 11509
imp 1928 11510
all 11511
spec 1940 10528 1941
spec 11512 4649 11513
spec 11506 11403 11514
mp 4787 11515 5103
+ 726 7812
+ 54 11517
+ 11518 10905
+ 11517 10763
= 11520 11402
+ 251 8037
+ 11522 10768
= 11523 11407
+ 54 11522
+ 11525 10911
= 11526 11410
imp 11524 11527
imp 1615 11528
+ 1305 8046
+ 11530 10776
= 11531 8
+ 54 11530
+ 11533 10918
= 11534 1621
imp 11532 11535
imp 1615 11536
all 11537
+ 1321 8056
+ 11539 10785
= 11540 8
+ 54 11539
+ 11542 10926
= 11543 269
imp 11541 11544
imp 1626 11545
all 11546
all 11547
+ 11289 4487
+ 1338 11549
+ 11550 123
= 11551 8
+ 54 11550
+ 11553 1360
= 11554 269
imp 11552 11555
imp 1626 11556
all 11557
all 11558
all 11559
spec 1646 11517 1647
spec 11560 10763 11561
spec 11548 1 11562
spec 11538 11402 11563
spec 11529 0 11564
mp 1615 11565 1653
= 8038 8037
+ 54 8037
+ 11568 10816
= 11569 11440
imp 11567 11570
imp 1444 11571
+ 54 8046
+ 11573 10823
= 11574 301
imp 8048 11575
imp 1444 11576
all 11577
+ 8056 4839
= 11579 8
+ 54 8056
+ 11581 10831
= 11582 269
imp 11580 11583
imp 8182 11584
all 11585
all 11586
+ 11549 123
= 11588 8
+ 54 11549
+ 11590 8190
= 11591 269
imp 11589 11592
imp 8182 11593
all 11594
all 11595
all 11596
spec 8205 7812 8206
spec 11597 1539 11598
spec 11587 288 11599
spec 11578 7812 11600
spec 11572 8 11601
mp 1444 11602 1503
= 8078 8077
imp 6712 11604
imp 2239 11605
= 8084 301
imp 6718 11607
imp 2239 11608
all 11609
+ 8090 4923
= 11611 269
imp 6725 11612
imp 7869 11613
all 11614
all 11615
+ 300 4487
+ 11617 1360
= 11618 269
imp 4573 11619
imp 7869 11620
all 11621
all 11622
all 11623
spec 7893 1774 7906
spec 11624 1306 11625
spec 11616 288 11626
spec 11610 1774 11627
spec 11606 20 11628
mp 2239 11629 2269
mp 6710 11630 6755
mp 8032 11603 11631
mp 11521 11566 11632
= 10527 10905
= 10526 11518
+ 726 11522
= 10517 11636
= 10518 0
+ 11636 0
= 10519 11639
imp 11638 11640
imp 11637 11641
= 10543 8
= 10544 0
= 10545 11
imp 11644 11645
imp 11643 11646
all 11647
= 10568 8
+ 10568 20
= 11650 11
imp 239 11651
imp 11649 11652
all 11653
all 11654
spec 246 10526 1177
spec 11655 10527 11656
spec 11648 11518 11657
spec 11642 10905 11658
= 10517 0
+ 726 8606
+ 54 11661
+ 4812 11662
+ 2090 11661
= 11664 11517
+ 251 8614
+ 4817 11666
= 11667 11522
+ 54 11666
+ 4821 11669
= 11670 11525
imp 11668 11671
imp 1615 11672
+ 1305 8623
+ 4827 11674
= 11675 8
+ 54 11674
+ 4831 11677
= 11678 1621
imp 11676 11679
imp 1615 11680
all 11681
+ 1321 9819
+ 4838 11683
= 11684 8
+ 54 11683
+ 4843 11686
= 11687 269
imp 11685 11688
imp 1626 11689
all 11690
all 11691
spec 4861 11661 4862
spec 11692 1 11693
spec 11682 11517 11694
spec 11673 0 11695
mp 1615 11696 1653
= 8615 8037
+ 1999 8617
= 11699 11568
imp 11698 11700
imp 1615 11701
+ 2009 8626
= 11703 1621
imp 8625 11704
imp 1615 11705
all 11706
+ 2429 9819
= 11708 8
+ 54 9819
+ 2432 11710
= 11711 269
imp 11709 11712
imp 1626 11713
all 11714
all 11715
+ 4892 1360
= 11717 269
imp 4732 11718
imp 1626 11719
all 11720
all 11721
all 11722
spec 1646 1987 1647
spec 11723 8606 11724
spec 11716 1 11725
spec 11707 7812 11726
spec 11702 8 11727
mp 1615 11728 1653
= 8644 8077
imp 4747 11730
imp 1444 11731
= 8650 301
imp 2464 11733
imp 1444 11734
all 11735
+ 2474 9851
= 11737 269
imp 4758 11738
imp 8182 11739
all 11740
all 11741
spec 10721 1772 10722
spec 11742 288 11743
spec 11736 1774 11744
spec 11732 20 11745
mp 1444 11746 1503
mp 2449 11747 4783
mp 8608 11729 11748
mp 11665 11697 11749
= 1088 11662
= 10517 4961
imp 8668 11752
imp 4960 11753
= 9763 0
= 10543 11
imp 11755 11756
imp 2529 11757
all 11758
spec 4974 1088 4975
spec 11759 4812 11760
spec 11754 11662 11761
mp 4958 11762 5031
= 8734 0
+ 726 7810
+ 54 11765
+ 4649 11766
+ 1921 11765
= 11768 11661
+ 251 7820
+ 4654 11770
= 11771 11666
+ 54 11770
+ 4658 11773
= 11774 11669
imp 11772 11775
imp 1615 11776
+ 1305 7829
+ 4664 11778
= 11779 8
+ 54 11778
+ 4668 11781
= 11782 1621
imp 11780 11783
imp 1615 11784
all 11785
+ 1321 7840
+ 4675 11787
= 11788 8
+ 54 11787
+ 4679 11790
= 11791 269
imp 11789 11792
imp 1626 11793
all 11794
all 11795
spec 6102 11765 6103
spec 11796 1 11797
spec 11786 11661 11798
spec 11777 0 11799
mp 1615 11800 1653
= 8689 8614
= 8691 8617
imp 11802 11803
imp 1615 11804
= 8698 1621
imp 8697 11806
imp 1615 11807
all 11808
+ 1812 7840
= 11810 8
+ 54 7840
+ 1815 11812
= 11813 269
imp 11811 11814
imp 1626 11815
all 11816
all 11817
spec 5186 7810 5187
spec 11818 1 11819
spec 11809 8606 11820
spec 11805 8 11821
mp 1615 11822 1653
= 8713 8643
imp 5193 11824
imp 1444 11825
= 8718 301
imp 2602 11827
imp 1444 11828
all 11829
+ 1860 7877
= 11831 269
imp 5202 11832
imp 8182 11833
all 11834
all 11835
spec 11492 1306 11493
spec 11836 288 11837
spec 11830 1772 11838
spec 11826 20 11839
mp 1444 11840 1503
mp 2589 11841 5227
mp 8684 11823 11842
mp 11769 11801 11843
= 1087 11766
= 8734 5235
imp 8297 11846
imp 5233 11847
= 7775 0
+ 57 7775
= 11850 11
imp 11849 11851
imp 1928 11852
all 11853
spec 1940 1087 1941
spec 11854 4649 11855
spec 11848 11766 11856
mp 4787 11857 5103
* 288 5248
* 288 1660
= 11860 11765
* 288 5114
= 11862 11770
* 288 5257
= 11864 11773
imp 11863 11865
imp 8310 11866
* 288 5122
= 11868 8
* 288 5266
= 11870 1621
imp 11869 11871
imp 8310 11872
all 11873
* 288 5131
= 11875 8
* 288 5276
= 11877 269
imp 11876 11878
imp 8324 11879
all 11880
all 11881
spec 8340 1660 8351
spec 11882 1 11883
spec 11874 11765 11884
spec 11867 0 11885
mp 8310 11886 8356
= 8317 7820
= 8319 8243
imp 11888 11889
imp 8310 11890
= 8327 1621
imp 8326 11892
imp 8310 11893
all 11894
* 288 1356
= 11896 8
* 288 1569
= 11898 269
imp 11897 11899
imp 8324 11900
all 11901
all 11902
spec 8340 1307 8351
spec 11903 1 11904
spec 11895 7810 11905
spec 11891 8 11906
mp 8310 11907 8356
= 8370 7863
imp 11048 11909
imp 8361 11910
= 8378 301
imp 8377 11912
imp 8361 11913
all 11914
* 288 1429
= 11916 269
imp 11059 11917
imp 8375 11918
all 11919
all 11920
spec 8390 1306 8391
spec 11921 288 11922
spec 11915 1306 11923
spec 11911 20 11924
mp 8361 11925 8396
mp 8363 11926 11073
mp 8312 11908 11927
mp 11861 11887 11928
= 1114 300
imp 2076 11930
imp 8420 11931
= 7775 65
imp 2080 11933
imp 8424 11934
all 11935
spec 8433 20 8434
spec 11936 288 11937
spec 11932 5248 11938
mp 8420 11939 4004
mp 5377 11940 5427
subst 8297 11859 11766 11929 11941
mp 11845 11858 11942
subst 11764 11767 11662 11844 11943
spec 249 1087 1177
subst 8668 8678 11662 11944 11945
mp 11751 11763 11946
subst 11660 11663 11518 11750 11947
mp 11635 11659 11948
* 0 20
= 76 11950
spec 72 8 1177
spec 11951 288 11952
subst 11638 897 10905 11080 11953
mp 11634 11949 11954
subst 11503 11519 11403 11633 11955
mp 11502 11516 11956
subst 11401 11404 11259 11501 11957
spec 249 10528 1177
subst 11398 11399 11259 11958 11959
mp 11374 11397 11960
mp 5376 11961 5458
subst 10595 11260 10597 11373 11962
subst 10595 10597 10586 11258 11963
mp 10592 10593 11964
intro 11965
mp 10542 10590 11966
+ 10532 0
= 11968 10518
imp 11969 95
all 11970
imp 11971 95
+ 10531 0
= 11973 10517
imp 11974 95
all 11975
imp 11976 95
+ 10549 0
= 11978 10543
imp 11979 95
all 11980
imp 11981 95
+ 10550 0
= 11983 8
imp 11984 95
all 11985
imp 11986 95
+ 10543 8
= 10556 11988
imp 11989 95
all 11990
imp 11991 95
imp 11987 11992
imp 11982 11993
+ 10750 0
= 11995 10568
imp 11996 95
all 11997
imp 11998 95
+ 10752 0
+ 10568 8
= 12000 12001
imp 12002 95
all 12003
imp 12004 95
imp 119 12005
imp 11999 12006
all 12007
+ 7839 138
+ 12009 4485
+ 12010 0
= 12011 123
imp 12012 95
all 12013
imp 12014 95
+ 12010 20
+ 12016 0
= 12017 146
imp 12018 95
all 12019
imp 12020 95
imp 119 12021
imp 12015 12022
all 12023
all 12024
spec 155 10584 1177
spec 12025 10526 12026
spec 12008 10585 12027
spec 11994 10527 12028
+ 10530 0
= 12030 138
imp 12031 95
all 12032
imp 12033 95
+ 10548 0
= 12035 259
imp 12036 95
all 12037
imp 12038 95
= 3295 8
imp 12040 95
all 12041
imp 12042 95
= 11978 2802
imp 12044 95
all 12045
imp 12046 95
imp 12043 12047
imp 12039 12048
+ 10749 0
= 12050 258
imp 12051 95
all 12052
imp 12053 95
+ 10894 0
+ 258 8
= 12055 12056
imp 12057 95
all 12058
imp 12059 95
imp 119 12060
imp 12054 12061
all 12062
+ 12009 0
= 12064 123
imp 12065 95
all 12066
imp 12067 95
+ 12009 20
+ 12069 0
= 12070 146
imp 12071 95
all 12072
imp 12073 95
imp 119 12074
imp 12068 12075
all 12076
all 12077
spec 155 1112 1177
spec 12078 123 12079
spec 12063 123 12080
spec 12049 1088 12081
= 1112 123
= 12035 8
imp 12084 95
all 12085
imp 12086 95
imp 10904 12087
spec 121 1112 1177
spec 12088 123 12089
= 0 138
refl 123
law 12092
subst 12091 123 1112 1177 12093
mp 12083 12090 12094
mp 12034 12082 12095
mp 1119 12096 1177
mp 11977 12029 12097
+ 288 0
= 12099 288
imp 12100 95
all 12101
imp 12102 95
= 489 123
imp 12104 95
all 12105
imp 12106 95
= 12099 8
imp 12108 95
all 12109
imp 12110 95
= 11983 159
imp 12112 95
all 12113
imp 12114 95
imp 12111 12115
imp 12107 12116
= 4334 138
imp 12118 95
all 12119
imp 12120 95
* 490 20
+ 12122 0
= 12123 378
imp 12124 95
all 12125
imp 12126 95
imp 119 12127
imp 12121 12128
all 12129
+ 4412 0
= 12131 123
imp 12132 95
all 12133
imp 12134 95
* 4412 20
+ 12136 0
= 12137 159
imp 12138 95
all 12139
imp 12140 95
imp 119 12141
imp 12135 12142
all 12143
all 12144
spec 168 179 1177
spec 12145 8 12146
spec 12130 288 12147
spec 12117 288 12148
mp 10514 12149 1177
spec 103 288 1177
mp 12103 12150 12151
mp 11972 12098 12152
mp 10538 11967 12153
mp 10525 10529 12154
intro 12155
mp 10515 10516 12156
intro 12157
intro 12158
gen 12159
gen 12160
gen 12161
gen 12162
mp 1129 10510 12163
intro 12164
mp 1132 10497 12165
intro 12166
mp 1135 10484 12167
intro 12168
mp 1138 9711 12169
intro 12170
mp 1141 8951 12171
intro 12172
mp 1144 7695 12173
intro 12174
mp 1147 7315 12175
intro 12176
mp 1150 6887 12177
intro 12178
mp 1153 4325 12179
intro 12180
mp 1156 4213 12181
intro 12182
mp 1159 4104 12183
intro 12184
mp 1162 3956 12185
intro 12186
mp 1165 3935 12187
intro 12188
mp 1168 3781 12189
intro 12190
mp 1171 3352 12191
intro 12192
intro 12193
+ 615 138
* 258 12195
= 12196 0
* 971 0
+ 12198 973
* 258 259
* 12200 8
* 258 138
+ 12201 12202
= 12203 0
+ 76 973
+ 159 12202
+ 159 0
= 12206 12207
refl 12205
law 12209
subst 12208 973 8 1177 12210
+ 70 12202
= 12203 12212
refl 12199
law 12214
subst 12213 971 20 1177 12215
subst 12204 12205 269 12211 12216
* 138 259
* 0 12218
* 123 259
+ 12219 12220
= 0 12203
+ 12219 973
* 259 258
* 8 12224
+ 12225 12202
+ 12225 0
= 12226 12227
* 0 258
= 264 12229
spec 72 259 1177
spec 12230 123 12231
refl 12223
law 12233
subst 12228 973 12220 12232 12234
+ 0 12202
= 12203 12236
= 12201 0
* 12218 0
* 12224 8
= 12240 0
* 0 259
* 138 12242
* 8 258
* 259 12244
= 12245 0
* 0 138
* 12247 259
* 8 259
* 12249 0
* 8 266
= 12250 12251
spec 92 0 1177
spec 91 138 12253
spec 12252 259 12254
* 380 259
* 615 258
= 12257 12229
= 266 12242
spec 72 138 1177
spec 12259 0 12260
refl 12256
law 12262
subst 12258 380 12247 12261 12263
= 0 12257
* 615 0
* 259 65
= 12266 12267
* 779 0
* 258 65
= 12269 12270
all 12271
spec 92 138 1177
spec 12272 0 12273
spec 12268 259 12274
subst 12265 12256 12243 12275 12263
subst 12246 12256 12248 12264 12276
subst 12246 12248 12219 12255 12277
* 138 266
* 259 779
= 12280 266
spec 12230 0 12231
refl 12279
law 12283
subst 12281 266 12242 12282 12284
* 12224 0
* 259 264
= 12286 12287
spec 12272 259 12273
spec 12288 0 12289
subst 12241 12279 12243 12285 12290
subst 12241 12243 12219 12278 12291
= 12201 70
spec 12230 138 12231
refl 12198
law 12295
subst 12293 971 12218 12294 12296
subst 12238 12239 12219 12292 12297
subst 12237 12198 12219 12298 12215
subst 12204 12223 12221 12235 12299
subst 12222 12199 12221 12300 12215
+ 12247 123
* 259 12302
+ 12249 138
* 258 12304
= 12305 0
* 259 12247
+ 12307 973
* 258 12249
+ 12309 12202
= 12310 0
= 12310 12236
= 12309 0
* 0 971
* 8 12200
= 12315 65
refl 12314
law 12317
subst 12316 971 12218 12294 12318
* 12242 138
* 12244 0
* 8 264
= 12321 12322
spec 91 259 12253
spec 12323 138 12324
* 266 138
* 779 259
= 12327 12242
refl 12326
law 12329
subst 12328 266 12242 12282 12330
= 0 12327
* 4485 8
* 12333 0
* 4485 65
= 12334 12335
all 12336
spec 92 259 1177
spec 12337 0 12338
spec 12271 138 12339
subst 12332 12326 12307 12340 12330
subst 12313 12326 12320 12331 12341
subst 12313 12320 12314 12325 12342
subst 12313 12314 12219 12319 12343
refl 12308
law 12345
subst 12312 12307 12219 12344 12346
subst 12311 12223 12221 12235 12347
+ 12249 0
* 258 12349
+ 12309 264
= 12350 12351
* 4485 11
* 4485 0
+ 12333 12354
= 12353 12355
all 12356
spec 80 259 1177
spec 12357 12247 12358
spec 12352 123 12359
subst 12306 12308 12221 12348 12360
= 12196 264
+ 0 138
= 12195 12363
refl 975
law 12365
subst 12364 380 12247 12261 12366
refl 976
law 12368
subst 12362 975 12302 12367 12369
subst 12197 12303 12221 12361 12370
subst 12197 12221 12199 12301 12371
subst 12197 12199 269 12217 12372
intro 12373
intro 12374
gen 12375
gen 12376
gen 12377
gen 12378
gen 12379
gen 12380
mp 985 12194 12381
intro 12382
= 515 0
* 8 20
* 20 123
= 12386 76
refl 12385
law 12388
subst 12387 20 0 1177 12389
* 0 123
= 515 12391
refl 456
law 12393
subst 12392 123 8 1177 12394
subst 12384 12385 65 12390 12395
intro 12396
intro 12397
gen 12398
gen 12399
gen 12400
gen 12401
mp 970 12383 12402
intro 12403
imp 322 895
imp 895 322
imp 12406 95
imp 12405 12407
imp 12408 95
imp 957 12409
imp 12409 957
imp 12411 95
imp 12410 12412
spec 951 0 1177
spec 950 57 12414
mp 12410 1177 1177
intro 12416
intro 12417
mp 12413 12415 12418
intro 12419
dne 12420
mp 957 12421 1177
mp 12405 1177 1177
intro 12423
intro 12424
mp 12408 12422 12425
intro 12426
dne 12427
mp 322 12428 1177
mp 895 1177 12429
intro 12430
intro 12431
mp 958 1177 12432
mp 12411 1177 1177
intro 12434
intro 12435
mp 12413 12415 12436
intro 12437
dne 12438
mp 322 1177 1177
intro 12440
dne 12441
intro 12442
mp 12405 1177 12443
mp 895 1177 1177
intro 12445
dne 12446
intro 12447
mp 12406 12444 12448
intro 12449
mp 12409 12439 12450
intro 12451
mp 959 12433 12452
intro 12453
gen 12454
mp 963 12404 12455
intro 12456
imp 3785 322
imp 322 3785
imp 12459 95
imp 12458 12460
imp 12461 95
imp 4038 12462
imp 12462 4038
imp 12464 95
imp 12463 12465
imp 12466 95
spec 921 8 1177
spec 12467 0 12468
mp 916 1177 1177
intro 12470
intro 12471
mp 919 12469 12472
intro 12473
dne 12474
+ 240 897
+ 20 20
+ 12477 300
= 12476 12478
imp 12479 95
all 12480
imp 12481 95
imp 12482 95
all 12483
imp 12484 95
+ 144 897
+ 240 300
= 12486 12487
imp 12488 95
all 12489
imp 12490 95
imp 12491 95
all 12492
imp 12493 95
= 4031 4054
imp 12495 95
all 12496
imp 12497 95
imp 12498 95
all 12499
imp 12500 95
imp 12494 12501
+ 2530 897
= 12503 12487
imp 12504 95
all 12505
imp 12506 95
imp 12507 95
all 12508
imp 12509 95
+ 259 897
= 12511 4054
imp 12512 95
all 12513
imp 12514 95
imp 12515 95
all 12516
imp 12517 95
imp 12510 12518
all 12519
all 12502
all 12521
spec 935 288 1177
spec 12522 8 12523
spec 12520 0 12524
spec 12502 0 12525
+ 1 897
= 12527 12478
imp 12528 95
all 12529
imp 12530 95
imp 12531 95
all 12532
imp 12533 95
= 12476 3958
imp 12535 95
all 12536
imp 12537 95
imp 12538 95
all 12539
imp 12540 95
+ 262 897
= 12542 3958
imp 12543 95
all 12544
imp 12545 95
imp 12546 95
all 12547
imp 12548 95
= 12527 899
imp 12550 95
all 12551
imp 12552 95
imp 12553 95
all 12554
imp 12555 95
= 12542 899
imp 12557 95
all 12558
imp 12559 95
imp 12560 95
all 12561
imp 12562 95
imp 12556 12563
imp 12549 12564
+ 2810 897
= 12566 4054
imp 12567 95
all 12568
imp 12569 95
imp 12570 95
all 12571
imp 12572 95
= 12566 899
imp 12574 95
all 12575
imp 12576 95
imp 12577 95
all 12578
imp 12579 95
imp 906 12580
imp 12573 12581
all 12582
imp 906 4038
imp 12501 12584
all 12585
all 12586
spec 714 288 1177
spec 12587 11 12588
spec 12583 1 12589
spec 12565 318 12590
= 300 21
imp 12592 95
all 12593
imp 12594 95
spec 3982 11 3983
imp 945 12595
imp 12595 945
imp 12598 95
imp 12597 12599
spec 331 11 1177
mp 12597 1177 1177
intro 12602
intro 12603
mp 12600 12601 12604
intro 12605
dne 12606
mp 945 12607 1177
mp 12595 12596 12608
mp 12541 12591 12609
+ 12477 897
= 12611 3958
imp 12612 95
all 12613
imp 12614 95
imp 12615 95
all 12616
imp 12617 95
+ 123 123
+ 12619 897
= 12620 899
imp 12621 95
all 12622
imp 12623 95
imp 12624 95
all 12625
imp 12626 95
+ 12619 300
= 3957 12628
imp 12629 95
all 12630
imp 12631 95
imp 12632 95
all 12633
imp 12634 95
imp 12627 12635
spec 4063 318 4064
spec 12636 1 12637
+ 8 8
= 300 12639
imp 12640 95
all 12641
imp 12642 95
spec 3982 318 3983
= 12639 318
imp 12645 95
all 12646
imp 12647 95
imp 12648 12643
imp 12643 12648
imp 12650 95
imp 12649 12651
spec 331 318 1177
mp 12649 1177 1177
intro 12654
intro 12655
mp 12652 12653 12656
intro 12657
dne 12658
= 318 318
spec 12646 0 1177
refl 318
law 12662
mp 12660 12661 12663
intro 12664
mp 12648 12659 12665
mp 12643 12644 12666
mp 12618 12638 12667
mp 12534 12610 12668
mp 12485 12526 12669
mp 906 12475 12670
intro 12671
mp 946 1177 12672
mp 12598 1177 1177
intro 12674
intro 12675
mp 12600 12601 12676
intro 12677
dne 12678
spec 4017 11 4018
= 12542 12628
imp 12681 95
all 12682
imp 12683 95
imp 12684 95
all 12685
imp 12686 95
imp 12627 12563
imp 12687 12688
spec 12583 318 12589
spec 12689 1 12690
imp 12501 12494
imp 12518 12510
all 12693
all 12692
all 12695
spec 940 288 1177
spec 12696 8 12697
spec 12694 0 12698
spec 12692 0 12699
mp 917 1177 1177
intro 12701
intro 12702
mp 919 12469 12703
intro 12704
dne 12705
mp 915 12706 1177
mp 906 12700 12707
mp 12485 12691 12708
mp 12618 12709 12667
mp 12541 12680 12710
mp 12595 12679 12711
intro 12712
mp 947 12673 12713
intro 12714
gen 12715
gen 12716
mp 952 12457 12717
intro 12718
+ 4393 779
+ 262 264
= 12720 12721
imp 12722 95
all 12723
imp 12724 95
imp 12725 95
all 12726
imp 12727 95
+ 4633 12333
+ 2810 12354
= 12729 12730
imp 12731 95
all 12732
imp 12733 95
imp 12734 95
all 12735
imp 12736 95
* 258 20
+ 4393 12738
= 12739 12721
imp 12740 95
all 12741
imp 12742 95
spec 12735 8 1177
spec 12741 0 1177
= 12739 0
+ 626 20
+ 259 12738
+ 12748 123
= 12749 0
+ 627 20
+ 138 779
+ 12752 123
= 12753 0
+ 12242 617
+ 262 779
= 0 12756
= 12756 0
+ 617 12242
+ 123 138
+ 12760 12244
= 12761 0
+ 12242 123
+ 20 12763
+ 12244 0
+ 123 12765
+ 12244 124
= 12766 12767
+ 138 11
+ 8 139
= 12769 12770
all 12771
spec 37 20 1177
spec 12772 12242 12773
spec 12768 123 12774
+ 123 12242
+ 20 12776
+ 138 12244
+ 123 12778
= 12779 124
= 139 12363
spec 18 123 1177
spec 12781 12242 12782
refl 12777
law 12784
subst 12780 12776 12763 12783 12785
+ 12760 0
+ 123 139
= 12787 12788
+ 2789 0
= 12790 12769
all 12791
spec 26 20 1177
spec 12792 123 12793
spec 12789 12242 12794
subst 12762 12777 12764 12786 12795
subst 12762 12764 12755 12775 12796
+ 12760 779
= 12798 12787
refl 618
law 12800
subst 12799 266 12242 12282 12801
+ 0 779
= 12756 12803
spec 12781 20 12782
refl 924
law 12806
subst 12804 240 617 12805 12807
subst 12758 618 12759 12802 12808
subst 12758 12759 12755 12797 12809
subst 12757 924 12755 12810 12807
+ 12763 20
+ 12244 138
+ 12813 123
= 12814 0
+ 12242 240
+ 12244 262
= 12817 12765
refl 12816
law 12819
subst 12818 240 617 12805 12820
+ 12813 0
+ 12244 139
= 12822 12823
* 20 4485
+ 12825 8
+ 12826 0
+ 12825 11
= 12827 12828
all 12829
spec 26 12242 1177
spec 12830 123 12831
spec 12824 20 12832
subst 12815 12816 12755 12821 12833
+ 0 123
= 12753 12835
= 12752 0
= 12752 139
refl 627
law 12839
subst 12838 266 12242 12282 12840
subst 12837 12776 12763 12783 12841
refl 12751
law 12843
subst 12836 627 12763 12842 12844
subst 12754 12812 12755 12834 12845
subst 12754 12755 924 12811 12846
= 12749 12835
refl 12747
law 12849
subst 12848 626 627 1177 12850
subst 12750 12751 924 12847 12851
+ 12249 614
= 0 12749
+ 12304 20
* 20 258
+ 12856 259
+ 12857 123
= 12858 0
+ 12249 144
+ 12856 4393
+ 12856 0
= 12861 12862
+ 0 259
= 3295 12864
spec 18 138 1177
spec 12865 20 12866
refl 12860
law 12868
subst 12863 144 614 12867 12869
+ 12857 0
+ 12856 3295
= 12871 12872
* 123 4485
+ 12874 8
+ 12875 0
+ 12874 11
= 12876 12877
all 12878
spec 26 12249 1177
spec 12879 138 12880
spec 12873 20 12881
subst 12859 12860 12853 12870 12882
= 12748 0
+ 138 12249
spec 12865 12249 12866
= 12748 3295
spec 12230 8 12231
refl 626
law 12889
subst 12887 615 12249 12888 12890
subst 12884 12885 12304 12886 12891
subst 12848 626 12304 12892 12850
subst 12750 12855 12853 12883 12893
subst 12854 12747 12853 12894 12850
+ 614 12249
+ 123 259
+ 12897 12856
= 12898 0
+ 20 12304
+ 123 12862
+ 12856 124
= 12901 12902
spec 12772 12249 12773
spec 12903 138 12904
+ 20 12885
+ 259 12856
+ 123 12907
= 12908 124
refl 12906
law 12910
subst 12909 12885 12304 12886 12911
+ 12897 0
+ 123 3295
= 12913 12914
spec 12792 138 12793
spec 12915 12249 12916
subst 12899 12906 12900 12912 12917
subst 12899 12900 12853 12905 12918
+ 12897 12738
= 12920 12913
refl 616
law 12922
subst 12921 615 12249 12888 12923
+ 0 12738
= 12739 12925
refl 923
law 12927
subst 12926 144 614 12867 12928
subst 12746 616 12896 12924 12929
subst 12746 12896 12853 12919 12930
subst 12746 12853 12747 12895 12931
subst 12746 12747 924 12852 12932
mp 925 12745 12933
intro 12934
mp 12743 12744 12935
intro 12936
mp 12737 1177 12937
intro 12938
gen 12939
mp 630 1177 12940
intro 12941
dne 12942
mp 12728 1177 12943
intro 12944
gen 12945
mp 633 1177 12946
intro 12947
dne 12948
intro 12949
gen 12950
gen 12951
gen 12952
gen 12953
mp 941 12719 12954
intro 12955
+ 258 12333
+ 259 12354
= 12957 12958
imp 12959 95
all 12960
imp 12961 95
imp 12962 95
all 12963
imp 12964 95
= 12748 781
imp 12966 95
all 12967
imp 12968 95
spec 12963 8 1177
spec 12967 0 1177
+ 20 626
+ 20 627
= 12972 12973
+ 0 12748
+ 0 12752
= 12975 12976
= 12748 12752
imp 12977 12978
* 4485 123
+ 258 12980
+ 0 12981
= 12982 16
= 12981 8
imp 12983 12984
all 12985
spec 49 626 1177
spec 12986 627 12987
spec 12979 20 12988
+ 123 12748
= 12990 0
+ 123 12752
= 0 12992
= 12992 0
= 12992 124
refl 12973
law 12996
subst 12995 627 12763 12842 12997
subst 12994 12764 12755 12775 12998
subst 12993 12973 12755 12999 12997
subst 12758 12755 12973 13000 12810
subst 12746 924 12973 13001 1177
= 0 12739
subst 13003 923 12853 12931 12928
= 12990 124
refl 12972
law 13006
subst 13005 626 12304 12892 13007
subst 12991 12900 12853 12905 13008
subst 12991 12853 923 13004 13009
subst 12991 923 12973 13002 13010
mp 12974 12989 13011
mp 628 12971 13012
intro 13013
mp 12969 12970 13014
intro 13015
mp 12965 1177 13016
intro 13017
gen 13018
mp 927 1177 13019
intro 13020
dne 13021
mp 788 1177 13022
intro 13023
gen 13024
mp 930 1177 13025
intro 13026
dne 13027
intro 13028
gen 13029
gen 13030
gen 13031
gen 13032
mp 936 12956 13033
intro 13034
= 898 4067
imp 13036 95
all 13037
imp 13038 95
imp 13039 95
all 13040
imp 13041 95
imp 4038 906
imp 13042 13043
spec 12587 0 12588
spec 12586 8 13045
spec 13044 1 13046
imp 4038 4074
spec 4063 8 4064
spec 13048 0 13049
mp 906 13050 1177
mp 4061 13047 13051
spec 3982 8 3983
mp 4113 1177 1177
intro 13054
intro 13055
mp 4116 4117 13056
intro 13057
dne 13058
mp 910 13059 1177
mp 4112 13053 13060
mp 4030 13052 13061
mp 3965 4019 13062
mp 326 4016 13063
intro 13064
mp 911 1177 13065
spec 4017 8 4018
= 12511 899
imp 13068 95
all 13069
imp 13070 95
imp 13071 95
all 13072
imp 13073 95
imp 906 13074
imp 12518 13075
all 13076
spec 12587 8 12588
spec 13077 0 13078
spec 12585 1 13079
mp 4061 4066 13051
mp 906 13080 13081
mp 3965 13082 3993
mp 4030 13067 13083
mp 4112 4123 13084
intro 13085
mp 912 13066 13086
intro 13087
intro 13088
mp 916 1177 13089
imp 910 95
= 8677 899
imp 13092 95
all 13093
imp 13094 95
imp 13095 95
all 13096
imp 13097 95
+ 57 300
= 898 13099
imp 13100 95
all 13101
imp 13102 95
imp 13103 95
all 13104
imp 13105 95
= 4031 13099
imp 13107 95
all 13108
imp 13109 95
imp 13110 95
all 13111
imp 13112 95
imp 13098 4038
imp 13113 13114
spec 13077 57 13078
spec 13115 0 13116
imp 4050 95
all 13118
imp 867 95
all 13120
imp 13121 95
spec 601 8 1177
spec 13122 288 13123
spec 3808 0 3821
mp 4050 13125 1177
spec 4062 20 4065
+ 259 300
= 3957 13128
imp 13129 95
all 13130
imp 13131 95
imp 13132 95
all 13133
imp 13134 95
imp 3807 13135
imp 446 12091
= 269 259
imp 13138 95
all 13139
imp 13140 95
imp 13141 95
imp 230 13142
imp 13143 95
imp 478 13144
imp 13145 95
imp 13137 13146
imp 13147 95
+ 258 339
= 362 13149
imp 13150 95
all 13151
imp 13152 95
imp 13153 95
all 13154
imp 13155 95
imp 13148 13156
all 13157
spec 591 20 1177
spec 13158 288 13159
spec 13136 0 13160
mp 4050 13161 1177
mp 4074 13127 13162
subst 13074 0 57 13126 13163
mp 13113 1177 13164
intro 13165
gen 13166
mp 13119 13124 13167
intro 13168
dne 13169
mp 13106 13117 13170
= 3957 13099
imp 13172 95
all 13173
imp 13174 95
imp 13175 95
all 13176
imp 13177 95
spec 4062 57 4065
all 4179
imp 13091 13180
imp 13180 13091
imp 13182 95
imp 13181 13183
spec 890 8 1177
mp 13181 1177 1177
intro 13186
intro 13187
mp 13184 13185 13188
intro 13189
dne 13190
imp 3785 910
imp 910 3785
imp 13193 95
imp 13192 13194
mp 13193 1177 1177
intro 13196
intro 13197
mp 13195 1177 13198
intro 13199
dne 13200
mp 910 13201 1177
mp 3785 1177 13202
intro 13203
mp 13091 13191 13204
spec 4179 0 13205
mp 312 13206 1177
subst 4038 0 57 13207 4090
mp 13106 1177 13208
intro 13209
gen 13210
mp 4021 4023 13211
intro 13212
dne 13213
mp 13178 13179 13214
mp 13098 13171 13215
mp 906 1177 13216
intro 13217
= 4031 3958
imp 13219 95
all 13220
imp 13221 95
imp 13222 95
all 13223
imp 13224 95
imp 12556 4038
imp 13225 13226
spec 13077 1 13078
spec 13227 0 13228
mp 4030 13229 13061
spec 4062 1 4065
mp 911 1177 1177
intro 13232
intro 13233
mp 914 1177 13234
intro 13235
dne 13236
mp 910 13237 1177
mp 322 3991 13238
mp 326 3984 13239
mp 3965 13231 13240
mp 12556 13230 13241
mp 906 1177 13242
intro 13243
mp 13091 13218 13244
intro 13245
dne 13246
intro 13247
mp 917 13090 13248
intro 13249
gen 13250
gen 13251
mp 922 13035 13252
intro 13253
imp 289 313
= 301 57
imp 13256 95
all 13257
imp 13258 95
imp 13259 95
imp 299 13260
imp 13261 95
imp 295 13262
imp 13263 95
imp 13255 13264
imp 13265 95
imp 13266 313
all 13267
imp 896 13268
imp 13268 896
imp 13270 95
imp 13269 13271
spec 890 57 1177
mp 13270 1177 1177
intro 13274
intro 13275
mp 13272 13273 13276
intro 13277
dne 13278
= 8677 13099
imp 13280 95
all 13281
imp 13282 95
imp 13283 95
all 13284
imp 13285 95
+ 57 75
+ 57 76
= 13287 13288
imp 13289 95
all 13290
imp 13291 95
imp 13292 95
all 13293
imp 13294 95
imp 446 313
= 269 57
imp 13297 95
all 13298
imp 13299 95
imp 13300 95
imp 230 13301
imp 13302 95
imp 478 13303
imp 13304 95
imp 13296 13305
imp 13306 95
imp 13307 313
all 13308
imp 12111 13309
imp 13295 13310
= 13287 848
imp 13312 95
all 13313
imp 13314 95
imp 13315 95
all 13316
imp 13317 95
imp 13307 568
all 13319
imp 197 13320
imp 13318 13321
all 13322
spec 873 57 1177
spec 13323 57 13324
spec 13311 288 13325
= 3957 899
imp 13327 95
all 13328
imp 13329 95
imp 13330 95
all 13331
imp 13332 95
spec 724 288 1177
spec 13333 57 13334
mp 13286 13326 13335
spec 12101 1 1177
= 2238 0
+ 1874 1
add0 1874
law 13340
= 2238 2
refl 2238
law 13343
subst 13342 288 1874 4002 13344
subst 13338 13339 1874 13341 13345
subst 13338 1874 288 4005 13346
mp 2239 13337 13347
intro 13348
mp 12103 13336 13349
mp 13268 13279 13350
mp 896 13254 13351
intro 13352
mp 891 13353 4212
intro 13354
mp 882 13355 4103
intro 13356
imp 455 115
imp 4261 13358
imp 702 13359
all 13360
spec 692 8 1177
spec 13361 0 13362
spec 690 20 13363
+ 259 159
= 13365 581
imp 13366 95
all 13367
imp 13368 95
imp 13369 95
all 13370
imp 13371 95
+ 258 380
= 379 13373
imp 13374 95
all 13375
imp 13376 95
imp 13377 95
all 13378
imp 13379 95
+ 258 378
= 13381 381
imp 13382 95
all 13383
imp 13384 95
imp 13385 95
all 13386
imp 13387 95
imp 13388 388
imp 13380 13389
+ 123 264
= 12752 13391
imp 13392 95
all 13393
imp 13394 95
imp 13395 95
all 13396
imp 13397 95
+ 123 779
+ 20 264
= 13399 13400
imp 13401 95
all 13402
imp 13403 95
imp 13404 95
all 13405
imp 13406 95
= 12752 13400
imp 13408 95
all 13409
imp 13410 95
imp 13411 95
all 13412
imp 13413 95
imp 13407 13414
imp 13398 13415
all 13416
all 13417
spec 714 8 1177
spec 13418 0 13419
spec 712 123 13420
spec 13390 20 13421
imp 445 12091
= 543 259
imp 13424 95
all 13425
imp 13426 95
imp 13427 95
imp 430 13428
imp 13429 95
imp 451 13430
imp 13431 95
imp 13423 13432
imp 13433 95
= 389 13373
imp 13435 95
all 13436
imp 13437 95
imp 13438 95
all 13439
imp 13440 95
imp 13434 13441
= 0 259
imp 446 13443
= 269 258
imp 13445 95
all 13446
imp 13447 95
imp 13448 95
imp 230 13449
imp 13450 95
imp 478 13451
imp 13452 95
imp 13444 13453
imp 13454 95
+ 4485 339
= 362 13456
imp 13457 95
all 13458
imp 13459 95
imp 13460 95
all 13461
imp 13462 95
imp 13455 13463
all 13464
spec 591 123 1177
spec 13465 8 13466
spec 13442 0 13467
mp 867 13468 1177
mp 4083 13422 13469
mp 13372 13470 1177
mp 588 13364 13471
mp 864 1177 1177
intro 13473
intro 13474
mp 866 1177 13475
intro 13476
dne 13477
= 248 408
imp 13479 95
all 13480
imp 13481 95
= 248 488
imp 13483 95
all 13484
imp 13485 95
imp 7726 405
imp 13486 13487
imp 119 405
imp 478 13489
all 13490
spec 136 57 1177
spec 13491 179 13492
spec 13488 8 13493
= 5 123
imp 13495 95
all 13496
imp 13497 95
imp 108 286
spec 186 1 1177
spec 13499 20 13500
spec 108 20 1177
mp 13498 13501 13502
mp 13482 13494 13503
mp 10514 13504 1177
mp 478 13478 13505
mp 230 1177 1177
intro 13507
intro 13508
mp 862 13506 13509
intro 13510
dne 13511
mp 230 13472 13512
mp 10514 13513 1177
intro 13514
gen 13515
intro 13516
intro 13517
gen 13518
gen 13519
gen 13520
mp 874 13357 13521
intro 13522
+ 138 159
= 13524 363
imp 13525 95
all 13526
imp 13527 95
imp 13528 95
all 13529
imp 13530 95
+ 1 380
= 389 13532
imp 13533 95
all 13534
imp 13535 95
imp 13536 95
all 13537
imp 13538 95
imp 13539 351
spec 376 8 1177
spec 13540 20 13541
+ 259 378
= 13543 381
imp 13544 95
all 13545
imp 13546 95
imp 13547 95
all 13548
imp 13549 95
+ 20 615
= 13551 627
imp 13552 95
all 13553
imp 13554 95
imp 13555 95
all 13556
imp 13557 95
imp 702 13558
all 13559
spec 400 8 1177
spec 13560 0 13561
spec 398 20 13562
+ 259 380
= 389 13564
imp 13565 95
all 13566
imp 13567 95
imp 13568 95
all 13569
imp 13570 95
imp 554 13571
spec 13158 8 13159
spec 13572 0 13573
mp 580 13574 1177
mp 588 13563 13575
subst 13550 0 1 1177 13576
mp 13531 13542 13577
intro 13578
mp 838 1177 13579
imp 4249 95
all 13581
imp 830 95
all 13583
imp 13584 95
spec 601 1 1177
spec 13585 8 13586
imp 4286 202
spec 832 20 1177
spec 13588 0 13589
mp 4249 13590 1177
= 13543 13532
imp 13592 95
all 13593
imp 13594 95
imp 13595 95
all 13596
imp 13597 95
imp 13598 115
imp 115 13598
imp 13600 95
imp 13599 13601
= 20 138
imp 4252 13603
= 510 138
imp 13605 95
all 13606
imp 13607 95
= 975 259
imp 13609 95
all 13610
imp 13611 95
imp 13612 95
imp 13608 13613
imp 13614 95
imp 4257 13615
imp 13616 95
imp 13604 13617
imp 13618 95
+ 258 615
+ 1 266
= 13620 13621
imp 13622 95
all 13623
imp 13624 95
imp 13625 95
all 13626
imp 13627 95
imp 13628 239
imp 239 13628
imp 13630 95
imp 13629 13631
imp 13632 95
imp 4286 13633
imp 13619 13634
= 8 259
imp 743 13636
= 754 258
imp 13638 95
all 13639
imp 13640 95
imp 13641 95
imp 753 13642
imp 13643 95
imp 749 13644
imp 13645 95
imp 13637 13646
imp 13647 95
imp 743 202
= 767 1
imp 13650 95
all 13651
imp 13652 95
imp 13653 95
imp 524 13654
imp 13655 95
imp 749 13656
imp 13657 95
imp 13649 13658
imp 13659 95
+ 4485 779
+ 1 264
= 13661 13662
imp 13663 95
all 13664
imp 13665 95
imp 13666 95
all 13667
imp 13668 95
imp 13669 115
imp 115 13669
imp 13671 95
imp 13670 13672
imp 13673 95
imp 13660 13674
imp 13648 13675
all 13676
= 259 1
= 8 258
imp 13678 13679
= 248 258
imp 13681 95
all 13682
imp 13683 95
= 180 258
imp 13685 95
all 13686
imp 13687 95
+ 264 20
= 13689 4485
imp 13690 95
all 13691
imp 13692 95
imp 13693 95
imp 13688 13694
imp 13695 95
imp 13684 13696
imp 13697 95
imp 13680 13698
imp 13699 95
imp 13678 568
= 10 258
imp 13702 95
all 13703
imp 13704 95
+ 264 8
= 13706 123
imp 13707 95
all 13708
imp 13709 95
imp 13710 95
imp 13705 13711
imp 13712 95
imp 13684 13713
imp 13714 95
imp 13701 13715
imp 13716 95
v n8
+ 13718 12333
+ 138 12354
= 13719 13720
imp 13721 95
all 13722
imp 13723 95
imp 13724 95
all 13725
imp 13726 95
imp 13727 115
imp 115 13727
imp 13729 95
imp 13728 13730
imp 13731 95
imp 13717 13732
imp 13700 13733
all 13734
all 13735
= 258 1
imp 13737 744
= 248 4485
imp 13739 95
all 13740
imp 13741 95
= 180 4485
imp 13743 95
all 13744
imp 13745 95
+ 12354 20
= 13747 138
imp 13748 95
all 13749
imp 13750 95
imp 13751 95
imp 13746 13752
imp 13753 95
imp 13742 13754
imp 13755 95
imp 13738 13756
imp 13757 95
imp 13737 568
= 10 4485
imp 13760 95
all 13761
imp 13762 95
+ 12354 8
= 13764 123
imp 13765 95
all 13766
imp 13767 95
imp 13768 95
imp 13763 13769
imp 13770 95
imp 13742 13771
imp 13772 95
imp 13759 13773
imp 13774 95
* 13718 8
+ 259 13776
* 13718 0
+ 138 13778
= 13777 13779
imp 13780 95
all 13781
imp 13782 95
imp 13783 95
all 13784
imp 13785 95
imp 13786 115
imp 115 13786
imp 13788 95
imp 13787 13789
imp 13790 95
imp 13775 13791
imp 13758 13792
all 13793
all 13794
all 13795
spec 799 20 1177
spec 13796 123 13797
spec 13736 1 13798
spec 13677 8 13799
spec 13635 0 13800
mp 813 13801 1177
mp 4249 13802 1177
mp 13599 1177 1177
intro 13804
intro 13805
mp 13602 13803 13806
intro 13807
dne 13808
= 339 138
imp 13810 95
all 13811
imp 13812 95
= 380 8
imp 13814 95
all 13815
imp 13816 95
= 13551 13621
imp 13818 95
all 13819
imp 13820 95
imp 13821 95
all 13822
imp 13823 95
imp 13817 13824
spec 646 20 1177
spec 13825 123 13826
mp 13813 13827 1177
mp 13598 13809 13828
subst 239 0 1 13591 13829
mp 446 1177 13830
intro 13831
gen 13832
mp 13582 13587 13833
intro 13834
dne 13835
intro 13836
mp 839 13580 13837
intro 13838
intro 13839
gen 13840
gen 13841
gen 13842
mp 846 13523 13843
intro 13844
mp 833 13845 4324
intro 13846
imp 445 95
imp 13608 804
imp 13849 95
= 4262 259
imp 13851 95
all 13852
imp 13853 95
imp 13854 95
imp 4261 13855
imp 13856 95
= 123 20
imp 514 13852
imp 13859 95
imp 13858 95
imp 115 13861
= 489 259
imp 13863 95
all 13864
imp 13865 95
+ 378 123
= 13867 259
imp 13868 95
imp 13866 13869
imp 13870 95
= 4334 258
imp 13872 95
all 13873
imp 13874 95
* 259 20
+ 13876 138
= 13877 258
imp 13878 95
imp 13875 13879
imp 13880 95
+ 615 0
= 13882 258
imp 13883 95
imp 13705 13884
imp 13885 95
imp 2080 95
imp 40 13887
imp 13888 95
imp 13886 13889
imp 13881 13890
= 12131 4485
imp 13892 95
all 13893
imp 13894 95
* 258 123
+ 13896 259
= 13897 4485
imp 13898 95
imp 13895 13899
imp 13900 95
+ 779 0
= 13902 4485
imp 13903 95
imp 13763 13904
imp 13905 95
imp 6168 95
imp 238 13907
imp 13908 95
imp 13906 13909
imp 13901 13910
all 13911
= 510 13718
imp 13913 95
all 13914
imp 13915 95
* 4485 138
+ 13917 20
= 13918 13718
imp 13919 95
imp 13916 13920
imp 13921 95
= 10 13718
imp 13923 95
all 13924
imp 13925 95
+ 12333 0
= 13927 13718
imp 13928 95
imp 13926 13929
imp 13930 95
imp 1666 530
imp 13932 95
imp 13931 13933
imp 13922 13934
all 13935
all 13936
v n9
= 510 13938
imp 13939 95
all 13940
imp 13941 95
* 13718 123
+ 13943 20
= 13944 13938
imp 13945 95
imp 13942 13946
imp 13947 95
= 10 13938
imp 13949 95
all 13950
imp 13951 95
+ 13776 0
= 13953 13938
imp 13954 95
imp 13952 13955
imp 13956 95
imp 13957 532
imp 13948 13958
all 13959
all 13960
all 13961
v n10
= 516 13963
imp 13964 95
imp 514 13965
imp 13966 95
= 525 13963
imp 13968 95
imp 524 13969
imp 13970 95
imp 13971 532
imp 13967 13972
all 13973
all 13974
all 13975
all 13976
spec 539 259 1177
spec 13977 138 13978
spec 13962 8 13979
spec 13937 123 13980
spec 13912 0 13981
spec 13891 20 13982
mp 13871 13983 1177
mp 13860 13984 1177
mp 13858 1177 1177
intro 13986
intro 13987
mp 13862 13985 13988
intro 13989
dne 13990
intro 13991
mp 514 1177 1177
mp 13851 13993 1177
intro 13994
mp 13860 13992 13995
mp 13858 1177 13996
intro 13997
gen 13998
mp 13853 1177 13999
intro 14000
dne 14001
intro 14002
mp 13854 1177 1177
intro 14004
intro 14005
mp 13856 1177 14006
intro 14007
dne 14008
mp 13854 14003 14009
intro 14010
mp 4261 1177 1177
intro 14012
intro 14013
mp 13856 1177 14014
intro 14015
dne 14016
mp 4261 14011 14017
intro 14018
= 8 138
imp 4252 14020
imp 4257 13857
imp 14022 95
imp 14021 14023
mp 14022 1177 1177
intro 14025
intro 14026
mp 14024 1177 14027
intro 14028
dne 14029
= 1 123
imp 14031 95
= 5 138
imp 14033 95
all 14034
imp 14035 95
imp 4173 405
imp 108 14037
spec 221 1 1177
spec 14038 123 14039
spec 108 123 1177
mp 14036 14040 14041
subst 202 1 123 1177 2770
mp 4252 1177 14043
intro 14044
mp 14032 14042 14045
mp 4257 14030 14046
mp 13857 14019 14047
intro 14048
mp 13608 1177 1177
mp 803 14050 1177
intro 14051
mp 13850 14049 14052
mp 40 1177 14053
intro 14054
gen 14055
mp 805 1177 14056
intro 14057
dne 14058
intro 14059
mp 806 1177 1177
intro 14061
intro 14062
mp 808 1177 14063
intro 14064
dne 14065
mp 806 14060 14066
intro 14067
mp 687 1177 1177
intro 14069
intro 14070
mp 808 1177 14071
intro 14072
dne 14073
mp 687 14068 14074
intro 14075
mp 810 1177 1177
intro 14077
intro 14078
mp 812 1177 14079
intro 14080
dne 14081
= 1 20
imp 14083 95
spec 14038 20 14039
mp 13498 14085 13502
subst 202 1 20 1177 2770
mp 445 1177 14087
intro 14088
mp 14084 14086 14089
mp 451 14082 14090
mp 809 14076 14091
mp 115 1177 14092
intro 14093
mp 542 1177 1177
intro 14095
intro 14096
mp 553 1177 14097
intro 14098
dne 14099
mp 445 14100 1177
subst 290 0 123 14101 4198
mp 801 1177 1177
intro 14103
intro 14104
mp 812 1177 14105
intro 14106
dne 14107
mp 445 14108 1177
subst 239 123 0 14102 14109
mp 115 1177 14110
intro 14111
mp 13848 14094 14112
intro 14113
dne 14114
intro 14115
intro 14116
gen 14117
gen 14118
gen 14119
gen 14120
mp 819 13847 14121
intro 14122
imp 743 95
+ 138 12333
+ 20 12354
= 14125 14126
imp 14127 95
all 14128
imp 14129 95
imp 14130 95
all 14131
imp 14132 95
= 510 258
imp 14134 95
all 14135
imp 14136 95
imp 13705 239
imp 14137 14138
imp 14133 14139
+ 123 13776
+ 20 13778
= 14141 14142
imp 14143 95
all 14144
imp 14145 95
imp 14146 95
all 14147
imp 14148 95
imp 13763 115
imp 13746 14150
imp 14149 14151
all 14152
spec 692 138 1177
spec 14153 8 14154
spec 14140 0 14155
= 780 13400
imp 14157 95
all 14158
imp 14159 95
imp 14160 95
all 14161
imp 14162 95
+ 259 264
= 13399 14164
imp 14165 95
all 14166
imp 14167 95
imp 14168 95
all 14169
imp 14170 95
+ 258 12354
= 14125 14172
imp 14173 95
all 14174
imp 14175 95
imp 14176 95
all 14177
imp 14178 95
= 12957 14126
imp 14180 95
all 14181
imp 14182 95
imp 14183 95
all 14184
imp 14185 95
imp 14186 14133
imp 14179 14187
+ 123 13778
= 13777 14189
imp 14190 95
all 14191
imp 14192 95
imp 14193 95
all 14194
imp 14195 95
= 13777 14142
imp 14197 95
all 14198
imp 14199 95
imp 14200 95
all 14201
imp 14202 95
imp 14149 14203
imp 14196 14204
all 14205
* 13938 8
+ 138 14207
* 13938 0
+ 123 14209
= 14208 14210
imp 14211 95
all 14212
imp 14213 95
imp 14214 95
all 14215
imp 14216 95
+ 123 14207
+ 20 14209
= 14218 14219
imp 14220 95
all 14221
imp 14222 95
imp 14223 95
all 14224
imp 14225 95
= 14208 14219
imp 14227 95
all 14228
imp 14229 95
imp 14230 95
all 14231
imp 14232 95
imp 14226 14233
imp 14217 14234
all 14235
all 14236
spec 714 138 1177
spec 14237 8 14238
spec 14206 123 14239
spec 14188 0 14240
imp 13678 12091
= 13706 259
imp 14243 95
all 14244
imp 14245 95
imp 14246 95
imp 13705 14247
imp 14248 95
imp 13684 14249
imp 14250 95
imp 14242 14251
imp 14252 95
+ 20 12333
= 14254 14172
imp 14255 95
all 14256
imp 14257 95
imp 14258 95
all 14259
imp 14260 95
imp 14253 14261
spec 13465 138 13466
spec 14262 8 14263
mp 765 14264 1177
mp 14171 14241 14265
+ 259 12333
= 14267 14126
imp 14268 95
all 14269
imp 14270 95
imp 14271 95
all 14272
imp 14273 95
imp 14274 14186
imp 12965 14275
+ 4485 13776
= 14277 14189
imp 14278 95
all 14279
imp 14280 95
imp 14281 95
all 14282
imp 14283 95
= 14277 14142
imp 14285 95
all 14286
imp 14287 95
imp 14288 95
all 14289
imp 14290 95
imp 14149 14291
imp 14284 14292
all 14293
spec 14237 123 14238
spec 14294 20 14295
spec 14276 0 14296
mp 788 14297 1177
+ 20 779
= 14299 781
imp 14300 95
all 14301
imp 14302 95
imp 14303 95
all 14304
imp 14305 95
+ 123 12333
= 14307 14126
imp 14308 95
all 14309
imp 14310 95
imp 14311 95
all 14312
imp 14313 95
+ 123 12354
= 14254 14315
imp 14316 95
all 14317
imp 14318 95
imp 14319 95
all 14320
imp 14321 95
imp 14314 14322
+ 20 13776
= 14324 14189
imp 14325 95
all 14326
imp 14327 95
imp 14328 95
all 14329
imp 14330 95
imp 14149 14331
all 14332
spec 400 138 1177
spec 14333 0 14334
spec 14323 20 14335
imp 13678 541
= 13706 138
imp 14338 95
all 14339
imp 14340 95
imp 14341 95
imp 13705 14342
imp 14343 95
imp 13684 14344
imp 14345 95
imp 14337 14346
imp 14347 95
= 14254 12958
imp 14349 95
all 14350
imp 14351 95
imp 14352 95
all 14353
imp 14354 95
imp 14348 14355
spec 13158 138 13159
spec 14356 0 14357
mp 778 14358 1177
mp 14306 14336 14359
mp 13414 14298 14360
mp 14163 14266 14361
mp 13407 14156 14362
mp 762 1177 1177
intro 14364
intro 14365
mp 764 1177 14366
intro 14367
dne 14368
= 1 138
imp 14370 95
= 5 259
imp 14372 95
all 14373
imp 14374 95
spec 14038 138 14039
spec 108 138 1177
mp 14375 14376 14377
subst 202 1 138 1177 2770
mp 743 1177 14379
intro 14380
mp 14371 14378 14381
mp 749 14369 14382
mp 753 1177 1177
intro 14384
intro 14385
mp 760 14383 14386
intro 14387
dne 14388
mp 753 14363 14389
mp 775 1177 1177
intro 14391
intro 14392
mp 777 1177 14393
intro 14394
dne 14395
mp 749 14396 14382
mp 524 1177 1177
intro 14398
intro 14399
mp 773 14397 14400
intro 14401
dne 14402
mp 524 14390 14403
mp 115 1177 14404
intro 14405
mp 766 1177 1177
intro 14407
intro 14408
mp 777 1177 14409
intro 14410
dne 14411
mp 743 14412 1177
subst 290 0 20 14413 4198
+ 259 726
+ 138 54
= 14415 14416
imp 14417 95
all 14418
imp 14419 95
imp 14420 95
all 14421
imp 14422 95
imp 14423 13858
imp 13858 14423
imp 14425 95
imp 14424 14426
+ 258 726
= 14428 728
imp 14429 95
all 14430
imp 14431 95
imp 14432 95
all 14433
imp 14434 95
imp 14435 2080
imp 2080 14435
imp 14437 95
imp 14436 14438
imp 14439 95
spec 741 123 1177
spec 14440 20 14441
mp 14424 1177 1177
intro 14443
intro 14444
mp 14427 14442 14445
intro 14446
dne 14447
+ 258 75
+ 259 76
= 14449 14450
imp 14451 95
all 14452
imp 14453 95
imp 14454 95
all 14455
imp 14456 95
subst 14457 138 1 1177 1177
mp 14423 14448 14458
subst 2080 20 0 14414 14459
mp 745 1177 1177
intro 14461
intro 14462
mp 764 1177 14463
intro 14464
dne 14465
mp 743 14466 1177
subst 239 123 0 14460 14467
mp 115 1177 14468
intro 14469
mp 14124 14406 14470
intro 14471
dne 14472
intro 14473
mp 789 1177 14474
= 13399 781
imp 14476 95
all 14477
imp 14478 95
imp 14479 95
all 14480
imp 14481 95
= 780 13391
imp 14483 95
all 14484
imp 14485 95
imp 14486 95
all 14487
imp 14488 95
= 12957 13720
imp 14490 95
all 14491
imp 14492 95
imp 14493 95
all 14494
imp 14495 95
imp 14133 14186
imp 14496 14497
spec 14294 8 14295
spec 14498 20 14499
= 14254 13720
imp 14501 95
all 14502
imp 14503 95
imp 14504 95
all 14505
imp 14506 95
imp 14133 14507
spec 14333 8 14334
spec 14508 123 14509
mp 14171 14510 14265
mp 14489 14500 14511
subst 14355 0 8 8936 14359
mp 14482 14512 14513
intro 14514
mp 790 14475 14515
intro 14516
intro 14517
intro 14518
gen 14519
gen 14520
gen 14521
gen 14522
gen 14523
mp 800 14123 14524
intro 14525
+ 138 251
= 14527 0
= 727 0
= 727 124
refl 728
law 14531
subst 14530 54 1 1715 14532
subst 14529 2103 20 2105 14533
subst 14528 728 20 14534 1177
= 0 14527
= 14527 139
refl 727
law 14538
subst 14537 726 1 1739 14539
subst 14528 4992 123 4994 14540
subst 14536 727 123 14541 14539
subst 2080 727 20 14535 14542
mp 13858 1177 14543
intro 14544
gen 14545
mp 731 1177 14546
intro 14547
dne 14548
mp 40 1177 14549
intro 14550
gen 14551
mp 734 1177 14552
intro 14553
dne 14554
intro 14555
mp 736 1177 14556
+ 138 726
= 14558 728
imp 14559 95
all 14560
imp 14561 95
imp 14562 95
all 14563
imp 14564 95
+ 20 726
= 14566 728
imp 14567 95
all 14568
imp 14569 95
imp 14570 95
all 14571
imp 14572 95
spec 724 1 1177
spec 14573 8 14574
subst 14565 8 0 1177 14575
intro 14576
mp 737 14557 14577
intro 14578
gen 14579
gen 14580
mp 742 14526 14581
intro 14582
+ 8 4304
+ 8 76
= 14584 14585
imp 14586 95
all 14587
imp 14588 95
spec 721 1 1177
+ 0 4300
= 14591 14591
spec 14587 1 1177
refl 14591
law 14594
mp 14592 14593 14595
intro 14596
mp 14589 14590 14597
intro 14598
gen 14599
gen 14600
mp 725 14583 14601
intro 14602
= 14267 13720
imp 14604 95
all 14605
imp 14606 95
imp 14607 95
all 14608
+ 259 13778
= 14277 14610
imp 14611 95
all 14612
imp 14613 95
imp 14614 95
all 14615
imp 14616 95
+ 13718 14207
+ 258 14209
= 14618 14619
imp 14620 95
all 14621
imp 14622 95
imp 14623 95
all 14624
imp 14625 95
* 13718 144
+ 4485 14627
= 14628 14610
imp 14629 95
all 14630
imp 14631 95
spec 14624 146 1177
* 4485 146
+ 258 14634
* 4485 28
+ 138 14636
= 14635 14637
spec 14630 28 1177
= 14628 0
+ 12981 12333
* 13718 138
+ 4485 14642
* 13718 20
+ 14643 14644
= 14645 0
* 4485 20
+ 259 14647
+ 14648 12333
+ 258 13943
+ 14650 14644
= 14651 0
+ 14267 14647
+ 258 14644
+ 14654 13943
= 14655 0
+ 13720 14647
+ 13777 13943
= 14658 0
* 0 4485
+ 12825 138
+ 14660 14661
* 13718 146
+ 259 14663
= 0 14664
= 14664 0
+ 14660 12825
+ 138 14667
* 8 13718
* 123 13718
+ 14669 14670
+ 259 14671
= 14672 0
+ 138 12825
+ 14660 14674
+ 259 14670
+ 14669 14676
+ 14669 0
= 14677 14678
spec 12865 12825 12866
refl 14675
law 14681
subst 14679 14674 14661 14680 14682
+ 259 14678
+ 14669 3295
= 14684 14685
+ 258 11
+ 8 3309
= 14687 14688
all 14689
spec 37 138 1177
spec 14690 14660 14691
spec 14686 12825 14692
subst 14673 14675 14662 14683 14693
= 14664 3295
= 14663 0
* 4485 45
* 13718 674
= 14698 0
+ 12354 14647
+ 13776 13943
= 14701 0
+ 14660 14647
+ 14669 13943
= 14704 14678
* 0 13718
= 13778 14706
spec 72 4485 1177
spec 14707 20 14708
refl 14703
law 14710
subst 14705 14647 12825 14709 14711
+ 0 13943
= 14701 14713
spec 14707 0 14708
refl 14700
law 14716
subst 14714 12354 14660 14715 14717
subst 14702 14703 14667 14712 14718
* 13718 11
+ 13776 13778
= 14720 14721
* 13938 11
+ 14207 14209
= 14723 14724
all 14725
spec 80 4485 1177
spec 14726 0 14727
spec 14722 20 14728
subst 14699 14700 14667 14719 14729
= 14663 13778
= 124 12835
spec 18 20 1177
spec 14732 0 14733
refl 14636
law 14735
subst 14731 28 45 14734 14736
subst 14696 14697 14667 14730 14737
refl 14637
law 14739
subst 14695 14636 14667 14738 14740
subst 14666 14668 14662 14694 14741
subst 14665 14637 14662 14742 14740
+ 14660 138
+ 14744 12825
+ 14669 259
+ 14746 14670
= 14747 0
+ 14746 0
= 14749 14685
* 20 13938
+ 14751 8
+ 14752 0
+ 14751 11
= 14753 14754
all 14755
spec 26 14660 1177
spec 14756 138 14757
spec 14750 12825 14758
subst 14748 14675 14662 14683 14759
+ 14744 14647
+ 14746 13943
= 14762 14749
refl 14761
law 14764
subst 14763 14647 12825 14709 14765
= 14658 14713
= 13777 0
+ 138 14660
spec 12865 14660 12866
= 13777 3295
refl 13720
law 14772
subst 14771 12354 14660 14715 14773
subst 14768 14769 14744 14770 14774
refl 14657
law 14776
subst 14767 13720 14744 14775 14777
subst 14659 14761 14745 14766 14778
subst 14659 14745 14662 14760 14779
subst 14659 14662 14637 14743 14780
= 14655 14713
refl 14653
law 14783
subst 14782 14267 13720 1177 14784
subst 14656 14657 14637 14781 14785
* 8 4485
+ 12825 259
+ 14787 14788
= 0 14655
+ 14787 259
+ 14791 12825
* 20 13718
+ 14793 258
+ 14794 14670
= 14795 0
+ 259 12825
+ 14787 14797
+ 258 14670
+ 14793 14799
+ 14793 0
= 14800 14801
+ 0 258
= 3309 14803
spec 18 259 1177
spec 14804 12825 14805
refl 14798
law 14807
subst 14802 14797 14788 14806 14808
+ 14794 0
+ 14793 3309
= 14810 14811
* 123 13938
+ 14813 8
+ 14814 0
+ 14813 11
= 14815 14816
all 14817
spec 26 14787 1177
spec 14818 259 14819
spec 14812 12825 14820
subst 14796 14798 14789 14809 14821
+ 14791 14647
+ 14794 13943
= 14824 14810
refl 14823
law 14826
subst 14825 14647 12825 14709 14827
= 14654 0
+ 259 14787
spec 14804 14787 14805
= 14654 3309
spec 14707 8 14708
refl 14267
law 14834
subst 14832 12333 14787 14833 14835
subst 14829 14830 14791 14831 14836
subst 14782 14267 14791 14837 14784
subst 14656 14823 14792 14828 14838
subst 14656 14792 14789 14822 14839
subst 14790 14653 14789 14840 14784
+ 14788 14787
+ 14670 258
+ 14843 14793
= 14844 0
+ 12825 14791
+ 14670 14801
+ 14670 0
+ 14793 14848
= 14847 14849
* 138 13938
+ 14851 11
+ 14851 0
+ 8 14853
= 14852 14854
all 14855
spec 37 12825 1177
spec 14856 14787 14857
spec 14850 259 14858
+ 12825 14830
+ 258 14793
+ 14670 14861
= 14862 14848
refl 14860
law 14864
subst 14863 14830 14791 14831 14865
+ 14843 0
+ 14670 3309
= 14867 14868
+ 14851 8
+ 14870 0
= 14871 14852
all 14872
spec 26 12825 1177
spec 14873 259 14874
spec 14869 14787 14875
subst 14845 14860 14846 14866 14876
subst 14845 14846 14789 14859 14877
+ 14788 12333
+ 14843 14644
= 14880 14867
refl 14879
law 14882
subst 14881 12333 14787 14833 14883
+ 0 14644
= 14651 14885
= 14650 0
= 14650 3309
refl 14648
law 14889
subst 14888 14647 12825 14709 14890
subst 14887 14797 14788 14806 14891
refl 14649
law 14893
subst 14886 14648 14788 14892 14894
subst 14652 14879 14842 14884 14895
subst 14652 14842 14789 14878 14896
subst 14652 14789 14653 14841 14897
subst 14652 14653 14637 14786 14898
= 14645 14885
refl 14641
law 14901
subst 14900 12981 14648 1177 14902
subst 14646 14649 14637 14899 14903
+ 12874 258
+ 14787 14905
= 0 14645
+ 14905 14787
* 138 13718
+ 14909 4485
+ 14910 14793
= 14911 0
+ 14787 258
+ 12874 14913
+ 14909 14801
+ 14909 0
+ 14793 14916
= 14915 14917
* 259 13938
+ 14919 11
+ 14919 0
+ 8 14921
= 14920 14922
all 14923
spec 37 12874 1177
spec 14924 14787 14925
spec 14918 258 14926
+ 258 14787
+ 12874 14928
+ 4485 14793
+ 14909 14930
= 14931 14916
+ 4485 0
+ 0 4485
= 14933 14934
spec 18 258 1177
spec 14935 14787 14936
refl 14929
law 14938
subst 14932 14928 14913 14937 14939
+ 14910 0
+ 14909 14933
= 14941 14942
+ 14919 8
+ 14944 0
= 14945 14920
all 14946
spec 26 12874 1177
spec 14947 258 14948
spec 14943 14787 14949
subst 14912 14929 14914 14940 14950
subst 14912 14914 14906 14927 14951
+ 14905 12333
+ 14910 14644
= 14954 14941
refl 14953
law 14956
subst 14955 12333 14787 14833 14957
= 14643 0
+ 258 12874
spec 14935 12874 14936
= 14643 14933
spec 14707 123 14708
refl 12981
law 14964
subst 14962 12980 12874 14963 14965
subst 14959 14960 14905 14961 14966
subst 14900 12981 14905 14967 14902
subst 14646 14953 14908 14958 14968
subst 14646 14908 14906 14952 14969
subst 14907 14641 14906 14970 14902
+ 14787 12874
+ 258 14972
+ 14793 14909
+ 4485 14974
= 14975 0
+ 14787 14960
+ 4485 14909
+ 14793 14978
= 14979 14801
refl 14977
law 14981
subst 14980 14960 14905 14961 14982
+ 4485 14801
+ 14793 14933
= 14984 14985
+ 13718 11
+ 13718 0
+ 8 14988
= 14987 14989
all 14990
spec 37 258 1177
spec 14991 14787 14992
spec 14986 12874 14993
subst 14976 14977 14906 14983 14994
= 14628 14933
= 14627 0
* 4485 674
* 13718 614
= 14999 0
+ 12333 12980
+ 14644 14642
= 15002 0
+ 14787 12980
+ 14793 14642
= 15005 14801
refl 15004
law 15007
subst 15006 12980 12874 14963 15008
+ 0 14642
= 15002 15010
refl 15001
law 15012
subst 15011 12333 14787 14833 15013
subst 15003 15004 14972 15009 15014
* 13718 28
+ 14644 13778
= 15016 15017
spec 14726 8 14727
spec 15018 123 15019
subst 15000 15001 14972 15015 15020
= 14627 13778
spec 12781 8 12782
refl 14634
law 15024
subst 15022 146 674 15023 15025
subst 14997 14998 14972 15021 15026
refl 14635
law 15028
subst 14996 14634 14972 15027 15029
subst 14640 14973 14906 14995 15030
subst 14640 14906 14641 14971 15031
subst 14640 14641 14637 14904 15032
mp 14638 14639 15033
intro 15034
mp 14632 14633 15035
intro 15036
mp 14626 1177 15037
intro 15038
gen 15039
mp 14606 1177 15040
intro 15041
dne 15042
mp 14617 1177 15043
intro 15044
gen 15045
mp 14609 1177 15046
intro 15047
dne 15048
mp 14496 1177 15049
intro 15050
gen 15051
mp 630 1177 15052
intro 15053
dne 15054
mp 14489 1177 15055
intro 15056
gen 15057
mp 633 1177 15058
intro 15059
dne 15060
intro 15061
intro 15062
gen 15063
gen 15064
gen 15065
gen 15066
mp 715 14603 15067
intro 15068
= 11 123
imp 15070 95
all 15071
imp 15072 95
imp 15073 239
imp 132 15074
spec 225 8 1177
spec 15075 0 15076
+ 8 138
= 510 15078
imp 15079 95
all 15080
imp 15081 95
imp 15082 132
imp 709 15083
+ 8 259
= 180 15085
imp 15086 95
all 15087
imp 15088 95
imp 15089 119
imp 13407 15090
all 15091
spec 682 20 1177
spec 15092 8 15093
spec 15084 0 15094
mp 388 15095 1177
= 124 674
imp 15097 95
all 15098
imp 15099 95
imp 3332 10065
imp 13608 15101
= 489 20
imp 15103 95
all 15104
imp 15105 95
imp 119 7726
imp 15106 15107
all 15108
spec 136 9 1177
spec 15109 20 15110
spec 15102 45 15111
mp 687 15112 1177
= 28 45
spec 15098 0 1177
mp 15114 15115 14734
intro 15116
mp 15100 15113 15117
mp 678 15096 15118
mp 119 15077 15119
= 10 617
imp 15121 95
all 15122
imp 15123 95
= 180 15078
imp 15125 95
all 15126
imp 15127 95
imp 15128 119
imp 702 15129
spec 15092 0 15093
spec 15130 8 15131
+ 138 266
= 13551 15133
imp 15134 95
all 15135
imp 15136 95
imp 15137 95
all 15138
imp 15139 95
imp 709 15140
= 14299 13391
imp 15142 95
all 15143
imp 15144 95
imp 15145 95
all 15146
imp 15147 95
imp 13407 15148
all 15149
spec 400 20 1177
spec 15150 8 15151
spec 15141 0 15152
mp 388 15153 1177
mp 397 15132 15154
= 124 617
imp 15156 95
all 15157
imp 15158 95
imp 3332 197
imp 4261 15160
+ 8 20
imp 119 10065
imp 10514 15163
all 15164
spec 136 204 1177
spec 15165 20 15166
spec 15161 15162 15167
mp 430 15168 1177
= 21 15162
spec 15157 8 1177
spec 14732 8 14733
mp 15170 15171 15172
intro 15173
mp 15159 15169 15174
mp 15124 15155 15175
mp 215 15120 15176
intro 15177
intro 15178
intro 15179
gen 15180
gen 15181
gen 15182
mp 693 15069 15183
intro 15184
= 180 20
imp 15186 95
all 15187
imp 15188 95
spec 192 8 1177
+ 674 0
= 15191 20
imp 15192 95
all 15193
imp 15194 95
= 510 614
imp 15196 95
all 15197
imp 15198 95
+ 614 0
= 15200 8
imp 15201 95
all 15202
imp 15203 95
imp 15204 10065
imp 15199 15205
spec 15109 45 15110
spec 15206 8 15207
mp 678 15208 1177
imp 197 15204
imp 702 15210
+ 20 259
+ 15212 0
= 15213 8
imp 15214 95
all 15215
imp 15216 95
imp 197 15217
imp 13407 15218
all 15219
spec 672 20 1177
spec 15220 0 15221
spec 15211 8 15222
mp 397 15223 15154
imp 132 95
imp 15225 430
spec 232 8 1177
spec 15226 0 15227
mp 211 15228 1177
mp 230 15224 15229
mp 15195 15209 15230
mp 15189 15190 15231
intro 15232
dne 15233
intro 15234
intro 15235
gen 15236
gen 15237
gen 15238
mp 683 15185 15239
intro 15240
= 28 179
imp 15242 95
all 15243
imp 15244 95
= 124 408
imp 15246 95
all 15247
imp 15248 95
imp 10065 132
imp 15249 15250
= 139 20
imp 15252 95
all 15253
imp 15254 95
imp 119 3332
imp 15255 15256
all 15257
spec 136 8 1177
spec 15258 9 15259
spec 15251 0 15260
spec 113 8 1177
mp 15245 15261 15262
mp 197 15263 1177
= 12787 20
imp 15265 95
all 15266
imp 15267 95
= 12787 146
imp 15269 95
all 15270
imp 15271 95
+ 138 259
+ 15273 0
= 15274 144
imp 15275 95
all 15276
imp 15277 95
= 15274 8
imp 15279 95
all 15280
imp 15281 95
imp 7677 15282
imp 15278 15283
+ 259 258
+ 15285 0
= 15286 20
imp 15287 95
all 15288
imp 15289 95
= 15286 8
imp 15291 95
all 15292
imp 15293 95
imp 119 15294
imp 15290 15295
all 15296
spec 136 617 1177
spec 15297 28 15298
spec 15284 8 15299
= 124 123
imp 15301 95
all 15302
imp 15303 95
= 139 138
imp 15305 95
all 15306
imp 15307 95
= 15274 2789
imp 15309 95
all 15310
imp 15311 95
imp 12043 15312
imp 15308 15313
= 3295 259
imp 15315 95
all 15316
imp 15317 95
= 3300 2802
imp 15319 95
all 15320
imp 15321 95
imp 119 15322
imp 15318 15323
all 15324
spec 3323 20 3324
spec 15325 123 15326
spec 15314 0 15327
spec 103 20 1177
mp 15304 15328 15329
= 266 8
imp 15331 95
all 15332
imp 15333 95
imp 203 12043
imp 15334 15335
spec 612 123 1177
spec 15336 0 15337
+ 144 266
= 626 15339
imp 15340 95
all 15341
imp 15342 95
imp 15343 95
all 15344
imp 15345 95
imp 15346 13817
imp 13817 15346
imp 15348 95
imp 15347 15349
+ 2530 264
= 780 15351
imp 15352 95
all 15353
imp 15354 95
imp 15355 95
all 15356
imp 15357 95
imp 15358 15334
imp 15334 15358
imp 15360 95
imp 15359 15361
imp 15362 95
+ 240 12354
= 14307 15364
imp 15365 95
all 15366
imp 15367 95
imp 15368 95
all 15369
imp 15370 95
= 264 8
imp 15372 95
all 15373
imp 15374 95
imp 15371 15375
imp 15375 15371
imp 15377 95
imp 15376 15378
imp 15379 95
all 15380
spec 662 123 1177
spec 15381 20 15382
spec 15363 0 15383
mp 15347 1177 1177
intro 15385
intro 15386
mp 15350 15384 15387
intro 15388
dne 15389
= 0 146
refl 28
law 15392
subst 15391 28 8 1177 15393
subst 14163 8 28 15394 1177
mp 15346 15390 15395
mp 13817 15338 15396
mp 203 15397 1177
mp 3332 15330 15398
mp 15272 15300 15399
mp 116 7680 1177
mp 7643 15400 15401
intro 15402
imp 2076 95
imp 7726 15404
spec 200 20 1177
spec 15405 8 15406
mp 10514 15407 1177
= 4992 0
= 4992 124
subst 290 0 1 1177 4198
refl 2103
law 15412
subst 15410 1 0 15411 15413
subst 15409 28 8 1177 15414
= 0 4992
subst 15416 2103 20 2105 15413
subst 2076 2103 8 15415 15417
mp 40 15408 15418
intro 15419
mp 203 15403 15420
mp 15268 1177 15421
intro 15422
gen 15423
mp 118 15264 15424
intro 15425
dne 15426
intro 15427
intro 15428
gen 15429
gen 15430
gen 15431
mp 673 15241 15432
intro 15433
imp 13824 13817
spec 376 20 1177
spec 15435 0 15436
+ 240 378
+ 4992 380
= 15438 15439
imp 15440 95
all 15441
imp 15442 95
imp 15443 95
all 15444
imp 15445 95
+ 617 615
+ 2103 266
= 15447 15448
imp 15449 95
all 15450
imp 15451 95
imp 15452 95
all 15453
imp 15454 95
= 694 13621
imp 15456 95
all 15457
imp 15458 95
imp 15459 95
all 15460
imp 15461 95
imp 15455 15462
+ 614 779
+ 617 264
= 15464 15465
imp 15466 95
all 15467
imp 15468 95
imp 15469 95
all 15470
imp 15471 95
imp 15472 13398
all 15473
+ 614 12333
+ 617 12354
= 15475 15476
imp 15477 95
all 15478
imp 15479 95
imp 15480 95
all 15481
imp 15482 95
= 14125 14315
imp 15484 95
all 15485
imp 15486 95
imp 15487 95
all 15488
imp 15489 95
imp 15483 15490
all 15491
all 15492
spec 638 20 1177
spec 15493 0 15494
spec 15474 1 15495
spec 15463 8 15496
+ 262 615
= 15498 695
imp 15499 95
all 15500
imp 15501 95
imp 15502 95
all 15503
imp 15504 95
= 0 2103
refl 1684
law 15507
subst 15506 1684 8 1686 15508
spec 15141 11 15152
mp 655 15510 1177
subst 15140 11 11 3338 15511
subst 15505 8 1684 15509 15512
mp 15446 15497 15513
mp 13539 15437 15514
intro 15515
mp 656 1177 15516
= 15438 390
imp 15518 95
all 15519
imp 15520 95
imp 15521 95
all 15522
imp 15523 95
+ 262 266
= 13551 15525
imp 15526 95
all 15527
imp 15528 95
imp 15529 95
all 15530
imp 15531 95
imp 15505 15532
spec 15150 11 15151
spec 15533 8 15534
+ 138 1
+ 15536 266
= 13551 15537
imp 15538 95
all 15539
imp 15540 95
imp 15541 95
all 15542
imp 15543 95
imp 15462 15455
imp 13398 15472
all 15546
imp 15490 15483
all 15548
all 15549
spec 643 20 1177
spec 15550 0 15551
spec 15547 1 15552
spec 15545 8 15553
spec 13825 0 13826
mp 351 15555 1177
mp 13539 15554 15556
subst 15544 11 11 3338 15557
subst 15505 1684 8 1686 15558
mp 15524 15535 15559
intro 15560
mp 657 15517 15561
intro 15562
gen 15563
gen 15564
gen 15565
mp 663 15434 15566
intro 15567
= 379 13532
imp 15569 95
all 15570
imp 15571 95
imp 15572 95
all 15573
imp 15574 95
* 123 1
+ 20 15576
= 15577 363
imp 15578 95
all 15579
imp 15580 95
spec 15573 1 1177
= 14584 3967
spec 15579 0 1177
= 15577 0
= 159 0
+ 1 159
= 0 15587
= 15587 0
+ 1 11950
spec 6 11950 1177
= 15587 5
= 339 12391
spec 72 20 1177
spec 15593 0 15594
refl 3967
law 15596
subst 15592 76 11950 15595 15597
subst 15589 15590 11950 15591 15598
subst 15588 3967 11950 15599 15597
subst 15586 11950 3967 15600 15595
= 0 159
refl 76
law 15603
subst 15602 76 8 1177 15604
subst 239 76 3967 15601 15605
= 15577 28
mul0 20
law 15608
refl 14584
law 15610
subst 15607 4304 1 15609 15611
subst 15585 1684 8 1686 15612
subst 15585 8 3967 15606 15613
mp 15583 15584 15614
intro 15615
mp 15581 15582 15616
intro 15617
mp 15575 1177 15618
intro 15619
gen 15620
mp 373 1177 15621
intro 15622
dne 15623
intro 15624
gen 15625
gen 15626
mp 647 15568 15627
intro 15628
+ 12897 779
+ 12760 264
= 15630 15631
imp 15632 95
all 15633
imp 15634 95
imp 15635 95
all 15636
imp 15637 95
+ 138 258
+ 15639 12333
+ 15273 12354
= 15640 15641
imp 15642 95
all 15643
imp 15644 95
imp 15645 95
all 15646
imp 15647 95
= 12920 15631
imp 15649 95
all 15650
imp 15651 95
spec 15646 8 1177
spec 15650 0 1177
= 12920 0
= 0 12798
= 12798 0
subst 15657 12759 12755 12797 12802
subst 15656 618 12755 15658 12801
subst 12994 12755 618 15659 12999
subst 13005 626 627 1177 13007
subst 12991 12973 618 15660 15661
= 0 12990
subst 15663 12972 12853 13009 13007
subst 15655 12896 12853 12919 12924
subst 15655 12853 12972 15664 15665
subst 15655 12972 618 15662 15666
mp 619 15654 15667
intro 15668
mp 15652 15653 15669
intro 15670
mp 15648 1177 15671
intro 15672
gen 15673
mp 630 1177 15674
intro 15675
dne 15676
mp 15638 1177 15677
intro 15678
gen 15679
mp 633 1177 15680
intro 15681
dne 15682
intro 15683
gen 15684
gen 15685
gen 15686
gen 15687
mp 644 15629 15688
intro 15689
subst 15657 12755 12973 13000 15658
subst 15655 618 12973 15691 1177
= 0 12920
subst 15693 616 12853 15665 12923
subst 12991 12853 616 15694 13009
subst 12991 616 12973 15692 15695
mp 12974 12989 15696
mp 628 12971 15697
intro 15698
mp 12969 12970 15699
intro 15700
mp 12965 1177 15701
intro 15702
gen 15703
mp 621 1177 15704
intro 15705
dne 15706
mp 788 1177 15707
intro 15708
gen 15709
mp 624 1177 15710
intro 15711
dne 15712
intro 15713
gen 15714
gen 15715
gen 15716
gen 15717
mp 639 15690 15718
intro 15719
= 12207 20
imp 15721 95
all 15722
imp 15723 95
= 124 159
imp 15725 95
all 15726
imp 15727 95
= 139 157
imp 15729 95
all 15730
imp 15731 95
= 158 8
imp 15733 95
all 15734
imp 15735 95
imp 15736 3332
imp 15732 15737
= 3295 20
imp 15739 95
all 15740
imp 15741 95
imp 119 12043
imp 15742 15743
all 15744
spec 136 20 1177
spec 15745 76 15746
spec 15738 8 15747
= 139 378
imp 15749 95
all 15750
imp 15751 95
imp 405 15752
spec 608 20 1177
spec 15753 0 15754
spec 14038 0 14039
spec 108 0 1177
mp 108 15756 15757
subst 202 1 0 1177 2770
mp 202 1177 15759
intro 15760
mp 4173 15758 15761
mp 405 15755 15762
mp 15728 15748 15763
imp 15586 15736
spec 121 76 1177
spec 15765 8 15766
mp 371 15767 1177
mp 15724 15764 15768
intro 15769
= 159 339
subst 15771 0 1 1177 15604
subst 15586 4304 1 15609 15772
subst 239 76 1 15773 15605
mp 446 1177 15774
intro 15775
mp 203 15770 15776
mp 128 1177 15777
intro 15778
gen 15779
mp 373 1177 15780
intro 15781
dne 15782
intro 15783
intro 15784
gen 15785
gen 15786
mp 613 15720 15787
intro 15788
* 20 57
+ 15790 0
= 15791 75
imp 15792 95
all 15793
imp 15794 95
= 28 15790
imp 15796 95
all 15797
imp 15798 95
* 123 57
= 124 15800
imp 15801 95
all 15802
imp 15803 95
+ 15800 0
= 15805 8
imp 15806 95
all 15807
imp 15808 95
imp 15809 132
imp 15804 15810
* 8 57
spec 15258 15812 15259
spec 15811 65 15813
= 8 15812
spec 7298 15812 7299
= 0 15790
spec 59 8 1177
refl 15812
law 15819
subst 15817 15812 8 15818 15820
mp 15815 15816 15821
mp 15799 15814 15822
= 28 20
imp 15824 95
all 15825
imp 15826 95
= 15805 159
imp 15828 95
all 15829
imp 15830 95
imp 405 15831
imp 15304 15832
= 158 378
imp 15834 95
all 15835
imp 15836 95
imp 119 15837
imp 15308 15838
all 15839
+ 13876 0
= 15841 159
imp 15842 95
all 15843
imp 15844 95
imp 119 15845
imp 7285 15846
all 15847
all 15848
spec 168 8 1177
spec 15849 8 15850
spec 15840 57 15851
spec 15833 0 15852
spec 103 8 1177
mp 15827 15853 15854
mp 405 15855 1177
mp 15795 15823 15856
intro 15857
gen 15858
gen 15859
mp 609 15789 15860
intro 15861
= 431 138
imp 15863 95
imp 430 15864
imp 15865 95
imp 15866 95
all 15867
imp 15868 95
imp 15869 95
all 15870
imp 15871 95
imp 405 15872
spec 443 8 1177
spec 15873 0 15874
mp 405 15875 15762
imp 554 95
all 15877
imp 15878 95
imp 4252 12091
= 4275 259
imp 15881 95
all 15882
imp 15883 95
imp 15884 95
imp 455 15885
imp 15886 95
imp 4257 15887
imp 15888 95
imp 15880 15889
imp 15890 95
imp 15891 95
all 15892
imp 15893 95
spec 15892 0 1177
imp 461 15891
imp 743 13443
= 767 258
imp 15898 95
all 15899
imp 15900 95
imp 15901 95
imp 524 15902
imp 15903 95
imp 749 15904
imp 15905 95
imp 15897 15906
imp 15907 95
imp 529 15908
all 15909
= 431 258
imp 15911 95
imp 430 15912
imp 15913 95
= 0 258
imp 445 15915
= 543 4485
imp 15917 95
all 15918
imp 15919 95
imp 15920 95
imp 430 15921
imp 15922 95
imp 451 15923
imp 15924 95
imp 15916 15925
imp 15926 95
imp 15914 15927
all 15928
all 15929
spec 596 123 1177
spec 15930 20 15931
spec 15910 8 15932
spec 15896 0 15933
mp 435 15934 1177
mp 554 15895 15935
intro 15936
mp 15894 1177 15937
intro 15938
gen 15939
mp 437 1177 15940
intro 15941
dne 15942
mp 15879 1177 15943
intro 15944
gen 15945
mp 440 15876 15946
intro 15947
dne 15948
mp 600 1177 15949
intro 15950
= 8 8
imp 202 15952
+ 65 20
= 15954 20
imp 15955 95
all 15956
imp 15957 95
imp 15958 95
imp 197 15959
imp 15960 95
imp 405 15961
imp 15962 95
imp 15953 15963
imp 15964 95
spec 598 8 1177
intro 7682
mp 15953 1177 15967
spec 4174 0 4175
mp 405 15969 1177
mp 2277 15970 15411
intro 15971
dne 15972
intro 15973
mp 15962 15968 15974
intro 15975
mp 15965 15966 15976
intro 15977
mp 600 1177 15978
intro 15979
mp 203 15951 15980
intro 15981
dne 15982
gen 15983
gen 15984
mp 602 15862 15985
intro 15986
spec 4174 20 4175
= 248 179
imp 15989 95
all 15990
imp 15991 95
imp 197 405
imp 15992 15993
spec 13491 204 13492
spec 15994 20 15995
spec 13499 0 13500
mp 108 15997 15757
mp 286 15996 15998
mp 430 1177 1177
intro 16000
intro 16001
mp 434 1177 16002
intro 16003
dne 16004
mp 430 15999 16005
mp 451 15988 16006
subst 541 20 1 1177 6320
mp 14083 16007 16008
intro 16009
dne 16010
intro 16011
mp 542 1177 16012
mp 430 1177 16005
spec 545 8 1177
mp 432 1177 1177
intro 16016
intro 16017
mp 434 1177 16018
intro 16019
dne 16020
mp 432 16015 16021
intro 16022
mp 547 16014 16023
intro 16024
intro 16025
mp 551 16013 16026
intro 16027
intro 16028
gen 16029
gen 16030
gen 16031
gen 16032
mp 597 15987 16033
intro 16034
= 12207 138
imp 16036 95
imp 455 16037
imp 16038 95
imp 16039 95
all 16040
imp 16041 95
imp 451 16042
imp 16043 95
imp 4238 16044
imp 16045 95
imp 16046 95
all 16047
= 431 259
imp 16049 95
imp 430 16050
imp 16051 95
imp 16052 95
all 16053
imp 16054 95
imp 478 16055
imp 16056 95
imp 474 16057
imp 16058 95
imp 16059 95
all 16060
imp 16061 95
spec 486 20 1177
spec 16062 8 16063
= 379 13564
imp 16065 95
all 16066
imp 16067 95
imp 16068 95
all 16069
imp 16070 95
spec 16069 0 1177
+ 123 4304
= 14585 16073
spec 583 1 1177
= 362 0
+ 159 20
= 16077 0
+ 138 15576
= 0 16079
= 16079 0
= 16079 139
refl 16073
law 16083
subst 16082 4304 1 15609 16084
subst 16081 4992 123 4994 16085
subst 16080 16073 123 16086 16084
= 158 259
imp 16088 95
imp 524 16089
imp 16090 95
imp 16091 95
all 16092
imp 16093 95
imp 4257 16094
imp 16095 95
imp 4253 16096
imp 16097 95
imp 15891 16036
imp 16098 16099
imp 743 446
= 15841 258
imp 16102 95
imp 13705 16103
imp 16104 95
imp 16105 95
all 16106
imp 16107 95
imp 749 16108
imp 16109 95
imp 16101 16110
imp 16111 95
imp 15908 526
imp 16112 16113
all 16114
= 457 4485
imp 16116 95
imp 455 16117
imp 16118 95
imp 16119 95
all 16120
imp 16121 95
imp 451 16122
imp 16123 95
imp 447 16124
imp 16125 95
imp 15927 15911
imp 16126 16127
all 16128
all 16129
spec 566 123 1177
spec 16130 20 16131
spec 16115 0 16132
spec 16100 8 16133
mp 16046 16134 1177
mp 813 16135 1177
subst 16078 123 16073 16087 16136
+ 11950 8
= 0 16077
= 16077 45
refl 269
law 16141
subst 16140 76 11950 15595 16142
subst 16139 269 16138 16143 16142
+ 8 11950
spec 18 8 1177
spec 15114 11950 16146
= 362 28
refl 14585
law 16149
subst 16148 76 11950 15595 16150
subst 16076 16145 16138 16147 16151
subst 16076 16138 269 16144 16152
subst 16076 269 16073 16137 16153
mp 16074 16075 16154
intro 16155
mp 585 16072 16156
intro 16157
mp 16071 1177 16158
intro 16159
gen 16160
mp 16048 16064 16161
intro 16162
dne 16163
intro 16164
gen 16165
gen 16166
gen 16167
mp 592 16035 16168
intro 16169
imp 4252 445
+ 515 0
= 16172 259
imp 16173 95
imp 524 16174
imp 16175 95
imp 16176 95
all 16177
imp 16178 95
imp 4257 16179
imp 16180 95
imp 16171 16181
imp 16182 95
imp 15891 461
imp 16183 16184
imp 4257 16185
imp 15908 529
imp 16112 16187
imp 749 16188
all 16189
imp 15927 15914
imp 16126 16191
imp 451 16192
all 16193
all 16194
spec 560 123 1177
spec 16195 20 16196
spec 16190 8 16197
spec 16186 0 16198
mp 451 16199 14090
mp 468 16200 1177
mp 554 16201 1177
mp 434 16202 16018
intro 16203
dne 16204
mp 432 1177 16205
intro 16206
+ 456 8
= 16208 0
spec 6 0 1177
= 16208 16
= 456 0
= 456 11950
refl 75
law 16214
subst 16213 20 1 1177 16215
subst 16212 726 1 1739 16216
refl 431
law 16218
subst 16211 75 1 16217 16219
subst 16209 5 0 16210 16220
subst 16209 0 123 14101 16221
mp 432 1177 16222
intro 16223
mp 13848 16207 16224
intro 16225
dne 16226
intro 16227
intro 16228
gen 16229
gen 16230
gen 16231
gen 16232
mp 567 16170 16233
intro 16234
mp 465 1177 1177
intro 16236
intro 16237
mp 467 1177 16238
intro 16239
dne 16240
mp 451 16241 1177
= 16208 138
imp 16243 95
imp 4261 16244
imp 16245 95
+ 971 0
= 16247 258
imp 16248 95
imp 13705 16249
imp 16250 95
imp 992 95
imp 2076 16252
+ 515 8
= 16254 259
imp 16255 95
imp 753 16256
imp 16257 95
+ 971 20
= 16259 258
imp 16260 95
imp 14137 16261
imp 16262 95
imp 13886 13933
imp 16263 16264
= 489 4485
imp 16266 95
all 16267
imp 16268 95
+ 12200 123
= 16270 4485
imp 16271 95
imp 16269 16272
imp 16273 95
imp 2529 15404
imp 16275 95
imp 13906 16276
imp 16274 16277
all 16278
* 4485 258
+ 16280 20
= 16281 13718
imp 16282 95
imp 13916 16283
imp 16284 95
imp 4969 530
imp 16286 95
imp 13931 16287
imp 16285 16288
all 16289
all 16290
spec 13962 123 13979
spec 16291 8 16292
spec 16279 0 16293
spec 16265 20 16294
mp 16258 16295 1177
mp 13860 16296 1177
mp 992 1177 1177
intro 16298
intro 16299
mp 16253 16297 16300
intro 16301
dne 16302
subst 16251 8 20 16303 1177
intro 16304
mp 13860 16305 13995
mp 520 1177 16306
intro 16307
gen 16308
mp 13853 1177 16309
intro 16310
dne 16311
intro 16312
mp 13854 16313 14009
intro 16314
mp 4261 16315 14017
intro 16316
mp 4257 14030 1177
mp 13857 16317 16318
intro 16319
mp 458 1177 1177
intro 16321
intro 16322
mp 460 1177 16323
intro 16324
dne 16325
mp 458 16320 16326
intro 16327
mp 455 1177 1177
intro 16329
intro 16330
mp 460 1177 16331
intro 16332
dne 16333
mp 455 16328 16334
intro 16335
mp 461 16336 1177
mp 16246 1177 16337
intro 16338
gen 16339
mp 463 16242 16340
intro 16341
dne 16342
intro 16343
intro 16344
intro 16345
gen 16346
gen 16347
gen 16348
gen 16349
mp 561 16235 16350
intro 16351
= 259 204
imp 16353 95
all 16354
spec 406 138 1177
spec 13488 138 13493
mp 13482 16357 13503
intro 13993
intro 16359
mp 519 1177 16360
intro 16361
dne 16362
mp 514 16358 16363
mp 749 16356 16364
= 138 20
imp 238 95
imp 16366 16367
imp 16368 95
= 489 9
imp 16370 95
all 16371
imp 16372 95
* 204 138
+ 16374 123
= 16375 258
imp 16376 95
imp 16373 16377
imp 16378 95
* 204 20
+ 16380 8
= 16381 258
imp 16382 95
imp 184 16383
imp 16384 95
= 124 259
imp 16386 95
all 16387
imp 16388 95
= 3309 8
imp 16390 95
all 16391
imp 16392 95
= 11 258
imp 16394 95
all 16395
imp 16396 95
imp 16397 6168
imp 16393 16398
spec 225 138 1177
spec 16399 20 16400
* 9 123
+ 16402 20
= 16403 4485
+ 64 138
= 16405 4485
imp 16406 7731
imp 16404 16407
imp 1058 16408
= 489 408
imp 16410 95
all 16411
imp 16412 95
* 179 8
+ 16414 123
= 16415 13718
* 179 0
+ 16417 259
= 16418 13718
imp 16419 215
imp 16416 16420
imp 16413 16421
all 16422
= 4334 488
imp 16424 95
all 16425
imp 16426 95
* 408 8
+ 16428 138
= 16429 13938
+ 413 20
= 16431 13938
imp 16432 215
imp 16430 16433
imp 16427 16434
all 16435
all 16436
= 496 13963
= 499 13963
imp 16439 215
imp 16438 16440
imp 494 16441
all 16442
all 16443
all 16444
v n11
= 496 16446
= 499 16446
imp 16448 215
imp 16447 16449
imp 494 16450
all 16451
all 16452
all 16453
all 16454
spec 508 258 1177
spec 16455 0 16456
spec 16445 8 16457
spec 16437 123 16458
spec 16423 20 16459
spec 16409 138 16460
mp 184 16461 1177
mp 16382 16462 1177
mp 16376 16463 1177
mp 7285 16401 16464
= 4334 179
imp 16466 95
all 16467
imp 16468 95
* 9 259
+ 16470 138
= 16471 4485
+ 64 20
= 16473 4485
imp 16474 16397
imp 16472 16475
imp 16469 16476
= 12131 408
imp 16478 95
all 16479
imp 16480 95
+ 16414 259
= 16482 13718
+ 16417 123
= 16484 13718
imp 16485 215
imp 16483 16486
imp 16481 16487
all 16488
s 4485
+ 16490 0
= 16491 488
imp 16492 95
all 16493
imp 16494 95
+ 16428 258
= 16496 13938
imp 16497 16433
imp 16495 16498
all 16499
all 16500
spec 16445 123 16457
spec 16501 8 16502
spec 16489 138 16503
spec 16477 20 16504
mp 16373 16505 1177
mp 16376 16506 1177
mp 16382 16507 1177
mp 16389 16465 16508
mp 16366 1177 16509
+ 16374 8
= 16375 16511
= 12363 45
imp 16513 16366
= 12864 16
imp 16515 2529
all 16516
spec 49 123 1177
spec 16517 8 16518
spec 16514 16374 16519
= 16471 0
= 4485 0
= 16403 16473
refl 138
law 16524
subst 13443 138 20 16509 16525
refl 16381
law 16527
subst 16523 20 138 16526 16528
= 0 16403
subst 16530 16381 258 1177 16528
subst 16522 16381 16511 16529 16531
subst 16521 258 16511 16532 1177
mp 16512 16520 16533
mp 238 16510 16534
intro 16535
intro 16536
mp 16382 1177 1177
intro 16538
intro 16539
mp 16384 1177 16540
intro 16541
dne 16542
mp 16382 16537 16543
intro 16544
mp 184 1177 1177
intro 16546
intro 16547
mp 16384 1177 16548
intro 16549
dne 16550
mp 184 16545 16551
intro 16552
+ 12391 20
= 16554 4485
imp 16555 95
imp 10065 16556
imp 16557 95
subst 16558 259 204 1177 1177
mp 16385 16553 16559
intro 16560
mp 16376 1177 1177
intro 16562
intro 16563
mp 16378 1177 16564
intro 16565
dne 16566
mp 16376 16561 16567
intro 16568
mp 16373 1177 1177
intro 16570
intro 16571
mp 16378 1177 16572
intro 16573
dne 16574
mp 16373 16569 16575
intro 16576
+ 12242 138
= 16578 4485
imp 16579 95
imp 4338 16580
imp 16581 95
subst 16582 259 204 1177 1177
mp 16379 16577 16583
mp 16369 1177 16584
intro 16585
gen 16586
mp 16355 16365 16587
intro 16588
dne 16589
intro 16590
intro 16591
gen 16592
gen 16593
gen 16594
gen 16595
gen 16596
gen 16597
mp 540 16352 16598
intro 16599
+ 12122 138
s 16601
+ 16602 0
= 16603 16601
imp 16604 95
all 16605
imp 16606 95
spec 192 496 1177
* 490 8
+ 16609 123
+ 16610 0
= 16611 16601
imp 16612 95
all 16613
imp 16614 95
= 16603 16610
imp 16616 95
all 16617
imp 16618 95
* 4412 123
+ 16620 259
s 16621
+ 16622 0
+ 12136 138
= 16623 16624
imp 16625 95
all 16626
imp 16627 95
+ 16624 0
= 16629 8
imp 16630 95
all 16631
imp 16632 95
= 16623 8
imp 16634 95
all 16635
imp 16636 95
imp 16633 16637
imp 16628 16638
* 16490 138
+ 16640 258
s 16641
+ 16642 0
= 16643 20
imp 16644 95
all 16645
imp 16646 95
= 16643 8
imp 16648 95
all 16649
imp 16650 95
imp 119 16651
imp 16647 16652
all 16653
s 496
spec 136 16655 1177
spec 16654 499 16656
spec 16639 496 16657
+ 12122 490
+ 16659 0
= 16660 16610
imp 16661 95
all 16662
imp 16663 95
= 16603 16659
imp 16665 95
all 16666
imp 16667 95
+ 16620 4412
= 16623 16669
imp 16670 95
all 16671
imp 16672 95
+ 16669 0
= 16674 8
imp 16675 95
all 16676
imp 16677 95
imp 16678 16637
imp 16673 16679
+ 495 488
spec 16654 16681 16656
spec 16680 499 16682
+ 12122 488
+ 16684 0
= 16685 16659
imp 16686 95
all 16687
imp 16688 95
= 16603 16684
imp 16690 95
all 16691
imp 16692 95
+ 16620 490
= 16623 16694
imp 16695 95
all 16696
imp 16697 95
+ 16694 0
= 16699 8
imp 16700 95
all 16701
imp 16702 95
imp 16703 16637
imp 16698 16704
+ 495 408
spec 16654 16706 16656
spec 16705 16681 16707
= 16655 16706
= 16602 0
imp 16710 16637
spec 121 16655 1177
spec 16711 16706 16712
= 0 16684
addS 495 123
law 16715
refl 16706
law 16717
subst 16714 16706 16655 16716 16718
mp 16709 16713 16719
mp 16693 16708 16720
= 12123 12122
imp 16722 95
all 16723
imp 16724 95
+ 16620 0
= 16726 16620
imp 16727 95
all 16728
imp 16729 95
+ 16620 8
= 16699 16731
imp 16732 95
all 16733
imp 16734 95
imp 4338 16735
imp 16730 16736
+ 16640 0
= 16738 16640
imp 16739 95
all 16740
imp 16741 95
+ 16640 20
+ 16743 0
+ 16640 8
= 16744 16745
imp 16746 95
all 16747
imp 16748 95
imp 119 16749
imp 16742 16750
all 16751
s 13718
* 16753 259
+ 16754 0
= 16755 123
imp 16756 95
all 16757
imp 16758 95
+ 16754 20
+ 16760 0
= 16761 146
imp 16762 95
all 16763
imp 16764 95
imp 119 16765
imp 16759 16766
all 16767
all 16768
spec 155 495 1177
spec 16769 495 16770
spec 16752 408 16771
spec 16737 488 16772
spec 103 495 1177
mp 16725 16773 16774
mp 494 16775 1177
mp 16689 16721 16776
mp 16668 16683 16777
+ 16609 0
= 16779 16610
imp 16780 95
all 16781
imp 16782 95
= 16660 16609
imp 16784 95
all 16785
imp 16786 95
= 16674 12136
imp 16788 95
all 16789
imp 16790 95
= 12137 8
imp 16792 95
all 16793
imp 16794 95
imp 16795 16678
imp 16791 16796
+ 16640 16490
+ 16798 0
= 16799 20
imp 16800 95
all 16801
imp 16802 95
= 16799 8
imp 16804 95
all 16805
imp 16806 95
imp 119 16807
imp 16803 16808
all 16809
spec 136 16681 1177
spec 16810 498 16811
spec 16797 499 16812
* 490 179
+ 16814 0
= 16815 16609
imp 16816 95
all 16817
imp 16818 95
= 16660 16814
imp 16820 95
all 16821
imp 16822 95
* 4412 408
= 16674 16824
imp 16825 95
all 16826
imp 16827 95
+ 16824 0
= 16829 8
imp 16830 95
all 16831
imp 16832 95
imp 16833 16678
imp 16828 16834
* 488 9
spec 16810 16836 16811
spec 16835 498 16837
= 16681 16836
= 16659 0
imp 16840 16678
spec 121 16681 1177
spec 16841 16836 16842
= 0 16814
mulS 488 8
law 16845
refl 16836
law 16847
subst 16844 16836 16681 16846 16848
mp 16839 16843 16849
mp 16823 16838 16850
= 4334 490
imp 16852 95
all 16853
imp 16854 95
= 12131 4412
imp 16856 95
all 16857
imp 16858 95
* 4412 8
= 16829 16860
imp 16861 95
all 16862
imp 16863 95
imp 10065 16864
imp 16859 16865
= 16491 16490
imp 16867 95
all 16868
imp 16869 95
* 16490 20
+ 16871 0
* 16490 8
= 16872 16873
imp 16874 95
all 16875
imp 16876 95
imp 119 16877
imp 16870 16878
all 16879
+ 16753 0
= 16881 123
imp 16882 95
all 16883
imp 16884 95
* 16753 20
+ 16886 0
= 16887 159
imp 16888 95
all 16889
imp 16890 95
imp 119 16891
imp 16885 16892
all 16893
all 16894
spec 168 488 1177
spec 16895 488 16896
spec 16880 9 16897
spec 16866 0 16898
spec 103 488 1177
mp 16855 16899 16900
mp 197 16901 1177
mp 16819 16851 16902
mp 16787 16813 16903
= 499 499
spec 16781 20 1177
refl 499
law 16907
mp 16905 16906 16908
intro 16909
mp 16783 16904 16910
mp 16664 16778 16911
mp 16619 16658 16912
= 499 496
= 16610 0
imp 16915 16633
spec 121 499 1177
spec 16916 496 16917
= 0 16601
refl 496
law 16920
subst 16919 496 259 1177 16921
subst 16915 259 496 16922 1177
mp 16914 16918 16923
mp 16615 16913 16924
mp 16607 16608 16925
intro 16926
imp 215 95
spec 232 0 1177
spec 231 8 16929
mp 16928 16930 1177
mp 197 16927 16931
intro 16932
dne 16933
intro 16934
intro 16935
intro 16936
gen 16937
gen 16938
gen 16939
gen 16940
gen 16941
gen 16942
mp 509 16600 16943
intro 16944
imp 16048 95
imp 529 95
all 16947
imp 16948 95
imp 4257 16949
imp 16950 95
imp 4274 16951
imp 16952 95
imp 16953 95
all 16954
imp 16955 95
spec 16954 8 1177
imp 461 16183
imp 529 16112
all 16959
imp 15914 16126
all 16961
all 16962
spec 472 123 1177
spec 16963 20 16964
spec 16960 8 16965
spec 16958 0 16966
mp 435 16967 1177
mp 468 16957 16968
intro 16969
mp 16956 1177 16970
intro 16971
gen 16972
mp 437 1177 16973
intro 16974
dne 16975
mp 16946 1177 16976
intro 16977
gen 16978
mp 440 15876 16979
intro 16980
dne 16981
mp 485 1177 16982
intro 16983
imp 202 2764
+ 4300 0
= 16986 20
imp 16987 95
imp 230 16988
imp 16989 95
imp 16990 95
all 16991
imp 16992 95
imp 405 16993
imp 16994 95
imp 16985 16995
imp 16996 95
spec 483 1 1177
mp 16985 1177 4297
mp 16994 16999 15974
intro 17000
mp 16997 16998 17001
intro 17002
mp 485 1177 17003
intro 17004
mp 203 16984 17005
intro 17006
dne 17007
gen 17008
gen 17009
mp 487 16945 17010
intro 17011
mp 447 1177 16012
spec 462 0 1177
mp 435 17014 1177
intro 17015
intro 17016
mp 465 17013 17017
intro 17018
intro 17019
gen 17020
gen 17021
gen 17022
gen 17023
mp 473 17012 17024
intro 17025
spec 406 0 1177
mp 405 17027 1177
imp 16042 95
all 17029
imp 17030 95
imp 16055 95
all 17032
imp 17033 95
imp 1172 95
all 17035
imp 17036 95
+ 16417 8
= 17038 138
imp 17039 95
all 17040
imp 17041 95
imp 17042 95
imp 17037 17043
imp 17044 95
imp 17045 95
all 17046
spec 425 0 1177
spec 424 20 17048
= 10 488
imp 17050 95
all 17051
imp 17052 95
+ 16428 0
= 17054 259
imp 17055 95
imp 17053 17056
imp 17057 95
imp 17058 95
all 17059
imp 17060 95
imp 17061 95
all 17062
imp 17063 95
= 10 490
imp 17065 95
all 17066
imp 17067 95
+ 495 0
= 17069 258
imp 17070 95
imp 17068 17071
imp 17072 95
imp 17073 95
all 17074
imp 17075 95
imp 17076 95
all 17077
imp 17078 95
spec 17077 0 1177
= 180 408
imp 17081 95
all 17082
imp 17083 95
imp 17084 17040
imp 17085 95
spec 17059 8 1177
mp 17084 1177 1177
mp 17039 17088 1177
intro 17089
mp 17086 17087 17090
intro 17091
mp 17061 17080 17092
intro 17093
mp 17079 1177 17094
intro 17095
gen 17096
mp 17041 1177 17097
intro 17098
dne 17099
intro 17100
mp 17042 1177 1177
intro 17102
intro 17103
mp 17044 1177 17104
intro 17105
dne 17106
mp 17042 17101 17107
intro 17108
mp 17037 1177 1177
intro 17110
intro 17111
mp 17044 1177 17112
intro 17113
dne 17114
mp 17037 17109 17115
intro 17116
mp 17045 17117 1177
mp 17064 1177 17118
intro 17119
gen 17120
mp 17047 17049 17121
intro 17122
dne 17123
subst 17034 204 8 9696 17124
mp 17031 1177 17125
intro 17126
gen 17127
mp 207 17028 17128
intro 17129
dne 17130
intro 17131
gen 17132
gen 17133
mp 444 17026 17134
intro 17135
= 414 179
imp 17137 95
all 17138
imp 17139 95
imp 17140 95
imp 412 17141
imp 17142 95
imp 17143 95
all 17144
imp 17145 95
imp 424 17146
all 17147
= 17038 1
imp 17149 95
all 17150
imp 17151 95
imp 17152 95
imp 17037 17153
imp 17154 95
imp 17155 95
all 17156
imp 17157 95
ind 424
+ 64 1
= 17160 1
imp 17161 95
all 17162
imp 17163 95
imp 17164 95
imp 286 17165
imp 17166 95
spec 17156 1 1177
spec 286 0 1177
mp 286 1177 17169
* 204 1
+ 17171 1
= 17172 1
spec 17162 1 1177
* 9 1
+ 17175 1
= 17176 0
mul0 204
law 17178
add0 17171
law 17180
subst 17177 17171 1 17179 17181
mp 17173 17174 17182
intro 17183
mp 17164 17170 17184
intro 17185
mp 17167 17168 17186
intro 17187
mp 17158 17159 17188
+ 498 8
= 17190 408
imp 17191 95
all 17192
imp 17193 95
imp 17194 95
imp 17053 17195
imp 17196 95
imp 17197 95
all 17198
imp 17199 95
mp 418 1177 1177
intro 17201
intro 17202
mp 420 1177 17203
intro 17204
dne 17205
* 490 0
+ 17207 8
= 17208 488
imp 17209 95
all 17210
imp 17211 95
imp 17212 95
imp 17068 17213
imp 17214 95
imp 17215 95
all 17216
imp 17217 95
= 9 408
imp 17219 95
= 7316 488
imp 17221 95
all 17222
imp 17223 95
+ 498 179
= 17225 408
imp 17226 95
all 17227
imp 17228 95
imp 17229 95
imp 17224 17230
imp 17231 95
spec 17216 9 1177
= 180 488
imp 17234 95
all 17235
imp 17236 95
imp 2675 95
imp 17238 7325
imp 10065 17239
spec 221 9 1177
spec 17240 408 17241
mp 17237 17242 1177
mp 17220 17243 1177
mp 17224 1177 17244
+ 413 9
= 17246 179
spec 17227 0 1177
+ 495 179
= 17249 0
s 414
+ 495 20
s 17252
= 17253 204
refl 17251
law 17255
subst 17254 414 20 1177 17256
addS 413 8
law 17258
subst 17250 17251 179 17257 17259
mp 17247 17248 17260
intro 17261
mp 17229 17245 17262
intro 17263
mp 17232 17233 17264
intro 17265
mp 17218 1177 17266
intro 17267
+ 498 1
= 17269 408
imp 17270 95
all 17271
imp 17272 95
imp 17273 95
imp 13486 17274
imp 17275 95
spec 17216 1 1177
spec 286 123 1177
mp 13486 1177 17278
* 408 204
+ 17280 1
= 17281 179
spec 17271 204 1177
+ 16836 1
= 17284 0
+ 413 408
= 16681 0
+ 70 0
+ 70 179
= 17288 17289
= 0 488
= 0 179
refl 9
law 17293
subst 17292 9 408 1177 17294
refl 408
law 17296
subst 17291 408 9 17295 17297
+ 64 9
refl 17299
law 17300
subst 17290 9 408 17298 17301
subst 17287 17246 179 17260 17302
mulS 408 0
law 17304
add0 17280
law 17306
subst 17285 17280 17286 17305 17307
subst 17285 17286 179 17303 17308
mp 17282 17283 17309
intro 17310
mp 17273 17279 17311
intro 17312
mp 17276 17277 17313
intro 17314
mp 17218 1177 17315
intro 17316
mp 17220 17268 17317
intro 17318
dne 17319
mp 17218 1177 17320
intro 17321
gen 17322
mp 417 17206 17323
intro 17324
dne 17325
intro 17326
mp 412 1177 1177
intro 17328
intro 17329
mp 420 1177 17330
intro 17331
dne 17332
mp 412 17327 17333
mp 17200 1177 17334
intro 17335
gen 17336
mp 423 1177 17337
intro 17338
dne 17339
intro 17340
gen 17341
mp 17148 17189 17342
gen 17343
mp 426 17136 17344
intro 17345
spec 209 0 1177
mp 203 17347 15972
intro 17348
gen 17349
mp 407 17346 17350
intro 17351
= 694 15133
imp 17353 95
all 17354
imp 17355 95
imp 17356 95
all 17357
imp 17358 95
= 12752 14164
imp 17360 95
all 17361
imp 17362 95
imp 17363 95
all 17364
imp 17365 95
spec 17364 0 1177
= 381 379
spec 17354 8 1177
+ 138 13876
= 0 17370
refl 379
law 17372
subst 17371 379 381 1177 17373
mp 17368 17369 17374
intro 17375
mp 17356 17367 17376
intro 17377
mp 17366 1177 17378
intro 17379
gen 17380
mp 384 1177 17381
intro 17382
dne 17383
mp 17359 1177 17384
intro 17385
gen 17386
mp 387 1177 17387
intro 17388
dne 17389
intro 17390
gen 17391
gen 17392
gen 17393
mp 401 17352 17394
intro 17395
= 380 123
imp 17397 95
all 17398
imp 17399 95
+ 123 157
= 380 17401
imp 17402 95
all 17403
imp 17404 95
= 380 157
imp 17406 95
all 17407
imp 17408 95
= 266 2789
imp 17410 95
all 17411
imp 17412 95
= 266 138
imp 17414 95
all 17415
imp 17416 95
imp 17413 17417
imp 15334 17418
= 264 21
imp 17420 95
all 17421
imp 17422 95
= 264 20
imp 17424 95
all 17425
imp 17426 95
imp 17423 17427
imp 15375 17428
all 17429
spec 360 123 1177
spec 17430 20 17431
spec 17419 159 17432
= 159 159
spec 17407 8 1177
refl 159
law 17436
mp 17434 17435 17437
intro 17438
mp 17409 17433 17439
= 339 362
spec 17403 0 1177
= 378 0
= 0 17401
refl 362
law 17445
subst 17444 362 363 1177 17446
+ 1 378
= 0 17448
= 17448 0
+ 1 12391
spec 6 12391 1177
= 17448 5
= 380 12247
spec 72 123 1177
spec 17454 0 17455
refl 363
law 17457
subst 17453 339 12391 17456 17458
subst 17450 17451 12391 17452 17459
subst 17449 363 12391 17460 17458
subst 17443 12391 363 17461 17456
subst 17443 363 362 17447 17462
mp 17441 17442 17463
intro 17464
mp 17405 17440 17465
mp 17400 1177 17466
intro 17467
gen 17468
mp 366 1177 17469
intro 17470
dne 17471
mp 343 1177 17472
intro 17473
gen 17474
mp 369 1177 17475
intro 17476
dne 17477
intro 17478
gen 17479
gen 17480
mp 377 17396 17481
intro 17482
= 339 15162
imp 17484 95
all 17485
imp 17486 95
= 380 20
imp 17488 95
all 17489
imp 17490 95
= 380 21
imp 17492 95
all 17493
imp 17494 95
imp 17495 13817
imp 17491 17496
= 266 20
imp 17498 95
all 17499
imp 17500 95
= 266 21
imp 17502 95
all 17503
imp 17504 95
imp 17505 15334
imp 17501 17506
all 17507
spec 355 20 1177
spec 17508 0 17509
spec 17497 8 17510
mp 351 17511 1177
spec 15114 0 16146
subst 13817 11 16 17513 1177
mp 17487 17512 17514
intro 17515
intro 17516
gen 17517
gen 17518
gen 17519
mp 361 17483 17520
intro 17521
= 380 240
imp 17523 95
all 17524
= 266 123
imp 17526 95
all 17527
imp 17528 95
= 2796 138
imp 17530 95
all 17531
imp 17532 95
spec 98 138 1177
subst 15375 1 20 16008 17534
intro 17535
= 124 1
imp 17537 95
all 17538
imp 17539 95
spec 337 20 1177
+ 1 138
= 12787 17542
imp 17543 95
all 17544
imp 17545 95
= 12790 1678
imp 17547 95
all 17548
imp 17549 95
= 139 1
imp 17551 95
all 17552
imp 17553 95
imp 17550 17554
+ 2802 0
= 17556 21
imp 17557 95
all 17558
imp 17559 95
imp 17560 15742
all 17561
spec 177 20 1177
spec 17562 1 17563
spec 17555 123 17564
= 2796 17542
imp 17566 95
all 17567
imp 17568 95
= 12787 262
imp 17570 95
all 17571
imp 17572 95
= 15274 2810
imp 17574 95
all 17575
imp 17576 95
= 2811 8
imp 17578 95
all 17579
imp 17580 95
imp 17581 15282
imp 17577 17582
spec 15297 240 15298
spec 17583 1464 17584
= 617 240
= 12760 0
imp 17587 15282
spec 121 617 1177
spec 17588 240 17589
= 0 262
refl 240
law 17592
subst 17591 240 617 12805 17593
mp 17586 17590 17594
mp 17573 17585 17595
= 139 17542
imp 17597 95
all 17598
imp 17599 95
= 2811 259
imp 17601 95
all 17602
imp 17603 95
imp 12043 17581
imp 17604 17605
+ 260 0
= 17607 20
imp 17608 95
all 17609
imp 17610 95
= 17607 8
imp 17612 95
all 17613
imp 17614 95
imp 119 17615
imp 17611 17616
all 17617
spec 136 240 1177
spec 17618 123 17619
spec 17606 1464 17620
mp 17533 17621 1177
= 123 1464
imp 2080 12043
spec 121 123 1177
spec 17624 1464 17625
= 0 17542
refl 1464
law 17628
subst 17627 1464 123 4981 17629
mp 17623 17626 17630
mp 17600 17622 17631
mp 17569 17596 17632
mp 17546 17565 17633
mp 17540 17541 17634
mp 445 17536 17635
intro 17636
= 13882 138
imp 17638 95
all 17639
imp 17640 95
= 2796 615
imp 17642 95
all 17643
imp 17644 95
= 2811 12738
imp 17646 95
all 17647
imp 17648 95
+ 12738 0
= 17650 8
imp 17651 95
all 17652
imp 17653 95
imp 17654 17581
imp 17649 17655
spec 17618 380 17619
spec 17656 123 17657
= 240 380
= 262 0
imp 17660 17581
spec 121 240 1177
spec 17661 380 17662
= 0 615
refl 380
law 17665
subst 17664 380 240 1177 17666
mp 17659 17663 17667
mp 17645 17658 17668
= 15841 138
imp 17670 95
all 17671
imp 17672 95
= 13882 13876
imp 17674 95
all 17675
imp 17676 95
= 17650 13896
imp 17678 95
all 17679
imp 17680 95
+ 13896 0
= 17682 8
imp 17683 95
all 17684
imp 17685 95
imp 17686 17654
imp 17681 17687
+ 12980 0
= 17689 20
imp 17690 95
all 17691
imp 17692 95
= 17689 8
imp 17694 95
all 17695
imp 17696 95
imp 119 17697
imp 17693 17698
all 17699
spec 136 380 1177
spec 17700 378 17701
spec 17688 123 17702
= 3309 258
imp 17704 95
all 17705
imp 17706 95
= 17650 779
imp 17708 95
all 17709
imp 17710 95
imp 119 17711
imp 17707 17712
= 14933 4485
imp 17714 95
all 17715
imp 17716 95
+ 14647 0
= 17718 12333
imp 17719 95
all 17720
imp 17721 95
imp 119 17722
imp 17717 17723
all 17724
= 14988 123
imp 17726 95
all 17727
imp 17728 95
+ 14644 0
= 17730 159
imp 17731 95
all 17732
imp 17733 95
imp 119 17734
imp 17729 17735
all 17736
all 17737
spec 168 138 1177
spec 17738 138 17739
spec 17725 0 17740
spec 17713 8 17741
spec 103 138 1177
mp 15318 17742 17743
imp 15225 15073
spec 217 8 1177
spec 17745 0 17746
mp 211 17747 1177
mp 215 17744 17748
mp 17677 17703 17749
= 378 123
= 13876 0
imp 17752 17686
spec 121 378 1177
spec 17753 123 17754
mp 17751 17755 1177
mp 17673 17750 17756
mp 17641 17669 17757
mp 17533 17637 17758
mp 17529 1177 17759
intro 17760
= 264 138
imp 17762 95
all 17763
imp 17764 95
spec 17763 0 1177
= 15133 262
= 12803 12363
= 779 138
imp 17768 17769
+ 0 14647
= 17771 16
= 14647 8
imp 17772 17773
all 17774
spec 49 266 1177
spec 17775 123 17776
spec 17770 138 17777
= 780 0
+ 13876 266
+ 13896 779
= 17781 0
* 259 28
* 258 146
= 17784 0
= 17784 264
refl 17783
law 17787
subst 17786 28 8 1177 17788
subst 17785 615 262 1177 17789
= 0 17784
* 258 124
+ 13896 264
= 17792 17793
spec 12357 20 12358
spec 17794 0 17795
subst 17791 17783 17780 17796 17788
subst 17782 17783 262 17790 17797
= 780 12803
= 0 13896
refl 13876
law 17801
subst 17800 13876 138 1177 17802
refl 15133
law 17804
subst 17799 138 13876 17803 17805
subst 17779 17780 262 17798 17806
mp 17767 17778 17807
mp 17526 17766 17808
intro 17809
mp 17765 1177 17810
intro 17811
gen 17812
mp 118 1177 17813
intro 17814
dne 17815
mp 17529 1177 17816
intro 17817
mp 211 17761 17818
intro 17819
dne 17820
mp 17529 1177 17821
intro 17822
gen 17823
mp 17525 1177 17824
intro 17825
dne 17826
mp 17491 1177 17827
intro 17828
gen 17829
mp 342 1177 17830
intro 17831
dne 17832
intro 17833
intro 17834
gen 17835
gen 17836
gen 17837
mp 356 17522 17838
intro 17839
spec 225 0 1177
spec 224 1 17841
mp 336 17842 1177
mp 108 17843 15757
intro 17844
gen 17845
mp 338 17840 17846
intro 17847
spec 4110 0 1177
= 897 0
subst 568 8 318 1177 7682
* 1874 0
* 1874 8
= 17853 0
+ 61 61
+ 1288 1288
= 17856 0
+ 0 61
+ 8 1288
= 17859 11
refl 17858
law 17861
subst 17860 61 0 1750 17862
+ 0 1288
= 17856 17864
refl 17855
law 17866
subst 17865 61 0 1750 17867
subst 17857 17858 318 17863 17868
= 17852 17855
* 2676 0
+ 61 65
= 17871 17872
all 17873
spec 86 57 1177
spec 17874 57 17875
spec 17870 0 17876
subst 17854 17855 318 17869 17877
= 897 70
refl 300
law 17880
subst 17879 288 1874 4002 17881
subst 17850 17852 318 17878 17882
subst 17850 318 8 17851 17883
mp 323 17849 17884
intro 17885
mp 4112 1177 17886
intro 17887
gen 17888
mp 321 1177 17889
intro 17890
dne 17891
intro 17892
mp 327 1177 17893
spec 908 0 1177
= 0 897
subst 17896 300 8 1177 17881
subst 239 300 318 17883 17897
mp 319 17895 17898
intro 17899
mp 910 1177 17900
intro 17901
gen 17902
mp 325 1177 17903
intro 17904
dne 17905
intro 17906
mp 328 17894 17907
intro 17908
gen 17909
mp 332 17848 17910
intro 17911
spec 224 57 17841
mp 1033 17913 3952
mp 405 17914 15762
intro 17915
intro 17916
gen 17917
gen 17918
mp 317 17912 17919
intro 17920
gen 15998
mp 287 17921 17922
intro 17923
+ 1010 0
= 17925 953
imp 17926 95
all 17927
imp 17928 95
= 12790 21
imp 17930 95
all 17931
imp 17932 95
imp 17933 15255
all 17934
spec 177 8 1177
spec 17935 0 17936
spec 175 57 17937
= 180 953
imp 17939 95
all 17940
imp 17941 95
= 17925 179
imp 17943 95
all 17944
imp 17945 95
+ 1013 0
= 17947 408
imp 17948 95
all 17949
imp 17950 95
= 17947 8
imp 17952 95
all 17953
imp 17954 95
imp 10065 17955
imp 17951 17956
+ 0 57
+ 3827 0
= 17959 20
imp 17960 95
all 17961
imp 17962 95
= 17959 8
imp 17964 95
all 17965
imp 17966 95
imp 119 17967
imp 17963 17968
all 17969
spec 136 953 1177
spec 17970 9 17971
spec 17957 17958 17972
= 953 9
= 1010 0
imp 17975 17955
spec 121 953 1177
spec 17976 9 17977
spec 15114 57 16146
s 1684
s 2103
= 17981 204
refl 17980
law 17983
subst 17982 1684 8 1686 17984
addS 8 1
law 17986
subst 17975 17980 9 17985 17987
refl 953
law 17989
subst 1011 953 9 17988 17990
subst 2675 953 2676 17979 17991
subst 17292 9 2676 17992 17294
subst 17975 2676 9 17993 17979
mp 17974 17978 17994
mp 17946 17973 17995
= 10 953
imp 17997 95
all 17998
imp 17999 95
imp 197 10065
imp 1058 18001
spec 15109 204 15110
spec 18002 17958 18003
mp 184 18004 1177
= 204 17958
spec 9693 17958 9694
= 0 953
spec 18 0 1177
spec 17 57 18009
refl 17958
law 18011
subst 18008 17958 248 18010 18012
= 953 0
s 2
= 17980 204
refl 18015
law 18017
subst 18016 2 0 1727 18018
addS 0 1
law 18020
subst 18014 18015 204 18019 18021
subst 18008 17958 204 18022 18012
subst 3575 17958 248 18010 18023
subst 3575 248 17958 18013 18024
mp 18006 18007 18025
mp 18000 18005 18026
mp 17942 17996 18027
mp 17929 17938 18028
intro 18029
gen 18030
gen 18031
mp 282 17924 18032
intro 18033
+ 12333 259
+ 779 138
+ 18035 18036
= 18037 0
* 260 0
+ 18039 262
+ 4485 258
* 18041 8
+ 18042 2810
= 18043 0
+ 76 262
+ 159 2810
= 18046 12207
refl 18045
law 18048
subst 18047 262 8 1177 18049
+ 70 2810
= 18043 18051
refl 18040
law 18053
subst 18052 260 20 1177 18054
subst 18044 18045 269 18050 18055
+ 12229 12760
+ 12242 18057
= 0 18043
+ 12242 12229
+ 18060 12760
+ 12244 14787
+ 18062 0
+ 14787 0
+ 12244 18064
= 18063 18065
spec 12830 12229 12831
spec 18066 12760 18067
+ 18060 262
+ 18062 2810
= 18070 18063
spec 12865 123 12866
refl 18069
law 18073
subst 18071 262 12760 18072 18074
+ 0 2810
= 18043 18076
= 18042 0
* 15285 0
+ 258 4485
* 18080 8
= 18081 0
+ 266 264
+ 779 12333
= 18084 0
+ 12242 264
+ 12244 12333
= 18087 12765
= 12354 14660
spec 72 258 1177
spec 18089 0 18090
refl 18086
law 18092
subst 18088 264 12229 18091 18093
+ 0 12333
= 18084 18095
refl 18083
law 18097
subst 18096 266 12242 12282 18098
subst 18085 18086 18060 18094 18099
* 18080 0
+ 264 12354
= 18101 18102
+ 4485 8
* 18104 0
+ 12354 65
= 18105 18106
all 18107
spec 86 259 1177
spec 18108 258 18109
spec 18103 0 18110
subst 18082 18083 18060 18100 18111
= 18042 70
spec 14935 259 14936
refl 18039
law 18115
subst 18113 260 15285 18114 18116
subst 18078 18079 18060 18112 18117
subst 18077 18039 18060 18118 18054
subst 18044 18069 18061 18075 18119
subst 18044 18061 18058 18068 18120
subst 18059 18040 18058 18121 18054
+ 12229 138
+ 18123 12763
+ 14791 12813
= 18125 0
+ 12242 12760
+ 12229 18127
+ 14787 12765
= 18129 18065
+ 14793 11
+ 8 14801
= 18131 18132
all 18133
spec 37 12229 1177
spec 18134 12242 18135
spec 18130 12760 18136
+ 138 12763
+ 12229 18138
+ 259 12813
+ 14787 18140
= 18141 18064
= 18140 0
+ 12242 262
+ 12244 2810
= 18145 12765
refl 18144
law 18147
subst 18146 262 12760 18072 18148
+ 259 12765
+ 12244 3295
= 18150 18151
spec 14690 12242 14691
spec 18152 123 18153
subst 18143 18144 18127 18149 18154
refl 18139
law 18156
subst 18142 18138 18127 18155 18157
+ 14791 0
+ 14787 3295
= 18159 18160
+ 14793 8
+ 18162 0
= 18163 18131
all 18164
spec 26 12229 1177
spec 18165 138 18166
spec 18161 12763 18167
subst 18126 18139 18128 18158 18168
subst 18126 18128 18058 18137 18169
+ 18123 267
+ 14791 18036
= 18172 18159
= 18036 12363
refl 267
law 18175
subst 18174 266 12242 12282 18176
refl 18171
law 18178
subst 18173 267 12763 18177 18179
+ 0 18036
= 18037 18181
= 18035 12864
refl 265
law 18184
subst 18183 264 12229 18091 18185
refl 268
law 18187
subst 18182 265 18123 18186 18188
subst 18038 18171 18124 18180 18189
subst 18038 18124 18058 18170 18190
subst 18038 18058 18040 18122 18191
subst 18038 18040 269 18056 18192
intro 18193
intro 18194
gen 18195
gen 18196
gen 18197
gen 18198
gen 18199
gen 18200
gen 18201
mp 279 18034 18202
intro 18203
+ 1305 8
= 0 18205
= 18205 0
= 18205 16
refl 252
law 18209
subst 18208 251 1 1694 18210
subst 18207 5 0 16210 18211
subst 18206 252 0 18212 18210
subst 239 0 252 18213 1177
intro 18214
gen 18215
gen 18216
gen 18217
mp 257 18204 18218
intro 18219
gen 18024
mp 250 18220 18221
intro 18222
= 617 28
refl 15162
law 18225
subst 18224 20 0 1177 18226
= 262 12835
subst 18228 123 8 1177 17593
subst 17660 15162 11 18227 18229
intro 18230
intro 18231
gen 18232
gen 18233
gen 18234
gen 18235
mp 247 18223 18236
intro 18237
mp 197 1177 16931
intro 18239
dne 18240
intro 18241
gen 18242
gen 18243
mp 237 18238 18244
intro 18245
imp 290 95
spec 221 0 1177
spec 220 8 18248
mp 215 18249 17748
subst 290 0 8 1177 4198
mp 115 8512 18251
mp 119 1177 18252
intro 18253
mp 18247 18250 18254
intro 18255
gen 18256
gen 18257
mp 233 18246 18258
intro 18259
spec 15109 0 15110
spec 15164 8 18261
imp 530 10065
imp 132 18263
spec 221 8 1177
spec 18264 0 18265
mp 119 18266 1177
mp 198 18267 1177
mp 197 18262 18268
mp 215 18269 1177
mp 15189 15190 18270
intro 18271
dne 18272
intro 18273
intro 18274
gen 18275
gen 18276
mp 226 18260 18277
intro 18278
mp 203 17347 1177
spec 12105 0 1177
+ 488 8
= 18282 0
= 0 144
refl 146
law 18285
subst 18284 146 20 1177 18286
subst 541 20 146 18287 6320
= 18282 139
+ 57 12835
+ 123 204
+ 138 9
= 0 18292
= 18292 0
+ 123 248
+ 138 2676
= 18296 0
+ 57 124
+ 57 2789
= 18299 248
spec 12781 0 12782
refl 18298
law 18302
subst 18300 124 12835 18301 18303
+ 138 248
+ 57 139
= 18305 18306
+ 259 11
+ 8 3295
= 18308 18309
all 18310
spec 37 123 1177
spec 18311 57 18312
spec 18307 0 18313
subst 18297 18298 18290 18304 18314
= 18292 139
refl 18291
law 18317
subst 18316 204 248 18024 18318
subst 18294 18295 18290 18315 18319
subst 18293 18291 18290 18320 18318
+ 1892 0
+ 2081 8
= 18323 0
+ 2081 0
= 18325 18306
+ 2676 0
+ 57 11
= 18327 18328
all 18329
spec 26 57 1177
spec 18330 123 18331
spec 18326 0 18332
subst 18324 18298 18290 18304 18333
= 18282 16
spec 12781 57 12782
= 0 3827
= 3827 0
s 4992
s 15536
= 18340 204
refl 18339
law 18342
subst 18341 4992 123 4994 18343
addS 123 1
law 18345
subst 18338 18339 408 18344 18346
refl 1013
law 18348
subst 18337 1013 408 18347 18349
subst 1929 1013 1892 18336 18350
refl 510
law 18352
subst 18335 408 1892 18351 18353
subst 18283 18322 18290 18334 18354
subst 18283 18290 18291 18321 18355
subst 18289 204 8 9696 18356
subst 18283 146 20 18288 18357
mp 10511 18281 18358
intro 18359
mp 12107 1177 18360
intro 18361
gen 18362
mp 207 18280 18363
intro 18364
dne 18365
mp 10514 1177 18366
intro 18367
= 123 124
subst 18369 1 0 15411 15417
subst 2076 28 8 1177 18370
mp 40 1177 18371
intro 18372
dne 18373
mp 10514 1177 18374
intro 18375
mp 203 18368 18376
intro 18377
dne 18378
mp 10514 1177 18379
intro 18380
gen 18381
mp 118 1177 18382
intro 18383
dne 18384
intro 18385
intro 18386
gen 18387
gen 18388
mp 222 18279 18389
intro 18390
imp 234 1086
all 18392
imp 217 18393
all 18394
imp 108 95
imp 18396 336
all 18397
ind 217
mp 108 1177 15757
intro 18400
dne 18401
intro 18402
gen 18403
mp 18398 18399 18404
spec 186 0 1177
spec 185 20 18406
imp 3332 95
imp 18408 7731
spec 18409 0 1177
imp 3332 16373
spec 186 20 1177
spec 18411 0 18412
mp 132 18413 1177
subst 7726 204 8 9696 18414
mp 10514 1177 18415
intro 18416
mp 15225 18410 18417
mp 15073 18407 18418
subst 1220 204 8 9696 18419
mp 1049 1177 18420
intro 18421
gen 18422
mp 207 18280 18423
intro 18424
dne 18425
mp 1086 1177 18426
intro 18427
spec 108 9 1177
subst 7330 1 0 15411 18429
mp 1086 1177 18430
intro 18431
mp 203 18428 18432
intro 18433
dne 18434
intro 18435
gen 18436
intro 18437
gen 18438
mp 18395 18405 18439
mp 218 18391 18440
intro 18441
= 204 1
imp 18443 95
= 9 204
imp 18445 95
all 18446
imp 18447 95
imp 18444 18448
imp 209 18449
all 18450
imp 2764 95
= 1 204
imp 18453 95
all 18454
imp 18455 95
imp 18452 18456
ind 209
mp 2764 1177 2770
intro 18459
dne 18460
intro 18461
mp 18457 18458 18462
= 204 204
spec 18446 0 1177
refl 204
law 18466
mp 18464 18465 18467
intro 18468
intro 18469
intro 18470
gen 18471
mp 18451 18463 18472
mp 210 18442 18473
intro 18474
mp 197 18262 1177
mp 215 18476 8937
mp 15189 15190 18477
intro 18478
intro 18479
gen 18480
gen 18481
mp 201 18475 18482
intro 18483
nz 0
law 18485
= 986 1684
+ 0 9
= 18488 2
= 9 1
imp 18489 18490
+ 0 179
= 18492 16
= 179 8
imp 18493 18494
all 18495
spec 49 204 1177
spec 18496 1 18497
spec 18491 8 18498
subst 1198 8 1684 15509 1177
+ 57 16
= 0 1178
+ 1935 8
= 18503 0
+ 57 21
= 18505 248
refl 18328
law 18507
subst 18506 11 16 17513 18508
+ 1935 0
= 18510 5107
spec 18330 8 18331
spec 18511 0 18512
subst 18504 18328 18501 18509 18513
= 1178 16
refl 10
law 18516
subst 18515 9 2676 17992 18517
subst 1198 18327 18501 18514 18518
subst 18502 10 18501 18519 18517
+ 8 248
+ 20 2676
= 18522 0
+ 20 248
= 18524 5107
+ 123 11
+ 8 124
= 18526 18527
all 18528
spec 37 8 1177
spec 18529 57 18530
spec 18525 0 18531
subst 18523 18328 18501 18509 18532
= 3353 28
refl 986
law 18535
subst 18534 204 248 18024 18536
subst 3373 18521 18501 18533 18537
subst 3373 18501 10 18520 18538
subst 3373 10 1684 18500 18539
mp 18487 18499 18540
mp 18443 18486 18541
mp 95 1177 18542
intro 18543
gen 18544
mp 190 1177 18545
intro 18546
dne 18547
intro 18548
gen 18549
mp 193 18484 18550
intro 18551
spec 1056 0 1177
+ 408 8
= 18554 204
subst 568 8 28 15394 7682
= 18554 0
+ 57 45
= 0 4347
+ 45 57
+ 674 57
= 18561 0
+ 0 1935
= 18521 18328
spec 37 0 1177
spec 36 57 18565
spec 18564 20 18566
+ 0 1010
+ 8 1013
= 18569 11
spec 14732 57 14733
refl 18568
law 18572
subst 18570 1010 1935 18571 18573
= 15191 18527
spec 26 0 1177
spec 25 20 18576
spec 18575 57 18577
subst 18562 18568 18563 18574 18578
subst 18562 18563 18558 18567 18579
s 45
= 0 18561
+ 45 1
s 18583
+ 674 1
s 18585
= 18586 204
add0 45
law 18588
refl 18584
law 18590
subst 18587 18583 45 18589 18591
addS 45 1
law 18593
subst 18562 18584 18581 18592 18594
refl 18560
law 18596
subst 18582 18560 18581 18595 18597
= 4347 204
refl 4428
law 18600
subst 18599 28 45 14734 18601
subst 4622 18581 18560 18598 18602
subst 4622 18560 18558 18580 18603
subst 18559 4428 18558 18604 18601
+ 1892 8
= 18606 0
= 5108 248
refl 5107
law 18609
subst 18608 28 45 14734 18610
= 18322 18298
spec 18330 20 18331
spec 18612 0 18613
subst 18607 5107 18558 18611 18614
= 18554 16
= 1013 0
= 18339 204
refl 17981
law 18619
subst 18618 2103 20 2105 18620
addS 20 1
law 18622
subst 18617 17981 179 18621 18623
refl 1010
law 18625
subst 3825 1010 179 18624 18626
subst 1923 1010 1935 18571 18627
refl 180
law 18629
subst 18616 179 1935 18628 18630
subst 18557 18510 18558 18615 18631
subst 18557 18558 4428 18605 18632
subst 18555 28 8 18556 18633
mp 181 18553 18634
intro 18635
mp 1058 1177 18636
intro 18637
gen 18638
mp 118 1177 18639
intro 18640
dne 18641
intro 18642
gen 18643
gen 18644
mp 187 18552 18645
intro 18646
spec 141 0 1177
+ 124 8
= 18649 21
= 12790 124
= 2789 123
imp 18651 18652
= 3300 11
= 2530 8
imp 18654 18655
all 18656
spec 43 124 1177
spec 18657 20 18658
spec 18653 8 18659
+ 2789 20
= 18661 0
+ 0 674
= 0 7268
= 7268 0
+ 614 8
= 18666 0
+ 8 12835
spec 18529 0 18530
spec 35 123 18669
+ 20 2789
= 18671 28
refl 18527
law 18673
subst 18672 124 12835 18301 18674
+ 20 139
= 15200 18676
= 170 18526
all 18678
spec 26 8 1177
spec 18679 123 18680
spec 18677 0 18681
subst 18667 18527 18668 18675 18682
subst 18667 18668 18663 18670 18683
= 7268 16
refl 170
law 18686
subst 18685 146 674 15023 18687
subst 18665 15191 18663 18684 18688
subst 18664 170 18663 18689 18687
+ 12835 8
+ 15078 20
= 18692 0
+ 0 146
+ 8 144
= 18695 11
refl 18694
law 18697
subst 18696 146 674 15023 18698
+ 15078 0
= 18700 12770
spec 25 123 18576
spec 18701 8 18702
subst 18693 18694 18663 18699 18703
= 18661 45
refl 18649
law 18706
subst 18705 124 12835 18301 18707
subst 18662 18691 18663 18704 18708
subst 18662 18663 170 18690 18709
subst 18662 170 21 1177 18710
mp 18650 18660 18711
mp 125 18648 18712
intro 18713
mp 143 1177 18714
intro 18715
gen 18716
mp 173 1177 18717
intro 18718
dne 18719
intro 18720
gen 18721
gen 18722
gen 18723
mp 178 18647 18724
intro 18725
+ 973 0
= 18727 157
imp 18728 95
all 18729
imp 18730 95
+ 12202 0
= 18732 973
imp 18733 95
all 18734
imp 18735 95
* 8 123
+ 18737 380
+ 973 18738
= 18739 157
spec 18734 18738 1177
* 20 138
+ 18742 70
+ 12202 18743
= 18744 12391
= 0 3314
refl 2802
law 18747
subst 18746 2802 138 1177 18748
subst 13443 138 2802 18749 16525
* 3314 8
+ 18742 18751
+ 12202 18752
* 3314 0
= 18753 18754
= 0 2789
refl 124
law 18757
subst 18756 124 20 1177 18758
subst 541 20 124 18759 6320
= 18753 0
+ 18737 12220
+ 12242 18762
+ 70 18763
* 2802 124
* 3314 2789
= 0 18766
= 18766 0
* 15085 12835
+ 20 258
* 18770 15078
= 18771 0
+ 70 18737
+ 12242 12220
+ 18773 18774
+ 12385 18742
* 138 258
+ 12244 18777
+ 18776 18778
= 18779 0
+ 18737 18774
+ 70 18781
+ 18742 18778
+ 12385 18783
+ 12385 0
= 18784 18785
+ 18742 12765
+ 18742 0
+ 12244 18788
= 18787 18789
+ 12220 11
+ 12220 0
+ 8 18792
= 18791 18793
all 18794
spec 37 18737 1177
spec 18795 12242 18796
spec 18790 12220 18797
refl 18782
law 18799
subst 18786 18781 18763 18798 18800
+ 18776 0
+ 12385 18788
= 18802 18803
+ 12386 8
+ 18805 0
+ 12386 11
= 18806 18807
all 18808
spec 26 70 1177
spec 18809 18737 18810
spec 18804 18774 18811
subst 18780 18782 18764 18801 18812
* 8 12835
* 259 12835
+ 18814 18815
* 20 15078
* 258 15078
+ 18817 18818
= 18819 0
+ 18773 18815
+ 18776 18818
= 18822 18802
= 18818 0
+ 266 973
+ 779 12202
= 18826 0
+ 12242 973
+ 12244 12202
= 18829 12765
refl 18828
law 18831
subst 18830 973 12220 12232 18832
= 18826 12236
refl 18825
law 18835
subst 18834 266 12242 12282 18836
subst 18827 18828 18774 18833 18837
* 258 11
+ 779 264
= 18839 18840
spec 12357 0 12358
spec 18841 123 18842
subst 18824 18825 18774 18838 18843
refl 18821
law 18845
subst 18823 18815 18774 18844 18846
+ 0 18818
= 18819 18848
= 18817 0
+ 65 18737
+ 75 18742
+ 0 18742
= 18852 18853
spec 11951 0 11952
refl 18851
law 18856
subst 18854 65 70 18855 18857
* 123 11
+ 159 339
= 18859 18860
all 18861
spec 80 8 1177
spec 18862 0 18863
spec 78 123 18864
subst 18850 18851 18773 18858 18865
refl 18816
law 18867
subst 18849 18814 18773 18866 18868
subst 18820 18821 18775 18847 18869
* 18770 0
+ 76 264
= 18871 18872
* 146 0
+ 339 65
= 18874 18875
all 18876
spec 86 8 1177
spec 18877 259 18878
spec 18873 12835 18879
subst 18772 18816 18775 18870 18880
subst 18772 18775 18764 18813 18881
* 15085 124
* 18770 2789
= 18884 18871
refl 18883
law 18886
subst 18885 124 12835 18301 18887
* 0 2789
= 18766 18889
spec 14804 8 14805
refl 18765
law 18892
subst 18890 2802 15085 18891 18893
subst 18768 18883 18769 18888 18894
subst 18768 18769 18764 18882 18895
subst 18767 18765 18764 18896 18893
+ 12242 18737
+ 70 18898
+ 12220 18899
+ 12244 18742
+ 12385 18901
+ 18777 18902
= 18903 0
+ 12220 18898
+ 70 18905
+ 18777 18901
+ 12385 18907
= 18908 18785
= 18907 0
+ 12220 18737
+ 12242 18911
+ 18777 18742
+ 12244 18913
= 18914 12765
+ 18777 0
+ 0 18777
= 18916 18917
spec 18 12220 1177
spec 18918 18737 18919
refl 18912
law 18921
subst 18915 18911 18762 18920 18922
+ 18777 12765
+ 12244 18916
= 18924 18925
* 259 4485
+ 18927 11
+ 18927 0
+ 8 18929
= 18928 18930
all 18931
spec 37 12220 1177
spec 18932 12242 18933
spec 18926 18737 18934
subst 18910 18912 18763 18923 18935
refl 18906
law 18937
subst 18909 18905 18763 18936 18938
+ 18777 18785
+ 12385 18916
= 18940 18941
spec 18932 70 18933
spec 18942 18898 18943
subst 18904 18906 18764 18939 18944
* 2802 0
+ 18737 18946
+ 12220 18947
+ 18777 18752
= 18949 18916
= 18752 0
+ 70 12242
+ 18737 18952
+ 12385 12244
+ 18742 18954
= 18955 0
+ 18737 12242
+ 70 18957
+ 18742 12244
+ 12385 18959
= 18960 18785
= 18788 18853
spec 18 18737 1177
spec 18962 12242 18963
refl 18958
law 18965
subst 18961 18957 18898 18964 18966
+ 18742 18785
= 18968 18803
spec 18795 70 18796
spec 18969 12242 18970
subst 18956 18958 18899 18967 18971
= 18752 18788
= 18751 0
* 15085 0
* 18770 8
= 18976 0
+ 65 266
+ 75 779
= 18979 0
+ 70 266
+ 12385 779
= 18982 18785
refl 18981
law 18984
subst 18983 266 12242 12282 18985
= 18979 12803
refl 18978
law 18988
subst 18987 65 70 18855 18989
subst 18980 18981 18952 18986 18990
spec 18873 0 18879
subst 18977 18978 18952 18991 18992
= 18751 70
refl 18946
law 18995
subst 18994 2802 15085 18891 18996
subst 18974 18975 18952 18993 18997
refl 18947
law 18999
subst 18973 18946 18952 18998 19000
subst 18951 18953 18899 18972 19001
refl 18948
law 19003
subst 18950 18947 18899 19002 19004
+ 0 18752
= 18753 19006
+ 973 18947
refl 19008
law 19009
subst 19007 973 12220 12232 19010
subst 18761 18948 18900 19005 19011
subst 18761 18900 18764 18945 19012
subst 18761 18764 18765 18897 19013
subst 18755 124 20 18760 19014
subst 18745 2802 138 18750 19015
mp 18740 18741 19016
intro 19017
mp 18736 1177 19018
intro 19019
gen 19020
mp 127 1177 19021
intro 19022
dne 19023
mp 18731 1177 19024
intro 19025
gen 19026
mp 142 1177 19027
intro 19028
dne 19029
intro 19030
intro 19031
gen 19032
gen 19033
gen 19034
gen 19035
mp 169 18726 19036
intro 19037
= 6268 144
imp 19039 95
all 19040
imp 19041 95
= 6279 4393
imp 19043 95
all 19044
imp 19045 95
+ 4393 11
= 19047 144
spec 19044 11 1177
+ 4633 21
= 19050 12835
= 19050 3315
= 19050 0
+ 8 12897
+ 0 19054
+ 2802 124
+ 3314 2789
= 0 19057
= 19057 0
+ 15085 12835
+ 18770 15078
= 19061 0
+ 0 12897
+ 8 19063
spec 35 12897 18669
+ 259 12835
+ 8 19066
+ 258 15078
+ 20 19068
= 19069 28
= 19068 0
+ 0 4393
+ 8 4633
= 19073 11
spec 14804 123 14805
refl 19072
law 19076
subst 19074 4393 12897 19075 19077
+ 4485 11
+ 8 14933
= 19079 19080
all 19081
spec 37 259 1177
spec 19082 0 19083
spec 14689 123 19084
subst 19071 19072 19063 19078 19085
refl 19067
law 19087
subst 19070 19066 19063 19086 19088
+ 18770 0
+ 20 3309
= 19090 19091
spec 18679 259 18680
spec 19092 12835 19093
subst 19062 19067 19064 19089 19094
subst 19062 19064 19055 19065 19095
+ 15085 124
+ 18770 2789
= 19098 19090
refl 19097
law 19100
subst 19099 124 12835 18301 19101
+ 0 2789
= 19057 19103
refl 19056
law 19105
subst 19104 2802 15085 18891 19106
subst 19059 19097 19060 19102 19107
subst 19059 19060 19055 19096 19108
subst 19058 19056 19055 19109 19106
+ 12897 16
+ 15639 15162
= 19112 0
+ 0 15085
+ 123 19114
+ 8 18770
+ 138 19116
= 19117 0
+ 123 15085
+ 0 19119
+ 138 18770
+ 8 19121
= 19122 11
+ 138 28
= 19124 18676
spec 18311 8 18312
spec 19125 259 19126
refl 19120
law 19128
subst 19123 19119 19054 19127 19129
spec 18311 0 18312
spec 12771 15085 19131
subst 19118 19120 19055 19130 19132
+ 259 16
+ 123 19134
+ 258 15162
+ 138 19136
= 19137 139
= 19136 0
+ 0 2802
+ 8 3314
= 19141 11
refl 19140
law 19143
subst 19142 2802 15085 18891 19144
spec 14689 8 19084
subst 19139 19140 19114 19145 19146
refl 19135
law 19148
subst 19138 19134 19114 19147 19149
+ 15639 0
+ 138 3309
= 19151 19152
= 17556 18308
all 19154
spec 26 123 1177
spec 19155 259 19156
spec 19153 16 19157
subst 19113 19135 19115 19150 19158
subst 19113 19115 19055 19133 19159
+ 12897 11
+ 15639 21
= 19162 19151
refl 19161
law 19164
subst 19163 11 16 17513 19165
+ 0 21
= 19050 19167
refl 19047
law 19169
subst 19168 4393 12897 19075 19170
subst 19053 19161 19111 19166 19171
subst 19053 19111 19055 19160 19172
subst 19053 19055 19056 19110 19173
subst 19052 124 20 18760 19174
subst 19051 2802 138 18750 19175
mp 19048 19049 19176
intro 19177
mp 19046 1177 19178
intro 19179
gen 19180
mp 127 1177 19181
intro 19182
dne 19183
mp 19042 1177 19184
intro 19185
gen 19186
mp 142 1177 19187
intro 19188
dne 19189
intro 19190
intro 19191
gen 19192
gen 19193
gen 19194
gen 19195
mp 156 19038 19196
intro 19197
= 12769 20
spec 7283 11 1177
+ 259 21
= 19201 0
= 19201 16
= 0 2530
refl 2789
law 19205
subst 19204 2789 123 1177 19206
subst 12091 123 2789 19207 12093
+ 0 15078
+ 2530 8
= 0 19210
= 19210 0
+ 15212 8
= 19213 0
+ 8 12363
spec 35 138 18669
+ 20 2802
= 19217 28
spec 12865 0 12866
refl 12770
law 19220
subst 19218 139 12363 19219 19221
+ 20 3295
= 15213 19223
spec 18679 138 18680
spec 19224 0 19225
subst 19214 12770 19215 19222 19226
subst 19214 19215 19209 19216 19227
= 19210 16
spec 12865 8 12866
refl 12790
law 19231
subst 19229 2789 15078 19230 19232
subst 19212 18700 19209 19228 19233
subst 19211 12790 19209 19234 19232
+ 138 16
+ 259 15162
= 19237 0
+ 8 2530
= 19239 11
refl 19103
law 19241
subst 19240 2789 15078 19230 19242
spec 14690 0 14691
spec 18310 8 19244
subst 19238 19103 19209 19243 19245
= 19201 3295
refl 12769
law 19248
subst 19247 11 16 17513 19249
subst 19202 19236 19209 19246 19250
subst 19202 19209 12790 19235 19251
subst 19203 2789 123 19208 19252
subst 19202 124 20 18760 19253
mp 19199 19200 19254
intro 19255
mp 7285 1177 19256
intro 19257
gen 19258
mp 127 1177 19259
intro 19260
dne 19261
mp 15255 1177 19262
intro 19263
gen 19264
mp 127 1177 19265
intro 19266
dne 19267
intro 19268
intro 19269
gen 19270
gen 19271
gen 19272
mp 137 19198 19273
intro 19274
= 1684 0
spec 117 1 1177
= 2103 0
subst 19278 8 0 1177 1686
mp 19276 19277 19279
intro 19280
intro 19281
gen 19282
gen 19283
mp 122 19275 19284
intro 19285
= 17958 204
spec 111 57 1177
subst 1075 204 248 18024 18467
subst 18014 248 204 19289 18010
mp 19287 19288 19290
intro 19291
gen 19292
mp 114 19286 19293
intro 19294
spec 106 0 1177
mp 6 19296 16210
intro 19297
gen 19298
mp 109 19295 19299
intro 19300
spec 101 1 1177
mp 3 19302 1727
intro 19303
gen 19304
mp 104 19301 19305
intro 19306
spec 96 1 1177
mul0 0
law 19309
mp 52 19308 19310
intro 19311
gen 19312
mp 99 19307 19313
intro 19314
* 75 204
* 8 204
* 20 19317
= 19316 19318
imp 90 19319
all 19320
* 65 1
* 8 51
= 19322 19323
ind 90
* 75 1
= 19326 0
= 4304 76
= 0 4300
refl 51
law 19330
subst 19329 51 1 19310 19331
refl 4300
law 19333
subst 19328 1 51 19332 19334
= 0 4304
subst 19336 4300 1 4309 19334
subst 2277 4300 19323 19335 19337
mul0 65
law 19339
subst 19327 1 19323 19338 19340
mp 19324 19325 19341
* 456 9
= 19343 0
+ 88 75
* 456 8
+ 19346 456
= 19347 0
+ 89 75
* 123 75
+ 19350 456
= 19351 0
+ 65 8
* 20 19353
+ 75 20
* 123 19355
= 19356 339
* 20 9
= 0 19358
mulS 8 0
law 19360
refl 19317
law 19362
subst 19359 19317 19353 19361 19363
refl 19354
law 19365
subst 19357 19353 19317 19364 19366
= 0 19356
* 123 431
+ 19350 339
= 19369 19370
* 138 11
+ 378 380
= 19372 19373
all 19374
spec 80 20 1177
spec 19375 65 19376
spec 19371 8 19377
subst 19368 19354 19349 19378 19366
subst 19352 19354 19318 19367 19379
+ 0 456
= 19347 19381
refl 19345
law 19383
subst 19382 88 89 1177 19384
subst 19348 19349 19318 19380 19385
mulS 75 0
law 19387
subst 19344 19345 19318 19386 19388
intro 19389
gen 19390
mp 19321 19342 19391
gen 19392
gen 19393
mp 93 19315 19394
intro 19395
* 240 8
= 19397 0
* 0 21
* 8 240
= 19400 0
+ 11950 70
+ 18737 12385
= 19403 0
+ 76 70
+ 159 12385
= 19406 12207
spec 72 0 1177
spec 71 8 19408
refl 19405
law 19410
subst 19407 70 65 19409 19411
+ 0 12385
= 19403 19413
spec 71 20 19408
refl 19402
law 19416
subst 19414 11950 76 19415 19417
subst 19404 19405 83 19412 19418
* 8 124
+ 18737 65
= 19420 19421
spec 80 0 1177
spec 79 20 19423
spec 19422 8 19424
subst 19401 19402 83 19419 19425
* 240 0
* 0 240
= 19427 19428
spec 72 21 1177
spec 19429 0 19430
subst 19398 19399 83 19426 19431
gen 19432
gen 19433
gen 19434
mp 87 19396 19435
intro 19436
* 20 986
* 20 204
+ 75 19439
= 19438 19440
imp 78 19441
all 19442
* 8 2
+ 65 4300
= 19444 19445
ind 78
* 20 1684
= 19448 0
= 75 0
+ 65 1
+ 75 1
= 19452 431
refl 19451
law 19454
subst 19453 1 4300 19337 19455
= 0 19452
add0 65
law 19458
subst 19457 19451 65 19459 19455
subst 19450 19451 19445 19456 19460
= 19448 76
refl 19444
law 19463
subst 19462 2 0 1727 19464
subst 19449 65 19445 19461 19465
mp 19446 19447 19466
* 123 3353
= 19468 0
* 20 12
s 21
* 123 19471
= 19472 0
+ 74 20
* 123 21
+ 19475 123
= 19476 0
+ 77 20
+ 456 159
+ 19479 123
= 19480 0
+ 76 20
+ 75 19482
+ 159 123
+ 456 19484
= 19485 457
* 123 9
= 0 19487
mulS 20 0
law 19489
refl 19439
law 19491
subst 19488 19439 19482 19490 19492
refl 19483
law 19494
subst 19486 19482 19439 19493 19495
+ 19479 0
+ 456 12207
= 19497 19498
+ 16254 0
+ 515 11
= 19500 19501
all 19502
spec 26 75 1177
spec 19503 76 19504
spec 19499 20 19505
subst 19481 19483 19440 19496 19506
= 19476 12835
refl 19474
law 19509
subst 19508 74 77 1177 19510
subst 19477 19478 19440 19507 19511
mulS 20 11
law 19513
subst 19473 19474 19440 19512 19514
= 19468 339
addS 8 0
law 19517
refl 19438
law 19519
subst 19516 986 12 19518 19520
subst 19469 19470 19440 19515 19521
intro 19522
gen 19523
mp 19443 19467 19524
gen 19525
gen 19526
mp 81 19437 19527
intro 19528
* 204 8
= 19317 19530
imp 71 19531
all 19532
= 51 54
ind 71
= 4300 0
= 0 726
refl 54
law 19538
subst 19537 54 1 1715 19539
subst 19536 1 54 19540 19310
mp 19534 19535 19541
= 19358 0
= 19355 0
+ 70 8
* 9 20
= 0 19546
spec 68 0 1177
spec 67 8 19548
refl 19530
law 19550
subst 19547 19530 19545 19549 19551
= 19355 45
refl 19353
law 19554
subst 19553 65 70 1177 19555
subst 19544 19545 19530 19552 19556
subst 19543 19353 19530 19557 19361
intro 19558
gen 19559
mp 19533 19542 19560
gen 19561
mp 73 19529 19562
intro 19563
* 9 204
+ 19317 204
= 19565 19566
imp 67 19567
all 19568
+ 51 1
= 17171 19570
ind 67
= 17175 0
= 0 4301
add0 51
law 19575
refl 19570
law 19577
subst 19574 19570 51 19576 19578
subst 2277 51 19570 19579 19332
subst 19573 1 19570 19580 17179
mp 19571 19572 19581
* 179 9
= 19583 0
+ 16414 179
= 19585 0
+ 66 9
+ 75 8
+ 19588 179
= 19589 0
+ 66 8
s 19591
+ 19588 20
s 19593
= 19594 0
+ 19353 0
s 19596
+ 19355 8
s 19598
= 19599 0
+ 19353 204
+ 19355 9
= 19602 18488
refl 19601
law 19604
subst 19603 19353 19317 19364 19605
= 0 19602
addS 19353 0
law 19608
subst 19607 19601 19597 19609 19605
subst 19600 19601 19566 19606 19610
= 19594 204
+ 19588 0
+ 431 8
= 19613 19614
+ 16208 0
+ 457 8
= 19616 19617
all 19618
spec 32 65 1177
spec 19619 0 19620
spec 19615 8 19621
refl 19592
law 19623
subst 19612 19591 19596 19622 19624
subst 19595 19597 19566 19611 19625
addS 66 8
law 19627
subst 19590 19592 19566 19626 19628
= 19585 18492
subst 19630 64 66 1177 17301
subst 19586 19587 19566 19629 19631
mulS 9 0
law 19633
subst 19584 17299 19566 19632 19634
intro 19635
gen 19636
mp 19569 19582 19637
gen 19638
mp 69 19564 19639
intro 19640
* 57 204
= 19642 204
imp 62 19643
all 19644
* 57 1
= 19646 1
ind 62
mul0 57
law 19649
mp 19647 19648 19650
* 57 9
= 19652 0
+ 1288 57
= 19654 0
s 2052
+ 1288 1
s 19657
= 19658 0
s 61
s 1288
= 19661 204
refl 19660
law 19663
subst 19662 61 0 1177 19664
= 19658 204
add0 61
law 19667
refl 19656
law 19669
subst 19666 2052 61 19668 19670
subst 19659 19660 204 19665 19671
addS 61 1
law 19673
subst 19655 19656 204 19672 19674
mulS 57 0
law 19676
subst 19653 1877 204 19675 19677
intro 19678
gen 19679
mp 19645 19651 19680
mp 63 19641 19681
intro 19682
= 15812 0
+ 51 0
+ 4300 8
= 19686 0
= 19686 16
refl 19685
law 19689
subst 19688 51 1 19310 19690
subst 19687 5 0 16210 19691
mulS 0 1
law 19693
subst 19684 19685 0 19692 19694
gen 19695
mp 60 19683 19696
intro 19697
* 1 204
= 19699 1
imp 55 19700
all 19701
* 1 1
= 19703 1
ind 55
mul0 1
law 19706
mp 19704 19705 19707
* 1 9
= 19709 0
+ 726 1
= 19711 0
add0 54
law 19713
subst 19712 54 1 1177 19714
mulS 1 0
law 19716
subst 19710 1447 1 19715 19717
intro 19718
gen 19719
mp 19702 19708 19720
mp 56 19698 19721
intro 19722
gen 19310
mp 53 19723 19724
intro 19725
= 124 28
imp 19727 13858
= 139 11
imp 19729 1666
all 19730
spec 43 20 1177
spec 19731 8 19732
spec 19728 0 19733
= 674 0
spec 17 8 18009
subst 19735 16 11 19736 1177
subst 5234 45 11 19737 14734
mp 39 19734 19738
intro 19739
gen 19740
gen 19741
gen 19742
mp 50 19726 19743
intro 19744
= 8967 986
imp 19746 40
imp 41 19747
all 19748
= 1684 2
imp 19750 115
ind 41
subst 19278 2 0 1727 1177
subst 239 1684 0 19753 15509
intro 19754
mp 19751 19752 19755
= 4428 12
inj 28 11
law 19758
subst 9351 986 12 19518 1177
= 0 8959
addS 20 0
law 19762
refl 8967
law 19764
subst 19761 8967 4428 19763 19765
subst 4622 8967 12 19760 19766
mp 19757 19759 19767
mp 39 1177 19768
intro 19769
intro 19770
gen 19771
mp 19749 19756 19772
gen 19773
gen 19774
mp 44 19745 19775
intro 19776
= 3288 0
+ 15162 0
+ 20 124
= 664 19780
spec 18679 20 18680
spec 19781 0 19782
= 3288 16
refl 22
law 19785
subst 19784 21 15162 15172 19786
subst 19778 19779 34 19783 19787
= 0 3288
+ 123 28
= 2784 19790
spec 12792 8 12793
spec 19791 0 19792
subst 19789 22 23 19793 19786
subst 5870 22 34 19788 19794
gen 19795
gen 19796
gen 19797
mp 38 19777 19798
intro 19799
+ 20 16
+ 146 20
= 0 19802
spec 12792 0 12793
spec 18678 8 19804
refl 29
law 19806
subst 19803 29 19801 19805 19807
= 4368 124
refl 23
law 19810
subst 19809 11 16 17513 19811
subst 5870 19801 29 19808 19812
subst 19778 23 29 19813 19793
gen 19814
gen 19815
gen 19816
mp 33 19800 19817
intro 19818
+ 21 204
= 19820 3391
imp 24 19821
all 19822
+ 11 1
+ 8 2
= 19824 19825
ind 24
+ 21 1
= 19828 0
= 21 28
= 0 1684
refl 2
law 19832
subst 19831 2 0 1727 19833
subst 19830 0 2 19834 3338
add0 11
law 19836
subst 19829 11 19825 19835 19837
mp 19826 19827 19838
+ 240 9
= 19840 0
s 22
s 3288
= 19843 0
s 23
s 4368
= 19846 0
+ 20 12
+ 123 19471
= 19849 124
= 0 3353
subst 19851 986 12 19518 18536
refl 19848
law 19853
subst 19850 12 986 19852 19854
= 0 19849
addS 20 11
law 19857
subst 19856 19848 19845 19858 19854
subst 19847 19848 3391 19855 19859
= 19843 204
refl 19842
law 19862
subst 19861 22 23 1177 19863
subst 19844 19845 3391 19860 19864
addS 21 0
law 19866
subst 19841 19842 3391 19865 19867
intro 19868
gen 19869
mp 19823 19839 19870
gen 19871
gen 19872
mp 27 19819 19873
intro 19874
+ 204 8
= 986 19876
imp 17 19877
all 19878
= 2 5
ind 17
= 0 1678
refl 5
law 19883
subst 19882 5 0 16210 19884
subst 19276 0 5 19885 1727
mp 19880 19881 19886
= 19471 0
s 16
+ 9 20
= 0 19890
spec 14 0 1177
spec 13 8 19892
refl 19876
law 19894
subst 19891 19876 19889 19893 19895
= 19471 204
refl 12
law 19898
subst 19897 11 16 1177 19899
subst 19888 19889 19876 19896 19900
subst 3373 12 19876 19901 19518
intro 19902
gen 19903
mp 19879 19887 19904
gen 19905
mp 19 19875 19906
intro 19907
+ 9 204
= 19909 3712
imp 13 19910
all 19911
+ 204 1
= 19913 18015
ind 13
+ 9 1
= 19916 0
subst 18445 0 2 19834 18467
add0 204
law 19919
subst 19917 204 18015 19918 19920
mp 19914 19915 19921
+ 179 9
= 19923 0
s 12
s 19471
= 19926 204
refl 19925
law 19928
subst 19927 12 986 19852 19929
= 2845 204
refl 2914
law 19932
subst 19931 10 12 1177 19933
subst 3022 19925 3712 19930 19934
addS 9 0
law 19936
subst 19924 2914 3712 19935 19937
intro 19938
gen 19939
mp 19912 19922 19940
gen 19941
mp 15 19908 19942
intro 19943
+ 1 204
= 19945 204
imp 6 19946
all 19947
ind 6
mp 1615 19949 1692
+ 1 9
= 19951 0
s 5
s 1678
= 19954 204
refl 19953
law 19956
subst 19955 5 0 1177 19957
addS 1 0
law 19959
subst 19952 19953 204 19958 19960
intro 19961
gen 19962
mp 19948 19950 19963
mp 7 19944 19964
intro 19965
gen 1727
mp 4 19966 19967"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((Nat.succ n1) + n2) = (Nat.succ n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n1 + (Nat.succ n2)) = (Nat.succ n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + n2) = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n1 = (n0 + n2)) → (((n2 + n3) = (Nat.succ 0)) → ((Nat.succ n0) = (n1 + n3)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (n0 + n2)) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = (Nat.succ n0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (n0 + n2)) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n1 = n2) → (((Nat.succ (Nat.succ 0)) * n1) = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n1 = (Nat.succ n2)) → (((Nat.succ (Nat.succ 0)) * n1) = (Nat.succ n0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 = (Nat.succ n1)) → ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ n1)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((∀ n3 : Nat, (((n1 + n3) = (Nat.succ n2)) → False)) → False) → ((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n3) = (Nat.succ n0)) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + n3)) → (((∀ n4 : Nat, (((n0 + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((Nat.succ n1) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n1 + (Nat.succ n2)) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (n0 + (Nat.succ 0))))))) → ((n1 + n2) = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (n0 = (n1 + n1))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0)))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0))) → (∃ n1 : Nat, (n0 = (n1 + n1)))))) ∧ ((∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) ∧ (∃ n1 : Nat, (n0 = (n1 + n1))))) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n1 = (n0 + n2)) → (((n2 + n3) = (Nat.succ 0)) → ((Nat.succ n0) = (n1 + n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (n0 + n2)) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) → (∃ n3 : Nat, ((n1 + n3) = (Nat.succ n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (n0 + n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n1 = n2) → (((Nat.succ (Nat.succ 0)) * n1) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n1 = (Nat.succ n2)) → (((Nat.succ (Nat.succ 0)) * n1) = (Nat.succ n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 = (Nat.succ n1)) → ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ n1))) → (∃ n3 : Nat, ((n0 + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ n2))) → (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n3) = (Nat.succ n0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + n3)) → ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) → (∃ n4 : Nat, ((n2 + n4) = n1))))))))))))))))))))))) :=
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
