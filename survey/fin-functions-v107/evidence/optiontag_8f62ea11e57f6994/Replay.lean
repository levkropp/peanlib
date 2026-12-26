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
  peanis_table% "z
s 0
= 0 1
bot
imp 2 3
v n0
* 5 0
= 6 0
all 7
* 0 5
= 9 0
all 10
* 5 1
= 12 5
all 13
* 1 5
= 15 5
all 16
v n2
v n1
* 18 19
* 20 5
* 19 5
* 18 22
= 21 23
all 24
all 25
all 26
* 5 19
= 22 28
all 29
all 30
* 18 5
* 19 32
= 23 33
all 34
all 35
all 36
* 32 19
= 21 38
all 39
all 40
all 41
s 18
+ 43 5
s 1
= 44 45
imp 46 3
all 47
imp 48 3
= 22 0
= 19 0
imp 51 3
= 5 0
imp 52 53
imp 50 54
imp 49 55
all 56
all 57
= 22 1
= 19 1
imp 59 60
imp 49 61
all 62
all 63
s 19
+ 65 5
= 66 45
imp 67 3
all 68
imp 69 3
= 5 1
imp 59 71
imp 70 72
all 73
all 74
* 5 5
= 76 5
imp 70 77
all 78
imp 79 3
imp 75 80
imp 81 3
imp 82 3
imp 64 83
imp 84 3
imp 85 3
imp 58 86
imp 87 3
imp 88 3
imp 42 89
imp 90 3
imp 91 3
imp 37 92
imp 93 3
imp 94 3
imp 31 95
imp 96 3
imp 97 3
imp 27 98
imp 99 3
imp 100 3
imp 17 101
imp 102 3
imp 103 3
imp 14 104
imp 105 3
imp 106 3
imp 11 107
imp 108 3
imp 109 3
imp 8 110
imp 111 3
imp 112 3
imp 4 113
imp 114 3"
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
* 69 1
* 17 59
= 76 77
all 78
all 79
all 80
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
+ 96 5
+ 111 1
= 112 18
imp 113 83
all 114
imp 115 83
imp 116 101
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 92 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 122 5
imp 136 83
all 137
imp 138 83
imp 88 83
imp 139 140
all 141
all 142
= 1 0
imp 144 83
s 1
= 5 146
imp 147 83
all 148
imp 149 83
imp 145 150
all 151
imp 140 139
imp 92 153
all 154
all 155
= 8 17
imp 157 83
all 158
imp 159 83
imp 160 88
imp 92 161
all 162
all 163
imp 126 92
all 165
all 166
+ 51 1
= 168 6
imp 169 83
all 170
imp 171 83
all 172
s 51
= 7 174
imp 175 83
all 176
imp 177 83
= 1 51
imp 145 179
imp 178 180
all 181
= 122 174
imp 183 83
all 184
imp 185 83
= 59 51
= 5 51
imp 187 188
imp 186 189
all 190
all 191
* 1 0
= 193 0
all 194
* 5 70
= 77 196
all 197
all 198
all 199
* 70 5
= 76 201
all 202
all 203
all 204
= 59 0
= 5 0
imp 207 83
imp 208 144
imp 206 209
imp 186 210
all 211
all 212
imp 187 179
imp 178 214
all 215
all 216
* 1 1
= 218 1
imp 178 219
all 220
imp 221 83
imp 217 222
imp 223 83
imp 224 83
imp 192 225
imp 226 83
imp 227 83
imp 213 228
imp 229 83
imp 230 83
imp 205 231
imp 232 83
imp 233 83
imp 200 234
imp 235 83
imp 236 83
imp 67 237
imp 238 83
imp 239 83
imp 81 240
imp 241 83
imp 242 83
imp 57 243
imp 244 83
imp 245 83
imp 54 246
imp 247 83
imp 248 83
imp 50 249
imp 250 83
imp 251 83
imp 195 252
imp 253 83
= 0 51
imp 255 83
hyp
= 168 51
imp 258 83
all 259
imp 260 83
= 168 5
imp 262 83
all 263
imp 264 83
= 0 1
imp 266 83
imp 265 267
spec 142 0 257
spec 268 51 269
spec 172 0 257
mp 261 270 271
mp 256 257 272
mul0 1
law 274
gen 275
mp 195 257 276
spec 49 1 257
gen 278
mp 50 257 279
spec 53 1 257
gen 281
mp 54 257 282
spec 56 1 257
gen 284
mp 57 257 285
* 96 17
* 287 5
= 288 1
* 5 17
* 1 290
* 96 69
= 1 292
= 292 1
* 17 64
* 96 290
= 296 1
* 1 69
* 5 287
= 299 59
* 96 1
* 1 96
= 301 302
spec 66 17 257
spec 303 5 304
refl 298
law 306
subst 300 69 290 305 307
* 1 17
* 309 5
* 5 96
* 311 1
* 5 301
= 312 313
spec 80 1 257
spec 79 17 315
spec 314 5 316
* 96 5
* 318 17
= 319 309
spec 303 1 304
refl 201
law 322
subst 320 70 309 321 323
= 1 319
* 318 1
* 96 59
= 326 327
v n4
* 329 5
* 330 1
* 329 59
= 331 332
all 333
spec 80 17 257
spec 334 1 335
spec 328 5 336
subst 325 201 295 337 323
subst 297 201 310 324 338
subst 297 310 298 317 339
subst 297 298 291 308 340
= 292 301
= 70 309
spec 66 5 257
spec 343 1 344
refl 77
law 346
subst 342 59 64 345 347
subst 294 295 291 341 348
subst 293 77 291 349 347
* 290 1
* 17 96
* 352 5
= 353 1
* 5 309
* 17 311
= 356 1
* 64 17
= 351 196
spec 79 5 315
spec 359 17 360
* 59 17
* 69 96
= 363 302
refl 362
law 365
subst 364 59 64 345 366
= 1 363
all 328
spec 80 5 257
spec 369 1 370
spec 78 17 371
subst 368 362 355 372 366
subst 357 362 358 367 373
subst 357 358 291 361 374
* 17 318
= 376 70
refl 196
law 378
subst 377 70 309 321 379
* 352 1
* 17 301
= 381 382
spec 369 17 370
spec 383 1 384
subst 354 196 355 380 385
subst 354 355 291 375 386
= 288 64
refl 76
law 389
subst 388 69 290 305 390
subst 289 351 291 387 391
subst 289 291 77 350 392
gen 393
gen 394
gen 395
mp 81 257 396
gen 345
gen 398
mp 67 257 399
= 1 376
= 376 1
subst 402 355 291 375 380
subst 401 196 291 403 379
subst 294 291 196 404 349
gen 405
gen 406
gen 407
mp 200 257 408
= 319 1
* 311 17
= 411 1
subst 412 298 291 308 317
subst 410 310 291 413 324
subst 325 201 291 414 323
subst 289 291 201 415 392
gen 416
gen 417
gen 418
mp 205 257 419
* 51 5
= 421 1
= 421 64
= 1 17
refl 5
law 425
subst 424 5 51 257 426
refl 55
law 428
subst 423 51 5 427 429
subst 422 59 0 257 430
= 1 421
subst 432 55 1 284 429
subst 88 55 0 431 433
intro 434
spec 181 5 257
mp 186 436 257
mp 208 437 257
mp 188 435 438
intro 439
intro 440
intro 441
gen 442
gen 443
mp 213 257 444
mp 188 257 438
intro 446
* 0 5
= 448 1
= 448 64
subst 424 5 0 257 426
refl 48
law 452
subst 450 0 5 451 453
subst 449 59 51 257 454
= 1 448
subst 456 48 0 278 453
subst 266 48 51 455 457
mp 255 272 458
intro 459
dne 460
mp 188 257 461
intro 462
mp 208 447 463
intro 464
dne 465
intro 466
intro 467
gen 468
gen 469
mp 192 257 470
= 64 51
spec 191 1 257
spec 190 5 473
mp 178 474 257
= 290 1
= 1 69
refl 59
law 478
subst 477 59 64 345 479
subst 476 59 51 257 480
mp 472 475 481
intro 482
intro 483
gen 484
gen 485
mp 217 257 486
* 5 5
= 488 1
* 51 51
= 490 1
= 1 5
refl 1
law 493
subst 492 1 51 257 494
spec 56 51 257
subst 491 51 1 495 496
= 488 218
refl 218
law 499
subst 498 1 51 257 500
subst 489 490 1 497 501
intro 502
spec 181 1 257
mp 178 504 257
mp 145 505 257
mp 179 503 506
mp 219 257 507
intro 508
* 0 0
= 510 1
subst 492 1 0 257 494
mul0 0
law 513
subst 511 0 1 512 514
subst 498 1 0 257 500
subst 489 510 1 515 516
mp 219 257 517
intro 518
mp 145 509 519
intro 520
dne 521
intro 522
gen 523
mp 221 487 524
intro 525
mp 224 471 526
intro 527
mp 227 445 528
intro 529
mp 230 420 530
intro 531
mp 233 409 532
intro 533
mp 236 400 534
intro 535
mp 239 397 536
intro 537
mp 242 286 538
intro 539
mp 245 283 540
intro 541
mp 248 280 542
intro 543
mp 251 277 544
intro 545
mp 254 273 546
intro 547
intro 548
mp 192 549 470
intro 550
= 8 51
imp 552 83
all 553
imp 554 83
spec 163 1 257
spec 162 51 556
spec 166 1 257
spec 165 51 558
mp 178 559 257
mp 555 557 560
imp 267 265
imp 86 562
spec 155 0 257
spec 563 1 564
spec 86 1 257
mp 86 565 566
refl 0
law 568
subst 144 0 1 257 569
mp 144 257 570
intro 571
mp 267 567 572
mp 265 561 573
intro 574
intro 575
gen 576
mp 182 551 577
intro 578
imp 86 172
spec 128 0 257
spec 580 1 581
mp 86 582 566
gen 583
mp 173 579 584
intro 585
+ 17 51
+ 587 1
+ 5 51
= 588 589
imp 590 83
all 591
imp 592 83
+ 329 5
+ 594 1
= 595 18
imp 596 83
all 597
imp 598 83
+ 329 1
= 600 17
imp 601 83
all 602
imp 603 83
imp 599 604
all 605
spec 119 5 257
spec 606 1 607
spec 117 51 608
= 122 589
imp 610 83
all 611
imp 612 83
= 588 121
imp 614 83
all 615
imp 616 83
+ 96 51
+ 618 1
s 96
= 619 620
imp 621 83
all 622
imp 623 83
+ 620 1
= 625 5
imp 626 83
all 627
imp 628 83
= 619 5
imp 630 83
all 631
imp 632 83
imp 629 633
imp 624 634
+ 1 51
+ 329 51
+ 637 1
= 638 17
imp 639 83
all 640
imp 641 83
= 638 5
imp 643 83
all 644
imp 645 83
imp 92 646
imp 642 647
all 648
spec 109 589 257
spec 649 6 650
spec 635 636 651
= 589 6
= 587 1
imp 654 633
spec 94 589 257
spec 655 6 656
+ 51 5
= 1 121
= 121 1
= 25 42
spec 15 5 257
spec 661 51 662
= 1 587
+ 5 0
s 665
+ 17 0
s 667
= 668 146
add0 5
law 670
refl 666
law 672
subst 669 665 5 671 673
addS 5 0
law 675
subst 654 666 6 674 676
refl 589
law 678
subst 664 589 6 677 679
subst 660 589 658 663 680
refl 6
law 682
subst 659 6 658 681 683
subst 654 658 6 684 663
mp 653 657 685
mp 617 652 686
= 7 589
imp 688 83
all 689
imp 690 83
= 625 121
imp 692 83
all 693
imp 694 83
imp 139 629
imp 695 696
s 329
+ 698 1
= 699 17
imp 700 83
all 701
imp 702 83
= 699 5
imp 704 83
all 705
imp 706 83
imp 92 707
imp 703 708
all 709
spec 109 6 257
spec 710 146 711
spec 697 636 712
mp 126 713 257
= 146 636
= 6 1
imp 716 139
spec 94 146 257
spec 717 636 718
= 1 589
spec 15 1 257
spec 14 51 721
refl 636
law 723
subst 720 636 168 722 724
= 589 1
+ 1 0
s 727
= 666 146
add0 1
law 730
refl 728
law 732
subst 729 727 1 731 733
addS 1 0
law 735
subst 726 728 146 734 736
subst 720 636 146 737 724
subst 716 636 168 722 738
subst 716 168 636 725 739
mp 715 719 740
mp 691 714 741
mp 613 687 742
mp 593 609 743
intro 744
gen 745
gen 746
mp 167 586 747
intro 748
= 122 17
imp 750 83
all 751
imp 752 83
spec 134 5 257
= 625 17
imp 755 83
all 756
imp 757 83
imp 92 629
imp 758 759
spec 710 1 711
spec 760 5 761
= 17 1
imp 763 83
imp 764 629
imp 105 765
spec 155 5 257
spec 766 1 767
mp 92 768 257
mp 140 769 257
mp 139 762 770
mp 160 771 257
mp 753 754 772
intro 773
dne 774
intro 775
intro 776
gen 777
gen 778
mp 164 749 779
intro 780
spec 151 1 257
mp 145 782 257
= 699 96
imp 784 83
all 785
imp 786 83
spec 785 1 257
+ 698 5
= 789 1
= 1 96
+ 329 17
= 1 792
refl 111
law 794
subst 793 111 17 257 795
refl 17
law 797
subst 791 17 111 796 798
= 789 600
subst 424 5 146 257 426
+ 1 96
+ 51 802
+ 96 146
+ 329 6
= 1 805
= 805 1
+ 96 168
+ 329 658
= 809 1
+ 51 97
+ 51 594
= 812 168
+ 1 329
= 600 814
spec 15 96 257
spec 815 1 816
refl 811
law 818
subst 813 97 802 817 819
+ 329 168
+ 51 600
= 821 822
v n5
+ 824 8
+ 824 1
+ 5 826
= 825 827
all 828
spec 34 96 257
spec 829 51 830
spec 823 1 831
subst 810 811 803 820 832
= 805 600
refl 804
law 835
subst 834 146 168 739 836
subst 807 808 803 833 837
subst 806 804 803 838 836
+ 51 96
+ 840 1
+ 51 329
+ 842 5
= 843 1
+ 842 1
= 845 822
+ 658 1
+ 51 8
= 847 848
all 849
spec 23 51 257
spec 850 96 851
spec 846 1 852
subst 844 811 803 820 853
= 789 13
= 698 1
spec 815 51 816
= 1 637
= 637 1
+ 96 0
s 860
+ 329 0
s 862
= 863 146
add0 96
law 865
refl 861
law 867
subst 864 860 96 866 868
addS 96 0
law 870
subst 859 861 620 869 871
refl 618
law 873
subst 858 618 620 872 874
subst 856 618 840 857 875
refl 625
law 877
subst 855 620 840 876 878
subst 790 841 803 854 879
subst 790 803 804 839 880
subst 800 146 5 801 881
subst 790 111 17 799 882
mp 755 788 883
intro 884
mp 787 257 885
intro 886
gen 887
mp 149 783 888
intro 889
dne 890
mp 758 257 891
intro 892
= 96 1
= 96 97
= 1 860
add0 17
law 897
refl 667
law 899
subst 896 667 17 898 900
subst 895 0 1 512 901
subst 894 25 5 257 902
mp 37 257 903
intro 904
dne 905
mp 758 257 906
intro 907
mp 145 893 908
intro 909
dne 910
mp 758 257 911
intro 912
gen 913
mp 91 257 914
intro 915
dne 916
intro 917
intro 918
gen 919
gen 920
mp 156 781 921
intro 922
= 146 0
imp 924 83
= 6 146
imp 926 83
all 927
imp 928 83
imp 925 929
imp 151 930
all 931
= 0 0
imp 933 83
= 0 146
imp 935 83
all 936
imp 937 83
imp 934 938
ind 151
mp 933 257 569
intro 941
dne 942
intro 943
mp 939 940 944
= 146 146
spec 927 1 257
refl 146
law 948
mp 946 947 949
intro 950
intro 951
intro 952
gen 953
mp 932 945 954
mp 152 923 955
intro 956
mp 139 762 257
spec 94 1 257
spec 93 5 959
subst 424 5 1 257 426
mp 492 960 961
mp 160 958 962
mp 753 754 963
intro 964
intro 965
gen 966
gen 967
mp 143 957 968
intro 969
nz 1
law 971
+ 5 146
= 973 665
+ 1 6
= 975 727
= 6 0
imp 976 977
+ 1 121
= 979 13
= 121 5
imp 980 981
all 982
spec 46 146 257
spec 983 0 984
spec 978 5 985
+ 17 6
= 987 1
+ 121 5
= 989 1
= 1 667
refl 665
law 992
subst 991 665 5 671 993
subst 990 5 665 994 257
+ 51 13
= 1 989
+ 51 17
+ 998 5
= 999 1
+ 51 18
= 1001 168
spec 661 1 662
refl 848
law 1004
subst 1002 8 13 1003 1005
+ 998 1
+ 51 25
= 1007 1008
spec 850 5 851
spec 1009 1 1010
subst 1000 848 996 1006 1011
= 989 13
refl 7
law 1014
subst 1013 6 658 681 1015
subst 990 847 996 1012 1016
subst 997 7 996 1017 1015
+ 5 168
+ 17 658
= 1020 1
+ 17 168
= 1022 1008
+ 96 8
+ 5 97
= 1024 1025
all 1026
spec 34 5 257
spec 1027 51 1028
spec 1023 1 1029
subst 1021 848 996 1006 1030
= 987 25
refl 973
law 1033
subst 1032 146 168 739 1034
subst 988 1019 996 1031 1035
subst 988 996 7 1018 1036
subst 988 7 665 995 1037
mp 974 986 1038
mp 924 972 1039
mp 83 257 1040
intro 1041
gen 1042
mp 132 257 1043
intro 1044
dne 1045
intro 1046
gen 1047
mp 135 970 1048
intro 1049
spec 693 1 257
+ 620 5
= 1052 146
= 1 111
refl 25
law 1055
subst 1054 25 5 257 1056
subst 424 5 25 1057 426
= 1052 1
+ 51 42
s 25
s 111
= 1 1062
= 1062 1
+ 42 51
+ 5 96
+ 1066 51
= 1067 1
+ 1 998
= 1019 848
spec 34 1 257
spec 33 51 1071
spec 1070 17 1072
+ 1 587
+ 5 618
= 1075 8
= 97 802
spec 15 17 257
spec 1077 51 1078
refl 1074
law 1080
subst 1076 587 998 1079 1081
+ 1066 1
= 1083 1025
spec 23 1 257
spec 22 17 1085
spec 1084 51 1086
subst 1068 1074 1069 1082 1087
subst 1068 1069 1060 1073 1088
s 42
= 1 1067
+ 42 0
s 1092
+ 1066 0
s 1094
= 1095 146
add0 42
law 1097
refl 1093
law 1099
subst 1096 1092 42 1098 1100
addS 42 0
law 1102
subst 1068 1093 1090 1101 1103
refl 1065
law 1105
subst 1091 1065 1090 1104 1106
= 1062 146
spec 1077 1 1078
refl 1061
law 1110
subst 1108 25 42 1109 1111
subst 1064 1090 1065 1107 1112
subst 1064 1065 1060 1089 1113
subst 1063 1061 1060 1114 1111
+ 840 5
= 1116 1
+ 51 111
= 1118 168
refl 1008
law 1120
subst 1119 25 42 1109 1121
= 841 811
spec 850 17 851
spec 1123 1 1124
subst 1117 1008 1060 1122 1125
= 1052 13
= 620 1
= 1 618
= 618 1
= 861 146
refl 668
law 1132
subst 1131 667 17 898 1133
addS 17 0
law 1135
subst 1130 668 121 1134 1136
refl 587
law 1138
subst 1129 587 121 1137 1139
subst 1128 587 998 1079 1140
refl 122
law 1142
subst 1127 121 998 1141 1143
subst 1059 1007 1060 1126 1144
subst 1059 1060 1061 1115 1145
subst 1053 25 5 1058 1146
mp 123 1051 1147
intro 1148
mp 695 257 1149
intro 1150
gen 1151
mp 91 257 1152
intro 1153
dne 1154
intro 1155
gen 1156
gen 1157
mp 129 1050 1158
intro 1159
= 600 96
imp 1161 83
all 1162
imp 1163 83
spec 1162 1 257
+ 97 5
= 1166 18
= 595 97
= 594 96
imp 1168 1169
+ 824 17
+ 1171 1
= 1172 8
= 1171 5
imp 1173 1174
all 1175
spec 40 97 257
spec 1176 17 1177
spec 1170 5 1178
+ 594 17
= 1180 1
+ 1 1066
+ 792 5
= 1 1183
= 1183 1
+ 17 329
+ 1186 5
= 1187 1
+ 5 802
spec 1027 1 1028
spec 32 96 1190
+ 17 594
= 1192 25
refl 1025
law 1194
subst 1193 97 802 817 1195
+ 1186 1
+ 17 600
= 1197 1198
= 112 1024
all 1200
spec 23 5 257
spec 1201 96 1202
spec 1199 1 1203
subst 1188 1025 1189 1196 1204
subst 1188 1189 1182 1191 1205
= 1183 13
spec 815 5 816
refl 112
law 1209
subst 1207 111 1066 1208 1210
subst 1185 1083 1182 1206 1211
subst 1184 112 1182 1212 1210
+ 802 5
+ 5 329
+ 1215 17
= 1216 1
+ 1 111
+ 5 792
= 1219 8
refl 1218
law 1221
subst 1220 111 1066 1208 1222
+ 1215 1
+ 5 600
= 1224 1225
spec 22 96 1085
spec 1226 5 1227
subst 1217 1218 1182 1223 1228
= 1180 42
refl 1166
law 1231
subst 1230 97 802 817 1232
subst 1181 1214 1182 1229 1233
subst 1181 1182 112 1213 1234
subst 1181 112 18 257 1235
mp 1167 1179 1236
mp 98 1165 1237
intro 1238
mp 1164 257 1239
intro 1240
gen 1241
mp 115 257 1242
intro 1243
dne 1244
intro 1245
gen 1246
gen 1247
gen 1248
mp 120 1160 1249
intro 1250
= 826 96
imp 1252 83
all 1253
imp 1254 83
+ 329 8
= 1256 17
spec 1253 8 257
+ 824 18
= 1259 1
= 1 594
refl 97
law 1262
subst 1261 97 17 257 1263
subst 791 17 97 1264 798
= 1259 13
= 1 329
= 1 1171
refl 594
law 1269
subst 1268 594 96 257 1270
refl 96
law 1272
subst 1267 96 594 1271 1273
+ 1 1215
+ 1171 5
= 1 1276
= 1276 1
+ 17 824
+ 1279 5
= 1280 1
+ 5 814
spec 32 329 1190
+ 824 5
+ 17 1284
= 1285 25
+ 1 824
= 826 1287
spec 15 329 257
spec 1288 1 1289
refl 1225
law 1291
subst 1286 600 814 1290 1292
+ 1279 1
+ 17 826
= 1294 1295
spec 1201 329 1202
spec 1296 1 1297
subst 1281 1225 1282 1293 1298
subst 1281 1282 1275 1283 1299
= 1276 13
spec 1288 5 1289
refl 595
law 1303
subst 1301 594 1215 1302 1304
subst 1278 1224 1275 1300 1305
subst 1277 595 1275 1306 1304
+ 329 13
+ 5 17
+ 824 1309
= 1310 1
+ 1 594
+ 5 1171
= 1313 8
refl 1312
law 1315
subst 1314 594 1215 1302 1316
v n6
+ 1318 8
+ 1318 1
+ 5 1320
= 1319 1321
all 1322
spec 34 329 257
spec 1323 1 1324
spec 828 5 1325
subst 1311 1312 1275 1317 1326
= 1259 826
refl 1256
law 1329
subst 1328 8 13 1003 1330
subst 1260 1308 1275 1327 1331
subst 1260 1275 595 1307 1332
subst 1266 594 96 1274 1333
subst 1260 97 17 1265 1334
mp 1257 1258 1335
intro 1336
mp 1255 257 1337
intro 1338
gen 1339
mp 100 257 1340
intro 1341
dne 1342
mp 604 257 1343
intro 1344
gen 1345
mp 100 257 1346
intro 1347
dne 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
mp 110 1251 1354
intro 1355
= 665 1
spec 90 0 257
= 667 1
subst 1359 5 1 257 671
mp 1357 1358 1360
intro 1361
intro 1362
gen 1363
gen 1364
mp 95 1356 1365
intro 1366
spec 84 1 257
spec 3 1 257
mp 3 1368 1369
intro 1370
gen 1371
mp 87 1367 1372
intro 1373
* 69 146
* 5 146
* 17 1376
= 1375 1377
imp 78 1378
all 1379
* 59 0
* 5 193
= 1381 1382
ind 78
* 69 0
= 1385 1
* 5 0
* 17 0
= 1388 70
= 1 1387
refl 193
law 1391
subst 1390 193 0 275 1392
refl 1387
law 1394
subst 1389 0 193 1393 1395
= 1 1388
mul0 5
law 1398
subst 1397 1387 0 1399 1395
subst 266 1387 1382 1396 1400
mul0 59
law 1402
subst 1386 0 1382 1401 1403
mp 1383 1384 1404
* 287 6
= 1406 1
+ 76 69
+ 288 287
= 1409 1
+ 77 69
+ 292 287
= 1412 1
+ 59 5
* 17 1414
+ 69 17
* 96 1416
= 1417 301
* 17 6
= 1 1419
mulS 5 1
law 1421
refl 1376
law 1423
subst 1420 1376 1414 1422 1424
refl 1415
law 1426
subst 1418 1414 1376 1425 1427
= 1 1417
+ 69 1
* 96 1430
+ 292 301
= 1431 1432
* 329 8
* 329 1
+ 330 1435
= 1434 1436
all 1437
spec 74 17 257
spec 1438 59 1439
spec 1433 5 1440
subst 1429 1415 1411 1441 1427
subst 1413 1415 1377 1428 1442
+ 1 287
= 1409 1444
refl 1408
law 1446
subst 1445 76 77 257 1447
subst 1410 1411 1377 1443 1448
mulS 69 1
law 1450
subst 1407 1408 1377 1449 1451
intro 1452
gen 1453
mp 1380 1405 1454
gen 1455
gen 1456
mp 81 1374 1457
intro 1458
* 17 973
* 17 146
+ 69 1461
= 1460 1462
imp 72 1463
all 1464
* 5 727
+ 59 1387
= 1466 1467
ind 72
* 17 665
= 1470 1
= 69 1
+ 59 0
+ 69 0
= 1474 1430
refl 1473
law 1476
subst 1475 0 1387 1400 1477
= 1 1474
add0 59
law 1480
subst 1479 1473 59 1481 1477
subst 1472 1473 1467 1478 1482
= 1470 70
refl 1466
law 1485
subst 1484 727 1 731 1486
subst 1471 59 1467 1483 1487
mp 1468 1469 1488
* 96 987
= 1490 1
* 17 9
s 18
* 96 1493
= 1494 1
+ 68 17
* 96 18
+ 1497 96
= 1498 1
+ 71 17
+ 287 318
+ 1501 96
= 1502 1
+ 70 17
+ 69 1504
+ 318 96
+ 287 1506
+ 287 1
= 1507 1508
* 96 6
= 1 1510
mulS 17 1
law 1512
refl 1461
law 1514
subst 1511 1461 1504 1513 1515
refl 1505
law 1517
subst 1509 1504 1461 1516 1518
+ 1501 1
+ 318 1
+ 287 1521
= 1520 1522
* 329 96
+ 1524 5
+ 1525 1
+ 1524 8
= 1526 1527
all 1528
spec 23 69 257
spec 1529 70 1530
spec 1523 17 1531
subst 1503 1505 1462 1519 1532
= 1498 802
refl 1496
law 1535
subst 1534 68 71 257 1536
subst 1499 1500 1462 1533 1537
mulS 17 8
law 1539
subst 1495 1496 1462 1538 1540
= 1490 301
addS 5 1
law 1543
refl 1460
law 1545
subst 1542 973 9 1544 1546
subst 1491 1492 1462 1541 1547
intro 1548
gen 1549
mp 1465 1489 1550
gen 1551
gen 1552
mp 75 1459 1553
intro 1554
* 146 5
= 1376 1556
imp 65 1557
all 1558
= 193 48
ind 65
= 1387 1
subst 1562 0 48 457 275
mp 1560 1561 1563
= 1419 1
= 1416 1
+ 64 5
* 6 17
= 1 1568
spec 62 1 257
spec 61 5 1570
refl 1556
law 1572
subst 1569 1556 1567 1571 1573
= 1416 42
refl 1414
law 1576
subst 1575 59 64 257 1577
subst 1566 1567 1556 1574 1578
subst 1565 1414 1556 1579 1422
intro 1580
gen 1581
mp 1559 1564 1582
gen 1583
mp 67 1555 1584
intro 1585
* 6 146
+ 1376 146
= 1587 1588
imp 61 1589
all 1590
* 146 0
+ 193 0
= 1592 1593
ind 61
* 6 0
= 1596 1
+ 1387 0
= 1 1598
add0 193
law 1600
refl 1593
law 1602
subst 1599 1593 193 1601 1603
subst 266 193 1593 1604 1393
mul0 146
law 1606
subst 1597 0 1593 1605 1607
mp 1594 1595 1608
* 121 6
= 1610 1
+ 58 6
* 121 5
+ 1613 121
= 1614 1
+ 60 6
+ 69 5
+ 1617 121
= 1618 1
+ 60 5
s 1620
+ 1617 17
s 1622
= 1623 1
+ 1414 1
s 1625
+ 1416 5
s 1627
= 1628 1
+ 1414 146
+ 1416 6
= 1631 975
refl 1630
law 1633
subst 1632 1414 1376 1425 1634
= 1 1631
addS 1414 1
law 1637
subst 1636 1630 1626 1638 1634
subst 1629 1630 1588 1635 1639
= 1623 146
+ 1617 1
+ 1430 5
= 1642 1643
+ 287 5
+ 1645 1
+ 1508 5
= 1646 1647
all 1648
spec 29 59 257
spec 1649 1 1650
spec 1644 5 1651
refl 1621
law 1653
subst 1641 1620 1625 1652 1654
subst 1624 1626 1588 1640 1655
addS 60 5
law 1657
subst 1619 1621 1588 1656 1658
= 1614 979
refl 1612
law 1661
subst 1660 58 60 257 1662
subst 1615 1616 1588 1659 1663
mulS 6 1
law 1665
subst 1611 1612 1588 1664 1666
intro 1667
gen 1668
mp 1591 1609 1669
gen 1670
mp 63 1586 1671
intro 1672
* 51 146
= 1674 146
imp 56 1675
all 1676
* 51 0
= 1678 0
ind 56
mul0 51
law 1681
mp 1679 1680 1682
* 51 6
= 1684 1
+ 55 51
+ 421 51
= 1687 1
+ 55 0
s 1689
+ 421 0
s 1691
= 1692 1
s 55
s 421
= 1695 146
refl 1694
law 1697
subst 1696 55 1 257 1698
= 1692 146
add0 55
law 1701
refl 1690
law 1703
subst 1700 1689 55 1702 1704
subst 1693 1694 146 1699 1705
addS 55 0
law 1707
subst 1688 1690 146 1706 1708
mulS 51 1
law 1710
subst 1685 1686 146 1709 1711
intro 1712
gen 1713
mp 1677 1683 1714
mp 57 1673 1715
intro 1716
* 5 51
= 1718 1
+ 193 1
+ 1387 5
= 1721 1
= 1721 13
refl 1720
law 1724
subst 1723 193 0 275 1725
subst 1722 2 1 1369 1726
mulS 1 0
law 1728
subst 1719 1720 1 1727 1729
gen 1730
mp 54 1717 1731
intro 1732
* 0 146
= 1734 0
imp 49 1735
all 1736
= 510 0
ind 49
mp 1738 1739 514
* 0 6
= 1741 1
+ 48 0
+ 448 0
= 1744 1
add0 48
law 1746
subst 1745 48 0 257 1747
mulS 0 1
law 1749
subst 1742 1743 0 1748 1750
intro 1751
gen 1752
mp 1737 1740 1753
mp 50 1733 1754
intro 1755
= 97 25
= 96 17
imp 1757 1758
= 600 8
= 329 5
imp 1760 1761
all 1762
spec 40 17 257
spec 1763 5 1764
spec 1759 1 1765
= 111 1
= 1066 1
spec 14 5 721
subst 1768 13 8 1769 257
subst 1767 42 8 1770 1109
mp 36 1766 1771
intro 1772
gen 1773
gen 1774
gen 1775
mp 47 1756 1776
intro 1777
+ 17 146
= 1779 973
imp 1780 37
imp 38 1781
all 1782
= 665 727
imp 1784 88
ind 38
subst 1359 727 1 731 257
subst 763 665 1 1787 994
intro 1788
mp 1785 1786 1789
= 1061 9
inj 25 8
law 1792
+ 96 6
= 1794 1
subst 1795 973 9 1544 257
= 1 1794
addS 17 1
law 1798
refl 1779
law 1800
subst 1797 1779 1061 1799 1801
subst 1064 1779 9 1796 1802
mp 1791 1793 1803
mp 36 257 1804
intro 1805
intro 1806
gen 1807
mp 1783 1790 1808
gen 1809
gen 1810
mp 41 1778 1811
intro 1812
+ 96 18
= 1814 1
+ 96 17
+ 1816 5
= 1817 1
+ 1309 1
+ 17 96
+ 1820 1
+ 17 97
= 1821 1822
spec 1201 17 1202
spec 1823 1 1824
= 1817 13
spec 1077 5 1078
refl 19
law 1828
subst 1826 18 1309 1827 1829
subst 1818 1819 31 1825 1830
= 1 1817
+ 1816 1
+ 96 25
= 1833 1834
= 595 1256
all 1836
spec 23 17 257
spec 1837 5 1838
spec 1835 1 1839
subst 1832 19 20 1840 1829
subst 1815 19 31 1831 1841
gen 1842
gen 1843
gen 1844
mp 35 1813 1845
intro 1846
+ 17 13
+ 111 17
= 1 1849
spec 1837 1 1838
spec 1200 5 1851
refl 26
law 1853
subst 1850 26 1848 1852 1854
= 1814 97
refl 20
law 1857
subst 1856 8 13 1003 1858
subst 1815 1848 26 1855 1859
subst 1818 20 26 1860 1840
gen 1861
gen 1862
gen 1863
mp 30 1847 1864
intro 1865
+ 18 146
+ 17 973
= 1867 1868
imp 21 1869
all 1870
+ 8 0
+ 5 727
= 1872 1873
ind 21
+ 18 0
= 1876 1
= 18 25
= 1 665
refl 727
law 1880
subst 1879 727 1 731 1881
refl 8
law 1883
subst 1878 1 727 1882 1884
add0 8
law 1886
subst 1877 8 1873 1885 1887
mp 1874 1875 1888
+ 1816 6
= 1890 1
s 19
s 1817
= 1893 1
s 20
s 1814
= 1896 1
+ 17 9
+ 96 1493
= 1899 97
= 1 987
subst 1901 973 9 1544 1034
refl 1898
law 1903
subst 1900 9 973 1902 1904
= 1 1899
addS 17 8
law 1907
subst 1906 1898 1895 1908 1904
subst 1897 1898 1868 1905 1909
= 1893 146
refl 1892
law 1912
subst 1911 19 20 257 1913
subst 1894 1895 1868 1910 1914
addS 18 1
law 1916
subst 1891 1892 1868 1915 1917
intro 1918
gen 1919
mp 1871 1889 1920
gen 1921
gen 1922
mp 24 1866 1923
intro 1924
+ 146 5
= 973 1926
imp 14 1927
all 1928
= 727 2
ind 14
+ 0 5
= 1 1932
refl 2
law 1934
subst 1933 2 1 1369 1935
subst 1357 1 2 1936 731
mp 1930 1931 1937
= 1493 1
s 13
+ 6 17
= 1 1941
spec 11 1 257
spec 10 5 1943
refl 1926
law 1945
subst 1942 1926 1940 1944 1946
= 1493 146
refl 9
law 1949
subst 1948 8 13 257 1950
subst 1939 1940 1926 1947 1951
subst 988 9 1926 1952 1544
intro 1953
gen 1954
mp 1929 1938 1955
gen 1956
mp 16 1925 1957
intro 1958
+ 6 146
s 973
= 1960 1961
imp 10 1962
all 1963
+ 146 0
= 1965 728
ind 10
+ 6 0
= 1968 1
subst 926 1 727 1882 949
add0 146
law 1971
subst 1969 146 728 1970 1972
mp 1966 1967 1973
+ 121 6
= 1975 1
s 7
s 989
= 1978 1
s 9
s 1493
= 1981 146
refl 1980
law 1983
subst 1982 9 973 1902 1984
= 1978 146
refl 1977
law 1987
subst 1986 7 9 257 1988
subst 1979 1980 1961 1985 1989
addS 6 1
law 1991
subst 1976 1977 1961 1990 1992
intro 1993
gen 1994
mp 1964 1974 1995
gen 1996
mp 12 1959 1997
intro 1998
+ 0 146
= 2000 146
imp 3 2001
all 2002
+ 0 0
= 2004 0
ind 3
add0 0
law 2007
mp 2005 2006 2008
+ 0 6
= 2010 1
s 2
s 1932
= 2013 146
refl 2012
law 2015
subst 2014 2 1 257 2016
addS 0 1
law 2018
subst 2011 2012 146 2017 2019
intro 2020
gen 2021
mp 2003 2009 2022
mp 4 1999 2023"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    ((((0 = (Nat.succ 0)) → False) → ((((∀ n0 : Nat, ((n0 * 0) = 0)) → ((((∀ n0 : Nat, ((0 * n0) = 0)) → ((((∀ n0 : Nat, ((n0 * (Nat.succ 0)) = n0)) → ((((∀ n0 : Nat, (((Nat.succ 0) * n0) = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) * n2) = (n0 * (n1 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 * (n1 * n2)) = (n1 * (n0 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) * n2) = ((n0 * n2) * n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 * n1) = (Nat.succ 0)) → (n0 = (Nat.succ 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 * n1) = (Nat.succ 0)) → (n1 = (Nat.succ 0)))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((n0 * n0) = n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((0 = (Nat.succ 0)) → False) ∧ ((∀ n0 : Nat, ((n0 * 0) = 0)) ∧ ((∀ n0 : Nat, ((0 * n0) = 0)) ∧ ((∀ n0 : Nat, ((n0 * (Nat.succ 0)) = n0)) ∧ ((∀ n0 : Nat, (((Nat.succ 0) * n0) = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) * n2) = (n0 * (n1 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 * (n1 * n2)) = (n1 * (n0 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) * n2) = ((n0 * n2) * n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0)))) → (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0)))) → (((n0 * n1) = (Nat.succ 0)) → (n0 = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → (((n0 * n1) = (Nat.succ 0)) → (n1 = (Nat.succ 0)))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → ((n0 * n0) = n0))))))))))))))) :=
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
