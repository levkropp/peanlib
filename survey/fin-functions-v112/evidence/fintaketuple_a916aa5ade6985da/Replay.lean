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
  peanis_table% "v n2
z
s 1
+ 0 2
v n0
+ 3 4
v n1
+ 6 2
= 5 7
bot
imp 8 9
all 10
imp 11 9
+ 0 4
= 13 6
imp 14 9
all 15
imp 16 9
imp 12 17
all 18
all 19"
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
imp 174 83
hyp
spec 180 0 225
spec 179 8 226
+ 8 54
+ 228 20
s 229
+ 230 0
= 231 229
imp 232 83
all 233
imp 234 83
+ 0 54
+ 236 8
spec 143 237 225
+ 20 54
+ 239 9
+ 240 0
= 241 229
imp 242 83
all 243
imp 244 83
= 231 240
imp 246 83
all 247
imp 248 83
+ 239 96
s 250
+ 251 0
+ 96 54
+ 253 130
= 252 254
imp 255 83
all 256
imp 257 83
+ 254 0
= 259 8
imp 260 83
all 261
imp 262 83
= 252 8
imp 264 83
all 265
imp 266 83
imp 263 267
imp 258 268
+ 253 111
s 270
+ 271 0
= 272 20
imp 273 83
all 274
imp 275 83
= 272 8
imp 277 83
all 278
imp 279 83
imp 92 280
imp 276 281
all 282
+ 228 147
s 237
spec 109 285 225
spec 283 284 286
spec 269 237 287
+ 285 1
= 289 284
spec 247 1 225
+ 230 1
= 292 0
* 54 8
s 54
+ 294 295
+ 55 296
= 0 240
= 240 0
+ 294 54
+ 51 300
* 1 8
+ 302 54
+ 55 303
+ 301 304
+ 300 303
= 306 296
+ 1 54
= 308 54
* 54 20
+ 310 54
+ 195 54
+ 311 312
+ 310 295
= 313 314
+ 51 311
+ 55 312
+ 316 317
+ 55 314
= 318 319
imp 315 320
imp 309 321
* 54 96
+ 323 54
* 1 96
+ 325 54
+ 324 326
= 327 8
+ 51 324
+ 55 326
+ 329 330
+ 55 8
= 331 332
imp 328 333
imp 309 334
all 335
= 308 20
* 54 111
+ 338 54
* 1 111
+ 340 54
+ 339 341
= 342 8
+ 51 339
+ 55 341
+ 344 345
= 346 213
imp 343 347
imp 337 348
all 349
all 350
* 54 203
+ 352 54
+ 353 96
= 354 8
+ 51 353
+ 55 96
+ 356 357
= 358 213
imp 355 359
imp 337 360
all 361
all 362
all 363
+ 51 111
+ 365 357
= 366 213
imp 207 367
imp 337 368
all 369
all 370
all 371
all 372
+ 1 203
= 374 20
+ 365 211
= 376 213
imp 207 377
imp 375 378
all 379
all 380
all 381
all 382
all 383
spec 222 1 225
spec 384 54 385
spec 373 300 386
spec 364 303 387
spec 351 54 388
spec 336 296 389
spec 322 0 390
spec 6 54 225
mp 309 391 392
+ 54 54
= 394 295
+ 54 1
= 396 54
+ 55 54
+ 51 54
+ 398 399
+ 55 295
= 400 401
imp 395 402
imp 397 403
= 394 8
= 400 332
imp 405 406
imp 397 407
all 408
= 396 20
= 400 213
imp 405 411
imp 410 412
all 413
all 414
+ 54 96
= 416 8
+ 51 96
+ 398 418
= 419 213
imp 417 420
imp 410 421
all 422
all 423
all 424
+ 55 111
+ 426 418
= 427 213
imp 207 428
imp 410 429
all 430
all 431
all 432
all 433
+ 54 203
= 435 20
+ 426 211
= 437 213
imp 207 438
imp 436 439
all 440
all 441
all 442
all 443
all 444
spec 222 54 225
spec 445 1 446
spec 434 54 447
spec 425 54 448
spec 415 54 449
spec 409 295 450
spec 404 8 451
spec 3 54 225
mp 397 452 453
= 394 0
s 396
= 456 147
refl 456
law 458
subst 457 396 54 453 459
addS 54 1
law 461
subst 455 456 295 460 462
mp 395 454 463
mp 307 393 464
= 147 304
= 228 301
+ 302 311
= 239 468
= 9 0
+ 468 0
= 240 471
imp 470 472
imp 469 473
= 253 8
= 130 0
= 254 11
imp 476 477
imp 475 478
all 479
+ 111 54
= 481 8
+ 481 20
= 483 11
imp 183 484
imp 482 485
all 486
all 487
spec 190 228 225
spec 488 147 489
spec 480 301 490
spec 474 304 491
= 239 0
+ 294 1
+ 51 494
+ 51 303
+ 495 496
+ 494 303
= 498 300
+ 1 1
= 500 1
+ 310 1
+ 502 312
= 503 311
+ 51 502
+ 51 312
+ 505 506
= 507 316
imp 504 508
imp 501 509
+ 323 1
+ 511 326
= 512 8
+ 51 511
+ 51 326
+ 514 515
+ 51 8
= 516 517
imp 513 518
imp 501 519
all 520
= 500 20
+ 338 1
+ 523 341
= 524 8
+ 51 523
+ 51 341
+ 526 527
= 528 213
imp 525 529
imp 522 530
all 531
all 532
+ 352 1
+ 534 96
= 535 8
+ 51 534
+ 537 418
= 538 213
imp 536 539
imp 522 540
all 541
all 542
all 543
+ 365 418
= 545 213
imp 207 546
imp 522 547
all 548
all 549
all 550
all 551
spec 384 1 385
spec 552 494 553
spec 544 303 554
spec 533 1 555
spec 521 300 556
spec 510 0 557
spec 3 1 225
mp 501 558 559
+ 55 1
+ 561 399
= 562 398
imp 309 563
imp 397 564
= 308 8
= 562 332
imp 566 567
imp 397 568
all 569
= 562 213
imp 566 571
imp 410 572
all 573
all 574
+ 1 96
= 576 8
+ 561 418
= 578 213
imp 577 579
imp 410 580
all 581
all 582
all 583
spec 434 1 447
spec 584 54 585
spec 575 54 586
spec 570 54 587
spec 565 8 588
mp 397 589 453
mp 309 590 392
mp 499 560 591
= 54 496
= 8 495
+ 302 502
= 20 595
= 54 0
+ 595 0
= 239 598
imp 597 599
imp 596 600
= 253 11
imp 597 602
imp 182 603
all 604
= 111 8
= 117 11
imp 183 607
imp 606 608
all 609
all 610
spec 190 8 225
spec 611 54 612
spec 605 495 613
spec 601 496 614
= 0 595
= 595 0
+ 1 8
spec 6 8 225
+ 1 494
+ 1 502
= 621 5
= 502 0
+ 8 1
add0 8
law 625
= 502 2
spec 56 8 225
refl 494
law 629
subst 627 294 8 628 630
subst 623 624 8 626 631
refl 620
law 633
subst 622 494 8 632 634
+ 0 502
= 595 636
spec 52 0 225
refl 495
law 639
subst 637 51 1 638 640
subst 617 620 618 635 641
subst 617 618 8 619 642
subst 616 495 8 643 640
mp 594 615 644
= 54 303
+ 302 0
= 54 647
imp 597 648
spec 200 0 225
spec 199 54 650
spec 649 303 651
= 54 54
= 54 196
imp 597 654
+ 325 0
= 8 656
imp 88 657
all 658
spec 200 8 225
spec 659 54 660
spec 655 54 661
refl 54
law 663
mp 653 662 664
mp 646 652 665
mp 593 645 666
subst 493 497 301 592 667
mp 467 492 668
+ 54 8
= 670 0
+ 302 1
+ 55 672
+ 496 673
+ 303 672
= 675 303
+ 195 1
+ 312 677
= 678 312
+ 55 677
+ 506 680
= 681 317
imp 679 682
imp 309 683
+ 325 1
+ 326 685
= 686 8
+ 55 685
+ 515 688
= 689 332
imp 687 690
imp 309 691
all 692
+ 340 1
+ 341 694
= 695 8
+ 55 694
+ 527 697
= 698 213
imp 696 699
imp 337 700
all 701
all 702
* 1 203
+ 704 54
+ 705 96
= 706 8
+ 51 705
+ 708 357
= 709 213
imp 707 710
imp 337 711
all 712
all 713
all 714
spec 373 303 386
spec 715 672 716
spec 703 54 717
spec 693 303 718
spec 684 0 719
mp 309 720 392
+ 51 1
+ 399 722
= 723 399
imp 397 724
imp 501 725
= 396 8
= 723 517
imp 727 728
imp 501 729
all 730
= 723 213
imp 727 732
imp 522 733
all 734
all 735
+ 399 418
= 737 213
imp 417 738
imp 522 739
all 740
all 741
all 742
spec 552 54 553
spec 743 1 744
spec 736 1 745
spec 731 54 746
spec 726 8 747
mp 501 748 559
mp 397 749 453
mp 676 721 750
= 0 673
+ 302 312
= 54 753
+ 753 0
= 670 755
imp 88 756
imp 754 757
= 54 8
+ 54 20
= 760 11
imp 183 761
imp 759 762
all 763
all 764
spec 190 54 225
spec 765 0 766
spec 764 496 767
spec 758 673 768
mp 593 769 666
+ 294 677
= 0 771
= 771 0
add0 0
law 774
+ 0 672
+ 8 677
= 777 11
= 677 0
add0 1
law 780
= 677 2
spec 52 8 225
refl 672
law 784
subst 782 302 1 783 785
subst 779 500 1 781 786
refl 776
law 788
subst 778 672 1 787 789
+ 0 677
= 771 791
spec 56 0 225
refl 673
law 794
subst 792 55 0 793 795
subst 773 776 2 790 796
subst 773 2 0 775 797
subst 772 673 0 798 795
mp 752 770 799
subst 671 674 304 751 800
spec 193 0 225
subst 470 192 304 801 802
mp 466 669 803
subst 299 305 297 465 804
refl 284
law 806
subst 298 284 297 805 807
+ 51 672
+ 297 809
+ 296 672
= 811 296
+ 314 677
= 813 314
+ 51 677
+ 319 815
= 816 319
imp 814 817
imp 397 818
+ 323 295
+ 820 685
= 821 8
+ 55 820
+ 51 685
+ 823 824
= 825 332
imp 822 826
imp 397 827
all 828
+ 338 295
+ 830 694
= 831 8
+ 55 830
+ 51 694
+ 833 834
= 835 213
imp 832 836
imp 410 837
all 838
all 839
+ 352 295
+ 841 96
= 842 8
+ 55 841
+ 844 418
= 845 213
imp 843 846
imp 410 847
all 848
all 849
all 850
spec 434 296 447
spec 851 672 852
spec 840 54 853
spec 829 296 854
spec 819 0 855
mp 397 856 453
+ 295 1
= 858 295
+ 401 722
= 860 401
imp 859 861
imp 397 862
= 858 8
= 860 332
imp 864 865
imp 397 866
all 867
= 860 213
imp 864 869
imp 410 870
all 871
all 872
+ 295 96
= 874 8
+ 401 418
= 876 213
imp 875 877
imp 410 878
all 879
all 880
all 881
spec 434 295 447
spec 882 1 883
spec 873 54 884
spec 868 295 885
spec 863 8 886
mp 397 887 453
spec 3 295 225
mp 859 888 889
mp 812 857 890
= 1 809
= 285 297
+ 294 314
= 230 894
= 1 0
+ 894 0
= 292 897
imp 896 898
imp 895 899
= 251 8
+ 251 1
= 902 11
imp 896 903
imp 901 904
all 905
= 271 8
+ 271 20
= 908 11
imp 183 909
imp 907 910
all 911
all 912
spec 190 285 225
spec 913 1 914
spec 906 297 915
spec 900 809 916
= 230 0
+ 54 237
+ 54 229
= 920 0
+ 55 300
+ 496 922
+ 303 300
= 924 296
+ 312 311
= 926 314
+ 55 311
+ 506 928
= 929 319
imp 927 930
imp 309 931
+ 326 324
= 933 8
+ 55 324
+ 515 935
= 936 332
imp 934 937
imp 309 938
all 939
+ 341 339
= 941 8
+ 55 339
+ 527 943
= 944 213
imp 942 945
imp 337 946
all 947
all 948
spec 715 300 716
spec 949 54 950
spec 940 296 951
spec 932 0 952
mp 309 953 392
+ 399 398
= 955 401
imp 395 956
imp 309 957
= 955 332
imp 405 959
imp 309 960
all 961
= 955 213
imp 405 963
imp 337 964
all 965
all 966
+ 399 357
= 968 213
imp 417 969
imp 337 970
all 971
all 972
all 973
spec 373 54 386
spec 974 54 975
spec 967 54 976
spec 962 295 977
spec 958 8 978
mp 309 979 392
mp 395 980 463
mp 925 954 981
= 237 922
= 229 0
= 920 755
imp 984 985
imp 754 986
= 250 0
+ 54 250
= 989 11
imp 988 990
imp 759 991
all 992
spec 765 237 766
spec 993 496 994
spec 987 922 995
mp 593 996 666
+ 304 495
+ 303 494
= 999 300
+ 312 502
= 1001 311
+ 317 505
= 1003 928
imp 1002 1004
imp 397 1005
+ 326 511
= 1007 8
+ 330 514
= 1009 332
imp 1008 1010
imp 397 1011
all 1012
+ 341 523
= 1014 8
+ 345 526
= 1016 213
imp 1015 1017
imp 410 1018
all 1019
all 1020
+ 55 705
+ 1022 418
= 1023 213
imp 707 1024
imp 410 1025
all 1026
all 1027
all 1028
spec 434 303 447
spec 1029 494 1030
spec 1021 54 1031
spec 1013 300 1032
spec 1006 0 1033
mp 397 1034 453
+ 399 561
= 1036 398
imp 397 1037
imp 309 1038
= 1036 332
imp 727 1040
imp 309 1041
all 1042
= 1036 213
imp 727 1044
imp 337 1045
all 1046
all 1047
spec 974 1 975
spec 1048 54 1049
spec 1043 54 1050
spec 1039 8 1051
mp 309 1052 392
mp 397 1053 453
mp 1000 1035 1054
= 236 304
+ 294 312
= 228 1057
+ 1057 0
= 229 1059
imp 183 1060
imp 1058 1061
= 239 8
= 96 0
= 250 11
imp 1064 1065
imp 1063 1066
all 1067
+ 253 20
= 1069 11
imp 183 1070
imp 475 1071
all 1072
all 1073
spec 190 236 225
spec 1074 8 1075
spec 1068 304 1076
spec 1062 495 1077
= 228 0
+ 673 496
+ 672 303
= 1081 303
+ 677 312
= 1083 312
+ 680 506
= 1085 317
imp 1084 1086
imp 397 1087
+ 685 326
= 1089 8
+ 688 515
= 1091 332
imp 1090 1092
imp 397 1093
all 1094
+ 694 341
= 1096 8
+ 697 527
= 1098 213
imp 1097 1099
imp 410 1100
all 1101
all 1102
+ 704 1
+ 1104 96
= 1105 8
+ 55 1104
+ 1107 418
= 1108 213
imp 1106 1109
imp 410 1110
all 1111
all 1112
all 1113
spec 434 672 447
spec 1114 303 1115
spec 1103 54 1116
spec 1095 303 1117
spec 1088 0 1118
mp 397 1119 453
+ 722 399
= 1121 399
imp 309 1122
imp 501 1123
= 1121 517
imp 566 1125
imp 501 1126
all 1127
= 1121 213
imp 566 1129
imp 522 1130
all 1131
all 1132
+ 722 418
= 1134 213
imp 577 1135
imp 522 1136
all 1137
all 1138
all 1139
spec 552 1 553
spec 1140 54 1141
spec 1133 1 1142
spec 1128 54 1143
spec 1124 8 1144
mp 501 1145 559
mp 309 1146 392
mp 1082 1120 1147
= 8 771
+ 771 0
= 228 1150
imp 597 1151
imp 1149 1152
= 239 11
imp 597 1154
imp 40 1155
all 1156
spec 190 0 225
spec 189 54 1158
spec 1157 673 1159
spec 1153 496 1160
mp 752 1161 799
mp 593 1162 666
subst 1079 1080 304 1148 1163
mp 1056 1078 1164
mp 594 1165 644
subst 984 998 922 1055 1166
mp 983 997 1167
subst 921 923 297 982 1168
spec 193 237 225
subst 918 919 297 1169 1170
mp 893 917 1171
= 1 672
= 1 647
imp 896 1174
spec 199 1 650
spec 1175 672 1176
= 1 1
= 1 196
imp 896 1179
spec 659 1 660
spec 1180 1 1181
refl 1
law 1183
mp 1178 1182 1184
mp 1173 1177 1185
mp 892 1172 1186
subst 293 810 297 891 1187
subst 293 297 284 808 1188
mp 290 291 1189
intro 1190
mp 249 288 1191
+ 239 0
= 1193 228
imp 1194 83
all 1195
imp 1196 83
+ 253 0
= 1198 239
imp 1199 83
all 1200
imp 1201 83
+ 239 8
= 259 1203
imp 1204 83
all 1205
imp 1206 83
imp 166 1207
imp 1202 1208
+ 481 0
= 1210 253
imp 1211 83
all 1212
imp 1213 83
+ 483 0
+ 253 8
= 1215 1216
imp 1217 83
all 1218
imp 1219 83
imp 92 1220
imp 1214 1221
all 1222
+ 203 54
+ 1224 0
= 1225 96
imp 1226 83
all 1227
imp 1228 83
+ 1224 20
+ 1230 0
= 1231 119
imp 1232 83
all 1233
imp 1234 83
imp 92 1235
imp 1229 1236
all 1237
all 1238
spec 128 228 225
spec 1239 236 1240
spec 1223 147 1241
spec 1209 8 1242
mp 1197 1243 225
mp 174 1244 225
mp 245 1192 1245
mp 235 238 1246
intro 1247
mp 224 227 1248
intro 1249
gen 1250
gen 1251
intro 1252
v n7
* 1254 8
+ 1255 203
* 202 8
+ 1257 111
+ 1256 1258
= 1259 0
* 204 0
+ 1261 206
+ 1254 202
* 1263 8
+ 203 111
+ 1264 1265
= 1266 0
+ 70 206
* 96 8
+ 1269 1265
+ 1269 0
= 1270 1271
refl 1268
law 1273
subst 1272 206 8 225 1274
+ 64 1265
= 1266 1276
refl 1262
law 1278
subst 1277 204 20 225 1279
subst 1267 1268 213 1275 1280
* 0 203
* 0 202
+ 96 111
+ 1283 1284
+ 1282 1285
= 0 1266
+ 1282 1283
+ 1288 1284
* 8 202
* 8 1254
+ 1290 1291
+ 1292 0
+ 1291 0
+ 1290 1294
= 1293 1295
* 20 1254
+ 1297 8
+ 1298 0
+ 1297 11
= 1299 1300
all 1301
spec 26 1282 225
spec 1302 1283 1303
spec 1296 1284 1304
+ 1288 206
+ 1292 1265
= 1307 1293
+ 203 0
+ 0 203
= 1309 1310
spec 18 111 225
spec 1311 96 1312
refl 1306
law 1314
subst 1308 206 1284 1313 1315
+ 0 1265
= 1266 1317
= 1264 0
+ 203 202
* 1320 0
+ 202 1254
* 1322 8
= 1323 0
+ 210 208
+ 1257 1255
= 1326 0
+ 1282 208
+ 1290 1255
+ 1290 0
= 1329 1330
* 1254 0
* 0 1254
= 1332 1333
spec 66 202 225
spec 1334 0 1335
refl 1328
law 1337
subst 1331 208 1283 1336 1338
+ 0 1255
= 1326 1340
= 208 1283
spec 66 203 225
spec 1342 0 1343
refl 1325
law 1345
subst 1341 210 1282 1344 1346
subst 1327 1328 1288 1339 1347
* 1322 0
+ 208 1332
= 1349 1350
+ 1254 8
* 1352 0
+ 1332 59
= 1353 1354
all 1355
spec 80 203 225
spec 1356 202 1357
spec 1351 0 1358
subst 1324 1325 1288 1348 1359
= 1264 64
+ 1254 0
+ 0 1254
= 1362 1363
spec 18 202 225
spec 1364 203 1365
refl 1261
law 1367
subst 1361 204 1320 1366 1368
subst 1319 1321 1288 1360 1369
subst 1318 1261 1288 1370 1279
subst 1267 1306 1289 1316 1371
subst 1267 1289 1286 1305 1372
subst 1287 1262 1286 1373 1279
+ 1283 111
+ 1282 96
+ 1375 1376
+ 1291 203
+ 1290 111
+ 1378 1379
= 1380 0
+ 1282 1284
+ 1283 1382
+ 1291 1330
= 1384 1295
v n8
* 20 1386
+ 1387 11
+ 1387 0
+ 8 1389
= 1388 1390
all 1391
spec 37 1283 225
spec 1392 1282 1393
spec 1385 1284 1394
+ 111 1376
+ 1283 1396
+ 203 1379
+ 1291 1398
= 1399 1294
= 1398 0
+ 1282 206
+ 1290 1265
= 1403 1330
refl 1402
law 1405
subst 1404 206 1284 1313 1406
+ 203 1330
+ 1290 1309
= 1408 1409
+ 202 11
+ 202 0
+ 8 1412
= 1411 1413
all 1414
spec 37 111 225
spec 1415 1282 1416
spec 1410 96 1417
subst 1401 1402 1382 1407 1418
refl 1397
law 1420
subst 1400 1396 1382 1419 1421
+ 1378 0
+ 1291 1309
= 1423 1424
+ 1387 8
+ 1426 0
= 1427 1388
all 1428
spec 26 1283 225
spec 1429 111 1430
spec 1425 1376 1431
subst 1381 1397 1383 1422 1432
subst 1381 1383 1286 1395 1433
+ 1375 211
+ 1378 1258
= 1436 1423
+ 0 111
= 1258 1438
refl 211
law 1440
subst 1439 210 1282 1344 1441
refl 1435
law 1443
subst 1437 211 1376 1442 1444
+ 0 1258
= 1259 1446
= 1256 1310
refl 209
law 1449
subst 1448 208 1283 1336 1450
refl 212
law 1452
subst 1447 209 1375 1451 1453
subst 1260 1435 1377 1445 1454
subst 1260 1377 1286 1434 1455
subst 1260 1286 1262 1374 1456
subst 1260 1262 213 1281 1457
intro 1458
intro 1459
gen 1460
gen 1461
gen 1462
gen 1463
gen 1464
gen 1465
gen 1466
mp 223 1253 1467
intro 1468
+ 325 8
= 0 1470
= 1470 0
spec 6 0 225
= 1470 16
spec 52 20 225
refl 196
law 1476
subst 1474 195 1 1475 1477
subst 1472 5 0 1473 1478
subst 1471 196 0 1479 1477
subst 183 0 196 1480 225
intro 1481
gen 1482
gen 1483
gen 1484
mp 201 1469 1485
intro 1486
spec 18 0 225
spec 17 54 1488
= 0 228
s 2
s 624
= 1492 147
refl 1491
law 1494
subst 1493 2 0 775 1495
addS 0 1
law 1497
subst 1079 1491 147 1496 1498
refl 236
law 1500
subst 1490 236 147 1499 1501
subst 470 236 192 1489 1502
gen 1503
mp 194 1487 1504
intro 1505
= 206 0
+ 8 20
+ 20 96
= 1509 28
refl 1508
law 1511
subst 1510 20 0 225 1512
+ 0 96
= 206 1514
refl 184
law 1516
subst 1515 96 8 225 1517
subst 1507 1508 11 1513 1518
intro 1519
intro 1520
gen 1521
gen 1522
gen 1523
gen 1524
mp 191 1506 1525
intro 1526
imp 158 83
spec 176 0 225
spec 175 8 1529
mp 1528 1530 225
mp 166 225 1531
intro 1532
dne 1533
intro 1534
gen 1535
gen 1536
mp 181 1527 1537
intro 1538
= 0 8
imp 1540 83
spec 169 0 225
spec 168 8 1542
imp 105 83
= 11 96
imp 1545 83
all 1546
imp 1547 83
imp 1544 1548
spec 160 8 225
spec 1549 0 1550
mp 154 1551 225
mp 158 1543 1552
imp 183 105
spec 94 8 225
spec 1554 0 1555
refl 0
law 1557
subst 1540 0 8 225 1558
mp 88 1556 1559
mp 92 225 1560
intro 1561
mp 1541 1553 1562
intro 1563
gen 1564
gen 1565
mp 177 1539 1566
intro 1567
s 96
+ 1569 0
= 1570 20
imp 1571 83
all 1572
imp 1573 83
spec 152 0 225
mp 146 1575 225
s 111
+ 1577 0
= 1578 96
imp 1579 83
all 1580
imp 1581 83
spec 1580 0 225
+ 1577 8
= 1584 0
= 0 96
= 0 117
refl 119
law 1588
subst 1587 119 20 225 1589
refl 20
law 1591
subst 1586 20 119 1590 1592
= 1584 112
= 0 20
refl 8
law 1596
subst 1595 8 147 225 1597
+ 54 1514
+ 96 147
+ 111 9
= 0 1601
= 1601 0
+ 96 192
+ 111 670
= 1605 0
+ 54 97
+ 111 8
+ 54 1608
= 1609 192
= 112 1438
spec 18 96 225
spec 1611 0 1612
refl 1607
law 1614
subst 1610 97 1514 1613 1615
+ 111 192
+ 54 112
= 1617 1618
+ 203 11
+ 8 1309
= 1620 1621
all 1622
spec 37 96 225
spec 1623 54 1624
spec 1619 0 1625
subst 1606 1607 1599 1616 1626
= 1601 112
refl 1600
law 1629
subst 1628 147 192 1503 1630
subst 1603 1604 1599 1627 1631
subst 1602 1600 1599 1632 1630
+ 416 0
+ 54 111
+ 1635 8
= 1636 0
+ 1635 0
= 1638 1618
+ 670 0
+ 54 11
= 1640 1641
all 1642
spec 26 54 225
spec 1643 96 1644
spec 1639 0 1645
subst 1637 1607 1599 1616 1646
= 1584 16
= 1577 0
spec 1611 54 1612
= 0 481
= 481 0
+ 96 1
s 1653
+ 111 1
s 1655
= 1656 147
add0 96
law 1658
refl 1654
law 1660
subst 1657 1653 96 1659 1661
addS 96 1
law 1663
subst 1652 1654 1569 1662 1664
refl 253
law 1666
subst 1651 253 1569 1665 1667
subst 1649 253 416 1650 1668
refl 1570
law 1670
subst 1648 1569 416 1669 1671
subst 1585 1634 1599 1647 1672
subst 1585 1599 1600 1633 1673
subst 1594 147 8 1598 1674
subst 1585 119 20 1593 1675
mp 1571 1583 1676
intro 1677
mp 1582 225 1678
intro 1679
gen 1680
mp 150 1576 1681
intro 1682
dne 1683
mp 1574 225 1684
intro 1685
= 96 97
subst 1540 0 1 225 1558
= 0 1653
+ 20 1
add0 20
law 1691
refl 1690
law 1693
subst 1689 1690 20 1692 1694
subst 1687 1 0 1688 1695
subst 1064 28 8 225 1696
mp 40 225 1697
intro 1698
dne 1699
mp 1574 225 1700
intro 1701
mp 146 1686 1702
intro 1703
dne 1704
mp 1574 225 1705
intro 1706
gen 1707
mp 91 225 1708
intro 1709
dne 1710
intro 1711
intro 1712
gen 1713
gen 1714
mp 170 1568 1715
intro 1716
= 11 130
imp 1718 83
all 1719
imp 1720 83
imp 178 1721
all 1722
imp 160 1723
all 1724
imp 86 83
= 11 1
imp 1727 83
all 1728
imp 1729 83
imp 1726 1730
all 1731
ind 160
spec 86 0 225
mp 86 225 1734
intro 1735
dne 1736
intro 1737
gen 1738
mp 1732 1733 1739
= 28 1569
imp 1741 83
all 1742
imp 1743 83
= 11 1577
imp 1745 83
all 1746
imp 1747 83
spec 137 0 225
spec 136 20 1749
= 112 8
imp 1751 83
all 1752
imp 1753 83
imp 1754 83
= 11 111
imp 1756 83
all 1757
imp 1758 83
imp 1755 1759
spec 1760 0 225
= 1578 8
imp 1762 83
all 1763
imp 1764 83
= 1578 9
imp 1766 83
all 1767
imp 1768 83
imp 1754 1769
spec 137 20 225
spec 1770 0 1771
mp 105 1772 225
subst 1765 147 8 1598 1773
mp 1574 225 1774
intro 1775
mp 1544 1761 1776
mp 1548 1750 1777
subst 1748 147 8 1598 1778
mp 1744 225 1779
intro 1780
gen 1781
mp 150 1576 1782
intro 1783
dne 1784
mp 1721 225 1785
intro 1786
= 11 1569
imp 1788 83
all 1789
imp 1790 83
spec 86 9 225
subst 1791 1 0 1688 1792
mp 1721 225 1793
intro 1794
mp 146 1787 1795
intro 1796
dne 1797
intro 1798
gen 1799
intro 1800
gen 1801
mp 1725 1740 1802
mp 161 1717 1803
intro 1804
= 147 1
imp 1806 83
= 9 147
imp 1808 83
all 1809
imp 1810 83
imp 1807 1811
imp 152 1812
all 1813
imp 1178 83
= 1 147
imp 1816 83
all 1817
imp 1818 83
imp 1815 1819
ind 152
mp 1178 225 1184
intro 1822
dne 1823
intro 1824
mp 1820 1821 1825
= 147 147
spec 1809 0 225
refl 147
law 1829
mp 1827 1828 1830
intro 1831
intro 1832
intro 1833
gen 1834
mp 1814 1826 1835
mp 153 1805 1836
intro 1837
nz 0
law 1839
+ 8 147
= 1841 624
+ 0 9
= 1843 2
= 9 1
imp 1844 1845
+ 0 130
= 1847 16
= 130 8
imp 1848 1849
all 1850
spec 49 147 225
spec 1851 1 1852
spec 1846 8 1853
+ 20 9
= 1855 0
+ 130 8
= 1857 0
= 0 1690
refl 624
law 1860
subst 1859 624 8 626 1861
subst 1858 8 624 1862 225
+ 54 16
= 0 1857
+ 760 8
= 1866 0
+ 54 21
= 1868 192
= 28 45
spec 18 8 225
spec 1870 0 1871
refl 1641
law 1873
subst 1869 11 16 1872 1874
+ 760 0
+ 54 28
= 1876 1877
spec 1643 8 1644
spec 1878 0 1879
subst 1867 1641 1864 1875 1880
= 1857 16
spec 1870 54 1871
= 0 239
s 1690
= 1885 147
refl 1492
law 1887
subst 1886 624 8 626 1888
addS 8 1
law 1890
subst 493 1492 9 1889 1891
refl 228
law 1893
subst 1884 228 9 1892 1894
subst 476 228 670 1883 1895
refl 10
law 1897
subst 1882 9 670 1896 1898
subst 1858 1640 1864 1881 1899
subst 1865 10 1864 1900 1898
+ 8 192
+ 20 670
= 1903 0
+ 20 192
= 1905 1877
+ 96 11
+ 8 97
= 1907 1908
all 1909
spec 37 8 225
spec 1910 54 1911
spec 1906 0 1912
subst 1904 1641 1864 1875 1913
= 1855 28
refl 1841
law 1916
subst 1915 147 192 1503 1917
subst 1856 1902 1864 1914 1918
subst 1856 1864 10 1901 1919
subst 1856 10 624 1863 1920
mp 1842 1854 1921
mp 1806 1840 1922
mp 83 225 1923
intro 1924
gen 1925
mp 141 225 1926
intro 1927
dne 1928
intro 1929
gen 1930
mp 144 1838 1931
intro 1932
= 1570 130
imp 1934 83
all 1935
imp 1936 83
spec 1935 0 225
+ 1569 8
= 1939 147
= 0 119
refl 28
law 1942
subst 1941 28 8 225 1943
subst 1595 8 28 1944 1597
= 1939 0
+ 54 45
s 28
s 119
= 0 1949
= 1949 0
+ 45 54
+ 8 96
+ 1953 54
= 1954 0
+ 0 760
= 1902 1641
spec 37 0 225
spec 36 54 1958
spec 1957 20 1959
+ 0 239
+ 8 253
= 1962 11
= 97 1514
spec 18 20 225
spec 1964 54 1965
refl 1961
law 1967
subst 1963 239 760 1966 1968
+ 1953 0
= 1970 1908
spec 26 0 225
spec 25 20 1972
spec 1971 54 1973
subst 1955 1961 1956 1969 1974
subst 1955 1956 1947 1960 1975
s 45
= 0 1954
+ 45 1
s 1979
+ 1953 1
s 1981
= 1982 147
add0 45
law 1984
refl 1980
law 1986
subst 1983 1979 45 1985 1987
addS 45 1
law 1989
subst 1955 1980 1977 1988 1990
refl 1952
law 1992
subst 1978 1952 1977 1991 1993
= 1949 147
spec 1964 0 1965
refl 1948
law 1997
subst 1995 28 45 1996 1998
subst 1951 1977 1952 1994 1999
subst 1951 1952 1947 1976 2000
subst 1950 1948 1947 2001 1998
+ 416 8
= 2003 0
+ 54 119
= 2005 192
refl 1877
law 2007
subst 2006 28 45 1996 2008
= 1634 1607
spec 1643 20 1644
spec 2010 0 2011
subst 2004 1877 1947 2009 2012
= 1939 16
= 1569 0
= 0 253
= 253 0
= 1654 147
refl 1885
law 2019
subst 2018 1690 20 1692 2020
addS 20 1
law 2022
subst 2017 1885 130 2021 2023
refl 239
law 2025
subst 2016 239 130 2024 2026
subst 2015 239 760 1966 2027
refl 131
law 2029
subst 2014 130 760 2028 2030
subst 1946 1876 1947 2013 2031
subst 1946 1947 1948 2002 2032
subst 1940 28 8 1945 2033
mp 132 1938 2034
intro 2035
mp 1937 225 2036
intro 2037
gen 2038
mp 91 225 2039
intro 2040
dne 2041
intro 2042
gen 2043
gen 2044
mp 138 1933 2045
intro 2046
+ 203 96
+ 2048 0
= 2049 117
imp 2050 83
all 2051
imp 2052 83
+ 202 111
+ 2054 0
= 2055 2048
imp 2056 83
all 2057
imp 2058 83
+ 2048 11
= 2060 117
spec 2057 11 225
+ 2054 21
= 2063 1514
+ 203 8
= 0 203
+ 202 20
= 0 2067
refl 2065
law 2069
subst 2068 2065 111 225 2070
refl 111
law 2072
subst 2066 111 2065 2071 2073
+ 2067 0
= 2063 2075
= 0 1608
refl 97
law 2078
subst 2077 97 20 225 2079
subst 1586 20 97 2080 1592
= 2063 0
+ 96 203
+ 8 2083
+ 0 2084
+ 2065 97
+ 2067 1608
= 0 2087
= 2087 0
+ 8 203
+ 2090 1514
+ 20 202
+ 8 111
+ 2092 2093
= 2094 0
+ 0 2083
+ 8 2096
spec 1910 0 1911
spec 35 2083 2098
+ 203 1514
+ 8 2100
+ 202 2093
+ 20 2102
= 2103 28
= 2102 0
+ 0 2048
+ 8 2054
= 2107 11
+ 0 202
= 1412 2109
spec 18 203 225
spec 2110 96 2111
refl 2106
law 2113
subst 2108 2048 2083 2112 2114
+ 1254 11
+ 8 1362
= 2116 2117
all 2118
spec 37 203 225
spec 2119 0 2120
spec 1414 96 2121
subst 2105 2106 2096 2115 2122
refl 2101
law 2124
subst 2104 2100 2096 2123 2125
+ 2092 0
+ 20 1412
= 2127 2128
+ 119 0
= 2130 1907
all 2131
spec 26 8 225
spec 2132 203 2133
spec 2129 1514 2134
subst 2095 2101 2097 2126 2135
subst 2095 2097 2085 2099 2136
+ 2090 97
+ 2092 1608
= 2139 2127
refl 2138
law 2141
subst 2140 97 1514 1613 2142
+ 0 1608
= 2087 2144
spec 2110 8 2111
refl 2086
law 2147
subst 2145 2065 2090 2146 2148
subst 2089 2138 2091 2143 2149
subst 2089 2091 2085 2137 2150
subst 2088 2086 2085 2151 2148
+ 2083 16
+ 111 202
+ 2154 1508
= 2155 0
+ 0 2090
+ 96 2157
+ 8 2092
+ 111 2159
= 2160 0
+ 96 2090
+ 0 2162
+ 111 2092
+ 8 2164
= 2165 11
+ 111 28
+ 20 112
= 2167 2168
spec 1623 8 1624
spec 2169 203 2170
refl 2163
law 2172
subst 2166 2162 2084 2171 2173
+ 111 11
+ 8 112
= 2175 2176
spec 1623 0 1624
spec 2177 2090 2178
subst 2161 2163 2085 2174 2179
+ 203 16
+ 96 2181
+ 202 1508
+ 111 2183
= 2184 112
= 2183 0
+ 0 2065
+ 8 2067
= 2188 11
refl 2187
law 2190
subst 2189 2065 2090 2146 2191
spec 1414 8 2121
subst 2186 2187 2157 2192 2193
refl 2182
law 2195
subst 2185 2181 2157 2194 2196
+ 2154 0
+ 111 1412
= 2198 2199
+ 2065 0
= 2201 1620
all 2202
spec 26 96 225
spec 2203 203 2204
spec 2200 16 2205
subst 2156 2182 2158 2197 2206
subst 2156 2158 2085 2180 2207
+ 2083 11
+ 2154 21
= 2210 2198
refl 2209
law 2212
subst 2211 11 16 1872 2213
+ 0 21
= 2063 2215
refl 2060
law 2217
subst 2216 2048 2083 2112 2218
subst 2082 2209 2153 2214 2219
subst 2082 2153 2085 2208 2220
subst 2082 2085 2086 2152 2221
subst 2076 97 20 2081 2222
subst 2064 2065 111 2074 2223
mp 2061 2062 2224
intro 2225
mp 2059 225 2226
intro 2227
gen 2228
mp 100 225 2229
intro 2230
dne 2231
mp 2053 225 2232
intro 2233
gen 2234
mp 115 225 2235
intro 2236
dne 2237
intro 2238
intro 2239
gen 2240
gen 2241
gen 2242
gen 2243
mp 129 2047 2244
intro 2245
= 112 20
imp 2247 83
all 2248
imp 2249 83
= 1309 96
imp 2251 83
all 2252
imp 2253 83
= 2175 20
spec 2252 11 225
+ 203 21
= 2257 0
= 2257 16
= 0 111
+ 203 20
= 0 2261
refl 1608
law 2263
subst 2262 1608 96 225 2264
refl 96
law 2266
subst 2260 96 1608 2265 2267
+ 0 2093
+ 1608 0
+ 2261 8
= 0 2271
= 2271 0
+ 2093 0
+ 20 203
+ 2275 8
= 2276 0
+ 8 1438
spec 35 111 2098
+ 20 2065
= 2280 28
spec 1311 0 1312
refl 2176
law 2283
subst 2281 112 1438 2282 2284
+ 2275 0
+ 20 1309
= 2286 2287
spec 2132 111 2133
spec 2288 0 2289
subst 2277 2176 2278 2285 2290
subst 2277 2278 2269 2279 2291
= 2271 16
spec 1311 8 1312
refl 2270
law 2295
subst 2293 1608 2093 2294 2296
subst 2273 2274 2269 2292 2297
subst 2272 2270 2269 2298 2296
+ 111 16
+ 203 1508
= 2301 0
+ 8 2261
= 2303 11
refl 2144
law 2305
subst 2304 1608 2093 2294 2306
spec 1415 0 1416
spec 1622 8 2308
subst 2302 2144 2269 2307 2309
= 2257 1309
refl 2175
law 2312
subst 2311 11 16 1872 2313
subst 2258 2300 2269 2310 2314
subst 2258 2269 2270 2299 2315
subst 2259 1608 96 2268 2316
subst 2258 97 20 2081 2317
mp 2255 2256 2318
intro 2319
mp 2254 225 2320
intro 2321
gen 2322
mp 100 225 2323
intro 2324
dne 2325
mp 2250 225 2326
intro 2327
gen 2328
mp 100 225 2329
intro 2330
dne 2331
intro 2332
intro 2333
gen 2334
gen 2335
gen 2336
mp 110 2246 2337
intro 2338
= 624 0
spec 90 1 225
= 1690 0
subst 2342 8 0 225 626
mp 2340 2341 2343
intro 2344
intro 2345
gen 2346
gen 2347
mp 95 2339 2348
intro 2349
spec 84 0 225
mp 6 2351 1473
intro 2352
gen 2353
mp 87 2350 2354
intro 2355
* 184 8
= 2357 0
* 0 21
* 8 184
= 2360 0
* 0 20
+ 2362 64
* 8 96
* 8 20
+ 2364 2365
= 2366 0
+ 70 64
+ 1269 2365
= 2369 1271
spec 66 0 225
spec 65 8 2371
refl 2368
law 2373
subst 2370 64 59 2372 2374
+ 0 2365
= 2366 2376
spec 65 20 2371
refl 2363
law 2379
subst 2377 2362 70 2378 2380
subst 2367 2368 77 2375 2381
* 8 97
+ 2364 59
= 2383 2384
spec 74 0 225
spec 73 20 2386
spec 2385 8 2387
subst 2361 2363 77 2382 2388
* 184 0
* 0 184
= 2390 2391
spec 66 21 225
spec 2392 0 2393
subst 2358 2359 77 2389 2394
gen 2395
gen 2396
gen 2397
mp 81 2356 2398
intro 2399
* 20 1841
* 20 147
+ 69 2402
= 2401 2403
imp 72 2404
all 2405
* 8 2
* 8 1
+ 59 2408
= 2407 2409
ind 72
* 20 624
= 2412 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2416 2417
* 20 1
= 0 2419
mul0 8
law 2421
refl 2408
law 2423
subst 2420 2408 1 2422 2424
refl 2415
law 2426
subst 2418 1 2408 2425 2427
= 0 2416
add0 59
law 2430
subst 2429 2415 59 2431 2427
subst 2414 2415 2409 2428 2432
= 2412 70
refl 2407
law 2435
subst 2434 2 0 775 2436
subst 2413 59 2409 2433 2437
mp 2410 2411 2438
* 96 1855
= 2440 0
* 20 12
s 21
* 96 2443
= 2444 0
+ 68 20
* 96 21
+ 2447 96
= 2448 0
+ 71 20
* 96 20
+ 2451 1269
+ 2452 96
= 2453 0
+ 70 20
+ 69 2455
+ 1269 96
+ 2451 2457
+ 2451 0
= 2458 2459
* 96 9
= 0 2461
mulS 20 0
law 2463
refl 2402
law 2465
subst 2462 2402 2455 2464 2466
refl 2456
law 2468
subst 2460 2455 2402 2467 2469
+ 2452 0
+ 2451 1271
= 2471 2472
* 111 96
+ 2474 8
+ 2475 0
+ 2474 11
= 2476 2477
all 2478
spec 26 69 225
spec 2479 70 2480
spec 2473 20 2481
subst 2454 2456 2403 2470 2482
= 2448 1514
refl 2446
law 2485
subst 2484 68 71 225 2486
subst 2449 2450 2403 2483 2487
mulS 20 11
law 2489
subst 2445 2446 2403 2488 2490
* 96 0
= 2440 2492
addS 8 0
law 2494
refl 2401
law 2496
subst 2493 1841 12 2495 2497
subst 2441 2442 2403 2491 2498
intro 2499
gen 2500
mp 2406 2439 2501
gen 2502
gen 2503
mp 75 2400 2504
intro 2505
* 8 147
* 147 8
= 2507 2508
imp 65 2509
all 2510
* 0 1
= 2512 51
ind 65
= 2408 0
= 0 302
refl 51
law 2517
subst 2516 51 1 638 2518
mul0 0
law 2520
subst 2515 1 51 2519 2521
mp 2513 2514 2522
* 20 9
= 2524 0
+ 59 8
+ 69 20
= 2527 0
+ 64 8
* 9 20
= 0 2530
spec 62 0 225
spec 61 8 2532
refl 2508
law 2534
subst 2531 2508 2529 2533 2535
= 2527 45
refl 2526
law 2538
subst 2537 59 64 225 2539
subst 2528 2529 2508 2536 2540
mulS 8 0
law 2542
subst 2525 2526 2508 2541 2543
intro 2544
gen 2545
mp 2511 2523 2546
gen 2547
mp 67 2506 2548
intro 2549
* 9 147
+ 2507 147
= 2551 2552
imp 61 2553
all 2554
* 147 1
+ 2512 1
= 2556 2557
ind 61
* 9 1
= 2560 0
+ 2408 1
= 0 2562
add0 2512
law 2564
refl 2557
law 2566
subst 2563 2557 2512 2565 2567
= 0 2408
refl 2512
law 2570
subst 2569 2512 1 2521 2571
subst 896 2512 2557 2568 2572
mul0 147
law 2574
subst 2561 1 2557 2573 2575
mp 2558 2559 2576
* 130 9
= 2578 0
+ 58 9
* 130 8
+ 2581 130
= 2582 0
+ 60 9
+ 69 8
+ 2585 130
= 2586 0
+ 60 8
s 2588
+ 2585 20
s 2590
= 2591 0
+ 2526 0
s 2593
+ 2527 8
s 2595
= 2596 0
+ 2526 147
+ 2527 9
= 2599 1843
= 0 2524
refl 2507
law 2602
subst 2601 2507 2526 2543 2603
refl 2598
law 2605
subst 2600 2526 2507 2604 2606
= 0 2599
addS 2526 0
law 2609
subst 2608 2598 2594 2610 2606
subst 2597 2598 2552 2607 2611
= 2591 147
+ 2585 0
+ 2417 8
= 2614 2615
+ 2451 8
+ 2617 0
+ 2459 8
= 2618 2619
all 2620
spec 32 59 225
spec 2621 0 2622
spec 2616 8 2623
refl 2589
law 2625
subst 2613 2588 2593 2624 2626
subst 2592 2594 2552 2612 2627
addS 60 8
law 2629
subst 2587 2589 2552 2628 2630
= 2582 1847
refl 2580
law 2633
subst 2632 58 60 225 2634
subst 2583 2584 2552 2631 2635
mulS 9 0
law 2637
subst 2579 2580 2552 2636 2638
intro 2639
gen 2640
mp 2555 2577 2641
gen 2642
mp 63 2550 2643
intro 2644
* 54 147
= 2646 147
imp 56 2647
all 2648
* 54 1
= 2650 1
ind 56
mul0 54
law 2653
mp 2651 2652 2654
* 54 9
= 2656 0
= 300 0
s 561
s 494
= 2660 0
s 55
s 294
= 2663 147
refl 2662
law 2665
subst 2664 55 0 225 2666
= 2660 147
add0 55
law 2669
refl 2659
law 2671
subst 2668 561 55 2670 2672
subst 2661 2662 147 2667 2673
addS 55 1
law 2675
subst 2658 2659 147 2674 2676
mulS 54 0
law 2678
subst 2657 398 147 2677 2679
intro 2680
gen 2681
mp 2649 2655 2682
mp 57 2645 2683
intro 2684
* 1 147
= 2686 1
imp 52 2687
all 2688
* 1 1
= 2690 1
ind 52
mul0 1
law 2693
mp 2691 2692 2694
* 1 9
= 2696 0
= 672 0
add0 51
law 2699
subst 2698 51 1 225 2700
mulS 1 0
law 2702
subst 2697 722 1 2701 2703
intro 2704
gen 2705
mp 2689 2695 2706
mp 53 2685 2707
intro 2708
= 97 28
= 96 20
imp 2710 2711
= 112 11
imp 2713 606
all 2714
spec 43 20 225
spec 2715 8 2716
spec 2712 0 2717
= 119 0
= 1953 0
spec 17 8 1488
subst 2720 16 11 2721 225
subst 2719 45 11 2722 1996
mp 39 2718 2723
intro 2724
gen 2725
gen 2726
gen 2727
mp 50 2709 2728
intro 2729
+ 20 147
= 2731 1841
imp 2732 40
imp 41 2733
all 2734
= 624 2
imp 2736 88
ind 41
subst 2342 2 0 775 225
subst 183 624 0 2739 1862
intro 2740
mp 2737 2738 2741
= 1948 12
inj 28 11
law 2744
+ 96 9
= 2746 0
subst 2747 1841 12 2495 225
= 0 2746
addS 20 0
law 2750
refl 2731
law 2752
subst 2749 2731 1948 2751 2753
subst 1951 2731 12 2748 2754
mp 2743 2745 2755
mp 39 225 2756
intro 2757
intro 2758
gen 2759
mp 2735 2742 2760
gen 2761
gen 2762
mp 44 2730 2763
intro 2764
+ 96 21
= 2766 0
+ 184 8
= 2768 0
+ 1508 0
+ 1509 0
+ 20 97
= 2771 2772
spec 2132 20 2133
spec 2773 0 2774
= 2768 16
spec 1964 8 1965
refl 22
law 2778
subst 2776 21 1508 2777 2779
subst 2769 2770 34 2775 2780
= 0 2768
+ 184 0
+ 96 28
= 2783 2784
= 2270 2175
all 2786
spec 26 20 225
spec 2787 8 2788
spec 2785 0 2789
subst 2782 22 23 2790 2779
subst 2767 22 34 2781 2791
gen 2792
gen 2793
gen 2794
mp 38 2765 2795
intro 2796
+ 20 16
+ 119 20
= 0 2799
spec 2787 0 2788
spec 2131 8 2801
refl 29
law 2803
subst 2800 29 2798 2802 2804
= 2766 97
refl 23
law 2807
subst 2806 11 16 1872 2808
subst 2767 2798 29 2805 2809
subst 2769 23 29 2810 2790
gen 2811
gen 2812
gen 2813
mp 33 2797 2814
intro 2815
+ 21 147
+ 20 1841
= 2817 2818
imp 24 2819
all 2820
+ 11 1
+ 8 2
= 2822 2823
ind 24
+ 21 1
= 2826 0
= 21 28
= 0 624
refl 2
law 2830
subst 2829 2 0 775 2831
refl 11
law 2833
subst 2828 0 2 2832 2834
add0 11
law 2836
subst 2827 11 2823 2835 2837
mp 2824 2825 2838
+ 184 9
= 2840 0
s 22
s 2768
= 2843 0
s 23
s 2766
= 2846 0
+ 20 12
+ 96 2443
= 2849 97
= 0 1855
subst 2851 1841 12 2495 1917
refl 2848
law 2853
subst 2850 12 1841 2852 2854
= 0 2849
addS 20 11
law 2857
subst 2856 2848 2845 2858 2854
subst 2847 2848 2818 2855 2859
= 2843 147
refl 2842
law 2862
subst 2861 22 23 225 2863
subst 2844 2845 2818 2860 2864
addS 21 0
law 2866
subst 2841 2842 2818 2865 2867
intro 2868
gen 2869
mp 2821 2839 2870
gen 2871
gen 2872
mp 27 2816 2873
intro 2874
+ 147 8
= 1841 2876
imp 17 2877
all 2878
= 2 5
ind 17
= 0 618
refl 5
law 2883
subst 2882 5 0 1473 2884
subst 2340 0 5 2885 775
mp 2880 2881 2886
= 2443 0
s 16
+ 9 20
= 0 2890
spec 14 0 225
spec 13 8 2892
refl 2876
law 2894
subst 2891 2876 2889 2893 2895
= 2443 147
refl 12
law 2898
subst 2897 11 16 225 2899
subst 2888 2889 2876 2896 2900
subst 1856 12 2876 2901 2495
intro 2902
gen 2903
mp 2879 2887 2904
gen 2905
mp 19 2875 2906
intro 2907
+ 9 147
s 1841
= 2909 2910
imp 13 2911
all 2912
+ 147 1
= 2914 1491
ind 13
+ 9 1
= 2917 0
subst 1808 0 2 2832 1830
add0 147
law 2920
subst 2918 147 1491 2919 2921
mp 2915 2916 2922
+ 130 9
= 2924 0
s 10
s 1857
= 2927 0
s 12
s 2443
= 2930 147
refl 2929
law 2932
subst 2931 12 1841 2852 2933
= 2927 147
refl 2926
law 2936
subst 2935 10 12 225 2937
subst 2928 2929 2910 2934 2938
addS 9 0
law 2940
subst 2925 2926 2910 2939 2941
intro 2942
gen 2943
mp 2913 2923 2944
gen 2945
mp 15 2908 2946
intro 2947
+ 1 147
= 2949 147
imp 6 2950
all 2951
ind 6
mp 501 2953 781
+ 1 9
= 2955 0
s 5
s 618
= 2958 147
refl 2957
law 2960
subst 2959 5 0 225 2961
addS 1 0
law 2963
subst 2956 2957 147 2962 2964
intro 2965
gen 2966
mp 2952 2954 2967
mp 7 2948 2968
intro 2969
gen 775
mp 4 2970 2971"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = (n1 + (Nat.succ 0)))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) :=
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
