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
= 5 6
bot
imp 7 8
all 9
imp 10 8
s 0
+ 12 4
= 13 6
imp 14 8
all 15
imp 16 8
imp 11 17
all 18
all 19
s 3
+ 21 4
+ 6 2
= 22 23
imp 24 8
all 25
imp 26 8
imp 27 17
all 28
all 29
imp 30 8
imp 20 31
imp 32 8
v n3
+ 34 2
+ 35 4
= 36 0
imp 37 8
all 38
imp 39 8
+ 0 4
= 41 6
+ 2 4
= 43 6
imp 44 8
all 45
imp 46 8
imp 42 47
imp 40 48
all 49
all 50
all 51
imp 52 8
imp 33 53
imp 54 8"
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
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
+ 96 54
+ 220 0
= 221 20
imp 222 83
all 223
imp 224 83
= 188 8
imp 226 83
all 227
imp 228 83
imp 89 229
imp 225 230
all 231
all 232
all 233
+ 20 54
+ 235 0
= 236 8
imp 237 83
all 238
imp 239 83
imp 240 166
all 241
all 242
s 235
+ 244 0
+ 8 54
= 245 246
imp 247 83
all 248
imp 249 83
imp 250 166
all 251
all 252
imp 253 83
imp 243 254
imp 255 83
hyp
imp 158 83
spec 176 0 257
spec 175 8 259
+ 8 20
s 261
+ 262 0
= 263 261
imp 264 83
all 265
imp 266 83
spec 143 16 257
+ 235 8
+ 269 0
= 270 261
imp 271 83
all 272
imp 273 83
= 263 269
imp 275 83
all 276
imp 277 83
+ 20 96
s 279
+ 280 0
+ 220 20
= 281 282
imp 283 83
all 284
imp 285 83
+ 282 0
= 287 8
imp 288 83
all 289
imp 290 83
= 281 8
imp 292 83
all 293
imp 294 83
imp 291 295
imp 286 296
+ 96 111
s 298
+ 299 0
= 300 20
imp 301 83
all 302
imp 303 83
= 300 8
imp 305 83
all 306
imp 307 83
imp 92 308
imp 304 309
all 310
+ 246 0
s 16
spec 109 313 257
spec 311 312 314
spec 297 16 315
+ 313 1
= 317 312
spec 276 1 257
+ 262 1
= 320 0
* 54 8
+ 322 54
+ 55 323
= 0 269
= 269 0
+ 51 323
* 1 8
+ 328 1
+ 55 329
+ 327 330
+ 323 329
= 332 323
+ 1 54
= 334 54
* 54 20
+ 336 54
+ 191 1
+ 337 338
= 339 337
+ 51 337
+ 55 338
+ 341 342
+ 55 337
= 343 344
imp 340 345
imp 335 346
* 54 96
+ 348 54
* 1 96
+ 350 1
+ 349 351
= 352 8
+ 51 349
+ 55 351
+ 354 355
+ 55 8
= 356 357
imp 353 358
imp 335 359
all 360
= 334 20
* 54 111
+ 363 54
* 1 111
+ 365 1
+ 364 366
= 367 8
+ 51 364
+ 55 366
+ 369 370
= 371 209
imp 368 372
imp 362 373
all 374
all 375
* 54 199
+ 377 54
+ 378 96
= 379 8
+ 51 378
+ 55 96
+ 381 382
= 383 209
imp 380 384
imp 362 385
all 386
all 387
all 388
+ 51 111
+ 390 382
= 391 209
imp 203 392
imp 362 393
all 394
all 395
all 396
all 397
+ 1 199
= 399 20
+ 390 207
= 401 209
imp 203 402
imp 400 403
all 404
all 405
all 406
all 407
all 408
spec 218 1 257
spec 409 54 410
spec 398 323 411
spec 389 329 412
spec 376 54 413
spec 361 323 414
spec 347 0 415
spec 6 54 257
mp 335 416 417
+ 54 1
= 419 54
+ 55 54
+ 51 1
+ 421 422
= 423 421
imp 420 424
imp 420 425
= 419 8
= 423 357
imp 427 428
imp 420 429
all 430
= 419 20
= 423 209
imp 427 433
imp 432 434
all 435
all 436
+ 54 96
= 438 8
+ 51 96
+ 421 440
= 441 209
imp 439 442
imp 432 443
all 444
all 445
all 446
+ 55 111
+ 448 440
= 449 209
imp 203 450
imp 432 451
all 452
all 453
all 454
all 455
+ 54 199
= 457 20
+ 448 207
= 459 209
imp 203 460
imp 458 461
all 462
all 463
all 464
all 465
all 466
spec 218 54 257
spec 467 1 468
spec 456 54 469
spec 447 1 470
spec 437 54 471
spec 431 54 472
spec 426 8 473
spec 3 54 257
mp 420 474 475
mp 420 476 475
mp 333 418 477
= 0 330
= 246 327
+ 328 337
= 235 481
+ 481 0
= 269 483
imp 88 484
imp 482 485
= 220 8
= 282 11
imp 179 488
imp 487 489
all 490
+ 111 54
= 492 8
+ 492 20
= 494 11
imp 179 495
imp 493 496
all 497
all 498
spec 186 246 257
spec 499 0 500
spec 491 327 501
spec 486 330 502
= 235 0
+ 322 1
+ 51 505
+ 328 54
+ 51 507
+ 506 508
+ 505 507
= 510 323
+ 1 1
= 512 1
+ 336 1
+ 191 54
+ 514 515
= 516 337
+ 51 514
+ 51 515
+ 518 519
= 520 341
imp 517 521
imp 513 522
+ 348 1
+ 350 54
+ 524 525
= 526 8
+ 51 524
+ 51 525
+ 528 529
+ 51 8
= 530 531
imp 527 532
imp 513 533
all 534
= 512 20
+ 363 1
+ 365 54
+ 537 538
= 539 8
+ 51 537
+ 51 538
+ 541 542
= 543 209
imp 540 544
imp 536 545
all 546
all 547
+ 377 1
+ 549 96
= 550 8
+ 51 549
+ 552 440
= 553 209
imp 551 554
imp 536 555
all 556
all 557
all 558
+ 390 440
= 560 209
imp 203 561
imp 536 562
all 563
all 564
all 565
all 566
spec 409 1 410
spec 567 505 568
spec 559 507 569
spec 548 1 570
spec 535 323 571
spec 523 0 572
spec 3 1 257
mp 513 573 574
+ 55 1
+ 51 54
+ 576 577
= 578 421
imp 335 579
imp 420 580
= 334 8
= 578 357
imp 582 583
imp 420 584
all 585
= 578 209
imp 582 587
imp 432 588
all 589
all 590
+ 1 96
= 592 8
+ 576 440
= 594 209
imp 593 595
imp 432 596
all 597
all 598
all 599
spec 456 1 469
spec 600 54 601
spec 591 54 602
spec 586 54 603
spec 581 8 604
mp 420 605 475
mp 335 606 417
mp 511 575 607
= 54 508
= 8 506
+ 328 514
= 20 611
= 54 0
+ 611 0
= 235 614
imp 613 615
imp 612 616
= 220 11
imp 613 618
imp 178 619
all 620
= 111 8
= 117 11
imp 179 623
imp 622 624
all 625
all 626
spec 186 8 257
spec 627 54 628
spec 621 506 629
spec 617 508 630
= 0 611
= 611 0
+ 1 8
spec 6 8 257
+ 1 505
+ 1 514
= 637 5
= 514 0
+ 8 1
add0 8
law 641
= 514 2
spec 56 8 257
refl 505
law 645
subst 643 322 8 644 646
subst 639 640 8 642 647
refl 636
law 649
subst 638 505 8 648 650
+ 0 514
= 611 652
spec 52 0 257
refl 506
law 655
subst 653 51 1 654 656
subst 633 636 634 651 657
subst 633 634 8 635 658
subst 632 506 8 659 656
mp 610 631 660
= 54 507
+ 328 0
= 54 663
imp 613 664
spec 196 0 257
spec 195 54 666
spec 665 507 667
= 54 54
= 54 192
imp 613 670
+ 350 0
= 8 672
imp 88 673
all 674
spec 196 8 257
spec 675 54 676
spec 671 54 677
refl 54
law 679
mp 669 678 680
mp 662 668 681
mp 609 661 682
subst 504 509 327 608 683
mp 480 503 684
+ 322 338
= 0 686
= 686 0
add0 0
law 689
+ 0 329
+ 8 338
= 692 11
= 338 0
add0 1
law 695
= 338 2
spec 52 8 257
refl 329
law 699
subst 697 328 1 698 700
subst 694 512 1 696 701
refl 691
law 703
subst 693 329 1 702 704
+ 0 338
= 686 706
spec 56 0 257
refl 330
law 709
subst 707 55 0 708 710
subst 688 691 2 705 711
subst 688 2 0 690 712
subst 687 330 0 713 710
mp 479 685 714
subst 326 331 324 478 715
refl 312
law 717
subst 325 312 324 716 718
+ 51 329
+ 324 720
+ 51 338
+ 344 722
= 723 344
imp 340 724
imp 420 725
+ 55 349
+ 51 351
+ 727 728
= 729 357
imp 353 730
imp 420 731
all 732
+ 55 364
+ 51 366
+ 734 735
= 736 209
imp 368 737
imp 432 738
all 739
all 740
+ 55 378
+ 742 440
= 743 209
imp 380 744
imp 432 745
all 746
all 747
all 748
spec 456 323 469
spec 749 329 750
spec 741 54 751
spec 733 323 752
spec 726 0 753
mp 420 754 475
mp 333 755 477
= 1 720
= 313 324
+ 322 337
= 262 759
= 1 0
+ 759 0
= 320 762
imp 761 763
imp 760 764
= 280 8
+ 280 1
= 767 11
imp 761 768
imp 766 769
all 770
= 299 8
+ 299 20
= 773 11
imp 179 774
imp 772 775
all 776
all 777
spec 186 313 257
spec 778 1 779
spec 771 324 780
spec 765 720 781
= 262 0
+ 54 16
+ 54 261
= 785 0
+ 55 505
+ 508 787
+ 507 505
= 789 323
+ 515 514
= 791 337
+ 55 514
+ 519 793
= 794 344
imp 792 795
imp 335 796
+ 525 524
= 798 8
+ 55 524
+ 529 800
= 801 357
imp 799 802
imp 335 803
all 804
+ 538 537
= 806 8
+ 55 537
+ 542 808
= 809 209
imp 807 810
imp 362 811
all 812
all 813
* 1 199
+ 815 54
+ 816 96
= 817 8
+ 51 816
+ 819 382
= 820 209
imp 818 821
imp 362 822
all 823
all 824
all 825
spec 398 507 411
spec 826 505 827
spec 814 54 828
spec 805 323 829
spec 797 0 830
mp 335 831 417
+ 577 576
= 833 421
imp 420 834
imp 335 835
= 833 357
imp 427 837
imp 335 838
all 839
= 833 209
imp 427 841
imp 362 842
all 843
all 844
+ 577 382
= 846 209
imp 439 847
imp 362 848
all 849
all 850
all 851
spec 398 54 411
spec 852 1 853
spec 845 54 854
spec 840 54 855
spec 836 8 856
mp 335 857 417
mp 420 858 475
mp 790 832 859
= 16 787
+ 328 515
= 54 862
= 261 0
+ 862 0
= 785 865
imp 864 866
imp 863 867
= 54 8
= 279 0
+ 54 279
= 871 11
imp 870 872
imp 869 873
all 874
+ 54 20
= 876 11
imp 179 877
imp 869 878
all 879
all 880
spec 186 54 257
spec 881 16 882
spec 875 508 883
spec 868 787 884
mp 609 885 682
+ 330 506
+ 329 505
= 888 505
+ 338 514
= 890 514
+ 342 518
= 892 793
imp 891 893
imp 420 894
+ 351 524
= 896 8
+ 355 528
= 898 357
imp 897 899
imp 420 900
all 901
+ 366 537
= 903 8
+ 370 541
= 905 209
imp 904 906
imp 432 907
all 908
all 909
+ 815 1
+ 911 96
= 912 8
+ 55 911
+ 914 440
= 915 209
imp 913 916
imp 432 917
all 918
all 919
all 920
spec 456 329 469
spec 921 505 922
spec 910 54 923
spec 902 505 924
spec 895 0 925
mp 420 926 475
+ 422 576
= 928 576
imp 513 929
imp 335 930
= 512 8
= 928 357
imp 932 933
imp 335 934
all 935
= 928 209
imp 932 937
imp 362 938
all 939
all 940
+ 422 382
= 942 209
imp 593 943
imp 362 944
all 945
all 946
all 947
spec 398 1 411
spec 948 1 949
spec 941 54 950
spec 936 1 951
spec 931 8 952
mp 335 953 417
mp 513 954 574
mp 889 927 955
= 8 686
+ 686 0
= 261 958
imp 179 959
imp 957 960
= 96 0
= 279 11
imp 962 963
imp 40 964
all 965
spec 186 0 257
spec 185 8 967
spec 966 330 968
spec 961 506 969
mp 479 970 714
mp 610 971 660
subst 864 887 787 956 972
mp 861 886 973
subst 786 788 324 860 974
spec 189 16 257
subst 783 784 324 975 976
mp 758 782 977
= 1 329
= 1 663
imp 761 980
spec 195 1 666
spec 981 329 982
= 1 1
= 1 192
imp 761 985
spec 675 1 676
spec 986 1 987
refl 1
law 989
mp 984 988 990
mp 979 983 991
mp 757 978 992
subst 321 721 324 756 993
subst 321 324 312 719 994
mp 318 319 995
intro 996
mp 278 316 997
= 287 21
imp 999 83
all 1000
imp 1001 83
imp 92 1002
imp 225 1003
+ 492 0
= 1005 96
imp 1006 83
all 1007
imp 1008 83
+ 494 0
= 1010 119
imp 1011 83
all 1012
imp 1013 83
imp 92 1014
imp 1009 1015
all 1016
+ 199 54
+ 1018 0
= 1019 96
imp 1020 83
all 1021
imp 1022 83
+ 1018 20
+ 1024 0
= 1025 119
imp 1026 83
all 1027
imp 1028 83
imp 92 1029
imp 1023 1030
all 1031
all 1032
spec 128 246 257
spec 1033 0 1034
spec 1017 0 1035
spec 1004 8 1036
mp 240 1037 257
mp 158 1038 257
mp 274 998 1039
mp 267 268 1040
intro 1041
mp 258 260 1042
intro 1043
gen 1044
gen 1045
mp 243 257 1046
+ 246 20
s 1048
+ 1049 0
= 1050 1048
imp 1051 83
all 1052
imp 1053 83
+ 0 54
+ 1055 8
spec 143 1056 257
+ 244 8
+ 1058 0
= 1059 1048
imp 1060 83
all 1061
imp 1062 83
= 1050 1058
imp 1064 83
all 1065
imp 1066 83
+ 235 96
s 1068
+ 1069 0
s 220
+ 1071 20
= 1070 1072
imp 1073 83
all 1074
imp 1075 83
+ 1072 0
= 1077 8
imp 1078 83
all 1079
imp 1080 83
= 1070 8
imp 1082 83
all 1083
imp 1084 83
imp 1081 1085
imp 1076 1086
+ 220 111
s 1088
+ 1089 0
= 1090 20
imp 1091 83
all 1092
imp 1093 83
= 1090 8
imp 1095 83
all 1096
imp 1097 83
imp 92 1098
imp 1094 1099
all 1100
s 246
+ 1102 0
s 1056
spec 109 1104 257
spec 1101 1103 1105
spec 1087 1056 1106
+ 1104 1
= 1108 1103
spec 1065 1 257
+ 1049 1
= 1111 0
s 54
+ 322 1113
+ 55 1114
= 0 1058
= 1058 0
+ 51 1114
+ 1118 330
+ 1114 329
= 1120 1114
+ 336 1113
+ 1122 338
= 1123 1122
+ 51 1122
+ 1125 342
+ 55 1122
= 1126 1127
imp 1124 1128
imp 335 1129
+ 348 1113
+ 1131 351
= 1132 8
+ 51 1131
+ 1134 355
= 1135 357
imp 1133 1136
imp 335 1137
all 1138
+ 363 1113
+ 1140 366
= 1141 8
+ 51 1140
+ 1143 370
= 1144 209
imp 1142 1145
imp 362 1146
all 1147
all 1148
+ 377 1113
+ 1150 96
= 1151 8
+ 51 1150
+ 1153 382
= 1154 209
imp 1152 1155
imp 362 1156
all 1157
all 1158
all 1159
spec 398 1114 411
spec 1160 329 1161
spec 1149 54 1162
spec 1139 1114 1163
spec 1130 0 1164
mp 335 1165 417
+ 1113 1
= 1167 1113
+ 55 1113
+ 1169 422
= 1170 1169
imp 1168 1171
imp 420 1172
= 1167 8
= 1170 357
imp 1174 1175
imp 420 1176
all 1177
= 1170 209
imp 1174 1179
imp 432 1180
all 1181
all 1182
+ 1113 96
= 1184 8
+ 1169 440
= 1186 209
imp 1185 1187
imp 432 1188
all 1189
all 1190
all 1191
spec 456 1113 469
spec 1192 1 1193
spec 1183 54 1194
spec 1178 1113 1195
spec 1173 8 1196
mp 420 1197 475
spec 3 1113 257
mp 1168 1198 1199
mp 1121 1166 1200
= 1102 1118
+ 328 1122
= 244 1203
+ 1203 0
= 1058 1205
imp 88 1206
imp 1204 1207
= 1071 8
= 1072 11
imp 179 1210
imp 1209 1211
all 1212
s 492
= 1214 8
+ 1214 20
= 1216 11
imp 179 1217
imp 1215 1218
all 1219
all 1220
spec 186 1102 257
spec 1221 0 1222
spec 1213 1118 1223
spec 1208 330 1224
= 244 0
+ 54 246
+ 54 235
= 1228 0
+ 508 327
+ 507 323
= 1231 1114
+ 515 337
= 1233 1122
+ 519 341
= 1235 1125
imp 1234 1236
imp 513 1237
+ 525 349
= 1239 8
+ 529 354
= 1241 531
imp 1240 1242
imp 513 1243
all 1244
+ 538 364
= 1246 8
+ 542 369
= 1248 209
imp 1247 1249
imp 536 1250
all 1251
all 1252
+ 819 440
= 1254 209
imp 818 1255
imp 536 1256
all 1257
all 1258
all 1259
spec 567 507 568
spec 1260 323 1261
spec 1253 1 1262
spec 1245 1114 1263
spec 1238 0 1264
mp 513 1265 574
+ 54 54
= 1267 1113
+ 577 421
= 1269 1169
imp 1268 1270
imp 335 1271
= 1267 8
= 1269 357
imp 1273 1274
imp 335 1275
all 1276
= 1269 209
imp 1273 1278
imp 362 1279
all 1280
all 1281
spec 852 54 853
spec 1282 54 1283
spec 1277 1113 1284
spec 1272 8 1285
mp 335 1286 417
= 1267 0
s 419
= 1289 147
refl 1289
law 1291
subst 1290 419 54 475 1292
addS 54 1
law 1294
subst 1288 1289 1113 1293 1295
mp 1268 1287 1296
mp 1232 1266 1297
= 1228 865
imp 504 1299
imp 863 1300
= 220 0
+ 54 220
= 1303 11
imp 1302 1304
imp 869 1305
all 1306
spec 881 246 882
spec 1307 508 1308
spec 1301 327 1309
mp 609 1310 682
mp 480 1311 684
subst 1229 1230 1118 1298 1312
spec 189 246 257
subst 1226 1227 1118 1313 1314
mp 1202 1225 1315
mp 479 1316 714
subst 1117 1119 1115 1201 1317
refl 1103
law 1319
subst 1116 1103 1115 1318 1320
+ 1115 720
+ 1127 722
= 1323 1127
imp 1124 1324
imp 420 1325
+ 55 1131
+ 1327 728
= 1328 357
imp 1133 1329
imp 420 1330
all 1331
+ 55 1140
+ 1333 735
= 1334 209
imp 1142 1335
imp 432 1336
all 1337
all 1338
+ 55 1150
+ 1340 440
= 1341 209
imp 1152 1342
imp 432 1343
all 1344
all 1345
all 1346
spec 456 1114 469
spec 1347 329 1348
spec 1339 54 1349
spec 1332 1114 1350
spec 1326 0 1351
mp 420 1352 475
mp 1121 1353 1200
= 1104 1115
+ 322 1122
= 1049 1356
+ 1356 0
= 1111 1358
imp 761 1359
imp 1357 1360
= 1069 8
+ 1069 1
= 1363 11
imp 761 1364
imp 1362 1365
all 1366
= 1089 8
+ 1089 20
= 1369 11
imp 179 1370
imp 1368 1371
all 1372
all 1373
spec 186 1104 257
spec 1374 1 1375
spec 1367 1115 1376
spec 1361 720 1377
= 1049 0
+ 54 1056
+ 54 1048
= 1381 0
+ 508 324
+ 519 344
= 1384 1127
imp 1234 1385
imp 335 1386
+ 529 727
= 1388 357
imp 1240 1389
imp 335 1390
all 1391
+ 542 734
= 1393 209
imp 1247 1394
imp 362 1395
all 1396
all 1397
spec 826 323 827
spec 1398 54 1399
spec 1392 1114 1400
spec 1387 0 1401
mp 335 1402 417
mp 1232 1403 1297
= 1056 324
= 1048 0
= 1381 865
imp 1406 1407
imp 863 1408
= 1068 0
+ 54 1068
= 1411 11
imp 1410 1412
imp 869 1413
all 1414
spec 881 1056 882
spec 1415 508 1416
spec 1409 324 1417
mp 609 1418 682
+ 55 507
+ 1420 506
+ 55 515
+ 1422 518
= 1423 344
imp 792 1424
imp 420 1425
+ 55 525
+ 1427 528
= 1428 357
imp 799 1429
imp 420 1430
all 1431
+ 55 538
+ 1433 541
= 1434 209
imp 807 1435
imp 432 1436
all 1437
all 1438
+ 55 816
+ 1440 440
= 1441 209
imp 818 1442
imp 432 1443
all 1444
all 1445
all 1446
spec 456 507 469
spec 1447 505 1448
spec 1439 54 1449
spec 1432 323 1450
spec 1426 0 1451
mp 420 1452 475
mp 790 1453 859
= 1055 1420
+ 322 515
= 246 1456
+ 1456 0
= 1048 1458
imp 179 1459
imp 1457 1460
= 235 8
= 1068 11
imp 962 1463
imp 1462 1464
all 1465
all 491
spec 186 1055 257
spec 1467 8 1468
spec 1466 1420 1469
spec 1461 506 1470
= 246 0
+ 330 508
+ 329 507
= 1474 507
+ 338 515
= 1476 515
+ 342 519
= 1478 1422
imp 1477 1479
imp 420 1480
+ 351 525
= 1482 8
+ 355 529
= 1484 357
imp 1483 1485
imp 420 1486
all 1487
+ 366 538
= 1489 8
+ 370 542
= 1491 209
imp 1490 1492
imp 432 1493
all 1494
all 1495
spec 921 507 922
spec 1496 54 1497
spec 1488 507 1498
spec 1481 0 1499
mp 420 1500 475
+ 422 577
= 1502 577
imp 335 1503
imp 513 1504
= 1502 531
imp 582 1506
imp 513 1507
all 1508
= 1502 209
imp 582 1510
imp 536 1511
all 1512
all 1513
+ 422 440
= 1515 209
imp 593 1516
imp 536 1517
all 1518
all 1519
all 1520
spec 567 1 568
spec 1521 54 1522
spec 1514 1 1523
spec 1509 54 1524
spec 1505 8 1525
mp 513 1526 574
mp 335 1527 417
mp 1475 1501 1528
= 246 958
imp 613 1530
imp 957 1531
= 235 11
imp 613 1533
imp 40 1534
all 1535
spec 185 54 967
spec 1536 330 1537
spec 1532 508 1538
mp 479 1539 714
mp 609 1540 682
subst 1472 1473 1420 1529 1541
mp 1455 1471 1542
mp 610 1543 660
subst 1406 1421 324 1454 1544
mp 1405 1419 1545
subst 1382 1383 1115 1404 1546
spec 189 1056 257
subst 1379 1380 1115 1547 1548
mp 1355 1378 1549
mp 757 1550 992
subst 1112 1322 1115 1354 1551
subst 1112 1115 1103 1321 1552
mp 1109 1110 1553
intro 1554
mp 1067 1107 1555
+ 1071 0
= 1557 235
imp 1558 83
all 1559
imp 1560 83
= 1077 269
imp 1562 83
all 1563
imp 1564 83
imp 92 1565
imp 1561 1566
+ 1214 0
= 1568 220
imp 1569 83
all 1570
imp 1571 83
+ 1216 0
+ 220 8
= 1573 1574
imp 1575 83
all 1576
imp 1577 83
imp 92 1578
imp 1572 1579
all 1580
s 1018
+ 1582 0
= 1583 96
imp 1584 83
all 1585
imp 1586 83
+ 1582 20
+ 1588 0
= 1589 119
imp 1590 83
all 1591
imp 1592 83
imp 92 1593
imp 1587 1594
all 1595
all 1596
spec 128 1102 257
spec 1597 1055 1598
spec 1581 0 1599
spec 1567 8 1600
mp 250 1601 257
mp 158 1602 257
mp 1063 1556 1603
mp 1054 1057 1604
intro 1605
mp 258 260 1606
intro 1607
gen 1608
gen 1609
mp 253 1047 1610
intro 1611
mp 256 257 1612
= 11 1
imp 1614 83
all 1615
imp 1616 83
imp 1617 83
spec 175 1 259
+ 20 119
+ 1620 1
s 1621
+ 1622 0
= 1623 1621
imp 1624 83
all 1625
imp 1626 83
+ 34 1
spec 143 1628 257
+ 282 8
+ 1630 0
= 1631 1621
imp 1632 83
all 1633
imp 1634 83
= 1623 1630
imp 1636 83
all 1637
imp 1638 83
+ 96 117
+ 1640 1
s 1641
+ 1642 0
+ 492 96
+ 1644 20
= 1643 1645
imp 1646 83
all 1647
imp 1648 83
+ 1645 0
= 1650 8
imp 1651 83
all 1652
imp 1653 83
= 1643 8
imp 1655 83
all 1656
imp 1657 83
imp 1654 1658
imp 1649 1659
+ 199 96
+ 111 1661
+ 1662 1
s 1663
+ 1664 0
= 1665 20
imp 1666 83
all 1667
imp 1668 83
= 1665 8
imp 1670 83
all 1671
imp 1672 83
imp 92 1673
imp 1669 1674
all 1675
s 1628
spec 109 1677 257
spec 1676 270 1678
spec 1660 1628 1679
+ 1677 1
= 1681 270
spec 1637 1 257
+ 1622 1
= 1684 0
+ 55 759
= 0 1630
= 1630 0
+ 51 759
+ 328 338
+ 55 1690
+ 1689 1691
+ 759 1690
= 1693 759
+ 336 349
+ 191 351
+ 1695 1696
= 1697 1695
+ 51 1695
+ 55 1696
+ 1699 1700
+ 55 1695
= 1701 1702
imp 1698 1703
imp 335 1704
+ 348 364
+ 350 366
+ 1706 1707
= 1708 8
+ 51 1706
+ 55 1707
+ 1710 1711
= 1712 357
imp 1709 1713
imp 335 1714
all 1715
+ 363 378
+ 365 911
+ 1717 1718
= 1719 8
+ 51 1717
+ 55 1718
+ 1721 1722
= 1723 209
imp 1720 1724
imp 362 1725
all 1726
all 1727
* 54 198
+ 1729 54
+ 377 1730
+ 1731 96
= 1732 8
+ 51 1731
+ 1734 382
= 1735 209
imp 1733 1736
imp 362 1737
all 1738
all 1739
all 1740
spec 398 759 411
spec 1741 1690 1742
spec 1728 54 1743
spec 1716 759 1744
spec 1705 0 1745
mp 335 1746 417
= 352 349
= 729 727
imp 1748 1749
imp 420 1750
= 736 357
imp 368 1752
imp 420 1753
all 1754
+ 378 911
= 1756 8
+ 51 911
+ 742 1758
= 1759 209
imp 1757 1760
imp 432 1761
all 1762
all 1763
+ 1730 96
= 1765 8
+ 55 1730
+ 1767 440
= 1768 209
imp 1766 1769
imp 432 1770
all 1771
all 1772
all 1773
spec 456 337 469
spec 1774 338 1775
spec 1764 54 1776
spec 1755 337 1777
spec 1751 8 1778
mp 420 1779 475
spec 426 20 473
mp 420 1781 475
mp 420 1782 475
mp 340 1780 1783
mp 1694 1747 1784
= 0 1691
= 269 1689
+ 328 1695
= 282 1788
+ 1788 0
= 1630 1790
imp 88 1791
imp 1789 1792
= 1644 8
= 1645 11
imp 179 1795
imp 1794 1796
all 1797
+ 1018 111
= 1799 8
+ 1799 20
= 1801 11
imp 179 1802
imp 1800 1803
all 1804
all 1805
spec 186 269 257
spec 1806 0 1807
spec 1798 1689 1808
spec 1793 1691 1809
= 282 0
+ 51 481
+ 51 686
+ 1812 1813
+ 481 686
= 1815 759
+ 191 349
+ 336 351
+ 1817 1818
= 1819 1695
+ 51 1817
+ 51 1818
+ 1821 1822
= 1823 1699
imp 1820 1824
imp 513 1825
+ 350 364
+ 348 366
+ 1827 1828
= 1829 8
+ 51 1827
+ 51 1828
+ 1831 1832
= 1833 531
imp 1830 1834
imp 513 1835
all 1836
+ 365 378
+ 363 911
+ 1838 1839
= 1840 8
+ 51 1838
+ 51 1839
+ 1842 1843
= 1844 209
imp 1841 1845
imp 536 1846
all 1847
all 1848
+ 815 1730
+ 1850 96
= 1851 8
+ 51 1850
+ 1853 440
= 1854 209
imp 1852 1855
imp 536 1856
all 1857
all 1858
all 1859
spec 567 481 568
spec 1860 686 1861
spec 1849 1 1862
spec 1837 759 1863
spec 1826 0 1864
mp 513 1865 574
= 356 727
imp 1748 1867
imp 335 1868
= 371 357
imp 368 1870
imp 335 1871
all 1872
+ 381 914
= 1874 209
imp 1757 1875
imp 362 1876
all 1877
all 1878
+ 51 1730
+ 1880 382
= 1881 209
imp 1766 1882
imp 362 1883
all 1884
all 1885
all 1886
spec 398 337 411
spec 1887 338 1888
spec 1879 54 1889
spec 1873 337 1890
spec 1869 8 1891
mp 335 1892 417
mp 340 1893 1783
mp 1816 1866 1894
= 8 1813
= 235 1812
+ 328 1817
= 220 1898
+ 1898 0
= 282 1900
imp 179 1901
imp 1899 1902
= 1644 11
imp 962 1904
imp 493 1905
all 1906
= 1018 8
= 1024 11
imp 179 1909
imp 1908 1910
all 1911
all 1912
spec 186 235 257
spec 1913 8 1914
spec 1907 1812 1915
spec 1903 1813 1916
+ 51 611
+ 51 862
+ 1918 1919
+ 611 862
= 1921 481
+ 191 524
+ 191 525
+ 1923 1924
= 1925 1817
+ 51 1923
+ 51 1924
+ 1927 1928
= 1929 1821
imp 1926 1930
imp 513 1931
+ 350 537
+ 350 538
+ 1933 1934
= 1935 8
+ 51 1933
+ 51 1934
+ 1937 1938
= 1939 531
imp 1936 1940
imp 513 1941
all 1942
+ 365 549
+ 365 816
+ 1944 1945
= 1946 8
+ 51 1944
+ 51 1945
+ 1948 1949
= 1950 209
imp 1947 1951
imp 536 1952
all 1953
all 1954
+ 1729 1
+ 815 1956
+ 1957 96
= 1958 8
+ 51 1957
+ 1960 440
= 1961 209
imp 1959 1962
imp 536 1963
all 1964
all 1965
all 1966
spec 567 611 568
spec 1967 862 1968
spec 1955 1 1969
spec 1943 481 1970
spec 1932 0 1971
mp 513 1972 574
= 526 349
= 530 354
imp 1974 1975
imp 513 1976
= 543 531
imp 540 1978
imp 513 1979
all 1980
+ 549 816
= 1982 8
+ 552 819
= 1984 209
imp 1983 1985
imp 536 1986
all 1987
all 1988
+ 1956 96
= 1990 8
+ 51 1956
+ 1992 440
= 1993 209
imp 1991 1994
imp 536 1995
all 1996
all 1997
all 1998
spec 567 514 568
spec 1999 515 2000
spec 1989 1 2001
spec 1981 337 2002
spec 1977 8 2003
mp 513 2004 574
spec 581 20 604
mp 420 2006 475
mp 335 2007 417
mp 517 2005 2008
mp 1922 1973 2009
= 54 1919
= 20 1918
+ 328 1923
= 96 2013
+ 2013 0
= 220 2015
imp 613 2016
imp 2014 2017
= 492 11
imp 613 2019
imp 622 2020
all 2021
= 199 8
+ 199 20
= 2024 11
imp 179 2025
imp 2023 2026
all 2027
all 2028
spec 186 20 257
spec 2029 54 2030
spec 2022 1918 2031
spec 2018 1919 2032
= 0 2013
= 2013 0
+ 1 20
spec 6 20 257
+ 1 611
+ 1 1923
= 2039 5
= 1923 0
+ 1 524
= 2042 5
= 524 0
+ 20 1
add0 20
law 2046
= 524 2
spec 56 20 257
refl 514
law 2050
subst 2048 336 20 2049 2051
subst 2044 2045 20 2047 2052
refl 637
law 2054
subst 2043 514 20 2053 2055
+ 0 524
= 1923 2057
refl 611
law 2059
subst 2058 328 1 698 2060
subst 2041 637 2036 2056 2061
subst 2041 2036 20 2037 2062
refl 2038
law 2064
subst 2040 611 20 2063 2065
+ 0 1923
= 2013 2067
refl 1918
law 2069
subst 2068 51 1 654 2070
subst 2035 2038 2036 2066 2071
subst 2035 2036 20 2037 2072
subst 2034 1918 20 2073 2070
mp 2012 2033 2074
spec 665 862 667
= 54 515
spec 671 515 677
= 54 672
imp 613 2079
+ 365 0
= 8 2081
imp 88 2082
all 2083
spec 196 20 257
spec 2084 54 2085
spec 2080 54 2086
mp 669 2087 680
mp 2077 2078 2088
mp 863 2076 2089
mp 2011 2075 2090
subst 1302 1920 1812 2010 2091
mp 1897 1917 2092
+ 328 1818
= 0 2094
= 2094 0
+ 1 686
+ 1 1818
= 2098 5
= 1818 0
+ 20 351
= 2101 28
= 351 0
= 351 2
spec 52 20 257
refl 338
law 2106
subst 2104 191 1 2105 2107
subst 2103 512 1 696 2108
refl 692
law 2110
subst 2102 338 1 2109 2111
+ 0 351
= 1818 2113
refl 686
law 2115
subst 2114 322 8 644 2116
subst 2100 692 640 2112 2117
subst 2100 640 8 642 2118
refl 2097
law 2120
subst 2099 686 8 2119 2121
+ 0 1818
= 2094 2123
refl 1813
law 2125
subst 2124 51 1 654 2126
subst 2096 2097 634 2122 2127
subst 2096 634 8 635 2128
subst 2095 1813 8 2129 2126
mp 1896 2093 2130
subst 1811 1814 1689 1895 2131
mp 1787 1810 2132
+ 322 1696
= 0 2134
= 2134 0
+ 0 1690
+ 8 1696
= 2138 11
= 1696 0
+ 1 338
+ 1 351
= 2142 5
refl 2141
law 2144
subst 2143 338 1 2109 2145
= 1696 2113
refl 1690
law 2148
subst 2147 328 1 698 2149
subst 2140 2141 512 2146 2150
subst 2140 512 1 696 2151
refl 2137
law 2153
subst 2139 1690 1 2152 2154
+ 0 1696
= 2134 2156
refl 1691
law 2158
subst 2157 55 0 708 2159
subst 2136 2137 2 2155 2160
subst 2136 2 0 690 2161
subst 2135 1691 0 2162 2159
mp 1786 2133 2163
subst 1688 1692 1686 1785 2164
refl 270
law 2166
subst 1687 270 1686 2165 2167
+ 51 1690
+ 1686 2169
+ 51 1696
+ 1702 2171
= 2172 1702
imp 1698 2173
imp 420 2174
+ 55 1706
+ 51 1707
+ 2176 2177
= 2178 357
imp 1709 2179
imp 420 2180
all 2181
+ 55 1717
+ 51 1718
+ 2183 2184
= 2185 209
imp 1720 2186
imp 432 2187
all 2188
all 2189
+ 55 1731
+ 2191 440
= 2192 209
imp 1733 2193
imp 432 2194
all 2195
all 2196
all 2197
spec 456 759 469
spec 2198 1690 2199
spec 2190 54 2200
spec 2182 759 2201
spec 2175 0 2202
mp 420 2203 475
mp 1694 2204 1784
= 1 2169
= 1677 1686
+ 322 1695
= 1622 2208
+ 2208 0
= 1684 2210
imp 761 2211
imp 2209 2212
= 1642 8
+ 1642 1
= 2215 11
imp 761 2216
imp 2214 2217
all 2218
= 1664 8
+ 1664 20
= 2221 11
imp 179 2222
imp 2220 2223
all 2224
all 2225
spec 186 1677 257
spec 2226 1 2227
spec 2219 1686 2228
spec 2213 2169 2229
= 1622 0
+ 54 1628
+ 54 1621
= 2233 0
+ 322 514
+ 55 2235
+ 1919 2236
+ 862 2235
= 2238 759
+ 336 524
+ 1924 2240
= 2241 1695
+ 55 2240
+ 1928 2243
= 2244 1702
imp 2242 2245
imp 335 2246
+ 348 537
+ 1934 2248
= 2249 8
+ 55 2248
+ 1938 2251
= 2252 357
imp 2250 2253
imp 335 2254
all 2255
+ 363 549
+ 1945 2257
= 2258 8
+ 55 2257
+ 1949 2260
= 2261 209
imp 2259 2262
imp 362 2263
all 2264
all 2265
* 1 198
+ 2267 54
+ 815 2268
+ 2269 96
= 2270 8
+ 51 2269
+ 2272 382
= 2273 209
imp 2271 2274
imp 362 2275
all 2276
all 2277
all 2278
spec 398 862 411
spec 2279 2235 2280
spec 2266 54 2281
spec 2256 759 2282
spec 2247 0 2283
mp 335 2284 417
= 798 349
= 801 727
imp 2286 2287
imp 335 2288
= 809 357
imp 807 2290
imp 335 2291
all 2292
+ 816 549
= 2294 8
+ 55 549
+ 819 2296
= 2297 209
imp 2295 2298
imp 362 2299
all 2300
all 2301
+ 2268 96
= 2303 8
+ 51 2268
+ 2305 382
= 2306 209
imp 2304 2307
imp 362 2308
all 2309
all 2310
all 2311
spec 398 515 411
spec 2312 514 2313
spec 2302 54 2314
spec 2293 337 2315
spec 2289 8 2316
mp 335 2317 417
spec 836 20 856
mp 335 2319 417
mp 420 2320 475
mp 792 2318 2321
mp 2239 2285 2322
= 1628 2236
+ 328 1924
= 54 2325
= 1621 0
+ 2325 0
= 2233 2328
imp 2327 2329
imp 2326 2330
= 1641 0
+ 54 1641
= 2333 11
imp 2332 2334
imp 869 2335
all 2336
spec 881 1628 882
spec 2337 1919 2338
spec 2331 2236 2339
mp 2011 2340 2090
+ 2236 2169
+ 2235 1690
= 2343 2235
+ 2240 1696
= 2345 2240
+ 2243 2171
= 2347 2243
imp 2346 2348
imp 420 2349
+ 2248 1707
= 2351 8
+ 2251 2177
= 2353 357
imp 2352 2354
imp 420 2355
all 2356
+ 2257 1718
= 2358 8
+ 2260 2184
= 2360 209
imp 2359 2361
imp 432 2362
all 2363
all 2364
+ 377 1956
+ 2366 96
= 2367 8
+ 55 2366
+ 2369 440
= 2370 209
imp 2368 2371
imp 432 2372
all 2373
all 2374
all 2375
spec 456 2235 469
spec 2376 1690 2377
spec 2365 54 2378
spec 2357 2235 2379
spec 2350 0 2380
mp 420 2381 475
+ 514 338
= 2383 514
+ 524 351
= 2385 524
+ 800 728
= 2387 800
imp 2386 2388
imp 420 2389
+ 537 366
= 2391 8
+ 808 735
= 2393 357
imp 2392 2394
imp 420 2395
all 2396
+ 549 911
= 2398 8
+ 2296 1758
= 2400 209
imp 2399 2401
imp 432 2402
all 2403
all 2404
+ 55 1956
+ 2406 440
= 2407 209
imp 1991 2408
imp 432 2409
all 2410
all 2411
all 2412
spec 456 514 469
spec 2413 338 2414
spec 2405 54 2415
spec 2397 514 2416
spec 2390 8 2417
mp 420 2418 475
+ 576 422
= 2420 576
imp 513 2421
imp 420 2422
= 2420 357
imp 932 2424
imp 420 2425
all 2426
= 2420 209
imp 932 2428
imp 432 2429
all 2430
all 2431
spec 600 1 601
spec 2432 54 2433
spec 2427 1 2434
spec 2423 20 2435
mp 420 2436 475
mp 513 2437 574
mp 2384 2419 2438
mp 2344 2382 2439
= 34 2236
+ 322 2240
= 1620 2442
+ 2442 0
= 1621 2444
imp 761 2445
imp 2443 2446
= 1640 8
= 1641 11
imp 761 2449
imp 2448 2450
all 2451
= 1662 8
+ 1662 20
= 2454 11
imp 179 2455
imp 2453 2456
all 2457
all 2458
spec 186 34 257
spec 2459 1 2460
spec 2452 2236 2461
spec 2447 2169 2462
= 1620 0
+ 55 611
+ 1813 2465
+ 686 611
= 2467 2235
+ 1818 1923
= 2469 2240
+ 55 1923
+ 1822 2471
= 2472 2243
imp 2470 2473
imp 335 2474
+ 1828 1933
= 2476 8
+ 55 1933
+ 1832 2478
= 2479 357
imp 2477 2480
imp 335 2481
all 2482
+ 1839 1944
= 2484 8
+ 55 1944
+ 1843 2486
= 2487 209
imp 2485 2488
imp 362 2489
all 2490
all 2491
+ 2267 1
+ 377 2493
+ 2494 96
= 2495 8
+ 51 2494
+ 2497 382
= 2498 209
imp 2496 2499
imp 362 2500
all 2501
all 2502
all 2503
spec 398 686 411
spec 2504 611 2505
spec 2492 54 2506
spec 2483 2235 2507
spec 2475 0 2508
mp 335 2509 417
= 896 524
= 898 800
imp 2511 2512
imp 420 2513
= 905 357
imp 904 2515
imp 420 2516
all 2517
+ 911 549
= 2519 8
+ 914 552
= 2521 209
imp 2520 2522
imp 432 2523
all 2524
all 2525
+ 2493 96
= 2527 8
+ 55 2493
+ 2529 440
= 2530 209
imp 2528 2531
imp 432 2532
all 2533
all 2534
all 2535
spec 456 338 469
spec 2536 514 2537
spec 2526 54 2538
spec 2518 514 2539
spec 2514 8 2540
mp 420 2541 475
spec 931 20 952
mp 335 2543 417
mp 513 2544 574
mp 891 2542 2545
mp 2468 2510 2546
= 28 2465
= 20 2094
= 119 0
+ 2094 0
= 1620 2551
imp 2550 2552
imp 2549 2553
= 117 0
= 1640 11
imp 2555 2556
imp 178 2557
all 2558
spec 627 28 628
spec 2559 1813 2560
spec 2554 2465 2561
mp 1896 2562 2130
+ 1918 1691
+ 611 1690
= 2565 611
+ 1923 1696
= 2567 1923
+ 1927 1700
= 2569 2471
imp 2568 2570
imp 335 2571
+ 1933 1707
= 2573 8
+ 1937 1711
= 2575 357
imp 2574 2576
imp 335 2577
all 2578
+ 1944 1718
= 2580 8
+ 1948 1722
= 2582 209
imp 2581 2583
imp 362 2584
all 2585
all 2586
+ 1960 382
= 2588 209
imp 1959 2589
imp 362 2590
all 2591
all 2592
all 2593
spec 398 611 411
spec 2594 1690 2595
spec 2587 54 2596
spec 2579 611 2597
spec 2572 0 2598
mp 335 2599 417
+ 528 728
= 2601 528
imp 2386 2602
imp 513 2603
+ 541 735
= 2605 531
imp 2392 2606
imp 513 2607
all 2608
+ 552 1758
= 2610 209
imp 2399 2611
imp 536 2612
all 2613
all 2614
spec 1999 338 2000
spec 2615 1 2616
spec 2609 514 2617
spec 2604 8 2618
mp 513 2619 574
mp 2384 2620 2438
mp 2566 2600 2621
= 119 2015
imp 88 2623
imp 2014 2624
spec 2029 0 2030
spec 626 1918 2626
spec 2625 1691 2627
mp 2012 2628 2074
mp 1786 2629 2163
subst 2550 2564 2465 2622 2630
mp 2548 2563 2631
subst 2464 2466 2236 2547 2632
mp 2441 2463 2633
= 1 1690
spec 981 1690 982
= 1 338
spec 986 338 987
= 1 672
imp 761 2639
spec 2084 1 2085
spec 2640 1 2641
mp 984 2642 990
mp 2637 2638 2643
mp 2635 2636 2644
mp 2206 2634 2645
subst 2327 2342 2236 2440 2646
mp 2324 2341 2647
subst 2234 2237 1686 2323 2648
spec 189 1628 257
subst 2231 2232 1686 2649 2650
mp 2207 2230 2651
mp 2206 2652 2645
subst 1685 2170 1686 2205 2653
subst 1685 1686 270 2168 2654
mp 1682 1683 2655
intro 2656
mp 1639 1680 2657
= 287 1620
imp 2659 83
all 2660
imp 2661 83
+ 1644 0
= 2663 1640
imp 2664 83
all 2665
imp 2666 83
+ 1640 8
= 1650 2668
imp 2669 83
all 2670
imp 2671 83
imp 92 2672
imp 2667 2673
+ 1799 0
= 2675 1662
imp 2676 83
all 2677
imp 2678 83
+ 1801 0
+ 1662 8
= 2680 2681
imp 2682 83
all 2683
imp 2684 83
imp 92 2685
imp 2679 2686
all 2687
+ 198 54
+ 2689 199
+ 2690 0
= 2691 96
imp 2692 83
all 2693
imp 2694 83
+ 2690 20
+ 2696 0
= 2697 119
imp 2698 83
all 2699
imp 2700 83
imp 92 2701
imp 2695 2702
all 2703
all 2704
spec 128 269 257
spec 2705 34 2706
spec 2688 0 2707
spec 2674 1 2708
= 28 119
imp 2710 83
all 2711
imp 2712 83
= 2663 119
imp 2714 83
all 2715
imp 2716 83
imp 105 2717
imp 1009 2718
= 1019 111
imp 2720 83
all 2721
imp 2722 83
+ 111 8
= 1025 2724
imp 2725 83
all 2726
imp 2727 83
imp 92 2728
imp 2723 2729
all 2730
+ 2689 0
= 2732 96
imp 2733 83
all 2734
imp 2735 83
+ 2689 20
+ 2737 0
= 2738 119
imp 2739 83
all 2740
imp 2741 83
imp 92 2742
imp 2736 2743
all 2744
all 2745
spec 128 235 257
spec 2746 8 2747
spec 2731 8 2748
spec 2719 28 2749
mp 225 2750 257
= 8 28
imp 179 105
spec 94 8 257
spec 2753 28 2754
= 0 119
refl 28
law 2757
subst 2756 28 8 257 2758
mp 2752 2755 2759
mp 2713 2751 2760
mp 2662 2709 2761
mp 1617 2762 257
mp 1635 2658 2763
mp 1627 1629 2764
intro 2765
mp 1618 1619 2766
intro 2767
intro 2768
gen 2769
gen 2770
gen 2771
mp 234 1613 2772
intro 2773
intro 2774
v n7
* 2776 8
+ 2777 199
* 198 8
+ 2779 111
+ 2778 2780
= 2781 0
* 200 0
+ 2783 202
+ 2776 198
* 2785 8
+ 199 111
+ 2786 2787
= 2788 0
+ 70 202
* 96 8
+ 2791 2787
+ 2791 0
= 2792 2793
refl 2790
law 2795
subst 2794 202 8 257 2796
+ 64 2787
= 2788 2798
refl 2784
law 2800
subst 2799 200 20 257 2801
subst 2789 2790 209 2797 2802
* 0 199
* 0 198
+ 2805 298
+ 2804 2806
= 0 2788
+ 2804 2805
+ 2809 298
* 8 198
* 8 2776
+ 2811 2812
+ 2813 0
+ 2812 0
+ 2811 2815
= 2814 2816
* 20 2776
+ 2818 8
+ 2819 0
+ 2818 11
= 2820 2821
all 2822
spec 26 2804 257
spec 2823 2805 2824
spec 2817 298 2825
+ 2809 202
+ 2813 2787
= 2828 2814
+ 199 0
+ 0 199
= 2830 2831
spec 18 111 257
spec 2832 96 2833
refl 2827
law 2835
subst 2829 202 298 2834 2836
+ 0 2787
= 2788 2838
= 2786 0
+ 199 198
* 2841 0
+ 198 2776
* 2843 8
= 2844 0
+ 206 204
+ 2779 2777
= 2847 0
+ 2804 204
+ 2811 2777
+ 2811 0
= 2850 2851
* 2776 0
* 0 2776
= 2853 2854
spec 66 198 257
spec 2855 0 2856
refl 2849
law 2858
subst 2852 204 2805 2857 2859
+ 0 2777
= 2847 2861
= 204 2805
spec 66 199 257
spec 2863 0 2864
refl 2846
law 2866
subst 2862 206 2804 2865 2867
subst 2848 2849 2809 2860 2868
* 2843 0
+ 204 2853
= 2870 2871
+ 2776 8
* 2873 0
+ 2853 59
= 2874 2875
all 2876
spec 80 199 257
spec 2877 198 2878
spec 2872 0 2879
subst 2845 2846 2809 2869 2880
= 2786 64
+ 2776 0
+ 0 2776
= 2883 2884
spec 18 198 257
spec 2885 199 2886
refl 2783
law 2888
subst 2882 200 2841 2887 2889
subst 2840 2842 2809 2881 2890
subst 2839 2783 2809 2891 2801
subst 2789 2827 2810 2837 2892
subst 2789 2810 2807 2826 2893
subst 2808 2784 2807 2894 2801
+ 2805 111
+ 2804 96
+ 2896 2897
+ 2812 199
+ 2811 111
+ 2899 2900
= 2901 0
+ 2804 298
+ 2805 2903
+ 2812 2851
= 2905 2816
v n8
* 20 2907
+ 2908 11
+ 2908 0
+ 8 2910
= 2909 2911
all 2912
spec 37 2805 257
spec 2913 2804 2914
spec 2906 298 2915
+ 111 2897
+ 2805 2917
+ 199 2900
+ 2812 2919
= 2920 2815
= 2919 0
+ 2804 202
+ 2811 2787
= 2924 2851
refl 2923
law 2926
subst 2925 202 298 2834 2927
+ 199 2851
+ 2811 2830
= 2929 2930
+ 198 11
+ 198 0
+ 8 2933
= 2932 2934
all 2935
spec 37 111 257
spec 2936 2804 2937
spec 2931 96 2938
subst 2922 2923 2903 2928 2939
refl 2918
law 2941
subst 2921 2917 2903 2940 2942
+ 2899 0
+ 2812 2830
= 2944 2945
+ 2908 8
+ 2947 0
= 2948 2909
all 2949
spec 26 2805 257
spec 2950 111 2951
spec 2946 2897 2952
subst 2902 2918 2904 2943 2953
subst 2902 2904 2807 2916 2954
+ 2896 207
+ 2899 2780
= 2957 2944
+ 0 111
= 2780 2959
refl 207
law 2961
subst 2960 206 2804 2865 2962
refl 2956
law 2964
subst 2958 207 2897 2963 2965
+ 0 2780
= 2781 2967
= 2778 2831
refl 205
law 2970
subst 2969 204 2805 2857 2971
refl 208
law 2973
subst 2968 205 2896 2972 2974
subst 2782 2956 2898 2966 2975
subst 2782 2898 2807 2955 2976
subst 2782 2807 2784 2895 2977
subst 2782 2784 209 2803 2978
intro 2979
intro 2980
gen 2981
gen 2982
gen 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 219 2775 2988
intro 2989
+ 350 8
= 0 2991
= 2991 0
spec 6 0 257
= 2991 16
refl 192
law 2996
subst 2995 191 1 2105 2997
subst 2993 5 0 2994 2998
subst 2992 192 0 2999 2997
subst 179 0 192 3000 257
intro 3001
gen 3002
gen 3003
gen 3004
mp 197 2990 3005
intro 3006
= 9 0
spec 18 0 257
spec 17 54 3009
= 0 246
s 2
s 640
= 3013 147
refl 3012
law 3015
subst 3014 2 0 690 3016
addS 0 1
law 3018
subst 1472 3012 147 3017 3019
refl 1055
law 3021
subst 3011 1055 147 3020 3022
subst 3008 1055 188 3010 3023
gen 3024
mp 190 3007 3025
intro 3026
= 202 0
= 279 28
refl 261
law 3030
subst 3029 20 0 257 3031
+ 0 96
= 202 3033
refl 180
law 3035
subst 3034 96 8 257 3036
subst 3028 261 11 3032 3037
intro 3038
intro 3039
gen 3040
gen 3041
gen 3042
gen 3043
mp 187 3027 3044
intro 3045
= 0 8
imp 3047 83
spec 169 0 257
spec 168 8 3049
imp 105 83
= 11 96
imp 3052 83
all 3053
imp 3054 83
imp 3051 3055
spec 160 8 257
spec 3056 0 3057
mp 154 3058 257
mp 158 3050 3059
spec 2753 0 2754
refl 0
law 3062
subst 3047 0 8 257 3063
mp 88 3061 3064
mp 92 257 3065
intro 3066
mp 3048 3060 3067
intro 3068
gen 3069
gen 3070
mp 177 3046 3071
intro 3072
s 96
+ 3074 0
= 3075 20
imp 3076 83
all 3077
imp 3078 83
spec 152 0 257
mp 146 3080 257
s 111
+ 3082 0
= 3083 96
imp 3084 83
all 3085
imp 3086 83
spec 3085 0 257
+ 3082 8
= 3089 0
= 0 96
= 0 117
refl 119
law 3093
subst 3092 119 20 257 3094
refl 20
law 3096
subst 3091 20 119 3095 3097
= 3089 112
= 0 20
refl 8
law 3101
subst 3100 8 147 257 3102
+ 54 3033
+ 96 147
+ 111 9
= 0 3106
= 3106 0
+ 96 188
+ 54 8
+ 111 3110
= 3111 0
+ 54 97
+ 54 2724
= 3114 188
= 112 2959
spec 18 96 257
spec 3116 0 3117
refl 3113
law 3119
subst 3115 97 3033 3118 3120
+ 111 188
+ 54 112
= 3122 3123
+ 199 11
+ 8 2830
= 3125 3126
all 3127
spec 37 96 257
spec 3128 54 3129
spec 3124 0 3130
subst 3112 3113 3104 3121 3131
= 3106 112
refl 3105
law 3134
subst 3133 147 188 3024 3135
subst 3108 3109 3104 3132 3136
subst 3107 3105 3104 3137 3135
+ 438 0
+ 54 111
+ 3140 8
= 3141 0
+ 3140 0
= 3143 3123
+ 3110 0
+ 54 11
= 3145 3146
all 3147
spec 26 54 257
spec 3148 96 3149
spec 3144 0 3150
subst 3142 3113 3104 3121 3151
= 3089 16
= 3082 0
spec 3116 54 3117
= 0 492
= 492 0
+ 96 1
s 3158
+ 111 1
s 3160
= 3161 147
add0 96
law 3163
refl 3159
law 3165
subst 3162 3158 96 3164 3166
addS 96 1
law 3168
subst 3157 3159 3074 3167 3169
refl 220
law 3171
subst 3156 220 3074 3170 3172
subst 3154 220 438 3155 3173
refl 3075
law 3175
subst 3153 3074 438 3174 3176
subst 3090 3139 3104 3152 3177
subst 3090 3104 3105 3138 3178
subst 3099 147 8 3103 3179
subst 3090 119 20 3098 3180
mp 3076 3088 3181
intro 3182
mp 3087 257 3183
intro 3184
gen 3185
mp 150 3081 3186
intro 3187
dne 3188
mp 3079 257 3189
intro 3190
= 96 97
subst 3047 0 1 257 3063
= 0 3158
refl 2045
law 3195
subst 3194 2045 20 2047 3196
subst 3192 1 0 3193 3197
subst 962 28 8 257 3198
mp 40 257 3199
intro 3200
dne 3201
mp 3079 257 3202
intro 3203
mp 146 3191 3204
intro 3205
dne 3206
mp 3079 257 3207
intro 3208
gen 3209
mp 91 257 3210
intro 3211
dne 3212
intro 3213
intro 3214
gen 3215
gen 3216
mp 170 3073 3217
intro 3218
imp 166 83
= 11 130
imp 3221 83
all 3222
imp 3223 83
imp 3220 3224
all 3225
imp 160 3226
all 3227
imp 86 83
imp 3229 1617
all 3230
ind 160
spec 86 0 257
mp 86 257 3233
intro 3234
dne 3235
intro 3236
gen 3237
mp 3231 3232 3238
= 28 3074
imp 3240 83
all 3241
imp 3242 83
= 11 3082
imp 3244 83
all 3245
imp 3246 83
spec 137 0 257
spec 136 20 3248
= 112 8
imp 3250 83
all 3251
imp 3252 83
imp 3253 83
= 11 111
imp 3255 83
all 3256
imp 3257 83
imp 3254 3258
spec 3259 0 257
= 3083 8
imp 3261 83
all 3262
imp 3263 83
= 3083 9
imp 3265 83
all 3266
imp 3267 83
imp 3253 3268
spec 137 20 257
spec 3269 0 3270
mp 105 3271 257
subst 3264 147 8 3103 3272
mp 3079 257 3273
intro 3274
mp 3051 3260 3275
mp 3055 3249 3276
subst 3247 147 8 3103 3277
mp 3243 257 3278
intro 3279
gen 3280
mp 150 3081 3281
intro 3282
dne 3283
mp 3224 257 3284
intro 3285
= 11 3074
imp 3287 83
all 3288
imp 3289 83
spec 86 9 257
subst 3290 1 0 3193 3291
mp 3224 257 3292
intro 3293
mp 146 3286 3294
intro 3295
dne 3296
intro 3297
gen 3298
intro 3299
gen 3300
mp 3228 3239 3301
mp 161 3219 3302
intro 3303
= 147 1
imp 3305 83
= 9 147
imp 3307 83
all 3308
imp 3309 83
imp 3306 3310
imp 152 3311
all 3312
imp 984 83
= 1 147
imp 3315 83
all 3316
imp 3317 83
imp 3314 3318
ind 152
mp 984 257 990
intro 3321
dne 3322
intro 3323
mp 3319 3320 3324
= 147 147
spec 3308 0 257
refl 147
law 3328
mp 3326 3327 3329
intro 3330
intro 3331
intro 3332
gen 3333
mp 3313 3325 3334
mp 153 3304 3335
intro 3336
nz 0
law 3338
+ 8 147
= 3340 640
+ 0 9
= 3342 2
= 9 1
imp 3343 3344
+ 0 130
= 3346 16
= 130 8
imp 3347 3348
all 3349
spec 49 147 257
spec 3350 1 3351
spec 3345 8 3352
+ 20 9
= 3354 0
+ 130 8
= 3356 0
= 0 2045
refl 640
law 3359
subst 3358 640 8 642 3360
subst 3357 8 640 3361 257
= 0 3356
+ 876 8
= 3364 0
+ 54 21
= 3366 188
= 28 45
spec 18 8 257
spec 3368 0 3369
refl 3146
law 3371
subst 3367 11 16 3370 3372
+ 876 0
+ 54 28
= 3374 3375
spec 3148 8 3149
spec 3376 0 3377
subst 3365 3146 784 3373 3378
= 3356 16
= 130 0
spec 3368 54 3369
= 0 235
s 2045
= 3384 147
refl 3013
law 3386
subst 3385 640 8 642 3387
addS 8 1
law 3389
subst 504 3013 9 3388 3390
refl 246
law 3392
subst 3383 246 9 3391 3393
subst 3381 246 3110 3382 3394
refl 10
law 3396
subst 3380 9 3110 3395 3397
subst 3357 3145 784 3379 3398
subst 3363 10 784 3399 3397
+ 8 188
+ 20 3110
= 3402 0
+ 20 188
= 3404 3375
+ 96 11
+ 8 97
= 3406 3407
all 3408
spec 37 8 257
spec 3409 54 3410
spec 3405 0 3411
subst 3403 3146 784 3373 3412
= 3354 28
refl 3340
law 3415
subst 3414 147 188 3024 3416
subst 3355 3401 784 3413 3417
subst 3355 784 10 3400 3418
subst 3355 10 640 3362 3419
mp 3341 3353 3420
mp 3305 3339 3421
mp 83 257 3422
intro 3423
gen 3424
mp 141 257 3425
intro 3426
dne 3427
intro 3428
gen 3429
mp 144 3337 3430
intro 3431
= 3075 130
imp 3433 83
all 3434
imp 3435 83
spec 3434 0 257
+ 3074 8
= 3438 147
subst 3100 8 28 2759 3102
= 3438 0
+ 54 45
s 28
s 119
= 0 3444
= 3444 0
+ 45 54
+ 8 96
+ 3448 54
= 3449 0
+ 0 876
= 3401 3146
spec 37 0 257
spec 36 54 3453
spec 3452 20 3454
+ 0 235
+ 8 220
= 3457 11
= 97 3033
spec 18 20 257
spec 3459 54 3460
refl 3456
law 3462
subst 3458 235 876 3461 3463
+ 3448 0
= 3465 3407
spec 26 0 257
spec 25 20 3467
spec 3466 54 3468
subst 3450 3456 3451 3464 3469
subst 3450 3451 3442 3455 3470
s 45
= 0 3449
+ 45 1
s 3474
+ 3448 1
s 3476
= 3477 147
add0 45
law 3479
refl 3475
law 3481
subst 3478 3474 45 3480 3482
addS 45 1
law 3484
subst 3450 3475 3472 3483 3485
refl 3447
law 3487
subst 3473 3447 3472 3486 3488
= 3444 147
spec 3459 0 3460
refl 3443
law 3492
subst 3490 28 45 3491 3493
subst 3446 3472 3447 3489 3494
subst 3446 3447 3442 3471 3495
subst 3445 3443 3442 3496 3493
+ 438 8
= 3498 0
+ 54 119
= 3500 188
refl 3375
law 3502
subst 3501 28 45 3491 3503
= 3139 3113
spec 3148 20 3149
spec 3505 0 3506
subst 3499 3375 3442 3504 3507
= 3438 16
= 3074 0
= 0 220
= 3159 147
refl 3384
law 3513
subst 3512 2045 20 2047 3514
addS 20 1
law 3516
subst 1302 3384 130 3515 3517
refl 235
law 3519
subst 3511 235 130 3518 3520
subst 3510 235 876 3461 3521
refl 131
law 3523
subst 3509 130 876 3522 3524
subst 3441 3374 3442 3508 3525
subst 3441 3442 3443 3497 3526
subst 3439 28 8 3440 3527
mp 132 3437 3528
intro 3529
mp 3436 257 3530
intro 3531
gen 3532
mp 91 257 3533
intro 3534
dne 3535
intro 3536
gen 3537
gen 3538
mp 138 3432 3539
intro 3540
+ 1661 0
= 3542 117
imp 3543 83
all 3544
imp 3545 83
+ 198 111
+ 3547 0
= 3548 1661
imp 3549 83
all 3550
imp 3551 83
+ 1661 11
= 3553 117
spec 3550 11 257
+ 3547 21
= 3556 3033
+ 199 8
= 0 199
+ 198 20
= 0 3560
refl 3558
law 3562
subst 3561 3558 111 257 3563
refl 111
law 3565
subst 3559 111 3558 3564 3566
+ 3560 0
= 3556 3568
= 0 2724
refl 97
law 3571
subst 3570 97 20 257 3572
subst 3091 20 97 3573 3097
= 3556 0
+ 96 199
+ 8 3576
+ 0 3577
+ 3558 97
+ 3560 2724
= 0 3580
= 3580 0
+ 8 199
+ 3583 3033
+ 20 198
+ 8 111
+ 3585 3586
= 3587 0
+ 0 3576
+ 8 3589
spec 3409 0 3410
spec 35 3576 3591
+ 199 3033
+ 8 3593
+ 198 3586
+ 20 3595
= 3596 28
= 3595 0
+ 0 1661
+ 8 3547
= 3600 11
+ 0 198
= 2933 3602
spec 18 199 257
spec 3603 96 3604
refl 3599
law 3606
subst 3601 1661 3576 3605 3607
+ 2776 11
+ 8 2883
= 3609 3610
all 3611
spec 37 199 257
spec 3612 0 3613
spec 2935 96 3614
subst 3598 3599 3589 3608 3615
refl 3594
law 3617
subst 3597 3593 3589 3616 3618
+ 3585 0
+ 20 2933
= 3620 3621
+ 119 0
= 3623 3406
all 3624
spec 26 8 257
spec 3625 199 3626
spec 3622 3033 3627
subst 3588 3594 3590 3619 3628
subst 3588 3590 3578 3592 3629
+ 3583 97
+ 3585 2724
= 3632 3620
refl 3631
law 3634
subst 3633 97 3033 3118 3635
+ 0 2724
= 3580 3637
spec 3603 8 3604
refl 3579
law 3640
subst 3638 3558 3583 3639 3641
subst 3582 3631 3584 3636 3642
subst 3582 3584 3578 3630 3643
subst 3581 3579 3578 3644 3641
+ 3576 16
+ 111 198
+ 3647 261
= 3648 0
+ 0 3583
+ 96 3650
+ 8 3585
+ 111 3652
= 3653 0
+ 96 3583
+ 0 3655
+ 111 3585
+ 8 3657
= 3658 11
+ 111 28
+ 20 112
= 3660 3661
spec 3128 8 3129
spec 3662 199 3663
refl 3656
law 3665
subst 3659 3655 3577 3664 3666
+ 111 11
+ 8 112
= 3668 3669
spec 3128 0 3129
spec 3670 3583 3671
subst 3654 3656 3578 3667 3672
+ 199 16
+ 96 3674
+ 198 261
+ 111 3676
= 3677 112
= 3676 0
+ 0 3558
+ 8 3560
= 3681 11
refl 3680
law 3683
subst 3682 3558 3583 3639 3684
spec 2935 8 3614
subst 3679 3680 3650 3685 3686
refl 3675
law 3688
subst 3678 3674 3650 3687 3689
+ 3647 0
+ 111 2933
= 3691 3692
+ 3558 0
= 3694 3125
all 3695
spec 26 96 257
spec 3696 199 3697
spec 3693 16 3698
subst 3649 3675 3651 3690 3699
subst 3649 3651 3578 3673 3700
+ 3576 11
+ 3647 21
= 3703 3691
refl 3702
law 3705
subst 3704 11 16 3370 3706
+ 0 21
= 3556 3708
refl 3553
law 3710
subst 3709 1661 3576 3605 3711
subst 3575 3702 3646 3707 3712
subst 3575 3646 3578 3701 3713
subst 3575 3578 3579 3645 3714
subst 3569 97 20 3574 3715
subst 3557 3558 111 3567 3716
mp 3554 3555 3717
intro 3718
mp 3552 257 3719
intro 3720
gen 3721
mp 100 257 3722
intro 3723
dne 3724
mp 3546 257 3725
intro 3726
gen 3727
mp 115 257 3728
intro 3729
dne 3730
intro 3731
intro 3732
gen 3733
gen 3734
gen 3735
gen 3736
mp 129 3541 3737
intro 3738
= 112 20
imp 3740 83
all 3741
imp 3742 83
= 2830 96
imp 3744 83
all 3745
imp 3746 83
= 3668 20
spec 3745 11 257
+ 199 21
= 3750 0
= 3750 16
= 0 111
= 0 2024
refl 2724
law 3755
subst 3754 2724 96 257 3756
refl 96
law 3758
subst 3753 96 2724 3757 3759
+ 0 3586
+ 2724 0
+ 2024 8
= 0 3763
= 3763 0
+ 3586 0
+ 20 199
+ 3767 8
= 3768 0
+ 8 2959
spec 35 111 3591
+ 20 3558
= 3772 28
spec 2832 0 2833
refl 3669
law 3775
subst 3773 112 2959 3774 3776
+ 3767 0
+ 20 2830
= 3778 3779
spec 3625 111 3626
spec 3780 0 3781
subst 3769 3669 3770 3777 3782
subst 3769 3770 3761 3771 3783
= 3763 16
spec 2832 8 2833
refl 3762
law 3787
subst 3785 2724 3586 3786 3788
subst 3765 3766 3761 3784 3789
subst 3764 3762 3761 3790 3788
+ 111 16
+ 199 261
= 3793 0
+ 8 2024
= 3795 11
refl 3637
law 3797
subst 3796 2724 3586 3786 3798
spec 2936 0 2937
spec 3127 8 3800
subst 3794 3637 3761 3799 3801
= 3750 2830
refl 3668
law 3804
subst 3803 11 16 3370 3805
subst 3751 3792 3761 3802 3806
subst 3751 3761 3762 3791 3807
subst 3752 2724 96 3760 3808
subst 3751 97 20 3574 3809
mp 3748 3749 3810
intro 3811
mp 3747 257 3812
intro 3813
gen 3814
mp 100 257 3815
intro 3816
dne 3817
mp 3743 257 3818
intro 3819
gen 3820
mp 100 257 3821
intro 3822
dne 3823
intro 3824
intro 3825
gen 3826
gen 3827
gen 3828
mp 110 3739 3829
intro 3830
= 640 0
spec 90 1 257
= 2045 0
subst 3834 8 0 257 642
mp 3832 3833 3835
intro 3836
intro 3837
gen 3838
gen 3839
mp 95 3831 3840
intro 3841
spec 84 0 257
mp 6 3843 2994
intro 3844
gen 3845
mp 87 3842 3846
intro 3847
* 180 8
= 3849 0
* 0 21
* 8 180
= 3852 0
* 0 20
+ 3854 64
* 8 96
* 8 20
+ 3856 3857
= 3858 0
+ 70 64
+ 2791 3857
= 3861 2793
spec 66 0 257
spec 65 8 3863
refl 3860
law 3865
subst 3862 64 59 3864 3866
+ 0 3857
= 3858 3868
spec 65 20 3863
refl 3855
law 3871
subst 3869 3854 70 3870 3872
subst 3859 3860 77 3867 3873
* 8 97
+ 3856 59
= 3875 3876
spec 74 0 257
spec 73 20 3878
spec 3877 8 3879
subst 3853 3855 77 3874 3880
* 180 0
* 0 180
= 3882 3883
spec 66 21 257
spec 3884 0 3885
subst 3850 3851 77 3881 3886
gen 3887
gen 3888
gen 3889
mp 81 3848 3890
intro 3891
* 20 3340
* 20 147
+ 69 3894
= 3893 3895
imp 72 3896
all 3897
* 8 2
* 8 1
+ 59 3900
= 3899 3901
ind 72
* 20 640
= 3904 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3908 3909
* 20 1
= 0 3911
mul0 8
law 3913
refl 3900
law 3915
subst 3912 3900 1 3914 3916
refl 3907
law 3918
subst 3910 1 3900 3917 3919
= 0 3908
add0 59
law 3922
subst 3921 3907 59 3923 3919
subst 3906 3907 3901 3920 3924
= 3904 70
refl 3899
law 3927
subst 3926 2 0 690 3928
subst 3905 59 3901 3925 3929
mp 3902 3903 3930
* 96 3354
= 3932 0
* 20 12
s 21
* 96 3935
= 3936 0
+ 68 20
* 96 21
+ 3939 96
= 3940 0
+ 71 20
* 96 20
+ 3943 2791
+ 3944 96
= 3945 0
+ 70 20
+ 69 3947
+ 2791 96
+ 3943 3949
+ 3943 0
= 3950 3951
* 96 9
= 0 3953
mulS 20 0
law 3955
refl 3894
law 3957
subst 3954 3894 3947 3956 3958
refl 3948
law 3960
subst 3952 3947 3894 3959 3961
+ 3944 0
+ 3943 2793
= 3963 3964
* 111 96
+ 3966 8
+ 3967 0
+ 3966 11
= 3968 3969
all 3970
spec 26 69 257
spec 3971 70 3972
spec 3965 20 3973
subst 3946 3948 3895 3962 3974
= 3940 3033
refl 3938
law 3977
subst 3976 68 71 257 3978
subst 3941 3942 3895 3975 3979
mulS 20 11
law 3981
subst 3937 3938 3895 3980 3982
* 96 0
= 3932 3984
addS 8 0
law 3986
refl 3893
law 3988
subst 3985 3340 12 3987 3989
subst 3933 3934 3895 3983 3990
intro 3991
gen 3992
mp 3898 3931 3993
gen 3994
gen 3995
mp 75 3892 3996
intro 3997
* 8 147
* 147 8
= 3999 4000
imp 65 4001
all 4002
* 0 1
= 4004 51
ind 65
= 3900 0
= 0 328
refl 51
law 4009
subst 4008 51 1 654 4010
mul0 0
law 4012
subst 4007 1 51 4011 4013
mp 4005 4006 4014
* 20 9
= 4016 0
+ 59 8
+ 69 20
= 4019 0
+ 64 8
* 9 20
= 0 4022
spec 62 0 257
spec 61 8 4024
refl 4000
law 4026
subst 4023 4000 4021 4025 4027
= 4019 45
refl 4018
law 4030
subst 4029 59 64 257 4031
subst 4020 4021 4000 4028 4032
mulS 8 0
law 4034
subst 4017 4018 4000 4033 4035
intro 4036
gen 4037
mp 4003 4015 4038
gen 4039
mp 67 3998 4040
intro 4041
* 9 147
+ 3999 147
= 4043 4044
imp 61 4045
all 4046
* 147 1
+ 4004 1
= 4048 4049
ind 61
* 9 1
= 4052 0
+ 3900 1
= 0 4054
add0 4004
law 4056
refl 4049
law 4058
subst 4055 4049 4004 4057 4059
= 0 3900
refl 4004
law 4062
subst 4061 4004 1 4013 4063
subst 761 4004 4049 4060 4064
mul0 147
law 4066
subst 4053 1 4049 4065 4067
mp 4050 4051 4068
* 130 9
= 4070 0
+ 58 9
* 130 8
+ 4073 130
= 4074 0
+ 60 9
+ 69 8
+ 4077 130
= 4078 0
+ 60 8
s 4080
+ 4077 20
s 4082
= 4083 0
+ 4018 0
s 4085
+ 4019 8
s 4087
= 4088 0
+ 4018 147
+ 4019 9
= 4091 3342
= 0 4016
refl 3999
law 4094
subst 4093 3999 4018 4035 4095
refl 4090
law 4097
subst 4092 4018 3999 4096 4098
= 0 4091
addS 4018 0
law 4101
subst 4100 4090 4086 4102 4098
subst 4089 4090 4044 4099 4103
= 4083 147
+ 4077 0
+ 3909 8
= 4106 4107
+ 3943 8
+ 4109 0
+ 3951 8
= 4110 4111
all 4112
spec 32 59 257
spec 4113 0 4114
spec 4108 8 4115
refl 4081
law 4117
subst 4105 4080 4085 4116 4118
subst 4084 4086 4044 4104 4119
addS 60 8
law 4121
subst 4079 4081 4044 4120 4122
= 4074 3346
refl 4072
law 4125
subst 4124 58 60 257 4126
subst 4075 4076 4044 4123 4127
mulS 9 0
law 4129
subst 4071 4072 4044 4128 4130
intro 4131
gen 4132
mp 4047 4069 4133
gen 4134
mp 63 4042 4135
intro 4136
* 54 147
= 4138 147
imp 56 4139
all 4140
* 54 1
= 4142 1
ind 56
mul0 54
law 4145
mp 4143 4144 4146
* 54 9
= 4148 0
= 323 0
s 576
s 505
= 4152 0
s 55
s 322
= 4155 147
refl 4154
law 4157
subst 4156 55 0 257 4158
= 4152 147
add0 55
law 4161
refl 4151
law 4163
subst 4160 576 55 4162 4164
subst 4153 4154 147 4159 4165
addS 55 1
law 4167
subst 4150 4151 147 4166 4168
mulS 54 0
law 4170
subst 4149 421 147 4169 4171
intro 4172
gen 4173
mp 4141 4147 4174
mp 57 4137 4175
intro 4176
* 1 147
= 4178 1
imp 52 4179
all 4180
* 1 1
= 4182 1
ind 52
mul0 1
law 4185
mp 4183 4184 4186
* 1 9
= 4188 0
= 329 0
add0 51
law 4191
subst 4190 51 1 257 4192
mulS 1 0
law 4194
subst 4189 422 1 4193 4195
intro 4196
gen 4197
mp 4181 4187 4198
mp 53 4177 4199
intro 4200
= 97 28
= 96 20
imp 4202 4203
= 112 11
imp 4205 622
all 4206
spec 43 20 257
spec 4207 8 4208
spec 4204 0 4209
= 3448 0
spec 17 8 3009
subst 4211 16 11 4212 257
subst 2550 45 11 4213 3491
mp 39 4210 4214
intro 4215
gen 4216
gen 4217
gen 4218
mp 50 4201 4219
intro 4220
+ 20 147
= 4222 3340
imp 4223 40
imp 41 4224
all 4225
= 640 2
imp 4227 88
ind 41
subst 3834 2 0 690 257
subst 179 640 0 4230 3361
intro 4231
mp 4228 4229 4232
= 3443 12
inj 28 11
law 4235
+ 96 9
= 4237 0
subst 4238 3340 12 3987 257
= 0 4237
addS 20 0
law 4241
refl 4222
law 4243
subst 4240 4222 3443 4242 4244
subst 3446 4222 12 4239 4245
mp 4234 4236 4246
mp 39 257 4247
intro 4248
intro 4249
gen 4250
mp 4226 4233 4251
gen 4252
gen 4253
mp 44 4221 4254
intro 4255
+ 96 21
= 4257 0
+ 180 8
= 4259 0
+ 261 0
+ 279 0
+ 20 97
= 4262 4263
spec 3625 20 3626
spec 4264 0 4265
= 4259 16
spec 3459 8 3460
refl 22
law 4269
subst 4267 21 261 4268 4270
subst 4260 4261 34 4266 4271
= 0 4259
+ 180 0
+ 96 28
= 4274 4275
= 3762 3668
all 4277
spec 26 20 257
spec 4278 8 4279
spec 4276 0 4280
subst 4273 22 23 4281 4270
subst 4258 22 34 4272 4282
gen 4283
gen 4284
gen 4285
mp 38 4256 4286
intro 4287
+ 20 16
+ 119 20
= 0 4290
spec 4278 0 4279
spec 3624 8 4292
refl 29
law 4294
subst 4291 29 4289 4293 4295
= 4257 97
refl 23
law 4298
subst 4297 11 16 3370 4299
subst 4258 4289 29 4296 4300
subst 4260 23 29 4301 4281
gen 4302
gen 4303
gen 4304
mp 33 4288 4305
intro 4306
+ 21 147
+ 20 3340
= 4308 4309
imp 24 4310
all 4311
+ 11 1
+ 8 2
= 4313 4314
ind 24
+ 21 1
= 4317 0
= 21 28
= 0 640
refl 2
law 4321
subst 4320 2 0 690 4322
refl 11
law 4324
subst 4319 0 2 4323 4325
add0 11
law 4327
subst 4318 11 4314 4326 4328
mp 4315 4316 4329
+ 180 9
= 4331 0
s 22
s 4259
= 4334 0
s 23
s 4257
= 4337 0
+ 20 12
+ 96 3935
= 4340 97
= 0 3354
subst 4342 3340 12 3987 3416
refl 4339
law 4344
subst 4341 12 3340 4343 4345
= 0 4340
addS 20 11
law 4348
subst 4347 4339 4336 4349 4345
subst 4338 4339 4309 4346 4350
= 4334 147
refl 4333
law 4353
subst 4352 22 23 257 4354
subst 4335 4336 4309 4351 4355
addS 21 0
law 4357
subst 4332 4333 4309 4356 4358
intro 4359
gen 4360
mp 4312 4330 4361
gen 4362
gen 4363
mp 27 4307 4364
intro 4365
+ 147 8
= 3340 4367
imp 17 4368
all 4369
= 2 5
ind 17
= 0 634
refl 5
law 4374
subst 4373 5 0 2994 4375
subst 3832 0 5 4376 690
mp 4371 4372 4377
= 3935 0
+ 9 20
= 0 4380
spec 14 0 257
spec 13 8 4382
refl 4367
law 4384
subst 4381 4367 313 4383 4385
= 3935 147
refl 12
law 4388
subst 4387 11 16 257 4389
subst 4379 313 4367 4386 4390
subst 3355 12 4367 4391 3987
intro 4392
gen 4393
mp 4370 4378 4394
gen 4395
mp 19 4366 4396
intro 4397
+ 9 147
s 3340
= 4399 4400
imp 13 4401
all 4402
+ 147 1
= 4404 3012
ind 13
+ 9 1
= 4407 0
subst 3307 0 2 4323 3329
add0 147
law 4410
subst 4408 147 3012 4409 4411
mp 4405 4406 4412
+ 130 9
= 4414 0
s 10
s 3356
= 4417 0
s 12
s 3935
= 4420 147
refl 4419
law 4422
subst 4421 12 3340 4343 4423
= 4417 147
refl 4416
law 4426
subst 4425 10 12 257 4427
subst 4418 4419 4400 4424 4428
addS 9 0
law 4430
subst 4415 4416 4400 4429 4431
intro 4432
gen 4433
mp 4403 4413 4434
gen 4435
mp 15 4398 4436
intro 4437
+ 1 147
= 4439 147
imp 6 4440
all 4441
ind 6
mp 513 4443 696
+ 1 9
= 4445 0
s 5
s 634
= 4448 147
refl 4447
law 4450
subst 4449 5 0 257 4451
addS 1 0
law 4453
subst 4446 4447 147 4452 4454
intro 4455
gen 4456
mp 4442 4444 4457
mp 7 4438 4458
intro 4459
gen 690
mp 4 4460 4461"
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
    (((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n2) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = n1) → False)) → False) → (((n0 + n2) = n1) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n2) = (n1 + (Nat.succ 0)))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = n1)) → (((n0 + n2) = n1) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
