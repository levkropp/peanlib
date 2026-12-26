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
v n0
+ 1 2
v n1
+ 4 1
= 3 5
bot
imp 6 7
all 8
imp 9 7
all 10
s 4
+ 12 2
v n2
= 13 14
imp 15 7
all 16
imp 17 7
s 5
+ 19 2
+ 14 1
= 20 21
imp 22 7
all 23
imp 24 7
imp 18 25
all 26
all 27
imp 25 18
all 29
all 30
= 13 1
imp 32 7
all 33
imp 34 7
= 2 0
imp 35 36
all 37
imp 38 7
imp 31 39
imp 40 7
imp 41 7
imp 28 42
imp 43 7
imp 44 7
imp 11 45
imp 46 7"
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
+ 8 54
s 228
+ 229 0
+ 20 54
= 230 231
imp 232 83
all 233
imp 234 83
imp 178 235
all 236
all 237
imp 235 178
all 239
all 240
= 10 54
imp 242 83
all 243
imp 244 83
imp 245 145
all 246
imp 247 83
imp 241 248
imp 249 83
imp 250 83
imp 238 251
imp 252 83
= 192 228
imp 254 83
all 255
imp 256 83
all 257
hyp
+ 228 0
= 260 1
imp 261 83
all 262
imp 263 83
imp 264 83
+ 231 0
= 266 8
imp 267 83
all 268
imp 269 83
imp 270 83
= 10 231
imp 272 83
all 273
imp 274 83
imp 271 275
+ 0 54
spec 180 277 259
spec 276 1 278
= 192 1
imp 280 83
all 281
imp 282 83
spec 143 1 259
= 192 231
imp 285 83
all 286
imp 287 83
= 192 8
imp 289 83
all 290
imp 291 83
imp 270 292
imp 288 293
= 192 20
imp 295 83
all 296
imp 297 83
imp 92 292
imp 298 299
all 300
spec 109 54 259
spec 301 277 302
spec 294 1 303
= 192 277
spec 255 0 259
+ 54 8
= 307 0
+ 55 54
= 0 228
= 228 0
+ 55 1
+ 51 54
+ 312 313
+ 1 54
= 315 54
+ 54 1
= 317 54
= 314 309
imp 316 319
imp 318 320
= 315 8
+ 55 8
= 314 323
imp 322 324
imp 318 325
all 326
= 317 20
= 314 213
imp 322 329
imp 328 330
all 331
all 332
+ 1 96
= 334 8
+ 51 96
+ 312 336
= 337 213
imp 335 338
imp 328 339
all 340
all 341
all 342
+ 55 111
+ 344 336
= 345 213
imp 207 346
imp 328 347
all 348
all 349
all 350
all 351
+ 54 203
= 353 20
+ 344 211
= 355 213
imp 207 356
imp 354 357
all 358
all 359
all 360
all 361
all 362
spec 222 54 259
spec 363 1 364
spec 352 1 365
spec 343 54 366
spec 333 54 367
spec 327 54 368
spec 321 0 369
spec 3 54 259
mp 318 370 371
spec 6 54 259
mp 316 372 373
= 54 313
= 0 312
* 54 8
+ 377 1
= 8 378
= 54 0
+ 378 0
= 228 381
imp 380 382
imp 379 383
= 231 11
imp 380 385
imp 40 386
all 387
spec 190 0 259
spec 189 54 389
spec 388 312 390
spec 384 313 391
= 0 378
= 378 0
add0 0
law 395
= 378 2
spec 56 0 259
refl 312
law 399
subst 397 55 0 398 400
subst 394 2 0 396 401
subst 393 312 0 402 400
mp 376 392 403
= 54 54
* 1 8
+ 406 0
= 54 407
imp 380 408
spec 200 0 259
spec 199 54 410
spec 409 54 411
refl 54
law 413
mp 405 412 414
mp 375 404 415
subst 311 314 309 374 416
refl 277
law 418
subst 310 277 309 417 419
+ 313 312
= 421 309
imp 318 422
imp 316 423
= 317 8
= 421 323
imp 425 426
imp 316 427
all 428
= 315 20
= 421 213
imp 425 431
imp 430 432
all 433
all 434
+ 54 96
= 436 8
+ 55 96
+ 313 438
= 439 213
imp 437 440
imp 430 441
all 442
all 443
all 444
+ 51 111
+ 446 438
= 447 213
imp 207 448
imp 430 449
all 450
all 451
all 452
all 453
+ 1 203
= 455 20
+ 446 211
= 457 213
imp 207 458
imp 456 459
all 460
all 461
all 462
all 463
all 464
spec 222 1 259
spec 465 54 466
spec 454 54 467
spec 445 1 468
spec 435 54 469
spec 429 54 470
spec 424 0 471
mp 316 472 373
mp 318 473 371
+ 406 54
= 54 475
+ 475 0
= 307 477
imp 88 478
imp 476 479
= 54 8
+ 54 20
= 482 11
imp 183 483
imp 481 484
all 485
all 486
spec 190 54 259
spec 487 0 488
spec 486 313 489
spec 480 312 490
= 317 0
+ 51 1
+ 313 493
+ 1 1
= 495 1
= 494 313
imp 318 497
imp 496 498
+ 51 8
= 494 500
imp 425 501
imp 496 502
all 503
= 495 20
= 494 213
imp 425 506
imp 505 507
all 508
all 509
+ 313 336
= 511 213
imp 437 512
imp 505 513
all 514
all 515
all 516
+ 446 336
= 518 213
imp 207 519
imp 505 520
all 521
all 522
all 523
all 524
spec 465 1 466
spec 525 54 526
spec 517 1 527
spec 510 1 528
spec 504 54 529
spec 499 0 530
spec 3 1 259
mp 496 531 532
mp 318 533 371
= 1 493
= 1 0
= 317 477
imp 536 537
imp 476 538
= 317 11
imp 536 540
imp 481 541
all 542
spec 487 1 488
spec 543 313 544
spec 539 493 545
mp 375 546 415
= 1 1
= 1 407
imp 536 549
spec 199 1 410
spec 550 1 551
refl 1
law 553
mp 548 552 554
mp 535 547 555
subst 492 494 313 534 556
spec 193 1 259
subst 380 317 313 557 558
mp 375 491 559
mp 376 560 403
subst 308 421 309 474 561
subst 308 309 277 420 562
mp 305 306 563
intro 564
mp 257 304 565
mp 264 566 259
mp 283 284 567
intro 568
mp 265 279 569
gen 570
mp 258 259 571
= 266 228
imp 573 83
all 574
imp 575 83
imp 576 83
+ 96 54
+ 578 0
= 579 8
imp 580 83
all 581
imp 582 83
imp 583 83
= 10 578
imp 585 83
all 586
imp 587 83
imp 584 588
spec 180 228 259
spec 589 277 590
+ 20 228
s 592
+ 593 0
= 594 592
imp 595 83
all 596
imp 597 83
+ 8 277
spec 143 599 259
+ 9 231
+ 601 0
= 602 592
imp 603 83
all 604
imp 605 83
= 594 601
imp 607 83
all 608
imp 609 83
+ 96 231
s 611
+ 612 0
+ 130 578
= 613 614
imp 615 83
all 616
imp 617 83
+ 614 0
= 619 8
imp 620 83
all 621
imp 622 83
= 613 8
imp 624 83
all 625
imp 626 83
imp 623 627
imp 618 628
+ 111 578
s 630
+ 631 0
= 632 20
imp 633 83
all 634
imp 635 83
= 632 8
imp 637 83
all 638
imp 639 83
imp 92 640
imp 636 641
all 642
+ 147 228
s 599
spec 109 645 259
spec 643 644 646
spec 629 599 647
+ 645 1
= 649 644
spec 608 1 259
+ 593 1
= 652 0
s 54
+ 377 654
+ 55 655
= 0 601
= 601 0
+ 55 475
+ 377 54
+ 51 660
+ 659 661
+ 475 660
= 663 655
+ 195 54
* 54 20
+ 666 54
+ 665 667
+ 666 654
= 668 669
+ 55 665
+ 51 667
+ 671 672
+ 55 669
= 673 674
imp 670 675
imp 318 676
* 1 96
+ 678 54
* 54 96
+ 680 54
+ 679 681
= 682 8
+ 55 679
+ 51 681
+ 684 685
= 686 323
imp 683 687
imp 318 688
all 689
* 1 111
+ 691 54
* 54 111
+ 693 54
+ 692 694
= 695 8
+ 55 692
+ 51 694
+ 697 698
= 699 213
imp 696 700
imp 328 701
all 702
all 703
* 1 203
+ 705 54
+ 706 96
= 707 8
+ 55 706
+ 709 336
= 710 213
imp 708 711
imp 328 712
all 713
all 714
all 715
spec 352 475 365
spec 716 660 717
spec 704 54 718
spec 690 655 719
spec 677 0 720
mp 318 721 371
+ 54 54
= 723 654
+ 313 309
+ 55 654
= 725 726
imp 724 727
imp 316 728
= 723 8
= 725 323
imp 730 731
imp 316 732
all 733
= 725 213
imp 730 735
imp 430 736
all 737
all 738
spec 445 54 468
spec 739 54 740
spec 734 654 741
spec 729 8 742
mp 316 743 373
= 723 0
s 317
= 746 147
refl 746
law 748
subst 747 317 54 371 749
addS 54 1
law 751
subst 745 746 654 750 752
mp 724 744 753
mp 664 722 754
= 228 661
= 147 659
+ 377 665
= 9 758
= 231 0
+ 758 0
= 601 761
imp 760 762
imp 759 763
= 130 8
= 578 0
= 614 11
imp 766 767
imp 765 768
all 769
s 96
= 771 8
+ 771 20
= 773 11
imp 183 774
imp 772 775
all 776
all 777
spec 190 147 259
spec 778 228 779
spec 770 659 780
spec 764 661 781
= 9 0
+ 51 475
+ 406 1
+ 55 785
+ 784 786
+ 475 785
= 788 475
+ 195 1
+ 665 790
= 791 665
+ 51 665
+ 55 790
+ 793 794
= 795 671
imp 792 796
imp 316 797
+ 678 1
+ 679 799
= 800 8
+ 51 679
+ 55 799
+ 802 803
= 804 323
imp 801 805
imp 316 806
all 807
+ 691 1
+ 692 809
= 810 8
+ 51 692
+ 55 809
+ 812 813
= 814 213
imp 811 815
imp 430 816
all 817
all 818
+ 51 706
+ 820 438
= 821 213
imp 708 822
imp 430 823
all 824
all 825
all 826
spec 454 475 467
spec 827 785 828
spec 819 54 829
spec 808 475 830
spec 798 0 831
mp 316 832 373
spec 499 8 530
mp 496 834 532
mp 318 835 371
mp 789 833 836
= 0 786
= 54 784
+ 406 665
= 54 840
+ 840 0
= 307 842
imp 88 843
imp 841 844
spec 486 784 489
spec 845 786 846
spec 409 475 411
= 54 196
imp 380 849
+ 678 0
= 8 851
imp 88 852
all 853
spec 200 8 259
spec 854 54 855
spec 850 54 856
mp 405 857 414
mp 476 848 858
mp 839 847 859
+ 377 790
= 0 861
= 861 0
+ 0 785
+ 8 790
= 865 11
= 790 0
add0 1
law 868
= 790 2
spec 52 8 259
refl 785
law 872
subst 870 406 1 871 873
subst 867 495 1 869 874
refl 864
law 876
subst 866 785 1 875 877
+ 0 790
= 861 879
refl 786
law 881
subst 880 55 0 398 882
subst 863 864 2 878 883
subst 863 2 0 396 884
subst 862 786 0 885 882
mp 838 860 886
subst 308 787 659 837 887
spec 193 0 259
subst 783 192 659 888 889
mp 757 782 890
+ 51 378
+ 892 784
+ 378 475
= 894 660
+ 666 1
+ 896 665
= 897 667
+ 51 896
+ 899 793
= 900 672
imp 898 901
imp 496 902
+ 680 1
+ 904 679
= 905 8
+ 51 904
+ 907 802
= 908 500
imp 906 909
imp 496 910
all 911
+ 693 1
+ 913 692
= 914 8
+ 51 913
+ 916 812
= 917 213
imp 915 918
imp 505 919
all 920
all 921
* 54 203
+ 923 1
+ 924 96
= 925 8
+ 51 924
+ 927 336
= 928 213
imp 926 929
imp 505 930
all 931
all 932
all 933
spec 525 378 526
spec 934 475 935
spec 922 1 936
spec 912 660 937
spec 903 0 938
mp 496 939 532
spec 321 8 369
mp 318 941 371
mp 316 942 373
mp 895 940 943
= 8 892
+ 406 896
= 20 946
+ 946 0
= 231 948
imp 380 949
imp 947 950
= 578 11
imp 380 952
imp 182 953
all 954
= 111 8
= 117 11
imp 183 957
imp 956 958
all 959
all 960
spec 190 8 259
spec 961 54 962
spec 955 892 963
spec 951 784 964
= 0 946
= 946 0
+ 1 8
spec 6 8 259
+ 1 378
+ 1 896
= 971 5
= 896 0
+ 8 1
add0 8
law 975
= 896 2
spec 56 8 259
refl 378
law 979
subst 977 377 8 978 980
subst 973 974 8 976 981
refl 970
law 983
subst 972 378 8 982 984
+ 0 896
= 946 986
spec 52 0 259
refl 892
law 989
subst 987 51 1 988 990
subst 967 970 968 985 991
subst 967 968 8 969 992
subst 966 892 8 993 990
mp 945 965 994
mp 839 995 859
subst 760 893 661 944 996
mp 756 891 997
subst 658 662 656 755 998
refl 644
law 1000
subst 657 644 656 999 1001
+ 51 785
+ 656 1003
+ 655 785
= 1005 655
+ 669 790
= 1007 669
+ 51 790
+ 674 1009
= 1010 674
imp 1008 1011
imp 318 1012
+ 680 654
+ 1014 799
= 1015 8
+ 55 1014
+ 51 799
+ 1017 1018
= 1019 323
imp 1016 1020
imp 318 1021
all 1022
+ 693 654
+ 1024 809
= 1025 8
+ 55 1024
+ 51 809
+ 1027 1028
= 1029 213
imp 1026 1030
imp 328 1031
all 1032
all 1033
+ 923 654
+ 1035 96
= 1036 8
+ 55 1035
+ 1038 336
= 1039 213
imp 1037 1040
imp 328 1041
all 1042
all 1043
all 1044
spec 352 655 365
spec 1045 785 1046
spec 1034 54 1047
spec 1023 655 1048
spec 1013 0 1049
mp 318 1050 371
+ 654 1
= 1052 654
+ 726 493
= 1054 726
imp 1053 1055
imp 318 1056
= 1052 8
= 1054 323
imp 1058 1059
imp 318 1060
all 1061
= 1054 213
imp 1058 1063
imp 328 1064
all 1065
all 1066
+ 654 96
= 1068 8
+ 726 336
= 1070 213
imp 1069 1071
imp 328 1072
all 1073
all 1074
all 1075
spec 352 654 365
spec 1076 1 1077
spec 1067 54 1078
spec 1062 654 1079
spec 1057 8 1080
mp 318 1081 371
spec 3 654 259
mp 1053 1082 1083
mp 1006 1051 1084
= 1 1003
= 645 656
+ 377 669
= 593 1088
+ 1088 0
= 652 1090
imp 536 1091
imp 1089 1092
= 612 8
+ 612 1
= 1095 11
imp 536 1096
imp 1094 1097
all 1098
= 631 8
+ 631 20
= 1101 11
imp 183 1102
imp 1100 1103
all 1104
all 1105
spec 190 645 259
spec 1106 1 1107
spec 1099 656 1108
spec 1093 1003 1109
= 593 0
+ 54 599
+ 54 592
= 1113 0
+ 55 660
+ 784 1115
+ 55 667
+ 793 1117
= 1118 674
imp 670 1119
imp 316 1120
+ 55 681
+ 802 1122
= 1123 323
imp 683 1124
imp 316 1125
all 1126
+ 55 694
+ 812 1128
= 1129 213
imp 696 1130
imp 430 1131
all 1132
all 1133
spec 827 660 828
spec 1134 54 1135
spec 1127 655 1136
spec 1121 0 1137
mp 316 1138 373
mp 664 1139 754
= 599 1115
= 592 0
= 1113 842
imp 1142 1143
imp 841 1144
= 611 0
+ 54 611
= 1147 11
imp 1146 1148
imp 481 1149
all 1150
spec 487 599 488
spec 1151 784 1152
spec 1145 1115 1153
mp 839 1154 859
+ 892 659
+ 899 671
= 1157 1117
imp 898 1158
imp 316 1159
+ 907 684
= 1161 323
imp 906 1162
imp 316 1163
all 1164
+ 916 697
= 1166 213
imp 915 1167
imp 430 1168
all 1169
all 1170
+ 927 438
= 1172 213
imp 926 1173
imp 430 1174
all 1175
all 1176
all 1177
spec 454 378 467
spec 1178 475 1179
spec 1171 54 1180
spec 1165 660 1181
spec 1160 0 1182
mp 316 1183 373
mp 895 1184 943
= 277 659
= 592 948
imp 311 1187
imp 947 1188
= 611 11
imp 760 1190
imp 182 1191
all 1192
spec 961 277 962
spec 1193 892 1194
spec 1189 659 1195
mp 945 1196 994
+ 786 784
+ 785 475
= 1199 475
+ 790 665
= 1201 665
+ 794 793
= 1203 671
imp 1202 1204
imp 318 1205
+ 799 679
= 1207 8
+ 803 802
= 1209 323
imp 1208 1210
imp 318 1211
all 1212
+ 809 692
= 1214 8
+ 813 812
= 1216 213
imp 1215 1217
imp 328 1218
all 1219
all 1220
+ 705 1
+ 1222 96
= 1223 8
+ 55 1222
+ 1225 336
= 1226 213
imp 1224 1227
imp 328 1228
all 1229
all 1230
all 1231
spec 352 785 365
spec 1232 475 1233
spec 1221 54 1234
spec 1213 475 1235
spec 1206 0 1236
mp 318 1237 371
+ 493 313
= 1239 313
imp 316 1240
imp 496 1241
= 1239 500
imp 322 1243
imp 496 1244
all 1245
= 1239 213
imp 322 1247
imp 505 1248
all 1249
all 1250
+ 493 336
= 1252 213
imp 335 1253
imp 505 1254
all 1255
all 1256
all 1257
spec 525 1 526
spec 1258 54 1259
spec 1251 1 1260
spec 1246 54 1261
spec 1242 8 1262
mp 496 1263 532
mp 316 1264 373
mp 1200 1238 1265
= 8 861
+ 861 0
= 228 1268
imp 380 1269
imp 1267 1270
spec 388 786 390
spec 1271 784 1272
mp 838 1273 886
mp 839 1274 859
subst 311 1198 659 1266 1275
mp 1186 1197 1276
subst 1142 1156 1115 1185 1277
mp 1141 1155 1278
subst 1114 1116 656 1140 1279
spec 193 599 259
subst 1111 1112 656 1280 1281
mp 1087 1110 1282
= 1 785
spec 550 785 551
= 1 196
imp 536 1286
spec 854 1 855
spec 1287 1 1288
mp 548 1289 554
mp 1284 1285 1290
mp 1086 1283 1291
subst 653 1004 656 1085 1292
subst 653 656 644 1002 1293
mp 650 651 1294
intro 1295
mp 610 648 1296
= 131 96
imp 1298 83
all 1299
imp 1300 83
= 619 119
imp 1302 83
all 1303
imp 1304 83
imp 583 1305
imp 1301 1306
+ 771 0
= 1308 111
imp 1309 83
all 1310
imp 1311 83
+ 773 0
+ 111 8
= 1313 1314
imp 1315 83
all 1316
imp 1317 83
imp 92 1318
imp 1312 1319
all 1320
s 111
+ 1322 0
= 1323 96
imp 1324 83
all 1325
imp 1326 83
+ 1322 20
+ 1328 0
= 1329 119
imp 1330 83
all 1331
imp 1332 83
imp 92 1333
imp 1327 1334
all 1335
all 1336
spec 128 147 259
spec 1337 8 1338
spec 1321 228 1339
spec 1307 277 1340
mp 178 1341 259
mp 576 1342 259
mp 606 1297 1343
mp 598 600 1344
intro 1345
mp 577 591 1346
intro 1347
gen 1348
gen 1349
mp 238 259 1350
imp 105 83
= 10 96
imp 1353 83
all 1354
imp 1355 83
imp 1352 1356
spec 180 8 259
spec 1357 0 1358
+ 231 8
s 1360
+ 1361 0
= 1362 1360
imp 1363 83
all 1364
imp 1365 83
spec 143 260 259
+ 229 20
+ 1368 0
= 1369 1360
imp 1370 83
all 1371
imp 1372 83
= 1362 1368
imp 1374 83
all 1375
imp 1376 83
+ 578 20
s 1378
+ 1379 0
s 231
+ 1381 96
= 1380 1382
imp 1383 83
all 1384
imp 1385 83
+ 1382 0
= 1387 8
imp 1388 83
all 1389
imp 1390 83
= 1380 8
imp 1392 83
all 1393
imp 1394 83
imp 1391 1395
imp 1386 1396
+ 111 54
+ 1398 96
s 1399
+ 1400 0
= 1401 20
imp 1402 83
all 1403
imp 1404 83
= 1401 8
imp 1406 83
all 1407
imp 1408 83
imp 92 1409
imp 1405 1410
all 1411
s 277
+ 1413 8
s 260
spec 109 1415 259
spec 1412 1414 1416
spec 1397 260 1417
+ 1415 1
= 1419 1414
spec 1375 1 259
+ 1361 1
= 1422 0
= 0 1368
= 1368 0
+ 406 654
+ 55 1426
+ 1427 892
+ 1426 378
= 1429 655
+ 195 654
+ 1431 896
= 1432 669
+ 55 1431
+ 1434 899
= 1435 674
imp 1433 1436
imp 318 1437
+ 678 654
+ 1439 904
= 1440 8
+ 55 1439
+ 1442 907
= 1443 323
imp 1441 1444
imp 318 1445
all 1446
+ 691 654
+ 1448 913
= 1449 8
+ 55 1448
+ 1451 916
= 1452 213
imp 1450 1453
imp 328 1454
all 1455
all 1456
+ 705 654
+ 1458 96
= 1459 8
+ 55 1458
+ 1461 336
= 1462 213
imp 1460 1463
imp 328 1464
all 1465
all 1466
all 1467
spec 352 1426 365
spec 1468 378 1469
spec 1457 54 1470
spec 1447 655 1471
spec 1438 0 1472
mp 318 1473 371
+ 51 654
+ 1475 312
= 1476 726
imp 1053 1477
imp 316 1478
= 1476 323
imp 1058 1480
imp 316 1481
all 1482
= 1476 213
imp 1058 1484
imp 430 1485
all 1486
all 1487
+ 1475 438
= 1489 213
imp 1069 1490
imp 430 1491
all 1492
all 1493
all 1494
spec 454 654 467
spec 1495 1 1496
spec 1488 54 1497
spec 1483 654 1498
spec 1479 8 1499
mp 316 1500 373
mp 1053 1501 1083
mp 1430 1474 1502
= 1413 1427
+ 377 1431
= 229 1505
+ 1505 0
= 1368 1507
imp 183 1508
imp 1506 1509
= 1381 8
= 96 0
= 1382 11
imp 1512 1513
imp 1511 1514
all 1515
s 578
= 1517 8
+ 1517 20
= 1519 11
imp 183 1520
imp 1518 1521
all 1522
all 1523
spec 190 1413 259
spec 1524 8 1525
spec 1516 1427 1526
spec 1510 892 1527
= 229 0
+ 54 277
+ 54 228
= 1531 0
+ 784 659
+ 475 475
= 1534 1426
+ 665 665
= 1536 1431
+ 793 671
= 1538 1434
imp 1537 1539
imp 316 1540
+ 679 679
= 1542 8
+ 802 684
= 1544 323
imp 1543 1545
imp 316 1546
all 1547
+ 692 692
= 1549 8
+ 812 697
= 1551 213
imp 1550 1552
imp 430 1553
all 1554
all 1555
spec 827 475 828
spec 1556 54 1557
spec 1548 1426 1558
spec 1541 0 1559
mp 316 1560 373
+ 313 313
= 1562 1475
imp 724 1563
imp 496 1564
= 1562 500
imp 730 1566
imp 496 1567
all 1568
= 1562 213
imp 730 1570
imp 505 1571
all 1572
all 1573
spec 517 54 527
spec 1574 1 1575
spec 1569 654 1576
spec 1565 8 1577
mp 496 1578 532
mp 724 1579 753
mp 1535 1561 1580
= 1531 842
imp 311 1582
imp 841 1583
+ 54 231
= 1585 11
imp 760 1586
imp 481 1587
all 1588
spec 487 277 488
spec 1589 784 1590
spec 1584 659 1591
mp 839 1592 859
mp 1186 1593 1276
subst 1532 1533 1427 1581 1594
spec 193 277 259
subst 1529 1530 1427 1595 1596
mp 1504 1528 1597
mp 945 1598 994
subst 1425 1428 656 1503 1599
refl 1414
law 1601
subst 1424 1414 656 1600 1602
= 1415 656
= 1361 1088
= 1422 1090
imp 536 1606
imp 1605 1607
= 1379 8
+ 1379 1
= 1610 11
imp 536 1611
imp 1609 1612
all 1613
= 1400 8
+ 1400 20
= 1616 11
imp 183 1617
imp 1615 1618
all 1619
all 1620
spec 190 1415 259
spec 1621 1 1622
spec 1614 656 1623
spec 1608 1003 1624
= 1361 0
+ 54 260
+ 54 1360
= 1628 0
= 260 1115
= 1360 0
= 1628 842
imp 1631 1632
imp 841 1633
= 1378 0
+ 54 1378
= 1636 11
imp 1635 1637
imp 481 1638
all 1639
spec 487 260 488
spec 1640 784 1641
spec 1634 1115 1642
mp 839 1643 859
+ 661 786
+ 660 785
= 1646 660
+ 667 790
= 1648 667
+ 672 794
= 1650 1117
imp 1649 1651
imp 316 1652
+ 681 799
= 1654 8
+ 685 803
= 1656 323
imp 1655 1657
imp 316 1658
all 1659
+ 694 809
= 1661 8
+ 698 813
= 1663 213
imp 1662 1664
imp 430 1665
all 1666
all 1667
+ 923 54
+ 1669 96
= 1670 8
+ 51 1669
+ 1672 438
= 1673 213
imp 1671 1674
imp 430 1675
all 1676
all 1677
all 1678
spec 454 660 467
spec 1679 785 1680
spec 1668 54 1681
spec 1660 660 1682
spec 1653 0 1683
mp 316 1684 373
+ 309 493
= 1686 309
imp 318 1687
imp 318 1688
= 1686 323
imp 425 1690
imp 318 1691
all 1692
= 1686 213
imp 425 1694
imp 328 1695
all 1696
all 1697
+ 309 336
= 1699 213
imp 437 1700
imp 328 1701
all 1702
all 1703
all 1704
spec 352 54 365
spec 1705 1 1706
spec 1698 54 1707
spec 1693 54 1708
spec 1689 8 1709
mp 318 1710 371
mp 318 1711 371
mp 1647 1685 1712
+ 406 667
= 231 1714
+ 1714 0
= 1360 1716
imp 88 1717
imp 1715 1718
= 578 8
= 1378 11
imp 183 1721
imp 1720 1722
all 1723
= 1398 8
+ 1398 20
= 1726 11
imp 183 1727
imp 1725 1728
all 1729
all 1730
spec 190 228 259
spec 1731 0 1732
spec 1724 661 1733
spec 1719 786 1734
mp 756 1735 997
mp 838 1736 886
subst 1631 1645 1115 1713 1737
mp 1630 1644 1738
subst 1629 1116 656 1140 1739
spec 193 260 259
subst 1626 1627 656 1740 1741
mp 1604 1625 1742
mp 1086 1743 1291
subst 1423 1004 656 1085 1744
subst 1423 656 1414 1603 1745
mp 1420 1421 1746
intro 1747
mp 1377 1418 1748
+ 1381 0
= 1750 578
imp 1751 83
all 1752
imp 1753 83
+ 578 8
= 1387 1755
imp 1756 83
all 1757
imp 1758 83
imp 105 1759
imp 1754 1760
+ 1517 0
= 1762 1398
imp 1763 83
all 1764
imp 1765 83
+ 1519 0
+ 1398 8
= 1767 1768
imp 1769 83
all 1770
imp 1771 83
imp 92 1772
imp 1766 1773
all 1774
s 1398
+ 1776 0
= 1777 96
imp 1778 83
all 1779
imp 1780 83
+ 1776 20
+ 1782 0
= 1783 119
imp 1784 83
all 1785
imp 1786 83
imp 92 1787
imp 1781 1788
all 1789
all 1790
spec 128 1413 259
spec 1791 228 1792
spec 1775 8 1793
spec 1761 0 1794
mp 235 1795 259
mp 92 1796 259
mp 1373 1749 1797
mp 1366 1367 1798
intro 1799
mp 154 1359 1800
intro 1801
gen 1802
gen 1803
mp 241 259 1804
= 11 1
imp 1806 83
all 1807
imp 1808 83
spec 173 0 259
spec 172 1 1810
imp 292 83
imp 1812 1809
spec 226 1 259
spec 1813 0 1814
s 307
+ 1816 0
= 1817 307
imp 1818 83
all 1819
imp 1820 83
spec 143 192 259
+ 9 54
+ 1823 0
= 1824 307
imp 1825 83
all 1826
imp 1827 83
= 1817 1823
imp 1829 83
all 1830
imp 1831 83
s 482
+ 1833 0
+ 130 54
= 1834 1835
imp 1836 83
all 1837
imp 1838 83
+ 1835 0
= 1840 8
imp 1841 83
all 1842
imp 1843 83
= 1834 8
imp 1845 83
all 1846
imp 1847 83
imp 1844 1848
imp 1839 1849
s 436
+ 1851 0
= 1852 20
imp 1853 83
all 1854
imp 1855 83
= 1852 8
imp 1857 83
all 1858
imp 1859 83
imp 92 1860
imp 1856 1861
all 1862
+ 147 54
s 192
spec 109 1865 259
spec 1863 1864 1866
spec 1850 192 1867
+ 1865 1
= 1869 1864
spec 1830 1 259
+ 1816 1
= 1872 0
= 0 1823
= 1823 0
+ 309 313
= 1876 726
imp 724 1877
imp 318 1878
= 1876 323
imp 730 1880
imp 318 1881
all 1882
= 1876 213
imp 730 1884
imp 328 1885
all 1886
all 1887
spec 1705 54 1706
spec 1888 54 1889
spec 1883 654 1890
spec 1879 0 1891
mp 318 1892 371
mp 724 1893 753
= 147 309
= 9 660
+ 660 0
= 1823 1897
imp 380 1898
imp 1896 1899
= 1835 11
imp 380 1901
imp 765 1902
all 1903
spec 778 54 779
spec 1904 309 1905
spec 1900 313 1906
mp 375 491 415
mp 376 1908 403
subst 308 421 309 474 1909
subst 783 192 309 1910 889
mp 1895 1907 1911
mp 375 1912 559
subst 1875 1876 726 1894 1913
refl 1864
law 1915
subst 1874 1864 726 1914 1916
spec 1057 0 1080
mp 318 1918 371
mp 1053 1919 1083
= 1865 726
= 1816 655
+ 655 0
= 1872 1923
imp 536 1924
imp 1922 1925
= 1833 8
+ 1833 1
= 1928 11
imp 536 1929
imp 1927 1930
all 1931
= 1851 8
+ 1851 20
= 1934 11
imp 183 1935
imp 1933 1936
all 1937
all 1938
spec 190 1865 259
spec 1939 1 1940
spec 1932 726 1941
spec 1926 493 1942
= 1816 0
+ 54 192
+ 54 307
= 1946 0
spec 729 0 742
mp 316 1948 373
mp 724 1949 753
= 192 309
= 1946 477
imp 308 1952
imp 476 1953
= 482 0
+ 54 482
= 1956 11
imp 1955 1957
imp 481 1958
all 1959
spec 487 192 488
spec 1960 313 1961
spec 1954 309 1962
mp 375 1963 415
mp 1951 1964 1910
subst 1947 725 726 1950 1965
spec 193 192 259
subst 1944 1945 726 1966 1967
mp 1921 1943 1968
mp 535 1969 555
subst 1873 1054 726 1920 1970
subst 1873 726 1864 1917 1971
mp 1870 1871 1972
intro 1973
mp 1832 1868 1974
= 131 54
imp 1976 83
all 1977
imp 1978 83
= 1840 307
imp 1980 83
all 1981
imp 1982 83
imp 292 1983
imp 1979 1984
= 1308 54
imp 1986 83
all 1987
imp 1988 83
= 1313 307
imp 1990 83
all 1991
imp 1992 83
imp 92 1993
imp 1989 1994
all 1995
spec 1337 54 1338
spec 1996 54 1997
spec 1985 0 1998
mp 245 1999 259
mp 292 2000 259
mp 1828 1975 2001
mp 1821 1822 2002
intro 2003
mp 1812 1815 2004
mp 1809 1811 2005
= 10 1
imp 2007 83
all 2008
imp 2009 83
imp 2010 83
spec 226 0 259
spec 225 1 2012
= 192 9
imp 2014 83
all 2015
imp 2016 83
= 192 130
imp 2018 83
all 2019
imp 2020 83
imp 166 292
imp 2021 2022
spec 301 147 302
spec 2023 1 2024
= 192 147
spec 2015 0 259
= 0 9
refl 147
law 2029
subst 2028 147 309 1911 2030
subst 308 309 147 2031 562
mp 2026 2027 2032
intro 2033
mp 2017 2025 2034
mp 2010 2035 259
mp 283 284 2036
intro 2037
mp 2011 2013 2038
mp 86 2006 2039
intro 2040
gen 2041
mp 247 1805 2042
intro 2043
mp 250 1351 2044
intro 2045
mp 253 572 2046
intro 2047
intro 2048
imp 158 83
spec 180 0 259
spec 179 8 2051
mp 2050 2052 259
mp 166 259 2053
intro 2054
dne 2055
intro 2056
gen 2057
gen 2058
mp 227 2049 2059
intro 2060
v n7
* 2062 8
+ 2063 203
* 202 8
+ 2065 111
+ 2064 2066
= 2067 0
* 204 0
+ 2069 206
+ 2062 202
* 2071 8
+ 203 111
+ 2072 2073
= 2074 0
+ 70 206
* 96 8
+ 2077 2073
+ 2077 0
= 2078 2079
refl 2076
law 2081
subst 2080 206 8 259 2082
+ 64 2073
= 2074 2084
refl 2070
law 2086
subst 2085 204 20 259 2087
subst 2075 2076 213 2083 2088
* 0 203
* 0 202
+ 96 111
+ 2091 2092
+ 2090 2093
= 0 2074
+ 2090 2091
+ 2096 2092
* 8 202
* 8 2062
+ 2098 2099
+ 2100 0
+ 2099 0
+ 2098 2102
= 2101 2103
* 20 2062
+ 2105 8
+ 2106 0
+ 2105 11
= 2107 2108
all 2109
spec 26 2090 259
spec 2110 2091 2111
spec 2104 2092 2112
+ 2096 206
+ 2100 2073
= 2115 2101
+ 203 0
+ 0 203
= 2117 2118
spec 18 111 259
spec 2119 96 2120
refl 2114
law 2122
subst 2116 206 2092 2121 2123
+ 0 2073
= 2074 2125
= 2072 0
+ 203 202
* 2128 0
+ 202 2062
* 2130 8
= 2131 0
+ 210 208
+ 2065 2063
= 2134 0
+ 2090 208
+ 2098 2063
+ 2098 0
= 2137 2138
* 2062 0
* 0 2062
= 2140 2141
spec 66 202 259
spec 2142 0 2143
refl 2136
law 2145
subst 2139 208 2091 2144 2146
+ 0 2063
= 2134 2148
= 208 2091
spec 66 203 259
spec 2150 0 2151
refl 2133
law 2153
subst 2149 210 2090 2152 2154
subst 2135 2136 2096 2147 2155
* 2130 0
+ 208 2140
= 2157 2158
+ 2062 8
* 2160 0
+ 2140 59
= 2161 2162
all 2163
spec 80 203 259
spec 2164 202 2165
spec 2159 0 2166
subst 2132 2133 2096 2156 2167
= 2072 64
+ 2062 0
+ 0 2062
= 2170 2171
spec 18 202 259
spec 2172 203 2173
refl 2069
law 2175
subst 2169 204 2128 2174 2176
subst 2127 2129 2096 2168 2177
subst 2126 2069 2096 2178 2087
subst 2075 2114 2097 2124 2179
subst 2075 2097 2094 2113 2180
subst 2095 2070 2094 2181 2087
+ 2091 111
+ 2090 96
+ 2183 2184
+ 2099 203
+ 2098 111
+ 2186 2187
= 2188 0
+ 2090 2092
+ 2091 2190
+ 2099 2138
= 2192 2103
v n8
* 20 2194
+ 2195 11
+ 2195 0
+ 8 2197
= 2196 2198
all 2199
spec 37 2091 259
spec 2200 2090 2201
spec 2193 2092 2202
+ 111 2184
+ 2091 2204
+ 203 2187
+ 2099 2206
= 2207 2102
= 2206 0
+ 2090 206
+ 2098 2073
= 2211 2138
refl 2210
law 2213
subst 2212 206 2092 2121 2214
+ 203 2138
+ 2098 2117
= 2216 2217
+ 202 11
+ 202 0
+ 8 2220
= 2219 2221
all 2222
spec 37 111 259
spec 2223 2090 2224
spec 2218 96 2225
subst 2209 2210 2190 2215 2226
refl 2205
law 2228
subst 2208 2204 2190 2227 2229
+ 2186 0
+ 2099 2117
= 2231 2232
+ 2195 8
+ 2234 0
= 2235 2196
all 2236
spec 26 2091 259
spec 2237 111 2238
spec 2233 2184 2239
subst 2189 2205 2191 2230 2240
subst 2189 2191 2094 2203 2241
+ 2183 211
+ 2186 2066
= 2244 2231
+ 0 111
= 2066 2246
refl 211
law 2248
subst 2247 210 2090 2152 2249
refl 2243
law 2251
subst 2245 211 2184 2250 2252
+ 0 2066
= 2067 2254
= 2064 2118
refl 209
law 2257
subst 2256 208 2091 2144 2258
refl 212
law 2260
subst 2255 209 2183 2259 2261
subst 2068 2243 2185 2253 2262
subst 2068 2185 2094 2242 2263
subst 2068 2094 2070 2182 2264
subst 2068 2070 213 2089 2265
intro 2266
intro 2267
gen 2268
gen 2269
gen 2270
gen 2271
gen 2272
gen 2273
gen 2274
mp 223 2061 2275
intro 2276
+ 678 8
= 0 2278
= 2278 0
spec 6 0 259
= 2278 16
spec 52 20 259
refl 196
law 2284
subst 2282 195 1 2283 2285
subst 2280 5 0 2281 2286
subst 2279 196 0 2287 2285
subst 183 0 196 2288 259
intro 2289
gen 2290
gen 2291
gen 2292
mp 201 2277 2293
intro 2294
spec 18 0 259
spec 17 54 2296
s 2
s 974
= 2299 147
refl 2298
law 2301
subst 2300 2 0 396 2302
addS 0 1
law 2304
subst 311 2298 147 2303 2305
subst 310 277 147 2306 419
subst 783 277 192 2297 2307
gen 2308
mp 194 2295 2309
intro 2310
= 206 0
+ 8 20
+ 20 96
= 2314 28
refl 2313
law 2316
subst 2315 20 0 259 2317
+ 0 96
= 206 2319
refl 184
law 2321
subst 2320 96 8 259 2322
subst 2312 2313 11 2318 2323
intro 2324
intro 2325
gen 2326
gen 2327
gen 2328
gen 2329
mp 191 2311 2330
intro 2331
= 0 8
imp 2333 83
spec 169 0 259
spec 168 8 2335
= 11 96
imp 2337 83
all 2338
imp 2339 83
imp 1352 2340
spec 160 8 259
spec 2341 0 2342
mp 154 2343 259
mp 158 2336 2344
imp 183 105
spec 94 8 259
spec 2346 0 2347
refl 0
law 2349
subst 2333 0 8 259 2350
mp 88 2348 2351
mp 92 259 2352
intro 2353
mp 2334 2345 2354
intro 2355
gen 2356
gen 2357
mp 181 2332 2358
intro 2359
= 131 20
imp 2361 83
all 2362
imp 2363 83
spec 143 8 259
= 1308 20
imp 2366 83
all 2367
imp 2368 83
= 1308 8
imp 2370 83
all 2371
imp 2372 83
imp 92 2373
imp 2369 2374
= 1323 20
imp 2376 83
all 2377
imp 2378 83
= 1323 8
imp 2380 83
all 2381
imp 2382 83
imp 92 2383
imp 2379 2384
all 2385
spec 109 9 259
spec 2386 0 2387
spec 2375 8 2388
imp 183 83
imp 2390 2373
imp 105 2391
spec 169 8 259
spec 2392 0 2393
mp 92 2394 259
mp 162 2395 259
mp 166 2389 2396
mp 158 2397 259
mp 2364 2365 2398
intro 2399
dne 2400
intro 2401
intro 2402
gen 2403
gen 2404
mp 174 2360 2405
intro 2406
spec 152 0 259
mp 146 2408 259
spec 1325 0 259
+ 1322 8
= 2411 0
= 0 96
= 0 117
refl 119
law 2415
subst 2414 119 20 259 2416
refl 20
law 2418
subst 2413 20 119 2417 2419
= 2411 112
= 0 20
refl 8
law 2423
subst 2422 8 147 259 2424
+ 54 2319
+ 96 147
+ 111 9
= 0 2428
= 2428 0
+ 96 192
+ 111 307
= 2432 0
+ 54 97
+ 54 1314
= 2435 192
= 112 2246
spec 18 96 259
spec 2437 0 2438
refl 2434
law 2440
subst 2436 97 2319 2439 2441
+ 111 192
+ 54 112
= 2443 2444
+ 203 11
+ 8 2117
= 2446 2447
all 2448
spec 37 96 259
spec 2449 54 2450
spec 2445 0 2451
subst 2433 2434 2426 2442 2452
= 2428 112
refl 2427
law 2455
subst 2454 147 192 2308 2456
subst 2430 2431 2426 2453 2457
subst 2429 2427 2426 2458 2456
+ 436 0
+ 54 111
+ 2461 8
= 2462 0
+ 2461 0
= 2464 2444
+ 307 0
+ 54 11
= 2466 2467
all 2468
spec 26 54 259
spec 2469 96 2470
spec 2465 0 2471
subst 2463 2434 2426 2442 2472
= 2411 16
= 1322 0
spec 2437 54 2438
= 0 1398
= 1398 0
+ 96 1
s 2479
+ 111 1
s 2481
= 2482 147
add0 96
law 2484
refl 2480
law 2486
subst 2483 2479 96 2485 2487
addS 96 1
law 2489
subst 2478 2480 771 2488 2490
refl 578
law 2492
subst 2477 578 771 2491 2493
subst 2475 578 436 2476 2494
refl 1308
law 2496
subst 2474 771 436 2495 2497
subst 2412 2460 2426 2473 2498
subst 2412 2426 2427 2459 2499
subst 2421 147 8 2425 2500
subst 2412 119 20 2420 2501
mp 2366 2410 2502
intro 2503
mp 1327 259 2504
intro 2505
gen 2506
mp 150 2409 2507
intro 2508
dne 2509
mp 2369 259 2510
intro 2511
= 96 97
subst 2333 0 1 259 2350
= 0 2479
+ 20 1
add0 20
law 2517
refl 2516
law 2519
subst 2515 2516 20 2518 2520
subst 2513 1 0 2514 2521
subst 1512 28 8 259 2522
mp 40 259 2523
intro 2524
dne 2525
mp 2369 259 2526
intro 2527
mp 146 2512 2528
intro 2529
dne 2530
mp 2369 259 2531
intro 2532
gen 2533
mp 91 259 2534
intro 2535
dne 2536
intro 2537
intro 2538
gen 2539
gen 2540
mp 170 2407 2541
intro 2542
= 11 130
imp 2544 83
all 2545
imp 2546 83
imp 224 2547
all 2548
imp 160 2549
all 2550
imp 86 83
imp 2552 1809
all 2553
ind 160
spec 86 0 259
mp 86 259 2556
intro 2557
dne 2558
intro 2559
gen 2560
mp 2554 2555 2561
= 28 771
imp 2563 83
all 2564
imp 2565 83
= 11 1322
imp 2567 83
all 2568
imp 2569 83
spec 137 0 259
spec 136 20 2571
= 112 8
imp 2573 83
all 2574
imp 2575 83
imp 2576 83
= 11 111
imp 2578 83
all 2579
imp 2580 83
imp 2577 2581
spec 2582 0 259
= 1323 9
imp 2584 83
all 2585
imp 2586 83
imp 2576 2587
spec 137 20 259
spec 2588 0 2589
mp 105 2590 259
subst 2383 147 8 2425 2591
mp 2369 259 2592
intro 2593
mp 1352 2583 2594
mp 2340 2572 2595
subst 2570 147 8 2425 2596
mp 2566 259 2597
intro 2598
gen 2599
mp 150 2409 2600
intro 2601
dne 2602
mp 2547 259 2603
intro 2604
= 11 771
imp 2606 83
all 2607
imp 2608 83
spec 86 9 259
subst 2609 1 0 2514 2610
mp 2547 259 2611
intro 2612
mp 146 2605 2613
intro 2614
dne 2615
intro 2616
gen 2617
intro 2618
gen 2619
mp 2551 2562 2620
mp 161 2543 2621
intro 2622
= 147 1
imp 2624 83
= 9 147
imp 2626 83
all 2627
imp 2628 83
imp 2625 2629
imp 152 2630
all 2631
imp 548 83
= 1 147
imp 2634 83
all 2635
imp 2636 83
imp 2633 2637
ind 152
mp 548 259 554
intro 2640
dne 2641
intro 2642
mp 2638 2639 2643
= 147 147
spec 2627 0 259
mp 2645 2646 2030
intro 2647
intro 2648
intro 2649
gen 2650
mp 2632 2644 2651
mp 153 2623 2652
intro 2653
nz 0
law 2655
+ 8 147
= 2657 974
+ 0 9
= 2659 2
= 9 1
imp 2660 2661
+ 0 130
= 2663 16
imp 2664 765
all 2665
spec 49 147 259
spec 2666 1 2667
spec 2662 8 2668
+ 20 9
= 2670 0
+ 130 8
= 2672 0
= 0 2516
refl 974
law 2675
subst 2674 974 8 976 2676
subst 2673 8 974 2677 259
+ 54 16
= 0 2672
+ 482 8
= 2681 0
+ 54 21
= 2683 192
= 28 45
spec 18 8 259
spec 2685 0 2686
refl 2467
law 2688
subst 2684 11 16 2687 2689
+ 482 0
+ 54 28
= 2691 2692
spec 2469 8 2470
spec 2693 0 2694
subst 2682 2467 2679 2690 2695
= 2672 16
= 130 0
spec 2685 54 2686
= 0 231
s 2516
= 2701 147
refl 2299
law 2703
subst 2702 974 8 976 2704
addS 8 1
law 2706
subst 760 2299 9 2705 2707
refl 228
law 2709
subst 2700 228 9 2708 2710
subst 2698 228 307 2699 2711
refl 10
law 2713
subst 2697 9 307 2712 2714
subst 2673 2466 2679 2696 2715
subst 2680 10 2679 2716 2714
+ 8 192
+ 20 307
= 2719 0
+ 20 192
= 2721 2692
+ 96 11
+ 8 97
= 2723 2724
all 2725
spec 37 8 259
spec 2726 54 2727
spec 2722 0 2728
subst 2720 2467 2679 2690 2729
= 2670 28
refl 2657
law 2732
subst 2731 147 192 2308 2733
subst 2671 2718 2679 2730 2734
subst 2671 2679 10 2717 2735
subst 2671 10 974 2678 2736
mp 2658 2669 2737
mp 2624 2656 2738
mp 83 259 2739
intro 2740
gen 2741
mp 141 259 2742
intro 2743
dne 2744
intro 2745
gen 2746
mp 144 2654 2747
intro 2748
= 1308 130
imp 2750 83
all 2751
imp 2752 83
spec 2751 0 259
+ 771 8
= 2755 147
= 0 119
refl 28
law 2758
subst 2757 28 8 259 2759
subst 2422 8 28 2760 2424
= 2755 0
+ 54 45
s 28
s 119
= 0 2765
= 2765 0
+ 45 54
+ 8 96
+ 2769 54
= 2770 0
+ 0 482
= 2718 2467
spec 37 0 259
spec 36 54 2774
spec 2773 20 2775
+ 0 231
+ 8 578
= 2778 11
= 97 2319
spec 18 20 259
spec 2780 54 2781
refl 2777
law 2783
subst 2779 231 482 2782 2784
+ 2769 0
= 2786 2724
spec 26 0 259
spec 25 20 2788
spec 2787 54 2789
subst 2771 2777 2772 2785 2790
subst 2771 2772 2763 2776 2791
s 45
= 0 2770
+ 45 1
s 2795
+ 2769 1
s 2797
= 2798 147
add0 45
law 2800
refl 2796
law 2802
subst 2799 2795 45 2801 2803
addS 45 1
law 2805
subst 2771 2796 2793 2804 2806
refl 2768
law 2808
subst 2794 2768 2793 2807 2809
= 2765 147
spec 2780 0 2781
refl 2764
law 2813
subst 2811 28 45 2812 2814
subst 2767 2793 2768 2810 2815
subst 2767 2768 2763 2792 2816
subst 2766 2764 2763 2817 2814
+ 436 8
= 2819 0
+ 54 119
= 2821 192
refl 2692
law 2823
subst 2822 28 45 2812 2824
= 2460 2434
spec 2469 20 2470
spec 2826 0 2827
subst 2820 2692 2763 2825 2828
= 2755 16
= 771 0
= 0 578
= 2480 147
refl 2701
law 2834
subst 2833 2516 20 2518 2835
addS 20 1
law 2837
subst 766 2701 130 2836 2838
refl 231
law 2840
subst 2832 231 130 2839 2841
subst 2831 231 482 2782 2842
refl 131
law 2844
subst 2830 130 482 2843 2845
subst 2762 2691 2763 2829 2846
subst 2762 2763 2764 2818 2847
subst 2756 28 8 2761 2848
mp 132 2754 2849
intro 2850
mp 2753 259 2851
intro 2852
gen 2853
mp 91 259 2854
intro 2855
dne 2856
intro 2857
gen 2858
gen 2859
mp 138 2749 2860
intro 2861
+ 203 96
+ 2863 0
= 2864 117
imp 2865 83
all 2866
imp 2867 83
+ 202 111
+ 2869 0
= 2870 2863
imp 2871 83
all 2872
imp 2873 83
+ 2863 11
= 2875 117
spec 2872 11 259
+ 2869 21
= 2878 2319
+ 203 8
= 0 203
+ 202 20
= 0 2882
refl 2880
law 2884
subst 2883 2880 111 259 2885
refl 111
law 2887
subst 2881 111 2880 2886 2888
+ 2882 0
= 2878 2890
= 0 1314
refl 97
law 2893
subst 2892 97 20 259 2894
subst 2413 20 97 2895 2419
= 2878 0
+ 96 203
+ 8 2898
+ 0 2899
+ 2880 97
+ 2882 1314
= 0 2902
= 2902 0
+ 8 203
+ 2905 2319
+ 20 202
+ 8 111
+ 2907 2908
= 2909 0
+ 0 2898
+ 8 2911
spec 2726 0 2727
spec 35 2898 2913
+ 203 2319
+ 8 2915
+ 202 2908
+ 20 2917
= 2918 28
= 2917 0
+ 0 2863
+ 8 2869
= 2922 11
+ 0 202
= 2220 2924
spec 18 203 259
spec 2925 96 2926
refl 2921
law 2928
subst 2923 2863 2898 2927 2929
+ 2062 11
+ 8 2170
= 2931 2932
all 2933
spec 37 203 259
spec 2934 0 2935
spec 2222 96 2936
subst 2920 2921 2911 2930 2937
refl 2916
law 2939
subst 2919 2915 2911 2938 2940
+ 2907 0
+ 20 2220
= 2942 2943
+ 119 0
= 2945 2723
all 2946
spec 26 8 259
spec 2947 203 2948
spec 2944 2319 2949
subst 2910 2916 2912 2941 2950
subst 2910 2912 2900 2914 2951
+ 2905 97
+ 2907 1314
= 2954 2942
refl 2953
law 2956
subst 2955 97 2319 2439 2957
+ 0 1314
= 2902 2959
spec 2925 8 2926
refl 2901
law 2962
subst 2960 2880 2905 2961 2963
subst 2904 2953 2906 2958 2964
subst 2904 2906 2900 2952 2965
subst 2903 2901 2900 2966 2963
+ 2898 16
+ 111 202
+ 2969 2313
= 2970 0
+ 0 2905
+ 96 2972
+ 8 2907
+ 111 2974
= 2975 0
+ 96 2905
+ 0 2977
+ 111 2907
+ 8 2979
= 2980 11
+ 111 28
+ 20 112
= 2982 2983
spec 2449 8 2450
spec 2984 203 2985
refl 2978
law 2987
subst 2981 2977 2899 2986 2988
+ 111 11
+ 8 112
= 2990 2991
spec 2449 0 2450
spec 2992 2905 2993
subst 2976 2978 2900 2989 2994
+ 203 16
+ 96 2996
+ 202 2313
+ 111 2998
= 2999 112
= 2998 0
+ 0 2880
+ 8 2882
= 3003 11
refl 3002
law 3005
subst 3004 2880 2905 2961 3006
spec 2222 8 2936
subst 3001 3002 2972 3007 3008
refl 2997
law 3010
subst 3000 2996 2972 3009 3011
+ 2969 0
+ 111 2220
= 3013 3014
+ 2880 0
= 3016 2446
all 3017
spec 26 96 259
spec 3018 203 3019
spec 3015 16 3020
subst 2971 2997 2973 3012 3021
subst 2971 2973 2900 2995 3022
+ 2898 11
+ 2969 21
= 3025 3013
refl 3024
law 3027
subst 3026 11 16 2687 3028
+ 0 21
= 2878 3030
refl 2875
law 3032
subst 3031 2863 2898 2927 3033
subst 2897 3024 2968 3029 3034
subst 2897 2968 2900 3023 3035
subst 2897 2900 2901 2967 3036
subst 2891 97 20 2896 3037
subst 2879 2880 111 2889 3038
mp 2876 2877 3039
intro 3040
mp 2874 259 3041
intro 3042
gen 3043
mp 100 259 3044
intro 3045
dne 3046
mp 2868 259 3047
intro 3048
gen 3049
mp 115 259 3050
intro 3051
dne 3052
intro 3053
intro 3054
gen 3055
gen 3056
gen 3057
gen 3058
mp 129 2862 3059
intro 3060
= 112 20
imp 3062 83
all 3063
imp 3064 83
= 2117 96
imp 3066 83
all 3067
imp 3068 83
= 2990 20
spec 3067 11 259
+ 203 21
= 3072 0
= 3072 16
= 0 111
+ 203 20
= 0 3076
refl 1314
law 3078
subst 3077 1314 96 259 3079
refl 96
law 3081
subst 3075 96 1314 3080 3082
+ 0 2908
+ 1314 0
+ 3076 8
= 0 3086
= 3086 0
+ 2908 0
+ 20 203
+ 3090 8
= 3091 0
+ 8 2246
spec 35 111 2913
+ 20 2880
= 3095 28
spec 2119 0 2120
refl 2991
law 3098
subst 3096 112 2246 3097 3099
+ 3090 0
+ 20 2117
= 3101 3102
spec 2947 111 2948
spec 3103 0 3104
subst 3092 2991 3093 3100 3105
subst 3092 3093 3084 3094 3106
= 3086 16
spec 2119 8 2120
refl 3085
law 3110
subst 3108 1314 2908 3109 3111
subst 3088 3089 3084 3107 3112
subst 3087 3085 3084 3113 3111
+ 111 16
+ 203 2313
= 3116 0
+ 8 3076
= 3118 11
refl 2959
law 3120
subst 3119 1314 2908 3109 3121
spec 2223 0 2224
spec 2448 8 3123
subst 3117 2959 3084 3122 3124
= 3072 2117
refl 2990
law 3127
subst 3126 11 16 2687 3128
subst 3073 3115 3084 3125 3129
subst 3073 3084 3085 3114 3130
subst 3074 1314 96 3083 3131
subst 3073 97 20 2896 3132
mp 3070 3071 3133
intro 3134
mp 3069 259 3135
intro 3136
gen 3137
mp 100 259 3138
intro 3139
dne 3140
mp 3065 259 3141
intro 3142
gen 3143
mp 100 259 3144
intro 3145
dne 3146
intro 3147
intro 3148
gen 3149
gen 3150
gen 3151
mp 110 3061 3152
intro 3153
= 974 0
spec 90 1 259
= 2516 0
subst 3157 8 0 259 976
mp 3155 3156 3158
intro 3159
intro 3160
gen 3161
gen 3162
mp 95 3154 3163
intro 3164
spec 84 0 259
mp 6 3166 2281
intro 3167
gen 3168
mp 87 3165 3169
intro 3170
* 184 8
= 3172 0
* 0 21
* 8 184
= 3175 0
* 0 20
+ 3177 64
* 8 96
* 8 20
+ 3179 3180
= 3181 0
+ 70 64
+ 2077 3180
= 3184 2079
spec 66 0 259
spec 65 8 3186
refl 3183
law 3188
subst 3185 64 59 3187 3189
+ 0 3180
= 3181 3191
spec 65 20 3186
refl 3178
law 3194
subst 3192 3177 70 3193 3195
subst 3182 3183 77 3190 3196
* 8 97
+ 3179 59
= 3198 3199
spec 74 0 259
spec 73 20 3201
spec 3200 8 3202
subst 3176 3178 77 3197 3203
* 184 0
* 0 184
= 3205 3206
spec 66 21 259
spec 3207 0 3208
subst 3173 3174 77 3204 3209
gen 3210
gen 3211
gen 3212
mp 81 3171 3213
intro 3214
* 20 2657
* 20 147
+ 69 3217
= 3216 3218
imp 72 3219
all 3220
* 8 2
* 8 1
+ 59 3223
= 3222 3224
ind 72
* 20 974
= 3227 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3231 3232
* 20 1
= 0 3234
mul0 8
law 3236
refl 3223
law 3238
subst 3235 3223 1 3237 3239
refl 3230
law 3241
subst 3233 1 3223 3240 3242
= 0 3231
add0 59
law 3245
subst 3244 3230 59 3246 3242
subst 3229 3230 3224 3243 3247
= 3227 70
refl 3222
law 3250
subst 3249 2 0 396 3251
subst 3228 59 3224 3248 3252
mp 3225 3226 3253
* 96 2670
= 3255 0
* 20 12
s 21
* 96 3258
= 3259 0
+ 68 20
* 96 21
+ 3262 96
= 3263 0
+ 71 20
* 96 20
+ 3266 2077
+ 3267 96
= 3268 0
+ 70 20
+ 69 3270
+ 2077 96
+ 3266 3272
+ 3266 0
= 3273 3274
* 96 9
= 0 3276
mulS 20 0
law 3278
refl 3217
law 3280
subst 3277 3217 3270 3279 3281
refl 3271
law 3283
subst 3275 3270 3217 3282 3284
+ 3267 0
+ 3266 2079
= 3286 3287
* 111 96
+ 3289 8
+ 3290 0
+ 3289 11
= 3291 3292
all 3293
spec 26 69 259
spec 3294 70 3295
spec 3288 20 3296
subst 3269 3271 3218 3285 3297
= 3263 2319
refl 3261
law 3300
subst 3299 68 71 259 3301
subst 3264 3265 3218 3298 3302
mulS 20 11
law 3304
subst 3260 3261 3218 3303 3305
* 96 0
= 3255 3307
addS 8 0
law 3309
refl 3216
law 3311
subst 3308 2657 12 3310 3312
subst 3256 3257 3218 3306 3313
intro 3314
gen 3315
mp 3221 3254 3316
gen 3317
gen 3318
mp 75 3215 3319
intro 3320
* 8 147
* 147 8
= 3322 3323
imp 65 3324
all 3325
* 0 1
= 3327 51
ind 65
= 3223 0
= 0 406
refl 51
law 3332
subst 3331 51 1 988 3333
mul0 0
law 3335
subst 3330 1 51 3334 3336
mp 3328 3329 3337
* 20 9
= 3339 0
+ 59 8
+ 69 20
= 3342 0
+ 64 8
* 9 20
= 0 3345
spec 62 0 259
spec 61 8 3347
refl 3323
law 3349
subst 3346 3323 3344 3348 3350
= 3342 45
refl 3341
law 3353
subst 3352 59 64 259 3354
subst 3343 3344 3323 3351 3355
mulS 8 0
law 3357
subst 3340 3341 3323 3356 3358
intro 3359
gen 3360
mp 3326 3338 3361
gen 3362
mp 67 3321 3363
intro 3364
* 9 147
+ 3322 147
= 3366 3367
imp 61 3368
all 3369
* 147 1
+ 3327 1
= 3371 3372
ind 61
* 9 1
= 3375 0
+ 3223 1
= 0 3377
add0 3327
law 3379
refl 3372
law 3381
subst 3378 3372 3327 3380 3382
= 0 3223
refl 3327
law 3385
subst 3384 3327 1 3336 3386
subst 536 3327 3372 3383 3387
mul0 147
law 3389
subst 3376 1 3372 3388 3390
mp 3373 3374 3391
* 130 9
= 3393 0
+ 58 9
* 130 8
+ 3396 130
= 3397 0
+ 60 9
+ 69 8
+ 3400 130
= 3401 0
+ 60 8
s 3403
+ 3400 20
s 3405
= 3406 0
+ 3341 0
s 3408
+ 3342 8
s 3410
= 3411 0
+ 3341 147
+ 3342 9
= 3414 2659
= 0 3339
refl 3322
law 3417
subst 3416 3322 3341 3358 3418
refl 3413
law 3420
subst 3415 3341 3322 3419 3421
= 0 3414
addS 3341 0
law 3424
subst 3423 3413 3409 3425 3421
subst 3412 3413 3367 3422 3426
= 3406 147
+ 3400 0
+ 3232 8
= 3429 3430
+ 3266 8
+ 3432 0
+ 3274 8
= 3433 3434
all 3435
spec 32 59 259
spec 3436 0 3437
spec 3431 8 3438
refl 3404
law 3440
subst 3428 3403 3408 3439 3441
subst 3407 3409 3367 3427 3442
addS 60 8
law 3444
subst 3402 3404 3367 3443 3445
= 3397 2663
refl 3395
law 3448
subst 3447 58 60 259 3449
subst 3398 3399 3367 3446 3450
mulS 9 0
law 3452
subst 3394 3395 3367 3451 3453
intro 3454
gen 3455
mp 3370 3392 3456
gen 3457
mp 63 3365 3458
intro 3459
* 54 147
= 3461 147
imp 56 3462
all 3463
* 54 1
= 3465 1
ind 56
mul0 54
law 3468
mp 3466 3467 3469
* 54 9
= 3471 0
= 660 0
s 312
s 378
= 3475 0
s 55
s 377
= 3478 147
refl 3477
law 3480
subst 3479 55 0 259 3481
= 3475 147
add0 55
law 3484
refl 3474
law 3486
subst 3483 312 55 3485 3487
subst 3476 3477 147 3482 3488
addS 55 1
law 3490
subst 3473 3474 147 3489 3491
mulS 54 0
law 3493
subst 3472 309 147 3492 3494
intro 3495
gen 3496
mp 3464 3470 3497
mp 57 3460 3498
intro 3499
* 1 147
= 3501 1
imp 52 3502
all 3503
* 1 1
= 3505 1
ind 52
mul0 1
law 3508
mp 3506 3507 3509
* 1 9
= 3511 0
= 785 0
add0 51
law 3514
subst 3513 51 1 259 3515
mulS 1 0
law 3517
subst 3512 493 1 3516 3518
intro 3519
gen 3520
mp 3504 3510 3521
mp 53 3500 3522
intro 3523
= 97 28
= 96 20
imp 3525 3526
= 112 11
imp 3528 956
all 3529
spec 43 20 259
spec 3530 8 3531
spec 3527 0 3532
= 119 0
= 2769 0
spec 17 8 2296
subst 3535 16 11 3536 259
subst 3534 45 11 3537 2812
mp 39 3533 3538
intro 3539
gen 3540
gen 3541
gen 3542
mp 50 3524 3543
intro 3544
+ 20 147
= 3546 2657
imp 3547 40
imp 41 3548
all 3549
= 974 2
imp 3551 88
ind 41
subst 3157 2 0 396 259
subst 183 974 0 3554 2677
intro 3555
mp 3552 3553 3556
= 2764 12
inj 28 11
law 3559
+ 96 9
= 3561 0
subst 3562 2657 12 3310 259
= 0 3561
addS 20 0
law 3565
refl 3546
law 3567
subst 3564 3546 2764 3566 3568
subst 2767 3546 12 3563 3569
mp 3558 3560 3570
mp 39 259 3571
intro 3572
intro 3573
gen 3574
mp 3550 3557 3575
gen 3576
gen 3577
mp 44 3545 3578
intro 3579
+ 96 21
= 3581 0
+ 184 8
= 3583 0
+ 2313 0
+ 2314 0
+ 20 97
= 3586 3587
spec 2947 20 2948
spec 3588 0 3589
= 3583 16
spec 2780 8 2781
refl 22
law 3593
subst 3591 21 2313 3592 3594
subst 3584 3585 34 3590 3595
= 0 3583
+ 184 0
+ 96 28
= 3598 3599
= 3085 2990
all 3601
spec 26 20 259
spec 3602 8 3603
spec 3600 0 3604
subst 3597 22 23 3605 3594
subst 3582 22 34 3596 3606
gen 3607
gen 3608
gen 3609
mp 38 3580 3610
intro 3611
+ 20 16
+ 119 20
= 0 3614
spec 3602 0 3603
spec 2946 8 3616
refl 29
law 3618
subst 3615 29 3613 3617 3619
= 3581 97
refl 23
law 3622
subst 3621 11 16 2687 3623
subst 3582 3613 29 3620 3624
subst 3584 23 29 3625 3605
gen 3626
gen 3627
gen 3628
mp 33 3612 3629
intro 3630
+ 21 147
+ 20 2657
= 3632 3633
imp 24 3634
all 3635
+ 11 1
+ 8 2
= 3637 3638
ind 24
+ 21 1
= 3641 0
= 21 28
= 0 974
refl 2
law 3645
subst 3644 2 0 396 3646
refl 11
law 3648
subst 3643 0 2 3647 3649
add0 11
law 3651
subst 3642 11 3638 3650 3652
mp 3639 3640 3653
+ 184 9
= 3655 0
s 22
s 3583
= 3658 0
s 23
s 3581
= 3661 0
+ 20 12
+ 96 3258
= 3664 97
= 0 2670
subst 3666 2657 12 3310 2733
refl 3663
law 3668
subst 3665 12 2657 3667 3669
= 0 3664
addS 20 11
law 3672
subst 3671 3663 3660 3673 3669
subst 3662 3663 3633 3670 3674
= 3658 147
refl 3657
law 3677
subst 3676 22 23 259 3678
subst 3659 3660 3633 3675 3679
addS 21 0
law 3681
subst 3656 3657 3633 3680 3682
intro 3683
gen 3684
mp 3636 3654 3685
gen 3686
gen 3687
mp 27 3631 3688
intro 3689
+ 147 8
= 2657 3691
imp 17 3692
all 3693
= 2 5
ind 17
= 0 968
refl 5
law 3698
subst 3697 5 0 2281 3699
subst 3155 0 5 3700 396
mp 3695 3696 3701
= 3258 0
s 16
+ 9 20
= 0 3705
spec 14 0 259
spec 13 8 3707
refl 3691
law 3709
subst 3706 3691 3704 3708 3710
= 3258 147
refl 12
law 3713
subst 3712 11 16 259 3714
subst 3703 3704 3691 3711 3715
subst 2671 12 3691 3716 3310
intro 3717
gen 3718
mp 3694 3702 3719
gen 3720
mp 19 3690 3721
intro 3722
+ 9 147
s 2657
= 3724 3725
imp 13 3726
all 3727
+ 147 1
= 3729 2298
ind 13
+ 9 1
= 3732 0
subst 2626 0 2 3647 2030
add0 147
law 3735
subst 3733 147 2298 3734 3736
mp 3730 3731 3737
+ 130 9
= 3739 0
s 10
s 2672
= 3742 0
s 12
s 3258
= 3745 147
refl 3744
law 3747
subst 3746 12 2657 3667 3748
= 3742 147
refl 3741
law 3751
subst 3750 10 12 259 3752
subst 3743 3744 3725 3749 3753
addS 9 0
law 3755
subst 3740 3741 3725 3754 3756
intro 3757
gen 3758
mp 3728 3738 3759
gen 3760
mp 15 3723 3761
intro 3762
+ 1 147
= 3764 147
imp 6 3765
all 3766
ind 6
mp 496 3768 869
+ 1 9
= 3770 0
s 5
s 968
= 3773 147
refl 3772
law 3775
subst 3774 5 0 259 3776
addS 1 0
law 3778
subst 3771 3772 147 3777 3779
intro 3780
gen 3781
mp 3767 3769 3782
mp 7 3763 3783
intro 3784
gen 396
mp 4 3785 3786"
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
    (((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (n0 + (Nat.succ 0))) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n2) = (n0 + (Nat.succ 0))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (n0 + (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n2) = (n0 + (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n2) = (n0 + (Nat.succ 0)))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0)))))) :=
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
