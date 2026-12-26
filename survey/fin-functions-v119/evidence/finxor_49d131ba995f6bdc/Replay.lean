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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
v n12
= 24 108
imp 109 9
all 110
imp 111 9
* 5 2
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 112 128
all 129
all 130
v n9
s 132
+ 133 3
v n10
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 132
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 131 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
= 25 0
v n5
= 165 0
imp 164 166
+ 1 3
= 168 49
imp 169 9
all 170
imp 171 9
v n8
= 31 173
imp 174 9
all 175
imp 176 9
* 49 25
+ 178 3
v n15
= 179 180
imp 181 9
imp 177 182
imp 183 9
imp 184 9
all 185
imp 186 9
imp 172 187
imp 188 9
imp 167 189
imp 190 9
= 39 0
imp 164 192
* 49 165
+ 194 3
v n14
= 195 196
imp 197 9
imp 177 198
imp 199 9
imp 200 9
all 201
imp 202 9
imp 172 203
imp 204 9
imp 193 205
imp 206 9
= 32 0
imp 164 208
* 49 39
+ 210 3
= 211 108
imp 212 9
imp 177 213
imp 214 9
imp 215 9
all 216
imp 217 9
imp 172 218
imp 219 9
imp 209 220
imp 221 9
= 2 0
= 13 165
imp 223 224
= 168 2
imp 226 9
all 227
imp 228 9
= 74 2
imp 230 9
all 231
imp 232 9
* 2 3
+ 234 32
= 235 25
imp 236 9
all 237
imp 238 9
imp 239 9
imp 233 240
imp 241 9
imp 229 242
imp 243 9
imp 225 244
imp 245 9
= 5 39
imp 223 247
= 24 2
imp 249 9
all 250
imp 251 9
+ 234 13
= 253 165
imp 254 9
all 255
imp 256 9
imp 257 9
imp 252 258
imp 259 9
imp 229 260
imp 261 9
imp 248 262
imp 263 9
= 3 32
imp 223 265
= 31 2
imp 267 9
all 268
imp 269 9
+ 234 5
= 271 39
imp 272 9
all 273
imp 274 9
imp 275 9
imp 270 276
imp 277 9
imp 229 278
imp 279 9
imp 266 280
imp 281 9
= 3 6
imp 166 283
* 1 13
= 3 285
imp 192 286
imp 166 9
imp 192 9
= 13 0
= 5 0
= 3 0
imp 291 292
imp 290 293
imp 289 294
imp 288 295
= 5 1
= 3 1
imp 297 298
imp 290 299
imp 289 300
imp 288 301
= 13 1
imp 291 298
imp 303 304
imp 289 305
imp 288 306
imp 297 292
imp 303 308
imp 289 309
imp 288 310
imp 311 9
imp 307 312
imp 313 9
imp 314 9
imp 302 315
imp 316 9
imp 317 9
imp 296 318
imp 319 9
imp 320 9
imp 287 321
imp 322 9
imp 323 9
imp 284 324
imp 325 9
imp 282 326
imp 264 327
imp 246 328
imp 222 329
imp 207 330
imp 191 331
imp 163 332
all 333
all 334
all 335
all 336
all 337
all 338
all 339
all 340
= 179 196
imp 342 9
imp 177 343
imp 344 9
imp 345 9
all 346
imp 347 9
imp 172 348
imp 349 9
imp 167 350
imp 351 9
v n13
= 195 353
imp 354 9
imp 177 355
imp 356 9
imp 357 9
all 358
imp 359 9
imp 172 360
imp 361 9
imp 193 362
imp 363 9
v n11
= 211 365
imp 366 9
imp 177 367
imp 368 9
imp 369 9
all 370
imp 371 9
imp 172 372
imp 373 9
imp 209 374
imp 375 9
imp 376 329
imp 364 377
imp 352 378
imp 163 379
all 380
all 381
all 382
all 383
all 384
all 385
all 386
all 387
= 179 108
imp 389 9
imp 177 390
imp 391 9
imp 392 9
all 393
imp 394 9
imp 172 395
imp 396 9
imp 167 397
imp 398 9
= 211 135
imp 400 9
imp 177 401
imp 402 9
imp 403 9
all 404
imp 405 9
imp 172 406
imp 407 9
imp 209 408
imp 409 9
imp 410 329
imp 364 411
imp 399 412
imp 163 413
all 414
all 415
all 416
all 417
all 418
all 419
all 420
all 421
= 195 365
imp 423 9
imp 177 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 172 429
imp 430 9
imp 193 431
imp 432 9
= 211 132
imp 434 9
imp 177 435
imp 436 9
imp 437 9
all 438
imp 439 9
imp 172 440
imp 441 9
imp 209 442
imp 443 9
imp 444 329
imp 433 445
imp 191 446
imp 163 447
all 448
all 449
all 450
all 451
all 452
all 453
all 454
all 455
= 5 3
imp 456 457
imp 422 458
imp 388 459
imp 341 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
imp 433 411
imp 399 469
imp 163 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
= 179 365
imp 480 9
imp 177 481
imp 482 9
imp 483 9
all 484
imp 485 9
imp 172 486
imp 487 9
imp 167 488
imp 489 9
= 195 108
imp 491 9
imp 177 492
imp 493 9
imp 494 9
all 495
imp 496 9
imp 172 497
imp 498 9
imp 193 499
imp 500 9
imp 501 445
imp 490 502
imp 163 503
all 504
all 505
all 506
all 507
all 508
all 509
all 510
all 511
imp 512 457
imp 479 513
all 514
all 515
all 516
all 517
= 179 135
imp 519 9
imp 177 520
imp 521 9
imp 522 9
all 523
imp 524 9
imp 172 525
imp 526 9
imp 167 527
imp 528 9
= 195 135
imp 530 9
imp 177 531
imp 532 9
imp 533 9
all 534
imp 535 9
imp 172 536
imp 537 9
imp 193 538
imp 539 9
imp 540 445
imp 529 541
imp 163 542
all 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
imp 551 292
all 552
all 553
= 195 0
imp 555 9
imp 177 556
imp 557 9
imp 558 9
all 559
imp 560 9
imp 172 561
imp 562 9
imp 193 563
imp 564 9
imp 565 445
imp 529 566
imp 163 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
= 3 5
imp 576 577
all 578
all 579
* 2 5
+ 581 3
= 582 13
* 39 2
= 74 584
imp 585 9
all 586
imp 587 9
= 24 39
imp 589 9
all 590
imp 591 9
imp 588 592
imp 583 593
all 594
all 595
all 596
all 597
= 24 32
imp 599 9
all 600
imp 601 9
+ 5 3
= 603 1
imp 604 9
all 605
imp 606 9
* 2 13
+ 608 5
s 609
+ 610 3
* 32 2
= 611 612
imp 613 9
all 614
imp 615 9
imp 607 616
imp 602 617
all 618
all 619
all 620
imp 290 577
= 168 32
imp 623 9
all 624
imp 625 9
= 31 32
imp 627 9
all 628
imp 629 9
* 32 3
+ 631 5
= 632 13
imp 633 9
all 634
imp 635 9
imp 636 9
imp 630 637
imp 638 9
imp 626 639
imp 640 9
imp 622 641
imp 642 9
imp 602 577
imp 643 644
all 645
all 646
all 647
imp 648 9
imp 621 649
imp 650 9
imp 651 9
imp 598 652
imp 653 9
imp 654 9
imp 580 655
imp 656 9
imp 657 9
imp 554 658
imp 659 9
imp 660 9
imp 518 661
imp 662 9
imp 663 9
imp 468 664
imp 665 9
imp 666 9
imp 107 667
imp 668 9"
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
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 11 9
imp 105 95
all 106
imp 107 95
all 108
= 8 0
= 28 8
imp 111 95
all 112
imp 113 95
imp 110 114
all 115
all 116
v n3
+ 118 0
= 119 20
imp 120 95
all 121
imp 122 95
= 119 8
imp 124 95
all 125
imp 126 95
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 0
= 134 118
imp 135 95
all 136
imp 137 95
+ 133 20
+ 139 0
+ 118 8
= 140 141
imp 142 95
all 143
imp 144 95
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 20
+ 152 0
* 118 8
= 153 154
imp 155 95
all 156
imp 157 95
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 0
= 165 21
imp 166 95
all 167
imp 168 95
imp 169 123
all 170
all 171
all 172
s 20
+ 174 0
= 175 9
imp 176 95
all 177
imp 178 95
imp 114 179
all 180
all 181
= 10 8
imp 183 95
all 184
imp 185 95
imp 186 95
all 187
= 175 8
imp 189 95
all 190
imp 191 95
imp 110 95
imp 192 193
all 194
all 195
= 0 1
imp 197 95
s 0
= 8 199
imp 200 95
all 201
imp 202 95
imp 198 203
all 204
imp 114 95
= 11 20
imp 207 95
all 208
imp 209 95
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
= 10 118
imp 222 95
all 223
imp 224 95
+ 75 0
= 226 118
imp 227 95
imp 225 228
imp 229 95
= 20 1
= 8 1
imp 231 232
+ 57 0
= 234 118
imp 235 95
all 236
imp 237 95
= 10 133
imp 239 95
all 240
imp 241 95
* 118 20
+ 243 0
= 244 133
imp 245 95
imp 242 246
imp 247 95
imp 248 95
all 249
imp 250 95
imp 238 251
imp 252 95
imp 233 253
imp 254 95
imp 230 255
all 256
all 257
all 258
all 259
= 234 8
imp 261 95
all 262
imp 263 95
imp 264 203
all 265
= 10 20
imp 267 95
all 268
imp 269 95
imp 206 270
all 271
all 272
s 133
+ 274 0
v n5
s 276
= 275 277
imp 278 95
all 279
imp 280 95
* 274 8
+ 282 118
= 283 276
* 274 0
+ 285 20
= 286 276
imp 287 210
imp 284 288
imp 281 289
all 290
all 291
all 292
all 293
all 294
all 295
s 118
+ 297 0
= 298 276
imp 299 95
all 300
imp 301 95
* 133 118
+ 303 20
= 304 276
imp 305 95
imp 302 306
imp 307 95
= 10 276
imp 309 95
all 310
imp 311 95
* 133 8
+ 313 0
= 314 276
imp 315 95
imp 312 316
imp 317 95
= 118 8
= 20 0
imp 320 95
imp 319 321
imp 322 95
imp 318 323
imp 308 324
all 325
all 326
all 327
all 328
all 329
all 330
imp 231 197
+ 154 0
= 333 133
imp 334 95
imp 242 335
imp 336 95
imp 337 95
all 338
imp 339 95
imp 238 340
imp 341 95
imp 332 342
imp 343 95
imp 344 110
imp 255 345
all 346
all 347
all 348
all 349
= 175 297
imp 351 95
all 352
imp 353 95
* 297 0
+ 355 20
= 356 133
imp 357 95
all 358
imp 359 95
imp 360 95
imp 354 361
imp 362 95
= 10 297
imp 364 95
all 365
imp 366 95
+ 355 8
= 368 133
imp 369 95
all 370
imp 371 95
imp 372 95
imp 367 373
imp 374 95
imp 375 110
imp 363 376
all 377
all 378
all 379
all 380
* 174 118
s 382
= 10 383
imp 384 95
all 385
imp 386 95
* 0 383
+ 388 8
= 133 389
imp 390 95
all 391
imp 392 95
imp 393 95
imp 387 394
imp 395 95
* 383 0
+ 397 8
= 398 133
imp 399 95
all 400
imp 401 95
imp 402 95
imp 387 403
imp 404 95
imp 396 405
all 406
all 407
all 408
all 409
* 297 133
s 411
= 175 412
imp 413 95
all 414
imp 415 95
* 0 412
+ 417 20
= 276 418
imp 419 95
all 420
imp 421 95
imp 422 95
imp 416 423
imp 424 95
= 10 412
imp 426 95
all 427
imp 428 95
+ 417 8
= 276 430
imp 431 95
all 432
imp 433 95
imp 434 95
imp 429 435
imp 436 95
imp 437 110
imp 425 438
all 439
all 440
all 441
all 442
all 443
s 57
+ 445 0
* 57 8
s 447
= 446 448
imp 449 95
all 450
imp 451 95
* 0 448
+ 453 57
= 20 454
imp 455 95
all 456
imp 457 95
imp 458 95
imp 452 459
imp 460 95
= 175 1
imp 462 95
all 463
imp 464 95
v n6
* 8 466
s 467
+ 468 0
s 174
* 470 118
s 471
= 469 472
imp 473 95
all 474
imp 475 95
* 0 472
+ 477 467
= 133 478
imp 479 95
all 480
imp 481 95
imp 482 95
imp 476 483
imp 484 95
imp 396 485
imp 465 486
all 487
all 488
= 298 448
imp 490 95
all 491
imp 492 95
+ 453 118
= 20 494
imp 495 95
all 496
imp 497 95
imp 498 95
imp 493 499
imp 500 95
imp 501 95
imp 489 502
imp 503 95
imp 504 95
imp 461 505
imp 506 95
imp 507 95
all 508
imp 509 95
imp 510 95
all 511
imp 512 95
= 0 57
imp 513 514
all 515
all 516
= 234 9
imp 518 95
all 519
imp 520 95
all 521
= 368 20
imp 523 95
all 524
imp 525 95
imp 526 95
imp 367 527
imp 528 95
imp 529 95
all 530
imp 531 95
all 532
all 533
imp 405 396
all 535
all 536
all 537
all 538
imp 396 95
all 540
imp 541 95
all 542
all 543
all 544
s 466
= 175 546
imp 547 95
all 548
imp 549 95
v n7
* 8 551
s 552
+ 553 0
= 554 472
imp 555 95
all 556
imp 557 95
+ 477 552
= 133 559
imp 560 95
all 561
imp 562 95
imp 563 95
imp 558 564
imp 565 95
imp 396 566
imp 550 567
all 568
all 569
s 274
* 571 8
s 572
= 298 573
imp 574 95
all 575
imp 576 95
* 0 573
+ 578 118
= 20 579
imp 580 95
all 581
imp 582 95
imp 583 95
imp 577 584
imp 585 95
imp 586 95
imp 570 587
imp 588 95
imp 589 95
imp 461 590
imp 591 95
imp 592 95
all 593
imp 594 95
imp 595 95
all 596
imp 597 95
= 175 551
imp 599 95
all 600
imp 601 95
v n8
* 8 603
s 604
+ 605 0
= 606 472
imp 607 95
all 608
imp 609 95
+ 477 604
= 133 611
imp 612 95
all 613
imp 614 95
imp 615 95
imp 610 616
imp 617 95
imp 396 618
imp 602 619
all 620
all 621
* 277 8
s 623
= 298 624
imp 625 95
all 626
imp 627 95
* 0 624
+ 629 118
= 20 630
imp 631 95
all 632
imp 633 95
imp 634 95
imp 628 635
imp 636 95
imp 637 95
imp 622 638
imp 639 95
imp 640 95
imp 461 641
imp 642 95
imp 643 95
all 644
imp 645 95
imp 646 95
all 647
imp 648 95
* 0 118
= 8 650
imp 651 95
imp 649 652
imp 653 95
imp 654 95
all 655
imp 656 95
imp 598 657
all 658
all 659
all 660
= 275 624
imp 662 95
all 663
imp 664 95
+ 629 133
= 20 666
imp 667 95
all 668
imp 669 95
imp 670 95
imp 665 671
imp 672 95
imp 673 95
imp 622 674
imp 675 95
imp 676 95
imp 461 677
imp 678 95
imp 679 95
all 680
imp 681 95
imp 682 95
all 683
imp 684 95
imp 649 110
imp 685 686
all 687
all 688
all 689
all 690
= 234 20
imp 692 95
all 693
imp 694 95
= 234 75
imp 696 95
all 697
imp 698 95
imp 264 699
imp 695 700
all 701
all 702
* 118 0
= 704 20
imp 705 95
all 706
imp 707 95
= 704 75
imp 709 95
all 710
imp 711 95
imp 708 712
all 713
all 714
all 715
imp 179 114
all 717
all 718
= 28 75
imp 720 95
all 721
imp 722 95
imp 264 723
all 724
all 725
= 11 118
imp 727 95
all 728
imp 729 95
= 65 20
imp 731 95
all 732
imp 733 95
imp 730 734
imp 264 735
all 736
imp 127 95
imp 737 738
imp 739 95
imp 740 95
imp 264 741
imp 742 95
imp 743 95
all 744
imp 745 95
all 746
all 747
* 8 8
* 8 749
s 750
= 64 751
imp 752 95
all 753
imp 754 95
imp 264 755
all 756
* 243 65
* 154 76
= 758 759
all 760
all 761
all 762
all 763
= 234 133
imp 765 95
all 766
imp 767 95
= 11 133
imp 769 95
all 770
imp 771 95
= 65 276
imp 773 95
all 774
imp 775 95
imp 772 776
imp 264 777
all 778
= 28 118
imp 780 95
all 781
imp 782 95
* 174 276
s 784
* 785 8
* 297 276
s 787
* 788 0
s 789
= 786 790
imp 791 95
all 792
imp 793 95
imp 794 95
all 795
imp 796 95
imp 270 797
imp 783 798
imp 779 799
imp 768 800
all 801
all 802
all 803
all 804
s 76
* 8 806
+ 807 0
* 20 808
s 809
s 75
* 811 806
= 810 812
all 813
all 814
all 815
= 65 118
imp 817 95
all 818
imp 819 95
imp 210 820
imp 264 821
all 822
* 9 133
s 824
* 825 0
* 412 20
s 827
= 826 828
imp 829 95
all 830
imp 831 95
imp 225 832
all 833
imp 834 95
all 835
imp 836 95
imp 823 837
imp 695 838
all 839
all 840
s 355
+ 243 8
* 842 843
+ 20 844
* 0 843
+ 846 20
* 847 297
+ 848 8
= 845 849
all 850
all 851
all 852
all 853
* 412 0
= 855 8
imp 856 95
all 857
imp 858 95
+ 276 8
= 860 418
imp 861 95
all 862
imp 863 95
imp 864 95
imp 416 865
imp 866 95
imp 859 867
imp 425 868
all 869
all 870
all 871
all 872
all 873
= 65 133
imp 875 95
all 876
imp 877 95
imp 730 878
imp 264 879
all 880
= 8 418
imp 882 95
all 883
imp 884 95
imp 885 95
imp 416 886
imp 887 95
= 175 276
imp 889 95
all 890
imp 891 95
* 174 466
s 893
= 10 894
imp 895 95
all 896
imp 897 95
* 0 894
+ 899 8
= 551 900
imp 901 95
all 902
imp 903 95
imp 904 95
imp 898 905
imp 906 95
= 118 900
imp 908 95
all 909
imp 910 95
imp 911 95
imp 898 912
imp 913 95
imp 907 914
imp 892 915
all 916
all 917
imp 918 95
imp 888 919
imp 920 95
imp 921 95
all 922
imp 923 95
imp 730 924
imp 881 925
imp 238 926
all 927
all 928
all 929
all 930
imp 396 772
all 932
all 933
all 934
all 935
= 134 8
imp 937 95
all 938
imp 939 95
* 174 133
s 941
= 10 942
imp 943 95
all 944
imp 945 95
* 0 942
+ 947 8
= 118 948
imp 949 95
all 950
imp 951 95
imp 952 95
imp 946 953
imp 954 95
imp 907 955
imp 892 956
all 957
all 958
imp 959 95
all 960
imp 961 95
imp 940 962
imp 737 963
imp 264 964
all 965
all 966
all 967
all 968
s 282
= 298 970
imp 971 95
all 972
imp 973 95
* 0 970
+ 975 118
= 20 976
imp 977 95
all 978
imp 979 95
imp 980 95
imp 974 981
imp 982 95
= 175 466
imp 984 95
all 985
imp 986 95
* 174 551
s 988
= 10 989
imp 990 95
all 991
imp 992 95
* 0 989
+ 994 8
= 603 995
imp 996 95
all 997
imp 998 95
imp 999 95
imp 993 1000
imp 1001 95
imp 1002 396
imp 987 1003
all 1004
all 1005
imp 1006 95
imp 983 1007
imp 1008 95
imp 1009 95
all 1010
imp 1011 95
imp 1012 95
all 1013
imp 1014 95
all 1015
all 1016
all 1017
all 1018
* 174 603
s 1020
= 10 1021
imp 1022 95
all 1023
imp 1024 95
v n9
* 0 1021
+ 1027 8
= 1026 1028
imp 1029 95
all 1030
imp 1031 95
imp 1032 95
imp 1025 1033
imp 1034 95
imp 1035 907
imp 892 1036
all 1037
all 1038
= 175 118
imp 1040 95
all 1041
imp 1042 95
= 276 948
imp 1044 95
all 1045
imp 1046 95
imp 1047 95
imp 946 1048
imp 1049 95
imp 1050 907
imp 1043 1051
imp 1039 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
imp 987 567
all 1061
all 1062
imp 983 95
imp 1063 1064
imp 1065 95
imp 1066 95
imp 461 1067
imp 1068 95
imp 1069 95
all 1070
imp 1071 95
imp 1072 95
all 1073
imp 1074 95
* 118 276
s 1076
+ 1077 0
= 1078 573
imp 1079 95
all 1080
imp 1081 95
+ 578 1076
= 20 1083
imp 1084 95
all 1085
imp 1086 95
imp 1087 95
imp 1082 1088
imp 1089 95
imp 1090 95
imp 570 1091
imp 1092 95
imp 1093 95
imp 461 1094
imp 1095 95
imp 1096 95
all 1097
imp 1098 95
imp 1099 95
all 1100
imp 1101 95
imp 1075 1102
all 1103
all 1104
all 1105
* 8 1026
s 1107
+ 1108 0
= 1109 472
imp 1110 95
all 1111
imp 1112 95
+ 477 1107
= 133 1114
imp 1115 95
all 1116
imp 1117 95
imp 1118 95
imp 1113 1119
imp 1120 95
imp 396 1121
imp 987 1122
all 1123
all 1124
imp 1125 1064
imp 1126 95
imp 1127 95
imp 461 1128
imp 1129 95
imp 1130 95
all 1131
imp 1132 95
imp 1133 95
all 1134
imp 1135 95
+ 603 466
= 175 1137
imp 1138 95
all 1139
imp 1140 95
imp 1141 1122
all 1142
all 1143
* 276 118
s 1145
+ 1146 0
+ 466 133
s 1148
* 1149 8
s 1150
= 1147 1151
imp 1152 95
all 1153
imp 1154 95
* 0 1151
+ 1156 1145
= 20 1157
imp 1158 95
all 1159
imp 1160 95
imp 1161 95
imp 1155 1162
imp 1163 95
imp 1164 95
imp 1144 1165
imp 1166 95
imp 1167 95
imp 461 1168
imp 1169 95
imp 1170 95
all 1171
imp 1172 95
imp 1173 95
all 1174
imp 1175 95
imp 1136 1176
all 1177
all 1178
imp 1075 1179
all 1180
all 1181
all 1182
imp 1075 264
all 1184
all 1185
imp 264 1186
all 1187
* 8 276
s 1189
+ 1190 0
= 1191 472
imp 1192 95
all 1193
imp 1194 95
+ 477 1189
= 133 1196
imp 1197 95
all 1198
imp 1199 95
imp 1200 95
imp 1195 1201
imp 1202 95
imp 396 1203
imp 465 1204
all 1205
all 1206
imp 461 95
imp 1207 1208
imp 1209 95
imp 1210 95
imp 461 1211
imp 1212 95
imp 1213 95
all 1214
imp 1215 95
imp 1216 95
all 1217
imp 1218 95
all 1219
imp 1075 95
all 1221
imp 1222 95
all 1223
all 1224
imp 230 95
all 1226
imp 1227 95
imp 1228 95
all 1229
imp 1230 95
imp 264 1231
all 1232
all 1233
imp 232 197
imp 695 1228
imp 1236 95
imp 1235 1237
imp 1238 95
imp 1239 95
all 1240
imp 1241 95
all 1242
all 1243
= 0 118
imp 231 1245
+ 704 8
= 1247 133
imp 1248 95
all 1249
imp 1250 95
imp 1251 95
imp 225 1252
imp 1253 95
imp 238 1254
imp 1255 95
imp 1246 1256
imp 1257 95
imp 230 1258
all 1259
all 1260
all 1261
all 1262
= 0 20
imp 232 1264
+ 76 8
= 1266 118
imp 1267 95
all 1268
imp 1269 95
imp 1270 95
imp 270 1271
imp 1272 95
imp 695 1273
imp 1274 95
imp 1265 1275
imp 1276 95
imp 1277 95
all 1278
imp 1279 95
all 1280
all 1281
= 8 118
imp 231 1283
+ 704 20
= 1285 133
imp 1286 95
all 1287
imp 1288 95
imp 1289 95
imp 1043 1290
imp 1291 95
imp 238 1292
imp 1293 95
imp 1284 1294
imp 1295 95
imp 1258 110
imp 1296 1297
all 1298
all 1299
all 1300
all 1301
imp 192 95
imp 1303 210
all 1304
all 1305
= 446 118
imp 1307 95
all 1308
imp 1309 95
= 119 57
imp 1311 95
all 1312
imp 1313 95
imp 1314 197
imp 987 619
all 1316
all 1317
imp 1318 1064
imp 1319 95
imp 1320 95
imp 461 1321
imp 1322 95
imp 1323 95
all 1324
imp 1325 95
imp 1326 95
all 1327
imp 1328 95
* 8 133
= 298 1330
imp 1331 95
all 1332
imp 1333 95
imp 1334 95
imp 730 1335
imp 1336 95
imp 1337 95
imp 1329 1338
imp 1339 95
imp 1340 95
all 1341
imp 1342 95
imp 695 1343
imp 1310 1344
imp 1345 95
imp 1235 1346
imp 1347 95
imp 1348 95
imp 1315 1349
imp 1350 95
imp 1351 1343
imp 695 1352
imp 1310 1353
all 1354
all 1355
all 1356
= 76 8
imp 1358 95
all 1359
imp 1360 95
imp 198 114
imp 1361 1362
all 1363
all 1364
= 175 603
imp 1366 95
all 1367
imp 1368 95
imp 1369 1122
all 1370
all 1371
* 546 8
s 1373
= 275 1374
imp 1375 95
all 1376
imp 1377 95
* 0 1374
+ 1379 133
= 20 1380
imp 1381 95
all 1382
imp 1383 95
imp 1384 95
imp 1378 1385
imp 1386 95
imp 1387 95
imp 1372 1388
imp 1389 95
imp 1390 95
imp 461 1391
imp 1392 95
imp 1393 95
all 1394
imp 1395 95
imp 1396 95
all 1397
imp 1398 95
imp 602 1122
all 1400
all 1401
imp 1402 638
imp 1403 95
imp 1404 95
imp 461 1405
imp 1406 95
imp 1407 95
all 1408
imp 1409 95
imp 1410 95
all 1411
imp 1412 95
imp 1413 1361
imp 1399 1414
imp 138 1415
all 1416
all 1417
all 1418
all 1419
all 1420
= 234 276
imp 1422 95
all 1423
imp 1424 95
imp 1413 114
imp 1399 1426
imp 138 1427
imp 1425 1428
all 1429
all 1430
all 1431
all 1432
all 1433
= 446 276
imp 1435 95
all 1436
imp 1437 95
+ 276 0
= 1439 57
imp 1440 95
all 1441
imp 1442 95
imp 1443 231
= 118 1
imp 1445 231
v n10
* 8 1447
s 1448
+ 1449 0
= 1450 472
imp 1451 95
all 1452
imp 1453 95
+ 477 1448
= 133 1455
imp 1456 95
all 1457
imp 1458 95
imp 1459 95
imp 1454 1460
imp 1461 95
imp 396 1462
imp 1369 1463
all 1464
all 1465
= 298 1374
imp 1467 95
all 1468
imp 1469 95
+ 1379 118
= 20 1471
imp 1472 95
all 1473
imp 1474 95
imp 1475 95
imp 1470 1476
imp 1477 95
imp 1478 95
imp 1466 1479
imp 1480 95
imp 1481 95
imp 461 1482
imp 1483 95
imp 1484 95
all 1485
imp 1486 95
imp 1487 95
all 1488
imp 1489 95
= 11 276
imp 1491 95
all 1492
imp 1493 95
+ 277 0
= 1495 467
imp 1496 95
all 1497
imp 1498 95
imp 1499 95
imp 1494 1500
imp 1501 95
imp 1502 95
imp 1490 1503
imp 1504 95
imp 1505 95
all 1506
imp 1507 95
imp 768 1508
imp 1438 1509
imp 1510 95
imp 1446 1511
imp 1512 95
imp 1513 95
imp 1444 1514
imp 1515 95
= 298 20
imp 1517 95
all 1518
imp 1519 95
= 275 8
imp 1521 95
all 1522
imp 1523 95
imp 1136 1524
imp 1520 1525
imp 1516 1526
imp 768 1527
imp 1438 1528
all 1529
all 1530
all 1531
all 1532
all 1533
imp 772 783
imp 1136 1535
imp 1516 1536
imp 1438 1537
all 1538
all 1539
all 1540
all 1541
all 1542
imp 1438 1527
all 1544
all 1545
all 1546
all 1547
all 1548
imp 1258 230
imp 255 1550
imp 238 1551
all 1552
all 1553
all 1554
all 1555
imp 1258 227
imp 255 1557
all 1558
all 1559
all 1560
all 1561
all 228
imp 1563 95
imp 1239 1564
all 1565
all 1566
all 1567
= 275 118
imp 1569 95
all 1570
imp 1571 95
s 139
+ 1573 0
= 1574 141
imp 1575 95
all 1576
imp 1577 95
imp 114 1578
imp 1572 1579
all 1580
all 1581
all 1582
all 1583
* 20 9
= 298 1585
imp 1586 95
all 1587
imp 1588 95
imp 1239 1589
imp 695 1590
all 1591
all 1592
all 1593
all 335
imp 1595 95
imp 210 1596
imp 1596 210
imp 1598 95
imp 1597 1599
imp 1600 95
imp 255 1601
imp 238 1602
all 1603
all 1604
all 1605
all 1606
imp 1136 772
imp 783 1608
imp 1516 1609
imp 768 1610
imp 1438 1611
all 1612
all 1613
all 1614
all 1615
all 1616
= 11 1
imp 1618 95
all 1619
imp 1620 95
imp 1621 197
all 1622
imp 1351 197
imp 1314 1624
all 1625
all 1626
all 1627
all 1611
all 1629
all 1630
all 1631
all 1632
= 28 57
imp 1634 95
all 1635
imp 1636 95
= 1 1
imp 1637 1638
imp 197 1638
= 446 20
imp 1641 95
all 1642
imp 1643 95
imp 465 567
all 1645
all 1646
imp 1647 502
imp 1648 95
imp 1649 95
imp 461 1650
imp 1651 95
imp 1652 95
all 1653
imp 1654 95
imp 1655 95
all 1656
imp 1657 95
* 8 118
= 175 1659
imp 1660 95
all 1661
imp 1662 95
imp 1663 95
imp 210 1664
imp 1665 95
imp 1666 95
imp 1658 1667
imp 1668 95
imp 1669 95
all 1670
imp 1671 95
imp 264 1672
imp 1644 1673
imp 1674 95
imp 1640 1675
imp 1676 95
imp 1677 95
imp 1639 1678
imp 1679 95
imp 270 1680
all 1681
all 1682
= 446 133
imp 1684 95
all 1685
imp 1686 95
= 134 57
imp 1688 95
all 1689
imp 1690 95
imp 1691 232
= 275 1189
imp 1693 95
all 1694
imp 1695 95
imp 1696 95
imp 772 1697
imp 1698 95
imp 1699 95
imp 1413 1700
imp 1701 95
imp 1702 95
all 1703
imp 1704 95
imp 238 1705
imp 1687 1706
imp 1707 95
imp 233 1708
imp 1709 95
imp 1710 95
imp 1692 1711
imp 1712 95
imp 1334 1713
imp 730 1714
imp 1329 1715
imp 238 1716
imp 1687 1717
all 1718
all 1719
all 1720
all 1721
s 152
+ 1723 0
= 1724 154
imp 1725 95
all 1726
imp 1727 95
imp 114 1728
imp 695 1729
imp 1572 1730
all 1731
all 1732
all 1733
all 1734
imp 1314 232
imp 197 232
= 175 1330
imp 1738 95
all 1739
imp 1740 95
imp 1741 95
imp 210 1742
imp 1743 95
imp 1744 95
imp 649 1745
imp 1746 95
imp 1747 95
all 1748
imp 1749 95
imp 264 1750
imp 1310 1751
imp 1752 95
imp 1737 1753
imp 1754 95
imp 1755 95
imp 1736 1756
imp 1757 95
imp 1075 1758
imp 1310 1759
all 1760
all 1761
all 1762
= 446 8
imp 1764 95
all 1765
imp 1766 95
= 9 1
imp 1768 197
= 234 174
imp 1770 95
all 1771
imp 1772 95
= 11 297
imp 1774 95
all 1775
imp 1776 95
s 297
+ 1778 0
= 1779 1330
imp 1780 95
all 1781
imp 1782 95
imp 1783 95
imp 1777 1784
imp 1785 95
imp 1786 95
imp 1329 1787
imp 1788 95
imp 1789 95
all 1790
imp 1791 95
imp 1773 1792
imp 1310 1793
imp 1794 95
imp 1769 1795
imp 1796 95
imp 1797 95
imp 1315 1798
imp 1799 95
imp 1800 95
all 1801
imp 1802 95
all 1803
imp 1767 1804
all 1805
= 11 57
imp 1807 95
all 1808
imp 1809 95
imp 1810 1638
imp 1638 1638
= 234 1
imp 1813 95
all 1814
imp 1815 95
* 8 20
= 234 1817
imp 1818 95
all 1819
imp 1820 95
imp 1821 95
imp 1621 1822
imp 1823 95
imp 1824 95
imp 513 1825
imp 1826 95
imp 1827 95
all 1828
imp 1829 95
imp 1816 1830
imp 1767 1831
imp 1832 95
imp 1812 1833
imp 1834 95
imp 1835 95
imp 1811 1836
imp 1837 95
all 1838
imp 1637 1680
all 1840
all 1841
imp 1351 95
all 1843
imp 1844 95
all 1845
all 1846
= 1266 1
imp 1848 95
all 1849
imp 1850 95
imp 1851 95
imp 270 1852
imp 1853 95
imp 695 1854
imp 1855 95
imp 1235 1856
imp 1857 95
imp 1858 197
all 1859
all 1860
= 226 1
imp 1862 95
imp 225 1863
imp 1864 95
imp 1865 95
all 1866
imp 1867 95
imp 695 1868
imp 1869 95
imp 1235 1870
imp 1871 95
imp 1872 197
all 1873
all 1874
= 175 57
imp 1876 95
all 1877
imp 1878 95
imp 1879 1204
all 1880
all 1881
* 445 8
s 1883
= 298 1884
imp 1885 95
all 1886
imp 1887 95
* 0 1884
+ 1889 118
= 20 1890
imp 1891 95
all 1892
imp 1893 95
imp 1894 95
imp 1888 1895
imp 1896 95
imp 1897 95
imp 1882 1898
imp 1899 95
imp 1900 95
imp 461 1901
imp 1902 95
imp 1903 95
all 1904
imp 1905 95
imp 1906 95
all 1907
imp 1908 95
all 1909
+ 118 20
= 1911 11
imp 320 1912
imp 319 1913
all 1914
all 1915
all 1916
all 1917
= 199 234
all 1919
* 1 20
+ 1921 0
= 8 1922
imp 110 1923
all 1924
all 1925
all 1926
= 243 65
imp 320 1928
imp 319 1929
all 1930
all 1931
all 1932
all 1933
* 276 133
= 1935 20
= 1145 8
* 133 0
+ 1938 118
* 276 1939
= 1940 1266
imp 1937 1941
imp 1936 1942
all 1943
all 1944
all 1945
all 1946
all 1947
all 1948
+ 466 276
= 1950 20
+ 133 118
= 1952 8
* 466 0
+ 1954 133
* 276 0
+ 1956 118
+ 1955 1957
= 1958 1266
imp 1953 1959
imp 1951 1960
all 1961
all 1962
all 1963
all 1964
all 1965
all 1966
all 1967
imp 1445 232
= 153 276
imp 1970 95
imp 312 1971
imp 1972 95
imp 1973 95
all 1974
imp 1975 95
imp 768 1976
imp 1977 95
imp 1969 1978
imp 1979 95
= 333 20
imp 1981 95
imp 242 1982
imp 1983 95
imp 1984 95
all 1985
imp 1986 95
imp 238 1987
imp 1988 95
imp 332 1989
imp 1990 95
= 243 1
imp 1992 197
= 234 303
imp 1994 95
all 1995
imp 1996 95
= 10 1935
imp 1998 95
all 1999
imp 2000 95
* 303 8
+ 2002 0
= 2003 276
imp 2004 95
imp 2001 2005
imp 2006 95
imp 2007 95
all 2008
imp 2009 95
imp 1997 2010
imp 2011 95
imp 1993 2012
imp 2013 95
imp 1991 2014
imp 1980 2015
imp 238 2016
imp 768 2017
all 2018
all 2019
all 2020
all 2021
all 2022
v n12
= 175 2024
imp 2025 95
all 2026
imp 2027 95
* 8 445
s 2029
+ 2030 0
= 2031 472
imp 2032 95
all 2033
imp 2034 95
+ 477 2029
= 133 2036
imp 2037 95
all 2038
imp 2039 95
imp 2040 95
imp 2035 2041
imp 2042 95
imp 396 2043
imp 2028 2044
all 2045
all 2046
s 603
+ 2048 0
s 1447
* 2050 8
s 2051
= 2049 2052
imp 2053 95
all 2054
imp 2055 95
* 0 2052
+ 2057 603
= 20 2058
imp 2059 95
all 2060
imp 2061 95
imp 2062 95
imp 2056 2063
imp 2064 95
imp 2065 95
imp 2047 2066
imp 2067 95
imp 2068 95
imp 461 2069
imp 2070 95
imp 2071 95
all 2072
imp 2073 95
imp 2074 95
all 2075
imp 2076 95
= 276 1
= 133 1
imp 2078 2079
= 234 466
imp 2081 95
all 2082
imp 2083 95
= 10 551
imp 2085 95
all 2086
imp 2087 95
* 466 276
+ 2089 0
= 2090 1026
imp 2091 95
imp 2088 2092
imp 2093 95
imp 2094 95
all 2095
imp 2096 95
imp 2084 2097
imp 2098 95
imp 2080 2099
imp 2100 95
v n11
= 175 2102
imp 2103 95
all 2104
imp 2105 95
imp 2106 2044
all 2107
all 2108
+ 546 0
s 1026
* 2111 8
s 2112
= 2110 2113
imp 2114 95
all 2115
imp 2116 95
* 0 2113
+ 2118 466
= 20 2119
imp 2120 95
all 2121
imp 2122 95
imp 2123 95
imp 2117 2124
imp 2125 95
imp 2126 95
imp 2109 2127
imp 2128 95
imp 2129 95
imp 461 2130
imp 2131 95
imp 2132 95
all 2133
imp 2134 95
imp 2135 95
all 2136
imp 2137 95
+ 303 0
= 2139 276
imp 2140 95
imp 312 2141
imp 2142 95
imp 2143 95
all 2144
imp 2145 95
imp 768 2146
imp 2147 95
imp 1446 2148
imp 2149 95
+ 2024 2102
= 175 2151
imp 2152 95
all 2153
imp 2154 95
imp 2155 2044
all 2156
all 2157
+ 1447 1026
s 2159
* 2160 8
s 2161
= 275 2162
imp 2163 95
all 2164
imp 2165 95
* 0 2162
+ 2167 133
= 20 2168
imp 2169 95
all 2170
imp 2171 95
imp 2172 95
imp 2166 2173
imp 2174 95
imp 2175 95
imp 2158 2176
imp 2177 95
imp 2178 95
imp 461 2179
imp 2180 95
imp 2181 95
all 2182
imp 2183 95
imp 2184 95
all 2185
imp 2186 95
= 226 1026
imp 2188 95
imp 225 2189
imp 2190 95
imp 2191 95
all 2192
imp 2193 95
imp 695 2194
imp 2195 95
imp 1235 2196
imp 2197 95
imp 2198 320
imp 2187 2199
imp 2150 2200
imp 2138 2201
imp 2101 2202
imp 2077 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
all 2211
all 2212
imp 1369 2044
all 2214
all 2215
= 1495 1374
imp 2217 95
all 2218
imp 2219 95
+ 1379 276
= 20 2221
imp 2222 95
all 2223
imp 2224 95
imp 2225 95
imp 2220 2226
imp 2227 95
imp 2228 95
imp 2216 2229
imp 2230 95
imp 2231 95
imp 461 2232
imp 2233 95
imp 2234 95
all 2235
imp 2236 95
imp 2237 95
all 2238
imp 2239 95
= 244 466
imp 2241 95
imp 242 2242
imp 2243 95
imp 2244 95
all 2245
imp 2246 95
imp 238 2247
imp 2248 95
imp 233 2249
imp 2250 95
= 333 276
imp 2252 95
imp 242 2253
imp 2254 95
imp 2255 95
all 2256
imp 2257 95
imp 238 2258
imp 2259 95
imp 332 2260
imp 2261 95
v n15
+ 2263 2102
= 175 2264
imp 2265 95
all 2266
imp 2267 95
imp 2268 2044
all 2269
all 2270
v n13
+ 2272 1026
s 2273
* 2274 8
s 2275
= 2049 2276
imp 2277 95
all 2278
imp 2279 95
* 0 2276
+ 2281 603
= 20 2282
imp 2283 95
all 2284
imp 2285 95
imp 2286 95
imp 2280 2287
imp 2288 95
imp 2289 95
imp 2271 2290
imp 2291 95
imp 2292 95
imp 461 2293
imp 2294 95
imp 2295 95
all 2296
imp 2297 95
imp 2298 95
all 2299
imp 2300 95
= 2090 2272
imp 2302 95
imp 2088 2303
imp 2304 95
imp 2305 95
all 2306
imp 2307 95
imp 2084 2308
imp 2309 95
imp 2080 2310
imp 2311 95
= 445 1
= 118 133
imp 2313 2314
= 234 445
imp 2316 95
all 2317
imp 2318 95
= 275 445
imp 2320 95
all 2321
imp 2322 95
* 445 0
+ 2324 133
= 2325 276
imp 2326 95
all 2327
imp 2328 95
imp 2329 95
imp 2323 2330
imp 2331 95
imp 2319 2332
imp 2333 95
imp 2315 2334
imp 2335 95
= 1495 2276
imp 2337 95
all 2338
imp 2339 95
+ 2281 276
= 20 2341
imp 2342 95
all 2343
imp 2344 95
imp 2345 95
imp 2340 2346
imp 2347 95
imp 2348 95
imp 2271 2349
imp 2350 95
imp 2351 95
imp 461 2352
imp 2353 95
imp 2354 95
all 2355
imp 2356 95
imp 2357 95
all 2358
imp 2359 95
= 244 2024
imp 2361 95
imp 242 2362
imp 2363 95
imp 2364 95
all 2365
imp 2366 95
imp 238 2367
imp 2368 95
imp 233 2369
imp 2370 95
= 0 8
imp 2313 2372
= 10 445
imp 2374 95
all 2375
imp 2376 95
+ 2324 8
= 2378 20
imp 2379 95
all 2380
imp 2381 95
imp 2382 95
imp 2377 2383
imp 2384 95
imp 2319 2385
imp 2386 95
imp 2373 2387
imp 2388 95
= 118 0
imp 2389 2390
imp 2371 2391
imp 2360 2392
imp 2336 2393
imp 2312 2394
imp 2301 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
= 2049 2113
imp 2404 95
all 2405
imp 2406 95
+ 2118 603
= 20 2408
imp 2409 95
all 2410
imp 2411 95
imp 2412 95
imp 2407 2413
imp 2414 95
imp 2415 95
imp 2109 2416
imp 2417 95
imp 2418 95
imp 461 2419
imp 2420 95
imp 2421 95
all 2422
imp 2423 95
imp 2424 95
all 2425
imp 2426 95
= 1495 2113
imp 2428 95
all 2429
imp 2430 95
+ 2118 276
= 20 2432
imp 2433 95
all 2434
imp 2435 95
imp 2436 95
imp 2431 2437
imp 2438 95
imp 2439 95
imp 2109 2440
imp 2441 95
imp 2442 95
imp 461 2443
imp 2444 95
imp 2445 95
all 2446
imp 2447 95
imp 2448 95
all 2449
imp 2450 95
= 244 603
imp 2452 95
imp 242 2453
imp 2454 95
imp 2455 95
all 2456
imp 2457 95
imp 238 2458
imp 2459 95
imp 233 2460
imp 2461 95
imp 2462 2391
imp 2451 2463
imp 2336 2464
imp 2101 2465
imp 2427 2466
all 2467
all 2468
all 2469
all 2470
all 2471
all 2472
all 2473
imp 2403 2474
imp 2262 2475
imp 2251 2476
imp 2240 2477
all 2478
all 2479
all 2480
all 2481
all 2482
all 2483
imp 2313 514
= 2378 57
imp 2486 95
all 2487
imp 2488 95
imp 2489 95
imp 2377 2490
imp 2491 95
imp 2319 2492
imp 2493 95
imp 2485 2494
imp 2495 95
imp 2496 514
all 2497
imp 232 95
= 446 57
imp 2500 95
all 2501
imp 2502 95
imp 2503 197
= 446 445
imp 2505 95
all 2506
imp 2507 95
imp 987 2044
all 2509
all 2510
imp 2511 1064
imp 2512 95
imp 2513 95
imp 461 2514
imp 2515 95
imp 2516 95
all 2517
imp 2518 95
imp 2519 95
all 2520
imp 2521 95
= 298 2029
imp 2523 95
all 2524
imp 2525 95
imp 2526 95
imp 730 2527
imp 2528 95
imp 2529 95
imp 2522 2530
imp 2531 95
imp 2532 95
all 2533
imp 2534 95
imp 695 2535
imp 2508 2536
imp 2537 95
imp 1235 2538
imp 2539 95
imp 2540 95
imp 2504 2541
imp 2542 95
= 244 276
imp 2544 95
imp 242 2545
imp 2546 95
imp 2547 95
all 2548
imp 2549 95
imp 238 2550
imp 2551 95
imp 233 2552
imp 2553 95
imp 2389 514
imp 2554 2555
imp 2240 2556
all 2557
all 2558
all 2559
imp 2543 2560
imp 2499 2561
all 2562
all 2563
imp 2389 197
imp 2554 2565
imp 2240 2566
all 2567
all 2568
all 2569
all 2570
imp 2571 197
all 2572
= 2090 1
imp 2574 95
imp 2088 2575
imp 2576 95
imp 2577 95
all 2578
imp 2579 95
imp 2084 2580
imp 2581 95
imp 2080 2582
imp 2583 95
imp 2584 2465
imp 2427 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
= 1 0
imp 2593 2594
all 2595
imp 2474 110
all 2597
all 2598
+ 551 0
= 2600 57
imp 2601 95
all 2602
imp 2603 95
+ 466 0
= 2605 57
imp 2606 95
all 2607
imp 2608 95
= 466 1
imp 2078 1445
imp 2610 2611
= 276 57
= 118 57
imp 2613 2614
imp 2610 2615
= 466 57
imp 2078 2614
imp 2617 2618
imp 2613 1445
imp 2617 2620
imp 2621 95
imp 2619 2622
imp 2623 95
imp 2624 95
imp 2616 2625
imp 2626 95
imp 2627 95
imp 2612 2628
imp 2629 95
imp 2079 231
imp 2078 2631
= 133 57
= 20 57
imp 2633 2634
imp 2078 2635
imp 2079 2634
imp 2613 2637
imp 2633 231
imp 2613 2639
imp 2640 95
imp 2638 2641
imp 2642 95
imp 2643 95
imp 2636 2644
imp 2645 95
imp 2646 95
imp 2632 2647
imp 2648 95
imp 2079 232
imp 1445 2650
= 8 57
imp 2633 2652
imp 1445 2653
imp 2079 2652
imp 2614 2655
imp 2633 232
imp 2614 2657
imp 2658 95
imp 2656 2659
imp 2660 95
imp 2661 95
imp 2654 2662
imp 2663 95
imp 2664 95
imp 2651 2665
imp 2666 95
imp 2610 332
imp 2634 514
imp 2610 2669
imp 231 514
imp 2617 2671
imp 2634 197
imp 2617 2673
imp 2674 95
imp 2672 2675
imp 2676 95
imp 2677 95
imp 2670 2678
imp 2679 95
imp 2680 95
imp 2668 2681
imp 2682 95
imp 2683 110
imp 2667 2684
imp 2649 2685
imp 2630 2686
imp 1443 2687
imp 2609 2688
imp 2604 2689
all 2690
all 2691
all 2692
all 2693
all 2694
all 2695
all 2696
= 603 1
= 20 133
imp 2313 2699
= 298 445
imp 2701 95
all 2702
imp 2703 95
+ 2324 118
= 2705 276
imp 2706 95
all 2707
imp 2708 95
imp 2709 95
imp 2704 2710
imp 2711 95
imp 2319 2712
imp 2713 95
imp 2700 2714
imp 2715 95
imp 2313 1283
= 175 445
imp 2718 95
all 2719
imp 2720 95
+ 2324 20
= 2722 133
imp 2723 95
all 2724
imp 2725 95
imp 2726 95
imp 2721 2727
imp 2728 95
imp 2319 2729
imp 2730 95
imp 2717 2731
imp 2732 95
* 551 8
= 0 2734
imp 2079 2735
* 466 20
= 0 2737
imp 1445 2738
imp 2079 95
imp 1445 95
= 0 603
imp 232 2742
imp 231 2743
imp 2741 2744
imp 2740 2745
= 0 551
imp 2652 2747
imp 231 2748
imp 2741 2749
imp 2740 2750
= 0 466
imp 232 2752
imp 2634 2753
imp 2741 2754
imp 2740 2755
= 0 276
imp 2652 2757
imp 2634 2758
imp 2741 2759
imp 2740 2760
imp 2761 95
imp 2756 2762
imp 2763 95
imp 2764 95
imp 2751 2765
imp 2766 95
imp 2767 95
imp 2746 2768
imp 2769 95
imp 2770 95
imp 2739 2771
imp 2772 95
imp 2773 95
imp 2736 2774
imp 2775 95
imp 2759 95
imp 2754 2777
imp 2778 95
imp 2779 95
imp 2749 2780
imp 2781 95
imp 2782 95
imp 2744 2783
imp 2784 95
imp 2776 2785
imp 2733 2786
imp 2716 2787
imp 2698 2788
all 2789
all 2790
all 2791
all 2792
all 2793
all 2794
all 2795
all 2796
all 2797
= 603 551
* 603 20
= 8 2800
imp 2078 2801
* 551 118
= 8 2803
imp 2079 2804
imp 2078 95
= 8 1026
imp 231 2807
imp 1445 2808
imp 2740 2809
imp 2806 2810
= 8 603
imp 2634 2812
imp 1445 2813
imp 2740 2814
imp 2806 2815
= 8 551
imp 231 2817
imp 2614 2818
imp 2740 2819
imp 2806 2820
= 8 466
imp 2634 2822
imp 2614 2823
imp 2740 2824
imp 2806 2825
imp 2826 95
imp 2821 2827
imp 2828 95
imp 2829 95
imp 2816 2830
imp 2831 95
imp 2832 95
imp 2811 2833
imp 2834 95
imp 2835 95
imp 2805 2836
imp 2837 95
imp 2838 95
imp 2802 2839
imp 2840 95
* 603 118
= 0 2842
imp 2079 2843
* 551 20
= 0 2845
imp 2078 2846
= 0 1026
imp 1445 2848
imp 231 2849
imp 2806 2850
imp 2740 2851
imp 2614 2742
imp 231 2853
imp 2806 2854
imp 2740 2855
imp 1445 2747
imp 2634 2857
imp 2806 2858
imp 2740 2859
imp 2614 2752
imp 2634 2861
imp 2806 2862
imp 2740 2863
imp 2864 95
imp 2860 2865
imp 2866 95
imp 2867 95
imp 2856 2868
imp 2869 95
imp 2870 95
imp 2852 2871
imp 2872 95
imp 2873 95
imp 2847 2874
imp 2875 95
imp 2876 95
imp 2844 2877
imp 2878 95
imp 2879 110
imp 2841 2880
imp 1314 2881
imp 1691 2882
imp 2799 2883
all 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
all 2892
all 2893
= 466 276
+ 2111 0
= 2896 2052
imp 2897 95
all 2898
imp 2899 95
+ 2057 1026
= 20 2901
imp 2902 95
all 2903
imp 2904 95
imp 2905 95
imp 2900 2906
imp 2907 95
imp 2908 95
imp 2047 2909
imp 2910 95
imp 2911 95
imp 461 2912
imp 2913 95
imp 2914 95
all 2915
imp 2916 95
imp 2917 95
all 2918
imp 2919 95
imp 2610 2078
= 234 551
imp 2922 95
all 2923
imp 2924 95
= 10 603
imp 2926 95
all 2927
imp 2928 95
* 551 466
+ 2930 0
= 2931 2024
imp 2932 95
imp 2929 2933
imp 2934 95
imp 2935 95
all 2936
imp 2937 95
imp 2925 2938
imp 2939 95
imp 2921 2940
imp 2941 95
imp 2610 2079
* 551 276
+ 2944 0
= 2945 2102
imp 2946 95
imp 2929 2947
imp 2948 95
imp 2949 95
all 2950
imp 2951 95
imp 2925 2952
imp 2953 95
imp 2943 2954
imp 2955 95
imp 2610 1445
* 551 133
+ 2958 0
= 2959 1447
imp 2960 95
imp 2929 2961
imp 2962 95
imp 2963 95
all 2964
imp 2965 95
imp 2925 2966
imp 2967 95
imp 2957 2968
imp 2969 95
= 20 276
imp 2313 2971
= 2705 466
imp 2973 95
all 2974
imp 2975 95
imp 2976 95
imp 2704 2977
imp 2978 95
imp 2319 2979
imp 2980 95
imp 2972 2981
imp 2982 95
= 8 133
imp 2313 2984
= 2722 276
imp 2986 95
all 2987
imp 2988 95
imp 2989 95
imp 2721 2990
imp 2991 95
imp 2319 2992
imp 2993 95
imp 2985 2994
imp 2995 95
imp 2313 1245
= 2378 133
imp 2998 95
all 2999
imp 3000 95
imp 3001 95
imp 2377 3002
imp 3003 95
imp 2319 3004
imp 3005 95
imp 2997 3006
imp 3007 95
v n14
* 3009 8
= 0 3010
imp 2078 3011
* 2272 20
= 0 3013
imp 2079 3014
= 0 2263
imp 232 3016
imp 231 3017
imp 2740 3018
imp 2806 3019
= 0 3009
imp 2652 3021
imp 231 3022
imp 2740 3023
imp 2806 3024
= 0 2272
imp 232 3026
imp 2634 3027
imp 2740 3028
imp 2806 3029
= 0 2024
imp 2652 3031
imp 2634 3032
imp 2740 3033
imp 2806 3034
imp 3035 95
imp 3030 3036
imp 3037 95
imp 3038 95
imp 3025 3039
imp 3040 95
imp 3041 95
imp 3020 3042
imp 3043 95
imp 3044 95
imp 3015 3045
imp 3046 95
imp 3047 95
imp 3012 3048
imp 3049 95
imp 3008 3050
imp 2996 3051
imp 2983 3052
imp 2970 3053
imp 2956 3054
imp 2942 3055
imp 2920 3056
all 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
all 3064
= 2931 2102
imp 3066 95
imp 2929 3067
imp 3068 95
imp 3069 95
all 3070
imp 3071 95
imp 2925 3072
imp 3073 95
imp 2921 3074
imp 3075 95
= 2945 2024
imp 3077 95
imp 2929 3078
imp 3079 95
imp 3080 95
all 3081
imp 3082 95
imp 2925 3083
imp 3084 95
imp 2943 3085
imp 3086 95
= 2959 1026
imp 3088 95
imp 2929 3089
imp 3090 95
imp 3091 95
all 3092
imp 3093 95
imp 2925 3094
imp 3095 95
imp 2957 3096
imp 3097 95
imp 3098 3053
imp 3087 3099
imp 3076 3100
imp 2920 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
imp 3110 110
imp 3065 3111
imp 2895 3112
all 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
= 2931 1447
imp 3122 95
imp 2929 3123
imp 3124 95
imp 3125 95
all 3126
imp 3127 95
imp 2925 3128
imp 3129 95
imp 2921 3130
imp 3131 95
= 2945 1
imp 3133 95
imp 2929 3134
imp 3135 95
imp 3136 95
all 3137
imp 3138 95
imp 2925 3139
imp 3140 95
imp 2943 3141
imp 3142 95
* 2024 8
= 0 3144
imp 2078 3145
* 2102 20
= 0 3147
imp 2079 3148
imp 231 3027
imp 2740 3150
imp 2806 3151
imp 231 3032
imp 2740 3153
imp 2806 3154
= 0 2102
imp 232 3156
imp 2634 3157
imp 2740 3158
imp 2806 3159
= 0 1447
imp 2652 3161
imp 2634 3162
imp 2740 3163
imp 2806 3164
imp 3165 95
imp 3160 3166
imp 3167 95
imp 3168 95
imp 3155 3169
imp 3170 95
imp 3171 95
imp 3152 3172
imp 3173 95
imp 3174 95
imp 3149 3175
imp 3176 95
imp 3177 95
imp 3146 3178
imp 3179 95
imp 3008 3180
imp 2996 3181
imp 2983 3182
imp 3098 3183
imp 3143 3184
imp 3132 3185
imp 2920 3186
all 3187
all 3188
all 3189
all 3190
all 3191
all 3192
all 3193
all 3194
imp 2614 2372
imp 3195 3196
all 3197
all 3198
all 3199
all 3200
all 3201
all 3202
= 2931 2263
imp 3204 95
imp 2929 3205
imp 3206 95
imp 3207 95
all 3208
imp 3209 95
imp 2925 3210
imp 3211 95
imp 2921 3212
imp 3213 95
= 2945 3009
imp 3215 95
imp 2929 3216
imp 3217 95
imp 3218 95
all 3219
imp 3220 95
imp 2925 3221
imp 3222 95
imp 2943 3223
imp 3224 95
= 2959 2024
imp 3226 95
imp 2929 3227
imp 3228 95
imp 3229 95
all 3230
imp 3231 95
imp 2925 3232
imp 3233 95
imp 2957 3234
imp 3235 95
= 0 447
imp 2078 3237
* 57 20
= 0 3239
imp 2079 3240
imp 231 1235
imp 2740 3242
imp 2806 3243
imp 2652 514
imp 231 3245
imp 2740 3246
imp 2806 3247
imp 232 514
imp 2634 3249
imp 2740 3250
imp 2806 3251
imp 2652 197
imp 2634 3253
imp 2740 3254
imp 2806 3255
imp 3256 95
imp 3252 3257
imp 3258 95
imp 3259 95
imp 3248 3260
imp 3261 95
imp 3262 95
imp 3244 3263
imp 3264 95
imp 3265 95
imp 3241 3266
imp 3267 95
imp 3268 95
imp 3238 3269
imp 3270 95
imp 3008 3271
imp 2996 3272
imp 2983 3273
imp 3236 3274
imp 3225 3275
imp 3214 3276
imp 2920 3277
all 3278
all 3279
all 3280
all 3281
all 3282
all 3283
all 3284
all 3285
= 2931 3009
imp 3287 95
imp 2929 3288
imp 3289 95
imp 3290 95
all 3291
imp 3292 95
imp 2925 3293
imp 3294 95
imp 2921 3295
imp 3296 95
= 2945 2272
imp 3298 95
imp 2929 3299
imp 3300 95
imp 3301 95
all 3302
imp 3303 95
imp 2925 3304
imp 3305 95
imp 2943 3306
imp 3307 95
= 2959 2102
imp 3309 95
imp 2929 3310
imp 3311 95
imp 3312 95
all 3313
imp 3314 95
imp 2925 3315
imp 3316 95
imp 2957 3317
imp 3318 95
imp 3319 3274
imp 3308 3320
imp 3297 3321
imp 2920 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
all 3329
all 3330
imp 2970 3274
imp 3308 3332
imp 2942 3333
imp 2920 3334
all 3335
all 3336
all 3337
all 3338
all 3339
all 3340
all 3341
all 3342
imp 3098 3274
imp 2956 3344
imp 3214 3345
imp 2920 3346
all 3347
all 3348
all 3349
all 3350
all 3351
all 3352
all 3353
all 3354
imp 3355 110
imp 3343 3356
imp 3331 3357
imp 3286 3358
all 3359
all 3360
all 3361
all 3362
all 3363
all 3364
all 3365
imp 2956 3332
imp 2942 3367
imp 2920 3368
all 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
all 3376
imp 3087 3344
imp 3076 3378
imp 2920 3379
all 3380
all 3381
all 3382
all 3383
all 3384
all 3385
all 3386
all 3387
imp 3388 110
imp 3377 3389
all 3390
all 3391
all 3392
all 3393
= 2945 1447
imp 3395 95
imp 2929 3396
imp 3397 95
imp 3398 95
all 3399
imp 3400 95
imp 2925 3401
imp 3402 95
imp 2943 3403
imp 3404 95
imp 3405 3344
imp 3132 3406
imp 2920 3407
all 3408
all 3409
all 3410
all 3411
all 3412
all 3413
all 3414
all 3415
imp 3416 197
all 3417
all 3418
imp 3143 3344
imp 3132 3420
imp 2920 3421
all 3422
all 3423
all 3424
all 3425
all 3426
all 3427
all 3428
all 3429
imp 3430 2372
all 3431
all 3432
+ 1883 0
= 3434 20
* 133 445
= 298 3436
imp 3437 95
all 3438
imp 3439 95
= 175 133
imp 3441 95
all 3442
imp 3443 95
imp 3440 3444
imp 3435 3445
all 3446
all 3447
all 3448
all 3449
* 445 20
+ 3451 8
s 3452
+ 3453 0
* 118 445
= 3454 3455
imp 3456 95
all 3457
imp 3458 95
imp 1810 3459
imp 1043 3460
all 3461
all 3462
all 3463
imp 231 2372
= 1247 20
imp 3466 95
all 3467
imp 3468 95
imp 3469 95
imp 225 3470
imp 3471 95
imp 238 3472
imp 3473 95
imp 3465 3474
imp 3475 95
imp 1043 2372
imp 3476 3477
all 3478
all 3479
all 3480
imp 3481 95
imp 3464 3482
imp 3483 95
imp 3484 95
imp 3450 3485
imp 3486 95
imp 3487 95
imp 3433 3488
imp 3489 95
imp 3490 95
imp 3419 3491
imp 3492 95
imp 3493 95
imp 3394 3494
imp 3495 95
imp 3496 95
imp 3366 3497
imp 3498 95
hyp
imp 598 95
all 3501
imp 3502 95
imp 1223 3503
all 3504
imp 513 95
all 3506
imp 3507 95
ind 1223
spec 3506 57 3500
spec 1219 0 3500
mp 1219 3510 3511
intro 3512
mp 3508 3509 3513
s 551
= 175 3515
imp 3516 95
all 3517
imp 3518 95
imp 3519 619
all 3520
all 3521
s 277
* 3523 8
s 3524
= 298 3525
imp 3526 95
all 3527
imp 3528 95
* 0 3525
+ 3530 118
= 20 3531
imp 3532 95
all 3533
imp 3534 95
imp 3535 95
imp 3529 3536
imp 3537 95
imp 3538 95
imp 3522 3539
imp 3540 95
imp 3541 95
imp 461 3542
imp 3543 95
imp 3544 95
all 3545
imp 3546 95
imp 3547 95
all 3548
imp 3549 95
imp 3550 95
all 3551
imp 3552 95
* 0 20
spec 3551 3554 3500
* 118 466
s 3556
+ 3557 0
= 3558 3525
imp 3559 95
all 3560
imp 3561 95
+ 3530 3556
= 20 3563
imp 3564 95
all 3565
imp 3566 95
imp 3567 95
imp 3562 3568
imp 3569 95
imp 3570 95
imp 3522 3571
imp 3572 95
imp 3573 95
imp 461 3574
imp 3575 95
imp 3576 95
all 3577
imp 3578 95
imp 3579 95
all 3580
imp 3581 95
imp 649 3582
imp 550 1122
all 3584
all 3585
* 118 551
s 3587
+ 3588 0
= 3589 573
imp 3590 95
all 3591
imp 3592 95
+ 578 3587
= 20 3594
imp 3595 95
all 3596
imp 3597 95
imp 3598 95
imp 3593 3599
imp 3600 95
imp 3601 95
imp 3586 3602
imp 3603 95
imp 3604 95
imp 461 3605
imp 3606 95
imp 3607 95
all 3608
imp 3609 95
imp 3610 95
all 3611
imp 3612 95
imp 1136 3613
all 3614
spec 1105 20 3500
spec 3615 8 3616
spec 3583 0 3617
mp 1075 3618 3500
mp 1102 3555 3619
intro 3620
mp 3553 3500 3621
intro 3622
gen 3623
mp 1222 3500 3624
intro 3625
dne 3626
intro 3627
gen 3628
mp 3505 3514 3629
gen 3630
mp 1225 3500 3631
= 2090 1447
imp 3633 95
imp 2088 3634
imp 3635 95
imp 3636 95
all 3637
imp 3638 95
imp 2084 3639
imp 3640 95
imp 2080 3641
imp 3642 95
imp 3643 2465
imp 2427 3644
all 3645
all 3646
all 3647
all 3648
all 3649
all 3650
all 3651
imp 3652 320
spec 2598 8 3500
spec 3653 0 3654
imp 2610 197
+ 2734 0
= 3657 2263
imp 3658 95
imp 2929 3659
imp 3660 95
imp 3661 95
all 3662
imp 3663 95
imp 2925 3664
imp 3665 95
imp 3656 3666
imp 3667 95
imp 3668 95
all 3669
v n16
= 226 3671
imp 3672 95
imp 225 3673
imp 3674 95
imp 3675 95
all 3676
imp 3677 95
imp 695 3678
imp 3679 95
imp 1235 3680
imp 3681 95
imp 3682 95
all 3683
imp 3684 95
spec 1243 2272 3500
spec 3685 276 3686
= 133 8
= 551 1
imp 3689 197
= 234 603
imp 3691 95
all 3692
imp 3693 95
= 10 1026
imp 3695 95
all 3696
imp 3697 95
* 603 8
+ 3699 0
= 3700 2263
imp 3701 95
imp 3698 3702
imp 3703 95
imp 3704 95
all 3705
imp 3706 95
imp 3694 3707
imp 3708 95
imp 3690 3709
imp 3710 95
imp 3711 95
all 3712
spec 3685 466 3686
= 276 20
imp 2698 197
= 234 1026
imp 3717 95
all 3718
imp 3719 95
= 10 1447
imp 3721 95
all 3722
imp 3723 95
* 1026 8
+ 3725 0
= 3726 2263
imp 3727 95
imp 3724 3728
imp 3729 95
imp 3730 95
all 3731
imp 3732 95
imp 3720 3733
imp 3734 95
imp 3716 3735
imp 3736 95
imp 3737 95
all 3738
spec 3685 551 3686
= 466 118
= 1026 1
imp 3742 197
= 234 1447
imp 3744 95
all 3745
imp 3746 95
= 10 2102
imp 3748 95
all 3749
imp 3750 95
* 1447 8
+ 3752 0
= 3753 2263
imp 3754 95
imp 3751 3755
imp 3756 95
imp 3757 95
all 3758
imp 3759 95
imp 3747 3760
imp 3761 95
imp 3743 3762
imp 3763 95
imp 3764 95
all 3765
spec 3685 603 3686
= 551 133
= 1447 1
imp 3769 197
= 234 2102
imp 3771 95
all 3772
imp 3773 95
= 10 2024
imp 3775 95
all 3776
imp 3777 95
* 2102 8
+ 3779 0
= 3780 2263
imp 3781 95
imp 3778 3782
imp 3783 95
imp 3784 95
all 3785
imp 3786 95
imp 3774 3787
imp 3788 95
imp 3770 3789
imp 3790 95
imp 3791 95
all 3792
spec 3685 1026 3686
= 603 276
imp 2313 2757
= 2378 466
imp 3797 95
all 3798
imp 3799 95
imp 3800 95
imp 2377 3801
imp 3802 95
imp 2319 3803
imp 3804 95
imp 3796 3805
imp 3806 95
imp 3807 95
all 3808
= 1266 551
imp 3810 95
all 3811
imp 3812 95
imp 3813 95
imp 270 3814
imp 3815 95
imp 695 3816
imp 3817 95
imp 2753 3818
imp 3819 95
imp 3820 95
all 3821
imp 3822 95
spec 1281 133 3500
spec 3823 445 3824
= 1026 466
= 1447 551
= 2102 603
= 2024 1026
= 2272 1447
imp 197 3769
imp 2079 3831
= 1447 57
imp 514 3833
imp 2079 3834
imp 197 3833
imp 2633 3836
imp 514 3769
imp 2633 3838
imp 3839 95
imp 3837 3840
imp 3841 95
imp 3842 95
imp 3835 3843
imp 3844 95
imp 3845 95
imp 3832 3846
imp 3847 95
= 2272 1
imp 231 3849
imp 232 3850
= 2272 57
imp 2634 3852
imp 232 3853
imp 231 3852
imp 2652 3855
imp 2634 3849
imp 2652 3857
imp 3858 95
imp 3856 3859
imp 3860 95
imp 3861 95
imp 3854 3862
imp 3863 95
imp 3864 95
imp 3851 3865
imp 3866 95
imp 1445 332
imp 1445 2669
imp 2614 2671
imp 2614 2673
imp 3871 95
imp 3870 3872
imp 3873 95
imp 3874 95
imp 3869 3875
imp 3876 95
imp 3877 95
imp 3868 3878
imp 3879 95
imp 2079 1969
imp 2614 2652
imp 2079 3882
imp 1445 2652
imp 2633 3884
imp 2614 232
imp 2633 3886
imp 3887 95
imp 3885 3888
imp 3889 95
imp 3890 95
imp 3883 3891
imp 3892 95
imp 3893 95
imp 3881 3894
imp 3895 95
= 3009 1
imp 1445 3897
imp 231 3898
= 3009 57
imp 2614 3900
imp 231 3901
imp 1445 3900
imp 2634 3903
imp 2614 3897
imp 2634 3905
imp 3906 95
imp 3904 3907
imp 3908 95
imp 3909 95
imp 3902 3910
imp 3911 95
imp 3912 95
imp 3899 3913
imp 3914 95
imp 2078 1235
imp 2078 3245
imp 2613 3249
imp 2613 3253
imp 3919 95
imp 3918 3920
imp 3921 95
imp 3922 95
imp 3917 3923
imp 3924 95
imp 3925 95
imp 3916 3926
imp 3927 95
= 3009 0
imp 3928 3929
imp 3915 3930
imp 3896 3931
imp 2649 3932
imp 1691 3933
imp 1443 3934
imp 2609 3935
+ 603 0
= 3937 57
imp 3938 95
all 3939
imp 3940 95
imp 3689 2943
imp 2617 2633
imp 3689 3943
= 551 57
imp 2610 2633
imp 3945 3946
imp 2617 2079
imp 3945 3948
imp 3949 95
imp 3947 3950
imp 3951 95
imp 3952 95
imp 3944 3953
imp 3954 95
imp 3955 95
imp 3942 3956
imp 3957 95
imp 2078 231
imp 2610 3959
imp 2613 2634
imp 2610 3961
imp 2078 2634
imp 2617 3963
imp 2613 231
imp 2617 3965
imp 3966 95
imp 3964 3967
imp 3968 95
imp 3969 95
imp 3962 3970
imp 3971 95
imp 3972 95
imp 3960 3973
imp 3974 95
imp 2078 232
imp 2079 3976
imp 2613 2652
imp 2079 3978
imp 2078 2652
imp 2633 3980
imp 2613 232
imp 2633 3982
imp 3983 95
imp 3981 3984
imp 3985 95
imp 3986 95
imp 3979 3987
imp 3988 95
imp 3989 95
imp 3977 3990
imp 3991 95
imp 3689 332
imp 3689 2669
imp 3945 2671
imp 3945 2673
imp 3996 95
imp 3995 3997
imp 3998 95
imp 3999 95
imp 3994 4000
imp 4001 95
imp 4002 95
imp 3993 4003
imp 4004 95
imp 4005 110
imp 3992 4006
imp 3975 4007
imp 3958 4008
imp 2609 4009
imp 2604 4010
imp 3941 4011
all 4012
all 4013
+ 1026 0
= 4015 57
imp 4016 95
all 4017
imp 4018 95
imp 3689 1445
imp 2698 4020
imp 3945 2614
imp 2698 4022
= 603 57
imp 3689 2614
imp 4024 4025
imp 3945 1445
imp 4024 4027
imp 4028 95
imp 4026 4029
imp 4030 95
imp 4031 95
imp 4023 4032
imp 4033 95
imp 4034 95
imp 4021 4035
imp 4036 95
imp 2610 231
imp 3689 4038
imp 2617 2634
imp 3689 4040
imp 2610 2634
imp 3945 4042
imp 2617 231
imp 3945 4044
imp 4045 95
imp 4043 4046
imp 4047 95
imp 4048 95
imp 4041 4049
imp 4050 95
imp 4051 95
imp 4039 4052
imp 4053 95
imp 2610 232
imp 1445 4055
imp 2617 2652
imp 1445 4057
imp 2610 2652
imp 2614 4059
imp 2617 232
imp 2614 4061
imp 4062 95
imp 4060 4063
imp 4064 95
imp 4065 95
imp 4058 4066
imp 4067 95
imp 4068 95
imp 4056 4069
imp 4070 95
imp 2698 332
imp 2698 2669
imp 4024 2671
imp 4024 2673
imp 4075 95
imp 4074 4076
imp 4077 95
imp 4078 95
imp 4073 4079
imp 4080 95
imp 4081 95
imp 4072 4082
imp 4083 95
imp 4084 110
imp 4071 4085
imp 4054 4086
imp 4037 4087
imp 2604 4088
imp 3941 4089
imp 4019 4090
all 4091
all 4092
all 4093
+ 1447 0
= 4095 57
imp 4096 95
all 4097
imp 4098 95
imp 2698 1445
imp 3742 4100
imp 4024 2614
imp 3742 4102
= 1026 57
imp 2698 2614
imp 4104 4105
imp 4024 1445
imp 4104 4107
imp 4108 95
imp 4106 4109
imp 4110 95
imp 4111 95
imp 4103 4112
imp 4113 95
imp 4114 95
imp 4101 4115
imp 4116 95
imp 2698 2631
imp 2698 2635
imp 4024 2637
imp 4024 2639
imp 4121 95
imp 4120 4122
imp 4123 95
imp 4124 95
imp 4119 4125
imp 4126 95
imp 4127 95
imp 4118 4128
imp 4129 95
imp 3742 332
imp 3742 2669
imp 4104 2671
imp 4104 2673
imp 4134 95
imp 4133 4135
imp 4136 95
imp 4137 95
imp 4132 4138
imp 4139 95
imp 4140 95
imp 4131 4141
imp 4142 95
imp 4143 110
imp 2667 4144
imp 4130 4145
imp 4117 4146
imp 1443 4147
imp 4019 4148
imp 4099 4149
all 4150
all 4151
all 4152
all 4153
+ 2102 0
= 4155 57
imp 4156 95
all 4157
imp 4158 95
imp 3769 2611
imp 3769 2615
imp 3833 2618
imp 3833 2620
imp 4163 95
imp 4162 4164
imp 4165 95
imp 4166 95
imp 4161 4167
imp 4168 95
imp 4169 95
imp 4160 4170
imp 4171 95
imp 3769 332
imp 3769 2669
imp 3833 2671
imp 3833 2673
imp 4176 95
imp 4175 4177
imp 4178 95
imp 4179 95
imp 4174 4180
imp 4181 95
imp 4182 95
imp 4173 4183
imp 4184 95
imp 4185 110
imp 2667 4186
imp 2649 4187
imp 4172 4188
imp 1443 4189
imp 2609 4190
imp 4159 4191
all 4192
all 4193
all 4194
all 4195
all 4196
spec 2696 133 3500
spec 4197 118 4198
spec 4154 20 4199
spec 4094 8 4200
spec 4014 0 4201
spec 2691 2272 4202
spec 3936 1447 4203
= 1495 445
imp 4205 95
all 4206
imp 4207 95
= 2110 9
imp 4209 95
all 4210
imp 4211 95
= 2605 8
imp 4213 95
all 4214
imp 4215 95
imp 4212 4216
spec 718 133 3500
spec 4217 57 4218
+ 2324 276
= 4220 1447
imp 4221 95
all 4222
imp 4223 95
imp 4224 95
imp 4208 4225
= 133 1026
imp 2313 4227
imp 4226 95
imp 2319 4229
imp 4230 95
imp 4228 4231
mp 4230 3500 3500
intro 4233
intro 4234
mp 4232 3500 4235
intro 4236
dne 4237
spec 521 57 3500
mp 2319 4238 4239
mp 4208 3500 3500
intro 4241
intro 4242
mp 4226 4240 4243
intro 4244
dne 4245
mp 4208 4219 4246
mp 1443 4204 4247
= 1495 9
imp 4249 95
all 4250
imp 4251 95
= 1439 8
imp 4253 95
all 4254
imp 4255 95
imp 4252 4256
spec 718 118 3500
spec 4257 57 4258
= 2325 1026
imp 4260 95
all 4261
imp 4262 95
imp 4263 95
imp 2323 4264
= 118 603
imp 2313 4266
imp 4265 95
imp 2319 4268
imp 4269 95
imp 4267 4270
mp 4269 3500 3500
intro 4272
intro 4273
mp 4271 3500 4274
intro 4275
dne 4276
mp 2319 4277 4239
mp 2323 3500 3500
intro 4279
intro 4280
mp 4265 4278 4281
intro 4282
dne 4283
mp 2323 4259 4284
mp 1691 4248 4285
= 275 9
imp 4287 95
all 4288
imp 4289 95
imp 4290 940
spec 718 20 3500
spec 4291 57 4292
= 2705 603
imp 4294 95
all 4295
imp 4296 95
imp 4297 95
imp 2704 4298
= 20 551
imp 2313 4300
imp 4299 95
imp 2319 4302
imp 4303 95
imp 4301 4304
mp 4303 3500 3500
intro 4306
intro 4307
mp 4305 3500 4308
intro 4309
dne 4310
mp 2319 4311 4239
mp 2704 3500 3500
intro 4313
intro 4314
mp 4299 4312 4315
intro 4316
dne 4317
mp 2704 4293 4318
mp 1314 4286 4319
* 57 118
= 8 4321
imp 3742 4322
* 57 133
= 8 4324
imp 2698 4325
imp 3742 95
imp 2698 95
imp 4328 3881
imp 4327 4329
imp 4328 3883
imp 4327 4331
imp 4328 3885
imp 4327 4333
imp 4328 3887
imp 4327 4335
imp 4336 95
imp 4334 4337
imp 4338 95
imp 4339 95
imp 4332 4340
imp 4341 95
imp 4342 95
imp 4330 4343
imp 4344 95
imp 4345 95
imp 4326 4346
imp 4347 95
imp 4348 95
imp 4323 4349
imp 4350 95
imp 4271 95
imp 4232 95
= 276 1447
imp 2313 4354
= 2110 445
imp 4356 95
all 4357
imp 4358 95
+ 2324 466
= 4360 2102
imp 4361 95
all 4362
imp 4363 95
imp 4364 95
imp 4359 4365
imp 4366 95
imp 2319 4367
imp 4368 95
imp 4355 4369
imp 4370 95
= 0 4324
imp 3769 4372
* 57 276
= 0 4374
imp 3742 4375
imp 3769 95
imp 2079 197
imp 2078 4378
imp 4327 4379
imp 4377 4380
imp 2633 514
imp 2078 4382
imp 4327 4383
imp 4377 4384
imp 2079 514
imp 2613 4386
imp 4327 4387
imp 4377 4388
imp 2633 197
imp 2613 4390
imp 4327 4391
imp 4377 4392
imp 4393 95
imp 4389 4394
imp 4395 95
imp 4396 95
imp 4385 4397
imp 4398 95
imp 4399 95
imp 4381 4400
imp 4401 95
imp 4402 95
imp 4376 4403
imp 4404 95
imp 4405 95
imp 4373 4406
imp 4407 95
imp 4391 95
imp 4387 4409
imp 4410 95
imp 4411 95
imp 4383 4412
imp 4413 95
imp 4414 95
imp 4379 4415
imp 4416 95
imp 4408 4417
imp 4353 4418
imp 4371 4419
imp 1638 4420
= 466 2102
imp 2313 4422
+ 3515 0
= 4424 445
imp 4425 95
all 4426
imp 4427 95
+ 2324 551
= 4429 2024
imp 4430 95
all 4431
imp 4432 95
imp 4433 95
imp 4428 4434
imp 4435 95
imp 2319 4436
imp 4437 95
imp 4423 4438
imp 4439 95
= 8 1447
imp 2313 4441
= 2722 2102
imp 4443 95
all 4444
imp 4445 95
imp 4446 95
imp 2721 4447
imp 4448 95
imp 2319 4449
imp 4450 95
imp 4442 4451
imp 4452 95
= 2102 1
imp 4454 3237
* 57 466
= 0 4456
imp 3769 4457
imp 4454 95
imp 2610 1235
imp 4377 4460
imp 4459 4461
imp 2610 3245
imp 4377 4463
imp 4459 4464
imp 2617 3249
imp 4377 4466
imp 4459 4467
imp 2617 3253
imp 4377 4469
imp 4459 4470
imp 4471 95
imp 4468 4472
imp 4473 95
imp 4474 95
imp 4465 4475
imp 4476 95
imp 4477 95
imp 4462 4478
imp 4479 95
imp 4480 95
imp 4458 4481
imp 4482 95
imp 4483 95
imp 4455 4484
imp 4485 95
imp 4469 95
imp 4466 4487
imp 4488 95
imp 4489 95
imp 4463 4490
imp 4491 95
imp 4492 95
imp 4460 4493
imp 4494 95
imp 4486 4495
imp 4453 4496
imp 4440 4497
imp 1638 4498
all 4499
= 20 2024
imp 2313 4501
= 2705 2272
imp 4503 95
all 4504
imp 4505 95
imp 4506 95
imp 2704 4507
imp 4508 95
imp 2319 4509
imp 4510 95
imp 4502 4511
imp 4512 95
= 8 2102
imp 2313 4514
= 2722 2024
imp 4516 95
all 4517
imp 4518 95
imp 4519 95
imp 2721 4520
imp 4521 95
imp 2319 4522
imp 4523 95
imp 4515 4524
imp 4525 95
= 2024 1
imp 4527 3237
imp 4454 3240
imp 4527 95
imp 4459 3242
imp 4530 4531
imp 4459 3246
imp 4530 4533
imp 4459 3250
imp 4530 4535
imp 4459 3254
imp 4530 4537
imp 4538 95
imp 4536 4539
imp 4540 95
imp 4541 95
imp 4534 4542
imp 4543 95
imp 4544 95
imp 4532 4545
imp 4546 95
imp 4547 95
imp 4529 4548
imp 4549 95
imp 4550 95
imp 4528 4551
imp 4552 95
imp 3254 95
imp 3250 4554
imp 4555 95
imp 4556 95
imp 3246 4557
imp 4558 95
imp 4559 95
imp 3242 4560
imp 4561 95
imp 4553 4562
imp 4526 4563
imp 4513 4564
imp 1638 4565
all 4566
all 4567
= 20 2272
imp 2313 4569
= 2705 3009
imp 4571 95
all 4572
imp 4573 95
imp 4574 95
imp 2704 4575
imp 4576 95
imp 2319 4577
imp 4578 95
imp 4570 4579
imp 4580 95
imp 3849 3237
imp 1445 3240
imp 3849 95
imp 2741 3242
imp 4584 4585
imp 2741 3246
imp 4584 4587
imp 2741 3250
imp 4584 4589
imp 2741 3254
imp 4584 4591
imp 4592 95
imp 4590 4593
imp 4594 95
imp 4595 95
imp 4588 4596
imp 4597 95
imp 4598 95
imp 4586 4599
imp 4600 95
imp 4601 95
imp 4583 4602
imp 4603 95
imp 4604 95
imp 4582 4605
imp 4606 95
imp 4607 4562
imp 2733 4608
imp 4581 4609
imp 1638 4610
all 4611
all 4612
all 4613
imp 2079 3237
imp 2740 4585
imp 2740 4587
imp 2740 4589
imp 2740 4591
imp 4619 95
imp 4618 4620
imp 4621 95
imp 4622 95
imp 4617 4623
imp 4624 95
imp 4625 95
imp 4616 4626
imp 4627 95
imp 4628 95
imp 4583 4629
imp 4630 95
imp 4631 95
imp 4615 4632
imp 4633 95
imp 4634 4562
imp 2733 4635
imp 2716 4636
imp 1638 4637
all 4638
all 4639
all 4640
all 4641
imp 4618 2762
imp 4643 95
imp 4644 95
imp 4617 4645
imp 4646 95
imp 4647 95
imp 4616 4648
imp 4649 95
imp 4650 95
imp 4583 4651
imp 4652 95
imp 4653 95
imp 4615 4654
imp 4655 95
imp 3250 2777
imp 4657 95
imp 4658 95
imp 3246 4659
imp 4660 95
imp 4661 95
imp 3242 4662
imp 4663 95
imp 4656 4664
imp 2733 4665
imp 2716 4666
imp 1638 4667
all 4668
all 4669
all 4670
all 4671
all 4672
imp 4617 2765
imp 4674 95
imp 4675 95
imp 4616 4676
imp 4677 95
imp 4678 95
imp 2739 4679
imp 4680 95
imp 4681 95
imp 4615 4682
imp 4683 95
imp 3246 2780
imp 4685 95
imp 4686 95
imp 3242 4687
imp 4688 95
imp 4684 4689
imp 2733 4690
imp 2716 4691
imp 1638 4692
all 4693
all 4694
all 4695
all 4696
all 4697
all 4698
imp 4616 2768
imp 4700 95
imp 4701 95
imp 2739 4702
imp 4703 95
imp 4704 95
imp 2736 4705
imp 4706 95
imp 3242 2783
imp 4708 95
imp 4707 4709
imp 2733 4710
imp 2716 4711
imp 1638 4712
all 4713
all 4714
all 4715
all 4716
all 4717
all 4718
all 4719
spec 2797 1 3500
spec 4720 57 4721
spec 4699 57 4722
spec 4673 1 4723
spec 4642 1026 4724
spec 4614 603 4725
spec 4568 133 4726
spec 4500 118 4727
spec 4421 8 4728
refl 1
law 4730
mp 1638 4729 4731
mp 4353 4732 3500
mp 4352 4733 3500
imp 2313 2822
= 2722 551
imp 4736 95
all 4737
imp 4738 95
imp 4739 95
imp 2721 4740
imp 4741 95
imp 2319 4742
imp 4743 95
imp 4735 4744
imp 4745 95
= 2263 1
imp 4747 2610
= 234 3671
imp 4749 95
all 4750
imp 4751 95
v n17
= 10 4753
imp 4754 95
all 4755
imp 4756 95
* 3671 551
+ 4758 0
v n21
= 4759 4760
imp 4761 95
imp 4757 4762
imp 4763 95
imp 4764 95
all 4765
imp 4766 95
imp 4752 4767
imp 4768 95
imp 4748 4769
imp 4770 95
imp 4747 2698
* 3671 1026
+ 4773 0
v n23
= 4774 4775
imp 4776 95
imp 4757 4777
imp 4778 95
imp 4779 95
all 4780
imp 4781 95
imp 4752 4782
imp 4783 95
imp 4772 4784
imp 4785 95
imp 4747 3742
* 3671 1447
+ 4788 0
v n24
= 4789 4790
imp 4791 95
imp 4757 4792
imp 4793 95
imp 4794 95
all 4795
imp 4796 95
imp 4752 4797
imp 4798 95
imp 4787 4799
imp 4800 95
= 175 4760
imp 4802 95
all 4803
imp 4804 95
imp 4805 2044
all 4806
all 4807
v n18
s 4809
+ 4810 0
v n19
s 4812
* 4813 8
s 4814
= 4811 4815
imp 4816 95
all 4817
imp 4818 95
* 0 4815
+ 4820 4809
= 20 4821
imp 4822 95
all 4823
imp 4824 95
imp 4825 95
imp 4819 4826
imp 4827 95
imp 4828 95
imp 4808 4829
imp 4830 95
imp 4831 95
imp 461 4832
imp 4833 95
imp 4834 95
all 4835
imp 4836 95
imp 4837 95
all 4838
imp 4839 95
v n22
= 175 4841
imp 4842 95
all 4843
imp 4844 95
imp 4845 2044
all 4846
all 4847
+ 4813 0
v n20
s 4850
* 4851 8
s 4852
= 4849 4853
imp 4854 95
all 4855
imp 4856 95
* 0 4853
+ 4858 4812
= 20 4859
imp 4860 95
all 4861
imp 4862 95
imp 4863 95
imp 4857 4864
imp 4865 95
imp 4866 95
imp 4848 4867
imp 4868 95
imp 4869 95
imp 461 4870
imp 4871 95
imp 4872 95
all 4873
imp 4874 95
imp 4875 95
all 4876
imp 4877 95
= 3671 1
imp 4879 3769
= 234 4753
imp 4881 95
all 4882
imp 4883 95
= 10 4809
imp 4885 95
all 4886
imp 4887 95
* 4753 2102
+ 4889 0
v n25
= 4890 4891
imp 4892 95
imp 4888 4893
imp 4894 95
imp 4895 95
all 4896
imp 4897 95
imp 4884 4898
imp 4899 95
imp 4880 4900
imp 4901 95
imp 4879 3742
* 4753 1447
+ 4904 0
= 4905 4790
imp 4906 95
imp 4888 4907
imp 4908 95
imp 4909 95
all 4910
imp 4911 95
imp 4884 4912
imp 4913 95
imp 4903 4914
imp 4915 95
imp 4879 3689
* 4753 603
+ 4918 0
= 4919 4841
imp 4920 95
imp 4888 4921
imp 4922 95
imp 4923 95
all 4924
imp 4925 95
imp 4884 4926
imp 4927 95
imp 4917 4928
imp 4929 95
imp 2313 2747
= 2378 603
imp 4932 95
all 4933
imp 4934 95
imp 4935 95
imp 2377 4936
imp 4937 95
imp 2319 4938
imp 4939 95
imp 4931 4940
imp 4941 95
imp 4942 4408
imp 4353 4943
imp 4371 4944
imp 4930 4945
imp 4916 4946
imp 4902 4947
imp 4878 4948
= 175 4775
imp 4950 95
all 4951
imp 4952 95
imp 4953 2044
all 4954
all 4955
+ 4851 0
s 4760
* 4958 8
s 4959
= 4957 4960
imp 4961 95
all 4962
imp 4963 95
* 0 4960
+ 4965 4850
= 20 4966
imp 4967 95
all 4968
imp 4969 95
imp 4970 95
imp 4964 4971
imp 4972 95
imp 4973 95
imp 4956 4974
imp 4975 95
imp 4976 95
imp 461 4977
imp 4978 95
imp 4979 95
all 4980
imp 4981 95
imp 4982 95
all 4983
imp 4984 95
= 4753 1
imp 4986 4454
= 234 4809
imp 4988 95
all 4989
imp 4990 95
= 10 4812
imp 4992 95
all 4993
imp 4994 95
* 4809 2024
+ 4996 0
v n26
= 4997 4998
imp 4999 95
imp 4995 5000
imp 5001 95
imp 5002 95
all 5003
imp 5004 95
imp 4991 5005
imp 5006 95
imp 4987 5007
imp 5008 95
imp 4986 3769
* 4809 2102
+ 5011 0
= 5012 4891
imp 5013 95
imp 4995 5014
imp 5015 95
imp 5016 95
all 5017
imp 5018 95
imp 4991 5019
imp 5020 95
imp 5010 5021
imp 5022 95
imp 4986 2698
* 4809 1026
+ 5025 0
= 5026 4775
imp 5027 95
imp 4995 5028
imp 5029 95
imp 5030 95
all 5031
imp 5032 95
imp 4991 5033
imp 5034 95
imp 5024 5035
imp 5036 95
imp 2313 2742
= 2378 1026
imp 5039 95
all 5040
imp 5041 95
imp 5042 95
imp 2377 5043
imp 5044 95
imp 2319 5045
imp 5046 95
imp 5038 5047
imp 5048 95
imp 5049 4486
imp 4453 5050
imp 4440 5051
imp 5037 5052
imp 5023 5053
imp 5009 5054
imp 4985 5055
all 5056
= 175 4790
imp 5058 95
all 5059
imp 5060 95
imp 5061 2044
all 5062
all 5063
+ 4958 0
s 4841
* 5066 8
s 5067
= 5065 5068
imp 5069 95
all 5070
imp 5071 95
* 0 5068
+ 5073 4760
= 20 5074
imp 5075 95
all 5076
imp 5077 95
imp 5078 95
imp 5072 5079
imp 5080 95
imp 5081 95
imp 5064 5082
imp 5083 95
imp 5084 95
imp 461 5085
imp 5086 95
imp 5087 95
all 5088
imp 5089 95
imp 5090 95
all 5091
imp 5092 95
= 4809 1
imp 5094 4527
= 234 4812
imp 5096 95
all 5097
imp 5098 95
= 10 4850
imp 5100 95
all 5101
imp 5102 95
* 4812 2272
+ 5104 0
v n27
= 5105 5106
imp 5107 95
imp 5103 5108
imp 5109 95
imp 5110 95
all 5111
imp 5112 95
imp 5099 5113
imp 5114 95
imp 5095 5115
imp 5116 95
imp 5094 4454
* 4812 2024
+ 5119 0
= 5120 4998
imp 5121 95
imp 5103 5122
imp 5123 95
imp 5124 95
all 5125
imp 5126 95
imp 5099 5127
imp 5128 95
imp 5118 5129
imp 5130 95
imp 5094 3742
* 4812 1447
+ 5133 0
= 5134 4790
imp 5135 95
imp 5103 5136
imp 5137 95
imp 5138 95
all 5139
imp 5140 95
imp 5099 5141
imp 5142 95
imp 5132 5143
imp 5144 95
imp 2313 2848
= 2378 1447
imp 5147 95
all 5148
imp 5149 95
imp 5150 95
imp 2377 5151
imp 5152 95
imp 2319 5153
imp 5154 95
imp 5146 5155
imp 5156 95
imp 5157 4553
imp 4526 5158
imp 4513 5159
imp 5145 5160
imp 5131 5161
imp 5117 5162
imp 5093 5163
all 5164
all 5165
= 175 4891
imp 5167 95
all 5168
imp 5169 95
imp 5170 2044
all 5171
all 5172
+ 5066 0
s 4775
* 5175 8
s 5176
= 5174 5177
imp 5178 95
all 5179
imp 5180 95
* 0 5177
+ 5182 4841
= 20 5183
imp 5184 95
all 5185
imp 5186 95
imp 5187 95
imp 5181 5188
imp 5189 95
imp 5190 95
imp 5173 5191
imp 5192 95
imp 5193 95
imp 461 5194
imp 5195 95
imp 5196 95
all 5197
imp 5198 95
imp 5199 95
all 5200
imp 5201 95
= 4812 1
imp 5203 3849
= 234 4850
imp 5205 95
all 5206
imp 5207 95
= 10 4760
imp 5209 95
all 5210
imp 5211 95
* 4850 3009
+ 5213 0
v n28
= 5214 5215
imp 5216 95
imp 5212 5217
imp 5218 95
imp 5219 95
all 5220
imp 5221 95
imp 5208 5222
imp 5223 95
imp 5204 5224
imp 5225 95
imp 5203 4527
* 4850 2272
+ 5228 0
= 5229 5106
imp 5230 95
imp 5212 5231
imp 5232 95
imp 5233 95
all 5234
imp 5235 95
imp 5208 5236
imp 5237 95
imp 5227 5238
imp 5239 95
imp 5203 1445
* 4850 133
+ 5242 0
= 5243 4891
imp 5244 95
imp 5212 5245
imp 5246 95
imp 5247 95
all 5248
imp 5249 95
imp 5208 5250
imp 5251 95
imp 5241 5252
imp 5253 95
= 8 2024
imp 2313 5255
= 2722 2272
imp 5257 95
all 5258
imp 5259 95
imp 5260 95
imp 2721 5261
imp 5262 95
imp 2319 5263
imp 5264 95
imp 5256 5265
imp 5266 95
imp 4527 3240
imp 4530 3242
imp 4584 5269
imp 4530 3246
imp 4584 5271
imp 4530 3250
imp 4584 5273
imp 4530 3254
imp 4584 5275
imp 5276 95
imp 5274 5277
imp 5278 95
imp 5279 95
imp 5272 5280
imp 5281 95
imp 5282 95
imp 5270 5283
imp 5284 95
imp 5285 95
imp 5268 5286
imp 5287 95
imp 5288 95
imp 4582 5289
imp 5290 95
imp 3008 5291
imp 5267 5292
imp 4581 5293
imp 5254 5294
imp 5240 5295
imp 5226 5296
imp 5202 5297
all 5298
all 5299
all 5300
= 175 4998
imp 5302 95
all 5303
imp 5304 95
imp 5305 2044
all 5306
all 5307
+ 5175 0
s 4790
* 5310 8
s 5311
= 5309 5312
imp 5313 95
all 5314
imp 5315 95
* 0 5312
+ 5317 4775
= 20 5318
imp 5319 95
all 5320
imp 5321 95
imp 5322 95
imp 5316 5323
imp 5324 95
imp 5325 95
imp 5308 5326
imp 5327 95
imp 5328 95
imp 461 5329
imp 5330 95
imp 5331 95
all 5332
imp 5333 95
imp 5334 95
all 5335
imp 5336 95
= 4850 1
imp 5338 3897
= 234 4760
imp 5340 95
all 5341
imp 5342 95
= 10 4841
imp 5344 95
all 5345
imp 5346 95
* 4760 2263
+ 5348 0
v n29
= 5349 5350
imp 5351 95
imp 5347 5352
imp 5353 95
imp 5354 95
all 5355
imp 5356 95
imp 5343 5357
imp 5358 95
imp 5339 5359
imp 5360 95
imp 5338 2079
* 4760 276
+ 5363 0
= 5364 5215
imp 5365 95
imp 5347 5366
imp 5367 95
imp 5368 95
all 5369
imp 5370 95
imp 5343 5371
imp 5372 95
imp 5362 5373
imp 5374 95
imp 5338 1445
* 4760 133
+ 5377 0
= 5378 4998
imp 5379 95
imp 5347 5380
imp 5381 95
imp 5382 95
all 5383
imp 5384 95
imp 5343 5385
imp 5386 95
imp 5376 5387
imp 5388 95
= 20 3009
imp 2313 5390
= 2705 2263
imp 5392 95
all 5393
imp 5394 95
imp 5395 95
imp 2704 5396
imp 5397 95
imp 2319 5398
imp 5399 95
imp 5391 5400
imp 5401 95
imp 3897 3237
imp 3897 95
imp 5404 3243
imp 5404 3247
imp 5404 3251
imp 5404 3255
imp 5408 95
imp 5407 5409
imp 5410 95
imp 5411 95
imp 5406 5412
imp 5413 95
imp 5414 95
imp 5405 5415
imp 5416 95
imp 5417 95
imp 3241 5418
imp 5419 95
imp 5420 95
imp 5403 5421
imp 5422 95
imp 3008 5423
imp 2996 5424
imp 5402 5425
imp 5389 5426
imp 5375 5427
imp 5361 5428
imp 5337 5429
all 5430
all 5431
all 5432
all 5433
= 175 5106
imp 5435 95
all 5436
imp 5437 95
imp 5438 2044
all 5439
all 5440
+ 5310 0
s 4891
* 5443 8
s 5444
= 5442 5445
imp 5446 95
all 5447
imp 5448 95
* 0 5445
+ 5450 4790
= 20 5451
imp 5452 95
all 5453
imp 5454 95
imp 5455 95
imp 5449 5456
imp 5457 95
imp 5458 95
imp 5441 5459
imp 5460 95
imp 5461 95
imp 461 5462
imp 5463 95
imp 5464 95
all 5465
imp 5466 95
imp 5467 95
all 5468
imp 5469 95
= 4760 1
imp 5471 2078
= 234 4841
imp 5473 95
all 5474
imp 5475 95
= 10 4775
imp 5477 95
all 5478
imp 5479 95
* 4841 466
+ 5481 0
v n30
= 5482 5483
imp 5484 95
imp 5480 5485
imp 5486 95
imp 5487 95
all 5488
imp 5489 95
imp 5476 5490
imp 5491 95
imp 5472 5492
imp 5493 95
imp 5471 2079
* 4841 276
+ 5496 0
= 5497 5350
imp 5498 95
imp 5480 5499
imp 5500 95
imp 5501 95
all 5502
imp 5503 95
imp 5476 5504
imp 5505 95
imp 5495 5506
imp 5507 95
imp 5471 1445
* 4841 133
+ 5510 0
= 5511 5106
imp 5512 95
imp 5480 5513
imp 5514 95
imp 5515 95
all 5516
imp 5517 95
imp 5476 5518
imp 5519 95
imp 5509 5520
imp 5521 95
imp 5522 3274
imp 5508 5523
imp 5494 5524
imp 5470 5525
all 5526
all 5527
all 5528
all 5529
all 5530
= 175 5215
imp 5532 95
all 5533
imp 5534 95
imp 5535 2044
all 5536
all 5537
s 4998
* 5539 8
s 5540
= 2896 5541
imp 5542 95
all 5543
imp 5544 95
* 0 5541
+ 5546 1026
= 20 5547
imp 5548 95
all 5549
imp 5550 95
imp 5551 95
imp 5545 5552
imp 5553 95
imp 5554 95
imp 5538 5555
imp 5556 95
imp 5557 95
imp 461 5558
imp 5559 95
imp 5560 95
all 5561
imp 5562 95
imp 5563 95
all 5564
imp 5565 95
v n31
= 2931 5567
imp 5568 95
imp 2929 5569
imp 5570 95
imp 5571 95
all 5572
imp 5573 95
imp 2925 5574
imp 5575 95
imp 2921 5576
imp 5577 95
= 2945 5483
imp 5579 95
imp 2929 5580
imp 5581 95
imp 5582 95
all 5583
imp 5584 95
imp 2925 5585
imp 5586 95
imp 2943 5587
imp 5588 95
= 2959 5215
imp 5590 95
imp 2929 5591
imp 5592 95
imp 5593 95
all 5594
imp 5595 95
imp 2925 5596
imp 5597 95
imp 2957 5598
imp 5599 95
imp 5600 3274
imp 5589 5601
imp 5578 5602
imp 5566 5603
all 5604
all 5605
all 5606
all 5607
all 5608
all 5609
v n32
= 2931 5611
imp 5612 95
imp 2929 5613
imp 5614 95
imp 5615 95
all 5616
imp 5617 95
imp 2925 5618
imp 5619 95
imp 2921 5620
imp 5621 95
= 2945 5567
imp 5623 95
imp 2929 5624
imp 5625 95
imp 5626 95
all 5627
imp 5628 95
imp 2925 5629
imp 5630 95
imp 2943 5631
imp 5632 95
= 2959 5350
imp 5634 95
imp 2929 5635
imp 5636 95
imp 5637 95
all 5638
imp 5639 95
imp 2925 5640
imp 5641 95
imp 2957 5642
imp 5643 95
imp 5644 3274
imp 5633 5645
imp 5622 5646
imp 2920 5647
all 5648
all 5649
all 5650
all 5651
all 5652
all 5653
all 5654
spec 5655 3671 3500
spec 5610 2263 5656
spec 5531 1026 5657
spec 5434 603 5658
spec 5301 466 5659
spec 5166 133 5660
spec 5057 118 5661
spec 4949 8 5662
mp 4840 5663 3500
mp 4801 5664 3500
mp 4786 5665 3500
mp 4771 5666 3500
mp 4353 5667 3500
mp 4352 5668 3500
mp 4746 5669 3500
mp 4351 4734 5670
mp 3896 4320 5671
imp 2698 3240
= 0 4321
imp 3689 5674
imp 3689 95
imp 5676 3868
imp 4328 5677
imp 5676 3869
imp 4328 5679
imp 5676 3870
imp 4328 5681
imp 5676 3871
imp 4328 5683
imp 5684 95
imp 5682 5685
imp 5686 95
imp 5687 95
imp 5680 5688
imp 5689 95
imp 5690 95
imp 5678 5691
imp 5692 95
imp 5693 95
imp 5675 5694
imp 5695 95
imp 5696 95
imp 5673 5697
imp 5698 95
imp 4305 95
imp 3742 5674
imp 2698 4372
imp 1445 197
imp 2079 5703
imp 4328 5704
imp 4327 5705
imp 2614 514
imp 2079 5707
imp 4328 5708
imp 4327 5709
imp 1445 514
imp 2633 5711
imp 4328 5712
imp 4327 5713
imp 2614 197
imp 2633 5715
imp 4328 5716
imp 4327 5717
imp 5718 95
imp 5714 5719
imp 5720 95
imp 5721 95
imp 5710 5722
imp 5723 95
imp 5724 95
imp 5706 5725
imp 5726 95
imp 5727 95
imp 5702 5728
imp 5729 95
imp 5730 95
imp 5701 5731
imp 5732 95
imp 5716 95
imp 5712 5734
imp 5735 95
imp 5736 95
imp 5708 5737
imp 5738 95
imp 5739 95
imp 5704 5740
imp 5741 95
imp 5733 5742
imp 4352 5743
imp 4353 5744
imp 1638 5745
imp 2313 2807
= 2722 1447
imp 5748 95
all 5749
imp 5750 95
imp 5751 95
imp 2721 5752
imp 5753 95
imp 2319 5754
imp 5755 95
imp 5747 5756
imp 5757 95
imp 3769 3237
imp 4327 3916
imp 4377 5760
imp 4327 3917
imp 4377 5762
imp 4327 3918
imp 4377 5764
imp 4327 3919
imp 4377 5766
imp 5767 95
imp 5765 5768
imp 5769 95
imp 5770 95
imp 5763 5771
imp 5772 95
imp 5773 95
imp 5761 5774
imp 5775 95
imp 5776 95
imp 4376 5777
imp 5778 95
imp 5779 95
imp 5759 5780
imp 5781 95
imp 5782 3928
imp 5758 5783
imp 4371 5784
imp 1638 5785
all 5786
= 20 2102
imp 2313 5788
= 2705 2024
imp 5790 95
all 5791
imp 5792 95
imp 5793 95
imp 2704 5794
imp 5795 95
imp 2319 5796
imp 5797 95
imp 5789 5798
imp 5799 95
imp 3769 3240
imp 4377 3242
imp 4459 5802
imp 4377 3246
imp 4459 5804
imp 4377 3250
imp 4459 5806
imp 4377 3254
imp 4459 5808
imp 5809 95
imp 5807 5810
imp 5811 95
imp 5812 95
imp 5805 5813
imp 5814 95
imp 5815 95
imp 5803 5816
imp 5817 95
imp 5818 95
imp 5801 5819
imp 5820 95
imp 5821 95
imp 4455 5822
imp 5823 95
imp 5824 4562
imp 4453 5825
imp 5800 5826
imp 1638 5827
all 5828
all 5829
imp 4530 4585
imp 4530 4587
imp 4530 4589
imp 4530 4591
imp 5834 95
imp 5833 5835
imp 5836 95
imp 5837 95
imp 5832 5838
imp 5839 95
imp 5840 95
imp 5831 5841
imp 5842 95
imp 5843 95
imp 4583 5844
imp 5845 95
imp 5846 95
imp 4528 5847
imp 5848 95
imp 5849 4562
imp 2733 5850
imp 4513 5851
imp 1638 5852
all 5853
all 5854
all 5855
spec 4642 603 4724
spec 5856 551 5857
spec 5830 118 5858
spec 5787 20 5859
spec 5746 0 5860
mp 1638 5861 4731
mp 4352 5862 3500
mp 5700 5863 3500
imp 4747 2078
* 3671 466
+ 5866 0
= 5867 4850
imp 5868 95
imp 4757 5869
imp 5870 95
imp 5871 95
all 5872
imp 5873 95
imp 4752 5874
imp 5875 95
imp 5865 5876
imp 5877 95
imp 4747 3689
* 3671 603
+ 5880 0
= 5881 4841
imp 5882 95
imp 4757 5883
imp 5884 95
imp 5885 95
all 5886
imp 5887 95
imp 4752 5888
imp 5889 95
imp 5879 5890
imp 5891 95
imp 4879 2698
* 4753 1026
+ 5894 0
= 5895 4775
imp 5896 95
imp 4888 5897
imp 5898 95
imp 5899 95
all 5900
imp 5901 95
imp 4884 5902
imp 5903 95
imp 5893 5904
imp 5905 95
imp 4879 2610
* 4753 551
+ 5908 0
= 5909 4760
imp 5910 95
imp 4888 5911
imp 5912 95
imp 5913 95
all 5914
imp 5915 95
imp 4884 5916
imp 5917 95
imp 5907 5918
imp 5919 95
imp 2313 2752
= 2378 551
imp 5922 95
all 5923
imp 5924 95
imp 5925 95
imp 2377 5926
imp 5927 95
imp 2319 5928
imp 5929 95
imp 5921 5930
imp 5931 95
imp 5932 5733
imp 4352 5933
imp 4353 5934
imp 5920 5935
imp 5906 5936
imp 4916 5937
imp 4878 5938
imp 4986 3742
* 4809 1447
+ 5941 0
= 5942 4790
imp 5943 95
imp 4995 5944
imp 5945 95
imp 5946 95
all 5947
imp 5948 95
imp 4991 5949
imp 5950 95
imp 5940 5951
imp 5952 95
imp 4986 3689
* 4809 603
+ 5955 0
= 5956 4841
imp 5957 95
imp 4995 5958
imp 5959 95
imp 5960 95
all 5961
imp 5962 95
imp 4991 5963
imp 5964 95
imp 5954 5965
imp 5966 95
imp 4942 5782
imp 5758 5968
imp 4371 5969
imp 5967 5970
imp 5953 5971
imp 5023 5972
imp 4985 5973
all 5974
imp 5094 3769
* 4812 2102
+ 5977 0
= 5978 4891
imp 5979 95
imp 5103 5980
imp 5981 95
imp 5982 95
all 5983
imp 5984 95
imp 5099 5985
imp 5986 95
imp 5976 5987
imp 5988 95
imp 5094 2698
* 4812 1026
+ 5991 0
= 5992 4775
imp 5993 95
imp 5103 5994
imp 5995 95
imp 5996 95
all 5997
imp 5998 95
imp 5099 5999
imp 6000 95
imp 5990 6001
imp 6002 95
imp 5049 5824
imp 4453 6004
imp 5800 6005
imp 6003 6006
imp 5989 6007
imp 5131 6008
imp 5093 6009
all 6010
all 6011
imp 5203 4454
* 4850 2024
+ 6014 0
= 6015 4998
imp 6016 95
imp 5212 6017
imp 6018 95
imp 6019 95
all 6020
imp 6021 95
imp 5208 6022
imp 6023 95
imp 6013 6024
imp 6025 95
= 5243 4790
imp 6027 95
imp 5212 6028
imp 6029 95
imp 6030 95
all 6031
imp 6032 95
imp 5208 6033
imp 6034 95
imp 5241 6035
imp 6036 95
imp 3008 4553
imp 4526 6038
imp 4513 6039
imp 6037 6040
imp 6026 6041
imp 5240 6042
imp 5202 6043
all 6044
all 6045
all 6046
imp 5338 3849
* 4760 3009
+ 6049 0
= 6050 5215
imp 6051 95
imp 5347 6052
imp 6053 95
imp 6054 95
all 6055
imp 6056 95
imp 5343 6057
imp 6058 95
imp 6048 6059
imp 6060 95
= 5364 5106
imp 6062 95
imp 5347 6063
imp 6064 95
imp 6065 95
all 6066
imp 6067 95
imp 5343 6068
imp 6069 95
imp 5362 6070
imp 6071 95
= 5378 4891
imp 6073 95
imp 5347 6074
imp 6075 95
imp 6076 95
all 6077
imp 6078 95
imp 5343 6079
imp 6080 95
imp 5376 6081
imp 6082 95
imp 4584 3243
imp 4584 3247
imp 4584 3251
imp 4584 3255
imp 6087 95
imp 6086 6088
imp 6089 95
imp 6090 95
imp 6085 6091
imp 6092 95
imp 6093 95
imp 6084 6094
imp 6095 95
imp 6096 95
imp 3241 6097
imp 6098 95
imp 6099 95
imp 4582 6100
imp 6101 95
imp 3008 6102
imp 2996 6103
imp 4581 6104
imp 6083 6105
imp 6072 6106
imp 6061 6107
imp 5337 6108
all 6109
all 6110
all 6111
all 6112
= 5482 5350
imp 6114 95
imp 5480 6115
imp 6116 95
imp 6117 95
all 6118
imp 6119 95
imp 5476 6120
imp 6121 95
imp 5472 6122
imp 6123 95
= 5497 5215
imp 6125 95
imp 5480 6126
imp 6127 95
imp 6128 95
all 6129
imp 6130 95
imp 5476 6131
imp 6132 95
imp 5495 6133
imp 6134 95
= 5511 4998
imp 6136 95
imp 5480 6137
imp 6138 95
imp 6139 95
all 6140
imp 6141 95
imp 5476 6142
imp 6143 95
imp 5509 6144
imp 6145 95
imp 6146 3274
imp 6135 6147
imp 6124 6148
imp 5470 6149
all 6150
all 6151
all 6152
all 6153
all 6154
= 2931 5483
imp 6156 95
imp 2929 6157
imp 6158 95
imp 6159 95
all 6160
imp 6161 95
imp 2925 6162
imp 6163 95
imp 2921 6164
imp 6165 95
= 2945 5350
imp 6167 95
imp 2929 6168
imp 6169 95
imp 6170 95
all 6171
imp 6172 95
imp 2925 6173
imp 6174 95
imp 2943 6175
imp 6176 95
= 2959 5106
imp 6178 95
imp 2929 6179
imp 6180 95
imp 6181 95
all 6182
imp 6183 95
imp 2925 6184
imp 6185 95
imp 2957 6186
imp 6187 95
imp 6188 3274
imp 6177 6189
imp 6166 6190
imp 5566 6191
all 6192
all 6193
all 6194
all 6195
all 6196
all 6197
imp 2920 5603
all 6199
all 6200
all 6201
all 6202
all 6203
all 6204
all 6205
spec 6206 3671 3500
spec 6198 2263 6207
spec 6155 603 6208
spec 6113 551 6209
spec 6047 276 6210
spec 6012 118 6211
spec 5975 20 6212
spec 5939 0 6213
mp 4840 6214 3500
mp 4786 6215 3500
mp 5892 6216 3500
mp 5878 6217 3500
mp 4352 6218 3500
mp 5700 6219 3500
mp 3807 6220 3500
mp 5699 5864 6221
mp 3880 5672 6222
= 2272 3239
imp 2610 6224
= 2272 447
imp 3689 6226
imp 2610 95
imp 5676 3851
imp 6228 6229
imp 5676 3854
imp 6228 6231
imp 5676 3856
imp 6228 6233
imp 5676 3858
imp 6228 6235
imp 6236 95
imp 6234 6237
imp 6238 95
imp 6239 95
imp 6232 6240
imp 6241 95
imp 6242 95
imp 6230 6243
imp 6244 95
imp 6245 95
imp 6227 6246
imp 6247 95
imp 6248 95
imp 6225 6249
imp 6250 95
imp 231 5703
imp 4328 6252
imp 5676 6253
imp 231 5707
imp 4328 6255
imp 5676 6256
imp 2634 5711
imp 4328 6258
imp 5676 6259
imp 2634 5715
imp 4328 6261
imp 5676 6262
imp 6263 95
imp 6260 6264
imp 6265 95
imp 6266 95
imp 6257 6267
imp 6268 95
imp 6269 95
imp 6254 6270
imp 6271 95
imp 6272 95
imp 5673 6273
imp 6274 95
imp 6275 95
imp 5675 6276
imp 6277 95
imp 6261 95
imp 6258 6279
imp 6280 95
imp 6281 95
imp 6255 6282
imp 6283 95
imp 6284 95
imp 6252 6285
imp 6286 95
imp 6278 6287
imp 4352 6288
imp 5700 6289
imp 1638 6290
imp 2698 3237
imp 1445 1235
imp 4327 6293
imp 4328 6294
imp 1445 3245
imp 4327 6296
imp 4328 6297
imp 2614 3249
imp 4327 6299
imp 4328 6300
imp 2614 3253
imp 4327 6302
imp 4328 6303
imp 6304 95
imp 6301 6305
imp 6306 95
imp 6307 95
imp 6298 6308
imp 6309 95
imp 6310 95
imp 6295 6311
imp 6312 95
imp 6313 95
imp 5701 6314
imp 6315 95
imp 6316 95
imp 6292 6317
imp 6318 95
imp 6302 95
imp 6299 6320
imp 6321 95
imp 6322 95
imp 6296 6323
imp 6324 95
imp 6325 95
imp 6293 6326
imp 6327 95
imp 6319 6328
imp 5758 6329
imp 4352 6330
imp 1638 6331
all 6332
= 20 1026
imp 2313 6334
= 2705 1447
imp 6336 95
all 6337
imp 6338 95
imp 6339 95
imp 2704 6340
imp 6341 95
imp 2319 6342
imp 6343 95
imp 6335 6344
imp 6345 95
imp 3742 3237
imp 4327 5802
imp 4327 5804
imp 4327 5806
imp 4327 5808
imp 6351 95
imp 6350 6352
imp 6353 95
imp 6354 95
imp 6349 6355
imp 6356 95
imp 6357 95
imp 6348 6358
imp 6359 95
imp 6360 95
imp 5801 6361
imp 6362 95
imp 6363 95
imp 6347 6364
imp 6365 95
imp 6366 4562
imp 4453 6367
imp 6346 6368
imp 1638 6369
all 6370
all 6371
= 20 1447
imp 2313 6373
= 2705 2102
imp 6375 95
all 6376
imp 6377 95
imp 6378 95
imp 2704 6379
imp 6380 95
imp 2319 6381
imp 6382 95
imp 6374 6383
imp 6384 95
imp 4377 4585
imp 4377 4587
imp 4377 4589
imp 4377 4591
imp 6389 95
imp 6388 6390
imp 6391 95
imp 6392 95
imp 6387 6393
imp 6394 95
imp 6395 95
imp 6386 6396
imp 6397 95
imp 6398 95
imp 4583 6399
imp 6400 95
imp 6401 95
imp 5759 6402
imp 6403 95
imp 6404 4562
imp 2733 6405
imp 6385 6406
imp 1638 6407
all 6408
all 6409
all 6410
spec 4642 466 4724
spec 6411 551 6412
spec 6372 8 6413
spec 6333 20 6414
spec 6291 2272 6415
mp 1638 6416 4731
mp 4746 6417 3500
mp 5700 6418 3500
= 2272 3009
imp 2313 6420
s 3009
+ 6422 0
= 6423 445
imp 6424 95
all 6425
imp 6426 95
+ 2324 3009
= 6428 2263
imp 6429 95
all 6430
imp 6431 95
imp 6432 95
imp 6427 6433
imp 6434 95
imp 2319 6435
imp 6436 95
imp 6421 6437
imp 6438 95
imp 4747 3897
* 3671 2263
+ 6441 0
= 6442 4812
imp 6443 95
imp 4757 6444
imp 6445 95
imp 6446 95
all 6447
imp 6448 95
imp 4752 6449
imp 6450 95
imp 6440 6451
imp 6452 95
imp 4879 4747
* 4753 3671
+ 6455 0
= 6456 4850
imp 6457 95
imp 4888 6458
imp 6459 95
imp 6460 95
all 6461
imp 6462 95
imp 4884 6463
imp 6464 95
imp 6454 6465
imp 6466 95
imp 2313 3016
= 2378 3671
imp 6469 95
all 6470
imp 6471 95
imp 6472 95
imp 2377 6473
imp 6474 95
imp 2319 6475
imp 6476 95
imp 6468 6477
imp 6478 95
imp 6479 6278
imp 4352 6480
imp 5700 6481
imp 6467 6482
imp 5906 6483
imp 4930 6484
imp 4878 6485
imp 4986 4879
* 4809 4753
+ 6488 0
= 6489 4760
imp 6490 95
imp 4995 6491
imp 6492 95
imp 6493 95
all 6494
imp 6495 95
imp 4991 6496
imp 6497 95
imp 6487 6498
imp 6499 95
= 0 3671
imp 2313 6501
= 2378 4753
imp 6503 95
all 6504
imp 6505 95
imp 6506 95
imp 2377 6507
imp 6508 95
imp 2319 6509
imp 6510 95
imp 6502 6511
imp 6512 95
imp 6513 6319
imp 5758 6514
imp 4352 6515
imp 6500 6516
imp 5953 6517
imp 5037 6518
imp 4985 6519
all 6520
imp 5094 4986
* 4812 4809
+ 6523 0
= 6524 4841
imp 6525 95
imp 5103 6526
imp 6527 95
imp 6528 95
all 6529
imp 6530 95
imp 5099 6531
imp 6532 95
imp 6522 6533
imp 6534 95
= 0 4753
imp 2313 6536
= 2378 4809
imp 6538 95
all 6539
imp 6540 95
imp 6541 95
imp 2377 6542
imp 6543 95
imp 2319 6544
imp 6545 95
imp 6537 6546
imp 6547 95
imp 6548 6366
imp 4453 6549
imp 6346 6550
imp 6535 6551
imp 5989 6552
imp 5145 6553
imp 5093 6554
all 6555
all 6556
imp 5203 3769
* 4850 2102
+ 6559 0
= 6560 4891
imp 6561 95
imp 5212 6562
imp 6563 95
imp 6564 95
all 6565
imp 6566 95
imp 5208 6567
imp 6568 95
imp 6558 6569
imp 6570 95
= 5243 4775
imp 6572 95
imp 5212 6573
imp 6574 95
imp 6575 95
all 6576
imp 6577 95
imp 5208 6578
imp 6579 95
imp 5241 6580
imp 6581 95
imp 4377 4531
imp 4377 4533
imp 4377 4535
imp 4377 4537
imp 6586 95
imp 6585 6587
imp 6588 95
imp 6589 95
imp 6584 6590
imp 6591 95
imp 6592 95
imp 6583 6593
imp 6594 95
imp 6595 95
imp 4529 6596
imp 6597 95
imp 6598 95
imp 5759 6599
imp 6600 95
imp 3008 6601
imp 4526 6602
imp 6385 6603
imp 6582 6604
imp 6026 6605
imp 6571 6606
imp 5202 6607
all 6608
all 6609
all 6610
imp 5338 4454
* 4760 2024
+ 6613 0
= 6614 4998
imp 6615 95
imp 5347 6616
imp 6617 95
imp 6618 95
all 6619
imp 6620 95
imp 5343 6621
imp 6622 95
imp 6612 6623
imp 6624 95
= 5378 4790
imp 6626 95
imp 5347 6627
imp 6628 95
imp 6629 95
all 6630
imp 6631 95
imp 5343 6632
imp 6633 95
imp 5376 6634
imp 6635 95
imp 4459 3243
imp 4459 3247
imp 4459 3251
imp 4459 3255
imp 6640 95
imp 6639 6641
imp 6642 95
imp 6643 95
imp 6638 6644
imp 6645 95
imp 6646 95
imp 6637 6647
imp 6648 95
imp 6649 95
imp 3241 6650
imp 6651 95
imp 6652 95
imp 4455 6653
imp 6654 95
imp 3008 6655
imp 2996 6656
imp 5800 6657
imp 6636 6658
imp 6072 6659
imp 6625 6660
imp 5337 6661
all 6662
all 6663
all 6664
all 6665
= 5482 5106
imp 6667 95
imp 5480 6668
imp 6669 95
imp 6670 95
all 6671
imp 6672 95
imp 5476 6673
imp 6674 95
imp 5472 6675
imp 6676 95
= 5511 4891
imp 6678 95
imp 5480 6679
imp 6680 95
imp 6681 95
all 6682
imp 6683 95
imp 5476 6684
imp 6685 95
imp 5509 6686
imp 6687 95
imp 6688 3274
imp 6135 6689
imp 6677 6690
imp 5470 6691
all 6692
all 6693
all 6694
all 6695
all 6696
= 2931 5215
imp 6698 95
imp 2929 6699
imp 6700 95
imp 6701 95
all 6702
imp 6703 95
imp 2925 6704
imp 6705 95
imp 2921 6706
imp 6707 95
= 2959 4998
imp 6709 95
imp 2929 6710
imp 6711 95
imp 6712 95
all 6713
imp 6714 95
imp 2925 6715
imp 6716 95
imp 2957 6717
imp 6718 95
imp 6719 3274
imp 6177 6720
imp 6708 6721
imp 5566 6722
all 6723
all 6724
all 6725
all 6726
all 6727
all 6728
= 2931 5350
imp 6730 95
imp 2929 6731
imp 6732 95
imp 6733 95
all 6734
imp 6735 95
imp 2925 6736
imp 6737 95
imp 2921 6738
imp 6739 95
imp 5589 6189
imp 6740 6741
imp 2920 6742
all 6743
all 6744
all 6745
all 6746
all 6747
all 6748
all 6749
spec 6750 3671 3500
spec 6729 2263 6751
spec 6697 466 6752
spec 6666 551 6753
spec 6611 3009 6754
spec 6557 8 6755
spec 6521 20 6756
spec 6486 2272 6757
mp 4840 6758 3500
mp 4771 6759 3500
mp 5892 6760 3500
mp 6453 6761 3500
mp 4746 6762 3500
mp 5700 6763 3500
mp 6439 6764 3500
mp 6251 6419 6765
mp 3867 6223 6766
= 1447 61
imp 3742 6768
= 1447 4324
imp 2078 6770
imp 2806 3832
imp 4327 6772
imp 2806 3835
imp 4327 6774
imp 2806 3837
imp 4327 6776
imp 2806 3839
imp 4327 6778
imp 6779 95
imp 6777 6780
imp 6781 95
imp 6782 95
imp 6775 6783
imp 6784 95
imp 6785 95
imp 6773 6786
imp 6787 95
imp 6788 95
imp 6771 6789
imp 6790 95
imp 6791 95
imp 6769 6792
imp 6793 95
imp 2610 4375
imp 6228 3916
imp 4377 6796
imp 6228 3917
imp 4377 6798
imp 6228 3918
imp 4377 6800
imp 6228 3919
imp 4377 6802
imp 6803 95
imp 6801 6804
imp 6805 95
imp 6806 95
imp 6799 6807
imp 6808 95
imp 6809 95
imp 6797 6810
imp 6811 95
imp 6812 95
imp 6795 6813
imp 6814 95
imp 6815 95
imp 5759 6816
imp 6817 95
imp 6818 3928
imp 4746 6819
imp 4371 6820
imp 1638 6821
imp 2313 2817
= 2722 603
imp 6824 95
all 6825
imp 6826 95
imp 6827 95
imp 2721 6828
imp 6829 95
imp 2319 6830
imp 6831 95
imp 6823 6832
imp 6833 95
imp 3689 4457
imp 5676 4460
imp 4459 6836
imp 5676 4463
imp 4459 6838
imp 5676 4466
imp 4459 6840
imp 5676 4469
imp 4459 6842
imp 6843 95
imp 6841 6844
imp 6845 95
imp 6846 95
imp 6839 6847
imp 6848 95
imp 6849 95
imp 6837 6850
imp 6851 95
imp 6852 95
imp 6835 6853
imp 6854 95
imp 6855 95
imp 4455 6856
imp 6857 95
imp 6858 4495
imp 6834 6859
imp 4440 6860
imp 1638 6861
all 6862
imp 2313 2812
= 2722 1026
imp 6865 95
all 6866
imp 6867 95
imp 6868 95
imp 2721 6869
imp 6870 95
imp 2319 6871
imp 6872 95
imp 6864 6873
imp 6874 95
imp 4328 3242
imp 4530 6876
imp 4328 3246
imp 4530 6878
imp 4328 3250
imp 4530 6880
imp 4328 3254
imp 4530 6882
imp 6883 95
imp 6881 6884
imp 6885 95
imp 6886 95
imp 6879 6887
imp 6888 95
imp 6889 95
imp 6877 6890
imp 6891 95
imp 6892 95
imp 5673 6893
imp 6894 95
imp 6895 95
imp 4528 6896
imp 6897 95
imp 6898 4562
imp 6875 6899
imp 4513 6900
imp 1638 6901
all 6902
all 6903
spec 4614 276 4725
spec 6904 133 6905
spec 6863 0 6906
spec 6822 1447 6907
mp 1638 6908 4731
mp 4353 6909 3500
mp 3807 6910 3500
= 1447 2102
imp 2313 6912
s 2102
+ 6914 0
= 6915 445
imp 6916 95
all 6917
imp 6918 95
+ 2324 2102
= 6920 2024
imp 6921 95
all 6922
imp 6923 95
imp 6924 95
imp 6919 6925
imp 6926 95
imp 2319 6927
imp 6928 95
imp 6913 6929
imp 6930 95
imp 4747 4454
* 3671 2024
+ 6933 0
= 6934 4809
imp 6935 95
imp 4757 6936
imp 6937 95
imp 6938 95
all 6939
imp 6940 95
imp 4752 6941
imp 6942 95
imp 6932 6943
imp 6944 95
imp 4879 4527
* 4753 2272
+ 6947 0
= 6948 4812
imp 6949 95
imp 4888 6950
imp 6951 95
imp 6952 95
all 6953
imp 6954 95
imp 4884 6955
imp 6956 95
imp 6946 6957
imp 6958 95
imp 2313 3031
= 2378 2272
imp 6961 95
all 6962
imp 6963 95
imp 6964 95
imp 2377 6965
imp 6966 95
imp 2319 6967
imp 6968 95
imp 6960 6969
imp 6970 95
imp 6971 6818
imp 4746 6972
imp 4371 6973
imp 6959 6974
imp 5920 6975
imp 4902 6976
imp 4878 6977
imp 4986 3849
* 4809 3009
+ 6980 0
= 6981 4850
imp 6982 95
imp 4995 6983
imp 6984 95
imp 6985 95
all 6986
imp 6987 95
imp 4991 6988
imp 6989 95
imp 6979 6990
imp 6991 95
imp 2313 3026
= 2378 3009
imp 6994 95
all 6995
imp 6996 95
imp 6997 95
imp 2377 6998
imp 6999 95
imp 2319 7000
imp 7001 95
imp 6993 7002
imp 7003 95
imp 7004 6858
imp 6834 7005
imp 4440 7006
imp 6992 7007
imp 5967 7008
imp 5009 7009
imp 4985 7010
all 7011
imp 5094 3897
* 4812 2263
+ 7014 0
= 7015 4760
imp 7016 95
imp 5103 7017
imp 7018 95
imp 7019 95
all 7020
imp 7021 95
imp 5099 7022
imp 7023 95
imp 7013 7024
imp 7025 95
imp 2313 3021
= 2378 2263
imp 7028 95
all 7029
imp 7030 95
imp 7031 95
imp 2377 7032
imp 7033 95
imp 2319 7034
imp 7035 95
imp 7027 7036
imp 7037 95
imp 7038 6898
imp 6875 7039
imp 4513 7040
imp 7026 7041
imp 6003 7042
imp 5117 7043
imp 5093 7044
all 7045
all 7046
imp 5203 3742
* 4850 1447
+ 7049 0
= 7050 4790
imp 7051 95
imp 5212 7052
imp 7053 95
imp 7054 95
all 7055
imp 7056 95
imp 5208 7057
imp 7058 95
imp 7048 7059
imp 7060 95
= 5243 4841
imp 7062 95
imp 5212 7063
imp 7064 95
imp 7065 95
all 7066
imp 7067 95
imp 5208 7068
imp 7069 95
imp 5241 7070
imp 7071 95
imp 3742 3240
imp 4327 3242
imp 4584 7074
imp 4327 3246
imp 4584 7076
imp 4327 3250
imp 4584 7078
imp 4327 3254
imp 4584 7080
imp 7081 95
imp 7079 7082
imp 7083 95
imp 7084 95
imp 7077 7085
imp 7086 95
imp 7087 95
imp 7075 7088
imp 7089 95
imp 7090 95
imp 7073 7091
imp 7092 95
imp 7093 95
imp 4582 7094
imp 7095 95
imp 3008 7096
imp 5758 7097
imp 4581 7098
imp 7072 7099
imp 7061 7100
imp 5226 7101
imp 5202 7102
all 7103
all 7104
all 7105
= 5364 4891
imp 7107 95
imp 5347 7108
imp 7109 95
imp 7110 95
all 7111
imp 7112 95
imp 5343 7113
imp 7114 95
imp 5362 7115
imp 7116 95
= 5378 4775
imp 7118 95
imp 5347 7119
imp 7120 95
imp 7121 95
all 7122
imp 7123 95
imp 5343 7124
imp 7125 95
imp 5376 7126
imp 7127 95
imp 7128 5426
imp 7117 7129
imp 5361 7130
imp 5337 7131
all 7132
all 7133
all 7134
all 7135
= 5497 4998
imp 7137 95
imp 5480 7138
imp 7139 95
imp 7140 95
all 7141
imp 7142 95
imp 5476 7143
imp 7144 95
imp 5495 7145
imp 7146 95
= 5511 4790
imp 7148 95
imp 5480 7149
imp 7150 95
imp 7151 95
all 7152
imp 7153 95
imp 5476 7154
imp 7155 95
imp 5509 7156
imp 7157 95
imp 7158 3274
imp 7147 7159
imp 5494 7160
imp 5470 7161
all 7162
all 7163
all 7164
all 7165
all 7166
= 2945 5106
imp 7168 95
imp 2929 7169
imp 7170 95
imp 7171 95
all 7172
imp 7173 95
imp 2925 7174
imp 7175 95
imp 2943 7176
imp 7177 95
= 2959 4891
imp 7179 95
imp 2929 7180
imp 7181 95
imp 7182 95
all 7183
imp 7184 95
imp 2925 7185
imp 7186 95
imp 2957 7187
imp 7188 95
imp 7189 3274
imp 7178 7190
imp 5578 7191
imp 5566 7192
all 7193
all 7194
all 7195
all 7196
all 7197
all 7198
= 2945 5215
imp 7200 95
imp 2929 7201
imp 7202 95
imp 7203 95
all 7204
imp 7205 95
imp 2925 7206
imp 7207 95
imp 2943 7208
imp 7209 95
imp 7210 6720
imp 5622 7211
imp 2920 7212
all 7213
all 7214
all 7215
all 7216
all 7217
all 7218
all 7219
spec 7220 3671 3500
spec 7199 2263 7221
spec 7167 1026 7222
spec 7136 276 7223
spec 7106 2102 7224
spec 7047 133 7225
spec 7012 0 7226
spec 6978 1447 7227
mp 4840 7228 3500
mp 4801 7229 3500
mp 5878 7230 3500
imp 197 4527
* 8 2272
+ 7233 0
= 7234 4812
imp 7235 95
imp 270 7236
imp 7237 95
imp 7238 95
all 7239
imp 7240 95
imp 264 7241
imp 7242 95
imp 7232 7243
imp 7244 95
s 2263
+ 7246 0
= 7247 4815
imp 7248 95
all 7249
imp 7250 95
+ 4820 2263
= 20 7252
imp 7253 95
all 7254
imp 7255 95
imp 7256 95
imp 7251 7257
imp 7258 95
imp 7259 95
imp 4808 7260
imp 7261 95
imp 7262 95
imp 461 7263
imp 7264 95
imp 7265 95
all 7266
imp 7267 95
imp 7268 95
all 7269
imp 7270 95
s 3671
+ 7272 0
= 7273 4853
imp 7274 95
all 7275
imp 7276 95
+ 4858 3671
= 20 7278
imp 7279 95
all 7280
imp 7281 95
imp 7282 95
imp 7277 7283
imp 7284 95
imp 7285 95
imp 4848 7286
imp 7287 95
imp 7288 95
imp 461 7289
imp 7290 95
imp 7291 95
all 7292
imp 7293 95
imp 7294 95
all 7295
imp 7296 95
= 298 4853
imp 7298 95
all 7299
imp 7300 95
+ 4858 118
= 20 7302
imp 7303 95
all 7304
imp 7305 95
imp 7306 95
imp 7301 7307
imp 7308 95
imp 7309 95
imp 4848 7310
imp 7311 95
imp 7312 95
imp 461 7313
imp 7314 95
imp 7315 95
all 7316
imp 7317 95
imp 7318 95
all 7319
imp 7320 95
= 2272 0
imp 7321 7322
imp 7297 7323
= 275 4960
imp 7325 95
all 7326
imp 7327 95
+ 4965 133
= 20 7329
imp 7330 95
all 7331
imp 7332 95
imp 7333 95
imp 7328 7334
imp 7335 95
imp 7336 95
imp 4956 7337
imp 7338 95
imp 7339 95
imp 461 7340
imp 7341 95
imp 7342 95
all 7343
imp 7344 95
imp 7345 95
all 7346
imp 7347 95
= 298 4960
imp 7349 95
all 7350
imp 7351 95
+ 4965 118
= 20 7353
imp 7354 95
all 7355
imp 7356 95
imp 7357 95
imp 7352 7358
imp 7359 95
imp 7360 95
imp 4956 7361
imp 7362 95
imp 7363 95
imp 461 7364
imp 7365 95
imp 7366 95
all 7367
imp 7368 95
imp 7369 95
all 7370
imp 7371 95
imp 7372 110
imp 7348 7373
all 7374
imp 602 2044
all 7376
all 7377
imp 7378 674
imp 7379 95
imp 7380 95
imp 461 7381
imp 7382 95
imp 7383 95
all 7384
imp 7385 95
imp 7386 95
all 7387
imp 7388 95
imp 7378 638
imp 7390 95
imp 7391 95
imp 461 7392
imp 7393 95
imp 7394 95
all 7395
imp 7396 95
imp 7397 95
all 7398
imp 7399 95
imp 7400 110
imp 7389 7401
all 7402
all 7403
spec 690 445 3500
spec 7404 3671 7405
spec 7375 2024 7406
spec 7324 2263 7407
mp 7271 7408 3500
mp 4840 7409 3500
subst 7245 2024 2263 7410 3500
mp 6945 7231 7411
mp 4353 7412 3500
mp 3807 7413 3500
mp 6931 7414 3500
mp 6794 6911 7415
mp 3848 6767 7416
mp 3830 3500 7417
intro 7418
gen 7419
mp 3809 3825 7420
intro 7421
dne 7422
mp 3829 3500 7423
intro 7424
gen 7425
mp 3809 3825 7426
intro 7427
dne 7428
mp 3828 3500 7429
intro 7430
gen 7431
mp 3809 3825 7432
intro 7433
dne 7434
mp 3827 3500 7435
intro 7436
gen 7437
mp 3809 3825 7438
intro 7439
dne 7440
mp 3826 3500 7441
intro 7442
gen 7443
mp 3809 3825 7444
intro 7445
dne 7446
mp 3795 3500 7447
intro 7448
gen 7449
mp 3793 3794 7450
intro 7451
dne 7452
mp 3768 3500 7453
intro 7454
gen 7455
mp 3766 3767 7456
intro 7457
dne 7458
mp 3741 3500 7459
intro 7460
gen 7461
mp 3739 3740 7462
intro 7463
dne 7464
mp 3715 3500 7465
intro 7466
gen 7467
mp 3713 3714 7468
intro 7469
dne 7470
mp 3688 3500 7471
intro 7472
gen 7473
mp 3670 3687 7474
intro 7475
dne 7476
intro 7477
intro 7478
intro 7479
intro 7480
intro 7481
intro 7482
gen 7483
gen 7484
gen 7485
gen 7486
gen 7487
gen 7488
gen 7489
mp 2474 3655 7490
intro 7491
intro 7492
intro 7493
intro 7494
gen 7495
gen 7496
gen 7497
gen 7498
gen 7499
gen 7500
gen 7501
mp 3366 3500 7502
= 57 57
= 2931 2272
imp 7505 95
imp 2929 7506
imp 7507 95
imp 7508 95
all 7509
imp 7510 95
imp 2925 7511
imp 7512 95
imp 2921 7513
imp 7514 95
imp 3087 3320
imp 7515 7516
imp 2920 7517
all 7518
all 7519
all 7520
all 7521
all 7522
all 7523
all 7524
all 7525
imp 3308 3344
imp 2942 7527
imp 2920 7528
all 7529
all 7530
all 7531
all 7532
all 7533
all 7534
all 7535
all 7536
imp 7537 320
imp 7526 7538
imp 7504 7539
imp 3297 3333
imp 2920 7541
all 7542
all 7543
all 7544
all 7545
all 7546
all 7547
all 7548
all 7549
imp 3225 3344
imp 7515 7551
imp 2920 7552
all 7553
all 7554
all 7555
all 7556
all 7557
all 7558
all 7559
all 7560
imp 7561 110
imp 7550 7562
imp 7504 7563
all 7564
imp 3214 3367
imp 2920 7566
all 7567
all 7568
all 7569
all 7570
all 7571
all 7572
all 7573
all 7574
= 2945 2263
imp 7576 95
imp 2929 7577
imp 7578 95
imp 7579 95
all 7580
imp 7581 95
imp 2925 7582
imp 7583 95
imp 2943 7584
imp 7585 95
imp 7586 3344
imp 3076 7587
imp 2920 7588
all 7589
all 7590
all 7591
all 7592
all 7593
all 7594
all 7595
all 7596
imp 7597 110
imp 7575 7598
imp 7504 7599
all 7600
all 7601
imp 7504 3390
all 7603
all 7604
all 7605
imp 3252 3036
imp 7607 95
imp 7608 95
imp 3248 7609
imp 7610 95
imp 7611 95
imp 3244 7612
imp 7613 95
imp 7614 95
imp 3241 7615
imp 7616 95
imp 7617 95
imp 3238 7618
imp 7619 95
imp 3008 7620
imp 2996 7621
imp 2983 7622
imp 2970 7623
imp 2956 7624
imp 2942 7625
imp 2920 7626
all 7627
all 7628
all 7629
all 7630
all 7631
all 7632
all 7633
all 7634
imp 3098 7623
imp 3087 7636
imp 3076 7637
imp 2920 7638
all 7639
all 7640
all 7641
all 7642
all 7643
all 7644
all 7645
all 7646
imp 7647 110
imp 7635 7648
imp 7504 7649
all 7650
all 7651
all 7652
all 7653
= 57 276
imp 3248 3039
imp 7656 95
imp 7657 95
imp 3244 7658
imp 7659 95
imp 7660 95
imp 3015 7661
imp 7662 95
imp 7663 95
imp 3238 7664
imp 7665 95
imp 3008 7666
imp 2996 7667
imp 2983 7668
imp 2970 7669
imp 2956 7670
imp 2942 7671
imp 2920 7672
all 7673
all 7674
all 7675
all 7676
all 7677
all 7678
all 7679
all 7680
imp 3098 7669
imp 3087 7682
imp 3076 7683
imp 2920 7684
all 7685
all 7686
all 7687
all 7688
all 7689
all 7690
all 7691
all 7692
imp 7693 110
imp 7681 7694
imp 7655 7695
all 7696
all 7697
all 7698
all 7699
all 7700
imp 3244 3042
imp 7702 95
imp 7703 95
imp 3015 7704
imp 7705 95
imp 7706 95
imp 3012 7707
imp 7708 95
imp 3008 7709
imp 2996 7710
imp 2983 7711
imp 2970 7712
imp 2956 7713
imp 2942 7714
imp 2920 7715
all 7716
all 7717
all 7718
all 7719
all 7720
all 7721
all 7722
all 7723
imp 3098 7712
imp 3087 7725
imp 3076 7726
imp 2920 7727
all 7728
all 7729
all 7730
all 7731
all 7732
all 7733
all 7734
all 7735
imp 7736 110
imp 7724 7737
imp 2895 7738
all 7739
all 7740
all 7741
all 7742
all 7743
all 7744
spec 3120 1 3500
spec 7745 57 7746
spec 7701 57 7747
spec 7654 1 7748
spec 7606 118 7749
spec 7602 20 7750
spec 7565 8 7751
spec 7540 0 7752
refl 57
law 7754
mp 7504 7753 7755
mp 3377 7756 3500
mp 3388 7757 3500
intro 7758
intro 7759
gen 7760
gen 7761
gen 7762
gen 7763
mp 3394 3500 7764
spec 2572 0 3500
= 314 551
imp 7767 95
imp 312 7768
imp 7769 95
imp 7770 95
all 7771
imp 7772 95
imp 768 7773
imp 7774 95
imp 5703 7775
imp 7776 95
imp 7777 95
all 7778
= 226 603
imp 7780 95
imp 225 7781
imp 7782 95
imp 7783 95
all 7784
imp 7785 95
imp 695 7786
imp 7787 95
imp 1235 7788
imp 7789 95
imp 7790 95
all 7791
imp 7792 95
spec 1243 276 3500
spec 7793 20 7794
imp 2389 95
all 7796
spec 1281 0 3500
spec 1280 445 7798
imp 197 2634
imp 514 7800
imp 514 231
imp 514 7802
imp 7803 95
imp 7801 7804
imp 514 2634
imp 197 7806
imp 7805 95
imp 7808 95
imp 7807 7809
imp 197 231
imp 197 7811
imp 7810 95
imp 7813 95
imp 7812 7814
= 20 61
imp 232 7816
imp 2499 7812
imp 2499 7818
imp 2499 7807
imp 2499 7820
imp 2499 7801
imp 2499 7822
imp 2499 7803
imp 2499 7824
imp 7825 95
imp 7823 7826
imp 7827 95
imp 7828 95
imp 7821 7829
imp 7830 95
imp 7831 95
imp 7819 7832
imp 7833 95
imp 7834 95
imp 7817 7835
imp 7836 95
imp 7837 95
imp 7817 7838
imp 7839 95
= 8 20
imp 2313 7841
= 2722 118
imp 7843 95
all 7844
imp 7845 95
imp 7846 95
imp 2721 7847
imp 7848 95
imp 2319 7849
imp 7850 95
imp 7842 7851
imp 7852 95
imp 231 3237
imp 231 95
imp 232 1235
imp 7855 7856
imp 7855 7857
imp 232 3245
imp 7855 7859
imp 7855 7860
imp 2652 3249
imp 7855 7862
imp 7855 7863
imp 2652 3253
imp 7855 7865
imp 7855 7866
imp 7867 95
imp 7864 7868
imp 7869 95
imp 7870 95
imp 7861 7871
imp 7872 95
imp 7873 95
imp 7858 7874
imp 7875 95
imp 7876 95
imp 7854 7877
imp 7878 95
imp 7879 95
imp 7854 7880
imp 7881 95
imp 7865 95
imp 7862 7883
imp 7884 95
imp 7885 95
imp 7859 7886
imp 7887 95
imp 7888 95
imp 7856 7889
imp 7890 95
imp 7882 7891
imp 7853 7892
imp 7853 7893
imp 1638 7894
= 20 118
imp 2313 7896
= 2705 133
imp 7898 95
all 7899
imp 7900 95
imp 7901 95
imp 2704 7902
imp 7903 95
imp 2319 7904
imp 7905 95
imp 7897 7906
imp 7907 95
imp 1445 3237
imp 2741 4585
imp 2741 4587
imp 2741 4589
imp 2741 4591
imp 7913 95
imp 7912 7914
imp 7915 95
imp 7916 95
imp 7911 7917
imp 7918 95
imp 7919 95
imp 7910 7920
imp 7921 95
imp 7922 95
imp 4583 7923
imp 7924 95
imp 7925 95
imp 7909 7926
imp 7927 95
imp 7928 4562
imp 2733 7929
imp 7908 7930
imp 1638 7931
all 7932
imp 2740 3243
imp 2740 3247
imp 2740 3251
imp 2740 3255
imp 7937 95
imp 7936 7938
imp 7939 95
imp 7940 95
imp 7935 7941
imp 7942 95
imp 7943 95
imp 7934 7944
imp 7945 95
imp 7946 95
imp 3241 7947
imp 7948 95
imp 7949 95
imp 4615 7950
imp 7951 95
imp 7952 4562
imp 2996 7953
imp 2716 7954
imp 1638 7955
all 7956
all 7957
imp 2806 4585
imp 2806 4587
imp 2806 4589
imp 2806 4591
imp 7962 95
imp 7961 7963
imp 7964 95
imp 7965 95
imp 7960 7966
imp 7967 95
imp 7968 95
imp 7959 7969
imp 7970 95
imp 7971 95
imp 4583 7972
imp 7973 95
imp 7974 95
imp 3238 7975
imp 7976 95
imp 7977 4562
imp 2733 7978
imp 2983 7979
imp 1638 7980
all 7981
all 7982
all 7983
spec 4642 8 4724
spec 7984 8 7985
spec 7958 0 7986
spec 7933 0 7987
spec 7895 20 7988
mp 1638 7989 4731
mp 2389 7990 3500
mp 2389 7991 3500
imp 2079 1445
= 10 466
imp 7994 95
all 7995
imp 7996 95
+ 1935 0
= 7998 551
imp 7999 95
imp 7997 8000
imp 8001 95
imp 8002 95
all 8003
imp 8004 95
imp 1425 8005
imp 8006 95
imp 7993 8007
imp 8008 95
* 276 20
+ 8010 0
= 8011 603
imp 8012 95
imp 7997 8013
imp 8014 95
imp 8015 95
all 8016
imp 8017 95
imp 1425 8018
imp 8019 95
imp 2650 8020
imp 8021 95
= 175 1447
imp 8023 95
all 8024
imp 8025 95
imp 8026 2044
all 8027
all 8028
* 2048 8
s 8030
= 4424 8031
imp 8032 95
all 8033
imp 8034 95
* 0 8031
+ 8036 551
= 20 8037
imp 8038 95
all 8039
imp 8040 95
imp 8041 95
imp 8035 8042
imp 8043 95
imp 8044 95
imp 8029 8045
imp 8046 95
imp 8047 95
imp 461 8048
imp 8049 95
imp 8050 95
all 8051
imp 8052 95
imp 8053 95
all 8054
imp 8055 95
* 466 118
+ 8057 0
= 8058 1026
imp 8059 95
imp 2088 8060
imp 8061 95
imp 8062 95
all 8063
imp 8064 95
imp 2084 8065
imp 8066 95
imp 3959 8067
imp 8068 95
= 2090 603
imp 8070 95
imp 2088 8071
imp 8072 95
imp 8073 95
all 8074
imp 8075 95
imp 2084 8076
imp 8077 95
imp 2080 8078
imp 8079 95
= 0 133
imp 2313 8081
= 2378 276
imp 8083 95
all 8084
imp 8085 95
imp 8086 95
imp 2377 8087
imp 8088 95
imp 2319 8089
imp 8090 95
imp 8082 8091
imp 8092 95
imp 8093 7882
imp 7853 8094
imp 7853 8095
imp 8080 8096
imp 8069 8097
imp 8069 8098
imp 2427 8099
= 2931 1026
imp 8101 95
imp 2929 8102
imp 8103 95
imp 8104 95
all 8105
imp 8106 95
imp 2925 8107
imp 8108 95
imp 2921 8109
imp 8110 95
imp 3807 7928
imp 2733 8112
imp 7908 8113
imp 8111 8114
imp 2970 8115
imp 2970 8116
imp 2920 8117
all 8118
= 175 2272
imp 8120 95
all 8121
imp 8122 95
imp 8123 2044
all 8124
all 8125
+ 2050 0
* 6914 8
s 8128
= 8127 8129
imp 8130 95
all 8131
imp 8132 95
* 0 8129
+ 8134 1447
= 20 8135
imp 8136 95
all 8137
imp 8138 95
imp 8139 95
imp 8133 8140
imp 8141 95
imp 8142 95
imp 8126 8143
imp 8144 95
imp 8145 95
imp 461 8146
imp 8147 95
imp 8148 95
all 8149
imp 8150 95
imp 8151 95
all 8152
imp 8153 95
imp 3689 2079
* 603 276
+ 8156 0
= 8157 2102
imp 8158 95
imp 3698 8159
imp 8160 95
imp 8161 95
all 8162
imp 8163 95
imp 3694 8164
imp 8165 95
imp 8155 8166
imp 8167 95
imp 3689 2610
* 603 551
+ 8170 0
= 8171 1447
imp 8172 95
imp 3698 8173
imp 8174 95
imp 8175 95
all 8176
imp 8177 95
imp 3694 8178
imp 8179 95
imp 8169 8180
imp 8181 95
imp 5932 7952
imp 2996 8183
imp 2716 8184
imp 8182 8185
imp 8168 8186
imp 8168 8187
imp 8154 8188
all 8189
all 8190
= 175 3009
imp 8192 95
all 8193
imp 8194 95
imp 8195 2044
all 8196
all 8197
s 2024
* 8199 8
s 8200
= 6915 8201
imp 8202 95
all 8203
imp 8204 95
* 0 8201
+ 8206 2102
= 20 8207
imp 8208 95
all 8209
imp 8210 95
imp 8211 95
imp 8205 8212
imp 8213 95
imp 8214 95
imp 8198 8215
imp 8216 95
imp 8217 95
imp 461 8218
imp 8219 95
imp 8220 95
all 8221
imp 8222 95
imp 8223 95
all 8224
imp 8225 95
imp 2698 2078
* 1026 466
+ 8228 0
= 8229 2024
imp 8230 95
imp 3724 8231
imp 8232 95
imp 8233 95
all 8234
imp 8235 95
imp 3720 8236
imp 8237 95
imp 8227 8238
imp 8239 95
* 1026 133
+ 8241 0
= 8242 2102
imp 8243 95
imp 3724 8244
imp 8245 95
imp 8246 95
all 8247
imp 8248 95
imp 3720 8249
imp 8250 95
imp 4100 8251
imp 8252 95
= 8 276
imp 2313 8254
= 2722 466
imp 8256 95
all 8257
imp 8258 95
imp 8259 95
imp 2721 8260
imp 8261 95
imp 2319 8262
imp 8263 95
imp 8255 8264
imp 8265 95
imp 2078 3240
imp 2806 3242
imp 2806 8268
imp 2806 3246
imp 2806 8270
imp 2806 3250
imp 2806 8272
imp 2806 3254
imp 2806 8274
imp 8275 95
imp 8273 8276
imp 8277 95
imp 8278 95
imp 8271 8279
imp 8280 95
imp 8281 95
imp 8269 8282
imp 8283 95
imp 8284 95
imp 8267 8285
imp 8286 95
imp 8287 95
imp 3238 8288
imp 8289 95
imp 3008 8290
imp 8266 8291
imp 2983 8292
imp 8253 8293
imp 8240 8294
imp 8240 8295
imp 8226 8296
all 8297
all 8298
all 8299
= 175 2263
imp 8301 95
all 8302
imp 8303 95
imp 8304 2044
all 8305
all 8306
+ 8199 0
s 2272
* 8309 8
s 8310
= 8308 8311
imp 8312 95
all 8313
imp 8314 95
* 0 8311
+ 8316 2024
= 20 8317
imp 8318 95
all 8319
imp 8320 95
imp 8321 95
imp 8315 8322
imp 8323 95
imp 8324 95
imp 8307 8325
imp 8326 95
imp 8327 95
imp 461 8328
imp 8329 95
imp 8330 95
all 8331
imp 8332 95
imp 8333 95
all 8334
imp 8335 95
imp 3742 2610
* 1447 551
+ 8338 0
= 8339 2272
imp 8340 95
imp 3751 8341
imp 8342 95
imp 8343 95
all 8344
imp 8345 95
imp 3747 8346
imp 8347 95
imp 8337 8348
imp 8349 95
imp 3742 2079
* 1447 276
+ 8352 0
= 8353 2272
imp 8354 95
imp 3751 8355
imp 8356 95
imp 8357 95
all 8358
imp 8359 95
imp 3747 8360
imp 8361 95
imp 8351 8362
imp 8363 95
imp 3742 1445
* 1447 133
+ 8366 0
= 8367 2024
imp 8368 95
imp 3751 8369
imp 8370 95
imp 8371 95
all 8372
imp 8373 95
imp 3747 8374
imp 8375 95
imp 8365 8376
imp 8377 95
= 20 466
imp 2313 8379
= 2705 551
imp 8381 95
all 8382
imp 8383 95
imp 8384 95
imp 2704 8385
imp 8386 95
imp 2319 8387
imp 8388 95
imp 8380 8389
imp 8390 95
imp 2610 3237
imp 6228 3243
imp 6228 3247
imp 6228 3251
imp 6228 3255
imp 8396 95
imp 8395 8397
imp 8398 95
imp 8399 95
imp 8394 8400
imp 8401 95
imp 8402 95
imp 8393 8403
imp 8404 95
imp 8405 95
imp 3241 8406
imp 8407 95
imp 8408 95
imp 8392 8409
imp 8410 95
imp 3008 8411
imp 2996 8412
imp 8391 8413
imp 8378 8414
imp 8364 8415
imp 8350 8416
imp 8336 8417
all 8418
all 8419
all 8420
all 8421
= 175 3671
imp 8423 95
all 8424
imp 8425 95
imp 8426 2044
all 8427
all 8428
+ 8309 0
* 6422 8
s 8431
= 8430 8432
imp 8433 95
all 8434
imp 8435 95
* 0 8432
+ 8437 2272
= 20 8438
imp 8439 95
all 8440
imp 8441 95
imp 8442 95
imp 8436 8443
imp 8444 95
imp 8445 95
imp 8429 8446
imp 8447 95
imp 8448 95
imp 461 8449
imp 8450 95
imp 8451 95
all 8452
imp 8453 95
imp 8454 95
all 8455
imp 8456 95
imp 3769 2078
* 2102 466
+ 8459 0
= 8460 3009
imp 8461 95
imp 3778 8462
imp 8463 95
imp 8464 95
all 8465
imp 8466 95
imp 3774 8467
imp 8468 95
imp 8458 8469
imp 8470 95
imp 3769 2079
* 2102 276
+ 8473 0
= 8474 3009
imp 8475 95
imp 3778 8476
imp 8477 95
imp 8478 95
all 8479
imp 8480 95
imp 3774 8481
imp 8482 95
imp 8472 8483
imp 8484 95
imp 3769 1445
* 2102 133
+ 8487 0
= 8488 2272
imp 8489 95
imp 3778 8490
imp 8491 95
imp 8492 95
all 8493
imp 8494 95
imp 3774 8495
imp 8496 95
imp 8486 8497
imp 8498 95
imp 8499 3274
imp 8485 8500
imp 8471 8501
imp 8457 8502
all 8503
all 8504
all 8505
all 8506
all 8507
= 175 4753
imp 8509 95
all 8510
imp 8511 95
imp 8512 2044
all 8513
all 8514
* 7246 8
s 8516
= 2896 8517
imp 8518 95
all 8519
imp 8520 95
* 0 8517
+ 8522 1026
= 20 8523
imp 8524 95
all 8525
imp 8526 95
imp 8527 95
imp 8521 8528
imp 8529 95
imp 8530 95
imp 8515 8531
imp 8532 95
imp 8533 95
imp 461 8534
imp 8535 95
imp 8536 95
all 8537
imp 8538 95
imp 8539 95
all 8540
imp 8541 95
= 2959 3009
imp 8543 95
imp 2929 8544
imp 8545 95
imp 8546 95
all 8547
imp 8548 95
imp 2925 8549
imp 8550 95
imp 2957 8551
imp 8552 95
imp 8553 3274
imp 7586 8554
imp 3214 8555
imp 8542 8556
all 8557
all 8558
all 8559
all 8560
all 8561
all 8562
= 2931 3671
imp 8564 95
imp 2929 8565
imp 8566 95
imp 8567 95
all 8568
imp 8569 95
imp 2925 8570
imp 8571 95
imp 2921 8572
imp 8573 95
= 2945 3671
imp 8575 95
imp 2929 8576
imp 8577 95
imp 8578 95
all 8579
imp 8580 95
imp 2925 8581
imp 8582 95
imp 2943 8583
imp 8584 95
= 2959 2263
imp 8586 95
imp 2929 8587
imp 8588 95
imp 8589 95
all 8590
imp 8591 95
imp 2925 8592
imp 8593 95
imp 2957 8594
imp 8595 95
imp 8596 3274
imp 8585 8597
imp 8574 8598
imp 2920 8599
all 8600
all 8601
all 8602
all 8603
all 8604
all 8605
all 8606
spec 8607 276 3500
spec 8563 133 8608
spec 8508 8 8609
spec 8422 8 8610
spec 8300 118 8611
spec 8191 0 8612
spec 8119 0 8613
spec 8100 20 8614
mp 8056 8615 3500
mp 8022 8616 3500
mp 8022 8617 3500
mp 8009 8618 3500
mp 2389 8619 3500
mp 2389 8620 3500
mp 7908 8621 3500
mp 7840 7992 8622
mp 7813 3500 3500
intro 8624
intro 8625
mp 7815 8623 8626
intro 8627
dne 8628
mp 7808 3500 3500
intro 8630
intro 8631
mp 7810 8629 8632
intro 8633
dne 8634
mp 7803 3500 3500
intro 8636
intro 8637
mp 7805 8635 8638
intro 8639
dne 8640
mp 514 8641 3500
mp 514 8642 3500
intro 8643
spec 220 0 3500
spec 219 57 8645
spec 718 0 3500
spec 717 57 8647
mp 2386 3500 3500
intro 8649
intro 8650
mp 2388 3500 8651
intro 8652
dne 8653
mp 2319 8654 4239
mp 2377 3500 3500
intro 8656
intro 8657
mp 2384 8655 8658
intro 8659
dne 8660
mp 2377 8648 8661
mp 1810 8646 8662
imp 2594 95
imp 8664 264
imp 103 8665
spec 216 1 3500
spec 8666 0 8667
spec 103 0 3500
mp 103 8668 8669
subst 197 1 0 3500 4731
mp 197 3500 8671
intro 8672
mp 8664 8670 8673
mp 264 8663 8674
mp 514 8644 8675
mp 231 3500 8676
intro 8677
mp 7812 3500 3500
intro 8679
intro 8680
mp 7815 8623 8681
intro 8682
dne 8683
mp 197 8684 3500
mp 197 8685 3500
mp 231 3500 8686
intro 8687
mp 198 8678 8688
intro 8689
dne 8690
mp 231 3500 8691
intro 8692
gen 8693
mp 7797 7799 8694
intro 8695
dne 8696
mp 232 3500 8697
intro 8698
gen 8699
mp 7779 7795 8700
intro 8701
dne 8702
intro 8703
intro 8704
intro 8705
gen 8706
gen 8707
gen 8708
gen 8709
mp 2571 7766 8710
intro 8711
gen 8712
gen 8713
mp 3419 3500 8714
imp 3076 3420
imp 2920 8716
all 8717
all 8718
all 8719
all 8720
all 8721
all 8722
all 8723
all 8724
imp 7504 1264
imp 8725 8726
imp 7504 2372
imp 3430 8728
all 8729
imp 3252 3166
imp 8731 95
imp 8732 95
imp 3248 8733
imp 8734 95
imp 8735 95
imp 3244 8736
imp 8737 95
imp 8738 95
imp 3241 8739
imp 8740 95
imp 8741 95
imp 3238 8742
imp 8743 95
imp 3008 8744
imp 2996 8745
imp 2983 8746
imp 3098 8747
imp 3143 8748
imp 3132 8749
imp 2920 8750
all 8751
all 8752
all 8753
all 8754
all 8755
all 8756
all 8757
all 8758
imp 8759 8728
all 8760
all 8761
imp 3248 3169
imp 8763 95
imp 8764 95
imp 3244 8765
imp 8766 95
imp 8767 95
imp 3149 8768
imp 8769 95
imp 8770 95
imp 3238 8771
imp 8772 95
imp 3008 8773
imp 2996 8774
imp 2983 8775
imp 3098 8776
imp 3143 8777
imp 3132 8778
imp 2920 8779
all 8780
all 8781
all 8782
all 8783
all 8784
all 8785
all 8786
all 8787
imp 8788 3196
all 8789
all 8790
all 8791
imp 3244 3172
imp 8793 95
imp 8794 95
imp 3149 8795
imp 8796 95
imp 8797 95
imp 3146 8798
imp 8799 95
imp 3008 8800
imp 2996 8801
imp 2983 8802
imp 3098 8803
imp 3143 8804
imp 3132 8805
imp 2920 8806
all 8807
all 8808
all 8809
all 8810
all 8811
all 8812
all 8813
all 8814
imp 8815 3196
all 8816
all 8817
all 8818
all 8819
spec 3202 1 3500
spec 8820 57 8821
spec 8792 57 8822
spec 8762 1 8823
spec 8730 8 8824
spec 8727 0 8825
mp 3430 8826 3500
mp 7504 8827 7755
intro 8828
gen 8829
gen 8830
mp 3433 3500 8831
= 134 20
imp 8833 95
all 8834
imp 8835 95
imp 8836 95
imp 4256 95
imp 8838 312
spec 272 118 3500
spec 8839 8 8840
+ 118 3436
* 20 445
+ 8842 8843
s 8844
+ 8845 0
= 8846 8844
imp 8847 95
all 8848
imp 8849 95
+ 20 3455
+ 8851 2029
spec 187 8852 3500
+ 3452 297
+ 8854 3436
+ 8855 0
= 8856 8844
imp 8857 95
all 8858
imp 8859 95
= 8846 8855
imp 8861 95
all 8862
imp 8863 95
* 276 445
+ 133 8865
+ 8866 3455
s 8867
+ 8868 0
* 445 118
+ 8870 20
+ 8871 274
+ 8872 8865
= 8869 8873
imp 8874 95
all 8875
imp 8876 95
+ 8873 0
= 8878 8
imp 8879 95
all 8880
imp 8881 95
= 8869 8
imp 8883 95
all 8884
imp 8885 95
imp 8882 8886
imp 8877 8887
* 466 445
+ 276 8889
+ 8890 3436
s 8891
+ 8892 0
= 8893 20
imp 8894 95
all 8895
imp 8896 95
= 8893 8
imp 8898 95
all 8899
imp 8900 95
imp 114 8901
imp 8897 8902
all 8903
+ 3434 174
+ 8905 3455
s 8852
spec 131 8907 3500
spec 8904 8906 8908
spec 8888 8852 8909
+ 8907 0
= 8911 8906
spec 8862 0 3500
+ 8845 8
= 8914 0
+ 8870 57
+ 3239 8916
+ 1883 8917
+ 61 8918
= 0 8855
= 8855 0
* 1 118
+ 8922 57
+ 3239 8923
+ 1883 8924
+ 61 8925
* 1 8
+ 8870 1
+ 1921 8928
+ 8927 8929
+ 54 8930
+ 8926 8931
+ 8925 8930
= 8933 8918
+ 57 1
= 8935 57
* 1 133
+ 8937 57
+ 4321 8938
+ 3451 8939
* 445 133
+ 8941 1
+ 8922 8942
+ 1921 8943
+ 8940 8944
+ 8941 57
+ 4321 8946
+ 3451 8947
= 8945 8948
+ 61 8940
+ 54 8944
+ 8950 8951
+ 61 8948
= 8952 8953
imp 8949 8954
imp 8936 8955
* 1 276
+ 8957 57
+ 4324 8958
+ 8870 8959
* 445 276
+ 8961 1
+ 8937 8962
+ 8922 8963
+ 8960 8964
= 8965 8
+ 61 8960
+ 54 8964
+ 8967 8968
+ 61 8
= 8969 8970
imp 8966 8971
imp 8936 8972
all 8973
= 8935 20
* 1 466
+ 8976 57
+ 4374 8977
+ 8941 8978
* 445 466
+ 8980 1
+ 8957 8981
+ 8937 8982
+ 8979 8983
= 8984 8
+ 61 8979
+ 54 8983
+ 8986 8987
= 8988 1266
imp 8985 8989
imp 8975 8990
all 8991
all 8992
* 1 551
+ 8994 57
+ 4456 8995
+ 8961 8996
+ 8997 118
= 8998 8
+ 61 8997
+ 54 118
+ 9000 9001
= 9002 1266
imp 8999 9003
imp 8975 9004
all 9005
all 9006
all 9007
+ 61 133
+ 9009 9001
= 9010 1266
imp 1953 9011
imp 8975 9012
all 9013
all 9014
all 9015
all 9016
+ 57 276
= 9018 20
+ 9009 1957
= 9020 1266
imp 1953 9021
imp 9019 9022
all 9023
all 9024
all 9025
all 9026
all 9027
spec 1967 57 3500
spec 9028 1 9029
spec 9017 8925 9030
spec 9008 8930 9031
spec 8993 57 9032
spec 8974 8918 9033
spec 8956 0 9034
spec 3 57 3500
mp 8936 9035 9036
+ 8924 8929
= 9038 8917
+ 445 1
= 9040 445
+ 8939 8943
= 9042 8947
+ 2324 8939
+ 54 8943
+ 9044 9045
+ 2324 8947
= 9046 9047
imp 9043 9048
imp 9041 9049
+ 8959 8963
= 9051 8
+ 2324 8959
+ 54 8963
+ 9053 9054
= 9055 2378
imp 9052 9056
imp 9041 9057
all 9058
= 9040 20
+ 8978 8982
= 9061 8
+ 2324 8978
+ 54 8982
+ 9063 9064
= 9065 1266
imp 9062 9066
imp 9060 9067
all 9068
all 9069
+ 8996 118
= 9071 8
+ 2324 8996
+ 9073 9001
= 9074 1266
imp 9072 9075
imp 9060 9076
all 9077
all 9078
all 9079
+ 2325 9001
= 9081 1266
imp 1953 9082
imp 9060 9083
all 9084
all 9085
all 9086
all 9087
+ 445 276
= 9089 20
+ 2325 1957
= 9091 1266
imp 1953 9092
imp 9090 9093
all 9094
all 9095
all 9096
all 9097
all 9098
spec 1967 445 3500
spec 9099 1 9100
spec 9088 8924 9101
spec 9080 8929 9102
spec 9070 445 9103
spec 9059 8917 9104
spec 9050 8 9105
spec 3 445 3500
mp 9041 9106 9107
+ 8923 8928
= 9109 8916
+ 8938 8942
= 9111 8946
+ 61 8938
+ 54 8942
+ 9113 9114
+ 61 8946
= 9115 9116
imp 9112 9117
imp 8936 9118
+ 8958 8962
= 9120 8
+ 61 8958
+ 54 8962
+ 9122 9123
= 9124 8970
imp 9121 9125
imp 8936 9126
all 9127
+ 8977 8981
= 9129 8
+ 61 8977
+ 54 8981
+ 9131 9132
= 9133 1266
imp 9130 9134
imp 8975 9135
all 9136
all 9137
+ 8995 118
= 9139 8
+ 61 8995
+ 9141 9001
= 9142 1266
imp 9140 9143
imp 8975 9144
all 9145
all 9146
all 9147
spec 9017 8923 9030
spec 9148 8928 9149
spec 9138 57 9150
spec 9128 8916 9151
spec 9119 20 9152
mp 8936 9153 9036
+ 1 445
= 9155 445
+ 54 57
+ 2324 1
+ 9157 9158
+ 2324 57
= 9159 9160
imp 8936 9161
imp 9156 9162
= 8935 8
= 9159 2378
imp 9164 9165
imp 9156 9166
all 9167
= 9155 20
= 9159 1266
imp 9164 9170
imp 9169 9171
all 9172
all 9173
+ 57 118
= 9175 8
+ 9157 2705
= 9177 1266
imp 9176 9178
imp 9169 9179
all 9180
all 9181
all 9182
+ 54 133
+ 9184 2705
= 9185 1266
imp 1953 9186
imp 9169 9187
all 9188
all 9189
all 9190
all 9191
+ 1 276
= 9193 20
+ 9184 1957
= 9195 1266
imp 1953 9196
imp 9194 9197
all 9198
all 9199
all 9200
all 9201
all 9202
spec 1967 1 3500
spec 9203 445 9204
spec 9192 57 9205
spec 9183 1 9206
spec 9174 445 9207
spec 9168 57 9208
spec 9163 118 9209
spec 6 445 3500
mp 9156 9210 9211
mp 8936 9212 9036
mp 9110 9154 9213
mp 9039 9108 9214
mp 8934 9037 9215
= 3455 8931
= 8905 8926
+ 447 8940
= 8854 9219
= 3436 0
+ 9219 0
= 8855 9222
imp 9221 9223
imp 9220 9224
= 8872 8
= 8865 0
= 8873 11
imp 9227 9228
imp 9226 9229
all 9230
+ 8941 118
+ 9232 277
= 9233 8
+ 9233 20
= 9235 11
imp 320 9236
imp 9234 9237
all 9238
all 9239
spec 1917 8905 3500
spec 9240 3455 9241
spec 9231 8926 9242
spec 9225 8931 9243
= 8854 0
+ 8922 1
+ 1921 9246
+ 1883 9247
+ 61 9248
+ 8927 8924
+ 54 9250
+ 9249 9251
+ 9248 9250
= 9253 8925
+ 8937 1
+ 8922 9255
+ 3451 9256
+ 1921 8939
+ 9257 9258
= 9259 8940
+ 61 9257
+ 54 9258
+ 9261 9262
= 9263 8950
imp 9260 9264
imp 8936 9265
+ 8957 1
+ 8937 9267
+ 8870 9268
+ 8922 8959
+ 9269 9270
= 9271 8
+ 61 9269
+ 54 9270
+ 9273 9274
= 9275 8970
imp 9272 9276
imp 8936 9277
all 9278
+ 8976 1
+ 8957 9280
+ 8941 9281
+ 8937 8978
+ 9282 9283
= 9284 8
+ 61 9282
+ 54 9283
+ 9286 9287
= 9288 1266
imp 9285 9289
imp 8975 9290
all 9291
all 9292
+ 8994 1
+ 8976 9294
+ 8961 9295
+ 9296 118
= 9297 8
+ 61 9296
+ 9299 9001
= 9300 1266
imp 9298 9301
imp 8975 9302
all 9303
all 9304
all 9305
spec 9017 9248 9030
spec 9306 9250 9307
spec 9293 57 9308
spec 9279 8925 9309
spec 9266 0 9310
mp 8936 9311 9036
+ 9247 8924
= 9313 8924
+ 9256 8939
= 9315 8939
+ 2324 9256
+ 54 8939
+ 9317 9318
= 9319 9044
imp 9316 9320
imp 9041 9321
+ 9268 8959
= 9323 8
+ 2324 9268
+ 54 8959
+ 9325 9326
= 9327 2378
imp 9324 9328
imp 9041 9329
all 9330
+ 9281 8978
= 9332 8
+ 2324 9281
+ 54 8978
+ 9334 9335
= 9336 1266
imp 9333 9337
imp 9060 9338
all 9339
all 9340
+ 9295 118
= 9342 8
+ 2324 9295
+ 9344 9001
= 9345 1266
imp 9343 9346
imp 9060 9347
all 9348
all 9349
all 9350
spec 9088 9247 9101
spec 9351 8924 9352
spec 9341 445 9353
spec 9331 8924 9354
spec 9322 8 9355
mp 9041 9356 9107
+ 9246 8923
= 9358 8923
+ 1 57
= 9360 57
+ 9255 8938
= 9362 8938
+ 54 9255
+ 9364 9113
= 9365 9113
imp 9363 9366
imp 9361 9367
+ 9267 8958
= 9369 8
+ 54 9267
+ 9371 9122
= 9372 8970
imp 9370 9373
imp 9361 9374
all 9375
= 9360 20
+ 9280 8977
= 9378 8
+ 54 9280
+ 9380 9131
= 9381 1266
imp 9379 9382
imp 9377 9383
all 9384
all 9385
+ 9294 118
= 9387 8
+ 54 9294
+ 61 118
+ 9389 9390
= 9391 1266
imp 9388 9392
imp 9377 9393
all 9394
all 9395
all 9396
+ 9184 9390
= 9398 1266
imp 1953 9399
imp 9377 9400
all 9401
all 9402
all 9403
all 9404
spec 9203 57 9204
spec 9405 9246 9406
spec 9397 8923 9407
spec 9386 57 9408
spec 9376 8923 9409
spec 9368 20 9410
spec 6 57 3500
mp 9361 9411 9412
+ 1 1
= 9414 1
+ 54 1
+ 9416 9157
= 9417 9157
imp 9361 9418
imp 9415 9419
= 9360 8
+ 54 8
= 9417 9422
imp 9421 9423
imp 9415 9424
all 9425
= 9414 20
= 9417 1266
imp 9421 9428
imp 9427 9429
all 9430
all 9431
+ 1 118
= 9433 8
+ 9416 9001
= 9435 1266
imp 9434 9436
imp 9427 9437
all 9438
all 9439
all 9440
+ 9184 9001
= 9442 1266
imp 1953 9443
imp 9427 9444
all 9445
all 9446
all 9447
all 9448
spec 9203 1 9204
spec 9449 1 9450
spec 9441 57 9451
spec 9432 1 9452
spec 9426 57 9453
spec 9420 118 9454
spec 3 1 3500
mp 9415 9455 9456
mp 9361 9457 9412
mp 9359 9413 9458
mp 9314 9357 9459
mp 9254 9312 9460
= 174 9251
= 3434 9249
+ 447 9257
= 3452 9464
= 297 0
+ 9464 0
= 8854 9467
imp 9466 9468
imp 9465 9469
= 8871 8
= 274 0
= 8872 11
imp 9472 9473
imp 9471 9474
all 9475
= 9232 8
+ 9232 20
= 9478 11
imp 320 9479
imp 9477 9480
all 9481
all 9482
spec 1917 3434 3500
spec 9483 174 9484
spec 9476 9249 9485
spec 9470 9251 9486
= 3452 0
+ 54 9248
+ 8927 9247
+ 61 9490
+ 9489 9491
+ 9248 9490
= 9493 9248
+ 1921 9256
+ 9257 9495
= 9496 9257
+ 54 9257
+ 61 9495
+ 9498 9499
= 9500 9261
imp 9497 9501
imp 9361 9502
+ 8922 9268
+ 9269 9504
= 9505 8
+ 54 9269
+ 61 9504
+ 9507 9508
= 9509 8970
imp 9506 9510
imp 9361 9511
all 9512
+ 8937 9281
+ 9282 9514
= 9515 8
+ 54 9282
+ 61 9514
+ 9517 9518
= 9519 1266
imp 9516 9520
imp 9377 9521
all 9522
all 9523
+ 54 9296
+ 9525 9390
= 9526 1266
imp 9298 9527
imp 9377 9528
all 9529
all 9530
all 9531
spec 9405 9248 9406
spec 9532 9490 9533
spec 9524 57 9534
spec 9513 9248 9535
spec 9503 0 9536
mp 9361 9537 9412
+ 9247 9247
= 9539 9247
+ 9256 9256
= 9541 9256
+ 54 9256
+ 9317 9543
= 9544 9317
imp 9542 9545
imp 9041 9546
+ 9268 9268
= 9548 8
+ 54 9268
+ 9325 9550
= 9551 2378
imp 9549 9552
imp 9041 9553
all 9554
+ 9281 9281
= 9556 8
+ 54 9281
+ 9334 9558
= 9559 1266
imp 9557 9560
imp 9060 9561
all 9562
all 9563
spec 9351 9247 9352
spec 9564 445 9565
spec 9555 9247 9566
spec 9547 8 9567
mp 9041 9568 9107
+ 9246 9246
= 9570 9246
+ 9255 9255
= 9572 9255
+ 9364 9364
= 9574 9364
imp 9573 9575
imp 9415 9576
+ 9267 9267
= 9578 8
+ 9371 9371
= 9580 9422
imp 9579 9581
imp 9415 9582
all 9583
+ 9280 9280
= 9585 8
+ 9380 9380
= 9587 1266
imp 9586 9588
imp 9427 9589
all 9590
all 9591
+ 9389 9001
= 9593 1266
imp 9388 9594
imp 9427 9595
all 9596
all 9597
all 9598
spec 9449 9246 9450
spec 9599 9246 9600
spec 9592 1 9601
spec 9584 9246 9602
spec 9577 20 9603
mp 9415 9604 9456
+ 9416 9416
= 9606 9416
imp 9415 9607
imp 9415 9608
= 9414 8
= 9606 9422
imp 9610 9611
imp 9415 9612
all 9613
= 9606 1266
imp 9610 9615
imp 9427 9616
all 9617
all 9618
spec 9441 1 9451
spec 9619 1 9620
spec 9614 1 9621
spec 9609 118 9622
mp 9415 9623 9456
mp 9415 9624 9456
mp 9571 9605 9625
mp 9540 9569 9626
mp 9494 9538 9627
= 0 9491
= 1883 9489
+ 8927 9257
= 3451 9631
+ 9631 0
= 3452 9633
imp 110 9634
imp 9632 9635
= 8870 8
= 8871 11
imp 320 9638
imp 9637 9639
all 9640
= 8941 8
+ 8941 20
= 9643 11
imp 320 9644
imp 9642 9645
all 9646
all 9647
spec 1917 1883 3500
spec 9648 0 9649
spec 9641 9489 9650
spec 9636 9491 9651
= 3451 0
+ 447 9247
+ 54 9654
* 445 9655
* 445 9654
= 9657 9248
* 445 1
= 9659 1
+ 3239 9256
* 445 9661
= 9662 9257
+ 54 9661
* 445 9664
= 9665 9498
imp 9663 9666
imp 9660 9667
+ 4321 9268
* 445 9669
= 9670 8
+ 54 9669
* 445 9672
= 9673 9422
imp 9671 9674
imp 9660 9675
all 9676
= 9659 20
+ 4324 9281
* 445 9679
= 9680 8
+ 54 9679
* 445 9682
= 9683 1266
imp 9681 9684
imp 9678 9685
all 9686
all 9687
* 445 9001
= 9689 1266
imp 9637 9690
imp 9678 9691
all 9692
all 9693
all 9694
= 8941 20
* 445 1939
= 9697 1266
imp 9637 9698
imp 9696 9699
all 9700
all 9701
all 9702
all 9703
spec 1948 445 3500
spec 9704 1 9705
spec 9695 9654 9706
spec 9688 1 9707
spec 9677 9248 9708
spec 9668 0 9709
spec 52 445 3500
mp 9660 9710 9711
* 445 9247
= 9713 9247
* 445 57
= 9715 445
* 445 9256
= 9717 9256
+ 61 9256
* 445 9719
= 9720 9317
imp 9718 9721
imp 9716 9722
* 445 9268
= 9724 8
+ 61 9268
* 445 9726
= 9727 2378
imp 9725 9728
imp 9716 9729
all 9730
= 9715 20
* 445 9281
= 9733 8
+ 61 9281
* 445 9735
= 9736 1266
imp 9734 9737
imp 9732 9738
all 9739
all 9740
* 445 9390
= 9742 1266
imp 9637 9743
imp 9732 9744
all 9745
all 9746
all 9747
spec 9704 57 9705
spec 9748 9247 9749
spec 9741 445 9750
spec 9731 9247 9751
spec 9723 8 9752
spec 59 445 3500
mp 9716 9753 9754
* 445 9246
= 9756 9246
* 445 9255
= 9758 9255
* 445 9364
= 9760 9364
imp 9759 9761
imp 9660 9762
* 445 9267
= 9764 8
* 445 9371
= 9766 9422
imp 9765 9767
imp 9660 9768
all 9769
* 445 9280
= 9771 8
* 445 9380
= 9773 1266
imp 9772 9774
imp 9678 9775
all 9776
all 9777
spec 9695 9246 9706
spec 9778 1 9779
spec 9770 9246 9780
spec 9763 20 9781
mp 9660 9782 9711
* 445 9416
= 9784 9416
imp 9660 9785
imp 9660 9786
= 9659 8
= 9784 9422
imp 9788 9789
imp 9660 9790
all 9791
= 9784 1266
imp 9788 9793
imp 9678 9794
all 9795
all 9796
spec 9695 1 9706
spec 9797 1 9798
spec 9792 1 9799
spec 9787 118 9800
mp 9660 9801 9711
mp 9660 9802 9711
mp 9757 9783 9803
mp 9714 9755 9804
mp 9658 9712 9805
= 8 9655
= 445 445
= 3451 2324
imp 320 9809
imp 9808 9810
= 445 8
= 8870 65
imp 2390 9813
imp 9812 9814
all 9815
= 3451 65
imp 320 9817
imp 9812 9818
all 9819
all 9820
spec 1933 445 3500
spec 9821 8 9822
spec 9816 445 9823
spec 9811 9655 9824
refl 445
law 9826
mp 9808 9825 9827
+ 8927 9661
= 0 9829
= 9829 0
+ 1 8
spec 6 8 3500
+ 1 9654
+ 1 9661
= 9835 5
= 9661 0
+ 8 1
add0 8
law 9839
+ 8 9247
+ 20 9256
= 9842 28
= 9256 0
add0 1
law 9845
+ 1 9246
+ 1 9255
= 9848 5
= 9255 0
= 9255 2
spec 55 118 3500
refl 9246
law 9853
subst 9851 8922 1 9852 9854
subst 9850 9414 1 9846 9855
refl 9847
law 9857
subst 9849 9246 1 9856 9858
+ 0 9255
= 9256 9860
spec 55 20 3500
refl 9247
law 9863
subst 9861 1921 1 9862 9864
subst 9844 9847 9414 9859 9865
subst 9844 9414 1 9846 9866
refl 9841
law 9868
subst 9843 9247 1 9867 9869
+ 0 9256
= 9661 9871
spec 62 8 3500
refl 9654
law 9874
subst 9872 447 8 9873 9875
subst 9837 9841 9838 9870 9876
subst 9837 9838 8 9840 9877
refl 9834
law 9879
subst 9836 9654 8 9878 9880
+ 0 9661
= 9829 9882
spec 55 0 3500
refl 9655
law 9885
subst 9883 54 1 9884 9886
subst 9831 9834 9832 9881 9887
subst 9831 9832 8 9833 9888
subst 9830 9655 8 9889 9886
mp 9807 9828 9890
subst 9653 9656 9489 9806 9891
mp 9630 9652 9892
+ 447 9495
= 0 9894
= 9894 0
add0 0
law 9897
+ 0 9490
+ 8 9495
= 9900 11
= 9495 0
+ 1 9247
+ 1 9256
= 9904 5
refl 9903
law 9906
subst 9905 9247 1 9867 9907
= 9495 9871
spec 55 8 3500
refl 9490
law 9911
subst 9909 8927 1 9910 9912
subst 9902 9903 9414 9908 9913
subst 9902 9414 1 9846 9914
refl 9899
law 9916
subst 9901 9490 1 9915 9917
+ 0 9495
= 9894 9919
spec 62 0 3500
refl 9491
law 9922
subst 9920 61 0 9921 9923
subst 9896 9899 2 9918 9924
subst 9896 2 0 9898 9925
subst 9895 9491 0 9926 9923
mp 9629 9893 9927
subst 9488 9492 9249 9628 9928
mp 9463 9487 9929
+ 57 20
= 9175 0
+ 1921 8923
+ 8927 9933
+ 54 9934
+ 3239 9246
+ 8927 9936
+ 54 9937
+ 9935 9938
+ 9934 9937
= 9940 9250
+ 8922 8938
+ 1921 9942
+ 4321 9255
+ 1921 9944
+ 9943 9945
= 9946 9258
+ 54 9943
+ 54 9945
+ 9948 9949
= 9950 9262
imp 9947 9951
imp 9415 9952
+ 8937 8958
+ 8922 9954
+ 4324 9267
+ 8922 9956
+ 9955 9957
= 9958 8
+ 54 9955
+ 54 9957
+ 9960 9961
= 9962 9422
imp 9959 9963
imp 9415 9964
all 9965
+ 8957 8977
+ 8937 9967
+ 4374 9280
+ 8937 9969
+ 9968 9970
= 9971 8
+ 54 9968
+ 54 9970
+ 9973 9974
= 9975 1266
imp 9972 9976
imp 9427 9977
all 9978
all 9979
+ 8976 8995
+ 8957 9981
+ 9982 118
= 9983 8
+ 54 9982
+ 9985 9001
= 9986 1266
imp 9984 9987
imp 9427 9988
all 9989
all 9990
all 9991
spec 9449 9934 9450
spec 9992 9937 9993
spec 9980 1 9994
spec 9966 9250 9995
spec 9953 0 9996
mp 9415 9997 9456
+ 9933 9936
= 9999 8924
+ 9942 9944
= 10001 8939
+ 54 9942
+ 54 9944
+ 10003 10004
= 10005 9318
imp 10002 10006
imp 9415 10007
+ 9954 9956
= 10009 8
+ 54 9954
+ 54 9956
+ 10011 10012
= 10013 9422
imp 10010 10014
imp 9415 10015
all 10016
+ 9967 9969
= 10018 8
+ 54 9967
+ 54 9969
+ 10020 10021
= 10022 1266
imp 10019 10023
imp 9427 10024
all 10025
all 10026
+ 9981 118
= 10028 8
+ 54 9981
+ 10030 9001
= 10031 1266
imp 10029 10032
imp 9427 10033
all 10034
all 10035
all 10036
spec 9449 9933 9450
spec 10037 9936 10038
spec 10027 1 10039
spec 10017 8924 10040
spec 10008 8 10041
mp 9415 10042 9456
+ 8923 9246
= 10044 8923
+ 8938 9255
= 10046 8938
+ 54 8938
+ 61 9255
+ 10048 10049
= 10050 9113
imp 10047 10051
imp 9361 10052
+ 8958 9267
= 10054 8
+ 54 8958
+ 61 9267
+ 10056 10057
= 10058 8970
imp 10055 10059
imp 9361 10060
all 10061
+ 8977 9280
= 10063 8
+ 54 8977
+ 61 9280
+ 10065 10066
= 10067 1266
imp 10064 10068
imp 9377 10069
all 10070
all 10071
+ 54 8995
+ 10073 9390
= 10074 1266
imp 9140 10075
imp 9377 10076
all 10077
all 10078
all 10079
spec 9405 8923 9406
spec 10080 9246 10081
spec 10072 57 10082
spec 10062 8923 10083
spec 10053 20 10084
mp 9361 10085 9412
+ 9157 9416
= 10087 9157
imp 8936 10088
imp 9415 10089
= 10087 9422
imp 9164 10091
imp 9415 10092
all 10093
= 10087 1266
imp 9164 10095
imp 9427 10096
all 10097
all 10098
+ 9157 9001
= 10100 1266
imp 9176 10101
imp 9427 10102
all 10103
all 10104
all 10105
spec 9449 57 9450
spec 10106 1 10107
spec 10099 1 10108
spec 10094 57 10109
spec 10090 118 10110
mp 9415 10111 9456
mp 8936 10112 9036
mp 10045 10086 10113
mp 10000 10043 10114
mp 9941 9998 10115
= 20 9938
= 57 9935
+ 8927 9943
= 57 10119
+ 10119 0
= 9175 10121
imp 2390 10122
imp 10120 10123
= 57 8
= 133 0
+ 57 133
= 10127 11
imp 10126 10128
imp 10125 10129
all 10130
= 9931 11
imp 320 10132
imp 10125 10133
all 10134
all 10135
spec 1917 57 3500
spec 10136 20 10137
spec 10131 9935 10138
spec 10124 9938 10139
= 57 9934
= 57 0
+ 8927 0
= 57 10143
imp 10142 10144
spec 1926 0 3500
spec 1925 57 10146
spec 10145 9934 10147
= 57 9933
= 57 1922
imp 10142 10150
+ 8922 0
= 8 10152
imp 110 10153
all 10154
spec 1926 8 3500
spec 10155 57 10156
spec 10151 9933 10157
= 57 8923
= 57 10152
imp 10142 10160
+ 8937 0
= 8 10162
imp 110 10163
all 10164
spec 1926 20 3500
spec 10165 57 10166
spec 10161 8923 10167
= 57 10162
imp 10142 10169
+ 8957 0
= 8 10171
imp 110 10172
all 10173
spec 1926 118 3500
spec 10174 57 10175
spec 10170 57 10176
mp 7504 10177 7755
mp 10159 10168 10178
mp 10149 10158 10179
mp 10141 10148 10180
mp 10118 10140 10181
+ 8927 9945
= 0 10183
= 10183 0
+ 1 20
spec 6 20 3500
+ 1 9937
+ 1 9945
= 10189 5
= 9945 0
+ 1 9936
+ 1 9944
= 10193 5
= 9944 0
+ 20 1
add0 20
law 10197
+ 20 9246
+ 118 9255
= 10200 119
refl 10199
law 10202
subst 10201 9246 1 9856 10203
= 9944 9860
spec 62 20 3500
refl 9936
law 10207
subst 10205 3239 20 10206 10208
subst 10195 10199 10196 10204 10209
subst 10195 10196 20 10198 10210
refl 10192
law 10212
subst 10194 9936 20 10211 10213
+ 0 9944
= 9945 10215
refl 9937
law 10217
subst 10216 8927 1 9910 10218
subst 10191 10192 10186 10214 10219
subst 10191 10186 20 10187 10220
refl 10188
law 10222
subst 10190 9937 20 10221 10223
+ 0 9945
= 10183 10225
refl 9938
law 10227
subst 10226 54 1 9884 10228
subst 10185 10188 10186 10224 10229
subst 10185 10186 20 10187 10230
subst 10184 9938 20 10231 10228
mp 10117 10182 10232
subst 9932 9939 9251 10116 10233
spec 1919 20 3500
subst 9466 9931 9251 10234 10235
mp 9462 9930 10236
subst 9245 9252 8926 9461 10237
mp 9218 9244 10238
= 8941 0
+ 4321 1
+ 1921 10241
+ 8927 10242
+ 54 10243
* 445 10244
* 445 10243
= 10246 8930
+ 4324 1
+ 8922 10248
+ 1921 10249
* 445 10250
= 10251 8944
+ 54 10250
* 445 10253
= 10254 8951
imp 10252 10255
imp 9660 10256
+ 4374 1
+ 8937 10258
+ 8922 10259
* 445 10260
= 10261 8
+ 54 10260
* 445 10263
= 10264 9422
imp 10262 10265
imp 9660 10266
all 10267
+ 4456 1
+ 8957 10269
+ 8937 10270
* 445 10271
= 10272 8
+ 54 10271
* 445 10274
= 10275 1266
imp 10273 10276
imp 9678 10277
all 10278
all 10279
spec 9695 10243 9706
spec 10280 1 10281
spec 10268 8930 10282
spec 10257 0 10283
mp 9660 10284 9711
* 445 10242
= 10286 8929
* 445 10249
= 10288 8943
+ 54 10249
* 445 10290
= 10291 9045
imp 10289 10292
imp 9660 10293
* 445 10259
= 10295 8
+ 54 10259
* 445 10297
= 10298 9422
imp 10296 10299
imp 9660 10300
all 10301
* 445 10270
= 10303 8
+ 54 10270
* 445 10305
= 10306 1266
imp 10304 10307
imp 9678 10308
all 10309
all 10310
spec 9695 10242 9706
spec 10311 1 10312
spec 10302 8929 10313
spec 10294 8 10314
mp 9660 10315 9711
* 445 10241
= 10317 8928
* 445 10248
= 10319 8942
+ 54 10248
* 445 10321
= 10322 9114
imp 10320 10323
imp 9660 10324
* 445 10258
= 10326 8
+ 54 10258
* 445 10328
= 10329 9422
imp 10327 10330
imp 9660 10331
all 10332
* 445 10269
= 10334 8
+ 54 10269
* 445 10336
= 10337 1266
imp 10335 10338
imp 9678 10339
all 10340
all 10341
spec 9695 10241 9706
spec 10342 1 10343
spec 10333 8928 10344
spec 10325 20 10345
mp 9660 10346 9711
+ 61 1
* 445 10348
= 10349 9158
imp 9660 10350
imp 9716 10351
= 10349 2378
imp 9788 10353
imp 9716 10354
all 10355
= 10349 1266
imp 9788 10357
imp 9732 10358
all 10359
all 10360
spec 9748 1 9749
spec 10361 445 10362
spec 10356 1 10363
spec 10352 118 10364
mp 9716 10365 9754
mp 9660 10366 9711
mp 10318 10347 10367
mp 10287 10316 10368
mp 10247 10285 10369
= 118 10244
= 8941 2324
imp 10126 10372
imp 9808 10373
= 276 0
= 8961 65
imp 10375 10376
imp 9812 10377
all 10378
spec 9821 118 9822
spec 10379 445 10380
spec 10374 10244 10381
mp 9808 10382 9827
+ 8927 10250
= 0 10384
= 10384 0
spec 6 118 3500
+ 1 10243
+ 1 10250
= 10389 5
= 10250 0
+ 1 10242
+ 1 10249
= 10393 5
= 10249 0
+ 1 10241
+ 1 10248
= 10397 5
= 10248 0
+ 118 1
add0 118
law 10401
= 10248 2
spec 62 118 3500
refl 10241
law 10405
subst 10403 4321 118 10404 10406
subst 10399 10400 118 10402 10407
refl 10396
law 10409
subst 10398 10241 118 10408 10410
+ 0 10248
= 10249 10412
refl 10242
law 10414
subst 10413 1921 1 9862 10415
subst 10395 10396 9433 10411 10416
subst 10395 9433 118 10387 10417
refl 10392
law 10419
subst 10394 10242 118 10418 10420
+ 0 10249
= 10250 10422
refl 10243
law 10424
subst 10423 8927 1 9910 10425
subst 10391 10392 9433 10421 10426
subst 10391 9433 118 10387 10427
refl 10388
law 10429
subst 10390 10243 118 10428 10430
+ 0 10250
= 10384 10432
refl 10244
law 10434
subst 10433 54 1 9884 10435
subst 10386 10388 9433 10431 10436
subst 10386 9433 118 10387 10437
subst 10385 10244 118 10438 10435
mp 10371 10383 10439
subst 10240 10245 8931 10370 10440
* 0 133
= 1938 10442
spec 72 118 3500
spec 10443 445 10444
subst 9221 8870 8931 10441 10445
mp 9217 10239 10446
subst 8921 8932 8919 9216 10447
refl 8906
law 10449
subst 8920 8906 8919 10448 10450
+ 54 8918
+ 10452 9491
+ 8918 9490
= 10454 8918
+ 8948 9495
= 10456 8948
+ 54 8948
+ 10458 9499
= 10459 8953
imp 10457 10460
imp 9361 10461
+ 8961 57
+ 4324 10463
+ 8870 10464
+ 10465 9504
= 10466 8
+ 54 10465
+ 10468 9508
= 10469 8970
imp 10467 10470
imp 9361 10471
all 10472
+ 8980 57
+ 4374 10474
+ 8941 10475
+ 10476 9514
= 10477 8
+ 54 10476
+ 10479 9518
= 10480 1266
imp 10478 10481
imp 9377 10482
all 10483
all 10484
* 445 551
+ 10486 57
+ 4456 10487
+ 8961 10488
+ 10489 118
= 10490 8
+ 54 10489
+ 10492 9390
= 10493 1266
imp 10491 10494
imp 9377 10495
all 10496
all 10497
all 10498
spec 9405 8918 9406
spec 10499 9490 10500
spec 10485 57 10501
spec 10473 8918 10502
spec 10462 0 10503
mp 9361 10504 9412
+ 8917 9247
= 10506 8917
+ 8947 9256
= 10508 8947
+ 9047 9543
= 10510 9047
imp 10509 10511
imp 9041 10512
+ 10464 9268
= 10514 8
+ 2324 10464
+ 10516 9550
= 10517 2378
imp 10515 10518
imp 9041 10519
all 10520
+ 10475 9281
= 10522 8
+ 2324 10475
+ 10524 9558
= 10525 1266
imp 10523 10526
imp 9060 10527
all 10528
all 10529
+ 10488 118
= 10531 8
+ 2324 10488
+ 10533 9001
= 10534 1266
imp 10532 10535
imp 9060 10536
all 10537
all 10538
all 10539
spec 9088 8917 9101
spec 10540 9247 10541
spec 10530 445 10542
spec 10521 8917 10543
spec 10513 8 10544
mp 9041 10545 9107
+ 8916 9246
= 10547 8916
+ 8946 9255
= 10549 8946
+ 9116 9364
= 10551 9116
imp 10550 10552
imp 8936 10553
+ 10463 9267
= 10555 8
+ 61 10463
+ 10557 9371
= 10558 8970
imp 10556 10559
imp 8936 10560
all 10561
+ 10474 9280
= 10563 8
+ 61 10474
+ 10565 9380
= 10566 1266
imp 10564 10567
imp 8975 10568
all 10569
all 10570
+ 10487 118
= 10572 8
+ 61 10487
+ 10574 9001
= 10575 1266
imp 10573 10576
imp 8975 10577
all 10578
all 10579
all 10580
spec 9017 8916 9030
spec 10581 9246 10582
spec 10571 57 10583
spec 10562 8916 10584
spec 10554 20 10585
mp 8936 10586 9036
+ 9160 9416
= 10588 9160
imp 8936 10589
imp 9041 10590
= 10588 2378
imp 9164 10592
imp 9041 10593
all 10594
= 10588 1266
imp 9164 10596
imp 9060 10597
all 10598
all 10599
+ 9160 9001
= 10601 1266
imp 9176 10602
imp 9060 10603
all 10604
all 10605
all 10606
spec 9088 57 9101
spec 10607 1 10608
spec 10600 445 10609
spec 10595 57 10610
spec 10591 118 10611
mp 9041 10612 9107
mp 8936 10613 9036
mp 10548 10587 10614
mp 10507 10546 10615
mp 10455 10505 10616
= 8907 10452
+ 8927 8948
= 8845 10619
+ 10619 0
= 8914 10621
imp 110 10622
imp 10620 10623
= 8868 8
+ 8868 20
= 10626 11
imp 320 10627
imp 10625 10628
all 10629
= 8892 8
+ 8892 20
= 10632 11
imp 320 10633
imp 10631 10634
all 10635
all 10636
spec 1917 8907 3500
spec 10637 0 10638
spec 10630 10452 10639
spec 10624 9491 10640
= 8845 0
+ 57 8852
+ 57 8844
= 10644 0
+ 3239 8928
+ 1883 10646
+ 54 10647
+ 9935 10648
+ 9934 10647
= 10650 8918
+ 4321 8942
+ 3451 10652
+ 9943 10653
= 10654 8948
+ 54 10653
+ 9948 10656
= 10657 10458
imp 10655 10658
imp 9415 10659
+ 4324 8962
+ 8870 10661
+ 9955 10662
= 10663 8
+ 54 10662
+ 9960 10665
= 10666 9422
imp 10664 10667
imp 9415 10668
all 10669
+ 4374 8981
+ 8941 10671
+ 9968 10672
= 10673 8
+ 54 10672
+ 9973 10675
= 10676 1266
imp 10674 10677
imp 9427 10678
all 10679
all 10680
spec 9992 10647 9993
spec 10681 1 10682
spec 10670 8918 10683
spec 10660 0 10684
mp 9415 10685 9456
+ 9933 10646
= 10687 8917
+ 9942 10652
= 10689 8947
+ 2324 10652
+ 10003 10691
= 10692 9047
imp 10690 10693
imp 9156 10694
+ 9954 10661
= 10696 8
+ 2324 10661
+ 10011 10698
= 10699 2378
imp 10697 10700
imp 9156 10701
all 10702
+ 9967 10671
= 10704 8
+ 2324 10671
+ 10020 10706
= 10707 1266
imp 10705 10708
imp 9169 10709
all 10710
all 10711
+ 10030 2705
= 10713 1266
imp 10029 10714
imp 9169 10715
all 10716
all 10717
all 10718
spec 9192 9933 9205
spec 10719 10646 10720
spec 10712 445 10721
spec 10703 8917 10722
spec 10695 8 10723
mp 9156 10724 9211
+ 61 8942
+ 10048 10726
= 10727 9116
imp 9112 10728
imp 9361 10729
+ 61 8962
+ 10056 10731
= 10732 8970
imp 9121 10733
imp 9361 10734
all 10735
+ 61 8981
+ 10065 10737
= 10738 1266
imp 9130 10739
imp 9377 10740
all 10741
all 10742
spec 10080 8928 10081
spec 10743 57 10744
spec 10736 8916 10745
spec 10730 20 10746
mp 9361 10747 9412
mp 9110 10748 9213
mp 10688 10725 10749
mp 10651 10686 10750
= 8852 10648
= 8844 0
= 10644 10121
imp 10753 10754
imp 10120 10755
= 8867 0
+ 57 8867
= 10758 11
imp 10757 10759
imp 10125 10760
all 10761
spec 10136 8852 10137
spec 10762 9935 10763
spec 10756 10648 10764
mp 10118 10765 10181
+ 8927 10646
+ 54 10767
+ 10768 9489
+ 10767 9248
= 10770 10647
+ 1921 10652
+ 10772 9257
= 10773 10653
+ 54 10772
+ 10775 9498
= 10776 10656
imp 10774 10777
imp 9415 10778
+ 8922 10661
+ 10780 9269
= 10781 8
+ 54 10780
+ 10783 9507
= 10784 9422
imp 10782 10785
imp 9415 10786
all 10787
+ 8937 10671
+ 10789 9282
= 10790 8
+ 54 10789
+ 10792 9517
= 10793 1266
imp 10791 10794
imp 9427 10795
all 10796
all 10797
+ 10486 1
+ 4456 10799
+ 8957 10800
+ 10801 118
= 10802 8
+ 54 10801
+ 10804 9001
= 10805 1266
imp 10803 10806
imp 9427 10807
all 10808
all 10809
all 10810
spec 9449 10767 9450
spec 10811 9248 10812
spec 10798 1 10813
spec 10788 10647 10814
spec 10779 0 10815
mp 9415 10816 9456
+ 10646 9247
= 10818 10646
+ 10652 9256
= 10820 10652
+ 54 10652
+ 10822 9317
= 10823 10691
imp 10821 10824
imp 9156 10825
+ 10661 9268
= 10827 8
+ 54 10661
+ 10829 9325
= 10830 2378
imp 10828 10831
imp 9156 10832
all 10833
+ 10671 9281
= 10835 8
+ 54 10671
+ 10837 9334
= 10838 1266
imp 10836 10839
imp 9169 10840
all 10841
all 10842
+ 10800 118
= 10844 8
+ 54 10800
+ 10846 2705
= 10847 1266
imp 10845 10848
imp 9169 10849
all 10850
all 10851
all 10852
spec 9192 10646 9205
spec 10853 9247 10854
spec 10843 445 10855
spec 10834 10646 10856
spec 10826 8 10857
mp 9156 10858 9211
+ 8928 9246
= 10860 8928
+ 8942 9255
= 10862 8942
+ 10726 9364
= 10864 10726
imp 10863 10865
imp 8936 10866
+ 8962 9267
= 10868 8
+ 10731 9371
= 10870 8970
imp 10869 10871
imp 8936 10872
all 10873
+ 8981 9280
= 10875 8
+ 10737 9380
= 10877 1266
imp 10876 10878
imp 8975 10879
all 10880
all 10881
+ 10799 118
= 10883 8
+ 61 10799
+ 10885 9001
= 10886 1266
imp 10884 10887
imp 8975 10888
all 10889
all 10890
all 10891
spec 9017 8928 9030
spec 10892 9246 10893
spec 10882 57 10894
spec 10874 8928 10895
spec 10867 20 10896
mp 8936 10897 9036
+ 9158 9416
= 10899 9158
imp 9415 10900
imp 9041 10901
= 10899 2378
imp 9610 10903
imp 9041 10904
all 10905
= 10899 1266
imp 9610 10907
imp 9060 10908
all 10909
all 10910
+ 9158 9001
= 10912 1266
imp 9434 10913
imp 9060 10914
all 10915
all 10916
all 10917
spec 9088 1 9101
spec 10918 1 10919
spec 10911 445 10920
spec 10906 1 10921
spec 10902 118 10922
mp 9041 10923 9107
mp 9415 10924 9456
mp 10861 10898 10925
mp 10819 10859 10926
mp 10771 10817 10927
= 2029 9489
= 8851 10768
+ 8927 10772
= 8842 10931
= 8843 0
+ 10931 0
= 8844 10934
imp 10933 10935
imp 10932 10936
= 8866 8
= 3455 0
= 8867 11
imp 10939 10940
imp 10938 10941
all 10942
= 8890 8
+ 8890 20
= 10945 11
imp 320 10946
imp 10944 10947
all 10948
all 10949
spec 1917 8851 3500
spec 10950 2029 10951
spec 10943 10768 10952
spec 10937 9489 10953
= 8842 0
+ 9938 8931
+ 9937 8930
= 10957 10767
+ 9945 8944
= 10959 10772
+ 9949 8951
= 10961 10775
imp 10960 10962
imp 9415 10963
+ 9957 8964
= 10965 8
+ 9961 8968
= 10967 9422
imp 10966 10968
imp 9415 10969
all 10970
+ 9970 8983
= 10972 8
+ 9974 8987
= 10974 1266
imp 10973 10975
imp 9427 10976
all 10977
all 10978
+ 4456 9294
+ 8957 10980
+ 10981 118
= 10982 8
+ 54 10981
+ 10984 9001
= 10985 1266
imp 10983 10986
imp 9427 10987
all 10988
all 10989
all 10990
spec 9449 9937 9450
spec 10991 8930 10992
spec 10979 1 10993
spec 10971 10767 10994
spec 10964 0 10995
mp 9415 10996 9456
+ 9936 8929
= 10998 10646
+ 9944 8943
= 11000 10652
+ 10004 9045
= 11002 10822
imp 11001 11003
imp 9415 11004
+ 9956 8963
= 11006 8
+ 10012 9054
= 11008 9422
imp 11007 11009
imp 9415 11010
all 11011
+ 9969 8982
= 11013 8
+ 10021 9064
= 11015 1266
imp 11014 11016
imp 9427 11017
all 11018
all 11019
+ 10980 118
= 11021 8
+ 54 10980
+ 11023 9001
= 11024 1266
imp 11022 11025
imp 9427 11026
all 11027
all 11028
all 11029
spec 9449 9936 9450
spec 11030 8929 11031
spec 11020 1 11032
spec 11012 10646 11033
spec 11005 8 11034
mp 9415 11035 9456
+ 9246 8928
= 11037 8928
+ 9255 8942
= 11039 8942
+ 10049 9114
= 11041 10726
imp 11040 11042
imp 8936 11043
+ 9267 8962
= 11045 8
+ 10057 9123
= 11047 8970
imp 11046 11048
imp 8936 11049
all 11050
+ 9280 8981
= 11052 8
+ 10066 9132
= 11054 1266
imp 11053 11055
imp 8975 11056
all 11057
all 11058
+ 61 9294
+ 11060 9001
= 11061 1266
imp 9388 11062
imp 8975 11063
all 11064
all 11065
all 11066
spec 9017 9246 9030
spec 11067 8928 11068
spec 11059 57 11069
spec 11051 8928 11070
spec 11044 20 11071
mp 8936 11072 9036
+ 9416 9158
= 11074 9158
imp 9415 11075
imp 9156 11076
= 11074 2378
imp 9610 11078
imp 9156 11079
all 11080
= 11074 1266
imp 9610 11082
imp 9169 11083
all 11084
all 11085
+ 9416 2705
= 11087 1266
imp 9434 11088
imp 9169 11089
all 11090
all 11091
all 11092
spec 9192 1 9205
spec 11093 1 11094
spec 11086 445 11095
spec 11081 1 11096
spec 11077 118 11097
mp 9156 11098 9211
mp 9415 11099 9456
mp 11038 11073 11100
mp 10999 11036 11101
mp 10958 10997 11102
= 118 10183
+ 10183 0
= 8842 11105
imp 9221 11106
imp 11104 11107
= 8866 11
imp 9227 11109
imp 3688 11110
all 11111
= 276 8
+ 276 20
= 11114 11
imp 320 11115
imp 11113 11116
all 11117
all 11118
spec 1917 20 3500
spec 11119 3455 11120
spec 11112 9938 11121
spec 11108 8931 11122
mp 10117 11123 10232
mp 9217 11124 10446
subst 10955 10956 10768 11103 11125
mp 10930 10954 11126
= 76 3554
spec 72 8 3500
spec 11128 445 11129
subst 10933 1883 9489 9892 11130
mp 10929 11127 11131
subst 10753 10769 10648 10928 11132
mp 10752 10766 11133
subst 10645 10649 10452 10751 11134
spec 1919 8852 3500
subst 10642 10643 10452 11135 11136
mp 10618 10641 11137
mp 9629 11138 9927
subst 8915 10453 8919 10617 11139
subst 8915 8919 8906 10451 11140
mp 8912 8913 11141
intro 11142
mp 8864 8910 11143
+ 3436 0
= 11145 8843
imp 11146 95
all 11147
imp 11148 95
+ 8854 0
= 11150 8842
imp 11151 95
all 11152
imp 11153 95
+ 8872 0
= 11155 8866
imp 11156 95
all 11157
imp 11158 95
+ 8865 0
= 11160 8
imp 11161 95
all 11162
imp 11163 95
+ 8866 8
= 8878 11165
imp 11166 95
all 11167
imp 11168 95
imp 11164 11169
imp 11159 11170
+ 9233 0
= 11172 8890
imp 11173 95
all 11174
imp 11175 95
+ 9235 0
+ 8890 8
= 11177 11178
imp 11179 95
all 11180
imp 11181 95
imp 114 11182
imp 11176 11183
all 11184
+ 8961 133
+ 11186 546
+ 11187 0
= 11188 118
imp 11189 95
all 11190
imp 11191 95
+ 11187 20
+ 11193 0
= 11194 141
imp 11195 95
all 11196
imp 11197 95
imp 114 11198
imp 11192 11199
all 11200
all 11201
spec 150 8905 3500
spec 11202 8851 11203
spec 11185 3455 11204
spec 11171 2029 11205
+ 3452 0
= 11207 118
imp 11208 95
all 11209
imp 11210 95
+ 8871 0
= 11212 133
imp 11213 95
all 11214
imp 11215 95
+ 133 8
= 11155 11217
imp 11218 95
all 11219
imp 11220 95
imp 1524 11221
imp 11216 11222
+ 9232 0
= 11224 276
imp 11225 95
all 11226
imp 11227 95
+ 9478 0
= 11229 860
imp 11230 95
all 11231
imp 11232 95
imp 114 11233
imp 11228 11234
all 11235
+ 11186 0
= 11237 118
imp 11238 95
all 11239
imp 11240 95
+ 11186 20
+ 11242 0
= 11243 141
imp 11244 95
all 11245
imp 11246 95
imp 114 11247
imp 11241 11248
all 11249
all 11250
spec 150 3434 3500
spec 11251 20 11252
spec 11236 174 11253
spec 11223 3455 11254
= 11212 8
imp 11256 95
all 11257
imp 11258 95
imp 9488 11259
spec 116 3434 3500
spec 11260 20 11261
mp 3435 11262 3500
mp 11211 11255 11263
mp 3440 11264 3500
mp 11154 11206 11265
= 1439 118
imp 11267 95
all 11268
imp 11269 95
= 11160 154
imp 11271 95
all 11272
imp 11273 95
imp 1767 11274
imp 11270 11275
= 2605 133
imp 11277 95
all 11278
imp 11279 95
+ 2737 0
= 11281 313
imp 11282 95
all 11283
imp 11284 95
imp 114 11285
imp 11280 11286
all 11287
= 2600 118
imp 11289 95
all 11290
imp 11291 95
+ 2845 0
= 11293 154
imp 11294 95
all 11295
imp 11296 95
imp 114 11297
imp 11292 11298
all 11299
all 11300
spec 163 118 3500
spec 11301 8 11302
spec 11288 445 11303
spec 11276 445 11304
mp 8836 11305 3500
spec 98 445 3500
mp 2508 11306 11307
mp 11149 11266 11308
mp 8860 11144 11309
mp 8850 8853 11310
intro 11311
mp 8837 8841 11312
intro 11313
intro 11314
gen 11315
gen 11316
gen 11317
gen 11318
mp 3450 3500 11319
+ 3455 0
= 11321 3452
imp 11322 95
all 11323
imp 11324 95
imp 11325 95
= 11145 8
imp 11327 95
all 11328
imp 11329 95
imp 11330 95
= 10 3436
imp 11332 95
all 11333
imp 11334 95
imp 11331 11335
spec 272 8843 3500
spec 11336 3434 11337
+ 3455 57
+ 11339 3452
s 11340
+ 11341 0
= 11342 11340
imp 11343 95
all 11344
imp 11345 95
+ 8843 57
+ 11347 3434
spec 187 11348 3500
* 174 445
+ 11350 8
+ 11351 3455
+ 11352 0
= 11353 11340
imp 11354 95
all 11355
imp 11356 95
= 11342 11352
imp 11358 95
all 11359
imp 11360 95
+ 3436 57
+ 11362 8871
s 11363
+ 11364 0
* 297 445
+ 11366 20
+ 11367 3436
= 11365 11368
imp 11369 95
all 11370
imp 11371 95
+ 11368 0
= 11373 8
imp 11374 95
all 11375
imp 11376 95
= 11365 8
imp 11378 95
all 11379
imp 11380 95
imp 11377 11381
imp 11372 11382
+ 8865 57
+ 11384 9232
s 11385
+ 11386 0
= 11387 20
imp 11388 95
all 11389
imp 11390 95
= 11387 8
imp 11392 95
all 11393
imp 11394 95
imp 114 11395
imp 11391 11396
all 11397
* 9 445
+ 11399 0
+ 11400 8843
s 11348
spec 131 11402 3500
spec 11398 11401 11403
spec 11383 11348 11404
+ 11402 1
= 11406 11401
spec 11359 1 3500
+ 11341 1
= 11409 0
+ 3451 445
+ 1883 11411
+ 61 11412
= 0 11352
= 11352 0
+ 1921 445
+ 1883 11416
+ 61 11417
+ 3451 1
+ 8927 11419
+ 54 11420
+ 11418 11421
+ 11417 11420
= 11423 11412
+ 8922 445
+ 3451 11425
+ 11426 8929
+ 8870 445
+ 3451 11428
= 11427 11429
+ 61 11426
+ 54 8929
+ 11431 11432
+ 61 11429
= 11433 11434
imp 11430 11435
imp 8936 11436
+ 8937 445
+ 8870 11438
+ 11439 8943
= 11440 8
+ 61 11439
+ 11442 9045
= 11443 8970
imp 11441 11444
imp 8936 11445
all 11446
+ 8957 445
+ 8941 11448
+ 11449 8963
= 11450 8
+ 61 11449
+ 11452 9054
= 11453 1266
imp 11451 11454
imp 8975 11455
all 11456
all 11457
+ 8976 445
+ 8961 11459
+ 11460 118
= 11461 8
+ 61 11460
+ 11463 9001
= 11464 1266
imp 11462 11465
imp 8975 11466
all 11467
all 11468
all 11469
spec 9017 11417 9030
spec 11470 11420 11471
spec 11458 57 11472
spec 11447 11412 11473
spec 11437 0 11474
mp 8936 11475 9036
+ 11416 11419
= 11477 11411
+ 11425 8928
= 11479 11428
+ 2324 11425
+ 54 8928
+ 11481 11482
+ 2324 11428
= 11483 11484
imp 11480 11485
imp 9041 11486
+ 11438 8942
= 11488 8
+ 2324 11438
+ 11490 9114
= 11491 2378
imp 11489 11492
imp 9041 11493
all 11494
+ 11448 8962
= 11496 8
+ 2324 11448
+ 11498 9123
= 11499 1266
imp 11497 11500
imp 9060 11501
all 11502
all 11503
+ 11459 118
= 11505 8
+ 2324 11459
+ 11507 9001
= 11508 1266
imp 11506 11509
imp 9060 11510
all 11511
all 11512
all 11513
spec 9088 11416 9101
spec 11514 11419 11515
spec 11504 445 11516
spec 11495 11411 11517
spec 11487 8 11518
mp 9041 11519 9107
+ 54 445
+ 11521 9158
+ 2324 445
= 11522 11523
imp 9041 11524
imp 9156 11525
= 9040 8
= 11522 2378
imp 11527 11528
imp 9156 11529
all 11530
= 11522 1266
imp 11527 11532
imp 9169 11533
all 11534
all 11535
+ 445 118
= 11537 8
+ 11521 2705
= 11539 1266
imp 11538 11540
imp 9169 11541
all 11542
all 11543
all 11544
spec 9192 445 9205
spec 11545 1 11546
spec 11536 445 11547
spec 11531 445 11548
spec 11526 20 11549
mp 9156 11550 9211
mp 9041 11551 9107
mp 11478 11520 11552
mp 11424 11476 11553
= 8843 11421
= 11400 11418
+ 447 11426
= 11351 11557
+ 11557 0
= 11352 11559
imp 10939 11560
imp 11558 11561
= 11367 8
= 11368 11
imp 9221 11564
imp 11563 11565
all 11566
* 274 445
+ 11568 118
= 11569 8
+ 11569 20
= 11571 11
imp 320 11572
imp 11570 11573
all 11574
all 11575
spec 1917 11400 3500
spec 11576 8843 11577
spec 11567 11418 11578
spec 11562 11421 11579
= 11351 0
+ 54 11417
+ 1921 1
+ 8927 11583
+ 61 11584
+ 11582 11585
+ 11417 11584
= 11587 11417
+ 11426 9247
= 11589 11426
+ 54 11426
+ 61 9247
+ 11591 11592
= 11593 11431
imp 11590 11594
imp 9361 11595
+ 11439 9256
= 11597 8
+ 54 11439
+ 11599 9719
= 11600 8970
imp 11598 11601
imp 9361 11602
all 11603
+ 11449 9268
= 11605 8
+ 54 11449
+ 11607 9726
= 11608 1266
imp 11606 11609
imp 9377 11610
all 11611
all 11612
+ 54 11460
+ 11614 9390
= 11615 1266
imp 11462 11616
imp 9377 11617
all 11618
all 11619
all 11620
spec 9405 11417 9406
spec 11621 11584 11622
spec 11613 57 11623
spec 11604 11417 11624
spec 11596 0 11625
mp 9361 11626 9412
+ 11416 11583
= 11628 11416
+ 11425 9246
= 11630 11425
+ 54 9246
+ 11481 11632
= 11633 11481
imp 11631 11634
imp 9041 11635
+ 11438 9255
= 11637 8
+ 11490 9364
= 11639 2378
imp 11638 11640
imp 9041 11641
all 11642
+ 11448 9267
= 11644 8
+ 11498 9371
= 11646 1266
imp 11645 11647
imp 9060 11648
all 11649
all 11650
spec 11514 11583 11515
spec 11651 445 11652
spec 11643 11416 11653
spec 11636 8 11654
mp 9041 11655 9107
+ 11521 9416
= 11657 11521
imp 9041 11658
imp 9415 11659
= 11657 9422
imp 11527 11661
imp 9415 11662
all 11663
= 11657 1266
imp 11527 11665
imp 9427 11666
all 11667
all 11668
+ 11521 9001
= 11670 1266
imp 11538 11671
imp 9427 11672
all 11673
all 11674
all 11675
spec 9449 445 9450
spec 11676 1 11677
spec 11669 1 11678
spec 11664 445 11679
spec 11660 20 11680
mp 9415 11681 9456
mp 9041 11682 9107
mp 11629 11656 11683
mp 11588 11627 11684
= 0 11585
= 11399 11582
+ 8927 11426
= 11350 11688
+ 11688 0
= 11351 11690
imp 110 11691
imp 11689 11692
= 11366 8
= 11367 11
imp 320 11695
imp 11694 11696
all 11697
= 11568 8
+ 11568 20
= 11700 11
imp 320 11701
imp 11699 11702
all 11703
all 11704
spec 1917 11399 3500
spec 11705 0 11706
spec 11698 11582 11707
spec 11693 11585 11708
= 11350 0
* 445 9
* 445 174
= 11712 0
+ 1921 57
+ 447 11714
+ 54 11715
* 445 11716
* 445 11715
= 11718 11417
* 445 8924
= 11720 11426
+ 54 8924
* 445 11722
= 11723 11591
imp 11721 11724
imp 9660 11725
* 445 8939
= 11727 8
* 445 9318
= 11729 9422
imp 11728 11730
imp 9660 11731
all 11732
* 445 8959
= 11734 8
* 445 9326
= 11736 1266
imp 11735 11737
imp 9678 11738
all 11739
all 11740
spec 9695 11715 9706
spec 11741 1 11742
spec 11733 11417 11743
spec 11726 0 11744
mp 9660 11745 9711
* 445 11714
= 11747 11416
* 445 8923
= 11749 11425
+ 61 8923
* 445 11751
= 11752 11481
imp 11750 11753
imp 9716 11754
* 445 8938
= 11756 8
* 445 9113
= 11758 2378
imp 11757 11759
imp 9716 11760
all 11761
* 445 8958
= 11763 8
* 445 9122
= 11765 1266
imp 11764 11766
imp 9732 11767
all 11768
all 11769
spec 9748 11714 9749
spec 11770 445 11771
spec 11762 11416 11772
spec 11755 8 11773
mp 9716 11774 9754
* 445 9157
= 11776 11521
imp 9716 11777
imp 9660 11778
= 9715 8
= 11776 9422
imp 11780 11781
imp 9660 11782
all 11783
= 11776 1266
imp 11780 11785
imp 9678 11786
all 11787
all 11788
spec 9695 57 9706
spec 11789 1 11790
spec 11784 445 11791
spec 11779 20 11792
mp 9660 11793 9711
mp 9716 11794 9754
mp 11748 11775 11795
mp 11719 11746 11796
= 9 11716
= 174 0
= 11712 2324
imp 11799 11800
imp 9808 11801
* 445 297
= 11803 65
imp 9466 11804
imp 9812 11805
all 11806
spec 9821 9 9822
spec 11807 445 11808
spec 11802 11716 11809
mp 9808 11810 9827
+ 57 8
= 9931 0
+ 8927 11714
+ 54 11814
+ 447 11583
+ 54 11816
+ 11815 11817
+ 11814 11816
= 11819 11715
+ 54 9933
+ 54 9936
+ 11821 11822
= 11823 11722
imp 10000 11824
imp 9415 11825
= 10001 8
= 10005 9422
imp 11827 11828
imp 9415 11829
all 11830
= 10013 1266
imp 10010 11832
imp 9427 11833
all 11834
all 11835
+ 9967 118
= 11837 8
+ 10020 9001
= 11839 1266
imp 11838 11840
imp 9427 11841
all 11842
all 11843
all 11844
spec 9449 11814 9450
spec 11845 11816 11846
spec 11836 1 11847
spec 11831 11715 11848
spec 11826 0 11849
mp 9415 11850 9456
+ 11714 11583
= 11852 11714
+ 54 8923
+ 61 9246
+ 11854 11855
= 11856 11751
imp 10045 11857
imp 9361 11858
= 10046 8
= 10050 8970
imp 11860 11861
imp 9361 11862
all 11863
= 10058 1266
imp 10055 11865
imp 9377 11866
all 11867
all 11868
+ 8977 118
= 11870 8
+ 10065 9390
= 11872 1266
imp 11871 11873
imp 9377 11874
all 11875
all 11876
all 11877
spec 9405 11714 9406
spec 11878 11583 11879
spec 11869 57 11880
spec 11864 11714 11881
spec 11859 8 11882
mp 9361 11883 9412
spec 10090 20 10110
mp 9415 11885 9456
mp 8936 11886 9036
mp 11853 11884 11887
mp 11820 11851 11888
= 8 11817
= 57 11815
+ 9934 0
= 9931 11892
imp 320 11893
imp 10141 11894
= 9175 11
imp 2390 11896
imp 10125 11897
all 11898
spec 10136 8 10137
spec 11899 11815 11900
spec 11895 11817 11901
= 57 11814
spec 10145 11814 10147
= 57 11714
spec 10151 11714 10157
spec 10161 57 10167
mp 7504 11907 7755
mp 11905 11906 11908
mp 11903 11904 11909
mp 11891 11902 11910
= 0 9937
= 9937 0
+ 1 11816
= 10192 5
= 9936 0
+ 8 11583
= 10199 28
= 9246 0
= 9246 2
refl 11583
law 11921
subst 11920 1921 1 9862 11922
subst 11919 9414 1 9846 11923
refl 11917
law 11925
subst 11918 11583 1 11924 11926
+ 0 9246
= 9936 11928
refl 11816
law 11930
subst 11929 447 8 9873 11931
subst 11916 11917 9838 11927 11932
subst 11916 9838 8 9840 11933
refl 11914
law 11935
subst 11915 11816 8 11934 11936
+ 0 9936
= 9937 11938
refl 11817
law 11940
subst 11939 54 1 9884 11941
subst 11913 11914 9832 11937 11942
subst 11913 9832 8 9833 11943
subst 11912 11817 8 11944 11941
mp 11890 11911 11945
subst 11813 11818 11716 11889 11946
spec 1919 8 3500
subst 11799 11812 11716 11947 11948
mp 11798 11811 11949
subst 11713 11717 11582 11797 11950
* 174 0
* 0 174
= 11952 11953
spec 72 9 3500
spec 11954 445 11955
subst 11710 11711 11582 11951 11956
mp 11687 11709 11957
= 0 9654
= 9654 0
+ 0 11584
= 9841 11
= 9247 0
+ 1 11583
= 9847 5
refl 11964
law 11966
subst 11965 11583 1 11924 11967
= 9247 11928
refl 11584
law 11970
subst 11969 8927 1 9910 11971
subst 11963 11964 9414 11968 11972
subst 11963 9414 1 9846 11973
refl 11961
law 11975
subst 11962 11584 1 11974 11976
+ 0 9247
= 9654 11978
refl 11585
law 11980
subst 11979 61 0 9921 11981
subst 11960 11961 2 11977 11982
subst 11960 2 0 9898 11983
subst 11959 11585 0 11984 11981
mp 11686 11958 11985
subst 11581 11586 11418 11685 11986
mp 11556 11580 11987
= 8870 0
+ 3239 1
+ 8927 11990
+ 54 11991
* 445 11992
* 445 11991
= 11994 11420
+ 54 10242
* 445 11996
= 11997 11432
imp 10287 11998
imp 9660 11999
= 10288 8
= 10291 9422
imp 12001 12002
imp 9660 12003
all 12004
= 10298 1266
imp 10296 12006
imp 9678 12007
all 12008
all 12009
spec 9695 11991 9706
spec 12010 1 12011
spec 12005 11420 12012
spec 12000 0 12013
mp 9660 12014 9711
* 445 11990
= 12016 11419
+ 54 10241
* 445 12018
= 12019 11482
imp 10318 12020
imp 9660 12021
= 10319 8
= 10322 9422
imp 12023 12024
imp 9660 12025
all 12026
= 10329 1266
imp 10327 12028
imp 9678 12029
all 12030
all 12031
spec 9695 11990 9706
spec 12032 1 12033
spec 12027 11419 12034
spec 12022 8 12035
mp 9660 12036 9711
spec 10352 20 10364
mp 9716 12038 9754
mp 9660 12039 9711
mp 12017 12037 12040
mp 11995 12015 12041
= 20 11992
= 8870 2324
imp 2390 12044
imp 9808 12045
= 8941 65
imp 10126 12047
imp 9812 12048
all 12049
spec 9821 20 9822
spec 12050 445 12051
spec 12046 11992 12052
mp 9808 12053 9827
= 0 10243
= 10243 0
+ 1 11991
= 10392 5
= 10242 0
+ 1 11990
= 10396 5
= 10241 0
= 10241 2
refl 11990
law 12064
subst 12063 3239 20 10206 12065
subst 12062 10196 20 10198 12066
refl 12060
law 12068
subst 12061 11990 20 12067 12069
+ 0 10241
= 10242 12071
refl 11991
law 12073
subst 12072 8927 1 9910 12074
subst 12059 12060 10186 12070 12075
subst 12059 10186 20 10187 12076
refl 12057
law 12078
subst 12058 11991 20 12077 12079
+ 0 10242
= 10243 12081
refl 11992
law 12083
subst 12082 54 1 9884 12084
subst 12056 12057 10186 12080 12085
subst 12056 10186 20 10187 12086
subst 12055 11992 20 12087 12084
mp 12043 12054 12088
subst 11989 11993 11421 12042 12089
= 704 650
spec 72 20 3500
spec 12091 445 12092
subst 10939 3451 11421 12090 12093
mp 11555 11988 12094
subst 11415 11422 11413 11554 12095
refl 11401
law 12097
subst 11414 11401 11413 12096 12098
+ 54 11584
+ 11413 12100
+ 11412 11584
= 12102 11412
+ 11429 9247
= 12104 11429
+ 54 9247
+ 11434 12106
= 12107 11434
imp 12105 12108
imp 8936 12109
+ 8941 445
+ 8870 12111
+ 12112 9256
= 12113 8
+ 61 12112
+ 12115 9543
= 12116 8970
imp 12114 12117
imp 8936 12118
all 12119
+ 8961 445
+ 8941 12121
+ 12122 9268
= 12123 8
+ 61 12122
+ 12125 9550
= 12126 1266
imp 12124 12127
imp 8975 12128
all 12129
all 12130
+ 8980 445
+ 8961 12132
+ 12133 118
= 12134 8
+ 61 12133
+ 12136 9001
= 12137 1266
imp 12135 12138
imp 8975 12139
all 12140
all 12141
all 12142
spec 9017 11412 9030
spec 12143 11584 12144
spec 12131 57 12145
spec 12120 11412 12146
spec 12110 0 12147
mp 8936 12148 9036
+ 11411 11583
= 12150 11411
+ 11428 9246
= 12152 11428
+ 11484 11632
= 12154 11484
imp 12153 12155
imp 9041 12156
+ 12111 9255
= 12158 8
+ 2324 12111
+ 12160 9364
= 12161 2378
imp 12159 12162
imp 9041 12163
all 12164
+ 12121 9267
= 12166 8
+ 2324 12121
+ 12168 9371
= 12169 1266
imp 12167 12170
imp 9060 12171
all 12172
all 12173
+ 12132 118
= 12175 8
+ 2324 12132
+ 12177 9001
= 12178 1266
imp 12176 12179
imp 9060 12180
all 12181
all 12182
all 12183
spec 9088 11411 9101
spec 12184 11583 12185
spec 12174 445 12186
spec 12165 11411 12187
spec 12157 8 12188
mp 9041 12189 9107
+ 11523 9416
= 12191 11523
imp 9041 12192
imp 9041 12193
= 12191 2378
imp 11527 12195
imp 9041 12196
all 12197
= 12191 1266
imp 11527 12199
imp 9060 12200
all 12201
all 12202
+ 11523 9001
= 12204 1266
imp 11538 12205
imp 9060 12206
all 12207
all 12208
all 12209
spec 9088 445 9101
spec 12210 1 12211
spec 12203 445 12212
spec 12198 445 12213
spec 12194 20 12214
mp 9041 12215 9107
mp 9041 12216 9107
mp 12151 12190 12217
mp 12103 12149 12218
= 1 12100
= 11402 11413
+ 447 11429
= 11341 12222
+ 12222 0
= 11409 12224
imp 2594 12225
imp 12223 12226
= 11364 8
+ 11364 1
= 12229 11
imp 2594 12230
imp 12228 12231
all 12232
= 11386 8
+ 11386 20
= 12235 11
imp 320 12236
imp 12234 12237
all 12238
all 12239
spec 1917 11402 3500
spec 12240 1 12241
spec 12233 11413 12242
spec 12227 12100 12243
= 11341 0
+ 57 11348
+ 57 11340
= 12247 0
+ 3451 57
+ 1883 12249
+ 61 12250
+ 11815 12251
+ 11814 12250
= 12253 11412
+ 3451 8916
+ 9933 12255
= 12256 11429
+ 61 12255
+ 11821 12258
= 12259 11434
imp 12257 12260
imp 9361 12261
+ 8870 8946
+ 9942 12263
= 12264 8
+ 61 12263
+ 10003 12266
= 12267 8970
imp 12265 12268
imp 9361 12269
all 12270
+ 8941 10463
+ 9954 12272
= 12273 8
+ 61 12272
+ 10011 12275
= 12276 1266
imp 12274 12277
imp 9377 12278
all 12279
all 12280
+ 10020 9390
= 12282 1266
imp 11838 12283
imp 9377 12284
all 12285
all 12286
all 12287
spec 9405 11814 9406
spec 12288 12250 12289
spec 12281 57 12290
spec 12271 11412 12291
spec 12262 0 12292
mp 9361 12293 9412
+ 11714 12249
= 12295 11411
+ 8923 8916
= 12297 11428
+ 2324 8916
+ 11854 12299
= 12300 11484
imp 12298 12301
imp 9156 12302
+ 8938 8946
= 12304 8
+ 2324 8946
+ 10048 12306
= 12307 2378
imp 12305 12308
imp 9156 12309
all 12310
+ 8958 10463
= 12312 8
+ 2324 10463
+ 10056 12314
= 12315 1266
imp 12313 12316
imp 9169 12317
all 12318
all 12319
+ 10065 2705
= 12321 1266
imp 11871 12322
imp 9169 12323
all 12324
all 12325
all 12326
spec 9192 11714 9205
spec 12327 12249 12328
spec 12320 445 12329
spec 12311 11411 12330
spec 12303 8 12331
mp 9156 12332 9211
+ 57 57
= 12334 445
+ 9157 9160
= 12336 11523
imp 12335 12337
imp 9156 12338
= 12334 8
= 12336 2378
imp 12340 12341
imp 9156 12342
all 12343
= 12336 1266
imp 12340 12345
imp 9169 12346
all 12347
all 12348
spec 9183 57 9206
spec 12349 445 12350
spec 12344 445 12351
spec 12339 20 12352
mp 9156 12353 9211
= 12334 0
s 8935
= 12356 199
refl 12356
law 12358
subst 12357 8935 57 9036 12359
addS 57 1
law 12361
subst 12355 12356 445 12360 12362
mp 12335 12354 12363
mp 12296 12333 12364
mp 12254 12294 12365
= 11348 12251
= 11340 0
= 12247 11892
imp 12368 12369
imp 10141 12370
= 11363 0
+ 57 11363
= 12373 11
imp 12372 12374
imp 10125 12375
all 12376
spec 10136 11348 10137
spec 12377 11815 12378
spec 12371 12251 12379
mp 11891 12380 11910
+ 8927 12249
+ 54 12382
+ 1883 11583
+ 61 12384
+ 12383 12385
+ 12382 12384
= 12387 12250
+ 1921 8916
+ 3451 9246
+ 12389 12390
= 12391 12255
+ 54 12389
+ 61 12390
+ 12393 12394
= 12395 12258
imp 12392 12396
imp 9361 12397
+ 8922 8946
+ 8870 9255
+ 12399 12400
= 12401 8
+ 54 12399
+ 61 12400
+ 12403 12404
= 12405 8970
imp 12402 12406
imp 9361 12407
all 12408
+ 8937 10463
+ 8941 9267
+ 12410 12411
= 12412 8
+ 54 12410
+ 61 12411
+ 12414 12415
= 12416 1266
imp 12413 12417
imp 9377 12418
all 12419
all 12420
+ 8957 10474
+ 12422 118
= 12423 8
+ 54 12422
+ 12425 9390
= 12426 1266
imp 12424 12427
imp 9377 12428
all 12429
all 12430
all 12431
spec 9405 12382 9406
spec 12432 12384 12433
spec 12421 57 12434
spec 12409 12250 12435
spec 12398 0 12436
mp 9361 12437 9412
+ 12249 11583
= 12439 12249
+ 54 8916
+ 2324 9246
+ 12441 12442
= 12443 12299
imp 10548 12444
imp 9156 12445
= 10549 8
+ 54 8946
+ 2324 9255
+ 12448 12449
= 12450 2378
imp 12447 12451
imp 9156 12452
all 12453
+ 54 10463
+ 2324 9267
+ 12455 12456
= 12457 1266
imp 10556 12458
imp 9169 12459
all 12460
all 12461
+ 10474 118
= 12463 8
+ 54 10474
+ 12465 2705
= 12466 1266
imp 12464 12467
imp 9169 12468
all 12469
all 12470
all 12471
spec 9192 12249 9205
spec 12472 11583 12473
spec 12462 445 12474
spec 12454 12249 12475
spec 12446 8 12476
mp 9156 12477 9211
spec 10591 20 10611
mp 9041 12479 9107
mp 8936 12480 9036
mp 12440 12478 12481
mp 12388 12438 12482
= 3434 12385
= 11347 12383
+ 8927 12389
= 11339 12486
+ 12486 0
= 11340 12488
imp 9488 12489
imp 12487 12490
= 11362 8
= 8871 0
= 11363 11
imp 12493 12494
imp 12492 12495
all 12496
= 11384 8
+ 11384 20
= 12499 11
imp 320 12500
imp 12498 12501
all 12502
all 12503
spec 1917 11347 3500
spec 12504 3434 12505
spec 12497 12383 12506
spec 12491 12385 12507
= 11339 0
+ 11421 11815
+ 11420 11814
= 12511 12382
+ 8929 9933
= 12513 12389
+ 11432 11821
= 12515 12393
imp 12514 12516
imp 9415 12517
+ 8943 9942
= 12519 8
+ 9045 10003
= 12521 9422
imp 12520 12522
imp 9415 12523
all 12524
+ 8963 9954
= 12526 8
+ 9054 10011
= 12528 1266
imp 12527 12529
imp 9427 12530
all 12531
all 12532
+ 8982 118
= 12534 8
+ 9064 9001
= 12536 1266
imp 12535 12537
imp 9427 12538
all 12539
all 12540
all 12541
spec 9449 11420 9450
spec 12542 11814 12543
spec 12533 1 12544
spec 12525 12382 12545
spec 12518 0 12546
mp 9415 12547 9456
+ 11419 11714
= 12549 12249
+ 8928 8923
= 12551 8916
+ 11482 11854
= 12553 12441
imp 12552 12554
imp 9415 12555
+ 8942 8938
= 12557 8
+ 9114 10048
= 12559 9422
imp 12558 12560
imp 9415 12561
all 12562
+ 8962 8958
= 12564 8
+ 9123 10056
= 12566 1266
imp 12565 12567
imp 9427 12568
all 12569
all 12570
+ 8981 118
= 12572 8
+ 9132 9001
= 12574 1266
imp 12573 12575
imp 9427 12576
all 12577
all 12578
all 12579
spec 9449 11419 9450
spec 12580 11714 12581
spec 12571 1 12582
spec 12563 12249 12583
spec 12556 8 12584
mp 9415 12585 9456
+ 9158 9157
= 12587 9160
imp 9361 12588
imp 9041 12589
= 12587 2378
imp 9421 12591
imp 9041 12592
all 12593
= 12587 1266
imp 9421 12595
imp 9060 12596
all 12597
all 12598
spec 10918 57 10919
spec 12599 445 12600
spec 12594 57 12601
spec 12590 20 12602
mp 9041 12603 9107
mp 9361 12604 9412
mp 12550 12586 12605
mp 12512 12548 12606
= 3455 8930
+ 8930 0
= 11339 12609
imp 10142 12610
imp 12608 12611
= 3436 8
= 11362 11
imp 10142 12614
imp 12613 12615
all 12616
= 8865 8
+ 8865 20
= 12619 11
imp 320 12620
imp 12618 12621
all 12622
all 12623
spec 1917 8843 3500
spec 12624 57 12625
spec 12617 11421 12626
spec 12612 11815 12627
mp 11555 12628 12094
mp 11891 12629 11910
subst 12509 12510 12383 12607 12630
mp 12485 12508 12631
+ 54 12384
+ 12633 11585
+ 12384 11584
= 12635 12384
+ 12390 9247
= 12637 12390
+ 54 12390
+ 12639 11592
= 12640 12394
imp 12638 12641
imp 9361 12642
+ 12400 9256
= 12644 8
+ 54 12400
+ 12646 9719
= 12647 8970
imp 12645 12648
imp 9361 12649
all 12650
+ 12411 9268
= 12652 8
+ 54 12411
+ 12654 9726
= 12655 1266
imp 12653 12656
imp 9377 12657
all 12658
all 12659
+ 8961 9280
+ 12661 118
= 12662 8
+ 54 12661
+ 12664 9390
= 12665 1266
imp 12663 12666
imp 9377 12667
all 12668
all 12669
all 12670
spec 9405 12384 9406
spec 12671 11584 12672
spec 12660 57 12673
spec 12651 12384 12674
spec 12643 0 12675
mp 9361 12676 9412
+ 11583 11583
= 12678 11583
+ 12442 11632
= 12680 12442
imp 9571 12681
imp 9041 12682
= 9572 8
+ 12449 9364
= 12685 2378
imp 12684 12686
imp 9041 12687
all 12688
+ 12456 9371
= 12690 1266
imp 9579 12691
imp 9060 12692
all 12693
all 12694
+ 9280 118
= 12696 8
+ 2324 9280
+ 12698 9001
= 12699 1266
imp 12697 12700
imp 9060 12701
all 12702
all 12703
all 12704
spec 9088 11583 9101
spec 12705 11583 12706
spec 12695 445 12707
spec 12689 11583 12708
spec 12683 8 12709
mp 9041 12710 9107
spec 9609 20 9622
mp 9415 12712 9456
mp 9415 12713 9456
mp 12679 12711 12714
mp 12636 12677 12715
= 1883 12633
+ 8927 12390
= 3451 12718
+ 12718 0
= 3452 12720
imp 110 12721
imp 12719 12722
spec 9641 12633 9650
spec 12723 11585 12724
* 445 11817
* 445 11816
= 12727 12384
* 445 9936
= 12729 12390
* 445 11822
= 12731 12639
imp 12730 12732
imp 9660 12733
* 445 9944
= 12735 8
* 445 10004
= 12737 9422
imp 12736 12738
imp 9660 12739
all 12740
* 445 9956
= 12742 8
* 445 10012
= 12744 1266
imp 12743 12745
imp 9678 12746
all 12747
all 12748
spec 9695 11816 9706
spec 12749 1 12750
spec 12741 12384 12751
spec 12734 0 12752
mp 9660 12753 9711
* 445 11583
= 12755 11583
* 445 11855
= 12757 12442
imp 9757 12758
imp 9716 12759
= 9758 8
* 445 10049
= 12762 2378
imp 12761 12763
imp 9716 12764
all 12765
* 445 10057
= 12767 1266
imp 9765 12768
imp 9732 12769
all 12770
all 12771
spec 9748 11583 9749
spec 12772 445 12773
spec 12766 11583 12774
spec 12760 8 12775
mp 9716 12776 9754
spec 9787 20 9800
mp 9660 12778 9711
mp 9660 12779 9711
mp 12756 12777 12780
mp 12728 12754 12781
spec 9811 11817 9824
mp 9808 12783 9827
mp 11890 12784 11945
subst 9653 12726 12633 12782 12785
mp 12717 12725 12786
mp 11686 12787 11985
subst 9488 12634 12385 12716 12788
mp 12484 12632 12789
subst 12368 12386 12251 12483 12790
mp 12367 12381 12791
subst 12248 12252 11413 12366 12792
spec 1919 11348 3500
subst 12245 12246 11413 12793 12794
mp 12221 12244 12795
= 1 11584
= 1 10143
imp 2594 12798
spec 1925 1 10146
spec 12799 11584 12800
= 1 11583
= 1 1922
imp 2594 12803
spec 10155 1 10156
spec 12804 11583 12805
= 1 10152
imp 2594 12807
spec 10165 1 10166
spec 12808 1 12809
mp 1638 12810 4731
mp 12802 12806 12811
mp 12797 12801 12812
mp 12220 12796 12813
subst 11410 12101 11413 12219 12814
subst 11410 11413 11401 12099 12815
mp 11407 11408 12816
intro 12817
mp 11361 11405 12818
+ 11351 0
= 12820 11339
imp 12821 95
all 12822
imp 12823 95
+ 11367 0
= 12825 11362
imp 12826 95
all 12827
imp 12828 95
+ 11362 8
= 11373 12830
imp 12831 95
all 12832
imp 12833 95
imp 11330 12834
imp 12829 12835
+ 11569 0
= 12837 11384
imp 12838 95
all 12839
imp 12840 95
+ 11571 0
+ 11384 8
= 12842 12843
imp 12844 95
all 12845
imp 12846 95
imp 114 12847
imp 12841 12848
all 12849
* 277 445
+ 12851 133
+ 12852 0
= 12853 118
imp 12854 95
all 12855
imp 12856 95
+ 12852 20
+ 12858 0
= 12859 141
imp 12860 95
all 12861
imp 12862 95
imp 114 12863
imp 12857 12864
all 12865
all 12866
spec 150 11400 3500
spec 12867 11347 12868
spec 12850 8843 12869
spec 12836 3434 12870
+ 11350 0
= 12872 3455
imp 12873 95
all 12874
imp 12875 95
+ 11366 0
= 12877 3436
imp 12878 95
all 12879
imp 12880 95
+ 3436 8
= 12825 12882
imp 12883 95
all 12884
imp 12885 95
imp 114 12886
imp 12881 12887
+ 11568 0
= 12889 8865
imp 12890 95
all 12891
imp 12892 95
+ 11700 0
+ 8865 8
= 12894 12895
imp 12896 95
all 12897
imp 12898 95
imp 114 12899
imp 12893 12900
all 12901
+ 12851 0
= 12903 118
imp 12904 95
all 12905
imp 12906 95
+ 12851 20
+ 12908 0
= 12909 141
imp 12910 95
all 12911
imp 12912 95
imp 114 12913
imp 12907 12914
all 12915
all 12916
spec 150 11399 3500
spec 12917 8843 12918
spec 12902 0 12919
spec 12888 57 12920
= 298 133
imp 12922 95
all 12923
imp 12924 95
= 12877 313
imp 12926 95
all 12927
imp 12928 95
imp 1767 12929
imp 12925 12930
= 275 276
imp 12932 95
all 12933
imp 12934 95
* 274 20
+ 12936 0
* 276 8
= 12937 12938
imp 12939 95
all 12940
imp 12941 95
imp 114 12942
imp 12935 12943
all 12944
= 1495 118
imp 12946 95
all 12947
imp 12948 95
* 277 20
+ 12950 0
= 12951 154
imp 12952 95
all 12953
imp 12954 95
imp 114 12955
imp 12949 12956
all 12957
all 12958
spec 163 9 3500
spec 12959 20 12960
spec 12945 445 12961
spec 12931 445 12962
mp 1043 12963 3500
mp 2508 12964 11307
mp 12876 12921 12965
mp 1810 12966 3500
mp 12824 12871 12967
mp 11325 12968 3500
mp 11357 12819 12969
mp 11346 11349 12970
intro 12971
mp 11326 11338 12972
intro 12973
intro 12974
gen 12975
gen 12976
gen 12977
mp 3464 3500 12978
= 8 8
imp 231 12980
= 1285 20
imp 12982 95
all 12983
imp 12984 95
imp 12985 95
imp 1043 12986
imp 12987 95
imp 238 12988
imp 12989 95
imp 12981 12990
imp 12991 95
imp 1445 7841
+ 1938 20
= 12994 118
imp 12995 95
all 12996
imp 12997 95
imp 12998 95
imp 3444 12999
imp 13000 95
imp 768 13001
imp 13002 95
imp 12993 13003
imp 13004 95
imp 1445 1264
+ 1938 8
= 13007 118
imp 13008 95
all 13009
imp 13010 95
imp 13011 95
imp 242 13012
imp 13013 95
imp 768 13014
imp 13015 95
imp 13006 13016
imp 13017 95
imp 13018 110
imp 13005 13019
imp 2079 1283
+ 1956 20
= 13022 133
imp 13023 95
all 13024
imp 13025 95
imp 13026 95
imp 892 13027
imp 13028 95
imp 1425 13029
imp 13030 95
imp 13021 13031
imp 13032 95
imp 2079 1245
+ 1956 8
= 13035 133
imp 13036 95
all 13037
imp 13038 95
imp 13039 95
imp 312 13040
imp 13041 95
imp 1425 13042
imp 13043 95
imp 13034 13044
imp 13045 95
imp 13046 110
imp 13033 13047
all 13048
imp 231 2984
= 1285 276
imp 13051 95
all 13052
imp 13053 95
imp 13054 95
imp 1043 13055
imp 13056 95
imp 238 13057
imp 13058 95
imp 13050 13059
imp 13060 95
imp 231 8081
= 1247 276
imp 13063 95
all 13064
imp 13065 95
imp 13066 95
imp 225 13067
imp 13068 95
imp 238 13069
imp 13070 95
imp 13062 13071
imp 13072 95
imp 13073 110
imp 13061 13074
all 13075
all 13076
spec 1301 8 3500
spec 13077 20 13078
spec 13049 0 13079
spec 13020 8 13080
mp 3476 13081 3500
refl 8
law 13083
intro 13084
mp 12981 3500 13085
mp 1043 3500 3500
* 20 1
+ 13088 8
= 13089 8
spec 12983 1 3500
* 118 1
+ 13092 20
= 13093 0
= 13093 45
mul0 20
law 13096
refl 13089
law 13098
subst 13095 13088 1 13097 13099
subst 13094 9832 8 9833 13100
mp 13090 13091 13101
intro 13102
mp 12985 13087 13103
intro 13104
intro 13105
mp 12989 13086 13106
intro 13107
mp 12992 13082 13108
intro 13109
intro 13110
gen 13111
gen 13112
gen 13113
mp 3481 12979 13114
intro 13115
mp 3484 11320 13116
intro 13117
mp 3487 8832 13118
intro 13119
mp 3490 8715 13120
intro 13121
mp 3493 7765 13122
intro 13123
mp 3496 7503 13124
intro 13125
mp 3499 3632 13126
intro 13127
intro 13128
= 244 1026
imp 13130 95
imp 242 13131
imp 13132 95
imp 13133 95
all 13134
imp 13135 95
imp 238 13136
imp 13137 95
imp 233 13138
imp 13139 95
imp 13140 2391
imp 2451 13141
imp 2336 13142
imp 8080 13143
imp 2427 13144
all 13145
all 13146
all 13147
all 13148
all 13149
all 13150
all 13151
spec 2598 0 3500
spec 2597 8 13153
= 3657 1
imp 13155 95
imp 2929 13156
imp 13157 95
imp 13158 95
all 13159
imp 13160 95
imp 2925 13161
imp 13162 95
imp 3656 13163
imp 13164 95
imp 13165 95
all 13166
imp 1872 95
all 13168
imp 13169 95
spec 1243 1 3500
spec 13170 276 13171
= 466 0
* 2024 20
= 650 118
refl 2024
law 13176
subst 3026 2024 57 3500 13177
subst 13175 57 2024 13178 10206
= 276 13174
imp 232 13180
= 276 3009
imp 197 13182
imp 231 13183
imp 2499 13184
imp 2741 13185
= 276 2272
imp 514 13187
imp 231 13188
imp 2499 13189
imp 2741 13190
= 276 2024
imp 197 13192
imp 2634 13193
imp 2499 13194
imp 2741 13195
= 276 2102
imp 514 13197
imp 2634 13198
imp 2499 13199
imp 2741 13200
imp 13201 95
imp 13196 13202
imp 13203 95
imp 13204 95
imp 13191 13205
imp 13206 95
imp 13207 95
imp 13186 13208
imp 13209 95
imp 13210 95
imp 13181 13211
* 2272 0
= 276 13213
imp 1445 13214
imp 13212 95
imp 13216 95
imp 13215 13217
= 276 466
imp 2313 13219
= 4360 551
imp 13221 95
all 13222
imp 13223 95
imp 13224 95
imp 4359 13225
imp 13226 95
imp 2319 13227
imp 13228 95
imp 13220 13229
imp 13230 95
imp 3689 232
+ 2800 0
= 13233 1
imp 13234 95
imp 3698 13235
imp 13236 95
imp 13237 95
all 13238
imp 13239 95
imp 3694 13240
imp 13241 95
imp 13232 13242
imp 13243 95
* 603 133
+ 13245 0
= 13246 2102
imp 13247 95
imp 3698 13248
imp 13249 95
imp 13250 95
all 13251
imp 13252 95
imp 3694 13253
imp 13254 95
imp 4020 13255
imp 13256 95
imp 2698 2079
* 1026 276
+ 13259 0
= 13260 2024
imp 13261 95
imp 3724 13262
imp 13263 95
imp 13264 95
all 13265
imp 13266 95
imp 3720 13267
imp 13268 95
imp 13258 13269
imp 13270 95
imp 2698 231
* 1026 118
+ 13273 0
= 13274 1
imp 13275 95
imp 3724 13276
imp 13277 95
imp 13278 95
all 13279
imp 13280 95
imp 3720 13281
imp 13282 95
imp 13272 13283
imp 13284 95
imp 2698 3689
* 1026 603
+ 13287 0
= 13288 2102
imp 13289 95
imp 3724 13290
imp 13291 95
imp 13292 95
all 13293
imp 13294 95
imp 3720 13295
imp 13296 95
imp 13286 13297
imp 13298 95
imp 2079 3011
* 2272 118
= 0 13301
imp 231 13302
imp 1445 3017
imp 7855 13304
imp 2740 13305
imp 1445 3022
imp 7855 13307
imp 2740 13308
imp 2614 3027
imp 7855 13310
imp 2740 13311
imp 2614 3032
imp 7855 13313
imp 2740 13314
imp 13315 95
imp 13312 13316
imp 13317 95
imp 13318 95
imp 13309 13319
imp 13320 95
imp 13321 95
imp 13306 13322
imp 13323 95
imp 13324 95
imp 13303 13325
imp 13326 95
imp 13327 95
imp 13300 13328
imp 13329 95
imp 4942 13330
imp 7853 13331
imp 2336 13332
imp 13299 13333
imp 13285 13334
imp 13271 13335
imp 8226 13336
imp 3742 2078
* 1447 466
+ 13339 0
= 13340 2272
imp 13341 95
imp 3751 13342
imp 13343 95
imp 13344 95
all 13345
imp 13346 95
imp 3747 13347
imp 13348 95
imp 13338 13349
imp 13350 95
= 8367 1
imp 13352 95
imp 3751 13353
imp 13354 95
imp 13355 95
all 13356
imp 13357 95
imp 3747 13358
imp 13359 95
imp 8365 13360
imp 13361 95
imp 3742 2698
* 1447 1026
+ 13364 0
= 13365 2024
imp 13366 95
imp 3751 13367
imp 13368 95
imp 13369 95
all 13370
imp 13371 95
imp 3747 13372
imp 13373 95
imp 13363 13374
imp 13375 95
= 133 276
imp 2313 13377
= 4220 466
imp 13379 95
all 13380
imp 13381 95
imp 13382 95
imp 4208 13383
imp 13384 95
imp 2319 13385
imp 13386 95
imp 13378 13387
imp 13388 95
* 2263 8
= 0 13390
imp 2078 13391
* 3009 133
= 0 13393
imp 1445 13394
imp 232 6501
imp 2079 13396
imp 2741 13397
imp 2806 13398
imp 2652 3016
imp 2079 13400
imp 2741 13401
imp 2806 13402
imp 232 3021
imp 2633 13404
imp 2741 13405
imp 2806 13406
imp 2652 3026
imp 2633 13408
imp 2741 13409
imp 2806 13410
imp 13411 95
imp 13407 13412
imp 13413 95
imp 13414 95
imp 13403 13415
imp 13416 95
imp 13417 95
imp 13399 13418
imp 13419 95
imp 13420 95
imp 13395 13421
imp 13422 95
imp 13423 95
imp 13392 13424
imp 13425 95
imp 5049 13426
imp 2733 13427
imp 13389 13428
imp 13376 13429
imp 13362 13430
imp 13351 13431
imp 8336 13432
all 13433
imp 3769 2610
* 2102 551
+ 13436 0
= 13437 3009
imp 13438 95
imp 3778 13439
imp 13440 95
imp 13441 95
all 13442
imp 13443 95
imp 3774 13444
imp 13445 95
imp 13435 13446
imp 13447 95
= 8474 1
imp 13449 95
imp 3778 13450
imp 13451 95
imp 13452 95
all 13453
imp 13454 95
imp 3774 13455
imp 13456 95
imp 8472 13457
imp 13458 95
imp 3769 3742
* 2102 1447
+ 13461 0
= 13462 2272
imp 13463 95
imp 3778 13464
imp 13465 95
imp 13466 95
all 13467
imp 13468 95
imp 3774 13469
imp 13470 95
imp 13460 13471
imp 13472 95
* 3671 8
= 0 13474
imp 2610 13475
* 2263 20
= 0 13477
imp 2079 13478
imp 232 6536
imp 231 13480
imp 2740 13481
imp 6228 13482
imp 2652 6501
imp 231 13484
imp 2740 13485
imp 6228 13486
imp 2634 3017
imp 2740 13488
imp 6228 13489
imp 2634 3022
imp 2740 13491
imp 6228 13492
imp 13493 95
imp 13490 13494
imp 13495 95
imp 13496 95
imp 13487 13497
imp 13498 95
imp 13499 95
imp 13483 13500
imp 13501 95
imp 13502 95
imp 13479 13503
imp 13504 95
imp 13505 95
imp 13476 13506
imp 13507 95
imp 5157 13508
imp 2996 13509
imp 8391 13510
imp 13473 13511
imp 13459 13512
imp 13448 13513
imp 8457 13514
all 13515
all 13516
= 6423 8517
imp 13518 95
all 13519
imp 13520 95
+ 8522 3009
= 20 13522
imp 13523 95
all 13524
imp 13525 95
imp 13526 95
imp 13521 13527
imp 13528 95
imp 13529 95
imp 8515 13530
imp 13531 95
imp 13532 95
imp 461 13533
imp 13534 95
imp 13535 95
all 13536
imp 13537 95
imp 13538 95
all 13539
imp 13540 95
imp 4454 3689
= 234 2024
imp 13543 95
all 13544
imp 13545 95
= 10 2272
imp 13547 95
all 13548
imp 13549 95
* 2024 603
+ 13551 0
= 13552 2263
imp 13553 95
imp 13550 13554
imp 13555 95
imp 13556 95
all 13557
imp 13558 95
imp 13546 13559
imp 13560 95
imp 13542 13561
imp 13562 95
imp 4454 2078
* 2024 466
+ 13565 0
= 13566 1
imp 13567 95
imp 13550 13568
imp 13569 95
imp 13570 95
all 13571
imp 13572 95
imp 13546 13573
imp 13574 95
imp 13564 13575
imp 13576 95
imp 4454 1445
* 2024 133
+ 13579 0
= 13580 3009
imp 13581 95
imp 13550 13582
imp 13583 95
imp 13584 95
all 13585
imp 13586 95
imp 13546 13587
imp 13588 95
imp 13578 13589
imp 13590 95
* 4753 8
= 0 13592
imp 3689 13593
* 3671 20
= 0 13595
imp 2078 13596
= 0 4809
imp 232 13598
imp 231 13599
imp 2806 13600
imp 5676 13601
imp 2652 6536
imp 231 13603
imp 2806 13604
imp 5676 13605
imp 2634 13396
imp 2806 13607
imp 5676 13608
imp 2634 13400
imp 2806 13610
imp 5676 13611
imp 13612 95
imp 13609 13613
imp 13614 95
imp 13615 95
imp 13606 13616
imp 13617 95
imp 13618 95
imp 13602 13619
imp 13620 95
imp 13621 95
imp 13597 13622
imp 13623 95
imp 13624 95
imp 13594 13625
imp 13626 95
imp 3008 13627
imp 8266 13628
imp 5700 13629
imp 13591 13630
imp 13577 13631
imp 13563 13632
imp 13541 13633
all 13634
all 13635
all 13636
= 175 4809
imp 13638 95
all 13639
imp 13640 95
imp 13641 2044
all 13642
all 13643
* 7272 8
s 13645
= 7247 13646
imp 13647 95
all 13648
imp 13649 95
* 0 13646
+ 13651 2263
= 20 13652
imp 13653 95
all 13654
imp 13655 95
imp 13656 95
imp 13650 13657
imp 13658 95
imp 13659 95
imp 13644 13660
imp 13661 95
imp 13662 95
imp 461 13663
imp 13664 95
imp 13665 95
all 13666
imp 13667 95
imp 13668 95
all 13669
imp 13670 95
imp 4527 2698
= 234 2272
imp 13673 95
all 13674
imp 13675 95
= 10 3009
imp 13677 95
all 13678
imp 13679 95
* 2272 1026
+ 13681 0
= 13682 3671
imp 13683 95
imp 13680 13684
imp 13685 95
imp 13686 95
all 13687
imp 13688 95
imp 13676 13689
imp 13690 95
imp 13672 13691
imp 13692 95
imp 4527 2079
* 2272 276
+ 13695 0
= 13696 1
imp 13697 95
imp 13680 13698
imp 13699 95
imp 13700 95
all 13701
imp 13702 95
imp 13676 13703
imp 13704 95
imp 13694 13705
imp 13706 95
imp 4527 1445
* 2272 133
+ 13709 0
= 13710 2263
imp 13711 95
imp 13680 13712
imp 13713 95
imp 13714 95
all 13715
imp 13716 95
imp 13676 13717
imp 13718 95
imp 13708 13719
imp 13720 95
= 20 603
imp 2313 13722
= 2705 1026
imp 13724 95
all 13725
imp 13726 95
imp 13727 95
imp 2704 13728
imp 13729 95
imp 2319 13730
imp 13731 95
imp 13723 13732
imp 13733 95
* 4809 8
= 0 13735
imp 2698 13736
* 4753 20
= 0 13738
imp 2079 13739
= 0 4812
imp 232 13741
imp 231 13742
imp 2740 13743
imp 4328 13744
imp 2652 13598
imp 231 13746
imp 2740 13747
imp 4328 13748
imp 2634 13480
imp 2740 13750
imp 4328 13751
imp 2634 13484
imp 2740 13753
imp 4328 13754
imp 13755 95
imp 13752 13756
imp 13757 95
imp 13758 95
imp 13749 13759
imp 13760 95
imp 13761 95
imp 13745 13762
imp 13763 95
imp 13764 95
imp 13740 13765
imp 13766 95
imp 13767 95
imp 13737 13768
imp 13769 95
imp 3008 13770
imp 2996 13771
imp 13734 13772
imp 13721 13773
imp 13707 13774
imp 13693 13775
imp 13671 13776
all 13777
all 13778
all 13779
all 13780
= 175 4812
imp 13782 95
all 13783
imp 13784 95
imp 13785 2044
all 13786
all 13787
s 4753
* 13789 8
s 13790
= 7273 13791
imp 13792 95
all 13793
imp 13794 95
* 0 13791
+ 13796 3671
= 20 13797
imp 13798 95
all 13799
imp 13800 95
imp 13801 95
imp 13795 13802
imp 13803 95
imp 13804 95
imp 13788 13805
imp 13806 95
imp 13807 95
imp 461 13808
imp 13809 95
imp 13810 95
all 13811
imp 13812 95
imp 13813 95
all 13814
imp 13815 95
imp 3849 2078
= 234 3009
imp 13818 95
all 13819
imp 13820 95
= 10 2263
imp 13822 95
all 13823
imp 13824 95
* 3009 466
+ 13826 0
= 13827 4753
imp 13828 95
imp 13825 13829
imp 13830 95
imp 13831 95
all 13832
imp 13833 95
imp 13821 13834
imp 13835 95
imp 13817 13836
imp 13837 95
imp 3849 2079
* 3009 276
+ 13840 0
= 13841 1
imp 13842 95
imp 13825 13843
imp 13844 95
imp 13845 95
all 13846
imp 13847 95
imp 13821 13848
imp 13849 95
imp 13839 13850
imp 13851 95
imp 3849 1445
+ 13393 0
= 13854 3671
imp 13855 95
imp 13825 13856
imp 13857 95
imp 13858 95
all 13859
imp 13860 95
imp 13821 13861
imp 13862 95
imp 13853 13863
imp 13864 95
* 4812 8
= 0 13866
imp 2078 13867
* 4809 20
= 0 13869
imp 2079 13870
= 0 4850
imp 232 13872
imp 231 13873
imp 2740 13874
imp 2806 13875
imp 2652 13741
imp 231 13877
imp 2740 13878
imp 2806 13879
imp 2634 13599
imp 2740 13881
imp 2806 13882
imp 2634 13603
imp 2740 13884
imp 2806 13885
imp 13886 95
imp 13883 13887
imp 13888 95
imp 13889 95
imp 13880 13890
imp 13891 95
imp 13892 95
imp 13876 13893
imp 13894 95
imp 13895 95
imp 13871 13896
imp 13897 95
imp 13898 95
imp 13868 13899
imp 13900 95
imp 3008 13901
imp 2996 13902
imp 2983 13903
imp 13865 13904
imp 13852 13905
imp 13838 13906
imp 13816 13907
all 13908
all 13909
all 13910
all 13911
all 13912
= 175 4850
imp 13914 95
all 13915
imp 13916 95
imp 13917 2044
all 13918
all 13919
* 4810 8
s 13921
= 2896 13922
imp 13923 95
all 13924
imp 13925 95
* 0 13922
+ 13927 1026
= 20 13928
imp 13929 95
all 13930
imp 13931 95
imp 13932 95
imp 13926 13933
imp 13934 95
imp 13935 95
imp 13920 13936
imp 13937 95
imp 13938 95
imp 461 13939
imp 13940 95
imp 13941 95
all 13942
imp 13943 95
imp 13944 95
all 13945
imp 13946 95
= 2931 4809
imp 13948 95
imp 2929 13949
imp 13950 95
imp 13951 95
all 13952
imp 13953 95
imp 2925 13954
imp 13955 95
imp 2921 13956
imp 13957 95
= 2959 4753
imp 13959 95
imp 2929 13960
imp 13961 95
imp 13962 95
all 13963
imp 13964 95
imp 2925 13965
imp 13966 95
imp 2957 13967
imp 13968 95
* 4850 8
= 0 13970
imp 2078 13971
* 4812 20
= 0 13973
imp 2079 13974
= 0 4760
imp 232 13976
imp 231 13977
imp 2740 13978
imp 2806 13979
imp 2652 13872
imp 231 13981
imp 2740 13982
imp 2806 13983
imp 2634 13742
imp 2740 13985
imp 2806 13986
imp 2634 13746
imp 2740 13988
imp 2806 13989
imp 13990 95
imp 13987 13991
imp 13992 95
imp 13993 95
imp 13984 13994
imp 13995 95
imp 13996 95
imp 13980 13997
imp 13998 95
imp 13999 95
imp 13975 14000
imp 14001 95
imp 14002 95
imp 13972 14003
imp 14004 95
imp 3008 14005
imp 2996 14006
imp 2983 14007
imp 13969 14008
imp 3143 14009
imp 13958 14010
imp 13947 14011
all 14012
all 14013
all 14014
all 14015
all 14016
all 14017
= 2931 4812
imp 14019 95
imp 2929 14020
imp 14021 95
imp 14022 95
all 14023
imp 14024 95
imp 2925 14025
imp 14026 95
imp 2921 14027
imp 14028 95
= 2959 4809
imp 14030 95
imp 2929 14031
imp 14032 95
imp 14033 95
all 14034
imp 14035 95
imp 2925 14036
imp 14037 95
imp 2957 14038
imp 14039 95
* 4760 8
= 0 14041
imp 2078 14042
* 4850 20
= 0 14044
imp 2079 14045
= 0 4841
imp 232 14047
imp 231 14048
imp 2740 14049
imp 2806 14050
imp 2652 13976
imp 231 14052
imp 2740 14053
imp 2806 14054
imp 2634 13873
imp 2740 14056
imp 2806 14057
imp 2634 13877
imp 2740 14059
imp 2806 14060
imp 14061 95
imp 14058 14062
imp 14063 95
imp 14064 95
imp 14055 14065
imp 14066 95
imp 14067 95
imp 14051 14068
imp 14069 95
imp 14070 95
imp 14046 14071
imp 14072 95
imp 14073 95
imp 14043 14074
imp 14075 95
imp 3008 14076
imp 2996 14077
imp 2983 14078
imp 14040 14079
imp 3143 14080
imp 14029 14081
imp 2920 14082
all 14083
all 14084
all 14085
all 14086
all 14087
all 14088
all 14089
spec 14090 603 3500
spec 14018 551 14091
spec 13913 118 14092
spec 13781 8 14093
spec 13637 466 14094
spec 13517 20 14095
spec 13434 0 14096
spec 13337 276 14097
mp 8154 14098 3500
imp 197 2079
+ 1189 0
= 14101 2024
imp 14102 95
imp 270 14103
imp 14104 95
imp 14105 95
all 14106
imp 14107 95
imp 264 14108
imp 14109 95
imp 14100 14110
imp 14111 95
= 4424 8129
imp 14113 95
all 14114
imp 14115 95
+ 8134 551
= 20 14117
imp 14118 95
all 14119
imp 14120 95
imp 14121 95
imp 14116 14122
imp 14123 95
imp 14124 95
imp 8126 14125
imp 14126 95
imp 14127 95
imp 461 14128
imp 14129 95
imp 14130 95
all 14131
imp 14132 95
imp 14133 95
all 14134
imp 14135 95
= 2049 8201
imp 14137 95
all 14138
imp 14139 95
+ 8206 603
= 20 14141
imp 14142 95
all 14143
imp 14144 95
imp 14145 95
imp 14140 14146
imp 14147 95
imp 14148 95
imp 8198 14149
imp 14150 95
imp 14151 95
imp 461 14152
imp 14153 95
imp 14154 95
all 14155
imp 14156 95
imp 14157 95
all 14158
imp 14159 95
= 298 8201
imp 14161 95
all 14162
imp 14163 95
+ 8206 118
= 20 14165
imp 14166 95
all 14167
imp 14168 95
imp 14169 95
imp 14164 14170
imp 14171 95
imp 14172 95
imp 8198 14173
imp 14174 95
imp 14175 95
imp 461 14176
imp 14177 95
imp 14178 95
all 14179
imp 14180 95
imp 14181 95
all 14182
imp 14183 95
imp 14184 10375
imp 14160 14185
= 275 8311
imp 14187 95
all 14188
imp 14189 95
+ 8316 133
= 20 14191
imp 14192 95
all 14193
imp 14194 95
imp 14195 95
imp 14190 14196
imp 14197 95
imp 14198 95
imp 8307 14199
imp 14200 95
imp 14201 95
imp 461 14202
imp 14203 95
imp 14204 95
all 14205
imp 14206 95
imp 14207 95
all 14208
imp 14209 95
= 298 8311
imp 14211 95
all 14212
imp 14213 95
+ 8316 118
= 20 14215
imp 14216 95
all 14217
imp 14218 95
imp 14219 95
imp 14214 14220
imp 14221 95
imp 14222 95
imp 8307 14223
imp 14224 95
imp 14225 95
imp 461 14226
imp 14227 95
imp 14228 95
all 14229
imp 14230 95
imp 14231 95
all 14232
imp 14233 95
imp 14234 110
imp 14210 14235
all 14236
spec 7404 603 7405
spec 14237 133 14238
spec 14186 551 14239
mp 14136 14240 3500
mp 8154 14241 3500
subst 14112 133 551 14242 3500
mp 13257 14099 14243
mp 13244 14244 3500
mp 8182 14245 3500
mp 7908 14246 3500
mp 2389 14247 3500
mp 13231 14248 3500
mp 13216 3500 3500
intro 14250
intro 14251
mp 13218 14249 14252
intro 14253
dne 14254
mp 13181 3500 3500
intro 14256
intro 14257
mp 13212 14255 14258
intro 14259
dne 14260
= 3726 1
imp 14262 95
imp 3724 14263
imp 14264 95
imp 14265 95
all 14266
imp 14267 95
imp 3720 14268
imp 14269 95
imp 3716 14270
imp 14271 95
imp 14272 197
spec 1874 551 3500
spec 14273 8 14274
mp 13244 14275 3500
mp 232 14261 14276
subst 13173 13174 20 13179 14277
mp 3715 3500 14278
intro 14279
gen 14280
mp 7797 7799 14281
intro 14282
dne 14283
mp 3688 3500 14284
intro 14285
gen 14286
mp 13167 13172 14287
intro 14288
dne 14289
intro 14290
intro 14291
intro 14292
intro 14293
intro 14294
intro 14295
gen 14296
gen 14297
gen 14298
gen 14299
gen 14300
gen 14301
gen 14302
mp 13152 13154 14303
intro 14304
intro 14305
gen 14306
gen 14307
gen 14308
gen 14309
gen 14310
gen 14311
mp 3203 13129 14312
intro 14313
= 3657 2024
imp 14315 95
imp 2929 14316
imp 14317 95
imp 14318 95
all 14319
imp 14320 95
imp 2925 14321
imp 14322 95
imp 3656 14323
imp 14324 95
imp 14325 95
all 14326
= 226 2272
imp 14328 95
imp 225 14329
imp 14330 95
imp 14331 95
all 14332
imp 14333 95
imp 695 14334
imp 14335 95
imp 1235 14336
imp 14337 95
imp 14338 95
all 14339
imp 14340 95
spec 1243 1447 3500
spec 14341 276 14342
= 3700 2024
imp 14344 95
imp 3698 14345
imp 14346 95
imp 14347 95
all 14348
imp 14349 95
imp 3694 14350
imp 14351 95
imp 3690 14352
imp 14353 95
imp 14354 95
all 14355
spec 14341 466 14342
imp 2313 1264
= 2378 118
imp 14359 95
all 14360
imp 14361 95
imp 14362 95
imp 2377 14363
imp 14364 95
imp 2319 14365
imp 14366 95
imp 14358 14367
imp 14368 95
imp 14369 95
all 14370
imp 232 1245
= 1266 133
imp 14373 95
all 14374
imp 14375 95
imp 14376 95
imp 270 14377
imp 14378 95
imp 695 14379
imp 14380 95
imp 14372 14381
imp 14382 95
imp 14383 95
all 14384
imp 14385 95
spec 1281 8 3500
spec 14386 445 14387
= 133 13592
imp 231 14389
* 3671 0
= 133 14391
imp 1445 14392
= 133 4809
imp 232 14394
imp 197 14395
imp 2741 14396
imp 7855 14397
= 133 4753
imp 2652 14399
imp 197 14400
imp 2741 14401
imp 7855 14402
= 133 3671
imp 232 14404
imp 514 14405
imp 2741 14406
imp 7855 14407
= 133 2263
imp 2652 14409
imp 514 14410
imp 2741 14411
imp 7855 14412
imp 14413 95
imp 14408 14414
imp 14415 95
imp 14416 95
imp 14403 14417
imp 14418 95
imp 14419 95
imp 14398 14420
imp 14421 95
imp 14422 95
imp 14393 14423
imp 14424 95
imp 14425 95
imp 14390 14426
imp 14427 95
* 4753 0
= 551 14429
imp 1445 14430
= 551 13474
imp 231 14432
= 551 4809
imp 197 14434
imp 232 14435
imp 7855 14436
imp 2741 14437
= 551 4753
imp 514 14439
imp 232 14440
imp 7855 14441
imp 2741 14442
= 551 3671
imp 197 14444
imp 2652 14445
imp 7855 14446
imp 2741 14447
= 551 2263
imp 514 14449
imp 2652 14450
imp 7855 14451
imp 2741 14452
imp 14453 95
imp 14448 14454
imp 14455 95
imp 14456 95
imp 14443 14457
imp 14458 95
imp 14459 95
imp 14438 14460
imp 14461 95
imp 14462 95
imp 14433 14463
imp 14464 95
imp 14465 95
imp 14431 14466
imp 14467 95
= 4753 3671
= 4809 4753
= 603 13735
imp 2079 14471
= 603 13738
imp 1445 14473
= 603 4812
imp 232 14475
imp 231 14476
imp 2741 14477
imp 2740 14478
= 603 4809
imp 2652 14480
imp 231 14481
imp 2741 14482
imp 2740 14483
= 603 4753
imp 232 14485
imp 2634 14486
imp 2741 14487
imp 2740 14488
= 603 3671
imp 2652 14490
imp 2634 14491
imp 2741 14492
imp 2740 14493
imp 14494 95
imp 14489 14495
imp 14496 95
imp 14497 95
imp 14484 14498
imp 14499 95
imp 14500 95
imp 14479 14501
imp 14502 95
imp 14503 95
imp 14474 14504
imp 14505 95
imp 14506 95
imp 14472 14507
imp 14508 95
imp 1445 13870
imp 2079 13593
imp 231 13741
imp 232 14512
imp 2740 14513
imp 2741 14514
imp 2634 13598
imp 232 14516
imp 2740 14517
imp 2741 14518
imp 231 6536
imp 2652 14520
imp 2740 14521
imp 2741 14522
imp 2634 6501
imp 2652 14524
imp 2740 14525
imp 2741 14526
imp 14527 95
imp 14523 14528
imp 14529 95
imp 14530 95
imp 14519 14531
imp 14532 95
imp 14533 95
imp 14515 14534
imp 14535 95
imp 14536 95
imp 14511 14537
imp 14538 95
imp 14539 95
imp 14510 14540
imp 14541 95
= 603 0
imp 14542 14543
imp 14509 14544
imp 1637 14545
imp 1314 14546
imp 14470 14547
= 4812 4809
= 8 13973
imp 2078 14550
* 4809 118
= 8 14552
imp 2079 14553
= 8 4850
imp 231 14555
imp 1445 14556
imp 2740 14557
imp 2806 14558
= 8 4812
imp 2634 14560
imp 1445 14561
imp 2740 14562
imp 2806 14563
= 8 4809
imp 231 14565
imp 2614 14566
imp 2740 14567
imp 2806 14568
= 8 4753
imp 2634 14570
imp 2614 14571
imp 2740 14572
imp 2806 14573
imp 14574 95
imp 14569 14575
imp 14576 95
imp 14577 95
imp 14564 14578
imp 14579 95
imp 14580 95
imp 14559 14581
imp 14582 95
imp 14583 95
imp 14554 14584
imp 14585 95
imp 14586 95
imp 14551 14587
imp 14588 95
* 4812 118
= 0 14590
imp 2079 14591
imp 2078 13870
imp 1445 13872
imp 231 14594
imp 2806 14595
imp 2740 14596
imp 2614 13741
imp 231 14598
imp 2806 14599
imp 2740 14600
imp 1445 13598
imp 2634 14602
imp 2806 14603
imp 2740 14604
imp 2614 6536
imp 2634 14606
imp 2806 14607
imp 2740 14608
imp 14609 95
imp 14605 14610
imp 14611 95
imp 14612 95
imp 14601 14613
imp 14614 95
imp 14615 95
imp 14597 14616
imp 14617 95
imp 14618 95
imp 14593 14619
imp 14620 95
imp 14621 95
imp 14592 14622
imp 14623 95
imp 14624 110
imp 14589 14625
imp 1314 14626
imp 1691 14627
imp 14549 14628
all 14629
= 4850 4812
= 8 14044
imp 2610 14632
* 4812 133
= 8 14634
imp 2078 14635
= 8 4760
imp 231 14637
imp 2079 14638
imp 2806 14639
imp 6228 14640
imp 2634 14555
imp 2079 14642
imp 2806 14643
imp 6228 14644
imp 231 14560
imp 2633 14646
imp 2806 14647
imp 6228 14648
imp 2634 14565
imp 2633 14650
imp 2806 14651
imp 6228 14652
imp 14653 95
imp 14649 14654
imp 14655 95
imp 14656 95
imp 14645 14657
imp 14658 95
imp 14659 95
imp 14641 14660
imp 14661 95
imp 14662 95
imp 14636 14663
imp 14664 95
imp 14665 95
imp 14633 14666
imp 14667 95
= 0 5242
imp 2078 14669
imp 2610 13974
imp 2079 13976
imp 231 14672
imp 6228 14673
imp 2806 14674
imp 2633 13872
imp 231 14676
imp 6228 14677
imp 2806 14678
imp 2079 13741
imp 2634 14680
imp 6228 14681
imp 2806 14682
imp 2633 13598
imp 2634 14684
imp 6228 14685
imp 2806 14686
imp 14687 95
imp 14683 14688
imp 14689 95
imp 14690 95
imp 14679 14691
imp 14692 95
imp 14693 95
imp 14675 14694
imp 14695 95
imp 14696 95
imp 14671 14697
imp 14698 95
imp 14699 95
imp 14670 14700
imp 14701 95
imp 14702 110
imp 14668 14703
imp 1314 14704
imp 1443 14705
imp 14631 14706
all 14707
all 14708
= 4760 4850
* 4760 20
= 8 14711
imp 3689 14712
* 4850 118
= 8 14714
imp 2610 14715
= 8 4841
imp 231 14717
imp 1445 14718
imp 6228 14719
imp 5676 14720
imp 2634 14637
imp 1445 14722
imp 6228 14723
imp 5676 14724
imp 2614 14556
imp 6228 14726
imp 5676 14727
imp 2614 14561
imp 6228 14729
imp 5676 14730
imp 14731 95
imp 14728 14732
imp 14733 95
imp 14734 95
imp 14725 14735
imp 14736 95
imp 14737 95
imp 14721 14738
imp 14739 95
imp 14740 95
imp 14716 14741
imp 14742 95
imp 14743 95
imp 14713 14744
imp 14745 95
* 4760 118
= 0 14747
imp 2610 14748
imp 3689 14045
imp 1445 14047
imp 231 14751
imp 5676 14752
imp 6228 14753
imp 2614 13976
imp 231 14755
imp 5676 14756
imp 6228 14757
imp 2634 14594
imp 5676 14759
imp 6228 14760
imp 2634 14598
imp 5676 14762
imp 6228 14763
imp 14764 95
imp 14761 14765
imp 14766 95
imp 14767 95
imp 14758 14768
imp 14769 95
imp 14770 95
imp 14754 14771
imp 14772 95
imp 14773 95
imp 14750 14774
imp 14775 95
imp 14776 95
imp 14749 14777
imp 14778 95
imp 14779 110
imp 14746 14780
imp 1314 14781
imp 1691 14782
imp 14710 14783
all 14784
all 14785
all 14786
= 4841 4760
* 4841 20
= 8 14789
imp 2698 14790
= 8 14747
imp 2079 14792
= 8 4775
imp 231 14794
imp 1445 14795
imp 2740 14796
imp 4328 14797
imp 2634 14717
imp 1445 14799
imp 2740 14800
imp 4328 14801
imp 2614 14638
imp 2740 14803
imp 4328 14804
imp 2614 14642
imp 2740 14806
imp 4328 14807
imp 14808 95
imp 14805 14809
imp 14810 95
imp 14811 95
imp 14802 14812
imp 14813 95
imp 14814 95
imp 14798 14815
imp 14816 95
imp 14817 95
imp 14793 14818
imp 14819 95
imp 14820 95
imp 14791 14821
imp 14822 95
* 4841 118
= 0 14824
imp 2079 14825
= 0 14711
imp 2698 14827
= 0 4775
imp 1445 14829
imp 231 14830
imp 4328 14831
imp 2740 14832
imp 2614 14047
imp 231 14834
imp 4328 14835
imp 2740 14836
imp 1445 13976
imp 2634 14838
imp 4328 14839
imp 2740 14840
imp 2614 13872
imp 2634 14842
imp 4328 14843
imp 2740 14844
imp 14845 95
imp 14841 14846
imp 14847 95
imp 14848 95
imp 14837 14849
imp 14850 95
imp 14851 95
imp 14833 14852
imp 14853 95
imp 14854 95
imp 14828 14855
imp 14856 95
imp 14857 95
imp 14826 14858
imp 14859 95
imp 14860 110
imp 14823 14861
imp 1314 14862
imp 1691 14863
imp 14788 14864
all 14865
all 14866
all 14867
all 14868
= 4775 4841
* 4775 20
= 8 14871
imp 2078 14872
= 8 14824
imp 2079 14874
= 8 4790
imp 231 14876
imp 1445 14877
imp 2740 14878
imp 2806 14879
imp 2634 14794
imp 1445 14881
imp 2740 14882
imp 2806 14883
imp 2614 14718
imp 2740 14885
imp 2806 14886
imp 2614 14722
imp 2740 14888
imp 2806 14889
imp 14890 95
imp 14887 14891
imp 14892 95
imp 14893 95
imp 14884 14894
imp 14895 95
imp 14896 95
imp 14880 14897
imp 14898 95
imp 14899 95
imp 14875 14900
imp 14901 95
imp 14902 95
imp 14873 14903
imp 14904 95
* 4775 118
= 0 14906
imp 2079 14907
= 0 14789
imp 2078 14909
= 0 4790
imp 1445 14911
imp 231 14912
imp 2806 14913
imp 2740 14914
imp 2614 14829
imp 231 14916
imp 2806 14917
imp 2740 14918
imp 2634 14751
imp 2806 14920
imp 2740 14921
imp 2634 14755
imp 2806 14923
imp 2740 14924
imp 14925 95
imp 14922 14926
imp 14927 95
imp 14928 95
imp 14919 14929
imp 14930 95
imp 14931 95
imp 14915 14932
imp 14933 95
imp 14934 95
imp 14910 14935
imp 14936 95
imp 14937 95
imp 14908 14938
imp 14939 95
imp 14940 110
imp 14905 14941
imp 1314 14942
imp 1691 14943
imp 14870 14944
all 14945
all 14946
all 14947
all 14948
all 14949
= 4790 4775
* 4790 20
= 8 14952
imp 2078 14953
= 8 14906
imp 2079 14955
= 8 4891
imp 231 14957
imp 1445 14958
imp 2740 14959
imp 2806 14960
imp 2634 14876
imp 1445 14962
imp 2740 14963
imp 2806 14964
imp 2614 14795
imp 2740 14966
imp 2806 14967
imp 14968 2827
imp 14969 95
imp 14970 95
imp 14965 14971
imp 14972 95
imp 14973 95
imp 14961 14974
imp 14975 95
imp 14976 95
imp 14956 14977
imp 14978 95
imp 14979 95
imp 14954 14980
imp 14981 95
* 4790 118
= 0 14983
imp 2079 14984
= 0 14871
imp 2078 14986
= 0 4891
imp 1445 14988
imp 231 14989
imp 2806 14990
imp 2740 14991
imp 2614 14911
imp 231 14993
imp 2806 14994
imp 2740 14995
imp 2634 14830
imp 2806 14997
imp 2740 14998
imp 14999 2865
imp 15000 95
imp 15001 95
imp 14996 15002
imp 15003 95
imp 15004 95
imp 14992 15005
imp 15006 95
imp 15007 95
imp 14987 15008
imp 15009 95
imp 15010 95
imp 14985 15011
imp 15012 95
imp 15013 110
imp 14982 15014
imp 1314 15015
imp 1691 15016
imp 14951 15017
all 15018
all 15019
all 15020
all 15021
all 15022
all 15023
= 4891 551
* 4891 20
= 8 15026
imp 2078 15027
= 8 4998
imp 231 15029
imp 1445 15030
imp 2740 15031
imp 2806 15032
imp 2634 14957
imp 1445 15034
imp 2740 15035
imp 2806 15036
imp 15037 2830
imp 15038 95
imp 15039 95
imp 15033 15040
imp 15041 95
imp 15042 95
imp 2805 15043
imp 15044 95
imp 15045 95
imp 15028 15046
imp 15047 95
* 4891 118
= 0 15049
imp 2079 15050
= 0 4998
imp 1445 15052
imp 231 15053
imp 2806 15054
imp 2740 15055
imp 2614 14988
imp 231 15057
imp 2806 15058
imp 2740 15059
imp 15060 2868
imp 15061 95
imp 15062 95
imp 15056 15063
imp 15064 95
imp 15065 95
imp 2847 15066
imp 15067 95
imp 15068 95
imp 15051 15069
imp 15070 95
imp 15071 110
imp 15048 15072
imp 1314 15073
imp 1691 15074
imp 15025 15075
all 15076
all 15077
all 15078
all 15079
all 15080
all 15081
all 15082
= 8 5106
imp 231 15084
imp 1445 15085
imp 2740 15086
imp 2806 15087
imp 15088 2833
imp 15089 95
imp 15090 95
imp 2805 15091
imp 15092 95
imp 15093 95
imp 2802 15094
imp 15095 95
= 0 5106
imp 1445 15097
imp 231 15098
imp 2806 15099
imp 2740 15100
imp 15101 2871
imp 15102 95
imp 15103 95
imp 2847 15104
imp 15105 95
imp 15106 95
imp 2844 15107
imp 15108 95
imp 15109 110
imp 15096 15110
imp 1314 15111
imp 1691 15112
imp 2799 15113
all 15114
all 15115
all 15116
all 15117
all 15118
all 15119
all 15120
all 15121
spec 2893 4809 3500
spec 15122 4753 15123
spec 15083 3671 15124
spec 15024 2263 15125
spec 14950 118 15126
spec 14869 20 15127
spec 14787 8 15128
spec 14709 0 15129
spec 14630 551 15130
spec 14548 133 15131
mp 14469 15132 3500
= 298 9
imp 15134 95
all 15135
imp 15136 95
imp 15137 127
spec 718 8 3500
spec 15138 57 15139
mp 2730 3500 3500
intro 15141
intro 15142
mp 2732 3500 15143
intro 15144
dne 15145
mp 2319 15146 4239
mp 2721 3500 3500
intro 15148
intro 15149
mp 2728 15147 15150
intro 15151
dne 15152
mp 2721 15140 15153
mp 1637 15133 15154
mp 14366 3500 3500
intro 15156
intro 15157
mp 14368 3500 15158
intro 15159
dne 15160
mp 2319 15161 4239
mp 14364 15162 8658
intro 15163
dne 15164
mp 2377 8648 15165
mp 1810 15155 15166
= 551 603
imp 2313 15168
= 2049 445
imp 15170 95
all 15171
imp 15172 95
+ 2324 603
= 15174 1026
imp 15175 95
all 15176
imp 15177 95
imp 15178 95
imp 15173 15179
imp 15180 95
imp 2319 15181
imp 15182 95
imp 15169 15183
imp 15184 95
= 13365 2272
imp 15186 95
imp 3751 15187
imp 15188 95
imp 15189 95
all 15190
imp 15191 95
imp 3747 15192
imp 15193 95
imp 13363 15194
imp 15195 95
imp 3742 231
* 1447 118
+ 15198 0
= 15199 3009
imp 15200 95
imp 3751 15201
imp 15202 95
imp 15203 95
all 15204
imp 15205 95
imp 3747 15206
imp 15207 95
imp 15197 15208
imp 15209 95
= 8367 2263
imp 15211 95
imp 3751 15212
imp 15213 95
imp 15214 95
all 15215
imp 15216 95
imp 3747 15217
imp 15218 95
imp 8365 15219
imp 15220 95
= 8474 3671
imp 15222 95
imp 3778 15223
imp 15224 95
imp 15225 95
all 15226
imp 15227 95
imp 3774 15228
imp 15229 95
imp 8472 15230
imp 15231 95
= 8488 2263
imp 15233 95
imp 3778 15234
imp 15235 95
imp 15236 95
all 15237
imp 15238 95
imp 3774 15239
imp 15240 95
imp 8486 15241
imp 15242 95
= 13462 3009
imp 15244 95
imp 3778 15245
imp 15246 95
imp 15247 95
all 15248
imp 15249 95
imp 3774 15250
imp 15251 95
imp 13460 15252
imp 15253 95
imp 2079 13736
imp 1445 13739
imp 2741 13743
imp 2740 15257
imp 2741 13747
imp 2740 15259
imp 2741 13750
imp 2740 15261
imp 2741 13753
imp 2740 15263
imp 15264 95
imp 15262 15265
imp 15266 95
imp 15267 95
imp 15260 15268
imp 15269 95
imp 15270 95
imp 15258 15271
imp 15272 95
imp 15273 95
imp 15256 15274
imp 15275 95
imp 15276 95
imp 15255 15277
imp 15278 95
imp 5157 15279
imp 2733 15280
imp 2716 15281
imp 15254 15282
imp 15243 15283
imp 15232 15284
imp 8457 15285
= 13566 4753
imp 15287 95
imp 13550 15288
imp 15289 95
imp 15290 95
all 15291
imp 15292 95
imp 13546 15293
imp 15294 95
imp 13564 15295
imp 15296 95
imp 4454 2079
* 2024 276
+ 15299 0
= 15300 3671
imp 15301 95
imp 13550 15302
imp 15303 95
imp 15304 95
all 15305
imp 15306 95
imp 13546 15307
imp 15308 95
imp 15298 15309
imp 15310 95
imp 4454 3769
* 2024 2102
+ 15313 0
= 15314 2263
imp 15315 95
imp 13550 15316
imp 15317 95
imp 15318 95
all 15319
imp 15320 95
imp 13546 15321
imp 15322 95
imp 15312 15323
imp 15324 95
= 118 276
imp 2313 15326
= 2325 466
imp 15328 95
all 15329
imp 15330 95
imp 15331 95
imp 2323 15332
imp 15333 95
imp 2319 15334
imp 15335 95
imp 15327 15336
imp 15337 95
imp 2313 3161
= 2378 2102
imp 15340 95
all 15341
imp 15342 95
imp 15343 95
imp 2377 15344
imp 15345 95
imp 2319 15346
imp 15347 95
imp 15339 15348
imp 15349 95
= 0 14552
imp 2079 15351
imp 1445 13873
imp 2740 15353
imp 2806 15354
imp 1445 13877
imp 2740 15356
imp 2806 15357
imp 2614 13599
imp 2740 15359
imp 2806 15360
imp 2614 13603
imp 2740 15362
imp 2806 15363
imp 15364 95
imp 15361 15365
imp 15366 95
imp 15367 95
imp 15358 15368
imp 15369 95
imp 15370 95
imp 15355 15371
imp 15372 95
imp 15373 95
imp 15352 15374
imp 15375 95
imp 15376 95
imp 13868 15377
imp 15378 95
imp 15350 15379
imp 2996 15380
imp 15338 15381
imp 15325 15382
imp 15311 15383
imp 15297 15384
imp 13541 15385
all 15386
imp 4527 2610
* 2272 551
+ 15389 0
= 15390 4809
imp 15391 95
imp 13680 15392
imp 15393 95
imp 15394 95
all 15395
imp 15396 95
imp 13676 15397
imp 15398 95
imp 15388 15399
imp 15400 95
imp 4527 2078
* 2272 466
+ 15403 0
= 15404 4753
imp 15405 95
imp 13680 15406
imp 15407 95
imp 15408 95
all 15409
imp 15410 95
imp 13676 15411
imp 15412 95
imp 15402 15413
imp 15414 95
imp 4527 4454
* 2272 2024
+ 15417 0
= 15418 3671
imp 15419 95
imp 13680 15420
imp 15421 95
imp 15422 95
all 15423
imp 15424 95
imp 13676 15425
imp 15426 95
imp 15416 15427
imp 15428 95
imp 2313 3156
= 2378 2024
imp 15431 95
all 15432
imp 15433 95
imp 15434 95
imp 2377 15435
imp 15436 95
imp 2319 15437
imp 15438 95
imp 15430 15439
imp 15440 95
imp 2610 13971
imp 2078 13974
imp 2806 13978
imp 6228 15444
imp 2806 13982
imp 6228 15446
imp 2806 13985
imp 6228 15448
imp 2806 13988
imp 6228 15450
imp 15451 95
imp 15449 15452
imp 15453 95
imp 15454 95
imp 15447 15455
imp 15456 95
imp 15457 95
imp 15445 15458
imp 15459 95
imp 15460 95
imp 15443 15461
imp 15462 95
imp 15463 95
imp 15442 15464
imp 15465 95
imp 15441 15466
imp 8266 15467
imp 8391 15468
imp 15429 15469
imp 15415 15470
imp 15401 15471
imp 13671 15472
all 15473
all 15474
imp 3849 3689
* 3009 603
+ 15477 0
= 15478 4812
imp 15479 95
imp 13825 15480
imp 15481 95
imp 15482 95
all 15483
imp 15484 95
imp 13821 15485
imp 15486 95
imp 15476 15487
imp 15488 95
imp 3849 2610
* 3009 551
+ 15491 0
= 15492 4809
imp 15493 95
imp 13825 15494
imp 15495 95
imp 15496 95
all 15497
imp 15498 95
imp 13821 15499
imp 15500 95
imp 15490 15501
imp 15502 95
= 13854 4753
imp 15504 95
imp 13825 15505
imp 15506 95
imp 15507 95
all 15508
imp 15509 95
imp 13821 15510
imp 15511 95
imp 13853 15512
imp 15513 95
imp 3689 14042
imp 2610 14045
imp 6228 14049
imp 5676 15517
imp 6228 14053
imp 5676 15519
imp 6228 14056
imp 5676 15521
imp 6228 14059
imp 5676 15523
imp 15524 95
imp 15522 15525
imp 15526 95
imp 15527 95
imp 15520 15528
imp 15529 95
imp 15530 95
imp 15518 15531
imp 15532 95
imp 15533 95
imp 15516 15534
imp 15535 95
imp 15536 95
imp 15515 15537
imp 15538 95
imp 3008 15539
imp 4746 15540
imp 5700 15541
imp 15514 15542
imp 15503 15543
imp 15489 15544
imp 13816 15545
all 15546
all 15547
all 15548
+ 13789 0
= 15550 13922
imp 15551 95
all 15552
imp 15553 95
+ 13927 4753
= 20 15555
imp 15556 95
all 15557
imp 15558 95
imp 15559 95
imp 15554 15560
imp 15561 95
imp 15562 95
imp 13920 15563
imp 15564 95
imp 15565 95
imp 461 15566
imp 15567 95
imp 15568 95
all 15569
imp 15570 95
imp 15571 95
all 15572
imp 15573 95
imp 3897 2698
= 234 2263
imp 15576 95
all 15577
imp 15578 95
= 10 3671
imp 15580 95
all 15581
imp 15582 95
* 2263 1026
+ 15584 0
= 15585 4850
imp 15586 95
imp 15583 15587
imp 15588 95
imp 15589 95
all 15590
imp 15591 95
imp 15579 15592
imp 15593 95
imp 15575 15594
imp 15595 95
imp 3897 2079
* 2263 276
+ 15598 0
= 15599 4812
imp 15600 95
imp 15583 15601
imp 15602 95
imp 15603 95
all 15604
imp 15605 95
imp 15579 15606
imp 15607 95
imp 15597 15608
imp 15609 95
imp 3897 1445
* 2263 133
+ 15612 0
= 15613 4809
imp 15614 95
imp 15583 15615
imp 15616 95
imp 15617 95
all 15618
imp 15619 95
imp 15579 15620
imp 15621 95
imp 15611 15622
imp 15623 95
* 4841 8
= 0 15625
imp 2698 15626
imp 2079 14827
imp 232 14829
imp 231 15629
imp 2740 15630
imp 4328 15631
imp 2652 14047
imp 231 15633
imp 2740 15634
imp 4328 15635
imp 2634 13977
imp 2740 15637
imp 4328 15638
imp 2634 13981
imp 2740 15640
imp 4328 15641
imp 15642 95
imp 15639 15643
imp 15644 95
imp 15645 95
imp 15636 15646
imp 15647 95
imp 15648 95
imp 15632 15649
imp 15650 95
imp 15651 95
imp 15628 15652
imp 15653 95
imp 15654 95
imp 15627 15655
imp 15656 95
imp 3008 15657
imp 2996 15658
imp 13734 15659
imp 15624 15660
imp 15610 15661
imp 15596 15662
imp 15574 15663
all 15664
all 15665
all 15666
all 15667
= 5867 4760
imp 15669 95
imp 4757 15670
imp 15671 95
imp 15672 95
all 15673
imp 15674 95
imp 4752 15675
imp 15676 95
imp 5865 15677
imp 15678 95
imp 4747 2079
* 3671 276
+ 15681 0
= 15682 4850
imp 15683 95
imp 4757 15684
imp 15685 95
imp 15686 95
all 15687
imp 15688 95
imp 4752 15689
imp 15690 95
imp 15680 15691
imp 15692 95
imp 4747 1445
* 3671 133
+ 15695 0
= 15696 4812
imp 15697 95
imp 4757 15698
imp 15699 95
imp 15700 95
all 15701
imp 15702 95
imp 4752 15703
imp 15704 95
imp 15694 15705
imp 15706 95
* 4775 8
= 0 15708
imp 2078 15709
imp 2079 14909
imp 232 14911
imp 231 15712
imp 2740 15713
imp 2806 15714
imp 2652 14829
imp 231 15716
imp 2740 15717
imp 2806 15718
imp 2634 14048
imp 2740 15720
imp 2806 15721
imp 2634 14052
imp 2740 15723
imp 2806 15724
imp 15725 95
imp 15722 15726
imp 15727 95
imp 15728 95
imp 15719 15729
imp 15730 95
imp 15731 95
imp 15715 15732
imp 15733 95
imp 15734 95
imp 15711 15735
imp 15736 95
imp 15737 95
imp 15710 15738
imp 15739 95
imp 3008 15740
imp 2996 15741
imp 2983 15742
imp 15707 15743
imp 15693 15744
imp 15679 15745
imp 4840 15746
all 15747
all 15748
all 15749
all 15750
all 15751
= 2896 4853
imp 15753 95
all 15754
imp 15755 95
+ 4858 1026
= 20 15757
imp 15758 95
all 15759
imp 15760 95
imp 15761 95
imp 15756 15762
imp 15763 95
imp 15764 95
imp 4848 15765
imp 15766 95
imp 15767 95
imp 461 15768
imp 15769 95
imp 15770 95
all 15771
imp 15772 95
imp 15773 95
all 15774
imp 15775 95
= 2931 4841
imp 15777 95
imp 2929 15778
imp 15779 95
imp 15780 95
all 15781
imp 15782 95
imp 2925 15783
imp 15784 95
imp 2921 15785
imp 15786 95
= 2945 4760
imp 15788 95
imp 2929 15789
imp 15790 95
imp 15791 95
all 15792
imp 15793 95
imp 2925 15794
imp 15795 95
imp 2943 15796
imp 15797 95
= 2959 4850
imp 15799 95
imp 2929 15800
imp 15801 95
imp 15802 95
all 15803
imp 15804 95
imp 2925 15805
imp 15806 95
imp 2957 15807
imp 15808 95
* 4790 8
= 0 15810
imp 2078 15811
imp 2079 14986
imp 232 14988
imp 231 15814
imp 2740 15815
imp 2806 15816
imp 2652 14911
imp 231 15818
imp 2740 15819
imp 2806 15820
imp 2634 15629
imp 2740 15822
imp 2806 15823
imp 2634 15633
imp 2740 15825
imp 2806 15826
imp 15827 95
imp 15824 15828
imp 15829 95
imp 15830 95
imp 15821 15831
imp 15832 95
imp 15833 95
imp 15817 15834
imp 15835 95
imp 15836 95
imp 15813 15837
imp 15838 95
imp 15839 95
imp 15812 15840
imp 15841 95
imp 3008 15842
imp 2996 15843
imp 2983 15844
imp 15809 15845
imp 15798 15846
imp 15787 15847
imp 15776 15848
all 15849
all 15850
all 15851
all 15852
all 15853
all 15854
= 2931 4775
imp 15856 95
imp 2929 15857
imp 15858 95
imp 15859 95
all 15860
imp 15861 95
imp 2925 15862
imp 15863 95
imp 2921 15864
imp 15865 95
= 2945 4841
imp 15867 95
imp 2929 15868
imp 15869 95
imp 15870 95
all 15871
imp 15872 95
imp 2925 15873
imp 15874 95
imp 2943 15875
imp 15876 95
= 2959 4760
imp 15878 95
imp 2929 15879
imp 15880 95
imp 15881 95
all 15882
imp 15883 95
imp 2925 15884
imp 15885 95
imp 2957 15886
imp 15887 95
* 4891 8
= 0 15889
imp 2078 15890
= 0 14952
imp 2079 15892
imp 232 15052
imp 231 15894
imp 2740 15895
imp 2806 15896
imp 2652 14988
imp 231 15898
imp 2740 15899
imp 2806 15900
imp 2634 15712
imp 2740 15902
imp 2806 15903
imp 2634 15716
imp 2740 15905
imp 2806 15906
imp 15907 95
imp 15904 15908
imp 15909 95
imp 15910 95
imp 15901 15911
imp 15912 95
imp 15913 95
imp 15897 15914
imp 15915 95
imp 15916 95
imp 15893 15917
imp 15918 95
imp 15919 95
imp 15891 15920
imp 15921 95
imp 3008 15922
imp 2996 15923
imp 2983 15924
imp 15888 15925
imp 15877 15926
imp 15866 15927
imp 2920 15928
all 15929
all 15930
all 15931
all 15932
all 15933
all 15934
all 15935
spec 15936 1447 3500
spec 15855 1026 15937
spec 15752 118 15938
spec 15668 20 15939
spec 15549 603 15940
spec 15475 8 15941
spec 15387 0 15942
spec 15286 551 15943
mp 8336 15944 3500
mp 15221 15945 3500
mp 15210 15946 3500
mp 15196 15947 3500
mp 2733 15948 3500
mp 14369 15949 3500
mp 15185 15950 3500
mp 14468 15167 15951
= 13340 2024
imp 15953 95
imp 3751 15954
imp 15955 95
imp 15956 95
all 15957
imp 15958 95
imp 3747 15959
imp 15960 95
imp 13338 15961
imp 15962 95
= 13437 2272
imp 15964 95
imp 3778 15965
imp 15966 95
imp 15967 95
all 15968
imp 15969 95
imp 3774 15970
imp 15971 95
imp 13435 15972
imp 15973 95
imp 5932 14542
imp 2716 15975
imp 2733 15976
imp 15974 15977
imp 15232 15978
imp 15243 15979
imp 8457 15980
= 13552 3009
imp 15982 95
imp 13550 15983
imp 15984 95
imp 15985 95
all 15986
imp 15987 95
imp 13546 15988
imp 15989 95
imp 13542 15990
imp 15991 95
imp 2079 13867
imp 2806 13874
imp 2740 15994
imp 2806 13878
imp 2740 15996
imp 2806 13881
imp 2740 15998
imp 2806 13884
imp 2740 16000
imp 16001 95
imp 15999 16002
imp 16003 95
imp 16004 95
imp 15997 16005
imp 16006 95
imp 16007 95
imp 15995 16008
imp 16009 95
imp 16010 95
imp 14593 16011
imp 16012 95
imp 16013 95
imp 15993 16014
imp 16015 95
imp 4942 16016
imp 8266 16017
imp 2716 16018
imp 15992 16019
imp 15297 16020
imp 15311 16021
imp 13541 16022
all 16023
= 13682 2263
imp 16025 95
imp 13680 16026
imp 16027 95
imp 16028 95
all 16029
imp 16030 95
imp 13676 16031
imp 16032 95
imp 13672 16033
imp 16034 95
imp 6228 13978
imp 2806 16036
imp 6228 13982
imp 2806 16038
imp 6228 13985
imp 2806 16040
imp 6228 13988
imp 2806 16042
imp 16043 95
imp 16041 16044
imp 16045 95
imp 16046 95
imp 16039 16047
imp 16048 95
imp 16049 95
imp 16037 16050
imp 16051 95
imp 16052 95
imp 14671 16053
imp 16054 95
imp 16055 95
imp 13972 16056
imp 16057 95
imp 5049 16058
imp 4746 16059
imp 2983 16060
imp 16035 16061
imp 15401 16062
imp 15415 16063
imp 13671 16064
all 16065
all 16066
imp 2610 14042
imp 5676 14049
imp 6228 16069
imp 5676 14053
imp 6228 16071
imp 5676 14056
imp 6228 16073
imp 5676 14059
imp 6228 16075
imp 16076 95
imp 16074 16077
imp 16078 95
imp 16079 95
imp 16072 16080
imp 16081 95
imp 16082 95
imp 16070 16083
imp 16084 95
imp 16085 95
imp 14750 16086
imp 16087 95
imp 16088 95
imp 16068 16089
imp 16090 95
imp 3008 16091
imp 6834 16092
imp 8391 16093
imp 13865 16094
imp 15489 16095
imp 15503 16096
imp 13816 16097
all 16098
all 16099
all 16100
imp 3897 3689
* 2263 603
+ 16103 0
= 16104 4812
imp 16105 95
imp 15583 16106
imp 16107 95
imp 16108 95
all 16109
imp 16110 95
imp 15579 16111
imp 16112 95
imp 16102 16113
imp 16114 95
= 15599 4850
imp 16116 95
imp 15583 16117
imp 16118 95
imp 16119 95
all 16120
imp 16121 95
imp 15579 16122
imp 16123 95
imp 15597 16124
imp 16125 95
= 15613 4753
imp 16127 95
imp 15583 16128
imp 16129 95
imp 16130 95
all 16131
imp 16132 95
imp 15579 16133
imp 16134 95
imp 15611 16135
imp 16136 95
imp 3689 15626
imp 5676 15631
imp 5676 15635
imp 5676 15638
imp 5676 15641
imp 16142 95
imp 16141 16143
imp 16144 95
imp 16145 95
imp 16140 16146
imp 16147 95
imp 16148 95
imp 16139 16149
imp 16150 95
imp 16151 95
imp 15628 16152
imp 16153 95
imp 16154 95
imp 16138 16155
imp 16156 95
imp 3008 16157
imp 2996 16158
imp 5700 16159
imp 16137 16160
imp 16126 16161
imp 16115 16162
imp 15574 16163
all 16164
all 16165
all 16166
all 16167
= 15682 4760
imp 16169 95
imp 4757 16170
imp 16171 95
imp 16172 95
all 16173
imp 16174 95
imp 4752 16175
imp 16176 95
imp 15680 16177
imp 16178 95
= 15696 4809
imp 16180 95
imp 4757 16181
imp 16182 95
imp 16183 95
all 16184
imp 16185 95
imp 4752 16186
imp 16187 95
imp 15694 16188
imp 16189 95
imp 16190 15743
imp 16179 16191
imp 5878 16192
imp 4840 16193
all 16194
all 16195
all 16196
all 16197
all 16198
= 2931 4760
imp 16200 95
imp 2929 16201
imp 16202 95
imp 16203 95
all 16204
imp 16205 95
imp 2925 16206
imp 16207 95
imp 2921 16208
imp 16209 95
= 2959 4812
imp 16211 95
imp 2929 16212
imp 16213 95
imp 16214 95
all 16215
imp 16216 95
imp 2925 16217
imp 16218 95
imp 2957 16219
imp 16220 95
imp 16221 15845
imp 15877 16222
imp 16210 16223
imp 15776 16224
all 16225
all 16226
all 16227
all 16228
all 16229
all 16230
= 2945 4775
imp 16232 95
imp 2929 16233
imp 16234 95
imp 16235 95
all 16236
imp 16237 95
imp 2925 16238
imp 16239 95
imp 2943 16240
imp 16241 95
imp 15809 15925
imp 16242 16243
imp 15787 16244
imp 2920 16245
all 16246
all 16247
all 16248
all 16249
all 16250
all 16251
all 16252
spec 16253 1447 3500
spec 16231 1026 16254
spec 16199 20 16255
spec 16168 118 16256
spec 16101 276 16257
spec 16067 0 16258
spec 16024 8 16259
spec 15981 133 16260
mp 8336 16261 3500
mp 15210 16262 3500
mp 15221 16263 3500
imp 197 2610
+ 552 0
= 16266 2272
imp 16267 95
imp 270 16268
imp 16269 95
imp 16270 95
all 16271
imp 16272 95
imp 264 16273
imp 16274 95
imp 16265 16275
imp 16276 95
= 2896 8311
imp 16278 95
all 16279
imp 16280 95
+ 8316 1026
= 20 16282
imp 16283 95
all 16284
imp 16285 95
imp 16286 95
imp 16281 16287
imp 16288 95
imp 16289 95
imp 8307 16290
imp 16291 95
imp 16292 95
imp 461 16293
imp 16294 95
imp 16295 95
all 16296
imp 16297 95
imp 16298 95
all 16299
imp 16300 95
= 8127 8432
imp 16302 95
all 16303
imp 16304 95
+ 8437 1447
= 20 16306
imp 16307 95
all 16308
imp 16309 95
imp 16310 95
imp 16305 16311
imp 16312 95
imp 16313 95
imp 8429 16314
imp 16315 95
imp 16316 95
imp 461 16317
imp 16318 95
imp 16319 95
all 16320
imp 16321 95
imp 16322 95
all 16323
imp 16324 95
= 298 8432
imp 16326 95
all 16327
imp 16328 95
+ 8437 118
= 20 16330
imp 16331 95
all 16332
imp 16333 95
imp 16334 95
imp 16329 16335
imp 16336 95
imp 16337 95
imp 8429 16338
imp 16339 95
imp 16340 95
imp 461 16341
imp 16342 95
imp 16343 95
all 16344
imp 16345 95
imp 16346 95
all 16347
imp 16348 95
= 551 0
imp 16349 16350
imp 16325 16351
= 275 8517
imp 16353 95
all 16354
imp 16355 95
+ 8522 133
= 20 16357
imp 16358 95
all 16359
imp 16360 95
imp 16361 95
imp 16356 16362
imp 16363 95
imp 16364 95
imp 8515 16365
imp 16366 95
imp 16367 95
imp 461 16368
imp 16369 95
imp 16370 95
all 16371
imp 16372 95
imp 16373 95
all 16374
imp 16375 95
= 298 8517
imp 16377 95
all 16378
imp 16379 95
+ 8522 118
= 20 16381
imp 16382 95
all 16383
imp 16384 95
imp 16385 95
imp 16380 16386
imp 16387 95
imp 16388 95
imp 8515 16389
imp 16390 95
imp 16391 95
imp 461 16392
imp 16393 95
imp 16394 95
all 16395
imp 16396 95
imp 16397 95
all 16398
imp 16399 95
imp 16400 110
imp 16376 16401
all 16402
spec 7404 1447 7405
spec 16403 466 16404
spec 16352 1026 16405
mp 16301 16406 3500
mp 8336 16407 3500
subst 16277 466 1026 16408 3500
mp 15963 16264 16409
mp 14369 16410 3500
mp 2733 16411 3500
mp 13389 16412 3500
mp 14428 15952 16413
mp 3768 3500 16414
intro 16415
gen 16416
mp 14371 14388 16417
intro 16418
dne 16419
mp 3741 3500 16420
intro 16421
gen 16422
mp 14371 14388 16423
intro 16424
dne 16425
mp 3715 3500 16426
intro 16427
gen 16428
mp 14356 14357 16429
intro 16430
dne 16431
mp 3688 3500 16432
intro 16433
gen 16434
mp 14327 14343 16435
intro 16436
dne 16437
intro 16438
intro 16439
intro 16440
intro 16441
intro 16442
intro 16443
gen 16444
gen 16445
gen 16446
gen 16447
gen 16448
gen 16449
gen 16450
mp 2474 3655 16451
intro 16452
intro 16453
intro 16454
gen 16455
gen 16456
gen 16457
gen 16458
gen 16459
gen 16460
gen 16461
gen 16462
mp 3121 14314 16463
intro 16464
mp 2876 3500 3500
intro 16466
intro 16467
mp 2878 3500 16468
intro 16469
dne 16470
mp 2873 3500 3500
intro 16472
intro 16473
mp 2875 16471 16474
intro 16475
dne 16476
mp 2870 3500 3500
intro 16478
intro 16479
mp 2872 16477 16480
intro 16481
dne 16482
mp 2867 3500 3500
intro 16484
intro 16485
mp 2869 16483 16486
intro 16487
dne 16488
mp 2864 3500 3500
intro 16490
intro 16491
mp 2866 16489 16492
intro 16493
dne 16494
mp 2740 16495 3500
mp 2806 16496 3500
mp 2634 16497 3500
mp 2614 16498 3500
refl 0
law 16500
subst 2372 0 466 16499 16501
refl 466
law 16503
subst 16350 466 0 16502 16504
mp 2838 3500 3500
intro 16506
intro 16507
mp 2840 3500 16508
intro 16509
dne 16510
mp 2835 3500 3500
intro 16512
intro 16513
mp 2837 16511 16514
intro 16515
dne 16516
mp 2832 3500 3500
intro 16518
intro 16519
mp 2834 16517 16520
intro 16521
dne 16522
mp 2829 3500 3500
intro 16524
intro 16525
mp 2831 16523 16526
intro 16527
dne 16528
mp 2826 3500 3500
intro 16530
intro 16531
mp 2828 16529 16532
intro 16533
dne 16534
mp 2806 16535 3500
mp 2740 16536 3500
mp 2614 16537 3500
mp 2634 16538 3500
subst 320 466 0 16505 16539
intro 16540
imp 772 2390
imp 940 16542
spec 220 20 3500
spec 16543 57 16544
mp 1314 16545 3500
= 1 20
imp 16547 95
= 5 118
imp 16549 95
all 16550
imp 16551 95
spec 8666 20 8667
spec 103 20 3500
mp 16552 16553 16554
subst 197 1 20 3500 4731
mp 231 3500 16556
intro 16557
mp 16548 16555 16558
mp 238 16546 16559
mp 2634 16541 16560
mp 110 3500 16561
intro 16562
mp 2856 3500 3500
intro 16564
intro 16565
mp 2869 16483 16566
intro 16567
dne 16568
mp 2740 16569 3500
mp 2806 16570 3500
mp 231 16571 3500
mp 2614 16572 3500
subst 2372 0 603 16573 16501
refl 603
law 16575
subst 2848 603 551 3500 16576
subst 14543 603 0 16574 16577
mp 2821 3500 3500
intro 16579
intro 16580
mp 2828 16529 16581
intro 16582
dne 16583
mp 2806 16584 3500
mp 2740 16585 3500
mp 2614 16586 3500
mp 231 16587 3500
subst 320 551 0 16578 16588
mp 110 3500 16589
intro 16590
mp 7855 16563 16591
intro 16592
dne 16593
intro 16594
imp 1494 10126
imp 4256 16596
spec 220 118 3500
spec 16597 57 16598
mp 1691 16599 3500
= 1 118
imp 16601 95
= 5 133
imp 16603 95
all 16604
imp 16605 95
spec 8666 118 8667
spec 103 118 3500
mp 16606 16607 16608
subst 197 1 118 3500 4731
mp 1445 3500 16610
intro 16611
mp 16602 16609 16612
mp 768 16600 16613
mp 2614 16595 16614
mp 110 3500 16615
intro 16616
= 1026 0
mp 2860 3500 3500
intro 16619
intro 16620
mp 2866 16489 16621
intro 16622
dne 16623
mp 2740 16624 3500
mp 2806 16625 3500
mp 2634 16626 3500
mp 1445 16627 3500
subst 2372 0 551 16628 16501
subst 16618 551 0 16629 3500
mp 2816 3500 3500
intro 16631
intro 16632
mp 2831 16523 16633
intro 16634
dne 16635
mp 2806 16636 3500
mp 2740 16637 3500
mp 1445 16638 3500
mp 2634 16639 3500
subst 320 603 0 16630 16640
intro 16641
mp 2634 16642 16560
mp 110 3500 16643
intro 16644
= 1447 0
mp 2852 3500 3500
intro 16647
intro 16648
mp 2872 16477 16649
intro 16650
dne 16651
mp 2740 16652 3500
mp 2806 16653 3500
mp 231 16654 3500
mp 1445 16655 3500
subst 2372 0 1026 16656 16501
refl 1026
law 16658
subst 16646 1026 0 16657 16659
mp 2811 3500 3500
intro 16661
intro 16662
mp 2834 16517 16663
intro 16664
dne 16665
mp 2806 16666 3500
mp 2740 16667 3500
mp 1445 16668 3500
mp 231 16669 3500
subst 320 1026 0 16660 16670
mp 110 3500 16671
intro 16672
mp 7855 16645 16673
intro 16674
dne 16675
mp 110 3500 16676
intro 16677
mp 2741 16617 16678
intro 16679
dne 16680
mp 110 3500 16681
intro 16682
= 13245 0
mp 2844 3500 3500
intro 16685
intro 16686
mp 2878 3500 16687
intro 16688
dne 16689
mp 2079 16690 3500
subst 2372 0 2842 16691 16501
= 10442 8241
refl 551
law 16694
subst 2742 551 603 16577 16695
refl 2842
law 16697
subst 16693 603 551 16696 16698
subst 16684 2842 0 16692 16699
mp 2805 3500 3500
intro 16701
intro 16702
mp 2837 16511 16703
intro 16704
dne 16705
mp 2079 16706 3500
subst 320 2803 0 16700 16707
mp 110 3500 16708
intro 16709
mp 2740 16683 16710
intro 16711
dne 16712
mp 110 3500 16713
intro 16714
= 13273 0
mp 2847 3500 3500
intro 16717
intro 16718
mp 2875 16471 16719
intro 16720
dne 16721
mp 2078 16722 3500
subst 2372 0 2845 16723 16501
= 650 2842
refl 2845
law 16726
subst 16725 551 603 16577 16727
subst 16716 2845 0 16724 16728
mp 2802 3500 3500
intro 16730
intro 16731
mp 2840 3500 16732
intro 16733
dne 16734
mp 2078 16735 3500
subst 320 2800 0 16729 16736
mp 110 3500 16737
intro 16738
mp 2806 16715 16739
intro 16740
dne 16741
intro 16742
intro 16743
intro 16744
intro 16745
intro 16746
gen 16747
gen 16748
gen 16749
gen 16750
gen 16751
gen 16752
gen 16753
gen 16754
gen 16755
gen 16756
mp 2894 16465 16757
intro 16758
mp 2773 3500 3500
intro 16760
intro 16761
mp 2775 3500 16762
intro 16763
dne 16764
mp 2770 3500 3500
intro 16766
intro 16767
mp 2772 16765 16768
intro 16769
dne 16770
mp 2746 3500 3500
intro 16772
intro 16773
mp 2769 16771 16774
intro 16775
dne 16776
mp 2740 16777 3500
mp 2741 16778 3500
mp 231 16779 3500
mp 232 16780 3500
mp 2742 3500 16781
intro 16782
* 551 0
= 16784 1026
refl 20
law 16786
subst 1245 20 1 3500 16787
* 551 1
= 16789 0
subst 2848 603 1 3500 16576
mul0 466
law 16792
subst 16790 1 603 16791 16793
subst 16785 1 20 16788 16794
mp 2739 3500 3500
intro 16796
intro 16797
mp 2772 16765 16798
intro 16799
dne 16800
mp 1445 16801 3500
subst 110 2737 603 16795 16802
mp 2742 3500 16803
intro 16804
mp 2741 16783 16805
intro 16806
dne 16807
mp 2742 3500 16808
intro 16809
* 603 0
= 16811 1026
subst 1264 8 1 3500 13084
* 603 1
= 16814 0
mul0 551
law 16816
subst 16815 1 603 16791 16817
subst 16812 1 8 16813 16818
mp 2736 3500 3500
intro 16820
intro 16821
mp 2775 3500 16822
intro 16823
dne 16824
mp 2079 16825 3500
subst 110 2734 603 16819 16826
mp 2742 3500 16827
intro 16828
mp 2740 16810 16829
intro 16830
dne 16831
intro 16832
intro 16833
mp 2744 3500 16834
mp 2767 3500 3500
intro 16836
intro 16837
mp 2769 16771 16838
intro 16839
dne 16840
mp 2751 3500 3500
intro 16842
intro 16843
mp 2766 16841 16844
intro 16845
dne 16846
mp 2740 16847 3500
mp 2741 16848 3500
mp 231 16849 3500
mp 2652 16850 3500
mp 2747 3500 16851
intro 16852
= 1 57
= 234 57
imp 16855 95
all 16856
imp 16857 95
imp 264 8664
spec 195 1 3500
spec 16859 57 16860
spec 521 1 3500
mp 16858 16861 16862
imp 2313 232
= 2722 1
imp 16865 95
all 16866
imp 16867 95
imp 16868 95
imp 2721 16869
imp 16870 95
imp 2319 16871
imp 16872 95
imp 16864 16873
imp 16874 95
imp 2313 197
= 2378 1
imp 16877 95
all 16878
imp 16879 95
imp 16880 95
imp 2377 16881
imp 16882 95
imp 2319 16883
imp 16884 95
imp 16876 16885
imp 16886 95
imp 16887 197
spec 1860 445 3500
spec 16888 8 16889
imp 2313 320
= 2705 8
imp 16892 95
all 16893
imp 16894 95
imp 16895 95
imp 2704 16896
imp 16897 95
imp 2319 16898
imp 16899 95
imp 16891 16900
imp 16901 95
subst 16902 118 1 3500 3500
mp 16875 16890 16903
subst 1264 8 1 16904 13084
subst 2594 8 57 3500 16905
mp 16854 16863 16906
intro 16907
dne 16908
mp 2747 3500 16909
intro 16910
mp 2741 16853 16911
intro 16912
dne 16913
mp 2747 3500 16914
intro 16915
= 16811 603
subst 1264 8 57 3500 13084
spec 59 551 3500
subst 16917 57 8 16918 16919
subst 110 2734 551 16920 16826
mp 2747 3500 16921
intro 16922
mp 2740 16916 16923
intro 16924
dne 16925
intro 16926
intro 16927
mp 2749 3500 16928
mp 2764 3500 3500
intro 16930
intro 16931
mp 2766 16841 16932
intro 16933
dne 16934
mp 2756 3500 3500
intro 16936
intro 16937
mp 2763 16935 16938
intro 16939
dne 16940
mp 2740 16941 3500
mp 2741 16942 3500
mp 2634 16943 3500
mp 232 16944 3500
mp 2752 3500 16945
intro 16946
= 16784 551
subst 1245 20 57 3500 16787
spec 59 466 3500
subst 16948 57 20 16949 16950
subst 110 2737 466 16951 16802
mp 2752 3500 16952
intro 16953
mp 2741 16947 16954
intro 16955
dne 16956
mp 2752 3500 16957
intro 16958
imp 2313 231
= 2705 1
imp 16961 95
all 16962
imp 16963 95
imp 16964 95
imp 2704 16965
imp 16966 95
imp 2319 16967
imp 16968 95
imp 16960 16969
imp 16970 95
spec 16888 20 16889
imp 2313 2390
= 2325 8
imp 16974 95
all 16975
imp 16976 95
imp 16977 95
imp 2323 16978
imp 16979 95
imp 2319 16980
imp 16981 95
imp 16973 16982
imp 16983 95
subst 16984 133 1 3500 3500
mp 16971 16972 16985
subst 1245 20 1 16986 16787
subst 2594 20 57 3500 16987
mp 16854 16863 16988
intro 16989
dne 16990
mp 2752 3500 16991
intro 16992
mp 2740 16959 16993
intro 16994
dne 16995
intro 16996
intro 16997
mp 2754 3500 16998
mp 2761 3500 3500
intro 17000
intro 17001
mp 2763 16935 17002
intro 17003
dne 17004
mp 2740 17005 3500
mp 2741 17006 3500
mp 2634 17007 3500
mp 2652 17008 3500
mp 2757 3500 17009
intro 17010
mp 2757 3500 16909
intro 17012
mp 2741 17011 17013
intro 17014
dne 17015
mp 2757 3500 17016
intro 17017
mp 2757 3500 16991
intro 17019
mp 2740 17018 17020
intro 17021
dne 17022
intro 17023
intro 17024
mp 2759 16999 17025
intro 17026
mp 2779 16929 17027
intro 17028
mp 2782 16835 17029
intro 17030
intro 17031
intro 17032
intro 17033
intro 17034
gen 17035
gen 17036
gen 17037
gen 17038
gen 17039
gen 17040
gen 17041
gen 17042
gen 17043
mp 2798 16759 17044
intro 17045
mp 2680 3500 3500
intro 17047
intro 17048
mp 2682 3500 17049
intro 17050
dne 17051
mp 2677 3500 3500
intro 17053
intro 17054
mp 2679 17052 17055
intro 17056
dne 17057
mp 2672 3500 3500
intro 17059
intro 17060
mp 2676 17058 17061
intro 17062
dne 17063
mp 2617 17064 3500
mp 231 17065 3500
subst 2372 0 57 17066 16501
mp 2664 3500 3500
intro 17068
intro 17069
mp 2666 3500 17070
intro 17071
dne 17072
mp 2654 3500 3500
intro 17074
intro 17075
mp 2663 17073 17076
intro 17077
dne 17078
mp 1445 17079 3500
mp 2633 17080 3500
subst 320 57 0 17067 17081
intro 17082
mp 2646 3500 3500
intro 17084
intro 17085
mp 2648 3500 17086
intro 17087
dne 17088
mp 2643 3500 3500
intro 17090
intro 17091
mp 2645 17089 17092
intro 17093
dne 17094
mp 2640 3500 3500
intro 17096
intro 17097
mp 2642 17095 17098
intro 17099
dne 17100
mp 2613 17101 3500
mp 2633 17102 3500
mp 231 17083 17103
intro 17104
mp 2627 3500 3500
intro 17106
intro 17107
mp 2629 3500 17108
intro 17109
dne 17110
mp 2624 3500 3500
intro 17112
intro 17113
mp 2626 17111 17114
intro 17115
dne 17116
mp 2621 3500 3500
intro 17118
intro 17119
mp 2623 17117 17120
intro 17121
dne 17122
mp 2617 17123 3500
mp 2613 17124 3500
mp 1445 17105 17125
intro 17126
= 11 466
imp 17128 95
all 17129
imp 17130 95
imp 17131 10375
imp 4216 17132
spec 220 133 3500
spec 17133 57 17134
mp 1443 17135 3500
= 1 133
imp 17137 95
= 5 276
imp 17139 95
all 17140
imp 17141 95
spec 8666 133 8667
spec 103 133 3500
mp 17142 17143 17144
subst 197 1 133 3500 4731
mp 2079 3500 17146
intro 17147
mp 17138 17145 17148
mp 1425 17136 17149
mp 2633 17127 17150
mp 110 3500 17151
intro 17152
mp 2674 3500 3500
intro 17154
intro 17155
mp 2676 17058 17156
intro 17157
dne 17158
mp 2617 17159 3500
mp 2634 17160 3500
subst 2372 0 1 17161 16501
mp 2651 3500 3500
intro 17163
intro 17164
mp 2666 3500 17165
intro 17166
dne 17167
mp 1445 17168 3500
mp 2079 17169 3500
subst 320 1 0 17162 17170
intro 17171
mp 2638 3500 3500
intro 17173
intro 17174
mp 2642 17095 17175
intro 17176
dne 17177
mp 2613 17178 3500
mp 2079 17179 3500
mp 2634 17172 17180
intro 17181
mp 1445 17182 17125
mp 110 3500 17183
intro 17184
mp 2740 17153 17185
intro 17186
dne 17187
intro 17188
= 2600 8
imp 17190 95
all 17191
imp 17192 95
= 11 551
imp 17194 95
all 17195
imp 17196 95
imp 17197 13173
imp 17193 17198
spec 220 276 3500
spec 17199 57 17200
mp 2609 17201 3500
= 1 276
imp 17203 95
= 5 466
imp 17205 95
all 17206
imp 17207 95
spec 8666 276 8667
spec 103 276 3500
mp 17208 17209 17210
subst 197 1 276 3500 4731
mp 2078 3500 17212
intro 17213
mp 17204 17211 17214
mp 2084 17202 17215
mp 2613 17189 17216
mp 110 3500 17217
intro 17218
mp 2661 3500 3500
intro 17220
intro 17221
mp 2663 17073 17222
intro 17223
dne 17224
mp 2658 3500 3500
intro 17226
intro 17227
mp 2660 17225 17228
intro 17229
dne 17230
mp 2614 17231 3500
mp 2633 17232 3500
subst 320 1 0 17162 17233
intro 17234
mp 2636 3500 3500
intro 17236
intro 17237
mp 2645 17089 17238
intro 17239
dne 17240
mp 2078 17241 3500
mp 2633 17242 3500
mp 2634 17235 17243
intro 17244
mp 2619 3500 3500
intro 17246
intro 17247
mp 2623 17117 17248
intro 17249
dne 17250
mp 2617 17251 3500
mp 2078 17252 3500
mp 2614 17245 17253
intro 17254
mp 2633 17255 17150
mp 110 3500 17256
intro 17257
mp 2656 3500 3500
intro 17259
intro 17260
mp 2660 17225 17261
intro 17262
dne 17263
mp 2614 17264 3500
mp 2079 17265 3500
subst 320 57 0 17067 17266
intro 17267
mp 2632 3500 3500
intro 17269
intro 17270
mp 2648 3500 17271
intro 17272
dne 17273
mp 2078 17274 3500
mp 2079 17275 3500
mp 231 17268 17276
intro 17277
mp 2614 17278 17253
mp 110 3500 17279
intro 17280
mp 2740 17258 17281
intro 17282
dne 17283
mp 110 3500 17284
intro 17285
mp 2806 17219 17286
intro 17287
dne 17288
intro 17289
= 3937 8
imp 17291 95
all 17292
imp 17293 95
= 11 603
imp 17295 95
all 17296
imp 17297 95
imp 17298 16350
imp 17294 17299
spec 220 466 3500
spec 17300 57 17301
mp 2604 17302 3500
= 1 466
imp 17304 95
= 5 551
imp 17306 95
all 17307
imp 17308 95
spec 8666 466 8667
spec 103 466 3500
mp 17309 17310 17311
subst 197 1 466 3500 4731
mp 2610 3500 17313
intro 17314
mp 17305 17312 17315
mp 2925 17303 17316
mp 2617 17290 17317
mp 110 3500 17318
intro 17319
mp 2668 3500 3500
intro 17321
intro 17322
mp 2682 3500 17323
intro 17324
dne 17325
mp 2610 17326 3500
mp 231 17327 3500
subst 2372 0 1 17328 16501
subst 320 1 0 17329 17233
intro 17330
mp 231 17331 17103
intro 17332
mp 2616 3500 3500
intro 17334
intro 17335
mp 2626 17111 17336
intro 17337
dne 17338
mp 2610 17339 3500
mp 2613 17340 3500
mp 2614 17333 17341
intro 17342
mp 2633 17343 17150
mp 110 3500 17344
intro 17345
mp 2670 3500 3500
intro 17347
intro 17348
mp 2679 17052 17349
intro 17350
dne 17351
mp 2610 17352 3500
mp 2634 17353 3500
subst 2372 0 57 17354 16501
subst 320 57 0 17355 17266
intro 17356
mp 2634 17357 17180
intro 17358
mp 2614 17359 17341
mp 110 3500 17360
intro 17361
mp 2740 17346 17362
intro 17363
dne 17364
intro 17365
mp 2613 17366 17216
mp 110 3500 17367
intro 17368
subst 320 57 0 17355 17081
intro 17370
mp 2634 17371 17243
intro 17372
mp 2612 3500 3500
intro 17374
intro 17375
mp 2629 3500 17376
intro 17377
dne 17378
mp 2610 17379 3500
mp 2078 17380 3500
mp 1445 17373 17381
intro 17382
mp 2633 17383 17150
mp 110 3500 17384
intro 17385
subst 320 1 0 17329 17170
intro 17387
mp 231 17388 17276
intro 17389
mp 1445 17390 17381
mp 110 3500 17391
intro 17392
mp 2740 17386 17393
intro 17394
dne 17395
mp 110 3500 17396
intro 17397
mp 2806 17369 17398
intro 17399
dne 17400
mp 110 3500 17401
intro 17402
mp 6228 17320 17403
intro 17404
dne 17405
intro 17406
intro 17407
intro 17408
intro 17409
intro 17410
intro 17411
intro 17412
gen 17413
gen 17414
gen 17415
gen 17416
gen 17417
gen 17418
gen 17419
mp 2697 17046 17420
intro 17421
imp 270 2598
all 17423
all 17424
= 10 9
imp 17426 95
all 17427
imp 17428 95
= 10 174
imp 17430 95
all 17431
imp 17432 95
imp 17433 2598
spec 17424 199 3500
spec 17434 0 17435
spec 98 199 3500
mp 17429 17436 17437
gen 17438
intro 17439
all 17434
imp 17424 17441
all 17442
= 10 1
imp 17444 95
all 17445
imp 17446 95
imp 17447 2598
all 17448
ind 17424
spec 187 0 3500
imp 103 192
imp 465 17452
= 298 8
imp 17454 95
all 17455
imp 17456 95
imp 114 17457
imp 1520 17458
all 17459
spec 131 199 3500
spec 17460 1 17461
spec 17453 0 17462
mp 17447 17463 3500
mp 103 17464 8669
mp 186 17451 17465
intro 17466
dne 17467
intro 17468
gen 17469
mp 17449 17450 17470
= 3434 118
imp 17472 95
imp 2377 17473
imp 17474 95
imp 17475 95
all 17476
imp 17477 95
imp 2319 17478
imp 17479 95
imp 16876 17480
imp 17481 95
imp 17482 95
all 17483
= 226 133
imp 17485 95
imp 225 17486
imp 17487 95
imp 17488 95
all 17489
imp 17490 95
imp 695 17491
imp 17492 95
imp 1235 17493
imp 17494 95
imp 17495 95
all 17496
imp 17497 95
spec 1243 8 3500
spec 17498 445 17499
= 118 20
imp 8093 95
all 17502
imp 232 2757
= 1266 466
imp 17505 95
all 17506
imp 17507 95
imp 17508 95
imp 270 17509
imp 17510 95
imp 695 17511
imp 17512 95
imp 17504 17513
imp 17514 95
imp 17515 95
all 17516
imp 17517 95
spec 1281 118 3500
spec 17518 445 17519
= 133 118
= 276 133
+ 8870 8
= 9643 0
+ 3451 0
+ 8870 0
= 17526 276
imp 17527 95
imp 2377 17528
imp 17529 95
imp 17530 95
all 17531
imp 17532 95
imp 2319 17533
imp 17534 95
imp 16960 17535
imp 17536 95
imp 2313 1445
+ 8941 0
= 17539 466
imp 17540 95
imp 2377 17541
imp 17542 95
imp 17543 95
all 17544
imp 17545 95
imp 2319 17546
imp 17547 95
imp 17538 17548
imp 17549 95
imp 3807 17527
imp 17550 17551
= 17525 551
imp 17553 95
imp 2377 17554
imp 17555 95
imp 17556 95
all 17557
imp 17558 95
imp 2319 17559
imp 17560 95
imp 16864 17561
imp 17562 95
= 3434 466
imp 5932 17564
imp 17563 17565
all 17566
imp 231 2747
= 1247 603
imp 17569 95
all 17570
imp 17571 95
imp 17572 95
imp 225 17573
imp 17574 95
imp 238 17575
imp 17576 95
imp 17568 17577
imp 17578 95
= 226 551
imp 17579 17580
imp 2462 17581
all 17582
all 17583
spec 1561 133 3500
spec 17584 445 17585
spec 17567 20 17586
spec 17552 0 17587
mp 17537 17588 3500
mp 8093 17589 3500
= 2722 17523
= 2090 2102
imp 17592 95
imp 2088 17593
imp 17594 95
imp 17595 95
all 17596
imp 17597 95
imp 2084 17598
imp 17599 95
imp 2080 17600
imp 17601 95
= 244 1447
imp 17603 95
imp 242 17604
imp 17605 95
imp 17606 95
all 17607
imp 17608 95
imp 238 17609
imp 17610 95
imp 233 17611
imp 17612 95
imp 17613 2391
imp 2451 17614
imp 2336 17615
imp 17602 17616
imp 2427 17617
all 17618
all 17619
all 17620
all 17621
all 17622
all 17623
all 17624
= 2090 2024
imp 17626 95
imp 2088 17627
imp 17628 95
imp 17629 95
all 17630
imp 17631 95
imp 2084 17632
imp 17633 95
imp 2080 17634
imp 17635 95
imp 17636 2465
imp 2427 17637
all 17638
all 17639
all 17640
all 17641
all 17642
all 17643
all 17644
imp 17645 10126
= 275 466
imp 17647 95
all 17648
imp 17649 95
imp 2088 2598
spec 17651 118 3500
all 17541
imp 17653 95
= 275 8941
imp 17655 95
all 17656
imp 17657 95
= 1495 8961
imp 17659 95
all 17660
imp 17661 95
+ 8961 0
= 17663 8
imp 17664 95
all 17665
imp 17666 95
= 1495 8
imp 17668 95
all 17669
imp 17670 95
imp 17667 17671
imp 17662 17672
= 2110 20
imp 17674 95
all 17675
imp 17676 95
= 2110 8
imp 17678 95
all 17679
imp 17680 95
imp 114 17681
imp 17677 17682
all 17683
spec 131 297 3500
spec 17684 8870 17685
spec 17673 276 17686
s 4324
+ 17688 0
= 17689 8941
imp 17690 95
all 17691
imp 17692 95
= 275 17688
imp 17694 95
all 17695
imp 17696 95
s 4374
= 1495 17698
imp 17699 95
all 17700
imp 17701 95
+ 17698 0
= 17703 8
imp 17704 95
all 17705
imp 17706 95
imp 17707 17671
imp 17702 17708
s 4321
spec 17684 17710 17685
spec 17709 8870 17711
= 297 17710
imp 9472 17671
spec 116 297 3500
spec 17714 17710 17715
= 0 17688
= 17688 0
+ 118 57
+ 0 133
= 134 17720
spec 18 118 3500
spec 17721 57 17722
+ 133 57
= 0 17724
= 17724 0
s 10400
+ 133 1
s 17728
= 17729 199
refl 17727
law 17731
subst 17730 10400 118 10402 17732
addS 118 1
law 17734
subst 17726 17727 297 17733 17735
refl 17719
law 17737
subst 17725 17719 297 17736 17738
= 17688 199
refl 17710
law 17741
subst 17740 4321 118 10404 17742
subst 17718 297 17719 17739 17743
subst 17718 17719 9175 17723 17744
subst 17717 17710 9175 17745 17742
subst 9472 17719 9175 17723 17739
subst 9472 9175 17710 17746 17747
mp 17713 17716 17748
mp 17697 17712 17749
= 17539 8941
imp 17751 95
all 17752
imp 17753 95
= 17703 8961
imp 17755 95
all 17756
imp 17757 95
imp 17667 17707
imp 17758 17759
s 4456
+ 17761 0
= 17762 20
imp 17763 95
all 17764
imp 17765 95
= 17762 8
imp 17767 95
all 17768
imp 17769 95
imp 114 17770
imp 17766 17771
all 17772
spec 131 17710 3500
spec 17773 8870 17774
spec 17760 8870 17775
= 134 133
imp 17777 95
all 17778
imp 17779 95
= 17703 1883
imp 17781 95
all 17782
imp 17783 95
imp 4256 17784
imp 1425 17785
imp 2508 17786
s 3239
+ 17788 0
= 17789 1883
imp 17790 95
all 17791
imp 17792 95
imp 114 17793
imp 695 17794
imp 2508 17795
all 17796
= 17789 154
imp 17798 95
all 17799
imp 17800 95
imp 114 17801
imp 695 17802
imp 1310 17803
all 17804
all 17805
spec 1734 57 3500
spec 17806 445 17807
spec 17797 118 17808
spec 17787 118 17809
mp 2508 17810 11307
mp 768 17811 16613
spec 98 118 3500
mp 17780 17812 17813
mp 17693 17776 17814
= 8870 8870
imp 10240 17667
spec 116 8870 3500
spec 17817 8870 17818
refl 8870
law 17820
mp 17816 17819 17821
mp 17754 17815 17822
mp 17693 17750 17823
mp 17658 17687 17824
= 3434 551
imp 17826 95
imp 2377 17827
imp 17828 95
imp 17829 95
all 17830
imp 17831 95
imp 2319 17832
imp 17833 95
imp 16876 17834
imp 17835 95
all 17827
imp 17837 95
imp 17836 17838
all 7781
imp 17840 95
imp 7790 17841
all 17842
spec 1567 276 3500
spec 17843 445 17844
spec 17839 118 17845
mp 17550 17846 3500
mp 17654 17825 17847
mp 17650 3500 17848
intro 17849
refl 118
law 17851
subst 8081 118 1 3500 17852
subst 2088 1 118 17853 17215
mp 17650 3500 17854
intro 17855
mp 2741 17850 17856
intro 17857
dne 17858
mp 17650 17652 17859
spec 17646 20 17860
+ 57 2102
= 175 17862
imp 17863 95
all 17864
imp 17865 95
imp 17866 2044
all 17867
all 17868
+ 57 1026
s 17870
* 17871 8
s 17872
= 2049 17873
imp 17874 95
all 17875
imp 17876 95
* 0 17873
+ 17878 603
= 20 17879
imp 17880 95
all 17881
imp 17882 95
imp 17883 95
imp 17877 17884
imp 17885 95
imp 17886 95
imp 17869 17887
imp 17888 95
imp 17889 95
imp 461 17890
imp 17891 95
imp 17892 95
all 17893
imp 17894 95
imp 17895 95
all 17896
imp 17897 95
= 1495 17873
imp 17899 95
all 17900
imp 17901 95
+ 17878 276
= 20 17903
imp 17904 95
all 17905
imp 17906 95
imp 17907 95
imp 17902 17908
imp 17909 95
imp 17910 95
imp 17869 17911
imp 17912 95
imp 17913 95
imp 461 17914
imp 17915 95
imp 17916 95
all 17917
imp 17918 95
imp 17919 95
all 17920
imp 17921 95
imp 17922 2392
imp 2336 17923
imp 2312 17924
imp 17898 17925
all 17926
all 17927
all 17928
all 17929
all 17930
all 17931
all 17932
imp 1879 2044
all 17934
all 17935
s 445
+ 17937 0
= 17938 1884
imp 17939 95
all 17940
imp 17941 95
+ 1889 445
= 20 17943
imp 17944 95
all 17945
imp 17946 95
imp 17947 95
imp 17942 17948
imp 17949 95
imp 17950 95
imp 17936 17951
imp 17952 95
imp 17953 95
imp 461 17954
imp 17955 95
imp 17956 95
all 17957
imp 17958 95
imp 17959 95
all 17960
imp 17961 95
imp 2313 2079
= 17663 551
imp 17964 95
imp 2377 17965
imp 17966 95
imp 17967 95
all 17968
imp 17969 95
imp 2319 17970
imp 17971 95
imp 17963 17972
imp 17973 95
imp 17564 95
imp 2377 17975
imp 17976 95
imp 17977 95
all 17978
imp 17979 95
imp 2319 17980
imp 17981 95
imp 16876 17982
imp 17983 95
= 2090 3009
imp 17985 95
imp 2088 17986
imp 17987 95
imp 17988 95
all 17989
imp 17990 95
imp 2084 17991
imp 17992 95
imp 2080 17993
imp 17994 95
= 244 2272
imp 17996 95
imp 242 17997
imp 17998 95
imp 17999 95
all 18000
imp 18001 95
imp 238 18002
imp 18003 95
imp 233 18004
imp 18005 95
imp 18006 2391
imp 17922 18007
imp 2336 18008
imp 17995 18009
imp 17898 18010
all 18011
all 18012
all 18013
all 18014
all 18015
all 18016
all 18017
imp 18018 17645
imp 17984 18019
imp 17974 18020
imp 17962 18021
= 17525 603
imp 18023 95
imp 2377 18024
imp 18025 95
imp 18026 95
all 18027
imp 18028 95
imp 2319 18029
imp 18030 95
imp 16864 18031
imp 18032 95
= 2090 2263
imp 18034 95
imp 2088 18035
imp 18036 95
imp 18037 95
all 18038
imp 18039 95
imp 2084 18040
imp 18041 95
imp 2080 18042
imp 18043 95
= 244 3009
imp 18045 95
imp 242 18046
imp 18047 95
imp 18048 95
all 18049
imp 18050 95
imp 238 18051
imp 18052 95
imp 233 18053
imp 18054 95
imp 18055 2391
imp 17922 18056
imp 2336 18057
imp 18044 18058
imp 17898 18059
all 18060
all 18061
all 18062
all 18063
all 18064
all 18065
all 18066
imp 18067 2474
imp 17836 18068
imp 18033 18069
imp 17962 18070
all 18071
= 1495 1884
imp 18073 95
all 18074
imp 18075 95
+ 1889 276
= 20 18077
imp 18078 95
all 18079
imp 18080 95
imp 18081 95
imp 18076 18082
imp 18083 95
imp 18084 95
imp 17936 18085
imp 18086 95
imp 18087 95
imp 461 18088
imp 18089 95
imp 18090 95
all 18091
imp 18092 95
imp 18093 95
all 18094
imp 18095 95
= 333 603
imp 18097 95
imp 242 18098
imp 18099 95
imp 18100 95
all 18101
imp 18102 95
imp 238 18103
imp 18104 95
imp 332 18105
imp 18106 95
= 2090 3671
imp 18108 95
imp 2088 18109
imp 18110 95
imp 18111 95
all 18112
imp 18113 95
imp 2084 18114
imp 18115 95
imp 2080 18116
imp 18117 95
= 244 2263
imp 18119 95
imp 242 18120
imp 18121 95
imp 18122 95
all 18123
imp 18124 95
imp 238 18125
imp 18126 95
imp 233 18127
imp 18128 95
imp 18129 2391
imp 17922 18130
imp 2336 18131
imp 18118 18132
imp 17898 18133
all 18134
all 18135
all 18136
all 18137
all 18138
all 18139
all 18140
imp 18141 2474
imp 18107 18142
imp 13140 18143
imp 18096 18144
all 18145
all 18146
= 333 1026
imp 18148 95
imp 242 18149
imp 18150 95
imp 18151 95
all 18152
imp 18153 95
imp 238 18154
imp 18155 95
imp 332 18156
imp 18157 95
= 2090 4753
imp 18159 95
imp 2088 18160
imp 18161 95
imp 18162 95
all 18163
imp 18164 95
imp 2084 18165
imp 18166 95
imp 2080 18167
imp 18168 95
= 244 3671
imp 18170 95
imp 242 18171
imp 18172 95
imp 18173 95
all 18174
imp 18175 95
imp 238 18176
imp 18177 95
imp 233 18178
imp 18179 95
imp 18180 2391
imp 2360 18181
imp 2336 18182
imp 18169 18183
imp 2301 18184
all 18185
all 18186
all 18187
all 18188
all 18189
all 18190
all 18191
imp 18192 2474
imp 18158 18193
imp 17613 18194
imp 2240 18195
all 18196
all 18197
all 18198
= 244 2102
imp 18200 95
imp 242 18201
imp 18202 95
imp 18203 95
all 18204
imp 18205 95
imp 238 18206
imp 18207 95
imp 233 18208
imp 18209 95
= 2090 4809
imp 18211 95
imp 2088 18212
imp 18213 95
imp 18214 95
all 18215
imp 18216 95
imp 2084 18217
imp 18218 95
imp 2080 18219
imp 18220 95
imp 18221 2394
imp 2301 18222
all 18223
all 18224
all 18225
all 18226
all 18227
all 18228
all 18229
imp 18230 2474
imp 2262 18231
imp 18210 18232
imp 2240 18233
all 18234
all 18235
all 18236
all 18237
spec 2483 276 3500
spec 18238 133 18239
spec 18199 57 18240
spec 18147 445 18241
spec 18072 118 18242
spec 18022 20 18243
spec 1909 445 3500
mp 17962 18244 18245
mp 17550 18246 3500
mp 17537 18247 3500
imp 2451 18007
imp 2336 18249
imp 17995 18250
imp 2427 18251
all 18252
all 18253
all 18254
all 18255
all 18256
all 18257
spec 18258 234 3500
gen 18259
mp 17933 18248 18260
mp 17625 17861 18261
subst 8081 118 20 18262 17852
= 17526 17523
= 57 1
imp 18265 2079
= 10 57
imp 18267 95
all 18268
imp 18269 95
+ 4374 0
= 18271 276
imp 18272 95
imp 18270 18273
imp 18274 95
imp 18275 95
all 18276
imp 18277 95
imp 16858 18278
imp 18279 95
imp 18266 18280
imp 18281 95
imp 465 2044
all 18283
all 18284
imp 18285 1208
imp 18286 95
imp 18287 95
imp 461 18288
imp 18289 95
imp 18290 95
all 18291
imp 18292 95
imp 18293 95
all 18294
imp 18295 95
imp 18265 2078
+ 4456 0
= 18298 466
imp 18299 95
imp 18270 18300
imp 18301 95
imp 18302 95
all 18303
imp 18304 95
imp 16858 18305
imp 18306 95
imp 18297 18307
imp 18308 95
imp 18265 2610
* 57 551
+ 18311 0
= 18312 551
imp 18313 95
imp 18270 18314
imp 18315 95
imp 18316 95
all 18317
imp 18318 95
imp 16858 18319
imp 18320 95
imp 18310 18321
imp 18322 95
imp 3807 320
imp 18309 18324
imp 18296 18325
imp 8391 18326
imp 18323 18327
imp 18296 18328
imp 18265 3689
* 57 603
+ 18331 0
= 18332 603
imp 18333 95
imp 18270 18334
imp 18335 95
imp 18336 95
all 18337
imp 18338 95
imp 16858 18339
imp 18340 95
imp 18330 18341
imp 18342 95
= 118 551
imp 2313 18344
= 2325 603
imp 18346 95
all 18347
imp 18348 95
imp 18349 95
imp 2323 18350
imp 18351 95
imp 2319 18352
imp 18353 95
imp 18345 18354
imp 18355 95
imp 18265 232
+ 3239 0
= 18358 551
imp 18359 95
imp 18270 18360
imp 18361 95
imp 18362 95
all 18363
imp 18364 95
imp 16858 18365
imp 18366 95
imp 18357 18367
imp 18368 95
imp 18369 2391
imp 18296 18370
imp 18356 18371
imp 18343 18372
imp 18296 18373
all 18374
imp 18265 2698
* 57 1026
+ 18377 0
= 18378 1026
imp 18379 95
imp 18270 18380
imp 18381 95
imp 18382 95
all 18383
imp 18384 95
imp 16858 18385
imp 18386 95
imp 18376 18387
imp 18388 95
= 133 603
imp 2313 18390
= 4220 1026
imp 18392 95
all 18393
imp 18394 95
imp 18395 95
imp 4208 18396
imp 18397 95
imp 2319 18398
imp 18399 95
imp 18391 18400
imp 18401 95
= 1495 448
imp 18403 95
all 18404
imp 18405 95
+ 453 276
= 20 18407
imp 18408 95
all 18409
imp 18410 95
imp 18411 95
imp 18406 18412
imp 18413 95
imp 18414 95
imp 18285 18415
imp 18416 95
imp 18417 95
imp 461 18418
imp 18419 95
imp 18420 95
all 18421
imp 18422 95
imp 18423 95
all 18424
imp 18425 95
imp 2389 10126
imp 2462 18427
imp 18426 18428
imp 18402 18429
imp 18389 18430
imp 18296 18431
all 18432
all 18433
imp 18265 3742
* 57 1447
+ 18436 0
= 18437 1447
imp 18438 95
imp 18270 18439
imp 18440 95
imp 18441 95
all 18442
imp 18443 95
imp 16858 18444
imp 18445 95
imp 18435 18446
imp 18447 95
= 118 1026
imp 2313 18449
= 2325 1447
imp 18451 95
all 18452
imp 18453 95
imp 18454 95
imp 2323 18455
imp 18456 95
imp 2319 18457
imp 18458 95
imp 18450 18459
imp 18460 95
imp 18426 13141
imp 18461 18462
imp 18448 18463
imp 18296 18464
all 18465
all 18466
all 18467
= 18271 2102
imp 18469 95
imp 18270 18470
imp 18471 95
imp 18472 95
all 18473
imp 18474 95
imp 16858 18475
imp 18476 95
imp 18266 18477
imp 18478 95
imp 18426 17614
imp 2336 18480
imp 18479 18481
imp 18296 18482
all 18483
all 18484
all 18485
all 18486
= 2049 448
imp 18488 95
all 18489
imp 18490 95
+ 453 603
= 20 18492
imp 18493 95
all 18494
imp 18495 95
imp 18496 95
imp 18491 18497
imp 18498 95
imp 18499 95
imp 18285 18500
imp 18501 95
imp 18502 95
imp 461 18503
imp 18504 95
imp 18505 95
all 18506
imp 18507 95
imp 18508 95
all 18509
imp 18510 95
imp 18210 2391
imp 18426 18512
imp 2336 18513
imp 17636 18514
imp 18511 18515
all 18516
all 18517
all 18518
all 18519
all 18520
imp 2451 2392
imp 2336 18522
imp 2312 18523
imp 2427 18524
all 18525
all 18526
all 18527
all 18528
all 18529
all 18530
spec 18531 1 3500
spec 18521 57 18532
spec 18487 276 18533
spec 18468 8 18534
spec 18434 57 18535
spec 18375 133 18536
spec 18329 0 18537
spec 1219 445 3500
mp 18296 18538 18539
= 10258 276
imp 18541 95
imp 16858 18542
imp 18543 95
imp 18302 18323
+ 447 0
= 18546 551
imp 18547 95
imp 18270 18548
imp 18549 95
= 18358 603
imp 18551 95
imp 18270 18552
imp 18553 95
imp 18554 95
all 18555
imp 18556 95
imp 16858 18557
imp 18558 95
imp 18357 18559
imp 18560 95
imp 18550 18561
all 18562
imp 7783 13140
all 18564
all 18565
spec 259 276 3500
spec 18566 57 18567
spec 18563 276 18568
spec 18545 1 18569
mp 16858 3500 16862
= 10269 0
+ 276 1
add0 276
law 18574
= 10269 2
spec 62 276 3500
refl 10258
law 18578
subst 18576 4374 276 18577 18579
subst 18572 18573 276 18575 18580
mp 18541 18571 18581
intro 18582
mp 18544 18570 18583
mp 18309 18540 18584
mp 8266 18585 3500
mp 18296 18586 18539
= 10248 133
imp 18588 95
imp 16858 18589
imp 18590 95
imp 18275 18309
= 18546 466
imp 18593 95
imp 18270 18594
imp 18595 95
imp 18596 18369
all 18597
imp 17580 95
imp 225 18599
imp 18600 95
imp 18601 2462
all 18602
all 18603
spec 259 133 3500
spec 18604 57 18605
spec 18598 133 18606
spec 18592 1 18607
= 10258 0
add0 133
law 18610
= 10258 2
spec 62 133 3500
refl 10248
law 18614
subst 18612 4324 133 18613 18615
subst 18609 17728 133 18611 18616
mp 18588 18571 18617
intro 18618
mp 18591 18608 18619
mp 18282 18587 18620
mp 8093 18621 3500
subst 1264 8 0 18622 13084
refl 17525
law 18624
subst 18264 0 8 18623 18625
subst 17591 20 118 18263 18626
subst 17524 17525 133 17590 18627
= 0 9643
imp 5932 17540
imp 17974 18630
imp 4942 17826
imp 18033 18632
all 18633
imp 231 2742
= 1247 1026
imp 18636 95
all 18637
imp 18638 95
imp 18639 95
imp 225 18640
imp 18641 95
imp 238 18642
imp 18643 95
imp 18635 18644
imp 18645 95
imp 18646 7780
imp 13140 18647
all 18648
all 18649
spec 1561 276 3500
spec 18650 445 18651
spec 18634 118 18652
spec 18631 8 18653
mp 17550 18654 3500
mp 8266 18655 3500
refl 17523
law 18657
subst 18629 17523 276 18656 18658
subst 13173 17523 133 18628 18659
mp 17522 3500 18660
intro 18661
gen 18662
mp 17503 17520 18663
intro 18664
dne 18665
mp 17521 3500 18666
intro 18667
gen 18668
mp 17503 17520 18669
intro 18670
dne 18671
mp 17501 3500 18672
intro 18673
gen 18674
mp 17484 17500 18675
intro 18676
dne 18677
mp 40 3500 18678
intro 18679
gen 18680
mp 17484 17500 18681
intro 18682
dne 18683
mp 110 3500 18684
intro 18685
spec 2595 0 3500
subst 13152 8 1 3500 3500
mp 2593 18687 18688
subst 320 1 0 18689 3500
mp 110 3500 18690
intro 18691
mp 2499 18686 18692
intro 18693
dne 18694
intro 18695
gen 18696
intro 18697
imp 242 2598
spec 18699 0 3500
imp 127 192
imp 1043 18701
spec 17460 8 17461
spec 18702 20 18703
mp 270 18704 3500
spec 15138 20 15139
mp 354 18706 3500
mp 783 18705 18707
mp 225 18700 18708
intro 18709
gen 18710
mp 17424 18698 18711
intro 18712
gen 18713
intro 18714
gen 18715
mp 17443 17471 18716
mp 17425 17440 18717
mp 2599 17422 18718
intro 18719
= 175 1026
imp 18721 95
all 18722
imp 18723 95
imp 18724 2044
all 18725
all 18726
* 3515 8
s 18728
= 298 18729
imp 18730 95
all 18731
imp 18732 95
* 0 18729
+ 18734 118
= 20 18735
imp 18736 95
all 18737
imp 18738 95
imp 18739 95
imp 18733 18740
imp 18741 95
imp 18742 95
imp 18727 18743
imp 18744 95
imp 18745 95
imp 461 18746
imp 18747 95
imp 18748 95
all 18749
imp 18750 95
imp 18751 95
all 18752
imp 18753 95
imp 18754 95
all 18755
imp 2522 95
all 18757
imp 18758 95
spec 1224 445 3500
spec 18759 118 18760
spec 13170 0 13171
spec 16888 0 16889
imp 2313 110
= 2722 8
imp 18765 95
all 18766
imp 18767 95
imp 18768 95
imp 2721 18769
imp 18770 95
imp 2319 18771
imp 18772 95
imp 18764 18773
imp 18774 95
= 244 1
imp 18776 95
imp 242 18777
imp 18778 95
imp 18779 95
all 18780
imp 18781 95
imp 238 18782
imp 18783 95
imp 233 18784
imp 18785 95
= 314 1
imp 18787 95
imp 312 18788
imp 18789 95
imp 18790 95
all 18791
imp 18792 95
imp 768 18793
imp 18794 95
imp 5703 18795
imp 18796 95
imp 18797 197
spec 1874 20 3500
spec 18798 8 18799
mp 18786 18800 3500
subst 18775 8 1 18801 3500
mp 16887 18763 18802
= 2110 2052
imp 18804 95
all 18805
imp 18806 95
+ 2057 466
= 20 18808
imp 18809 95
all 18810
imp 18811 95
imp 18812 95
imp 18807 18813
imp 18814 95
imp 18815 95
imp 2047 18816
imp 18817 95
imp 18818 95
imp 461 18819
imp 18820 95
imp 18821 95
all 18822
imp 18823 95
imp 18824 95
all 18825
imp 18826 95
= 2139 1
imp 18828 95
imp 312 18829
imp 18830 95
imp 18831 95
all 18832
imp 18833 95
imp 768 18834
imp 18835 95
imp 1446 18836
imp 18837 95
imp 3807 110
imp 8111 18839
imp 2920 18840
imp 7853 18841
imp 18838 18842
imp 18827 18843
= 7998 1
imp 18845 95
imp 7997 18846
imp 18847 95
imp 18848 95
all 18849
imp 18850 95
imp 1425 18851
imp 18852 95
imp 7993 18853
imp 18854 95
= 13233 1447
imp 18856 95
imp 3698 18857
imp 18858 95
imp 18859 95
all 18860
imp 18861 95
imp 3694 18862
imp 18863 95
imp 13232 18864
imp 18865 95
imp 2389 320
imp 18866 18867
imp 8154 18868
imp 7908 18869
imp 18855 18870
imp 14136 18871
all 18872
= 1495 8201
imp 18874 95
all 18875
imp 18876 95
+ 8206 276
= 20 18878
imp 18879 95
all 18880
imp 18881 95
imp 18882 95
imp 18877 18883
imp 18884 95
imp 18885 95
imp 8198 18886
imp 18887 95
imp 18888 95
imp 461 18889
imp 18890 95
imp 18891 95
all 18892
imp 18893 95
imp 18894 95
all 18895
imp 18896 95
imp 18897 18512
imp 2336 18898
imp 2584 18899
imp 14160 18900
all 18901
all 18902
= 2931 1
imp 18904 95
imp 2929 18905
imp 18906 95
imp 18907 95
all 18908
imp 18909 95
imp 2925 18910
imp 18911 95
imp 2921 18912
imp 18913 95
= 1495 8311
imp 18915 95
all 18916
imp 18917 95
+ 8316 276
= 20 18919
imp 18920 95
all 18921
imp 18922 95
imp 18923 95
imp 18918 18924
imp 18925 95
imp 18926 95
imp 8307 18927
imp 18928 95
imp 18929 95
imp 461 18930
imp 18931 95
imp 18932 95
all 18933
imp 18934 95
imp 18935 95
all 18936
imp 18937 95
imp 18938 2392
imp 15338 18939
imp 18914 18940
imp 16301 18941
all 18942
all 18943
all 18944
= 8157 1
imp 18946 95
imp 3698 18947
imp 18948 95
imp 18949 95
all 18950
imp 18951 95
imp 3694 18952
imp 18953 95
imp 8155 18954
imp 18955 95
= 1495 8432
imp 18957 95
all 18958
imp 18959 95
+ 8437 276
= 20 18961
imp 18962 95
all 18963
imp 18964 95
imp 18965 95
imp 18960 18966
imp 18967 95
imp 18968 95
imp 8429 18969
imp 18970 95
imp 18971 95
imp 461 18972
imp 18973 95
imp 18974 95
all 18975
imp 18976 95
imp 18977 95
all 18978
imp 18979 95
imp 18980 18007
imp 2336 18981
imp 18956 18982
imp 16325 18983
all 18984
all 18985
all 18986
all 18987
= 2049 8517
imp 18989 95
all 18990
imp 18991 95
+ 8522 603
= 20 18993
imp 18994 95
all 18995
imp 18996 95
imp 18997 95
imp 18992 18998
imp 18999 95
imp 19000 95
imp 8515 19001
imp 19002 95
imp 19003 95
imp 461 19004
imp 19005 95
imp 19006 95
all 19007
imp 19008 95
imp 19009 95
all 19010
imp 19011 95
= 1495 8517
imp 19013 95
all 19014
imp 19015 95
+ 8522 276
= 20 19017
imp 19018 95
all 19019
imp 19020 95
imp 19021 95
imp 19016 19022
imp 19023 95
imp 19024 95
imp 8515 19025
imp 19026 95
imp 19027 95
imp 461 19028
imp 19029 95
imp 19030 95
all 19031
imp 19032 95
imp 19033 95
all 19034
imp 19035 95
imp 19036 18056
imp 2336 19037
imp 2584 19038
imp 19012 19039
all 19040
all 19041
all 19042
all 19043
all 19044
imp 2451 18130
imp 2336 19046
imp 2584 19047
imp 2427 19048
all 19049
all 19050
all 19051
all 19052
all 19053
all 19054
spec 19055 466 3500
spec 19045 20 19056
spec 18988 8 19057
spec 18945 0 19058
spec 18903 276 19059
spec 18873 133 19060
spec 18844 118 19061
mp 2451 19062 3500
mp 18786 19063 3500
mp 2389 19064 3500
mp 2427 19065 3500
mp 8080 19066 3500
mp 2336 19067 3500
subst 2372 0 118 19068 16501
subst 10126 0 1 18803 19069
mp 1445 3500 19070
intro 19071
gen 19072
mp 7797 7799 19073
intro 19074
dne 19075
mp 231 3500 19076
intro 19077
gen 19078
mp 13169 18762 19079
intro 19080
dne 19081
mp 232 3500 19082
intro 19083
gen 19084
mp 18756 18761 19085
intro 19086
dne 19087
intro 19088
intro 19089
intro 19090
gen 19091
gen 19092
gen 19093
gen 19094
mp 2571 7766 19095
subst 2372 0 1 19096 16501
intro 19097
gen 19098
mp 2596 18720 19099
intro 19100
imp 2543 95
all 19102
imp 19103 95
spec 1846 445 3500
spec 19104 0 19105
spec 18759 0 18760
= 226 276
imp 19108 95
imp 225 19109
imp 19110 95
imp 19111 95
all 19112
imp 19113 95
imp 695 19114
imp 19115 95
imp 1235 19116
imp 19117 95
imp 19118 95
all 19119
imp 19120 95
spec 1243 20 3500
spec 19121 0 19122
= 2110 18729
imp 19124 95
all 19125
imp 19126 95
+ 18734 466
= 20 19128
imp 19129 95
all 19130
imp 19131 95
imp 19132 95
imp 19127 19133
imp 19134 95
imp 19135 95
imp 18727 19136
imp 19137 95
imp 19138 95
imp 461 19139
imp 19140 95
imp 19141 95
all 19142
imp 19143 95
imp 19144 95
all 19145
imp 19146 95
= 2139 466
imp 19148 95
imp 312 19149
imp 19150 95
imp 19151 95
all 19152
imp 19153 95
imp 768 19154
imp 19155 95
imp 1446 19156
imp 19157 95
imp 14369 514
imp 19158 19159
imp 19147 19160
= 8011 551
imp 19162 95
imp 7997 19163
imp 19164 95
imp 19165 95
all 19166
imp 19167 95
imp 1425 19168
imp 19169 95
imp 2650 19170
imp 19171 95
imp 19172 2555
imp 8056 19173
all 19174
imp 2462 2555
imp 2451 19176
all 19177
all 19178
imp 2503 1445
= 2110 2029
imp 19181 95
all 19182
imp 19183 95
imp 19184 95
imp 17131 19185
imp 19186 95
imp 19187 95
imp 18754 19188
imp 19189 95
imp 19190 95
all 19191
imp 19192 95
imp 1425 19193
imp 2508 19194
imp 19195 95
imp 7993 19196
imp 19197 95
imp 19198 95
imp 19180 19199
imp 19200 95
imp 2078 197
= 4424 2029
imp 19203 95
all 19204
imp 19205 95
imp 19206 95
imp 17197 19207
imp 19208 95
imp 19209 95
imp 2522 19210
imp 19211 95
imp 19212 95
all 19213
imp 19214 95
imp 2084 19215
imp 2508 19216
imp 19217 95
imp 19202 19218
imp 19219 95
imp 19220 95
imp 2504 19221
imp 19222 95
imp 13140 2555
imp 2240 19224
all 19225
all 19226
all 19227
imp 19223 19228
imp 2806 19229
spec 2563 133 3500
spec 19230 118 19231
mp 2740 19232 3500
mp 19201 19233 3500
spec 19179 20 19234
spec 19175 8 19235
spec 19161 0 19236
mp 2240 19237 3500
mp 2554 19238 3500
mp 2389 19239 3500
imp 14369 197
imp 19158 19241
imp 19147 19242
imp 19172 2565
imp 8056 19244
all 19245
imp 2462 2565
imp 2451 19247
all 19248
all 19249
imp 13140 2565
imp 2240 19251
all 19252
all 19253
all 19254
spec 19255 118 3500
spec 19250 20 19256
spec 19246 8 19257
spec 19243 0 19258
mp 2240 19259 3500
mp 2554 19260 3500
mp 2389 19261 3500
subst 2372 0 1 19262 16501
subst 2594 0 57 19240 19263
mp 16854 16863 19264
mp 95 3500 19265
intro 19266
gen 19267
mp 7797 7799 19268
intro 19269
dne 19270
mp 95 3500 19271
intro 19272
gen 19273
mp 17497 19123 19274
intro 19275
dne 19276
mp 95 3500 19277
intro 19278
gen 19279
mp 18758 19107 19280
intro 19281
dne 19282
mp 95 3500 19283
intro 19284
gen 19285
mp 19103 19106 19286
intro 19287
dne 19288
intro 19289
dne 19290
intro 19291
gen 19292
mp 2573 19101 19293
intro 19294
spec 2497 0 3500
imp 730 320
imp 127 19297
spec 220 8 3500
spec 19298 57 19299
imp 1644 95
imp 1767 95
imp 19302 1810
spec 1305 57 3500
spec 19303 8 19304
= 1495 276
imp 19306 95
all 19307
imp 19308 95
spec 187 133 3500
= 11321 276
imp 19311 95
all 19312
imp 19313 95
= 1495 3455
imp 19315 95
all 19316
imp 19317 95
= 2110 3436
imp 19319 95
all 19320
imp 19321 95
imp 11330 17681
imp 19322 19323
= 4424 20
imp 19325 95
all 19326
imp 19327 95
= 4424 8
imp 19329 95
all 19330
imp 19331 95
imp 114 19332
imp 19328 19333
all 19334
spec 131 274 3500
spec 19335 8843 19336
spec 19324 133 19337
+ 20 20
= 0 3455
* 20 12334
* 118 12334
= 19342 0
* 20 57
+ 19344 19344
* 118 57
+ 19346 19346
= 19347 0
+ 20 19344
+ 118 19346
= 19350 119
spec 59 20 3500
refl 19349
law 19353
subst 19351 19344 20 19352 19354
+ 0 19346
= 19347 19356
refl 19345
law 19358
subst 19357 19344 20 19352 19359
subst 19348 19349 19339 19355 19360
* 118 234
+ 19346 704
= 19362 19363
* 133 11
+ 313 1938
= 19365 19366
all 19367
spec 80 20 3500
spec 19368 57 19369
spec 19364 57 19370
subst 19343 19345 19339 19361 19371
= 3455 704
= 0 12334
add0 57
law 19375
subst 12357 8935 57 19376 12359
subst 12355 12356 445 19377 12362
refl 12334
law 19379
subst 19374 12334 445 19378 19380
refl 8843
law 19382
subst 19373 445 12334 19381 19383
subst 10939 19341 19339 19372 19384
subst 19340 8843 19339 19385 19383
* 12334 20
* 12334 118
= 19388 0
+ 3239 3239
+ 4321 4321
= 19391 0
+ 20 3239
+ 118 4321
= 19394 119
refl 19393
law 19396
subst 19395 3239 20 10206 19397
+ 0 4321
= 19391 19399
refl 19390
law 19401
subst 19400 3239 20 10206 19402
subst 19392 19393 19339 19398 19403
* 12334 0
+ 61 61
= 19405 19406
* 11812 0
+ 61 65
= 19408 19409
all 19410
spec 86 57 3500
spec 19411 57 19412
spec 19407 20 19413
subst 19389 19390 19339 19404 19414
= 8870 650
refl 3451
law 19417
subst 19416 445 12334 19381 19418
subst 11989 19387 19339 19415 19419
subst 11989 19339 8843 19386 19420
= 0 8870
subst 19422 3451 19339 19420 19418
subst 10939 19339 3451 19423 19385
= 175 2048
imp 19425 95
all 19426
imp 19427 95
imp 19428 2044
all 19429
all 19430
s 8865
+ 19432 0
s 546
* 19434 8
s 19435
= 19433 19436
imp 19437 95
all 19438
imp 19439 95
* 0 19436
+ 19441 8865
= 20 19442
imp 19443 95
all 19444
imp 19445 95
imp 19446 95
imp 19440 19447
imp 19448 95
imp 19449 95
imp 19431 19450
imp 19451 95
imp 19452 95
imp 461 19453
imp 19454 95
imp 19455 95
all 19456
imp 19457 95
imp 19458 95
all 19459
imp 19460 95
= 275 274
imp 19462 95
all 19463
imp 19464 95
imp 2503 2079
= 298 8031
imp 19467 95
all 19468
imp 19469 95
+ 8036 118
= 20 19471
imp 19472 95
all 19473
imp 19474 95
imp 19475 95
imp 19470 19476
imp 19477 95
imp 19478 95
imp 8029 19479
imp 19480 95
imp 19481 95
imp 461 19482
imp 19483 95
imp 19484 95
all 19485
imp 19486 95
imp 19487 95
all 19488
imp 19489 95
imp 19490 19210
imp 19491 95
imp 19492 95
all 19493
imp 19494 95
imp 2084 19495
imp 2508 19496
imp 19497 95
imp 2080 19498
imp 19499 95
imp 19500 95
imp 19466 19501
imp 19502 95
= 1495 277
imp 19504 95
all 19505
imp 19506 95
= 175 2111
imp 19508 95
all 19509
imp 19510 95
imp 19511 2044
all 19512
all 19513
s 3515
* 19515 8
s 19516
= 298 19517
imp 19518 95
all 19519
imp 19520 95
* 0 19517
+ 19522 118
= 20 19523
imp 19524 95
all 19525
imp 19526 95
imp 19527 95
imp 19521 19528
imp 19529 95
imp 19530 95
imp 19514 19531
imp 19532 95
imp 19533 95
imp 461 19534
imp 19535 95
imp 19536 95
all 19537
imp 19538 95
imp 19539 95
all 19540
imp 19541 95
imp 19542 17681
imp 19507 19543
imp 19503 19544
imp 2508 19545
imp 2503 2078
= 298 2113
imp 19548 95
all 19549
imp 19550 95
+ 2118 118
= 20 19552
imp 19553 95
all 19554
imp 19555 95
imp 19556 95
imp 19551 19557
imp 19558 95
imp 19559 95
imp 2109 19560
imp 19561 95
imp 19562 95
imp 461 19563
imp 19564 95
imp 19565 95
all 19566
imp 19567 95
imp 19568 95
all 19569
imp 19570 95
= 2049 2029
imp 19572 95
all 19573
imp 19574 95
imp 19575 95
imp 17298 19576
imp 19577 95
imp 19578 95
imp 19571 19579
imp 19580 95
imp 19581 95
all 19582
imp 19583 95
imp 2925 19584
imp 2508 19585
imp 19586 95
imp 2921 19587
imp 19588 95
imp 19589 95
imp 19547 19590
imp 19591 95
imp 2522 19332
imp 17677 19593
imp 19592 19594
imp 2508 19595
all 19596
imp 2503 231
imp 3689 231
imp 2216 1479
imp 19600 95
imp 19601 95
imp 461 19602
imp 19603 95
imp 19604 95
all 19605
imp 19606 95
imp 19607 95
all 19608
imp 19609 95
= 11 1026
imp 19611 95
all 19612
imp 19613 95
= 2896 2029
imp 19615 95
all 19616
imp 19617 95
imp 19618 95
imp 19614 19619
imp 19620 95
imp 19621 95
imp 19610 19622
imp 19623 95
imp 19624 95
all 19625
imp 19626 95
imp 3694 19627
imp 2508 19628
imp 19629 95
imp 19599 19630
imp 19631 95
imp 19632 95
imp 19598 19633
imp 19634 95
= 2049 8
imp 19636 95
all 19637
imp 19638 95
imp 2522 19639
imp 1520 19640
imp 19635 19641
imp 2508 19642
all 19643
all 19644
= 1495 2029
imp 19646 95
all 19647
imp 19648 95
imp 19649 95
imp 1494 19650
imp 19651 95
imp 19652 95
imp 19610 19653
imp 19654 95
imp 19655 95
all 19656
imp 19657 95
imp 768 19658
imp 2508 19659
imp 19660 95
imp 1446 19661
imp 19662 95
imp 19663 95
imp 19598 19664
imp 19665 95
imp 2522 1524
imp 1520 19667
imp 19666 19668
imp 2508 19669
all 19670
all 19671
all 19672
spec 1548 445 3500
spec 19673 133 19674
spec 19645 118 19675
spec 19597 297 19676
spec 19546 8843 19677
mp 2508 19678 11307
mp 19201 19679 3500
spec 98 297 3500
mp 19465 19680 19681
s 3455
+ 19683 0
= 19684 19517
imp 19685 95
all 19686
imp 19687 95
+ 19522 3455
= 20 19689
imp 19690 95
all 19691
imp 19692 95
imp 19693 95
imp 19688 19694
imp 19695 95
imp 19696 95
imp 19514 19697
imp 19698 95
imp 19699 95
imp 461 19700
imp 19701 95
imp 19702 95
all 19703
imp 19704 95
imp 19705 95
all 19706
imp 19707 95
imp 18754 19708
imp 550 2044
all 19710
all 19711
= 19684 573
imp 19713 95
all 19714
imp 19715 95
+ 578 3455
= 20 19717
imp 19718 95
all 19719
imp 19720 95
imp 19721 95
imp 19716 19722
imp 19723 95
imp 19724 95
imp 19712 19725
imp 19726 95
imp 19727 95
imp 461 19728
imp 19729 95
imp 19730 95
all 19731
imp 19732 95
imp 19733 95
all 19734
imp 19735 95
imp 2522 19736
all 19737
spec 1105 445 3500
spec 19738 118 19739
spec 19709 20 19740
mp 2240 19741 3500
mp 19461 19682 19742
subst 17681 8843 3451 19424 19743
subst 17681 3451 8843 19421 19744
mp 19318 19338 19745
imp 1644 19314
imp 19314 1644
imp 19748 95
imp 19747 19749
= 314 466
imp 19751 95
all 19752
imp 19753 95
imp 730 19754
imp 19754 730
imp 19756 95
imp 19755 19757
imp 19758 95
imp 19158 19759
imp 768 19760
+ 12938 0
= 19762 551
imp 19763 95
all 19764
imp 19765 95
imp 210 19766
imp 19766 210
imp 19768 95
imp 19767 19769
imp 19770 95
imp 19172 19771
imp 1425 19772
all 19773
all 18098
imp 19775 95
imp 210 19776
imp 19776 210
imp 19778 95
imp 19777 19779
imp 19780 95
imp 2462 19781
imp 238 19782
all 19783
all 19784
spec 1606 133 3500
spec 19785 20 19786
spec 19774 8 19787
spec 19761 445 19788
imp 18754 264
imp 2522 264
all 19791
spec 1187 445 3500
mp 2319 19793 4239
spec 19792 118 19794
spec 19790 20 19795
mp 2240 19796 3500
mp 238 19789 19797
mp 2554 19798 3500
mp 19747 3500 3500
intro 19800
intro 19801
mp 19750 19799 19802
intro 19803
dne 19804
mp 1644 19805 3500
mp 19314 19746 19806
mp 19309 19310 19807
intro 19808
mp 19301 19305 19809
mp 1637 19300 19810
+ 19346 0
= 19812 276
imp 19813 95
all 19814
imp 19815 95
imp 695 19816
imp 19816 695
imp 19818 95
imp 19817 19819
spec 19761 57 19788
mp 238 19821 19797
mp 2554 19822 3500
mp 19818 3500 3500
intro 19824
intro 19825
mp 19820 19823 19826
intro 19827
dne 19828
= 119 276
imp 19830 95
all 19831
imp 19832 95
= 19812 118
imp 19834 95
all 19835
imp 19836 95
* 133 57
+ 19838 0
= 19839 133
imp 19840 95
all 19841
imp 19842 95
= 19839 8
imp 19844 95
all 19845
imp 19846 95
imp 940 19847
imp 19843 19848
* 276 57
+ 19850 0
= 19851 20
imp 19852 95
all 19853
imp 19854 95
= 19851 8
imp 19856 95
all 19857
imp 19858 95
imp 114 19859
imp 19855 19860
all 19861
spec 131 19344 3500
spec 19862 20 19863
spec 19849 133 19864
= 19344 20
= 19346 0
imp 19867 19847
spec 116 19344 3500
spec 19868 20 19869
mp 19866 19870 19352
mp 19837 19865 19871
= 1439 276
imp 19873 95
all 19874
imp 19875 95
= 134 466
imp 19877 95
all 19878
imp 19879 95
imp 4216 940
imp 19880 19881
= 1439 20
imp 19883 95
all 19884
imp 19885 95
imp 114 4256
imp 19886 19887
all 19888
spec 131 20 3500
spec 19889 133 19890
spec 19882 133 19891
imp 18754 17131
imp 19876 19893
imp 19503 19894
imp 2084 19895
= 28 466
imp 19897 95
all 19898
imp 19899 95
imp 2522 17197
imp 19900 19901
imp 19592 19902
imp 2925 19903
all 19904
imp 2522 17298
imp 783 19906
imp 19635 19907
imp 3694 19908
all 19909
all 19910
imp 2522 772
imp 783 19912
imp 19666 19913
imp 768 19914
all 19915
all 19916
all 19917
spec 1632 445 3500
spec 19918 133 19919
spec 19911 118 19920
spec 19905 118 19921
spec 19896 20 19922
mp 1425 19923 17149
mp 19201 19924 3500
mp 17780 19925 17813
mp 2240 19926 3500
mp 19833 19892 19927
= 133 133
imp 10375 4216
spec 116 133 3500
spec 19930 133 19931
refl 133
law 19933
mp 19929 19932 19934
mp 19876 19928 19935
mp 19833 19872 19936
mp 19816 19829 19937
mp 695 19811 19938
subst 18775 8 57 19939 3500
mp 2496 19296 19940
intro 19941
intro 19942
intro 19943
gen 19944
gen 19945
gen 19946
intro 19947
intro 19948
gen 19949
gen 19950
mp 2564 19295 19951
intro 19952
imp 2313 7504
= 9160 57
imp 19955 95
all 19956
imp 19957 95
imp 19958 95
imp 2508 19959
imp 19960 95
imp 2319 19961
imp 19962 95
imp 19954 19963
imp 19964 95
imp 2313 2652
= 2722 57
imp 19967 95
all 19968
imp 19969 95
imp 19970 95
imp 2721 19971
imp 19972 95
imp 2319 19973
imp 19974 95
imp 19966 19975
imp 19976 95
imp 2496 110
imp 19977 19978
all 19979
imp 231 2652
= 1285 57
imp 19982 95
all 19983
imp 19984 95
imp 19985 95
imp 1043 19986
imp 19987 95
imp 238 19988
imp 19989 95
imp 19981 19990
imp 19991 95
= 1247 57
imp 19993 95
all 19994
imp 19995 95
imp 19996 95
imp 225 19997
imp 19998 95
imp 238 19999
imp 20000 95
imp 2671 20001
imp 20002 95
imp 20003 110
imp 19992 20004
all 20005
all 20006
spec 1301 57 3500
spec 20007 445 20008
spec 19980 0 20009
spec 19979 57 20010
mp 2496 20011 3500
+ 9659 57
= 20013 57
imp 20014 95
imp 2508 20015
imp 20016 95
+ 9659 0
= 20018 57
imp 20019 95
imp 2377 20020
imp 20021 95
imp 20022 2496
= 3434 57
imp 20024 95
imp 2377 20025
imp 20026 95
imp 20027 2496
all 20028
= 226 57
imp 20030 95
imp 225 20031
imp 20032 95
imp 20033 20003
all 20034
all 20035
spec 1262 57 3500
spec 20036 445 20037
spec 20029 1 20038
spec 20023 57 20039
= 446 9
imp 20041 95
all 20042
imp 20043 95
imp 264 20044
spec 181 57 3500
spec 20045 57 20046
spec 98 57 3500
mp 16858 20047 20048
mp 2508 3500 20049
= 20013 0
+ 0 57
= 20013 20052
= 9659 0
* 12334 1
mul0 12334
law 20056
= 9659 51
refl 9659
law 20059
subst 20058 445 12334 19381 20060
subst 20054 20055 1 20057 20061
refl 20013
law 20063
subst 20053 9659 1 20062 20064
subst 20051 9360 57 9412 20065
mp 20014 20050 20066
intro 20067
mp 20017 20040 20068
mp 19965 20012 20069
intro 20070
gen 20071
mp 2498 19953 20072
intro 20073
+ 3671 2024
= 175 20075
imp 20076 95
all 20077
imp 20078 95
imp 20079 2044
all 20080
all 20081
+ 3009 1447
s 20083
* 20084 8
s 20085
= 298 20086
imp 20087 95
all 20088
imp 20089 95
* 0 20086
+ 20091 118
= 20 20092
imp 20093 95
all 20094
imp 20095 95
imp 20096 95
imp 20090 20097
imp 20098 95
imp 20099 95
imp 20082 20100
imp 20101 95
imp 20102 95
imp 461 20103
imp 20104 95
imp 20105 95
all 20106
imp 20107 95
imp 20108 95
all 20109
imp 20110 95
imp 20111 95
all 20112
+ 1447 466
spec 18759 20114 18760
= 226 2263
imp 20116 95
imp 225 20117
imp 20118 95
imp 20119 95
all 20120
imp 20121 95
imp 695 20122
imp 20123 95
imp 1235 20124
imp 20125 95
imp 20126 95
all 20127
spec 3685 0 3686
+ 4812 2263
= 175 20130
imp 20131 95
all 20132
imp 20133 95
imp 20134 2044
all 20135
all 20136
+ 4753 2272
s 20138
* 20139 8
s 20140
= 298 20141
imp 20142 95
all 20143
imp 20144 95
* 0 20141
+ 20146 118
= 20 20147
imp 20148 95
all 20149
imp 20150 95
imp 20151 95
imp 20145 20152
imp 20153 95
imp 20154 95
imp 20137 20155
imp 20156 95
imp 20157 95
imp 461 20158
imp 20159 95
imp 20160 95
all 20161
imp 20162 95
imp 20163 95
all 20164
imp 20165 95
imp 20166 95
all 20167
spec 18759 2273 18760
= 226 4753
imp 20170 95
imp 225 20171
imp 20172 95
imp 20173 95
all 20174
imp 20175 95
imp 695 20176
imp 20177 95
imp 1235 20178
imp 20179 95
imp 20180 95
all 20181
= 226 4809
imp 20183 95
imp 225 20184
imp 20185 95
imp 20186 95
all 20187
imp 20188 95
imp 695 20189
imp 20190 95
imp 1235 20191
imp 20192 95
imp 20193 95
all 20194
imp 20195 95
spec 1243 2263 3500
spec 20196 0 20197
= 466 8
imp 2313 20199
= 4429 20
imp 20201 95
all 20202
imp 20203 95
imp 20204 95
imp 4428 20205
imp 20206 95
imp 2319 20207
imp 20208 95
imp 20200 20209
imp 20210 95
= 551 20
imp 2313 20212
= 15174 118
imp 20214 95
all 20215
imp 20216 95
imp 20217 95
imp 15173 20218
imp 20219 95
imp 2319 20220
imp 20221 95
imp 20213 20222
imp 20223 95
imp 14369 16350
imp 20224 20225
imp 3008 110
imp 2733 20227
all 20228
spec 13077 445 13078
spec 20229 466 20230
spec 20226 0 20231
imp 2313 16350
= 15174 8
imp 20234 95
all 20235
imp 20236 95
imp 20237 95
imp 15173 20238
imp 20239 95
imp 2319 20240
imp 20241 95
imp 20233 20242
imp 20243 95
= 244 4809
imp 20245 95
imp 242 20246
imp 20247 95
imp 20248 95
all 20249
imp 20250 95
imp 238 20251
imp 20252 95
imp 233 20253
imp 20254 95
+ 4760 4753
= 175 20256
imp 20257 95
all 20258
imp 20259 95
imp 20260 2044
all 20261
all 20262
s 20130
* 20264 8
s 20265
= 1495 20266
imp 20267 95
all 20268
imp 20269 95
* 0 20266
+ 20271 276
= 20 20272
imp 20273 95
all 20274
imp 20275 95
imp 20276 95
imp 20270 20277
imp 20278 95
imp 20279 95
imp 20263 20280
imp 20281 95
imp 20282 95
imp 461 20283
imp 20284 95
imp 20285 95
all 20286
imp 20287 95
imp 20288 95
all 20289
imp 20290 95
= 13288 3009
imp 20292 95
imp 3724 20293
imp 20294 95
imp 20295 95
all 20296
imp 20297 95
imp 3720 20298
imp 20299 95
imp 13286 20300
imp 20301 95
= 6915 8517
imp 20303 95
all 20304
imp 20305 95
+ 8522 2102
= 20 20307
imp 20308 95
all 20309
imp 20310 95
imp 20311 95
imp 20306 20312
imp 20313 95
imp 20314 95
imp 8515 20315
imp 20316 95
imp 20317 95
imp 461 20318
imp 20319 95
imp 20320 95
all 20321
imp 20322 95
imp 20323 95
all 20324
imp 20325 95
imp 4747 3849
* 3671 3009
+ 20328 0
= 20329 4809
imp 20330 95
imp 4757 20331
imp 20332 95
imp 20333 95
all 20334
imp 20335 95
imp 4752 20336
imp 20337 95
imp 20327 20338
imp 20339 95
imp 4879 3897
* 4753 2263
+ 20342 0
= 20343 4812
imp 20344 95
imp 4888 20345
imp 20346 95
imp 20347 95
all 20348
imp 20349 95
imp 4884 20350
imp 20351 95
imp 20341 20352
imp 20353 95
= 8308 13646
imp 20355 95
all 20356
imp 20357 95
+ 13651 2024
= 20 20359
imp 20360 95
all 20361
imp 20362 95
imp 20363 95
imp 20358 20364
imp 20365 95
imp 20366 95
imp 13644 20367
imp 20368 95
imp 20369 95
imp 461 20370
imp 20371 95
imp 20372 95
all 20373
imp 20374 95
imp 20375 95
all 20376
imp 20377 95
= 13365 2263
imp 20379 95
imp 3751 20380
imp 20381 95
imp 20382 95
all 20383
imp 20384 95
imp 3747 20385
imp 20386 95
imp 13363 20387
imp 20388 95
+ 4841 4809
= 175 20390
imp 20391 95
all 20392
imp 20393 95
imp 20394 2044
all 20395
all 20396
+ 4850 3671
s 20398
* 20399 8
s 20400
= 2110 20401
imp 20402 95
all 20403
imp 20404 95
* 0 20401
+ 20406 466
= 20 20407
imp 20408 95
all 20409
imp 20410 95
imp 20411 95
imp 20405 20412
imp 20413 95
imp 20414 95
imp 20397 20415
imp 20416 95
imp 20417 95
imp 461 20418
imp 20419 95
imp 20420 95
all 20421
imp 20422 95
imp 20423 95
all 20424
imp 20425 95
= 314 4812
imp 20427 95
imp 312 20428
imp 20429 95
imp 20430 95
all 20431
imp 20432 95
imp 768 20433
imp 20434 95
imp 5703 20435
imp 20436 95
imp 20437 14543
imp 20426 20438
imp 20389 20439
imp 20378 20440
imp 20354 20441
imp 4878 20442
imp 4986 4747
* 4809 3671
+ 20445 0
= 20446 4850
imp 20447 95
imp 4995 20448
imp 20449 95
imp 20450 95
all 20451
imp 20452 95
imp 4991 20453
imp 20454 95
imp 20444 20455
imp 20456 95
= 8430 13791
imp 20458 95
all 20459
imp 20460 95
+ 13796 2272
= 20 20462
imp 20463 95
all 20464
imp 20465 95
imp 20466 95
imp 20461 20467
imp 20468 95
imp 20469 95
imp 13788 20470
imp 20471 95
imp 20472 95
imp 461 20473
imp 20474 95
imp 20475 95
all 20476
imp 20477 95
imp 20478 95
all 20479
imp 20480 95
= 13462 3671
imp 20482 95
imp 3778 20483
imp 20484 95
imp 20485 95
all 20486
imp 20487 95
imp 3774 20488
imp 20489 95
imp 13460 20490
imp 20491 95
+ 4775 4812
= 175 20493
imp 20494 95
all 20495
imp 20496 95
imp 20497 2044
all 20498
all 20499
s 20256
* 20501 8
s 20502
= 275 20503
imp 20504 95
all 20505
imp 20506 95
* 0 20503
+ 20508 133
= 20 20509
imp 20510 95
all 20511
imp 20512 95
imp 20513 95
imp 20507 20514
imp 20515 95
imp 20516 95
imp 20500 20517
imp 20518 95
imp 20519 95
imp 461 20520
imp 20521 95
imp 20522 95
all 20523
imp 20524 95
imp 20525 95
all 20526
imp 20527 95
= 226 4850
imp 20529 95
imp 225 20530
imp 20531 95
imp 20532 95
all 20533
imp 20534 95
imp 695 20535
imp 20536 95
imp 1235 20537
imp 20538 95
imp 20539 16618
imp 20528 20540
imp 20492 20541
imp 20481 20542
imp 20457 20543
imp 4985 20544
all 20545
imp 5094 4879
* 4812 4753
+ 20548 0
= 20549 4760
imp 20550 95
imp 5103 20551
imp 20552 95
imp 20553 95
all 20554
imp 20555 95
imp 5099 20556
imp 20557 95
imp 20547 20558
imp 20559 95
= 6423 13922
imp 20561 95
all 20562
imp 20563 95
+ 13927 3009
= 20 20565
imp 20566 95
all 20567
imp 20568 95
imp 20569 95
imp 20564 20570
imp 20571 95
imp 20572 95
imp 13920 20573
imp 20574 95
imp 20575 95
imp 461 20576
imp 20577 95
imp 20578 95
all 20579
imp 20580 95
imp 20581 95
all 20582
imp 20583 95
imp 4454 231
* 2024 118
+ 20586 0
= 20587 4753
imp 20588 95
imp 13550 20589
imp 20590 95
imp 20591 95
all 20592
imp 20593 95
imp 13546 20594
imp 20595 95
imp 20585 20596
imp 20597 95
+ 4790 4850
= 175 20599
imp 20600 95
all 20601
imp 20602 95
imp 20603 2044
all 20604
all 20605
s 20390
* 20607 8
s 20608
= 275 20609
imp 20610 95
all 20611
imp 20612 95
* 0 20609
+ 20614 133
= 20 20615
imp 20616 95
all 20617
imp 20618 95
imp 20619 95
imp 20613 20620
imp 20621 95
imp 20622 95
imp 20606 20623
imp 20624 95
imp 20625 95
imp 461 20626
imp 20627 95
imp 20628 95
all 20629
imp 20630 95
imp 20631 95
all 20632
imp 20633 95
= 226 4760
imp 20635 95
imp 225 20636
imp 20637 95
imp 20638 95
all 20639
imp 20640 95
imp 695 20641
imp 20642 95
imp 1235 20643
imp 20644 95
imp 20645 320
imp 20634 20646
imp 20598 20647
imp 20584 20648
imp 20560 20649
imp 5093 20650
all 20651
all 20652
imp 5203 4986
* 4850 4809
+ 20655 0
= 20656 4841
imp 20657 95
imp 5212 20658
imp 20659 95
imp 20660 95
all 20661
imp 20662 95
imp 5208 20663
imp 20664 95
imp 20654 20665
imp 20666 95
= 2110 4815
imp 20668 95
all 20669
imp 20670 95
+ 4820 466
= 20 20672
imp 20673 95
all 20674
imp 20675 95
imp 20676 95
imp 20671 20677
imp 20678 95
imp 20679 95
imp 4808 20680
imp 20681 95
imp 20682 95
imp 461 20683
imp 20684 95
imp 20685 95
all 20686
imp 20687 95
imp 20688 95
all 20689
imp 20690 95
= 2139 4809
imp 20692 95
imp 312 20693
imp 20694 95
imp 20695 95
all 20696
imp 20697 95
imp 768 20698
imp 20699 95
imp 1446 20700
imp 20701 95
+ 4891 4760
= 175 20703
imp 20704 95
all 20705
imp 20706 95
imp 20707 2044
all 20708
all 20709
s 20493
* 20711 8
s 20712
= 275 20713
imp 20714 95
all 20715
imp 20716 95
* 0 20713
+ 20718 133
= 20 20719
imp 20720 95
all 20721
imp 20722 95
imp 20723 95
imp 20717 20724
imp 20725 95
imp 20726 95
imp 20710 20727
imp 20728 95
imp 20729 95
imp 461 20730
imp 20731 95
imp 20732 95
all 20733
imp 20734 95
imp 20735 95
all 20736
imp 20737 95
= 226 4841
imp 20739 95
imp 225 20740
imp 20741 95
imp 20742 95
all 20743
imp 20744 95
imp 695 20745
imp 20746 95
imp 1235 20747
imp 20748 95
imp 20749 320
imp 20738 20750
imp 20702 20751
imp 20691 20752
imp 20667 20753
imp 5202 20754
all 20755
all 20756
all 20757
= 5364 4775
imp 20759 95
imp 5347 20760
imp 20761 95
imp 20762 95
all 20763
imp 20764 95
imp 5343 20765
imp 20766 95
imp 5362 20767
imp 20768 95
= 2110 4853
imp 20770 95
all 20771
imp 20772 95
+ 4858 466
= 20 20774
imp 20775 95
all 20776
imp 20777 95
imp 20778 95
imp 20773 20779
imp 20780 95
imp 20781 95
imp 4848 20782
imp 20783 95
imp 20784 95
imp 461 20785
imp 20786 95
imp 20787 95
all 20788
imp 20789 95
imp 20790 95
all 20791
imp 20792 95
+ 4998 4841
= 175 20794
imp 20795 95
all 20796
imp 20797 95
imp 20798 2044
all 20799
all 20800
s 20599
* 20802 8
s 20803
= 275 20804
imp 20805 95
all 20806
imp 20807 95
* 0 20804
+ 20809 133
= 20 20810
imp 20811 95
all 20812
imp 20813 95
imp 20814 95
imp 20808 20815
imp 20816 95
imp 20817 95
imp 20801 20818
imp 20819 95
imp 20820 95
imp 461 20821
imp 20822 95
imp 20823 95
all 20824
imp 20825 95
imp 20826 95
all 20827
imp 20828 95
= 226 4775
imp 20830 95
imp 225 20831
imp 20832 95
imp 20833 95
all 20834
imp 20835 95
imp 695 20836
imp 20837 95
imp 1235 20838
imp 20839 95
imp 20840 320
imp 20829 20841
imp 2150 20842
imp 20793 20843
imp 20769 20844
imp 5337 20845
all 20846
all 20847
all 20848
all 20849
= 2049 5445
imp 20851 95
all 20852
imp 20853 95
+ 5450 603
= 20 20855
imp 20856 95
all 20857
imp 20858 95
imp 20859 95
imp 20854 20860
imp 20861 95
imp 20862 95
imp 5441 20863
imp 20864 95
imp 20865 95
imp 461 20866
imp 20867 95
imp 20868 95
all 20869
imp 20870 95
imp 20871 95
all 20872
imp 20873 95
= 2090 4790
imp 20875 95
imp 2088 20876
imp 20877 95
imp 20878 95
all 20879
imp 20880 95
imp 2084 20881
imp 20882 95
imp 2080 20883
imp 20884 95
= 2110 4960
imp 20886 95
all 20887
imp 20888 95
+ 4965 466
= 20 20890
imp 20891 95
all 20892
imp 20893 95
imp 20894 95
imp 20889 20895
imp 20896 95
imp 20897 95
imp 4956 20898
imp 20899 95
imp 20900 95
imp 461 20901
imp 20902 95
imp 20903 95
all 20904
imp 20905 95
imp 20906 95
all 20907
imp 20908 95
+ 5106 4775
= 175 20910
imp 20911 95
all 20912
imp 20913 95
imp 20914 2044
all 20915
all 20916
s 20703
* 20918 8
s 20919
= 275 20920
imp 20921 95
all 20922
imp 20923 95
* 0 20920
+ 20925 133
= 20 20926
imp 20927 95
all 20928
imp 20929 95
imp 20930 95
imp 20924 20931
imp 20932 95
imp 20933 95
imp 20917 20934
imp 20935 95
imp 20936 95
imp 461 20937
imp 20938 95
imp 20939 95
all 20940
imp 20941 95
imp 20942 95
all 20943
imp 20944 95
= 226 4790
imp 20946 95
imp 225 20947
imp 20948 95
imp 20949 95
all 20950
imp 20951 95
imp 695 20952
imp 20953 95
imp 1235 20954
imp 20955 95
imp 20956 320
imp 20945 20957
imp 2150 20958
imp 20909 20959
imp 20885 20960
imp 20874 20961
all 20962
all 20963
all 20964
all 20965
all 20966
= 2049 5541
imp 20968 95
all 20969
imp 20970 95
+ 5546 603
= 20 20972
imp 20973 95
all 20974
imp 20975 95
imp 20976 95
imp 20971 20977
imp 20978 95
imp 20979 95
imp 5538 20980
imp 20981 95
imp 20982 95
imp 461 20983
imp 20984 95
imp 20985 95
all 20986
imp 20987 95
imp 20988 95
all 20989
imp 20990 95
= 2090 4891
imp 20992 95
imp 2088 20993
imp 20994 95
imp 20995 95
all 20996
imp 20997 95
imp 2084 20998
imp 20999 95
imp 2080 21000
imp 21001 95
+ 5215 2102
= 175 21003
imp 21004 95
all 21005
imp 21006 95
imp 21007 2044
all 21008
all 21009
+ 4998 1026
s 21011
* 21012 8
s 21013
= 275 21014
imp 21015 95
all 21016
imp 21017 95
* 0 21014
+ 21019 133
= 20 21020
imp 21021 95
all 21022
imp 21023 95
imp 21024 95
imp 21018 21025
imp 21026 95
imp 21027 95
imp 21010 21028
imp 21029 95
imp 21030 95
imp 461 21031
imp 21032 95
imp 21033 95
all 21034
imp 21035 95
imp 21036 95
all 21037
imp 21038 95
= 226 4891
imp 21040 95
imp 225 21041
imp 21042 95
imp 21043 95
all 21044
imp 21045 95
imp 695 21046
imp 21047 95
imp 1235 21048
imp 21049 95
imp 21050 320
imp 21039 21051
imp 2150 21052
imp 2138 21053
imp 21002 21054
imp 20991 21055
all 21056
all 21057
all 21058
all 21059
all 21060
all 21061
= 2090 4998
imp 21063 95
imp 2088 21064
imp 21065 95
imp 21066 95
all 21067
imp 21068 95
imp 2084 21069
imp 21070 95
imp 2080 21071
imp 21072 95
= 226 4998
imp 21074 95
imp 225 21075
imp 21076 95
imp 21077 95
all 21078
imp 21079 95
imp 695 21080
imp 21081 95
imp 1235 21082
imp 21083 95
imp 21084 320
imp 2187 21085
imp 2150 21086
imp 2138 21087
imp 21073 21088
imp 2077 21089
all 21090
all 21091
all 21092
all 21093
all 21094
all 21095
all 21096
spec 2212 4753 3500
spec 21097 3671 21098
spec 21062 2024 21099
spec 20967 2263 21100
spec 20850 2272 21101
spec 20758 603 21102
spec 20653 551 21103
spec 20546 20 21104
spec 20443 8 21105
mp 4840 21106 3500
mp 20340 21107 3500
mp 20326 21108 3500
mp 20302 21109 3500
mp 20291 21110 3500
mp 20255 21111 3500
subst 20244 551 8 21112 3500
mp 20211 20232 21113
mp 2389 21114 3500
subst 2747 466 0 21115 16504
= 2090 4812
imp 21117 95
imp 2088 21118
imp 21119 95
imp 21120 95
all 21121
imp 21122 95
imp 2084 21123
imp 21124 95
imp 2080 21125
imp 21126 95
= 2049 20266
imp 21128 95
all 21129
imp 21130 95
+ 20271 603
= 20 21132
imp 21133 95
all 21134
imp 21135 95
imp 21136 95
imp 21131 21137
imp 21138 95
imp 21139 95
imp 20263 21140
imp 21141 95
imp 21142 95
imp 461 21143
imp 21144 95
imp 21145 95
all 21146
imp 21147 95
imp 21148 95
all 21149
imp 21150 95
= 2896 20401
imp 21152 95
all 21153
imp 21154 95
+ 20406 1026
= 20 21156
imp 21157 95
all 21158
imp 21159 95
imp 21160 95
imp 21155 21161
imp 21162 95
imp 21163 95
imp 20397 21164
imp 21165 95
imp 21166 95
imp 461 21167
imp 21168 95
imp 21169 95
all 21170
imp 21171 95
imp 21172 95
all 21173
imp 21174 95
= 2931 4850
imp 21176 95
imp 2929 21177
imp 21178 95
imp 21179 95
all 21180
imp 21181 95
imp 2925 21182
imp 21183 95
imp 2921 21184
imp 21185 95
= 2139 4812
imp 21187 95
imp 312 21188
imp 21189 95
imp 21190 95
all 21191
imp 21192 95
imp 768 21193
imp 21194 95
imp 1446 21195
imp 21196 95
imp 14369 10126
imp 21197 21198
imp 20426 21199
imp 13389 21200
imp 21186 21201
imp 21175 21202
= 8127 20503
imp 21204 95
all 21205
imp 21206 95
+ 20508 1447
= 20 21208
imp 21209 95
all 21210
imp 21211 95
imp 21212 95
imp 21207 21213
imp 21214 95
imp 21215 95
imp 20500 21216
imp 21217 95
imp 21218 95
imp 461 21219
imp 21220 95
imp 21221 95
all 21222
imp 21223 95
imp 21224 95
all 21225
imp 21226 95
= 8171 4760
imp 21228 95
imp 3698 21229
imp 21230 95
imp 21231 95
all 21232
imp 21233 95
imp 3694 21234
imp 21235 95
imp 8169 21236
imp 21237 95
= 4424 20503
imp 21239 95
all 21240
imp 21241 95
+ 20508 551
= 20 21243
imp 21244 95
all 21245
imp 21246 95
imp 21247 95
imp 21242 21248
imp 21249 95
imp 21250 95
imp 20500 21251
imp 21252 95
imp 21253 95
imp 461 21254
imp 21255 95
imp 21256 95
all 21257
imp 21258 95
imp 21259 95
all 21260
imp 21261 95
= 8011 4850
imp 21263 95
imp 7997 21264
imp 21265 95
imp 21266 95
all 21267
imp 21268 95
imp 1425 21269
imp 21270 95
imp 2650 21271
imp 21272 95
imp 2389 10375
imp 21273 21274
imp 21262 21275
imp 13231 21276
imp 21238 21277
imp 21227 21278
all 21279
= 6915 20609
imp 21281 95
all 21282
imp 21283 95
+ 20614 2102
= 20 21285
imp 21286 95
all 21287
imp 21288 95
imp 21289 95
imp 21284 21290
imp 21291 95
imp 21292 95
imp 20606 21293
imp 21294 95
imp 21295 95
imp 461 21296
imp 21297 95
imp 21298 95
all 21299
imp 21300 95
imp 21301 95
all 21302
imp 21303 95
= 13288 4841
imp 21305 95
imp 3724 21306
imp 21307 95
imp 21308 95
all 21309
imp 21310 95
imp 3720 21311
imp 21312 95
imp 13286 21313
imp 21314 95
= 466 551
imp 2313 21316
= 4429 603
imp 21318 95
all 21319
imp 21320 95
imp 21321 95
imp 4428 21322
imp 21323 95
imp 2319 21324
imp 21325 95
imp 21317 21326
imp 21327 95
= 1495 20609
imp 21329 95
all 21330
imp 21331 95
+ 20614 276
= 20 21333
imp 21334 95
all 21335
imp 21336 95
imp 21337 95
imp 21332 21338
imp 21339 95
imp 21340 95
imp 20606 21341
imp 21342 95
imp 21343 95
imp 461 21344
imp 21345 95
imp 21346 95
all 21347
imp 21348 95
imp 21349 95
all 21350
imp 21351 95
= 244 4760
imp 21353 95
imp 242 21354
imp 21355 95
imp 21356 95
all 21357
imp 21358 95
imp 238 21359
imp 21360 95
imp 233 21361
imp 21362 95
imp 2389 13173
imp 21363 21364
imp 21352 21365
imp 21328 21366
imp 21315 21367
imp 21304 21368
all 21369
all 21370
= 8308 20713
imp 21372 95
all 21373
imp 21374 95
+ 20718 2024
= 20 21376
imp 21377 95
all 21378
imp 21379 95
imp 21380 95
imp 21375 21381
imp 21382 95
imp 21383 95
imp 20710 21384
imp 21385 95
imp 21386 95
imp 461 21387
imp 21388 95
imp 21389 95
all 21390
imp 21391 95
imp 21392 95
all 21393
imp 21394 95
= 13365 4775
imp 21396 95
imp 3751 21397
imp 21398 95
imp 21399 95
all 21400
imp 21401 95
imp 3747 21402
imp 21403 95
imp 13363 21404
imp 21405 95
= 1495 20713
imp 21407 95
all 21408
imp 21409 95
+ 20718 276
= 20 21411
imp 21412 95
all 21413
imp 21414 95
imp 21415 95
imp 21410 21416
imp 21417 95
imp 21418 95
imp 20710 21419
imp 21420 95
imp 21421 95
imp 461 21422
imp 21423 95
imp 21424 95
all 21425
imp 21426 95
imp 21427 95
all 21428
imp 21429 95
= 244 4841
imp 21431 95
imp 242 21432
imp 21433 95
imp 21434 95
all 21435
imp 21436 95
imp 238 21437
imp 21438 95
imp 233 21439
imp 21440 95
imp 21441 2391
imp 21430 21442
imp 4352 21443
imp 21406 21444
imp 21395 21445
all 21446
all 21447
all 21448
= 8430 20804
imp 21450 95
all 21451
imp 21452 95
+ 20809 2272
= 20 21454
imp 21455 95
all 21456
imp 21457 95
imp 21458 95
imp 21453 21459
imp 21460 95
imp 21461 95
imp 20801 21462
imp 21463 95
imp 21464 95
imp 461 21465
imp 21466 95
imp 21467 95
all 21468
imp 21469 95
imp 21470 95
all 21471
imp 21472 95
= 8474 4790
imp 21474 95
imp 3778 21475
imp 21476 95
imp 21477 95
all 21478
imp 21479 95
imp 3774 21480
imp 21481 95
imp 8472 21482
imp 21483 95
= 1495 20804
imp 21485 95
all 21486
imp 21487 95
+ 20809 276
= 20 21489
imp 21490 95
all 21491
imp 21492 95
imp 21493 95
imp 21488 21494
imp 21495 95
imp 21496 95
imp 20801 21497
imp 21498 95
imp 21499 95
imp 461 21500
imp 21501 95
imp 21502 95
all 21503
imp 21504 95
imp 21505 95
all 21506
imp 21507 95
= 244 4775
imp 21509 95
imp 242 21510
imp 21511 95
imp 21512 95
all 21513
imp 21514 95
imp 238 21515
imp 21516 95
imp 233 21517
imp 21518 95
imp 21519 2391
imp 21508 21520
imp 2336 21521
imp 21484 21522
imp 21473 21523
all 21524
all 21525
all 21526
all 21527
= 2049 20920
imp 21529 95
all 21530
imp 21531 95
+ 20925 603
= 20 21533
imp 21534 95
all 21535
imp 21536 95
imp 21537 95
imp 21532 21538
imp 21539 95
imp 21540 95
imp 20917 21541
imp 21542 95
imp 21543 95
imp 461 21544
imp 21545 95
imp 21546 95
all 21547
imp 21548 95
imp 21549 95
all 21550
imp 21551 95
= 1495 20920
imp 21553 95
all 21554
imp 21555 95
+ 20925 276
= 20 21557
imp 21558 95
all 21559
imp 21560 95
imp 21561 95
imp 21556 21562
imp 21563 95
imp 21564 95
imp 20917 21565
imp 21566 95
imp 21567 95
imp 461 21568
imp 21569 95
imp 21570 95
all 21571
imp 21572 95
imp 21573 95
all 21574
imp 21575 95
= 244 4790
imp 21577 95
imp 242 21578
imp 21579 95
imp 21580 95
all 21581
imp 21582 95
imp 238 21583
imp 21584 95
imp 233 21585
imp 21586 95
imp 21587 2391
imp 21576 21588
imp 2336 21589
imp 21002 21590
imp 21552 21591
all 21592
all 21593
all 21594
all 21595
all 21596
= 2049 21014
imp 21598 95
all 21599
imp 21600 95
+ 21019 603
= 20 21602
imp 21603 95
all 21604
imp 21605 95
imp 21606 95
imp 21601 21607
imp 21608 95
imp 21609 95
imp 21010 21610
imp 21611 95
imp 21612 95
imp 461 21613
imp 21614 95
imp 21615 95
all 21616
imp 21617 95
imp 21618 95
all 21619
imp 21620 95
= 1495 21014
imp 21622 95
all 21623
imp 21624 95
+ 21019 276
= 20 21626
imp 21627 95
all 21628
imp 21629 95
imp 21630 95
imp 21625 21631
imp 21632 95
imp 21633 95
imp 21010 21634
imp 21635 95
imp 21636 95
imp 461 21637
imp 21638 95
imp 21639 95
all 21640
imp 21641 95
imp 21642 95
all 21643
imp 21644 95
= 244 4891
imp 21646 95
imp 242 21647
imp 21648 95
imp 21649 95
all 21650
imp 21651 95
imp 238 21652
imp 21653 95
imp 233 21654
imp 21655 95
imp 21656 2391
imp 21645 21657
imp 2336 21658
imp 21073 21659
imp 21621 21660
all 21661
all 21662
all 21663
all 21664
all 21665
all 21666
spec 21667 2024 3500
spec 21597 276 21668
spec 21528 133 21669
spec 21449 118 21670
spec 21371 20 21671
spec 21280 8 21672
spec 21203 0 21673
mp 21151 21674 3500
mp 21127 21675 3500
mp 2336 21676 3500
mp 20291 21677 3500
mp 20255 21678 3500
mp 2389 21679 3500
subst 10126 0 466 21116 21680
= 1026 133
imp 2313 21682
= 8127 445
imp 21684 95
all 21685
imp 21686 95
+ 2324 1447
= 21688 276
imp 21689 95
all 21690
imp 21691 95
imp 21692 95
imp 21687 21693
imp 21694 95
imp 2319 21695
imp 21696 95
imp 21683 21697
imp 21698 95
= 1447 276
imp 2313 21700
= 6920 466
imp 21702 95
all 21703
imp 21704 95
imp 21705 95
imp 6919 21706
imp 21707 95
imp 2319 21708
imp 21709 95
imp 21701 21710
imp 21711 95
imp 3807 16646
imp 21712 21713
imp 5932 110
imp 4746 21715
all 21716
= 1285 603
imp 21718 95
all 21719
imp 21720 95
imp 21721 95
imp 1043 21722
imp 21723 95
imp 238 21724
imp 21725 95
imp 2818 21726
imp 21727 95
imp 17579 110
imp 21728 21729
all 21730
all 21731
spec 1301 133 3500
spec 21732 445 21733
spec 21717 1026 21734
spec 21714 118 21735
imp 2313 16646
= 6920 8
imp 21738 95
all 21739
imp 21740 95
imp 21741 95
imp 6919 21742
imp 21743 95
imp 2319 21744
imp 21745 95
imp 21737 21746
imp 21747 95
= 3657 4850
imp 21749 95
imp 2929 21750
imp 21751 95
imp 21752 95
all 21753
imp 21754 95
imp 2925 21755
imp 21756 95
imp 3656 21757
imp 21758 95
= 2102 0
imp 21759 21760
imp 21175 21761
imp 15429 21762
imp 13671 21763
imp 6467 21764
imp 4878 21765
imp 3849 4527
* 3009 2272
+ 21768 0
= 21769 4753
imp 21770 95
imp 13825 21771
imp 21772 95
imp 21773 95
all 21774
imp 21775 95
imp 13821 21776
imp 21777 95
imp 21767 21778
imp 21779 95
= 2024 0
imp 20645 21781
imp 20528 21782
imp 21780 21783
imp 13816 21784
imp 6500 21785
imp 4985 21786
all 21787
imp 3897 231
* 2263 118
+ 21790 0
= 21791 4809
imp 21792 95
imp 15583 21793
imp 21794 95
imp 21795 95
all 21796
imp 21797 95
imp 15579 21798
imp 21799 95
imp 21789 21800
imp 21801 95
imp 20634 20750
imp 21802 21803
imp 15574 21804
imp 6535 21805
imp 5093 21806
all 21807
all 21808
imp 5203 5094
* 4850 4812
+ 21811 0
= 21812 4775
imp 21813 95
imp 5212 21814
imp 21815 95
imp 21816 95
all 21817
imp 21818 95
imp 5208 21819
imp 21820 95
imp 21810 21821
imp 21822 95
imp 20738 20841
imp 21197 21824
imp 20691 21825
imp 21823 21826
imp 5202 21827
all 21828
all 21829
all 21830
= 5364 4790
imp 21832 95
imp 5347 21833
imp 21834 95
imp 21835 95
all 21836
imp 21837 95
imp 5343 21838
imp 21839 95
imp 5362 21840
imp 21841 95
imp 20829 20957
imp 2150 21843
imp 20793 21844
imp 21842 21845
imp 5337 21846
all 21847
all 21848
all 21849
all 21850
imp 20945 21051
imp 2150 21852
imp 20909 21853
imp 21002 21854
imp 20874 21855
all 21856
all 21857
all 21858
all 21859
all 21860
imp 21039 21085
imp 2150 21862
imp 2138 21863
imp 21073 21864
imp 20991 21865
all 21866
all 21867
all 21868
all 21869
all 21870
all 21871
= 2090 5106
imp 21873 95
imp 2088 21874
imp 21875 95
imp 21876 95
all 21877
imp 21878 95
imp 2084 21879
imp 21880 95
imp 2080 21881
imp 21882 95
= 226 5106
imp 21884 95
imp 225 21885
imp 21886 95
imp 21887 95
all 21888
imp 21889 95
imp 695 21890
imp 21891 95
imp 1235 21892
imp 21893 95
imp 21894 320
imp 2187 21895
imp 2150 21896
imp 2138 21897
imp 21883 21898
imp 2077 21899
all 21900
all 21901
all 21902
all 21903
all 21904
all 21905
all 21906
spec 2212 4809 3500
spec 21907 3671 21908
spec 21872 2024 21909
spec 21861 2263 21910
spec 21851 3009 21911
spec 21831 2102 21912
spec 21809 1447 21913
spec 21788 276 21914
spec 21766 133 21915
mp 4840 21916 3500
mp 6453 21917 3500
mp 13541 21918 3500
mp 15325 21919 3500
mp 21151 21920 3500
mp 21127 21921 3500
subst 21748 1447 133 21922 3500
mp 21699 21736 21923
mp 2336 21924 3500
subst 16646 118 466 21681 21925
mp 3826 3500 21926
intro 21927
gen 21928
mp 7797 7799 21929
intro 21930
dne 21931
mp 3795 3500 21932
intro 21933
gen 21934
mp 20182 20198 21935
intro 21936
dne 21937
mp 3768 3500 21938
intro 21939
gen 21940
mp 20168 20169 21941
intro 21942
dne 21943
mp 3741 3500 21944
intro 21945
gen 21946
mp 7797 7799 21947
intro 21948
dne 21949
mp 3715 3500 21950
intro 21951
gen 21952
mp 20128 20129 21953
intro 21954
dne 21955
mp 3688 3500 21956
intro 21957
gen 21958
mp 20113 20115 21959
intro 21960
dne 21961
intro 21962
intro 21963
intro 21964
intro 21965
intro 21966
intro 21967
gen 21968
gen 21969
gen 21970
gen 21971
gen 21972
gen 21973
gen 21974
intro 21975
intro 21976
intro 21977
intro 21978
gen 21979
gen 21980
gen 21981
gen 21982
gen 21983
gen 21984
mp 2484 20074 21985
intro 21986
imp 232 231
* 20 118
+ 21989 0
= 21990 1026
imp 21991 95
imp 225 21992
imp 21993 95
imp 21994 95
all 21995
imp 21996 95
imp 695 21997
imp 21998 95
imp 21988 21999
imp 22000 95
imp 231 1445
* 118 133
+ 22003 0
= 22004 1447
imp 22005 95
imp 242 22006
imp 22007 95
imp 22008 95
all 22009
imp 22010 95
imp 238 22011
imp 22012 95
imp 22002 22013
imp 22014 95
= 333 1447
imp 22016 95
imp 242 22017
imp 22018 95
imp 22019 95
all 22020
imp 22021 95
imp 238 22022
imp 22023 95
imp 332 22024
imp 22025 95
imp 22026 2390
imp 22015 22027
= 153 2102
imp 22029 95
imp 312 22030
imp 22031 95
imp 22032 95
all 22033
imp 22034 95
imp 768 22035
imp 22036 95
imp 1969 22037
imp 22038 95
= 314 2102
imp 22040 95
imp 312 22041
imp 22042 95
imp 22043 95
all 22044
imp 22045 95
imp 768 22046
imp 22047 95
imp 5703 22048
imp 22049 95
imp 22050 110
imp 22039 22051
all 22052
= 333 2024
imp 22054 95
imp 242 22055
imp 22056 95
imp 22057 95
all 22058
imp 22059 95
imp 238 22060
imp 22061 95
imp 332 22062
imp 22063 95
imp 22064 110
imp 2371 22065
all 22066
all 22067
spec 349 603 3500
spec 22068 8 22069
spec 22053 20 22070
spec 22028 0 22071
imp 197 1445
+ 1330 0
= 22074 1447
imp 22075 95
imp 270 22076
imp 22077 95
imp 22078 95
all 22079
imp 22080 95
imp 264 22081
imp 22082 95
imp 22073 22083
imp 22084 95
* 603 466
s 22086
+ 22087 0
= 22088 2162
imp 22089 95
all 22090
imp 22091 95
+ 2167 22086
= 20 22093
imp 22094 95
all 22095
imp 22096 95
imp 22097 95
imp 22092 22098
imp 22099 95
imp 22100 95
imp 2158 22101
imp 22102 95
imp 22103 95
imp 461 22104
imp 22105 95
imp 22106 95
all 22107
imp 22108 95
imp 22109 95
all 22110
imp 22111 95
+ 2272 2024
= 175 22113
imp 22114 95
all 22115
imp 22116 95
imp 22117 2044
all 22118
all 22119
+ 2102 1447
s 22121
* 22122 8
s 22123
= 1495 22124
imp 22125 95
all 22126
imp 22127 95
* 0 22124
+ 22129 276
= 20 22130
imp 22131 95
all 22132
imp 22133 95
imp 22134 95
imp 22128 22135
imp 22136 95
imp 22137 95
imp 22120 22138
imp 22139 95
imp 22140 95
imp 461 22141
imp 22142 95
imp 22143 95
all 22144
imp 22145 95
imp 22146 95
all 22147
imp 22148 95
= 298 22124
imp 22150 95
all 22151
imp 22152 95
+ 22129 118
= 20 22154
imp 22155 95
all 22156
imp 22157 95
imp 22158 95
imp 22153 22159
imp 22160 95
imp 22161 95
imp 22120 22162
imp 22163 95
imp 22164 95
imp 461 22165
imp 22166 95
imp 22167 95
all 22168
imp 22169 95
imp 22170 95
all 22171
imp 22172 95
imp 22173 320
imp 22149 22174
+ 3009 2272
= 175 22176
imp 22177 95
all 22178
imp 22179 95
imp 22180 2044
all 22181
all 22182
s 2151
* 22184 8
s 22185
= 275 22186
imp 22187 95
all 22188
imp 22189 95
* 0 22186
+ 22191 133
= 20 22192
imp 22193 95
all 22194
imp 22195 95
imp 22196 95
imp 22190 22197
imp 22198 95
imp 22199 95
imp 22183 22200
imp 22201 95
imp 22202 95
imp 461 22203
imp 22204 95
imp 22205 95
all 22206
imp 22207 95
imp 22208 95
all 22209
imp 22210 95
= 298 22186
imp 22212 95
all 22213
imp 22214 95
+ 22191 118
= 20 22216
imp 22217 95
all 22218
imp 22219 95
imp 22220 95
imp 22215 22221
imp 22222 95
imp 22223 95
imp 22183 22224
imp 22225 95
imp 22226 95
imp 461 22227
imp 22228 95
imp 22229 95
all 22230
imp 22231 95
imp 22232 95
all 22233
imp 22234 95
imp 22235 110
imp 22211 22236
all 22237
+ 551 466
spec 7404 22239 7405
spec 22238 8 22240
spec 22175 1145 22241
mp 2187 22242 3500
= 298 2052
imp 22244 95
all 22245
imp 22246 95
+ 2057 118
= 20 22248
imp 22249 95
all 22250
imp 22251 95
imp 22252 95
imp 22247 22253
imp 22254 95
imp 22255 95
imp 2047 22256
imp 22257 95
imp 22258 95
imp 461 22259
imp 22260 95
imp 22261 95
all 22262
imp 22263 95
imp 22264 95
all 22265
imp 22266 95
s 13273
+ 22268 0
= 22269 22124
imp 22270 95
all 22271
imp 22272 95
+ 22129 13273
= 20 22274
imp 22275 95
all 22276
imp 22277 95
imp 22278 95
imp 22273 22279
imp 22280 95
imp 22281 95
imp 22120 22282
imp 22283 95
imp 22284 95
imp 461 22285
imp 22286 95
imp 22287 95
all 22288
imp 22289 95
imp 22290 95
all 22291
imp 22292 95
imp 22267 22293
+ 3009 466
= 175 22295
imp 22296 95
all 22297
imp 22298 95
imp 22299 2044
all 22300
all 22301
s 15198
+ 22303 0
+ 2024 133
s 22305
* 22306 8
s 22307
= 22304 22308
imp 22309 95
all 22310
imp 22311 95
* 0 22308
+ 22313 15198
= 20 22314
imp 22315 95
all 22316
imp 22317 95
imp 22318 95
imp 22312 22319
imp 22320 95
imp 22321 95
imp 22302 22322
imp 22323 95
imp 22324 95
imp 461 22325
imp 22326 95
imp 22327 95
all 22328
imp 22329 95
imp 22330 95
all 22331
imp 22332 95
imp 2522 22333
all 22334
= 298 8129
imp 22336 95
all 22337
imp 22338 95
+ 8134 118
= 20 22340
imp 22341 95
all 22342
imp 22343 95
imp 22344 95
imp 22339 22345
imp 22346 95
imp 22347 95
imp 8126 22348
imp 22349 95
imp 22350 95
imp 461 22351
imp 22352 95
imp 22353 95
all 22354
imp 22355 95
imp 22356 95
all 22357
imp 22358 95
+ 2263 466
= 175 22360
imp 22361 95
all 22362
imp 22363 95
imp 22364 2044
all 22365
all 22366
+ 2272 133
s 22368
* 22369 8
s 22370
= 1147 22371
imp 22372 95
all 22373
imp 22374 95
* 0 22371
+ 22376 1145
= 20 22377
imp 22378 95
all 22379
imp 22380 95
imp 22381 95
imp 22375 22382
imp 22383 95
imp 22384 95
imp 22367 22385
imp 22386 95
imp 22387 95
imp 461 22388
imp 22389 95
imp 22390 95
all 22391
imp 22392 95
imp 22393 95
all 22394
imp 22395 95
imp 2522 22396
all 22397
all 22398
imp 22359 22399
imp 1141 2044
all 22401
all 22402
imp 22403 1165
imp 22404 95
imp 22405 95
imp 461 22406
imp 22407 95
imp 22408 95
all 22409
imp 22410 95
imp 22411 95
all 22412
imp 22413 95
imp 2522 22414
all 22415
all 22416
imp 2522 22417
all 22418
spec 1182 445 3500
spec 22419 551 22420
spec 22400 276 22421
mp 2077 22422 3500
spec 22335 466 22423
spec 22294 118 22424
mp 2138 22425 3500
mp 22112 22243 22426
subst 1264 8 1145 22427 13084
= 19762 466
imp 22429 95
imp 7997 22430
imp 22431 95
imp 22432 95
all 22433
imp 22434 95
imp 1425 22435
imp 22436 95
imp 4378 22437
imp 22438 95
* 466 133
= 22440 1
imp 22441 197
= 234 2944
imp 22443 95
all 22444
imp 22445 95
= 10 22086
imp 22447 95
all 22448
imp 22449 95
* 2944 8
+ 22451 0
= 22452 1447
imp 22453 95
imp 22450 22454
imp 22455 95
imp 22456 95
all 22457
imp 22458 95
imp 22446 22459
imp 22460 95
imp 22442 22461
imp 22462 95
imp 22439 22463
imp 3132 22464
imp 1425 22465
imp 2925 22466
= 13233 2102
imp 22468 95
imp 3698 22469
imp 22470 95
imp 22471 95
all 22472
imp 22473 95
imp 3694 22474
imp 22475 95
imp 13232 22476
imp 22477 95
* 466 8
+ 22479 0
= 22480 20
imp 22481 95
imp 2088 22482
imp 22483 95
imp 22484 95
all 22485
imp 22486 95
imp 2084 22487
imp 22488 95
imp 19202 22489
imp 22490 95
= 2944 1
imp 22492 197
= 234 22086
imp 22494 95
all 22495
imp 22496 95
* 1026 551
= 10 22498
imp 22499 95
all 22500
imp 22501 95
* 22086 8
+ 22503 0
= 22504 2102
imp 22505 95
imp 22502 22506
imp 22507 95
imp 22508 95
all 22509
imp 22510 95
imp 22497 22511
imp 22512 95
imp 22493 22513
imp 22514 95
imp 22491 22515
imp 22478 22516
imp 2084 22517
imp 3694 22518
all 22519
imp 2698 232
* 1026 20
+ 22522 0
= 22523 2024
imp 22524 95
imp 3724 22525
imp 22526 95
imp 22527 95
all 22528
imp 22529 95
imp 3720 22530
imp 22531 95
imp 22521 22532
imp 22533 95
= 2800 1
imp 22535 197
= 234 13273
imp 22537 95
all 22538
imp 22539 95
= 10 8366
imp 22541 95
all 22542
imp 22543 95
* 13273 8
+ 22545 0
= 22546 2024
imp 22547 95
imp 22544 22548
imp 22549 95
imp 22550 95
all 22551
imp 22552 95
imp 22540 22553
imp 22554 95
imp 22536 22555
imp 22556 95
imp 1991 22557
imp 22534 22558
imp 238 22559
imp 3720 22560
all 22561
all 22562
= 153 2272
imp 22564 95
imp 312 22565
imp 22566 95
imp 22567 95
all 22568
imp 22569 95
imp 768 22570
imp 22571 95
imp 1969 22572
imp 22573 95
= 2003 2272
imp 22575 95
imp 2001 22576
imp 22577 95
imp 22578 95
all 22579
imp 22580 95
imp 1997 22581
imp 22582 95
imp 1993 22583
imp 22584 95
imp 1991 22585
imp 22574 22586
imp 238 22587
imp 768 22588
all 22589
all 22590
all 22591
spec 2022 603 3500
spec 22592 276 22593
spec 22563 118 22594
spec 22520 133 22595
spec 22467 20 22596
imp 22359 264
spec 19792 551 19794
spec 22598 276 22599
mp 2077 22600 3500
mp 2084 22597 22601
imp 22267 264
spec 19792 466 19794
spec 22603 118 22604
mp 2138 22605 3500
mp 768 22602 22606
mp 2101 22607 3500
mp 2150 22608 3500
subst 22085 1145 8 22428 22609
mp 22001 22072 22610
mp 2198 22611 3500
intro 22612
intro 22613
intro 22614
intro 22615
intro 22616
intro 22617
gen 22618
gen 22619
gen 22620
gen 22621
gen 22622
gen 22623
gen 22624
gen 22625
gen 22626
mp 2213 21987 22627
intro 22628
mp 1977 3500 3500
intro 22630
intro 22631
mp 1979 3500 22632
intro 22633
dne 22634
mp 768 22635 3500
= 303 1
imp 22637 232
= 234 1935
imp 22639 95
all 22640
imp 22641 95
= 10 2089
imp 22643 95
all 22644
imp 22645 95
* 1935 20
+ 22647 0
= 22648 466
imp 22649 95
imp 22646 22650
imp 22651 95
imp 22652 95
all 22653
imp 22654 95
imp 22642 22655
imp 22656 95
imp 22638 22657
imp 22658 95
= 153 118
imp 22660 95
imp 312 22661
imp 22662 95
imp 22663 95
all 22664
imp 22665 95
imp 768 22666
imp 22667 95
imp 1969 22668
mp 22667 3500 3500
intro 22670
intro 22671
mp 22669 3500 22672
intro 22673
dne 22674
mp 768 22675 3500
= 1935 1
imp 22677 231
= 234 2089
imp 22679 95
all 22680
imp 22681 95
= 10 2930
imp 22683 95
all 22684
imp 22685 95
* 2089 118
+ 22687 0
= 22688 551
imp 22689 95
imp 22686 22690
imp 22691 95
imp 22692 95
all 22693
imp 22694 95
imp 22682 22695
imp 22696 95
imp 22678 22697
imp 22698 95
+ 22479 20
s 22700
+ 22701 0
= 22702 2089
imp 22703 95
all 22704
imp 22705 95
+ 22647 13035
= 22707 466
imp 22708 95
imp 22706 22709
imp 22710 95
= 2089 1
imp 22712 1445
= 234 2930
imp 22714 95
all 22715
imp 22716 95
= 10 8170
imp 22718 95
all 22719
imp 22720 95
* 2930 133
+ 22722 0
= 22723 603
imp 22724 95
imp 22721 22725
imp 22726 95
imp 22727 95
all 22728
imp 22729 95
imp 22717 22730
imp 22731 95
imp 22713 22732
imp 22733 95
imp 22692 22734
* 2930 8
+ 22736 0
= 22737 603
imp 22738 95
imp 22721 22739
imp 22740 95
= 2930 1
imp 22742 232
= 234 8170
imp 22744 95
all 22745
imp 22746 95
= 10 13287
imp 22748 95
all 22749
imp 22750 95
* 8170 20
+ 22752 0
= 22753 1026
imp 22754 95
imp 22751 22755
imp 22756 95
imp 22757 95
all 22758
imp 22759 95
imp 22747 22760
imp 22761 95
imp 22743 22762
imp 22763 95
imp 22741 22764
all 22765
imp 2191 17613
all 22767
all 22768
spec 259 466 3500
spec 22769 1935 22770
spec 22766 20 22771
spec 22735 13035 22772
* 466 9
+ 22774 0
= 22775 2089
imp 22776 95
all 22777
imp 22778 95
= 22702 22774
imp 22780 95
all 22781
imp 22782 95
+ 2845 118
s 22784
+ 22785 0
* 551 174
= 22786 22787
imp 22788 95
all 22789
imp 22790 95
+ 22787 0
= 22792 8
imp 22793 95
all 22794
imp 22795 95
= 22786 8
imp 22797 95
all 22798
imp 22799 95
imp 22796 22800
imp 22791 22801
+ 2842 133
s 22803
+ 22804 0
= 22805 20
imp 22806 95
all 22807
imp 22808 95
= 22805 8
imp 22810 95
all 22811
imp 22812 95
imp 114 22813
imp 22809 22814
all 22815
* 276 199
s 13035
spec 131 22818 3500
spec 22816 22817 22819
spec 22802 1935 22820
+ 22479 174
+ 22822 0
= 22823 22774
imp 22824 95
all 22825
imp 22826 95
= 22702 22822
imp 22828 95
all 22829
imp 22830 95
+ 2845 297
= 22786 22832
imp 22833 95
all 22834
imp 22835 95
+ 22832 0
= 22837 8
imp 22838 95
all 22839
imp 22840 95
imp 22841 22800
imp 22836 22842
+ 1956 9
spec 22816 22844 22819
spec 22843 22817 22845
= 22818 22844
= 22701 0
imp 22848 22800
spec 116 22818 3500
spec 22849 22844 22850
* 0 276
+ 22852 8
+ 57 22853
= 0 22822
= 22822 0
+ 22852 11812
+ 467 234
+ 467 0
+ 57 22859
= 22858 22860
* 20 551
+ 22862 11
+ 22862 0
+ 8 22864
= 22863 22865
all 22866
spec 37 22852 3500
spec 22867 57 22868
spec 22861 8 22869
+ 22852 9
+ 467 174
= 22872 22859
+ 8 57
= 28 45
spec 18 8 3500
spec 22875 57 22876
+ 20 57
= 0 22878
= 22878 0
s 9838
s 10196
= 22882 199
refl 22881
law 22884
subst 22883 9838 8 9840 22885
addS 8 1
law 22887
subst 22880 22881 9 22886 22888
refl 22874
law 22890
subst 22879 22874 9 22889 22891
subst 11799 22874 11812 22877 22892
refl 22871
law 22894
subst 22873 9 11812 22893 22895
+ 0 174
= 22822 22897
* 0 466
= 1954 22899
spec 72 276 3500
spec 22900 0 22901
refl 22844
law 22903
subst 22898 1956 22852 22902 22904
subst 22856 22871 22857 22896 22905
subst 22856 22857 22854 22870 22906
subst 22855 22844 22854 22907 22904
+ 22853 57
+ 467 20
+ 22910 57
= 22911 0
+ 22852 22874
+ 467 22878
= 22914 22859
refl 22913
law 22916
subst 22915 22874 11812 22877 22917
+ 22910 0
+ 467 28
= 22919 22920
+ 22862 8
+ 22922 0
= 22923 22863
all 22924
spec 26 22852 3500
spec 22925 8 22926
spec 22921 57 22927
subst 22912 22913 22857 22918 22928
subst 22912 22857 22854 22870 22929
s 22853
= 0 22911
+ 22853 1
s 22933
+ 22910 1
s 22935
= 22936 199
add0 22853
law 22938
refl 22934
law 22940
subst 22937 22933 22853 22939 22941
addS 22853 1
law 22943
subst 22912 22934 22931 22942 22944
refl 22909
law 22946
subst 22932 22909 22931 22945 22947
= 22701 199
= 22700 45
refl 13035
law 22951
subst 22950 1956 22852 22902 22952
refl 22818
law 22954
subst 22949 13035 22853 22953 22955
subst 22848 22931 22909 22948 22956
subst 22848 22909 22854 22930 22957
subst 22848 22854 22844 22908 22958
mp 22847 22851 22959
mp 22831 22846 22960
+ 22479 466
+ 22962 0
= 22963 22774
imp 22964 95
all 22965
imp 22966 95
= 22823 22962
imp 22968 95
all 22969
imp 22970 95
+ 2845 551
= 22837 22972
imp 22973 95
all 22974
imp 22975 95
+ 22972 0
= 22977 8
imp 22978 95
all 22979
imp 22980 95
imp 22981 22841
imp 22976 22982
+ 2842 274
+ 22984 0
= 22985 20
imp 22986 95
all 22987
imp 22988 95
= 22985 8
imp 22990 95
all 22991
imp 22992 95
imp 114 22993
imp 22989 22994
all 22995
+ 1956 276
spec 131 22844 3500
spec 22996 22997 22998
spec 22983 22817 22999
= 22480 22479
imp 23001 95
all 23002
imp 23003 95
= 11293 2845
imp 23005 95
all 23006
imp 23007 95
+ 2845 8
= 22837 23009
imp 23010 95
all 23011
imp 23012 95
imp 17457 23013
imp 23008 23014
+ 2842 0
= 23016 2842
imp 23017 95
all 23018
imp 23019 95
+ 2842 20
+ 23021 0
+ 2842 8
= 23022 23023
imp 23024 95
all 23025
imp 23026 95
imp 114 23027
imp 23020 23028
all 23029
= 8242 118
imp 23031 95
all 23032
imp 23033 95
+ 8241 20
+ 23035 0
= 23036 141
imp 23037 95
all 23038
imp 23039 95
imp 114 23040
imp 23034 23041
all 23042
all 23043
spec 150 1956 3500
spec 23044 1956 23045
spec 23030 9 23046
spec 23015 276 23047
spec 98 1956 3500
mp 23004 23048 23049
mp 987 23050 3500
mp 22971 23000 23051
= 22997 22817
= 22962 0
imp 23054 22981
spec 116 22997 3500
spec 23055 22817 23056
+ 22852 276
= 0 22774
= 22774 0
* 276 234
* 466 11812
= 23062 0
+ 276 22852
+ 0 466
= 2605 23065
spec 18 276 3500
spec 23066 22852 23067
+ 19850 1956
* 466 57
+ 23070 22479
= 23071 0
+ 276 1956
+ 466 22479
= 23074 2605
refl 23073
law 23076
subst 23075 1956 22852 22902 23077
+ 0 22479
= 23071 23079
spec 59 276 3500
refl 23069
law 23082
subst 23080 19850 276 23081 23083
subst 23072 23073 23064 23078 23084
* 466 234
+ 23070 1954
= 23086 23087
* 551 11
+ 2734 16784
= 23089 23090
all 23091
spec 80 276 3500
spec 23092 57 23093
spec 23088 0 23094
subst 23063 23069 23064 23085 23095
subst 23063 23064 23058 23068 23096
= 22774 1954
= 9 0
spec 18 0 3500
spec 17 57 23100
= 0 22874
= 22874 0
s 2
= 22881 199
refl 23104
law 23106
subst 23105 2 0 9898 23107
addS 0 1
law 23109
subst 23103 23104 199 23108 23110
refl 20052
law 23112
subst 23102 20052 199 23111 23113
subst 23099 20052 234 23101 23114
refl 22817
law 23116
subst 23098 199 234 23115 23117
subst 23060 23061 23058 23097 23118
subst 23059 22817 23058 23119 23117
= 22962 23065
refl 22997
law 23122
subst 23121 1956 22852 22902 23123
subst 23054 23058 22817 23120 23124
mp 23053 23057 23125
mp 22967 23052 23126
mp 22827 22961 23127
mp 22783 22821 23128
= 2605 466
imp 23130 95
all 23131
imp 23132 95
= 2600 551
imp 23134 95
all 23135
imp 23136 95
= 22792 2734
imp 23138 95
all 23139
imp 23140 95
imp 192 23141
imp 23137 23142
= 3937 603
imp 23144 95
all 23145
imp 23146 95
= 13233 3699
imp 23148 95
all 23149
imp 23150 95
imp 114 23151
imp 23147 23152
all 23153
= 4015 118
imp 23155 95
all 23156
imp 23157 95
= 22523 154
imp 23159 95
all 23160
imp 23161 95
imp 114 23162
imp 23158 23163
all 23164
all 23165
spec 163 276 3500
spec 23166 276 23167
spec 23154 199 23168
spec 23143 133 23169
spec 98 276 3500
mp 23133 23170 23171
mp 312 23172 3500
mp 22779 23129 23173
mp 22706 3500 23174
+ 22687 22700
= 23176 0
* 276 153
+ 23178 8
+ 1145 8
* 466 23180
+ 23181 20
= 23182 0
+ 1954 20
= 23182 23184
refl 23179
law 23186
subst 23185 153 118 3500 23187
subst 23183 23180 466 3500 23188
* 133 276
* 20 23190
+ 8 23191
+ 22852 23192
= 0 23182
+ 22852 23191
+ 23195 8
* 276 466
* 118 23197
+ 467 23198
+ 23199 20
= 23200 0
+ 23191 8
+ 22852 23202
+ 23198 20
+ 467 23204
= 23205 22859
+ 23198 0
+ 0 23198
= 23207 23208
spec 18 23191 3500
spec 23209 8 23210
refl 23203
law 23212
subst 23206 23202 23192 23211 23213
+ 23199 0
+ 467 23207
= 23215 23216
spec 22925 23191 22926
spec 23217 8 23218
subst 23201 23203 23193 23214 23219
= 23182 45
= 23181 0
* 20 133
+ 0 23223
* 276 23224
+ 8 1076
* 466 23226
= 23227 0
* 276 23223
+ 1956 23229
* 466 1076
+ 22479 23231
= 23232 0
+ 22852 23229
+ 467 23231
= 23235 22859
= 23231 0
* 20 1935
* 118 2089
= 23239 704
spec 22900 133 22901
refl 23238
law 23242
subst 23240 1935 23190 23241 23243
* 20 276
* 23245 133
* 3556 0
* 118 1954
= 23247 23248
* 313 0
* 133 65
= 23250 23251
all 23252
spec 92 20 3500
spec 23253 276 23254
spec 23249 133 23255
* 8010 133
* 8057 276
= 23258 22852
spec 22900 20 22901
refl 23257
law 23261
subst 23259 8010 23245 23260 23262
= 0 23258
* 8057 0
* 466 704
= 23265 23266
* 2734 0
* 551 65
= 23268 23269
all 23270
spec 92 276 3500
spec 23271 20 23272
spec 23267 133 23273
subst 23264 23257 23229 23274 23262
subst 23237 23257 23246 23263 23275
subst 23237 23246 23238 23256 23276
subst 23237 23238 23191 23244 23277
refl 23234
law 23279
subst 23236 23229 23191 23278 23280
+ 0 23231
= 23232 23282
refl 23230
law 23284
subst 23283 1956 22852 22902 23285
subst 23233 23234 23195 23281 23286
* 466 11
+ 22479 1954
= 23288 23289
spec 23092 0 23093
spec 23290 23223 23291
subst 23228 23230 23195 23287 23292
= 23181 1954
= 23180 0
+ 23223 0
+ 1076 0
+ 0 1076
= 23297 23298
spec 18 23223 3500
spec 23299 0 23300
= 23180 16
= 1956 22852
spec 72 133 3500
spec 23303 20 23304
refl 153
law 23306
subst 23302 152 23223 23305 23307
subst 23295 23296 23224 23301 23308
refl 23178
law 23310
subst 23294 153 23224 23309 23311
subst 23222 23225 23195 23293 23312
subst 23221 23178 23195 23313 23187
subst 23183 23196 23193 23220 23314
subst 23194 23179 23193 23315 23187
+ 23191 22853
+ 23198 22910
= 23318 0
+ 23198 22859
= 23320 23216
* 466 551
* 133 23322
+ 23323 11
+ 23323 0
+ 8 23325
= 23324 23326
all 23327
spec 37 23191 3500
spec 23328 22852 23329
spec 23321 8 23330
subst 23319 23203 23193 23214 23331
+ 23191 13035
+ 23198 22700
= 23334 23207
refl 23333
law 23336
subst 23335 13035 22853 22953 23337
+ 0 22700
= 23176 23339
= 22687 0
* 23190 20
* 23197 118
= 23343 0
* 133 23245
* 276 3556
= 23346 0
* 23223 276
* 1076 0
* 118 1956
= 23349 23350
spec 23253 133 23254
spec 23351 276 23352
* 152 276
* 1145 466
= 23355 22899
refl 23354
law 23357
subst 23356 152 23223 23305 23358
= 0 23355
* 1145 0
* 276 704
= 23361 23362
* 22479 0
* 466 65
= 23364 23365
all 23366
spec 92 133 3500
spec 23367 20 23368
spec 23363 276 23369
subst 23360 23354 23345 23370 23358
subst 23347 23354 23348 23359 23371
subst 23347 23348 23191 23353 23372
* 133 8010
* 276 8057
= 23375 1956
refl 23374
law 23377
subst 23376 8010 23245 23260 23378
* 23197 0
* 276 1954
= 23380 23381
spec 23367 276 23368
spec 23382 20 23383
subst 23344 23374 23345 23379 23384
subst 23344 23345 23191 23373 23385
= 22687 650
refl 22647
law 23388
subst 23387 1935 23190 23241 23389
subst 23341 23342 23191 23386 23390
refl 22707
law 23392
subst 23340 22647 23191 23391 23393
subst 23177 23333 23317 23338 23394
subst 23177 23317 23193 23332 23395
subst 23177 23193 23179 23316 23396
subst 23177 23179 466 23189 23397
mp 22708 23175 23398
intro 23399
mp 22711 22773 23400
intro 23401
mp 22660 3500 3500
intro 23403
intro 23404
mp 22662 3500 23405
intro 23406
dne 23407
mp 22660 23402 23408
intro 23409
mp 312 3500 3500
intro 23411
intro 23412
mp 22662 3500 23413
intro 23414
dne 23415
mp 312 23410 23416
intro 23417
mp 22663 23418 3500
mp 22699 3500 23419
intro 23420
gen 23421
mp 22665 22676 23422
intro 23423
dne 23424
intro 23425
mp 1970 3500 3500
intro 23427
intro 23428
mp 1972 3500 23429
intro 23430
dne 23431
mp 1970 23426 23432
intro 23433
mp 1972 3500 23413
intro 23435
dne 23436
mp 312 23434 23437
intro 23438
mp 1973 23439 3500
mp 22659 3500 23440
intro 23441
gen 23442
mp 1975 22636 23443
intro 23444
dne 23445
intro 23446
intro 23447
intro 23448
intro 23449
gen 23450
gen 23451
gen 23452
gen 23453
gen 23454
mp 2023 22629 23455
intro 23456
+ 2734 276
+ 22479 133
+ 23458 23459
= 23460 0
* 1950 0
+ 23462 1952
* 22239 8
+ 276 133
+ 23464 23465
= 23466 0
+ 76 1952
+ 154 23465
= 23469 333
refl 23468
law 23471
subst 23470 1952 8 3500 23472
+ 70 23465
= 23466 23474
refl 23463
law 23476
subst 23475 1950 20 3500 23477
subst 23467 23468 1266 23473 23478
+ 118 133
+ 22899 23480
+ 22852 23481
= 0 23466
+ 22852 22899
+ 23484 23480
+ 467 552
+ 23486 0
+ 467 16266
= 23487 23488
spec 22925 22899 22926
spec 23489 23480 23490
+ 23484 1952
+ 23486 23465
= 23493 23487
+ 0 276
= 1439 23495
spec 18 133 3500
spec 23496 118 23497
refl 23492
law 23499
subst 23494 1952 23480 23498 23500
+ 0 23465
= 23466 23502
= 23464 0
+ 276 466
* 23505 0
+ 466 551
* 23507 8
= 23508 0
+ 1956 1954
+ 22479 2734
= 23511 0
+ 22852 1954
+ 467 2734
= 23514 22859
* 0 551
= 16784 23516
spec 72 466 3500
spec 23517 0 23518
refl 23513
law 23520
subst 23515 1954 22899 23519 23521
+ 0 2734
= 23511 23523
refl 23510
law 23525
subst 23524 1956 22852 22902 23526
subst 23512 23513 23484 23522 23527
* 23507 0
+ 1954 16784
= 23529 23530
+ 551 8
* 23532 0
+ 16784 65
= 23533 23534
all 23535
spec 86 276 3500
spec 23536 466 23537
spec 23531 0 23538
subst 23509 23510 23484 23528 23539
= 23464 70
+ 0 551
= 2600 23542
spec 18 466 3500
spec 23543 276 23544
refl 23462
law 23546
subst 23541 1950 23505 23545 23547
subst 23504 23506 23484 23540 23548
subst 23503 23462 23484 23549 23477
subst 23467 23492 23485 23501 23550
subst 23467 23485 23482 23491 23551
subst 23483 23463 23482 23552 23477
+ 22899 133
+ 22852 118
+ 23554 23555
+ 552 276
+ 467 133
+ 23557 23558
= 23559 0
+ 22852 23480
+ 22899 23561
+ 552 22859
= 23563 23488
* 20 603
+ 23565 11
+ 23565 0
+ 8 23567
= 23566 23568
all 23569
spec 37 22899 3500
spec 23570 22852 23571
spec 23564 23480 23572
+ 133 23555
+ 22899 23574
+ 276 23558
+ 552 23576
= 23577 16266
= 23576 0
+ 22852 1952
+ 467 23465
= 23581 22859
refl 23580
law 23583
subst 23582 1952 23480 23498 23584
+ 276 22859
+ 467 1439
= 23586 23587
+ 466 11
+ 8 2605
= 23589 23590
all 23591
spec 37 133 3500
spec 23592 22852 23593
spec 23588 118 23594
subst 23579 23580 23561 23585 23595
refl 23575
law 23597
subst 23578 23574 23561 23596 23598
+ 23557 0
+ 552 1439
= 23600 23601
+ 23565 8
+ 23603 0
= 23604 23566
all 23605
spec 26 22899 3500
spec 23606 133 23607
spec 23602 23555 23608
subst 23560 23575 23562 23599 23609
subst 23560 23562 23482 23573 23610
+ 23554 1957
+ 23557 23459
= 23613 23600
= 23459 17720
refl 1957
law 23616
subst 23615 1956 22852 22902 23617
refl 23612
law 23619
subst 23614 1957 23555 23618 23620
+ 0 23459
= 23460 23622
= 23458 23495
refl 1955
law 23625
subst 23624 1954 22899 23519 23626
refl 1958
law 23628
subst 23623 1955 23554 23627 23629
subst 23461 23612 23556 23621 23630
subst 23461 23556 23482 23611 23631
subst 23461 23482 23463 23553 23632
subst 23461 23463 1266 23479 23633
intro 23634
intro 23635
gen 23636
gen 23637
gen 23638
gen 23639
gen 23640
gen 23641
gen 23642
mp 1968 23457 23643
intro 23644
+ 12938 133
* 466 23646
= 23647 0
* 1935 0
+ 23649 1145
* 2089 8
+ 23651 22440
= 23652 0
+ 76 1145
+ 154 22440
= 23655 333
refl 23654
law 23657
subst 23656 1145 8 3500 23658
+ 70 22440
= 23652 23660
refl 23650
law 23662
subst 23661 1935 20 3500 23663
subst 23653 23654 1266 23659 23664
* 0 23190
+ 23666 1076
= 0 23652
+ 23666 1145
* 8 23197
+ 23670 22440
+ 23670 0
= 23671 23672
spec 22900 118 22901
refl 23669
law 23675
subst 23673 1145 1076 23674 23676
+ 0 22440
= 23652 23678
= 23651 0
* 23190 0
* 23197 8
= 23682 0
* 133 22852
* 276 467
= 23685 0
* 10442 276
* 1189 0
* 8 1956
= 23688 23689
spec 92 0 3500
spec 91 133 23691
spec 23690 276 23692
* 1938 276
* 12938 466
= 23695 22899
spec 23303 0 23304
refl 23694
law 23698
subst 23696 1938 10442 23697 23699
= 0 23695
* 12938 0
* 276 65
= 23702 23703
spec 23367 0 23368
spec 23704 276 23705
subst 23701 23694 23684 23706 23699
subst 23686 23694 23687 23700 23707
subst 23686 23687 23666 23693 23708
* 133 1956
* 276 22479
= 23711 1956
refl 23710
law 23713
subst 23712 1956 22852 22902 23714
spec 23382 0 23383
subst 23683 23710 23684 23715 23716
subst 23683 23684 23666 23709 23717
= 23651 70
refl 23649
law 23720
subst 23719 1935 23190 23241 23721
subst 23680 23681 23666 23718 23722
subst 23679 23649 23666 23723 23663
subst 23653 23669 23667 23677 23724
subst 23668 23650 23667 23725 23663
+ 10442 118
* 276 23727
+ 1189 133
* 466 23729
= 23730 0
* 276 10442
+ 23732 1145
* 466 1189
+ 23734 22440
= 23735 0
= 23735 23678
= 23734 0
* 0 1935
* 8 2089
= 23740 65
refl 23739
law 23742
subst 23741 1935 23190 23241 23743
* 22852 133
* 467 0
* 8 1954
= 23746 23747
spec 91 276 23691
spec 23748 133 23749
* 1956 133
* 22479 276
= 23752 22852
refl 23751
law 23754
subst 23753 1956 22852 22902 23755
= 0 23752
spec 23271 0 23272
spec 23366 133 23758
subst 23757 23751 23732 23759 23755
subst 23738 23751 23745 23756 23760
subst 23738 23745 23739 23750 23761
subst 23738 23739 23666 23744 23762
refl 23733
law 23764
subst 23737 23732 23666 23763 23765
subst 23736 23669 23667 23677 23766
* 466 14101
+ 23734 1954
= 23768 23769
spec 23092 10442 23093
spec 23770 118 23771
subst 23731 23733 23667 23767 23772
= 23647 1954
= 23646 17720
refl 1939
law 23776
subst 23775 1938 10442 23697 23777
refl 1940
law 23779
subst 23774 1939 23727 23778 23780
subst 23648 23728 23667 23773 23781
subst 23648 23667 23650 23726 23782
subst 23648 23650 1266 23665 23783
intro 23784
intro 23785
gen 23786
gen 23787
gen 23788
gen 23789
gen 23790
gen 23791
mp 1949 23645 23792
intro 23793
= 303 0
= 21989 76
refl 1817
law 23797
subst 23796 20 0 3500 23798
= 303 650
refl 243
law 23801
subst 23800 118 8 3500 23802
subst 23795 1817 65 23799 23803
intro 23804
intro 23805
gen 23806
gen 23807
gen 23808
gen 23809
mp 1934 23794 23810
intro 23811
+ 8922 8
= 0 23813
= 23813 0
spec 6 0 3500
= 23813 16
refl 1922
law 23818
subst 23817 1921 1 9862 23819
subst 23815 5 0 23816 23820
subst 23814 1922 0 23821 23819
subst 320 0 1922 23822 3500
intro 23823
gen 23824
gen 23825
gen 23826
mp 1927 23812 23827
intro 23828
gen 23115
mp 1920 23829 23830
intro 23831
= 1952 0
+ 8 20
+ 20 118
= 23835 28
refl 23834
law 23837
subst 23836 20 0 3500 23838
+ 0 118
= 1952 23840
refl 1911
law 23842
subst 23841 118 8 3500 23843
subst 23833 23834 11 23839 23844
intro 23845
intro 23846
gen 23847
gen 23848
gen 23849
gen 23850
mp 1918 23832 23851
intro 23852
imp 1879 486
all 23854
all 23855
imp 23856 1898
imp 23857 95
imp 23858 95
imp 461 23859
imp 23860 95
imp 23861 95
all 23862
imp 23863 95
imp 23864 95
all 23865
imp 23866 95
s 22003
+ 23868 0
= 23869 1884
imp 23870 95
all 23871
imp 23872 95
+ 1889 22003
= 20 23874
imp 23875 95
all 23876
imp 23877 95
imp 23878 95
imp 23873 23879
imp 23880 95
imp 23881 95
imp 23856 23882
imp 23883 95
imp 23884 95
imp 461 23885
imp 23886 95
imp 23887 95
all 23888
imp 23889 95
imp 23890 95
all 23891
imp 23892 95
imp 513 23893
spec 1105 0 3500
spec 1104 1 23895
spec 23894 57 23896
mp 1219 23897 3511
subst 23867 61 0 9921 23898
gen 23899
mp 1910 23853 23900
intro 23901
imp 232 1638
+ 13088 0
= 23904 1
imp 23905 95
imp 225 23906
imp 23907 95
imp 23908 95
all 23909
imp 23910 95
imp 695 23911
imp 23912 95
imp 23903 23913
imp 23914 95
= 333 1
imp 23916 95
imp 242 23917
imp 23918 95
imp 23919 95
all 23920
imp 23921 95
imp 238 23922
imp 23923 95
imp 332 23924
imp 23925 95
imp 23926 110
imp 18786 23927
= 153 1
imp 23929 95
imp 312 23930
imp 23931 95
imp 23932 95
all 23933
imp 23934 95
imp 768 23935
imp 23936 95
imp 1969 23937
imp 23938 95
imp 18797 110
imp 23939 23940
all 23941
all 23928
all 23943
spec 349 1 3500
spec 23944 8 23945
spec 23942 0 23946
spec 23928 1 23947
mp 1872 23948 3500
intro 4731
mp 23903 3500 23950
* 8 1
+ 23952 1
= 23953 1
imp 23954 95
imp 695 23955
imp 23956 95
spec 23909 1 3500
mp 695 3500 3500
+ 13088 1
= 23960 0
= 23960 2
mul0 8
law 23963
refl 23953
law 23965
subst 23962 23952 1 23964 23966
subst 23961 9414 1 9846 23967
mp 23954 23959 23968
intro 23969
mp 23957 23958 23970
intro 23971
intro 23972
mp 23912 23951 23973
intro 23974
mp 23915 23949 23975
intro 23976
gen 23977
gen 23978
mp 1875 23902 23979
intro 23980
+ 76 1
= 23982 1
imp 23983 95
all 23984
imp 23985 95
imp 23986 95
imp 695 23987
imp 23988 95
imp 695 23989
imp 23990 95
imp 23903 23991
imp 23992 95
= 1285 1
imp 23994 95
all 23995
imp 23996 95
imp 23997 95
imp 1043 23998
imp 23999 95
imp 238 24000
imp 24001 95
imp 233 24002
imp 24003 95
= 1247 1
imp 24005 95
all 24006
imp 24007 95
imp 24008 95
imp 225 24009
imp 24010 95
imp 238 24011
imp 24012 95
imp 332 24013
imp 24014 95
imp 24015 110
imp 24004 24016
= 12994 1
imp 24018 95
all 24019
imp 24020 95
imp 24021 95
imp 3444 24022
imp 24023 95
imp 768 24024
imp 24025 95
imp 1969 24026
imp 24027 95
= 13007 1
imp 24029 95
all 24030
imp 24031 95
imp 24032 95
imp 242 24033
imp 24034 95
imp 768 24035
imp 24036 95
imp 5703 24037
imp 24038 95
imp 24039 110
imp 24028 24040
all 24041
all 24017
all 24043
spec 1301 1 3500
spec 24044 8 24045
spec 24042 0 24046
spec 24017 1 24047
mp 1858 24048 3500
spec 23984 1 3500
mp 23954 24050 23968
intro 24051
mp 23986 23959 24052
intro 24053
intro 24054
mp 23990 23951 24055
intro 24056
mp 23993 24049 24057
intro 24058
gen 24059
gen 24060
mp 1861 23981 24061
intro 24062
imp 1637 95
spec 204 0 3500
mp 198 24065 3500
imp 1691 197
imp 1136 1700
imp 24068 95
imp 24069 95
all 24070
imp 24071 95
imp 238 24072
imp 1687 24073
imp 24074 95
imp 332 24075
imp 24076 95
imp 24077 95
imp 24067 24078
imp 24079 95
imp 24080 95
all 24081
imp 24082 95
imp 1443 197
imp 987 1463
all 24085
all 24086
imp 24087 1064
imp 24088 95
imp 24089 95
imp 461 24090
imp 24091 95
imp 24092 95
all 24093
imp 24094 95
imp 24095 95
all 24096
imp 24097 95
= 298 467
imp 24099 95
all 24100
imp 24101 95
imp 24102 95
imp 730 24103
imp 24104 95
imp 24105 95
imp 24098 24106
imp 24107 95
imp 24108 95
all 24109
imp 24110 95
imp 695 24111
imp 1438 24112
imp 24113 95
imp 1235 24114
imp 24115 95
imp 24116 95
imp 24084 24117
imp 24118 95
imp 24119 95
all 24120
imp 24121 95
subst 1264 8 199 3500 13084
= 1779 467
imp 24124 95
all 24125
imp 24126 95
imp 24127 95
imp 1777 24128
imp 24129 95
imp 24130 95
imp 24098 24131
imp 24132 95
imp 24133 95
all 24134
imp 24135 95
imp 1773 24136
imp 1438 24137
imp 24138 95
imp 1769 24139
imp 24140 95
imp 24141 95
imp 24084 24142
imp 24143 95
imp 24144 95
all 24145
imp 24146 95
spec 1805 20 3500
imp 1314 95
imp 940 95
imp 24150 242
spec 272 20 3500
spec 24151 57 24152
mp 24149 24153 3500
mp 1310 24148 24154
spec 24147 0 24155
subst 24122 199 8 24123 24156
mp 24083 3500 24157
intro 24158
gen 24159
mp 202 24066 24160
intro 24161
dne 24162
mp 1845 3500 24163
intro 24164
spec 1843 1 3500
imp 1314 1638
imp 465 619
all 24168
all 24169
imp 24170 502
imp 24171 95
imp 24172 95
imp 461 24173
imp 24174 95
imp 24175 95
all 24176
imp 24177 95
imp 24178 95
all 24179
imp 24180 95
imp 24181 1745
imp 24182 95
imp 24183 95
all 24184
imp 24185 95
imp 264 24186
imp 1310 24187
imp 24188 95
imp 1640 24189
imp 24190 95
imp 24191 95
imp 24167 24192
imp 24193 95
subst 2372 0 1 3500 16501
spec 1838 8 3500
subst 24194 1 0 24195 24196
mp 1680 24166 24197
intro 24198
mp 1845 3500 24199
intro 24200
mp 198 24165 24201
intro 24202
dne 24203
mp 1845 3500 24204
intro 24205
imp 1314 24194
spec 1841 8 3500
spec 24207 0 24208
mp 1637 24209 3500
mp 1680 24166 24210
intro 24211
mp 1845 3500 24212
intro 24213
mp 24064 24206 24214
intro 24215
dne 24216
gen 24217
gen 24218
mp 1847 24063 24219
intro 24220
mp 1639 3500 23950
mp 1640 3500 23950
spec 187 57 3500
imp 127 1767
imp 1310 24225
imp 114 1767
imp 1644 24227
all 24228
spec 131 445 3500
spec 24229 8 24230
spec 24226 57 24231
mp 1644 24232 3500
mp 1637 24233 3500
mp 2503 24224 24234
intro 24235
dne 24236
intro 24237
intro 24238
mp 1674 24223 24239
intro 24240
mp 1677 24222 24241
intro 24242
intro 24243
gen 24244
gen 24245
mp 1842 24221 24246
intro 24247
mp 1811 3500 23950
mp 1812 3500 23950
spec 187 1 3500
= 5 1
imp 24252 95
all 24253
imp 24254 95
imp 103 264
imp 1816 24256
imp 114 264
imp 695 24258
all 24259
spec 131 57 3500
spec 24260 1 24261
spec 24257 1 24262
mp 1816 24263 3500
spec 98 1 3500
mp 24255 24264 24265
mp 1816 24251 24266
intro 24267
dne 24268
intro 24269
intro 24270
mp 1832 24250 24271
intro 24272
mp 1835 24249 24273
intro 24274
gen 24275
mp 1839 24248 24276
intro 24277
s 9
= 24279 1
imp 24280 197
= 234 470
imp 24282 95
all 24283
imp 24284 95
= 11 1778
imp 24286 95
all 24287
imp 24288 95
s 1778
+ 24290 0
= 24291 1330
imp 24292 95
all 24293
imp 24294 95
imp 24295 95
imp 24289 24296
imp 24297 95
imp 24298 95
imp 1329 24299
imp 24300 95
imp 24301 95
all 24302
imp 24303 95
imp 24285 24304
imp 1310 24305
imp 24306 95
imp 24281 24307
imp 24308 95
imp 24309 95
imp 1315 24310
imp 24311 95
imp 24312 95
all 24313
imp 24314 95
imp 1803 24315
all 24316
imp 1637 197
imp 18265 197
= 446 1659
imp 24320 95
all 24321
imp 24322 95
imp 24323 95
imp 1810 24324
imp 24325 95
imp 24326 95
imp 1075 24327
imp 24328 95
imp 24329 95
all 24330
imp 24331 95
imp 16858 24332
imp 1644 24333
imp 24334 95
imp 24319 24335
imp 24336 95
imp 24337 95
imp 24318 24338
imp 24339 95
imp 24340 95
all 24341
imp 24342 95
ind 1803
imp 18265 1638
= 446 1817
imp 24346 95
all 24347
imp 24348 95
imp 24349 95
imp 1810 24350
imp 24351 95
imp 24352 95
imp 513 24353
imp 24354 95
imp 24355 95
all 24356
imp 24357 95
imp 16858 24358
imp 1767 24359
imp 24360 95
imp 24345 24361
imp 24362 95
imp 24363 95
imp 1811 24364
imp 24365 95
spec 24341 1 3500
spec 1682 0 3500
spec 1681 57 24368
mp 1767 24369 3500
mp 24366 24367 24370
intro 24371
mp 24343 24344 24372
= 470 1
imp 24374 197
= 234 1778
imp 24376 95
all 24377
imp 24378 95
= 11 571
imp 24380 95
all 24381
imp 24382 95
s 571
+ 24384 0
= 24385 1189
imp 24386 95
all 24387
imp 24388 95
imp 24389 95
imp 24383 24390
imp 24391 95
imp 24392 95
imp 1136 24393
imp 24394 95
imp 24395 95
all 24396
imp 24397 95
imp 24379 24398
imp 1687 24399
imp 24400 95
imp 24375 24401
imp 24402 95
imp 24403 95
imp 24067 24404
imp 24405 95
imp 24406 95
all 24407
imp 24408 95
= 234 297
imp 24410 95
all 24411
imp 24412 95
= 174 1
imp 24414 197
= 11 274
imp 24416 95
all 24417
imp 24418 95
+ 571 0
= 24420 1189
imp 24421 95
all 24422
imp 24423 95
imp 24424 95
imp 24419 24425
imp 24426 95
imp 24427 95
imp 1136 24428
imp 24429 95
imp 24430 95
all 24431
imp 24432 95
imp 24413 24433
imp 1687 24434
imp 24435 95
imp 24415 24436
imp 24437 95
imp 24438 95
imp 24067 24439
imp 24440 95
imp 24441 24433
imp 24413 24442
imp 1687 24443
imp 24119 24111
imp 695 24445
imp 1438 24446
all 24447
spec 1356 20 3500
spec 24448 9 24449
spec 24444 0 24450
mp 1310 24451 3500
spec 521 8 3500
mp 1773 24452 24453
mp 1800 24454 3500
= 1778 1
imp 24456 197
= 234 571
imp 24458 95
all 24459
imp 24460 95
= 11 3523
imp 24462 95
all 24463
imp 24464 95
s 3523
+ 24466 0
= 24467 467
imp 24468 95
all 24469
imp 24470 95
imp 24471 95
imp 24465 24472
imp 24473 95
imp 24474 95
imp 24098 24475
imp 24476 95
imp 24477 95
all 24478
imp 24479 95
imp 24461 24480
imp 1438 24481
imp 24482 95
imp 24457 24483
imp 24484 95
imp 24485 95
imp 24084 24486
imp 24487 95
imp 24488 95
all 24489
imp 24490 95
imp 1691 1768
imp 24374 1768
imp 3519 1122
all 24494
all 24495
imp 24496 3539
imp 24497 95
imp 24498 95
imp 461 24499
imp 24500 95
imp 24501 95
all 24502
imp 24503 95
imp 24504 95
all 24505
imp 24506 95
imp 24507 24393
imp 24508 95
imp 24509 95
all 24510
imp 24511 95
imp 24379 24512
imp 1687 24513
imp 24514 95
imp 24493 24515
imp 24516 95
imp 24517 95
imp 24492 24518
imp 24519 95
spec 24489 9 3500
imp 1443 24414
imp 197 24414
imp 19428 1463
all 24524
all 24525
= 298 19436
imp 24527 95
all 24528
imp 24529 95
+ 19441 118
= 20 24531
imp 24532 95
all 24533
imp 24534 95
imp 24535 95
imp 24530 24536
imp 24537 95
imp 24538 95
imp 24526 24539
imp 24540 95
imp 24541 95
imp 461 24542
imp 24543 95
imp 24544 95
all 24545
imp 24546 95
imp 24547 95
all 24548
imp 24549 95
= 175 467
imp 24551 95
all 24552
imp 24553 95
imp 24554 95
imp 210 24555
imp 24556 95
imp 24557 95
imp 24550 24558
imp 24559 95
imp 24560 95
all 24561
imp 24562 95
imp 264 24563
imp 1438 24564
imp 24565 95
imp 24523 24566
imp 24567 95
imp 24568 95
imp 24522 24569
imp 24570 95
= 22074 1778
imp 24572 95
all 24573
imp 24574 95
+ 23245 0
= 24576 8
imp 24577 95
all 24578
imp 24579 95
= 11 23245
imp 24581 95
all 24582
imp 24583 95
= 1330 0
imp 24584 24585
imp 24580 24586
spec 220 650 3500
spec 24587 470 24588
= 24385 8
imp 24590 95
all 24591
imp 24592 95
imp 24593 95
imp 24594 24383
spec 1305 470 3500
spec 24595 650 24596
mp 24296 24597 3500
mp 24575 24589 24598
mp 1783 24599 3500
imp 550 619
all 24601
all 24602
= 3558 573
imp 24604 95
all 24605
imp 24606 95
+ 578 3556
= 20 24608
imp 24609 95
all 24610
imp 24611 95
imp 24612 95
imp 24607 24613
imp 24614 95
imp 24615 95
imp 24603 24616
imp 24617 95
imp 24618 95
imp 461 24619
imp 24620 95
imp 24621 95
all 24622
imp 24623 95
imp 24624 95
all 24625
imp 24626 95
imp 24507 24571
imp 1438 24628
= 446 466
imp 24630 95
all 24631
imp 24632 95
imp 2609 232
* 8 2102
s 24635
+ 24636 0
= 24637 472
imp 24638 95
all 24639
imp 24640 95
+ 477 24635
= 133 24642
imp 24643 95
all 24644
imp 24645 95
imp 24646 95
imp 24641 24647
imp 24648 95
imp 396 24649
imp 602 24650
all 24651
all 24652
imp 24653 638
imp 24654 95
imp 24655 95
imp 461 24656
imp 24657 95
imp 24658 95
all 24659
imp 24660 95
imp 24661 95
all 24662
imp 24663 95
= 175 552
imp 24665 95
all 24666
imp 24667 95
imp 24668 95
imp 210 24669
imp 24670 95
imp 24671 95
imp 24664 24672
imp 24673 95
imp 24674 95
all 24675
imp 24676 95
imp 264 24677
imp 24633 24678
imp 24679 95
imp 1737 24680
imp 24681 95
imp 24682 95
imp 24634 24683
imp 24684 95
imp 24098 24685
imp 24633 24686
all 24687
spec 1762 118 3500
spec 24688 9 24689
spec 24629 650 24690
mp 1687 24691 3500
= 3589 3525
imp 24693 95
all 24694
imp 24695 95
+ 3530 3587
= 20 24697
imp 24698 95
all 24699
imp 24700 95
imp 24701 95
imp 24696 24702
imp 24703 95
imp 24704 95
imp 24496 24705
imp 24706 95
imp 24707 95
imp 461 24708
imp 24709 95
imp 24710 95
all 24711
imp 24712 95
imp 24713 95
all 24714
imp 24715 95
imp 1413 24716
imp 550 1463
all 24718
all 24719
* 118 603
s 24721
+ 24722 0
= 24723 573
imp 24724 95
all 24725
imp 24726 95
+ 578 24721
= 20 24728
imp 24729 95
all 24730
imp 24731 95
imp 24732 95
imp 24727 24733
imp 24734 95
imp 24735 95
imp 24720 24736
imp 24737 95
imp 24738 95
imp 461 24739
imp 24740 95
imp 24741 95
all 24742
imp 24743 95
imp 24744 95
all 24745
imp 24746 95
imp 24098 24747
all 24748
spec 1105 118 3500
spec 24749 8 24750
spec 24717 0 24751
mp 1329 24752 3500
mp 24627 24692 24753
subst 24571 650 470 24600 24754
mp 24520 24521 24755
intro 24756
mp 24491 3500 24757
intro 24758
imp 24374 232
imp 1413 24393
imp 24761 95
imp 24762 95
all 24763
imp 24764 95
imp 24379 24765
imp 1687 24766
imp 24767 95
imp 24760 24768
imp 24769 95
imp 24770 95
imp 1692 24771
imp 24772 95
spec 24489 8 3500
imp 24456 231
imp 1490 24475
imp 24776 95
imp 24777 95
all 24778
imp 24779 95
imp 24461 24780
imp 1438 24781
imp 24782 95
imp 24775 24783
imp 24784 95
imp 24785 95
imp 1444 24786
imp 24787 95
imp 24389 24788
imp 24383 24789
imp 1413 24790
imp 24461 24791
imp 1438 24792
= 234 3523
imp 24794 95
all 24795
imp 24796 95
= 571 1
imp 24798 232
= 11 19434
imp 24800 95
all 24801
imp 24802 95
s 19434
+ 24804 0
= 24805 552
imp 24806 95
all 24807
imp 24808 95
imp 24809 95
imp 24803 24810
imp 24811 95
imp 24812 95
imp 24664 24813
imp 24814 95
imp 24815 95
all 24816
imp 24817 95
imp 24797 24818
imp 24633 24819
imp 24820 95
imp 24799 24821
imp 24822 95
imp 24823 95
imp 24634 24824
imp 24825 95
imp 24471 24826
imp 24465 24827
imp 24098 24828
imp 24797 24829
imp 24633 24830
all 24831
= 446 551
imp 24833 95
all 24834
imp 24835 95
imp 987 24650
all 24837
all 24838
imp 24839 1064
imp 24840 95
imp 24841 95
imp 461 24842
imp 24843 95
imp 24844 95
all 24845
imp 24846 95
imp 24847 95
all 24848
imp 24849 95
= 298 552
imp 24851 95
all 24852
imp 24853 95
imp 2604 232
* 8 2024
s 24856
+ 24857 0
= 24858 472
imp 24859 95
all 24860
imp 24861 95
+ 477 24856
= 133 24863
imp 24864 95
all 24865
imp 24866 95
imp 24867 95
imp 24862 24868
imp 24869 95
imp 396 24870
imp 602 24871
all 24872
all 24873
imp 24874 638
imp 24875 95
imp 24876 95
imp 461 24877
imp 24878 95
imp 24879 95
all 24880
imp 24881 95
imp 24882 95
all 24883
imp 24884 95
= 275 604
imp 24886 95
all 24887
imp 24888 95
imp 24889 95
imp 772 24890
imp 24891 95
imp 24892 95
imp 24885 24893
imp 24894 95
imp 24895 95
all 24896
imp 24897 95
imp 238 24898
imp 24836 24899
imp 24900 95
imp 233 24901
imp 24902 95
imp 24903 95
imp 24855 24904
imp 24905 95
imp 24854 24906
imp 730 24907
imp 24850 24908
imp 238 24909
imp 24836 24910
all 24911
all 24912
spec 1721 118 3500
spec 24913 470 24914
spec 24832 8 24915
spec 24793 0 24916
mp 1687 24917 3500
spec 521 174 3500
mp 24379 24918 24919
mp 1329 24920 3500
= 298 1778
imp 24922 95
all 24923
imp 24924 95
= 28 274
imp 24926 95
all 24927
imp 24928 95
imp 1524 114
imp 24929 24930
spec 131 0 3500
spec 130 174 24932
spec 24931 470 24933
mp 1777 24934 3500
spec 108 174 3500
mp 24925 24935 24936
mp 24289 24921 24937
mp 24295 24938 3500
mp 24773 24774 24939
intro 24940
mp 24491 3500 24941
intro 24942
mp 24296 24759 24943
intro 24944
dne 24945
intro 24946
mp 1783 3500 3500
intro 24948
intro 24949
mp 1785 3500 24950
intro 24951
dne 24952
mp 1783 24947 24953
intro 24954
mp 1777 3500 3500
intro 24956
intro 24957
mp 1785 3500 24958
intro 24959
dne 24960
mp 1777 24955 24961
intro 24962
mp 1786 3500 3500
intro 24964
intro 24965
mp 1788 3500 24966
intro 24967
dne 24968
mp 1786 24963 24969
intro 24970
mp 1329 3500 3500
intro 24972
intro 24973
mp 1788 3500 24974
intro 24975
dne 24976
mp 1329 24971 24977
intro 24978
mp 1789 24979 3500
mp 24491 3500 24980
intro 24981
gen 24982
mp 1791 24455 24983
intro 24984
dne 24985
mp 24409 3500 24986
intro 24987
gen 24988
mp 1802 3500 24989
intro 24990
dne 24991
intro 24992
gen 24993
mp 24317 24373 24994
intro 24995
gen 24996
mp 1806 24278 24997
intro 24998
= 10 1659
imp 25000 95
all 25001
imp 25002 95
imp 1691 231
imp 1372 1479
imp 25005 95
imp 25006 95
imp 461 25007
imp 25008 95
imp 25009 95
all 25010
imp 25011 95
imp 25012 95
all 25013
imp 25014 95
= 298 1189
imp 25016 95
all 25017
imp 25018 95
imp 25019 95
imp 730 25020
imp 25021 95
imp 25022 95
imp 25015 25023
imp 25024 95
imp 25025 95
all 25026
imp 25027 95
imp 695 25028
imp 1687 25029
imp 25030 95
imp 21988 25031
imp 25032 95
imp 25033 95
imp 25004 25034
imp 25035 95
imp 1741 25036
imp 210 25037
imp 649 25038
imp 695 25039
imp 1687 25040
imp 1443 232
imp 602 1463
all 25043
all 25044
imp 25045 638
imp 25046 95
imp 25047 95
imp 461 25048
imp 25049 95
imp 25050 95
all 25051
imp 25052 95
imp 25053 95
all 25054
imp 25055 95
= 275 467
imp 25057 95
all 25058
imp 25059 95
imp 25060 95
imp 772 25061
imp 25062 95
imp 25063 95
imp 25056 25064
imp 25065 95
imp 25066 95
all 25067
imp 25068 95
imp 238 25069
imp 1438 25070
imp 25071 95
imp 233 25072
imp 25073 95
imp 25074 95
imp 25042 25075
imp 25076 95
imp 25019 25077
imp 730 25078
imp 1136 25079
imp 238 25080
imp 1438 25081
all 25082
= 275 552
imp 25084 95
all 25085
imp 25086 95
imp 25087 95
imp 772 25088
imp 25089 95
imp 25090 95
imp 24664 25091
imp 25092 95
imp 25093 95
all 25094
imp 25095 95
imp 238 25096
imp 24633 25097
imp 25098 95
imp 233 25099
imp 25100 95
imp 25101 95
imp 24634 25102
imp 25103 95
imp 24102 25104
imp 730 25105
imp 24098 25106
imp 238 25107
imp 24633 25108
all 25109
all 25110
spec 1721 20 3500
spec 25111 0 25112
spec 25083 8 25113
spec 25041 0 25114
mp 1310 25115 3500
imp 649 264
imp 1136 264
all 25118
spec 1187 20 3500
imp 1767 264
imp 2319 25121
spec 24260 445 24261
spec 25122 20 25123
spec 108 57 3500
mp 2319 25124 25125
mp 1310 25126 3500
mp 238 25120 25127
spec 25119 8 25128
spec 25117 0 25129
mp 1075 25130 3500
mp 264 25116 25131
mp 1075 25132 3500
spec 98 0 3500
mp 98 25133 25134
+ 448 0
= 25136 1659
imp 25137 95
all 25138
imp 25139 95
= 10 448
imp 25141 95
all 25142
imp 25143 95
= 175 17788
imp 25145 95
all 25146
imp 25147 95
= 17789 8
imp 25149 95
all 25150
imp 25151 95
imp 25152 192
imp 25148 25153
s 61
spec 17460 25155 17461
spec 25154 3554 25156
= 199 25155
imp 23099 192
spec 116 199 3500
spec 25159 25155 25160
= 0 448
= 448 0
= 448 199
refl 25155
law 25165
subst 25164 61 0 9921 25166
subst 25163 199 20052 23114 25167
subst 25163 20052 234 23101 25168
subst 25162 25155 234 25169 25166
subst 23099 234 25155 25170 23115
mp 25158 25161 25171
mp 25144 25157 25172
= 333 1659
imp 25174 95
all 25175
imp 25176 95
= 25136 154
imp 25178 95
all 25179
imp 25180 95
= 17789 152
imp 25182 95
all 25183
imp 25184 95
= 153 8
imp 25186 95
all 25187
imp 25188 95
imp 25189 25152
imp 25185 25190
+ 17710 0
= 25192 20
imp 25193 95
all 25194
imp 25195 95
= 25192 8
imp 25197 95
all 25198
imp 25199 95
imp 114 25200
imp 25196 25201
all 25202
spec 131 25155 3500
spec 25203 76 25204
spec 25191 3554 25205
= 17789 313
imp 25207 95
all 25208
imp 25209 95
imp 114 25210
imp 695 25211
imp 1687 25212
= 17789 12938
imp 25214 95
all 25215
imp 25216 95
imp 114 25217
imp 695 25218
imp 1438 25219
all 25220
spec 17806 20 17807
spec 25221 0 25222
spec 25213 0 25223
mp 1310 25224 3500
mp 264 25225 25131
mp 98 25226 25134
mp 25181 25206 25227
= 154 0
imp 25229 25189
spec 116 76 3500
spec 25230 3554 25231
spec 12091 0 12092
mp 11128 25232 25233
mp 25177 25228 25234
mp 25140 25173 25235
mp 25003 25135 25236
intro 25237
intro 25238
gen 25239
gen 25240
gen 25241
mp 1763 24999 25242
intro 25243
= 12937 154
imp 25245 95
all 25246
imp 25247 95
= 1724 12936
imp 25249 95
all 25250
imp 25251 95
* 277 118
= 1147 25253
imp 25254 95
all 25255
imp 25256 95
+ 25253 0
= 25258 8
imp 25259 95
all 25260
imp 25261 95
= 1147 8
imp 25263 95
all 25264
imp 25265 95
imp 25262 25266
imp 25257 25267
s 22440
+ 25269 0
= 25270 20
imp 25271 95
all 25272
imp 25273 95
= 25270 8
imp 25275 95
all 25276
imp 25277 95
imp 114 25278
imp 25274 25279
all 25280
* 297 8
s 154
spec 131 25283 3500
spec 25281 25282 25284
spec 25268 76 25285
+ 152 57
+ 25287 0
= 25288 12936
imp 25289 95
all 25290
imp 25291 95
= 1724 25287
imp 25293 95
all 25294
imp 25295 95
+ 1145 57
= 1147 25297
imp 25298 95
all 25299
imp 25300 95
+ 25297 0
= 25302 8
imp 25303 95
all 25304
imp 25305 95
imp 25306 25266
imp 25301 25307
+ 154 57
spec 25281 25309 25284
spec 25308 25282 25310
= 25283 25309
= 1723 0
imp 25313 25266
spec 116 25283 3500
spec 25314 25309 25315
+ 57 1659
= 0 25287
= 25287 0
+ 1659 57
= 23296 23224
spec 18 1659 3500
spec 25321 57 25322
= 25287 20052
spec 10443 8 10444
refl 25309
law 25326
subst 25324 154 1659 25325 25327
subst 25319 25320 25317 25323 25328
subst 25318 25309 25317 25329 25327
s 1659
+ 23223 57
= 0 25332
= 25332 0
+ 1659 1
s 25335
+ 23223 1
s 25337
= 25338 199
add0 1659
law 25340
refl 25336
law 25342
subst 25339 25335 1659 25341 25343
addS 1659 1
law 25345
subst 25334 25336 25331 25344 25346
refl 25320
law 25348
subst 25333 25320 25331 25347 25349
= 1723 199
refl 25283
law 25352
subst 25351 154 1659 25325 25353
subst 25313 25331 25320 25350 25354
subst 25313 25320 25317 25323 25355
subst 25313 25317 25309 25330 25356
mp 25312 25316 25357
mp 25296 25311 25358
+ 152 20
+ 25360 0
= 25361 12936
imp 25362 95
all 25363
imp 25364 95
= 25288 25360
imp 25366 95
all 25367
imp 25368 95
+ 1145 118
= 25302 25370
imp 25371 95
all 25372
imp 25373 95
+ 25370 0
= 25375 8
imp 25376 95
all 25377
imp 25378 95
imp 25379 25306
imp 25374 25380
+ 22440 57
+ 25382 0
= 25383 20
imp 25384 95
all 25385
imp 25386 95
= 25383 8
imp 25388 95
all 25389
imp 25390 95
imp 114 25391
imp 25387 25392
all 25393
+ 154 8
spec 131 25309 3500
spec 25394 25395 25396
spec 25381 25282 25397
= 153 152
imp 25399 95
all 25400
imp 25401 95
+ 1145 0
= 25403 1145
imp 25404 95
all 25405
imp 25406 95
= 25302 23180
imp 25408 95
all 25409
imp 25410 95
imp 264 25411
imp 25407 25412
+ 22440 0
= 25414 22440
imp 25415 95
all 25416
imp 25417 95
+ 22440 20
+ 25419 0
+ 22440 8
= 25420 25421
imp 25422 95
all 25423
imp 25424 95
imp 114 25425
imp 25418 25426
all 25427
= 2945 118
imp 25429 95
all 25430
imp 25431 95
+ 2944 20
+ 25433 0
= 25434 141
imp 25435 95
all 25436
imp 25437 95
imp 114 25438
imp 25432 25439
all 25440
all 25441
spec 150 154 3500
spec 25442 154 25443
spec 25428 57 25444
spec 25413 8 25445
spec 98 154 3500
mp 25402 25446 25447
mp 695 25448 3500
mp 25369 25398 25449
= 25395 25282
= 25360 0
imp 25452 25379
spec 116 25395 3500
spec 25453 25282 25454
+ 8 1659
= 0 12936
= 12936 0
* 9175 8
* 10127 20
= 25460 0
+ 447 154
+ 3239 152
= 25463 0
+ 8 154
+ 20 152
= 25466 28
refl 25465
law 25468
subst 25467 154 1659 25325 25469
+ 0 152
= 25463 25471
refl 25462
law 25473
subst 25472 447 8 9873 25474
subst 25464 25465 25456 25470 25475
* 10127 0
+ 61 1938
= 25477 25478
spec 19411 118 19412
spec 25479 8 25480
subst 25461 25462 25456 25476 25481
= 12936 3554
refl 25282
law 25484
subst 25483 297 9175 17747 25485
subst 25458 25459 25456 25482 25486
subst 25457 25282 25456 25487 25485
+ 1659 8
spec 25321 8 25322
= 25360 45
refl 25395
law 25492
subst 25491 154 1659 25325 25493
subst 25452 25489 25456 25490 25494
subst 25452 25456 25282 25488 25495
mp 25451 25455 25496
mp 25365 25450 25497
mp 25292 25359 25498
mp 25252 25286 25499
= 1495 133
imp 25501 95
all 25502
imp 25503 95
= 25258 313
imp 25505 95
all 25506
imp 25507 95
imp 127 25508
imp 25504 25509
= 2110 276
imp 25511 95
all 25512
imp 25513 95
* 546 20
+ 25515 0
= 25516 12938
imp 25517 95
all 25518
imp 25519 95
imp 114 25520
imp 25514 25521
all 25522
= 4424 118
imp 25524 95
all 25525
imp 25526 95
* 3515 20
+ 25528 0
= 25529 154
imp 25530 95
all 25531
imp 25532 95
imp 114 25533
imp 25527 25534
all 25535
all 25536
spec 163 297 3500
spec 25537 20 25538
spec 25523 8 25539
spec 25510 0 25540
mp 1572 25541 3500
mp 114 25542 3500
mp 25248 25500 25543
intro 25544
intro 25545
intro 25546
gen 25547
gen 25548
gen 25549
gen 25550
mp 1735 25244 25551
intro 25552
imp 4256 1767
imp 1438 25554
spec 24229 118 24230
spec 25555 57 25556
mp 1687 25557 3500
mp 1691 25558 3500
mp 2503 24224 25559
intro 25560
dne 25561
intro 25562
mp 1692 3500 25563
= 119 1
imp 25565 95
all 25566
imp 25567 95
imp 940 264
imp 768 25569
spec 24260 20 24261
spec 25570 1 25571
mp 238 25572 3500
imp 2390 940
spec 116 20 3500
spec 25574 1 25575
mp 231 25576 3500
mp 25568 25573 25577
mp 1816 24251 25578
intro 25579
dne 25580
intro 25581
mp 233 3500 25582
spec 1703 0 3500
mp 730 3500 3500
mp 1334 25585 3500
intro 25586
mp 1337 24972 25587
intro 25588
mp 1340 25584 25589
intro 25590
intro 25591
intro 25592
mp 1707 25583 25593
intro 25594
mp 1710 25564 25595
intro 25596
intro 25597
intro 25598
intro 25599
intro 25600
intro 25601
gen 25602
gen 25603
gen 25604
gen 25605
mp 1722 25553 25606
intro 25607
imp 489 1208
imp 25609 95
imp 25610 95
imp 461 25611
imp 25612 95
imp 25613 95
all 25614
imp 25615 95
imp 25616 95
all 25617
imp 25618 95
= 10 3239
imp 25620 95
all 25621
imp 25622 95
imp 25623 95
imp 264 25624
imp 25625 95
imp 25626 95
imp 25619 25627
imp 25628 95
spec 1670 57 3500
spec 1219 8 3500
mp 25619 3500 25631
mp 264 3500 3500
refl 447
law 25634
subst 3240 447 8 9873 25635
subst 192 8 447 25636 3500
mp 25623 25633 25637
intro 25638
mp 25626 25632 25639
intro 25640
mp 25629 25630 25641
intro 25642
intro 25643
intro 25644
mp 1674 24223 25645
intro 25646
mp 1677 24222 25647
intro 25648
intro 25649
gen 25650
gen 25651
mp 1683 25608 25652
intro 25653
imp 1443 95
imp 2609 1445
imp 18724 24650
all 25657
all 25658
imp 25659 18743
imp 25660 95
imp 25661 95
imp 461 25662
imp 25663 95
imp 25664 95
all 25665
imp 25666 95
imp 25667 95
all 25668
imp 25669 95
= 2110 552
imp 25671 95
all 25672
imp 25673 95
imp 25674 95
imp 17131 25675
imp 25676 95
imp 25677 95
imp 25670 25678
imp 25679 95
imp 25680 95
all 25681
imp 25682 95
imp 1425 25683
imp 24633 25684
imp 25685 95
imp 7993 25686
imp 25687 95
imp 25688 95
imp 25656 25689
imp 25690 95
= 119 133
imp 25692 95
all 25693
imp 25694 95
imp 25056 1494
imp 25695 25696
imp 25691 25697
imp 1425 25698
imp 24633 25699
imp 2604 2079
imp 8026 24871
all 25702
all 25703
imp 25704 19479
imp 25705 95
imp 25706 95
imp 461 25707
imp 25708 95
imp 25709 95
all 25710
imp 25711 95
imp 25712 95
all 25713
imp 25714 95
= 4424 604
imp 25716 95
all 25717
imp 25718 95
imp 25719 95
imp 17197 25720
imp 25721 95
imp 25722 95
imp 25715 25723
imp 25724 95
imp 25725 95
all 25726
imp 25727 95
imp 2084 25728
imp 24836 25729
imp 25730 95
imp 2080 25731
imp 25732 95
imp 25733 95
imp 25701 25734
imp 25735 95
= 28 276
imp 25737 95
all 25738
imp 25739 95
imp 24850 17131
imp 25740 25741
imp 25736 25742
imp 2084 25743
imp 24836 25744
all 25745
= 446 603
imp 25747 95
all 25748
imp 25749 95
imp 3941 231
s 7233
+ 25752 0
= 25753 472
imp 25754 95
all 25755
imp 25756 95
+ 477 7233
= 133 25758
imp 25759 95
all 25760
imp 25761 95
imp 25762 95
imp 25757 25763
imp 25764 95
imp 396 25765
imp 1369 25766
all 25767
all 25768
imp 25769 1479
imp 25770 95
imp 25771 95
imp 461 25772
imp 25773 95
imp 25774 95
all 25775
imp 25776 95
imp 25777 95
all 25778
imp 25779 95
= 2049 1107
imp 25781 95
all 25782
imp 25783 95
imp 25784 95
imp 17298 25785
imp 25786 95
imp 25787 95
imp 25780 25788
imp 25789 95
imp 25790 95
all 25791
imp 25792 95
imp 2925 25793
imp 25750 25794
imp 25795 95
imp 4038 25796
imp 25797 95
imp 25798 95
imp 25751 25799
imp 25800 95
imp 987 24871
all 25802
all 25803
imp 25804 1064
imp 25805 95
imp 25806 95
imp 461 25807
imp 25808 95
imp 25809 95
all 25810
imp 25811 95
imp 25812 95
all 25813
imp 25814 95
imp 25815 17197
imp 783 25816
imp 25801 25817
imp 2925 25818
imp 25750 25819
all 25820
all 25821
= 446 1026
imp 25823 95
all 25824
imp 25825 95
imp 4019 231
* 8 3009
s 25828
+ 25829 0
= 25830 472
imp 25831 95
all 25832
imp 25833 95
+ 477 25828
= 133 25835
imp 25836 95
all 25837
imp 25838 95
imp 25839 95
imp 25834 25840
imp 25841 95
imp 396 25842
imp 1369 25843
all 25844
all 25845
imp 25846 1479
imp 25847 95
imp 25848 95
imp 461 25849
imp 25850 95
imp 25851 95
all 25852
imp 25853 95
imp 25854 95
all 25855
imp 25856 95
= 1495 1448
imp 25858 95
all 25859
imp 25860 95
imp 25861 95
imp 1494 25862
imp 25863 95
imp 25864 95
imp 25857 25865
imp 25866 95
imp 25867 95
all 25868
imp 25869 95
imp 768 25870
imp 25826 25871
imp 25872 95
imp 1446 25873
imp 25874 95
imp 25875 95
imp 25827 25876
imp 25877 95
imp 987 25766
all 25879
all 25880
imp 25881 1064
imp 25882 95
imp 25883 95
imp 461 25884
imp 25885 95
imp 25886 95
all 25887
imp 25888 95
imp 25889 95
all 25890
imp 25891 95
imp 25892 772
imp 783 25893
imp 25878 25894
imp 768 25895
imp 25826 25896
all 25897
all 25898
all 25899
spec 1616 133 3500
spec 25900 118 25901
spec 25822 20 25902
spec 25746 8 25903
spec 25700 0 25904
imp 4216 95
imp 25906 7997
spec 272 133 3500
spec 25907 57 25908
mp 25655 25909 3500
mp 1438 25905 25910
mp 768 25911 3500
mp 1516 25912 3500
mp 783 25913 3500
mp 1136 25914 3500
mp 772 3500 25915
intro 25916
imp 465 1122
all 25918
all 25919
imp 25920 502
imp 25921 95
imp 25922 95
imp 461 25923
imp 25924 95
imp 25925 95
all 25926
imp 25927 95
imp 25928 95
all 25929
imp 25930 95
imp 465 1463
all 25932
all 25933
imp 25934 502
imp 25935 95
imp 25936 95
imp 461 25937
imp 25938 95
imp 25939 95
all 25940
imp 25941 95
imp 25942 95
all 25943
imp 25944 95
imp 25945 514
spec 516 133 3500
spec 25946 0 25947
imp 892 1463
all 25949
all 25950
s 25282
= 275 25952
imp 25953 95
all 25954
imp 25955 95
* 0 25952
+ 25957 133
= 20 25958
imp 25959 95
all 25960
imp 25961 95
imp 25962 95
imp 25956 25963
imp 25964 95
imp 25965 95
imp 25951 25966
imp 25967 95
imp 25968 95
imp 461 25969
imp 25970 95
imp 25971 95
all 25972
imp 25973 95
imp 25974 95
all 25975
imp 25976 95
= 28 1
imp 25978 95
all 25979
imp 25980 95
spec 1622 8 3500
imp 2609 197
imp 24850 25678
imp 25984 95
imp 25985 95
all 25986
imp 25987 95
imp 1425 25988
imp 24633 25989
imp 25990 95
imp 4378 25991
imp 25992 95
imp 25993 95
imp 25983 25994
imp 25995 95
imp 25996 197
imp 2609 25997
imp 2604 197
= 298 604
imp 26000 95
all 26001
imp 26002 95
imp 26003 95
imp 730 26004
imp 26005 95
imp 26006 95
imp 25815 26007
imp 26008 95
imp 26009 95
all 26010
imp 26011 95
imp 695 26012
imp 24836 26013
imp 26014 95
imp 1235 26015
imp 26016 95
imp 26017 95
imp 25999 26018
imp 26019 95
imp 26020 197
imp 2604 26021
all 26022
spec 1627 133 3500
spec 26023 118 26024
spec 25998 20 26025
mp 1443 26026 3500
mp 1516 26027 3500
subst 127 20 1 26028 3500
mp 25981 25982 26029
subst 25977 8 1 26030 3500
mp 25931 25948 26031
subst 2372 0 57 26032 16501
subst 1494 57 0 26033 3500
mp 772 3500 26034
intro 26035
mp 25655 25917 26036
intro 26037
dne 26038
intro 26039
intro 26040
intro 26041
intro 26042
gen 26043
gen 26044
gen 26045
gen 26046
gen 26047
mp 1633 25654 26048
intro 26049
mp 1315 3500 3500
intro 26051
intro 26052
mp 1350 3500 26053
intro 26054
dne 26055
mp 1314 26056 3500
intro 26057
intro 26058
gen 26059
gen 26060
gen 26061
mp 1628 26050 26062
intro 26063
spec 219 1 8645
mp 1621 26065 3500
mp 103 26066 8669
intro 26067
gen 26068
mp 1623 26064 26069
intro 26070
imp 25996 25988
imp 1425 26072
imp 24633 26073
imp 26020 26012
imp 695 26075
imp 24836 26076
all 26077
spec 1356 133 3500
spec 26078 118 26079
spec 26074 20 26080
mp 1438 26081 3500
mp 768 26082 3500
mp 1516 26083 3500
imp 114 940
imp 8836 26085
all 26086
spec 131 8 3500
spec 26087 0 26088
spec 129 133 26089
imp 25045 674
imp 26091 95
imp 26092 95
imp 461 26093
imp 26094 95
imp 26095 95
all 26096
imp 26097 95
imp 26098 95
all 26099
imp 26100 95
= 134 276
imp 26102 95
all 26103
imp 26104 95
imp 1369 24650
all 26106
all 26107
imp 26108 2229
imp 26109 95
imp 26110 95
imp 461 26111
imp 26112 95
imp 26113 95
all 26114
imp 26115 95
imp 26116 95
all 26117
imp 26118 95
imp 25670 127
imp 26119 26120
imp 26105 26121
imp 2925 26122
= 1439 466
imp 26124 95
all 26125
imp 26126 95
imp 18724 24871
all 26128
all 26129
= 275 18729
imp 26131 95
all 26132
imp 26133 95
+ 18734 133
= 20 26135
imp 26136 95
all 26137
imp 26138 95
imp 26139 95
imp 26134 26140
imp 26141 95
imp 26142 95
imp 26130 26143
imp 26144 95
imp 26145 95
imp 461 26146
imp 26147 95
imp 26148 95
all 26149
imp 26150 95
imp 26151 95
all 26152
imp 26153 95
imp 25715 114
imp 26154 26155
imp 26127 26156
imp 3694 26157
all 26158
= 2605 118
imp 26160 95
all 26161
imp 26162 95
imp 8026 25766
all 26164
all 26165
= 275 8031
imp 26167 95
all 26168
imp 26169 95
+ 8036 133
= 20 26171
imp 26172 95
all 26173
imp 26174 95
imp 26175 95
imp 26170 26176
imp 26177 95
imp 26178 95
imp 26166 26179
imp 26180 95
imp 26181 95
imp 461 26182
imp 26183 95
imp 26184 95
all 26185
imp 26186 95
imp 26187 95
all 26188
imp 26189 95
imp 602 25766
all 26191
all 26192
imp 26193 638
imp 26194 95
imp 26195 95
imp 461 26196
imp 26197 95
imp 26198 95
all 26199
imp 26200 95
imp 26201 95
all 26202
imp 26203 95
imp 26204 114
imp 26190 26205
imp 26163 26206
imp 3720 26207
all 26208
all 26209
imp 25846 1388
imp 26211 95
imp 26212 95
imp 461 26213
imp 26214 95
imp 26215 95
all 26216
imp 26217 95
imp 26218 95
all 26219
imp 26220 95
imp 602 25843
all 26222
all 26223
imp 26224 638
imp 26225 95
imp 26226 95
imp 461 26227
imp 26228 95
imp 26229 95
all 26230
imp 26231 95
imp 26232 95
all 26233
imp 26234 95
imp 26235 114
imp 26221 26236
imp 138 26237
imp 3747 26238
all 26239
all 26240
all 26241
spec 1433 276 3500
spec 26242 20 26243
spec 26210 118 26244
spec 26159 8 26245
spec 26123 0 26246
spec 25122 276 25123
mp 2319 26248 25125
mp 24633 26249 3500
mp 2084 26247 26250
mp 25695 26251 3500
mp 26101 26252 3500
mp 1490 26253 3500
mp 114 26090 26254
mp 1494 26255 3500
intro 26256
mp 1499 3500 3500
intro 26258
intro 26259
mp 1501 3500 26260
intro 26261
dne 26262
mp 1499 26257 26263
intro 26264
mp 1494 3500 3500
intro 26266
intro 26267
mp 1501 3500 26268
intro 26269
dne 26270
mp 1494 26265 26271
intro 26272
mp 1502 3500 3500
intro 26274
intro 26275
mp 1504 3500 26276
intro 26277
dne 26278
mp 1502 26273 26279
intro 26280
mp 1490 3500 3500
intro 26282
intro 26283
mp 1504 3500 26284
intro 26285
dne 26286
mp 1490 26281 26287
intro 26288
mp 1505 26289 3500
mp 25740 3500 26290
intro 26291
gen 26292
mp 1507 26084 26293
intro 26294
dne 26295
intro 26296
intro 26297
intro 26298
intro 26299
intro 26300
gen 26301
gen 26302
gen 26303
gen 26304
gen 26305
mp 1617 26071 26306
intro 26307
all 246
imp 26309 95
= 333 243
imp 26311 95
all 26312
imp 26313 95
= 153 303
imp 26315 95
all 26316
imp 26317 95
= 2139 8
imp 26319 95
all 26320
imp 26321 95
imp 26322 25189
imp 26318 26323
= 25403 20
imp 26325 95
all 26326
imp 26327 95
= 25403 8
imp 26329 95
all 26330
imp 26331 95
imp 114 26332
imp 26328 26333
all 26334
spec 131 76 3500
spec 26335 75 26336
spec 26324 118 26337
= 119 118
imp 26339 95
all 26340
imp 26341 95
= 153 313
imp 26343 95
all 26344
imp 26345 95
imp 114 26346
imp 17780 26347
= 8011 12938
imp 26349 95
all 26350
imp 26351 95
imp 114 26352
imp 19876 26353
all 26354
= 11281 154
imp 26356 95
all 26357
imp 26358 95
imp 114 26359
imp 26163 26360
all 26361
all 26362
spec 163 20 3500
spec 26363 20 26364
spec 26355 0 26365
spec 26348 8 26366
spec 98 20 3500
mp 26342 26367 26368
mp 210 26369 3500
mp 26314 26338 26370
imp 318 95
all 26372
imp 26373 95
imp 768 26374
imp 26375 95
imp 5703 26376
imp 26377 95
all 316
imp 26379 95
imp 26378 26380
= 226 466
imp 26382 95
imp 225 26383
imp 26384 95
imp 26385 95
all 26386
imp 26387 95
imp 695 26388
imp 26389 95
imp 1235 26390
imp 26391 95
all 26383
imp 26393 95
imp 26392 26394
all 26395
spec 1567 118 3500
spec 26396 20 26397
spec 26381 8 26398
mp 255 26399 3500
mp 26310 26371 26400
intro 26401
mp 1597 3500 26402
= 275 133
imp 26404 95
all 26405
imp 26406 95
spec 187 118 3500
= 275 154
imp 26409 95
all 26410
imp 26411 95
= 1495 152
imp 26413 95
all 26414
imp 26415 95
imp 25189 17671
imp 26416 26417
spec 17684 76 17685
spec 26418 118 26419
* 118 174
+ 26421 0
= 26422 154
imp 26423 95
all 26424
imp 26425 95
= 275 26421
imp 26427 95
all 26428
imp 26429 95
* 133 297
= 1495 26431
imp 26432 95
all 26433
imp 26434 95
+ 26431 0
= 26436 8
imp 26437 95
all 26438
imp 26439 95
imp 26440 17671
imp 26435 26441
spec 17684 1585 17685
spec 26442 76 26443
* 133 9
= 1495 26445
imp 26446 95
all 26447
imp 26448 95
imp 26378 26449
imp 768 26450
= 2110 1585
imp 26452 95
all 26453
imp 26454 95
imp 26392 26455
imp 695 26456
all 26457
spec 1593 118 3500
spec 26458 20 26459
spec 26451 8 26460
mp 238 26461 3500
mp 255 26462 3500
mp 26430 26444 26463
= 26436 313
imp 26465 95
all 26466
imp 26467 95
imp 17457 26468
imp 17780 26469
spec 26355 9 26365
spec 26470 0 26471
mp 26342 26472 26368
imp 210 95
spec 272 0 3500
spec 271 8 26475
mp 26474 26476 3500
mp 192 26473 26477
mp 26426 26464 26478
mp 26412 26420 26479
mp 1596 26480 3500
mp 26407 26408 26481
intro 26482
dne 26483
intro 26484
mp 1598 26403 26485
intro 26486
intro 26487
intro 26488
gen 26489
gen 26490
gen 26491
gen 26492
mp 1607 26308 26493
intro 26494
mp 1236 3500 3500
intro 26496
intro 26497
mp 1238 3500 26498
intro 26499
dne 26500
mp 695 26501 3500
+ 8 243
s 26503
+ 26504 0
= 26505 26421
imp 26506 95
all 26507
imp 26508 95
= 275 26504
imp 26510 95
all 26511
imp 26512 95
+ 20 303
s 26514
= 1495 26515
imp 26516 95
all 26517
imp 26518 95
+ 26515 0
= 26520 8
imp 26521 95
all 26522
imp 26523 95
imp 26524 17671
imp 26519 26525
+ 0 75
s 26527
spec 17684 26528 17685
spec 26526 1585 26529
= 297 26528
spec 17714 26528 17715
= 274 199
= 843 0
+ 0 1817
= 0 26503
= 26503 11
spec 12091 8 12092
refl 26527
law 26539
subst 26537 75 1817 26538 26540
subst 26536 26527 26535 26541 26540
+ 1817 0
+ 0 21989
= 21990 26544
spec 18 1817 3500
spec 26545 0 26546
= 843 16
refl 226
law 26549
subst 26548 75 1817 26538 26550
subst 26534 26543 26535 26547 26551
subst 26534 26535 26527 26542 26552
= 0 843
subst 26554 226 118 3500 26550
subst 10126 226 26527 26553 26555
refl 297
law 26557
subst 26533 118 26527 26556 26558
mp 26531 26532 26559
mp 26513 26530 26560
+ 118 243
+ 26562 0
= 26563 26421
imp 26564 95
all 26565
imp 26566 95
= 26505 26562
imp 26568 95
all 26569
imp 26570 95
+ 133 303
= 26520 26572
imp 26573 95
all 26574
imp 26575 95
+ 26572 0
= 26577 8
imp 26578 95
all 26579
imp 26580 95
imp 26581 26524
imp 26576 26582
+ 118 1935
s 26584
+ 26585 0
= 26586 20
imp 26587 95
all 26588
imp 26589 95
= 26586 8
imp 26591 95
all 26592
imp 26593 95
imp 114 26594
imp 26590 26595
all 26596
+ 20 75
spec 131 26528 3500
spec 26597 26598 26599
spec 26583 1585 26600
= 244 243
imp 26602 95
all 26603
imp 26604 95
= 26520 11217
imp 26606 95
all 26607
imp 26608 95
imp 26322 26609
imp 3444 26610
s 1911
+ 26612 0
= 26613 860
imp 26614 95
all 26615
imp 26616 95
imp 114 26617
imp 302 26618
all 26619
spec 1583 0 3500
spec 1582 20 26621
spec 26620 75 26622
spec 26611 75 26623
mp 225 26624 3500
spec 98 75 3500
mp 26605 26625 26626
mp 26571 26601 26627
= 26598 1585
= 26562 0
imp 26630 26581
spec 116 26598 3500
spec 26631 1585 26632
+ 1817 20
= 0 26421
= 26421 0
* 20 11812
* 118 9931
= 26638 0
+ 20 1817
= 119 23840
spec 18 20 3500
spec 26641 1817 26642
+ 19344 75
+ 19346 243
= 26645 0
= 26562 119
refl 26598
law 26648
subst 26647 75 1817 26538 26649
+ 0 243
= 26645 26651
refl 26644
law 26653
subst 26652 19344 20 19352 26654
subst 26646 26598 26640 26650 26655
spec 19364 8 19370
subst 26639 26644 26640 26656 26657
subst 26639 26640 26634 26643 26658
= 26421 704
refl 1585
law 26661
subst 26660 9 11812 22893 26662
subst 26636 26637 26634 26659 26663
subst 26635 1585 26634 26664 26662
subst 26630 26640 26634 26643 26650
subst 26630 26634 1585 26665 26666
mp 26629 26633 26667
mp 26567 26628 26668
mp 26509 26561 26669
intro 26670
mp 227 3500 3500
intro 26672
intro 26673
mp 229 3500 26674
intro 26675
dne 26676
mp 227 26671 26677
intro 26678
mp 225 3500 3500
intro 26680
intro 26681
mp 229 3500 26682
intro 26683
dne 26684
mp 225 26679 26685
intro 26686
mp 230 26687 3500
mp 26430 3500 26688
intro 26689
gen 26690
mp 1227 26502 26691
intro 26692
dne 26693
intro 26694
intro 26695
gen 26696
gen 26697
gen 26698
mp 1594 26495 26699
intro 26700
+ 274 20
+ 26702 0
= 26703 141
imp 26704 95
all 26705
imp 26706 95
= 1574 26702
imp 26708 95
all 26709
imp 26710 95
+ 276 118
s 26712
+ 26713 0
+ 277 118
= 26714 26715
imp 26716 95
all 26717
imp 26718 95
+ 26715 0
= 26720 8
imp 26721 95
all 26722
imp 26723 95
= 26714 8
imp 26725 95
all 26726
imp 26727 95
imp 26724 26728
imp 26719 26729
+ 1149 0
= 26731 20
imp 26732 95
all 26733
imp 26734 95
= 26731 8
imp 26736 95
all 26737
imp 26738 95
imp 114 26739
imp 26735 26740
all 26741
+ 297 8
s 141
spec 131 26744 3500
spec 26742 26743 26745
spec 26730 28 26746
= 26744 26743
= 1573 0
imp 26749 26728
spec 116 26744 3500
spec 26750 26743 26751
= 0 26702
s 134
= 275 26754
spec 14 118 3500
spec 26755 8 26756
refl 26743
law 26758
subst 26753 26743 26744 26757 26759
mp 26748 26752 26760
mp 26711 26747 26761
= 26720 11217
imp 26763 95
all 26764
imp 26765 95
imp 127 26766
imp 25504 26767
+ 546 20
+ 26769 0
= 26770 860
imp 26771 95
all 26772
imp 26773 95
imp 114 26774
imp 25514 26775
all 26776
+ 3515 20
+ 26778 0
= 26779 141
imp 26780 95
all 26781
imp 26782 95
imp 114 26783
imp 25527 26784
all 26785
all 26786
spec 150 297 3500
spec 26787 20 26788
spec 26777 8 26789
spec 26768 0 26790
mp 1572 26791 3500
mp 114 26792 3500
mp 26707 26762 26793
intro 26794
intro 26795
gen 26796
gen 26797
gen 26798
gen 26799
mp 1584 26701 26800
intro 26801
imp 1258 95
all 26803
imp 232 8081
= 1266 276
imp 26806 95
all 26807
imp 26808 95
imp 26809 95
imp 270 26810
imp 26811 95
imp 695 26812
imp 26813 95
imp 26805 26814
imp 26815 95
imp 26816 95
all 26817
imp 26818 95
spec 1281 20 3500
spec 26819 8 26820
spec 246 0 3500
imp 1445 8081
= 13007 276
imp 26824 95
all 26825
imp 26826 95
imp 26827 95
imp 242 26828
imp 26829 95
imp 768 26830
imp 26831 95
imp 26823 26832
imp 26833 95
imp 26834 245
imp 2150 26835
= 8011 466
imp 26837 95
imp 7997 26838
imp 26839 95
imp 26840 95
all 26841
imp 26842 95
imp 1425 26843
imp 26844 95
imp 2650 26845
imp 26846 95
imp 2079 2757
= 13035 466
imp 26849 95
all 26850
imp 26851 95
imp 26852 95
imp 312 26853
imp 26854 95
imp 1425 26855
imp 26856 95
imp 26848 26857
imp 26858 95
imp 26859 315
imp 26847 26860
all 26861
= 244 551
imp 26863 95
imp 242 26864
imp 26865 95
imp 26866 95
all 26867
imp 26868 95
imp 238 26869
imp 26870 95
imp 233 26871
imp 26872 95
imp 231 2752
= 1247 551
imp 26875 95
all 26876
imp 26877 95
imp 26878 95
imp 225 26879
imp 26880 95
imp 238 26881
imp 26882 95
imp 26874 26883
imp 26884 95
imp 26885 26382
imp 26873 26886
all 26887
all 26888
spec 1561 118 3500
spec 26889 20 26890
spec 26862 8 26891
spec 26836 0 26892
mp 255 26893 3500
mp 1258 26894 3500
mp 227 26822 26895
intro 26896
mp 26310 3500 26897
intro 26898
gen 26899
mp 26804 26821 26900
intro 26901
dne 26902
intro 26903
gen 26904
gen 26905
gen 26906
mp 1568 26802 26907
intro 26908
imp 26834 248
imp 2150 26910
imp 768 26911
imp 26859 318
imp 26847 26913
imp 1425 26914
all 26915
imp 26885 26385
imp 26873 26917
imp 238 26918
all 26919
all 26920
spec 1555 118 3500
spec 26921 20 26922
spec 26916 8 26923
spec 26912 0 26924
mp 238 26925 16559
mp 255 26926 3500
mp 1258 26927 3500
mp 229 26928 26674
intro 26929
dne 26930
mp 227 3500 26931
intro 26932
mp 1246 3500 3500
intro 26934
intro 26935
mp 1257 3500 26936
intro 26937
dne 26938
mp 231 26939 3500
= 243 0
= 243 3554
refl 75
law 26943
subst 26942 20 1 3500 26944
subst 26941 8927 1 9910 26945
subst 26548 75 1 26946 26550
subst 26534 5 0 23816 26947
subst 26534 0 118 26940 26948
mp 227 3500 26949
intro 26950
mp 7855 26933 26951
intro 26952
dne 26953
intro 26954
intro 26955
gen 26956
gen 26957
gen 26958
gen 26959
mp 1562 26909 26960
intro 26961
mp 252 3500 3500
intro 26963
intro 26964
mp 254 3500 26965
intro 26966
dne 26967
mp 238 26968 3500
= 843 133
imp 26970 95
imp 3444 26971
imp 26972 95
= 12994 276
imp 26974 95
all 26975
imp 26976 95
imp 26977 95
imp 3444 26978
imp 26979 95
imp 302 26975
imp 26981 95
= 7998 466
imp 26983 95
imp 7997 26984
imp 26985 95
imp 7841 95
imp 2390 26987
+ 303 8
= 26989 276
imp 26990 95
imp 892 26991
imp 26992 95
= 298 466
imp 26994 95
all 26995
imp 26996 95
+ 1935 20
= 26998 466
imp 26999 95
imp 26997 27000
imp 27001 95
imp 3688 321
imp 27003 95
imp 22432 27004
imp 27002 27005
= 275 551
imp 27007 95
all 27008
imp 27009 95
+ 2089 118
= 27011 551
imp 27012 95
imp 27010 27013
imp 27014 95
= 22480 551
imp 27016 95
imp 2088 27017
imp 27018 95
imp 2390 95
imp 11113 27020
imp 27021 95
imp 27019 27022
imp 27015 27023
all 27024
= 298 603
imp 27026 95
all 27027
imp 27028 95
+ 2930 20
= 27030 603
imp 27031 95
imp 27029 27032
imp 27033 95
= 3657 603
imp 27035 95
imp 2929 27036
imp 27037 95
imp 20199 321
imp 27039 95
imp 27038 27040
imp 27034 27041
all 27042
all 27043
= 298 1026
imp 27045 95
all 27046
imp 27047 95
= 23021 1026
imp 27049 95
imp 27048 27050
imp 27051 95
= 3700 1026
imp 27053 95
imp 3698 27054
imp 27055 95
imp 27056 323
imp 27052 27057
all 27058
all 27059
all 27060
= 304 1447
imp 27062 95
imp 302 27063
imp 27064 95
= 314 1447
imp 27066 95
imp 312 27067
imp 27068 95
imp 27069 323
imp 27065 27070
all 27071
all 27072
all 27073
all 27074
spec 330 276 3500
spec 27075 133 27076
spec 27061 118 27077
spec 27044 8 27078
spec 27025 0 27079
spec 27006 20 27080
mp 26993 27081 3500
mp 26982 27082 3500
mp 7841 3500 3500
intro 27084
intro 27085
mp 26988 27083 27086
intro 27087
dne 27088
subst 26986 8 20 27089 3500
intro 27090
mp 302 3500 3500
mp 26974 27092 3500
intro 27093
mp 26982 27091 27094
mp 308 3500 27095
intro 27096
gen 27097
mp 26976 3500 27098
intro 27099
dne 27100
intro 27101
mp 26977 3500 3500
intro 27103
intro 27104
mp 26979 3500 27105
intro 27106
dne 27107
mp 26977 27102 27108
intro 27109
mp 3444 3500 3500
intro 27111
intro 27112
mp 26979 3500 27113
intro 27114
dne 27115
mp 3444 27110 27116
intro 27117
imp 1445 2984
imp 768 26980
imp 27120 95
imp 27119 27121
mp 27120 3500 3500
intro 27123
intro 27124
mp 27122 3500 27125
intro 27126
dne 27127
mp 768 27128 3500
mp 26980 27118 27129
intro 27130
mp 245 3500 3500
intro 27132
intro 27133
mp 247 3500 27134
intro 27135
dne 27136
mp 245 27131 27137
intro 27138
mp 242 3500 3500
intro 27140
intro 27141
mp 247 3500 27142
intro 27143
dne 27144
mp 242 27139 27145
intro 27146
mp 248 27147 3500
mp 26973 3500 27148
intro 27149
gen 27150
mp 250 26969 27151
intro 27152
dne 27153
intro 27154
intro 27155
intro 27156
gen 27157
gen 27158
gen 27159
gen 27160
mp 1556 26962 27161
intro 27162
imp 772 95
spec 271 118 26475
= 298 118
imp 27166 95
all 27167
imp 27168 95
spec 187 20 3500
imp 127 1524
imp 1572 27171
= 1495 20
imp 27173 95
all 27174
imp 27175 95
imp 114 17671
imp 27176 27177
all 27178
spec 131 174 3500
spec 27179 8 27180
spec 27172 20 27181
mp 1520 27182 3500
imp 1494 25695
imp 25056 27184
imp 25691 27185
imp 24633 27186
imp 17131 25740
imp 24850 27188
imp 25736 27189
imp 24836 27190
all 27191
imp 17197 783
imp 25815 27193
imp 25801 27194
imp 25750 27195
all 27196
all 27197
imp 25892 1535
imp 25878 27199
imp 25826 27200
all 27201
all 27202
all 27203
spec 1542 133 3500
spec 27204 118 27205
spec 27198 20 27206
spec 27192 8 27207
spec 27187 0 27208
mp 1438 27209 3500
mp 1516 27210 3500
mp 1136 27211 3500
mp 772 27212 3500
mp 783 27183 27213
mp 27169 27170 27214
intro 27215
mp 27164 27165 27216
intro 27217
intro 27218
intro 27219
intro 27220
gen 27221
gen 27222
gen 27223
gen 27224
gen 27225
mp 1549 27163 27226
intro 27227
imp 1520 95
imp 1524 95
imp 27230 772
spec 1305 20 3500
spec 27231 8 27232
spec 17684 0 17685
spec 27178 118 27234
imp 25056 17671
imp 1572 27236
imp 25691 27237
imp 1425 27238
imp 24633 27239
imp 24850 17681
imp 27176 27241
imp 25736 27242
imp 2084 27243
imp 24836 27244
all 27245
imp 25815 19332
imp 1520 27247
imp 25801 27248
imp 2925 27249
imp 25750 27250
all 27251
all 27252
imp 25892 1524
imp 1520 27254
imp 25878 27255
imp 768 27256
imp 25826 27257
all 27258
all 27259
all 27260
spec 1533 133 3500
spec 27261 118 27262
spec 27253 20 27263
spec 27246 8 27264
spec 27240 0 27265
mp 1438 27266 3500
spec 24260 0 24261
spec 24259 118 27268
imp 25056 264
imp 24850 264
all 27271
spec 1187 133 3500
spec 25122 133 25123
mp 2319 27274 25125
mp 1438 27275 3500
mp 1425 27273 27276
spec 27272 8 27277
spec 27270 0 27278
mp 1136 27279 3500
mp 264 27269 27280
mp 772 27281 3500
mp 768 27267 27282
mp 1516 27283 3500
mp 1520 27284 3500
mp 1136 27285 3500
mp 1524 27235 27286
mp 772 27287 3500
mp 26407 26408 27288
intro 27289
mp 27229 27233 27290
intro 27291
intro 27292
intro 27293
intro 27294
gen 27295
gen 27296
gen 27297
gen 27298
gen 27299
mp 1543 27228 27300
intro 27301
= 22859 20
imp 27303 95
all 27304
imp 27305 95
= 2110 22862
imp 27307 95
all 27308
imp 27309 95
= 22864 8
imp 27311 95
all 27312
imp 27313 95
imp 27314 17681
imp 27310 27315
spec 19335 22852 19336
spec 27316 8 27317
mp 1499 27318 3500
= 24723 19436
imp 27320 95
all 27321
imp 27322 95
+ 19441 24721
= 20 27324
imp 27325 95
all 27326
imp 27327 95
imp 27328 95
imp 27323 27329
imp 27330 95
imp 27331 95
imp 24526 27332
imp 27333 95
imp 27334 95
imp 461 27335
imp 27336 95
imp 27337 95
all 27338
imp 27339 95
imp 27340 95
all 27341
imp 27342 95
imp 19511 24650
all 27344
all 27345
* 133 1026
s 27347
+ 27348 0
= 27349 19517
imp 27350 95
all 27351
imp 27352 95
+ 19522 27347
= 20 27354
imp 27355 95
all 27356
imp 27357 95
imp 27358 95
imp 27353 27359
imp 27360 95
imp 27361 95
imp 27346 27362
imp 27363 95
imp 27364 95
imp 461 27365
imp 27366 95
imp 27367 95
all 27368
imp 27369 95
imp 27370 95
all 27371
imp 27372 95
imp 26108 1479
imp 27374 95
imp 27375 95
imp 461 27376
imp 27377 95
imp 27378 95
all 27379
imp 27380 95
imp 27381 95
all 27382
imp 27383 95
imp 27384 27314
imp 27373 27385
imp 25504 27386
imp 2925 27387
= 175 2050
imp 27389 95
all 27390
imp 27391 95
imp 27392 24871
all 27393
all 27394
s 2048
* 27396 8
s 27397
= 275 27398
imp 27399 95
all 27400
imp 27401 95
* 0 27398
+ 27403 133
= 20 27404
imp 27405 95
all 27406
imp 27407 95
imp 27408 95
imp 27402 27409
imp 27410 95
imp 27411 95
imp 27395 27412
imp 27413 95
imp 27414 95
imp 461 27415
imp 27416 95
imp 27417 95
all 27418
imp 27419 95
imp 27420 95
all 27421
imp 27422 95
imp 26130 18743
imp 27424 95
imp 27425 95
imp 461 27426
imp 27427 95
imp 27428 95
all 27429
imp 27430 95
imp 27431 95
all 27432
imp 27433 95
imp 27434 114
imp 27423 27435
imp 25514 27436
imp 3694 27437
all 27438
= 175 6914
imp 27440 95
all 27441
imp 27442 95
imp 27443 25766
all 27444
all 27445
s 2111
* 27447 8
s 27448
= 275 27449
imp 27450 95
all 27451
imp 27452 95
* 0 27449
+ 27454 133
= 20 27455
imp 27456 95
all 27457
imp 27458 95
imp 27459 95
imp 27453 27460
imp 27461 95
imp 27462 95
imp 27446 27463
imp 27464 95
imp 27465 95
imp 461 27466
imp 27467 95
imp 27468 95
all 27469
imp 27470 95
imp 27471 95
all 27472
imp 27473 95
imp 27474 26205
imp 25527 27475
imp 3720 27476
all 27477
all 27478
spec 26242 297 26243
spec 27479 20 27480
spec 27439 22852 27481
spec 27388 8 27482
mp 2084 27483 26250
mp 1572 27484 3500
* 118 1026
s 27486
+ 27487 0
= 27488 19517
imp 27489 95
all 27490
imp 27491 95
+ 19522 27486
= 20 27493
imp 27494 95
all 27495
imp 27496 95
imp 27497 95
imp 27492 27498
imp 27499 95
imp 27500 95
imp 27346 27501
imp 27502 95
imp 27503 95
imp 461 27504
imp 27505 95
imp 27506 95
all 27507
imp 27508 95
imp 27509 95
all 27510
imp 27511 95
imp 25670 27512
imp 550 24871
all 27514
all 27515
* 118 1447
s 27517
+ 27518 0
= 27519 573
imp 27520 95
all 27521
imp 27522 95
+ 578 27517
= 20 27524
imp 27525 95
all 27526
imp 27527 95
imp 27528 95
imp 27523 27529
imp 27530 95
imp 27531 95
imp 27516 27532
imp 27533 95
imp 27534 95
imp 461 27535
imp 27536 95
imp 27537 95
all 27538
imp 27539 95
imp 27540 95
all 27541
imp 27542 95
imp 25815 27543
all 27544
spec 1105 276 3500
spec 27545 118 27546
spec 27513 0 27547
mp 1490 27548 3500
mp 27343 27485 27549
mp 26101 27550 3500
mp 27306 27319 27551
intro 27552
mp 1499 27553 26263
intro 27554
mp 1494 27555 26271
intro 27556
mp 1502 27557 26279
intro 27558
mp 1490 27559 26287
intro 27560
mp 1505 27561 3500
mp 27176 3500 27562
intro 27563
gen 27564
mp 1507 26084 27565
intro 27566
dne 27567
intro 27568
intro 27569
intro 27570
intro 27571
intro 27572
gen 27573
gen 27574
gen 27575
gen 27576
gen 27577
mp 1534 27302 27578
intro 27579
= 704 8
imp 27581 95
all 27582
imp 27583 95
imp 198 127
imp 27584 27585
spec 1364 8 3500
spec 27586 0 27587
= 1439 133
imp 27589 95
all 27590
imp 27591 95
imp 18724 1463
all 27593
all 27594
= 1495 18729
imp 27596 95
all 27597
imp 27598 95
+ 18734 276
= 20 27600
imp 27601 95
all 27602
imp 27603 95
imp 27604 95
imp 27599 27605
imp 27606 95
imp 27607 95
imp 27595 27608
imp 27609 95
imp 27610 95
imp 461 27611
imp 27612 95
imp 27613 95
all 27614
imp 27615 95
imp 27616 95
all 27617
imp 27618 95
imp 1490 27584
imp 27619 27620
imp 27592 27621
= 2605 276
imp 27623 95
all 27624
imp 27625 95
imp 8026 24650
all 27627
all 27628
imp 27629 26179
imp 27630 95
imp 27631 95
imp 461 27632
imp 27633 95
imp 27634 95
all 27635
imp 27636 95
imp 27637 95
all 27638
imp 27639 95
imp 25670 1361
imp 27640 27641
imp 27626 27642
all 27643
imp 2106 24871
all 27645
all 27646
= 275 2113
imp 27648 95
all 27649
imp 27650 95
+ 2118 133
= 20 27652
imp 27653 95
all 27654
imp 27655 95
imp 27656 95
imp 27651 27657
imp 27658 95
imp 27659 95
imp 27647 27660
imp 27661 95
imp 27662 95
imp 461 27663
imp 27664 95
imp 27665 95
all 27666
imp 27667 95
imp 27668 95
all 27669
imp 27670 95
imp 24885 1361
imp 27671 27672
imp 11292 27673
all 27674
all 27675
imp 25769 1388
imp 27677 95
imp 27678 95
imp 461 27679
imp 27680 95
imp 27681 95
all 27682
imp 27683 95
imp 27684 95
all 27685
imp 27686 95
imp 26204 1361
imp 27687 27688
imp 138 27689
all 27690
all 27691
all 27692
spec 1420 133 3500
spec 27693 118 27694
spec 27676 20 27695
spec 27644 8 27696
spec 27622 0 27697
mp 138 27698 3500
mp 1399 27699 3500
mp 1413 27700 3500
mp 1361 27588 27701
spec 16859 0 16860
imp 1490 264
mp 1425 27273 3500
spec 27272 20 27705
spec 27704 0 27706
mp 1413 27707 3500
mp 264 27703 27708
mp 2594 27709 24195
intro 27710
mp 198 27702 27711
intro 27712
intro 27713
intro 27714
intro 27715
gen 27716
gen 27717
gen 27718
gen 27719
gen 27720
mp 1434 27580 27721
intro 27722
imp 24850 95
all 27724
imp 25815 95
all 27726
imp 27727 95
spec 1224 276 3500
spec 27728 0 27729
= 1938 118
imp 27731 95
all 27732
imp 27733 95
= 1956 8
imp 27735 95
all 27736
imp 27737 95
imp 25659 27608
imp 27739 95
imp 27740 95
imp 461 27741
imp 27742 95
imp 27743 95
all 27744
imp 27745 95
imp 27746 95
all 27747
imp 27748 95
s 8057
+ 27750 0
= 27751 18729
imp 27752 95
all 27753
imp 27754 95
+ 18734 8057
= 20 27756
imp 27757 95
all 27758
imp 27759 95
imp 27760 95
imp 27755 27761
imp 27762 95
imp 27763 95
imp 25659 27764
imp 27765 95
imp 27766 95
imp 461 27767
imp 27768 95
imp 27769 95
all 27770
imp 27771 95
imp 27772 95
all 27773
imp 27774 95
s 2958
+ 27776 0
= 27777 8031
imp 27778 95
all 27779
imp 27780 95
+ 8036 2958
= 20 27782
imp 27783 95
all 27784
imp 27785 95
imp 27786 95
imp 27781 27787
imp 27788 95
imp 27789 95
imp 25704 27790
imp 27791 95
imp 27792 95
imp 461 27793
imp 27794 95
imp 27795 95
all 27796
imp 27797 95
imp 27798 95
all 27799
imp 27800 95
= 313 0
imp 25715 27802
imp 27801 27803
imp 2106 25766
all 27805
all 27806
imp 27807 27660
imp 27808 95
imp 27809 95
imp 461 27810
imp 27811 95
imp 27812 95
all 27813
imp 27814 95
imp 27815 95
all 27816
imp 27817 95
imp 27807 19560
imp 27819 95
imp 27820 95
imp 461 27821
imp 27822 95
imp 27823 95
all 27824
imp 27825 95
imp 27826 95
all 27827
imp 27828 95
imp 27829 110
imp 27818 27830
all 27831
imp 26224 674
imp 27833 95
imp 27834 95
imp 461 27835
imp 27836 95
imp 27837 95
all 27838
imp 27839 95
imp 27840 95
all 27841
imp 27842 95
imp 26235 110
imp 27843 27844
all 27845
all 27846
spec 690 466 3500
spec 27847 133 27848
spec 27832 704 27849
spec 27804 20 27850
imp 892 24871
all 27852
all 27853
= 27777 25952
imp 27855 95
all 27856
imp 27857 95
+ 25957 2958
= 20 27859
imp 27860 95
all 27861
imp 27862 95
imp 27863 95
imp 27858 27864
imp 27865 95
imp 27866 95
imp 27854 27867
imp 27868 95
imp 27869 95
imp 461 27870
imp 27871 95
imp 27872 95
all 27873
imp 27874 95
imp 27875 95
all 27876
imp 27877 95
+ 2102 551
= 175 27879
imp 27880 95
all 27881
imp 27882 95
imp 27883 24871
all 27884
all 27885
s 2803
+ 27887 0
+ 1026 276
s 27889
* 27890 8
s 27891
= 27888 27892
imp 27893 95
all 27894
imp 27895 95
* 0 27892
+ 27897 2803
= 20 27898
imp 27899 95
all 27900
imp 27901 95
imp 27902 95
imp 27896 27903
imp 27904 95
imp 27905 95
imp 27886 27906
imp 27907 95
imp 27908 95
imp 461 27909
imp 27910 95
imp 27911 95
all 27912
imp 27913 95
imp 27914 95
all 27915
imp 27916 95
imp 24885 27917
+ 2024 466
= 175 27919
imp 27920 95
all 27921
imp 27922 95
imp 27923 25766
all 27924
all 27925
s 2842
+ 27927 0
+ 1447 133
s 27929
* 27930 8
s 27931
= 27928 27932
imp 27933 95
all 27934
imp 27935 95
* 0 27932
+ 27937 2842
= 20 27938
imp 27939 95
all 27940
imp 27941 95
imp 27942 95
imp 27936 27943
imp 27944 95
imp 27945 95
imp 27926 27946
imp 27947 95
imp 27948 95
imp 461 27949
imp 27950 95
imp 27951 95
all 27952
imp 27953 95
imp 27954 95
all 27955
imp 27956 95
imp 25892 27957
all 27958
= 2110 8031
imp 27960 95
all 27961
imp 27962 95
+ 8036 466
= 20 27964
imp 27965 95
all 27966
imp 27967 95
imp 27968 95
imp 27963 27969
imp 27970 95
imp 27971 95
imp 27629 27972
imp 27973 95
imp 27974 95
imp 461 27975
imp 27976 95
imp 27977 95
all 27978
imp 27979 95
imp 27980 95
all 27981
imp 27982 95
imp 27647 19560
imp 27984 95
imp 27985 95
imp 461 27986
imp 27987 95
imp 27988 95
all 27989
imp 27990 95
imp 27991 95
all 27992
imp 27993 95
imp 987 25843
all 27995
all 27996
imp 27997 1064
imp 27998 95
imp 27999 95
imp 461 28000
imp 28001 95
imp 28002 95
all 28003
imp 28004 95
imp 28005 95
all 28006
imp 28007 95
+ 2272 466
= 175 28009
imp 28010 95
all 28011
imp 28012 95
imp 28013 25843
all 28014
all 28015
+ 2102 133
s 28017
* 28018 8
s 28019
= 1147 28020
imp 28021 95
all 28022
imp 28023 95
* 0 28020
+ 28025 1145
= 20 28026
imp 28027 95
all 28028
imp 28029 95
imp 28030 95
imp 28024 28031
imp 28032 95
imp 28033 95
imp 28016 28034
imp 28035 95
imp 28036 95
imp 461 28037
imp 28038 95
imp 28039 95
all 28040
imp 28041 95
imp 28042 95
all 28043
imp 28044 95
imp 28008 28045
all 28046
all 28047
imp 27994 28048
* 8 2263
s 28050
+ 28051 0
= 28052 472
imp 28053 95
all 28054
imp 28055 95
+ 477 28050
= 133 28057
imp 28058 95
all 28059
imp 28060 95
imp 28061 95
imp 28056 28062
imp 28063 95
imp 396 28064
imp 987 28065
all 28066
all 28067
imp 28068 1064
imp 28069 95
imp 28070 95
imp 461 28071
imp 28072 95
imp 28073 95
all 28074
imp 28075 95
imp 28076 95
all 28077
imp 28078 95
imp 1141 28065
all 28080
all 28081
imp 28082 1165
imp 28083 95
imp 28084 95
imp 461 28085
imp 28086 95
imp 28087 95
all 28088
imp 28089 95
imp 28090 95
all 28091
imp 28092 95
imp 28079 28093
all 28094
all 28095
imp 25892 28096
all 28097
spec 1182 466 3500
spec 28098 276 28099
spec 28049 118 28100
mp 27983 28101 3500
spec 27959 8 28102
spec 27918 0 28103
mp 24850 28104 3500
subst 27878 860 133 3500 28105
mp 27775 27851 28106
mp 27749 28107 3500
= 704 704
= 1938 313
imp 28110 95
spec 28111 0 3500
refl 704
law 28113
mp 28109 28112 28114
intro 28115
subst 27738 704 20 28108 28116
mp 27734 3500 28117
intro 28118
gen 28119
mp 27725 27730 28120
intro 28121
dne 28122
mp 708 3500 28123
intro 28124
gen 28125
mp 137 3500 28126
intro 28127
dne 28128
intro 28129
intro 28130
intro 28131
gen 28132
gen 28133
gen 28134
gen 28135
gen 28136
mp 1421 27723 28137
intro 28138
all 1982
imp 28140 95
= 119 154
imp 28142 95
all 28143
imp 28144 95
= 134 152
imp 28146 95
all 28147
imp 28148 95
imp 25189 940
imp 28149 28150
spec 19889 76 19890
spec 28151 8 28152
= 134 313
imp 28154 95
all 28155
imp 28156 95
imp 264 28157
spec 725 20 3500
spec 28158 0 28159
mp 264 28160 8674
mp 28145 28153 28161
spec 25230 8 25231
mp 1358 28163 3500
mp 28141 28162 28164
intro 28165
= 154 704
refl 76
law 28168
subst 28167 0 1 3500 28169
subst 25229 13088 1 13097 28170
= 0 154
subst 28172 76 8 3500 28169
subst 320 76 1 28171 28173
mp 232 3500 28174
intro 28175
mp 198 28166 28176
mp 123 3500 28177
intro 28178
gen 28179
mp 1360 3500 28180
intro 28181
dne 28182
intro 28183
intro 28184
gen 28185
gen 28186
mp 1365 28139 28187
intro 28188
mp 1348 3500 3500
intro 28190
intro 28191
mp 1350 3500 28192
intro 28193
dne 28194
mp 1345 3500 3500
intro 28196
intro 28197
mp 1347 28195 28198
intro 28199
dne 28200
mp 1310 28201 3500
mp 695 28202 3500
intro 28203
intro 28204
intro 28205
gen 28206
gen 28207
gen 28208
mp 1357 28189 28209
intro 28210
mp 192 3500 26477
intro 28212
dne 28213
intro 28214
gen 28215
gen 28216
mp 1306 28211 28217
intro 28218
imp 12925 1287
imp 28220 95
imp 17501 95
imp 110 28222
+ 313 118
= 28224 276
imp 28225 95
imp 12935 28226
imp 28227 95
= 1495 466
imp 28229 95
all 28230
imp 28231 95
+ 8010 133
= 28233 466
imp 28234 95
imp 28232 28235
imp 28236 95
imp 10126 95
imp 40 28238
imp 28239 95
imp 22432 28240
imp 28237 28241
= 2110 551
imp 28243 95
all 28244
imp 28245 95
+ 8057 276
= 28247 551
imp 28248 95
imp 28246 28249
imp 28250 95
imp 10375 95
imp 319 28252
imp 28253 95
imp 27019 28254
imp 28251 28255
all 28256
+ 2958 20
= 28258 603
imp 28259 95
imp 27029 28260
imp 28261 95
imp 27038 27004
imp 28262 28263
all 28264
all 28265
spec 27061 8 27077
spec 28266 118 28267
spec 28257 0 28268
spec 28242 20 28269
mp 28228 28270 3500
mp 26982 28271 3500
mp 17501 3500 3500
intro 28273
intro 28274
mp 28223 28272 28275
intro 28276
dne 28277
intro 28278
mp 26982 28279 27094
mp 17501 3500 28280
intro 28281
gen 28282
mp 26976 3500 28283
intro 28284
dne 28285
intro 28286
mp 26977 28287 27108
intro 28288
mp 3444 28289 27116
intro 28290
mp 768 27128 16613
mp 26980 28291 28292
intro 28293
mp 12925 3500 3500
mp 1286 28295 3500
intro 28296
mp 28221 28294 28297
mp 40 3500 28298
intro 28299
gen 28300
mp 1288 3500 28301
intro 28302
dne 28303
intro 28304
mp 1289 3500 3500
intro 28306
intro 28307
mp 1291 3500 28308
intro 28309
dne 28310
mp 1289 28305 28311
intro 28312
intro 13087
intro 28314
mp 1291 3500 28315
intro 28316
dne 28317
mp 1043 28313 28318
intro 28319
mp 1293 3500 3500
intro 28321
intro 28322
mp 1295 3500 28323
intro 28324
dne 28325
mp 238 28326 16559
mp 1292 28320 28327
mp 110 3500 28328
intro 28329
subst 2372 0 118 26940 16501
mp 1284 3500 3500
intro 28332
intro 28333
mp 1295 3500 28334
intro 28335
dne 28336
mp 231 28337 3500
subst 320 118 0 28331 28338
mp 110 3500 28339
intro 28340
mp 7855 28330 28341
intro 28342
dne 28343
intro 28344
intro 28345
gen 28346
gen 28347
gen 28348
gen 28349
mp 1302 28219 28350
intro 28351
imp 17491 95
all 28353
imp 28354 95
imp 264 28355
spec 1233 8 3500
spec 28356 0 28357
mp 264 28358 8674
imp 26804 95
imp 26834 95
all 28361
imp 28362 95
spec 28361 0 3500
imp 248 26834
imp 318 26859
all 28366
imp 26385 26885
all 28368
all 28369
spec 1262 118 3500
spec 28370 20 28371
spec 28367 8 28372
spec 28365 0 28373
mp 230 28374 3500
mp 1258 28364 28375
intro 28376
mp 28363 3500 28377
intro 28378
gen 28379
mp 1227 3500 28380
intro 28381
dne 28382
mp 28360 3500 28383
intro 28384
gen 28385
mp 1230 28359 28386
intro 28387
dne 28388
mp 1280 3500 28389
intro 28390
imp 197 12980
+ 65 20
= 28393 20
imp 28394 95
all 28395
imp 28396 95
imp 28397 95
imp 192 28398
imp 28399 95
imp 264 28400
imp 28401 95
imp 28392 28402
imp 28403 95
spec 1278 8 3500
mp 28392 3500 13085
mp 264 27703 3500
mp 2594 28407 24195
intro 28408
dne 28409
intro 28410
mp 28401 28406 28411
intro 28412
mp 28404 28405 28413
intro 28414
mp 1280 3500 28415
intro 28416
mp 198 28391 28417
intro 28418
dne 28419
gen 28420
gen 28421
mp 1282 28352 28422
intro 28423
spec 16859 20 16860
imp 192 264
imp 1773 28426
spec 24260 199 24261
spec 28427 20 28428
imp 103 521
spec 181 1 3500
spec 28430 0 28431
mp 103 28432 8669
mp 521 28429 28433
mp 225 28434 26685
mp 238 28425 28435
mp 16547 28436 16788
intro 28437
dne 28438
intro 28439
mp 1246 3500 28440
mp 225 3500 26685
spec 1249 8 3500
mp 227 28443 26677
intro 28444
mp 1251 28442 28445
intro 28446
intro 28447
mp 1255 28441 28448
intro 28449
intro 28450
gen 28451
gen 28452
gen 28453
gen 28454
mp 1263 28424 28455
intro 28456
imp 344 95
all 28458
imp 28459 95
imp 26378 95
all 28461
imp 28462 95
spec 28461 8 3500
imp 248 2150
imp 318 26847
all 28466
imp 26385 26873
all 28468
all 28469
spec 259 118 3500
spec 28470 20 28471
spec 28467 8 28472
spec 28465 0 28473
mp 230 28474 3500
mp 255 28464 28475
intro 28476
mp 28463 3500 28477
intro 28478
gen 28479
mp 1227 3500 28480
intro 28481
dne 28482
mp 28460 3500 28483
intro 28484
gen 28485
mp 1230 28359 28486
intro 28487
dne 28488
mp 1242 3500 28489
intro 28490
+ 23952 0
= 28492 20
imp 28493 95
imp 270 28494
imp 28495 95
imp 28496 95
all 28497
imp 28498 95
imp 264 28499
imp 28500 95
imp 1640 28501
imp 28502 95
spec 1240 1 3500
mp 28500 24223 28411
intro 28505
mp 28503 28504 28506
intro 28507
mp 1242 3500 28508
intro 28509
mp 198 28491 28510
intro 28511
dne 28512
gen 28513
gen 28514
mp 1244 28457 28515
intro 28516
spec 265 0 3500
mp 264 28518 3500
imp 340 95
all 28520
imp 28521 95
imp 19114 95
all 28523
imp 28524 95
+ 11952 8
= 28526 133
imp 28527 95
all 28528
imp 28529 95
imp 28530 95
imp 17433 28531
imp 28532 95
imp 28533 95
all 28534
spec 533 0 3500
spec 532 20 28536
= 10 274
imp 28538 95
all 28539
imp 28540 95
+ 25282 0
= 28542 276
imp 28543 95
imp 28541 28544
imp 28545 95
imp 28546 95
all 28547
imp 28548 95
imp 28549 95
all 28550
imp 28551 95
= 10 277
imp 28553 95
all 28554
imp 28555 95
+ 282 0
= 28557 466
imp 28558 95
imp 28556 28559
imp 28560 95
imp 28561 95
all 28562
imp 28563 95
imp 28564 95
all 28565
imp 28566 95
spec 28565 0 3500
imp 354 28528
imp 28569 95
spec 28547 8 3500
mp 354 3500 3500
mp 28527 28572 3500
intro 28573
mp 28570 28571 28574
intro 28575
mp 28549 28568 28576
intro 28577
mp 28567 3500 28578
intro 28579
gen 28580
mp 28529 3500 28581
intro 28582
dne 28583
intro 28584
mp 28530 3500 3500
intro 28586
intro 28587
mp 28532 3500 28588
intro 28589
dne 28590
mp 28530 28585 28591
intro 28592
mp 17433 3500 3500
intro 28594
intro 28595
mp 28532 3500 28596
intro 28597
dne 28598
mp 17433 28593 28599
intro 28600
mp 28533 28601 3500
mp 28552 3500 28602
intro 28603
gen 28604
mp 28535 28537 28605
intro 28606
dne 28607
subst 28525 199 8 24123 28608
mp 28522 3500 28609
intro 28610
gen 28611
mp 202 28519 28612
intro 28613
dne 28614
intro 28615
gen 28616
gen 28617
mp 1234 28517 28618
intro 28619
mp 1225 28620 3631
intro 28621
= 57 454
imp 28623 95
all 28624
imp 28625 95
imp 28626 95
imp 452 28627
imp 28628 95
= 57 389
imp 28630 95
all 28631
imp 28632 95
imp 28633 95
imp 387 28634
imp 28635 95
s 1330
+ 28637 0
= 28638 472
imp 28639 95
all 28640
imp 28641 95
+ 477 1330
= 57 28643
imp 28644 95
all 28645
imp 28646 95
imp 28647 95
imp 28642 28648
imp 28649 95
imp 28636 28650
imp 465 28651
all 28652
all 28653
imp 28629 95
imp 28654 28655
imp 28656 95
imp 28657 95
imp 28629 28658
imp 28659 95
imp 28660 95
all 28661
imp 28662 95
spec 1217 57 3500
* 57 57
s 28665
= 446 28666
imp 28667 95
all 28668
imp 28669 95
* 0 28666
+ 28671 57
= 57 28672
imp 28673 95
all 28674
imp 28675 95
imp 28676 95
imp 28670 28677
imp 28678 95
* 174 57
s 28680
= 10 28681
imp 28682 95
all 28683
imp 28684 95
* 0 28681
+ 28686 8
= 57 28687
imp 28688 95
all 28689
imp 28690 95
imp 28691 95
imp 28685 28692
imp 28693 95
+ 25331 0
* 470 57
s 28696
= 28695 28697
imp 28698 95
all 28699
imp 28700 95
* 0 28697
+ 28702 1659
= 57 28703
imp 28704 95
all 28705
imp 28706 95
imp 28707 95
imp 28701 28708
imp 28709 95
imp 28694 28710
imp 465 28711
all 28712
all 28713
imp 28679 95
imp 28714 28715
imp 28716 95
imp 28717 95
imp 28679 28718
imp 28719 95
spec 28661 57 3500
= 9040 28666
spec 28668 1 3500
= 9040 0
= 0 28666
= 28666 0
= 28666 199
spec 62 57 3500
refl 28666
law 28729
subst 28727 28665 57 28728 28730
subst 28726 445 12334 19381 28731
subst 28725 28666 12334 28732 28730
+ 12334 1
add0 12334
law 28735
= 9040 2
refl 9040
law 28738
subst 28737 445 12334 19381 28739
subst 28724 28734 12334 28736 28740
subst 28724 12334 28666 28733 28741
mp 28722 28723 28742
intro 28743
mp 28670 3500 28744
* 1 28666
+ 28746 57
= 57 28747
spec 28674 1 3500
= 0 28747
= 28747 0
= 28747 20052
= 28746 0
* 1 12334
spec 55 12334 3500
= 28746 54
refl 28746
law 28757
subst 28756 28666 12334 28732 28758
subst 28753 28754 1 28755 28759
refl 28747
law 28761
subst 28752 28746 1 28760 28762
subst 28751 9360 57 9412 28763
subst 28750 28747 57 28764 28762
mp 28748 28749 28765
intro 28766
mp 28676 28745 28767
intro 28768
mp 28679 3500 28769
= 175 20
imp 28771 95
all 28772
imp 28773 95
spec 187 8 3500
= 5 20
imp 28776 95
all 28777
imp 28778 95
= 298 1
imp 28780 95
all 28781
imp 28782 95
imp 103 17457
imp 28783 28784
= 275 20
imp 28786 95
all 28787
imp 28788 95
imp 114 1524
imp 28789 28790
all 28791
spec 131 9 3500
spec 28792 1 28793
spec 28785 8 28794
mp 465 28795 3500
spec 103 8 3500
mp 28779 28796 28797
mp 28774 28775 28798
intro 28799
dne 28800
intro 28801
intro 28802
gen 28803
gen 28804
mp 28714 3500 28805
mp 28679 28806 28769
intro 28807
mp 28717 28770 28808
intro 28809
mp 28720 28721 28810
intro 28811
mp 28663 28664 28812
intro 28813
gen 28814
mp 1220 28622 28815
intro 28816
imp 598 264
all 28818
imp 1185 28819
all 28820
imp 513 264
all 28822
ind 1185
imp 1658 514
spec 516 8 3500
spec 28825 0 28826
mp 513 28827 3500
subst 2372 0 57 28828 16501
subst 264 57 0 28829 20048
intro 28830
gen 28831
mp 28823 28824 28832
= 8 10442
imp 28834 95
imp 25015 28835
imp 28836 95
imp 28837 95
all 28838
imp 28839 95
imp 3550 28840
imp 3586 587
imp 28842 95
imp 28843 95
imp 461 28844
imp 28845 95
imp 28846 95
all 28847
imp 28848 95
imp 28849 95
all 28850
imp 28851 95
= 8 22852
imp 28853 95
imp 25056 28854
imp 28855 95
imp 28856 95
all 28857
imp 28858 95
imp 28852 28859
all 28860
spec 660 20 3500
spec 28861 8 28862
spec 28841 0 28863
mp 598 28864 3500
mp 651 3500 3500
intro 28866
intro 28867
mp 653 3500 28868
intro 28869
dne 28870
subst 1264 8 650 28871 13084
spec 702 0 3500
spec 701 118 28873
imp 25015 264
spec 28875 0 3500
mp 649 3500 3500
intro 28877
intro 28878
mp 653 3500 28879
intro 28880
dne 28881
mp 649 28876 28882
mp 264 28874 28883
mp 768 28884 3500
subst 264 650 8 28872 28885
mp 695 3500 28886
intro 28887
gen 28888
mp 656 28865 28889
intro 28890
dne 28891
intro 28892
gen 28893
intro 28894
gen 28895
mp 28821 28833 28896
intro 28897
gen 28898
mp 1188 28817 28899
intro 28900
+ 603 546
= 175 28902
imp 28903 95
all 28904
imp 28905 95
imp 28906 1122
all 28907
all 28908
+ 466 274
s 28910
* 28911 8
s 28912
= 1147 28913
imp 28914 95
all 28915
imp 28916 95
* 0 28913
+ 28918 1145
= 20 28919
imp 28920 95
all 28921
imp 28922 95
imp 28923 95
imp 28917 28924
imp 28925 95
imp 28926 95
imp 28909 28927
imp 28928 95
imp 28929 95
imp 461 28930
imp 28931 95
imp 28932 95
all 28933
imp 28934 95
imp 28935 95
all 28936
imp 28937 95
imp 28852 28938
all 28939
imp 1178 28940
all 28941
+ 551 1
= 175 28943
imp 28944 95
all 28945
imp 28946 95
imp 28947 619
all 28948
all 28949
s 303
+ 28951 0
s 18573
* 28953 8
s 28954
= 28952 28955
imp 28956 95
all 28957
imp 28958 95
* 0 28955
+ 28960 303
= 20 28961
imp 28962 95
all 28963
imp 28964 95
imp 28965 95
imp 28959 28966
imp 28967 95
imp 28968 95
imp 28950 28969
imp 28970 95
imp 28971 95
imp 461 28972
imp 28973 95
imp 28974 95
all 28975
imp 28976 95
imp 28977 95
all 28978
imp 28979 95
imp 24181 28980
all 28981
ind 1178
+ 603 1
= 175 28984
imp 28985 95
all 28986
imp 28987 95
imp 28988 1122
all 28989
all 28990
+ 466 1
s 28992
* 28993 8
s 28994
= 298 28995
imp 28996 95
all 28997
imp 28998 95
* 0 28995
+ 29000 118
= 20 29001
imp 29002 95
all 29003
imp 29004 95
imp 29005 95
imp 28999 29006
imp 29007 95
imp 29008 95
imp 28991 29009
imp 29010 95
imp 29011 95
imp 461 29012
imp 29013 95
imp 29014 95
all 29015
imp 29016 95
imp 29017 95
all 29018
imp 29019 95
= 0 75
= 76 20
imp 25931 514
spec 516 118 3500
spec 29023 0 29024
mp 24181 29025 3500
subst 2372 0 57 29026 16501
spec 59 8 3500
subst 29022 57 0 29027 29028
refl 65
law 29030
subst 29021 65 8 29029 29031
imp 892 1122
all 29033
all 29034
= 1495 25952
imp 29036 95
all 29037
imp 29038 95
+ 25957 276
= 20 29040
imp 29041 95
all 29042
imp 29043 95
imp 29044 95
imp 29039 29045
imp 29046 95
imp 29047 95
imp 29035 29048
imp 29049 95
imp 29050 95
imp 461 29051
imp 29052 95
imp 29053 95
all 29054
imp 29055 95
imp 29056 95
all 29057
imp 29058 95
= 0 10400
refl 10196
law 29061
subst 29060 10196 20 10198 29062
subst 29059 20 10196 29063 3500
subst 29020 8 65 29032 29064
intro 29065
gen 29066
mp 28982 28983 29067
imp 3519 1463
all 29069
all 29070
imp 29071 3539
imp 29072 95
imp 29073 95
imp 461 29074
imp 29075 95
imp 29076 95
all 29077
imp 29078 95
imp 29079 95
all 29080
imp 29081 95
= 8 22899
imp 29083 95
imp 27384 29084
imp 29085 95
imp 29086 95
all 29087
imp 29088 95
imp 29082 29089
imp 550 24650
all 29091
all 29092
imp 29093 587
imp 29094 95
imp 29095 95
imp 461 29096
imp 29097 95
imp 29098 95
all 29099
imp 29100 95
imp 29101 95
all 29102
imp 29103 95
= 8 23516
imp 29105 95
imp 24885 29106
imp 29107 95
imp 29108 95
all 29109
imp 29110 95
imp 29104 29111
all 29112
spec 660 133 3500
spec 29113 8 29114
spec 29090 0 29115
mp 28852 29116 3500
+ 1026 3515
= 175 29118
imp 29119 95
all 29120
imp 29121 95
imp 29122 1463
all 29123
all 29124
+ 551 277
s 29126
* 29127 8
s 29128
= 25270 29129
imp 29130 95
all 29131
imp 29132 95
* 0 29129
+ 29134 22440
= 20 29135
imp 29136 95
all 29137
imp 29138 95
imp 29139 95
imp 29133 29140
imp 29141 95
imp 29142 95
imp 29125 29143
imp 29144 95
imp 29145 95
imp 461 29146
imp 29147 95
imp 29148 95
all 29149
imp 29150 95
imp 29151 95
all 29152
imp 29153 95
+ 1447 2048
= 175 29155
imp 29156 95
all 29157
imp 29158 95
imp 29159 24650
all 29160
all 29161
s 28902
* 29163 8
s 29164
= 298 29165
imp 29166 95
all 29167
imp 29168 95
* 0 29165
+ 29170 118
= 20 29171
imp 29172 95
all 29173
imp 29174 95
imp 29175 95
imp 29169 29176
imp 29177 95
imp 29178 95
imp 29162 29179
imp 29180 95
imp 29181 95
imp 461 29182
imp 29183 95
imp 29184 95
all 29185
imp 29186 95
imp 29187 95
all 29188
imp 29189 95
* 704 276
* 313 466
= 29192 0
* 118 22852
* 133 467
= 29195 1938
subst 1264 8 22852 3500 13084
refl 29194
law 29198
subst 29196 22852 8 29197 29199
* 0 1076
= 0 29195
= 29195 0
* 650 276
* 1330 0
* 8 1938
= 29205 29206
spec 91 118 23691
spec 29207 276 29208
= 29192 22899
spec 10443 0 10444
refl 29191
law 29212
subst 29210 704 650 29211 29213
= 0 29192
all 23704
spec 92 118 3500
spec 29216 0 29217
spec 23252 276 29218
subst 29215 29191 29194 29219 29213
subst 29203 29191 29204 29214 29220
subst 29203 29204 29201 29209 29221
subst 29202 29194 29201 29222 29199
subst 29193 29204 29201 29209 29214
subst 29193 29201 29194 29223 29224
subst 29193 29194 154 29200 29225
imp 892 24650
all 29227
all 29228
* 2958 1026
s 29230
+ 29231 0
= 29232 25952
imp 29233 95
all 29234
imp 29235 95
+ 25957 29230
= 20 29237
imp 29238 95
all 29239
imp 29240 95
imp 29241 95
imp 29236 29242
imp 29243 95
imp 29244 95
imp 29229 29245
imp 29246 95
imp 29247 95
imp 461 29248
imp 29249 95
imp 29250 95
all 29251
imp 29252 95
imp 29253 95
all 29254
imp 29255 95
+ 133 174
= 26713 0
+ 20 133
+ 57 29259
+ 276 297
= 0 29261
= 29261 0
+ 133 9931
+ 276 9175
= 29265 0
+ 57 139
+ 57 26712
= 29268 234
spec 23496 20 23497
refl 29267
law 29271
subst 29269 139 29259 29270 29272
+ 276 234
+ 57 1439
= 29274 29275
spec 23592 57 23593
spec 29276 20 29277
subst 29266 29267 29260 29273 29278
= 29261 1439
spec 26641 57 26642
= 0 17719
= 17719 0
= 17727 199
refl 22882
law 29285
subst 29284 10196 20 10198 29286
addS 20 1
law 29288
subst 29283 22882 174 29287 29289
refl 22878
law 29291
subst 29282 22878 174 29290 29292
subst 9466 22878 9931 29281 29293
refl 29257
law 29295
subst 29280 174 9931 29294 29296
subst 29263 29264 29260 29279 29297
subst 29262 29257 29260 29298 29296
+ 29259 57
+ 118 276
+ 29301 57
= 29302 0
+ 20 10127
+ 118 234
+ 57 119
= 29305 29306
+ 133 11
+ 8 134
= 29308 29309
all 29310
spec 37 20 3500
spec 29311 57 29312
spec 29307 133 29313
+ 20 17724
+ 276 57
+ 118 29316
= 29317 119
spec 23496 57 23497
refl 29315
law 29320
subst 29318 17724 10127 29319 29321
+ 29301 0
+ 118 1439
= 29323 29324
+ 11217 0
= 29326 29308
all 29327
spec 26 20 3500
spec 29328 133 29329
spec 29325 57 29330
subst 29303 29315 29304 29322 29331
subst 29303 29304 29260 29314 29332
s 29259
= 0 29302
+ 29259 1
s 29336
+ 29301 1
s 29338
= 29339 199
add0 29259
law 29341
refl 29337
law 29343
subst 29340 29336 29259 29342 29344
addS 29259 1
law 29346
subst 29303 29337 29334 29345 29347
refl 29300
law 29349
subst 29335 29300 29334 29348 29350
= 26713 199
refl 1573
law 29353
subst 29352 139 29259 29270 29354
subst 29258 29334 29300 29351 29355
subst 29258 29300 29260 29333 29356
subst 29258 29260 29257 29299 29357
+ 1026 551
= 175 29359
imp 29360 95
all 29361
imp 29362 95
imp 29363 1463
all 29364
all 29365
+ 551 276
s 29367
* 29368 8
s 29369
= 27751 29370
imp 29371 95
all 29372
imp 29373 95
* 0 29370
+ 29375 8057
= 20 29376
imp 29377 95
all 29378
imp 29379 95
imp 29380 95
imp 29374 29381
imp 29382 95
imp 29383 95
imp 29366 29384
imp 29385 95
imp 29386 95
imp 461 29387
imp 29388 95
imp 29389 95
all 29390
imp 29391 95
imp 29392 95
all 29393
imp 29394 95
+ 1447 603
= 175 29396
imp 29397 95
all 29398
imp 29399 95
imp 29400 24650
all 29401
all 29402
s 1137
* 29404 8
s 29405
= 298 29406
imp 29407 95
all 29408
imp 29409 95
* 0 29406
+ 29411 118
= 20 29412
imp 29413 95
all 29414
imp 29415 95
imp 29416 95
imp 29410 29417
imp 29418 95
imp 29419 95
imp 29403 29420
imp 29421 95
imp 29422 95
imp 461 29423
imp 29424 95
imp 29425 95
all 29426
imp 29427 95
imp 29428 95
all 29429
imp 29430 95
s 29396
= 175 29432
imp 29433 95
all 29434
imp 29435 95
imp 29436 24650
all 29437
all 29438
s 29404
* 29440 8
s 29441
= 27488 29442
imp 29443 95
all 29444
imp 29445 95
* 0 29442
+ 29447 27486
= 20 29448
imp 29449 95
all 29450
imp 29451 95
imp 29452 95
imp 29446 29453
imp 29454 95
imp 29455 95
imp 29439 29456
imp 29457 95
imp 29458 95
imp 461 29459
imp 29460 95
imp 29461 95
all 29462
imp 29463 95
imp 29464 95
all 29465
imp 29466 95
imp 29431 29467
spec 27545 139 27546
spec 29468 704 29469
= 27888 29406
imp 29471 95
all 29472
imp 29473 95
+ 29411 2803
= 20 29475
imp 29476 95
all 29477
imp 29478 95
imp 29479 95
imp 29474 29480
imp 29481 95
imp 29482 95
imp 29403 29483
imp 29484 95
imp 29485 95
imp 461 29486
imp 29487 95
imp 29488 95
all 29489
imp 29490 95
imp 29491 95
all 29492
imp 29493 95
imp 27384 29494
spec 29495 0 3500
mp 25056 29496 3500
mp 29395 29470 29497
subst 29256 1573 29257 29358 29498
subst 29190 29191 154 29226 29499
intro 29500
mp 28853 3500 3500
intro 29502
intro 29503
mp 28855 3500 29504
intro 29505
dne 29506
mp 28853 29501 29507
intro 29508
mp 25056 3500 3500
intro 29510
intro 29511
mp 28855 3500 29512
intro 29513
dne 29514
mp 25056 29509 29515
intro 29516
mp 28856 29517 3500
mp 29154 3500 29518
intro 29519
gen 29520
mp 28858 29117 29521
intro 29522
dne 29523
intro 29524
gen 29525
intro 29526
gen 29527
mp 28942 29068 29528
intro 29529
gen 29530
gen 29531
gen 29532
mp 1183 28901 29533
intro 29534
* 133 466
s 29536
+ 29537 0
= 29538 3525
imp 29539 95
all 29540
imp 29541 95
+ 3530 29536
= 20 29543
imp 29544 95
all 29545
imp 29546 95
imp 29547 95
imp 29542 29548
imp 29549 95
imp 29550 95
imp 3522 29551
imp 29552 95
imp 29553 95
imp 461 29554
imp 29555 95
imp 29556 95
all 29557
imp 29558 95
imp 29559 95
all 29560
imp 29561 95
imp 19428 1122
all 29563
all 29564
* 276 551
s 29566
+ 29567 0
= 29568 19436
imp 29569 95
all 29570
imp 29571 95
+ 19441 29566
= 20 29573
imp 29574 95
all 29575
imp 29576 95
imp 29577 95
imp 29572 29578
imp 29579 95
imp 29580 95
imp 29565 29581
imp 29582 95
imp 29583 95
imp 461 29584
imp 29585 95
imp 29586 95
all 29587
imp 29588 95
imp 29589 95
all 29590
imp 29591 95
= 10 785
imp 29593 95
all 29594
imp 29595 95
* 0 785
+ 29597 8
= 466 29598
imp 29599 95
all 29600
imp 29601 95
imp 29602 95
imp 29596 29603
imp 29604 95
imp 29605 396
imp 19428 29606
all 29607
all 29608
imp 29609 95
imp 29580 29610
imp 29611 95
imp 29612 95
all 29613
imp 29614 95
imp 29615 95
all 29616
imp 907 396
imp 19511 29618
all 29619
all 29620
imp 29621 95
imp 19530 29622
imp 29623 95
imp 29624 95
all 29625
imp 29626 95
imp 29627 95
all 29628
imp 29629 95
= 1026 995
imp 29631 95
all 29632
imp 29633 95
imp 29634 95
imp 993 29635
imp 29636 95
imp 29637 396
imp 987 29638
all 29639
all 29640
imp 29641 95
imp 983 29642
imp 29643 95
imp 29644 95
all 29645
imp 29646 95
imp 29647 95
all 29648
imp 29649 95
all 29650
all 29651
spec 1018 8 3500
spec 29652 0 29653
spec 1016 297 29654
spec 29630 23223 29655
imp 19511 1463
all 29657
all 29658
* 466 603
s 29660
+ 29661 0
= 29662 19517
imp 29663 95
all 29664
imp 29665 95
+ 19522 29660
= 20 29667
imp 29668 95
all 29669
imp 29670 95
imp 29671 95
imp 29666 29672
imp 29673 95
imp 29674 95
imp 29659 29675
imp 29676 95
imp 29677 95
imp 461 29678
imp 29679 95
imp 29680 95
all 29681
imp 29682 95
imp 29683 95
all 29684
imp 29685 95
imp 27392 24650
all 29687
all 29688
* 551 1026
s 29690
+ 29691 0
= 29692 27398
imp 29693 95
all 29694
imp 29695 95
+ 27403 29690
= 20 29697
imp 29698 95
all 29699
imp 29700 95
imp 29701 95
imp 29696 29702
imp 29703 95
imp 29704 95
imp 29689 29705
imp 29706 95
imp 29707 95
imp 461 29708
imp 29709 95
imp 29710 95
all 29711
imp 29712 95
imp 29713 95
all 29714
imp 29715 95
= 118 454
imp 29717 95
all 29718
imp 29719 95
imp 29720 95
imp 452 29721
imp 29722 95
= 276 389
imp 29724 95
all 29725
imp 29726 95
imp 29727 95
imp 387 29728
imp 29729 95
= 276 1455
imp 29731 95
all 29732
imp 29733 95
imp 29734 95
imp 1454 29735
imp 29736 95
imp 29730 29737
imp 19511 29738
all 29739
all 29740
= 118 29667
imp 29742 95
all 29743
imp 29744 95
imp 29745 95
imp 29666 29746
imp 29747 95
imp 29748 95
imp 29741 29749
imp 29750 95
imp 29751 95
imp 29723 29752
imp 29753 95
imp 29754 95
all 29755
imp 29756 95
spec 29714 8 3500
spec 29755 0 3500
= 446 17710
imp 29760 95
all 29761
imp 29762 95
* 0 17710
+ 29764 57
= 133 29765
imp 29766 95
all 29767
imp 29768 95
imp 29769 95
imp 29763 29770
imp 29771 95
= 234 546
imp 29773 95
all 29774
imp 29775 95
= 234 3515
imp 29777 95
all 29778
imp 29779 95
= 10 17688
imp 29781 95
all 29782
imp 29783 95
* 0 17688
+ 29785 8
= 276 29786
imp 29787 95
all 29788
imp 29789 95
imp 29790 95
imp 29784 29791
imp 29792 95
= 10 17788
imp 29794 95
all 29795
imp 29796 95
* 0 17788
+ 29798 8
= 118 29799
imp 29800 95
all 29801
imp 29802 95
imp 29803 95
imp 29797 29804
imp 29805 95
imp 29793 29806
imp 29780 29807
spec 29608 1 3500
spec 29808 57 29809
spec 521 276 3500
mp 29776 29810 29811
mp 29772 29812 3500
mp 461 3500 29813
imp 2817 95
* 470 276
s 29816
= 1109 29817
imp 29818 95
all 29819
imp 29820 95
* 0 29817
+ 29822 1107
= 466 29823
imp 29824 95
all 29825
imp 29826 95
imp 29827 95
imp 29821 29828
imp 29829 95
+ 470 0
= 29831 2048
imp 29832 95
all 29833
imp 29834 95
= 1779 2111
imp 29836 95
all 29837
imp 29838 95
* 1778 466
s 29840
= 10 29841
imp 29842 95
all 29843
imp 29844 95
* 0 29841
+ 29846 8
= 551 29847
imp 29848 95
all 29849
imp 29850 95
imp 29851 95
imp 29845 29852
imp 29853 95
* 1778 133
s 29855
= 10 29856
imp 29857 95
all 29858
imp 29859 95
* 0 29856
+ 29861 8
= 276 29862
imp 29863 95
all 29864
imp 29865 95
imp 29866 95
imp 29860 29867
imp 29868 95
imp 29854 29869
imp 29839 29870
* 0 603
imp 1002 29605
imp 27392 29873
all 29874
spec 29875 9 3500
spec 29871 29872 29876
= 1779 9
imp 29878 95
all 29879
imp 29880 95
imp 17457 29881
spec 181 9 3500
spec 29882 551 29883
mp 1369 29884 3500
mp 29835 29877 29885
* 297 466
s 29887
= 10 29888
imp 29889 95
all 29890
imp 29891 95
* 0 29888
+ 29893 8
= 551 29894
imp 29895 95
all 29896
imp 29897 95
imp 29898 95
imp 29892 29899
imp 29900 95
= 1450 29841
imp 29902 95
all 29903
imp 29904 95
+ 29846 1448
= 551 29906
imp 29907 95
all 29908
imp 29909 95
imp 29910 95
imp 29905 29911
imp 29912 95
imp 29901 29913
imp 27048 29914
* 470 551
s 29916
= 24637 29917
imp 29918 95
all 29919
imp 29920 95
* 0 29917
+ 29922 24635
= 603 29923
imp 29924 95
all 29925
imp 29926 95
imp 29927 95
imp 29921 29928
imp 29929 95
imp 1002 29930
imp 8026 29931
all 29932
spec 29933 8 3500
spec 29915 0 29934
mp 1369 29935 3500
all 29875
imp 27443 1036
all 29938
all 29939
= 298 2111
imp 29941 95
all 29942
imp 29943 95
imp 437 29901
imp 29944 29945
imp 29940 29946
= 175 8199
imp 29948 95
all 29949
imp 29950 95
* 174 1026
s 29952
= 10 29953
imp 29954 95
all 29955
imp 29956 95
* 0 29953
+ 29958 8
= 1447 29959
imp 29960 95
all 29961
imp 29962 95
imp 29963 95
imp 29957 29964
imp 29965 95
imp 29966 1002
imp 29951 29967
all 29968
all 29969
imp 29605 1002
imp 27392 29971
imp 29970 29972
all 29973
* 174 1447
s 29975
= 10 29976
imp 29977 95
all 29978
imp 29979 95
* 0 29976
+ 29981 8
= 2102 29982
imp 29983 95
all 29984
imp 29985 95
imp 29986 95
imp 29980 29987
imp 29988 95
imp 29989 1035
imp 892 29990
all 29991
all 29992
imp 907 1035
imp 1043 29994
imp 29993 29995
all 29996
all 29997
* 174 2102
s 29999
= 10 30000
imp 30001 95
all 30002
imp 30003 95
* 0 30000
+ 30005 8
= 2024 30006
imp 30007 95
all 30008
imp 30009 95
imp 30010 95
imp 30004 30011
imp 30012 95
= 1447 900
imp 30014 95
all 30015
imp 30016 95
imp 30017 95
imp 898 30018
imp 30019 95
imp 30013 30020
imp 892 30021
all 30022
all 30023
= 603 948
imp 30025 95
all 30026
imp 30027 95
imp 30028 95
imp 946 30029
imp 30030 95
imp 30031 29966
imp 1043 30032
imp 30024 30033
all 30034
all 30035
all 30036
* 174 2024
s 30038
= 10 30039
imp 30040 95
all 30041
imp 30042 95
* 0 30039
+ 30044 8
= 2272 30045
imp 30046 95
all 30047
imp 30048 95
imp 30049 95
imp 30043 30050
imp 30051 95
imp 30052 907
imp 892 30053
all 30054
all 30055
imp 1050 29989
imp 1043 30057
imp 30056 30058
all 30059
all 30060
all 30061
all 30062
= 3009 1028
imp 30064 95
all 30065
imp 30066 95
imp 30067 95
imp 1025 30068
imp 30069 95
imp 30070 907
imp 892 30071
all 30072
all 30073
= 2024 900
imp 30075 95
all 30076
imp 30077 95
imp 30078 95
imp 898 30079
imp 30080 95
imp 1050 30081
imp 1043 30082
imp 30074 30083
all 30084
all 30085
all 30086
all 30087
all 30088
spec 1059 276 3500
spec 30089 133 30090
spec 30063 118 30091
spec 30037 20 30092
spec 29998 3515 30093
spec 29974 8 30094
spec 29947 0 30095
mp 29937 30096 3500
mp 19428 30097 3500
mp 396 30098 3500
mp 29605 29936 30099
mp 29830 29886 30100
intro 30101
= 28 603
imp 30103 95
all 30104
imp 30105 95
imp 321 17457
imp 127 30107
spec 216 8 3500
spec 30108 551 30109
spec 15138 551 15139
mp 19428 30111 3500
mp 30106 30110 30112
mp 29815 30113 3500
mp 1369 30102 30114
mp 1121 3500 30115
intro 30116
* 20 1447
s 30118
+ 30119 0
* 24279 133
s 30121
= 30120 30122
imp 30123 95
all 30124
imp 30125 95
* 0 30122
+ 30127 30118
= 276 30128
imp 30129 95
all 30130
imp 30131 95
imp 30132 95
imp 30126 30133
imp 30134 95
subst 1264 8 551 3500 13084
* 27447 133
s 30137
= 1450 30138
imp 30139 95
all 30140
imp 30141 95
* 0 30138
+ 30143 1448
= 276 30144
imp 30145 95
all 30146
imp 30147 95
imp 30148 95
imp 30142 30149
imp 30150 95
* 2048 118
s 30152
= 10 30153
imp 30154 95
all 30155
imp 30156 95
* 0 30153
+ 30158 8
= 133 30159
imp 30160 95
all 30161
imp 30162 95
imp 30163 95
imp 30157 30164
imp 30165 95
= 4424 30153
imp 30167 95
all 30168
imp 30169 95
+ 30158 551
= 133 30171
imp 30172 95
all 30173
imp 30174 95
imp 30175 95
imp 30170 30176
imp 30177 95
* 2111 133
s 30179
= 2049 30180
imp 30181 95
all 30182
imp 30183 95
* 0 30180
+ 30185 603
= 276 30186
imp 30187 95
all 30188
imp 30189 95
imp 30190 95
imp 30184 30191
imp 30192 95
= 10 30180
imp 30194 95
all 30195
imp 30196 95
+ 30185 8
= 276 30198
imp 30199 95
all 30200
imp 30201 95
imp 30202 95
imp 30197 30203
imp 30204 95
imp 30205 16350
imp 30193 30206
* 2050 276
s 30208
= 175 30209
imp 30210 95
all 30211
imp 30212 95
* 0 30209
+ 30214 20
= 466 30215
imp 30216 95
all 30217
imp 30218 95
imp 30219 95
imp 30213 30220
imp 30221 95
= 10 30209
imp 30223 95
all 30224
imp 30225 95
+ 30214 8
= 466 30227
imp 30228 95
all 30229
imp 30230 95
imp 30231 95
imp 30226 30232
imp 30233 95
imp 30234 110
imp 30222 30235
all 30236
= 175 29888
imp 30238 95
all 30239
imp 30240 95
+ 29893 20
= 551 30242
imp 30243 95
all 30244
imp 30245 95
imp 30246 95
imp 30241 30247
imp 30248 95
imp 29901 110
imp 30249 30250
all 30251
all 30252
= 603 418
imp 30254 95
all 30255
imp 30256 95
imp 30257 95
imp 416 30258
imp 30259 95
= 603 430
imp 30261 95
all 30262
imp 30263 95
imp 30264 95
imp 429 30265
imp 30266 95
imp 30267 110
imp 30260 30268
all 30269
all 30270
all 30271
spec 443 118 3500
spec 30272 20 30273
spec 30253 551 30274
spec 30237 466 30275
spec 30207 0 30276
* 2048 276
s 30278
= 4424 30279
imp 30280 95
all 30281
imp 30282 95
* 0 30279
+ 30284 551
= 466 30285
imp 30286 95
all 30287
imp 30288 95
imp 30289 95
imp 30283 30290
imp 30291 95
= 2049 2048
imp 30293 95
all 30294
imp 30295 95
= 2896 2111
imp 30297 95
all 30298
imp 30299 95
* 2111 466
s 30301
= 10 30302
imp 30303 95
all 30304
imp 30305 95
* 0 30302
+ 30307 8
= 551 30308
imp 30309 95
all 30310
imp 30311 95
imp 30312 95
imp 30306 30313
imp 30314 95
imp 30315 30205
imp 30300 30316
spec 29875 551 3500
spec 30317 466 30318
spec 98 3515 3500
mp 30296 30319 30320
mp 30292 30321 3500
mp 30178 30277 30322
= 175 825
imp 30324 95
all 30325
imp 30326 95
* 0 825
+ 30328 20
= 276 30329
imp 30330 95
all 30331
imp 30332 95
imp 30333 95
imp 30327 30334
imp 30335 95
subst 30336 8 551 3500 3500
mp 30166 30323 30337
subst 30151 466 0 30338 3500
subst 30135 551 8 30136 30339
mp 1121 3500 30340
intro 30341
mp 29815 30117 30342
intro 30343
dne 30344
intro 30345
intro 30346
gen 30347
gen 30348
mp 29565 3500 30349
mp 29580 30350 3500
intro 30351
mp 29583 29814 30352
intro 30353
mp 29586 29759 30354
intro 30355
mp 29757 29758 30356
intro 30357
intro 30358
mp 29609 3500 3500
intro 30360
intro 30361
mp 29611 3500 30362
intro 30363
dne 30364
mp 29609 30359 30365
intro 30366
mp 29580 3500 3500
intro 30368
intro 30369
mp 29611 3500 30370
intro 30371
dne 30372
mp 29580 30367 30373
intro 30374
mp 29612 30375 3500
mp 29716 3500 30376
intro 30377
gen 30378
mp 29614 3500 30379
intro 30380
dne 30381
mp 29686 3500 30382
intro 30383
gen 30384
mp 29617 29656 30385
intro 30386
dne 30387
intro 30388
mp 983 3500 3500
intro 30390
intro 30391
mp 1065 3500 30392
intro 30393
dne 30394
mp 983 30389 30395
intro 30396
mp 1063 3500 3500
intro 30398
intro 30399
mp 1065 3500 30400
intro 30401
dne 30402
mp 1063 30397 30403
intro 30404
mp 1066 3500 3500
intro 30406
intro 30407
mp 1068 3500 30408
intro 30409
dne 30410
mp 1066 30405 30411
intro 30412
mp 461 3500 3500
intro 30414
intro 30415
mp 1068 3500 30416
intro 30417
dne 30418
mp 461 30413 30419
intro 30420
mp 1069 30421 3500
mp 29592 3500 30422
intro 30423
gen 30424
mp 1071 3500 30425
intro 30426
dne 30427
mp 29562 3500 30428
intro 30429
gen 30430
mp 1074 3500 30431
intro 30432
dne 30433
intro 30434
gen 30435
gen 30436
gen 30437
mp 1106 29535 30438
intro 30439
* 297 551
s 30441
= 10 30442
imp 30443 95
all 30444
imp 30445 95
* 0 30442
+ 30447 8
= 603 30448
imp 30449 95
all 30450
imp 30451 95
imp 30452 95
imp 30446 30453
imp 30454 95
imp 30455 95
all 30456
imp 1035 95
all 30458
imp 30459 95
= 1447 389
imp 30461 95
all 30462
imp 30463 95
imp 30464 95
imp 387 30465
imp 30466 95
imp 30467 95
all 30468
imp 30469 95
all 30470
spec 544 466 3500
spec 30471 276 30472
spec 30460 8 30473
= 175 30442
imp 30475 95
all 30476
imp 30477 95
+ 30447 20
= 603 30479
imp 30480 95
all 30481
imp 30482 95
imp 30483 95
imp 30478 30484
imp 30485 95
* 274 603
s 30487
= 10 30488
imp 30489 95
all 30490
imp 30491 95
* 0 30488
+ 30493 8
= 1026 30494
imp 30495 95
all 30496
imp 30497 95
imp 30498 95
imp 30492 30499
imp 30500 95
= 175 788
imp 30502 95
all 30503
imp 30504 95
* 0 788
+ 30506 20
= 466 30507
imp 30508 95
all 30509
imp 30510 95
imp 30511 95
imp 30505 30512
imp 30513 95
= 10 788
imp 30515 95
all 30516
imp 30517 95
+ 30506 8
= 466 30519
imp 30520 95
all 30521
imp 30522 95
imp 30523 95
imp 30518 30524
imp 30525 95
* 274 466
s 30527
= 175 30528
imp 30529 95
all 30530
imp 30531 95
* 0 30528
+ 30533 20
= 551 30534
imp 30535 95
all 30536
imp 30537 95
imp 30538 95
imp 30532 30539
imp 30540 95
= 10 30528
imp 30542 95
all 30543
imp 30544 95
+ 30533 8
= 551 30546
imp 30547 95
all 30548
imp 30549 95
imp 30550 95
imp 30545 30551
imp 30552 95
imp 30553 110
imp 30541 30554
* 277 551
s 30556
= 175 30557
imp 30558 95
all 30559
imp 30560 95
* 0 30557
+ 30562 20
= 603 30563
imp 30564 95
all 30565
imp 30566 95
imp 30567 95
imp 30561 30568
imp 30569 95
= 10 30557
imp 30571 95
all 30572
imp 30573 95
+ 30562 8
= 603 30575
imp 30576 95
all 30577
imp 30578 95
imp 30579 95
imp 30574 30580
imp 30581 95
imp 30582 110
imp 30570 30583
all 30584
* 297 603
s 30586
= 175 30587
imp 30588 95
all 30589
imp 30590 95
* 0 30587
+ 30592 20
= 1026 30593
imp 30594 95
all 30595
imp 30596 95
imp 30597 95
imp 30591 30598
imp 30599 95
= 10 30587
imp 30601 95
all 30602
imp 30603 95
+ 30592 8
= 1026 30605
imp 30606 95
all 30607
imp 30608 95
imp 30609 95
imp 30604 30610
imp 30611 95
imp 30612 110
imp 30600 30613
all 30614
all 30615
= 1447 418
imp 30617 95
all 30618
imp 30619 95
imp 30620 95
imp 416 30621
imp 30622 95
= 1447 430
imp 30624 95
all 30625
imp 30626 95
imp 30627 95
imp 429 30628
imp 30629 95
imp 30630 110
imp 30623 30631
all 30632
all 30633
all 30634
spec 443 276 3500
spec 30635 133 30636
spec 30616 20 30637
spec 30585 0 30638
spec 30555 8 30639
imp 30501 30553
imp 12935 30641
imp 987 29967
all 30643
spec 30644 20 3500
spec 30642 0 30645
mp 12925 30646 3500
mp 30455 30647 3500
mp 30526 30640 30648
mp 30514 30649 3500
subst 30501 0 8 30650 3500
mp 30486 3500 30651
intro 30652
gen 30653
mp 30457 30474 30654
intro 30655
dne 30656
intro 30657
intro 30658
intro 30659
gen 30660
gen 30661
gen 30662
gen 30663
gen 30664
gen 30665
gen 30666
mp 1060 30440 30667
intro 30668
imp 772 734
imp 264 30670
all 30671
+ 11114 0
= 30673 8
imp 30674 95
all 30675
imp 30676 95
imp 30677 95
imp 30672 30678
imp 30679 95
imp 30680 95
imp 264 30681
imp 30682 95
imp 30683 95
all 30684
+ 466 118
+ 30686 0
= 30687 8
imp 30688 95
all 30689
imp 30690 95
imp 30691 95
imp 737 30692
imp 30693 95
imp 30694 95
imp 264 30695
imp 30696 95
imp 30697 95
all 30698
imp 30699 95
spec 747 119 3500
spec 30700 8 30701
imp 1035 396
imp 602 30703
all 30704
all 30705
imp 30706 95
imp 673 30707
imp 30708 95
imp 30709 95
all 30710
imp 30711 95
imp 30712 95
all 30713
imp 30714 95
imp 1002 955
imp 987 30716
all 30717
all 30718
imp 30719 95
all 30720
imp 1494 734
imp 264 30722
all 30723
imp 1035 955
imp 602 30725
all 30726
all 30727
imp 30728 95
all 30729
imp 30730 95
imp 4216 30731
imp 30724 30732
imp 264 30733
imp 29966 955
imp 892 30735
all 30736
all 30737
imp 30738 95
all 30739
imp 30740 95
imp 17193 30741
imp 737 30742
imp 264 30743
all 30744
= 2102 900
imp 30746 95
all 30747
imp 30748 95
imp 30749 95
imp 898 30750
imp 30751 95
imp 30752 955
imp 892 30753
all 30754
all 30755
imp 30756 95
all 30757
imp 30758 95
imp 17294 30759
imp 737 30760
imp 264 30761
all 30762
all 30763
spec 968 133 3500
spec 30764 118 30765
spec 30745 20 30766
spec 30734 0 30767
mp 264 30768 3500
mp 30672 30769 3500
= 1439 11114
imp 30771 95
all 30772
imp 30773 95
= 2605 30686
imp 30775 95
all 30776
imp 30777 95
imp 30691 4216
imp 30778 30779
= 2600 20
imp 30781 95
all 30782
imp 30783 95
imp 114 17193
imp 30784 30785
all 30786
spec 131 133 3500
spec 30787 11217 30788
spec 30780 0 30789
= 11217 11217
spec 30772 8 3500
refl 11217
law 30793
mp 30791 30792 30794
intro 30795
mp 30774 30790 30796
mp 30677 30797 3500
mp 4256 30770 30798
imp 29966 396
imp 1369 30800
all 30801
all 30802
imp 30803 95
imp 2228 30804
imp 30805 95
imp 30806 95
all 30807
imp 30808 95
imp 30809 95
all 30810
imp 30811 95
s 25253
= 275 30813
imp 30814 95
all 30815
imp 30816 95
* 0 30813
+ 30818 133
= 8 30819
imp 30820 95
all 30821
imp 30822 95
imp 30823 95
imp 30817 30824
imp 30825 95
= 133 29598
imp 30827 95
all 30828
imp 30829 95
imp 30830 95
imp 29596 30831
imp 30832 95
= 118 29598
imp 30834 95
all 30835
imp 30836 95
imp 30837 95
imp 29596 30838
imp 30839 95
imp 30833 30840
imp 602 30841
all 30842
all 30843
imp 30844 95
imp 30826 30845
imp 30846 95
imp 30847 95
all 30848
imp 1494 820
imp 264 30850
all 30851
imp 17131 878
imp 264 30853
all 30854
* 546 133
s 30856
= 175 30857
imp 30858 95
all 30859
imp 30860 95
* 0 30857
+ 30862 20
= 8 30863
imp 30864 95
all 30865
imp 30866 95
imp 30867 95
imp 30861 30868
imp 30869 95
= 276 900
imp 30871 95
all 30872
imp 30873 95
imp 30874 95
imp 898 30875
imp 30876 95
imp 30877 914
imp 1369 30878
all 30879
all 30880
imp 30881 95
imp 30870 30882
imp 30883 95
imp 30884 95
all 30885
imp 30886 95
imp 730 30887
imp 30855 30888
imp 238 30889
imp 730 776
imp 264 30891
all 30892
= 8 30507
imp 30894 95
all 30895
imp 30896 95
imp 30897 95
imp 30505 30898
imp 30899 95
= 466 995
imp 30901 95
all 30902
imp 30903 95
imp 30904 95
imp 993 30905
imp 30906 95
= 118 995
imp 30908 95
all 30909
imp 30910 95
imp 30911 95
imp 993 30912
imp 30913 95
imp 30907 30914
imp 892 30915
all 30916
all 30917
imp 30918 95
imp 30900 30919
imp 30920 95
imp 30921 95
all 30922
imp 30923 95
imp 772 30924
imp 30893 30925
imp 768 30926
all 30927
spec 930 0 3500
spec 929 8 30929
spec 30928 118 30930
spec 30890 20 30931
mp 695 30932 3500
mp 30852 30933 3500
= 30687 20
imp 30935 95
all 30936
imp 30937 95
= 119 30686
imp 30939 95
all 30940
imp 30941 95
+ 551 133
= 134 30943
imp 30944 95
all 30945
imp 30946 95
+ 30943 0
= 30948 8
imp 30949 95
all 30950
imp 30951 95
imp 30952 940
imp 30947 30953
spec 19889 11114 19890
spec 30954 8 30955
+ 20 276
= 30957 11114
spec 30940 276 3500
spec 26641 276 26642
mp 30958 30959 30960
intro 30961
mp 30942 30956 30962
mp 30938 30963 3500
mp 123 30934 30964
imp 29989 396
imp 18724 30966
all 30967
all 30968
imp 30969 95
imp 19135 30970
imp 30971 95
imp 30972 95
all 30973
imp 30974 95
imp 30975 95
all 30976
imp 30977 95
spec 30976 0 3500
imp 1035 30840
imp 602 30980
all 30981
all 30982
imp 30983 95
imp 30826 30984
imp 30985 95
spec 30807 20 3500
mp 30826 3500 3500
= 276 29894
imp 30989 95
all 30990
imp 30991 95
imp 30992 95
imp 29892 30993
imp 30994 95
= 133 29894
imp 30996 95
all 30997
imp 30998 95
imp 30999 95
imp 29892 31000
imp 31001 95
imp 30995 31002
imp 27029 31003
= 276 995
imp 31005 95
all 31006
imp 31007 95
imp 31008 95
imp 993 31009
imp 31010 95
imp 30907 31011
imp 18724 31012
all 31013
spec 31014 8 3500
spec 31004 0 31015
mp 602 31016 3500
* 297 1026
s 31018
= 10 31019
imp 31020 95
all 31021
imp 31022 95
* 0 31019
+ 31024 8
= 1447 31025
imp 31026 95
all 31027
imp 31028 95
imp 31029 95
imp 31023 31030
imp 31031 95
imp 31032 30995
imp 27029 31033
imp 29989 30907
imp 18724 31035
all 31036
spec 31037 8 3500
spec 31034 0 31038
mp 602 31039 3500
mp 1035 31040 3500
mp 30833 31017 31041
intro 31042
intro 31043
gen 31044
gen 31045
mp 30983 30988 31046
intro 31047
mp 30986 30987 31048
intro 31049
mp 30809 30979 31050
intro 31051
intro 31052
mp 30844 3500 3500
intro 31054
intro 31055
mp 30846 3500 31056
intro 31057
dne 31058
mp 30844 31053 31059
intro 31060
intro 30988
intro 31062
mp 30846 3500 31063
intro 31064
dne 31065
mp 30826 31061 31066
intro 31067
mp 30847 31068 3500
mp 30978 3500 31069
intro 31070
gen 31071
mp 30849 30965 31072
intro 31073
dne 31074
mp 30812 3500 31075
intro 31076
gen 31077
mp 30721 30799 31078
intro 31079
dne 31080
intro 31081
mp 30677 3500 3500
intro 31083
intro 31084
mp 30679 3500 31085
intro 31086
dne 31087
mp 30677 31082 31088
intro 31089
mp 30672 3500 3500
intro 31091
intro 31092
mp 30679 3500 31093
intro 31094
dne 31095
mp 30672 31090 31096
intro 31097
mp 30680 3500 3500
intro 31099
intro 31100
mp 30682 3500 31101
intro 31102
dne 31103
mp 30680 31098 31104
intro 31105
intro 25633
intro 31107
mp 30682 3500 31108
intro 31109
dne 31110
mp 264 31106 31111
intro 31112
mp 30683 31113 3500
mp 30715 3500 31114
intro 31115
gen 31116
mp 30685 30702 31117
intro 31118
dne 31119
gen 31120
gen 31121
gen 31122
gen 31123
mp 1019 30669 31124
intro 31125
imp 1002 30840
imp 3444 31127
all 31128
all 31129
imp 31130 95
all 31131
imp 31132 95
imp 730 31133
all 31134
= 28 20
imp 31136 95
all 31137
imp 31138 95
spec 31134 8 3500
spec 98 8 3500
mp 31139 31140 31141
intro 31142
= 175 274
imp 31144 95
all 31145
imp 31146 95
imp 31147 31127
all 31148
all 31149
imp 31150 95
all 31151
imp 31152 95
imp 225 31153
imp 31134 31154
all 31155
imp 465 956
all 31157
all 31158
imp 31159 95
all 31160
imp 31161 95
imp 28779 31162
ind 31134
= 1 389
imp 31165 95
all 31166
imp 31167 95
imp 31168 95
imp 387 31169
imp 31170 95
imp 29605 31171
imp 465 31172
all 31173
all 31174
spec 31160 1 3500
mp 31175 31176 28805
intro 31177
intro 31178
mp 31163 31164 31179
= 175 277
imp 31181 95
all 31182
imp 31183 95
imp 1035 914
imp 31184 31185
all 31186
all 31187
imp 31188 95
all 31189
imp 31190 95
imp 29901 95
all 31192
imp 1002 95
all 31194
imp 31195 95
= 1026 389
imp 31197 95
all 31198
imp 31199 95
imp 31200 95
imp 387 31201
imp 31202 95
imp 31203 95
all 31204
imp 31205 95
all 31206
spec 544 276 3500
spec 31207 133 31208
spec 31196 8 31209
imp 29966 30914
imp 550 31211
all 31212
all 31213
imp 31214 95
all 31215
imp 31216 95
* 274 276
s 31218
= 175 31219
imp 31220 95
all 31221
imp 31222 95
* 0 31219
+ 31224 20
= 8 31225
imp 31226 95
all 31227
imp 31228 95
imp 31229 95
imp 31223 31230
imp 31231 95
imp 31011 30914
imp 987 31233
all 31234
all 31235
imp 31236 95
imp 31232 31237
imp 31238 95
imp 31239 95
all 31240
= 65 466
imp 31242 95
all 31243
imp 31244 95
imp 1494 31245
imp 264 31246
all 31247
* 277 466
s 31249
= 175 31250
imp 31251 95
all 31252
imp 31253 95
* 0 31250
+ 31255 20
= 8 31256
imp 31257 95
all 31258
imp 31259 95
imp 31260 95
imp 31254 31261
imp 31262 95
= 466 1028
imp 31264 95
all 31265
imp 31266 95
imp 31267 95
imp 1025 31268
imp 31269 95
= 118 1028
imp 31271 95
all 31272
imp 31273 95
imp 31274 95
imp 1025 31275
imp 31276 95
imp 31270 31277
imp 602 31278
all 31279
all 31280
imp 31281 95
imp 31263 31282
imp 31283 95
imp 31284 95
all 31285
imp 31286 95
imp 1494 31287
imp 31248 31288
imp 1425 31289
= 65 551
imp 31291 95
all 31292
imp 31293 95
imp 730 31294
imp 264 31295
all 31296
= 8 30479
imp 31298 95
all 31299
imp 31300 95
imp 31301 95
imp 30478 31302
imp 31303 95
= 551 29959
imp 31305 95
all 31306
imp 31307 95
imp 31308 95
imp 29957 31309
imp 31310 95
= 118 29959
imp 31312 95
all 31313
imp 31314 95
imp 31315 95
imp 29957 31316
imp 31317 95
imp 31311 31318
imp 892 31319
all 31320
all 31321
imp 31322 95
imp 31304 31323
imp 31324 95
imp 31325 95
all 31326
imp 31327 95
imp 17131 31328
imp 31297 31329
imp 2084 31330
all 31331
= 603 900
imp 31333 95
all 31334
imp 31335 95
imp 31336 95
imp 898 31337
imp 31338 95
imp 31339 914
imp 892 31340
all 31341
all 31342
imp 31343 95
imp 888 31344
imp 31345 95
imp 31346 95
all 31347
imp 31348 95
imp 730 31349
imp 881 31350
imp 238 31351
all 31352
all 31353
spec 930 8 3500
spec 31354 118 31355
spec 31332 20 31356
spec 31290 0 31357
mp 768 31358 3500
imp 17197 31245
imp 264 31360
spec 31361 0 3500
mp 264 31362 3500
imp 4256 114
imp 25740 31364
spec 130 118 24932
spec 31365 276 31366
mp 772 31367 3500
mp 19880 31368 3500
mp 17131 31363 31369
intro 31370
intro 31371
gen 31372
mp 779 31359 31373
= 2600 133
imp 31375 95
all 31376
imp 31377 95
imp 17294 114
imp 30106 31379
spec 130 466 24932
spec 31380 118 31381
* 274 551
s 31383
= 10 31384
imp 31385 95
all 31386
imp 31387 95
* 0 31384
+ 31389 8
= 603 31390
imp 31391 95
all 31392
imp 31393 95
imp 31394 95
imp 31388 31395
imp 31396 95
imp 31397 17298
imp 1035 19614
all 31399
= 11 1447
imp 31401 95
all 31402
imp 31403 95
imp 30467 31404
all 31405
all 31406
spec 935 466 3500
spec 31407 276 31408
spec 31400 20 31409
spec 31398 0 31410
mp 29901 31411 3500
mp 17197 31382 31412
mp 31378 31413 3500
mp 772 31374 31414
imp 29989 31277
imp 3519 31416
all 31417
all 31418
imp 31419 95
all 31420
imp 31421 95
spec 31420 0 3500
imp 8254 95
= 298 551
imp 31425 95
all 31426
imp 31427 95
= 466 30605
imp 31429 95
all 31430
imp 31431 95
imp 31432 95
imp 30604 31433
imp 31434 95
= 133 30605
imp 31436 95
all 31437
imp 31438 95
imp 31439 95
imp 30604 31440
imp 31441 95
imp 31435 31442
imp 31428 31443
= 276 29959
imp 31445 95
all 31446
imp 31447 95
imp 31448 95
imp 29957 31449
imp 31450 95
imp 31311 31451
imp 1369 31452
all 31453
spec 31454 8 3500
spec 31444 0 31455
mp 987 31456 3500
* 297 1447
s 31458
= 10 31459
imp 31460 95
all 31461
imp 31462 95
* 0 31459
+ 31464 8
= 2102 31465
imp 31466 95
all 31467
imp 31468 95
imp 31469 95
imp 31463 31470
imp 31471 95
imp 31472 31435
imp 31428 31473
imp 30013 31311
imp 1369 31475
all 31476
spec 31477 8 3500
spec 31474 0 31478
mp 987 31479 3500
mp 29966 31480 3500
mp 31011 31457 31481
intro 31482
spec 30108 276 30109
spec 15138 276 15139
mp 550 31485 3500
mp 19900 31484 31486
mp 31424 31487 3500
mp 987 31483 31488
mp 30914 3500 31489
intro 31490
* 9 603
s 31492
= 175 31493
imp 31494 95
all 31495
imp 31496 95
* 0 31493
+ 31498 20
= 133 31499
imp 31500 95
all 31501
imp 31502 95
imp 31503 95
imp 31497 31504
imp 31505 95
subst 1264 8 276 3500 13084
* 546 1026
s 31508
= 10 31509
imp 31510 95
all 31511
imp 31512 95
* 0 31509
+ 31514 8
= 1447 31515
imp 31516 95
all 31517
imp 31518 95
imp 31519 95
imp 31513 31520
imp 31521 95
* 3515 603
s 31523
= 10 31524
imp 31525 95
all 31526
imp 31527 95
* 0 31524
+ 31529 8
= 133 31530
imp 31531 95
all 31532
imp 31533 95
imp 31534 95
imp 31528 31535
imp 31536 95
= 275 31509
imp 31538 95
all 31539
imp 31540 95
+ 31514 133
= 1447 31542
imp 31543 95
all 31544
imp 31545 95
imp 31546 95
imp 31541 31547
imp 31548 95
* 3515 1447
s 31550
= 1495 31551
imp 31552 95
all 31553
imp 31554 95
* 0 31551
+ 31556 276
= 2102 31557
imp 31558 95
all 31559
imp 31560 95
imp 31561 95
imp 31555 31562
imp 31563 95
= 10 31551
imp 31565 95
all 31566
imp 31567 95
+ 31556 8
= 2102 31569
imp 31570 95
all 31571
imp 31572 95
imp 31573 95
imp 31568 31574
imp 31575 95
imp 31576 10126
imp 31564 31577
* 2048 2102
s 31579
= 175 31580
imp 31581 95
all 31582
imp 31583 95
* 0 31580
+ 31585 20
= 2024 31586
imp 31587 95
all 31588
imp 31589 95
imp 31590 95
imp 31584 31591
imp 31592 95
= 10 31580
imp 31594 95
all 31595
imp 31596 95
+ 31585 8
= 2024 31598
imp 31599 95
all 31600
imp 31601 95
imp 31602 95
imp 31597 31603
imp 31604 95
imp 31605 110
imp 31593 31606
all 31607
* 297 2024
s 31609
= 175 31610
imp 31611 95
all 31612
imp 31613 95
* 0 31610
+ 31615 20
= 2272 31616
imp 31617 95
all 31618
imp 31619 95
imp 31620 95
imp 31614 31621
imp 31622 95
= 10 31610
imp 31624 95
all 31625
imp 31626 95
+ 31615 8
= 2272 31628
imp 31629 95
all 31630
imp 31631 95
imp 31632 95
imp 31627 31633
imp 31634 95
imp 31635 110
imp 31623 31636
all 31637
all 31638
= 3009 418
imp 31640 95
all 31641
imp 31642 95
imp 31643 95
imp 416 31644
imp 31645 95
= 3009 430
imp 31647 95
all 31648
imp 31649 95
imp 31650 95
imp 429 31651
imp 31652 95
imp 31653 110
imp 31646 31654
all 31655
all 31656
all 31657
spec 443 1026 3500
spec 31658 603 31659
spec 31639 276 31660
spec 31608 118 31661
spec 31578 0 31662
mp 31549 31663 3500
mp 31522 31664 3500
subst 31537 118 0 31665 3500
intro 31666
* 9 1447
s 31668
= 175 31669
imp 31670 95
all 31671
imp 31672 95
* 0 31669
+ 31674 20
= 2102 31675
imp 31676 95
all 31677
imp 31678 95
imp 31679 95
imp 31673 31680
imp 31681 95
refl 276
law 31683
subst 2752 276 8 31507 31684
subst 31682 8 276 31685 3500
mp 31522 31667 31686
subst 31506 276 8 31507 31687
mp 30914 3500 31688
intro 31689
mp 31424 31491 31690
intro 31691
dne 31692
intro 31693
intro 31694
gen 31695
gen 31696
mp 31214 31423 31697
intro 31698
intro 31699
mp 31236 3500 3500
intro 31701
intro 31702
mp 31238 3500 31703
intro 31704
dne 31705
mp 31236 31700 31706
intro 31707
mp 31232 3500 3500
intro 31709
intro 31710
mp 31238 3500 31711
intro 31712
dne 31713
mp 31232 31708 31714
intro 31715
mp 31239 31716 3500
mp 31422 3500 31717
intro 31718
gen 31719
mp 31241 31415 31720
intro 31721
dne 31722
mp 31217 3500 31723
intro 31724
gen 31725
mp 31193 31210 31726
intro 31727
dne 31728
mp 31191 3500 31729
intro 31730
gen 31731
mp 31132 25585 31732
intro 31733
dne 31734
intro 31735
= 28 174
imp 31737 95
all 31738
imp 31739 95
imp 192 114
imp 31740 31741
spec 130 199 24932
spec 31742 20 31743
spec 108 0 3500
mp 108 31744 31745
mp 225 31746 3500
mp 730 31736 31747
intro 31748
intro 31749
gen 31750
mp 31156 31180 31751
mp 31135 31143 31752
intro 31753
intro 31754
intro 31755
gen 31756
gen 31757
gen 31758
gen 31759
mp 969 31126 31760
intro 31761
mp 393 3500 3500
intro 31763
intro 31764
mp 395 3500 31765
intro 31766
dne 31767
+ 8 388
= 31769 133
spec 25738 388 3500
* 8 412
+ 20 31772
= 31773 0
subst 2757 133 389 3500 19934
spec 22875 388 22876
subst 31774 389 133 31775 31776
mp 31770 31771 31777
intro 31778
mp 25740 3500 31779
intro 31780
gen 31781
mp 392 31768 31782
intro 31783
dne 31784
intro 31785
gen 31786
gen 31787
gen 31788
gen 31789
mp 936 31762 31790
intro 31791
* 9 276
s 31793
* 31794 0
* 31219 20
s 31796
= 31795 31797
imp 31798 95
all 31799
imp 31800 95
imp 242 31801
all 31802
imp 31803 95
all 31804
imp 210 776
imp 264 31806
all 31807
* 9 466
s 31809
* 31810 0
* 29888 20
s 31812
= 31811 31813
imp 31814 95
all 31815
imp 31816 95
imp 225 31817
all 31818
imp 31819 95
all 31820
imp 31821 95
imp 31808 31822
imp 768 31823
spec 840 20 3500
spec 31824 8 31825
mp 238 31826 3500
mp 881 31827 3500
= 298 31219
imp 31829 95
all 31830
imp 31831 95
+ 31224 118
= 8 31833
imp 31834 95
all 31835
imp 31836 95
imp 31837 95
imp 31832 31838
imp 31839 95
imp 1002 30914
imp 987 31841
all 31842
all 31843
imp 31844 95
imp 31840 31845
imp 31846 95
imp 31847 95
all 31848
imp 31849 95
* 412 8
s 31851
* 411 276
+ 31853 20
* 31852 31854
+ 276 31855
= 31856 418
imp 31857 95
all 31858
imp 31859 95
imp 31860 95
imp 416 31861
imp 31862 95
* 31250 118
s 31864
* 31249 551
+ 31866 133
* 31865 31867
+ 551 31868
= 31869 900
imp 31870 95
all 31871
imp 31872 95
imp 31873 95
imp 898 31874
imp 31875 95
imp 907 31876
imp 892 31877
all 31878
all 31879
imp 31880 95
imp 31863 31881
imp 31882 95
s 397
* 382 133
+ 31885 8
* 31884 31886
+ 133 31887
spec 31848 31888 3500
= 28 411
imp 31890 95
all 31891
imp 31892 95
imp 127 15137
spec 181 8 3500
spec 31894 382 31895
= 134 411
imp 31897 95
all 31898
imp 31899 95
= 28 133
imp 31901 95
all 31902
imp 31903 95
imp 4256 127
imp 19833 31905
spec 26087 118 26088
spec 31906 382 31907
mp 31904 31908 3500
+ 4324 0
= 31910 411
imp 31911 95
all 31912
imp 31913 95
= 134 4324
imp 31915 95
all 31916
imp 31917 95
= 1439 4374
imp 31919 95
all 31920
imp 31921 95
= 18271 8
imp 31923 95
all 31924
imp 31925 95
imp 31926 4256
imp 31922 31927
= 2605 20
imp 31929 95
all 31930
imp 31931 95
imp 114 4216
imp 31932 31933
all 31934
spec 131 118 3500
spec 31935 4321 31936
spec 31928 382 31937
= 118 4321
imp 10126 4256
spec 116 118 3500
spec 31940 4321 31941
refl 4321
law 31943
subst 4372 4321 118 10404 31944
mp 31939 31942 31945
mp 31918 31938 31946
= 234 274
imp 31948 95
all 31949
imp 31950 95
= 18271 282
imp 31952 95
all 31953
imp 31954 95
imp 4256 31955
imp 31951 31956
= 234 277
imp 31958 95
all 31959
imp 31960 95
= 18358 623
imp 31962 95
all 31963
imp 31964 95
imp 114 31965
imp 31961 31966
all 31967
= 18358 154
imp 31969 95
all 31970
imp 31971 95
imp 114 31972
imp 238 31973
all 31974
all 31975
spec 163 57 3500
spec 31976 174 31977
spec 31968 118 31978
spec 31957 118 31979
spec 521 20 3500
mp 24413 31980 31981
mp 17780 31982 17813
mp 31914 31947 31983
mp 31900 31909 31984
mp 31893 31896 31985
mp 416 3500 31986
* 0 31886
+ 31988 133
* 31989 383
+ 31990 8
= 31888 31991
spec 31858 31989 3500
s 855
* 31994 31854
+ 276 31995
* 0 31854
+ 31997 276
* 31998 412
+ 31999 20
= 31996 32000
* 31219 0
s 32002
* 31218 466
+ 32004 8
* 32003 32005
+ 466 32006
* 0 32005
+ 32008 466
* 32009 31219
+ 32010 8
= 32007 32011
all 32012
* 31250 0
s 32014
* 31249 20
+ 32016 8
* 32015 32017
+ 20 32018
* 0 32017
+ 32020 20
* 32021 31250
+ 32022 8
= 32019 32023
all 32024
all 32025
spec 853 382 3500
spec 32026 133 32027
spec 32013 8 32028
spec 32001 0 32029
mp 31992 31993 32030
intro 32031
mp 31860 31987 32032
intro 32033
mp 31863 3500 32034
* 894 0
= 32036 31868
imp 32037 95
all 32038
imp 32039 95
* 30442 0
= 32041 8
imp 32042 95
all 32043
imp 32044 95
+ 603 8
= 32046 30479
imp 32047 95
all 32048
imp 32049 95
imp 32050 95
imp 30478 32051
imp 32052 95
imp 32045 32053
imp 30486 32054
+ 32004 118
* 31797 32056
= 175 30488
imp 32058 95
all 32059
imp 32060 95
+ 30493 20
= 1026 32062
imp 32063 95
all 32064
imp 32065 95
imp 32066 95
imp 32061 32067
imp 32068 95
* 30488 0
= 32070 8
imp 32071 95
all 32072
imp 32073 95
+ 1026 8
= 32075 32062
imp 32076 95
all 32077
imp 32078 95
imp 32079 95
imp 32061 32080
imp 32081 95
imp 32074 32082
imp 32069 32083
all 32084
= 175 31019
imp 32086 95
all 32087
imp 32088 95
+ 31024 20
= 1447 32090
imp 32091 95
all 32092
imp 32093 95
imp 32094 95
imp 32089 32095
imp 32096 95
* 31019 0
= 32098 8
imp 32099 95
all 32100
imp 32101 95
+ 1447 8
= 32103 32090
imp 32104 95
all 32105
imp 32106 95
imp 32107 95
imp 32089 32108
imp 32109 95
imp 32102 32110
imp 32097 32111
all 32112
all 32113
= 2102 418
imp 32115 95
all 32116
imp 32117 95
imp 32118 95
imp 416 32119
imp 32120 95
+ 2102 8
= 32122 418
imp 32123 95
all 32124
imp 32125 95
imp 32126 95
imp 416 32127
imp 32128 95
imp 859 32129
imp 32121 32130
all 32131
all 32132
all 32133
spec 873 466 3500
spec 32134 276 32135
spec 32114 8 32136
spec 32085 0 32137
spec 32055 32057 32138
mp 907 32139 3500
= 32036 31865
imp 32141 95
all 32142
imp 32143 95
* 546 551
s 32145
* 32146 133
s 32147
= 32041 32148
imp 32149 95
all 32150
imp 32151 95
* 32148 8
= 32041 32153
imp 32154 95
all 32155
imp 32156 95
imp 32152 32157
= 32070 20
imp 32159 95
all 32160
imp 32161 95
= 32070 75
imp 32163 95
all 32164
imp 32165 95
imp 32162 32166
all 32167
spec 715 31794 3500
spec 32168 31797 32169
spec 32158 32056 32170
* 9 551
s 32172
* 32173 0
= 32174 32148
imp 32175 95
all 32176
imp 32177 95
imp 7997 32178
spec 32179 8 3500
mp 892 32180 3500
mp 32144 32171 32181
mp 32040 32140 32182
intro 32183
intro 32184
gen 32185
gen 32186
mp 31880 32035 32187
intro 32188
mp 31883 31889 32189
intro 32190
mp 31850 3500 32191
intro 32192
gen 32193
mp 31805 31828 32194
intro 32195
dne 32196
intro 32197
intro 32198
intro 32199
gen 32200
gen 32201
gen 32202
gen 32203
mp 931 31792 32204
intro 32205
mp 416 3500 3500
intro 32207
intro 32208
mp 424 3500 32209
intro 32210
dne 32211
mp 416 3500 32212
mp 422 3500 3500
intro 32214
intro 32215
mp 424 3500 32216
intro 32217
dne 32218
+ 466 20
= 32220 31833
imp 32221 95
all 32222
imp 32223 95
= 32002 20
imp 32225 95
all 32226
+ 551 118
+ 31255 133
= 32228 32229
imp 32230 95
all 32231
imp 32232 95
* 11 31219
+ 32234 118
= 32220 32235
spec 32231 11 3500
* 21 31250
+ 32238 133
= 23840 32239
* 8 31219
+ 32241 118
subst 2747 466 32242 3500 16504
* 20 31250
+ 32244 133
+ 32245 0
= 32246 32239
* 31250 8
= 0 32248
refl 32002
law 32250
subst 32249 32002 20 3500 32251
subst 1245 20 32002 32252 16787
+ 32245 32248
= 32254 0
* 8 23190
+ 1189 118
+ 32256 32257
+ 8 32258
+ 22852 32259
+ 23666 32260
+ 0 32261
= 0 32239
= 32239 0
+ 32256 1189
+ 8 32265
+ 22852 32266
+ 23666 32267
+ 0 32268
+ 32269 118
* 20 23197
* 20 466
+ 32271 32272
+ 20 32273
+ 467 32274
+ 23670 32275
+ 8 32276
+ 32277 133
= 32278 0
+ 32268 118
+ 0 32280
+ 32276 133
+ 8 32282
= 32283 11
= 32282 0
+ 32267 118
+ 23666 32286
+ 32275 133
+ 23670 32288
= 32289 23672
= 32288 0
+ 32266 118
+ 22852 32292
+ 32274 133
+ 467 32294
= 32295 22859
= 32294 0
+ 32265 118
+ 8 32298
+ 32273 133
+ 20 32300
= 32301 28
+ 32273 0
+ 32272 0
+ 32271 32304
= 32303 32305
* 118 23322
+ 32307 8
+ 32308 0
+ 32307 11
= 32309 32310
all 32311
spec 26 32256 3500
spec 32312 1189 32313
spec 32306 118 32314
refl 32299
law 32316
subst 32302 32298 32258 32315 32317
+ 32274 0
+ 20 32303
= 32319 32320
+ 118 11
= 165 32322
all 32323
spec 26 8 3500
spec 32324 32265 32325
spec 32321 118 32326
subst 32297 32299 32259 32318 32327
refl 32293
law 32329
subst 32296 32292 32259 32328 32330
+ 32275 0
+ 467 32319
= 32332 32333
spec 22925 32266 22926
spec 32334 118 32335
subst 32291 32293 32260 32331 32336
refl 32287
law 32338
subst 32290 32286 32260 32337 32339
+ 32276 0
+ 23670 32332
= 32341 32342
* 20 23322
+ 32344 8
+ 32345 0
+ 32344 11
= 32346 32347
all 32348
spec 26 23666 3500
spec 32349 32267 32350
spec 32343 118 32351
subst 32285 32287 32261 32340 32352
refl 32281
law 32354
subst 32284 32280 32261 32353 32355
+ 32277 0
+ 8 32341
= 32357 32358
spec 26 0 3500
spec 25 32268 32360
spec 32359 118 32361
subst 32279 32281 32262 32356 32362
= 32239 17720
= 32238 0
+ 23190 276
+ 57 32366
* 16 32367
+ 23197 466
+ 57 32369
* 23834 32370
= 32371 0
+ 23666 22852
+ 0 32373
+ 32374 32266
+ 23670 467
+ 8 32376
+ 32377 32274
= 32378 0
+ 32373 32266
+ 0 32380
+ 32376 32274
+ 8 32382
= 32383 11
+ 32376 0
+ 23670 22859
= 32385 32386
spec 32349 22852 32350
spec 32387 32266 32388
refl 32381
law 32390
subst 32384 32380 32268 32389 32391
+ 32377 0
+ 8 32385
= 32393 32394
spec 25 32373 32360
spec 32395 32266 32396
subst 32379 32381 32269 32392 32397
* 0 32367
* 8 32367
+ 32399 32400
* 8 32370
* 20 32370
+ 32402 32403
= 32404 0
+ 32374 32400
+ 32377 32403
= 32407 32393
= 32403 0
* 8 57
* 8 32366
+ 32410 32411
* 20 32369
+ 19344 32413
= 32414 0
+ 8 32411
+ 20 32413
= 32417 28
+ 23197 0
* 20 32419
+ 32271 76
= 32420 32421
* 118 11
+ 154 704
= 32423 32424
all 32425
spec 80 8 3500
spec 32426 23190 32427
spec 32422 276 32428
refl 32416
law 32430
subst 32418 32411 32265 32429 32431
+ 0 32413
= 32414 32433
refl 32412
law 32435
subst 32434 32410 8 29028 32436
subst 32415 32416 32266 32432 32437
* 20 234
+ 19344 76
= 32439 32440
spec 32426 57 32427
spec 32441 32366 32442
subst 32409 32412 32266 32438 32443
refl 32406
law 32445
subst 32408 32400 32266 32444 32446
+ 0 32403
= 32404 32448
= 32402 0
* 0 32366
+ 58 32451
* 8 32369
+ 32410 32453
= 32454 0
+ 0 32451
+ 8 32453
= 32457 11
* 8 32419
+ 23670 65
= 32459 32460
spec 80 0 3500
spec 79 23190 32462
spec 32461 276 32463
refl 32456
law 32465
subst 32458 32451 32373 32464 32466
+ 0 32453
= 32454 32468
spec 59 0 3500
refl 32452
law 32471
subst 32469 58 0 32470 32472
subst 32455 32456 32374 32467 32473
* 8 234
+ 32410 65
= 32475 32476
spec 79 57 32462
spec 32477 32366 32478
subst 32450 32452 32374 32474 32479
refl 32401
law 32481
subst 32449 32399 32374 32480 32482
subst 32405 32406 32375 32447 32483
* 23834 0
+ 65 76
= 32485 32486
spec 86 0 3500
spec 85 8 32488
spec 32487 32367 32489
subst 32372 32401 32375 32484 32490
subst 32372 32375 32269 32398 32491
* 16 31219
* 23834 31250
= 32494 32485
= 31250 0
+ 32366 57
+ 32369 57
= 32498 0
+ 23190 9018
+ 23197 234
+ 57 32419
= 32501 32502
+ 23322 11
+ 23322 0
+ 8 32505
= 32504 32506
all 32507
spec 37 23190 3500
spec 32508 57 32509
spec 32503 276 32510
+ 23190 29316
+ 466 57
+ 23197 32513
= 32514 32419
spec 23066 57 23067
refl 32512
law 32517
subst 32515 29316 9018 32516 32518
+ 32369 0
+ 23197 2605
= 32520 32521
+ 23322 8
+ 32523 0
= 32524 32504
all 32525
spec 26 23190 3500
spec 32526 276 32527
spec 32522 57 32528
subst 32499 32512 32500 32519 32529
subst 32499 32500 32367 32511 32530
s 32366
= 0 32498
+ 32366 1
s 32534
+ 32369 1
s 32536
= 32537 199
add0 32366
law 32539
refl 32535
law 32541
subst 32538 32534 32366 32540 32542
addS 32366 1
law 32544
subst 32499 32535 32532 32543 32545
refl 32497
law 32547
subst 32533 32497 32532 32546 32548
= 31250 199
= 31249 0
* 10127 276
* 9018 466
= 32553 0
+ 276 23190
spec 23066 23190 23067
+ 4374 23190
+ 4456 23197
+ 0 23197
= 32558 32559
refl 32557
law 32561
subst 32560 4374 276 18577 32562
* 9018 0
+ 61 1956
= 32564 32565
spec 19411 133 19412
spec 32566 276 32567
subst 32554 32557 32555 32563 32568
subst 32554 32555 32366 32556 32569
= 31249 22899
= 277 0
= 0 29316
= 29316 0
= 28953 199
refl 17729
law 32576
subst 32575 17728 133 18611 32577
addS 133 1
law 32579
subst 32574 17729 274 32578 32580
refl 17724
law 32582
subst 32573 17724 274 32581 32583
subst 32572 17724 10127 29319 32584
refl 31218
law 32586
subst 32571 274 10127 32585 32587
subst 32551 32552 32366 32570 32588
refl 31219
law 32590
subst 32550 31218 32366 32589 32591
subst 32496 32532 32497 32549 32592
subst 32496 32497 32367 32531 32593
refl 32493
law 32595
subst 32495 31219 32367 32594 32596
= 32238 31255
spec 22875 0 22876
refl 32234
law 32600
subst 32598 11 16 32599 32601
subst 32365 32493 32368 32597 32602
subst 32365 32368 32269 32492 32603
refl 32235
law 32605
subst 32364 32234 32269 32604 32606
subst 32264 32270 32262 32363 32607
subst 32263 32235 32262 32608 32606
+ 32259 32374
+ 32272 133
+ 32271 32611
+ 20 32612
+ 32613 32377
= 32614 0
+ 22852 32258
+ 23666 32616
+ 0 32617
+ 8 32618
+ 467 32612
+ 23670 32620
+ 8 32621
+ 20 32622
= 32623 0
+ 8 32617
+ 0 32625
+ 20 32621
+ 8 32627
= 32628 11
= 32627 0
+ 8 32616
+ 23666 32631
+ 20 32620
+ 23670 32633
= 32634 23672
+ 20 22859
= 32636 22920
+ 8 119
= 32322 32638
all 32639
spec 37 8 3500
spec 32640 22852 32641
spec 32637 32258 32642
refl 32632
law 32644
subst 32635 32631 32260 32643 32645
+ 20 23672
+ 23670 28
= 32647 32648
spec 32640 23666 32641
spec 32649 32616 32650
subst 32630 32632 32261 32646 32651
refl 32626
law 32653
subst 32629 32625 32261 32652 32654
spec 32640 0 32641
spec 35 32617 32656
subst 32624 32626 32262 32655 32657
+ 32258 32374
+ 8 32659
+ 32612 32377
+ 20 32661
= 32662 28
= 32661 0
+ 22852 32257
+ 23666 32665
+ 0 32666
+ 32256 32667
+ 467 32611
+ 23670 32669
+ 8 32670
+ 32271 32671
= 32672 0
+ 32256 32666
+ 0 32674
+ 32271 32670
+ 8 32676
= 32677 11
= 32676 0
+ 32256 32665
+ 23666 32680
+ 32271 32669
+ 23670 32682
= 32683 23672
+ 32271 22859
+ 32271 0
+ 467 32686
= 32685 32687
+ 32307 0
+ 8 32689
= 32310 32690
all 32691
spec 37 32256 3500
spec 32692 22852 32693
spec 32688 32257 32694
refl 32681
law 32696
subst 32684 32680 32616 32695 32697
+ 32271 23672
+ 23670 32686
= 32699 32700
spec 32692 23666 32693
spec 32701 32665 32702
subst 32679 32681 32617 32698 32703
refl 32675
law 32705
subst 32678 32674 32617 32704 32706
+ 32271 11
+ 8 32686
= 32708 32709
spec 32692 0 32693
spec 32710 32666 32711
subst 32673 32675 32618 32707 32712
+ 32257 32374
+ 32256 32714
+ 32611 32377
+ 32271 32716
= 32717 32686
= 32716 0
+ 23666 23555
+ 0 32720
+ 1189 32721
+ 23670 23558
+ 8 32723
+ 32272 32724
= 32725 0
+ 1189 32720
+ 0 32727
+ 32272 32723
+ 8 32729
= 32730 11
= 32729 0
+ 1189 23555
+ 23666 32733
+ 32272 23558
+ 23670 32735
= 32736 23672
+ 32272 22859
+ 467 32304
= 32738 32739
+ 3587 11
+ 3587 0
+ 8 32742
= 32741 32743
all 32744
spec 37 1189 3500
spec 32745 22852 32746
spec 32740 118 32747
refl 32734
law 32749
subst 32737 32733 32665 32748 32750
+ 32272 23672
+ 23670 32304
= 32752 32753
spec 32745 23666 32746
spec 32754 23555 32755
subst 32732 32734 32666 32751 32756
refl 32728
law 32758
subst 32731 32727 32666 32757 32759
+ 32272 11
+ 8 32304
= 32761 32762
spec 32745 0 32746
spec 32763 32720 32764
subst 32726 32728 32667 32760 32765
+ 118 32374
+ 1189 32767
+ 133 32377
+ 32272 32769
= 32770 32304
= 32769 0
+ 118 32373
+ 0 32773
+ 133 32376
+ 8 32775
= 32776 11
= 32775 0
+ 118 22852
+ 23666 32779
+ 133 467
+ 23670 32781
= 32782 23672
spec 17721 22852 17722
refl 32780
law 32785
subst 32783 32779 23555 32784 32786
+ 133 23672
+ 23670 134
= 32788 32789
+ 276 11
+ 8 1439
= 32791 32792
all 32793
spec 37 118 3500
spec 32794 23666 32795
spec 32790 22852 32796
subst 32778 32780 32720 32787 32797
refl 32774
law 32799
subst 32777 32773 32720 32798 32800
spec 32794 0 32795
spec 29310 32373 32802
subst 32772 32774 32721 32801 32803
refl 32768
law 32805
subst 32771 32767 32721 32804 32806
+ 32611 0
+ 32272 134
= 32808 32809
+ 3587 8
+ 32811 0
= 32812 32741
all 32813
spec 26 1189 3500
spec 32814 118 32815
spec 32810 32374 32816
subst 32719 32768 32722 32807 32817
subst 32719 32722 32667 32766 32818
refl 32715
law 32820
subst 32718 32714 32667 32819 32821
+ 32612 0
+ 32271 32808
= 32823 32824
spec 32312 32257 32313
spec 32825 32374 32826
subst 32664 32715 32668 32822 32827
subst 32664 32668 32618 32713 32828
refl 32660
law 32830
subst 32663 32659 32618 32829 32831
+ 32613 0
+ 20 32823
= 32833 32834
spec 32324 32258 32325
spec 32835 32374 32836
subst 32615 32660 32619 32832 32837
subst 32615 32619 32262 32658 32838
+ 32259 32002
+ 32613 32248
= 32841 32833
= 32248 0
* 32367 0
* 32370 8
= 32845 0
* 32366 0
+ 61 32847
* 32369 8
+ 447 32849
= 32850 0
+ 0 32847
+ 8 32849
= 32853 11
= 32849 0
+ 23681 1956
+ 23682 22479
= 32857 0
+ 23666 1956
+ 23670 22479
= 32860 23672
refl 32859
law 32862
subst 32861 1956 22852 22902 32863
= 32857 23079
refl 32856
law 32866
subst 32865 23681 23666 23718 32867
subst 32858 32859 32373 32864 32868
* 32369 0
+ 23380 1954
= 32870 32871
* 32523 0
* 23322 0
+ 32874 65
= 32873 32875
all 32876
spec 86 23190 3500
spec 32877 276 32878
spec 32872 0 32879
subst 32855 32856 32373 32869 32880
refl 32852
law 32882
subst 32854 32847 32373 32881 32883
+ 0 32849
= 32850 32885
refl 32848
law 32887
subst 32886 61 0 9921 32888
subst 32851 32852 32374 32884 32889
* 32370 0
+ 61 32870
= 32891 32892
spec 19411 32366 19412
spec 32893 0 32894
subst 32846 32848 32374 32890 32895
= 32248 70
subst 32897 31219 32367 32594 32251
subst 32843 32844 32374 32896 32898
refl 32840
law 32900
subst 32842 32002 32374 32899 32901
+ 0 32248
= 32254 32903
= 32245 0
= 32245 17720
= 32244 0
= 32244 76
refl 32241
law 32909
subst 32908 31219 32367 32594 32910
subst 32907 32400 32266 32444 32911
refl 32242
law 32913
subst 32906 32241 32266 32912 32914
subst 32905 32292 32259 32328 32915
+ 32242 32002
refl 32917
law 32918
subst 32904 32242 32259 32916 32919
subst 32255 32840 32610 32902 32920
subst 32255 32610 32262 32839 32921
subst 32255 32262 32235 32609 32922
subst 32247 32002 20 32253 32923
subst 32240 32242 466 32243 32924
mp 32236 32237 32925
intro 32926
mp 32233 3500 32927
intro 32928
gen 32929
mp 32227 3500 32930
intro 32931
dne 32932
mp 32224 3500 32933
intro 32934
gen 32935
mp 421 32219 32936
intro 32937
dne 32938
mp 864 32213 32939
intro 32940
intro 32941
intro 32942
gen 32943
gen 32944
gen 32945
gen 32946
gen 32947
mp 874 32206 32948
intro 32949
* 970 304
+ 118 32951
= 32952 0
* 0 1659
* 0 21989
* 118 118
* 20 32956
* 0 32957
+ 20 21989
+ 8 32959
+ 32958 32960
+ 32955 32961
+ 32954 32962
+ 70 32963
* 8 304
+ 32965 118
* 32966 274
+ 32967 20
= 0 32968
= 32968 0
+ 32958 32959
+ 32955 32971
+ 32954 32972
+ 70 32973
+ 32974 8
* 8 23223
* 8 22003
* 133 133
* 118 32978
* 8 32979
+ 118 22003
+ 32980 32981
+ 32977 32982
+ 32976 32983
+ 1817 32984
+ 32985 20
= 32986 0
+ 32973 8
+ 70 32988
+ 32984 20
+ 1817 32990
= 32991 26543
= 32990 0
+ 32972 8
+ 32954 32994
+ 32983 20
+ 32976 32996
+ 32976 0
= 32997 32998
= 32996 0
+ 32971 8
+ 32955 33001
+ 32982 20
+ 32977 33003
+ 32977 0
= 33004 33005
= 33003 0
+ 32959 8
+ 32958 33008
+ 32981 20
+ 32980 33010
+ 32980 0
= 33011 33012
= 33010 0
+ 8 21989
+ 20 33015
+ 118 28
+ 20 119
= 33017 33018
spec 29311 8 29312
spec 33019 21989 33020
+ 21989 8
+ 20 33022
+ 22003 20
+ 118 33024
= 33025 119
+ 0 22003
= 22004 33027
spec 18 21989 3500
spec 33028 8 33029
refl 33023
law 33031
subst 33026 33022 33015 33030 33032
+ 32981 0
+ 118 22004
= 33034 33035
spec 29328 21989 29329
spec 33036 8 33037
subst 33014 33023 33016 33033 33038
subst 33014 33016 32960 33021 33039
refl 33009
law 33041
subst 33013 33008 32960 33040 33042
+ 32982 0
+ 32980 33034
= 33044 33045
* 276 276
* 133 33047
* 20 33048
+ 33049 8
+ 33050 0
+ 33049 11
= 33051 33052
all 33053
spec 26 32958 3500
spec 33054 32959 33055
spec 33046 8 33056
subst 33007 33009 32961 33043 33057
refl 33002
law 33059
subst 33006 33001 32961 33058 33060
+ 32983 0
+ 32977 33044
= 33062 33063
+ 23202 0
+ 23191 11
= 33065 33066
all 33067
spec 26 32955 3500
spec 33068 32971 33069
spec 33064 8 33070
subst 33000 33002 32962 33061 33071
refl 32995
law 33073
subst 32999 32994 32962 33072 33074
+ 32984 0
+ 32976 33062
= 33076 33077
* 20 1076
+ 33079 8
+ 33080 0
+ 33079 11
= 33081 33082
all 33083
spec 26 32954 3500
spec 33084 32972 33085
spec 33078 8 33086
subst 32993 32995 32963 33075 33087
refl 32989
law 33089
subst 32992 32988 32963 33088 33090
+ 32985 0
+ 1817 33076
= 33092 33093
+ 33022 0
+ 21989 11
= 33095 33096
all 33097
spec 26 70 3500
spec 33098 32973 33099
spec 33094 8 33100
subst 32987 32989 32964 33091 33101
= 32968 45
= 32967 0
+ 32955 20
+ 70 33105
* 33106 9175
+ 32977 118
+ 1817 33108
* 33109 10127
= 33110 0
+ 70 32954
+ 33112 32972
+ 1817 32976
+ 33114 0
+ 1817 32998
= 33115 33116
spec 33098 32954 33099
spec 33117 32972 33118
* 70 9175
* 33105 9175
+ 33120 33121
* 1817 10127
* 33108 10127
+ 33123 33124
= 33125 0
+ 33112 33121
+ 33114 33124
= 33128 33115
= 33124 0
+ 32955 32958
+ 33131 32959
+ 32977 32980
+ 33133 0
+ 32977 33012
= 33134 33135
spec 33068 32958 33069
spec 33136 32959 33137
* 32955 9175
* 20 9175
+ 33139 33140
* 32977 10127
* 118 10127
+ 33142 33143
= 33144 0
+ 33131 33140
+ 33133 33143
= 33147 33134
= 33143 0
+ 19344 21989
+ 19346 22003
= 33151 33027
refl 33150
law 33153
subst 33152 19344 20 19352 33154
spec 19364 118 19370
subst 33149 33150 32959 33155 33156
refl 33146
law 33158
subst 33148 33140 32959 33157 33159
+ 0 33143
= 33144 33161
= 33142 0
* 32955 57
* 32955 118
+ 33164 33165
* 32977 57
* 32977 133
+ 33167 33168
= 33169 0
+ 32955 33165
+ 32977 33168
= 33172 33005
= 33168 0
* 21989 118
* 0 33175
* 22003 133
* 8 33177
= 33178 65
* 22003 0
* 118 1938
= 33180 33181
spec 23253 118 23254
spec 33182 118 33183
refl 33176
law 33185
subst 33179 33175 32957 33184 33186
* 32977 0
* 8 33180
= 33188 33189
spec 91 21989 23691
spec 33190 118 33191
subst 33174 33176 32958 33187 33192
refl 33171
law 33194
subst 33173 33165 32958 33193 33195
+ 0 33168
= 33169 33197
spec 59 32955 3500
refl 33166
law 33200
subst 33198 33164 32955 33199 33201
subst 33170 33171 33131 33196 33202
* 32977 234
+ 33167 33188
= 33204 33205
* 23191 11
* 23191 8
* 23191 0
+ 33208 33209
= 33207 33210
all 33211
spec 80 32955 3500
spec 33212 57 33213
spec 33206 118 33214
subst 33163 33166 33131 33203 33215
refl 33141
law 33217
subst 33162 33139 33131 33216 33218
subst 33145 33146 33132 33160 33219
* 33108 0
+ 33188 704
= 33221 33222
* 23202 0
+ 33209 65
= 33224 33225
all 33226
spec 86 32955 3500
spec 33227 20 33228
spec 33223 9175 33229
subst 33130 33141 33132 33220 33230
subst 33130 33132 32972 33138 33231
refl 33127
law 33233
subst 33129 33121 32972 33232 33234
+ 0 33124
= 33125 33236
= 33123 0
* 70 57
* 70 118
+ 33239 33240
* 1817 57
* 1817 133
+ 33242 33243
= 33244 0
+ 70 33240
+ 1817 33243
= 33247 26543
* 1817 0
* 8 76
= 33249 33250
spec 91 8 23691
spec 33251 118 33252
refl 33246
law 33254
subst 33248 33240 32954 33253 33255
+ 0 33243
= 33244 33257
spec 59 70 3500
refl 33241
law 33260
subst 33258 33239 70 33259 33261
subst 33245 33246 33112 33256 33262
* 1817 234
+ 33242 33249
= 33264 33265
* 21989 11
* 21989 8
* 21989 0
+ 33268 33269
= 33267 33270
all 33271
spec 80 70 3500
spec 33272 57 33273
spec 33266 118 33274
subst 33238 33241 33112 33263 33275
refl 33122
law 33277
subst 33237 33120 33112 33276 33278
subst 33126 33127 33113 33235 33279
* 33109 0
+ 33249 33221
= 33281 33282
* 33022 0
+ 33269 65
= 33284 33285
all 33286
spec 86 70 3500
spec 33287 33105 33288
spec 33283 9175 33289
subst 33111 33122 33113 33280 33290
subst 33111 33113 32974 33119 33291
* 33106 297
* 33109 274
= 33294 33281
refl 33293
law 33296
subst 33295 297 9175 17747 33297
* 0 274
= 32967 33299
= 32966 0
+ 70 32955
+ 33302 20
+ 1817 32977
+ 33304 0
+ 1817 33005
= 33305 33306
spec 33098 32955 33099
spec 33307 20 33308
= 32966 23840
= 32965 0
* 0 33015
* 8 28
+ 1817 65
= 33313 33314
spec 79 8 32462
spec 33315 21989 33316
= 32965 65
= 304 0
= 304 45
spec 10443 20 10444
refl 843
law 33322
subst 33320 243 21989 33321 33323
subst 33319 33022 33015 33030 33324
refl 846
law 33326
subst 33318 843 33015 33325 33327
subst 33311 33312 33302 33317 33328
refl 847
law 33330
subst 33310 846 33302 33329 33331
subst 33301 33303 33106 33309 33332
refl 848
law 33334
subst 33300 847 33106 33333 33335
subst 33104 33293 33107 33298 33336
subst 33104 33107 32974 33292 33337
refl 849
law 33339
subst 33103 848 32974 33338 33340
subst 32970 32975 32964 33102 33341
subst 32969 849 32964 33342 33340
+ 32958 33015
+ 32955 33344
+ 32954 33345
+ 70 33346
+ 20 33347
+ 20 22003
+ 32980 33349
+ 32977 33350
+ 32976 33351
+ 1817 33352
+ 118 33353
= 33354 0
+ 20 33346
+ 70 33356
+ 118 33352
+ 1817 33358
= 33359 26543
= 33358 0
+ 20 33345
+ 32954 33362
+ 118 33351
+ 32976 33364
= 33365 32998
= 33364 0
+ 20 33344
+ 32955 33368
+ 118 33350
+ 32977 33370
= 33371 33005
= 33370 0
+ 32958 33016
+ 118 33349
+ 32980 33375
= 33376 33012
refl 33374
law 33378
subst 33377 33016 32960 33021 33379
+ 118 33012
+ 32980 119
= 33381 33382
spec 29311 32958 29312
spec 33383 33015 33384
subst 33373 33374 32961 33380 33385
refl 33369
law 33387
subst 33372 33368 32961 33386 33388
+ 118 33005
+ 32977 119
= 33390 33391
spec 29311 32955 29312
spec 33392 33344 33393
subst 33367 33369 32962 33389 33394
refl 33363
law 33396
subst 33366 33362 32962 33395 33397
+ 118 32998
+ 32976 119
= 33399 33400
spec 29311 32954 29312
spec 33401 33345 33402
subst 33361 33363 32963 33398 33403
refl 33357
law 33405
subst 33360 33356 32963 33404 33406
+ 118 26543
+ 1817 119
= 33408 33409
spec 29311 70 29312
spec 33410 33346 33411
subst 33355 33357 32964 33407 33412
= 32952 119
= 32951 0
+ 0 650
+ 57 33416
* 33417 33015
+ 8 1330
+ 57 33419
* 33420 33349
= 33421 0
+ 32954 33131
+ 70 33423
+ 33015 33424
+ 32976 33133
+ 1817 33426
+ 33349 33427
= 33428 0
+ 32958 21989
+ 32955 33430
+ 32954 33431
+ 70 33432
+ 8 33433
+ 32980 22003
+ 32977 33435
+ 32976 33436
+ 1817 33437
+ 20 33438
= 33439 0
+ 8 33432
+ 70 33441
+ 20 33437
+ 1817 33443
= 33444 26543
= 33443 0
+ 8 33431
+ 32954 33447
+ 20 33436
+ 32976 33449
= 33450 32998
= 33449 0
+ 8 33430
+ 32955 33453
+ 20 33435
+ 32977 33455
= 33456 33005
+ 20 33012
+ 32980 28
= 33458 33459
spec 32640 32958 32641
spec 33460 21989 33461
refl 33454
law 33463
subst 33457 33453 33344 33462 33464
+ 20 33005
+ 32977 28
= 33466 33467
spec 32640 32955 32641
spec 33468 33430 33469
subst 33452 33454 33345 33465 33470
refl 33448
law 33472
subst 33451 33447 33345 33471 33473
+ 20 32998
+ 32976 28
= 33475 33476
spec 32640 32954 32641
spec 33477 33431 33478
subst 33446 33448 33346 33474 33479
refl 33442
law 33481
subst 33445 33441 33346 33480 33482
+ 20 26543
+ 1817 28
= 33484 33485
spec 32640 70 32641
spec 33486 33432 33487
subst 33440 33442 33347 33483 33488
+ 21989 33424
+ 8 33490
+ 22003 33427
+ 20 33492
= 33493 28
= 33492 0
+ 21989 33423
+ 70 33496
+ 22003 33426
+ 1817 33498
= 33499 26543
= 33498 0
+ 21989 33131
+ 32954 33502
+ 22003 33133
+ 32976 33504
= 33505 32998
= 33504 0
+ 21989 32958
+ 32955 33508
+ 22003 32980
+ 32977 33510
= 33511 33005
spec 33028 32958 33029
refl 33509
law 33514
subst 33512 33508 33430 33513 33515
+ 22003 33005
+ 32977 22004
= 33517 33518
+ 23190 11
+ 23190 0
+ 8 33521
= 33520 33522
all 33523
spec 37 21989 3500
spec 33524 32955 33525
spec 33519 32958 33526
subst 33507 33509 33431 33516 33527
refl 33503
law 33529
subst 33506 33502 33431 33528 33530
+ 22003 32998
+ 32976 22004
= 33532 33533
spec 33524 32954 33525
spec 33534 33131 33535
subst 33501 33503 33432 33531 33536
refl 33497
law 33538
subst 33500 33496 33432 33537 33539
+ 22003 26543
+ 1817 22004
= 33541 33542
spec 33524 70 33525
spec 33543 33423 33544
subst 33495 33497 33433 33540 33545
refl 33491
law 33547
subst 33494 33490 33433 33546 33548
+ 33349 0
+ 20 22004
= 33550 33551
spec 32324 21989 32325
spec 33552 33424 33553
subst 33429 33491 33434 33549 33554
subst 33429 33434 33347 33489 33555
* 57 33015
* 33416 33015
+ 33557 33558
* 57 33349
* 33419 33349
+ 33560 33561
= 33562 0
+ 33015 33558
+ 33349 33561
= 33565 33550
= 33561 0
+ 32954 32958
+ 33302 33568
+ 32976 32980
+ 33304 33570
= 33571 0
+ 32955 33568
+ 70 33573
+ 32977 33570
+ 1817 33575
= 33576 26543
+ 32977 32998
+ 32976 33005
= 33578 33579
+ 23191 0
+ 8 33581
= 33066 33582
all 33583
spec 37 32955 3500
spec 33584 32954 33585
spec 33580 32958 33586
refl 33574
law 33588
subst 33577 33573 33423 33587 33589
spec 33307 33568 33308
subst 33572 33574 33424 33590 33591
* 650 33015
+ 33312 33593
* 8 33349
* 1330 33349
+ 33595 33596
= 33597 0
+ 33302 33593
+ 33304 33596
= 33600 33305
= 33596 0
* 650 8
* 650 21989
+ 33603 33604
* 1330 20
* 1330 22003
+ 33606 33607
= 33608 0
+ 32954 33604
+ 32976 33607
= 33611 32998
= 33607 0
* 118 21989
* 0 33614
* 133 22003
* 8 33616
= 33617 65
= 33616 0
* 243 118
* 303 133
= 33621 10442
refl 33620
law 33623
subst 33622 243 21989 33321 33624
= 0 33621
* 303 0
* 133 704
= 33627 33628
spec 29216 20 29217
spec 33629 118 33630
subst 33626 33620 33614 33631 33624
subst 33619 33620 33175 33625 33632
subst 33619 33175 32957 33184 33633
refl 33615
law 33635
subst 33618 33614 32957 33634 33636
spec 29207 21989 29208
subst 33613 33615 32958 33637 33638
refl 33610
law 33640
subst 33612 33604 32958 33639 33641
+ 0 33607
= 33608 33643
= 33606 0
* 0 154
* 8 152
= 33647 65
refl 33646
law 33649
subst 33648 154 1659 25325 33650
spec 29207 8 29208
subst 33645 33646 32954 33651 33652
refl 33605
law 33654
subst 33644 33603 32954 33653 33655
subst 33609 33610 33568 33642 33656
* 1330 28
+ 33606 29205
= 33658 33659
* 23245 11
* 23245 8
* 23245 0
+ 33662 33663
= 33661 33664
all 33665
spec 80 650 3500
spec 33666 8 33667
spec 33660 21989 33668
subst 33602 33605 33568 33657 33669
refl 33599
law 33671
subst 33601 33593 33568 33670 33672
+ 0 33596
= 33597 33674
refl 33594
law 33676
subst 33675 33312 33302 33317 33677
subst 33598 33599 33569 33673 33678
* 33419 0
+ 65 29205
= 33680 33681
spec 85 650 32488
spec 33682 33015 33683
subst 33567 33594 33569 33679 33684
subst 33567 33569 33424 33592 33685
refl 33564
law 33687
subst 33566 33558 33424 33686 33688
+ 0 33561
= 33562 33690
= 33560 0
* 57 21989
+ 447 33693
* 57 22003
+ 3239 33695
= 33696 0
+ 8 33693
+ 20 33695
= 33699 28
spec 62 21989 3500
refl 33698
law 33702
subst 33700 33693 21989 33701 33703
+ 0 33695
= 33696 33705
refl 33694
law 33707
subst 33706 447 8 9873 33708
subst 33697 33698 33015 33704 33709
* 57 28
+ 3239 61
= 33711 33712
* 57 11
+ 447 61
= 33714 33715
all 33716
spec 80 57 3500
spec 33717 8 33718
spec 33713 21989 33719
subst 33692 33694 33015 33710 33720
refl 33559
law 33722
subst 33691 33557 33015 33721 33723
subst 33563 33564 33425 33689 33724
* 33420 0
+ 61 33680
= 33726 33727
spec 19411 33416 19412
spec 33728 33015 33729
subst 33422 33559 33425 33725 33730
subst 33422 33425 33347 33556 33731
* 33417 843
* 33420 304
= 33734 33726
refl 33733
law 33736
subst 33735 843 33015 33325 33737
* 0 304
= 32951 33739
= 970 0
+ 33416 57
+ 33419 57
= 33743 0
+ 57 650
+ 0 33745
+ 8 234
+ 57 11
= 33747 33748
spec 37 0 3500
spec 36 57 33750
spec 33749 650 33751
+ 650 57
+ 0 33753
+ 1330 57
+ 8 33755
= 33756 11
+ 0 1330
= 22074 33758
spec 18 650 3500
spec 33759 57 33760
refl 33754
law 33762
subst 33757 33753 33745 33761 33763
+ 33419 0
+ 8 22074
= 33765 33766
spec 25 650 32360
spec 33767 57 33768
subst 33744 33754 33746 33764 33769
subst 33744 33746 33417 33752 33770
s 33416
= 0 33743
+ 33416 1
s 33774
+ 33419 1
s 33776
= 33777 199
add0 33416
law 33779
refl 33775
law 33781
subst 33778 33774 33416 33780 33782
addS 33416 1
law 33784
subst 33744 33775 33772 33783 33785
refl 33742
law 33787
subst 33773 33742 33772 33786 33788
= 970 199
= 282 0
* 9175 0
* 10127 8
= 33793 0
+ 61 704
+ 447 313
= 33796 0
+ 0 704
+ 8 313
= 33799 11
refl 33798
law 33801
subst 33800 704 650 29211 33802
+ 0 313
= 33796 33804
refl 33795
law 33806
subst 33805 61 0 9921 33807
subst 33797 33798 33416 33803 33808
spec 25479 0 25480
subst 33794 33795 33416 33809 33810
= 282 70
refl 355
law 33813
subst 33812 297 9175 17747 33814
subst 33791 33792 33416 33811 33815
refl 842
law 33817
subst 33790 355 33416 33816 33818
subst 33741 33772 33742 33789 33819
subst 33741 33742 33417 33771 33820
refl 844
law 33822
subst 33740 842 33417 33821 33823
subst 33415 33733 33418 33738 33824
subst 33415 33418 33347 33732 33825
refl 845
law 33827
subst 33414 844 33347 33826 33828
subst 32953 33348 32964 33413 33829
subst 32953 32964 849 33343 33830
gen 33831
gen 33832
gen 33833
gen 33834
mp 854 32950 33835
intro 33836
imp 225 31801
all 33838
imp 33839 95
all 33840
imp 33841 95
imp 210 33842
all 33843
spec 33843 0 3500
mp 98 33845 25134
intro 33846
imp 367 31801
all 33848
imp 33849 95
all 33850
imp 33851 95
imp 270 33852
imp 33843 33853
all 33854
imp 17447 832
all 33856
imp 33857 95
all 33858
imp 33859 95
imp 103 33860
ind 33843
* 9 118
s 33863
* 33864 0
* 383 1
s 33866
= 33865 33867
imp 33868 95
all 33869
imp 33870 95
imp 17447 33871
all 33872
spec 33858 1 3500
mp 33873 33874 17470
intro 33875
intro 33876
mp 33861 33862 33877
spec 31742 8 31743
mp 108 33879 31745
mp 270 33880 3500
mp 210 3500 33881
* 31250 20
s 33883
= 31811 33884
imp 33885 95
all 33886
imp 33887 95
imp 28541 33888
all 33889
imp 33890 95
all 33891
imp 33892 95
* 788 8
= 33894 32003
imp 33895 95
all 33896
imp 33897 95
imp 33898 95
all 33899
* 894 8
= 33901 32015
imp 33902 95
all 33903
imp 33904 95
imp 33905 95
all 33906
imp 33907 95
imp 242 33908
imp 17780 33909
imp 31248 33910
imp 1425 33911
imp 17131 31294
imp 264 33913
all 33914
* 989 8
s 32041
= 33916 33917
imp 33918 95
all 33919
imp 33920 95
imp 33921 95
all 33922
imp 33923 95
imp 270 33924
imp 25740 33925
imp 33915 33926
imp 2084 33927
all 33928
= 65 603
imp 33930 95
all 33931
imp 33932 95
imp 772 33933
imp 264 33934
all 33935
* 1021 8
* 30587 0
s 33938
= 33937 33939
imp 33940 95
all 33941
imp 33942 95
imp 33943 95
all 33944
imp 33945 95
imp 270 33946
imp 783 33947
imp 33936 33948
imp 2925 33949
all 33950
all 33951
spec 804 118 3500
spec 33952 20 33953
spec 33929 20 33954
spec 33912 8 33955
mp 768 33956 3500
mp 779 33957 3500
mp 26342 33958 26368
mp 1043 33959 3500
* 32146 20
s 33961
= 32174 33962
imp 33963 95
all 33964
imp 33965 95
imp 28556 33966
all 33967
imp 33968 95
all 33969
imp 33970 95
= 10 546
imp 33972 95
all 33973
imp 33974 95
* 31493 0
* 31524 20
s 33977
= 33976 33978
imp 33979 95
all 33980
imp 33981 95
imp 33975 33982
all 33983
imp 33984 95
all 33985
imp 33986 95
* 133 33962
+ 33988 20
* 32146 33989
s 33990
= 32174 33991
imp 33992 95
all 33993
imp 33994 95
imp 28556 33995
all 33996
* 20 32003
+ 33998 0
spec 33985 33999 3500
* 1021 0
= 34001 8
imp 34002 95
all 34003
imp 34004 95
s 32248
* 31865 34006
* 118 34006
+ 34008 8
* 31250 34009
s 34010
= 0 33991
* 32146 0
s 34013
* 133 34014
+ 34015 0
* 32146 34016
s 34017
* 32148 34014
= 34018 34019
* 31524 0
s 34021
* 8 34022
+ 34023 0
* 31524 34024
s 34025
* 31524 8
s 34027
* 34028 34022
= 34026 34029
all 34030
spec 815 31250 3500
spec 34031 118 34032
spec 34020 8 34033
refl 34011
law 34035
subst 34012 34011 34007 34034 34036
imp 8081 95
* 32148 33962
= 32174 34039
imp 34040 95
all 34041
imp 34042 95
* 31524 276
s 34044
= 34001 34045
imp 34046 95
all 34047
imp 34048 95
* 34045 8
= 34001 34050
imp 34051 95
all 34052
imp 34053 95
imp 34049 34054
= 32098 20
imp 34056 95
all 34057
imp 34058 95
= 32098 75
imp 34060 95
all 34061
imp 34062 95
imp 34059 34063
all 34064
* 199 466
s 34066
spec 715 34067 3500
spec 34065 31865 34068
spec 34055 34006 34069
= 33976 34045
imp 34071 95
all 34072
imp 34073 95
imp 7997 34074
spec 34075 0 3500
spec 216 0 3500
spec 215 133 34077
spec 717 133 8647
mp 28556 34079 3500
mp 1494 34078 34080
mp 34038 34081 3500
mp 312 34076 34082
mp 32178 34070 34083
mp 34043 3500 34084
intro 34085
* 31524 118
s 34087
* 34045 34088
= 33976 34089
imp 34090 95
all 34091
imp 34092 95
subst 2372 0 133 3500 16501
* 546 603
s 34095
* 34096 0
= 34097 8
imp 34098 95
all 34099
imp 34100 95
* 34006 31865
= 0 34039
* 32148 0
* 0 32148
= 34104 34105
spec 72 31865 3500
spec 34106 34006 34107
refl 34007
law 34109
subst 34103 34007 34102 34108 34110
* 30557 0
= 34112 33962
imp 34113 95
all 34114
imp 34115 95
= 34097 34088
imp 34117 95
all 34118
imp 34119 95
* 34088 8
= 34097 34121
imp 34122 95
all 34123
imp 34124 95
imp 34120 34125
* 3515 1026
s 34127
* 34128 0
= 34129 20
imp 34130 95
all 34131
imp 34132 95
= 34129 75
imp 34134 95
all 34135
imp 34136 95
imp 34133 34137
all 34138
spec 715 30528 3500
spec 34139 34006 34140
spec 34126 31865 34141
* 30528 20
= 34143 34006
spec 34114 20 3500
mp 34144 34145 3500
intro 34146
mp 34116 34142 34147
subst 34101 34102 34007 34111 34148
subst 34093 133 0 34094 34149
mp 34043 3500 34150
intro 34151
mp 34038 34086 34152
intro 34153
dne 34154
subst 34005 34007 34011 34037 34155
intro 34156
gen 34157
mp 33997 34000 34158
intro 34159
mp 33987 3500 34160
intro 34161
gen 34162
mp 33897 3500 34163
intro 34164
dne 34165
mp 33971 3500 34166
intro 34167
gen 34168
mp 33900 33960 34169
intro 34170
dne 34171
mp 33893 3500 34172
intro 34173
gen 34174
mp 33841 33882 34175
intro 34176
dne 34177
intro 34178
intro 34179
gen 34180
mp 33855 33878 34181
mp 33844 33847 34182
intro 34183
intro 34184
gen 34185
gen 34186
mp 841 33837 34187
intro 34188
* 20 25283
+ 34190 8
* 118 34191
s 34192
= 34193 0
* 20 20
* 8 34195
* 0 34196
+ 3554 1817
+ 34197 34198
+ 57 34199
s 243
* 34201 25283
= 0 34202
= 34202 0
+ 57 1817
+ 57 3554
* 34205 34206
+ 57 21989
* 34208 25317
= 34209 0
+ 34197 1817
+ 34206 34211
* 8 32957
+ 34213 21989
+ 25317 34214
= 34215 0
+ 3554 34211
+ 57 34217
+ 1659 34214
+ 57 34219
= 34220 234
+ 34213 0
+ 1659 34222
+ 1659 0
+ 34213 34224
= 34223 34225
+ 23223 11
+ 8 23296
= 34227 34228
all 34229
spec 37 3554 3500
spec 34230 34197 34231
spec 34226 1817 34232
refl 34218
law 34234
subst 34221 34217 34199 34233 34235
+ 25317 0
+ 57 34224
= 34237 34238
+ 11812 0
= 34240 33748
all 34241
spec 26 57 3500
spec 34242 3554 34243
spec 34239 34211 34244
subst 34216 34218 34200 34236 34245
* 57 34206
* 1817 34206
+ 34247 34248
* 57 25317
* 21989 25317
+ 34250 34251
= 34252 0
+ 34206 34248
+ 25317 34251
= 34255 34237
= 34251 0
+ 1817 34197
spec 26545 34197 26546
* 1817 3554
+ 33242 34260
* 21989 57
* 21989 1659
+ 34262 34263
= 34264 0
+ 1817 34260
+ 21989 34263
= 34267 21990
= 34263 0
* 0 34195
* 8 34270
* 8 32956
* 20 34272
= 34273 0
* 70 34195
spec 33251 34195 33252
* 65 34195
* 75 32956
* 0 32956
= 34278 34279
spec 11128 0 11129
refl 34277
law 34282
subst 34280 65 70 34281 34283
= 0 34278
* 154 0
* 118 65
= 34286 34287
all 34288
spec 92 8 3500
spec 34289 0 34290
spec 90 34195 34291
subst 34285 34277 34271 34292 34283
subst 34274 34277 34275 34284 34293
subst 34274 34275 34197 34276 34294
* 20 3554
* 8 34296
* 118 1659
* 20 34298
= 34299 76
= 34298 0
* 3554 20
* 1659 0
* 8 704
= 34303 34304
spec 91 20 23691
spec 34305 20 34306
* 76 20
* 154 118
= 34309 650
refl 34308
law 34311
subst 34310 76 3554 25233 34312
= 0 34309
spec 23253 0 23254
spec 34288 20 34315
subst 34314 34308 34296 34316 34312
subst 34301 34308 34302 34313 34317
subst 34301 34302 34270 34307 34318
refl 34297
law 34320
subst 34300 34296 34270 34319 34321
* 20 704
= 33269 34323
spec 34289 20 34290
spec 34324 3554 34325
subst 34269 34297 34271 34322 34326
subst 34269 34271 34197 34295 34327
refl 34266
law 34329
subst 34268 34260 34197 34328 34330
+ 0 34263
= 34264 34332
spec 59 1817 3500
refl 34261
law 34335
subst 34333 33242 1817 34334 34336
subst 34265 34266 34258 34331 34337
* 21989 234
+ 34262 33269
= 34339 34340
* 22003 11
* 22003 8
+ 34343 33180
= 34342 34344
all 34345
spec 80 1817 3500
spec 34346 57 34347
spec 34341 3554 34348
subst 34257 34261 34258 34338 34349
subst 34257 34258 34211 34259 34350
refl 34254
law 34352
subst 34256 34248 34211 34351 34353
+ 0 34251
= 34252 34355
= 34250 0
* 57 3554
+ 28665 34358
* 57 1659
+ 28665 34360
= 34361 0
+ 57 34358
+ 57 34360
= 34364 234
spec 62 3554 3500
refl 34363
law 34367
subst 34365 34358 3554 34366 34368
+ 0 34360
= 34361 34370
refl 34359
law 34372
subst 34371 28665 57 28728 34373
subst 34362 34363 34206 34369 34374
* 57 234
+ 28665 61
= 34376 34377
spec 33717 57 33718
spec 34378 3554 34379
subst 34357 34359 34206 34375 34380
refl 34249
law 34382
subst 34356 34247 34206 34381 34383
subst 34253 34254 34212 34354 34384
* 34208 0
+ 61 33269
= 34386 34387
spec 19411 1817 19412
spec 34388 34206 34389
subst 34210 34249 34212 34385 34390
subst 34210 34212 34200 34246 34391
* 34205 806
* 34208 25283
= 34394 34386
= 25283 0
+ 3554 57
+ 0 1659
= 34224 34398
spec 18 3554 3500
spec 34399 57 34400
s 3554
= 0 25320
= 25320 0
+ 3554 1
s 34405
= 25336 199
add0 3554
law 34408
refl 34406
law 34410
subst 34407 34405 3554 34409 34411
addS 3554 1
law 34413
subst 34404 34406 34402 34412 34414
refl 34397
law 34416
subst 34403 34397 34402 34415 34417
= 25283 199
refl 806
law 34420
subst 34419 76 3554 25233 34421
subst 34396 34402 34397 34418 34422
subst 34396 34397 34206 34401 34423
refl 34393
law 34425
subst 34395 806 34206 34424 34426
* 0 25283
= 34202 34428
= 34201 0
+ 1817 57
spec 26545 57 26546
s 1817
+ 21989 57
= 0 34434
= 34434 0
+ 1817 1
s 34437
+ 21989 1
s 34439
= 34440 199
add0 1817
law 34442
refl 34438
law 34444
subst 34441 34437 1817 34443 34445
addS 1817 1
law 34447
subst 34436 34438 34433 34446 34448
refl 34431
law 34450
subst 34435 34431 34433 34449 34451
= 34201 199
refl 811
law 34454
subst 34453 75 1817 26538 34455
subst 34430 34433 34431 34452 34456
subst 34430 34431 34205 34432 34457
refl 812
law 34459
subst 34429 811 34205 34458 34460
subst 34204 34393 34207 34427 34461
subst 34204 34207 34200 34392 34462
subst 34203 812 34200 34463 34460
+ 34199 57
+ 1659 21989
+ 34213 34466
+ 34467 57
= 34468 0
+ 57 34198
+ 34197 34470
+ 34213 234
+ 57 34222
= 34472 34473
* 20 32979
+ 34475 11
+ 34475 0
+ 8 34477
= 34476 34478
all 34479
spec 37 34197 3500
spec 34480 57 34481
spec 34474 34198 34482
+ 34198 57
+ 34197 34484
+ 34466 57
+ 34213 34486
= 34487 34222
= 34486 0
+ 3554 34205
+ 1659 234
= 34491 34238
spec 34230 57 34231
spec 34492 1817 34493
+ 3554 34431
+ 1659 34434
= 34496 34224
refl 34495
law 34498
subst 34497 34431 34205 34432 34499
+ 34466 0
+ 1659 21990
= 34501 34502
+ 23223 8
+ 34504 0
= 34505 34227
all 34506
spec 26 3554 3500
spec 34507 1817 34508
spec 34503 57 34509
subst 34489 34495 34490 34500 34510
subst 34489 34490 34470 34494 34511
refl 34485
law 34513
subst 34488 34484 34470 34512 34514
+ 34467 0
+ 34213 34501
= 34516 34517
+ 34475 8
+ 34519 0
= 34520 34476
all 34521
spec 26 34197 3500
spec 34522 34198 34523
spec 34518 57 34524
subst 34469 34485 34471 34515 34525
subst 34469 34471 34200 34483 34526
s 34199
= 0 34468
+ 34199 1
s 34530
+ 34467 1
s 34532
= 34533 199
add0 34199
law 34535
refl 34531
law 34537
subst 34534 34530 34199 34536 34538
addS 34199 1
law 34540
subst 34469 34531 34528 34539 34541
refl 34465
law 34543
subst 34529 34465 34528 34542 34544
= 34193 199
= 34192 0
* 0 1817
+ 34548 8
+ 0 34549
* 20 34550
* 8 21989
+ 34552 20
+ 8 34553
* 118 34554
= 34555 0
* 20 34549
+ 76 34557
* 118 34553
+ 154 34559
= 34560 0
+ 3554 34557
+ 1659 34559
= 34563 34224
= 34559 0
* 20 34548
+ 34566 75
* 118 34552
+ 34568 243
= 34569 0
+ 34197 75
+ 34213 243
= 34572 34222
refl 34571
law 34574
subst 34573 75 1817 26538 34575
= 34569 26651
= 34568 0
* 20 1817
* 0 34579
* 8 33614
= 34581 65
= 33614 0
* 1817 20
spec 34324 20 34325
* 75 20
= 33620 650
refl 34586
law 34588
subst 34587 75 1817 26538 34589
= 0 33620
* 243 0
* 118 76
= 34592 34593
spec 23253 8 23254
spec 34594 20 34595
subst 34591 34586 34579 34596 34589
subst 34583 34586 34584 34590 34597
subst 34583 34584 34196 34585 34598
refl 34580
law 34600
subst 34582 34579 34196 34599 34601
* 3554 1817
spec 34305 1817 34306
* 76 1817
* 154 21989
= 34606 32955
refl 34605
law 34608
subst 34607 76 3554 25233 34609
= 0 34606
spec 34288 1817 34315
subst 34611 34605 34566 34612 34609
subst 34578 34605 34603 34610 34613
subst 34578 34603 34580 34604 34614
subst 34578 34580 34197 34602 34615
refl 34567
law 34617
subst 34577 34566 34197 34616 34618
subst 34570 34571 34211 34576 34619
+ 34552 0
* 118 34621
+ 34568 704
= 34622 34623
spec 19368 34548 19369
spec 34624 8 34625
subst 34565 34567 34211 34620 34626
refl 34562
law 34628
subst 34564 34557 34211 34627 34629
+ 0 34559
= 34560 34631
refl 34558
law 34633
subst 34632 76 3554 25233 34634
subst 34561 34562 34217 34630 34635
spec 19368 0 19369
spec 32425 34549 34637
subst 34556 34558 34217 34636 34638
subst 34556 34217 34199 34233 34639
= 34192 704
= 34191 0
+ 34549 0
+ 34553 8
= 34644 0
+ 34548 16
+ 34552 11
+ 8 34621
= 34647 34648
* 20 22003
+ 34650 11
+ 34650 0
+ 8 34652
= 34651 34653
all 34654
spec 37 34548 3500
spec 34655 0 34656
spec 34649 8 34657
+ 34548 11
+ 34552 21
= 34660 34621
refl 34659
law 34662
subst 34661 11 16 32599 34663
+ 34553 0
+ 34552 28
= 34665 34666
+ 34650 8
+ 34668 0
= 34669 34651
all 34670
spec 26 34548 3500
spec 34671 8 34672
spec 34667 0 34673
subst 34645 34659 34646 34664 34674
subst 34645 34646 34550 34658 34675
= 34191 16
= 34190 0
* 8 34206
* 20 25317
= 34680 0
+ 8 34548
spec 22875 34548 22876
* 8 3554
+ 32410 34684
* 20 1659
+ 19344 34686
= 34687 0
+ 8 34684
+ 20 34686
= 34690 28
= 34686 0
* 70 20
spec 33251 20 33252
* 65 20
* 75 118
= 34696 650
refl 34695
law 34698
subst 34697 65 70 34281 34699
= 0 34696
spec 90 20 34291
subst 34701 34695 34684 34702 34699
subst 34692 34695 34693 34700 34703
subst 34692 34693 34548 34694 34704
refl 34689
law 34706
subst 34691 34684 34548 34705 34707
+ 0 34686
= 34687 34709
refl 34685
law 34711
subst 34710 32410 8 29028 34712
subst 34688 34689 34682 34708 34713
spec 32441 3554 32442
subst 34681 34685 34682 34714 34715
subst 34681 34682 34549 34683 34716
= 34190 76
refl 807
law 34719
subst 34718 806 34206 34424 34720
subst 34678 34679 34549 34717 34721
refl 808
law 34723
subst 34677 807 34549 34722 34724
subst 34642 34643 34550 34676 34725
refl 809
law 34727
subst 34641 808 34550 34726 34728
subst 34547 34551 34199 34640 34729
refl 810
law 34731
subst 34546 809 34199 34730 34732
subst 34194 34528 34465 34545 34733
subst 34194 34465 34200 34527 34734
subst 34194 34200 812 34464 34735
gen 34736
gen 34737
gen 34738
mp 816 34189 34739
intro 34740
* 29888 8
* 30528 0
s 34743
= 34742 34744
imp 34745 95
all 34746
imp 34747 95
imp 34748 95
all 34749
imp 34750 95
= 64 276
imp 34752 95
all 34753
spec 31247 199 3500
spec 521 0 3500
mp 521 34755 34756
imp 940 192
imp 3444 34758
spec 17460 20 17461
spec 34759 118 34760
+ 199 8
= 34762 20
spec 223 8 3500
+ 9 20
= 34765 0
+ 57 16
+ 174 8
= 0 34768
= 34768 0
+ 9931 8
= 34771 0
+ 57 21
= 34773 234
refl 33748
law 34775
subst 34774 11 16 32599 34776
+ 9931 0
+ 57 28
= 34778 34779
spec 34242 8 34243
spec 34780 0 34781
subst 34772 33748 34767 34777 34782
= 34768 16
refl 10
law 34785
subst 34784 9 11812 22893 34786
subst 34770 34240 34767 34783 34787
subst 34769 10 34767 34788 34786
+ 234 8
spec 34242 0 34243
spec 34241 8 34791
= 34765 45
refl 34762
law 34794
subst 34793 199 234 23115 34795
subst 34766 34790 34767 34792 34796
subst 34766 34767 10 34789 34797
subst 34766 10 20 3500 34798
mp 34763 34764 34799
intro 34800
mp 225 34761 34801
mp 25695 34802 3500
mp 242 34757 34803
* 31384 8
s 34112
= 34805 34806
imp 34807 95
all 34808
imp 34809 95
imp 34810 95
all 34811
imp 34812 95
* 29888 0
* 29887 29887
* 29887 34815
s 34816
= 34814 34817
imp 34818 95
all 34819
= 234 29887
imp 34821 95
all 34822
imp 34823 95
spec 756 784 3500
= 234 282
imp 34826 95
all 34827
imp 34828 95
imp 264 34829
imp 31951 34830
spec 702 174 3500
spec 34831 276 34832
mp 24413 34833 31981
mp 2084 34834 3500
mp 34824 34825 34835
* 277 603
s 34837
* 34838 8
s 34097
= 34839 34840
imp 34841 95
all 34842
imp 34843 95
imp 34844 95
all 34845
imp 34846 95
* 274 31383
* 12936 34848
+ 34849 8
* 31384 34850
= 34851 34806
imp 34852 95
all 34853
imp 34854 95
* 297 29887
* 25282 34856
+ 34857 0
spec 34845 34858 3500
* 29888 34858
* 30528 34857
s 34861
= 34860 34862
spec 34853 34857 3500
= 34851 0
* 29888 34857
+ 34866 34814
* 31384 34849
+ 34868 34805
= 34869 0
+ 34866 34817
* 31383 31383
* 31383 34872
s 34873
+ 34868 34874
= 34875 0
* 893 34857
s 34877
+ 34866 34878
* 30441 34849
s 34880
+ 34868 34881
= 34882 0
+ 29888 893
* 34884 34857
s 34885
+ 31384 30441
* 34887 34849
s 34888
* 0 34849
s 34890
= 34889 34891
= 0 30557
= 30557 0
+ 297 174
* 34895 466
s 34896
+ 274 297
* 34898 551
s 34899
= 34900 0
+ 29887 893
s 34902
= 0 34887
+ 31384 0
+ 31383 0
s 34906
= 34905 34907
spec 14 29887 3500
spec 34908 893 34909
refl 34884
law 34911
subst 34904 34884 34903 34910 34912
= 34900 199
* 34898 0
+ 285 355
= 34915 34916
+ 277 8
* 34918 0
* 277 0
+ 34920 65
= 34919 34921
all 34922
spec 86 297 3500
spec 34923 174 34924
spec 34917 466 34925
refl 34897
law 34927
subst 34914 34896 34902 34926 34928
subst 34901 34903 34884 34913 34929
s 23516
= 30557 34931
+ 297 20
s 34933
= 0 34898
addS 297 20
law 34936
refl 34895
law 34938
subst 34935 34895 34934 34937 34939
= 277 199
+ 274 118
= 0 34942
refl 34933
law 34944
subst 34943 34933 133 3500 34945
refl 274
law 34947
subst 34941 133 34933 34946 34948
subst 32572 34934 34895 34940 34949
refl 30528
law 34951
subst 34932 274 34895 34950 34952
subst 34894 34897 34884 34930 34953
subst 34893 30528 34884 34954 34952
refl 34886
law 34956
subst 34892 34884 30528 34955 34957
+ 34866 34877
s 34959
+ 34868 34880
s 34961
= 34962 199
= 0 34888
* 34887 0
* 31384 0
* 30441 0
+ 34966 34967
= 34965 34968
+ 34838 8
* 34970 0
* 34838 0
+ 34972 65
= 34971 34973
all 34974
spec 86 29888 3500
spec 34975 893 34976
spec 34969 34857 34977
refl 34885
law 34979
subst 34964 34885 34959 34978 34980
refl 34960
law 34982
subst 34963 34959 34885 34981 34983
addS 34866 34877
law 34985
subst 34883 34960 34886 34984 34986
subst 34883 34886 34862 34958 34987
+ 34868 199
= 34875 34989
= 0 34880
= 34880 0
* 174 25282
* 466 34856
* 34993 34994
* 551 34848
* 0 34996
= 34997 34873
* 297 12936
= 0 34999
= 34999 0
* 174 8
* 297 35002
* 297 20
* 274 35004
= 35005 285
refl 35003
law 35007
subst 35006 35002 466 3500 35008
+ 34552 1659
+ 1817 35010
+ 8 35011
= 0 35005
= 35005 0
+ 8 1817
* 9175 35015
* 10127 32959
= 35017 0
+ 35015 35010
+ 32959 0
+ 20 21990
= 35020 35021
spec 32324 1817 32325
spec 35022 35010 35023
* 57 35015
* 118 35015
+ 35025 35026
* 57 32959
* 133 32959
+ 35028 35029
= 35030 0
+ 35015 35026
+ 32959 35029
= 35033 35020
= 35029 0
+ 1659 34552
spec 25321 34552 25322
* 118 1817
+ 154 35038
* 133 21989
+ 152 35040
= 35041 0
+ 1659 35038
+ 23223 35040
= 35044 23296
= 35040 0
* 8 243
* 20 303
= 35048 76
refl 35047
law 35050
subst 35049 243 21989 33321 35051
* 1659 20
* 23223 0
* 20 1938
= 35054 35055
spec 34289 118 34290
spec 35056 20 35057
* 154 20
* 152 118
= 35060 650
refl 35059
law 35062
subst 35061 154 1659 25325 35063
= 0 35060
* 152 0
* 133 76
= 35066 35067
spec 29216 8 29217
spec 35068 20 35069
subst 35065 35059 35038 35070 35063
subst 35046 35059 35053 35064 35071
subst 35046 35053 35047 35058 35072
subst 35046 35047 34552 35052 35073
refl 35043
law 35075
subst 35045 35038 34552 35074 35076
+ 0 35040
= 35041 35078
refl 35039
law 35080
subst 35079 154 1659 25325 35081
subst 35042 35043 35036 35077 35082
* 133 28
+ 152 1938
= 35084 35085
* 276 11
+ 12938 1956
= 35087 35088
all 35089
spec 80 118 3500
spec 35090 8 35091
spec 35086 1817 35092
subst 35035 35039 35036 35083 35093
subst 35035 35036 35010 35037 35094
refl 35032
law 35096
subst 35034 35026 35010 35095 35097
+ 0 35029
= 35030 35099
= 35028 0
* 57 1817
+ 447 35102
+ 3239 33693
= 35104 0
+ 8 35102
+ 20 33693
= 35107 28
spec 62 1817 3500
refl 35106
law 35110
subst 35108 35102 1817 35109 35111
+ 0 33693
= 35104 35113
refl 35103
law 35115
subst 35114 447 8 9873 35116
subst 35105 35106 35015 35112 35117
spec 33713 1817 33719
subst 35101 35103 35015 35118 35119
refl 35027
law 35121
subst 35100 35025 35015 35120 35122
subst 35031 35032 35019 35098 35123
spec 25479 35015 25480
subst 35018 35027 35019 35124 35125
subst 35018 35019 35012 35024 35126
* 9175 35002
* 10127 35004
= 35129 25477
= 35004 0
* 9931 8
* 9175 20
= 35133 0
+ 447 75
+ 3239 243
= 35136 0
+ 8 75
+ 20 243
= 35139 28
refl 35138
law 35141
subst 35140 75 1817 26538 35142
= 35136 26651
refl 35135
law 35145
subst 35144 447 8 9873 35146
subst 35137 35138 35015 35143 35147
= 33792 33795
spec 19411 20 19412
spec 35149 8 35150
subst 35134 35135 35015 35148 35151
= 35004 3554
refl 35002
law 35154
subst 35153 174 9931 29294 35155
subst 35131 35132 35015 35152 35156
refl 35128
law 35158
subst 35130 35002 35015 35157 35159
* 0 35004
= 35005 35161
subst 35162 297 9175 17747 35008
subst 35014 35128 35016 35160 35163
subst 35014 35016 35012 35127 35164
subst 35013 35003 35012 35165 35008
* 9931 25456
+ 20 23223
* 9175 35168
= 35169 0
+ 1817 34552
+ 25456 35171
+ 21989 34650
+ 35168 35173
= 35174 0
+ 1659 35171
+ 8 35176
+ 23223 35173
+ 20 35178
= 35179 28
= 35178 0
+ 1817 35036
+ 23223 34650
+ 21989 35183
= 35184 21990
refl 35182
law 35186
subst 35185 35036 35010 35037 35187
+ 23223 21990
+ 21989 23296
= 35189 35190
+ 1076 11
+ 8 23297
= 35192 35193
all 35194
spec 37 1659 3500
spec 35195 1817 35196
spec 35191 34552 35197
subst 35181 35182 35011 35188 35198
refl 35177
law 35200
subst 35180 35176 35011 35199 35201
+ 35168 0
+ 20 23296
= 35203 35204
spec 32324 1659 32325
spec 35205 35171 35206
subst 35175 35177 35012 35202 35207
* 57 25456
* 20 25456
+ 35209 35210
* 57 35168
* 118 35168
+ 35212 35213
= 35214 0
+ 25456 35210
+ 35168 35213
= 35217 35203
= 35213 0
+ 75 34686
* 118 23223
+ 243 35221
= 35222 0
+ 1817 34686
+ 21989 35221
= 35225 21990
= 35221 0
* 1817 118
spec 34324 118 34325
* 243 133
= 35230 10442
refl 34696
law 35232
subst 35231 75 1817 26538 35233
= 0 35230
spec 34594 118 34595
subst 35235 34696 34686 35236 35233
subst 35227 34696 35228 35234 35237
subst 35227 35228 34552 35229 35238
refl 35224
law 35240
subst 35226 34686 34552 35239 35241
+ 0 35221
= 35222 35243
refl 35220
law 35245
subst 35244 75 1817 26538 35246
subst 35223 35224 35171 35242 35247
* 118 28
+ 243 704
= 35249 35250
spec 19368 8 19369
spec 35251 1659 35252
subst 35219 35220 35171 35248 35253
refl 35216
law 35255
subst 35218 35210 35171 35254 35256
+ 0 35213
= 35214 35258
= 35212 0
+ 447 34360
* 57 23223
+ 3239 35262
= 35263 0
+ 8 34360
+ 20 35262
= 35266 28
spec 62 1659 3500
refl 35265
law 35269
subst 35267 34360 1659 35268 35270
+ 0 35262
= 35263 35272
refl 35261
law 35274
subst 35273 447 8 9873 35275
subst 35264 35265 25456 35271 35276
spec 33713 1659 33719
subst 35260 35261 25456 35277 35278
refl 35211
law 35280
subst 35259 35209 25456 35279 35281
subst 35215 35216 35172 35257 35282
spec 35149 25456 35150
subst 35170 35211 35172 35283 35284
subst 35170 35172 35012 35208 35285
* 9931 25282
* 9175 12936
= 35288 33792
refl 35287
law 35290
subst 35289 25282 25456 25487 35291
* 0 12936
= 34999 35293
refl 34993
law 35295
subst 35294 174 9931 29294 35296
subst 35001 35287 35167 35292 35297
subst 35001 35167 35012 35286 35298
subst 35001 35012 35003 35166 35299
subst 35001 35003 29887 35009 35300
subst 35000 34993 29887 35301 35296
* 31383 0
= 35303 34873
= 0 34996
= 34996 0
* 466 297
* 35307 29887
* 551 274
* 35309 31383
* 0 31383
= 35310 35311
spec 23517 297 23518
refl 35308
law 35314
subst 35312 35307 29887 35313 35315
= 0 35310
* 35309 0
* 551 285
= 35318 35319
* 3699 0
* 603 65
= 35321 35322
all 35323
spec 92 466 3500
spec 35324 297 35325
spec 35320 29887 35326
subst 35317 35308 34994 35327 35315
subst 35306 35308 34815 35316 35328
refl 34994
law 35330
subst 35305 34994 34815 35329 35331
refl 34816
law 35333
subst 35304 34815 34994 35332 35334
subst 34998 29887 34993 35302 35335
* 12936 0
* 30441 35337
* 34999 16784
= 35338 35339
* 30487 65
* 282 16811
= 35341 35342
all 35343
* 12950 65
* 623 76
= 35345 35346
all 35347
all 35348
spec 763 174 3500
spec 35349 466 35350
spec 35344 25282 35351
spec 35340 34856 35352
subst 34992 34995 34816 35336 35353
refl 34877
law 35355
subst 34991 34877 34816 35354 35356
refl 34871
law 35358
subst 34990 34816 34877 35357 35359
subst 34876 34879 34862 34988 35360
+ 34868 0
= 34869 35362
refl 34867
law 35364
subst 35363 34814 34817 3500 35365
subst 34870 34871 34862 35361 35366
+ 34849 0
* 31384 35368
+ 34868 34966
= 35369 35370
* 34838 11
+ 34839 34972
= 35372 35373
all 35374
spec 80 29888 3500
spec 35375 34857 35376
spec 35371 0 35377
subst 34865 34867 34862 35367 35378
mp 34863 34864 35379
intro 35380
mp 34855 34859 35381
intro 35382
mp 34847 3500 35383
intro 35384
gen 35385
mp 34820 34836 35386
intro 35387
dne 35388
mp 34813 3500 35389
intro 35390
gen 35391
mp 34754 34804 35392
intro 35393
dne 35394
mp 34751 3500 35395
intro 35396
gen 35397
mp 269 3500 35398
intro 35399
dne 35400
intro 35401
intro 35402
intro 35403
intro 35404
gen 35405
gen 35406
gen 35407
gen 35408
mp 805 34741 35409
intro 35410
* 303 75
= 35412 0
* 118 89
* 118 75
* 133 35415
= 35416 0
* 118 33250
* 152 154
= 0 35419
spec 35068 76 35069
refl 759
law 35422
subst 35420 759 35418 35421 35423
= 35416 1938
= 35415 0
* 20 154
= 0 35427
= 35427 0
= 35427 76
refl 33250
law 35431
subst 35430 76 3554 25233 35432
subst 35429 34684 34548 34705 35433
subst 35428 33250 34548 35434 35432
* 20 70
= 35038 0
* 0 75
= 35047 65
refl 35438
law 35440
subst 35439 75 1817 26538 35441
* 3554 8
spec 34305 8 34306
* 76 8
= 35059 3554
refl 35445
law 35447
subst 35446 76 3554 25233 35448
= 0 35059
spec 34288 8 34315
subst 35450 35445 35436 35451 35448
subst 35437 35445 35443 35449 35452
subst 35437 35443 35438 35444 35453
subst 35437 35438 34548 35442 35454
= 35415 704
refl 89
law 35457
subst 35456 65 70 34281 35458
subst 35426 35436 34548 35455 35459
subst 35426 34548 33250 35435 35460
refl 35414
law 35462
subst 35425 89 33250 35461 35463
subst 35417 35418 759 35424 35464
spec 33629 65 33630
subst 35413 35414 759 35465 35466
gen 35467
gen 35468
gen 35469
gen 35470
mp 764 35411 35471
intro 35472
* 20 34195
s 35474
= 11952 35475
imp 35476 95
all 35477
imp 35478 95
s 65
* 9 35480
= 35481 751
spec 35477 35480 3500
s 70
* 199 35484
* 0 0
* 0 35486
s 35487
= 35485 35488
* 9 8
s 35490
* 24279 35491
= 35492 0
+ 35486 35487
+ 35486 35494
+ 35486 35495
+ 0 35496
+ 0 35497
+ 0 35498
+ 57 35499
+ 57 35500
* 199 199
* 199 35502
s 35503
* 9 9
* 9 35505
s 35506
= 0 35507
= 35507 0
+ 35500 57
+ 749 750
+ 749 35511
+ 749 35512
+ 8 35513
+ 8 35514
+ 8 35515
+ 57 35516
+ 35517 57
= 35518 0
+ 35499 57
+ 57 35520
+ 35516 57
+ 57 35522
= 35523 234
= 35522 0
+ 57 35498
+ 0 35526
spec 33749 35498 33751
+ 35498 57
+ 0 35529
+ 35515 57
+ 8 35531
= 35532 11
= 35531 0
+ 57 35497
+ 0 35535
spec 33749 35497 33751
+ 35497 57
+ 0 35538
+ 35514 57
+ 8 35540
= 35541 11
= 35540 0
+ 57 35496
+ 0 35544
spec 33749 35496 33751
+ 35496 57
+ 0 35547
+ 35513 57
+ 8 35549
= 35550 11
= 35549 0
+ 57 35495
+ 35486 35553
+ 749 234
+ 749 0
+ 57 35556
= 35555 35557
+ 34195 11
+ 34195 0
+ 8 35560
= 35559 35561
all 35562
spec 37 35486 3500
spec 35563 57 35564
spec 35558 35495 35565
+ 35495 57
+ 35486 35567
+ 35512 57
+ 749 35569
= 35570 35556
= 35569 0
+ 57 35494
+ 35486 35573
spec 35558 35494 35565
+ 35494 57
+ 35486 35576
+ 35511 57
+ 749 35578
= 35579 35556
= 35578 0
+ 57 35487
+ 35486 35582
spec 35558 35487 35565
+ 35487 57
+ 35486 35585
+ 750 57
+ 749 35587
= 35588 35556
+ 750 0
+ 0 750
= 35590 35591
spec 18 35487 3500
spec 35592 57 35593
refl 35586
law 35595
subst 35589 35585 35582 35594 35596
+ 35511 0
+ 749 35590
= 35598 35599
+ 34195 8
+ 35601 0
= 35602 35559
all 35603
spec 26 35486 3500
spec 35604 35487 35605
spec 35600 57 35606
subst 35581 35586 35583 35597 35607
subst 35581 35583 35573 35584 35608
refl 35577
law 35610
subst 35580 35576 35573 35609 35611
+ 35512 0
+ 749 35598
= 35613 35614
spec 35604 35494 35605
spec 35615 57 35616
subst 35572 35577 35574 35612 35617
subst 35572 35574 35553 35575 35618
refl 35568
law 35620
subst 35571 35567 35553 35619 35621
+ 35513 0
+ 749 35613
= 35623 35624
spec 35604 35495 35605
spec 35625 57 35626
subst 35552 35568 35554 35622 35627
subst 35552 35554 35544 35566 35628
refl 35548
law 35630
subst 35551 35547 35544 35629 35631
+ 35514 0
+ 8 35623
= 35633 35634
spec 25 35496 32360
spec 35635 57 35636
subst 35543 35548 35545 35632 35637
subst 35543 35545 35535 35546 35638
refl 35539
law 35640
subst 35542 35538 35535 35639 35641
+ 35515 0
+ 8 35633
= 35643 35644
spec 25 35497 32360
spec 35645 57 35646
subst 35534 35539 35536 35642 35647
subst 35534 35536 35526 35537 35648
refl 35530
law 35650
subst 35533 35529 35526 35649 35651
+ 35516 0
+ 8 35643
= 35653 35654
spec 25 35498 32360
spec 35655 57 35656
subst 35525 35530 35527 35652 35657
subst 35525 35527 35500 35528 35658
refl 35521
law 35660
subst 35524 35520 35500 35659 35661
+ 35517 0
+ 57 35653
= 35663 35664
spec 34242 35499 34243
spec 35665 57 35666
subst 35519 35521 35501 35662 35667
s 35500
= 0 35518
+ 35500 1
s 35671
+ 35517 1
s 35673
= 35674 199
add0 35500
law 35676
refl 35672
law 35678
subst 35675 35671 35500 35677 35679
addS 35500 1
law 35681
subst 35519 35672 35669 35680 35682
refl 35510
law 35684
subst 35670 35510 35669 35683 35685
= 35507 199
= 35506 0
+ 0 35486
+ 0 35689
+ 57 35690
* 234 35691
+ 8 749
+ 8 35693
+ 57 35694
* 11812 35695
= 35696 0
+ 0 35495
+ 35691 35698
+ 8 35512
+ 35695 35700
= 35701 0
+ 35690 35698
+ 57 35703
+ 35694 35700
+ 57 35705
= 35706 234
= 35705 0
+ 35689 35698
+ 0 35709
+ 35693 35700
+ 8 35711
= 35712 11
= 35711 0
+ 35486 35698
+ 0 35715
+ 749 35700
+ 8 35717
= 35718 11
+ 749 11
+ 8 35556
= 35720 35721
spec 35563 0 35564
spec 35722 35495 35723
refl 35716
law 35725
subst 35719 35715 35497 35724 35726
+ 35693 0
= 35728 35721
spec 25 35486 32360
spec 35729 35698 35730
subst 35714 35716 35498 35727 35731
refl 35710
law 35733
subst 35713 35709 35498 35732 35734
+ 35694 0
+ 8 35728
= 35736 35737
spec 25 35689 32360
spec 35738 35698 35739
subst 35708 35710 35499 35735 35740
refl 35704
law 35742
subst 35707 35703 35499 35741 35743
+ 35695 0
+ 57 35736
= 35745 35746
spec 34242 35690 34243
spec 35747 35698 35748
subst 35702 35704 35500 35744 35749
* 57 35691
* 0 35691
+ 35751 35752
* 57 35695
* 8 35695
+ 35754 35755
= 35756 0
+ 35691 35752
+ 35695 35755
= 35759 35745
= 35755 0
* 0 35690
+ 58 35762
* 8 35694
+ 32410 35764
= 35765 0
+ 0 35762
+ 8 35764
= 35768 11
= 35764 0
* 0 35689
+ 35486 35771
* 8 35693
+ 749 35773
= 35774 35556
* 8 11
+ 749 65
= 35776 35777
spec 79 0 32462
spec 35778 35486 35779
refl 35772
law 35781
subst 35775 35771 35494 35780 35782
spec 35778 35689 35779
subst 35770 35772 35495 35783 35784
refl 35767
law 35786
subst 35769 35762 35495 35785 35787
+ 0 35764
= 35765 35789
refl 35763
law 35791
subst 35790 58 0 32470 35792
subst 35766 35767 35698 35788 35793
spec 32477 35690 32478
subst 35761 35763 35698 35794 35795
refl 35758
law 35797
subst 35760 35752 35698 35796 35798
+ 0 35755
= 35756 35800
= 35754 0
* 57 35690
+ 28665 35803
* 57 35694
+ 28665 35805
= 35806 0
+ 57 35803
+ 57 35805
= 35809 234
= 35805 0
* 57 35689
+ 61 35812
* 57 35693
+ 447 35814
= 35815 0
+ 0 35812
+ 8 35814
= 35818 11
= 35814 0
* 57 35486
+ 61 35821
* 57 749
+ 447 35823
= 35824 0
+ 0 35821
+ 8 35823
= 35827 11
spec 62 35486 3500
refl 35826
law 35830
subst 35828 35821 35486 35829 35831
+ 0 35823
= 35824 35833
refl 35822
law 35835
subst 35834 61 0 9921 35836
subst 35825 35826 35689 35832 35837
spec 33717 0 33718
spec 33716 35486 35839
subst 35820 35822 35689 35838 35840
refl 35817
law 35842
subst 35819 35812 35689 35841 35843
+ 0 35814
= 35815 35845
refl 35813
law 35847
subst 35846 61 0 9921 35848
subst 35816 35817 35690 35844 35849
spec 33716 35689 35839
subst 35811 35813 35690 35850 35851
refl 35808
law 35853
subst 35810 35803 35690 35852 35854
+ 0 35805
= 35806 35856
refl 35804
law 35858
subst 35857 28665 57 28728 35859
subst 35807 35808 35691 35855 35860
spec 34378 35690 34379
subst 35802 35804 35691 35861 35862
refl 35753
law 35864
subst 35801 35751 35691 35863 35865
subst 35757 35758 35699 35799 35866
spec 19411 0 19412
spec 19410 35691 35868
subst 35697 35753 35699 35867 35869
subst 35697 35699 35500 35750 35870
* 234 35502
* 11812 35505
= 35873 19408
= 35505 0
* 234 234
* 11812 11812
= 35877 0
+ 234 35689
spec 34241 35689 34791
* 0 234
+ 34376 35881
* 57 11812
* 8 11812
+ 35883 35884
= 35885 0
+ 234 35881
+ 11812 35884
= 35888 34240
= 35884 0
+ 58 35486
+ 32410 749
+ 0 749
= 35892 35893
refl 35891
law 35895
subst 35894 58 0 32470 35896
spec 32477 0 32478
subst 35890 35891 35689 35897 35898
refl 35887
law 35900
subst 35889 35881 35689 35899 35901
+ 0 35884
= 35885 35903
= 35883 0
+ 28665 447
= 35906 0
+ 57 61
+ 57 447
= 35909 234
refl 35908
law 35911
subst 35910 61 0 9921 35912
+ 0 447
= 35906 35914
refl 34377
law 35916
subst 35915 28665 57 28728 35917
subst 35907 35908 234 35913 35918
spec 34378 0 34379
subst 35905 34377 234 35919 35920
refl 35882
law 35922
subst 35904 34376 234 35921 35923
subst 35886 35887 35879 35902 35924
spec 19410 234 35868
subst 35878 35882 35879 35925 35926
subst 35878 35879 35691 35880 35927
* 234 199
* 11812 9
= 35930 19408
refl 35929
law 35932
subst 35931 199 234 23115 35933
* 0 9
= 35505 35935
refl 35502
law 35937
subst 35936 199 234 23115 35938
subst 35875 35929 35876 35934 35939
subst 35875 35876 35691 35928 35940
refl 35872
law 35942
subst 35874 35502 35691 35941 35943
* 0 35505
= 35506 35945
refl 35503
law 35947
subst 35946 199 234 23115 35948
subst 35688 35872 35692 35944 35949
subst 35688 35692 35500 35871 35950
refl 35504
law 35952
subst 35687 35503 35500 35951 35953
subst 35509 35669 35510 35686 35954
subst 35509 35510 35501 35668 35955
subst 35508 35504 35501 35956 35953
+ 57 234
+ 57 35689
* 35958 35959
+ 57 11812
+ 57 35693
* 35961 35962
= 35963 0
+ 0 35698
+ 57 35965
+ 35959 35966
+ 8 35700
+ 57 35968
+ 35962 35969
= 35970 0
+ 35689 35966
+ 57 35972
+ 35693 35969
+ 57 35974
= 35975 234
= 35974 0
+ 35486 35966
+ 0 35978
+ 749 35969
+ 8 35980
= 35981 11
= 35980 0
+ 35486 35965
+ 57 35984
+ 749 35968
+ 57 35986
= 35987 234
= 35986 0
spec 35722 35698 35723
subst 35989 35716 35498 35727 35990
refl 35985
law 35992
subst 35988 35984 35498 35991 35993
spec 35558 35965 35565
subst 35983 35985 35526 35994 35995
refl 35979
law 35997
subst 35982 35978 35526 35996 35998
spec 35729 35966 35730
subst 35977 35979 35527 35999 36000
subst 35977 35527 35500 35528 36001
refl 35973
law 36003
subst 35976 35972 35500 36002 36004
+ 35962 0
+ 57 35728
= 36006 36007
spec 34242 35689 34243
spec 36008 35966 36009
subst 35971 35973 35501 36005 36010
* 57 35959
* 234 35959
+ 36012 36013
* 57 35962
* 11812 35962
+ 36015 36016
= 36017 0
+ 35959 36013
+ 35962 36016
= 36020 36006
= 36016 0
+ 0 35494
+ 35959 36023
+ 8 35511
+ 35962 36025
= 36026 0
+ 35689 36023
+ 57 36028
+ 35693 36025
+ 57 36030
= 36031 234
= 36030 0
+ 35486 36023
+ 0 36034
+ 749 36025
+ 8 36036
= 36037 11
spec 35722 35494 35723
refl 36035
law 36040
subst 36038 36034 35698 36039 36041
spec 35729 36023 35730
subst 36033 36035 35965 36042 36043
refl 36029
law 36045
subst 36032 36028 35965 36044 36046
spec 36008 36023 36009
subst 36027 36029 35966 36047 36048
* 0 35959
+ 36012 36050
* 8 35962
+ 36015 36052
= 36053 0
+ 35959 36050
+ 35962 36052
= 36056 36006
= 36052 0
+ 58 35771
+ 32410 35773
= 36060 0
+ 0 35771
+ 8 35773
= 36063 11
refl 36062
law 36065
subst 36064 35771 35494 35780 36066
+ 0 35773
= 36060 36068
refl 36059
law 36070
subst 36069 58 0 32470 36071
subst 36061 36062 36023 36067 36072
spec 32477 35689 32478
subst 36058 36059 36023 36073 36074
refl 36055
law 36076
subst 36057 36050 36023 36075 36077
+ 0 36052
= 36053 36079
= 36015 0
+ 28665 35812
+ 28665 35814
= 36083 0
+ 57 35812
+ 57 35814
= 36086 234
refl 36085
law 36088
subst 36087 35812 35689 35841 36089
= 36083 35845
refl 36082
law 36092
subst 36091 28665 57 28728 36093
subst 36084 36085 35959 36090 36094
spec 34378 35689 34379
subst 36081 36082 35959 36095 36096
refl 36051
law 36098
subst 36080 36012 35959 36097 36099
subst 36054 36055 36024 36078 36100
spec 19410 35959 35868
subst 36022 36051 36024 36101 36102
subst 36022 36024 35966 36049 36103
refl 36019
law 36105
subst 36021 36013 35966 36104 36106
+ 0 36016
= 36017 36108
refl 36014
law 36110
subst 36109 36012 35959 36097 36111
subst 36018 36019 35967 36107 36112
* 35961 0
+ 61 19408
= 36114 36115
spec 19411 234 19412
spec 36116 35959 36117
subst 35964 36014 35967 36113 36118
subst 35964 35967 35501 36011 36119
* 199 0
s 36121
* 35958 36122
* 35961 35491
= 36124 36114
= 35491 0
+ 35689 57
+ 35693 57
= 36128 0
+ 57 35486
+ 0 36130
spec 33749 35486 33751
+ 35486 57
+ 0 36133
+ 749 57
+ 8 36135
= 36136 11
= 35556 35893
spec 18 35486 3500
spec 36138 57 36139
refl 36134
law 36141
subst 36137 36133 36130 36140 36142
spec 35729 57 35730
subst 36129 36134 36131 36143 36144
subst 36129 36131 35959 36132 36145
s 35689
= 0 36128
+ 35689 1
s 36149
+ 35693 1
s 36151
= 36152 199
add0 35689
law 36154
refl 36150
law 36156
subst 36153 36149 35689 36155 36157
addS 35689 1
law 36159
subst 36129 36150 36147 36158 36160
refl 36127
law 36162
subst 36148 36127 36147 36161 36163
= 35491 199
= 35490 0
* 234 0
* 11812 8
= 36168 0
+ 61 35486
+ 447 749
= 36171 35893
refl 36170
law 36173
subst 36172 61 0 9921 36174
spec 19410 0 35868
subst 36169 36170 35689 36175 36176
= 35490 70
refl 36121
law 36179
subst 36178 199 234 23115 36180
subst 36166 36167 35689 36177 36181
refl 36122
law 36183
subst 36165 36121 35689 36182 36184
subst 36126 36147 36127 36164 36185
subst 36126 36127 35959 36146 36186
refl 36123
law 36188
subst 36125 36122 35959 36187 36189
* 0 35491
= 35492 36191
s 199
= 24279 0
+ 234 57
+ 11812 57
= 36196 0
+ 57 20052
+ 57 22874
= 36199 234
refl 36198
law 36201
subst 36200 20052 234 23101 36202
spec 34241 57 34791
subst 36197 36198 35958 36203 36204
s 234
= 0 36196
+ 234 1
s 36208
+ 11812 1
s 36210
= 36211 199
add0 234
law 36213
refl 36209
law 36215
subst 36212 36208 234 36214 36216
addS 234 1
law 36218
subst 36197 36209 36206 36217 36219
refl 36195
law 36221
subst 36207 36195 36206 36220 36222
= 24279 199
refl 36193
law 36225
subst 36224 199 234 23115 36226
subst 36194 36206 36195 36223 36227
subst 36194 36195 35958 36205 36228
* 36193 36122
refl 36230
law 36231
subst 36192 36193 35958 36229 36232
subst 35493 36123 35960 36190 36233
subst 35493 35960 35501 36120 36234
subst 35493 35501 35504 35957 36235
subst 35489 199 8 24123 36236
mp 35482 35483 36237
intro 36238
mp 35479 3500 36239
intro 36240
gen 36241
mp 202 28519 36242
intro 36243
dne 36244
intro 36245
gen 36246
mp 757 35473 36247
intro 36248
imp 1777 734
imp 264 36250
all 36251
imp 36252 738
imp 36253 95
imp 36254 95
imp 264 36255
imp 36256 95
imp 36257 95
all 36258
imp 36259 95
imp 746 36260
all 36261
imp 1621 734
imp 264 36263
all 36264
imp 36265 206
imp 36266 95
imp 36267 95
imp 264 36268
imp 36269 95
imp 36270 95
all 36271
imp 36272 95
ind 746
= 65 174
imp 36275 95
all 36276
imp 36277 95
imp 1621 36278
imp 264 36279
all 36280
imp 108 95
imp 36281 36282
imp 36283 95
imp 36284 95
imp 521 36285
imp 36286 95
spec 36271 199 3500
mp 521 3500 34756
spec 24259 1 27268
mp 264 36290 3500
mp 1621 36291 3500
mp 1816 24251 36292
intro 36293
dne 36294
intro 36295
intro 36296
gen 36297
mp 36281 3500 36298
mp 108 36299 31745
intro 36300
mp 36284 36289 36301
intro 36302
mp 36287 36288 36303
intro 36304
mp 36273 36274 36305
imp 24419 734
imp 264 36307
all 36308
imp 36309 24150
imp 36310 95
imp 36311 95
imp 264 36312
imp 36313 95
imp 36314 95
all 36315
imp 36316 95
* 8 174
= 234 36318
imp 36319 95
all 36320
imp 36321 95
* 20 297
= 65 36323
imp 36324 95
all 36325
imp 36326 95
imp 1777 36327
imp 264 36328
all 36329
= 119 36318
imp 36331 95
all 36332
imp 36333 95
imp 36334 95
imp 36330 36335
imp 36336 95
imp 36337 95
imp 36322 36338
imp 36339 95
spec 36315 35935 3500
spec 701 9 28873
mp 264 36342 3500
mp 1773 36343 24453
mp 36322 3500 36344
= 0 174
imp 36346 95
= 76 118
imp 36348 95
all 36349
imp 36350 95
= 76 154
imp 36352 95
all 36353
imp 36354 95
imp 36351 36355
spec 715 0 3500
spec 714 8 36357
spec 36356 174 36358
imp 772 820
imp 264 36360
spec 36361 0 3500
mp 264 36362 3500
spec 717 20 8647
spec 215 174 34077
mp 1777 36365 3500
mp 36347 36366 3500
mp 367 36364 36367
mp 730 36363 36368
mp 734 36359 36369
mp 36327 3500 36370
intro 36371
= 70 36318
spec 36325 8 3500
= 3554 36323
subst 2372 0 174 3500 16501
* 0 297
= 355 36377
spec 72 174 3500
spec 36378 8 36379
subst 36375 174 0 36376 36380
mp 36373 36374 36381
intro 36382
mp 36327 3500 36383
intro 36384
mp 36347 36372 36385
intro 36386
dne 36387
intro 36388
intro 36389
gen 36390
mp 36330 3500 36391
= 11 36318
imp 36393 95
all 36394
imp 36395 95
spec 19889 0 19890
spec 26086 35935 36397
mp 127 36398 3500
spec 725 0 3500
spec 724 9 36400
mp 1773 36401 24453
mp 36396 36399 36402
mp 36334 36392 36403
intro 36404
mp 36337 36345 36405
intro 36406
mp 36340 36341 36407
intro 36408
intro 36409
mp 127 3500 3500
intro 36411
intro 36412
mp 739 3500 36413
intro 36414
dne 36415
mp 127 36410 36416
intro 36417
mp 737 3500 3500
intro 36419
intro 36420
mp 739 3500 36421
intro 36422
dne 36423
mp 737 36418 36424
intro 36425
mp 740 3500 3500
intro 36427
intro 36428
mp 742 3500 36429
intro 36430
dne 36431
mp 740 36426 36432
intro 36433
mp 742 3500 31108
intro 36435
dne 36436
mp 264 36434 36437
intro 36438
mp 743 36439 3500
mp 36317 3500 36440
intro 36441
gen 36442
mp 745 3500 36443
intro 36444
dne 36445
intro 36446
gen 36447
mp 36262 36306 36448
gen 36449
mp 748 36249 36450
intro 36451
+ 19344 0
= 36453 75
imp 36454 95
all 36455
imp 36456 95
= 28 19344
imp 36458 95
all 36459
imp 36460 95
= 119 19346
imp 36462 95
all 36463
imp 36464 95
= 19812 8
imp 36466 95
all 36467
imp 36468 95
imp 36469 127
imp 36465 36470
spec 26087 32410 26088
spec 36471 65 36472
= 8 32410
imp 320 127
spec 116 8 3500
spec 36475 32410 36476
= 0 19344
refl 32410
law 36479
subst 36478 32410 8 29028 36480
mp 36474 36477 36481
mp 36461 36473 36482
= 19812 154
imp 36484 95
all 36485
imp 36486 95
imp 264 36487
imp 26342 36488
all 26348
= 8011 154
imp 36491 95
all 36492
imp 36493 95
imp 114 36494
imp 11270 36495
all 36496
all 36497
spec 163 8 3500
spec 36498 8 36499
spec 36490 57 36500
spec 36489 0 36501
mp 31139 36502 31141
mp 264 36503 3500
mp 36457 36483 36504
intro 36505
gen 36506
gen 36507
mp 726 36452 36508
intro 36509
+ 22878 0
= 36511 22874
imp 36512 95
all 36513
imp 36514 95
= 29326 21
imp 36516 95
all 36517
imp 36518 95
imp 36519 8836
all 36520
spec 172 8 3500
spec 36521 0 36522
spec 170 57 36523
= 175 22874
imp 36525 95
all 36526
imp 36527 95
= 36511 174
imp 36529 95
all 36530
imp 36531 95
+ 17719 0
= 36533 297
imp 36534 95
all 36535
imp 36536 95
= 36533 8
imp 36538 95
all 36539
imp 36540 95
imp 17457 36541
imp 36537 36542
+ 17724 0
= 36544 20
imp 36545 95
all 36546
imp 36547 95
= 36544 8
imp 36549 95
all 36550
imp 36551 95
imp 114 36552
imp 36548 36553
all 36554
spec 131 22874 3500
spec 36555 9 36556
spec 36543 20052 36557
= 22874 9
imp 22880 36541
spec 116 22874 3500
spec 36560 9 36561
refl 9
law 36563
subst 36346 9 11812 22893 36564
subst 22880 11812 9 36565 22877
mp 36559 36562 36566
mp 36532 36558 36567
= 10 22874
imp 36569 95
all 36570
imp 36571 95
= 298 174
imp 36573 95
all 36574
imp 36575 95
imp 192 17457
imp 36576 36577
spec 28792 199 28793
spec 36578 20052 36579
mp 179 36580 3500
= 199 20052
spec 25159 20052 25160
subst 23102 20052 234 23101 23113
subst 23099 234 20052 36584 23115
mp 36582 36583 36585
mp 36572 36581 36586
mp 36528 36568 36587
mp 36515 36524 36588
intro 36589
gen 36590
gen 36591
mp 719 36510 36592
intro 36593
= 1938 243
imp 36595 95
all 36596
imp 36597 95
* 118 70
= 36599 75
spec 36596 70 3500
* 133 1817
= 36602 0
* 704 8
* 313 20
= 36605 3554
refl 36604
law 36607
subst 36606 704 20 3500 36608
= 0 36605
spec 23252 8 29218
subst 36610 36604 36599 36611 36608
subst 36603 36604 75 36609 36612
mp 36600 36601 36613
intro 36614
mp 36598 3500 36615
intro 36616
gen 36617
mp 707 3500 36618
intro 36619
dne 36620
intro 36621
gen 36622
gen 36623
gen 36624
mp 716 36594 36625
intro 36626
+ 28665 0
= 36628 75
imp 36629 95
all 36630
imp 36631 95
= 234 28665
imp 36633 95
all 36634
imp 36635 95
= 36628 8
imp 36637 95
all 36638
imp 36639 95
imp 36640 264
imp 36636 36641
spec 24260 28665 24261
spec 36642 65 36643
= 57 28665
imp 10142 264
spec 116 57 3500
spec 36646 28665 36647
= 0 28665
refl 28665
law 36650
subst 36649 28665 57 28728 36651
mp 36645 36648 36652
mp 36636 36644 36653
= 36628 154
imp 36655 95
all 36656
imp 36657 95
imp 264 36658
imp 238 36659
= 18358 313
imp 36661 95
all 36662
imp 36663 95
imp 114 36664
imp 768 36665
all 36666
spec 31976 8 31977
spec 36667 57 36668
spec 36660 0 36669
mp 695 36670 3500
mp 264 36671 3500
mp 36632 36654 36672
intro 36673
intro 36674
gen 36675
gen 36676
mp 703 36627 36677
intro 36678
= 275 3525
imp 36680 95
all 36681
imp 36682 95
+ 3530 133
= 20 36684
imp 36685 95
all 36686
imp 36687 95
imp 36688 95
imp 36683 36689
imp 36690 95
imp 36691 95
imp 3522 36692
imp 36693 95
imp 36694 95
imp 461 36695
imp 36696 95
imp 36697 95
all 36698
imp 36699 95
imp 36700 95
all 36701
imp 36702 95
imp 3550 110
imp 36703 36704
all 36705
all 36706
imp 689 36707
all 36708
= 275 448
imp 36710 95
all 36711
imp 36712 95
+ 453 133
= 20 36714
imp 36715 95
all 36716
imp 36717 95
imp 36718 95
imp 36713 36719
imp 36720 95
imp 36721 95
imp 1647 36722
imp 36723 95
imp 36724 95
imp 461 36725
imp 36726 95
imp 36727 95
all 36728
imp 36729 95
imp 36730 95
all 36731
imp 36732 95
imp 1658 110
imp 36733 36734
all 36735
all 36736
ind 689
imp 24181 514
spec 516 20 3500
spec 36739 0 36740
mp 1658 36741 3500
subst 2372 0 57 36742 16501
spec 36739 8 36740
mp 36733 36744 3500
subst 320 57 0 36743 36745
intro 36746
intro 36747
gen 36748
gen 36749
mp 36737 36738 36750
= 20 10442
imp 36752 95
imp 25015 36753
imp 36754 95
imp 36755 95
all 36756
imp 29565 24539
imp 36758 95
imp 36759 95
imp 461 36760
imp 36761 95
imp 36762 95
all 36763
imp 36764 95
imp 36765 95
all 36766
imp 36767 95
imp 27595 18743
imp 36769 95
imp 36770 95
imp 461 36771
imp 36772 95
imp 36773 95
all 36774
imp 36775 95
imp 36776 95
all 36777
imp 36778 95
imp 36779 28854
imp 36780 95
imp 36781 95
all 36782
imp 36783 95
imp 36768 36784
imp 24720 587
imp 36786 95
imp 36787 95
imp 461 36788
imp 36789 95
imp 36790 95
all 36791
imp 36792 95
imp 36793 95
all 36794
imp 36795 95
imp 24664 29084
imp 36797 95
imp 36798 95
all 36799
imp 36800 95
imp 36796 36801
all 36802
spec 660 118 3500
spec 36803 20 36804
spec 36785 8 36805
mp 36703 36806 3500
= 20 22852
imp 36808 95
imp 36779 36809
imp 36810 95
imp 36811 95
all 36812
= 275 19436
imp 36814 95
all 36815
imp 36816 95
+ 19441 133
= 20 36818
imp 36819 95
all 36820
imp 36821 95
imp 36822 95
imp 36817 36823
imp 36824 95
imp 36825 95
imp 29565 36826
imp 36827 95
imp 36828 95
imp 461 36829
imp 36830 95
imp 36831 95
all 36832
imp 36833 95
imp 36834 95
all 36835
imp 36836 95
imp 29659 19531
imp 36838 95
imp 36839 95
imp 461 36840
imp 36841 95
imp 36842 95
all 36843
imp 36844 95
imp 36845 95
all 36846
imp 36847 95
imp 27629 19479
imp 36849 95
imp 36850 95
imp 461 36851
imp 36852 95
imp 36853 95
all 36854
imp 36855 95
imp 36856 95
all 36857
imp 36858 95
imp 36859 29084
imp 36860 95
imp 36861 95
all 36862
imp 36863 95
imp 36848 36864
spec 29113 118 29114
spec 36865 8 36866
mp 36837 36867 3500
= 32272 0
mp 36808 3500 3500
intro 36870
intro 36871
mp 36810 3500 36872
intro 36873
dne 36874
subst 1245 20 22852 36875 16787
= 32272 22899
imp 27595 26143
imp 36878 95
imp 36879 95
imp 461 36880
imp 36881 95
imp 36882 95
all 36883
imp 36884 95
imp 36885 95
all 36886
imp 36887 95
= 1495 8031
imp 36889 95
all 36890
imp 36891 95
+ 8036 276
= 20 36893
imp 36894 95
all 36895
imp 36896 95
imp 36897 95
imp 36892 36898
imp 36899 95
imp 36900 95
imp 27629 36901
imp 36902 95
imp 36903 95
imp 461 36904
imp 36905 95
imp 36906 95
all 36907
imp 36908 95
imp 36909 95
all 36910
imp 36911 95
imp 36859 320
imp 36912 36913
imp 27994 110
imp 27671 36915
all 36916
spec 36917 8 3500
spec 36914 0 36918
= 118 1189
imp 36920 95
imp 36888 36921
mp 36888 3500 3500
intro 36923
intro 36924
mp 36922 3500 36925
intro 36926
dne 36927
mp 36888 36919 36928
mp 36779 3500 3500
intro 36930
intro 36931
mp 36810 3500 36932
intro 36933
dne 36934
mp 36779 36929 36935
refl 1189
law 36937
subst 36877 8 0 36936 36938
subst 36869 22852 20 36876 36939
mp 36920 3500 3500
intro 36941
intro 36942
mp 36922 3500 36943
intro 36944
dne 36945
subst 10126 1189 20 36940 36946
mp 17501 3500 36947
intro 36948
gen 36949
mp 36813 36868 36950
intro 36951
dne 36952
mp 40 3500 36953
intro 36954
gen 36955
mp 36757 36807 36956
intro 36957
dne 36958
intro 36959
intro 36960
gen 36961
gen 36962
intro 36963
gen 36964
mp 36709 36751 36965
gen 36966
mp 691 36679 36967
intro 36968
imp 36757 95
= 118 22852
imp 36971 95
imp 36779 36972
imp 36973 95
imp 36974 95
all 36975
imp 36976 95
s 12950
= 10 36978
imp 36979 95
all 36980
imp 36981 95
* 0 36978
+ 36983 8
= 118 36984
imp 36985 95
all 36986
imp 36987 95
imp 36988 95
imp 36982 36989
imp 36990 95
imp 36991 95
all 36992
imp 29730 95
all 36994
imp 36995 95
all 36996
spec 544 8 3500
spec 36997 0 36998
spec 542 118 36999
= 133 22899
imp 37001 95
imp 36859 37002
imp 37003 95
imp 37004 95
all 37005
imp 37006 95
spec 37005 0 3500
= 133 454
imp 37009 95
all 37010
imp 37011 95
imp 37012 95
imp 452 37013
imp 37014 95
= 466 389
imp 37016 95
all 37017
imp 37018 95
imp 37019 95
imp 387 37020
imp 37021 95
= 466 1114
imp 37023 95
all 37024
imp 37025 95
imp 37026 95
imp 1113 37027
imp 37028 95
imp 37022 37029
imp 1369 37030
all 37031
all 37032
= 175 1374
imp 37034 95
all 37035
imp 37036 95
+ 1379 20
= 133 37038
imp 37039 95
all 37040
imp 37041 95
imp 37042 95
imp 37037 37043
imp 37044 95
imp 37045 95
imp 37033 37046
imp 37047 95
imp 37048 95
imp 37015 37049
imp 37050 95
imp 37051 95
all 37052
imp 37053 95
spec 36777 20 3500
= 446 17788
imp 37056 95
all 37057
imp 37058 95
+ 29798 57
= 118 37060
imp 37061 95
all 37062
imp 37063 95
imp 37064 95
imp 37059 37065
imp 37066 95
* 470 133
s 37068
= 606 37069
imp 37070 95
all 37071
imp 37072 95
* 0 37069
+ 37074 604
= 276 37075
imp 37076 95
all 37077
imp 37078 95
imp 37079 95
imp 37073 37080
imp 37081 95
imp 1050 37082
imp 602 37083
all 37084
all 37085
imp 37086 36992
imp 37087 95
imp 37088 95
imp 37067 37089
imp 37090 95
spec 37052 8 3500
mp 37067 3500 3500
= 298 2048
imp 37094 95
all 37095
imp 37096 95
* 1778 276
s 37098
= 1109 37099
imp 37100 95
all 37101
imp 37102 95
* 0 37099
+ 37104 1107
= 466 37105
imp 37106 95
all 37107
imp 37108 95
imp 37109 95
imp 37103 37110
imp 37111 95
imp 30526 37112
imp 37097 37113
* 470 466
s 37115
= 1450 37116
imp 37117 95
all 37118
imp 37119 95
* 0 37116
+ 37121 1448
= 551 37122
imp 37123 95
all 37124
imp 37125 95
imp 37126 95
imp 37120 37127
imp 37128 95
imp 907 37129
imp 19511 37130
all 37131
spec 37132 8 3500
spec 37114 0 37133
= 2600 3515
imp 37135 95
all 37136
imp 37137 95
imp 17294 17457
imp 27029 37139
spec 28792 466 28793
spec 37140 546 37141
mp 602 37142 3500
spec 108 466 3500
mp 37138 37143 37144
mp 3519 37134 37145
mp 1050 37146 3500
intro 37147
intro 37148
gen 37149
gen 37150
mp 37086 3500 37151
mp 36991 37152 3500
intro 37153
mp 37088 37093 37154
intro 37155
mp 37091 37092 37156
intro 37157
mp 37054 37055 37158
intro 37159
mp 36779 3500 37160
* 3523 20
s 37162
= 469 37163
imp 37164 95
all 37165
imp 37166 95
* 0 37163
+ 37168 467
= 118 37169
imp 37170 95
all 37171
imp 37172 95
imp 37173 95
imp 37167 37174
imp 37175 95
= 275 37163
imp 37177 95
all 37178
imp 37179 95
+ 37168 133
= 118 37181
imp 37182 95
all 37183
imp 37184 95
imp 37185 95
imp 37180 37186
imp 37187 95
* 19434 118
s 37189
= 1495 37190
imp 37191 95
all 37192
imp 37193 95
* 0 37190
+ 37195 276
= 133 37196
imp 37197 95
all 37198
imp 37199 95
imp 37200 95
imp 37194 37201
imp 37202 95
= 10 37190
imp 37204 95
all 37205
imp 37206 95
+ 37195 8
= 133 37208
imp 37209 95
all 37210
imp 37211 95
imp 37212 95
imp 37207 37213
imp 37214 95
imp 37215 10126
imp 37203 37216
* 19515 133
s 37218
= 175 37219
imp 37220 95
all 37221
imp 37222 95
* 0 37219
+ 37224 20
= 276 37225
imp 37226 95
all 37227
imp 37228 95
imp 37229 95
imp 37223 37230
imp 37231 95
= 10 37219
imp 37233 95
all 37234
imp 37235 95
+ 37224 8
= 276 37237
imp 37238 95
all 37239
imp 37240 95
imp 37241 95
imp 37236 37242
imp 37243 95
imp 37244 110
imp 37232 37245
all 37246
imp 30526 110
imp 30514 37248
all 37249
all 37250
= 551 418
imp 37252 95
all 37253
imp 37254 95
imp 37255 95
imp 416 37256
imp 37257 95
= 551 430
imp 37259 95
all 37260
imp 37261 95
imp 37262 95
imp 429 37263
imp 37264 95
imp 37265 110
imp 37258 37266
all 37267
all 37268
all 37269
spec 443 20 3500
spec 37270 8 37271
spec 37251 274 37272
spec 37247 118 37273
spec 37217 22852 37274
mp 37188 37275 3500
= 2110 546
imp 37277 95
all 37278
imp 37279 95
* 546 118
s 37281
= 10 37282
imp 37283 95
all 37284
imp 37285 95
* 0 37282
+ 37287 8
= 133 37288
imp 37289 95
all 37290
imp 37291 95
imp 37292 95
imp 37286 37293
imp 37294 95
= 554 37190
imp 37296 95
all 37297
imp 37298 95
+ 37195 552
= 133 37300
imp 37301 95
all 37302
imp 37303 95
imp 37304 95
imp 37299 37305
imp 37306 95
imp 37295 37307
imp 37280 37308
imp 3519 37083
all 37310
spec 37311 133 3500
spec 37309 0 37312
spec 98 274 3500
mp 19507 37313 37314
mp 36991 37315 3500
mp 37176 37276 37316
mp 36971 37161 37317
intro 37318
mp 36974 37008 37319
intro 37320
mp 37007 3500 37321
intro 37322
gen 37323
mp 36993 37000 37324
intro 37325
dne 37326
intro 37327
mp 586 3500 3500
intro 37329
intro 37330
mp 588 3500 37331
intro 37332
dne 37333
mp 586 37328 37334
intro 37335
mp 570 3500 3500
intro 37337
intro 37338
mp 588 3500 37339
intro 37340
dne 37341
mp 570 37336 37342
intro 37343
mp 589 3500 3500
intro 37345
intro 37346
mp 591 3500 37347
intro 37348
dne 37349
mp 589 37344 37350
intro 37351
mp 591 3500 30416
intro 37353
dne 37354
mp 461 37352 37355
intro 37356
mp 592 37357 3500
mp 36977 3500 37358
intro 37359
gen 37360
mp 594 3500 37361
intro 37362
dne 37363
mp 36970 3500 37364
intro 37365
gen 37366
mp 597 3500 37367
intro 37368
dne 37369
intro 37370
gen 37371
gen 37372
gen 37373
mp 661 36969 37374
intro 37375
imp 405 95
all 37377
+ 855 8
= 37379 20
imp 37380 95
all 37381
imp 37382 95
imp 37383 95
imp 429 37384
imp 37385 95
imp 37386 95
all 37387
imp 37388 95
* 199 8
spec 533 37390 3500
spec 37389 20 37391
imp 437 95
all 37393
imp 37394 95
spec 37393 0 3500
= 37379 276
imp 37397 95
all 37398
imp 37399 95
imp 37400 95
imp 429 37401
imp 37402 95
imp 37403 437
* 785 0
+ 37405 8
= 37406 466
imp 37407 95
all 37408
imp 37409 95
imp 37410 95
imp 29596 37411
imp 37412 95
imp 37413 29605
all 37414
= 398 551
imp 37416 95
all 37417
imp 37418 95
imp 37419 95
imp 387 37420
imp 37421 95
= 551 389
imp 37423 95
all 37424
imp 37425 95
imp 37426 95
imp 387 37427
imp 37428 95
imp 37422 37429
all 37430
all 37431
spec 538 118 3500
spec 37432 20 37433
spec 37415 8 37434
spec 37404 0 37435
mp 405 37436 3500
mp 396 37396 37437
intro 37438
mp 37395 3500 37439
intro 37440
gen 37441
mp 37378 37392 37442
intro 37443
dne 37444
gen 37445
gen 37446
gen 37447
mp 545 37376 37448
intro 37449
mp 387 3500 3500
intro 37451
intro 37452
mp 404 3500 37453
intro 37454
dne 37455
mp 387 3500 37456
mp 402 3500 3500
intro 37458
intro 37459
mp 404 3500 37460
intro 37461
dne 37462
spec 420 0 3500
+ 31851 20
= 37465 45
= 855 417
spec 72 383 3500
spec 37467 0 37468
refl 398
law 37470
subst 37466 397 388 37469 37471
= 0 37465
subst 37473 398 133 3500 37471
subst 10375 398 389 37472 37474
mp 390 37464 37475
intro 37476
mp 422 3500 37477
intro 37478
gen 37479
mp 401 37463 37480
intro 37481
dne 37482
mp 393 37457 37483
intro 37484
intro 37485
gen 37486
gen 37487
gen 37488
gen 37489
mp 539 37450 37490
intro 37491
= 368 174
imp 37493 95
all 37494
imp 37495 95
imp 37496 95
imp 367 37497
imp 37498 95
imp 37499 95
all 37500
imp 37501 95
imp 532 37502
all 37503
= 28526 1
imp 37505 95
all 37506
imp 37507 95
imp 37508 95
imp 17433 37509
imp 37510 95
imp 37511 95
all 37512
imp 37513 95
ind 532
+ 64 1
= 37516 1
imp 37517 95
all 37518
imp 37519 95
imp 37520 95
imp 521 37521
imp 37522 95
spec 37512 1 3500
* 199 1
+ 37525 1
= 37526 1
spec 37518 1 3500
* 9 1
+ 37529 1
= 37530 0
mul0 199
law 37532
add0 37525
law 37534
subst 37531 37525 1 37533 37535
mp 37527 37528 37536
intro 37537
mp 37520 36289 37538
intro 37539
mp 37523 37524 37540
intro 37541
mp 37514 37515 37542
+ 285 8
= 37544 297
imp 37545 95
all 37546
imp 37547 95
imp 37548 95
imp 28541 37549
imp 37550 95
imp 37551 95
all 37552
imp 37553 95
mp 526 3500 3500
intro 37555
intro 37556
mp 528 3500 37557
intro 37558
dne 37559
+ 34920 8
= 37561 274
imp 37562 95
all 37563
imp 37564 95
imp 37565 95
imp 28556 37566
imp 37567 95
imp 37568 95
all 37569
imp 37570 95
= 9 297
imp 37572 95
= 29831 274
imp 37574 95
all 37575
imp 37576 95
+ 285 174
= 37578 297
imp 37579 95
all 37580
imp 37581 95
imp 37582 95
imp 37577 37583
imp 37584 95
spec 37569 9 3500
imp 11799 95
= 1779 8
imp 37588 95
all 37589
imp 37590 95
imp 37587 37591
imp 17457 37592
spec 216 9 3500
spec 37593 297 37594
mp 31147 37595 3500
mp 37573 37596 3500
mp 37577 3500 37597
+ 355 9
= 37599 174
spec 37580 0 3500
+ 282 174
= 37602 0
s 368
+ 282 20
s 37605
= 37606 199
refl 37604
law 37608
subst 37607 368 20 3500 37609
addS 355 8
law 37611
subst 37603 37604 174 37610 37612
mp 37600 37601 37613
intro 37614
mp 37582 37598 37615
intro 37616
mp 37585 37586 37617
intro 37618
mp 37571 3500 37619
intro 37620
+ 285 1
= 37622 297
imp 37623 95
all 37624
imp 37625 95
imp 37626 95
imp 31951 37627
imp 37628 95
spec 37569 1 3500
spec 521 118 3500
mp 31951 3500 37631
* 297 199
+ 37633 1
= 37634 174
spec 37624 199 3500
* 274 9
+ 37637 1
= 37638 0
+ 355 297
+ 282 274
= 37641 0
+ 70 0
+ 70 174
= 37643 37644
= 0 274
subst 36346 9 297 3500 36564
subst 37646 297 9 37647 26558
+ 64 9
refl 37649
law 37650
subst 37645 9 297 37648 37651
subst 37642 37599 174 37613 37652
mulS 297 0
law 37654
add0 37633
law 37656
subst 37639 37633 37640 37655 37657
subst 37639 37640 174 37653 37658
mp 37635 37636 37659
intro 37660
mp 37626 37632 37661
intro 37662
mp 37629 37630 37663
intro 37664
mp 37571 3500 37665
intro 37666
mp 37573 37621 37667
intro 37668
dne 37669
mp 37571 3500 37670
intro 37671
gen 37672
mp 525 37560 37673
intro 37674
dne 37675
intro 37676
mp 367 3500 3500
intro 37678
intro 37679
mp 528 3500 37680
intro 37681
dne 37682
mp 367 37677 37683
mp 37554 3500 37684
intro 37685
gen 37686
mp 531 3500 37687
intro 37688
dne 37689
intro 37690
gen 37691
mp 37504 37543 37692
gen 37693
mp 534 37492 37694
intro 37695
gen 28433
mp 522 37696 37697
intro 37698
= 275 17788
imp 37700 95
all 37701
imp 37702 95
+ 29798 133
= 118 37704
imp 37705 95
all 37706
imp 37707 95
imp 37708 95
imp 37703 37709
imp 37710 95
imp 29806 2390
imp 37711 37712
= 175 17710
imp 37714 95
all 37715
imp 37716 95
+ 29764 20
= 133 37718
imp 37719 95
all 37720
imp 37721 95
imp 37722 95
imp 37717 37723
imp 37724 95
= 10 17710
imp 37726 95
all 37727
imp 37728 95
+ 29764 8
= 133 37730
imp 37731 95
all 37732
imp 37733 95
imp 37734 95
imp 37729 37735
imp 37736 95
imp 37737 110
imp 37725 37738
all 37739
= 466 418
imp 37741 95
all 37742
imp 37743 95
imp 37744 95
imp 416 37745
imp 37746 95
= 466 430
imp 37748 95
all 37749
imp 37750 95
imp 37751 95
imp 429 37752
imp 37753 95
imp 37754 110
imp 37747 37755
all 37756
all 37757
all 37758
spec 443 8 3500
spec 37759 0 37760
spec 441 1 37761
spec 37740 20 37762
spec 37713 57 37763
mp 501 37764 3500
mp 461 37765 3500
intro 37766
mp 501 3500 3500
intro 37768
intro 37769
mp 503 3500 37770
intro 37771
dne 37772
mp 501 37767 37773
intro 37774
mp 489 3500 3500
intro 37776
intro 37777
mp 503 3500 37778
intro 37779
dne 37780
mp 489 37775 37781
intro 37782
mp 504 3500 3500
intro 37784
intro 37785
mp 506 3500 37786
intro 37787
dne 37788
mp 504 37783 37789
intro 37790
mp 506 3500 30416
intro 37792
dne 37793
mp 461 37791 37794
intro 37795
mp 507 37796 3500
mp 2634 3500 37797
intro 37798
gen 37799
mp 509 3500 37800
intro 37801
dne 37802
mp 2652 3500 37803
intro 37804
gen 37805
mp 512 3500 37806
intro 37807
dne 37808
intro 37809
gen 37810
gen 37811
mp 517 37699 37812
intro 37813
+ 855 20
= 37815 276
imp 37816 95
all 37817
imp 37818 95
imp 37819 95
imp 416 37820
imp 37821 95
+ 32002 118
= 37823 466
imp 37824 95
all 37825
imp 37826 95
imp 37827 95
imp 31832 37828
imp 37829 95
= 10 31219
imp 37831 95
all 37832
imp 37833 95
+ 32002 8
= 37835 466
imp 37836 95
all 37837
imp 37838 95
imp 37839 95
imp 37834 37840
imp 37841 95
imp 37842 320
imp 37830 37843
+ 32014 20
= 37845 551
imp 37846 95
all 37847
imp 37848 95
imp 37849 95
imp 31254 37850
imp 37851 95
= 10 31250
imp 37853 95
all 37854
imp 37855 95
+ 32014 8
= 37857 551
imp 37858 95
all 37859
imp 37860 95
imp 37861 95
imp 37856 37862
imp 37863 95
imp 37864 110
imp 37852 37865
all 37866
= 356 603
imp 37868 95
all 37869
imp 37870 95
imp 37871 95
imp 354 37872
imp 37873 95
= 368 603
imp 37875 95
all 37876
imp 37877 95
imp 37878 95
imp 367 37879
imp 37880 95
imp 37881 110
imp 37874 37882
all 37883
all 37884
spec 380 133 3500
spec 37885 382 37886
spec 37867 8 37887
spec 37844 0 37888
+ 31224 8
= 466 37890
imp 37891 95
all 37892
imp 37893 95
imp 37894 95
imp 37834 37895
imp 37896 95
imp 37897 37842
+ 32036 8
= 37899 551
imp 37900 95
all 37901
imp 37902 95
imp 37903 95
imp 898 37904
imp 37905 95
imp 907 37906
all 37907
= 603 389
imp 37909 95
all 37910
imp 37911 95
imp 37912 95
imp 387 37913
imp 37914 95
= 398 603
imp 37916 95
all 37917
imp 37918 95
imp 37919 95
imp 387 37920
imp 37921 95
imp 37915 37922
all 37923
all 37924
spec 409 133 3500
spec 37925 118 37926
spec 37908 20 37927
spec 37898 8 37928
mp 425 37929 3500
mp 37822 37889 37930
spec 37898 0 37928
mp 437 37932 3500
mp 37403 37931 37933
intro 37934
intro 37935
gen 37936
gen 37937
gen 37938
gen 37939
gen 37940
mp 444 37814 37941
intro 37942
mp 395 3500 37453
intro 37944
dne 37945
mp 387 3500 37946
spec 37817 0 3500
= 37465 0
subst 37949 389 133 31775 37472
mp 399 37948 37950
intro 37951
mp 37819 3500 37952
intro 37953
gen 37954
mp 392 31768 37955
intro 37956
dne 37957
mp 402 37947 37958
intro 37959
intro 37960
gen 37961
gen 37962
gen 37963
gen 37964
mp 410 37943 37965
intro 37966
imp 287 95
all 37968
= 283 37605
= 17720 23840
imp 37971 17521
= 23495 16
imp 37973 11113
all 37974
spec 49 118 3500
spec 37975 20 37976
spec 37972 282 37977
+ 12950 133
= 37979 0
+ 34920 118
+ 12950 118
= 37981 37982
spec 19298 0 19299
= 298 277
imp 37985 95
all 37986
imp 37987 95
= 275 546
imp 37989 95
all 37990
imp 37991 95
+ 623 118
= 37993 466
+ 34920 133
= 37995 466
imp 37996 210
imp 37994 37997
imp 37992 37998
= 1495 3515
imp 38000 95
all 38001
imp 38002 95
+ 1373 133
= 38004 551
* 546 0
+ 38006 276
= 38007 551
imp 38008 210
imp 38005 38009
imp 38003 38010
all 38011
= 2110 2048
imp 38013 95
all 38014
imp 38015 95
+ 18728 276
= 38017 603
* 3515 0
+ 38019 20
= 38020 603
imp 38021 210
imp 38018 38022
imp 38016 38023
all 38024
all 38025
= 275 2111
imp 38027 95
all 38028
imp 38029 95
+ 8030 118
= 38031 1026
* 2048 0
+ 38033 20
= 38034 1026
imp 38035 210
imp 38032 38036
imp 38030 38037
all 38038
all 38039
all 38040
= 283 1447
= 286 1447
imp 38043 210
imp 38042 38044
imp 281 38045
all 38046
all 38047
all 38048
all 38049
spec 295 276 3500
spec 38050 133 38051
spec 38041 20 38052
spec 38026 118 38053
spec 38012 0 38054
spec 37999 8 38055
mp 37988 38056 3500
mp 287 38057 3500
mp 284 38058 3500
mp 114 37984 38059
= 1495 546
imp 38061 95
all 38062
imp 38063 95
= 37979 466
= 37981 466
imp 38066 730
imp 38065 38067
imp 38064 38068
= 2110 3515
imp 38070 95
all 38071
imp 38072 95
+ 1373 276
= 38074 551
+ 38006 133
= 38076 551
imp 38077 210
imp 38075 38078
imp 38073 38079
all 38080
= 4424 2048
imp 38082 95
all 38083
imp 38084 95
+ 18728 466
= 38086 603
imp 38087 38022
imp 38085 38088
all 38089
all 38090
spec 38041 118 38052
spec 38091 20 38092
spec 38081 8 38093
spec 38069 0 38094
mp 281 38095 3500
mp 284 38096 3500
mp 287 38097 3500
mp 210 38060 38098
subst 1264 8 0 38099 13084
subst 2372 0 8 38100 16501
refl 37605
law 38102
subst 37983 8 0 38101 38103
= 0 37993
refl 286
law 38106
subst 38105 286 276 3500 38107
subst 13173 286 37605 38104 38108
subst 37980 276 37605 38109 3500
mp 37970 37978 38110
mp 17501 3500 38111
intro 38112
gen 38113
mp 37969 3500 38114
intro 38115
dne 38116
mp 40 3500 38117
intro 38118
gen 38119
mp 359 3500 38120
intro 38121
dne 38122
intro 38123
mp 372 3500 3500
intro 38125
intro 38126
mp 374 3500 38127
intro 38128
dne 38129
mp 372 38124 38130
intro 38131
mp 374 3500 37680
intro 38133
dne 38134
mp 367 38132 38135
intro 38136
mp 375 38137 3500
intro 38138
mp 360 3500 3500
intro 38140
intro 38141
mp 362 3500 38142
intro 38143
dne 38144
mp 360 38139 38145
intro 38146
intro 28572
intro 38148
mp 362 3500 38149
intro 38150
dne 38151
mp 354 38147 38152
intro 38153
mp 363 38154 3500
intro 38155
intro 38156
gen 38157
gen 38158
gen 38159
gen 38160
mp 381 37967 38161
intro 38162
mp 238 26968 16559
mp 768 22635 16613
imp 17501 193
= 25403 466
imp 38167 95
imp 7997 38168
imp 38169 95
imp 17521 321
imp 38171 95
imp 38170 38172
imp 27002 38173
spec 27025 20 27079
spec 38174 0 38175
mp 26993 38176 3500
mp 1973 38177 3500
mp 38166 38178 28275
intro 38179
dne 38180
intro 38181
mp 1970 38182 23432
intro 38183
mp 312 38184 23437
intro 38185
mp 1973 38186 3500
mp 17501 3500 38187
intro 38188
gen 38189
mp 1975 38165 38190
intro 38191
dne 38192
intro 38193
mp 245 38194 27137
intro 38195
mp 242 38196 27145
intro 38197
mp 248 38198 3500
mp 40 3500 38199
intro 38200
gen 38201
mp 250 38164 38202
intro 38203
dne 38204
mp 110 3500 38205
intro 38206
mp 332 3500 3500
intro 38208
intro 38209
mp 343 3500 38210
intro 38211
dne 38212
mp 231 38213 3500
subst 2372 0 1 38214 16501
mp 233 3500 3500
intro 38216
intro 38217
mp 254 3500 38218
intro 38219
dne 38220
mp 231 38221 3500
subst 320 1 0 38215 38222
mp 110 3500 38223
intro 38224
mp 7855 38207 38225
intro 38226
dne 38227
intro 38228
intro 38229
gen 38230
gen 38231
gen 38232
gen 38233
mp 350 38163 38234
intro 38235
= 276 199
imp 38237 95
all 38238
spec 265 133 3500
imp 1524 264
imp 31951 38241
spec 24260 174 24261
spec 38242 133 38243
spec 28430 20 28431
mp 16552 38245 16554
mp 24413 38244 38246
intro 27092
intro 38248
mp 307 3500 38249
intro 38250
dne 38251
mp 302 38247 38252
mp 1425 38240 38253
= 133 20
imp 319 95
imp 38255 38256
imp 38257 95
* 199 133
+ 38259 118
= 38260 466
imp 38261 95
imp 4290 38262
imp 38263 95
* 199 20
+ 38265 8
= 38266 466
imp 38267 95
imp 179 38268
imp 38269 95
spec 17133 20 17134
+ 33863 20
= 38272 551
+ 64 133
= 38274 551
imp 38275 772
imp 38273 38276
imp 36576 38277
= 275 297
imp 38279 95
all 38280
imp 38281 95
+ 35002 118
= 38283 603
+ 11952 276
= 38285 603
imp 38286 210
imp 38284 38287
imp 38282 38288
all 38289
= 1495 274
imp 38291 95
all 38292
imp 38293 95
+ 25282 133
= 38295 1026
= 356 1026
imp 38297 210
imp 38296 38298
imp 38294 38299
all 38300
all 38301
= 283 2102
= 286 2102
imp 38304 210
imp 38303 38305
imp 281 38306
all 38307
all 38308
all 38309
all 38310
spec 295 466 3500
spec 38311 0 38312
spec 38049 8 38313
spec 38302 118 38314
spec 38290 20 38315
spec 38278 133 38316
mp 179 38317 3500
mp 38267 38318 3500
mp 38261 38319 3500
mp 11270 38271 38320
= 1495 174
imp 38322 95
all 38323
imp 38324 95
+ 31793 133
= 38326 551
+ 64 20
= 38328 551
imp 38329 17131
imp 38327 38330
imp 38325 38331
= 2110 297
imp 38333 95
all 38334
imp 38335 95
+ 35002 276
= 38337 603
+ 11952 118
= 38339 603
imp 38340 210
imp 38338 38341
imp 38336 38342
all 38343
= 4424 274
imp 38345 95
all 38346
imp 38347 95
+ 25282 466
= 38349 1026
imp 38350 38298
imp 38348 38351
all 38352
all 38353
spec 38049 118 38313
spec 38354 8 38355
spec 38344 133 38356
spec 38332 20 38357
mp 4290 38358 3500
mp 38261 38359 3500
mp 38267 38360 3500
mp 19833 38321 38361
mp 38255 3500 38362
+ 38259 8
= 38260 38364
= 17720 45
imp 38366 38255
spec 37975 8 37976
spec 38367 38259 38368
= 38326 0
= 38272 38328
subst 2757 133 20 38362 19934
refl 38266
law 38373
subst 38371 20 133 38372 38374
= 0 38272
subst 38376 38266 466 3500 38374
subst 16350 38266 38364 38375 38377
subst 38370 466 38364 38378 3500
mp 38365 38369 38379
mp 319 38363 38380
intro 38381
intro 38382
mp 38267 3500 3500
intro 38384
intro 38385
mp 38269 3500 38386
intro 38387
dne 38388
mp 38267 38383 38389
intro 38390
mp 179 3500 3500
intro 38392
intro 38393
mp 38269 3500 38394
intro 38395
dne 38396
mp 179 38391 38397
intro 38398
+ 650 20
= 38400 551
imp 38401 95
imp 17457 38402
imp 38403 95
subst 38404 276 199 3500 3500
mp 38270 38399 38405
intro 38406
mp 38261 3500 3500
intro 38408
intro 38409
mp 38263 3500 38410
intro 38411
dne 38412
mp 38261 38407 38413
intro 38414
mp 4290 3500 3500
intro 38416
intro 38417
mp 38263 3500 38418
intro 38419
dne 38420
mp 4290 38415 38421
intro 38422
+ 22852 133
= 38424 551
imp 38425 95
imp 17671 38426
imp 38427 95
subst 38428 276 199 3500 3500
mp 38264 38423 38429
mp 38258 3500 38430
intro 38431
gen 38432
mp 38239 38254 38433
intro 38434
dne 38435
intro 38436
intro 38437
gen 38438
gen 38439
gen 38440
gen 38441
gen 38442
gen 38443
mp 331 38236 38444
intro 38445
s 37979
+ 38447 0
= 38448 37979
imp 38449 95
all 38450
imp 38451 95
spec 187 283 3500
+ 37993 0
= 38454 37979
imp 38455 95
all 38456
imp 38457 95
= 38448 37993
imp 38459 95
all 38460
imp 38461 95
+ 37281 276
s 38463
+ 38464 0
+ 25515 133
= 38465 38466
imp 38467 95
all 38468
imp 38469 95
+ 38466 0
= 38471 8
imp 38472 95
all 38473
imp 38474 95
= 38465 8
imp 38476 95
all 38477
imp 38478 95
imp 38475 38479
imp 38470 38480
* 3515 133
+ 38482 466
s 38483
+ 38484 0
= 38485 20
imp 38486 95
all 38487
imp 38488 95
= 38485 8
imp 38490 95
all 38491
imp 38492 95
imp 114 38493
imp 38489 38494
all 38495
s 283
spec 131 38497 3500
spec 38496 286 38498
spec 38481 283 38499
+ 12950 277
+ 38501 0
= 38502 37993
imp 38503 95
all 38504
imp 38505 95
= 38448 38501
imp 38507 95
all 38508
imp 38509 95
+ 37281 546
= 38465 38511
imp 38512 95
all 38513
imp 38514 95
+ 38511 0
= 38516 8
imp 38517 95
all 38518
imp 38519 95
imp 38520 38479
imp 38515 38521
spec 38496 37641 38498
spec 38522 286 38523
+ 12950 274
+ 38525 0
= 38526 38501
imp 38527 95
all 38528
imp 38529 95
= 38448 38525
imp 38531 95
all 38532
imp 38533 95
+ 37281 277
= 38465 38535
imp 38536 95
all 38537
imp 38538 95
+ 38535 0
= 38540 8
imp 38541 95
all 38542
imp 38543 95
imp 38544 38479
imp 38539 38545
+ 282 297
spec 38496 38547 38498
spec 38546 37641 38548
= 38497 38547
= 38447 0
imp 38551 38479
spec 116 38497 3500
spec 38552 38547 38553
= 0 38525
addS 282 118
law 38556
refl 38547
law 38558
subst 38555 38547 38497 38557 38559
mp 38550 38554 38560
mp 38534 38549 38561
= 12951 12950
imp 38563 95
all 38564
imp 38565 95
+ 37281 0
= 38567 37281
imp 38568 95
all 38569
imp 38570 95
+ 37281 8
= 38540 38572
imp 38573 95
all 38574
imp 38575 95
imp 17671 38576
imp 38571 38577
+ 38482 0
= 38579 38482
imp 38580 95
all 38581
imp 38582 95
+ 38482 20
+ 38584 0
+ 38482 8
= 38585 38586
imp 38587 95
all 38588
imp 38589 95
imp 114 38590
imp 38583 38591
all 38592
+ 30278 0
= 38594 118
imp 38595 95
all 38596
imp 38597 95
+ 30278 20
+ 38599 0
= 38600 141
imp 38601 95
all 38602
imp 38603 95
imp 114 38604
imp 38598 38605
all 38606
all 38607
spec 150 282 3500
spec 38608 282 38609
spec 38593 297 38610
spec 38578 274 38611
spec 98 282 3500
mp 38566 38612 38613
mp 281 38614 3500
mp 38530 38562 38615
mp 38510 38524 38616
+ 623 0
= 38618 37993
imp 38619 95
all 38620
imp 38621 95
= 38502 623
imp 38623 95
all 38624
imp 38625 95
= 38516 25515
imp 38627 95
all 38628
imp 38629 95
= 25516 8
imp 38631 95
all 38632
imp 38633 95
imp 38634 38520
imp 38630 38635
+ 38482 3515
+ 38637 0
= 38638 20
imp 38639 95
all 38640
imp 38641 95
= 38638 8
imp 38643 95
all 38644
imp 38645 95
imp 114 38646
imp 38642 38647
all 38648
spec 131 37641 3500
spec 38649 285 38650
spec 38636 286 38651
* 277 174
+ 38653 0
= 38654 623
imp 38655 95
all 38656
imp 38657 95
= 38502 38653
imp 38659 95
all 38660
imp 38661 95
* 546 297
= 38516 38663
imp 38664 95
all 38665
imp 38666 95
+ 38663 0
= 38668 8
imp 38669 95
all 38670
imp 38671 95
imp 38672 38520
imp 38667 38673
spec 38649 37637 38650
spec 38674 285 38675
= 37641 37637
= 38501 0
imp 38678 38520
spec 116 37641 3500
spec 38679 37637 38680
= 0 38653
mulS 274 8
law 38683
refl 37637
law 38685
subst 38682 37637 37641 38684 38686
mp 38677 38681 38687
mp 38662 38676 38688
= 38668 1373
imp 38690 95
all 38691
imp 38692 95
imp 17457 38693
imp 37280 38694
= 4424 3515
imp 38696 95
all 38697
imp 38698 95
= 25529 18728
imp 38700 95
all 38701
imp 38702 95
imp 114 38703
imp 38699 38704
all 38705
= 2049 118
imp 38707 95
all 38708
imp 38709 95
* 2048 20
+ 38711 0
= 38712 154
imp 38713 95
all 38714
imp 38715 95
imp 114 38716
imp 38710 38717
all 38718
all 38719
spec 163 274 3500
spec 38720 274 38721
spec 38706 9 38722
spec 38695 0 38723
mp 19507 38724 37314
mp 192 38725 3500
mp 38658 38689 38726
mp 38626 38652 38727
= 286 286
spec 38620 20 3500
mp 38729 38730 38107
intro 38731
mp 38622 38728 38732
mp 38506 38617 38733
mp 38462 38500 38734
= 286 283
= 37993 0
imp 38737 38475
spec 116 286 3500
spec 38738 283 38739
= 0 37979
refl 283
law 38742
subst 38741 283 276 3500 38743
subst 38737 276 283 38744 3500
mp 38736 38740 38745
mp 38458 38735 38746
mp 38452 38453 38747
intro 38748
mp 192 38749 26477
intro 38750
dne 38751
intro 38752
intro 38753
intro 38754
gen 38755
gen 38756
gen 38757
gen 38758
gen 38759
gen 38760
mp 296 38446 38761
intro 38762
imp 2372 95
spec 215 8 34077
imp 738 730
spec 212 8 3500
spec 38766 0 38767
mp 206 38768 3500
mp 210 38765 38769
spec 36475 0 36476
subst 2372 0 8 3500 16501
mp 110 38771 38772
mp 114 3500 38773
intro 38774
mp 38764 38770 38775
intro 38776
gen 38777
gen 38778
mp 273 38763 38779
intro 38780
mp 198 24065 28409
intro 38782
gen 38783
mp 266 38781 38784
intro 38785
mp 233 3500 28440
spec 249 0 3500
mp 230 38788 3500
intro 38789
intro 38790
mp 252 38787 38791
intro 38792
intro 38793
gen 38794
gen 38795
gen 38796
gen 38797
mp 260 38786 38798
intro 38799
spec 28792 0 28793
spec 17459 8 38801
spec 30108 0 30109
mp 114 38803 3500
mp 193 38804 3500
mp 192 38802 38805
mp 210 38806 3500
mp 28774 28775 38807
intro 38808
dne 38809
intro 38810
intro 38811
gen 38812
gen 38813
mp 221 38800 38814
intro 38815
spec 1570 0 3500
+ 274 8
= 38818 0
= 0 139
refl 141
law 38821
subst 38820 141 20 3500 38822
subst 1245 20 141 38823 16787
= 38818 134
+ 57 23840
+ 118 199
+ 133 9
= 0 38828
= 38828 0
+ 133 11812
= 38831 0
+ 57 11217
= 38833 234
spec 17721 0 17722
refl 29306
law 38836
subst 38834 119 23840 38835 38837
+ 133 234
+ 57 134
= 38839 38840
spec 32794 57 32795
spec 38841 0 38842
subst 38832 29306 38826 38838 38843
= 38828 134
refl 38827
law 38846
subst 38845 199 234 23115 38847
subst 38830 29305 38826 38844 38848
subst 38829 38827 38826 38849 38847
+ 9175 0
+ 10127 8
= 38852 0
+ 10127 0
= 38854 38840
spec 34242 118 34243
spec 38855 0 38856
subst 38853 29306 38826 38838 38857
= 38818 16
refl 298
law 38860
subst 38859 297 9175 17747 38861
subst 38819 38851 38826 38858 38862
subst 38819 38826 38827 38850 38863
subst 38825 199 8 24123 38864
subst 38819 141 20 38824 38865
mp 1517 38817 38866
intro 38867
mp 1572 3500 38868
intro 38869
gen 38870
mp 202 24066 38871
intro 38872
dne 38873
mp 1520 3500 38874
intro 38875
= 118 119
subst 38877 1 0 24195 29063
subst 2390 28 8 3500 38878
mp 40 3500 38879
intro 38880
dne 38881
mp 1520 3500 38882
intro 38883
mp 198 38876 38884
intro 38885
dne 38886
mp 1520 3500 38887
intro 38888
gen 38889
mp 113 3500 38890
intro 38891
dne 38892
intro 38893
intro 38894
gen 38895
gen 38896
mp 217 38816 38897
intro 38898
= 11 174
imp 38900 95
all 38901
imp 38902 95
imp 1303 38903
all 38904
imp 212 38905
all 38906
imp 103 95
imp 38908 1621
all 38909
ind 212
mp 103 3500 8669
intro 38912
dne 38913
intro 38914
gen 38915
mp 38910 38911 38916
= 28 297
imp 38918 95
all 38919
imp 38920 95
spec 181 0 3500
spec 180 20 38922
imp 24150 772
spec 38924 0 3500
imp 940 4290
spec 181 20 3500
spec 38926 0 38927
mp 127 38928 3500
subst 1524 199 8 24123 38929
mp 1520 3500 38930
intro 38931
mp 738 38925 38932
mp 730 38923 38933
subst 24419 199 8 24123 38934
mp 38921 3500 38935
intro 38936
gen 38937
mp 202 24066 38938
intro 38939
dne 38940
mp 38903 3500 38941
intro 38942
spec 103 9 3500
subst 1777 1 0 24195 38944
mp 38903 3500 38945
intro 38946
mp 198 38943 38947
intro 38948
dne 38949
intro 38950
gen 38951
intro 38952
gen 38953
mp 38907 38917 38954
mp 213 38899 38955
intro 38956
= 199 1
imp 38958 95
= 9 199
imp 38960 95
all 38961
imp 38962 95
imp 38959 38963
imp 204 38964
all 38965
imp 1638 95
= 1 199
imp 38968 95
all 38969
imp 38970 95
imp 38967 38971
ind 204
mp 1638 3500 4731
intro 38974
dne 38975
intro 38976
mp 38972 38973 38977
= 199 199
spec 38961 0 3500
refl 199
law 38981
mp 38979 38980 38982
intro 38983
intro 38984
intro 38985
gen 38986
mp 38966 38978 38987
mp 205 38957 38988
intro 38989
mp 192 38802 3500
spec 116 0 3500
spec 115 8 38992
subst 1264 8 0 3500 13084
mp 2372 38993 38994
mp 210 38991 38995
mp 28774 28775 38996
intro 38997
intro 38998
gen 38999
gen 39000
mp 196 38990 39001
intro 39002
nz 0
law 39004
+ 8 199
= 39006 9838
+ 0 9
= 39008 2
imp 39009 1768
= 22897 16
= 174 8
imp 39011 39012
all 39013
spec 49 199 3500
spec 39014 1 39015
spec 39010 8 39016
+ 20 9
= 39018 0
= 0 10196
refl 9838
law 39021
subst 39020 9838 8 9840 39022
subst 34770 8 9838 39023 3500
+ 20 11812
= 39025 0
+ 20 234
= 39027 34779
spec 32640 57 32641
spec 39028 0 39029
subst 39026 33748 34767 34777 39030
= 39018 28
refl 39006
law 39033
subst 39032 199 234 23115 39034
subst 39019 33747 34767 39031 39035
subst 39019 34767 10 34789 39036
subst 39019 10 9838 39024 39037
mp 39007 39017 39038
mp 38958 39005 39039
mp 95 3500 39040
intro 39041
gen 39042
mp 185 3500 39043
intro 39044
dne 39045
intro 39046
gen 39047
mp 188 39003 39048
intro 39049
spec 36574 0 3500
= 26743 199
= 0 141
refl 28
law 39054
subst 39053 28 8 3500 39055
subst 1264 8 28 39056 13084
= 26743 0
+ 57 45
s 28
= 0 26744
= 26744 0
+ 45 57
+ 8 118
+ 39064 57
= 39065 0
+ 0 9931
spec 33749 20 33751
+ 0 22878
+ 8 17719
= 39070 11
refl 39069
law 39072
subst 39071 22878 9931 29281 39073
+ 39064 0
= 39075 32638
spec 25 20 32360
spec 39076 57 39077
subst 39066 39069 39067 39074 39078
subst 39066 39067 39059 39068 39079
s 45
= 0 39065
+ 45 1
s 39083
+ 39064 1
s 39085
= 39086 199
add0 45
law 39088
refl 39084
law 39090
subst 39087 39083 45 39089 39091
addS 45 1
law 39093
subst 39066 39084 39081 39092 39094
refl 39063
law 39096
subst 39082 39063 39081 39095 39097
= 26744 199
spec 26641 0 26642
refl 39060
law 39101
subst 39099 28 45 39100 39102
subst 39062 39081 39063 39098 39103
subst 39062 39063 39059 39080 39104
subst 39061 39060 39059 39105 39102
+ 9175 8
= 39107 0
+ 57 141
= 39109 234
refl 34779
law 39111
subst 39110 28 45 39100 39112
= 38851 29306
spec 34242 20 34243
spec 39114 0 39115
subst 39108 34779 39059 39113 39116
= 26743 16
refl 175
law 39119
subst 39118 174 9931 29294 39120
subst 39058 34778 39059 39117 39121
subst 39058 39059 39060 39106 39122
subst 39052 28 8 39057 39123
mp 176 39051 39124
intro 39125
mp 36576 3500 39126
intro 39127
gen 39128
mp 113 3500 39129
intro 39130
dne 39131
intro 39132
gen 39133
gen 39134
mp 182 39050 39135
intro 39136
spec 136 0 3500
+ 119 8
= 39139 21
= 29326 119
= 11217 118
imp 39141 39142
= 30673 11
= 11114 8
imp 39144 39145
all 39146
spec 43 119 3500
spec 39147 20 39148
spec 39143 8 39149
+ 11217 20
= 39151 0
+ 0 39064
+ 139 8
= 0 39154
= 39154 0
+ 29259 8
= 39157 0
+ 8 23840
spec 35 118 32656
+ 20 11217
= 39161 28
refl 32638
law 39163
subst 39162 119 23840 38835 39164
+ 29259 0
+ 20 134
= 39166 39167
spec 32324 118 32325
spec 39168 0 39169
subst 39158 32638 39159 39165 39170
subst 39158 39159 39153 39160 39171
= 39154 16
spec 17721 8 17722
refl 165
law 39175
subst 39173 141 39064 39174 39176
subst 39156 39075 39153 39172 39177
subst 39155 165 39153 39178 39176
+ 23840 8
+ 8 133
+ 39181 20
= 39182 0
+ 0 141
+ 8 139
= 39185 11
refl 39184
law 39187
subst 39186 141 39064 39174 39188
+ 39181 0
= 39190 29309
spec 25 118 32360
spec 39191 8 39192
subst 39183 39184 39153 39189 39193
= 39151 45
refl 39139
law 39196
subst 39195 119 23840 38835 39197
subst 39152 39180 39153 39194 39198
subst 39152 39153 165 39179 39199
subst 39152 165 21 3500 39200
mp 39140 39150 39201
mp 120 39138 39202
intro 39203
mp 138 3500 39204
intro 39205
gen 39206
mp 168 3500 39207
intro 39208
dne 39209
intro 39210
gen 39211
gen 39212
gen 39213
mp 173 39137 39214
intro 39215
= 25403 152
imp 39217 95
all 39218
imp 39219 95
= 25414 1145
imp 39221 95
all 39222
imp 39223 95
+ 1659 1938
+ 1145 39225
= 39226 152
spec 39222 39225 3500
+ 23223 70
+ 22440 39229
= 39230 650
= 0 32220
refl 860
law 39233
subst 39232 860 133 3500 39234
subst 2757 133 860 39235 19934
* 32220 8
+ 23223 39237
+ 22440 39238
* 32220 0
= 39239 39240
= 0 11217
refl 119
law 39243
subst 39242 119 20 3500 39244
subst 1245 20 119 39245 16787
= 39239 0
+ 1659 1076
+ 22852 39248
+ 70 39249
* 860 119
* 32220 11217
= 0 39252
= 39252 0
+ 8 276
* 39255 23840
+ 20 466
* 39257 39181
= 39258 0
+ 70 1659
+ 22852 1076
+ 39260 39261
+ 1817 23223
+ 467 29536
+ 39263 39264
= 39265 0
+ 1659 39261
+ 70 39267
+ 23223 39264
+ 1817 39269
= 39270 26543
+ 23223 22859
+ 467 23296
= 39272 39273
spec 35195 22852 35196
spec 39274 1076 39275
refl 39268
law 39277
subst 39271 39267 39249 39276 39278
+ 39263 0
+ 1817 23296
= 39280 39281
spec 33098 1659 33099
spec 39282 39261 39283
subst 39266 39268 39250 39279 39284
* 8 23840
* 276 23840
+ 39286 39287
* 20 39181
* 466 39181
+ 39289 39290
= 39291 0
+ 39260 39287
+ 39263 39290
= 39294 39280
= 39290 0
+ 1956 1145
+ 22479 22440
= 39298 0
+ 22852 1145
+ 467 22440
= 39301 22859
refl 39300
law 39303
subst 39302 1145 1076 23674 39304
= 39298 23678
refl 39297
law 39307
subst 39306 1956 22852 22902 39308
subst 39299 39300 39261 39305 39309
spec 23290 118 23291
subst 39296 39297 39261 39310 39311
refl 39293
law 39313
subst 39295 39287 39261 39312 39314
+ 0 39290
= 39291 39316
= 39289 0
+ 65 1659
+ 75 23223
= 39320 23224
refl 39319
law 39322
subst 39321 65 70 34281 39323
spec 32426 0 32427
spec 78 118 39325
subst 39318 39319 39260 39324 39326
refl 39288
law 39328
subst 39317 39286 39260 39327 39329
subst 39292 39293 39262 39315 39330
* 39257 0
+ 76 1954
= 39332 39333
* 141 0
+ 704 65
= 39335 39336
all 39337
spec 86 8 3500
spec 39338 276 39339
spec 39334 23840 39340
subst 39259 39288 39262 39331 39341
subst 39259 39262 39250 39285 39342
* 39255 119
* 39257 11217
= 39345 39332
refl 39344
law 39347
subst 39346 119 23840 38835 39348
* 0 11217
= 39252 39350
spec 23066 8 23067
refl 39251
law 39353
subst 39351 860 39255 39352 39354
subst 39254 39344 39256 39349 39355
subst 39254 39256 39250 39343 39356
subst 39253 39251 39250 39357 39354
+ 22852 1659
+ 70 39359
+ 1076 39360
+ 467 23223
+ 1817 39362
+ 29536 39363
= 39364 0
+ 1076 39359
+ 70 39366
+ 29536 39362
+ 1817 39368
= 39369 26543
= 39368 0
+ 1076 1659
+ 22852 39372
+ 29536 23223
+ 467 39374
= 39375 22859
+ 29536 0
+ 0 29536
= 39377 39378
spec 18 1076 3500
spec 39379 1659 39380
refl 39373
law 39382
subst 39376 39372 39248 39381 39383
+ 29536 22859
+ 467 39377
= 39385 39386
+ 29566 11
+ 29566 0
+ 8 39389
= 39388 39390
all 39391
spec 37 1076 3500
spec 39392 22852 39393
spec 39387 1659 39394
subst 39371 39373 39249 39384 39395
refl 39367
law 39397
subst 39370 39366 39249 39396 39398
+ 29536 26543
+ 1817 39377
= 39400 39401
spec 39392 70 39393
spec 39402 39359 39403
subst 39365 39367 39250 39399 39404
* 860 0
+ 1659 39406
+ 1076 39407
+ 29536 39238
= 39409 39377
= 39238 0
+ 70 22852
+ 1659 39412
+ 1817 467
+ 23223 39414
= 39415 0
+ 1659 22852
+ 70 39417
+ 23223 467
+ 1817 39419
= 39420 26543
spec 25321 22852 25322
refl 39418
law 39423
subst 39421 39417 39359 39422 39424
+ 23223 26543
= 39426 39281
spec 35195 70 35196
spec 39427 22852 39428
subst 39416 39418 39360 39425 39429
= 39238 23296
= 39237 0
* 39255 0
* 39257 8
= 39434 0
+ 65 1956
+ 75 22479
= 39437 0
+ 70 1956
+ 1817 22479
= 39440 26543
refl 39439
law 39442
subst 39441 1956 22852 22902 39443
= 39437 23079
refl 39436
law 39446
subst 39445 65 70 34281 39447
subst 39438 39439 39412 39444 39448
spec 39334 0 39340
subst 39435 39436 39412 39449 39450
= 39237 70
refl 39406
law 39453
subst 39452 860 39255 39352 39454
subst 39432 39433 39412 39451 39455
refl 39407
law 39457
subst 39431 39406 39412 39456 39458
subst 39411 39413 39360 39430 39459
refl 39408
law 39461
subst 39410 39407 39360 39460 39462
+ 0 39238
= 39239 39464
+ 1145 39407
refl 39466
law 39467
subst 39465 1145 1076 23674 39468
subst 39247 39408 39361 39463 39469
subst 39247 39361 39250 39405 39470
subst 39247 39250 39251 39358 39471
subst 39241 119 20 39246 39472
subst 39231 860 133 39236 39473
mp 39227 39228 39474
intro 39475
mp 39224 3500 39476
intro 39477
gen 39478
mp 122 3500 39479
intro 39480
dne 39481
mp 39220 3500 39482
intro 39483
gen 39484
mp 137 3500 39485
intro 39486
dne 39487
intro 39488
intro 39489
gen 39490
gen 39491
gen 39492
gen 39493
mp 164 39216 39494
intro 39495
+ 26712 0
= 39497 139
imp 39498 95
all 39499
imp 39500 95
+ 1148 0
= 39502 26712
imp 39503 95
all 39504
imp 39505 95
+ 26712 11
= 39507 139
spec 39504 11 3500
+ 1148 21
= 39510 23840
+ 32220 0
= 39510 39512
= 39510 0
+ 8 29301
+ 0 39515
+ 860 119
+ 32220 11217
= 0 39518
= 39518 0
+ 39255 23840
+ 39257 39181
= 39522 0
+ 0 29301
+ 8 39524
spec 35 29301 32656
+ 276 23840
+ 8 39527
+ 466 39181
+ 20 39529
= 39530 28
= 39529 0
+ 0 26712
+ 8 1148
= 39534 11
spec 23066 118 23067
refl 39533
law 39537
subst 39535 26712 29301 39536 39538
+ 551 11
+ 8 2600
= 39540 39541
all 39542
spec 37 276 3500
spec 39543 0 39544
spec 23591 118 39545
subst 39532 39533 39524 39539 39546
refl 39528
law 39548
subst 39531 39527 39524 39547 39549
+ 39257 0
+ 20 2605
= 39551 39552
spec 32324 276 32325
spec 39553 23840 39554
subst 39523 39528 39525 39550 39555
subst 39523 39525 39516 39526 39556
+ 39255 119
+ 39257 11217
= 39559 39551
refl 39558
law 39561
subst 39560 119 23840 38835 39562
+ 0 11217
= 39518 39564
refl 39517
law 39566
subst 39565 860 39255 39352 39567
subst 39520 39558 39521 39563 39568
subst 39520 39521 39516 39557 39569
subst 39519 39517 39516 39570 39567
+ 29301 16
+ 133 466
+ 39573 23834
= 39574 0
+ 0 39255
+ 118 39576
+ 8 39257
+ 133 39578
= 39579 0
+ 118 39255
+ 0 39581
+ 133 39257
+ 8 39583
= 39584 11
+ 133 28
= 39586 39167
spec 32794 8 32795
spec 39587 276 39588
refl 39582
law 39590
subst 39585 39581 39515 39589 39591
spec 29310 39255 32802
subst 39580 39582 39516 39592 39593
+ 276 16
+ 118 39595
+ 466 23834
+ 133 39597
= 39598 134
= 39597 0
+ 0 860
+ 8 32220
= 39602 11
refl 39601
law 39604
subst 39603 860 39255 39352 39605
spec 23591 8 39545
subst 39600 39601 39576 39606 39607
refl 39596
law 39609
subst 39599 39595 39576 39608 39610
+ 39573 0
+ 133 2605
= 39612 39613
+ 860 0
= 39615 32791
all 39616
spec 26 118 3500
spec 39617 276 39618
spec 39614 16 39619
subst 39575 39596 39577 39611 39620
subst 39575 39577 39516 39594 39621
+ 29301 11
+ 39573 21
= 39624 39612
refl 39623
law 39626
subst 39625 11 16 32599 39627
+ 0 21
= 39510 39629
refl 39507
law 39631
subst 39630 26712 29301 39536 39632
subst 39514 39623 39572 39628 39633
subst 39514 39572 39516 39622 39634
subst 39514 39516 39517 39571 39635
subst 39513 119 20 39246 39636
subst 39511 860 133 39236 39637
mp 39508 39509 39638
intro 39639
mp 39506 3500 39640
intro 39641
gen 39642
mp 122 3500 39643
intro 39644
dne 39645
mp 39501 3500 39646
intro 39647
gen 39648
mp 137 3500 39649
intro 39650
dne 39651
intro 39652
intro 39653
gen 39654
gen 39655
gen 39656
gen 39657
mp 151 39496 39658
intro 39659
= 29308 20
spec 11268 11 3500
+ 276 21
= 39663 0
= 39663 16
= 0 11114
subst 39666 11217 118 3500 30794
subst 8081 118 11217 39667 17852
+ 0 39181
+ 11114 8
= 0 39670
= 39670 0
+ 30957 8
= 39673 0
+ 8 17720
spec 35 133 32656
+ 20 860
= 39677 28
spec 23496 0 23497
refl 29309
law 39680
subst 39678 134 17720 39679 39681
+ 30957 0
+ 20 1439
= 39683 39684
spec 32324 133 32325
spec 39685 0 39686
subst 39674 29309 39675 39682 39687
subst 39674 39675 39669 39676 39688
= 39670 16
spec 23496 8 23497
refl 29326
law 39692
subst 39690 11217 39181 39691 39693
subst 39672 39190 39669 39689 39694
subst 39671 29326 39669 39695 39693
+ 133 16
+ 276 23834
= 39698 0
+ 8 11114
= 39700 11
refl 39564
law 39702
subst 39701 11217 39181 39691 39703
spec 23592 0 23593
spec 32793 8 39705
subst 39699 39564 39669 39704 39706
= 39663 1439
refl 29308
law 39709
subst 39708 11 16 32599 39710
subst 39664 39697 39669 39707 39711
subst 39664 39669 29326 39696 39712
subst 39665 11217 118 39668 39713
subst 39664 119 20 39246 39714
mp 39661 39662 39715
intro 39716
mp 11270 3500 39717
intro 39718
gen 39719
mp 122 3500 39720
intro 39721
dne 39722
mp 8836 3500 39723
intro 39724
gen 39725
mp 122 3500 39726
intro 39727
dne 39728
intro 39729
intro 39730
gen 39731
gen 39732
gen 39733
mp 132 39660 39734
intro 39735
= 9838 0
spec 112 1 3500
= 10196 0
subst 39739 8 0 3500 9840
mp 39737 39738 39740
intro 39741
intro 39742
gen 39743
gen 39744
mp 117 39736 39745
intro 39746
= 20052 199
spec 106 57 3500
= 0 9
subst 39750 199 234 23115 38982
subst 23103 234 199 39751 23101
mp 39748 39749 39752
intro 39753
gen 39754
mp 109 39747 39755
intro 39756
spec 101 0 3500
mp 6 39758 23816
intro 39759
gen 39760
mp 104 39757 39761
intro 39762
spec 96 1 3500
mp 3 39764 9898
intro 39765
gen 39766
mp 99 39763 39767
intro 39768
* 75 199
* 8 199
* 20 39771
= 39770 39772
imp 90 39773
all 39774
* 65 1
* 8 51
= 39776 39777
ind 90
* 75 1
= 39780 0
= 13088 76
= 0 23952
mul0 0
law 39784
refl 51
law 39786
subst 39783 51 1 39785 39787
refl 23952
law 39789
subst 39782 1 51 39788 39790
= 0 13088
subst 39792 23952 1 23964 39790
subst 2594 23952 39777 39791 39793
mul0 65
law 39795
subst 39781 1 39777 39794 39796
mp 39778 39779 39797
* 243 9
= 39799 0
+ 88 75
* 243 8
+ 39802 243
= 39803 0
+ 89 75
+ 35415 243
= 39806 0
+ 65 8
* 20 39808
+ 75 20
* 118 39810
= 39811 704
= 0 1585
mulS 8 0
law 39814
refl 39771
law 39816
subst 39813 39771 39808 39815 39817
refl 39809
law 39819
subst 39812 39808 39771 39818 39820
= 0 39811
* 118 226
+ 35415 704
= 39823 39824
spec 19368 65 19369
spec 39825 8 39826
subst 39822 39809 39805 39827 39820
subst 39807 39809 39772 39821 39828
= 39803 26651
refl 39801
law 39831
subst 39830 88 89 3500 39832
subst 39804 39805 39772 39829 39833
mulS 75 0
law 39835
subst 39800 39801 39772 39834 39836
intro 39837
gen 39838
mp 39775 39798 39839
gen 39840
gen 39841
mp 93 39769 39842
intro 39843
* 1911 8
= 39845 0
* 0 21
* 8 1911
= 39848 0
+ 3554 70
+ 1659 1817
= 39851 0
+ 76 70
+ 154 1817
= 39854 333
spec 72 0 3500
spec 71 8 39856
refl 39853
law 39858
subst 39855 70 65 39857 39859
= 39851 26535
spec 71 20 39856
refl 39850
law 39863
subst 39861 3554 76 39862 39864
subst 39852 39853 83 39860 39865
* 8 119
+ 1659 65
= 39867 39868
spec 79 20 32462
spec 39869 8 39870
subst 39849 39850 83 39866 39871
* 1911 0
* 0 1911
= 39873 39874
spec 72 21 3500
spec 39875 0 39876
subst 39846 39847 83 39872 39877
gen 39878
gen 39879
gen 39880
mp 87 39844 39881
intro 39882
* 20 39006
* 20 199
+ 75 39885
= 39884 39886
imp 78 39887
all 39888
* 8 2
+ 65 23952
= 39890 39891
ind 78
* 20 9838
= 39894 0
= 75 0
+ 65 1
+ 75 1
= 39898 226
refl 39897
law 39900
subst 39899 1 23952 39793 39901
= 0 39898
add0 65
law 39904
subst 39903 39897 65 39905 39901
subst 39896 39897 39891 39902 39906
= 39894 76
refl 39890
law 39909
subst 39908 2 0 9898 39910
subst 39895 65 39891 39907 39911
mp 39892 39893 39912
* 118 39018
= 39914 0
* 20 12
s 21
* 118 39917
= 39918 0
+ 74 20
* 118 21
+ 39921 118
= 39922 0
+ 77 20
+ 243 154
+ 39925 118
= 39926 0
+ 76 20
+ 75 39928
+ 154 118
+ 243 39930
= 39931 244
* 118 9
= 0 39933
mulS 20 0
law 39935
refl 39885
law 39937
subst 39934 39885 39928 39936 39938
refl 39929
law 39940
subst 39932 39928 39885 39939 39941
+ 39925 0
+ 243 333
= 39943 39944
+ 26989 0
+ 303 11
= 39946 39947
all 39948
spec 26 75 3500
spec 39949 76 39950
spec 39945 20 39951
subst 39927 39929 39886 39942 39952
= 39922 23840
refl 39920
law 39955
subst 39954 74 77 3500 39956
subst 39923 39924 39886 39953 39957
mulS 20 11
law 39959
subst 39919 39920 39886 39958 39960
= 39914 704
addS 8 0
law 39963
refl 39884
law 39965
subst 39962 39006 12 39964 39966
subst 39915 39916 39886 39961 39967
intro 39968
gen 39969
mp 39889 39913 39970
gen 39971
gen 39972
mp 81 39883 39973
intro 39974
= 39771 37390
imp 71 39976
all 39977
= 51 54
ind 71
= 23952 0
= 0 8927
refl 54
law 39983
subst 39982 54 1 9884 39984
subst 39981 1 54 39985 39785
mp 39979 39980 39986
= 1585 0
= 39810 0
+ 70 8
* 9 20
= 0 39991
spec 68 0 3500
spec 67 8 39993
refl 37390
law 39995
subst 39992 37390 39990 39994 39996
= 39810 45
refl 39808
law 39999
subst 39998 65 70 3500 40000
subst 39989 39990 37390 39997 40001
subst 39988 39808 37390 40002 39815
intro 40003
gen 40004
mp 39978 39987 40005
gen 40006
mp 73 39975 40007
intro 40008
* 9 199
+ 39771 199
= 40010 40011
imp 67 40012
all 40013
+ 51 1
= 37525 40015
ind 67
= 37529 0
= 0 23953
add0 51
law 40020
refl 40015
law 40022
subst 40019 40015 51 40021 40023
subst 2594 51 40015 40024 39788
subst 40018 1 40015 40025 37533
mp 40016 40017 40026
* 174 9
= 40028 0
+ 35002 174
= 40030 0
+ 66 9
+ 75 8
+ 40033 174
= 40034 0
+ 66 8
s 40036
+ 40033 20
s 40038
= 40039 0
+ 39808 0
s 40041
+ 39810 8
s 40043
= 40044 0
+ 39808 199
+ 39810 9
= 40047 39008
refl 40046
law 40049
subst 40048 39808 39771 39818 40050
= 0 40047
addS 39808 0
law 40053
subst 40052 40046 40042 40054 40050
subst 40045 40046 40011 40051 40055
= 40039 199
+ 40033 0
+ 226 8
= 40058 40059
+ 843 0
+ 244 8
= 40061 40062
all 40063
spec 32 65 3500
spec 40064 0 40065
spec 40060 8 40066
refl 40037
law 40068
subst 40057 40036 40041 40067 40069
subst 40040 40042 40011 40056 40070
addS 66 8
law 40072
subst 40035 40037 40011 40071 40073
= 40030 22897
subst 40075 64 66 3500 37651
subst 40031 40032 40011 40074 40076
mulS 9 0
law 40078
subst 40029 37649 40011 40077 40079
intro 40080
gen 40081
mp 40014 40027 40082
gen 40083
mp 69 40009 40084
intro 40085
* 57 199
= 40087 199
imp 62 40088
all 40089
* 57 1
= 40091 1
ind 62
mul0 57
law 40094
mp 40092 40093 40095
* 57 9
= 40097 0
+ 61 57
+ 447 57
= 40100 0
s 10348
+ 447 1
s 40103
= 40104 0
subst 25164 61 0 3500 25166
= 40104 199
add0 61
law 40108
refl 40102
law 40110
subst 40107 10348 61 40109 40111
subst 40105 25155 199 40106 40112
addS 61 1
law 40114
subst 40101 40102 199 40113 40115
mulS 57 0
law 40117
subst 40098 40099 199 40116 40118
intro 40119
gen 40120
mp 40090 40096 40121
mp 63 40086 40122
intro 40123
= 32410 0
+ 51 0
+ 23952 8
= 40127 0
= 40127 16
refl 40126
law 40130
subst 40129 51 1 39785 40131
subst 40128 5 0 23816 40132
mulS 0 1
law 40134
subst 40125 40126 0 40133 40135
gen 40136
mp 60 40124 40137
intro 40138
* 1 199
= 40140 1
imp 55 40141
all 40142
* 1 1
= 40144 1
ind 55
mul0 1
law 40147
mp 40145 40146 40148
* 1 9
= 40150 0
+ 8927 1
= 40152 0
add0 54
law 40154
subst 40153 54 1 3500 40155
mulS 1 0
law 40157
subst 40151 9416 1 40156 40158
intro 40159
gen 40160
mp 40143 40149 40161
mp 56 40139 40162
intro 40163
gen 39785
mp 53 40164 40165
intro 40166
= 119 28
imp 40168 17501
= 134 11
imp 40170 3688
all 40171
spec 43 20 3500
spec 40172 8 40173
spec 40169 0 40174
= 141 0
= 39064 0
spec 17 8 23100
subst 40177 16 11 40178 3500
subst 40176 45 11 40179 39100
mp 39 40175 40180
intro 40181
gen 40182
gen 40183
gen 40184
mp 50 40167 40185
intro 40186
+ 20 199
= 40188 39006
imp 40189 40
imp 41 40190
all 40191
= 9838 2
imp 40193 110
ind 41
subst 39739 2 0 9898 3500
subst 320 9838 0 40196 39023
intro 40197
mp 40194 40195 40198
= 39060 12
inj 28 11
law 40201
+ 118 9
= 40203 0
subst 40204 39006 12 39964 3500
= 0 40203
addS 20 0
law 40207
refl 40188
law 40209
subst 40206 40188 39060 40208 40210
subst 39062 40188 12 40205 40211
mp 40200 40202 40212
mp 39 3500 40213
intro 40214
intro 40215
gen 40216
mp 40192 40199 40217
gen 40218
gen 40219
mp 44 40187 40220
intro 40221
+ 118 21
= 40223 0
+ 1911 8
= 40225 0
+ 23834 0
+ 23835 0
= 40228 33018
spec 32324 20 32325
spec 40229 0 40230
= 40225 16
spec 26641 8 26642
refl 22
law 40234
subst 40232 21 23834 40233 40235
subst 40226 40227 34 40231 40236
= 0 40225
+ 1911 0
= 40239 33017
spec 29328 8 29329
spec 40240 0 40241
subst 40238 22 23 40242 40235
subst 40224 22 34 40237 40243
gen 40244
gen 40245
gen 40246
mp 38 40222 40247
intro 40248
+ 20 16
+ 141 20
= 0 40251
spec 29328 0 29329
spec 32323 8 40253
refl 29
law 40255
subst 40252 29 40250 40254 40256
= 40223 119
refl 23
law 40259
subst 40258 11 16 32599 40260
subst 40224 40250 29 40257 40261
subst 40226 23 29 40262 40242
gen 40263
gen 40264
gen 40265
mp 33 40249 40266
intro 40267
+ 21 199
+ 20 39006
= 40269 40270
imp 24 40271
all 40272
+ 11 1
+ 8 2
= 40274 40275
ind 24
+ 21 1
= 40278 0
= 21 28
= 0 9838
refl 2
law 40282
subst 40281 2 0 9898 40283
refl 11
law 40285
subst 40280 0 2 40284 40286
add0 11
law 40288
subst 40279 11 40275 40287 40289
mp 40276 40277 40290
+ 1911 9
= 40292 0
s 22
s 40225
= 40295 0
s 23
s 40223
= 40298 0
+ 20 12
+ 118 39917
= 40301 119
= 0 39018
subst 40303 39006 12 39964 39034
refl 40300
law 40305
subst 40302 12 39006 40304 40306
= 0 40301
addS 20 11
law 40309
subst 40308 40300 40297 40310 40306
subst 40299 40300 40270 40307 40311
= 40295 199
refl 40294
law 40314
subst 40313 22 23 3500 40315
subst 40296 40297 40270 40312 40316
addS 21 0
law 40318
subst 40293 40294 40270 40317 40319
intro 40320
gen 40321
mp 40273 40291 40322
gen 40323
gen 40324
mp 27 40268 40325
intro 40326
= 39006 34762
imp 17 40328
all 40329
= 2 5
ind 17
= 0 9832
refl 5
law 40334
subst 40333 5 0 23816 40335
subst 39737 0 5 40336 9898
mp 40331 40332 40337
= 39917 0
s 16
= 0 34765
spec 14 0 3500
spec 13 8 40342
subst 40341 34762 40340 40343 34795
= 39917 199
refl 12
law 40346
subst 40345 11 16 3500 40347
subst 40339 40340 34762 40344 40348
subst 39019 12 34762 40349 39964
intro 40350
gen 40351
mp 40330 40338 40352
gen 40353
mp 19 40327 40354
intro 40355
+ 9 199
s 39006
= 40357 40358
imp 13 40359
all 40360
+ 199 1
= 40362 23104
ind 13
+ 9 1
= 40365 0
subst 38960 0 2 40284 38982
add0 199
law 40368
subst 40366 199 23104 40367 40369
mp 40363 40364 40370
+ 174 9
= 40372 0
s 10
s 34768
= 40375 0
s 12
s 39917
= 40378 199
refl 40377
law 40380
subst 40379 12 39006 40304 40381
= 40375 199
refl 40374
law 40384
subst 40383 10 12 3500 40385
subst 40376 40377 40358 40382 40386
addS 9 0
law 40388
subst 40373 40374 40358 40387 40389
intro 40390
gen 40391
mp 40361 40371 40392
gen 40393
mp 15 40356 40394
intro 40395
+ 1 199
= 40397 199
imp 6 40398
all 40399
ind 6
mp 9415 40401 9846
+ 1 9
= 40403 0
s 5
s 9832
= 40406 199
refl 40405
law 40408
subst 40407 5 0 3500 40409
addS 1 0
law 40411
subst 40404 40405 199 40410 40412
intro 40413
gen 40414
mp 40400 40402 40415
mp 7 40396 40416
intro 40417
gen 9898
mp 4 40418 40419"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 1 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n5 = n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n4) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n5) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n6) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) → (((((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) → ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n4) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n5) + n10) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n6) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) → (((((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) → ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n1 = n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n1) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 * (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n2)) + n3) = (n0 * (Nat.succ (Nat.succ 0)))) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n1))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n1))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n3))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n4))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n0))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = n1))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n1))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = n0))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n4) + n10) = n0))))) → ((((n3 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n5) + n10) = n0))))) → ((((n3 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n6) + n10) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6))))) → (((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) ∧ (((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) ∧ (((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))))))))))))))))))))))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n4) + n10) = n0))))) → ((((n3 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n5) + n10) = 0))))) → ((((n3 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n6) + n10) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6))))) → (((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) ∧ (((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) ∧ (((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))))))))))))))))))))))) → (n1 = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n1) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 * (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n2)) + n3) = (n0 * (Nat.succ (Nat.succ 0)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1))))))))))))) :=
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
