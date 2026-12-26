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
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
v n2
* 2 13
+ 14 1
= 12 15
imp 16 7
all 17
imp 18 7
* 5 3
v n3
= 20 21
imp 22 7
all 23
imp 24 7
imp 25 7
imp 19 26
imp 10 27
all 28
* 2 5
+ 30 1
* 31 3
= 32 13
imp 33 7
all 34
imp 35 7
imp 36 7
* 2 3
= 38 13
imp 39 7
all 40
imp 41 7
imp 42 7
s 15
s 44
= 12 45
imp 46 7
all 47
imp 48 7
imp 49 26
imp 10 50
all 51
imp 43 52
imp 37 53
imp 29 54
all 55
all 56
= 4 13
imp 58 7
all 59
imp 60 7
s 13
+ 62 3
* 5 5
= 63 64
imp 65 7
all 66
imp 67 7
= 12 13
imp 69 7
all 70
imp 71 7
imp 72 26
imp 10 73
all 74
* 13 3
= 76 13
imp 77 7
all 78
imp 79 7
= 12 21
imp 81 7
all 82
imp 83 7
imp 84 26
imp 10 85
all 86
imp 87 7
imp 80 88
imp 89 7
imp 90 7
imp 61 91
imp 92 7
imp 75 93
imp 68 94
imp 10 95
imp 61 96
all 97
all 98
s 2
+ 100 3
+ 30 100
= 101 102
imp 103 7
all 104
imp 105 7
all 106
+ 38 100
+ 3 1
* 2 109
+ 110 1
= 108 111
all 112
imp 113 7
imp 107 114
imp 115 7
imp 116 7
imp 99 117
imp 118 7
imp 119 7
imp 57 120
imp 121 7"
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
= 65 8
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
+ 57 0
= 227 8
imp 228 95
all 229
imp 230 95
imp 231 208
all 232
* 1 1
+ 234 0
= 235 1
imp 236 95
all 237
imp 238 95
* 57 57
= 227 240
imp 241 95
all 242
imp 243 95
imp 244 95
imp 239 245
imp 246 95
= 10 20
imp 248 95
all 249
imp 250 95
imp 211 251
all 252
all 253
imp 197 95
imp 255 215
all 256
all 257
* 8 8
s 259
+ 260 0
* 9 9
= 261 262
imp 263 95
all 264
imp 265 95
all 266
+ 259 0
= 268 259
imp 269 95
all 270
imp 271 95
imp 266 95
imp 272 273
imp 274 95
all 275
= 268 20
imp 277 95
all 278
imp 279 95
= 180 262
imp 281 95
all 282
imp 283 95
imp 284 95
imp 280 285
imp 286 95
s 123
= 268 288
imp 289 95
all 290
imp 291 95
s 288
+ 293 0
= 294 262
imp 295 95
all 296
imp 297 95
imp 298 95
imp 292 299
imp 300 95
imp 301 95
all 302
imp 303 95
imp 287 304
all 305
all 306
imp 287 95
all 308
imp 309 95
all 310
= 76 8
imp 312 95
all 313
imp 314 95
= 8 57
imp 316 95
s 57
+ 318 0
= 319 8
imp 320 95
all 321
imp 322 95
= 65 20
imp 324 95
all 325
imp 326 95
= 0 57
imp 328 95
= 0 8
imp 329 330
imp 327 331
all 332
imp 333 95
imp 323 334
imp 335 95
imp 336 95
imp 198 337
imp 317 338
imp 315 339
all 340
all 341
= 319 20
imp 343 95
all 344
imp 345 95
imp 197 337
imp 346 347
imp 315 348
all 349
all 350
s 138
+ 352 0
= 353 123
imp 354 95
all 355
imp 356 95
= 227 20
imp 358 95
all 359
imp 360 95
s 157
+ 362 0
= 363 159
imp 364 95
all 365
imp 366 95
imp 119 367
imp 361 368
imp 357 369
all 370
all 371
all 372
all 373
= 10 259
imp 375 95
all 376
imp 377 95
imp 323 378
all 379
imp 287 251
imp 346 381
all 382
all 383
all 381
imp 323 385
all 386
imp 330 95
imp 388 95
imp 329 389
imp 390 95
imp 391 95
imp 327 392
imp 393 95
imp 394 95
all 395
imp 396 95
imp 337 397
imp 323 398
all 399
= 54 8
imp 401 95
all 402
imp 403 95
imp 404 202
all 405
= 8 1
imp 407 95
imp 203 408
imp 315 409
all 410
all 411
= 28 75
imp 413 95
all 414
imp 415 95
imp 231 416
all 417
all 418
imp 203 119
imp 315 420
all 421
all 422
imp 251 95
imp 323 424
imp 425 95
imp 426 95
imp 327 427
imp 428 95
imp 429 95
all 430
imp 431 95
imp 337 432
imp 323 433
all 434
* 20 20
+ 436 0
= 437 123
imp 438 95
all 439
imp 440 95
= 268 123
imp 442 95
all 443
imp 444 95
+ 288 0
= 446 262
imp 447 95
all 448
imp 449 95
imp 450 95
imp 445 451
imp 452 95
imp 453 119
imp 441 454
all 455
all 456
all 457
all 454
imp 327 95
imp 459 460
imp 323 461
all 462
imp 463 95
imp 323 464
imp 465 95
imp 336 466
imp 466 336
imp 468 95
imp 467 469
imp 470 95
all 471
= 65 123
imp 473 95
all 474
imp 475 95
imp 476 95
imp 215 477
imp 323 478
all 479
= 0 20
imp 329 481
imp 476 482
all 483
imp 484 95
imp 346 485
imp 486 95
imp 480 487
imp 284 488
imp 346 489
all 490
all 491
* 123 0
= 493 20
imp 494 95
all 495
imp 496 95
= 493 8
imp 498 95
all 499
imp 500 95
imp 315 501
imp 497 502
all 503
all 504
all 505
imp 184 119
all 507
all 508
= 123 8
= 20 0
+ 123 20
= 512 11
imp 511 513
imp 510 514
all 515
all 516
all 517
all 518
= 204 227
all 520
* 1 20
+ 522 0
= 8 523
imp 115 524
all 525
all 526
all 527
v n6
v n5
+ 529 530
= 531 20
+ 138 123
= 533 8
* 529 0
+ 535 138
* 530 0
+ 537 123
+ 536 538
+ 76 8
= 539 540
imp 534 541
imp 532 542
all 543
all 544
all 545
all 546
all 547
all 548
all 549
* 123 20
= 551 65
imp 511 552
imp 510 553
all 554
all 555
all 556
all 557
* 530 138
= 559 20
* 530 123
= 561 8
* 138 0
+ 563 123
* 530 564
= 565 540
imp 562 566
imp 560 567
all 568
all 569
all 570
all 571
all 572
all 573
= 180 259
imp 575 95
all 576
imp 577 95
imp 251 477
imp 323 579
all 580
imp 581 487
imp 578 582
imp 323 583
imp 346 584
all 585
all 586
= 76 20
imp 588 95
all 589
imp 590 95
= 10 123
imp 592 95
all 593
imp 594 95
imp 595 477
imp 323 596
all 597
imp 598 95
imp 591 599
imp 600 95
imp 601 95
imp 346 602
imp 603 95
imp 581 604
imp 578 605
imp 323 606
imp 346 607
all 608
all 609
s 318
+ 611 0
* 318 8
+ 613 611
= 612 614
imp 615 95
all 616
imp 617 95
all 618
* 318 0
+ 620 611
+ 0 57
* 318 622
+ 623 57
= 621 624
all 625
imp 626 95
imp 619 627
imp 628 95
imp 629 95
imp 610 630
imp 631 95
* 318 20
+ 633 57
= 10 634
imp 635 95
all 636
imp 637 95
imp 638 477
imp 323 639
all 640
+ 613 57
* 642 0
= 643 20
imp 644 95
all 645
imp 646 95
imp 647 95
= 620 20
imp 649 95
all 650
imp 651 95
imp 652 95
s 634
s 654
= 10 655
imp 656 95
all 657
imp 658 95
imp 659 477
imp 323 660
all 661
imp 653 662
imp 648 663
imp 641 664
all 665
all 666
hyp
imp 638 95
= 0 642
imp 670 95
= 620 123
imp 672 95
all 673
imp 674 95
= 620 8
imp 676 95
all 677
imp 678 95
imp 315 679
imp 652 680
all 681
spec 505 318 668
spec 682 0 683
spec 681 20 684
* 318 9
= 686 0
spec 677 9 668
* 318 179
= 689 0
s 642
+ 654 0
= 692 8
imp 693 95
all 694
imp 695 95
= 11 654
imp 697 95
all 698
imp 699 95
spec 225 0 668
spec 224 691 701
spec 508 0 668
spec 507 691 703
mp 659 704 668
mp 700 702 705
= 642 0
imp 707 95
+ 634 0
= 709 8
imp 710 95
all 711
imp 712 95
* 318 123
+ 714 57
+ 715 0
= 716 8
imp 717 95
all 718
imp 719 95
= 634 0
imp 721 95
s 715
+ 723 0
= 724 8
imp 725 95
all 726
imp 727 95
imp 722 728
imp 720 729
spec 221 642 668
spec 730 0 731
spec 257 0 668
spec 256 642 733
mp 669 734 668
mp 713 732 735
= 0 634
refl 642
law 738
subst 737 642 0 668 739
mp 670 668 740
intro 741
mp 708 736 742
mp 696 706 743
refl 0
law 745
subst 330 0 691 744 746
+ 8 8
+ 57 748
+ 57 749
= 0 654
= 654 0
+ 749 57
+ 20 20
+ 57 754
+ 755 57
= 756 0
+ 748 57
+ 57 758
+ 754 57
+ 57 760
= 761 227
= 760 0
+ 57 8
+ 8 764
+ 20 227
+ 57 28
= 766 767
+ 123 11
+ 8 124
= 769 770
all 771
spec 37 8 668
spec 772 57 773
spec 768 8 774
+ 8 57
+ 8 776
+ 20 57
+ 20 778
= 779 28
= 28 45
spec 18 8 668
spec 781 57 782
refl 777
law 784
subst 780 776 764 783 785
+ 754 0
+ 20 28
= 787 788
= 170 769
all 790
spec 26 8 668
spec 791 8 792
spec 789 57 793
subst 763 777 765 786 794
subst 763 765 749 775 795
refl 759
law 797
subst 762 758 749 796 798
+ 755 0
+ 57 787
= 800 801
+ 764 0
+ 57 11
= 803 804
all 805
spec 26 57 668
spec 806 748 807
spec 802 57 808
subst 757 759 750 799 809
s 749
= 0 756
+ 749 1
s 813
+ 755 1
s 815
= 816 204
add0 749
law 818
refl 814
law 820
subst 817 813 749 819 821
addS 749 1
law 823
subst 757 814 811 822 824
refl 753
law 826
subst 812 753 811 825 827
= 654 204
= 634 622
= 633 0
+ 57 57
* 832 8
* 832 20
= 834 0
* 57 8
+ 836 836
* 57 20
+ 838 838
= 839 0
+ 8 836
+ 20 838
= 842 28
spec 62 8 668
refl 841
law 845
subst 843 836 8 844 846
+ 0 838
= 839 848
refl 837
law 850
subst 849 836 8 844 851
subst 840 841 748 847 852
* 832 0
+ 61 61
= 854 855
* 764 0
+ 61 65
= 857 858
all 859
spec 86 57 668
spec 860 57 861
spec 856 8 862
subst 835 837 748 853 863
* 0 20
= 633 865
= 0 832
= 832 0
+ 57 1
s 869
= 870 204
add0 57
law 872
refl 870
law 874
subst 871 869 57 873 875
addS 57 1
law 877
subst 868 870 318 876 878
refl 832
law 880
subst 867 832 318 879 881
refl 613
law 883
subst 866 318 832 882 884
subst 831 833 748 864 885
subst 830 613 748 886 739
subst 721 758 749 796 887
refl 691
law 889
subst 829 642 749 888 890
subst 752 811 753 828 891
subst 752 753 750 810 892
subst 751 691 750 893 890
* 832 764
+ 57 20
* 832 896
= 897 0
+ 764 764
+ 896 896
= 900 0
+ 57 765
+ 20 896
+ 57 903
= 904 227
refl 902
law 906
subst 905 765 749 775 907
+ 896 0
= 909 767
spec 806 8 807
spec 910 764 911
subst 901 902 750 908 912
* 57 764
+ 914 914
* 57 896
+ 916 916
= 917 0
+ 764 914
+ 896 916
= 920 909
= 916 0
+ 240 836
+ 240 838
= 924 0
+ 57 836
+ 57 838
= 927 227
refl 926
law 929
subst 928 836 8 844 930
= 924 848
spec 62 57 668
refl 923
law 934
subst 932 240 57 933 935
subst 925 926 764 931 936
* 57 227
+ 240 61
= 938 939
* 57 11
+ 836 61
= 941 942
all 943
spec 80 57 668
spec 944 57 945
spec 940 8 946
subst 922 923 764 937 947
refl 919
law 949
subst 921 914 764 948 950
+ 0 916
= 917 952
refl 915
law 954
subst 953 914 764 948 955
subst 918 919 899 951 956
spec 856 764 862
subst 898 915 899 957 958
subst 898 899 750 913 959
* 832 9
* 832 179
= 962 854
= 179 0
= 0 778
= 778 0
+ 8 1
s 967
+ 20 1
s 969
= 970 204
add0 8
law 972
refl 968
law 974
subst 971 967 8 973 975
addS 8 1
law 977
subst 966 968 9 976 978
refl 776
law 980
subst 965 776 9 979 981
subst 964 776 764 783 982
refl 961
law 984
subst 963 9 764 983 985
* 0 179
= 689 987
refl 686
law 989
subst 988 318 832 882 990
subst 690 961 895 986 991
subst 690 895 750 960 992
subst 690 750 691 894 993
subst 690 691 0 747 994
mp 687 688 995
intro 996
mp 679 685 997
mp 476 998 668
mp 675 668 999
intro 1000
mp 477 668 1001
intro 1002
= 65 138
imp 1004 95
all 1005
imp 1006 95
imp 1007 95
subst 330 0 642 668 746
subst 1008 642 0 1009 668
mp 477 668 1010
intro 1011
mp 671 1003 1012
intro 1013
dne 1014
mp 477 668 1015
intro 1016
= 10 715
imp 1018 95
all 1019
imp 1020 95
imp 1021 1008
imp 323 1022
spec 1023 0 668
mp 323 1024 668
mp 638 1025 668
mp 477 668 1026
intro 1027
mp 669 1017 1028
intro 1029
dne 1030
intro 1031
intro 1032
gen 1033
intro 1034
intro 1035
intro 1036
gen 1037
gen 1038
mp 667 668 1039
mp 346 668 668
spec 98 8 668
mp 591 668 1042
= 319 123
imp 1044 95
all 1045
imp 1046 95
= 0 123
imp 329 1048
imp 1007 1049
all 1050
imp 1051 95
imp 1047 1052
imp 1053 95
spec 350 0 668
spec 349 20 1055
mp 476 1056 668
mp 323 1057 668
mp 595 1058 668
imp 595 1008
imp 323 1060
all 1061
= 446 436
imp 1063 95
all 1064
imp 1065 95
= 319 138
imp 1067 95
all 1068
imp 1069 95
= 353 259
imp 1071 95
all 1072
imp 1073 95
= 65 530
imp 1075 95
all 1076
imp 1077 95
imp 1078 95
imp 251 1079
imp 323 1080
all 1081
= 0 138
imp 329 1083
imp 1078 1084
all 1085
imp 1086 95
imp 1070 1087
imp 1088 95
imp 1082 1089
imp 1074 1090
imp 323 1091
imp 1070 1092
spec 586 20 668
spec 1093 8 1094
mp 1047 1095 668
mp 346 1096 668
mp 1066 1097 668
mp 1062 1098 668
mp 1054 1059 1099
intro 1100
intro 1101
intro 1102
gen 1103
mp 598 1043 1104
intro 1105
mp 601 1041 1106
intro 1107
intro 1108
intro 1109
intro 1110
intro 1111
gen 1112
gen 1113
mp 610 668 1114
+ 614 0
= 1116 318
imp 1117 95
all 1118
imp 1119 95
imp 1120 95
+ 633 611
+ 1122 0
= 1123 8
imp 1124 95
all 1125
imp 1126 95
imp 1127 95
= 10 1122
imp 1129 95
all 1130
imp 1131 95
imp 1128 1132
spec 253 621 668
spec 1133 318 1134
= 612 318
imp 1136 95
all 1137
imp 1138 95
spec 192 318 668
= 612 1122
imp 1141 95
all 1142
imp 1143 95
= 612 8
imp 1145 95
all 1146
imp 1147 95
imp 1127 1148
imp 1144 1149
= 612 20
imp 1151 95
all 1152
imp 1153 95
imp 119 1148
imp 1154 1155
all 1156
spec 136 611 668
spec 1157 621 1158
spec 1150 318 1159
+ 611 620
= 1161 621
spec 616 620 668
+ 611 613
= 1164 0
= 0 614
= 614 0
+ 620 1
+ 54 611
+ 1168 1169
+ 1 611
= 1171 611
+ 318 1
= 1173 318
= 1170 621
imp 1172 1175
imp 1174 1176
= 1171 8
+ 620 8
= 1170 1179
imp 1178 1180
imp 1174 1181
all 1182
= 1173 20
= 1170 540
imp 1178 1185
imp 1184 1186
all 1187
all 1188
+ 1 123
= 1190 8
+ 54 123
+ 1168 1192
= 1193 540
imp 1191 1194
imp 1184 1195
all 1196
all 1197
all 1198
+ 620 138
+ 1200 1192
= 1201 540
imp 534 1202
imp 1184 1203
all 1204
all 1205
all 1206
all 1207
+ 318 530
= 1209 20
+ 1200 538
= 1211 540
imp 534 1212
imp 1210 1213
all 1214
all 1215
all 1216
all 1217
all 1218
spec 549 318 668
spec 1219 1 1220
spec 1208 1 1221
spec 1199 611 1222
spec 1189 318 1223
spec 1183 611 1224
spec 1177 0 1225
spec 3 318 668
mp 1174 1226 1227
spec 6 611 668
mp 1172 1228 1229
= 611 1169
= 620 1168
+ 613 1
= 613 1233
= 611 0
+ 1233 0
= 614 1236
imp 1235 1237
imp 1234 1238
= 633 8
= 1122 11
imp 1235 1241
imp 1240 1242
all 1243
= 714 8
+ 714 20
= 1246 11
imp 511 1247
imp 1245 1248
all 1249
all 1250
spec 518 620 668
spec 1251 611 1252
spec 1244 1168 1253
spec 1239 1169 1254
= 613 0
+ 61 1
* 318 1257
* 318 1
= 1259 1
* 318 57
= 1261 318
= 1258 1168
imp 1260 1263
imp 1262 1264
= 1259 8
= 1258 1179
imp 1266 1267
imp 1262 1268
all 1269
= 1261 20
= 1258 540
imp 1266 1272
imp 1271 1273
all 1274
all 1275
+ 61 123
* 318 1277
= 1278 540
imp 1245 1279
imp 1271 1280
all 1281
all 1282
all 1283
* 318 138
= 1285 20
* 318 564
= 1287 540
imp 1245 1288
imp 1286 1289
all 1290
all 1291
all 1292
all 1293
spec 573 318 668
spec 1294 57 1295
spec 1284 1 1296
spec 1276 318 1297
spec 1270 1 1298
spec 1265 0 1299
spec 59 318 668
mp 1262 1300 1301
spec 52 318 668
mp 1260 1302 1303
= 0 1257
= 318 318
= 613 620
imp 115 1307
imp 1306 1308
= 318 8
= 633 65
imp 511 1311
imp 1310 1312
all 1313
all 1314
spec 557 318 668
spec 1315 0 1316
spec 1314 318 1317
spec 1309 1257 1318
refl 318
law 1320
mp 1306 1319 1321
+ 836 1
= 0 1323
= 1323 0
add0 0
law 1326
= 1323 2
spec 62 0 668
refl 1257
law 1330
subst 1328 61 0 1329 1331
subst 1325 2 0 1327 1332
subst 1324 1257 0 1333 1331
mp 1305 1322 1334
subst 1256 1258 1168 1304 1335
mp 1232 1255 1336
= 611 611
* 1 8
+ 1339 0
= 611 1340
imp 1235 1341
spec 527 0 668
spec 526 611 1343
spec 1342 611 1344
refl 611
law 1346
mp 1338 1345 1347
mp 1231 1337 1348
subst 1167 1170 621 1230 1349
refl 621
law 1351
subst 1166 621 621 1350 1352
+ 1169 1168
+ 611 1
= 1355 611
+ 1 318
= 1357 318
= 1354 621
imp 1356 1359
imp 1358 1360
= 1355 8
= 1354 1179
imp 1362 1363
imp 1358 1364
all 1365
= 1357 20
= 1354 540
imp 1362 1368
imp 1367 1369
all 1370
all 1371
+ 611 123
= 1373 8
+ 620 123
+ 1169 1375
= 1376 540
imp 1374 1377
imp 1367 1378
all 1379
all 1380
all 1381
+ 54 138
+ 1383 1375
= 1384 540
imp 534 1385
imp 1367 1386
all 1387
all 1388
all 1389
all 1390
+ 1 530
= 1392 20
+ 1383 538
= 1394 540
imp 534 1395
imp 1393 1396
all 1397
all 1398
all 1399
all 1400
all 1401
spec 549 1 668
spec 1402 318 1403
spec 1391 611 1404
spec 1382 1 1405
spec 1372 318 1406
spec 1366 611 1407
spec 1361 0 1408
spec 6 318 668
mp 1358 1409 1410
spec 3 611 668
mp 1356 1411 1412
+ 1339 611
= 611 1414
+ 1414 0
= 1164 1416
imp 1256 1417
imp 1415 1418
= 611 8
+ 611 633
= 1421 11
imp 831 1422
imp 1420 1423
all 1424
+ 611 20
= 1426 11
imp 511 1427
imp 1420 1428
all 1429
all 1430
spec 518 611 668
spec 1431 620 1432
spec 1425 1169 1433
spec 1419 1168 1434
+ 57 318
= 1436 0
+ 54 57
+ 54 318
+ 1438 1439
= 1436 611
+ 1 1
= 1442 1
= 1440 1169
imp 1441 1444
imp 1443 1445
= 1436 8
+ 54 8
= 1440 1448
imp 1447 1449
imp 1443 1450
all 1451
= 1442 20
= 1440 540
imp 1447 1454
imp 1453 1455
all 1456
all 1457
+ 57 123
= 1459 8
+ 1438 1192
= 1461 540
imp 1460 1462
imp 1453 1463
all 1464
all 1465
all 1466
+ 1383 1192
= 1468 540
imp 534 1469
imp 1453 1470
all 1471
all 1472
all 1473
all 1474
spec 1402 1 1403
spec 1475 57 1476
spec 1467 318 1477
spec 1458 1 1478
spec 1452 611 1479
spec 1446 0 1480
spec 3 1 668
mp 1443 1481 1482
+ 318 57
= 1484 0
s 1173
= 1486 204
refl 1486
law 1488
subst 1487 1173 318 1227 1489
addS 318 1
law 1491
subst 1485 1486 611 1490 1492
= 227 622
spec 18 57 668
spec 1494 318 1495
subst 1437 1484 611 1493 1496
mp 1441 1483 1497
= 318 1439
= 57 1438
+ 1339 57
= 57 1501
= 318 0
+ 1501 0
= 1436 1504
imp 1503 1505
imp 1502 1506
= 57 8
= 1436 11
imp 1503 1509
imp 1508 1510
all 1511
= 896 11
imp 511 1513
imp 1508 1514
all 1515
all 1516
spec 518 57 668
spec 1517 318 1518
spec 1512 1438 1519
spec 1507 1439 1520
= 57 57
= 57 0
= 57 1340
imp 1523 1524
spec 526 57 1343
spec 1525 57 1526
refl 57
law 1528
mp 1522 1527 1529
mp 1500 1521 1530
= 318 1340
imp 1503 1532
spec 526 318 1343
spec 1533 318 1534
mp 1306 1535 1321
mp 1499 1531 1536
subst 1437 1440 1169 1498 1537
spec 520 318 668
subst 1235 1436 1169 1538 1539
mp 1231 1435 1540
mp 1232 1541 1336
subst 1165 1354 621 1413 1542
subst 1165 621 621 1353 1543
mp 1162 1163 1544
intro 1545
mp 618 1160 1546
mp 1120 1547 668
mp 1139 1140 1548
intro 1549
mp 1121 1135 1550
gen 1551
mp 619 668 1552
* 318 776
+ 1554 57
+ 1555 0
= 1556 614
imp 1557 95
all 1558
imp 1559 95
= 1116 1555
imp 1561 95
all 1562
imp 1563 95
= 11 1122
imp 1565 95
all 1566
imp 1567 95
imp 1568 1167
imp 1127 1569
spec 225 621 668
spec 1570 624 1571
s 1555
+ 1573 0
= 1574 614
imp 1575 95
all 1576
imp 1577 95
imp 1578 95
* 318 778
+ 1580 57
s 1581
+ 1582 0
= 1583 8
imp 1584 95
all 1585
imp 1586 95
imp 1587 95
= 11 1581
imp 1589 95
all 1590
imp 1591 95
imp 1588 1592
spec 257 624 668
spec 1593 621 1594
s 614
+ 1596 0
= 1597 614
imp 1598 95
all 1599
imp 1600 95
spec 192 621 668
= 1597 1573
imp 1603 95
all 1604
imp 1605 95
s 1122
+ 1607 0
= 1608 1582
imp 1609 95
all 1610
imp 1611 95
= 1608 8
imp 1613 95
all 1614
imp 1615 95
imp 1587 1616
imp 1612 1617
+ 714 611
s 1619
+ 1620 0
= 1621 20
imp 1622 95
all 1623
imp 1624 95
= 1621 8
imp 1626 95
all 1627
imp 1628 95
imp 119 1629
imp 1625 1630
all 1631
s 624
s 621
spec 136 1634 668
spec 1632 1633 1635
spec 1618 621 1636
+ 1634 1
= 1638 1633
spec 1604 1 668
+ 1596 1
= 1641 0
s 611
+ 620 1643
= 0 1573
= 1573 0
+ 57 624
+ 57 1555
= 1648 0
+ 1438 621
+ 57 611
= 1651 1643
= 1650 1644
imp 1652 1653
imp 1358 1654
= 1651 8
= 1650 1179
imp 1656 1657
imp 1358 1658
all 1659
= 1650 540
imp 1656 1661
imp 1367 1662
all 1663
all 1664
+ 1438 1375
= 1666 540
imp 1460 1667
imp 1367 1668
all 1669
all 1670
all 1671
spec 1391 57 1404
spec 1672 611 1673
spec 1665 318 1674
spec 1660 1643 1675
spec 1655 0 1676
mp 1358 1677 1410
= 1651 0
+ 611 57
= 1680 0
s 1355
= 1682 204
refl 1682
law 1684
subst 1683 1355 611 1412 1685
addS 611 1
law 1687
subst 1681 1682 1643 1686 1688
spec 1494 611 1495
subst 1679 1680 1643 1689 1690
mp 1652 1678 1691
= 624 621
= 1555 0
= 1648 1504
imp 1694 1695
imp 1502 1696
= 1581 0
+ 57 1581
= 1699 11
imp 1698 1700
imp 1508 1701
all 1702
spec 1517 624 1518
spec 1703 1438 1704
spec 1697 621 1705
mp 1500 1706 1530
+ 620 318
+ 1708 1438
= 1484 611
= 1709 621
imp 1710 1711
imp 1174 1712
= 1484 8
= 1709 1179
imp 1714 1715
imp 1174 1716
all 1717
= 1709 540
imp 1714 1719
imp 1184 1720
all 1721
all 1722
+ 318 123
= 1724 8
+ 1708 1192
= 1726 540
imp 1725 1727
imp 1184 1728
all 1729
all 1730
all 1731
spec 1208 318 1221
spec 1732 57 1733
spec 1723 318 1734
spec 1718 611 1735
spec 1713 0 1736
mp 1174 1737 1227
mp 1710 1738 1493
= 623 1708
+ 613 318
= 1554 1741
+ 1741 0
= 1555 1743
imp 1523 1744
imp 1742 1745
= 1580 8
= 1581 11
imp 1523 1748
imp 1747 1749
all 1750
+ 123 57
* 318 1752
= 1753 8
+ 1753 20
= 1755 11
imp 511 1756
imp 1754 1757
all 1758
all 1759
spec 518 623 668
spec 1760 57 1761
spec 1751 1708 1762
spec 1746 1438 1763
= 1554 0
+ 61 57
* 318 1766
= 1767 1708
imp 1262 1768
imp 1262 1769
= 1261 8
= 1767 1179
imp 1771 1772
imp 1262 1773
all 1774
= 1767 540
imp 1771 1776
imp 1271 1777
all 1778
all 1779
spec 1284 57 1296
spec 1780 318 1781
spec 1775 318 1782
spec 1770 0 1783
mp 1262 1784 1301
mp 1262 1785 1301
= 622 1766
= 776 0
= 1554 620
imp 1788 1789
imp 1306 1790
= 1580 65
imp 966 1792
imp 1310 1793
all 1794
spec 1315 622 1316
spec 1795 318 1796
spec 1791 1766 1797
mp 1306 1798 1321
+ 1257 1438
+ 1 57
= 1801 57
= 869 57
= 1800 1766
imp 1802 1804
imp 1803 1805
= 1801 8
+ 61 8
= 1800 1808
imp 1807 1809
imp 1803 1810
all 1811
= 869 20
= 1800 540
imp 1807 1814
imp 1813 1815
all 1816
all 1817
+ 1257 1192
= 1819 540
imp 1191 1820
imp 1813 1821
all 1822
all 1823
all 1824
+ 61 138
+ 1826 1192
= 1827 540
imp 534 1828
imp 1813 1829
all 1830
all 1831
all 1832
all 1833
+ 57 530
= 1835 20
+ 1826 538
= 1837 540
imp 534 1838
imp 1836 1839
all 1840
all 1841
all 1842
all 1843
all 1844
spec 549 57 668
spec 1845 1 1846
spec 1834 1 1847
spec 1825 57 1848
spec 1818 57 1849
spec 1812 57 1850
spec 1806 0 1851
spec 3 57 668
mp 1803 1852 1853
spec 6 57 668
mp 1802 1854 1855
= 8 1323
+ 1323 0
= 776 1858
imp 1523 1859
imp 1857 1860
= 778 11
imp 1523 1862
imp 40 1863
all 1864
spec 518 0 668
spec 517 57 1866
spec 1865 1257 1867
spec 1861 1438 1868
mp 1305 1869 1334
mp 1500 1870 1530
subst 1788 1800 1766 1856 1871
mp 1787 1799 1872
subst 1765 1767 1708 1786 1873
mp 1740 1764 1874
mp 1500 1875 1530
subst 1694 1709 621 1739 1876
mp 1693 1707 1877
subst 1649 1650 1644 1692 1878
spec 520 624 668
subst 1646 1647 1644 1879 1880
refl 1633
law 1882
subst 1645 1633 1644 1881 1883
+ 54 1
+ 1644 1885
+ 1643 1
= 1887 1643
= 1886 1644
imp 1888 1889
imp 1174 1890
= 1887 8
= 1886 1179
imp 1892 1893
imp 1174 1894
all 1895
= 1886 540
imp 1892 1897
imp 1184 1898
all 1899
all 1900
+ 1643 123
= 1902 8
+ 1644 1192
= 1904 540
imp 1903 1905
imp 1184 1906
all 1907
all 1908
all 1909
spec 1208 1643 1221
spec 1910 1 1911
spec 1901 318 1912
spec 1896 1643 1913
spec 1891 0 1914
mp 1174 1915 1227
spec 3 1643 668
mp 1888 1916 1917
= 1 1885
= 1634 1644
+ 613 1643
= 1596 1921
= 1 0
+ 1921 0
= 1641 1924
imp 1923 1925
imp 1922 1926
= 1607 8
+ 1607 1
= 1929 11
imp 1923 1930
imp 1928 1931
all 1932
= 1620 8
+ 1620 20
= 1935 11
imp 511 1936
imp 1934 1937
all 1938
all 1939
spec 518 1634 668
spec 1940 1 1941
spec 1933 1644 1942
spec 1927 1885 1943
= 1596 0
+ 57 621
+ 57 614
= 1947 0
= 621 621
= 1947 1504
imp 1167 1950
imp 1502 1951
= 1122 0
+ 57 1122
= 1954 11
imp 1953 1955
imp 1508 1956
all 1957
spec 1517 621 1518
spec 1958 1438 1959
spec 1952 621 1960
mp 1500 1961 1530
mp 1949 1962 1350
subst 1948 1650 1644 1692 1963
spec 520 621 668
subst 1945 1946 1644 1964 1965
mp 1920 1944 1966
= 1 1
= 1 1340
imp 1923 1969
spec 526 1 1343
spec 1970 1 1971
refl 1
law 1973
mp 1968 1972 1974
mp 1919 1967 1975
subst 1642 1886 1644 1918 1976
subst 1642 1644 1633 1884 1977
mp 1639 1640 1978
intro 1979
mp 1606 1637 1980
mp 1578 1981 668
mp 1601 1602 1982
intro 1983
mp 1579 1595 1984
mp 1564 1572 1985
= 1597 1555
imp 1987 95
all 1988
imp 1989 95
imp 1990 95
imp 1616 95
imp 1992 1568
spec 257 621 668
spec 1993 624 1994
= 1574 1555
imp 1996 95
all 1997
imp 1998 95
spec 192 624 668
= 1574 1596
imp 2001 95
all 2002
imp 2003 95
= 1583 1607
imp 2005 95
all 2006
imp 2007 95
imp 1616 1587
imp 2008 2009
+ 1753 57
s 2011
+ 2012 0
= 2013 20
imp 2014 95
all 2015
imp 2016 95
= 2013 8
imp 2018 95
all 2019
imp 2020 95
imp 119 2021
imp 2017 2022
all 2023
spec 136 1633 668
spec 2024 1634 2025
spec 2010 624 2026
+ 1633 1
= 2028 1634
spec 2002 1 668
+ 1573 1
= 2031 0
= 0 1596
refl 1634
law 2034
subst 2033 1634 1644 1966 2035
= 1633 1644
= 1573 1921
= 2031 1924
imp 1923 2039
imp 2038 2040
= 1582 8
+ 1582 1
= 2043 11
imp 1923 2044
imp 2042 2045
all 2046
= 2012 8
+ 2012 20
= 2049 11
imp 511 2050
imp 2048 2051
all 2052
all 2053
spec 518 1633 668
spec 2054 1 2055
spec 2047 1644 2056
spec 2041 1885 2057
mp 2037 2058 1881
mp 1919 2059 1975
subst 2032 1886 1644 1918 2060
subst 2032 1644 1634 2036 2061
mp 2029 2030 2062
intro 2063
mp 2004 2027 2064
mp 1990 2065 668
mp 1999 2000 2066
intro 2067
mp 1991 1995 2068
mp 1560 1986 2069
gen 2070
mp 626 1553 2071
intro 2072
mp 629 1115 2073
intro 2074
mp 632 1040 2075
intro 2076
intro 2077
spec 232 0 668
= 227 318
imp 2080 95
all 2081
imp 2082 95
imp 323 231
imp 2083 2084
imp 119 231
imp 361 2086
all 2087
spec 136 57 668
spec 2088 318 2089
spec 2085 0 2090
spec 113 57 668
mp 2083 2091 2092
mp 323 2093 668
mp 231 2079 2094
imp 215 1008
imp 323 2096
all 2097
= 353 262
imp 2099 95
all 2100
imp 2101 95
imp 215 1079
imp 323 2103
all 2104
imp 2105 1089
imp 2102 2106
imp 1070 2107
spec 491 20 668
spec 2108 0 2109
mp 1047 2110 668
subst 1074 8 204 668 668
mp 450 2111 2112
= 10 138
imp 2114 95
all 2115
imp 2116 95
imp 2117 1079
imp 323 2118
spec 2119 0 668
mp 323 2120 668
refl 20
law 2122
subst 1048 20 9 668 2123
spec 186 0 668
spec 185 8 2125
mp 215 2126 668
subst 197 9 20 2124 2127
mp 595 2121 2128
intro 2129
intro 2130
gen 2131
mp 2098 2113 2132
mp 1054 668 2133
intro 2134
gen 2135
mp 207 2095 2136
intro 2137
dne 2138
intro 2139
intro 2140
intro 2141
intro 2142
gen 2143
gen 2144
mp 587 2078 2145
intro 2146
* 530 8
+ 2148 138
* 529 2149
= 2150 0
* 559 0
+ 2152 561
* 529 530
* 2154 8
* 529 138
+ 2155 2156
= 2157 0
+ 76 561
+ 159 2156
+ 159 0
= 2160 2161
refl 2159
law 2163
subst 2162 561 8 668 2164
+ 70 2156
= 2157 2166
refl 2153
law 2168
subst 2167 559 20 668 2169
subst 2158 2159 540 2165 2170
* 138 530
* 0 2172
* 123 530
+ 2173 2174
= 0 2157
+ 2173 561
* 530 529
* 8 2178
+ 2179 2156
+ 2179 0
= 2180 2181
* 0 529
= 535 2183
spec 72 530 668
spec 2184 123 2185
refl 2177
law 2187
subst 2182 561 2174 2186 2188
+ 0 2156
= 2157 2190
= 2155 0
* 2172 0
* 2178 8
= 2194 0
* 0 530
* 138 2196
* 8 529
* 530 2198
= 2199 0
* 0 138
* 2201 530
* 8 530
* 2203 0
* 8 537
= 2204 2205
spec 92 0 668
spec 91 138 2207
spec 2206 530 2208
* 563 530
* 2148 529
= 2211 2183
= 537 2196
spec 72 138 668
spec 2213 0 2214
refl 2210
law 2216
subst 2212 563 2201 2215 2217
= 0 2211
* 2148 0
* 530 65
= 2220 2221
* 529 8
* 2223 0
* 529 65
= 2224 2225
all 2226
spec 92 138 668
spec 2227 0 2228
spec 2222 530 2229
subst 2219 2210 2197 2230 2217
subst 2200 2210 2202 2218 2231
subst 2200 2202 2173 2209 2232
* 138 537
* 530 2223
= 2235 537
spec 2184 0 2185
refl 2234
law 2238
subst 2236 537 2196 2237 2239
* 2178 0
* 530 535
= 2241 2242
spec 2227 530 2228
spec 2243 0 2244
subst 2195 2234 2197 2240 2245
subst 2195 2197 2173 2233 2246
= 2155 70
spec 2184 138 2185
refl 2152
law 2250
subst 2248 559 2172 2249 2251
subst 2192 2193 2173 2247 2252
subst 2191 2152 2173 2253 2169
subst 2158 2177 2175 2189 2254
subst 2176 2153 2175 2255 2169
+ 2201 123
* 530 2257
+ 2203 138
* 529 2259
= 2260 0
* 530 2201
+ 2262 561
* 529 2203
+ 2264 2156
= 2265 0
= 2265 2190
= 2264 0
* 0 559
* 8 2154
= 2270 65
refl 2269
law 2272
subst 2271 559 2172 2249 2273
* 2196 138
* 2198 0
* 8 535
= 2276 2277
spec 91 530 2207
spec 2278 138 2279
* 537 138
* 2223 530
= 2282 2196
refl 2281
law 2284
subst 2283 537 2196 2237 2285
= 0 2282
v n7
* 2288 8
* 2289 0
* 2288 65
= 2290 2291
all 2292
spec 92 530 668
spec 2293 0 2294
spec 2226 138 2295
subst 2287 2281 2262 2296 2285
subst 2268 2281 2275 2286 2297
subst 2268 2275 2269 2280 2298
subst 2268 2269 2173 2274 2299
refl 2263
law 2301
subst 2267 2262 2173 2300 2302
subst 2266 2177 2175 2189 2303
+ 2203 0
* 529 2305
+ 2264 535
= 2306 2307
* 2288 11
* 2288 0
+ 2289 2310
= 2309 2311
all 2312
spec 80 530 668
spec 2313 2201 2314
spec 2308 123 2315
subst 2261 2263 2175 2304 2316
= 2150 535
+ 0 138
= 2149 2319
refl 564
law 2321
subst 2320 563 2201 2215 2322
refl 565
law 2324
subst 2318 564 2257 2323 2325
subst 2151 2258 2175 2317 2326
subst 2151 2175 2153 2256 2327
subst 2151 2153 540 2171 2328
intro 2329
intro 2330
gen 2331
gen 2332
gen 2333
gen 2334
gen 2335
gen 2336
mp 574 2147 2337
intro 2338
* 138 123
= 2340 0
* 8 20
* 20 123
= 2343 76
refl 2342
law 2345
subst 2344 20 0 668 2346
* 0 123
= 2340 2348
refl 551
law 2350
subst 2349 123 8 668 2351
subst 2341 2342 65 2347 2352
intro 2353
intro 2354
gen 2355
gen 2356
gen 2357
gen 2358
mp 558 2339 2359
intro 2360
+ 2289 530
+ 2223 138
+ 2362 2363
= 2364 0
* 531 0
+ 2366 533
+ 2288 529
* 2368 8
+ 530 138
+ 2369 2370
= 2371 0
+ 76 533
+ 159 2370
= 2374 2161
refl 2373
law 2376
subst 2375 533 8 668 2377
+ 70 2370
= 2371 2379
refl 2367
law 2381
subst 2380 531 20 668 2382
subst 2372 2373 540 2378 2383
+ 123 138
+ 2183 2385
+ 2196 2386
= 0 2371
+ 2196 2183
+ 2389 2385
* 8 2288
+ 2198 2391
+ 2392 0
+ 2391 0
+ 2198 2394
= 2393 2395
* 20 2288
+ 2397 8
+ 2398 0
+ 2397 11
= 2399 2400
all 2401
spec 26 2196 668
spec 2402 2183 2403
spec 2396 2385 2404
+ 2389 533
+ 2392 2370
= 2407 2393
+ 530 0
+ 0 530
= 2409 2410
spec 18 138 668
spec 2411 123 2412
refl 2406
law 2414
subst 2408 533 2385 2413 2415
+ 0 2370
= 2371 2417
= 2369 0
+ 530 529
* 2420 0
+ 529 2288
* 2422 8
= 2423 0
+ 537 535
+ 2223 2289
= 2426 0
+ 2196 535
+ 2198 2289
+ 2198 0
= 2429 2430
* 0 2288
= 2310 2432
spec 72 529 668
spec 2433 0 2434
refl 2428
law 2436
subst 2431 535 2183 2435 2437
+ 0 2289
= 2426 2439
refl 2425
law 2441
subst 2440 537 2196 2237 2442
subst 2427 2428 2389 2438 2443
* 2422 0
+ 535 2310
= 2445 2446
+ 2288 8
* 2448 0
+ 2310 65
= 2449 2450
all 2451
spec 86 530 668
spec 2452 529 2453
spec 2447 0 2454
subst 2424 2425 2389 2444 2455
= 2369 70
+ 2288 0
+ 0 2288
= 2458 2459
spec 18 529 668
spec 2460 530 2461
refl 2366
law 2463
subst 2457 531 2420 2462 2464
subst 2419 2421 2389 2456 2465
subst 2418 2366 2389 2466 2382
subst 2372 2406 2390 2416 2467
subst 2372 2390 2387 2405 2468
subst 2388 2367 2387 2469 2382
+ 2183 138
+ 2196 123
+ 2471 2472
+ 2391 530
+ 2198 138
+ 2474 2475
= 2476 0
+ 2196 2385
+ 2183 2478
+ 2391 2430
= 2480 2395
v n8
* 20 2482
+ 2483 11
+ 2483 0
+ 8 2485
= 2484 2486
all 2487
spec 37 2183 668
spec 2488 2196 2489
spec 2481 2385 2490
+ 138 2472
+ 2183 2492
+ 530 2475
+ 2391 2494
= 2495 2394
= 2494 0
+ 2196 533
+ 2198 2370
= 2499 2430
refl 2498
law 2501
subst 2500 533 2385 2413 2502
+ 530 2430
+ 2198 2409
= 2504 2505
+ 529 11
+ 529 0
+ 8 2508
= 2507 2509
all 2510
spec 37 138 668
spec 2511 2196 2512
spec 2506 123 2513
subst 2497 2498 2478 2503 2514
refl 2493
law 2516
subst 2496 2492 2478 2515 2517
+ 2474 0
+ 2391 2409
= 2519 2520
+ 2483 8
+ 2522 0
= 2523 2484
all 2524
spec 26 2183 668
spec 2525 138 2526
spec 2521 2472 2527
subst 2477 2493 2479 2518 2528
subst 2477 2479 2387 2491 2529
+ 2471 538
+ 2474 2363
= 2532 2519
= 2363 2319
refl 538
law 2535
subst 2534 537 2196 2237 2536
refl 2531
law 2538
subst 2533 538 2472 2537 2539
+ 0 2363
= 2364 2541
= 2362 2410
refl 536
law 2544
subst 2543 535 2183 2435 2545
refl 539
law 2547
subst 2542 536 2471 2546 2548
subst 2365 2531 2473 2540 2549
subst 2365 2473 2387 2530 2550
subst 2365 2387 2367 2470 2551
subst 2365 2367 540 2384 2552
intro 2553
intro 2554
gen 2555
gen 2556
gen 2557
gen 2558
gen 2559
gen 2560
gen 2561
mp 550 2361 2562
intro 2563
* 1 123
+ 2565 8
= 0 2566
= 2566 0
spec 6 0 668
= 2566 16
spec 55 20 668
refl 523
law 2572
subst 2570 522 1 2571 2573
subst 2568 5 0 2569 2574
subst 2567 523 0 2575 2573
subst 511 0 523 2576 668
intro 2577
gen 2578
gen 2579
gen 2580
mp 528 2564 2581
intro 2582
= 9 0
spec 18 0 668
spec 17 57 2585
= 0 776
s 2
= 968 204
refl 2588
law 2590
subst 2589 2 0 1327 2591
addS 0 1
law 2593
subst 1788 2588 204 2592 2594
refl 622
law 2596
subst 2587 622 204 2595 2597
subst 2584 622 227 2586 2598
gen 2599
mp 521 2583 2600
intro 2601
= 533 0
+ 8 20
+ 20 123
= 2605 28
refl 2604
law 2607
subst 2606 20 0 668 2608
+ 0 123
= 533 2610
refl 512
law 2612
subst 2611 123 8 668 2613
subst 2603 2604 11 2609 2614
intro 2615
intro 2616
gen 2617
gen 2618
gen 2619
gen 2620
mp 519 2602 2621
intro 2622
+ 778 0
= 2624 776
imp 2625 95
all 2626
imp 2627 95
+ 138 8
+ 2629 0
= 2630 21
imp 2631 95
all 2632
imp 2633 95
= 139 20
imp 2635 95
all 2636
imp 2637 95
imp 2634 2638
all 2639
spec 177 8 668
spec 2640 0 2641
spec 175 57 2642
= 180 776
imp 2644 95
all 2645
imp 2646 95
= 2624 179
imp 2648 95
all 2649
imp 2650 95
+ 1752 0
= 2652 288
imp 2653 95
all 2654
imp 2655 95
= 446 8
imp 2657 95
all 2658
imp 2659 95
= 2652 8
imp 2661 95
all 2662
imp 2663 95
imp 2660 2664
imp 2656 2665
+ 138 57
+ 2667 0
= 2668 20
imp 2669 95
all 2670
imp 2671 95
= 2668 8
imp 2673 95
all 2674
imp 2675 95
imp 119 2676
imp 2672 2677
all 2678
spec 136 776 668
spec 2679 9 2680
spec 2666 622 2681
= 776 9
imp 966 2664
spec 121 776 668
spec 2684 9 2685
= 0 179
refl 9
law 2688
subst 2687 9 764 983 2689
subst 966 764 9 2690 783
mp 2683 2686 2691
mp 2651 2682 2692
= 10 776
imp 2694 95
all 2695
imp 2696 95
= 446 179
imp 2698 95
all 2699
imp 2700 95
imp 197 2660
imp 2701 2702
= 353 20
imp 2704 95
all 2705
imp 2706 95
= 353 8
imp 2708 95
all 2709
imp 2710 95
imp 119 2711
imp 2707 2712
all 2713
spec 136 9 668
spec 2714 204 2715
spec 2703 622 2716
mp 184 2717 668
= 204 622
imp 2584 197
spec 121 204 668
spec 2720 622 2721
subst 2587 622 227 2586 2597
subst 2584 227 622 2723 2599
mp 2719 2722 2724
mp 2697 2718 2725
mp 2647 2693 2726
mp 2628 2643 2727
intro 2728
gen 2729
gen 2730
mp 509 2623 2731
intro 2732
= 563 20
imp 2734 95
all 2735
imp 2736 95
= 537 123
imp 2738 95
all 2739
imp 2740 95
* 138 65
= 2742 20
spec 2739 65 668
* 530 75
= 2745 0
* 138 8
* 2747 0
* 530 20
* 2749 8
= 2750 0
= 2750 70
refl 2748
law 2753
subst 2752 2747 123 668 2754
subst 2751 493 20 668 2755
= 0 2750
* 2749 0
* 530 76
= 2758 2759
spec 2227 8 2228
spec 2760 0 2761
subst 2757 2748 2742 2762 2754
subst 2746 2748 20 2756 2763
mp 2743 2744 2764
intro 2765
mp 2741 668 2766
intro 2767
gen 2768
mp 496 668 2769
intro 2770
dne 2771
mp 2737 668 2772
intro 2773
gen 2774
mp 496 668 2775
intro 2776
dne 2777
intro 2778
intro 2779
gen 2780
gen 2781
gen 2782
mp 506 2733 2783
intro 2784
= 268 138
imp 2786 95
all 2787
imp 2788 95
imp 2102 95
imp 2789 2790
imp 2791 95
imp 2792 119
all 2793
imp 2794 477
imp 323 2795
all 2796
imp 2797 95
imp 346 2798
imp 2799 95
imp 487 2800
imp 2800 487
imp 2802 95
imp 2801 2803
spec 471 8 668
mp 2802 668 668
intro 2806
intro 2807
mp 2804 2805 2808
intro 2809
dne 2810
= 11 123
imp 2812 95
all 2813
imp 2814 95
imp 2815 1008
imp 323 2816
spec 2817 0 668
mp 323 2818 668
imp 2660 95
imp 2820 2815
spec 257 8 668
spec 2821 0 2822
imp 2792 95
all 2824
spec 310 20 668
= 353 138
imp 2827 95
all 2828
imp 2829 95
spec 192 123 668
* 288 288
+ 2832 0
= 2833 138
imp 2834 95
all 2835
imp 2836 95
= 353 2832
imp 2838 95
all 2839
imp 2840 95
s 530
+ 2842 0
* 352 352
= 2843 2844
imp 2845 95
all 2846
imp 2847 95
+ 2844 0
= 2849 8
imp 2850 95
all 2851
imp 2852 95
= 2843 8
imp 2854 95
all 2855
imp 2856 95
imp 2853 2857
imp 2848 2858
s 529
+ 2860 0
= 2861 20
imp 2862 95
all 2863
imp 2864 95
= 2861 8
imp 2866 95
all 2867
imp 2868 95
imp 119 2869
imp 2865 2870
all 2871
* 179 179
spec 136 288 668
spec 2872 2873 2874
spec 2859 123 2875
mp 2841 2876 668
= 2833 259
imp 2878 95
all 2879
imp 2880 95
= 2849 436
imp 2882 95
all 2883
imp 2884 95
= 437 8
imp 2886 95
all 2887
imp 2888 95
imp 2889 2853
imp 2885 2890
* 2842 2842
+ 2892 0
= 2893 20
imp 2894 95
all 2895
imp 2896 95
= 2893 8
imp 2898 95
all 2899
imp 2900 95
imp 119 2901
imp 2897 2902
all 2903
* 0 0
spec 136 2873 668
spec 2904 2905 2906
spec 2891 123 2907
= 2849 75
imp 2909 95
all 2910
imp 2911 95
imp 2711 2912
imp 2707 2913
= 2843 123
imp 2915 95
all 2916
imp 2917 95
* 2842 20
+ 2919 0
= 2920 159
imp 2921 95
all 2922
imp 2923 95
imp 119 2924
imp 2918 2925
all 2926
= 2861 123
imp 2928 95
all 2929
imp 2930 95
* 2860 20
+ 2932 0
= 2933 159
imp 2934 95
all 2935
imp 2936 95
imp 119 2937
imp 2931 2938
all 2939
all 2940
spec 168 179 668
spec 2941 0 2942
spec 2927 179 2943
spec 2914 0 2944
= 446 20
imp 2946 95
all 2947
imp 2948 95
imp 132 2711
imp 357 2950
= 2843 20
imp 2952 95
all 2953
imp 2954 95
imp 119 2857
imp 2955 2956
all 2957
spec 136 179 668
spec 2958 8 2959
spec 2951 0 2960
mp 2949 2961 668
= 268 530
imp 2963 95
all 2964
imp 2965 95
= 2843 262
imp 2967 95
all 2968
imp 2969 95
imp 2970 95
imp 2966 2971
imp 2972 95
imp 2973 132
spec 2974 0 668
mp 2792 2975 668
mp 119 2962 2976
mp 2660 2945 2977
mp 2660 2978 2977
mp 2881 2908 2979
mp 2789 668 668
intro 2981
intro 2982
mp 2791 668 2983
intro 2984
dne 2985
mp 2789 2980 2986
mp 2837 2877 2987
mp 2830 2831 2988
mp 95 668 2989
intro 2990
gen 2991
mp 2825 2826 2992
intro 2993
dne 2994
intro 2995
mp 255 2823 2996
mp 215 2819 2997
mp 476 2998 668
intro 2999
intro 3000
intro 3001
gen 3002
mp 2797 1041 3003
intro 3004
mp 2800 2811 3005
intro 3006
intro 3007
intro 3008
gen 3009
gen 3010
mp 492 2785 3011
intro 3012
mp 323 668 668
intro 3014
intro 3015
mp 335 668 3016
intro 3017
dne 3018
mp 323 668 3019
imp 453 95
all 3021
spec 310 8 668
= 180 123
imp 3024 95
all 3025
imp 3026 95
= 76 123
imp 3028 95
all 3029
imp 3030 95
imp 2660 337
imp 1047 3032
imp 501 3033
spec 350 8 668
spec 3034 20 3035
mp 3031 3036 668
mp 346 3037 668
spec 2703 20 2716
= 446 9
imp 3040 95
all 3041
imp 3042 95
imp 132 3043
spec 186 8 668
spec 3044 0 3045
imp 2792 132
spec 3047 0 668
mp 453 3048 668
mp 119 3046 3049
mp 184 3039 3050
imp 2792 2117
spec 386 20 668
mp 1047 668 668
intro 3054
intro 3055
mp 1053 668 3056
intro 3057
dne 3058
mp 1047 3053 3059
spec 3052 0 3060
mp 453 3061 668
mp 595 3051 3062
mp 3027 3038 3063
mp 1054 3064 668
mp 95 668 3065
intro 3066
gen 3067
mp 3022 3023 3068
intro 3069
dne 3070
intro 3071
intro 3072
intro 3073
gen 3074
mp 463 3020 3075
intro 3076
intro 3077
mp 467 668 3078
spec 434 0 668
mp 323 3080 668
mp 337 3081 668
imp 2973 119
all 3083
imp 3084 1008
imp 323 3085
spec 3086 0 668
imp 1523 95
imp 3088 323
imp 231 3089
spec 221 57 668
spec 3090 0 3091
imp 1923 95
imp 3093 231
imp 108 3094
spec 221 1 668
spec 3095 0 3096
spec 108 0 668
mp 108 3097 3098
= 20 1
imp 3100 95
spec 411 0 668
spec 410 20 3102
= 70 20
spec 474 8 668
= 2342 0
= 0 75
= 76 865
spec 72 8 668
spec 3108 0 3109
refl 65
law 3111
subst 3107 65 70 3110 3112
subst 3106 65 20 668 3113
mp 3104 3105 3114
intro 3115
mp 476 3103 3116
= 1 20
= 227 123
imp 3119 95
all 3120
imp 3121 95
imp 231 3093
spec 200 1 668
spec 3123 20 3124
spec 2085 20 2090
mp 2083 3126 2092
mp 1047 3127 668
mp 3122 3125 3128
subst 1048 20 1 668 2123
mp 3118 3129 3130
intro 3131
mp 3101 3117 3132
subst 202 1 0 668 1974
mp 202 3133 3134
intro 3135
mp 3093 3099 3136
mp 231 3092 3137
= 8 20
imp 511 95
imp 2660 3140
spec 200 8 668
spec 3141 20 3142
mp 3027 3143 668
subst 330 0 57 668 746
spec 59 8 668
subst 588 57 0 3145 3146
subst 3107 65 8 3147 3112
subst 511 65 20 668 3148
mp 3139 3144 3149
intro 3150
subst 328 57 0 668 1529
mp 328 3151 3152
intro 3153
mp 3088 3138 3154
mp 323 3087 3155
= 437 138
imp 3157 95
all 3158
imp 3159 95
* 123 123
+ 3161 0
= 3162 530
imp 3163 95
all 3164
imp 3165 95
imp 3166 2974
= 437 529
imp 3168 95
all 3169
imp 3170 95
= 268 529
imp 3172 95
all 3173
imp 3174 95
= 2861 262
imp 3176 95
all 3177
imp 3178 95
imp 3179 95
imp 3175 3180
imp 3181 95
imp 3182 119
imp 3171 3183
all 3184
spec 457 123 668
spec 3185 8 3186
spec 3167 0 3187
+ 551 0
= 3189 138
imp 3190 95
all 3191
imp 3192 95
= 437 551
imp 3194 95
all 3195
imp 3196 95
= 3162 2340
imp 3198 95
all 3199
imp 3200 95
+ 2340 0
= 3202 8
imp 3203 95
all 3204
imp 3205 95
= 3162 8
imp 3207 95
all 3208
imp 3209 95
imp 3206 3210
imp 3201 3211
* 138 138
+ 3213 0
= 3214 20
imp 3215 95
all 3216
imp 3217 95
= 3214 8
imp 3219 95
all 3220
imp 3221 95
imp 119 3222
imp 3218 3223
all 3224
spec 136 259 668
spec 3225 75 3226
spec 3212 123 3227
= 28 20
imp 3229 95
all 3230
imp 3231 95
= 28 123
imp 3233 95
all 3234
imp 3235 95
= 124 138
imp 3237 95
all 3238
imp 3239 95
= 3162 2747
imp 3241 95
all 3242
imp 3243 95
imp 132 3244
imp 3240 3245
= 139 530
imp 3247 95
all 3248
imp 3249 95
= 158 2148
imp 3251 95
all 3252
imp 3253 95
imp 119 3254
imp 3250 3255
all 3256
= 2409 123
imp 3258 95
all 3259
imp 3260 95
+ 2749 0
= 3262 159
imp 3263 95
all 3264
imp 3265 95
imp 119 3266
imp 3261 3267
all 3268
all 3269
spec 168 8 668
spec 3270 20 3271
spec 3257 8 3272
spec 3246 8 3273
imp 128 95
= 139 8
imp 3276 95
all 3277
imp 3278 95
imp 3279 95
= 11 138
imp 3281 95
all 3282
imp 3283 95
imp 3280 3284
spec 217 20 668
spec 3285 8 3286
mp 3275 3287 668
mp 3236 3274 3288
spec 103 8 668
mp 3232 3289 3290
mp 3197 3228 3291
= 75 123
= 551 0
imp 3294 3206
spec 121 75 668
spec 3295 123 3296
mp 3293 3297 668
mp 3193 3292 3298
mp 3160 3188 3299
mp 2792 3300 668
intro 3301
gen 3302
mp 2794 3156 3303
mp 476 3304 3116
mp 95 668 3305
intro 3306
all 3047
spec 3086 8 668
mp 346 3309 668
= 3162 138
imp 3311 95
all 3312
imp 3313 95
= 3214 530
imp 3315 95
all 3316
imp 3317 95
imp 2973 3279
imp 3318 3319
spec 3185 20 3186
spec 3320 0 3321
= 3162 551
imp 3323 95
all 3324
imp 3325 95
= 3214 2340
imp 3327 95
all 3328
imp 3329 95
imp 3206 3222
imp 3330 3331
* 530 530
+ 3333 0
= 3334 20
imp 3335 95
all 3336
imp 3337 95
= 3334 8
imp 3339 95
all 3340
imp 3341 95
imp 119 3342
imp 3338 3343
all 3344
spec 136 436 668
spec 3345 75 3346
spec 3332 123 3347
= 124 123
imp 3349 95
all 3350
imp 3351 95
= 139 138
imp 3353 95
all 3354
imp 3355 95
= 3214 2747
imp 3357 95
all 3358
imp 3359 95
imp 3279 3360
imp 3356 3361
= 2409 530
imp 3363 95
all 3364
imp 3365 95
= 3262 2148
imp 3367 95
all 3368
imp 3369 95
imp 119 3370
imp 3366 3371
all 3372
= 2508 123
imp 3374 95
all 3375
imp 3376 95
* 529 20
+ 3378 0
= 3379 159
imp 3380 95
all 3381
imp 3382 95
imp 119 3383
imp 3377 3384
all 3385
all 3386
spec 168 20 668
spec 3387 20 3388
spec 3373 20 3389
spec 3362 8 3390
spec 103 20 668
mp 3352 3391 3392
mp 128 3393 668
mp 3326 3348 3394
mp 3193 3395 3298
mp 3314 3322 3396
mp 2792 3397 668
intro 3398
gen 3399
mp 3308 3310 3400
mp 3031 3401 668
mp 95 668 3402
intro 3403
mp 211 3307 3404
intro 3405
dne 3406
mp 95 668 3407
intro 3408
gen 3409
mp 326 668 3410
intro 3411
dne 3412
intro 3413
mp 251 668 668
intro 3415
intro 3416
mp 425 668 3417
intro 3418
dne 3419
mp 251 3414 3420
intro 3421
mp 425 668 3016
intro 3423
dne 3424
mp 323 3422 3425
intro 3426
mp 426 668 668
intro 3428
intro 3429
mp 428 668 3430
intro 3431
dne 3432
mp 426 3427 3433
intro 3434
mp 327 668 668
intro 3436
intro 3437
mp 428 668 3438
intro 3439
dne 3440
mp 327 3435 3441
intro 3442
mp 429 3443 668
mp 95 668 3444
intro 3445
gen 3446
mp 431 3082 3447
intro 3448
dne 3449
intro 3450
dne 3451
intro 3452
mp 463 668 668
intro 3454
intro 3455
mp 465 668 3456
intro 3457
dne 3458
mp 463 3453 3459
intro 3460
mp 465 668 3016
intro 3462
dne 3463
mp 323 3461 3464
intro 3465
mp 466 3466 668
intro 3467
mp 468 3079 3468
intro 3469
gen 3470
mp 472 3013 3471
intro 3472
spec 256 8 733
= 446 123
imp 3475 95
all 3476
imp 3477 95
spec 192 20 668
+ 262 0
= 3480 123
imp 3481 95
all 3482
imp 3483 95
= 353 2873
imp 3485 95
all 3486
imp 3487 95
+ 2873 0
= 3489 8
imp 3490 95
all 3491
imp 3492 95
imp 3493 2711
imp 3488 3494
* 204 204
spec 2958 3496 2959
spec 3495 20 3497
mp 450 668 668
intro 3499
intro 3500
mp 452 668 3501
intro 3502
dne 3503
mp 450 3498 3504
= 3480 436
imp 3506 95
all 3507
imp 3508 95
= 3489 3161
imp 3510 95
all 3511
imp 3512 95
imp 3210 3493
imp 3513 3514
= 2833 20
imp 3516 95
all 3517
imp 3518 95
= 2833 8
imp 3520 95
all 3521
imp 3522 95
imp 119 3523
imp 3519 3524
all 3525
spec 136 3496 668
spec 3526 259 3527
spec 3515 20 3528
= 3489 159
imp 3530 95
all 3531
imp 3532 95
imp 197 3533
imp 3027 3534
= 446 138
imp 3536 95
all 3537
imp 3538 95
* 288 20
+ 3540 0
= 3541 2747
imp 3542 95
all 3543
imp 3544 95
imp 119 3545
imp 3539 3546
all 3547
* 352 20
+ 3549 0
= 3550 159
imp 3551 95
all 3552
imp 3553 95
imp 119 3554
imp 357 3555
all 3556
all 3557
spec 168 204 668
spec 3558 8 3559
spec 3548 204 3560
spec 3535 8 3561
mp 251 3562 668
mp 251 3563 668
mp 3509 3529 3564
mp 441 3565 668
mp 3484 3505 3566
mp 3478 3479 3567
intro 3568
mp 424 3474 3569
intro 3570
intro 3571
gen 3572
gen 3573
gen 3574
mp 458 3473 3575
intro 3576
spec 399 0 668
mp 323 3578 668
mp 337 3579 668
imp 595 95
imp 323 3581
imp 3582 95
imp 3583 95
imp 476 3584
imp 3585 95
imp 3586 95
all 3587
imp 3588 95
spec 3587 0 668
spec 410 8 3102
mp 327 3591 668
= 1 8
spec 3123 8 3124
spec 2085 8 2090
mp 2083 3595 2092
mp 346 3596 668
mp 361 3594 3597
refl 8
law 3599
subst 481 8 1 668 3600
mp 3593 3598 3601
intro 3602
mp 408 3592 3603
mp 202 3604 3134
intro 3605
mp 3093 3099 3606
mp 231 3092 3607
mp 328 668 3152
intro 3609
mp 3088 3608 3610
mp 323 668 3611
spec 221 0 668
spec 220 8 3613
spec 422 0 668
spec 421 8 3615
mp 327 3616 668
mp 408 3617 3603
mp 215 3614 3618
mp 388 3619 668
mp 251 3612 3620
intro 3621
mp 426 3436 3622
intro 3623
mp 429 3590 3624
intro 3625
intro 3626
mp 388 668 668
intro 3628
intro 3629
mp 390 668 3630
intro 3631
dne 3632
mp 388 3627 3633
intro 3634
mp 329 668 668
intro 3636
intro 3637
mp 390 668 3638
intro 3639
dne 3640
mp 329 3635 3641
intro 3642
mp 391 668 668
intro 3644
intro 3645
mp 393 668 3646
intro 3647
dne 3648
mp 391 3643 3649
intro 3650
mp 393 668 3438
intro 3652
dne 3653
mp 327 3651 3654
intro 3655
mp 394 3656 668
mp 3589 668 3657
intro 3658
gen 3659
mp 396 3580 3660
intro 3661
dne 3662
intro 3663
intro 3664
gen 3665
mp 435 3577 3666
intro 3667
= 2161 20
imp 3669 95
all 3670
imp 3671 95
= 124 159
imp 3673 95
all 3674
imp 3675 95
= 139 157
imp 3677 95
all 3678
imp 3679 95
= 158 8
imp 3681 95
all 3682
imp 3683 95
imp 3684 3279
imp 3680 3685
= 2409 20
imp 3687 95
all 3688
imp 3689 95
= 2409 8
imp 3691 95
all 3692
imp 3693 95
imp 119 3694
imp 3690 3695
all 3696
spec 136 20 668
spec 3697 76 3698
spec 3686 8 3699
= 139 2747
imp 3701 95
all 3702
imp 3703 95
imp 231 3704
spec 418 20 668
spec 3705 0 3706
mp 202 668 3134
intro 3708
mp 3093 3099 3709
mp 231 3707 3710
mp 3676 3700 3711
= 159 0
imp 3713 3684
spec 121 76 668
spec 3714 8 3715
mp 312 3716 668
mp 3672 3712 3717
intro 3718
* 20 1
mul0 20
law 3721
= 159 493
refl 76
law 3724
subst 3723 0 1 668 3725
subst 3713 3720 1 3722 3726
= 0 159
subst 3728 76 8 668 3725
subst 511 76 1 3727 3729
mp 407 668 3730
intro 3731
mp 203 3719 3732
mp 128 668 3733
intro 3734
gen 3735
mp 314 668 3736
intro 3737
dne 3738
intro 3739
intro 3740
gen 3741
gen 3742
mp 423 3668 3743
intro 3744
* 20 57
+ 3746 0
= 3747 75
imp 3748 95
all 3749
imp 3750 95
= 28 3746
imp 3752 95
all 3753
imp 3754 95
* 123 57
= 124 3756
imp 3757 95
all 3758
imp 3759 95
+ 3756 0
= 3761 8
imp 3762 95
all 3763
imp 3764 95
imp 3765 132
imp 3760 3766
imp 119 3279
imp 2638 3768
all 3769
* 8 57
spec 136 8 668
spec 3770 3771 3772
spec 3767 65 3773
= 8 3771
imp 511 132
spec 121 8 668
spec 3776 3771 3777
= 0 3746
refl 3771
law 3780
subst 3779 3771 8 3146 3781
mp 3775 3778 3782
mp 3755 3774 3783
= 3761 159
imp 3785 95
all 3786
imp 3787 95
imp 231 3788
imp 3352 3789
= 158 2747
imp 3791 95
all 3792
imp 3793 95
imp 119 3794
imp 3356 3795
all 3796
spec 3270 8 3271
spec 3797 57 3798
spec 3790 0 3799
mp 3232 3800 3290
mp 231 3801 668
mp 3751 3784 3802
intro 3803
gen 3804
gen 3805
mp 419 3745 3806
intro 3807
spec 405 0 668
subst 327 8 1 668 668
mp 404 3809 3810
mp 202 668 3811
intro 3812
intro 3813
intro 3814
gen 3815
gen 3816
mp 412 3808 3817
intro 3818
spec 55 0 668
= 0 1339
refl 54
law 3822
subst 3821 54 8 668 3823
subst 511 54 1 3820 3824
mp 407 668 3825
intro 3826
gen 3827
mp 403 668 3828
intro 3829
dne 3830
intro 3831
gen 3832
mp 406 3819 3833
intro 3834
imp 481 95
imp 3836 95
imp 329 3837
imp 3838 95
imp 3839 95
imp 476 3840
imp 3841 95
imp 3842 95
all 3843
imp 3844 95
spec 3843 0 668
mp 388 3636 668
intro 3847
mp 391 3436 3848
intro 3849
mp 394 3846 3850
intro 3851
mp 3845 668 3852
intro 3853
dne 3854
intro 3855
intro 3856
gen 3857
mp 333 3014 3858
intro 3859
mp 336 668 3860
intro 3861
dne 3862
intro 3863
intro 3864
gen 3865
mp 400 3835 3866
intro 3867
imp 453 595
imp 1047 3869
spec 383 8 668
spec 3870 0 3871
mp 346 3872 668
mp 287 3873 668
intro 3874
gen 3875
intro 3876
gen 3877
mp 387 3868 3878
intro 3879
imp 132 95
imp 3881 595
spec 253 8 668
spec 3882 0 3883
= 180 20
imp 3885 95
all 3886
imp 3887 95
spec 192 8 668
= 437 20
imp 3890 95
all 3891
imp 3892 95
= 180 436
imp 3894 95
all 3895
imp 3896 95
= 446 3161
imp 3898 95
all 3899
imp 3900 95
imp 3210 2660
imp 3901 3902
spec 2714 259 2715
spec 3903 8 3904
spec 379 8 668
mp 346 3906 668
mp 3897 3905 3907
= 437 259
imp 3909 95
all 3910
imp 3911 95
= 3162 436
imp 3913 95
all 3914
imp 3915 95
imp 2889 3210
imp 3916 3917
spec 3225 2905 3226
spec 3918 8 3919
= 3162 75
imp 3921 95
all 3922
imp 3923 95
imp 132 3924
imp 128 3925
spec 3270 0 3271
spec 166 8 3927
spec 3926 0 3928
mp 119 3929 668
mp 119 3930 668
mp 3912 3920 3931
mp 280 668 668
intro 3933
intro 3934
mp 286 668 3935
intro 3936
dne 3937
mp 280 3932 3938
mp 3893 3908 3939
mp 3888 3889 3940
intro 3941
mp 211 3884 3942
intro 3943
intro 3944
gen 3945
gen 3946
mp 384 3880 3947
intro 3948
s 836
+ 3950 0
= 3951 259
imp 3952 95
all 3953
imp 3954 95
= 10 3950
imp 3956 95
all 3957
imp 3958 95
s 838
= 180 3960
imp 3961 95
all 3962
imp 3963 95
+ 3960 0
= 3965 8
imp 3966 95
all 3967
imp 3968 95
imp 3969 197
imp 3964 3970
imp 119 2660
imp 2949 3972
all 3973
s 61
spec 136 204 668
spec 3974 3975 3976
spec 3971 2905 3977
= 204 3975
spec 2720 3975 2721
= 0 3950
= 3950 0
= 3950 204
refl 3975
law 3984
subst 3983 61 0 1329 3985
subst 3982 204 622 2598 3986
subst 3982 622 227 2586 3987
subst 3981 3975 227 3988 3985
subst 2584 227 3975 3989 2599
mp 3979 3980 3990
mp 3959 3978 3991
= 3965 436
imp 3993 95
all 3994
imp 3995 95
imp 2889 3969
imp 3996 3997
* 57 123
s 3999
+ 4000 0
= 4001 20
imp 4002 95
all 4003
imp 4004 95
= 4001 8
imp 4006 95
all 4007
imp 4008 95
imp 119 4009
imp 4005 4010
all 4011
spec 136 3975 668
spec 4012 2905 4013
spec 3998 2905 4014
= 3965 75
imp 4016 95
all 4017
imp 4018 95
imp 119 4019
imp 361 4020
imp 346 4021
= 3965 159
imp 4023 95
all 4024
imp 4025 95
imp 119 4026
imp 361 4027
imp 1047 4028
all 4029
all 4030
spec 373 57 668
spec 4031 0 4032
spec 4030 0 4033
spec 4022 0 4034
mp 323 4035 668
mp 231 4036 2094
spec 103 0 668
mp 103 4037 4038
mp 3955 4015 4039
= 2905 2905
= 259 0
imp 4042 2889
spec 121 2905 668
spec 4043 2905 4044
refl 2905
law 4046
mp 4041 4045 4047
mp 272 4040 4048
mp 3955 3992 4049
intro 4050
gen 4051
mp 380 3949 4052
intro 4053
= 363 3549
imp 4055 95
all 4056
imp 4057 95
s 561
+ 4059 0
* 2842 123
= 4060 4061
imp 4062 95
all 4063
imp 4064 95
+ 4061 0
= 4066 8
imp 4067 95
all 4068
imp 4069 95
= 4060 8
imp 4071 95
all 4072
imp 4073 95
imp 4070 4074
imp 4065 4075
s 2156
+ 4077 0
= 4078 20
imp 4079 95
all 4080
imp 4081 95
= 4078 8
imp 4083 95
all 4084
imp 4085 95
imp 119 4086
imp 4082 4087
all 4088
* 288 8
s 159
spec 136 4091 668
spec 4089 4090 4092
spec 4076 76 4093
+ 157 57
+ 4095 0
= 4096 3549
imp 4097 95
all 4098
imp 4099 95
= 363 4095
imp 4101 95
all 4102
imp 4103 95
+ 561 57
= 4060 4105
imp 4106 95
all 4107
imp 4108 95
+ 4105 0
= 4110 8
imp 4111 95
all 4112
imp 4113 95
imp 4114 4074
imp 4109 4115
+ 159 57
spec 4089 4117 4092
spec 4116 4090 4118
= 4091 4117
= 362 0
imp 4121 4074
spec 121 4091 668
spec 4122 4117 4123
* 8 123
+ 57 4125
= 0 4095
= 4095 0
+ 4125 57
* 20 138
+ 4130 0
+ 0 4130
= 4131 4132
spec 18 4125 668
spec 4133 57 4134
= 4095 622
= 563 2201
spec 72 123 668
spec 4137 8 4138
refl 4117
law 4140
subst 4136 159 4125 4139 4141
subst 4128 4129 4126 4135 4142
subst 4127 4117 4126 4143 4141
s 4125
+ 4130 57
= 0 4146
= 4146 0
+ 4125 1
s 4149
+ 4130 1
s 4151
= 4152 204
add0 4125
law 4154
refl 4150
law 4156
subst 4153 4149 4125 4155 4157
addS 4125 1
law 4159
subst 4148 4150 4145 4158 4160
refl 4129
law 4162
subst 4147 4129 4145 4161 4163
= 362 204
refl 4091
law 4166
subst 4165 159 4125 4139 4167
subst 4121 4145 4129 4164 4168
subst 4121 4129 4126 4135 4169
subst 4121 4126 4117 4144 4170
mp 4120 4124 4171
mp 4104 4119 4172
+ 157 20
+ 4174 0
= 4175 3549
imp 4176 95
all 4177
imp 4178 95
= 4096 4174
imp 4180 95
all 4181
imp 4182 95
+ 561 123
= 4110 4184
imp 4185 95
all 4186
imp 4187 95
+ 4184 0
= 4189 8
imp 4190 95
all 4191
imp 4192 95
imp 4193 4114
imp 4188 4194
+ 2156 57
+ 4196 0
= 4197 20
imp 4198 95
all 4199
imp 4200 95
= 4197 8
imp 4202 95
all 4203
imp 4204 95
imp 119 4205
imp 4201 4206
all 4207
+ 159 8
spec 136 4117 668
spec 4208 4209 4210
spec 4195 4090 4211
= 158 157
imp 4213 95
all 4214
imp 4215 95
+ 561 0
= 4217 561
imp 4218 95
all 4219
imp 4220 95
+ 561 8
= 4110 4222
imp 4223 95
all 4224
imp 4225 95
imp 231 4226
imp 4221 4227
+ 2156 0
= 4229 2156
imp 4230 95
all 4231
imp 4232 95
+ 2156 20
+ 4234 0
+ 2156 8
= 4235 4236
imp 4237 95
all 4238
imp 4239 95
imp 119 4240
imp 4233 4241
all 4242
* 2288 530
+ 4244 0
= 4245 123
imp 4246 95
all 4247
imp 4248 95
+ 4244 20
+ 4250 0
= 4251 146
imp 4252 95
all 4253
imp 4254 95
imp 119 4255
imp 4249 4256
all 4257
all 4258
spec 155 159 668
spec 4259 159 4260
spec 4243 57 4261
spec 4228 8 4262
spec 103 159 668
mp 4216 4263 4264
mp 361 4265 668
mp 4183 4212 4266
= 4209 4090
= 4174 0
imp 4269 4193
spec 121 4209 668
spec 4270 4090 4271
+ 8 4125
= 0 3549
= 3549 0
* 1459 8
+ 57 138
* 4277 20
= 4278 0
+ 836 159
+ 838 157
= 4281 0
+ 8 159
+ 20 157
= 4284 28
refl 4283
law 4286
subst 4285 159 4125 4139 4287
+ 0 157
= 4281 4289
refl 4280
law 4291
subst 4290 836 8 844 4292
subst 4282 4283 4273 4288 4293
* 4277 0
+ 61 563
= 4295 4296
spec 860 123 861
spec 4297 8 4298
subst 4279 4280 4273 4294 4299
= 3549 865
= 352 0
= 139 2319
spec 18 123 668
spec 4303 57 4304
= 0 2667
= 2667 0
+ 123 1
s 4308
+ 138 1
s 4310
= 4311 204
add0 123
law 4313
refl 4309
law 4315
subst 4312 4308 123 4314 4316
addS 123 1
law 4318
subst 4307 4309 288 4317 4319
refl 1752
law 4321
subst 4306 1752 288 4320 4322
subst 4302 1752 1459 4305 4323
refl 4090
law 4325
subst 4301 288 1459 4324 4326
subst 4275 4276 4273 4300 4327
subst 4274 4090 4273 4328 4326
+ 4125 8
spec 4133 8 4134
= 4174 45
refl 4209
law 4333
subst 4332 159 4125 4139 4334
subst 4269 4330 4273 4331 4335
subst 4269 4273 4090 4329 4336
mp 4268 4272 4337
mp 4179 4267 4338
mp 4100 4173 4339
mp 4058 4094 4340
= 2843 138
imp 4342 95
all 4343
imp 4344 95
= 4066 2747
imp 4346 95
all 4347
imp 4348 95
imp 132 4349
imp 4345 4350
= 2861 530
imp 4352 95
all 4353
imp 4354 95
= 2933 2148
imp 4356 95
all 4357
imp 4358 95
imp 119 4359
imp 4355 4360
all 4361
s 2288
+ 4363 0
= 4364 123
imp 4365 95
all 4366
imp 4367 95
* 4363 20
+ 4369 0
= 4370 159
imp 4371 95
all 4372
imp 4373 95
imp 119 4374
imp 4368 4375
all 4376
all 4377
spec 168 288 668
spec 4378 20 4379
spec 4362 8 4380
spec 4351 0 4381
mp 357 4382 668
mp 119 4383 668
mp 3554 4341 4384
intro 4385
intro 4386
intro 4387
gen 4388
gen 4389
gen 4390
gen 4391
mp 374 4054 4392
intro 4393
= 20 57
imp 4395 95
imp 3140 337
imp 4396 4397
imp 501 4398
spec 341 8 668
spec 4399 0 4400
mp 315 4401 668
imp 323 3088
spec 200 57 668
spec 4403 8 4404
mp 346 4405 668
subst 481 8 57 668 3600
mp 1508 4406 4407
intro 4408
mp 317 4402 4409
spec 3141 0 3142
mp 197 4411 668
mp 198 4410 4412
intro 4413
intro 4414
intro 4415
gen 4416
gen 4417
mp 351 4394 4418
intro 4419
mp 333 668 668
intro 4421
intro 4422
mp 335 668 4423
intro 4424
dne 4425
spec 332 8 4426
mp 315 4427 668
mp 317 4428 668
mp 115 668 4429
intro 4430
intro 4431
intro 4432
intro 4433
gen 4434
gen 4435
mp 342 4420 4436
intro 4437
= 268 179
imp 4439 95
all 4440
imp 4441 95
s 179
+ 4443 0
= 4444 262
imp 4445 95
all 4446
imp 4447 95
imp 4448 95
imp 4442 4449
imp 4450 95
imp 4451 95
all 4452
imp 4453 95
imp 310 4454
all 4455
= 268 1
imp 4457 95
all 4458
imp 4459 95
= 227 262
imp 4461 95
all 4462
imp 4463 95
imp 4464 95
imp 4460 4465
imp 4466 95
imp 4467 95
all 4468
imp 4469 95
ind 310
spec 4468 1 668
mp 247 4472 668
intro 4473
mp 4470 4471 4474
= 268 352
imp 4476 95
all 4477
imp 4478 95
s 352
+ 4480 0
= 4481 262
imp 4482 95
all 4483
imp 4484 95
imp 4485 95
imp 4479 4486
imp 4487 95
imp 4488 95
all 4489
imp 4490 95
imp 453 4491
spec 306 8 668
spec 4492 0 4493
mp 287 4494 668
mp 304 668 4495
intro 4496
gen 4497
mp 309 668 4498
intro 4499
dne 4500
intro 4501
gen 4502
mp 4456 4475 4503
mp 311 4438 4504
intro 4505
= 3480 179
imp 4507 95
all 4508
imp 4509 95
s 9
* 4511 4511
= 4444 4512
imp 4513 95
all 4514
imp 4515 95
imp 4516 95
imp 4510 4517
imp 4518 95
spec 302 204 668
* 4443 4443
= 10 4521
imp 4522 95
all 4523
imp 4524 95
imp 4525 95
imp 3493 4526
imp 4527 95
= 11 2873
imp 4529 95
all 4530
imp 4531 95
= 262 0
imp 4532 4533
imp 3493 4534
spec 225 3496 668
spec 4535 9 4536
= 294 8
imp 4538 95
all 4539
imp 4540 95
imp 4541 95
= 11 288
imp 4543 95
all 4544
imp 4545 95
imp 4542 4546
spec 257 9 668
spec 4547 3496 4548
mp 4449 4549 668
mp 4510 4537 4550
mp 284 668 668
intro 4552
intro 4553
mp 286 668 4554
intro 4555
dne 4556
mp 284 4551 4557
spec 275 204 668
subst 4528 3496 9 4558 4559
mp 4519 4520 4560
intro 4561
mp 304 668 4562
intro 4563
spec 302 0 668
= 28 179
imp 4566 95
all 4567
imp 4568 95
imp 132 2889
imp 441 4570
= 3162 20
imp 4572 95
all 4573
imp 4574 95
imp 119 3210
imp 4575 4576
all 4577
spec 136 2905 668
spec 4578 8 4579
spec 4571 9 4580
mp 280 4581 3938
spec 113 8 668
mp 4569 4582 4583
mp 4442 668 4584
mp 4448 4585 668
intro 4586
mp 4451 4565 4587
intro 4588
mp 304 668 4589
intro 4590
mp 4449 4564 4591
intro 4592
dne 4593
intro 4594
gen 4595
gen 4596
mp 307 4506 4597
intro 4598
spec 103 2905 668
mp 272 668 4600
spec 266 0 668
mp 266 4601 4602
intro 4603
gen 4604
mp 276 4599 4605
intro 4606
s 2905
+ 0 0
+ 4608 4609
= 4610 3496
spec 264 4609 668
+ 260 748
= 4613 0
+ 0 2905
+ 0 4615
+ 57 4616
= 0 262
* 227 227
* 764 764
= 4620 0
+ 227 4615
spec 806 0 807
spec 805 4615 4623
* 0 227
+ 938 4625
* 8 764
+ 914 4627
= 4628 0
+ 227 4625
+ 764 4627
= 4631 803
= 4627 0
+ 58 2905
+ 3771 259
+ 0 259
= 4635 4636
spec 59 0 668
refl 4634
law 4639
subst 4637 58 0 4638 4640
* 8 227
+ 3771 65
= 4642 4643
spec 80 0 668
spec 79 57 4645
spec 4644 0 4646
subst 4633 4634 4615 4641 4647
refl 4630
law 4649
subst 4632 4625 4615 4648 4650
+ 0 4627
= 4628 4652
= 914 0
= 923 0
+ 57 61
= 926 227
refl 4656
law 4658
subst 4657 61 0 1329 4659
+ 0 836
= 923 4661
refl 939
law 4663
subst 4662 240 57 933 4664
subst 4655 4656 227 4660 4665
spec 940 0 946
subst 4654 939 227 4666 4667
refl 4626
law 4669
subst 4653 938 227 4668 4670
subst 4629 4630 4622 4651 4671
spec 860 0 861
spec 859 227 4673
subst 4621 4626 4622 4672 4674
subst 4621 4622 4617 4624 4675
* 227 204
* 764 9
= 4678 857
refl 4677
law 4680
subst 4679 204 227 2599 4681
* 0 9
= 262 4683
refl 3496
law 4685
subst 4684 204 227 2599 4686
subst 4533 4677 4619 4682 4687
subst 4533 4619 4617 4676 4688
subst 4618 3496 4617 4689 4686
+ 57 2905
+ 4691 4609
+ 57 259
+ 4693 748
= 4694 0
+ 2905 4609
+ 57 4696
+ 259 748
+ 57 4698
= 4699 227
= 4698 0
+ 2905 0
+ 0 4702
+ 259 8
+ 8 4704
= 4705 11
= 268 4636
spec 18 2905 668
spec 4707 0 4708
refl 4703
law 4710
subst 4706 4702 4615 4709 4711
+ 259 11
+ 8 268
= 4713 4714
+ 436 11
+ 8 437
= 4716 4717
all 4718
spec 37 2905 668
spec 4719 0 4720
spec 4715 0 4721
subst 4701 4703 4616 4712 4722
refl 4697
law 4724
subst 4700 4696 4616 4723 4725
+ 4693 0
+ 57 268
= 4727 4728
spec 806 2905 807
spec 4729 4609 4730
subst 4695 4697 4617 4726 4731
+ 0 748
= 4613 4733
= 260 0
+ 2905 57
spec 4707 57 4708
+ 259 57
= 0 4738
= 4738 0
+ 2905 1
s 4741
+ 259 1
s 4743
= 4744 204
add0 2905
law 4746
refl 4742
law 4748
subst 4745 4741 2905 4747 4749
addS 2905 1
law 4751
subst 4740 4742 4608 4750 4752
refl 4736
law 4754
subst 4739 4736 4608 4753 4755
subst 4735 4736 4691 4737 4756
refl 4610
law 4758
subst 4734 4608 4691 4757 4759
subst 4614 4692 4617 4732 4760
subst 4614 4617 3496 4690 4761
mp 4611 4612 4762
intro 4763
gen 4764
mp 267 4607 4765
intro 4766
imp 215 95
spec 253 0 668
spec 252 8 4769
mp 4768 4770 668
mp 197 668 4771
intro 4772
dne 4773
intro 4774
gen 4775
gen 4776
mp 258 4767 4777
intro 4778
imp 3881 2815
spec 217 8 668
spec 4780 0 4781
mp 211 4782 668
mp 215 3614 4783
spec 3776 0 3777
subst 330 0 8 668 746
mp 115 4785 4786
mp 119 668 4787
intro 4788
mp 388 4784 4789
intro 4790
gen 4791
gen 4792
mp 254 4779 4793
intro 4794
+ 234 1
= 4796 1
spec 237 1 668
= 4796 0
add0 1
law 4800
= 4796 2
mul0 1
law 4803
refl 4796
law 4805
subst 4802 234 1 4804 4806
subst 4799 1442 1 4801 4807
mp 4797 4798 4808
intro 4809
mp 239 668 4810
= 869 240
spec 242 1 668
= 869 0
= 0 240
refl 240
law 4816
subst 4815 240 57 933 4817
subst 4814 57 240 4818 873
mp 4812 4813 4819
intro 4820
mp 244 4811 4821
intro 4822
mp 247 4795 4823
intro 4824
spec 209 0 668
spec 3123 0 3124
mp 231 4827 668
subst 330 0 1 668 746
mp 1923 4828 4829
intro 4830
mp 203 4826 4831
intro 4832
gen 4833
mp 233 4825 4834
intro 4835
spec 2714 0 2715
spec 3973 8 4837
imp 3140 2660
imp 132 4839
spec 221 8 668
spec 4840 0 4841
mp 119 4842 668
mp 198 4843 668
mp 197 4838 4844
mp 215 4845 668
mp 3888 3889 4846
intro 4847
dne 4848
intro 4849
intro 4850
gen 4851
gen 4852
mp 226 4836 4853
intro 4854
mp 203 4826 668
spec 355 0 668
+ 352 8
= 4858 0
= 0 144
refl 146
law 4861
subst 4860 146 20 668 4862
subst 1048 20 146 4863 2123
= 4858 139
subst 481 8 204 668 3600
+ 57 2610
+ 123 204
+ 138 9
= 0 4869
= 4869 0
+ 123 227
+ 138 764
= 4873 0
+ 57 124
+ 57 2629
= 4876 227
spec 4303 0 4304
refl 4875
law 4879
subst 4877 124 2610 4878 4880
+ 138 227
+ 57 139
= 4882 4883
+ 530 11
+ 8 2409
= 4885 4886
all 4887
spec 37 123 668
spec 4888 57 4889
spec 4884 0 4890
subst 4874 4875 4867 4881 4891
= 4869 139
refl 4868
law 4894
subst 4893 204 227 2599 4895
subst 4871 4872 4867 4892 4896
subst 4870 4868 4867 4897 4895
+ 1459 0
+ 4277 8
= 4900 0
+ 4277 0
= 4902 4883
spec 806 123 807
spec 4903 0 4904
subst 4901 4875 4867 4881 4905
= 4858 16
refl 446
law 4908
subst 4907 288 1459 4324 4909
subst 4859 4899 4867 4906 4910
subst 4859 4867 4868 4898 4911
subst 4865 204 8 4866 4912
subst 4859 146 20 4864 4913
mp 2946 4857 4914
intro 4915
mp 357 668 4916
intro 4917
gen 4918
mp 207 4856 4919
intro 4920
dne 4921
mp 2949 668 4922
intro 4923
= 123 0
= 123 124
= 0 4308
add0 20
law 4928
refl 969
law 4930
subst 4927 969 20 4929 4931
subst 4926 1 0 4829 4932
subst 4925 28 8 668 4933
mp 40 668 4934
intro 4935
dne 4936
mp 2949 668 4937
intro 4938
mp 203 4924 4939
intro 4940
dne 4941
mp 2949 668 4942
intro 4943
gen 4944
mp 118 668 4945
intro 4946
dne 4947
intro 4948
intro 4949
gen 4950
gen 4951
mp 222 4855 4952
intro 4953
= 11 179
imp 4955 95
all 4956
imp 4957 95
imp 255 4958
all 4959
imp 217 4960
all 4961
imp 108 95
= 11 1
imp 4964 95
all 4965
imp 4966 95
imp 4963 4967
all 4968
ind 217
mp 108 668 3098
intro 4971
dne 4972
intro 4973
gen 4974
mp 4969 4970 4975
= 28 288
imp 4977 95
all 4978
imp 4979 95
= 11 352
imp 4981 95
all 4982
imp 4983 95
spec 185 20 2125
spec 3285 0 668
= 353 9
imp 4987 95
all 4988
imp 4989 95
imp 3279 4990
spec 186 20 668
spec 4991 0 4992
mp 132 4993 668
subst 2711 204 8 4866 4994
mp 2949 668 4995
intro 4996
mp 3881 4986 4997
mp 2815 4985 4998
subst 4984 204 8 4866 4999
mp 4980 668 5000
intro 5001
gen 5002
mp 207 4856 5003
intro 5004
dne 5005
mp 4958 668 5006
intro 5007
spec 108 9 668
subst 4546 1 0 4829 5009
mp 4958 668 5010
intro 5011
mp 203 5008 5012
intro 5013
dne 5014
intro 5015
gen 5016
intro 5017
gen 5018
mp 4962 4976 5019
mp 218 4954 5020
intro 5021
= 204 1
imp 5023 95
= 9 204
imp 5025 95
all 5026
imp 5027 95
imp 5024 5028
imp 209 5029
all 5030
imp 1968 95
= 1 204
imp 5033 95
all 5034
imp 5035 95
imp 5032 5036
ind 209
mp 1968 668 1974
intro 5039
dne 5040
intro 5041
mp 5037 5038 5042
= 204 204
spec 5026 0 668
refl 204
law 5046
mp 5044 5045 5047
intro 5048
intro 5049
intro 5050
gen 5051
mp 5031 5043 5052
mp 210 5022 5053
intro 5054
mp 197 4838 668
spec 121 0 668
spec 120 8 5057
subst 481 8 0 668 3600
mp 330 5058 5059
mp 215 5056 5060
mp 3888 3889 5061
intro 5062
intro 5063
gen 5064
gen 5065
mp 201 5055 5066
intro 5067
nz 0
law 5069
+ 8 204
= 5071 967
+ 0 9
= 5073 2
= 9 1
imp 5074 5075
+ 0 179
= 5077 16
= 179 8
imp 5078 5079
all 5080
spec 49 204 668
spec 5081 1 5082
spec 5076 8 5083
+ 20 9
= 5085 0
+ 179 8
= 5087 0
= 0 969
refl 967
law 5090
subst 5089 967 8 973 5091
subst 5088 8 967 5092 668
+ 57 16
= 0 5087
+ 896 8
= 5096 0
+ 57 21
= 5098 227
spec 781 0 782
refl 804
law 5101
subst 5099 11 16 5100 5102
spec 910 0 911
subst 5097 804 5094 5103 5104
= 5087 16
refl 10
law 5107
subst 5106 9 764 983 5108
subst 5088 803 5094 5105 5109
subst 5095 10 5094 5110 5108
+ 8 227
+ 20 764
= 5113 0
spec 768 0 774
subst 5114 804 5094 5103 5115
= 5085 28
refl 5071
law 5118
subst 5117 204 227 2599 5119
subst 5086 5112 5094 5116 5120
subst 5086 5094 10 5111 5121
subst 5086 10 967 5093 5122
mp 5072 5084 5123
mp 5023 5070 5124
mp 95 668 5125
intro 5126
gen 5127
mp 190 668 5128
intro 5129
dne 5130
intro 5131
gen 5132
mp 193 5068 5133
intro 5134
spec 2699 0 668
+ 288 8
= 5137 204
= 0 146
refl 28
law 5140
subst 5139 28 8 668 5141
subst 481 8 28 5142 3600
= 5137 0
+ 57 45
s 28
s 146
= 0 5147
= 5147 0
+ 45 57
+ 8 123
+ 5151 57
= 5152 0
+ 0 896
= 5112 804
spec 37 0 668
spec 36 57 5156
spec 5155 20 5157
+ 0 778
+ 8 1752
= 5160 11
= 124 2610
spec 18 20 668
spec 5162 57 5163
refl 5159
law 5165
subst 5161 778 896 5164 5166
+ 5151 0
= 5168 770
spec 26 0 668
spec 25 20 5170
spec 5169 57 5171
subst 5153 5159 5154 5167 5172
subst 5153 5154 5145 5158 5173
s 45
= 0 5152
+ 45 1
s 5177
+ 5151 1
s 5179
= 5180 204
add0 45
law 5182
refl 5178
law 5184
subst 5181 5177 45 5183 5185
addS 45 1
law 5187
subst 5153 5178 5175 5186 5188
refl 5150
law 5190
subst 5176 5150 5175 5189 5191
= 5147 204
spec 5162 0 5163
refl 5146
law 5195
subst 5193 28 45 5194 5196
subst 5149 5175 5150 5192 5197
subst 5149 5150 5145 5174 5198
subst 5148 5146 5145 5199 5196
+ 1459 8
= 5201 0
+ 57 146
= 5203 227
refl 767
law 5205
subst 5204 28 45 5194 5206
= 4899 4875
spec 806 20 807
spec 5208 0 5209
subst 5202 767 5145 5207 5210
= 5137 16
= 288 0
= 0 1752
= 1752 0
= 4309 204
refl 970
law 5217
subst 5216 969 20 4929 5218
addS 20 1
law 5220
subst 5215 970 179 5219 5221
refl 778
law 5223
subst 5214 778 179 5222 5224
subst 5213 778 896 5164 5225
refl 180
law 5227
subst 5212 179 896 5226 5228
subst 5144 909 5145 5211 5229
subst 5144 5145 5146 5200 5230
subst 5138 28 8 5143 5231
mp 181 5136 5232
intro 5233
mp 2701 668 5234
intro 5235
gen 5236
mp 118 668 5237
intro 5238
dne 5239
intro 5240
gen 5241
gen 5242
mp 187 5135 5243
intro 5244
spec 141 0 668
+ 124 8
= 5247 21
= 2630 124
= 2629 123
imp 5249 5250
+ 530 20
+ 5252 0
= 5253 11
= 5252 8
imp 5254 5255
all 5256
spec 43 124 668
spec 5257 20 5258
spec 5251 8 5259
+ 2629 20
= 5261 0
+ 0 5151
+ 144 8
= 0 5264
= 5264 0
+ 20 138
+ 5267 8
= 5268 0
+ 8 2610
spec 772 0 773
spec 35 123 5271
+ 20 2629
= 5273 28
refl 770
law 5275
subst 5274 124 2610 4878 5276
+ 5267 0
+ 20 139
= 5278 5279
spec 791 123 792
spec 5280 0 5281
subst 5269 770 5270 5277 5282
subst 5269 5270 5263 5272 5283
= 5264 16
spec 4303 8 4304
refl 170
law 5287
subst 5285 146 5151 5286 5288
subst 5266 5168 5263 5284 5289
subst 5265 170 5263 5290 5288
+ 2610 8
+ 8 138
+ 5293 20
= 5294 0
+ 0 146
+ 8 144
= 5297 11
refl 5296
law 5299
subst 5298 146 5151 5286 5300
+ 5293 0
+ 8 139
= 5302 5303
spec 25 123 5170
spec 5304 8 5305
subst 5295 5296 5263 5301 5306
= 5261 45
refl 5247
law 5309
subst 5308 124 2610 4878 5310
subst 5262 5292 5263 5307 5311
subst 5262 5263 170 5291 5312
subst 5262 170 21 668 5313
mp 5248 5260 5314
mp 125 5246 5315
intro 5316
mp 143 668 5317
intro 5318
gen 5319
mp 173 668 5320
intro 5321
dne 5322
intro 5323
gen 5324
gen 5325
gen 5326
mp 178 5245 5327
intro 5328
= 4217 157
imp 5330 95
all 5331
imp 5332 95
= 4229 561
imp 5334 95
all 5335
imp 5336 95
+ 4125 563
+ 561 5338
= 5339 157
spec 5335 5338 668
+ 4130 70
+ 2156 5342
= 5343 2348
+ 530 8
= 0 530
+ 529 20
= 0 5347
refl 5345
law 5349
subst 5348 5345 138 668 5350
refl 138
law 5352
subst 5346 138 5345 5351 5353
* 5347 8
+ 4130 5355
+ 2156 5356
* 5347 0
= 5357 5358
= 0 2629
refl 124
law 5361
subst 5360 124 20 668 5362
subst 1048 20 124 5363 2123
= 5357 0
+ 4125 2174
+ 2196 5366
+ 70 5367
* 5345 124
* 5347 2629
= 0 5370
= 5370 0
+ 8 530
* 5373 2610
+ 20 529
* 5375 5293
= 5376 0
+ 70 4125
+ 2196 2174
+ 5378 5379
+ 2342 4130
* 138 529
+ 2198 5382
+ 5381 5383
= 5384 0
+ 4125 5379
+ 70 5386
+ 4130 5383
+ 2342 5388
+ 2342 0
= 5389 5390
+ 4130 2430
+ 2198 4131
= 5392 5393
+ 2174 11
+ 2174 0
+ 8 5396
= 5395 5397
all 5398
spec 37 4125 668
spec 5399 2196 5400
spec 5394 2174 5401
refl 5387
law 5403
subst 5391 5386 5367 5402 5404
+ 5381 0
+ 2342 4131
= 5406 5407
+ 2343 8
+ 5409 0
+ 2343 11
= 5410 5411
all 5412
spec 26 70 668
spec 5413 4125 5414
spec 5408 5379 5415
subst 5385 5387 5368 5405 5416
* 8 2610
* 530 2610
+ 5418 5419
* 20 5293
* 529 5293
+ 5421 5422
= 5423 0
+ 5378 5419
+ 5381 5422
= 5426 5406
= 5422 0
+ 537 561
+ 2223 2156
= 5430 0
+ 2196 561
+ 2198 2156
= 5433 2430
refl 5432
law 5435
subst 5434 561 2174 2186 5436
= 5430 2190
refl 5429
law 5439
subst 5438 537 2196 2237 5440
subst 5431 5432 5379 5437 5441
* 529 11
+ 2223 535
= 5443 5444
spec 2313 0 2314
spec 5445 123 5446
subst 5428 5429 5379 5442 5447
refl 5425
law 5449
subst 5427 5419 5379 5448 5450
+ 0 5422
= 5423 5452
= 5421 0
+ 65 4125
+ 75 4130
= 5456 4132
refl 5455
law 5458
subst 5457 65 70 3110 5459
* 123 11
+ 159 493
= 5461 5462
all 5463
spec 80 8 668
spec 5464 0 5465
spec 78 123 5466
subst 5454 5455 5378 5460 5467
refl 5420
law 5469
subst 5453 5418 5378 5468 5470
subst 5424 5425 5380 5451 5471
* 5375 0
+ 76 535
= 5473 5474
* 146 0
+ 493 65
= 5476 5477
all 5478
spec 86 8 668
spec 5479 530 5480
spec 5475 2610 5481
subst 5377 5420 5380 5472 5482
subst 5377 5380 5368 5417 5483
* 5373 124
* 5375 2629
= 5486 5473
refl 5485
law 5488
subst 5487 124 2610 4878 5489
* 0 2629
= 5370 5491
+ 0 529
= 2508 5493
spec 18 530 668
spec 5494 8 5495
refl 5369
law 5497
subst 5492 5345 5373 5496 5498
subst 5372 5485 5374 5490 5499
subst 5372 5374 5368 5484 5500
subst 5371 5369 5368 5501 5498
+ 2196 4125
+ 70 5503
+ 2174 5504
+ 2198 4130
+ 2342 5506
+ 5382 5507
= 5508 0
+ 2174 5503
+ 70 5510
+ 5382 5506
+ 2342 5512
= 5513 5390
= 5512 0
+ 2174 4125
+ 2196 5516
+ 5382 4130
+ 2198 5518
= 5519 2430
+ 5382 0
+ 0 5382
= 5521 5522
spec 18 2174 668
spec 5523 4125 5524
refl 5517
law 5526
subst 5520 5516 5366 5525 5527
+ 5382 2430
+ 2198 5521
= 5529 5530
* 530 2288
+ 5532 11
+ 5532 0
+ 8 5534
= 5533 5535
all 5536
spec 37 2174 668
spec 5537 2196 5538
spec 5531 4125 5539
subst 5515 5517 5367 5528 5540
refl 5511
law 5542
subst 5514 5510 5367 5541 5543
+ 5382 5390
+ 2342 5521
= 5545 5546
spec 5537 70 5538
spec 5547 5503 5548
subst 5509 5511 5368 5544 5549
* 5345 0
+ 4125 5551
+ 2174 5552
+ 5382 5356
= 5554 5521
= 5356 0
+ 70 2196
+ 4125 5557
+ 2342 2198
+ 4130 5559
= 5560 0
+ 4125 2196
+ 70 5562
+ 4130 2198
+ 2342 5564
= 5565 5390
spec 4133 2196 4134
refl 5563
law 5568
subst 5566 5562 5503 5567 5569
+ 4130 5390
= 5571 5407
spec 5399 70 5400
spec 5572 2196 5573
subst 5561 5563 5504 5570 5574
= 5356 4131
= 5355 0
* 5373 0
* 5375 8
= 5579 0
+ 65 537
+ 75 2223
= 5582 0
+ 70 537
+ 2342 2223
= 5585 5390
refl 5584
law 5587
subst 5586 537 2196 2237 5588
+ 0 2223
= 5582 5590
refl 5581
law 5592
subst 5591 65 70 3110 5593
subst 5583 5584 5557 5589 5594
spec 5475 0 5481
subst 5580 5581 5557 5595 5596
= 5355 70
refl 5551
law 5599
subst 5598 5345 5373 5496 5600
subst 5577 5578 5557 5597 5601
refl 5552
law 5603
subst 5576 5551 5557 5602 5604
subst 5556 5558 5504 5575 5605
refl 5553
law 5607
subst 5555 5552 5504 5606 5608
+ 0 5356
= 5357 5610
+ 561 5552
refl 5612
law 5613
subst 5611 561 2174 2186 5614
subst 5365 5553 5505 5609 5615
subst 5365 5505 5368 5550 5616
subst 5365 5368 5369 5502 5617
subst 5359 124 20 5364 5618
subst 5344 5345 138 5354 5619
mp 5340 5341 5620
intro 5621
mp 5337 668 5622
intro 5623
gen 5624
mp 127 668 5625
intro 5626
dne 5627
mp 5333 668 5628
intro 5629
gen 5630
mp 142 668 5631
intro 5632
dne 5633
intro 5634
intro 5635
gen 5636
gen 5637
gen 5638
gen 5639
mp 169 5329 5640
intro 5641
+ 530 123
+ 5643 0
= 5644 144
imp 5645 95
all 5646
imp 5647 95
+ 529 138
+ 5649 0
= 5650 5643
imp 5651 95
all 5652
imp 5653 95
+ 5643 11
= 5655 144
spec 5652 11 668
+ 5649 21
= 5658 2610
+ 5347 0
= 5658 5660
= 5658 0
+ 123 530
+ 8 5663
+ 0 5664
+ 5345 124
+ 5347 2629
= 0 5667
= 5667 0
+ 5373 2610
+ 5375 5293
= 5671 0
+ 0 5663
+ 8 5673
spec 35 5663 5271
+ 530 2610
+ 8 5676
+ 529 5293
+ 20 5678
= 5679 28
= 5678 0
+ 0 5643
+ 8 5649
= 5683 11
spec 5494 123 5495
refl 5682
law 5686
subst 5684 5643 5663 5685 5687
+ 2288 11
+ 8 2458
= 5689 5690
all 5691
spec 37 530 668
spec 5692 0 5693
spec 2510 123 5694
subst 5681 5682 5673 5688 5695
refl 5677
law 5697
subst 5680 5676 5673 5696 5698
+ 5375 0
+ 20 2508
= 5700 5701
spec 791 530 792
spec 5702 2610 5703
subst 5672 5677 5674 5699 5704
subst 5672 5674 5665 5675 5705
+ 5373 124
+ 5375 2629
= 5708 5700
refl 5707
law 5710
subst 5709 124 2610 4878 5711
+ 0 2629
= 5667 5713
refl 5666
law 5715
subst 5714 5345 5373 5496 5716
subst 5669 5707 5670 5712 5717
subst 5669 5670 5665 5706 5718
subst 5668 5666 5665 5719 5716
+ 5663 16
+ 138 529
+ 5722 2604
= 5723 0
+ 0 5373
+ 123 5725
+ 8 5375
+ 138 5727
= 5728 0
+ 123 5373
+ 0 5730
+ 138 5375
+ 8 5732
= 5733 11
+ 138 28
= 5735 5279
spec 4888 8 4889
spec 5736 530 5737
refl 5731
law 5739
subst 5734 5730 5664 5738 5740
+ 138 11
= 5742 5303
spec 4888 0 4889
spec 5743 5373 5744
subst 5729 5731 5665 5741 5745
+ 530 16
+ 123 5747
+ 529 2604
+ 138 5749
= 5750 139
= 5749 0
+ 0 5345
+ 8 5347
= 5754 11
refl 5753
law 5756
subst 5755 5345 5373 5496 5757
spec 2510 8 5694
subst 5752 5753 5725 5758 5759
refl 5748
law 5761
subst 5751 5747 5725 5760 5762
+ 5722 0
+ 138 2508
= 5764 5765
+ 5345 0
= 5767 4885
all 5768
spec 26 123 668
spec 5769 530 5770
spec 5766 16 5771
subst 5724 5748 5726 5763 5772
subst 5724 5726 5665 5746 5773
+ 5663 11
+ 5722 21
= 5776 5764
refl 5775
law 5778
subst 5777 11 16 5100 5779
+ 0 21
= 5658 5781
refl 5655
law 5783
subst 5782 5643 5663 5685 5784
subst 5662 5775 5721 5780 5785
subst 5662 5721 5665 5774 5786
subst 5662 5665 5666 5720 5787
subst 5661 124 20 5364 5788
subst 5659 5345 138 5354 5789
mp 5656 5657 5790
intro 5791
mp 5654 668 5792
intro 5793
gen 5794
mp 127 668 5795
intro 5796
dne 5797
mp 5648 668 5798
intro 5799
gen 5800
mp 142 668 5801
intro 5802
dne 5803
intro 5804
intro 5805
gen 5806
gen 5807
gen 5808
gen 5809
mp 156 5642 5810
intro 5811
= 5742 20
spec 3259 11 668
+ 530 21
= 5815 0
= 5815 16
= 0 5252
refl 2629
law 5819
subst 5818 2629 123 668 5820
refl 123
law 5822
subst 1083 123 2629 5821 5823
+ 0 5293
+ 5252 8
= 0 5826
= 5826 0
+ 20 530
+ 5829 8
= 5830 0
+ 8 2319
spec 35 138 5271
+ 20 5345
= 5834 28
spec 2411 0 2412
refl 5303
law 5837
subst 5835 139 2319 5836 5838
+ 5829 0
+ 20 2409
= 5840 5841
spec 791 138 792
spec 5842 0 5843
subst 5831 5303 5832 5839 5844
subst 5831 5832 5825 5833 5845
= 5826 16
spec 2411 8 2412
refl 2630
law 5849
subst 5847 2629 5293 5848 5850
subst 5828 5302 5825 5846 5851
subst 5827 2630 5825 5852 5850
+ 138 16
+ 530 2604
= 5855 0
+ 8 5252
= 5857 11
refl 5713
law 5859
subst 5858 2629 5293 5848 5860
spec 2511 0 2512
spec 4887 8 5862
subst 5856 5713 5825 5861 5863
= 5815 2409
refl 5742
law 5866
subst 5865 11 16 5100 5867
subst 5816 5854 5825 5864 5868
subst 5816 5825 2630 5853 5869
subst 5817 2629 123 5824 5870
subst 5816 124 20 5364 5871
mp 5813 5814 5872
intro 5873
mp 3261 668 5874
intro 5875
gen 5876
mp 127 668 5877
intro 5878
dne 5879
mp 2638 668 5880
intro 5881
gen 5882
mp 127 668 5883
intro 5884
dne 5885
intro 5886
intro 5887
gen 5888
gen 5889
gen 5890
mp 137 5812 5891
intro 5892
= 967 0
spec 117 1 668
= 969 0
subst 5896 8 0 668 973
mp 5894 5895 5897
intro 5898
intro 5899
gen 5900
gen 5901
mp 122 5893 5902
intro 5903
= 622 204
spec 111 57 668
= 0 9
subst 5907 204 227 2599 5047
subst 1788 227 204 5908 2586
mp 5905 5906 5909
intro 5910
gen 5911
mp 114 5904 5912
intro 5913
spec 106 0 668
mp 6 5915 2569
intro 5916
gen 5917
mp 109 5914 5918
intro 5919
spec 101 1 668
mp 3 5921 1327
intro 5922
gen 5923
mp 104 5920 5924
intro 5925
spec 96 57 668
mp 59 5927 4638
intro 5928
gen 5929
mp 99 5926 5930
intro 5931
* 75 204
* 8 204
* 20 5934
= 5933 5935
imp 90 5936
all 5937
* 65 1
* 8 51
= 5939 5940
ind 90
* 75 1
= 5943 0
* 8 1
= 3720 76
= 0 5945
mul0 0
law 5948
refl 51
law 5950
subst 5947 51 1 5949 5951
refl 5945
law 5953
subst 5946 1 51 5952 5954
= 0 3720
mul0 8
law 5957
subst 5956 5945 1 5958 5954
subst 1923 5945 5940 5955 5959
mul0 65
law 5961
subst 5944 1 5940 5960 5962
mp 5941 5942 5963
* 551 9
= 5965 0
+ 88 75
* 551 8
+ 5968 551
= 5969 0
+ 89 75
* 123 75
+ 5972 551
= 5973 0
+ 65 8
* 20 5975
+ 75 20
* 123 5977
= 5978 493
* 20 9
= 0 5980
mulS 8 0
law 5982
refl 5934
law 5984
subst 5981 5934 5975 5983 5985
refl 5976
law 5987
subst 5979 5975 5934 5986 5988
= 0 5978
+ 75 0
* 123 5991
+ 5972 493
= 5992 5993
* 138 11
+ 2747 563
= 5995 5996
all 5997
spec 80 20 668
spec 5998 65 5999
spec 5994 8 6000
subst 5990 5976 5971 6001 5988
subst 5974 5976 5935 5989 6002
+ 0 551
= 5969 6004
refl 5967
law 6006
subst 6005 88 89 668 6007
subst 5970 5971 5935 6003 6008
mulS 75 0
law 6010
subst 5966 5967 5935 6009 6011
intro 6012
gen 6013
mp 5938 5964 6014
gen 6015
gen 6016
mp 93 5932 6017
intro 6018
* 512 8
= 6020 0
* 0 21
* 8 512
= 6023 0
+ 865 70
+ 4125 2342
= 6026 0
+ 76 70
+ 159 2342
= 6029 2161
spec 72 0 668
spec 71 8 6031
refl 6028
law 6033
subst 6030 70 65 6032 6034
+ 0 2342
= 6026 6036
spec 71 20 6031
refl 6025
law 6039
subst 6037 865 76 6038 6040
subst 6027 6028 83 6035 6041
* 8 124
+ 4125 65
= 6043 6044
spec 79 20 4645
spec 6045 8 6046
subst 6024 6025 83 6042 6047
* 512 0
* 0 512
= 6049 6050
spec 72 21 668
spec 6051 0 6052
subst 6021 6022 83 6048 6053
gen 6054
gen 6055
gen 6056
mp 87 6019 6057
intro 6058
* 20 5071
* 20 204
+ 75 6061
= 6060 6062
imp 78 6063
all 6064
* 8 2
+ 65 5945
= 6066 6067
ind 78
* 20 967
= 6070 0
= 75 0
+ 65 1
+ 75 1
= 6074 5991
refl 6073
law 6076
subst 6075 1 5945 5959 6077
= 0 6074
add0 65
law 6080
subst 6079 6073 65 6081 6077
subst 6072 6073 6067 6078 6082
= 6070 76
refl 6066
law 6085
subst 6084 2 0 1327 6086
subst 6071 65 6067 6083 6087
mp 6068 6069 6088
* 123 5085
= 6090 0
* 20 12
s 21
* 123 6093
= 6094 0
+ 74 20
* 123 21
+ 6097 123
= 6098 0
+ 77 20
+ 551 159
+ 6101 123
= 6102 0
+ 76 20
+ 75 6104
+ 159 123
+ 551 6106
= 6107 3189
* 123 9
= 0 6109
mulS 20 0
law 6111
refl 6061
law 6113
subst 6110 6061 6104 6112 6114
refl 6105
law 6116
subst 6108 6104 6061 6115 6117
+ 6101 0
+ 551 2161
= 6119 6120
+ 2340 8
+ 6122 0
+ 2340 11
= 6123 6124
all 6125
spec 26 75 668
spec 6126 76 6127
spec 6121 20 6128
subst 6103 6105 6062 6118 6129
= 6098 2610
refl 6096
law 6132
subst 6131 74 77 668 6133
subst 6099 6100 6062 6130 6134
mulS 20 11
law 6136
subst 6095 6096 6062 6135 6137
= 6090 493
addS 8 0
law 6140
refl 6060
law 6142
subst 6139 5071 12 6141 6143
subst 6091 6092 6062 6138 6144
intro 6145
gen 6146
mp 6065 6089 6147
gen 6148
gen 6149
mp 81 6059 6150
intro 6151
* 204 8
= 5934 6153
imp 71 6154
all 6155
= 51 54
ind 71
= 5945 0
subst 3821 54 1 3820 3823
subst 6159 1 54 6160 5949
mp 6157 6158 6161
= 5980 0
= 5977 0
+ 70 8
* 9 20
= 0 6166
spec 68 0 668
spec 67 8 6168
refl 6153
law 6170
subst 6167 6153 6165 6169 6171
= 5977 45
refl 5975
law 6174
subst 6173 65 70 668 6175
subst 6164 6165 6153 6172 6176
subst 6163 5975 6153 6177 5983
intro 6178
gen 6179
mp 6156 6162 6180
gen 6181
mp 73 6152 6182
intro 6183
* 9 204
+ 5934 204
= 6185 6186
imp 67 6187
all 6188
* 204 1
+ 51 1
= 6190 6191
ind 67
* 9 1
= 6194 0
+ 5945 1
= 0 6196
add0 51
law 6198
refl 6191
law 6200
subst 6197 6191 51 6199 6201
subst 1923 51 6191 6202 5952
mul0 204
law 6204
subst 6195 1 6191 6203 6205
mp 6192 6193 6206
* 179 9
= 6208 0
+ 64 9
* 179 8
+ 6211 179
= 6212 0
+ 66 9
+ 75 8
+ 6215 179
= 6216 0
+ 66 8
s 6218
+ 6215 20
s 6220
= 6221 0
+ 5975 0
s 6223
+ 5977 8
s 6225
= 6226 0
+ 5975 204
+ 5977 9
= 6229 5073
refl 6228
law 6231
subst 6230 5975 5934 5986 6232
= 0 6229
addS 5975 0
law 6235
subst 6234 6228 6224 6236 6232
subst 6227 6228 6186 6233 6237
= 6221 204
+ 6215 0
+ 5991 8
= 6240 6241
+ 551 8
+ 6243 0
+ 3189 8
= 6244 6245
all 6246
spec 32 65 668
spec 6247 0 6248
spec 6242 8 6249
refl 6219
law 6251
subst 6239 6218 6223 6250 6252
subst 6222 6224 6186 6238 6253
addS 66 8
law 6255
subst 6217 6219 6186 6254 6256
= 6212 5077
refl 6210
law 6259
subst 6258 64 66 668 6260
subst 6213 6214 6186 6257 6261
mulS 9 0
law 6263
subst 6209 6210 6186 6262 6264
intro 6265
gen 6266
mp 6189 6207 6267
gen 6268
mp 69 6184 6269
intro 6270
* 57 204
= 6272 204
imp 62 6273
all 6274
* 57 1
= 6276 1
ind 62
mul0 57
law 6279
mp 6277 6278 6280
* 57 9
= 6282 0
+ 836 57
= 6284 0
s 1257
s 1323
= 6287 0
subst 3983 61 0 668 3985
= 6287 204
add0 61
law 6291
refl 6286
law 6293
subst 6290 1257 61 6292 6294
subst 6288 3975 204 6289 6295
addS 61 1
law 6297
subst 6285 6286 204 6296 6298
mulS 57 0
law 6300
subst 6283 1766 204 6299 6301
intro 6302
gen 6303
mp 6275 6281 6304
mp 63 6271 6305
intro 6306
= 3771 0
+ 51 0
+ 5945 8
= 6310 0
= 6310 16
refl 6309
law 6313
subst 6312 51 1 5949 6314
subst 6311 5 0 2569 6315
mulS 0 1
law 6317
subst 6308 6309 0 6316 6318
gen 6319
mp 60 6307 6320
intro 6321
* 1 204
= 6323 1
imp 55 6324
all 6325
= 234 1
ind 55
mp 6327 6328 4804
* 1 9
= 6330 0
+ 1339 1
= 6332 0
add0 54
law 6334
subst 6333 54 1 668 6335
mulS 1 0
law 6337
subst 6331 1885 1 6336 6338
intro 6339
gen 6340
mp 6326 6329 6341
mp 56 6322 6342
intro 6343
gen 5949
mp 53 6344 6345
intro 6346
= 124 28
= 123 20
imp 6348 6349
= 139 11
= 138 8
imp 6351 6352
all 6353
spec 43 20 668
spec 6354 8 6355
spec 6350 0 6356
= 146 0
= 5151 0
spec 17 8 2585
subst 6359 16 11 6360 668
subst 6358 45 11 6361 5194
mp 39 6357 6362
intro 6363
gen 6364
gen 6365
gen 6366
mp 50 6347 6367
intro 6368
+ 20 204
= 6370 5071
imp 6371 40
imp 41 6372
all 6373
= 967 2
imp 6375 115
ind 41
subst 5896 2 0 1327 668
subst 511 967 0 6378 5092
intro 6379
mp 6376 6377 6380
= 5146 12
inj 28 11
law 6383
+ 123 9
= 6385 0
subst 6386 5071 12 6141 668
= 0 6385
addS 20 0
law 6389
refl 6370
law 6391
subst 6388 6370 5146 6390 6392
subst 5149 6370 12 6387 6393
mp 6382 6384 6394
mp 39 668 6395
intro 6396
intro 6397
gen 6398
mp 6374 6381 6399
gen 6400
gen 6401
mp 44 6369 6402
intro 6403
+ 123 21
= 6405 0
+ 512 8
= 6407 0
+ 2604 0
+ 2605 0
+ 20 124
= 6410 6411
spec 791 20 792
spec 6412 0 6413
= 6407 16
spec 5162 8 5163
refl 22
law 6417
subst 6415 21 2604 6416 6418
subst 6408 6409 34 6414 6419
= 0 6407
+ 512 0
+ 123 28
= 6422 6423
= 2630 5742
all 6425
spec 26 20 668
spec 6426 8 6427
spec 6424 0 6428
subst 6421 22 23 6429 6418
subst 6406 22 34 6420 6430
gen 6431
gen 6432
gen 6433
mp 38 6404 6434
intro 6435
+ 20 16
+ 146 20
= 0 6438
spec 6426 0 6427
spec 790 8 6440
refl 29
law 6442
subst 6439 29 6437 6441 6443
= 6405 124
refl 23
law 6446
subst 6445 11 16 5100 6447
subst 6406 6437 29 6444 6448
subst 6408 23 29 6449 6429
gen 6450
gen 6451
gen 6452
mp 33 6436 6453
intro 6454
+ 21 204
+ 20 5071
= 6456 6457
imp 24 6458
all 6459
+ 11 1
+ 8 2
= 6461 6462
ind 24
+ 21 1
= 6465 0
= 21 28
= 0 967
refl 2
law 6469
subst 6468 2 0 1327 6470
refl 11
law 6472
subst 6467 0 2 6471 6473
add0 11
law 6475
subst 6466 11 6462 6474 6476
mp 6463 6464 6477
+ 512 9
= 6479 0
s 22
s 6407
= 6482 0
s 23
s 6405
= 6485 0
+ 20 12
+ 123 6093
= 6488 124
= 0 5085
subst 6490 5071 12 6141 5119
refl 6487
law 6492
subst 6489 12 5071 6491 6493
= 0 6488
addS 20 11
law 6496
subst 6495 6487 6484 6497 6493
subst 6486 6487 6457 6494 6498
= 6482 204
refl 6481
law 6501
subst 6500 22 23 668 6502
subst 6483 6484 6457 6499 6503
addS 21 0
law 6505
subst 6480 6481 6457 6504 6506
intro 6507
gen 6508
mp 6460 6478 6509
gen 6510
gen 6511
mp 27 6455 6512
intro 6513
+ 204 8
= 5071 6515
imp 17 6516
all 6517
= 2 5
ind 17
+ 1 8
= 0 6521
refl 5
law 6523
subst 6522 5 0 2569 6524
subst 5894 0 5 6525 1327
mp 6519 6520 6526
= 6093 0
s 16
+ 9 20
= 0 6530
spec 14 0 668
spec 13 8 6532
refl 6515
law 6534
subst 6531 6515 6529 6533 6535
= 6093 204
refl 12
law 6538
subst 6537 11 16 668 6539
subst 6528 6529 6515 6536 6540
subst 5086 12 6515 6541 6141
intro 6542
gen 6543
mp 6518 6527 6544
gen 6545
mp 19 6514 6546
intro 6547
+ 9 204
s 5071
= 6549 6550
imp 13 6551
all 6552
+ 204 1
= 6554 2588
ind 13
+ 9 1
= 6557 0
subst 5025 0 2 6471 5047
add0 204
law 6560
subst 6558 204 2588 6559 6561
mp 6555 6556 6562
+ 179 9
= 6564 0
s 10
s 5087
= 6567 0
s 12
s 6093
= 6570 204
refl 6569
law 6572
subst 6571 12 5071 6491 6573
= 6567 204
refl 6566
law 6576
subst 6575 10 12 668 6577
subst 6568 6569 6550 6574 6578
addS 9 0
law 6580
subst 6565 6566 6550 6579 6581
intro 6582
gen 6583
mp 6553 6563 6584
gen 6585
mp 15 6548 6586
intro 6587
+ 1 204
= 6589 204
imp 6 6590
all 6591
ind 6
mp 1443 6593 4801
+ 1 9
= 6595 0
s 5
s 6521
= 6598 204
refl 6597
law 6600
subst 6599 5 0 668 6601
addS 1 0
law 6603
subst 6596 6597 204 6602 6604
intro 6605
gen 6606
mp 6592 6594 6607
mp 7 6588 6608
intro 6609
gen 1327
mp 4 6610 6611"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 16
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 16 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 2 result4 bodyOk)))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False)) → ((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ (Nat.succ 0)))) = (((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))) + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ (Nat.succ 0)))) = (((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))) + (Nat.succ 0))))))) :=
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
