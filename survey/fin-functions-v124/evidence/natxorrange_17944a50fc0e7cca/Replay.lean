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
imp 668 9
+ 608 0
= 32 670
= 195 1
imp 672 9
imp 177 673
imp 674 9
imp 675 9
all 676
imp 677 9
imp 172 678
imp 679 9
imp 193 680
imp 681 9
imp 682 411
imp 399 683
imp 163 684
all 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
imp 490 566
imp 163 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
= 5 73
imp 703 704
imp 693 705
imp 671 706
all 707
all 708
all 709
all 710
s 2
s 712
* 713 5
+ 714 0
= 715 13
= 713 0
+ 13 1
= 3 718
imp 717 719
= 168 713
imp 721 9
all 722
imp 723 9
= 31 713
imp 725 9
all 726
imp 727 9
* 713 3
+ 729 5
+ 32 1
= 730 731
imp 732 9
all 733
imp 734 9
imp 735 9
imp 728 736
imp 737 9
imp 724 738
imp 739 9
imp 720 740
imp 741 9
imp 742 298
imp 716 743
all 744
all 745
all 746
+ 714 1
= 748 13
= 3 2
imp 742 750
imp 749 751
all 752
all 753
all 754
+ 714 2
= 756 13
= 3 712
imp 742 758
imp 757 759
all 760
all 761
all 762
+ 714 712
= 764 13
imp 742 292
imp 765 766
all 767
all 768
all 769
+ 729 0
= 771 5
* 2 234
= 5 773
imp 772 774
all 775
all 776
+ 729 1
= 778 5
+ 5 1
+ 234 1
* 2 781
= 780 782
imp 779 783
all 784
all 785
imp 786 9
imp 777 787
imp 788 9
imp 789 9
imp 770 790
imp 791 9
imp 792 9
imp 763 793
imp 794 9
imp 795 9
imp 755 796
imp 797 9
imp 798 9
imp 747 799
imp 800 9
imp 801 9
imp 711 802
imp 803 9
imp 804 9
imp 669 805
imp 806 9"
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
s 551
= 175 1911
imp 1912 95
all 1913
imp 1914 95
imp 1915 619
all 1916
all 1917
s 277
* 1919 8
s 1920
= 298 1921
imp 1922 95
all 1923
imp 1924 95
* 0 1921
+ 1926 118
= 20 1927
imp 1928 95
all 1929
imp 1930 95
imp 1931 95
imp 1925 1932
imp 1933 95
imp 1934 95
imp 1918 1935
imp 1936 95
imp 1937 95
imp 461 1938
imp 1939 95
imp 1940 95
all 1941
imp 1942 95
imp 1943 95
all 1944
imp 1945 95
= 0 1659
imp 1946 1947
imp 685 1948
all 1949
all 1950
all 1951
all 1952
+ 118 20
= 1954 11
imp 320 1955
imp 319 1956
all 1957
all 1958
all 1959
all 1960
= 199 234
all 1962
* 1 20
+ 1964 0
= 8 1965
imp 110 1966
all 1967
all 1968
all 1969
= 243 65
imp 320 1971
imp 319 1972
all 1973
all 1974
all 1975
all 1976
* 276 133
= 1978 20
= 1145 8
* 133 0
+ 1981 118
* 276 1982
= 1983 1266
imp 1980 1984
imp 1979 1985
all 1986
all 1987
all 1988
all 1989
all 1990
all 1991
+ 466 276
= 1993 20
+ 133 118
= 1995 8
* 466 0
+ 1997 133
* 276 0
+ 1999 118
+ 1998 2000
= 2001 1266
imp 1996 2002
imp 1994 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
imp 1445 232
= 153 276
imp 2013 95
imp 312 2014
imp 2015 95
imp 2016 95
all 2017
imp 2018 95
imp 768 2019
imp 2020 95
imp 2012 2021
imp 2022 95
= 333 20
imp 2024 95
imp 242 2025
imp 2026 95
imp 2027 95
all 2028
imp 2029 95
imp 238 2030
imp 2031 95
imp 332 2032
imp 2033 95
= 243 1
imp 2035 197
= 234 303
imp 2037 95
all 2038
imp 2039 95
= 10 1978
imp 2041 95
all 2042
imp 2043 95
* 303 8
+ 2045 0
= 2046 276
imp 2047 95
imp 2044 2048
imp 2049 95
imp 2050 95
all 2051
imp 2052 95
imp 2040 2053
imp 2054 95
imp 2036 2055
imp 2056 95
imp 2034 2057
imp 2023 2058
imp 238 2059
imp 768 2060
all 2061
all 2062
all 2063
all 2064
all 2065
v n12
= 175 2067
imp 2068 95
all 2069
imp 2070 95
* 8 445
s 2072
+ 2073 0
= 2074 472
imp 2075 95
all 2076
imp 2077 95
+ 477 2072
= 133 2079
imp 2080 95
all 2081
imp 2082 95
imp 2083 95
imp 2078 2084
imp 2085 95
imp 396 2086
imp 2071 2087
all 2088
all 2089
s 603
+ 2091 0
s 1447
* 2093 8
s 2094
= 2092 2095
imp 2096 95
all 2097
imp 2098 95
* 0 2095
+ 2100 603
= 20 2101
imp 2102 95
all 2103
imp 2104 95
imp 2105 95
imp 2099 2106
imp 2107 95
imp 2108 95
imp 2090 2109
imp 2110 95
imp 2111 95
imp 461 2112
imp 2113 95
imp 2114 95
all 2115
imp 2116 95
imp 2117 95
all 2118
imp 2119 95
= 276 1
= 133 1
imp 2121 2122
= 234 466
imp 2124 95
all 2125
imp 2126 95
= 10 551
imp 2128 95
all 2129
imp 2130 95
* 466 276
+ 2132 0
= 2133 1026
imp 2134 95
imp 2131 2135
imp 2136 95
imp 2137 95
all 2138
imp 2139 95
imp 2127 2140
imp 2141 95
imp 2123 2142
imp 2143 95
v n11
= 175 2145
imp 2146 95
all 2147
imp 2148 95
imp 2149 2087
all 2150
all 2151
+ 546 0
s 1026
* 2154 8
s 2155
= 2153 2156
imp 2157 95
all 2158
imp 2159 95
* 0 2156
+ 2161 466
= 20 2162
imp 2163 95
all 2164
imp 2165 95
imp 2166 95
imp 2160 2167
imp 2168 95
imp 2169 95
imp 2152 2170
imp 2171 95
imp 2172 95
imp 461 2173
imp 2174 95
imp 2175 95
all 2176
imp 2177 95
imp 2178 95
all 2179
imp 2180 95
+ 303 0
= 2182 276
imp 2183 95
imp 312 2184
imp 2185 95
imp 2186 95
all 2187
imp 2188 95
imp 768 2189
imp 2190 95
imp 1446 2191
imp 2192 95
+ 2067 2145
= 175 2194
imp 2195 95
all 2196
imp 2197 95
imp 2198 2087
all 2199
all 2200
+ 1447 1026
s 2202
* 2203 8
s 2204
= 275 2205
imp 2206 95
all 2207
imp 2208 95
* 0 2205
+ 2210 133
= 20 2211
imp 2212 95
all 2213
imp 2214 95
imp 2215 95
imp 2209 2216
imp 2217 95
imp 2218 95
imp 2201 2219
imp 2220 95
imp 2221 95
imp 461 2222
imp 2223 95
imp 2224 95
all 2225
imp 2226 95
imp 2227 95
all 2228
imp 2229 95
= 226 1026
imp 2231 95
imp 225 2232
imp 2233 95
imp 2234 95
all 2235
imp 2236 95
imp 695 2237
imp 2238 95
imp 1235 2239
imp 2240 95
imp 2241 320
imp 2230 2242
imp 2193 2243
imp 2181 2244
imp 2144 2245
imp 2120 2246
all 2247
all 2248
all 2249
all 2250
all 2251
all 2252
all 2253
all 2254
all 2255
imp 1369 2087
all 2257
all 2258
= 1495 1374
imp 2260 95
all 2261
imp 2262 95
+ 1379 276
= 20 2264
imp 2265 95
all 2266
imp 2267 95
imp 2268 95
imp 2263 2269
imp 2270 95
imp 2271 95
imp 2259 2272
imp 2273 95
imp 2274 95
imp 461 2275
imp 2276 95
imp 2277 95
all 2278
imp 2279 95
imp 2280 95
all 2281
imp 2282 95
= 244 466
imp 2284 95
imp 242 2285
imp 2286 95
imp 2287 95
all 2288
imp 2289 95
imp 238 2290
imp 2291 95
imp 233 2292
imp 2293 95
= 333 276
imp 2295 95
imp 242 2296
imp 2297 95
imp 2298 95
all 2299
imp 2300 95
imp 238 2301
imp 2302 95
imp 332 2303
imp 2304 95
v n15
+ 2306 2145
= 175 2307
imp 2308 95
all 2309
imp 2310 95
imp 2311 2087
all 2312
all 2313
v n13
+ 2315 1026
s 2316
* 2317 8
s 2318
= 2092 2319
imp 2320 95
all 2321
imp 2322 95
* 0 2319
+ 2324 603
= 20 2325
imp 2326 95
all 2327
imp 2328 95
imp 2329 95
imp 2323 2330
imp 2331 95
imp 2332 95
imp 2314 2333
imp 2334 95
imp 2335 95
imp 461 2336
imp 2337 95
imp 2338 95
all 2339
imp 2340 95
imp 2341 95
all 2342
imp 2343 95
= 2133 2315
imp 2345 95
imp 2131 2346
imp 2347 95
imp 2348 95
all 2349
imp 2350 95
imp 2127 2351
imp 2352 95
imp 2123 2353
imp 2354 95
= 445 1
= 118 133
imp 2356 2357
= 234 445
imp 2359 95
all 2360
imp 2361 95
= 275 445
imp 2363 95
all 2364
imp 2365 95
* 445 0
+ 2367 133
= 2368 276
imp 2369 95
all 2370
imp 2371 95
imp 2372 95
imp 2366 2373
imp 2374 95
imp 2362 2375
imp 2376 95
imp 2358 2377
imp 2378 95
= 1495 2319
imp 2380 95
all 2381
imp 2382 95
+ 2324 276
= 20 2384
imp 2385 95
all 2386
imp 2387 95
imp 2388 95
imp 2383 2389
imp 2390 95
imp 2391 95
imp 2314 2392
imp 2393 95
imp 2394 95
imp 461 2395
imp 2396 95
imp 2397 95
all 2398
imp 2399 95
imp 2400 95
all 2401
imp 2402 95
= 244 2067
imp 2404 95
imp 242 2405
imp 2406 95
imp 2407 95
all 2408
imp 2409 95
imp 238 2410
imp 2411 95
imp 233 2412
imp 2413 95
= 0 8
imp 2356 2415
= 10 445
imp 2417 95
all 2418
imp 2419 95
+ 2367 8
= 2421 20
imp 2422 95
all 2423
imp 2424 95
imp 2425 95
imp 2420 2426
imp 2427 95
imp 2362 2428
imp 2429 95
imp 2416 2430
imp 2431 95
= 118 0
imp 2432 2433
imp 2414 2434
imp 2403 2435
imp 2379 2436
imp 2355 2437
imp 2344 2438
all 2439
all 2440
all 2441
all 2442
all 2443
all 2444
all 2445
= 2092 2156
imp 2447 95
all 2448
imp 2449 95
+ 2161 603
= 20 2451
imp 2452 95
all 2453
imp 2454 95
imp 2455 95
imp 2450 2456
imp 2457 95
imp 2458 95
imp 2152 2459
imp 2460 95
imp 2461 95
imp 461 2462
imp 2463 95
imp 2464 95
all 2465
imp 2466 95
imp 2467 95
all 2468
imp 2469 95
= 1495 2156
imp 2471 95
all 2472
imp 2473 95
+ 2161 276
= 20 2475
imp 2476 95
all 2477
imp 2478 95
imp 2479 95
imp 2474 2480
imp 2481 95
imp 2482 95
imp 2152 2483
imp 2484 95
imp 2485 95
imp 461 2486
imp 2487 95
imp 2488 95
all 2489
imp 2490 95
imp 2491 95
all 2492
imp 2493 95
= 244 603
imp 2495 95
imp 242 2496
imp 2497 95
imp 2498 95
all 2499
imp 2500 95
imp 238 2501
imp 2502 95
imp 233 2503
imp 2504 95
imp 2505 2434
imp 2494 2506
imp 2379 2507
imp 2144 2508
imp 2470 2509
all 2510
all 2511
all 2512
all 2513
all 2514
all 2515
all 2516
imp 2446 2517
imp 2305 2518
imp 2294 2519
imp 2283 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
imp 2356 514
= 2421 57
imp 2529 95
all 2530
imp 2531 95
imp 2532 95
imp 2420 2533
imp 2534 95
imp 2362 2535
imp 2536 95
imp 2528 2537
imp 2538 95
imp 2539 514
all 2540
imp 232 95
= 446 57
imp 2543 95
all 2544
imp 2545 95
imp 2546 197
= 446 445
imp 2548 95
all 2549
imp 2550 95
imp 987 2087
all 2552
all 2553
imp 2554 1064
imp 2555 95
imp 2556 95
imp 461 2557
imp 2558 95
imp 2559 95
all 2560
imp 2561 95
imp 2562 95
all 2563
imp 2564 95
= 298 2072
imp 2566 95
all 2567
imp 2568 95
imp 2569 95
imp 730 2570
imp 2571 95
imp 2572 95
imp 2565 2573
imp 2574 95
imp 2575 95
all 2576
imp 2577 95
imp 695 2578
imp 2551 2579
imp 2580 95
imp 1235 2581
imp 2582 95
imp 2583 95
imp 2547 2584
imp 2585 95
= 244 276
imp 2587 95
imp 242 2588
imp 2589 95
imp 2590 95
all 2591
imp 2592 95
imp 238 2593
imp 2594 95
imp 233 2595
imp 2596 95
imp 2432 514
imp 2597 2598
imp 2283 2599
all 2600
all 2601
all 2602
imp 2586 2603
imp 2542 2604
all 2605
all 2606
imp 2432 197
imp 2597 2608
imp 2283 2609
all 2610
all 2611
all 2612
all 2613
imp 2614 197
all 2615
= 2133 1
imp 2617 95
imp 2131 2618
imp 2619 95
imp 2620 95
all 2621
imp 2622 95
imp 2127 2623
imp 2624 95
imp 2123 2625
imp 2626 95
imp 2627 2508
imp 2470 2628
all 2629
all 2630
all 2631
all 2632
all 2633
all 2634
all 2635
= 1 0
imp 2636 2637
all 2638
imp 2517 110
all 2640
all 2641
+ 551 0
= 2643 57
imp 2644 95
all 2645
imp 2646 95
+ 466 0
= 2648 57
imp 2649 95
all 2650
imp 2651 95
= 466 1
imp 2121 1445
imp 2653 2654
= 276 57
= 118 57
imp 2656 2657
imp 2653 2658
= 466 57
imp 2121 2657
imp 2660 2661
imp 2656 1445
imp 2660 2663
imp 2664 95
imp 2662 2665
imp 2666 95
imp 2667 95
imp 2659 2668
imp 2669 95
imp 2670 95
imp 2655 2671
imp 2672 95
imp 2122 231
imp 2121 2674
= 133 57
= 20 57
imp 2676 2677
imp 2121 2678
imp 2122 2677
imp 2656 2680
imp 2676 231
imp 2656 2682
imp 2683 95
imp 2681 2684
imp 2685 95
imp 2686 95
imp 2679 2687
imp 2688 95
imp 2689 95
imp 2675 2690
imp 2691 95
imp 2122 232
imp 1445 2693
= 8 57
imp 2676 2695
imp 1445 2696
imp 2122 2695
imp 2657 2698
imp 2676 232
imp 2657 2700
imp 2701 95
imp 2699 2702
imp 2703 95
imp 2704 95
imp 2697 2705
imp 2706 95
imp 2707 95
imp 2694 2708
imp 2709 95
imp 2653 332
imp 2677 514
imp 2653 2712
imp 231 514
imp 2660 2714
imp 2677 197
imp 2660 2716
imp 2717 95
imp 2715 2718
imp 2719 95
imp 2720 95
imp 2713 2721
imp 2722 95
imp 2723 95
imp 2711 2724
imp 2725 95
imp 2726 110
imp 2710 2727
imp 2692 2728
imp 2673 2729
imp 1443 2730
imp 2652 2731
imp 2647 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
= 603 1
= 20 133
imp 2356 2742
= 298 445
imp 2744 95
all 2745
imp 2746 95
+ 2367 118
= 2748 276
imp 2749 95
all 2750
imp 2751 95
imp 2752 95
imp 2747 2753
imp 2754 95
imp 2362 2755
imp 2756 95
imp 2743 2757
imp 2758 95
imp 2356 1283
= 175 445
imp 2761 95
all 2762
imp 2763 95
+ 2367 20
= 2765 133
imp 2766 95
all 2767
imp 2768 95
imp 2769 95
imp 2764 2770
imp 2771 95
imp 2362 2772
imp 2773 95
imp 2760 2774
imp 2775 95
* 551 8
= 0 2777
imp 2122 2778
* 466 20
= 0 2780
imp 1445 2781
imp 2122 95
imp 1445 95
= 0 603
imp 232 2785
imp 231 2786
imp 2784 2787
imp 2783 2788
= 0 551
imp 2695 2790
imp 231 2791
imp 2784 2792
imp 2783 2793
= 0 466
imp 232 2795
imp 2677 2796
imp 2784 2797
imp 2783 2798
= 0 276
imp 2695 2800
imp 2677 2801
imp 2784 2802
imp 2783 2803
imp 2804 95
imp 2799 2805
imp 2806 95
imp 2807 95
imp 2794 2808
imp 2809 95
imp 2810 95
imp 2789 2811
imp 2812 95
imp 2813 95
imp 2782 2814
imp 2815 95
imp 2816 95
imp 2779 2817
imp 2818 95
imp 2802 95
imp 2797 2820
imp 2821 95
imp 2822 95
imp 2792 2823
imp 2824 95
imp 2825 95
imp 2787 2826
imp 2827 95
imp 2819 2828
imp 2776 2829
imp 2759 2830
imp 2741 2831
all 2832
all 2833
all 2834
all 2835
all 2836
all 2837
all 2838
all 2839
all 2840
= 603 551
* 603 20
= 8 2843
imp 2121 2844
* 551 118
= 8 2846
imp 2122 2847
imp 2121 95
= 8 1026
imp 231 2850
imp 1445 2851
imp 2783 2852
imp 2849 2853
= 8 603
imp 2677 2855
imp 1445 2856
imp 2783 2857
imp 2849 2858
= 8 551
imp 231 2860
imp 2657 2861
imp 2783 2862
imp 2849 2863
= 8 466
imp 2677 2865
imp 2657 2866
imp 2783 2867
imp 2849 2868
imp 2869 95
imp 2864 2870
imp 2871 95
imp 2872 95
imp 2859 2873
imp 2874 95
imp 2875 95
imp 2854 2876
imp 2877 95
imp 2878 95
imp 2848 2879
imp 2880 95
imp 2881 95
imp 2845 2882
imp 2883 95
* 603 118
= 0 2885
imp 2122 2886
* 551 20
= 0 2888
imp 2121 2889
= 0 1026
imp 1445 2891
imp 231 2892
imp 2849 2893
imp 2783 2894
imp 2657 2785
imp 231 2896
imp 2849 2897
imp 2783 2898
imp 1445 2790
imp 2677 2900
imp 2849 2901
imp 2783 2902
imp 2657 2795
imp 2677 2904
imp 2849 2905
imp 2783 2906
imp 2907 95
imp 2903 2908
imp 2909 95
imp 2910 95
imp 2899 2911
imp 2912 95
imp 2913 95
imp 2895 2914
imp 2915 95
imp 2916 95
imp 2890 2917
imp 2918 95
imp 2919 95
imp 2887 2920
imp 2921 95
imp 2922 110
imp 2884 2923
imp 1314 2924
imp 1691 2925
imp 2842 2926
all 2927
all 2928
all 2929
all 2930
all 2931
all 2932
all 2933
all 2934
all 2935
all 2936
= 466 276
+ 2154 0
= 2939 2095
imp 2940 95
all 2941
imp 2942 95
+ 2100 1026
= 20 2944
imp 2945 95
all 2946
imp 2947 95
imp 2948 95
imp 2943 2949
imp 2950 95
imp 2951 95
imp 2090 2952
imp 2953 95
imp 2954 95
imp 461 2955
imp 2956 95
imp 2957 95
all 2958
imp 2959 95
imp 2960 95
all 2961
imp 2962 95
imp 2653 2121
= 234 551
imp 2965 95
all 2966
imp 2967 95
= 10 603
imp 2969 95
all 2970
imp 2971 95
* 551 466
+ 2973 0
= 2974 2067
imp 2975 95
imp 2972 2976
imp 2977 95
imp 2978 95
all 2979
imp 2980 95
imp 2968 2981
imp 2982 95
imp 2964 2983
imp 2984 95
imp 2653 2122
* 551 276
+ 2987 0
= 2988 2145
imp 2989 95
imp 2972 2990
imp 2991 95
imp 2992 95
all 2993
imp 2994 95
imp 2968 2995
imp 2996 95
imp 2986 2997
imp 2998 95
imp 2653 1445
* 551 133
+ 3001 0
= 3002 1447
imp 3003 95
imp 2972 3004
imp 3005 95
imp 3006 95
all 3007
imp 3008 95
imp 2968 3009
imp 3010 95
imp 3000 3011
imp 3012 95
= 20 276
imp 2356 3014
= 2748 466
imp 3016 95
all 3017
imp 3018 95
imp 3019 95
imp 2747 3020
imp 3021 95
imp 2362 3022
imp 3023 95
imp 3015 3024
imp 3025 95
= 8 133
imp 2356 3027
= 2765 276
imp 3029 95
all 3030
imp 3031 95
imp 3032 95
imp 2764 3033
imp 3034 95
imp 2362 3035
imp 3036 95
imp 3028 3037
imp 3038 95
imp 2356 1245
= 2421 133
imp 3041 95
all 3042
imp 3043 95
imp 3044 95
imp 2420 3045
imp 3046 95
imp 2362 3047
imp 3048 95
imp 3040 3049
imp 3050 95
v n14
* 3052 8
= 0 3053
imp 2121 3054
* 2315 20
= 0 3056
imp 2122 3057
= 0 2306
imp 232 3059
imp 231 3060
imp 2783 3061
imp 2849 3062
= 0 3052
imp 2695 3064
imp 231 3065
imp 2783 3066
imp 2849 3067
= 0 2315
imp 232 3069
imp 2677 3070
imp 2783 3071
imp 2849 3072
= 0 2067
imp 2695 3074
imp 2677 3075
imp 2783 3076
imp 2849 3077
imp 3078 95
imp 3073 3079
imp 3080 95
imp 3081 95
imp 3068 3082
imp 3083 95
imp 3084 95
imp 3063 3085
imp 3086 95
imp 3087 95
imp 3058 3088
imp 3089 95
imp 3090 95
imp 3055 3091
imp 3092 95
imp 3051 3093
imp 3039 3094
imp 3026 3095
imp 3013 3096
imp 2999 3097
imp 2985 3098
imp 2963 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
= 2974 2145
imp 3109 95
imp 2972 3110
imp 3111 95
imp 3112 95
all 3113
imp 3114 95
imp 2968 3115
imp 3116 95
imp 2964 3117
imp 3118 95
= 2988 2067
imp 3120 95
imp 2972 3121
imp 3122 95
imp 3123 95
all 3124
imp 3125 95
imp 2968 3126
imp 3127 95
imp 2986 3128
imp 3129 95
= 3002 1026
imp 3131 95
imp 2972 3132
imp 3133 95
imp 3134 95
all 3135
imp 3136 95
imp 2968 3137
imp 3138 95
imp 3000 3139
imp 3140 95
imp 3141 3096
imp 3130 3142
imp 3119 3143
imp 2963 3144
all 3145
all 3146
all 3147
all 3148
all 3149
all 3150
all 3151
all 3152
imp 3153 110
imp 3108 3154
imp 2938 3155
all 3156
all 3157
all 3158
all 3159
all 3160
all 3161
all 3162
all 3163
= 2974 1447
imp 3165 95
imp 2972 3166
imp 3167 95
imp 3168 95
all 3169
imp 3170 95
imp 2968 3171
imp 3172 95
imp 2964 3173
imp 3174 95
= 2988 1
imp 3176 95
imp 2972 3177
imp 3178 95
imp 3179 95
all 3180
imp 3181 95
imp 2968 3182
imp 3183 95
imp 2986 3184
imp 3185 95
* 2067 8
= 0 3187
imp 2121 3188
* 2145 20
= 0 3190
imp 2122 3191
imp 231 3070
imp 2783 3193
imp 2849 3194
imp 231 3075
imp 2783 3196
imp 2849 3197
= 0 2145
imp 232 3199
imp 2677 3200
imp 2783 3201
imp 2849 3202
= 0 1447
imp 2695 3204
imp 2677 3205
imp 2783 3206
imp 2849 3207
imp 3208 95
imp 3203 3209
imp 3210 95
imp 3211 95
imp 3198 3212
imp 3213 95
imp 3214 95
imp 3195 3215
imp 3216 95
imp 3217 95
imp 3192 3218
imp 3219 95
imp 3220 95
imp 3189 3221
imp 3222 95
imp 3051 3223
imp 3039 3224
imp 3026 3225
imp 3141 3226
imp 3186 3227
imp 3175 3228
imp 2963 3229
all 3230
all 3231
all 3232
all 3233
all 3234
all 3235
all 3236
all 3237
imp 2657 2415
imp 3238 3239
all 3240
all 3241
all 3242
all 3243
all 3244
all 3245
imp 1445 2861
imp 1445 2866
= 8 276
imp 231 3249
imp 2657 3250
imp 2677 3027
imp 2657 3252
imp 3253 95
imp 3251 3254
imp 3255 95
imp 3256 95
imp 3248 3257
imp 3258 95
imp 3259 95
imp 3247 3260
imp 3261 95
imp 231 2790
imp 1445 3263
imp 2677 2795
imp 1445 3265
imp 231 2800
imp 2657 3267
= 0 133
imp 2677 3269
imp 2657 3270
imp 3271 95
imp 3268 3272
imp 3273 95
imp 3274 95
imp 3266 3275
imp 3276 95
imp 3277 95
imp 3264 3278
imp 3279 95
imp 3280 110
imp 3262 3281
imp 1314 3282
imp 1691 3283
all 3284
all 3285
all 3286
all 3287
all 3288
all 3289
all 3290
all 3291
= 57 1
imp 3293 197
= 234 57
imp 3295 95
all 3296
imp 3297 95
= 10 57
imp 3299 95
all 3300
imp 3301 95
+ 447 0
= 3303 20
imp 3304 95
imp 3302 3305
imp 3306 95
imp 3307 95
all 3308
imp 3309 95
imp 3298 3310
imp 3311 95
imp 3294 3312
imp 3313 95
imp 3314 2415
all 3315
all 3316
+ 1883 20
= 0 3318
imp 2356 3319
* 445 20
+ 3321 118
= 2421 3322
imp 3323 95
all 3324
imp 3325 95
imp 3326 95
imp 2420 3327
imp 3328 95
imp 2362 3329
imp 3330 95
imp 3320 3331
imp 3332 95
imp 3333 1264
all 3334
imp 1637 3335
all 3336
all 3337
= 2974 2306
imp 3339 95
imp 2972 3340
imp 3341 95
imp 3342 95
all 3343
imp 3344 95
imp 2968 3345
imp 3346 95
imp 2964 3347
imp 3348 95
= 2988 3052
imp 3350 95
imp 2972 3351
imp 3352 95
imp 3353 95
all 3354
imp 3355 95
imp 2968 3356
imp 3357 95
imp 2986 3358
imp 3359 95
= 3002 2315
imp 3361 95
imp 2972 3362
imp 3363 95
imp 3364 95
all 3365
imp 3366 95
imp 2968 3367
imp 3368 95
imp 3000 3369
imp 3370 95
v n17
* 3372 8
= 0 3373
imp 2121 3374
v n16
* 3376 20
= 0 3377
imp 2122 3378
v n18
= 0 3380
imp 232 3381
imp 231 3382
imp 2783 3383
imp 2849 3384
= 0 3372
imp 2695 3386
imp 231 3387
imp 2783 3388
imp 2849 3389
= 0 3376
imp 232 3391
imp 2677 3392
imp 2783 3393
imp 2849 3394
imp 2695 3059
imp 2677 3396
imp 2783 3397
imp 2849 3398
imp 3399 95
imp 3395 3400
imp 3401 95
imp 3402 95
imp 3390 3403
imp 3404 95
imp 3405 95
imp 3385 3406
imp 3407 95
imp 3408 95
imp 3379 3409
imp 3410 95
imp 3411 95
imp 3375 3412
imp 3413 95
imp 3051 3414
imp 3039 3415
imp 3026 3416
imp 3371 3417
imp 3360 3418
imp 3349 3419
imp 2963 3420
all 3421
all 3422
all 3423
all 3424
all 3425
all 3426
all 3427
all 3428
* 445 2306
+ 3430 2145
= 2974 3431
imp 3432 95
imp 2972 3433
imp 3434 95
imp 3435 95
all 3436
imp 3437 95
imp 2968 3438
imp 3439 95
imp 2964 3440
imp 3441 95
* 445 3052
+ 3443 1447
= 2988 3444
imp 3445 95
imp 2972 3446
imp 3447 95
imp 3448 95
all 3449
imp 3450 95
imp 2968 3451
imp 3452 95
imp 2986 3453
imp 3454 95
= 3002 2067
imp 3456 95
imp 2972 3457
imp 3458 95
imp 3459 95
all 3460
imp 3461 95
imp 2968 3462
imp 3463 95
imp 3000 3464
imp 3465 95
imp 3466 3417
imp 3455 3467
imp 3442 3468
imp 2963 3469
all 3470
all 3471
all 3472
all 3473
all 3474
all 3475
all 3476
all 3477
= 1447 1
imp 232 3204
imp 231 3480
imp 2695 2891
imp 231 3482
imp 2677 2786
imp 2677 2791
imp 3485 95
imp 3484 3486
imp 3487 95
imp 3488 95
imp 3483 3489
imp 3490 95
imp 3491 95
imp 3481 3492
imp 3493 95
imp 465 2087
all 3495
all 3496
= 2092 448
imp 3498 95
all 3499
imp 3500 95
+ 453 603
= 20 3502
imp 3503 95
all 3504
imp 3505 95
imp 3506 95
imp 3501 3507
imp 3508 95
imp 3509 95
imp 3497 3510
imp 3511 95
imp 3512 95
imp 461 3513
imp 3514 95
imp 3515 95
all 3516
imp 3517 95
imp 3518 95
all 3519
imp 3520 95
= 2133 1447
imp 3522 95
imp 2131 3523
imp 3524 95
imp 3525 95
all 3526
imp 3527 95
imp 2127 3528
imp 3529 95
imp 2123 3530
imp 3531 95
= 1495 448
imp 3533 95
all 3534
imp 3535 95
+ 453 276
= 20 3537
imp 3538 95
all 3539
imp 3540 95
imp 3541 95
imp 3536 3542
imp 3543 95
imp 3544 95
imp 3497 3545
imp 3546 95
imp 3547 95
imp 461 3548
imp 3549 95
imp 3550 95
all 3551
imp 3552 95
imp 3553 95
all 3554
imp 3555 95
* 445 2145
+ 3557 551
= 244 3558
imp 3559 95
imp 242 3560
imp 3561 95
imp 3562 95
all 3563
imp 3564 95
imp 238 3565
imp 3566 95
imp 233 3567
imp 3568 95
imp 3569 2434
imp 3556 3570
imp 2379 3571
imp 3532 3572
imp 3521 3573
all 3574
all 3575
all 3576
all 3577
all 3578
all 3579
imp 3494 3580
imp 3479 3581
imp 3478 3582
imp 3429 3583
imp 1810 3584
imp 1637 3585
imp 1314 3586
all 3587
all 3588
all 3589
all 3590
all 3591
all 3592
all 3593
all 3594
all 3595
all 3596
all 3597
= 0 2843
imp 2121 3599
= 0 2846
imp 2122 3601
imp 231 2891
imp 1445 3603
imp 2783 3604
imp 2849 3605
imp 2677 2785
imp 1445 3607
imp 2783 3608
imp 2849 3609
imp 2657 3263
imp 2783 3611
imp 2849 3612
imp 2657 3265
imp 2783 3614
imp 2849 3615
imp 3616 95
imp 3613 3617
imp 3618 95
imp 3619 95
imp 3610 3620
imp 3621 95
imp 3622 95
imp 3606 3623
imp 3624 95
imp 3625 95
imp 3602 3626
imp 3627 95
imp 3628 95
imp 3600 3629
imp 3630 95
imp 3631 110
imp 2884 3632
imp 1314 3633
imp 1691 3634
all 3635
all 3636
all 3637
all 3638
all 3639
all 3640
all 3641
all 3642
all 3643
all 3644
= 226 133
imp 3646 95
imp 225 3647
imp 3648 95
imp 3649 95
all 3650
imp 3651 95
imp 695 3652
imp 3653 95
imp 1235 3654
imp 3655 95
= 1883 1
imp 3657 197
= 234 3321
imp 3659 95
all 3660
imp 3661 95
* 445 118
= 10 3663
imp 3664 95
all 3665
imp 3666 95
* 3321 8
+ 3668 0
* 445 133
+ 3670 118
= 3669 3671
imp 3672 95
imp 3667 3673
imp 3674 95
imp 3675 95
all 3676
imp 3677 95
imp 3662 3678
imp 3679 95
imp 3658 3680
imp 3681 95
imp 3656 3682
imp 695 3683
imp 1314 3684
all 3685
all 3686
all 3687
all 3688
s 2315
= 175 3690
imp 3691 95
all 3692
imp 3693 95
imp 3694 2087
all 3695
all 3696
s 2145
s 3698
* 3699 8
s 3700
= 2092 3701
imp 3702 95
all 3703
imp 3704 95
* 0 3701
+ 3706 603
= 20 3707
imp 3708 95
all 3709
imp 3710 95
imp 3711 95
imp 3705 3712
imp 3713 95
imp 3714 95
imp 3697 3715
imp 3716 95
imp 3717 95
imp 461 3718
imp 3719 95
imp 3720 95
all 3721
imp 3722 95
imp 3723 95
all 3724
imp 3725 95
* 445 551
+ 3727 603
= 2133 3728
imp 3729 95
imp 2131 3730
imp 3731 95
imp 3732 95
all 3733
imp 3734 95
imp 2127 3735
imp 3736 95
imp 2123 3737
imp 3738 95
= 175 2315
imp 3740 95
all 3741
imp 3742 95
imp 3743 2087
all 3744
all 3745
* 3698 8
s 3747
= 1495 3748
imp 3749 95
all 3750
imp 3751 95
* 0 3748
+ 3753 276
= 20 3754
imp 3755 95
all 3756
imp 3757 95
imp 3758 95
imp 3752 3759
imp 3760 95
imp 3761 95
imp 3746 3762
imp 3763 95
imp 3764 95
imp 461 3765
imp 3766 95
imp 3767 95
all 3768
imp 3769 95
imp 3770 95
all 3771
imp 3772 95
= 244 551
imp 3774 95
imp 242 3775
imp 3776 95
imp 3777 95
all 3778
imp 3779 95
imp 238 3780
imp 3781 95
imp 233 3782
imp 3783 95
imp 3784 2434
imp 3773 3785
imp 2379 3786
imp 3739 3787
imp 3726 3788
all 3789
all 3790
all 3791
all 3792
all 3793
all 3794
imp 1637 3795
all 3796
all 3797
all 3798
= 2974 3376
imp 3800 95
imp 2972 3801
imp 3802 95
imp 3803 95
all 3804
imp 3805 95
imp 2968 3806
imp 3807 95
imp 2964 3808
imp 3809 95
= 2988 2306
imp 3811 95
imp 2972 3812
imp 3813 95
imp 3814 95
all 3815
imp 3816 95
imp 2968 3817
imp 3818 95
imp 2986 3819
imp 3820 95
= 3002 3052
imp 3822 95
imp 2972 3823
imp 3824 95
imp 3825 95
all 3826
imp 3827 95
imp 2968 3828
imp 3829 95
imp 3000 3830
imp 3831 95
* 3380 8
= 0 3833
imp 2121 3834
* 3372 20
= 0 3836
imp 2122 3837
v n19
= 0 3839
imp 232 3840
imp 231 3841
imp 2783 3842
imp 2849 3843
imp 2695 3381
imp 231 3845
imp 2783 3846
imp 2849 3847
imp 232 3386
imp 2677 3849
imp 2783 3850
imp 2849 3851
imp 2695 3391
imp 2677 3853
imp 2783 3854
imp 2849 3855
imp 3856 95
imp 3852 3857
imp 3858 95
imp 3859 95
imp 3848 3860
imp 3861 95
imp 3862 95
imp 3844 3863
imp 3864 95
imp 3865 95
imp 3838 3866
imp 3867 95
imp 3868 95
imp 3835 3869
imp 3870 95
imp 3051 3871
imp 3039 3872
imp 3026 3873
imp 3832 3874
imp 3821 3875
imp 3810 3876
imp 2963 3877
all 3878
all 3879
all 3880
all 3881
all 3882
all 3883
all 3884
all 3885
* 445 3376
+ 3887 2067
= 2974 3888
imp 3889 95
imp 2972 3890
imp 3891 95
imp 3892 95
all 3893
imp 3894 95
imp 2968 3895
imp 3896 95
imp 2964 3897
imp 3898 95
= 2988 3431
imp 3900 95
imp 2972 3901
imp 3902 95
imp 3903 95
all 3904
imp 3905 95
imp 2968 3906
imp 3907 95
imp 2986 3908
imp 3909 95
imp 3371 3874
imp 3910 3911
imp 3899 3912
imp 2963 3913
all 3914
all 3915
all 3916
all 3917
all 3918
all 3919
all 3920
all 3921
= 175 3698
imp 3923 95
all 3924
imp 3925 95
imp 3926 2087
all 3927
all 3928
s 2154
* 3930 8
s 3931
= 2092 3932
imp 3933 95
all 3934
imp 3935 95
* 0 3932
+ 3937 603
= 20 3938
imp 3939 95
all 3940
imp 3941 95
imp 3942 95
imp 3936 3943
imp 3944 95
imp 3945 95
imp 3929 3946
imp 3947 95
imp 3948 95
imp 461 3949
imp 3950 95
imp 3951 95
all 3952
imp 3953 95
imp 3954 95
all 3955
imp 3956 95
= 2133 2145
imp 3958 95
imp 2131 3959
imp 3960 95
imp 3961 95
all 3962
imp 3963 95
imp 2127 3964
imp 3965 95
imp 2123 3966
imp 3967 95
= 1495 3932
imp 3969 95
all 3970
imp 3971 95
+ 3937 276
= 20 3973
imp 3974 95
all 3975
imp 3976 95
imp 3977 95
imp 3972 3978
imp 3979 95
imp 3980 95
imp 3929 3981
imp 3982 95
imp 3983 95
imp 461 3984
imp 3985 95
imp 3986 95
all 3987
imp 3988 95
imp 3989 95
all 3990
imp 3991 95
* 445 2067
+ 3993 603
= 244 3994
imp 3995 95
imp 242 3996
imp 3997 95
imp 3998 95
all 3999
imp 4000 95
imp 238 4001
imp 4002 95
imp 233 4003
imp 4004 95
imp 4005 2434
imp 3992 4006
imp 2379 4007
imp 3968 4008
imp 3957 4009
all 4010
all 4011
all 4012
all 4013
all 4014
all 4015
imp 3922 4016
imp 3886 4017
imp 1637 4018
imp 1314 4019
imp 1691 4020
all 4021
all 4022
all 4023
all 4024
all 4025
all 4026
all 4027
all 4028
all 4029
all 4030
all 4031
all 4032
+ 3670 0
= 118 4034
imp 3494 4035
imp 3479 4036
imp 3478 4037
imp 3429 4038
imp 1810 4039
imp 1637 4040
imp 1314 4041
all 4042
all 4043
all 4044
all 4045
all 4046
all 4047
all 4048
all 4049
all 4050
all 4051
all 4052
+ 3321 1
= 118 4054
= 2988 57
imp 4056 95
imp 2972 4057
imp 4058 95
imp 4059 95
all 4060
imp 4061 95
imp 2968 4062
imp 4063 95
imp 2986 4064
imp 4065 95
= 0 447
imp 2121 4067
* 57 20
= 0 4069
imp 2122 4070
imp 231 1235
imp 2783 4072
imp 2849 4073
imp 2695 514
imp 231 4075
imp 2783 4076
imp 2849 4077
imp 232 514
imp 2677 4079
imp 2783 4080
imp 2849 4081
imp 2695 197
imp 2677 4083
imp 2783 4084
imp 2849 4085
imp 4086 95
imp 4082 4087
imp 4088 95
imp 4089 95
imp 4078 4090
imp 4091 95
imp 4092 95
imp 4074 4093
imp 4094 95
imp 4095 95
imp 4071 4096
imp 4097 95
imp 4098 95
imp 4068 4099
imp 4100 95
imp 3051 4101
imp 3039 4102
imp 3026 4103
imp 3013 4104
imp 4066 4105
imp 2985 4106
imp 2963 4107
all 4108
all 4109
all 4110
all 4111
all 4112
all 4113
all 4114
all 4115
imp 3141 4104
imp 3186 4117
imp 3119 4118
imp 2963 4119
all 4120
all 4121
all 4122
all 4123
all 4124
all 4125
all 4126
all 4127
= 8 297
imp 4128 4129
imp 4116 4130
imp 4055 4131
all 4132
all 4133
all 4134
all 4135
s 445
s 4137
* 4138 8
+ 4139 1
= 4140 20
= 4138 1
+ 20 57
= 0 4143
imp 4142 4144
= 234 4138
imp 4146 95
all 4147
imp 4148 95
= 10 4138
imp 4150 95
all 4151
imp 4152 95
* 4138 0
+ 4154 8
+ 118 57
= 4155 4156
imp 4157 95
all 4158
imp 4159 95
imp 4160 95
imp 4153 4161
imp 4162 95
imp 4149 4163
imp 4164 95
imp 4145 4165
imp 4166 95
imp 4167 514
imp 4141 4168
all 4169
all 4170
all 4171
+ 4139 57
= 4173 20
= 0 445
imp 4167 4175
imp 4174 4176
all 4177
all 4178
all 4179
+ 4139 445
= 4181 20
= 0 4137
imp 4167 4183
imp 4182 4184
all 4185
all 4186
all 4187
+ 4139 4137
= 4189 20
imp 4167 197
imp 4190 4191
all 4192
all 4193
all 4194
+ 4154 1
= 4196 8
* 445 2367
= 8 4198
imp 4197 4199
all 4200
all 4201
+ 4154 57
= 4203 8
+ 8 57
+ 2367 57
* 445 4206
= 4205 4207
imp 4204 4208
all 4209
all 4210
imp 4211 95
imp 4202 4212
imp 4213 95
imp 4214 95
imp 4195 4215
imp 4216 95
imp 4217 95
imp 4188 4218
imp 4219 95
imp 4220 95
imp 4180 4221
imp 4222 95
imp 4223 95
imp 4172 4224
imp 4225 95
imp 4226 95
imp 4136 4227
imp 4228 95
imp 3466 4104
imp 3360 4230
imp 3349 4231
imp 2963 4232
all 4233
all 4234
all 4235
all 4236
all 4237
all 4238
all 4239
all 4240
= 2974 3052
imp 4242 95
imp 2972 4243
imp 4244 95
imp 4245 95
all 4246
imp 4247 95
imp 2968 4248
imp 4249 95
imp 2964 4250
imp 4251 95
= 2988 2315
imp 4253 95
imp 2972 4254
imp 4255 95
imp 4256 95
all 4257
imp 4258 95
imp 2968 4259
imp 4260 95
imp 2986 4261
imp 4262 95
= 3002 2145
imp 4264 95
imp 2972 4265
imp 4266 95
imp 4267 95
all 4268
imp 4269 95
imp 2968 4270
imp 4271 95
imp 3000 4272
imp 4273 95
imp 4274 4104
imp 4263 4275
imp 4252 4276
imp 2963 4277
all 4278
all 4279
all 4280
all 4281
all 4282
all 4283
all 4284
all 4285
imp 4263 4105
imp 2985 4287
imp 2963 4288
all 4289
all 4290
all 4291
all 4292
all 4293
all 4294
all 4295
all 4296
imp 2999 4117
imp 3349 4298
imp 2963 4299
all 4300
all 4301
all 4302
all 4303
all 4304
all 4305
all 4306
all 4307
imp 4308 110
imp 4297 4309
imp 4286 4310
imp 4241 4311
all 4312
all 4313
all 4314
all 4315
all 4316
all 4317
all 4318
imp 2999 4105
imp 2985 4320
imp 2963 4321
all 4322
all 4323
all 4324
all 4325
all 4326
all 4327
all 4328
all 4329
imp 3130 4117
imp 3119 4331
imp 2963 4332
all 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
imp 4341 110
imp 4330 4342
all 4343
all 4344
all 4345
all 4346
= 2988 1447
imp 4348 95
imp 2972 4349
imp 4350 95
imp 4351 95
all 4352
imp 4353 95
imp 2968 4354
imp 4355 95
imp 2986 4356
imp 4357 95
imp 4358 4117
imp 3175 4359
imp 2963 4360
all 4361
all 4362
all 4363
all 4364
all 4365
all 4366
all 4367
all 4368
imp 4369 197
all 4370
all 4371
imp 3175 4118
imp 2963 4373
all 4374
all 4375
all 4376
all 4377
all 4378
all 4379
all 4380
all 4381
imp 4382 2415
all 4383
all 4384
+ 1883 0
= 4386 20
* 133 445
= 298 4388
imp 4389 95
all 4390
imp 4391 95
= 175 133
imp 4393 95
all 4394
imp 4395 95
imp 4392 4396
imp 4387 4397
all 4398
all 4399
all 4400
all 4401
+ 3321 8
s 4403
+ 4404 0
* 118 445
= 4405 4406
imp 4407 95
all 4408
imp 4409 95
imp 1810 4410
imp 1043 4411
all 4412
all 4413
all 4414
imp 231 2415
= 1247 20
imp 4417 95
all 4418
imp 4419 95
imp 4420 95
imp 225 4421
imp 4422 95
imp 238 4423
imp 4424 95
imp 4416 4425
imp 4426 95
imp 1043 2415
imp 4427 4428
all 4429
all 4430
all 4431
imp 4432 95
imp 4415 4433
imp 4434 95
imp 4435 95
imp 4402 4436
imp 4437 95
imp 4438 95
imp 4385 4439
imp 4440 95
imp 4441 95
imp 4372 4442
imp 4443 95
imp 4444 95
imp 4347 4445
imp 4446 95
imp 4447 95
imp 4319 4448
imp 4449 95
imp 4450 95
imp 1225 4451
imp 4452 95
hyp
imp 598 95
all 4455
imp 4456 95
imp 1223 4457
all 4458
imp 513 95
all 4460
imp 4461 95
ind 1223
spec 4460 57 4454
spec 1219 0 4454
mp 1219 4464 4465
intro 4466
mp 4462 4463 4467
imp 1946 95
all 4469
imp 4470 95
* 0 20
spec 4469 4472 4454
* 118 466
s 4474
+ 4475 0
= 4476 1921
imp 4477 95
all 4478
imp 4479 95
+ 1926 4474
= 20 4481
imp 4482 95
all 4483
imp 4484 95
imp 4485 95
imp 4480 4486
imp 4487 95
imp 4488 95
imp 1918 4489
imp 4490 95
imp 4491 95
imp 461 4492
imp 4493 95
imp 4494 95
all 4495
imp 4496 95
imp 4497 95
all 4498
imp 4499 95
imp 649 4500
imp 550 1122
all 4502
all 4503
* 118 551
s 4505
+ 4506 0
= 4507 573
imp 4508 95
all 4509
imp 4510 95
+ 578 4505
= 20 4512
imp 4513 95
all 4514
imp 4515 95
imp 4516 95
imp 4511 4517
imp 4518 95
imp 4519 95
imp 4504 4520
imp 4521 95
imp 4522 95
imp 461 4523
imp 4524 95
imp 4525 95
all 4526
imp 4527 95
imp 4528 95
all 4529
imp 4530 95
imp 1136 4531
all 4532
spec 1105 20 4454
spec 4533 8 4534
spec 4501 0 4535
mp 1075 4536 4454
mp 1102 4473 4537
intro 4538
mp 4471 4454 4539
intro 4540
gen 4541
mp 1222 4454 4542
intro 4543
dne 4544
intro 4545
gen 4546
mp 4459 4468 4547
gen 4548
mp 1225 4454 4549
imp 3532 2508
imp 2470 4551
all 4552
all 4553
all 4554
all 4555
all 4556
all 4557
all 4558
imp 4559 320
spec 2641 8 4454
spec 4560 0 4561
imp 2653 197
+ 2777 0
= 4564 2306
imp 4565 95
imp 2972 4566
imp 4567 95
imp 4568 95
all 4569
imp 4570 95
imp 2968 4571
imp 4572 95
imp 4563 4573
imp 4574 95
imp 4575 95
all 4576
= 226 3376
imp 4578 95
imp 225 4579
imp 4580 95
imp 4581 95
all 4582
imp 4583 95
imp 695 4584
imp 4585 95
imp 1235 4586
imp 4587 95
imp 4588 95
all 4589
imp 4590 95
spec 1243 2315 4454
spec 4591 276 4592
= 133 8
= 551 1
imp 4595 197
= 234 603
imp 4597 95
all 4598
imp 4599 95
= 10 1026
imp 4601 95
all 4602
imp 4603 95
* 603 8
+ 4605 0
= 4606 2306
imp 4607 95
imp 4604 4608
imp 4609 95
imp 4610 95
all 4611
imp 4612 95
imp 4600 4613
imp 4614 95
imp 4596 4615
imp 4616 95
imp 4617 95
all 4618
spec 4591 466 4592
= 276 20
imp 2741 197
= 234 1026
imp 4623 95
all 4624
imp 4625 95
= 10 1447
imp 4627 95
all 4628
imp 4629 95
* 1026 8
+ 4631 0
= 4632 2306
imp 4633 95
imp 4630 4634
imp 4635 95
imp 4636 95
all 4637
imp 4638 95
imp 4626 4639
imp 4640 95
imp 4622 4641
imp 4642 95
imp 4643 95
all 4644
spec 4591 551 4592
= 466 118
= 1026 1
imp 4648 197
= 234 1447
imp 4650 95
all 4651
imp 4652 95
= 10 2145
imp 4654 95
all 4655
imp 4656 95
* 1447 8
+ 4658 0
= 4659 2306
imp 4660 95
imp 4657 4661
imp 4662 95
imp 4663 95
all 4664
imp 4665 95
imp 4653 4666
imp 4667 95
imp 4649 4668
imp 4669 95
imp 4670 95
all 4671
spec 4591 603 4592
= 551 133
imp 3479 197
= 234 2145
imp 4676 95
all 4677
imp 4678 95
= 10 2067
imp 4680 95
all 4681
imp 4682 95
* 2145 8
+ 4684 0
= 4685 2306
imp 4686 95
imp 4683 4687
imp 4688 95
imp 4689 95
all 4690
imp 4691 95
imp 4679 4692
imp 4693 95
imp 4675 4694
imp 4695 95
imp 4696 95
all 4697
spec 4591 1026 4592
= 603 276
imp 2356 2800
= 2421 466
imp 4702 95
all 4703
imp 4704 95
imp 4705 95
imp 2420 4706
imp 4707 95
imp 2362 4708
imp 4709 95
imp 4701 4710
imp 4711 95
imp 4712 95
all 4713
= 1266 551
imp 4715 95
all 4716
imp 4717 95
imp 4718 95
imp 270 4719
imp 4720 95
imp 695 4721
imp 4722 95
imp 2796 4723
imp 4724 95
imp 4725 95
all 4726
imp 4727 95
spec 1281 133 4454
spec 4728 445 4729
= 1026 466
= 1447 551
= 2145 603
= 2067 1026
= 2315 1447
imp 197 3479
imp 2122 4736
= 1447 57
imp 514 4738
imp 2122 4739
imp 197 4738
imp 2676 4741
imp 514 3479
imp 2676 4743
imp 4744 95
imp 4742 4745
imp 4746 95
imp 4747 95
imp 4740 4748
imp 4749 95
imp 4750 95
imp 4737 4751
imp 4752 95
= 2315 1
imp 231 4754
imp 232 4755
= 2315 57
imp 2677 4757
imp 232 4758
imp 231 4757
imp 2695 4760
imp 2677 4754
imp 2695 4762
imp 4763 95
imp 4761 4764
imp 4765 95
imp 4766 95
imp 4759 4767
imp 4768 95
imp 4769 95
imp 4756 4770
imp 4771 95
imp 1445 332
imp 1445 2712
imp 2657 2714
imp 2657 2716
imp 4776 95
imp 4775 4777
imp 4778 95
imp 4779 95
imp 4774 4780
imp 4781 95
imp 4782 95
imp 4773 4783
imp 4784 95
imp 2122 2012
imp 2657 2695
imp 2122 4787
imp 1445 2695
imp 2676 4789
imp 2657 232
imp 2676 4791
imp 4792 95
imp 4790 4793
imp 4794 95
imp 4795 95
imp 4788 4796
imp 4797 95
imp 4798 95
imp 4786 4799
imp 4800 95
= 3052 1
imp 1445 4802
imp 231 4803
= 3052 57
imp 2657 4805
imp 231 4806
imp 1445 4805
imp 2677 4808
imp 2657 4802
imp 2677 4810
imp 4811 95
imp 4809 4812
imp 4813 95
imp 4814 95
imp 4807 4815
imp 4816 95
imp 4817 95
imp 4804 4818
imp 4819 95
imp 2121 1235
imp 2121 4075
imp 2656 4079
imp 2656 4083
imp 4824 95
imp 4823 4825
imp 4826 95
imp 4827 95
imp 4822 4828
imp 4829 95
imp 4830 95
imp 4821 4831
imp 4832 95
= 3052 0
imp 4833 4834
imp 4820 4835
imp 4801 4836
imp 2692 4837
imp 1691 4838
imp 1443 4839
imp 2652 4840
+ 603 0
= 4842 57
imp 4843 95
all 4844
imp 4845 95
imp 4595 2986
imp 2660 2676
imp 4595 4848
= 551 57
imp 2653 2676
imp 4850 4851
imp 2660 2122
imp 4850 4853
imp 4854 95
imp 4852 4855
imp 4856 95
imp 4857 95
imp 4849 4858
imp 4859 95
imp 4860 95
imp 4847 4861
imp 4862 95
imp 2121 231
imp 2653 4864
imp 2656 2677
imp 2653 4866
imp 2121 2677
imp 2660 4868
imp 2656 231
imp 2660 4870
imp 4871 95
imp 4869 4872
imp 4873 95
imp 4874 95
imp 4867 4875
imp 4876 95
imp 4877 95
imp 4865 4878
imp 4879 95
imp 2121 232
imp 2122 4881
imp 2656 2695
imp 2122 4883
imp 2121 2695
imp 2676 4885
imp 2656 232
imp 2676 4887
imp 4888 95
imp 4886 4889
imp 4890 95
imp 4891 95
imp 4884 4892
imp 4893 95
imp 4894 95
imp 4882 4895
imp 4896 95
imp 4595 332
imp 4595 2712
imp 4850 2714
imp 4850 2716
imp 4901 95
imp 4900 4902
imp 4903 95
imp 4904 95
imp 4899 4905
imp 4906 95
imp 4907 95
imp 4898 4908
imp 4909 95
imp 4910 110
imp 4897 4911
imp 4880 4912
imp 4863 4913
imp 2652 4914
imp 2647 4915
imp 4846 4916
all 4917
all 4918
+ 1026 0
= 4920 57
imp 4921 95
all 4922
imp 4923 95
imp 4595 1445
imp 2741 4925
imp 4850 2657
imp 2741 4927
= 603 57
imp 4595 2657
imp 4929 4930
imp 4850 1445
imp 4929 4932
imp 4933 95
imp 4931 4934
imp 4935 95
imp 4936 95
imp 4928 4937
imp 4938 95
imp 4939 95
imp 4926 4940
imp 4941 95
imp 2653 231
imp 4595 4943
imp 2660 2677
imp 4595 4945
imp 2653 2677
imp 4850 4947
imp 2660 231
imp 4850 4949
imp 4950 95
imp 4948 4951
imp 4952 95
imp 4953 95
imp 4946 4954
imp 4955 95
imp 4956 95
imp 4944 4957
imp 4958 95
imp 2653 232
imp 1445 4960
imp 2660 2695
imp 1445 4962
imp 2653 2695
imp 2657 4964
imp 2660 232
imp 2657 4966
imp 4967 95
imp 4965 4968
imp 4969 95
imp 4970 95
imp 4963 4971
imp 4972 95
imp 4973 95
imp 4961 4974
imp 4975 95
imp 2741 332
imp 2741 2712
imp 4929 2714
imp 4929 2716
imp 4980 95
imp 4979 4981
imp 4982 95
imp 4983 95
imp 4978 4984
imp 4985 95
imp 4986 95
imp 4977 4987
imp 4988 95
imp 4989 110
imp 4976 4990
imp 4959 4991
imp 4942 4992
imp 2647 4993
imp 4846 4994
imp 4924 4995
all 4996
all 4997
all 4998
+ 1447 0
= 5000 57
imp 5001 95
all 5002
imp 5003 95
imp 2741 1445
imp 4648 5005
imp 4929 2657
imp 4648 5007
= 1026 57
imp 2741 2657
imp 5009 5010
imp 4929 1445
imp 5009 5012
imp 5013 95
imp 5011 5014
imp 5015 95
imp 5016 95
imp 5008 5017
imp 5018 95
imp 5019 95
imp 5006 5020
imp 5021 95
imp 2741 2674
imp 2741 2678
imp 4929 2680
imp 4929 2682
imp 5026 95
imp 5025 5027
imp 5028 95
imp 5029 95
imp 5024 5030
imp 5031 95
imp 5032 95
imp 5023 5033
imp 5034 95
imp 4648 332
imp 4648 2712
imp 5009 2714
imp 5009 2716
imp 5039 95
imp 5038 5040
imp 5041 95
imp 5042 95
imp 5037 5043
imp 5044 95
imp 5045 95
imp 5036 5046
imp 5047 95
imp 5048 110
imp 2710 5049
imp 5035 5050
imp 5022 5051
imp 1443 5052
imp 4924 5053
imp 5004 5054
all 5055
all 5056
all 5057
all 5058
+ 2145 0
= 5060 57
imp 5061 95
all 5062
imp 5063 95
imp 3479 2654
imp 3479 2658
imp 4738 2661
imp 4738 2663
imp 5068 95
imp 5067 5069
imp 5070 95
imp 5071 95
imp 5066 5072
imp 5073 95
imp 5074 95
imp 5065 5075
imp 5076 95
imp 3479 332
imp 3479 2712
imp 4738 2714
imp 4738 2716
imp 5081 95
imp 5080 5082
imp 5083 95
imp 5084 95
imp 5079 5085
imp 5086 95
imp 5087 95
imp 5078 5088
imp 5089 95
imp 5090 110
imp 2710 5091
imp 2692 5092
imp 5077 5093
imp 1443 5094
imp 2652 5095
imp 5064 5096
all 5097
all 5098
all 5099
all 5100
all 5101
spec 2739 133 4454
spec 5102 118 5103
spec 5059 20 5104
spec 4999 8 5105
spec 4919 0 5106
spec 2734 2315 5107
spec 4841 1447 5108
= 1495 445
imp 5110 95
all 5111
imp 5112 95
= 2153 9
imp 5114 95
all 5115
imp 5116 95
= 2648 8
imp 5118 95
all 5119
imp 5120 95
imp 5117 5121
spec 718 133 4454
spec 5122 57 5123
+ 2367 276
= 5125 1447
imp 5126 95
all 5127
imp 5128 95
imp 5129 95
imp 5113 5130
= 133 1026
imp 2356 5132
imp 5131 95
imp 2362 5134
imp 5135 95
imp 5133 5136
mp 5135 4454 4454
intro 5138
intro 5139
mp 5137 4454 5140
intro 5141
dne 5142
spec 521 57 4454
mp 2362 5143 5144
mp 5113 4454 4454
intro 5146
intro 5147
mp 5131 5145 5148
intro 5149
dne 5150
mp 5113 5124 5151
mp 1443 5109 5152
= 1495 9
imp 5154 95
all 5155
imp 5156 95
= 1439 8
imp 5158 95
all 5159
imp 5160 95
imp 5157 5161
spec 718 118 4454
spec 5162 57 5163
= 2368 1026
imp 5165 95
all 5166
imp 5167 95
imp 5168 95
imp 2366 5169
= 118 603
imp 2356 5171
imp 5170 95
imp 2362 5173
imp 5174 95
imp 5172 5175
mp 5174 4454 4454
intro 5177
intro 5178
mp 5176 4454 5179
intro 5180
dne 5181
mp 2362 5182 5144
mp 2366 4454 4454
intro 5184
intro 5185
mp 5170 5183 5186
intro 5187
dne 5188
mp 2366 5164 5189
mp 1691 5153 5190
= 275 9
imp 5192 95
all 5193
imp 5194 95
imp 5195 940
spec 718 20 4454
spec 5196 57 5197
= 2748 603
imp 5199 95
all 5200
imp 5201 95
imp 5202 95
imp 2747 5203
= 20 551
imp 2356 5205
imp 5204 95
imp 2362 5207
imp 5208 95
imp 5206 5209
mp 5208 4454 4454
intro 5211
intro 5212
mp 5210 4454 5213
intro 5214
dne 5215
mp 2362 5216 5144
mp 2747 4454 4454
intro 5218
intro 5219
mp 5204 5217 5220
intro 5221
dne 5222
mp 2747 5198 5223
mp 1314 5191 5224
* 57 118
= 8 5226
imp 4648 5227
* 57 133
= 8 5229
imp 2741 5230
imp 4648 95
imp 2741 95
imp 5233 4786
imp 5232 5234
imp 5233 4788
imp 5232 5236
imp 5233 4790
imp 5232 5238
imp 5233 4792
imp 5232 5240
imp 5241 95
imp 5239 5242
imp 5243 95
imp 5244 95
imp 5237 5245
imp 5246 95
imp 5247 95
imp 5235 5248
imp 5249 95
imp 5250 95
imp 5231 5251
imp 5252 95
imp 5253 95
imp 5228 5254
imp 5255 95
imp 5176 95
imp 5137 95
= 276 1447
imp 2356 5259
= 2153 445
imp 5261 95
all 5262
imp 5263 95
+ 2367 466
= 5265 2145
imp 5266 95
all 5267
imp 5268 95
imp 5269 95
imp 5264 5270
imp 5271 95
imp 2362 5272
imp 5273 95
imp 5260 5274
imp 5275 95
= 0 5229
imp 3479 5277
* 57 276
= 0 5279
imp 4648 5280
imp 3479 95
imp 2122 197
imp 2121 5283
imp 5232 5284
imp 5282 5285
imp 2676 514
imp 2121 5287
imp 5232 5288
imp 5282 5289
imp 2122 514
imp 2656 5291
imp 5232 5292
imp 5282 5293
imp 2676 197
imp 2656 5295
imp 5232 5296
imp 5282 5297
imp 5298 95
imp 5294 5299
imp 5300 95
imp 5301 95
imp 5290 5302
imp 5303 95
imp 5304 95
imp 5286 5305
imp 5306 95
imp 5307 95
imp 5281 5308
imp 5309 95
imp 5310 95
imp 5278 5311
imp 5312 95
imp 5296 95
imp 5292 5314
imp 5315 95
imp 5316 95
imp 5288 5317
imp 5318 95
imp 5319 95
imp 5284 5320
imp 5321 95
imp 5313 5322
imp 5258 5323
imp 5276 5324
imp 1638 5325
= 466 2145
imp 2356 5327
+ 1911 0
= 5329 445
imp 5330 95
all 5331
imp 5332 95
+ 2367 551
= 5334 2067
imp 5335 95
all 5336
imp 5337 95
imp 5338 95
imp 5333 5339
imp 5340 95
imp 2362 5341
imp 5342 95
imp 5328 5343
imp 5344 95
= 8 1447
imp 2356 5346
= 2765 2145
imp 5348 95
all 5349
imp 5350 95
imp 5351 95
imp 2764 5352
imp 5353 95
imp 2362 5354
imp 5355 95
imp 5347 5356
imp 5357 95
= 2145 1
imp 5359 4067
* 57 466
= 0 5361
imp 3479 5362
imp 5359 95
imp 2653 1235
imp 5282 5365
imp 5364 5366
imp 2653 4075
imp 5282 5368
imp 5364 5369
imp 2660 4079
imp 5282 5371
imp 5364 5372
imp 2660 4083
imp 5282 5374
imp 5364 5375
imp 5376 95
imp 5373 5377
imp 5378 95
imp 5379 95
imp 5370 5380
imp 5381 95
imp 5382 95
imp 5367 5383
imp 5384 95
imp 5385 95
imp 5363 5386
imp 5387 95
imp 5388 95
imp 5360 5389
imp 5390 95
imp 5374 95
imp 5371 5392
imp 5393 95
imp 5394 95
imp 5368 5395
imp 5396 95
imp 5397 95
imp 5365 5398
imp 5399 95
imp 5391 5400
imp 5358 5401
imp 5345 5402
imp 1638 5403
all 5404
= 20 2067
imp 2356 5406
= 2748 2315
imp 5408 95
all 5409
imp 5410 95
imp 5411 95
imp 2747 5412
imp 5413 95
imp 2362 5414
imp 5415 95
imp 5407 5416
imp 5417 95
= 8 2145
imp 2356 5419
= 2765 2067
imp 5421 95
all 5422
imp 5423 95
imp 5424 95
imp 2764 5425
imp 5426 95
imp 2362 5427
imp 5428 95
imp 5420 5429
imp 5430 95
= 2067 1
imp 5432 4067
imp 5359 4070
imp 5432 95
imp 5364 4072
imp 5435 5436
imp 5364 4076
imp 5435 5438
imp 5364 4080
imp 5435 5440
imp 5364 4084
imp 5435 5442
imp 5443 95
imp 5441 5444
imp 5445 95
imp 5446 95
imp 5439 5447
imp 5448 95
imp 5449 95
imp 5437 5450
imp 5451 95
imp 5452 95
imp 5434 5453
imp 5454 95
imp 5455 95
imp 5433 5456
imp 5457 95
imp 4084 95
imp 4080 5459
imp 5460 95
imp 5461 95
imp 4076 5462
imp 5463 95
imp 5464 95
imp 4072 5465
imp 5466 95
imp 5458 5467
imp 5431 5468
imp 5418 5469
imp 1638 5470
all 5471
all 5472
= 20 2315
imp 2356 5474
= 2748 3052
imp 5476 95
all 5477
imp 5478 95
imp 5479 95
imp 2747 5480
imp 5481 95
imp 2362 5482
imp 5483 95
imp 5475 5484
imp 5485 95
imp 4754 4067
imp 1445 4070
imp 4754 95
imp 2784 4072
imp 5489 5490
imp 2784 4076
imp 5489 5492
imp 2784 4080
imp 5489 5494
imp 2784 4084
imp 5489 5496
imp 5497 95
imp 5495 5498
imp 5499 95
imp 5500 95
imp 5493 5501
imp 5502 95
imp 5503 95
imp 5491 5504
imp 5505 95
imp 5506 95
imp 5488 5507
imp 5508 95
imp 5509 95
imp 5487 5510
imp 5511 95
imp 5512 5467
imp 2776 5513
imp 5486 5514
imp 1638 5515
all 5516
all 5517
all 5518
imp 2122 4067
imp 2783 5490
imp 2783 5492
imp 2783 5494
imp 2783 5496
imp 5524 95
imp 5523 5525
imp 5526 95
imp 5527 95
imp 5522 5528
imp 5529 95
imp 5530 95
imp 5521 5531
imp 5532 95
imp 5533 95
imp 5488 5534
imp 5535 95
imp 5536 95
imp 5520 5537
imp 5538 95
imp 5539 5467
imp 2776 5540
imp 2759 5541
imp 1638 5542
all 5543
all 5544
all 5545
all 5546
imp 5523 2805
imp 5548 95
imp 5549 95
imp 5522 5550
imp 5551 95
imp 5552 95
imp 5521 5553
imp 5554 95
imp 5555 95
imp 5488 5556
imp 5557 95
imp 5558 95
imp 5520 5559
imp 5560 95
imp 4080 2820
imp 5562 95
imp 5563 95
imp 4076 5564
imp 5565 95
imp 5566 95
imp 4072 5567
imp 5568 95
imp 5561 5569
imp 2776 5570
imp 2759 5571
imp 1638 5572
all 5573
all 5574
all 5575
all 5576
all 5577
imp 5522 2808
imp 5579 95
imp 5580 95
imp 5521 5581
imp 5582 95
imp 5583 95
imp 2782 5584
imp 5585 95
imp 5586 95
imp 5520 5587
imp 5588 95
imp 4076 2823
imp 5590 95
imp 5591 95
imp 4072 5592
imp 5593 95
imp 5589 5594
imp 2776 5595
imp 2759 5596
imp 1638 5597
all 5598
all 5599
all 5600
all 5601
all 5602
all 5603
imp 5521 2811
imp 5605 95
imp 5606 95
imp 2782 5607
imp 5608 95
imp 5609 95
imp 2779 5610
imp 5611 95
imp 4072 2826
imp 5613 95
imp 5612 5614
imp 2776 5615
imp 2759 5616
imp 1638 5617
all 5618
all 5619
all 5620
all 5621
all 5622
all 5623
all 5624
spec 2840 1 4454
spec 5625 57 5626
spec 5604 57 5627
spec 5578 1 5628
spec 5547 1026 5629
spec 5519 603 5630
spec 5473 133 5631
spec 5405 118 5632
spec 5326 8 5633
refl 1
law 5635
mp 1638 5634 5636
mp 5258 5637 4454
mp 5257 5638 4454
imp 2356 2865
= 2765 551
imp 5641 95
all 5642
imp 5643 95
imp 5644 95
imp 2764 5645
imp 5646 95
imp 2362 5647
imp 5648 95
imp 5640 5649
imp 5650 95
= 2306 1
imp 5652 2653
= 234 3376
imp 5654 95
all 5655
imp 5656 95
= 10 3372
imp 5658 95
all 5659
imp 5660 95
* 3376 551
+ 5662 0
v n21
= 5663 5664
imp 5665 95
imp 5661 5666
imp 5667 95
imp 5668 95
all 5669
imp 5670 95
imp 5657 5671
imp 5672 95
imp 5653 5673
imp 5674 95
imp 5652 2741
* 3376 1026
+ 5677 0
v n23
= 5678 5679
imp 5680 95
imp 5661 5681
imp 5682 95
imp 5683 95
all 5684
imp 5685 95
imp 5657 5686
imp 5687 95
imp 5676 5688
imp 5689 95
imp 5652 4648
* 3376 1447
+ 5692 0
v n24
= 5693 5694
imp 5695 95
imp 5661 5696
imp 5697 95
imp 5698 95
all 5699
imp 5700 95
imp 5657 5701
imp 5702 95
imp 5691 5703
imp 5704 95
= 175 5664
imp 5706 95
all 5707
imp 5708 95
imp 5709 2087
all 5710
all 5711
s 3380
+ 5713 0
s 3839
* 5715 8
s 5716
= 5714 5717
imp 5718 95
all 5719
imp 5720 95
* 0 5717
+ 5722 3380
= 20 5723
imp 5724 95
all 5725
imp 5726 95
imp 5727 95
imp 5721 5728
imp 5729 95
imp 5730 95
imp 5712 5731
imp 5732 95
imp 5733 95
imp 461 5734
imp 5735 95
imp 5736 95
all 5737
imp 5738 95
imp 5739 95
all 5740
imp 5741 95
v n22
= 175 5743
imp 5744 95
all 5745
imp 5746 95
imp 5747 2087
all 5748
all 5749
+ 5715 0
v n20
s 5752
* 5753 8
s 5754
= 5751 5755
imp 5756 95
all 5757
imp 5758 95
* 0 5755
+ 5760 3839
= 20 5761
imp 5762 95
all 5763
imp 5764 95
imp 5765 95
imp 5759 5766
imp 5767 95
imp 5768 95
imp 5750 5769
imp 5770 95
imp 5771 95
imp 461 5772
imp 5773 95
imp 5774 95
all 5775
imp 5776 95
imp 5777 95
all 5778
imp 5779 95
= 3376 1
imp 5781 3479
= 234 3372
imp 5783 95
all 5784
imp 5785 95
= 10 3380
imp 5787 95
all 5788
imp 5789 95
* 3372 2145
+ 5791 0
v n25
= 5792 5793
imp 5794 95
imp 5790 5795
imp 5796 95
imp 5797 95
all 5798
imp 5799 95
imp 5786 5800
imp 5801 95
imp 5782 5802
imp 5803 95
imp 5781 4648
* 3372 1447
+ 5806 0
= 5807 5694
imp 5808 95
imp 5790 5809
imp 5810 95
imp 5811 95
all 5812
imp 5813 95
imp 5786 5814
imp 5815 95
imp 5805 5816
imp 5817 95
imp 5781 4595
* 3372 603
+ 5820 0
= 5821 5743
imp 5822 95
imp 5790 5823
imp 5824 95
imp 5825 95
all 5826
imp 5827 95
imp 5786 5828
imp 5829 95
imp 5819 5830
imp 5831 95
imp 2356 2790
= 2421 603
imp 5834 95
all 5835
imp 5836 95
imp 5837 95
imp 2420 5838
imp 5839 95
imp 2362 5840
imp 5841 95
imp 5833 5842
imp 5843 95
imp 5844 5313
imp 5258 5845
imp 5276 5846
imp 5832 5847
imp 5818 5848
imp 5804 5849
imp 5780 5850
= 175 5679
imp 5852 95
all 5853
imp 5854 95
imp 5855 2087
all 5856
all 5857
+ 5753 0
s 5664
* 5860 8
s 5861
= 5859 5862
imp 5863 95
all 5864
imp 5865 95
* 0 5862
+ 5867 5752
= 20 5868
imp 5869 95
all 5870
imp 5871 95
imp 5872 95
imp 5866 5873
imp 5874 95
imp 5875 95
imp 5858 5876
imp 5877 95
imp 5878 95
imp 461 5879
imp 5880 95
imp 5881 95
all 5882
imp 5883 95
imp 5884 95
all 5885
imp 5886 95
= 3372 1
imp 5888 5359
= 234 3380
imp 5890 95
all 5891
imp 5892 95
= 10 3839
imp 5894 95
all 5895
imp 5896 95
* 3380 2067
+ 5898 0
v n26
= 5899 5900
imp 5901 95
imp 5897 5902
imp 5903 95
imp 5904 95
all 5905
imp 5906 95
imp 5893 5907
imp 5908 95
imp 5889 5909
imp 5910 95
imp 5888 3479
* 3380 2145
+ 5913 0
= 5914 5793
imp 5915 95
imp 5897 5916
imp 5917 95
imp 5918 95
all 5919
imp 5920 95
imp 5893 5921
imp 5922 95
imp 5912 5923
imp 5924 95
imp 5888 2741
* 3380 1026
+ 5927 0
= 5928 5679
imp 5929 95
imp 5897 5930
imp 5931 95
imp 5932 95
all 5933
imp 5934 95
imp 5893 5935
imp 5936 95
imp 5926 5937
imp 5938 95
imp 2356 2785
= 2421 1026
imp 5941 95
all 5942
imp 5943 95
imp 5944 95
imp 2420 5945
imp 5946 95
imp 2362 5947
imp 5948 95
imp 5940 5949
imp 5950 95
imp 5951 5391
imp 5358 5952
imp 5345 5953
imp 5939 5954
imp 5925 5955
imp 5911 5956
imp 5887 5957
all 5958
= 175 5694
imp 5960 95
all 5961
imp 5962 95
imp 5963 2087
all 5964
all 5965
+ 5860 0
s 5743
* 5968 8
s 5969
= 5967 5970
imp 5971 95
all 5972
imp 5973 95
* 0 5970
+ 5975 5664
= 20 5976
imp 5977 95
all 5978
imp 5979 95
imp 5980 95
imp 5974 5981
imp 5982 95
imp 5983 95
imp 5966 5984
imp 5985 95
imp 5986 95
imp 461 5987
imp 5988 95
imp 5989 95
all 5990
imp 5991 95
imp 5992 95
all 5993
imp 5994 95
= 3380 1
imp 5996 5432
= 234 3839
imp 5998 95
all 5999
imp 6000 95
= 10 5752
imp 6002 95
all 6003
imp 6004 95
* 3839 2315
+ 6006 0
v n27
= 6007 6008
imp 6009 95
imp 6005 6010
imp 6011 95
imp 6012 95
all 6013
imp 6014 95
imp 6001 6015
imp 6016 95
imp 5997 6017
imp 6018 95
imp 5996 5359
* 3839 2067
+ 6021 0
= 6022 5900
imp 6023 95
imp 6005 6024
imp 6025 95
imp 6026 95
all 6027
imp 6028 95
imp 6001 6029
imp 6030 95
imp 6020 6031
imp 6032 95
imp 5996 4648
* 3839 1447
+ 6035 0
= 6036 5694
imp 6037 95
imp 6005 6038
imp 6039 95
imp 6040 95
all 6041
imp 6042 95
imp 6001 6043
imp 6044 95
imp 6034 6045
imp 6046 95
imp 2356 2891
= 2421 1447
imp 6049 95
all 6050
imp 6051 95
imp 6052 95
imp 2420 6053
imp 6054 95
imp 2362 6055
imp 6056 95
imp 6048 6057
imp 6058 95
imp 6059 5458
imp 5431 6060
imp 5418 6061
imp 6047 6062
imp 6033 6063
imp 6019 6064
imp 5995 6065
all 6066
all 6067
= 175 5793
imp 6069 95
all 6070
imp 6071 95
imp 6072 2087
all 6073
all 6074
+ 5968 0
s 5679
* 6077 8
s 6078
= 6076 6079
imp 6080 95
all 6081
imp 6082 95
* 0 6079
+ 6084 5743
= 20 6085
imp 6086 95
all 6087
imp 6088 95
imp 6089 95
imp 6083 6090
imp 6091 95
imp 6092 95
imp 6075 6093
imp 6094 95
imp 6095 95
imp 461 6096
imp 6097 95
imp 6098 95
all 6099
imp 6100 95
imp 6101 95
all 6102
imp 6103 95
= 3839 1
imp 6105 4754
= 234 5752
imp 6107 95
all 6108
imp 6109 95
= 10 5664
imp 6111 95
all 6112
imp 6113 95
* 5752 3052
+ 6115 0
v n28
= 6116 6117
imp 6118 95
imp 6114 6119
imp 6120 95
imp 6121 95
all 6122
imp 6123 95
imp 6110 6124
imp 6125 95
imp 6106 6126
imp 6127 95
imp 6105 5432
* 5752 2315
+ 6130 0
= 6131 6008
imp 6132 95
imp 6114 6133
imp 6134 95
imp 6135 95
all 6136
imp 6137 95
imp 6110 6138
imp 6139 95
imp 6129 6140
imp 6141 95
imp 6105 1445
* 5752 133
+ 6144 0
= 6145 5793
imp 6146 95
imp 6114 6147
imp 6148 95
imp 6149 95
all 6150
imp 6151 95
imp 6110 6152
imp 6153 95
imp 6143 6154
imp 6155 95
= 8 2067
imp 2356 6157
= 2765 2315
imp 6159 95
all 6160
imp 6161 95
imp 6162 95
imp 2764 6163
imp 6164 95
imp 2362 6165
imp 6166 95
imp 6158 6167
imp 6168 95
imp 5432 4070
imp 5435 4072
imp 5489 6171
imp 5435 4076
imp 5489 6173
imp 5435 4080
imp 5489 6175
imp 5435 4084
imp 5489 6177
imp 6178 95
imp 6176 6179
imp 6180 95
imp 6181 95
imp 6174 6182
imp 6183 95
imp 6184 95
imp 6172 6185
imp 6186 95
imp 6187 95
imp 6170 6188
imp 6189 95
imp 6190 95
imp 5487 6191
imp 6192 95
imp 3051 6193
imp 6169 6194
imp 5486 6195
imp 6156 6196
imp 6142 6197
imp 6128 6198
imp 6104 6199
all 6200
all 6201
all 6202
= 175 5900
imp 6204 95
all 6205
imp 6206 95
imp 6207 2087
all 6208
all 6209
+ 6077 0
s 5694
* 6212 8
s 6213
= 6211 6214
imp 6215 95
all 6216
imp 6217 95
* 0 6214
+ 6219 5679
= 20 6220
imp 6221 95
all 6222
imp 6223 95
imp 6224 95
imp 6218 6225
imp 6226 95
imp 6227 95
imp 6210 6228
imp 6229 95
imp 6230 95
imp 461 6231
imp 6232 95
imp 6233 95
all 6234
imp 6235 95
imp 6236 95
all 6237
imp 6238 95
= 5752 1
imp 6240 4802
= 234 5664
imp 6242 95
all 6243
imp 6244 95
= 10 5743
imp 6246 95
all 6247
imp 6248 95
* 5664 2306
+ 6250 0
v n29
= 6251 6252
imp 6253 95
imp 6249 6254
imp 6255 95
imp 6256 95
all 6257
imp 6258 95
imp 6245 6259
imp 6260 95
imp 6241 6261
imp 6262 95
imp 6240 2122
* 5664 276
+ 6265 0
= 6266 6117
imp 6267 95
imp 6249 6268
imp 6269 95
imp 6270 95
all 6271
imp 6272 95
imp 6245 6273
imp 6274 95
imp 6264 6275
imp 6276 95
imp 6240 1445
* 5664 133
+ 6279 0
= 6280 5900
imp 6281 95
imp 6249 6282
imp 6283 95
imp 6284 95
all 6285
imp 6286 95
imp 6245 6287
imp 6288 95
imp 6278 6289
imp 6290 95
= 20 3052
imp 2356 6292
= 2748 2306
imp 6294 95
all 6295
imp 6296 95
imp 6297 95
imp 2747 6298
imp 6299 95
imp 2362 6300
imp 6301 95
imp 6293 6302
imp 6303 95
imp 4802 4067
imp 4802 95
imp 6306 4073
imp 6306 4077
imp 6306 4081
imp 6306 4085
imp 6310 95
imp 6309 6311
imp 6312 95
imp 6313 95
imp 6308 6314
imp 6315 95
imp 6316 95
imp 6307 6317
imp 6318 95
imp 6319 95
imp 4071 6320
imp 6321 95
imp 6322 95
imp 6305 6323
imp 6324 95
imp 3051 6325
imp 3039 6326
imp 6304 6327
imp 6291 6328
imp 6277 6329
imp 6263 6330
imp 6239 6331
all 6332
all 6333
all 6334
all 6335
= 175 6008
imp 6337 95
all 6338
imp 6339 95
imp 6340 2087
all 6341
all 6342
+ 6212 0
s 5793
* 6345 8
s 6346
= 6344 6347
imp 6348 95
all 6349
imp 6350 95
* 0 6347
+ 6352 5694
= 20 6353
imp 6354 95
all 6355
imp 6356 95
imp 6357 95
imp 6351 6358
imp 6359 95
imp 6360 95
imp 6343 6361
imp 6362 95
imp 6363 95
imp 461 6364
imp 6365 95
imp 6366 95
all 6367
imp 6368 95
imp 6369 95
all 6370
imp 6371 95
= 5664 1
imp 6373 2121
= 234 5743
imp 6375 95
all 6376
imp 6377 95
= 10 5679
imp 6379 95
all 6380
imp 6381 95
* 5743 466
+ 6383 0
v n30
= 6384 6385
imp 6386 95
imp 6382 6387
imp 6388 95
imp 6389 95
all 6390
imp 6391 95
imp 6378 6392
imp 6393 95
imp 6374 6394
imp 6395 95
imp 6373 2122
* 5743 276
+ 6398 0
= 6399 6252
imp 6400 95
imp 6382 6401
imp 6402 95
imp 6403 95
all 6404
imp 6405 95
imp 6378 6406
imp 6407 95
imp 6397 6408
imp 6409 95
imp 6373 1445
* 5743 133
+ 6412 0
= 6413 6008
imp 6414 95
imp 6382 6415
imp 6416 95
imp 6417 95
all 6418
imp 6419 95
imp 6378 6420
imp 6421 95
imp 6411 6422
imp 6423 95
imp 6424 4104
imp 6410 6425
imp 6396 6426
imp 6372 6427
all 6428
all 6429
all 6430
all 6431
all 6432
= 175 6117
imp 6434 95
all 6435
imp 6436 95
imp 6437 2087
all 6438
all 6439
s 5900
* 6441 8
s 6442
= 2939 6443
imp 6444 95
all 6445
imp 6446 95
* 0 6443
+ 6448 1026
= 20 6449
imp 6450 95
all 6451
imp 6452 95
imp 6453 95
imp 6447 6454
imp 6455 95
imp 6456 95
imp 6440 6457
imp 6458 95
imp 6459 95
imp 461 6460
imp 6461 95
imp 6462 95
all 6463
imp 6464 95
imp 6465 95
all 6466
imp 6467 95
v n31
= 2974 6469
imp 6470 95
imp 2972 6471
imp 6472 95
imp 6473 95
all 6474
imp 6475 95
imp 2968 6476
imp 6477 95
imp 2964 6478
imp 6479 95
= 2988 6385
imp 6481 95
imp 2972 6482
imp 6483 95
imp 6484 95
all 6485
imp 6486 95
imp 2968 6487
imp 6488 95
imp 2986 6489
imp 6490 95
= 3002 6117
imp 6492 95
imp 2972 6493
imp 6494 95
imp 6495 95
all 6496
imp 6497 95
imp 2968 6498
imp 6499 95
imp 3000 6500
imp 6501 95
imp 6502 4104
imp 6491 6503
imp 6480 6504
imp 6468 6505
all 6506
all 6507
all 6508
all 6509
all 6510
all 6511
v n32
= 2974 6513
imp 6514 95
imp 2972 6515
imp 6516 95
imp 6517 95
all 6518
imp 6519 95
imp 2968 6520
imp 6521 95
imp 2964 6522
imp 6523 95
= 2988 6469
imp 6525 95
imp 2972 6526
imp 6527 95
imp 6528 95
all 6529
imp 6530 95
imp 2968 6531
imp 6532 95
imp 2986 6533
imp 6534 95
= 3002 6252
imp 6536 95
imp 2972 6537
imp 6538 95
imp 6539 95
all 6540
imp 6541 95
imp 2968 6542
imp 6543 95
imp 3000 6544
imp 6545 95
imp 6546 4104
imp 6535 6547
imp 6524 6548
imp 2963 6549
all 6550
all 6551
all 6552
all 6553
all 6554
all 6555
all 6556
spec 6557 3376 4454
spec 6512 2306 6558
spec 6433 1026 6559
spec 6336 603 6560
spec 6203 466 6561
spec 6068 133 6562
spec 5959 118 6563
spec 5851 8 6564
mp 5742 6565 4454
mp 5705 6566 4454
mp 5690 6567 4454
mp 5675 6568 4454
mp 5258 6569 4454
mp 5257 6570 4454
mp 5651 6571 4454
mp 5256 5639 6572
mp 4801 5225 6573
imp 2741 4070
= 0 5226
imp 4595 6576
imp 4595 95
imp 6578 4773
imp 5233 6579
imp 6578 4774
imp 5233 6581
imp 6578 4775
imp 5233 6583
imp 6578 4776
imp 5233 6585
imp 6586 95
imp 6584 6587
imp 6588 95
imp 6589 95
imp 6582 6590
imp 6591 95
imp 6592 95
imp 6580 6593
imp 6594 95
imp 6595 95
imp 6577 6596
imp 6597 95
imp 6598 95
imp 6575 6599
imp 6600 95
imp 5210 95
imp 4648 6576
imp 2741 5277
imp 1445 197
imp 2122 6605
imp 5233 6606
imp 5232 6607
imp 2657 514
imp 2122 6609
imp 5233 6610
imp 5232 6611
imp 1445 514
imp 2676 6613
imp 5233 6614
imp 5232 6615
imp 2657 197
imp 2676 6617
imp 5233 6618
imp 5232 6619
imp 6620 95
imp 6616 6621
imp 6622 95
imp 6623 95
imp 6612 6624
imp 6625 95
imp 6626 95
imp 6608 6627
imp 6628 95
imp 6629 95
imp 6604 6630
imp 6631 95
imp 6632 95
imp 6603 6633
imp 6634 95
imp 6618 95
imp 6614 6636
imp 6637 95
imp 6638 95
imp 6610 6639
imp 6640 95
imp 6641 95
imp 6606 6642
imp 6643 95
imp 6635 6644
imp 5257 6645
imp 5258 6646
imp 1638 6647
imp 2356 2850
= 2765 1447
imp 6650 95
all 6651
imp 6652 95
imp 6653 95
imp 2764 6654
imp 6655 95
imp 2362 6656
imp 6657 95
imp 6649 6658
imp 6659 95
imp 3479 4067
imp 5232 4821
imp 5282 6662
imp 5232 4822
imp 5282 6664
imp 5232 4823
imp 5282 6666
imp 5232 4824
imp 5282 6668
imp 6669 95
imp 6667 6670
imp 6671 95
imp 6672 95
imp 6665 6673
imp 6674 95
imp 6675 95
imp 6663 6676
imp 6677 95
imp 6678 95
imp 5281 6679
imp 6680 95
imp 6681 95
imp 6661 6682
imp 6683 95
imp 6684 4833
imp 6660 6685
imp 5276 6686
imp 1638 6687
all 6688
= 20 2145
imp 2356 6690
= 2748 2067
imp 6692 95
all 6693
imp 6694 95
imp 6695 95
imp 2747 6696
imp 6697 95
imp 2362 6698
imp 6699 95
imp 6691 6700
imp 6701 95
imp 3479 4070
imp 5282 4072
imp 5364 6704
imp 5282 4076
imp 5364 6706
imp 5282 4080
imp 5364 6708
imp 5282 4084
imp 5364 6710
imp 6711 95
imp 6709 6712
imp 6713 95
imp 6714 95
imp 6707 6715
imp 6716 95
imp 6717 95
imp 6705 6718
imp 6719 95
imp 6720 95
imp 6703 6721
imp 6722 95
imp 6723 95
imp 5360 6724
imp 6725 95
imp 6726 5467
imp 5358 6727
imp 6702 6728
imp 1638 6729
all 6730
all 6731
imp 5435 5490
imp 5435 5492
imp 5435 5494
imp 5435 5496
imp 6736 95
imp 6735 6737
imp 6738 95
imp 6739 95
imp 6734 6740
imp 6741 95
imp 6742 95
imp 6733 6743
imp 6744 95
imp 6745 95
imp 5488 6746
imp 6747 95
imp 6748 95
imp 5433 6749
imp 6750 95
imp 6751 5467
imp 2776 6752
imp 5418 6753
imp 1638 6754
all 6755
all 6756
all 6757
spec 5547 603 5629
spec 6758 551 6759
spec 6732 118 6760
spec 6689 20 6761
spec 6648 0 6762
mp 1638 6763 5636
mp 5257 6764 4454
mp 6602 6765 4454
imp 5652 2121
* 3376 466
+ 6768 0
= 6769 5752
imp 6770 95
imp 5661 6771
imp 6772 95
imp 6773 95
all 6774
imp 6775 95
imp 5657 6776
imp 6777 95
imp 6767 6778
imp 6779 95
imp 5652 4595
* 3376 603
+ 6782 0
= 6783 5743
imp 6784 95
imp 5661 6785
imp 6786 95
imp 6787 95
all 6788
imp 6789 95
imp 5657 6790
imp 6791 95
imp 6781 6792
imp 6793 95
imp 5781 2741
* 3372 1026
+ 6796 0
= 6797 5679
imp 6798 95
imp 5790 6799
imp 6800 95
imp 6801 95
all 6802
imp 6803 95
imp 5786 6804
imp 6805 95
imp 6795 6806
imp 6807 95
imp 5781 2653
* 3372 551
+ 6810 0
= 6811 5664
imp 6812 95
imp 5790 6813
imp 6814 95
imp 6815 95
all 6816
imp 6817 95
imp 5786 6818
imp 6819 95
imp 6809 6820
imp 6821 95
imp 2356 2795
= 2421 551
imp 6824 95
all 6825
imp 6826 95
imp 6827 95
imp 2420 6828
imp 6829 95
imp 2362 6830
imp 6831 95
imp 6823 6832
imp 6833 95
imp 6834 6635
imp 5257 6835
imp 5258 6836
imp 6822 6837
imp 6808 6838
imp 5818 6839
imp 5780 6840
imp 5888 4648
* 3380 1447
+ 6843 0
= 6844 5694
imp 6845 95
imp 5897 6846
imp 6847 95
imp 6848 95
all 6849
imp 6850 95
imp 5893 6851
imp 6852 95
imp 6842 6853
imp 6854 95
imp 5888 4595
* 3380 603
+ 6857 0
= 6858 5743
imp 6859 95
imp 5897 6860
imp 6861 95
imp 6862 95
all 6863
imp 6864 95
imp 5893 6865
imp 6866 95
imp 6856 6867
imp 6868 95
imp 5844 6684
imp 6660 6870
imp 5276 6871
imp 6869 6872
imp 6855 6873
imp 5925 6874
imp 5887 6875
all 6876
imp 5996 3479
* 3839 2145
+ 6879 0
= 6880 5793
imp 6881 95
imp 6005 6882
imp 6883 95
imp 6884 95
all 6885
imp 6886 95
imp 6001 6887
imp 6888 95
imp 6878 6889
imp 6890 95
imp 5996 2741
* 3839 1026
+ 6893 0
= 6894 5679
imp 6895 95
imp 6005 6896
imp 6897 95
imp 6898 95
all 6899
imp 6900 95
imp 6001 6901
imp 6902 95
imp 6892 6903
imp 6904 95
imp 5951 6726
imp 5358 6906
imp 6702 6907
imp 6905 6908
imp 6891 6909
imp 6033 6910
imp 5995 6911
all 6912
all 6913
imp 6105 5359
* 5752 2067
+ 6916 0
= 6917 5900
imp 6918 95
imp 6114 6919
imp 6920 95
imp 6921 95
all 6922
imp 6923 95
imp 6110 6924
imp 6925 95
imp 6915 6926
imp 6927 95
= 6145 5694
imp 6929 95
imp 6114 6930
imp 6931 95
imp 6932 95
all 6933
imp 6934 95
imp 6110 6935
imp 6936 95
imp 6143 6937
imp 6938 95
imp 3051 5458
imp 5431 6940
imp 5418 6941
imp 6939 6942
imp 6928 6943
imp 6142 6944
imp 6104 6945
all 6946
all 6947
all 6948
imp 6240 4754
* 5664 3052
+ 6951 0
= 6952 6117
imp 6953 95
imp 6249 6954
imp 6955 95
imp 6956 95
all 6957
imp 6958 95
imp 6245 6959
imp 6960 95
imp 6950 6961
imp 6962 95
= 6266 6008
imp 6964 95
imp 6249 6965
imp 6966 95
imp 6967 95
all 6968
imp 6969 95
imp 6245 6970
imp 6971 95
imp 6264 6972
imp 6973 95
= 6280 5793
imp 6975 95
imp 6249 6976
imp 6977 95
imp 6978 95
all 6979
imp 6980 95
imp 6245 6981
imp 6982 95
imp 6278 6983
imp 6984 95
imp 5489 4073
imp 5489 4077
imp 5489 4081
imp 5489 4085
imp 6989 95
imp 6988 6990
imp 6991 95
imp 6992 95
imp 6987 6993
imp 6994 95
imp 6995 95
imp 6986 6996
imp 6997 95
imp 6998 95
imp 4071 6999
imp 7000 95
imp 7001 95
imp 5487 7002
imp 7003 95
imp 3051 7004
imp 3039 7005
imp 5486 7006
imp 6985 7007
imp 6974 7008
imp 6963 7009
imp 6239 7010
all 7011
all 7012
all 7013
all 7014
= 6384 6252
imp 7016 95
imp 6382 7017
imp 7018 95
imp 7019 95
all 7020
imp 7021 95
imp 6378 7022
imp 7023 95
imp 6374 7024
imp 7025 95
= 6399 6117
imp 7027 95
imp 6382 7028
imp 7029 95
imp 7030 95
all 7031
imp 7032 95
imp 6378 7033
imp 7034 95
imp 6397 7035
imp 7036 95
= 6413 5900
imp 7038 95
imp 6382 7039
imp 7040 95
imp 7041 95
all 7042
imp 7043 95
imp 6378 7044
imp 7045 95
imp 6411 7046
imp 7047 95
imp 7048 4104
imp 7037 7049
imp 7026 7050
imp 6372 7051
all 7052
all 7053
all 7054
all 7055
all 7056
= 2974 6385
imp 7058 95
imp 2972 7059
imp 7060 95
imp 7061 95
all 7062
imp 7063 95
imp 2968 7064
imp 7065 95
imp 2964 7066
imp 7067 95
= 2988 6252
imp 7069 95
imp 2972 7070
imp 7071 95
imp 7072 95
all 7073
imp 7074 95
imp 2968 7075
imp 7076 95
imp 2986 7077
imp 7078 95
= 3002 6008
imp 7080 95
imp 2972 7081
imp 7082 95
imp 7083 95
all 7084
imp 7085 95
imp 2968 7086
imp 7087 95
imp 3000 7088
imp 7089 95
imp 7090 4104
imp 7079 7091
imp 7068 7092
imp 6468 7093
all 7094
all 7095
all 7096
all 7097
all 7098
all 7099
imp 2963 6505
all 7101
all 7102
all 7103
all 7104
all 7105
all 7106
all 7107
spec 7108 3376 4454
spec 7100 2306 7109
spec 7057 603 7110
spec 7015 551 7111
spec 6949 276 7112
spec 6914 118 7113
spec 6877 20 7114
spec 6841 0 7115
mp 5742 7116 4454
mp 5690 7117 4454
mp 6794 7118 4454
mp 6780 7119 4454
mp 5257 7120 4454
mp 6602 7121 4454
mp 4712 7122 4454
mp 6601 6766 7123
mp 4785 6574 7124
= 2315 4069
imp 2653 7126
= 2315 447
imp 4595 7128
imp 2653 95
imp 6578 4756
imp 7130 7131
imp 6578 4759
imp 7130 7133
imp 6578 4761
imp 7130 7135
imp 6578 4763
imp 7130 7137
imp 7138 95
imp 7136 7139
imp 7140 95
imp 7141 95
imp 7134 7142
imp 7143 95
imp 7144 95
imp 7132 7145
imp 7146 95
imp 7147 95
imp 7129 7148
imp 7149 95
imp 7150 95
imp 7127 7151
imp 7152 95
imp 231 6605
imp 5233 7154
imp 6578 7155
imp 231 6609
imp 5233 7157
imp 6578 7158
imp 2677 6613
imp 5233 7160
imp 6578 7161
imp 2677 6617
imp 5233 7163
imp 6578 7164
imp 7165 95
imp 7162 7166
imp 7167 95
imp 7168 95
imp 7159 7169
imp 7170 95
imp 7171 95
imp 7156 7172
imp 7173 95
imp 7174 95
imp 6575 7175
imp 7176 95
imp 7177 95
imp 6577 7178
imp 7179 95
imp 7163 95
imp 7160 7181
imp 7182 95
imp 7183 95
imp 7157 7184
imp 7185 95
imp 7186 95
imp 7154 7187
imp 7188 95
imp 7180 7189
imp 5257 7190
imp 6602 7191
imp 1638 7192
imp 2741 4067
imp 1445 1235
imp 5232 7195
imp 5233 7196
imp 1445 4075
imp 5232 7198
imp 5233 7199
imp 2657 4079
imp 5232 7201
imp 5233 7202
imp 2657 4083
imp 5232 7204
imp 5233 7205
imp 7206 95
imp 7203 7207
imp 7208 95
imp 7209 95
imp 7200 7210
imp 7211 95
imp 7212 95
imp 7197 7213
imp 7214 95
imp 7215 95
imp 6603 7216
imp 7217 95
imp 7218 95
imp 7194 7219
imp 7220 95
imp 7204 95
imp 7201 7222
imp 7223 95
imp 7224 95
imp 7198 7225
imp 7226 95
imp 7227 95
imp 7195 7228
imp 7229 95
imp 7221 7230
imp 6660 7231
imp 5257 7232
imp 1638 7233
all 7234
= 20 1026
imp 2356 7236
= 2748 1447
imp 7238 95
all 7239
imp 7240 95
imp 7241 95
imp 2747 7242
imp 7243 95
imp 2362 7244
imp 7245 95
imp 7237 7246
imp 7247 95
imp 4648 4067
imp 5232 6704
imp 5232 6706
imp 5232 6708
imp 5232 6710
imp 7253 95
imp 7252 7254
imp 7255 95
imp 7256 95
imp 7251 7257
imp 7258 95
imp 7259 95
imp 7250 7260
imp 7261 95
imp 7262 95
imp 6703 7263
imp 7264 95
imp 7265 95
imp 7249 7266
imp 7267 95
imp 7268 5467
imp 5358 7269
imp 7248 7270
imp 1638 7271
all 7272
all 7273
= 20 1447
imp 2356 7275
= 2748 2145
imp 7277 95
all 7278
imp 7279 95
imp 7280 95
imp 2747 7281
imp 7282 95
imp 2362 7283
imp 7284 95
imp 7276 7285
imp 7286 95
imp 5282 5490
imp 5282 5492
imp 5282 5494
imp 5282 5496
imp 7291 95
imp 7290 7292
imp 7293 95
imp 7294 95
imp 7289 7295
imp 7296 95
imp 7297 95
imp 7288 7298
imp 7299 95
imp 7300 95
imp 5488 7301
imp 7302 95
imp 7303 95
imp 6661 7304
imp 7305 95
imp 7306 5467
imp 2776 7307
imp 7287 7308
imp 1638 7309
all 7310
all 7311
all 7312
spec 5547 466 5629
spec 7313 551 7314
spec 7274 8 7315
spec 7235 20 7316
spec 7193 2315 7317
mp 1638 7318 5636
mp 5651 7319 4454
mp 6602 7320 4454
= 2315 3052
imp 2356 7322
s 3052
+ 7324 0
= 7325 445
imp 7326 95
all 7327
imp 7328 95
+ 2367 3052
= 7330 2306
imp 7331 95
all 7332
imp 7333 95
imp 7334 95
imp 7329 7335
imp 7336 95
imp 2362 7337
imp 7338 95
imp 7323 7339
imp 7340 95
imp 5652 4802
* 3376 2306
+ 7343 0
= 7344 3839
imp 7345 95
imp 5661 7346
imp 7347 95
imp 7348 95
all 7349
imp 7350 95
imp 5657 7351
imp 7352 95
imp 7342 7353
imp 7354 95
imp 5781 5652
* 3372 3376
+ 7357 0
= 7358 5752
imp 7359 95
imp 5790 7360
imp 7361 95
imp 7362 95
all 7363
imp 7364 95
imp 5786 7365
imp 7366 95
imp 7356 7367
imp 7368 95
imp 2356 3059
= 2421 3376
imp 7371 95
all 7372
imp 7373 95
imp 7374 95
imp 2420 7375
imp 7376 95
imp 2362 7377
imp 7378 95
imp 7370 7379
imp 7380 95
imp 7381 7180
imp 5257 7382
imp 6602 7383
imp 7369 7384
imp 6808 7385
imp 5832 7386
imp 5780 7387
imp 5888 5781
* 3380 3372
+ 7390 0
= 7391 5664
imp 7392 95
imp 5897 7393
imp 7394 95
imp 7395 95
all 7396
imp 7397 95
imp 5893 7398
imp 7399 95
imp 7389 7400
imp 7401 95
imp 2356 3391
= 2421 3372
imp 7404 95
all 7405
imp 7406 95
imp 7407 95
imp 2420 7408
imp 7409 95
imp 2362 7410
imp 7411 95
imp 7403 7412
imp 7413 95
imp 7414 7221
imp 6660 7415
imp 5257 7416
imp 7402 7417
imp 6855 7418
imp 5939 7419
imp 5887 7420
all 7421
imp 5996 5888
* 3839 3380
+ 7424 0
= 7425 5743
imp 7426 95
imp 6005 7427
imp 7428 95
imp 7429 95
all 7430
imp 7431 95
imp 6001 7432
imp 7433 95
imp 7423 7434
imp 7435 95
imp 2356 3386
= 2421 3380
imp 7438 95
all 7439
imp 7440 95
imp 7441 95
imp 2420 7442
imp 7443 95
imp 2362 7444
imp 7445 95
imp 7437 7446
imp 7447 95
imp 7448 7268
imp 5358 7449
imp 7248 7450
imp 7436 7451
imp 6891 7452
imp 6047 7453
imp 5995 7454
all 7455
all 7456
imp 6105 3479
* 5752 2145
+ 7459 0
= 7460 5793
imp 7461 95
imp 6114 7462
imp 7463 95
imp 7464 95
all 7465
imp 7466 95
imp 6110 7467
imp 7468 95
imp 7458 7469
imp 7470 95
= 6145 5679
imp 7472 95
imp 6114 7473
imp 7474 95
imp 7475 95
all 7476
imp 7477 95
imp 6110 7478
imp 7479 95
imp 6143 7480
imp 7481 95
imp 5282 5436
imp 5282 5438
imp 5282 5440
imp 5282 5442
imp 7486 95
imp 7485 7487
imp 7488 95
imp 7489 95
imp 7484 7490
imp 7491 95
imp 7492 95
imp 7483 7493
imp 7494 95
imp 7495 95
imp 5434 7496
imp 7497 95
imp 7498 95
imp 6661 7499
imp 7500 95
imp 3051 7501
imp 5431 7502
imp 7287 7503
imp 7482 7504
imp 6928 7505
imp 7471 7506
imp 6104 7507
all 7508
all 7509
all 7510
imp 6240 5359
* 5664 2067
+ 7513 0
= 7514 5900
imp 7515 95
imp 6249 7516
imp 7517 95
imp 7518 95
all 7519
imp 7520 95
imp 6245 7521
imp 7522 95
imp 7512 7523
imp 7524 95
= 6280 5694
imp 7526 95
imp 6249 7527
imp 7528 95
imp 7529 95
all 7530
imp 7531 95
imp 6245 7532
imp 7533 95
imp 6278 7534
imp 7535 95
imp 5364 4073
imp 5364 4077
imp 5364 4081
imp 5364 4085
imp 7540 95
imp 7539 7541
imp 7542 95
imp 7543 95
imp 7538 7544
imp 7545 95
imp 7546 95
imp 7537 7547
imp 7548 95
imp 7549 95
imp 4071 7550
imp 7551 95
imp 7552 95
imp 5360 7553
imp 7554 95
imp 3051 7555
imp 3039 7556
imp 6702 7557
imp 7536 7558
imp 6974 7559
imp 7525 7560
imp 6239 7561
all 7562
all 7563
all 7564
all 7565
= 6384 6008
imp 7567 95
imp 6382 7568
imp 7569 95
imp 7570 95
all 7571
imp 7572 95
imp 6378 7573
imp 7574 95
imp 6374 7575
imp 7576 95
= 6413 5793
imp 7578 95
imp 6382 7579
imp 7580 95
imp 7581 95
all 7582
imp 7583 95
imp 6378 7584
imp 7585 95
imp 6411 7586
imp 7587 95
imp 7588 4104
imp 7037 7589
imp 7577 7590
imp 6372 7591
all 7592
all 7593
all 7594
all 7595
all 7596
= 2974 6117
imp 7598 95
imp 2972 7599
imp 7600 95
imp 7601 95
all 7602
imp 7603 95
imp 2968 7604
imp 7605 95
imp 2964 7606
imp 7607 95
= 3002 5900
imp 7609 95
imp 2972 7610
imp 7611 95
imp 7612 95
all 7613
imp 7614 95
imp 2968 7615
imp 7616 95
imp 3000 7617
imp 7618 95
imp 7619 4104
imp 7079 7620
imp 7608 7621
imp 6468 7622
all 7623
all 7624
all 7625
all 7626
all 7627
all 7628
= 2974 6252
imp 7630 95
imp 2972 7631
imp 7632 95
imp 7633 95
all 7634
imp 7635 95
imp 2968 7636
imp 7637 95
imp 2964 7638
imp 7639 95
imp 6491 7091
imp 7640 7641
imp 2963 7642
all 7643
all 7644
all 7645
all 7646
all 7647
all 7648
all 7649
spec 7650 3376 4454
spec 7629 2306 7651
spec 7597 466 7652
spec 7566 551 7653
spec 7511 3052 7654
spec 7457 8 7655
spec 7422 20 7656
spec 7388 2315 7657
mp 5742 7658 4454
mp 5675 7659 4454
mp 6794 7660 4454
mp 7355 7661 4454
mp 5651 7662 4454
mp 6602 7663 4454
mp 7341 7664 4454
mp 7153 7321 7665
mp 4772 7125 7666
= 1447 61
imp 4648 7668
= 1447 5229
imp 2121 7670
imp 2849 4737
imp 5232 7672
imp 2849 4740
imp 5232 7674
imp 2849 4742
imp 5232 7676
imp 2849 4744
imp 5232 7678
imp 7679 95
imp 7677 7680
imp 7681 95
imp 7682 95
imp 7675 7683
imp 7684 95
imp 7685 95
imp 7673 7686
imp 7687 95
imp 7688 95
imp 7671 7689
imp 7690 95
imp 7691 95
imp 7669 7692
imp 7693 95
imp 2653 5280
imp 7130 4821
imp 5282 7696
imp 7130 4822
imp 5282 7698
imp 7130 4823
imp 5282 7700
imp 7130 4824
imp 5282 7702
imp 7703 95
imp 7701 7704
imp 7705 95
imp 7706 95
imp 7699 7707
imp 7708 95
imp 7709 95
imp 7697 7710
imp 7711 95
imp 7712 95
imp 7695 7713
imp 7714 95
imp 7715 95
imp 6661 7716
imp 7717 95
imp 7718 4833
imp 5651 7719
imp 5276 7720
imp 1638 7721
imp 2356 2860
= 2765 603
imp 7724 95
all 7725
imp 7726 95
imp 7727 95
imp 2764 7728
imp 7729 95
imp 2362 7730
imp 7731 95
imp 7723 7732
imp 7733 95
imp 4595 5362
imp 6578 5365
imp 5364 7736
imp 6578 5368
imp 5364 7738
imp 6578 5371
imp 5364 7740
imp 6578 5374
imp 5364 7742
imp 7743 95
imp 7741 7744
imp 7745 95
imp 7746 95
imp 7739 7747
imp 7748 95
imp 7749 95
imp 7737 7750
imp 7751 95
imp 7752 95
imp 7735 7753
imp 7754 95
imp 7755 95
imp 5360 7756
imp 7757 95
imp 7758 5400
imp 7734 7759
imp 5345 7760
imp 1638 7761
all 7762
imp 2356 2855
= 2765 1026
imp 7765 95
all 7766
imp 7767 95
imp 7768 95
imp 2764 7769
imp 7770 95
imp 2362 7771
imp 7772 95
imp 7764 7773
imp 7774 95
imp 5233 4072
imp 5435 7776
imp 5233 4076
imp 5435 7778
imp 5233 4080
imp 5435 7780
imp 5233 4084
imp 5435 7782
imp 7783 95
imp 7781 7784
imp 7785 95
imp 7786 95
imp 7779 7787
imp 7788 95
imp 7789 95
imp 7777 7790
imp 7791 95
imp 7792 95
imp 6575 7793
imp 7794 95
imp 7795 95
imp 5433 7796
imp 7797 95
imp 7798 5467
imp 7775 7799
imp 5418 7800
imp 1638 7801
all 7802
all 7803
spec 5519 276 5630
spec 7804 133 7805
spec 7763 0 7806
spec 7722 1447 7807
mp 1638 7808 5636
mp 5258 7809 4454
mp 4712 7810 4454
= 1447 2145
imp 2356 7812
+ 3698 0
= 7814 445
imp 7815 95
all 7816
imp 7817 95
+ 2367 2145
= 7819 2067
imp 7820 95
all 7821
imp 7822 95
imp 7823 95
imp 7818 7824
imp 7825 95
imp 2362 7826
imp 7827 95
imp 7813 7828
imp 7829 95
imp 5652 5359
* 3376 2067
+ 7832 0
= 7833 3380
imp 7834 95
imp 5661 7835
imp 7836 95
imp 7837 95
all 7838
imp 7839 95
imp 5657 7840
imp 7841 95
imp 7831 7842
imp 7843 95
imp 5781 5432
* 3372 2315
+ 7846 0
= 7847 3839
imp 7848 95
imp 5790 7849
imp 7850 95
imp 7851 95
all 7852
imp 7853 95
imp 5786 7854
imp 7855 95
imp 7845 7856
imp 7857 95
imp 2356 3074
= 2421 2315
imp 7860 95
all 7861
imp 7862 95
imp 7863 95
imp 2420 7864
imp 7865 95
imp 2362 7866
imp 7867 95
imp 7859 7868
imp 7869 95
imp 7870 7718
imp 5651 7871
imp 5276 7872
imp 7858 7873
imp 6822 7874
imp 5804 7875
imp 5780 7876
imp 5888 4754
* 3380 3052
+ 7879 0
= 7880 5752
imp 7881 95
imp 5897 7882
imp 7883 95
imp 7884 95
all 7885
imp 7886 95
imp 5893 7887
imp 7888 95
imp 7878 7889
imp 7890 95
imp 2356 3069
= 2421 3052
imp 7893 95
all 7894
imp 7895 95
imp 7896 95
imp 2420 7897
imp 7898 95
imp 2362 7899
imp 7900 95
imp 7892 7901
imp 7902 95
imp 7903 7758
imp 7734 7904
imp 5345 7905
imp 7891 7906
imp 6869 7907
imp 5911 7908
imp 5887 7909
all 7910
imp 5996 4802
* 3839 2306
+ 7913 0
= 7914 5664
imp 7915 95
imp 6005 7916
imp 7917 95
imp 7918 95
all 7919
imp 7920 95
imp 6001 7921
imp 7922 95
imp 7912 7923
imp 7924 95
imp 2356 3064
= 2421 2306
imp 7927 95
all 7928
imp 7929 95
imp 7930 95
imp 2420 7931
imp 7932 95
imp 2362 7933
imp 7934 95
imp 7926 7935
imp 7936 95
imp 7937 7798
imp 7775 7938
imp 5418 7939
imp 7925 7940
imp 6905 7941
imp 6019 7942
imp 5995 7943
all 7944
all 7945
imp 6105 4648
* 5752 1447
+ 7948 0
= 7949 5694
imp 7950 95
imp 6114 7951
imp 7952 95
imp 7953 95
all 7954
imp 7955 95
imp 6110 7956
imp 7957 95
imp 7947 7958
imp 7959 95
= 6145 5743
imp 7961 95
imp 6114 7962
imp 7963 95
imp 7964 95
all 7965
imp 7966 95
imp 6110 7967
imp 7968 95
imp 6143 7969
imp 7970 95
imp 4648 4070
imp 5232 4072
imp 5489 7973
imp 5232 4076
imp 5489 7975
imp 5232 4080
imp 5489 7977
imp 5232 4084
imp 5489 7979
imp 7980 95
imp 7978 7981
imp 7982 95
imp 7983 95
imp 7976 7984
imp 7985 95
imp 7986 95
imp 7974 7987
imp 7988 95
imp 7989 95
imp 7972 7990
imp 7991 95
imp 7992 95
imp 5487 7993
imp 7994 95
imp 3051 7995
imp 6660 7996
imp 5486 7997
imp 7971 7998
imp 7960 7999
imp 6128 8000
imp 6104 8001
all 8002
all 8003
all 8004
= 6266 5793
imp 8006 95
imp 6249 8007
imp 8008 95
imp 8009 95
all 8010
imp 8011 95
imp 6245 8012
imp 8013 95
imp 6264 8014
imp 8015 95
= 6280 5679
imp 8017 95
imp 6249 8018
imp 8019 95
imp 8020 95
all 8021
imp 8022 95
imp 6245 8023
imp 8024 95
imp 6278 8025
imp 8026 95
imp 8027 6328
imp 8016 8028
imp 6263 8029
imp 6239 8030
all 8031
all 8032
all 8033
all 8034
= 6399 5900
imp 8036 95
imp 6382 8037
imp 8038 95
imp 8039 95
all 8040
imp 8041 95
imp 6378 8042
imp 8043 95
imp 6397 8044
imp 8045 95
= 6413 5694
imp 8047 95
imp 6382 8048
imp 8049 95
imp 8050 95
all 8051
imp 8052 95
imp 6378 8053
imp 8054 95
imp 6411 8055
imp 8056 95
imp 8057 4104
imp 8046 8058
imp 6396 8059
imp 6372 8060
all 8061
all 8062
all 8063
all 8064
all 8065
= 2988 6008
imp 8067 95
imp 2972 8068
imp 8069 95
imp 8070 95
all 8071
imp 8072 95
imp 2968 8073
imp 8074 95
imp 2986 8075
imp 8076 95
= 3002 5793
imp 8078 95
imp 2972 8079
imp 8080 95
imp 8081 95
all 8082
imp 8083 95
imp 2968 8084
imp 8085 95
imp 3000 8086
imp 8087 95
imp 8088 4104
imp 8077 8089
imp 6480 8090
imp 6468 8091
all 8092
all 8093
all 8094
all 8095
all 8096
all 8097
= 2988 6117
imp 8099 95
imp 2972 8100
imp 8101 95
imp 8102 95
all 8103
imp 8104 95
imp 2968 8105
imp 8106 95
imp 2986 8107
imp 8108 95
imp 8109 7620
imp 6524 8110
imp 2963 8111
all 8112
all 8113
all 8114
all 8115
all 8116
all 8117
all 8118
spec 8119 3376 4454
spec 8098 2306 8120
spec 8066 1026 8121
spec 8035 276 8122
spec 8005 2145 8123
spec 7946 133 8124
spec 7911 0 8125
spec 7877 1447 8126
mp 5742 8127 4454
mp 5705 8128 4454
mp 6780 8129 4454
imp 197 5432
* 8 2315
+ 8132 0
= 8133 3839
imp 8134 95
imp 270 8135
imp 8136 95
imp 8137 95
all 8138
imp 8139 95
imp 264 8140
imp 8141 95
imp 8131 8142
imp 8143 95
s 2306
+ 8145 0
= 8146 5717
imp 8147 95
all 8148
imp 8149 95
+ 5722 2306
= 20 8151
imp 8152 95
all 8153
imp 8154 95
imp 8155 95
imp 8150 8156
imp 8157 95
imp 8158 95
imp 5712 8159
imp 8160 95
imp 8161 95
imp 461 8162
imp 8163 95
imp 8164 95
all 8165
imp 8166 95
imp 8167 95
all 8168
imp 8169 95
s 3376
+ 8171 0
= 8172 5755
imp 8173 95
all 8174
imp 8175 95
+ 5760 3376
= 20 8177
imp 8178 95
all 8179
imp 8180 95
imp 8181 95
imp 8176 8182
imp 8183 95
imp 8184 95
imp 5750 8185
imp 8186 95
imp 8187 95
imp 461 8188
imp 8189 95
imp 8190 95
all 8191
imp 8192 95
imp 8193 95
all 8194
imp 8195 95
= 298 5755
imp 8197 95
all 8198
imp 8199 95
+ 5760 118
= 20 8201
imp 8202 95
all 8203
imp 8204 95
imp 8205 95
imp 8200 8206
imp 8207 95
imp 8208 95
imp 5750 8209
imp 8210 95
imp 8211 95
imp 461 8212
imp 8213 95
imp 8214 95
all 8215
imp 8216 95
imp 8217 95
all 8218
imp 8219 95
= 2315 0
imp 8220 8221
imp 8196 8222
= 275 5862
imp 8224 95
all 8225
imp 8226 95
+ 5867 133
= 20 8228
imp 8229 95
all 8230
imp 8231 95
imp 8232 95
imp 8227 8233
imp 8234 95
imp 8235 95
imp 5858 8236
imp 8237 95
imp 8238 95
imp 461 8239
imp 8240 95
imp 8241 95
all 8242
imp 8243 95
imp 8244 95
all 8245
imp 8246 95
= 298 5862
imp 8248 95
all 8249
imp 8250 95
+ 5867 118
= 20 8252
imp 8253 95
all 8254
imp 8255 95
imp 8256 95
imp 8251 8257
imp 8258 95
imp 8259 95
imp 5858 8260
imp 8261 95
imp 8262 95
imp 461 8263
imp 8264 95
imp 8265 95
all 8266
imp 8267 95
imp 8268 95
all 8269
imp 8270 95
imp 8271 110
imp 8247 8272
all 8273
imp 602 2087
all 8275
all 8276
imp 8277 674
imp 8278 95
imp 8279 95
imp 461 8280
imp 8281 95
imp 8282 95
all 8283
imp 8284 95
imp 8285 95
all 8286
imp 8287 95
imp 8277 638
imp 8289 95
imp 8290 95
imp 461 8291
imp 8292 95
imp 8293 95
all 8294
imp 8295 95
imp 8296 95
all 8297
imp 8298 95
imp 8299 110
imp 8288 8300
all 8301
all 8302
spec 690 445 4454
spec 8303 3376 8304
spec 8274 2067 8305
spec 8223 2306 8306
mp 8170 8307 4454
mp 5742 8308 4454
subst 8144 2067 2306 8309 4454
mp 7844 8130 8310
mp 5258 8311 4454
mp 4712 8312 4454
mp 7830 8313 4454
mp 7694 7811 8314
mp 4753 7667 8315
mp 4735 4454 8316
intro 8317
gen 8318
mp 4714 4730 8319
intro 8320
dne 8321
mp 4734 4454 8322
intro 8323
gen 8324
mp 4714 4730 8325
intro 8326
dne 8327
mp 4733 4454 8328
intro 8329
gen 8330
mp 4714 4730 8331
intro 8332
dne 8333
mp 4732 4454 8334
intro 8335
gen 8336
mp 4714 4730 8337
intro 8338
dne 8339
mp 4731 4454 8340
intro 8341
gen 8342
mp 4714 4730 8343
intro 8344
dne 8345
mp 4700 4454 8346
intro 8347
gen 8348
mp 4698 4699 8349
intro 8350
dne 8351
mp 4674 4454 8352
intro 8353
gen 8354
mp 4672 4673 8355
intro 8356
dne 8357
mp 4647 4454 8358
intro 8359
gen 8360
mp 4645 4646 8361
intro 8362
dne 8363
mp 4621 4454 8364
intro 8365
gen 8366
mp 4619 4620 8367
intro 8368
dne 8369
mp 4594 4454 8370
intro 8371
gen 8372
mp 4577 4593 8373
intro 8374
dne 8375
intro 8376
intro 8377
intro 8378
intro 8379
intro 8380
intro 8381
gen 8382
gen 8383
gen 8384
gen 8385
gen 8386
gen 8387
gen 8388
mp 2517 4562 8389
intro 8390
intro 8391
intro 8392
intro 8393
gen 8394
gen 8395
gen 8396
gen 8397
gen 8398
gen 8399
gen 8400
mp 4319 4454 8401
= 57 57
= 2974 2315
imp 8404 95
imp 2972 8405
imp 8406 95
imp 8407 95
all 8408
imp 8409 95
imp 2968 8410
imp 8411 95
imp 2964 8412
imp 8413 95
imp 3130 4275
imp 8414 8415
imp 2963 8416
all 8417
all 8418
all 8419
all 8420
all 8421
all 8422
all 8423
all 8424
imp 4263 4117
imp 2985 8426
imp 2963 8427
all 8428
all 8429
all 8430
all 8431
all 8432
all 8433
all 8434
all 8435
imp 8436 320
imp 8425 8437
imp 8403 8438
imp 4252 4287
imp 2963 8440
all 8441
all 8442
all 8443
all 8444
all 8445
all 8446
all 8447
all 8448
imp 3360 4117
imp 8414 8450
imp 2963 8451
all 8452
all 8453
all 8454
all 8455
all 8456
all 8457
all 8458
all 8459
imp 8460 110
imp 8449 8461
imp 8403 8462
all 8463
imp 3349 4320
imp 2963 8465
all 8466
all 8467
all 8468
all 8469
all 8470
all 8471
all 8472
all 8473
imp 3821 4117
imp 3119 8475
imp 2963 8476
all 8477
all 8478
all 8479
all 8480
all 8481
all 8482
all 8483
all 8484
imp 8485 110
imp 8474 8486
imp 8403 8487
all 8488
all 8489
imp 8403 4343
all 8491
all 8492
all 8493
imp 4082 3079
imp 8495 95
imp 8496 95
imp 4078 8497
imp 8498 95
imp 8499 95
imp 4074 8500
imp 8501 95
imp 8502 95
imp 4071 8503
imp 8504 95
imp 8505 95
imp 4068 8506
imp 8507 95
imp 3051 8508
imp 3039 8509
imp 3026 8510
imp 3013 8511
imp 2999 8512
imp 2985 8513
imp 2963 8514
all 8515
all 8516
all 8517
all 8518
all 8519
all 8520
all 8521
all 8522
imp 3141 8511
imp 3130 8524
imp 3119 8525
imp 2963 8526
all 8527
all 8528
all 8529
all 8530
all 8531
all 8532
all 8533
all 8534
imp 8535 110
imp 8523 8536
imp 8403 8537
all 8538
all 8539
all 8540
all 8541
= 57 276
imp 4078 3082
imp 8544 95
imp 8545 95
imp 4074 8546
imp 8547 95
imp 8548 95
imp 3058 8549
imp 8550 95
imp 8551 95
imp 4068 8552
imp 8553 95
imp 3051 8554
imp 3039 8555
imp 3026 8556
imp 3013 8557
imp 2999 8558
imp 2985 8559
imp 2963 8560
all 8561
all 8562
all 8563
all 8564
all 8565
all 8566
all 8567
all 8568
imp 3141 8557
imp 3130 8570
imp 3119 8571
imp 2963 8572
all 8573
all 8574
all 8575
all 8576
all 8577
all 8578
all 8579
all 8580
imp 8581 110
imp 8569 8582
imp 8543 8583
all 8584
all 8585
all 8586
all 8587
all 8588
imp 4074 3085
imp 8590 95
imp 8591 95
imp 3058 8592
imp 8593 95
imp 8594 95
imp 3055 8595
imp 8596 95
imp 3051 8597
imp 3039 8598
imp 3026 8599
imp 3013 8600
imp 2999 8601
imp 2985 8602
imp 2963 8603
all 8604
all 8605
all 8606
all 8607
all 8608
all 8609
all 8610
all 8611
imp 3141 8600
imp 3130 8613
imp 3119 8614
imp 2963 8615
all 8616
all 8617
all 8618
all 8619
all 8620
all 8621
all 8622
all 8623
imp 8624 110
imp 8612 8625
imp 2938 8626
all 8627
all 8628
all 8629
all 8630
all 8631
all 8632
spec 3163 1 4454
spec 8633 57 8634
spec 8589 57 8635
spec 8542 1 8636
spec 8494 118 8637
spec 8490 20 8638
spec 8464 8 8639
spec 8439 0 8640
refl 57
law 8642
mp 8403 8641 8643
mp 4330 8644 4454
mp 4341 8645 4454
intro 8646
intro 8647
gen 8648
gen 8649
gen 8650
gen 8651
mp 4347 4454 8652
spec 2615 0 4454
= 314 551
imp 8655 95
imp 312 8656
imp 8657 95
imp 8658 95
all 8659
imp 8660 95
imp 768 8661
imp 8662 95
imp 6605 8663
imp 8664 95
imp 8665 95
all 8666
= 226 603
imp 8668 95
imp 225 8669
imp 8670 95
imp 8671 95
all 8672
imp 8673 95
imp 695 8674
imp 8675 95
imp 1235 8676
imp 8677 95
imp 8678 95
all 8679
imp 8680 95
spec 1243 276 4454
spec 8681 20 8682
imp 2432 95
all 8684
spec 1281 0 4454
spec 1280 445 8686
imp 197 2677
imp 514 8688
imp 514 231
imp 514 8690
imp 8691 95
imp 8689 8692
imp 514 2677
imp 197 8694
imp 8693 95
imp 8696 95
imp 8695 8697
imp 197 231
imp 197 8699
imp 8698 95
imp 8701 95
imp 8700 8702
= 20 61
imp 232 8704
imp 2542 8700
imp 2542 8706
imp 2542 8695
imp 2542 8708
imp 2542 8689
imp 2542 8710
imp 2542 8691
imp 2542 8712
imp 8713 95
imp 8711 8714
imp 8715 95
imp 8716 95
imp 8709 8717
imp 8718 95
imp 8719 95
imp 8707 8720
imp 8721 95
imp 8722 95
imp 8705 8723
imp 8724 95
imp 8725 95
imp 8705 8726
imp 8727 95
= 8 20
imp 2356 8729
= 2765 118
imp 8731 95
all 8732
imp 8733 95
imp 8734 95
imp 2764 8735
imp 8736 95
imp 2362 8737
imp 8738 95
imp 8730 8739
imp 8740 95
imp 231 4067
imp 231 95
imp 232 1235
imp 8743 8744
imp 8743 8745
imp 232 4075
imp 8743 8747
imp 8743 8748
imp 2695 4079
imp 8743 8750
imp 8743 8751
imp 2695 4083
imp 8743 8753
imp 8743 8754
imp 8755 95
imp 8752 8756
imp 8757 95
imp 8758 95
imp 8749 8759
imp 8760 95
imp 8761 95
imp 8746 8762
imp 8763 95
imp 8764 95
imp 8742 8765
imp 8766 95
imp 8767 95
imp 8742 8768
imp 8769 95
imp 8753 95
imp 8750 8771
imp 8772 95
imp 8773 95
imp 8747 8774
imp 8775 95
imp 8776 95
imp 8744 8777
imp 8778 95
imp 8770 8779
imp 8741 8780
imp 8741 8781
imp 1638 8782
= 20 118
imp 2356 8784
= 2748 133
imp 8786 95
all 8787
imp 8788 95
imp 8789 95
imp 2747 8790
imp 8791 95
imp 2362 8792
imp 8793 95
imp 8785 8794
imp 8795 95
imp 1445 4067
imp 2784 5490
imp 2784 5492
imp 2784 5494
imp 2784 5496
imp 8801 95
imp 8800 8802
imp 8803 95
imp 8804 95
imp 8799 8805
imp 8806 95
imp 8807 95
imp 8798 8808
imp 8809 95
imp 8810 95
imp 5488 8811
imp 8812 95
imp 8813 95
imp 8797 8814
imp 8815 95
imp 8816 5467
imp 2776 8817
imp 8796 8818
imp 1638 8819
all 8820
imp 2783 4073
imp 2783 4077
imp 2783 4081
imp 2783 4085
imp 8825 95
imp 8824 8826
imp 8827 95
imp 8828 95
imp 8823 8829
imp 8830 95
imp 8831 95
imp 8822 8832
imp 8833 95
imp 8834 95
imp 4071 8835
imp 8836 95
imp 8837 95
imp 5520 8838
imp 8839 95
imp 8840 5467
imp 3039 8841
imp 2759 8842
imp 1638 8843
all 8844
all 8845
imp 2849 5490
imp 2849 5492
imp 2849 5494
imp 2849 5496
imp 8850 95
imp 8849 8851
imp 8852 95
imp 8853 95
imp 8848 8854
imp 8855 95
imp 8856 95
imp 8847 8857
imp 8858 95
imp 8859 95
imp 5488 8860
imp 8861 95
imp 8862 95
imp 4068 8863
imp 8864 95
imp 8865 5467
imp 2776 8866
imp 3026 8867
imp 1638 8868
all 8869
all 8870
all 8871
spec 5547 8 5629
spec 8872 8 8873
spec 8846 0 8874
spec 8821 0 8875
spec 8783 20 8876
mp 1638 8877 5636
mp 2432 8878 4454
mp 2432 8879 4454
imp 2122 1445
= 10 466
imp 8882 95
all 8883
imp 8884 95
+ 1978 0
= 8886 551
imp 8887 95
imp 8885 8888
imp 8889 95
imp 8890 95
all 8891
imp 8892 95
imp 1425 8893
imp 8894 95
imp 8881 8895
imp 8896 95
* 276 20
+ 8898 0
= 8899 603
imp 8900 95
imp 8885 8901
imp 8902 95
imp 8903 95
all 8904
imp 8905 95
imp 1425 8906
imp 8907 95
imp 2693 8908
imp 8909 95
= 175 1447
imp 8911 95
all 8912
imp 8913 95
imp 8914 2087
all 8915
all 8916
* 2091 8
s 8918
= 5329 8919
imp 8920 95
all 8921
imp 8922 95
* 0 8919
+ 8924 551
= 20 8925
imp 8926 95
all 8927
imp 8928 95
imp 8929 95
imp 8923 8930
imp 8931 95
imp 8932 95
imp 8917 8933
imp 8934 95
imp 8935 95
imp 461 8936
imp 8937 95
imp 8938 95
all 8939
imp 8940 95
imp 8941 95
all 8942
imp 8943 95
* 466 118
+ 8945 0
= 8946 1026
imp 8947 95
imp 2131 8948
imp 8949 95
imp 8950 95
all 8951
imp 8952 95
imp 2127 8953
imp 8954 95
imp 4864 8955
imp 8956 95
= 2133 603
imp 8958 95
imp 2131 8959
imp 8960 95
imp 8961 95
all 8962
imp 8963 95
imp 2127 8964
imp 8965 95
imp 2123 8966
imp 8967 95
imp 2356 3269
= 2421 276
imp 8970 95
all 8971
imp 8972 95
imp 8973 95
imp 2420 8974
imp 8975 95
imp 2362 8976
imp 8977 95
imp 8969 8978
imp 8979 95
imp 8980 8770
imp 8741 8981
imp 8741 8982
imp 8968 8983
imp 8957 8984
imp 8957 8985
imp 2470 8986
= 2974 1026
imp 8988 95
imp 2972 8989
imp 8990 95
imp 8991 95
all 8992
imp 8993 95
imp 2968 8994
imp 8995 95
imp 2964 8996
imp 8997 95
imp 4712 8816
imp 2776 8999
imp 8796 9000
imp 8998 9001
imp 3013 9002
imp 3013 9003
imp 2963 9004
all 9005
+ 2093 0
= 9007 3748
imp 9008 95
all 9009
imp 9010 95
+ 3753 1447
= 20 9012
imp 9013 95
all 9014
imp 9015 95
imp 9016 95
imp 9011 9017
imp 9018 95
imp 9019 95
imp 3746 9020
imp 9021 95
imp 9022 95
imp 461 9023
imp 9024 95
imp 9025 95
all 9026
imp 9027 95
imp 9028 95
all 9029
imp 9030 95
imp 4595 2122
* 603 276
+ 9033 0
= 9034 2145
imp 9035 95
imp 4604 9036
imp 9037 95
imp 9038 95
all 9039
imp 9040 95
imp 4600 9041
imp 9042 95
imp 9032 9043
imp 9044 95
imp 4595 2653
* 603 551
+ 9047 0
= 9048 1447
imp 9049 95
imp 4604 9050
imp 9051 95
imp 9052 95
all 9053
imp 9054 95
imp 4600 9055
imp 9056 95
imp 9046 9057
imp 9058 95
imp 6834 8840
imp 3039 9060
imp 2759 9061
imp 9059 9062
imp 9045 9063
imp 9045 9064
imp 9031 9065
all 9066
all 9067
= 175 3052
imp 9069 95
all 9070
imp 9071 95
imp 9072 2087
all 9073
all 9074
s 2067
* 9076 8
s 9077
= 7814 9078
imp 9079 95
all 9080
imp 9081 95
* 0 9078
+ 9083 2145
= 20 9084
imp 9085 95
all 9086
imp 9087 95
imp 9088 95
imp 9082 9089
imp 9090 95
imp 9091 95
imp 9075 9092
imp 9093 95
imp 9094 95
imp 461 9095
imp 9096 95
imp 9097 95
all 9098
imp 9099 95
imp 9100 95
all 9101
imp 9102 95
imp 2741 2121
* 1026 466
+ 9105 0
= 9106 2067
imp 9107 95
imp 4630 9108
imp 9109 95
imp 9110 95
all 9111
imp 9112 95
imp 4626 9113
imp 9114 95
imp 9104 9115
imp 9116 95
* 1026 133
+ 9118 0
= 9119 2145
imp 9120 95
imp 4630 9121
imp 9122 95
imp 9123 95
all 9124
imp 9125 95
imp 4626 9126
imp 9127 95
imp 5005 9128
imp 9129 95
imp 2356 3249
= 2765 466
imp 9132 95
all 9133
imp 9134 95
imp 9135 95
imp 2764 9136
imp 9137 95
imp 2362 9138
imp 9139 95
imp 9131 9140
imp 9141 95
imp 2121 4070
imp 2849 4072
imp 2849 9144
imp 2849 4076
imp 2849 9146
imp 2849 4080
imp 2849 9148
imp 2849 4084
imp 2849 9150
imp 9151 95
imp 9149 9152
imp 9153 95
imp 9154 95
imp 9147 9155
imp 9156 95
imp 9157 95
imp 9145 9158
imp 9159 95
imp 9160 95
imp 9143 9161
imp 9162 95
imp 9163 95
imp 4068 9164
imp 9165 95
imp 3051 9166
imp 9142 9167
imp 3026 9168
imp 9130 9169
imp 9117 9170
imp 9117 9171
imp 9103 9172
all 9173
all 9174
all 9175
= 175 2306
imp 9177 95
all 9178
imp 9179 95
imp 9180 2087
all 9181
all 9182
+ 9076 0
* 3690 8
s 9185
= 9184 9186
imp 9187 95
all 9188
imp 9189 95
* 0 9186
+ 9191 2067
= 20 9192
imp 9193 95
all 9194
imp 9195 95
imp 9196 95
imp 9190 9197
imp 9198 95
imp 9199 95
imp 9183 9200
imp 9201 95
imp 9202 95
imp 461 9203
imp 9204 95
imp 9205 95
all 9206
imp 9207 95
imp 9208 95
all 9209
imp 9210 95
imp 4648 2653
* 1447 551
+ 9213 0
= 9214 2315
imp 9215 95
imp 4657 9216
imp 9217 95
imp 9218 95
all 9219
imp 9220 95
imp 4653 9221
imp 9222 95
imp 9212 9223
imp 9224 95
imp 4648 2122
* 1447 276
+ 9227 0
= 9228 2315
imp 9229 95
imp 4657 9230
imp 9231 95
imp 9232 95
all 9233
imp 9234 95
imp 4653 9235
imp 9236 95
imp 9226 9237
imp 9238 95
imp 4648 1445
* 1447 133
+ 9241 0
= 9242 2067
imp 9243 95
imp 4657 9244
imp 9245 95
imp 9246 95
all 9247
imp 9248 95
imp 4653 9249
imp 9250 95
imp 9240 9251
imp 9252 95
= 20 466
imp 2356 9254
= 2748 551
imp 9256 95
all 9257
imp 9258 95
imp 9259 95
imp 2747 9260
imp 9261 95
imp 2362 9262
imp 9263 95
imp 9255 9264
imp 9265 95
imp 2653 4067
imp 7130 4073
imp 7130 4077
imp 7130 4081
imp 7130 4085
imp 9271 95
imp 9270 9272
imp 9273 95
imp 9274 95
imp 9269 9275
imp 9276 95
imp 9277 95
imp 9268 9278
imp 9279 95
imp 9280 95
imp 4071 9281
imp 9282 95
imp 9283 95
imp 9267 9284
imp 9285 95
imp 3051 9286
imp 3039 9287
imp 9266 9288
imp 9253 9289
imp 9239 9290
imp 9225 9291
imp 9211 9292
all 9293
all 9294
all 9295
all 9296
= 175 3376
imp 9298 95
all 9299
imp 9300 95
imp 9301 2087
all 9302
all 9303
+ 3690 0
* 7324 8
s 9306
= 9305 9307
imp 9308 95
all 9309
imp 9310 95
* 0 9307
+ 9312 2315
= 20 9313
imp 9314 95
all 9315
imp 9316 95
imp 9317 95
imp 9311 9318
imp 9319 95
imp 9320 95
imp 9304 9321
imp 9322 95
imp 9323 95
imp 461 9324
imp 9325 95
imp 9326 95
all 9327
imp 9328 95
imp 9329 95
all 9330
imp 9331 95
imp 3479 2121
* 2145 466
+ 9334 0
= 9335 3052
imp 9336 95
imp 4683 9337
imp 9338 95
imp 9339 95
all 9340
imp 9341 95
imp 4679 9342
imp 9343 95
imp 9333 9344
imp 9345 95
imp 3479 2122
* 2145 276
+ 9348 0
= 9349 3052
imp 9350 95
imp 4683 9351
imp 9352 95
imp 9353 95
all 9354
imp 9355 95
imp 4679 9356
imp 9357 95
imp 9347 9358
imp 9359 95
imp 3479 1445
* 2145 133
+ 9362 0
= 9363 2315
imp 9364 95
imp 4683 9365
imp 9366 95
imp 9367 95
all 9368
imp 9369 95
imp 4679 9370
imp 9371 95
imp 9361 9372
imp 9373 95
imp 9374 4104
imp 9360 9375
imp 9346 9376
imp 9332 9377
all 9378
all 9379
all 9380
all 9381
all 9382
= 175 3372
imp 9384 95
all 9385
imp 9386 95
imp 9387 2087
all 9388
all 9389
* 8145 8
s 9391
= 2939 9392
imp 9393 95
all 9394
imp 9395 95
* 0 9392
+ 9397 1026
= 20 9398
imp 9399 95
all 9400
imp 9401 95
imp 9402 95
imp 9396 9403
imp 9404 95
imp 9405 95
imp 9390 9406
imp 9407 95
imp 9408 95
imp 461 9409
imp 9410 95
imp 9411 95
all 9412
imp 9413 95
imp 9414 95
all 9415
imp 9416 95
imp 3832 4104
imp 3821 9418
imp 3349 9419
imp 9417 9420
all 9421
all 9422
all 9423
all 9424
all 9425
all 9426
= 2988 3376
imp 9428 95
imp 2972 9429
imp 9430 95
imp 9431 95
all 9432
imp 9433 95
imp 2968 9434
imp 9435 95
imp 2986 9436
imp 9437 95
= 3002 2306
imp 9439 95
imp 2972 9440
imp 9441 95
imp 9442 95
all 9443
imp 9444 95
imp 2968 9445
imp 9446 95
imp 3000 9447
imp 9448 95
imp 9449 4104
imp 9438 9450
imp 3810 9451
imp 2963 9452
all 9453
all 9454
all 9455
all 9456
all 9457
all 9458
all 9459
spec 9460 276 4454
spec 9427 133 9461
spec 9383 8 9462
spec 9297 8 9463
spec 9176 118 9464
spec 9068 0 9465
spec 9006 0 9466
spec 8987 20 9467
mp 8944 9468 4454
mp 8910 9469 4454
mp 8910 9470 4454
mp 8897 9471 4454
mp 2432 9472 4454
mp 2432 9473 4454
mp 8796 9474 4454
mp 8728 8880 9475
mp 8701 4454 4454
intro 9477
intro 9478
mp 8703 9476 9479
intro 9480
dne 9481
mp 8696 4454 4454
intro 9483
intro 9484
mp 8698 9482 9485
intro 9486
dne 9487
mp 8691 4454 4454
intro 9489
intro 9490
mp 8693 9488 9491
intro 9492
dne 9493
mp 514 9494 4454
mp 514 9495 4454
intro 9496
spec 220 0 4454
spec 219 57 9498
spec 718 0 4454
spec 717 57 9500
mp 2429 4454 4454
intro 9502
intro 9503
mp 2431 4454 9504
intro 9505
dne 9506
mp 2362 9507 5144
mp 2420 4454 4454
intro 9509
intro 9510
mp 2427 9508 9511
intro 9512
dne 9513
mp 2420 9501 9514
mp 1810 9499 9515
imp 2637 95
imp 9517 264
imp 103 9518
spec 216 1 4454
spec 9519 0 9520
spec 103 0 4454
mp 103 9521 9522
subst 197 1 0 4454 5636
mp 197 4454 9524
intro 9525
mp 9517 9523 9526
mp 264 9516 9527
mp 514 9497 9528
mp 231 4454 9529
intro 9530
mp 8700 4454 4454
intro 9532
intro 9533
mp 8703 9476 9534
intro 9535
dne 9536
mp 197 9537 4454
mp 197 9538 4454
mp 231 4454 9539
intro 9540
mp 198 9531 9541
intro 9542
dne 9543
mp 231 4454 9544
intro 9545
gen 9546
mp 8685 8687 9547
intro 9548
dne 9549
mp 232 4454 9550
intro 9551
gen 9552
mp 8667 8683 9553
intro 9554
dne 9555
intro 9556
intro 9557
intro 9558
gen 9559
gen 9560
gen 9561
gen 9562
mp 2614 8654 9563
intro 9564
gen 9565
gen 9566
mp 4372 4454 9567
imp 8403 1264
imp 4128 9569
imp 8403 2415
imp 4382 9571
all 9572
imp 4082 3209
imp 9574 95
imp 9575 95
imp 4078 9576
imp 9577 95
imp 9578 95
imp 4074 9579
imp 9580 95
imp 9581 95
imp 4071 9582
imp 9583 95
imp 9584 95
imp 4068 9585
imp 9586 95
imp 3051 9587
imp 3039 9588
imp 3026 9589
imp 3141 9590
imp 3186 9591
imp 3175 9592
imp 2963 9593
all 9594
all 9595
all 9596
all 9597
all 9598
all 9599
all 9600
all 9601
imp 9602 9571
all 9603
all 9604
imp 4078 3212
imp 9606 95
imp 9607 95
imp 4074 9608
imp 9609 95
imp 9610 95
imp 3192 9611
imp 9612 95
imp 9613 95
imp 4068 9614
imp 9615 95
imp 3051 9616
imp 3039 9617
imp 3026 9618
imp 3141 9619
imp 3186 9620
imp 3175 9621
imp 2963 9622
all 9623
all 9624
all 9625
all 9626
all 9627
all 9628
all 9629
all 9630
imp 9631 3239
all 9632
all 9633
all 9634
imp 4074 3215
imp 9636 95
imp 9637 95
imp 3192 9638
imp 9639 95
imp 9640 95
imp 3189 9641
imp 9642 95
imp 3051 9643
imp 3039 9644
imp 3026 9645
imp 3141 9646
imp 3186 9647
imp 3175 9648
imp 2963 9649
all 9650
all 9651
all 9652
all 9653
all 9654
all 9655
all 9656
all 9657
imp 9658 3239
all 9659
all 9660
all 9661
all 9662
spec 3245 1 4454
spec 9663 57 9664
spec 9635 57 9665
spec 9605 1 9666
spec 9573 8 9667
spec 9570 0 9668
mp 4382 9669 4454
mp 8403 9670 8643
intro 9671
gen 9672
gen 9673
mp 4385 4454 9674
= 134 20
imp 9676 95
all 9677
imp 9678 95
imp 9679 95
imp 5161 95
imp 9681 312
spec 272 118 4454
spec 9682 8 9683
+ 118 4388
* 20 445
+ 9685 9686
s 9687
+ 9688 0
= 9689 9687
imp 9690 95
all 9691
imp 9692 95
+ 20 4406
+ 9694 2072
spec 187 9695 4454
+ 4403 297
+ 9697 4388
+ 9698 0
= 9699 9687
imp 9700 95
all 9701
imp 9702 95
= 9689 9698
imp 9704 95
all 9705
imp 9706 95
* 276 445
+ 133 9708
+ 9709 4406
s 9710
+ 9711 0
+ 3663 20
+ 9713 274
+ 9714 9708
= 9712 9715
imp 9716 95
all 9717
imp 9718 95
+ 9715 0
= 9720 8
imp 9721 95
all 9722
imp 9723 95
= 9712 8
imp 9725 95
all 9726
imp 9727 95
imp 9724 9728
imp 9719 9729
* 466 445
+ 276 9731
+ 9732 4388
s 9733
+ 9734 0
= 9735 20
imp 9736 95
all 9737
imp 9738 95
= 9735 8
imp 9740 95
all 9741
imp 9742 95
imp 114 9743
imp 9739 9744
all 9745
+ 4386 174
+ 9747 4406
s 9695
spec 131 9749 4454
spec 9746 9748 9750
spec 9730 9695 9751
+ 9749 0
= 9753 9748
spec 9705 0 4454
+ 9688 8
= 9756 0
+ 3663 57
+ 4069 9758
+ 1883 9759
+ 61 9760
= 0 9698
= 9698 0
* 1 118
+ 9764 57
+ 4069 9765
+ 1883 9766
+ 61 9767
* 1 8
+ 3663 1
+ 1964 9770
+ 9769 9771
+ 54 9772
+ 9768 9773
+ 9767 9772
= 9775 9760
+ 57 1
= 9777 57
* 1 133
+ 9779 57
+ 5226 9780
+ 3321 9781
+ 3670 1
+ 9764 9783
+ 1964 9784
+ 9782 9785
+ 3670 57
+ 5226 9787
+ 3321 9788
= 9786 9789
+ 61 9782
+ 54 9785
+ 9791 9792
+ 61 9789
= 9793 9794
imp 9790 9795
imp 9778 9796
* 1 276
+ 9798 57
+ 5229 9799
+ 3663 9800
* 445 276
+ 9802 1
+ 9779 9803
+ 9764 9804
+ 9801 9805
= 9806 8
+ 61 9801
+ 54 9805
+ 9808 9809
+ 61 8
= 9810 9811
imp 9807 9812
imp 9778 9813
all 9814
= 9777 20
* 1 466
+ 9817 57
+ 5279 9818
+ 3670 9819
* 445 466
+ 9821 1
+ 9798 9822
+ 9779 9823
+ 9820 9824
= 9825 8
+ 61 9820
+ 54 9824
+ 9827 9828
= 9829 1266
imp 9826 9830
imp 9816 9831
all 9832
all 9833
* 1 551
+ 9835 57
+ 5361 9836
+ 9802 9837
+ 9838 118
= 9839 8
+ 61 9838
+ 54 118
+ 9841 9842
= 9843 1266
imp 9840 9844
imp 9816 9845
all 9846
all 9847
all 9848
+ 61 133
+ 9850 9842
= 9851 1266
imp 1996 9852
imp 9816 9853
all 9854
all 9855
all 9856
all 9857
+ 57 276
= 9859 20
+ 9850 2000
= 9861 1266
imp 1996 9862
imp 9860 9863
all 9864
all 9865
all 9866
all 9867
all 9868
spec 2010 57 4454
spec 9869 1 9870
spec 9858 9767 9871
spec 9849 9772 9872
spec 9834 57 9873
spec 9815 9760 9874
spec 9797 0 9875
spec 3 57 4454
mp 9778 9876 9877
+ 9766 9771
= 9879 9759
+ 445 1
= 9881 445
+ 9781 9784
= 9883 9788
+ 2367 9781
+ 54 9784
+ 9885 9886
+ 2367 9788
= 9887 9888
imp 9884 9889
imp 9882 9890
+ 9800 9804
= 9892 8
+ 2367 9800
+ 54 9804
+ 9894 9895
= 9896 2421
imp 9893 9897
imp 9882 9898
all 9899
= 9881 20
+ 9819 9823
= 9902 8
+ 2367 9819
+ 54 9823
+ 9904 9905
= 9906 1266
imp 9903 9907
imp 9901 9908
all 9909
all 9910
+ 9837 118
= 9912 8
+ 2367 9837
+ 9914 9842
= 9915 1266
imp 9913 9916
imp 9901 9917
all 9918
all 9919
all 9920
+ 2368 9842
= 9922 1266
imp 1996 9923
imp 9901 9924
all 9925
all 9926
all 9927
all 9928
+ 445 276
= 9930 20
+ 2368 2000
= 9932 1266
imp 1996 9933
imp 9931 9934
all 9935
all 9936
all 9937
all 9938
all 9939
spec 2010 445 4454
spec 9940 1 9941
spec 9929 9766 9942
spec 9921 9771 9943
spec 9911 445 9944
spec 9900 9759 9945
spec 9891 8 9946
spec 3 445 4454
mp 9882 9947 9948
+ 9765 9770
= 9950 9758
+ 9780 9783
= 9952 9787
+ 61 9780
+ 54 9783
+ 9954 9955
+ 61 9787
= 9956 9957
imp 9953 9958
imp 9778 9959
+ 9799 9803
= 9961 8
+ 61 9799
+ 54 9803
+ 9963 9964
= 9965 9811
imp 9962 9966
imp 9778 9967
all 9968
+ 9818 9822
= 9970 8
+ 61 9818
+ 54 9822
+ 9972 9973
= 9974 1266
imp 9971 9975
imp 9816 9976
all 9977
all 9978
+ 9836 118
= 9980 8
+ 61 9836
+ 9982 9842
= 9983 1266
imp 9981 9984
imp 9816 9985
all 9986
all 9987
all 9988
spec 9858 9765 9871
spec 9989 9770 9990
spec 9979 57 9991
spec 9969 9758 9992
spec 9960 20 9993
mp 9778 9994 9877
+ 1 445
= 9996 445
+ 54 57
+ 2367 1
+ 9998 9999
= 10000 4206
imp 9778 10001
imp 9997 10002
= 9777 8
= 10000 2421
imp 10004 10005
imp 9997 10006
all 10007
= 9996 20
= 10000 1266
imp 10004 10010
imp 10009 10011
all 10012
all 10013
+ 57 118
= 10015 8
+ 9998 2748
= 10017 1266
imp 10016 10018
imp 10009 10019
all 10020
all 10021
all 10022
+ 54 133
+ 10024 2748
= 10025 1266
imp 1996 10026
imp 10009 10027
all 10028
all 10029
all 10030
all 10031
+ 1 276
= 10033 20
+ 10024 2000
= 10035 1266
imp 1996 10036
imp 10034 10037
all 10038
all 10039
all 10040
all 10041
all 10042
spec 2010 1 4454
spec 10043 445 10044
spec 10032 57 10045
spec 10023 1 10046
spec 10014 445 10047
spec 10008 57 10048
spec 10003 118 10049
spec 6 445 4454
mp 9997 10050 10051
mp 9778 10052 9877
mp 9951 9995 10053
mp 9880 9949 10054
mp 9776 9878 10055
= 4406 9773
= 9747 9768
+ 447 9782
= 9697 10059
= 4388 0
+ 10059 0
= 9698 10062
imp 10061 10063
imp 10060 10064
= 9714 8
= 9708 0
= 9715 11
imp 10067 10068
imp 10066 10069
all 10070
+ 3671 277
= 10072 8
+ 10072 20
= 10074 11
imp 320 10075
imp 10073 10076
all 10077
all 10078
spec 1960 9747 4454
spec 10079 4406 10080
spec 10071 9768 10081
spec 10065 9773 10082
= 9697 0
+ 9764 1
+ 1964 10085
+ 1883 10086
+ 61 10087
+ 9769 9766
+ 54 10089
+ 10088 10090
+ 10087 10089
= 10092 9767
+ 9779 1
+ 9764 10094
+ 3321 10095
+ 1964 9781
+ 10096 10097
= 10098 9782
+ 61 10096
+ 54 10097
+ 10100 10101
= 10102 9791
imp 10099 10103
imp 9778 10104
+ 9798 1
+ 9779 10106
+ 3663 10107
+ 9764 9800
+ 10108 10109
= 10110 8
+ 61 10108
+ 54 10109
+ 10112 10113
= 10114 9811
imp 10111 10115
imp 9778 10116
all 10117
+ 9817 1
+ 9798 10119
+ 3670 10120
+ 9779 9819
+ 10121 10122
= 10123 8
+ 61 10121
+ 54 10122
+ 10125 10126
= 10127 1266
imp 10124 10128
imp 9816 10129
all 10130
all 10131
+ 9835 1
+ 9817 10133
+ 9802 10134
+ 10135 118
= 10136 8
+ 61 10135
+ 10138 9842
= 10139 1266
imp 10137 10140
imp 9816 10141
all 10142
all 10143
all 10144
spec 9858 10087 9871
spec 10145 10089 10146
spec 10132 57 10147
spec 10118 9767 10148
spec 10105 0 10149
mp 9778 10150 9877
+ 10086 9766
= 10152 9766
+ 10095 9781
= 10154 9781
+ 2367 10095
+ 54 9781
+ 10156 10157
= 10158 9885
imp 10155 10159
imp 9882 10160
+ 10107 9800
= 10162 8
+ 2367 10107
+ 54 9800
+ 10164 10165
= 10166 2421
imp 10163 10167
imp 9882 10168
all 10169
+ 10120 9819
= 10171 8
+ 2367 10120
+ 54 9819
+ 10173 10174
= 10175 1266
imp 10172 10176
imp 9901 10177
all 10178
all 10179
+ 10134 118
= 10181 8
+ 2367 10134
+ 10183 9842
= 10184 1266
imp 10182 10185
imp 9901 10186
all 10187
all 10188
all 10189
spec 9929 10086 9942
spec 10190 9766 10191
spec 10180 445 10192
spec 10170 9766 10193
spec 10161 8 10194
mp 9882 10195 9948
+ 10085 9765
= 10197 9765
+ 1 57
= 10199 57
+ 10094 9780
= 10201 9780
+ 54 10094
+ 10203 9954
= 10204 9954
imp 10202 10205
imp 10200 10206
+ 10106 9799
= 10208 8
+ 54 10106
+ 10210 9963
= 10211 9811
imp 10209 10212
imp 10200 10213
all 10214
= 10199 20
+ 10119 9818
= 10217 8
+ 54 10119
+ 10219 9972
= 10220 1266
imp 10218 10221
imp 10216 10222
all 10223
all 10224
+ 10133 118
= 10226 8
+ 54 10133
+ 61 118
+ 10228 10229
= 10230 1266
imp 10227 10231
imp 10216 10232
all 10233
all 10234
all 10235
+ 10024 10229
= 10237 1266
imp 1996 10238
imp 10216 10239
all 10240
all 10241
all 10242
all 10243
spec 10043 57 10044
spec 10244 10085 10245
spec 10236 9765 10246
spec 10225 57 10247
spec 10215 9765 10248
spec 10207 20 10249
spec 6 57 4454
mp 10200 10250 10251
+ 1 1
= 10253 1
+ 54 1
+ 10255 9998
= 10256 9998
imp 10200 10257
imp 10254 10258
= 10199 8
+ 54 8
= 10256 10261
imp 10260 10262
imp 10254 10263
all 10264
= 10253 20
= 10256 1266
imp 10260 10267
imp 10266 10268
all 10269
all 10270
+ 1 118
= 10272 8
+ 10255 9842
= 10274 1266
imp 10273 10275
imp 10266 10276
all 10277
all 10278
all 10279
+ 10024 9842
= 10281 1266
imp 1996 10282
imp 10266 10283
all 10284
all 10285
all 10286
all 10287
spec 10043 1 10044
spec 10288 1 10289
spec 10280 57 10290
spec 10271 1 10291
spec 10265 57 10292
spec 10259 118 10293
spec 3 1 4454
mp 10254 10294 10295
mp 10200 10296 10251
mp 10198 10252 10297
mp 10153 10196 10298
mp 10093 10151 10299
= 174 10090
= 4386 10088
+ 447 10096
= 4403 10303
= 297 0
+ 10303 0
= 9697 10306
imp 10305 10307
imp 10304 10308
= 9713 8
= 274 0
= 9714 11
imp 10311 10312
imp 10310 10313
all 10314
= 3671 8
+ 3671 20
= 10317 11
imp 320 10318
imp 10316 10319
all 10320
all 10321
spec 1960 4386 4454
spec 10322 174 10323
spec 10315 10088 10324
spec 10309 10090 10325
= 4403 0
+ 54 10087
+ 9769 10086
+ 61 10329
+ 10328 10330
+ 10087 10329
= 10332 10087
+ 1964 10095
+ 10096 10334
= 10335 10096
+ 54 10096
+ 61 10334
+ 10337 10338
= 10339 10100
imp 10336 10340
imp 10200 10341
+ 9764 10107
+ 10108 10343
= 10344 8
+ 54 10108
+ 61 10343
+ 10346 10347
= 10348 9811
imp 10345 10349
imp 10200 10350
all 10351
+ 9779 10120
+ 10121 10353
= 10354 8
+ 54 10121
+ 61 10353
+ 10356 10357
= 10358 1266
imp 10355 10359
imp 10216 10360
all 10361
all 10362
+ 54 10135
+ 10364 10229
= 10365 1266
imp 10137 10366
imp 10216 10367
all 10368
all 10369
all 10370
spec 10244 10087 10245
spec 10371 10329 10372
spec 10363 57 10373
spec 10352 10087 10374
spec 10342 0 10375
mp 10200 10376 10251
+ 10086 10086
= 10378 10086
+ 10095 10095
= 10380 10095
+ 54 10095
+ 10156 10382
= 10383 10156
imp 10381 10384
imp 9882 10385
+ 10107 10107
= 10387 8
+ 54 10107
+ 10164 10389
= 10390 2421
imp 10388 10391
imp 9882 10392
all 10393
+ 10120 10120
= 10395 8
+ 54 10120
+ 10173 10397
= 10398 1266
imp 10396 10399
imp 9901 10400
all 10401
all 10402
spec 10190 10086 10191
spec 10403 445 10404
spec 10394 10086 10405
spec 10386 8 10406
mp 9882 10407 9948
+ 10085 10085
= 10409 10085
+ 10094 10094
= 10411 10094
+ 10203 10203
= 10413 10203
imp 10412 10414
imp 10254 10415
+ 10106 10106
= 10417 8
+ 10210 10210
= 10419 10261
imp 10418 10420
imp 10254 10421
all 10422
+ 10119 10119
= 10424 8
+ 10219 10219
= 10426 1266
imp 10425 10427
imp 10266 10428
all 10429
all 10430
+ 10228 9842
= 10432 1266
imp 10227 10433
imp 10266 10434
all 10435
all 10436
all 10437
spec 10288 10085 10289
spec 10438 10085 10439
spec 10431 1 10440
spec 10423 10085 10441
spec 10416 20 10442
mp 10254 10443 10295
+ 10255 10255
= 10445 10255
imp 10254 10446
imp 10254 10447
= 10253 8
= 10445 10261
imp 10449 10450
imp 10254 10451
all 10452
= 10445 1266
imp 10449 10454
imp 10266 10455
all 10456
all 10457
spec 10280 1 10290
spec 10458 1 10459
spec 10453 1 10460
spec 10448 118 10461
mp 10254 10462 10295
mp 10254 10463 10295
mp 10410 10444 10464
mp 10379 10408 10465
mp 10333 10377 10466
= 0 10330
= 1883 10328
+ 9769 10096
= 3321 10470
+ 10470 0
= 4403 10472
imp 110 10473
imp 10471 10474
= 3663 8
= 9713 11
imp 320 10477
imp 10476 10478
all 10479
= 3670 8
+ 3670 20
= 10482 11
imp 320 10483
imp 10481 10484
all 10485
all 10486
spec 1960 1883 4454
spec 10487 0 10488
spec 10480 10328 10489
spec 10475 10330 10490
= 3321 0
+ 447 10086
+ 54 10493
* 445 10494
* 445 10493
= 10496 10087
* 445 1
= 10498 1
+ 4069 10095
* 445 10500
= 10501 10096
+ 54 10500
* 445 10503
= 10504 10337
imp 10502 10505
imp 10499 10506
+ 5226 10107
* 445 10508
= 10509 8
+ 54 10508
* 445 10511
= 10512 10261
imp 10510 10513
imp 10499 10514
all 10515
= 10498 20
+ 5229 10120
* 445 10518
= 10519 8
+ 54 10518
* 445 10521
= 10522 1266
imp 10520 10523
imp 10517 10524
all 10525
all 10526
* 445 9842
= 10528 1266
imp 10476 10529
imp 10517 10530
all 10531
all 10532
all 10533
= 3670 20
* 445 1982
= 10536 1266
imp 10476 10537
imp 10535 10538
all 10539
all 10540
all 10541
all 10542
spec 1991 445 4454
spec 10543 1 10544
spec 10534 10493 10545
spec 10527 1 10546
spec 10516 10087 10547
spec 10507 0 10548
spec 52 445 4454
mp 10499 10549 10550
* 445 10086
= 10552 10086
* 445 57
= 10554 445
* 445 10095
= 10556 10095
+ 61 10095
* 445 10558
= 10559 10156
imp 10557 10560
imp 10555 10561
* 445 10107
= 10563 8
+ 61 10107
* 445 10565
= 10566 2421
imp 10564 10567
imp 10555 10568
all 10569
= 10554 20
* 445 10120
= 10572 8
+ 61 10120
* 445 10574
= 10575 1266
imp 10573 10576
imp 10571 10577
all 10578
all 10579
* 445 10229
= 10581 1266
imp 10476 10582
imp 10571 10583
all 10584
all 10585
all 10586
spec 10543 57 10544
spec 10587 10086 10588
spec 10580 445 10589
spec 10570 10086 10590
spec 10562 8 10591
spec 59 445 4454
mp 10555 10592 10593
* 445 10085
= 10595 10085
* 445 10094
= 10597 10094
* 445 10203
= 10599 10203
imp 10598 10600
imp 10499 10601
* 445 10106
= 10603 8
* 445 10210
= 10605 10261
imp 10604 10606
imp 10499 10607
all 10608
* 445 10119
= 10610 8
* 445 10219
= 10612 1266
imp 10611 10613
imp 10517 10614
all 10615
all 10616
spec 10534 10085 10545
spec 10617 1 10618
spec 10609 10085 10619
spec 10602 20 10620
mp 10499 10621 10550
* 445 10255
= 10623 10255
imp 10499 10624
imp 10499 10625
= 10498 8
= 10623 10261
imp 10627 10628
imp 10499 10629
all 10630
= 10623 1266
imp 10627 10632
imp 10517 10633
all 10634
all 10635
spec 10534 1 10545
spec 10636 1 10637
spec 10631 1 10638
spec 10626 118 10639
mp 10499 10640 10550
mp 10499 10641 10550
mp 10596 10622 10642
mp 10553 10594 10643
mp 10497 10551 10644
= 8 10494
= 445 445
= 3321 2367
imp 320 10648
imp 10647 10649
= 445 8
= 3663 65
imp 2433 10652
imp 10651 10653
all 10654
= 3321 65
imp 320 10656
imp 10651 10657
all 10658
all 10659
spec 1976 445 4454
spec 10660 8 10661
spec 10655 445 10662
spec 10650 10494 10663
refl 445
law 10665
mp 10647 10664 10666
+ 9769 10500
= 0 10668
= 10668 0
+ 1 8
spec 6 8 4454
+ 1 10493
+ 1 10500
= 10674 5
= 10500 0
+ 8 1
add0 8
law 10678
+ 8 10086
+ 20 10095
= 10681 28
= 10095 0
add0 1
law 10684
+ 1 10085
+ 1 10094
= 10687 5
= 10094 0
= 10094 2
spec 55 118 4454
refl 10085
law 10692
subst 10690 9764 1 10691 10693
subst 10689 10253 1 10685 10694
refl 10686
law 10696
subst 10688 10085 1 10695 10697
+ 0 10094
= 10095 10699
spec 55 20 4454
refl 10086
law 10702
subst 10700 1964 1 10701 10703
subst 10683 10686 10253 10698 10704
subst 10683 10253 1 10685 10705
refl 10680
law 10707
subst 10682 10086 1 10706 10708
+ 0 10095
= 10500 10710
spec 62 8 4454
refl 10493
law 10713
subst 10711 447 8 10712 10714
subst 10676 10680 10677 10709 10715
subst 10676 10677 8 10679 10716
refl 10673
law 10718
subst 10675 10493 8 10717 10719
+ 0 10500
= 10668 10721
spec 55 0 4454
refl 10494
law 10724
subst 10722 54 1 10723 10725
subst 10670 10673 10671 10720 10726
subst 10670 10671 8 10672 10727
subst 10669 10494 8 10728 10725
mp 10646 10667 10729
subst 10492 10495 10328 10645 10730
mp 10469 10491 10731
+ 447 10334
= 0 10733
= 10733 0
add0 0
law 10736
+ 0 10329
+ 8 10334
= 10739 11
= 10334 0
+ 1 10086
+ 1 10095
= 10743 5
refl 10742
law 10745
subst 10744 10086 1 10706 10746
= 10334 10710
spec 55 8 4454
refl 10329
law 10750
subst 10748 9769 1 10749 10751
subst 10741 10742 10253 10747 10752
subst 10741 10253 1 10685 10753
refl 10738
law 10755
subst 10740 10329 1 10754 10756
+ 0 10334
= 10733 10758
spec 62 0 4454
refl 10330
law 10761
subst 10759 61 0 10760 10762
subst 10735 10738 2 10757 10763
subst 10735 2 0 10737 10764
subst 10734 10330 0 10765 10762
mp 10468 10732 10766
subst 10327 10331 10088 10467 10767
mp 10302 10326 10768
+ 57 20
= 10015 0
+ 1964 9765
+ 9769 10772
+ 54 10773
+ 4069 10085
+ 9769 10775
+ 54 10776
+ 10774 10777
+ 10773 10776
= 10779 10089
+ 9764 9780
+ 1964 10781
+ 5226 10094
+ 1964 10783
+ 10782 10784
= 10785 10097
+ 54 10782
+ 54 10784
+ 10787 10788
= 10789 10101
imp 10786 10790
imp 10254 10791
+ 9779 9799
+ 9764 10793
+ 5229 10106
+ 9764 10795
+ 10794 10796
= 10797 8
+ 54 10794
+ 54 10796
+ 10799 10800
= 10801 10261
imp 10798 10802
imp 10254 10803
all 10804
+ 9798 9818
+ 9779 10806
+ 5279 10119
+ 9779 10808
+ 10807 10809
= 10810 8
+ 54 10807
+ 54 10809
+ 10812 10813
= 10814 1266
imp 10811 10815
imp 10266 10816
all 10817
all 10818
+ 9817 9836
+ 9798 10820
+ 10821 118
= 10822 8
+ 54 10821
+ 10824 9842
= 10825 1266
imp 10823 10826
imp 10266 10827
all 10828
all 10829
all 10830
spec 10288 10773 10289
spec 10831 10776 10832
spec 10819 1 10833
spec 10805 10089 10834
spec 10792 0 10835
mp 10254 10836 10295
+ 10772 10775
= 10838 9766
+ 10781 10783
= 10840 9781
+ 54 10781
+ 54 10783
+ 10842 10843
= 10844 10157
imp 10841 10845
imp 10254 10846
+ 10793 10795
= 10848 8
+ 54 10793
+ 54 10795
+ 10850 10851
= 10852 10261
imp 10849 10853
imp 10254 10854
all 10855
+ 10806 10808
= 10857 8
+ 54 10806
+ 54 10808
+ 10859 10860
= 10861 1266
imp 10858 10862
imp 10266 10863
all 10864
all 10865
+ 10820 118
= 10867 8
+ 54 10820
+ 10869 9842
= 10870 1266
imp 10868 10871
imp 10266 10872
all 10873
all 10874
all 10875
spec 10288 10772 10289
spec 10876 10775 10877
spec 10866 1 10878
spec 10856 9766 10879
spec 10847 8 10880
mp 10254 10881 10295
+ 9765 10085
= 10883 9765
+ 9780 10094
= 10885 9780
+ 54 9780
+ 61 10094
+ 10887 10888
= 10889 9954
imp 10886 10890
imp 10200 10891
+ 9799 10106
= 10893 8
+ 54 9799
+ 61 10106
+ 10895 10896
= 10897 9811
imp 10894 10898
imp 10200 10899
all 10900
+ 9818 10119
= 10902 8
+ 54 9818
+ 61 10119
+ 10904 10905
= 10906 1266
imp 10903 10907
imp 10216 10908
all 10909
all 10910
+ 54 9836
+ 10912 10229
= 10913 1266
imp 9981 10914
imp 10216 10915
all 10916
all 10917
all 10918
spec 10244 9765 10245
spec 10919 10085 10920
spec 10911 57 10921
spec 10901 9765 10922
spec 10892 20 10923
mp 10200 10924 10251
+ 9998 10255
= 10926 9998
imp 9778 10927
imp 10254 10928
= 10926 10261
imp 10004 10930
imp 10254 10931
all 10932
= 10926 1266
imp 10004 10934
imp 10266 10935
all 10936
all 10937
+ 9998 9842
= 10939 1266
imp 10016 10940
imp 10266 10941
all 10942
all 10943
all 10944
spec 10288 57 10289
spec 10945 1 10946
spec 10938 1 10947
spec 10933 57 10948
spec 10929 118 10949
mp 10254 10950 10295
mp 9778 10951 9877
mp 10884 10925 10952
mp 10839 10882 10953
mp 10780 10837 10954
= 20 10777
= 57 10774
+ 9769 10782
= 57 10958
+ 10958 0
= 10015 10960
imp 2433 10961
imp 10959 10962
= 57 8
= 133 0
+ 57 133
= 10966 11
imp 10965 10967
imp 10964 10968
all 10969
= 10770 11
imp 320 10971
imp 10964 10972
all 10973
all 10974
spec 1960 57 4454
spec 10975 20 10976
spec 10970 10774 10977
spec 10963 10777 10978
= 57 10773
= 57 0
+ 9769 0
= 57 10982
imp 10981 10983
spec 1969 0 4454
spec 1968 57 10985
spec 10984 10773 10986
= 57 10772
= 57 1965
imp 10981 10989
+ 9764 0
= 8 10991
imp 110 10992
all 10993
spec 1969 8 4454
spec 10994 57 10995
spec 10990 10772 10996
= 57 9765
= 57 10991
imp 10981 10999
+ 9779 0
= 8 11001
imp 110 11002
all 11003
spec 1969 20 4454
spec 11004 57 11005
spec 11000 9765 11006
= 57 11001
imp 10981 11008
+ 9798 0
= 8 11010
imp 110 11011
all 11012
spec 1969 118 4454
spec 11013 57 11014
spec 11009 57 11015
mp 8403 11016 8643
mp 10998 11007 11017
mp 10988 10997 11018
mp 10980 10987 11019
mp 10957 10979 11020
+ 9769 10784
= 0 11022
= 11022 0
+ 1 20
spec 6 20 4454
+ 1 10776
+ 1 10784
= 11028 5
= 10784 0
+ 1 10775
+ 1 10783
= 11032 5
= 10783 0
+ 20 1
add0 20
law 11036
+ 20 10085
+ 118 10094
= 11039 119
refl 11038
law 11041
subst 11040 10085 1 10695 11042
= 10783 10699
spec 62 20 4454
refl 10775
law 11046
subst 11044 4069 20 11045 11047
subst 11034 11038 11035 11043 11048
subst 11034 11035 20 11037 11049
refl 11031
law 11051
subst 11033 10775 20 11050 11052
+ 0 10783
= 10784 11054
refl 10776
law 11056
subst 11055 9769 1 10749 11057
subst 11030 11031 11025 11053 11058
subst 11030 11025 20 11026 11059
refl 11027
law 11061
subst 11029 10776 20 11060 11062
+ 0 10784
= 11022 11064
refl 10777
law 11066
subst 11065 54 1 10723 11067
subst 11024 11027 11025 11063 11068
subst 11024 11025 20 11026 11069
subst 11023 10777 20 11070 11067
mp 10956 11021 11071
subst 10771 10778 10090 10955 11072
spec 1962 20 4454
subst 10305 10770 10090 11073 11074
mp 10301 10769 11075
subst 10084 10091 9768 10300 11076
mp 10058 10083 11077
= 3670 0
+ 5226 1
+ 1964 11080
+ 9769 11081
+ 54 11082
* 445 11083
* 445 11082
= 11085 9772
+ 5229 1
+ 9764 11087
+ 1964 11088
* 445 11089
= 11090 9785
+ 54 11089
* 445 11092
= 11093 9792
imp 11091 11094
imp 10499 11095
+ 5279 1
+ 9779 11097
+ 9764 11098
* 445 11099
= 11100 8
+ 54 11099
* 445 11102
= 11103 10261
imp 11101 11104
imp 10499 11105
all 11106
+ 5361 1
+ 9798 11108
+ 9779 11109
* 445 11110
= 11111 8
+ 54 11110
* 445 11113
= 11114 1266
imp 11112 11115
imp 10517 11116
all 11117
all 11118
spec 10534 11082 10545
spec 11119 1 11120
spec 11107 9772 11121
spec 11096 0 11122
mp 10499 11123 10550
* 445 11081
= 11125 9771
* 445 11088
= 11127 9784
+ 54 11088
* 445 11129
= 11130 9886
imp 11128 11131
imp 10499 11132
* 445 11098
= 11134 8
+ 54 11098
* 445 11136
= 11137 10261
imp 11135 11138
imp 10499 11139
all 11140
* 445 11109
= 11142 8
+ 54 11109
* 445 11144
= 11145 1266
imp 11143 11146
imp 10517 11147
all 11148
all 11149
spec 10534 11081 10545
spec 11150 1 11151
spec 11141 9771 11152
spec 11133 8 11153
mp 10499 11154 10550
* 445 11080
= 11156 9770
* 445 11087
= 11158 9783
+ 54 11087
* 445 11160
= 11161 9955
imp 11159 11162
imp 10499 11163
* 445 11097
= 11165 8
+ 54 11097
* 445 11167
= 11168 10261
imp 11166 11169
imp 10499 11170
all 11171
* 445 11108
= 11173 8
+ 54 11108
* 445 11175
= 11176 1266
imp 11174 11177
imp 10517 11178
all 11179
all 11180
spec 10534 11080 10545
spec 11181 1 11182
spec 11172 9770 11183
spec 11164 20 11184
mp 10499 11185 10550
+ 61 1
* 445 11187
= 11188 9999
imp 10499 11189
imp 10555 11190
= 11188 2421
imp 10627 11192
imp 10555 11193
all 11194
= 11188 1266
imp 10627 11196
imp 10571 11197
all 11198
all 11199
spec 10587 1 10588
spec 11200 445 11201
spec 11195 1 11202
spec 11191 118 11203
mp 10555 11204 10593
mp 10499 11205 10550
mp 11157 11186 11206
mp 11126 11155 11207
mp 11086 11124 11208
= 118 11083
= 3670 2367
imp 10965 11211
imp 10647 11212
= 276 0
= 9802 65
imp 11214 11215
imp 10651 11216
all 11217
spec 10660 118 10661
spec 11218 445 11219
spec 11213 11083 11220
mp 10647 11221 10666
+ 9769 11089
= 0 11223
= 11223 0
spec 6 118 4454
+ 1 11082
+ 1 11089
= 11228 5
= 11089 0
+ 1 11081
+ 1 11088
= 11232 5
= 11088 0
+ 1 11080
+ 1 11087
= 11236 5
= 11087 0
+ 118 1
add0 118
law 11240
= 11087 2
spec 62 118 4454
refl 11080
law 11244
subst 11242 5226 118 11243 11245
subst 11238 11239 118 11241 11246
refl 11235
law 11248
subst 11237 11080 118 11247 11249
+ 0 11087
= 11088 11251
refl 11081
law 11253
subst 11252 1964 1 10701 11254
subst 11234 11235 10272 11250 11255
subst 11234 10272 118 11226 11256
refl 11231
law 11258
subst 11233 11081 118 11257 11259
+ 0 11088
= 11089 11261
refl 11082
law 11263
subst 11262 9769 1 10749 11264
subst 11230 11231 10272 11260 11265
subst 11230 10272 118 11226 11266
refl 11227
law 11268
subst 11229 11082 118 11267 11269
+ 0 11089
= 11223 11271
refl 11083
law 11273
subst 11272 54 1 10723 11274
subst 11225 11227 10272 11270 11275
subst 11225 10272 118 11226 11276
subst 11224 11083 118 11277 11274
mp 11210 11222 11278
subst 11079 11084 9773 11209 11279
* 0 133
= 1981 11281
spec 72 118 4454
spec 11282 445 11283
subst 10061 3663 9773 11280 11284
mp 10057 11078 11285
subst 9763 9774 9761 10056 11286
refl 9748
law 11288
subst 9762 9748 9761 11287 11289
+ 54 9760
+ 11291 10330
+ 9760 10329
= 11293 9760
+ 9789 10334
= 11295 9789
+ 54 9789
+ 11297 10338
= 11298 9794
imp 11296 11299
imp 10200 11300
+ 9802 57
+ 5229 11302
+ 3663 11303
+ 11304 10343
= 11305 8
+ 54 11304
+ 11307 10347
= 11308 9811
imp 11306 11309
imp 10200 11310
all 11311
+ 9821 57
+ 5279 11313
+ 3670 11314
+ 11315 10353
= 11316 8
+ 54 11315
+ 11318 10357
= 11319 1266
imp 11317 11320
imp 10216 11321
all 11322
all 11323
+ 3727 57
+ 5361 11325
+ 9802 11326
+ 11327 118
= 11328 8
+ 54 11327
+ 11330 10229
= 11331 1266
imp 11329 11332
imp 10216 11333
all 11334
all 11335
all 11336
spec 10244 9760 10245
spec 11337 10329 11338
spec 11324 57 11339
spec 11312 9760 11340
spec 11301 0 11341
mp 10200 11342 10251
+ 9759 10086
= 11344 9759
+ 9788 10095
= 11346 9788
+ 9888 10382
= 11348 9888
imp 11347 11349
imp 9882 11350
+ 11303 10107
= 11352 8
+ 2367 11303
+ 11354 10389
= 11355 2421
imp 11353 11356
imp 9882 11357
all 11358
+ 11314 10120
= 11360 8
+ 2367 11314
+ 11362 10397
= 11363 1266
imp 11361 11364
imp 9901 11365
all 11366
all 11367
+ 11326 118
= 11369 8
+ 2367 11326
+ 11371 9842
= 11372 1266
imp 11370 11373
imp 9901 11374
all 11375
all 11376
all 11377
spec 9929 9759 9942
spec 11378 10086 11379
spec 11368 445 11380
spec 11359 9759 11381
spec 11351 8 11382
mp 9882 11383 9948
+ 9758 10085
= 11385 9758
+ 9787 10094
= 11387 9787
+ 9957 10203
= 11389 9957
imp 11388 11390
imp 9778 11391
+ 11302 10106
= 11393 8
+ 61 11302
+ 11395 10210
= 11396 9811
imp 11394 11397
imp 9778 11398
all 11399
+ 11313 10119
= 11401 8
+ 61 11313
+ 11403 10219
= 11404 1266
imp 11402 11405
imp 9816 11406
all 11407
all 11408
+ 11325 118
= 11410 8
+ 61 11325
+ 11412 9842
= 11413 1266
imp 11411 11414
imp 9816 11415
all 11416
all 11417
all 11418
spec 9858 9758 9871
spec 11419 10085 11420
spec 11409 57 11421
spec 11400 9758 11422
spec 11392 20 11423
mp 9778 11424 9877
+ 4206 10255
= 11426 4206
imp 9778 11427
imp 9882 11428
= 11426 2421
imp 10004 11430
imp 9882 11431
all 11432
= 11426 1266
imp 10004 11434
imp 9901 11435
all 11436
all 11437
+ 4206 9842
= 11439 1266
imp 10016 11440
imp 9901 11441
all 11442
all 11443
all 11444
spec 9929 57 9942
spec 11445 1 11446
spec 11438 445 11447
spec 11433 57 11448
spec 11429 118 11449
mp 9882 11450 9948
mp 9778 11451 9877
mp 11386 11425 11452
mp 11345 11384 11453
mp 11294 11343 11454
= 9749 11291
+ 9769 9789
= 9688 11457
+ 11457 0
= 9756 11459
imp 110 11460
imp 11458 11461
= 9711 8
+ 9711 20
= 11464 11
imp 320 11465
imp 11463 11466
all 11467
= 9734 8
+ 9734 20
= 11470 11
imp 320 11471
imp 11469 11472
all 11473
all 11474
spec 1960 9749 4454
spec 11475 0 11476
spec 11468 11291 11477
spec 11462 10330 11478
= 9688 0
+ 57 9695
+ 57 9687
= 11482 0
+ 4069 9770
+ 1883 11484
+ 54 11485
+ 10774 11486
+ 10773 11485
= 11488 9760
+ 5226 9783
+ 3321 11490
+ 10782 11491
= 11492 9789
+ 54 11491
+ 10787 11494
= 11495 11297
imp 11493 11496
imp 10254 11497
+ 5229 9803
+ 3663 11499
+ 10794 11500
= 11501 8
+ 54 11500
+ 10799 11503
= 11504 10261
imp 11502 11505
imp 10254 11506
all 11507
+ 5279 9822
+ 3670 11509
+ 10807 11510
= 11511 8
+ 54 11510
+ 10812 11513
= 11514 1266
imp 11512 11515
imp 10266 11516
all 11517
all 11518
spec 10831 11485 10832
spec 11519 1 11520
spec 11508 9760 11521
spec 11498 0 11522
mp 10254 11523 10295
+ 10772 11484
= 11525 9759
+ 10781 11490
= 11527 9788
+ 2367 11490
+ 10842 11529
= 11530 9888
imp 11528 11531
imp 9997 11532
+ 10793 11499
= 11534 8
+ 2367 11499
+ 10850 11536
= 11537 2421
imp 11535 11538
imp 9997 11539
all 11540
+ 10806 11509
= 11542 8
+ 2367 11509
+ 10859 11544
= 11545 1266
imp 11543 11546
imp 10009 11547
all 11548
all 11549
+ 10869 2748
= 11551 1266
imp 10868 11552
imp 10009 11553
all 11554
all 11555
all 11556
spec 10032 10772 10045
spec 11557 11484 11558
spec 11550 445 11559
spec 11541 9759 11560
spec 11533 8 11561
mp 9997 11562 10051
+ 61 9783
+ 10887 11564
= 11565 9957
imp 9953 11566
imp 10200 11567
+ 61 9803
+ 10895 11569
= 11570 9811
imp 9962 11571
imp 10200 11572
all 11573
+ 61 9822
+ 10904 11575
= 11576 1266
imp 9971 11577
imp 10216 11578
all 11579
all 11580
spec 10919 9770 10920
spec 11581 57 11582
spec 11574 9758 11583
spec 11568 20 11584
mp 10200 11585 10251
mp 9951 11586 10053
mp 11526 11563 11587
mp 11489 11524 11588
= 9695 11486
= 9687 0
= 11482 10960
imp 11591 11592
imp 10959 11593
= 9710 0
+ 57 9710
= 11596 11
imp 11595 11597
imp 10964 11598
all 11599
spec 10975 9695 10976
spec 11600 10774 11601
spec 11594 11486 11602
mp 10957 11603 11020
+ 9769 11484
+ 54 11605
+ 11606 10328
+ 11605 10087
= 11608 11485
+ 1964 11490
+ 11610 10096
= 11611 11491
+ 54 11610
+ 11613 10337
= 11614 11494
imp 11612 11615
imp 10254 11616
+ 9764 11499
+ 11618 10108
= 11619 8
+ 54 11618
+ 11621 10346
= 11622 10261
imp 11620 11623
imp 10254 11624
all 11625
+ 9779 11509
+ 11627 10121
= 11628 8
+ 54 11627
+ 11630 10356
= 11631 1266
imp 11629 11632
imp 10266 11633
all 11634
all 11635
+ 3727 1
+ 5361 11637
+ 9798 11638
+ 11639 118
= 11640 8
+ 54 11639
+ 11642 9842
= 11643 1266
imp 11641 11644
imp 10266 11645
all 11646
all 11647
all 11648
spec 10288 11605 10289
spec 11649 10087 11650
spec 11636 1 11651
spec 11626 11485 11652
spec 11617 0 11653
mp 10254 11654 10295
+ 11484 10086
= 11656 11484
+ 11490 10095
= 11658 11490
+ 54 11490
+ 11660 10156
= 11661 11529
imp 11659 11662
imp 9997 11663
+ 11499 10107
= 11665 8
+ 54 11499
+ 11667 10164
= 11668 2421
imp 11666 11669
imp 9997 11670
all 11671
+ 11509 10120
= 11673 8
+ 54 11509
+ 11675 10173
= 11676 1266
imp 11674 11677
imp 10009 11678
all 11679
all 11680
+ 11638 118
= 11682 8
+ 54 11638
+ 11684 2748
= 11685 1266
imp 11683 11686
imp 10009 11687
all 11688
all 11689
all 11690
spec 10032 11484 10045
spec 11691 10086 11692
spec 11681 445 11693
spec 11672 11484 11694
spec 11664 8 11695
mp 9997 11696 10051
+ 9770 10085
= 11698 9770
+ 9783 10094
= 11700 9783
+ 11564 10203
= 11702 11564
imp 11701 11703
imp 9778 11704
+ 9803 10106
= 11706 8
+ 11569 10210
= 11708 9811
imp 11707 11709
imp 9778 11710
all 11711
+ 9822 10119
= 11713 8
+ 11575 10219
= 11715 1266
imp 11714 11716
imp 9816 11717
all 11718
all 11719
+ 11637 118
= 11721 8
+ 61 11637
+ 11723 9842
= 11724 1266
imp 11722 11725
imp 9816 11726
all 11727
all 11728
all 11729
spec 9858 9770 9871
spec 11730 10085 11731
spec 11720 57 11732
spec 11712 9770 11733
spec 11705 20 11734
mp 9778 11735 9877
+ 9999 10255
= 11737 9999
imp 10254 11738
imp 9882 11739
= 11737 2421
imp 10449 11741
imp 9882 11742
all 11743
= 11737 1266
imp 10449 11745
imp 9901 11746
all 11747
all 11748
+ 9999 9842
= 11750 1266
imp 10273 11751
imp 9901 11752
all 11753
all 11754
all 11755
spec 9929 1 9942
spec 11756 1 11757
spec 11749 445 11758
spec 11744 1 11759
spec 11740 118 11760
mp 9882 11761 9948
mp 10254 11762 10295
mp 11699 11736 11763
mp 11657 11697 11764
mp 11609 11655 11765
= 2072 10328
= 9694 11606
+ 9769 11610
= 9685 11769
= 9686 0
+ 11769 0
= 9687 11772
imp 11771 11773
imp 11770 11774
= 9709 8
= 4406 0
= 9710 11
imp 11777 11778
imp 11776 11779
all 11780
= 9732 8
+ 9732 20
= 11783 11
imp 320 11784
imp 11782 11785
all 11786
all 11787
spec 1960 9694 4454
spec 11788 2072 11789
spec 11781 11606 11790
spec 11775 10328 11791
= 9685 0
+ 10777 9773
+ 10776 9772
= 11795 11605
+ 10784 9785
= 11797 11610
+ 10788 9792
= 11799 11613
imp 11798 11800
imp 10254 11801
+ 10796 9805
= 11803 8
+ 10800 9809
= 11805 10261
imp 11804 11806
imp 10254 11807
all 11808
+ 10809 9824
= 11810 8
+ 10813 9828
= 11812 1266
imp 11811 11813
imp 10266 11814
all 11815
all 11816
+ 5361 10133
+ 9798 11818
+ 11819 118
= 11820 8
+ 54 11819
+ 11822 9842
= 11823 1266
imp 11821 11824
imp 10266 11825
all 11826
all 11827
all 11828
spec 10288 10776 10289
spec 11829 9772 11830
spec 11817 1 11831
spec 11809 11605 11832
spec 11802 0 11833
mp 10254 11834 10295
+ 10775 9771
= 11836 11484
+ 10783 9784
= 11838 11490
+ 10843 9886
= 11840 11660
imp 11839 11841
imp 10254 11842
+ 10795 9804
= 11844 8
+ 10851 9895
= 11846 10261
imp 11845 11847
imp 10254 11848
all 11849
+ 10808 9823
= 11851 8
+ 10860 9905
= 11853 1266
imp 11852 11854
imp 10266 11855
all 11856
all 11857
+ 11818 118
= 11859 8
+ 54 11818
+ 11861 9842
= 11862 1266
imp 11860 11863
imp 10266 11864
all 11865
all 11866
all 11867
spec 10288 10775 10289
spec 11868 9771 11869
spec 11858 1 11870
spec 11850 11484 11871
spec 11843 8 11872
mp 10254 11873 10295
+ 10085 9770
= 11875 9770
+ 10094 9783
= 11877 9783
+ 10888 9955
= 11879 11564
imp 11878 11880
imp 9778 11881
+ 10106 9803
= 11883 8
+ 10896 9964
= 11885 9811
imp 11884 11886
imp 9778 11887
all 11888
+ 10119 9822
= 11890 8
+ 10905 9973
= 11892 1266
imp 11891 11893
imp 9816 11894
all 11895
all 11896
+ 61 10133
+ 11898 9842
= 11899 1266
imp 10227 11900
imp 9816 11901
all 11902
all 11903
all 11904
spec 9858 10085 9871
spec 11905 9770 11906
spec 11897 57 11907
spec 11889 9770 11908
spec 11882 20 11909
mp 9778 11910 9877
+ 10255 9999
= 11912 9999
imp 10254 11913
imp 9997 11914
= 11912 2421
imp 10449 11916
imp 9997 11917
all 11918
= 11912 1266
imp 10449 11920
imp 10009 11921
all 11922
all 11923
+ 10255 2748
= 11925 1266
imp 10273 11926
imp 10009 11927
all 11928
all 11929
all 11930
spec 10032 1 10045
spec 11931 1 11932
spec 11924 445 11933
spec 11919 1 11934
spec 11915 118 11935
mp 9997 11936 10051
mp 10254 11937 10295
mp 11876 11911 11938
mp 11837 11874 11939
mp 11796 11835 11940
= 118 11022
+ 11022 0
= 9685 11943
imp 10061 11944
imp 11942 11945
= 9709 11
imp 10067 11947
imp 4594 11948
all 11949
= 276 8
+ 276 20
= 11952 11
imp 320 11953
imp 11951 11954
all 11955
all 11956
spec 1960 20 4454
spec 11957 4406 11958
spec 11950 10777 11959
spec 11946 9773 11960
mp 10956 11961 11071
mp 10057 11962 11285
subst 11793 11794 11606 11941 11963
mp 11768 11792 11964
= 76 4472
spec 72 8 4454
spec 11966 445 11967
subst 11771 1883 10328 10731 11968
mp 11767 11965 11969
subst 11591 11607 11486 11766 11970
mp 11590 11604 11971
subst 11483 11487 11291 11589 11972
spec 1962 9695 4454
subst 11480 11481 11291 11973 11974
mp 11456 11479 11975
mp 10468 11976 10766
subst 9757 11292 9761 11455 11977
subst 9757 9761 9748 11290 11978
mp 9754 9755 11979
intro 11980
mp 9707 9752 11981
+ 4388 0
= 11983 9686
imp 11984 95
all 11985
imp 11986 95
+ 9697 0
= 11988 9685
imp 11989 95
all 11990
imp 11991 95
+ 9714 0
= 11993 9709
imp 11994 95
all 11995
imp 11996 95
+ 9708 0
= 11998 8
imp 11999 95
all 12000
imp 12001 95
+ 9709 8
= 9720 12003
imp 12004 95
all 12005
imp 12006 95
imp 12002 12007
imp 11997 12008
+ 10072 0
= 12010 9732
imp 12011 95
all 12012
imp 12013 95
+ 10074 0
+ 9732 8
= 12015 12016
imp 12017 95
all 12018
imp 12019 95
imp 114 12020
imp 12014 12021
all 12022
+ 9802 133
+ 12024 546
+ 12025 0
= 12026 118
imp 12027 95
all 12028
imp 12029 95
+ 12025 20
+ 12031 0
= 12032 141
imp 12033 95
all 12034
imp 12035 95
imp 114 12036
imp 12030 12037
all 12038
all 12039
spec 150 9747 4454
spec 12040 9694 12041
spec 12023 4406 12042
spec 12009 2072 12043
+ 4403 0
= 12045 118
imp 12046 95
all 12047
imp 12048 95
+ 9713 0
= 12050 133
imp 12051 95
all 12052
imp 12053 95
+ 133 8
= 11993 12055
imp 12056 95
all 12057
imp 12058 95
imp 1524 12059
imp 12054 12060
+ 3671 0
= 12062 276
imp 12063 95
all 12064
imp 12065 95
+ 10317 0
= 12067 860
imp 12068 95
all 12069
imp 12070 95
imp 114 12071
imp 12066 12072
all 12073
+ 12024 0
= 12075 118
imp 12076 95
all 12077
imp 12078 95
+ 12024 20
+ 12080 0
= 12081 141
imp 12082 95
all 12083
imp 12084 95
imp 114 12085
imp 12079 12086
all 12087
all 12088
spec 150 4386 4454
spec 12089 20 12090
spec 12074 174 12091
spec 12061 4406 12092
= 12050 8
imp 12094 95
all 12095
imp 12096 95
imp 10327 12097
spec 116 4386 4454
spec 12098 20 12099
mp 4387 12100 4454
mp 12049 12093 12101
mp 4392 12102 4454
mp 11992 12044 12103
= 1439 118
imp 12105 95
all 12106
imp 12107 95
= 11998 154
imp 12109 95
all 12110
imp 12111 95
imp 1767 12112
imp 12108 12113
= 2648 133
imp 12115 95
all 12116
imp 12117 95
+ 2780 0
= 12119 313
imp 12120 95
all 12121
imp 12122 95
imp 114 12123
imp 12118 12124
all 12125
= 2643 118
imp 12127 95
all 12128
imp 12129 95
+ 2888 0
= 12131 154
imp 12132 95
all 12133
imp 12134 95
imp 114 12135
imp 12130 12136
all 12137
all 12138
spec 163 118 4454
spec 12139 8 12140
spec 12126 445 12141
spec 12114 445 12142
mp 9679 12143 4454
spec 98 445 4454
mp 2551 12144 12145
mp 11987 12104 12146
mp 9703 11982 12147
mp 9693 9696 12148
intro 12149
mp 9680 9684 12150
intro 12151
intro 12152
gen 12153
gen 12154
gen 12155
gen 12156
mp 4402 4454 12157
+ 4406 0
= 12159 4403
imp 12160 95
all 12161
imp 12162 95
imp 12163 95
= 11983 8
imp 12165 95
all 12166
imp 12167 95
imp 12168 95
= 10 4388
imp 12170 95
all 12171
imp 12172 95
imp 12169 12173
spec 272 9686 4454
spec 12174 4386 12175
+ 4406 57
+ 12177 4403
s 12178
+ 12179 0
= 12180 12178
imp 12181 95
all 12182
imp 12183 95
+ 9686 57
+ 12185 4386
spec 187 12186 4454
* 174 445
+ 12188 8
+ 12189 4406
+ 12190 0
= 12191 12178
imp 12192 95
all 12193
imp 12194 95
= 12180 12190
imp 12196 95
all 12197
imp 12198 95
+ 4388 57
+ 12200 9713
s 12201
+ 12202 0
* 297 445
+ 12204 20
+ 12205 4388
= 12203 12206
imp 12207 95
all 12208
imp 12209 95
+ 12206 0
= 12211 8
imp 12212 95
all 12213
imp 12214 95
= 12203 8
imp 12216 95
all 12217
imp 12218 95
imp 12215 12219
imp 12210 12220
+ 9708 57
+ 12222 3671
s 12223
+ 12224 0
= 12225 20
imp 12226 95
all 12227
imp 12228 95
= 12225 8
imp 12230 95
all 12231
imp 12232 95
imp 114 12233
imp 12229 12234
all 12235
* 9 445
+ 12237 0
+ 12238 9686
s 12186
spec 131 12240 4454
spec 12236 12239 12241
spec 12221 12186 12242
+ 12240 1
= 12244 12239
spec 12197 1 4454
+ 12179 1
= 12247 0
+ 3321 445
+ 1883 12249
+ 61 12250
= 0 12190
= 12190 0
+ 1964 445
+ 1883 12254
+ 61 12255
+ 9769 4054
+ 54 12257
+ 12256 12258
+ 12255 12257
= 12260 12250
+ 9764 445
+ 3321 12262
+ 12263 9771
+ 3663 445
+ 3321 12265
= 12264 12266
+ 61 12263
+ 54 9771
+ 12268 12269
+ 61 12266
= 12270 12271
imp 12267 12272
imp 9778 12273
+ 9779 445
+ 3663 12275
+ 12276 9784
= 12277 8
+ 61 12276
+ 12279 9886
= 12280 9811
imp 12278 12281
imp 9778 12282
all 12283
+ 9798 445
+ 3670 12285
+ 12286 9804
= 12287 8
+ 61 12286
+ 12289 9895
= 12290 1266
imp 12288 12291
imp 9816 12292
all 12293
all 12294
+ 9817 445
+ 9802 12296
+ 12297 118
= 12298 8
+ 61 12297
+ 12300 9842
= 12301 1266
imp 12299 12302
imp 9816 12303
all 12304
all 12305
all 12306
spec 9858 12255 9871
spec 12307 12257 12308
spec 12295 57 12309
spec 12284 12250 12310
spec 12274 0 12311
mp 9778 12312 9877
+ 12254 4054
= 12314 12249
+ 12262 9770
= 12316 12265
+ 2367 12262
+ 54 9770
+ 12318 12319
+ 2367 12265
= 12320 12321
imp 12317 12322
imp 9882 12323
+ 12275 9783
= 12325 8
+ 2367 12275
+ 12327 9955
= 12328 2421
imp 12326 12329
imp 9882 12330
all 12331
+ 12285 9803
= 12333 8
+ 2367 12285
+ 12335 9964
= 12336 1266
imp 12334 12337
imp 9901 12338
all 12339
all 12340
+ 12296 118
= 12342 8
+ 2367 12296
+ 12344 9842
= 12345 1266
imp 12343 12346
imp 9901 12347
all 12348
all 12349
all 12350
spec 9929 12254 9942
spec 12351 4054 12352
spec 12341 445 12353
spec 12332 12249 12354
spec 12324 8 12355
mp 9882 12356 9948
+ 54 445
+ 12358 9999
+ 2367 445
= 12359 12360
imp 9882 12361
imp 9997 12362
= 9881 8
= 12359 2421
imp 12364 12365
imp 9997 12366
all 12367
= 12359 1266
imp 12364 12369
imp 10009 12370
all 12371
all 12372
+ 445 118
= 12374 8
+ 12358 2748
= 12376 1266
imp 12375 12377
imp 10009 12378
all 12379
all 12380
all 12381
spec 10032 445 10045
spec 12382 1 12383
spec 12373 445 12384
spec 12368 445 12385
spec 12363 20 12386
mp 9997 12387 10051
mp 9882 12388 9948
mp 12315 12357 12389
mp 12261 12313 12390
= 9686 12258
= 12238 12256
+ 447 12263
= 12189 12394
+ 12394 0
= 12190 12396
imp 11777 12397
imp 12395 12398
= 12205 8
= 12206 11
imp 10061 12401
imp 12400 12402
all 12403
* 274 445
+ 12405 118
= 12406 8
+ 12406 20
= 12408 11
imp 320 12409
imp 12407 12410
all 12411
all 12412
spec 1960 12238 4454
spec 12413 9686 12414
spec 12404 12256 12415
spec 12399 12258 12416
= 12189 0
+ 54 12255
+ 1964 1
+ 9769 12420
+ 61 12421
+ 12419 12422
+ 12255 12421
= 12424 12255
+ 12263 10086
= 12426 12263
+ 54 12263
+ 61 10086
+ 12428 12429
= 12430 12268
imp 12427 12431
imp 10200 12432
+ 12276 10095
= 12434 8
+ 54 12276
+ 12436 10558
= 12437 9811
imp 12435 12438
imp 10200 12439
all 12440
+ 12286 10107
= 12442 8
+ 54 12286
+ 12444 10565
= 12445 1266
imp 12443 12446
imp 10216 12447
all 12448
all 12449
+ 54 12297
+ 12451 10229
= 12452 1266
imp 12299 12453
imp 10216 12454
all 12455
all 12456
all 12457
spec 10244 12255 10245
spec 12458 12421 12459
spec 12450 57 12460
spec 12441 12255 12461
spec 12433 0 12462
mp 10200 12463 10251
+ 12254 12420
= 12465 12254
+ 12262 10085
= 12467 12262
+ 54 10085
+ 12318 12469
= 12470 12318
imp 12468 12471
imp 9882 12472
+ 12275 10094
= 12474 8
+ 12327 10203
= 12476 2421
imp 12475 12477
imp 9882 12478
all 12479
+ 12285 10106
= 12481 8
+ 12335 10210
= 12483 1266
imp 12482 12484
imp 9901 12485
all 12486
all 12487
spec 12351 12420 12352
spec 12488 445 12489
spec 12480 12254 12490
spec 12473 8 12491
mp 9882 12492 9948
+ 12358 10255
= 12494 12358
imp 9882 12495
imp 10254 12496
= 12494 10261
imp 12364 12498
imp 10254 12499
all 12500
= 12494 1266
imp 12364 12502
imp 10266 12503
all 12504
all 12505
+ 12358 9842
= 12507 1266
imp 12375 12508
imp 10266 12509
all 12510
all 12511
all 12512
spec 10288 445 10289
spec 12513 1 12514
spec 12506 1 12515
spec 12501 445 12516
spec 12497 20 12517
mp 10254 12518 10295
mp 9882 12519 9948
mp 12466 12493 12520
mp 12425 12464 12521
= 0 12422
= 12237 12419
+ 9769 12263
= 12188 12525
+ 12525 0
= 12189 12527
imp 110 12528
imp 12526 12529
= 12204 8
= 12205 11
imp 320 12532
imp 12531 12533
all 12534
= 12405 8
+ 12405 20
= 12537 11
imp 320 12538
imp 12536 12539
all 12540
all 12541
spec 1960 12237 4454
spec 12542 0 12543
spec 12535 12419 12544
spec 12530 12422 12545
= 12188 0
* 445 9
* 445 174
= 12549 0
+ 1964 57
+ 447 12551
+ 54 12552
* 445 12553
* 445 12552
= 12555 12255
* 445 9766
= 12557 12263
+ 54 9766
* 445 12559
= 12560 12428
imp 12558 12561
imp 10499 12562
* 445 9781
= 12564 8
* 445 10157
= 12566 10261
imp 12565 12567
imp 10499 12568
all 12569
* 445 9800
= 12571 8
* 445 10165
= 12573 1266
imp 12572 12574
imp 10517 12575
all 12576
all 12577
spec 10534 12552 10545
spec 12578 1 12579
spec 12570 12255 12580
spec 12563 0 12581
mp 10499 12582 10550
* 445 12551
= 12584 12254
* 445 9765
= 12586 12262
+ 61 9765
* 445 12588
= 12589 12318
imp 12587 12590
imp 10555 12591
* 445 9780
= 12593 8
* 445 9954
= 12595 2421
imp 12594 12596
imp 10555 12597
all 12598
* 445 9799
= 12600 8
* 445 9963
= 12602 1266
imp 12601 12603
imp 10571 12604
all 12605
all 12606
spec 10587 12551 10588
spec 12607 445 12608
spec 12599 12254 12609
spec 12592 8 12610
mp 10555 12611 10593
* 445 9998
= 12613 12358
imp 10555 12614
imp 10499 12615
= 10554 8
= 12613 10261
imp 12617 12618
imp 10499 12619
all 12620
= 12613 1266
imp 12617 12622
imp 10517 12623
all 12624
all 12625
spec 10534 57 10545
spec 12626 1 12627
spec 12621 445 12628
spec 12616 20 12629
mp 10499 12630 10550
mp 10555 12631 10593
mp 12585 12612 12632
mp 12556 12583 12633
= 9 12553
= 174 0
= 12549 2367
imp 12636 12637
imp 10647 12638
* 445 297
= 12640 65
imp 10305 12641
imp 10651 12642
all 12643
spec 10660 9 10661
spec 12644 445 12645
spec 12639 12553 12646
mp 10647 12647 10666
+ 57 8
= 10770 0
+ 9769 12551
+ 54 12651
+ 447 12420
+ 54 12653
+ 12652 12654
+ 12651 12653
= 12656 12552
+ 54 10772
+ 54 10775
+ 12658 12659
= 12660 12559
imp 10839 12661
imp 10254 12662
= 10840 8
= 10844 10261
imp 12664 12665
imp 10254 12666
all 12667
= 10852 1266
imp 10849 12669
imp 10266 12670
all 12671
all 12672
+ 10806 118
= 12674 8
+ 10859 9842
= 12676 1266
imp 12675 12677
imp 10266 12678
all 12679
all 12680
all 12681
spec 10288 12651 10289
spec 12682 12653 12683
spec 12673 1 12684
spec 12668 12552 12685
spec 12663 0 12686
mp 10254 12687 10295
+ 12551 12420
= 12689 12551
+ 54 9765
+ 61 10085
+ 12691 12692
= 12693 12588
imp 10884 12694
imp 10200 12695
= 10885 8
= 10889 9811
imp 12697 12698
imp 10200 12699
all 12700
= 10897 1266
imp 10894 12702
imp 10216 12703
all 12704
all 12705
+ 9818 118
= 12707 8
+ 10904 10229
= 12709 1266
imp 12708 12710
imp 10216 12711
all 12712
all 12713
all 12714
spec 10244 12551 10245
spec 12715 12420 12716
spec 12706 57 12717
spec 12701 12551 12718
spec 12696 8 12719
mp 10200 12720 10251
spec 10929 20 10949
mp 10254 12722 10295
mp 9778 12723 9877
mp 12690 12721 12724
mp 12657 12688 12725
= 8 12654
= 57 12652
+ 10773 0
= 10770 12729
imp 320 12730
imp 10980 12731
= 10015 11
imp 2433 12733
imp 10964 12734
all 12735
spec 10975 8 10976
spec 12736 12652 12737
spec 12732 12654 12738
= 57 12651
spec 10984 12651 10986
= 57 12551
spec 10990 12551 10996
spec 11000 57 11006
mp 8403 12744 8643
mp 12742 12743 12745
mp 12740 12741 12746
mp 12728 12739 12747
= 0 10776
= 10776 0
+ 1 12653
= 11031 5
= 10775 0
+ 8 12420
= 11038 28
= 10085 0
= 10085 2
refl 12420
law 12758
subst 12757 1964 1 10701 12759
subst 12756 10253 1 10685 12760
refl 12754
law 12762
subst 12755 12420 1 12761 12763
+ 0 10085
= 10775 12765
refl 12653
law 12767
subst 12766 447 8 10712 12768
subst 12753 12754 10677 12764 12769
subst 12753 10677 8 10679 12770
refl 12751
law 12772
subst 12752 12653 8 12771 12773
+ 0 10775
= 10776 12775
refl 12654
law 12777
subst 12776 54 1 10723 12778
subst 12750 12751 10671 12774 12779
subst 12750 10671 8 10672 12780
subst 12749 12654 8 12781 12778
mp 12727 12748 12782
subst 12650 12655 12553 12726 12783
spec 1962 8 4454
subst 12636 12649 12553 12784 12785
mp 12635 12648 12786
subst 12550 12554 12419 12634 12787
* 174 0
* 0 174
= 12789 12790
spec 72 9 4454
spec 12791 445 12792
subst 12547 12548 12419 12788 12793
mp 12524 12546 12794
= 0 10493
= 10493 0
+ 0 12421
= 10680 11
= 10086 0
+ 1 12420
= 10686 5
refl 12801
law 12803
subst 12802 12420 1 12761 12804
= 10086 12765
refl 12421
law 12807
subst 12806 9769 1 10749 12808
subst 12800 12801 10253 12805 12809
subst 12800 10253 1 10685 12810
refl 12798
law 12812
subst 12799 12421 1 12811 12813
+ 0 10086
= 10493 12815
refl 12422
law 12817
subst 12816 61 0 10760 12818
subst 12797 12798 2 12814 12819
subst 12797 2 0 10737 12820
subst 12796 12422 0 12821 12818
mp 12523 12795 12822
subst 12418 12423 12256 12522 12823
mp 12393 12417 12824
= 3663 0
+ 4069 1
+ 9769 12827
+ 54 12828
* 445 12829
* 445 12828
= 12831 12257
+ 54 11081
* 445 12833
= 12834 12269
imp 11126 12835
imp 10499 12836
= 11127 8
= 11130 10261
imp 12838 12839
imp 10499 12840
all 12841
= 11137 1266
imp 11135 12843
imp 10517 12844
all 12845
all 12846
spec 10534 12828 10545
spec 12847 1 12848
spec 12842 12257 12849
spec 12837 0 12850
mp 10499 12851 10550
* 445 12827
= 12853 4054
+ 54 11080
* 445 12855
= 12856 12319
imp 11157 12857
imp 10499 12858
= 11158 8
= 11161 10261
imp 12860 12861
imp 10499 12862
all 12863
= 11168 1266
imp 11166 12865
imp 10517 12866
all 12867
all 12868
spec 10534 12827 10545
spec 12869 1 12870
spec 12864 4054 12871
spec 12859 8 12872
mp 10499 12873 10550
spec 11191 20 11203
mp 10555 12875 10593
mp 10499 12876 10550
mp 12854 12874 12877
mp 12832 12852 12878
= 20 12829
= 3663 2367
imp 2433 12881
imp 10647 12882
= 3670 65
imp 10965 12884
imp 10651 12885
all 12886
spec 10660 20 10661
spec 12887 445 12888
spec 12883 12829 12889
mp 10647 12890 10666
= 0 11082
= 11082 0
+ 1 12828
= 11231 5
= 11081 0
+ 1 12827
= 11235 5
= 11080 0
= 11080 2
refl 12827
law 12901
subst 12900 4069 20 11045 12902
subst 12899 11035 20 11037 12903
refl 12897
law 12905
subst 12898 12827 20 12904 12906
+ 0 11080
= 11081 12908
refl 12828
law 12910
subst 12909 9769 1 10749 12911
subst 12896 12897 11025 12907 12912
subst 12896 11025 20 11026 12913
refl 12894
law 12915
subst 12895 12828 20 12914 12916
+ 0 11081
= 11082 12918
refl 12829
law 12920
subst 12919 54 1 10723 12921
subst 12893 12894 11025 12917 12922
subst 12893 11025 20 11026 12923
subst 12892 12829 20 12924 12921
mp 12880 12891 12925
subst 12826 12830 12258 12879 12926
= 704 650
spec 72 20 4454
spec 12928 445 12929
subst 11777 3321 12258 12927 12930
mp 12392 12825 12931
subst 12253 12259 12251 12391 12932
refl 12239
law 12934
subst 12252 12239 12251 12933 12935
+ 54 12421
+ 12251 12937
+ 12250 12421
= 12939 12250
+ 12266 10086
= 12941 12266
+ 54 10086
+ 12271 12943
= 12944 12271
imp 12942 12945
imp 9778 12946
+ 3670 445
+ 3663 12948
+ 12949 10095
= 12950 8
+ 61 12949
+ 12952 10382
= 12953 9811
imp 12951 12954
imp 9778 12955
all 12956
+ 9802 445
+ 3670 12958
+ 12959 10107
= 12960 8
+ 61 12959
+ 12962 10389
= 12963 1266
imp 12961 12964
imp 9816 12965
all 12966
all 12967
+ 9821 445
+ 9802 12969
+ 12970 118
= 12971 8
+ 61 12970
+ 12973 9842
= 12974 1266
imp 12972 12975
imp 9816 12976
all 12977
all 12978
all 12979
spec 9858 12250 9871
spec 12980 12421 12981
spec 12968 57 12982
spec 12957 12250 12983
spec 12947 0 12984
mp 9778 12985 9877
+ 12249 12420
= 12987 12249
+ 12265 10085
= 12989 12265
+ 12321 12469
= 12991 12321
imp 12990 12992
imp 9882 12993
+ 12948 10094
= 12995 8
+ 2367 12948
+ 12997 10203
= 12998 2421
imp 12996 12999
imp 9882 13000
all 13001
+ 12958 10106
= 13003 8
+ 2367 12958
+ 13005 10210
= 13006 1266
imp 13004 13007
imp 9901 13008
all 13009
all 13010
+ 12969 118
= 13012 8
+ 2367 12969
+ 13014 9842
= 13015 1266
imp 13013 13016
imp 9901 13017
all 13018
all 13019
all 13020
spec 9929 12249 9942
spec 13021 12420 13022
spec 13011 445 13023
spec 13002 12249 13024
spec 12994 8 13025
mp 9882 13026 9948
+ 12360 10255
= 13028 12360
imp 9882 13029
imp 9882 13030
= 13028 2421
imp 12364 13032
imp 9882 13033
all 13034
= 13028 1266
imp 12364 13036
imp 9901 13037
all 13038
all 13039
+ 12360 9842
= 13041 1266
imp 12375 13042
imp 9901 13043
all 13044
all 13045
all 13046
spec 9929 445 9942
spec 13047 1 13048
spec 13040 445 13049
spec 13035 445 13050
spec 13031 20 13051
mp 9882 13052 9948
mp 9882 13053 9948
mp 12988 13027 13054
mp 12940 12986 13055
= 1 12937
= 12240 12251
+ 447 12266
= 12179 13059
+ 13059 0
= 12247 13061
imp 2637 13062
imp 13060 13063
= 12202 8
+ 12202 1
= 13066 11
imp 2637 13067
imp 13065 13068
all 13069
= 12224 8
+ 12224 20
= 13072 11
imp 320 13073
imp 13071 13074
all 13075
all 13076
spec 1960 12240 4454
spec 13077 1 13078
spec 13070 12251 13079
spec 13064 12937 13080
= 12179 0
+ 57 12186
+ 57 12178
= 13084 0
+ 3321 57
+ 1883 13086
+ 61 13087
+ 12652 13088
+ 12651 13087
= 13090 12250
+ 3321 9758
+ 10772 13092
= 13093 12266
+ 61 13092
+ 12658 13095
= 13096 12271
imp 13094 13097
imp 10200 13098
+ 3663 9787
+ 10781 13100
= 13101 8
+ 61 13100
+ 10842 13103
= 13104 9811
imp 13102 13105
imp 10200 13106
all 13107
+ 3670 11302
+ 10793 13109
= 13110 8
+ 61 13109
+ 10850 13112
= 13113 1266
imp 13111 13114
imp 10216 13115
all 13116
all 13117
+ 10859 10229
= 13119 1266
imp 12675 13120
imp 10216 13121
all 13122
all 13123
all 13124
spec 10244 12651 10245
spec 13125 13087 13126
spec 13118 57 13127
spec 13108 12250 13128
spec 13099 0 13129
mp 10200 13130 10251
+ 12551 13086
= 13132 12249
+ 9765 9758
= 13134 12265
+ 2367 9758
+ 12691 13136
= 13137 12321
imp 13135 13138
imp 9997 13139
+ 9780 9787
= 13141 8
+ 2367 9787
+ 10887 13143
= 13144 2421
imp 13142 13145
imp 9997 13146
all 13147
+ 9799 11302
= 13149 8
+ 2367 11302
+ 10895 13151
= 13152 1266
imp 13150 13153
imp 10009 13154
all 13155
all 13156
+ 10904 2748
= 13158 1266
imp 12708 13159
imp 10009 13160
all 13161
all 13162
all 13163
spec 10032 12551 10045
spec 13164 13086 13165
spec 13157 445 13166
spec 13148 12249 13167
spec 13140 8 13168
mp 9997 13169 10051
+ 57 57
= 13171 445
+ 9998 4206
= 13173 12360
imp 13172 13174
imp 9997 13175
= 13171 8
= 13173 2421
imp 13177 13178
imp 9997 13179
all 13180
= 13173 1266
imp 13177 13182
imp 10009 13183
all 13184
all 13185
spec 10023 57 10046
spec 13186 445 13187
spec 13181 445 13188
spec 13176 20 13189
mp 9997 13190 10051
= 13171 0
s 9777
= 13193 199
refl 13193
law 13195
subst 13194 9777 57 9877 13196
addS 57 1
law 13198
subst 13192 13193 445 13197 13199
mp 13172 13191 13200
mp 13133 13170 13201
mp 13091 13131 13202
= 12186 13088
= 12178 0
= 13084 12729
imp 13205 13206
imp 10980 13207
= 12201 0
+ 57 12201
= 13210 11
imp 13209 13211
imp 10964 13212
all 13213
spec 10975 12186 10976
spec 13214 12652 13215
spec 13208 13088 13216
mp 12728 13217 12747
+ 9769 13086
+ 54 13219
+ 1883 12420
+ 61 13221
+ 13220 13222
+ 13219 13221
= 13224 13087
+ 1964 9758
+ 3321 10085
+ 13226 13227
= 13228 13092
+ 54 13226
+ 61 13227
+ 13230 13231
= 13232 13095
imp 13229 13233
imp 10200 13234
+ 9764 9787
+ 3663 10094
+ 13236 13237
= 13238 8
+ 54 13236
+ 61 13237
+ 13240 13241
= 13242 9811
imp 13239 13243
imp 10200 13244
all 13245
+ 9779 11302
+ 3670 10106
+ 13247 13248
= 13249 8
+ 54 13247
+ 61 13248
+ 13251 13252
= 13253 1266
imp 13250 13254
imp 10216 13255
all 13256
all 13257
+ 9798 11313
+ 13259 118
= 13260 8
+ 54 13259
+ 13262 10229
= 13263 1266
imp 13261 13264
imp 10216 13265
all 13266
all 13267
all 13268
spec 10244 13219 10245
spec 13269 13221 13270
spec 13258 57 13271
spec 13246 13087 13272
spec 13235 0 13273
mp 10200 13274 10251
+ 13086 12420
= 13276 13086
+ 54 9758
+ 2367 10085
+ 13278 13279
= 13280 13136
imp 11386 13281
imp 9997 13282
= 11387 8
+ 54 9787
+ 2367 10094
+ 13285 13286
= 13287 2421
imp 13284 13288
imp 9997 13289
all 13290
+ 54 11302
+ 2367 10106
+ 13292 13293
= 13294 1266
imp 11394 13295
imp 10009 13296
all 13297
all 13298
+ 11313 118
= 13300 8
+ 54 11313
+ 13302 2748
= 13303 1266
imp 13301 13304
imp 10009 13305
all 13306
all 13307
all 13308
spec 10032 13086 10045
spec 13309 12420 13310
spec 13299 445 13311
spec 13291 13086 13312
spec 13283 8 13313
mp 9997 13314 10051
spec 11429 20 11449
mp 9882 13316 9948
mp 9778 13317 9877
mp 13277 13315 13318
mp 13225 13275 13319
= 4386 13222
= 12185 13220
+ 9769 13226
= 12177 13323
+ 13323 0
= 12178 13325
imp 10327 13326
imp 13324 13327
= 12200 8
= 9713 0
= 12201 11
imp 13330 13331
imp 13329 13332
all 13333
= 12222 8
+ 12222 20
= 13336 11
imp 320 13337
imp 13335 13338
all 13339
all 13340
spec 1960 12185 4454
spec 13341 4386 13342
spec 13334 13220 13343
spec 13328 13222 13344
= 12177 0
+ 12258 12652
+ 12257 12651
= 13348 13219
+ 9771 10772
= 13350 13226
+ 12269 12658
= 13352 13230
imp 13351 13353
imp 10254 13354
+ 9784 10781
= 13356 8
+ 9886 10842
= 13358 10261
imp 13357 13359
imp 10254 13360
all 13361
+ 9804 10793
= 13363 8
+ 9895 10850
= 13365 1266
imp 13364 13366
imp 10266 13367
all 13368
all 13369
+ 9823 118
= 13371 8
+ 9905 9842
= 13373 1266
imp 13372 13374
imp 10266 13375
all 13376
all 13377
all 13378
spec 10288 12257 10289
spec 13379 12651 13380
spec 13370 1 13381
spec 13362 13219 13382
spec 13355 0 13383
mp 10254 13384 10295
+ 4054 12551
= 13386 13086
+ 9770 9765
= 13388 9758
+ 12319 12691
= 13390 13278
imp 13389 13391
imp 10254 13392
+ 9783 9780
= 13394 8
+ 9955 10887
= 13396 10261
imp 13395 13397
imp 10254 13398
all 13399
+ 9803 9799
= 13401 8
+ 9964 10895
= 13403 1266
imp 13402 13404
imp 10266 13405
all 13406
all 13407
+ 9822 118
= 13409 8
+ 9973 9842
= 13411 1266
imp 13410 13412
imp 10266 13413
all 13414
all 13415
all 13416
spec 10288 4054 10289
spec 13417 12551 13418
spec 13408 1 13419
spec 13400 13086 13420
spec 13393 8 13421
mp 10254 13422 10295
+ 9999 9998
= 13424 4206
imp 10200 13425
imp 9882 13426
= 13424 2421
imp 10260 13428
imp 9882 13429
all 13430
= 13424 1266
imp 10260 13432
imp 9901 13433
all 13434
all 13435
spec 11756 57 11757
spec 13436 445 13437
spec 13431 57 13438
spec 13427 20 13439
mp 9882 13440 9948
mp 10200 13441 10251
mp 13387 13423 13442
mp 13349 13385 13443
= 4406 9772
+ 9772 0
= 12177 13446
imp 10981 13447
imp 13445 13448
= 4388 8
= 12200 11
imp 10981 13451
imp 13450 13452
all 13453
= 9708 8
+ 9708 20
= 13456 11
imp 320 13457
imp 13455 13458
all 13459
all 13460
spec 1960 9686 4454
spec 13461 57 13462
spec 13454 12258 13463
spec 13449 12652 13464
mp 12392 13465 12931
mp 12728 13466 12747
subst 13346 13347 13220 13444 13467
mp 13322 13345 13468
+ 54 13221
+ 13470 12422
+ 13221 12421
= 13472 13221
+ 13227 10086
= 13474 13227
+ 54 13227
+ 13476 12429
= 13477 13231
imp 13475 13478
imp 10200 13479
+ 13237 10095
= 13481 8
+ 54 13237
+ 13483 10558
= 13484 9811
imp 13482 13485
imp 10200 13486
all 13487
+ 13248 10107
= 13489 8
+ 54 13248
+ 13491 10565
= 13492 1266
imp 13490 13493
imp 10216 13494
all 13495
all 13496
+ 9802 10119
+ 13498 118
= 13499 8
+ 54 13498
+ 13501 10229
= 13502 1266
imp 13500 13503
imp 10216 13504
all 13505
all 13506
all 13507
spec 10244 13221 10245
spec 13508 12421 13509
spec 13497 57 13510
spec 13488 13221 13511
spec 13480 0 13512
mp 10200 13513 10251
+ 12420 12420
= 13515 12420
+ 13279 12469
= 13517 13279
imp 10410 13518
imp 9882 13519
= 10411 8
+ 13286 10203
= 13522 2421
imp 13521 13523
imp 9882 13524
all 13525
+ 13293 10210
= 13527 1266
imp 10418 13528
imp 9901 13529
all 13530
all 13531
+ 10119 118
= 13533 8
+ 2367 10119
+ 13535 9842
= 13536 1266
imp 13534 13537
imp 9901 13538
all 13539
all 13540
all 13541
spec 9929 12420 9942
spec 13542 12420 13543
spec 13532 445 13544
spec 13526 12420 13545
spec 13520 8 13546
mp 9882 13547 9948
spec 10448 20 10461
mp 10254 13549 10295
mp 10254 13550 10295
mp 13516 13548 13551
mp 13473 13514 13552
= 1883 13470
+ 9769 13227
= 3321 13555
+ 13555 0
= 4403 13557
imp 110 13558
imp 13556 13559
spec 10480 13470 10489
spec 13560 12422 13561
* 445 12654
* 445 12653
= 13564 13221
* 445 10775
= 13566 13227
* 445 12659
= 13568 13476
imp 13567 13569
imp 10499 13570
* 445 10783
= 13572 8
* 445 10843
= 13574 10261
imp 13573 13575
imp 10499 13576
all 13577
* 445 10795
= 13579 8
* 445 10851
= 13581 1266
imp 13580 13582
imp 10517 13583
all 13584
all 13585
spec 10534 12653 10545
spec 13586 1 13587
spec 13578 13221 13588
spec 13571 0 13589
mp 10499 13590 10550
* 445 12420
= 13592 12420
* 445 12692
= 13594 13279
imp 10596 13595
imp 10555 13596
= 10597 8
* 445 10888
= 13599 2421
imp 13598 13600
imp 10555 13601
all 13602
* 445 10896
= 13604 1266
imp 10604 13605
imp 10571 13606
all 13607
all 13608
spec 10587 12420 10588
spec 13609 445 13610
spec 13603 12420 13611
spec 13597 8 13612
mp 10555 13613 10593
spec 10626 20 10639
mp 10499 13615 10550
mp 10499 13616 10550
mp 13593 13614 13617
mp 13565 13591 13618
spec 10650 12654 10663
mp 10647 13620 10666
mp 12727 13621 12782
subst 10492 13563 13470 13619 13622
mp 13554 13562 13623
mp 12523 13624 12822
subst 10327 13471 13222 13553 13625
mp 13321 13469 13626
subst 13205 13223 13088 13320 13627
mp 13204 13218 13628
subst 13085 13089 12251 13203 13629
spec 1962 12186 4454
subst 13082 13083 12251 13630 13631
mp 13058 13081 13632
= 1 12421
= 1 10982
imp 2637 13635
spec 1968 1 10985
spec 13636 12421 13637
= 1 12420
= 1 1965
imp 2637 13640
spec 10994 1 10995
spec 13641 12420 13642
= 1 10991
imp 2637 13644
spec 11004 1 11005
spec 13645 1 13646
mp 1638 13647 5636
mp 13639 13643 13648
mp 13634 13638 13649
mp 13057 13633 13650
subst 12248 12938 12251 13056 13651
subst 12248 12251 12239 12936 13652
mp 12245 12246 13653
intro 13654
mp 12199 12243 13655
+ 12189 0
= 13657 12177
imp 13658 95
all 13659
imp 13660 95
+ 12205 0
= 13662 12200
imp 13663 95
all 13664
imp 13665 95
+ 12200 8
= 12211 13667
imp 13668 95
all 13669
imp 13670 95
imp 12168 13671
imp 13666 13672
+ 12406 0
= 13674 12222
imp 13675 95
all 13676
imp 13677 95
+ 12408 0
+ 12222 8
= 13679 13680
imp 13681 95
all 13682
imp 13683 95
imp 114 13684
imp 13678 13685
all 13686
* 277 445
+ 13688 133
+ 13689 0
= 13690 118
imp 13691 95
all 13692
imp 13693 95
+ 13689 20
+ 13695 0
= 13696 141
imp 13697 95
all 13698
imp 13699 95
imp 114 13700
imp 13694 13701
all 13702
all 13703
spec 150 12238 4454
spec 13704 12185 13705
spec 13687 9686 13706
spec 13673 4386 13707
+ 12188 0
= 13709 4406
imp 13710 95
all 13711
imp 13712 95
+ 12204 0
= 13714 4388
imp 13715 95
all 13716
imp 13717 95
+ 4388 8
= 13662 13719
imp 13720 95
all 13721
imp 13722 95
imp 114 13723
imp 13718 13724
+ 12405 0
= 13726 9708
imp 13727 95
all 13728
imp 13729 95
+ 12537 0
+ 9708 8
= 13731 13732
imp 13733 95
all 13734
imp 13735 95
imp 114 13736
imp 13730 13737
all 13738
+ 13688 0
= 13740 118
imp 13741 95
all 13742
imp 13743 95
+ 13688 20
+ 13745 0
= 13746 141
imp 13747 95
all 13748
imp 13749 95
imp 114 13750
imp 13744 13751
all 13752
all 13753
spec 150 12237 4454
spec 13754 9686 13755
spec 13739 0 13756
spec 13725 57 13757
= 298 133
imp 13759 95
all 13760
imp 13761 95
= 13714 313
imp 13763 95
all 13764
imp 13765 95
imp 1767 13766
imp 13762 13767
= 275 276
imp 13769 95
all 13770
imp 13771 95
* 274 20
+ 13773 0
* 276 8
= 13774 13775
imp 13776 95
all 13777
imp 13778 95
imp 114 13779
imp 13772 13780
all 13781
= 1495 118
imp 13783 95
all 13784
imp 13785 95
* 277 20
+ 13787 0
= 13788 154
imp 13789 95
all 13790
imp 13791 95
imp 114 13792
imp 13786 13793
all 13794
all 13795
spec 163 9 4454
spec 13796 20 13797
spec 13782 445 13798
spec 13768 445 13799
mp 1043 13800 4454
mp 2551 13801 12145
mp 13713 13758 13802
mp 1810 13803 4454
mp 13661 13708 13804
mp 12163 13805 4454
mp 12195 13656 13806
mp 12184 12187 13807
intro 13808
mp 12164 12176 13809
intro 13810
intro 13811
gen 13812
gen 13813
gen 13814
mp 4415 4454 13815
= 8 8
imp 231 13817
= 1285 20
imp 13819 95
all 13820
imp 13821 95
imp 13822 95
imp 1043 13823
imp 13824 95
imp 238 13825
imp 13826 95
imp 13818 13827
imp 13828 95
imp 1445 8729
+ 1981 20
= 13831 118
imp 13832 95
all 13833
imp 13834 95
imp 13835 95
imp 4396 13836
imp 13837 95
imp 768 13838
imp 13839 95
imp 13830 13840
imp 13841 95
imp 1445 1264
+ 1981 8
= 13844 118
imp 13845 95
all 13846
imp 13847 95
imp 13848 95
imp 242 13849
imp 13850 95
imp 768 13851
imp 13852 95
imp 13843 13853
imp 13854 95
imp 13855 110
imp 13842 13856
imp 2122 1283
+ 1999 20
= 13859 133
imp 13860 95
all 13861
imp 13862 95
imp 13863 95
imp 892 13864
imp 13865 95
imp 1425 13866
imp 13867 95
imp 13858 13868
imp 13869 95
imp 2122 1245
+ 1999 8
= 13872 133
imp 13873 95
all 13874
imp 13875 95
imp 13876 95
imp 312 13877
imp 13878 95
imp 1425 13879
imp 13880 95
imp 13871 13881
imp 13882 95
imp 13883 110
imp 13870 13884
all 13885
imp 231 3027
= 1285 276
imp 13888 95
all 13889
imp 13890 95
imp 13891 95
imp 1043 13892
imp 13893 95
imp 238 13894
imp 13895 95
imp 13887 13896
imp 13897 95
imp 231 3269
= 1247 276
imp 13900 95
all 13901
imp 13902 95
imp 13903 95
imp 225 13904
imp 13905 95
imp 238 13906
imp 13907 95
imp 13899 13908
imp 13909 95
imp 13910 110
imp 13898 13911
all 13912
all 13913
spec 1301 8 4454
spec 13914 20 13915
spec 13886 0 13916
spec 13857 8 13917
mp 4427 13918 4454
refl 8
law 13920
intro 13921
mp 13818 4454 13922
mp 1043 4454 4454
* 20 1
+ 13925 8
= 13926 8
spec 13820 1 4454
* 118 1
+ 13929 20
= 13930 0
= 13930 45
mul0 20
law 13933
refl 13926
law 13935
subst 13932 13925 1 13934 13936
subst 13931 10671 8 10672 13937
mp 13927 13928 13938
intro 13939
mp 13822 13924 13940
intro 13941
intro 13942
mp 13826 13923 13943
intro 13944
mp 13829 13919 13945
intro 13946
intro 13947
gen 13948
gen 13949
gen 13950
mp 4432 13816 13951
intro 13952
mp 4435 12158 13953
intro 13954
mp 4438 9675 13955
intro 13956
mp 4441 9568 13957
intro 13958
mp 4444 8653 13959
intro 13960
mp 4447 8402 13961
intro 13962
mp 4450 4550 13963
intro 13964
mp 4453 4454 13965
+ 1883 57
= 13967 0
= 9758 199
refl 118
law 13970
subst 3269 118 4054 4454 13971
= 9758 0
+ 20 20
+ 57 13974
s 4054
s 9770
= 0 13977
= 13977 0
+ 13974 57
+ 118 118
+ 13981 57
= 13982 0
+ 20 10770
+ 118 234
+ 57 119
= 13985 13986
+ 133 11
+ 8 134
= 13988 13989
all 13990
spec 37 20 4454
spec 13991 57 13992
spec 13987 20 13993
+ 20 4143
+ 118 4156
= 13996 119
+ 0 118
= 119 13998
spec 18 20 4454
spec 13999 57 14000
refl 13995
law 14002
subst 13997 4143 10770 14001 14003
+ 13981 0
+ 118 119
= 14005 14006
+ 12055 0
= 14008 13988
all 14009
spec 26 20 4454
spec 14010 20 14011
spec 14007 57 14012
subst 13983 13995 13984 14004 14013
subst 13983 13984 13975 13994 14014
s 13974
= 0 13982
+ 13974 1
s 14018
+ 13981 1
s 14020
= 14021 199
add0 13974
law 14023
refl 14019
law 14025
subst 14022 14018 13974 14024 14026
addS 13974 1
law 14028
subst 13983 14019 14016 14027 14029
refl 13980
law 14031
subst 14017 13980 14016 14030 14032
= 13977 199
= 9770 0
= 9770 2
* 13171 20
* 13171 118
= 14038 0
+ 4069 4069
+ 5226 5226
= 14041 0
+ 20 4069
+ 118 5226
= 14044 119
refl 14043
law 14046
subst 14045 4069 20 11045 14047
+ 0 5226
= 14041 14049
refl 14040
law 14051
subst 14050 4069 20 11045 14052
subst 14042 14043 13974 14048 14053
* 13171 0
+ 61 61
= 14055 14056
* 12649 0
+ 61 65
= 14058 14059
all 14060
spec 86 57 4454
spec 14061 57 14062
spec 14057 20 14063
subst 14039 14040 13974 14054 14064
= 3663 650
= 0 13171
add0 57
law 14068
subst 13194 9777 57 14069 13196
subst 13192 13193 445 14070 13199
refl 13171
law 14072
subst 14067 13171 445 14071 14073
refl 3321
law 14075
subst 14066 445 13171 14074 14076
subst 12826 14037 13974 14065 14077
refl 4054
law 14079
subst 14036 3321 13974 14078 14080
subst 14035 14018 13974 14024 14081
refl 13976
law 14083
subst 14034 4054 13974 14082 14084
subst 13979 14016 13980 14033 14085
subst 13979 13980 13975 14015 14086
subst 13978 13976 13975 14087 14084
+ 0 57
= 9758 14089
refl 13086
law 14091
subst 14090 3321 13974 14078 14092
subst 13973 13980 13975 14015 14093
subst 13973 13975 13976 14088 14094
subst 13969 4054 118 13972 14095
= 4206 9758
imp 2985 4118
imp 2963 14098
all 14099
all 14100
all 14101
all 14102
all 14103
all 14104
all 14105
all 14106
imp 8403 1245
imp 14107 14108
spec 9573 20 9667
spec 14109 0 14110
mp 4128 14111 4454
mp 8403 14112 8643
refl 0
law 14114
subst 2415 0 20 14113 14115
subst 14097 20 0 14116 14092
subst 13968 13086 297 14096 14117
imp 3293 3293
imp 1638 14119
imp 8403 8403
imp 1638 14121
= 1 57
imp 3293 8403
imp 14123 14124
imp 8403 3293
imp 14123 14126
imp 14127 95
imp 14125 14128
imp 14129 95
imp 14130 95
imp 14122 14131
imp 14132 95
imp 14133 95
imp 14120 14134
imp 14135 95
+ 3557 1
= 2974 14137
imp 14138 95
imp 2972 14139
imp 14140 95
imp 14141 95
all 14142
imp 14143 95
imp 2968 14144
imp 14145 95
imp 2964 14146
imp 14147 95
+ 10498 57
= 2988 14149
imp 14150 95
imp 2972 14151
imp 14152 95
imp 14153 95
all 14154
imp 14155 95
imp 2968 14156
imp 14157 95
imp 2986 14158
imp 14159 95
imp 14160 4105
imp 14148 14161
imp 2963 14162
all 14163
all 14164
all 14165
all 14166
all 14167
all 14168
all 14169
all 14170
= 5 57
imp 14172 95
all 14173
imp 14174 95
imp 3186 4105
imp 2985 14176
imp 2963 14177
all 14178
all 14179
all 14180
all 14181
all 14182
all 14183
all 14184
all 14185
+ 3993 1
= 2974 14187
imp 14188 95
imp 2972 14189
imp 14190 95
imp 14191 95
all 14192
imp 14193 95
imp 2968 14194
imp 14195 95
imp 2964 14196
imp 14197 95
imp 14160 4275
imp 14198 14199
imp 2963 14200
all 14201
all 14202
all 14203
all 14204
all 14205
all 14206
all 14207
all 14208
imp 1638 3294
imp 8403 514
imp 1638 14211
imp 3293 514
imp 14123 14213
imp 8403 197
imp 14123 14215
imp 14216 95
imp 14214 14217
imp 14218 95
imp 14219 95
imp 14212 14220
imp 14221 95
imp 14222 95
imp 14210 14223
imp 14224 95
= 20 4386
imp 14225 14226
imp 1638 14227
imp 14209 14228
imp 14186 14229
imp 1810 14230
imp 3298 14231
imp 14175 14232
imp 3186 4275
imp 8414 14234
imp 2963 14235
all 14236
all 14237
all 14238
all 14239
all 14240
all 14241
all 14242
all 14243
* 445 2315
+ 14245 1
= 2974 14246
imp 14247 95
imp 2972 14248
imp 14249 95
imp 14250 95
all 14251
imp 14252 95
imp 2968 14253
imp 14254 95
imp 2964 14255
imp 14256 95
+ 10498 1447
= 2988 14258
imp 14259 95
imp 2972 14260
imp 14261 95
imp 14262 95
all 14263
imp 14264 95
imp 2968 14265
imp 14266 95
imp 2986 14267
imp 14268 95
imp 14269 4230
imp 14257 14270
imp 2963 14271
all 14272
all 14273
all 14274
all 14275
all 14276
all 14277
all 14278
all 14279
imp 1638 1235
imp 1638 4075
imp 14123 4079
imp 14123 4083
imp 14284 95
imp 14283 14285
imp 14286 95
imp 14287 95
imp 14282 14288
imp 14289 95
imp 14290 95
imp 14281 14291
imp 14292 95
+ 3321 0
= 118 14294
imp 14293 14295
imp 1638 14296
imp 14280 14297
imp 14244 14298
imp 1810 14299
imp 1637 14300
imp 14175 14301
all 14302
imp 3186 4230
imp 4252 14304
imp 2963 14305
all 14306
all 14307
all 14308
all 14309
all 14310
all 14311
all 14312
all 14313
+ 3443 2145
= 2974 14315
imp 14316 95
imp 2972 14317
imp 14318 95
imp 14319 95
all 14320
imp 14321 95
imp 2968 14322
imp 14323 95
imp 2964 14324
imp 14325 95
imp 3371 4104
imp 14269 14327
imp 14326 14328
imp 2963 14329
all 14330
all 14331
all 14332
all 14333
all 14334
all 14335
all 14336
all 14337
+ 3663 0
= 133 14339
imp 5467 14340
imp 1638 14341
imp 14338 14342
imp 14314 14343
imp 1810 14344
imp 1637 14345
imp 1314 14346
all 14347
all 14348
imp 3186 14327
imp 3349 14350
imp 2963 14351
all 14352
all 14353
all 14354
all 14355
all 14356
all 14357
all 14358
all 14359
imp 3442 14270
imp 2963 14361
all 14362
all 14363
all 14364
all 14365
all 14366
all 14367
all 14368
all 14369
imp 5467 4035
imp 1638 14371
imp 14370 14372
imp 14360 14373
imp 1810 14374
imp 1637 14375
imp 1314 14376
all 14377
all 14378
all 14379
imp 3810 14350
imp 2963 14381
all 14382
all 14383
all 14384
all 14385
all 14386
all 14387
all 14388
all 14389
+ 3887 2145
= 2974 14391
imp 14392 95
imp 2972 14393
imp 14394 95
imp 14395 95
all 14396
imp 14397 95
imp 2968 14398
imp 14399 95
imp 2964 14400
imp 14401 95
imp 14402 14270
imp 2963 14403
all 14404
all 14405
all 14406
all 14407
all 14408
all 14409
all 14410
all 14411
imp 14412 14372
imp 14390 14413
imp 1810 14414
imp 1637 14415
imp 1314 14416
all 14417
all 14418
all 14419
all 14420
= 2974 3372
imp 14422 95
imp 2972 14423
imp 14424 95
imp 14425 95
all 14426
imp 14427 95
imp 2968 14428
imp 14429 95
imp 2964 14430
imp 14431 95
imp 3360 14327
imp 14432 14433
imp 2963 14434
all 14435
all 14436
all 14437
all 14438
all 14439
all 14440
all 14441
all 14442
* 445 3372
+ 14444 2145
= 2974 14445
imp 14446 95
imp 2972 14447
imp 14448 95
imp 14449 95
all 14450
imp 14451 95
imp 2968 14452
imp 14453 95
imp 2964 14454
imp 14455 95
imp 3455 4230
imp 14456 14457
imp 2963 14458
all 14459
all 14460
all 14461
all 14462
all 14463
all 14464
all 14465
all 14466
imp 14467 14372
imp 14443 14468
imp 1810 14469
imp 1637 14470
imp 1314 14471
all 14472
all 14473
all 14474
all 14475
all 14476
imp 3349 14433
imp 2963 14478
all 14479
all 14480
all 14481
all 14482
all 14483
all 14484
all 14485
all 14486
imp 3442 14457
imp 2963 14488
all 14489
all 14490
all 14491
all 14492
all 14493
all 14494
all 14495
all 14496
imp 14497 14372
imp 14487 14498
imp 1810 14499
imp 1637 14500
imp 1314 14501
all 14502
all 14503
all 14504
all 14505
all 14506
all 14507
imp 4082 3400
imp 14509 95
imp 14510 95
imp 4078 14511
imp 14512 95
imp 14513 95
imp 4074 14514
imp 14515 95
imp 14516 95
imp 4071 14517
imp 14518 95
imp 14519 95
imp 4068 14520
imp 14521 95
imp 3051 14522
imp 3039 14523
imp 3026 14524
imp 3371 14525
imp 3360 14526
imp 3349 14527
imp 2963 14528
all 14529
all 14530
all 14531
all 14532
all 14533
all 14534
all 14535
all 14536
imp 3466 14525
imp 3455 14538
imp 3442 14539
imp 2963 14540
all 14541
all 14542
all 14543
all 14544
all 14545
all 14546
all 14547
all 14548
imp 4080 3486
imp 14550 95
imp 14551 95
imp 4076 14552
imp 14553 95
imp 14554 95
imp 4072 14555
imp 14556 95
imp 14557 4035
imp 1638 14558
imp 14549 14559
imp 14537 14560
imp 1810 14561
imp 1637 14562
imp 1314 14563
all 14564
all 14565
all 14566
all 14567
all 14568
all 14569
all 14570
imp 4078 3403
imp 14572 95
imp 14573 95
imp 4074 14574
imp 14575 95
imp 14576 95
imp 3379 14577
imp 14578 95
imp 14579 95
imp 4068 14580
imp 14581 95
imp 3051 14582
imp 3039 14583
imp 3026 14584
imp 3371 14585
imp 3360 14586
imp 3349 14587
imp 2963 14588
all 14589
all 14590
all 14591
all 14592
all 14593
all 14594
all 14595
all 14596
imp 3466 14585
imp 3455 14598
imp 3442 14599
imp 2963 14600
all 14601
all 14602
all 14603
all 14604
all 14605
all 14606
all 14607
all 14608
imp 4076 3489
imp 14610 95
imp 14611 95
imp 4072 14612
imp 14613 95
imp 14614 4035
imp 1638 14615
imp 14609 14616
imp 14597 14617
imp 1810 14618
imp 1637 14619
imp 1314 14620
all 14621
all 14622
all 14623
all 14624
all 14625
all 14626
all 14627
all 14628
imp 4074 3406
imp 14630 95
imp 14631 95
imp 3379 14632
imp 14633 95
imp 14634 95
imp 3375 14635
imp 14636 95
imp 3051 14637
imp 3039 14638
imp 3026 14639
imp 3371 14640
imp 3360 14641
imp 3349 14642
imp 2963 14643
all 14644
all 14645
all 14646
all 14647
all 14648
all 14649
all 14650
all 14651
imp 3466 14640
imp 3455 14653
imp 3442 14654
imp 2963 14655
all 14656
all 14657
all 14658
all 14659
all 14660
all 14661
all 14662
all 14663
imp 4072 3492
imp 14665 95
imp 14666 4035
imp 1638 14667
imp 14664 14668
imp 14652 14669
imp 1810 14670
imp 1637 14671
imp 1314 14672
all 14673
all 14674
all 14675
all 14676
all 14677
all 14678
all 14679
all 14680
all 14681
spec 4052 1 4454
spec 14682 57 14683
spec 14629 57 14684
spec 14571 1 14685
spec 14508 20 14686
spec 14477 1 14687
spec 14421 0 14688
spec 14380 8 14689
spec 14349 1 14690
spec 14303 57 14691
spec 14233 57 14692
spec 103 57 4454
mp 14175 14693 14694
spec 98 57 4454
mp 3298 14695 14696
mp 3298 14697 14696
mp 4128 14698 4454
= 2988 1026
imp 14700 95
imp 2972 14701
imp 14702 95
imp 14703 95
all 14704
imp 14705 95
imp 2968 14706
imp 14707 95
imp 2986 14708
imp 14709 95
imp 14710 4275
imp 14198 14711
imp 2963 14712
all 14713
all 14714
all 14715
all 14716
all 14717
all 14718
all 14719
all 14720
= 0 14149
= 14149 0
= 14149 14089
= 10498 0
* 13171 1
mul0 13171
law 14727
= 10498 51
refl 10498
law 14730
subst 14729 445 13171 14074 14731
subst 14725 14726 1 14728 14732
refl 14149
law 14734
subst 14724 10498 1 14733 14735
subst 14723 10199 57 10251 14736
subst 14722 14149 57 14737 14735
imp 4066 4275
imp 8998 14739
imp 2963 14740
all 14741
all 14742
all 14743
all 14744
all 14745
all 14746
all 14747
all 14748
subst 14749 118 4054 4454 4454
subst 14721 57 14149 14738 14750
mp 14171 14699 14751
mp 1638 14752 5636
imp 264 9517
spec 195 1 4454
spec 14754 57 14755
spec 521 1 4454
mp 3298 14756 14757
subst 514 57 1 4454 8643
mp 14123 14758 14759
intro 14760
dne 14761
intro 14762
intro 14763
mp 14120 4454 14764
intro 8643
intro 14766
mp 14122 4454 14767
mp 14125 4454 14767
mp 14123 14758 4454
intro 14770
dne 14771
intro 14772
intro 14773
mp 14127 14769 14774
intro 14775
mp 14130 14768 14776
intro 14777
mp 14133 14765 14778
intro 14779
mp 14136 14753 14780
subst 320 4206 297 14118 14781
intro 14782
intro 14783
intro 14784
gen 14785
gen 14786
gen 14787
gen 14788
mp 4136 4454 14789
= 57 4143
imp 4142 14791
= 446 4138
imp 14793 95
all 14794
imp 14795 95
= 4203 4156
imp 14797 95
all 14798
imp 14799 95
imp 14800 95
imp 14796 14801
imp 14802 95
imp 4149 14803
imp 14804 95
imp 14792 14805
imp 14806 95
= 8 4156
imp 4142 14808
= 175 4138
imp 14810 95
all 14811
imp 14812 95
+ 4154 20
+ 133 57
= 14814 14815
imp 14816 95
all 14817
imp 14818 95
imp 14819 95
imp 14813 14820
imp 14821 95
imp 4149 14822
imp 14823 95
imp 14809 14824
imp 14825 95
= 0 4156
imp 4142 14827
= 4155 14815
imp 14829 95
all 14830
imp 14831 95
imp 14832 95
imp 4153 14833
imp 14834 95
imp 4149 14835
imp 14836 95
imp 14828 14837
imp 14838 95
imp 14839 110
imp 14826 14840
= 8 14815
imp 4142 14842
+ 276 57
= 14814 14844
imp 14845 95
all 14846
imp 14847 95
imp 14848 95
imp 14813 14849
imp 14850 95
imp 4149 14851
imp 14852 95
imp 14843 14853
imp 14854 95
= 0 14815
imp 4142 14856
= 4155 14844
imp 14858 95
all 14859
imp 14860 95
imp 14861 95
imp 4153 14862
imp 14863 95
imp 4149 14864
imp 14865 95
imp 14857 14866
imp 14867 95
imp 14868 110
imp 14855 14869
all 14870
= 8 14844
imp 231 14872
+ 466 57
= 1285 14874
imp 14875 95
all 14876
imp 14877 95
imp 14878 95
imp 1043 14879
imp 14880 95
imp 238 14881
imp 14882 95
imp 14873 14883
imp 14884 95
= 0 14844
imp 231 14886
= 1247 14874
imp 14888 95
all 14889
imp 14890 95
imp 14891 95
imp 225 14892
imp 14893 95
imp 238 14894
imp 14895 95
imp 14887 14896
imp 14897 95
imp 14898 110
imp 14885 14899
all 14900
all 14901
spec 1301 4143 4454
spec 14902 4138 14903
spec 14871 0 14904
spec 14841 57 14905
mp 4167 14906 4454
= 4173 4143
imp 14908 95
imp 14796 14909
imp 14910 95
* 4138 20
+ 14912 0
= 14913 4156
imp 14914 95
imp 4153 14915
imp 14916 95
imp 14917 14839
+ 4139 0
= 14919 14815
imp 14920 95
imp 4153 14921
imp 14922 95
imp 14923 14868
all 14924
= 226 14844
imp 14926 95
imp 225 14927
imp 14928 95
imp 14929 14898
all 14930
all 14931
spec 1262 4143 4454
spec 14932 4138 14933
spec 14925 8 14934
spec 14918 57 14935
+ 445 445
= 14937 4138
spec 14794 445 4454
= 14937 0
+ 57 13171
+ 57 14941
= 0 4138
= 4138 0
+ 14941 57
= 14945 0
+ 13171 57
+ 57 14947
= 14948 234
+ 13171 0
+ 57 234
= 14950 14951
+ 12649 0
+ 57 11
= 14953 14954
all 14955
spec 26 57 4454
spec 14956 57 14957
spec 14952 57 14958
refl 14948
law 14960
subst 14949 14947 14941 14959 14961
+ 14941 0
+ 57 14950
= 14963 14964
spec 14956 13171 14957
spec 14965 57 14966
subst 14946 14948 14942 14962 14967
s 14941
= 0 14945
+ 14941 1
s 14971
= 14972 199
add0 14941
law 14974
refl 14972
law 14976
subst 14973 14971 14941 14975 14977
addS 14941 1
law 14979
subst 14946 14972 14969 14978 14980
refl 14945
law 14982
subst 14970 14945 14969 14981 14983
= 4138 199
= 4137 0
s 13171
= 0 14947
= 14947 0
+ 13171 1
s 14990
= 14991 199
add0 13171
law 14993
refl 14991
law 14995
subst 14992 14990 13171 14994 14996
addS 13171 1
law 14998
subst 14989 14991 14987 14997 14999
refl 14947
law 15001
subst 14988 14947 14987 15000 15002
= 4137 199
refl 4137
law 15005
subst 15004 445 13171 14074 15006
subst 14986 14987 14947 15003 15007
subst 14986 14947 14941 14959 15008
refl 4138
law 15010
subst 14985 4137 14941 15009 15011
subst 14944 14969 14945 14984 15012
subst 14944 14945 14942 14968 15013
subst 14943 4138 14942 15014 15011
+ 13171 13171
spec 14952 13171 14958
+ 13171 445
= 15018 14950
refl 15018
law 15020
subst 15019 445 13171 14074 15021
+ 0 445
= 14937 15023
refl 14937
law 15025
subst 15024 445 13171 14074 15026
subst 14940 15018 15016 15022 15027
subst 14940 15016 14942 15017 15028
subst 14940 14942 4138 15015 15029
mp 14938 14939 15030
intro 15031
mp 14796 4454 15032
+ 14912 57
= 15034 0
+ 4140 57
+ 14912 1
+ 15037 57
= 15038 14089
refl 15036
law 15040
subst 15039 4140 20 4454 15041
+ 8 8
+ 8 15043
+ 8 15044
+ 57 15045
= 0 15038
= 15038 0
+ 15045 57
+ 20 13974
+ 20 15050
+ 15051 57
= 15052 0
+ 57 15044
+ 8 15054
+ 20 234
+ 57 28
= 15056 15057
+ 118 11
+ 8 119
= 15059 15060
all 15061
spec 37 8 4454
spec 15062 57 15063
spec 15058 15044 15064
+ 15044 57
+ 8 15066
+ 15050 57
+ 20 15068
= 15069 28
= 15068 0
+ 57 15043
+ 8 15072
spec 15058 15043 15064
+ 15043 57
+ 8 15075
+ 20 13980
= 15077 28
= 13980 0
+ 8 12649
spec 15058 8 15064
+ 8 4205
= 13995 28
= 28 45
spec 18 8 4454
spec 15084 57 15085
refl 15082
law 15087
subst 15083 4205 12649 15086 15088
+ 13974 0
+ 20 28
= 15090 15091
= 165 15059
all 15093
spec 26 8 4454
spec 15094 8 15095
spec 15092 57 15096
subst 15079 15082 15080 15089 15097
subst 15079 15080 15072 15081 15098
refl 15076
law 15100
subst 15078 15075 15072 15099 15101
+ 15050 0
+ 20 15090
= 15103 15104
spec 15094 15043 15095
spec 15105 57 15106
subst 15071 15076 15073 15102 15107
subst 15071 15073 15054 15074 15108
refl 15067
law 15110
subst 15070 15066 15054 15109 15111
+ 15051 0
+ 20 15103
= 15113 15114
spec 15094 15044 15095
spec 15115 57 15116
subst 15053 15067 15055 15112 15117
subst 15053 15055 15046 15065 15118
= 15037 0
+ 15045 1
add0 15045
law 15122
= 15037 2
= 14912 0
* 14942 8
* 14942 20
= 15127 0
* 14941 8
+ 447 15129
* 14941 20
+ 4069 15131
= 15132 0
+ 8 15129
+ 20 15131
= 15135 28
= 15131 0
* 13171 8
+ 447 15138
+ 4069 14037
= 15140 0
+ 8 15138
+ 20 14037
= 15143 28
= 14037 0
+ 447 447
= 14040 0
+ 8 447
= 14043 28
refl 15148
law 15150
subst 15149 447 8 10712 15151
+ 0 4069
= 14040 15153
refl 15146
law 15155
subst 15154 447 8 10712 15156
subst 15147 15148 15043 15152 15157
spec 14057 8 14063
subst 15145 15146 15043 15158 15159
refl 15142
law 15161
subst 15144 15138 15043 15160 15162
+ 0 14037
= 15140 15164
refl 15139
law 15166
subst 15165 447 8 10712 15167
subst 15141 15142 15044 15163 15168
* 14941 0
+ 61 14055
= 15170 15171
spec 14061 13171 14062
spec 15172 8 15173
subst 15137 15139 15044 15169 15174
refl 15134
law 15176
subst 15136 15129 15044 15175 15177
+ 0 15131
= 15132 15179
refl 15130
law 15181
subst 15180 447 8 10712 15182
subst 15133 15134 15045 15178 15183
* 14942 0
+ 61 15170
= 15185 15186
spec 14061 14941 14062
spec 15187 8 15188
subst 15128 15130 15045 15184 15189
= 14912 4472
refl 4139
law 15192
subst 15191 4138 14942 15014 15193
subst 15125 15126 15045 15190 15194
refl 4140
law 15196
subst 15124 4139 15045 15195 15197
subst 15120 15121 15045 15123 15198
subst 15039 4140 15045 15199 15041
subst 15048 15049 15046 15119 15200
subst 15047 15036 15046 15201 15041
= 15034 14089
refl 4173
law 15204
subst 15203 4139 15045 15195 15205
subst 15035 15049 15046 15119 15206
subst 15035 15046 15036 15202 15207
subst 15035 15036 4143 15042 15208
mp 14908 15033 15209
intro 15210
mp 14911 14936 15211
mp 14807 14907 15212
intro 15213
intro 15214
gen 15215
gen 15216
gen 15217
mp 4172 4454 15218
= 445 4143
imp 4142 15220
+ 4137 0
= 15222 4138
imp 15223 95
all 15224
imp 15225 95
+ 4154 445
= 15227 4156
imp 15228 95
all 15229
imp 15230 95
imp 15231 95
imp 15226 15232
imp 15233 95
imp 4149 15234
imp 15235 95
imp 15221 15236
imp 15237 95
spec 14841 445 14905
mp 4167 15239 4454
= 4181 4143
imp 15241 95
imp 15226 15242
imp 15243 95
spec 14918 445 14935
+ 4137 57
= 15246 4138
spec 15224 57 4454
= 15246 0
= 15246 14089
refl 15246
law 15251
subst 15250 4137 14941 15009 15252
subst 15249 14945 14942 14968 15253
subst 15249 14942 4138 15015 15254
mp 15247 15248 15255
intro 15256
mp 15226 4454 15257
+ 14912 445
= 15259 0
+ 4173 57
+ 15034 57
= 15262 14089
refl 15261
law 15264
subst 15263 4173 20 4454 15265
+ 57 15046
= 0 15262
= 15262 0
+ 15046 57
+ 57 15051
+ 15271 57
= 15272 0
+ 57 15049
+ 57 15052
= 15275 234
refl 15274
law 15277
subst 15276 15049 15046 15119 15278
+ 15271 0
+ 57 15113
= 15280 15281
spec 14956 15045 14957
spec 15282 57 15283
subst 15273 15274 15267 15279 15284
subst 15263 4173 15046 15207 15265
subst 15269 15270 15267 15285 15286
subst 15268 15261 15267 15287 15265
+ 15045 13171
+ 15051 13171
= 15290 0
+ 57 15054
+ 8 15292
+ 57 15050
+ 57 15294
+ 20 15295
= 15296 0
+ 57 15055
+ 20 15294
+ 57 15299
= 15300 234
refl 15298
law 15302
subst 15301 15055 15046 15065 15303
spec 15058 15054 15064
subst 15297 15298 15267 15304 15305
+ 15044 13171
+ 8 15307
+ 15050 13171
+ 20 15309
= 15310 28
= 15309 0
+ 57 15072
+ 8 15313
+ 57 13975
+ 20 15315
= 15316 0
+ 57 15073
+ 20 13975
+ 57 15319
= 15320 234
refl 15318
law 15322
subst 15321 15073 15054 15074 15323
spec 15058 15072 15064
subst 15317 15318 15292 15324 15325
+ 15043 13171
+ 8 15327
+ 13974 13171
+ 20 15329
= 15330 28
= 15329 0
+ 57 12649
+ 8 15333
+ 57 10770
+ 20 15335
= 15336 0
+ 57 15080
+ 57 13984
= 15339 234
refl 15338
law 15341
subst 15340 15080 15072 15081 15342
spec 15058 12649 15064
subst 15337 15338 15313 15343 15344
+ 8 13171
+ 8 15346
+ 20 13171
+ 20 15348
= 15349 28
= 15348 0
+ 57 4205
+ 57 4143
= 15353 234
refl 15352
law 15355
subst 15354 4205 12649 15086 15356
spec 15058 57 15064
subst 15351 15352 15333 15357 15358
refl 15347
law 15360
subst 15350 15346 15333 15359 15361
spec 15092 13171 15096
subst 15332 15347 15334 15362 15363
subst 15332 15334 15313 15345 15364
refl 15328
law 15366
subst 15331 15327 15313 15365 15367
spec 15105 13171 15106
subst 15312 15328 15314 15368 15369
subst 15312 15314 15292 15326 15370
refl 15308
law 15372
subst 15311 15307 15292 15371 15373
spec 15115 13171 15116
subst 15291 15308 15293 15374 15375
subst 15291 15293 15267 15306 15376
+ 15045 445
+ 15051 445
= 15379 15113
refl 15378
law 15381
subst 15380 445 13171 14074 15382
= 15259 15023
refl 4181
law 15385
subst 15384 4139 15045 15195 15386
subst 15260 15378 15289 15383 15387
subst 15260 15289 15267 15377 15388
subst 15260 15267 15261 15288 15389
subst 15260 15261 4143 15266 15390
mp 15241 15258 15391
intro 15392
mp 15244 15245 15393
mp 15238 15240 15394
intro 15395
intro 15396
gen 15397
gen 15398
gen 15399
mp 4180 4454 15400
= 4137 4143
imp 4142 15402
+ 4138 0
= 15404 4138
imp 15405 95
all 15406
imp 15407 95
+ 4154 4137
= 15409 4156
imp 15410 95
all 15411
imp 15412 95
imp 15413 95
imp 15408 15414
imp 15415 95
imp 4149 15416
imp 15417 95
imp 15403 15418
imp 15419 95
spec 14841 4137 14905
mp 4167 15421 4454
= 4189 4143
imp 15423 95
imp 15408 15424
imp 15425 95
spec 14918 4137 14935
+ 4138 1
= 15428 4138
spec 15406 1 4454
= 15428 0
+ 14942 1
add0 14942
law 15433
= 15428 2
refl 15428
law 15436
subst 15435 4138 14942 15014 15437
subst 15431 15432 14942 15434 15438
subst 15431 14942 4138 15015 15439
mp 15429 15430 15440
intro 15441
mp 15408 4454 15442
+ 14912 4137
= 15444 0
+ 4181 57
+ 15259 57
= 15447 14089
refl 15446
law 15449
subst 15448 4181 20 4454 15450
+ 57 15267
= 0 15447
= 15447 0
+ 15267 57
+ 57 15271
+ 15456 57
= 15457 0
+ 57 15270
+ 57 15272
= 15460 234
refl 15459
law 15462
subst 15461 15270 15267 15285 15463
+ 15456 0
+ 57 15280
= 15465 15466
spec 14956 15046 14957
spec 15467 57 15468
subst 15458 15459 15452 15464 15469
subst 15448 4181 15267 15389 15450
subst 15454 15455 15452 15470 15471
subst 15453 15446 15452 15472 15450
+ 15045 14941
+ 15051 14941
= 15475 0
+ 57 15292
+ 8 15477
+ 57 15295
+ 20 15479
= 15480 0
+ 57 15293
+ 57 15296
= 15483 234
refl 15482
law 15485
subst 15484 15293 15267 15306 15486
spec 15058 15292 15064
subst 15481 15482 15452 15487 15488
+ 15044 14941
+ 8 15490
+ 15050 14941
+ 20 15492
= 15493 28
= 15492 0
+ 57 15313
+ 8 15496
+ 57 15315
+ 20 15498
= 15499 0
+ 57 15314
+ 57 15316
= 15502 234
refl 15501
law 15504
subst 15503 15314 15292 15326 15505
spec 15058 15313 15064
subst 15500 15501 15477 15506 15507
+ 15043 14941
+ 8 15509
+ 13974 14941
+ 20 15511
= 15512 28
= 15511 0
+ 57 15333
+ 8 15515
+ 57 15335
+ 20 15517
= 15518 0
+ 57 15334
+ 57 15336
= 15521 234
refl 15520
law 15523
subst 15522 15334 15313 15345 15524
spec 15058 15333 15064
subst 15519 15520 15496 15525 15526
+ 8 14941
+ 8 15528
+ 20 14941
+ 20 15530
= 15531 28
= 15530 0
+ 57 15346
+ 57 15348
= 15535 234
refl 15534
law 15537
subst 15536 15346 15333 15359 15538
spec 15058 13171 15064
subst 15533 15534 15515 15539 15540
refl 15529
law 15542
subst 15532 15528 15515 15541 15543
spec 15092 14941 15096
subst 15514 15529 15516 15544 15545
subst 15514 15516 15496 15527 15546
refl 15510
law 15548
subst 15513 15509 15496 15547 15549
spec 15105 14941 15106
subst 15495 15510 15497 15550 15551
subst 15495 15497 15477 15508 15552
refl 15491
law 15554
subst 15494 15490 15477 15553 15555
spec 15115 14941 15116
subst 15476 15491 15478 15556 15557
subst 15476 15478 15452 15489 15558
+ 15045 4137
+ 15051 4137
= 15561 15113
refl 15560
law 15563
subst 15562 4137 14941 15009 15564
+ 0 4137
= 15444 15566
refl 4189
law 15568
subst 15567 4139 15045 15195 15569
subst 15445 15560 15474 15565 15570
subst 15445 15474 15452 15559 15571
subst 15445 15452 15446 15473 15572
subst 15445 15446 4143 15451 15573
mp 15423 15443 15574
intro 15575
mp 15426 15427 15576
mp 15420 15422 15577
intro 15578
intro 15579
gen 15580
gen 15581
gen 15582
mp 4188 4454 15583
= 1 4143
imp 4142 15585
= 4196 4156
imp 15587 95
all 15588
imp 15589 95
imp 15590 95
imp 4149 15591
imp 15592 95
imp 4149 15593
imp 15594 95
imp 15586 15595
imp 15596 95
spec 14841 1 14905
mp 4167 15598 4454
* 4138 4205
+ 15600 1
= 15601 4143
imp 15602 95
imp 4149 15603
imp 15604 95
* 4138 4143
+ 15606 0
= 15607 4156
imp 15608 95
imp 4153 15609
imp 15610 95
imp 15611 14839
spec 14925 4205 14934
spec 15612 1 15613
+ 57 4137
= 15615 4138
spec 4147 4137 4454
= 15615 0
= 15615 234
refl 15615
law 15620
subst 15619 4137 14941 15009 15621
subst 15618 14942 4138 15015 15622
mp 15616 15617 15623
intro 15624
mp 4149 4454 15625
+ 15606 1
= 15627 0
+ 4189 57
+ 15444 57
= 15630 14089
refl 15629
law 15632
subst 15631 4189 20 4454 15633
+ 57 15452
= 0 15630
= 15630 0
+ 15452 57
+ 57 15456
+ 15639 57
= 15640 0
+ 57 15455
+ 57 15457
= 15643 234
refl 15642
law 15645
subst 15644 15455 15452 15470 15646
+ 15639 0
+ 57 15465
= 15648 15649
spec 14956 15267 14957
spec 15650 57 15651
subst 15641 15642 15635 15647 15652
subst 15631 4189 15452 15572 15633
subst 15637 15638 15635 15653 15654
subst 15636 15629 15635 15655 15633
+ 15635 1
add0 15635
law 15658
= 15627 2
= 15606 0
* 14942 12649
* 14942 10770
= 15663 0
+ 12649 15477
+ 10770 15479
= 15666 0
+ 57 15478
+ 57 15480
= 15669 234
refl 15668
law 15671
subst 15670 15478 15452 15489 15672
+ 10770 0
= 15674 15057
spec 14956 8 14957
spec 15675 15477 15676
subst 15667 15668 15635 15673 15677
* 57 12649
* 14941 12649
+ 15679 15680
* 57 10770
* 14941 10770
+ 15682 15683
= 15684 0
+ 12649 15680
+ 10770 15683
= 15687 15674
= 15683 0
+ 12649 15313
+ 10770 15315
= 15691 0
spec 15675 15313 15676
subst 15692 15501 15477 15506 15693
* 13171 12649
+ 15679 15695
* 13171 10770
+ 15682 15697
= 15698 0
+ 12649 15695
+ 10770 15697
= 15701 15674
= 15697 0
+ 12649 12649
+ 10770 10770
= 15705 0
spec 15675 12649 15676
subst 15706 15338 15313 15343 15707
+ 15679 15679
+ 15682 15682
= 15710 0
+ 12649 15679
+ 10770 15682
= 15713 15674
= 15682 0
* 57 57
+ 15716 447
+ 15716 4069
= 15718 0
+ 57 447
+ 57 4069
= 15721 234
refl 15720
law 15723
subst 15722 447 8 10712 15724
= 15718 15153
spec 62 57 4454
refl 15717
law 15728
subst 15726 15716 57 15727 15729
subst 15719 15720 12649 15725 15730
* 57 234
+ 15716 61
= 15732 15733
* 57 11
+ 447 61
= 15735 15736
all 15737
spec 80 57 4454
spec 15738 57 15739
spec 15734 8 15740
subst 15715 15717 12649 15731 15741
refl 15712
law 15743
subst 15714 15679 12649 15742 15744
+ 0 15682
= 15710 15746
refl 15709
law 15748
subst 15747 15679 12649 15742 15749
subst 15711 15712 15704 15745 15750
spec 14057 12649 14063
subst 15703 15709 15704 15751 15752
subst 15703 15704 15313 15708 15753
refl 15700
law 15755
subst 15702 15695 15313 15754 15756
+ 0 15697
= 15698 15758
refl 15696
law 15760
subst 15759 15679 12649 15742 15761
subst 15699 15700 15690 15757 15762
spec 15172 12649 15173
subst 15689 15696 15690 15763 15764
subst 15689 15690 15477 15694 15765
refl 15686
law 15767
subst 15688 15680 15477 15766 15768
+ 0 15683
= 15684 15770
refl 15681
law 15772
subst 15771 15679 12649 15742 15773
subst 15685 15686 15665 15769 15774
spec 15187 12649 15188
subst 15664 15681 15665 15775 15776
subst 15664 15665 15635 15678 15777
* 14942 4205
* 14942 4143
= 15780 15185
refl 15779
law 15782
subst 15781 4205 12649 15086 15783
* 0 4143
= 15606 15785
refl 15600
law 15787
subst 15786 4138 14942 15014 15788
subst 15661 15779 15662 15784 15789
subst 15661 15662 15635 15778 15790
refl 15601
law 15792
subst 15660 15600 15635 15791 15793
subst 15628 15657 15635 15659 15794
subst 15628 15635 15629 15656 15795
subst 15628 15629 4143 15634 15796
mp 15602 15626 15797
intro 15798
mp 15605 15614 15799
mp 15597 15599 15800
intro 15801
intro 15802
gen 15803
gen 15804
gen 15805
mp 4195 4454 15806
* 445 1883
+ 15808 0
= 15809 20
imp 15810 95
all 15811
imp 15812 95
= 28 15808
imp 15814 95
all 15815
imp 15816 95
imp 730 320
imp 127 15818
spec 220 8 4454
spec 15819 4198 15820
s 15808
+ 15822 0
= 15823 20
imp 15824 95
all 15825
imp 15826 95
imp 15827 95
* 445 3321
s 15829
+ 15830 0
= 15831 8
imp 15832 95
all 15833
imp 15834 95
imp 15835 95
= 11 15829
imp 15837 95
all 15838
imp 15839 95
imp 15836 15840
spec 1305 4198 4454
spec 15841 8 15842
+ 4140 20
s 15844
+ 15845 0
= 15846 15844
imp 15847 95
all 15848
imp 15849 95
+ 4196 8
spec 187 15851 4454
+ 20 15822
+ 15853 0
= 15854 15844
imp 15855 95
all 15856
imp 15857 95
= 15846 15853
imp 15859 95
all 15860
imp 15861 95
+ 15037 118
s 15863
+ 15864 0
+ 118 15830
= 15865 15866
imp 15867 95
all 15868
imp 15869 95
+ 15866 0
= 15871 8
imp 15872 95
all 15873
imp 15874 95
= 15865 8
imp 15876 95
all 15877
imp 15878 95
imp 15875 15879
imp 15870 15880
* 4138 118
+ 15882 1
+ 15883 133
s 15884
+ 15885 0
= 15886 20
imp 15887 95
all 15888
imp 15889 95
= 15886 8
imp 15891 95
all 15892
imp 15893 95
imp 114 15894
imp 15890 15895
all 15896
s 4198
+ 8 15898
s 15851
spec 131 15900 4454
spec 15897 15899 15901
spec 15881 15851 15902
+ 15900 1
= 15904 15899
spec 15860 1 4454
+ 15845 1
= 15907 0
+ 447 57
+ 4154 15909
= 0 15853
= 15853 0
+ 447 1
+ 54 15913
+ 9769 57
+ 4154 15915
+ 15914 15916
+ 15913 15915
= 15918 15909
+ 1 4138
= 15920 4138
+ 12827 12551
+ 4069 57
= 15922 15923
+ 54 12827
+ 4154 12551
+ 15925 15926
+ 4154 15923
= 15927 15928
imp 15924 15929
imp 15921 15930
+ 11080 9765
= 15932 8
+ 4154 9765
+ 12855 15934
= 15935 4155
imp 15933 15936
imp 15921 15937
all 15938
= 15920 20
+ 11087 9780
= 15941 8
+ 4154 9780
+ 11160 15943
= 15944 1266
imp 15942 15945
imp 15940 15946
all 15947
all 15948
+ 11097 118
= 15950 8
+ 4154 118
+ 11167 15952
= 15953 1266
imp 15951 15954
imp 15940 15955
all 15956
all 15957
all 15958
+ 10024 15952
= 15960 1266
imp 1996 15961
imp 15940 15962
all 15963
all 15964
all 15965
all 15966
spec 10043 4138 10044
spec 15967 15913 15968
spec 15959 15915 15969
spec 15949 4138 15970
spec 15939 15909 15971
spec 15931 0 15972
spec 6 4138 4454
mp 15921 15973 15974
+ 11187 9998
+ 61 57
= 15976 15977
imp 10200 15978
imp 9778 15979
= 15976 9811
imp 10260 15981
imp 9778 15982
all 15983
= 15976 1266
imp 10260 15985
imp 9816 15986
all 15987
all 15988
+ 11187 9842
= 15990 1266
imp 10273 15991
imp 9816 15992
all 15993
all 15994
all 15995
spec 9858 1 9871
spec 15996 57 15997
spec 15989 57 15998
spec 15984 57 15999
spec 15980 8 16000
mp 9778 16001 9877
mp 10200 16002 10251
mp 15919 15975 16003
= 15898 15916
= 8 15914
= 20 12828
= 15822 0
+ 12828 0
= 15853 16009
imp 16008 16010
imp 16007 16011
= 15830 0
= 15866 11
imp 16013 16014
imp 319 16015
all 16016
= 139 11
imp 320 16018
imp 4594 16019
all 16020
all 16021
spec 1960 8 4454
spec 16022 15898 16023
spec 16017 15914 16024
spec 16012 15916 16025
= 0 12828
= 12828 0
+ 1 15913
= 12897 5
= 12827 0
= 12827 2
refl 15913
law 16033
subst 16032 447 8 10712 16034
subst 16031 10677 8 10679 16035
refl 16029
law 16037
subst 16030 15913 8 16036 16038
+ 0 12827
= 12828 16040
refl 15914
law 16042
subst 16041 54 1 10723 16043
subst 16028 16029 10671 16039 16044
subst 16028 10671 8 10672 16045
subst 16027 15914 8 16046 16043
mp 16006 16026 16047
+ 57 4198
+ 57 15808
= 16050 0
+ 54 15915
+ 9769 1
+ 4154 16053
+ 16052 16054
+ 15915 16053
= 16056 15915
+ 54 12551
+ 4154 12420
+ 16058 16059
= 16060 15926
imp 12690 16061
imp 15921 16062
= 10883 8
+ 4154 10085
+ 12691 16065
= 16066 4155
imp 16064 16067
imp 15921 16068
all 16069
+ 4154 10094
+ 10887 16071
= 16072 1266
imp 12697 16073
imp 15940 16074
all 16075
all 16076
+ 9799 118
= 16078 8
+ 10895 15952
= 16080 1266
imp 16079 16081
imp 15940 16082
all 16083
all 16084
all 16085
spec 15967 15915 15968
spec 16086 16053 16087
spec 16077 4138 16088
spec 16070 15915 16089
spec 16063 0 16090
mp 15921 16091 15974
spec 10929 8 10949
mp 10254 16093 10295
mp 9778 16094 9877
mp 16057 16092 16095
= 4198 16054
= 57 16052
= 15808 0
+ 12651 0
= 16050 16100
imp 16099 16101
imp 12740 16102
= 15829 0
+ 57 15829
= 16105 11
imp 16104 16106
imp 10964 16107
all 16108
spec 10975 4198 10976
spec 16109 16052 16110
spec 16103 16054 16111
= 57 15915
spec 10984 15915 10986
spec 10990 57 10996
mp 8403 16115 8643
mp 16113 16114 16116
mp 16098 16112 16117
+ 2367 16053
* 445 16119
* 445 16053
= 16121 16053
* 445 445
= 16123 4138
+ 2367 12420
* 445 16125
= 16126 16059
imp 13593 16127
imp 16124 16128
= 10595 8
* 445 13279
= 16131 4155
imp 16130 16132
imp 16124 16133
all 16134
= 16123 20
* 445 13286
= 16137 1266
imp 13598 16138
imp 16136 16139
all 16140
all 16141
* 445 2748
= 16143 1266
imp 10476 16144
imp 16136 16145
all 16146
all 16147
all 16148
spec 10543 445 10544
spec 16149 16053 16150
spec 16142 4138 16151
spec 16135 16053 16152
spec 16129 0 16153
= 16123 0
+ 10554 445
= 16156 0
+ 445 57
s 16158
= 16159 199
= 16158 0
s 9881
= 16162 199
refl 16162
law 16164
subst 16163 9881 445 9948 16165
addS 445 1
law 16167
subst 16161 16162 4137 16166 16168
refl 16159
law 16170
subst 16160 16158 4137 16169 16171
addS 445 57
law 16173
subst 14940 16159 4138 16172 16174
= 445 0
= 16156 446
imp 16176 16177
imp 10555 16178
= 16156 11
imp 16176 16180
imp 12617 16181
all 16182
+ 10554 20
= 16184 11
imp 320 16185
imp 12617 16186
all 16187
all 16188
spec 1960 10554 4454
spec 16189 445 16190
spec 16183 445 16191
spec 16179 445 16192
mp 10555 16193 10593
mp 10647 16194 10666
subst 16157 14937 4138 16175 16195
mulS 445 57
law 16197
subst 16155 16156 4138 16196 16198
mp 16124 16154 16199
spec 10626 8 10639
mp 10499 16201 10550
mp 10499 16202 10550
mp 16122 16200 16203
= 2367 16119
= 1883 0
= 15808 2367
imp 16206 16207
imp 10647 16208
= 15829 65
imp 10492 16210
imp 10651 16211
all 16212
spec 10660 2367 10661
spec 16213 445 16214
spec 16209 16119 16215
mp 10647 16216 10666
+ 61 16053
* 445 16218
+ 61 12420
* 445 16220
= 16221 16125
imp 13593 16222
imp 10555 16223
= 13594 2421
imp 16130 16225
imp 10555 16226
all 16227
= 13599 1266
imp 13598 16229
imp 10571 16230
all 16231
all 16232
spec 10587 16053 10588
spec 16233 445 16234
spec 16228 16053 16235
spec 16224 0 16236
mp 10555 16237 10593
mp 16122 16238 16203
= 0 16218
= 1883 2367
imp 110 16241
imp 10647 16242
spec 10660 0 10661
spec 10659 445 16244
spec 16243 16218 16245
mp 10647 16246 10666
= 0 12653
= 12653 0
+ 0 16053
= 12754 11
= 12420 0
= 12420 2
refl 16053
law 16254
subst 16253 9769 1 10749 16255
subst 16252 10253 1 10685 16256
refl 16250
law 16258
subst 16251 16053 1 16257 16259
+ 0 12420
= 12653 16261
refl 16218
law 16263
subst 16262 61 0 10760 16264
subst 16249 16250 2 16260 16265
subst 16249 2 0 10737 16266
subst 16248 16218 0 16267 16264
mp 16240 16247 16268
subst 16206 16219 16119 16239 16269
mp 16205 16217 16270
subst 16099 16120 16054 16204 16271
mp 16097 16118 16272
subst 16051 16055 15916 16096 16273
spec 1962 4198 4454
subst 16008 16049 15916 16274 16275
mp 16005 16048 16276
subst 15912 15917 15910 16004 16277
refl 15899
law 16279
subst 15911 15899 15910 16278 16280
+ 54 16053
+ 15910 16282
+ 15909 16053
= 16284 15909
+ 15923 12420
= 16286 15923
+ 54 12420
+ 15928 16288
= 16289 15928
imp 16287 16290
imp 15429 16291
+ 5226 57
+ 16293 10085
= 16294 8
+ 4154 16293
+ 16296 12469
= 16297 4155
imp 16295 16298
imp 15429 16299
all 16300
= 15428 20
+ 5229 57
+ 16303 10094
= 16304 8
+ 4154 16303
+ 16306 10203
= 16307 1266
imp 16305 16308
imp 16302 16309
all 16310
all 16311
+ 5279 57
+ 16313 118
= 16314 8
+ 4154 16313
+ 16316 9842
= 16317 1266
imp 16315 16318
imp 16302 16319
all 16320
all 16321
all 16322
+ 4154 133
+ 16324 9842
= 16325 1266
imp 1996 16326
imp 16302 16327
all 16328
all 16329
all 16330
all 16331
+ 4138 276
= 16333 20
+ 16324 2000
= 16335 1266
imp 1996 16336
imp 16334 16337
all 16338
all 16339
all 16340
all 16341
all 16342
spec 2010 4138 4454
spec 16343 1 16344
spec 16332 15909 16345
spec 16323 16053 16346
spec 16312 4138 16347
spec 16301 15909 16348
spec 16292 0 16349
spec 3 4138 4454
mp 15429 16350 16351
+ 15977 10255
= 16353 15977
imp 9778 16354
imp 9778 16355
= 16353 9811
imp 10004 16357
imp 9778 16358
all 16359
= 16353 1266
imp 10004 16361
imp 9816 16362
all 16363
all 16364
+ 15977 9842
= 16366 1266
imp 10016 16367
imp 9816 16368
all 16369
all 16370
all 16371
spec 9858 57 9871
spec 16372 1 16373
spec 16365 57 16374
spec 16360 57 16375
spec 16356 8 16376
mp 9778 16377 9877
mp 9778 16378 9877
mp 16285 16352 16379
= 1 16282
= 15900 15910
+ 4139 15923
= 15845 16383
+ 16383 0
= 15907 16385
imp 2637 16386
imp 16384 16387
= 15864 8
+ 15864 1
= 16390 11
imp 2637 16391
imp 16389 16392
all 16393
= 15885 8
+ 15885 20
= 16396 11
imp 320 16397
imp 16395 16398
all 16399
all 16400
spec 1960 15900 4454
spec 16401 1 16402
spec 16394 15910 16403
spec 16388 16282 16404
= 15845 0
+ 57 15851
+ 57 15844
= 16408 0
+ 4154 15913
+ 16052 16410
+ 15915 15913
= 16412 15909
+ 12551 12827
= 16414 15923
+ 4154 12827
+ 16058 16416
= 16417 15928
imp 16415 16418
imp 15921 16419
+ 9765 11080
= 16421 8
+ 4154 11080
+ 12691 16423
= 16424 4155
imp 16422 16425
imp 15921 16426
all 16427
+ 9780 11087
= 16429 8
+ 4154 11087
+ 10887 16431
= 16432 1266
imp 16430 16433
imp 15940 16434
all 16435
all 16436
spec 16086 15913 16087
spec 16437 4138 16438
spec 16428 15909 16439
spec 16420 0 16440
mp 15921 16441 15974
+ 9998 11187
= 16443 15977
imp 9778 16444
imp 10200 16445
= 16443 9811
imp 10004 16447
imp 10200 16448
all 16449
= 16443 1266
imp 10004 16451
imp 10216 16452
all 16453
all 16454
+ 9998 10229
= 16456 1266
imp 10016 16457
imp 10216 16458
all 16459
all 16460
all 16461
spec 10244 57 10245
spec 16462 1 16463
spec 16455 57 16464
spec 16450 57 16465
spec 16446 8 16466
mp 10200 16467 10251
mp 9778 16468 9877
mp 16413 16442 16469
= 15851 16410
= 15844 0
= 16408 16100
imp 16472 16473
imp 12740 16474
= 15863 0
+ 57 15863
= 16477 11
imp 16476 16478
imp 10964 16479
all 16480
spec 10975 15851 10976
spec 16481 16052 16482
spec 16475 16410 16483
mp 16098 16484 16117
+ 16054 15914
+ 16053 15913
= 16487 15913
+ 12420 12827
= 16489 12827
+ 16059 15925
= 16491 16416
imp 16490 16492
imp 15429 16493
+ 10085 11080
= 16495 8
+ 16065 12855
= 16497 4155
imp 16496 16498
imp 15429 16499
all 16500
+ 10094 11087
= 16502 8
+ 16071 11160
= 16504 1266
imp 16503 16505
imp 16302 16506
all 16507
all 16508
+ 10106 118
= 16510 8
+ 4154 10106
+ 16512 9842
= 16513 1266
imp 16511 16514
imp 16302 16515
all 16516
all 16517
all 16518
spec 16332 16053 16345
spec 16519 15913 16520
spec 16509 4138 16521
spec 16501 15913 16522
spec 16494 0 16523
mp 15429 16524 16351
+ 10255 11187
= 16526 11187
imp 10254 16527
imp 10200 16528
= 16526 9811
imp 10449 16530
imp 10200 16531
all 16532
= 16526 1266
imp 10449 16534
imp 10216 16535
all 16536
all 16537
+ 10255 10229
= 16539 1266
imp 10273 16540
imp 10216 16541
all 16542
all 16543
all 16544
spec 10244 1 10245
spec 16545 1 16546
spec 16538 57 16547
spec 16533 1 16548
spec 16529 8 16549
mp 10200 16550 10251
mp 10254 16551 10295
mp 16488 16525 16552
= 4196 16054
+ 4139 12420
= 4140 16555
+ 16555 0
= 15844 16557
imp 320 16558
imp 16556 16559
= 15037 8
= 15863 11
imp 2433 16562
imp 16561 16563
all 16564
= 15883 8
+ 15883 20
= 16567 11
imp 320 16568
imp 16566 16569
all 16570
all 16571
spec 1960 4196 4454
spec 16572 8 16573
spec 16565 16054 16574
spec 16560 15914 16575
= 4140 0
+ 16054 16282
+ 16053 16053
= 16579 16053
+ 16059 16288
= 16581 16059
imp 13516 16582
imp 15429 16583
= 10409 8
+ 16065 12469
= 16586 4155
imp 16585 16587
imp 15429 16588
all 16589
+ 16071 10203
= 16591 1266
imp 13521 16592
imp 16302 16593
all 16594
all 16595
spec 16519 16053 16520
spec 16596 4138 16597
spec 16590 16053 16598
spec 16584 0 16599
mp 15429 16600 16351
spec 10448 8 10461
mp 10254 16602 10295
mp 10254 16603 10295
mp 16580 16601 16604
= 4154 16054
= 4139 16555
= 4140 16557
imp 2637 16608
imp 16607 16609
= 14912 8
= 15037 11
imp 2637 16612
imp 16611 16613
all 16614
= 15882 8
+ 15882 20
= 16617 11
imp 320 16618
imp 16616 16619
all 16620
all 16621
spec 1960 4154 4454
spec 16622 1 16623
spec 16615 16054 16624
spec 16610 16282 16625
= 4139 0
* 4138 16218
* 4138 16053
= 16629 16053
* 4138 57
= 16631 4138
* 4138 12420
= 16633 12420
* 4138 16220
= 16635 16059
imp 16634 16636
imp 16632 16637
* 4138 10085
= 16639 8
* 4138 12692
= 16641 4155
imp 16640 16642
imp 16632 16643
all 16644
= 16631 20
* 4138 10094
= 16647 8
* 4138 10888
= 16649 1266
imp 16648 16650
imp 16646 16651
all 16652
all 16653
* 4138 10229
= 16655 1266
imp 16616 16656
imp 16646 16657
all 16658
all 16659
all 16660
* 4138 133
= 16662 20
* 4138 1982
= 16664 1266
imp 16616 16665
imp 16663 16666
all 16667
all 16668
all 16669
all 16670
spec 1991 4138 4454
spec 16671 57 16672
spec 16661 16053 16673
spec 16654 4138 16674
spec 16645 16053 16675
spec 16638 0 16676
spec 59 4138 4454
mp 16632 16677 16678
* 4138 1
= 16680 1
* 4138 10255
= 16682 10255
imp 16681 16683
imp 16681 16684
= 16680 8
= 16682 10261
imp 16686 16687
imp 16681 16688
all 16689
= 16680 20
= 16682 1266
imp 16686 16692
imp 16691 16693
all 16694
all 16695
* 4138 9842
= 16697 1266
imp 16616 16698
imp 16691 16699
all 16700
all 16701
all 16702
spec 16671 1 16672
spec 16703 1 16704
spec 16696 1 16705
spec 16690 1 16706
spec 16685 8 16707
spec 52 4138 4454
mp 16681 16708 16709
mp 16681 16710 16709
mp 16630 16679 16711
= 4138 4138
= 4139 4154
imp 110 16714
imp 16713 16715
= 4138 8
= 14912 65
imp 320 16718
imp 16717 16719
all 16720
all 16721
spec 1976 4138 4454
spec 16722 0 16723
spec 16721 4138 16724
spec 16716 16218 16725
mp 16713 16726 15011
mp 16240 16727 16268
subst 16627 16628 16054 16712 16728
mp 16606 16626 16729
= 1 16053
spec 13636 16053 13637
spec 13641 1 13642
mp 1638 16733 5636
mp 16731 16732 16734
mp 16381 16730 16735
subst 16577 16578 16054 16605 16736
mp 16554 16576 16737
mp 16006 16738 16047
subst 16472 16486 16410 16553 16739
mp 16471 16485 16740
subst 16409 16411 15910 16470 16741
spec 1962 15851 4454
subst 16406 16407 15910 16742 16743
mp 16382 16405 16744
mp 16381 16745 16735
subst 15908 16283 15910 16380 16746
subst 15908 15910 15899 16281 16747
mp 15905 15906 16748
intro 16749
mp 15862 15903 16750
= 28 4140
imp 16752 95
all 16753
imp 16754 95
= 119 15037
imp 16756 95
all 16757
imp 16758 95
+ 15037 8
= 15871 16760
imp 16761 95
all 16762
imp 16763 95
imp 15835 16764
imp 16759 16765
= 134 15883
imp 16767 95
all 16768
imp 16769 95
+ 15883 8
= 140 16771
imp 16772 95
all 16773
imp 16774 95
imp 114 16775
imp 16770 16776
all 16777
+ 11952 0
= 16779 141
imp 16780 95
all 16781
imp 16782 95
imp 114 16783
imp 12108 16784
all 16785
all 16786
spec 150 8 4454
spec 16787 4196 16788
spec 16778 15898 16789
spec 16766 8 16790
= 8 4196
imp 320 127
spec 116 8 4454
spec 16793 4196 16794
= 0 4140
refl 4196
law 16797
subst 16796 4196 8 4454 16798
mp 16792 16795 16799
mp 16755 16791 16800
mp 15827 16801 4454
mp 15858 16751 16802
mp 15850 15852 16803
intro 16804
mp 15828 15843 16805
mp 15817 15821 16806
= 175 15808
imp 16808 95
all 16809
imp 16810 95
imp 16811 95
= 298 8
imp 16813 95
all 16814
imp 16815 95
imp 16816 95
imp 16817 730
spec 1305 8 4454
spec 16818 4198 16819
+ 20 15808
s 16821
+ 16822 0
= 16823 16821
imp 16824 95
all 16825
imp 16826 95
+ 8 4198
spec 187 16828 4454
+ 4140 174
+ 16830 0
= 16831 16821
imp 16832 95
all 16833
imp 16834 95
= 16823 16830
imp 16836 95
all 16837
imp 16838 95
+ 118 15829
s 16840
+ 16841 0
+ 15037 297
= 16842 16843
imp 16844 95
all 16845
imp 16846 95
+ 16843 0
= 16848 8
imp 16849 95
all 16850
imp 16851 95
= 16842 8
imp 16853 95
all 16854
imp 16855 95
imp 16852 16856
imp 16847 16857
* 445 3663
+ 133 16859
s 16860
+ 16861 0
= 16862 20
imp 16863 95
all 16864
imp 16865 95
= 16862 8
imp 16867 95
all 16868
imp 16869 95
imp 114 16870
imp 16866 16871
all 16872
+ 4196 9
s 16828
spec 131 16875 4454
spec 16873 16874 16876
spec 16858 16828 16877
+ 16875 1
= 16879 16874
spec 16837 1 4454
+ 16822 1
= 16882 0
= 0 16830
= 16830 0
+ 54 15909
+ 16054 16886
+ 16053 15909
= 16888 15909
+ 12420 15923
= 16890 15923
+ 54 15923
+ 16059 16892
= 16893 15928
imp 16891 16894
imp 15429 16895
+ 10085 16293
= 16897 8
+ 54 16293
+ 16065 16899
= 16900 4155
imp 16898 16901
imp 15429 16902
all 16903
+ 10094 16303
= 16905 8
+ 54 16303
+ 16071 16907
= 16908 1266
imp 16906 16909
imp 16302 16910
all 16911
all 16912
spec 16519 15909 16520
spec 16913 4138 16914
spec 16904 15909 16915
spec 16896 0 16916
mp 15429 16917 16351
+ 10255 15977
= 16919 15977
imp 10200 16920
imp 10200 16921
= 16919 9811
imp 10260 16923
imp 10200 16924
all 16925
= 16919 1266
imp 10260 16927
imp 10216 16928
all 16929
all 16930
spec 16545 57 16546
spec 16931 57 16932
spec 16926 57 16933
spec 16922 8 16934
mp 10200 16935 10251
mp 10200 16936 10251
mp 16889 16918 16937
= 9 16886
= 16830 16557
imp 12636 16940
imp 16556 16941
= 16843 11
imp 10305 16943
imp 16561 16944
all 16945
spec 16572 9 16573
spec 16946 16054 16947
spec 16942 16886 16948
mp 16554 16949 16737
+ 16052 15914
+ 16058 15925
= 16952 16892
imp 16415 16953
imp 10254 16954
+ 12691 12855
= 16956 10261
imp 16422 16957
imp 10254 16958
all 16959
+ 10887 11160
= 16961 1266
imp 16430 16962
imp 10266 16963
all 16964
all 16965
+ 10895 9842
= 16967 1266
imp 16079 16968
imp 10266 16969
all 16970
all 16971
all 16972
spec 10288 15915 10289
spec 16973 15913 16974
spec 16966 1 16975
spec 16960 15909 16976
spec 16955 0 16977
mp 10254 16978 10295
mp 16413 16979 16469
= 10770 16100
imp 320 16981
imp 12740 16982
spec 12736 16052 12737
spec 16983 15914 16984
mp 16098 16985 16117
mp 16006 16986 16047
subst 12650 16951 16886 16980 16987
subst 12636 12649 16886 16988 12785
mp 16939 16950 16989
subst 16885 16887 15910 16938 16990
refl 16874
law 16992
subst 16884 16874 15910 16991 16993
= 16875 15910
= 16822 16383
= 16882 16385
imp 2637 16997
imp 16996 16998
= 16841 8
+ 16841 1
= 17001 11
imp 2637 17002
imp 17000 17003
all 17004
= 16861 8
+ 16861 20
= 17007 11
imp 320 17008
imp 17006 17009
all 17010
all 17011
spec 1960 16875 4454
spec 17012 1 17013
spec 17005 15910 17014
spec 16999 16282 17015
= 16822 0
+ 57 16828
+ 57 16821
= 17019 0
= 16828 16410
= 16821 0
= 17019 16100
imp 17022 17023
imp 12740 17024
= 16840 0
+ 57 16840
= 17027 11
imp 17026 17028
imp 10964 17029
all 17030
spec 10975 16828 10976
spec 17031 16052 17032
spec 17025 16410 17033
mp 16098 17034 16117
+ 15914 16054
+ 15913 16053
= 17037 15913
+ 12827 12420
= 17039 12827
+ 15925 16059
= 17041 16416
imp 17040 17042
imp 15921 17043
+ 11080 10085
= 17045 8
+ 12855 16065
= 17047 4155
imp 17046 17048
imp 15921 17049
all 17050
+ 11087 10094
= 17052 8
+ 11160 16071
= 17054 1266
imp 17053 17055
imp 15940 17056
all 17057
all 17058
spec 15959 16053 15969
spec 17059 4138 17060
spec 17051 15913 17061
spec 17044 0 17062
mp 15921 17063 15974
+ 11187 10255
= 17065 11187
imp 10254 17066
imp 9778 17067
= 17065 9811
imp 10449 17069
imp 9778 17070
all 17071
= 17065 1266
imp 10449 17073
imp 9816 17074
all 17075
all 17076
spec 15996 1 15997
spec 17077 57 17078
spec 17072 1 17079
spec 17068 8 17080
mp 9778 17081 9877
mp 10254 17082 10295
mp 17038 17064 17083
= 16821 16009
imp 16099 17085
imp 16007 17086
= 16840 11
imp 16104 17088
imp 319 17089
all 17090
spec 16022 4198 16023
spec 17091 15914 17092
spec 17087 16054 17093
mp 16006 17094 16047
mp 16097 17095 16272
subst 17022 17036 16410 17084 17096
mp 17021 17035 17097
subst 17020 16411 15910 16470 17098
spec 1962 16828 4454
subst 17017 17018 15910 17099 17100
mp 16995 17016 17101
mp 16381 17102 16735
subst 16883 16283 15910 16380 17103
subst 16883 15910 16874 16994 17104
mp 16880 16881 17105
intro 17106
mp 16839 16878 17107
+ 4140 0
= 17109 20
imp 17110 95
all 17111
imp 17112 95
+ 15037 0
= 17114 118
imp 17115 95
all 17116
imp 17117 95
= 16848 141
imp 17119 95
all 17120
imp 17121 95
imp 16816 17122
imp 17118 17123
+ 15883 0
= 17125 133
imp 17126 95
all 17127
imp 17128 95
+ 16567 0
= 17130 12055
imp 17131 95
all 17132
imp 17133 95
imp 114 17134
imp 17129 17135
all 17136
+ 16662 1
+ 17138 0
= 17139 118
imp 17140 95
all 17141
imp 17142 95
+ 17138 20
+ 17144 0
= 17145 141
imp 17146 95
all 17147
imp 17148 95
imp 114 17149
imp 17143 17150
all 17151
all 17152
spec 150 4196 4454
spec 17153 8 17154
spec 17137 9 17155
spec 17124 4198 17156
= 17114 8
imp 17158 95
all 17159
imp 17160 95
imp 16577 17161
spec 116 4196 4454
spec 17162 8 17163
mp 4197 17164 4454
mp 17113 17157 17165
mp 16811 17166 4454
mp 16835 17108 17167
mp 16827 16829 17168
intro 17169
mp 16812 16820 17170
mp 15813 16807 17171
intro 17172
gen 17173
gen 17174
mp 4202 4454 17175
* 445 13967
+ 17177 0
= 17178 4143
imp 17179 95
all 17180
imp 17181 95
+ 4143 0
= 17183 17177
imp 17184 95
all 17185
imp 17186 95
+ 4156 0
= 17188 8
imp 17189 95
all 17190
imp 17191 95
= 11 4156
imp 17193 95
all 17194
imp 17195 95
= 4143 0
imp 17196 17197
imp 17192 17198
spec 220 4205 4454
spec 17199 4207 17200
s 17177
+ 17202 0
= 17203 4143
imp 17204 95
all 17205
imp 17206 95
imp 17207 95
* 445 13086
s 17209
+ 17210 0
= 17211 8
imp 17212 95
all 17213
imp 17214 95
imp 17215 95
= 11 17209
imp 17217 95
all 17218
imp 17219 95
imp 17216 17220
spec 1305 4207 4454
spec 17221 4205 17222
+ 4173 4143
s 17224
+ 17225 0
= 17226 17224
imp 17227 95
all 17228
imp 17229 95
+ 4203 4205
spec 187 17231 4454
+ 20 17202
+ 17233 0
= 17234 17224
imp 17235 95
all 17236
imp 17237 95
= 17226 17233
imp 17239 95
all 17240
imp 17241 95
+ 15034 4156
s 17243
+ 17244 0
+ 118 17210
= 17245 17246
imp 17247 95
all 17248
imp 17249 95
+ 17246 0
= 17251 8
imp 17252 95
all 17253
imp 17254 95
= 17245 8
imp 17256 95
all 17257
imp 17258 95
imp 17255 17259
imp 17250 17260
+ 15882 57
+ 17262 14815
s 17263
+ 17264 0
= 17265 20
imp 17266 95
all 17267
imp 17268 95
= 17265 8
imp 17270 95
all 17271
imp 17272 95
imp 114 17273
imp 17269 17274
all 17275
s 4207
+ 8 17277
s 17231
spec 131 17279 4454
spec 17276 17278 17280
spec 17261 17231 17281
+ 17279 1
= 17283 17278
spec 17240 1 4454
+ 17225 1
= 17286 0
+ 447 4137
+ 4154 17288
= 0 17233
= 17233 0
+ 9769 4137
+ 4154 17292
+ 15914 17293
+ 15913 17292
= 17295 17288
+ 1964 4137
+ 12827 17297
+ 4069 4137
= 17298 17299
+ 4154 17297
+ 15925 17301
+ 4154 17299
= 17302 17303
imp 17300 17304
imp 15921 17305
+ 9764 4137
+ 11080 17307
= 17308 8
+ 4154 17307
+ 12855 17310
= 17311 4155
imp 17309 17312
imp 15921 17313
all 17314
+ 9779 4137
+ 11087 17316
= 17317 8
+ 4154 17316
+ 11160 17319
= 17320 1266
imp 17318 17321
imp 15940 17322
all 17323
all 17324
spec 15959 17292 15969
spec 17325 4138 17326
spec 17315 17288 17327
spec 17306 0 17328
mp 15921 17329 15974
+ 1 4137
= 17331 4137
+ 54 4137
+ 11187 17333
+ 61 4137
= 17334 17335
imp 17332 17336
imp 9778 17337
= 17331 8
= 17334 9811
imp 17339 17340
imp 9778 17341
all 17342
= 17334 1266
imp 17339 17344
imp 9816 17345
all 17346
all 17347
spec 15996 4137 15997
spec 17348 57 17349
spec 17343 4137 17350
spec 17338 8 17351
mp 9778 17352 9877
spec 6 4137 4454
mp 17332 17353 17354
mp 17296 17330 17355
= 17277 17293
= 17202 0
= 17233 16009
imp 17358 17359
imp 16007 17360
= 17210 0
= 17246 11
imp 17362 17363
imp 319 17364
all 17365
spec 16022 17277 16023
spec 17366 15914 17367
spec 17361 17293 17368
mp 16006 17369 16047
+ 57 4207
+ 57 17177
= 17372 0
+ 9769 445
+ 4154 17374
+ 16052 17375
+ 15915 17374
= 17377 17292
+ 12551 12254
= 17379 17297
+ 4154 12254
+ 16058 17381
= 17382 17301
imp 17380 17383
imp 15921 17384
+ 9765 12262
= 17386 8
+ 4154 12262
+ 12691 17388
= 17389 4155
imp 17387 17390
imp 15921 17391
all 17392
+ 9780 12275
= 17394 8
+ 4154 12275
+ 10887 17396
= 17397 1266
imp 17395 17398
imp 15940 17399
all 17400
all 17401
spec 16086 17374 16087
spec 17402 4138 17403
spec 17393 17292 17404
spec 17385 0 17405
mp 15921 17406 15974
+ 57 445
= 17408 4137
+ 9998 12358
= 17410 17333
imp 17409 17411
imp 10254 17412
= 17408 8
= 17410 10261
imp 17414 17415
imp 10254 17416
all 17417
= 17410 1266
imp 17414 17419
imp 10266 17420
all 17421
all 17422
spec 10945 445 10946
spec 17423 1 17424
spec 17418 4137 17425
spec 17413 8 17426
mp 10254 17427 10295
= 17408 0
= 234 14089
spec 18 57 4454
spec 17430 445 17431
subst 17429 16158 4137 16169 17432
mp 17409 17428 17433
mp 17378 17407 17434
= 4207 17375
= 17177 0
= 17372 16100
imp 17437 17438
imp 12740 17439
= 17209 0
+ 57 17209
= 17442 11
imp 17441 17443
imp 10964 17444
all 17445
spec 10975 4207 10976
spec 17446 16052 17447
spec 17440 17375 17448
mp 16098 17449 16117
+ 2367 15915
* 445 17451
* 445 15915
= 17453 17374
+ 2367 12551
* 445 17455
= 17456 17381
imp 12585 17457
imp 16124 17458
= 12586 8
+ 2367 9765
* 445 17461
= 17462 4155
imp 17460 17463
imp 16124 17464
all 17465
+ 2367 9780
* 445 17467
= 17468 1266
imp 12594 17469
imp 16136 17470
all 17471
all 17472
spec 16149 15915 16150
spec 17473 4138 17474
spec 17466 17374 17475
spec 17459 0 17476
mp 16124 17477 16199
spec 12616 8 12629
mp 10499 17479 10550
mp 10555 17480 10593
mp 17454 17478 17481
= 4206 17451
= 17177 2367
imp 13968 17484
imp 10647 17485
= 13086 0
= 17209 65
imp 17487 17488
imp 10651 17489
all 17490
spec 10660 4206 10661
spec 17491 445 17492
spec 17486 17451 17493
mp 10647 17494 10666
+ 16119 16052
+ 16053 15915
= 17497 15915
+ 12420 12551
= 17499 12551
+ 16125 16058
= 17501 17455
imp 17500 17502
imp 9882 17503
= 10197 8
+ 13279 12691
= 17506 2421
imp 17505 17507
imp 9882 17508
all 17509
= 10201 8
+ 13286 10887
= 17512 1266
imp 17511 17513
imp 9901 17514
all 17515
all 17516
+ 13293 9842
= 17518 1266
imp 16511 17519
imp 9901 17520
all 17521
all 17522
all 17523
spec 9929 16053 9942
spec 17524 15915 17525
spec 17517 445 17526
spec 17510 15915 17527
spec 17504 0 17528
mp 9882 17529 9948
spec 10259 8 10293
mp 10254 17531 10295
mp 10200 17532 10251
mp 17498 17530 17533
= 1883 13221
+ 13221 0
= 13967 17536
imp 10981 17537
imp 17535 17538
= 3321 8
= 13086 11
imp 10981 17541
imp 17540 17542
all 17543
all 10480
spec 1960 2367 4454
spec 17545 57 17546
spec 17544 16119 17547
spec 17539 16052 17548
mp 16205 17549 16270
mp 16098 17550 16117
subst 13968 17496 17451 17534 17551
mp 17483 17495 17552
subst 17437 17452 17375 17482 17553
mp 17436 17450 17554
subst 17373 17376 17293 17435 17555
spec 1962 4207 4454
subst 17358 17371 17293 17556 17557
mp 17357 17370 17558
subst 17291 17294 17289 17356 17559
refl 17278
law 17561
subst 17290 17278 17289 17560 17562
+ 17289 16282
+ 17288 16053
= 17565 17288
+ 17299 12420
= 17567 17299
+ 17303 16288
= 17569 17303
imp 17568 17570
imp 15429 17571
+ 5226 4137
+ 17573 10085
= 17574 8
+ 4154 17573
+ 17576 12469
= 17577 4155
imp 17575 17578
imp 15429 17579
all 17580
+ 5229 4137
+ 17582 10094
= 17583 8
+ 4154 17582
+ 17585 10203
= 17586 1266
imp 17584 17587
imp 16302 17588
all 17589
all 17590
+ 5279 4137
+ 17592 118
= 17593 8
+ 4154 17592
+ 17595 9842
= 17596 1266
imp 17594 17597
imp 16302 17598
all 17599
all 17600
all 17601
spec 16332 17288 16345
spec 17602 16053 17603
spec 17591 4138 17604
spec 17581 17288 17605
spec 17572 0 17606
mp 15429 17607 16351
+ 4137 1
= 17609 4137
+ 17335 10255
= 17611 17335
imp 17610 17612
imp 9778 17613
= 17609 8
= 17611 9811
imp 17615 17616
imp 9778 17617
all 17618
= 17611 1266
imp 17615 17620
imp 9816 17621
all 17622
all 17623
+ 4137 118
= 17625 8
+ 17335 9842
= 17627 1266
imp 17626 17628
imp 9816 17629
all 17630
all 17631
all 17632
spec 9858 4137 9871
spec 17633 1 17634
spec 17624 57 17635
spec 17619 4137 17636
spec 17614 8 17637
mp 9778 17638 9877
spec 3 4137 4454
mp 17610 17639 17640
mp 17566 17608 17641
= 17279 17289
+ 4139 17299
= 17225 17644
+ 17644 0
= 17286 17646
imp 2637 17647
imp 17645 17648
= 17244 8
+ 17244 1
= 17651 11
imp 2637 17652
imp 17650 17653
all 17654
= 17264 8
+ 17264 20
= 17657 11
imp 320 17658
imp 17656 17659
all 17660
all 17661
spec 1960 17279 4454
spec 17662 1 17663
spec 17655 17289 17664
spec 17649 16282 17665
= 17225 0
+ 57 17231
+ 57 17224
= 17669 0
+ 447 445
+ 4154 17671
+ 16052 17672
+ 15915 17671
= 17674 17288
+ 4069 445
+ 12551 17676
= 17677 17299
+ 4154 17676
+ 16058 17679
= 17680 17303
imp 17678 17681
imp 15921 17682
+ 5226 445
+ 9765 17684
= 17685 8
+ 4154 17684
+ 12691 17687
= 17688 4155
imp 17686 17689
imp 15921 17690
all 17691
+ 5229 445
+ 9780 17693
= 17694 8
+ 4154 17693
+ 10887 17696
= 17697 1266
imp 17695 17698
imp 15940 17699
all 17700
all 17701
spec 16086 17671 16087
spec 17702 4138 17703
spec 17692 17288 17704
spec 17683 0 17705
mp 15921 17706 15974
+ 61 445
+ 9998 17708
= 17709 17335
imp 17409 17710
imp 10200 17711
= 17709 9811
imp 17414 17713
imp 10200 17714
all 17715
= 17709 1266
imp 17414 17717
imp 10216 17718
all 17719
all 17720
spec 16462 445 16463
spec 17721 57 17722
spec 17716 4137 17723
spec 17712 8 17724
mp 10200 17725 10251
mp 17409 17726 17433
mp 17675 17707 17727
= 17231 17672
= 17224 0
= 17669 16100
imp 17730 17731
imp 12740 17732
= 17243 0
+ 57 17243
= 17735 11
imp 17734 17736
imp 10964 17737
all 17738
spec 10975 17231 10976
spec 17739 16052 17740
spec 17733 17672 17741
mp 16098 17742 16117
+ 15916 16886
+ 15915 15909
= 17745 17671
+ 12551 15923
= 17747 17676
+ 15926 16892
= 17749 17679
imp 17748 17750
imp 15429 17751
+ 9765 16293
= 17753 8
+ 15934 16899
= 17755 4155
imp 17754 17756
imp 15429 17757
all 17758
+ 9780 16303
= 17760 8
+ 15943 16907
= 17762 1266
imp 17761 17763
imp 16302 17764
all 17765
all 17766
+ 4154 9799
+ 17768 9842
= 17769 1266
imp 16079 17770
imp 16302 17771
all 17772
all 17773
all 17774
spec 16332 15915 16345
spec 17775 15909 17776
spec 17767 4138 17777
spec 17759 17671 17778
spec 17752 0 17779
mp 15429 17780 16351
+ 9998 15977
= 17782 17708
imp 13172 17783
imp 10200 17784
= 17782 9811
imp 13177 17786
imp 10200 17787
all 17788
= 17782 1266
imp 13177 17790
imp 10216 17791
all 17792
all 17793
spec 16462 57 16463
spec 17794 57 17795
spec 17789 445 17796
spec 17785 8 17797
mp 10200 17798 10251
mp 13172 17799 13200
mp 17746 17781 17800
= 4205 16886
= 4203 15916
+ 4139 12551
= 4173 17804
+ 17804 0
= 17224 17806
imp 17197 17807
imp 17805 17808
= 15034 8
= 4156 0
= 17243 11
imp 17811 17812
imp 17810 17813
all 17814
= 17262 8
+ 17262 20
= 17817 11
imp 320 17818
imp 17816 17819
all 17820
all 17821
spec 1960 4203 4454
spec 17822 4205 17823
spec 17815 15916 17824
spec 17809 16886 17825
= 4173 0
+ 16054 16052
+ 16059 16058
= 17829 15926
imp 17500 17830
imp 15429 17831
+ 16065 12691
= 17833 4155
imp 17505 17834
imp 15429 17835
all 17836
+ 16071 10887
= 17838 1266
imp 17511 17839
imp 16302 17840
all 17841
all 17842
spec 16519 15915 16520
spec 17843 4138 17844
spec 17837 15915 17845
spec 17832 0 17846
mp 15429 17847 16351
mp 17498 17848 17533
= 4173 16557
imp 10981 17850
imp 16607 17851
= 15034 11
imp 10981 17853
imp 16611 17854
all 17855
spec 16622 57 16623
spec 17856 16054 17857
spec 17852 16052 17858
mp 16606 17859 16729
mp 16098 17860 16117
subst 17827 17828 15916 17849 17861
mp 17803 17826 17862
+ 15914 16052
+ 15925 16058
= 17865 16892
imp 15924 17866
imp 10254 17867
+ 12855 12691
= 17869 10261
imp 15933 17870
imp 10254 17871
all 17872
+ 11160 10887
= 17874 1266
imp 15942 17875
imp 10266 17876
all 17877
all 17878
+ 11167 9842
= 17880 1266
imp 15951 17881
imp 10266 17882
all 17883
all 17884
all 17885
spec 10288 15913 10289
spec 17886 15915 17887
spec 17879 1 17888
spec 17873 15909 17889
spec 17868 0 17890
mp 10254 17891 10295
mp 15919 17892 16003
= 4143 16009
imp 10981 17894
imp 16007 17895
= 4156 11
imp 10981 17897
imp 319 17898
all 17899
spec 16022 57 16023
spec 17900 15914 17901
spec 17896 16052 17902
mp 16006 17903 16047
mp 16098 17904 16117
subst 17197 17864 16886 17893 17905
mp 17802 17863 17906
subst 17730 17744 17672 17801 17907
mp 17729 17743 17908
subst 17670 17673 17289 17728 17909
spec 1962 17231 4454
subst 17667 17668 17289 17910 17911
mp 17643 17666 17912
mp 16381 17913 16735
subst 17287 17564 17289 17642 17914
subst 17287 17289 17278 17563 17915
mp 17284 17285 17916
intro 17917
mp 17242 17282 17918
= 28 4173
imp 17920 95
all 17921
imp 17922 95
= 119 15034
imp 17924 95
all 17925
imp 17926 95
+ 15034 8
= 17251 17928
imp 17929 95
all 17930
imp 17931 95
imp 17215 17932
imp 17927 17933
= 134 17262
imp 17935 95
all 17936
imp 17937 95
+ 17262 8
= 140 17939
imp 17940 95
all 17941
imp 17942 95
imp 114 17943
imp 17938 17944
all 17945
spec 16787 4203 16788
spec 17946 17277 17947
spec 17934 4205 17948
= 8 4203
spec 16793 4203 16794
= 0 4173
refl 4203
law 17953
subst 17952 4203 8 4454 17954
mp 17950 17951 17955
mp 17923 17949 17956
mp 17207 17957 4454
mp 17238 17919 17958
mp 17230 17232 17959
intro 17960
mp 17208 17223 17961
mp 17187 17201 17962
s 4143
+ 17964 0
= 17965 17177
imp 17966 95
all 17967
imp 17968 95
imp 17969 95
s 4156
+ 17971 0
= 17972 8
imp 17973 95
all 17974
imp 17975 95
imp 17976 95
imp 17977 17196
spec 1305 4205 4454
spec 17978 4207 17979
+ 20 17177
s 17981
+ 17982 0
= 17983 17981
imp 17984 95
all 17985
imp 17986 95
+ 8 4207
spec 187 17988 4454
+ 4173 17964
+ 17990 0
= 17991 17981
imp 17992 95
all 17993
imp 17994 95
= 17983 17990
imp 17996 95
all 17997
imp 17998 95
+ 118 17209
s 18000
+ 18001 0
+ 15034 17971
= 18002 18003
imp 18004 95
all 18005
imp 18006 95
+ 18003 0
= 18008 8
imp 18009 95
all 18010
imp 18011 95
= 18002 8
imp 18013 95
all 18014
imp 18015 95
imp 18012 18016
imp 18007 18017
* 445 9758
+ 133 18019
s 18020
+ 18021 0
= 18022 20
imp 18023 95
all 18024
imp 18025 95
= 18022 8
imp 18027 95
all 18028
imp 18029 95
imp 114 18030
imp 18026 18031
all 18032
s 4205
+ 4203 18034
s 17988
spec 131 18036 4454
spec 18033 18035 18037
spec 18018 17988 18038
+ 18036 1
= 18040 18035
spec 17997 1 4454
+ 17982 1
= 18043 0
= 0 17990
= 17990 0
+ 54 17671
+ 15916 18047
+ 54 17676
+ 15926 18049
= 18050 17303
imp 17678 18051
imp 15429 18052
+ 54 17684
+ 15934 18054
= 18055 4155
imp 17686 18056
imp 15429 18057
all 18058
+ 54 17693
+ 15943 18060
= 18061 1266
imp 17695 18062
imp 16302 18063
all 18064
all 18065
spec 17775 17671 17776
spec 18066 4138 18067
spec 18059 17288 18068
spec 18053 0 18069
mp 15429 18070 16351
mp 17675 18071 17727
= 18034 18047
= 17964 0
= 17990 17806
imp 18074 18075
imp 17805 18076
= 17971 0
= 18003 11
imp 18078 18079
imp 17810 18080
all 18081
spec 17822 18034 17823
spec 18082 15916 18083
spec 18077 18047 18084
mp 17803 18085 17862
= 15353 0
+ 16052 16886
+ 16058 16892
= 18089 18049
imp 17748 18090
imp 10254 18091
+ 12691 16899
= 18093 10261
imp 17754 18094
imp 10254 18095
all 18096
+ 10887 16907
= 18098 1266
imp 17761 18099
imp 10266 18100
all 18101
all 18102
spec 16973 15909 16974
spec 18103 1 18104
spec 18097 17671 18105
spec 18092 0 18106
mp 10254 18107 10295
mp 17746 18108 17800
= 15353 16100
imp 17197 18110
imp 12740 18111
+ 57 4156
= 18113 11
imp 17811 18114
imp 10964 18115
all 18116
spec 10975 4205 10976
spec 18117 16052 18118
spec 18112 16886 18119
mp 16098 18120 16117
mp 17802 18121 17906
subst 18087 18088 18047 18109 18122
spec 1962 4205 4454
subst 18074 15352 18047 18123 18124
mp 18073 18086 18125
subst 18046 18048 17289 18072 18126
refl 18035
law 18128
subst 18045 18035 17289 18127 18129
= 18036 17289
= 17982 17644
= 18043 17646
imp 2637 18133
imp 18132 18134
= 18001 8
+ 18001 1
= 18137 11
imp 2637 18138
imp 18136 18139
all 18140
= 18021 8
+ 18021 20
= 18143 11
imp 320 18144
imp 18142 18145
all 18146
all 18147
spec 1960 18036 4454
spec 18148 1 18149
spec 18141 17289 18150
spec 18135 16282 18151
= 17982 0
+ 57 17988
+ 57 17981
= 18155 0
= 17988 17672
= 17981 0
= 18155 16100
imp 18158 18159
imp 12740 18160
= 18000 0
+ 57 18000
= 18163 11
imp 18162 18164
imp 10964 18165
all 18166
spec 10975 17988 10976
spec 18167 16052 18168
spec 18161 17672 18169
mp 16098 18170 16117
+ 15914 17375
+ 15913 17374
= 18173 17671
+ 12827 12254
= 18175 17676
+ 15925 17381
= 18177 17679
imp 18176 18178
imp 15921 18179
+ 11080 12262
= 18181 8
+ 12855 17388
= 18183 4155
imp 18182 18184
imp 15921 18185
all 18186
+ 11087 12275
= 18188 8
+ 11160 17396
= 18190 1266
imp 18189 18191
imp 15940 18192
all 18193
all 18194
spec 15959 17374 15969
spec 18195 4138 18196
spec 18187 17671 18197
spec 18180 0 18198
mp 15921 18199 15974
+ 11187 12358
= 18201 17708
imp 9997 18202
imp 9778 18203
= 9996 8
= 18201 9811
imp 18205 18206
imp 9778 18207
all 18208
= 18201 1266
imp 18205 18210
imp 9816 18211
all 18212
all 18213
spec 15996 445 15997
spec 18214 57 18215
spec 18209 445 18216
spec 18204 8 18217
mp 9778 18218 9877
mp 9997 18219 10051
mp 18174 18200 18220
= 17981 16009
imp 17437 18222
imp 16007 18223
= 18000 11
imp 17441 18225
imp 319 18226
all 18227
spec 16022 4207 16023
spec 18228 15914 18229
spec 18224 17375 18230
mp 16006 18231 16047
mp 17436 18232 17554
subst 18158 18172 17672 18221 18233
mp 18157 18171 18234
subst 18156 17673 17289 17728 18235
spec 1962 17988 4454
subst 18153 18154 17289 18236 18237
mp 18131 18152 18238
mp 16381 18239 16735
subst 18044 17564 17289 17642 18240
subst 18044 17289 18035 18130 18241
mp 18041 18042 18242
intro 18243
mp 17999 18039 18244
+ 4173 0
= 18246 20
imp 18247 95
all 18248
imp 18249 95
+ 15034 0
= 18251 118
imp 18252 95
all 18253
imp 18254 95
= 18008 141
imp 18256 95
all 18257
imp 18258 95
imp 17976 18259
imp 18255 18260
+ 17262 0
= 18262 133
imp 18263 95
all 18264
imp 18265 95
+ 17817 0
= 18267 12055
imp 18268 95
all 18269
imp 18270 95
imp 114 18271
imp 18266 18272
all 18273
+ 16662 57
+ 18275 0
= 18276 118
imp 18277 95
all 18278
imp 18279 95
+ 18275 20
+ 18281 0
= 18282 141
imp 18283 95
all 18284
imp 18285 95
imp 114 18286
imp 18280 18287
all 18288
all 18289
spec 150 4203 4454
spec 18290 8 18291
spec 18274 18034 18292
spec 18261 4207 18293
= 18251 8
imp 18295 95
all 18296
imp 18297 95
imp 17827 18298
spec 116 4203 4454
spec 18299 8 18300
mp 4204 18301 4454
mp 18250 18294 18302
mp 17969 18303 4454
mp 17995 18245 18304
mp 17987 17989 18305
intro 18306
mp 17970 17980 18307
mp 17182 17963 18308
intro 18309
gen 18310
gen 18311
mp 4211 17176 18312
intro 18313
mp 4214 15807 18314
intro 18315
mp 4217 15584 18316
intro 18317
mp 4220 15401 18318
intro 18319
mp 4223 15219 18320
intro 18321
mp 4226 14790 18322
intro 18323
mp 4229 13966 18324
intro 18325
intro 18326
imp 2494 4006
imp 2379 18328
imp 3968 18329
imp 2470 18330
all 18331
all 18332
all 18333
all 18334
all 18335
all 18336
all 18337
= 2133 2067
imp 18339 95
imp 2131 18340
imp 18341 95
imp 18342 95
all 18343
imp 18344 95
imp 2127 18345
imp 18346 95
imp 2123 18347
imp 18348 95
imp 18349 2508
imp 2470 18350
all 18351
all 18352
all 18353
all 18354
all 18355
all 18356
all 18357
imp 18358 10965
spec 2641 118 4454
spec 18359 4034 18360
imp 18337 4016
all 18362
ind 18337
imp 231 3199
imp 1445 18365
imp 2677 3204
imp 1445 18367
imp 2657 3603
imp 2657 3607
imp 18370 95
imp 18369 18371
imp 18372 95
imp 18373 95
imp 18368 18374
imp 18375 95
imp 18376 95
imp 18366 18377
imp 18378 95
+ 3993 551
= 244 18380
imp 18381 95
imp 242 18382
imp 18383 95
imp 18384 95
all 18385
imp 18386 95
imp 238 18387
imp 18388 95
imp 233 18389
imp 18390 95
imp 18391 2434
imp 3556 18392
imp 2379 18393
imp 3968 18394
imp 3521 18395
all 18396
all 18397
all 18398
all 18399
all 18400
all 18401
imp 18379 18402
imp 5359 18403
imp 3922 18404
imp 3886 18405
imp 1810 18406
imp 1314 18407
imp 1691 18408
* 3839 8
= 0 18410
imp 2121 18411
* 3380 20
= 0 18413
imp 2122 18414
= 0 5752
imp 232 18416
imp 231 18417
imp 2783 18418
imp 2849 18419
imp 2695 3840
imp 231 18421
imp 2783 18422
imp 2849 18423
imp 2677 3382
imp 2783 18425
imp 2849 18426
imp 2677 3387
imp 2783 18428
imp 2849 18429
imp 18430 95
imp 18427 18431
imp 18432 95
imp 18433 95
imp 18424 18434
imp 18435 95
imp 18436 95
imp 18420 18437
imp 18438 95
imp 18439 95
imp 18415 18440
imp 18441 95
imp 18442 95
imp 18412 18443
imp 18444 95
imp 3051 18445
imp 3039 18446
imp 3026 18447
imp 9449 18448
imp 9438 18449
imp 14432 18450
imp 2963 18451
all 18452
all 18453
all 18454
all 18455
all 18456
all 18457
all 18458
all 18459
+ 14444 2315
= 2974 18461
imp 18462 95
imp 2972 18463
imp 18464 95
imp 18465 95
all 18466
imp 18467 95
imp 2968 18468
imp 18469 95
imp 2964 18470
imp 18471 95
+ 3887 1447
= 2988 18473
imp 18474 95
imp 2972 18475
imp 18476 95
imp 18477 95
all 18478
imp 18479 95
imp 2968 18480
imp 18481 95
imp 2986 18482
imp 18483 95
imp 3832 18448
imp 18484 18485
imp 18472 18486
imp 2963 18487
all 18488
all 18489
all 18490
all 18491
all 18492
all 18493
all 18494
all 18495
imp 232 3074
imp 2122 18497
imp 2695 3199
imp 2122 18499
imp 2676 3480
imp 2676 3482
imp 18502 95
imp 18501 18503
imp 18504 95
imp 18505 95
imp 18500 18506
imp 18507 95
imp 18508 95
imp 18498 18509
imp 18510 95
+ 14245 551
= 244 18512
imp 18513 95
imp 242 18514
imp 18515 95
imp 18516 95
all 18517
imp 18518 95
imp 238 18519
imp 18520 95
imp 233 18521
imp 18522 95
imp 18523 2434
imp 3556 18524
imp 2379 18525
imp 18349 18526
imp 3521 18527
all 18528
all 18529
all 18530
all 18531
all 18532
all 18533
imp 18511 18534
imp 5432 18535
imp 18496 18536
imp 18460 18537
imp 1810 18538
imp 1637 18539
imp 1443 18540
all 18541
= 2974 3380
imp 18543 95
imp 2972 18544
imp 18545 95
imp 18546 95
all 18547
imp 18548 95
imp 2968 18549
imp 18550 95
imp 2964 18551
imp 18552 95
= 2988 3372
imp 18554 95
imp 2972 18555
imp 18556 95
imp 18557 95
all 18558
imp 18559 95
imp 2968 18560
imp 18561 95
imp 2986 18562
imp 18563 95
= 3002 3376
imp 18565 95
imp 2972 18566
imp 18567 95
imp 18568 95
all 18569
imp 18570 95
imp 2968 18571
imp 18572 95
imp 3000 18573
imp 18574 95
* 5752 8
= 0 18576
imp 2121 18577
* 3839 20
= 0 18579
imp 2122 18580
= 0 5664
imp 232 18582
imp 231 18583
imp 2783 18584
imp 2849 18585
imp 2695 18416
imp 231 18587
imp 2783 18588
imp 2849 18589
imp 2677 3841
imp 2783 18591
imp 2849 18592
imp 2677 3845
imp 2783 18594
imp 2849 18595
imp 18596 95
imp 18593 18597
imp 18598 95
imp 18599 95
imp 18590 18600
imp 18601 95
imp 18602 95
imp 18586 18603
imp 18604 95
imp 18605 95
imp 18581 18606
imp 18607 95
imp 18608 95
imp 18578 18609
imp 18610 95
imp 3051 18611
imp 3039 18612
imp 3026 18613
imp 18575 18614
imp 18564 18615
imp 18553 18616
imp 2963 18617
all 18618
all 18619
all 18620
all 18621
all 18622
all 18623
all 18624
all 18625
* 445 3380
+ 18627 2145
= 2974 18628
imp 18629 95
imp 2972 18630
imp 18631 95
imp 18632 95
all 18633
imp 18634 95
imp 2968 18635
imp 18636 95
imp 2964 18637
imp 18638 95
+ 14444 1447
= 2988 18640
imp 18641 95
imp 2972 18642
imp 18643 95
imp 18644 95
all 18645
imp 18646 95
imp 2968 18647
imp 18648 95
imp 2986 18649
imp 18650 95
imp 9449 18614
imp 18651 18652
imp 18639 18653
imp 2963 18654
all 18655
all 18656
all 18657
all 18658
all 18659
all 18660
all 18661
all 18662
imp 3206 95
imp 3201 18664
imp 18665 95
imp 18666 95
imp 3196 18667
imp 18668 95
imp 18669 95
imp 3193 18670
imp 18671 95
+ 3443 551
= 244 18673
imp 18674 95
imp 242 18675
imp 18676 95
imp 18677 95
all 18678
imp 18679 95
imp 238 18680
imp 18681 95
imp 233 18682
imp 18683 95
imp 18684 2434
imp 3556 18685
imp 2379 18686
imp 2355 18687
imp 3521 18688
all 18689
all 18690
all 18691
all 18692
all 18693
all 18694
imp 18672 18695
imp 4754 18696
imp 18663 18697
imp 18626 18698
imp 1810 18699
imp 1637 18700
imp 1314 18701
all 18702
all 18703
= 2974 3839
imp 18705 95
imp 2972 18706
imp 18707 95
imp 18708 95
all 18709
imp 18710 95
imp 2968 18711
imp 18712 95
imp 2964 18713
imp 18714 95
= 2988 3380
imp 18716 95
imp 2972 18717
imp 18718 95
imp 18719 95
all 18720
imp 18721 95
imp 2968 18722
imp 18723 95
imp 2986 18724
imp 18725 95
= 3002 3372
imp 18727 95
imp 2972 18728
imp 18729 95
imp 18730 95
all 18731
imp 18732 95
imp 2968 18733
imp 18734 95
imp 3000 18735
imp 18736 95
* 5664 8
= 0 18738
imp 2121 18739
* 5752 20
= 0 18741
imp 2122 18742
= 0 5743
imp 232 18744
imp 231 18745
imp 2783 18746
imp 2849 18747
imp 2695 18582
imp 231 18749
imp 2783 18750
imp 2849 18751
imp 2677 18417
imp 2783 18753
imp 2849 18754
imp 2677 18421
imp 2783 18756
imp 2849 18757
imp 18758 95
imp 18755 18759
imp 18760 95
imp 18761 95
imp 18752 18762
imp 18763 95
imp 18764 95
imp 18748 18765
imp 18766 95
imp 18767 95
imp 18743 18768
imp 18769 95
imp 18770 95
imp 18740 18771
imp 18772 95
imp 3051 18773
imp 3039 18774
imp 3026 18775
imp 18737 18776
imp 18726 18777
imp 18715 18778
imp 2963 18779
all 18780
all 18781
all 18782
all 18783
all 18784
all 18785
all 18786
all 18787
* 445 3839
+ 18789 2145
= 2974 18790
imp 18791 95
imp 2972 18792
imp 18793 95
imp 18794 95
all 18795
imp 18796 95
imp 2968 18797
imp 18798 95
imp 2964 18799
imp 18800 95
+ 18627 1447
= 2988 18802
imp 18803 95
imp 2972 18804
imp 18805 95
imp 18806 95
all 18807
imp 18808 95
imp 2968 18809
imp 18810 95
imp 2986 18811
imp 18812 95
imp 3466 18776
imp 18813 18814
imp 18801 18815
imp 2963 18816
all 18817
all 18818
all 18819
all 18820
all 18821
all 18822
all 18823
all 18824
imp 232 3064
imp 231 18826
imp 2695 3069
imp 231 18828
imp 2677 18497
imp 2677 18499
imp 18831 95
imp 18830 18832
imp 18833 95
imp 18834 95
imp 18829 18835
imp 18836 95
imp 18837 95
imp 18827 18838
imp 18839 95
+ 3430 551
= 244 18841
imp 18842 95
imp 242 18843
imp 18844 95
imp 18845 95
all 18846
imp 18847 95
imp 238 18848
imp 18849 95
imp 233 18850
imp 18851 95
imp 18852 2434
imp 3556 18853
imp 2379 18854
imp 3532 18855
imp 3521 18856
all 18857
all 18858
all 18859
all 18860
all 18861
all 18862
imp 18840 18863
imp 4802 18864
imp 18825 18865
imp 18788 18866
imp 1810 18867
imp 1637 18868
imp 1314 18869
all 18870
all 18871
all 18872
= 2974 5752
imp 18874 95
imp 2972 18875
imp 18876 95
imp 18877 95
all 18878
imp 18879 95
imp 2968 18880
imp 18881 95
imp 2964 18882
imp 18883 95
= 2988 3839
imp 18885 95
imp 2972 18886
imp 18887 95
imp 18888 95
all 18889
imp 18890 95
imp 2968 18891
imp 18892 95
imp 2986 18893
imp 18894 95
* 5743 8
= 0 18896
imp 2121 18897
* 5664 20
= 0 18899
imp 2122 18900
= 0 5679
imp 232 18902
imp 231 18903
imp 2783 18904
imp 2849 18905
imp 2695 18744
imp 231 18907
imp 2783 18908
imp 2849 18909
imp 2677 18583
imp 2783 18911
imp 2849 18912
imp 2677 18587
imp 2783 18914
imp 2849 18915
imp 18916 95
imp 18913 18917
imp 18918 95
imp 18919 95
imp 18910 18920
imp 18921 95
imp 18922 95
imp 18906 18923
imp 18924 95
imp 18925 95
imp 18901 18926
imp 18927 95
imp 18928 95
imp 18898 18929
imp 18930 95
imp 3051 18931
imp 3039 18932
imp 3026 18933
imp 3371 18934
imp 18895 18935
imp 18884 18936
imp 2963 18937
all 18938
all 18939
all 18940
all 18941
all 18942
all 18943
all 18944
all 18945
* 445 5752
+ 18947 2145
= 2974 18948
imp 18949 95
imp 2972 18950
imp 18951 95
imp 18952 95
all 18953
imp 18954 95
imp 2968 18955
imp 18956 95
imp 2964 18957
imp 18958 95
+ 18789 1447
= 2988 18960
imp 18961 95
imp 2972 18962
imp 18963 95
imp 18964 95
all 18965
imp 18966 95
imp 2968 18967
imp 18968 95
imp 2986 18969
imp 18970 95
imp 3466 18934
imp 18971 18972
imp 18959 18973
imp 2963 18974
all 18975
all 18976
all 18977
all 18978
all 18979
all 18980
all 18981
all 18982
imp 3076 95
imp 3071 18984
imp 18985 95
imp 18986 95
imp 3066 18987
imp 18988 95
imp 18989 95
imp 3061 18990
imp 18991 95
imp 18992 3580
imp 5652 18993
imp 18983 18994
imp 18946 18995
imp 1810 18996
imp 1637 18997
imp 1314 18998
all 18999
all 19000
all 19001
all 19002
= 2974 5664
imp 19004 95
imp 2972 19005
imp 19006 95
imp 19007 95
all 19008
imp 19009 95
imp 2968 19010
imp 19011 95
imp 2964 19012
imp 19013 95
* 5679 8
= 0 19015
imp 2121 19016
* 5743 20
= 0 19018
imp 2122 19019
= 0 5694
imp 232 19021
imp 231 19022
imp 2783 19023
imp 2849 19024
imp 2695 18902
imp 231 19026
imp 2783 19027
imp 2849 19028
imp 2677 18745
imp 2783 19030
imp 2849 19031
imp 2677 18749
imp 2783 19033
imp 2849 19034
imp 19035 95
imp 19032 19036
imp 19037 95
imp 19038 95
imp 19029 19039
imp 19040 95
imp 19041 95
imp 19025 19042
imp 19043 95
imp 19044 95
imp 19020 19045
imp 19046 95
imp 19047 95
imp 19017 19048
imp 19049 95
imp 3051 19050
imp 3039 19051
imp 3026 19052
imp 3371 19053
imp 3360 19054
imp 19014 19055
imp 2963 19056
all 19057
all 19058
all 19059
all 19060
all 19061
all 19062
all 19063
all 19064
* 445 5664
+ 19066 2145
= 2974 19067
imp 19068 95
imp 2972 19069
imp 19070 95
imp 19071 95
all 19072
imp 19073 95
imp 2968 19074
imp 19075 95
imp 2964 19076
imp 19077 95
imp 3466 19053
imp 3455 19079
imp 19078 19080
imp 2963 19081
all 19082
all 19083
all 19084
all 19085
all 19086
all 19087
all 19088
all 19089
imp 231 3392
imp 231 3396
imp 2677 18826
imp 2677 18828
imp 19094 95
imp 19093 19095
imp 19096 95
imp 19097 95
imp 19092 19098
imp 19099 95
imp 19100 95
imp 19091 19101
imp 19102 95
imp 19103 3580
imp 5781 19104
imp 19090 19105
imp 19065 19106
imp 1810 19107
imp 1637 19108
imp 1314 19109
all 19110
all 19111
all 19112
all 19113
all 19114
* 5694 8
= 0 19116
imp 2121 19117
* 5679 20
= 0 19119
imp 2122 19120
= 0 5793
imp 232 19122
imp 231 19123
imp 2783 19124
imp 2849 19125
imp 2695 19021
imp 231 19127
imp 2783 19128
imp 2849 19129
imp 2677 18903
imp 2783 19131
imp 2849 19132
imp 2677 18907
imp 2783 19134
imp 2849 19135
imp 19136 95
imp 19133 19137
imp 19138 95
imp 19139 95
imp 19130 19140
imp 19141 95
imp 19142 95
imp 19126 19143
imp 19144 95
imp 19145 95
imp 19121 19146
imp 19147 95
imp 19148 95
imp 19118 19149
imp 19150 95
imp 3051 19151
imp 3039 19152
imp 3026 19153
imp 3371 19154
imp 3360 19155
imp 3349 19156
imp 2963 19157
all 19158
all 19159
all 19160
all 19161
all 19162
all 19163
all 19164
all 19165
imp 3466 19154
imp 3455 19167
imp 3442 19168
imp 2963 19169
all 19170
all 19171
all 19172
all 19173
all 19174
all 19175
all 19176
all 19177
imp 231 3849
imp 231 3853
imp 2677 3060
imp 2677 3065
imp 19182 95
imp 19181 19183
imp 19184 95
imp 19185 95
imp 19180 19186
imp 19187 95
imp 19188 95
imp 19179 19189
imp 19190 95
imp 19191 3580
imp 5888 19192
imp 19178 19193
imp 19166 19194
imp 1810 19195
imp 1637 19196
imp 1314 19197
all 19198
all 19199
all 19200
all 19201
all 19202
all 19203
* 5793 8
= 0 19205
imp 2121 19206
* 5694 20
= 0 19208
imp 2122 19209
= 0 5900
imp 232 19211
imp 231 19212
imp 2783 19213
imp 2849 19214
imp 2695 19122
imp 231 19216
imp 2783 19217
imp 2849 19218
imp 2677 19022
imp 2783 19220
imp 2849 19221
imp 19222 3400
imp 19223 95
imp 19224 95
imp 19219 19225
imp 19226 95
imp 19227 95
imp 19215 19228
imp 19229 95
imp 19230 95
imp 19210 19231
imp 19232 95
imp 19233 95
imp 19207 19234
imp 19235 95
imp 3051 19236
imp 3039 19237
imp 3026 19238
imp 3371 19239
imp 3360 19240
imp 3349 19241
imp 2963 19242
all 19243
all 19244
all 19245
all 19246
all 19247
all 19248
all 19249
all 19250
imp 3466 19239
imp 3455 19252
imp 3442 19253
imp 2963 19254
all 19255
all 19256
all 19257
all 19258
all 19259
all 19260
all 19261
all 19262
imp 3393 3486
imp 19264 95
imp 19265 95
imp 3388 19266
imp 19267 95
imp 19268 95
imp 3383 19269
imp 19270 95
imp 19271 3580
imp 5996 19272
imp 19263 19273
imp 19251 19274
imp 1810 19275
imp 1637 19276
imp 1314 19277
all 19278
all 19279
all 19280
all 19281
all 19282
all 19283
all 19284
* 5900 8
= 0 19286
imp 2121 19287
= 0 6008
imp 232 19289
imp 231 19290
imp 2783 19291
imp 2849 19292
imp 2695 19211
imp 231 19294
imp 2783 19295
imp 2849 19296
imp 19297 3403
imp 19298 95
imp 19299 95
imp 19293 19300
imp 19301 95
imp 19302 95
imp 3379 19303
imp 19304 95
imp 19305 95
imp 19288 19306
imp 19307 95
imp 3051 19308
imp 3039 19309
imp 3026 19310
imp 3371 19311
imp 3360 19312
imp 3349 19313
imp 2963 19314
all 19315
all 19316
all 19317
all 19318
all 19319
all 19320
all 19321
all 19322
imp 3466 19311
imp 3455 19324
imp 3442 19325
imp 2963 19326
all 19327
all 19328
all 19329
all 19330
all 19331
all 19332
all 19333
all 19334
imp 3846 3489
imp 19336 95
imp 19337 95
imp 3842 19338
imp 19339 95
imp 19340 3580
imp 6105 19341
imp 19335 19342
imp 19323 19343
imp 1810 19344
imp 1637 19345
imp 1314 19346
all 19347
all 19348
all 19349
all 19350
all 19351
all 19352
all 19353
all 19354
= 0 6117
imp 232 19356
imp 231 19357
imp 2783 19358
imp 2849 19359
imp 19360 3406
imp 19361 95
imp 19362 95
imp 3379 19363
imp 19364 95
imp 19365 95
imp 3375 19366
imp 19367 95
imp 3051 19368
imp 3039 19369
imp 3026 19370
imp 3371 19371
imp 3360 19372
imp 3349 19373
imp 2963 19374
all 19375
all 19376
all 19377
all 19378
all 19379
all 19380
all 19381
all 19382
imp 3466 19371
imp 3455 19384
imp 3442 19385
imp 2963 19386
all 19387
all 19388
all 19389
all 19390
all 19391
all 19392
all 19393
all 19394
imp 18418 3492
imp 19396 95
imp 19397 3580
imp 6240 19398
imp 19395 19399
imp 19383 19400
imp 1810 19401
imp 1637 19402
imp 1314 19403
all 19404
all 19405
all 19406
all 19407
all 19408
all 19409
all 19410
all 19411
all 19412
spec 3597 1447 4454
spec 19413 1026 19414
spec 19355 603 19415
spec 19285 551 19416
spec 19204 466 19417
spec 19115 276 19418
spec 19003 133 19419
spec 18873 118 19420
spec 18704 20 19421
spec 18542 8 19422
spec 18409 0 19423
mp 1314 19424 4454
mp 1637 19425 4454
mp 1810 19426 4454
mp 3429 19427 4454
mp 3478 19428 4454
mp 3479 19429 4454
mp 3494 19430 4454
mp 3580 18364 19431
= 2988 3888
imp 19433 95
imp 2972 19434
imp 19435 95
imp 19436 95
all 19437
imp 19438 95
imp 2968 19439
imp 19440 95
imp 2986 19441
imp 19442 95
imp 19443 18485
imp 18472 19444
imp 2963 19445
all 19446
all 19447
all 19448
all 19449
all 19450
all 19451
all 19452
all 19453
+ 14245 1026
= 244 19455
imp 19456 95
imp 242 19457
imp 19458 95
imp 19459 95
all 19460
imp 19461 95
imp 238 19462
imp 19463 95
imp 233 19464
imp 19465 95
imp 19466 2434
imp 3992 19467
imp 2379 19468
imp 18349 19469
imp 3957 19470
all 19471
all 19472
all 19473
all 19474
all 19475
all 19476
imp 19454 19477
imp 18460 19478
imp 1314 19479
imp 1691 19480
imp 1443 19481
+ 18627 3052
= 2974 19483
imp 19484 95
imp 2972 19485
imp 19486 95
imp 19487 95
all 19488
imp 19489 95
imp 2968 19490
imp 19491 95
imp 2964 19492
imp 19493 95
= 2988 18461
imp 19495 95
imp 2972 19496
imp 19497 95
imp 19498 95
all 19499
imp 19500 95
imp 2968 19501
imp 19502 95
imp 2986 19503
imp 19504 95
imp 19505 18652
imp 19494 19506
imp 2963 19507
all 19508
all 19509
all 19510
all 19511
all 19512
all 19513
all 19514
all 19515
+ 3443 603
= 244 19517
imp 19518 95
imp 242 19519
imp 19520 95
imp 19521 95
all 19522
imp 19523 95
imp 238 19524
imp 19525 95
imp 233 19526
imp 19527 95
imp 19528 2434
imp 3992 19529
imp 2379 19530
imp 2355 19531
imp 3957 19532
all 19533
all 19534
all 19535
all 19536
all 19537
all 19538
imp 19516 19539
imp 18626 19540
imp 1637 19541
imp 1443 19542
imp 2652 19543
all 19544
+ 18789 2306
= 2974 19546
imp 19547 95
imp 2972 19548
imp 19549 95
imp 19550 95
all 19551
imp 19552 95
imp 2968 19553
imp 19554 95
imp 2964 19555
imp 19556 95
= 2988 18628
imp 19558 95
imp 2972 19559
imp 19560 95
imp 19561 95
all 19562
imp 19563 95
imp 2968 19564
imp 19565 95
imp 2986 19566
imp 19567 95
imp 18575 18776
imp 19568 19569
imp 19557 19570
imp 2963 19571
all 19572
all 19573
all 19574
all 19575
all 19576
all 19577
all 19578
all 19579
= 2133 3052
imp 19581 95
imp 2131 19582
imp 19583 95
imp 19584 95
all 19585
imp 19586 95
imp 2127 19587
imp 19588 95
imp 2123 19589
imp 19590 95
+ 3430 603
= 244 19592
imp 19593 95
imp 242 19594
imp 19595 95
imp 19596 95
all 19597
imp 19598 95
imp 238 19599
imp 19600 95
imp 233 19601
imp 19602 95
imp 19603 2434
imp 3992 19604
imp 2379 19605
imp 19591 19606
imp 3957 19607
all 19608
all 19609
all 19610
all 19611
all 19612
all 19613
imp 19580 19614
imp 18788 19615
imp 1637 19616
imp 1314 19617
imp 2647 19618
all 19619
all 19620
= 3002 3380
imp 19622 95
imp 2972 19623
imp 19624 95
imp 19625 95
all 19626
imp 19627 95
imp 2968 19628
imp 19629 95
imp 3000 19630
imp 19631 95
imp 19632 18934
imp 18895 19633
imp 18884 19634
imp 2963 19635
all 19636
all 19637
all 19638
all 19639
all 19640
all 19641
all 19642
all 19643
+ 18947 2067
= 2974 19645
imp 19646 95
imp 2972 19647
imp 19648 95
imp 19649 95
all 19650
imp 19651 95
imp 2968 19652
imp 19653 95
imp 2964 19654
imp 19655 95
= 2988 18790
imp 19657 95
imp 2972 19658
imp 19659 95
imp 19660 95
all 19661
imp 19662 95
imp 2968 19663
imp 19664 95
imp 2986 19665
imp 19666 95
imp 18737 18934
imp 19667 19668
imp 19656 19669
imp 2963 19670
all 19671
all 19672
all 19673
all 19674
all 19675
all 19676
all 19677
all 19678
= 2133 2306
imp 19680 95
imp 2131 19681
imp 19682 95
imp 19683 95
all 19684
imp 19685 95
imp 2127 19686
imp 19687 95
imp 2123 19688
imp 19689 95
+ 3887 603
= 244 19691
imp 19692 95
imp 242 19693
imp 19694 95
imp 19695 95
all 19696
imp 19697 95
imp 238 19698
imp 19699 95
imp 233 19700
imp 19701 95
imp 19702 2434
imp 3992 19703
imp 2379 19704
imp 19690 19705
imp 3957 19706
all 19707
all 19708
all 19709
all 19710
all 19711
all 19712
imp 19679 19713
imp 19644 19714
imp 1637 19715
imp 1314 19716
imp 1691 19717
all 19718
all 19719
all 19720
= 2988 5752
imp 19722 95
imp 2972 19723
imp 19724 95
imp 19725 95
all 19726
imp 19727 95
imp 2968 19728
imp 19729 95
imp 2986 19730
imp 19731 95
= 3002 3839
imp 19733 95
imp 2972 19734
imp 19735 95
imp 19736 95
all 19737
imp 19738 95
imp 2968 19739
imp 19740 95
imp 3000 19741
imp 19742 95
imp 19743 19053
imp 19732 19744
imp 19014 19745
imp 2963 19746
all 19747
all 19748
all 19749
all 19750
all 19751
all 19752
all 19753
all 19754
+ 19066 2067
= 2974 19756
imp 19757 95
imp 2972 19758
imp 19759 95
imp 19760 95
all 19761
imp 19762 95
imp 2968 19763
imp 19764 95
imp 2964 19765
imp 19766 95
= 2988 18948
imp 19768 95
imp 2972 19769
imp 19770 95
imp 19771 95
all 19772
imp 19773 95
imp 2968 19774
imp 19775 95
imp 2986 19776
imp 19777 95
imp 19778 19054
imp 19767 19779
imp 2963 19780
all 19781
all 19782
all 19783
all 19784
all 19785
all 19786
all 19787
all 19788
+ 14444 603
= 244 19790
imp 19791 95
imp 242 19792
imp 19793 95
imp 19794 95
all 19795
imp 19796 95
imp 238 19797
imp 19798 95
imp 233 19799
imp 19800 95
imp 19801 2434
imp 3992 19802
imp 2379 19803
imp 3968 19804
imp 3957 19805
all 19806
all 19807
all 19808
all 19809
all 19810
all 19811
imp 19789 19812
imp 19755 19813
imp 1637 19814
imp 1314 19815
imp 1691 19816
all 19817
all 19818
all 19819
all 19820
= 2974 5743
imp 19822 95
imp 2972 19823
imp 19824 95
imp 19825 95
all 19826
imp 19827 95
imp 2968 19828
imp 19829 95
imp 2964 19830
imp 19831 95
= 2988 5664
imp 19833 95
imp 2972 19834
imp 19835 95
imp 19836 95
all 19837
imp 19838 95
imp 2968 19839
imp 19840 95
imp 2986 19841
imp 19842 95
imp 3832 19154
imp 19843 19844
imp 19832 19845
imp 2963 19846
all 19847
all 19848
all 19849
all 19850
all 19851
all 19852
all 19853
all 19854
* 445 5743
+ 19856 2067
= 2974 19857
imp 19858 95
imp 2972 19859
imp 19860 95
imp 19861 95
all 19862
imp 19863 95
imp 2968 19864
imp 19865 95
imp 2964 19866
imp 19867 95
= 2988 19067
imp 19869 95
imp 2972 19870
imp 19871 95
imp 19872 95
all 19873
imp 19874 95
imp 2968 19875
imp 19876 95
imp 2986 19877
imp 19878 95
imp 19879 19155
imp 19868 19880
imp 2963 19881
all 19882
all 19883
all 19884
all 19885
all 19886
all 19887
all 19888
all 19889
imp 19890 4016
imp 19855 19891
imp 1637 19892
imp 1314 19893
imp 1691 19894
all 19895
all 19896
all 19897
all 19898
all 19899
= 2974 5679
imp 19901 95
imp 2972 19902
imp 19903 95
imp 19904 95
all 19905
imp 19906 95
imp 2968 19907
imp 19908 95
imp 2964 19909
imp 19910 95
imp 2677 19026
imp 2783 19912
imp 2849 19913
imp 19914 95
imp 19222 19915
imp 19916 95
imp 19917 95
imp 19219 19918
imp 19919 95
imp 19920 95
imp 19215 19921
imp 19922 95
imp 19923 95
imp 19210 19924
imp 19925 95
imp 19926 95
imp 19207 19927
imp 19928 95
imp 3051 19929
imp 3039 19930
imp 3026 19931
imp 3832 19932
imp 3821 19933
imp 19911 19934
imp 2963 19935
all 19936
all 19937
all 19938
all 19939
all 19940
all 19941
all 19942
all 19943
* 445 5679
+ 19945 2067
= 2974 19946
imp 19947 95
imp 2972 19948
imp 19949 95
imp 19950 95
all 19951
imp 19952 95
imp 2968 19953
imp 19954 95
imp 2964 19955
imp 19956 95
imp 3371 19932
imp 3910 19958
imp 19957 19959
imp 2963 19960
all 19961
all 19962
all 19963
all 19964
all 19965
all 19966
all 19967
all 19968
imp 19969 4016
imp 19944 19970
imp 1637 19971
imp 1314 19972
imp 1691 19973
all 19974
all 19975
all 19976
all 19977
all 19978
all 19979
* 5793 20
= 0 19981
imp 2122 19982
imp 2677 19123
imp 2783 19984
imp 2849 19985
imp 2677 19127
imp 2783 19987
imp 2849 19988
imp 19989 95
imp 19986 19990
imp 19991 95
imp 19992 95
imp 19297 19993
imp 19994 95
imp 19995 95
imp 19293 19996
imp 19997 95
imp 19998 95
imp 19983 19999
imp 20000 95
imp 20001 95
imp 19288 20002
imp 20003 95
imp 3051 20004
imp 3039 20005
imp 3026 20006
imp 3832 20007
imp 3821 20008
imp 3810 20009
imp 2963 20010
all 20011
all 20012
all 20013
all 20014
all 20015
all 20016
all 20017
all 20018
imp 3371 20007
imp 3910 20020
imp 3899 20021
imp 2963 20022
all 20023
all 20024
all 20025
all 20026
all 20027
all 20028
all 20029
all 20030
imp 20031 4016
imp 20019 20032
imp 1637 20033
imp 1314 20034
imp 1691 20035
all 20036
all 20037
all 20038
all 20039
all 20040
all 20041
all 20042
* 6008 8
= 0 20044
imp 2121 20045
* 5900 20
= 0 20047
imp 2122 20048
imp 2695 19289
imp 231 20050
imp 2783 20051
imp 2849 20052
imp 2677 19212
imp 2783 20054
imp 2849 20055
imp 20056 3857
imp 20057 95
imp 20058 95
imp 20053 20059
imp 20060 95
imp 20061 95
imp 19360 20062
imp 20063 95
imp 20064 95
imp 20049 20065
imp 20066 95
imp 20067 95
imp 20046 20068
imp 20069 95
imp 3051 20070
imp 3039 20071
imp 3026 20072
imp 3832 20073
imp 3821 20074
imp 3810 20075
imp 2963 20076
all 20077
all 20078
all 20079
all 20080
all 20081
all 20082
all 20083
all 20084
imp 3371 20073
imp 3910 20086
imp 3899 20087
imp 2963 20088
all 20089
all 20090
all 20091
all 20092
all 20093
all 20094
all 20095
all 20096
imp 20097 4016
imp 20085 20098
imp 1637 20099
imp 1314 20100
imp 1691 20101
all 20102
all 20103
all 20104
all 20105
all 20106
all 20107
all 20108
all 20109
* 6117 8
= 0 20111
imp 2121 20112
= 0 6252
imp 232 20114
imp 231 20115
imp 2783 20116
imp 2849 20117
imp 2695 19356
imp 231 20119
imp 2783 20120
imp 2849 20121
imp 20122 3860
imp 20123 95
imp 20124 95
imp 20118 20125
imp 20126 95
imp 20127 95
imp 3838 20128
imp 20129 95
imp 20130 95
imp 20113 20131
imp 20132 95
imp 3051 20133
imp 3039 20134
imp 3026 20135
imp 3832 20136
imp 3821 20137
imp 3810 20138
imp 2963 20139
all 20140
all 20141
all 20142
all 20143
all 20144
all 20145
all 20146
all 20147
imp 3371 20136
imp 3910 20149
imp 3899 20150
imp 2963 20151
all 20152
all 20153
all 20154
all 20155
all 20156
all 20157
all 20158
all 20159
imp 20160 4016
imp 20148 20161
imp 1637 20162
imp 1314 20163
imp 1691 20164
all 20165
all 20166
all 20167
all 20168
all 20169
all 20170
all 20171
all 20172
all 20173
= 0 6385
imp 232 20175
imp 231 20176
imp 2783 20177
imp 2849 20178
imp 20179 3863
imp 20180 95
imp 20181 95
imp 3838 20182
imp 20183 95
imp 20184 95
imp 3835 20185
imp 20186 95
imp 3051 20187
imp 3039 20188
imp 3026 20189
imp 3832 20190
imp 3821 20191
imp 3810 20192
imp 2963 20193
all 20194
all 20195
all 20196
all 20197
all 20198
all 20199
all 20200
all 20201
imp 3371 20190
imp 3910 20203
imp 3899 20204
imp 2963 20205
all 20206
all 20207
all 20208
all 20209
all 20210
all 20211
all 20212
all 20213
imp 20214 4016
imp 20202 20215
imp 1637 20216
imp 1314 20217
imp 1691 20218
all 20219
all 20220
all 20221
all 20222
all 20223
all 20224
all 20225
all 20226
all 20227
all 20228
spec 4032 2145 4454
spec 20229 1447 20230
spec 20174 1026 20231
spec 20110 603 20232
spec 20043 551 20233
spec 19980 466 20234
spec 19900 276 20235
spec 19821 133 20236
spec 19721 118 20237
spec 19621 20 20238
spec 19545 8 20239
spec 19482 0 20240
mp 1691 20241 4454
mp 1314 20242 4454
mp 1637 20243 4454
mp 3886 20244 4454
mp 3922 20245 4454
intro 20246
gen 20247
mp 18363 19432 20248
mp 18338 18361 20249
intro 20250
intro 20251
intro 20252
intro 20253
intro 20254
intro 20255
intro 20256
gen 20257
gen 20258
gen 20259
gen 20260
gen 20261
gen 20262
gen 20263
gen 20264
gen 20265
gen 20266
gen 20267
mp 4053 18327 20268
intro 20269
= 298 2095
imp 20271 95
all 20272
imp 20273 95
+ 2100 118
= 20 20275
imp 20276 95
all 20277
imp 20278 95
imp 20279 95
imp 20274 20280
imp 20281 95
imp 20282 95
imp 2090 20283
imp 20284 95
imp 20285 95
imp 461 20286
imp 20287 95
imp 20288 95
all 20289
imp 20290 95
imp 20291 95
all 20292
imp 20293 95
imp 20294 95
all 20295
imp 2565 95
all 20297
imp 20298 95
spec 1224 445 4454
spec 20299 466 20300
= 226 3372
imp 20302 95
imp 225 20303
imp 20304 95
imp 20305 95
all 20306
imp 20307 95
imp 695 20308
imp 20309 95
imp 1235 20310
imp 20311 95
imp 20312 95
all 20313
imp 20314 95
spec 1243 3052 4454
spec 20315 0 20316
= 333 3376
imp 20318 95
imp 242 20319
imp 20320 95
imp 20321 95
all 20322
imp 20323 95
imp 238 20324
imp 20325 95
imp 332 20326
imp 20327 95
imp 20328 95
all 20329
spec 20315 8 20316
= 314 3376
imp 20332 95
imp 312 20333
imp 20334 95
imp 20335 95
all 20336
imp 20337 95
imp 768 20338
imp 20339 95
imp 6605 20340
imp 20341 95
imp 20342 95
all 20343
spec 20315 20 20316
imp 3051 95
all 20346
imp 232 3269
= 1266 276
imp 20349 95
all 20350
imp 20351 95
imp 20352 95
imp 270 20353
imp 20354 95
imp 695 20355
imp 20356 95
imp 20348 20357
imp 20358 95
imp 20359 95
all 20360
imp 20361 95
spec 1281 20 4454
spec 20362 445 20363
= 2145 0
= 175 3380
imp 20366 95
all 20367
imp 20368 95
imp 20369 2087
all 20370
all 20371
* 8171 8
s 20373
= 2939 20374
imp 20375 95
all 20376
imp 20377 95
* 0 20374
+ 20379 1026
= 20 20380
imp 20381 95
all 20382
imp 20383 95
imp 20384 95
imp 20378 20385
imp 20386 95
imp 20387 95
imp 20372 20388
imp 20389 95
imp 20390 95
imp 461 20391
imp 20392 95
imp 20393 95
all 20394
imp 20395 95
imp 20396 95
all 20397
imp 20398 95
= 551 603
imp 2356 20400
= 2092 445
imp 20402 95
all 20403
imp 20404 95
+ 2367 603
= 20406 1026
imp 20407 95
all 20408
imp 20409 95
imp 20410 95
imp 20405 20411
imp 20412 95
imp 2362 20413
imp 20414 95
imp 20401 20415
imp 20416 95
imp 4648 2741
* 1447 1026
+ 20419 0
= 20420 19546
imp 20421 95
imp 4657 20422
imp 20423 95
imp 20424 95
all 20425
imp 20426 95
imp 4653 20427
imp 20428 95
imp 20418 20429
imp 20430 95
= 175 5713
imp 20432 95
all 20433
imp 20434 95
imp 20435 2087
all 20436
all 20437
s 8171
* 20439 8
s 20440
= 9184 20441
imp 20442 95
all 20443
imp 20444 95
* 0 20441
+ 20446 2067
= 20 20447
imp 20448 95
all 20449
imp 20450 95
imp 20451 95
imp 20445 20452
imp 20453 95
imp 20454 95
imp 20438 20455
imp 20456 95
imp 20457 95
imp 461 20458
imp 20459 95
imp 20460 95
all 20461
imp 20462 95
imp 20463 95
all 20464
imp 20465 95
= 175 5715
imp 20467 95
all 20468
imp 20469 95
imp 20470 2087
all 20471
all 20472
s 3372
s 20474
* 20475 8
s 20476
= 9305 20477
imp 20478 95
all 20479
imp 20480 95
* 0 20477
+ 20482 2315
= 20 20483
imp 20484 95
all 20485
imp 20486 95
imp 20487 95
imp 20481 20488
imp 20489 95
imp 20490 95
imp 20473 20491
imp 20492 95
imp 20493 95
imp 461 20494
imp 20495 95
imp 20496 95
all 20497
imp 20498 95
imp 20499 95
all 20500
imp 20501 95
imp 3479 4648
* 2145 1447
+ 20504 0
+ 18947 3376
= 20505 20506
imp 20507 95
imp 4683 20508
imp 20509 95
imp 20510 95
all 20511
imp 20512 95
imp 4679 20513
imp 20514 95
imp 20503 20515
imp 20516 95
= 603 1026
imp 2356 20518
= 2939 445
imp 20520 95
all 20521
imp 20522 95
+ 2367 1026
= 20524 1447
imp 20525 95
all 20526
imp 20527 95
imp 20528 95
imp 20523 20529
imp 20530 95
imp 2362 20531
imp 20532 95
imp 20519 20533
imp 20534 95
= 175 3839
imp 20536 95
all 20537
imp 20538 95
imp 20539 2087
all 20540
all 20541
* 20474 8
s 20543
= 9007 20544
imp 20545 95
all 20546
imp 20547 95
* 0 20544
+ 20549 1447
= 20 20550
imp 20551 95
all 20552
imp 20553 95
imp 20554 95
imp 20548 20555
imp 20556 95
imp 20557 95
imp 20542 20558
imp 20559 95
imp 20560 95
imp 461 20561
imp 20562 95
imp 20563 95
all 20564
imp 20565 95
imp 20566 95
all 20567
imp 20568 95
= 9034 5752
imp 20570 95
imp 4604 20571
imp 20572 95
imp 20573 95
all 20574
imp 20575 95
imp 4600 20576
imp 20577 95
imp 9032 20578
imp 20579 95
= 603 0
imp 8980 20581
imp 20580 20582
imp 20569 20583
imp 20535 20584
imp 20517 20585
imp 20502 20586
= 175 5753
imp 20588 95
all 20589
imp 20590 95
imp 20591 2087
all 20592
all 20593
s 5713
* 20595 8
s 20596
= 7325 20597
imp 20598 95
all 20599
imp 20600 95
* 0 20597
+ 20602 3052
= 20 20603
imp 20604 95
all 20605
imp 20606 95
imp 20607 95
imp 20601 20608
imp 20609 95
imp 20610 95
imp 20594 20611
imp 20612 95
imp 20613 95
imp 461 20614
imp 20615 95
imp 20616 95
all 20617
imp 20618 95
imp 20619 95
all 20620
imp 20621 95
imp 5359 3479
= 234 2067
imp 20624 95
all 20625
imp 20626 95
= 10 2315
imp 20628 95
all 20629
imp 20630 95
* 2067 2145
+ 20632 0
+ 19066 3372
= 20633 20634
imp 20635 95
imp 20631 20636
imp 20637 95
imp 20638 95
all 20639
imp 20640 95
imp 20627 20641
imp 20642 95
imp 20623 20643
imp 20644 95
= 1026 1447
imp 2356 20646
= 9007 445
imp 20648 95
all 20649
imp 20650 95
+ 2367 1447
= 20652 2145
imp 20653 95
all 20654
imp 20655 95
imp 20656 95
imp 20651 20657
imp 20658 95
imp 2362 20659
imp 20660 95
imp 20647 20661
imp 20662 95
= 175 5752
imp 20664 95
all 20665
imp 20666 95
imp 20667 2087
all 20668
all 20669
* 5713 8
s 20671
= 7814 20672
imp 20673 95
all 20674
imp 20675 95
* 0 20672
+ 20677 2145
= 20 20678
imp 20679 95
all 20680
imp 20681 95
imp 20682 95
imp 20676 20683
imp 20684 95
imp 20685 95
imp 20670 20686
imp 20687 95
imp 20688 95
imp 461 20689
imp 20690 95
imp 20691 95
all 20692
imp 20693 95
imp 20694 95
all 20695
imp 20696 95
imp 2741 232
* 1026 20
+ 20699 0
= 20700 5664
imp 20701 95
imp 4630 20702
imp 20703 95
imp 20704 95
all 20705
imp 20706 95
imp 4626 20707
imp 20708 95
imp 20698 20709
imp 20710 95
= 1026 0
imp 2432 20712
imp 20711 20713
imp 20697 20714
imp 20663 20715
imp 20645 20716
imp 20622 20717
all 20718
= 175 5860
imp 20720 95
all 20721
imp 20722 95
imp 20723 2087
all 20724
all 20725
s 5715
* 20727 8
s 20728
= 8146 20729
imp 20730 95
all 20731
imp 20732 95
* 0 20729
+ 20734 2306
= 20 20735
imp 20736 95
all 20737
imp 20738 95
imp 20739 95
imp 20733 20740
imp 20741 95
imp 20742 95
imp 20726 20743
imp 20744 95
imp 20745 95
imp 461 20746
imp 20747 95
imp 20748 95
all 20749
imp 20750 95
imp 20751 95
all 20752
imp 20753 95
imp 5432 5359
= 234 2315
imp 20756 95
all 20757
imp 20758 95
= 10 3052
imp 20760 95
all 20761
imp 20762 95
* 2315 2067
+ 20764 0
+ 19856 3380
= 20765 20766
imp 20767 95
imp 20763 20768
imp 20769 95
imp 20770 95
all 20771
imp 20772 95
imp 20759 20773
imp 20774 95
imp 20755 20775
imp 20776 95
= 1495 5717
imp 20778 95
all 20779
imp 20780 95
+ 5722 276
= 20 20782
imp 20783 95
all 20784
imp 20785 95
imp 20786 95
imp 20781 20787
imp 20788 95
imp 20789 95
imp 5712 20790
imp 20791 95
imp 20792 95
imp 461 20793
imp 20794 95
imp 20795 95
all 20796
imp 20797 95
imp 20798 95
all 20799
imp 20800 95
= 244 5743
imp 20802 95
imp 242 20803
imp 20804 95
imp 20805 95
all 20806
imp 20807 95
imp 238 20808
imp 20809 95
imp 233 20810
imp 20811 95
= 1447 0
imp 2432 20813
imp 20812 20814
imp 20801 20815
imp 7830 20816
imp 20777 20817
imp 20754 20818
all 20819
all 20820
= 175 5968
imp 20822 95
all 20823
imp 20824 95
imp 20825 2087
all 20826
all 20827
s 5753
* 20829 8
s 20830
= 8172 20831
imp 20832 95
all 20833
imp 20834 95
* 0 20831
+ 20836 3376
= 20 20837
imp 20838 95
all 20839
imp 20840 95
imp 20841 95
imp 20835 20842
imp 20843 95
imp 20844 95
imp 20828 20845
imp 20846 95
imp 20847 95
imp 461 20848
imp 20849 95
imp 20850 95
all 20851
imp 20852 95
imp 20853 95
all 20854
imp 20855 95
imp 4754 5432
= 234 3052
imp 20858 95
all 20859
imp 20860 95
= 10 2306
imp 20862 95
all 20863
imp 20864 95
* 3052 2315
+ 20866 0
+ 19945 3839
= 20867 20868
imp 20869 95
imp 20865 20870
imp 20871 95
imp 20872 95
all 20873
imp 20874 95
imp 20861 20875
imp 20876 95
imp 20857 20877
imp 20878 95
= 118 2067
imp 2356 20880
= 2368 2315
imp 20882 95
all 20883
imp 20884 95
imp 20885 95
imp 2366 20886
imp 20887 95
imp 2362 20888
imp 20889 95
imp 20881 20890
imp 20891 95
= 1495 5755
imp 20893 95
all 20894
imp 20895 95
+ 5760 276
= 20 20897
imp 20898 95
all 20899
imp 20900 95
imp 20901 95
imp 20896 20902
imp 20903 95
imp 20904 95
imp 5750 20905
imp 20906 95
imp 20907 95
imp 461 20908
imp 20909 95
imp 20910 95
all 20911
imp 20912 95
imp 20913 95
all 20914
imp 20915 95
= 244 5679
imp 20917 95
imp 242 20918
imp 20919 95
imp 20920 95
all 20921
imp 20922 95
imp 238 20923
imp 20924 95
imp 233 20925
imp 20926 95
imp 20927 2434
imp 20916 20928
imp 20892 20929
imp 20879 20930
imp 20856 20931
all 20932
all 20933
all 20934
= 175 6077
imp 20936 95
all 20937
imp 20938 95
imp 20939 2087
all 20940
all 20941
+ 20474 0
s 5860
* 20944 8
s 20945
= 20943 20946
imp 20947 95
all 20948
imp 20949 95
* 0 20946
+ 20951 3372
= 20 20952
imp 20953 95
all 20954
imp 20955 95
imp 20956 95
imp 20950 20957
imp 20958 95
imp 20959 95
imp 20942 20960
imp 20961 95
imp 20962 95
imp 461 20963
imp 20964 95
imp 20965 95
all 20966
imp 20967 95
imp 20968 95
all 20969
imp 20970 95
imp 4802 2122
= 234 2306
imp 20973 95
all 20974
imp 20975 95
= 10 3376
imp 20977 95
all 20978
imp 20979 95
* 2306 276
+ 20981 0
* 445 5694
+ 20983 5752
= 20982 20984
imp 20985 95
imp 20980 20986
imp 20987 95
imp 20988 95
all 20989
imp 20990 95
imp 20976 20991
imp 20992 95
imp 20972 20993
imp 20994 95
= 1495 5862
imp 20996 95
all 20997
imp 20998 95
+ 5867 276
= 20 21000
imp 21001 95
all 21002
imp 21003 95
imp 21004 95
imp 20999 21005
imp 21006 95
imp 21007 95
imp 5858 21008
imp 21009 95
imp 21010 95
imp 461 21011
imp 21012 95
imp 21013 95
all 21014
imp 21015 95
imp 21016 95
all 21017
imp 21018 95
= 244 5694
imp 21020 95
imp 242 21021
imp 21022 95
imp 21023 95
all 21024
imp 21025 95
imp 238 21026
imp 21027 95
imp 233 21028
imp 21029 95
imp 21030 2434
imp 21019 21031
imp 2379 21032
imp 20995 21033
imp 20971 21034
all 21035
all 21036
all 21037
all 21038
= 175 6212
imp 21040 95
all 21041
imp 21042 95
imp 21043 2087
all 21044
all 21045
s 5968
* 21047 8
s 21048
= 2092 21049
imp 21050 95
all 21051
imp 21052 95
* 0 21049
+ 21054 603
= 20 21055
imp 21056 95
all 21057
imp 21058 95
imp 21059 95
imp 21053 21060
imp 21061 95
imp 21062 95
imp 21046 21063
imp 21064 95
imp 21065 95
imp 461 21066
imp 21067 95
imp 21068 95
all 21069
imp 21070 95
imp 21071 95
all 21072
imp 21073 95
* 445 5793
+ 21075 5664
= 2133 21076
imp 21077 95
imp 2131 21078
imp 21079 95
imp 21080 95
all 21081
imp 21082 95
imp 2127 21083
imp 21084 95
imp 2123 21085
imp 21086 95
= 1495 5970
imp 21088 95
all 21089
imp 21090 95
+ 5975 276
= 20 21092
imp 21093 95
all 21094
imp 21095 95
imp 21096 95
imp 21091 21097
imp 21098 95
imp 21099 95
imp 5966 21100
imp 21101 95
imp 21102 95
imp 461 21103
imp 21104 95
imp 21105 95
all 21106
imp 21107 95
imp 21108 95
all 21109
imp 21110 95
= 244 5793
imp 21112 95
imp 242 21113
imp 21114 95
imp 21115 95
all 21116
imp 21117 95
imp 238 21118
imp 21119 95
imp 233 21120
imp 21121 95
imp 21122 2434
imp 21111 21123
imp 2379 21124
imp 21087 21125
imp 21074 21126
all 21127
all 21128
all 21129
all 21130
all 21131
+ 2306 0
= 21133 57
imp 21134 95
all 21135
imp 21136 95
+ 3376 0
= 21138 57
imp 21139 95
all 21140
imp 21141 95
= 175 6345
imp 21143 95
all 21144
imp 21145 95
imp 21146 2087
all 21147
all 21148
s 6077
* 21150 8
s 21151
= 2092 21152
imp 21153 95
all 21154
imp 21155 95
* 0 21152
+ 21157 603
= 20 21158
imp 21159 95
all 21160
imp 21161 95
imp 21162 95
imp 21156 21163
imp 21164 95
imp 21165 95
imp 21149 21166
imp 21167 95
imp 21168 95
imp 461 21169
imp 21170 95
imp 21171 95
all 21172
imp 21173 95
imp 21174 95
all 21175
imp 21176 95
+ 3727 5743
= 2133 21178
imp 21179 95
imp 2131 21180
imp 21181 95
imp 21182 95
all 21183
imp 21184 95
imp 2127 21185
imp 21186 95
imp 2123 21187
imp 21188 95
= 1495 6079
imp 21190 95
all 21191
imp 21192 95
+ 6084 276
= 20 21194
imp 21195 95
all 21196
imp 21197 95
imp 21198 95
imp 21193 21199
imp 21200 95
imp 21201 95
imp 6075 21202
imp 21203 95
imp 21204 95
imp 461 21205
imp 21206 95
imp 21207 95
all 21208
imp 21209 95
imp 21210 95
all 21211
imp 21212 95
imp 21213 3785
imp 2379 21214
imp 21189 21215
imp 21177 21216
all 21217
all 21218
all 21219
all 21220
all 21221
all 21222
imp 21142 21223
= 175 6441
imp 21225 95
all 21226
imp 21227 95
imp 21228 2087
all 21229
all 21230
s 6212
* 21232 8
s 21233
= 2092 21234
imp 21235 95
all 21236
imp 21237 95
* 0 21234
+ 21239 603
= 20 21240
imp 21241 95
all 21242
imp 21243 95
imp 21244 95
imp 21238 21245
imp 21246 95
imp 21247 95
imp 21231 21248
imp 21249 95
imp 21250 95
imp 461 21251
imp 21252 95
imp 21253 95
all 21254
imp 21255 95
imp 21256 95
all 21257
imp 21258 95
= 1495 6214
imp 21260 95
all 21261
imp 21262 95
+ 6219 276
= 20 21264
imp 21265 95
all 21266
imp 21267 95
imp 21268 95
imp 21263 21269
imp 21270 95
imp 21271 95
imp 6210 21272
imp 21273 95
imp 21274 95
imp 461 21275
imp 21276 95
imp 21277 95
all 21278
imp 21279 95
imp 21280 95
all 21281
imp 21282 95
imp 21283 3785
imp 2379 21284
imp 3739 21285
imp 21259 21286
all 21287
all 21288
all 21289
all 21290
all 21291
all 21292
imp 1637 21293
all 21294
spec 3798 2315 4454
spec 21295 3052 21296
spec 21224 3380 21297
mp 21137 21298 4454
spec 21132 1026 21299
spec 21039 603 21300
spec 20935 551 21301
spec 20821 466 21302
spec 20719 118 21303
spec 20587 0 21304
mp 20466 21305 4454
mp 20431 21306 4454
mp 20417 21307 4454
mp 20399 21308 4454
mp 19743 21309 4454
mp 3051 21310 4454
refl 551
law 21312
subst 2785 551 0 21311 21313
= 1447 19015
imp 2121 21315
= 1447 19018
imp 2122 21317
= 1447 5694
imp 232 21319
imp 231 21320
imp 2783 21321
imp 2849 21322
= 1447 5679
imp 2695 21324
imp 231 21325
imp 2783 21326
imp 2849 21327
= 1447 5743
imp 232 21329
imp 2677 21330
imp 2783 21331
imp 2849 21332
= 1447 5664
imp 2695 21334
imp 2677 21335
imp 2783 21336
imp 2849 21337
imp 21338 95
imp 21333 21339
imp 21340 95
imp 21341 95
imp 21328 21342
imp 21343 95
imp 21344 95
imp 21323 21345
imp 21346 95
imp 21347 95
imp 21318 21348
imp 21349 95
imp 21350 95
imp 21316 21351
imp 21352 95
= 2145 19208
imp 2653 21354
* 5679 118
= 2145 21356
imp 2121 21357
= 2145 5793
imp 231 21359
imp 1445 21360
imp 2849 21361
imp 7130 21362
= 2145 5694
imp 2677 21364
imp 1445 21365
imp 2849 21366
imp 7130 21367
= 2145 5679
imp 231 21369
imp 2657 21370
imp 2849 21371
imp 7130 21372
= 2145 5743
imp 2677 21374
imp 2657 21375
imp 2849 21376
imp 7130 21377
imp 21378 95
imp 21373 21379
imp 21380 95
imp 21381 95
imp 21368 21382
imp 21383 95
imp 21384 95
imp 21363 21385
imp 21386 95
imp 21387 95
imp 21358 21388
imp 21389 95
imp 21390 95
imp 21355 21391
imp 21392 95
imp 2653 19209
= 0 21356
imp 2121 21395
imp 231 19122
imp 1445 21397
imp 2849 21398
imp 7130 21399
imp 2677 19021
imp 1445 21401
imp 2849 21402
imp 7130 21403
imp 231 18902
imp 2657 21405
imp 2849 21406
imp 7130 21407
imp 2677 18744
imp 2657 21409
imp 2849 21410
imp 7130 21411
imp 21412 95
imp 21408 21413
imp 21414 95
imp 21415 95
imp 21404 21416
imp 21417 95
imp 21418 95
imp 21400 21419
imp 21420 95
imp 21421 95
imp 21396 21422
imp 21423 95
imp 21424 95
imp 21394 21425
imp 21426 95
imp 21427 20365
imp 21393 21428
imp 1314 21429
imp 1691 21430
* 5793 118
= 8 21432
imp 4595 21433
* 5694 133
= 8 21435
imp 2653 21436
= 8 5900
imp 1445 21438
imp 2122 21439
imp 7130 21440
imp 6578 21441
= 8 5793
imp 2657 21443
imp 2122 21444
imp 7130 21445
imp 6578 21446
= 8 5694
imp 1445 21448
imp 2676 21449
imp 7130 21450
imp 6578 21451
= 8 5679
imp 2657 21453
imp 2676 21454
imp 7130 21455
imp 6578 21456
imp 21457 95
imp 21452 21458
imp 21459 95
imp 21460 95
imp 21447 21461
imp 21462 95
imp 21463 95
imp 21442 21464
imp 21465 95
imp 21466 95
imp 21437 21467
imp 21468 95
imp 21469 95
imp 21434 21470
imp 21471 95
= 0 21432
imp 4595 21473
= 0 21435
imp 2653 21475
imp 1445 19211
imp 2122 21477
imp 7130 21478
imp 6578 21479
imp 2657 19122
imp 2122 21481
imp 7130 21482
imp 6578 21483
imp 1445 19021
imp 2676 21485
imp 7130 21486
imp 6578 21487
imp 2657 18902
imp 2676 21489
imp 7130 21490
imp 6578 21491
imp 21492 95
imp 21488 21493
imp 21494 95
imp 21495 95
imp 21484 21496
imp 21497 95
imp 21498 95
imp 21480 21499
imp 21500 95
imp 21501 95
imp 21476 21502
imp 21503 95
imp 21504 95
imp 21474 21505
imp 21506 95
imp 21507 110
imp 21472 21508
imp 1691 21509
imp 1443 21510
all 21511
= 8 20047
imp 2741 21513
* 5793 276
= 8 21515
imp 4595 21516
= 8 6008
imp 231 21518
imp 2121 21519
imp 6578 21520
imp 5233 21521
imp 2677 21438
imp 2121 21523
imp 6578 21524
imp 5233 21525
imp 231 21443
imp 2656 21527
imp 6578 21528
imp 5233 21529
imp 2677 21448
imp 2656 21531
imp 6578 21532
imp 5233 21533
imp 21534 95
imp 21530 21535
imp 21536 95
imp 21537 95
imp 21526 21538
imp 21539 95
imp 21540 95
imp 21522 21541
imp 21542 95
imp 21543 95
imp 21517 21544
imp 21545 95
imp 21546 95
imp 21514 21547
imp 21548 95
imp 2741 20048
= 0 21515
imp 4595 21551
imp 231 19289
imp 2121 21553
imp 6578 21554
imp 5233 21555
imp 2677 19211
imp 2121 21557
imp 6578 21558
imp 5233 21559
imp 2656 21397
imp 6578 21561
imp 5233 21562
imp 2656 21401
imp 6578 21564
imp 5233 21565
imp 21566 95
imp 21563 21567
imp 21568 95
imp 21569 95
imp 21560 21570
imp 21571 95
imp 21572 95
imp 21556 21573
imp 21574 95
imp 21575 95
imp 21552 21576
imp 21577 95
imp 21578 95
imp 21550 21579
imp 21580 95
imp 21581 110
imp 21549 21582
imp 1314 21583
imp 2652 21584
all 21585
all 21586
* 6008 20
= 8 21588
imp 4648 21589
* 5900 118
= 8 21591
imp 2741 21592
= 8 6117
imp 231 21594
imp 1445 21595
imp 5233 21596
imp 5232 21597
imp 2677 21518
imp 1445 21599
imp 5233 21600
imp 5232 21601
imp 231 21438
imp 2657 21603
imp 5233 21604
imp 5232 21605
imp 2677 21443
imp 2657 21607
imp 5233 21608
imp 5232 21609
imp 21610 95
imp 21606 21611
imp 21612 95
imp 21613 95
imp 21602 21614
imp 21615 95
imp 21616 95
imp 21598 21617
imp 21618 95
imp 21619 95
imp 21593 21620
imp 21621 95
imp 21622 95
imp 21590 21623
imp 21624 95
= 0 21588
imp 4648 21626
= 0 21591
imp 2741 21628
imp 231 19356
imp 1445 21630
imp 5233 21631
imp 5232 21632
imp 2677 19289
imp 1445 21634
imp 5233 21635
imp 5232 21636
imp 231 19211
imp 2657 21638
imp 5233 21639
imp 5232 21640
imp 2677 19122
imp 2657 21642
imp 5233 21643
imp 5232 21644
imp 21645 95
imp 21641 21646
imp 21647 95
imp 21648 95
imp 21637 21649
imp 21650 95
imp 21651 95
imp 21633 21652
imp 21653 95
imp 21654 95
imp 21629 21655
imp 21656 95
imp 21657 95
imp 21627 21658
imp 21659 95
imp 21660 110
imp 21625 21661
imp 1314 21662
imp 1691 21663
all 21664
all 21665
all 21666
* 6117 20
= 8 21668
imp 3479 21669
* 6008 118
= 8 21671
imp 2122 21672
= 8 6252
imp 231 21674
imp 1445 21675
imp 2783 21676
imp 5282 21677
imp 2677 21594
imp 1445 21679
imp 2783 21680
imp 5282 21681
imp 2657 21519
imp 2783 21683
imp 5282 21684
imp 2657 21523
imp 2783 21686
imp 5282 21687
imp 21688 95
imp 21685 21689
imp 21690 95
imp 21691 95
imp 21682 21692
imp 21693 95
imp 21694 95
imp 21678 21695
imp 21696 95
imp 21697 95
imp 21673 21698
imp 21699 95
imp 21700 95
imp 21670 21701
imp 21702 95
= 0 21668
imp 3479 21704
= 0 21671
imp 2122 21706
imp 231 20114
imp 1445 21708
imp 2783 21709
imp 5282 21710
imp 2677 19356
imp 1445 21712
imp 2783 21713
imp 5282 21714
imp 2657 21553
imp 2783 21716
imp 5282 21717
imp 2657 21557
imp 2783 21719
imp 5282 21720
imp 21721 95
imp 21718 21722
imp 21723 95
imp 21724 95
imp 21715 21725
imp 21726 95
imp 21727 95
imp 21711 21728
imp 21729 95
imp 21730 95
imp 21707 21731
imp 21732 95
imp 21733 95
imp 21705 21734
imp 21735 95
imp 21736 110
imp 21703 21737
imp 1314 21738
imp 1691 21739
all 21740
all 21741
all 21742
all 21743
* 6252 20
= 8 21745
imp 2121 21746
* 6117 118
= 8 21748
imp 2122 21749
= 8 6385
imp 231 21751
imp 1445 21752
imp 2783 21753
imp 2849 21754
imp 2677 21674
imp 1445 21756
imp 2783 21757
imp 2849 21758
imp 2657 21595
imp 2783 21760
imp 2849 21761
imp 2657 21599
imp 2783 21763
imp 2849 21764
imp 21765 95
imp 21762 21766
imp 21767 95
imp 21768 95
imp 21759 21769
imp 21770 95
imp 21771 95
imp 21755 21772
imp 21773 95
imp 21774 95
imp 21750 21775
imp 21776 95
imp 21777 95
imp 21747 21778
imp 21779 95
= 0 21745
imp 2121 21781
= 0 21748
imp 2122 21783
imp 231 20175
imp 1445 21785
imp 2783 21786
imp 2849 21787
imp 2677 20114
imp 1445 21789
imp 2783 21790
imp 2849 21791
imp 2657 21630
imp 2783 21793
imp 2849 21794
imp 2657 21634
imp 2783 21796
imp 2849 21797
imp 21798 95
imp 21795 21799
imp 21800 95
imp 21801 95
imp 21792 21802
imp 21803 95
imp 21804 95
imp 21788 21805
imp 21806 95
imp 21807 95
imp 21784 21808
imp 21809 95
imp 21810 95
imp 21782 21811
imp 21812 95
imp 21813 110
imp 21780 21814
imp 1314 21815
imp 1691 21816
all 21817
all 21818
all 21819
all 21820
all 21821
* 6385 20
= 8 21823
imp 2121 21824
* 6252 118
= 8 21826
imp 2122 21827
= 8 6469
imp 231 21829
imp 1445 21830
imp 2783 21831
imp 2849 21832
imp 2677 21751
imp 1445 21834
imp 2783 21835
imp 2849 21836
imp 2657 21675
imp 2783 21838
imp 2849 21839
imp 21840 2870
imp 21841 95
imp 21842 95
imp 21837 21843
imp 21844 95
imp 21845 95
imp 21833 21846
imp 21847 95
imp 21848 95
imp 21828 21849
imp 21850 95
imp 21851 95
imp 21825 21852
imp 21853 95
= 0 21823
imp 2121 21855
= 0 21826
imp 2122 21857
= 0 6469
imp 231 21859
imp 1445 21860
imp 2783 21861
imp 2849 21862
imp 2677 20175
imp 1445 21864
imp 2783 21865
imp 2849 21866
imp 2657 21708
imp 2783 21868
imp 2849 21869
imp 21870 3617
imp 21871 95
imp 21872 95
imp 21867 21873
imp 21874 95
imp 21875 95
imp 21863 21876
imp 21877 95
imp 21878 95
imp 21858 21879
imp 21880 95
imp 21881 95
imp 21856 21882
imp 21883 95
imp 21884 110
imp 21854 21885
imp 1314 21886
imp 1691 21887
all 21888
all 21889
all 21890
all 21891
all 21892
all 21893
* 6469 20
= 8 21895
imp 2121 21896
= 8 6513
imp 231 21898
imp 1445 21899
imp 2783 21900
imp 2849 21901
imp 2677 21829
imp 1445 21903
imp 2783 21904
imp 2849 21905
imp 21906 2873
imp 21907 95
imp 21908 95
imp 21902 21909
imp 21910 95
imp 21911 95
imp 2848 21912
imp 21913 95
imp 21914 95
imp 21897 21915
imp 21916 95
= 0 21895
imp 2121 21918
= 0 6513
imp 231 21920
imp 1445 21921
imp 2783 21922
imp 2849 21923
imp 2677 21859
imp 1445 21925
imp 2783 21926
imp 2849 21927
imp 21928 3620
imp 21929 95
imp 21930 95
imp 21924 21931
imp 21932 95
imp 21933 95
imp 3602 21934
imp 21935 95
imp 21936 95
imp 21919 21937
imp 21938 95
imp 21939 110
imp 21917 21940
imp 1314 21941
imp 1691 21942
all 21943
all 21944
all 21945
all 21946
all 21947
all 21948
all 21949
v n33
= 8 21951
imp 231 21952
imp 1445 21953
imp 2783 21954
imp 2849 21955
imp 21956 2876
imp 21957 95
imp 21958 95
imp 2848 21959
imp 21960 95
imp 21961 95
imp 2845 21962
imp 21963 95
= 0 21951
imp 231 21965
imp 1445 21966
imp 2783 21967
imp 2849 21968
imp 21969 3623
imp 21970 95
imp 21971 95
imp 3602 21972
imp 21973 95
imp 21974 95
imp 3600 21975
imp 21976 95
imp 21977 110
imp 21964 21978
imp 1314 21979
imp 1691 21980
all 21981
all 21982
all 21983
all 21984
all 21985
all 21986
all 21987
all 21988
spec 3644 5694 4454
spec 21989 5679 21990
spec 21950 5743 21991
spec 21894 5664 21992
spec 21822 276 21993
spec 21744 133 21994
spec 21667 20 21995
spec 21587 8 21996
spec 21512 1447 21997
spec 21431 0 21998
mp 3023 4454 4454
intro 22000
intro 22001
mp 3025 4454 22002
intro 22003
dne 22004
mp 2362 22005 5144
mp 3021 22006 5220
intro 22007
dne 22008
mp 2747 5198 22009
mp 1314 21999 22010
= 298 9
imp 22012 95
all 22013
imp 22014 95
imp 22015 127
spec 718 8 4454
spec 22016 57 22017
mp 3036 4454 4454
intro 22019
intro 22020
mp 3038 4454 22021
intro 22022
dne 22023
mp 2362 22024 5144
mp 2764 4454 4454
intro 22026
intro 22027
mp 3034 22025 22028
intro 22029
dne 22030
mp 2764 22018 22031
mp 1637 22011 22032
= 20765 3380
imp 22034 95
imp 20763 22035
imp 22036 95
imp 22037 95
all 22038
imp 22039 95
imp 20759 22040
imp 22041 95
imp 20755 22042
imp 22043 95
imp 5432 2122
* 2315 276
+ 22046 0
= 22047 20506
imp 22048 95
imp 20763 22049
imp 22050 95
imp 22051 95
all 22052
imp 22053 95
imp 20759 22054
imp 22055 95
imp 22045 22056
imp 22057 95
imp 5432 2121
* 2315 466
+ 22060 0
= 22061 20634
imp 22062 95
imp 20763 22063
imp 22064 95
imp 22065 95
all 22066
imp 22067 95
imp 20759 22068
imp 22069 95
imp 22059 22070
imp 22071 95
= 8146 20441
imp 22073 95
all 22074
imp 22075 95
+ 20446 2306
= 20 22077
imp 22078 95
all 22079
imp 22080 95
imp 22081 95
imp 22076 22082
imp 22083 95
imp 22084 95
imp 20438 22085
imp 22086 95
imp 22087 95
imp 461 22088
imp 22089 95
imp 22090 95
all 22091
imp 22092 95
imp 22093 95
all 22094
imp 22095 95
= 8172 20477
imp 22097 95
all 22098
imp 22099 95
+ 20482 3376
= 20 22101
imp 22102 95
all 22103
imp 22104 95
imp 22105 95
imp 22100 22106
imp 22107 95
imp 22108 95
imp 20473 22109
imp 22110 95
imp 22111 95
imp 461 22112
imp 22113 95
imp 22114 95
all 22115
imp 22116 95
imp 22117 95
all 22118
imp 22119 95
imp 4754 2653
* 3052 551
+ 22122 0
= 22123 20766
imp 22124 95
imp 20865 22125
imp 22126 95
imp 22127 95
all 22128
imp 22129 95
imp 20861 22130
imp 22131 95
imp 22121 22132
imp 22133 95
imp 4754 2121
* 3052 466
+ 22136 0
= 22137 20634
imp 22138 95
imp 20865 22139
imp 22140 95
imp 22141 95
all 22142
imp 22143 95
imp 20861 22144
imp 22145 95
imp 22135 22146
imp 22147 95
= 20867 3839
imp 22149 95
imp 20865 22150
imp 22151 95
imp 22152 95
all 22153
imp 22154 95
imp 20861 22155
imp 22156 95
imp 20857 22157
imp 22158 95
= 118 466
imp 2356 22160
= 2368 551
imp 22162 95
all 22163
imp 22164 95
imp 22165 95
imp 2366 22166
imp 22167 95
imp 2362 22168
imp 22169 95
imp 22161 22170
imp 22171 95
imp 7870 21427
imp 3026 22173
imp 22172 22174
imp 22159 22175
imp 22148 22176
imp 22134 22177
imp 22120 22178
= 20943 20597
imp 22180 95
all 22181
imp 22182 95
+ 20602 3372
= 20 22184
imp 22185 95
all 22186
imp 22187 95
imp 22188 95
imp 22183 22189
imp 22190 95
imp 22191 95
imp 20594 22192
imp 22193 95
imp 22194 95
imp 461 22195
imp 22196 95
imp 22197 95
all 22198
imp 22199 95
imp 22200 95
all 22201
imp 22202 95
imp 4802 4595
* 2306 603
+ 22205 0
= 22206 20868
imp 22207 95
imp 20980 22208
imp 22209 95
imp 22210 95
all 22211
imp 22212 95
imp 20976 22213
imp 22214 95
imp 22204 22215
imp 22216 95
imp 4802 2653
* 2306 551
+ 22219 0
= 22220 20766
imp 22221 95
imp 20980 22222
imp 22223 95
imp 22224 95
all 22225
imp 22226 95
imp 20976 22227
imp 22228 95
imp 22218 22229
imp 22230 95
imp 4802 4754
* 2306 3052
+ 22233 0
= 22234 5752
imp 22235 95
imp 20980 22236
imp 22237 95
imp 22238 95
all 22239
imp 22240 95
imp 20976 22241
imp 22242 95
imp 22232 22243
imp 22244 95
= 133 551
imp 2356 22246
= 5125 603
imp 22248 95
all 22249
imp 22250 95
imp 22251 95
imp 5113 22252
imp 22253 95
imp 2362 22254
imp 22255 95
imp 22247 22256
imp 22257 95
imp 4595 19206
imp 2122 19212
imp 7130 22260
imp 6578 22261
imp 2122 19216
imp 7130 22263
imp 6578 22264
imp 2676 19022
imp 7130 22266
imp 6578 22267
imp 2676 19026
imp 7130 22269
imp 6578 22270
imp 22271 95
imp 22268 22272
imp 22273 95
imp 22274 95
imp 22265 22275
imp 22276 95
imp 22277 95
imp 22262 22278
imp 22279 95
imp 22280 95
imp 21476 22281
imp 22282 95
imp 22283 95
imp 22259 22284
imp 22285 95
imp 7903 22286
imp 5651 22287
imp 22258 22288
imp 22245 22289
imp 22231 22290
imp 22217 22291
imp 22203 22292
all 22293
= 5714 20729
imp 22295 95
all 22296
imp 22297 95
+ 20734 3380
= 20 22299
imp 22300 95
all 22301
imp 22302 95
imp 22303 95
imp 22298 22304
imp 22305 95
imp 22306 95
imp 20726 22307
imp 22308 95
imp 22309 95
imp 461 22310
imp 22311 95
imp 22312 95
all 22313
imp 22314 95
imp 22315 95
all 22316
imp 22317 95
= 5678 20984
imp 22319 95
imp 5661 22320
imp 22321 95
imp 22322 95
all 22323
imp 22324 95
imp 5657 22325
imp 22326 95
imp 5676 22327
imp 22328 95
= 6783 20868
imp 22330 95
imp 5661 22331
imp 22332 95
imp 22333 95
all 22334
imp 22335 95
imp 5657 22336
imp 22337 95
imp 6781 22338
imp 22339 95
= 7344 5664
imp 22341 95
imp 5661 22342
imp 22343 95
imp 22344 95
all 22345
imp 22346 95
imp 5657 22347
imp 22348 95
imp 7342 22349
imp 22350 95
= 20 603
imp 2356 22352
= 2748 1026
imp 22354 95
all 22355
imp 22356 95
imp 22357 95
imp 2747 22358
imp 22359 95
imp 2362 22360
imp 22361 95
imp 22353 22362
imp 22363 95
imp 2741 19287
imp 4595 19982
imp 6578 19291
imp 5233 22367
imp 6578 19295
imp 5233 22369
imp 6578 19984
imp 5233 22371
imp 6578 19987
imp 5233 22373
imp 22374 95
imp 22372 22375
imp 22376 95
imp 22377 95
imp 22370 22378
imp 22379 95
imp 22380 95
imp 22368 22381
imp 22382 95
imp 22383 95
imp 22366 22384
imp 22385 95
imp 22386 95
imp 22365 22387
imp 22388 95
imp 7937 22389
imp 7734 22390
imp 22364 22391
imp 22351 22392
imp 22340 22393
imp 22329 22394
imp 22318 22395
all 22396
all 22397
= 5751 20831
imp 22399 95
all 22400
imp 22401 95
+ 20836 3839
= 20 22403
imp 22404 95
all 22405
imp 22406 95
imp 22407 95
imp 22402 22408
imp 22409 95
imp 22410 95
imp 20828 22411
imp 22412 95
imp 22413 95
imp 461 22414
imp 22415 95
imp 22416 95
all 22417
imp 22418 95
imp 22419 95
all 22420
imp 22421 95
= 5807 21076
imp 22423 95
imp 5790 22424
imp 22425 95
imp 22426 95
all 22427
imp 22428 95
imp 5786 22429
imp 22430 95
imp 5805 22431
imp 22432 95
= 6797 20984
imp 22434 95
imp 5790 22435
imp 22436 95
imp 22437 95
all 22438
imp 22439 95
imp 5786 22440
imp 22441 95
imp 6795 22442
imp 22443 95
imp 5781 1445
* 3372 133
+ 22446 0
= 22447 5743
imp 22448 95
imp 5790 22449
imp 22450 95
imp 22451 95
all 22452
imp 22453 95
imp 5786 22454
imp 22455 95
imp 22445 22456
imp 22457 95
imp 4648 20045
imp 5233 19358
imp 5232 22460
imp 5233 20051
imp 5232 22462
imp 5233 20054
imp 5232 22464
imp 2677 19216
imp 5233 22466
imp 5232 22467
imp 22468 95
imp 22465 22469
imp 22470 95
imp 22471 95
imp 22463 22472
imp 22473 95
imp 22474 95
imp 22461 22475
imp 22476 95
imp 22477 95
imp 21550 22478
imp 22479 95
imp 22480 95
imp 22459 22481
imp 22482 95
imp 3051 22483
imp 7775 22484
imp 7248 22485
imp 22458 22486
imp 22444 22487
imp 22433 22488
imp 22422 22489
all 22490
all 22491
all 22492
= 5859 20946
imp 22494 95
all 22495
imp 22496 95
+ 20951 5752
= 20 22498
imp 22499 95
all 22500
imp 22501 95
imp 22502 95
imp 22497 22503
imp 22504 95
imp 22505 95
imp 20942 22506
imp 22507 95
imp 22508 95
imp 461 22509
imp 22510 95
imp 22511 95
all 22512
imp 22513 95
imp 22514 95
all 22515
imp 22516 95
* 445 5900
+ 22518 5743
= 5914 22519
imp 22520 95
imp 5897 22521
imp 22522 95
imp 22523 95
all 22524
imp 22525 95
imp 5893 22526
imp 22527 95
imp 5912 22528
imp 22529 95
imp 5888 2122
* 3380 276
+ 22532 0
= 22533 21076
imp 22534 95
imp 5897 22535
imp 22536 95
imp 22537 95
all 22538
imp 22539 95
imp 5893 22540
imp 22541 95
imp 22531 22542
imp 22543 95
imp 5888 1445
* 3380 133
+ 22546 0
= 22547 5679
imp 22548 95
imp 5897 22549
imp 22550 95
imp 22551 95
all 22552
imp 22553 95
imp 5893 22554
imp 22555 95
imp 22545 22556
imp 22557 95
imp 3479 20112
imp 2122 21626
imp 5282 20117
imp 5282 20121
imp 2677 19290
imp 2783 22563
imp 5282 22564
imp 2677 19294
imp 2783 22566
imp 5282 22567
imp 22568 95
imp 22565 22569
imp 22570 95
imp 22571 95
imp 22562 22572
imp 22573 95
imp 22574 95
imp 22561 22575
imp 22576 95
imp 22577 95
imp 22560 22578
imp 22579 95
imp 22580 95
imp 22559 22581
imp 22582 95
imp 3051 22583
imp 3039 22584
imp 7287 22585
imp 22558 22586
imp 22544 22587
imp 22530 22588
imp 22517 22589
all 22590
all 22591
all 22592
all 22593
= 5967 21049
imp 22595 95
all 22596
imp 22597 95
+ 21054 5664
= 20 22599
imp 22600 95
all 22601
imp 22602 95
imp 22603 95
imp 22598 22604
imp 22605 95
imp 22606 95
imp 21046 22607
imp 22608 95
imp 22609 95
imp 461 22610
imp 22611 95
imp 22612 95
all 22613
imp 22614 95
imp 22615 95
all 22616
imp 22617 95
imp 5996 2121
* 3839 466
+ 22620 0
* 445 6008
+ 22622 5679
= 22621 22623
imp 22624 95
imp 6005 22625
imp 22626 95
imp 22627 95
all 22628
imp 22629 95
imp 6001 22630
imp 22631 95
imp 22619 22632
imp 22633 95
imp 5996 2122
* 3839 276
+ 22636 0
= 22637 22519
imp 22638 95
imp 6005 22639
imp 22640 95
imp 22641 95
all 22642
imp 22643 95
imp 6001 22644
imp 22645 95
imp 22635 22646
imp 22647 95
imp 5996 1445
* 3839 133
+ 22650 0
= 22651 5694
imp 22652 95
imp 6005 22653
imp 22654 95
imp 22655 95
all 22656
imp 22657 95
imp 6001 22658
imp 22659 95
imp 22649 22660
imp 22661 95
* 6252 8
= 0 22663
imp 2121 22664
imp 2122 21704
imp 2695 20114
imp 231 22667
imp 2783 22668
imp 2849 22669
imp 2677 19357
imp 2783 22671
imp 2849 22672
imp 2677 20050
imp 2783 22674
imp 2849 22675
imp 22676 95
imp 22673 22677
imp 22678 95
imp 22679 95
imp 22670 22680
imp 22681 95
imp 22682 95
imp 20179 22683
imp 22684 95
imp 22685 95
imp 22666 22686
imp 22687 95
imp 22688 95
imp 22665 22689
imp 22690 95
imp 3051 22691
imp 3039 22692
imp 3026 22693
imp 22662 22694
imp 22648 22695
imp 22634 22696
imp 22618 22697
all 22698
all 22699
all 22700
all 22701
all 22702
= 2939 21152
imp 22704 95
all 22705
imp 22706 95
+ 21157 1026
= 20 22708
imp 22709 95
all 22710
imp 22711 95
imp 22712 95
imp 22707 22713
imp 22714 95
imp 22715 95
imp 21149 22716
imp 22717 95
imp 22718 95
imp 461 22719
imp 22720 95
imp 22721 95
all 22722
imp 22723 95
imp 22724 95
all 22725
imp 22726 95
* 445 6117
+ 22728 5694
= 2974 22729
imp 22730 95
imp 2972 22731
imp 22732 95
imp 22733 95
all 22734
imp 22735 95
imp 2968 22736
imp 22737 95
imp 2964 22738
imp 22739 95
= 2988 22623
imp 22741 95
imp 2972 22742
imp 22743 95
imp 22744 95
all 22745
imp 22746 95
imp 2968 22747
imp 22748 95
imp 2986 22749
imp 22750 95
* 6385 8
= 0 22752
imp 2121 22753
imp 2122 21781
imp 232 21859
imp 231 22756
imp 2783 22757
imp 2849 22758
imp 2695 20175
imp 231 22760
imp 2783 22761
imp 2849 22762
imp 2677 20115
imp 2783 22764
imp 2849 22765
imp 2677 20119
imp 2783 22767
imp 2849 22768
imp 22769 95
imp 22766 22770
imp 22771 95
imp 22772 95
imp 22763 22773
imp 22774 95
imp 22775 95
imp 22759 22776
imp 22777 95
imp 22778 95
imp 22755 22779
imp 22780 95
imp 22781 95
imp 22754 22782
imp 22783 95
imp 3051 22784
imp 3039 22785
imp 3026 22786
imp 8088 22787
imp 22751 22788
imp 22740 22789
imp 22727 22790
all 22791
all 22792
all 22793
all 22794
all 22795
all 22796
* 445 6252
+ 22798 5793
= 2974 22799
imp 22800 95
imp 2972 22801
imp 22802 95
imp 22803 95
all 22804
imp 22805 95
imp 2968 22806
imp 22807 95
imp 2964 22808
imp 22809 95
= 2988 22729
imp 22811 95
imp 2972 22812
imp 22813 95
imp 22814 95
all 22815
imp 22816 95
imp 2968 22817
imp 22818 95
imp 2986 22819
imp 22820 95
* 6469 8
= 0 22822
imp 2121 22823
imp 2122 21855
imp 232 21920
imp 231 22826
imp 2783 22827
imp 2849 22828
imp 2695 21859
imp 231 22830
imp 2783 22831
imp 2849 22832
imp 2677 20176
imp 2783 22834
imp 2849 22835
imp 2677 22667
imp 2783 22837
imp 2849 22838
imp 22839 95
imp 22836 22840
imp 22841 95
imp 22842 95
imp 22833 22843
imp 22844 95
imp 22845 95
imp 22829 22846
imp 22847 95
imp 22848 95
imp 22825 22849
imp 22850 95
imp 22851 95
imp 22824 22852
imp 22853 95
imp 3051 22854
imp 3039 22855
imp 3026 22856
imp 7619 22857
imp 22821 22858
imp 22810 22859
imp 2963 22860
all 22861
all 22862
all 22863
all 22864
all 22865
all 22866
all 22867
spec 22868 3690 4454
spec 22797 2067 22869
spec 22703 276 22870
spec 22594 133 22871
spec 22493 2145 22872
spec 22398 20 22873
spec 22294 8 22874
spec 22179 1447 22875
mp 22096 22876 4454
imp 197 2653
+ 552 0
= 22879 20766
imp 22880 95
imp 270 22881
imp 22882 95
imp 22883 95
all 22884
imp 22885 95
imp 264 22886
imp 22887 95
imp 22878 22888
imp 22889 95
* 551 445
= 22891 0
+ 466 466
= 0 3727
= 3727 0
* 13171 466
* 13171 551
= 22897 0
+ 5361 5361
* 57 551
+ 22900 22900
= 22901 0
+ 466 5361
+ 551 22900
= 22904 2643
spec 62 466 4454
refl 22903
law 22907
subst 22905 5361 466 22906 22908
+ 0 22900
= 22901 22910
refl 22899
law 22912
subst 22911 5361 466 22906 22913
subst 22902 22903 22893 22909 22914
spec 14057 466 14063
subst 22898 22899 22893 22915 22916
* 0 551
= 3727 22918
refl 9821
law 22920
subst 22919 445 13171 14074 22921
subst 22895 22896 22893 22917 22922
subst 22894 9821 22893 22923 22921
* 466 13171
* 551 13171
= 22926 0
* 466 57
+ 22928 22928
* 551 57
+ 22930 22930
= 22931 0
+ 466 22928
+ 551 22930
= 22934 2643
spec 59 466 4454
refl 22933
law 22937
subst 22935 22928 466 22936 22938
+ 0 22930
= 22931 22940
refl 22929
law 22942
subst 22941 22928 466 22936 22943
subst 22932 22933 22893 22939 22944
* 551 234
* 551 0
+ 22930 22947
= 22946 22948
* 603 11
* 603 0
+ 4605 22951
= 22950 22952
all 22953
spec 80 466 4454
spec 22954 57 22955
spec 22949 57 22956
subst 22927 22929 22893 22945 22957
= 22891 22947
refl 9731
law 22960
subst 22959 445 13171 14074 22961
subst 22892 22925 22893 22958 22962
subst 22892 22893 9821 22924 22963
= 298 20477
imp 22965 95
all 22966
imp 22967 95
+ 20482 118
= 20 22969
imp 22970 95
all 22971
imp 22972 95
imp 22973 95
imp 22968 22974
imp 22975 95
imp 22976 95
imp 20473 22977
imp 22978 95
imp 22979 95
imp 461 22980
imp 22981 95
imp 22982 95
all 22983
imp 22984 95
imp 22985 95
all 22986
imp 22987 95
= 0 22891
imp 22988 22989
imp 20569 22990
= 275 20672
imp 22992 95
all 22993
imp 22994 95
+ 20677 133
= 20 22996
imp 22997 95
all 22998
imp 22999 95
imp 23000 95
imp 22995 23001
imp 23002 95
imp 23003 95
imp 20670 23004
imp 23005 95
imp 23006 95
imp 461 23007
imp 23008 95
imp 23009 95
all 23010
imp 23011 95
imp 23012 95
all 23013
imp 23014 95
= 298 20597
imp 23016 95
all 23017
imp 23018 95
+ 20602 118
= 20 23020
imp 23021 95
all 23022
imp 23023 95
imp 23024 95
imp 23019 23025
imp 23026 95
imp 23027 95
imp 20594 23028
imp 23029 95
imp 23030 95
imp 461 23031
imp 23032 95
imp 23033 95
all 23034
imp 23035 95
imp 23036 95
all 23037
imp 23038 95
= 0 2072
imp 23039 23040
imp 23015 23041
all 23042
imp 1915 2087
all 23044
all 23045
imp 23046 1935
imp 23047 95
imp 23048 95
imp 461 23049
imp 23050 95
imp 23051 95
all 23052
imp 23053 95
imp 23054 95
all 23055
imp 23056 95
imp 23057 23040
imp 8288 23058
all 23059
all 23060
spec 1952 445 4454
spec 23061 2315 23062
spec 23043 466 23063
spec 22991 2067 23064
mp 20399 23065 4454
mp 22096 23066 4454
subst 8221 9731 9821 22964 23067
refl 2067
law 23069
subst 3069 2067 9821 23068 23070
+ 3372 0
= 23072 57
imp 23073 95
all 23074
imp 23075 95
+ 3380 0
= 23077 57
imp 23078 95
all 23079
imp 23080 95
= 4606 5743
imp 23082 95
imp 4604 23083
imp 23084 95
imp 23085 95
all 23086
imp 23087 95
imp 4600 23088
imp 23089 95
imp 4596 23090
imp 23091 95
= 3727 1
imp 23093 197
* 445 603
= 234 23095
imp 23096 95
all 23097
imp 23098 95
* 445 1026
= 10 23100
imp 23101 95
all 23102
imp 23103 95
* 23095 8
+ 23105 0
= 23106 20766
imp 23107 95
imp 23104 23108
imp 23109 95
imp 23110 95
all 23111
imp 23112 95
imp 23099 23113
imp 23114 95
imp 23094 23115
imp 23116 95
imp 23092 23117
imp 4600 23118
imp 23081 23119
+ 3839 0
= 23121 57
imp 23122 95
all 23123
imp 23124 95
= 226 5679
imp 23126 95
imp 225 23127
imp 23128 95
imp 23129 95
all 23130
imp 23131 95
imp 695 23132
imp 23133 95
imp 1235 23134
imp 23135 95
= 3669 20868
imp 23137 95
imp 3667 23138
imp 23139 95
imp 23140 95
all 23141
imp 23142 95
imp 3662 23143
imp 23144 95
imp 3658 23145
imp 23146 95
imp 23136 23147
imp 695 23148
imp 23125 23149
all 23150
= 226 5694
imp 23152 95
imp 225 23153
imp 23154 95
imp 23155 95
all 23156
imp 23157 95
imp 695 23158
imp 23159 95
imp 1235 23160
imp 23161 95
+ 20983 118
= 3669 23163
imp 23164 95
imp 3667 23165
imp 23166 95
imp 23167 95
all 23168
imp 23169 95
imp 3662 23170
imp 23171 95
imp 3658 23172
imp 23173 95
imp 23162 23174
imp 695 23175
imp 1314 23176
all 23177
all 23178
spec 3688 5752 4454
spec 23179 3376 23180
spec 23151 466 23181
spec 23120 276 23182
mp 23076 23183 4454
= 298 20544
imp 23185 95
all 23186
imp 23187 95
+ 20549 118
= 20 23189
imp 23190 95
all 23191
imp 23192 95
imp 23193 95
imp 23188 23194
imp 23195 95
imp 23196 95
imp 20542 23197
imp 23198 95
imp 23199 95
imp 461 23200
imp 23201 95
imp 23202 95
all 23203
imp 23204 95
imp 23205 95
all 23206
imp 23207 95
imp 23208 264
imp 2565 264
all 23210
spec 1187 445 4454
mp 2362 23212 5144
spec 23211 2315 23213
spec 23209 466 23214
mp 20399 23215 4454
mp 2968 23184 23216
mp 19014 23217 4454
subst 22890 9821 2067 23071 23218
mp 22072 22877 23219
imp 197 2121
+ 467 0
= 23222 20634
imp 23223 95
imp 270 23224
imp 23225 95
imp 23226 95
all 23227
imp 23228 95
imp 264 23229
imp 23230 95
imp 23221 23231
imp 23232 95
= 4606 5664
imp 23234 95
imp 4604 23235
imp 23236 95
imp 23237 95
all 23238
imp 23239 95
imp 4600 23240
imp 23241 95
imp 4596 23242
imp 23243 95
= 23106 20634
imp 23245 95
imp 23104 23246
imp 23247 95
imp 23248 95
all 23249
imp 23250 95
imp 23099 23251
imp 23252 95
imp 23094 23253
imp 23254 95
imp 23244 23255
imp 4600 23256
imp 23076 23257
= 226 5743
imp 23259 95
imp 225 23260
imp 23261 95
imp 23262 95
all 23263
imp 23264 95
imp 695 23265
imp 23266 95
imp 1235 23267
imp 23268 95
= 3669 20766
imp 23270 95
imp 3667 23271
imp 23272 95
imp 23273 95
all 23274
imp 23275 95
imp 3662 23276
imp 23277 95
imp 3658 23278
imp 23279 95
imp 23269 23280
imp 695 23281
imp 23081 23282
all 23283
+ 19945 118
= 3669 23285
imp 23286 95
imp 3667 23287
imp 23288 95
imp 23289 95
all 23290
imp 23291 95
imp 3662 23292
imp 23293 95
imp 3658 23294
imp 23295 95
imp 23136 23296
imp 695 23297
imp 1314 23298
all 23299
all 23300
spec 3688 3839 4454
spec 23301 2306 23302
spec 23284 466 23303
spec 23258 133 23304
mp 21142 23305 4454
mp 2968 23306 23216
mp 19732 23307 4454
subst 23233 9821 2067 23071 23308
mp 22058 23220 23309
mp 22044 23310 4454
mp 3026 23311 4454
mp 3039 23312 4454
mp 7830 23313 4454
mp 21353 22033 23314
= 9048 5743
imp 23316 95
imp 4604 23317
imp 23318 95
imp 23319 95
all 23320
imp 23321 95
imp 4600 23322
imp 23323 95
imp 9046 23324
imp 23325 95
imp 4595 2121
* 603 466
+ 23328 0
= 23329 5664
imp 23330 95
imp 4604 23331
imp 23332 95
imp 23333 95
all 23334
imp 23335 95
imp 4600 23336
imp 23337 95
imp 23327 23338
imp 23339 95
imp 8980 21427
imp 3026 23341
imp 22172 23342
imp 20580 23343
imp 23340 23344
imp 23326 23345
imp 20569 23346
imp 2741 4595
* 1026 603
+ 23349 0
= 23350 5679
imp 23351 95
imp 4630 23352
imp 23353 95
imp 23354 95
all 23355
imp 23356 95
imp 4626 23357
imp 23358 95
imp 23348 23359
imp 23360 95
imp 2741 2653
* 1026 551
+ 23363 0
= 23364 5743
imp 23365 95
imp 4630 23366
imp 23367 95
imp 23368 95
all 23369
imp 23370 95
imp 4626 23371
imp 23372 95
imp 23362 23373
imp 23374 95
= 9106 5664
imp 23376 95
imp 4630 23377
imp 23378 95
imp 23379 95
all 23380
imp 23381 95
imp 4626 23382
imp 23383 95
imp 9104 23384
imp 23385 95
imp 4712 22286
imp 5651 23387
imp 22258 23388
imp 23386 23389
imp 23375 23390
imp 23361 23391
imp 20697 23392
all 23393
= 9184 5717
imp 23395 95
all 23396
imp 23397 95
+ 5722 2067
= 20 23399
imp 23400 95
all 23401
imp 23402 95
imp 23403 95
imp 23398 23404
imp 23405 95
imp 23406 95
imp 5712 23407
imp 23408 95
imp 23409 95
imp 461 23410
imp 23411 95
imp 23412 95
all 23413
imp 23414 95
imp 23415 95
all 23416
imp 23417 95
= 20420 5694
imp 23419 95
imp 4657 23420
imp 23421 95
imp 23422 95
all 23423
imp 23424 95
imp 4653 23425
imp 23426 95
imp 20418 23427
imp 23428 95
imp 4648 4595
* 1447 603
+ 23431 0
= 23432 5679
imp 23433 95
imp 4657 23434
imp 23435 95
imp 23436 95
all 23437
imp 23438 95
imp 4653 23439
imp 23440 95
imp 23430 23441
imp 23442 95
= 9214 5743
imp 23444 95
imp 4657 23445
imp 23446 95
imp 23447 95
all 23448
imp 23449 95
imp 4653 23450
imp 23451 95
imp 9212 23452
imp 23453 95
imp 6834 22389
imp 7734 23455
imp 22364 23456
imp 23454 23457
imp 23443 23458
imp 23429 23459
imp 23418 23460
all 23461
all 23462
= 9305 5755
imp 23464 95
all 23465
imp 23466 95
+ 5760 2315
= 20 23468
imp 23469 95
all 23470
imp 23471 95
imp 23472 95
imp 23467 23473
imp 23474 95
imp 23475 95
imp 5750 23476
imp 23477 95
imp 23478 95
imp 461 23479
imp 23480 95
imp 23481 95
all 23482
imp 23483 95
imp 23484 95
all 23485
imp 23486 95
= 20505 5793
imp 23488 95
imp 4683 23489
imp 23490 95
imp 23491 95
all 23492
imp 23493 95
imp 4679 23494
imp 23495 95
imp 20503 23496
imp 23497 95
imp 3479 2741
* 2145 1026
+ 23500 0
= 23501 5694
imp 23502 95
imp 4683 23503
imp 23504 95
imp 23505 95
all 23506
imp 23507 95
imp 4679 23508
imp 23509 95
imp 23499 23510
imp 23511 95
= 9363 5679
imp 23513 95
imp 4683 23514
imp 23515 95
imp 23516 95
all 23517
imp 23518 95
imp 4679 23519
imp 23520 95
imp 9361 23521
imp 23522 95
imp 23523 22486
imp 23512 23524
imp 23498 23525
imp 23487 23526
all 23527
all 23528
all 23529
= 7325 5862
imp 23531 95
all 23532
imp 23533 95
+ 5867 3052
= 20 23535
imp 23536 95
all 23537
imp 23538 95
imp 23539 95
imp 23534 23540
imp 23541 95
imp 23542 95
imp 5858 23543
imp 23544 95
imp 23545 95
imp 461 23546
imp 23547 95
imp 23548 95
all 23549
imp 23550 95
imp 23551 95
all 23552
imp 23553 95
= 20633 5900
imp 23555 95
imp 20631 23556
imp 23557 95
imp 23558 95
all 23559
imp 23560 95
imp 20627 23561
imp 23562 95
imp 20623 23563
imp 23564 95
imp 5359 2122
* 2067 276
+ 23567 0
= 23568 5793
imp 23569 95
imp 20631 23570
imp 23571 95
imp 23572 95
all 23573
imp 23574 95
imp 20627 23575
imp 23576 95
imp 23566 23577
imp 23578 95
imp 5359 1445
* 2067 133
+ 23581 0
= 23582 5694
imp 23583 95
imp 20631 23584
imp 23585 95
imp 23586 95
all 23587
imp 23588 95
imp 20627 23589
imp 23590 95
imp 23580 23591
imp 23592 95
imp 23593 22586
imp 23579 23594
imp 23565 23595
imp 23554 23596
all 23597
all 23598
all 23599
all 23600
= 8146 5970
imp 23602 95
all 23603
imp 23604 95
+ 5975 2306
= 20 23606
imp 23607 95
all 23608
imp 23609 95
imp 23610 95
imp 23605 23611
imp 23612 95
imp 23613 95
imp 5966 23614
imp 23615 95
imp 23616 95
imp 461 23617
imp 23618 95
imp 23619 95
all 23620
imp 23621 95
imp 23622 95
all 23623
imp 23624 95
= 22061 6008
imp 23626 95
imp 20763 23627
imp 23628 95
imp 23629 95
all 23630
imp 23631 95
imp 20759 23632
imp 23633 95
imp 22059 23634
imp 23635 95
= 22047 5900
imp 23637 95
imp 20763 23638
imp 23639 95
imp 23640 95
all 23641
imp 23642 95
imp 20759 23643
imp 23644 95
imp 22045 23645
imp 23646 95
imp 5432 1445
* 2315 133
+ 23649 0
= 23650 5793
imp 23651 95
imp 20763 23652
imp 23653 95
imp 23654 95
all 23655
imp 23656 95
imp 20759 23657
imp 23658 95
imp 23648 23659
imp 23660 95
imp 23661 22694
imp 23647 23662
imp 23636 23663
imp 23625 23664
all 23665
all 23666
all 23667
all 23668
all 23669
= 2939 6079
imp 23671 95
all 23672
imp 23673 95
+ 6084 1026
= 20 23675
imp 23676 95
all 23677
imp 23678 95
imp 23679 95
imp 23674 23680
imp 23681 95
imp 23682 95
imp 6075 23683
imp 23684 95
imp 23685 95
imp 461 23686
imp 23687 95
imp 23688 95
all 23689
imp 23690 95
imp 23691 95
all 23692
imp 23693 95
imp 7619 22787
imp 8077 23695
imp 7608 23696
imp 23694 23697
all 23698
all 23699
all 23700
all 23701
all 23702
all 23703
imp 7090 22857
imp 8109 23705
imp 7640 23706
imp 2963 23707
all 23708
all 23709
all 23710
all 23711
all 23712
all 23713
all 23714
spec 23715 2315 4454
spec 23704 466 23716
spec 23670 276 23717
spec 23601 133 23718
spec 23530 118 23719
spec 23463 20 23720
spec 23394 8 23721
spec 23347 0 23722
mp 20399 23723 4454
mp 19014 23724 4454
mp 19732 23725 4454
mp 19743 23726 4454
mp 3026 23727 4454
mp 3039 23728 4454
mp 3051 23729 4454
mp 19050 23315 23730
subst 20365 0 551 21314 23731
mp 4732 4454 23732
intro 23733
gen 23734
mp 20347 20364 23735
intro 23736
dne 23737
mp 4731 4454 23738
intro 23739
gen 23740
mp 20347 20364 23741
intro 23742
dne 23743
mp 4700 4454 23744
intro 23745
gen 23746
mp 20347 20364 23747
intro 23748
dne 23749
mp 4674 4454 23750
intro 23751
gen 23752
mp 20344 20345 23753
intro 23754
dne 23755
mp 4647 4454 23756
intro 23757
gen 23758
mp 20330 20331 23759
intro 23760
dne 23761
mp 4621 4454 23762
intro 23763
gen 23764
mp 4590 20317 23765
intro 23766
dne 23767
mp 4594 4454 23768
intro 23769
gen 23770
mp 20296 20301 23771
intro 23772
dne 23773
intro 23774
intro 23775
intro 23776
intro 23777
intro 23778
intro 23779
gen 23780
gen 23781
gen 23782
gen 23783
gen 23784
gen 23785
intro 23786
intro 23787
intro 23788
intro 23789
intro 23790
gen 23791
gen 23792
gen 23793
gen 23794
gen 23795
gen 23796
gen 23797
gen 23798
gen 23799
gen 23800
gen 23801
gen 23802
mp 4033 20270 23803
intro 23804
imp 2356 319
= 2368 20
imp 23807 95
all 23808
imp 23809 95
imp 23810 95
imp 2366 23811
imp 23812 95
imp 2362 23813
imp 23814 95
imp 23806 23815
imp 23816 95
= 133 20
imp 2356 23818
= 5125 118
imp 23820 95
all 23821
imp 23822 95
imp 23823 95
imp 5113 23824
imp 23825 95
imp 2362 23826
imp 23827 95
imp 23819 23828
imp 23829 95
imp 2356 1264
= 2421 118
imp 23832 95
all 23833
imp 23834 95
imp 23835 95
imp 2420 23836
imp 23837 95
imp 2362 23838
imp 23839 95
imp 23831 23840
imp 23841 95
imp 23842 10965
imp 23830 23843
imp 3051 110
imp 2776 23845
all 23846
spec 13914 445 13915
spec 23847 118 23848
spec 23844 0 23849
imp 2356 10965
= 5125 8
imp 23852 95
all 23853
imp 23854 95
imp 23855 95
imp 5113 23856
imp 23857 95
imp 2362 23858
imp 23859 95
imp 23851 23860
imp 23861 95
= 12119 3728
imp 23863 95
imp 2131 23864
imp 23865 95
imp 23866 95
all 23867
imp 23868 95
imp 2127 23869
imp 23870 95
imp 4881 23871
imp 23872 95
+ 23095 1026
= 2974 23874
imp 23875 95
imp 2972 23876
imp 23877 95
imp 23878 95
all 23879
imp 23880 95
imp 2968 23881
imp 23882 95
imp 2964 23883
imp 23884 95
= 4564 23874
imp 23886 95
imp 2972 23887
imp 23888 95
imp 23889 95
all 23890
imp 23891 95
imp 2968 23892
imp 23893 95
imp 4563 23894
imp 23895 95
imp 23896 11214
imp 23885 23897
imp 4595 232
+ 2843 0
+ 23100 1447
= 23900 23901
imp 23902 95
imp 4604 23903
imp 23904 95
imp 23905 95
all 23906
imp 23907 95
imp 4600 23908
imp 23909 95
imp 23899 23910
imp 23911 95
= 4606 23901
imp 23913 95
imp 4604 23914
imp 23915 95
imp 23916 95
all 23917
imp 23918 95
imp 4600 23919
imp 23920 95
imp 4596 23921
imp 23922 95
imp 23923 110
imp 23912 23924
all 23925
* 445 1447
+ 23927 2145
= 244 23928
imp 23929 95
imp 242 23930
imp 23931 95
imp 23932 95
all 23933
imp 23934 95
imp 238 23935
imp 23936 95
imp 233 23937
imp 23938 95
= 333 23928
imp 23940 95
imp 242 23941
imp 23942 95
imp 23943 95
all 23944
imp 23945 95
imp 238 23946
imp 23947 95
imp 332 23948
imp 23949 95
imp 23950 110
imp 23939 23951
all 23952
all 23953
+ 9821 551
spec 349 23955 4454
spec 23954 276 23956
spec 23926 133 23957
spec 23898 8 23958
mp 3739 23959 4454
+ 1659 0
= 23961 23874
imp 23962 95
imp 270 23963
imp 23964 95
imp 23965 95
all 23966
imp 23967 95
imp 264 23968
imp 23969 95
imp 8699 23970
imp 23971 95
= 466 0
= 0 3663
subst 23974 3321 13974 14078 14076
* 20 13171
* 118 13171
= 23977 0
* 20 57
+ 23979 23979
* 118 57
+ 23981 23981
= 23982 0
+ 20 23979
+ 118 23981
= 23985 119
spec 59 20 4454
refl 23984
law 23988
subst 23986 23979 20 23987 23989
+ 0 23981
= 23982 23991
refl 23980
law 23993
subst 23992 23979 20 23987 23994
subst 23983 23984 13974 23990 23995
* 118 234
+ 23981 704
= 23997 23998
* 133 11
+ 313 1981
= 24000 24001
all 24002
spec 80 20 4454
spec 24003 57 24004
spec 23999 57 24005
subst 23978 23980 13974 23996 24006
= 4406 704
refl 9686
law 24009
subst 24008 445 13171 14074 24010
subst 11777 23976 13974 24007 24011
subst 11777 13974 3321 23975 24012
= 2153 9078
imp 24014 95
all 24015
imp 24016 95
+ 9083 466
= 20 24018
imp 24019 95
all 24020
imp 24021 95
imp 24022 95
imp 24017 24023
imp 24024 95
imp 24025 95
imp 9075 24026
imp 24027 95
imp 24028 95
imp 461 24029
imp 24030 95
imp 24031 95
all 24032
imp 24033 95
imp 24034 95
all 24035
imp 24036 95
= 175 7324
imp 24038 95
all 24039
imp 24040 95
imp 24041 2087
all 24042
all 24043
s 9076
* 24045 8
s 24046
= 298 24047
imp 24048 95
all 24049
imp 24050 95
* 0 24047
+ 24052 118
= 20 24053
imp 24054 95
all 24055
imp 24056 95
imp 24057 95
imp 24051 24058
imp 24059 95
imp 24060 95
imp 24044 24061
imp 24062 95
imp 24063 95
imp 461 24064
imp 24065 95
imp 24066 95
all 24067
imp 24068 95
imp 24069 95
all 24070
imp 24071 95
= 0 4406
imp 24072 24073
imp 24037 24074
= 275 9186
imp 24076 95
all 24077
imp 24078 95
+ 9191 133
= 20 24080
imp 24081 95
all 24082
imp 24083 95
imp 24084 95
imp 24079 24085
imp 24086 95
imp 24087 95
imp 9183 24088
imp 24089 95
imp 24090 95
imp 461 24091
imp 24092 95
imp 24093 95
all 24094
imp 24095 95
imp 24096 95
all 24097
imp 24098 95
= 175 8145
imp 24100 95
all 24101
imp 24102 95
imp 24103 2087
all 24104
all 24105
s 3690
* 24107 8
s 24108
= 298 24109
imp 24110 95
all 24111
imp 24112 95
* 0 24109
+ 24114 118
= 20 24115
imp 24116 95
all 24117
imp 24118 95
imp 24119 95
imp 24113 24120
imp 24121 95
imp 24122 95
imp 24106 24123
imp 24124 95
imp 24125 95
imp 461 24126
imp 24127 95
imp 24128 95
all 24129
imp 24130 95
imp 24131 95
all 24132
imp 24133 95
imp 24134 23040
imp 24099 24135
all 24136
spec 23061 603 23062
spec 24137 20 24138
spec 24075 276 24139
mp 3773 24140 4454
mp 3726 24141 4454
subst 23973 9686 3321 24013 24142
refl 276
law 24144
subst 2795 276 3321 24143 24145
= 314 603
imp 24147 95
imp 312 24148
imp 24149 95
imp 24150 95
all 24151
imp 24152 95
imp 768 24153
imp 24154 95
imp 6605 24155
imp 24156 95
= 3663 1
imp 24158 197
= 234 3670
imp 24160 95
all 24161
imp 24162 95
= 10 9802
imp 24164 95
all 24165
imp 24166 95
* 3670 8
+ 24168 0
= 24169 23874
imp 24170 95
imp 24167 24171
imp 24172 95
imp 24173 95
all 24174
imp 24175 95
imp 24163 24176
imp 24177 95
imp 24159 24178
imp 24179 95
imp 24157 24180
imp 768 24181
imp 4924 24182
= 3669 23901
imp 24184 95
imp 3667 24185
imp 24186 95
imp 24187 95
all 24188
imp 24189 95
imp 3662 24190
imp 24191 95
imp 3658 24192
imp 24193 95
imp 2241 24194
imp 695 24195
imp 5004 24196
all 24197
= 226 1447
imp 24199 95
imp 225 24200
imp 24201 95
imp 24202 95
all 24203
imp 24204 95
imp 695 24205
imp 24206 95
imp 1235 24207
imp 24208 95
+ 23927 118
= 3669 24210
imp 24211 95
imp 3667 24212
imp 24213 95
imp 24214 95
all 24215
imp 24216 95
imp 3662 24217
imp 24218 95
imp 3658 24219
imp 24220 95
imp 24209 24221
imp 695 24222
imp 1314 24223
all 24224
all 24225
spec 3688 466 4454
spec 24226 551 24227
spec 24198 20 24228
spec 24183 8 24229
mp 4846 24230 4454
= 298 9078
imp 24232 95
all 24233
imp 24234 95
+ 9083 118
= 20 24236
imp 24237 95
all 24238
imp 24239 95
imp 24240 95
imp 24235 24241
imp 24242 95
imp 24243 95
imp 9075 24244
imp 24245 95
imp 24246 95
imp 461 24247
imp 24248 95
imp 24249 95
all 24250
imp 24251 95
imp 24252 95
all 24253
imp 24254 95
imp 24255 264
spec 23211 603 23213
spec 24256 20 24257
mp 3773 24258 4454
mp 238 24231 24259
mp 3784 24260 4454
subst 23972 3321 276 24146 24261
mp 23873 23960 24262
subst 23862 133 8 24263 4454
mp 23817 23850 24264
mp 2432 24265 4454
intro 24266
intro 24267
intro 24268
intro 24269
intro 24270
intro 24271
gen 24272
gen 24273
gen 24274
gen 24275
gen 24276
gen 24277
intro 24278
gen 24279
gen 24280
gen 24281
mp 3799 23805 24282
intro 24283
mp 3653 4454 4454
intro 24285
intro 24286
mp 3655 4454 24287
intro 24288
dne 24289
mp 695 24290 4454
= 3321 1
imp 24292 232
= 234 3663
imp 24294 95
all 24295
imp 24296 95
= 10 3670
imp 24298 95
all 24299
imp 24300 95
* 3663 20
+ 24302 0
= 24303 12024
imp 24304 95
imp 24301 24305
imp 24306 95
imp 24307 95
all 24308
imp 24309 95
imp 24297 24310
imp 24311 95
imp 24293 24312
imp 24313 95
+ 1883 133
s 24315
+ 24316 0
= 24317 3663
imp 24318 95
all 24319
imp 24320 95
+ 3668 2748
= 24322 3671
imp 24323 95
imp 24321 24324
imp 24325 95
imp 24158 231
* 3670 118
+ 24328 0
+ 9821 276
= 24329 24330
imp 24331 95
imp 24167 24332
imp 24333 95
imp 24334 95
all 24335
imp 24336 95
imp 24163 24337
imp 24338 95
imp 24327 24339
imp 24340 95
imp 24307 24341
= 24169 24330
imp 24343 95
imp 24167 24344
imp 24345 95
= 3670 1
imp 24347 232
= 234 9802
imp 24349 95
all 24350
imp 24351 95
= 10 9821
imp 24353 95
all 24354
imp 24355 95
* 9802 20
+ 24357 0
+ 3727 466
= 24358 24359
imp 24360 95
imp 24356 24361
imp 24362 95
imp 24363 95
all 24364
imp 24365 95
imp 24352 24366
imp 24367 95
imp 24348 24368
imp 24369 95
imp 24346 24370
all 24371
= 226 24359
imp 24373 95
imp 225 24374
imp 24375 95
+ 23095 551
= 244 24377
imp 24378 95
imp 242 24379
imp 24380 95
imp 24381 95
all 24382
imp 24383 95
imp 238 24384
imp 24385 95
imp 233 24386
imp 24387 95
imp 24376 24388
all 24389
all 24390
spec 259 3671 4454
spec 24391 3321 24392
spec 24372 8 24393
spec 24342 2748 24394
+ 1883 274
+ 24396 0
= 24397 3663
imp 24398 95
all 24399
imp 24400 95
= 24317 24396
imp 24402 95
all 24403
imp 24404 95
+ 3321 276
s 24406
+ 24407 0
+ 3321 277
= 24408 24409
imp 24410 95
all 24411
imp 24412 95
+ 24409 0
= 24414 8
imp 24415 95
all 24416
imp 24417 95
= 24408 8
imp 24419 95
all 24420
imp 24421 95
imp 24418 24422
imp 24413 24423
+ 3663 466
s 24425
+ 24426 0
= 24427 20
imp 24428 95
all 24429
imp 24430 95
= 24427 8
imp 24432 95
all 24433
imp 24434 95
imp 114 24435
imp 24431 24436
all 24437
+ 2367 297
s 2748
spec 131 24440 4454
spec 24438 24439 24441
spec 24424 3321 24442
= 24440 24439
= 24316 0
imp 24445 24422
spec 116 24440 4454
spec 24446 24439 24447
+ 0 13998
+ 57 24449
= 0 24396
= 24396 0
+ 0 0
+ 24453 10015
+ 15043 10966
= 24455 0
+ 57 13998
+ 0 24457
+ 8 234
= 24459 14954
spec 37 0 4454
spec 36 57 24461
spec 24460 13998 24462
+ 0 10015
+ 0 24464
+ 8 10966
+ 8 24466
= 24467 11
spec 24460 118 24462
refl 24465
law 24470
subst 24468 24464 24457 24469 24471
+ 15043 0
+ 8 11
= 24473 24474
spec 26 0 4454
spec 25 0 24476
spec 24475 10015 24477
subst 24456 24465 24458 24472 24478
subst 24456 24458 24450 24463 24479
+ 24453 297
+ 15043 274
= 24482 24473
+ 0 133
= 134 24484
spec 18 118 4454
spec 24485 57 24486
= 14815 0
s 11239
+ 133 1
s 24490
= 24491 199
refl 24489
law 24493
subst 24492 11239 118 11241 24494
addS 118 1
law 24496
subst 24488 24489 297 24495 24497
refl 4156
law 24499
subst 14856 4156 297 24498 24500
subst 10311 4156 10015 24487 24501
refl 24481
law 24503
subst 24483 297 10015 24502 24504
+ 0 274
= 24396 24506
= 15138 0
= 15146 0
+ 0 61
= 15148 11
refl 24510
law 24512
subst 24511 61 0 10760 24513
+ 0 447
= 15146 24515
refl 14056
law 24517
subst 24516 61 0 10760 24518
subst 24509 24510 24453 24514 24519
spec 14057 0 14063
subst 24508 14056 24453 24520 24521
= 1883 70
refl 2367
law 24524
subst 24523 445 13171 14074 24525
subst 16206 14055 24453 24522 24526
refl 24439
law 24528
subst 24507 2367 24453 24527 24529
subst 24452 24481 24454 24505 24530
subst 24452 24454 24450 24480 24531
subst 24451 24439 24450 24532 24529
+ 24449 57
+ 8 133
+ 8 24535
+ 24536 57
= 24537 0
+ 13998 57
+ 0 24539
+ 24535 57
+ 8 24541
= 24542 11
= 24541 0
+ 0 4156
+ 8 14815
= 24546 11
refl 24545
law 24548
subst 24547 4156 10015 24487 24549
+ 24535 0
= 24551 13989
spec 25 118 24476
spec 24552 57 24553
subst 24544 24545 24464 24550 24554
subst 24544 24464 24457 24469 24555
refl 24540
law 24557
subst 24543 24539 24457 24556 24558
+ 24536 0
+ 8 24551
= 24560 24561
spec 25 13998 24476
spec 24562 57 24563
subst 24538 24540 24458 24559 24564
subst 24538 24458 24450 24463 24565
s 24449
= 0 24537
+ 24449 1
s 24569
+ 24536 1
s 24571
= 24572 199
add0 24449
law 24574
refl 24570
law 24576
subst 24573 24569 24449 24575 24577
addS 24449 1
law 24579
subst 24538 24570 24567 24578 24580
refl 24534
law 24582
subst 24568 24534 24567 24581 24583
= 24316 199
= 24315 0
+ 24453 118
spec 24475 118 24477
= 24315 24484
refl 2748
law 24590
subst 24589 2367 24453 24527 24591
subst 24586 24587 24449 24588 24592
refl 24440
law 24594
subst 24585 2748 24449 24593 24595
subst 24445 24567 24534 24584 24596
subst 24445 24534 24450 24566 24597
subst 24445 24450 24439 24533 24598
mp 24444 24448 24599
mp 24405 24443 24600
= 14339 3663
imp 24602 95
all 24603
imp 24604 95
= 24414 3670
imp 24606 95
all 24607
imp 24608 95
= 4034 8
imp 24610 95
all 24611
imp 24612 95
imp 24613 24418
imp 24609 24614
+ 3663 546
+ 24616 0
= 24617 20
imp 24618 95
all 24619
imp 24620 95
= 24617 8
imp 24622 95
all 24623
imp 24624 95
imp 114 24625
imp 24621 24626
all 24627
spec 131 24439 4454
spec 24628 3321 24629
spec 24615 3321 24630
+ 1883 445
+ 24632 0
= 24633 3663
imp 24634 95
all 24635
imp 24636 95
= 24397 24632
imp 24638 95
all 24639
imp 24640 95
= 24414 12249
imp 24642 95
all 24643
imp 24644 95
+ 12249 0
= 24646 8
imp 24647 95
all 24648
imp 24649 95
imp 24650 24418
imp 24645 24651
spec 24628 12360 24629
spec 24652 3321 24653
= 4386 1883
imp 24655 95
all 24656
imp 24657 95
= 14294 3321
imp 24659 95
all 24660
imp 24661 95
= 1495 8
imp 24663 95
all 24664
imp 24665 95
= 24414 4403
imp 24667 95
all 24668
imp 24669 95
imp 24666 24670
imp 24662 24671
+ 3663 8
= 12050 24673
imp 24674 95
all 24675
imp 24676 95
imp 114 24677
imp 24605 24678
all 24679
= 4034 118
imp 24681 95
all 24682
imp 24683 95
+ 10482 0
= 24685 141
imp 24686 95
all 24687
imp 24688 95
imp 114 24689
imp 24684 24690
all 24691
all 24692
spec 150 2367 4454
spec 24693 2367 24694
spec 24680 297 24695
spec 24672 445 24696
spec 98 2367 4454
mp 24658 24697 24698
imp 5161 5157
spec 181 118 4454
spec 24700 57 24701
mp 1691 24702 4454
mp 2366 24699 24703
mp 24641 24654 24704
+ 12548 0
= 24706 3663
imp 24707 95
all 24708
imp 24709 95
= 24633 12548
imp 24711 95
all 24712
imp 24713 95
= 24646 12549
imp 24715 95
all 24716
imp 24717 95
+ 12549 0
= 24719 8
imp 24720 95
all 24721
imp 24722 95
imp 24723 24650
imp 24718 24724
+ 12265 0
= 24726 20
imp 24727 95
all 24728
imp 24729 95
= 24726 8
imp 24731 95
all 24732
imp 24733 95
imp 114 24734
imp 24730 24735
all 24736
* 445 199
spec 131 12360 4454
spec 24737 24738 24739
spec 24725 3321 24740
= 12360 24738
= 24632 0
imp 24743 24650
spec 116 12360 4454
spec 24744 24738 24745
+ 57 24453
+ 57 24747
= 0 12548
= 12548 0
* 13171 234
= 15695 0
+ 234 234
= 15704 0
+ 0 234
+ 57 24755
= 15338 234
spec 24460 0 24462
refl 24756
law 24759
subst 24757 24755 24747 24758 24760
spec 14956 0 14957
spec 14955 234 24762
subst 24754 24756 24748 24761 24763
+ 15732 15732
= 15709 0
+ 234 15732
= 15712 14953
= 15679 0
= 15717 0
+ 57 61
= 15720 234
refl 24771
law 24773
subst 24772 61 0 10760 24774
= 15717 24515
refl 15733
law 24777
subst 24776 15716 57 15727 24778
subst 24770 24771 234 24775 24779
spec 15734 0 15740
subst 24769 15733 234 24780 24781
refl 24767
law 24783
subst 24768 15732 234 24782 24784
+ 0 15679
= 15709 24786
refl 24765
law 24788
subst 24787 15732 234 24782 24789
subst 24766 24767 24753 24785 24790
spec 14057 234 14063
subst 24752 24765 24753 24791 24792
subst 24752 24753 24748 24764 24793
* 13171 199
* 13171 9
= 24796 14055
= 9 0
spec 18 0 4454
spec 17 57 24799
= 0 4205
= 4205 0
s 2
s 10677
= 24804 199
refl 24803
law 24806
subst 24805 2 0 10737 24807
addS 0 1
law 24809
subst 24802 24803 199 24808 24810
refl 14089
law 24812
subst 24801 14089 199 24811 24813
subst 24798 14089 234 24800 24814
refl 24795
law 24816
subst 24797 199 234 24815 24817
* 0 9
= 12548 24819
refl 24738
law 24821
subst 24820 445 13171 14074 24822
subst 24750 24795 24751 24818 24823
subst 24750 24751 24748 24794 24824
subst 24749 24738 24748 24825 24822
+ 24453 13171
= 15327 0
+ 0 14951
= 15334 0
spec 24460 234 24462
subst 24830 24756 24748 24761 24831
+ 0 13171
+ 0 24833
= 15347 11
= 15346 0
+ 57 14089
= 15352 234
refl 24837
law 24839
subst 24838 14089 234 24800 24840
spec 24460 57 24462
subst 24836 24837 14951 24841 24842
refl 24834
law 24844
subst 24835 24833 14951 24843 24845
spec 24475 13171 24477
subst 24828 24834 24829 24846 24847
subst 24828 24829 24748 24832 24848
+ 24453 445
+ 15043 445
= 24851 24473
refl 24850
law 24853
subst 24852 445 13171 14074 24854
= 24632 15023
refl 12360
law 24857
subst 24856 2367 24453 24527 24858
subst 24743 24850 24827 24855 24859
subst 24743 24827 24748 24849 24860
subst 24743 24748 24738 24826 24861
mp 24742 24746 24862
mp 24714 24741 24863
= 24719 3670
imp 24865 95
all 24866
imp 24867 95
imp 24613 24723
imp 24868 24869
+ 12640 0
= 24871 20
imp 24872 95
all 24873
imp 24874 95
= 24871 8
imp 24876 95
all 24877
imp 24878 95
imp 114 24879
imp 24875 24880
all 24881
spec 131 24738 4454
spec 24882 3321 24883
spec 24870 3321 24884
= 24719 1883
imp 24886 95
all 24887
imp 24888 95
imp 192 24889
imp 2551 24890
= 14294 1883
imp 24892 95
all 24893
imp 24894 95
imp 114 24895
imp 2551 24896
all 24897
= 14294 154
imp 24899 95
all 24900
imp 24901 95
imp 114 24902
imp 1310 24903
all 24904
all 24905
spec 163 445 4454
spec 24906 445 24907
spec 24898 199 24908
spec 24891 20 24909
mp 2551 24910 12145
mp 225 24911 4454
mp 24710 24885 24912
= 3321 3321
imp 12826 24613
spec 116 3321 4454
spec 24915 3321 24916
mp 24914 24917 14076
mp 24605 24913 24918
mp 24710 24864 24919
mp 24637 24705 24920
mp 24401 24631 24921
mp 24605 24922 24918
mp 24401 24601 24923
mp 24321 4454 24924
+ 24302 24315
= 24926 0
* 445 226
+ 24928 118
* 445 843
+ 24930 133
= 24931 2368
refl 24929
law 24933
subst 24932 226 133 4454 24934
+ 1817 118
+ 1817 24936
+ 0 24937
+ 0 24938
= 0 24931
= 24931 0
+ 1817 1817
+ 0 24942
+ 0 24943
+ 24944 118
* 20 118
+ 24946 24946
+ 8 24947
+ 8 24948
+ 24949 133
= 24950 0
+ 24943 118
+ 0 24952
+ 24948 133
+ 8 24954
= 24955 11
= 24954 0
+ 24942 118
+ 0 24958
+ 24947 133
+ 8 24960
= 24961 11
+ 24947 0
+ 24946 0
+ 24946 24964
= 24963 24965
* 118 133
+ 24967 8
+ 24968 0
+ 24967 11
= 24969 24970
all 24971
spec 26 1817 4454
spec 24972 1817 24973
spec 24966 118 24974
refl 24959
law 24976
subst 24962 24958 24937 24975 24977
+ 24948 0
+ 8 24963
= 24979 24980
spec 25 24942 24476
spec 24981 118 24982
subst 24957 24959 24938 24978 24983
refl 24953
law 24985
subst 24956 24952 24938 24984 24986
+ 24949 0
+ 8 24979
= 24988 24989
spec 25 24943 24476
spec 24990 118 24991
subst 24951 24953 24939 24987 24992
= 24931 24484
= 24930 0
+ 0 1817
* 13171 24996
+ 8 24946
* 13171 24998
= 24999 0
+ 24996 24996
+ 24998 24998
= 25002 0
+ 1817 24996
+ 0 25004
+ 24946 24998
+ 8 25006
= 25007 11
+ 24946 11
+ 8 24964
= 25009 25010
+ 24967 0
+ 8 25012
= 24970 25013
all 25014
spec 37 1817 4454
spec 25015 0 25016
spec 25011 1817 25017
refl 25005
law 25019
subst 25008 25004 24943 25018 25020
+ 24998 0
= 25022 25010
spec 25 1817 24476
spec 25023 24996 25024
subst 25003 25005 24944 25021 25025
* 57 24996
+ 25027 25027
* 57 24998
+ 25029 25029
= 25030 0
+ 24996 25027
+ 24998 25029
= 25033 25022
= 25029 0
* 57 1817
+ 61 25036
* 57 24946
+ 447 25038
= 25039 0
+ 0 25036
+ 8 25038
= 25042 11
spec 62 1817 4454
refl 25041
law 25045
subst 25043 25036 1817 25044 25046
+ 0 25038
= 25039 25048
refl 25037
law 25050
subst 25049 61 0 10760 25051
subst 25040 25041 24996 25047 25052
spec 15738 0 15739
spec 15737 1817 25054
subst 25035 25037 24996 25053 25055
refl 25032
law 25057
subst 25034 25027 24996 25056 25058
+ 0 25029
= 25030 25060
refl 25028
law 25062
subst 25061 25027 24996 25056 25063
subst 25031 25032 25001 25059 25064
spec 14057 24996 14063
subst 25000 25028 25001 25065 25066
subst 25000 25001 24944 25026 25067
* 13171 226
* 13171 843
= 25070 14055
= 843 0
+ 1817 0
+ 0 24946
= 24964 25074
spec 18 1817 4454
spec 25075 0 25076
= 843 16
spec 12928 8 12929
refl 226
law 25080
subst 25078 75 1817 25079 25081
subst 25072 25073 24996 25077 25082
refl 25069
law 25084
subst 25071 226 24996 25083 25085
= 24930 846
refl 24928
law 25088
subst 25087 445 13171 14074 25089
subst 24995 25069 24997 25086 25090
subst 24995 24997 24944 25068 25091
subst 24994 24928 24944 25092 24934
subst 24941 24945 24939 24993 25093
subst 24940 24929 24939 25094 24934
+ 24942 24449
+ 24947 24536
= 25097 0
+ 0 24936
+ 0 25099
+ 1817 25100
+ 24946 133
+ 8 25102
+ 8 25103
+ 24946 25104
= 25105 0
+ 1817 25099
+ 0 25107
+ 24946 25103
+ 8 25109
= 25110 11
spec 25011 24936 25017
refl 25108
law 25113
subst 25111 25107 24938 25112 25114
spec 25011 25099 25017
subst 25106 25108 24939 25115 25116
+ 1817 24449
+ 1817 25118
+ 24946 24536
+ 24946 25120
= 25121 24964
= 25120 0
+ 1817 13998
+ 0 25124
+ 24946 24535
+ 8 25126
= 25127 11
spec 25011 118 25017
refl 25125
law 25130
subst 25128 25124 25099 25129 25131
spec 25011 13998 25017
subst 25123 25125 25100 25132 25133
refl 25119
law 25135
subst 25122 25118 25100 25134 25136
spec 24966 24449 24974
subst 25098 25119 25101 25137 25138
subst 25098 25101 24939 25117 25139
+ 24942 2748
+ 24947 24315
= 25142 24963
refl 25141
law 25144
subst 25143 2748 24449 24593 25145
+ 0 24315
= 24926 25147
= 24302 0
* 13974 8
* 13981 20
= 25151 0
+ 75 75
+ 243 243
= 25154 0
+ 1817 75
+ 24946 243
= 25157 24964
refl 25156
law 25159
subst 25158 75 1817 25079 25160
+ 0 243
= 25154 25162
refl 25153
law 25164
subst 25163 75 1817 25079 25165
subst 25155 25156 24942 25161 25166
* 13981 0
+ 704 704
= 25168 25169
* 12055 0
+ 1981 65
= 25171 25172
all 25173
spec 86 20 4454
spec 25174 20 25175
spec 25170 8 25176
subst 25152 25153 24942 25167 25177
= 24302 4472
refl 3668
law 25180
subst 25179 3321 13974 14078 25181
subst 25149 25150 24942 25178 25182
refl 24322
law 25184
subst 25148 3668 24942 25183 25185
subst 24927 25141 25096 25146 25186
subst 24927 25096 24939 25140 25187
subst 24927 24939 24929 25095 25188
subst 24927 24929 3671 24935 25189
mp 24323 24925 25190
intro 25191
mp 24326 24395 25192
intro 25193
mp 3646 4454 4454
intro 25195
intro 25196
mp 3648 4454 25197
intro 25198
dne 25199
mp 3646 25194 25200
intro 25201
mp 225 4454 4454
intro 25203
intro 25204
mp 3648 4454 25205
intro 25206
dne 25207
mp 225 25202 25208
intro 25209
mp 3649 25210 4454
mp 24314 4454 25211
intro 25212
gen 25213
mp 3651 24291 25214
intro 25215
dne 25216
intro 25217
intro 25218
intro 25219
gen 25220
gen 25221
gen 25222
gen 25223
mp 3689 24284 25224
intro 25225
mp 3628 4454 4454
intro 25227
intro 25228
mp 3630 4454 25229
intro 25230
dne 25231
mp 3625 4454 4454
intro 25233
intro 25234
mp 3627 25232 25235
intro 25236
dne 25237
mp 3622 4454 4454
intro 25239
intro 25240
mp 3624 25238 25241
intro 25242
dne 25243
mp 3619 4454 4454
intro 25245
intro 25246
mp 3621 25244 25247
intro 25248
dne 25249
mp 3616 4454 4454
intro 25251
intro 25252
mp 3618 25250 25253
intro 25254
dne 25255
mp 2849 25256 4454
mp 2783 25257 4454
mp 2657 25258 4454
mp 2677 25259 4454
subst 2415 0 466 25260 14115
mp 2881 4454 4454
intro 25262
intro 25263
mp 2883 4454 25264
intro 25265
dne 25266
mp 2878 4454 4454
intro 25268
intro 25269
mp 2880 25267 25270
intro 25271
dne 25272
mp 2875 4454 4454
intro 25274
intro 25275
mp 2877 25273 25276
intro 25277
dne 25278
mp 2872 4454 4454
intro 25280
intro 25281
mp 2874 25279 25282
intro 25283
dne 25284
mp 2869 4454 4454
intro 25286
intro 25287
mp 2871 25285 25288
intro 25289
dne 25290
mp 2849 25291 4454
mp 2783 25292 4454
mp 2657 25293 4454
mp 2677 25294 4454
subst 320 466 0 25261 25295
intro 25296
imp 772 2433
imp 940 25298
spec 220 20 4454
spec 25299 57 25300
mp 1314 25301 4454
= 1 20
imp 25303 95
= 5 118
imp 25305 95
all 25306
imp 25307 95
spec 9519 20 9520
spec 103 20 4454
mp 25308 25309 25310
subst 197 1 20 4454 5636
mp 231 4454 25312
intro 25313
mp 25304 25311 25314
mp 238 25302 25315
mp 2677 25297 25316
mp 110 4454 25317
intro 25318
mp 3613 4454 4454
intro 25320
intro 25321
mp 3618 25250 25322
intro 25323
dne 25324
mp 2849 25325 4454
mp 2783 25326 4454
mp 2657 25327 4454
mp 231 25328 4454
subst 2415 0 551 25329 14115
mp 2864 4454 4454
intro 25331
intro 25332
mp 2871 25285 25333
intro 25334
dne 25335
mp 2849 25336 4454
mp 2783 25337 4454
mp 2657 25338 4454
mp 231 25339 4454
subst 320 551 0 25330 25340
mp 110 4454 25341
intro 25342
mp 8743 25319 25343
intro 25344
dne 25345
intro 25346
imp 1494 10965
imp 5161 25348
spec 220 118 4454
spec 25349 57 25350
mp 1691 25351 4454
= 1 118
imp 25353 95
= 5 133
imp 25355 95
all 25356
imp 25357 95
spec 9519 118 9520
spec 103 118 4454
mp 25358 25359 25360
subst 197 1 118 4454 5636
mp 1445 4454 25362
intro 25363
mp 25354 25361 25364
mp 768 25352 25365
mp 2657 25347 25366
mp 110 4454 25367
intro 25368
mp 3610 4454 4454
intro 25370
intro 25371
mp 3621 25244 25372
intro 25373
dne 25374
mp 2849 25375 4454
mp 2783 25376 4454
mp 1445 25377 4454
mp 2677 25378 4454
subst 2415 0 603 25379 14115
mp 2859 4454 4454
intro 25381
intro 25382
mp 2874 25279 25383
intro 25384
dne 25385
mp 2849 25386 4454
mp 2783 25387 4454
mp 1445 25388 4454
mp 2677 25389 4454
subst 320 603 0 25380 25390
intro 25391
mp 2677 25392 25316
mp 110 4454 25393
intro 25394
mp 3606 4454 4454
intro 25396
intro 25397
mp 3624 25238 25398
intro 25399
dne 25400
mp 2849 25401 4454
mp 2783 25402 4454
mp 1445 25403 4454
mp 231 25404 4454
subst 2415 0 1026 25405 14115
mp 2854 4454 4454
intro 25407
intro 25408
mp 2877 25273 25409
intro 25410
dne 25411
mp 2849 25412 4454
mp 2783 25413 4454
mp 1445 25414 4454
mp 231 25415 4454
subst 320 1026 0 25406 25416
mp 110 4454 25417
intro 25418
mp 8743 25395 25419
intro 25420
dne 25421
mp 110 4454 25422
intro 25423
mp 2784 25369 25424
intro 25425
dne 25426
mp 110 4454 25427
intro 25428
mp 3602 4454 4454
intro 25430
intro 25431
mp 3627 25232 25432
intro 25433
dne 25434
mp 2122 25435 4454
subst 2415 0 2846 25436 14115
mp 2848 4454 4454
intro 25438
intro 25439
mp 2880 25267 25440
intro 25441
dne 25442
mp 2122 25443 4454
subst 320 2846 0 25437 25444
mp 110 4454 25445
intro 25446
mp 2783 25429 25447
intro 25448
dne 25449
mp 110 4454 25450
intro 25451
mp 3600 4454 4454
intro 25453
intro 25454
mp 3630 4454 25455
intro 25456
dne 25457
mp 2121 25458 4454
subst 2415 0 2843 25459 14115
mp 2845 4454 4454
intro 25461
intro 25462
mp 2883 4454 25463
intro 25464
dne 25465
mp 2121 25466 4454
subst 320 2843 0 25460 25467
mp 110 4454 25468
intro 25469
mp 2849 25452 25470
intro 25471
dne 25472
intro 25473
intro 25474
intro 25475
intro 25476
gen 25477
gen 25478
gen 25479
gen 25480
gen 25481
gen 25482
gen 25483
gen 25484
gen 25485
gen 25486
mp 3645 25226 25487
intro 25488
+ 23927 466
= 0 25490
imp 2356 25491
= 2421 3558
imp 25493 95
all 25494
imp 25495 95
imp 25496 95
imp 2420 25497
imp 25498 95
imp 2362 25499
imp 25500 95
imp 25492 25501
imp 25502 95
= 0 3558
imp 2356 25504
= 2421 3994
imp 25506 95
all 25507
imp 25508 95
imp 25509 95
imp 2420 25510
imp 25511 95
imp 2362 25512
imp 25513 95
imp 25505 25514
imp 25515 95
imp 25516 2790
+ 1883 603
= 0 25518
imp 2356 25519
+ 3321 1026
= 2421 25521
imp 25522 95
all 25523
imp 25524 95
imp 25525 95
imp 2420 25526
imp 25527 95
imp 2362 25528
imp 25529 95
imp 25520 25530
imp 25531 95
imp 25532 2785
all 25533
imp 4846 25534
spec 3337 466 4454
spec 25535 1447 25536
mp 2647 25537 4454
spec 25517 0 25538
imp 2356 110
= 2765 8
imp 25541 95
all 25542
imp 25543 95
imp 25544 95
imp 2764 25545
imp 25546 95
imp 2362 25547
imp 25548 95
imp 25540 25549
imp 25550 95
imp 3293 232
+ 4069 0
= 25553 3558
imp 25554 95
imp 3302 25555
imp 25556 95
imp 25557 95
all 25558
imp 25559 95
imp 3298 25560
imp 25561 95
imp 25552 25562
imp 25563 95
= 3303 3994
imp 25565 95
imp 3302 25566
imp 25567 95
imp 25568 95
all 25569
imp 25570 95
imp 3298 25571
imp 25572 95
imp 3294 25573
imp 25574 95
imp 25575 25504
spec 3316 25490 4454
spec 25576 8 25577
= 23961 3994
imp 25579 95
imp 270 25580
imp 25581 95
imp 25582 95
all 25583
imp 25584 95
imp 264 25585
imp 25586 95
imp 8699 25587
imp 25588 95
imp 3497 502
imp 25590 95
imp 25591 95
imp 461 25592
imp 25593 95
imp 25594 95
all 25595
imp 25596 95
imp 25597 95
all 25598
imp 25599 95
imp 25600 514
spec 516 445 4454
spec 25601 20 25602
mp 3556 25603 4454
subst 25589 20 57 25604 4454
mp 25564 25578 25605
subst 25551 8 25490 25606 4454
mp 25503 25539 25607
subst 2415 0 466 25608 14115
= 466 3376
imp 4595 25610
imp 2741 25611
= 466 2306
imp 4850 25613
imp 2741 25614
= 466 3052
imp 4595 25616
imp 4929 25617
= 466 2315
imp 4850 25619
imp 4929 25620
imp 25621 95
imp 25618 25622
imp 25623 95
imp 25624 95
imp 25615 25625
imp 25626 95
imp 25627 95
imp 25612 25628
imp 25629 95
= 118 3376
imp 4595 25631
imp 2741 25632
= 118 2306
imp 4850 25634
imp 2741 25635
= 118 3052
imp 4595 25637
imp 4929 25638
= 118 2315
imp 4850 25640
imp 4929 25641
imp 25642 95
imp 25639 25643
imp 25644 95
imp 25645 95
imp 25636 25646
imp 25647 95
imp 25648 95
imp 25633 25649
imp 25650 95
= 133 3372
imp 2741 25652
imp 4648 25653
= 133 3376
imp 4929 25655
imp 4648 25656
= 133 2306
imp 2741 25658
imp 5009 25659
= 133 3052
imp 4929 25661
imp 5009 25662
imp 25663 95
imp 25660 25664
imp 25665 95
imp 25666 95
imp 25657 25667
imp 25668 95
imp 25669 95
imp 25654 25670
imp 25671 95
imp 2741 3386
imp 4648 25673
imp 4929 3391
imp 4648 25675
imp 2741 3059
imp 5009 25677
imp 4929 3064
imp 5009 25679
imp 25680 95
imp 25678 25681
imp 25682 95
imp 25683 95
imp 25676 25684
imp 25685 95
imp 25686 95
imp 25674 25687
imp 25688 95
imp 25689 10965
imp 25672 25690
imp 4924 25691
imp 5004 25692
= 8 3380
imp 4648 25694
imp 3479 25695
= 8 3372
imp 5009 25697
imp 3479 25698
= 8 3376
imp 4648 25700
imp 4738 25701
= 8 2306
imp 5009 25703
imp 4738 25704
imp 25705 95
imp 25702 25706
imp 25707 95
imp 25708 95
imp 25699 25709
imp 25710 95
imp 25711 95
imp 25696 25712
imp 25713 95
imp 4648 3381
imp 3479 25715
imp 5009 3386
imp 3479 25717
imp 4648 3391
imp 4738 25719
imp 5009 3059
imp 4738 25721
imp 25722 95
imp 25720 25723
imp 25724 95
imp 25725 95
imp 25718 25726
imp 25727 95
imp 25728 95
imp 25716 25729
imp 25730 95
imp 25731 110
imp 25714 25732
imp 5004 25733
imp 5064 25734
all 25735
+ 2067 0
= 25737 57
imp 25738 95
all 25739
imp 25740 95
= 8 3839
imp 231 25742
imp 5359 25743
imp 2677 25694
imp 5359 25745
= 2145 57
imp 231 25697
imp 25747 25748
imp 2677 25700
imp 25747 25750
imp 25751 95
imp 25749 25752
imp 25753 95
imp 25754 95
imp 25746 25755
imp 25756 95
imp 25757 95
imp 25744 25758
imp 25759 95
imp 231 3840
imp 5359 25761
imp 2677 3381
imp 5359 25763
imp 231 3386
imp 25747 25765
imp 2677 3391
imp 25747 25767
imp 25768 95
imp 25766 25769
imp 25770 95
imp 25771 95
imp 25764 25772
imp 25773 95
imp 25774 95
imp 25762 25775
imp 25776 95
imp 25777 110
imp 25760 25778
imp 1314 25779
imp 25741 25780
all 25781
all 25782
= 8 5752
imp 231 25784
imp 1445 25785
imp 2677 25742
imp 1445 25787
imp 231 25694
imp 2657 25789
imp 2677 25697
imp 2657 25791
imp 25792 95
imp 25790 25793
imp 25794 95
imp 25795 95
imp 25788 25796
imp 25797 95
imp 25798 95
imp 25786 25799
imp 25800 95
imp 231 18416
imp 1445 25802
imp 2677 3840
imp 1445 25804
imp 231 3381
imp 2657 25806
imp 2677 3386
imp 2657 25808
imp 25809 95
imp 25807 25810
imp 25811 95
imp 25812 95
imp 25805 25813
imp 25814 95
imp 25815 95
imp 25803 25816
imp 25817 95
imp 25818 110
imp 25801 25819
imp 1314 25820
imp 1691 25821
all 25822
all 25823
all 25824
= 8 5664
imp 231 25826
imp 1445 25827
imp 2677 25784
imp 1445 25829
imp 2657 25743
imp 25831 3254
imp 25832 95
imp 25833 95
imp 25830 25834
imp 25835 95
imp 25836 95
imp 25828 25837
imp 25838 95
imp 231 18582
imp 1445 25840
imp 2677 18416
imp 1445 25842
imp 2657 25761
imp 25844 3272
imp 25845 95
imp 25846 95
imp 25843 25847
imp 25848 95
imp 25849 95
imp 25841 25850
imp 25851 95
imp 25852 110
imp 25839 25853
imp 1314 25854
imp 1691 25855
all 25856
all 25857
all 25858
all 25859
= 8 5743
imp 231 25861
imp 1445 25862
imp 2677 25826
imp 1445 25864
imp 25865 3257
imp 25866 95
imp 25867 95
imp 25863 25868
imp 25869 95
imp 231 18744
imp 1445 25871
imp 2677 18582
imp 1445 25873
imp 25874 3275
imp 25875 95
imp 25876 95
imp 25872 25877
imp 25878 95
imp 25879 110
imp 25870 25880
imp 1314 25881
imp 1691 25882
all 25883
all 25884
all 25885
all 25886
all 25887
imp 231 21453
imp 1445 25889
imp 25890 3260
imp 25891 95
imp 1445 21405
imp 25893 3278
imp 25894 95
imp 25895 110
imp 25892 25896
imp 1314 25897
imp 1691 25898
all 25899
all 25900
all 25901
all 25902
all 25903
all 25904
spec 3291 3376 4454
spec 25905 2306 25906
spec 25888 3052 25907
spec 25860 2315 25908
spec 25825 603 25909
spec 25783 551 25910
spec 25736 118 25911
spec 25693 466 25912
mp 4924 25913 4454
mp 4846 25914 4454
= 3994 1
= 118 22219
imp 25916 25917
= 3558 1
* 3052 603
= 118 25920
imp 25919 25921
imp 25916 95
imp 25919 95
imp 25924 25633
imp 25923 25925
imp 25924 25636
imp 25923 25927
imp 25924 25639
imp 25923 25929
imp 25924 25642
imp 25923 25931
imp 25932 95
imp 25930 25933
imp 25934 95
imp 25935 95
imp 25928 25936
imp 25937 95
imp 25938 95
imp 25926 25939
imp 25940 95
imp 25941 95
imp 25922 25942
imp 25943 95
imp 25944 95
imp 25918 25945
imp 25946 95
= 551 3558
imp 2356 25948
= 20406 3994
imp 25950 95
all 25951
imp 25952 95
imp 25953 95
imp 20405 25954
imp 25955 95
imp 2362 25956
imp 25957 95
imp 25949 25958
imp 25959 95
= 603 3994
imp 2356 25961
= 20524 19455
imp 25963 95
all 25964
imp 25965 95
imp 25966 95
imp 20523 25967
imp 25968 95
imp 2362 25969
imp 25970 95
imp 25962 25971
imp 25972 95
= 1026 19455
imp 2356 25974
= 20652 3444
imp 25976 95
all 25977
imp 25978 95
imp 25979 95
imp 20651 25980
imp 25981 95
imp 2362 25982
imp 25983 95
imp 25975 25984
imp 25985 95
= 19455 1
= 0 6782
imp 25987 25988
* 2306 1026
= 0 25990
imp 25916 25991
imp 25987 95
imp 25923 25674
imp 25993 25994
imp 25923 25676
imp 25993 25996
imp 25923 25678
imp 25993 25998
imp 25923 25680
imp 25993 26000
imp 26001 95
imp 25999 26002
imp 26003 95
imp 26004 95
imp 25997 26005
imp 26006 95
imp 26007 95
imp 25995 26008
imp 26009 95
imp 26010 95
imp 25992 26011
imp 26012 95
imp 26013 95
imp 25989 26014
imp 26015 95
imp 26016 25689
imp 25973 26017
imp 25986 26018
imp 5888 26019
= 1447 3444
imp 2356 26021
= 7819 3431
imp 26023 95
all 26024
imp 26025 95
imp 26026 95
imp 7818 26027
imp 26028 95
imp 2362 26029
imp 26030 95
imp 26022 26031
imp 26032 95
= 8 19455
imp 2356 26034
= 2765 3444
imp 26036 95
all 26037
imp 26038 95
imp 26039 95
imp 2764 26040
imp 26041 95
imp 2362 26042
imp 26043 95
imp 26035 26044
imp 26045 95
= 3444 1
imp 26047 3374
= 0 5692
imp 25987 26049
imp 26047 95
imp 3479 3382
imp 25993 26052
imp 26051 26053
imp 3479 3387
imp 25993 26055
imp 26051 26056
imp 4738 3392
imp 25993 26058
imp 26051 26059
imp 4738 3396
imp 25993 26061
imp 26051 26062
imp 26063 95
imp 26060 26064
imp 26065 95
imp 26066 95
imp 26057 26067
imp 26068 95
imp 26069 95
imp 26054 26070
imp 26071 95
imp 26072 95
imp 26050 26073
imp 26074 95
imp 26075 95
imp 26048 26076
imp 26077 95
imp 26061 95
imp 26058 26079
imp 26080 95
imp 26081 95
imp 26055 26082
imp 26083 95
imp 26084 95
imp 26052 26085
imp 26086 95
imp 26078 26087
imp 26046 26088
imp 26033 26089
imp 5996 26090
all 26091
= 20 3431
imp 2356 26093
= 2748 3888
imp 26095 95
all 26096
imp 26097 95
imp 26098 95
imp 2747 26099
imp 26100 95
imp 2362 26101
imp 26102 95
imp 26094 26103
imp 26104 95
= 8 3444
imp 2356 26106
= 2765 3431
imp 26108 95
all 26109
imp 26110 95
imp 26111 95
imp 2764 26112
imp 26113 95
imp 2362 26114
imp 26115 95
imp 26107 26116
imp 26117 95
= 3431 1
imp 26119 3834
imp 26047 3837
imp 26119 95
imp 26051 3842
imp 26122 26123
imp 26051 3846
imp 26122 26125
imp 26051 3850
imp 26122 26127
imp 26051 3854
imp 26122 26129
imp 26130 95
imp 26128 26131
imp 26132 95
imp 26133 95
imp 26126 26134
imp 26135 95
imp 26136 95
imp 26124 26137
imp 26138 95
imp 26139 95
imp 26121 26140
imp 26141 95
imp 26142 95
imp 26120 26143
imp 26144 95
imp 3854 95
imp 3850 26146
imp 26147 95
imp 26148 95
imp 3846 26149
imp 26150 95
imp 26151 95
imp 3842 26152
imp 26153 95
imp 26145 26154
imp 26118 26155
imp 26105 26156
imp 6105 26157
all 26158
all 26159
= 20 3888
imp 2356 26161
= 2748 18461
imp 26163 95
all 26164
imp 26165 95
imp 26166 95
imp 2747 26167
imp 26168 95
imp 2362 26169
imp 26170 95
imp 26162 26171
imp 26172 95
= 3888 1
imp 26174 18411
imp 1445 18414
imp 26174 95
imp 2784 18418
imp 26177 26178
imp 2784 18422
imp 26177 26180
imp 2784 18425
imp 26177 26182
imp 2784 18428
imp 26177 26184
imp 26185 95
imp 26183 26186
imp 26187 95
imp 26188 95
imp 26181 26189
imp 26190 95
imp 26191 95
imp 26179 26192
imp 26193 95
imp 26194 95
imp 26176 26195
imp 26196 95
imp 26197 95
imp 26175 26198
imp 26199 95
imp 18428 95
imp 18425 26201
imp 26202 95
imp 26203 95
imp 18422 26204
imp 26205 95
imp 26206 95
imp 18418 26207
imp 26208 95
imp 26200 26209
imp 2776 26210
imp 26173 26211
imp 6240 26212
all 26213
all 26214
all 26215
imp 2122 18577
imp 1445 18580
imp 2784 18584
imp 2783 26219
imp 2784 18588
imp 2783 26221
imp 2784 18591
imp 2783 26223
imp 2784 18594
imp 2783 26225
imp 26226 95
imp 26224 26227
imp 26228 95
imp 26229 95
imp 26222 26230
imp 26231 95
imp 26232 95
imp 26220 26233
imp 26234 95
imp 26235 95
imp 26218 26236
imp 26237 95
imp 26238 95
imp 26217 26239
imp 26240 95
imp 18594 95
imp 18591 26242
imp 26243 95
imp 26244 95
imp 18588 26245
imp 26246 95
imp 26247 95
imp 18584 26248
imp 26249 95
imp 26241 26250
imp 2776 26251
imp 2759 26252
imp 6373 26253
all 26254
all 26255
all 26256
all 26257
= 5743 1
imp 2122 18739
imp 1445 18742
imp 2784 18746
imp 2783 26262
imp 2784 18750
imp 2783 26264
imp 2784 18753
imp 2783 26266
imp 26267 2805
imp 26268 95
imp 26269 95
imp 26265 26270
imp 26271 95
imp 26272 95
imp 26263 26273
imp 26274 95
imp 26275 95
imp 26261 26276
imp 26277 95
imp 26278 95
imp 26260 26279
imp 26280 95
imp 18753 2820
imp 26282 95
imp 26283 95
imp 18750 26284
imp 26285 95
imp 26286 95
imp 18746 26287
imp 26288 95
imp 26281 26289
imp 2776 26290
imp 2759 26291
imp 26259 26292
all 26293
all 26294
all 26295
all 26296
all 26297
= 5679 1
imp 2122 18897
imp 2784 18904
imp 2783 26301
imp 2784 18908
imp 2783 26303
imp 26304 2808
imp 26305 95
imp 26306 95
imp 26302 26307
imp 26308 95
imp 26309 95
imp 2782 26310
imp 26311 95
imp 26312 95
imp 26300 26313
imp 26314 95
imp 18908 2823
imp 26316 95
imp 26317 95
imp 18904 26318
imp 26319 95
imp 26315 26320
imp 2776 26321
imp 2759 26322
imp 26299 26323
all 26324
all 26325
all 26326
all 26327
all 26328
all 26329
= 5694 1
imp 2784 19023
imp 2783 26332
imp 26333 2811
imp 26334 95
imp 26335 95
imp 2782 26336
imp 26337 95
imp 26338 95
imp 2779 26339
imp 26340 95
imp 19023 2826
imp 26342 95
imp 26341 26343
imp 2776 26344
imp 2759 26345
imp 26331 26346
all 26347
all 26348
all 26349
all 26350
all 26351
all 26352
all 26353
spec 2840 3376 4454
spec 26354 2306 26355
spec 26330 3052 26356
spec 26298 2315 26357
spec 26258 3994 26358
spec 26216 3558 26359
spec 26160 603 26360
spec 26092 551 26361
spec 26020 118 26362
mp 5781 26363 4454
= 3994 3994
imp 26365 95
imp 20523 26366
imp 26367 95
+ 14245 0
= 26369 19455
imp 26370 95
imp 2420 26371
imp 26372 95
= 0 19455
imp 2356 26374
= 2421 3444
imp 26376 95
all 26377
imp 26378 95
imp 26379 95
imp 2420 26380
imp 26381 95
imp 2362 26382
imp 26383 95
imp 26375 26384
imp 26385 95
imp 26373 26386
= 4386 3444
imp 26388 95
imp 2420 26389
imp 26390 95
= 0 3444
imp 2356 26392
= 2421 3431
imp 26394 95
all 26395
imp 26396 95
imp 26397 95
imp 2420 26398
imp 26399 95
imp 2362 26400
imp 26401 95
imp 26393 26402
imp 26403 95
imp 26391 26404
all 26405
= 226 3431
imp 26407 95
imp 225 26408
imp 26409 95
= 0 3431
imp 231 26411
= 1247 3888
imp 26413 95
all 26414
imp 26415 95
imp 26416 95
imp 225 26417
imp 26418 95
imp 238 26419
imp 26420 95
imp 26412 26421
imp 26422 95
imp 26410 26423
all 26424
all 26425
spec 1262 3994 4454
spec 26426 445 26427
spec 26406 2067 26428
spec 26387 603 26429
= 5000 8
imp 26431 95
all 26432
imp 26433 95
= 9007 9
imp 26435 95
all 26436
imp 26437 95
imp 26434 26438
spec 181 603 4454
spec 26439 57 26440
mp 4924 26441 4454
mp 20523 4454 26442
refl 3994
law 26444
mp 26365 26443 26445
intro 26446
mp 26368 26430 26447
mp 25973 26364 26448
= 3558 3558
imp 26450 95
imp 20405 26451
imp 26452 95
+ 3993 0
= 26454 3994
imp 26455 95
imp 2420 26456
imp 26457 95
= 0 3994
imp 2356 26459
= 2421 19455
imp 26461 95
all 26462
imp 26463 95
imp 26464 95
imp 2420 26465
imp 26466 95
imp 2362 26467
imp 26468 95
imp 26460 26469
imp 26470 95
imp 26458 26471
= 4386 19455
imp 26473 95
imp 2420 26474
imp 26475 95
imp 26476 26386
all 26477
= 226 3444
imp 26479 95
imp 225 26480
imp 26481 95
imp 231 26392
= 1247 3431
imp 26484 95
all 26485
imp 26486 95
imp 26487 95
imp 225 26488
imp 26489 95
imp 238 26490
imp 26491 95
imp 26483 26492
imp 26493 95
imp 26482 26494
all 26495
all 26496
spec 1262 3558 4454
spec 26497 445 26498
spec 26478 2145 26499
spec 26472 551 26500
= 4920 8
imp 26502 95
all 26503
imp 26504 95
= 2939 9
imp 26506 95
all 26507
imp 26508 95
imp 26505 26509
spec 181 551 4454
spec 26510 57 26511
mp 4846 26512 4454
mp 20405 4454 26513
refl 3558
law 26515
mp 26450 26514 26516
intro 26517
mp 26453 26501 26518
mp 25960 26449 26519
= 118 1026
imp 2356 26521
= 2368 1447
imp 26523 95
all 26524
imp 26525 95
imp 26526 95
imp 2366 26527
imp 26528 95
imp 2362 26529
imp 26530 95
imp 26522 26531
imp 26532 95
imp 3293 4648
* 57 1447
+ 26535 0
= 26536 1447
imp 26537 95
imp 3302 26538
imp 26539 95
imp 26540 95
all 26541
imp 26542 95
imp 3298 26543
imp 26544 95
imp 26534 26545
imp 26546 95
imp 3293 25919
* 57 3994
+ 26549 0
= 26550 3994
imp 26551 95
imp 3302 26552
imp 26553 95
imp 26554 95
all 26555
imp 26556 95
imp 3298 26557
imp 26558 95
imp 26548 26559
imp 26560 95
imp 3293 25916
* 57 19455
+ 26563 0
= 26564 19455
imp 26565 95
imp 3302 26566
imp 26567 95
imp 26568 95
all 26569
imp 26570 95
imp 3298 26571
imp 26572 95
imp 26562 26573
imp 26574 95
imp 3497 1208
imp 26576 95
imp 26577 95
imp 461 26578
imp 26579 95
imp 26580 95
all 26581
imp 26582 95
imp 26583 95
all 26584
imp 26585 95
imp 3293 25987
* 57 3444
+ 26588 0
= 26589 3444
imp 26590 95
imp 3302 26591
imp 26592 95
imp 26593 95
all 26594
imp 26595 95
imp 3298 26596
imp 26597 95
imp 26587 26598
imp 26599 95
imp 3293 3479
* 57 2145
+ 26602 0
= 26603 2145
imp 26604 95
imp 3302 26605
imp 26606 95
imp 26607 95
all 26608
imp 26609 95
imp 3298 26610
imp 26611 95
imp 26601 26612
imp 26613 95
imp 2356 3204
= 2421 2145
imp 26616 95
all 26617
imp 26618 95
imp 26619 95
imp 2420 26620
imp 26621 95
imp 2362 26622
imp 26623 95
imp 26615 26624
imp 26625 95
imp 26626 26016
imp 25973 26627
imp 25986 26628
imp 26614 26629
imp 26575 26630
imp 26600 26631
imp 26586 26632
imp 3293 26047
* 57 3431
+ 26635 0
= 26636 3431
imp 26637 95
imp 3302 26638
imp 26639 95
imp 26640 95
all 26641
imp 26642 95
imp 3298 26643
imp 26644 95
imp 26634 26645
imp 26646 95
imp 3293 5359
* 57 2067
+ 26649 0
= 26650 2067
imp 26651 95
imp 3302 26652
imp 26653 95
imp 26654 95
all 26655
imp 26656 95
imp 3298 26657
imp 26658 95
imp 26648 26659
imp 26660 95
imp 2356 3199
= 2421 2067
imp 26663 95
all 26664
imp 26665 95
imp 26666 95
imp 2420 26667
imp 26668 95
imp 2362 26669
imp 26670 95
imp 26662 26671
imp 26672 95
imp 26673 26078
imp 26046 26674
imp 26033 26675
imp 26661 26676
imp 26600 26677
imp 26647 26678
imp 26586 26679
all 26680
imp 3293 26119
* 57 3888
+ 26683 0
= 26684 3888
imp 26685 95
imp 3302 26686
imp 26687 95
imp 26688 95
all 26689
imp 26690 95
imp 3298 26691
imp 26692 95
imp 26682 26693
imp 26694 95
imp 3293 5432
* 57 2315
+ 26697 0
= 26698 2315
imp 26699 95
imp 3302 26700
imp 26701 95
imp 26702 95
all 26703
imp 26704 95
imp 3298 26705
imp 26706 95
imp 26696 26707
imp 26708 95
imp 7870 26145
imp 26118 26710
imp 26105 26711
imp 26709 26712
imp 26647 26713
imp 26695 26714
imp 26586 26715
all 26716
all 26717
imp 3293 26174
* 57 18461
+ 26720 0
= 26721 18461
imp 26722 95
imp 3302 26723
imp 26724 95
imp 26725 95
all 26726
imp 26727 95
imp 3298 26728
imp 26729 95
imp 26719 26730
imp 26731 95
imp 3293 1445
+ 5229 0
= 26734 3052
imp 26735 95
imp 3302 26736
imp 26737 95
imp 26738 95
all 26739
imp 26740 95
imp 3298 26741
imp 26742 95
imp 26733 26743
imp 26744 95
= 8 3431
imp 2356 26746
= 2765 3888
imp 26748 95
all 26749
imp 26750 95
imp 26751 95
imp 2764 26752
imp 26753 95
imp 2362 26754
imp 26755 95
imp 26747 26756
imp 26757 95
imp 26119 18414
imp 26122 18418
imp 26177 26760
imp 26122 18422
imp 26177 26762
imp 26122 18425
imp 26177 26764
imp 26122 18428
imp 26177 26766
imp 26767 95
imp 26765 26768
imp 26769 95
imp 26770 95
imp 26763 26771
imp 26772 95
imp 26773 95
imp 26761 26774
imp 26775 95
imp 26776 95
imp 26759 26777
imp 26778 95
imp 26779 95
imp 26175 26780
imp 26781 95
imp 3051 26782
imp 26758 26783
imp 26173 26784
imp 26745 26785
imp 26695 26786
imp 26732 26787
imp 26586 26788
all 26789
all 26790
all 26791
= 18461 1
imp 3293 26793
* 57 19483
+ 26795 0
= 26796 19483
imp 26797 95
imp 3302 26798
imp 26799 95
imp 26800 95
all 26801
imp 26802 95
imp 3298 26803
imp 26804 95
imp 26794 26805
imp 26806 95
imp 3293 2122
+ 5279 0
= 26809 18461
imp 26810 95
imp 3302 26811
imp 26812 95
imp 26813 95
all 26814
imp 26815 95
imp 3298 26816
imp 26817 95
imp 26808 26818
imp 26819 95
= 26734 2306
imp 26821 95
imp 3302 26822
imp 26823 95
imp 26824 95
all 26825
imp 26826 95
imp 3298 26827
imp 26828 95
imp 26733 26829
imp 26830 95
= 20 18461
imp 2356 26832
= 2748 19483
imp 26834 95
all 26835
imp 26836 95
imp 26837 95
imp 2747 26838
imp 26839 95
imp 2362 26840
imp 26841 95
imp 26833 26842
imp 26843 95
imp 26793 18577
imp 26793 95
imp 26846 18585
imp 26846 18589
imp 26846 18592
imp 26846 18595
imp 26850 95
imp 26849 26851
imp 26852 95
imp 26853 95
imp 26848 26854
imp 26855 95
imp 26856 95
imp 26847 26857
imp 26858 95
imp 26859 95
imp 18581 26860
imp 26861 95
imp 26862 95
imp 26845 26863
imp 26864 95
imp 3051 26865
imp 3039 26866
imp 26844 26867
imp 26831 26868
imp 26820 26869
imp 26807 26870
imp 26586 26871
all 26872
all 26873
all 26874
all 26875
imp 3293 2121
+ 5361 0
= 26878 19546
imp 26879 95
imp 3302 26880
imp 26881 95
imp 26882 95
all 26883
imp 26884 95
imp 3298 26885
imp 26886 95
imp 26877 26887
imp 26888 95
= 26809 19483
imp 26890 95
imp 3302 26891
imp 26892 95
imp 26893 95
all 26894
imp 26895 95
imp 3298 26896
imp 26897 95
imp 26808 26898
imp 26899 95
= 26734 3376
imp 26901 95
imp 3302 26902
imp 26903 95
imp 26904 95
all 26905
imp 26906 95
imp 3298 26907
imp 26908 95
imp 26733 26909
imp 26910 95
imp 26911 18776
imp 26900 26912
imp 26889 26913
imp 26586 26914
all 26915
all 26916
all 26917
all 26918
all 26919
= 2939 448
imp 26921 95
all 26922
imp 26923 95
+ 453 1026
= 20 26925
imp 26926 95
all 26927
imp 26928 95
imp 26929 95
imp 26924 26930
imp 26931 95
imp 26932 95
imp 3497 26933
imp 26934 95
imp 26935 95
imp 461 26936
imp 26937 95
imp 26938 95
all 26939
imp 26940 95
imp 26941 95
all 26942
imp 26943 95
= 2974 20506
imp 26945 95
imp 2972 26946
imp 26947 95
imp 26948 95
all 26949
imp 26950 95
imp 2968 26951
imp 26952 95
imp 2964 26953
imp 26954 95
= 2988 19546
imp 26956 95
imp 2972 26957
imp 26958 95
imp 26959 95
all 26960
imp 26961 95
imp 2968 26962
imp 26963 95
imp 2986 26964
imp 26965 95
imp 26966 19668
imp 26955 26967
imp 26944 26968
all 26969
all 26970
all 26971
all 26972
all 26973
all 26974
= 2974 20634
imp 26976 95
imp 2972 26977
imp 26978 95
imp 26979 95
all 26980
imp 26981 95
imp 2968 26982
imp 26983 95
imp 2964 26984
imp 26985 95
= 2988 20506
imp 26987 95
imp 2972 26988
imp 26989 95
imp 26990 95
all 26991
imp 26992 95
imp 2968 26993
imp 26994 95
imp 2986 26995
imp 26996 95
imp 19632 19053
imp 26997 26998
imp 26986 26999
imp 2963 27000
all 27001
all 27002
all 27003
all 27004
all 27005
all 27006
all 27007
spec 27008 1 4454
spec 26975 57 27009
spec 26920 3994 27010
spec 26876 3558 27011
spec 26792 1026 27012
spec 26718 603 27013
spec 26681 551 27014
spec 26633 118 27015
spec 1219 445 4454
mp 26586 27016 27017
+ 26549 1
= 27019 3994
imp 27020 95
imp 3298 27021
imp 27022 95
imp 26568 26600
= 3303 3444
imp 27025 95
imp 3302 27026
imp 27027 95
= 25553 3431
imp 27029 95
imp 3302 27030
imp 27031 95
imp 27032 95
all 27033
imp 27034 95
imp 3298 27035
imp 27036 95
imp 25552 27037
imp 27038 95
imp 27028 27039
all 27040
= 244 3888
imp 27042 95
imp 242 27043
imp 27044 95
imp 27045 95
all 27046
imp 27047 95
imp 238 27048
imp 27049 95
imp 233 27050
imp 27051 95
imp 26410 27052
all 27053
all 27054
spec 259 3994 4454
spec 27055 57 27056
spec 27041 3994 27057
spec 27024 1 27058
mp 3298 4454 14757
+ 26563 1
= 27061 0
+ 2067 2067
+ 603 27063
= 19455 0
+ 27063 603
+ 2315 2315
+ 27067 1026
= 27068 0
+ 603 2067
+ 2067 27070
+ 2315 4920
+ 2315 0
+ 1026 27073
= 27072 27074
+ 3052 11
+ 3052 0
+ 8 27077
= 27076 27078
all 27079
spec 37 2067 4454
spec 27080 603 27081
spec 27075 2067 27082
+ 2067 603
+ 2067 27084
+ 2315 2316
= 27086 27073
+ 0 2315
= 27073 27088
spec 18 2067 4454
spec 27089 603 27090
refl 27085
law 27092
subst 27087 27084 27070 27091 27093
+ 27067 0
+ 2315 27073
= 27095 27096
+ 3052 8
+ 27098 0
= 27099 27076
all 27100
spec 26 2067 4454
spec 27101 2067 27102
spec 27097 603 27103
subst 27069 27085 27071 27094 27104
subst 27069 27071 27064 27083 27105
+ 0 1026
= 19455 27107
= 14245 0
* 13171 2067
* 13171 2315
= 27111 0
+ 26649 26649
+ 26697 26697
= 27114 0
+ 2067 26649
+ 2315 26697
= 27117 27073
spec 62 2067 4454
refl 27116
law 27120
subst 27118 26649 2067 27119 27121
+ 0 26697
= 27114 27123
refl 27113
law 27125
subst 27124 26649 2067 27119 27126
subst 27115 27116 27063 27122 27127
spec 14057 2067 14063
subst 27112 27113 27063 27128 27129
* 0 2315
= 14245 27131
refl 3993
law 27133
subst 27132 445 13171 14074 27134
subst 27109 27110 27063 27130 27135
subst 27108 3993 27063 27136 26445
subst 27065 27066 27064 27106 27137
subst 26374 3994 27064 27138 26445
+ 27064 1
add0 27064
law 27141
= 27061 2
= 26563 0
* 57 27064
+ 1026 27067
* 57 27146
= 27147 0
* 57 603
* 57 27063
+ 27149 27150
* 57 1026
* 57 27067
+ 27152 27153
= 27154 0
+ 603 27150
+ 1026 27153
= 27157 4920
= 27153 0
* 57 27073
+ 26697 61
= 27160 27161
spec 15738 2067 15739
spec 27162 2067 27163
subst 27159 27113 27063 27128 27164
refl 27156
law 27166
subst 27158 27150 27063 27165 27167
+ 0 27153
= 27154 27169
spec 62 603 4454
refl 27151
law 27172
subst 27170 27149 603 27171 27173
subst 27155 27156 27064 27168 27174
* 57 4920
+ 27152 61
= 27176 27177
spec 15738 603 15739
spec 27178 27063 27179
subst 27148 27151 27064 27175 27180
= 26563 61
refl 26549
law 27183
subst 27182 3994 27064 27138 27184
subst 27144 27145 27064 27181 27185
refl 27019
law 27187
subst 27143 26549 27064 27186 27188
subst 27062 27140 27064 27142 27189
subst 27062 27064 3994 27139 27190
mp 27020 27060 27191
intro 27192
mp 27023 27059 27193
mp 26575 27018 27194
* 57 3558
+ 27196 1
= 27197 3558
imp 27198 95
imp 3298 27199
imp 27200 95
imp 26554 26575
= 3303 19455
imp 27203 95
imp 3302 27204
imp 27205 95
= 25553 3444
imp 27207 95
imp 3302 27208
imp 27209 95
imp 27210 95
all 27211
imp 27212 95
imp 3298 27213
imp 27214 95
imp 25552 27215
imp 27216 95
imp 27206 27217
all 27218
= 244 3431
imp 27220 95
imp 242 27221
imp 27222 95
imp 27223 95
all 27224
imp 27225 95
imp 238 27226
imp 27227 95
imp 233 27228
imp 27229 95
imp 26482 27230
all 27231
all 27232
spec 259 3558 4454
spec 27233 57 27234
spec 27219 3558 27235
spec 27202 1 27236
= 27019 0
+ 2145 2145
+ 551 27239
= 3994 0
+ 27239 551
= 27066 0
+ 551 2145
+ 2145 27244
+ 2067 4842
+ 603 25737
= 27246 27247
+ 2315 11
+ 8 27073
= 27249 27250
all 27251
spec 37 2145 4454
spec 27252 551 27253
spec 27248 2145 27254
+ 2145 551
+ 2145 27256
= 27085 25737
+ 0 2067
= 25737 27259
spec 18 2145 4454
spec 27260 551 27261
refl 27257
law 27263
subst 27258 27256 27244 27262 27264
+ 27063 0
+ 2067 25737
= 27266 27267
+ 2315 8
+ 27269 0
= 27270 27249
all 27271
spec 26 2145 4454
spec 27272 2145 27273
spec 27268 551 27274
subst 27243 27257 27245 27265 27275
subst 27243 27245 27240 27255 27276
+ 0 603
= 3994 27278
= 3993 0
* 13171 2145
= 27110 0
+ 26602 26602
= 27113 0
+ 2145 26602
= 27116 25737
spec 62 2145 4454
refl 27285
law 27288
subst 27286 26602 2145 27287 27289
+ 0 26649
= 27113 27291
refl 27283
law 27293
subst 27292 26602 2145 27287 27294
subst 27284 27285 27239 27290 27295
spec 14057 2145 14063
subst 27282 27283 27239 27296 27297
* 0 2067
= 3993 27299
refl 3557
law 27301
subst 27300 445 13171 14074 27302
subst 27280 27281 27239 27298 27303
subst 27279 3557 27239 27304 26516
subst 27241 27242 27240 27277 27305
subst 26459 3558 27240 27306 26516
+ 27240 1
add0 27240
law 27309
= 27019 2
= 26549 0
* 57 27240
= 27145 0
* 57 27239
+ 22900 27315
= 27151 0
+ 551 27315
= 27156 4842
= 27150 0
* 57 25737
+ 26649 61
= 27321 27322
spec 15738 2145 15739
spec 27323 2145 27324
subst 27320 27283 27239 27296 27325
refl 27318
law 27327
subst 27319 27315 27239 27326 27328
+ 0 27150
= 27151 27330
spec 62 551 4454
refl 27316
law 27333
subst 27331 22900 551 27332 27334
subst 27317 27318 27240 27329 27335
* 57 4842
+ 27149 61
= 27337 27338
spec 15738 551 15739
spec 27339 27239 27340
subst 27314 27316 27240 27336 27341
= 26549 61
refl 27196
law 27344
subst 27343 3558 27240 27306 27345
subst 27312 27313 27240 27342 27346
refl 27197
law 27348
subst 27311 27196 27240 27347 27349
subst 27238 27308 27240 27310 27350
subst 27238 27240 3558 27307 27351
mp 27198 27060 27352
intro 27353
mp 27201 27237 27354
mp 26561 27195 27355
+ 27152 1
= 27357 1026
imp 27358 95
imp 3298 27359
imp 27360 95
imp 26540 26614
= 3303 2145
imp 27363 95
imp 3302 27364
imp 27365 95
= 25553 2067
imp 27367 95
imp 3302 27368
imp 27369 95
imp 27370 95
all 27371
imp 27372 95
imp 3298 27373
imp 27374 95
imp 25552 27375
imp 27376 95
imp 27366 27377
all 27378
= 226 2067
imp 27380 95
imp 225 27381
imp 27382 95
= 244 2315
imp 27384 95
imp 242 27385
imp 27386 95
imp 27387 95
all 27388
imp 27389 95
imp 238 27390
imp 27391 95
imp 233 27392
imp 27393 95
imp 27383 27394
all 27395
all 27396
spec 259 1026 4454
spec 27397 57 27398
spec 27379 1026 27399
spec 27362 1 27400
+ 26535 1
= 27402 0
+ 1026 1
add0 1026
law 27405
= 27402 2
spec 62 1026 4454
refl 27357
law 27409
subst 27407 27152 1026 27408 27410
subst 27403 27404 1026 27406 27411
mp 27358 27060 27412
intro 27413
mp 27361 27401 27414
mp 26547 27356 27415
mp 25973 27416 26448
mp 25960 27417 26519
= 26809 1447
imp 27419 95
imp 3302 27420
imp 27421 95
imp 27422 95
all 27423
imp 27424 95
imp 3298 27425
imp 27426 95
imp 26808 27427
imp 27428 95
imp 27366 95
all 27430
imp 27431 95
imp 3298 27432
imp 27433 95
imp 3294 27434
imp 27435 95
imp 27436 3204
spec 3316 1026 4454
spec 27437 133 27438
= 23222 2145
imp 27440 95
imp 270 27441
imp 27442 95
imp 27443 95
all 27444
imp 27445 95
imp 264 27446
imp 27447 95
imp 23221 27448
imp 27449 95
spec 25601 276 25602
mp 3521 27451 4454
subst 27450 276 57 27452 4454
mp 27429 27439 27453
subst 23862 133 1026 27454 4454
mp 26533 27418 27455
mp 25947 26520 27456
mp 25651 25915 27457
mp 25630 27458 4454
subst 10965 466 0 25609 27459
intro 27460
intro 27461
intro 27462
intro 27463
intro 27464
intro 27465
gen 27466
gen 27467
gen 27468
gen 27469
gen 27470
gen 27471
intro 27472
intro 27473
intro 27474
intro 27475
intro 27476
intro 27477
intro 27478
gen 27479
gen 27480
gen 27481
gen 27482
gen 27483
gen 27484
gen 27485
gen 27486
gen 27487
gen 27488
gen 27489
mp 3598 25489 27490
intro 27491
= 20 3318
imp 2356 27493
= 2748 3322
imp 27495 95
all 27496
imp 27497 95
imp 27498 95
imp 2747 27499
imp 27500 95
imp 2362 27501
imp 27502 95
imp 27494 27503
imp 27504 95
= 8 3322
imp 2356 27506
+ 3663 133
= 2765 27508
imp 27509 95
all 27510
imp 27511 95
imp 27512 95
imp 2764 27513
imp 27514 95
imp 2362 27515
imp 27516 95
imp 27507 27517
imp 27518 95
= 0 3322
imp 2356 27520
= 2421 27508
imp 27522 95
all 27523
imp 27524 95
imp 27525 95
imp 2420 27526
imp 27527 95
imp 2362 27528
imp 27529 95
imp 27521 27530
imp 27531 95
imp 27532 110
imp 27519 27533
= 8 27508
imp 2356 27535
+ 3670 276
= 2765 27537
imp 27538 95
all 27539
imp 27540 95
imp 27541 95
imp 2764 27542
imp 27543 95
imp 2362 27544
imp 27545 95
imp 27536 27546
imp 27547 95
= 0 27508
imp 2356 27549
= 2421 27537
imp 27551 95
all 27552
imp 27553 95
imp 27554 95
imp 2420 27555
imp 27556 95
imp 2362 27557
imp 27558 95
imp 27550 27559
imp 27560 95
imp 27561 110
imp 27548 27562
all 27563
= 8 27537
imp 231 27565
+ 9802 466
= 1285 27567
imp 27568 95
all 27569
imp 27570 95
imp 27571 95
imp 1043 27572
imp 27573 95
imp 238 27574
imp 27575 95
imp 27566 27576
imp 27577 95
= 0 27537
imp 231 27579
= 1247 27567
imp 27581 95
all 27582
imp 27583 95
imp 27584 95
imp 225 27585
imp 27586 95
imp 238 27587
imp 27588 95
imp 27580 27589
imp 27590 95
imp 27591 110
imp 27578 27592
all 27593
all 27594
spec 1301 3318 4454
spec 27595 445 27596
spec 27564 0 27597
spec 27534 20 27598
mp 3333 27599 4454
= 3318 3318
imp 27601 95
imp 2747 27602
imp 27603 95
= 14294 3322
imp 27605 95
imp 2420 27606
imp 27607 95
imp 27608 27532
= 4386 27508
imp 27610 95
imp 2420 27611
imp 27612 95
imp 27613 27561
all 27614
= 226 27537
imp 27616 95
imp 225 27617
imp 27618 95
imp 27619 27591
all 27620
all 27621
spec 1262 3318 4454
spec 27622 445 27623
spec 27615 8 27624
spec 27609 20 27625
imp 940 5195
spec 181 20 4454
spec 27627 57 27628
mp 1314 27629 4454
mp 2747 4454 27630
refl 3318
law 27632
mp 27601 27631 27633
intro 27634
mp 27604 27626 27635
mp 27505 27600 27636
intro 27637
gen 27638
intro 27639
gen 27640
gen 27641
mp 3338 27492 27642
intro 27643
= 25553 20
imp 27645 95
imp 3302 27646
imp 27647 95
imp 27648 95
all 27649
imp 27650 95
imp 3298 27651
imp 27652 95
imp 25552 27653
imp 27654 95
= 25553 118
imp 27656 95
imp 3302 27657
imp 27658 95
imp 27659 95
all 27660
imp 27661 95
imp 3298 27662
imp 27663 95
imp 25552 27664
imp 27665 95
= 3303 118
imp 27667 95
imp 3302 27668
imp 27669 95
imp 27670 95
all 27671
imp 27672 95
imp 3298 27673
imp 27674 95
imp 3294 27675
imp 27676 95
imp 27677 110
imp 27666 27678
= 25553 133
imp 27680 95
imp 3302 27681
imp 27682 95
imp 27683 95
all 27684
imp 27685 95
imp 3298 27686
imp 27687 95
imp 25552 27688
imp 27689 95
= 3303 133
imp 27691 95
imp 3302 27692
imp 27693 95
imp 27694 95
all 27695
imp 27696 95
imp 3298 27697
imp 27698 95
imp 3294 27699
imp 27700 95
imp 27701 110
imp 27690 27702
all 27703
imp 2305 110
imp 2597 27705
all 27706
all 27707
spec 349 8 4454
spec 27708 57 27709
spec 27704 0 27710
spec 27679 8 27711
mp 3314 27712 4454
= 15913 8
imp 27714 95
imp 3298 27715
imp 27716 95
imp 3293 231
+ 5226 0
= 27719 118
imp 27720 95
imp 3302 27721
imp 27722 95
imp 27723 95
all 27724
imp 27725 95
imp 3298 27726
imp 27727 95
imp 27718 27728
imp 27729 95
imp 27648 27730
imp 27670 27690
all 27732
imp 3649 2597
all 27734
all 27735
spec 259 8 4454
spec 27736 57 27737
spec 27733 8 27738
spec 27731 1 27739
mp 27714 27060 16036
intro 27741
mp 27717 27740 27742
mp 27655 27713 27743
intro 27744
gen 27745
gen 27746
mp 3317 27644 27747
intro 27748
mp 3277 4454 4454
intro 27750
intro 27751
mp 3279 4454 27752
intro 27753
dne 27754
mp 3274 4454 4454
intro 27756
intro 27757
mp 3276 27755 27758
intro 27759
dne 27760
mp 3271 4454 4454
intro 27762
intro 27763
mp 3273 27761 27764
intro 27765
dne 27766
mp 2657 27767 4454
mp 2677 27768 4454
subst 2415 0 133 27769 14115
mp 3259 4454 4454
intro 27771
intro 27772
mp 3261 4454 27773
intro 27774
dne 27775
mp 3256 4454 4454
intro 27777
intro 27778
mp 3258 27776 27779
intro 27780
dne 27781
mp 3253 4454 4454
intro 27783
intro 27784
mp 3255 27782 27785
intro 27786
dne 27787
mp 2657 27788 4454
mp 2677 27789 4454
subst 320 133 0 27770 27790
intro 27791
mp 2677 27792 25316
mp 110 4454 27793
intro 27794
mp 3268 4454 4454
intro 27796
intro 27797
mp 3273 27761 27798
intro 27799
dne 27800
mp 2657 27801 4454
mp 231 27802 4454
subst 2415 0 276 27803 14115
mp 3251 4454 4454
intro 27805
intro 27806
mp 3255 27782 27807
intro 27808
dne 27809
mp 2657 27810 4454
mp 231 27811 4454
subst 320 276 0 27804 27812
mp 110 4454 27813
intro 27814
mp 8743 27795 27815
intro 27816
dne 27817
intro 27818
mp 2657 27819 25366
mp 110 4454 27820
intro 27821
mp 3266 4454 4454
intro 27823
intro 27824
mp 3276 27755 27825
intro 27826
dne 27827
mp 1445 27828 4454
mp 2677 27829 4454
subst 2415 0 466 27830 14115
mp 3248 4454 4454
intro 27832
intro 27833
mp 3258 27776 27834
intro 27835
dne 27836
mp 1445 27837 4454
mp 2677 27838 4454
subst 320 466 0 27831 27839
intro 27840
mp 2677 27841 25316
mp 110 4454 27842
intro 27843
mp 3264 4454 4454
intro 27845
intro 27846
mp 3279 4454 27847
intro 27848
dne 27849
mp 1445 27850 4454
mp 231 27851 4454
subst 2415 0 551 27852 14115
mp 3247 4454 4454
intro 27854
intro 27855
mp 3261 4454 27856
intro 27857
dne 27858
mp 1445 27859 4454
mp 231 27860 4454
subst 320 551 0 27853 27861
mp 110 4454 27862
intro 27863
mp 8743 27844 27864
intro 27865
dne 27866
mp 110 4454 27867
intro 27868
mp 2784 27822 27869
intro 27870
dne 27871
intro 27872
intro 27873
intro 27874
intro 27875
gen 27876
gen 27877
gen 27878
gen 27879
gen 27880
gen 27881
gen 27882
gen 27883
mp 3292 27749 27884
intro 27885
= 244 1026
imp 27887 95
imp 242 27888
imp 27889 95
imp 27890 95
all 27891
imp 27892 95
imp 238 27893
imp 27894 95
imp 233 27895
imp 27896 95
imp 27897 2434
imp 2494 27898
imp 2379 27899
imp 8968 27900
imp 2470 27901
all 27902
all 27903
all 27904
all 27905
all 27906
all 27907
all 27908
spec 2641 0 4454
spec 2640 8 27910
= 4564 1
imp 27912 95
imp 2972 27913
imp 27914 95
imp 27915 95
all 27916
imp 27917 95
imp 2968 27918
imp 27919 95
imp 4563 27920
imp 27921 95
imp 27922 95
all 27923
imp 1872 95
all 27925
imp 27926 95
spec 1243 1 4454
spec 27927 276 27928
* 2067 20
= 650 118
subst 3069 2067 57 4454 23070
subst 27931 57 2067 27932 11045
= 276 27930
imp 232 27934
= 276 3052
imp 197 27936
imp 231 27937
imp 2542 27938
imp 2784 27939
= 276 2315
imp 514 27941
imp 231 27942
imp 2542 27943
imp 2784 27944
= 276 2067
imp 197 27946
imp 2677 27947
imp 2542 27948
imp 2784 27949
= 276 2145
imp 514 27951
imp 2677 27952
imp 2542 27953
imp 2784 27954
imp 27955 95
imp 27950 27956
imp 27957 95
imp 27958 95
imp 27945 27959
imp 27960 95
imp 27961 95
imp 27940 27962
imp 27963 95
imp 27964 95
imp 27935 27965
* 2315 0
= 276 27967
imp 1445 27968
imp 27966 95
imp 27970 95
imp 27969 27971
= 276 466
imp 2356 27973
= 5265 551
imp 27975 95
all 27976
imp 27977 95
imp 27978 95
imp 5264 27979
imp 27980 95
imp 2362 27981
imp 27982 95
imp 27974 27983
imp 27984 95
= 23900 1
imp 27986 95
imp 4604 27987
imp 27988 95
imp 27989 95
all 27990
imp 27991 95
imp 4600 27992
imp 27993 95
imp 23899 27994
imp 27995 95
* 603 133
+ 27997 0
= 27998 2145
imp 27999 95
imp 4604 28000
imp 28001 95
imp 28002 95
all 28003
imp 28004 95
imp 4600 28005
imp 28006 95
imp 4925 28007
imp 28008 95
imp 2741 2122
* 1026 276
+ 28011 0
= 28012 2067
imp 28013 95
imp 4630 28014
imp 28015 95
imp 28016 95
all 28017
imp 28018 95
imp 4626 28019
imp 28020 95
imp 28010 28021
imp 28022 95
imp 2741 231
* 1026 118
+ 28025 0
= 28026 1
imp 28027 95
imp 4630 28028
imp 28029 95
imp 28030 95
all 28031
imp 28032 95
imp 4626 28033
imp 28034 95
imp 28024 28035
imp 28036 95
= 23350 2145
imp 28038 95
imp 4630 28039
imp 28040 95
imp 28041 95
all 28042
imp 28043 95
imp 4626 28044
imp 28045 95
imp 23348 28046
imp 28047 95
imp 2122 3054
* 2315 118
= 0 28050
imp 231 28051
imp 1445 3060
imp 8743 28053
imp 2783 28054
imp 1445 3065
imp 8743 28056
imp 2783 28057
imp 2657 3070
imp 8743 28059
imp 2783 28060
imp 2657 3075
imp 8743 28062
imp 2783 28063
imp 28064 95
imp 28061 28065
imp 28066 95
imp 28067 95
imp 28058 28068
imp 28069 95
imp 28070 95
imp 28055 28071
imp 28072 95
imp 28073 95
imp 28052 28074
imp 28075 95
imp 28076 95
imp 28049 28077
imp 28078 95
imp 5844 28079
imp 8741 28080
imp 2379 28081
imp 28048 28082
imp 28037 28083
imp 28023 28084
imp 9103 28085
imp 4648 2121
* 1447 466
+ 28088 0
= 28089 2315
imp 28090 95
imp 4657 28091
imp 28092 95
imp 28093 95
all 28094
imp 28095 95
imp 4653 28096
imp 28097 95
imp 28087 28098
imp 28099 95
= 9242 1
imp 28101 95
imp 4657 28102
imp 28103 95
imp 28104 95
all 28105
imp 28106 95
imp 4653 28107
imp 28108 95
imp 9240 28109
imp 28110 95
= 20420 2067
imp 28112 95
imp 4657 28113
imp 28114 95
imp 28115 95
all 28116
imp 28117 95
imp 4653 28118
imp 28119 95
imp 20418 28120
imp 28121 95
= 133 276
imp 2356 28123
= 5125 466
imp 28125 95
all 28126
imp 28127 95
imp 28128 95
imp 5113 28129
imp 28130 95
imp 2362 28131
imp 28132 95
imp 28124 28133
imp 28134 95
* 2306 8
= 0 28136
imp 2121 28137
* 3052 133
= 0 28139
imp 1445 28140
imp 2122 3392
imp 2784 28142
imp 2849 28143
imp 2122 3396
imp 2784 28145
imp 2849 28146
imp 2676 18826
imp 2784 28148
imp 2849 28149
imp 2676 18828
imp 2784 28151
imp 2849 28152
imp 28153 95
imp 28150 28154
imp 28155 95
imp 28156 95
imp 28147 28157
imp 28158 95
imp 28159 95
imp 28144 28160
imp 28161 95
imp 28162 95
imp 28141 28163
imp 28164 95
imp 28165 95
imp 28138 28166
imp 28167 95
imp 5951 28168
imp 2776 28169
imp 28135 28170
imp 28122 28171
imp 28111 28172
imp 28100 28173
imp 9211 28174
all 28175
imp 3479 2653
* 2145 551
+ 28178 0
= 28179 3052
imp 28180 95
imp 4683 28181
imp 28182 95
imp 28183 95
all 28184
imp 28185 95
imp 4679 28186
imp 28187 95
imp 28177 28188
imp 28189 95
= 9349 1
imp 28191 95
imp 4683 28192
imp 28193 95
imp 28194 95
all 28195
imp 28196 95
imp 4679 28197
imp 28198 95
imp 9347 28199
imp 28200 95
= 20505 2315
imp 28202 95
imp 4683 28203
imp 28204 95
imp 28205 95
all 28206
imp 28207 95
imp 4679 28208
imp 28209 95
imp 20503 28210
imp 28211 95
* 3376 8
= 0 28213
imp 2653 28214
* 2306 20
= 0 28216
imp 2122 28217
imp 2783 19179
imp 7130 28219
imp 2783 19180
imp 7130 28221
imp 2783 19181
imp 7130 28223
imp 2783 19182
imp 7130 28225
imp 28226 95
imp 28224 28227
imp 28228 95
imp 28229 95
imp 28222 28230
imp 28231 95
imp 28232 95
imp 28220 28233
imp 28234 95
imp 28235 95
imp 28218 28236
imp 28237 95
imp 28238 95
imp 28215 28239
imp 28240 95
imp 6059 28241
imp 3039 28242
imp 9266 28243
imp 28212 28244
imp 28201 28245
imp 28190 28246
imp 9332 28247
all 28248
all 28249
= 7325 9392
imp 28251 95
all 28252
imp 28253 95
+ 9397 3052
= 20 28255
imp 28256 95
all 28257
imp 28258 95
imp 28259 95
imp 28254 28260
imp 28261 95
imp 28262 95
imp 9390 28263
imp 28264 95
imp 28265 95
imp 461 28266
imp 28267 95
imp 28268 95
all 28269
imp 28270 95
imp 28271 95
all 28272
imp 28273 95
imp 5359 4595
* 2067 603
+ 28276 0
= 28277 2306
imp 28278 95
imp 20631 28279
imp 28280 95
imp 28281 95
all 28282
imp 28283 95
imp 20627 28284
imp 28285 95
imp 28275 28286
imp 28287 95
imp 5359 2121
* 2067 466
+ 28290 0
= 28291 1
imp 28292 95
imp 20631 28293
imp 28294 95
imp 28295 95
all 28296
imp 28297 95
imp 20627 28298
imp 28299 95
imp 28289 28300
imp 28301 95
= 23582 3052
imp 28303 95
imp 20631 28304
imp 28305 95
imp 28306 95
all 28307
imp 28308 95
imp 20627 28309
imp 28310 95
imp 23580 28311
imp 28312 95
imp 4595 3374
imp 2121 3378
imp 2849 3383
imp 6578 28316
imp 2849 3388
imp 6578 28318
imp 2849 3393
imp 6578 28320
imp 2849 3397
imp 6578 28322
imp 28323 95
imp 28321 28324
imp 28325 95
imp 28326 95
imp 28319 28327
imp 28328 95
imp 28329 95
imp 28317 28330
imp 28331 95
imp 28332 95
imp 28315 28333
imp 28334 95
imp 28335 95
imp 28314 28336
imp 28337 95
imp 3051 28338
imp 9142 28339
imp 6602 28340
imp 28313 28341
imp 28302 28342
imp 28288 28343
imp 28274 28344
all 28345
all 28346
all 28347
= 8146 20374
imp 28349 95
all 28350
imp 28351 95
+ 20379 2306
= 20 28353
imp 28354 95
all 28355
imp 28356 95
imp 28357 95
imp 28352 28358
imp 28359 95
imp 28360 95
imp 20372 28361
imp 28362 95
imp 28363 95
imp 461 28364
imp 28365 95
imp 28366 95
all 28367
imp 28368 95
imp 28369 95
all 28370
imp 28371 95
imp 5432 2741
* 2315 1026
+ 28374 0
= 28375 3376
imp 28376 95
imp 20763 28377
imp 28378 95
imp 28379 95
all 28380
imp 28381 95
imp 20759 28382
imp 28383 95
imp 28373 28384
imp 28385 95
= 22047 1
imp 28387 95
imp 20763 28388
imp 28389 95
imp 28390 95
all 28391
imp 28392 95
imp 20759 28393
imp 28394 95
imp 22045 28395
imp 28396 95
= 23650 2306
imp 28398 95
imp 20763 28399
imp 28400 95
imp 28401 95
all 28402
imp 28403 95
imp 20759 28404
imp 28405 95
imp 23648 28406
imp 28407 95
imp 2741 3834
imp 5233 3843
imp 5233 3847
imp 5233 3851
imp 5233 3855
imp 28413 95
imp 28412 28414
imp 28415 95
imp 28416 95
imp 28411 28417
imp 28418 95
imp 28419 95
imp 28410 28420
imp 28421 95
imp 28422 95
imp 3838 28423
imp 28424 95
imp 28425 95
imp 28409 28426
imp 28427 95
imp 3051 28428
imp 3039 28429
imp 22364 28430
imp 28408 28431
imp 28397 28432
imp 28386 28433
imp 28372 28434
all 28435
all 28436
all 28437
all 28438
= 8172 20544
imp 28440 95
all 28441
imp 28442 95
+ 20549 3376
= 20 28444
imp 28445 95
all 28446
imp 28447 95
imp 28448 95
imp 28443 28449
imp 28450 95
imp 28451 95
imp 20542 28452
imp 28453 95
imp 28454 95
imp 461 28455
imp 28456 95
imp 28457 95
all 28458
imp 28459 95
imp 28460 95
all 28461
imp 28462 95
= 22137 3372
imp 28464 95
imp 20865 28465
imp 28466 95
imp 28467 95
all 28468
imp 28469 95
imp 20861 28470
imp 28471 95
imp 22135 28472
imp 28473 95
imp 4754 2122
* 3052 276
+ 28476 0
= 28477 1
imp 28478 95
imp 20865 28479
imp 28480 95
imp 28481 95
all 28482
imp 28483 95
imp 20861 28484
imp 28485 95
imp 28475 28486
imp 28487 95
imp 4754 1445
+ 28139 0
= 28490 3376
imp 28491 95
imp 20865 28492
imp 28493 95
imp 28494 95
all 28495
imp 28496 95
imp 20861 28497
imp 28498 95
imp 28489 28499
imp 28500 95
imp 28501 18448
imp 28488 28502
imp 28474 28503
imp 28463 28504
all 28505
all 28506
all 28507
all 28508
all 28509
= 2939 20672
imp 28511 95
all 28512
imp 28513 95
+ 20677 1026
= 20 28515
imp 28516 95
all 28517
imp 28518 95
imp 28519 95
imp 28514 28520
imp 28521 95
imp 28522 95
imp 20670 28523
imp 28524 95
imp 28525 95
imp 461 28526
imp 28527 95
imp 28528 95
all 28529
imp 28530 95
imp 28531 95
all 28532
imp 28533 95
imp 18737 18614
imp 3186 28535
imp 18553 28536
imp 28534 28537
all 28538
all 28539
all 28540
all 28541
all 28542
all 28543
imp 19632 18776
imp 3186 28545
imp 18715 28546
imp 2963 28547
all 28548
all 28549
all 28550
all 28551
all 28552
all 28553
all 28554
spec 28555 603 4454
spec 28544 551 28556
spec 28510 118 28557
spec 28439 8 28558
spec 28348 466 28559
spec 28250 20 28560
spec 28176 0 28561
spec 28086 276 28562
mp 9031 28563 4454
imp 197 2122
+ 1189 0
= 28566 2067
imp 28567 95
imp 270 28568
imp 28569 95
imp 28570 95
all 28571
imp 28572 95
imp 264 28573
imp 28574 95
imp 28565 28575
imp 28576 95
= 5329 3748
imp 28578 95
all 28579
imp 28580 95
+ 3753 551
= 20 28582
imp 28583 95
all 28584
imp 28585 95
imp 28586 95
imp 28581 28587
imp 28588 95
imp 28589 95
imp 3746 28590
imp 28591 95
imp 28592 95
imp 461 28593
imp 28594 95
imp 28595 95
all 28596
imp 28597 95
imp 28598 95
all 28599
imp 28600 95
= 2092 9078
imp 28602 95
all 28603
imp 28604 95
+ 9083 603
= 20 28606
imp 28607 95
all 28608
imp 28609 95
imp 28610 95
imp 28605 28611
imp 28612 95
imp 28613 95
imp 9075 28614
imp 28615 95
imp 28616 95
imp 461 28617
imp 28618 95
imp 28619 95
all 28620
imp 28621 95
imp 28622 95
all 28623
imp 28624 95
imp 24255 11214
imp 28625 28626
= 298 9186
imp 28628 95
all 28629
imp 28630 95
+ 9191 118
= 20 28632
imp 28633 95
all 28634
imp 28635 95
imp 28636 95
imp 28631 28637
imp 28638 95
imp 28639 95
imp 9183 28640
imp 28641 95
imp 28642 95
imp 461 28643
imp 28644 95
imp 28645 95
all 28646
imp 28647 95
imp 28648 95
all 28649
imp 28650 95
imp 28651 110
imp 24099 28652
all 28653
spec 8303 603 8304
spec 28654 133 28655
spec 28627 551 28656
mp 28601 28657 4454
mp 9031 28658 4454
subst 28577 133 551 28659 4454
mp 28009 28564 28660
mp 27996 28661 4454
mp 9059 28662 4454
mp 8796 28663 4454
mp 2432 28664 4454
mp 27985 28665 4454
mp 27970 4454 4454
intro 28667
intro 28668
mp 27972 28666 28669
intro 28670
dne 28671
mp 27935 4454 4454
intro 28673
intro 28674
mp 27966 28672 28675
intro 28676
dne 28677
= 4632 1
imp 28679 95
imp 4630 28680
imp 28681 95
imp 28682 95
all 28683
imp 28684 95
imp 4626 28685
imp 28686 95
imp 4622 28687
imp 28688 95
imp 28689 197
spec 1874 551 4454
spec 28690 8 28691
mp 27996 28692 4454
mp 232 28678 28693
subst 23973 27930 20 27933 28694
mp 4621 4454 28695
intro 28696
gen 28697
mp 8685 8687 28698
intro 28699
dne 28700
mp 4594 4454 28701
intro 28702
gen 28703
mp 27924 27929 28704
intro 28705
dne 28706
intro 28707
intro 28708
intro 28709
intro 28710
intro 28711
intro 28712
gen 28713
gen 28714
gen 28715
gen 28716
gen 28717
gen 28718
gen 28719
mp 27909 27911 28720
intro 28721
intro 28722
gen 28723
gen 28724
gen 28725
gen 28726
gen 28727
gen 28728
mp 3246 27886 28729
intro 28730
= 4564 2067
imp 28732 95
imp 2972 28733
imp 28734 95
imp 28735 95
all 28736
imp 28737 95
imp 2968 28738
imp 28739 95
imp 4563 28740
imp 28741 95
imp 28742 95
all 28743
= 226 2315
imp 28745 95
imp 225 28746
imp 28747 95
imp 28748 95
all 28749
imp 28750 95
imp 695 28751
imp 28752 95
imp 1235 28753
imp 28754 95
imp 28755 95
all 28756
imp 28757 95
spec 1243 1447 4454
spec 28758 276 28759
= 4606 2067
imp 28761 95
imp 4604 28762
imp 28763 95
imp 28764 95
all 28765
imp 28766 95
imp 4600 28767
imp 28768 95
imp 4596 28769
imp 28770 95
imp 28771 95
all 28772
spec 28758 466 28759
imp 23842 95
all 28775
imp 232 1245
= 1266 133
imp 28778 95
all 28779
imp 28780 95
imp 28781 95
imp 270 28782
imp 28783 95
imp 695 28784
imp 28785 95
imp 28777 28786
imp 28787 95
imp 28788 95
all 28789
imp 28790 95
spec 1281 8 4454
spec 28791 445 28792
= 133 3373
imp 231 28794
* 3376 0
= 133 28796
imp 1445 28797
= 133 3380
imp 232 28799
imp 197 28800
imp 2784 28801
imp 8743 28802
imp 2695 25652
imp 197 28804
imp 2784 28805
imp 8743 28806
imp 232 25655
imp 514 28808
imp 2784 28809
imp 8743 28810
imp 2695 25658
imp 514 28812
imp 2784 28813
imp 8743 28814
imp 28815 95
imp 28811 28816
imp 28817 95
imp 28818 95
imp 28807 28819
imp 28820 95
imp 28821 95
imp 28803 28822
imp 28823 95
imp 28824 95
imp 28798 28825
imp 28826 95
imp 28827 95
imp 28795 28828
imp 28829 95
* 3372 0
= 551 28831
imp 1445 28832
= 551 28213
imp 231 28834
= 551 3380
imp 197 28836
imp 232 28837
imp 8743 28838
imp 2784 28839
= 551 3372
imp 514 28841
imp 232 28842
imp 8743 28843
imp 2784 28844
= 551 3376
imp 197 28846
imp 2695 28847
imp 8743 28848
imp 2784 28849
= 551 2306
imp 514 28851
imp 2695 28852
imp 8743 28853
imp 2784 28854
imp 28855 95
imp 28850 28856
imp 28857 95
imp 28858 95
imp 28845 28859
imp 28860 95
imp 28861 95
imp 28840 28862
imp 28863 95
imp 28864 95
imp 28835 28865
imp 28866 95
imp 28867 95
imp 28833 28868
imp 28869 95
= 3372 3376
= 3380 3372
= 603 3833
imp 2122 28873
= 603 3836
imp 1445 28875
= 603 3839
imp 232 28877
imp 231 28878
imp 2784 28879
imp 2783 28880
= 603 3380
imp 2695 28882
imp 231 28883
imp 2784 28884
imp 2783 28885
= 603 3372
imp 232 28887
imp 2677 28888
imp 2784 28889
imp 2783 28890
= 603 3376
imp 2695 28892
imp 2677 28893
imp 2784 28894
imp 2783 28895
imp 28896 95
imp 28891 28897
imp 28898 95
imp 28899 95
imp 28886 28900
imp 28901 95
imp 28902 95
imp 28881 28903
imp 28904 95
imp 28905 95
imp 28876 28906
imp 28907 95
imp 28908 95
imp 28874 28909
imp 28910 95
imp 2122 3374
imp 232 25761
imp 2783 28913
imp 2784 28914
imp 232 25763
imp 2783 28916
imp 2784 28917
imp 2695 25765
imp 2783 28919
imp 2784 28920
imp 2695 25767
imp 2783 28922
imp 2784 28923
imp 28924 95
imp 28921 28925
imp 28926 95
imp 28927 95
imp 28918 28928
imp 28929 95
imp 28930 95
imp 28915 28931
imp 28932 95
imp 28933 95
imp 28912 28934
imp 28935 95
imp 28936 95
imp 26176 28937
imp 28938 95
imp 28939 20581
imp 28911 28940
imp 1637 28941
imp 1314 28942
imp 28872 28943
= 3839 3380
= 8 18579
imp 2121 28946
* 3380 118
= 8 28948
imp 2122 28949
imp 2783 25786
imp 2849 28951
imp 2783 25788
imp 2849 28953
imp 2783 25790
imp 2849 28955
imp 2783 25792
imp 2849 28957
imp 28958 95
imp 28956 28959
imp 28960 95
imp 28961 95
imp 28954 28962
imp 28963 95
imp 28964 95
imp 28952 28965
imp 28966 95
imp 28967 95
imp 28950 28968
imp 28969 95
imp 28970 95
imp 28947 28971
imp 28972 95
* 3839 118
= 0 28974
imp 2122 28975
imp 2121 18414
imp 1445 18416
imp 231 28978
imp 2849 28979
imp 2783 28980
imp 2657 3840
imp 231 28982
imp 2849 28983
imp 2783 28984
imp 1445 3381
imp 2677 28986
imp 2849 28987
imp 2783 28988
imp 2657 3386
imp 2677 28990
imp 2849 28991
imp 2783 28992
imp 28993 95
imp 28989 28994
imp 28995 95
imp 28996 95
imp 28985 28997
imp 28998 95
imp 28999 95
imp 28981 29000
imp 29001 95
imp 29002 95
imp 28977 29003
imp 29004 95
imp 29005 95
imp 28976 29006
imp 29007 95
imp 29008 110
imp 28973 29009
imp 1314 29010
imp 1691 29011
imp 28945 29012
all 29013
= 5752 3839
= 8 18741
imp 2653 29016
= 8 22650
imp 2121 29018
imp 2122 25827
imp 2849 29020
imp 7130 29021
imp 2122 25829
imp 2849 29023
imp 7130 29024
imp 2676 25743
imp 2849 29026
imp 7130 29027
imp 2676 25745
imp 2849 29029
imp 7130 29030
imp 29031 95
imp 29028 29032
imp 29033 95
imp 29034 95
imp 29025 29035
imp 29036 95
imp 29037 95
imp 29022 29038
imp 29039 95
imp 29040 95
imp 29019 29041
imp 29042 95
imp 29043 95
imp 29017 29044
imp 29045 95
= 0 6144
imp 2121 29047
imp 2653 18580
imp 2122 18582
imp 231 29050
imp 7130 29051
imp 2849 29052
imp 2676 18416
imp 231 29054
imp 7130 29055
imp 2849 29056
imp 2122 3840
imp 2677 29058
imp 7130 29059
imp 2849 29060
imp 2676 3381
imp 2677 29062
imp 7130 29063
imp 2849 29064
imp 29065 95
imp 29061 29066
imp 29067 95
imp 29068 95
imp 29057 29069
imp 29070 95
imp 29071 95
imp 29053 29072
imp 29073 95
imp 29074 95
imp 29049 29075
imp 29076 95
imp 29077 95
imp 29048 29078
imp 29079 95
imp 29080 110
imp 29046 29081
imp 1314 29082
imp 1443 29083
imp 29015 29084
all 29085
all 29086
= 5664 5752
= 8 18899
imp 4595 29089
* 5752 118
= 8 29091
imp 2653 29092
imp 7130 25863
imp 6578 29094
imp 7130 25865
imp 6578 29096
imp 2657 25785
imp 7130 29098
imp 6578 29099
imp 2657 25787
imp 7130 29101
imp 6578 29102
imp 29103 95
imp 29100 29104
imp 29105 95
imp 29106 95
imp 29097 29107
imp 29108 95
imp 29109 95
imp 29095 29110
imp 29111 95
imp 29112 95
imp 29093 29113
imp 29114 95
imp 29115 95
imp 29090 29116
imp 29117 95
* 5664 118
= 0 29119
imp 2653 29120
imp 4595 18742
imp 1445 18744
imp 231 29123
imp 6578 29124
imp 7130 29125
imp 2657 18582
imp 231 29127
imp 6578 29128
imp 7130 29129
imp 2677 28978
imp 6578 29131
imp 7130 29132
imp 2677 28982
imp 6578 29134
imp 7130 29135
imp 29136 95
imp 29133 29137
imp 29138 95
imp 29139 95
imp 29130 29140
imp 29141 95
imp 29142 95
imp 29126 29143
imp 29144 95
imp 29145 95
imp 29122 29146
imp 29147 95
imp 29148 95
imp 29121 29149
imp 29150 95
imp 29151 110
imp 29118 29152
imp 1314 29153
imp 1691 29154
imp 29088 29155
all 29156
all 29157
all 29158
= 5743 5664
= 8 19018
imp 2741 29161
= 8 29119
imp 2122 29163
imp 2783 25890
imp 5233 29165
imp 2677 25861
imp 1445 29167
imp 2783 29168
imp 5233 29169
imp 2657 25827
imp 2783 29171
imp 5233 29172
imp 2657 25829
imp 2783 29174
imp 5233 29175
imp 29176 95
imp 29173 29177
imp 29178 95
imp 29179 95
imp 29170 29180
imp 29181 95
imp 29182 95
imp 29166 29183
imp 29184 95
imp 29185 95
imp 29164 29186
imp 29187 95
imp 29188 95
imp 29162 29189
imp 29190 95
* 5743 118
= 0 29192
imp 2122 29193
imp 2741 18900
imp 1445 18902
imp 231 29196
imp 5233 29197
imp 2783 29198
imp 2657 18744
imp 231 29200
imp 5233 29201
imp 2783 29202
imp 1445 18582
imp 2677 29204
imp 5233 29205
imp 2783 29206
imp 2657 18416
imp 2677 29208
imp 5233 29209
imp 2783 29210
imp 29211 95
imp 29207 29212
imp 29213 95
imp 29214 95
imp 29203 29215
imp 29216 95
imp 29217 95
imp 29199 29218
imp 29219 95
imp 29220 95
imp 29195 29221
imp 29222 95
imp 29223 95
imp 29194 29224
imp 29225 95
imp 29226 110
imp 29191 29227
imp 1314 29228
imp 1691 29229
imp 29160 29230
all 29231
all 29232
all 29233
all 29234
= 5679 5743
= 8 19119
imp 2121 29237
= 8 29192
imp 2122 29239
imp 231 21448
imp 1445 29241
imp 2783 29242
imp 2849 29243
imp 2677 21453
imp 1445 29245
imp 2783 29246
imp 2849 29247
imp 2657 25862
imp 2783 29249
imp 2849 29250
imp 2657 25864
imp 2783 29252
imp 2849 29253
imp 29254 95
imp 29251 29255
imp 29256 95
imp 29257 95
imp 29248 29258
imp 29259 95
imp 29260 95
imp 29244 29261
imp 29262 95
imp 29263 95
imp 29240 29264
imp 29265 95
imp 29266 95
imp 29238 29267
imp 29268 95
imp 2122 21395
imp 2121 19019
imp 231 21485
imp 2849 29272
imp 2783 29273
imp 231 21489
imp 2849 29275
imp 2783 29276
imp 2677 29123
imp 2849 29278
imp 2783 29279
imp 2677 29127
imp 2849 29281
imp 2783 29282
imp 29283 95
imp 29280 29284
imp 29285 95
imp 29286 95
imp 29277 29287
imp 29288 95
imp 29289 95
imp 29274 29290
imp 29291 95
imp 29292 95
imp 29271 29293
imp 29294 95
imp 29295 95
imp 29270 29296
imp 29297 95
imp 29298 110
imp 29269 29299
imp 1314 29300
imp 1691 29301
imp 29236 29302
all 29303
all 29304
all 29305
all 29306
all 29307
= 5694 5679
= 8 19208
imp 2121 29310
= 8 21356
imp 2122 29312
imp 1445 21527
imp 2783 29314
imp 2849 29315
imp 1445 21531
imp 2783 29317
imp 2849 29318
imp 2657 25889
imp 2783 29320
imp 2849 29321
imp 29322 2870
imp 29323 95
imp 29324 95
imp 29319 29325
imp 29326 95
imp 29327 95
imp 29316 29328
imp 29329 95
imp 29330 95
imp 29313 29331
imp 29332 95
imp 29333 95
imp 29311 29334
imp 29335 95
* 5694 118
= 0 29337
imp 2122 29338
imp 2121 19120
imp 1445 19122
imp 231 29341
imp 2849 29342
imp 2783 29343
imp 2657 19021
imp 231 29345
imp 2849 29346
imp 2783 29347
imp 2677 29196
imp 2849 29349
imp 2783 29350
imp 29351 2908
imp 29352 95
imp 29353 95
imp 29348 29354
imp 29355 95
imp 29356 95
imp 29344 29357
imp 29358 95
imp 29359 95
imp 29340 29360
imp 29361 95
imp 29362 95
imp 29339 29363
imp 29364 95
imp 29365 110
imp 29336 29366
imp 1314 29367
imp 1691 29368
imp 29309 29369
all 29370
all 29371
all 29372
all 29373
all 29374
all 29375
= 5793 551
= 8 19981
imp 2121 29378
imp 1445 21603
imp 2783 29380
imp 2849 29381
imp 1445 21607
imp 2783 29383
imp 2849 29384
imp 29385 2873
imp 29386 95
imp 29387 95
imp 29382 29388
imp 29389 95
imp 29390 95
imp 2848 29391
imp 29392 95
imp 29393 95
imp 29379 29394
imp 29395 95
imp 2122 21473
imp 231 21477
imp 2849 29398
imp 2783 29399
imp 231 21481
imp 2849 29401
imp 2783 29402
imp 29403 2911
imp 29404 95
imp 29405 95
imp 29400 29406
imp 29407 95
imp 29408 95
imp 2890 29409
imp 29410 95
imp 29411 95
imp 29397 29412
imp 29413 95
imp 29414 110
imp 29396 29415
imp 1314 29416
imp 1691 29417
imp 29377 29418
all 29419
all 29420
all 29421
all 29422
all 29423
all 29424
all 29425
imp 1445 21519
imp 2783 29427
imp 2849 29428
imp 29429 2876
imp 29430 95
imp 29431 95
imp 2848 29432
imp 29433 95
imp 29434 95
imp 2845 29435
imp 29436 95
imp 1445 19289
imp 231 29438
imp 2849 29439
imp 2783 29440
imp 29441 2914
imp 29442 95
imp 29443 95
imp 2890 29444
imp 29445 95
imp 29446 95
imp 2887 29447
imp 29448 95
imp 29449 110
imp 29437 29450
imp 1314 29451
imp 1691 29452
imp 2842 29453
all 29454
all 29455
all 29456
all 29457
all 29458
all 29459
all 29460
all 29461
spec 2936 3380 4454
spec 29462 3372 29463
spec 29426 3376 29464
spec 29376 2306 29465
spec 29308 118 29466
spec 29235 20 29467
spec 29159 8 29468
spec 29087 0 29469
spec 29014 551 29470
spec 28944 133 29471
mp 28871 29472 4454
mp 2773 4454 4454
intro 29474
intro 29475
mp 2775 4454 29476
intro 29477
dne 29478
mp 2362 29479 5144
mp 2771 29480 22028
intro 29481
dne 29482
mp 2764 22018 29483
mp 1637 29473 29484
mp 23839 4454 4454
intro 29486
intro 29487
mp 23841 4454 29488
intro 29489
dne 29490
mp 2362 29491 5144
mp 23837 29492 9511
intro 29493
dne 29494
mp 2420 9501 29495
mp 1810 29485 29496
= 20420 2315
imp 29498 95
imp 4657 29499
imp 29500 95
imp 29501 95
all 29502
imp 29503 95
imp 4653 29504
imp 29505 95
imp 20418 29506
imp 29507 95
imp 4648 231
* 1447 118
+ 29510 0
= 29511 3052
imp 29512 95
imp 4657 29513
imp 29514 95
imp 29515 95
all 29516
imp 29517 95
imp 4653 29518
imp 29519 95
imp 29509 29520
imp 29521 95
= 9242 2306
imp 29523 95
imp 4657 29524
imp 29525 95
imp 29526 95
all 29527
imp 29528 95
imp 4653 29529
imp 29530 95
imp 9240 29531
imp 29532 95
= 9349 3376
imp 29534 95
imp 4683 29535
imp 29536 95
imp 29537 95
all 29538
imp 29539 95
imp 4679 29540
imp 29541 95
imp 9347 29542
imp 29543 95
= 9363 2306
imp 29545 95
imp 4683 29546
imp 29547 95
imp 29548 95
all 29549
imp 29550 95
imp 4679 29551
imp 29552 95
imp 9361 29553
imp 29554 95
= 20505 3052
imp 29556 95
imp 4683 29557
imp 29558 95
imp 29559 95
all 29560
imp 29561 95
imp 4679 29562
imp 29563 95
imp 20503 29564
imp 29565 95
imp 2122 3834
imp 1445 3837
imp 2784 3842
imp 2783 29569
imp 2784 3846
imp 2783 29571
imp 2784 3850
imp 2783 29573
imp 2784 3854
imp 2783 29575
imp 29576 95
imp 29574 29577
imp 29578 95
imp 29579 95
imp 29572 29580
imp 29581 95
imp 29582 95
imp 29570 29583
imp 29584 95
imp 29585 95
imp 29568 29586
imp 29587 95
imp 29588 95
imp 29567 29589
imp 29590 95
imp 6059 29591
imp 2776 29592
imp 2759 29593
imp 29566 29594
imp 29555 29595
imp 29544 29596
imp 9332 29597
= 28291 3372
imp 29599 95
imp 20631 29600
imp 29601 95
imp 29602 95
all 29603
imp 29604 95
imp 20627 29605
imp 29606 95
imp 28289 29607
imp 29608 95
= 23568 3376
imp 29610 95
imp 20631 29611
imp 29612 95
imp 29613 95
all 29614
imp 29615 95
imp 20627 29616
imp 29617 95
imp 23566 29618
imp 29619 95
= 20633 2306
imp 29621 95
imp 20631 29622
imp 29623 95
imp 29624 95
all 29625
imp 29626 95
imp 20627 29627
imp 29628 95
imp 20623 29629
imp 29630 95
= 118 276
imp 2356 29632
= 2368 466
imp 29634 95
all 29635
imp 29636 95
imp 29637 95
imp 2366 29638
imp 29639 95
imp 2362 29640
imp 29641 95
imp 29633 29642
imp 29643 95
= 0 28948
imp 2122 29645
imp 1445 18417
imp 2783 29647
imp 2849 29648
imp 1445 18421
imp 2783 29650
imp 2849 29651
imp 2657 3382
imp 2783 29653
imp 2849 29654
imp 2657 3387
imp 2783 29656
imp 2849 29657
imp 29658 95
imp 29655 29659
imp 29660 95
imp 29661 95
imp 29652 29662
imp 29663 95
imp 29664 95
imp 29649 29665
imp 29666 95
imp 29667 95
imp 29646 29668
imp 29669 95
imp 29670 95
imp 18412 29671
imp 29672 95
imp 26626 29673
imp 3039 29674
imp 29644 29675
imp 29631 29676
imp 29620 29677
imp 29609 29678
imp 28274 29679
all 29680
imp 5432 2653
* 2315 551
+ 29683 0
= 29684 3380
imp 29685 95
imp 20763 29686
imp 29687 95
imp 29688 95
all 29689
imp 29690 95
imp 20759 29691
imp 29692 95
imp 29682 29693
imp 29694 95
= 22061 3372
imp 29696 95
imp 20763 29697
imp 29698 95
imp 29699 95
all 29700
imp 29701 95
imp 20759 29702
imp 29703 95
imp 22059 29704
imp 29705 95
= 20765 3376
imp 29707 95
imp 20763 29708
imp 29709 95
imp 29710 95
all 29711
imp 29712 95
imp 20759 29713
imp 29714 95
imp 20755 29715
imp 29716 95
imp 2653 18577
imp 2121 18580
imp 2849 18584
imp 7130 29720
imp 2849 18588
imp 7130 29722
imp 2849 18591
imp 7130 29724
imp 2849 18594
imp 7130 29726
imp 29727 95
imp 29725 29728
imp 29729 95
imp 29730 95
imp 29723 29731
imp 29732 95
imp 29733 95
imp 29721 29734
imp 29735 95
imp 29736 95
imp 29719 29737
imp 29738 95
imp 29739 95
imp 29718 29740
imp 29741 95
imp 26673 29742
imp 9142 29743
imp 9266 29744
imp 29717 29745
imp 29706 29746
imp 29695 29747
imp 28372 29748
all 29749
all 29750
imp 4754 4595
+ 25920 0
= 29753 3839
imp 29754 95
imp 20865 29755
imp 29756 95
imp 29757 95
all 29758
imp 29759 95
imp 20861 29760
imp 29761 95
imp 29752 29762
imp 29763 95
= 22123 3380
imp 29765 95
imp 20865 29766
imp 29767 95
imp 29768 95
all 29769
imp 29770 95
imp 20861 29771
imp 29772 95
imp 22121 29773
imp 29774 95
= 28490 3372
imp 29776 95
imp 20865 29777
imp 29778 95
imp 29779 95
all 29780
imp 29781 95
imp 20861 29782
imp 29783 95
imp 28489 29784
imp 29785 95
imp 4595 18739
imp 2653 18742
imp 7130 18746
imp 6578 29789
imp 7130 18750
imp 6578 29791
imp 7130 18753
imp 6578 29793
imp 7130 18756
imp 6578 29795
imp 29796 95
imp 29794 29797
imp 29798 95
imp 29799 95
imp 29792 29800
imp 29801 95
imp 29802 95
imp 29790 29803
imp 29804 95
imp 29805 95
imp 29788 29806
imp 29807 95
imp 29808 95
imp 29787 29809
imp 29810 95
imp 3051 29811
imp 5651 29812
imp 6602 29813
imp 29786 29814
imp 29775 29815
imp 29764 29816
imp 28463 29817
all 29818
all 29819
all 29820
= 20943 20672
imp 29822 95
all 29823
imp 29824 95
+ 20677 3372
= 20 29826
imp 29827 95
all 29828
imp 29829 95
imp 29830 95
imp 29825 29831
imp 29832 95
imp 29833 95
imp 20670 29834
imp 29835 95
imp 29836 95
imp 461 29837
imp 29838 95
imp 29839 95
all 29840
imp 29841 95
imp 29842 95
all 29843
imp 29844 95
imp 4802 2741
+ 25990 0
= 29847 5752
imp 29848 95
imp 20980 29849
imp 29850 95
imp 29851 95
all 29852
imp 29853 95
imp 20976 29854
imp 29855 95
imp 29846 29856
imp 29857 95
= 20982 3839
imp 29859 95
imp 20980 29860
imp 29861 95
imp 29862 95
all 29863
imp 29864 95
imp 20976 29865
imp 29866 95
imp 20972 29867
imp 29868 95
imp 4802 1445
* 2306 133
+ 29871 0
= 29872 3380
imp 29873 95
imp 20980 29874
imp 29875 95
imp 29876 95
all 29877
imp 29878 95
imp 20976 29879
imp 29880 95
imp 29870 29881
imp 29882 95
imp 2741 18897
imp 5233 18905
imp 5233 18909
imp 5233 18912
imp 5233 18915
imp 29888 95
imp 29887 29889
imp 29890 95
imp 29891 95
imp 29886 29892
imp 29893 95
imp 29894 95
imp 29885 29895
imp 29896 95
imp 29897 95
imp 18901 29898
imp 29899 95
imp 29900 95
imp 29884 29901
imp 29902 95
imp 3051 29903
imp 3039 29904
imp 22364 29905
imp 29883 29906
imp 29869 29907
imp 29858 29908
imp 29845 29909
all 29910
all 29911
all 29912
all 29913
= 6769 5664
imp 29915 95
imp 5661 29916
imp 29917 95
imp 29918 95
all 29919
imp 29920 95
imp 5657 29921
imp 29922 95
imp 6767 29923
imp 29924 95
imp 5652 2122
* 3376 276
+ 29927 0
= 29928 5752
imp 29929 95
imp 5661 29930
imp 29931 95
imp 29932 95
all 29933
imp 29934 95
imp 5657 29935
imp 29936 95
imp 29926 29937
imp 29938 95
imp 5652 1445
* 3376 133
+ 29941 0
= 29942 3839
imp 29943 95
imp 5661 29944
imp 29945 95
imp 29946 95
all 29947
imp 29948 95
imp 5657 29949
imp 29950 95
imp 29940 29951
imp 29952 95
imp 29953 19053
imp 29939 29954
imp 29925 29955
imp 5742 29956
all 29957
all 29958
all 29959
all 29960
all 29961
= 2939 5755
imp 29963 95
all 29964
imp 29965 95
+ 5760 1026
= 20 29967
imp 29968 95
all 29969
imp 29970 95
imp 29971 95
imp 29966 29972
imp 29973 95
imp 29974 95
imp 5750 29975
imp 29976 95
imp 29977 95
imp 461 29978
imp 29979 95
imp 29980 95
all 29981
imp 29982 95
imp 29983 95
all 29984
imp 29985 95
= 3002 5752
imp 29987 95
imp 2972 29988
imp 29989 95
imp 29990 95
all 29991
imp 29992 95
imp 2968 29993
imp 29994 95
imp 3000 29995
imp 29996 95
imp 29997 19154
imp 19843 29998
imp 19832 29999
imp 29986 30000
all 30001
all 30002
all 30003
all 30004
all 30005
all 30006
= 2988 5743
imp 30008 95
imp 2972 30009
imp 30010 95
imp 30011 95
all 30012
imp 30013 95
imp 2968 30014
imp 30015 95
imp 2986 30016
imp 30017 95
= 3002 5664
imp 30019 95
imp 2972 30020
imp 30021 95
imp 30022 95
all 30023
imp 30024 95
imp 2968 30025
imp 30026 95
imp 3000 30027
imp 30028 95
imp 30029 19932
imp 30018 30030
imp 19911 30031
imp 2963 30032
all 30033
all 30034
all 30035
all 30036
all 30037
all 30038
all 30039
spec 30040 1447 4454
spec 30007 1026 30041
spec 29962 118 30042
spec 29914 20 30043
spec 29821 603 30044
spec 29751 8 30045
spec 29681 0 30046
spec 29598 551 30047
mp 9211 30048 4454
mp 29533 30049 4454
mp 29522 30050 4454
mp 29508 30051 4454
mp 2776 30052 4454
mp 23842 30053 4454
mp 20417 30054 4454
mp 28870 29497 30055
= 28089 2067
imp 30057 95
imp 4657 30058
imp 30059 95
imp 30060 95
all 30061
imp 30062 95
imp 4653 30063
imp 30064 95
imp 28087 30065
imp 30066 95
= 28179 2315
imp 30068 95
imp 4683 30069
imp 30070 95
imp 30071 95
all 30072
imp 30073 95
imp 4679 30074
imp 30075 95
imp 28177 30076
imp 30077 95
imp 6834 28939
imp 2759 30079
imp 2776 30080
imp 30078 30081
imp 29544 30082
imp 29555 30083
imp 9332 30084
= 28277 3052
imp 30086 95
imp 20631 30087
imp 30088 95
imp 30089 95
all 30090
imp 30091 95
imp 20627 30092
imp 30093 95
imp 28275 30094
imp 30095 95
imp 2122 18411
imp 2849 18418
imp 2783 30098
imp 2849 18422
imp 2783 30100
imp 2849 18425
imp 2783 30102
imp 2849 18428
imp 2783 30104
imp 30105 95
imp 30103 30106
imp 30107 95
imp 30108 95
imp 30101 30109
imp 30110 95
imp 30111 95
imp 30099 30112
imp 30113 95
imp 30114 95
imp 28977 30115
imp 30116 95
imp 30117 95
imp 30097 30118
imp 30119 95
imp 5844 30120
imp 9142 30121
imp 2759 30122
imp 30096 30123
imp 29609 30124
imp 29620 30125
imp 28274 30126
all 30127
= 28375 2306
imp 30129 95
imp 20763 30130
imp 30131 95
imp 30132 95
all 30133
imp 30134 95
imp 20759 30135
imp 30136 95
imp 28373 30137
imp 30138 95
imp 7130 18584
imp 2849 30140
imp 7130 18588
imp 2849 30142
imp 7130 18591
imp 2849 30144
imp 7130 18594
imp 2849 30146
imp 30147 95
imp 30145 30148
imp 30149 95
imp 30150 95
imp 30143 30151
imp 30152 95
imp 30153 95
imp 30141 30154
imp 30155 95
imp 30156 95
imp 29049 30157
imp 30158 95
imp 30159 95
imp 18578 30160
imp 30161 95
imp 5951 30162
imp 5651 30163
imp 3026 30164
imp 30139 30165
imp 29695 30166
imp 29706 30167
imp 28372 30168
all 30169
all 30170
imp 2653 18739
imp 6578 18746
imp 7130 30173
imp 6578 18750
imp 7130 30175
imp 6578 18753
imp 7130 30177
imp 6578 18756
imp 7130 30179
imp 30180 95
imp 30178 30181
imp 30182 95
imp 30183 95
imp 30176 30184
imp 30185 95
imp 30186 95
imp 30174 30187
imp 30188 95
imp 30189 95
imp 29122 30190
imp 30191 95
imp 30192 95
imp 30172 30193
imp 30194 95
imp 3051 30195
imp 7734 30196
imp 9266 30197
imp 28501 30198
imp 29764 30199
imp 29775 30200
imp 28463 30201
all 30202
all 30203
all 30204
= 22206 3839
imp 30206 95
imp 20980 30207
imp 30208 95
imp 30209 95
all 30210
imp 30211 95
imp 20976 30212
imp 30213 95
imp 22204 30214
imp 30215 95
= 20982 5752
imp 30217 95
imp 20980 30218
imp 30219 95
imp 30220 95
all 30221
imp 30222 95
imp 20976 30223
imp 30224 95
imp 20972 30225
imp 30226 95
= 29872 3372
imp 30228 95
imp 20980 30229
imp 30230 95
imp 30231 95
all 30232
imp 30233 95
imp 20976 30234
imp 30235 95
imp 29870 30236
imp 30237 95
imp 4595 18897
imp 6578 18905
imp 6578 18909
imp 6578 18912
imp 6578 18915
imp 30243 95
imp 30242 30244
imp 30245 95
imp 30246 95
imp 30241 30247
imp 30248 95
imp 30249 95
imp 30240 30250
imp 30251 95
imp 30252 95
imp 18901 30253
imp 30254 95
imp 30255 95
imp 30239 30256
imp 30257 95
imp 3051 30258
imp 3039 30259
imp 6602 30260
imp 30238 30261
imp 30227 30262
imp 30216 30263
imp 29845 30264
all 30265
all 30266
all 30267
all 30268
= 29928 5664
imp 30270 95
imp 5661 30271
imp 30272 95
imp 30273 95
all 30274
imp 30275 95
imp 5657 30276
imp 30277 95
imp 29926 30278
imp 30279 95
= 29942 3380
imp 30281 95
imp 5661 30282
imp 30283 95
imp 30284 95
all 30285
imp 30286 95
imp 5657 30287
imp 30288 95
imp 29940 30289
imp 30290 95
imp 30291 19053
imp 30280 30292
imp 6780 30293
imp 5742 30294
all 30295
all 30296
all 30297
all 30298
all 30299
imp 19743 19154
imp 30018 30301
imp 19014 30302
imp 29986 30303
all 30304
all 30305
all 30306
all 30307
all 30308
all 30309
= 2988 5679
imp 30311 95
imp 2972 30312
imp 30313 95
imp 30314 95
all 30315
imp 30316 95
imp 2968 30317
imp 30318 95
imp 2986 30319
imp 30320 95
imp 29997 19932
imp 30321 30322
imp 19832 30323
imp 2963 30324
all 30325
all 30326
all 30327
all 30328
all 30329
all 30330
all 30331
spec 30332 1447 4454
spec 30310 1026 30333
spec 30300 20 30334
spec 30269 118 30335
spec 30205 276 30336
spec 30171 0 30337
spec 30128 8 30338
spec 30085 133 30339
mp 9211 30340 4454
mp 29522 30341 4454
mp 29533 30342 4454
= 22879 2315
imp 30344 95
imp 270 30345
imp 30346 95
imp 30347 95
all 30348
imp 30349 95
imp 264 30350
imp 30351 95
imp 22878 30352
imp 30353 95
= 2939 9186
imp 30355 95
all 30356
imp 30357 95
+ 9191 1026
= 20 30359
imp 30360 95
all 30361
imp 30362 95
imp 30363 95
imp 30358 30364
imp 30365 95
imp 30366 95
imp 9183 30367
imp 30368 95
imp 30369 95
imp 461 30370
imp 30371 95
imp 30372 95
all 30373
imp 30374 95
imp 30375 95
all 30376
imp 30377 95
= 9007 9307
imp 30379 95
all 30380
imp 30381 95
+ 9312 1447
= 20 30383
imp 30384 95
all 30385
imp 30386 95
imp 30387 95
imp 30382 30388
imp 30389 95
imp 30390 95
imp 9304 30391
imp 30392 95
imp 30393 95
imp 461 30394
imp 30395 95
imp 30396 95
all 30397
imp 30398 95
imp 30399 95
all 30400
imp 30401 95
= 298 9307
imp 30403 95
all 30404
imp 30405 95
+ 9312 118
= 20 30407
imp 30408 95
all 30409
imp 30410 95
imp 30411 95
imp 30406 30412
imp 30413 95
imp 30414 95
imp 9304 30415
imp 30416 95
imp 30417 95
imp 461 30418
imp 30419 95
imp 30420 95
all 30421
imp 30422 95
imp 30423 95
all 30424
imp 30425 95
= 551 0
imp 30426 30427
imp 30402 30428
= 275 9392
imp 30430 95
all 30431
imp 30432 95
+ 9397 133
= 20 30434
imp 30435 95
all 30436
imp 30437 95
imp 30438 95
imp 30433 30439
imp 30440 95
imp 30441 95
imp 9390 30442
imp 30443 95
imp 30444 95
imp 461 30445
imp 30446 95
imp 30447 95
all 30448
imp 30449 95
imp 30450 95
all 30451
imp 30452 95
= 298 9392
imp 30454 95
all 30455
imp 30456 95
+ 9397 118
= 20 30458
imp 30459 95
all 30460
imp 30461 95
imp 30462 95
imp 30457 30463
imp 30464 95
imp 30465 95
imp 9390 30466
imp 30467 95
imp 30468 95
imp 461 30469
imp 30470 95
imp 30471 95
all 30472
imp 30473 95
imp 30474 95
all 30475
imp 30476 95
imp 30477 110
imp 30453 30478
all 30479
spec 8303 1447 8304
spec 30480 466 30481
spec 30429 1026 30482
mp 30378 30483 4454
mp 9211 30484 4454
subst 30354 466 1026 30485 4454
mp 30067 30343 30486
mp 23842 30487 4454
mp 2776 30488 4454
mp 28135 30489 4454
mp 28830 30056 30490
mp 4674 4454 30491
intro 30492
gen 30493
mp 28776 28793 30494
intro 30495
dne 30496
mp 4647 4454 30497
intro 30498
gen 30499
mp 28776 28793 30500
intro 30501
dne 30502
mp 4621 4454 30503
intro 30504
gen 30505
mp 28773 28774 30506
intro 30507
dne 30508
mp 4594 4454 30509
intro 30510
gen 30511
mp 28744 28760 30512
intro 30513
dne 30514
intro 30515
intro 30516
intro 30517
intro 30518
intro 30519
intro 30520
gen 30521
gen 30522
gen 30523
gen 30524
gen 30525
gen 30526
gen 30527
mp 2517 4562 30528
intro 30529
intro 30530
intro 30531
gen 30532
gen 30533
gen 30534
gen 30535
gen 30536
gen 30537
gen 30538
gen 30539
mp 3164 28731 30540
intro 30541
mp 2919 4454 4454
intro 30543
intro 30544
mp 2921 4454 30545
intro 30546
dne 30547
mp 2916 4454 4454
intro 30549
intro 30550
mp 2918 30548 30551
intro 30552
dne 30553
mp 2913 4454 4454
intro 30555
intro 30556
mp 2915 30554 30557
intro 30558
dne 30559
mp 2910 4454 4454
intro 30561
intro 30562
mp 2912 30560 30563
intro 30564
dne 30565
mp 2907 4454 4454
intro 30567
intro 30568
mp 2909 30566 30569
intro 30570
dne 30571
mp 2783 30572 4454
mp 2849 30573 4454
mp 2677 30574 4454
mp 2657 30575 4454
subst 2415 0 466 30576 14115
refl 466
law 30578
subst 30427 466 0 30577 30579
subst 320 466 0 30580 25295
intro 30581
mp 2677 30582 25316
mp 110 4454 30583
intro 30584
mp 2899 4454 4454
intro 30586
intro 30587
mp 2912 30560 30588
intro 30589
dne 30590
mp 2783 30591 4454
mp 2849 30592 4454
mp 231 30593 4454
mp 2657 30594 4454
subst 2415 0 603 30595 14115
refl 603
law 30597
subst 2891 603 551 4454 30598
subst 20581 603 0 30596 30599
subst 320 551 0 30600 25340
mp 110 4454 30601
intro 30602
mp 8743 30585 30603
intro 30604
dne 30605
intro 30606
mp 2657 30607 25366
mp 110 4454 30608
intro 30609
mp 2903 4454 4454
intro 30611
intro 30612
mp 2909 30566 30613
intro 30614
dne 30615
mp 2783 30616 4454
mp 2849 30617 4454
mp 2677 30618 4454
mp 1445 30619 4454
subst 2415 0 551 30620 14115
subst 20712 551 0 30621 4454
subst 320 603 0 30622 25390
intro 30623
mp 2677 30624 25316
mp 110 4454 30625
intro 30626
mp 2895 4454 4454
intro 30628
intro 30629
mp 2915 30554 30630
intro 30631
dne 30632
mp 2783 30633 4454
mp 2849 30634 4454
mp 231 30635 4454
mp 1445 30636 4454
subst 2415 0 1026 30637 14115
refl 1026
law 30639
subst 20813 1026 0 30638 30640
subst 320 1026 0 30641 25416
mp 110 4454 30642
intro 30643
mp 8743 30627 30644
intro 30645
dne 30646
mp 110 4454 30647
intro 30648
mp 2784 30610 30649
intro 30650
dne 30651
mp 110 4454 30652
intro 30653
= 27997 0
mp 2887 4454 4454
intro 30656
intro 30657
mp 2921 4454 30658
intro 30659
dne 30660
mp 2122 30661 4454
subst 2415 0 2885 30662 14115
= 11281 9118
subst 2785 551 603 30599 21313
refl 2885
law 30666
subst 30664 603 551 30665 30667
subst 30655 2885 0 30663 30668
subst 320 2846 0 30669 25444
mp 110 4454 30670
intro 30671
mp 2783 30654 30672
intro 30673
dne 30674
mp 110 4454 30675
intro 30676
= 28025 0
mp 2890 4454 4454
intro 30679
intro 30680
mp 2918 30548 30681
intro 30682
dne 30683
mp 2121 30684 4454
subst 2415 0 2888 30685 14115
= 650 2885
refl 2888
law 30688
subst 30687 551 603 30599 30689
subst 30678 2888 0 30686 30690
subst 320 2843 0 30691 25467
mp 110 4454 30692
intro 30693
mp 2849 30677 30694
intro 30695
dne 30696
intro 30697
intro 30698
intro 30699
intro 30700
intro 30701
gen 30702
gen 30703
gen 30704
gen 30705
gen 30706
gen 30707
gen 30708
gen 30709
gen 30710
gen 30711
mp 2937 30542 30712
intro 30713
mp 2816 4454 4454
intro 30715
intro 30716
mp 2818 4454 30717
intro 30718
dne 30719
mp 2813 4454 4454
intro 30721
intro 30722
mp 2815 30720 30723
intro 30724
dne 30725
mp 2789 4454 4454
intro 30727
intro 30728
mp 2812 30726 30729
intro 30730
dne 30731
mp 2783 30732 4454
mp 2784 30733 4454
mp 231 30734 4454
mp 232 30735 4454
mp 2785 4454 30736
intro 30737
= 22947 1026
refl 20
law 30740
subst 1245 20 1 4454 30741
* 551 1
= 30743 0
subst 2891 603 1 4454 30598
mul0 466
law 30746
subst 30744 1 603 30745 30747
subst 30739 1 20 30742 30748
mp 2782 4454 4454
intro 30750
intro 30751
mp 2815 30720 30752
intro 30753
dne 30754
mp 1445 30755 4454
subst 110 2780 603 30749 30756
mp 2785 4454 30757
intro 30758
mp 2784 30738 30759
intro 30760
dne 30761
mp 2785 4454 30762
intro 30763
= 22951 1026
subst 1264 8 1 4454 13921
* 603 1
= 30767 0
mul0 551
law 30769
subst 30768 1 603 30745 30770
subst 30765 1 8 30766 30771
mp 2779 4454 4454
intro 30773
intro 30774
mp 2818 4454 30775
intro 30776
dne 30777
mp 2122 30778 4454
subst 110 2777 603 30772 30779
mp 2785 4454 30780
intro 30781
mp 2783 30764 30782
intro 30783
dne 30784
intro 30785
intro 30786
mp 2787 4454 30787
mp 2810 4454 4454
intro 30789
intro 30790
mp 2812 30726 30791
intro 30792
dne 30793
mp 2794 4454 4454
intro 30795
intro 30796
mp 2809 30794 30797
intro 30798
dne 30799
mp 2783 30800 4454
mp 2784 30801 4454
mp 231 30802 4454
mp 2695 30803 4454
mp 2790 4454 30804
intro 30805
imp 2356 232
= 2765 1
imp 30808 95
all 30809
imp 30810 95
imp 30811 95
imp 2764 30812
imp 30813 95
imp 2362 30814
imp 30815 95
imp 30807 30816
imp 30817 95
imp 2356 197
= 2421 1
imp 30820 95
all 30821
imp 30822 95
imp 30823 95
imp 2420 30824
imp 30825 95
imp 2362 30826
imp 30827 95
imp 30819 30828
imp 30829 95
imp 30830 197
spec 1860 445 4454
spec 30831 8 30832
imp 2356 320
= 2748 8
imp 30835 95
all 30836
imp 30837 95
imp 30838 95
imp 2747 30839
imp 30840 95
imp 2362 30841
imp 30842 95
imp 30834 30843
imp 30844 95
subst 30845 118 1 4454 4454
mp 30818 30833 30846
subst 1264 8 1 30847 13921
subst 2637 8 57 4454 30848
mp 14123 14758 30849
intro 30850
dne 30851
mp 2790 4454 30852
intro 30853
mp 2784 30806 30854
intro 30855
dne 30856
mp 2790 4454 30857
intro 30858
= 22951 603
subst 1264 8 57 4454 13921
spec 59 551 4454
subst 30860 57 8 30861 30862
subst 110 2777 551 30863 30779
mp 2790 4454 30864
intro 30865
mp 2783 30859 30866
intro 30867
dne 30868
intro 30869
intro 30870
mp 2792 4454 30871
mp 2807 4454 4454
intro 30873
intro 30874
mp 2809 30794 30875
intro 30876
dne 30877
mp 2799 4454 4454
intro 30879
intro 30880
mp 2806 30878 30881
intro 30882
dne 30883
mp 2783 30884 4454
mp 2784 30885 4454
mp 2677 30886 4454
mp 232 30887 4454
mp 2795 4454 30888
intro 30889
= 22947 551
subst 1245 20 57 4454 30741
subst 30891 57 20 30892 22936
subst 110 2780 466 30893 30756
mp 2795 4454 30894
intro 30895
mp 2784 30890 30896
intro 30897
dne 30898
mp 2795 4454 30899
intro 30900
imp 2356 231
= 2748 1
imp 30903 95
all 30904
imp 30905 95
imp 30906 95
imp 2747 30907
imp 30908 95
imp 2362 30909
imp 30910 95
imp 30902 30911
imp 30912 95
spec 30831 20 30832
imp 2356 2433
= 2368 8
imp 30916 95
all 30917
imp 30918 95
imp 30919 95
imp 2366 30920
imp 30921 95
imp 2362 30922
imp 30923 95
imp 30915 30924
imp 30925 95
subst 30926 133 1 4454 4454
mp 30913 30914 30927
subst 1245 20 1 30928 30741
subst 2637 20 57 4454 30929
mp 14123 14758 30930
intro 30931
dne 30932
mp 2795 4454 30933
intro 30934
mp 2783 30901 30935
intro 30936
dne 30937
intro 30938
intro 30939
mp 2797 4454 30940
mp 2804 4454 4454
intro 30942
intro 30943
mp 2806 30878 30944
intro 30945
dne 30946
mp 2783 30947 4454
mp 2784 30948 4454
mp 2677 30949 4454
mp 2695 30950 4454
mp 2800 4454 30951
intro 30952
mp 2800 4454 30852
intro 30954
mp 2784 30953 30955
intro 30956
dne 30957
mp 2800 4454 30958
intro 30959
mp 2800 4454 30933
intro 30961
mp 2783 30960 30962
intro 30963
dne 30964
intro 30965
intro 30966
mp 2802 30941 30967
intro 30968
mp 2822 30872 30969
intro 30970
mp 2825 30788 30971
intro 30972
intro 30973
intro 30974
intro 30975
intro 30976
gen 30977
gen 30978
gen 30979
gen 30980
gen 30981
gen 30982
gen 30983
gen 30984
gen 30985
mp 2841 30714 30986
intro 30987
mp 2723 4454 4454
intro 30989
intro 30990
mp 2725 4454 30991
intro 30992
dne 30993
mp 2720 4454 4454
intro 30995
intro 30996
mp 2722 30994 30997
intro 30998
dne 30999
mp 2715 4454 4454
intro 31001
intro 31002
mp 2719 31000 31003
intro 31004
dne 31005
mp 2660 31006 4454
mp 231 31007 4454
subst 2415 0 57 31008 14115
mp 2707 4454 4454
intro 31010
intro 31011
mp 2709 4454 31012
intro 31013
dne 31014
mp 2697 4454 4454
intro 31016
intro 31017
mp 2706 31015 31018
intro 31019
dne 31020
mp 1445 31021 4454
mp 2676 31022 4454
subst 320 57 0 31009 31023
intro 31024
mp 2689 4454 4454
intro 31026
intro 31027
mp 2691 4454 31028
intro 31029
dne 31030
mp 2686 4454 4454
intro 31032
intro 31033
mp 2688 31031 31034
intro 31035
dne 31036
mp 2683 4454 4454
intro 31038
intro 31039
mp 2685 31037 31040
intro 31041
dne 31042
mp 2656 31043 4454
mp 2676 31044 4454
mp 231 31025 31045
intro 31046
mp 2670 4454 4454
intro 31048
intro 31049
mp 2672 4454 31050
intro 31051
dne 31052
mp 2667 4454 4454
intro 31054
intro 31055
mp 2669 31053 31056
intro 31057
dne 31058
mp 2664 4454 4454
intro 31060
intro 31061
mp 2666 31059 31062
intro 31063
dne 31064
mp 2660 31065 4454
mp 2656 31066 4454
mp 1445 31047 31067
intro 31068
= 11 466
imp 31070 95
all 31071
imp 31072 95
imp 31073 11214
imp 5121 31074
spec 220 133 4454
spec 31075 57 31076
mp 1443 31077 4454
= 1 133
imp 31079 95
= 5 276
imp 31081 95
all 31082
imp 31083 95
spec 9519 133 9520
spec 103 133 4454
mp 31084 31085 31086
subst 197 1 133 4454 5636
mp 2122 4454 31088
intro 31089
mp 31080 31087 31090
mp 1425 31078 31091
mp 2676 31069 31092
mp 110 4454 31093
intro 31094
mp 2717 4454 4454
intro 31096
intro 31097
mp 2719 31000 31098
intro 31099
dne 31100
mp 2660 31101 4454
mp 2677 31102 4454
subst 2415 0 1 31103 14115
mp 2694 4454 4454
intro 31105
intro 31106
mp 2709 4454 31107
intro 31108
dne 31109
mp 1445 31110 4454
mp 2122 31111 4454
subst 320 1 0 31104 31112
intro 31113
mp 2681 4454 4454
intro 31115
intro 31116
mp 2685 31037 31117
intro 31118
dne 31119
mp 2656 31120 4454
mp 2122 31121 4454
mp 2677 31114 31122
intro 31123
mp 1445 31124 31067
mp 110 4454 31125
intro 31126
mp 2783 31095 31127
intro 31128
dne 31129
intro 31130
= 2643 8
imp 31132 95
all 31133
imp 31134 95
= 11 551
imp 31136 95
all 31137
imp 31138 95
imp 31139 23973
imp 31135 31140
spec 220 276 4454
spec 31141 57 31142
mp 2652 31143 4454
= 1 276
imp 31145 95
= 5 466
imp 31147 95
all 31148
imp 31149 95
spec 9519 276 9520
spec 103 276 4454
mp 31150 31151 31152
subst 197 1 276 4454 5636
mp 2121 4454 31154
intro 31155
mp 31146 31153 31156
mp 2127 31144 31157
mp 2656 31131 31158
mp 110 4454 31159
intro 31160
mp 2704 4454 4454
intro 31162
intro 31163
mp 2706 31015 31164
intro 31165
dne 31166
mp 2701 4454 4454
intro 31168
intro 31169
mp 2703 31167 31170
intro 31171
dne 31172
mp 2657 31173 4454
mp 2676 31174 4454
subst 320 1 0 31104 31175
intro 31176
mp 2679 4454 4454
intro 31178
intro 31179
mp 2688 31031 31180
intro 31181
dne 31182
mp 2121 31183 4454
mp 2676 31184 4454
mp 2677 31177 31185
intro 31186
mp 2662 4454 4454
intro 31188
intro 31189
mp 2666 31059 31190
intro 31191
dne 31192
mp 2660 31193 4454
mp 2121 31194 4454
mp 2657 31187 31195
intro 31196
mp 2676 31197 31092
mp 110 4454 31198
intro 31199
mp 2699 4454 4454
intro 31201
intro 31202
mp 2703 31167 31203
intro 31204
dne 31205
mp 2657 31206 4454
mp 2122 31207 4454
subst 320 57 0 31009 31208
intro 31209
mp 2675 4454 4454
intro 31211
intro 31212
mp 2691 4454 31213
intro 31214
dne 31215
mp 2121 31216 4454
mp 2122 31217 4454
mp 231 31210 31218
intro 31219
mp 2657 31220 31195
mp 110 4454 31221
intro 31222
mp 2783 31200 31223
intro 31224
dne 31225
mp 110 4454 31226
intro 31227
mp 2849 31161 31228
intro 31229
dne 31230
intro 31231
= 4842 8
imp 31233 95
all 31234
imp 31235 95
= 11 603
imp 31237 95
all 31238
imp 31239 95
imp 31240 30427
imp 31236 31241
spec 220 466 4454
spec 31242 57 31243
mp 2647 31244 4454
= 1 466
imp 31246 95
= 5 551
imp 31248 95
all 31249
imp 31250 95
spec 9519 466 9520
spec 103 466 4454
mp 31251 31252 31253
subst 197 1 466 4454 5636
mp 2653 4454 31255
intro 31256
mp 31247 31254 31257
mp 2968 31245 31258
mp 2660 31232 31259
mp 110 4454 31260
intro 31261
mp 2711 4454 4454
intro 31263
intro 31264
mp 2725 4454 31265
intro 31266
dne 31267
mp 2653 31268 4454
mp 231 31269 4454
subst 2415 0 1 31270 14115
subst 320 1 0 31271 31175
intro 31272
mp 231 31273 31045
intro 31274
mp 2659 4454 4454
intro 31276
intro 31277
mp 2669 31053 31278
intro 31279
dne 31280
mp 2653 31281 4454
mp 2656 31282 4454
mp 2657 31275 31283
intro 31284
mp 2676 31285 31092
mp 110 4454 31286
intro 31287
mp 2713 4454 4454
intro 31289
intro 31290
mp 2722 30994 31291
intro 31292
dne 31293
mp 2653 31294 4454
mp 2677 31295 4454
subst 2415 0 57 31296 14115
subst 320 57 0 31297 31208
intro 31298
mp 2677 31299 31122
intro 31300
mp 2657 31301 31283
mp 110 4454 31302
intro 31303
mp 2783 31288 31304
intro 31305
dne 31306
intro 31307
mp 2656 31308 31158
mp 110 4454 31309
intro 31310
subst 320 57 0 31297 31023
intro 31312
mp 2677 31313 31185
intro 31314
mp 2655 4454 4454
intro 31316
intro 31317
mp 2672 4454 31318
intro 31319
dne 31320
mp 2653 31321 4454
mp 2121 31322 4454
mp 1445 31315 31323
intro 31324
mp 2676 31325 31092
mp 110 4454 31326
intro 31327
subst 320 1 0 31271 31112
intro 31329
mp 231 31330 31218
intro 31331
mp 1445 31332 31323
mp 110 4454 31333
intro 31334
mp 2783 31328 31335
intro 31336
dne 31337
mp 110 4454 31338
intro 31339
mp 2849 31311 31340
intro 31341
dne 31342
mp 110 4454 31343
intro 31344
mp 7130 31262 31345
intro 31346
dne 31347
intro 31348
intro 31349
intro 31350
intro 31351
intro 31352
intro 31353
intro 31354
gen 31355
gen 31356
gen 31357
gen 31358
gen 31359
gen 31360
gen 31361
mp 2740 30988 31362
intro 31363
imp 270 2641
all 31365
all 31366
= 10 9
imp 31368 95
all 31369
imp 31370 95
= 10 174
imp 31372 95
all 31373
imp 31374 95
imp 31375 2641
spec 31366 199 4454
spec 31376 0 31377
spec 98 199 4454
mp 31371 31378 31379
gen 31380
intro 31381
all 31376
imp 31366 31383
all 31384
= 10 1
imp 31386 95
all 31387
imp 31388 95
imp 31389 2641
all 31390
ind 31366
spec 187 0 4454
imp 103 192
imp 465 31394
imp 114 16816
imp 1520 31396
all 31397
spec 131 199 4454
spec 31398 1 31399
spec 31395 0 31400
mp 31389 31401 4454
mp 103 31402 9522
mp 186 31393 31403
intro 31404
dne 31405
intro 31406
gen 31407
mp 31391 31392 31408
= 4386 118
imp 31410 95
imp 2420 31411
imp 31412 95
imp 31413 95
all 31414
imp 31415 95
imp 2362 31416
imp 31417 95
imp 30819 31418
imp 31419 95
imp 31420 95
all 31421
imp 3656 95
all 31423
imp 31424 95
spec 1243 8 4454
spec 31425 445 31426
= 118 20
imp 8980 95
all 31429
imp 232 2800
= 1266 466
imp 31432 95
all 31433
imp 31434 95
imp 31435 95
imp 270 31436
imp 31437 95
imp 695 31438
imp 31439 95
imp 31431 31440
imp 31441 95
imp 31442 95
all 31443
imp 31444 95
spec 1281 118 4454
spec 31445 445 31446
= 133 118
= 276 133
= 10482 0
= 14339 276
imp 31451 95
imp 2420 31452
imp 31453 95
imp 31454 95
all 31455
imp 31456 95
imp 2362 31457
imp 31458 95
imp 30902 31459
imp 31460 95
imp 2356 1445
= 4034 466
imp 31463 95
imp 2420 31464
imp 31465 95
imp 31466 95
all 31467
imp 31468 95
imp 2362 31469
imp 31470 95
imp 31462 31471
imp 31472 95
imp 4712 31451
imp 31473 31474
= 14294 551
imp 31476 95
imp 2420 31477
imp 31478 95
imp 31479 95
all 31480
imp 31481 95
imp 2362 31482
imp 31483 95
imp 30807 31484
imp 31485 95
= 4386 466
imp 6834 31487
imp 31486 31488
all 31489
= 1247 603
imp 31491 95
all 31492
imp 31493 95
imp 31494 95
imp 225 31495
imp 31496 95
imp 238 31497
imp 31498 95
imp 3263 31499
imp 31500 95
= 226 551
imp 31501 31502
imp 2505 31503
all 31504
all 31505
spec 1561 133 4454
spec 31506 445 31507
spec 31490 20 31508
spec 31475 0 31509
mp 31461 31510 4454
mp 8980 31511 4454
= 2765 24673
= 244 1447
imp 31514 95
imp 242 31515
imp 31516 95
imp 31517 95
all 31518
imp 31519 95
imp 238 31520
imp 31521 95
imp 233 31522
imp 31523 95
imp 31524 2434
imp 2494 31525
imp 2379 31526
imp 3968 31527
imp 2470 31528
all 31529
all 31530
all 31531
all 31532
all 31533
all 31534
all 31535
= 275 466
imp 31537 95
all 31538
imp 31539 95
imp 2131 2641
spec 31541 118 4454
all 31464
imp 31543 95
= 275 3670
imp 31545 95
all 31546
imp 31547 95
= 1495 9802
imp 31549 95
all 31550
imp 31551 95
+ 9802 0
= 31553 8
imp 31554 95
all 31555
imp 31556 95
imp 31557 24666
imp 31552 31558
= 2153 20
imp 31560 95
all 31561
imp 31562 95
= 2153 8
imp 31564 95
all 31565
imp 31566 95
imp 114 31567
imp 31563 31568
all 31569
spec 131 297 4454
spec 31570 3663 31571
spec 31559 276 31572
s 5229
+ 31574 0
= 31575 3670
imp 31576 95
all 31577
imp 31578 95
= 275 31574
imp 31580 95
all 31581
imp 31582 95
s 5279
= 1495 31584
imp 31585 95
all 31586
imp 31587 95
+ 31584 0
= 31589 8
imp 31590 95
all 31591
imp 31592 95
imp 31593 24666
imp 31588 31594
s 5226
spec 31570 31596 31571
spec 31595 3663 31597
= 297 31596
imp 10311 24666
spec 116 297 4454
spec 31600 31596 31601
= 0 31574
= 31574 0
= 31574 199
refl 31596
law 31606
subst 31605 5226 118 11243 31607
subst 31604 297 4156 24501 31608
subst 31604 4156 10015 24487 31609
subst 31603 31596 10015 31610 31607
subst 10311 10015 31596 31611 24502
mp 31599 31602 31612
mp 31583 31598 31613
= 4034 3670
imp 31615 95
all 31616
imp 31617 95
= 31589 9802
imp 31619 95
all 31620
imp 31621 95
imp 31557 31593
imp 31622 31623
s 5361
+ 31625 0
= 31626 20
imp 31627 95
all 31628
imp 31629 95
= 31626 8
imp 31631 95
all 31632
imp 31633 95
imp 114 31634
imp 31630 31635
all 31636
spec 131 31596 4454
spec 31637 3663 31638
spec 31624 3663 31639
= 134 133
imp 31641 95
all 31642
imp 31643 95
= 31589 1883
imp 31645 95
all 31646
imp 31647 95
imp 5161 31648
imp 1425 31649
imp 2551 31650
s 4069
+ 31652 0
= 31653 1883
imp 31654 95
all 31655
imp 31656 95
imp 114 31657
imp 695 31658
imp 2551 31659
all 31660
= 31653 154
imp 31662 95
all 31663
imp 31664 95
imp 114 31665
imp 695 31666
imp 1310 31667
all 31668
all 31669
spec 1734 57 4454
spec 31670 445 31671
spec 31661 118 31672
spec 31651 118 31673
mp 2551 31674 12145
mp 768 31675 25365
spec 98 118 4454
mp 31644 31676 31677
mp 31579 31640 31678
= 3663 3663
imp 11079 31557
spec 116 3663 4454
spec 31681 3663 31682
refl 3663
law 31684
mp 31680 31683 31685
mp 31618 31679 31686
mp 31579 31614 31687
mp 31548 31573 31688
= 4386 551
imp 31690 95
imp 2420 31691
imp 31692 95
imp 31693 95
all 31694
imp 31695 95
imp 2362 31696
imp 31697 95
imp 30819 31698
imp 31699 95
all 31691
imp 31701 95
imp 31700 31702
all 8669
imp 31704 95
imp 8678 31705
all 31706
spec 1567 276 4454
spec 31707 445 31708
spec 31703 118 31709
mp 31473 31710 4454
mp 31544 31689 31711
mp 31540 4454 31712
intro 31713
subst 3269 118 1 4454 13971
subst 2131 1 118 31715 31157
mp 31540 4454 31716
intro 31717
mp 2784 31714 31718
intro 31719
dne 31720
mp 31540 31542 31721
spec 18359 20 31722
+ 57 2145
= 175 31724
imp 31725 95
all 31726
imp 31727 95
imp 31728 2087
all 31729
all 31730
+ 57 1026
s 31732
* 31733 8
s 31734
= 2092 31735
imp 31736 95
all 31737
imp 31738 95
* 0 31735
+ 31740 603
= 20 31741
imp 31742 95
all 31743
imp 31744 95
imp 31745 95
imp 31739 31746
imp 31747 95
imp 31748 95
imp 31731 31749
imp 31750 95
imp 31751 95
imp 461 31752
imp 31753 95
imp 31754 95
all 31755
imp 31756 95
imp 31757 95
all 31758
imp 31759 95
= 1495 31735
imp 31761 95
all 31762
imp 31763 95
+ 31740 276
= 20 31765
imp 31766 95
all 31767
imp 31768 95
imp 31769 95
imp 31764 31770
imp 31771 95
imp 31772 95
imp 31731 31773
imp 31774 95
imp 31775 95
imp 461 31776
imp 31777 95
imp 31778 95
all 31779
imp 31780 95
imp 31781 95
all 31782
imp 31783 95
imp 31784 2435
imp 2379 31785
imp 2355 31786
imp 31760 31787
all 31788
all 31789
all 31790
all 31791
all 31792
all 31793
all 31794
imp 1879 2087
all 31796
all 31797
= 15222 1884
imp 31799 95
all 31800
imp 31801 95
+ 1889 445
= 20 31803
imp 31804 95
all 31805
imp 31806 95
imp 31807 95
imp 31802 31808
imp 31809 95
imp 31810 95
imp 31798 31811
imp 31812 95
imp 31813 95
imp 461 31814
imp 31815 95
imp 31816 95
all 31817
imp 31818 95
imp 31819 95
all 31820
imp 31821 95
imp 2356 2122
= 31553 551
imp 31824 95
imp 2420 31825
imp 31826 95
imp 31827 95
all 31828
imp 31829 95
imp 2362 31830
imp 31831 95
imp 31823 31832
imp 31833 95
imp 31487 95
imp 2420 31835
imp 31836 95
imp 31837 95
all 31838
imp 31839 95
imp 2362 31840
imp 31841 95
imp 30819 31842
imp 31843 95
imp 27394 2434
imp 31784 31845
imp 2379 31846
imp 19591 31847
imp 31760 31848
all 31849
all 31850
all 31851
all 31852
all 31853
all 31854
all 31855
imp 31856 18358
imp 31844 31857
imp 31834 31858
imp 31822 31859
= 14294 603
imp 31861 95
imp 2420 31862
imp 31863 95
imp 31864 95
all 31865
imp 31866 95
imp 2362 31867
imp 31868 95
imp 30807 31869
imp 31870 95
= 244 3052
imp 31872 95
imp 242 31873
imp 31874 95
imp 31875 95
all 31876
imp 31877 95
imp 238 31878
imp 31879 95
imp 233 31880
imp 31881 95
imp 31882 2434
imp 31784 31883
imp 2379 31884
imp 19690 31885
imp 31760 31886
all 31887
all 31888
all 31889
all 31890
all 31891
all 31892
all 31893
imp 31894 2517
imp 31700 31895
imp 31871 31896
imp 31822 31897
all 31898
= 1495 1884
imp 31900 95
all 31901
imp 31902 95
+ 1889 276
= 20 31904
imp 31905 95
all 31906
imp 31907 95
imp 31908 95
imp 31903 31909
imp 31910 95
imp 31911 95
imp 31798 31912
imp 31913 95
imp 31914 95
imp 461 31915
imp 31916 95
imp 31917 95
all 31918
imp 31919 95
imp 31920 95
all 31921
imp 31922 95
= 333 603
imp 31924 95
imp 242 31925
imp 31926 95
imp 31927 95
all 31928
imp 31929 95
imp 238 31930
imp 31931 95
imp 332 31932
imp 31933 95
= 2133 3376
imp 31935 95
imp 2131 31936
imp 31937 95
imp 31938 95
all 31939
imp 31940 95
imp 2127 31941
imp 31942 95
imp 2123 31943
imp 31944 95
= 244 2306
imp 31946 95
imp 242 31947
imp 31948 95
imp 31949 95
all 31950
imp 31951 95
imp 238 31952
imp 31953 95
imp 233 31954
imp 31955 95
imp 31956 2434
imp 31784 31957
imp 2379 31958
imp 31945 31959
imp 31760 31960
all 31961
all 31962
all 31963
all 31964
all 31965
all 31966
all 31967
imp 31968 2517
imp 31934 31969
imp 27897 31970
imp 31923 31971
all 31972
all 31973
= 333 1026
imp 31975 95
imp 242 31976
imp 31977 95
imp 31978 95
all 31979
imp 31980 95
imp 238 31981
imp 31982 95
imp 332 31983
imp 31984 95
= 2133 3372
imp 31986 95
imp 2131 31987
imp 31988 95
imp 31989 95
all 31990
imp 31991 95
imp 2127 31992
imp 31993 95
imp 2123 31994
imp 31995 95
= 244 3376
imp 31997 95
imp 242 31998
imp 31999 95
imp 32000 95
all 32001
imp 32002 95
imp 238 32003
imp 32004 95
imp 233 32005
imp 32006 95
imp 32007 2434
imp 2403 32008
imp 2379 32009
imp 31996 32010
imp 2344 32011
all 32012
all 32013
all 32014
all 32015
all 32016
all 32017
all 32018
imp 32019 2517
imp 31985 32020
imp 31524 32021
imp 2283 32022
all 32023
all 32024
all 32025
= 244 2145
imp 32027 95
imp 242 32028
imp 32029 95
imp 32030 95
all 32031
imp 32032 95
imp 238 32033
imp 32034 95
imp 233 32035
imp 32036 95
= 2133 3380
imp 32038 95
imp 2131 32039
imp 32040 95
imp 32041 95
all 32042
imp 32043 95
imp 2127 32044
imp 32045 95
imp 2123 32046
imp 32047 95
imp 32048 2437
imp 2344 32049
all 32050
all 32051
all 32052
all 32053
all 32054
all 32055
all 32056
imp 32057 2517
imp 2305 32058
imp 32037 32059
imp 2283 32060
all 32061
all 32062
all 32063
all 32064
spec 2526 276 4454
spec 32065 133 32066
spec 32026 57 32067
spec 31974 445 32068
spec 31899 118 32069
spec 31860 20 32070
spec 1909 445 4454
mp 31822 32071 32072
mp 31473 32073 4454
mp 31461 32074 4454
imp 2494 31845
imp 2379 32076
imp 19591 32077
imp 2470 32078
all 32079
all 32080
all 32081
all 32082
all 32083
all 32084
spec 32085 234 4454
gen 32086
mp 31795 32075 32087
mp 31536 31723 32088
subst 3269 118 20 32089 13971
= 14339 24673
= 26809 276
imp 32092 95
imp 3302 32093
imp 32094 95
imp 32095 95
all 32096
imp 32097 95
imp 3298 32098
imp 32099 95
imp 26808 32100
imp 32101 95
= 26878 466
imp 32103 95
imp 3302 32104
imp 32105 95
imp 32106 95
all 32107
imp 32108 95
imp 3298 32109
imp 32110 95
imp 26877 32111
imp 32112 95
imp 3293 2653
+ 22900 0
= 32115 551
imp 32116 95
imp 3302 32117
imp 32118 95
imp 32119 95
all 32120
imp 32121 95
imp 3298 32122
imp 32123 95
imp 32114 32124
imp 32125 95
imp 4712 320
imp 32113 32127
imp 26586 32128
imp 9266 32129
imp 32126 32130
imp 26586 32131
imp 3293 4595
+ 27149 0
= 32134 603
imp 32135 95
imp 3302 32136
imp 32137 95
imp 32138 95
all 32139
imp 32140 95
imp 3298 32141
imp 32142 95
imp 32133 32143
imp 32144 95
= 118 551
imp 2356 32146
= 2368 603
imp 32148 95
all 32149
imp 32150 95
imp 32151 95
imp 2366 32152
imp 32153 95
imp 2362 32154
imp 32155 95
imp 32147 32156
imp 32157 95
= 25553 551
imp 32159 95
imp 3302 32160
imp 32161 95
imp 32162 95
all 32163
imp 32164 95
imp 3298 32165
imp 32166 95
imp 25552 32167
imp 32168 95
imp 32169 2434
imp 26586 32170
imp 32158 32171
imp 32145 32172
imp 26586 32173
all 32174
imp 3293 2741
+ 27152 0
= 32177 1026
imp 32178 95
imp 3302 32179
imp 32180 95
imp 32181 95
all 32182
imp 32183 95
imp 3298 32184
imp 32185 95
imp 32176 32186
imp 32187 95
= 133 603
imp 2356 32189
= 5125 1026
imp 32191 95
all 32192
imp 32193 95
imp 32194 95
imp 5113 32195
imp 32196 95
imp 2362 32197
imp 32198 95
imp 32190 32199
imp 32200 95
imp 2432 10965
imp 2505 32202
imp 3556 32203
imp 32201 32204
imp 32188 32205
imp 26586 32206
all 32207
all 32208
imp 3556 27898
imp 26533 32210
imp 26547 32211
imp 26586 32212
all 32213
all 32214
all 32215
= 26809 2145
imp 32217 95
imp 3302 32218
imp 32219 95
imp 32220 95
all 32221
imp 32222 95
imp 3298 32223
imp 32224 95
imp 26808 32225
imp 32226 95
imp 3556 31525
imp 2379 32228
imp 32227 32229
imp 26586 32230
all 32231
all 32232
all 32233
all 32234
imp 32037 2434
imp 3556 32236
imp 2379 32237
imp 18349 32238
imp 3521 32239
all 32240
all 32241
all 32242
all 32243
all 32244
imp 2494 2435
imp 2379 32246
imp 2355 32247
imp 2470 32248
all 32249
all 32250
all 32251
all 32252
all 32253
all 32254
spec 32255 1 4454
spec 32245 57 32256
spec 32235 276 32257
spec 32216 8 32258
spec 32209 57 32259
spec 32175 133 32260
spec 32132 0 32261
mp 26586 32262 27017
= 11097 276
imp 32264 95
imp 3298 32265
imp 32266 95
imp 32106 32126
= 3303 551
imp 32269 95
imp 3302 32270
imp 32271 95
= 25553 603
imp 32273 95
imp 3302 32274
imp 32275 95
imp 32276 95
all 32277
imp 32278 95
imp 3298 32279
imp 32280 95
imp 25552 32281
imp 32282 95
imp 32272 32283
all 32284
imp 8671 27897
all 32286
all 32287
spec 259 276 4454
spec 32288 57 32289
spec 32285 276 32290
spec 32268 1 32291
= 11108 0
+ 276 1
add0 276
law 32295
= 11108 2
spec 62 276 4454
refl 11097
law 32299
subst 32297 5279 276 32298 32300
subst 32293 32294 276 32296 32301
mp 32264 27060 32302
intro 32303
mp 32267 32292 32304
mp 32113 32263 32305
mp 9142 32306 4454
mp 26586 32307 27017
= 11087 133
imp 32309 95
imp 3298 32310
imp 32311 95
imp 32095 32113
= 3303 466
imp 32314 95
imp 3302 32315
imp 32316 95
imp 32317 32169
all 32318
imp 31502 95
imp 225 32320
imp 32321 95
imp 32322 2505
all 32323
all 32324
spec 259 133 4454
spec 32325 57 32326
spec 32319 133 32327
spec 32313 1 32328
= 11097 0
add0 133
law 32331
= 11097 2
spec 62 133 4454
refl 11087
law 32335
subst 32333 5229 133 32334 32336
subst 32330 24490 133 32332 32337
mp 32309 27060 32338
intro 32339
mp 32312 32329 32340
mp 32102 32308 32341
mp 8980 32342 4454
subst 1264 8 0 32343 13921
refl 14294
law 32345
subst 32091 0 8 32344 32346
subst 31513 20 118 32090 32347
subst 31450 14294 133 31512 32348
= 0 10482
imp 6834 31463
imp 31834 32351
imp 5844 31690
imp 31871 32353
all 32354
imp 231 2785
= 1247 1026
imp 32357 95
all 32358
imp 32359 95
imp 32360 95
imp 225 32361
imp 32362 95
imp 238 32363
imp 32364 95
imp 32356 32365
imp 32366 95
imp 32367 8668
imp 27897 32368
all 32369
all 32370
spec 1561 276 4454
spec 32371 445 32372
spec 32355 118 32373
spec 32352 8 32374
mp 31473 32375 4454
mp 9142 32376 4454
refl 24673
law 32378
subst 32350 24673 276 32377 32379
subst 23973 24673 133 32349 32380
mp 31449 4454 32381
intro 32382
gen 32383
mp 31430 31447 32384
intro 32385
dne 32386
mp 31448 4454 32387
intro 32388
gen 32389
mp 31430 31447 32390
intro 32391
dne 32392
mp 31428 4454 32393
intro 32394
gen 32395
mp 31422 31427 32396
intro 32397
dne 32398
mp 40 4454 32399
intro 32400
gen 32401
mp 31422 31427 32402
intro 32403
dne 32404
mp 110 4454 32405
intro 32406
spec 2638 0 4454
subst 27909 8 1 4454 4454
mp 2636 32408 32409
subst 320 1 0 32410 4454
mp 110 4454 32411
intro 32412
mp 2542 32407 32413
intro 32414
dne 32415
intro 32416
gen 32417
intro 32418
imp 242 2641
spec 32420 0 4454
imp 127 192
imp 1043 32422
spec 31398 8 31399
spec 32423 20 32424
mp 270 32425 4454
spec 22016 20 22017
mp 354 32427 4454
mp 783 32426 32428
mp 225 32421 32429
intro 32430
gen 32431
mp 31366 32419 32432
intro 32433
gen 32434
intro 32435
gen 32436
mp 31385 31409 32437
mp 31367 31382 32438
mp 2642 31364 32439
intro 32440
= 175 1026
imp 32442 95
all 32443
imp 32444 95
imp 32445 2087
all 32446
all 32447
* 1911 8
s 32449
= 298 32450
imp 32451 95
all 32452
imp 32453 95
* 0 32450
+ 32455 118
= 20 32456
imp 32457 95
all 32458
imp 32459 95
imp 32460 95
imp 32454 32461
imp 32462 95
imp 32463 95
imp 32448 32464
imp 32465 95
imp 32466 95
imp 461 32467
imp 32468 95
imp 32469 95
all 32470
imp 32471 95
imp 32472 95
all 32473
imp 32474 95
imp 32475 95
all 32476
spec 20299 118 20300
spec 27927 0 27928
spec 30831 0 30832
= 244 1
imp 32481 95
imp 242 32482
imp 32483 95
imp 32484 95
all 32485
imp 32486 95
imp 238 32487
imp 32488 95
imp 233 32489
imp 32490 95
= 314 1
imp 32492 95
imp 312 32493
imp 32494 95
imp 32495 95
all 32496
imp 32497 95
imp 768 32498
imp 32499 95
imp 6605 32500
imp 32501 95
imp 32502 197
spec 1874 20 4454
spec 32503 8 32504
mp 32491 32505 4454
subst 25551 8 1 32506 4454
mp 30830 32480 32507
= 2153 2095
imp 32509 95
all 32510
imp 32511 95
+ 2100 466
= 20 32513
imp 32514 95
all 32515
imp 32516 95
imp 32517 95
imp 32512 32518
imp 32519 95
imp 32520 95
imp 2090 32521
imp 32522 95
imp 32523 95
imp 461 32524
imp 32525 95
imp 32526 95
all 32527
imp 32528 95
imp 32529 95
all 32530
imp 32531 95
= 2182 1
imp 32533 95
imp 312 32534
imp 32535 95
imp 32536 95
all 32537
imp 32538 95
imp 768 32539
imp 32540 95
imp 1446 32541
imp 32542 95
imp 4712 110
imp 8998 32544
imp 2963 32545
imp 8741 32546
imp 32543 32547
imp 32532 32548
= 8886 1
imp 32550 95
imp 8885 32551
imp 32552 95
imp 32553 95
all 32554
imp 32555 95
imp 1425 32556
imp 32557 95
imp 8881 32558
imp 32559 95
= 23900 1447
imp 32561 95
imp 4604 32562
imp 32563 95
imp 32564 95
all 32565
imp 32566 95
imp 4600 32567
imp 32568 95
imp 23899 32569
imp 32570 95
imp 2432 320
imp 32571 32572
imp 9031 32573
imp 8796 32574
imp 32560 32575
imp 28601 32576
all 32577
= 1495 9078
imp 32579 95
all 32580
imp 32581 95
+ 9083 276
= 20 32583
imp 32584 95
all 32585
imp 32586 95
imp 32587 95
imp 32582 32588
imp 32589 95
imp 32590 95
imp 9075 32591
imp 32592 95
imp 32593 95
imp 461 32594
imp 32595 95
imp 32596 95
all 32597
imp 32598 95
imp 32599 95
all 32600
imp 32601 95
imp 32602 32236
imp 2379 32603
imp 2627 32604
imp 28625 32605
all 32606
all 32607
= 2974 1
imp 32609 95
imp 2972 32610
imp 32611 95
imp 32612 95
all 32613
imp 32614 95
imp 2968 32615
imp 32616 95
imp 2964 32617
imp 32618 95
= 1495 9186
imp 32620 95
all 32621
imp 32622 95
+ 9191 276
= 20 32624
imp 32625 95
all 32626
imp 32627 95
imp 32628 95
imp 32623 32629
imp 32630 95
imp 32631 95
imp 9183 32632
imp 32633 95
imp 32634 95
imp 461 32635
imp 32636 95
imp 32637 95
all 32638
imp 32639 95
imp 32640 95
all 32641
imp 32642 95
imp 32643 2435
imp 29644 32644
imp 32619 32645
imp 30378 32646
all 32647
all 32648
all 32649
= 9034 1
imp 32651 95
imp 4604 32652
imp 32653 95
imp 32654 95
all 32655
imp 32656 95
imp 4600 32657
imp 32658 95
imp 9032 32659
imp 32660 95
= 1495 9307
imp 32662 95
all 32663
imp 32664 95
+ 9312 276
= 20 32666
imp 32667 95
all 32668
imp 32669 95
imp 32670 95
imp 32665 32671
imp 32672 95
imp 32673 95
imp 9304 32674
imp 32675 95
imp 32676 95
imp 461 32677
imp 32678 95
imp 32679 95
all 32680
imp 32681 95
imp 32682 95
all 32683
imp 32684 95
imp 32685 31845
imp 2379 32686
imp 32661 32687
imp 30402 32688
all 32689
all 32690
all 32691
all 32692
= 2092 9392
imp 32694 95
all 32695
imp 32696 95
+ 9397 603
= 20 32698
imp 32699 95
all 32700
imp 32701 95
imp 32702 95
imp 32697 32703
imp 32704 95
imp 32705 95
imp 9390 32706
imp 32707 95
imp 32708 95
imp 461 32709
imp 32710 95
imp 32711 95
all 32712
imp 32713 95
imp 32714 95
all 32715
imp 32716 95
= 1495 9392
imp 32718 95
all 32719
imp 32720 95
+ 9397 276
= 20 32722
imp 32723 95
all 32724
imp 32725 95
imp 32726 95
imp 32721 32727
imp 32728 95
imp 32729 95
imp 9390 32730
imp 32731 95
imp 32732 95
imp 461 32733
imp 32734 95
imp 32735 95
all 32736
imp 32737 95
imp 32738 95
all 32739
imp 32740 95
imp 32741 31883
imp 2379 32742
imp 2627 32743
imp 32717 32744
all 32745
all 32746
all 32747
all 32748
all 32749
imp 2494 31957
imp 2379 32751
imp 2627 32752
imp 2470 32753
all 32754
all 32755
all 32756
all 32757
all 32758
all 32759
spec 32760 466 4454
spec 32750 20 32761
spec 32693 8 32762
spec 32650 0 32763
spec 32608 276 32764
spec 32578 133 32765
spec 32549 118 32766
mp 2494 32767 4454
mp 32491 32768 4454
mp 2432 32769 4454
mp 2470 32770 4454
mp 8968 32771 4454
mp 2379 32772 4454
subst 2415 0 118 32773 14115
subst 10965 0 1 32508 32774
mp 1445 4454 32775
intro 32776
gen 32777
mp 8685 8687 32778
intro 32779
dne 32780
mp 231 4454 32781
intro 32782
gen 32783
mp 27926 32479 32784
intro 32785
dne 32786
mp 232 4454 32787
intro 32788
gen 32789
mp 32477 32478 32790
intro 32791
dne 32792
intro 32793
intro 32794
intro 32795
gen 32796
gen 32797
gen 32798
gen 32799
mp 2614 8654 32800
subst 2415 0 1 32801 14115
intro 32802
gen 32803
mp 2639 32441 32804
intro 32805
imp 2586 95
all 32807
imp 32808 95
spec 1846 445 4454
spec 32809 0 32810
spec 20299 0 20300
= 226 276
imp 32813 95
imp 225 32814
imp 32815 95
imp 32816 95
all 32817
imp 32818 95
imp 695 32819
imp 32820 95
imp 1235 32821
imp 32822 95
imp 32823 95
all 32824
imp 32825 95
spec 1243 20 4454
spec 32826 0 32827
= 2153 32450
imp 32829 95
all 32830
imp 32831 95
+ 32455 466
= 20 32833
imp 32834 95
all 32835
imp 32836 95
imp 32837 95
imp 32832 32838
imp 32839 95
imp 32840 95
imp 32448 32841
imp 32842 95
imp 32843 95
imp 461 32844
imp 32845 95
imp 32846 95
all 32847
imp 32848 95
imp 32849 95
all 32850
imp 32851 95
= 2182 466
imp 32853 95
imp 312 32854
imp 32855 95
imp 32856 95
all 32857
imp 32858 95
imp 768 32859
imp 32860 95
imp 1446 32861
imp 32862 95
imp 23842 514
imp 32863 32864
imp 32852 32865
= 8899 551
imp 32867 95
imp 8885 32868
imp 32869 95
imp 32870 95
all 32871
imp 32872 95
imp 1425 32873
imp 32874 95
imp 2693 32875
imp 32876 95
imp 32877 2598
imp 8944 32878
all 32879
imp 2505 2598
imp 2494 32881
all 32882
all 32883
imp 2546 1445
= 2153 2072
imp 32886 95
all 32887
imp 32888 95
imp 32889 95
imp 31073 32890
imp 32891 95
imp 32892 95
imp 32475 32893
imp 32894 95
imp 32895 95
all 32896
imp 32897 95
imp 1425 32898
imp 2551 32899
imp 32900 95
imp 8881 32901
imp 32902 95
imp 32903 95
imp 32885 32904
imp 32905 95
imp 2121 197
= 5329 2072
imp 32908 95
all 32909
imp 32910 95
imp 32911 95
imp 31139 32912
imp 32913 95
imp 32914 95
imp 2565 32915
imp 32916 95
imp 32917 95
all 32918
imp 32919 95
imp 2127 32920
imp 2551 32921
imp 32922 95
imp 32907 32923
imp 32924 95
imp 32925 95
imp 2547 32926
imp 32927 95
imp 27897 2598
imp 2283 32929
all 32930
all 32931
all 32932
imp 32928 32933
imp 2849 32934
spec 2606 133 4454
spec 32935 118 32936
mp 2783 32937 4454
mp 32906 32938 4454
spec 32884 20 32939
spec 32880 8 32940
spec 32866 0 32941
mp 2283 32942 4454
mp 2597 32943 4454
mp 2432 32944 4454
imp 23842 197
imp 32863 32946
imp 32852 32947
imp 32877 2608
imp 8944 32949
all 32950
imp 2505 2608
imp 2494 32952
all 32953
all 32954
imp 27897 2608
imp 2283 32956
all 32957
all 32958
all 32959
spec 32960 118 4454
spec 32955 20 32961
spec 32951 8 32962
spec 32948 0 32963
mp 2283 32964 4454
mp 2597 32965 4454
mp 2432 32966 4454
subst 2415 0 1 32967 14115
subst 2637 0 57 32945 32968
mp 14123 14758 32969
mp 95 4454 32970
intro 32971
gen 32972
mp 8685 8687 32973
intro 32974
dne 32975
mp 95 4454 32976
intro 32977
gen 32978
mp 31424 32828 32979
intro 32980
dne 32981
mp 95 4454 32982
intro 32983
gen 32984
mp 20298 32812 32985
intro 32986
dne 32987
mp 95 4454 32988
intro 32989
gen 32990
mp 32808 32811 32991
intro 32992
dne 32993
intro 32994
dne 32995
intro 32996
gen 32997
mp 2616 32806 32998
intro 32999
spec 2540 0 4454
spec 15819 57 15820
imp 1644 95
imp 1767 95
imp 33004 1810
spec 1305 57 4454
spec 33005 8 33006
= 1495 276
imp 33008 95
all 33009
imp 33010 95
spec 187 133 4454
= 12159 276
imp 33013 95
all 33014
imp 33015 95
= 1495 4406
imp 33017 95
all 33018
imp 33019 95
= 2153 4388
imp 33021 95
all 33022
imp 33023 95
imp 12168 31567
imp 33024 33025
= 5329 20
imp 33027 95
all 33028
imp 33029 95
= 5329 8
imp 33031 95
all 33032
imp 33033 95
imp 114 33034
imp 33030 33035
all 33036
spec 131 274 4454
spec 33037 9686 33038
spec 33026 133 33039
subst 24073 9686 13974 24012 24010
subst 12826 13974 9686 33041 14078
= 175 2091
imp 33043 95
all 33044
imp 33045 95
imp 33046 2087
all 33047
all 33048
s 9708
+ 33050 0
s 546
* 33052 8
s 33053
= 33051 33054
imp 33055 95
all 33056
imp 33057 95
* 0 33054
+ 33059 9708
= 20 33060
imp 33061 95
all 33062
imp 33063 95
imp 33064 95
imp 33058 33065
imp 33066 95
imp 33067 95
imp 33049 33068
imp 33069 95
imp 33070 95
imp 461 33071
imp 33072 95
imp 33073 95
all 33074
imp 33075 95
imp 33076 95
all 33077
imp 33078 95
= 275 274
imp 33080 95
all 33081
imp 33082 95
imp 2546 2122
= 298 8919
imp 33085 95
all 33086
imp 33087 95
+ 8924 118
= 20 33089
imp 33090 95
all 33091
imp 33092 95
imp 33093 95
imp 33088 33094
imp 33095 95
imp 33096 95
imp 8917 33097
imp 33098 95
imp 33099 95
imp 461 33100
imp 33101 95
imp 33102 95
all 33103
imp 33104 95
imp 33105 95
all 33106
imp 33107 95
imp 33108 32915
imp 33109 95
imp 33110 95
all 33111
imp 33112 95
imp 2127 33113
imp 2551 33114
imp 33115 95
imp 2123 33116
imp 33117 95
imp 33118 95
imp 33084 33119
imp 33120 95
= 1495 277
imp 33122 95
all 33123
imp 33124 95
= 175 2154
imp 33126 95
all 33127
imp 33128 95
imp 33129 2087
all 33130
all 33131
s 1911
* 33133 8
s 33134
= 298 33135
imp 33136 95
all 33137
imp 33138 95
* 0 33135
+ 33140 118
= 20 33141
imp 33142 95
all 33143
imp 33144 95
imp 33145 95
imp 33139 33146
imp 33147 95
imp 33148 95
imp 33132 33149
imp 33150 95
imp 33151 95
imp 461 33152
imp 33153 95
imp 33154 95
all 33155
imp 33156 95
imp 33157 95
all 33158
imp 33159 95
imp 33160 31567
imp 33125 33161
imp 33121 33162
imp 2551 33163
imp 2546 2121
= 298 2156
imp 33166 95
all 33167
imp 33168 95
+ 2161 118
= 20 33170
imp 33171 95
all 33172
imp 33173 95
imp 33174 95
imp 33169 33175
imp 33176 95
imp 33177 95
imp 2152 33178
imp 33179 95
imp 33180 95
imp 461 33181
imp 33182 95
imp 33183 95
all 33184
imp 33185 95
imp 33186 95
all 33187
imp 33188 95
= 2092 2072
imp 33190 95
all 33191
imp 33192 95
imp 33193 95
imp 31240 33194
imp 33195 95
imp 33196 95
imp 33189 33197
imp 33198 95
imp 33199 95
all 33200
imp 33201 95
imp 2968 33202
imp 2551 33203
imp 33204 95
imp 2964 33205
imp 33206 95
imp 33207 95
imp 33165 33208
imp 33209 95
imp 2565 33034
imp 31563 33211
imp 33210 33212
imp 2551 33213
all 33214
imp 2546 231
imp 4595 231
imp 2259 1479
imp 33218 95
imp 33219 95
imp 461 33220
imp 33221 95
imp 33222 95
all 33223
imp 33224 95
imp 33225 95
all 33226
imp 33227 95
= 11 1026
imp 33229 95
all 33230
imp 33231 95
= 2939 2072
imp 33233 95
all 33234
imp 33235 95
imp 33236 95
imp 33232 33237
imp 33238 95
imp 33239 95
imp 33228 33240
imp 33241 95
imp 33242 95
all 33243
imp 33244 95
imp 4600 33245
imp 2551 33246
imp 33247 95
imp 33217 33248
imp 33249 95
imp 33250 95
imp 33216 33251
imp 33252 95
= 2092 8
imp 33254 95
all 33255
imp 33256 95
imp 2565 33257
imp 1520 33258
imp 33253 33259
imp 2551 33260
all 33261
all 33262
= 1495 2072
imp 33264 95
all 33265
imp 33266 95
imp 33267 95
imp 1494 33268
imp 33269 95
imp 33270 95
imp 33228 33271
imp 33272 95
imp 33273 95
all 33274
imp 33275 95
imp 768 33276
imp 2551 33277
imp 33278 95
imp 1446 33279
imp 33280 95
imp 33281 95
imp 33216 33282
imp 33283 95
imp 2565 1524
imp 1520 33285
imp 33284 33286
imp 2551 33287
all 33288
all 33289
all 33290
spec 1548 445 4454
spec 33291 133 33292
spec 33263 118 33293
spec 33215 297 33294
spec 33164 9686 33295
mp 2551 33296 12145
mp 32906 33297 4454
spec 98 297 4454
mp 33083 33298 33299
s 4406
+ 33301 0
= 33302 33135
imp 33303 95
all 33304
imp 33305 95
+ 33140 4406
= 20 33307
imp 33308 95
all 33309
imp 33310 95
imp 33311 95
imp 33306 33312
imp 33313 95
imp 33314 95
imp 33132 33315
imp 33316 95
imp 33317 95
imp 461 33318
imp 33319 95
imp 33320 95
all 33321
imp 33322 95
imp 33323 95
all 33324
imp 33325 95
imp 32475 33326
imp 550 2087
all 33328
all 33329
= 33302 573
imp 33331 95
all 33332
imp 33333 95
+ 578 4406
= 20 33335
imp 33336 95
all 33337
imp 33338 95
imp 33339 95
imp 33334 33340
imp 33341 95
imp 33342 95
imp 33330 33343
imp 33344 95
imp 33345 95
imp 461 33346
imp 33347 95
imp 33348 95
all 33349
imp 33350 95
imp 33351 95
all 33352
imp 33353 95
imp 2565 33354
all 33355
spec 1105 445 4454
spec 33356 118 33357
spec 33327 20 33358
mp 2283 33359 4454
mp 33079 33300 33360
subst 31567 9686 3321 24013 33361
subst 31567 3321 9686 33042 33362
mp 33020 33040 33363
imp 1644 33016
imp 33016 1644
imp 33366 95
imp 33365 33367
= 314 466
imp 33369 95
all 33370
imp 33371 95
imp 730 33372
imp 33372 730
imp 33374 95
imp 33373 33375
imp 33376 95
imp 32863 33377
imp 768 33378
+ 13775 0
= 33380 551
imp 33381 95
all 33382
imp 33383 95
imp 210 33384
imp 33384 210
imp 33386 95
imp 33385 33387
imp 33388 95
imp 32877 33389
imp 1425 33390
all 33391
all 31925
imp 33393 95
imp 210 33394
imp 33394 210
imp 33396 95
imp 33395 33397
imp 33398 95
imp 2505 33399
imp 238 33400
all 33401
all 33402
spec 1606 133 4454
spec 33403 20 33404
spec 33392 8 33405
spec 33379 445 33406
imp 32475 264
spec 23211 118 23213
spec 33408 20 33409
mp 2283 33410 4454
mp 238 33407 33411
mp 2597 33412 4454
mp 33365 4454 4454
intro 33414
intro 33415
mp 33368 33413 33416
intro 33417
dne 33418
mp 1644 33419 4454
mp 33016 33364 33420
mp 33011 33012 33421
intro 33422
mp 33003 33007 33423
mp 1637 33002 33424
+ 23981 0
= 33426 276
imp 33427 95
all 33428
imp 33429 95
imp 695 33430
imp 33430 695
imp 33432 95
imp 33431 33433
spec 33379 57 33406
mp 238 33435 33411
mp 2597 33436 4454
mp 33432 4454 4454
intro 33438
intro 33439
mp 33434 33437 33440
intro 33441
dne 33442
= 119 276
imp 33444 95
all 33445
imp 33446 95
= 33426 118
imp 33448 95
all 33449
imp 33450 95
* 133 57
+ 33452 0
= 33453 133
imp 33454 95
all 33455
imp 33456 95
= 33453 8
imp 33458 95
all 33459
imp 33460 95
imp 940 33461
imp 33457 33462
* 276 57
+ 33464 0
= 33465 20
imp 33466 95
all 33467
imp 33468 95
= 33465 8
imp 33470 95
all 33471
imp 33472 95
imp 114 33473
imp 33469 33474
all 33475
spec 131 23979 4454
spec 33476 20 33477
spec 33463 133 33478
= 23979 20
= 23981 0
imp 33481 33461
spec 116 23979 4454
spec 33482 20 33483
mp 33480 33484 23987
mp 33451 33479 33485
= 1439 276
imp 33487 95
all 33488
imp 33489 95
= 134 466
imp 33491 95
all 33492
imp 33493 95
imp 5121 940
imp 33494 33495
= 1439 20
imp 33497 95
all 33498
imp 33499 95
imp 114 5161
imp 33500 33501
all 33502
spec 131 20 4454
spec 33503 133 33504
spec 33496 133 33505
imp 32475 31073
imp 33490 33507
imp 33121 33508
imp 2127 33509
= 28 466
imp 33511 95
all 33512
imp 33513 95
imp 2565 31139
imp 33514 33515
imp 33210 33516
imp 2968 33517
all 33518
imp 2565 31240
imp 783 33520
imp 33253 33521
imp 4600 33522
all 33523
all 33524
imp 2565 772
imp 783 33526
imp 33284 33527
imp 768 33528
all 33529
all 33530
all 33531
spec 1632 445 4454
spec 33532 133 33533
spec 33525 118 33534
spec 33519 118 33535
spec 33510 20 33536
mp 1425 33537 31091
mp 32906 33538 4454
mp 31644 33539 31677
mp 2283 33540 4454
mp 33447 33506 33541
= 133 133
imp 11214 5121
spec 116 133 4454
spec 33544 133 33545
refl 133
law 33547
mp 33543 33546 33548
mp 33490 33542 33549
mp 33447 33486 33550
mp 33430 33443 33551
mp 695 33425 33552
subst 25551 8 57 33553 4454
mp 2539 33001 33554
intro 33555
intro 33556
intro 33557
gen 33558
gen 33559
gen 33560
intro 33561
intro 33562
gen 33563
gen 33564
mp 2607 33000 33565
intro 33566
imp 2356 8403
= 4206 57
imp 33569 95
all 33570
imp 33571 95
imp 33572 95
imp 2551 33573
imp 33574 95
imp 2362 33575
imp 33576 95
imp 33568 33577
imp 33578 95
imp 2356 2695
= 2765 57
imp 33581 95
all 33582
imp 33583 95
imp 33584 95
imp 2764 33585
imp 33586 95
imp 2362 33587
imp 33588 95
imp 33580 33589
imp 33590 95
imp 2539 110
imp 33591 33592
all 33593
imp 231 2695
= 1285 57
imp 33596 95
all 33597
imp 33598 95
imp 33599 95
imp 1043 33600
imp 33601 95
imp 238 33602
imp 33603 95
imp 33595 33604
imp 33605 95
= 1247 57
imp 33607 95
all 33608
imp 33609 95
imp 33610 95
imp 225 33611
imp 33612 95
imp 238 33613
imp 33614 95
imp 2714 33615
imp 33616 95
imp 33617 110
imp 33606 33618
all 33619
all 33620
spec 1301 57 4454
spec 33621 445 33622
spec 33594 0 33623
spec 33593 57 33624
mp 2539 33625 4454
= 14149 57
imp 33627 95
imp 2551 33628
imp 33629 95
+ 10498 0
= 33631 57
imp 33632 95
imp 2420 33633
imp 33634 95
imp 33635 2539
= 4386 57
imp 33637 95
imp 2420 33638
imp 33639 95
imp 33640 2539
all 33641
= 226 57
imp 33643 95
imp 225 33644
imp 33645 95
imp 33646 33617
all 33647
all 33648
spec 1262 57 4454
spec 33649 445 33650
spec 33642 1 33651
spec 33636 57 33652
= 446 9
imp 33654 95
all 33655
imp 33656 95
imp 264 33657
spec 181 57 4454
spec 33658 57 33659
mp 3298 33660 14696
mp 2551 4454 33661
mp 33627 33662 14737
intro 33663
mp 33630 33653 33664
mp 33579 33626 33665
intro 33666
gen 33667
mp 2541 33567 33668
intro 33669
+ 3376 2067
= 175 33671
imp 33672 95
all 33673
imp 33674 95
imp 33675 2087
all 33676
all 33677
+ 3052 1447
s 33679
* 33680 8
s 33681
= 298 33682
imp 33683 95
all 33684
imp 33685 95
* 0 33682
+ 33687 118
= 20 33688
imp 33689 95
all 33690
imp 33691 95
imp 33692 95
imp 33686 33693
imp 33694 95
imp 33695 95
imp 33678 33696
imp 33697 95
imp 33698 95
imp 461 33699
imp 33700 95
imp 33701 95
all 33702
imp 33703 95
imp 33704 95
all 33705
imp 33706 95
imp 33707 95
all 33708
+ 1447 466
spec 20299 33710 20300
= 226 2306
imp 33712 95
imp 225 33713
imp 33714 95
imp 33715 95
all 33716
imp 33717 95
imp 695 33718
imp 33719 95
imp 1235 33720
imp 33721 95
imp 33722 95
all 33723
spec 4591 0 4592
+ 3839 2306
= 175 33726
imp 33727 95
all 33728
imp 33729 95
imp 33730 2087
all 33731
all 33732
+ 3372 2315
s 33734
* 33735 8
s 33736
= 298 33737
imp 33738 95
all 33739
imp 33740 95
* 0 33737
+ 33742 118
= 20 33743
imp 33744 95
all 33745
imp 33746 95
imp 33747 95
imp 33741 33748
imp 33749 95
imp 33750 95
imp 33733 33751
imp 33752 95
imp 33753 95
imp 461 33754
imp 33755 95
imp 33756 95
all 33757
imp 33758 95
imp 33759 95
all 33760
imp 33761 95
imp 33762 95
all 33763
spec 20299 2316 20300
= 226 3380
imp 33766 95
imp 225 33767
imp 33768 95
imp 33769 95
all 33770
imp 33771 95
imp 695 33772
imp 33773 95
imp 1235 33774
imp 33775 95
imp 33776 95
all 33777
imp 33778 95
spec 1243 2306 4454
spec 33779 0 33780
= 466 8
imp 2356 33782
= 5334 20
imp 33784 95
all 33785
imp 33786 95
imp 33787 95
imp 5333 33788
imp 33789 95
imp 2362 33790
imp 33791 95
imp 33783 33792
imp 33793 95
= 551 20
imp 2356 33795
= 20406 118
imp 33797 95
all 33798
imp 33799 95
imp 33800 95
imp 20405 33801
imp 33802 95
imp 2362 33803
imp 33804 95
imp 33796 33805
imp 33806 95
imp 23842 30427
imp 33807 33808
spec 23847 466 23848
spec 33809 0 33810
imp 2356 30427
= 20406 8
imp 33813 95
all 33814
imp 33815 95
imp 33816 95
imp 20405 33817
imp 33818 95
imp 2362 33819
imp 33820 95
imp 33812 33821
imp 33822 95
= 244 3380
imp 33824 95
imp 242 33825
imp 33826 95
imp 33827 95
all 33828
imp 33829 95
imp 238 33830
imp 33831 95
imp 233 33832
imp 33833 95
+ 5664 3372
= 175 33835
imp 33836 95
all 33837
imp 33838 95
imp 33839 2087
all 33840
all 33841
s 33726
* 33843 8
s 33844
= 1495 33845
imp 33846 95
all 33847
imp 33848 95
* 0 33845
+ 33850 276
= 20 33851
imp 33852 95
all 33853
imp 33854 95
imp 33855 95
imp 33849 33856
imp 33857 95
imp 33858 95
imp 33842 33859
imp 33860 95
imp 33861 95
imp 461 33862
imp 33863 95
imp 33864 95
all 33865
imp 33866 95
imp 33867 95
all 33868
imp 33869 95
= 23350 3052
imp 33871 95
imp 4630 33872
imp 33873 95
imp 33874 95
all 33875
imp 33876 95
imp 4626 33877
imp 33878 95
imp 23348 33879
imp 33880 95
= 7814 9392
imp 33882 95
all 33883
imp 33884 95
+ 9397 2145
= 20 33886
imp 33887 95
all 33888
imp 33889 95
imp 33890 95
imp 33885 33891
imp 33892 95
imp 33893 95
imp 9390 33894
imp 33895 95
imp 33896 95
imp 461 33897
imp 33898 95
imp 33899 95
all 33900
imp 33901 95
imp 33902 95
all 33903
imp 33904 95
imp 5652 4754
* 3376 3052
+ 33907 0
= 33908 3380
imp 33909 95
imp 5661 33910
imp 33911 95
imp 33912 95
all 33913
imp 33914 95
imp 5657 33915
imp 33916 95
imp 33906 33917
imp 33918 95
imp 5781 4802
* 3372 2306
+ 33921 0
= 33922 3839
imp 33923 95
imp 5790 33924
imp 33925 95
imp 33926 95
all 33927
imp 33928 95
imp 5786 33929
imp 33930 95
imp 33920 33931
imp 33932 95
= 9184 20374
imp 33934 95
all 33935
imp 33936 95
+ 20379 2067
= 20 33938
imp 33939 95
all 33940
imp 33941 95
imp 33942 95
imp 33937 33943
imp 33944 95
imp 33945 95
imp 20372 33946
imp 33947 95
imp 33948 95
imp 461 33949
imp 33950 95
imp 33951 95
all 33952
imp 33953 95
imp 33954 95
all 33955
imp 33956 95
= 20420 2306
imp 33958 95
imp 4657 33959
imp 33960 95
imp 33961 95
all 33962
imp 33963 95
imp 4653 33964
imp 33965 95
imp 20418 33966
imp 33967 95
+ 5743 3380
= 175 33969
imp 33970 95
all 33971
imp 33972 95
imp 33973 2087
all 33974
all 33975
+ 5752 3376
s 33977
* 33978 8
s 33979
= 2153 33980
imp 33981 95
all 33982
imp 33983 95
* 0 33980
+ 33985 466
= 20 33986
imp 33987 95
all 33988
imp 33989 95
imp 33990 95
imp 33984 33991
imp 33992 95
imp 33993 95
imp 33976 33994
imp 33995 95
imp 33996 95
imp 461 33997
imp 33998 95
imp 33999 95
all 34000
imp 34001 95
imp 34002 95
all 34003
imp 34004 95
= 314 3839
imp 34006 95
imp 312 34007
imp 34008 95
imp 34009 95
all 34010
imp 34011 95
imp 768 34012
imp 34013 95
imp 6605 34014
imp 34015 95
imp 34016 20581
imp 34005 34017
imp 33968 34018
imp 33957 34019
imp 33933 34020
imp 5780 34021
imp 5888 5652
* 3380 3376
+ 34024 0
= 34025 5752
imp 34026 95
imp 5897 34027
imp 34028 95
imp 34029 95
all 34030
imp 34031 95
imp 5893 34032
imp 34033 95
imp 34023 34034
imp 34035 95
= 9305 20544
imp 34037 95
all 34038
imp 34039 95
+ 20549 2315
= 20 34041
imp 34042 95
all 34043
imp 34044 95
imp 34045 95
imp 34040 34046
imp 34047 95
imp 34048 95
imp 20542 34049
imp 34050 95
imp 34051 95
imp 461 34052
imp 34053 95
imp 34054 95
all 34055
imp 34056 95
imp 34057 95
all 34058
imp 34059 95
= 20505 3376
imp 34061 95
imp 4683 34062
imp 34063 95
imp 34064 95
all 34065
imp 34066 95
imp 4679 34067
imp 34068 95
imp 20503 34069
imp 34070 95
+ 5679 3839
= 175 34072
imp 34073 95
all 34074
imp 34075 95
imp 34076 2087
all 34077
all 34078
s 33835
* 34080 8
s 34081
= 275 34082
imp 34083 95
all 34084
imp 34085 95
* 0 34082
+ 34087 133
= 20 34088
imp 34089 95
all 34090
imp 34091 95
imp 34092 95
imp 34086 34093
imp 34094 95
imp 34095 95
imp 34079 34096
imp 34097 95
imp 34098 95
imp 461 34099
imp 34100 95
imp 34101 95
all 34102
imp 34103 95
imp 34104 95
all 34105
imp 34106 95
= 226 5752
imp 34108 95
imp 225 34109
imp 34110 95
imp 34111 95
all 34112
imp 34113 95
imp 695 34114
imp 34115 95
imp 1235 34116
imp 34117 95
imp 34118 20712
imp 34107 34119
imp 34071 34120
imp 34060 34121
imp 34036 34122
imp 5887 34123
all 34124
imp 5996 5781
* 3839 3372
+ 34127 0
= 34128 5664
imp 34129 95
imp 6005 34130
imp 34131 95
imp 34132 95
all 34133
imp 34134 95
imp 6001 34135
imp 34136 95
imp 34126 34137
imp 34138 95
= 7325 20672
imp 34140 95
all 34141
imp 34142 95
+ 20677 3052
= 20 34144
imp 34145 95
all 34146
imp 34147 95
imp 34148 95
imp 34143 34149
imp 34150 95
imp 34151 95
imp 20670 34152
imp 34153 95
imp 34154 95
imp 461 34155
imp 34156 95
imp 34157 95
all 34158
imp 34159 95
imp 34160 95
all 34161
imp 34162 95
imp 5359 231
* 2067 118
+ 34165 0
= 34166 3372
imp 34167 95
imp 20631 34168
imp 34169 95
imp 34170 95
all 34171
imp 34172 95
imp 20627 34173
imp 34174 95
imp 34164 34175
imp 34176 95
+ 5694 5752
= 175 34178
imp 34179 95
all 34180
imp 34181 95
imp 34182 2087
all 34183
all 34184
s 33969
* 34186 8
s 34187
= 275 34188
imp 34189 95
all 34190
imp 34191 95
* 0 34188
+ 34193 133
= 20 34194
imp 34195 95
all 34196
imp 34197 95
imp 34198 95
imp 34192 34199
imp 34200 95
imp 34201 95
imp 34185 34202
imp 34203 95
imp 34204 95
imp 461 34205
imp 34206 95
imp 34207 95
all 34208
imp 34209 95
imp 34210 95
all 34211
imp 34212 95
= 226 5664
imp 34214 95
imp 225 34215
imp 34216 95
imp 34217 95
all 34218
imp 34219 95
imp 695 34220
imp 34221 95
imp 1235 34222
imp 34223 95
imp 34224 320
imp 34213 34225
imp 34177 34226
imp 34163 34227
imp 34139 34228
imp 5995 34229
all 34230
all 34231
imp 6105 5888
* 5752 3380
+ 34234 0
= 34235 5743
imp 34236 95
imp 6114 34237
imp 34238 95
imp 34239 95
all 34240
imp 34241 95
imp 6110 34242
imp 34243 95
imp 34233 34244
imp 34245 95
= 2153 5717
imp 34247 95
all 34248
imp 34249 95
+ 5722 466
= 20 34251
imp 34252 95
all 34253
imp 34254 95
imp 34255 95
imp 34250 34256
imp 34257 95
imp 34258 95
imp 5712 34259
imp 34260 95
imp 34261 95
imp 461 34262
imp 34263 95
imp 34264 95
all 34265
imp 34266 95
imp 34267 95
all 34268
imp 34269 95
= 2182 3380
imp 34271 95
imp 312 34272
imp 34273 95
imp 34274 95
all 34275
imp 34276 95
imp 768 34277
imp 34278 95
imp 1446 34279
imp 34280 95
+ 5793 5664
= 175 34282
imp 34283 95
all 34284
imp 34285 95
imp 34286 2087
all 34287
all 34288
s 34072
* 34290 8
s 34291
= 275 34292
imp 34293 95
all 34294
imp 34295 95
* 0 34292
+ 34297 133
= 20 34298
imp 34299 95
all 34300
imp 34301 95
imp 34302 95
imp 34296 34303
imp 34304 95
imp 34305 95
imp 34289 34306
imp 34307 95
imp 34308 95
imp 461 34309
imp 34310 95
imp 34311 95
all 34312
imp 34313 95
imp 34314 95
all 34315
imp 34316 95
imp 23269 320
imp 34317 34318
imp 34281 34319
imp 34270 34320
imp 34246 34321
imp 6104 34322
all 34323
all 34324
all 34325
= 6266 5679
imp 34327 95
imp 6249 34328
imp 34329 95
imp 34330 95
all 34331
imp 34332 95
imp 6245 34333
imp 34334 95
imp 6264 34335
imp 34336 95
= 2153 5755
imp 34338 95
all 34339
imp 34340 95
+ 5760 466
= 20 34342
imp 34343 95
all 34344
imp 34345 95
imp 34346 95
imp 34341 34347
imp 34348 95
imp 34349 95
imp 5750 34350
imp 34351 95
imp 34352 95
imp 461 34353
imp 34354 95
imp 34355 95
all 34356
imp 34357 95
imp 34358 95
all 34359
imp 34360 95
+ 5900 5743
= 175 34362
imp 34363 95
all 34364
imp 34365 95
imp 34366 2087
all 34367
all 34368
s 34178
* 34370 8
s 34371
= 275 34372
imp 34373 95
all 34374
imp 34375 95
* 0 34372
+ 34377 133
= 20 34378
imp 34379 95
all 34380
imp 34381 95
imp 34382 95
imp 34376 34383
imp 34384 95
imp 34385 95
imp 34369 34386
imp 34387 95
imp 34388 95
imp 461 34389
imp 34390 95
imp 34391 95
all 34392
imp 34393 95
imp 34394 95
all 34395
imp 34396 95
imp 23136 320
imp 34397 34398
imp 2193 34399
imp 34361 34400
imp 34337 34401
imp 6239 34402
all 34403
all 34404
all 34405
all 34406
= 2092 6347
imp 34408 95
all 34409
imp 34410 95
+ 6352 603
= 20 34412
imp 34413 95
all 34414
imp 34415 95
imp 34416 95
imp 34411 34417
imp 34418 95
imp 34419 95
imp 6343 34420
imp 34421 95
imp 34422 95
imp 461 34423
imp 34424 95
imp 34425 95
all 34426
imp 34427 95
imp 34428 95
all 34429
imp 34430 95
= 2133 5694
imp 34432 95
imp 2131 34433
imp 34434 95
imp 34435 95
all 34436
imp 34437 95
imp 2127 34438
imp 34439 95
imp 2123 34440
imp 34441 95
= 2153 5862
imp 34443 95
all 34444
imp 34445 95
+ 5867 466
= 20 34447
imp 34448 95
all 34449
imp 34450 95
imp 34451 95
imp 34446 34452
imp 34453 95
imp 34454 95
imp 5858 34455
imp 34456 95
imp 34457 95
imp 461 34458
imp 34459 95
imp 34460 95
all 34461
imp 34462 95
imp 34463 95
all 34464
imp 34465 95
+ 6008 5679
= 175 34467
imp 34468 95
all 34469
imp 34470 95
imp 34471 2087
all 34472
all 34473
s 34282
* 34475 8
s 34476
= 275 34477
imp 34478 95
all 34479
imp 34480 95
* 0 34477
+ 34482 133
= 20 34483
imp 34484 95
all 34485
imp 34486 95
imp 34487 95
imp 34481 34488
imp 34489 95
imp 34490 95
imp 34474 34491
imp 34492 95
imp 34493 95
imp 461 34494
imp 34495 95
imp 34496 95
all 34497
imp 34498 95
imp 34499 95
all 34500
imp 34501 95
imp 23162 320
imp 34502 34503
imp 2193 34504
imp 34466 34505
imp 34442 34506
imp 34431 34507
all 34508
all 34509
all 34510
all 34511
all 34512
= 2092 6443
imp 34514 95
all 34515
imp 34516 95
+ 6448 603
= 20 34518
imp 34519 95
all 34520
imp 34521 95
imp 34522 95
imp 34517 34523
imp 34524 95
imp 34525 95
imp 6440 34526
imp 34527 95
imp 34528 95
imp 461 34529
imp 34530 95
imp 34531 95
all 34532
imp 34533 95
imp 34534 95
all 34535
imp 34536 95
= 2133 5793
imp 34538 95
imp 2131 34539
imp 34540 95
imp 34541 95
all 34542
imp 34543 95
imp 2127 34544
imp 34545 95
imp 2123 34546
imp 34547 95
+ 6117 2145
= 175 34549
imp 34550 95
all 34551
imp 34552 95
imp 34553 2087
all 34554
all 34555
+ 5900 1026
s 34557
* 34558 8
s 34559
= 275 34560
imp 34561 95
all 34562
imp 34563 95
* 0 34560
+ 34565 133
= 20 34566
imp 34567 95
all 34568
imp 34569 95
imp 34570 95
imp 34564 34571
imp 34572 95
imp 34573 95
imp 34556 34574
imp 34575 95
imp 34576 95
imp 461 34577
imp 34578 95
imp 34579 95
all 34580
imp 34581 95
imp 34582 95
all 34583
imp 34584 95
= 226 5793
imp 34586 95
imp 225 34587
imp 34588 95
imp 34589 95
all 34590
imp 34591 95
imp 695 34592
imp 34593 95
imp 1235 34594
imp 34595 95
imp 34596 320
imp 34585 34597
imp 2193 34598
imp 2181 34599
imp 34548 34600
imp 34537 34601
all 34602
all 34603
all 34604
all 34605
all 34606
all 34607
= 2133 5900
imp 34609 95
imp 2131 34610
imp 34611 95
imp 34612 95
all 34613
imp 34614 95
imp 2127 34615
imp 34616 95
imp 2123 34617
imp 34618 95
= 226 5900
imp 34620 95
imp 225 34621
imp 34622 95
imp 34623 95
all 34624
imp 34625 95
imp 695 34626
imp 34627 95
imp 1235 34628
imp 34629 95
imp 34630 320
imp 2230 34631
imp 2193 34632
imp 2181 34633
imp 34619 34634
imp 2120 34635
all 34636
all 34637
all 34638
all 34639
all 34640
all 34641
all 34642
spec 2255 3372 4454
spec 34643 3376 34644
spec 34608 2067 34645
spec 34513 2306 34646
spec 34407 2315 34647
spec 34326 603 34648
spec 34232 551 34649
spec 34125 20 34650
spec 34022 8 34651
mp 5742 34652 4454
mp 33919 34653 4454
mp 33905 34654 4454
mp 33881 34655 4454
mp 33870 34656 4454
mp 33834 34657 4454
subst 33823 551 8 34658 4454
mp 33794 33811 34659
mp 2432 34660 4454
subst 2790 466 0 34661 30579
= 2133 3839
imp 34663 95
imp 2131 34664
imp 34665 95
imp 34666 95
all 34667
imp 34668 95
imp 2127 34669
imp 34670 95
imp 2123 34671
imp 34672 95
= 2092 33845
imp 34674 95
all 34675
imp 34676 95
+ 33850 603
= 20 34678
imp 34679 95
all 34680
imp 34681 95
imp 34682 95
imp 34677 34683
imp 34684 95
imp 34685 95
imp 33842 34686
imp 34687 95
imp 34688 95
imp 461 34689
imp 34690 95
imp 34691 95
all 34692
imp 34693 95
imp 34694 95
all 34695
imp 34696 95
= 2939 33980
imp 34698 95
all 34699
imp 34700 95
+ 33985 1026
= 20 34702
imp 34703 95
all 34704
imp 34705 95
imp 34706 95
imp 34701 34707
imp 34708 95
imp 34709 95
imp 33976 34710
imp 34711 95
imp 34712 95
imp 461 34713
imp 34714 95
imp 34715 95
all 34716
imp 34717 95
imp 34718 95
all 34719
imp 34720 95
= 2182 3839
imp 34722 95
imp 312 34723
imp 34724 95
imp 34725 95
all 34726
imp 34727 95
imp 768 34728
imp 34729 95
imp 1446 34730
imp 34731 95
imp 34732 23843
imp 34005 34733
imp 28135 34734
imp 18884 34735
imp 34721 34736
= 9007 34082
imp 34738 95
all 34739
imp 34740 95
+ 34087 1447
= 20 34742
imp 34743 95
all 34744
imp 34745 95
imp 34746 95
imp 34741 34747
imp 34748 95
imp 34749 95
imp 34079 34750
imp 34751 95
imp 34752 95
imp 461 34753
imp 34754 95
imp 34755 95
all 34756
imp 34757 95
imp 34758 95
all 34759
imp 34760 95
= 9048 5664
imp 34762 95
imp 4604 34763
imp 34764 95
imp 34765 95
all 34766
imp 34767 95
imp 4600 34768
imp 34769 95
imp 9046 34770
imp 34771 95
= 5329 34082
imp 34773 95
all 34774
imp 34775 95
+ 34087 551
= 20 34777
imp 34778 95
all 34779
imp 34780 95
imp 34781 95
imp 34776 34782
imp 34783 95
imp 34784 95
imp 34079 34785
imp 34786 95
imp 34787 95
imp 461 34788
imp 34789 95
imp 34790 95
all 34791
imp 34792 95
imp 34793 95
all 34794
imp 34795 95
= 8899 5752
imp 34797 95
imp 8885 34798
imp 34799 95
imp 34800 95
all 34801
imp 34802 95
imp 1425 34803
imp 34804 95
imp 2693 34805
imp 34806 95
imp 2432 11214
imp 34807 34808
imp 34796 34809
imp 27985 34810
imp 34772 34811
imp 34761 34812
all 34813
= 7814 34188
imp 34815 95
all 34816
imp 34817 95
+ 34193 2145
= 20 34819
imp 34820 95
all 34821
imp 34822 95
imp 34823 95
imp 34818 34824
imp 34825 95
imp 34826 95
imp 34185 34827
imp 34828 95
imp 34829 95
imp 461 34830
imp 34831 95
imp 34832 95
all 34833
imp 34834 95
imp 34835 95
all 34836
imp 34837 95
= 23350 5743
imp 34839 95
imp 4630 34840
imp 34841 95
imp 34842 95
all 34843
imp 34844 95
imp 4626 34845
imp 34846 95
imp 23348 34847
imp 34848 95
= 466 551
imp 2356 34850
= 5334 603
imp 34852 95
all 34853
imp 34854 95
imp 34855 95
imp 5333 34856
imp 34857 95
imp 2362 34858
imp 34859 95
imp 34851 34860
imp 34861 95
= 1495 34188
imp 34863 95
all 34864
imp 34865 95
+ 34193 276
= 20 34867
imp 34868 95
all 34869
imp 34870 95
imp 34871 95
imp 34866 34872
imp 34873 95
imp 34874 95
imp 34185 34875
imp 34876 95
imp 34877 95
imp 461 34878
imp 34879 95
imp 34880 95
all 34881
imp 34882 95
imp 34883 95
all 34884
imp 34885 95
= 244 5664
imp 34887 95
imp 242 34888
imp 34889 95
imp 34890 95
all 34891
imp 34892 95
imp 238 34893
imp 34894 95
imp 233 34895
imp 34896 95
imp 2432 23973
imp 34897 34898
imp 34886 34899
imp 34862 34900
imp 34849 34901
imp 34838 34902
all 34903
all 34904
= 9184 34292
imp 34906 95
all 34907
imp 34908 95
+ 34297 2067
= 20 34910
imp 34911 95
all 34912
imp 34913 95
imp 34914 95
imp 34909 34915
imp 34916 95
imp 34917 95
imp 34289 34918
imp 34919 95
imp 34920 95
imp 461 34921
imp 34922 95
imp 34923 95
all 34924
imp 34925 95
imp 34926 95
all 34927
imp 34928 95
= 20420 5679
imp 34930 95
imp 4657 34931
imp 34932 95
imp 34933 95
all 34934
imp 34935 95
imp 4653 34936
imp 34937 95
imp 20418 34938
imp 34939 95
= 1495 34292
imp 34941 95
all 34942
imp 34943 95
+ 34297 276
= 20 34945
imp 34946 95
all 34947
imp 34948 95
imp 34949 95
imp 34944 34950
imp 34951 95
imp 34952 95
imp 34289 34953
imp 34954 95
imp 34955 95
imp 461 34956
imp 34957 95
imp 34958 95
all 34959
imp 34960 95
imp 34961 95
all 34962
imp 34963 95
imp 20812 2434
imp 34964 34965
imp 5257 34966
imp 34940 34967
imp 34929 34968
all 34969
all 34970
all 34971
= 9305 34372
imp 34973 95
all 34974
imp 34975 95
+ 34377 2315
= 20 34977
imp 34978 95
all 34979
imp 34980 95
imp 34981 95
imp 34976 34982
imp 34983 95
imp 34984 95
imp 34369 34985
imp 34986 95
imp 34987 95
imp 461 34988
imp 34989 95
imp 34990 95
all 34991
imp 34992 95
imp 34993 95
all 34994
imp 34995 95
= 9349 5694
imp 34997 95
imp 4683 34998
imp 34999 95
imp 35000 95
all 35001
imp 35002 95
imp 4679 35003
imp 35004 95
imp 9347 35005
imp 35006 95
= 1495 34372
imp 35008 95
all 35009
imp 35010 95
+ 34377 276
= 20 35012
imp 35013 95
all 35014
imp 35015 95
imp 35016 95
imp 35011 35017
imp 35018 95
imp 35019 95
imp 34369 35020
imp 35021 95
imp 35022 95
imp 461 35023
imp 35024 95
imp 35025 95
all 35026
imp 35027 95
imp 35028 95
all 35029
imp 35030 95
imp 35031 20928
imp 2379 35032
imp 35007 35033
imp 34996 35034
all 35035
all 35036
all 35037
all 35038
= 2092 34477
imp 35040 95
all 35041
imp 35042 95
+ 34482 603
= 20 35044
imp 35045 95
all 35046
imp 35047 95
imp 35048 95
imp 35043 35049
imp 35050 95
imp 35051 95
imp 34474 35052
imp 35053 95
imp 35054 95
imp 461 35055
imp 35056 95
imp 35057 95
all 35058
imp 35059 95
imp 35060 95
all 35061
imp 35062 95
= 1495 34477
imp 35064 95
all 35065
imp 35066 95
+ 34482 276
= 20 35068
imp 35069 95
all 35070
imp 35071 95
imp 35072 95
imp 35067 35073
imp 35074 95
imp 35075 95
imp 34474 35076
imp 35077 95
imp 35078 95
imp 461 35079
imp 35080 95
imp 35081 95
all 35082
imp 35083 95
imp 35084 95
all 35085
imp 35086 95
imp 35087 21031
imp 2379 35088
imp 34548 35089
imp 35063 35090
all 35091
all 35092
all 35093
all 35094
all 35095
= 2092 34560
imp 35097 95
all 35098
imp 35099 95
+ 34565 603
= 20 35101
imp 35102 95
all 35103
imp 35104 95
imp 35105 95
imp 35100 35106
imp 35107 95
imp 35108 95
imp 34556 35109
imp 35110 95
imp 35111 95
imp 461 35112
imp 35113 95
imp 35114 95
all 35115
imp 35116 95
imp 35117 95
all 35118
imp 35119 95
= 1495 34560
imp 35121 95
all 35122
imp 35123 95
+ 34565 276
= 20 35125
imp 35126 95
all 35127
imp 35128 95
imp 35129 95
imp 35124 35130
imp 35131 95
imp 35132 95
imp 34556 35133
imp 35134 95
imp 35135 95
imp 461 35136
imp 35137 95
imp 35138 95
all 35139
imp 35140 95
imp 35141 95
all 35142
imp 35143 95
imp 35144 21123
imp 2379 35145
imp 34619 35146
imp 35120 35147
all 35148
all 35149
all 35150
all 35151
all 35152
all 35153
spec 35154 2067 4454
spec 35096 276 35155
spec 35039 133 35156
spec 34972 118 35157
spec 34905 20 35158
spec 34814 8 35159
spec 34737 0 35160
mp 34697 35161 4454
mp 34673 35162 4454
mp 2379 35163 4454
mp 33870 35164 4454
mp 33834 35165 4454
mp 2432 35166 4454
subst 10965 0 466 34662 35167
= 1026 133
imp 2356 35169
= 20652 276
imp 35171 95
all 35172
imp 35173 95
imp 35174 95
imp 20651 35175
imp 35176 95
imp 2362 35177
imp 35178 95
imp 35170 35179
imp 35180 95
= 1447 276
imp 2356 35182
= 7819 466
imp 35184 95
all 35185
imp 35186 95
imp 35187 95
imp 7818 35188
imp 35189 95
imp 2362 35190
imp 35191 95
imp 35183 35192
imp 35193 95
imp 4712 20813
imp 35194 35195
imp 6834 110
imp 5651 35197
all 35198
= 1285 603
imp 35200 95
all 35201
imp 35202 95
imp 35203 95
imp 1043 35204
imp 35205 95
imp 238 35206
imp 35207 95
imp 2861 35208
imp 35209 95
imp 31501 110
imp 35210 35211
all 35212
all 35213
spec 1301 133 4454
spec 35214 445 35215
spec 35199 1026 35216
spec 35196 118 35217
imp 2356 20813
= 7819 8
imp 35220 95
all 35221
imp 35222 95
imp 35223 95
imp 7818 35224
imp 35225 95
imp 2362 35226
imp 35227 95
imp 35219 35228
imp 35229 95
= 4564 5752
imp 35231 95
imp 2972 35232
imp 35233 95
imp 35234 95
all 35235
imp 35236 95
imp 2968 35237
imp 35238 95
imp 4563 35239
imp 35240 95
imp 35241 20365
imp 34721 35242
imp 29717 35243
imp 28372 35244
imp 7369 35245
imp 5780 35246
= 20867 3372
imp 35248 95
imp 20865 35249
imp 35250 95
imp 35251 95
all 35252
imp 35253 95
imp 20861 35254
imp 35255 95
imp 20857 35256
imp 35257 95
= 2067 0
imp 34224 35259
imp 34107 35260
imp 35258 35261
imp 28463 35262
imp 7402 35263
imp 5887 35264
all 35265
imp 4802 231
* 2306 118
+ 35268 0
= 35269 3380
imp 35270 95
imp 20980 35271
imp 35272 95
imp 35273 95
all 35274
imp 35275 95
imp 20976 35276
imp 35277 95
imp 35267 35278
imp 35279 95
imp 34213 34318
imp 35280 35281
imp 29845 35282
imp 7436 35283
imp 5995 35284
all 35285
all 35286
imp 6105 5996
* 5752 3839
+ 35289 0
= 35290 5679
imp 35291 95
imp 6114 35292
imp 35293 95
imp 35294 95
all 35295
imp 35296 95
imp 6110 35297
imp 35298 95
imp 35288 35299
imp 35300 95
imp 34317 34398
imp 34732 35302
imp 34270 35303
imp 35301 35304
imp 6104 35305
all 35306
all 35307
all 35308
= 6266 5694
imp 35310 95
imp 6249 35311
imp 35312 95
imp 35313 95
all 35314
imp 35315 95
imp 6245 35316
imp 35317 95
imp 6264 35318
imp 35319 95
imp 34397 34503
imp 2193 35321
imp 34361 35322
imp 35320 35323
imp 6239 35324
all 35325
all 35326
all 35327
all 35328
imp 34502 34597
imp 2193 35330
imp 34466 35331
imp 34548 35332
imp 34431 35333
all 35334
all 35335
all 35336
all 35337
all 35338
imp 34585 34631
imp 2193 35340
imp 2181 35341
imp 34619 35342
imp 34537 35343
all 35344
all 35345
all 35346
all 35347
all 35348
all 35349
= 2133 6008
imp 35351 95
imp 2131 35352
imp 35353 95
imp 35354 95
all 35355
imp 35356 95
imp 2127 35357
imp 35358 95
imp 2123 35359
imp 35360 95
= 226 6008
imp 35362 95
imp 225 35363
imp 35364 95
imp 35365 95
all 35366
imp 35367 95
imp 695 35368
imp 35369 95
imp 1235 35370
imp 35371 95
imp 35372 320
imp 2230 35373
imp 2193 35374
imp 2181 35375
imp 35361 35376
imp 2120 35377
all 35378
all 35379
all 35380
all 35381
all 35382
all 35383
all 35384
spec 2255 3380 4454
spec 35385 3376 35386
spec 35350 2067 35387
spec 35339 2306 35388
spec 35329 3052 35389
spec 35309 2145 35390
spec 35287 1447 35391
spec 35266 276 35392
spec 35247 133 35393
mp 5742 35394 4454
mp 7355 35395 4454
mp 28274 35396 4454
mp 29631 35397 4454
mp 34697 35398 4454
mp 34673 35399 4454
subst 35230 1447 133 35400 4454
mp 35181 35218 35401
mp 2379 35402 4454
subst 20813 118 466 35168 35403
mp 4731 4454 35404
intro 35405
gen 35406
mp 8685 8687 35407
intro 35408
dne 35409
mp 4700 4454 35410
intro 35411
gen 35412
mp 20314 33781 35413
intro 35414
dne 35415
mp 4674 4454 35416
intro 35417
gen 35418
mp 33764 33765 35419
intro 35420
dne 35421
mp 4647 4454 35422
intro 35423
gen 35424
mp 8685 8687 35425
intro 35426
dne 35427
mp 4621 4454 35428
intro 35429
gen 35430
mp 33724 33725 35431
intro 35432
dne 35433
mp 4594 4454 35434
intro 35435
gen 35436
mp 33709 33711 35437
intro 35438
dne 35439
intro 35440
intro 35441
intro 35442
intro 35443
intro 35444
intro 35445
gen 35446
gen 35447
gen 35448
gen 35449
gen 35450
gen 35451
gen 35452
intro 35453
intro 35454
intro 35455
intro 35456
gen 35457
gen 35458
gen 35459
gen 35460
gen 35461
gen 35462
mp 2527 33670 35463
intro 35464
imp 232 231
= 24964 1026
imp 35467 95
imp 225 35468
imp 35469 95
imp 35470 95
all 35471
imp 35472 95
imp 695 35473
imp 35474 95
imp 35466 35475
imp 35476 95
imp 231 1445
= 25012 1447
imp 35479 95
imp 242 35480
imp 35481 95
imp 35482 95
all 35483
imp 35484 95
imp 238 35485
imp 35486 95
imp 35478 35487
imp 35488 95
= 333 1447
imp 35490 95
imp 242 35491
imp 35492 95
imp 35493 95
all 35494
imp 35495 95
imp 238 35496
imp 35497 95
imp 332 35498
imp 35499 95
imp 35500 2433
imp 35489 35501
= 153 2145
imp 35503 95
imp 312 35504
imp 35505 95
imp 35506 95
all 35507
imp 35508 95
imp 768 35509
imp 35510 95
imp 2012 35511
imp 35512 95
= 314 2145
imp 35514 95
imp 312 35515
imp 35516 95
imp 35517 95
all 35518
imp 35519 95
imp 768 35520
imp 35521 95
imp 6605 35522
imp 35523 95
imp 35524 110
imp 35513 35525
all 35526
= 333 2067
imp 35528 95
imp 242 35529
imp 35530 95
imp 35531 95
all 35532
imp 35533 95
imp 238 35534
imp 35535 95
imp 332 35536
imp 35537 95
imp 35538 110
imp 2414 35539
all 35540
all 35541
spec 349 603 4454
spec 35542 8 35543
spec 35527 20 35544
spec 35502 0 35545
imp 197 1445
+ 1330 0
= 35548 1447
imp 35549 95
imp 270 35550
imp 35551 95
imp 35552 95
all 35553
imp 35554 95
imp 264 35555
imp 35556 95
imp 35547 35557
imp 35558 95
s 23328
+ 35560 0
= 35561 2205
imp 35562 95
all 35563
imp 35564 95
+ 2210 23328
= 20 35566
imp 35567 95
all 35568
imp 35569 95
imp 35570 95
imp 35565 35571
imp 35572 95
imp 35573 95
imp 2201 35574
imp 35575 95
imp 35576 95
imp 461 35577
imp 35578 95
imp 35579 95
all 35580
imp 35581 95
imp 35582 95
all 35583
imp 35584 95
+ 2315 2067
= 175 35586
imp 35587 95
all 35588
imp 35589 95
imp 35590 2087
all 35591
all 35592
+ 2145 1447
s 35594
* 35595 8
s 35596
= 1495 35597
imp 35598 95
all 35599
imp 35600 95
* 0 35597
+ 35602 276
= 20 35603
imp 35604 95
all 35605
imp 35606 95
imp 35607 95
imp 35601 35608
imp 35609 95
imp 35610 95
imp 35593 35611
imp 35612 95
imp 35613 95
imp 461 35614
imp 35615 95
imp 35616 95
all 35617
imp 35618 95
imp 35619 95
all 35620
imp 35621 95
= 298 35597
imp 35623 95
all 35624
imp 35625 95
+ 35602 118
= 20 35627
imp 35628 95
all 35629
imp 35630 95
imp 35631 95
imp 35626 35632
imp 35633 95
imp 35634 95
imp 35593 35635
imp 35636 95
imp 35637 95
imp 461 35638
imp 35639 95
imp 35640 95
all 35641
imp 35642 95
imp 35643 95
all 35644
imp 35645 95
imp 35646 320
imp 35622 35647
+ 3052 2315
= 175 35649
imp 35650 95
all 35651
imp 35652 95
imp 35653 2087
all 35654
all 35655
s 2194
* 35657 8
s 35658
= 275 35659
imp 35660 95
all 35661
imp 35662 95
* 0 35659
+ 35664 133
= 20 35665
imp 35666 95
all 35667
imp 35668 95
imp 35669 95
imp 35663 35670
imp 35671 95
imp 35672 95
imp 35656 35673
imp 35674 95
imp 35675 95
imp 461 35676
imp 35677 95
imp 35678 95
all 35679
imp 35680 95
imp 35681 95
all 35682
imp 35683 95
= 298 35659
imp 35685 95
all 35686
imp 35687 95
+ 35664 118
= 20 35689
imp 35690 95
all 35691
imp 35692 95
imp 35693 95
imp 35688 35694
imp 35695 95
imp 35696 95
imp 35656 35697
imp 35698 95
imp 35699 95
imp 461 35700
imp 35701 95
imp 35702 95
all 35703
imp 35704 95
imp 35705 95
all 35706
imp 35707 95
imp 35708 110
imp 35684 35709
all 35710
+ 551 466
spec 8303 35712 8304
spec 35711 8 35713
spec 35648 1145 35714
mp 2230 35715 4454
s 28025
+ 35717 0
= 35718 35597
imp 35719 95
all 35720
imp 35721 95
+ 35602 28025
= 20 35723
imp 35724 95
all 35725
imp 35726 95
imp 35727 95
imp 35722 35728
imp 35729 95
imp 35730 95
imp 35593 35731
imp 35732 95
imp 35733 95
imp 461 35734
imp 35735 95
imp 35736 95
all 35737
imp 35738 95
imp 35739 95
all 35740
imp 35741 95
imp 20294 35742
+ 3052 466
= 175 35744
imp 35745 95
all 35746
imp 35747 95
imp 35748 2087
all 35749
all 35750
s 29510
+ 35752 0
+ 2067 133
s 35754
* 35755 8
s 35756
= 35753 35757
imp 35758 95
all 35759
imp 35760 95
* 0 35757
+ 35762 29510
= 20 35763
imp 35764 95
all 35765
imp 35766 95
imp 35767 95
imp 35761 35768
imp 35769 95
imp 35770 95
imp 35751 35771
imp 35772 95
imp 35773 95
imp 461 35774
imp 35775 95
imp 35776 95
all 35777
imp 35778 95
imp 35779 95
all 35780
imp 35781 95
imp 2565 35782
all 35783
= 298 3748
imp 35785 95
all 35786
imp 35787 95
+ 3753 118
= 20 35789
imp 35790 95
all 35791
imp 35792 95
imp 35793 95
imp 35788 35794
imp 35795 95
imp 35796 95
imp 3746 35797
imp 35798 95
imp 35799 95
imp 461 35800
imp 35801 95
imp 35802 95
all 35803
imp 35804 95
imp 35805 95
all 35806
imp 35807 95
+ 2306 466
= 175 35809
imp 35810 95
all 35811
imp 35812 95
imp 35813 2087
all 35814
all 35815
+ 2315 133
s 35817
* 35818 8
s 35819
= 1147 35820
imp 35821 95
all 35822
imp 35823 95
* 0 35820
+ 35825 1145
= 20 35826
imp 35827 95
all 35828
imp 35829 95
imp 35830 95
imp 35824 35831
imp 35832 95
imp 35833 95
imp 35816 35834
imp 35835 95
imp 35836 95
imp 461 35837
imp 35838 95
imp 35839 95
all 35840
imp 35841 95
imp 35842 95
all 35843
imp 35844 95
imp 2565 35845
all 35846
all 35847
imp 35808 35848
imp 1141 2087
all 35850
all 35851
imp 35852 1165
imp 35853 95
imp 35854 95
imp 461 35855
imp 35856 95
imp 35857 95
all 35858
imp 35859 95
imp 35860 95
all 35861
imp 35862 95
imp 2565 35863
all 35864
all 35865
imp 2565 35866
all 35867
spec 1182 445 4454
spec 35868 551 35869
spec 35849 276 35870
mp 2120 35871 4454
spec 35784 466 35872
spec 35743 118 35873
mp 2181 35874 4454
mp 35585 35716 35875
subst 1264 8 1145 35876 13921
= 33380 466
imp 35878 95
imp 8885 35879
imp 35880 95
imp 35881 95
all 35882
imp 35883 95
imp 1425 35884
imp 35885 95
imp 5283 35886
imp 35887 95
* 466 133
= 35889 1
imp 35890 197
= 234 2987
imp 35892 95
all 35893
imp 35894 95
= 10 23328
imp 35896 95
all 35897
imp 35898 95
* 2987 8
+ 35900 0
= 35901 1447
imp 35902 95
imp 35899 35903
imp 35904 95
imp 35905 95
all 35906
imp 35907 95
imp 35895 35908
imp 35909 95
imp 35891 35910
imp 35911 95
imp 35888 35912
imp 3175 35913
imp 1425 35914
imp 2968 35915
= 23900 2145
imp 35917 95
imp 4604 35918
imp 35919 95
imp 35920 95
all 35921
imp 35922 95
imp 4600 35923
imp 35924 95
imp 23899 35925
imp 35926 95
* 466 8
+ 35928 0
= 35929 20
imp 35930 95
imp 2131 35931
imp 35932 95
imp 35933 95
all 35934
imp 35935 95
imp 2127 35936
imp 35937 95
imp 32907 35938
imp 35939 95
= 2987 1
imp 35941 197
= 234 23328
imp 35943 95
all 35944
imp 35945 95
= 10 23363
imp 35947 95
all 35948
imp 35949 95
* 23328 8
+ 35951 0
= 35952 2145
imp 35953 95
imp 35950 35954
imp 35955 95
imp 35956 95
all 35957
imp 35958 95
imp 35946 35959
imp 35960 95
imp 35942 35961
imp 35962 95
imp 35940 35963
imp 35927 35964
imp 2127 35965
imp 4600 35966
all 35967
= 20700 2067
imp 35969 95
imp 4630 35970
imp 35971 95
imp 35972 95
all 35973
imp 35974 95
imp 4626 35975
imp 35976 95
imp 20698 35977
imp 35978 95
= 2843 1
imp 35980 197
= 234 28025
imp 35982 95
all 35983
imp 35984 95
= 10 9241
imp 35986 95
all 35987
imp 35988 95
* 28025 8
+ 35990 0
= 35991 2067
imp 35992 95
imp 35989 35993
imp 35994 95
imp 35995 95
all 35996
imp 35997 95
imp 35985 35998
imp 35999 95
imp 35981 36000
imp 36001 95
imp 2034 36002
imp 35979 36003
imp 238 36004
imp 4626 36005
all 36006
all 36007
= 153 2315
imp 36009 95
imp 312 36010
imp 36011 95
imp 36012 95
all 36013
imp 36014 95
imp 768 36015
imp 36016 95
imp 2012 36017
imp 36018 95
= 2046 2315
imp 36020 95
imp 2044 36021
imp 36022 95
imp 36023 95
all 36024
imp 36025 95
imp 2040 36026
imp 36027 95
imp 2036 36028
imp 36029 95
imp 2034 36030
imp 36019 36031
imp 238 36032
imp 768 36033
all 36034
all 36035
all 36036
spec 2065 603 4454
spec 36037 276 36038
spec 36008 118 36039
spec 35968 133 36040
spec 35916 20 36041
imp 35808 264
spec 23211 551 23213
spec 36043 276 36044
mp 2120 36045 4454
mp 2127 36042 36046
imp 20294 264
spec 23211 466 23213
spec 36048 118 36049
mp 2181 36050 4454
mp 768 36047 36051
mp 2144 36052 4454
mp 2193 36053 4454
subst 35559 1145 8 35877 36054
mp 35477 35546 36055
mp 2241 36056 4454
intro 36057
intro 36058
intro 36059
intro 36060
intro 36061
intro 36062
gen 36063
gen 36064
gen 36065
gen 36066
gen 36067
gen 36068
gen 36069
gen 36070
gen 36071
mp 2256 35465 36072
intro 36073
mp 2020 4454 4454
intro 36075
intro 36076
mp 2022 4454 36077
intro 36078
dne 36079
mp 768 36080 4454
= 303 1
imp 36082 232
= 234 1978
imp 36084 95
all 36085
imp 36086 95
= 10 2132
imp 36088 95
all 36089
imp 36090 95
* 1978 20
+ 36092 0
= 36093 466
imp 36094 95
imp 36091 36095
imp 36096 95
imp 36097 95
all 36098
imp 36099 95
imp 36087 36100
imp 36101 95
imp 36083 36102
imp 36103 95
= 153 118
imp 36105 95
imp 312 36106
imp 36107 95
imp 36108 95
all 36109
imp 36110 95
imp 768 36111
imp 36112 95
imp 2012 36113
mp 36112 4454 4454
intro 36115
intro 36116
mp 36114 4454 36117
intro 36118
dne 36119
mp 768 36120 4454
= 1978 1
imp 36122 231
= 234 2132
imp 36124 95
all 36125
imp 36126 95
= 10 2973
imp 36128 95
all 36129
imp 36130 95
* 2132 118
+ 36132 0
= 36133 551
imp 36134 95
imp 36131 36135
imp 36136 95
imp 36137 95
all 36138
imp 36139 95
imp 36127 36140
imp 36141 95
imp 36123 36142
imp 36143 95
+ 35928 20
s 36145
+ 36146 0
= 36147 2132
imp 36148 95
all 36149
imp 36150 95
+ 36092 13872
= 36152 466
imp 36153 95
imp 36151 36154
imp 36155 95
= 2132 1
imp 36157 1445
= 234 2973
imp 36159 95
all 36160
imp 36161 95
= 10 9047
imp 36163 95
all 36164
imp 36165 95
* 2973 133
+ 36167 0
= 36168 603
imp 36169 95
imp 36166 36170
imp 36171 95
imp 36172 95
all 36173
imp 36174 95
imp 36162 36175
imp 36176 95
imp 36158 36177
imp 36178 95
imp 36137 36179
* 2973 8
+ 36181 0
= 36182 603
imp 36183 95
imp 36166 36184
imp 36185 95
= 2973 1
imp 36187 232
= 234 9047
imp 36189 95
all 36190
imp 36191 95
= 10 23349
imp 36193 95
all 36194
imp 36195 95
* 9047 20
+ 36197 0
= 36198 1026
imp 36199 95
imp 36196 36200
imp 36201 95
imp 36202 95
all 36203
imp 36204 95
imp 36192 36205
imp 36206 95
imp 36188 36207
imp 36208 95
imp 36186 36209
all 36210
imp 2234 31524
all 36212
all 36213
spec 259 466 4454
spec 36214 1978 36215
spec 36211 20 36216
spec 36180 13872 36217
* 466 9
+ 36219 0
= 36220 2132
imp 36221 95
all 36222
imp 36223 95
= 36147 36219
imp 36225 95
all 36226
imp 36227 95
+ 2888 118
s 36229
+ 36230 0
* 551 174
= 36231 36232
imp 36233 95
all 36234
imp 36235 95
+ 36232 0
= 36237 8
imp 36238 95
all 36239
imp 36240 95
= 36231 8
imp 36242 95
all 36243
imp 36244 95
imp 36241 36245
imp 36236 36246
+ 2885 133
s 36248
+ 36249 0
= 36250 20
imp 36251 95
all 36252
imp 36253 95
= 36250 8
imp 36255 95
all 36256
imp 36257 95
imp 114 36258
imp 36254 36259
all 36260
* 276 199
s 13872
spec 131 36263 4454
spec 36261 36262 36264
spec 36247 1978 36265
+ 35928 174
+ 36267 0
= 36268 36219
imp 36269 95
all 36270
imp 36271 95
= 36147 36267
imp 36273 95
all 36274
imp 36275 95
+ 2888 297
= 36231 36277
imp 36278 95
all 36279
imp 36280 95
+ 36277 0
= 36282 8
imp 36283 95
all 36284
imp 36285 95
imp 36286 36245
imp 36281 36287
+ 1999 9
spec 36261 36289 36264
spec 36288 36262 36290
= 36263 36289
= 36146 0
imp 36293 36245
spec 116 36263 4454
spec 36294 36289 36295
* 0 276
+ 36297 8
+ 57 36298
= 0 36267
= 36267 0
+ 36297 12649
+ 467 234
+ 57 23222
= 36303 36304
* 20 551
+ 36306 11
+ 36306 0
+ 8 36308
= 36307 36309
all 36310
spec 37 36297 4454
spec 36311 57 36312
spec 36305 8 36313
+ 36297 9
+ 467 174
= 36316 23222
s 11035
= 36318 199
refl 24804
law 36320
subst 36319 10677 8 10679 36321
addS 8 1
law 36323
subst 17197 24804 9 36322 36324
refl 4205
law 36326
subst 4144 4205 9 36325 36327
subst 12636 4205 12649 15086 36328
refl 36315
law 36330
subst 36317 9 12649 36329 36331
+ 0 174
= 36267 36333
* 0 466
= 1997 36335
spec 72 276 4454
spec 36336 0 36337
refl 36289
law 36339
subst 36334 1999 36297 36338 36340
subst 36301 36315 36302 36332 36341
subst 36301 36302 36299 36314 36342
subst 36300 36289 36299 36343 36340
+ 36298 57
+ 467 20
+ 36346 57
= 36347 0
+ 36297 4205
+ 467 4143
= 36350 23222
refl 36349
law 36352
subst 36351 4205 12649 15086 36353
+ 36346 0
+ 467 28
= 36355 36356
+ 36306 8
+ 36358 0
= 36359 36307
all 36360
spec 26 36297 4454
spec 36361 8 36362
spec 36357 57 36363
subst 36348 36349 36302 36354 36364
subst 36348 36302 36299 36314 36365
s 36298
= 0 36347
+ 36298 1
s 36369
+ 36346 1
s 36371
= 36372 199
add0 36298
law 36374
refl 36370
law 36376
subst 36373 36369 36298 36375 36377
addS 36298 1
law 36379
subst 36348 36370 36367 36378 36380
refl 36345
law 36382
subst 36368 36345 36367 36381 36383
= 36146 199
= 36145 45
refl 13872
law 36387
subst 36386 1999 36297 36338 36388
refl 36263
law 36390
subst 36385 13872 36298 36389 36391
subst 36293 36367 36345 36384 36392
subst 36293 36345 36299 36366 36393
subst 36293 36299 36289 36344 36394
mp 36292 36296 36395
mp 36276 36291 36396
+ 35928 466
+ 36398 0
= 36399 36219
imp 36400 95
all 36401
imp 36402 95
= 36268 36398
imp 36404 95
all 36405
imp 36406 95
+ 2888 551
= 36282 36408
imp 36409 95
all 36410
imp 36411 95
+ 36408 0
= 36413 8
imp 36414 95
all 36415
imp 36416 95
imp 36417 36286
imp 36412 36418
+ 2885 274
+ 36420 0
= 36421 20
imp 36422 95
all 36423
imp 36424 95
= 36421 8
imp 36426 95
all 36427
imp 36428 95
imp 114 36429
imp 36425 36430
all 36431
+ 1999 276
spec 131 36289 4454
spec 36432 36433 36434
spec 36419 36262 36435
= 35929 35928
imp 36437 95
all 36438
imp 36439 95
= 12131 2888
imp 36441 95
all 36442
imp 36443 95
+ 2888 8
= 36282 36445
imp 36446 95
all 36447
imp 36448 95
imp 16816 36449
imp 36444 36450
+ 2885 0
= 36452 2885
imp 36453 95
all 36454
imp 36455 95
+ 2885 20
+ 36457 0
+ 2885 8
= 36458 36459
imp 36460 95
all 36461
imp 36462 95
imp 114 36463
imp 36456 36464
all 36465
= 9119 118
imp 36467 95
all 36468
imp 36469 95
+ 9118 20
+ 36471 0
= 36472 141
imp 36473 95
all 36474
imp 36475 95
imp 114 36476
imp 36470 36477
all 36478
all 36479
spec 150 1999 4454
spec 36480 1999 36481
spec 36466 9 36482
spec 36451 276 36483
spec 98 1999 4454
mp 36440 36484 36485
mp 987 36486 4454
mp 36407 36436 36487
= 36433 36262
= 36398 0
imp 36490 36417
spec 116 36433 4454
spec 36491 36262 36492
+ 36297 276
= 0 36219
= 36219 0
* 276 234
* 466 12649
= 36498 0
+ 276 36297
+ 0 466
= 2648 36501
spec 18 276 4454
spec 36502 36297 36503
+ 33464 1999
+ 22928 35928
= 36506 0
+ 276 1999
+ 466 35928
= 36509 2648
refl 36508
law 36511
subst 36510 1999 36297 36338 36512
+ 0 35928
= 36506 36514
spec 59 276 4454
refl 36505
law 36517
subst 36515 33464 276 36516 36518
subst 36507 36508 36500 36513 36519
* 466 234
+ 22928 1997
= 36521 36522
* 551 11
+ 2777 22947
= 36524 36525
all 36526
spec 80 276 4454
spec 36527 57 36528
spec 36523 0 36529
subst 36499 36505 36500 36520 36530
subst 36499 36500 36494 36504 36531
= 36219 1997
refl 36262
law 36534
subst 36533 199 234 24815 36535
subst 36496 36497 36494 36532 36536
subst 36495 36262 36494 36537 36535
= 36398 36501
refl 36433
law 36540
subst 36539 1999 36297 36338 36541
subst 36490 36494 36262 36538 36542
mp 36489 36493 36543
mp 36403 36488 36544
mp 36272 36397 36545
mp 36228 36266 36546
= 2648 466
imp 36548 95
all 36549
imp 36550 95
= 2643 551
imp 36552 95
all 36553
imp 36554 95
= 36237 2777
imp 36556 95
all 36557
imp 36558 95
imp 192 36559
imp 36555 36560
= 4842 603
imp 36562 95
all 36563
imp 36564 95
= 23900 4605
imp 36566 95
all 36567
imp 36568 95
imp 114 36569
imp 36565 36570
all 36571
= 4920 118
imp 36573 95
all 36574
imp 36575 95
= 20700 154
imp 36577 95
all 36578
imp 36579 95
imp 114 36580
imp 36576 36581
all 36582
all 36583
spec 163 276 4454
spec 36584 276 36585
spec 36572 199 36586
spec 36561 133 36587
spec 98 276 4454
mp 36551 36588 36589
mp 312 36590 4454
mp 36224 36547 36591
mp 36151 4454 36592
+ 36132 36145
= 36594 0
* 276 153
+ 36596 8
+ 1145 8
* 466 36598
+ 36599 20
= 36600 0
+ 1997 20
= 36600 36602
refl 36597
law 36604
subst 36603 153 118 4454 36605
subst 36601 36598 466 4454 36606
* 133 276
* 20 36608
+ 8 36609
+ 36297 36610
= 0 36600
+ 36297 36609
+ 36613 8
* 276 466
* 118 36615
+ 467 36616
+ 36617 20
= 36618 0
+ 36609 8
+ 36297 36620
+ 36616 20
+ 467 36622
= 36623 23222
+ 36616 0
+ 0 36616
= 36625 36626
spec 18 36609 4454
spec 36627 8 36628
refl 36621
law 36630
subst 36624 36620 36610 36629 36631
+ 36617 0
+ 467 36625
= 36633 36634
spec 36361 36609 36362
spec 36635 8 36636
subst 36619 36621 36611 36632 36637
= 36600 45
= 36599 0
* 20 133
+ 0 36641
* 276 36642
+ 8 1076
* 466 36644
= 36645 0
* 276 36641
+ 1999 36647
* 466 1076
+ 35928 36649
= 36650 0
+ 36297 36647
+ 467 36649
= 36653 23222
= 36649 0
* 20 1978
* 118 2132
= 36657 704
spec 36336 133 36337
refl 36656
law 36660
subst 36658 1978 36608 36659 36661
* 20 276
* 36663 133
* 4474 0
* 118 1997
= 36665 36666
* 313 0
* 133 65
= 36668 36669
all 36670
spec 92 20 4454
spec 36671 276 36672
spec 36667 133 36673
* 8898 133
* 8945 276
= 36676 36297
spec 36336 20 36337
refl 36675
law 36679
subst 36677 8898 36663 36678 36680
= 0 36676
* 8945 0
* 466 704
= 36683 36684
* 2777 0
* 551 65
= 36686 36687
all 36688
spec 92 276 4454
spec 36689 20 36690
spec 36685 133 36691
subst 36682 36675 36647 36692 36680
subst 36655 36675 36664 36681 36693
subst 36655 36664 36656 36674 36694
subst 36655 36656 36609 36662 36695
refl 36652
law 36697
subst 36654 36647 36609 36696 36698
+ 0 36649
= 36650 36700
refl 36648
law 36702
subst 36701 1999 36297 36338 36703
subst 36651 36652 36613 36699 36704
* 466 11
+ 35928 1997
= 36706 36707
spec 36527 0 36528
spec 36708 36641 36709
subst 36646 36648 36613 36705 36710
= 36599 1997
= 36598 0
+ 36641 0
+ 1076 0
+ 0 1076
= 36715 36716
spec 18 36641 4454
spec 36717 0 36718
= 36598 16
= 1999 36297
spec 72 133 4454
spec 36721 20 36722
refl 153
law 36724
subst 36720 152 36641 36723 36725
subst 36713 36714 36642 36719 36726
refl 36596
law 36728
subst 36712 153 36642 36727 36729
subst 36640 36643 36613 36711 36730
subst 36639 36596 36613 36731 36605
subst 36601 36614 36611 36638 36732
subst 36612 36597 36611 36733 36605
+ 36609 36298
+ 36616 36346
= 36736 0
+ 36616 23222
= 36738 36634
* 466 551
* 133 36740
+ 36741 11
+ 36741 0
+ 8 36743
= 36742 36744
all 36745
spec 37 36609 4454
spec 36746 36297 36747
spec 36739 8 36748
subst 36737 36621 36611 36632 36749
+ 36609 13872
+ 36616 36145
= 36752 36625
refl 36751
law 36754
subst 36753 13872 36298 36389 36755
+ 0 36145
= 36594 36757
= 36132 0
* 36608 20
* 36615 118
= 36761 0
* 133 36663
* 276 4474
= 36764 0
* 36641 276
* 1076 0
* 118 1999
= 36767 36768
spec 36671 133 36672
spec 36769 276 36770
* 152 276
* 1145 466
= 36773 36335
refl 36772
law 36775
subst 36774 152 36641 36723 36776
= 0 36773
* 1145 0
* 276 704
= 36779 36780
* 35928 0
* 466 65
= 36782 36783
all 36784
spec 92 133 4454
spec 36785 20 36786
spec 36781 276 36787
subst 36778 36772 36763 36788 36776
subst 36765 36772 36766 36777 36789
subst 36765 36766 36609 36771 36790
* 133 8898
* 276 8945
= 36793 1999
refl 36792
law 36795
subst 36794 8898 36663 36678 36796
* 36615 0
* 276 1997
= 36798 36799
spec 36785 276 36786
spec 36800 20 36801
subst 36762 36792 36763 36797 36802
subst 36762 36763 36609 36791 36803
= 36132 650
refl 36092
law 36806
subst 36805 1978 36608 36659 36807
subst 36759 36760 36609 36804 36808
refl 36152
law 36810
subst 36758 36092 36609 36809 36811
subst 36595 36751 36735 36756 36812
subst 36595 36735 36611 36750 36813
subst 36595 36611 36597 36734 36814
subst 36595 36597 466 36607 36815
mp 36153 36593 36816
intro 36817
mp 36156 36218 36818
intro 36819
mp 36105 4454 4454
intro 36821
intro 36822
mp 36107 4454 36823
intro 36824
dne 36825
mp 36105 36820 36826
intro 36827
mp 312 4454 4454
intro 36829
intro 36830
mp 36107 4454 36831
intro 36832
dne 36833
mp 312 36828 36834
intro 36835
mp 36108 36836 4454
mp 36144 4454 36837
intro 36838
gen 36839
mp 36110 36121 36840
intro 36841
dne 36842
intro 36843
mp 2013 4454 4454
intro 36845
intro 36846
mp 2015 4454 36847
intro 36848
dne 36849
mp 2013 36844 36850
intro 36851
mp 2015 4454 36831
intro 36853
dne 36854
mp 312 36852 36855
intro 36856
mp 2016 36857 4454
mp 36104 4454 36858
intro 36859
gen 36860
mp 2018 36081 36861
intro 36862
dne 36863
intro 36864
intro 36865
intro 36866
intro 36867
gen 36868
gen 36869
gen 36870
gen 36871
gen 36872
mp 2066 36074 36873
intro 36874
+ 2777 276
+ 35928 133
+ 36876 36877
= 36878 0
* 1993 0
+ 36880 1995
* 35712 8
+ 276 133
+ 36882 36883
= 36884 0
+ 76 1995
+ 154 36883
= 36887 333
refl 36886
law 36889
subst 36888 1995 8 4454 36890
+ 70 36883
= 36884 36892
refl 36881
law 36894
subst 36893 1993 20 4454 36895
subst 36885 36886 1266 36891 36896
+ 118 133
+ 36335 36898
+ 36297 36899
= 0 36884
+ 36297 36335
+ 36902 36898
+ 467 552
+ 36904 0
+ 467 22879
= 36905 36906
spec 36361 36335 36362
spec 36907 36898 36908
+ 36902 1995
+ 36904 36883
= 36911 36905
+ 0 276
= 1439 36913
spec 18 133 4454
spec 36914 118 36915
refl 36910
law 36917
subst 36912 1995 36898 36916 36918
+ 0 36883
= 36884 36920
= 36882 0
+ 276 466
* 36923 0
+ 466 551
* 36925 8
= 36926 0
+ 1999 1997
+ 35928 2777
= 36929 0
+ 36297 1997
+ 467 2777
= 36932 23222
= 22947 22918
spec 72 466 4454
spec 36934 0 36935
refl 36931
law 36937
subst 36933 1997 36335 36936 36938
+ 0 2777
= 36929 36940
refl 36928
law 36942
subst 36941 1999 36297 36338 36943
subst 36930 36931 36902 36939 36944
* 36925 0
+ 1997 22947
= 36946 36947
+ 551 8
* 36949 0
+ 22947 65
= 36950 36951
all 36952
spec 86 276 4454
spec 36953 466 36954
spec 36948 0 36955
subst 36927 36928 36902 36945 36956
= 36882 70
+ 0 551
= 2643 36959
spec 18 466 4454
spec 36960 276 36961
refl 36880
law 36963
subst 36958 1993 36923 36962 36964
subst 36922 36924 36902 36957 36965
subst 36921 36880 36902 36966 36895
subst 36885 36910 36903 36919 36967
subst 36885 36903 36900 36909 36968
subst 36901 36881 36900 36969 36895
+ 36335 133
+ 36297 118
+ 36971 36972
+ 552 276
+ 467 133
+ 36974 36975
= 36976 0
+ 36297 36898
+ 36335 36978
+ 552 23222
= 36980 36906
* 20 603
+ 36982 11
+ 36982 0
+ 8 36984
= 36983 36985
all 36986
spec 37 36335 4454
spec 36987 36297 36988
spec 36981 36898 36989
+ 133 36972
+ 36335 36991
+ 276 36975
+ 552 36993
= 36994 22879
= 36993 0
+ 36297 1995
+ 467 36883
= 36998 23222
refl 36997
law 37000
subst 36999 1995 36898 36916 37001
+ 276 23222
+ 467 1439
= 37003 37004
+ 466 11
+ 8 2648
= 37006 37007
all 37008
spec 37 133 4454
spec 37009 36297 37010
spec 37005 118 37011
subst 36996 36997 36978 37002 37012
refl 36992
law 37014
subst 36995 36991 36978 37013 37015
+ 36974 0
+ 552 1439
= 37017 37018
+ 36982 8
+ 37020 0
= 37021 36983
all 37022
spec 26 36335 4454
spec 37023 133 37024
spec 37019 36972 37025
subst 36977 36992 36979 37016 37026
subst 36977 36979 36900 36990 37027
+ 36971 2000
+ 36974 36877
= 37030 37017
= 36877 24484
refl 2000
law 37033
subst 37032 1999 36297 36338 37034
refl 37029
law 37036
subst 37031 2000 36972 37035 37037
+ 0 36877
= 36878 37039
= 36876 36913
refl 1998
law 37042
subst 37041 1997 36335 36936 37043
refl 2001
law 37045
subst 37040 1998 36971 37044 37046
subst 36879 37029 36973 37038 37047
subst 36879 36973 36900 37028 37048
subst 36879 36900 36881 36970 37049
subst 36879 36881 1266 36897 37050
intro 37051
intro 37052
gen 37053
gen 37054
gen 37055
gen 37056
gen 37057
gen 37058
gen 37059
mp 2011 36875 37060
intro 37061
+ 13775 133
* 466 37063
= 37064 0
* 1978 0
+ 37066 1145
* 2132 8
+ 37068 35889
= 37069 0
+ 76 1145
+ 154 35889
= 37072 333
refl 37071
law 37074
subst 37073 1145 8 4454 37075
+ 70 35889
= 37069 37077
refl 37067
law 37079
subst 37078 1978 20 4454 37080
subst 37070 37071 1266 37076 37081
* 0 36608
+ 37083 1076
= 0 37069
+ 37083 1145
* 8 36615
+ 37087 35889
+ 37087 0
= 37088 37089
spec 36336 118 36337
refl 37086
law 37092
subst 37090 1145 1076 37091 37093
+ 0 35889
= 37069 37095
= 37068 0
* 36608 0
* 36615 8
= 37099 0
* 133 36297
* 276 467
= 37102 0
* 11281 276
* 1189 0
* 8 1999
= 37105 37106
spec 92 0 4454
spec 91 133 37108
spec 37107 276 37109
* 1981 276
* 13775 466
= 37112 36335
spec 36721 0 36722
refl 37111
law 37115
subst 37113 1981 11281 37114 37116
= 0 37112
* 13775 0
* 276 65
= 37119 37120
spec 36785 0 36786
spec 37121 276 37122
subst 37118 37111 37101 37123 37116
subst 37103 37111 37104 37117 37124
subst 37103 37104 37083 37110 37125
* 133 1999
* 276 35928
= 37128 1999
refl 37127
law 37130
subst 37129 1999 36297 36338 37131
spec 36800 0 36801
subst 37100 37127 37101 37132 37133
subst 37100 37101 37083 37126 37134
= 37068 70
refl 37066
law 37137
subst 37136 1978 36608 36659 37138
subst 37097 37098 37083 37135 37139
subst 37096 37066 37083 37140 37080
subst 37070 37086 37084 37094 37141
subst 37085 37067 37084 37142 37080
+ 11281 118
* 276 37144
+ 1189 133
* 466 37146
= 37147 0
* 276 11281
+ 37149 1145
* 466 1189
+ 37151 35889
= 37152 0
= 37152 37095
= 37151 0
* 0 1978
* 8 2132
= 37157 65
refl 37156
law 37159
subst 37158 1978 36608 36659 37160
* 36297 133
* 467 0
* 8 1997
= 37163 37164
spec 91 276 37108
spec 37165 133 37166
* 1999 133
* 35928 276
= 37169 36297
refl 37168
law 37171
subst 37170 1999 36297 36338 37172
= 0 37169
spec 36689 0 36690
spec 36784 133 37175
subst 37174 37168 37149 37176 37172
subst 37155 37168 37162 37173 37177
subst 37155 37162 37156 37167 37178
subst 37155 37156 37083 37161 37179
refl 37150
law 37181
subst 37154 37149 37083 37180 37182
subst 37153 37086 37084 37094 37183
* 466 28566
+ 37151 1997
= 37185 37186
spec 36527 11281 36528
spec 37187 118 37188
subst 37148 37150 37084 37184 37189
= 37064 1997
= 37063 24484
refl 1982
law 37193
subst 37192 1981 11281 37114 37194
refl 1983
law 37196
subst 37191 1982 37144 37195 37197
subst 37065 37145 37084 37190 37198
subst 37065 37084 37067 37143 37199
subst 37065 37067 1266 37082 37200
intro 37201
intro 37202
gen 37203
gen 37204
gen 37205
gen 37206
gen 37207
gen 37208
mp 1992 37062 37209
intro 37210
= 303 0
= 24946 76
refl 1817
law 37214
subst 37213 20 0 4454 37215
= 303 650
refl 243
law 37218
subst 37217 118 8 4454 37219
subst 37212 1817 65 37216 37220
intro 37221
intro 37222
gen 37223
gen 37224
gen 37225
gen 37226
mp 1977 37211 37227
intro 37228
+ 9764 8
= 0 37230
= 37230 0
spec 6 0 4454
= 37230 16
refl 1965
law 37235
subst 37234 1964 1 10701 37236
subst 37232 5 0 37233 37237
subst 37231 1965 0 37238 37236
subst 320 0 1965 37239 4454
intro 37240
gen 37241
gen 37242
gen 37243
mp 1970 37229 37244
intro 37245
gen 24815
mp 1963 37246 37247
intro 37248
= 1995 0
+ 8 20
+ 20 118
= 37252 28
refl 37251
law 37254
subst 37253 20 0 4454 37255
= 1995 13998
refl 1954
law 37258
subst 37257 118 8 4454 37259
subst 37250 37251 11 37256 37260
intro 37261
intro 37262
gen 37263
gen 37264
gen 37265
gen 37266
mp 1961 37249 37267
intro 37268
* 133 466
s 37270
+ 37271 0
= 37272 1921
imp 37273 95
all 37274
imp 37275 95
+ 1926 37270
= 20 37277
imp 37278 95
all 37279
imp 37280 95
imp 37281 95
imp 37276 37282
imp 37283 95
imp 37284 95
imp 1918 37285
imp 37286 95
imp 37287 95
imp 461 37288
imp 37289 95
imp 37290 95
all 37291
imp 37292 95
imp 37293 95
all 37294
imp 37295 95
imp 33046 1122
all 37297
all 37298
= 275 33054
imp 37300 95
all 37301
imp 37302 95
+ 33059 133
= 20 37304
imp 37305 95
all 37306
imp 37307 95
imp 37308 95
imp 37303 37309
imp 37310 95
imp 37311 95
imp 37299 37312
imp 37313 95
imp 37314 95
imp 461 37315
imp 37316 95
imp 37317 95
all 37318
imp 37319 95
imp 37320 95
all 37321
imp 37322 95
= 298 33054
imp 37324 95
all 37325
imp 37326 95
+ 33059 118
= 20 37328
imp 37329 95
all 37330
imp 37331 95
imp 37332 95
imp 37327 37333
imp 37334 95
imp 37335 95
imp 37299 37336
imp 37337 95
imp 37338 95
imp 461 37339
imp 37340 95
imp 37341 95
all 37342
imp 37343 95
imp 37344 95
all 37345
imp 37346 95
imp 37347 110
imp 37323 37348
imp 33129 1463
all 37350
all 37351
= 275 33135
imp 37353 95
all 37354
imp 37355 95
+ 33140 133
= 20 37357
imp 37358 95
all 37359
imp 37360 95
imp 37361 95
imp 37356 37362
imp 37363 95
imp 37364 95
imp 37352 37365
imp 37366 95
imp 37367 95
imp 461 37368
imp 37369 95
imp 37370 95
all 37371
imp 37372 95
imp 37373 95
all 37374
imp 37375 95
imp 37352 33149
imp 37377 95
imp 37378 95
imp 461 37379
imp 37380 95
imp 37381 95
all 37382
imp 37383 95
imp 37384 95
all 37385
imp 37386 95
imp 37387 110
imp 37376 37388
all 37389
* 8 2145
s 37391
+ 37392 0
= 37393 472
imp 37394 95
all 37395
imp 37396 95
+ 477 37391
= 133 37398
imp 37399 95
all 37400
imp 37401 95
imp 37402 95
imp 37397 37403
imp 37404 95
imp 396 37405
imp 602 37406
all 37407
all 37408
imp 37409 674
imp 37410 95
imp 37411 95
imp 461 37412
imp 37413 95
imp 37414 95
all 37415
imp 37416 95
imp 37417 95
all 37418
imp 37419 95
imp 37409 638
imp 37421 95
imp 37422 95
imp 461 37423
imp 37424 95
imp 37425 95
all 37426
imp 37427 95
imp 37428 95
all 37429
imp 37430 95
imp 37431 110
imp 37420 37432
all 37433
all 37434
spec 690 118 4454
spec 37435 174 37436
spec 37390 0 37437
spec 37349 1659 37438
mp 1946 37439 4454
imp 1372 1479
imp 37441 95
imp 37442 95
imp 461 37443
imp 37444 95
imp 37445 95
all 37446
imp 37447 95
imp 37448 95
all 37449
imp 37450 95
= 4507 33054
imp 37452 95
all 37453
imp 37454 95
+ 33059 4505
= 20 37456
imp 37457 95
all 37458
imp 37459 95
imp 37460 95
imp 37455 37461
imp 37462 95
imp 37463 95
imp 37299 37464
imp 37465 95
imp 37466 95
imp 461 37467
imp 37468 95
imp 37469 95
all 37470
imp 37471 95
imp 37472 95
all 37473
imp 37474 95
imp 37451 37475
imp 987 1463
all 37477
all 37478
imp 37479 1064
imp 37480 95
imp 37481 95
imp 461 37482
imp 37483 95
imp 37484 95
all 37485
imp 37486 95
imp 37487 95
all 37488
imp 37489 95
imp 550 1463
all 37491
all 37492
* 118 603
s 37494
+ 37495 0
= 37496 573
imp 37497 95
all 37498
imp 37499 95
+ 578 37494
= 20 37501
imp 37502 95
all 37503
imp 37504 95
imp 37505 95
imp 37500 37506
imp 37507 95
imp 37508 95
imp 37493 37509
imp 37510 95
imp 37511 95
imp 461 37512
imp 37513 95
imp 37514 95
all 37515
imp 37516 95
imp 37517 95
all 37518
imp 37519 95
imp 37490 37520
all 37521
spec 1105 118 4454
spec 37522 20 37523
spec 37476 8 37524
mp 685 37525 4454
mp 37296 37440 37526
intro 37527
intro 37528
gen 37529
gen 37530
gen 37531
gen 37532
mp 1953 37269 37533
intro 37534
imp 1879 486
all 37536
all 37537
imp 37538 1898
imp 37539 95
imp 37540 95
imp 461 37541
imp 37542 95
imp 37543 95
all 37544
imp 37545 95
imp 37546 95
all 37547
imp 37548 95
s 24967
+ 37550 0
= 37551 1884
imp 37552 95
all 37553
imp 37554 95
+ 1889 24967
= 20 37556
imp 37557 95
all 37558
imp 37559 95
imp 37560 95
imp 37555 37561
imp 37562 95
imp 37563 95
imp 37538 37564
imp 37565 95
imp 37566 95
imp 461 37567
imp 37568 95
imp 37569 95
all 37570
imp 37571 95
imp 37572 95
all 37573
imp 37574 95
imp 513 37575
spec 1105 0 4454
spec 1104 1 37577
spec 37576 57 37578
mp 1219 37579 4465
subst 37549 61 0 10760 37580
gen 37581
mp 1910 37535 37582
intro 37583
imp 232 1638
+ 13925 0
= 37586 1
imp 37587 95
imp 225 37588
imp 37589 95
imp 37590 95
all 37591
imp 37592 95
imp 695 37593
imp 37594 95
imp 37585 37595
imp 37596 95
= 333 1
imp 37598 95
imp 242 37599
imp 37600 95
imp 37601 95
all 37602
imp 37603 95
imp 238 37604
imp 37605 95
imp 332 37606
imp 37607 95
imp 37608 110
imp 32491 37609
= 153 1
imp 37611 95
imp 312 37612
imp 37613 95
imp 37614 95
all 37615
imp 37616 95
imp 768 37617
imp 37618 95
imp 2012 37619
imp 37620 95
imp 32502 110
imp 37621 37622
all 37623
all 37610
all 37625
spec 349 1 4454
spec 37626 8 37627
spec 37624 0 37628
spec 37610 1 37629
mp 1872 37630 4454
intro 5636
mp 37585 4454 37632
* 8 1
+ 37634 1
= 37635 1
imp 37636 95
imp 695 37637
imp 37638 95
spec 37591 1 4454
mp 695 4454 4454
+ 13925 1
= 37642 0
= 37642 2
mul0 8
law 37645
refl 37635
law 37647
subst 37644 37634 1 37646 37648
subst 37643 10253 1 10685 37649
mp 37636 37641 37650
intro 37651
mp 37639 37640 37652
intro 37653
intro 37654
mp 37594 37633 37655
intro 37656
mp 37597 37631 37657
intro 37658
gen 37659
gen 37660
mp 1875 37584 37661
intro 37662
+ 76 1
= 37664 1
imp 37665 95
all 37666
imp 37667 95
imp 37668 95
imp 695 37669
imp 37670 95
imp 695 37671
imp 37672 95
imp 37585 37673
imp 37674 95
= 1285 1
imp 37676 95
all 37677
imp 37678 95
imp 37679 95
imp 1043 37680
imp 37681 95
imp 238 37682
imp 37683 95
imp 233 37684
imp 37685 95
= 1247 1
imp 37687 95
all 37688
imp 37689 95
imp 37690 95
imp 225 37691
imp 37692 95
imp 238 37693
imp 37694 95
imp 332 37695
imp 37696 95
imp 37697 110
imp 37686 37698
= 13831 1
imp 37700 95
all 37701
imp 37702 95
imp 37703 95
imp 4396 37704
imp 37705 95
imp 768 37706
imp 37707 95
imp 2012 37708
imp 37709 95
= 13844 1
imp 37711 95
all 37712
imp 37713 95
imp 37714 95
imp 242 37715
imp 37716 95
imp 768 37717
imp 37718 95
imp 6605 37719
imp 37720 95
imp 37721 110
imp 37710 37722
all 37723
all 37699
all 37725
spec 1301 1 4454
spec 37726 8 37727
spec 37724 0 37728
spec 37699 1 37729
mp 1858 37730 4454
spec 37666 1 4454
mp 37636 37732 37650
intro 37733
mp 37668 37641 37734
intro 37735
intro 37736
mp 37672 37633 37737
intro 37738
mp 37675 37731 37739
intro 37740
gen 37741
gen 37742
mp 1861 37663 37743
intro 37744
imp 1637 95
spec 204 0 4454
mp 198 37747 4454
imp 1691 197
imp 1136 1700
imp 37750 95
imp 37751 95
all 37752
imp 37753 95
imp 238 37754
imp 1687 37755
imp 37756 95
imp 332 37757
imp 37758 95
imp 37759 95
imp 37749 37760
imp 37761 95
imp 37762 95
all 37763
imp 37764 95
imp 1443 197
= 298 467
imp 37767 95
all 37768
imp 37769 95
imp 37770 95
imp 730 37771
imp 37772 95
imp 37773 95
imp 37490 37774
imp 37775 95
imp 37776 95
all 37777
imp 37778 95
imp 695 37779
imp 1438 37780
imp 37781 95
imp 1235 37782
imp 37783 95
imp 37784 95
imp 37766 37785
imp 37786 95
imp 37787 95
all 37788
imp 37789 95
subst 1264 8 199 4454 13921
= 1779 467
imp 37792 95
all 37793
imp 37794 95
imp 37795 95
imp 1777 37796
imp 37797 95
imp 37798 95
imp 37490 37799
imp 37800 95
imp 37801 95
all 37802
imp 37803 95
imp 1773 37804
imp 1438 37805
imp 37806 95
imp 1769 37807
imp 37808 95
imp 37809 95
imp 37766 37810
imp 37811 95
imp 37812 95
all 37813
imp 37814 95
spec 1805 20 4454
imp 1314 95
imp 940 95
imp 37818 242
spec 272 20 4454
spec 37819 57 37820
mp 37817 37821 4454
mp 1310 37816 37822
spec 37815 0 37823
subst 37790 199 8 37791 37824
mp 37765 4454 37825
intro 37826
gen 37827
mp 202 37748 37828
intro 37829
dne 37830
mp 1845 4454 37831
intro 37832
spec 1843 1 4454
imp 1314 1638
imp 465 619
all 37836
all 37837
imp 37838 502
imp 37839 95
imp 37840 95
imp 461 37841
imp 37842 95
imp 37843 95
all 37844
imp 37845 95
imp 37846 95
all 37847
imp 37848 95
imp 37849 1745
imp 37850 95
imp 37851 95
all 37852
imp 37853 95
imp 264 37854
imp 1310 37855
imp 37856 95
imp 1640 37857
imp 37858 95
imp 37859 95
imp 37835 37860
imp 37861 95
subst 2415 0 1 4454 14115
spec 1838 8 4454
subst 37862 1 0 37863 37864
mp 1680 37834 37865
intro 37866
mp 1845 4454 37867
intro 37868
mp 198 37833 37869
intro 37870
dne 37871
mp 1845 4454 37872
intro 37873
imp 1314 37862
spec 1841 8 4454
spec 37875 0 37876
mp 1637 37877 4454
mp 1680 37834 37878
intro 37879
mp 1845 4454 37880
intro 37881
mp 37746 37874 37882
intro 37883
dne 37884
gen 37885
gen 37886
mp 1847 37745 37887
intro 37888
mp 1639 4454 37632
mp 1640 4454 37632
spec 187 57 4454
imp 127 1767
imp 1310 37893
imp 114 1767
imp 1644 37895
all 37896
spec 131 445 4454
spec 37897 8 37898
spec 37894 57 37899
mp 1644 37900 4454
mp 1637 37901 4454
mp 2546 37892 37902
intro 37903
dne 37904
intro 37905
intro 37906
mp 1674 37891 37907
intro 37908
mp 1677 37890 37909
intro 37910
intro 37911
gen 37912
gen 37913
mp 1842 37889 37914
intro 37915
mp 1811 4454 37632
mp 1812 4454 37632
spec 187 1 4454
= 5 1
imp 37920 95
all 37921
imp 37922 95
imp 103 264
imp 1816 37924
imp 114 264
imp 695 37926
all 37927
spec 131 57 4454
spec 37928 1 37929
spec 37925 1 37930
mp 1816 37931 4454
spec 98 1 4454
mp 37923 37932 37933
mp 1816 37919 37934
intro 37935
dne 37936
intro 37937
intro 37938
mp 1832 37918 37939
intro 37940
mp 1835 37917 37941
intro 37942
gen 37943
mp 1839 37916 37944
intro 37945
s 9
= 37947 1
imp 37948 197
= 234 470
imp 37950 95
all 37951
imp 37952 95
= 11 1778
imp 37954 95
all 37955
imp 37956 95
s 1778
+ 37958 0
= 37959 1330
imp 37960 95
all 37961
imp 37962 95
imp 37963 95
imp 37957 37964
imp 37965 95
imp 37966 95
imp 1329 37967
imp 37968 95
imp 37969 95
all 37970
imp 37971 95
imp 37953 37972
imp 1310 37973
imp 37974 95
imp 37949 37975
imp 37976 95
imp 37977 95
imp 1315 37978
imp 37979 95
imp 37980 95
all 37981
imp 37982 95
imp 1803 37983
all 37984
imp 1637 197
= 446 1659
imp 37987 95
all 37988
imp 37989 95
imp 37990 95
imp 1810 37991
imp 37992 95
imp 37993 95
imp 1075 37994
imp 37995 95
imp 37996 95
all 37997
imp 37998 95
imp 3298 37999
imp 1644 38000
imp 38001 95
imp 3294 38002
imp 38003 95
imp 38004 95
imp 37986 38005
imp 38006 95
imp 38007 95
all 38008
imp 38009 95
ind 1803
imp 3293 1638
= 446 1817
imp 38013 95
all 38014
imp 38015 95
imp 38016 95
imp 1810 38017
imp 38018 95
imp 38019 95
imp 513 38020
imp 38021 95
imp 38022 95
all 38023
imp 38024 95
imp 3298 38025
imp 1767 38026
imp 38027 95
imp 38012 38028
imp 38029 95
imp 38030 95
imp 1811 38031
imp 38032 95
spec 38008 1 4454
spec 1682 0 4454
spec 1681 57 38035
mp 1767 38036 4454
mp 38033 38034 38037
intro 38038
mp 38010 38011 38039
= 470 1
imp 38041 197
= 234 1778
imp 38043 95
all 38044
imp 38045 95
= 11 571
imp 38047 95
all 38048
imp 38049 95
s 571
+ 38051 0
= 38052 1189
imp 38053 95
all 38054
imp 38055 95
imp 38056 95
imp 38050 38057
imp 38058 95
imp 38059 95
imp 1136 38060
imp 38061 95
imp 38062 95
all 38063
imp 38064 95
imp 38046 38065
imp 1687 38066
imp 38067 95
imp 38042 38068
imp 38069 95
imp 38070 95
imp 37749 38071
imp 38072 95
imp 38073 95
all 38074
imp 38075 95
= 234 297
imp 38077 95
all 38078
imp 38079 95
= 174 1
imp 38081 197
= 11 274
imp 38083 95
all 38084
imp 38085 95
+ 571 0
= 38087 1189
imp 38088 95
all 38089
imp 38090 95
imp 38091 95
imp 38086 38092
imp 38093 95
imp 38094 95
imp 1136 38095
imp 38096 95
imp 38097 95
all 38098
imp 38099 95
imp 38080 38100
imp 1687 38101
imp 38102 95
imp 38082 38103
imp 38104 95
imp 38105 95
imp 37749 38106
imp 38107 95
imp 38108 38100
imp 38080 38109
imp 1687 38110
imp 37787 37779
imp 695 38112
imp 1438 38113
all 38114
spec 1356 20 4454
spec 38115 9 38116
spec 38111 0 38117
mp 1310 38118 4454
spec 521 8 4454
mp 1773 38119 38120
mp 1800 38121 4454
= 1778 1
imp 38123 197
= 234 571
imp 38125 95
all 38126
imp 38127 95
= 11 1919
imp 38129 95
all 38130
imp 38131 95
s 1919
+ 38133 0
= 38134 467
imp 38135 95
all 38136
imp 38137 95
imp 38138 95
imp 38132 38139
imp 38140 95
imp 38141 95
imp 37490 38142
imp 38143 95
imp 38144 95
all 38145
imp 38146 95
imp 38128 38147
imp 1438 38148
imp 38149 95
imp 38124 38150
imp 38151 95
imp 38152 95
imp 37766 38153
imp 38154 95
imp 38155 95
all 38156
imp 38157 95
imp 1691 1768
imp 38041 1768
imp 1915 1122
all 38161
all 38162
imp 38163 1935
imp 38164 95
imp 38165 95
imp 461 38166
imp 38167 95
imp 38168 95
all 38169
imp 38170 95
imp 38171 95
all 38172
imp 38173 95
imp 38174 38060
imp 38175 95
imp 38176 95
all 38177
imp 38178 95
imp 38046 38179
imp 1687 38180
imp 38181 95
imp 38160 38182
imp 38183 95
imp 38184 95
imp 38159 38185
imp 38186 95
spec 38156 9 4454
imp 1443 38081
imp 197 38081
imp 33046 1463
all 38191
all 38192
imp 38193 37336
imp 38194 95
imp 38195 95
imp 461 38196
imp 38197 95
imp 38198 95
all 38199
imp 38200 95
imp 38201 95
all 38202
imp 38203 95
= 175 467
imp 38205 95
all 38206
imp 38207 95
imp 38208 95
imp 210 38209
imp 38210 95
imp 38211 95
imp 38204 38212
imp 38213 95
imp 38214 95
all 38215
imp 38216 95
imp 264 38217
imp 1438 38218
imp 38219 95
imp 38190 38220
imp 38221 95
imp 38222 95
imp 38189 38223
imp 38224 95
= 35548 1778
imp 38226 95
all 38227
imp 38228 95
+ 36663 0
= 38230 8
imp 38231 95
all 38232
imp 38233 95
= 11 36663
imp 38235 95
all 38236
imp 38237 95
= 1330 0
imp 38238 38239
imp 38234 38240
spec 220 650 4454
spec 38241 470 38242
= 38052 8
imp 38244 95
all 38245
imp 38246 95
imp 38247 95
imp 38248 38050
spec 1305 470 4454
spec 38249 650 38250
mp 37964 38251 4454
mp 38229 38243 38252
mp 1783 38253 4454
imp 550 619
all 38255
all 38256
= 4476 573
imp 38258 95
all 38259
imp 38260 95
+ 578 4474
= 20 38262
imp 38263 95
all 38264
imp 38265 95
imp 38266 95
imp 38261 38267
imp 38268 95
imp 38269 95
imp 38257 38270
imp 38271 95
imp 38272 95
imp 461 38273
imp 38274 95
imp 38275 95
all 38276
imp 38277 95
imp 38278 95
all 38279
imp 38280 95
imp 38174 38225
imp 1438 38282
= 446 466
imp 38284 95
all 38285
imp 38286 95
imp 2652 232
= 175 552
imp 38289 95
all 38290
imp 38291 95
imp 38292 95
imp 210 38293
imp 38294 95
imp 38295 95
imp 37431 38296
imp 38297 95
imp 38298 95
all 38299
imp 38300 95
imp 264 38301
imp 38287 38302
imp 38303 95
imp 1737 38304
imp 38305 95
imp 38306 95
imp 38288 38307
imp 38308 95
imp 37490 38309
imp 38287 38310
all 38311
spec 1762 118 4454
spec 38312 9 38313
spec 38283 650 38314
mp 1687 38315 4454
= 4507 1921
imp 38317 95
all 38318
imp 38319 95
+ 1926 4505
= 20 38321
imp 38322 95
all 38323
imp 38324 95
imp 38325 95
imp 38320 38326
imp 38327 95
imp 38328 95
imp 38163 38329
imp 38330 95
imp 38331 95
imp 461 38332
imp 38333 95
imp 38334 95
all 38335
imp 38336 95
imp 38337 95
all 38338
imp 38339 95
imp 1413 38340
spec 37522 8 37523
spec 38341 0 38342
mp 1329 38343 4454
mp 38281 38316 38344
subst 38225 650 470 38254 38345
mp 38187 38188 38346
intro 38347
mp 38158 4454 38348
intro 38349
imp 38041 232
imp 1413 38060
imp 38352 95
imp 38353 95
all 38354
imp 38355 95
imp 38046 38356
imp 1687 38357
imp 38358 95
imp 38351 38359
imp 38360 95
imp 38361 95
imp 1692 38362
imp 38363 95
spec 38156 8 4454
imp 38123 231
imp 1490 38142
imp 38367 95
imp 38368 95
all 38369
imp 38370 95
imp 38128 38371
imp 1438 38372
imp 38373 95
imp 38366 38374
imp 38375 95
imp 38376 95
imp 1444 38377
imp 38378 95
imp 38056 38379
imp 38050 38380
imp 1413 38381
imp 38128 38382
imp 1438 38383
= 234 1919
imp 38385 95
all 38386
imp 38387 95
= 571 1
imp 38389 232
= 11 33052
imp 38391 95
all 38392
imp 38393 95
s 33052
+ 38395 0
= 38396 552
imp 38397 95
all 38398
imp 38399 95
imp 38400 95
imp 38394 38401
imp 38402 95
imp 38403 95
imp 37431 38404
imp 38405 95
imp 38406 95
all 38407
imp 38408 95
imp 38388 38409
imp 38287 38410
imp 38411 95
imp 38390 38412
imp 38413 95
imp 38414 95
imp 38288 38415
imp 38416 95
imp 38138 38417
imp 38132 38418
imp 37490 38419
imp 38388 38420
imp 38287 38421
all 38422
= 446 551
imp 38424 95
all 38425
imp 38426 95
imp 987 37406
all 38428
all 38429
imp 38430 1064
imp 38431 95
imp 38432 95
imp 461 38433
imp 38434 95
imp 38435 95
all 38436
imp 38437 95
imp 38438 95
all 38439
imp 38440 95
= 298 552
imp 38442 95
all 38443
imp 38444 95
imp 2647 232
* 8 2067
s 38447
+ 38448 0
= 38449 472
imp 38450 95
all 38451
imp 38452 95
+ 477 38447
= 133 38454
imp 38455 95
all 38456
imp 38457 95
imp 38458 95
imp 38453 38459
imp 38460 95
imp 396 38461
imp 602 38462
all 38463
all 38464
imp 38465 638
imp 38466 95
imp 38467 95
imp 461 38468
imp 38469 95
imp 38470 95
all 38471
imp 38472 95
imp 38473 95
all 38474
imp 38475 95
= 275 604
imp 38477 95
all 38478
imp 38479 95
imp 38480 95
imp 772 38481
imp 38482 95
imp 38483 95
imp 38476 38484
imp 38485 95
imp 38486 95
all 38487
imp 38488 95
imp 238 38489
imp 38427 38490
imp 38491 95
imp 233 38492
imp 38493 95
imp 38494 95
imp 38446 38495
imp 38496 95
imp 38445 38497
imp 730 38498
imp 38441 38499
imp 238 38500
imp 38427 38501
all 38502
all 38503
spec 1721 118 4454
spec 38504 470 38505
spec 38423 8 38506
spec 38384 0 38507
mp 1687 38508 4454
spec 521 174 4454
mp 38046 38509 38510
mp 1329 38511 4454
= 298 1778
imp 38513 95
all 38514
imp 38515 95
= 28 274
imp 38517 95
all 38518
imp 38519 95
imp 1524 114
imp 38520 38521
spec 131 0 4454
spec 130 174 38523
spec 38522 470 38524
mp 1777 38525 4454
spec 108 174 4454
mp 38516 38526 38527
mp 37957 38512 38528
mp 37963 38529 4454
mp 38364 38365 38530
intro 38531
mp 38158 4454 38532
intro 38533
mp 37964 38350 38534
intro 38535
dne 38536
intro 38537
mp 1783 4454 4454
intro 38539
intro 38540
mp 1785 4454 38541
intro 38542
dne 38543
mp 1783 38538 38544
intro 38545
mp 1777 4454 4454
intro 38547
intro 38548
mp 1785 4454 38549
intro 38550
dne 38551
mp 1777 38546 38552
intro 38553
mp 1786 4454 4454
intro 38555
intro 38556
mp 1788 4454 38557
intro 38558
dne 38559
mp 1786 38554 38560
intro 38561
mp 1329 4454 4454
intro 38563
intro 38564
mp 1788 4454 38565
intro 38566
dne 38567
mp 1329 38562 38568
intro 38569
mp 1789 38570 4454
mp 38158 4454 38571
intro 38572
gen 38573
mp 1791 38122 38574
intro 38575
dne 38576
mp 38076 4454 38577
intro 38578
gen 38579
mp 1802 4454 38580
intro 38581
dne 38582
intro 38583
gen 38584
mp 37985 38040 38585
intro 38586
gen 38587
mp 1806 37946 38588
intro 38589
= 10 1659
imp 38591 95
all 38592
imp 38593 95
imp 1691 231
= 298 1189
imp 38596 95
all 38597
imp 38598 95
imp 38599 95
imp 730 38600
imp 38601 95
imp 38602 95
imp 37451 38603
imp 38604 95
imp 38605 95
all 38606
imp 38607 95
imp 695 38608
imp 1687 38609
imp 38610 95
imp 35466 38611
imp 38612 95
imp 38613 95
imp 38595 38614
imp 38615 95
imp 1741 38616
imp 210 38617
imp 649 38618
imp 695 38619
imp 1687 38620
imp 1443 232
imp 602 1463
all 38623
all 38624
imp 38625 638
imp 38626 95
imp 38627 95
imp 461 38628
imp 38629 95
imp 38630 95
all 38631
imp 38632 95
imp 38633 95
all 38634
imp 38635 95
= 275 467
imp 38637 95
all 38638
imp 38639 95
imp 38640 95
imp 772 38641
imp 38642 95
imp 38643 95
imp 38636 38644
imp 38645 95
imp 38646 95
all 38647
imp 38648 95
imp 238 38649
imp 1438 38650
imp 38651 95
imp 233 38652
imp 38653 95
imp 38654 95
imp 38622 38655
imp 38656 95
imp 38599 38657
imp 730 38658
imp 1136 38659
imp 238 38660
imp 1438 38661
all 38662
= 275 552
imp 38664 95
all 38665
imp 38666 95
imp 38667 95
imp 772 38668
imp 38669 95
imp 38670 95
imp 37431 38671
imp 38672 95
imp 38673 95
all 38674
imp 38675 95
imp 238 38676
imp 38287 38677
imp 38678 95
imp 233 38679
imp 38680 95
imp 38681 95
imp 38288 38682
imp 38683 95
imp 37770 38684
imp 730 38685
imp 37490 38686
imp 238 38687
imp 38287 38688
all 38689
all 38690
spec 1721 20 4454
spec 38691 0 38692
spec 38663 8 38693
spec 38621 0 38694
mp 1310 38695 4454
imp 649 264
imp 1136 264
all 38698
spec 1187 20 4454
imp 1767 264
imp 2362 38701
spec 37928 445 37929
spec 38702 20 38703
spec 108 57 4454
mp 2362 38704 38705
mp 1310 38706 4454
mp 238 38700 38707
spec 38699 8 38708
spec 38697 0 38709
mp 1075 38710 4454
mp 264 38696 38711
mp 1075 38712 4454
spec 98 0 4454
mp 98 38713 38714
+ 448 0
= 38716 1659
imp 38717 95
all 38718
imp 38719 95
= 10 448
imp 38721 95
all 38722
imp 38723 95
= 175 31652
imp 38725 95
all 38726
imp 38727 95
= 31653 8
imp 38729 95
all 38730
imp 38731 95
imp 38732 192
imp 38728 38733
s 61
spec 31398 38735 31399
spec 38734 4472 38736
= 199 38735
imp 24798 192
spec 116 199 4454
spec 38739 38735 38740
= 0 448
= 448 0
= 448 199
refl 38735
law 38745
subst 38744 61 0 10760 38746
subst 38743 199 14089 24814 38747
subst 38743 14089 234 24800 38748
subst 38742 38735 234 38749 38746
subst 24798 234 38735 38750 24815
mp 38738 38741 38751
mp 38724 38737 38752
= 333 1659
imp 38754 95
all 38755
imp 38756 95
= 38716 154
imp 38758 95
all 38759
imp 38760 95
= 31653 152
imp 38762 95
all 38763
imp 38764 95
= 153 8
imp 38766 95
all 38767
imp 38768 95
imp 38769 38732
imp 38765 38770
+ 31596 0
= 38772 20
imp 38773 95
all 38774
imp 38775 95
= 38772 8
imp 38777 95
all 38778
imp 38779 95
imp 114 38780
imp 38776 38781
all 38782
spec 131 38735 4454
spec 38783 76 38784
spec 38771 4472 38785
= 31653 313
imp 38787 95
all 38788
imp 38789 95
imp 114 38790
imp 695 38791
imp 1687 38792
= 31653 13775
imp 38794 95
all 38795
imp 38796 95
imp 114 38797
imp 695 38798
imp 1438 38799
all 38800
spec 31670 20 31671
spec 38801 0 38802
spec 38793 0 38803
mp 1310 38804 4454
mp 264 38805 38711
mp 98 38806 38714
mp 38761 38786 38807
= 154 0
imp 38809 38769
spec 116 76 4454
spec 38810 4472 38811
spec 12928 0 12929
mp 11966 38812 38813
mp 38757 38808 38814
mp 38720 38753 38815
mp 38594 38715 38816
intro 38817
intro 38818
gen 38819
gen 38820
gen 38821
mp 1763 38590 38822
intro 38823
= 13774 154
imp 38825 95
all 38826
imp 38827 95
= 1724 13773
imp 38829 95
all 38830
imp 38831 95
* 277 118
= 1147 38833
imp 38834 95
all 38835
imp 38836 95
+ 38833 0
= 38838 8
imp 38839 95
all 38840
imp 38841 95
= 1147 8
imp 38843 95
all 38844
imp 38845 95
imp 38842 38846
imp 38837 38847
s 35889
+ 38849 0
= 38850 20
imp 38851 95
all 38852
imp 38853 95
= 38850 8
imp 38855 95
all 38856
imp 38857 95
imp 114 38858
imp 38854 38859
all 38860
* 297 8
s 154
spec 131 38863 4454
spec 38861 38862 38864
spec 38848 76 38865
+ 152 57
+ 38867 0
= 38868 13773
imp 38869 95
all 38870
imp 38871 95
= 1724 38867
imp 38873 95
all 38874
imp 38875 95
+ 1145 57
= 1147 38877
imp 38878 95
all 38879
imp 38880 95
+ 38877 0
= 38882 8
imp 38883 95
all 38884
imp 38885 95
imp 38886 38846
imp 38881 38887
+ 154 57
spec 38861 38889 38864
spec 38888 38862 38890
= 38863 38889
= 1723 0
imp 38893 38846
spec 116 38863 4454
spec 38894 38889 38895
+ 57 1659
= 0 38867
= 38867 0
+ 1659 57
= 36714 36642
spec 18 1659 4454
spec 38901 57 38902
= 38867 14089
spec 11282 8 11283
refl 38889
law 38906
subst 38904 154 1659 38905 38907
subst 38899 38900 38897 38903 38908
subst 38898 38889 38897 38909 38907
s 1659
+ 36641 57
= 0 38912
= 38912 0
+ 1659 1
s 38915
+ 36641 1
s 38917
= 38918 199
add0 1659
law 38920
refl 38916
law 38922
subst 38919 38915 1659 38921 38923
addS 1659 1
law 38925
subst 38914 38916 38911 38924 38926
refl 38900
law 38928
subst 38913 38900 38911 38927 38929
= 1723 199
refl 38863
law 38932
subst 38931 154 1659 38905 38933
subst 38893 38911 38900 38930 38934
subst 38893 38900 38897 38903 38935
subst 38893 38897 38889 38910 38936
mp 38892 38896 38937
mp 38876 38891 38938
+ 152 20
+ 38940 0
= 38941 13773
imp 38942 95
all 38943
imp 38944 95
= 38868 38940
imp 38946 95
all 38947
imp 38948 95
+ 1145 118
= 38882 38950
imp 38951 95
all 38952
imp 38953 95
+ 38950 0
= 38955 8
imp 38956 95
all 38957
imp 38958 95
imp 38959 38886
imp 38954 38960
+ 35889 57
+ 38962 0
= 38963 20
imp 38964 95
all 38965
imp 38966 95
= 38963 8
imp 38968 95
all 38969
imp 38970 95
imp 114 38971
imp 38967 38972
all 38973
+ 154 8
spec 131 38889 4454
spec 38974 38975 38976
spec 38961 38862 38977
= 153 152
imp 38979 95
all 38980
imp 38981 95
+ 1145 0
= 38983 1145
imp 38984 95
all 38985
imp 38986 95
= 38882 36598
imp 38988 95
all 38989
imp 38990 95
imp 264 38991
imp 38987 38992
+ 35889 0
= 38994 35889
imp 38995 95
all 38996
imp 38997 95
+ 35889 20
+ 38999 0
+ 35889 8
= 39000 39001
imp 39002 95
all 39003
imp 39004 95
imp 114 39005
imp 38998 39006
all 39007
= 2988 118
imp 39009 95
all 39010
imp 39011 95
+ 2987 20
+ 39013 0
= 39014 141
imp 39015 95
all 39016
imp 39017 95
imp 114 39018
imp 39012 39019
all 39020
all 39021
spec 150 154 4454
spec 39022 154 39023
spec 39008 57 39024
spec 38993 8 39025
spec 98 154 4454
mp 38982 39026 39027
mp 695 39028 4454
mp 38949 38978 39029
= 38975 38862
= 38940 0
imp 39032 38959
spec 116 38975 4454
spec 39033 38862 39034
+ 8 1659
= 0 13773
= 13773 0
* 10015 8
* 10966 20
= 39040 0
+ 447 154
+ 4069 152
= 39043 0
+ 8 154
+ 20 152
= 39046 28
refl 39045
law 39048
subst 39047 154 1659 38905 39049
+ 0 152
= 39043 39051
refl 39042
law 39053
subst 39052 447 8 10712 39054
subst 39044 39045 39036 39050 39055
* 10966 0
+ 61 1981
= 39057 39058
spec 14061 118 14062
spec 39059 8 39060
subst 39041 39042 39036 39056 39061
= 13773 4472
refl 38862
law 39064
subst 39063 297 10015 24502 39065
subst 39038 39039 39036 39062 39066
subst 39037 38862 39036 39067 39065
+ 1659 8
spec 38901 8 38902
= 38940 45
refl 38975
law 39072
subst 39071 154 1659 38905 39073
subst 39032 39069 39036 39070 39074
subst 39032 39036 38862 39068 39075
mp 39031 39035 39076
mp 38945 39030 39077
mp 38872 38939 39078
mp 38832 38866 39079
= 1495 133
imp 39081 95
all 39082
imp 39083 95
= 38838 313
imp 39085 95
all 39086
imp 39087 95
imp 127 39088
imp 39084 39089
= 2153 276
imp 39091 95
all 39092
imp 39093 95
* 546 20
+ 39095 0
= 39096 13775
imp 39097 95
all 39098
imp 39099 95
imp 114 39100
imp 39094 39101
all 39102
= 5329 118
imp 39104 95
all 39105
imp 39106 95
* 1911 20
+ 39108 0
= 39109 154
imp 39110 95
all 39111
imp 39112 95
imp 114 39113
imp 39107 39114
all 39115
all 39116
spec 163 297 4454
spec 39117 20 39118
spec 39103 8 39119
spec 39090 0 39120
mp 1572 39121 4454
mp 114 39122 4454
mp 38828 39080 39123
intro 39124
intro 39125
intro 39126
gen 39127
gen 39128
gen 39129
gen 39130
mp 1735 38824 39131
intro 39132
imp 5161 1767
imp 1438 39134
spec 37897 118 37898
spec 39135 57 39136
mp 1687 39137 4454
mp 1691 39138 4454
mp 2546 37892 39139
intro 39140
dne 39141
intro 39142
mp 1692 4454 39143
= 119 1
imp 39145 95
all 39146
imp 39147 95
imp 940 264
imp 768 39149
spec 37928 20 37929
spec 39150 1 39151
mp 238 39152 4454
imp 2433 940
spec 116 20 4454
spec 39154 1 39155
mp 231 39156 4454
mp 39148 39153 39157
mp 1816 37919 39158
intro 39159
dne 39160
intro 39161
mp 233 4454 39162
spec 1703 0 4454
mp 730 4454 4454
mp 1334 39165 4454
intro 39166
mp 1337 38563 39167
intro 39168
mp 1340 39164 39169
intro 39170
intro 39171
intro 39172
mp 1707 39163 39173
intro 39174
mp 1710 39144 39175
intro 39176
intro 39177
intro 39178
intro 39179
intro 39180
intro 39181
gen 39182
gen 39183
gen 39184
gen 39185
mp 1722 39133 39186
intro 39187
imp 489 1208
imp 39189 95
imp 39190 95
imp 461 39191
imp 39192 95
imp 39193 95
all 39194
imp 39195 95
imp 39196 95
all 39197
imp 39198 95
= 10 4069
imp 39200 95
all 39201
imp 39202 95
imp 39203 95
imp 264 39204
imp 39205 95
imp 39206 95
imp 39199 39207
imp 39208 95
spec 1670 57 4454
spec 1219 8 4454
mp 39199 4454 39211
mp 264 4454 4454
refl 447
law 39214
subst 4070 447 8 10712 39215
subst 192 8 447 39216 4454
mp 39203 39213 39217
intro 39218
mp 39206 39212 39219
intro 39220
mp 39209 39210 39221
intro 39222
intro 39223
intro 39224
mp 1674 37891 39225
intro 39226
mp 1677 37890 39227
intro 39228
intro 39229
gen 39230
gen 39231
mp 1683 39188 39232
intro 39233
imp 1443 95
imp 2652 1445
imp 32445 37406
all 39237
all 39238
imp 39239 32464
imp 39240 95
imp 39241 95
imp 461 39242
imp 39243 95
imp 39244 95
all 39245
imp 39246 95
imp 39247 95
all 39248
imp 39249 95
= 2153 552
imp 39251 95
all 39252
imp 39253 95
imp 39254 95
imp 31073 39255
imp 39256 95
imp 39257 95
imp 39250 39258
imp 39259 95
imp 39260 95
all 39261
imp 39262 95
imp 1425 39263
imp 38287 39264
imp 39265 95
imp 8881 39266
imp 39267 95
imp 39268 95
imp 39236 39269
imp 39270 95
= 119 133
imp 39272 95
all 39273
imp 39274 95
imp 38636 1494
imp 39275 39276
imp 39271 39277
imp 1425 39278
imp 38287 39279
imp 2647 2122
imp 8914 38462
all 39282
all 39283
imp 39284 33097
imp 39285 95
imp 39286 95
imp 461 39287
imp 39288 95
imp 39289 95
all 39290
imp 39291 95
imp 39292 95
all 39293
imp 39294 95
= 5329 604
imp 39296 95
all 39297
imp 39298 95
imp 39299 95
imp 31139 39300
imp 39301 95
imp 39302 95
imp 39295 39303
imp 39304 95
imp 39305 95
all 39306
imp 39307 95
imp 2127 39308
imp 38427 39309
imp 39310 95
imp 2123 39311
imp 39312 95
imp 39313 95
imp 39281 39314
imp 39315 95
= 28 276
imp 39317 95
all 39318
imp 39319 95
imp 38441 31073
imp 39320 39321
imp 39316 39322
imp 2127 39323
imp 38427 39324
all 39325
= 446 603
imp 39327 95
all 39328
imp 39329 95
imp 4846 231
s 8132
+ 39332 0
= 39333 472
imp 39334 95
all 39335
imp 39336 95
+ 477 8132
= 133 39338
imp 39339 95
all 39340
imp 39341 95
imp 39342 95
imp 39337 39343
imp 39344 95
imp 396 39345
imp 1369 39346
all 39347
all 39348
imp 39349 1479
imp 39350 95
imp 39351 95
imp 461 39352
imp 39353 95
imp 39354 95
all 39355
imp 39356 95
imp 39357 95
all 39358
imp 39359 95
= 2092 1107
imp 39361 95
all 39362
imp 39363 95
imp 39364 95
imp 31240 39365
imp 39366 95
imp 39367 95
imp 39360 39368
imp 39369 95
imp 39370 95
all 39371
imp 39372 95
imp 2968 39373
imp 39330 39374
imp 39375 95
imp 4943 39376
imp 39377 95
imp 39378 95
imp 39331 39379
imp 39380 95
imp 987 38462
all 39382
all 39383
imp 39384 1064
imp 39385 95
imp 39386 95
imp 461 39387
imp 39388 95
imp 39389 95
all 39390
imp 39391 95
imp 39392 95
all 39393
imp 39394 95
imp 39395 31139
imp 783 39396
imp 39381 39397
imp 2968 39398
imp 39330 39399
all 39400
all 39401
= 446 1026
imp 39403 95
all 39404
imp 39405 95
imp 4924 231
* 8 3052
s 39408
+ 39409 0
= 39410 472
imp 39411 95
all 39412
imp 39413 95
+ 477 39408
= 133 39415
imp 39416 95
all 39417
imp 39418 95
imp 39419 95
imp 39414 39420
imp 39421 95
imp 396 39422
imp 1369 39423
all 39424
all 39425
imp 39426 1479
imp 39427 95
imp 39428 95
imp 461 39429
imp 39430 95
imp 39431 95
all 39432
imp 39433 95
imp 39434 95
all 39435
imp 39436 95
= 1495 1448
imp 39438 95
all 39439
imp 39440 95
imp 39441 95
imp 1494 39442
imp 39443 95
imp 39444 95
imp 39437 39445
imp 39446 95
imp 39447 95
all 39448
imp 39449 95
imp 768 39450
imp 39406 39451
imp 39452 95
imp 1446 39453
imp 39454 95
imp 39455 95
imp 39407 39456
imp 39457 95
imp 987 39346
all 39459
all 39460
imp 39461 1064
imp 39462 95
imp 39463 95
imp 461 39464
imp 39465 95
imp 39466 95
all 39467
imp 39468 95
imp 39469 95
all 39470
imp 39471 95
imp 39472 772
imp 783 39473
imp 39458 39474
imp 768 39475
imp 39406 39476
all 39477
all 39478
all 39479
spec 1616 133 4454
spec 39480 118 39481
spec 39402 20 39482
spec 39326 8 39483
spec 39280 0 39484
imp 5121 95
imp 39486 8885
spec 272 133 4454
spec 39487 57 39488
mp 39235 39489 4454
mp 1438 39485 39490
mp 768 39491 4454
mp 1516 39492 4454
mp 783 39493 4454
mp 1136 39494 4454
mp 772 4454 39495
intro 39496
imp 465 1122
all 39498
all 39499
imp 39500 502
imp 39501 95
imp 39502 95
imp 461 39503
imp 39504 95
imp 39505 95
all 39506
imp 39507 95
imp 39508 95
all 39509
imp 39510 95
imp 465 1463
all 39512
all 39513
imp 39514 502
imp 39515 95
imp 39516 95
imp 461 39517
imp 39518 95
imp 39519 95
all 39520
imp 39521 95
imp 39522 95
all 39523
imp 39524 95
imp 39525 514
spec 516 133 4454
spec 39526 0 39527
imp 892 1463
all 39529
all 39530
s 38862
= 275 39532
imp 39533 95
all 39534
imp 39535 95
* 0 39532
+ 39537 133
= 20 39538
imp 39539 95
all 39540
imp 39541 95
imp 39542 95
imp 39536 39543
imp 39544 95
imp 39545 95
imp 39531 39546
imp 39547 95
imp 39548 95
imp 461 39549
imp 39550 95
imp 39551 95
all 39552
imp 39553 95
imp 39554 95
all 39555
imp 39556 95
= 28 1
imp 39558 95
all 39559
imp 39560 95
spec 1622 8 4454
imp 2652 197
imp 38441 39258
imp 39564 95
imp 39565 95
all 39566
imp 39567 95
imp 1425 39568
imp 38287 39569
imp 39570 95
imp 5283 39571
imp 39572 95
imp 39573 95
imp 39563 39574
imp 39575 95
imp 39576 197
imp 2652 39577
imp 2647 197
= 298 604
imp 39580 95
all 39581
imp 39582 95
imp 39583 95
imp 730 39584
imp 39585 95
imp 39586 95
imp 39395 39587
imp 39588 95
imp 39589 95
all 39590
imp 39591 95
imp 695 39592
imp 38427 39593
imp 39594 95
imp 1235 39595
imp 39596 95
imp 39597 95
imp 39579 39598
imp 39599 95
imp 39600 197
imp 2647 39601
all 39602
spec 1627 133 4454
spec 39603 118 39604
spec 39578 20 39605
mp 1443 39606 4454
mp 1516 39607 4454
subst 127 20 1 39608 4454
mp 39561 39562 39609
subst 39557 8 1 39610 4454
mp 39511 39528 39611
subst 2415 0 57 39612 14115
subst 1494 57 0 39613 4454
mp 772 4454 39614
intro 39615
mp 39235 39497 39616
intro 39617
dne 39618
intro 39619
intro 39620
intro 39621
intro 39622
gen 39623
gen 39624
gen 39625
gen 39626
gen 39627
mp 1633 39234 39628
intro 39629
mp 1315 4454 4454
intro 39631
intro 39632
mp 1350 4454 39633
intro 39634
dne 39635
mp 1314 39636 4454
intro 39637
intro 39638
gen 39639
gen 39640
gen 39641
mp 1628 39630 39642
intro 39643
spec 219 1 9498
mp 1621 39645 4454
mp 103 39646 9522
intro 39647
gen 39648
mp 1623 39644 39649
intro 39650
imp 39576 39568
imp 1425 39652
imp 38287 39653
imp 39600 39592
imp 695 39655
imp 38427 39656
all 39657
spec 1356 133 4454
spec 39658 118 39659
spec 39654 20 39660
mp 1438 39661 4454
mp 768 39662 4454
mp 1516 39663 4454
imp 114 940
imp 9679 39665
all 39666
spec 131 8 4454
spec 39667 0 39668
spec 129 133 39669
imp 38625 674
imp 39671 95
imp 39672 95
imp 461 39673
imp 39674 95
imp 39675 95
all 39676
imp 39677 95
imp 39678 95
all 39679
imp 39680 95
= 134 276
imp 39682 95
all 39683
imp 39684 95
imp 1369 37406
all 39686
all 39687
imp 39688 2272
imp 39689 95
imp 39690 95
imp 461 39691
imp 39692 95
imp 39693 95
all 39694
imp 39695 95
imp 39696 95
all 39697
imp 39698 95
imp 39250 127
imp 39699 39700
imp 39685 39701
imp 2968 39702
= 1439 466
imp 39704 95
all 39705
imp 39706 95
imp 32445 38462
all 39708
all 39709
= 275 32450
imp 39711 95
all 39712
imp 39713 95
+ 32455 133
= 20 39715
imp 39716 95
all 39717
imp 39718 95
imp 39719 95
imp 39714 39720
imp 39721 95
imp 39722 95
imp 39710 39723
imp 39724 95
imp 39725 95
imp 461 39726
imp 39727 95
imp 39728 95
all 39729
imp 39730 95
imp 39731 95
all 39732
imp 39733 95
imp 39295 114
imp 39734 39735
imp 39707 39736
imp 4600 39737
all 39738
= 2648 118
imp 39740 95
all 39741
imp 39742 95
imp 8914 39346
all 39744
all 39745
= 275 8919
imp 39747 95
all 39748
imp 39749 95
+ 8924 133
= 20 39751
imp 39752 95
all 39753
imp 39754 95
imp 39755 95
imp 39750 39756
imp 39757 95
imp 39758 95
imp 39746 39759
imp 39760 95
imp 39761 95
imp 461 39762
imp 39763 95
imp 39764 95
all 39765
imp 39766 95
imp 39767 95
all 39768
imp 39769 95
imp 602 39346
all 39771
all 39772
imp 39773 638
imp 39774 95
imp 39775 95
imp 461 39776
imp 39777 95
imp 39778 95
all 39779
imp 39780 95
imp 39781 95
all 39782
imp 39783 95
imp 39784 114
imp 39770 39785
imp 39743 39786
imp 4626 39787
all 39788
all 39789
imp 39426 1388
imp 39791 95
imp 39792 95
imp 461 39793
imp 39794 95
imp 39795 95
all 39796
imp 39797 95
imp 39798 95
all 39799
imp 39800 95
imp 602 39423
all 39802
all 39803
imp 39804 638
imp 39805 95
imp 39806 95
imp 461 39807
imp 39808 95
imp 39809 95
all 39810
imp 39811 95
imp 39812 95
all 39813
imp 39814 95
imp 39815 114
imp 39801 39816
imp 138 39817
imp 4653 39818
all 39819
all 39820
all 39821
spec 1433 276 4454
spec 39822 20 39823
spec 39790 118 39824
spec 39739 8 39825
spec 39703 0 39826
spec 38702 276 38703
mp 2362 39828 38705
mp 38287 39829 4454
mp 2127 39827 39830
mp 39275 39831 4454
mp 39681 39832 4454
mp 1490 39833 4454
mp 114 39670 39834
mp 1494 39835 4454
intro 39836
mp 1499 4454 4454
intro 39838
intro 39839
mp 1501 4454 39840
intro 39841
dne 39842
mp 1499 39837 39843
intro 39844
mp 1494 4454 4454
intro 39846
intro 39847
mp 1501 4454 39848
intro 39849
dne 39850
mp 1494 39845 39851
intro 39852
mp 1502 4454 4454
intro 39854
intro 39855
mp 1504 4454 39856
intro 39857
dne 39858
mp 1502 39853 39859
intro 39860
mp 1490 4454 4454
intro 39862
intro 39863
mp 1504 4454 39864
intro 39865
dne 39866
mp 1490 39861 39867
intro 39868
mp 1505 39869 4454
mp 39320 4454 39870
intro 39871
gen 39872
mp 1507 39664 39873
intro 39874
dne 39875
intro 39876
intro 39877
intro 39878
intro 39879
intro 39880
gen 39881
gen 39882
gen 39883
gen 39884
gen 39885
mp 1617 39651 39886
intro 39887
all 246
imp 39889 95
= 333 243
imp 39891 95
all 39892
imp 39893 95
= 153 303
imp 39895 95
all 39896
imp 39897 95
= 2182 8
imp 39899 95
all 39900
imp 39901 95
imp 39902 38769
imp 39898 39903
= 38983 20
imp 39905 95
all 39906
imp 39907 95
= 38983 8
imp 39909 95
all 39910
imp 39911 95
imp 114 39912
imp 39908 39913
all 39914
spec 131 76 4454
spec 39915 75 39916
spec 39904 118 39917
= 119 118
imp 39919 95
all 39920
imp 39921 95
= 153 313
imp 39923 95
all 39924
imp 39925 95
imp 114 39926
imp 31644 39927
= 8899 13775
imp 39929 95
all 39930
imp 39931 95
imp 114 39932
imp 33490 39933
all 39934
= 12119 154
imp 39936 95
all 39937
imp 39938 95
imp 114 39939
imp 39743 39940
all 39941
all 39942
spec 163 20 4454
spec 39943 20 39944
spec 39935 0 39945
spec 39928 8 39946
spec 98 20 4454
mp 39922 39947 39948
mp 210 39949 4454
mp 39894 39918 39950
imp 318 95
all 39952
imp 39953 95
imp 768 39954
imp 39955 95
imp 6605 39956
imp 39957 95
all 316
imp 39959 95
imp 39958 39960
= 226 466
imp 39962 95
imp 225 39963
imp 39964 95
imp 39965 95
all 39966
imp 39967 95
imp 695 39968
imp 39969 95
imp 1235 39970
imp 39971 95
all 39963
imp 39973 95
imp 39972 39974
all 39975
spec 1567 118 4454
spec 39976 20 39977
spec 39961 8 39978
mp 255 39979 4454
mp 39890 39951 39980
intro 39981
mp 1597 4454 39982
= 275 133
imp 39984 95
all 39985
imp 39986 95
spec 187 118 4454
= 275 154
imp 39989 95
all 39990
imp 39991 95
= 1495 152
imp 39993 95
all 39994
imp 39995 95
imp 38769 24666
imp 39996 39997
spec 31570 76 31571
spec 39998 118 39999
* 118 174
+ 40001 0
= 40002 154
imp 40003 95
all 40004
imp 40005 95
= 275 40001
imp 40007 95
all 40008
imp 40009 95
* 133 297
= 1495 40011
imp 40012 95
all 40013
imp 40014 95
+ 40011 0
= 40016 8
imp 40017 95
all 40018
imp 40019 95
imp 40020 24666
imp 40015 40021
spec 31570 1585 31571
spec 40022 76 40023
* 133 9
= 1495 40025
imp 40026 95
all 40027
imp 40028 95
imp 39958 40029
imp 768 40030
= 2153 1585
imp 40032 95
all 40033
imp 40034 95
imp 39972 40035
imp 695 40036
all 40037
spec 1593 118 4454
spec 40038 20 40039
spec 40031 8 40040
mp 238 40041 4454
mp 255 40042 4454
mp 40010 40024 40043
= 40016 313
imp 40045 95
all 40046
imp 40047 95
imp 16816 40048
imp 31644 40049
spec 39935 9 39945
spec 40050 0 40051
mp 39922 40052 39948
imp 210 95
spec 272 0 4454
spec 271 8 40055
mp 40054 40056 4454
mp 192 40053 40057
mp 40006 40044 40058
mp 39992 40000 40059
mp 1596 40060 4454
mp 39987 39988 40061
intro 40062
dne 40063
intro 40064
mp 1598 39983 40065
intro 40066
intro 40067
intro 40068
gen 40069
gen 40070
gen 40071
gen 40072
mp 1607 39888 40073
intro 40074
mp 1236 4454 4454
intro 40076
intro 40077
mp 1238 4454 40078
intro 40079
dne 40080
mp 695 40081 4454
+ 8 243
s 40083
+ 40084 0
= 40085 40001
imp 40086 95
all 40087
imp 40088 95
= 275 40084
imp 40090 95
all 40091
imp 40092 95
+ 20 303
s 40094
= 1495 40095
imp 40096 95
all 40097
imp 40098 95
+ 40095 0
= 40100 8
imp 40101 95
all 40102
imp 40103 95
imp 40104 24666
imp 40099 40105
+ 0 75
s 40107
spec 31570 40108 31571
spec 40106 1585 40109
= 297 40108
spec 31600 40108 31601
= 274 199
= 0 40083
= 40083 11
refl 40107
law 40116
subst 40115 75 1817 25079 40117
subst 40114 40107 24996 40118 40117
subst 25072 24996 40107 40119 25083
= 0 843
subst 40121 226 118 4454 25081
subst 10965 226 40107 40120 40122
refl 297
law 40124
subst 40113 118 40107 40123 40125
mp 40111 40112 40126
mp 40093 40110 40127
+ 118 243
+ 40129 0
= 40130 40001
imp 40131 95
all 40132
imp 40133 95
= 40085 40129
imp 40135 95
all 40136
imp 40137 95
+ 133 303
= 40100 40139
imp 40140 95
all 40141
imp 40142 95
+ 40139 0
= 40144 8
imp 40145 95
all 40146
imp 40147 95
imp 40148 40104
imp 40143 40149
+ 118 1978
s 40151
+ 40152 0
= 40153 20
imp 40154 95
all 40155
imp 40156 95
= 40153 8
imp 40158 95
all 40159
imp 40160 95
imp 114 40161
imp 40157 40162
all 40163
+ 20 75
spec 131 40108 4454
spec 40164 40165 40166
spec 40150 1585 40167
= 244 243
imp 40169 95
all 40170
imp 40171 95
= 40100 12055
imp 40173 95
all 40174
imp 40175 95
imp 39902 40176
imp 4396 40177
s 1954
+ 40179 0
= 40180 860
imp 40181 95
all 40182
imp 40183 95
imp 114 40184
imp 302 40185
all 40186
spec 1583 0 4454
spec 1582 20 40188
spec 40187 75 40189
spec 40178 75 40190
mp 225 40191 4454
spec 98 75 4454
mp 40172 40192 40193
mp 40138 40168 40194
= 40165 1585
= 40129 0
imp 40197 40148
spec 116 40165 4454
spec 40198 1585 40199
+ 1817 20
= 0 40001
= 40001 0
* 20 12649
* 118 10770
= 40205 0
+ 20 1817
spec 13999 1817 14000
+ 23979 75
+ 23981 243
= 40210 0
= 40129 119
refl 40165
law 40213
subst 40212 75 1817 25079 40214
= 40210 25162
refl 40209
law 40217
subst 40216 23979 20 23987 40218
subst 40211 40165 40207 40215 40219
spec 23999 8 24005
subst 40206 40209 40207 40220 40221
subst 40206 40207 40201 40208 40222
= 40001 704
refl 1585
law 40225
subst 40224 9 12649 36329 40226
subst 40203 40204 40201 40223 40227
subst 40202 1585 40201 40228 40226
subst 40197 40207 40201 40208 40215
subst 40197 40201 1585 40229 40230
mp 40196 40200 40231
mp 40134 40195 40232
mp 40089 40128 40233
intro 40234
mp 227 4454 4454
intro 40236
intro 40237
mp 229 4454 40238
intro 40239
dne 40240
mp 227 40235 40241
intro 40242
mp 229 4454 25205
intro 40244
dne 40245
mp 225 40243 40246
intro 40247
mp 230 40248 4454
mp 40010 4454 40249
intro 40250
gen 40251
mp 1227 40082 40252
intro 40253
dne 40254
intro 40255
intro 40256
gen 40257
gen 40258
gen 40259
mp 1594 40075 40260
intro 40261
+ 274 20
+ 40263 0
= 40264 141
imp 40265 95
all 40266
imp 40267 95
= 1574 40263
imp 40269 95
all 40270
imp 40271 95
+ 276 118
s 40273
+ 40274 0
+ 277 118
= 40275 40276
imp 40277 95
all 40278
imp 40279 95
+ 40276 0
= 40281 8
imp 40282 95
all 40283
imp 40284 95
= 40275 8
imp 40286 95
all 40287
imp 40288 95
imp 40285 40289
imp 40280 40290
+ 1149 0
= 40292 20
imp 40293 95
all 40294
imp 40295 95
= 40292 8
imp 40297 95
all 40298
imp 40299 95
imp 114 40300
imp 40296 40301
all 40302
+ 297 8
s 141
spec 131 40305 4454
spec 40303 40304 40306
spec 40291 28 40307
= 40305 40304
= 1573 0
imp 40310 40289
spec 116 40305 4454
spec 40311 40304 40312
= 0 40263
s 134
= 275 40315
spec 14 118 4454
spec 40316 8 40317
refl 40304
law 40319
subst 40314 40304 40305 40318 40320
mp 40309 40313 40321
mp 40272 40308 40322
= 40281 12055
imp 40324 95
all 40325
imp 40326 95
imp 127 40327
imp 39084 40328
+ 546 20
+ 40330 0
= 40331 860
imp 40332 95
all 40333
imp 40334 95
imp 114 40335
imp 39094 40336
all 40337
+ 1911 20
+ 40339 0
= 40340 141
imp 40341 95
all 40342
imp 40343 95
imp 114 40344
imp 39107 40345
all 40346
all 40347
spec 150 297 4454
spec 40348 20 40349
spec 40338 8 40350
spec 40329 0 40351
mp 1572 40352 4454
mp 114 40353 4454
mp 40268 40323 40354
intro 40355
intro 40356
gen 40357
gen 40358
gen 40359
gen 40360
mp 1584 40262 40361
intro 40362
imp 1258 95
all 40364
spec 20362 8 20363
spec 246 0 4454
imp 1445 3269
= 13844 276
imp 40369 95
all 40370
imp 40371 95
imp 40372 95
imp 242 40373
imp 40374 95
imp 768 40375
imp 40376 95
imp 40368 40377
imp 40378 95
imp 40379 245
imp 2193 40380
= 8899 466
imp 40382 95
imp 8885 40383
imp 40384 95
imp 40385 95
all 40386
imp 40387 95
imp 1425 40388
imp 40389 95
imp 2693 40390
imp 40391 95
imp 2122 2800
= 13872 466
imp 40394 95
all 40395
imp 40396 95
imp 40397 95
imp 312 40398
imp 40399 95
imp 1425 40400
imp 40401 95
imp 40393 40402
imp 40403 95
imp 40404 315
imp 40392 40405
all 40406
imp 231 2795
= 1247 551
imp 40409 95
all 40410
imp 40411 95
imp 40412 95
imp 225 40413
imp 40414 95
imp 238 40415
imp 40416 95
imp 40408 40417
imp 40418 95
imp 40419 39962
imp 3784 40420
all 40421
all 40422
spec 1561 118 4454
spec 40423 20 40424
spec 40407 8 40425
spec 40381 0 40426
mp 255 40427 4454
mp 1258 40428 4454
mp 227 40367 40429
intro 40430
mp 39890 4454 40431
intro 40432
gen 40433
mp 40365 40366 40434
intro 40435
dne 40436
intro 40437
gen 40438
gen 40439
gen 40440
mp 1568 40363 40441
intro 40442
imp 40379 248
imp 2193 40444
imp 768 40445
imp 40404 318
imp 40392 40447
imp 1425 40448
all 40449
imp 40419 39965
imp 3784 40451
imp 238 40452
all 40453
all 40454
spec 1555 118 4454
spec 40455 20 40456
spec 40450 8 40457
spec 40446 0 40458
mp 238 40459 25315
mp 255 40460 4454
mp 1258 40461 4454
mp 229 40462 40238
intro 40463
dne 40464
mp 227 4454 40465
intro 40466
mp 1246 4454 4454
intro 40468
intro 40469
mp 1257 4454 40470
intro 40471
dne 40472
mp 231 40473 4454
= 243 0
= 243 4472
refl 75
law 40477
subst 40476 20 1 4454 40478
subst 40475 9769 1 10749 40479
subst 25078 75 1 40480 25081
subst 25072 5 0 37233 40481
subst 25072 0 118 40474 40482
mp 227 4454 40483
intro 40484
mp 8743 40467 40485
intro 40486
dne 40487
intro 40488
intro 40489
gen 40490
gen 40491
gen 40492
gen 40493
mp 1562 40443 40494
intro 40495
mp 252 4454 4454
intro 40497
intro 40498
mp 254 4454 40499
intro 40500
dne 40501
mp 238 40502 4454
= 843 133
imp 40504 95
imp 4396 40505
imp 40506 95
= 13831 276
imp 40508 95
all 40509
imp 40510 95
imp 40511 95
imp 4396 40512
imp 40513 95
imp 302 40509
imp 40515 95
= 8886 466
imp 40517 95
imp 8885 40518
imp 40519 95
imp 8729 95
imp 2433 40521
+ 303 8
= 40523 276
imp 40524 95
imp 892 40525
imp 40526 95
= 298 466
imp 40528 95
all 40529
imp 40530 95
+ 1978 20
= 40532 466
imp 40533 95
imp 40531 40534
imp 40535 95
imp 4594 321
imp 40537 95
imp 35881 40538
imp 40536 40539
= 275 551
imp 40541 95
all 40542
imp 40543 95
+ 2132 118
= 40545 551
imp 40546 95
imp 40544 40547
imp 40548 95
= 35929 551
imp 40550 95
imp 2131 40551
imp 40552 95
imp 2433 95
imp 11951 40554
imp 40555 95
imp 40553 40556
imp 40549 40557
all 40558
= 298 603
imp 40560 95
all 40561
imp 40562 95
+ 2973 20
= 40564 603
imp 40565 95
imp 40563 40566
imp 40567 95
= 4564 603
imp 40569 95
imp 2972 40570
imp 40571 95
imp 33782 321
imp 40573 95
imp 40572 40574
imp 40568 40575
all 40576
all 40577
= 298 1026
imp 40579 95
all 40580
imp 40581 95
= 36457 1026
imp 40583 95
imp 40582 40584
imp 40585 95
= 4606 1026
imp 40587 95
imp 4604 40588
imp 40589 95
imp 40590 323
imp 40586 40591
all 40592
all 40593
all 40594
= 304 1447
imp 40596 95
imp 302 40597
imp 40598 95
= 314 1447
imp 40600 95
imp 312 40601
imp 40602 95
imp 40603 323
imp 40599 40604
all 40605
all 40606
all 40607
all 40608
spec 330 276 4454
spec 40609 133 40610
spec 40595 118 40611
spec 40578 8 40612
spec 40559 0 40613
spec 40540 20 40614
mp 40527 40615 4454
mp 40516 40616 4454
mp 8729 4454 4454
intro 40618
intro 40619
mp 40522 40617 40620
intro 40621
dne 40622
subst 40520 8 20 40623 4454
intro 40624
mp 302 4454 4454
mp 40508 40626 4454
intro 40627
mp 40516 40625 40628
mp 308 4454 40629
intro 40630
gen 40631
mp 40510 4454 40632
intro 40633
dne 40634
intro 40635
mp 40511 4454 4454
intro 40637
intro 40638
mp 40513 4454 40639
intro 40640
dne 40641
mp 40511 40636 40642
intro 40643
mp 4396 4454 4454
intro 40645
intro 40646
mp 40513 4454 40647
intro 40648
dne 40649
mp 4396 40644 40650
intro 40651
imp 1445 3027
imp 768 40514
imp 40654 95
imp 40653 40655
mp 40654 4454 4454
intro 40657
intro 40658
mp 40656 4454 40659
intro 40660
dne 40661
mp 768 40662 4454
mp 40514 40652 40663
intro 40664
mp 245 4454 4454
intro 40666
intro 40667
mp 247 4454 40668
intro 40669
dne 40670
mp 245 40665 40671
intro 40672
mp 242 4454 4454
intro 40674
intro 40675
mp 247 4454 40676
intro 40677
dne 40678
mp 242 40673 40679
intro 40680
mp 248 40681 4454
mp 40507 4454 40682
intro 40683
gen 40684
mp 250 40503 40685
intro 40686
dne 40687
intro 40688
intro 40689
intro 40690
gen 40691
gen 40692
gen 40693
gen 40694
mp 1556 40496 40695
intro 40696
imp 772 95
spec 271 118 40055
= 298 118
imp 40700 95
all 40701
imp 40702 95
spec 187 20 4454
imp 127 1524
imp 1572 40705
= 1495 20
imp 40707 95
all 40708
imp 40709 95
imp 114 24666
imp 40710 40711
all 40712
spec 131 174 4454
spec 40713 8 40714
spec 40706 20 40715
mp 1520 40716 4454
imp 1494 39275
imp 38636 40718
imp 39271 40719
imp 38287 40720
imp 31073 39320
imp 38441 40722
imp 39316 40723
imp 38427 40724
all 40725
imp 31139 783
imp 39395 40727
imp 39381 40728
imp 39330 40729
all 40730
all 40731
imp 39472 1535
imp 39458 40733
imp 39406 40734
all 40735
all 40736
all 40737
spec 1542 133 4454
spec 40738 118 40739
spec 40732 20 40740
spec 40726 8 40741
spec 40721 0 40742
mp 1438 40743 4454
mp 1516 40744 4454
mp 1136 40745 4454
mp 772 40746 4454
mp 783 40717 40747
mp 40703 40704 40748
intro 40749
mp 40698 40699 40750
intro 40751
intro 40752
intro 40753
intro 40754
gen 40755
gen 40756
gen 40757
gen 40758
gen 40759
mp 1549 40697 40760
intro 40761
imp 1520 95
imp 1524 95
imp 40764 772
spec 1305 20 4454
spec 40765 8 40766
spec 31570 0 31571
spec 40712 118 40768
imp 38636 24666
imp 1572 40770
imp 39271 40771
imp 1425 40772
imp 38287 40773
imp 38441 31567
imp 40710 40775
imp 39316 40776
imp 2127 40777
imp 38427 40778
all 40779
imp 39395 33034
imp 1520 40781
imp 39381 40782
imp 2968 40783
imp 39330 40784
all 40785
all 40786
imp 39472 1524
imp 1520 40788
imp 39458 40789
imp 768 40790
imp 39406 40791
all 40792
all 40793
all 40794
spec 1533 133 4454
spec 40795 118 40796
spec 40787 20 40797
spec 40780 8 40798
spec 40774 0 40799
mp 1438 40800 4454
spec 37928 0 37929
spec 37927 118 40802
imp 38636 264
imp 38441 264
all 40805
spec 1187 133 4454
spec 38702 133 38703
mp 2362 40808 38705
mp 1438 40809 4454
mp 1425 40807 40810
spec 40806 8 40811
spec 40804 0 40812
mp 1136 40813 4454
mp 264 40803 40814
mp 772 40815 4454
mp 768 40801 40816
mp 1516 40817 4454
mp 1520 40818 4454
mp 1136 40819 4454
mp 1524 40769 40820
mp 772 40821 4454
mp 39987 39988 40822
intro 40823
mp 40763 40767 40824
intro 40825
intro 40826
intro 40827
intro 40828
gen 40829
gen 40830
gen 40831
gen 40832
gen 40833
mp 1543 40762 40834
intro 40835
= 23222 20
imp 40837 95
all 40838
imp 40839 95
= 2153 36306
imp 40841 95
all 40842
imp 40843 95
= 36308 8
imp 40845 95
all 40846
imp 40847 95
imp 40848 31567
imp 40844 40849
spec 33037 36297 33038
spec 40850 8 40851
mp 1499 40852 4454
= 37496 33054
imp 40854 95
all 40855
imp 40856 95
+ 33059 37494
= 20 40858
imp 40859 95
all 40860
imp 40861 95
imp 40862 95
imp 40857 40863
imp 40864 95
imp 40865 95
imp 38193 40866
imp 40867 95
imp 40868 95
imp 461 40869
imp 40870 95
imp 40871 95
all 40872
imp 40873 95
imp 40874 95
all 40875
imp 40876 95
imp 33129 37406
all 40878
all 40879
* 133 1026
s 40881
+ 40882 0
= 40883 33135
imp 40884 95
all 40885
imp 40886 95
+ 33140 40881
= 20 40888
imp 40889 95
all 40890
imp 40891 95
imp 40892 95
imp 40887 40893
imp 40894 95
imp 40895 95
imp 40880 40896
imp 40897 95
imp 40898 95
imp 461 40899
imp 40900 95
imp 40901 95
all 40902
imp 40903 95
imp 40904 95
all 40905
imp 40906 95
imp 39688 1479
imp 40908 95
imp 40909 95
imp 461 40910
imp 40911 95
imp 40912 95
all 40913
imp 40914 95
imp 40915 95
all 40916
imp 40917 95
imp 40918 40848
imp 40907 40919
imp 39084 40920
imp 2968 40921
= 175 2093
imp 40923 95
all 40924
imp 40925 95
imp 40926 38462
all 40927
all 40928
s 2091
* 40930 8
s 40931
= 275 40932
imp 40933 95
all 40934
imp 40935 95
* 0 40932
+ 40937 133
= 20 40938
imp 40939 95
all 40940
imp 40941 95
imp 40942 95
imp 40936 40943
imp 40944 95
imp 40945 95
imp 40929 40946
imp 40947 95
imp 40948 95
imp 461 40949
imp 40950 95
imp 40951 95
all 40952
imp 40953 95
imp 40954 95
all 40955
imp 40956 95
imp 39710 32464
imp 40958 95
imp 40959 95
imp 461 40960
imp 40961 95
imp 40962 95
all 40963
imp 40964 95
imp 40965 95
all 40966
imp 40967 95
imp 40968 114
imp 40957 40969
imp 39094 40970
imp 4600 40971
all 40972
imp 3926 39346
all 40974
all 40975
= 275 3932
imp 40977 95
all 40978
imp 40979 95
+ 3937 133
= 20 40981
imp 40982 95
all 40983
imp 40984 95
imp 40985 95
imp 40980 40986
imp 40987 95
imp 40988 95
imp 40976 40989
imp 40990 95
imp 40991 95
imp 461 40992
imp 40993 95
imp 40994 95
all 40995
imp 40996 95
imp 40997 95
all 40998
imp 40999 95
imp 41000 39785
imp 39107 41001
imp 4626 41002
all 41003
all 41004
spec 39822 297 39823
spec 41005 20 41006
spec 40973 36297 41007
spec 40922 8 41008
mp 2127 41009 39830
mp 1572 41010 4454
* 118 1026
s 41012
+ 41013 0
= 41014 33135
imp 41015 95
all 41016
imp 41017 95
+ 33140 41012
= 20 41019
imp 41020 95
all 41021
imp 41022 95
imp 41023 95
imp 41018 41024
imp 41025 95
imp 41026 95
imp 40880 41027
imp 41028 95
imp 41029 95
imp 461 41030
imp 41031 95
imp 41032 95
all 41033
imp 41034 95
imp 41035 95
all 41036
imp 41037 95
imp 39250 41038
imp 550 38462
all 41040
all 41041
* 118 1447
s 41043
+ 41044 0
= 41045 573
imp 41046 95
all 41047
imp 41048 95
+ 578 41043
= 20 41050
imp 41051 95
all 41052
imp 41053 95
imp 41054 95
imp 41049 41055
imp 41056 95
imp 41057 95
imp 41042 41058
imp 41059 95
imp 41060 95
imp 461 41061
imp 41062 95
imp 41063 95
all 41064
imp 41065 95
imp 41066 95
all 41067
imp 41068 95
imp 39395 41069
all 41070
spec 1105 276 4454
spec 41071 118 41072
spec 41039 0 41073
mp 1490 41074 4454
mp 40877 41011 41075
mp 39681 41076 4454
mp 40840 40853 41077
intro 41078
mp 1499 41079 39843
intro 41080
mp 1494 41081 39851
intro 41082
mp 1502 41083 39859
intro 41084
mp 1490 41085 39867
intro 41086
mp 1505 41087 4454
mp 40710 4454 41088
intro 41089
gen 41090
mp 1507 39664 41091
intro 41092
dne 41093
intro 41094
intro 41095
intro 41096
intro 41097
intro 41098
gen 41099
gen 41100
gen 41101
gen 41102
gen 41103
mp 1534 40836 41104
intro 41105
= 704 8
imp 41107 95
all 41108
imp 41109 95
imp 198 127
imp 41110 41111
spec 1364 8 4454
spec 41112 0 41113
= 1439 133
imp 41115 95
all 41116
imp 41117 95
imp 32445 1463
all 41119
all 41120
= 1495 32450
imp 41122 95
all 41123
imp 41124 95
+ 32455 276
= 20 41126
imp 41127 95
all 41128
imp 41129 95
imp 41130 95
imp 41125 41131
imp 41132 95
imp 41133 95
imp 41121 41134
imp 41135 95
imp 41136 95
imp 461 41137
imp 41138 95
imp 41139 95
all 41140
imp 41141 95
imp 41142 95
all 41143
imp 41144 95
imp 1490 41110
imp 41145 41146
imp 41118 41147
= 2648 276
imp 41149 95
all 41150
imp 41151 95
imp 8914 37406
all 41153
all 41154
imp 41155 39759
imp 41156 95
imp 41157 95
imp 461 41158
imp 41159 95
imp 41160 95
all 41161
imp 41162 95
imp 41163 95
all 41164
imp 41165 95
imp 39250 1361
imp 41166 41167
imp 41152 41168
all 41169
imp 2149 38462
all 41171
all 41172
= 275 2156
imp 41174 95
all 41175
imp 41176 95
+ 2161 133
= 20 41178
imp 41179 95
all 41180
imp 41181 95
imp 41182 95
imp 41177 41183
imp 41184 95
imp 41185 95
imp 41173 41186
imp 41187 95
imp 41188 95
imp 461 41189
imp 41190 95
imp 41191 95
all 41192
imp 41193 95
imp 41194 95
all 41195
imp 41196 95
imp 38476 1361
imp 41197 41198
imp 12130 41199
all 41200
all 41201
imp 39349 1388
imp 41203 95
imp 41204 95
imp 461 41205
imp 41206 95
imp 41207 95
all 41208
imp 41209 95
imp 41210 95
all 41211
imp 41212 95
imp 39784 1361
imp 41213 41214
imp 138 41215
all 41216
all 41217
all 41218
spec 1420 133 4454
spec 41219 118 41220
spec 41202 20 41221
spec 41170 8 41222
spec 41148 0 41223
mp 138 41224 4454
mp 1399 41225 4454
mp 1413 41226 4454
mp 1361 41114 41227
spec 14754 0 14755
imp 1490 264
mp 1425 40807 4454
spec 40806 20 41231
spec 41230 0 41232
mp 1413 41233 4454
mp 264 41229 41234
mp 2637 41235 37863
intro 41236
mp 198 41228 41237
intro 41238
intro 41239
intro 41240
intro 41241
gen 41242
gen 41243
gen 41244
gen 41245
gen 41246
mp 1434 41106 41247
intro 41248
imp 38441 95
all 41250
imp 39395 95
all 41252
imp 41253 95
spec 1224 276 4454
spec 41254 0 41255
= 1981 118
imp 41257 95
all 41258
imp 41259 95
= 1999 8
imp 41261 95
all 41262
imp 41263 95
imp 39239 41134
imp 41265 95
imp 41266 95
imp 461 41267
imp 41268 95
imp 41269 95
all 41270
imp 41271 95
imp 41272 95
all 41273
imp 41274 95
s 8945
+ 41276 0
= 41277 32450
imp 41278 95
all 41279
imp 41280 95
+ 32455 8945
= 20 41282
imp 41283 95
all 41284
imp 41285 95
imp 41286 95
imp 41281 41287
imp 41288 95
imp 41289 95
imp 39239 41290
imp 41291 95
imp 41292 95
imp 461 41293
imp 41294 95
imp 41295 95
all 41296
imp 41297 95
imp 41298 95
all 41299
imp 41300 95
s 3001
+ 41302 0
= 41303 8919
imp 41304 95
all 41305
imp 41306 95
+ 8924 3001
= 20 41308
imp 41309 95
all 41310
imp 41311 95
imp 41312 95
imp 41307 41313
imp 41314 95
imp 41315 95
imp 39284 41316
imp 41317 95
imp 41318 95
imp 461 41319
imp 41320 95
imp 41321 95
all 41322
imp 41323 95
imp 41324 95
all 41325
imp 41326 95
= 313 0
imp 39295 41328
imp 41327 41329
imp 2149 39346
all 41331
all 41332
imp 41333 41186
imp 41334 95
imp 41335 95
imp 461 41336
imp 41337 95
imp 41338 95
all 41339
imp 41340 95
imp 41341 95
all 41342
imp 41343 95
imp 41333 33178
imp 41345 95
imp 41346 95
imp 461 41347
imp 41348 95
imp 41349 95
all 41350
imp 41351 95
imp 41352 95
all 41353
imp 41354 95
imp 41355 110
imp 41344 41356
all 41357
imp 39804 674
imp 41359 95
imp 41360 95
imp 461 41361
imp 41362 95
imp 41363 95
all 41364
imp 41365 95
imp 41366 95
all 41367
imp 41368 95
imp 39815 110
imp 41369 41370
all 41371
all 41372
spec 690 466 4454
spec 41373 133 41374
spec 41358 704 41375
spec 41330 20 41376
imp 892 38462
all 41378
all 41379
= 41303 39532
imp 41381 95
all 41382
imp 41383 95
+ 39537 3001
= 20 41385
imp 41386 95
all 41387
imp 41388 95
imp 41389 95
imp 41384 41390
imp 41391 95
imp 41392 95
imp 41380 41393
imp 41394 95
imp 41395 95
imp 461 41396
imp 41397 95
imp 41398 95
all 41399
imp 41400 95
imp 41401 95
all 41402
imp 41403 95
= 175 27256
imp 41405 95
all 41406
imp 41407 95
imp 41408 38462
all 41409
all 41410
s 2846
+ 41412 0
+ 1026 276
s 41414
* 41415 8
s 41416
= 41413 41417
imp 41418 95
all 41419
imp 41420 95
* 0 41417
+ 41422 2846
= 20 41423
imp 41424 95
all 41425
imp 41426 95
imp 41427 95
imp 41421 41428
imp 41429 95
imp 41430 95
imp 41411 41431
imp 41432 95
imp 41433 95
imp 461 41434
imp 41435 95
imp 41436 95
all 41437
imp 41438 95
imp 41439 95
all 41440
imp 41441 95
imp 38476 41442
+ 2067 466
= 175 41444
imp 41445 95
all 41446
imp 41447 95
imp 41448 39346
all 41449
all 41450
s 2885
+ 41452 0
+ 1447 133
s 41454
* 41455 8
s 41456
= 41453 41457
imp 41458 95
all 41459
imp 41460 95
* 0 41457
+ 41462 2885
= 20 41463
imp 41464 95
all 41465
imp 41466 95
imp 41467 95
imp 41461 41468
imp 41469 95
imp 41470 95
imp 41451 41471
imp 41472 95
imp 41473 95
imp 461 41474
imp 41475 95
imp 41476 95
all 41477
imp 41478 95
imp 41479 95
all 41480
imp 41481 95
imp 39472 41482
all 41483
= 2153 8919
imp 41485 95
all 41486
imp 41487 95
+ 8924 466
= 20 41489
imp 41490 95
all 41491
imp 41492 95
imp 41493 95
imp 41488 41494
imp 41495 95
imp 41496 95
imp 41155 41497
imp 41498 95
imp 41499 95
imp 461 41500
imp 41501 95
imp 41502 95
all 41503
imp 41504 95
imp 41505 95
all 41506
imp 41507 95
imp 41173 33178
imp 41509 95
imp 41510 95
imp 461 41511
imp 41512 95
imp 41513 95
all 41514
imp 41515 95
imp 41516 95
all 41517
imp 41518 95
imp 987 39423
all 41520
all 41521
imp 41522 1064
imp 41523 95
imp 41524 95
imp 461 41525
imp 41526 95
imp 41527 95
all 41528
imp 41529 95
imp 41530 95
all 41531
imp 41532 95
+ 2315 466
= 175 41534
imp 41535 95
all 41536
imp 41537 95
imp 41538 39423
all 41539
all 41540
+ 2145 133
s 41542
* 41543 8
s 41544
= 1147 41545
imp 41546 95
all 41547
imp 41548 95
* 0 41545
+ 41550 1145
= 20 41551
imp 41552 95
all 41553
imp 41554 95
imp 41555 95
imp 41549 41556
imp 41557 95
imp 41558 95
imp 41541 41559
imp 41560 95
imp 41561 95
imp 461 41562
imp 41563 95
imp 41564 95
all 41565
imp 41566 95
imp 41567 95
all 41568
imp 41569 95
imp 41533 41570
all 41571
all 41572
imp 41519 41573
* 8 2306
s 41575
+ 41576 0
= 41577 472
imp 41578 95
all 41579
imp 41580 95
+ 477 41575
= 133 41582
imp 41583 95
all 41584
imp 41585 95
imp 41586 95
imp 41581 41587
imp 41588 95
imp 396 41589
imp 987 41590
all 41591
all 41592
imp 41593 1064
imp 41594 95
imp 41595 95
imp 461 41596
imp 41597 95
imp 41598 95
all 41599
imp 41600 95
imp 41601 95
all 41602
imp 41603 95
imp 1141 41590
all 41605
all 41606
imp 41607 1165
imp 41608 95
imp 41609 95
imp 461 41610
imp 41611 95
imp 41612 95
all 41613
imp 41614 95
imp 41615 95
all 41616
imp 41617 95
imp 41604 41618
all 41619
all 41620
imp 39472 41621
all 41622
spec 1182 466 4454
spec 41623 276 41624
spec 41574 118 41625
mp 41508 41626 4454
spec 41484 8 41627
spec 41443 0 41628
mp 38441 41629 4454
subst 41404 860 133 4454 41630
mp 41301 41377 41631
mp 41275 41632 4454
= 704 704
= 1981 313
imp 41635 95
spec 41636 0 4454
refl 704
law 41638
mp 41634 41637 41639
intro 41640
subst 41264 704 20 41633 41641
mp 41260 4454 41642
intro 41643
gen 41644
mp 41251 41256 41645
intro 41646
dne 41647
mp 708 4454 41648
intro 41649
gen 41650
mp 137 4454 41651
intro 41652
dne 41653
intro 41654
intro 41655
intro 41656
gen 41657
gen 41658
gen 41659
gen 41660
gen 41661
mp 1421 41249 41662
intro 41663
all 2025
imp 41665 95
= 119 154
imp 41667 95
all 41668
imp 41669 95
= 134 152
imp 41671 95
all 41672
imp 41673 95
imp 38769 940
imp 41674 41675
spec 33503 76 33504
spec 41676 8 41677
= 134 313
imp 41679 95
all 41680
imp 41681 95
imp 264 41682
spec 725 20 4454
spec 41683 0 41684
mp 264 41685 9527
mp 41670 41678 41686
spec 38810 8 38811
mp 1358 41688 4454
mp 41666 41687 41689
intro 41690
= 154 704
refl 76
law 41693
subst 41692 0 1 4454 41694
subst 38809 13925 1 13934 41695
= 0 154
subst 41697 76 8 4454 41694
subst 320 76 1 41696 41698
mp 232 4454 41699
intro 41700
mp 198 41691 41701
mp 123 4454 41702
intro 41703
gen 41704
mp 1360 4454 41705
intro 41706
dne 41707
intro 41708
intro 41709
gen 41710
gen 41711
mp 1365 41664 41712
intro 41713
mp 1348 4454 4454
intro 41715
intro 41716
mp 1350 4454 41717
intro 41718
dne 41719
mp 1345 4454 4454
intro 41721
intro 41722
mp 1347 41720 41723
intro 41724
dne 41725
mp 1310 41726 4454
mp 695 41727 4454
intro 41728
intro 41729
intro 41730
gen 41731
gen 41732
gen 41733
mp 1357 41714 41734
intro 41735
mp 192 4454 40057
intro 41737
dne 41738
intro 41739
gen 41740
gen 41741
mp 1306 41736 41742
intro 41743
imp 13762 1287
imp 41745 95
imp 31428 95
imp 110 41747
+ 313 118
= 41749 276
imp 41750 95
imp 13772 41751
imp 41752 95
= 1495 466
imp 41754 95
all 41755
imp 41756 95
+ 8898 133
= 41758 466
imp 41759 95
imp 41757 41760
imp 41761 95
imp 10965 95
imp 40 41763
imp 41764 95
imp 35881 41765
imp 41762 41766
= 2153 551
imp 41768 95
all 41769
imp 41770 95
+ 8945 276
= 41772 551
imp 41773 95
imp 41771 41774
imp 41775 95
imp 11214 95
imp 319 41777
imp 41778 95
imp 40553 41779
imp 41776 41780
all 41781
+ 3001 20
= 41783 603
imp 41784 95
imp 40563 41785
imp 41786 95
imp 40572 40538
imp 41787 41788
all 41789
all 41790
spec 40595 8 40611
spec 41791 118 41792
spec 41782 0 41793
spec 41767 20 41794
mp 41753 41795 4454
mp 40516 41796 4454
mp 31428 4454 4454
intro 41798
intro 41799
mp 41748 41797 41800
intro 41801
dne 41802
intro 41803
mp 40516 41804 40628
mp 31428 4454 41805
intro 41806
gen 41807
mp 40510 4454 41808
intro 41809
dne 41810
intro 41811
mp 40511 41812 40642
intro 41813
mp 4396 41814 40650
intro 41815
mp 768 40662 25365
mp 40514 41816 41817
intro 41818
mp 13762 4454 4454
mp 1286 41820 4454
intro 41821
mp 41746 41819 41822
mp 40 4454 41823
intro 41824
gen 41825
mp 1288 4454 41826
intro 41827
dne 41828
intro 41829
mp 1289 4454 4454
intro 41831
intro 41832
mp 1291 4454 41833
intro 41834
dne 41835
mp 1289 41830 41836
intro 41837
intro 13924
intro 41839
mp 1291 4454 41840
intro 41841
dne 41842
mp 1043 41838 41843
intro 41844
mp 1293 4454 4454
intro 41846
intro 41847
mp 1295 4454 41848
intro 41849
dne 41850
mp 238 41851 25315
mp 1292 41845 41852
mp 110 4454 41853
intro 41854
subst 2415 0 118 40474 14115
mp 1284 4454 4454
intro 41857
intro 41858
mp 1295 4454 41859
intro 41860
dne 41861
mp 231 41862 4454
subst 320 118 0 41856 41863
mp 110 4454 41864
intro 41865
mp 8743 41855 41866
intro 41867
dne 41868
intro 41869
intro 41870
gen 41871
gen 41872
gen 41873
gen 41874
mp 1302 41744 41875
intro 41876
imp 3652 95
all 41878
imp 41879 95
imp 264 41880
spec 1233 8 4454
spec 41881 0 41882
mp 264 41883 9527
imp 40365 95
imp 40379 95
all 41886
imp 41887 95
spec 41886 0 4454
imp 248 40379
imp 318 40404
all 41891
imp 39965 40419
all 41893
all 41894
spec 1262 118 4454
spec 41895 20 41896
spec 41892 8 41897
spec 41890 0 41898
mp 230 41899 4454
mp 1258 41889 41900
intro 41901
mp 41888 4454 41902
intro 41903
gen 41904
mp 1227 4454 41905
intro 41906
dne 41907
mp 41885 4454 41908
intro 41909
gen 41910
mp 1230 41884 41911
intro 41912
dne 41913
mp 1280 4454 41914
intro 41915
imp 197 13817
+ 65 20
= 41918 20
imp 41919 95
all 41920
imp 41921 95
imp 41922 95
imp 192 41923
imp 41924 95
imp 264 41925
imp 41926 95
imp 41917 41927
imp 41928 95
spec 1278 8 4454
mp 41917 4454 13922
mp 264 41229 4454
mp 2637 41932 37863
intro 41933
dne 41934
intro 41935
mp 41926 41931 41936
intro 41937
mp 41929 41930 41938
intro 41939
mp 1280 4454 41940
intro 41941
mp 198 41916 41942
intro 41943
dne 41944
gen 41945
gen 41946
mp 1282 41877 41947
intro 41948
spec 14754 20 14755
imp 192 264
imp 1773 41951
spec 37928 199 37929
spec 41952 20 41953
imp 103 521
spec 181 1 4454
spec 41955 0 41956
mp 103 41957 9522
mp 521 41954 41958
mp 225 41959 40246
mp 238 41950 41960
mp 25303 41961 30742
intro 41962
dne 41963
intro 41964
mp 1246 4454 41965
mp 225 4454 40246
spec 1249 8 4454
mp 227 41968 40241
intro 41969
mp 1251 41967 41970
intro 41971
intro 41972
mp 1255 41966 41973
intro 41974
intro 41975
gen 41976
gen 41977
gen 41978
gen 41979
mp 1263 41949 41980
intro 41981
imp 344 95
all 41983
imp 41984 95
imp 39958 95
all 41986
imp 41987 95
spec 41986 8 4454
imp 248 2193
imp 318 40392
all 41991
imp 39965 3784
all 41993
all 41994
spec 259 118 4454
spec 41995 20 41996
spec 41992 8 41997
spec 41990 0 41998
mp 230 41999 4454
mp 255 41989 42000
intro 42001
mp 41988 4454 42002
intro 42003
gen 42004
mp 1227 4454 42005
intro 42006
dne 42007
mp 41985 4454 42008
intro 42009
gen 42010
mp 1230 41884 42011
intro 42012
dne 42013
mp 1242 4454 42014
intro 42015
+ 37634 0
= 42017 20
imp 42018 95
imp 270 42019
imp 42020 95
imp 42021 95
all 42022
imp 42023 95
imp 264 42024
imp 42025 95
imp 1640 42026
imp 42027 95
spec 1240 1 4454
mp 42025 37891 41936
intro 42030
mp 42028 42029 42031
intro 42032
mp 1242 4454 42033
intro 42034
mp 198 42016 42035
intro 42036
dne 42037
gen 42038
gen 42039
mp 1244 41982 42040
intro 42041
spec 265 0 4454
mp 264 42043 4454
imp 340 95
all 42045
imp 42046 95
imp 32819 95
all 42048
imp 42049 95
+ 12789 8
= 42051 133
imp 42052 95
all 42053
imp 42054 95
imp 42055 95
imp 31375 42056
imp 42057 95
imp 42058 95
all 42059
spec 533 0 4454
spec 532 20 42061
= 10 274
imp 42063 95
all 42064
imp 42065 95
+ 38862 0
= 42067 276
imp 42068 95
imp 42066 42069
imp 42070 95
imp 42071 95
all 42072
imp 42073 95
imp 42074 95
all 42075
imp 42076 95
= 10 277
imp 42078 95
all 42079
imp 42080 95
+ 282 0
= 42082 466
imp 42083 95
imp 42081 42084
imp 42085 95
imp 42086 95
all 42087
imp 42088 95
imp 42089 95
all 42090
imp 42091 95
spec 42090 0 4454
imp 354 42053
imp 42094 95
spec 42072 8 4454
mp 354 4454 4454
mp 42052 42097 4454
intro 42098
mp 42095 42096 42099
intro 42100
mp 42074 42093 42101
intro 42102
mp 42092 4454 42103
intro 42104
gen 42105
mp 42054 4454 42106
intro 42107
dne 42108
intro 42109
mp 42055 4454 4454
intro 42111
intro 42112
mp 42057 4454 42113
intro 42114
dne 42115
mp 42055 42110 42116
intro 42117
mp 31375 4454 4454
intro 42119
intro 42120
mp 42057 4454 42121
intro 42122
dne 42123
mp 31375 42118 42124
intro 42125
mp 42058 42126 4454
mp 42077 4454 42127
intro 42128
gen 42129
mp 42060 42062 42130
intro 42131
dne 42132
subst 42050 199 8 37791 42133
mp 42047 4454 42134
intro 42135
gen 42136
mp 202 42044 42137
intro 42138
dne 42139
intro 42140
gen 42141
gen 42142
mp 1234 42042 42143
intro 42144
mp 1225 42145 4549
intro 42146
= 57 454
imp 42148 95
all 42149
imp 42150 95
imp 42151 95
imp 452 42152
imp 42153 95
= 57 389
imp 42155 95
all 42156
imp 42157 95
imp 42158 95
imp 387 42159
imp 42160 95
s 1330
+ 42162 0
= 42163 472
imp 42164 95
all 42165
imp 42166 95
+ 477 1330
= 57 42168
imp 42169 95
all 42170
imp 42171 95
imp 42172 95
imp 42167 42173
imp 42174 95
imp 42161 42175
imp 465 42176
all 42177
all 42178
imp 42154 95
imp 42179 42180
imp 42181 95
imp 42182 95
imp 42154 42183
imp 42184 95
imp 42185 95
all 42186
imp 42187 95
spec 1217 57 4454
s 15716
= 446 42190
imp 42191 95
all 42192
imp 42193 95
* 0 42190
+ 42195 57
= 57 42196
imp 42197 95
all 42198
imp 42199 95
imp 42200 95
imp 42194 42201
imp 42202 95
* 174 57
s 42204
= 10 42205
imp 42206 95
all 42207
imp 42208 95
* 0 42205
+ 42210 8
= 57 42211
imp 42212 95
all 42213
imp 42214 95
imp 42215 95
imp 42209 42216
imp 42217 95
+ 38911 0
* 470 57
s 42220
= 42219 42221
imp 42222 95
all 42223
imp 42224 95
* 0 42221
+ 42226 1659
= 57 42227
imp 42228 95
all 42229
imp 42230 95
imp 42231 95
imp 42225 42232
imp 42233 95
imp 42218 42234
imp 465 42235
all 42236
all 42237
imp 42203 95
imp 42238 42239
imp 42240 95
imp 42241 95
imp 42203 42242
imp 42243 95
spec 42186 57 4454
= 9881 42190
spec 42192 1 4454
= 9881 0
= 0 42190
= 42190 0
= 42190 199
refl 42190
law 42252
subst 42251 15716 57 15727 42253
subst 42250 445 13171 14074 42254
subst 42249 42190 13171 42255 42253
= 9881 2
refl 9881
law 42258
subst 42257 445 13171 14074 42259
subst 42248 14990 13171 14994 42260
subst 42248 13171 42190 42256 42261
mp 42246 42247 42262
intro 42263
mp 42194 4454 42264
* 1 42190
+ 42266 57
= 57 42267
spec 42198 1 4454
= 0 42267
= 42267 0
= 42267 14089
= 42266 0
* 1 13171
spec 55 13171 4454
= 42266 54
refl 42266
law 42277
subst 42276 42190 13171 42255 42278
subst 42273 42274 1 42275 42279
refl 42267
law 42281
subst 42272 42266 1 42280 42282
subst 42271 10199 57 10251 42283
subst 42270 42267 57 42284 42282
mp 42268 42269 42285
intro 42286
mp 42200 42265 42287
intro 42288
mp 42203 4454 42289
= 175 20
imp 42291 95
all 42292
imp 42293 95
spec 187 8 4454
= 5 20
imp 42296 95
all 42297
imp 42298 95
= 298 1
imp 42300 95
all 42301
imp 42302 95
imp 103 16816
imp 42303 42304
= 275 20
imp 42306 95
all 42307
imp 42308 95
imp 114 1524
imp 42309 42310
all 42311
spec 131 9 4454
spec 42312 1 42313
spec 42305 8 42314
mp 465 42315 4454
spec 103 8 4454
mp 42299 42316 42317
mp 42294 42295 42318
intro 42319
dne 42320
intro 42321
intro 42322
gen 42323
gen 42324
mp 42238 4454 42325
mp 42203 42326 42289
intro 42327
mp 42241 42290 42328
intro 42329
mp 42244 42245 42330
intro 42331
mp 42188 42189 42332
intro 42333
gen 42334
mp 1220 42147 42335
intro 42336
imp 598 264
all 42338
imp 1185 42339
all 42340
imp 513 264
all 42342
ind 1185
imp 1658 514
spec 516 8 4454
spec 42345 0 42346
mp 513 42347 4454
subst 2415 0 57 42348 14115
subst 264 57 0 42349 14696
intro 42350
gen 42351
mp 42343 42344 42352
= 8 11281
imp 42354 95
imp 37451 42355
imp 42356 95
imp 42357 95
all 42358
imp 42359 95
imp 1946 42360
imp 4504 587
imp 42362 95
imp 42363 95
imp 461 42364
imp 42365 95
imp 42366 95
all 42367
imp 42368 95
imp 42369 95
all 42370
imp 42371 95
= 8 36297
imp 42373 95
imp 38636 42374
imp 42375 95
imp 42376 95
all 42377
imp 42378 95
imp 42372 42379
all 42380
spec 660 20 4454
spec 42381 8 42382
spec 42361 0 42383
mp 598 42384 4454
mp 651 4454 4454
intro 42386
intro 42387
mp 653 4454 42388
intro 42389
dne 42390
subst 1264 8 650 42391 13921
spec 702 0 4454
spec 701 118 42393
imp 37451 264
spec 42395 0 4454
mp 649 4454 4454
intro 42397
intro 42398
mp 653 4454 42399
intro 42400
dne 42401
mp 649 42396 42402
mp 264 42394 42403
mp 768 42404 4454
subst 264 650 8 42392 42405
mp 695 4454 42406
intro 42407
gen 42408
mp 656 42385 42409
intro 42410
dne 42411
intro 42412
gen 42413
intro 42414
gen 42415
mp 42341 42353 42416
intro 42417
gen 42418
mp 1188 42337 42419
intro 42420
+ 603 546
= 175 42422
imp 42423 95
all 42424
imp 42425 95
imp 42426 1122
all 42427
all 42428
+ 466 274
s 42430
* 42431 8
s 42432
= 1147 42433
imp 42434 95
all 42435
imp 42436 95
* 0 42433
+ 42438 1145
= 20 42439
imp 42440 95
all 42441
imp 42442 95
imp 42443 95
imp 42437 42444
imp 42445 95
imp 42446 95
imp 42429 42447
imp 42448 95
imp 42449 95
imp 461 42450
imp 42451 95
imp 42452 95
all 42453
imp 42454 95
imp 42455 95
all 42456
imp 42457 95
imp 42372 42458
all 42459
imp 1178 42460
all 42461
+ 551 1
= 175 42463
imp 42464 95
all 42465
imp 42466 95
imp 42467 619
all 42468
all 42469
s 303
+ 42471 0
s 32294
* 42473 8
s 42474
= 42472 42475
imp 42476 95
all 42477
imp 42478 95
* 0 42475
+ 42480 303
= 20 42481
imp 42482 95
all 42483
imp 42484 95
imp 42485 95
imp 42479 42486
imp 42487 95
imp 42488 95
imp 42470 42489
imp 42490 95
imp 42491 95
imp 461 42492
imp 42493 95
imp 42494 95
all 42495
imp 42496 95
imp 42497 95
all 42498
imp 42499 95
imp 37849 42500
all 42501
ind 1178
+ 603 1
= 175 42504
imp 42505 95
all 42506
imp 42507 95
imp 42508 1122
all 42509
all 42510
+ 466 1
s 42512
* 42513 8
s 42514
= 298 42515
imp 42516 95
all 42517
imp 42518 95
* 0 42515
+ 42520 118
= 20 42521
imp 42522 95
all 42523
imp 42524 95
imp 42525 95
imp 42519 42526
imp 42527 95
imp 42528 95
imp 42511 42529
imp 42530 95
imp 42531 95
imp 461 42532
imp 42533 95
imp 42534 95
all 42535
imp 42536 95
imp 42537 95
all 42538
imp 42539 95
= 0 75
= 76 20
imp 39511 514
spec 516 118 4454
spec 42543 0 42544
mp 37849 42545 4454
subst 2415 0 57 42546 14115
spec 59 8 4454
subst 42542 57 0 42547 42548
refl 65
law 42550
subst 42541 65 8 42549 42551
imp 892 1122
all 42553
all 42554
= 1495 39532
imp 42556 95
all 42557
imp 42558 95
+ 39537 276
= 20 42560
imp 42561 95
all 42562
imp 42563 95
imp 42564 95
imp 42559 42565
imp 42566 95
imp 42567 95
imp 42555 42568
imp 42569 95
imp 42570 95
imp 461 42571
imp 42572 95
imp 42573 95
all 42574
imp 42575 95
imp 42576 95
all 42577
imp 42578 95
= 0 11239
refl 11035
law 42581
subst 42580 11035 20 11037 42582
subst 42579 20 11035 42583 4454
subst 42540 8 65 42552 42584
intro 42585
gen 42586
mp 42502 42503 42587
imp 1915 1463
all 42589
all 42590
imp 42591 1935
imp 42592 95
imp 42593 95
imp 461 42594
imp 42595 95
imp 42596 95
all 42597
imp 42598 95
imp 42599 95
all 42600
imp 42601 95
= 8 36335
imp 42603 95
imp 40918 42604
imp 42605 95
imp 42606 95
all 42607
imp 42608 95
imp 42602 42609
imp 550 37406
all 42611
all 42612
imp 42613 587
imp 42614 95
imp 42615 95
imp 461 42616
imp 42617 95
imp 42618 95
all 42619
imp 42620 95
imp 42621 95
all 42622
imp 42623 95
= 8 22918
imp 42625 95
imp 38476 42626
imp 42627 95
imp 42628 95
all 42629
imp 42630 95
imp 42624 42631
all 42632
spec 660 133 4454
spec 42633 8 42634
spec 42610 0 42635
mp 42372 42636 4454
+ 1026 1911
= 175 42638
imp 42639 95
all 42640
imp 42641 95
imp 42642 1463
all 42643
all 42644
+ 551 277
s 42646
* 42647 8
s 42648
= 38850 42649
imp 42650 95
all 42651
imp 42652 95
* 0 42649
+ 42654 35889
= 20 42655
imp 42656 95
all 42657
imp 42658 95
imp 42659 95
imp 42653 42660
imp 42661 95
imp 42662 95
imp 42645 42663
imp 42664 95
imp 42665 95
imp 461 42666
imp 42667 95
imp 42668 95
all 42669
imp 42670 95
imp 42671 95
all 42672
imp 42673 95
+ 1447 2091
= 175 42675
imp 42676 95
all 42677
imp 42678 95
imp 42679 37406
all 42680
all 42681
s 42422
* 42683 8
s 42684
= 298 42685
imp 42686 95
all 42687
imp 42688 95
* 0 42685
+ 42690 118
= 20 42691
imp 42692 95
all 42693
imp 42694 95
imp 42695 95
imp 42689 42696
imp 42697 95
imp 42698 95
imp 42682 42699
imp 42700 95
imp 42701 95
imp 461 42702
imp 42703 95
imp 42704 95
all 42705
imp 42706 95
imp 42707 95
all 42708
imp 42709 95
* 704 276
* 313 466
= 42712 0
* 118 36297
* 133 467
= 42715 1981
subst 1264 8 36297 4454 13921
refl 42714
law 42718
subst 42716 36297 8 42717 42719
* 0 1076
= 0 42715
= 42715 0
* 650 276
* 1330 0
* 8 1981
= 42725 42726
spec 91 118 37108
spec 42727 276 42728
= 42712 36335
spec 11282 0 11283
refl 42711
law 42732
subst 42730 704 650 42731 42733
= 0 42712
all 37121
spec 92 118 4454
spec 42736 0 42737
spec 36670 276 42738
subst 42735 42711 42714 42739 42733
subst 42723 42711 42724 42734 42740
subst 42723 42724 42721 42729 42741
subst 42722 42714 42721 42742 42719
subst 42713 42724 42721 42729 42734
subst 42713 42721 42714 42743 42744
subst 42713 42714 154 42720 42745
imp 892 37406
all 42747
all 42748
* 3001 1026
s 42750
+ 42751 0
= 42752 39532
imp 42753 95
all 42754
imp 42755 95
+ 39537 42750
= 20 42757
imp 42758 95
all 42759
imp 42760 95
imp 42761 95
imp 42756 42762
imp 42763 95
imp 42764 95
imp 42749 42765
imp 42766 95
imp 42767 95
imp 461 42768
imp 42769 95
imp 42770 95
all 42771
imp 42772 95
imp 42773 95
all 42774
imp 42775 95
+ 133 174
= 40274 0
+ 20 133
+ 57 42779
+ 276 297
= 0 42781
= 42781 0
+ 133 10770
+ 276 10015
= 42785 0
+ 57 139
+ 57 40273
= 42788 234
spec 36914 20 36915
refl 42787
law 42791
subst 42789 139 42779 42790 42792
+ 276 234
+ 57 1439
= 42794 42795
spec 37009 57 37010
spec 42796 20 42797
subst 42786 42787 42780 42793 42798
= 42781 1439
= 24489 199
refl 36318
law 42802
subst 42801 11035 20 11037 42803
addS 20 1
law 42805
subst 17811 36318 174 42804 42806
refl 4143
law 42808
subst 14827 4143 174 42807 42809
subst 10305 4143 10770 14001 42810
refl 42777
law 42812
subst 42800 174 10770 42811 42813
subst 42783 42784 42780 42799 42814
subst 42782 42777 42780 42815 42813
+ 42779 57
+ 118 276
+ 42818 57
= 42819 0
+ 20 10966
spec 13987 133 13993
+ 20 14815
+ 118 14844
= 42824 119
spec 36914 57 36915
refl 42823
law 42827
subst 42825 14815 10966 42826 42828
+ 42818 0
+ 118 1439
= 42830 42831
spec 14010 133 14011
spec 42832 57 42833
subst 42820 42823 42821 42829 42834
subst 42820 42821 42780 42822 42835
s 42779
= 0 42819
+ 42779 1
s 42839
+ 42818 1
s 42841
= 42842 199
add0 42779
law 42844
refl 42840
law 42846
subst 42843 42839 42779 42845 42847
addS 42779 1
law 42849
subst 42820 42840 42837 42848 42850
refl 42817
law 42852
subst 42838 42817 42837 42851 42853
= 40274 199
refl 1573
law 42856
subst 42855 139 42779 42790 42857
subst 42778 42837 42817 42854 42858
subst 42778 42817 42780 42836 42859
subst 42778 42780 42777 42816 42860
+ 1026 551
= 175 42862
imp 42863 95
all 42864
imp 42865 95
imp 42866 1463
all 42867
all 42868
+ 551 276
s 42870
* 42871 8
s 42872
= 41277 42873
imp 42874 95
all 42875
imp 42876 95
* 0 42873
+ 42878 8945
= 20 42879
imp 42880 95
all 42881
imp 42882 95
imp 42883 95
imp 42877 42884
imp 42885 95
imp 42886 95
imp 42869 42887
imp 42888 95
imp 42889 95
imp 461 42890
imp 42891 95
imp 42892 95
all 42893
imp 42894 95
imp 42895 95
all 42896
imp 42897 95
+ 1447 603
= 175 42899
imp 42900 95
all 42901
imp 42902 95
imp 42903 37406
all 42904
all 42905
s 1137
* 42907 8
s 42908
= 298 42909
imp 42910 95
all 42911
imp 42912 95
* 0 42909
+ 42914 118
= 20 42915
imp 42916 95
all 42917
imp 42918 95
imp 42919 95
imp 42913 42920
imp 42921 95
imp 42922 95
imp 42906 42923
imp 42924 95
imp 42925 95
imp 461 42926
imp 42927 95
imp 42928 95
all 42929
imp 42930 95
imp 42931 95
all 42932
imp 42933 95
s 42899
= 175 42935
imp 42936 95
all 42937
imp 42938 95
imp 42939 37406
all 42940
all 42941
s 42907
* 42943 8
s 42944
= 41014 42945
imp 42946 95
all 42947
imp 42948 95
* 0 42945
+ 42950 41012
= 20 42951
imp 42952 95
all 42953
imp 42954 95
imp 42955 95
imp 42949 42956
imp 42957 95
imp 42958 95
imp 42942 42959
imp 42960 95
imp 42961 95
imp 461 42962
imp 42963 95
imp 42964 95
all 42965
imp 42966 95
imp 42967 95
all 42968
imp 42969 95
imp 42934 42970
spec 41071 139 41072
spec 42971 704 42972
= 41413 42909
imp 42974 95
all 42975
imp 42976 95
+ 42914 2846
= 20 42978
imp 42979 95
all 42980
imp 42981 95
imp 42982 95
imp 42977 42983
imp 42984 95
imp 42985 95
imp 42906 42986
imp 42987 95
imp 42988 95
imp 461 42989
imp 42990 95
imp 42991 95
all 42992
imp 42993 95
imp 42994 95
all 42995
imp 42996 95
imp 40918 42997
spec 42998 0 4454
mp 38636 42999 4454
mp 42898 42973 43000
subst 42776 1573 42777 42861 43001
subst 42710 42711 154 42746 43002
intro 43003
mp 42373 4454 4454
intro 43005
intro 43006
mp 42375 4454 43007
intro 43008
dne 43009
mp 42373 43004 43010
intro 43011
mp 38636 4454 4454
intro 43013
intro 43014
mp 42375 4454 43015
intro 43016
dne 43017
mp 38636 43012 43018
intro 43019
mp 42376 43020 4454
mp 42674 4454 43021
intro 43022
gen 43023
mp 42378 42637 43024
intro 43025
dne 43026
intro 43027
gen 43028
intro 43029
gen 43030
mp 42462 42588 43031
intro 43032
gen 43033
gen 43034
gen 43035
mp 1183 42421 43036
intro 43037
* 276 551
s 43039
+ 43040 0
= 43041 33054
imp 43042 95
all 43043
imp 43044 95
+ 33059 43039
= 20 43046
imp 43047 95
all 43048
imp 43049 95
imp 43050 95
imp 43045 43051
imp 43052 95
imp 43053 95
imp 37299 43054
imp 43055 95
imp 43056 95
imp 461 43057
imp 43058 95
imp 43059 95
all 43060
imp 43061 95
imp 43062 95
all 43063
imp 43064 95
= 10 785
imp 43066 95
all 43067
imp 43068 95
* 0 785
+ 43070 8
= 466 43071
imp 43072 95
all 43073
imp 43074 95
imp 43075 95
imp 43069 43076
imp 43077 95
imp 43078 396
imp 33046 43079
all 43080
all 43081
imp 43082 95
imp 43053 43083
imp 43084 95
imp 43085 95
all 43086
imp 43087 95
imp 43088 95
all 43089
imp 907 396
imp 33129 43091
all 43092
all 43093
imp 43094 95
imp 33148 43095
imp 43096 95
imp 43097 95
all 43098
imp 43099 95
imp 43100 95
all 43101
imp 43102 95
= 1026 995
imp 43104 95
all 43105
imp 43106 95
imp 43107 95
imp 993 43108
imp 43109 95
imp 43110 396
imp 987 43111
all 43112
all 43113
imp 43114 95
imp 983 43115
imp 43116 95
imp 43117 95
all 43118
imp 43119 95
imp 43120 95
all 43121
imp 43122 95
all 43123
all 43124
spec 1018 8 4454
spec 43125 0 43126
spec 1016 297 43127
spec 43103 36641 43128
* 466 603
s 43130
+ 43131 0
= 43132 33135
imp 43133 95
all 43134
imp 43135 95
+ 33140 43130
= 20 43137
imp 43138 95
all 43139
imp 43140 95
imp 43141 95
imp 43136 43142
imp 43143 95
imp 43144 95
imp 37352 43145
imp 43146 95
imp 43147 95
imp 461 43148
imp 43149 95
imp 43150 95
all 43151
imp 43152 95
imp 43153 95
all 43154
imp 43155 95
imp 40926 37406
all 43157
all 43158
* 551 1026
s 43160
+ 43161 0
= 43162 40932
imp 43163 95
all 43164
imp 43165 95
+ 40937 43160
= 20 43167
imp 43168 95
all 43169
imp 43170 95
imp 43171 95
imp 43166 43172
imp 43173 95
imp 43174 95
imp 43159 43175
imp 43176 95
imp 43177 95
imp 461 43178
imp 43179 95
imp 43180 95
all 43181
imp 43182 95
imp 43183 95
all 43184
imp 43185 95
= 118 454
imp 43187 95
all 43188
imp 43189 95
imp 43190 95
imp 452 43191
imp 43192 95
= 276 389
imp 43194 95
all 43195
imp 43196 95
imp 43197 95
imp 387 43198
imp 43199 95
= 276 1455
imp 43201 95
all 43202
imp 43203 95
imp 43204 95
imp 1454 43205
imp 43206 95
imp 43200 43207
imp 33129 43208
all 43209
all 43210
= 118 43137
imp 43212 95
all 43213
imp 43214 95
imp 43215 95
imp 43136 43216
imp 43217 95
imp 43218 95
imp 43211 43219
imp 43220 95
imp 43221 95
imp 43193 43222
imp 43223 95
imp 43224 95
all 43225
imp 43226 95
spec 43184 8 4454
spec 43225 0 4454
= 446 31596
imp 43230 95
all 43231
imp 43232 95
* 0 31596
+ 43234 57
= 133 43235
imp 43236 95
all 43237
imp 43238 95
imp 43239 95
imp 43233 43240
imp 43241 95
= 234 546
imp 43243 95
all 43244
imp 43245 95
= 234 1911
imp 43247 95
all 43248
imp 43249 95
= 10 31574
imp 43251 95
all 43252
imp 43253 95
* 0 31574
+ 43255 8
= 276 43256
imp 43257 95
all 43258
imp 43259 95
imp 43260 95
imp 43254 43261
imp 43262 95
= 10 31652
imp 43264 95
all 43265
imp 43266 95
* 0 31652
+ 43268 8
= 118 43269
imp 43270 95
all 43271
imp 43272 95
imp 43273 95
imp 43267 43274
imp 43275 95
imp 43263 43276
imp 43250 43277
spec 43081 1 4454
spec 43278 57 43279
spec 521 276 4454
mp 43246 43280 43281
mp 43242 43282 4454
mp 461 4454 43283
imp 2860 95
* 470 276
s 43286
= 1109 43287
imp 43288 95
all 43289
imp 43290 95
* 0 43287
+ 43292 1107
= 466 43293
imp 43294 95
all 43295
imp 43296 95
imp 43297 95
imp 43291 43298
imp 43299 95
+ 470 0
= 43301 2091
imp 43302 95
all 43303
imp 43304 95
= 1779 2154
imp 43306 95
all 43307
imp 43308 95
* 1778 466
s 43310
= 10 43311
imp 43312 95
all 43313
imp 43314 95
* 0 43311
+ 43316 8
= 551 43317
imp 43318 95
all 43319
imp 43320 95
imp 43321 95
imp 43315 43322
imp 43323 95
* 1778 133
s 43325
= 10 43326
imp 43327 95
all 43328
imp 43329 95
* 0 43326
+ 43331 8
= 276 43332
imp 43333 95
all 43334
imp 43335 95
imp 43336 95
imp 43330 43337
imp 43338 95
imp 43324 43339
imp 43309 43340
* 0 603
imp 1002 43078
imp 40926 43343
all 43344
spec 43345 9 4454
spec 43341 43342 43346
= 1779 9
imp 43348 95
all 43349
imp 43350 95
imp 16816 43351
spec 181 9 4454
spec 43352 551 43353
mp 1369 43354 4454
mp 43305 43347 43355
* 297 466
s 43357
= 10 43358
imp 43359 95
all 43360
imp 43361 95
* 0 43358
+ 43363 8
= 551 43364
imp 43365 95
all 43366
imp 43367 95
imp 43368 95
imp 43362 43369
imp 43370 95
= 1450 43311
imp 43372 95
all 43373
imp 43374 95
+ 43316 1448
= 551 43376
imp 43377 95
all 43378
imp 43379 95
imp 43380 95
imp 43375 43381
imp 43382 95
imp 43371 43383
imp 40582 43384
* 470 551
s 43386
= 37393 43387
imp 43388 95
all 43389
imp 43390 95
* 0 43387
+ 43392 37391
= 603 43393
imp 43394 95
all 43395
imp 43396 95
imp 43397 95
imp 43391 43398
imp 43399 95
imp 1002 43400
imp 8914 43401
all 43402
spec 43403 8 4454
spec 43385 0 43404
mp 1369 43405 4454
all 43345
imp 3926 1036
all 43408
all 43409
= 298 2154
imp 43411 95
all 43412
imp 43413 95
imp 437 43371
imp 43414 43415
imp 43410 43416
= 175 9076
imp 43418 95
all 43419
imp 43420 95
* 174 1026
s 43422
= 10 43423
imp 43424 95
all 43425
imp 43426 95
* 0 43423
+ 43428 8
= 1447 43429
imp 43430 95
all 43431
imp 43432 95
imp 43433 95
imp 43427 43434
imp 43435 95
imp 43436 1002
imp 43421 43437
all 43438
all 43439
imp 43078 1002
imp 40926 43441
imp 43440 43442
all 43443
* 174 1447
s 43445
= 10 43446
imp 43447 95
all 43448
imp 43449 95
* 0 43446
+ 43451 8
= 2145 43452
imp 43453 95
all 43454
imp 43455 95
imp 43456 95
imp 43450 43457
imp 43458 95
imp 43459 1035
imp 892 43460
all 43461
all 43462
imp 907 1035
imp 1043 43464
imp 43463 43465
all 43466
all 43467
* 174 2145
s 43469
= 10 43470
imp 43471 95
all 43472
imp 43473 95
* 0 43470
+ 43475 8
= 2067 43476
imp 43477 95
all 43478
imp 43479 95
imp 43480 95
imp 43474 43481
imp 43482 95
= 1447 900
imp 43484 95
all 43485
imp 43486 95
imp 43487 95
imp 898 43488
imp 43489 95
imp 43483 43490
imp 892 43491
all 43492
all 43493
= 603 948
imp 43495 95
all 43496
imp 43497 95
imp 43498 95
imp 946 43499
imp 43500 95
imp 43501 43436
imp 1043 43502
imp 43494 43503
all 43504
all 43505
all 43506
* 174 2067
s 43508
= 10 43509
imp 43510 95
all 43511
imp 43512 95
* 0 43509
+ 43514 8
= 2315 43515
imp 43516 95
all 43517
imp 43518 95
imp 43519 95
imp 43513 43520
imp 43521 95
imp 43522 907
imp 892 43523
all 43524
all 43525
imp 1050 43459
imp 1043 43527
imp 43526 43528
all 43529
all 43530
all 43531
all 43532
= 3052 1028
imp 43534 95
all 43535
imp 43536 95
imp 43537 95
imp 1025 43538
imp 43539 95
imp 43540 907
imp 892 43541
all 43542
all 43543
= 2067 900
imp 43545 95
all 43546
imp 43547 95
imp 43548 95
imp 898 43549
imp 43550 95
imp 1050 43551
imp 1043 43552
imp 43544 43553
all 43554
all 43555
all 43556
all 43557
all 43558
spec 1059 276 4454
spec 43559 133 43560
spec 43533 118 43561
spec 43507 20 43562
spec 43468 1911 43563
spec 43444 8 43564
spec 43417 0 43565
mp 43407 43566 4454
mp 33046 43567 4454
mp 396 43568 4454
mp 43078 43406 43569
mp 43300 43356 43570
intro 43571
= 28 603
imp 43573 95
all 43574
imp 43575 95
imp 321 16816
imp 127 43577
spec 216 8 4454
spec 43578 551 43579
spec 22016 551 22017
mp 33046 43581 4454
mp 43576 43580 43582
mp 43285 43583 4454
mp 1369 43572 43584
mp 1121 4454 43585
intro 43586
* 20 1447
s 43588
+ 43589 0
* 37947 133
s 43591
= 43590 43592
imp 43593 95
all 43594
imp 43595 95
* 0 43592
+ 43597 43588
= 276 43598
imp 43599 95
all 43600
imp 43601 95
imp 43602 95
imp 43596 43603
imp 43604 95
subst 1264 8 551 4454 13921
* 3930 133
s 43607
= 1450 43608
imp 43609 95
all 43610
imp 43611 95
* 0 43608
+ 43613 1448
= 276 43614
imp 43615 95
all 43616
imp 43617 95
imp 43618 95
imp 43612 43619
imp 43620 95
* 2091 118
s 43622
= 10 43623
imp 43624 95
all 43625
imp 43626 95
* 0 43623
+ 43628 8
= 133 43629
imp 43630 95
all 43631
imp 43632 95
imp 43633 95
imp 43627 43634
imp 43635 95
= 5329 43623
imp 43637 95
all 43638
imp 43639 95
+ 43628 551
= 133 43641
imp 43642 95
all 43643
imp 43644 95
imp 43645 95
imp 43640 43646
imp 43647 95
* 2154 133
s 43649
= 2092 43650
imp 43651 95
all 43652
imp 43653 95
* 0 43650
+ 43655 603
= 276 43656
imp 43657 95
all 43658
imp 43659 95
imp 43660 95
imp 43654 43661
imp 43662 95
= 10 43650
imp 43664 95
all 43665
imp 43666 95
+ 43655 8
= 276 43668
imp 43669 95
all 43670
imp 43671 95
imp 43672 95
imp 43667 43673
imp 43674 95
imp 43675 30427
imp 43663 43676
* 2093 276
s 43678
= 175 43679
imp 43680 95
all 43681
imp 43682 95
* 0 43679
+ 43684 20
= 466 43685
imp 43686 95
all 43687
imp 43688 95
imp 43689 95
imp 43683 43690
imp 43691 95
= 10 43679
imp 43693 95
all 43694
imp 43695 95
+ 43684 8
= 466 43697
imp 43698 95
all 43699
imp 43700 95
imp 43701 95
imp 43696 43702
imp 43703 95
imp 43704 110
imp 43692 43705
all 43706
= 175 43358
imp 43708 95
all 43709
imp 43710 95
+ 43363 20
= 551 43712
imp 43713 95
all 43714
imp 43715 95
imp 43716 95
imp 43711 43717
imp 43718 95
imp 43371 110
imp 43719 43720
all 43721
all 43722
= 603 418
imp 43724 95
all 43725
imp 43726 95
imp 43727 95
imp 416 43728
imp 43729 95
= 603 430
imp 43731 95
all 43732
imp 43733 95
imp 43734 95
imp 429 43735
imp 43736 95
imp 43737 110
imp 43730 43738
all 43739
all 43740
all 43741
spec 443 118 4454
spec 43742 20 43743
spec 43723 551 43744
spec 43707 466 43745
spec 43677 0 43746
* 2091 276
s 43748
= 5329 43749
imp 43750 95
all 43751
imp 43752 95
* 0 43749
+ 43754 551
= 466 43755
imp 43756 95
all 43757
imp 43758 95
imp 43759 95
imp 43753 43760
imp 43761 95
= 2092 2091
imp 43763 95
all 43764
imp 43765 95
= 2939 2154
imp 43767 95
all 43768
imp 43769 95
* 2154 466
s 43771
= 10 43772
imp 43773 95
all 43774
imp 43775 95
* 0 43772
+ 43777 8
= 551 43778
imp 43779 95
all 43780
imp 43781 95
imp 43782 95
imp 43776 43783
imp 43784 95
imp 43785 43675
imp 43770 43786
spec 43345 551 4454
spec 43787 466 43788
spec 98 1911 4454
mp 43766 43789 43790
mp 43762 43791 4454
mp 43648 43747 43792
= 175 825
imp 43794 95
all 43795
imp 43796 95
* 0 825
+ 43798 20
= 276 43799
imp 43800 95
all 43801
imp 43802 95
imp 43803 95
imp 43797 43804
imp 43805 95
subst 43806 8 551 4454 4454
mp 43636 43793 43807
subst 43621 466 0 43808 4454
subst 43605 551 8 43606 43809
mp 1121 4454 43810
intro 43811
mp 43285 43587 43812
intro 43813
dne 43814
intro 43815
intro 43816
gen 43817
gen 43818
mp 37299 4454 43819
mp 43053 43820 4454
intro 43821
mp 43056 43284 43822
intro 43823
mp 43059 43229 43824
intro 43825
mp 43227 43228 43826
intro 43827
intro 43828
mp 43082 4454 4454
intro 43830
intro 43831
mp 43084 4454 43832
intro 43833
dne 43834
mp 43082 43829 43835
intro 43836
mp 43053 4454 4454
intro 43838
intro 43839
mp 43084 4454 43840
intro 43841
dne 43842
mp 43053 43837 43843
intro 43844
mp 43085 43845 4454
mp 43186 4454 43846
intro 43847
gen 43848
mp 43087 4454 43849
intro 43850
dne 43851
mp 43156 4454 43852
intro 43853
gen 43854
mp 43090 43129 43855
intro 43856
dne 43857
intro 43858
mp 983 4454 4454
intro 43860
intro 43861
mp 1065 4454 43862
intro 43863
dne 43864
mp 983 43859 43865
intro 43866
mp 1063 4454 4454
intro 43868
intro 43869
mp 1065 4454 43870
intro 43871
dne 43872
mp 1063 43867 43873
intro 43874
mp 1066 4454 4454
intro 43876
intro 43877
mp 1068 4454 43878
intro 43879
dne 43880
mp 1066 43875 43881
intro 43882
mp 461 4454 4454
intro 43884
intro 43885
mp 1068 4454 43886
intro 43887
dne 43888
mp 461 43883 43889
intro 43890
mp 1069 43891 4454
mp 43065 4454 43892
intro 43893
gen 43894
mp 1071 4454 43895
intro 43896
dne 43897
mp 37296 4454 43898
intro 43899
gen 43900
mp 1074 4454 43901
intro 43902
dne 43903
intro 43904
gen 43905
gen 43906
gen 43907
mp 1106 43038 43908
intro 43909
* 297 551
s 43911
= 10 43912
imp 43913 95
all 43914
imp 43915 95
* 0 43912
+ 43917 8
= 603 43918
imp 43919 95
all 43920
imp 43921 95
imp 43922 95
imp 43916 43923
imp 43924 95
imp 43925 95
all 43926
imp 1035 95
all 43928
imp 43929 95
= 1447 389
imp 43931 95
all 43932
imp 43933 95
imp 43934 95
imp 387 43935
imp 43936 95
imp 43937 95
all 43938
imp 43939 95
all 43940
spec 544 466 4454
spec 43941 276 43942
spec 43930 8 43943
= 175 43912
imp 43945 95
all 43946
imp 43947 95
+ 43917 20
= 603 43949
imp 43950 95
all 43951
imp 43952 95
imp 43953 95
imp 43948 43954
imp 43955 95
* 274 603
s 43957
= 10 43958
imp 43959 95
all 43960
imp 43961 95
* 0 43958
+ 43963 8
= 1026 43964
imp 43965 95
all 43966
imp 43967 95
imp 43968 95
imp 43962 43969
imp 43970 95
= 175 788
imp 43972 95
all 43973
imp 43974 95
* 0 788
+ 43976 20
= 466 43977
imp 43978 95
all 43979
imp 43980 95
imp 43981 95
imp 43975 43982
imp 43983 95
= 10 788
imp 43985 95
all 43986
imp 43987 95
+ 43976 8
= 466 43989
imp 43990 95
all 43991
imp 43992 95
imp 43993 95
imp 43988 43994
imp 43995 95
* 274 466
s 43997
= 175 43998
imp 43999 95
all 44000
imp 44001 95
* 0 43998
+ 44003 20
= 551 44004
imp 44005 95
all 44006
imp 44007 95
imp 44008 95
imp 44002 44009
imp 44010 95
= 10 43998
imp 44012 95
all 44013
imp 44014 95
+ 44003 8
= 551 44016
imp 44017 95
all 44018
imp 44019 95
imp 44020 95
imp 44015 44021
imp 44022 95
imp 44023 110
imp 44011 44024
* 277 551
s 44026
= 175 44027
imp 44028 95
all 44029
imp 44030 95
* 0 44027
+ 44032 20
= 603 44033
imp 44034 95
all 44035
imp 44036 95
imp 44037 95
imp 44031 44038
imp 44039 95
= 10 44027
imp 44041 95
all 44042
imp 44043 95
+ 44032 8
= 603 44045
imp 44046 95
all 44047
imp 44048 95
imp 44049 95
imp 44044 44050
imp 44051 95
imp 44052 110
imp 44040 44053
all 44054
* 297 603
s 44056
= 175 44057
imp 44058 95
all 44059
imp 44060 95
* 0 44057
+ 44062 20
= 1026 44063
imp 44064 95
all 44065
imp 44066 95
imp 44067 95
imp 44061 44068
imp 44069 95
= 10 44057
imp 44071 95
all 44072
imp 44073 95
+ 44062 8
= 1026 44075
imp 44076 95
all 44077
imp 44078 95
imp 44079 95
imp 44074 44080
imp 44081 95
imp 44082 110
imp 44070 44083
all 44084
all 44085
= 1447 418
imp 44087 95
all 44088
imp 44089 95
imp 44090 95
imp 416 44091
imp 44092 95
= 1447 430
imp 44094 95
all 44095
imp 44096 95
imp 44097 95
imp 429 44098
imp 44099 95
imp 44100 110
imp 44093 44101
all 44102
all 44103
all 44104
spec 443 276 4454
spec 44105 133 44106
spec 44086 20 44107
spec 44055 0 44108
spec 44025 8 44109
imp 43971 44023
imp 13772 44111
imp 987 43437
all 44113
spec 44114 20 4454
spec 44112 0 44115
mp 13762 44116 4454
mp 43925 44117 4454
mp 43996 44110 44118
mp 43984 44119 4454
subst 43971 0 8 44120 4454
mp 43956 4454 44121
intro 44122
gen 44123
mp 43927 43944 44124
intro 44125
dne 44126
intro 44127
intro 44128
intro 44129
gen 44130
gen 44131
gen 44132
gen 44133
gen 44134
gen 44135
gen 44136
mp 1060 43910 44137
intro 44138
imp 772 734
imp 264 44140
all 44141
= 16779 8
imp 44143 95
all 44144
imp 44145 95
imp 44146 95
imp 44142 44147
imp 44148 95
imp 44149 95
imp 264 44150
imp 44151 95
imp 44152 95
all 44153
+ 466 118
+ 44155 0
= 44156 8
imp 44157 95
all 44158
imp 44159 95
imp 44160 95
imp 737 44161
imp 44162 95
imp 44163 95
imp 264 44164
imp 44165 95
imp 44166 95
all 44167
imp 44168 95
spec 747 119 4454
spec 44169 8 44170
imp 1035 396
imp 602 44172
all 44173
all 44174
imp 44175 95
imp 673 44176
imp 44177 95
imp 44178 95
all 44179
imp 44180 95
imp 44181 95
all 44182
imp 44183 95
imp 1002 955
imp 987 44185
all 44186
all 44187
imp 44188 95
all 44189
imp 1494 734
imp 264 44191
all 44192
imp 1035 955
imp 602 44194
all 44195
all 44196
imp 44197 95
all 44198
imp 44199 95
imp 5121 44200
imp 44193 44201
imp 264 44202
imp 43436 955
imp 892 44204
all 44205
all 44206
imp 44207 95
all 44208
imp 44209 95
imp 31135 44210
imp 737 44211
imp 264 44212
all 44213
= 2145 900
imp 44215 95
all 44216
imp 44217 95
imp 44218 95
imp 898 44219
imp 44220 95
imp 44221 955
imp 892 44222
all 44223
all 44224
imp 44225 95
all 44226
imp 44227 95
imp 31236 44228
imp 737 44229
imp 264 44230
all 44231
all 44232
spec 968 133 4454
spec 44233 118 44234
spec 44214 20 44235
spec 44203 0 44236
mp 264 44237 4454
mp 44142 44238 4454
= 1439 11952
imp 44240 95
all 44241
imp 44242 95
= 2648 44155
imp 44244 95
all 44245
imp 44246 95
imp 44160 5121
imp 44247 44248
= 2643 20
imp 44250 95
all 44251
imp 44252 95
imp 114 31135
imp 44253 44254
all 44255
spec 131 133 4454
spec 44256 12055 44257
spec 44249 0 44258
= 12055 12055
spec 44241 8 4454
refl 12055
law 44262
mp 44260 44261 44263
intro 44264
mp 44243 44259 44265
mp 44146 44266 4454
mp 5161 44239 44267
imp 43436 396
imp 1369 44269
all 44270
all 44271
imp 44272 95
imp 2271 44273
imp 44274 95
imp 44275 95
all 44276
imp 44277 95
imp 44278 95
all 44279
imp 44280 95
s 38833
= 275 44282
imp 44283 95
all 44284
imp 44285 95
* 0 44282
+ 44287 133
= 8 44288
imp 44289 95
all 44290
imp 44291 95
imp 44292 95
imp 44286 44293
imp 44294 95
= 133 43071
imp 44296 95
all 44297
imp 44298 95
imp 44299 95
imp 43069 44300
imp 44301 95
= 118 43071
imp 44303 95
all 44304
imp 44305 95
imp 44306 95
imp 43069 44307
imp 44308 95
imp 44302 44309
imp 602 44310
all 44311
all 44312
imp 44313 95
imp 44295 44314
imp 44315 95
imp 44316 95
all 44317
imp 1494 820
imp 264 44319
all 44320
imp 31073 878
imp 264 44322
all 44323
* 546 133
s 44325
= 175 44326
imp 44327 95
all 44328
imp 44329 95
* 0 44326
+ 44331 20
= 8 44332
imp 44333 95
all 44334
imp 44335 95
imp 44336 95
imp 44330 44337
imp 44338 95
= 276 900
imp 44340 95
all 44341
imp 44342 95
imp 44343 95
imp 898 44344
imp 44345 95
imp 44346 914
imp 1369 44347
all 44348
all 44349
imp 44350 95
imp 44339 44351
imp 44352 95
imp 44353 95
all 44354
imp 44355 95
imp 730 44356
imp 44324 44357
imp 238 44358
imp 730 776
imp 264 44360
all 44361
= 8 43977
imp 44363 95
all 44364
imp 44365 95
imp 44366 95
imp 43975 44367
imp 44368 95
= 466 995
imp 44370 95
all 44371
imp 44372 95
imp 44373 95
imp 993 44374
imp 44375 95
= 118 995
imp 44377 95
all 44378
imp 44379 95
imp 44380 95
imp 993 44381
imp 44382 95
imp 44376 44383
imp 892 44384
all 44385
all 44386
imp 44387 95
imp 44369 44388
imp 44389 95
imp 44390 95
all 44391
imp 44392 95
imp 772 44393
imp 44362 44394
imp 768 44395
all 44396
spec 930 0 4454
spec 929 8 44398
spec 44397 118 44399
spec 44359 20 44400
mp 695 44401 4454
mp 44321 44402 4454
= 44156 20
imp 44404 95
all 44405
imp 44406 95
= 119 44155
imp 44408 95
all 44409
imp 44410 95
+ 551 133
= 134 44412
imp 44413 95
all 44414
imp 44415 95
+ 44412 0
= 44417 8
imp 44418 95
all 44419
imp 44420 95
imp 44421 940
imp 44416 44422
spec 33503 11952 33504
spec 44423 8 44424
+ 20 276
= 44426 11952
spec 44409 276 4454
spec 13999 276 14000
mp 44427 44428 44429
intro 44430
mp 44411 44425 44431
mp 44407 44432 4454
mp 123 44403 44433
imp 43459 396
imp 32445 44435
all 44436
all 44437
imp 44438 95
imp 32840 44439
imp 44440 95
imp 44441 95
all 44442
imp 44443 95
imp 44444 95
all 44445
imp 44446 95
spec 44445 0 4454
imp 1035 44309
imp 602 44449
all 44450
all 44451
imp 44452 95
imp 44295 44453
imp 44454 95
spec 44276 20 4454
mp 44295 4454 4454
= 276 43364
imp 44458 95
all 44459
imp 44460 95
imp 44461 95
imp 43362 44462
imp 44463 95
= 133 43364
imp 44465 95
all 44466
imp 44467 95
imp 44468 95
imp 43362 44469
imp 44470 95
imp 44464 44471
imp 40563 44472
= 276 995
imp 44474 95
all 44475
imp 44476 95
imp 44477 95
imp 993 44478
imp 44479 95
imp 44376 44480
imp 32445 44481
all 44482
spec 44483 8 4454
spec 44473 0 44484
mp 602 44485 4454
* 297 1026
s 44487
= 10 44488
imp 44489 95
all 44490
imp 44491 95
* 0 44488
+ 44493 8
= 1447 44494
imp 44495 95
all 44496
imp 44497 95
imp 44498 95
imp 44492 44499
imp 44500 95
imp 44501 44464
imp 40563 44502
imp 43459 44376
imp 32445 44504
all 44505
spec 44506 8 4454
spec 44503 0 44507
mp 602 44508 4454
mp 1035 44509 4454
mp 44302 44486 44510
intro 44511
intro 44512
gen 44513
gen 44514
mp 44452 44457 44515
intro 44516
mp 44455 44456 44517
intro 44518
mp 44278 44448 44519
intro 44520
intro 44521
mp 44313 4454 4454
intro 44523
intro 44524
mp 44315 4454 44525
intro 44526
dne 44527
mp 44313 44522 44528
intro 44529
intro 44457
intro 44531
mp 44315 4454 44532
intro 44533
dne 44534
mp 44295 44530 44535
intro 44536
mp 44316 44537 4454
mp 44447 4454 44538
intro 44539
gen 44540
mp 44318 44434 44541
intro 44542
dne 44543
mp 44281 4454 44544
intro 44545
gen 44546
mp 44190 44268 44547
intro 44548
dne 44549
intro 44550
mp 44146 4454 4454
intro 44552
intro 44553
mp 44148 4454 44554
intro 44555
dne 44556
mp 44146 44551 44557
intro 44558
mp 44142 4454 4454
intro 44560
intro 44561
mp 44148 4454 44562
intro 44563
dne 44564
mp 44142 44559 44565
intro 44566
mp 44149 4454 4454
intro 44568
intro 44569
mp 44151 4454 44570
intro 44571
dne 44572
mp 44149 44567 44573
intro 44574
intro 39213
intro 44576
mp 44151 4454 44577
intro 44578
dne 44579
mp 264 44575 44580
intro 44581
mp 44152 44582 4454
mp 44184 4454 44583
intro 44584
gen 44585
mp 44154 44171 44586
intro 44587
dne 44588
gen 44589
gen 44590
gen 44591
gen 44592
mp 1019 44139 44593
intro 44594
imp 1002 44309
imp 4396 44596
all 44597
all 44598
imp 44599 95
all 44600
imp 44601 95
imp 730 44602
all 44603
= 28 20
imp 44605 95
all 44606
imp 44607 95
spec 44603 8 4454
spec 98 8 4454
mp 44608 44609 44610
intro 44611
= 175 274
imp 44613 95
all 44614
imp 44615 95
imp 44616 44596
all 44617
all 44618
imp 44619 95
all 44620
imp 44621 95
imp 225 44622
imp 44603 44623
all 44624
imp 465 956
all 44626
all 44627
imp 44628 95
all 44629
imp 44630 95
imp 42299 44631
ind 44603
= 1 389
imp 44634 95
all 44635
imp 44636 95
imp 44637 95
imp 387 44638
imp 44639 95
imp 43078 44640
imp 465 44641
all 44642
all 44643
spec 44629 1 4454
mp 44644 44645 42325
intro 44646
intro 44647
mp 44632 44633 44648
= 175 277
imp 44650 95
all 44651
imp 44652 95
imp 1035 914
imp 44653 44654
all 44655
all 44656
imp 44657 95
all 44658
imp 44659 95
imp 43371 95
all 44661
imp 1002 95
all 44663
imp 44664 95
= 1026 389
imp 44666 95
all 44667
imp 44668 95
imp 44669 95
imp 387 44670
imp 44671 95
imp 44672 95
all 44673
imp 44674 95
all 44675
spec 544 276 4454
spec 44676 133 44677
spec 44665 8 44678
imp 43436 44383
imp 550 44680
all 44681
all 44682
imp 44683 95
all 44684
imp 44685 95
* 274 276
s 44687
= 175 44688
imp 44689 95
all 44690
imp 44691 95
* 0 44688
+ 44693 20
= 8 44694
imp 44695 95
all 44696
imp 44697 95
imp 44698 95
imp 44692 44699
imp 44700 95
imp 44480 44383
imp 987 44702
all 44703
all 44704
imp 44705 95
imp 44701 44706
imp 44707 95
imp 44708 95
all 44709
= 65 466
imp 44711 95
all 44712
imp 44713 95
imp 1494 44714
imp 264 44715
all 44716
* 277 466
s 44718
= 175 44719
imp 44720 95
all 44721
imp 44722 95
* 0 44719
+ 44724 20
= 8 44725
imp 44726 95
all 44727
imp 44728 95
imp 44729 95
imp 44723 44730
imp 44731 95
= 466 1028
imp 44733 95
all 44734
imp 44735 95
imp 44736 95
imp 1025 44737
imp 44738 95
= 118 1028
imp 44740 95
all 44741
imp 44742 95
imp 44743 95
imp 1025 44744
imp 44745 95
imp 44739 44746
imp 602 44747
all 44748
all 44749
imp 44750 95
imp 44732 44751
imp 44752 95
imp 44753 95
all 44754
imp 44755 95
imp 1494 44756
imp 44717 44757
imp 1425 44758
= 65 551
imp 44760 95
all 44761
imp 44762 95
imp 730 44763
imp 264 44764
all 44765
= 8 43949
imp 44767 95
all 44768
imp 44769 95
imp 44770 95
imp 43948 44771
imp 44772 95
= 551 43429
imp 44774 95
all 44775
imp 44776 95
imp 44777 95
imp 43427 44778
imp 44779 95
= 118 43429
imp 44781 95
all 44782
imp 44783 95
imp 44784 95
imp 43427 44785
imp 44786 95
imp 44780 44787
imp 892 44788
all 44789
all 44790
imp 44791 95
imp 44773 44792
imp 44793 95
imp 44794 95
all 44795
imp 44796 95
imp 31073 44797
imp 44766 44798
imp 2127 44799
all 44800
= 603 900
imp 44802 95
all 44803
imp 44804 95
imp 44805 95
imp 898 44806
imp 44807 95
imp 44808 914
imp 892 44809
all 44810
all 44811
imp 44812 95
imp 888 44813
imp 44814 95
imp 44815 95
all 44816
imp 44817 95
imp 730 44818
imp 881 44819
imp 238 44820
all 44821
all 44822
spec 930 8 4454
spec 44823 118 44824
spec 44801 20 44825
spec 44759 0 44826
mp 768 44827 4454
imp 31139 44714
imp 264 44829
spec 44830 0 4454
mp 264 44831 4454
imp 5161 114
imp 39320 44833
spec 130 118 38523
spec 44834 276 44835
mp 772 44836 4454
mp 33494 44837 4454
mp 31073 44832 44838
intro 44839
intro 44840
gen 44841
mp 779 44828 44842
= 2643 133
imp 44844 95
all 44845
imp 44846 95
imp 31236 114
imp 43576 44848
spec 130 466 38523
spec 44849 118 44850
* 274 551
s 44852
= 10 44853
imp 44854 95
all 44855
imp 44856 95
* 0 44853
+ 44858 8
= 603 44859
imp 44860 95
all 44861
imp 44862 95
imp 44863 95
imp 44857 44864
imp 44865 95
imp 44866 31240
imp 1035 33232
all 44868
= 11 1447
imp 44870 95
all 44871
imp 44872 95
imp 43937 44873
all 44874
all 44875
spec 935 466 4454
spec 44876 276 44877
spec 44869 20 44878
spec 44867 0 44879
mp 43371 44880 4454
mp 31139 44851 44881
mp 44847 44882 4454
mp 772 44843 44883
imp 43459 44746
imp 1915 44885
all 44886
all 44887
imp 44888 95
all 44889
imp 44890 95
spec 44889 0 4454
imp 3249 95
= 298 551
imp 44894 95
all 44895
imp 44896 95
= 466 44075
imp 44898 95
all 44899
imp 44900 95
imp 44901 95
imp 44074 44902
imp 44903 95
= 133 44075
imp 44905 95
all 44906
imp 44907 95
imp 44908 95
imp 44074 44909
imp 44910 95
imp 44904 44911
imp 44897 44912
= 276 43429
imp 44914 95
all 44915
imp 44916 95
imp 44917 95
imp 43427 44918
imp 44919 95
imp 44780 44920
imp 1369 44921
all 44922
spec 44923 8 4454
spec 44913 0 44924
mp 987 44925 4454
* 297 1447
s 44927
= 10 44928
imp 44929 95
all 44930
imp 44931 95
* 0 44928
+ 44933 8
= 2145 44934
imp 44935 95
all 44936
imp 44937 95
imp 44938 95
imp 44932 44939
imp 44940 95
imp 44941 44904
imp 44897 44942
imp 43483 44780
imp 1369 44944
all 44945
spec 44946 8 4454
spec 44943 0 44947
mp 987 44948 4454
mp 43436 44949 4454
mp 44480 44926 44950
intro 44951
spec 43578 276 43579
spec 22016 276 22017
mp 550 44954 4454
mp 33514 44953 44955
mp 44893 44956 4454
mp 987 44952 44957
mp 44383 4454 44958
intro 44959
* 9 603
s 44961
= 175 44962
imp 44963 95
all 44964
imp 44965 95
* 0 44962
+ 44967 20
= 133 44968
imp 44969 95
all 44970
imp 44971 95
imp 44972 95
imp 44966 44973
imp 44974 95
subst 1264 8 276 4454 13921
* 546 1026
s 44977
= 10 44978
imp 44979 95
all 44980
imp 44981 95
* 0 44978
+ 44983 8
= 1447 44984
imp 44985 95
all 44986
imp 44987 95
imp 44988 95
imp 44982 44989
imp 44990 95
* 1911 603
s 44992
= 10 44993
imp 44994 95
all 44995
imp 44996 95
* 0 44993
+ 44998 8
= 133 44999
imp 45000 95
all 45001
imp 45002 95
imp 45003 95
imp 44997 45004
imp 45005 95
= 275 44978
imp 45007 95
all 45008
imp 45009 95
+ 44983 133
= 1447 45011
imp 45012 95
all 45013
imp 45014 95
imp 45015 95
imp 45010 45016
imp 45017 95
* 1911 1447
s 45019
= 1495 45020
imp 45021 95
all 45022
imp 45023 95
* 0 45020
+ 45025 276
= 2145 45026
imp 45027 95
all 45028
imp 45029 95
imp 45030 95
imp 45024 45031
imp 45032 95
= 10 45020
imp 45034 95
all 45035
imp 45036 95
+ 45025 8
= 2145 45038
imp 45039 95
all 45040
imp 45041 95
imp 45042 95
imp 45037 45043
imp 45044 95
imp 45045 10965
imp 45033 45046
* 2091 2145
s 45048
= 175 45049
imp 45050 95
all 45051
imp 45052 95
* 0 45049
+ 45054 20
= 2067 45055
imp 45056 95
all 45057
imp 45058 95
imp 45059 95
imp 45053 45060
imp 45061 95
= 10 45049
imp 45063 95
all 45064
imp 45065 95
+ 45054 8
= 2067 45067
imp 45068 95
all 45069
imp 45070 95
imp 45071 95
imp 45066 45072
imp 45073 95
imp 45074 110
imp 45062 45075
all 45076
* 297 2067
s 45078
= 175 45079
imp 45080 95
all 45081
imp 45082 95
* 0 45079
+ 45084 20
= 2315 45085
imp 45086 95
all 45087
imp 45088 95
imp 45089 95
imp 45083 45090
imp 45091 95
= 10 45079
imp 45093 95
all 45094
imp 45095 95
+ 45084 8
= 2315 45097
imp 45098 95
all 45099
imp 45100 95
imp 45101 95
imp 45096 45102
imp 45103 95
imp 45104 110
imp 45092 45105
all 45106
all 45107
= 3052 418
imp 45109 95
all 45110
imp 45111 95
imp 45112 95
imp 416 45113
imp 45114 95
= 3052 430
imp 45116 95
all 45117
imp 45118 95
imp 45119 95
imp 429 45120
imp 45121 95
imp 45122 110
imp 45115 45123
all 45124
all 45125
all 45126
spec 443 1026 4454
spec 45127 603 45128
spec 45108 276 45129
spec 45077 118 45130
spec 45047 0 45131
mp 45018 45132 4454
mp 44991 45133 4454
subst 45006 118 0 45134 4454
intro 45135
* 9 1447
s 45137
= 175 45138
imp 45139 95
all 45140
imp 45141 95
* 0 45138
+ 45143 20
= 2145 45144
imp 45145 95
all 45146
imp 45147 95
imp 45148 95
imp 45142 45149
imp 45150 95
subst 2795 276 8 44976 24145
subst 45151 8 276 45152 4454
mp 44991 45136 45153
subst 44975 276 8 44976 45154
mp 44383 4454 45155
intro 45156
mp 44893 44960 45157
intro 45158
dne 45159
intro 45160
intro 45161
gen 45162
gen 45163
mp 44683 44892 45164
intro 45165
intro 45166
mp 44705 4454 4454
intro 45168
intro 45169
mp 44707 4454 45170
intro 45171
dne 45172
mp 44705 45167 45173
intro 45174
mp 44701 4454 4454
intro 45176
intro 45177
mp 44707 4454 45178
intro 45179
dne 45180
mp 44701 45175 45181
intro 45182
mp 44708 45183 4454
mp 44891 4454 45184
intro 45185
gen 45186
mp 44710 44884 45187
intro 45188
dne 45189
mp 44686 4454 45190
intro 45191
gen 45192
mp 44662 44679 45193
intro 45194
dne 45195
mp 44660 4454 45196
intro 45197
gen 45198
mp 44601 39165 45199
intro 45200
dne 45201
intro 45202
= 28 174
imp 45204 95
all 45205
imp 45206 95
imp 192 114
imp 45207 45208
spec 130 199 38523
spec 45209 20 45210
spec 108 0 4454
mp 108 45211 45212
mp 225 45213 4454
mp 730 45203 45214
intro 45215
intro 45216
gen 45217
mp 44625 44649 45218
mp 44604 44612 45219
intro 45220
intro 45221
intro 45222
gen 45223
gen 45224
gen 45225
gen 45226
mp 969 44595 45227
intro 45228
mp 393 4454 4454
intro 45230
intro 45231
mp 395 4454 45232
intro 45233
dne 45234
+ 8 388
= 45236 133
spec 39318 388 4454
* 8 412
+ 20 45239
= 45240 0
subst 2800 133 389 4454 33548
spec 15084 388 15085
subst 45241 389 133 45242 45243
mp 45237 45238 45244
intro 45245
mp 39320 4454 45246
intro 45247
gen 45248
mp 392 45235 45249
intro 45250
dne 45251
intro 45252
gen 45253
gen 45254
gen 45255
gen 45256
mp 936 45229 45257
intro 45258
* 9 276
s 45260
* 45261 0
* 44688 20
s 45263
= 45262 45264
imp 45265 95
all 45266
imp 45267 95
imp 242 45268
all 45269
imp 45270 95
all 45271
imp 210 776
imp 264 45273
all 45274
* 9 466
s 45276
* 45277 0
* 43358 20
s 45279
= 45278 45280
imp 45281 95
all 45282
imp 45283 95
imp 225 45284
all 45285
imp 45286 95
all 45287
imp 45288 95
imp 45275 45289
imp 768 45290
spec 840 20 4454
spec 45291 8 45292
mp 238 45293 4454
mp 881 45294 4454
= 298 44688
imp 45296 95
all 45297
imp 45298 95
+ 44693 118
= 8 45300
imp 45301 95
all 45302
imp 45303 95
imp 45304 95
imp 45299 45305
imp 45306 95
imp 1002 44383
imp 987 45308
all 45309
all 45310
imp 45311 95
imp 45307 45312
imp 45313 95
imp 45314 95
all 45315
imp 45316 95
* 412 8
s 45318
* 411 276
+ 45320 20
* 45319 45321
+ 276 45322
= 45323 418
imp 45324 95
all 45325
imp 45326 95
imp 45327 95
imp 416 45328
imp 45329 95
* 44719 118
s 45331
* 44718 551
+ 45333 133
* 45332 45334
+ 551 45335
= 45336 900
imp 45337 95
all 45338
imp 45339 95
imp 45340 95
imp 898 45341
imp 45342 95
imp 907 45343
imp 892 45344
all 45345
all 45346
imp 45347 95
imp 45330 45348
imp 45349 95
s 397
* 382 133
+ 45352 8
* 45351 45353
+ 133 45354
spec 45315 45355 4454
= 28 411
imp 45357 95
all 45358
imp 45359 95
imp 127 22015
spec 181 8 4454
spec 45361 382 45362
= 134 411
imp 45364 95
all 45365
imp 45366 95
= 28 133
imp 45368 95
all 45369
imp 45370 95
imp 5161 127
imp 33447 45372
spec 39667 118 39668
spec 45373 382 45374
mp 45371 45375 4454
= 26734 411
imp 45377 95
all 45378
imp 45379 95
= 134 5229
imp 45381 95
all 45382
imp 45383 95
= 1439 5279
imp 45385 95
all 45386
imp 45387 95
= 26809 8
imp 45389 95
all 45390
imp 45391 95
imp 45392 5161
imp 45388 45393
= 2648 20
imp 45395 95
all 45396
imp 45397 95
imp 114 5121
imp 45398 45399
all 45400
spec 131 118 4454
spec 45401 5226 45402
spec 45394 382 45403
= 118 5226
imp 10965 5161
spec 116 118 4454
spec 45406 5226 45407
refl 5226
law 45409
subst 5277 5226 118 11243 45410
mp 45405 45408 45411
mp 45384 45404 45412
= 234 274
imp 45414 95
all 45415
imp 45416 95
= 26809 282
imp 45418 95
all 45419
imp 45420 95
imp 5161 45421
imp 45417 45422
= 234 277
imp 45424 95
all 45425
imp 45426 95
= 25553 623
imp 45428 95
all 45429
imp 45430 95
imp 114 45431
imp 45427 45432
all 45433
= 25553 154
imp 45435 95
all 45436
imp 45437 95
imp 114 45438
imp 238 45439
all 45440
all 45441
spec 163 57 4454
spec 45442 174 45443
spec 45434 118 45444
spec 45423 118 45445
spec 521 20 4454
mp 38080 45446 45447
mp 31644 45448 31677
mp 45380 45413 45449
mp 45367 45376 45450
mp 45360 45363 45451
mp 416 4454 45452
* 0 45353
+ 45454 133
* 45455 383
+ 45456 8
= 45355 45457
spec 45325 45455 4454
s 855
* 45460 45321
+ 276 45461
* 0 45321
+ 45463 276
* 45464 412
+ 45465 20
= 45462 45466
* 44688 0
s 45468
* 44687 466
+ 45470 8
* 45469 45471
+ 466 45472
* 0 45471
+ 45474 466
* 45475 44688
+ 45476 8
= 45473 45477
all 45478
* 44719 0
s 45480
* 44718 20
+ 45482 8
* 45481 45483
+ 20 45484
* 0 45483
+ 45486 20
* 45487 44719
+ 45488 8
= 45485 45489
all 45490
all 45491
spec 853 382 4454
spec 45492 133 45493
spec 45479 8 45494
spec 45467 0 45495
mp 45458 45459 45496
intro 45497
mp 45327 45453 45498
intro 45499
mp 45330 4454 45500
* 894 0
= 45502 45335
imp 45503 95
all 45504
imp 45505 95
* 43912 0
= 45507 8
imp 45508 95
all 45509
imp 45510 95
+ 603 8
= 45512 43949
imp 45513 95
all 45514
imp 45515 95
imp 45516 95
imp 43948 45517
imp 45518 95
imp 45511 45519
imp 43956 45520
+ 45470 118
* 45264 45522
= 175 43958
imp 45524 95
all 45525
imp 45526 95
+ 43963 20
= 1026 45528
imp 45529 95
all 45530
imp 45531 95
imp 45532 95
imp 45527 45533
imp 45534 95
* 43958 0
= 45536 8
imp 45537 95
all 45538
imp 45539 95
+ 1026 8
= 45541 45528
imp 45542 95
all 45543
imp 45544 95
imp 45545 95
imp 45527 45546
imp 45547 95
imp 45540 45548
imp 45535 45549
all 45550
= 175 44488
imp 45552 95
all 45553
imp 45554 95
+ 44493 20
= 1447 45556
imp 45557 95
all 45558
imp 45559 95
imp 45560 95
imp 45555 45561
imp 45562 95
* 44488 0
= 45564 8
imp 45565 95
all 45566
imp 45567 95
+ 1447 8
= 45569 45556
imp 45570 95
all 45571
imp 45572 95
imp 45573 95
imp 45555 45574
imp 45575 95
imp 45568 45576
imp 45563 45577
all 45578
all 45579
= 2145 418
imp 45581 95
all 45582
imp 45583 95
imp 45584 95
imp 416 45585
imp 45586 95
+ 2145 8
= 45588 418
imp 45589 95
all 45590
imp 45591 95
imp 45592 95
imp 416 45593
imp 45594 95
imp 859 45595
imp 45587 45596
all 45597
all 45598
all 45599
spec 873 466 4454
spec 45600 276 45601
spec 45580 8 45602
spec 45551 0 45603
spec 45521 45523 45604
mp 907 45605 4454
= 45502 45332
imp 45607 95
all 45608
imp 45609 95
* 546 551
s 45611
* 45612 133
s 45613
= 45507 45614
imp 45615 95
all 45616
imp 45617 95
* 45614 8
= 45507 45619
imp 45620 95
all 45621
imp 45622 95
imp 45618 45623
= 45536 20
imp 45625 95
all 45626
imp 45627 95
= 45536 75
imp 45629 95
all 45630
imp 45631 95
imp 45628 45632
all 45633
spec 715 45261 4454
spec 45634 45264 45635
spec 45624 45522 45636
* 9 551
s 45638
* 45639 0
= 45640 45614
imp 45641 95
all 45642
imp 45643 95
imp 8885 45644
spec 45645 8 4454
mp 892 45646 4454
mp 45610 45637 45647
mp 45506 45606 45648
intro 45649
intro 45650
gen 45651
gen 45652
mp 45347 45501 45653
intro 45654
mp 45350 45356 45655
intro 45656
mp 45317 4454 45657
intro 45658
gen 45659
mp 45272 45295 45660
intro 45661
dne 45662
intro 45663
intro 45664
intro 45665
gen 45666
gen 45667
gen 45668
gen 45669
mp 931 45259 45670
intro 45671
mp 416 4454 4454
intro 45673
intro 45674
mp 424 4454 45675
intro 45676
dne 45677
mp 416 4454 45678
mp 422 4454 4454
intro 45680
intro 45681
mp 424 4454 45682
intro 45683
dne 45684
+ 466 20
= 45686 45300
imp 45687 95
all 45688
imp 45689 95
= 45468 20
imp 45691 95
all 45692
+ 551 118
+ 44724 133
= 45694 45695
imp 45696 95
all 45697
imp 45698 95
* 11 44688
+ 45700 118
= 45686 45701
spec 45697 11 4454
* 21 44719
+ 45704 133
= 13998 45705
* 8 44688
+ 45707 118
subst 2790 466 45708 4454 30579
* 20 44719
+ 45710 133
+ 45711 0
= 45712 45705
* 44719 8
= 0 45714
refl 45468
law 45716
subst 45715 45468 20 4454 45717
subst 1245 20 45468 45718 30741
+ 45711 45714
= 45720 0
* 8 36608
+ 1189 118
+ 45722 45723
+ 8 45724
+ 36297 45725
+ 37083 45726
+ 0 45727
= 0 45705
= 45705 0
+ 45722 1189
+ 8 45731
+ 36297 45732
+ 37083 45733
+ 0 45734
+ 45735 118
* 20 36615
* 20 466
+ 45737 45738
+ 20 45739
+ 467 45740
+ 37087 45741
+ 8 45742
+ 45743 133
= 45744 0
+ 45734 118
+ 0 45746
+ 45742 133
+ 8 45748
= 45749 11
= 45748 0
+ 45733 118
+ 37083 45752
+ 45741 133
+ 37087 45754
= 45755 37089
= 45754 0
+ 45732 118
+ 36297 45758
+ 45740 133
+ 467 45760
= 45761 23222
= 45760 0
+ 45731 118
+ 8 45764
+ 45739 133
+ 20 45766
= 45767 28
+ 45739 0
+ 45738 0
+ 45737 45770
= 45769 45771
* 118 36740
+ 45773 8
+ 45774 0
+ 45773 11
= 45775 45776
all 45777
spec 26 45722 4454
spec 45778 1189 45779
spec 45772 118 45780
refl 45765
law 45782
subst 45768 45764 45724 45781 45783
+ 45740 0
+ 20 45769
= 45785 45786
spec 15094 45731 15095
spec 45787 118 45788
subst 45763 45765 45725 45784 45789
refl 45759
law 45791
subst 45762 45758 45725 45790 45792
+ 45741 0
+ 467 45785
= 45794 45795
spec 36361 45732 36362
spec 45796 118 45797
subst 45757 45759 45726 45793 45798
refl 45753
law 45800
subst 45756 45752 45726 45799 45801
+ 45742 0
+ 37087 45794
= 45803 45804
* 20 36740
+ 45806 8
+ 45807 0
+ 45806 11
= 45808 45809
all 45810
spec 26 37083 4454
spec 45811 45733 45812
spec 45805 118 45813
subst 45751 45753 45727 45802 45814
refl 45747
law 45816
subst 45750 45746 45727 45815 45817
+ 45743 0
+ 8 45803
= 45819 45820
spec 25 45734 24476
spec 45821 118 45822
subst 45745 45747 45728 45818 45823
= 45705 24484
= 45704 0
+ 36608 276
+ 57 45827
* 16 45828
+ 36615 466
+ 57 45830
* 37251 45831
= 45832 0
+ 37083 36297
+ 0 45834
+ 45835 45732
+ 37087 467
+ 8 45837
+ 45838 45740
= 45839 0
+ 45834 45732
+ 0 45841
+ 45837 45740
+ 8 45843
= 45844 11
+ 45837 0
+ 37087 23222
= 45846 45847
spec 45811 36297 45812
spec 45848 45732 45849
refl 45842
law 45851
subst 45845 45841 45734 45850 45852
+ 45838 0
+ 8 45846
= 45854 45855
spec 25 45834 24476
spec 45856 45732 45857
subst 45840 45842 45735 45853 45858
* 0 45828
* 8 45828
+ 45860 45861
* 8 45831
* 20 45831
+ 45863 45864
= 45865 0
+ 45835 45861
+ 45838 45864
= 45868 45854
= 45864 0
* 8 57
* 8 45827
+ 45871 45872
* 20 45830
+ 23979 45874
= 45875 0
+ 8 45872
+ 20 45874
= 45878 28
+ 36615 0
* 20 45880
+ 45737 76
= 45881 45882
* 118 11
+ 154 704
= 45884 45885
all 45886
spec 80 8 4454
spec 45887 36608 45888
spec 45883 276 45889
refl 45877
law 45891
subst 45879 45872 45731 45890 45892
+ 0 45874
= 45875 45894
refl 45873
law 45896
subst 45895 45871 8 42548 45897
subst 45876 45877 45732 45893 45898
* 20 234
+ 23979 76
= 45900 45901
spec 45887 57 45888
spec 45902 45827 45903
subst 45870 45873 45732 45899 45904
refl 45867
law 45906
subst 45869 45861 45732 45905 45907
+ 0 45864
= 45865 45909
= 45863 0
* 0 45827
+ 58 45912
* 8 45830
+ 45871 45914
= 45915 0
+ 0 45912
+ 8 45914
= 45918 11
* 8 45880
+ 37087 65
= 45920 45921
spec 80 0 4454
spec 79 36608 45923
spec 45922 276 45924
refl 45917
law 45926
subst 45919 45912 45834 45925 45927
+ 0 45914
= 45915 45929
spec 59 0 4454
refl 45913
law 45932
subst 45930 58 0 45931 45933
subst 45916 45917 45835 45928 45934
* 8 234
+ 45871 65
= 45936 45937
spec 79 57 45923
spec 45938 45827 45939
subst 45911 45913 45835 45935 45940
refl 45862
law 45942
subst 45910 45860 45835 45941 45943
subst 45866 45867 45836 45908 45944
* 37251 0
+ 65 76
= 45946 45947
spec 86 0 4454
spec 85 8 45949
spec 45948 45828 45950
subst 45833 45862 45836 45945 45951
subst 45833 45836 45735 45859 45952
* 16 44688
* 37251 44719
= 45955 45946
= 44719 0
+ 45827 57
+ 45830 57
= 45959 0
+ 36608 9859
+ 36615 234
+ 57 45880
= 45962 45963
+ 36740 11
+ 36740 0
+ 8 45966
= 45965 45967
all 45968
spec 37 36608 4454
spec 45969 57 45970
spec 45964 276 45971
+ 36608 14844
+ 36615 14874
= 45974 45880
spec 36502 57 36503
refl 45973
law 45977
subst 45975 14844 9859 45976 45978
+ 45830 0
+ 36615 2648
= 45980 45981
+ 36740 8
+ 45983 0
= 45984 45965
all 45985
spec 26 36608 4454
spec 45986 276 45987
spec 45982 57 45988
subst 45960 45973 45961 45979 45989
subst 45960 45961 45828 45972 45990
s 45827
= 0 45959
+ 45827 1
s 45994
+ 45830 1
s 45996
= 45997 199
add0 45827
law 45999
refl 45995
law 46001
subst 45998 45994 45827 46000 46002
addS 45827 1
law 46004
subst 45960 45995 45992 46003 46005
refl 45958
law 46007
subst 45993 45958 45992 46006 46008
= 44719 199
= 44718 0
* 10966 276
* 9859 466
= 46013 0
+ 276 36608
spec 36502 36608 36503
+ 5279 36608
+ 5361 36615
+ 0 36615
= 46018 46019
refl 46017
law 46021
subst 46020 5279 276 32298 46022
* 9859 0
+ 61 1999
= 46024 46025
spec 14061 133 14062
spec 46026 276 46027
subst 46014 46017 46015 46023 46028
subst 46014 46015 45827 46016 46029
= 44718 36335
= 277 0
= 14844 0
= 42473 199
refl 24491
law 46035
subst 46034 24490 133 32332 46036
addS 133 1
law 46038
subst 46033 24491 274 46037 46039
refl 14815
law 46041
subst 14886 14815 274 46040 46042
subst 46032 14815 10966 42826 46043
refl 44687
law 46045
subst 46031 274 10966 46044 46046
subst 46011 46012 45827 46030 46047
refl 44688
law 46049
subst 46010 44687 45827 46048 46050
subst 45957 45992 45958 46009 46051
subst 45957 45958 45828 45991 46052
refl 45954
law 46054
subst 45956 44688 45828 46053 46055
= 45704 44724
spec 15084 0 15085
refl 45700
law 46059
subst 46057 11 16 46058 46060
subst 45826 45954 45829 46056 46061
subst 45826 45829 45735 45953 46062
refl 45701
law 46064
subst 45825 45700 45735 46063 46065
subst 45730 45736 45728 45824 46066
subst 45729 45701 45728 46067 46065
+ 45725 45835
+ 45738 133
+ 45737 46070
+ 20 46071
+ 46072 45838
= 46073 0
+ 36297 45724
+ 37083 46075
+ 0 46076
+ 8 46077
+ 467 46071
+ 37087 46079
+ 8 46080
+ 20 46081
= 46082 0
+ 8 46076
+ 0 46084
+ 20 46080
+ 8 46086
= 46087 11
= 46086 0
+ 8 46075
+ 37083 46090
+ 20 46079
+ 37087 46092
= 46093 37089
+ 20 23222
= 46095 36356
spec 15062 36297 15063
spec 46096 45724 46097
refl 46091
law 46099
subst 46094 46090 45726 46098 46100
+ 20 37089
+ 37087 28
= 46102 46103
spec 15062 37083 15063
spec 46104 46075 46105
subst 46089 46091 45727 46101 46106
refl 46085
law 46108
subst 46088 46084 45727 46107 46109
spec 15062 0 15063
spec 35 46076 46111
subst 46083 46085 45728 46110 46112
+ 45724 45835
+ 8 46114
+ 46071 45838
+ 20 46116
= 46117 28
= 46116 0
+ 36297 45723
+ 37083 46120
+ 0 46121
+ 45722 46122
+ 467 46070
+ 37087 46124
+ 8 46125
+ 45737 46126
= 46127 0
+ 45722 46121
+ 0 46129
+ 45737 46125
+ 8 46131
= 46132 11
= 46131 0
+ 45722 46120
+ 37083 46135
+ 45737 46124
+ 37087 46137
= 46138 37089
+ 45737 23222
+ 45737 0
+ 467 46141
= 46140 46142
+ 45773 0
+ 8 46144
= 45776 46145
all 46146
spec 37 45722 4454
spec 46147 36297 46148
spec 46143 45723 46149
refl 46136
law 46151
subst 46139 46135 46075 46150 46152
+ 45737 37089
+ 37087 46141
= 46154 46155
spec 46147 37083 46148
spec 46156 46120 46157
subst 46134 46136 46076 46153 46158
refl 46130
law 46160
subst 46133 46129 46076 46159 46161
+ 45737 11
+ 8 46141
= 46163 46164
spec 46147 0 46148
spec 46165 46121 46166
subst 46128 46130 46077 46162 46167
+ 45723 45835
+ 45722 46169
+ 46070 45838
+ 45737 46171
= 46172 46141
= 46171 0
+ 37083 36972
+ 0 46175
+ 1189 46176
+ 37087 36975
+ 8 46178
+ 45738 46179
= 46180 0
+ 1189 46175
+ 0 46182
+ 45738 46178
+ 8 46184
= 46185 11
= 46184 0
+ 1189 36972
+ 37083 46188
+ 45738 36975
+ 37087 46190
= 46191 37089
+ 45738 23222
+ 467 45770
= 46193 46194
+ 4505 11
+ 4505 0
+ 8 46197
= 46196 46198
all 46199
spec 37 1189 4454
spec 46200 36297 46201
spec 46195 118 46202
refl 46189
law 46204
subst 46192 46188 46120 46203 46205
+ 45738 37089
+ 37087 45770
= 46207 46208
spec 46200 37083 46201
spec 46209 36972 46210
subst 46187 46189 46121 46206 46211
refl 46183
law 46213
subst 46186 46182 46121 46212 46214
+ 45738 11
+ 8 45770
= 46216 46217
spec 46200 0 46201
spec 46218 46175 46219
subst 46181 46183 46122 46215 46220
+ 118 45835
+ 1189 46222
+ 133 45838
+ 45738 46224
= 46225 45770
= 46224 0
+ 118 45834
+ 0 46228
+ 133 45837
+ 8 46230
= 46231 11
= 46230 0
+ 118 36297
+ 37083 46234
+ 133 467
+ 37087 46236
= 46237 37089
spec 24485 36297 24486
refl 46235
law 46240
subst 46238 46234 36972 46239 46241
+ 133 37089
+ 37087 134
= 46243 46244
+ 276 11
+ 8 1439
= 46246 46247
all 46248
spec 37 118 4454
spec 46249 37083 46250
spec 46245 36297 46251
subst 46233 46235 46175 46242 46252
refl 46229
law 46254
subst 46232 46228 46175 46253 46255
spec 46249 0 46250
spec 13990 45834 46257
subst 46227 46229 46176 46256 46258
refl 46223
law 46260
subst 46226 46222 46176 46259 46261
+ 46070 0
+ 45738 134
= 46263 46264
+ 4505 8
+ 46266 0
= 46267 46196
all 46268
spec 26 1189 4454
spec 46269 118 46270
spec 46265 45835 46271
subst 46174 46223 46177 46262 46272
subst 46174 46177 46122 46221 46273
refl 46170
law 46275
subst 46173 46169 46122 46274 46276
+ 46071 0
+ 45737 46263
= 46278 46279
spec 45778 45723 45779
spec 46280 45835 46281
subst 46119 46170 46123 46277 46282
subst 46119 46123 46077 46168 46283
refl 46115
law 46285
subst 46118 46114 46077 46284 46286
+ 46072 0
+ 20 46278
= 46288 46289
spec 15094 45724 15095
spec 46290 45835 46291
subst 46074 46115 46078 46287 46292
subst 46074 46078 45728 46113 46293
+ 45725 45468
+ 46072 45714
= 46296 46288
= 45714 0
* 45828 0
* 45831 8
= 46300 0
* 45827 0
+ 61 46302
* 45830 8
+ 447 46304
= 46305 0
+ 0 46302
+ 8 46304
= 46308 11
= 46304 0
+ 37098 1999
+ 37099 35928
= 46312 0
+ 37083 1999
+ 37087 35928
= 46315 37089
refl 46314
law 46317
subst 46316 1999 36297 36338 46318
= 46312 36514
refl 46311
law 46321
subst 46320 37098 37083 37135 46322
subst 46313 46314 45834 46319 46323
* 45830 0
+ 36798 1997
= 46325 46326
* 45983 0
* 36740 0
+ 46329 65
= 46328 46330
all 46331
spec 86 36608 4454
spec 46332 276 46333
spec 46327 0 46334
subst 46310 46311 45834 46324 46335
refl 46307
law 46337
subst 46309 46302 45834 46336 46338
+ 0 46304
= 46305 46340
refl 46303
law 46342
subst 46341 61 0 10760 46343
subst 46306 46307 45835 46339 46344
* 45831 0
+ 61 46325
= 46346 46347
spec 14061 45827 14062
spec 46348 0 46349
subst 46301 46303 45835 46345 46350
= 45714 70
subst 46352 44688 45828 46053 45717
subst 46298 46299 45835 46351 46353
refl 46295
law 46355
subst 46297 45468 45835 46354 46356
+ 0 45714
= 45720 46358
= 45711 0
= 45711 24484
= 45710 0
= 45710 76
refl 45707
law 46364
subst 46363 44688 45828 46053 46365
subst 46362 45861 45732 45905 46366
refl 45708
law 46368
subst 46361 45707 45732 46367 46369
subst 46360 45758 45725 45790 46370
+ 45708 45468
refl 46372
law 46373
subst 46359 45708 45725 46371 46374
subst 45721 46295 46069 46357 46375
subst 45721 46069 45728 46294 46376
subst 45721 45728 45701 46068 46377
subst 45713 45468 20 45719 46378
subst 45706 45708 466 45709 46379
mp 45702 45703 46380
intro 46381
mp 45699 4454 46382
intro 46383
gen 46384
mp 45693 4454 46385
intro 46386
dne 46387
mp 45690 4454 46388
intro 46389
gen 46390
mp 421 45685 46391
intro 46392
dne 46393
mp 864 45679 46394
intro 46395
intro 46396
intro 46397
gen 46398
gen 46399
gen 46400
gen 46401
gen 46402
mp 874 45672 46403
intro 46404
* 970 304
+ 118 46406
= 46407 0
* 0 1659
* 0 24946
* 118 118
* 20 46411
* 0 46412
+ 20 24946
+ 8 46414
+ 46413 46415
+ 46410 46416
+ 46409 46417
+ 70 46418
* 8 304
+ 46420 118
* 46421 274
+ 46422 20
= 0 46423
= 46423 0
+ 46413 46414
+ 46410 46426
+ 46409 46427
+ 70 46428
+ 46429 8
* 8 36641
* 8 24967
* 133 133
* 118 46433
* 8 46434
+ 118 24967
+ 46435 46436
+ 46432 46437
+ 46431 46438
+ 1817 46439
+ 46440 20
= 46441 0
+ 46428 8
+ 70 46443
+ 46439 20
+ 1817 46445
= 46446 25073
= 46445 0
+ 46427 8
+ 46409 46449
+ 46438 20
+ 46431 46451
+ 46431 0
= 46452 46453
= 46451 0
+ 46426 8
+ 46410 46456
+ 46437 20
+ 46432 46458
+ 46432 0
= 46459 46460
= 46458 0
+ 46414 8
+ 46413 46463
+ 46436 20
+ 46435 46465
+ 46435 0
= 46466 46467
= 46465 0
+ 20 24998
+ 118 28
+ 20 119
= 46471 46472
spec 13991 8 13992
spec 46473 24946 46474
+ 24946 8
+ 20 46476
+ 24967 20
+ 118 46478
= 46479 119
+ 0 24967
= 25012 46481
spec 18 24946 4454
spec 46482 8 46483
refl 46477
law 46485
subst 46480 46476 24998 46484 46486
+ 46436 0
+ 118 25012
= 46488 46489
spec 14010 24946 14011
spec 46490 8 46491
subst 46469 46477 46470 46487 46492
subst 46469 46470 46415 46475 46493
refl 46464
law 46495
subst 46468 46463 46415 46494 46496
+ 46437 0
+ 46435 46488
= 46498 46499
* 276 276
* 133 46501
* 20 46502
+ 46503 8
+ 46504 0
+ 46503 11
= 46505 46506
all 46507
spec 26 46413 4454
spec 46508 46414 46509
spec 46500 8 46510
subst 46462 46464 46416 46497 46511
refl 46457
law 46513
subst 46461 46456 46416 46512 46514
+ 46438 0
+ 46432 46498
= 46516 46517
+ 36620 0
+ 36609 11
= 46519 46520
all 46521
spec 26 46410 4454
spec 46522 46426 46523
spec 46518 8 46524
subst 46455 46457 46417 46515 46525
refl 46450
law 46527
subst 46454 46449 46417 46526 46528
+ 46439 0
+ 46431 46516
= 46530 46531
* 20 1076
+ 46533 8
+ 46534 0
+ 46533 11
= 46535 46536
all 46537
spec 26 46409 4454
spec 46538 46427 46539
spec 46532 8 46540
subst 46448 46450 46418 46529 46541
refl 46444
law 46543
subst 46447 46443 46418 46542 46544
+ 46440 0
+ 1817 46530
= 46546 46547
+ 46476 0
= 46549 25009
all 46550
spec 26 70 4454
spec 46551 46428 46552
spec 46548 8 46553
subst 46442 46444 46419 46545 46554
= 46423 45
= 46422 0
+ 46410 20
+ 70 46558
* 46559 10015
+ 46432 118
+ 1817 46561
* 46562 10966
= 46563 0
+ 70 46409
+ 46565 46427
+ 1817 46431
+ 46567 0
+ 1817 46453
= 46568 46569
spec 46551 46409 46552
spec 46570 46427 46571
* 70 10015
* 46558 10015
+ 46573 46574
* 1817 10966
* 46561 10966
+ 46576 46577
= 46578 0
+ 46565 46574
+ 46567 46577
= 46581 46568
= 46577 0
+ 46410 46413
+ 46584 46414
+ 46432 46435
+ 46586 0
+ 46432 46467
= 46587 46588
spec 46522 46413 46523
spec 46589 46414 46590
* 46410 10015
* 20 10015
+ 46592 46593
* 46432 10966
* 118 10966
+ 46595 46596
= 46597 0
+ 46584 46593
+ 46586 46596
= 46600 46587
= 46596 0
+ 23979 24946
+ 23981 24967
= 46604 46481
refl 46603
law 46606
subst 46605 23979 20 23987 46607
spec 23999 118 24005
subst 46602 46603 46414 46608 46609
refl 46599
law 46611
subst 46601 46593 46414 46610 46612
+ 0 46596
= 46597 46614
= 46595 0
* 46410 57
* 46410 118
+ 46617 46618
* 46432 57
* 46432 133
+ 46620 46621
= 46622 0
+ 46410 46618
+ 46432 46621
= 46625 46460
= 46621 0
* 24946 118
* 0 46628
* 24967 133
* 8 46630
= 46631 65
* 24967 0
* 118 1981
= 46633 46634
spec 36671 118 36672
spec 46635 118 46636
refl 46629
law 46638
subst 46632 46628 46412 46637 46639
* 46432 0
* 8 46633
= 46641 46642
spec 91 24946 37108
spec 46643 118 46644
subst 46627 46629 46413 46640 46645
refl 46624
law 46647
subst 46626 46618 46413 46646 46648
+ 0 46621
= 46622 46650
spec 59 46410 4454
refl 46619
law 46653
subst 46651 46617 46410 46652 46654
subst 46623 46624 46584 46649 46655
* 46432 234
+ 46620 46641
= 46657 46658
* 36609 11
* 36609 8
* 36609 0
+ 46661 46662
= 46660 46663
all 46664
spec 80 46410 4454
spec 46665 57 46666
spec 46659 118 46667
subst 46616 46619 46584 46656 46668
refl 46594
law 46670
subst 46615 46592 46584 46669 46671
subst 46598 46599 46585 46613 46672
* 46561 0
+ 46641 704
= 46674 46675
* 36620 0
+ 46662 65
= 46677 46678
all 46679
spec 86 46410 4454
spec 46680 20 46681
spec 46676 10015 46682
subst 46583 46594 46585 46673 46683
subst 46583 46585 46427 46591 46684
refl 46580
law 46686
subst 46582 46574 46427 46685 46687
+ 0 46577
= 46578 46689
= 46576 0
* 70 57
* 70 118
+ 46692 46693
* 1817 57
* 1817 133
+ 46695 46696
= 46697 0
+ 70 46693
+ 1817 46696
= 46700 25073
* 1817 0
* 8 76
= 46702 46703
spec 91 8 37108
spec 46704 118 46705
refl 46699
law 46707
subst 46701 46693 46409 46706 46708
+ 0 46696
= 46697 46710
spec 59 70 4454
refl 46694
law 46713
subst 46711 46692 70 46712 46714
subst 46698 46699 46565 46709 46715
* 1817 234
+ 46695 46702
= 46717 46718
* 24946 11
* 24946 8
* 24946 0
+ 46721 46722
= 46720 46723
all 46724
spec 80 70 4454
spec 46725 57 46726
spec 46719 118 46727
subst 46691 46694 46565 46716 46728
refl 46575
law 46730
subst 46690 46573 46565 46729 46731
subst 46579 46580 46566 46688 46732
* 46562 0
+ 46702 46674
= 46734 46735
* 46476 0
+ 46722 65
= 46737 46738
all 46739
spec 86 70 4454
spec 46740 46558 46741
spec 46736 10015 46742
subst 46564 46575 46566 46733 46743
subst 46564 46566 46429 46572 46744
* 46559 297
* 46562 274
= 46747 46734
refl 46746
law 46749
subst 46748 297 10015 24502 46750
* 0 274
= 46422 46752
= 46421 0
+ 70 46410
+ 46755 20
+ 1817 46432
+ 46757 0
+ 1817 46460
= 46758 46759
spec 46551 46410 46552
spec 46760 20 46761
= 46421 13998
= 46420 0
* 0 24998
* 8 28
+ 1817 65
= 46766 46767
spec 79 8 45923
spec 46768 24946 46769
= 46420 65
= 304 0
= 304 45
spec 11282 20 11283
refl 843
law 46775
subst 46773 243 24946 46774 46776
subst 46772 46476 24998 46484 46777
refl 846
law 46779
subst 46771 843 24998 46778 46780
subst 46764 46765 46755 46770 46781
refl 847
law 46783
subst 46763 846 46755 46782 46784
subst 46754 46756 46559 46762 46785
refl 848
law 46787
subst 46753 847 46559 46786 46788
subst 46557 46746 46560 46751 46789
subst 46557 46560 46429 46745 46790
refl 849
law 46792
subst 46556 848 46429 46791 46793
subst 46425 46430 46419 46555 46794
subst 46424 849 46419 46795 46793
+ 46413 24998
+ 46410 46797
+ 46409 46798
+ 70 46799
+ 20 46800
+ 20 24967
+ 46435 46802
+ 46432 46803
+ 46431 46804
+ 1817 46805
+ 118 46806
= 46807 0
+ 20 46799
+ 70 46809
+ 118 46805
+ 1817 46811
= 46812 25073
= 46811 0
+ 20 46798
+ 46409 46815
+ 118 46804
+ 46431 46817
= 46818 46453
= 46817 0
+ 20 46797
+ 46410 46821
+ 118 46803
+ 46432 46823
= 46824 46460
= 46823 0
+ 46413 46470
+ 118 46802
+ 46435 46828
= 46829 46467
refl 46827
law 46831
subst 46830 46470 46415 46475 46832
+ 118 46467
+ 46435 119
= 46834 46835
spec 13991 46413 13992
spec 46836 24998 46837
subst 46826 46827 46416 46833 46838
refl 46822
law 46840
subst 46825 46821 46416 46839 46841
+ 118 46460
+ 46432 119
= 46843 46844
spec 13991 46410 13992
spec 46845 46797 46846
subst 46820 46822 46417 46842 46847
refl 46816
law 46849
subst 46819 46815 46417 46848 46850
+ 118 46453
+ 46431 119
= 46852 46853
spec 13991 46409 13992
spec 46854 46798 46855
subst 46814 46816 46418 46851 46856
refl 46810
law 46858
subst 46813 46809 46418 46857 46859
+ 118 25073
+ 1817 119
= 46861 46862
spec 13991 70 13992
spec 46863 46799 46864
subst 46808 46810 46419 46860 46865
= 46407 119
= 46406 0
+ 0 650
+ 57 46869
* 46870 24998
+ 8 1330
+ 57 46872
* 46873 46802
= 46874 0
+ 46409 46584
+ 70 46876
+ 24998 46877
+ 46431 46586
+ 1817 46879
+ 46802 46880
= 46881 0
+ 46413 24946
+ 46410 46883
+ 46409 46884
+ 70 46885
+ 8 46886
+ 46435 24967
+ 46432 46888
+ 46431 46889
+ 1817 46890
+ 20 46891
= 46892 0
+ 8 46885
+ 70 46894
+ 20 46890
+ 1817 46896
= 46897 25073
= 46896 0
+ 8 46884
+ 46409 46900
+ 20 46889
+ 46431 46902
= 46903 46453
= 46902 0
+ 8 46883
+ 46410 46906
+ 20 46888
+ 46432 46908
= 46909 46460
+ 20 46467
+ 46435 28
= 46911 46912
spec 15062 46413 15063
spec 46913 24946 46914
refl 46907
law 46916
subst 46910 46906 46797 46915 46917
+ 20 46460
+ 46432 28
= 46919 46920
spec 15062 46410 15063
spec 46921 46883 46922
subst 46905 46907 46798 46918 46923
refl 46901
law 46925
subst 46904 46900 46798 46924 46926
+ 20 46453
+ 46431 28
= 46928 46929
spec 15062 46409 15063
spec 46930 46884 46931
subst 46899 46901 46799 46927 46932
refl 46895
law 46934
subst 46898 46894 46799 46933 46935
+ 20 25073
+ 1817 28
= 46937 46938
spec 15062 70 15063
spec 46939 46885 46940
subst 46893 46895 46800 46936 46941
+ 24946 46877
+ 8 46943
+ 24967 46880
+ 20 46945
= 46946 28
= 46945 0
+ 24946 46876
+ 70 46949
+ 24967 46879
+ 1817 46951
= 46952 25073
= 46951 0
+ 24946 46584
+ 46409 46955
+ 24967 46586
+ 46431 46957
= 46958 46453
= 46957 0
+ 24946 46413
+ 46410 46961
+ 24967 46435
+ 46432 46963
= 46964 46460
spec 46482 46413 46483
refl 46962
law 46967
subst 46965 46961 46883 46966 46968
+ 24967 46460
+ 46432 25012
= 46970 46971
+ 36608 11
+ 36608 0
+ 8 46974
= 46973 46975
all 46976
spec 37 24946 4454
spec 46977 46410 46978
spec 46972 46413 46979
subst 46960 46962 46884 46969 46980
refl 46956
law 46982
subst 46959 46955 46884 46981 46983
+ 24967 46453
+ 46431 25012
= 46985 46986
spec 46977 46409 46978
spec 46987 46584 46988
subst 46954 46956 46885 46984 46989
refl 46950
law 46991
subst 46953 46949 46885 46990 46992
+ 24967 25073
+ 1817 25012
= 46994 46995
spec 46977 70 46978
spec 46996 46876 46997
subst 46948 46950 46886 46993 46998
refl 46944
law 47000
subst 46947 46943 46886 46999 47001
+ 46802 0
+ 20 25012
= 47003 47004
spec 15094 24946 15095
spec 47005 46877 47006
subst 46882 46944 46887 47002 47007
subst 46882 46887 46800 46942 47008
* 46869 24998
+ 25029 47010
* 57 46802
* 46872 46802
+ 47012 47013
= 47014 0
+ 24998 47010
+ 46802 47013
= 47017 47003
= 47013 0
+ 46409 46413
+ 46755 47020
+ 46431 46435
+ 46757 47022
= 47023 0
+ 46410 47020
+ 70 47025
+ 46432 47022
+ 1817 47027
= 47028 25073
+ 46432 46453
+ 46431 46460
= 47030 47031
+ 36609 0
+ 8 47033
= 46520 47034
all 47035
spec 37 46410 4454
spec 47036 46409 47037
spec 47032 46413 47038
refl 47026
law 47040
subst 47029 47025 46876 47039 47041
spec 46760 47020 46761
subst 47024 47026 46877 47042 47043
* 650 24998
+ 46765 47045
* 8 46802
* 1330 46802
+ 47047 47048
= 47049 0
+ 46755 47045
+ 46757 47048
= 47052 46758
= 47048 0
* 650 8
* 650 24946
+ 47055 47056
* 1330 20
* 1330 24967
+ 47058 47059
= 47060 0
+ 46409 47056
+ 46431 47059
= 47063 46453
= 47059 0
* 118 24946
* 0 47066
* 133 24967
* 8 47068
= 47069 65
= 47068 0
* 243 118
* 303 133
= 47073 11281
refl 47072
law 47075
subst 47074 243 24946 46774 47076
= 0 47073
* 303 0
* 133 704
= 47079 47080
spec 42736 20 42737
spec 47081 118 47082
subst 47078 47072 47066 47083 47076
subst 47071 47072 46628 47077 47084
subst 47071 46628 46412 46637 47085
refl 47067
law 47087
subst 47070 47066 46412 47086 47088
spec 42727 24946 42728
subst 47065 47067 46413 47089 47090
refl 47062
law 47092
subst 47064 47056 46413 47091 47093
+ 0 47059
= 47060 47095
= 47058 0
* 0 154
* 8 152
= 47099 65
refl 47098
law 47101
subst 47100 154 1659 38905 47102
spec 42727 8 42728
subst 47097 47098 46409 47103 47104
refl 47057
law 47106
subst 47096 47055 46409 47105 47107
subst 47061 47062 47020 47094 47108
* 1330 28
+ 47058 42725
= 47110 47111
* 36663 11
* 36663 8
* 36663 0
+ 47114 47115
= 47113 47116
all 47117
spec 80 650 4454
spec 47118 8 47119
spec 47112 24946 47120
subst 47054 47057 47020 47109 47121
refl 47051
law 47123
subst 47053 47045 47020 47122 47124
+ 0 47048
= 47049 47126
refl 47046
law 47128
subst 47127 46765 46755 46770 47129
subst 47050 47051 47021 47125 47130
* 46872 0
+ 65 42725
= 47132 47133
spec 85 650 45949
spec 47134 24998 47135
subst 47019 47046 47021 47131 47136
subst 47019 47021 46877 47044 47137
refl 47016
law 47139
subst 47018 47010 46877 47138 47140
+ 0 47013
= 47014 47142
= 47012 0
* 57 24967
+ 4069 47145
= 47146 0
+ 20 47145
= 47148 28
spec 62 24946 4454
refl 25042
law 47151
subst 47149 25038 24946 47150 47152
+ 0 47145
= 47146 47154
refl 25039
law 47156
subst 47155 447 8 10712 47157
subst 47147 25042 24998 47153 47158
* 57 28
+ 4069 61
= 47160 47161
spec 15738 8 15739
spec 47162 24946 47163
subst 47144 25039 24998 47159 47164
refl 47011
law 47166
subst 47143 25029 24998 47165 47167
subst 47015 47016 46878 47141 47168
* 46873 0
+ 61 47132
= 47170 47171
spec 14061 46869 14062
spec 47172 24998 47173
subst 46875 47011 46878 47169 47174
subst 46875 46878 46800 47009 47175
* 46870 843
* 46873 304
= 47178 47170
refl 47177
law 47180
subst 47179 843 24998 46778 47181
* 0 304
= 46406 47183
= 970 0
+ 46869 57
+ 46872 57
= 47187 0
+ 57 650
+ 0 47189
spec 24460 650 24462
+ 650 57
+ 0 47192
+ 1330 57
+ 8 47194
= 47195 11
+ 0 1330
= 35548 47197
spec 18 650 4454
spec 47198 57 47199
refl 47193
law 47201
subst 47196 47192 47189 47200 47202
+ 46872 0
+ 8 35548
= 47204 47205
spec 25 650 24476
spec 47206 57 47207
subst 47188 47193 47190 47203 47208
subst 47188 47190 46870 47191 47209
s 46869
= 0 47187
+ 46869 1
s 47213
+ 46872 1
s 47215
= 47216 199
add0 46869
law 47218
refl 47214
law 47220
subst 47217 47213 46869 47219 47221
addS 46869 1
law 47223
subst 47188 47214 47211 47222 47224
refl 47186
law 47226
subst 47212 47186 47211 47225 47227
= 970 199
= 282 0
* 10015 0
* 10966 8
= 47232 0
+ 61 704
+ 447 313
= 47235 0
+ 0 704
+ 8 313
= 47238 11
refl 47237
law 47240
subst 47239 704 650 42731 47241
+ 0 313
= 47235 47243
refl 47234
law 47245
subst 47244 61 0 10760 47246
subst 47236 47237 46869 47242 47247
spec 39059 0 39060
subst 47233 47234 46869 47248 47249
= 282 70
refl 355
law 47252
subst 47251 297 10015 24502 47253
subst 47230 47231 46869 47250 47254
refl 842
law 47256
subst 47229 355 46869 47255 47257
subst 47185 47211 47186 47228 47258
subst 47185 47186 46870 47210 47259
refl 844
law 47261
subst 47184 842 46870 47260 47262
subst 46868 47177 46871 47182 47263
subst 46868 46871 46800 47176 47264
refl 845
law 47266
subst 46867 844 46800 47265 47267
subst 46408 46801 46419 46866 47268
subst 46408 46419 849 46796 47269
gen 47270
gen 47271
gen 47272
gen 47273
mp 854 46405 47274
intro 47275
imp 225 45268
all 47277
imp 47278 95
all 47279
imp 47280 95
imp 210 47281
all 47282
spec 47282 0 4454
mp 98 47284 38714
intro 47285
imp 367 45268
all 47287
imp 47288 95
all 47289
imp 47290 95
imp 270 47291
imp 47282 47292
all 47293
imp 31389 832
all 47295
imp 47296 95
all 47297
imp 47298 95
imp 103 47299
ind 47282
* 9 118
s 47302
* 47303 0
* 383 1
s 47305
= 47304 47306
imp 47307 95
all 47308
imp 47309 95
imp 31389 47310
all 47311
spec 47297 1 4454
mp 47312 47313 31408
intro 47314
intro 47315
mp 47300 47301 47316
spec 45209 8 45210
mp 108 47318 45212
mp 270 47319 4454
mp 210 4454 47320
* 44719 20
s 47322
= 45278 47323
imp 47324 95
all 47325
imp 47326 95
imp 42066 47327
all 47328
imp 47329 95
all 47330
imp 47331 95
* 788 8
= 47333 45469
imp 47334 95
all 47335
imp 47336 95
imp 47337 95
all 47338
* 894 8
= 47340 45481
imp 47341 95
all 47342
imp 47343 95
imp 47344 95
all 47345
imp 47346 95
imp 242 47347
imp 31644 47348
imp 44717 47349
imp 1425 47350
imp 31073 44763
imp 264 47352
all 47353
* 989 8
s 45507
= 47355 47356
imp 47357 95
all 47358
imp 47359 95
imp 47360 95
all 47361
imp 47362 95
imp 270 47363
imp 39320 47364
imp 47354 47365
imp 2127 47366
all 47367
= 65 603
imp 47369 95
all 47370
imp 47371 95
imp 772 47372
imp 264 47373
all 47374
* 1021 8
* 44057 0
s 47377
= 47376 47378
imp 47379 95
all 47380
imp 47381 95
imp 47382 95
all 47383
imp 47384 95
imp 270 47385
imp 783 47386
imp 47375 47387
imp 2968 47388
all 47389
all 47390
spec 804 118 4454
spec 47391 20 47392
spec 47368 20 47393
spec 47351 8 47394
mp 768 47395 4454
mp 779 47396 4454
mp 39922 47397 39948
mp 1043 47398 4454
* 45612 20
s 47400
= 45640 47401
imp 47402 95
all 47403
imp 47404 95
imp 42081 47405
all 47406
imp 47407 95
all 47408
imp 47409 95
= 10 546
imp 47411 95
all 47412
imp 47413 95
* 44962 0
* 44993 20
s 47416
= 47415 47417
imp 47418 95
all 47419
imp 47420 95
imp 47414 47421
all 47422
imp 47423 95
all 47424
imp 47425 95
* 133 47401
+ 47427 20
* 45612 47428
s 47429
= 45640 47430
imp 47431 95
all 47432
imp 47433 95
imp 42081 47434
all 47435
* 20 45469
+ 47437 0
spec 47424 47438 4454
* 1021 0
= 47440 8
imp 47441 95
all 47442
imp 47443 95
s 45714
* 45332 47445
* 118 47445
+ 47447 8
* 44719 47448
s 47449
= 0 47430
* 45612 0
s 47452
* 133 47453
+ 47454 0
* 45612 47455
s 47456
* 45614 47453
= 47457 47458
* 44993 0
s 47460
* 8 47461
+ 47462 0
* 44993 47463
s 47464
* 44993 8
s 47466
* 47467 47461
= 47465 47468
all 47469
spec 815 44719 4454
spec 47470 118 47471
spec 47459 8 47472
refl 47450
law 47474
subst 47451 47450 47446 47473 47475
imp 3269 95
* 45614 47401
= 45640 47478
imp 47479 95
all 47480
imp 47481 95
* 44993 276
s 47483
= 47440 47484
imp 47485 95
all 47486
imp 47487 95
* 47484 8
= 47440 47489
imp 47490 95
all 47491
imp 47492 95
imp 47488 47493
= 45564 20
imp 47495 95
all 47496
imp 47497 95
= 45564 75
imp 47499 95
all 47500
imp 47501 95
imp 47498 47502
all 47503
* 199 466
s 47505
spec 715 47506 4454
spec 47504 45332 47507
spec 47494 47445 47508
= 47415 47484
imp 47510 95
all 47511
imp 47512 95
imp 8885 47513
spec 47514 0 4454
spec 216 0 4454
spec 215 133 47516
spec 717 133 9500
mp 42081 47518 4454
mp 1494 47517 47519
mp 47477 47520 4454
mp 312 47515 47521
mp 45644 47509 47522
mp 47482 4454 47523
intro 47524
* 44993 118
s 47526
* 47484 47527
= 47415 47528
imp 47529 95
all 47530
imp 47531 95
subst 2415 0 133 4454 14115
* 546 603
s 47534
* 47535 0
= 47536 8
imp 47537 95
all 47538
imp 47539 95
* 47445 45332
= 0 47478
* 45614 0
* 0 45614
= 47543 47544
spec 72 45332 4454
spec 47545 47445 47546
refl 47446
law 47548
subst 47542 47446 47541 47547 47549
* 44027 0
= 47551 47401
imp 47552 95
all 47553
imp 47554 95
= 47536 47527
imp 47556 95
all 47557
imp 47558 95
* 47527 8
= 47536 47560
imp 47561 95
all 47562
imp 47563 95
imp 47559 47564
* 1911 1026
s 47566
* 47567 0
= 47568 20
imp 47569 95
all 47570
imp 47571 95
= 47568 75
imp 47573 95
all 47574
imp 47575 95
imp 47572 47576
all 47577
spec 715 43998 4454
spec 47578 47445 47579
spec 47565 45332 47580
* 43998 20
= 47582 47445
spec 47553 20 4454
mp 47583 47584 4454
intro 47585
mp 47555 47581 47586
subst 47540 47541 47446 47550 47587
subst 47532 133 0 47533 47588
mp 47482 4454 47589
intro 47590
mp 47477 47525 47591
intro 47592
dne 47593
subst 47444 47446 47450 47476 47594
intro 47595
gen 47596
mp 47436 47439 47597
intro 47598
mp 47426 4454 47599
intro 47600
gen 47601
mp 47336 4454 47602
intro 47603
dne 47604
mp 47410 4454 47605
intro 47606
gen 47607
mp 47339 47399 47608
intro 47609
dne 47610
mp 47332 4454 47611
intro 47612
gen 47613
mp 47280 47321 47614
intro 47615
dne 47616
intro 47617
intro 47618
gen 47619
mp 47294 47317 47620
mp 47283 47286 47621
intro 47622
intro 47623
gen 47624
gen 47625
mp 841 47276 47626
intro 47627
* 20 38863
+ 47629 8
* 118 47630
s 47631
= 47632 0
* 20 20
* 8 47634
* 0 47635
+ 4472 1817
+ 47636 47637
+ 57 47638
s 243
* 47640 38863
= 0 47641
= 47641 0
+ 57 1817
+ 57 4472
* 47644 47645
+ 57 24946
* 47647 38897
= 47648 0
+ 47636 1817
+ 47645 47650
* 8 46412
+ 47652 24946
+ 38897 47653
= 47654 0
+ 4472 47650
+ 57 47656
+ 1659 47653
+ 57 47658
= 47659 234
+ 47652 0
+ 1659 47661
+ 47652 23961
= 47662 47663
+ 36641 11
+ 8 36714
= 47665 47666
all 47667
spec 37 4472 4454
spec 47668 47636 47669
spec 47664 1817 47670
refl 47657
law 47672
subst 47660 47656 47638 47671 47673
+ 38897 0
+ 57 23961
= 47675 47676
spec 14956 4472 14957
spec 47677 47650 47678
subst 47655 47657 47639 47674 47679
* 57 47645
* 1817 47645
+ 47681 47682
* 57 38897
* 24946 38897
+ 47684 47685
= 47686 0
+ 47645 47682
+ 38897 47685
= 47689 47675
= 47685 0
+ 1817 47636
spec 25075 47636 25076
* 1817 4472
+ 46695 47694
* 24946 57
* 24946 1659
+ 47696 47697
= 47698 0
+ 1817 47694
+ 24946 47697
= 47701 24964
= 47697 0
* 0 47634
* 8 47704
* 8 46411
* 20 47706
= 47707 0
* 70 47634
spec 46704 47634 46705
* 65 47634
* 75 46411
* 0 46411
= 47712 47713
spec 11966 0 11967
refl 47711
law 47716
subst 47714 65 70 47715 47717
= 0 47712
* 154 0
* 118 65
= 47720 47721
all 47722
spec 92 8 4454
spec 47723 0 47724
spec 90 47634 47725
subst 47719 47711 47705 47726 47717
subst 47708 47711 47709 47718 47727
subst 47708 47709 47636 47710 47728
* 20 4472
* 8 47730
* 118 1659
* 20 47732
= 47733 76
= 47732 0
* 4472 20
* 1659 0
* 8 704
= 47737 47738
spec 91 20 37108
spec 47739 20 47740
* 76 20
* 154 118
= 47743 650
refl 47742
law 47745
subst 47744 76 4472 38813 47746
= 0 47743
spec 36671 0 36672
spec 47722 20 47749
subst 47748 47742 47730 47750 47746
subst 47735 47742 47736 47747 47751
subst 47735 47736 47704 47741 47752
refl 47731
law 47754
subst 47734 47730 47704 47753 47755
* 20 704
= 46722 47757
spec 47723 20 47724
spec 47758 4472 47759
subst 47703 47731 47705 47756 47760
subst 47703 47705 47636 47729 47761
refl 47700
law 47763
subst 47702 47694 47636 47762 47764
+ 0 47697
= 47698 47766
spec 59 1817 4454
refl 47695
law 47769
subst 47767 46695 1817 47768 47770
subst 47699 47700 47692 47765 47771
* 24946 234
+ 47696 46722
= 47773 47774
* 24967 11
* 24967 8
+ 47777 46633
= 47776 47778
all 47779
spec 80 1817 4454
spec 47780 57 47781
spec 47775 4472 47782
subst 47691 47695 47692 47772 47783
subst 47691 47692 47650 47693 47784
refl 47688
law 47786
subst 47690 47682 47650 47785 47787
+ 0 47685
= 47686 47789
= 47684 0
* 57 4472
+ 15716 47792
* 57 1659
+ 15716 47794
= 47795 0
+ 57 47792
+ 57 47794
= 47798 234
spec 62 4472 4454
refl 47797
law 47801
subst 47799 47792 4472 47800 47802
+ 0 47794
= 47795 47804
refl 47793
law 47806
subst 47805 15716 57 15727 47807
subst 47796 47797 47645 47803 47808
spec 15734 4472 15740
subst 47791 47793 47645 47809 47810
refl 47683
law 47812
subst 47790 47681 47645 47811 47813
subst 47687 47688 47651 47788 47814
* 47647 0
+ 61 46722
= 47816 47817
spec 14061 1817 14062
spec 47818 47645 47819
subst 47649 47683 47651 47815 47820
subst 47649 47651 47639 47680 47821
* 47644 806
* 47647 38863
= 47824 47816
= 38863 0
+ 4472 57
+ 0 1659
= 23961 47828
spec 18 4472 4454
spec 47829 57 47830
s 4472
= 0 38900
= 38900 0
+ 4472 1
s 47835
= 38916 199
add0 4472
law 47838
refl 47836
law 47840
subst 47837 47835 4472 47839 47841
addS 4472 1
law 47843
subst 47834 47836 47832 47842 47844
refl 47827
law 47846
subst 47833 47827 47832 47845 47847
= 38863 199
refl 806
law 47850
subst 47849 76 4472 38813 47851
subst 47826 47832 47827 47848 47852
subst 47826 47827 47645 47831 47853
refl 47823
law 47855
subst 47825 806 47645 47854 47856
* 0 38863
= 47641 47858
= 47640 0
+ 1817 57
spec 25075 57 25076
s 1817
+ 24946 57
= 0 47864
= 47864 0
+ 1817 1
s 47867
+ 24946 1
s 47869
= 47870 199
add0 1817
law 47872
refl 47868
law 47874
subst 47871 47867 1817 47873 47875
addS 1817 1
law 47877
subst 47866 47868 47863 47876 47878
refl 47861
law 47880
subst 47865 47861 47863 47879 47881
= 47640 199
refl 811
law 47884
subst 47883 75 1817 25079 47885
subst 47860 47863 47861 47882 47886
subst 47860 47861 47644 47862 47887
refl 812
law 47889
subst 47859 811 47644 47888 47890
subst 47643 47823 47646 47857 47891
subst 47643 47646 47639 47822 47892
subst 47642 812 47639 47893 47890
+ 47638 57
+ 1659 24946
+ 47652 47896
+ 47897 57
= 47898 0
+ 57 47637
+ 47636 47900
+ 47652 234
+ 57 47661
= 47902 47903
* 20 46434
+ 47905 11
+ 47905 0
+ 8 47907
= 47906 47908
all 47909
spec 37 47636 4454
spec 47910 57 47911
spec 47904 47637 47912
+ 47637 57
+ 47636 47914
+ 47896 57
+ 47652 47916
= 47917 47661
= 47916 0
+ 4472 47644
+ 1659 234
= 47921 47676
spec 47668 57 47669
spec 47922 1817 47923
+ 4472 47861
+ 1659 47864
= 47926 23961
refl 47925
law 47928
subst 47927 47861 47644 47862 47929
+ 47896 0
+ 1659 24964
= 47931 47932
+ 36641 8
+ 47934 0
= 47935 47665
all 47936
spec 26 4472 4454
spec 47937 1817 47938
spec 47933 57 47939
subst 47919 47925 47920 47930 47940
subst 47919 47920 47900 47924 47941
refl 47915
law 47943
subst 47918 47914 47900 47942 47944
+ 47897 0
+ 47652 47931
= 47946 47947
+ 47905 8
+ 47949 0
= 47950 47906
all 47951
spec 26 47636 4454
spec 47952 47637 47953
spec 47948 57 47954
subst 47899 47915 47901 47945 47955
subst 47899 47901 47639 47913 47956
s 47638
= 0 47898
+ 47638 1
s 47960
+ 47897 1
s 47962
= 47963 199
add0 47638
law 47965
refl 47961
law 47967
subst 47964 47960 47638 47966 47968
addS 47638 1
law 47970
subst 47899 47961 47958 47969 47971
refl 47895
law 47973
subst 47959 47895 47958 47972 47974
= 47632 199
= 47631 0
* 0 1817
+ 47978 8
+ 0 47979
* 20 47980
* 8 24946
+ 47982 20
+ 8 47983
* 118 47984
= 47985 0
* 20 47979
+ 76 47987
* 118 47983
+ 154 47989
= 47990 0
+ 4472 47987
+ 1659 47989
= 47993 23961
= 47989 0
* 20 47978
+ 47996 75
* 118 47982
+ 47998 243
= 47999 0
+ 47636 75
+ 47652 243
= 48002 47661
refl 48001
law 48004
subst 48003 75 1817 25079 48005
= 47999 25162
= 47998 0
* 20 1817
* 0 48009
* 8 47066
= 48011 65
= 47066 0
* 1817 20
spec 47758 20 47759
* 75 20
= 47072 650
refl 48016
law 48018
subst 48017 75 1817 25079 48019
= 0 47072
* 243 0
* 118 76
= 48022 48023
spec 36671 8 36672
spec 48024 20 48025
subst 48021 48016 48009 48026 48019
subst 48013 48016 48014 48020 48027
subst 48013 48014 47635 48015 48028
refl 48010
law 48030
subst 48012 48009 47635 48029 48031
* 4472 1817
spec 47739 1817 47740
* 76 1817
* 154 24946
= 48036 46410
refl 48035
law 48038
subst 48037 76 4472 38813 48039
= 0 48036
spec 47722 1817 47749
subst 48041 48035 47996 48042 48039
subst 48008 48035 48033 48040 48043
subst 48008 48033 48010 48034 48044
subst 48008 48010 47636 48032 48045
refl 47997
law 48047
subst 48007 47996 47636 48046 48048
subst 48000 48001 47650 48006 48049
+ 47982 0
* 118 48051
+ 47998 704
= 48052 48053
spec 24003 47978 24004
spec 48054 8 48055
subst 47995 47997 47650 48050 48056
refl 47992
law 48058
subst 47994 47987 47650 48057 48059
+ 0 47989
= 47990 48061
refl 47988
law 48063
subst 48062 76 4472 38813 48064
subst 47991 47992 47656 48060 48065
spec 24003 0 24004
spec 45886 47979 48067
subst 47986 47988 47656 48066 48068
subst 47986 47656 47638 47671 48069
= 47631 704
= 47630 0
+ 47979 0
+ 47983 8
= 48074 0
+ 47978 16
+ 47982 11
+ 8 48051
= 48077 48078
* 20 24967
+ 48080 11
+ 48080 0
+ 8 48082
= 48081 48083
all 48084
spec 37 47978 4454
spec 48085 0 48086
spec 48079 8 48087
+ 47978 11
+ 47982 21
= 48090 48051
refl 48089
law 48092
subst 48091 11 16 46058 48093
+ 47983 0
+ 47982 28
= 48095 48096
+ 48080 8
+ 48098 0
= 48099 48081
all 48100
spec 26 47978 4454
spec 48101 8 48102
spec 48097 0 48103
subst 48075 48089 48076 48094 48104
subst 48075 48076 47980 48088 48105
= 47630 16
= 47629 0
* 8 47645
* 20 38897
= 48110 0
+ 8 47978
spec 15084 47978 15085
* 8 4472
+ 45871 48114
* 20 1659
+ 23979 48116
= 48117 0
+ 8 48114
+ 20 48116
= 48120 28
= 48116 0
* 70 20
spec 46704 20 46705
* 65 20
* 75 118
= 48126 650
refl 48125
law 48128
subst 48127 65 70 47715 48129
= 0 48126
spec 90 20 47725
subst 48131 48125 48114 48132 48129
subst 48122 48125 48123 48130 48133
subst 48122 48123 47978 48124 48134
refl 48119
law 48136
subst 48121 48114 47978 48135 48137
+ 0 48116
= 48117 48139
refl 48115
law 48141
subst 48140 45871 8 42548 48142
subst 48118 48119 48112 48138 48143
spec 45902 4472 45903
subst 48111 48115 48112 48144 48145
subst 48111 48112 47979 48113 48146
= 47629 76
refl 807
law 48149
subst 48148 806 47645 47854 48150
subst 48108 48109 47979 48147 48151
refl 808
law 48153
subst 48107 807 47979 48152 48154
subst 48072 48073 47980 48106 48155
refl 809
law 48157
subst 48071 808 47980 48156 48158
subst 47977 47981 47638 48070 48159
refl 810
law 48161
subst 47976 809 47638 48160 48162
subst 47633 47958 47895 47975 48163
subst 47633 47895 47639 47957 48164
subst 47633 47639 812 47894 48165
gen 48166
gen 48167
gen 48168
mp 816 47628 48169
intro 48170
* 43358 8
* 43998 0
s 48173
= 48172 48174
imp 48175 95
all 48176
imp 48177 95
imp 48178 95
all 48179
imp 48180 95
= 64 276
imp 48182 95
all 48183
spec 44716 199 4454
spec 521 0 4454
mp 521 48185 48186
imp 940 192
imp 4396 48188
spec 31398 20 31399
spec 48189 118 48190
+ 199 8
= 48192 20
spec 223 8 4454
+ 9 20
= 48195 0
+ 57 16
+ 174 8
= 0 48198
= 48198 0
+ 10770 8
= 48201 0
+ 57 21
= 48203 234
refl 14954
law 48205
subst 48204 11 16 46058 48206
spec 15675 0 15676
subst 48202 14954 48197 48207 48208
= 48198 16
refl 10
law 48211
subst 48210 9 12649 36329 48212
subst 48200 14953 48197 48209 48213
subst 48199 10 48197 48214 48212
+ 234 8
spec 14955 8 24762
= 48195 45
refl 48192
law 48219
subst 48218 199 234 24815 48220
subst 48196 48216 48197 48217 48221
subst 48196 48197 10 48215 48222
subst 48196 10 20 4454 48223
mp 48193 48194 48224
intro 48225
mp 225 48191 48226
mp 39275 48227 4454
mp 242 48187 48228
* 44853 8
s 47551
= 48230 48231
imp 48232 95
all 48233
imp 48234 95
imp 48235 95
all 48236
imp 48237 95
* 43358 0
* 43357 43357
* 43357 48240
s 48241
= 48239 48242
imp 48243 95
all 48244
= 234 43357
imp 48246 95
all 48247
imp 48248 95
spec 756 784 4454
= 234 282
imp 48251 95
all 48252
imp 48253 95
imp 264 48254
imp 45417 48255
spec 702 174 4454
spec 48256 276 48257
mp 38080 48258 45447
mp 2127 48259 4454
mp 48249 48250 48260
* 277 603
s 48262
* 48263 8
s 47536
= 48264 48265
imp 48266 95
all 48267
imp 48268 95
imp 48269 95
all 48270
imp 48271 95
* 274 44852
* 13773 48273
+ 48274 8
* 44853 48275
= 48276 48231
imp 48277 95
all 48278
imp 48279 95
* 297 43357
* 38862 48281
+ 48282 0
spec 48270 48283 4454
* 43358 48283
* 43998 48282
s 48286
= 48285 48287
spec 48278 48282 4454
= 48276 0
* 43358 48282
+ 48291 48239
* 44853 48274
+ 48293 48230
= 48294 0
+ 48291 48242
* 44852 44852
* 44852 48297
s 48298
+ 48293 48299
= 48300 0
* 893 48282
s 48302
+ 48291 48303
* 43911 48274
s 48305
+ 48293 48306
= 48307 0
+ 43358 893
* 48309 48282
s 48310
+ 44853 43911
* 48312 48274
s 48313
* 0 48274
s 48315
= 48314 48316
= 0 44027
= 44027 0
+ 297 174
* 48320 466
s 48321
+ 274 297
* 48323 551
s 48324
= 48325 0
+ 43357 893
s 48327
= 0 48312
+ 44853 0
+ 44852 0
s 48331
= 48330 48332
spec 14 43357 4454
spec 48333 893 48334
refl 48309
law 48336
subst 48329 48309 48328 48335 48337
= 48325 199
* 48323 0
+ 285 355
= 48340 48341
+ 277 8
* 48343 0
* 277 0
+ 48345 65
= 48344 48346
all 48347
spec 86 297 4454
spec 48348 174 48349
spec 48342 466 48350
refl 48322
law 48352
subst 48339 48321 48327 48351 48353
subst 48326 48328 48309 48338 48354
s 22918
= 44027 48356
+ 297 20
s 48358
= 0 48323
addS 297 20
law 48361
refl 48320
law 48363
subst 48360 48320 48359 48362 48364
= 277 199
+ 274 118
= 0 48367
refl 48358
law 48369
subst 48368 48358 133 4454 48370
refl 274
law 48372
subst 48366 133 48358 48371 48373
subst 46032 48359 48320 48365 48374
refl 43998
law 48376
subst 48357 274 48320 48375 48377
subst 48319 48322 48309 48355 48378
subst 48318 43998 48309 48379 48377
refl 48311
law 48381
subst 48317 48309 43998 48380 48382
+ 48291 48302
s 48384
+ 48293 48305
s 48386
= 48387 199
= 0 48313
* 48312 0
* 44853 0
* 43911 0
+ 48391 48392
= 48390 48393
+ 48263 8
* 48395 0
* 48263 0
+ 48397 65
= 48396 48398
all 48399
spec 86 43358 4454
spec 48400 893 48401
spec 48394 48282 48402
refl 48310
law 48404
subst 48389 48310 48384 48403 48405
refl 48385
law 48407
subst 48388 48384 48310 48406 48408
addS 48291 48302
law 48410
subst 48308 48385 48311 48409 48411
subst 48308 48311 48287 48383 48412
+ 48293 199
= 48300 48414
= 0 48305
= 48305 0
* 174 38862
* 466 48281
* 48418 48419
* 551 48273
* 0 48421
= 48422 48298
* 297 13773
= 0 48424
= 48424 0
* 174 8
* 297 48427
* 297 20
* 274 48429
= 48430 285
refl 48428
law 48432
subst 48431 48427 466 4454 48433
+ 47982 1659
+ 1817 48435
+ 8 48436
= 0 48430
= 48430 0
+ 8 1817
* 10015 48440
* 10966 46414
= 48442 0
+ 48440 48435
+ 46414 0
+ 20 24964
= 48445 48446
spec 15094 1817 15095
spec 48447 48435 48448
* 57 48440
* 118 48440
+ 48450 48451
* 57 46414
* 133 46414
+ 48453 48454
= 48455 0
+ 48440 48451
+ 46414 48454
= 48458 48445
= 48454 0
+ 1659 47982
spec 38901 47982 38902
* 118 1817
+ 154 48463
* 133 24946
+ 152 48465
= 48466 0
+ 1659 48463
+ 36641 48465
= 48469 36714
= 48465 0
* 8 243
* 20 303
= 48473 76
refl 48472
law 48475
subst 48474 243 24946 46774 48476
* 1659 20
* 36641 0
* 20 1981
= 48479 48480
spec 47723 118 47724
spec 48481 20 48482
* 154 20
* 152 118
= 48485 650
refl 48484
law 48487
subst 48486 154 1659 38905 48488
= 0 48485
* 152 0
* 133 76
= 48491 48492
spec 42736 8 42737
spec 48493 20 48494
subst 48490 48484 48463 48495 48488
subst 48471 48484 48478 48489 48496
subst 48471 48478 48472 48483 48497
subst 48471 48472 47982 48477 48498
refl 48468
law 48500
subst 48470 48463 47982 48499 48501
+ 0 48465
= 48466 48503
refl 48464
law 48505
subst 48504 154 1659 38905 48506
subst 48467 48468 48461 48502 48507
* 133 28
+ 152 1981
= 48509 48510
* 276 11
+ 13775 1999
= 48512 48513
all 48514
spec 80 118 4454
spec 48515 8 48516
spec 48511 1817 48517
subst 48460 48464 48461 48508 48518
subst 48460 48461 48435 48462 48519
refl 48457
law 48521
subst 48459 48451 48435 48520 48522
+ 0 48454
= 48455 48524
= 48453 0
+ 447 25036
+ 4069 25038
= 48528 0
+ 8 25036
+ 20 25038
= 48531 28
refl 48530
law 48533
subst 48532 25036 1817 25044 48534
= 48528 25048
refl 48527
law 48537
subst 48536 447 8 10712 48538
subst 48529 48530 48440 48535 48539
spec 47162 1817 47163
subst 48526 48527 48440 48540 48541
refl 48452
law 48543
subst 48525 48450 48440 48542 48544
subst 48456 48457 48444 48523 48545
spec 39059 48440 39060
subst 48443 48452 48444 48546 48547
subst 48443 48444 48437 48449 48548
* 10015 48427
* 10966 48429
= 48551 39057
= 48429 0
* 10770 8
* 10015 20
= 48555 0
+ 447 75
+ 4069 243
= 48558 0
+ 8 75
+ 20 243
= 48561 28
refl 48560
law 48563
subst 48562 75 1817 25079 48564
= 48558 25162
refl 48557
law 48567
subst 48566 447 8 10712 48568
subst 48559 48560 48440 48565 48569
= 47231 47234
spec 14061 20 14062
spec 48571 8 48572
subst 48556 48557 48440 48570 48573
= 48429 4472
refl 48427
law 48576
subst 48575 174 10770 42811 48577
subst 48553 48554 48440 48574 48578
refl 48550
law 48580
subst 48552 48427 48440 48579 48581
* 0 48429
= 48430 48583
subst 48584 297 10015 24502 48433
subst 48439 48550 48441 48582 48585
subst 48439 48441 48437 48549 48586
subst 48438 48428 48437 48587 48433
* 10770 39036
+ 20 36641
* 10015 48590
= 48591 0
+ 1817 47982
+ 39036 48593
+ 24946 48080
+ 48590 48595
= 48596 0
+ 1659 48593
+ 8 48598
+ 36641 48595
+ 20 48600
= 48601 28
= 48600 0
+ 1817 48461
+ 36641 48080
+ 24946 48605
= 48606 24964
refl 48604
law 48608
subst 48607 48461 48435 48462 48609
+ 36641 24964
+ 24946 36714
= 48611 48612
+ 1076 11
+ 8 36715
= 48614 48615
all 48616
spec 37 1659 4454
spec 48617 1817 48618
spec 48613 47982 48619
subst 48603 48604 48436 48610 48620
refl 48599
law 48622
subst 48602 48598 48436 48621 48623
+ 48590 0
+ 20 36714
= 48625 48626
spec 15094 1659 15095
spec 48627 48593 48628
subst 48597 48599 48437 48624 48629
* 57 39036
* 20 39036
+ 48631 48632
* 57 48590
* 118 48590
+ 48634 48635
= 48636 0
+ 39036 48632
+ 48590 48635
= 48639 48625
= 48635 0
+ 75 48116
* 118 36641
+ 243 48643
= 48644 0
+ 1817 48116
+ 24946 48643
= 48647 24964
= 48643 0
* 1817 118
spec 47758 118 47759
* 243 133
= 48652 11281
refl 48126
law 48654
subst 48653 75 1817 25079 48655
= 0 48652
spec 48024 118 48025
subst 48657 48126 48116 48658 48655
subst 48649 48126 48650 48656 48659
subst 48649 48650 47982 48651 48660
refl 48646
law 48662
subst 48648 48116 47982 48661 48663
+ 0 48643
= 48644 48665
refl 48642
law 48667
subst 48666 75 1817 25079 48668
subst 48645 48646 48593 48664 48669
* 118 28
+ 243 704
= 48671 48672
spec 24003 8 24004
spec 48673 1659 48674
subst 48641 48642 48593 48670 48675
refl 48638
law 48677
subst 48640 48632 48593 48676 48678
+ 0 48635
= 48636 48680
= 48634 0
+ 447 47794
* 57 36641
+ 4069 48684
= 48685 0
+ 8 47794
+ 20 48684
= 48688 28
spec 62 1659 4454
refl 48687
law 48691
subst 48689 47794 1659 48690 48692
+ 0 48684
= 48685 48694
refl 48683
law 48696
subst 48695 447 8 10712 48697
subst 48686 48687 39036 48693 48698
spec 47162 1659 47163
subst 48682 48683 39036 48699 48700
refl 48633
law 48702
subst 48681 48631 39036 48701 48703
subst 48637 48638 48594 48679 48704
spec 48571 39036 48572
subst 48592 48633 48594 48705 48706
subst 48592 48594 48437 48630 48707
* 10770 38862
* 10015 13773
= 48710 47231
refl 48709
law 48712
subst 48711 38862 39036 39067 48713
* 0 13773
= 48424 48715
refl 48418
law 48717
subst 48716 174 10770 42811 48718
subst 48426 48709 48589 48714 48719
subst 48426 48589 48437 48708 48720
subst 48426 48437 48428 48588 48721
subst 48426 48428 43357 48434 48722
subst 48425 48418 43357 48723 48718
* 44852 0
= 48725 48298
= 0 48421
= 48421 0
* 466 297
* 48729 43357
* 551 274
* 48731 44852
* 0 44852
= 48732 48733
spec 36934 297 36935
refl 48730
law 48736
subst 48734 48729 43357 48735 48737
= 0 48732
* 48731 0
* 551 285
= 48740 48741
* 4605 0
* 603 65
= 48743 48744
all 48745
spec 92 466 4454
spec 48746 297 48747
spec 48742 43357 48748
subst 48739 48730 48419 48749 48737
subst 48728 48730 48240 48738 48750
refl 48419
law 48752
subst 48727 48419 48240 48751 48753
refl 48241
law 48755
subst 48726 48240 48419 48754 48756
subst 48423 43357 48418 48724 48757
* 13773 0
* 43911 48759
* 48424 22947
= 48760 48761
* 43957 65
* 282 22951
= 48763 48764
all 48765
* 13787 65
* 623 76
= 48767 48768
all 48769
all 48770
spec 763 174 4454
spec 48771 466 48772
spec 48766 38862 48773
spec 48762 48281 48774
subst 48417 48420 48241 48758 48775
refl 48302
law 48777
subst 48416 48302 48241 48776 48778
refl 48296
law 48780
subst 48415 48241 48302 48779 48781
subst 48301 48304 48287 48413 48782
+ 48293 0
= 48294 48784
refl 48292
law 48786
subst 48785 48239 48242 4454 48787
subst 48295 48296 48287 48783 48788
+ 48274 0
* 44853 48790
+ 48293 48391
= 48791 48792
* 48263 11
+ 48264 48397
= 48794 48795
all 48796
spec 80 43358 4454
spec 48797 48282 48798
spec 48793 0 48799
subst 48290 48292 48287 48789 48800
mp 48288 48289 48801
intro 48802
mp 48280 48284 48803
intro 48804
mp 48272 4454 48805
intro 48806
gen 48807
mp 48245 48261 48808
intro 48809
dne 48810
mp 48238 4454 48811
intro 48812
gen 48813
mp 48184 48229 48814
intro 48815
dne 48816
mp 48181 4454 48817
intro 48818
gen 48819
mp 269 4454 48820
intro 48821
dne 48822
intro 48823
intro 48824
intro 48825
intro 48826
gen 48827
gen 48828
gen 48829
gen 48830
mp 805 48171 48831
intro 48832
* 303 75
= 48834 0
* 118 89
* 118 75
* 133 48837
= 48838 0
* 118 46703
* 152 154
= 0 48841
spec 48493 76 48494
refl 759
law 48844
subst 48842 759 48840 48843 48845
= 48838 1981
= 48837 0
* 20 154
= 0 48849
= 48849 0
= 48849 76
refl 46703
law 48853
subst 48852 76 4472 38813 48854
subst 48851 48114 47978 48135 48855
subst 48850 46703 47978 48856 48854
* 20 70
= 48463 0
* 0 75
= 48472 65
refl 48860
law 48862
subst 48861 75 1817 25079 48863
* 4472 8
spec 47739 8 47740
* 76 8
= 48484 4472
refl 48867
law 48869
subst 48868 76 4472 38813 48870
= 0 48484
spec 47722 8 47749
subst 48872 48867 48858 48873 48870
subst 48859 48867 48865 48871 48874
subst 48859 48865 48860 48866 48875
subst 48859 48860 47978 48864 48876
= 48837 704
refl 89
law 48879
subst 48878 65 70 47715 48880
subst 48848 48858 47978 48877 48881
subst 48848 47978 46703 48857 48882
refl 48836
law 48884
subst 48847 89 46703 48883 48885
subst 48839 48840 759 48846 48886
spec 47081 65 47082
subst 48835 48836 759 48887 48888
gen 48889
gen 48890
gen 48891
gen 48892
mp 764 48833 48893
intro 48894
* 20 47634
s 48896
= 12789 48897
imp 48898 95
all 48899
imp 48900 95
s 65
* 9 48902
= 48903 751
spec 48899 48902 4454
s 70
* 199 48906
* 0 0
* 0 48908
s 48909
= 48907 48910
* 9 8
s 48912
* 37947 48913
= 48914 0
+ 48908 48909
+ 48908 48916
+ 48908 48917
+ 0 48918
+ 0 48919
+ 0 48920
+ 57 48921
+ 57 48922
* 199 199
* 199 48924
s 48925
* 9 9
* 9 48927
s 48928
= 0 48929
= 48929 0
+ 48922 57
+ 749 750
+ 749 48933
+ 749 48934
+ 8 48935
+ 8 48936
+ 8 48937
+ 57 48938
+ 48939 57
= 48940 0
+ 48921 57
+ 57 48942
+ 48938 57
+ 57 48944
= 48945 234
= 48944 0
+ 57 48920
+ 0 48948
spec 24460 48920 24462
+ 48920 57
+ 0 48951
+ 48937 57
+ 8 48953
= 48954 11
= 48953 0
+ 57 48919
+ 0 48957
spec 24460 48919 24462
+ 48919 57
+ 0 48960
+ 48936 57
+ 8 48962
= 48963 11
= 48962 0
+ 57 48918
+ 0 48966
spec 24460 48918 24462
+ 48918 57
+ 0 48969
+ 48935 57
+ 8 48971
= 48972 11
= 48971 0
+ 57 48917
+ 48908 48975
+ 749 234
+ 749 0
+ 57 48978
= 48977 48979
+ 47634 11
+ 47634 0
+ 8 48982
= 48981 48983
all 48984
spec 37 48908 4454
spec 48985 57 48986
spec 48980 48917 48987
+ 48917 57
+ 48908 48989
+ 48934 57
+ 749 48991
= 48992 48978
= 48991 0
+ 57 48916
+ 48908 48995
spec 48980 48916 48987
+ 48916 57
+ 48908 48998
+ 48933 57
+ 749 49000
= 49001 48978
= 49000 0
+ 57 48909
+ 48908 49004
spec 48980 48909 48987
+ 48909 57
+ 48908 49007
+ 750 57
+ 749 49009
= 49010 48978
+ 750 0
+ 0 750
= 49012 49013
spec 18 48909 4454
spec 49014 57 49015
refl 49008
law 49017
subst 49011 49007 49004 49016 49018
+ 48933 0
+ 749 49012
= 49020 49021
+ 47634 8
+ 49023 0
= 49024 48981
all 49025
spec 26 48908 4454
spec 49026 48909 49027
spec 49022 57 49028
subst 49003 49008 49005 49019 49029
subst 49003 49005 48995 49006 49030
refl 48999
law 49032
subst 49002 48998 48995 49031 49033
+ 48934 0
+ 749 49020
= 49035 49036
spec 49026 48916 49027
spec 49037 57 49038
subst 48994 48999 48996 49034 49039
subst 48994 48996 48975 48997 49040
refl 48990
law 49042
subst 48993 48989 48975 49041 49043
+ 48935 0
+ 749 49035
= 49045 49046
spec 49026 48917 49027
spec 49047 57 49048
subst 48974 48990 48976 49044 49049
subst 48974 48976 48966 48988 49050
refl 48970
law 49052
subst 48973 48969 48966 49051 49053
+ 48936 0
+ 8 49045
= 49055 49056
spec 25 48918 24476
spec 49057 57 49058
subst 48965 48970 48967 49054 49059
subst 48965 48967 48957 48968 49060
refl 48961
law 49062
subst 48964 48960 48957 49061 49063
+ 48937 0
+ 8 49055
= 49065 49066
spec 25 48919 24476
spec 49067 57 49068
subst 48956 48961 48958 49064 49069
subst 48956 48958 48948 48959 49070
refl 48952
law 49072
subst 48955 48951 48948 49071 49073
+ 48938 0
+ 8 49065
= 49075 49076
spec 25 48920 24476
spec 49077 57 49078
subst 48947 48952 48949 49074 49079
subst 48947 48949 48922 48950 49080
refl 48943
law 49082
subst 48946 48942 48922 49081 49083
+ 48939 0
+ 57 49075
= 49085 49086
spec 14956 48921 14957
spec 49087 57 49088
subst 48941 48943 48923 49084 49089
s 48922
= 0 48940
+ 48922 1
s 49093
+ 48939 1
s 49095
= 49096 199
add0 48922
law 49098
refl 49094
law 49100
subst 49097 49093 48922 49099 49101
addS 48922 1
law 49103
subst 48941 49094 49091 49102 49104
refl 48932
law 49106
subst 49092 48932 49091 49105 49107
= 48929 199
= 48928 0
+ 0 48908
+ 0 49111
+ 57 49112
* 234 49113
+ 8 749
+ 8 49115
+ 57 49116
* 12649 49117
= 49118 0
+ 0 48917
+ 49113 49120
+ 8 48934
+ 49117 49122
= 49123 0
+ 49112 49120
+ 57 49125
+ 49116 49122
+ 57 49127
= 49128 234
= 49127 0
+ 49111 49120
+ 0 49131
+ 49115 49122
+ 8 49133
= 49134 11
= 49133 0
+ 48908 49120
+ 0 49137
+ 749 49122
+ 8 49139
= 49140 11
+ 749 11
+ 8 48978
= 49142 49143
spec 48985 0 48986
spec 49144 48917 49145
refl 49138
law 49147
subst 49141 49137 48919 49146 49148
+ 49115 0
= 49150 49143
spec 25 48908 24476
spec 49151 49120 49152
subst 49136 49138 48920 49149 49153
refl 49132
law 49155
subst 49135 49131 48920 49154 49156
+ 49116 0
+ 8 49150
= 49158 49159
spec 25 49111 24476
spec 49160 49120 49161
subst 49130 49132 48921 49157 49162
refl 49126
law 49164
subst 49129 49125 48921 49163 49165
+ 49117 0
+ 57 49158
= 49167 49168
spec 14956 49112 14957
spec 49169 49120 49170
subst 49124 49126 48922 49166 49171
* 57 49113
* 0 49113
+ 49173 49174
* 57 49117
* 8 49117
+ 49176 49177
= 49178 0
+ 49113 49174
+ 49117 49177
= 49181 49167
= 49177 0
* 0 49112
+ 58 49184
* 8 49116
+ 45871 49186
= 49187 0
+ 0 49184
+ 8 49186
= 49190 11
= 49186 0
* 0 49111
+ 48908 49193
* 8 49115
+ 749 49195
= 49196 48978
* 8 11
+ 749 65
= 49198 49199
spec 79 0 45923
spec 49200 48908 49201
refl 49194
law 49203
subst 49197 49193 48916 49202 49204
spec 49200 49111 49201
subst 49192 49194 48917 49205 49206
refl 49189
law 49208
subst 49191 49184 48917 49207 49209
+ 0 49186
= 49187 49211
refl 49185
law 49213
subst 49212 58 0 45931 49214
subst 49188 49189 49120 49210 49215
spec 45938 49112 45939
subst 49183 49185 49120 49216 49217
refl 49180
law 49219
subst 49182 49174 49120 49218 49220
+ 0 49177
= 49178 49222
= 49176 0
* 57 49112
+ 15716 49225
* 57 49116
+ 15716 49227
= 49228 0
+ 57 49225
+ 57 49227
= 49231 234
= 49227 0
* 57 49111
+ 61 49234
* 57 49115
+ 447 49236
= 49237 0
+ 0 49234
+ 8 49236
= 49240 11
= 49236 0
* 57 48908
+ 61 49243
* 57 749
+ 447 49245
= 49246 0
+ 0 49243
+ 8 49245
= 49249 11
spec 62 48908 4454
refl 49248
law 49252
subst 49250 49243 48908 49251 49253
+ 0 49245
= 49246 49255
refl 49244
law 49257
subst 49256 61 0 10760 49258
subst 49247 49248 49111 49254 49259
spec 15737 48908 25054
subst 49242 49244 49111 49260 49261
refl 49239
law 49263
subst 49241 49234 49111 49262 49264
+ 0 49236
= 49237 49266
refl 49235
law 49268
subst 49267 61 0 10760 49269
subst 49238 49239 49112 49265 49270
spec 15737 49111 25054
subst 49233 49235 49112 49271 49272
refl 49230
law 49274
subst 49232 49225 49112 49273 49275
+ 0 49227
= 49228 49277
refl 49226
law 49279
subst 49278 15716 57 15727 49280
subst 49229 49230 49113 49276 49281
spec 15734 49112 15740
subst 49224 49226 49113 49282 49283
refl 49175
law 49285
subst 49223 49173 49113 49284 49286
subst 49179 49180 49121 49221 49287
spec 14061 0 14062
spec 14060 49113 49289
subst 49119 49175 49121 49288 49290
subst 49119 49121 48922 49172 49291
* 234 48924
* 12649 48927
= 49294 14058
= 48927 0
* 234 234
* 12649 12649
= 49298 0
+ 234 49111
spec 14955 49111 24762
* 0 234
+ 15732 49302
* 8 12649
+ 15679 49304
= 49305 0
+ 234 49302
+ 12649 49304
= 49308 14953
= 49304 0
+ 58 48908
+ 45871 749
+ 0 749
= 49312 49313
refl 49311
law 49315
subst 49314 58 0 45931 49316
spec 45938 0 45939
subst 49310 49311 49111 49317 49318
refl 49307
law 49320
subst 49309 49302 49111 49319 49321
+ 0 49304
= 49305 49323
refl 49303
law 49325
subst 49324 15732 234 24782 49326
subst 49306 49307 49300 49322 49327
spec 14060 234 49289
subst 49299 49303 49300 49328 49329
subst 49299 49300 49113 49301 49330
* 234 199
* 12649 9
= 49333 14058
refl 49332
law 49335
subst 49334 199 234 24815 49336
= 48927 24819
refl 48924
law 49339
subst 49338 199 234 24815 49340
subst 49296 49332 49297 49337 49341
subst 49296 49297 49113 49331 49342
refl 49293
law 49344
subst 49295 48924 49113 49343 49345
* 0 48927
= 48928 49347
refl 48925
law 49349
subst 49348 199 234 24815 49350
subst 49110 49293 49114 49346 49351
subst 49110 49114 48922 49292 49352
refl 48926
law 49354
subst 49109 48925 48922 49353 49355
subst 48931 49091 48932 49108 49356
subst 48931 48932 48923 49090 49357
subst 48930 48926 48923 49358 49355
+ 57 49111
* 14951 49360
+ 57 49115
* 15333 49362
= 49363 0
+ 0 49120
+ 57 49365
+ 49360 49366
+ 8 49122
+ 57 49368
+ 49362 49369
= 49370 0
+ 49111 49366
+ 57 49372
+ 49115 49369
+ 57 49374
= 49375 234
= 49374 0
+ 48908 49366
+ 0 49378
+ 749 49369
+ 8 49380
= 49381 11
= 49380 0
+ 48908 49365
+ 57 49384
+ 749 49368
+ 57 49386
= 49387 234
= 49386 0
spec 49144 49120 49145
subst 49389 49138 48920 49149 49390
refl 49385
law 49392
subst 49388 49384 48920 49391 49393
spec 48980 49365 48987
subst 49383 49385 48948 49394 49395
refl 49379
law 49397
subst 49382 49378 48948 49396 49398
spec 49151 49366 49152
subst 49377 49379 48949 49399 49400
subst 49377 48949 48922 48950 49401
refl 49373
law 49403
subst 49376 49372 48922 49402 49404
+ 49362 0
+ 57 49150
= 49406 49407
spec 14956 49111 14957
spec 49408 49366 49409
subst 49371 49373 48923 49405 49410
* 57 49360
* 234 49360
+ 49412 49413
* 57 49362
* 12649 49362
+ 49415 49416
= 49417 0
+ 49360 49413
+ 49362 49416
= 49420 49406
= 49416 0
+ 0 48916
+ 49360 49423
+ 8 48933
+ 49362 49425
= 49426 0
+ 49111 49423
+ 57 49428
+ 49115 49425
+ 57 49430
= 49431 234
= 49430 0
+ 48908 49423
+ 0 49434
+ 749 49425
+ 8 49436
= 49437 11
spec 49144 48916 49145
refl 49435
law 49440
subst 49438 49434 49120 49439 49441
spec 49151 49423 49152
subst 49433 49435 49365 49442 49443
refl 49429
law 49445
subst 49432 49428 49365 49444 49446
spec 49408 49423 49409
subst 49427 49429 49366 49447 49448
* 0 49360
+ 49412 49450
* 8 49362
+ 49415 49452
= 49453 0
+ 49360 49450
+ 49362 49452
= 49456 49406
= 49452 0
+ 58 49193
+ 45871 49195
= 49460 0
+ 0 49193
+ 8 49195
= 49463 11
refl 49462
law 49465
subst 49464 49193 48916 49202 49466
+ 0 49195
= 49460 49468
refl 49459
law 49470
subst 49469 58 0 45931 49471
subst 49461 49462 49423 49467 49472
spec 45938 49111 45939
subst 49458 49459 49423 49473 49474
refl 49455
law 49476
subst 49457 49450 49423 49475 49477
+ 0 49452
= 49453 49479
= 49415 0
+ 15716 49234
+ 15716 49236
= 49483 0
+ 57 49234
+ 57 49236
= 49486 234
refl 49485
law 49488
subst 49487 49234 49111 49262 49489
= 49483 49266
refl 49482
law 49492
subst 49491 15716 57 15727 49493
subst 49484 49485 49360 49490 49494
spec 15734 49111 15740
subst 49481 49482 49360 49495 49496
refl 49451
law 49498
subst 49480 49412 49360 49497 49499
subst 49454 49455 49424 49478 49500
spec 14060 49360 49289
subst 49422 49451 49424 49501 49502
subst 49422 49424 49366 49449 49503
refl 49419
law 49505
subst 49421 49413 49366 49504 49506
+ 0 49416
= 49417 49508
refl 49414
law 49510
subst 49509 49412 49360 49497 49511
subst 49418 49419 49367 49507 49512
* 15333 0
+ 61 14058
= 49514 49515
spec 14061 234 14062
spec 49516 49360 49517
subst 49364 49414 49367 49513 49518
subst 49364 49367 48923 49411 49519
* 199 0
s 49521
* 14951 49522
* 15333 48913
= 49524 49514
= 48913 0
+ 49111 57
+ 49115 57
= 49528 0
+ 57 48908
+ 0 49530
spec 24460 48908 24462
+ 48908 57
+ 0 49533
+ 749 57
+ 8 49535
= 49536 11
= 48978 49313
spec 18 48908 4454
spec 49538 57 49539
refl 49534
law 49541
subst 49537 49533 49530 49540 49542
spec 49151 57 49152
subst 49529 49534 49531 49543 49544
subst 49529 49531 49360 49532 49545
s 49111
= 0 49528
+ 49111 1
s 49549
+ 49115 1
s 49551
= 49552 199
add0 49111
law 49554
refl 49550
law 49556
subst 49553 49549 49111 49555 49557
addS 49111 1
law 49559
subst 49529 49550 49547 49558 49560
refl 49527
law 49562
subst 49548 49527 49547 49561 49563
= 48913 199
= 48912 0
* 234 0
* 12649 8
= 49568 0
+ 61 48908
+ 447 749
= 49571 49313
refl 49570
law 49573
subst 49572 61 0 10760 49574
spec 14060 0 49289
subst 49569 49570 49111 49575 49576
= 48912 70
refl 49521
law 49579
subst 49578 199 234 24815 49580
subst 49566 49567 49111 49577 49581
refl 49522
law 49583
subst 49565 49521 49111 49582 49584
subst 49526 49547 49527 49564 49585
subst 49526 49527 49360 49546 49586
refl 49523
law 49588
subst 49525 49522 49360 49587 49589
* 0 48913
= 48914 49591
s 199
= 37947 0
+ 234 57
+ 12649 57
= 49596 0
spec 14955 57 24762
subst 49597 24837 14951 24841 49598
s 234
= 0 49596
+ 234 1
s 49602
+ 12649 1
s 49604
= 49605 199
add0 234
law 49607
refl 49603
law 49609
subst 49606 49602 234 49608 49610
addS 234 1
law 49612
subst 49597 49603 49600 49611 49613
refl 49595
law 49615
subst 49601 49595 49600 49614 49616
= 37947 199
refl 49593
law 49619
subst 49618 199 234 24815 49620
subst 49594 49600 49595 49617 49621
subst 49594 49595 14951 49599 49622
* 49593 49522
refl 49624
law 49625
subst 49592 49593 14951 49623 49626
subst 48915 49523 49361 49590 49627
subst 48915 49361 48923 49520 49628
subst 48915 48923 48926 49359 49629
subst 48911 199 8 37791 49630
mp 48904 48905 49631
intro 49632
mp 48901 4454 49633
intro 49634
gen 49635
mp 202 42044 49636
intro 49637
dne 49638
intro 49639
gen 49640
mp 757 48895 49641
intro 49642
imp 1777 734
imp 264 49644
all 49645
imp 49646 738
imp 49647 95
imp 49648 95
imp 264 49649
imp 49650 95
imp 49651 95
all 49652
imp 49653 95
imp 746 49654
all 49655
imp 1621 734
imp 264 49657
all 49658
imp 49659 206
imp 49660 95
imp 49661 95
imp 264 49662
imp 49663 95
imp 49664 95
all 49665
imp 49666 95
ind 746
= 65 174
imp 49669 95
all 49670
imp 49671 95
imp 1621 49672
imp 264 49673
all 49674
imp 108 95
imp 49675 49676
imp 49677 95
imp 49678 95
imp 521 49679
imp 49680 95
spec 49665 199 4454
mp 521 4454 48186
spec 37927 1 40802
mp 264 49684 4454
mp 1621 49685 4454
mp 1816 37919 49686
intro 49687
dne 49688
intro 49689
intro 49690
gen 49691
mp 49675 4454 49692
mp 108 49693 45212
intro 49694
mp 49678 49683 49695
intro 49696
mp 49681 49682 49697
intro 49698
mp 49667 49668 49699
imp 38086 734
imp 264 49701
all 49702
imp 49703 37818
imp 49704 95
imp 49705 95
imp 264 49706
imp 49707 95
imp 49708 95
all 49709
imp 49710 95
* 8 174
= 234 49712
imp 49713 95
all 49714
imp 49715 95
* 20 297
= 65 49717
imp 49718 95
all 49719
imp 49720 95
imp 1777 49721
imp 264 49722
all 49723
= 119 49712
imp 49725 95
all 49726
imp 49727 95
imp 49728 95
imp 49724 49729
imp 49730 95
imp 49731 95
imp 49716 49732
imp 49733 95
spec 49709 24819 4454
spec 701 9 42393
mp 264 49736 4454
mp 1773 49737 38120
mp 49716 4454 49738
= 0 174
imp 49740 95
= 76 118
imp 49742 95
all 49743
imp 49744 95
= 76 154
imp 49746 95
all 49747
imp 49748 95
imp 49745 49749
spec 715 0 4454
spec 714 8 49751
spec 49750 174 49752
imp 772 820
imp 264 49754
spec 49755 0 4454
mp 264 49756 4454
spec 717 20 9500
spec 215 174 47516
mp 1777 49759 4454
mp 49741 49760 4454
mp 367 49758 49761
mp 730 49757 49762
mp 734 49753 49763
mp 49721 4454 49764
intro 49765
= 70 49712
spec 49719 8 4454
= 4472 49717
subst 2415 0 174 4454 14115
* 0 297
= 355 49771
spec 72 174 4454
spec 49772 8 49773
subst 49769 174 0 49770 49774
mp 49767 49768 49775
intro 49776
mp 49721 4454 49777
intro 49778
mp 49741 49766 49779
intro 49780
dne 49781
intro 49782
intro 49783
gen 49784
mp 49724 4454 49785
= 11 49712
imp 49787 95
all 49788
imp 49789 95
spec 33503 0 33504
spec 39666 24819 49791
mp 127 49792 4454
spec 725 0 4454
spec 724 9 49794
mp 1773 49795 38120
mp 49790 49793 49796
mp 49728 49786 49797
intro 49798
mp 49731 49739 49799
intro 49800
mp 49734 49735 49801
intro 49802
intro 49803
mp 127 4454 4454
intro 49805
intro 49806
mp 739 4454 49807
intro 49808
dne 49809
mp 127 49804 49810
intro 49811
mp 737 4454 4454
intro 49813
intro 49814
mp 739 4454 49815
intro 49816
dne 49817
mp 737 49812 49818
intro 49819
mp 740 4454 4454
intro 49821
intro 49822
mp 742 4454 49823
intro 49824
dne 49825
mp 740 49820 49826
intro 49827
mp 742 4454 44577
intro 49829
dne 49830
mp 264 49828 49831
intro 49832
mp 743 49833 4454
mp 49711 4454 49834
intro 49835
gen 49836
mp 745 4454 49837
intro 49838
dne 49839
intro 49840
gen 49841
mp 49656 49700 49842
gen 49843
mp 748 49643 49844
intro 49845
+ 23979 0
= 49847 75
imp 49848 95
all 49849
imp 49850 95
= 28 23979
imp 49852 95
all 49853
imp 49854 95
= 119 23981
imp 49856 95
all 49857
imp 49858 95
= 33426 8
imp 49860 95
all 49861
imp 49862 95
imp 49863 127
imp 49859 49864
spec 39667 45871 39668
spec 49865 65 49866
= 8 45871
spec 16793 45871 16794
= 0 23979
refl 45871
law 49871
subst 49870 45871 8 42548 49872
mp 49868 49869 49873
mp 49855 49867 49874
= 33426 154
imp 49876 95
all 49877
imp 49878 95
imp 264 49879
imp 39922 49880
all 39928
= 8899 154
imp 49883 95
all 49884
imp 49885 95
imp 114 49886
imp 12108 49887
all 49888
all 49889
spec 163 8 4454
spec 49890 8 49891
spec 49882 57 49892
spec 49881 0 49893
mp 44608 49894 44610
mp 264 49895 4454
mp 49851 49875 49896
intro 49897
gen 49898
gen 49899
mp 726 49846 49900
intro 49901
= 17183 4205
imp 49903 95
all 49904
imp 49905 95
= 14008 21
imp 49907 95
all 49908
imp 49909 95
imp 49910 9679
all 49911
spec 172 8 4454
spec 49912 0 49913
spec 170 57 49914
= 175 4205
imp 49916 95
all 49917
imp 49918 95
= 17183 174
imp 49920 95
all 49921
imp 49922 95
= 17188 297
imp 49924 95
all 49925
imp 49926 95
imp 16816 17192
imp 49927 49928
+ 14815 0
= 49930 20
imp 49931 95
all 49932
imp 49933 95
= 49930 8
imp 49935 95
all 49936
imp 49937 95
imp 114 49938
imp 49934 49939
all 49940
spec 131 4205 4454
spec 49941 9 49942
spec 49929 14089 49943
= 4205 9
imp 17197 17192
spec 116 4205 4454
spec 49946 9 49947
refl 9
law 49949
subst 49740 9 12649 36329 49950
subst 17197 12649 9 49951 15086
mp 49945 49948 49952
mp 49923 49944 49953
= 10 4205
imp 49955 95
all 49956
imp 49957 95
= 298 174
imp 49959 95
all 49960
imp 49961 95
imp 192 16816
imp 49962 49963
spec 42312 199 42313
spec 49964 14089 49965
mp 179 49966 4454
= 199 14089
spec 38739 14089 38740
subst 24801 14089 234 24800 24813
subst 24798 234 14089 49970 24815
mp 49968 49969 49971
mp 49958 49967 49972
mp 49919 49954 49973
mp 49906 49915 49974
intro 49975
gen 49976
gen 49977
mp 719 49902 49978
intro 49979
= 1981 243
imp 49981 95
all 49982
imp 49983 95
* 118 70
= 49985 75
spec 49982 70 4454
* 133 1817
= 49988 0
* 704 8
* 313 20
= 49991 4472
refl 49990
law 49993
subst 49992 704 20 4454 49994
= 0 49991
spec 36670 8 42738
subst 49996 49990 49985 49997 49994
subst 49989 49990 75 49995 49998
mp 49986 49987 49999
intro 50000
mp 49984 4454 50001
intro 50002
gen 50003
mp 707 4454 50004
intro 50005
dne 50006
intro 50007
gen 50008
gen 50009
gen 50010
mp 716 49980 50011
intro 50012
+ 15716 0
= 50014 75
imp 50015 95
all 50016
imp 50017 95
= 234 15716
imp 50019 95
all 50020
imp 50021 95
= 50014 8
imp 50023 95
all 50024
imp 50025 95
imp 50026 264
imp 50022 50027
spec 37928 15716 37929
spec 50028 65 50029
= 57 15716
imp 10981 264
spec 116 57 4454
spec 50032 15716 50033
= 0 15716
refl 15716
law 50036
subst 50035 15716 57 15727 50037
mp 50031 50034 50038
mp 50022 50030 50039
= 50014 154
imp 50041 95
all 50042
imp 50043 95
imp 264 50044
imp 238 50045
= 25553 313
imp 50047 95
all 50048
imp 50049 95
imp 114 50050
imp 768 50051
all 50052
spec 45442 8 45443
spec 50053 57 50054
spec 50046 0 50055
mp 695 50056 4454
mp 264 50057 4454
mp 50018 50040 50058
intro 50059
intro 50060
gen 50061
gen 50062
mp 703 50013 50063
intro 50064
= 275 1921
imp 50066 95
all 50067
imp 50068 95
+ 1926 133
= 20 50070
imp 50071 95
all 50072
imp 50073 95
imp 50074 95
imp 50069 50075
imp 50076 95
imp 50077 95
imp 1918 50078
imp 50079 95
imp 50080 95
imp 461 50081
imp 50082 95
imp 50083 95
all 50084
imp 50085 95
imp 50086 95
all 50087
imp 50088 95
imp 1946 110
imp 50089 50090
all 50091
all 50092
imp 689 50093
all 50094
= 275 448
imp 50096 95
all 50097
imp 50098 95
+ 453 133
= 20 50100
imp 50101 95
all 50102
imp 50103 95
imp 50104 95
imp 50099 50105
imp 50106 95
imp 50107 95
imp 1647 50108
imp 50109 95
imp 50110 95
imp 461 50111
imp 50112 95
imp 50113 95
all 50114
imp 50115 95
imp 50116 95
all 50117
imp 50118 95
imp 1658 110
imp 50119 50120
all 50121
all 50122
ind 689
imp 37849 514
spec 516 20 4454
spec 50125 0 50126
mp 1658 50127 4454
subst 2415 0 57 50128 14115
spec 50125 8 50126
mp 50119 50130 4454
subst 320 57 0 50129 50131
intro 50132
intro 50133
gen 50134
gen 50135
mp 50123 50124 50136
= 20 11281
imp 50138 95
imp 37451 50139
imp 50140 95
imp 50141 95
all 50142
imp 41121 32464
imp 50144 95
imp 50145 95
imp 461 50146
imp 50147 95
imp 50148 95
all 50149
imp 50150 95
imp 50151 95
all 50152
imp 50153 95
imp 50154 42374
imp 50155 95
imp 50156 95
all 50157
imp 50158 95
imp 37347 50159
imp 37493 587
imp 50161 95
imp 50162 95
imp 461 50163
imp 50164 95
imp 50165 95
all 50166
imp 50167 95
imp 50168 95
all 50169
imp 50170 95
imp 37431 42604
imp 50172 95
imp 50173 95
all 50174
imp 50175 95
imp 50171 50176
all 50177
spec 660 118 4454
spec 50178 20 50179
spec 50160 8 50180
mp 50089 50181 4454
= 20 36297
imp 50183 95
imp 50154 50184
imp 50185 95
imp 50186 95
all 50187
imp 41155 33097
imp 50189 95
imp 50190 95
imp 461 50191
imp 50192 95
imp 50193 95
all 50194
imp 50195 95
imp 50196 95
all 50197
imp 50198 95
imp 50199 42604
imp 50200 95
imp 50201 95
all 50202
imp 50203 95
imp 37387 50204
spec 42633 118 42634
spec 50205 8 50206
mp 37323 50207 4454
= 45738 0
mp 50183 4454 4454
intro 50210
intro 50211
mp 50185 4454 50212
intro 50213
dne 50214
subst 1245 20 36297 50215 30741
= 45738 36335
imp 41121 39723
imp 50218 95
imp 50219 95
imp 461 50220
imp 50221 95
imp 50222 95
all 50223
imp 50224 95
imp 50225 95
all 50226
imp 50227 95
= 1495 8919
imp 50229 95
all 50230
imp 50231 95
+ 8924 276
= 20 50233
imp 50234 95
all 50235
imp 50236 95
imp 50237 95
imp 50232 50238
imp 50239 95
imp 50240 95
imp 41155 50241
imp 50242 95
imp 50243 95
imp 461 50244
imp 50245 95
imp 50246 95
all 50247
imp 50248 95
imp 50249 95
all 50250
imp 50251 95
imp 50199 320
imp 50252 50253
imp 41519 110
imp 41197 50255
all 50256
spec 50257 8 4454
spec 50254 0 50258
= 118 1189
imp 50260 95
imp 50228 50261
mp 50228 4454 4454
intro 50263
intro 50264
mp 50262 4454 50265
intro 50266
dne 50267
mp 50228 50259 50268
mp 50154 4454 4454
intro 50270
intro 50271
mp 50185 4454 50272
intro 50273
dne 50274
mp 50154 50269 50275
refl 1189
law 50277
subst 50217 8 0 50276 50278
subst 50209 36297 20 50216 50279
mp 50260 4454 4454
intro 50281
intro 50282
mp 50262 4454 50283
intro 50284
dne 50285
subst 10965 1189 20 50280 50286
mp 31428 4454 50287
intro 50288
gen 50289
mp 50188 50208 50290
intro 50291
dne 50292
mp 40 4454 50293
intro 50294
gen 50295
mp 50143 50182 50296
intro 50297
dne 50298
intro 50299
intro 50300
gen 50301
gen 50302
intro 50303
gen 50304
mp 50095 50137 50305
gen 50306
mp 691 50065 50307
intro 50308
imp 50143 95
= 118 36297
imp 50311 95
imp 50154 50312
imp 50313 95
imp 50314 95
all 50315
imp 50316 95
s 13787
= 10 50318
imp 50319 95
all 50320
imp 50321 95
* 0 50318
+ 50323 8
= 118 50324
imp 50325 95
all 50326
imp 50327 95
imp 50328 95
imp 50322 50329
imp 50330 95
imp 50331 95
all 50332
imp 43200 95
all 50334
imp 50335 95
all 50336
spec 544 8 4454
spec 50337 0 50338
spec 542 118 50339
= 133 36335
imp 50341 95
imp 50199 50342
imp 50343 95
imp 50344 95
all 50345
imp 50346 95
spec 50345 0 4454
= 133 454
imp 50349 95
all 50350
imp 50351 95
imp 50352 95
imp 452 50353
imp 50354 95
= 466 389
imp 50356 95
all 50357
imp 50358 95
imp 50359 95
imp 387 50360
imp 50361 95
= 466 1114
imp 50363 95
all 50364
imp 50365 95
imp 50366 95
imp 1113 50367
imp 50368 95
imp 50362 50369
imp 1369 50370
all 50371
all 50372
= 175 1374
imp 50374 95
all 50375
imp 50376 95
+ 1379 20
= 133 50378
imp 50379 95
all 50380
imp 50381 95
imp 50382 95
imp 50377 50383
imp 50384 95
imp 50385 95
imp 50373 50386
imp 50387 95
imp 50388 95
imp 50355 50389
imp 50390 95
imp 50391 95
all 50392
imp 50393 95
spec 50152 20 4454
= 446 31652
imp 50396 95
all 50397
imp 50398 95
+ 43268 57
= 118 50400
imp 50401 95
all 50402
imp 50403 95
imp 50404 95
imp 50399 50405
imp 50406 95
* 470 133
s 50408
= 606 50409
imp 50410 95
all 50411
imp 50412 95
* 0 50409
+ 50414 604
= 276 50415
imp 50416 95
all 50417
imp 50418 95
imp 50419 95
imp 50413 50420
imp 50421 95
imp 1050 50422
imp 602 50423
all 50424
all 50425
imp 50426 50332
imp 50427 95
imp 50428 95
imp 50407 50429
imp 50430 95
spec 50392 8 4454
mp 50407 4454 4454
= 298 2091
imp 50434 95
all 50435
imp 50436 95
* 1778 276
s 50438
= 1109 50439
imp 50440 95
all 50441
imp 50442 95
* 0 50439
+ 50444 1107
= 466 50445
imp 50446 95
all 50447
imp 50448 95
imp 50449 95
imp 50443 50450
imp 50451 95
imp 43996 50452
imp 50437 50453
* 470 466
s 50455
= 1450 50456
imp 50457 95
all 50458
imp 50459 95
* 0 50456
+ 50461 1448
= 551 50462
imp 50463 95
all 50464
imp 50465 95
imp 50466 95
imp 50460 50467
imp 50468 95
imp 907 50469
imp 33129 50470
all 50471
spec 50472 8 4454
spec 50454 0 50473
= 2643 1911
imp 50475 95
all 50476
imp 50477 95
imp 31236 16816
imp 40563 50479
spec 42312 466 42313
spec 50480 546 50481
mp 602 50482 4454
spec 108 466 4454
mp 50478 50483 50484
mp 1915 50474 50485
mp 1050 50486 4454
intro 50487
intro 50488
gen 50489
gen 50490
mp 50426 4454 50491
mp 50331 50492 4454
intro 50493
mp 50428 50433 50494
intro 50495
mp 50431 50432 50496
intro 50497
mp 50394 50395 50498
intro 50499
mp 50154 4454 50500
* 1919 20
s 50502
= 469 50503
imp 50504 95
all 50505
imp 50506 95
* 0 50503
+ 50508 467
= 118 50509
imp 50510 95
all 50511
imp 50512 95
imp 50513 95
imp 50507 50514
imp 50515 95
= 275 50503
imp 50517 95
all 50518
imp 50519 95
+ 50508 133
= 118 50521
imp 50522 95
all 50523
imp 50524 95
imp 50525 95
imp 50520 50526
imp 50527 95
* 33052 118
s 50529
= 1495 50530
imp 50531 95
all 50532
imp 50533 95
* 0 50530
+ 50535 276
= 133 50536
imp 50537 95
all 50538
imp 50539 95
imp 50540 95
imp 50534 50541
imp 50542 95
= 10 50530
imp 50544 95
all 50545
imp 50546 95
+ 50535 8
= 133 50548
imp 50549 95
all 50550
imp 50551 95
imp 50552 95
imp 50547 50553
imp 50554 95
imp 50555 10965
imp 50543 50556
* 33133 133
s 50558
= 175 50559
imp 50560 95
all 50561
imp 50562 95
* 0 50559
+ 50564 20
= 276 50565
imp 50566 95
all 50567
imp 50568 95
imp 50569 95
imp 50563 50570
imp 50571 95
= 10 50559
imp 50573 95
all 50574
imp 50575 95
+ 50564 8
= 276 50577
imp 50578 95
all 50579
imp 50580 95
imp 50581 95
imp 50576 50582
imp 50583 95
imp 50584 110
imp 50572 50585
all 50586
imp 43996 110
imp 43984 50588
all 50589
all 50590
= 551 418
imp 50592 95
all 50593
imp 50594 95
imp 50595 95
imp 416 50596
imp 50597 95
= 551 430
imp 50599 95
all 50600
imp 50601 95
imp 50602 95
imp 429 50603
imp 50604 95
imp 50605 110
imp 50598 50606
all 50607
all 50608
all 50609
spec 443 20 4454
spec 50610 8 50611
spec 50591 274 50612
spec 50587 118 50613
spec 50557 36297 50614
mp 50528 50615 4454
= 2153 546
imp 50617 95
all 50618
imp 50619 95
* 546 118
s 50621
= 10 50622
imp 50623 95
all 50624
imp 50625 95
* 0 50622
+ 50627 8
= 133 50628
imp 50629 95
all 50630
imp 50631 95
imp 50632 95
imp 50626 50633
imp 50634 95
= 554 50530
imp 50636 95
all 50637
imp 50638 95
+ 50535 552
= 133 50640
imp 50641 95
all 50642
imp 50643 95
imp 50644 95
imp 50639 50645
imp 50646 95
imp 50635 50647
imp 50620 50648
imp 1915 50423
all 50650
spec 50651 133 4454
spec 50649 0 50652
spec 98 274 4454
mp 33125 50653 50654
mp 50331 50655 4454
mp 50516 50616 50656
mp 50311 50501 50657
intro 50658
mp 50314 50348 50659
intro 50660
mp 50347 4454 50661
intro 50662
gen 50663
mp 50333 50340 50664
intro 50665
dne 50666
intro 50667
mp 586 4454 4454
intro 50669
intro 50670
mp 588 4454 50671
intro 50672
dne 50673
mp 586 50668 50674
intro 50675
mp 570 4454 4454
intro 50677
intro 50678
mp 588 4454 50679
intro 50680
dne 50681
mp 570 50676 50682
intro 50683
mp 589 4454 4454
intro 50685
intro 50686
mp 591 4454 50687
intro 50688
dne 50689
mp 589 50684 50690
intro 50691
mp 591 4454 43886
intro 50693
dne 50694
mp 461 50692 50695
intro 50696
mp 592 50697 4454
mp 50317 4454 50698
intro 50699
gen 50700
mp 594 4454 50701
intro 50702
dne 50703
mp 50310 4454 50704
intro 50705
gen 50706
mp 597 4454 50707
intro 50708
dne 50709
intro 50710
gen 50711
gen 50712
gen 50713
mp 661 50309 50714
intro 50715
imp 405 95
all 50717
+ 855 8
= 50719 20
imp 50720 95
all 50721
imp 50722 95
imp 50723 95
imp 429 50724
imp 50725 95
imp 50726 95
all 50727
imp 50728 95
* 199 8
spec 533 50730 4454
spec 50729 20 50731
imp 437 95
all 50733
imp 50734 95
spec 50733 0 4454
= 50719 276
imp 50737 95
all 50738
imp 50739 95
imp 50740 95
imp 429 50741
imp 50742 95
imp 50743 437
* 785 0
+ 50745 8
= 50746 466
imp 50747 95
all 50748
imp 50749 95
imp 50750 95
imp 43069 50751
imp 50752 95
imp 50753 43078
all 50754
= 398 551
imp 50756 95
all 50757
imp 50758 95
imp 50759 95
imp 387 50760
imp 50761 95
= 551 389
imp 50763 95
all 50764
imp 50765 95
imp 50766 95
imp 387 50767
imp 50768 95
imp 50762 50769
all 50770
all 50771
spec 538 118 4454
spec 50772 20 50773
spec 50755 8 50774
spec 50744 0 50775
mp 405 50776 4454
mp 396 50736 50777
intro 50778
mp 50735 4454 50779
intro 50780
gen 50781
mp 50718 50732 50782
intro 50783
dne 50784
gen 50785
gen 50786
gen 50787
mp 545 50716 50788
intro 50789
mp 387 4454 4454
intro 50791
intro 50792
mp 404 4454 50793
intro 50794
dne 50795
mp 387 4454 50796
mp 402 4454 4454
intro 50798
intro 50799
mp 404 4454 50800
intro 50801
dne 50802
spec 420 0 4454
+ 45318 20
= 50805 45
= 855 417
spec 72 383 4454
spec 50807 0 50808
refl 398
law 50810
subst 50806 397 388 50809 50811
= 0 50805
subst 50813 398 133 4454 50811
subst 11214 398 389 50812 50814
mp 390 50804 50815
intro 50816
mp 422 4454 50817
intro 50818
gen 50819
mp 401 50803 50820
intro 50821
dne 50822
mp 393 50797 50823
intro 50824
intro 50825
gen 50826
gen 50827
gen 50828
gen 50829
mp 539 50790 50830
intro 50831
= 368 174
imp 50833 95
all 50834
imp 50835 95
imp 50836 95
imp 367 50837
imp 50838 95
imp 50839 95
all 50840
imp 50841 95
imp 532 50842
all 50843
= 42051 1
imp 50845 95
all 50846
imp 50847 95
imp 50848 95
imp 31375 50849
imp 50850 95
imp 50851 95
all 50852
imp 50853 95
ind 532
+ 64 1
= 50856 1
imp 50857 95
all 50858
imp 50859 95
imp 50860 95
imp 521 50861
imp 50862 95
spec 50852 1 4454
* 199 1
+ 50865 1
= 50866 1
spec 50858 1 4454
* 9 1
+ 50869 1
= 50870 0
mul0 199
law 50872
add0 50865
law 50874
subst 50871 50865 1 50873 50875
mp 50867 50868 50876
intro 50877
mp 50860 49683 50878
intro 50879
mp 50863 50864 50880
intro 50881
mp 50854 50855 50882
+ 285 8
= 50884 297
imp 50885 95
all 50886
imp 50887 95
imp 50888 95
imp 42066 50889
imp 50890 95
imp 50891 95
all 50892
imp 50893 95
mp 526 4454 4454
intro 50895
intro 50896
mp 528 4454 50897
intro 50898
dne 50899
+ 48345 8
= 50901 274
imp 50902 95
all 50903
imp 50904 95
imp 50905 95
imp 42081 50906
imp 50907 95
imp 50908 95
all 50909
imp 50910 95
= 9 297
imp 50912 95
= 43301 274
imp 50914 95
all 50915
imp 50916 95
+ 285 174
= 50918 297
imp 50919 95
all 50920
imp 50921 95
imp 50922 95
imp 50917 50923
imp 50924 95
spec 50909 9 4454
imp 12636 95
= 1779 8
imp 50928 95
all 50929
imp 50930 95
imp 50927 50931
imp 16816 50932
spec 216 9 4454
spec 50933 297 50934
mp 44616 50935 4454
mp 50913 50936 4454
mp 50917 4454 50937
+ 355 9
= 50939 174
spec 50920 0 4454
+ 282 174
= 50942 0
s 368
+ 282 20
s 50945
= 50946 199
refl 50944
law 50948
subst 50947 368 20 4454 50949
addS 355 8
law 50951
subst 50943 50944 174 50950 50952
mp 50940 50941 50953
intro 50954
mp 50922 50938 50955
intro 50956
mp 50925 50926 50957
intro 50958
mp 50911 4454 50959
intro 50960
+ 285 1
= 50962 297
imp 50963 95
all 50964
imp 50965 95
imp 50966 95
imp 45417 50967
imp 50968 95
spec 50909 1 4454
spec 521 118 4454
mp 45417 4454 50971
* 297 199
+ 50973 1
= 50974 174
spec 50964 199 4454
* 274 9
+ 50977 1
= 50978 0
+ 355 297
+ 282 274
= 50981 0
+ 70 0
+ 70 174
= 50983 50984
= 0 274
subst 49740 9 297 4454 49950
subst 50986 297 9 50987 40125
+ 64 9
refl 50989
law 50990
subst 50985 9 297 50988 50991
subst 50982 50939 174 50953 50992
mulS 297 0
law 50994
add0 50973
law 50996
subst 50979 50973 50980 50995 50997
subst 50979 50980 174 50993 50998
mp 50975 50976 50999
intro 51000
mp 50966 50972 51001
intro 51002
mp 50969 50970 51003
intro 51004
mp 50911 4454 51005
intro 51006
mp 50913 50961 51007
intro 51008
dne 51009
mp 50911 4454 51010
intro 51011
gen 51012
mp 525 50900 51013
intro 51014
dne 51015
intro 51016
mp 367 4454 4454
intro 51018
intro 51019
mp 528 4454 51020
intro 51021
dne 51022
mp 367 51017 51023
mp 50894 4454 51024
intro 51025
gen 51026
mp 531 4454 51027
intro 51028
dne 51029
intro 51030
gen 51031
mp 50844 50883 51032
gen 51033
mp 534 50832 51034
intro 51035
gen 41958
mp 522 51036 51037
intro 51038
= 275 31652
imp 51040 95
all 51041
imp 51042 95
+ 43268 133
= 118 51044
imp 51045 95
all 51046
imp 51047 95
imp 51048 95
imp 51043 51049
imp 51050 95
imp 43276 2433
imp 51051 51052
= 175 31596
imp 51054 95
all 51055
imp 51056 95
+ 43234 20
= 133 51058
imp 51059 95
all 51060
imp 51061 95
imp 51062 95
imp 51057 51063
imp 51064 95
= 10 31596
imp 51066 95
all 51067
imp 51068 95
+ 43234 8
= 133 51070
imp 51071 95
all 51072
imp 51073 95
imp 51074 95
imp 51069 51075
imp 51076 95
imp 51077 110
imp 51065 51078
all 51079
= 466 418
imp 51081 95
all 51082
imp 51083 95
imp 51084 95
imp 416 51085
imp 51086 95
= 466 430
imp 51088 95
all 51089
imp 51090 95
imp 51091 95
imp 429 51092
imp 51093 95
imp 51094 110
imp 51087 51095
all 51096
all 51097
all 51098
spec 443 8 4454
spec 51099 0 51100
spec 441 1 51101
spec 51080 20 51102
spec 51053 57 51103
mp 501 51104 4454
mp 461 51105 4454
intro 51106
mp 501 4454 4454
intro 51108
intro 51109
mp 503 4454 51110
intro 51111
dne 51112
mp 501 51107 51113
intro 51114
mp 489 4454 4454
intro 51116
intro 51117
mp 503 4454 51118
intro 51119
dne 51120
mp 489 51115 51121
intro 51122
mp 504 4454 4454
intro 51124
intro 51125
mp 506 4454 51126
intro 51127
dne 51128
mp 504 51123 51129
intro 51130
mp 506 4454 43886
intro 51132
dne 51133
mp 461 51131 51134
intro 51135
mp 507 51136 4454
mp 2677 4454 51137
intro 51138
gen 51139
mp 509 4454 51140
intro 51141
dne 51142
mp 2695 4454 51143
intro 51144
gen 51145
mp 512 4454 51146
intro 51147
dne 51148
intro 51149
gen 51150
gen 51151
mp 517 51039 51152
intro 51153
+ 855 20
= 51155 276
imp 51156 95
all 51157
imp 51158 95
imp 51159 95
imp 416 51160
imp 51161 95
+ 45468 118
= 51163 466
imp 51164 95
all 51165
imp 51166 95
imp 51167 95
imp 45299 51168
imp 51169 95
= 10 44688
imp 51171 95
all 51172
imp 51173 95
+ 45468 8
= 51175 466
imp 51176 95
all 51177
imp 51178 95
imp 51179 95
imp 51174 51180
imp 51181 95
imp 51182 320
imp 51170 51183
+ 45480 20
= 51185 551
imp 51186 95
all 51187
imp 51188 95
imp 51189 95
imp 44723 51190
imp 51191 95
= 10 44719
imp 51193 95
all 51194
imp 51195 95
+ 45480 8
= 51197 551
imp 51198 95
all 51199
imp 51200 95
imp 51201 95
imp 51196 51202
imp 51203 95
imp 51204 110
imp 51192 51205
all 51206
= 356 603
imp 51208 95
all 51209
imp 51210 95
imp 51211 95
imp 354 51212
imp 51213 95
= 368 603
imp 51215 95
all 51216
imp 51217 95
imp 51218 95
imp 367 51219
imp 51220 95
imp 51221 110
imp 51214 51222
all 51223
all 51224
spec 380 133 4454
spec 51225 382 51226
spec 51207 8 51227
spec 51184 0 51228
+ 44693 8
= 466 51230
imp 51231 95
all 51232
imp 51233 95
imp 51234 95
imp 51174 51235
imp 51236 95
imp 51237 51182
+ 45502 8
= 51239 551
imp 51240 95
all 51241
imp 51242 95
imp 51243 95
imp 898 51244
imp 51245 95
imp 907 51246
all 51247
= 603 389
imp 51249 95
all 51250
imp 51251 95
imp 51252 95
imp 387 51253
imp 51254 95
= 398 603
imp 51256 95
all 51257
imp 51258 95
imp 51259 95
imp 387 51260
imp 51261 95
imp 51255 51262
all 51263
all 51264
spec 409 133 4454
spec 51265 118 51266
spec 51248 20 51267
spec 51238 8 51268
mp 425 51269 4454
mp 51162 51229 51270
spec 51238 0 51268
mp 437 51272 4454
mp 50743 51271 51273
intro 51274
intro 51275
gen 51276
gen 51277
gen 51278
gen 51279
gen 51280
mp 444 51154 51281
intro 51282
mp 395 4454 50793
intro 51284
dne 51285
mp 387 4454 51286
spec 51157 0 4454
= 50805 0
subst 51289 389 133 45242 50812
mp 399 51288 51290
intro 51291
mp 51159 4454 51292
intro 51293
gen 51294
mp 392 45235 51295
intro 51296
dne 51297
mp 402 51287 51298
intro 51299
intro 51300
gen 51301
gen 51302
gen 51303
gen 51304
mp 410 51283 51305
intro 51306
imp 287 95
all 51308
= 283 50945
= 24484 13998
imp 51311 31448
= 36913 16
imp 51313 11951
all 51314
spec 49 118 4454
spec 51315 20 51316
spec 51312 282 51317
+ 13787 133
= 51319 0
+ 48345 118
+ 13787 118
= 51321 51322
spec 15819 0 15820
= 298 277
imp 51325 95
all 51326
imp 51327 95
= 275 546
imp 51329 95
all 51330
imp 51331 95
+ 623 118
= 51333 466
+ 48345 133
= 51335 466
imp 51336 210
imp 51334 51337
imp 51332 51338
= 1495 1911
imp 51340 95
all 51341
imp 51342 95
+ 1373 133
= 51344 551
* 546 0
+ 51346 276
= 51347 551
imp 51348 210
imp 51345 51349
imp 51343 51350
all 51351
= 2153 2091
imp 51353 95
all 51354
imp 51355 95
+ 32449 276
= 51357 603
* 1911 0
+ 51359 20
= 51360 603
imp 51361 210
imp 51358 51362
imp 51356 51363
all 51364
all 51365
= 275 2154
imp 51367 95
all 51368
imp 51369 95
+ 8918 118
= 51371 1026
* 2091 0
+ 51373 20
= 51374 1026
imp 51375 210
imp 51372 51376
imp 51370 51377
all 51378
all 51379
all 51380
= 283 1447
= 286 1447
imp 51383 210
imp 51382 51384
imp 281 51385
all 51386
all 51387
all 51388
all 51389
spec 295 276 4454
spec 51390 133 51391
spec 51381 20 51392
spec 51366 118 51393
spec 51352 0 51394
spec 51339 8 51395
mp 51328 51396 4454
mp 287 51397 4454
mp 284 51398 4454
mp 114 51324 51399
= 1495 546
imp 51401 95
all 51402
imp 51403 95
= 51319 466
= 51321 466
imp 51406 730
imp 51405 51407
imp 51404 51408
= 2153 1911
imp 51410 95
all 51411
imp 51412 95
+ 1373 276
= 51414 551
+ 51346 133
= 51416 551
imp 51417 210
imp 51415 51418
imp 51413 51419
all 51420
= 5329 2091
imp 51422 95
all 51423
imp 51424 95
+ 32449 466
= 51426 603
imp 51427 51362
imp 51425 51428
all 51429
all 51430
spec 51381 118 51392
spec 51431 20 51432
spec 51421 8 51433
spec 51409 0 51434
mp 281 51435 4454
mp 284 51436 4454
mp 287 51437 4454
mp 210 51400 51438
subst 1264 8 0 51439 13921
subst 2415 0 8 51440 14115
refl 50945
law 51442
subst 51323 8 0 51441 51443
= 0 51333
refl 286
law 51446
subst 51445 286 276 4454 51447
subst 23973 286 50945 51444 51448
subst 51320 276 50945 51449 4454
mp 51310 51318 51450
mp 31428 4454 51451
intro 51452
gen 51453
mp 51309 4454 51454
intro 51455
dne 51456
mp 40 4454 51457
intro 51458
gen 51459
mp 359 4454 51460
intro 51461
dne 51462
intro 51463
mp 372 4454 4454
intro 51465
intro 51466
mp 374 4454 51467
intro 51468
dne 51469
mp 372 51464 51470
intro 51471
mp 374 4454 51020
intro 51473
dne 51474
mp 367 51472 51475
intro 51476
mp 375 51477 4454
intro 51478
mp 360 4454 4454
intro 51480
intro 51481
mp 362 4454 51482
intro 51483
dne 51484
mp 360 51479 51485
intro 51486
intro 42097
intro 51488
mp 362 4454 51489
intro 51490
dne 51491
mp 354 51487 51492
intro 51493
mp 363 51494 4454
intro 51495
intro 51496
gen 51497
gen 51498
gen 51499
gen 51500
mp 381 51307 51501
intro 51502
mp 238 40502 25315
mp 768 36080 25365
imp 31428 193
= 38983 466
imp 51507 95
imp 8885 51508
imp 51509 95
imp 31448 321
imp 51511 95
imp 51510 51512
imp 40536 51513
spec 40559 20 40613
spec 51514 0 51515
mp 40527 51516 4454
mp 2016 51517 4454
mp 51506 51518 41800
intro 51519
dne 51520
intro 51521
mp 2013 51522 36850
intro 51523
mp 312 51524 36855
intro 51525
mp 2016 51526 4454
mp 31428 4454 51527
intro 51528
gen 51529
mp 2018 51505 51530
intro 51531
dne 51532
intro 51533
mp 245 51534 40671
intro 51535
mp 242 51536 40679
intro 51537
mp 248 51538 4454
mp 40 4454 51539
intro 51540
gen 51541
mp 250 51504 51542
intro 51543
dne 51544
mp 110 4454 51545
intro 51546
mp 332 4454 4454
intro 51548
intro 51549
mp 343 4454 51550
intro 51551
dne 51552
mp 231 51553 4454
subst 2415 0 1 51554 14115
mp 233 4454 4454
intro 51556
intro 51557
mp 254 4454 51558
intro 51559
dne 51560
mp 231 51561 4454
subst 320 1 0 51555 51562
mp 110 4454 51563
intro 51564
mp 8743 51547 51565
intro 51566
dne 51567
intro 51568
intro 51569
gen 51570
gen 51571
gen 51572
gen 51573
mp 350 51503 51574
intro 51575
= 276 199
imp 51577 95
all 51578
spec 265 133 4454
imp 1524 264
imp 45417 51581
spec 37928 174 37929
spec 51582 133 51583
spec 41955 20 41956
mp 25308 51585 25310
mp 38080 51584 51586
intro 40626
intro 51588
mp 307 4454 51589
intro 51590
dne 51591
mp 302 51587 51592
mp 1425 51580 51593
imp 319 95
imp 23818 51595
imp 51596 95
* 199 133
+ 51598 118
= 51599 466
imp 51600 95
imp 5195 51601
imp 51602 95
* 199 20
+ 51604 8
= 51605 466
imp 51606 95
imp 179 51607
imp 51608 95
spec 31075 20 31076
+ 47302 20
= 51611 551
+ 64 133
= 51613 551
imp 51614 772
imp 51612 51615
imp 49962 51616
= 275 297
imp 51618 95
all 51619
imp 51620 95
+ 48427 118
= 51622 603
+ 12789 276
= 51624 603
imp 51625 210
imp 51623 51626
imp 51621 51627
all 51628
= 1495 274
imp 51630 95
all 51631
imp 51632 95
+ 38862 133
= 51634 1026
= 356 1026
imp 51636 210
imp 51635 51637
imp 51633 51638
all 51639
all 51640
= 283 2145
= 286 2145
imp 51643 210
imp 51642 51644
imp 281 51645
all 51646
all 51647
all 51648
all 51649
spec 295 466 4454
spec 51650 0 51651
spec 51389 8 51652
spec 51641 118 51653
spec 51629 20 51654
spec 51617 133 51655
mp 179 51656 4454
mp 51606 51657 4454
mp 51600 51658 4454
mp 12108 51610 51659
= 1495 174
imp 51661 95
all 51662
imp 51663 95
+ 45260 133
= 51665 551
+ 64 20
= 51667 551
imp 51668 31073
imp 51666 51669
imp 51664 51670
= 2153 297
imp 51672 95
all 51673
imp 51674 95
+ 48427 276
= 51676 603
+ 12789 118
= 51678 603
imp 51679 210
imp 51677 51680
imp 51675 51681
all 51682
= 5329 274
imp 51684 95
all 51685
imp 51686 95
+ 38862 466
= 51688 1026
imp 51689 51637
imp 51687 51690
all 51691
all 51692
spec 51389 118 51652
spec 51693 8 51694
spec 51683 133 51695
spec 51671 20 51696
mp 5195 51697 4454
mp 51600 51698 4454
mp 51606 51699 4454
mp 33447 51660 51700
mp 23818 4454 51701
+ 51598 8
= 51599 51703
= 24484 45
imp 51705 23818
spec 51315 8 51316
spec 51706 51598 51707
= 51665 0
= 51611 51667
subst 2800 133 20 51701 33548
refl 51605
law 51712
subst 51710 20 133 51711 51713
= 0 51611
subst 51715 51605 466 4454 51713
subst 30427 51605 51703 51714 51716
subst 51709 466 51703 51717 4454
mp 51704 51708 51718
mp 319 51702 51719
intro 51720
intro 51721
mp 51606 4454 4454
intro 51723
intro 51724
mp 51608 4454 51725
intro 51726
dne 51727
mp 51606 51722 51728
intro 51729
mp 179 4454 4454
intro 51731
intro 51732
mp 51608 4454 51733
intro 51734
dne 51735
mp 179 51730 51736
intro 51737
+ 650 20
= 51739 551
imp 51740 95
imp 16816 51741
imp 51742 95
subst 51743 276 199 4454 4454
mp 51609 51738 51744
intro 51745
mp 51600 4454 4454
intro 51747
intro 51748
mp 51602 4454 51749
intro 51750
dne 51751
mp 51600 51746 51752
intro 51753
mp 5195 4454 4454
intro 51755
intro 51756
mp 51602 4454 51757
intro 51758
dne 51759
mp 5195 51754 51760
intro 51761
+ 36297 133
= 51763 551
imp 51764 95
imp 24666 51765
imp 51766 95
subst 51767 276 199 4454 4454
mp 51603 51762 51768
mp 51597 4454 51769
intro 51770
gen 51771
mp 51579 51594 51772
intro 51773
dne 51774
intro 51775
intro 51776
gen 51777
gen 51778
gen 51779
gen 51780
gen 51781
gen 51782
mp 331 51576 51783
intro 51784
s 51319
+ 51786 0
= 51787 51319
imp 51788 95
all 51789
imp 51790 95
spec 187 283 4454
+ 51333 0
= 51793 51319
imp 51794 95
all 51795
imp 51796 95
= 51787 51333
imp 51798 95
all 51799
imp 51800 95
+ 50621 276
s 51802
+ 51803 0
+ 39095 133
= 51804 51805
imp 51806 95
all 51807
imp 51808 95
+ 51805 0
= 51810 8
imp 51811 95
all 51812
imp 51813 95
= 51804 8
imp 51815 95
all 51816
imp 51817 95
imp 51814 51818
imp 51809 51819
* 1911 133
+ 51821 466
s 51822
+ 51823 0
= 51824 20
imp 51825 95
all 51826
imp 51827 95
= 51824 8
imp 51829 95
all 51830
imp 51831 95
imp 114 51832
imp 51828 51833
all 51834
s 283
spec 131 51836 4454
spec 51835 286 51837
spec 51820 283 51838
+ 13787 277
+ 51840 0
= 51841 51333
imp 51842 95
all 51843
imp 51844 95
= 51787 51840
imp 51846 95
all 51847
imp 51848 95
+ 50621 546
= 51804 51850
imp 51851 95
all 51852
imp 51853 95
+ 51850 0
= 51855 8
imp 51856 95
all 51857
imp 51858 95
imp 51859 51818
imp 51854 51860
spec 51835 50981 51837
spec 51861 286 51862
+ 13787 274
+ 51864 0
= 51865 51840
imp 51866 95
all 51867
imp 51868 95
= 51787 51864
imp 51870 95
all 51871
imp 51872 95
+ 50621 277
= 51804 51874
imp 51875 95
all 51876
imp 51877 95
+ 51874 0
= 51879 8
imp 51880 95
all 51881
imp 51882 95
imp 51883 51818
imp 51878 51884
+ 282 297
spec 51835 51886 51837
spec 51885 50981 51887
= 51836 51886
= 51786 0
imp 51890 51818
spec 116 51836 4454
spec 51891 51886 51892
= 0 51864
addS 282 118
law 51895
refl 51886
law 51897
subst 51894 51886 51836 51896 51898
mp 51889 51893 51899
mp 51873 51888 51900
= 13788 13787
imp 51902 95
all 51903
imp 51904 95
+ 50621 0
= 51906 50621
imp 51907 95
all 51908
imp 51909 95
+ 50621 8
= 51879 51911
imp 51912 95
all 51913
imp 51914 95
imp 24666 51915
imp 51910 51916
+ 51821 0
= 51918 51821
imp 51919 95
all 51920
imp 51921 95
+ 51821 20
+ 51923 0
+ 51821 8
= 51924 51925
imp 51926 95
all 51927
imp 51928 95
imp 114 51929
imp 51922 51930
all 51931
+ 43748 0
= 51933 118
imp 51934 95
all 51935
imp 51936 95
+ 43748 20
+ 51938 0
= 51939 141
imp 51940 95
all 51941
imp 51942 95
imp 114 51943
imp 51937 51944
all 51945
all 51946
spec 150 282 4454
spec 51947 282 51948
spec 51932 297 51949
spec 51917 274 51950
spec 98 282 4454
mp 51905 51951 51952
mp 281 51953 4454
mp 51869 51901 51954
mp 51849 51863 51955
+ 623 0
= 51957 51333
imp 51958 95
all 51959
imp 51960 95
= 51841 623
imp 51962 95
all 51963
imp 51964 95
= 51855 39095
imp 51966 95
all 51967
imp 51968 95
= 39096 8
imp 51970 95
all 51971
imp 51972 95
imp 51973 51859
imp 51969 51974
+ 51821 1911
+ 51976 0
= 51977 20
imp 51978 95
all 51979
imp 51980 95
= 51977 8
imp 51982 95
all 51983
imp 51984 95
imp 114 51985
imp 51981 51986
all 51987
spec 131 50981 4454
spec 51988 285 51989
spec 51975 286 51990
* 277 174
+ 51992 0
= 51993 623
imp 51994 95
all 51995
imp 51996 95
= 51841 51992
imp 51998 95
all 51999
imp 52000 95
* 546 297
= 51855 52002
imp 52003 95
all 52004
imp 52005 95
+ 52002 0
= 52007 8
imp 52008 95
all 52009
imp 52010 95
imp 52011 51859
imp 52006 52012
spec 51988 50977 51989
spec 52013 285 52014
= 50981 50977
= 51840 0
imp 52017 51859
spec 116 50981 4454
spec 52018 50977 52019
= 0 51992
mulS 274 8
law 52022
refl 50977
law 52024
subst 52021 50977 50981 52023 52025
mp 52016 52020 52026
mp 52001 52015 52027
= 52007 1373
imp 52029 95
all 52030
imp 52031 95
imp 16816 52032
imp 50620 52033
= 5329 1911
imp 52035 95
all 52036
imp 52037 95
= 39109 32449
imp 52039 95
all 52040
imp 52041 95
imp 114 52042
imp 52038 52043
all 52044
= 2092 118
imp 52046 95
all 52047
imp 52048 95
* 2091 20
+ 52050 0
= 52051 154
imp 52052 95
all 52053
imp 52054 95
imp 114 52055
imp 52049 52056
all 52057
all 52058
spec 163 274 4454
spec 52059 274 52060
spec 52045 9 52061
spec 52034 0 52062
mp 33125 52063 50654
mp 192 52064 4454
mp 51997 52028 52065
mp 51965 51991 52066
= 286 286
spec 51959 20 4454
mp 52068 52069 51447
intro 52070
mp 51961 52067 52071
mp 51845 51956 52072
mp 51801 51839 52073
= 286 283
= 51333 0
imp 52076 51814
spec 116 286 4454
spec 52077 283 52078
= 0 51319
refl 283
law 52081
subst 52080 283 276 4454 52082
subst 52076 276 283 52083 4454
mp 52075 52079 52084
mp 51797 52074 52085
mp 51791 51792 52086
intro 52087
mp 192 52088 40057
intro 52089
dne 52090
intro 52091
intro 52092
intro 52093
gen 52094
gen 52095
gen 52096
gen 52097
gen 52098
gen 52099
mp 296 51785 52100
intro 52101
imp 2415 95
spec 215 8 47516
imp 738 730
spec 212 8 4454
spec 52105 0 52106
mp 206 52107 4454
mp 210 52104 52108
spec 16793 0 16794
subst 2415 0 8 4454 14115
mp 110 52110 52111
mp 114 4454 52112
intro 52113
mp 52103 52109 52114
intro 52115
gen 52116
gen 52117
mp 273 52102 52118
intro 52119
mp 198 37747 41934
intro 52121
gen 52122
mp 266 52120 52123
intro 52124
mp 233 4454 41965
spec 249 0 4454
mp 230 52127 4454
intro 52128
intro 52129
mp 252 52126 52130
intro 52131
intro 52132
gen 52133
gen 52134
gen 52135
gen 52136
mp 260 52125 52137
intro 52138
spec 42312 0 42313
spec 31397 8 52140
spec 43578 0 43579
mp 114 52142 4454
mp 193 52143 4454
mp 192 52141 52144
mp 210 52145 4454
mp 42294 42295 52146
intro 52147
dne 52148
intro 52149
intro 52150
gen 52151
gen 52152
mp 221 52139 52153
intro 52154
spec 1570 0 4454
+ 274 8
= 52157 0
= 0 139
refl 141
law 52160
subst 52159 141 20 4454 52161
subst 1245 20 141 52162 30741
= 52157 134
+ 118 199
+ 133 9
= 0 52166
= 52166 0
+ 133 12649
= 52169 0
+ 57 12055
= 52171 234
spec 24485 0 24486
refl 13986
law 52174
subst 52172 119 13998 52173 52175
+ 133 234
+ 57 134
= 52177 52178
spec 46249 57 46250
spec 52179 0 52180
subst 52170 13986 24457 52176 52181
= 52166 134
refl 52165
law 52184
subst 52183 199 234 24815 52185
subst 52168 13985 24457 52182 52186
subst 52167 52165 24457 52187 52185
+ 10015 0
+ 10966 8
= 52190 0
+ 10966 0
= 52192 52178
spec 14956 118 14957
spec 52193 0 52194
subst 52191 13986 24457 52176 52195
= 52157 16
refl 298
law 52198
subst 52197 297 10015 24502 52199
subst 52158 52189 24457 52196 52200
subst 52158 24457 52165 52188 52201
subst 52164 199 8 37791 52202
subst 52158 141 20 52163 52203
mp 1517 52156 52204
intro 52205
mp 1572 4454 52206
intro 52207
gen 52208
mp 202 37748 52209
intro 52210
dne 52211
mp 1520 4454 52212
intro 52213
= 118 119
subst 52215 1 0 37863 42583
subst 2433 28 8 4454 52216
mp 40 4454 52217
intro 52218
dne 52219
mp 1520 4454 52220
intro 52221
mp 198 52214 52222
intro 52223
dne 52224
mp 1520 4454 52225
intro 52226
gen 52227
mp 113 4454 52228
intro 52229
dne 52230
intro 52231
intro 52232
gen 52233
gen 52234
mp 217 52155 52235
intro 52236
= 11 174
imp 52238 95
all 52239
imp 52240 95
imp 1303 52241
all 52242
imp 212 52243
all 52244
imp 103 95
imp 52246 1621
all 52247
ind 212
mp 103 4454 9522
intro 52250
dne 52251
intro 52252
gen 52253
mp 52248 52249 52254
= 28 297
imp 52256 95
all 52257
imp 52258 95
spec 181 0 4454
spec 180 20 52260
imp 37818 772
spec 52262 0 4454
spec 27627 0 27628
mp 127 52264 4454
subst 1524 199 8 37791 52265
mp 1520 4454 52266
intro 52267
mp 738 52263 52268
mp 730 52261 52269
subst 38086 199 8 37791 52270
mp 52259 4454 52271
intro 52272
gen 52273
mp 202 37748 52274
intro 52275
dne 52276
mp 52241 4454 52277
intro 52278
spec 103 9 4454
subst 1777 1 0 37863 52280
mp 52241 4454 52281
intro 52282
mp 198 52279 52283
intro 52284
dne 52285
intro 52286
gen 52287
intro 52288
gen 52289
mp 52245 52255 52290
mp 213 52237 52291
intro 52292
= 199 1
imp 52294 95
= 9 199
imp 52296 95
all 52297
imp 52298 95
imp 52295 52299
imp 204 52300
all 52301
imp 1638 95
= 1 199
imp 52304 95
all 52305
imp 52306 95
imp 52303 52307
ind 204
mp 1638 4454 5636
intro 52310
dne 52311
intro 52312
mp 52308 52309 52313
= 199 199
spec 52297 0 4454
refl 199
law 52317
mp 52315 52316 52318
intro 52319
intro 52320
intro 52321
gen 52322
mp 52302 52314 52323
mp 205 52293 52324
intro 52325
mp 192 52141 4454
spec 116 0 4454
spec 115 8 52328
subst 1264 8 0 4454 13921
mp 2415 52329 52330
mp 210 52327 52331
mp 42294 42295 52332
intro 52333
intro 52334
gen 52335
gen 52336
mp 196 52326 52337
intro 52338
nz 0
law 52340
+ 8 199
= 52342 10677
+ 0 9
= 52344 2
imp 52345 1768
= 36333 16
= 174 8
imp 52347 52348
all 52349
spec 49 199 4454
spec 52350 1 52351
spec 52346 8 52352
+ 20 9
= 52354 0
= 0 11035
refl 10677
law 52357
subst 52356 10677 8 10679 52358
subst 48200 8 10677 52359 4454
+ 20 12649
= 52361 0
spec 15058 0 15064
subst 52362 14954 48197 48207 52363
= 52354 28
refl 52342
law 52366
subst 52365 199 234 24815 52367
subst 52355 24459 48197 52364 52368
subst 52355 48197 10 48215 52369
subst 52355 10 10677 52360 52370
mp 52343 52353 52371
mp 52294 52341 52372
mp 95 4454 52373
intro 52374
gen 52375
mp 185 4454 52376
intro 52377
dne 52378
intro 52379
gen 52380
mp 188 52339 52381
intro 52382
spec 49960 0 4454
= 40304 199
= 0 141
refl 28
law 52387
subst 52386 28 8 4454 52388
subst 1264 8 28 52389 13921
= 40304 0
+ 57 45
s 28
= 0 40305
= 40305 0
+ 45 57
+ 8 118
+ 52397 57
= 52398 0
+ 0 10770
spec 24460 20 24462
+ 0 4143
+ 8 4156
= 52403 11
refl 52402
law 52405
subst 52404 4143 10770 14001 52406
+ 52397 0
= 52408 15060
spec 25 20 24476
spec 52409 57 52410
subst 52399 52402 52400 52407 52411
subst 52399 52400 52392 52401 52412
s 45
= 0 52398
+ 45 1
s 52416
+ 52397 1
s 52418
= 52419 199
add0 45
law 52421
refl 52417
law 52423
subst 52420 52416 45 52422 52424
addS 45 1
law 52426
subst 52399 52417 52414 52425 52427
refl 52396
law 52429
subst 52415 52396 52414 52428 52430
= 40305 199
spec 13999 0 14000
refl 52393
law 52434
subst 52432 28 45 52433 52435
subst 52395 52414 52396 52431 52436
subst 52395 52396 52392 52413 52437
subst 52394 52393 52392 52438 52435
+ 10015 8
= 52440 0
+ 57 141
= 52442 234
refl 15057
law 52444
subst 52443 28 45 52433 52445
= 52189 13986
spec 14956 20 14957
spec 52447 0 52448
subst 52441 15057 52392 52446 52449
= 40304 16
refl 175
law 52452
subst 52451 174 10770 42811 52453
subst 52391 15674 52392 52450 52454
subst 52391 52392 52393 52439 52455
subst 52385 28 8 52390 52456
mp 176 52384 52457
intro 52458
mp 49962 4454 52459
intro 52460
gen 52461
mp 113 4454 52462
intro 52463
dne 52464
intro 52465
gen 52466
gen 52467
mp 182 52383 52468
intro 52469
spec 136 0 4454
+ 119 8
= 52472 21
= 14008 119
= 12055 118
imp 52474 52475
= 16779 11
= 11952 8
imp 52477 52478
all 52479
spec 43 119 4454
spec 52480 20 52481
spec 52476 8 52482
+ 12055 20
= 52484 0
+ 0 52397
+ 139 8
= 0 52487
= 52487 0
+ 42779 8
= 52490 0
+ 8 13998
spec 35 118 46111
+ 20 12055
= 52494 28
refl 15060
law 52496
subst 52495 119 13998 52173 52497
+ 42779 0
+ 20 134
= 52499 52500
spec 15094 118 15095
spec 52501 0 52502
subst 52491 15060 52492 52498 52503
subst 52491 52492 52486 52493 52504
= 52487 16
spec 24485 8 24486
refl 165
law 52508
subst 52506 141 52397 52507 52509
subst 52489 52408 52486 52505 52510
subst 52488 165 52486 52511 52509
+ 13998 8
+ 24535 20
= 52514 0
+ 0 141
+ 8 139
= 52517 11
refl 52516
law 52519
subst 52518 141 52397 52507 52520
spec 24552 8 24553
subst 52515 52516 52486 52521 52522
= 52484 45
refl 52472
law 52525
subst 52524 119 13998 52173 52526
subst 52485 52513 52486 52523 52527
subst 52485 52486 165 52512 52528
subst 52485 165 21 4454 52529
mp 52473 52483 52530
mp 120 52471 52531
intro 52532
mp 138 4454 52533
intro 52534
gen 52535
mp 168 4454 52536
intro 52537
dne 52538
intro 52539
gen 52540
gen 52541
gen 52542
mp 173 52470 52543
intro 52544
= 38983 152
imp 52546 95
all 52547
imp 52548 95
= 38994 1145
imp 52550 95
all 52551
imp 52552 95
+ 1659 1981
+ 1145 52554
= 52555 152
spec 52551 52554 4454
+ 36641 70
+ 35889 52558
= 52559 650
= 0 45686
refl 860
law 52562
subst 52561 860 133 4454 52563
subst 2800 133 860 52564 33548
* 45686 8
+ 36641 52566
+ 35889 52567
* 45686 0
= 52568 52569
= 0 12055
refl 119
law 52572
subst 52571 119 20 4454 52573
subst 1245 20 119 52574 30741
= 52568 0
+ 1659 1076
+ 36297 52577
+ 70 52578
* 860 119
* 45686 12055
= 0 52581
= 52581 0
+ 8 276
* 52584 13998
+ 20 466
* 52586 24535
= 52587 0
+ 70 1659
+ 36297 1076
+ 52589 52590
+ 1817 36641
+ 467 37270
+ 52592 52593
= 52594 0
+ 1659 52590
+ 70 52596
+ 36641 52593
+ 1817 52598
= 52599 25073
+ 36641 23222
+ 467 36714
= 52601 52602
spec 48617 36297 48618
spec 52603 1076 52604
refl 52597
law 52606
subst 52600 52596 52578 52605 52607
+ 52592 0
+ 1817 36714
= 52609 52610
spec 46551 1659 46552
spec 52611 52590 52612
subst 52595 52597 52579 52608 52613
* 8 13998
* 276 13998
+ 52615 52616
* 20 24535
* 466 24535
+ 52618 52619
= 52620 0
+ 52589 52616
+ 52592 52619
= 52623 52609
= 52619 0
+ 1999 1145
+ 35928 35889
= 52627 0
+ 36297 1145
+ 467 35889
= 52630 23222
refl 52629
law 52632
subst 52631 1145 1076 37091 52633
= 52627 37095
refl 52626
law 52636
subst 52635 1999 36297 36338 52637
subst 52628 52629 52590 52634 52638
spec 36708 118 36709
subst 52625 52626 52590 52639 52640
refl 52622
law 52642
subst 52624 52616 52590 52641 52643
+ 0 52619
= 52620 52645
= 52618 0
+ 65 1659
+ 75 36641
= 52649 36642
refl 52648
law 52651
subst 52650 65 70 47715 52652
spec 45887 0 45888
spec 78 118 52654
subst 52647 52648 52589 52653 52655
refl 52617
law 52657
subst 52646 52615 52589 52656 52658
subst 52621 52622 52591 52644 52659
* 52586 0
+ 76 1997
= 52661 52662
* 141 0
+ 704 65
= 52664 52665
all 52666
spec 86 8 4454
spec 52667 276 52668
spec 52663 13998 52669
subst 52588 52617 52591 52660 52670
subst 52588 52591 52579 52614 52671
* 52584 119
* 52586 12055
= 52674 52661
refl 52673
law 52676
subst 52675 119 13998 52173 52677
* 0 12055
= 52581 52679
spec 36502 8 36503
refl 52580
law 52682
subst 52680 860 52584 52681 52683
subst 52583 52673 52585 52678 52684
subst 52583 52585 52579 52672 52685
subst 52582 52580 52579 52686 52683
+ 36297 1659
+ 70 52688
+ 1076 52689
+ 467 36641
+ 1817 52691
+ 37270 52692
= 52693 0
+ 1076 52688
+ 70 52695
+ 37270 52691
+ 1817 52697
= 52698 25073
= 52697 0
+ 1076 1659
+ 36297 52701
+ 37270 36641
+ 467 52703
= 52704 23222
+ 37270 0
+ 0 37270
= 52706 52707
spec 18 1076 4454
spec 52708 1659 52709
refl 52702
law 52711
subst 52705 52701 52577 52710 52712
+ 37270 23222
+ 467 52706
= 52714 52715
+ 43039 11
+ 43039 0
+ 8 52718
= 52717 52719
all 52720
spec 37 1076 4454
spec 52721 36297 52722
spec 52716 1659 52723
subst 52700 52702 52578 52713 52724
refl 52696
law 52726
subst 52699 52695 52578 52725 52727
+ 37270 25073
+ 1817 52706
= 52729 52730
spec 52721 70 52722
spec 52731 52688 52732
subst 52694 52696 52579 52728 52733
* 860 0
+ 1659 52735
+ 1076 52736
+ 37270 52567
= 52738 52706
= 52567 0
+ 70 36297
+ 1659 52741
+ 1817 467
+ 36641 52743
= 52744 0
+ 1659 36297
+ 70 52746
+ 36641 467
+ 1817 52748
= 52749 25073
spec 38901 36297 38902
refl 52747
law 52752
subst 52750 52746 52688 52751 52753
+ 36641 25073
= 52755 52610
spec 48617 70 48618
spec 52756 36297 52757
subst 52745 52747 52689 52754 52758
= 52567 36714
= 52566 0
* 52584 0
* 52586 8
= 52763 0
+ 65 1999
+ 75 35928
= 52766 0
+ 70 1999
+ 1817 35928
= 52769 25073
refl 52768
law 52771
subst 52770 1999 36297 36338 52772
= 52766 36514
refl 52765
law 52775
subst 52774 65 70 47715 52776
subst 52767 52768 52741 52773 52777
spec 52663 0 52669
subst 52764 52765 52741 52778 52779
= 52566 70
refl 52735
law 52782
subst 52781 860 52584 52681 52783
subst 52761 52762 52741 52780 52784
refl 52736
law 52786
subst 52760 52735 52741 52785 52787
subst 52740 52742 52689 52759 52788
refl 52737
law 52790
subst 52739 52736 52689 52789 52791
+ 0 52567
= 52568 52793
+ 1145 52736
refl 52795
law 52796
subst 52794 1145 1076 37091 52797
subst 52576 52737 52690 52792 52798
subst 52576 52690 52579 52734 52799
subst 52576 52579 52580 52687 52800
subst 52570 119 20 52575 52801
subst 52560 860 133 52565 52802
mp 52556 52557 52803
intro 52804
mp 52553 4454 52805
intro 52806
gen 52807
mp 122 4454 52808
intro 52809
dne 52810
mp 52549 4454 52811
intro 52812
gen 52813
mp 137 4454 52814
intro 52815
dne 52816
intro 52817
intro 52818
gen 52819
gen 52820
gen 52821
gen 52822
mp 164 52545 52823
intro 52824
+ 40273 0
= 52826 139
imp 52827 95
all 52828
imp 52829 95
+ 1148 0
= 52831 40273
imp 52832 95
all 52833
imp 52834 95
+ 40273 11
= 52836 139
spec 52833 11 4454
+ 1148 21
= 52839 13998
+ 45686 0
= 52839 52841
= 52839 0
+ 8 42818
+ 0 52844
+ 860 119
+ 45686 12055
= 0 52847
= 52847 0
+ 52584 13998
+ 52586 24535
= 52851 0
+ 0 42818
+ 8 52853
spec 35 42818 46111
+ 276 13998
+ 8 52856
+ 466 24535
+ 20 52858
= 52859 28
= 52858 0
+ 0 40273
+ 8 1148
= 52863 11
spec 36502 118 36503
refl 52862
law 52866
subst 52864 40273 42818 52865 52867
+ 551 11
+ 8 2643
= 52869 52870
all 52871
spec 37 276 4454
spec 52872 0 52873
spec 37008 118 52874
subst 52861 52862 52853 52868 52875
refl 52857
law 52877
subst 52860 52856 52853 52876 52878
+ 52586 0
+ 20 2648
= 52880 52881
spec 15094 276 15095
spec 52882 13998 52883
subst 52852 52857 52854 52879 52884
subst 52852 52854 52845 52855 52885
+ 52584 119
+ 52586 12055
= 52888 52880
refl 52887
law 52890
subst 52889 119 13998 52173 52891
+ 0 12055
= 52847 52893
refl 52846
law 52895
subst 52894 860 52584 52681 52896
subst 52849 52887 52850 52892 52897
subst 52849 52850 52845 52886 52898
subst 52848 52846 52845 52899 52896
+ 42818 16
+ 133 466
+ 52902 37251
= 52903 0
+ 0 52584
+ 118 52905
+ 8 52586
+ 133 52907
= 52908 0
+ 118 52584
+ 0 52910
+ 133 52586
+ 8 52912
= 52913 11
+ 133 28
= 52915 52500
spec 46249 8 46250
spec 52916 276 52917
refl 52911
law 52919
subst 52914 52910 52844 52918 52920
spec 13990 52584 46257
subst 52909 52911 52845 52921 52922
+ 276 16
+ 118 52924
+ 466 37251
+ 133 52926
= 52927 134
= 52926 0
+ 0 860
+ 8 45686
= 52931 11
refl 52930
law 52933
subst 52932 860 52584 52681 52934
spec 37008 8 52874
subst 52929 52930 52905 52935 52936
refl 52925
law 52938
subst 52928 52924 52905 52937 52939
+ 52902 0
+ 133 2648
= 52941 52942
+ 860 0
= 52944 46246
all 52945
spec 26 118 4454
spec 52946 276 52947
spec 52943 16 52948
subst 52904 52925 52906 52940 52949
subst 52904 52906 52845 52923 52950
+ 42818 11
+ 52902 21
= 52953 52941
refl 52952
law 52955
subst 52954 11 16 46058 52956
+ 0 21
= 52839 52958
refl 52836
law 52960
subst 52959 40273 42818 52865 52961
subst 52843 52952 52901 52957 52962
subst 52843 52901 52845 52951 52963
subst 52843 52845 52846 52900 52964
subst 52842 119 20 52575 52965
subst 52840 860 133 52565 52966
mp 52837 52838 52967
intro 52968
mp 52835 4454 52969
intro 52970
gen 52971
mp 122 4454 52972
intro 52973
dne 52974
mp 52830 4454 52975
intro 52976
gen 52977
mp 137 4454 52978
intro 52979
dne 52980
intro 52981
intro 52982
gen 52983
gen 52984
gen 52985
gen 52986
mp 151 52825 52987
intro 52988
= 13988 20
spec 12106 11 4454
+ 276 21
= 52992 0
= 52992 16
= 0 11952
subst 52995 12055 118 4454 44263
subst 3269 118 12055 52996 13971
+ 0 24535
+ 11952 8
= 0 52999
= 52999 0
+ 44426 8
= 53002 0
+ 8 24484
spec 35 133 46111
+ 20 860
= 53006 28
spec 36914 0 36915
refl 13989
law 53009
subst 53007 134 24484 53008 53010
+ 44426 0
+ 20 1439
= 53012 53013
spec 15094 133 15095
spec 53014 0 53015
subst 53003 13989 53004 53011 53016
subst 53003 53004 52998 53005 53017
= 52999 16
spec 36914 8 36915
refl 14008
law 53021
subst 53019 12055 24535 53020 53022
subst 53001 24551 52998 53018 53023
subst 53000 14008 52998 53024 53022
+ 133 16
+ 276 37251
= 53027 0
+ 8 11952
= 53029 11
refl 52893
law 53031
subst 53030 12055 24535 53020 53032
spec 37009 0 37010
spec 46248 8 53034
subst 53028 52893 52998 53033 53035
= 52992 1439
refl 13988
law 53038
subst 53037 11 16 46058 53039
subst 52993 53026 52998 53036 53040
subst 52993 52998 14008 53025 53041
subst 52994 12055 118 52997 53042
subst 52993 119 20 52575 53043
mp 52990 52991 53044
intro 53045
mp 12108 4454 53046
intro 53047
gen 53048
mp 122 4454 53049
intro 53050
dne 53051
mp 9679 4454 53052
intro 53053
gen 53054
mp 122 4454 53055
intro 53056
dne 53057
intro 53058
intro 53059
gen 53060
gen 53061
gen 53062
mp 132 52989 53063
intro 53064
= 10677 0
spec 112 1 4454
= 11035 0
subst 53068 8 0 4454 10679
mp 53066 53067 53069
intro 53070
intro 53071
gen 53072
gen 53073
mp 117 53065 53074
intro 53075
= 14089 199
spec 106 57 4454
= 0 9
subst 53079 199 234 24815 52318
subst 24802 234 199 53080 24800
mp 53077 53078 53081
intro 53082
gen 53083
mp 109 53076 53084
intro 53085
spec 101 0 4454
mp 6 53087 37233
intro 53088
gen 53089
mp 104 53086 53090
intro 53091
spec 96 1 4454
mp 3 53093 10737
intro 53094
gen 53095
mp 99 53092 53096
intro 53097
* 75 199
* 8 199
* 20 53100
= 53099 53101
imp 90 53102
all 53103
* 65 1
* 8 51
= 53105 53106
ind 90
* 75 1
= 53109 0
= 13925 76
= 0 37634
mul0 0
law 53113
refl 51
law 53115
subst 53112 51 1 53114 53116
refl 37634
law 53118
subst 53111 1 51 53117 53119
= 0 13925
subst 53121 37634 1 37646 53119
subst 2637 37634 53106 53120 53122
mul0 65
law 53124
subst 53110 1 53106 53123 53125
mp 53107 53108 53126
* 243 9
= 53128 0
+ 88 75
* 243 8
+ 53131 243
= 53132 0
+ 89 75
+ 48837 243
= 53135 0
+ 65 8
* 20 53137
+ 75 20
* 118 53139
= 53140 704
= 0 1585
mulS 8 0
law 53143
refl 53100
law 53145
subst 53142 53100 53137 53144 53146
refl 53138
law 53148
subst 53141 53137 53100 53147 53149
= 0 53140
* 118 226
+ 48837 704
= 53152 53153
spec 24003 65 24004
spec 53154 8 53155
subst 53151 53138 53134 53156 53149
subst 53136 53138 53101 53150 53157
= 53132 25162
refl 53130
law 53160
subst 53159 88 89 4454 53161
subst 53133 53134 53101 53158 53162
mulS 75 0
law 53164
subst 53129 53130 53101 53163 53165
intro 53166
gen 53167
mp 53104 53127 53168
gen 53169
gen 53170
mp 93 53098 53171
intro 53172
* 1954 8
= 53174 0
* 0 21
* 8 1954
= 53177 0
+ 4472 70
+ 1659 1817
= 53180 0
+ 76 70
+ 154 1817
= 53183 333
spec 72 0 4454
spec 71 8 53185
refl 53182
law 53187
subst 53184 70 65 53186 53188
= 53180 24996
spec 71 20 53185
refl 53179
law 53192
subst 53190 4472 76 53191 53193
subst 53181 53182 83 53189 53194
* 8 119
+ 1659 65
= 53196 53197
spec 79 20 45923
spec 53198 8 53199
subst 53178 53179 83 53195 53200
* 1954 0
* 0 1954
= 53202 53203
spec 72 21 4454
spec 53204 0 53205
subst 53175 53176 83 53201 53206
gen 53207
gen 53208
gen 53209
mp 87 53173 53210
intro 53211
* 20 52342
* 20 199
+ 75 53214
= 53213 53215
imp 78 53216
all 53217
* 8 2
+ 65 37634
= 53219 53220
ind 78
* 20 10677
= 53223 0
= 75 0
+ 65 1
+ 75 1
= 53227 226
refl 53226
law 53229
subst 53228 1 37634 53122 53230
= 0 53227
add0 65
law 53233
subst 53232 53226 65 53234 53230
subst 53225 53226 53220 53231 53235
= 53223 76
refl 53219
law 53238
subst 53237 2 0 10737 53239
subst 53224 65 53220 53236 53240
mp 53221 53222 53241
* 118 52354
= 53243 0
* 20 12
s 21
* 118 53246
= 53247 0
+ 74 20
* 118 21
+ 53250 118
= 53251 0
+ 77 20
+ 243 154
+ 53254 118
= 53255 0
+ 76 20
+ 75 53257
+ 154 118
+ 243 53259
= 53260 244
* 118 9
= 0 53262
mulS 20 0
law 53264
refl 53214
law 53266
subst 53263 53214 53257 53265 53267
refl 53258
law 53269
subst 53261 53257 53214 53268 53270
+ 53254 0
+ 243 333
= 53272 53273
+ 40523 0
+ 303 11
= 53275 53276
all 53277
spec 26 75 4454
spec 53278 76 53279
spec 53274 20 53280
subst 53256 53258 53215 53271 53281
= 53251 13998
refl 53249
law 53284
subst 53283 74 77 4454 53285
subst 53252 53253 53215 53282 53286
mulS 20 11
law 53288
subst 53248 53249 53215 53287 53289
= 53243 704
addS 8 0
law 53292
refl 53213
law 53294
subst 53291 52342 12 53293 53295
subst 53244 53245 53215 53290 53296
intro 53297
gen 53298
mp 53218 53242 53299
gen 53300
gen 53301
mp 81 53212 53302
intro 53303
= 53100 50730
imp 71 53305
all 53306
= 51 54
ind 71
= 37634 0
= 0 9769
refl 54
law 53312
subst 53311 54 1 10723 53313
subst 53310 1 54 53314 53114
mp 53308 53309 53315
= 1585 0
= 53139 0
+ 70 8
* 9 20
= 0 53320
spec 68 0 4454
spec 67 8 53322
refl 50730
law 53324
subst 53321 50730 53319 53323 53325
= 53139 45
refl 53137
law 53328
subst 53327 65 70 4454 53329
subst 53318 53319 50730 53326 53330
subst 53317 53137 50730 53331 53144
intro 53332
gen 53333
mp 53307 53316 53334
gen 53335
mp 73 53304 53336
intro 53337
* 9 199
+ 53100 199
= 53339 53340
imp 67 53341
all 53342
+ 51 1
= 50865 53344
ind 67
= 50869 0
= 0 37635
add0 51
law 53349
refl 53344
law 53351
subst 53348 53344 51 53350 53352
subst 2637 51 53344 53353 53117
subst 53347 1 53344 53354 50873
mp 53345 53346 53355
* 174 9
= 53357 0
+ 48427 174
= 53359 0
+ 66 9
+ 75 8
+ 53362 174
= 53363 0
+ 66 8
s 53365
+ 53362 20
s 53367
= 53368 0
+ 53137 0
s 53370
+ 53139 8
s 53372
= 53373 0
+ 53137 199
+ 53139 9
= 53376 52344
refl 53375
law 53378
subst 53377 53137 53100 53147 53379
= 0 53376
addS 53137 0
law 53382
subst 53381 53375 53371 53383 53379
subst 53374 53375 53340 53380 53384
= 53368 199
+ 53362 0
+ 226 8
= 53387 53388
+ 843 0
+ 244 8
= 53390 53391
all 53392
spec 32 65 4454
spec 53393 0 53394
spec 53389 8 53395
refl 53366
law 53397
subst 53386 53365 53370 53396 53398
subst 53369 53371 53340 53385 53399
addS 66 8
law 53401
subst 53364 53366 53340 53400 53402
= 53359 36333
subst 53404 64 66 4454 50991
subst 53360 53361 53340 53403 53405
mulS 9 0
law 53407
subst 53358 50989 53340 53406 53408
intro 53409
gen 53410
mp 53343 53356 53411
gen 53412
mp 69 53338 53413
intro 53414
* 57 199
= 53416 199
imp 62 53417
all 53418
* 57 1
= 53420 1
ind 62
mul0 57
law 53423
mp 53421 53422 53424
* 57 9
= 53426 0
= 15909 0
s 11187
s 15913
= 53430 0
subst 38744 61 0 4454 38746
= 53430 199
add0 61
law 53434
refl 53429
law 53436
subst 53433 11187 61 53435 53437
subst 53431 38735 199 53432 53438
addS 61 1
law 53440
subst 53428 53429 199 53439 53441
mulS 57 0
law 53443
subst 53427 15977 199 53442 53444
intro 53445
gen 53446
mp 53419 53425 53447
mp 63 53415 53448
intro 53449
= 45871 0
+ 51 0
+ 37634 8
= 53453 0
= 53453 16
refl 53452
law 53456
subst 53455 51 1 53114 53457
subst 53454 5 0 37233 53458
mulS 0 1
law 53460
subst 53451 53452 0 53459 53461
gen 53462
mp 60 53450 53463
intro 53464
* 1 199
= 53466 1
imp 55 53467
all 53468
* 1 1
= 53470 1
ind 55
mul0 1
law 53473
mp 53471 53472 53474
* 1 9
= 53476 0
= 16053 0
add0 54
law 53479
subst 53478 54 1 4454 53480
mulS 1 0
law 53482
subst 53477 10255 1 53481 53483
intro 53484
gen 53485
mp 53469 53475 53486
mp 56 53465 53487
intro 53488
gen 53114
mp 53 53489 53490
intro 53491
= 119 28
imp 53493 31428
= 134 11
imp 53495 4594
all 53496
spec 43 20 4454
spec 53497 8 53498
spec 53494 0 53499
= 141 0
= 52397 0
spec 17 8 24799
subst 53502 16 11 53503 4454
subst 53501 45 11 53504 52433
mp 39 53500 53505
intro 53506
gen 53507
gen 53508
gen 53509
mp 50 53492 53510
intro 53511
+ 20 199
= 53513 52342
imp 53514 40
imp 41 53515
all 53516
= 10677 2
imp 53518 110
ind 41
subst 53068 2 0 10737 4454
subst 320 10677 0 53521 52359
intro 53522
mp 53519 53520 53523
= 52393 12
inj 28 11
law 53526
+ 118 9
= 53528 0
subst 53529 52342 12 53293 4454
= 0 53528
addS 20 0
law 53532
refl 53513
law 53534
subst 53531 53513 52393 53533 53535
subst 52395 53513 12 53530 53536
mp 53525 53527 53537
mp 39 4454 53538
intro 53539
intro 53540
gen 53541
mp 53517 53524 53542
gen 53543
gen 53544
mp 44 53512 53545
intro 53546
+ 118 21
= 53548 0
+ 1954 8
= 53550 0
+ 37251 0
+ 37252 0
= 53553 46472
spec 15094 20 15095
spec 53554 0 53555
= 53550 16
spec 13999 8 14000
refl 22
law 53559
subst 53557 21 37251 53558 53560
subst 53551 53552 34 53556 53561
= 0 53550
+ 1954 0
= 53564 46471
spec 14010 8 14011
spec 53565 0 53566
subst 53563 22 23 53567 53560
subst 53549 22 34 53562 53568
gen 53569
gen 53570
gen 53571
mp 38 53547 53572
intro 53573
+ 20 16
+ 141 20
= 0 53576
spec 14010 0 14011
spec 15093 8 53578
refl 29
law 53580
subst 53577 29 53575 53579 53581
= 53548 119
refl 23
law 53584
subst 53583 11 16 46058 53585
subst 53549 53575 29 53582 53586
subst 53551 23 29 53587 53567
gen 53588
gen 53589
gen 53590
mp 33 53574 53591
intro 53592
+ 21 199
+ 20 52342
= 53594 53595
imp 24 53596
all 53597
+ 11 1
+ 8 2
= 53599 53600
ind 24
+ 21 1
= 53603 0
= 21 28
= 0 10677
refl 2
law 53607
subst 53606 2 0 10737 53608
refl 11
law 53610
subst 53605 0 2 53609 53611
add0 11
law 53613
subst 53604 11 53600 53612 53614
mp 53601 53602 53615
+ 1954 9
= 53617 0
s 22
s 53550
= 53620 0
s 23
s 53548
= 53623 0
+ 20 12
+ 118 53246
= 53626 119
= 0 52354
subst 53628 52342 12 53293 52367
refl 53625
law 53630
subst 53627 12 52342 53629 53631
= 0 53626
addS 20 11
law 53634
subst 53633 53625 53622 53635 53631
subst 53624 53625 53595 53632 53636
= 53620 199
refl 53619
law 53639
subst 53638 22 23 4454 53640
subst 53621 53622 53595 53637 53641
addS 21 0
law 53643
subst 53618 53619 53595 53642 53644
intro 53645
gen 53646
mp 53598 53616 53647
gen 53648
gen 53649
mp 27 53593 53650
intro 53651
= 52342 48192
imp 17 53653
all 53654
= 2 5
ind 17
= 0 10671
refl 5
law 53659
subst 53658 5 0 37233 53660
subst 53066 0 5 53661 10737
mp 53656 53657 53662
= 53246 0
s 16
= 0 48195
spec 14 0 4454
spec 13 8 53667
subst 53666 48192 53665 53668 48220
= 53246 199
refl 12
law 53671
subst 53670 11 16 4454 53672
subst 53664 53665 48192 53669 53673
subst 52355 12 48192 53674 53293
intro 53675
gen 53676
mp 53655 53663 53677
gen 53678
mp 19 53652 53679
intro 53680
+ 9 199
s 52342
= 53682 53683
imp 13 53684
all 53685
+ 199 1
= 53687 24803
ind 13
+ 9 1
= 53690 0
subst 52296 0 2 53609 52318
add0 199
law 53693
subst 53691 199 24803 53692 53694
mp 53688 53689 53695
+ 174 9
= 53697 0
s 10
s 48198
= 53700 0
s 12
s 53246
= 53703 199
refl 53702
law 53705
subst 53704 12 52342 53629 53706
= 53700 199
refl 53699
law 53709
subst 53708 10 12 4454 53710
subst 53701 53702 53683 53707 53711
addS 9 0
law 53713
subst 53698 53699 53683 53712 53714
intro 53715
gen 53716
mp 53686 53696 53717
gen 53718
mp 15 53681 53719
intro 53720
+ 1 199
= 53722 199
imp 6 53723
all 53724
ind 6
mp 10254 53726 10685
+ 1 9
= 53728 0
s 5
s 10671
= 53731 199
refl 53730
law 53733
subst 53732 5 0 4454 53734
addS 1 0
law 53736
subst 53729 53730 199 53735 53737
intro 53738
gen 53739
mp 53725 53727 53740
mp 7 53721 53741
intro 53742
gen 10737
mp 4 53743 53744"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 14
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
noncomputable def part18 := take Peanis.Theory.pa part17.rest 4
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 2
theorem result22 : part22.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part22.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part11.rest 14 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 4 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 2 result22 bodyOk)))))))))))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n5 = n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n4) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n5) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n6) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) → (((((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) → ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n4) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n5) + n10) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((((n3 * n6) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) → (((((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) → ((((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) → ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n1 = n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n1) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 * (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n2)) + n3) = (n0 * (Nat.succ (Nat.succ 0)))) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + 0)) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n2 = (Nat.succ n0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + 0) = n0) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ 0)) = n0) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ (Nat.succ 0)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ (Nat.succ 0))) = n0) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + 0) = n0) → (n0 = ((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n1)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ 0)) = n0) → ((n0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n1))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n1))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n3))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n4))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n0))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = n1))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n1))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = n0))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n4) + n10) = n0))))) → ((((n3 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n5) + n10) = n0))))) → ((((n3 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n6) + n10) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6))))) → (((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) ∧ (((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) ∧ (((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))))))))))))))))))))))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n3) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n4) + n10) = n0))))) → ((((n3 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n5) + n10) = 0))))) → ((((n3 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (((n3 * n6) + n10) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n4)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n7) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n8) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n9) = n6))))) → (((n4 = 0) → (n9 = ((Nat.succ 0) * n8))) ∧ (((n5 = 0) → (n9 = ((Nat.succ 0) * n7))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = 0) → (n9 = 0))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = 0) → ((n8 = (Nat.succ 0)) → (n9 = (Nat.succ 0)))))) ∧ ((((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = 0) → (n9 = (Nat.succ 0)))))) ∧ (((n4 = 0) → False) → (((n5 = 0) → False) → ((n7 = (Nat.succ 0)) → ((n8 = (Nat.succ 0)) → (n9 = 0))))))))))))))))))))))))) → (n1 = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n1) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 * (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n2)) + n3) = (n0 * (Nat.succ (Nat.succ 0)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + 0)) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n0))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = (Nat.succ 0)))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n1))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = 0))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → (n2 = (Nat.succ n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + 0) = n0) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))))))) → (n2 = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ 0)) = n0) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))))))) → (n2 = (Nat.succ (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ (Nat.succ 0))) = n0) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))))))) → (n2 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = (n0 + (Nat.succ 0))))))) → (n2 = 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + 0) = n0) → (n0 = ((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + (Nat.succ 0)) = n0) → ((n0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))))))))) :=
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
