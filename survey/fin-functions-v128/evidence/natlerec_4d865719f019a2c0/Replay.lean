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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
= 3 0
bot
imp 4 5
all 6
imp 7 5
imp 8 5
all 9
v n3
+ 11 2
v n2
= 12 13
imp 14 5
all 15
imp 16 5
+ 13 2
= 18 0
imp 19 5
all 20
imp 21 5
= 12 0
imp 23 5
all 24
imp 25 5
imp 22 26
imp 17 27
all 28
all 29
all 30
imp 31 5
imp 10 32
imp 33 5"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
hyp
spec 112 1 114
gen 115
mp 113 114 116
v n4
+ 118 1
= 119 88
imp 120 91
all 121
imp 122 91
= 119 5
imp 124 91
all 125
imp 126 91
imp 102 127
imp 123 128
v n5
+ 130 1
= 131 17
imp 132 91
all 133
imp 134 91
= 131 5
imp 136 91
all 137
imp 138 91
imp 98 139
imp 135 140
all 141
spec 106 17 114
spec 142 5 143
spec 129 1 144
mp 94 145 114
mp 98 146 114
intro 147
intro 148
gen 149
gen 150
gen 151
mp 107 117 152
intro 153
intro 154
s 1
= 156 0
nz 1
law 158
+ 5 156
+ 5 0
= 160 161
+ 1 6
+ 1 0
= 163 164
= 6 0
imp 165 166
s 17
+ 1 168
= 169 13
= 168 5
imp 170 171
all 172
spec 46 156 114
spec 173 0 174
spec 167 5 175
+ 17 6
= 177 1
+ 168 5
= 179 1
+ 17 0
= 1 181
add0 5
law 183
refl 161
law 185
subst 182 161 5 184 186
subst 180 5 161 187 114
+ 51 13
= 1 179
+ 51 5
+ 191 1
+ 51 17
+ 193 5
= 194 1
+ 51 8
+ 51 18
+ 51 1
= 197 198
= 25 42
spec 15 5 114
spec 200 1 201
refl 196
law 203
subst 199 8 13 202 204
+ 193 1
+ 51 25
= 206 207
= 192 196
all 209
spec 23 51 114
spec 210 5 211
spec 208 1 212
subst 195 196 189 205 213
= 179 13
= 168 1
+ 5 51
spec 200 51 201
+ 17 51
= 1 219
= 219 1
s 161
s 181
= 223 156
refl 222
law 225
subst 224 161 5 184 226
addS 5 0
law 228
subst 221 222 6 227 229
refl 217
law 231
subst 220 217 6 230 232
subst 216 217 191 218 233
refl 7
law 235
subst 215 6 191 234 236
subst 180 192 189 214 237
subst 190 7 189 238 236
+ 5 198
+ 17 191
= 241 1
+ 17 198
= 243 207
+ 88 8
+ 5 89
= 245 246
all 247
spec 34 5 114
spec 248 51 249
spec 244 1 250
subst 242 196 189 205 251
= 177 25
= 6 1
+ 1 51
spec 15 1 114
spec 14 51 256
= 1 217
= 217 1
s 164
= 222 156
add0 1
law 262
refl 260
law 264
subst 261 164 1 263 265
addS 1 0
law 267
subst 259 260 156 266 268
refl 255
law 270
subst 258 255 156 269 271
subst 254 255 198 257 272
refl 160
law 274
subst 253 156 198 273 275
subst 178 240 189 252 276
subst 178 189 7 239 277
subst 178 7 161 188 278
mp 162 176 279
mp 157 159 280
mp 91 114 281
intro 282
gen 283
mp 110 114 284
intro 285
dne 286
intro 287
gen 288
mp 113 155 289
intro 290
= 119 17
imp 292 91
all 293
imp 294 91
= 131 88
imp 296 91
all 297
imp 298 91
+ 118 8
= 300 17
spec 297 8 114
+ 130 18
= 303 1
= 1 88
+ 118 5
= 1 306
refl 89
law 308
subst 307 89 17 114 309
refl 17
law 311
subst 305 17 89 310 312
= 303 13
= 1 118
+ 130 17
= 1 316
refl 306
law 318
subst 317 306 88 114 319
refl 88
law 321
subst 315 88 306 320 322
+ 5 118
+ 1 324
+ 306 1
+ 316 5
= 1 327
= 327 1
+ 324 1
+ 17 130
+ 331 5
= 332 1
+ 1 118
+ 5 334
spec 248 1 249
spec 32 118 336
+ 5 119
+ 130 5
+ 17 339
= 340 25
+ 1 130
= 131 342
spec 15 118 114
spec 343 1 344
refl 338
law 346
subst 341 119 334 345 347
+ 331 1
+ 17 131
= 349 350
+ 88 5
+ 352 1
= 353 245
all 354
spec 23 5 114
spec 355 118 356
spec 351 1 357
subst 333 338 335 348 358
subst 333 335 325 337 359
= 327 13
spec 343 5 344
refl 326
law 363
subst 361 306 324 362 364
subst 329 330 325 360 365
subst 328 326 325 366 364
+ 118 13
+ 5 17
+ 130 369
= 370 1
+ 1 306
+ 5 316
= 373 8
refl 372
law 375
subst 374 306 324 362 376
+ 130 8
+ 5 131
= 378 379
v n6
+ 381 8
+ 381 1
+ 5 383
= 382 384
all 385
spec 34 118 114
spec 386 1 387
spec 380 5 388
subst 371 372 325 377 389
= 303 131
refl 300
law 392
subst 391 8 13 202 393
subst 304 368 325 390 394
subst 304 325 326 367 395
subst 314 306 88 323 396
subst 304 89 17 313 397
mp 301 302 398
intro 399
mp 299 114 400
intro 401
gen 402
mp 93 114 403
intro 404
dne 405
mp 295 114 406
intro 407
gen 408
mp 93 114 409
intro 410
dne 411
intro 412
intro 413
gen 414
gen 415
gen 416
mp 107 291 417
intro 418
* 69 156
* 5 156
* 17 421
= 420 422
imp 84 423
all 424
* 59 0
* 1 0
* 5 427
= 426 428
ind 84
* 69 0
= 431 1
= 0 1
* 5 0
* 17 0
= 435 70
= 1 434
mul0 1
law 438
refl 427
law 440
subst 437 427 0 439 441
refl 434
law 443
subst 436 0 427 442 444
= 1 435
mul0 5
law 447
subst 446 434 0 448 444
subst 433 434 428 445 449
mul0 59
law 451
subst 432 0 428 450 452
mp 429 430 453
* 88 17
* 455 6
= 456 1
+ 82 69
* 455 5
+ 459 455
= 460 1
+ 83 69
* 88 69
+ 463 455
= 464 1
+ 59 5
* 17 466
+ 69 17
* 88 468
* 88 1
= 469 470
* 17 6
= 1 472
mulS 5 1
law 474
refl 421
law 476
subst 473 421 466 475 477
refl 467
law 479
subst 471 466 421 478 480
= 1 469
+ 69 1
* 88 483
+ 463 470
= 484 485
* 118 8
* 118 5
* 118 1
+ 488 489
= 487 490
all 491
spec 74 17 114
spec 492 59 493
spec 486 5 494
subst 482 467 462 495 480
subst 465 467 422 481 496
+ 1 455
= 460 498
refl 458
law 500
subst 499 82 83 114 501
subst 461 462 422 497 502
mulS 69 1
law 504
subst 457 458 422 503 505
intro 506
gen 507
mp 425 454 508
gen 509
gen 510
mp 87 419 511
intro 512
+ 88 17
* 514 5
= 515 1
* 1 18
* 5 514
= 518 1
* 1 17
+ 520 64
* 5 88
* 5 17
+ 522 523
= 524 1
+ 70 64
* 88 5
+ 527 523
+ 527 1
= 528 529
spec 66 1 114
spec 65 5 531
refl 526
law 533
subst 530 64 59 532 534
+ 1 523
= 524 536
spec 65 17 531
refl 521
law 539
subst 537 520 70 538 540
subst 525 526 77 535 541
* 5 89
+ 522 59
= 543 544
spec 74 1 114
spec 73 17 546
spec 545 5 547
subst 519 521 77 542 548
* 514 1
* 1 514
= 550 551
spec 66 18 114
spec 552 1 553
subst 516 517 77 549 554
gen 555
gen 556
gen 557
mp 81 513 558
intro 559
* 17 160
* 17 156
+ 69 562
= 561 563
imp 72 564
all 565
* 5 164
+ 59 434
= 567 568
ind 72
* 17 161
= 571 1
= 69 1
+ 59 0
+ 69 0
= 575 483
refl 574
law 577
subst 576 0 434 449 578
= 1 575
add0 59
law 581
subst 580 574 59 582 578
subst 573 574 568 579 583
= 571 70
refl 567
law 586
subst 585 164 1 263 587
subst 572 59 568 584 588
mp 569 570 589
* 88 177
= 591 1
* 17 9
s 18
* 88 594
= 595 1
+ 68 17
* 88 18
+ 598 88
= 599 1
+ 71 17
+ 455 527
+ 602 88
= 603 1
+ 70 17
+ 69 605
+ 527 88
+ 455 607
+ 455 1
= 608 609
* 88 6
= 1 611
mulS 17 1
law 613
refl 562
law 615
subst 612 562 605 614 616
refl 606
law 618
subst 610 605 562 617 619
+ 602 1
+ 455 529
= 621 622
* 118 88
+ 624 5
+ 625 1
+ 624 8
= 626 627
all 628
spec 23 69 114
spec 629 70 630
spec 623 17 631
subst 604 606 563 620 632
+ 1 88
= 599 634
refl 597
law 636
subst 635 68 71 114 637
subst 600 601 563 633 638
mulS 17 8
law 640
subst 596 597 563 639 641
= 591 470
addS 5 1
law 644
refl 561
law 646
subst 643 160 9 645 647
subst 592 593 563 642 648
intro 649
gen 650
mp 566 590 651
gen 652
gen 653
mp 75 560 654
intro 655
* 156 5
= 421 657
imp 65 658
all 659
= 427 48
ind 65
= 434 1
* 0 5
= 1 664
spec 49 1 114
refl 48
law 667
subst 665 48 0 666 668
subst 663 0 48 669 439
mp 661 662 670
= 472 1
= 468 1
+ 64 5
* 6 17
= 1 675
spec 62 1 114
spec 61 5 677
refl 657
law 679
subst 676 657 674 678 680
= 468 42
refl 466
law 683
subst 682 59 64 114 684
subst 673 674 657 681 685
subst 672 466 657 686 475
intro 687
gen 688
mp 660 671 689
gen 690
mp 67 656 691
intro 692
* 6 156
+ 421 156
= 694 695
imp 61 696
all 697
* 156 0
+ 427 0
= 699 700
ind 61
* 6 0
= 703 1
+ 434 0
= 1 705
add0 427
law 707
refl 700
law 709
subst 706 700 427 708 710
subst 433 427 700 711 442
mul0 156
law 713
subst 704 0 700 712 714
mp 701 702 715
* 168 6
= 717 1
+ 58 6
* 168 5
+ 720 168
= 721 1
+ 60 6
+ 69 5
+ 724 168
= 725 1
+ 60 5
s 727
+ 724 17
s 729
= 730 1
+ 466 1
s 732
+ 468 5
s 734
= 735 1
+ 466 156
+ 468 6
= 738 163
refl 737
law 740
subst 739 466 421 478 741
= 1 738
addS 466 1
law 744
subst 743 737 733 745 741
subst 736 737 695 742 746
= 730 156
+ 724 1
+ 483 5
= 749 750
+ 455 5
+ 752 1
+ 609 5
= 753 754
all 755
spec 29 59 114
spec 756 1 757
spec 751 5 758
refl 728
law 760
subst 748 727 732 759 761
subst 731 733 695 747 762
addS 60 5
law 764
subst 726 728 695 763 765
= 721 169
refl 719
law 768
subst 767 58 60 114 769
subst 722 723 695 766 770
mulS 6 1
law 772
subst 718 719 695 771 773
intro 774
gen 775
mp 698 716 776
gen 777
mp 63 693 778
intro 779
* 51 156
= 781 156
imp 56 782
all 783
* 51 0
= 785 0
ind 56
mul0 51
law 788
mp 786 787 789
* 51 6
= 791 1
+ 55 51
* 51 5
+ 794 51
= 795 1
+ 55 0
s 797
+ 794 0
s 799
= 800 1
s 55
s 794
= 803 156
refl 802
law 805
subst 804 55 1 114 806
= 800 156
add0 55
law 809
refl 798
law 811
subst 808 797 55 810 812
subst 801 802 156 807 813
addS 55 0
law 815
subst 796 798 156 814 816
mulS 51 1
law 818
subst 792 793 156 817 819
intro 820
gen 821
mp 784 790 822
mp 57 780 823
intro 824
* 5 51
= 826 1
+ 427 1
+ 434 5
= 829 1
spec 3 1 114
= 829 13
refl 828
law 833
subst 832 427 0 439 834
subst 830 2 1 831 835
mulS 1 0
law 837
subst 827 828 1 836 838
gen 839
mp 54 825 840
intro 841
* 0 156
= 843 0
imp 49 844
all 845
* 0 0
= 847 0
ind 49
mul0 0
law 850
mp 848 849 851
* 0 6
= 853 1
+ 48 0
+ 664 0
= 856 1
add0 48
law 858
subst 857 48 0 114 859
mulS 0 1
law 861
subst 854 855 0 860 862
intro 863
gen 864
mp 846 852 865
mp 50 842 866
intro 867
= 89 25
= 88 17
imp 869 870
= 119 8
= 118 5
imp 872 873
all 874
spec 40 17 114
spec 875 5 876
spec 871 1 877
= 352 1
+ 5 88
= 880 1
spec 14 5 256
subst 881 13 8 882 114
= 89 634
spec 15 17 114
spec 884 1 885
subst 879 42 8 883 886
mp 36 878 887
intro 888
gen 889
gen 890
gen 891
mp 47 868 892
intro 893
+ 17 156
= 895 160
imp 896 37
imp 38 897
all 898
= 161 164
= 5 1
imp 900 901
ind 38
= 17 1
= 181 1
subst 905 164 1 263 114
subst 904 161 1 906 187
intro 907
mp 902 903 908
s 25
= 910 9
inj 25 8
law 912
s 352
= 914 1
+ 88 6
= 916 1
subst 917 160 9 645 114
= 1 916
addS 17 1
law 920
refl 895
law 922
subst 919 895 910 921 923
subst 915 895 9 918 924
mp 911 913 925
mp 36 114 926
intro 927
intro 928
gen 929
mp 899 909 930
gen 931
gen 932
mp 41 894 933
intro 934
+ 88 18
= 936 1
+ 514 5
= 938 1
+ 369 1
+ 17 88
+ 941 1
+ 17 89
= 942 943
spec 355 17 356
spec 944 1 945
= 938 13
spec 884 5 885
refl 19
law 949
subst 947 18 369 948 950
subst 939 940 31 946 951
= 1 938
+ 514 1
+ 88 25
= 954 955
= 326 300
all 957
spec 23 17 114
spec 958 5 959
spec 956 1 960
subst 953 19 20 961 950
subst 937 19 31 952 962
gen 963
gen 964
gen 965
mp 35 935 966
intro 967
+ 17 13
+ 352 17
= 1 970
spec 958 1 959
spec 354 5 972
refl 26
law 974
subst 971 26 969 973 975
= 936 89
refl 20
law 978
subst 977 8 13 202 979
subst 937 969 26 976 980
subst 939 20 26 981 961
gen 982
gen 983
gen 984
mp 30 968 985
intro 986
+ 18 156
+ 17 160
= 988 989
imp 21 990
all 991
+ 8 0
+ 5 164
= 993 994
ind 21
+ 18 0
= 997 1
= 18 25
= 1 161
refl 164
law 1001
subst 1000 164 1 263 1002
refl 8
law 1004
subst 999 1 164 1003 1005
add0 8
law 1007
subst 998 8 994 1006 1008
mp 995 996 1009
+ 514 6
= 1011 1
s 19
s 938
= 1014 1
s 20
s 936
= 1017 1
+ 17 9
+ 88 594
= 1020 89
= 1 177
subst 1022 160 9 645 275
refl 1019
law 1024
subst 1021 9 160 1023 1025
= 1 1020
addS 17 8
law 1028
subst 1027 1019 1016 1029 1025
subst 1018 1019 989 1026 1030
= 1014 156
refl 1013
law 1033
subst 1032 19 20 114 1034
subst 1015 1016 989 1031 1035
addS 18 1
law 1037
subst 1012 1013 989 1036 1038
intro 1039
gen 1040
mp 992 1010 1041
gen 1042
gen 1043
mp 24 987 1044
intro 1045
+ 156 5
= 160 1047
imp 14 1048
all 1049
= 164 2
ind 14
= 161 1
+ 0 5
= 1 1054
refl 2
law 1056
subst 1055 2 1 831 1057
subst 1053 1 2 1058 263
mp 1051 1052 1059
= 594 1
s 13
+ 6 17
= 1 1063
spec 11 1 114
spec 10 5 1065
refl 1047
law 1067
subst 1064 1047 1062 1066 1068
= 594 156
refl 9
law 1071
subst 1070 8 13 114 1072
subst 1061 1062 1047 1069 1073
subst 178 9 1047 1074 645
intro 1075
gen 1076
mp 1050 1060 1077
gen 1078
mp 16 1046 1079
intro 1080
+ 6 156
s 160
= 1082 1083
imp 10 1084
all 1085
+ 156 0
= 1087 260
ind 10
+ 6 0
= 1090 1
= 6 156
refl 156
law 1093
subst 1092 1 164 1003 1094
add0 156
law 1096
subst 1091 156 260 1095 1097
mp 1088 1089 1098
+ 168 6
= 1100 1
s 7
s 179
= 1103 1
s 9
s 594
= 1106 156
refl 1105
law 1108
subst 1107 9 160 1023 1109
= 1103 156
refl 1102
law 1112
subst 1111 7 9 114 1113
subst 1104 1105 1083 1110 1114
addS 6 1
law 1116
subst 1101 1102 1083 1115 1117
intro 1118
gen 1119
mp 1086 1099 1120
gen 1121
mp 12 1081 1122
intro 1123
+ 0 156
= 1125 156
imp 3 1126
all 1127
+ 0 0
= 1129 0
ind 3
add0 0
law 1132
mp 1130 1131 1133
+ 0 6
= 1135 1
s 2
s 1054
= 1138 156
refl 1137
law 1140
subst 1139 2 1 114 1141
addS 0 1
law 1143
subst 1136 1137 156 1142 1144
intro 1145
gen 1146
mp 1128 1134 1147
mp 4 1124 1148"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = n0) → False)) → False) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = n0)) → False)) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, ((n0 + n3) = n2)))))))) :=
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
