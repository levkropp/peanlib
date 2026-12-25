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
v n5
= 3 82
imp 83 10
all 84
imp 85 10
v n12
* 1 87
s 88
= 25 89
imp 90 10
all 91
imp 92 10
v n13
* 2 89
+ 95 14
= 94 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 93 101
imp 102 10
v n10
* 1 104
s 105
= 32 106
imp 107 10
all 108
imp 109 10
v n11
* 2 106
+ 112 6
= 111 113
imp 114 10
all 115
imp 116 10
imp 117 10
imp 110 118
imp 119 10
+ 6 14
s 121
+ 122 2
s 1
* 124 104
s 125
= 123 126
imp 127 10
all 128
imp 129 10
* 2 126
+ 131 121
= 111 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 130 137
imp 138 10
imp 120 139
imp 103 140
imp 86 141
all 142
all 143
all 144
* 1 40
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n9
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 26
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 33 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 124 26
s 177
= 123 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 121
= 33 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 86 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 33
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 40 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 0
s 216
= 200 217
imp 218 10
all 219
imp 220 10
* 2 217
+ 222 198
= 4 223
imp 224 10
all 225
imp 226 10
imp 227 10
imp 221 228
imp 229 10
= 32 147
imp 231 10
all 232
imp 233 10
+ 153 6
= 152 235
imp 236 10
all 237
imp 238 10
imp 239 10
imp 234 240
imp 241 10
* 82 6
+ 0 243
* 82 2
+ 14 245
= 244 246
imp 247 10
all 248
imp 249 10
imp 250 10
all 251
imp 252 10
imp 242 253
imp 103 254
imp 86 255
all 256
all 257
all 258
+ 0 2
= 260 82
imp 261 10
all 262
imp 263 10
= 25 106
imp 265 10
all 266
imp 267 10
+ 112 14
= 111 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
imp 176 253
imp 276 277
imp 264 278
all 279
all 280
all 281
imp 259 282
imp 230 283
imp 215 284
imp 197 285
imp 145 286
all 287
all 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
* 6 14
s 298
+ 299 2
= 300 126
imp 301 10
all 302
imp 303 10
+ 131 298
= 111 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 304 310
imp 311 10
imp 120 312
imp 103 313
imp 86 314
all 315
all 316
all 317
= 300 178
imp 319 10
all 320
imp 321 10
+ 183 298
= 33 323
imp 324 10
all 325
imp 326 10
imp 327 10
imp 322 328
imp 329 10
imp 176 330
imp 161 331
imp 86 332
all 333
all 334
all 335
s 199
+ 337 2
= 338 202
imp 339 10
all 340
imp 341 10
+ 207 199
= 40 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 342 348
imp 349 10
= 338 217
imp 351 10
all 352
imp 353 10
+ 222 199
= 4 355
imp 356 10
all 357
imp 358 10
imp 359 10
imp 354 360
imp 361 10
imp 362 283
imp 350 363
imp 336 364
imp 318 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
imp 376 10
imp 297 377
imp 378 10
imp 379 10
imp 81 380
imp 381 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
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
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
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
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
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
imp 699 325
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
+ 17 148
+ 17 238
= 717 718
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
all 725
all 726
* 364 5
+ 127 728
* 364 1
+ 112 730
= 729 731
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
+ 112 728
+ 17 730
= 739 740
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
= 729 740
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 747 754
imp 738 755
all 756
all 757
all 758
all 759
+ 133 728
+ 112 17
+ 762 730
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 738 770
all 771
all 772
all 773
all 774
+ 17 127
+ 776 728
+ 17 112
+ 778 730
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 738 786
all 787
all 788
all 789
all 790
* 512 5
+ 364 792
* 512 1
+ 127 794
= 793 795
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
+ 112 792
+ 17 794
= 803 804
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
+ 364 112
+ 812 792
+ 133 794
= 813 814
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 811 821
imp 802 822
all 823
all 824
all 825
all 826
all 827
+ 146 728
+ 348 730
= 829 830
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 738 837
all 838
all 839
all 840
all 841
* 17 127
+ 843 728
* 17 112
+ 845 730
= 844 846
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 738 853
all 854
all 855
all 856
all 857
* 364 112
+ 859 792
+ 146 794
= 860 861
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 811 868
imp 802 869
all 870
all 871
all 872
all 873
all 874
= 665 364
imp 876 89
all 877
imp 878 89
v n12
* 283 880
s 881
= 169 882
imp 883 89
all 884
imp 885 89
v n13
* 1 882
+ 888 17
= 887 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 886 894
imp 895 89
v n10
* 283 897
s 898
= 7 899
imp 900 89
all 901
imp 902 89
v n11
* 1 899
+ 905 5
= 904 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 903 911
imp 912 89
+ 5 17
s 914
+ 915 1
s 283
* 917 897
s 918
= 916 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 914
= 904 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
imp 913 932
imp 896 933
imp 879 934
all 935
all 936
all 937
* 283 690
s 939
= 169 940
imp 941 89
all 942
imp 943 89
v n9
* 1 940
+ 946 17
= 945 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 944 952
imp 953 89
* 283 512
s 955
= 7 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 5
= 519 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 960 967
imp 968 89
* 917 512
s 970
= 916 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 914
= 519 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 969 984
imp 954 985
imp 879 986
all 987
all 988
all 989
* 51 519
s 991
= 216 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 0
= 690 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
* 51 112
s 1006
= 216 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 0
= 127 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
= 7 940
imp 1021 89
all 1022
imp 1023 89
+ 946 5
= 945 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 1032 747
imp 896 1033
imp 879 1034
all 1035
all 1036
all 1037
= 113 364
imp 1039 89
all 1040
imp 1041 89
= 169 899
imp 1043 89
all 1044
imp 1045 89
+ 905 17
= 904 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1046 1052
imp 1053 89
imp 969 747
imp 1054 1055
imp 1042 1056
all 1057
all 1058
all 1059
imp 1038 1060
imp 1020 1061
imp 1005 1062
imp 990 1063
imp 938 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
* 5 17
s 1076
+ 1077 1
= 1078 919
imp 1079 89
all 1080
imp 1081 89
+ 924 1076
= 904 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
imp 913 1090
imp 896 1091
imp 879 1092
all 1093
all 1094
all 1095
= 1078 971
imp 1097 89
all 1098
imp 1099 89
+ 976 1076
= 519 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1100 1106
imp 1107 89
imp 969 1108
imp 954 1109
imp 879 1110
all 1111
all 1112
all 1113
s 51
+ 1115 1
= 1116 992
imp 1117 89
all 1118
imp 1119 89
+ 997 51
= 690 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1120 1126
imp 1127 89
= 1116 1007
imp 1129 89
all 1130
imp 1131 89
+ 1012 51
= 127 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1132 1138
imp 1139 89
imp 1140 1061
imp 1128 1141
imp 1114 1142
imp 1096 1143
all 1144
all 1145
all 1146
all 1147
all 1148
all 1149
all 1150
all 1151
all 1152
all 1153
imp 1154 89
imp 1075 1155
imp 1156 89
hyp
mp 716 1158 1158
= 169 919
imp 1160 89
all 1161
imp 1162 89
+ 924 17
= 904 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1163 1169
imp 1170 89
= 7 971
imp 1172 89
all 1173
imp 1174 89
+ 976 5
= 519 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1175 1181
imp 1182 89
imp 1183 747
imp 1171 1184
imp 879 1185
all 1186
all 1187
imp 1059 1188
all 1189
= 2 127
imp 1191 89
all 1192
imp 1193 89
* 51 945
s 1195
= 169 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 17
= 897 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
* 51 364
s 1210
= 7 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 5
= 512 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
* 127 5
+ 112 1225
* 127 1
+ 17 1227
= 1226 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1224 1235
imp 1209 1236
imp 1194 1237
all 1238
all 1239
ind 1059
+ 17 728
= 1242 731
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
= 1 17
= 216 1196
imp 1251 89
all 1252
imp 1253 89
+ 1201 0
= 897 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1254 1260
imp 1261 89
* 51 897
s 1263
= 665 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 112
= 904 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
= 7 1264
imp 1278 89
all 1279
imp 1280 89
+ 1269 5
= 904 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
= 17 1
imp 1289 1290
imp 1277 1291
* 51 904
s 1293
= 169 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 17
= 880 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
= 7 1294
imp 1308 89
all 1309
imp 1310 89
+ 1299 5
= 880 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
imp 1319 104
imp 1307 1320
all 1321
= 7 882
imp 1323 89
all 1324
imp 1325 89
+ 888 5
= 887 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1334 104
imp 896 1335
all 1336
all 1337
v n14
= 1339 462
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 460 1344
imp 1345 89
= 1339 617
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 616 1351
imp 1352 89
imp 1353 104
imp 1346 1354
all 1355
all 1356
all 1357
spec 630 945 1158
spec 1358 690 1359
spec 1338 0 1360
spec 1322 5 1361
spec 1292 0 1362
mp 1209 1363 1158
mp 1262 1364 1158
refl 5
law 1366
subst 1250 5 0 1365 1367
+ 0 728
= 1369 740
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
= 1 5
= 216 1211
imp 1378 89
all 1379
imp 1380 89
+ 1216 0
= 512 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1381 1387
imp 1388 89
* 51 512
s 1390
= 169 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 17
= 519 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
= 7 1391
imp 1405 89
all 1406
imp 1407 89
+ 1396 5
= 519 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1408 1414
imp 1415 89
imp 1416 104
imp 1404 1417
= 169 992
imp 1419 89
all 1420
imp 1421 89
+ 997 17
= 690 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
= 7 992
imp 1431 89
all 1432
imp 1433 89
+ 997 5
= 690 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1434 1440
imp 1441 89
imp 1442 104
imp 1430 1443
all 1444
imp 1032 104
imp 954 1446
all 1447
all 1448
= 897 462
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 460 1454
imp 1455 89
= 897 617
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 616 1461
imp 1462 89
imp 1463 104
imp 1456 1464
all 1465
all 1466
all 1467
spec 630 364 1158
spec 1468 127 1469
spec 1449 0 1470
spec 1445 1 1471
spec 1418 0 1472
mp 1224 1473 1158
mp 1389 1474 1158
refl 1
law 1476
subst 1377 1 0 1475 1477
= 1242 740
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
spec 726 17 1158
spec 1485 0 1486
subst 1376 0 1 1478 1487
subst 1249 0 5 1368 1488
intro 1489
intro 1490
intro 1491
gen 1492
gen 1493
mp 1240 1241 1494
* 561 887
s 1496
= 7 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 5
= 1339 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
imp 1510 89
all 1511
* 168 1339
s 1513
= 7 1514
imp 1515 89
all 1516
imp 1517 89
v n15
* 1 1514
+ 1520 5
= 1519 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1518 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
v n16
= 1532 318
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 307 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
all 1542
spec 335 880 1158
spec 1543 904 1544
spec 1531 17 1545
+ 127 792
+ 112 794
= 1547 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
* 563 897
s 1556
= 7 1557
imp 1558 89
all 1559
imp 1560 89
* 1 1557
+ 1562 5
= 904 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1561 1568
imp 1569 89
imp 1570 89
all 1571
* 168 904
s 1573
= 7 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 5
= 880 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 887 318
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 307 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
all 1600
spec 335 945 1158
spec 1601 690 1602
spec 1590 112 1603
* 519 5
+ 364 1605
* 519 1
+ 127 1607
= 1606 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
s 512
* 1616 887
s 1617
= 7 1618
imp 1619 89
all 1620
imp 1621 89
* 1 1618
+ 1623 5
= 1339 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1622 1629
imp 1630 89
imp 1631 89
all 1632
spec 1531 127 1545
* 690 5
+ 512 1635
* 690 1
+ 364 1637
= 1636 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
s 519
* 1646 897
s 1647
= 7 1648
imp 1649 89
all 1650
imp 1651 89
* 1 1648
+ 1653 5
= 904 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1661 89
all 1662
spec 1590 364 1603
* 945 5
+ 519 1665
* 945 1
+ 512 1667
= 1666 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
* 897 5
+ 17 1676
* 897 1
+ 519 1678
= 1677 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
+ 5 112
= 1 512
s 776
+ 1689 1
s 1646
* 1691 1339
s 1692
= 1690 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 776
= 1519 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
+ 1616 1
= 1707 1693
imp 1708 89
all 1709
imp 1710 89
+ 1698 512
= 1519 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
+ 1646 1
s 690
s 1721
* 1722 1519
s 1723
= 1720 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 519
= 1532 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
= 7 1724
imp 1738 89
all 1739
imp 1740 89
+ 1729 5
= 1532 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1741 1747
imp 1748 89
= 512 1
imp 1749 1750
imp 1737 1751
s 945
s 1753
* 1754 1532
s 1755
= 169 1756
imp 1757 89
all 1758
imp 1759 89
v n17
* 1 1756
+ 1762 17
= 1761 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1760 1768
imp 1769 89
= 7 1756
imp 1771 89
all 1772
imp 1773 89
+ 1762 5
= 1761 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 104
imp 1770 1783
all 1784
* 283 1761
s 1786
= 169 1787
imp 1788 89
all 1789
imp 1790 89
v n18
* 1 1787
+ 1793 17
= 1792 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1791 1799
imp 1800 89
= 7 1787
imp 1802 89
all 1803
imp 1804 89
+ 1793 5
= 1792 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 104
imp 1801 1814
all 1815
all 1816
v n19
= 1818 462
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 460 1823
imp 1824 89
= 1818 617
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 616 1830
imp 1831 89
imp 1832 104
imp 1825 1833
all 1834
all 1835
all 1836
spec 630 1339 1158
spec 1837 887 1838
spec 1817 1616 1839
spec 1785 364 1840
spec 1752 1687 1841
mp 1719 1842 1158
* 1646 1339
s 1844
= 169 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 17
= 1519 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
* 1646 1532
s 1859
= 562 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 127
= 1761 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
= 1720 945
imp 1874 89
all 1875
imp 1876 89
+ 1721 1
= 1878 897
imp 1879 89
all 1880
imp 1881 89
+ 563 1
* 1721 1761
s 1884
= 1883 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 364
= 1792 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
* 1721 1519
s 1899
= 7 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 5
= 1532 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
+ 5 364
s 1914
+ 1915 1
= 1916 1724
imp 1917 89
all 1918
imp 1919 89
+ 1729 1914
= 1532 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1913 1928
imp 1898 1929
imp 1882 1930
+ 1753 1
= 1932 904
imp 1933 89
all 1934
imp 1935 89
* 1753 1792
s 1937
= 169 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 17
= 1818 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
* 1753 1532
s 1952
= 7 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 5
= 1761 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 916 1756
imp 1967 89
all 1968
imp 1969 89
+ 1762 914
= 1761 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1966 1978
imp 1951 1979
imp 1936 1980
all 1981
= 665 880
imp 1983 89
all 1984
imp 1985 89
* 283 1818
s 1987
= 169 1988
imp 1989 89
all 1990
imp 1991 89
v n20
* 1 1988
+ 1994 17
= 1993 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1992 2000
imp 2001 89
* 917 1761
s 2003
= 916 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 914
= 1792 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 1813 2017
imp 2002 2018
imp 1986 2019
all 2020
all 2021
spec 2022 512 1158
spec 1982 112 2023
spec 1931 5 2024
mp 1877 2025 1158
mp 1873 2026 1158
mp 1858 2027 1158
mp 1706 1843 2028
refl 364
law 2030
subst 1688 364 1687 2029 2031
+ 127 512
+ 2033 1676
+ 17 1678
= 2034 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 1 364
s 1687
+ 2044 1
* 1691 897
s 2046
= 2045 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 1687
= 904 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
= 1883 2047
imp 2061 89
all 2062
imp 2063 89
+ 2052 364
= 904 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
* 1722 904
s 2073
= 1707 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 512
= 880 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
= 7 2074
imp 2088 89
all 2089
imp 2090 89
+ 2079 5
= 880 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
= 364 1
imp 2099 2100
imp 2087 2101
* 1754 880
s 2103
= 169 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 17
= 887 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
= 7 2104
imp 2118 89
all 2119
imp 2120 89
+ 2109 5
= 887 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2121 2127
imp 2128 89
imp 2129 104
imp 2117 2130
all 2131
* 283 887
s 2133
= 169 2134
imp 2135 89
all 2136
imp 2137 89
* 1 2134
+ 2139 17
= 1339 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2138 2145
imp 2146 89
= 7 2134
imp 2148 89
all 2149
imp 2150 89
+ 2139 5
= 1339 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2159 104
imp 2147 2160
all 2161
all 2162
= 1519 462
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 460 2168
imp 2169 89
= 1519 617
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 616 2175
imp 2176 89
imp 2177 104
imp 2170 2178
all 2179
all 2180
all 2181
spec 630 897 1158
spec 2182 945 2183
spec 2163 1616 2184
spec 2132 127 2185
spec 2102 42 2186
mp 2072 2187 1158
* 1646 880
s 2189
= 665 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 112
= 887 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
* 1721 887
s 2204
= 562 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 127
= 1339 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
* 1721 904
s 2219
= 7 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 5
= 880 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
+ 5 127
s 2234
+ 2235 1
= 2236 2074
imp 2237 89
all 2238
imp 2239 89
+ 2079 2234
= 880 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2233 2248
imp 2218 2249
imp 1882 2250
* 1753 1339
s 2252
= 169 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 17
= 1519 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
* 1753 880
s 2267
= 7 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 5
= 887 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
= 916 2104
imp 2282 89
all 2283
imp 2284 89
+ 2109 914
= 887 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
imp 2281 2293
imp 2266 2294
imp 1936 2295
all 2296
* 283 1519
s 2298
= 169 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 17
= 1532 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
* 917 887
s 2313
= 916 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 914
= 1339 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2159 2327
imp 2312 2328
imp 1986 2329
all 2330
all 2331
spec 2332 512 1158
spec 2297 17 2333
spec 2251 1 2334
mp 1877 2335 1158
mp 2203 2336 1158
mp 1661 2337 1158
mp 2060 2188 2338
refl 127
law 2340
subst 2043 127 42 2339 2341
+ 364 1665
+ 127 1667
= 2343 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
+ 112 1665
+ 17 1667
= 2352 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
+ 127 1676
+ 112 1678
= 2361 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
+ 512 1676
= 2370 2035
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
+ 762 1678
= 2034 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2377 2385
imp 2369 2386
* 904 5
+ 364 2388
* 904 1
+ 127 2390
= 2389 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
+ 112 2388
+ 17 2390
= 2399 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
+ 812 2388
+ 133 2390
= 2408 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2407 2416
imp 2398 2417
all 2418
* 880 5
+ 512 2420
* 880 1
+ 127 2422
= 2421 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
+ 112 2420
+ 17 2422
= 2431 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
+ 512 112
+ 2440 2420
+ 133 2422
= 2441 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2439 2449
imp 2430 2450
all 2451
all 2452
* 887 5
+ 364 2454
* 887 1
+ 127 2456
= 2455 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
+ 112 2454
+ 17 2456
= 2465 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
+ 812 2454
+ 133 2456
= 2474 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2473 2482
imp 2464 2483
all 2484
all 2485
all 2486
spec 827 519 1158
spec 2487 5 2488
spec 2453 1 2489
spec 2419 112 2490
spec 2387 17 2491
+ 519 1
= 2493 945
imp 2494 89
all 2495
imp 2496 89
+ 690 1
= 2498 897
imp 2499 89
all 2500
imp 2501 89
= 665 1900
imp 2503 89
all 2504
imp 2505 89
+ 1905 112
= 1532 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
= 2361 2035
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2233 2521
imp 2514 2522
imp 2502 2523
+ 945 1
= 2525 904
imp 2526 89
all 2527
imp 2528 89
= 169 1953
imp 2530 89
all 2531
imp 2532 89
+ 1958 17
= 1761 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2281 2407
imp 2541 2542
imp 2529 2543
all 2544
spec 2545 5 1158
spec 2524 1 2546
= 2493 1646
imp 2548 89
all 2549
imp 2550 89
= 2498 1721
imp 2552 89
all 2553
imp 2554 89
= 1878 5
imp 2556 89
all 2557
imp 2558 89
= 2498 5
imp 2560 89
all 2561
imp 2562 89
imp 2559 2563
imp 2555 2564
= 2525 17
imp 2566 89
all 2567
imp 2568 89
= 2525 5
imp 2570 89
all 2571
imp 2572 89
imp 108 2573
imp 2569 2574
all 2575
spec 125 512 1158
spec 2576 1616 2577
spec 2565 690 2578
spec 102 512 1158
mp 2551 2579 2580
mp 1877 2581 1158
mp 2497 2547 2582
mp 1858 2583 1158
mp 1661 2584 1158
mp 2360 2492 2585
= 7 2205
imp 2587 89
all 2588
imp 2589 89
+ 2210 5
= 1339 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 2598 2377
imp 1898 2599
imp 1882 2600
= 7 2253
imp 2602 89
all 2603
imp 2604 89
+ 2258 5
= 1519 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 2407
imp 1951 2614
imp 1936 2615
all 2616
= 7 2299
imp 2618 89
all 2619
imp 2620 89
+ 2304 5
= 1532 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 2439
imp 2002 2630
imp 1986 2631
all 2632
all 2633
spec 2634 512 1158
spec 2617 112 2635
spec 2601 17 2636
mp 1877 2637 1158
mp 1873 2638 1158
mp 2203 2639 1158
mp 2351 2586 2640
subst 2042 42 127 2342 2641
subst 1686 1687 364 2032 2642
mp 1675 1158 2643
intro 2644
gen 2645
mp 1663 1664 2646
intro 2647
dne 2648
mp 1645 1158 2649
intro 2650
gen 2651
mp 1633 1634 2652
intro 2653
dne 2654
mp 1615 1158 2655
intro 2656
gen 2657
mp 1572 1604 2658
intro 2659
dne 2660
mp 1555 1158 2661
intro 2662
gen 2663
mp 1512 1546 2664
intro 2665
dne 2666
intro 2667
intro 2668
intro 2669
gen 2670
gen 2671
intro 2672
gen 2673
mp 1190 1495 2674
intro 2675
intro 2676
intro 2677
intro 2678
intro 2679
gen 2680
gen 2681
gen 2682
gen 2683
gen 2684
gen 2685
gen 2686
gen 2687
gen 2688
gen 2689
mp 1075 1158 2690
= 1116 1196
imp 2692 89
all 2693
imp 2694 89
+ 1201 51
= 897 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
spec 1292 51 1362
mp 1209 2704 1158
mp 2703 2705 1158
subst 1250 5 51 2706 1367
+ 51 728
= 2708 740
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
= 1116 1211
imp 2716 89
all 2717
imp 2718 89
+ 1216 51
= 512 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
spec 1418 51 1472
mp 1224 2728 1158
mp 2727 2729 1158
subst 1377 1 51 2730 1477
spec 1485 51 1486
subst 2715 51 1 2731 2732
subst 1249 51 5 2707 2733
intro 2734
intro 2735
intro 2736
gen 2737
gen 2738
mp 1240 1241 2739
* 5 112
s 843
+ 2742 1
= 2743 1693
imp 2744 89
all 2745
imp 2746 89
+ 1698 843
= 1519 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
spec 1752 2741 1841
mp 1719 2756 1158
* 5 364
s 2758
+ 2759 1
= 2760 1724
imp 2761 89
all 2762
imp 2763 89
+ 1729 2758
= 1532 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 1913 2772
imp 1898 2773
imp 1882 2774
= 1078 1756
imp 2776 89
all 2777
imp 2778 89
+ 1762 1076
= 1761 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 1966 2787
imp 1951 2788
imp 1936 2789
all 2790
= 1078 2004
imp 2792 89
all 2793
imp 2794 89
+ 2009 1076
= 1792 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2795 2801
imp 2802 89
imp 1813 2803
imp 2002 2804
imp 1986 2805
all 2806
all 2807
spec 2808 512 1158
spec 2791 112 2809
spec 2775 5 2810
mp 1877 2811 1158
mp 1873 2812 1158
mp 1858 2813 1158
mp 2755 2757 2814
subst 1688 364 2741 2815 2031
* 127 512
+ 2817 1676
= 2818 2035
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
* 1 17
s 2741
+ 2827 1
= 2828 2047
imp 2829 89
all 2830
imp 2831 89
+ 2052 2741
= 904 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
spec 2102 2826 2186
mp 2072 2841 1158
* 5 127
s 2843
+ 2844 1
= 2845 2074
imp 2846 89
all 2847
imp 2848 89
+ 2079 2843
= 880 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2233 2857
imp 2218 2858
imp 1882 2859
= 1078 2104
imp 2861 89
all 2862
imp 2863 89
+ 2109 1076
= 887 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
imp 2281 2872
imp 2266 2873
imp 1936 2874
all 2875
= 1078 2314
imp 2877 89
all 2878
imp 2879 89
+ 2319 1076
= 1339 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
imp 2159 2888
imp 2312 2889
imp 1986 2890
all 2891
all 2892
spec 2893 512 1158
spec 2876 17 2894
spec 2860 1 2895
mp 1877 2896 1158
mp 2203 2897 1158
mp 1661 2898 1158
mp 2840 2842 2899
subst 2043 127 2826 2900 2341
+ 348 1678
= 2818 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2377 2909
imp 2369 2910
+ 859 2388
+ 146 2390
= 2912 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2407 2920
imp 2398 2921
all 2922
* 512 112
+ 2924 2420
+ 146 2422
= 2925 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2439 2933
imp 2430 2934
all 2935
all 2936
+ 859 2454
+ 146 2456
= 2938 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2473 2946
imp 2464 2947
all 2948
all 2949
all 2950
spec 874 519 1158
spec 2951 5 2952
spec 2937 1 2953
spec 2923 112 2954
spec 2911 17 2955
mp 2360 2956 2585
mp 2351 2957 2640
subst 2825 2826 127 2901 2958
subst 1686 2741 364 2816 2959
mp 1675 1158 2960
intro 2961
gen 2962
mp 1663 1664 2963
intro 2964
dne 2965
mp 1645 1158 2966
intro 2967
gen 2968
mp 1633 1634 2969
intro 2970
dne 2971
mp 1615 1158 2972
intro 2973
gen 2974
mp 1572 1604 2975
intro 2976
dne 2977
mp 1555 1158 2978
intro 2979
gen 2980
mp 1512 1546 2981
intro 2982
dne 2983
intro 2984
intro 2985
intro 2986
gen 2987
gen 2988
intro 2989
gen 2990
mp 1190 2740 2991
intro 2992
intro 2993
intro 2994
intro 2995
intro 2996
gen 2997
gen 2998
gen 2999
gen 3000
gen 3001
gen 3002
gen 3003
gen 3004
gen 3005
gen 3006
mp 1154 2691 3007
intro 3008
mp 1157 1159 3009
intro 3010
intro 3011
* 127 112
+ 3013 792
= 3014 861
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
+ 3013 794
= 860 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
* 512 127
+ 3030 1605
* 364 127
+ 3032 1607
= 3031 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
+ 3032 1605
+ 17 1607
= 3041 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 3031 3042
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3049 3056
imp 3040 3057
* 519 364
+ 3059 1635
+ 112 1637
= 3060 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
+ 112 1635
+ 17 1637
= 3069 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
= 3060 3070
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3077 3084
imp 3068 3085
all 3086
+ 127 1665
+ 112 1667
= 3088 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
= 3088 2353
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 2360 3103
imp 3096 3104
all 3105
all 3106
spec 759 127 1158
spec 3107 148 3108
spec 3087 69 3109
spec 3058 70 3110
+ 512 1605
+ 364 1607
= 3112 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
* 512 17
+ 3121 1605
* 364 17
+ 3123 1607
= 3122 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3120 3131
+ 519 1635
= 3133 3061
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
* 519 17
+ 3141 1635
+ 348 1637
= 3142 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3140 3150
all 3151
+ 146 1665
+ 348 1667
= 3153 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3096 3161
all 3162
all 3163
spec 841 127 1158
spec 3164 112 3165
spec 3152 17 3166
spec 3132 5 3167
mp 802 3168 1158
mp 3029 3111 3169
+ 127 1605
+ 112 1607
= 3171 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
+ 843 1605
+ 845 1607
= 3180 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3179 3188
+ 364 1635
= 3190 3061
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
* 17 364
+ 3198 1635
+ 845 1637
= 3199 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3197 3207
all 3208
+ 843 1665
+ 845 1667
= 3210 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3096 3218
all 3219
all 3220
spec 857 127 1158
spec 3221 5 3222
spec 3209 1 3223
spec 3189 17 3224
mp 811 3225 1158
mp 3021 3170 3226
intro 3227
intro 3228
gen 3229
gen 3230
gen 3231
gen 3232
gen 3233
mp 875 3012 3234
intro 3235
* 112 364
+ 3237 792
* 112 127
+ 3239 794
= 3238 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
+ 2817 1605
* 127 364
+ 3249 1607
= 3248 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
* 512 348
+ 3237 3258
= 3259 3240
imp 3260 89
all 3261
imp 3262 89
spec 3255 69 1158
* 364 69
+ 843 3265
* 364 70
+ 845 3267
= 3266 3268
spec 3261 70 1158
= 3259 1
* 17 729
+ 364 3121
* 112 3273
= 3274 1
* 17 731
* 112 1547
= 3277 1
* 1 3198
+ 3279 845
* 512 148
+ 3239 3281
= 1 3282
= 3282 1
+ 845 3279
+ 3239 1
+ 1 3239
= 3286 3287
spec 15 845 1158
spec 3288 3279 3289
= 3282 3286
= 3281 1
* 364 2826
* 512 2741
= 3294 1
* 1 3123
* 5 2924
= 3297 59
* 1 512
= 794 3299
spec 66 364 1158
spec 3300 17 3301
refl 3296
law 3303
subst 3298 3123 3198 3302 3304
* 1 364
* 3306 17
* 5 512
* 3308 1
* 5 794
= 3309 3310
spec 86 1 1158
spec 85 364 3312
spec 3311 17 3313
* 730 17
* 792 112
* 1 112
= 3316 3317
spec 3300 1 3301
refl 3315
law 3320
subst 3318 730 3306 3319 3321
= 1 3316
* 792 1
* 512 59
= 3324 3325
* 1605 1
* 519 59
= 3327 3328
all 3329
spec 86 364 1158
spec 3330 1 3331
spec 3326 17 3332
subst 3323 3315 3293 3333 3321
subst 3295 3315 3307 3322 3334
subst 3295 3307 3296 3314 3335
subst 3295 3296 3279 3305 3336
= 3281 794
= 238 3317
spec 66 17 1158
spec 3339 1 3340
refl 3267
law 3342
subst 3338 70 2826 3341 3343
subst 3292 3293 3279 3337 3344
refl 3268
law 3346
subst 3291 3267 3279 3345 3347
subst 3284 3285 3280 3290 3348
subst 3283 3268 3280 3349 3347
+ 3306 112
* 17 3351
+ 3308 127
* 112 3353
= 3354 1
* 17 3306
+ 3356 845
* 112 3308
+ 3358 3239
= 3359 3287
= 3358 1
* 2826 364
* 2741 1
* 5 238
= 3363 3364
spec 85 17 3312
spec 3365 364 3366
* 70 364
* 148 512
= 3369 3299
refl 3368
law 3371
subst 3370 70 2826 3341 3372
= 1 3369
* 148 1
* 112 59
= 3375 3376
* 1225 1
* 127 59
= 3378 3379
all 3380
spec 86 17 1158
spec 3381 1 3382
spec 3377 364 3383
subst 3374 3368 3356 3384 3372
subst 3361 3368 3362 3373 3385
subst 3361 3362 3279 3367 3386
refl 3357
law 3388
subst 3360 3356 3279 3387 3389
+ 3308 1
* 112 3391
+ 3358 238
= 3392 3393
* 127 8
+ 1225 1227
= 3395 3396
all 3397
spec 74 17 1158
spec 3398 3306 3399
spec 3394 112 3400
subst 3355 3357 3280 3390 3401
= 3277 238
= 1547 1
+ 112 3306
+ 1 127
= 128 3406
spec 15 112 1158
spec 3407 3306 3408
= 1547 128
refl 731
law 3411
subst 3410 730 3306 3319 3412
subst 3404 3405 3351 3409 3413
refl 3276
law 3415
subst 3403 731 3351 3414 3416
subst 3278 3352 3280 3402 3417
subst 3278 3280 3268 3350 3418
= 3274 238
refl 3272
law 3421
subst 3420 729 731 1158 3422
subst 3275 3276 3268 3419 3423
* 5 3198
+ 3425 843
= 1 3274
+ 2758 127
* 17 3428
* 17 512
+ 3430 364
* 112 3431
= 3432 1
* 17 2758
+ 3434 843
* 112 3430
+ 3436 3237
+ 1 3237
= 3437 3438
= 3436 1
* 1076 364
* 845 1
* 17 238
= 3442 3443
all 3377
spec 86 5 1158
spec 3445 17 3446
spec 3444 364 3447
* 69 364
* 348 512
= 3450 3299
spec 3339 5 3340
refl 3449
law 3453
subst 3451 69 1076 3452 3454
= 1 3450
* 348 1
* 112 70
= 3457 3458
spec 3381 5 3382
spec 3459 364 3460
subst 3456 3449 3434 3461 3454
subst 3440 3449 3441 3455 3462
subst 3440 3441 3425 3448 3463
refl 3435
law 3465
subst 3439 3434 3425 3464 3466
+ 3430 1
* 112 3468
+ 3436 238
= 3469 3470
spec 3398 2758 3399
spec 3471 127 3472
subst 3433 3435 3426 3467 3473
= 3273 1
+ 127 2758
+ 364 1
+ 1 364
= 3477 3478
spec 15 127 1158
spec 3479 2758 3480
= 3273 3477
spec 3300 5 3301
refl 729
law 3484
subst 3482 728 2758 3483 3485
subst 3475 3476 3428 3481 3486
subst 3420 729 3428 3487 3422
subst 3275 3429 3426 3474 3488
subst 3427 3272 3426 3489 3422
+ 843 3425
+ 3237 1
= 3492 3438
spec 15 843 1158
spec 3493 3425 3494
= 3259 3492
= 3258 1
* 364 1076
* 512 845
= 3499 1
* 5 3123
* 17 2924
= 3502 70
refl 3501
law 3504
subst 3503 3123 3198 3302 3505
* 2758 17
* 3430 1
* 17 794
= 3508 3509
spec 3445 364 3446
spec 3510 17 3511
* 728 17
* 3121 112
= 3514 3317
refl 3513
law 3516
subst 3515 728 2758 3483 3517
= 1 3514
* 3121 1
* 512 70
= 3520 3521
spec 3330 5 3331
spec 3522 17 3523
subst 3519 3513 3498 3524 3517
subst 3500 3513 3507 3518 3525
subst 3500 3507 3501 3512 3526
subst 3500 3501 3425 3506 3527
= 3258 794
refl 3265
law 3530
subst 3529 69 1076 3452 3531
subst 3497 3498 3425 3528 3532
refl 3266
law 3534
subst 3496 3265 3425 3533 3535
subst 3271 3491 3426 3495 3536
subst 3271 3426 3272 3490 3537
subst 3271 3272 3268 3424 3538
mp 3269 3270 3539
intro 3540
mp 3263 3264 3541
intro 3542
mp 3257 1158 3543
intro 3544
gen 3545
mp 734 1158 3546
intro 3547
dne 3548
mp 3247 1158 3549
intro 3550
gen 3551
mp 737 1158 3552
intro 3553
dne 3554
intro 3555
gen 3556
gen 3557
gen 3558
gen 3559
mp 858 3236 3560
intro 3561
+ 859 3258
= 3563 3022
imp 3564 89
all 3565
imp 3566 89
spec 3038 69 1158
+ 146 3265
+ 348 3267
= 3569 3570
spec 3565 70 1158
= 3563 1
* 729 17
* 3273 112
= 3575 1
* 731 17
* 1547 112
= 3578 1
+ 3013 3281
= 1 3580
= 3580 1
+ 1 3281
= 3580 3583
* 1 127
= 1227 3585
spec 66 112 1158
spec 3586 17 3587
refl 3570
law 3589
subst 3584 348 845 3588 3590
subst 3582 3268 3285 3348 3591
subst 3582 3285 3280 3290 3592
subst 3581 3570 3280 3593 3590
* 3351 17
* 3353 112
= 3596 1
+ 3307 348
* 3308 112
+ 3599 3013
= 3600 1
+ 3279 348
* 112 512
* 5 3603
+ 3604 3013
+ 3604 1
= 3605 3606
refl 3602
law 3608
subst 3607 348 845 3588 3609
+ 1 3013
= 3600 3611
= 3599 1
subst 3613 3296 3279 3305 3314
refl 3598
law 3615
subst 3612 3307 3279 3614 3616
subst 3601 3602 3280 3610 3617
* 3353 1
+ 3309 1227
= 3619 3620
* 17 519
+ 3622 5
* 3623 1
* 3622 1
+ 3625 59
= 3624 3626
all 3627
spec 80 3306 1158
spec 3628 112 3629
spec 3621 17 3630
subst 3597 3598 3280 3618 3631
= 3578 3317
refl 3577
law 3634
subst 3633 731 3351 3414 3635
subst 3579 3595 3280 3632 3636
subst 3579 3280 3570 3594 3637
= 3575 3317
refl 3574
law 3640
subst 3639 729 731 1158 3641
subst 3576 3577 3570 3638 3642
= 1 3575
* 3428 17
* 3431 112
= 3646 1
+ 3507 146
* 3430 112
+ 3649 859
= 3650 1
+ 3425 146
* 17 3603
+ 3653 859
+ 3653 1
= 3654 3655
= 730 3306
spec 66 127 1158
spec 3657 17 3658
refl 3652
law 3660
subst 3656 146 843 3659 3661
+ 1 859
= 3650 3663
= 3649 1
subst 3665 3501 3425 3506 3512
refl 3648
law 3667
subst 3664 3507 3425 3666 3668
subst 3651 3652 3426 3662 3669
* 3431 1
+ 3508 730
= 3671 3672
* 112 519
+ 3674 5
* 3675 1
* 3674 1
+ 3677 59
= 3676 3678
all 3679
spec 80 2758 1158
spec 3680 127 3681
spec 3673 17 3682
subst 3647 3648 3426 3670 3683
subst 3639 729 3428 3487 3641
subst 3576 3645 3426 3684 3685
subst 3644 3574 3426 3686 3641
+ 1 3258
= 3563 3688
refl 3569
law 3690
subst 3689 146 843 3659 3691
subst 3573 3266 3491 3536 3692
subst 3573 3491 3426 3495 3693
subst 3573 3426 3574 3687 3694
subst 3573 3574 3570 3643 3695
mp 3571 3572 3696
intro 3697
mp 3567 3568 3698
intro 3699
mp 3040 1158 3700
intro 3701
gen 3702
mp 734 1158 3703
intro 3704
dne 3705
mp 3029 1158 3706
intro 3707
gen 3708
mp 737 1158 3709
intro 3710
dne 3711
intro 3712
gen 3713
gen 3714
gen 3715
gen 3716
mp 842 3562 3717
intro 3718
+ 127 112
+ 3720 792
= 3721 814
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
+ 3720 794
= 813 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
+ 512 127
+ 3737 1605
+ 364 127
+ 3739 1607
= 3738 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
+ 3739 1605
= 3748 3042
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
= 3738 3042
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3755 3762
imp 3747 3763
+ 519 364
+ 3765 1635
= 3766 3061
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
= 3766 3070
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3077 3780
imp 3773 3781
all 3782
spec 3107 135 3108
spec 3783 18 3784
spec 3764 25 3785
+ 512 17
+ 3787 1605
+ 364 17
+ 3789 1607
= 3788 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3120 3797
+ 519 17
+ 3799 1635
+ 762 1637
= 3800 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3140 3808
all 3809
+ 133 1665
+ 762 1667
= 3811 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3096 3819
all 3820
all 3821
spec 774 127 1158
spec 3822 112 3823
spec 3810 17 3824
spec 3798 5 3825
mp 802 3826 1158
mp 3736 3786 3827
+ 776 1605
+ 778 1607
= 3829 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3179 3837
+ 17 364
+ 3839 1635
+ 778 1637
= 3840 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3197 3848
all 3849
+ 776 1665
+ 778 1667
= 3851 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3096 3859
all 3860
all 3861
spec 790 127 1158
spec 3862 5 3863
spec 3850 1 3864
spec 3838 17 3865
mp 811 3866 1158
mp 3728 3828 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
gen 3873
gen 3874
mp 828 3719 3875
intro 3876
+ 112 364
+ 3878 792
+ 112 127
+ 3880 794
= 3879 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
+ 2033 1605
+ 127 364
+ 3890 1607
= 3889 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
+ 3878 3121
= 3899 3881
imp 3900 89
all 3901
imp 3902 89
spec 3896 5 1158
spec 3901 1 1158
= 3899 1
+ 17 729
+ 112 3273
= 3908 1
+ 17 731
+ 112 1547
= 3911 1
+ 3306 778
+ 3880 792
= 1 3914
= 3914 1
+ 778 3306
+ 3880 3308
= 3918 1
+ 17 3351
+ 112 3391
+ 3308 113
= 3921 3922
+ 127 8
+ 5 128
= 3924 3925
all 3926
spec 34 17 1158
spec 3927 3306 3928
spec 3923 112 3929
+ 17 3405
+ 127 3308
+ 112 3932
= 3933 113
refl 3931
law 3935
subst 3934 3405 3351 3409 3936
+ 3880 1
+ 112 128
= 3938 3939
+ 127 5
+ 3941 1
= 3942 3924
all 3943
spec 23 17 1158
spec 3944 112 3945
spec 3940 3306 3946
subst 3919 3931 3920 3937 3947
subst 3919 3920 3913 3930 3948
= 3914 3938
refl 779
law 3951
subst 3950 730 3306 3319 3952
subst 3916 3917 3913 3949 3953
subst 3915 779 3913 3954 3952
= 3911 113
refl 3910
law 3957
subst 3956 731 3351 3414 3958
subst 3912 3920 3913 3930 3959
subst 3912 3913 779 3955 3960
= 3908 113
refl 3907
law 3963
subst 3962 729 731 1158 3964
subst 3909 3910 779 3961 3965
+ 2758 776
= 1 3908
+ 17 3428
+ 112 3468
+ 3430 113
= 3970 3971
spec 3927 2758 3928
spec 3972 127 3973
subst 3962 729 3428 3487 3964
subst 3909 3969 3967 3974 3975
subst 3968 3907 3967 3976 3964
+ 776 2758
+ 3878 3430
= 3979 1
+ 17 3476
+ 364 3430
+ 112 3982
= 3983 113
refl 3981
law 3985
subst 3984 3476 3428 3481 3986
+ 3878 1
+ 112 3477
= 3988 3989
spec 3944 127 3945
spec 3990 2758 3991
subst 3980 3981 3969 3987 3992
subst 3980 3969 3967 3974 3993
= 3899 3988
refl 777
law 3996
subst 3995 728 2758 3483 3997
subst 3906 3978 3967 3994 3998
subst 3906 3967 3907 3977 3999
subst 3906 3907 779 3966 4000
mp 780 3905 4001
intro 4002
mp 3903 3904 4003
intro 4004
mp 3898 1158 4005
intro 4006
gen 4007
mp 734 1158 4008
intro 4009
dne 4010
mp 3888 1158 4011
intro 4012
gen 4013
mp 737 1158 4014
intro 4015
dne 4016
intro 4017
gen 4018
gen 4019
gen 4020
gen 4021
mp 791 3877 4022
intro 4023
+ 812 3121
= 4025 3729
imp 4026 89
all 4027
imp 4028 89
spec 3745 5 1158
spec 4027 1 1158
= 4025 1
+ 729 17
+ 3273 112
= 4034 1
+ 731 17
+ 1547 112
= 4037 1
= 1 3721
= 3721 1
+ 1 792
= 3721 4041
spec 3407 17 3408
refl 763
law 4044
subst 4042 762 778 4043 4045
subst 4040 779 3917 3953 4046
subst 4040 3917 3913 3949 4047
subst 4039 763 3913 4048 4045
+ 3351 17
+ 3353 112
= 4051 1
+ 3306 762
+ 3308 3720
= 4054 3391
refl 4053
law 4056
subst 4055 762 778 4043 4057
+ 3353 1
+ 3308 128
= 4059 4060
+ 3623 1
+ 3622 8
= 4062 4063
all 4064
spec 23 3306 1158
spec 4065 112 4066
spec 4061 17 4067
subst 4052 4053 3913 4058 4068
+ 1 112
= 4037 4070
refl 4036
law 4072
subst 4071 731 3351 3414 4073
subst 4038 4050 3913 4069 4074
subst 4038 3913 763 4049 4075
= 4034 4070
refl 4033
law 4078
subst 4077 729 731 1158 4079
subst 4035 4036 763 4076 4080
= 1 4034
+ 3428 17
+ 3431 112
= 4084 1
+ 2758 133
+ 3430 812
= 4087 3468
spec 3479 17 3480
refl 4086
law 4090
subst 4088 133 776 4089 4091
+ 3431 1
+ 3430 3477
= 4093 4094
+ 3675 1
+ 3674 8
= 4096 4097
all 4098
spec 23 2758 1158
spec 4099 127 4100
spec 4095 17 4101
subst 4085 4086 3967 4092 4102
subst 4077 729 3428 3487 4079
subst 4035 4083 3967 4103 4104
subst 4082 4033 3967 4105 4079
+ 1 3121
= 4025 4107
refl 761
law 4109
subst 4108 133 776 4089 4110
subst 4032 777 3978 3998 4111
subst 4032 3978 3967 3994 4112
subst 4032 3967 4033 4106 4113
subst 4032 4033 763 4081 4114
mp 764 4031 4115
intro 4116
mp 4029 4030 4117
intro 4118
mp 3747 1158 4119
intro 4120
gen 4121
mp 734 1158 4122
intro 4123
dne 4124
mp 3736 1158 4125
intro 4126
gen 4127
mp 737 1158 4128
intro 4129
dne 4130
intro 4131
gen 4132
gen 4133
gen 4134
gen 4135
mp 775 4024 4136
intro 4137
= 793 1548
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
= 3112 1608
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 3133 1638
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
+ 690 1665
= 4160 1668
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
* 690 133
+ 519 4168
= 4169 1638
imp 4170 89
all 4171
imp 4172 89
spec 4165 135 1158
* 519 135
+ 512 4175
* 519 25
+ 127 4177
= 4176 4178
spec 4171 25 1158
= 4169 1
* 519 112
+ 512 4182
+ 4183 1605
* 690 127
+ 519 4185
* 690 17
+ 4186 4187
= 4188 1
+ 364 3141
+ 4190 1605
* 690 112
+ 512 4192
+ 4193 4187
= 4194 1
+ 1606 3141
+ 512 4187
+ 4197 4192
= 4198 1
+ 1608 3141
+ 3190 4192
= 4201 1
* 1 519
+ 3622 127
+ 4203 4204
* 690 135
+ 364 4206
= 1 4207
= 4207 1
+ 4203 3622
+ 127 4210
* 5 690
* 112 690
+ 4212 4213
+ 364 4214
= 4215 1
+ 127 3622
+ 4203 4217
+ 364 4213
+ 4212 4219
+ 4212 1
= 4220 4221
spec 3479 3622 3480
refl 4218
law 4224
subst 4222 4217 4204 4223 4225
+ 364 4221
+ 4212 3477
= 4227 4228
+ 512 8
+ 512 1
+ 5 4231
= 4230 4232
all 4233
spec 34 127 1158
spec 4234 4203 4235
spec 4229 3622 4236
subst 4216 4218 4205 4226 4237
= 4207 3477
= 4206 1
* 519 42
* 690 1687
= 4242 1
+ 1607 3141
+ 1635 4192
= 4245 1
+ 4203 3141
+ 4212 4192
= 4248 4221
* 1 690
= 1637 4250
spec 66 519 1158
spec 4251 17 4252
refl 4247
law 4254
subst 4249 3141 3622 4253 4255
+ 1 4192
= 4245 4257
spec 4251 1 4252
refl 4244
law 4260
subst 4258 1607 4203 4259 4261
subst 4246 4247 4210 4256 4262
* 690 8
+ 1635 1637
= 4264 4265
* 945 8
+ 1665 1667
= 4267 4268
all 4269
spec 74 519 1158
spec 4270 1 4271
spec 4266 17 4272
subst 4243 4244 4210 4263 4273
= 4206 1637
= 113 4070
spec 15 17 1158
spec 4276 1 4277
refl 4177
law 4279
subst 4275 25 42 4278 4280
subst 4240 4241 4210 4274 4281
refl 4178
law 4283
subst 4239 4177 4210 4282 4284
subst 4209 4211 4205 4238 4285
subst 4208 4178 4205 4286 4284
+ 4203 127
+ 4288 3622
+ 4212 364
+ 4290 4213
= 4291 1
+ 4290 1
= 4293 4228
* 17 945
+ 4295 5
+ 4296 1
+ 4295 8
= 4297 4298
all 4299
spec 23 4203 1158
spec 4300 127 4301
spec 4294 3622 4302
subst 4292 4218 4205 4226 4303
+ 4288 3141
+ 4290 4192
= 4306 4293
refl 4305
law 4308
subst 4307 3141 3622 4253 4309
= 4201 4257
= 3190 1
+ 127 4203
spec 3479 4203 3480
= 3190 3477
refl 1608
law 4316
subst 4315 1607 4203 4259 4317
subst 4312 4313 4288 4314 4318
refl 4200
law 4320
subst 4311 1608 4288 4319 4321
subst 4202 4305 4289 4310 4322
subst 4202 4289 4205 4304 4323
subst 4202 4205 4178 4287 4324
= 4198 4257
refl 4196
law 4327
subst 4326 1606 1608 1158 4328
subst 4199 4200 4178 4325 4329
* 5 519
+ 3622 364
+ 4331 4332
= 1 4198
+ 4331 364
+ 4335 3622
* 17 690
+ 4337 512
+ 4338 4213
= 4339 1
+ 364 3622
+ 4331 4341
+ 512 4213
+ 4337 4343
+ 4337 1
= 4344 4345
+ 1 512
= 4231 4347
spec 15 364 1158
spec 4348 3622 4349
refl 4342
law 4351
subst 4346 4341 4332 4350 4352
+ 4338 1
+ 4337 4231
= 4354 4355
* 112 945
+ 4357 5
+ 4358 1
+ 4357 8
= 4359 4360
all 4361
spec 23 4331 1158
spec 4362 364 4363
spec 4356 3622 4364
subst 4340 4342 4333 4353 4365
+ 4335 3141
+ 4338 4192
= 4368 4354
refl 4367
law 4370
subst 4369 3141 3622 4253 4371
= 4197 1
+ 364 4331
spec 4348 4331 4349
= 4197 4231
spec 4251 5 4252
refl 1606
law 4378
subst 4376 1605 4331 4377 4379
subst 4373 4374 4335 4375 4380
subst 4326 1606 4335 4381 4328
subst 4199 4367 4336 4372 4382
subst 4199 4336 4333 4366 4383
subst 4334 4196 4333 4384 4328
+ 4332 4331
+ 4213 512
+ 4387 4337
= 4388 1
+ 3622 4335
+ 4213 4345
+ 4213 1
+ 4337 4392
= 4391 4393
* 127 945
+ 4395 8
+ 4395 1
+ 5 4397
= 4396 4398
all 4399
spec 34 3622 1158
spec 4400 4331 4401
spec 4394 364 4402
+ 3622 4374
+ 512 4337
+ 4213 4405
= 4406 4392
refl 4404
law 4408
subst 4407 4374 4335 4375 4409
+ 4387 1
+ 4213 4231
= 4411 4412
+ 4395 5
+ 4414 1
= 4415 4396
all 4416
spec 23 3622 1158
spec 4417 364 4418
spec 4413 4331 4419
subst 4389 4404 4390 4410 4420
subst 4389 4390 4333 4403 4421
+ 4332 1605
+ 4387 4187
= 4424 4411
refl 4423
law 4426
subst 4425 1605 4331 4377 4427
+ 1 4187
= 4194 4429
= 4193 1
= 4193 4231
refl 4190
law 4433
subst 4432 3141 3622 4253 4434
subst 4431 4341 4332 4350 4435
refl 4191
law 4437
subst 4430 4190 4332 4436 4438
subst 4195 4423 4386 4428 4439
subst 4195 4386 4333 4422 4440
subst 4195 4333 4196 4385 4441
subst 4195 4196 4178 4330 4442
= 4188 4429
refl 4184
law 4445
subst 4444 4183 4190 1158 4446
subst 4189 4191 4178 4443 4447
+ 3674 512
+ 4331 4449
= 1 4188
+ 4449 4331
* 127 690
+ 4453 519
+ 4454 4337
= 4455 1
+ 4331 512
+ 3674 4457
+ 4453 4345
+ 4453 1
+ 4337 4460
= 4459 4461
* 364 945
+ 4463 8
+ 4463 1
+ 5 4465
= 4464 4466
all 4467
spec 34 3674 1158
spec 4468 4331 4469
spec 4462 512 4470
+ 512 4331
+ 3674 4472
+ 519 4337
+ 4453 4474
= 4475 4460
+ 1 519
= 2493 4477
spec 15 512 1158
spec 4478 4331 4479
refl 4473
law 4481
subst 4476 4472 4457 4480 4482
+ 4454 1
+ 4453 2493
= 4484 4485
+ 4463 5
+ 4487 1
= 4488 4464
all 4489
spec 23 3674 1158
spec 4490 512 4491
spec 4486 4331 4492
subst 4456 4473 4458 4483 4493
subst 4456 4458 4450 4471 4494
+ 4449 1605
+ 4454 4187
= 4497 4484
refl 4496
law 4499
subst 4498 1605 4331 4377 4500
= 4186 1
+ 512 3674
spec 4478 3674 4479
= 4186 2493
spec 4251 112 4252
refl 4183
law 4507
subst 4505 4182 3674 4506 4508
subst 4502 4503 4449 4504 4509
subst 4444 4183 4449 4510 4446
subst 4189 4496 4452 4501 4511
subst 4189 4452 4450 4495 4512
subst 4451 4184 4450 4513 4446
+ 4331 3674
+ 512 4515
+ 4337 4453
+ 519 4517
= 4518 1
+ 4331 4503
+ 519 4453
+ 4337 4521
= 4522 4345
refl 4520
law 4524
subst 4523 4503 4449 4504 4525
+ 519 4345
+ 4337 2493
= 4527 4528
+ 690 8
+ 5 2498
= 4530 4531
all 4532
spec 34 512 1158
spec 4533 4331 4534
spec 4529 3674 4535
subst 4519 4520 4450 4526 4536
= 4169 2493
= 4168 1
* 519 1687
* 690 776
= 4541 1
+ 1605 4182
+ 4187 4185
= 4544 1
+ 4331 4182
+ 4337 4185
= 4547 4345
refl 4546
law 4549
subst 4548 4182 3674 4506 4550
+ 1 4185
= 4544 4552
refl 4543
law 4554
subst 4553 1605 4331 4377 4555
subst 4545 4546 4515 4551 4556
* 690 25
+ 4187 1637
= 4558 4559
spec 4270 5 4271
spec 4560 112 4561
subst 4542 4543 4515 4557 4562
= 4168 1637
spec 3407 5 3408
refl 4175
law 4566
subst 4564 135 1687 4565 4567
subst 4539 4540 4515 4563 4568
refl 4176
law 4570
subst 4538 4175 4515 4569 4571
subst 4181 4516 4450 4537 4572
subst 4181 4450 4184 4514 4573
subst 4181 4184 4178 4448 4574
mp 4179 4180 4575
intro 4576
mp 4173 4174 4577
intro 4578
mp 4167 1158 4579
intro 4580
gen 4581
mp 1611 1158 4582
intro 4583
dne 4584
mp 4159 1158 4585
intro 4586
gen 4587
mp 1614 1158 4588
intro 4589
dne 4590
mp 4152 1158 4591
intro 4592
gen 4593
mp 734 1158 4594
intro 4595
dne 4596
mp 4145 1158 4597
intro 4598
gen 4599
mp 737 1158 4600
intro 4601
dne 4602
intro 4603
intro 4604
gen 4605
gen 4606
gen 4607
gen 4608
mp 760 4138 4609
intro 4610
* 17 0
+ 5 4612
+ 5 70
= 4613 4614
imp 4615 89
all 4616
imp 4617 89
spec 723 0 1158
* 5 0
+ 1 4620
= 4621 4621
spec 4616 0 1158
refl 4621
law 4624
mp 4622 4623 4625
intro 4626
mp 4618 4619 4627
intro 4628
gen 4629
gen 4630
mp 727 4611 4631
intro 4632
imp 363 268
imp 229 4634
all 4635
+ 3789 1
= 4637 5
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 4644 89
imp 229 4645
imp 4646 89
imp 4647 89
all 4648
+ 2440 1
= 4650 5
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 271 4655
imp 4656 89
imp 4657 89
imp 229 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
spec 281 113 1158
spec 4663 5 4664
* 563 5
s 4666
= 562 4667
imp 4668 89
all 4669
imp 4670 89
* 1 4667
+ 4672 127
= 17 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4671 4678
imp 4679 89
= 169 519
imp 4681 89
all 4682
imp 4683 89
* 168 690
s 4685
= 7 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 5
= 945 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
imp 4699 325
imp 4684 4700
all 4701
all 4702
imp 4703 89
imp 4680 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 699 650
imp 683 4713
all 4714
all 4715
imp 4716 89
all 4717
= 3477 5
imp 4719 89
all 4720
imp 4721 89
= 8 364
imp 4723 89
all 4724
imp 4725 89
imp 4726 268
imp 229 4727
all 4728
= 4231 5
imp 4730 89
all 4731
imp 4732 89
imp 4699 650
imp 4684 4734
all 4735
all 4736
imp 4737 89
all 4738
imp 4739 89
imp 4733 4740
imp 4729 4741
imp 229 4742
= 2493 5
imp 4744 89
all 4745
imp 4746 89
* 168 945
s 4748
= 7 4749
imp 4750 89
all 4751
imp 4752 89
* 1 4749
+ 4754 5
= 897 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
imp 4762 650
imp 511 4763
all 4764
all 4765
imp 4766 89
all 4767
imp 4768 89
imp 4747 4769
imp 271 4770
imp 229 4771
all 4772
= 904 521
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 518 4778
imp 4779 89
imp 4780 650
imp 511 4781
all 4782
all 4783
imp 4784 89
all 4785
imp 4786 89
imp 2563 4787
imp 271 4788
imp 229 4789
all 4790
all 4791
spec 663 127 1158
spec 4792 112 4793
spec 4773 17 4794
spec 4743 1 4795
mp 229 4796 1158
mp 4636 4797 1158
= 3477 3789
imp 4799 89
all 4800
imp 4801 89
= 4231 2440
imp 4803 89
all 4804
imp 4805 89
imp 4654 4733
imp 4806 4807
= 2493 17
imp 4809 89
all 4810
imp 4811 89
imp 108 4747
imp 4812 4813
all 4814
spec 125 127 1158
spec 4815 3941 4816
spec 4808 1 4817
= 3941 3941
spec 4800 5 1158
refl 3941
law 4821
mp 4819 4820 4822
intro 4823
mp 4802 4818 4824
mp 4641 4825 1158
mp 4722 4798 4826
* 1616 5
s 4828
= 1883 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 364
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
= 169 690
imp 4843 89
all 4844
imp 4845 89
imp 4762 325
imp 4846 4847
all 4848
all 4849
imp 4850 89
imp 4842 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
* 563 112
s 4860
= 562 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 127
= 5 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
= 7 381
imp 4875 89
all 4876
imp 4877 89
* 1 381
+ 4879 5
= 127 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4878 4885
imp 4886 89
= 112 4880
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4878 4892
imp 4893 89
imp 4887 4894
imp 4684 4895
all 4896
all 4897
imp 4898 89
imp 4874 4899
imp 4900 89
imp 4901 89
all 4902
imp 4726 416
imp 229 4904
all 4905
= 8 512
imp 4907 89
all 4908
imp 4909 89
imp 4910 497
imp 229 4911
all 4912
* 1616 127
s 4914
= 169 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 17
= 5 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
= 364 521
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 518 4933
imp 4934 89
imp 4935 535
imp 4846 4936
all 4937
all 4938
imp 4939 89
imp 4928 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 264 4945
imp 4913 4946
imp 493 4947
imp 264 368
imp 229 4949
all 4950
= 169 384
imp 4952 89
all 4953
imp 4954 89
* 1 384
+ 4956 17
= 5 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4955 4962
imp 4963 89
= 512 692
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 689 4969
imp 4970 89
= 112 692
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 689 4976
imp 4977 89
imp 4971 4978
imp 511 4979
all 4980
all 4981
imp 4982 89
imp 4964 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 363 4988
imp 4951 4989
imp 359 4990
all 4991
spec 551 1 1158
spec 550 5 4993
spec 4992 112 4994
spec 4948 17 4995
mp 225 4996 1158
mp 4906 4997 1158
= 4650 17
imp 4999 89
all 5000
imp 5001 89
= 113 2440
imp 5003 89
all 5004
imp 5005 89
+ 519 127
= 128 5007
imp 5008 89
all 5009
imp 5010 89
+ 5007 1
= 5012 5
imp 5013 89
all 5014
imp 5015 89
imp 5016 635
imp 5011 5017
= 3477 17
imp 5019 89
all 5020
imp 5021 89
imp 108 4722
imp 5022 5023
all 5024
spec 125 17 1158
spec 5025 3789 5026
spec 5018 5 5027
= 3839 3789
spec 5004 364 1158
spec 4276 364 4277
mp 5029 5030 5031
intro 5032
mp 5006 5028 5033
mp 5002 5034 1158
mp 117 4998 5035
* 1646 5
s 5037
= 1707 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 512
= 17 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 169 945
imp 5052 89
all 5053
imp 5054 89
* 168 897
s 5056
= 7 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 5
= 904 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
imp 5070 325
imp 5055 5071
all 5072
all 5073
imp 5074 89
imp 5051 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
spec 5081 1 1158
imp 4699 4894
imp 4684 5085
all 5086
all 5087
imp 5088 89
imp 4874 5089
imp 5090 89
spec 4854 17 1158
mp 4874 1158 1158
= 665 690
imp 5094 89
all 5095
imp 5096 89
= 364 962
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 960 5102
imp 5103 89
= 127 962
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 960 5109
imp 5110 89
imp 5104 5111
imp 5097 5112
= 364 692
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 689 5118
imp 5119 89
imp 4971 5120
imp 5055 5121
all 5122
spec 5123 5 1158
spec 5113 1 5124
mp 4684 5125 1158
* 283 945
s 5127
= 7 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 5
= 897 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
imp 5141 5104
imp 5097 5142
imp 5070 4971
imp 5055 5144
all 5145
spec 5146 5 1158
spec 5143 1 5147
mp 4684 5148 1158
mp 4699 5149 1158
mp 4887 5126 5150
intro 5151
intro 5152
gen 5153
gen 5154
mp 5088 5093 5155
intro 5156
mp 5091 5092 5157
intro 5158
mp 4856 5084 5159
intro 5160
intro 5161
mp 4898 1158 1158
intro 5163
intro 5164
mp 4900 1158 5165
intro 5166
dne 5167
mp 4898 5162 5168
intro 5169
intro 5093
intro 5171
mp 4900 1158 5172
intro 5173
dne 5174
mp 4874 5170 5175
intro 5176
mp 4901 5177 1158
mp 5083 1158 5178
intro 5179
gen 5180
mp 4903 5036 5181
intro 5182
dne 5183
mp 4859 1158 5184
intro 5185
gen 5186
mp 4718 4827 5187
intro 5188
dne 5189
intro 5190
mp 4641 1158 1158
intro 5192
intro 5193
mp 4643 1158 5194
intro 5195
dne 5196
mp 4641 5191 5197
intro 5198
mp 4636 1158 1158
intro 5200
intro 5201
mp 4643 1158 5202
intro 5203
dne 5204
mp 4636 5199 5205
intro 5206
mp 4644 1158 1158
intro 5208
intro 5209
mp 4646 1158 5210
intro 5211
dne 5212
mp 4644 5207 5213
intro 5214
mp 229 1158 1158
intro 5216
intro 5217
mp 4646 1158 5218
intro 5219
dne 5220
mp 229 5215 5221
intro 5222
mp 4647 5223 1158
mp 4712 1158 5224
intro 5225
gen 5226
mp 4649 4665 5227
intro 5228
dne 5229
gen 5230
gen 5231
gen 5232
gen 5233
mp 716 4633 5234
intro 5235
= 169 127
imp 5237 89
all 5238
imp 5239 89
imp 699 4894
imp 5240 5241
all 5242
all 5243
imp 5244 89
all 5245
imp 5246 89
imp 264 5247
all 5248
= 25 17
imp 5250 89
all 5251
imp 5252 89
spec 5248 5 1158
spec 92 5 1158
mp 5253 5254 5255
intro 5256
= 169 561
imp 5258 89
all 5259
imp 5260 89
imp 5261 5241
all 5262
all 5263
imp 5264 89
all 5265
imp 5266 89
imp 423 5267
imp 5248 5268
all 5269
= 2 17
imp 5271 89
all 5272
imp 5273 89
= 169 0
imp 5275 89
all 5276
imp 5277 89
imp 5278 651
all 5279
all 5280
imp 5281 89
all 5282
imp 5283 89
imp 5274 5284
ind 5248
= 512 4880
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 4878 5291
imp 5292 89
= 0 318
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 307 5298
imp 5299 89
imp 5293 5300
imp 5278 5301
all 5302
all 5303
spec 5282 0 1158
= 169 17
imp 5306 89
all 5307
imp 5308 89
spec 181 5 1158
= 665 0
imp 5311 89
all 5312
imp 5313 89
= 665 5
imp 5315 89
all 5316
imp 5317 89
imp 97 5318
imp 5314 5319
= 562 17
imp 5321 89
all 5322
imp 5323 89
= 562 5
imp 5325 89
all 5326
imp 5327 89
imp 108 5328
imp 5324 5329
all 5330
spec 125 6 1158
spec 5331 0 5332
spec 5320 5 5333
mp 5278 5334 1158
spec 97 5 1158
mp 5274 5335 5336
mp 5309 5310 5337
intro 5338
dne 5339
intro 5340
intro 5341
gen 5342
gen 5343
mp 5304 5305 5344
intro 5345
intro 5346
mp 5285 5286 5347
mp 264 1158 1158
= 169 563
imp 5350 89
all 5351
imp 5352 89
imp 4699 535
imp 5353 5354
all 5355
all 5356
imp 5357 89
all 5358
imp 5359 89
imp 969 89
all 5361
imp 699 89
all 5363
imp 5364 89
= 945 318
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 307 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
all 5375
spec 335 364 1158
spec 5376 127 5377
spec 5365 5 5378
= 169 1616
imp 5380 89
all 5381
imp 5382 89
imp 4762 4978
imp 5383 5384
all 5385
all 5386
imp 5387 89
all 5388
imp 5389 89
* 561 364
s 5391
= 169 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 17
= 5 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 5120 4978
imp 683 5406
all 5407
all 5408
imp 5409 89
imp 5405 5410
imp 5411 89
imp 5412 89
all 5413
= 216 364
imp 5415 89
all 5416
imp 5417 89
= 59 512
imp 5419 89
all 5420
imp 5421 89
imp 4726 5422
imp 229 5423
all 5424
* 563 512
s 5426
= 169 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 17
= 5 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
= 512 4692
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 4690 5445
imp 5446 89
= 112 4692
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 4690 5452
imp 5453 89
imp 5447 5454
imp 4684 5455
all 5456
all 5457
imp 5458 89
imp 5440 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 4726 5464
imp 5425 5465
imp 5418 5466
= 216 512
imp 5468 89
all 5469
imp 5470 89
= 59 519
imp 5472 89
all 5473
imp 5474 89
imp 264 5475
imp 229 5476
all 5477
* 283 519
s 5479
= 169 5480
imp 5481 89
all 5482
imp 5483 89
* 1 5480
+ 5485 17
= 5 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5484 5491
imp 5492 89
= 519 4755
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 4753 5498
imp 5499 89
= 112 4755
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 4753 5505
imp 5506 89
imp 5500 5507
imp 511 5508
all 5509
all 5510
imp 5511 89
imp 5493 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 4910 5517
imp 5478 5518
imp 5471 5519
all 5520
= 690 521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 518 5526
imp 5527 89
imp 5528 535
imp 511 5529
all 5530
all 5531
imp 5532 89
imp 507 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 264 5538
imp 500 5539
imp 493 5540
all 5541
all 5542
spec 551 5 1158
spec 5543 112 5544
spec 5521 17 5545
spec 5467 1 5546
mp 359 5547 1158
= 8 519
imp 5549 89
all 5550
imp 5551 89
imp 5552 5422
imp 229 5553
spec 5554 1 1158
mp 229 5555 1158
= 128 512
imp 5557 89
all 5558
imp 5559 89
= 25 364
imp 5561 89
all 5562
imp 5563 89
imp 4722 108
imp 5564 5565
spec 125 1 1158
spec 124 112 5567
spec 5566 364 5568
mp 363 5569 1158
mp 5560 5570 1158
mp 4910 5556 5571
intro 5572
intro 5573
gen 5574
mp 371 5548 5575
= 2493 127
imp 5577 89
all 5578
imp 5579 89
= 25 690
imp 5581 89
all 5582
imp 5583 89
imp 2563 108
imp 5584 5585
spec 124 512 5567
spec 5586 112 5587
* 561 519
s 5589
= 7 5590
imp 5591 89
all 5592
imp 5593 89
* 1 5590
+ 5595 5
= 690 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
= 8 690
imp 5604 89
all 5605
imp 5606 89
imp 5603 5607
= 8 945
imp 5609 89
all 5610
imp 5611 89
imp 4699 5612
all 5613
= 897 318
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 307 5619
imp 5620 89
= 8 897
imp 5622 89
all 5623
imp 5624 89
imp 5621 5625
all 5626
all 5627
spec 556 512 1158
spec 5628 364 5629
spec 5614 17 5630
spec 5608 1 5631
mp 969 5632 1158
mp 5552 5588 5633
mp 5580 5634 1158
mp 363 5576 5635
= 169 1646
imp 5637 89
all 5638
imp 5639 89
imp 5070 5454
imp 5640 5641
all 5642
all 5643
imp 5644 89
all 5645
imp 5646 89
spec 5645 1 1158
= 5 364
imp 5649 89
= 665 519
imp 5651 89
all 5652
imp 5653 89
= 512 1025
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 1024 5659
imp 5660 89
= 127 1025
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 1024 5666
imp 5667 89
imp 5661 5668
imp 5654 5669
= 364 4755
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 4753 5675
imp 5676 89
imp 5500 5677
imp 4846 5678
all 5679
spec 5680 5 1158
spec 5670 1 5681
mp 683 5682 1158
imp 913 5661
imp 5654 5684
imp 1587 5500
imp 4846 5686
all 5687
spec 5688 5 1158
spec 5685 1 5689
mp 683 5690 1158
mp 4762 5691 1158
mp 5120 5683 5692
intro 5693
= 25 512
imp 5695 89
all 5696
imp 5697 89
imp 1290 89
imp 5699 5318
imp 121 5700
spec 210 5 1158
spec 5701 364 5702
= 665 6
imp 5704 89
all 5705
imp 5706 89
imp 5707 121
spec 252 5 1158
spec 5708 364 5709
mp 5383 5710 1158
mp 5698 5703 5711
mp 5650 5712 1158
mp 683 5694 5713
mp 4978 1158 5714
intro 5715
* 6 690
s 5717
= 169 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 17
= 127 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
subst 1250 5 364 1158 1367
* 1616 945
s 5733
= 7 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 5
= 897 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
* 1646 690
s 5748
= 7 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 5
= 127 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
= 562 5734
imp 5763 89
all 5764
imp 5765 89
+ 5739 127
= 897 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
= 1883 1648
imp 5775 89
all 5776
imp 5777 89
+ 1653 364
= 904 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5778 5784
imp 5785 89
= 127 1
imp 1661 5787
imp 5786 5788
= 169 2220
imp 5790 89
all 5791
imp 5792 89
+ 2225 17
= 880 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
imp 2233 104
imp 5801 5802
all 5803
spec 1338 364 1360
spec 5804 112 5805
spec 5789 1 5806
mp 5774 5807 1158
mp 5747 5808 1158
subst 5762 112 1 5809 1158
intro 5810
* 6 897
s 5812
= 169 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 17
= 904 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
subst 1688 364 5 5732 2031
subst 5826 5 364 5827 1158
mp 5747 5811 5828
subst 5731 364 5 5732 5829
mp 4978 1158 5830
intro 5831
mp 5650 5716 5832
intro 5833
dne 5834
intro 5835
intro 5836
gen 5837
gen 5838
mp 5387 5648 5839
intro 5840
intro 5841
mp 5409 1158 1158
intro 5843
intro 5844
mp 5411 1158 5845
intro 5846
dne 5847
mp 5409 5842 5848
intro 5849
mp 5405 1158 1158
intro 5851
intro 5852
mp 5411 1158 5853
intro 5854
dne 5855
mp 5405 5850 5856
intro 5857
mp 5412 5858 1158
mp 5647 1158 5859
intro 5860
gen 5861
mp 5414 5636 5862
intro 5863
dne 5864
mp 5390 1158 5865
intro 5866
gen 5867
mp 5362 5379 5868
intro 5869
dne 5870
mp 5360 1158 5871
intro 5872
gen 5873
mp 5246 5349 5874
intro 5875
dne 5876
intro 5877
= 25 168
imp 5879 89
all 5880
imp 5881 89
imp 186 108
imp 5882 5883
spec 124 193 5567
spec 5884 17 5885
spec 102 1 1158
mp 102 5886 5887
mp 423 5888 1158
mp 264 5878 5889
intro 5890
intro 5891
gen 5892
mp 5270 5348 5893
mp 5249 5257 5894
intro 5895
intro 5896
intro 5897
gen 5898
gen 5899
gen 5900
gen 5901
mp 664 5236 5902
intro 5903
+ 470 5
= 5905 364
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 616 5910
imp 5911 89
+ 470 17
= 5913 364
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 460 5918
imp 5919 89
= 665 5392
imp 5921 89
all 5922
imp 5923 89
* 5392 1
+ 5925 112
= 5926 512
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
= 7 5392
imp 5934 89
all 5935
imp 5936 89
+ 5925 5
= 5938 512
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5945 1290
imp 5933 5946
* 5427 1
+ 5948 17
= 5949 519
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5431 5954
imp 5955 89
= 7 5427
imp 5957 89
all 5958
imp 5959 89
+ 5948 5
= 5961 519
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
imp 5968 104
imp 5956 5969
all 5970
= 587 690
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 586 5976
imp 5977 89
= 289 690
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 287 5983
imp 5984 89
imp 5985 104
imp 5978 5986
all 5987
all 5988
spec 606 127 1158
spec 5989 302 5990
spec 5971 5 5991
spec 5947 1 5992
+ 5397 5
= 512 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5937 5999
imp 6000 89
imp 6001 5945
* 514 1
+ 6003 5
= 6004 519
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 518 6009
imp 6010 89
imp 528 6011
all 6012
= 690 318
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 307 6018
imp 6019 89
= 309 690
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 307 6025
imp 6026 89
imp 6020 6027
all 6028
all 6029
spec 611 127 1158
spec 6030 112 6031
spec 6013 17 6032
spec 6002 5 6033
mp 469 6034 1158
mp 5920 5993 6035
spec 6002 1 6033
mp 624 6037 1158
mp 5912 6036 6038
intro 6039
intro 6040
gen 6041
gen 6042
gen 6043
gen 6044
gen 6045
mp 631 5904 6046
intro 6047
mp 307 1158 1158
intro 6049
intro 6050
mp 324 1158 6051
intro 6052
dne 6053
mp 307 1158 6054
mp 322 1158 1158
intro 6056
intro 6057
mp 324 1158 6058
intro 6059
dne 6060
spec 5915 1 1158
* 428 5
+ 6063 17
= 6064 1
subst 2043 127 318 1158 2341
= 6064 42
= 470 461
spec 66 303 1158
spec 6068 1 6069
refl 309
law 6071
subst 6067 308 317 6070 6072
subst 6065 318 127 6066 6073
mp 310 6062 6074
intro 6075
mp 5917 1158 6076
intro 6077
gen 6078
mp 321 6061 6079
intro 6080
dne 6081
mp 313 6055 6082
intro 6083
intro 6084
gen 6085
gen 6086
gen 6087
gen 6088
mp 612 6048 6089
intro 6090
imp 573 89
all 6092
= 112 17
+ 568 17
= 569 6095
= 3406 4070
= 127 112
imp 6097 6098
= 3478 13
= 364 5
imp 6100 6101
all 6102
spec 46 112 1158
spec 6103 17 6104
spec 6099 568 6105
* 563 17
+ 6107 127
= 6108 1
* 563 1
+ 6110 112
+ 6107 112
= 6111 6112
imp 264 1290
imp 121 6114
spec 214 5 1158
spec 6115 1 6116
= 665 563
imp 6118 89
all 6119
imp 6120 89
= 562 1616
imp 6122 89
all 6123
imp 6124 89
+ 4666 112
= 6126 512
+ 6110 127
= 6128 512
imp 6129 204
imp 6127 6130
imp 6125 6131
= 1883 1646
imp 6133 89
all 6134
imp 6135 89
+ 4828 127
= 6137 519
* 1616 1
+ 6139 364
= 6140 519
imp 6141 204
imp 6138 6142
imp 6136 6143
all 6144
= 1707 1721
imp 6146 89
all 6147
imp 6148 89
+ 5037 364
= 6150 690
* 1646 1
+ 6152 17
= 6153 690
imp 6154 204
imp 6151 6155
imp 6149 6156
all 6157
all 6158
= 562 1753
imp 6160 89
all 6161
imp 6162 89
* 1721 5
+ 6164 112
= 6165 945
* 1721 1
+ 6167 17
= 6168 945
imp 6169 204
imp 6166 6170
imp 6163 6171
all 6172
all 6173
all 6174
= 569 897
= 572 897
imp 6177 204
imp 6176 6178
imp 567 6179
all 6180
all 6181
all 6182
all 6183
spec 581 364 1158
spec 6184 127 6185
spec 6175 17 6186
spec 6159 112 6187
spec 6145 1 6188
spec 6132 5 6189
mp 6121 6190 1158
mp 573 6191 1158
mp 570 6192 1158
mp 108 6117 6193
= 1883 1616
imp 6195 89
all 6196
imp 6197 89
= 6108 512
= 6111 512
imp 6200 264
imp 6199 6201
imp 6198 6202
= 1707 1646
imp 6204 89
all 6205
imp 6206 89
+ 4828 364
= 6208 519
+ 6139 127
= 6210 519
imp 6211 204
imp 6209 6212
imp 6207 6213
all 6214
= 1720 1721
imp 6216 89
all 6217
imp 6218 89
+ 5037 512
= 6220 690
imp 6221 6155
imp 6219 6222
all 6223
all 6224
spec 6175 112 6186
spec 6225 17 6226
spec 6215 5 6227
spec 6203 1 6228
mp 567 6229 1158
mp 570 6230 1158
mp 573 6231 1158
mp 204 6194 6232
subst 1250 5 1 6233 1367
subst 1377 1 5 6234 1477
refl 6095
law 6236
subst 6113 5 1 6235 6237
= 1 6126
refl 572
law 6240
subst 6239 572 364 1158 6241
subst 1750 572 6095 6238 6242
subst 6109 364 6095 6243 1158
mp 6096 6106 6244
mp 6094 1158 6245
intro 6246
gen 6247
mp 6093 1158 6248
intro 6249
dne 6250
mp 37 1158 6251
intro 6252
gen 6253
mp 590 1158 6254
intro 6255
dne 6256
intro 6257
mp 598 1158 1158
intro 6259
intro 6260
mp 600 1158 6261
intro 6262
dne 6263
mp 598 6258 6264
intro 6265
mp 287 1158 1158
intro 6267
intro 6268
mp 600 1158 6269
intro 6270
dne 6271
mp 287 6266 6272
intro 6273
mp 601 6274 1158
intro 6275
mp 591 1158 1158
intro 6277
intro 6278
mp 593 1158 6279
intro 6280
dne 6281
mp 591 6276 6282
intro 6283
mp 586 1158 1158
intro 6285
intro 6286
mp 593 1158 6287
intro 6288
dne 6289
mp 586 6284 6290
intro 6291
mp 594 6292 1158
intro 6293
intro 6294
gen 6295
gen 6296
gen 6297
gen 6298
mp 607 6091 6299
intro 6300
s 6108
+ 6302 1
= 6303 6108
imp 6304 89
all 6305
imp 6306 89
spec 181 569 1158
+ 6126 1
= 6309 6108
imp 6310 89
all 6311
imp 6312 89
= 6303 6126
imp 6314 89
all 6315
imp 6316 89
* 1616 112
+ 6318 364
s 6319
+ 6320 1
* 1616 17
+ 6322 127
= 6321 6323
imp 6324 89
all 6325
imp 6326 89
+ 6323 1
= 6328 5
imp 6329 89
all 6330
imp 6331 89
= 6321 5
imp 6333 89
all 6334
imp 6335 89
imp 6332 6336
imp 6327 6337
* 1646 127
+ 6339 512
s 6340
+ 6341 1
= 6342 17
imp 6343 89
all 6344
imp 6345 89
= 6342 5
imp 6347 89
all 6348
imp 6349 89
imp 108 6350
imp 6346 6351
all 6352
s 569
spec 125 6354 1158
spec 6353 572 6355
spec 6338 569 6356
+ 6107 563
+ 6358 1
= 6359 6126
imp 6360 89
all 6361
imp 6362 89
= 6303 6358
imp 6364 89
all 6365
imp 6366 89
+ 6318 1616
= 6321 6368
imp 6369 89
all 6370
imp 6371 89
+ 6368 1
= 6373 5
imp 6374 89
all 6375
imp 6376 89
imp 6377 6336
imp 6372 6378
+ 568 561
spec 6353 6380 6355
spec 6379 572 6381
+ 6107 561
+ 6383 1
= 6384 6358
imp 6385 89
all 6386
imp 6387 89
= 6303 6383
imp 6389 89
all 6390
imp 6391 89
+ 6318 563
= 6321 6393
imp 6394 89
all 6395
imp 6396 89
+ 6393 1
= 6398 5
imp 6399 89
all 6400
imp 6401 89
imp 6402 6336
imp 6397 6403
+ 568 283
spec 6353 6405 6355
spec 6404 6380 6406
= 6354 6405
= 6302 1
imp 6409 6336
spec 110 6354 1158
spec 6410 6405 6411
= 1 6383
addS 568 112
law 6414
refl 6405
law 6416
subst 6413 6405 6354 6415 6417
mp 6408 6412 6418
mp 6392 6407 6419
+ 6107 1
= 6421 6107
imp 6422 89
all 6423
imp 6424 89
+ 6318 1
= 6426 6318
imp 6427 89
all 6428
imp 6429 89
= 1883 5
imp 6431 89
all 6432
imp 6433 89
+ 6318 5
= 6398 6435
imp 6436 89
all 6437
imp 6438 89
imp 6434 6439
imp 6430 6440
+ 6339 1
= 6442 6339
imp 6443 89
all 6444
imp 6445 89
+ 6339 17
+ 6447 1
+ 6339 5
= 6448 6449
imp 6450 89
all 6451
imp 6452 89
imp 108 6453
imp 6446 6454
all 6455
* 1721 364
+ 6457 1
= 6458 112
imp 6459 89
all 6460
imp 6461 89
+ 6457 17
+ 6463 1
= 6464 135
imp 6465 89
all 6466
imp 6467 89
imp 108 6468
imp 6462 6469
all 6470
all 6471
spec 144 568 1158
spec 6472 568 6473
spec 6456 283 6474
spec 6441 561 6475
spec 92 568 1158
mp 6425 6476 6477
mp 567 6478 1158
mp 6388 6420 6479
mp 6367 6382 6480
+ 4666 1
= 6482 6126
imp 6483 89
all 6484
imp 6485 89
= 6359 4666
imp 6487 89
all 6488
imp 6489 89
= 6373 6322
imp 6491 89
all 6492
imp 6493 89
+ 6322 1
= 6495 5
imp 6496 89
all 6497
imp 6498 89
imp 6499 6377
imp 6494 6500
+ 6339 1646
+ 6502 1
= 6503 17
imp 6504 89
all 6505
imp 6506 89
= 6503 5
imp 6508 89
all 6509
imp 6510 89
imp 108 6511
imp 6507 6512
all 6513
spec 125 6380 1158
spec 6514 571 6515
spec 6501 572 6516
* 563 168
+ 6518 1
= 6519 4666
imp 6520 89
all 6521
imp 6522 89
= 6359 6518
imp 6524 89
all 6525
imp 6526 89
* 1616 283
= 6373 6528
imp 6529 89
all 6530
imp 6531 89
+ 6528 1
= 6533 5
imp 6534 89
all 6535
imp 6536 89
imp 6537 6377
imp 6532 6538
* 561 6
spec 6514 6540 6515
spec 6539 571 6541
= 6380 6540
= 6358 1
imp 6544 6377
spec 110 6380 1158
spec 6545 6540 6546
= 1 6518
mulS 561 5
law 6549
refl 6540
law 6551
subst 6548 6540 6380 6550 6552
mp 6543 6547 6553
mp 6527 6542 6554
= 1883 563
imp 6556 89
all 6557
imp 6558 89
= 1707 1616
imp 6560 89
all 6561
imp 6562 89
= 6533 4828
imp 6564 89
all 6565
imp 6566 89
imp 5318 6567
imp 6563 6568
= 1720 1646
imp 6570 89
all 6571
imp 6572 89
* 1646 17
+ 6574 1
= 6575 5037
imp 6576 89
all 6577
imp 6578 89
imp 108 6579
imp 6573 6580
all 6581
= 1878 112
imp 6583 89
all 6584
imp 6585 89
* 1721 17
+ 6587 1
= 6588 148
imp 6589 89
all 6590
imp 6591 89
imp 108 6592
imp 6586 6593
all 6594
all 6595
spec 157 561 1158
spec 6596 561 6597
spec 6582 6 6598
spec 6569 1 6599
spec 92 561 1158
mp 6559 6600 6601
mp 186 6602 1158
mp 6523 6555 6603
mp 6490 6517 6604
= 572 572
spec 6484 17 1158
mp 6606 6607 6241
intro 6608
mp 6486 6605 6609
mp 6363 6481 6610
mp 6317 6357 6611
= 572 569
= 6126 1
imp 6614 6332
spec 110 572 1158
spec 6615 569 6616
= 1 6108
refl 569
law 6619
subst 6618 569 364 1158 6620
subst 6614 364 569 6621 1158
mp 6613 6617 6622
mp 6313 6612 6623
mp 6307 6308 6624
intro 6625
imp 204 89
spec 559 1 1158
spec 558 5 6628
mp 6627 6629 1158
mp 186 6626 6630
intro 6631
dne 6632
intro 6633
intro 6634
intro 6635
gen 6636
gen 6637
gen 6638
gen 6639
gen 6640
gen 6641
mp 582 6301 6642
intro 6643
imp 1377 89
spec 210 1 1158
spec 209 5 6646
imp 272 264
spec 206 5 1158
spec 6648 1 6649
mp 200 6650 1158
mp 204 6647 6651
imp 1290 121
spec 110 5 1158
spec 6653 1 6654
subst 1377 1 5 1158 1477
mp 104 6655 6656
mp 108 1158 6657
intro 6658
mp 6645 6652 6659
intro 6660
gen 6661
gen 6662
mp 560 6644 6663
intro 6664
+ 5 317
= 6666 127
spec 5562 317 1158
* 5 428
+ 17 6669
= 6670 1
= 25 42
spec 15 5 1158
spec 6672 317 6673
subst 6671 318 127 6066 6674
mp 6667 6668 6675
intro 6676
mp 5564 1158 6677
intro 6678
gen 6679
mp 321 6061 6680
intro 6681
dne 6682
intro 6683
gen 6684
gen 6685
gen 6686
gen 6687
mp 557 6665 6688
intro 6689
= 7 127
imp 6691 89
all 6692
imp 6693 89
* 6 364
s 6695
* 6696 1
* 5392 17
s 6698
= 6697 6699
imp 6700 89
all 6701
imp 6702 89
imp 6694 6703
all 6704
imp 6705 89
all 6706
imp 204 368
imp 229 6708
all 6709
* 6 512
s 6711
* 6712 1
* 956 17
s 6714
= 6713 6715
imp 6716 89
all 6717
imp 6718 89
imp 423 6719
all 6720
imp 6721 89
all 6722
imp 6723 89
imp 6710 6724
imp 359 6725
spec 442 17 1158
spec 6726 5 6727
mp 493 6728 1158
mp 500 6729 1158
+ 5397 112
= 5 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 5924 6736
imp 6737 89
imp 699 4978
imp 683 6739
all 6740
all 6741
imp 6742 89
imp 6738 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
s 6063
* 427 364
+ 6750 17
* 6749 6751
+ 364 6752
= 6753 462
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 460 6758
imp 6759 89
* 5427 112
s 6761
* 5426 519
+ 6763 127
* 6762 6764
+ 519 6765
= 6766 521
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 518 6771
imp 6772 89
imp 528 6773
imp 511 6774
all 6775
all 6776
imp 6777 89
imp 6760 6778
imp 6779 89
s 308
* 302 127
+ 6782 5
* 6781 6783
+ 127 6784
spec 6746 6785 1158
= 25 427
imp 6787 89
all 6788
imp 6789 89
imp 121 5707
spec 175 5 1158
spec 6791 302 6792
= 128 427
imp 6794 89
all 6795
imp 6796 89
= 25 127
imp 6798 89
all 6799
imp 6800 89
imp 4722 121
imp 1042 6802
= 128 17
imp 6804 89
all 6805
imp 6806 89
imp 108 635
imp 6807 6808
all 6809
spec 125 5 1158
spec 6810 112 6811
spec 6803 302 6812
mp 6801 6813 1158
* 51 127
+ 6815 1
= 6816 427
imp 6817 89
all 6818
imp 6819 89
= 128 6815
imp 6821 89
all 6822
imp 6823 89
= 3477 1210
imp 6825 89
all 6826
imp 6827 89
+ 1210 1
= 6829 5
imp 6830 89
all 6831
imp 6832 89
imp 6833 4722
imp 6828 6834
= 4231 17
imp 6836 89
all 6837
imp 6838 89
imp 108 4733
imp 6839 6840
all 6841
spec 125 112 1158
spec 6842 1006 6843
spec 6835 302 6844
= 112 1006
imp 5787 4722
spec 110 112 1158
spec 6847 1006 6848
= 1 6815
spec 56 112 1158
refl 1006
law 6852
subst 6850 1006 112 6851 6853
mp 6846 6849 6854
mp 6824 6845 6855
= 128 127
imp 6857 89
all 6858
imp 6859 89
= 216 283
imp 6861 89
all 6862
imp 6863 89
= 216 561
imp 6865 89
all 6866
imp 6867 89
= 6829 568
imp 6869 89
all 6870
imp 6871 89
imp 4722 6872
imp 6868 6873
= 216 563
imp 6875 89
all 6876
imp 6877 89
* 51 17
+ 6879 1
= 6880 4666
imp 6881 89
all 6882
imp 6883 89
imp 108 6884
imp 6878 6885
all 6886
= 6880 148
imp 6888 89
all 6889
imp 6890 89
imp 108 6891
imp 493 6892
all 6893
all 6894
spec 157 51 1158
spec 6895 168 6896
spec 6887 112 6897
spec 6874 112 6898
spec 220 17 1158
mp 6864 6899 6900
spec 92 112 1158
mp 6860 6901 6902
mp 6820 6856 6903
mp 6797 6814 6904
mp 6790 6793 6905
mp 460 1158 6906
* 1 6783
+ 6908 127
* 6909 303
+ 6910 5
= 6785 6911
spec 6755 6909 1158
s 470
* 6914 6751
+ 364 6915
* 1 6751
+ 6917 364
* 6918 428
+ 6919 17
= 6916 6920
s 5925
* 5391 512
+ 6923 5
* 6922 6924
+ 512 6925
* 1 6924
+ 6927 512
* 6928 5392
+ 6929 5
= 6926 6930
all 6931
s 5948
* 5426 17
+ 6934 5
* 6933 6935
+ 17 6936
* 1 6935
+ 6938 17
* 6939 5427
+ 6940 5
= 6937 6941
all 6942
all 6943
spec 455 302 1158
spec 6944 127 6945
spec 6932 5 6946
spec 6921 1 6947
mp 6912 6913 6948
intro 6949
mp 6757 6907 6950
intro 6951
mp 6760 1158 6952
= 6003 6765
imp 6954 89
all 6955
imp 6956 89
= 690 5486
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 5484 6962
imp 6963 89
* 5480 1
= 6965 5
imp 6966 89
all 6967
imp 6968 89
+ 690 5
= 6970 5486
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 5484 6975
imp 6976 89
imp 6969 6977
imp 6964 6978
+ 6923 112
* 6699 6980
* 561 690
s 6982
= 169 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 17
= 945 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
* 6983 1
= 6997 5
imp 6998 89
all 6999
imp 7000 89
+ 945 5
= 7002 6989
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 6987 7007
imp 7008 89
imp 7001 7009
imp 6996 7010
all 7011
= 169 5128
imp 7013 89
all 7014
imp 7015 89
+ 5133 17
= 897 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
* 5128 1
= 7025 5
imp 7026 89
all 7027
imp 7028 89
+ 897 5
= 7030 7017
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7016 7035
imp 7036 89
imp 7029 7037
imp 7024 7038
all 7039
all 7040
= 904 462
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 460 7046
imp 7047 89
+ 904 5
= 7049 462
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 460 7054
imp 7055 89
imp 474 7056
imp 7048 7057
all 7058
all 7059
all 7060
spec 488 512 1158
spec 7061 364 7062
spec 7041 5 7063
spec 7012 1 7064
spec 6979 6981 7065
mp 528 7066 1158
= 6003 6762
imp 7068 89
all 7069
imp 7070 89
* 1616 519
s 7072
* 7073 127
s 7074
= 6965 7075
imp 7076 89
all 7077
imp 7078 89
* 7075 5
= 6965 7080
imp 7081 89
all 7082
imp 7083 89
imp 7079 7084
= 6997 17
imp 7086 89
all 7087
imp 7088 89
= 6997 69
imp 7090 89
all 7091
imp 7092 89
imp 7089 7093
all 7094
spec 249 6696 1158
spec 7095 6699 7096
spec 7085 6980 7097
= 7 512
imp 7099 89
all 7100
imp 7101 89
* 6 519
s 7103
* 7104 1
= 7105 7075
imp 7106 89
all 7107
imp 7108 89
imp 7102 7109
spec 7110 5 1158
mp 511 7111 1158
mp 7071 7098 7112
mp 6957 7067 7113
intro 7114
intro 7115
gen 7116
gen 7117
mp 6777 6953 7118
intro 7119
mp 6780 6786 7120
intro 7121
mp 6748 1158 7122
intro 7123
gen 7124
mp 6707 6730 7125
intro 7126
dne 7127
intro 7128
intro 7129
intro 7130
gen 7131
gen 7132
gen 7133
gen 7134
mp 552 6690 7135
intro 7136
mp 460 1158 1158
intro 7138
intro 7139
mp 468 1158 7140
intro 7141
dne 7142
mp 460 1158 7143
mp 466 1158 1158
intro 7145
intro 7146
mp 468 1158 7147
intro 7148
dne 7149
= 3787 6731
imp 7151 89
all 7152
imp 7153 89
= 5925 17
imp 7155 89
all 7156
+ 519 112
+ 5432 127
= 7158 7159
imp 7160 89
all 7161
imp 7162 89
* 8 5392
+ 7164 112
= 3787 7165
spec 7161 8 1158
* 18 5427
+ 7168 127
= 4070 7169
* 5 5392
+ 7171 112
= 1 519
refl 512
law 7174
subst 7173 512 7172 1158 7175
* 17 5427
+ 7177 127
+ 7178 1
= 7179 7169
= 1 112
* 5427 5
= 1 7182
refl 5925
law 7184
subst 7183 5925 17 1158 7185
refl 17
law 7187
subst 7181 17 5925 7186 7188
+ 7178 7182
= 7190 1
* 1 3249
* 5 3249
+ 2758 112
+ 7193 7194
+ 5 7195
+ 3306 7196
+ 7192 7197
+ 1 7198
= 1 7169
= 7169 1
+ 7193 2758
+ 5 7202
+ 3306 7203
+ 7192 7204
+ 1 7205
+ 7206 112
* 364 512
* 5 7208
* 17 7208
+ 7210 3430
+ 17 7211
+ 3308 7212
+ 7209 7213
+ 5 7214
+ 7215 127
= 7216 1
+ 7205 112
+ 1 7218
+ 7214 127
+ 5 7220
= 7221 8
= 7220 1
+ 7204 112
+ 7192 7224
+ 7213 127
+ 7209 7226
+ 7209 1
= 7227 7228
= 7226 1
+ 7203 112
+ 3306 7231
+ 7212 127
+ 3308 7233
= 7234 3391
= 7233 1
+ 7202 112
+ 5 7237
+ 7211 127
+ 17 7239
= 7240 25
+ 7211 1
+ 7210 3468
= 7242 7243
* 512 519
* 112 7245
+ 7246 5
+ 7247 1
+ 7246 8
= 7248 7249
all 7250
spec 23 7193 1158
spec 7251 2758 7252
spec 7244 112 7253
refl 7238
law 7255
subst 7241 7237 7195 7254 7256
+ 7212 1
+ 17 7242
= 7258 7259
+ 112 8
= 159 7261
all 7262
spec 23 5 1158
spec 7263 7202 7264
spec 7260 112 7265
subst 7236 7238 7196 7257 7266
refl 7232
law 7268
subst 7235 7231 7196 7267 7269
+ 7213 1
+ 3308 7258
= 7271 7272
spec 4065 7203 4066
spec 7273 112 7274
subst 7230 7232 7197 7270 7275
refl 7225
law 7277
subst 7229 7224 7197 7276 7278
+ 7214 1
+ 7209 7271
= 7280 7281
* 17 7245
+ 7283 5
+ 7284 1
+ 7283 8
= 7285 7286
all 7287
spec 23 7192 1158
spec 7288 7204 7289
spec 7282 112 7290
subst 7223 7225 7198 7279 7291
refl 7219
law 7293
subst 7222 7218 7198 7292 7294
+ 7215 1
+ 5 7280
= 7296 7297
spec 23 1 1158
spec 22 7205 7299
spec 7298 112 7300
subst 7217 7219 7199 7295 7301
= 7169 3406
= 7168 1
+ 3249 364
+ 51 7305
* 13 7306
+ 7208 512
+ 51 7308
* 914 7309
= 7310 1
+ 7192 3306
+ 1 7312
+ 7313 7203
+ 7209 3308
+ 5 7315
+ 7316 7212
= 7317 1
+ 7312 7203
+ 1 7319
+ 7315 7212
+ 5 7321
= 7322 8
+ 7315 1
+ 7209 3391
= 7324 7325
spec 7288 3306 7289
spec 7326 7203 7327
refl 7320
law 7329
subst 7323 7319 7205 7328 7330
+ 7316 1
+ 5 7324
= 7332 7333
spec 22 7312 7299
spec 7334 7203 7335
subst 7318 7320 7206 7331 7336
* 1 7306
* 5 7306
+ 7338 7339
* 5 7309
* 17 7309
+ 7341 7342
= 7343 1
+ 7313 7339
+ 7316 7342
= 7346 7332
= 7342 1
* 5 51
* 5 7305
+ 7349 7350
* 17 51
* 17 7308
+ 7352 7353
= 7354 1
+ 5 7350
+ 17 7353
= 7357 25
+ 7208 1
* 17 7359
+ 7210 70
= 7360 7361
* 112 8
+ 148 238
= 7363 7364
all 7365
spec 74 5 1158
spec 7366 3249 7367
spec 7362 364 7368
refl 7356
law 7370
subst 7358 7350 7202 7369 7371
+ 1 7353
= 7354 7373
spec 53 5 1158
refl 7351
law 7376
subst 7374 7349 5 7375 7377
subst 7355 7356 7203 7372 7378
* 17 216
+ 7352 70
= 7380 7381
spec 7366 51 7367
spec 7382 7305 7383
subst 7348 7351 7203 7379 7384
refl 7345
law 7386
subst 7347 7339 7203 7385 7387
+ 1 7342
= 7343 7389
= 7341 1
* 1 7305
+ 52 7392
* 5 7308
+ 7349 7394
= 7395 1
+ 1 7392
+ 5 7394
= 7398 8
* 5 7359
+ 7209 59
= 7400 7401
spec 74 1 1158
spec 73 3249 7403
spec 7402 364 7404
refl 7397
law 7406
subst 7399 7392 7312 7405 7407
+ 1 7394
= 7395 7409
spec 53 1 1158
refl 7393
law 7412
subst 7410 52 1 7411 7413
subst 7396 7397 7313 7408 7414
* 5 216
+ 7349 59
= 7416 7417
spec 73 51 7403
spec 7418 7305 7419
subst 7391 7393 7313 7415 7420
refl 7340
law 7422
subst 7390 7338 7313 7421 7423
subst 7344 7345 7314 7388 7424
* 914 1
+ 59 70
= 7426 7427
spec 80 1 1158
spec 79 5 7429
spec 7428 7306 7430
subst 7311 7340 7314 7425 7431
subst 7311 7314 7206 7337 7432
* 13 5392
* 914 5427
= 7435 7426
= 5427 1
+ 7305 51
+ 7308 51
= 7439 1
+ 51 364
+ 3249 7441
+ 7208 216
+ 51 7359
= 7443 7444
+ 7245 8
+ 7245 1
+ 5 7447
= 7446 7448
all 7449
spec 34 3249 1158
spec 7450 51 7451
spec 7445 364 7452
+ 364 51
+ 3249 7454
+ 512 51
+ 7208 7456
= 7457 7359
spec 4348 51 4349
refl 7455
law 7460
subst 7458 7454 7441 7459 7461
+ 7308 1
+ 7208 4231
= 7463 7464
+ 7245 5
+ 7466 1
= 7467 7446
all 7468
spec 23 3249 1158
spec 7469 364 7470
spec 7465 51 7471
subst 7440 7455 7442 7462 7472
subst 7440 7442 7306 7453 7473
s 7305
= 1 7439
+ 7305 0
s 7477
+ 7308 0
s 7479
= 7480 193
add0 7305
law 7482
refl 7478
law 7484
subst 7481 7477 7305 7483 7485
addS 7305 0
law 7487
subst 7440 7478 7475 7486 7488
refl 7438
law 7490
subst 7476 7438 7475 7489 7491
= 5427 193
= 5426 1
+ 51 127
* 7495 364
* 7441 512
= 7497 1
+ 364 3249
spec 4348 3249 4349
+ 1210 3249
+ 1390 7208
+ 1 7208
= 7502 7503
spec 56 364 1158
refl 7501
law 7506
subst 7504 1210 364 7505 7507
* 7441 1
+ 55 730
= 7509 7510
+ 51 5
* 7512 1
+ 55 59
= 7513 7514
all 7515
spec 80 51 1158
spec 7516 127 7517
spec 7511 364 7518
subst 7498 7501 7499 7508 7519
subst 7498 7499 7305 7500 7520
= 5426 3299
= 563 1
+ 127 51
spec 3479 51 3480
= 1 7454
= 7454 1
+ 127 0
s 7528
+ 364 0
s 7530
= 7531 193
add0 127
law 7533
refl 7529
law 7535
subst 7532 7528 127 7534 7536
addS 127 0
law 7538
subst 7527 7529 561 7537 7539
refl 7524
law 7541
subst 7526 7524 561 7540 7542
subst 7523 7524 7495 7525 7543
refl 5391
law 7545
subst 7522 561 7495 7544 7546
subst 7494 7496 7305 7521 7547
refl 5392
law 7549
subst 7493 5391 7305 7548 7550
subst 7437 7475 7438 7492 7551
subst 7437 7438 7306 7474 7552
refl 7434
law 7554
subst 7436 5392 7306 7553 7555
= 7168 5432
spec 6672 1 6673
refl 7164
law 7559
subst 7557 8 13 7558 7560
subst 7304 7434 7307 7556 7561
subst 7304 7307 7206 7433 7562
refl 7165
law 7564
subst 7303 7164 7206 7563 7565
subst 7201 7207 7199 7302 7566
subst 7200 7165 7199 7567 7565
+ 7196 7313
+ 3430 127
+ 7210 7570
+ 17 7571
+ 7572 7316
= 7573 1
+ 3306 7195
+ 7192 7575
+ 1 7576
+ 5 7577
+ 3308 7571
+ 7209 7579
+ 5 7580
+ 17 7581
= 7582 1
+ 5 7576
+ 1 7584
+ 17 7580
+ 5 7586
= 7587 8
= 7586 1
+ 5 7575
+ 7192 7590
+ 17 7579
+ 7209 7592
= 7593 7228
+ 17 3391
+ 3308 25
= 7595 7596
+ 5 113
= 7261 7598
all 7599
spec 34 5 1158
spec 7600 3306 7601
spec 7597 7195 7602
refl 7591
law 7604
subst 7594 7590 7197 7603 7605
+ 17 7228
+ 7209 25
= 7607 7608
spec 7600 7192 7601
spec 7609 7575 7610
subst 7589 7591 7198 7606 7611
refl 7585
law 7613
subst 7588 7584 7198 7612 7614
spec 7600 1 7601
spec 32 7576 7616
subst 7583 7585 7199 7615 7617
+ 7195 7313
+ 5 7619
+ 7571 7316
+ 17 7621
= 7622 25
= 7621 1
+ 3306 7194
+ 7192 7625
+ 1 7626
+ 7193 7627
+ 3308 7570
+ 7209 7629
+ 5 7630
+ 7210 7631
= 7632 1
+ 7193 7626
+ 1 7634
+ 7210 7630
+ 5 7636
= 7637 8
= 7636 1
+ 7193 7625
+ 7192 7640
+ 7210 7629
+ 7209 7642
= 7643 7228
+ 7210 3391
+ 7210 1
+ 3308 7646
= 7645 7647
+ 7246 1
+ 5 7649
= 7249 7650
all 7651
spec 34 7193 1158
spec 7652 3306 7653
spec 7648 7194 7654
refl 7641
law 7656
subst 7644 7640 7575 7655 7657
+ 7210 7228
+ 7209 7646
= 7659 7660
spec 7652 7192 7653
spec 7661 7625 7662
subst 7639 7641 7576 7658 7663
refl 7635
law 7665
subst 7638 7634 7576 7664 7666
+ 7210 8
+ 5 7646
= 7668 7669
spec 7652 1 7653
spec 7670 7626 7671
subst 7633 7635 7577 7667 7672
+ 7194 7313
+ 7193 7674
+ 7570 7316
+ 7210 7676
= 7677 7646
= 7676 1
+ 7192 3351
+ 1 7680
+ 2758 7681
+ 7209 3353
+ 5 7683
+ 3430 7684
= 7685 1
+ 2758 7680
+ 1 7687
+ 3430 7683
+ 5 7689
= 7690 8
= 7689 1
+ 2758 3351
+ 7192 7693
+ 3430 3353
+ 7209 7695
= 7696 7228
+ 3430 3391
+ 3308 3468
= 7698 7699
+ 3674 1
+ 5 7701
= 4097 7702
all 7703
spec 34 2758 1158
spec 7704 3306 7705
spec 7700 112 7706
refl 7694
law 7708
subst 7697 7693 7625 7707 7709
+ 3430 7228
+ 7209 3468
= 7711 7712
spec 7704 7192 7705
spec 7713 3351 7714
subst 7692 7694 7626 7710 7715
refl 7688
law 7717
subst 7691 7687 7626 7716 7718
+ 3430 8
+ 5 3468
= 7720 7721
spec 7704 1 7705
spec 7722 7680 7723
subst 7686 7688 7627 7719 7724
+ 112 7313
+ 2758 7726
+ 127 7316
+ 3430 7728
= 7729 3468
= 7728 1
+ 112 7312
+ 1 7732
+ 127 7315
+ 5 7734
= 7735 8
= 7734 1
+ 7192 3405
+ 7209 3932
= 7739 7228
refl 7738
law 7741
subst 7740 3405 3351 3409 7742
+ 127 7228
+ 7209 128
= 7744 7745
+ 364 8
+ 5 3477
= 7747 7748
all 7749
spec 34 112 1158
spec 7750 7192 7751
spec 7746 3306 7752
subst 7737 7738 7680 7743 7753
refl 7733
law 7755
subst 7736 7732 7680 7754 7756
spec 7750 1 7751
spec 3926 7312 7758
subst 7731 7733 7681 7757 7759
refl 7727
law 7761
subst 7730 7726 7681 7760 7762
+ 7570 1
+ 3430 128
= 7764 7765
spec 4099 112 4100
spec 7766 7313 7767
subst 7679 7727 7682 7763 7768
subst 7679 7682 7627 7725 7769
refl 7675
law 7771
subst 7678 7674 7627 7770 7772
+ 7571 1
+ 7210 7764
= 7774 7775
spec 7251 7194 7252
spec 7776 7313 7777
subst 7624 7675 7628 7773 7778
subst 7624 7628 7577 7673 7779
refl 7620
law 7781
subst 7623 7619 7577 7780 7782
+ 7572 1
+ 17 7774
= 7784 7785
spec 7263 7195 7264
spec 7786 7313 7787
subst 7574 7620 7578 7783 7788
subst 7574 7578 7199 7618 7789
+ 7196 5925
+ 7572 7182
= 7792 7784
= 7182 1
* 7306 1
* 7309 5
= 7796 1
* 7305 1
+ 55 7798
* 51 5
* 7308 5
+ 7800 7801
= 7802 1
+ 1 7798
+ 5 7801
= 7805 8
= 7801 1
* 3249 1
+ 7808 730
* 7208 5
+ 7810 792
= 7811 1
+ 7192 730
+ 7209 792
= 7814 7228
refl 7813
law 7816
subst 7815 730 3306 3319 7817
= 7811 4041
= 7810 1
* 127 3306
* 364 3308
= 7822 1
* 3585 364
* 2758 1
* 5 730
= 7825 7826
spec 85 127 3312
spec 7827 364 7828
* 1227 364
* 728 512
= 7831 3299
spec 3657 1 3658
refl 7830
law 7834
subst 7832 1227 3585 7833 7835
= 1 7831
* 728 1
* 364 59
= 7838 7839
all 3326
spec 86 127 1158
spec 7841 1 7842
spec 7840 364 7843
subst 7837 7830 7821 7844 7835
subst 7823 7830 7824 7836 7845
subst 7823 7824 7192 7829 7846
* 127 730
* 364 792
= 7849 730
refl 7848
law 7851
subst 7850 730 3306 3319 7852
* 7208 1
* 364 794
= 7854 7855
spec 7841 364 7842
spec 7856 1 7857
subst 7820 7848 7821 7853 7858
subst 7820 7821 7192 7847 7859
refl 7809
law 7861
subst 7819 7808 7192 7860 7862
subst 7812 7813 7312 7818 7863
* 7308 1
+ 7854 794
= 7865 7866
* 7466 1
* 7245 1
+ 7869 59
= 7868 7870
all 7871
spec 80 3249 1158
spec 7872 364 7873
spec 7867 1 7874
subst 7807 7809 7312 7864 7875
refl 7804
law 7877
subst 7806 7798 7312 7876 7878
+ 1 7801
= 7802 7880
spec 56 1 1158
refl 7799
law 7883
subst 7881 55 1 7882 7884
subst 7803 7804 7313 7879 7885
* 7309 1
+ 55 7865
= 7887 7888
spec 7516 7305 7517
spec 7889 1 7890
subst 7797 7799 7313 7886 7891
= 7182 64
subst 7893 5392 7306 7553 7185
subst 7794 7795 7313 7892 7894
refl 7791
law 7896
subst 7793 5925 7313 7895 7897
+ 1 7182
= 7190 7899
= 7178 1
= 7178 3406
= 7177 1
= 7177 70
refl 7171
law 7905
subst 7904 5392 7306 7553 7906
subst 7903 7339 7203 7385 7907
refl 7172
law 7909
subst 7902 7171 7203 7908 7910
subst 7901 7231 7196 7267 7911
+ 7172 5925
refl 7913
law 7914
subst 7900 7172 7196 7912 7915
subst 7191 7791 7569 7898 7916
subst 7191 7569 7199 7790 7917
subst 7191 7199 7165 7568 7918
subst 7180 5925 17 7189 7919
subst 7170 7172 512 7176 7920
mp 7166 7167 7921
intro 7922
mp 7163 1158 7923
intro 7924
gen 7925
mp 7157 1158 7926
intro 7927
dne 7928
mp 7154 1158 7929
intro 7930
gen 7931
mp 465 7150 7932
intro 7933
dne 7934
mp 479 7144 7935
intro 7936
intro 7937
intro 7938
gen 7939
gen 7940
gen 7941
gen 7942
gen 7943
mp 489 7137 7944
intro 7945
+ 3013 17
* 666 7947
+ 112 7948
= 7949 1
* 1 2741
* 1 845
* 112 112
* 17 7953
* 1 7954
+ 17 845
+ 5 7956
+ 7955 7957
+ 7952 7958
+ 7951 7959
+ 64 7960
* 5 7947
+ 7962 112
* 7963 561
+ 7964 17
= 1 7965
= 7965 1
+ 7955 7956
+ 7952 7968
+ 7951 7969
+ 64 7970
+ 7971 5
* 5 843
* 5 3239
* 127 127
* 112 7975
* 5 7976
+ 112 3239
+ 7977 7978
+ 7974 7979
+ 7973 7980
+ 1076 7981
+ 7982 17
= 7983 1
+ 7970 5
+ 64 7985
+ 7981 17
+ 1076 7987
+ 1076 1
= 7988 7989
= 7987 1
+ 7969 5
+ 7951 7992
+ 7980 17
+ 7973 7994
+ 7973 1
= 7995 7996
= 7994 1
+ 7968 5
+ 7952 7999
+ 7979 17
+ 7974 8001
+ 7974 1
= 8002 8003
= 8001 1
+ 7956 5
+ 7955 8006
+ 7978 17
+ 7977 8008
+ 7977 1
= 8009 8010
= 8008 1
+ 5 845
+ 17 8013
+ 112 25
+ 17 113
= 8015 8016
spec 3927 5 3928
spec 8017 845 8018
+ 845 5
+ 17 8020
+ 3239 17
+ 112 8022
= 8023 113
spec 3288 5 3289
refl 8021
law 8026
subst 8024 8020 8013 8025 8027
+ 7978 1
+ 112 3286
= 8029 8030
spec 3944 845 3945
spec 8031 5 8032
subst 8012 8021 8014 8028 8033
subst 8012 8014 7957 8019 8034
refl 8007
law 8036
subst 8011 8006 7957 8035 8037
+ 7979 1
+ 7977 8029
= 8039 8040
* 364 364
* 127 8042
* 17 8043
+ 8044 5
+ 8045 1
+ 8044 8
= 8046 8047
all 8048
spec 23 7955 1158
spec 8049 7956 8050
spec 8041 5 8051
subst 8005 8007 7958 8038 8052
refl 8000
law 8054
subst 8004 7999 7958 8053 8055
+ 7980 1
+ 7974 8039
= 8057 8058
* 17 3249
+ 8060 5
+ 8061 1
+ 8060 8
= 8062 8063
all 8064
spec 23 7952 1158
spec 8065 7968 8066
spec 8059 5 8067
subst 7998 8000 7959 8056 8068
refl 7993
law 8070
subst 7997 7992 7959 8069 8071
+ 7981 1
+ 7973 8057
= 8073 8074
* 17 3237
+ 8076 5
+ 8077 1
+ 8076 8
= 8078 8079
all 8080
spec 23 7951 1158
spec 8081 7969 8082
spec 8075 5 8083
subst 7991 7993 7960 8072 8084
refl 7986
law 8086
subst 7990 7985 7960 8085 8087
+ 7982 1
+ 1076 8073
= 8089 8090
+ 8020 1
+ 845 8
= 8092 8093
all 8094
spec 23 64 1158
spec 8095 7970 8096
spec 8091 5 8097
subst 7984 7986 7961 8088 8098
= 7965 42
= 7964 1
+ 7952 17
+ 64 8102
+ 51 112
* 8103 8104
+ 7974 112
+ 1076 8106
* 8107 7495
= 8108 1
+ 64 7951
+ 8110 7969
+ 1076 7973
+ 8112 1
+ 1076 7996
= 8113 8114
spec 8095 7951 8096
spec 8115 7969 8116
* 64 8104
* 8102 8104
+ 8118 8119
* 1076 7495
* 8106 7495
+ 8121 8122
= 8123 1
+ 8110 8119
+ 8112 8122
= 8126 8113
= 8122 1
+ 7952 7955
+ 8129 7956
+ 7974 7977
+ 8131 1
+ 7974 8010
= 8132 8133
spec 8065 7955 8066
spec 8134 7956 8135
* 7952 8104
* 17 8104
+ 8137 8138
* 7974 7495
* 112 7495
+ 8140 8141
= 8142 1
+ 8129 8138
+ 8131 8141
= 8145 8132
= 8141 1
+ 7352 845
* 112 51
+ 8149 3239
= 8150 3287
spec 53 17 1158
refl 8148
law 8153
subst 8151 7352 17 8152 8154
* 112 216
+ 8149 238
= 8156 8157
spec 3398 51 3399
spec 8158 112 8159
subst 8147 8148 7956 8155 8160
refl 8144
law 8162
subst 8146 8138 7956 8161 8163
+ 1 8141
= 8142 8165
= 8140 1
* 7952 51
* 7952 112
+ 8168 8169
* 7974 51
* 7974 127
+ 8171 8172
= 8173 1
+ 7952 8169
+ 7974 8172
= 8176 8003
= 8172 1
* 845 112
* 1 8179
* 3239 127
* 5 8181
= 8182 59
* 3239 1
* 112 1227
= 8184 8185
spec 3381 112 3382
spec 8186 112 8187
refl 8180
law 8189
subst 8183 8179 7954 8188 8190
* 7974 1
* 5 8184
= 8192 8193
spec 85 845 3312
spec 8194 112 8195
subst 8178 8180 7955 8191 8196
refl 8175
law 8198
subst 8177 8169 7955 8197 8199
+ 1 8172
= 8173 8201
spec 53 7952 1158
refl 8170
law 8204
subst 8202 8168 7952 8203 8205
subst 8174 8175 8129 8200 8206
* 7974 216
+ 8171 8192
= 8208 8209
* 8060 8
* 8060 5
* 8060 1
+ 8212 8213
= 8211 8214
all 8215
spec 74 7952 1158
spec 8216 51 8217
spec 8210 112 8218
subst 8167 8170 8129 8207 8219
refl 8139
law 8221
subst 8166 8137 8129 8220 8222
subst 8143 8144 8130 8164 8223
* 8106 1
+ 8192 238
= 8225 8226
* 8061 1
+ 8213 59
= 8228 8229
all 8230
spec 80 7952 1158
spec 8231 17 8232
spec 8227 8104 8233
subst 8128 8139 8130 8224 8234
subst 8128 8130 7969 8136 8235
refl 8125
law 8237
subst 8127 8119 7969 8236 8238
+ 1 8122
= 8123 8240
= 8121 1
* 64 51
* 64 112
+ 8243 8244
* 1076 51
* 1076 127
+ 8246 8247
= 8248 1
+ 64 8244
+ 1076 8247
= 8251 7989
* 1076 1
* 5 70
= 8253 8254
spec 85 5 3312
spec 8255 112 8256
refl 8250
law 8258
subst 8252 8244 7951 8257 8259
+ 1 8247
= 8248 8261
spec 53 64 1158
refl 8245
law 8264
subst 8262 8243 64 8263 8265
subst 8249 8250 8110 8260 8266
* 1076 216
+ 8246 8253
= 8268 8269
* 845 8
* 845 5
+ 8272 3442
= 8271 8273
all 8274
spec 74 64 1158
spec 8275 51 8276
spec 8270 112 8277
subst 8242 8245 8110 8267 8278
refl 8120
law 8280
subst 8241 8118 8110 8279 8281
subst 8124 8125 8111 8239 8282
* 8107 1
+ 8253 8225
= 8284 8285
* 8020 1
+ 3442 59
= 8287 8288
all 8289
spec 80 64 1158
spec 8290 8102 8291
spec 8286 8104 8292
subst 8109 8120 8111 8283 8293
subst 8109 8111 7971 8117 8294
* 8103 283
* 8107 561
= 8297 8284
= 561 1
+ 112 51
spec 3407 51 3408
= 1 7524
= 7524 1
+ 112 0
s 8304
= 7529 193
add0 112
law 8307
refl 8305
law 8309
subst 8306 8304 112 8308 8310
addS 112 0
law 8312
subst 8303 8305 283 8311 8313
refl 8300
law 8315
subst 8302 8300 283 8314 8316
subst 8299 8300 8104 8301 8317
refl 8296
law 8319
subst 8298 283 8104 8318 8320
* 1 561
= 7964 8322
= 7963 1
+ 64 7952
+ 8325 17
+ 1076 7974
+ 8327 1
+ 1076 8003
= 8328 8329
spec 8095 7952 8096
spec 8330 17 8331
= 7963 4070
= 7962 1
* 1 8013
* 5 25
+ 1076 59
= 8336 8337
spec 73 5 7403
spec 8338 845 8339
= 7962 59
= 7947 1
= 7947 42
refl 445
law 8344
subst 8343 348 845 3588 8345
subst 8342 8020 8013 8025 8346
refl 448
law 8348
subst 8341 445 8013 8347 8349
subst 8334 8335 8325 8340 8350
refl 449
law 8352
subst 8333 448 8325 8351 8353
subst 8324 8326 8103 8332 8354
refl 450
law 8356
subst 8323 449 8103 8355 8357
subst 8101 8296 8105 8321 8358
subst 8101 8105 7971 8295 8359
refl 451
law 8361
subst 8100 450 7971 8360 8362
subst 7967 7972 7961 8099 8363
subst 7966 451 7961 8364 8362
+ 7955 8013
+ 7952 8366
+ 7951 8367
+ 64 8368
+ 17 8369
+ 17 3239
+ 7977 8371
+ 7974 8372
+ 7973 8373
+ 1076 8374
+ 112 8375
= 8376 1
+ 17 8368
+ 64 8378
+ 112 8374
+ 1076 8380
= 8381 7989
= 8380 1
+ 17 8367
+ 7951 8384
+ 112 8373
+ 7973 8386
= 8387 7996
= 8386 1
+ 17 8366
+ 7952 8390
+ 112 8372
+ 7974 8392
= 8393 8003
= 8392 1
+ 7955 8014
+ 112 8371
+ 7977 8397
= 8398 8010
refl 8396
law 8400
subst 8399 8014 7957 8019 8401
+ 112 8010
+ 7977 113
= 8403 8404
spec 3927 7955 3928
spec 8405 8013 8406
subst 8395 8396 7958 8402 8407
refl 8391
law 8409
subst 8394 8390 7958 8408 8410
+ 112 8003
+ 7974 113
= 8412 8413
spec 3927 7952 3928
spec 8414 8366 8415
subst 8389 8391 7959 8411 8416
refl 8385
law 8418
subst 8388 8384 7959 8417 8419
+ 112 7996
+ 7973 113
= 8421 8422
spec 3927 7951 3928
spec 8423 8367 8424
subst 8383 8385 7960 8420 8425
refl 8379
law 8427
subst 8382 8378 7960 8426 8428
+ 112 7989
+ 1076 113
= 8430 8431
spec 3927 64 3928
spec 8432 8368 8433
subst 8377 8379 7961 8429 8434
= 7949 113
= 7948 1
+ 1 3317
+ 51 8438
* 8439 8013
+ 5 2843
+ 51 8441
* 8442 8371
= 8443 1
+ 7951 8129
+ 64 8445
+ 8013 8446
+ 7973 8131
+ 1076 8448
+ 8371 8449
= 8450 1
+ 7955 845
+ 7952 8452
+ 7951 8453
+ 64 8454
+ 5 8455
+ 7977 3239
+ 7974 8457
+ 7973 8458
+ 1076 8459
+ 17 8460
= 8461 1
+ 5 8454
+ 64 8463
+ 17 8459
+ 1076 8465
= 8466 7989
= 8465 1
+ 5 8453
+ 7951 8469
+ 17 8458
+ 7973 8471
= 8472 7996
= 8471 1
+ 5 8452
+ 7952 8475
+ 17 8457
+ 7974 8477
= 8478 8003
+ 17 8010
+ 7977 25
= 8480 8481
spec 7600 7955 7601
spec 8482 845 8483
refl 8476
law 8485
subst 8479 8475 8366 8484 8486
+ 17 8003
+ 7974 25
= 8488 8489
spec 7600 7952 7601
spec 8490 8452 8491
subst 8474 8476 8367 8487 8492
refl 8470
law 8494
subst 8473 8469 8367 8493 8495
+ 17 7996
+ 7973 25
= 8497 8498
spec 7600 7951 7601
spec 8499 8453 8500
subst 8468 8470 8368 8496 8501
refl 8464
law 8503
subst 8467 8463 8368 8502 8504
+ 17 7989
+ 1076 25
= 8506 8507
spec 7600 64 7601
spec 8508 8454 8509
subst 8462 8464 8369 8505 8510
+ 845 8446
+ 5 8512
+ 3239 8449
+ 17 8514
= 8515 25
= 8514 1
+ 845 8445
+ 64 8518
+ 3239 8448
+ 1076 8520
= 8521 7989
= 8520 1
+ 845 8129
+ 7951 8524
+ 3239 8131
+ 7973 8526
= 8527 7996
= 8526 1
+ 845 7955
+ 7952 8530
+ 3239 7977
+ 7974 8532
= 8533 8003
spec 3288 7955 3289
refl 8531
law 8536
subst 8534 8530 8452 8535 8537
+ 3239 8003
+ 7974 3286
= 8539 8540
+ 3249 8
+ 3249 1
+ 5 8543
= 8542 8544
all 8545
spec 34 845 1158
spec 8546 7952 8547
spec 8541 7955 8548
subst 8529 8531 8453 8538 8549
refl 8525
law 8551
subst 8528 8524 8453 8550 8552
+ 3239 7996
+ 7973 3286
= 8554 8555
spec 8546 7951 8547
spec 8556 8129 8557
subst 8523 8525 8454 8553 8558
refl 8519
law 8560
subst 8522 8518 8454 8559 8561
+ 3239 7989
+ 1076 3286
= 8563 8564
spec 8546 64 8547
spec 8565 8445 8566
subst 8517 8519 8455 8562 8567
refl 8513
law 8569
subst 8516 8512 8455 8568 8570
+ 8371 1
+ 17 3286
= 8572 8573
spec 7263 845 7264
spec 8574 8446 8575
subst 8451 8513 8456 8571 8576
subst 8451 8456 8369 8511 8577
* 51 8013
* 8438 8013
+ 8579 8580
* 51 8371
* 8441 8371
+ 8582 8583
= 8584 1
+ 8013 8580
+ 8371 8583
= 8587 8572
= 8583 1
+ 7951 7955
+ 8325 8590
+ 7973 7977
+ 8327 8592
= 8593 1
+ 7952 8590
+ 64 8595
+ 7974 8592
+ 1076 8597
= 8598 7989
+ 7974 7996
+ 7973 8003
= 8600 8601
+ 8060 1
+ 5 8603
= 8063 8604
all 8605
spec 34 7952 1158
spec 8606 7951 8607
spec 8602 7955 8608
refl 8596
law 8610
subst 8599 8595 8445 8609 8611
spec 8330 8590 8331
subst 8594 8596 8446 8612 8613
* 3317 8013
+ 8335 8615
* 5 8371
* 2843 8371
+ 8617 8618
= 8619 1
+ 8325 8615
+ 8327 8618
= 8622 8328
= 8618 1
* 3317 5
* 3317 845
+ 8625 8626
* 2843 17
* 2843 3239
+ 8628 8629
= 8630 1
+ 7951 8626
+ 7973 8629
= 8633 7996
= 8629 1
* 112 845
* 1 8636
* 127 3239
* 5 8638
= 8639 59
= 8638 1
* 348 112
* 3013 127
= 8643 3585
refl 8642
law 8645
subst 8644 348 845 3588 8646
= 1 8643
* 3013 1
* 127 238
= 8649 8650
all 7840
spec 86 112 1158
spec 8652 17 8653
spec 8651 112 8654
subst 8648 8642 8636 8655 8646
subst 8641 8642 8179 8647 8656
subst 8641 8179 7954 8188 8657
refl 8637
law 8659
subst 8640 8636 7954 8658 8660
* 2843 1
* 5 1227
= 8662 8663
spec 85 112 3312
spec 8664 845 8665
subst 8635 8637 7955 8661 8666
refl 8632
law 8668
subst 8634 8626 7955 8667 8669
+ 1 8629
= 8630 8671
= 8628 1
* 1 148
* 5 146
= 8675 59
spec 3586 5 3587
refl 8674
law 8678
subst 8676 148 2741 8677 8679
spec 8664 5 8665
subst 8673 8674 7951 8680 8681
refl 8627
law 8683
subst 8672 8625 7951 8682 8684
subst 8631 8632 8590 8670 8685
* 2843 25
+ 8628 8662
= 8687 8688
* 3198 8
* 3198 5
* 3198 1
+ 8691 8692
= 8690 8693
all 8694
spec 74 3317 1158
spec 8695 5 8696
spec 8689 845 8697
subst 8624 8627 8590 8686 8698
refl 8621
law 8700
subst 8623 8615 8590 8699 8701
+ 1 8618
= 8619 8703
refl 8616
law 8705
subst 8704 8335 8325 8340 8706
subst 8620 8621 8591 8702 8707
* 8441 1
+ 59 8662
= 8709 8710
spec 79 3317 7429
spec 8711 8013 8712
subst 8589 8616 8591 8708 8713
subst 8589 8591 8446 8614 8714
refl 8586
law 8716
subst 8588 8580 8446 8715 8717
+ 1 8583
= 8584 8719
= 8582 1
* 51 845
+ 7800 8722
* 51 3239
+ 6879 8724
= 8725 1
+ 5 8722
+ 17 8724
= 8728 25
spec 56 845 1158
refl 8727
law 8731
subst 8729 8722 845 8730 8732
+ 1 8724
= 8725 8734
spec 56 5 1158
refl 8723
law 8737
subst 8735 7800 5 8736 8738
subst 8726 8727 8013 8733 8739
* 51 25
+ 6879 55
= 8741 8742
* 51 8
+ 7800 55
= 8744 8745
all 8746
spec 74 51 1158
spec 8747 5 8748
spec 8743 845 8749
subst 8721 8723 8013 8740 8750
refl 8581
law 8752
subst 8720 8579 8013 8751 8753
subst 8585 8586 8447 8718 8754
* 8442 1
+ 55 8709
= 8756 8757
spec 7516 8438 7517
spec 8758 8013 8759
subst 8444 8581 8447 8755 8760
subst 8444 8447 8369 8578 8761
* 8439 445
* 8442 7947
= 8764 8756
refl 8763
law 8766
subst 8765 445 8013 8347 8767
* 1 7947
= 7948 8769
= 666 1
+ 8438 51
+ 8441 51
= 8773 1
+ 51 3317
+ 1 8775
+ 5 216
+ 51 8
= 8777 8778
spec 34 1 1158
spec 33 51 8780
spec 8779 3317 8781
+ 3317 51
+ 1 8783
+ 2843 51
+ 5 8785
= 8786 8
+ 2843 1
+ 1 2843
= 8788 8789
spec 15 3317 1158
spec 8790 51 8791
refl 8784
law 8793
subst 8787 8783 8775 8792 8794
+ 8441 1
+ 5 8788
= 8796 8797
spec 22 3317 7299
spec 8798 51 8799
subst 8774 8784 8776 8795 8800
subst 8774 8776 8439 8782 8801
s 8438
= 1 8773
+ 8438 0
s 8805
+ 8441 0
s 8807
= 8808 193
add0 8438
law 8810
refl 8806
law 8812
subst 8809 8805 8438 8811 8813
addS 8438 0
law 8815
subst 8774 8806 8803 8814 8816
refl 8772
law 8818
subst 8804 8772 8803 8817 8819
= 666 193
= 568 1
* 8104 1
* 7495 5
= 8824 1
+ 55 238
+ 7800 1225
= 8827 1
+ 1 238
+ 5 1225
= 8830 8
spec 3586 1 3587
refl 8829
law 8833
subst 8831 238 3317 8832 8834
+ 1 1225
= 8827 8836
refl 8826
law 8838
subst 8837 55 1 7882 8839
subst 8828 8829 8438 8835 8840
* 7495 1
+ 55 1227
= 8842 8843
spec 7516 112 7517
spec 8844 1 8845
subst 8825 8826 8438 8841 8846
= 568 64
refl 288
law 8849
subst 8848 283 8104 8318 8850
subst 8822 8823 8438 8847 8851
refl 444
law 8853
subst 8821 288 8438 8852 8854
subst 8771 8803 8772 8820 8855
subst 8771 8772 8439 8802 8856
refl 446
law 8858
subst 8770 444 8439 8857 8859
subst 8437 8763 8440 8768 8860
subst 8437 8440 8369 8762 8861
refl 447
law 8863
subst 8436 446 8369 8862 8864
subst 7950 8370 7961 8435 8865
subst 7950 7961 451 8365 8866
gen 8867
gen 8868
gen 8869
gen 8870
mp 456 7946 8871
intro 8872
imp 423 6703
all 8874
imp 8875 89
all 8876
imp 8877 89
imp 204 8878
all 8879
spec 8879 1 1158
spec 92 1 1158
mp 92 8881 8882
intro 8883
imp 287 6703
all 8885
imp 8886 89
all 8887
imp 8888 89
imp 379 8889
imp 8879 8890
all 8891
= 7 0
imp 8893 89
all 8894
imp 8895 89
imp 8896 434
all 8897
imp 8898 89
all 8899
imp 8900 89
imp 97 8901
ind 8879
* 6 112
s 8904
* 8905 1
* 303 0
s 8907
= 8906 8908
imp 8909 89
all 8910
imp 8911 89
imp 8896 8912
all 8913
spec 8899 0 1158
spec 181 1 1158
imp 97 186
imp 5278 8917
= 665 17
imp 8919 89
all 8920
imp 8921 89
imp 108 5318
imp 8922 8923
all 8924
spec 125 193 1158
spec 8925 0 8926
spec 8918 1 8927
mp 8896 8928 1158
spec 97 1 1158
mp 97 8929 8930
mp 180 8916 8931
intro 8932
dne 8933
intro 8934
gen 8935
mp 8914 8915 8936
intro 8937
intro 8938
mp 8902 8903 8939
spec 5884 5 5885
mp 102 8941 5887
mp 379 8942 1158
mp 204 1158 8943
= 7 561
imp 8945 89
all 8946
imp 8947 89
* 5427 17
s 8949
= 6713 8950
imp 8951 89
all 8952
imp 8953 89
imp 8948 8954
all 8955
imp 8956 89
all 8957
imp 8958 89
* 384 5
= 8960 6922
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
= 169 112
imp 8967 89
all 8968
imp 8969 89
= 113 112
imp 8971 89
all 8972
imp 8973 89
* 514 5
= 8975 6933
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 6694 8982
imp 6860 8983
imp 5425 8984
imp 5418 8985
imp 4910 5475
imp 229 8987
all 8988
* 685 5
s 6965
= 8990 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 379 8998
imp 5564 8999
imp 8989 9000
imp 5471 9001
all 9002
= 216 519
imp 9004 89
all 9005
imp 9006 89
= 59 690
imp 9008 89
all 9009
imp 9010 89
imp 363 9011
imp 229 9012
all 9013
* 4686 5
* 940 1
s 9016
= 9015 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 379 9024
imp 375 9025
imp 9014 9026
imp 9007 9027
all 9028
all 9029
spec 400 112 1158
spec 9030 17 9031
spec 9003 17 9032
spec 8986 5 9033
mp 359 9034 1158
mp 371 9035 1158
spec 92 17 1158
mp 8974 9036 9037
mp 8970 9038 1158
= 7 563
imp 9040 89
all 9041
imp 9042 89
* 7073 17
s 9044
= 7105 9045
imp 9046 89
all 9047
imp 9048 89
imp 9043 9049
all 9050
imp 9051 89
all 9052
imp 9053 89
= 7 1616
imp 9055 89
all 9056
imp 9057 89
* 5718 1
* 5749 17
s 9060
= 9059 9061
imp 9062 89
all 9063
imp 9064 89
imp 9058 9065
all 9066
imp 9067 89
all 9068
imp 9069 89
* 127 9045
+ 9071 17
* 7073 9072
s 9073
= 7105 9074
imp 9075 89
all 9076
imp 9077 89
imp 9043 9078
all 9079
* 17 6922
+ 9081 1
spec 9068 9082 1158
* 4686 1
= 9084 5
imp 9085 89
all 9086
imp 9087 89
s 7182
* 6762 9089
* 112 9089
+ 9091 5
* 5427 9092
s 9093
= 1 9074
* 7073 1
s 9096
* 127 9097
+ 9098 1
* 7073 9099
s 9100
* 7075 9097
= 9101 9102
* 5749 1
s 9104
* 5 9105
+ 9106 1
* 5749 9107
s 9108
* 5749 5
s 9110
* 9111 9105
= 9109 9112
all 9113
spec 411 5427 1158
spec 9114 112 9115
spec 9103 5 9116
refl 9094
law 9118
subst 9095 9094 9090 9117 9119
= 1 127
imp 9121 89
* 7075 9045
= 7105 9123
imp 9124 89
all 9125
imp 9126 89
* 5749 364
s 9128
= 9084 9129
imp 9130 89
all 9131
imp 9132 89
* 9129 5
= 9084 9134
imp 9135 89
all 9136
imp 9137 89
imp 9133 9138
= 7025 17
imp 9140 89
all 9141
imp 9142 89
= 7025 69
imp 9144 89
all 9145
imp 9146 89
imp 9143 9147
all 9148
* 193 512
s 9150
spec 249 9151 1158
spec 9149 6762 9152
spec 9139 9089 9153
= 7 364
imp 9155 89
all 9156
imp 9157 89
= 9059 9129
imp 9159 89
all 9160
imp 9161 89
imp 7102 9162
spec 9163 1 1158
spec 209 127 6646
spec 252 1 1158
spec 251 127 9166
mp 9043 9167 1158
mp 4726 9165 9168
mp 9122 9169 1158
mp 9158 9164 9170
mp 7109 9154 9171
mp 9127 1158 9172
intro 9173
* 5749 112
s 9175
* 9129 9176
= 9059 9177
imp 9178 89
all 9179
imp 9180 89
subst 1377 1 127 1158 1477
* 1616 690
s 9183
* 9184 1
= 9185 5
imp 9186 89
all 9187
imp 9188 89
* 9089 6762
= 1 9123
* 7075 1
* 1 7075
= 9192 9193
spec 66 6762 1158
spec 9194 9089 9195
refl 9090
law 9197
subst 9191 9090 9190 9196 9198
* 563 519
s 9200
* 9201 1
= 9202 9045
imp 9203 89
all 9204
imp 9205 89
= 9185 9176
imp 9207 89
all 9208
imp 9209 89
* 9176 5
= 9185 9211
imp 9212 89
all 9213
imp 9214 89
imp 9210 9215
* 1646 945
s 9217
* 9218 1
= 9219 17
imp 9220 89
all 9221
imp 9222 89
= 9219 69
imp 9224 89
all 9225
imp 9226 89
imp 9223 9227
all 9228
* 561 512
s 9230
spec 249 9231 1158
spec 9229 9089 9232
spec 9216 6762 9233
* 9231 17
= 9235 9089
spec 9204 17 1158
mp 9236 9237 1158
intro 9238
mp 9206 9234 9239
subst 9189 9190 9090 9199 9240
subst 9181 127 1 9182 9241
mp 9127 1158 9242
intro 9243
mp 9122 9174 9244
intro 9245
dne 9246
subst 9088 9090 9094 9120 9247
intro 9248
gen 9249
mp 9080 9083 9250
intro 9251
mp 9070 1158 9252
intro 9253
gen 9254
mp 8963 1158 9255
intro 9256
dne 9257
mp 9054 1158 9258
intro 9259
gen 9260
mp 8966 9039 9261
intro 9262
dne 9263
mp 8959 1158 9264
intro 9265
gen 9266
mp 8877 8944 9267
intro 9268
dne 9269
intro 9270
intro 9271
gen 9272
mp 8892 8940 9273
mp 8880 8884 9274
intro 9275
intro 9276
gen 9277
gen 9278
mp 443 8873 9279
intro 9280
s 148
* 17 9282
+ 9283 5
* 112 9284
s 9285
= 9286 1
* 17 17
* 5 9288
* 1 9289
+ 2826 1076
+ 9290 9291
+ 51 9292
s 348
* 9294 9282
= 1 9295
= 9295 1
+ 51 1076
+ 51 2826
* 9298 9299
+ 51 845
+ 51 2741
* 9301 9302
= 9303 1
+ 9290 1076
+ 9299 9305
* 5 7954
+ 9307 845
+ 9302 9308
= 9309 1
+ 2826 9305
+ 51 9311
+ 2741 9308
+ 51 9313
= 9314 216
+ 9307 1
+ 2741 9316
+ 2741 1
+ 9307 9318
= 9317 9319
+ 843 8
+ 843 1
+ 5 9322
= 9321 9323
all 9324
spec 34 2826 1158
spec 9325 9290 9326
spec 9320 1076 9327
refl 9312
law 9329
subst 9315 9311 9292 9328 9330
+ 9302 1
+ 51 9318
= 9332 9333
+ 7512 1
= 9335 8778
all 9336
spec 23 51 1158
spec 9337 2826 9338
spec 9334 9305 9339
subst 9310 9312 9293 9331 9340
* 51 9299
* 1076 9299
+ 9342 9343
* 51 9302
* 845 9302
+ 9345 9346
= 9347 1
+ 9299 9343
+ 9302 9346
= 9350 9332
= 9346 1
+ 1076 9290
+ 845 1
+ 1 845
= 9354 9355
spec 15 1076 1158
spec 9356 9290 9357
* 1076 2826
+ 8246 9359
* 845 51
* 845 2741
+ 9361 9362
= 9363 1
+ 1076 9359
+ 845 9362
= 9366 9354
= 9362 1
* 1 9288
* 5 9369
* 5 7953
* 17 9371
= 9372 1
* 64 9288
spec 8255 9288 8256
* 59 9288
* 69 7953
* 1 7953
= 9377 9378
= 70 2826
spec 66 5 1158
spec 9380 1 9381
refl 9376
law 9383
subst 9379 59 64 9382 9384
= 1 9377
spec 3445 1 3446
spec 84 9288 9387
subst 9386 9376 9370 9388 9384
subst 9373 9376 9374 9385 9389
subst 9373 9374 9290 9375 9390
* 17 2826
* 5 9392
* 112 2741
* 17 9394
= 9395 70
= 9394 1
* 2826 17
spec 3365 17 3366
* 70 17
* 148 112
= 9401 3317
refl 9400
law 9403
subst 9402 70 2826 3341 9404
= 1 9401
spec 3377 17 3383
subst 9406 9400 9392 9407 9404
subst 9397 9400 9398 9405 9408
subst 9397 9398 9369 9399 9409
refl 9393
law 9411
subst 9396 9392 9369 9410 9412
spec 3444 2826 3447
subst 9368 9393 9370 9413 9414
subst 9368 9370 9290 9391 9415
refl 9365
law 9417
subst 9367 9359 9290 9416 9418
+ 1 9362
= 9363 9420
spec 53 1076 1158
refl 9360
law 9423
subst 9421 8246 1076 9422 9424
subst 9364 9365 9353 9419 9425
* 845 216
+ 9361 3442
= 9427 9428
* 3239 8
* 3239 5
+ 9431 8184
= 9430 9432
all 9433
spec 74 1076 1158
spec 9434 51 9435
spec 9429 2826 9436
subst 9352 9360 9353 9426 9437
subst 9352 9353 9305 9358 9438
refl 9349
law 9440
subst 9351 9343 9305 9439 9441
+ 1 9346
= 9347 9443
= 9345 1
* 51 51
* 51 2826
+ 9446 9447
* 51 2741
+ 9446 9449
= 9450 1
+ 51 9447
+ 51 9449
= 9453 216
spec 56 2826 1158
refl 9452
law 9456
subst 9454 9447 2826 9455 9457
+ 1 9449
= 9450 9459
spec 56 51 1158
refl 9448
law 9462
subst 9460 9446 51 9461 9463
subst 9451 9452 9299 9458 9464
* 51 216
+ 9446 55
= 9466 9467
spec 8747 51 8748
spec 9468 2826 9469
subst 9445 9448 9299 9465 9470
refl 9344
law 9472
subst 9444 9342 9299 9471 9473
subst 9348 9349 9306 9442 9474
* 9301 1
+ 55 3442
= 9476 9477
spec 7516 1076 7517
spec 9478 9299 9479
subst 9304 9344 9306 9475 9480
subst 9304 9306 9293 9341 9481
* 9298 402
* 9301 9282
= 9484 9476
= 9282 1
+ 2826 51
+ 1 2741
= 9318 9488
spec 15 2826 1158
spec 9489 51 9490
s 2826
+ 2741 51
= 1 9493
= 9493 1
+ 2826 0
s 9496
+ 2741 0
s 9498
= 9499 193
add0 2826
law 9501
refl 9497
law 9503
subst 9500 9496 2826 9502 9504
addS 2826 0
law 9506
subst 9495 9497 9492 9505 9507
refl 9487
law 9509
subst 9494 9487 9492 9508 9510
= 9282 193
refl 402
law 9513
subst 9512 70 2826 3341 9514
subst 9486 9492 9487 9511 9515
subst 9486 9487 9299 9491 9516
refl 9483
law 9518
subst 9485 402 9299 9517 9519
* 1 9282
= 9295 9521
= 9294 1
+ 1076 51
spec 9356 51 9357
+ 845 51
= 1 9526
= 9526 1
+ 1076 0
s 9529
+ 845 0
s 9531
= 9532 193
add0 1076
law 9534
refl 9530
law 9536
subst 9533 9529 1076 9535 9537
addS 1076 0
law 9539
subst 9528 9530 1077 9538 9540
refl 9524
law 9542
subst 9527 9524 1077 9541 9543
= 9294 193
refl 407
law 9546
subst 9545 69 1076 3452 9547
subst 9523 1077 9524 9544 9548
subst 9523 9524 9298 9525 9549
refl 408
law 9551
subst 9522 407 9298 9550 9552
subst 9297 9483 9300 9520 9553
subst 9297 9300 9293 9482 9554
subst 9296 408 9293 9555 9552
+ 9292 51
+ 2741 845
+ 9307 9558
+ 9559 51
= 9560 1
+ 51 9291
+ 9290 9562
+ 9307 216
+ 51 9316
= 9564 9565
* 17 7976
+ 9567 8
+ 9567 1
+ 5 9569
= 9568 9570
all 9571
spec 34 9290 1158
spec 9572 51 9573
spec 9566 9291 9574
+ 9291 51
+ 9290 9576
+ 9558 51
+ 9307 9578
= 9579 9316
= 9578 1
+ 2826 9298
+ 2741 216
= 9583 9333
spec 9325 51 9326
spec 9584 1076 9585
+ 2826 9524
+ 2741 9526
= 9588 9318
refl 9587
law 9590
subst 9589 9524 9298 9525 9591
+ 9558 1
+ 2741 9354
= 9593 9594
+ 843 5
+ 9596 1
= 9597 9321
all 9598
spec 23 2826 1158
spec 9599 1076 9600
spec 9595 51 9601
subst 9581 9587 9582 9592 9602
subst 9581 9582 9562 9586 9603
refl 9577
law 9605
subst 9580 9576 9562 9604 9606
+ 9559 1
+ 9307 9593
= 9608 9609
+ 9567 5
+ 9611 1
= 9612 9568
all 9613
spec 23 9290 1158
spec 9614 9291 9615
spec 9610 51 9616
subst 9561 9577 9563 9607 9617
subst 9561 9563 9293 9575 9618
s 9292
= 1 9560
+ 9292 0
s 9622
+ 9559 0
s 9624
= 9625 193
add0 9292
law 9627
refl 9623
law 9629
subst 9626 9622 9292 9628 9630
addS 9292 0
law 9632
subst 9561 9623 9620 9631 9633
refl 9557
law 9635
subst 9621 9557 9620 9634 9636
= 9286 193
= 9285 1
* 1 1076
+ 9640 5
+ 1 9641
* 17 9642
* 5 845
+ 9644 17
+ 5 9645
* 112 9646
= 9647 1
* 17 9641
+ 70 9649
* 112 9645
+ 148 9651
= 9652 1
+ 2826 9649
+ 2741 9651
= 9655 9318
= 9651 1
* 17 9640
+ 9658 69
* 112 9644
+ 9660 348
= 9661 1
+ 9290 69
+ 9307 348
= 9664 9316
refl 9663
law 9666
subst 9665 69 1076 3452 9667
+ 1 348
= 9661 9669
= 9660 1
* 17 1076
* 1 9672
* 5 8636
= 9674 59
= 8636 1
* 1076 17
spec 3444 17 3447
* 69 17
= 8642 3317
refl 9679
law 9681
subst 9680 69 1076 3452 9682
= 1 8642
spec 3459 17 3460
subst 9684 9679 9672 9685 9682
subst 9676 9679 9677 9683 9686
subst 9676 9677 9289 9678 9687
refl 9673
law 9689
subst 9675 9672 9289 9688 9690
* 2826 1076
spec 3365 1076 3366
* 70 1076
* 148 845
= 9695 7952
refl 9694
law 9697
subst 9696 70 2826 3341 9698
= 1 9695
spec 3377 1076 3383
subst 9700 9694 9658 9701 9698
subst 9671 9694 9692 9699 9702
subst 9671 9692 9673 9693 9703
subst 9671 9673 9290 9691 9704
refl 9659
law 9706
subst 9670 9658 9290 9705 9707
subst 9662 9663 9305 9668 9708
+ 9644 1
* 112 9710
+ 9660 238
= 9711 9712
spec 3398 9640 3399
spec 9713 5 9714
subst 9657 9659 9305 9709 9715
refl 9654
law 9717
subst 9656 9649 9305 9716 9718
+ 1 9651
= 9652 9720
refl 9650
law 9722
subst 9721 70 2826 3341 9723
subst 9653 9654 9311 9719 9724
spec 3398 1 3399
spec 7365 9641 9726
subst 9648 9650 9311 9725 9727
subst 9648 9311 9292 9328 9728
= 9285 238
= 9284 1
+ 9641 1
+ 9645 5
= 9733 1
+ 9640 13
+ 9644 8
+ 5 9710
= 9736 9737
* 17 3239
+ 9739 8
+ 9739 1
+ 5 9741
= 9740 9742
all 9743
spec 34 9640 1158
spec 9744 1 9745
spec 9738 5 9746
+ 9640 8
+ 9644 18
= 9749 9710
refl 9748
law 9751
subst 9750 8 13 7558 9752
+ 9645 1
+ 9644 25
= 9754 9755
+ 9739 5
+ 9757 1
= 9758 9740
all 9759
spec 23 9640 1158
spec 9760 5 9761
spec 9756 1 9762
subst 9734 9748 9735 9753 9763
subst 9734 9735 9642 9747 9764
= 9284 13
= 9283 1
* 5 9299
* 17 9302
= 9769 1
+ 5 9640
spec 6672 9640 6673
* 5 2826
+ 7349 9773
* 17 2741
+ 7352 9775
= 9776 1
+ 5 9773
+ 17 9775
= 9779 25
= 9775 1
* 64 17
spec 8255 17 8256
* 59 17
* 69 112
= 9785 3317
refl 9784
law 9787
subst 9786 59 64 9382 9788
= 1 9785
spec 84 17 9387
subst 9790 9784 9773 9791 9788
subst 9781 9784 9782 9789 9792
subst 9781 9782 9640 9783 9793
refl 9778
law 9795
subst 9780 9773 9640 9794 9796
+ 1 9775
= 9776 9798
refl 9774
law 9800
subst 9799 7349 5 7375 9801
subst 9777 9778 9771 9797 9802
spec 7382 2826 7383
subst 9770 9774 9771 9803 9804
subst 9770 9771 9641 9772 9805
= 9283 70
refl 403
law 9808
subst 9807 402 9299 9517 9809
subst 9767 9768 9641 9806 9810
refl 404
law 9812
subst 9766 403 9641 9811 9813
subst 9731 9732 9642 9765 9814
refl 405
law 9816
subst 9730 404 9642 9815 9817
subst 9639 9643 9292 9729 9818
refl 406
law 9820
subst 9638 405 9292 9819 9821
subst 9287 9620 9557 9637 9822
subst 9287 9557 9293 9619 9823
subst 9287 9293 408 9556 9824
gen 9825
gen 9826
gen 9827
mp 412 9281 9828
intro 9829
* 956 5
* 9231 1
s 9832
= 9831 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
= 58 364
imp 9841 89
all 9842
spec 5424 193 1158
spec 220 1 1158
mp 220 9844 9845
= 113 127
imp 9847 89
all 9848
imp 9849 89
imp 635 186
imp 5240 9851
spec 8925 17 8926
spec 9852 112 9853
+ 193 5
= 9855 17
spec 421 5 1158
+ 6 17
= 9858 1
+ 51 13
+ 168 5
= 1 9861
= 9861 1
+ 51 17
+ 9864 5
= 9865 1
+ 51 18
= 9867 216
refl 8778
law 9869
subst 9868 8 13 7558 9870
+ 9864 1
+ 51 25
= 9872 9873
spec 9337 5 9338
spec 9874 1 9875
subst 9866 8778 9860 9871 9876
= 9861 13
= 168 1
+ 5 51
spec 6672 51 6673
+ 17 51
= 1 9882
= 9882 1
+ 5 0
s 9885
+ 17 0
s 9887
= 9888 193
add0 5
law 9890
refl 9886
law 9892
subst 9889 9885 5 9891 9893
addS 5 0
law 9895
subst 9884 9886 6 9894 9896
refl 9880
law 9898
subst 9883 9880 6 9897 9899
subst 9879 9880 7512 9881 9900
refl 7
law 9902
subst 9878 6 7512 9901 9903
subst 9863 9335 9860 9877 9904
subst 9862 7 9860 9905 9903
+ 216 5
spec 9337 1 9338
spec 9336 5 9908
= 9858 42
= 6 1
+ 1 51
spec 15 1 1158
spec 14 51 9913
= 1 9880
= 9880 1
+ 1 0
s 9917
= 9886 193
add0 1
law 9920
refl 9918
law 9922
subst 9919 9917 1 9921 9923
addS 1 0
law 9925
subst 9916 9918 193 9924 9926
refl 9912
law 9928
subst 9915 9912 193 9927 9929
subst 9911 9912 216 9914 9930
refl 9855
law 9932
subst 9910 193 216 9931 9933
subst 9859 9907 9860 9909 9934
subst 9859 9860 7 9906 9935
subst 9859 7 17 1158 9936
mp 9856 9857 9937
intro 9938
mp 423 9854 9939
mp 9850 9940 1158
mp 6694 9846 9941
* 5590 5
s 9202
= 9943 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
* 956 1
* 955 955
* 955 9953
s 9954
= 9952 9955
imp 9956 89
all 9957
= 216 955
imp 9959 89
all 9960
imp 9961 89
spec 346 380 1158
= 216 568
imp 9964 89
all 9965
imp 9966 89
imp 229 9967
imp 6868 9968
spec 236 168 1158
spec 9969 364 9970
mp 6864 9971 6900
mp 5471 9972 1158
mp 9962 9963 9973
* 563 690
s 9975
* 9976 5
s 9185
= 9977 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
* 561 17
* 561 5589
* 9986 9987
+ 9988 5
* 5590 9989
= 9990 9944
imp 9991 89
all 9992
imp 9993 89
* 283 5
* 283 955
* 9995 9996
+ 9997 1
spec 9983 9998 1158
* 956 9998
* 9231 9997
s 10001
= 10000 10002
spec 9992 9997 1158
= 9990 1
* 956 9997
+ 10006 9952
* 5590 9988
+ 10008 9943
= 10009 1
+ 10006 9955
* 5589 5589
* 5589 10012
s 10013
+ 10008 10014
= 10015 1
* 513 9997
s 10017
+ 10006 10018
* 5479 9988
s 10020
+ 10008 10021
= 10022 1
+ 956 513
* 10024 9997
s 10025
+ 5590 5479
* 10027 9988
s 10028
* 1 9988
s 10030
= 10029 10031
= 1 9201
= 9201 1
+ 283 168
* 10035 512
s 10036
+ 561 283
* 10038 519
s 10039
= 10040 1
+ 955 513
s 10042
= 1 10027
+ 5590 1
+ 5589 1
s 10046
= 10045 10047
spec 11 955 1158
spec 10048 513 10049
refl 10024
law 10051
subst 10044 10024 10043 10050 10052
= 10040 193
* 10038 1
+ 571 288
= 10055 10056
+ 563 5
* 10058 1
+ 6110 59
= 10059 10060
all 10061
spec 80 283 1158
spec 10062 168 10063
spec 10057 512 10064
refl 10037
law 10066
subst 10054 10036 10042 10065 10067
subst 10041 10043 10024 10053 10068
s 4203
= 9201 10070
+ 283 17
s 10072
= 1 10038
addS 283 17
law 10075
refl 10035
law 10077
subst 10074 10035 10073 10076 10078
= 563 193
+ 561 112
= 1 10081
refl 10072
law 10083
subst 10082 10072 127 1158 10084
refl 561
law 10086
subst 10080 127 10072 10085 10087
subst 7523 10073 10035 10079 10088
refl 9231
law 10090
subst 10071 561 10035 10089 10091
subst 10034 10037 10024 10069 10092
subst 10033 9231 10024 10093 10091
refl 10026
law 10095
subst 10032 10024 9231 10094 10096
+ 10006 10017
s 10098
+ 10008 10020
s 10100
= 10101 193
= 1 10028
* 10027 1
* 5590 1
* 5479 1
+ 10105 10106
= 10104 10107
+ 9976 5
* 10109 1
* 9976 1
+ 10111 59
= 10110 10112
all 10113
spec 80 956 1158
spec 10114 513 10115
spec 10108 9997 10116
refl 10025
law 10118
subst 10103 10025 10098 10117 10119
refl 10099
law 10121
subst 10102 10098 10025 10120 10122
addS 10006 10017
law 10124
subst 10023 10099 10026 10123 10125
subst 10023 10026 10002 10097 10126
+ 10008 193
= 10015 10128
= 1 10020
= 10020 1
* 168 9995
* 512 9996
* 10132 10133
* 519 9987
* 1 10135
= 10136 10013
* 283 9986
= 1 10138
= 10138 1
* 168 5
* 283 10141
* 283 17
* 561 10143
= 10144 571
refl 10142
law 10146
subst 10145 10141 512 1158 10147
+ 9644 2741
+ 1076 10149
+ 5 10150
= 1 10144
= 10144 1
+ 5 1076
* 8104 10154
* 7495 7956
= 10156 1
+ 10154 10149
+ 7956 1
+ 17 9354
= 10159 10160
spec 7263 1076 7264
spec 10161 10149 10162
* 51 10154
* 112 10154
+ 10164 10165
* 51 7956
* 127 7956
+ 10167 10168
= 10169 1
+ 10154 10165
+ 7956 10168
= 10172 10159
= 10168 1
+ 2741 9644
+ 1 843
= 9322 10176
spec 15 2741 1158
spec 10177 9644 10178
* 112 1076
+ 148 10180
* 127 845
+ 146 10182
= 10183 1
+ 2741 10180
+ 843 10182
= 10186 9322
= 10182 1
* 5 348
* 17 3013
= 10190 70
refl 10189
law 10192
subst 10191 348 845 3588 10193
* 2741 17
* 843 1
* 17 1227
= 10196 10197
spec 3445 112 3446
spec 10198 17 10199
* 148 17
* 146 112
= 10202 3317
refl 10201
law 10204
subst 10203 148 2741 8677 10205
= 1 10202
* 146 1
* 127 70
= 10208 10209
spec 8652 5 8653
spec 10210 17 10211
subst 10207 10201 10180 10212 10205
subst 10188 10201 10195 10206 10213
subst 10188 10195 10189 10200 10214
subst 10188 10189 9644 10194 10215
refl 10185
law 10217
subst 10187 10180 9644 10216 10218
+ 1 10182
= 10183 10220
refl 10181
law 10222
subst 10221 148 2741 8677 10223
subst 10184 10185 10175 10219 10224
* 127 25
+ 146 1227
= 10226 10227
* 364 8
+ 728 730
= 10229 10230
all 10231
spec 74 112 1158
spec 10232 5 10233
spec 10228 1076 10234
subst 10174 10181 10175 10225 10235
subst 10174 10175 10149 10179 10236
refl 10171
law 10238
subst 10173 10165 10149 10237 10239
+ 1 10168
= 10169 10241
= 10167 1
* 51 1076
+ 7800 10244
+ 6879 8722
= 10246 1
+ 5 10244
+ 17 8722
= 10249 25
spec 56 1076 1158
refl 10248
law 10252
subst 10250 10244 1076 10251 10253
+ 1 8722
= 10246 10255
refl 10245
law 10257
subst 10256 7800 5 8736 10258
subst 10247 10248 10154 10254 10259
spec 8743 1076 8749
subst 10243 10245 10154 10260 10261
refl 10166
law 10263
subst 10242 10164 10154 10262 10264
subst 10170 10171 10158 10240 10265
spec 8844 10154 8845
subst 10157 10166 10158 10266 10267
subst 10157 10158 10151 10163 10268
* 8104 10141
* 7495 10143
= 10271 8842
= 10143 1
* 9864 5
* 8104 17
= 10275 1
+ 7800 69
+ 6879 348
= 10278 1
+ 5 69
+ 17 348
= 10281 25
refl 10280
law 10283
subst 10282 69 1076 3452 10284
= 10278 9669
refl 10277
law 10287
subst 10286 7800 5 8736 10288
subst 10279 10280 10154 10285 10289
= 8823 8826
spec 7516 17 7517
spec 10291 5 10292
subst 10276 10277 10154 10290 10293
= 10143 2826
= 283 1
spec 4276 51 4277
= 1 8300
= 8300 1
= 8305 193
add0 17
law 10301
refl 9888
law 10303
subst 10300 9887 17 10302 10304
addS 17 0
law 10306
subst 10299 9888 168 10305 10307
refl 9882
law 10309
subst 10298 9882 168 10308 10310
subst 10296 9882 9864 10297 10311
refl 10141
law 10313
subst 10295 168 9864 10312 10314
subst 10273 10274 10154 10294 10315
refl 10270
law 10317
subst 10272 10141 10154 10316 10318
* 1 10143
= 10144 10320
subst 10321 283 8104 8318 10147
subst 10153 10270 10155 10319 10322
subst 10153 10155 10151 10269 10323
subst 10152 10142 10151 10324 10147
+ 5 2741
* 9864 10326
+ 17 843
* 8104 10328
= 10329 1
+ 1076 9644
+ 10326 10331
+ 845 9739
+ 10328 10333
= 10334 1
+ 2741 10331
+ 5 10336
+ 843 10333
+ 17 10338
= 10339 25
= 10338 1
+ 1076 10175
+ 843 9739
+ 845 10343
= 10344 9354
refl 10342
law 10346
subst 10345 10175 10149 10179 10347
+ 843 9354
+ 845 9322
= 10349 10350
+ 3237 8
+ 5 3492
= 10352 10353
all 10354
spec 34 2741 1158
spec 10355 1076 10356
spec 10351 9644 10357
subst 10341 10342 10150 10348 10358
refl 10337
law 10360
subst 10340 10336 10150 10359 10361
+ 10328 1
+ 17 9322
= 10363 10364
spec 7263 2741 7264
spec 10365 10331 10366
subst 10335 10337 10151 10362 10367
* 51 10326
* 17 10326
+ 10369 10370
* 51 10328
* 112 10328
+ 10372 10373
= 10374 1
+ 10326 10370
+ 10328 10373
= 10377 10363
= 10373 1
+ 69 9775
* 112 843
+ 348 10381
= 10382 1
+ 1076 9775
+ 845 10381
= 10385 9354
= 10381 1
* 1076 112
spec 3444 112 3447
* 348 127
= 10390 3585
refl 9785
law 10392
subst 10391 69 1076 3452 10393
= 1 10390
spec 3459 112 3460
subst 10395 9785 9775 10396 10393
subst 10387 9785 10388 10394 10397
subst 10387 10388 9644 10389 10398
refl 10384
law 10400
subst 10386 9775 9644 10399 10401
+ 1 10381
= 10382 10403
refl 10380
law 10405
subst 10404 69 1076 3452 10406
subst 10383 10384 10331 10402 10407
* 112 25
+ 348 238
= 10409 10410
spec 3398 5 3399
spec 10411 2741 10412
subst 10379 10380 10331 10408 10413
refl 10376
law 10415
subst 10378 10370 10331 10414 10416
+ 1 10373
= 10374 10418
= 10372 1
+ 7800 9449
* 51 843
+ 6879 10422
= 10423 1
+ 5 9449
+ 17 10422
= 10426 25
spec 56 2741 1158
refl 10425
law 10429
subst 10427 9449 2741 10428 10430
+ 1 10422
= 10423 10432
refl 10421
law 10434
subst 10433 7800 5 8736 10435
subst 10424 10425 10326 10431 10436
spec 8743 2741 8749
subst 10420 10421 10326 10437 10438
refl 10371
law 10440
subst 10419 10369 10326 10439 10441
subst 10375 10376 10332 10417 10442
spec 10291 10326 10292
subst 10330 10371 10332 10443 10444
subst 10330 10332 10151 10368 10445
* 9864 9995
* 8104 9986
= 10448 8823
= 9986 1
* 8104 5
* 7495 17
= 10452 1
+ 7800 148
+ 6879 146
= 10455 1
+ 5 148
+ 17 146
= 10458 25
refl 10457
law 10460
subst 10459 148 2741 8677 10461
+ 1 146
= 10455 10463
refl 10454
law 10465
subst 10464 7800 5 8736 10466
subst 10456 10457 10326 10462 10467
spec 8844 5 8845
subst 10453 10454 10326 10468 10469
= 9986 2826
refl 9995
law 10472
subst 10471 283 8104 8318 10473
subst 10450 10451 10326 10470 10474
refl 10447
law 10476
subst 10449 9995 10326 10475 10477
* 1 9986
= 10138 10479
refl 10132
law 10481
subst 10480 168 9864 10312 10482
subst 10140 10447 10327 10478 10483
subst 10140 10327 10151 10446 10484
subst 10140 10151 10142 10325 10485
subst 10140 10142 955 10148 10486
subst 10139 10132 955 10487 10482
* 5589 1
= 10489 10013
= 1 10135
= 10135 1
* 512 283
* 10493 955
* 519 561
* 10495 5589
* 1 5589
= 10496 10497
= 1607 4203
spec 66 512 1158
spec 10499 283 10500
refl 10494
law 10502
subst 10498 10493 955 10501 10503
= 1 10496
* 10495 1
* 519 571
= 10506 10507
* 1635 1
* 690 59
= 10509 10510
all 10511
spec 86 512 1158
spec 10512 283 10513
spec 10508 955 10514
subst 10505 10494 10133 10515 10503
subst 10492 10494 9953 10504 10516
refl 10133
law 10518
subst 10491 10133 9953 10517 10519
refl 9954
law 10521
subst 10490 9953 10133 10520 10522
subst 10137 955 10132 10488 10523
* 9986 1
* 5479 10525
* 10138 1607
= 10526 10527
* 6982 59
* 568 1637
= 10529 10530
all 10531
* 6107 59
* 4666 70
= 10533 10534
all 10535
all 10536
spec 354 168 1158
spec 10537 512 10538
spec 10532 9995 10539
spec 10528 9996 10540
subst 10131 10134 9954 10524 10541
refl 10017
law 10543
subst 10130 10017 9954 10542 10544
refl 10011
law 10546
subst 10129 9954 10017 10545 10547
subst 10016 10019 10002 10127 10548
+ 10008 1
= 10009 10550
refl 10007
law 10552
subst 10551 9952 9955 1158 10553
subst 10010 10011 10002 10549 10554
+ 9988 1
* 5590 10556
+ 10008 10105
= 10557 10558
* 9976 8
+ 9977 10111
= 10560 10561
all 10562
spec 74 956 1158
spec 10563 9997 10564
spec 10559 1 10565
subst 10005 10007 10002 10555 10566
mp 10003 10004 10567
intro 10568
mp 9994 9999 10569
intro 10570
mp 9985 1158 10571
intro 10572
gen 10573
mp 9958 9974 10574
intro 10575
dne 10576
mp 9951 1158 10577
intro 10578
gen 10579
mp 9843 9942 10580
intro 10581
dne 10582
mp 9840 1158 10583
intro 10584
gen 10585
mp 378 1158 10586
intro 10587
dne 10588
intro 10589
intro 10590
intro 10591
intro 10592
gen 10593
gen 10594
gen 10595
gen 10596
mp 401 9830 10597
intro 10598
* 3013 69
= 10600 1
* 112 83
* 112 69
* 127 10603
= 10604 1
* 112 8254
* 146 148
= 1 10607
spec 10210 70 10211
refl 350
law 10610
subst 10608 350 10606 10609 10611
= 10604 1227
= 10603 1
* 17 148
= 1 10615
= 10615 1
= 10615 70
refl 8254
law 10619
subst 10618 70 2826 3341 10620
subst 10617 9773 9640 9794 10621
subst 10616 8254 9640 10622 10620
* 17 64
= 10180 1
* 1 69
= 10189 59
refl 10626
law 10628
subst 10627 69 1076 3452 10629
* 2826 5
spec 3365 5 3366
* 70 5
= 10201 2826
refl 10633
law 10635
subst 10634 70 2826 3341 10636
= 1 10201
spec 3377 5 3383
subst 10638 10633 10624 10639 10636
subst 10625 10633 10631 10637 10640
subst 10625 10631 10626 10632 10641
subst 10625 10626 9640 10630 10642
= 10603 238
refl 83
law 10645
subst 10644 59 64 9382 10646
subst 10614 10624 9640 10643 10647
subst 10614 9640 8254 10623 10648
refl 10602
law 10650
subst 10613 83 8254 10649 10651
subst 10605 10606 350 10612 10652
spec 8651 59 8654
subst 10601 10602 350 10653 10654
gen 10655
gen 10656
gen 10657
gen 10658
mp 355 10599 10659
intro 10660
spec 337 1 1158
mp 229 10662 1158
* 168 1
* 17 9288
s 10665
= 10664 10666
imp 10667 89
all 10668
imp 10669 89
s 59
* 6 10671
= 10672 341
spec 10668 10671 1158
s 64
* 193 10675
* 1 1
* 1 10677
s 10678
= 10676 10679
subst 1250 5 193 1158 1367
s 6
* 6 5
s 10683
* 10682 10684
= 10685 1
+ 10677 10678
+ 10677 10687
+ 10677 10688
+ 1 10689
+ 1 10690
+ 1 10691
+ 51 10692
+ 51 10693
* 193 193
* 193 10695
s 10696
* 6 6
* 6 10698
s 10699
= 1 10700
= 10700 1
+ 10693 51
+ 339 340
+ 339 10704
+ 339 10705
+ 5 10706
+ 5 10707
+ 5 10708
+ 51 10709
+ 10710 51
= 10711 1
+ 10692 51
+ 51 10713
+ 10709 51
+ 51 10715
= 10716 216
= 10715 1
+ 51 10691
+ 1 10719
spec 8779 10691 8781
+ 10691 51
+ 1 10722
+ 10708 51
+ 5 10724
= 10725 8
= 10724 1
+ 51 10690
+ 1 10728
spec 8779 10690 8781
+ 10690 51
+ 1 10731
+ 10707 51
+ 5 10733
= 10734 8
= 10733 1
+ 51 10689
+ 1 10737
spec 8779 10689 8781
+ 10689 51
+ 1 10740
+ 10706 51
+ 5 10742
= 10743 8
= 10742 1
+ 51 10688
+ 10677 10746
+ 339 216
+ 339 1
+ 51 10749
= 10748 10750
+ 9288 8
+ 9288 1
+ 5 10753
= 10752 10754
all 10755
spec 34 10677 1158
spec 10756 51 10757
spec 10751 10688 10758
+ 10688 51
+ 10677 10760
+ 10705 51
+ 339 10762
= 10763 10749
= 10762 1
+ 51 10687
+ 10677 10766
spec 10751 10687 10758
+ 10687 51
+ 10677 10769
+ 10704 51
+ 339 10771
= 10772 10749
= 10771 1
+ 51 10678
+ 10677 10775
spec 10751 10678 10758
+ 10678 51
+ 10677 10778
+ 340 51
+ 339 10780
= 10781 10749
+ 340 1
+ 1 340
= 10783 10784
spec 15 10678 1158
spec 10785 51 10786
refl 10779
law 10788
subst 10782 10778 10775 10787 10789
+ 10704 1
+ 339 10783
= 10791 10792
+ 9288 5
+ 10794 1
= 10795 10752
all 10796
spec 23 10677 1158
spec 10797 10678 10798
spec 10793 51 10799
subst 10774 10779 10776 10790 10800
subst 10774 10776 10766 10777 10801
refl 10770
law 10803
subst 10773 10769 10766 10802 10804
+ 10705 1
+ 339 10791
= 10806 10807
spec 10797 10687 10798
spec 10808 51 10809
subst 10765 10770 10767 10805 10810
subst 10765 10767 10746 10768 10811
refl 10761
law 10813
subst 10764 10760 10746 10812 10814
+ 10706 1
+ 339 10806
= 10816 10817
spec 10797 10688 10798
spec 10818 51 10819
subst 10745 10761 10747 10815 10820
subst 10745 10747 10737 10759 10821
refl 10741
law 10823
subst 10744 10740 10737 10822 10824
+ 10707 1
+ 5 10816
= 10826 10827
spec 22 10689 7299
spec 10828 51 10829
subst 10736 10741 10738 10825 10830
subst 10736 10738 10728 10739 10831
refl 10732
law 10833
subst 10735 10731 10728 10832 10834
+ 10708 1
+ 5 10826
= 10836 10837
spec 22 10690 7299
spec 10838 51 10839
subst 10727 10732 10729 10835 10840
subst 10727 10729 10719 10730 10841
refl 10723
law 10843
subst 10726 10722 10719 10842 10844
+ 10709 1
+ 5 10836
= 10846 10847
spec 22 10691 7299
spec 10848 51 10849
subst 10718 10723 10720 10845 10850
subst 10718 10720 10693 10721 10851
refl 10714
law 10853
subst 10717 10713 10693 10852 10854
+ 10710 1
+ 51 10846
= 10856 10857
spec 9337 10692 9338
spec 10858 51 10859
subst 10712 10714 10694 10855 10860
s 10693
= 1 10711
+ 10693 0
s 10864
+ 10710 0
s 10866
= 10867 193
add0 10693
law 10869
refl 10865
law 10871
subst 10868 10864 10693 10870 10872
addS 10693 0
law 10874
subst 10712 10865 10862 10873 10875
refl 10703
law 10877
subst 10863 10703 10862 10876 10878
= 10700 193
= 10699 1
+ 1 10677
+ 1 10882
+ 51 10883
* 216 10884
+ 5 339
+ 5 10886
+ 51 10887
* 7512 10888
= 10889 1
+ 1 10688
+ 10884 10891
+ 5 10705
+ 10888 10893
= 10894 1
+ 10883 10891
+ 51 10896
+ 10887 10893
+ 51 10898
= 10899 216
= 10898 1
+ 10882 10891
+ 1 10902
+ 10886 10893
+ 5 10904
= 10905 8
= 10904 1
+ 10677 10891
+ 1 10908
+ 339 10893
+ 5 10910
= 10911 8
+ 339 8
+ 5 10749
= 10913 10914
spec 10756 1 10757
spec 10915 10688 10916
refl 10909
law 10918
subst 10912 10908 10690 10917 10919
+ 10886 1
= 10921 10914
spec 22 10677 7299
spec 10922 10891 10923
subst 10907 10909 10691 10920 10924
refl 10903
law 10926
subst 10906 10902 10691 10925 10927
+ 10887 1
+ 5 10921
= 10929 10930
spec 22 10882 7299
spec 10931 10891 10932
subst 10901 10903 10692 10928 10933
refl 10897
law 10935
subst 10900 10896 10692 10934 10936
+ 10888 1
+ 51 10929
= 10938 10939
spec 9337 10883 9338
spec 10940 10891 10941
subst 10895 10897 10693 10937 10942
* 51 10884
* 1 10884
+ 10944 10945
* 51 10888
* 5 10888
+ 10947 10948
= 10949 1
+ 10884 10945
+ 10888 10948
= 10952 10938
= 10948 1
* 1 10883
+ 52 10955
* 5 10887
+ 7349 10957
= 10958 1
+ 1 10955
+ 5 10957
= 10961 8
= 10957 1
* 1 10882
+ 10677 10964
* 5 10886
+ 339 10966
= 10967 10749
* 5 8
+ 339 59
= 10969 10970
spec 73 1 7403
spec 10971 10677 10972
refl 10965
law 10974
subst 10968 10964 10687 10973 10975
spec 10971 10882 10972
subst 10963 10965 10688 10976 10977
refl 10960
law 10979
subst 10962 10955 10688 10978 10980
+ 1 10957
= 10958 10982
refl 10956
law 10984
subst 10983 52 1 7411 10985
subst 10959 10960 10891 10981 10986
spec 7418 10883 7419
subst 10954 10956 10891 10987 10988
refl 10951
law 10990
subst 10953 10945 10891 10989 10991
+ 1 10948
= 10949 10993
= 10947 1
* 51 10883
+ 9446 10996
* 51 10887
+ 9446 10998
= 10999 1
+ 51 10996
+ 51 10998
= 11002 216
= 10998 1
* 51 10882
+ 55 11005
* 51 10886
+ 7800 11007
= 11008 1
+ 1 11005
+ 5 11007
= 11011 8
= 11007 1
* 51 10677
+ 55 11014
* 51 339
+ 7800 11016
= 11017 1
+ 1 11014
+ 5 11016
= 11020 8
spec 56 10677 1158
refl 11019
law 11023
subst 11021 11014 10677 11022 11024
+ 1 11016
= 11017 11026
refl 11015
law 11028
subst 11027 55 1 7882 11029
subst 11018 11019 10882 11025 11030
spec 8747 1 8748
spec 8746 10677 11032
subst 11013 11015 10882 11031 11033
refl 11010
law 11035
subst 11012 11005 10882 11034 11036
+ 1 11007
= 11008 11038
refl 11006
law 11040
subst 11039 55 1 7882 11041
subst 11009 11010 10883 11037 11042
spec 8746 10882 11032
subst 11004 11006 10883 11043 11044
refl 11001
law 11046
subst 11003 10996 10883 11045 11047
+ 1 10998
= 10999 11049
refl 10997
law 11051
subst 11050 9446 51 9461 11052
subst 11000 11001 10884 11048 11053
spec 9468 10883 9469
subst 10995 10997 10884 11054 11055
refl 10946
law 11057
subst 10994 10944 10884 11056 11058
subst 10950 10951 10892 10992 11059
spec 7516 1 7517
spec 7515 10884 11061
subst 10890 10946 10892 11060 11062
subst 10890 10892 10693 10943 11063
* 216 10695
* 7512 10698
= 11066 7513
= 10698 1
* 216 216
* 7512 7512
= 11070 1
+ 216 10882
spec 9336 10882 9908
* 1 216
+ 9466 11074
* 51 7512
* 5 7512
+ 11076 11077
= 11078 1
+ 216 11074
+ 7512 11077
= 11081 9335
= 11077 1
+ 52 10677
+ 7349 339
+ 1 339
= 11085 11086
refl 11084
law 11088
subst 11087 52 1 7411 11089
spec 7418 1 7419
subst 11083 11084 10882 11090 11091
refl 11080
law 11093
subst 11082 11074 10882 11092 11094
+ 1 11077
= 11078 11096
= 11076 1
+ 9446 7800
= 11099 1
+ 51 55
+ 51 7800
= 11102 216
refl 11101
law 11104
subst 11103 55 1 7882 11105
+ 1 7800
= 11099 11107
refl 9467
law 11109
subst 11108 9446 51 9461 11110
subst 11100 11101 216 11106 11111
spec 9468 1 9469
subst 11098 9467 216 11112 11113
refl 11075
law 11115
subst 11097 9466 216 11114 11116
subst 11079 11080 11072 11095 11117
spec 7515 216 11061
subst 11071 11075 11072 11118 11119
subst 11071 11072 10884 11073 11120
* 216 193
* 7512 6
= 11123 7513
refl 11122
law 11125
subst 11124 193 216 9931 11126
* 1 6
= 10698 11128
refl 10695
law 11130
subst 11129 193 216 9931 11131
subst 11068 11122 11069 11127 11132
subst 11068 11069 10884 11121 11133
refl 11065
law 11135
subst 11067 10695 10884 11134 11136
* 1 10698
= 10699 11138
refl 10696
law 11140
subst 11139 193 216 9931 11141
subst 10881 11065 10885 11137 11142
subst 10881 10885 10693 11064 11143
refl 10697
law 11145
subst 10880 10696 10693 11144 11146
subst 10702 10862 10703 10879 11147
subst 10702 10703 10694 10861 11148
subst 10701 10697 10694 11149 11146
+ 51 216
+ 51 10882
* 11151 11152
+ 51 7512
+ 51 10886
* 11154 11155
= 11156 1
+ 1 10891
+ 51 11158
+ 11152 11159
+ 5 10893
+ 51 11161
+ 11155 11162
= 11163 1
+ 10882 11159
+ 51 11165
+ 10886 11162
+ 51 11167
= 11168 216
= 11167 1
+ 10677 11159
+ 1 11171
+ 339 11162
+ 5 11173
= 11174 8
= 11173 1
+ 10677 11158
+ 51 11177
+ 339 11161
+ 51 11179
= 11180 216
= 11179 1
spec 10915 10891 10916
subst 11182 10909 10691 10920 11183
refl 11178
law 11185
subst 11181 11177 10691 11184 11186
spec 10751 11158 10758
subst 11176 11178 10719 11187 11188
refl 11172
law 11190
subst 11175 11171 10719 11189 11191
spec 10922 11159 10923
subst 11170 11172 10720 11192 11193
subst 11170 10720 10693 10721 11194
refl 11166
law 11196
subst 11169 11165 10693 11195 11197
+ 11155 1
+ 51 10921
= 11199 11200
spec 9337 10882 9338
spec 11201 11159 11202
subst 11164 11166 10694 11198 11203
* 51 11152
* 216 11152
+ 11205 11206
* 51 11155
* 7512 11155
+ 11208 11209
= 11210 1
+ 11152 11206
+ 11155 11209
= 11213 11199
= 11209 1
+ 1 10687
+ 11152 11216
+ 5 10704
+ 11155 11218
= 11219 1
+ 10882 11216
+ 51 11221
+ 10886 11218
+ 51 11223
= 11224 216
= 11223 1
+ 10677 11216
+ 1 11227
+ 339 11218
+ 5 11229
= 11230 8
spec 10915 10687 10916
refl 11228
law 11233
subst 11231 11227 10891 11232 11234
spec 10922 11216 10923
subst 11226 11228 11158 11235 11236
refl 11222
law 11238
subst 11225 11221 11158 11237 11239
spec 11201 11216 11202
subst 11220 11222 11159 11240 11241
* 1 11152
+ 11205 11243
* 5 11155
+ 11208 11245
= 11246 1
+ 11152 11243
+ 11155 11245
= 11249 11199
= 11245 1
+ 52 10964
+ 7349 10966
= 11253 1
+ 1 10964
+ 5 10966
= 11256 8
refl 11255
law 11258
subst 11257 10964 10687 10973 11259
+ 1 10966
= 11253 11261
refl 11252
law 11263
subst 11262 52 1 7411 11264
subst 11254 11255 11216 11260 11265
spec 7418 10882 7419
subst 11251 11252 11216 11266 11267
refl 11248
law 11269
subst 11250 11243 11216 11268 11270
+ 1 11245
= 11246 11272
= 11208 1
+ 9446 11005
+ 9446 11007
= 11276 1
+ 51 11005
+ 51 11007
= 11279 216
refl 11278
law 11281
subst 11280 11005 10882 11034 11282
= 11276 11038
refl 11275
law 11285
subst 11284 9446 51 9461 11286
subst 11277 11278 11152 11283 11287
spec 9468 10882 9469
subst 11274 11275 11152 11288 11289
refl 11244
law 11291
subst 11273 11205 11152 11290 11292
subst 11247 11248 11217 11271 11293
spec 7515 11152 11061
subst 11215 11244 11217 11294 11295
subst 11215 11217 11159 11242 11296
refl 11212
law 11298
subst 11214 11206 11159 11297 11299
+ 1 11209
= 11210 11301
refl 11207
law 11303
subst 11302 11205 11152 11290 11304
subst 11211 11212 11160 11300 11305
* 11154 1
+ 55 7513
= 11307 11308
spec 7516 216 7517
spec 11309 11152 11310
subst 11157 11207 11160 11306 11311
subst 11157 11160 10694 11204 11312
* 193 1
s 11314
* 11151 11315
* 11154 10684
= 11317 11307
= 10684 1
+ 10882 51
+ 10886 51
= 11321 1
+ 51 10677
+ 1 11323
spec 8779 10677 8781
+ 10677 51
+ 1 11326
+ 339 51
+ 5 11328
= 11329 8
= 10749 11086
spec 15 10677 1158
spec 11331 51 11332
refl 11327
law 11334
subst 11330 11326 11323 11333 11335
spec 10922 51 10923
subst 11322 11327 11324 11336 11337
subst 11322 11324 11152 11325 11338
s 10882
= 1 11321
+ 10882 0
s 11342
+ 10886 0
s 11344
= 11345 193
add0 10882
law 11347
refl 11343
law 11349
subst 11346 11342 10882 11348 11350
addS 10882 0
law 11352
subst 11322 11343 11340 11351 11353
refl 11320
law 11355
subst 11341 11320 11340 11354 11356
= 10684 193
= 10683 1
* 216 1
* 7512 5
= 11361 1
+ 55 10677
+ 7800 339
= 11364 11086
refl 11363
law 11366
subst 11365 55 1 7882 11367
spec 7515 1 11061
subst 11362 11363 10882 11368 11369
= 10683 64
refl 11314
law 11372
subst 11371 193 216 9931 11373
subst 11359 11360 10882 11370 11374
refl 11315
law 11376
subst 11358 11314 10882 11375 11377
subst 11319 11340 11320 11357 11378
subst 11319 11320 11152 11339 11379
refl 11316
law 11381
subst 11318 11315 11152 11380 11382
* 1 10684
= 10685 11384
s 193
= 10682 1
+ 216 51
+ 7512 51
= 11389 1
+ 51 9912
+ 51 9880
= 11392 216
refl 11391
law 11394
subst 11393 9912 216 9914 11395
spec 9336 51 9908
subst 11390 11391 11151 11396 11397
s 216
= 1 11389
+ 216 0
s 11401
+ 7512 0
s 11403
= 11404 193
add0 216
law 11406
refl 11402
law 11408
subst 11405 11401 216 11407 11409
addS 216 0
law 11411
subst 11390 11402 11399 11410 11412
refl 11388
law 11414
subst 11400 11388 11399 11413 11415
= 10682 193
refl 11386
law 11418
subst 11417 193 216 9931 11419
subst 11387 11399 11388 11416 11420
subst 11387 11388 11151 11398 11421
* 11386 11315
refl 11423
law 11424
subst 11385 11386 11151 11422 11425
subst 10686 11316 11153 11383 11426
subst 10686 11153 10694 11313 11427
subst 10686 10694 10697 11150 11428
subst 10680 193 5 10681 11429
mp 10673 10674 11430
intro 11431
mp 10670 1158 11432
intro 11433
gen 11434
mp 196 10663 11435
intro 11436
dne 11437
intro 11438
gen 11439
mp 347 10661 11440
intro 11441
spec 198 1 1158
= 0 1
imp 11444 89
imp 229 11445
spec 189 0 1158
spec 11446 1 11447
mp 229 11448 1158
subst 1377 1 0 1158 1477
mp 11444 11449 11450
intro 11451
mp 192 11443 11452
intro 11453
gen 11454
mp 338 11442 11455
intro 11456
imp 316 89
all 11458
= 5905 17
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 616 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
* 193 5
spec 300 11470 1158
spec 11469 17 11471
imp 624 89
all 11473
imp 11474 89
spec 11473 1 1158
imp 5912 624
* 381 1
+ 11478 5
= 11479 512
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 4878 11484
imp 11485 89
imp 11486 5293
all 11487
= 309 519
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 307 11493
imp 11494 89
= 519 318
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 307 11500
imp 11501 89
imp 11495 11502
all 11503
all 11504
spec 329 112 1158
spec 11505 17 11506
spec 11488 5 11507
spec 11477 1 11508
mp 316 11509 1158
mp 325 11476 11510
intro 11511
mp 11475 1158 11512
intro 11513
gen 11514
mp 11459 11472 11515
intro 11516
dne 11517
gen 11518
gen 11519
gen 11520
mp 336 11457 11521
intro 11522
mp 315 1158 6051
intro 11524
dne 11525
mp 307 1158 11526
mp 313 1158 1158
intro 11528
intro 11529
mp 315 1158 11530
intro 11531
dne 11532
spec 464 1 1158
= 1 6064
subst 11535 309 127 1158 6072
subst 2100 309 318 6073 11536
mp 319 11534 11537
intro 11538
mp 466 1158 11539
intro 11540
gen 11541
mp 312 11533 11542
intro 11543
dne 11544
mp 322 11527 11545
intro 11546
intro 11547
gen 11548
gen 11549
gen 11550
gen 11551
mp 330 11523 11552
intro 11553
= 289 168
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 287 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 299 11564
all 11565
= 7 168
imp 11567 89
all 11568
imp 11569 89
+ 10664 5
= 11571 0
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11570 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
ind 299
+ 58 0
= 11583 0
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 220 11588
imp 11589 89
spec 11579 0 1158
mp 220 1158 9845
* 193 0
+ 11593 0
= 11594 0
spec 11585 0 1158
* 6 0
+ 11597 0
= 11598 1
mul0 193
law 11600
add0 11593
law 11602
subst 11599 11593 0 11601 11603
mp 11595 11596 11604
intro 11605
mp 11587 11592 11606
intro 11607
mp 11590 11591 11608
intro 11609
mp 11581 11582 11610
+ 571 5
= 11612 283
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 8948 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
mp 293 1158 1158
intro 11623
intro 11624
mp 295 1158 11625
intro 11626
dne 11627
+ 6110 5
= 11629 561
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 9043 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
= 6 283
imp 11640 89
s 168
+ 11642 1
= 11643 561
imp 11644 89
all 11645
imp 11646 89
+ 571 168
= 11648 283
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 11647 11653
imp 11654 89
spec 11637 6 1158
imp 9879 89
+ 917 1
= 11658 5
imp 11659 89
all 11660
imp 11661 89
imp 11657 11662
imp 5318 11663
spec 210 6 1158
spec 11664 283 11665
mp 5261 11666 1158
mp 11641 11667 1158
mp 11647 1158 11668
+ 288 6
= 11670 168
spec 11650 1 1158
+ 568 168
= 11673 1
s 289
s 6095
= 11676 193
refl 11675
law 11678
subst 11677 289 17 1158 11679
addS 288 5
law 11681
subst 11674 11675 168 11680 11682
mp 11671 11672 11683
intro 11684
mp 11652 11669 11685
intro 11686
mp 11655 11656 11687
intro 11688
mp 11639 1158 11689
intro 11690
+ 571 0
= 11692 283
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 6868 11697
imp 11698 89
spec 11637 0 1158
spec 220 112 1158
mp 6868 1158 11701
* 283 193
+ 11703 0
= 11704 168
spec 11694 193 1158
+ 6540 0
= 11707 1
+ 288 283
= 6380 1
+ 64 1
+ 64 168
= 11711 11712
= 1 561
= 1 168
refl 6
law 11716
subst 11715 6 283 1158 11717
refl 283
law 11719
subst 11714 283 6 11718 11720
+ 58 6
refl 11722
law 11723
subst 11713 6 283 11721 11724
subst 11710 11670 168 11683 11725
mulS 283 1
law 11727
add0 11703
law 11729
subst 11708 11703 11709 11728 11730
subst 11708 11709 168 11726 11731
mp 11705 11706 11732
intro 11733
mp 11696 11702 11734
intro 11735
mp 11699 11700 11736
intro 11737
mp 11639 1158 11738
intro 11739
mp 11641 11691 11740
intro 11741
dne 11742
mp 11639 1158 11743
intro 11744
gen 11745
mp 292 11628 11746
intro 11747
dne 11748
intro 11749
mp 295 1158 6269
intro 11751
dne 11752
mp 287 11750 11753
mp 11622 1158 11754
intro 11755
gen 11756
mp 298 1158 11757
intro 11758
dne 11759
intro 11760
gen 11761
mp 11566 11611 11762
gen 11763
mp 301 11554 11764
intro 11765
= 8 283
imp 11767 89
all 11768
imp 11769 89
imp 11770 268
imp 229 11771
all 11772
imp 11773 272
imp 11774 89
imp 11775 89
imp 229 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 280 11781
all 11782
= 8 0
imp 11784 89
all 11785
imp 11786 89
imp 11787 268
imp 229 11788
all 11789
imp 11790 200
imp 11791 89
imp 11792 89
imp 229 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
ind 280
= 59 168
imp 11800 89
all 11801
imp 11802 89
imp 11787 11803
imp 229 11804
all 11805
imp 102 89
imp 11806 11807
imp 11808 89
imp 11809 89
imp 220 11810
imp 11811 89
spec 11796 193 1158
= 216 0
imp 11814 89
all 11815
imp 11816 89
spec 181 0 1158
imp 108 229
imp 225 11819
all 11820
spec 125 51 1158
spec 11821 1 11822
spec 11820 0 11823
mp 229 11824 1158
mp 11787 11825 1158
mp 11817 11818 11826
intro 11827
dne 11828
intro 11829
intro 11830
gen 11831
mp 11806 1158 11832
mp 102 11833 5887
intro 11834
mp 11809 11592 11835
intro 11836
mp 11812 11813 11837
intro 11838
mp 11798 11799 11839
= 8 561
imp 11841 89
all 11842
imp 11843 89
imp 11844 268
imp 229 11845
all 11846
imp 635 89
imp 11847 11848
imp 11849 89
imp 11850 89
imp 229 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
* 5 168
= 216 11857
imp 11858 89
all 11859
imp 11860 89
* 17 283
= 59 11862
imp 11863 89
all 11864
imp 11865 89
imp 11770 11866
imp 229 11867
all 11868
= 113 11857
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11869 11874
imp 11875 89
imp 11876 89
imp 11861 11877
imp 11878 89
spec 11854 11128 1158
= 216 168
imp 11881 89
all 11882
imp 11883 89
spec 236 1 1158
spec 235 6 11885
mp 229 11886 1158
spec 220 5 1158
mp 11884 11887 11888
mp 11861 1158 11889
imp 11715 89
= 70 112
imp 11892 89
all 11893
imp 11894 89
= 70 148
imp 11896 89
all 11897
imp 11898 89
imp 11895 11899
spec 249 1 1158
spec 248 5 11901
spec 11900 168 11902
imp 363 416
imp 229 11904
spec 11905 1 1158
mp 229 11906 1158
spec 251 17 9166
spec 209 168 6646
mp 11770 11909 1158
mp 11891 11910 1158
mp 287 11908 11911
mp 264 11907 11912
mp 268 11903 11913
mp 11866 1158 11914
intro 11915
= 64 11857
spec 11864 5 1158
= 2826 11862
subst 1377 1 168 1158 1477
* 1 283
= 288 11921
spec 66 168 1158
spec 11922 5 11923
subst 11919 168 1 11920 11924
mp 11917 11918 11925
intro 11926
mp 11866 1158 11927
intro 11928
mp 11891 11916 11929
intro 11930
dne 11931
intro 11932
intro 11933
gen 11934
mp 11869 1158 11935
= 8 11857
imp 11937 89
all 11938
imp 11939 89
spec 5025 1 5026
spec 6809 11128 11941
mp 121 11942 1158
spec 259 1 1158
spec 258 6 11944
mp 11884 11945 11888
mp 11940 11943 11946
mp 11873 11936 11947
intro 11948
mp 11876 11890 11949
intro 11950
mp 11879 11880 11951
intro 11952
intro 11953
mp 121 1158 1158
intro 11955
intro 11956
mp 273 1158 11957
intro 11958
dne 11959
mp 121 11954 11960
intro 11961
mp 271 1158 1158
intro 11963
intro 11964
mp 273 1158 11965
intro 11966
dne 11967
mp 271 11962 11968
intro 11969
mp 274 1158 1158
intro 11971
intro 11972
mp 276 1158 11973
intro 11974
dne 11975
mp 274 11970 11976
intro 11977
mp 276 1158 5218
intro 11979
dne 11980
mp 229 11978 11981
intro 11982
mp 277 11983 1158
mp 11856 1158 11984
intro 11985
gen 11986
mp 279 1158 11987
intro 11988
dne 11989
intro 11990
gen 11991
mp 11783 11840 11992
gen 11993
mp 282 11766 11994
intro 11995
+ 7352 1
= 11997 69
imp 11998 89
all 11999
imp 12000 89
= 25 7352
imp 12002 89
all 12003
imp 12004 89
= 113 8149
imp 12006 89
all 12007
imp 12008 89
+ 8149 1
= 12010 5
imp 12011 89
all 12012
imp 12013 89
imp 12014 121
imp 12009 12015
spec 6810 7349 6811
spec 12016 59 12017
= 5 7349
spec 6653 7349 6654
= 1 7352
refl 7349
law 12022
subst 12021 7349 5 7375 12023
mp 12019 12020 12024
mp 12005 12018 12025
= 12010 148
imp 12027 89
all 12028
imp 12029 89
imp 229 12030
imp 8974 12031
= 147 1225
imp 12033 89
all 12034
imp 12035 89
imp 108 12036
imp 6860 12037
all 12038
= 3477 112
imp 12040 89
all 12041
imp 12042 89
+ 3123 1
= 12044 148
imp 12045 89
all 12046
imp 12047 89
imp 108 12048
imp 12043 12049
all 12050
all 12051
spec 157 5 1158
spec 12052 5 12053
spec 12039 51 12054
spec 12032 1 12055
mp 5253 12056 5255
mp 229 12057 1158
mp 12001 12026 12058
intro 12059
gen 12060
gen 12061
mp 260 11996 12062
intro 12063
+ 9882 1
= 12065 9880
imp 12066 89
all 12067
imp 12068 89
= 3942 18
imp 12070 89
all 12071
imp 12072 89
imp 12073 6807
all 12074
spec 166 5 1158
spec 12075 1 12076
spec 164 51 12077
= 169 9880
imp 12079 89
all 12080
imp 12081 89
= 12065 168
imp 12083 89
all 12084
imp 12085 89
+ 8300 1
= 12087 283
imp 12088 89
all 12089
imp 12090 89
= 12087 5
imp 12092 89
all 12093
imp 12094 89
imp 5318 12095
imp 12091 12096
+ 7524 1
= 12098 17
imp 12099 89
all 12100
imp 12101 89
= 12098 5
imp 12103 89
all 12104
imp 12105 89
imp 108 12106
imp 12102 12107
all 12108
spec 125 9880 1158
spec 12109 6 12110
spec 12097 9912 12111
= 9880 6
imp 9884 12095
spec 110 9880 1158
spec 12114 6 12115
subst 11715 6 7512 9901 11717
subst 9884 7512 6 12117 9881
mp 12113 12116 12118
mp 12086 12112 12119
= 7 9880
imp 12121 89
all 12122
imp 12123 89
= 665 168
imp 12125 89
all 12126
imp 12127 89
imp 186 5318
imp 12128 12129
spec 5331 193 5332
spec 12130 9912 12131
mp 173 12132 1158
= 193 9912
imp 9911 186
spec 110 193 1158
spec 12135 9912 12136
subst 9915 9912 216 9914 9929
subst 9911 216 9912 12138 9931
mp 12134 12137 12139
mp 12124 12133 12140
mp 12082 12120 12141
mp 12069 12078 12142
intro 12143
gen 12144
gen 12145
mp 253 12064 12146
intro 12147
= 1227 348
imp 12149 89
all 12150
imp 12151 89
* 112 64
= 12153 69
spec 12150 64 1158
* 127 1076
= 12156 1
* 238 5
* 1225 17
= 12159 2826
refl 12158
law 12161
subst 12160 238 17 1158 12162
= 1 12159
spec 8652 1 8653
spec 3380 5 12165
subst 12164 12158 12153 12166 12162
subst 12157 12158 69 12163 12167
mp 12154 12155 12168
intro 12169
mp 12152 1158 12170
intro 12171
gen 12172
mp 241 1158 12173
intro 12174
dne 12175
intro 12176
gen 12177
gen 12178
gen 12179
mp 250 12148 12180
intro 12181
+ 9446 1
= 12183 69
imp 12184 89
all 12185
imp 12186 89
= 216 9446
imp 12188 89
all 12189
imp 12190 89
= 12183 5
imp 12192 89
all 12193
imp 12194 89
imp 12195 229
imp 12191 12196
spec 11821 9446 11822
spec 12197 59 12198
= 51 9446
= 51 1
imp 12201 229
spec 110 51 1158
spec 12202 9446 12203
= 1 9446
refl 9446
law 12206
subst 12205 9446 51 9461 12207
mp 12200 12204 12208
mp 12191 12199 12209
= 12183 148
imp 12211 89
all 12212
imp 12213 89
imp 229 12214
imp 493 12215
= 6880 1225
imp 12217 89
all 12218
imp 12219 89
imp 108 12220
imp 359 12221
all 12222
spec 6895 5 6896
spec 12223 51 12224
spec 12216 1 12225
mp 225 12226 1158
mp 229 12227 1158
mp 12187 12210 12228
intro 12229
intro 12230
gen 12231
gen 12232
mp 237 12182 12233
intro 12234
imp 97 220
spec 175 0 1158
spec 12236 1 12237
mp 97 12238 8930
gen 12239
mp 221 12235 12240
intro 12241
spec 5331 1 5332
spec 8924 5 12243
spec 5701 1 5702
mp 108 12245 1158
mp 187 12246 1158
mp 186 12244 12247
mp 204 12248 1158
mp 5309 5310 12249
intro 12250
dne 12251
intro 12252
intro 12253
gen 12254
gen 12255
mp 215 12242 12256
intro 12257
mp 192 11443 1158
= 562 112
imp 12260 89
all 12261
imp 12262 89
spec 12261 1 1158
+ 561 5
= 12265 1
= 1 133
refl 135
law 12268
subst 12267 135 17 1158 12269
subst 7181 17 135 12270 7188
= 12265 128
+ 51 4070
+ 112 193
+ 127 6
= 1 12275
= 12275 1
+ 112 216
+ 127 7512
= 12279 1
+ 51 113
+ 51 3941
= 12282 216
spec 3407 1 3408
refl 12281
law 12285
subst 12283 113 4070 12284 12286
+ 127 216
+ 51 128
= 12288 12289
spec 7750 51 7751
spec 12290 1 12291
subst 12280 12281 12273 12287 12292
= 12275 128
refl 12274
law 12295
subst 12294 193 216 9931 12296
subst 12277 12278 12273 12293 12297
subst 12276 12274 12273 12298 12296
+ 8104 1
+ 7495 5
= 12301 1
+ 7495 1
= 12303 12289
spec 9337 112 9338
spec 12304 1 12305
subst 12302 12281 12273 12287 12306
= 12265 13
refl 665
law 12309
subst 12308 283 8104 8318 12310
subst 12266 12300 12273 12307 12311
subst 12266 12273 12274 12299 12312
subst 12272 193 5 10681 12313
subst 12266 135 17 12271 12314
mp 8919 12264 12315
intro 12316
mp 12263 1158 12317
intro 12318
gen 12319
mp 196 12259 12320
intro 12321
dne 12322
mp 8922 1158 12323
intro 12324
= 112 1
= 112 113
= 1 8304
refl 9887
law 12329
subst 12328 9887 17 10302 12330
subst 12327 0 1 11450 12331
subst 12326 25 5 1158 12332
mp 37 1158 12333
intro 12334
dne 12335
mp 8922 1158 12336
intro 12337
mp 192 12325 12338
intro 12339
dne 12340
mp 8922 1158 12341
intro 12342
gen 12343
mp 107 1158 12344
intro 12345
dne 12346
intro 12347
intro 12348
gen 12349
gen 12350
mp 211 12258 12351
intro 12352
imp 186 89
= 8 168
imp 12355 89
all 12356
imp 12357 89
imp 12354 12358
all 12359
imp 206 12360
all 12361
imp 97 89
imp 12363 11787
all 12364
ind 206
mp 97 1158 8930
intro 12367
dne 12368
intro 12369
gen 12370
mp 12365 12366 12371
= 25 283
imp 12373 89
all 12374
imp 12375 89
spec 175 1 1158
spec 174 17 12377
imp 11848 363
spec 12379 1 1158
= 562 6
imp 12381 89
all 12382
imp 12383 89
imp 635 12384
spec 175 17 1158
spec 12385 1 12386
mp 121 12387 1158
subst 5328 193 5 10681 12388
mp 8922 1158 12389
intro 12390
mp 272 12380 12391
mp 264 12378 12392
subst 11844 193 5 10681 12393
mp 12376 1158 12394
intro 12395
gen 12396
mp 196 12259 12397
intro 12398
dne 12399
mp 12358 1158 12400
intro 12401
spec 97 6 1158
subst 11770 0 1 11450 12403
mp 12358 1158 12404
intro 12405
mp 192 12402 12406
intro 12407
dne 12408
intro 12409
gen 12410
intro 12411
gen 12412
mp 12362 12372 12413
mp 207 12353 12414
intro 12415
= 193 0
imp 12417 89
= 6 193
imp 12419 89
all 12420
imp 12421 89
imp 12418 12422
imp 198 12423
all 12424
= 0 0
imp 12426 89
= 0 193
imp 12428 89
all 12429
imp 12430 89
imp 12427 12431
ind 198
refl 0
law 12434
mp 12426 1158 12435
intro 12436
dne 12437
intro 12438
mp 12432 12433 12439
= 193 193
spec 12420 1 1158
refl 193
law 12443
mp 12441 12442 12444
intro 12445
intro 12446
intro 12447
gen 12448
mp 12425 12440 12449
mp 199 12416 12450
intro 12451
mp 186 12244 1158
spec 110 1 1158
spec 109 5 12454
subst 1250 5 1 1158 1367
mp 1377 12455 12456
mp 204 12453 12457
mp 5309 5310 12458
intro 12459
intro 12460
gen 12461
gen 12462
mp 190 12452 12463
intro 12464
nz 1
law 12466
+ 5 193
= 12468 9885
+ 1 6
= 12470 9917
= 6 0
imp 12471 12472
+ 1 168
= 12474 13
= 168 5
imp 12475 12476
all 12477
spec 46 193 1158
spec 12478 0 12479
spec 12473 5 12480
+ 17 6
= 12482 1
= 1 9887
refl 9885
law 12485
subst 12484 9885 5 9891 12486
subst 9863 5 9885 12487 1158
+ 17 7512
= 12489 1
+ 17 216
= 12491 9873
spec 7600 51 7601
spec 12492 1 12493
subst 12490 8778 9860 9871 12494
= 12482 25
refl 12468
law 12497
subst 12496 193 216 9931 12498
subst 12483 8777 9860 12495 12499
subst 12483 9860 7 9906 12500
subst 12483 7 9885 12488 12501
mp 12469 12481 12502
mp 12417 12467 12503
mp 89 1158 12504
intro 12505
gen 12506
mp 179 1158 12507
intro 12508
dne 12509
intro 12510
gen 12511
mp 182 12465 12512
intro 12513
spec 12126 1 1158
+ 283 5
= 12516 193
= 1 135
refl 25
law 12519
subst 12518 25 5 1158 12520
subst 1250 5 25 12521 1367
= 12516 1
+ 51 42
s 25
s 135
= 1 12526
= 12526 1
+ 42 51
+ 1687 51
= 12530 1
+ 1 9864
spec 8779 17 8781
+ 1 9882
+ 5 8300
= 12535 8
refl 12534
law 12537
subst 12536 9882 9864 10297 12538
+ 1687 1
= 12540 7598
spec 22 17 7299
spec 12541 51 12542
subst 12531 12534 12532 12539 12543
subst 12531 12532 12524 12533 12544
s 42
= 1 12530
+ 42 0
s 12548
+ 1687 0
s 12550
= 12551 193
add0 42
law 12553
refl 12549
law 12555
subst 12552 12548 42 12554 12556
addS 42 0
law 12558
subst 12531 12549 12546 12557 12559
refl 12529
law 12561
subst 12547 12529 12546 12560 12562
= 12526 193
refl 12525
law 12565
subst 12564 25 42 4278 12566
subst 12528 12546 12529 12563 12567
subst 12528 12529 12524 12545 12568
subst 12527 12525 12524 12569 12566
+ 8104 5
= 12571 1
+ 51 135
= 12573 216
refl 9873
law 12575
subst 12574 25 42 4278 12576
= 12300 12281
spec 9337 17 9338
spec 12578 1 12579
subst 12572 9873 12524 12577 12580
= 12516 13
refl 169
law 12583
subst 12582 168 9864 10312 12584
subst 12523 9872 12524 12581 12585
subst 12523 12524 12525 12570 12586
subst 12517 25 5 12522 12587
mp 170 12515 12588
intro 12589
mp 12128 1158 12590
intro 12591
gen 12592
mp 107 1158 12593
intro 12594
dne 12595
intro 12596
gen 12597
gen 12598
mp 176 12514 12599
intro 12600
spec 130 1 1158
+ 113 5
= 12603 18
= 3942 113
= 3941 112
imp 12605 12606
= 4637 8
= 3789 5
imp 12608 12609
all 12610
spec 40 113 1158
spec 12611 17 12612
spec 12607 5 12613
+ 3941 17
= 12615 1
+ 1 1687
+ 133 5
= 1 12618
= 12618 1
+ 776 5
= 12621 1
+ 5 4070
spec 32 112 7616
+ 17 3941
= 12625 25
refl 7598
law 12627
subst 12626 113 4070 12284 12628
+ 776 1
+ 17 128
= 12630 12631
spec 7263 112 7264
spec 12632 1 12633
subst 12622 7598 12623 12629 12634
subst 12622 12623 12617 12624 12635
= 12618 13
refl 159
law 12638
subst 12637 135 1687 4565 12639
subst 12620 12540 12617 12636 12640
subst 12619 159 12617 12641 12639
+ 4070 5
+ 2234 17
= 12644 1
+ 1 135
+ 5 133
= 12647 8
refl 12646
law 12649
subst 12648 135 1687 4565 12650
+ 2234 1
= 12652 3925
spec 22 112 7299
spec 12653 5 12654
subst 12645 12646 12617 12651 12655
= 12615 42
refl 12603
law 12658
subst 12657 113 4070 12284 12659
subst 12616 12643 12617 12656 12660
subst 12616 12617 159 12642 12661
subst 12616 159 18 1158 12662
mp 12604 12614 12663
mp 114 12602 12664
intro 12665
mp 132 1158 12666
intro 12667
gen 12668
mp 162 1158 12669
intro 12670
dne 12671
intro 12672
gen 12673
gen 12674
gen 12675
mp 167 12601 12676
intro 12677
+ 859 1
= 12679 146
imp 12680 89
all 12681
imp 12682 89
+ 3030 1
= 12684 859
imp 12685 89
all 12686
imp 12687 89
+ 2741 1227
+ 859 12689
= 12690 146
spec 12686 12689 1158
+ 843 64
+ 3030 12693
= 12694 3317
= 1 3787
refl 475
law 12697
subst 12696 475 127 1158 12698
subst 2043 127 475 12699 2341
* 3787 5
+ 843 12701
+ 3030 12702
* 3787 1
= 12703 12704
= 1 3941
refl 113
law 12707
subst 12706 113 17 1158 12708
subst 7181 17 113 12709 7188
= 12703 1
+ 2741 3237
+ 3306 12712
+ 64 12713
* 475 113
* 3787 3941
= 1 12716
= 12716 1
* 1914 4070
+ 17 512
* 12720 2234
= 12721 1
+ 64 2741
+ 3306 3237
+ 12723 12724
+ 1076 843
+ 3308 2817
+ 12726 12727
= 12728 1
+ 2741 12724
+ 64 12730
+ 843 12727
+ 1076 12732
= 12733 7989
+ 843 3391
+ 3308 9322
= 12735 12736
spec 10355 3306 10356
spec 12737 3237 12738
refl 12731
law 12740
subst 12734 12730 12713 12739 12741
+ 12726 1
+ 1076 9322
= 12743 12744
spec 8095 2741 8096
spec 12745 12724 12746
subst 12729 12731 12714 12742 12747
* 5 4070
* 364 4070
+ 12749 12750
* 17 2234
* 512 2234
+ 12752 12753
= 12754 1
+ 12723 12750
+ 12726 12753
= 12757 12743
= 12753 1
+ 730 859
+ 792 3030
= 12761 1
+ 3306 859
+ 3308 3030
= 12764 3391
spec 3300 112 3301
refl 12763
law 12767
subst 12765 859 3237 12766 12768
+ 1 3030
= 12761 12770
refl 12760
law 12772
subst 12771 730 3306 3319 12773
subst 12762 12763 12724 12769 12774
* 512 8
+ 792 794
= 12776 12777
* 519 8
+ 1605 1607
= 12779 12780
all 12781
spec 74 364 1158
spec 12782 1 12783
spec 12778 112 12784
subst 12759 12760 12724 12775 12785
refl 12756
law 12787
subst 12758 12750 12724 12786 12788
+ 1 12753
= 12754 12790
= 12752 1
+ 59 2741
+ 69 843
= 12794 10176
refl 12793
law 12796
subst 12795 59 64 9382 12797
spec 7366 1 7367
spec 72 112 12799
subst 12792 12793 12723 12798 12800
refl 12751
law 12802
subst 12791 12749 12723 12801 12803
subst 12755 12756 12725 12789 12804
* 12720 1
+ 70 794
= 12806 12807
* 135 1
+ 238 59
= 12809 12810
all 12811
spec 80 5 1158
spec 12812 364 12813
spec 12808 4070 12814
subst 12722 12751 12725 12805 12815
subst 12722 12725 12714 12748 12816
* 1914 113
* 12720 3941
= 12819 12806
refl 12818
law 12821
subst 12820 113 4070 12284 12822
* 1 3941
= 12716 12824
spec 4348 5 4349
refl 12715
law 12827
subst 12825 475 1914 12826 12828
subst 12718 12818 12719 12823 12829
subst 12718 12719 12714 12817 12830
subst 12717 12715 12714 12831 12828
+ 3306 2741
+ 64 12833
+ 3237 12834
+ 3308 843
+ 1076 12836
+ 2817 12837
= 12838 1
+ 3237 12833
+ 64 12840
+ 2817 12836
+ 1076 12842
= 12843 7989
= 12842 1
+ 3237 2741
+ 3306 12846
+ 2817 843
+ 3308 12848
= 12849 3391
+ 2817 1
+ 1 2817
= 12851 12852
spec 15 3237 1158
spec 12853 2741 12854
refl 12847
law 12856
subst 12850 12846 12712 12855 12857
+ 2817 3391
+ 3308 12851
= 12859 12860
* 364 519
+ 12862 8
+ 12862 1
+ 5 12864
= 12863 12865
all 12866
spec 34 3237 1158
spec 12867 3306 12868
spec 12861 2741 12869
subst 12845 12847 12713 12858 12870
refl 12841
law 12872
subst 12844 12840 12713 12871 12873
+ 2817 7989
+ 1076 12851
= 12875 12876
spec 12867 64 12868
spec 12877 12833 12878
subst 12839 12841 12714 12874 12879
* 475 1
+ 2741 12881
+ 3237 12882
+ 2817 12702
= 12884 12851
= 12702 1
+ 64 3306
+ 2741 12887
+ 1076 3308
+ 843 12889
= 12890 1
+ 2741 3306
+ 64 12892
+ 843 3308
+ 1076 12894
= 12895 7989
spec 10177 3306 10178
refl 12893
law 12898
subst 12896 12892 12833 12897 12899
+ 843 7989
= 12901 12744
spec 10355 64 10356
spec 12902 3306 12903
subst 12891 12893 12834 12900 12904
= 12702 9322
= 12701 1
* 1914 1
* 12720 5
= 12909 1
+ 59 730
+ 69 792
= 12912 1
+ 64 730
+ 1076 792
= 12915 7989
refl 12914
law 12917
subst 12916 730 3306 3319 12918
= 12912 4041
refl 12911
law 12921
subst 12920 59 64 9382 12922
subst 12913 12914 12887 12919 12923
spec 12808 1 12814
subst 12910 12911 12887 12924 12925
= 12701 64
refl 12881
law 12928
subst 12927 475 1914 12826 12929
subst 12907 12908 12887 12926 12930
refl 12882
law 12932
subst 12906 12881 12887 12931 12933
subst 12886 12888 12834 12905 12934
refl 12883
law 12936
subst 12885 12882 12834 12935 12937
+ 1 12702
= 12703 12939
+ 859 12882
refl 12941
law 12942
subst 12940 859 3237 12766 12943
subst 12711 12883 12835 12938 12944
subst 12711 12835 12714 12880 12945
subst 12711 12714 12715 12832 12946
subst 12705 113 17 12710 12947
subst 12695 475 127 12700 12948
mp 12691 12692 12949
intro 12950
mp 12688 1158 12951
intro 12952
gen 12953
mp 116 1158 12954
intro 12955
dne 12956
mp 12683 1158 12957
intro 12958
gen 12959
mp 131 1158 12960
intro 12961
dne 12962
intro 12963
intro 12964
gen 12965
gen 12966
gen 12967
gen 12968
mp 158 12678 12969
intro 12970
+ 812 1
= 12972 133
imp 12973 89
all 12974
imp 12975 89
+ 3737 1
= 12977 812
imp 12978 89
all 12979
imp 12980 89
+ 812 8
= 12982 133
spec 12979 8 1158
+ 3737 18
= 12985 4070
+ 3787 1
= 12985 12987
= 12985 1
+ 5 3878
+ 1 12990
+ 475 113
+ 3787 3941
= 1 12993
= 12993 1
+ 1914 4070
+ 12720 2234
= 12997 1
+ 1 3878
+ 5 12999
spec 32 3878 7616
+ 364 4070
+ 5 13002
+ 512 2234
+ 17 13004
= 13005 25
= 13004 1
+ 1 812
+ 5 3737
= 13009 8
spec 4348 112 4349
refl 13008
law 13012
subst 13010 812 3878 13011 13013
+ 519 8
+ 5 2493
= 13015 13016
all 13017
spec 34 364 1158
spec 13018 1 13019
spec 4233 112 13020
subst 13007 13008 12999 13014 13021
refl 13003
law 13023
subst 13006 13002 12999 13022 13024
+ 12720 1
+ 17 4231
= 13026 13027
spec 7263 364 7264
spec 13028 4070 13029
subst 12998 13003 13000 13025 13030
subst 12998 13000 12991 13001 13031
+ 1914 113
+ 12720 3941
= 13034 13026
refl 13033
law 13036
subst 13035 113 4070 12284 13037
+ 1 3941
= 12993 13039
refl 12992
law 13041
subst 13040 475 1914 12826 13042
subst 12995 13033 12996 13038 13043
subst 12995 12996 12991 13032 13044
subst 12994 12992 12991 13045 13042
+ 3878 13
+ 2033 914
= 13048 1
+ 1 1914
+ 112 13050
+ 5 12720
+ 127 13052
= 13053 1
+ 112 1914
+ 1 13055
+ 127 12720
+ 5 13057
= 13058 8
+ 127 25
= 13060 12631
spec 7750 5 7751
spec 13061 364 13062
refl 13056
law 13064
subst 13059 13055 12990 13063 13065
spec 3926 1914 7758
subst 13054 13056 12991 13066 13067
+ 364 13
+ 112 13069
+ 512 914
+ 127 13071
= 13072 128
= 13071 1
+ 1 475
+ 5 3787
= 13076 8
refl 13075
law 13078
subst 13077 475 1914 12826 13079
spec 4233 5 13020
subst 13074 13075 13050 13080 13081
refl 13070
law 13083
subst 13073 13069 13050 13082 13084
+ 2033 1
+ 127 4231
= 13086 13087
+ 475 1
= 13089 7747
all 13090
spec 23 112 1158
spec 13091 364 13092
spec 13088 13 13093
subst 13049 13070 13051 13085 13094
subst 13049 13051 12991 13068 13095
+ 3878 8
+ 2033 18
= 13098 13086
refl 13097
law 13100
subst 13099 8 13 7558 13101
+ 1 18
= 12985 13103
refl 12982
law 13105
subst 13104 812 3878 13011 13106
subst 12989 13097 13047 13102 13107
subst 12989 13047 12991 13096 13108
subst 12989 12991 12992 13046 13109
subst 12988 113 17 12710 13110
subst 12986 475 127 12700 13111
mp 12983 12984 13112
intro 13113
mp 12981 1158 13114
intro 13115
gen 13116
mp 116 1158 13117
intro 13118
dne 13119
mp 12976 1158 13120
intro 13121
gen 13122
mp 131 1158 13123
intro 13124
dne 13125
intro 13126
intro 13127
gen 13128
gen 13129
gen 13130
gen 13131
mp 145 12971 13132
intro 13133
= 3924 17
spec 12041 8 1158
+ 364 18
= 13137 1
= 13137 13
= 1 3789
subst 13140 3941 112 1158 4822
refl 112
law 13142
subst 9121 112 3941 13141 13143
+ 1 2234
+ 3789 5
= 1 13146
= 13146 1
+ 3839 5
= 13149 1
+ 5 3406
spec 32 127 7616
+ 17 475
= 13153 25
spec 3479 1 3480
refl 3925
law 13156
subst 13154 128 3406 13155 13157
+ 3839 1
+ 17 3477
= 13159 13160
spec 7263 127 7264
spec 13161 1 13162
subst 13150 3925 13151 13158 13163
subst 13150 13151 13145 13152 13164
= 13146 13
spec 3479 5 3480
refl 3942
law 13168
subst 13166 3941 2234 13167 13169
subst 13148 12652 13145 13165 13170
subst 13147 3942 13145 13171 13169
+ 127 13
+ 364 914
= 13174 1
+ 5 3789
= 13176 8
refl 13039
law 13178
subst 13177 3941 2234 13167 13179
spec 4234 1 4235
spec 7749 5 13181
subst 13175 13039 13145 13180 13182
= 13137 3477
refl 3924
law 13185
subst 13184 8 13 7558 13186
subst 13138 13173 13145 13183 13187
subst 13138 13145 3942 13172 13188
subst 13139 3941 112 13144 13189
subst 13138 113 17 12710 13190
mp 13135 13136 13191
intro 13192
mp 12043 1158 13193
intro 13194
gen 13195
mp 116 1158 13196
intro 13197
dne 13198
mp 6807 1158 13199
intro 13200
gen 13201
mp 116 1158 13202
intro 13203
dne 13204
intro 13205
intro 13206
gen 13207
gen 13208
gen 13209
mp 126 13134 13210
intro 13211
= 9885 1
spec 106 0 1158
= 9887 1
subst 13215 5 1 1158 9891
mp 13213 13214 13216
intro 13217
intro 13218
gen 13219
gen 13220
mp 111 13212 13221
intro 13222
= 9912 193
spec 100 51 1158
= 1 6
subst 13226 193 216 9931 12444
subst 9916 216 193 13227 9914
mp 13224 13225 13228
intro 13229
gen 13230
mp 103 13223 13231
intro 13232
spec 95 1 1158
spec 3 1 1158
mp 3 13234 13235
intro 13236
gen 13237
mp 98 13233 13238
intro 13239
= 9917 1
spec 90 0 1158
mp 13241 13242 9921
intro 13243
gen 13244
mp 93 13240 13245
intro 13246
* 69 193
* 5 193
* 17 13249
= 13248 13250
imp 84 13251
all 13252
* 59 0
* 1 0
* 5 13255
= 13254 13256
ind 84
* 69 0
= 13259 1
= 4612 70
= 1 4620
mul0 1
law 13263
refl 13255
law 13265
subst 13262 13255 0 13264 13266
refl 4620
law 13268
subst 13261 0 13255 13267 13269
= 1 4612
mul0 5
law 13272
subst 13271 4620 0 13273 13269
subst 11444 4620 13256 13270 13274
mul0 59
law 13276
subst 13260 0 13256 13275 13277
mp 13257 13258 13278
* 348 6
= 13280 1
+ 82 69
* 348 5
+ 13283 348
= 13284 1
+ 83 69
+ 10603 348
= 13287 1
+ 59 5
* 17 13289
+ 69 17
* 112 13291
= 13292 238
* 17 6
= 1 13294
mulS 5 1
law 13296
refl 13249
law 13298
subst 13295 13249 13289 13297 13299
refl 13290
law 13301
subst 13293 13289 13249 13300 13302
= 1 13292
+ 69 1
* 112 13305
+ 10603 238
= 13306 13307
spec 3398 59 3399
spec 13308 5 13309
subst 13304 13290 13286 13310 13302
subst 13288 13290 13250 13303 13311
= 13284 9669
refl 13282
law 13314
subst 13313 82 83 1158 13315
subst 13285 13286 13250 13312 13316
mulS 69 1
law 13318
subst 13281 13282 13250 13317 13319
intro 13320
gen 13321
mp 13253 13279 13322
gen 13323
gen 13324
mp 87 13247 13325
intro 13326
* 762 5
= 13328 1
* 1 18
* 5 762
= 13331 1
+ 2826 64
+ 2741 1076
= 13334 1
+ 70 64
+ 148 1076
+ 148 1
= 13337 13338
spec 66 1 1158
spec 65 5 13340
refl 13336
law 13342
subst 13339 64 59 13341 13343
+ 1 1076
= 13334 13345
spec 65 17 13340
refl 13333
law 13348
subst 13346 2826 70 13347 13349
subst 13335 13336 77 13344 13350
* 5 113
+ 2741 59
= 13352 13353
spec 73 17 7403
spec 13354 5 13355
subst 13332 13333 77 13351 13356
* 762 1
* 1 762
= 13358 13359
spec 66 18 1158
spec 13360 1 13361
subst 13329 13330 77 13357 13362
gen 13363
gen 13364
gen 13365
mp 81 13327 13366
intro 13367
* 17 12468
* 17 193
+ 69 13370
= 13369 13371
imp 72 13372
all 13373
* 5 9917
+ 59 4620
= 13375 13376
ind 72
* 17 9885
= 13379 1
= 69 1
+ 59 0
+ 69 0
= 13383 13305
refl 13382
law 13385
subst 13384 0 4620 13274 13386
= 1 13383
add0 59
law 13389
subst 13388 13382 59 13390 13386
subst 13381 13382 13376 13387 13391
= 13379 70
refl 13375
law 13394
subst 13393 9917 1 9921 13395
subst 13380 59 13376 13392 13396
mp 13377 13378 13397
* 112 12482
= 13399 1
* 17 9
s 18
* 112 13402
= 13403 1
+ 68 17
* 112 18
+ 13406 112
= 13407 1
+ 71 17
+ 348 148
+ 13410 112
= 13411 1
+ 70 17
+ 69 13413
+ 148 112
+ 348 13415
+ 348 1
= 13416 13417
* 112 6
= 1 13419
mulS 17 1
law 13421
refl 13370
law 13423
subst 13420 13370 13413 13422 13424
refl 13414
law 13426
subst 13418 13413 13370 13425 13427
+ 13410 1
+ 348 13338
= 13429 13430
+ 3013 5
+ 13432 1
+ 3013 8
= 13433 13434
all 13435
spec 23 69 1158
spec 13436 70 13437
spec 13431 17 13438
subst 13412 13414 13371 13428 13439
= 13407 4070
refl 13405
law 13442
subst 13441 68 71 1158 13443
subst 13408 13409 13371 13440 13444
mulS 17 8
law 13446
subst 13404 13405 13371 13445 13447
= 13399 238
addS 5 1
law 13450
refl 13369
law 13452
subst 13449 12468 9 13451 13453
subst 13400 13401 13371 13448 13454
intro 13455
gen 13456
mp 13374 13398 13457
gen 13458
gen 13459
mp 75 13368 13460
intro 13461
= 13249 11470
imp 65 13463
all 13464
= 13255 48
ind 65
= 4620 1
* 0 5
= 1 13469
spec 49 1 1158
refl 48
law 13472
subst 13470 48 0 13471 13473
subst 13468 0 48 13474 13264
mp 13466 13467 13475
= 13294 1
= 13291 1
+ 64 5
* 6 17
= 1 13480
spec 62 1 1158
spec 61 5 13482
refl 11470
law 13484
subst 13481 11470 13479 13483 13485
= 13291 42
refl 13289
law 13488
subst 13487 59 64 1158 13489
subst 13478 13479 11470 13486 13490
subst 13477 13289 11470 13491 13297
intro 13492
gen 13493
mp 13465 13476 13494
gen 13495
mp 67 13462 13496
intro 13497
* 6 193
+ 13249 193
= 13499 13500
imp 61 13501
all 13502
+ 13255 0
= 11593 13504
ind 61
= 11597 1
+ 4620 0
= 1 13508
add0 13255
law 13510
refl 13504
law 13512
subst 13509 13504 13255 13511 13513
subst 11444 13255 13504 13514 13267
subst 13507 0 13504 13515 11601
mp 13505 13506 13516
* 168 6
= 13518 1
+ 10141 168
= 13520 1
+ 60 6
+ 69 5
+ 13523 168
= 13524 1
+ 60 5
s 13526
+ 13523 17
s 13528
= 13529 1
+ 13289 1
s 13531
+ 13291 5
s 13533
= 13534 1
+ 13289 193
+ 13291 6
= 13537 12470
refl 13536
law 13539
subst 13538 13289 13249 13300 13540
= 1 13537
addS 13289 1
law 13543
subst 13542 13536 13532 13544 13540
subst 13535 13536 13500 13541 13545
= 13529 193
+ 13523 1
+ 13305 5
= 13548 13549
+ 445 1
+ 13417 5
= 13551 13552
all 13553
spec 29 59 1158
spec 13554 1 13555
spec 13550 5 13556
refl 13527
law 13558
subst 13547 13526 13531 13557 13559
subst 13530 13532 13500 13546 13560
addS 60 5
law 13562
subst 13525 13527 13500 13561 13563
= 13520 12474
subst 13565 58 60 1158 11724
subst 13521 13522 13500 13564 13566
mulS 6 1
law 13568
subst 13519 11722 13500 13567 13569
intro 13570
gen 13571
mp 13503 13517 13572
gen 13573
mp 63 13498 13574
intro 13575
* 51 193
= 13577 193
imp 56 13578
all 13579
* 51 0
= 13581 0
ind 56
mul0 51
law 13584
mp 13582 13583 13585
* 51 6
= 13587 1
+ 55 51
+ 7800 51
= 13590 1
+ 55 0
s 13592
+ 7800 0
s 13594
= 13595 1
s 55
s 7800
= 13598 193
refl 13597
law 13600
subst 13599 55 1 1158 13601
= 13595 193
add0 55
law 13604
refl 13593
law 13606
subst 13603 13592 55 13605 13607
subst 13596 13597 193 13602 13608
addS 55 0
law 13610
subst 13591 13593 193 13609 13611
mulS 51 1
law 13613
subst 13588 13589 193 13612 13614
intro 13615
gen 13616
mp 13580 13586 13617
mp 57 13576 13618
intro 13619
= 7349 1
+ 13255 1
+ 4620 5
= 13623 1
= 13623 13
refl 13622
law 13626
subst 13625 13255 0 13264 13627
subst 13624 2 1 13235 13628
mulS 1 0
law 13630
subst 13621 13622 1 13629 13631
gen 13632
mp 54 13620 13633
intro 13634
* 0 193
= 13636 0
imp 49 13637
all 13638
* 0 0
= 13640 0
ind 49
mul0 0
law 13643
mp 13641 13642 13644
* 0 6
= 13646 1
+ 48 0
+ 13469 0
= 13649 1
add0 48
law 13651
subst 13650 48 0 1158 13652
mulS 0 1
law 13654
subst 13647 13648 0 13653 13655
intro 13656
gen 13657
mp 13639 13645 13658
mp 50 13635 13659
intro 13660
= 113 25
imp 13662 6094
= 128 8
= 127 5
imp 13664 13665
all 13666
spec 40 17 1158
spec 13667 5 13668
spec 13663 1 13669
= 135 1
= 1687 1
spec 14 5 9913
subst 13672 13 8 13673 1158
subst 13671 42 8 13674 4278
mp 36 13670 13675
intro 13676
gen 13677
gen 13678
gen 13679
mp 47 13661 13680
intro 13681
+ 17 193
= 13683 12468
imp 13684 37
imp 38 13685
all 13686
= 9885 9917
imp 13688 104
ind 38
subst 13215 9917 1 9921 1158
subst 1290 9885 1 13691 12487
intro 13692
mp 13689 13690 13693
= 12525 9
inj 25 8
law 13696
+ 112 6
= 13698 1
subst 13699 12468 9 13451 1158
= 1 13698
addS 17 1
law 13702
refl 13683
law 13704
subst 13701 13683 12525 13703 13705
subst 12528 13683 9 13700 13706
mp 13695 13697 13707
mp 36 1158 13708
intro 13709
intro 13710
gen 13711
mp 13687 13694 13712
gen 13713
gen 13714
mp 41 13682 13715
intro 13716
+ 112 18
= 13718 1
+ 762 5
= 13720 1
+ 914 1
+ 778 1
= 13723 8016
spec 7263 17 7264
spec 13724 1 13725
= 13720 13
spec 4276 5 4277
refl 19
law 13729
subst 13727 18 914 13728 13730
subst 13721 13722 31 13726 13731
= 1 13720
+ 762 1
= 13734 8015
spec 3944 5 3945
spec 13735 1 13736
subst 13733 19 20 13737 13730
subst 13719 19 31 13732 13738
gen 13739
gen 13740
gen 13741
mp 35 13717 13742
intro 13743
+ 17 13
+ 135 17
= 1 13746
spec 3944 1 3945
spec 7262 5 13748
refl 26
law 13750
subst 13747 26 13745 13749 13751
= 13718 113
refl 20
law 13754
subst 13753 8 13 7558 13755
subst 13719 13745 26 13752 13756
subst 13721 20 26 13757 13737
gen 13758
gen 13759
gen 13760
mp 30 13744 13761
intro 13762
+ 18 193
+ 17 12468
= 13764 13765
imp 21 13766
all 13767
+ 8 0
+ 5 9917
= 13769 13770
ind 21
+ 18 0
= 13773 1
= 18 25
= 1 9885
refl 9917
law 13777
subst 13776 9917 1 9921 13778
refl 8
law 13780
subst 13775 1 9917 13779 13781
add0 8
law 13783
subst 13774 8 13770 13782 13784
mp 13771 13772 13785
+ 762 6
= 13787 1
s 19
s 13720
= 13790 1
s 20
s 13718
= 13793 1
+ 17 9
+ 112 13402
= 13796 113
= 1 12482
subst 13798 12468 9 13451 12498
refl 13795
law 13800
subst 13797 9 12468 13799 13801
= 1 13796
addS 17 8
law 13804
subst 13803 13795 13792 13805 13801
subst 13794 13795 13765 13802 13806
= 13790 193
refl 13789
law 13809
subst 13808 19 20 1158 13810
subst 13791 13792 13765 13807 13811
addS 18 1
law 13813
subst 13788 13789 13765 13812 13814
intro 13815
gen 13816
mp 13768 13786 13817
gen 13818
gen 13819
mp 24 13763 13820
intro 13821
= 12468 9855
imp 14 13823
all 13824
= 9917 2
ind 14
+ 0 5
= 1 13828
refl 2
law 13830
subst 13829 2 1 13235 13831
subst 13213 1 2 13832 9921
mp 13826 13827 13833
= 13402 1
s 13
= 1 9858
spec 11 1 1158
spec 10 5 13838
subst 13837 9855 13836 13839 9933
= 13402 193
refl 9
law 13842
subst 13841 8 13 1158 13843
subst 13835 13836 9855 13840 13844
subst 12483 9 9855 13845 13451
intro 13846
gen 13847
mp 13825 13834 13848
gen 13849
mp 16 13822 13850
intro 13851
+ 6 193
s 12468
= 13853 13854
imp 10 13855
all 13856
+ 193 0
= 13858 9918
ind 10
+ 6 0
= 13861 1
subst 12419 1 9917 13779 12444
add0 193
law 13864
subst 13862 193 9918 13863 13865
mp 13859 13860 13866
+ 168 6
= 13868 1
s 7
s 9861
= 13871 1
s 9
s 13402
= 13874 193
refl 13873
law 13876
subst 13875 9 12468 13799 13877
= 13871 193
refl 13870
law 13880
subst 13879 7 9 1158 13881
subst 13872 13873 13854 13878 13882
addS 6 1
law 13884
subst 13869 13870 13854 13883 13885
intro 13886
gen 13887
mp 13857 13867 13888
gen 13889
mp 12 13852 13890
intro 13891
+ 0 193
= 13893 193
imp 3 13894
all 13895
+ 0 0
= 13897 0
ind 3
add0 0
law 13900
mp 13898 13899 13901
+ 0 6
= 13903 1
s 2
s 13828
= 13906 193
refl 13905
law 13908
subst 13907 2 1 1158 13909
addS 0 1
law 13911
subst 13904 13905 193 13910 13912
intro 13913
gen 13914
mp 13896 13902 13915
mp 4 13892 13916"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 + n11))) → False)) → False) → False)) → False))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + (n12 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + (n9 * n13)) = (n12 + (n9 * n14))) → False)) → False) → False)) → False))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + (n9 * n13)) = (n12 + (n9 * n14))) → False)) → False) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 * n11))) → False)) → False) → False)) → False))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + (n12 * n11))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + (n9 * n13)) = (n12 + (n9 * n14))) → False)) → False) → False)) → False))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + (n9 * n13)) = (n12 + (n9 * n14))) → False)) → False) → False)) → False)))))))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 + n11))))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + (n12 + n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((n11 + (n9 * n13)) = (n12 + (n9 * n14))))))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((n11 + (n9 * n13)) = (n12 + (n9 * n14)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 * n11))))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + (n12 * n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((n11 + (n9 * n13)) = (n12 + (n9 * n14))))))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((n11 + (n9 * n13)) = (n12 + (n9 * n14)))))))))))))))))))))))))))) :=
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
