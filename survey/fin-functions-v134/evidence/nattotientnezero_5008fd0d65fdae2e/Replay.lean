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
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 8
all 132
imp 133 8
all 134
= 3 12
imp 136 8
all 137
imp 138 8
= 3 4
imp 140 8
all 141
imp 142 8
imp 131 143
imp 139 144
all 145
all 146
imp 147 8
imp 135 148
imp 149 8"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n6
= 59 266
imp 267 89
all 268
imp 269 89
= 59 127
imp 271 89
all 272
imp 273 89
= 1 51
imp 274 275
imp 270 276
all 277
s 6
+ 279 1
s 183
* 281 127
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 6
= 142 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 278 296
imp 278 89
= 7 283
imp 299 89
all 300
imp 301 89
+ 288 5
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 302 308
imp 309 89
imp 298 310
imp 311 89
imp 297 312
imp 313 89
imp 265 314
imp 250 315
all 316
all 317
imp 246 89
imp 318 319
imp 320 89
imp 321 89
imp 246 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
= 231 6
imp 332 89
all 333
imp 334 89
all 335
= 231 17
imp 337 89
all 338
imp 339 89
= 231 5
imp 341 89
all 342
imp 343 89
= 231 69
imp 345 89
all 346
imp 347 89
imp 344 348
imp 340 349
all 350
all 351
* 127 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
all 364
imp 188 123
all 366
all 367
= 25 69
imp 369 89
all 370
imp 371 89
imp 344 372
all 373
all 374
= 8 127
imp 376 89
all 377
imp 378 89
= 59 17
imp 380 89
all 381
imp 382 89
imp 379 383
imp 344 384
all 385
imp 136 89
imp 386 387
imp 388 89
imp 389 89
imp 344 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
s 127
= 7 398
imp 399 89
all 400
imp 401 89
* 398 1
+ 403 5
= 404 17
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
all 415
* 252 1
+ 417 5
= 418 142
imp 419 89
all 420
imp 421 89
imp 422 89
imp 256 423
imp 424 89
imp 425 265
all 426
all 427
all 428
all 429
imp 265 89
all 431
imp 432 89
all 433
all 434
all 435
imp 344 212
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 344 445
all 446
* 127 17
* 448 59
* 163 70
= 449 450
all 451
all 452
all 453
all 454
= 231 142
imp 456 89
all 457
imp 458 89
= 8 142
imp 460 89
all 461
imp 462 89
v n5
= 59 464
imp 465 89
all 466
imp 467 89
imp 463 468
imp 344 469
all 470
= 25 127
imp 472 89
all 473
imp 474 89
= 7 17
imp 476 89
all 477
imp 478 89
* 183 464
s 480
* 481 5
* 398 464
s 483
* 484 1
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 479 493
imp 475 494
imp 471 495
imp 459 496
all 497
all 498
all 499
all 500
s 70
* 5 502
+ 503 1
* 17 504
s 505
s 69
* 507 502
= 506 508
all 509
all 510
all 511
imp 219 274
imp 344 513
all 514
= 7 127
imp 516 89
all 517
imp 518 89
* 6 142
s 520
* 521 1
* 398 142
s 523
* 524 17
s 525
= 522 526
imp 527 89
all 528
imp 529 89
imp 519 530
all 531
imp 532 89
all 533
imp 534 89
imp 515 535
imp 340 536
all 537
all 538
s 403
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 398
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
= 184 524
imp 553 89
all 554
imp 555 89
* 1 524
+ 557 17
= 464 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
* 524 1
= 566 5
imp 567 89
all 568
imp 569 89
+ 464 5
= 571 558
imp 572 89
all 573
imp 574 89
imp 575 89
imp 556 576
imp 577 89
imp 570 578
imp 565 579
all 580
all 581
all 582
all 583
all 584
= 231 127
imp 586 89
all 587
imp 588 89
= 59 142
imp 590 89
all 591
imp 592 89
imp 379 593
imp 344 594
all 595
= 5 558
imp 597 89
all 598
imp 599 89
imp 600 89
imp 556 601
imp 602 89
= 184 464
imp 604 89
all 605
imp 606 89
* 183 266
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n7
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
= 127 616
imp 624 89
all 625
imp 626 89
imp 627 89
imp 613 628
imp 629 89
imp 623 630
imp 607 631
all 632
all 633
imp 634 89
imp 603 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 379 640
imp 596 641
imp 589 642
all 643
all 644
all 645
all 646
imp 265 463
all 648
all 649
all 650
all 651
imp 215 479
all 653
all 654
s 142
+ 656 1
s 464
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 127
= 664 464
* 656 1
+ 666 17
= 667 464
imp 668 219
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
= 184 398
imp 678 89
all 679
imp 680 89
+ 403 17
= 682 142
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
= 404 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 402 694
imp 695 89
imp 696 119
imp 689 697
all 698
all 699
all 700
all 701
imp 265 425
all 703
all 704
all 705
all 706
= 7 524
imp 708 89
all 709
imp 710 89
+ 557 5
= 464 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
imp 719 119
imp 565 720
all 721
all 722
all 723
all 724
all 725
= 143 5
imp 727 89
all 728
imp 729 89
* 183 142
s 731
= 7 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 5
= 127 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 623 745
imp 607 746
all 747
all 748
imp 749 89
all 750
imp 751 89
imp 730 752
imp 386 753
imp 344 754
all 755
all 756
all 757
all 758
+ 398 1
s 663
= 760 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 127
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
= 184 266
imp 775 89
all 776
imp 777 89
* 183 614
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n8
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 265
imp 778 795
all 796
all 797
imp 798 89
imp 774 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
all 807
all 808
all 809
all 810
* 183 785
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n9
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 623
imp 607 828
all 829
all 830
= 184 127
imp 832 89
all 833
imp 834 89
= 464 738
imp 836 89
all 837
imp 838 89
imp 839 89
imp 736 840
imp 841 89
imp 842 623
imp 835 843
imp 831 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
= 59 785
imp 853 89
all 854
imp 855 89
imp 856 276
all 857
imp 858 296
imp 858 89
imp 860 310
imp 861 89
imp 859 862
imp 863 89
imp 265 864
imp 778 865
all 866
all 867
imp 774 89
imp 868 869
imp 870 89
imp 871 89
imp 246 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 593 276
all 881
imp 882 89
s 266
= 184 884
imp 885 89
all 886
imp 887 89
imp 888 865
all 889
all 890
s 656
* 892 5
s 893
= 760 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 127
= 17 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 907 89
imp 891 908
imp 909 89
imp 910 89
imp 246 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 883 919
imp 880 920
all 921
all 922
all 923
s 398
+ 925 1
= 926 894
imp 927 89
all 928
imp 929 89
+ 899 398
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 938 89
imp 891 939
imp 940 89
imp 941 89
imp 246 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 882 950
imp 880 951
all 952
all 953
all 954
imp 880 89
all 956
imp 957 89
all 958
all 959
= 59 614
imp 961 89
all 962
imp 963 89
imp 964 276
all 965
imp 966 296
imp 966 89
imp 968 310
imp 969 89
imp 967 970
imp 971 89
imp 265 972
imp 250 973
all 974
all 975
= 760 233
imp 977 89
all 978
imp 979 89
+ 238 127
= 17 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 980 986
imp 987 89
imp 988 89
imp 976 989
imp 990 89
imp 991 89
imp 246 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 206
all 1001
all 1002
= 184 614
imp 1004 89
all 1005
imp 1006 89
= 59 818
imp 1008 89
all 1009
imp 1010 89
imp 1011 276
all 1012
imp 1013 296
imp 1013 89
imp 1015 310
imp 1016 89
imp 1014 1017
imp 1018 89
imp 265 1019
imp 1007 1020
all 1021
all 1022
* 658 5
s 1024
= 760 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1038 89
imp 1023 1039
imp 1040 89
imp 1041 89
imp 246 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 593 275
imp 468 1051
all 1052
imp 1053 209
imp 1053 89
imp 1055 119
imp 1056 89
imp 1054 1057
imp 1058 89
imp 1059 89
imp 1050 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 919 1065
all 1066
all 1067
all 1068
= 657 1025
imp 1070 89
all 1071
imp 1072 89
+ 1030 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1023 1082
imp 1083 89
imp 1084 89
imp 246 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1050 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
s 614
= 184 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 1020
all 1105
all 1106
s 658
* 1108 5
s 1109
= 760 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 246 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 1 6
imp 1053 1136
= 1 5
imp 1055 1138
imp 1139 89
imp 1137 1140
imp 1141 89
imp 1135 1142
imp 1093 1143
all 1144
all 1145
all 1146
all 1147
+ 785 266
= 184 1149
imp 1150 89
all 1151
imp 1152 89
v n10
= 59 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 276
all 1159
imp 1160 296
imp 1160 89
imp 1162 310
imp 1163 89
imp 1161 1164
imp 1165 89
imp 265 1166
imp 1153 1167
all 1168
all 1169
+ 266 142
s 1171
* 1172 5
s 1173
= 760 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 127
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 246 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
+ 127 17
= 8 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 136 1205
imp 1206 89
imp 1199 1207
all 1208
all 1209
imp 880 1210
all 1211
all 1212
all 1213
= 184 785
imp 1215 89
all 1216
imp 1217 89
imp 1218 1167
all 1219
all 1220
* 884 5
s 1222
= 657 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 142
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1221 1237
imp 1238 89
imp 1239 89
imp 246 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1007 1167
all 1249
all 1250
imp 1251 1039
imp 1252 89
imp 1253 89
imp 246 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 123
imp 1248 1263
imp 147 1264
all 1265
all 1266
all 1267
all 1268
all 1269
= 70 5
imp 1271 89
all 1272
imp 1273 89
imp 207 123
imp 1274 1275
all 1276
all 1277
= 48 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 206
all 1283
imp 383 119
imp 1274 1285
all 1286
all 1287
= 59 51
imp 1289 89
all 1290
imp 1291 89
imp 1292 275
all 1293
imp 383 1293
all 1295
imp 89 89
imp 1296 1297
imp 1297 1296
imp 1299 89
imp 1298 1300
imp 1301 89
all 1302
imp 383 275
imp 1292 1304
all 1305
imp 1306 1297
imp 1297 1306
imp 1308 89
imp 1307 1309
imp 1310 89
all 1311
= 184 51
imp 1313 89
all 1314
imp 1315 89
imp 1292 276
all 1317
imp 1318 296
imp 1318 89
imp 1320 310
imp 1321 89
imp 1319 1322
imp 1323 89
imp 265 1324
imp 1316 1325
all 1326
all 1327
s 51
* 1329 5
s 1330
= 760 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 246 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 275
all 1357
imp 778 973
all 1359
all 1360
imp 1361 869
imp 1362 89
imp 1363 89
imp 246 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 344
imp 340 1373
all 1374
all 1375
imp 1372 89
all 1377
imp 1378 89
all 1379
hyp
spec 959 1 1381
spec 958 1 1382
gen 1383
mp 1380 1381 1384
= 5 51
imp 1386 89
+ 1329 1
= 1388 17
imp 1389 89
all 1390
imp 1391 89
= 184 1329
imp 1393 89
all 1394
imp 1395 89
imp 1396 973
all 1397
all 1398
s 1329
* 1400 5
s 1401
= 1388 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 51
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
imp 1415 89
imp 1399 1416
imp 1417 89
imp 1418 89
imp 246 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
= 1388 127
imp 1428 89
all 1429
imp 1430 89
imp 1396 865
all 1432
all 1433
imp 1434 1416
imp 1435 89
imp 1436 89
imp 246 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1007 865
all 1446
all 1447
imp 1448 1039
imp 1449 89
imp 1450 89
imp 246 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 344
imp 1445 1460
imp 1431 1461
= 1388 142
imp 1463 89
all 1464
imp 1465 89
imp 1396 1020
all 1467
all 1468
= 657 1402
imp 1470 89
all 1471
imp 1472 89
+ 1407 142
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 1481 89
imp 1469 1482
imp 1483 89
imp 1484 89
imp 246 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1218 1020
all 1494
all 1495
= 760 1223
imp 1497 89
all 1498
imp 1499 89
+ 1228 127
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1496 1509
imp 1510 89
imp 1511 89
imp 246 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 123
imp 1493 1521
imp 1466 1522
all 1523
imp 1396 1167
all 1525
all 1526
imp 1527 1482
imp 1528 89
imp 1529 89
imp 246 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 1263
imp 1431 1539
all 1540
all 1541
v n11
= 59 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 276
all 1548
imp 1549 296
imp 1549 89
imp 1551 310
imp 1552 89
imp 1550 1553
imp 1554 89
imp 265 1555
imp 1218 1556
all 1557
all 1558
imp 1559 1237
imp 1560 89
imp 1561 89
imp 246 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1007 1556
all 1571
all 1572
imp 1573 1039
imp 1574 89
imp 1575 89
imp 246 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 123
imp 1570 1585
imp 147 1586
all 1587
all 1588
all 1589
spec 1269 5 1381
spec 1590 1329 1591
spec 1542 5 1592
spec 1524 51 1593
spec 1462 1 1594
mp 1392 1595 1381
imp 274 1293
all 1597
imp 1316 973
all 1599
all 1600
= 231 1331
imp 1602 89
all 1603
imp 1604 89
+ 1336 0
= 17 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1612 89
imp 1613 89
imp 1601 1614
imp 1615 89
imp 1616 89
imp 246 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1316 865
all 1626
all 1627
imp 1628 1345
imp 1629 89
imp 1630 89
imp 246 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 593 1293
all 1640
= 926 1402
imp 1642 89
all 1643
imp 1644 89
+ 1407 398
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1434 1654
imp 1655 89
imp 1656 89
imp 246 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1641 1665
imp 1639 1666
imp 778 1020
all 1668
all 1669
imp 1670 869
imp 1671 89
imp 1672 89
imp 246 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 468 276
all 1682
imp 888 1020
all 1684
all 1685
imp 1686 939
imp 1687 89
imp 1688 89
imp 246 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1683 1697
imp 1681 1698
all 1699
spec 954 5 1381
spec 1700 51 1701
spec 1667 0 1702
imp 102 275
imp 274 1704
all 1705
imp 1706 89
imp 976 319
imp 1708 89
imp 1709 89
imp 246 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 250 865
all 1719
all 1720
imp 1721 989
imp 1722 89
imp 1723 89
imp 246 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 593 1704
all 1733
imp 1734 89
imp 1735 1639
imp 1732 1736
imp 1683 89
imp 1686 908
imp 1739 89
imp 1740 89
imp 246 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1738 1749
imp 1681 1750
all 1751
spec 923 5 1381
spec 1752 0 1753
spec 1737 0 1754
spec 330 5 1381
mp 1718 1755 1756
= 51 5
= 1388 5
imp 1759 89
all 1760
imp 1761 89
= 51 1
imp 1763 89
imp 1762 1764
spec 204 51 1381
spec 1765 5 1766
mp 1392 1767 1381
= 1 17
refl 5
law 1770
subst 1769 5 51 1381 1771
mp 1758 1768 1772
intro 1773
= 70 0
imp 1775 89
all 1776
imp 1777 89
= 70 17
imp 1779 89
all 1780
imp 1781 89
spec 1705 5 1381
spec 92 5 1381
mp 1782 1783 1784
spec 102 5 1381
mp 1778 1785 1786
mp 1386 1774 1787
intro 1788
mp 1707 1757 1789
mp 1625 1703 1790
imp 1598 1297
imp 1297 1598
imp 1793 89
imp 1792 1794
spec 1302 5 1381
mp 1793 1381 1381
intro 1797
intro 1798
mp 1795 1796 1799
intro 1800
dne 1801
intro 1381
mp 1297 1802 1803
mp 1598 1791 1804
mp 1427 1596 1805
mp 1372 1806 1381
intro 1807
imp 1758 89
imp 1764 1762
imp 344 1810
spec 225 51 1381
spec 1811 5 1812
mp 340 1813 1381
refl 51
law 1815
subst 275 51 5 1381 1816
mp 1386 1381 1817
intro 1818
mp 1809 1814 1819
mp 1392 1808 1820
mp 344 1381 1821
intro 1822
imp 1763 344
spec 125 51 1381
spec 1824 1 1825
spec 1357 1 1381
imp 607 315
all 1828
all 1829
* 398 5
s 1831
= 657 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 142
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
imp 1845 89
imp 1830 1846
imp 1847 89
imp 1848 89
imp 246 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
subst 1857 5 51 1381 1381
mp 1356 1827 1858
refl 1
law 1860
subst 1138 1 51 1859 1861
mp 1763 1826 1862
mp 344 1381 1863
intro 1864
mp 1387 1823 1865
intro 1866
dne 1867
intro 1868
intro 1869
gen 1870
gen 1871
mp 1376 1385 1872
intro 1873
intro 1874
= 1388 1331
imp 1876 89
all 1877
imp 1878 89
+ 1336 51
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1328 1888
imp 1889 89
imp 1890 89
imp 246 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
= 657 1331
imp 1900 89
all 1901
imp 1902 89
+ 1336 142
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1911 89
imp 1328 1912
imp 1913 89
imp 1914 89
imp 246 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1356 119
imp 1923 1924
all 1925
imp 1007 1325
all 1927
all 1928
imp 1929 1082
imp 1930 89
imp 1931 89
imp 246 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1929 1039
imp 1941 89
imp 1942 89
imp 246 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 119
imp 1940 1952
all 1953
all 1954
spec 1098 51 1381
spec 1955 51 1956
spec 1926 1 1957
spec 1925 51 1958
mp 1356 1959 1381
imp 1292 1704
all 1961
imp 250 1325
all 1963
all 1964
imp 1965 319
imp 1966 89
imp 1967 89
imp 246 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1965 989
imp 1977 89
imp 1978 89
imp 246 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
= 926 1331
imp 1988 89
all 1989
imp 1990 89
+ 1336 398
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1328 2000
imp 2001 89
imp 2002 89
imp 246 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 1962 2011
imp 1987 2012
imp 778 1325
all 2014
all 2015
imp 2016 869
imp 2017 89
imp 2018 89
imp 246 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 888 1325
all 2028
all 2029
imp 2030 939
imp 2031 89
imp 2032 89
imp 246 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1318 2041
imp 2027 2042
all 2043
spec 954 51 1381
spec 2044 0 2045
spec 2013 0 2046
spec 330 51 1381
mp 1976 2047 2048
imp 1962 1297
imp 1297 1962
imp 2051 89
imp 2050 2052
spec 1311 0 1381
mp 2051 1381 1381
intro 2055
intro 2056
mp 2053 2054 2057
intro 2058
dne 2059
mp 1297 2060 1803
mp 1962 2049 2061
mp 1899 1960 2062
intro 2063
gen 2064
mp 1358 1875 2065
intro 2066
intro 1803
mp 1307 1381 2068
spec 1293 1 1381
mp 1292 2070 1381
intro 2071
intro 2072
gen 2073
intro 2074
mp 1308 2069 2075
intro 2076
gen 2077
mp 1312 2067 2078
intro 2079
mp 1298 1381 2068
mp 1299 2081 2075
intro 2082
gen 2083
mp 1303 2080 2084
intro 2085
spec 1287 1 1381
spec 1286 51 2087
mp 1292 2088 1381
spec 97 1 1381
mp 97 2089 2090
intro 2091
gen 2092
mp 1294 2086 2093
intro 2094
= 5 0
imp 2096 89
= 17 1
imp 379 2098
imp 136 2099
spec 229 5 1381
spec 2100 1 2101
= 353 5
imp 2103 89
all 2104
imp 2105 89
imp 207 136
imp 2106 2107
spec 1277 5 1381
spec 2108 1 2109
mp 1274 2110 1381
mp 207 2111 1381
mp 123 2102 2112
spec 1277 1 1381
spec 1276 5 2114
mp 383 2115 1381
mp 2097 2116 1381
mp 219 2113 2117
mp 119 1381 2118
intro 2119
subst 1769 5 0 1381 1771
subst 119 0 5 2121 1381
intro 2122
= 48 17
imp 2124 89
all 2125
imp 2126 89
spec 1283 5 1381
subst 274 1 0 1381 1381
mp 2127 2128 2129
mp 2096 2123 2130
subst 1138 1 5 2131 1861
mp 119 1381 2132
intro 2133
mp 207 2120 2134
intro 2135
dne 2136
mp 119 1381 2137
intro 2138
subst 1138 1 0 1381 1861
subst 2098 0 1 2140 1381
intro 2141
spec 1283 1 1381
subst 383 5 0 1381 1381
mp 1282 2143 2144
mp 206 2142 2145
mp 119 1381 2146
intro 2147
mp 2097 2139 2148
intro 2149
dne 2150
intro 2151
intro 2152
gen 2153
gen 2154
mp 1288 2095 2155
intro 2156
spec 49 1 1381
* 0 5
= 1 2159
refl 48
law 2161
subst 2160 48 5 1381 2162
subst 2098 48 0 2158 2163
mp 2096 1381 2164
intro 2165
gen 2166
mp 1281 1381 2167
intro 2168
dne 2169
intro 2170
gen 2171
mp 1284 2157 2172
intro 2173
+ 163 1
= 2175 17
imp 2176 89
all 2177
imp 2178 89
= 128 163
imp 2180 89
all 2181
imp 2182 89
= 143 161
imp 2184 89
all 2185
imp 2186 89
= 162 5
imp 2188 89
all 2189
imp 2190 89
imp 2191 730
imp 2187 2192
+ 464 1
= 2194 17
imp 2195 89
all 2196
imp 2197 89
= 2194 5
imp 2199 89
all 2200
imp 2201 89
imp 123 2202
imp 2198 2203
all 2204
spec 140 17 1381
spec 2205 70 2206
spec 2193 5 2207
* 142 5
= 143 2209
imp 2210 89
all 2211
imp 2212 89
imp 344 2213
spec 374 17 1381
spec 2214 1 2215
= 0 1
imp 2217 89
imp 2218 344
imp 112 2219
spec 225 0 1381
spec 2220 1 2221
spec 112 1 1381
mp 112 2222 2223
refl 0
law 2225
subst 206 0 1 1381 2226
mp 206 1381 2227
intro 2228
mp 2218 2224 2229
mp 344 2216 2230
mp 2183 2208 2231
= 163 1
imp 2233 2191
spec 125 70 1381
spec 2234 5 2235
mp 1271 2236 1381
mp 2179 2232 2237
intro 2238
* 17 0
mul0 17
law 2241
= 163 353
refl 70
law 2244
subst 2243 1 0 1381 2245
subst 2233 2240 0 2242 2246
= 1 163
subst 2248 70 5 1381 2245
subst 2098 70 0 2247 2249
mp 2096 1381 2250
intro 2251
mp 207 2239 2252
mp 132 1381 2253
intro 2254
gen 2255
mp 1273 1381 2256
intro 2257
dne 2258
intro 2259
intro 2260
gen 2261
gen 2262
mp 1278 2174 2263
intro 2264
= 25 150
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 132 2270
+ 818 464
= 184 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 1556
all 2277
all 2278
+ 614 127
s 2280
* 2281 5
s 2282
= 657 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 142
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
imp 2296 89
imp 2279 2297
imp 2298 89
imp 2299 89
imp 246 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
+ 1154 266
= 184 2309
imp 2310 89
all 2311
imp 2312 89
v n12
= 59 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 276
all 2319
imp 2320 296
imp 2320 89
imp 2322 310
imp 2323 89
imp 2321 2324
imp 2325 89
imp 265 2326
imp 2313 2327
all 2328
all 2329
+ 785 142
s 2331
* 2332 5
s 2333
= 760 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 127
= 17 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
imp 2347 89
imp 2330 2348
imp 2349 89
imp 2350 89
imp 246 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
= 8 148
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 730 2364
imp 2365 89
imp 2359 2366
+ 1543 266
= 184 2368
imp 2369 89
all 2370
imp 2371 89
v n13
= 59 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 276
all 2378
imp 2379 296
imp 2379 89
imp 2381 310
imp 2382 89
imp 2380 2383
imp 2384 89
imp 265 2385
imp 2372 2386
all 2387
all 2388
+ 818 142
s 2390
* 2391 5
s 2392
= 760 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 127
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 2406 89
imp 2389 2407
imp 2408 89
imp 2409 89
imp 246 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
+ 464 17
= 8 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2202 2424
imp 2425 89
imp 2418 2426
all 2427
= 184 818
imp 2429 89
all 2430
imp 2431 89
imp 2432 1556
all 2433
all 2434
+ 658 1
* 1100 5
s 2437
= 2436 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 464
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2435 2452
imp 2453 89
imp 2454 89
imp 246 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
= 184 1154
imp 2464 89
all 2465
imp 2466 89
imp 2467 2327
all 2468
all 2469
s 785
* 2471 5
s 2472
= 760 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 127
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2486 89
imp 2470 2487
imp 2488 89
imp 2489 89
imp 246 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
+ 2314 266
= 184 2499
imp 2500 89
all 2501
imp 2502 89
v n14
= 59 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 276
all 2509
imp 2510 296
imp 2510 89
imp 2512 310
imp 2513 89
imp 2511 2514
imp 2515 89
imp 265 2516
imp 2503 2517
all 2518
all 2519
+ 1154 142
s 2521
* 2522 5
s 2523
= 760 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 127
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
imp 2537 89
imp 2520 2538
imp 2539 89
imp 2540 89
imp 246 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 1207
all 2550
all 2551
imp 2498 2552
imp 778 2386
all 2554
all 2555
imp 2556 869
imp 2557 89
imp 2558 89
imp 246 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
v n15
= 59 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 276
all 2573
imp 2574 296
imp 2574 89
imp 2576 310
imp 2577 89
imp 2575 2578
imp 2579 89
imp 265 2580
imp 1153 2581
all 2582
all 2583
imp 2584 1188
imp 2585 89
imp 2586 89
imp 246 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 1207
all 2596
all 2597
imp 2567 2598
all 2599
spec 1213 464 1381
spec 2600 142 2601
spec 2553 17 2602
mp 2463 2603 1381
spec 2428 1 2604
spec 2367 5 2605
imp 607 2327
all 2607
all 2608
= 2436 1832
imp 2610 89
all 2611
imp 2612 89
+ 1837 464
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
imp 2609 2622
imp 2623 89
imp 2624 89
imp 246 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
= 1 571
refl 143
law 2635
subst 2634 143 127 1381 2636
subst 2633 127 143 2637 1381
mp 2308 2606 2638
mp 132 1381 1381
intro 2640
intro 2641
mp 2271 2639 2642
intro 2643
dne 2644
mp 132 1381 2645
intro 2646
gen 2647
mp 146 1381 2648
intro 2649
dne 2650
intro 2651
intro 2652
intro 2653
gen 2654
gen 2655
gen 2656
gen 2657
gen 2658
mp 1270 2265 2659
intro 2660
+ 785 884
= 184 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 1167
all 2667
all 2668
+ 266 656
s 2670
* 2671 5
s 2672
= 760 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 127
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
imp 2669 2687
imp 2688 89
imp 2689 89
imp 246 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
+ 127 183
= 8 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 136 2704
imp 2705 89
imp 2698 2706
all 2707
imp 1209 2708
all 2709
+ 614 0
= 184 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 1020
all 2716
all 2717
+ 464 0
s 2719
* 2720 5
s 2721
= 760 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 127
= 17 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 89
imp 2718 2736
imp 2737 89
imp 2738 89
imp 246 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
+ 17 0
= 8 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 123 2753
imp 2754 89
imp 2747 2755
all 2756
ind 1209
imp 2098 136
spec 125 5 1381
spec 2759 1 2760
= 2436 1223
imp 2762 89
all 2763
imp 2764 89
+ 1228 464
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 1221 2774
imp 2775 89
imp 2776 89
imp 246 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 1221 1509
imp 2786 89
imp 2787 89
imp 246 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 2098
imp 2785 2797
= 657 2438
imp 2799 89
all 2800
imp 2801 89
+ 2443 142
= 17 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2809 89
imp 2810 89
imp 2435 2811
imp 2812 89
imp 2813 89
imp 246 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
= 760 2438
imp 2823 89
all 2824
imp 2825 89
+ 2443 127
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2834 89
imp 2435 2835
imp 2836 89
imp 2837 89
imp 246 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 119
imp 2822 2847
all 2848
imp 1007 2327
all 2850
all 2851
imp 2852 1082
imp 2853 89
imp 2854 89
imp 246 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2852 1039
imp 2864 89
imp 2865 89
imp 246 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 119
imp 2863 2875
all 2876
all 2877
spec 1098 127 1381
spec 2878 17 2879
spec 2849 5 2880
spec 2798 1 2881
mp 1093 2882 1381
imp 607 1167
all 2884
all 2885
imp 2886 1846
imp 2887 89
imp 2888 89
imp 246 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
add0 17
law 2898
subst 2897 2748 17 2899 1381
mp 1050 2883 2900
mp 119 2761 2901
mp 123 1381 2902
+ 5 0
= 1 2904
spec 125 1 1381
spec 124 2904 2906
= 1 2748
add0 5
law 2909
refl 2904
law 2911
subst 2908 2904 5 2910 2912
subst 1769 5 1 2901 1771
subst 119 5 2904 2913 2914
mp 2905 2907 2915
mp 2752 2903 2916
intro 2917
intro 2918
gen 2919
mp 2757 2758 2920
+ 818 614
= 184 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 1556
all 2927
all 2928
+ 614 464
s 2930
* 2931 5
s 2932
= 760 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 127
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
imp 2946 89
imp 2929 2947
imp 2948 89
imp 2949 89
imp 246 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 778 2327
all 2961
all 2962
imp 2963 869
imp 2964 89
imp 2965 89
imp 246 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
spec 959 142 1381
spec 2977 150 2978
= 143 17
imp 2980 89
all 2981
imp 2982 89
+ 142 398
= 25 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2983 2989
imp 2990 89
+ 142 127
= 8 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 730 2997
imp 2998 89
= 59 1171
imp 3000 89
all 3001
imp 3002 89
imp 3003 275
imp 964 3004
all 3005
imp 3006 89
+ 464 656
= 8 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 2202 3013
imp 3014 89
imp 3006 209
imp 3007 119
imp 3017 89
imp 3016 3018
s 2922
= 184 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 1556
all 3025
all 3026
s 2931
* 3028 5
s 3029
= 657 3030
imp 3031 89
all 3032
imp 3033 89
* 1 3030
+ 3035 142
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3034 3041
imp 3042 89
imp 3043 89
imp 3027 3044
imp 3045 89
imp 3046 89
imp 246 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
+ 1154 785
= 184 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 2327
all 3061
all 3062
s 1149
* 3064 5
s 3065
= 657 3066
imp 3067 89
all 3068
imp 3069 89
* 1 3066
+ 3071 142
= 17 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
imp 3079 89
imp 3063 3080
imp 3081 89
imp 3082 89
imp 246 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
s 3056
= 184 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 2327
all 3097
all 3098
s 3064
* 3100 5
s 3101
= 760 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 127
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3115 89
imp 3099 3116
imp 3117 89
imp 3118 89
imp 246 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
= 59 2930
imp 3128 89
all 3129
imp 3130 89
imp 3131 275
imp 856 3132
all 3133
imp 3134 1136
imp 3134 89
imp 3136 1138
imp 3137 89
imp 3135 3138
imp 3139 89
imp 3127 3140
imp 3091 3141
+ 1543 818
= 184 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 2386
all 3148
all 3149
* 3020 5
s 3151
= 657 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 142
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
imp 3165 89
imp 3150 3166
imp 3167 89
imp 3168 89
imp 246 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
s 3143
= 184 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 2386
all 3183
all 3184
s 3020
* 3186 5
s 3187
= 760 3188
imp 3189 89
all 3190
imp 3191 89
* 1 3188
+ 3193 127
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 89
imp 3185 3202
imp 3203 89
imp 3204 89
imp 246 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
= 59 1149
imp 3214 89
all 3215
imp 3216 89
imp 3217 275
imp 1011 3218
all 3219
imp 3220 1136
imp 3220 89
imp 3222 1138
imp 3223 89
imp 3221 3224
imp 3225 89
imp 3213 3226
imp 3177 3227
all 3228
imp 1007 2517
all 3230
all 3231
imp 3232 1082
imp 3233 89
imp 3234 89
imp 246 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 1104 2517
all 3244
all 3245
imp 3246 1124
imp 3247 89
imp 3248 89
imp 246 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 1158 1051
all 3258
imp 3259 1136
imp 3259 89
imp 3261 1138
imp 3262 89
imp 3260 3263
imp 3264 89
imp 3257 3265
imp 3243 3266
all 3267
all 3268
spec 1147 464 1381
spec 3269 148 3270
spec 3229 1 3271
spec 3142 5 3272
mp 2958 3273 1381
+ 142 183
s 148
+ 464 398
= 3277 1
+ 17 142
+ 51 3279
+ 464 127
s 3281
= 1 3282
= 3282 1
+ 3279 51
+ 127 464
+ 3286 51
= 3287 1
+ 51 142
+ 17 3289
+ 127 231
+ 51 128
= 3291 3292
+ 142 8
+ 5 143
= 3294 3295
all 3296
spec 34 17 1381
spec 3297 51 3298
spec 3293 142 3299
+ 142 51
+ 17 3301
+ 464 51
+ 127 3303
= 3304 128
+ 1 464
= 2194 3306
spec 15 142 1381
spec 3307 51 3308
refl 3302
law 3310
subst 3305 3301 3289 3309 3311
+ 3286 1
+ 127 2194
= 3313 3314
+ 142 5
+ 3316 1
= 3317 3294
all 3318
spec 23 17 1381
spec 3319 142 3320
spec 3315 51 3321
subst 3288 3302 3290 3312 3322
subst 3288 3290 3280 3300 3323
s 3279
= 1 3287
+ 3279 0
s 3327
+ 3286 0
s 3329
= 3330 208
add0 3279
law 3332
refl 3328
law 3334
subst 3331 3327 3279 3333 3335
addS 3279 0
law 3337
subst 3288 3328 3325 3336 3338
refl 3285
law 3340
subst 3326 3285 3325 3339 3341
= 3282 208
spec 3307 17 3308
refl 3276
law 3345
subst 3343 148 3279 3344 3346
subst 3284 3325 3285 3342 3347
subst 3284 3285 3280 3324 3348
subst 3283 3276 3280 3349 3346
+ 51 17
+ 142 3351
+ 51 127
+ 464 3353
= 3354 1
+ 51 148
+ 51 3281
= 3357 231
refl 3356
law 3359
subst 3358 148 3279 3344 3360
+ 464 231
+ 51 2194
= 3362 3363
+ 266 8
+ 266 1
+ 5 3366
= 3365 3367
all 3368
spec 34 142 1381
spec 3369 51 3370
spec 3364 17 3371
subst 3355 3356 3280 3361 3372
= 3277 2194
= 398 1
+ 17 51
+ 1 127
= 128 3377
spec 15 17 1381
spec 3378 51 3379
+ 127 51
= 1 3381
= 3381 1
s 2748
+ 127 0
s 3385
= 3386 208
refl 3384
law 3388
subst 3387 2748 17 2899 3389
addS 17 0
law 3391
subst 3383 3384 183 3390 3392
refl 3376
law 3394
subst 3382 3376 183 3393 3395
subst 3375 3376 3351 3380 3396
refl 3275
law 3398
subst 3374 183 3351 3397 3399
subst 3278 3352 3280 3373 3400
subst 3278 3280 3276 3350 3401
subst 2633 3275 3276 3402 1381
mp 3055 3274 3403
mp 3017 1381 1381
intro 3405
intro 3406
mp 3019 3404 3407
intro 3408
dne 3409
mp 3007 3410 1381
subst 1769 5 1 3411 1771
= 8 2984
imp 3413 89
all 3414
imp 3415 89
mp 730 1381 1381
+ 2992 1
= 3418 2984
imp 3419 89
all 3420
imp 3421 89
+ 464 142
= 25 3423
imp 3424 89
all 3425
imp 3426 89
+ 3423 1
= 3428 5
imp 3429 89
all 3430
imp 3431 89
imp 3432 123
imp 3427 3433
spec 140 1 1381
spec 139 1200 3435
spec 3434 2699 3436
mp 2996 3437 1381
= 128 398
imp 3439 89
all 3440
imp 3441 89
= 143 142
imp 3443 89
all 3444
imp 3445 89
= 2194 464
imp 3447 89
all 3448
imp 3449 89
= 3428 571
imp 3451 89
all 3452
imp 3453 89
imp 730 3454
imp 3450 3455
= 3366 266
imp 3457 89
all 3458
imp 3459 89
+ 266 17
+ 3461 1
+ 266 5
= 3462 3463
imp 3464 89
all 3465
imp 3466 89
imp 123 3467
imp 3460 3468
all 3469
+ 614 1
= 3471 127
imp 3472 89
all 3473
imp 3474 89
+ 614 17
+ 3476 1
= 3477 150
imp 3478 89
all 3479
imp 3480 89
imp 123 3481
imp 3475 3482
all 3483
all 3484
spec 159 127 1381
spec 3485 127 3486
spec 3470 17 3487
spec 3456 183 3488
spec 107 127 1381
mp 3446 3489 3490
spec 117 17 1381
mp 3442 3491 3492
mp 3422 3438 3493
mp 3416 3417 3494
intro 3495
subst 3015 1 5 3412 3496
mp 2991 1381 3497
intro 3498
mp 3016 1381 1381
intro 3500
intro 3501
mp 3019 3404 3502
intro 3503
dne 3504
mp 3006 3505 1381
subst 1769 5 208 3506 1771
= 7 2984
imp 3508 89
all 3509
imp 3510 89
= 143 6
imp 3512 89
all 3513
imp 3514 89
= 3366 17
imp 3516 89
all 3517
imp 3518 89
= 3366 5
imp 3520 89
all 3521
imp 3522 89
imp 123 3523
imp 3519 3524
all 3525
spec 140 127 1381
spec 3526 1 3527
spec 2204 208 3528
mp 730 3529 1381
spec 117 1 1381
mp 117 3530 3531
mp 3515 1381 3532
= 7 6
imp 3534 89
all 3535
imp 3536 89
= 184 183
imp 3538 89
all 3539
imp 3540 89
imp 201 201
imp 3541 3542
= 760 17
imp 3544 89
all 3545
imp 3546 89
= 760 5
imp 3548 89
all 3549
imp 3550 89
imp 123 3551
imp 3547 3552
all 3553
spec 140 208 1381
spec 3554 208 3555
spec 3543 2699 3556
= 208 208
= 6 1
imp 3559 201
spec 125 208 1381
spec 3560 208 3561
refl 208
law 3563
mp 3558 3562 3564
mp 3537 3557 3565
s 2992
+ 3567 1
= 3568 2984
imp 3569 89
all 3570
imp 3571 89
= 7 3567
imp 3573 89
all 3574
imp 3575 89
s 3423
= 184 3577
imp 3578 89
all 3579
imp 3580 89
+ 3577 1
= 3582 5
imp 3583 89
all 3584
imp 3585 89
imp 3586 201
imp 3581 3587
s 1200
spec 3554 3589 3555
spec 3588 2699 3590
spec 190 1 1381
spec 189 1200 3592
mp 2996 3593 1381
mp 3576 3591 3594
= 3589 2699
= 3567 1
imp 3597 3586
spec 125 3589 1381
spec 3598 2699 3599
+ 17 127
+ 51 3601
= 1 2984
= 2984 1
+ 127 3351
+ 142 3353
= 3606 1
+ 51 1200
+ 51 2992
= 3609 231
+ 1 142
= 143 3611
spec 15 127 1381
spec 3612 17 3613
refl 3608
law 3615
subst 3610 1200 3601 3614 3616
+ 142 231
+ 51 143
= 3618 3619
+ 464 8
+ 5 2194
= 3621 3622
all 3623
spec 34 127 1381
spec 3624 51 3625
spec 3620 17 3626
subst 3607 3608 3602 3617 3627
= 2984 143
refl 2699
law 3630
subst 3629 183 3351 3397 3631
subst 3604 3605 3602 3628 3632
subst 3603 2699 3602 3633 3631
+ 3601 51
+ 127 142
+ 3636 51
= 3637 1
+ 17 3353
spec 3293 127 3299
+ 17 3381
+ 127 3301
= 3642 128
spec 3612 51 3613
refl 3641
law 3645
subst 3643 3381 3353 3644 3646
+ 3636 1
+ 127 143
= 3648 3649
spec 3319 127 3320
spec 3650 51 3651
subst 3638 3641 3639 3647 3652
subst 3638 3639 3602 3640 3653
s 3601
= 1 3637
+ 3601 0
s 3657
+ 3636 0
s 3659
= 3660 208
add0 3601
law 3662
refl 3658
law 3664
subst 3661 3657 3601 3663 3665
addS 3601 0
law 3667
subst 3638 3658 3655 3666 3668
refl 3635
law 3670
subst 3656 3635 3655 3669 3671
= 3567 208
refl 3589
law 3674
subst 3673 1200 3601 3614 3675
subst 3597 3655 3635 3672 3676
subst 3597 3635 3602 3654 3677
subst 3597 3602 2699 3634 3678
mp 3596 3600 3679
mp 3572 3595 3680
mp 3511 3566 3681
mp 3511 3533 3682
intro 3683
subst 3015 208 5 3507 3684
mp 2991 1381 3685
intro 3686
mp 3007 3499 3687
intro 3688
dne 3689
intro 3690
mp 2996 1381 1381
intro 3692
intro 3693
mp 2998 1381 3694
intro 3695
dne 3696
mp 2996 3691 3697
intro 3698
intro 3417
intro 3700
mp 2998 1381 3701
intro 3702
dne 3703
mp 730 3699 3704
intro 3705
= 760 3066
imp 3707 89
all 3708
imp 3709 89
+ 3071 127
= 17 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3710 3716
imp 3717 89
imp 3718 89
imp 3063 3719
imp 3720 89
imp 3721 89
imp 246 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
= 8 3423
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 2202 3735
imp 3736 89
imp 3730 3737
spec 3738 1 1381
mp 2958 3739 1381
mp 2999 3706 3740
mp 2991 1381 3741
intro 3742
gen 3743
mp 2960 2979 3744
intro 3745
dne 3746
intro 3747
gen 3748
intro 3749
gen 3750
mp 2710 2921 3751
intro 3752
gen 3753
gen 3754
gen 3755
mp 1214 2661 3756
intro 3757
+ 892 1
= 3759 1110
imp 3760 89
all 3761
imp 3762 89
+ 1115 656
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 89
imp 1107 3772
imp 3773 89
imp 3774 89
imp 246 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
= 184 2471
imp 3784 89
all 3785
imp 3786 89
imp 3787 1167
all 3788
all 3789
s 884
* 3791 5
s 3792
= 657 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 142
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 89
imp 3790 3807
imp 3808 89
imp 3809 89
imp 246 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
= 760 3793
imp 3819 89
all 3820
imp 3821 89
+ 3798 127
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 89
imp 3790 3831
imp 3832 89
imp 3833 89
imp 246 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 119
imp 3818 3843
s 818
= 184 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 1556
all 3850
all 3851
s 1100
* 3853 5
s 3854
= 657 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 142
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 246 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
= 760 3855
imp 3881 89
all 3882
imp 3883 89
+ 3860 127
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3892 89
imp 3852 3893
imp 3894 89
imp 3895 89
imp 246 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 119
imp 3880 3905
all 3906
spec 2878 183 2879
spec 3907 1 3908
spec 3844 6 3909
mp 1135 3910 1381
imp 468 275
imp 270 3912
all 3913
= 926 3793
imp 3915 89
all 3916
imp 3917 89
+ 3798 398
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3790 3927
imp 3928 89
imp 3929 89
imp 246 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3914 3938
imp 2796 3939
imp 778 1556
all 3941
all 3942
imp 3943 869
imp 3944 89
imp 3945 89
imp 246 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 888 1556
all 3955
all 3956
imp 3957 939
imp 3958 89
imp 3959 89
imp 246 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 966 3968
imp 3954 3969
all 3970
spec 954 127 1381
spec 3971 17 3972
spec 3940 5 3973
mp 1093 3974 1381
mp 1053 3975 1381
mp 3783 3911 3976
intro 3977
mp 1137 1381 3978
= 657 1110
imp 3980 89
all 3981
imp 3982 89
+ 1115 142
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
imp 3991 89
imp 1107 3992
imp 3993 89
imp 3994 89
imp 246 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
spec 3844 5 3909
mp 1135 4004 1381
imp 3914 89
imp 4006 3842
imp 2796 4007
imp 3957 908
imp 4009 89
imp 4010 89
imp 246 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 968 4019
imp 3954 4020
all 4021
spec 923 127 1381
spec 4022 17 4023
spec 4008 5 4024
mp 1093 4025 1381
mp 1055 4026 1381
mp 4003 4005 4027
intro 4028
mp 1139 3979 4029
intro 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
gen 4036
mp 1148 3758 4037
intro 4038
imp 1135 119
imp 4003 4040
all 4041
all 4042
imp 1097 4043
all 4044
= 657 233
imp 4046 89
all 4047
imp 4048 89
+ 238 142
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 1721 4058
imp 4059 89
imp 4060 89
imp 246 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 1732 119
imp 4069 4070
all 4071
all 4072
ind 1097
imp 250 1020
all 4075
all 4076
imp 4077 989
imp 4078 89
imp 4079 89
imp 246 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 206
spec 1002 17 1381
spec 4089 1 4090
mp 1732 4091 1381
subst 1138 1 0 4092 1861
spec 4089 5 4090
mp 4069 4094 1381
subst 2098 0 1 4093 4095
intro 4096
intro 4097
gen 4098
gen 4099
mp 4073 4074 4100
= 17 208
imp 3914 4102
imp 4006 2098
imp 4104 89
imp 4103 4105
imp 4106 89
imp 4107 89
imp 2796 4108
imp 4109 89
imp 4110 89
all 4111
imp 270 275
imp 964 4113
all 4114
imp 4115 209
imp 4115 89
imp 4117 119
imp 4118 89
imp 4116 4119
imp 4120 89
imp 4121 89
imp 2846 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 3842 4127
imp 856 1051
all 4129
imp 4130 209
imp 4130 89
imp 4132 119
imp 4133 89
imp 4131 4134
imp 4135 89
imp 4136 89
imp 2874 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4019 4142
all 4143
spec 1068 127 1381
spec 4144 17 4145
spec 4128 5 4146
mp 4003 4147 1381
imp 4115 4102
imp 4117 2098
imp 4150 89
imp 4149 4151
imp 4152 89
imp 4153 89
imp 2846 4154
imp 4155 89
imp 4156 89
all 4157
imp 964 275
imp 856 4159
all 4160
imp 4161 209
imp 4161 89
imp 4163 119
imp 4164 89
imp 4162 4165
imp 4166 89
imp 4167 89
imp 2498 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3904 4173
imp 888 2327
all 4175
all 4176
imp 4177 908
imp 4178 89
imp 4179 89
imp 246 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 1007 2386
all 4189
all 4190
imp 4191 1039
imp 4192 89
imp 4193 89
imp 246 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 1011 1051
all 4203
imp 4204 209
imp 4204 89
imp 4206 119
imp 4207 89
imp 4205 4208
imp 4209 89
imp 4210 89
imp 4202 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4188 4216
all 4217
spec 1068 142 1381
spec 4218 127 4219
spec 4174 5 4220
mp 3818 4221 1381
= 127 17
= 142 1
= 1 127
mp 4150 1381 1381
intro 4226
intro 4227
mp 4152 1381 4228
intro 4229
dne 4230
mp 4117 4231 1381
refl 17
law 4233
subst 4225 17 1 4232 4234
= 2436 2473
imp 4236 89
all 4237
imp 4238 89
+ 2478 464
= 17 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4239 4245
imp 4246 89
imp 4247 89
imp 2470 4248
imp 4249 89
imp 4250 89
imp 246 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 2498 2098
imp 4259 4260
= 184 1543
imp 4262 89
all 4263
imp 4264 89
imp 4265 2386
all 4266
all 4267
* 3845 5
s 4269
= 657 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 142
= 17 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
imp 4283 89
imp 4268 4284
imp 4285 89
imp 4286 89
imp 246 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
= 760 4270
imp 4296 89
all 4297
imp 4298 89
+ 4275 127
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 4307 89
imp 4268 4308
imp 4309 89
imp 4310 89
imp 246 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 119
imp 4295 4320
all 4321
spec 4322 5 1381
spec 4261 1 4323
mp 2822 4324 1381
mp 2846 4325 1381
subst 2098 1 17 4235 4326
= 127 6
imp 4115 4328
= 127 5
imp 4117 4330
imp 4331 89
imp 4329 4332
mp 4331 1381 1381
intro 4334
intro 4335
mp 4333 1381 4336
intro 4337
dne 4338
mp 4117 4339 1381
subst 4224 5 17 4327 4340
mp 4223 1381 4341
intro 4342
= 183 1
mp 4149 1381 1381
intro 4345
intro 4346
mp 4152 1381 4347
intro 4348
dne 4349
mp 4115 4350 1381
subst 4225 17 208 4351 4234
= 183 208
refl 6
law 4354
subst 4353 5 1 4326 4355
subst 4344 208 17 4352 4356
mp 4329 1381 1381
intro 4358
intro 4359
mp 4333 1381 4360
intro 4361
dne 4362
mp 4115 4363 1381
subst 4224 6 17 4357 4364
mp 4223 1381 4365
intro 4366
mp 4117 4343 4367
intro 4368
dne 4369
intro 4370
mp 4153 1381 1381
intro 4372
intro 4373
mp 4155 1381 4374
intro 4375
dne 4376
mp 4153 4371 4377
intro 4378
mp 2846 1381 1381
intro 4380
intro 4381
mp 4155 1381 4382
intro 4383
dne 4384
mp 2846 4379 4385
intro 4386
mp 4156 4387 1381
mp 4223 1381 4388
intro 4389
gen 4390
mp 4158 4222 4391
intro 4392
dne 4393
intro 4394
mp 4107 1381 1381
intro 4396
intro 4397
mp 4109 1381 4398
intro 4399
dne 4400
mp 4107 4395 4401
intro 4402
mp 2796 1381 1381
intro 4404
intro 4405
mp 4109 1381 4406
intro 4407
dne 4408
mp 2796 4403 4409
intro 4410
mp 4110 4411 1381
mp 37 1381 4412
intro 4413
gen 4414
mp 4112 4148 4415
intro 4416
dne 4417
intro 4418
intro 4419
gen 4420
gen 4421
intro 4422
gen 4423
mp 4045 4101 4424
gen 4425
mp 1099 4039 4426
intro 4427
imp 4112 89
= 127 208
imp 4115 4430
= 127 1
imp 4117 4432
imp 4433 89
imp 4431 4434
imp 4435 89
imp 4436 89
imp 2846 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
* 658 17
s 4443
= 7 4444
imp 4445 89
all 4446
imp 4447 89
* 1 4444
+ 4449 5
= 127 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4448 4455
imp 4456 89
imp 4457 89
all 4458
= 464 258
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 256 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
all 4469
spec 435 5 1381
spec 4470 1 4471
spec 433 127 4472
= 142 208
imp 4161 4474
imp 4163 4224
imp 4476 89
imp 4475 4477
imp 4478 89
imp 4479 89
imp 2498 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
spec 4483 1 1381
= 142 239
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 237 4491
imp 4492 89
= 266 258
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 256 4498
imp 4499 89
= 266 289
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 287 4505
imp 4506 89
imp 1160 4507
= 266 303
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 302 4513
imp 4514 89
imp 1162 4515
imp 4516 89
imp 4508 4517
imp 4518 89
imp 4500 4519
imp 1218 4520
all 4521
all 4522
= 184 1223
imp 4524 89
all 4525
imp 4526 89
+ 1228 17
= 142 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 89
imp 4523 4536
imp 4537 89
imp 4538 89
imp 4493 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
spec 2844 17 1381
* 51 17
s 4546
= 231 4547
imp 4548 89
all 4549
imp 4550 89
* 1 4547
+ 4552 0
= 127 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4551 4558
imp 4559 89
* 281 142
s 4561
= 280 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 6
= 464 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
imp 1013 4575
= 7 4562
imp 4577 89
all 4578
imp 4579 89
+ 4567 5
= 464 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 1015 4588
imp 4589 89
imp 4576 4590
imp 4591 89
imp 842 4592
imp 1007 4593
all 4594
all 4595
imp 4596 4458
imp 4597 89
imp 4598 89
imp 4560 4599
imp 4600 89
spec 4542 5 1381
mp 4560 1381 1381
= 760 2471
imp 4604 89
all 4605
imp 4606 89
= 7 484
imp 4608 89
all 4609
imp 4610 89
* 1 484
+ 4612 5
= 266 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
* 925 464
s 4621
= 280 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 6
= 266 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 3259 4635
= 7 4622
imp 4637 89
all 4638
imp 4639 89
+ 4627 5
= 266 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 3261 4648
imp 4649 89
imp 4636 4650
imp 4651 89
imp 4620 4652
imp 4607 4653
* 281 266
s 4655
= 280 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 6
= 614 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 1549 4669
= 7 4656
imp 4671 89
all 4672
imp 4673 89
+ 4661 5
= 614 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 1551 4682
imp 4683 89
imp 4670 4684
imp 4685 89
imp 623 4686
imp 3849 4687
all 4688
spec 4689 5 1381
spec 4654 1 4690
= 3471 1100
imp 4692 89
all 4693
imp 4694 89
= 760 785
imp 4696 89
all 4697
imp 4698 89
+ 785 1
= 4700 5
imp 4701 89
all 4702
imp 4703 89
imp 4704 3551
imp 4699 4705
= 657 17
imp 4707 89
all 4708
imp 4709 89
= 657 5
imp 4711 89
all 4712
imp 4713 89
imp 123 4714
imp 4710 4715
all 4716
spec 140 6 1381
spec 4717 266 4718
spec 4706 884 4719
mp 1007 4720 1381
spec 117 266 1381
mp 4695 4721 4722
mp 1104 4691 4723
mp 842 4724 1381
intro 4725
intro 4726
gen 4727
gen 4728
mp 4596 1381 4729
mp 4457 4730 1381
intro 4731
mp 4598 4603 4732
intro 4733
mp 4601 4602 4734
intro 4735
mp 4544 4545 4736
intro 4737
mp 2846 1381 4738
* 1108 17
s 4740
= 280 4741
imp 4742 89
all 4743
imp 4744 89
* 1 4741
+ 4746 6
= 127 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4745 4752
imp 4753 89
= 657 4741
imp 4755 89
all 4756
imp 4757 89
+ 4746 142
= 127 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
* 3791 127
s 4767
= 2436 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 464
= 142 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
= 7 4768
imp 4782 89
all 4783
imp 4784 89
+ 4773 5
= 142 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
imp 4793 4224
imp 4781 4794
* 3853 142
s 4796
= 184 4797
imp 4798 89
all 4799
imp 4800 89
* 1 4797
+ 4802 17
= 464 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4801 4808
imp 4809 89
= 7 4797
imp 4811 89
all 4812
imp 4813 89
+ 4802 5
= 464 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 119
imp 4810 4823
all 4824
= 184 484
imp 4826 89
all 4827
imp 4828 89
+ 4612 17
= 266 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4620 119
imp 4837 4838
all 4839
all 4840
= 614 558
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 556 4846
imp 4847 89
= 614 712
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 711 4853
imp 4854 89
imp 4855 119
imp 4848 4856
all 4857
all 4858
all 4859
spec 725 17 1381
spec 4860 5 4861
spec 4841 656 4862
spec 4825 127 4863
spec 4795 208 4864
mp 4766 4865 1381
imp 4115 4754
= 7 4741
imp 4868 89
all 4869
imp 4870 89
+ 4746 5
= 127 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4117 4879
imp 4880 89
imp 4867 4881
= 2436 658
imp 4883 89
all 4884
imp 4885 89
+ 884 1
= 4887 884
imp 4888 89
all 4889
imp 4890 89
* 884 127
s 4892
= 7 4893
imp 4894 89
all 4895
imp 4896 89
* 1 4893
+ 4898 5
= 142 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4897 4904
imp 4905 89
= 280 4768
imp 4907 89
all 4908
imp 4909 89
+ 4773 6
= 142 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4161 4918
imp 4163 4793
imp 4920 89
imp 4919 4921
imp 4922 89
imp 4906 4923
imp 4891 4924
imp 1104 4593
all 4926
spec 4927 142 1381
spec 4925 1 4928
spec 107 656 1381
mp 4886 4929 4930
mp 4457 4931 1381
mp 4867 1381 1381
intro 4933
intro 4934
mp 4882 4932 4935
intro 4936
dne 4937
mp 4115 4938 1381
mp 4754 4866 4939
intro 4940
mp 4431 1381 4941
spec 4795 1 4864
mp 4766 4943 1381
mp 4880 1381 1381
intro 4945
intro 4946
mp 4882 4932 4947
intro 4948
dne 4949
mp 4117 4950 1381
mp 4879 4944 4951
intro 4952
mp 4433 4942 4953
intro 4954
mp 4436 4739 4955
intro 4956
mp 4439 4486 4957
intro 4958
mp 4485 1381 4959
intro 4960
gen 4961
mp 4459 4473 4962
intro 4963
dne 4964
intro 4965
mp 907 1381 1381
intro 4967
intro 4968
mp 909 1381 4969
intro 4970
dne 4971
mp 907 4966 4972
intro 4973
mp 891 1381 1381
intro 4975
intro 4976
mp 909 1381 4977
intro 4978
dne 4979
mp 891 4974 4980
intro 4981
mp 910 1381 1381
intro 4983
intro 4984
mp 912 1381 4985
intro 4986
dne 4987
mp 910 4982 4988
intro 4989
mp 246 1381 1381
intro 4991
intro 4992
mp 912 1381 4993
intro 4994
dne 4995
mp 246 4990 4996
intro 4997
mp 913 4998 1381
mp 4442 1381 4999
intro 5000
gen 5001
mp 915 1381 5002
intro 5003
dne 5004
mp 4429 1381 5005
intro 5006
gen 5007
mp 918 1381 5008
intro 5009
dne 5010
intro 5011
gen 5012
gen 5013
gen 5014
mp 1069 4428 5015
intro 5016
= 17 0
= 657 4547
imp 5019 89
all 5020
imp 5021 89
+ 4552 142
= 127 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5022 5028
imp 5029 89
= 7 4547
imp 5031 89
all 5032
imp 5033 89
+ 4552 5
= 127 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 5042 4432
imp 5030 5043
* 51 127
s 5045
= 184 5046
imp 5047 89
all 5048
imp 5049 89
* 1 5046
+ 5051 17
= 142 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
= 7 5046
imp 5060 89
all 5061
imp 5062 89
+ 5051 5
= 142 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 119
imp 5059 5072
all 5073
= 266 558
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 556 5079
imp 5080 89
= 266 712
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 711 5086
imp 5087 89
imp 5088 119
imp 5081 5089
all 5090
all 5091
all 5092
spec 725 5 1381
spec 5093 1 5094
spec 723 0 5095
spec 5074 17 5096
spec 5044 0 5097
mp 988 5098 1381
mp 246 5099 1381
intro 5100
mp 988 1381 1381
intro 5102
intro 5103
mp 990 1381 5104
intro 5105
dne 5106
mp 988 5101 5107
intro 5108
mp 976 1381 1381
intro 5110
intro 5111
mp 990 1381 5112
intro 5113
dne 5114
mp 976 5109 5115
intro 5116
mp 991 1381 1381
intro 5118
intro 5119
mp 993 1381 5120
intro 5121
dne 5122
mp 991 5117 5123
intro 5124
mp 993 1381 4993
intro 5126
dne 5127
mp 246 5125 5128
intro 5129
mp 994 5130 1381
mp 5018 1381 5131
intro 5132
gen 5133
mp 996 1381 5134
intro 5135
dne 5136
mp 2096 1381 5137
intro 5138
gen 5139
mp 999 1381 5140
intro 5141
dne 5142
intro 5143
gen 5144
gen 5145
mp 1003 5017 5146
intro 5147
imp 919 89
all 5149
imp 5150 89
imp 958 5151
all 5152
imp 1000 89
all 5154
imp 5155 89
ind 958
spec 5154 0 1381
spec 330 1 1381
mp 330 5158 5159
intro 5160
mp 5156 5157 5161
imp 1135 89
all 5163
imp 5164 89
spec 5163 1 1381
imp 1055 1135
imp 1050 5167
imp 778 1167
all 5169
all 5170
imp 5171 869
imp 5172 89
imp 5173 89
imp 246 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 888 1167
all 5183
all 5184
imp 5185 908
imp 5186 89
imp 5187 89
imp 246 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 298 5196
imp 5182 5197
all 5198
spec 923 17 1381
spec 5199 5 5200
spec 5168 1 5201
mp 880 5202 1381
mp 883 5203 1381
mp 919 5166 5204
intro 5205
mp 5165 1381 5206
intro 5207
spec 5163 208 1381
= 926 1110
imp 5210 89
all 5211
imp 5212 89
+ 1115 398
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5221 89
imp 1107 5222
imp 5223 89
imp 5224 89
imp 246 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 1053 5233
imp 1050 5234
imp 5185 939
imp 5236 89
imp 5237 89
imp 246 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 278 5246
imp 5182 5247
all 5248
spec 954 17 1381
spec 5249 5 5250
spec 5235 1 5251
mp 880 5252 1381
mp 882 5253 1381
mp 950 5209 5254
intro 5255
mp 5165 1381 5256
intro 5257
mp 883 5208 5258
intro 5259
dne 5260
mp 5165 1381 5261
intro 5262
gen 5263
mp 957 1381 5264
intro 5265
dne 5266
intro 5267
gen 5268
mp 5153 5162 5269
gen 5270
mp 960 5148 5271
intro 5272
+ 1108 1
= 5274 3793
imp 5275 89
all 5276
imp 5277 89
+ 3798 658
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5278 5284
imp 5285 89
imp 5286 89
imp 3790 5287
imp 5288 89
imp 5289 89
imp 246 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
= 7 481
imp 5299 89
all 5300
imp 5301 89
* 1 481
+ 5303 5
= 266 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
imp 5311 265
imp 3787 5312
all 5313
all 5314
imp 5315 89
imp 5286 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 623 265
imp 3849 5324
all 5325
all 5326
imp 5327 89
imp 3892 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
= 818 787
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 784 5341
imp 5342 89
imp 5343 265
imp 778 5344
all 5345
all 5346
imp 5347 89
imp 774 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
all 5356
all 5357
spec 810 5 1381
spec 5358 1 5359
spec 808 398 5360
spec 5336 183 5361
+ 3791 1
= 5363 3855
imp 5364 89
all 5365
imp 5366 89
+ 3860 884
= 17 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 89
imp 3852 5376
imp 5377 89
imp 5378 89
imp 246 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
s 1154
= 184 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 2327
all 5393
all 5394
+ 3853 1
s 2471
* 5397 5
s 5398
= 5396 5399
imp 5400 89
all 5401
imp 5402 89
* 1 5399
+ 5404 1100
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
imp 5412 89
imp 5395 5413
imp 5414 89
imp 5415 89
imp 246 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 4161 5286
= 2436 3793
imp 5426 89
all 5427
imp 5428 89
+ 3798 464
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 4163 5437
imp 5438 89
imp 5425 5439
imp 5440 89
= 127 239
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 237 5446
imp 5447 89
= 464 289
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 287 5453
imp 5454 89
imp 1549 5455
= 464 303
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 302 5461
imp 5462 89
imp 1551 5463
imp 5464 89
imp 5456 5465
imp 5466 89
imp 4466 5467
imp 3849 5468
all 5469
all 5470
= 127 5368
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5367 5476
imp 5477 89
imp 5478 89
imp 5471 5479
imp 5480 89
imp 5481 89
imp 5448 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
spec 5422 5 1381
spec 5485 1 1381
= 231 5046
imp 5490 89
all 5491
imp 5492 89
+ 5051 0
= 142 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
= 231 884
imp 5502 89
all 5503
imp 5504 89
= 231 1100
imp 5506 89
all 5507
imp 5508 89
* 51 142
s 5510
= 7 5511
imp 5512 89
all 5513
imp 5514 89
* 1 5511
+ 5516 5
= 464 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5515 5522
imp 5523 89
imp 5524 5042
imp 5509 5525
spec 5314 0 1381
spec 5526 0 5527
spec 335 464 1381
mp 5505 5528 5529
mp 5501 5530 1381
mp 246 1381 5531
= 5 614
imp 5533 89
* 281 464
s 5535
= 280 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 6
= 266 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
+ 281 1
= 5550 2471
imp 5551 89
all 5552
imp 5553 89
= 926 3845
imp 5555 89
all 5556
imp 5557 89
* 925 266
s 5559
= 7 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 5
= 614 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
* 925 142
s 5574
= 7 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 5
= 464 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 5573 5588
imp 5558 5589
imp 794 5311
imp 5392 5591
all 5592
spec 5593 6 1381
spec 5590 208 5594
= 926 6
imp 5596 89
all 5597
imp 5598 89
imp 3551 5599
spec 190 6 1381
spec 5600 614 5601
mp 1218 5602 1381
mp 5554 5595 5603
imp 1160 5549
= 7 5536
imp 5606 89
all 5607
imp 5608 89
+ 5541 5
= 266 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 1162 5617
imp 5618 89
imp 5605 5619
= 760 818
imp 5621 89
all 5622
imp 5623 89
* 398 266
s 5625
= 7 5626
imp 5627 89
all 5628
imp 5629 89
* 1 5626
+ 5631 5
= 614 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5630 5637
imp 5638 89
imp 1547 1051
all 5640
= 280 5560
imp 5642 89
all 5643
imp 5644 89
+ 5565 6
= 614 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 5641 5653
imp 5641 89
imp 5655 5573
imp 5656 89
imp 5654 5657
imp 5658 89
imp 5639 5659
imp 5624 5660
* 281 614
s 5662
= 280 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 6
= 785 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
imp 2320 5676
= 7 5663
imp 5678 89
all 5679
imp 5680 89
+ 5668 5
= 785 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5681 5687
imp 5688 89
imp 2322 5689
imp 5690 89
imp 5677 5691
imp 5692 89
imp 794 5693
imp 2467 5694
all 5695
spec 5696 5 1381
spec 5661 1 5697
mp 1218 5698 1381
all 5593
s 1543
= 184 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 828
all 5706
all 5707
= 760 3845
imp 5709 89
all 5710
imp 5711 89
imp 719 5639
imp 5712 5713
imp 5708 5714
s 2314
= 184 5716
imp 5717 89
all 5718
imp 5719 89
* 183 818
s 5721
= 7 5722
imp 5723 89
all 5724
imp 5725 89
* 1 5722
+ 5727 5
= 1154 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5726 5733
imp 5734 89
imp 5735 794
imp 5720 5736
all 5737
all 5738
imp 5311 794
imp 5392 5740
imp 5739 5741
all 5742
* 183 1154
s 5744
= 7 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 5
= 1543 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
imp 5758 827
imp 607 5759
all 5760
all 5761
imp 623 827
imp 835 5763
imp 5762 5764
all 5765
all 5766
* 183 1543
s 5768
= 7 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 5
= 2314 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
= 1154 616
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 613 5787
imp 5788 89
imp 5782 5789
imp 607 5790
all 5791
all 5792
= 785 738
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 736 5798
imp 5799 89
imp 5800 5735
imp 835 5801
imp 5793 5802
all 5803
all 5804
all 5805
* 183 2314
s 5807
= 7 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 5
= 2373 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 623
imp 607 5822
all 5823
all 5824
imp 842 5758
imp 835 5826
imp 5825 5827
all 5828
all 5829
all 5830
all 5831
= 2504 820
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 817 5837
imp 5838 89
imp 5839 623
imp 607 5840
all 5841
all 5842
= 2314 616
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 613 5848
imp 5849 89
imp 842 5850
imp 835 5851
imp 5843 5852
all 5853
all 5854
all 5855
all 5856
all 5857
spec 851 464 1381
spec 5858 142 5859
spec 5832 127 5860
spec 5806 17 5861
spec 5767 1100 5862
spec 5743 5 5863
spec 5715 1 5864
mp 5700 5865 1381
mp 3787 5866 1381
mp 265 5867 1381
mp 5311 5699 5868
mp 5605 1381 1381
intro 5870
intro 5871
mp 5620 5869 5872
intro 5873
dne 5874
mp 1160 5875 1381
mp 5549 5604 5876
intro 5877
mp 1161 1381 5878
spec 5590 1 5594
mp 5554 5880 5603
mp 5618 1381 1381
intro 5882
intro 5883
mp 5620 5869 5884
intro 5885
dne 5886
mp 1162 5887 1381
mp 5617 5881 5888
intro 5889
mp 1163 5879 5890
intro 5891
intro 5892
= 25 785
imp 5894 89
all 5895
imp 5896 89
imp 2098 89
imp 5898 3551
imp 136 5899
spec 225 5 1381
spec 5900 614 5901
= 760 6
imp 5903 89
all 5904
imp 5905 89
imp 5906 136
spec 367 5 1381
spec 5907 614 5908
mp 3787 5909 1381
mp 5897 5902 5910
mp 5534 5911 1381
mp 1218 5893 5912
mp 1166 1381 5913
intro 5914
imp 1547 1304
all 5916
* 279 142
s 5918
= 5550 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 183
= 464 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
imp 5917 5932
imp 5917 89
= 184 5919
imp 5935 89
all 5936
imp 5937 89
+ 5924 17
= 464 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5938 5944
imp 5945 89
imp 5934 5946
imp 5947 89
imp 5933 5948
imp 5949 89
subst 1769 5 614 1381 1771
imp 1158 275
imp 1547 5952
all 5953
s 3845
* 5955 142
s 5956
= 280 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 6
= 464 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
imp 5954 5970
imp 5954 89
= 7 5957
imp 5973 89
all 5974
imp 5975 89
+ 5962 5
= 464 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5972 5984
imp 5985 89
imp 5971 5986
imp 5987 89
* 2471 127
s 5989
= 7 5990
imp 5991 89
all 5992
imp 5993 89
* 1 5990
+ 5995 5
= 142 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5994 6001
imp 6002 89
+ 1100 1
= 6004 5990
imp 6005 89
all 6006
imp 6007 89
+ 5995 614
= 142 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
+ 2471 1
* 3845 142
s 6018
= 6017 6019
imp 6020 89
all 6021
imp 6022 89
* 1 6019
+ 6024 785
= 464 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
= 7 6019
imp 6033 89
all 6034
imp 6035 89
+ 6024 5
= 464 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
= 614 1
imp 6044 6045
imp 6032 6046
* 5388 464
s 6048
= 184 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 17
= 266 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
= 7 6049
imp 6063 89
all 6064
imp 6065 89
+ 6054 5
= 266 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6074 119
imp 6062 6075
all 6076
= 184 5626
imp 6078 89
all 6079
imp 6080 89
+ 5631 17
= 614 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 5639 119
imp 6089 6090
all 6091
all 6092
= 785 558
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 556 6098
imp 6099 89
= 785 712
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 711 6105
imp 6106 89
imp 6107 119
imp 6100 6108
all 6109
all 6110
all 6111
spec 725 127 1381
spec 6112 17 6113
spec 6093 614 6114
spec 6077 266 6115
spec 6047 1 6116
* 2471 464
s 6118
= 6004 6119
imp 6120 89
all 6121
imp 6122 89
* 1 6119
+ 6124 614
= 266 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
= 6017 2471
imp 6133 89
all 6134
imp 6135 89
+ 3845 1
= 6137 3845
imp 6138 89
all 6139
imp 6140 89
* 3845 266
s 6142
= 7 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 5
= 614 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 6044
imp 6141 6157
spec 5593 614 1381
spec 6158 266 6159
spec 107 1100 1381
mp 6136 6160 6161
mp 6132 6162 1381
mp 6016 6117 6163
= 184 521
imp 6165 89
all 6166
imp 6167 89
* 1 521
+ 6169 17
= 464 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
subst 6177 5 614 1381 1381
mp 6003 6164 6178
subst 5988 266 1 6179 1381
subst 5950 614 5 5951 6180
mp 1166 1381 6181
intro 6182
mp 5534 5915 6183
intro 6184
dne 6185
intro 6186
intro 6187
gen 6188
gen 6189
mp 3790 1381 6190
mp 5286 6191 1381
intro 6192
mp 5289 5532 6193
intro 6194
mp 5292 5489 6195
intro 6196
mp 5487 5488 6197
intro 6198
intro 6199
mp 5425 1381 1803
mp 4161 1381 1381
intro 6202
dne 6203
intro 6204
mp 5438 6201 6205
intro 6206
mp 5441 6200 6207
intro 6208
mp 5315 1381 1381
intro 6210
intro 6211
mp 5317 1381 6212
intro 6213
dne 6214
mp 5315 6209 6215
intro 6216
mp 5286 1381 1381
intro 6218
intro 6219
mp 5317 1381 6220
intro 6221
dne 6222
mp 5286 6217 6223
intro 6224
mp 5318 6225 1381
mp 5424 1381 6226
intro 6227
gen 6228
mp 5320 1381 6229
intro 6230
dne 6231
mp 5387 1381 6232
intro 6233
gen 6234
mp 5323 5362 6235
intro 6236
dne 6237
intro 6238
mp 774 1381 1381
intro 6240
intro 6241
mp 870 1381 6242
intro 6243
dne 6244
mp 774 6239 6245
intro 6246
mp 868 1381 1381
intro 6248
intro 6249
mp 870 1381 6250
intro 6251
dne 6252
mp 868 6247 6253
intro 6254
mp 871 1381 1381
intro 6256
intro 6257
mp 873 1381 6258
intro 6259
dne 6260
mp 871 6255 6261
intro 6262
mp 873 1381 4993
intro 6264
dne 6265
mp 246 6263 6266
intro 6267
mp 874 6268 1381
mp 5298 1381 6269
intro 6270
gen 6271
mp 876 1381 6272
intro 6273
dne 6274
mp 3783 1381 6275
intro 6276
gen 6277
mp 879 1381 6278
intro 6279
dne 6280
intro 6281
intro 6282
gen 6283
gen 6284
gen 6285
mp 955 5273 6286
intro 6287
imp 5437 89
imp 3790 6289
imp 6290 89
imp 6291 89
imp 246 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 5437 5316
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
spec 5336 17 5361
= 4887 3855
imp 6309 89
all 6310
imp 6311 89
+ 3860 266
= 17 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6320 89
imp 3852 6321
imp 6322 89
imp 6323 89
imp 246 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
= 6004 5399
imp 6333 89
all 6334
imp 6335 89
+ 5404 614
= 17 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6336 6342
imp 6343 89
imp 6344 89
imp 5395 6345
imp 6346 89
imp 6347 89
imp 246 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
= 127 6313
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6312 6361
imp 6362 89
imp 6363 89
imp 5471 6364
imp 6365 89
imp 6366 89
imp 5448 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
spec 6354 5 1381
spec 6370 1 1381
mp 5437 6191 1381
intro 6375
mp 6291 5532 6376
intro 6377
mp 6294 6374 6378
intro 6379
mp 6372 6373 6380
intro 6381
intro 6382
mp 5425 1381 6205
mp 5438 6384 1803
intro 6385
mp 5441 6383 6386
intro 6387
mp 6301 1381 6212
intro 6389
dne 6390
mp 5315 6388 6391
intro 6392
mp 5437 1381 1381
intro 6394
intro 6395
mp 6301 1381 6396
intro 6397
dne 6398
mp 5437 6393 6399
intro 6400
mp 6302 6401 1381
mp 6356 1381 6402
intro 6403
gen 6404
mp 6304 1381 6405
intro 6406
dne 6407
mp 6332 1381 6408
intro 6409
gen 6410
mp 6307 6308 6411
intro 6412
dne 6413
intro 6414
mp 774 6415 6245
intro 6416
mp 868 6417 6253
intro 6418
mp 871 6419 6261
intro 6420
mp 246 6421 6266
intro 6422
mp 874 6423 1381
mp 6300 1381 6424
intro 6425
gen 6426
mp 876 1381 6427
intro 6428
dne 6429
mp 4003 1381 6430
intro 6431
gen 6432
mp 879 1381 6433
intro 6434
dne 6435
intro 6436
intro 6437
gen 6438
gen 6439
gen 6440
mp 924 6288 6441
intro 6442
* 398 614
s 6444
= 7 6445
imp 6446 89
all 6447
imp 6448 89
* 1 6445
+ 6450 5
= 785 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6449 6456
imp 6457 89
imp 6458 89
all 6459
imp 827 89
all 6461
imp 6462 89
= 1154 258
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 256 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
all 6473
spec 435 266 1381
spec 6474 464 6475
spec 6463 5 6476
= 184 6445
imp 6478 89
all 6479
imp 6480 89
+ 6450 17
= 785 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
* 656 785
s 6490
= 7 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 5
= 818 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
* 656 266
s 6505
= 184 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 17
= 614 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
= 7 6506
imp 6520 89
all 6521
imp 6522 89
+ 6511 5
= 614 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
imp 6531 119
imp 6519 6532
* 658 614
s 6534
= 184 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 17
= 785 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
= 7 6535
imp 6549 89
all 6550
imp 6551 89
+ 6540 5
= 785 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 6560 119
imp 6548 6561
all 6562
* 398 785
s 6564
= 184 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 17
= 818 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
= 7 6565
imp 6579 89
all 6580
imp 6581 89
+ 6570 5
= 818 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
imp 6590 119
imp 6578 6591
all 6592
all 6593
= 1154 558
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 556 6599
imp 6600 89
= 1154 712
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 711 6606
imp 6607 89
imp 6608 119
imp 6601 6609
all 6610
all 6611
all 6612
spec 725 464 1381
spec 6613 142 6614
spec 6594 17 6615
spec 6563 1 6616
spec 6533 5 6617
= 760 142
imp 6619 89
all 6620
imp 6621 89
= 657 464
imp 6623 89
all 6624
imp 6625 89
imp 6504 6531
imp 6626 6627
imp 778 5736
all 6629
spec 6630 17 1381
spec 6628 1 6631
mp 6622 6632 1381
mp 6458 6633 1381
mp 4620 6618 6634
mp 4837 6635 1381
subst 6504 1 5 6636 1381
mp 6489 1381 6637
intro 6638
gen 6639
mp 6460 6477 6640
intro 6641
dne 6642
intro 6643
intro 6644
intro 6645
gen 6646
gen 6647
gen 6648
gen 6649
gen 6650
gen 6651
gen 6652
mp 852 6443 6653
intro 6654
imp 463 383
imp 344 6656
all 6657
+ 2419 1
= 6659 5
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
imp 344 6667
imp 6668 89
imp 6669 89
all 6670
+ 266 127
+ 6672 1
= 6673 5
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 386 6678
imp 6679 89
imp 6680 89
imp 344 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
spec 396 128 1381
spec 6686 5 6687
imp 827 265
imp 1007 6689
all 6690
all 6691
imp 6692 89
imp 1081 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 794 745
imp 778 6702
all 6703
all 6704
imp 6705 89
all 6706
= 8 464
imp 6708 89
all 6709
imp 6710 89
imp 6711 383
imp 344 6712
all 6713
imp 827 745
imp 1007 6715
all 6716
all 6717
imp 6718 89
all 6719
imp 6720 89
imp 3523 6721
imp 6714 6722
imp 344 6723
= 3471 5
imp 6725 89
all 6726
imp 6727 89
imp 5735 745
imp 607 6729
all 6730
all 6731
imp 6732 89
all 6733
imp 6734 89
imp 6728 6735
imp 386 6736
imp 344 6737
all 6738
= 1543 616
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 613 6744
imp 6745 89
imp 6746 745
imp 607 6747
all 6748
all 6749
imp 6750 89
all 6751
imp 6752 89
imp 4704 6753
imp 386 6754
imp 344 6755
all 6756
all 6757
spec 758 142 1381
spec 6758 127 6759
spec 6739 17 6760
spec 6724 1 6761
mp 344 6762 1381
mp 6658 6763 1381
= 2194 2419
imp 6765 89
all 6766
imp 6767 89
= 3366 6672
imp 6769 89
all 6770
imp 6771 89
imp 6677 3523
imp 6772 6773
= 3471 17
imp 6775 89
all 6776
imp 6777 89
imp 123 6728
imp 6778 6779
all 6780
spec 140 142 1381
spec 6781 3316 6782
spec 6774 1 6783
= 3316 3316
spec 6766 5 1381
refl 3316
law 6787
mp 6785 6786 6788
intro 6789
mp 6768 6784 6790
mp 6663 6791 1381
mp 2202 6764 6792
imp 5735 265
imp 1218 6794
all 6795
all 6796
imp 6797 89
imp 2773 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
* 658 127
s 6807
= 657 6808
imp 6809 89
all 6810
imp 6811 89
* 1 6808
+ 6813 142
= 5 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6812 6819
imp 6820 89
= 142 5304
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 5302 6826
imp 6827 89
= 127 5304
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 5302 6833
imp 6834 89
imp 6828 6835
imp 1007 6836
all 6837
all 6838
imp 6839 89
imp 6821 6840
imp 6841 89
imp 6842 89
all 6843
imp 6711 274
imp 344 6845
all 6846
= 8 266
imp 6848 89
all 6849
imp 6850 89
imp 6851 593
imp 344 6852
all 6853
* 884 142
s 6855
= 184 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 17
= 5 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
= 464 616
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 613 6874
imp 6875 89
imp 6876 630
imp 1218 6877
all 6878
all 6879
imp 6880 89
imp 6869 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 379 6886
imp 6854 6887
imp 589 6888
imp 379 468
imp 344 6890
all 6891
= 5 4830
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 4829 6897
imp 6898 89
= 266 787
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 784 6904
imp 6905 89
= 127 787
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 784 6911
imp 6912 89
imp 6906 6913
imp 607 6914
all 6915
all 6916
imp 6917 89
imp 6899 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 463 6923
imp 6892 6924
imp 459 6925
all 6926
spec 646 1 1381
spec 645 5 6928
spec 6927 127 6929
spec 6889 17 6930
mp 340 6931 1381
mp 6847 6932 1381
= 6673 17
imp 6934 89
all 6935
imp 6936 89
= 128 6672
imp 6938 89
all 6939
imp 6940 89
+ 614 142
= 143 6942
imp 6943 89
all 6944
imp 6945 89
+ 6942 1
= 6947 5
imp 6948 89
all 6949
imp 6950 89
imp 6951 730
imp 6946 6952
spec 2205 2419 2206
spec 6953 5 6954
+ 17 464
= 6956 2419
spec 6939 464 1381
spec 3378 464 3379
mp 6957 6958 6959
intro 6960
mp 6941 6955 6961
mp 6937 6962 1381
mp 132 6933 6963
= 4887 2438
imp 6965 89
all 6966
imp 6967 89
+ 2443 266
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
imp 5758 265
imp 2432 6977
all 6978
all 6979
imp 6980 89
imp 6976 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
spec 6987 1 1381
imp 827 6835
imp 1007 6991
all 6992
all 6993
imp 6994 89
imp 6821 6995
imp 6996 89
spec 6801 17 1381
mp 6821 1381 1381
= 464 5632
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 5630 7004
imp 7005 89
= 142 5632
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 5630 7011
imp 7012 89
imp 7006 7013
imp 4699 7014
= 464 787
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 784 7020
imp 7021 89
imp 6906 7022
imp 2432 7023
all 7024
spec 7025 5 1381
spec 7015 1 7026
mp 1007 7027 1381
* 398 818
s 7029
= 7 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 5
= 1154 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
imp 7043 7006
imp 4699 7044
imp 5758 6906
imp 2432 7046
all 7047
spec 7048 5 1381
spec 7045 1 7049
mp 1007 7050 1381
mp 827 7051 1381
mp 6828 7028 7052
intro 7053
intro 7054
gen 7055
gen 7056
mp 6994 6999 7057
intro 7058
mp 6997 6998 7059
intro 7060
mp 6803 6990 7061
intro 7062
intro 7063
mp 6839 1381 1381
intro 7065
intro 7066
mp 6841 1381 7067
intro 7068
dne 7069
mp 6839 7064 7070
intro 7071
intro 6999
intro 7073
mp 6841 1381 7074
intro 7075
dne 7076
mp 6821 7072 7077
intro 7078
mp 6842 7079 1381
mp 6989 1381 7080
intro 7081
gen 7082
mp 6844 6964 7083
intro 7084
dne 7085
mp 6806 1381 7086
intro 7087
gen 7088
mp 6707 6793 7089
intro 7090
dne 7091
intro 7092
mp 6663 1381 1381
intro 7094
intro 7095
mp 6665 1381 7096
intro 7097
dne 7098
mp 6663 7093 7099
intro 7100
mp 6658 1381 1381
intro 7102
intro 7103
mp 6665 1381 7104
intro 7105
dne 7106
mp 6658 7101 7107
intro 7108
mp 6666 1381 1381
intro 7110
intro 7111
mp 6668 1381 7112
intro 7113
dne 7114
mp 6666 7109 7115
intro 7116
mp 344 1381 1381
intro 7118
intro 7119
mp 6668 1381 7120
intro 7121
dne 7122
mp 344 7117 7123
intro 7124
mp 6669 7125 1381
mp 6701 1381 7126
intro 7127
gen 7128
mp 6671 6688 7129
intro 7130
dne 7131
gen 7132
gen 7133
gen 7134
gen 7135
mp 811 6655 7136
intro 7137
= 184 142
imp 7139 89
all 7140
imp 7141 89
imp 794 6835
imp 7142 7143
all 7144
all 7145
imp 7146 89
all 7147
imp 7148 89
imp 379 7149
all 7150
= 25 17
imp 7152 89
all 7153
imp 7154 89
spec 7150 5 1381
spec 107 5 1381
mp 7155 7156 7157
intro 7158
= 184 656
imp 7160 89
all 7161
imp 7162 89
imp 7163 7143
all 7164
all 7165
imp 7166 89
all 7167
imp 7168 89
imp 519 7169
imp 7150 7170
all 7171
= 2 17
imp 7173 89
all 7174
imp 7175 89
imp 250 746
all 7177
all 7178
imp 7179 89
all 7180
imp 7181 89
imp 7176 7182
ind 7150
= 0 258
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 256 7189
imp 7190 89
imp 5311 7191
imp 250 7192
all 7193
all 7194
spec 7180 0 1381
= 184 17
imp 7197 89
all 7198
imp 7199 89
spec 196 5 1381
= 760 0
imp 7202 89
all 7203
imp 7204 89
imp 112 3551
imp 7205 7206
spec 4717 0 4718
spec 7207 5 7208
mp 250 7209 1381
spec 112 5 1381
mp 7176 7210 7211
mp 7200 7201 7212
intro 7213
dne 7214
intro 7215
intro 7216
gen 7217
gen 7218
mp 7195 7196 7219
intro 7220
intro 7221
mp 7183 7184 7222
mp 379 1381 1381
= 184 658
imp 7225 89
all 7226
imp 7227 89
imp 827 630
imp 7228 7229
all 7230
all 7231
imp 7232 89
all 7233
imp 7234 89
imp 5639 89
all 7236
imp 794 89
all 7238
imp 7239 89
= 818 258
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 256 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
all 7250
spec 435 464 1381
spec 7251 142 7252
spec 7240 5 7253
imp 5735 6913
imp 888 7255
all 7256
all 7257
imp 7258 89
all 7259
imp 7260 89
* 656 464
s 7262
= 184 7263
imp 7264 89
all 7265
imp 7266 89
* 1 7263
+ 7268 17
= 5 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
imp 7022 6913
imp 778 7277
all 7278
all 7279
imp 7280 89
imp 7276 7281
imp 7282 89
imp 7283 89
all 7284
= 231 464
imp 7286 89
all 7287
imp 7288 89
imp 6711 270
imp 344 7290
all 7291
* 658 266
s 7293
= 184 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 17
= 5 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 266 820
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 817 7312
imp 7313 89
= 127 820
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 817 7319
imp 7320 89
imp 7314 7321
imp 1007 7322
all 7323
all 7324
imp 7325 89
imp 7307 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 6711 7331
imp 7292 7332
imp 7289 7333
= 231 266
imp 7335 89
all 7336
imp 7337 89
imp 379 964
imp 344 7339
all 7340
= 5 6482
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 6481 7346
imp 7347 89
= 614 5728
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 5726 7353
imp 7354 89
= 127 5728
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 5726 7360
imp 7361 89
imp 7355 7362
imp 607 7363
all 7364
all 7365
imp 7366 89
imp 7348 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 6851 7372
imp 7341 7373
imp 7338 7374
all 7375
= 785 616
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 613 7381
imp 7382 89
imp 7383 630
imp 607 7384
all 7385
all 7386
imp 7387 89
imp 603 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 379 7393
imp 596 7394
imp 589 7395
all 7396
all 7397
spec 646 5 1381
spec 7398 127 7399
spec 7376 17 7400
spec 7334 1 7401
mp 459 7402 1381
= 8 614
imp 7404 89
all 7405
imp 7406 89
imp 7407 270
imp 344 7408
spec 7409 1 1381
mp 344 7410 1381
= 143 266
imp 7412 89
all 7413
imp 7414 89
= 25 464
imp 7416 89
all 7417
imp 7418 89
imp 2202 123
imp 7419 7420
spec 139 127 3435
spec 7421 464 7422
mp 463 7423 1381
mp 7415 7424 1381
mp 6851 7411 7425
intro 7426
intro 7427
gen 7428
mp 471 7403 7429
= 3471 142
imp 7431 89
all 7432
imp 7433 89
imp 4704 123
imp 5897 7435
spec 139 266 3435
spec 7436 127 7437
* 656 614
s 7439
= 7 7440
imp 7441 89
all 7442
imp 7443 89
* 1 7440
+ 7445 5
= 785 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7444 7451
imp 7452 89
= 8 785
imp 7454 89
all 7455
imp 7456 89
imp 7453 7457
= 8 818
imp 7459 89
all 7460
imp 7461 89
imp 827 7462
all 7463
= 8 1154
imp 7465 89
all 7466
imp 7467 89
imp 6470 7468
all 7469
all 7470
spec 651 266 1381
spec 7471 464 7472
spec 7464 17 7473
spec 7458 1 7474
mp 5639 7475 1381
mp 7407 7438 7476
mp 7434 7477 1381
mp 463 7430 7478
imp 5758 7321
imp 1104 7480
all 7481
all 7482
imp 7483 89
all 7484
imp 7485 89
spec 7484 1 1381
= 5 464
imp 7488 89
= 760 614
imp 7490 89
all 7491
imp 7492 89
= 266 6583
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 6582 7498
imp 7499 89
= 142 6583
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 6582 7505
imp 7506 89
imp 7500 7507
imp 7493 7508
= 464 5728
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 5726 7514
imp 7515 89
imp 7355 7516
imp 1218 7517
all 7518
spec 7519 5 1381
spec 7509 1 7520
mp 778 7521 1381
* 398 1154
s 7523
= 7 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 5
= 1543 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
imp 7537 7500
imp 7493 7538
imp 5782 7355
imp 1218 7540
all 7541
spec 7542 5 1381
spec 7539 1 7543
mp 778 7544 1381
mp 5735 7545 1381
mp 7022 7522 7546
intro 7547
= 25 266
imp 7549 89
all 7550
imp 7551 89
spec 5900 464 5901
spec 5907 464 5908
mp 888 7554 1381
mp 7552 7553 7555
mp 7489 7556 1381
mp 778 7548 7557
mp 6913 1381 7558
intro 7559
* 6 785
s 7561
= 184 7562
imp 7563 89
all 7564
imp 7565 89
* 1 7562
+ 7567 17
= 142 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7566 7573
imp 7574 89
subst 1769 5 464 1381 1771
* 884 818
s 7577
= 7 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 5
= 1154 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
* 1100 785
s 7592
= 7 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 5
= 142 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
= 657 7578
imp 7607 89
all 7608
imp 7609 89
+ 7583 142
= 1154 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
* 1100 1154
s 7619
= 2436 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 464
= 1543 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
= 7 7620
imp 7634 89
all 7635
imp 7636 89
+ 7625 5
= 1543 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 4224
imp 7633 7646
* 2471 1543
s 7648
= 184 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 17
= 2314 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
= 7 7649
imp 7663 89
all 7664
imp 7665 89
+ 7654 5
= 2314 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 119
imp 7662 7675
all 7676
* 398 2314
s 7678
= 184 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 2373 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
= 7 7679
imp 7693 89
all 7694
imp 7695 89
+ 7684 5
= 2373 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 7704 119
imp 7692 7705
all 7706
all 7707
= 2504 558
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 556 7713
imp 7714 89
= 2504 712
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 711 7720
imp 7721 89
imp 7722 119
imp 7715 7723
all 7724
all 7725
all 7726
spec 725 818 1381
spec 7727 785 7728
spec 7708 464 7729
spec 7677 127 7730
spec 7647 1 7731
mp 7618 7732 1381
mp 7591 7733 1381
subst 7606 127 1 7734 1381
intro 7735
* 6 1154
s 7737
= 184 7738
imp 7739 89
all 7740
imp 7741 89
* 1 7738
+ 7743 17
= 1543 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7742 7749
imp 7750 89
= 1 266
refl 464
law 7753
subst 7752 464 5 7576 7754
subst 7751 5 464 7755 1381
mp 7591 7736 7756
subst 7575 464 5 7576 7757
mp 6913 1381 7758
intro 7759
mp 7489 7560 7760
intro 7761
dne 7762
intro 7763
intro 7764
gen 7765
gen 7766
mp 7258 7487 7767
intro 7768
intro 7769
mp 7280 1381 1381
intro 7771
intro 7772
mp 7282 1381 7773
intro 7774
dne 7775
mp 7280 7770 7776
intro 7777
mp 7276 1381 1381
intro 7779
intro 7780
mp 7282 1381 7781
intro 7782
dne 7783
mp 7276 7778 7784
intro 7785
mp 7283 7786 1381
mp 7486 1381 7787
intro 7788
gen 7789
mp 7285 7479 7790
intro 7791
dne 7792
mp 7261 1381 7793
intro 7794
gen 7795
mp 7237 7254 7796
intro 7797
dne 7798
mp 7235 1381 7799
intro 7800
gen 7801
mp 7148 7224 7802
intro 7803
dne 7804
intro 7805
= 25 183
imp 7807 89
all 7808
imp 7809 89
imp 201 123
imp 7810 7811
spec 139 208 3435
spec 7812 17 7813
mp 117 7814 3531
mp 519 7815 1381
mp 379 7806 7816
intro 7817
intro 7818
gen 7819
mp 7172 7223 7820
mp 7151 7159 7821
intro 7822
intro 7823
intro 7824
gen 7825
gen 7826
gen 7827
gen 7828
mp 759 7138 7829
intro 7830
+ 566 5
= 7832 464
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 711 7837
imp 7838 89
+ 566 17
= 7840 464
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 556 7845
imp 7846 89
= 760 7263
imp 7848 89
all 7849
imp 7850 89
* 7263 1
+ 7852 127
= 7853 266
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7851 7858
imp 7859 89
= 7 7263
imp 7861 89
all 7862
imp 7863 89
+ 7852 5
= 7865 266
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7872 2098
imp 7860 7873
* 7294 1
+ 7875 17
= 7876 614
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7298 7881
imp 7882 89
= 7 7294
imp 7884 89
all 7885
imp 7886 89
+ 7875 5
= 7888 614
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7887 7893
imp 7894 89
imp 7895 119
imp 7883 7896
all 7897
= 682 785
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 681 7903
imp 7904 89
= 404 785
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 402 7910
imp 7911 89
imp 7912 119
imp 7905 7913
all 7914
all 7915
spec 701 142 1381
spec 7916 251 7917
spec 7898 5 7918
spec 7874 1 7919
+ 7268 5
= 266 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7864 7926
imp 7927 89
imp 7928 7872
* 609 1
+ 7930 5
= 7931 614
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 613 7936
imp 7937 89
imp 623 7938
all 7939
= 785 258
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 256 7945
imp 7946 89
= 418 785
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 256 7952
imp 7953 89
imp 7947 7954
all 7955
all 7956
spec 706 142 1381
spec 7957 127 7958
spec 7940 17 7959
spec 7929 5 7960
mp 565 7961 1381
mp 7847 7920 7962
spec 7929 1 7960
mp 719 7964 1381
mp 7839 7963 7965
intro 7966
intro 7967
gen 7968
gen 7969
gen 7970
gen 7971
gen 7972
mp 726 7831 7973
intro 7974
mp 256 1381 1381
intro 7976
intro 7977
mp 264 1381 7978
intro 7979
dne 7980
mp 256 1381 7981
mp 262 1381 1381
intro 7983
intro 7984
mp 264 1381 7985
intro 7986
dne 7987
spec 7842 1 1381
* 524 5
+ 7990 17
= 7991 1
= 1 464
refl 142
law 7994
subst 7993 142 258 1381 7995
= 7991 42
= 566 557
spec 66 252 1381
spec 7998 1 7999
refl 418
law 8001
subst 7997 417 257 8000 8002
subst 7992 258 142 7996 8003
mp 419 7989 8004
intro 8005
mp 7844 1381 8006
intro 8007
gen 8008
mp 261 7988 8009
intro 8010
dne 8011
mp 422 7982 8012
intro 8013
intro 8014
gen 8015
gen 8016
gen 8017
gen 8018
mp 707 7975 8019
intro 8020
imp 668 89
all 8022
+ 663 17
= 664 8024
= 3611 3377
= 142 127
imp 8026 8027
= 3306 13
= 464 5
imp 8029 8030
all 8031
spec 46 127 1381
spec 8032 17 8033
spec 8028 663 8034
+ 4443 142
= 8036 1
= 266 1
* 658 1
+ 8039 127
+ 4443 127
= 8040 8041
= 760 658
imp 8043 89
all 8044
imp 8045 89
= 657 884
imp 8047 89
all 8048
imp 8049 89
+ 1024 127
= 8051 266
+ 8039 142
= 8053 266
imp 8054 219
imp 8052 8055
imp 8050 8056
= 2436 1100
imp 8058 89
all 8059
imp 8060 89
+ 1222 142
= 8062 614
* 884 1
+ 8064 464
= 8065 614
imp 8066 219
imp 8063 8067
imp 8061 8068
all 8069
= 4887 2471
imp 8071 89
all 8072
imp 8073 89
+ 2437 464
= 8075 785
* 1100 1
+ 8077 17
= 8078 785
imp 8079 219
imp 8076 8080
imp 8074 8081
all 8082
all 8083
= 657 3845
imp 8085 89
all 8086
imp 8087 89
+ 2472 127
= 8089 818
* 2471 1
+ 8091 17
= 8092 818
imp 8093 219
imp 8090 8094
imp 8088 8095
all 8096
all 8097
all 8098
= 664 1154
= 667 1154
imp 8101 219
imp 8100 8102
imp 662 8103
all 8104
all 8105
all 8106
all 8107
spec 676 464 1381
spec 8108 142 8109
spec 8099 17 8110
spec 8084 127 8111
spec 8070 1 8112
spec 8057 5 8113
mp 8046 8114 1381
mp 668 8115 1381
mp 665 8116 1381
mp 123 2102 8117
= 2436 884
imp 8119 89
all 8120
imp 8121 89
= 8036 266
= 8040 266
imp 8124 379
imp 8123 8125
imp 8122 8126
= 4887 1100
imp 8128 89
all 8129
imp 8130 89
+ 1222 464
= 8132 614
+ 8064 142
= 8134 614
imp 8135 219
imp 8133 8136
imp 8131 8137
all 8138
= 6004 2471
imp 8140 89
all 8141
imp 8142 89
+ 2437 266
= 8144 785
imp 8145 8080
imp 8143 8146
all 8147
all 8148
spec 8099 127 8110
spec 8149 17 8150
spec 8139 5 8151
spec 8127 1 8152
mp 662 8153 1381
mp 665 8154 1381
mp 668 8155 1381
mp 219 8118 8156
subst 1769 5 1 8157 1771
subst 1138 1 5 8158 1861
refl 8024
law 8160
subst 8042 5 1 8159 8161
= 1 8051
refl 667
law 8164
subst 8163 667 464 1381 8165
subst 8038 667 8024 8162 8166
subst 8037 464 8024 8167 1381
mp 8025 8035 8168
mp 4223 1381 8169
intro 8170
gen 8171
mp 8023 1381 8172
intro 8173
dne 8174
mp 37 1381 8175
intro 8176
gen 8177
mp 685 1381 8178
intro 8179
dne 8180
intro 8181
mp 693 1381 1381
intro 8183
intro 8184
mp 695 1381 8185
intro 8186
dne 8187
mp 693 8182 8188
intro 8189
mp 402 1381 1381
intro 8191
intro 8192
mp 695 1381 8193
intro 8194
dne 8195
mp 402 8190 8196
intro 8197
mp 696 8198 1381
intro 8199
mp 686 1381 1381
intro 8201
intro 8202
mp 688 1381 8203
intro 8204
dne 8205
mp 686 8200 8206
intro 8207
mp 681 1381 1381
intro 8209
intro 8210
mp 688 1381 8211
intro 8212
dne 8213
mp 681 8208 8214
intro 8215
mp 689 8216 1381
intro 8217
intro 8218
gen 8219
gen 8220
gen 8221
gen 8222
mp 702 8021 8223
intro 8224
s 8036
+ 8226 1
= 8227 8036
imp 8228 89
all 8229
imp 8230 89
spec 196 664 1381
+ 8051 1
= 8233 8036
imp 8234 89
all 8235
imp 8236 89
= 8227 8051
imp 8238 89
all 8239
imp 8240 89
+ 4892 464
s 8242
+ 8243 1
* 884 17
+ 8245 142
= 8244 8246
imp 8247 89
all 8248
imp 8249 89
+ 8246 1
= 8251 5
imp 8252 89
all 8253
imp 8254 89
= 8244 5
imp 8256 89
all 8257
imp 8258 89
imp 8255 8259
imp 8250 8260
* 1100 142
+ 8262 266
s 8263
+ 8264 1
= 8265 17
imp 8266 89
all 8267
imp 8268 89
= 8265 5
imp 8270 89
all 8271
imp 8272 89
imp 123 8273
imp 8269 8274
all 8275
s 664
spec 140 8277 1381
spec 8276 667 8278
spec 8261 664 8279
+ 4443 658
+ 8281 1
= 8282 8051
imp 8283 89
all 8284
imp 8285 89
= 8227 8281
imp 8287 89
all 8288
imp 8289 89
+ 4892 884
= 8244 8291
imp 8292 89
all 8293
imp 8294 89
+ 8291 1
= 8296 5
imp 8297 89
all 8298
imp 8299 89
imp 8300 8259
imp 8295 8301
+ 663 656
spec 8276 8303 8278
spec 8302 667 8304
+ 4443 656
+ 8306 1
= 8307 8281
imp 8308 89
all 8309
imp 8310 89
= 8227 8306
imp 8312 89
all 8313
imp 8314 89
+ 4892 658
= 8244 8316
imp 8317 89
all 8318
imp 8319 89
+ 8316 1
= 8321 5
imp 8322 89
all 8323
imp 8324 89
imp 8325 8259
imp 8320 8326
+ 663 398
spec 8276 8328 8278
spec 8327 8303 8329
= 8277 8328
= 8226 1
imp 8332 8259
spec 125 8277 1381
spec 8333 8328 8334
= 1 8306
addS 663 127
law 8337
refl 8328
law 8339
subst 8336 8328 8277 8338 8340
mp 8331 8335 8341
mp 8315 8330 8342
+ 4443 1
= 8344 4443
imp 8345 89
all 8346
imp 8347 89
+ 4892 1
= 8349 4892
imp 8350 89
all 8351
imp 8352 89
= 2436 5
imp 8354 89
all 8355
imp 8356 89
+ 4892 5
= 8321 8358
imp 8359 89
all 8360
imp 8361 89
imp 8357 8362
imp 8353 8363
+ 8262 1
= 8365 8262
imp 8366 89
all 8367
imp 8368 89
+ 8262 17
+ 8370 1
+ 8262 5
= 8371 8372
imp 8373 89
all 8374
imp 8375 89
imp 123 8376
imp 8369 8377
all 8378
+ 6118 1
= 8380 127
imp 8381 89
all 8382
imp 8383 89
+ 6118 17
+ 8385 1
= 8386 150
imp 8387 89
all 8388
imp 8389 89
imp 123 8390
imp 8384 8391
all 8392
all 8393
spec 159 663 1381
spec 8394 663 8395
spec 8379 398 8396
spec 8364 656 8397
spec 107 663 1381
mp 8348 8398 8399
mp 662 8400 1381
mp 8311 8343 8401
mp 8290 8305 8402
+ 1024 1
= 8404 8051
imp 8405 89
all 8406
imp 8407 89
= 8282 1024
imp 8409 89
all 8410
imp 8411 89
= 8296 8245
imp 8413 89
all 8414
imp 8415 89
+ 8245 1
= 8417 5
imp 8418 89
all 8419
imp 8420 89
imp 8421 8300
imp 8416 8422
+ 8262 1100
+ 8424 1
= 8425 17
imp 8426 89
all 8427
imp 8428 89
= 8425 5
imp 8430 89
all 8431
imp 8432 89
imp 123 8433
imp 8429 8434
all 8435
spec 140 8303 1381
spec 8436 666 8437
spec 8423 667 8438
* 658 183
+ 8440 1
= 8441 1024
imp 8442 89
all 8443
imp 8444 89
= 8282 8440
imp 8446 89
all 8447
imp 8448 89
* 884 398
= 8296 8450
imp 8451 89
all 8452
imp 8453 89
+ 8450 1
= 8455 5
imp 8456 89
all 8457
imp 8458 89
imp 8459 8300
imp 8454 8460
* 656 6
spec 8436 8462 8437
spec 8461 666 8463
= 8303 8462
= 8281 1
imp 8466 8300
spec 125 8303 1381
spec 8467 8462 8468
= 1 8440
mulS 656 5
law 8471
refl 8462
law 8473
subst 8470 8462 8303 8472 8474
mp 8465 8469 8475
mp 8449 8464 8476
= 8455 1222
imp 8478 89
all 8479
imp 8480 89
imp 3551 8481
imp 4891 8482
= 6004 1100
imp 8484 89
all 8485
imp 8486 89
* 1100 17
+ 8488 1
= 8489 2437
imp 8490 89
all 8491
imp 8492 89
imp 123 8493
imp 8487 8494
all 8495
= 6017 127
imp 8497 89
all 8498
imp 8499 89
* 2471 17
+ 8501 1
= 8502 163
imp 8503 89
all 8504
imp 8505 89
imp 123 8506
imp 8500 8507
all 8508
all 8509
spec 172 656 1381
spec 8510 656 8511
spec 8496 6 8512
spec 8483 1 8513
mp 4886 8514 4930
mp 201 8515 1381
mp 8445 8477 8516
mp 8412 8439 8517
= 667 667
spec 8406 17 1381
mp 8519 8520 8165
intro 8521
mp 8408 8518 8522
mp 8286 8403 8523
mp 8241 8280 8524
= 667 664
= 8051 1
imp 8527 8255
spec 125 667 1381
spec 8528 664 8529
= 1 8036
refl 664
law 8532
subst 8531 664 464 1381 8533
subst 8527 464 664 8534 1381
mp 8526 8530 8535
mp 8237 8525 8536
mp 8231 8232 8537
intro 8538
imp 219 89
spec 654 1 1381
spec 653 5 8541
mp 8540 8542 1381
mp 201 8539 8543
intro 8544
dne 8545
intro 8546
intro 8547
intro 8548
gen 8549
gen 8550
gen 8551
gen 8552
gen 8553
gen 8554
mp 677 8225 8555
intro 8556
imp 1138 89
spec 225 1 1381
spec 224 5 8559
imp 387 379
spec 221 5 1381
spec 8561 1 8562
mp 215 8563 1381
mp 219 8560 8564
subst 1138 1 5 1381 1861
mp 119 2761 8566
mp 123 1381 8567
intro 8568
mp 8558 8565 8569
intro 8570
gen 8571
gen 8572
mp 655 8557 8573
intro 8574
+ 5 257
= 8576 142
spec 7417 257 1381
* 5 524
+ 17 8579
= 8580 1
= 25 42
spec 15 5 1381
spec 8582 257 8583
subst 8581 258 142 7996 8584
mp 8577 8578 8585
intro 8586
mp 7419 1381 8587
intro 8588
gen 8589
mp 261 7988 8590
intro 8591
dne 8592
intro 8593
gen 8594
gen 8595
gen 8596
gen 8597
mp 652 8575 8598
intro 8599
= 7 142
imp 8601 89
all 8602
imp 8603 89
* 6 464
s 8605
* 8606 1
* 7263 17
s 8608
= 8607 8609
imp 8610 89
all 8611
imp 8612 89
imp 8604 8613
all 8614
imp 8615 89
all 8616
imp 219 468
imp 344 8618
all 8619
* 6 266
s 8621
* 8622 1
* 5626 17
s 8624
= 8623 8625
imp 8626 89
all 8627
imp 8628 89
imp 519 8629
all 8630
imp 8631 89
all 8632
imp 8633 89
imp 8620 8634
imp 459 8635
spec 538 17 1381
spec 8636 5 8637
mp 589 8638 1381
mp 596 8639 1381
+ 7268 127
= 5 8641
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 7851 8646
imp 8647 89
imp 794 6913
imp 778 8649
all 8650
all 8651
imp 8652 89
imp 8648 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
s 7990
* 523 464
+ 8660 17
* 8659 8661
+ 464 8662
= 8663 558
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 556 8668
imp 8669 89
* 7294 127
s 8671
* 7293 614
+ 8673 142
* 8672 8674
+ 614 8675
= 8676 616
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 613 8681
imp 8682 89
imp 623 8683
imp 607 8684
all 8685
all 8686
imp 8687 89
imp 8670 8688
imp 8689 89
s 417
* 251 142
+ 8692 5
* 8691 8693
+ 142 8694
spec 8656 8695 1381
= 25 523
imp 8697 89
all 8698
imp 8699 89
imp 136 5906
spec 190 5 1381
spec 8701 251 8702
= 143 523
imp 8704 89
all 8705
imp 8706 89
= 25 142
imp 8708 89
all 8709
imp 8710 89
= 128 464
imp 8712 89
all 8713
imp 8714 89
imp 2202 136
imp 8715 8716
imp 123 730
imp 2983 8718
all 8719
spec 140 5 1381
spec 8720 127 8721
spec 8717 251 8722
mp 8711 8723 1381
+ 5510 1
= 8725 523
imp 8726 89
all 8727
imp 8728 89
= 143 5510
imp 8730 89
all 8731
imp 8732 89
* 51 464
= 2194 8734
imp 8735 89
all 8736
imp 8737 89
+ 8734 1
= 8739 5
imp 8740 89
all 8741
imp 8742 89
imp 8743 2202
imp 8738 8744
spec 3526 5045 3527
spec 8745 251 8746
= 127 5045
imp 4224 2202
spec 125 127 1381
spec 8749 5045 8750
= 1 5510
spec 56 127 1381
refl 5045
law 8754
subst 8752 5045 127 8753 8755
mp 8748 8751 8756
mp 8733 8747 8757
= 231 398
imp 8759 89
all 8760
imp 8761 89
= 231 656
imp 8763 89
all 8764
imp 8765 89
= 8739 663
imp 8767 89
all 8768
imp 8769 89
imp 2202 8770
imp 8766 8771
= 231 658
imp 8773 89
all 8774
imp 8775 89
+ 4546 1
= 8777 1024
imp 8778 89
all 8779
imp 8780 89
imp 123 8781
imp 8776 8782
all 8783
= 8777 163
imp 8785 89
all 8786
imp 8787 89
imp 123 8788
imp 589 8789
all 8790
all 8791
spec 172 51 1381
spec 8792 183 8793
spec 8784 127 8794
spec 8772 127 8795
spec 335 17 1381
mp 8762 8796 8797
mp 3446 8798 3490
mp 8729 8758 8799
mp 8707 8724 8800
mp 8700 8703 8801
mp 556 1381 8802
* 1 8693
+ 8804 142
* 8805 252
+ 8806 5
= 8695 8807
spec 8665 8805 1381
s 566
* 8810 8661
+ 464 8811
* 1 8661
+ 8813 464
* 8814 524
+ 8815 17
= 8812 8816
s 7852
* 7262 266
+ 8819 5
* 8818 8820
+ 266 8821
* 1 8820
+ 8823 266
* 8824 7263
+ 8825 5
= 8822 8826
all 8827
s 7875
* 7293 17
+ 8830 5
* 8829 8831
+ 17 8832
* 1 8831
+ 8834 17
* 8835 7294
+ 8836 5
= 8833 8837
all 8838
all 8839
spec 551 251 1381
spec 8840 142 8841
spec 8828 5 8842
spec 8817 1 8843
mp 8808 8809 8844
intro 8845
mp 8667 8803 8846
intro 8847
mp 8670 1381 8848
= 7930 8675
imp 8850 89
all 8851
imp 8852 89
* 6445 1
= 8854 5
imp 8855 89
all 8856
imp 8857 89
+ 785 5
= 8859 6482
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 6481 8864
imp 8865 89
imp 8858 8866
imp 6489 8867
+ 8819 127
* 8609 8869
= 184 6491
imp 8871 89
all 8872
imp 8873 89
+ 6496 17
= 818 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8874 8880
imp 8881 89
* 6491 1
= 8883 5
imp 8884 89
all 8885
imp 8886 89
+ 818 5
= 8888 8875
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8874 8893
imp 8894 89
imp 8887 8895
imp 8882 8896
all 8897
= 184 7030
imp 8899 89
all 8900
imp 8901 89
+ 7035 17
= 1154 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
* 7030 1
= 8911 5
imp 8912 89
all 8913
imp 8914 89
+ 1154 5
= 8916 8903
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8902 8921
imp 8922 89
imp 8915 8923
imp 8910 8924
all 8925
all 8926
= 1543 558
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 556 8932
imp 8933 89
+ 1543 5
= 8935 558
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 556 8940
imp 8941 89
imp 570 8942
imp 8934 8943
all 8944
all 8945
all 8946
spec 584 266 1381
spec 8947 464 8948
spec 8927 5 8949
spec 8898 1 8950
spec 8868 8870 8951
mp 623 8952 1381
= 7930 8672
imp 8954 89
all 8955
imp 8956 89
* 884 614
s 8958
* 8959 142
s 8960
= 8854 8961
imp 8962 89
all 8963
imp 8964 89
* 8961 5
= 8854 8966
imp 8967 89
all 8968
imp 8969 89
imp 8965 8970
= 8883 17
imp 8972 89
all 8973
imp 8974 89
= 8883 69
imp 8976 89
all 8977
imp 8978 89
imp 8975 8979
all 8980
spec 364 8606 1381
spec 8981 8609 8982
spec 8971 8869 8983
= 7 266
imp 8985 89
all 8986
imp 8987 89
* 6 614
s 8989
* 8990 1
= 8991 8961
imp 8992 89
all 8993
imp 8994 89
imp 8988 8995
spec 8996 5 1381
mp 607 8997 1381
mp 8957 8984 8998
mp 8853 8953 8999
intro 9000
intro 9001
gen 9002
gen 9003
mp 8687 8849 9004
intro 9005
mp 8690 8696 9006
intro 9007
mp 8658 1381 9008
intro 9009
gen 9010
mp 8617 8640 9011
intro 9012
dne 9013
intro 9014
intro 9015
intro 9016
gen 9017
gen 9018
gen 9019
gen 9020
mp 647 8600 9021
intro 9022
mp 556 1381 1381
intro 9024
intro 9025
mp 564 1381 9026
intro 9027
dne 9028
mp 556 1381 9029
mp 562 1381 1381
intro 9031
intro 9032
mp 564 1381 9033
intro 9034
dne 9035
= 3461 8641
imp 9037 89
all 9038
imp 9039 89
= 7852 17
imp 9041 89
all 9042
+ 7299 142
= 2280 9044
imp 9045 89
all 9046
imp 9047 89
* 8 7263
+ 9049 127
= 3461 9050
spec 9046 8 1381
* 18 7294
+ 9053 142
= 3377 9054
* 5 7263
+ 9056 127
= 1 614
refl 266
law 9059
subst 9058 266 9057 1381 9060
* 17 7294
+ 9062 142
+ 9063 1
= 9064 9054
* 7294 5
= 1 9066
refl 7852
law 9068
subst 9067 7852 17 1381 9069
subst 4225 17 7852 9070 4234
+ 9063 9066
= 9072 1
* 142 464
* 1 9074
* 1 464
* 5 9074
* 5 464
+ 9078 127
+ 9077 9079
+ 5 9080
+ 9076 9081
+ 9075 9082
+ 1 9083
= 1 9054
= 9054 1
+ 9077 9078
+ 5 9087
+ 9076 9088
+ 9075 9089
+ 1 9090
+ 9091 127
* 464 266
* 5 9093
* 5 266
* 17 9093
* 17 266
+ 9096 9097
+ 17 9098
+ 9095 9099
+ 9094 9100
+ 5 9101
+ 9102 142
= 9103 1
+ 9090 127
+ 1 9105
+ 9101 142
+ 5 9107
= 9108 8
= 9107 1
+ 9089 127
+ 9075 9111
+ 9100 142
+ 9094 9113
+ 9094 1
= 9114 9115
= 9113 1
+ 9088 127
+ 9076 9118
+ 9099 142
+ 9095 9120
+ 9095 1
= 9121 9122
= 9120 1
+ 9087 127
+ 5 9125
+ 9098 142
+ 17 9127
= 9128 25
+ 9098 1
+ 9097 1
+ 9096 9131
= 9130 9132
* 266 614
* 127 9134
+ 9135 5
+ 9136 1
+ 9135 8
= 9137 9138
all 9139
spec 23 9077 1381
spec 9140 9078 9141
spec 9133 127 9142
refl 9126
law 9144
subst 9129 9125 9080 9143 9145
+ 9099 1
+ 17 9130
= 9147 9148
+ 127 8
= 174 9150
all 9151
spec 23 5 1381
spec 9152 9087 9153
spec 9149 127 9154
subst 9124 9126 9081 9146 9155
refl 9119
law 9157
subst 9123 9118 9081 9156 9158
+ 9100 1
+ 9095 9147
= 9160 9161
* 17 614
+ 9163 5
+ 9164 1
+ 9163 8
= 9165 9166
all 9167
spec 23 9076 1381
spec 9168 9088 9169
spec 9162 127 9170
subst 9117 9119 9082 9159 9171
refl 9112
law 9173
subst 9116 9111 9082 9172 9174
+ 9101 1
+ 9094 9160
= 9176 9177
* 17 9134
+ 9179 5
+ 9180 1
+ 9179 8
= 9181 9182
all 9183
spec 23 9075 1381
spec 9184 9089 9185
spec 9178 127 9186
subst 9110 9112 9083 9175 9187
refl 9106
law 9189
subst 9109 9105 9083 9188 9190
+ 9102 1
+ 5 9176
= 9192 9193
spec 23 1 1381
spec 22 9090 9195
spec 9194 127 9196
subst 9104 9106 9084 9191 9197
= 9054 3611
= 9053 1
+ 9074 464
+ 51 9201
* 13 9202
+ 5 17
+ 9093 266
+ 51 9205
* 9204 9206
= 9207 1
+ 9075 9076
+ 1 9209
+ 9210 9088
+ 9094 9095
+ 5 9212
+ 9213 9099
= 9214 1
+ 9209 9088
+ 1 9216
+ 9212 9099
+ 5 9218
= 9219 8
+ 9212 1
+ 9094 9122
= 9221 9222
spec 9184 9076 9185
spec 9223 9088 9224
refl 9217
law 9226
subst 9220 9216 9090 9225 9227
+ 9213 1
+ 5 9221
= 9229 9230
spec 22 9209 9195
spec 9231 9088 9232
subst 9215 9217 9091 9228 9233
* 1 9202
* 5 9202
+ 9235 9236
* 5 9206
* 17 9206
+ 9238 9239
= 9240 1
+ 9210 9236
+ 9213 9239
= 9243 9229
= 9239 1
* 5 51
* 5 9201
+ 9246 9247
* 17 51
* 17 9205
+ 9249 9250
= 9251 1
+ 5 9247
+ 17 9250
= 9254 25
+ 9093 1
* 17 9256
+ 9096 70
= 9257 9258
* 127 8
+ 163 353
= 9260 9261
all 9262
spec 74 5 1381
spec 9263 9074 9264
spec 9259 464 9265
refl 9253
law 9267
subst 9255 9247 9087 9266 9268
+ 1 9250
= 9251 9270
spec 53 5 1381
refl 9248
law 9273
subst 9271 9246 5 9272 9274
subst 9252 9253 9088 9269 9275
* 17 231
+ 9249 70
= 9277 9278
spec 9263 51 9264
spec 9279 9201 9280
subst 9245 9248 9088 9276 9281
refl 9242
law 9283
subst 9244 9236 9088 9282 9284
+ 1 9239
= 9240 9286
= 9238 1
* 1 9201
+ 52 9289
* 5 9205
+ 9246 9291
= 9292 1
+ 1 9289
+ 5 9291
= 9295 8
* 5 9256
+ 9094 59
= 9297 9298
spec 74 1 1381
spec 73 9074 9300
spec 9299 464 9301
refl 9294
law 9303
subst 9296 9289 9209 9302 9304
+ 1 9291
= 9292 9306
spec 53 1 1381
refl 9290
law 9309
subst 9307 52 1 9308 9310
subst 9293 9294 9210 9305 9311
* 5 231
+ 9246 59
= 9313 9314
spec 73 51 9300
spec 9315 9201 9316
subst 9288 9290 9210 9312 9317
refl 9237
law 9319
subst 9287 9235 9210 9318 9320
subst 9241 9242 9211 9285 9321
* 9204 1
+ 59 70
= 9323 9324
spec 80 1 1381
spec 79 5 9326
spec 9325 9202 9327
subst 9208 9237 9211 9322 9328
subst 9208 9211 9091 9234 9329
* 13 7263
* 9204 7294
= 9332 9323
= 7294 1
+ 9201 51
+ 9205 51
= 9336 1
+ 51 464
+ 9074 9338
+ 9093 231
+ 51 9256
= 9340 9341
+ 9134 8
+ 9134 1
+ 5 9344
= 9343 9345
all 9346
spec 34 9074 1381
spec 9347 51 9348
spec 9342 464 9349
+ 9074 3303
+ 266 51
+ 9093 9352
= 9353 9256
+ 1 266
= 3366 9355
spec 15 464 1381
spec 9356 51 9357
refl 9351
law 9359
subst 9354 3303 9338 9358 9360
+ 9205 1
+ 9093 3366
= 9362 9363
+ 9134 5
+ 9365 1
= 9366 9343
all 9367
spec 23 9074 1381
spec 9368 464 9369
spec 9364 51 9370
subst 9337 9351 9339 9361 9371
subst 9337 9339 9202 9350 9372
s 9201
= 1 9336
+ 9201 0
s 9376
+ 9205 0
s 9378
= 9379 208
add0 9201
law 9381
refl 9377
law 9383
subst 9380 9376 9201 9382 9384
addS 9201 0
law 9386
subst 9337 9377 9374 9385 9387
refl 9335
law 9389
subst 9375 9335 9374 9388 9390
= 7294 208
= 7293 1
* 3289 464
* 9338 266
= 9395 1
+ 464 9074
spec 9356 9074 9357
+ 8734 9074
* 51 266
+ 9400 9093
+ 1 9093
= 9401 9402
spec 56 464 1381
refl 9399
law 9405
subst 9403 8734 464 9404 9406
* 9338 1
* 464 1
+ 55 9409
= 9408 9410
+ 51 5
* 9412 1
+ 55 59
= 9413 9414
all 9415
spec 80 51 1381
spec 9416 142 9417
spec 9411 464 9418
subst 9396 9399 9397 9407 9419
subst 9396 9397 9201 9398 9420
* 1 266
= 7293 9422
= 658 1
= 1 3303
= 3303 1
+ 142 0
s 9427
= 2720 208
add0 142
law 9430
refl 9428
law 9432
subst 9429 9427 142 9431 9433
addS 142 0
law 9435
subst 9426 9428 656 9434 9436
refl 3301
law 9438
subst 9425 3301 656 9437 9439
subst 9424 3301 3289 3309 9440
refl 7262
law 9442
subst 9423 656 3289 9441 9443
subst 9393 9394 9201 9421 9444
refl 7263
law 9446
subst 9392 7262 9201 9445 9447
subst 9334 9374 9335 9391 9448
subst 9334 9335 9202 9373 9449
refl 9331
law 9451
subst 9333 7263 9202 9450 9452
= 9053 7299
spec 8582 1 8583
refl 9049
law 9456
subst 9454 8 13 9455 9457
subst 9200 9331 9203 9453 9458
subst 9200 9203 9091 9330 9459
refl 9050
law 9461
subst 9199 9049 9091 9460 9462
subst 9086 9092 9084 9198 9463
subst 9085 9050 9084 9464 9462
+ 9081 9210
+ 9097 142
+ 9096 9467
+ 17 9468
+ 9469 9213
= 9470 1
+ 9076 9080
+ 9075 9472
+ 1 9473
+ 5 9474
+ 9095 9468
+ 9094 9476
+ 5 9477
+ 17 9478
= 9479 1
+ 5 9473
+ 1 9481
+ 17 9477
+ 5 9483
= 9484 8
= 9483 1
+ 5 9472
+ 9075 9487
+ 17 9476
+ 9094 9489
= 9490 9115
+ 17 9122
+ 9095 25
= 9492 9493
+ 5 128
= 9150 9495
all 9496
spec 34 5 1381
spec 9497 9076 9498
spec 9494 9080 9499
refl 9488
law 9501
subst 9491 9487 9082 9500 9502
+ 17 9115
+ 9094 25
= 9504 9505
spec 9497 9075 9498
spec 9506 9472 9507
subst 9486 9488 9083 9503 9508
refl 9482
law 9510
subst 9485 9481 9083 9509 9511
spec 9497 1 9498
spec 32 9473 9513
subst 9480 9482 9084 9512 9514
+ 9080 9210
+ 5 9516
+ 9468 9213
+ 17 9518
= 9519 25
= 9518 1
+ 9076 9079
+ 9075 9522
+ 1 9523
+ 9077 9524
+ 9095 9467
+ 9094 9526
+ 5 9527
+ 9096 9528
= 9529 1
+ 9077 9523
+ 1 9531
+ 9096 9527
+ 5 9533
= 9534 8
= 9533 1
+ 9077 9522
+ 9075 9537
+ 9096 9526
+ 9094 9539
= 9540 9115
+ 9096 9122
+ 9096 1
+ 9095 9543
= 9542 9544
+ 9135 1
+ 5 9546
= 9138 9547
all 9548
spec 34 9077 1381
spec 9549 9076 9550
spec 9545 9079 9551
refl 9538
law 9553
subst 9541 9537 9472 9552 9554
+ 9096 9115
+ 9094 9543
= 9556 9557
spec 9549 9075 9550
spec 9558 9522 9559
subst 9536 9538 9473 9555 9560
refl 9532
law 9562
subst 9535 9531 9473 9561 9563
+ 9096 8
+ 5 9543
= 9565 9566
spec 9549 1 9550
spec 9567 9523 9568
subst 9530 9532 9474 9564 9569
+ 9079 9210
+ 9077 9571
+ 9467 9213
+ 9096 9573
= 9574 9543
= 9573 1
+ 9076 127
+ 9075 9577
+ 1 9578
+ 9078 9579
+ 9095 142
+ 9094 9581
+ 5 9582
+ 9097 9583
= 9584 1
+ 9078 9578
+ 1 9586
+ 9097 9582
+ 5 9588
= 9589 8
= 9588 1
+ 9078 9577
+ 9075 9592
+ 9097 9581
+ 9094 9594
= 9595 9115
+ 9097 9122
+ 9095 9131
= 9597 9598
* 127 614
+ 9600 8
+ 9600 1
+ 5 9602
= 9601 9603
all 9604
spec 34 9078 1381
spec 9605 9076 9606
spec 9599 127 9607
refl 9593
law 9609
subst 9596 9592 9522 9608 9610
+ 9097 9115
+ 9094 9131
= 9612 9613
spec 9605 9075 9606
spec 9614 9577 9615
subst 9591 9593 9523 9611 9616
refl 9587
law 9618
subst 9590 9586 9523 9617 9619
+ 9097 8
+ 5 9131
= 9621 9622
spec 9605 1 9606
spec 9623 9578 9624
subst 9585 9587 9524 9620 9625
+ 127 9210
+ 9078 9627
+ 142 9213
+ 9097 9629
= 9630 9131
= 9629 1
+ 127 9209
+ 1 9633
+ 142 9212
+ 5 9635
= 9636 8
= 9635 1
+ 127 9076
+ 9075 9639
+ 142 9095
+ 9094 9641
= 9642 9115
spec 3612 9076 3613
refl 9640
law 9645
subst 9643 9639 9577 9644 9646
+ 142 9115
+ 9094 143
= 9648 9649
spec 3624 9075 3625
spec 9650 9076 9651
subst 9638 9640 9578 9647 9652
refl 9634
law 9654
subst 9637 9633 9578 9653 9655
spec 3624 1 3625
spec 3296 9209 9657
subst 9632 9634 9579 9656 9658
refl 9628
law 9660
subst 9631 9627 9579 9659 9661
+ 9467 1
+ 9097 143
= 9663 9664
+ 9600 5
+ 9666 1
= 9667 9601
all 9668
spec 23 9078 1381
spec 9669 127 9670
spec 9665 9210 9671
subst 9576 9628 9580 9662 9672
subst 9576 9580 9524 9626 9673
refl 9572
law 9675
subst 9575 9571 9524 9674 9676
+ 9468 1
+ 9096 9663
= 9678 9679
spec 9140 9079 9141
spec 9680 9210 9681
subst 9521 9572 9525 9677 9682
subst 9521 9525 9474 9570 9683
refl 9517
law 9685
subst 9520 9516 9474 9684 9686
+ 9469 1
+ 17 9678
= 9688 9689
spec 9152 9080 9153
spec 9690 9210 9691
subst 9471 9517 9475 9687 9692
subst 9471 9475 9084 9515 9693
+ 9081 7852
+ 9469 9066
= 9696 9688
= 9066 1
* 9202 1
* 9206 5
= 9700 1
* 9201 1
+ 55 9702
* 9205 5
+ 232 9704
= 9705 1
+ 1 9702
+ 5 9704
= 9708 8
= 9704 1
* 9074 1
+ 9711 9409
* 9093 5
* 266 5
+ 9713 9714
= 9715 1
+ 9075 9409
+ 9094 9714
= 9718 9115
* 266 1
= 9720 9422
spec 66 464 1381
spec 9721 1 9722
refl 9717
law 9724
subst 9719 9409 9076 9723 9725
+ 1 9714
= 9715 9727
= 9713 1
* 142 9076
* 464 9095
= 9731 1
* 1 142
* 9733 464
* 9078 1
* 5 9409
= 9735 9736
spec 86 1 1381
spec 85 142 9738
spec 9737 464 9739
* 142 1
* 9741 464
* 464 5
* 9743 266
= 9744 9422
= 9409 9076
spec 66 142 1381
spec 9746 1 9747
refl 9742
law 9749
subst 9745 9741 9733 9748 9750
= 1 9744
* 9743 1
* 464 59
= 9753 9754
* 9714 1
* 266 59
= 9756 9757
all 9758
spec 86 142 1381
spec 9759 1 9760
spec 9755 464 9761
subst 9752 9742 9730 9762 9750
subst 9732 9742 9734 9751 9763
subst 9732 9734 9075 9740 9764
* 142 9409
* 464 9714
= 9767 9409
refl 9766
law 9769
subst 9768 9409 9076 9723 9770
* 9093 1
* 464 9720
= 9772 9773
spec 9759 464 9760
spec 9774 1 9775
subst 9729 9766 9730 9771 9776
subst 9729 9730 9075 9765 9777
refl 9712
law 9779
subst 9728 9711 9075 9778 9780
subst 9716 9717 9209 9726 9781
* 9205 1
+ 9772 9720
= 9783 9784
* 9365 1
* 9134 1
+ 9787 59
= 9786 9788
all 9789
spec 80 9074 1381
spec 9790 464 9791
spec 9785 1 9792
subst 9710 9712 9209 9782 9793
refl 9707
law 9795
subst 9709 9702 9209 9794 9796
+ 1 9704
= 9705 9798
spec 56 1 1381
refl 9703
law 9801
subst 9799 55 1 9800 9802
subst 9706 9707 9210 9797 9803
* 9206 1
+ 55 9783
= 9805 9806
spec 9416 9201 9417
spec 9807 1 9808
subst 9701 9703 9210 9804 9809
= 9066 64
subst 9811 7263 9202 9450 9069
subst 9698 9699 9210 9810 9812
refl 9695
law 9814
subst 9697 7852 9210 9813 9815
+ 1 9066
= 9072 9817
= 9063 1
= 9063 3611
= 9062 1
= 9062 70
refl 9056
law 9823
subst 9822 7263 9202 9450 9824
subst 9821 9236 9088 9282 9825
refl 9057
law 9827
subst 9820 9056 9088 9826 9828
subst 9819 9118 9081 9156 9829
+ 9057 7852
refl 9831
law 9832
subst 9818 9057 9081 9830 9833
subst 9073 9695 9466 9816 9834
subst 9073 9466 9084 9694 9835
subst 9073 9084 9050 9465 9836
subst 9065 7852 17 9071 9837
subst 9055 9057 266 9061 9838
mp 9051 9052 9839
intro 9840
mp 9048 1381 9841
intro 9842
gen 9843
mp 9043 1381 9844
intro 9845
dne 9846
mp 9040 1381 9847
intro 9848
gen 9849
mp 561 9036 9850
intro 9851
dne 9852
mp 575 9030 9853
intro 9854
intro 9855
intro 9856
gen 9857
gen 9858
gen 9859
gen 9860
gen 9861
mp 585 9023 9862
intro 9863
* 142 127
+ 9865 17
* 761 9866
+ 127 9867
= 9868 1
* 5 127
* 1 9870
* 17 127
* 1 9872
* 127 127
* 17 9874
* 1 9875
+ 17 9872
+ 5 9877
+ 9876 9878
+ 9873 9879
+ 9871 9880
+ 64 9881
* 5 9866
+ 9883 127
* 9884 656
+ 9885 17
= 1 9886
= 9886 1
+ 9876 9877
+ 9873 9889
+ 9871 9890
+ 64 9891
+ 9892 5
* 5 17
* 17 142
* 5 9895
* 127 142
* 5 9897
* 142 142
* 127 9899
* 5 9900
+ 127 9897
+ 9901 9902
+ 9898 9903
+ 9896 9904
+ 9894 9905
+ 9906 17
= 9907 1
+ 9891 5
+ 64 9909
+ 9905 17
+ 9894 9911
+ 9894 1
= 9912 9913
= 9911 1
+ 9890 5
+ 9871 9916
+ 9904 17
+ 9896 9918
+ 9896 1
= 9919 9920
= 9918 1
+ 9889 5
+ 9873 9923
+ 9903 17
+ 9898 9925
+ 9898 1
= 9926 9927
= 9925 1
+ 9877 5
+ 9876 9930
+ 9902 17
+ 9901 9932
+ 9901 1
= 9933 9934
= 9932 1
+ 5 9872
+ 17 9937
+ 127 25
+ 17 128
= 9939 9940
spec 3297 5 3298
spec 9941 9872 9942
+ 9872 5
+ 17 9944
+ 9897 17
+ 127 9946
= 9947 128
+ 9897 1
+ 1 9897
= 9949 9950
spec 15 9872 1381
spec 9951 5 9952
refl 9945
law 9954
subst 9948 9944 9937 9953 9955
+ 9902 1
+ 127 9949
= 9957 9958
spec 3319 9872 3320
spec 9959 5 9960
subst 9936 9945 9938 9956 9961
subst 9936 9938 9878 9943 9962
refl 9931
law 9964
subst 9935 9930 9878 9963 9965
+ 9903 1
+ 9901 9957
= 9967 9968
* 464 464
* 142 9970
* 17 9971
+ 9972 5
+ 9973 1
+ 9972 8
= 9974 9975
all 9976
spec 23 9876 1381
spec 9977 9877 9978
spec 9969 5 9979
subst 9929 9931 9879 9966 9980
refl 9924
law 9982
subst 9928 9923 9879 9981 9983
+ 9904 1
+ 9898 9967
= 9985 9986
* 17 9074
+ 9988 5
+ 9989 1
+ 9988 8
= 9990 9991
all 9992
spec 23 9873 1381
spec 9993 9889 9994
spec 9987 5 9995
subst 9922 9924 9880 9984 9996
refl 9917
law 9998
subst 9921 9916 9880 9997 9999
+ 9905 1
+ 9896 9985
= 10001 10002
* 127 464
* 17 10004
+ 10005 5
+ 10006 1
+ 10005 8
= 10007 10008
all 10009
spec 23 9871 1381
spec 10010 9890 10011
spec 10003 5 10012
subst 9915 9917 9881 10000 10013
refl 9910
law 10015
subst 9914 9909 9881 10014 10016
+ 9906 1
+ 9894 10001
= 10018 10019
+ 9944 1
+ 9872 8
= 10021 10022
all 10023
spec 23 64 1381
spec 10024 9891 10025
spec 10020 5 10026
subst 9908 9910 9882 10017 10027
= 9886 42
= 9885 1
+ 9873 17
+ 64 10031
* 10032 3353
+ 9898 127
+ 9894 10034
* 10035 3289
= 10036 1
+ 64 9871
+ 10038 9890
+ 9894 9896
+ 10040 1
+ 9894 9920
= 10041 10042
spec 10024 9871 10025
spec 10043 9890 10044
* 64 3353
* 10031 3353
+ 10046 10047
* 9894 3289
* 10034 3289
+ 10049 10050
= 10051 1
+ 10038 10047
+ 10040 10050
= 10054 10041
= 10050 1
+ 9873 9876
+ 10057 9877
+ 9898 9901
+ 10059 1
+ 9898 9934
= 10060 10061
spec 9993 9876 9994
spec 10062 9877 10063
* 9873 3353
* 17 3353
+ 10065 10066
* 9898 3289
* 127 3289
+ 10068 10069
= 10070 1
+ 10057 10066
+ 10059 10069
= 10073 10060
= 10069 1
+ 9249 9872
* 127 51
+ 10077 9897
= 10078 9950
spec 53 17 1381
refl 10076
law 10081
subst 10079 9249 17 10080 10082
* 127 231
+ 10077 353
= 10084 10085
* 142 8
+ 2209 9741
= 10087 10088
all 10089
spec 74 17 1381
spec 10090 51 10091
spec 10086 127 10092
subst 10075 10076 9877 10083 10093
refl 10072
law 10095
subst 10074 10066 9877 10094 10096
+ 1 10069
= 10070 10098
= 10068 1
* 9873 51
* 9873 127
+ 10101 10102
* 9898 51
* 9898 142
+ 10104 10105
= 10106 1
+ 9873 10102
+ 9898 10105
= 10109 9927
= 10105 1
* 9872 127
* 1 10112
* 9897 142
* 5 10114
= 10115 59
* 9897 1
* 127 9741
= 10117 10118
* 2209 1
* 142 59
= 10120 10121
all 10122
spec 86 17 1381
spec 10123 127 10124
spec 10119 127 10125
refl 10113
law 10127
subst 10116 10112 9875 10126 10128
* 9898 1
* 5 10117
= 10130 10131
spec 85 9872 9738
spec 10132 127 10133
subst 10111 10113 9876 10129 10134
refl 10108
law 10136
subst 10110 10102 9876 10135 10137
+ 1 10105
= 10106 10139
spec 53 9873 1381
refl 10103
law 10142
subst 10140 10101 9873 10141 10143
subst 10107 10108 10057 10138 10144
* 9898 231
+ 10104 10130
= 10146 10147
* 9988 8
* 9988 5
* 9988 1
+ 10150 10151
= 10149 10152
all 10153
spec 74 9873 1381
spec 10154 51 10155
spec 10148 127 10156
subst 10100 10103 10057 10145 10157
refl 10067
law 10159
subst 10099 10065 10057 10158 10160
subst 10071 10072 10058 10097 10161
* 10034 1
+ 10130 353
= 10163 10164
* 9989 1
+ 10151 59
= 10166 10167
all 10168
spec 80 9873 1381
spec 10169 17 10170
spec 10165 3353 10171
subst 10056 10067 10058 10162 10172
subst 10056 10058 9890 10064 10173
refl 10053
law 10175
subst 10055 10047 9890 10174 10176
+ 1 10050
= 10051 10178
= 10049 1
* 64 51
* 64 127
+ 10181 10182
* 9894 51
* 9894 142
+ 10184 10185
= 10186 1
+ 64 10182
+ 9894 10185
= 10189 9913
* 9894 1
* 5 70
= 10191 10192
spec 85 5 9738
spec 10193 127 10194
refl 10188
law 10196
subst 10190 10182 9871 10195 10197
+ 1 10185
= 10186 10199
spec 53 64 1381
refl 10183
law 10202
subst 10200 10181 64 10201 10203
subst 10187 10188 10038 10198 10204
* 9894 231
+ 10184 10191
= 10206 10207
* 9872 8
* 9872 5
* 9872 1
+ 10210 10211
= 10209 10212
all 10213
spec 74 64 1381
spec 10214 51 10215
spec 10208 127 10216
subst 10180 10183 10038 10205 10217
refl 10048
law 10219
subst 10179 10046 10038 10218 10220
subst 10052 10053 10039 10177 10221
* 10035 1
+ 10191 10163
= 10223 10224
* 9944 1
+ 10211 59
= 10226 10227
all 10228
spec 80 64 1381
spec 10229 10031 10230
spec 10225 3353 10231
subst 10037 10048 10039 10222 10232
subst 10037 10039 9892 10045 10233
* 10032 398
* 10035 656
= 10236 10223
= 656 1
= 1 3301
= 3301 1
= 9428 208
add0 127
law 10242
refl 3386
law 10244
subst 10241 3385 127 10243 10245
addS 127 0
law 10247
subst 10240 3386 398 10246 10248
refl 3381
law 10250
subst 10239 3381 398 10249 10251
subst 10238 3381 3353 3644 10252
refl 10235
law 10254
subst 10237 398 3353 10253 10255
* 1 656
= 9885 10257
= 9884 1
+ 64 9873
+ 10260 17
+ 9894 9898
+ 10262 1
+ 9894 9927
= 10263 10264
spec 10024 9873 10025
spec 10265 17 10266
= 9884 3377
= 9883 1
* 1 9937
* 5 25
+ 9894 59
= 10271 10272
spec 73 5 9300
spec 10273 9872 10274
= 9883 59
= 9866 1
= 9866 42
= 9741 9733
spec 66 127 1381
spec 10279 17 10280
refl 541
law 10282
subst 10278 448 9872 10281 10283
subst 10277 9944 9937 9953 10284
refl 544
law 10286
subst 10276 541 9937 10285 10287
subst 10269 10270 10260 10275 10288
refl 545
law 10290
subst 10268 544 10260 10289 10291
subst 10259 10261 10032 10267 10292
refl 546
law 10294
subst 10258 545 10032 10293 10295
subst 10030 10235 10033 10256 10296
subst 10030 10033 9892 10234 10297
refl 547
law 10299
subst 10029 546 9892 10298 10300
subst 9888 9893 9882 10028 10301
subst 9887 547 9882 10302 10300
+ 9876 9937
+ 9873 10304
+ 9871 10305
+ 64 10306
+ 17 10307
+ 17 9897
+ 9901 10309
+ 9898 10310
+ 9896 10311
+ 9894 10312
+ 127 10313
= 10314 1
+ 17 10306
+ 64 10316
+ 127 10312
+ 9894 10318
= 10319 9913
= 10318 1
+ 17 10305
+ 9871 10322
+ 127 10311
+ 9896 10324
= 10325 9920
= 10324 1
+ 17 10304
+ 9873 10328
+ 127 10310
+ 9898 10330
= 10331 9927
= 10330 1
+ 9876 9938
+ 127 10309
+ 9901 10335
= 10336 9934
refl 10334
law 10338
subst 10337 9938 9878 9943 10339
+ 127 9934
+ 9901 128
= 10341 10342
spec 3297 9876 3298
spec 10343 9937 10344
subst 10333 10334 9879 10340 10345
refl 10329
law 10347
subst 10332 10328 9879 10346 10348
+ 127 9927
+ 9898 128
= 10350 10351
spec 3297 9873 3298
spec 10352 10304 10353
subst 10327 10329 9880 10349 10354
refl 10323
law 10356
subst 10326 10322 9880 10355 10357
+ 127 9920
+ 9896 128
= 10359 10360
spec 3297 9871 3298
spec 10361 10305 10362
subst 10321 10323 9881 10358 10363
refl 10317
law 10365
subst 10320 10316 9881 10364 10366
+ 127 9913
+ 9894 128
= 10368 10369
spec 3297 64 3298
spec 10370 10306 10371
subst 10315 10317 9882 10367 10372
= 9868 128
= 9867 1
* 1 127
+ 1 10376
+ 51 10377
* 10378 9937
* 5 142
+ 5 10380
+ 51 10381
* 10382 10309
= 10383 1
+ 9871 10057
+ 64 10385
+ 9937 10386
+ 9896 10059
+ 9894 10388
+ 10309 10389
= 10390 1
+ 9876 9872
+ 9873 10392
+ 9871 10393
+ 64 10394
+ 5 10395
+ 9901 9897
+ 9898 10397
+ 9896 10398
+ 9894 10399
+ 17 10400
= 10401 1
+ 5 10394
+ 64 10403
+ 17 10399
+ 9894 10405
= 10406 9913
= 10405 1
+ 5 10393
+ 9871 10409
+ 17 10398
+ 9896 10411
= 10412 9920
= 10411 1
+ 5 10392
+ 9873 10415
+ 17 10397
+ 9898 10417
= 10418 9927
+ 17 9934
+ 9901 25
= 10420 10421
spec 9497 9876 9498
spec 10422 9872 10423
refl 10416
law 10425
subst 10419 10415 10304 10424 10426
+ 17 9927
+ 9898 25
= 10428 10429
spec 9497 9873 9498
spec 10430 10392 10431
subst 10414 10416 10305 10427 10432
refl 10410
law 10434
subst 10413 10409 10305 10433 10435
+ 17 9920
+ 9896 25
= 10437 10438
spec 9497 9871 9498
spec 10439 10393 10440
subst 10408 10410 10306 10436 10441
refl 10404
law 10443
subst 10407 10403 10306 10442 10444
+ 17 9913
+ 9894 25
= 10446 10447
spec 9497 64 9498
spec 10448 10394 10449
subst 10402 10404 10307 10445 10450
+ 9872 10386
+ 5 10452
+ 9897 10389
+ 17 10454
= 10455 25
= 10454 1
+ 9872 10385
+ 64 10458
+ 9897 10388
+ 9894 10460
= 10461 9913
= 10460 1
+ 9872 10057
+ 9871 10464
+ 9897 10059
+ 9896 10466
= 10467 9920
= 10466 1
+ 9872 9876
+ 9873 10470
+ 9897 9901
+ 9898 10472
= 10473 9927
spec 9951 9876 9952
refl 10471
law 10476
subst 10474 10470 10392 10475 10477
+ 9897 9927
+ 9898 9949
= 10479 10480
+ 9074 8
+ 9074 1
+ 5 10483
= 10482 10484
all 10485
spec 34 9872 1381
spec 10486 9873 10487
spec 10481 9876 10488
subst 10469 10471 10393 10478 10489
refl 10465
law 10491
subst 10468 10464 10393 10490 10492
+ 9897 9920
+ 9896 9949
= 10494 10495
spec 10486 9871 10487
spec 10496 10057 10497
subst 10463 10465 10394 10493 10498
refl 10459
law 10500
subst 10462 10458 10394 10499 10501
+ 9897 9913
+ 9894 9949
= 10503 10504
spec 10486 64 10487
spec 10505 10385 10506
subst 10457 10459 10395 10502 10507
refl 10453
law 10509
subst 10456 10452 10395 10508 10510
+ 10309 1
+ 17 9949
= 10512 10513
spec 9152 9872 9153
spec 10514 10386 10515
subst 10391 10453 10396 10511 10516
subst 10391 10396 10307 10451 10517
* 51 9937
* 10377 9937
+ 10519 10520
* 51 10309
* 10381 10309
+ 10522 10523
= 10524 1
+ 9937 10520
+ 10309 10523
= 10527 10512
= 10523 1
+ 9871 9876
+ 10260 10530
+ 9896 9901
+ 10262 10532
= 10533 1
+ 9873 10530
+ 64 10535
+ 9898 10532
+ 9894 10537
= 10538 9913
+ 9898 9920
+ 9896 9927
= 10540 10541
+ 9988 1
+ 5 10543
= 9991 10544
all 10545
spec 34 9873 1381
spec 10546 9871 10547
spec 10542 9876 10548
refl 10536
law 10550
subst 10539 10535 10385 10549 10551
spec 10265 10530 10266
subst 10534 10536 10386 10552 10553
* 10376 9937
+ 10270 10555
* 5 10309
* 10380 10309
+ 10557 10558
= 10559 1
+ 10260 10555
+ 10262 10558
= 10562 10263
= 10558 1
* 10376 5
* 10376 9872
+ 10565 10566
* 10380 17
* 10380 9897
+ 10568 10569
= 10570 1
+ 9871 10566
+ 9896 10569
= 10573 9920
= 10569 1
* 127 9872
* 1 10576
* 142 9897
* 5 10578
= 10579 59
= 10578 1
* 448 127
* 9865 142
= 10583 9733
refl 10582
law 10585
subst 10584 448 9872 10281 10586
= 1 10583
* 9865 1
* 142 353
= 10589 10590
all 9755
spec 86 127 1381
spec 10592 17 10593
spec 10591 127 10594
subst 10588 10582 10576 10595 10586
subst 10581 10582 10112 10587 10596
subst 10581 10112 9875 10126 10597
refl 10577
law 10599
subst 10580 10576 9875 10598 10600
* 10380 1
* 5 9741
= 10602 10603
spec 85 127 9738
spec 10604 9872 10605
subst 10575 10577 9876 10601 10606
refl 10572
law 10608
subst 10574 10566 9876 10607 10609
+ 1 10569
= 10570 10611
= 10568 1
* 1 163
* 5 161
= 10615 59
spec 10279 5 10280
refl 10614
law 10618
subst 10616 163 9870 10617 10619
spec 10604 5 10605
subst 10613 10614 9871 10620 10621
refl 10567
law 10623
subst 10612 10565 9871 10622 10624
subst 10571 10572 10530 10610 10625
* 10380 25
+ 10568 10602
= 10627 10628
* 17 464
* 10630 8
* 10630 5
* 10630 1
+ 10632 10633
= 10631 10634
all 10635
spec 74 10376 1381
spec 10636 5 10637
spec 10629 9872 10638
subst 10564 10567 10530 10626 10639
refl 10561
law 10641
subst 10563 10555 10530 10640 10642
+ 1 10558
= 10559 10644
refl 10556
law 10646
subst 10645 10270 10260 10275 10647
subst 10560 10561 10531 10643 10648
* 10381 1
+ 59 10602
= 10650 10651
spec 79 10376 9326
spec 10652 9937 10653
subst 10529 10556 10531 10649 10654
subst 10529 10531 10386 10554 10655
refl 10526
law 10657
subst 10528 10520 10386 10656 10658
+ 1 10523
= 10524 10660
= 10522 1
* 51 9872
+ 232 10663
* 51 9897
+ 4546 10665
= 10666 1
+ 5 10663
+ 17 10665
= 10669 25
spec 56 9872 1381
refl 10668
law 10672
subst 10670 10663 9872 10671 10673
+ 1 10665
= 10666 10675
spec 56 5 1381
refl 10664
law 10678
subst 10676 232 5 10677 10679
subst 10667 10668 9937 10674 10680
* 51 25
+ 4546 55
= 10682 10683
* 51 8
+ 232 55
= 10685 10686
all 10687
spec 74 51 1381
spec 10688 5 10689
spec 10684 9872 10690
subst 10662 10664 9937 10681 10691
refl 10521
law 10693
subst 10661 10519 9937 10692 10694
subst 10525 10526 10387 10659 10695
* 10382 1
+ 55 10650
= 10697 10698
spec 9416 10377 9417
spec 10699 9937 10700
subst 10384 10521 10387 10696 10701
subst 10384 10387 10307 10518 10702
* 10378 541
* 10382 9866
= 10705 10697
refl 10704
law 10707
subst 10706 541 9937 10285 10708
* 1 9866
= 9867 10710
= 761 1
+ 10377 51
+ 10381 51
= 10714 1
+ 51 10376
+ 1 10716
+ 5 231
+ 51 8
= 10718 10719
spec 34 1 1381
spec 33 51 10721
spec 10720 10376 10722
+ 10376 51
+ 1 10724
+ 10380 51
+ 5 10726
= 10727 8
+ 10380 1
+ 1 10380
= 10729 10730
spec 15 10376 1381
spec 10731 51 10732
refl 10725
law 10734
subst 10728 10724 10716 10733 10735
+ 10381 1
+ 5 10729
= 10737 10738
spec 22 10376 9195
spec 10739 51 10740
subst 10715 10725 10717 10736 10741
subst 10715 10717 10378 10723 10742
s 10377
= 1 10714
+ 10377 0
s 10746
+ 10381 0
s 10748
= 10749 208
add0 10377
law 10751
refl 10747
law 10753
subst 10750 10746 10377 10752 10754
addS 10377 0
law 10756
subst 10715 10747 10744 10755 10757
refl 10713
law 10759
subst 10745 10713 10744 10758 10760
= 761 208
= 663 1
* 3353 1
* 3289 5
= 10765 1
+ 55 353
+ 232 2209
= 10768 1
+ 1 353
+ 5 2209
= 10771 8
spec 10279 1 10280
refl 10770
law 10774
subst 10772 353 10376 10773 10775
+ 1 2209
= 10768 10777
refl 10767
law 10779
subst 10778 55 1 9800 10780
subst 10769 10770 10377 10776 10781
* 3289 1
+ 55 9741
= 10783 10784
spec 9416 127 9417
spec 10785 1 10786
subst 10766 10767 10377 10782 10787
= 663 64
refl 403
law 10790
subst 10789 398 3353 10253 10791
subst 10763 10764 10377 10788 10792
refl 540
law 10794
subst 10762 403 10377 10793 10795
subst 10712 10744 10713 10761 10796
subst 10712 10713 10378 10743 10797
refl 542
law 10799
subst 10711 540 10378 10798 10800
subst 10375 10704 10379 10709 10801
subst 10375 10379 10307 10703 10802
refl 543
law 10804
subst 10374 542 10307 10803 10805
subst 9869 10308 9882 10373 10806
subst 9869 9882 547 10303 10807
gen 10808
gen 10809
gen 10810
gen 10811
mp 552 9864 10812
intro 10813
imp 519 8613
all 10815
imp 10816 89
all 10817
imp 10818 89
imp 219 10819
all 10820
spec 10820 1 1381
spec 107 1 1381
mp 107 10822 10823
intro 10824
imp 402 8613
all 10826
imp 10827 89
all 10828
imp 10829 89
imp 479 10830
imp 10820 10831
all 10832
= 7 0
imp 10834 89
all 10835
imp 10836 89
imp 10837 530
all 10838
imp 10839 89
all 10840
imp 10841 89
imp 112 10842
ind 10820
* 6 127
s 10845
* 10846 1
* 252 0
s 10848
= 10847 10849
imp 10850 89
all 10851
imp 10852 89
imp 10837 10853
all 10854
spec 10840 0 1381
spec 196 1 1381
imp 112 201
imp 250 10858
spec 3554 0 3555
spec 10859 1 10860
mp 10837 10861 1381
mp 112 10862 2223
mp 195 10857 10863
intro 10864
dne 10865
intro 10866
gen 10867
mp 10855 10856 10868
intro 10869
intro 10870
mp 10843 10844 10871
spec 7812 5 7813
mp 117 10873 3531
mp 479 10874 1381
mp 219 1381 10875
= 7 656
imp 10877 89
all 10878
imp 10879 89
* 7294 17
s 10881
= 8623 10882
imp 10883 89
all 10884
imp 10885 89
imp 10880 10886
all 10887
imp 10888 89
all 10889
imp 10890 89
* 484 5
= 10892 8818
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
= 128 127
imp 10899 89
all 10900
imp 10901 89
* 609 5
= 10903 8829
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 8604 10910
imp 3446 10911
imp 7292 10912
imp 7289 10913
imp 6851 964
imp 344 10915
all 10916
* 780 5
s 8854
= 10918 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 479 10926
imp 7419 10927
imp 10917 10928
imp 7338 10929
all 10930
= 231 614
imp 10932 89
all 10933
imp 10934 89
imp 463 856
imp 344 10936
all 10937
* 813 5
* 6565 1
s 10940
= 10939 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 479 10948
imp 475 10949
imp 10938 10950
imp 10935 10951
all 10952
all 10953
spec 500 127 1381
spec 10954 17 10955
spec 10931 17 10956
spec 10914 5 10957
mp 459 10958 1381
mp 471 10959 1381
spec 107 17 1381
mp 10902 10960 10961
mp 835 10962 1381
= 7 658
imp 10964 89
all 10965
imp 10966 89
* 8959 17
s 10968
= 8991 10969
imp 10970 89
all 10971
imp 10972 89
imp 10967 10973
all 10974
imp 10975 89
all 10976
imp 10977 89
= 7 884
imp 10979 89
all 10980
imp 10981 89
* 7562 1
* 7593 17
s 10984
= 10983 10985
imp 10986 89
all 10987
imp 10988 89
imp 10982 10989
all 10990
imp 10991 89
all 10992
imp 10993 89
* 142 10969
+ 10995 17
* 8959 10996
s 10997
= 8991 10998
imp 10999 89
all 11000
imp 11001 89
imp 10967 11002
all 11003
* 17 8818
+ 11005 1
spec 10992 11006 1381
* 813 1
= 11008 5
imp 11009 89
all 11010
imp 11011 89
s 9066
* 8672 11013
* 127 11013
+ 11015 5
* 7294 11016
s 11017
= 1 10998
* 8959 1
s 11020
* 142 11021
+ 11022 1
* 8959 11023
s 11024
* 8961 11021
= 11025 11026
* 7593 1
s 11028
* 5 11029
+ 11030 1
* 7593 11031
s 11032
* 7593 5
s 11034
* 11035 11029
= 11033 11036
all 11037
spec 511 7294 1381
spec 11038 127 11039
spec 11027 5 11040
refl 11018
law 11042
subst 11019 11018 11014 11041 11043
= 1 142
imp 11045 89
* 8961 10969
= 8991 11047
imp 11048 89
all 11049
imp 11050 89
* 7593 464
s 11052
= 11008 11053
imp 11054 89
all 11055
imp 11056 89
* 11053 5
= 11008 11058
imp 11059 89
all 11060
imp 11061 89
imp 11057 11062
= 8911 17
imp 11064 89
all 11065
imp 11066 89
= 8911 69
imp 11068 89
all 11069
imp 11070 89
imp 11067 11071
all 11072
* 208 266
s 11074
spec 364 11075 1381
spec 11073 8672 11076
spec 11063 11013 11077
= 7 464
imp 11079 89
all 11080
imp 11081 89
= 10983 11053
imp 11083 89
all 11084
imp 11085 89
imp 8988 11086
spec 11087 1 1381
spec 224 142 8559
spec 367 1 1381
spec 366 142 11090
mp 10967 11091 1381
mp 6711 11089 11092
mp 11046 11093 1381
mp 11082 11088 11094
mp 8995 11078 11095
mp 11051 1381 11096
intro 11097
* 7593 127
s 11099
* 11053 11100
= 10983 11101
imp 11102 89
all 11103
imp 11104 89
subst 1138 1 142 1381 1861
* 884 785
s 11107
* 11108 1
= 11109 5
imp 11110 89
all 11111
imp 11112 89
* 11013 8672
= 1 11047
* 8961 1
* 1 8961
= 11116 11117
spec 66 8672 1381
spec 11118 11013 11119
refl 11014
law 11121
subst 11115 11014 11114 11120 11122
* 6535 1
= 11124 10969
imp 11125 89
all 11126
imp 11127 89
= 11109 11100
imp 11129 89
all 11130
imp 11131 89
* 11100 5
= 11109 11133
imp 11134 89
all 11135
imp 11136 89
imp 11132 11137
* 1100 818
s 11139
* 11140 1
= 11141 17
imp 11142 89
all 11143
imp 11144 89
= 11141 69
imp 11146 89
all 11147
imp 11148 89
imp 11145 11149
all 11150
spec 364 6506 1381
spec 11151 11013 11152
spec 11138 8672 11153
* 6506 17
= 11155 11013
spec 11126 17 1381
mp 11156 11157 1381
intro 11158
mp 11128 11154 11159
subst 11113 11114 11014 11123 11160
subst 11105 142 1 11106 11161
mp 11051 1381 11162
intro 11163
mp 11046 11098 11164
intro 11165
dne 11166
subst 11012 11014 11018 11044 11167
intro 11168
gen 11169
mp 11004 11007 11170
intro 11171
mp 10994 1381 11172
intro 11173
gen 11174
mp 10895 1381 11175
intro 11176
dne 11177
mp 10978 1381 11178
intro 11179
gen 11180
mp 10898 10963 11181
intro 11182
dne 11183
mp 10891 1381 11184
intro 11185
gen 11186
mp 10818 10876 11187
intro 11188
dne 11189
intro 11190
intro 11191
gen 11192
mp 10833 10872 11193
mp 10821 10825 11194
intro 11195
intro 11196
gen 11197
gen 11198
mp 539 10814 11199
intro 11200
s 163
* 17 11202
+ 11203 5
* 127 11204
s 11205
= 11206 1
* 17 17
* 5 11208
* 1 11209
* 1 17
+ 11211 9894
+ 11210 11212
+ 51 11213
s 448
* 11215 11202
= 1 11216
= 11216 1
+ 51 9894
+ 51 11211
* 11219 11220
+ 51 9872
+ 51 9870
* 11222 11223
= 11224 1
+ 11210 9894
+ 11220 11226
* 5 9875
+ 11228 9872
+ 11223 11229
= 11230 1
+ 11211 11226
+ 51 11232
+ 9870 11229
+ 51 11234
= 11235 231
+ 11228 1
+ 9870 11237
+ 9870 1
+ 11228 11239
= 11238 11240
+ 9895 8
+ 9895 1
+ 5 11243
= 11242 11244
all 11245
spec 34 11211 1381
spec 11246 11210 11247
spec 11241 9894 11248
refl 11233
law 11250
subst 11236 11232 11213 11249 11251
+ 11223 1
+ 51 11239
= 11253 11254
+ 9412 1
= 11256 10719
all 11257
spec 23 51 1381
spec 11258 11211 11259
spec 11255 11226 11260
subst 11231 11233 11214 11252 11261
* 51 11220
* 9894 11220
+ 11263 11264
* 51 11223
* 9872 11223
+ 11266 11267
= 11268 1
+ 11220 11264
+ 11223 11267
= 11271 11253
= 11267 1
+ 9894 11210
+ 9872 1
+ 1 9872
= 11275 11276
spec 15 9894 1381
spec 11277 11210 11278
* 9894 11211
+ 10184 11280
* 9872 51
* 9872 9870
+ 11282 11283
= 11284 1
+ 9894 11280
+ 9872 11283
= 11287 11275
= 11283 1
* 1 11208
* 5 11290
* 5 9874
* 17 11292
= 11293 1
* 64 11208
spec 10193 11208 10194
* 59 11208
* 69 9874
* 1 9874
= 11298 11299
= 70 11211
spec 66 5 1381
spec 11301 1 11302
refl 11297
law 11304
subst 11300 59 64 11303 11305
= 1 11298
* 163 1
* 127 59
= 11308 11309
all 11310
spec 86 5 1381
spec 11311 1 11312
spec 84 11208 11313
subst 11307 11297 11291 11314 11305
subst 11294 11297 11295 11306 11315
subst 11294 11295 11210 11296 11316
* 17 11211
* 5 11318
* 127 9870
* 17 11320
= 11321 70
= 11320 1
* 11211 17
* 9870 1
* 5 353
= 11325 11326
spec 85 17 9738
spec 11327 17 11328
* 70 17
* 163 127
= 11331 10376
= 353 10376
spec 66 17 1381
spec 11333 1 11334
refl 11330
law 11336
subst 11332 70 11211 11335 11337
= 1 11331
spec 10123 1 10124
spec 11310 17 11340
subst 11339 11330 11318 11341 11337
subst 11323 11330 11324 11338 11342
subst 11323 11324 11290 11329 11343
refl 11319
law 11345
subst 11322 11318 11290 11344 11346
* 17 353
= 10211 11348
spec 11311 17 11312
spec 11349 11211 11350
subst 11289 11319 11291 11347 11351
subst 11289 11291 11210 11317 11352
refl 11286
law 11354
subst 11288 11280 11210 11353 11355
+ 1 11283
= 11284 11357
spec 53 9894 1381
refl 11281
law 11360
subst 11358 10184 9894 11359 11361
subst 11285 11286 11274 11356 11362
* 9872 231
+ 11282 10211
= 11364 11365
* 9897 8
* 9897 5
+ 11368 10117
= 11367 11369
all 11370
spec 74 9894 1381
spec 11371 51 11372
spec 11366 11211 11373
subst 11273 11281 11274 11363 11374
subst 11273 11274 11226 11279 11375
refl 11270
law 11377
subst 11272 11264 11226 11376 11378
+ 1 11267
= 11268 11380
= 11266 1
* 51 51
* 51 11211
+ 11383 11384
* 51 9870
+ 11383 11386
= 11387 1
+ 51 11384
+ 51 11386
= 11390 231
spec 56 11211 1381
refl 11389
law 11393
subst 11391 11384 11211 11392 11394
+ 1 11386
= 11387 11396
spec 56 51 1381
refl 11385
law 11399
subst 11397 11383 51 11398 11400
subst 11388 11389 11220 11395 11401
* 51 231
+ 11383 55
= 11403 11404
spec 10688 51 10689
spec 11405 11211 11406
subst 11382 11385 11220 11402 11407
refl 11265
law 11409
subst 11381 11263 11220 11408 11410
subst 11269 11270 11227 11379 11411
* 11222 1
+ 55 10211
= 11413 11414
spec 9416 9894 9417
spec 11415 11220 11416
subst 11225 11265 11227 11412 11417
subst 11225 11227 11214 11262 11418
* 11219 502
* 11222 11202
= 11421 11413
= 11202 1
+ 11211 51
+ 1 9870
= 11239 11425
spec 15 11211 1381
spec 11426 51 11427
s 11211
+ 9870 51
= 1 11430
= 11430 1
+ 11211 0
s 11433
+ 9870 0
s 11435
= 11436 208
add0 11211
law 11438
refl 11434
law 11440
subst 11437 11433 11211 11439 11441
addS 11211 0
law 11443
subst 11432 11434 11429 11442 11444
refl 11424
law 11446
subst 11431 11424 11429 11445 11447
= 11202 208
refl 502
law 11450
subst 11449 70 11211 11335 11451
subst 11423 11429 11424 11448 11452
subst 11423 11424 11220 11428 11453
refl 11420
law 11455
subst 11422 502 11220 11454 11456
* 1 11202
= 11216 11458
= 11215 1
+ 9894 51
spec 11277 51 11278
s 9894
+ 9872 51
= 1 11464
= 11464 1
+ 9894 0
s 11467
+ 9872 0
s 11469
= 11470 208
add0 9894
law 11472
refl 11468
law 11474
subst 11471 11467 9894 11473 11475
addS 9894 0
law 11477
subst 11466 11468 11463 11476 11478
refl 11461
law 11480
subst 11465 11461 11463 11479 11481
= 11215 208
spec 11333 5 11334
refl 507
law 11485
subst 11483 69 9894 11484 11486
subst 11460 11463 11461 11482 11487
subst 11460 11461 11219 11462 11488
refl 508
law 11490
subst 11459 507 11219 11489 11491
subst 11218 11420 11221 11457 11492
subst 11218 11221 11214 11419 11493
subst 11217 508 11214 11494 11491
+ 11213 51
+ 9870 9872
+ 11228 11497
+ 11498 51
= 11499 1
+ 51 11212
+ 11210 11501
+ 11228 231
+ 51 11237
= 11503 11504
* 17 9900
+ 11506 8
+ 11506 1
+ 5 11508
= 11507 11509
all 11510
spec 34 11210 1381
spec 11511 51 11512
spec 11505 11212 11513
+ 11212 51
+ 11210 11515
+ 11497 51
+ 11228 11517
= 11518 11237
= 11517 1
+ 11211 11219
+ 9870 231
= 11522 11254
spec 11246 51 11247
spec 11523 9894 11524
+ 11211 11461
+ 9870 11464
= 11527 11239
refl 11526
law 11529
subst 11528 11461 11219 11462 11530
+ 11497 1
+ 9870 11275
= 11532 11533
+ 9895 5
+ 11535 1
= 11536 11242
all 11537
spec 23 11211 1381
spec 11538 9894 11539
spec 11534 51 11540
subst 11520 11526 11521 11531 11541
subst 11520 11521 11501 11525 11542
refl 11516
law 11544
subst 11519 11515 11501 11543 11545
+ 11498 1
+ 11228 11532
= 11547 11548
+ 11506 5
+ 11550 1
= 11551 11507
all 11552
spec 23 11210 1381
spec 11553 11212 11554
spec 11549 51 11555
subst 11500 11516 11502 11546 11556
subst 11500 11502 11214 11514 11557
s 11213
= 1 11499
+ 11213 0
s 11561
+ 11498 0
s 11563
= 11564 208
add0 11213
law 11566
refl 11562
law 11568
subst 11565 11561 11213 11567 11569
addS 11213 0
law 11571
subst 11500 11562 11559 11570 11572
refl 11496
law 11574
subst 11560 11496 11559 11573 11575
= 11206 208
= 11205 1
* 1 9894
+ 11579 5
+ 1 11580
* 17 11581
* 5 9872
+ 11583 17
+ 5 11584
* 127 11585
= 11586 1
* 17 11580
+ 70 11588
* 127 11584
+ 163 11590
= 11591 1
+ 11211 11588
+ 9870 11590
= 11594 11239
= 11590 1
* 17 11579
+ 11597 69
* 127 11583
+ 11599 448
= 11600 1
+ 11210 69
+ 11228 448
= 11603 11237
refl 11602
law 11605
subst 11604 69 9894 11484 11606
+ 1 448
= 11600 11608
= 11599 1
* 17 9894
* 1 11611
* 5 10576
= 11613 59
= 10576 1
* 9894 17
spec 11349 17 11350
* 69 17
= 10582 10376
refl 11618
law 11620
subst 11619 69 9894 11484 11621
= 1 10582
* 448 1
* 127 70
= 11624 11625
spec 10123 5 10124
spec 11626 17 11627
subst 11623 11618 11611 11628 11621
subst 11615 11618 11616 11622 11629
subst 11615 11616 11209 11617 11630
refl 11612
law 11632
subst 11614 11611 11209 11631 11633
* 11211 9894
spec 11327 9894 11328
* 70 9894
* 163 9872
= 11638 9873
refl 11637
law 11640
subst 11639 70 11211 11335 11641
= 1 11638
spec 11310 9894 11340
subst 11643 11637 11597 11644 11641
subst 11610 11637 11635 11642 11645
subst 11610 11635 11612 11636 11646
subst 11610 11612 11210 11634 11647
refl 11598
law 11649
subst 11609 11597 11210 11648 11650
subst 11601 11602 11226 11607 11651
+ 11583 1
* 127 11653
+ 11599 353
= 11654 11655
spec 10090 11579 10091
spec 11656 5 11657
subst 11596 11598 11226 11652 11658
refl 11593
law 11660
subst 11595 11588 11226 11659 11661
+ 1 11590
= 11591 11663
refl 11589
law 11665
subst 11664 70 11211 11335 11666
subst 11592 11593 11232 11662 11667
spec 10090 1 10091
spec 9262 11580 11669
subst 11587 11589 11232 11668 11670
subst 11587 11232 11213 11249 11671
= 11205 353
= 11204 1
+ 11580 1
+ 11584 5
= 11676 1
+ 11579 13
+ 11583 8
+ 5 11653
= 11679 11680
* 17 9897
+ 11682 8
+ 11682 1
+ 5 11684
= 11683 11685
all 11686
spec 34 11579 1381
spec 11687 1 11688
spec 11681 5 11689
+ 11579 8
+ 11583 18
= 11692 11653
refl 11691
law 11694
subst 11693 8 13 9455 11695
+ 11584 1
+ 11583 25
= 11697 11698
+ 11682 5
+ 11700 1
= 11701 11683
all 11702
spec 23 11579 1381
spec 11703 5 11704
spec 11699 1 11705
subst 11677 11691 11678 11696 11706
subst 11677 11678 11581 11690 11707
= 11204 13
= 11203 1
* 5 11220
* 17 11223
= 11712 1
+ 5 11579
spec 8582 11579 8583
* 5 11211
+ 9246 11716
* 17 9870
+ 9249 11718
= 11719 1
+ 5 11716
+ 17 11718
= 11722 25
= 11718 1
* 64 17
spec 10193 17 10194
* 59 17
* 69 127
= 11728 10376
refl 11727
law 11730
subst 11729 59 64 11303 11731
= 1 11728
spec 84 17 11313
subst 11733 11727 11716 11734 11731
subst 11724 11727 11725 11732 11735
subst 11724 11725 11579 11726 11736
refl 11721
law 11738
subst 11723 11716 11579 11737 11739
+ 1 11718
= 11719 11741
refl 11717
law 11743
subst 11742 9246 5 9272 11744
subst 11720 11721 11714 11740 11745
spec 9279 11211 9280
subst 11713 11717 11714 11746 11747
subst 11713 11714 11580 11715 11748
= 11203 70
refl 503
law 11751
subst 11750 502 11220 11454 11752
subst 11710 11711 11580 11749 11753
refl 504
law 11755
subst 11709 503 11580 11754 11756
subst 11674 11675 11581 11708 11757
refl 505
law 11759
subst 11673 504 11581 11758 11760
subst 11578 11582 11213 11672 11761
refl 506
law 11763
subst 11577 505 11213 11762 11764
subst 11207 11559 11496 11576 11765
subst 11207 11496 11214 11558 11766
subst 11207 11214 508 11495 11767
gen 11768
gen 11769
gen 11770
mp 512 11201 11771
intro 11772
* 5626 5
* 6506 1
s 11775
= 11774 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
= 58 464
imp 11784 89
all 11785
spec 7291 208 1381
spec 335 1 1381
mp 335 11787 11788
= 128 142
imp 11790 89
all 11791
imp 11792 89
imp 730 201
imp 7142 11794
spec 3554 17 3555
spec 11795 127 11796
+ 208 5
= 11798 17
spec 517 5 1381
+ 6 17
= 11801 1
+ 51 13
+ 183 5
= 1 11804
= 11804 1
+ 3351 5
= 11807 1
+ 51 18
= 11809 231
refl 10719
law 11811
subst 11810 8 13 9455 11812
+ 3351 1
+ 51 25
= 11814 11815
spec 11258 5 11259
spec 11816 1 11817
subst 11808 10719 11803 11813 11818
= 11804 13
+ 5 51
spec 8582 51 8583
= 1 3376
= 3376 1
s 2904
= 3384 208
refl 11825
law 11827
subst 11826 2904 5 2910 11828
addS 5 0
law 11830
subst 11824 11825 6 11829 11831
refl 11821
law 11833
subst 11823 11821 6 11832 11834
subst 4344 11821 9412 11822 11835
refl 7
law 11837
subst 11820 6 9412 11836 11838
subst 11806 11256 11803 11819 11839
subst 11805 7 11803 11840 11838
+ 231 5
spec 11258 1 11259
spec 11257 5 11843
= 11801 42
+ 1 51
spec 15 1 1381
spec 14 51 11847
= 1 11821
= 11821 1
+ 1 0
s 11851
= 11825 208
add0 1
law 11854
refl 11852
law 11856
subst 11853 11851 1 11855 11857
addS 1 0
law 11859
subst 11850 11852 208 11858 11860
refl 11846
law 11862
subst 11849 11846 208 11861 11863
subst 3559 11846 231 11848 11864
refl 11798
law 11866
subst 11845 208 231 11865 11867
subst 11802 11842 11803 11844 11868
subst 11802 11803 7 11841 11869
subst 11802 7 17 1381 11870
mp 11799 11800 11871
intro 11872
mp 519 11797 11873
mp 11793 11874 1381
mp 8604 11789 11875
* 7440 5
s 11124
= 11877 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
* 5626 1
* 5625 5625
* 5625 11887
s 11888
= 11886 11889
imp 11890 89
all 11891
= 231 5625
imp 11893 89
all 11894
imp 11895 89
spec 446 480 1381
= 231 663
imp 11898 89
all 11899
imp 11900 89
imp 344 11901
imp 8766 11902
spec 351 183 1381
spec 11903 464 11904
mp 8762 11905 8797
mp 7338 11906 1381
mp 11896 11897 11907
* 658 785
s 11909
* 11910 5
s 11109
= 11911 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
* 656 17
* 656 7439
* 11920 11921
+ 11922 5
* 7440 11923
= 11924 11878
imp 11925 89
all 11926
imp 11927 89
* 398 5625
* 1831 11929
+ 11930 1
spec 11917 11931 1381
* 5626 11931
* 6506 11930
s 11934
= 11933 11935
spec 11926 11930 1381
= 11924 1
* 5626 11930
+ 11939 11886
* 7440 11922
+ 11941 11877
= 11942 1
+ 11939 11889
* 7439 7439
* 7439 11945
s 11946
+ 11941 11947
= 11948 1
* 608 11930
s 11950
+ 11939 11951
* 6444 11922
s 11953
+ 11941 11954
= 11955 1
+ 5626 608
* 11957 11930
s 11958
+ 7440 6444
* 11960 11922
s 11961
* 1 11922
s 11963
= 11962 11964
= 1 6535
= 6535 1
+ 398 183
* 11968 266
s 11969
+ 656 398
* 11971 614
s 11972
= 11973 1
+ 5625 608
s 11975
= 1 11960
+ 7440 1
+ 7439 1
s 11979
= 11978 11980
spec 11 5625 1381
spec 11981 608 11982
refl 11957
law 11984
subst 11977 11957 11976 11983 11985
= 11973 208
* 11971 1
+ 666 403
= 11988 11989
+ 658 5
* 11991 1
+ 8039 59
= 11992 11993
all 11994
spec 80 398 1381
spec 11995 183 11996
spec 11990 266 11997
refl 11970
law 11999
subst 11987 11969 11975 11998 12000
subst 11974 11976 11957 11986 12001
* 1 614
s 12003
= 6535 12004
+ 398 17
s 12006
= 1 11971
addS 398 17
law 12009
refl 11968
law 12011
subst 12008 11968 12007 12010 12012
= 658 208
+ 656 127
= 1 12015
refl 12006
law 12017
subst 12016 12006 142 1381 12018
refl 656
law 12020
subst 12014 142 12006 12019 12021
subst 9424 12007 11968 12013 12022
refl 6506
law 12024
subst 12005 656 11968 12023 12025
subst 11967 11970 11957 12002 12026
subst 11966 6506 11957 12027 12025
refl 11959
law 12029
subst 11965 11957 6506 12028 12030
+ 11939 11950
s 12032
+ 11941 11953
s 12034
= 12035 208
= 1 11961
* 11960 1
* 7440 1
* 6444 1
+ 12039 12040
= 12038 12041
+ 11910 5
* 12043 1
* 11910 1
+ 12045 59
= 12044 12046
all 12047
spec 80 5626 1381
spec 12048 608 12049
spec 12042 11930 12050
refl 11958
law 12052
subst 12037 11958 12032 12051 12053
refl 12033
law 12055
subst 12036 12032 11958 12054 12056
addS 11939 11950
law 12058
subst 11956 12033 11959 12057 12059
subst 11956 11959 11935 12031 12060
+ 11941 208
= 11948 12062
= 1 11953
= 11953 1
* 183 1831
* 266 11929
* 12066 12067
* 614 11921
* 1 12069
= 12070 11946
* 398 11920
= 1 12072
= 12072 1
* 183 5
* 398 12075
* 398 17
* 656 12077
= 12078 666
refl 12076
law 12080
subst 12079 12075 266 1381 12081
+ 11583 9870
+ 9894 12083
+ 5 12084
= 1 12078
= 12078 1
+ 5 9894
* 3353 12088
* 3289 9877
= 12090 1
+ 12088 12083
+ 9877 1
+ 17 11275
= 12093 12094
spec 9152 9894 9153
spec 12095 12083 12096
* 51 12088
* 127 12088
+ 12098 12099
* 51 9877
* 142 9877
+ 12101 12102
= 12103 1
+ 12088 12099
+ 9877 12102
= 12106 12093
= 12102 1
+ 9870 11583
+ 1 9895
= 11243 12110
spec 15 9870 1381
spec 12111 11583 12112
* 127 9894
+ 163 12114
* 142 9872
+ 161 12116
= 12117 1
+ 9870 12114
+ 9895 12116
= 12120 11243
= 12116 1
* 5 448
* 17 9865
= 12124 70
refl 12123
law 12126
subst 12125 448 9872 10281 12127
* 9870 17
* 9895 1
* 17 9741
= 12130 12131
spec 11311 127 11312
spec 12132 17 12133
* 163 17
* 161 127
= 12136 10376
refl 12135
law 12138
subst 12137 163 9870 10617 12139
= 1 12136
* 161 1
* 142 70
= 12142 12143
spec 10592 5 10593
spec 12144 17 12145
subst 12141 12135 12114 12146 12139
subst 12122 12135 12129 12140 12147
subst 12122 12129 12123 12134 12148
subst 12122 12123 11583 12128 12149
refl 12119
law 12151
subst 12121 12114 11583 12150 12152
+ 1 12116
= 12117 12154
refl 12115
law 12156
subst 12155 163 9870 10617 12157
subst 12118 12119 12109 12153 12158
* 142 25
+ 161 9741
= 12160 12161
* 464 8
+ 9743 9409
= 12163 12164
all 12165
spec 74 127 1381
spec 12166 5 12167
spec 12162 9894 12168
subst 12108 12115 12109 12159 12169
subst 12108 12109 12083 12113 12170
refl 12105
law 12172
subst 12107 12099 12083 12171 12173
+ 1 12102
= 12103 12175
= 12101 1
* 51 9894
+ 232 12178
+ 4546 10663
= 12180 1
+ 5 12178
+ 17 10663
= 12183 25
spec 56 9894 1381
refl 12182
law 12186
subst 12184 12178 9894 12185 12187
+ 1 10663
= 12180 12189
refl 12179
law 12191
subst 12190 232 5 10677 12192
subst 12181 12182 12088 12188 12193
spec 10684 9894 10690
subst 12177 12179 12088 12194 12195
refl 12100
law 12197
subst 12176 12098 12088 12196 12198
subst 12104 12105 12092 12174 12199
spec 10785 12088 10786
subst 12091 12100 12092 12200 12201
subst 12091 12092 12085 12097 12202
* 3353 12075
* 3289 12077
= 12205 10783
= 12077 1
* 3351 5
* 3353 17
= 12209 1
+ 232 69
+ 4546 448
= 12212 1
+ 5 69
+ 17 448
= 12215 25
refl 12214
law 12217
subst 12216 69 9894 11484 12218
= 12212 11608
refl 12211
law 12221
subst 12220 232 5 10677 12222
subst 12213 12214 12088 12219 12223
= 10764 10767
spec 9416 17 9417
spec 12225 5 12226
subst 12210 12211 12088 12224 12227
= 12077 11211
refl 12075
law 12230
subst 12229 183 3351 3397 12231
subst 12207 12208 12088 12228 12232
refl 12204
law 12234
subst 12206 12075 12088 12233 12235
* 1 12077
= 12078 12237
subst 12238 398 3353 10253 12081
subst 12087 12204 12089 12236 12239
subst 12087 12089 12085 12203 12240
subst 12086 12076 12085 12241 12081
+ 5 9870
* 3351 12243
+ 17 9895
* 3353 12245
= 12246 1
+ 9894 11583
+ 12243 12248
+ 9872 11682
+ 12245 12250
= 12251 1
+ 9870 12248
+ 5 12253
+ 9895 12250
+ 17 12255
= 12256 25
= 12255 1
+ 9894 12109
+ 9895 11682
+ 9872 12260
= 12261 11275
refl 12259
law 12263
subst 12262 12109 12083 12113 12264
+ 9895 11275
+ 9872 11243
= 12266 12267
+ 10004 8
+ 10004 1
+ 5 12270
= 12269 12271
all 12272
spec 34 9870 1381
spec 12273 9894 12274
spec 12268 11583 12275
subst 12258 12259 12084 12265 12276
refl 12254
law 12278
subst 12257 12253 12084 12277 12279
+ 12245 1
+ 17 11243
= 12281 12282
spec 9152 9870 9153
spec 12283 12248 12284
subst 12252 12254 12085 12280 12285
* 51 12243
* 17 12243
+ 12287 12288
* 51 12245
* 127 12245
+ 12290 12291
= 12292 1
+ 12243 12288
+ 12245 12291
= 12295 12281
= 12291 1
+ 69 11718
* 127 9895
+ 448 12299
= 12300 1
+ 9894 11718
+ 9872 12299
= 12303 11275
= 12299 1
* 9894 127
spec 11349 127 11350
* 448 142
= 12308 9733
refl 11728
law 12310
subst 12309 69 9894 11484 12311
= 1 12308
spec 11626 127 11627
subst 12313 11728 11718 12314 12311
subst 12305 11728 12306 12312 12315
subst 12305 12306 11583 12307 12316
refl 12302
law 12318
subst 12304 11718 11583 12317 12319
+ 1 12299
= 12300 12321
refl 12298
law 12323
subst 12322 69 9894 11484 12324
subst 12301 12302 12248 12320 12325
* 127 25
+ 448 353
= 12327 12328
spec 10090 5 10091
spec 12329 9870 12330
subst 12297 12298 12248 12326 12331
refl 12294
law 12333
subst 12296 12288 12248 12332 12334
+ 1 12291
= 12292 12336
= 12290 1
+ 232 11386
* 51 9895
+ 4546 12340
= 12341 1
+ 5 11386
+ 17 12340
= 12344 25
spec 56 9870 1381
refl 12343
law 12347
subst 12345 11386 9870 12346 12348
+ 1 12340
= 12341 12350
refl 12339
law 12352
subst 12351 232 5 10677 12353
subst 12342 12343 12243 12349 12354
spec 10684 9870 10690
subst 12338 12339 12243 12355 12356
refl 12289
law 12358
subst 12337 12287 12243 12357 12359
subst 12293 12294 12249 12335 12360
spec 12225 12243 12226
subst 12247 12289 12249 12361 12362
subst 12247 12249 12085 12286 12363
* 3351 1831
* 3353 11920
= 12366 10764
= 11920 1
* 3353 5
* 3289 17
= 12370 1
+ 232 163
+ 4546 161
= 12373 1
+ 5 163
+ 17 161
= 12376 25
refl 12375
law 12378
subst 12377 163 9870 10617 12379
+ 1 161
= 12373 12381
refl 12372
law 12383
subst 12382 232 5 10677 12384
subst 12374 12375 12243 12380 12385
spec 10785 5 10786
subst 12371 12372 12243 12386 12387
= 11920 11211
refl 1831
law 12390
subst 12389 398 3353 10253 12391
subst 12368 12369 12243 12388 12392
refl 12365
law 12394
subst 12367 1831 12243 12393 12395
* 1 11920
= 12072 12397
refl 12066
law 12399
subst 12398 183 3351 3397 12400
subst 12074 12365 12244 12396 12401
subst 12074 12244 12085 12364 12402
subst 12074 12085 12076 12242 12403
subst 12074 12076 5625 12082 12404
subst 12073 12066 5625 12405 12400
* 7439 1
= 12407 11946
= 1 12069
= 12069 1
* 266 398
* 12411 5625
* 614 656
* 12413 7439
* 1 7439
= 12414 12415
* 614 1
= 12417 12003
spec 66 266 1381
spec 12418 398 12419
refl 12412
law 12421
subst 12416 12411 5625 12420 12422
= 1 12414
* 12413 1
* 614 666
= 12425 12426
* 785 5
* 12428 1
* 785 59
= 12429 12430
all 12431
spec 86 266 1381
spec 12432 398 12433
spec 12427 5625 12434
subst 12424 12412 12067 12435 12422
subst 12410 12412 11887 12423 12436
refl 12067
law 12438
subst 12409 12067 11887 12437 12439
refl 11888
law 12441
subst 12408 11887 12067 12440 12442
subst 12071 5625 12066 12406 12443
* 11920 1
* 6444 12445
* 12072 12417
= 12446 12447
* 6490 59
* 785 1
* 663 12450
= 12449 12451
all 12452
* 4443 59
* 1024 70
= 12454 12455
all 12456
all 12457
spec 454 183 1381
spec 12458 266 12459
spec 12453 1831 12460
spec 12448 11929 12461
subst 12065 12068 11888 12444 12462
refl 11950
law 12464
subst 12064 11950 11888 12463 12465
refl 11944
law 12467
subst 12063 11888 11950 12466 12468
subst 11949 11952 11935 12061 12469
+ 11941 1
= 11942 12471
refl 11940
law 12473
subst 12472 11886 11889 1381 12474
subst 11943 11944 11935 12470 12475
+ 11922 1
* 7440 12477
+ 11941 12039
= 12478 12479
* 11910 8
+ 11911 12045
= 12481 12482
all 12483
spec 74 5626 1381
spec 12484 11930 12485
spec 12480 1 12486
subst 11938 11940 11935 12476 12487
mp 11936 11937 12488
intro 12489
mp 11928 11932 12490
intro 12491
mp 11919 1381 12492
intro 12493
gen 12494
mp 11892 11908 12495
intro 12496
dne 12497
mp 11885 1381 12498
intro 12499
gen 12500
mp 11786 11876 12501
intro 12502
dne 12503
mp 11783 1381 12504
intro 12505
gen 12506
mp 478 1381 12507
intro 12508
dne 12509
intro 12510
intro 12511
intro 12512
intro 12513
gen 12514
gen 12515
gen 12516
gen 12517
mp 501 11773 12518
intro 12519
* 9865 69
= 12521 1
* 127 83
* 127 69
* 142 12524
= 12525 1
* 127 10192
* 161 163
= 1 12528
spec 12144 70 12145
refl 450
law 12531
subst 12529 450 12527 12530 12532
= 12525 9741
= 12524 1
* 17 163
= 1 12536
= 12536 1
= 12536 70
refl 10192
law 12540
subst 12539 70 11211 11335 12541
subst 12538 11716 11579 11737 12542
subst 12537 10192 11579 12543 12541
* 17 64
= 12114 1
* 1 69
= 12123 59
refl 12547
law 12549
subst 12548 69 9894 11484 12550
* 11211 5
spec 11327 5 11328
* 70 5
= 12135 11211
refl 12554
law 12556
subst 12555 70 11211 11335 12557
= 1 12135
spec 11310 5 11340
subst 12559 12554 12545 12560 12557
subst 12546 12554 12552 12558 12561
subst 12546 12552 12547 12553 12562
subst 12546 12547 11579 12551 12563
= 12524 353
refl 83
law 12566
subst 12565 59 64 11303 12567
subst 12535 12545 11579 12564 12568
subst 12535 11579 10192 12544 12569
refl 12523
law 12571
subst 12534 83 10192 12570 12572
subst 12526 12527 450 12533 12573
spec 10591 59 10594
subst 12522 12523 450 12574 12575
gen 12576
gen 12577
gen 12578
gen 12579
mp 455 12520 12580
intro 12581
spec 437 1 1381
mp 344 12583 1381
* 183 1
* 17 11208
s 12586
= 12585 12587
imp 12588 89
all 12589
imp 12590 89
s 59
* 6 12592
= 12593 441
spec 12589 12592 1381
s 64
* 208 12596
* 1 1
* 1 12598
s 12599
= 12597 12600
subst 1769 5 208 1381 1771
* 6 5
s 12603
* 279 12604
= 12605 1
+ 12598 12599
+ 12598 12607
+ 12598 12608
+ 1 12609
+ 1 12610
+ 1 12611
+ 51 12612
+ 51 12613
* 208 208
* 208 12615
s 12616
* 6 6
* 6 12618
s 12619
= 1 12620
= 12620 1
+ 12613 51
+ 439 440
+ 439 12624
+ 439 12625
+ 5 12626
+ 5 12627
+ 5 12628
+ 51 12629
+ 12630 51
= 12631 1
+ 12612 51
+ 51 12633
+ 12629 51
+ 51 12635
= 12636 231
= 12635 1
+ 51 12611
+ 1 12639
spec 10720 12611 10722
+ 12611 51
+ 1 12642
+ 12628 51
+ 5 12644
= 12645 8
= 12644 1
+ 51 12610
+ 1 12648
spec 10720 12610 10722
+ 12610 51
+ 1 12651
+ 12627 51
+ 5 12653
= 12654 8
= 12653 1
+ 51 12609
+ 1 12657
spec 10720 12609 10722
+ 12609 51
+ 1 12660
+ 12626 51
+ 5 12662
= 12663 8
= 12662 1
+ 51 12608
+ 12598 12666
+ 439 231
+ 439 1
+ 51 12669
= 12668 12670
+ 11208 8
+ 11208 1
+ 5 12673
= 12672 12674
all 12675
spec 34 12598 1381
spec 12676 51 12677
spec 12671 12608 12678
+ 12608 51
+ 12598 12680
+ 12625 51
+ 439 12682
= 12683 12669
= 12682 1
+ 51 12607
+ 12598 12686
spec 12671 12607 12678
+ 12607 51
+ 12598 12689
+ 12624 51
+ 439 12691
= 12692 12669
= 12691 1
+ 51 12599
+ 12598 12695
spec 12671 12599 12678
+ 12599 51
+ 12598 12698
+ 440 51
+ 439 12700
= 12701 12669
+ 440 1
+ 1 440
= 12703 12704
spec 15 12599 1381
spec 12705 51 12706
refl 12699
law 12708
subst 12702 12698 12695 12707 12709
+ 12624 1
+ 439 12703
= 12711 12712
+ 11208 5
+ 12714 1
= 12715 12672
all 12716
spec 23 12598 1381
spec 12717 12599 12718
spec 12713 51 12719
subst 12694 12699 12696 12710 12720
subst 12694 12696 12686 12697 12721
refl 12690
law 12723
subst 12693 12689 12686 12722 12724
+ 12625 1
+ 439 12711
= 12726 12727
spec 12717 12607 12718
spec 12728 51 12729
subst 12685 12690 12687 12725 12730
subst 12685 12687 12666 12688 12731
refl 12681
law 12733
subst 12684 12680 12666 12732 12734
+ 12626 1
+ 439 12726
= 12736 12737
spec 12717 12608 12718
spec 12738 51 12739
subst 12665 12681 12667 12735 12740
subst 12665 12667 12657 12679 12741
refl 12661
law 12743
subst 12664 12660 12657 12742 12744
+ 12627 1
+ 5 12736
= 12746 12747
spec 22 12609 9195
spec 12748 51 12749
subst 12656 12661 12658 12745 12750
subst 12656 12658 12648 12659 12751
refl 12652
law 12753
subst 12655 12651 12648 12752 12754
+ 12628 1
+ 5 12746
= 12756 12757
spec 22 12610 9195
spec 12758 51 12759
subst 12647 12652 12649 12755 12760
subst 12647 12649 12639 12650 12761
refl 12643
law 12763
subst 12646 12642 12639 12762 12764
+ 12629 1
+ 5 12756
= 12766 12767
spec 22 12611 9195
spec 12768 51 12769
subst 12638 12643 12640 12765 12770
subst 12638 12640 12613 12641 12771
refl 12634
law 12773
subst 12637 12633 12613 12772 12774
+ 12630 1
+ 51 12766
= 12776 12777
spec 11258 12612 11259
spec 12778 51 12779
subst 12632 12634 12614 12775 12780
s 12613
= 1 12631
+ 12613 0
s 12784
+ 12630 0
s 12786
= 12787 208
add0 12613
law 12789
refl 12785
law 12791
subst 12788 12784 12613 12790 12792
addS 12613 0
law 12794
subst 12632 12785 12782 12793 12795
refl 12623
law 12797
subst 12783 12623 12782 12796 12798
= 12620 208
= 12619 1
+ 1 12598
+ 1 12802
+ 51 12803
* 231 12804
+ 5 439
+ 5 12806
+ 51 12807
* 9412 12808
= 12809 1
+ 1 12608
+ 12804 12811
+ 5 12625
+ 12808 12813
= 12814 1
+ 12803 12811
+ 51 12816
+ 12807 12813
+ 51 12818
= 12819 231
= 12818 1
+ 12802 12811
+ 1 12822
+ 12806 12813
+ 5 12824
= 12825 8
= 12824 1
+ 12598 12811
+ 1 12828
+ 439 12813
+ 5 12830
= 12831 8
+ 439 8
+ 5 12669
= 12833 12834
spec 12676 1 12677
spec 12835 12608 12836
refl 12829
law 12838
subst 12832 12828 12610 12837 12839
+ 12806 1
= 12841 12834
spec 22 12598 9195
spec 12842 12811 12843
subst 12827 12829 12611 12840 12844
refl 12823
law 12846
subst 12826 12822 12611 12845 12847
+ 12807 1
+ 5 12841
= 12849 12850
spec 22 12802 9195
spec 12851 12811 12852
subst 12821 12823 12612 12848 12853
refl 12817
law 12855
subst 12820 12816 12612 12854 12856
+ 12808 1
+ 51 12849
= 12858 12859
spec 11258 12803 11259
spec 12860 12811 12861
subst 12815 12817 12613 12857 12862
* 51 12804
* 1 12804
+ 12864 12865
* 51 12808
* 5 12808
+ 12867 12868
= 12869 1
+ 12804 12865
+ 12808 12868
= 12872 12858
= 12868 1
* 1 12803
+ 52 12875
* 5 12807
+ 9246 12877
= 12878 1
+ 1 12875
+ 5 12877
= 12881 8
= 12877 1
* 1 12802
+ 12598 12884
* 5 12806
+ 439 12886
= 12887 12669
* 5 8
+ 439 59
= 12889 12890
spec 73 1 9300
spec 12891 12598 12892
refl 12885
law 12894
subst 12888 12884 12607 12893 12895
spec 12891 12802 12892
subst 12883 12885 12608 12896 12897
refl 12880
law 12899
subst 12882 12875 12608 12898 12900
+ 1 12877
= 12878 12902
refl 12876
law 12904
subst 12903 52 1 9308 12905
subst 12879 12880 12811 12901 12906
spec 9315 12803 9316
subst 12874 12876 12811 12907 12908
refl 12871
law 12910
subst 12873 12865 12811 12909 12911
+ 1 12868
= 12869 12913
= 12867 1
* 51 12803
+ 11383 12916
* 51 12807
+ 11383 12918
= 12919 1
+ 51 12916
+ 51 12918
= 12922 231
= 12918 1
* 51 12802
+ 55 12925
* 51 12806
+ 232 12927
= 12928 1
+ 1 12925
+ 5 12927
= 12931 8
= 12927 1
* 51 12598
+ 55 12934
* 51 439
+ 232 12936
= 12937 1
+ 1 12934
+ 5 12936
= 12940 8
spec 56 12598 1381
refl 12939
law 12943
subst 12941 12934 12598 12942 12944
+ 1 12936
= 12937 12946
refl 12935
law 12948
subst 12947 55 1 9800 12949
subst 12938 12939 12802 12945 12950
spec 10688 1 10689
spec 10687 12598 12952
subst 12933 12935 12802 12951 12953
refl 12930
law 12955
subst 12932 12925 12802 12954 12956
+ 1 12927
= 12928 12958
refl 12926
law 12960
subst 12959 55 1 9800 12961
subst 12929 12930 12803 12957 12962
spec 10687 12802 12952
subst 12924 12926 12803 12963 12964
refl 12921
law 12966
subst 12923 12916 12803 12965 12967
+ 1 12918
= 12919 12969
refl 12917
law 12971
subst 12970 11383 51 11398 12972
subst 12920 12921 12804 12968 12973
spec 11405 12803 11406
subst 12915 12917 12804 12974 12975
refl 12866
law 12977
subst 12914 12864 12804 12976 12978
subst 12870 12871 12812 12912 12979
spec 9416 1 9417
spec 9415 12804 12981
subst 12810 12866 12812 12980 12982
subst 12810 12812 12613 12863 12983
* 231 12615
* 9412 12618
= 12986 9413
= 12618 1
* 231 231
* 9412 9412
= 12990 1
+ 231 12802
spec 11257 12802 11843
* 1 231
+ 11403 12994
* 51 9412
* 5 9412
+ 12996 12997
= 12998 1
+ 231 12994
+ 9412 12997
= 13001 11256
= 12997 1
+ 52 12598
+ 9246 439
+ 1 439
= 13005 13006
refl 13004
law 13008
subst 13007 52 1 9308 13009
spec 9315 1 9316
subst 13003 13004 12802 13010 13011
refl 13000
law 13013
subst 13002 12994 12802 13012 13014
+ 1 12997
= 12998 13016
= 12996 1
+ 11383 232
= 13019 1
+ 51 55
+ 51 232
= 13022 231
refl 13021
law 13024
subst 13023 55 1 9800 13025
+ 1 232
= 13019 13027
refl 11404
law 13029
subst 13028 11383 51 11398 13030
subst 13020 13021 231 13026 13031
spec 11405 1 11406
subst 13018 11404 231 13032 13033
refl 12995
law 13035
subst 13017 11403 231 13034 13036
subst 12999 13000 12992 13015 13037
spec 9415 231 12981
subst 12991 12995 12992 13038 13039
subst 12991 12992 12804 12993 13040
* 231 208
* 9412 6
= 13043 9413
refl 13042
law 13045
subst 13044 208 231 11865 13046
* 1 6
= 12618 13048
refl 12615
law 13050
subst 13049 208 231 11865 13051
subst 12988 13042 12989 13047 13052
subst 12988 12989 12804 13041 13053
refl 12985
law 13055
subst 12987 12615 12804 13054 13056
* 1 12618
= 12619 13058
refl 12616
law 13060
subst 13059 208 231 11865 13061
subst 12801 12985 12805 13057 13062
subst 12801 12805 12613 12984 13063
refl 12617
law 13065
subst 12800 12616 12613 13064 13066
subst 12622 12782 12623 12799 13067
subst 12622 12623 12614 12781 13068
subst 12621 12617 12614 13069 13066
+ 51 231
+ 51 12802
* 13071 13072
+ 51 9412
+ 51 12806
* 13074 13075
= 13076 1
+ 1 12811
+ 51 13078
+ 13072 13079
+ 5 12813
+ 51 13081
+ 13075 13082
= 13083 1
+ 12802 13079
+ 51 13085
+ 12806 13082
+ 51 13087
= 13088 231
= 13087 1
+ 12598 13079
+ 1 13091
+ 439 13082
+ 5 13093
= 13094 8
= 13093 1
+ 12598 13078
+ 51 13097
+ 439 13081
+ 51 13099
= 13100 231
= 13099 1
spec 12835 12811 12836
subst 13102 12829 12611 12840 13103
refl 13098
law 13105
subst 13101 13097 12611 13104 13106
spec 12671 13078 12678
subst 13096 13098 12639 13107 13108
refl 13092
law 13110
subst 13095 13091 12639 13109 13111
spec 12842 13079 12843
subst 13090 13092 12640 13112 13113
subst 13090 12640 12613 12641 13114
refl 13086
law 13116
subst 13089 13085 12613 13115 13117
+ 13075 1
+ 51 12841
= 13119 13120
spec 11258 12802 11259
spec 13121 13079 13122
subst 13084 13086 12614 13118 13123
* 51 13072
* 231 13072
+ 13125 13126
* 51 13075
* 9412 13075
+ 13128 13129
= 13130 1
+ 13072 13126
+ 13075 13129
= 13133 13119
= 13129 1
+ 1 12607
+ 13072 13136
+ 5 12624
+ 13075 13138
= 13139 1
+ 12802 13136
+ 51 13141
+ 12806 13138
+ 51 13143
= 13144 231
= 13143 1
+ 12598 13136
+ 1 13147
+ 439 13138
+ 5 13149
= 13150 8
spec 12835 12607 12836
refl 13148
law 13153
subst 13151 13147 12811 13152 13154
spec 12842 13136 12843
subst 13146 13148 13078 13155 13156
refl 13142
law 13158
subst 13145 13141 13078 13157 13159
spec 13121 13136 13122
subst 13140 13142 13079 13160 13161
* 1 13072
+ 13125 13163
* 5 13075
+ 13128 13165
= 13166 1
+ 13072 13163
+ 13075 13165
= 13169 13119
= 13165 1
+ 52 12884
+ 9246 12886
= 13173 1
+ 1 12884
+ 5 12886
= 13176 8
refl 13175
law 13178
subst 13177 12884 12607 12893 13179
+ 1 12886
= 13173 13181
refl 13172
law 13183
subst 13182 52 1 9308 13184
subst 13174 13175 13136 13180 13185
spec 9315 12802 9316
subst 13171 13172 13136 13186 13187
refl 13168
law 13189
subst 13170 13163 13136 13188 13190
+ 1 13165
= 13166 13192
= 13128 1
+ 11383 12925
+ 11383 12927
= 13196 1
+ 51 12925
+ 51 12927
= 13199 231
refl 13198
law 13201
subst 13200 12925 12802 12954 13202
= 13196 12958
refl 13195
law 13205
subst 13204 11383 51 11398 13206
subst 13197 13198 13072 13203 13207
spec 11405 12802 11406
subst 13194 13195 13072 13208 13209
refl 13164
law 13211
subst 13193 13125 13072 13210 13212
subst 13167 13168 13137 13191 13213
spec 9415 13072 12981
subst 13135 13164 13137 13214 13215
subst 13135 13137 13079 13162 13216
refl 13132
law 13218
subst 13134 13126 13079 13217 13219
+ 1 13129
= 13130 13221
refl 13127
law 13223
subst 13222 13125 13072 13210 13224
subst 13131 13132 13080 13220 13225
* 13074 1
+ 55 9413
= 13227 13228
spec 9416 231 9417
spec 13229 13072 13230
subst 13077 13127 13080 13226 13231
subst 13077 13080 12614 13124 13232
* 208 1
s 13234
* 13071 13235
* 13074 12604
= 13237 13227
= 12604 1
+ 12802 51
+ 12806 51
= 13241 1
+ 51 12598
+ 1 13243
spec 10720 12598 10722
+ 12598 51
+ 1 13246
+ 439 51
+ 5 13248
= 13249 8
= 12669 13006
spec 15 12598 1381
spec 13251 51 13252
refl 13247
law 13254
subst 13250 13246 13243 13253 13255
spec 12842 51 12843
subst 13242 13247 13244 13256 13257
subst 13242 13244 13072 13245 13258
s 12802
= 1 13241
+ 12802 0
s 13262
+ 12806 0
s 13264
= 13265 208
add0 12802
law 13267
refl 13263
law 13269
subst 13266 13262 12802 13268 13270
addS 12802 0
law 13272
subst 13242 13263 13260 13271 13273
refl 13240
law 13275
subst 13261 13240 13260 13274 13276
= 12604 208
= 12603 1
* 231 1
* 9412 5
= 13281 1
+ 55 12598
+ 232 439
= 13284 13006
refl 13283
law 13286
subst 13285 55 1 9800 13287
spec 9415 1 12981
subst 13282 13283 12802 13288 13289
= 12603 64
refl 13234
law 13292
subst 13291 208 231 11865 13293
subst 13279 13280 12802 13290 13294
refl 13235
law 13296
subst 13278 13234 12802 13295 13297
subst 13239 13260 13240 13277 13298
subst 13239 13240 13072 13259 13299
refl 13236
law 13301
subst 13238 13235 13072 13300 13302
* 1 12604
= 12605 13304
s 208
= 279 1
+ 231 51
+ 9412 51
= 13309 1
+ 51 11846
+ 51 11821
= 13312 231
refl 13311
law 13314
subst 13313 11846 231 11848 13315
spec 11257 51 11843
subst 13310 13311 13071 13316 13317
s 231
= 1 13309
+ 231 0
s 13321
+ 9412 0
s 13323
= 13324 208
add0 231
law 13326
refl 13322
law 13328
subst 13325 13321 231 13327 13329
addS 231 0
law 13331
subst 13310 13322 13319 13330 13332
refl 13308
law 13334
subst 13320 13308 13319 13333 13335
= 279 208
refl 13306
law 13338
subst 13337 208 231 11865 13339
subst 13307 13319 13308 13336 13340
subst 13307 13308 13071 13318 13341
* 13306 13235
refl 13343
law 13344
subst 13305 13306 13071 13342 13345
subst 12606 13236 13073 13303 13346
subst 12606 13073 12614 13233 13347
subst 12606 12614 12617 13070 13348
subst 12601 208 5 12602 13349
mp 12594 12595 13350
intro 13351
mp 12591 1381 13352
intro 13353
gen 13354
mp 211 12584 13355
intro 13356
dne 13357
intro 13358
gen 13359
mp 447 12582 13360
intro 13361
spec 213 1 1381
imp 344 2218
spec 204 0 1381
spec 13364 1 13365
mp 344 13366 1381
mp 2217 13367 2140
intro 13368
mp 207 13363 13369
intro 13370
gen 13371
mp 438 13362 13372
intro 13373
imp 425 89
all 13375
= 7832 17
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 711 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
* 208 5
spec 415 13387 1381
spec 13386 17 13388
imp 719 89
all 13390
imp 13391 89
spec 13390 1 1381
imp 7839 719
* 481 1
+ 13395 5
= 13396 266
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 5302 13401
imp 13402 89
imp 13403 5311
all 13404
= 418 614
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 256 13410
imp 13411 89
= 614 258
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 256 13417
imp 13418 89
imp 13412 13419
all 13420
all 13421
spec 429 127 1381
spec 13422 17 13423
spec 13405 5 13424
spec 13394 1 13425
mp 425 13426 1381
mp 265 13393 13427
intro 13428
mp 13392 1381 13429
intro 13430
gen 13431
mp 13376 13389 13432
intro 13433
dne 13434
gen 13435
gen 13436
gen 13437
mp 436 13374 13438
intro 13439
mp 424 1381 7978
intro 13441
dne 13442
mp 256 1381 13443
mp 422 1381 1381
intro 13445
intro 13446
mp 424 1381 13447
intro 13448
dne 13449
spec 560 1 1381
= 464 1
= 1 7991
subst 13453 418 142 1381 8002
subst 13452 418 258 8003 13454
mp 259 13451 13455
intro 13456
mp 562 1381 13457
intro 13458
gen 13459
mp 421 13450 13460
intro 13461
dne 13462
mp 262 13444 13463
intro 13464
intro 13465
gen 13466
gen 13467
gen 13468
gen 13469
mp 430 13440 13470
intro 13471
= 404 183
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 402 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 414 13482
all 13483
= 7 183
imp 13485 89
all 13486
imp 13487 89
+ 12585 5
= 13489 0
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13488 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
ind 414
+ 58 0
= 13501 0
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 335 13506
imp 13507 89
spec 13497 0 1381
mp 335 1381 11788
* 208 0
+ 13511 0
= 13512 0
spec 13503 0 1381
* 6 0
+ 13515 0
= 13516 1
mul0 208
law 13518
add0 13511
law 13520
subst 13517 13511 0 13519 13521
mp 13513 13514 13522
intro 13523
mp 13505 13510 13524
intro 13525
mp 13508 13509 13526
intro 13527
mp 13499 13500 13528
+ 666 5
= 13530 398
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 10880 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
mp 408 1381 1381
intro 13541
intro 13542
mp 410 1381 13543
intro 13544
dne 13545
+ 8039 5
= 13547 656
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 10967 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
= 6 398
imp 13558 89
= 5550 656
imp 13560 89
all 13561
imp 13562 89
+ 666 183
= 13564 398
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13563 13569
imp 13570 89
spec 13555 6 1381
imp 4344 89
= 926 5
imp 13574 89
all 13575
imp 13576 89
imp 13573 13577
imp 3551 13578
spec 225 6 1381
spec 13579 398 13580
mp 7163 13581 1381
mp 13559 13582 1381
mp 13563 1381 13583
+ 403 6
= 13585 183
spec 13566 1 1381
+ 663 183
= 13588 1
s 404
s 8024
= 13591 208
refl 13590
law 13593
subst 13592 404 17 1381 13594
addS 403 5
law 13596
subst 13589 13590 183 13595 13597
mp 13586 13587 13598
intro 13599
mp 13568 13584 13600
intro 13601
mp 13571 13572 13602
intro 13603
mp 13557 1381 13604
intro 13605
+ 666 0
= 13607 398
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 8766 13612
imp 13613 89
spec 13555 0 1381
spec 335 127 1381
mp 8766 1381 13616
* 398 208
+ 13618 0
= 13619 183
spec 13609 208 1381
+ 8462 0
= 13622 1
+ 403 398
= 8303 1
+ 64 1
+ 64 183
= 13626 13627
= 1 656
= 1 183
subst 13630 6 398 1381 4355
refl 398
law 13632
subst 13629 398 6 13631 13633
+ 58 6
refl 13635
law 13636
subst 13628 6 398 13634 13637
subst 13625 13585 183 13598 13638
mulS 398 1
law 13640
add0 13618
law 13642
subst 13623 13618 13624 13641 13643
subst 13623 13624 183 13639 13644
mp 13620 13621 13645
intro 13646
mp 13611 13617 13647
intro 13648
mp 13614 13615 13649
intro 13650
mp 13557 1381 13651
intro 13652
mp 13559 13606 13653
intro 13654
dne 13655
mp 13557 1381 13656
intro 13657
gen 13658
mp 407 13546 13659
intro 13660
dne 13661
intro 13662
mp 410 1381 8193
intro 13664
dne 13665
mp 402 13663 13666
mp 13540 1381 13667
intro 13668
gen 13669
mp 413 1381 13670
intro 13671
dne 13672
intro 13673
gen 13674
mp 13484 13529 13675
gen 13676
mp 416 13472 13677
intro 13678
= 8 398
imp 13680 89
all 13681
imp 13682 89
imp 13683 383
imp 344 13684
all 13685
imp 13686 387
imp 13687 89
imp 13688 89
imp 344 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 395 13694
all 13695
= 8 0
imp 13697 89
all 13698
imp 13699 89
imp 13700 383
imp 344 13701
all 13702
imp 13703 215
imp 13704 89
imp 13705 89
imp 344 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
ind 395
= 59 183
imp 13713 89
all 13714
imp 13715 89
imp 13700 13716
imp 344 13717
all 13718
imp 117 89
imp 13719 13720
imp 13721 89
imp 13722 89
imp 335 13723
imp 13724 89
spec 13709 208 1381
= 231 0
imp 13727 89
all 13728
imp 13729 89
spec 196 0 1381
imp 123 344
imp 340 13732
all 13733
spec 140 51 1381
spec 13734 1 13735
spec 13733 0 13736
mp 344 13737 1381
mp 13700 13738 1381
mp 13730 13731 13739
intro 13740
dne 13741
intro 13742
intro 13743
gen 13744
mp 13719 1381 13745
mp 117 13746 3531
intro 13747
mp 13722 13510 13748
intro 13749
mp 13725 13726 13750
intro 13751
mp 13711 13712 13752
= 8 656
imp 13754 89
all 13755
imp 13756 89
imp 13757 383
imp 344 13758
all 13759
imp 730 89
imp 13760 13761
imp 13762 89
imp 13763 89
imp 344 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
* 5 183
= 231 13770
imp 13771 89
all 13772
imp 13773 89
* 17 398
= 59 13775
imp 13776 89
all 13777
imp 13778 89
imp 13683 13779
imp 344 13780
all 13781
= 128 13770
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13782 13787
imp 13788 89
imp 13789 89
imp 13774 13790
imp 13791 89
spec 13767 13048 1381
= 231 183
imp 13794 89
all 13795
imp 13796 89
spec 351 1 1381
spec 350 6 13798
mp 344 13799 1381
spec 335 5 1381
mp 13797 13800 13801
mp 13774 1381 13802
imp 13630 89
= 70 127
imp 13805 89
all 13806
imp 13807 89
= 70 163
imp 13809 89
all 13810
imp 13811 89
imp 13808 13812
spec 364 1 1381
spec 363 5 13814
spec 13813 183 13815
imp 463 274
imp 344 13817
spec 13818 1 1381
mp 344 13819 1381
spec 366 17 11090
spec 224 183 8559
mp 13683 13822 1381
mp 13804 13823 1381
mp 402 13821 13824
mp 379 13820 13825
mp 383 13816 13826
mp 13779 1381 13827
intro 13828
= 64 13770
spec 13777 5 1381
= 11211 13775
subst 1138 1 183 1381 1861
* 1 398
= 403 13834
spec 66 183 1381
spec 13835 5 13836
subst 13832 183 1 13833 13837
mp 13830 13831 13838
intro 13839
mp 13779 1381 13840
intro 13841
mp 13804 13829 13842
intro 13843
dne 13844
intro 13845
intro 13846
gen 13847
mp 13782 1381 13848
= 8 13770
imp 13850 89
all 13851
imp 13852 89
spec 2205 1 2206
spec 8719 13048 13854
mp 136 13855 1381
spec 374 1 1381
spec 373 6 13857
mp 13797 13858 13801
mp 13853 13856 13859
mp 13786 13849 13860
intro 13861
mp 13789 13803 13862
intro 13863
mp 13792 13793 13864
intro 13865
intro 13866
mp 136 1381 1381
intro 13868
intro 13869
mp 388 1381 13870
intro 13871
dne 13872
mp 136 13867 13873
intro 13874
mp 386 1381 1381
intro 13876
intro 13877
mp 388 1381 13878
intro 13879
dne 13880
mp 386 13875 13881
intro 13882
mp 389 1381 1381
intro 13884
intro 13885
mp 391 1381 13886
intro 13887
dne 13888
mp 389 13883 13889
intro 13890
mp 391 1381 7120
intro 13892
dne 13893
mp 344 13891 13894
intro 13895
mp 392 13896 1381
mp 13769 1381 13897
intro 13898
gen 13899
mp 394 1381 13900
intro 13901
dne 13902
intro 13903
gen 13904
mp 13696 13753 13905
gen 13906
mp 397 13679 13907
intro 13908
+ 9249 1
= 13910 69
imp 13911 89
all 13912
imp 13913 89
= 25 9249
imp 13915 89
all 13916
imp 13917 89
= 128 10077
imp 13919 89
all 13920
imp 13921 89
+ 10077 1
= 13923 5
imp 13924 89
all 13925
imp 13926 89
imp 13927 136
imp 13922 13928
spec 8720 9246 8721
spec 13929 59 13930
= 5 9246
spec 2759 9246 2760
= 1 9249
refl 9246
law 13935
subst 13934 9246 5 9272 13936
mp 13932 13933 13937
mp 13918 13931 13938
= 13923 163
imp 13940 89
all 13941
imp 13942 89
imp 344 13943
imp 10902 13944
= 162 2209
imp 13946 89
all 13947
imp 13948 89
imp 123 13949
imp 3446 13950
all 13951
= 2194 127
imp 13953 89
all 13954
imp 13955 89
* 464 17
+ 13957 1
= 13958 163
imp 13959 89
all 13960
imp 13961 89
imp 123 13962
imp 13956 13963
all 13964
all 13965
spec 172 5 1381
spec 13966 5 13967
spec 13952 51 13968
spec 13945 1 13969
mp 7155 13970 7157
mp 344 13971 1381
mp 13914 13939 13972
intro 13973
gen 13974
gen 13975
mp 375 13909 13976
intro 13977
+ 3376 1
= 13979 11821
imp 13980 89
all 13981
imp 13982 89
= 3317 18
imp 13984 89
all 13985
imp 13986 89
imp 13987 2983
all 13988
spec 181 5 1381
spec 13989 1 13990
spec 179 51 13991
= 184 11821
imp 13993 89
all 13994
imp 13995 89
= 13979 183
imp 13997 89
all 13998
imp 13999 89
+ 3381 1
= 14001 398
imp 14002 89
all 14003
imp 14004 89
= 14001 5
imp 14006 89
all 14007
imp 14008 89
imp 3551 14009
imp 14005 14010
+ 3301 1
= 14012 17
imp 14013 89
all 14014
imp 14015 89
= 14012 5
imp 14017 89
all 14018
imp 14019 89
imp 123 14020
imp 14016 14021
all 14022
spec 140 11821 1381
spec 14023 6 14024
spec 14011 11846 14025
= 11821 6
imp 11824 14009
spec 125 11821 1381
spec 14028 6 14029
subst 13630 6 9412 11836 4355
subst 11824 9412 6 14031 11822
mp 14027 14030 14032
mp 14000 14026 14033
= 7 11821
imp 14035 89
all 14036
imp 14037 89
= 760 183
imp 14039 89
all 14040
imp 14041 89
imp 201 3551
imp 14042 14043
spec 4717 208 4718
spec 14044 11846 14045
mp 188 14046 1381
= 208 11846
spec 3560 11846 3561
subst 11849 11846 231 11848 11863
subst 3559 231 11846 14050 11865
mp 14048 14049 14051
mp 14038 14047 14052
mp 13996 14034 14053
mp 13983 13992 14054
intro 14055
gen 14056
gen 14057
mp 368 13978 14058
intro 14059
= 9741 448
imp 14061 89
all 14062
imp 14063 89
* 127 64
= 14065 69
spec 14062 64 1381
* 142 9894
= 14068 1
* 353 5
* 2209 17
= 14071 11211
refl 14070
law 14073
subst 14072 353 17 1381 14074
= 1 14071
spec 10592 1 10593
spec 10122 5 14077
subst 14076 14070 14065 14078 14074
subst 14069 14070 69 14075 14079
mp 14066 14067 14080
intro 14081
mp 14064 1381 14082
intro 14083
gen 14084
mp 356 1381 14085
intro 14086
dne 14087
intro 14088
gen 14089
gen 14090
gen 14091
mp 365 14060 14092
intro 14093
+ 11383 1
= 14095 69
imp 14096 89
all 14097
imp 14098 89
= 231 11383
imp 14100 89
all 14101
imp 14102 89
= 14095 5
imp 14104 89
all 14105
imp 14106 89
imp 14107 344
imp 14103 14108
spec 13734 11383 13735
spec 14109 59 14110
= 51 11383
spec 1824 11383 1825
= 1 11383
refl 11383
law 14115
subst 14114 11383 51 11398 14116
mp 14112 14113 14117
mp 14103 14111 14118
= 14095 163
imp 14120 89
all 14121
imp 14122 89
imp 344 14123
imp 589 14124
= 8777 2209
imp 14126 89
all 14127
imp 14128 89
imp 123 14129
imp 459 14130
all 14131
spec 8792 5 8793
spec 14132 51 14133
spec 14125 1 14134
mp 340 14135 1381
mp 344 14136 1381
mp 14099 14119 14137
intro 14138
intro 14139
gen 14140
gen 14141
mp 352 14094 14142
intro 14143
imp 112 335
spec 190 0 1381
spec 14145 1 14146
mp 112 14147 2223
gen 14148
mp 336 14144 14149
intro 14150
= 0 239
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 237 14156
imp 14157 89
= 0 289
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 287 14163
imp 14164 89
imp 1683 14165
= 0 303
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 302 14171
imp 14172 89
imp 1738 14173
imp 14174 89
imp 14166 14175
imp 14176 89
imp 7191 14177
imp 250 14178
all 14179
all 14180
imp 14158 89
imp 14181 14182
imp 14183 89
imp 14184 89
imp 14158 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
spec 328 0 1381
* 51 0
s 14192
= 231 14193
imp 14194 89
all 14195
imp 14196 89
* 1 14193
+ 14198 0
= 0 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14197 14204
imp 14205 89
* 183 0
s 14207
= 7 14208
imp 14209 89
all 14210
imp 14211 89
* 1 14208
+ 14213 5
= 0 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14212 14219
imp 14220 89
* 281 0
s 14222
= 280 14223
imp 14224 89
all 14225
imp 14226 89
* 1 14223
+ 14228 6
= 0 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14227 14234
imp 14235 89
imp 882 14236
= 7 14223
imp 14238 89
all 14239
imp 14240 89
+ 14228 5
= 0 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 883 14249
imp 14250 89
imp 14237 14251
imp 14252 89
imp 14221 14253
imp 250 14254
all 14255
all 14256
imp 14206 89
imp 14257 14258
imp 14259 89
imp 14260 89
imp 14206 14261
imp 14262 89
spec 14188 0 1381
+ 51 0
= 14265 14193
spec 14195 0 1381
= 14265 1
= 1 14193
= 14193 208
mul0 51
law 14271
refl 14193
law 14273
subst 14270 14192 0 14272 14274
subst 14269 14193 51 14275 14274
add0 51
law 14277
subst 14268 51 14193 14276 14278
mp 14266 14267 14279
intro 14280
mp 14197 1381 14281
* 0 14193
+ 14283 0
= 0 14284
spec 14201 0 1381
= 1 14284
= 14284 1
+ 0 0
add0 0
law 14290
= 14284 11851
= 14283 1
* 0 51
spec 49 51 1381
= 14283 48
refl 14283
law 14297
subst 14296 14193 51 14275 14298
subst 14293 14294 0 14295 14299
refl 14284
law 14301
subst 14292 14283 0 14300 14302
subst 14288 14289 0 14291 14303
subst 14287 14284 0 14304 14302
mp 14285 14286 14305
intro 14306
mp 14203 14282 14307
intro 14308
mp 14206 1381 14309
mp 14257 1381 7219
mp 14206 14311 14309
intro 14312
mp 14260 14310 14313
intro 14314
mp 14263 14264 14315
intro 14316
mp 14190 14191 14317
intro 14318
gen 14319
mp 331 14151 14320
intro 14321
spec 4717 1 4718
spec 3553 5 14323
spec 5900 1 5901
mp 123 14325 1381
mp 202 14326 1381
mp 201 14324 14327
mp 219 14328 1381
mp 7200 7201 14329
intro 14330
dne 14331
intro 14332
intro 14333
gen 14334
gen 14335
mp 230 14322 14336
intro 14337
mp 207 13363 1381
= 657 127
imp 14340 89
all 14341
imp 14342 89
spec 14341 1 1381
+ 656 5
= 14345 1
= 1 148
refl 150
law 14348
subst 14347 150 17 1381 14349
subst 4225 17 150 14350 4234
= 14345 143
+ 51 3377
+ 127 208
+ 142 6
= 1 14355
= 14355 1
+ 142 9412
= 14358 1
+ 51 3316
= 14360 231
spec 3612 1 3613
refl 3292
law 14363
subst 14361 128 3377 14362 14364
spec 3620 1 3626
subst 14359 3292 14353 14365 14366
= 14355 143
refl 14354
law 14369
subst 14368 208 231 11865 14370
subst 14357 3291 14353 14367 14371
subst 14356 14354 14353 14372 14370
+ 3353 1
+ 3289 5
= 14375 1
+ 3289 1
= 14377 3619
spec 11258 127 11259
spec 14378 1 14379
subst 14376 3292 14353 14365 14380
= 14345 13
refl 760
law 14383
subst 14382 398 3353 10253 14384
subst 14346 14374 14353 14381 14385
subst 14346 14353 14354 14373 14386
subst 14352 208 5 12602 14387
subst 14346 150 17 14351 14388
mp 3544 14344 14389
intro 14390
mp 14343 1381 14391
intro 14392
gen 14393
mp 211 14339 14394
intro 14395
dne 14396
mp 3547 1381 14397
intro 14398
= 127 128
= 1 3385
refl 2748
law 14402
subst 14401 2748 17 2899 14403
subst 14400 0 1 2140 14404
subst 4432 25 5 1381 14405
mp 37 1381 14406
intro 14407
dne 14408
mp 3547 1381 14409
intro 14410
mp 207 14399 14411
intro 14412
dne 14413
mp 3547 1381 14414
intro 14415
gen 14416
mp 122 1381 14417
intro 14418
dne 14419
intro 14420
intro 14421
gen 14422
gen 14423
mp 226 14338 14424
intro 14425
imp 201 89
= 8 183
imp 14428 89
all 14429
imp 14430 89
imp 14427 14431
all 14432
imp 221 14433
all 14434
imp 112 89
imp 14436 13700
all 14437
ind 221
mp 112 1381 2223
intro 14440
dne 14441
intro 14442
gen 14443
mp 14438 14439 14444
= 25 398
imp 14446 89
all 14447
imp 14448 89
spec 189 17 3592
imp 13761 463
spec 14451 1 1381
= 657 6
imp 14453 89
all 14454
imp 14455 89
imp 730 14456
spec 190 17 1381
spec 14457 1 14458
mp 136 14459 1381
subst 4714 208 5 12602 14460
mp 3547 1381 14461
intro 14462
mp 387 14452 14463
mp 379 14450 14464
subst 13757 208 5 12602 14465
mp 14449 1381 14466
intro 14467
gen 14468
mp 211 14339 14469
intro 14470
dne 14471
mp 14431 1381 14472
intro 14473
spec 112 6 1381
subst 13683 0 1 2140 14475
mp 14431 1381 14476
intro 14477
mp 207 14474 14478
intro 14479
dne 14480
intro 14481
gen 14482
intro 14483
gen 14484
mp 14435 14445 14485
mp 222 14426 14486
intro 14487
= 208 0
imp 14489 89
= 6 208
imp 14491 89
all 14492
imp 14493 89
imp 14490 14494
imp 213 14495
all 14496
= 0 0
imp 14498 89
= 0 208
imp 14500 89
all 14501
imp 14502 89
imp 14499 14503
ind 213
mp 14498 1381 2226
intro 14506
dne 14507
intro 14508
mp 14504 14505 14509
spec 14492 1 1381
mp 3558 14511 3564
intro 14512
intro 14513
intro 14514
gen 14515
mp 14497 14510 14516
mp 214 14488 14517
intro 14518
mp 201 14324 1381
spec 124 5 2906
subst 1769 5 1 1381 1771
mp 1138 14521 14522
mp 219 14520 14523
mp 7200 7201 14524
intro 14525
intro 14526
gen 14527
gen 14528
mp 205 14519 14529
intro 14530
nz 1
law 14532
+ 5 208
= 14534 2904
+ 1 6
= 14536 11851
= 6 0
imp 14537 14538
+ 1 183
= 14540 13
= 183 5
imp 14541 14542
all 14543
spec 46 208 1381
spec 14544 0 14545
spec 14539 5 14546
+ 17 6
= 14548 1
subst 11806 5 2904 2913 1381
+ 17 9412
= 14551 1
+ 17 231
= 14553 11815
spec 9497 51 9498
spec 14554 1 14555
subst 14552 10719 11803 11813 14556
= 14548 25
refl 14534
law 14559
subst 14558 208 231 11865 14560
subst 14549 10718 11803 14557 14561
subst 14549 11803 7 11841 14562
subst 14549 7 2904 14550 14563
mp 14535 14547 14564
mp 14489 14533 14565
mp 89 1381 14566
intro 14567
gen 14568
mp 194 1381 14569
intro 14570
dne 14571
intro 14572
gen 14573
mp 197 14531 14574
intro 14575
spec 14040 1 1381
+ 398 5
= 14578 208
= 1 150
refl 25
law 14581
subst 14580 25 5 1381 14582
subst 1769 5 25 14583 1771
= 14578 1
+ 51 42
s 25
s 150
= 1 14588
= 14588 1
+ 42 51
+ 5 127
+ 14592 51
= 14593 1
+ 1 3351
spec 10720 17 10722
+ 1 3376
+ 5 3381
= 14598 8
refl 14597
law 14600
subst 14599 3376 3351 3380 14601
+ 14592 1
= 14603 9495
spec 22 17 9195
spec 14604 51 14605
subst 14594 14597 14595 14602 14606
subst 14594 14595 14586 14596 14607
s 42
= 1 14593
+ 42 0
s 14611
+ 14592 0
s 14613
= 14614 208
add0 42
law 14616
refl 14612
law 14618
subst 14615 14611 42 14617 14619
addS 42 0
law 14621
subst 14594 14612 14609 14620 14622
refl 14591
law 14624
subst 14610 14591 14609 14623 14625
= 14588 208
spec 3378 1 3379
refl 14587
law 14629
subst 14627 25 42 14628 14630
subst 14590 14609 14591 14626 14631
subst 14590 14591 14586 14608 14632
subst 14589 14587 14586 14633 14630
+ 3353 5
= 14635 1
+ 51 150
= 14637 231
refl 11815
law 14639
subst 14638 25 42 14628 14640
= 14374 3292
spec 11258 17 11259
spec 14642 1 14643
subst 14636 11815 14586 14641 14644
= 14578 13
refl 184
law 14647
subst 14646 183 3351 3397 14648
subst 14585 11814 14586 14645 14649
subst 14585 14586 14587 14634 14650
subst 14579 25 5 14584 14651
mp 185 14577 14652
intro 14653
mp 14042 1381 14654
intro 14655
gen 14656
mp 122 1381 14657
intro 14658
dne 14659
intro 14660
gen 14661
gen 14662
mp 191 14576 14663
intro 14664
spec 145 1 1381
+ 128 5
= 14667 18
= 3317 128
= 3316 127
imp 14669 14670
= 6659 8
= 2419 5
imp 14672 14673
all 14674
spec 40 128 1381
spec 14675 17 14676
spec 14671 5 14677
+ 3316 17
= 14679 1
+ 1 14592
+ 148 5
= 1 14682
= 14682 1
+ 3279 5
= 14685 1
+ 5 3377
spec 32 127 9513
+ 17 3316
= 14689 25
refl 9495
law 14691
subst 14690 128 3377 14362 14692
+ 3279 1
+ 17 143
= 14694 14695
spec 9152 127 9153
spec 14696 1 14697
subst 14686 9495 14687 14693 14698
subst 14686 14687 14681 14688 14699
= 14682 13
spec 3612 5 3613
refl 174
law 14703
subst 14701 150 14592 14702 14704
subst 14684 14603 14681 14700 14705
subst 14683 174 14681 14706 14704
+ 3377 5
+ 5 142
+ 14709 17
= 14710 1
+ 1 150
+ 5 148
= 14713 8
refl 14712
law 14715
subst 14714 150 14592 14702 14716
+ 14709 1
= 14718 3295
spec 22 127 9195
spec 14719 5 14720
subst 14711 14712 14681 14717 14721
= 14679 42
refl 14667
law 14724
subst 14723 128 3377 14362 14725
subst 14680 14708 14681 14722 14726
subst 14680 14681 174 14707 14727
subst 14680 174 18 1381 14728
mp 14668 14678 14729
mp 129 14666 14730
intro 14731
mp 147 1381 14732
intro 14733
gen 14734
mp 177 1381 14735
intro 14736
dne 14737
intro 14738
gen 14739
gen 14740
gen 14741
mp 182 14665 14742
intro 14743
* 464 127
+ 14745 1
= 14746 161
imp 14747 89
all 14748
imp 14749 89
* 266 142
+ 14751 1
= 14752 14745
imp 14753 89
all 14754
imp 14755 89
+ 9870 9741
+ 14745 14757
= 14758 161
spec 14754 14757 1381
+ 9895 64
+ 14751 14761
= 14762 10376
= 1 3461
refl 571
law 14765
subst 14764 571 142 1381 14766
subst 7993 142 571 14767 7995
* 3461 5
+ 9895 14769
+ 14751 14770
* 3461 1
= 14771 14772
= 1 3316
refl 128
law 14775
subst 14774 128 17 1381 14776
subst 4225 17 128 14777 4234
= 14771 1
+ 9870 10004
+ 9076 14780
+ 64 14781
* 571 128
* 3461 3316
= 1 14784
= 14784 1
+ 5 464
* 14787 3377
+ 17 266
* 14789 14709
= 14790 1
+ 64 9870
+ 9076 10004
+ 14792 14793
+ 9894 9895
* 142 266
+ 9095 14796
+ 14795 14797
= 14798 1
+ 9870 14793
+ 64 14800
+ 9895 14797
+ 9894 14802
= 14803 9913
+ 9895 9122
+ 9095 11243
= 14805 14806
spec 12273 9076 12274
spec 14807 10004 14808
refl 14801
law 14810
subst 14804 14800 14781 14809 14811
+ 14795 1
+ 9894 11243
= 14813 14814
spec 10024 9870 10025
spec 14815 14793 14816
subst 14799 14801 14782 14812 14817
* 5 3377
* 464 3377
+ 14819 14820
* 17 14709
* 266 14709
+ 14822 14823
= 14824 1
+ 14792 14820
+ 14795 14823
= 14827 14813
= 14823 1
+ 9409 14745
+ 9714 14751
= 14831 1
+ 9076 14745
+ 9095 14751
= 14834 9122
spec 9721 127 9722
refl 14833
law 14837
subst 14835 14745 10004 14836 14838
+ 1 14751
= 14831 14840
refl 14830
law 14842
subst 14841 9409 9076 9723 14843
subst 14832 14833 14793 14839 14844
* 266 8
+ 9714 9720
= 14846 14847
* 614 8
* 614 5
+ 14850 12417
= 14849 14851
all 14852
spec 74 464 1381
spec 14853 1 14854
spec 14848 127 14855
subst 14829 14830 14793 14845 14856
refl 14826
law 14858
subst 14828 14820 14793 14857 14859
+ 1 14823
= 14824 14861
= 14822 1
+ 59 9870
+ 69 9895
= 14865 12110
refl 14864
law 14867
subst 14866 59 64 11303 14868
spec 9263 1 9264
spec 72 127 14870
subst 14863 14864 14792 14869 14871
refl 14821
law 14873
subst 14862 14819 14792 14872 14874
subst 14825 14826 14794 14860 14875
* 14789 1
+ 70 9720
= 14877 14878
* 150 1
+ 353 59
= 14880 14881
all 14882
spec 80 5 1381
spec 14883 464 14884
spec 14879 3377 14885
subst 14791 14821 14794 14876 14886
subst 14791 14794 14782 14818 14887
* 14787 128
* 14789 3316
= 14890 14877
refl 14889
law 14892
subst 14891 128 3377 14362 14893
* 1 3316
= 14784 14895
spec 9356 5 9357
refl 14783
law 14898
subst 14896 571 14787 14897 14899
subst 14786 14889 14788 14894 14900
subst 14786 14788 14782 14888 14901
subst 14785 14783 14782 14902 14899
+ 9076 9870
+ 64 14904
+ 10004 14905
+ 9095 9895
+ 9894 14907
+ 14796 14908
= 14909 1
+ 10004 14904
+ 64 14911
+ 14796 14907
+ 9894 14913
= 14914 9913
= 14913 1
+ 10004 9870
+ 9076 14917
+ 14796 9895
+ 9095 14919
= 14920 9122
+ 14796 1
+ 1 14796
= 14922 14923
spec 15 10004 1381
spec 14924 9870 14925
refl 14918
law 14927
subst 14921 14917 14780 14926 14928
+ 14796 9122
+ 9095 14922
= 14930 14931
* 464 614
+ 14933 8
+ 14933 1
+ 5 14935
= 14934 14936
all 14937
spec 34 10004 1381
spec 14938 9076 14939
spec 14932 9870 14940
subst 14916 14918 14781 14929 14941
refl 14912
law 14943
subst 14915 14911 14781 14942 14944
+ 14796 9913
+ 9894 14922
= 14946 14947
spec 14938 64 14939
spec 14948 14904 14949
subst 14910 14912 14782 14945 14950
* 571 1
+ 9870 14952
+ 10004 14953
+ 14796 14770
= 14955 14922
= 14770 1
+ 64 9076
+ 9870 14958
+ 9894 9095
+ 9895 14960
= 14961 1
+ 9870 9076
+ 64 14963
+ 9895 9095
+ 9894 14965
= 14966 9913
spec 12111 9076 12112
refl 14964
law 14969
subst 14967 14963 14904 14968 14970
+ 9895 9913
= 14972 14814
spec 12273 64 12274
spec 14973 9076 14974
subst 14962 14964 14905 14971 14975
= 14770 11243
= 14769 1
* 14787 1
* 14789 5
= 14980 1
+ 59 9409
+ 69 9714
= 14983 1
+ 64 9409
+ 9894 9714
= 14986 9913
refl 14985
law 14988
subst 14987 9409 9076 9723 14989
= 14983 9727
refl 14982
law 14992
subst 14991 59 64 11303 14993
subst 14984 14985 14958 14990 14994
spec 14879 1 14885
subst 14981 14982 14958 14995 14996
= 14769 64
refl 14952
law 14999
subst 14998 571 14787 14897 15000
subst 14978 14979 14958 14997 15001
refl 14953
law 15003
subst 14977 14952 14958 15002 15004
subst 14957 14959 14905 14976 15005
refl 14954
law 15007
subst 14956 14953 14905 15006 15008
+ 1 14770
= 14771 15010
+ 14745 14953
refl 15012
law 15013
subst 15011 14745 10004 14836 15014
subst 14779 14954 14906 15009 15015
subst 14779 14906 14782 14951 15016
subst 14779 14782 14783 14903 15017
subst 14773 128 17 14778 15018
subst 14763 571 142 14768 15019
mp 14759 14760 15020
intro 15021
mp 14756 1381 15022
intro 15023
gen 15024
mp 131 1381 15025
intro 15026
dne 15027
mp 14750 1381 15028
intro 15029
gen 15030
mp 146 1381 15031
intro 15032
dne 15033
intro 15034
intro 15035
gen 15036
gen 15037
gen 15038
gen 15039
mp 173 14744 15040
intro 15041
+ 3281 1
= 15043 148
imp 15044 89
all 15045
imp 15046 89
+ 1171 1
= 15048 3281
imp 15049 89
all 15050
imp 15051 89
+ 3281 8
= 15053 148
spec 15050 8 1381
+ 1171 18
= 15056 3377
= 15056 3462
= 15056 1
+ 5 3286
+ 1 15060
+ 571 128
+ 3461 3316
= 1 15063
= 15063 1
+ 14787 3377
+ 14789 14709
= 15067 1
+ 1 3286
+ 5 15069
spec 32 3286 9513
+ 464 3377
+ 5 15072
+ 266 14709
+ 17 15074
= 15075 25
= 15074 1
+ 1 3281
+ 5 1171
= 15079 8
spec 9356 127 9357
refl 15078
law 15082
subst 15080 3281 3286 15081 15083
+ 614 8
+ 5 3471
= 15085 15086
all 15087
spec 34 464 1381
spec 15088 1 15089
spec 3368 127 15090
subst 15077 15078 15069 15084 15091
refl 15073
law 15093
subst 15076 15072 15069 15092 15094
+ 14789 1
+ 17 3366
= 15096 15097
spec 9152 464 9153
spec 15098 3377 15099
subst 15068 15073 15070 15095 15100
subst 15068 15070 15061 15071 15101
+ 14787 128
+ 14789 3316
= 15104 15096
refl 15103
law 15106
subst 15105 128 3377 14362 15107
+ 1 3316
= 15063 15109
refl 15062
law 15111
subst 15110 571 14787 14897 15112
subst 15065 15103 15066 15108 15113
subst 15065 15066 15061 15102 15114
subst 15064 15062 15061 15115 15112
+ 3286 13
+ 142 266
+ 15118 9204
= 15119 1
+ 1 14787
+ 127 15121
+ 5 14789
+ 142 15123
= 15124 1
+ 127 14787
+ 1 15126
+ 142 14789
+ 5 15128
= 15129 8
+ 142 25
= 15131 14695
spec 3624 5 3625
spec 15132 464 15133
refl 15127
law 15135
subst 15130 15126 15060 15134 15136
spec 3296 14787 9657
subst 15125 15127 15061 15137 15138
+ 464 13
+ 127 15140
+ 266 9204
+ 142 15142
= 15143 143
= 15142 1
+ 1 571
+ 5 3461
= 15147 8
refl 15146
law 15149
subst 15148 571 14787 14897 15150
spec 3368 5 15090
subst 15145 15146 15121 15151 15152
refl 15141
law 15154
subst 15144 15140 15121 15153 15155
+ 15118 1
+ 142 3366
= 15157 15158
+ 571 1
= 15160 3621
all 15161
spec 23 127 1381
spec 15162 464 15163
spec 15159 13 15164
subst 15120 15141 15122 15156 15165
subst 15120 15122 15061 15139 15166
+ 3286 8
+ 15118 18
= 15169 15157
refl 15168
law 15171
subst 15170 8 13 9455 15172
+ 1 18
= 15056 15174
refl 15053
law 15176
subst 15175 3281 3286 15081 15177
subst 15059 15168 15117 15173 15178
subst 15059 15117 15061 15167 15179
subst 15059 15061 15062 15116 15180
subst 15058 128 17 14778 15181
subst 15057 571 142 14768 15182
mp 15054 15055 15183
intro 15184
mp 15052 1381 15185
intro 15186
gen 15187
mp 131 1381 15188
intro 15189
dne 15190
mp 15047 1381 15191
intro 15192
gen 15193
mp 146 1381 15194
intro 15195
dne 15196
intro 15197
intro 15198
gen 15199
gen 15200
gen 15201
gen 15202
mp 160 15042 15203
intro 15204
= 3294 17
spec 13954 8 1381
+ 464 18
= 15208 1
= 15208 13
= 1 2419
subst 15211 3316 127 1381 6788
refl 127
law 15213
subst 11045 127 3316 15212 15214
+ 1 14709
+ 2419 5
= 1 15217
= 15217 1
+ 6956 5
= 15220 1
+ 5 3611
spec 32 142 9513
+ 17 571
= 15224 25
spec 3307 1 3308
refl 3295
law 15227
subst 15225 143 3611 15226 15228
+ 6956 1
+ 17 2194
= 15230 15231
spec 9152 142 9153
spec 15232 1 15233
subst 15221 3295 15222 15229 15234
subst 15221 15222 15216 15223 15235
= 15217 13
spec 3307 5 3308
refl 3317
law 15239
subst 15237 3316 14709 15238 15240
subst 15219 14718 15216 15236 15241
subst 15218 3317 15216 15242 15240
+ 142 13
+ 464 9204
= 15245 1
+ 5 2419
= 15247 8
refl 15109
law 15249
subst 15248 3316 14709 15238 15250
spec 3369 1 3370
spec 3623 5 15252
subst 15246 15109 15216 15251 15253
= 15208 2194
refl 3294
law 15256
subst 15255 8 13 9455 15257
subst 15209 15244 15216 15254 15258
subst 15209 15216 3317 15243 15259
subst 15210 3316 127 15215 15260
subst 15209 128 17 14778 15261
mp 15206 15207 15262
intro 15263
mp 13956 1381 15264
intro 15265
gen 15266
mp 131 1381 15267
intro 15268
dne 15269
mp 2983 1381 15270
intro 15271
gen 15272
mp 131 1381 15273
intro 15274
dne 15275
intro 15276
intro 15277
gen 15278
gen 15279
gen 15280
mp 141 15205 15281
intro 15282
= 2904 1
spec 121 0 1381
= 2748 1
subst 15286 5 1 1381 2910
mp 15284 15285 15287
intro 15288
intro 15289
gen 15290
gen 15291
mp 126 15283 15292
intro 15293
= 11846 208
spec 115 51 1381
subst 1136 208 231 11865 3564
subst 11850 231 208 15297 11848
mp 15295 15296 15298
intro 15299
gen 15300
mp 118 15294 15301
intro 15302
spec 110 1 1381
spec 3 1 1381
mp 3 15304 15305
intro 15306
gen 15307
mp 113 15303 15308
intro 15309
= 11851 1
spec 105 0 1381
mp 15311 15312 11855
intro 15313
gen 15314
mp 108 15310 15315
intro 15316
* 1 0
= 15318 0
spec 100 0 1381
mul0 1
law 15321
mp 15319 15320 15322
intro 15323
gen 15324
mp 103 15317 15325
intro 15326
spec 95 1 1381
mp 56 15328 9800
intro 15329
gen 15330
mp 98 15327 15331
intro 15332
spec 90 51 1381
mp 53 15334 9308
intro 15335
gen 15336
mp 93 15333 15337
intro 15338
* 69 208
* 5 208
* 17 15341
= 15340 15342
imp 84 15343
all 15344
* 59 0
* 5 15318
= 15346 15347
ind 84
* 69 0
= 15350 1
* 5 0
= 2240 70
= 1 15352
refl 15318
law 15355
subst 15354 15318 0 15322 15356
refl 15352
law 15358
subst 15353 0 15318 15357 15359
= 1 2240
mul0 5
law 15362
subst 15361 15352 0 15363 15359
subst 2217 15352 15347 15360 15364
mul0 59
law 15366
subst 15351 0 15347 15365 15367
mp 15348 15349 15368
* 448 6
= 15370 1
+ 82 69
* 448 5
+ 15373 448
= 15374 1
+ 83 69
+ 12524 448
= 15377 1
+ 59 5
* 17 15379
+ 69 17
* 127 15381
= 15382 353
* 17 6
= 1 15384
mulS 5 1
law 15386
refl 15341
law 15388
subst 15385 15341 15379 15387 15389
refl 15380
law 15391
subst 15383 15379 15341 15390 15392
= 1 15382
+ 69 1
* 127 15395
+ 12524 353
= 15396 15397
spec 10090 59 10091
spec 15398 5 15399
subst 15394 15380 15376 15400 15392
subst 15378 15380 15342 15393 15401
= 15374 11608
refl 15372
law 15404
subst 15403 82 83 1381 15405
subst 15375 15376 15342 15402 15406
mulS 69 1
law 15408
subst 15371 15372 15342 15407 15409
intro 15410
gen 15411
mp 15345 15369 15412
gen 15413
gen 15414
mp 87 15339 15415
intro 15416
* 1200 5
= 15418 1
* 1 18
* 5 1200
= 15421 1
+ 11211 64
+ 9870 9894
= 15424 1
+ 70 64
+ 163 9894
= 15427 2175
spec 66 1 1381
spec 65 5 15429
refl 15426
law 15431
subst 15428 64 59 15430 15432
+ 1 9894
= 15424 15434
spec 65 17 15429
refl 15423
law 15437
subst 15435 11211 70 15436 15438
subst 15425 15426 77 15433 15439
* 5 128
+ 9870 59
= 15441 15442
spec 73 17 9300
spec 15443 5 15444
subst 15422 15423 77 15440 15445
* 1200 1
* 1 1200
= 15447 15448
spec 66 18 1381
spec 15449 1 15450
subst 15419 15420 77 15446 15451
gen 15452
gen 15453
gen 15454
mp 81 15417 15455
intro 15456
* 17 14534
* 17 208
+ 69 15459
= 15458 15460
imp 72 15461
all 15462
* 5 11851
+ 59 15352
= 15464 15465
ind 72
* 17 2904
= 15468 1
= 69 1
+ 59 0
+ 69 0
= 15472 15395
refl 15471
law 15474
subst 15473 0 15352 15364 15475
= 1 15472
add0 59
law 15478
subst 15477 15471 59 15479 15475
subst 15470 15471 15465 15476 15480
= 15468 70
refl 15464
law 15483
subst 15482 11851 1 11855 15484
subst 15469 59 15465 15481 15485
mp 15466 15467 15486
* 127 14548
= 15488 1
* 17 9
s 18
* 127 15491
= 15492 1
+ 68 17
* 127 18
+ 15495 127
= 15496 1
+ 71 17
+ 448 163
+ 15499 127
= 15500 1
+ 70 17
+ 69 15502
+ 163 127
+ 448 15504
+ 448 1
= 15505 15506
* 127 6
= 1 15508
mulS 17 1
law 15510
refl 15459
law 15512
subst 15509 15459 15502 15511 15513
refl 15503
law 15515
subst 15507 15502 15459 15514 15516
+ 15499 1
+ 448 2175
= 15518 15519
+ 9865 5
+ 15521 1
+ 9865 8
= 15522 15523
all 15524
spec 23 69 1381
spec 15525 70 15526
spec 15520 17 15527
subst 15501 15503 15460 15517 15528
= 15496 3377
refl 15494
law 15531
subst 15530 68 71 1381 15532
subst 15497 15498 15460 15529 15533
mulS 17 8
law 15535
subst 15493 15494 15460 15534 15536
= 15488 353
addS 5 1
law 15539
refl 15458
law 15541
subst 15538 14534 9 15540 15542
subst 15489 15490 15460 15537 15543
intro 15544
gen 15545
mp 15463 15487 15546
gen 15547
gen 15548
mp 75 15457 15549
intro 15550
= 15341 13387
imp 65 15552
all 15553
= 15318 48
ind 65
= 15352 1
subst 2160 48 0 2158 2162
subst 15557 0 48 15558 15322
mp 15555 15556 15559
= 15384 1
= 15381 1
+ 64 5
* 6 17
= 1 15564
spec 62 1 1381
spec 61 5 15566
refl 13387
law 15568
subst 15565 13387 15563 15567 15569
= 15381 42
refl 15379
law 15572
subst 15571 59 64 1381 15573
subst 15562 15563 13387 15570 15574
subst 15561 15379 13387 15575 15387
intro 15576
gen 15577
mp 15554 15560 15578
gen 15579
mp 67 15551 15580
intro 15581
* 6 208
+ 15341 208
= 15583 15584
imp 61 15585
all 15586
+ 15318 0
= 13511 15588
ind 61
= 13515 1
+ 15352 0
= 1 15592
add0 15318
law 15594
refl 15588
law 15596
subst 15593 15588 15318 15595 15597
subst 2217 15318 15588 15598 15357
subst 15591 0 15588 15599 13519
mp 15589 15590 15600
* 183 6
= 15602 1
+ 12075 183
= 15604 1
+ 60 6
+ 69 5
+ 15607 183
= 15608 1
+ 60 5
s 15610
+ 15607 17
s 15612
= 15613 1
+ 15379 1
s 15615
+ 15381 5
s 15617
= 15618 1
+ 15379 208
+ 15381 6
= 15621 14536
refl 15620
law 15623
subst 15622 15379 15341 15390 15624
= 1 15621
addS 15379 1
law 15627
subst 15626 15620 15616 15628 15624
subst 15619 15620 15584 15625 15629
= 15613 208
+ 15607 1
+ 15395 5
= 15632 15633
+ 541 1
+ 15506 5
= 15635 15636
all 15637
spec 29 59 1381
spec 15638 1 15639
spec 15634 5 15640
refl 15611
law 15642
subst 15631 15610 15615 15641 15643
subst 15614 15616 15584 15630 15644
addS 60 5
law 15646
subst 15609 15611 15584 15645 15647
= 15604 14540
subst 15649 58 60 1381 13637
subst 15605 15606 15584 15648 15650
mulS 6 1
law 15652
subst 15603 13635 15584 15651 15653
intro 15654
gen 15655
mp 15587 15601 15656
gen 15657
mp 63 15582 15658
intro 15659
* 51 208
= 15661 208
imp 56 15662
all 15663
= 14192 0
ind 56
mp 15665 15666 14272
* 51 6
= 15668 1
+ 55 51
+ 232 51
= 15671 1
+ 55 0
s 15673
+ 232 0
s 15675
= 15676 1
s 55
= 233 208
refl 15678
law 15680
subst 15679 55 1 1381 15681
= 15676 208
add0 55
law 15684
refl 15674
law 15686
subst 15683 15673 55 15685 15687
subst 15677 15678 208 15682 15688
addS 55 0
law 15690
subst 15672 15674 208 15689 15691
mulS 51 1
law 15693
subst 15669 15670 208 15692 15694
intro 15695
gen 15696
mp 15664 15667 15697
mp 57 15660 15698
intro 15699
= 9246 1
+ 15318 1
+ 15352 5
= 15703 1
= 15703 13
refl 15702
law 15706
subst 15705 15318 0 15322 15707
subst 15704 2 1 15305 15708
mulS 1 0
law 15710
subst 15701 15702 1 15709 15711
gen 15712
mp 54 15700 15713
intro 15714
* 0 208
= 15716 0
imp 49 15717
all 15718
* 0 0
= 15720 0
ind 49
mul0 0
law 15723
mp 15721 15722 15724
* 0 6
= 15726 1
+ 48 0
+ 2159 0
= 15729 1
add0 48
law 15731
subst 15730 48 0 1381 15732
mulS 0 1
law 15734
subst 15727 15728 0 15733 15735
intro 15736
gen 15737
mp 15719 15725 15738
mp 50 15715 15739
intro 15740
= 128 25
imp 15742 4223
= 143 8
= 142 5
imp 15744 15745
all 15746
spec 40 17 1381
spec 15747 5 15748
spec 15743 1 15749
= 150 1
= 14592 1
spec 14 5 11847
subst 15752 13 8 15753 1381
subst 15751 42 8 15754 14628
mp 36 15750 15755
intro 15756
gen 15757
gen 15758
gen 15759
mp 47 15741 15760
intro 15761
+ 17 208
= 15763 14534
imp 15764 37
imp 38 15765
all 15766
= 2904 11851
imp 15768 119
ind 38
subst 15286 11851 1 11855 1381
subst 2098 2904 1 15771 2913
intro 15772
mp 15769 15770 15773
= 14587 9
inj 25 8
law 15776
+ 127 6
= 15778 1
subst 15779 14534 9 15540 1381
= 1 15778
addS 17 1
law 15782
refl 15763
law 15784
subst 15781 15763 14587 15783 15785
subst 14590 15763 9 15780 15786
mp 15775 15777 15787
mp 36 1381 15788
intro 15789
intro 15790
gen 15791
mp 15767 15774 15792
gen 15793
gen 15794
mp 41 15762 15795
intro 15796
+ 127 18
= 15798 1
+ 1200 5
= 15800 1
+ 9204 1
+ 3601 1
= 15803 9940
spec 9152 17 9153
spec 15804 1 15805
= 15800 13
spec 3378 5 3379
refl 19
law 15809
subst 15807 18 9204 15808 15810
subst 15801 15802 31 15806 15811
= 1 15800
+ 1200 1
= 15814 9939
spec 3319 5 3320
spec 15815 1 15816
subst 15813 19 20 15817 15810
subst 15799 19 31 15812 15818
gen 15819
gen 15820
gen 15821
mp 35 15797 15822
intro 15823
+ 17 13
+ 150 17
= 1 15826
spec 3319 1 3320
spec 9151 5 15828
refl 26
law 15830
subst 15827 26 15825 15829 15831
= 15798 128
refl 20
law 15834
subst 15833 8 13 9455 15835
subst 15799 15825 26 15832 15836
subst 15801 20 26 15837 15817
gen 15838
gen 15839
gen 15840
mp 30 15824 15841
intro 15842
+ 18 208
+ 17 14534
= 15844 15845
imp 21 15846
all 15847
+ 8 0
+ 5 11851
= 15849 15850
ind 21
+ 18 0
= 15853 1
= 18 25
refl 11851
law 15856
subst 2905 11851 1 11855 15857
refl 8
law 15859
subst 15855 1 11851 15858 15860
add0 8
law 15862
subst 15854 8 15850 15861 15863
mp 15851 15852 15864
+ 1200 6
= 15866 1
s 19
s 15800
= 15869 1
s 20
s 15798
= 15872 1
+ 17 9
+ 127 15491
= 15875 128
= 1 14548
subst 15877 14534 9 15540 14560
refl 15874
law 15879
subst 15876 9 14534 15878 15880
= 1 15875
addS 17 8
law 15883
subst 15882 15874 15871 15884 15880
subst 15873 15874 15845 15881 15885
= 15869 208
refl 15868
law 15888
subst 15887 19 20 1381 15889
subst 15870 15871 15845 15886 15890
addS 18 1
law 15892
subst 15867 15868 15845 15891 15893
intro 15894
gen 15895
mp 15848 15865 15896
gen 15897
gen 15898
mp 24 15843 15899
intro 15900
= 14534 11798
imp 14 15902
all 15903
= 11851 2
ind 14
+ 0 5
= 1 15907
refl 2
law 15909
subst 15908 2 1 15305 15910
subst 15284 1 2 15911 11855
mp 15905 15906 15912
= 15491 1
s 13
= 1 11801
spec 11 1 1381
spec 10 5 15917
subst 15916 11798 15915 15918 11867
= 15491 208
refl 9
law 15921
subst 15920 8 13 1381 15922
subst 15914 15915 11798 15919 15923
subst 14549 9 11798 15924 15540
intro 15925
gen 15926
mp 15904 15913 15927
gen 15928
mp 16 15901 15929
intro 15930
+ 6 208
s 14534
= 15932 15933
imp 10 15934
all 15935
+ 208 0
= 15937 11852
ind 10
+ 6 0
= 15940 1
subst 14491 1 11851 15858 3564
add0 208
law 15943
subst 15941 208 11852 15942 15944
mp 15938 15939 15945
+ 183 6
= 15947 1
s 7
s 11804
= 15950 1
s 9
s 15491
= 15953 208
refl 15952
law 15955
subst 15954 9 14534 15878 15956
= 15950 208
refl 15949
law 15959
subst 15958 7 9 1381 15960
subst 15951 15952 15933 15957 15961
addS 6 1
law 15963
subst 15948 15949 15933 15962 15964
intro 15965
gen 15966
mp 15936 15946 15967
gen 15968
mp 12 15931 15969
intro 15970
+ 0 208
= 15972 208
imp 3 15973
all 15974
= 14289 0
ind 3
mp 15976 15977 14291
+ 0 6
= 15979 1
s 2
s 15907
= 15982 208
refl 15981
law 15984
subst 15983 2 1 1381 15985
addS 0 1
law 15987
subst 15980 15981 208 15986 15988
intro 15989
gen 15990
mp 15975 15978 15991
mp 4 15971 15992"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))))) :=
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
