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
  peanis_table% "v n6
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n13
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
v n3
* 8 19
s 20
= 18 21
imp 22 13
all 23
imp 24 13
v n4
* 2 21
+ 27 1
= 26 28
imp 29 13
all 30
imp 31 13
imp 32 13
imp 25 33
imp 34 13
z
s 36
s 37
+ 38 2
* 37 1
s 40
= 39 41
imp 42 13
all 43
imp 44 13
* 2 41
+ 46 37
= 7 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
v n8
= 9 55
imp 56 13
all 57
imp 58 13
v n20
* 1 60
s 61
+ 62 2
s 8
* 64 19
s 65
= 63 66
imp 67 13
all 68
imp 69 13
* 2 66
+ 71 61
= 26 72
imp 73 13
all 74
imp 75 13
imp 76 13
imp 70 77
imp 78 13
imp 35 79
imp 59 80
all 81
all 82
s 26
+ 84 2
s 0
* 86 1
s 87
= 85 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 26
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 83 102
imp 103 13
imp 104 13
imp 54 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 37 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 37
imp 122 13
all 123
imp 124 13
= 2 36
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 37 36
* 131 131
+ 132 37
+ 36 133
* 134 134
+ 135 36
+ 19 136
* 137 137
+ 138 19
+ 37 139
* 140 140
+ 141 37
+ 2 142
* 143 143
+ 144 2
= 7 145
imp 146 13
imp 130 147
imp 148 13
imp 149 13
imp 113 150
imp 151 13
imp 152 13
all 153
imp 154 13
imp 155 13
all 156
imp 157 13
imp 35 158
imp 16 159
all 160
all 161
imp 162 13
imp 6 163
imp 164 13
imp 165 13
all 166
imp 167 13
imp 168 13
all 169
imp 170 13
v n5
s 172
+ 173 2
* 37 0
s 175
= 174 176
imp 177 13
all 178
imp 179 13
v n7
* 2 176
+ 182 172
= 181 183
imp 184 13
all 185
imp 186 13
imp 187 13
imp 180 188
imp 189 13
s 19
+ 191 2
v n11
= 192 193
imp 194 13
all 195
imp 196 13
v n9
* 191 198
s 199
= 9 200
imp 201 13
all 202
imp 203 13
v n10
* 2 200
+ 206 7
= 205 207
imp 208 13
all 209
imp 210 13
imp 211 13
imp 204 212
imp 213 13
s 191
* 215 198
s 216
= 18 217
imp 218 13
all 219
imp 220 13
* 2 217
+ 222 1
= 205 223
imp 224 13
all 225
imp 226 13
imp 227 13
imp 221 228
imp 229 13
+ 19 7
* 231 231
+ 232 19
= 172 233
= 26 5
v n18
s 236
= 9 237
imp 238 13
all 239
imp 240 13
s 198
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 205
= 247 248
imp 249 13
all 250
imp 251 13
= 2 37
imp 253 13
= 2 242
imp 254 255
imp 252 256
all 257
imp 258 13
imp 246 259
imp 260 13
* 242 2
= 262 236
imp 263 13
all 264
imp 265 13
= 262 7
imp 267 13
all 268
imp 269 13
imp 270 13
imp 266 271
imp 272 13
imp 273 13
imp 261 274
imp 275 13
v n21
s 277
v n12
* 278 279
v n14
= 280 281
+ 55 181
* 283 283
+ 284 55
+ 198 285
* 286 286
+ 287 198
+ 205 288
* 289 289
+ 290 205
+ 193 291
* 292 292
+ 293 193
+ 279 294
* 295 295
+ 296 279
s 297
+ 298 2
v n15
s 300
* 301 236
s 302
= 299 303
imp 304 13
all 305
imp 306 13
v n19
* 2 303
+ 309 297
= 308 310
imp 311 13
all 312
imp 313 13
imp 314 13
imp 307 315
imp 316 13
+ 7 1
* 318 318
+ 319 7
+ 19 320
* 321 321
+ 322 19
+ 26 323
* 324 324
+ 325 26
+ 172 326
* 327 327
+ 328 172
+ 0 329
* 330 330
+ 331 0
s 332
+ 333 2
* 11 236
s 335
= 334 336
imp 337 13
all 338
imp 339 13
* 2 336
+ 341 332
= 308 342
imp 343 13
all 344
imp 345 13
imp 346 13
imp 340 347
imp 348 13
* 193 26
* 205 172
+ 198 7
+ 55 19
+ 181 2
+ 0 1
+ 354 355
* 356 356
+ 357 354
+ 353 358
* 359 359
+ 360 353
+ 352 361
* 362 362
+ 363 352
+ 351 364
* 365 365
+ 366 351
+ 350 367
* 368 368
+ 369 350
= 10 370
imp 371 13
imp 349 372
imp 373 13
imp 374 13
imp 317 375
imp 376 13
imp 377 13
imp 282 378
imp 379 13
imp 380 13
all 381
imp 382 13
imp 383 13
all 384
imp 385 13
imp 386 13
all 387
imp 388 13
imp 389 13
all 390
imp 391 13
imp 392 13
all 393
imp 394 13
imp 395 13
all 396
imp 397 13
imp 398 13
all 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
imp 407 13
all 408
imp 409 13
imp 410 13
all 411
imp 412 13
imp 413 13
all 414
imp 415 13
imp 416 13
all 417
imp 418 13
imp 276 419
imp 276 13
* 8 172
s 422
= 18 423
imp 424 13
all 425
imp 426 13
* 2 423
+ 428 1
= 0 429
imp 430 13
all 431
imp 432 13
imp 433 13
imp 427 434
imp 435 13
+ 7 5
* 437 437
+ 438 7
+ 19 439
* 440 440
+ 441 19
+ 26 442
* 443 443
+ 444 26
+ 172 445
* 446 446
+ 447 172
= 0 448
imp 449 13
all 450
imp 451 13
imp 452 13
all 453
imp 454 13
imp 455 13
all 456
imp 457 13
imp 458 13
all 459
imp 460 13
imp 461 13
all 462
imp 463 13
imp 464 13
all 465
imp 466 13
imp 467 13
imp 436 468
imp 469 13
imp 421 470
imp 471 13
imp 420 472
imp 473 13
imp 35 474
imp 241 475
all 476
all 477
imp 478 13
imp 235 479
imp 480 13
imp 481 13
imp 234 482
imp 483 13
imp 484 13
all 485
imp 486 13
imp 487 13
all 488
imp 489 13
imp 490 13
all 491
imp 492 13
imp 493 13
all 494
imp 495 13
imp 230 496
imp 214 497
imp 197 498
all 499
all 500
all 501
s 55
* 503 0
s 504
= 85 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 26
= 181 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 172 5
imp 35 467
imp 16 520
all 521
all 522
imp 523 13
imp 519 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
all 530
imp 531 13
imp 532 13
imp 518 533
imp 534 13
imp 535 13
imp 502 536
imp 537 13
imp 538 13
imp 190 539
imp 540 13
imp 541 13
imp 171 542
imp 543 13
= 39 205
imp 545 13
all 546
imp 547 13
= 39 19
imp 549 13
all 550
imp 551 13
= 247 26
imp 553 13
all 554
imp 555 13
= 2 19
imp 254 557
imp 556 558
all 559
imp 560 13
imp 552 561
imp 562 13
= 9 181
imp 564 13
all 565
imp 566 13
* 1 300
s 568
+ 569 2
= 570 66
imp 571 13
all 572
imp 573 13
+ 71 568
= 26 575
imp 576 13
all 577
imp 578 13
imp 579 13
imp 574 580
imp 581 13
imp 35 582
imp 567 583
all 584
all 585
* 173 1
s 587
= 192 588
imp 589 13
all 590
imp 591 13
* 2 588
+ 593 19
= 7 594
imp 595 13
all 596
imp 597 13
imp 598 13
imp 592 599
imp 600 13
imp 601 13
imp 586 602
imp 603 13
imp 604 13
imp 54 605
imp 606 13
imp 607 13
all 608
imp 609 13
imp 610 13
all 611
imp 612 13
* 172 1
+ 7 614
* 172 2
+ 37 616
= 615 617
imp 618 13
all 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
imp 613 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 119 13
all 631
imp 632 13
= 18 19
imp 634 13
all 635
imp 636 13
= 9 0
imp 638 13
all 639
imp 640 13
v n16
* 1 642
s 643
+ 644 2
= 645 66
imp 646 13
all 647
imp 648 13
+ 71 643
= 26 650
imp 651 13
all 652
imp 653 13
imp 654 13
imp 649 655
imp 656 13
imp 35 657
imp 641 658
all 659
all 660
* 84 1
s 662
= 192 663
imp 664 13
all 665
imp 666 13
* 2 663
+ 668 19
= 7 669
imp 670 13
all 671
imp 672 13
imp 673 13
imp 667 674
imp 675 13
imp 676 13
imp 661 677
imp 678 13
imp 679 13
imp 54 680
imp 681 13
imp 682 13
all 683
imp 684 13
imp 685 13
all 686
imp 687 13
* 0 1
+ 7 689
* 0 2
+ 37 691
= 690 692
imp 693 13
all 694
imp 695 13
imp 696 13
all 697
imp 698 13
imp 699 13
imp 688 700
imp 701 13
imp 702 13
all 703
imp 704 13
imp 705 13
imp 637 706
imp 633 707
all 708
= 39 1
imp 710 13
all 711
imp 712 13
= 247 7
imp 714 13
all 715
imp 716 13
= 2 1
imp 254 718
imp 717 719
all 720
imp 721 13
imp 713 722
imp 723 13
= 247 198
imp 725 13
all 726
imp 727 13
* 19 2
= 729 1
imp 730 13
all 731
imp 732 13
imp 733 13
= 114 301
imp 735 13
all 736
imp 737 13
+ 55 2
= 739 36
imp 740 13
all 741
imp 742 13
= 114 181
imp 744 13
all 745
imp 746 13
s 181
+ 748 2
s 642
= 749 750
imp 751 13
all 752
imp 753 13
= 3 36
imp 755 13
all 756
imp 757 13
v n17
= 247 759
imp 760 13
all 761
imp 762 13
= 247 55
imp 764 13
all 765
imp 766 13
imp 763 767
imp 724 768
imp 758 769
all 770
* 55 2
= 772 181
imp 773 13
all 774
imp 775 13
* 198 2
= 777 181
imp 778 13
all 779
imp 780 13
* 198 55
* 782 2
= 783 181
imp 784 13
all 785
imp 786 13
imp 781 787
s 320
+ 789 2
* 37 300
s 791
= 790 792
imp 793 13
all 794
imp 795 13
* 2 792
+ 797 320
= 642 798
imp 799 13
all 800
imp 801 13
imp 802 13
imp 796 803
imp 804 13
+ 26 19
* 806 806
+ 807 26
+ 172 808
* 809 809
+ 810 172
+ 0 811
* 812 812
+ 813 0
+ 181 814
* 815 815
+ 816 181
+ 55 817
* 818 818
+ 819 55
s 820
+ 821 2
* 242 1
s 823
= 822 824
imp 825 13
all 826
imp 827 13
* 2 824
+ 829 820
= 7 830
imp 831 13
all 832
imp 833 13
imp 834 13
imp 828 835
imp 836 13
imp 837 13
imp 805 838
imp 839 13
imp 840 13
all 841
imp 842 13
imp 843 13
all 844
imp 845 13
+ 10 2
= 847 37
imp 848 13
all 849
imp 850 13
= 7 36
imp 851 852
= 55 36
imp 854 852
* 1 236
s 856
+ 857 2
= 858 66
imp 859 13
all 860
imp 861 13
+ 71 856
= 26 863
imp 864 13
all 865
imp 866 13
imp 867 13
imp 862 868
imp 869 13
imp 35 870
imp 59 871
all 872
all 873
= 192 88
imp 875 13
all 876
imp 877 13
+ 93 19
= 7 879
imp 880 13
all 881
imp 882 13
imp 883 13
imp 878 884
imp 885 13
imp 886 13
imp 874 887
imp 888 13
imp 889 13
imp 54 890
imp 891 13
imp 892 13
all 893
imp 894 13
imp 895 13
all 896
imp 897 13
* 2 1
= 899 198
imp 900 13
imp 898 901
imp 902 13
imp 903 13
all 904
imp 905 13
= 39 10
imp 907 13
all 908
imp 909 13
imp 854 13
* 10 2
= 912 1
imp 913 13
all 914
imp 915 13
imp 916 13
imp 911 917
imp 910 918
imp 919 13
imp 906 920
imp 921 13
imp 922 13
imp 855 923
imp 924 13
imp 925 13
imp 853 926
imp 927 13
imp 928 13
all 929
imp 930 13
= 1 36
imp 851 932
= 181 36
imp 934 932
imp 567 871
all 936
all 937
imp 938 602
imp 939 13
imp 940 13
imp 54 941
imp 942 13
imp 943 13
all 944
imp 945 13
imp 946 13
all 947
imp 948 13
= 899 55
imp 950 13
imp 949 951
imp 952 13
imp 953 13
all 954
imp 955 13
imp 934 13
imp 957 917
imp 910 958
imp 959 13
imp 956 960
imp 961 13
imp 962 13
imp 935 963
imp 964 13
imp 965 13
imp 933 966
imp 967 13
imp 968 13
all 969
imp 970 13
= 1 2
imp 971 972
imp 931 973
all 974
all 975
imp 846 976
imp 788 977
imp 776 978
imp 771 979
imp 754 980
imp 747 981
imp 743 982
imp 738 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
imp 734 991
imp 728 992
imp 724 993
imp 709 994
imp 630 995
imp 118 996
imp 563 997
imp 548 998
imp 544 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
= 181 5
s 281
= 9 1012
imp 1013 13
all 1014
imp 1015 13
* 1 277
s 1017
+ 1018 2
= 1019 66
imp 1020 13
all 1021
imp 1022 13
+ 71 1017
= 26 1024
imp 1025 13
all 1026
imp 1027 13
imp 1028 13
imp 1023 1029
imp 1030 13
imp 35 1031
imp 59 1032
all 1033
all 1034
imp 1035 102
imp 1036 13
imp 1037 13
imp 54 1038
imp 1039 13
imp 1040 13
all 1041
imp 1042 13
imp 1043 13
all 1044
imp 1045 13
imp 1046 150
imp 1047 13
imp 1048 13
all 1049
imp 1050 13
imp 1051 13
all 1052
imp 1053 13
imp 35 1054
imp 1016 1055
all 1056
all 1057
imp 1058 13
imp 1011 1059
imp 1060 13
imp 1061 13
all 1062
imp 1063 13
imp 1064 13
all 1065
imp 1066 13
+ 86 2
* 37 181
s 1069
= 1068 1070
imp 1071 13
all 1072
imp 1073 13
* 2 1070
+ 1075 0
= 55 1076
imp 1077 13
all 1078
imp 1079 13
imp 1080 13
imp 1074 1081
imp 1082 13
= 192 279
imp 1084 13
all 1085
imp 1086 13
* 191 205
s 1088
= 9 1089
imp 1090 13
all 1091
imp 1092 13
* 2 1089
+ 1094 7
= 193 1095
imp 1096 13
all 1097
imp 1098 13
imp 1099 13
imp 1093 1100
imp 1101 13
* 215 205
s 1103
= 18 1104
imp 1105 13
all 1106
imp 1107 13
* 2 1104
+ 1109 1
= 193 1110
imp 1111 13
all 1112
imp 1113 13
imp 1114 13
imp 1108 1115
imp 1116 13
s 308
= 9 1118
imp 1119 13
all 1120
imp 1121 13
= 262 308
imp 1123 13
all 1124
imp 1125 13
imp 1126 271
imp 1127 13
imp 1128 13
imp 261 1129
imp 1130 13
imp 1131 419
imp 1131 13
imp 1133 470
imp 1134 13
imp 1132 1135
imp 1136 13
imp 35 1137
imp 1122 1138
all 1139
all 1140
imp 1141 13
imp 235 1142
imp 1143 13
imp 1144 13
imp 234 1145
imp 1146 13
imp 1147 13
all 1148
imp 1149 13
imp 1150 13
all 1151
imp 1152 13
imp 1153 13
all 1154
imp 1155 13
imp 1156 13
all 1157
imp 1158 13
imp 1117 1159
imp 1102 1160
imp 1087 1161
all 1162
all 1163
all 1164
* 242 181
s 1166
= 174 1167
imp 1168 13
all 1169
imp 1170 13
* 2 1167
+ 1172 172
= 55 1173
imp 1174 13
all 1175
imp 1176 13
imp 1177 13
imp 1171 1178
imp 1179 13
imp 1016 520
all 1181
all 1182
imp 1183 13
imp 6 1184
imp 1185 13
imp 1186 13
all 1187
imp 1188 13
imp 1189 13
all 1190
imp 1191 13
imp 1192 13
imp 1180 1193
imp 1194 13
imp 1195 13
imp 1165 1196
imp 1197 13
imp 1198 13
imp 1083 1199
imp 1200 13
imp 1201 13
imp 1067 1202
imp 1203 13
= 39 193
imp 1205 13
all 1206
imp 1207 13
= 39 26
imp 1209 13
all 1210
imp 1211 13
= 247 172
imp 1213 13
all 1214
imp 1215 13
= 2 26
imp 254 1217
imp 1216 1218
all 1219
imp 1220 13
imp 1212 1221
imp 1222 13
= 114 19
imp 1224 13
all 1225
imp 1226 13
imp 59 658
all 1228
all 1229
imp 1230 887
imp 1231 13
imp 1232 13
imp 54 1233
imp 1234 13
imp 1235 13
all 1236
imp 1237 13
imp 1238 13
all 1239
imp 1240 13
imp 1241 700
imp 1242 13
imp 1243 13
all 1244
imp 1245 13
= 18 26
imp 1247 13
all 1248
imp 1249 13
* 1 759
s 1251
+ 1252 2
= 1253 66
imp 1254 13
all 1255
imp 1256 13
+ 71 1251
= 26 1258
imp 1259 13
all 1260
imp 1261 13
imp 1262 13
imp 1257 1263
imp 1264 13
imp 35 1265
imp 641 1266
all 1267
all 1268
imp 1269 677
imp 1270 13
imp 1271 13
imp 54 1272
imp 1273 13
imp 1274 13
all 1275
imp 1276 13
imp 1277 13
all 1278
imp 1279 13
* 181 1
+ 7 1281
* 181 2
+ 37 1283
= 1282 1284
imp 1285 13
all 1286
imp 1287 13
imp 1288 13
all 1289
imp 1290 13
imp 1291 13
imp 1280 1292
imp 1293 13
imp 1294 13
all 1295
imp 1296 13
imp 1297 13
imp 1250 1298
imp 633 1299
all 1300
= 39 7
imp 1302 13
all 1303
imp 1304 13
= 247 19
imp 1306 13
all 1307
imp 1308 13
= 2 7
imp 254 1310
imp 1309 1311
all 1312
imp 1313 13
imp 1305 1314
imp 1315 13
* 7 2
= 1317 205
imp 1318 13
all 1319
imp 1320 13
* 26 2
= 1322 7
imp 1323 13
all 1324
imp 1325 13
imp 1326 13
+ 503 2
= 1328 750
imp 1329 13
all 1330
imp 1331 13
+ 198 2
= 1333 55
imp 1334 13
all 1335
imp 1336 13
s 759
= 749 1338
imp 1339 13
all 1340
imp 1341 13
= 3 198
imp 1343 13
all 1344
imp 1345 13
= 247 236
imp 1347 13
all 1348
imp 1349 13
imp 1350 767
imp 724 1351
imp 1346 1352
all 1353
* 205 2
= 1355 181
imp 1356 13
all 1357
imp 1358 13
* 205 198
* 1360 2
= 1361 181
imp 1362 13
all 1363
imp 1364 13
imp 1359 1365
* 248 642
s 1367
= 790 1368
imp 1369 13
all 1370
imp 1371 13
* 2 1368
+ 1373 320
= 759 1374
imp 1375 13
all 1376
imp 1377 13
imp 1378 13
imp 1372 1379
imp 1380 13
imp 1381 838
imp 1382 13
imp 1383 13
all 1384
imp 1385 13
imp 1386 13
all 1387
imp 1388 13
+ 281 2
= 1390 37
imp 1391 13
all 1392
imp 1393 13
imp 1394 852
* 1 308
s 1396
+ 1397 2
= 1398 66
imp 1399 13
all 1400
imp 1401 13
+ 71 1396
= 26 1403
imp 1404 13
all 1405
imp 1406 13
imp 1407 13
imp 1402 1408
imp 1409 13
imp 35 1410
imp 59 1411
all 1412
all 1413
imp 1414 887
imp 1415 13
imp 1416 13
imp 54 1417
imp 1418 13
imp 1419 13
all 1420
imp 1421 13
imp 1422 13
all 1423
imp 1424 13
imp 1425 901
imp 1426 13
imp 1427 13
all 1428
imp 1429 13
= 39 281
imp 1431 13
all 1432
imp 1433 13
* 281 2
= 1435 1
imp 1436 13
all 1437
imp 1438 13
imp 1439 13
imp 911 1440
imp 1434 1441
imp 1442 13
imp 1430 1443
imp 1444 13
imp 1445 13
imp 855 1446
imp 1447 13
imp 1448 13
imp 1395 1449
imp 1450 13
imp 1451 13
all 1452
imp 1453 13
imp 1394 932
imp 567 1411
all 1456
all 1457
imp 1458 602
imp 1459 13
imp 1460 13
imp 54 1461
imp 1462 13
imp 1463 13
all 1464
imp 1465 13
imp 1466 13
all 1467
imp 1468 13
imp 1469 951
imp 1470 13
imp 1471 13
all 1472
imp 1473 13
imp 957 1440
imp 1434 1475
imp 1476 13
imp 1474 1477
imp 1478 13
imp 1479 13
imp 935 1480
imp 1481 13
imp 1482 13
imp 1455 1483
imp 1484 13
imp 1485 13
all 1486
imp 1487 13
imp 1488 972
imp 1454 1489
all 1490
all 1491
imp 1389 1492
imp 1366 1493
imp 781 1494
imp 1354 1495
imp 1342 1496
imp 747 1497
imp 1337 1498
imp 1332 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
all 1506
s 503
+ 1508 2
= 1509 750
imp 1510 13
all 1511
imp 1512 13
= 1333 503
imp 1514 13
all 1515
imp 1516 13
= 3 242
imp 1518 13
all 1519
imp 1520 13
imp 1521 1352
all 1522
s 248
* 1524 642
s 1525
= 790 1526
imp 1527 13
all 1528
imp 1529 13
* 2 1526
+ 1531 320
= 759 1532
imp 1533 13
all 1534
imp 1535 13
imp 1536 13
imp 1530 1537
imp 1538 13
imp 1539 838
imp 1540 13
imp 1541 13
all 1542
imp 1543 13
imp 1544 13
all 1545
imp 1546 13
imp 1547 1492
imp 1366 1548
imp 781 1549
imp 1523 1550
imp 1342 1551
imp 747 1552
imp 1517 1553
imp 1513 1554
all 1555
all 1556
all 1557
all 1558
all 1559
all 1560
all 1561
imp 1507 1562
imp 1327 1563
imp 1321 1564
imp 1316 1565
imp 1301 1566
imp 1246 1567
imp 1227 1568
imp 1223 1569
imp 1208 1570
imp 1204 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
all 1581
all 1582
all 1507
imp 734 1584
imp 728 1585
imp 724 1586
imp 709 1587
imp 630 1588
imp 118 1589
imp 563 1590
imp 548 1591
imp 544 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 1583 1603
imp 1010 1604"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n6
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n13
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
v n3
* 8 19
s 20
= 18 21
imp 22 13
all 23
imp 24 13
v n4
* 2 21
+ 27 1
= 26 28
imp 29 13
all 30
imp 31 13
imp 32 13
imp 25 33
imp 34 13
z
s 36
s 37
+ 38 2
* 37 1
s 40
= 39 41
imp 42 13
all 43
imp 44 13
* 2 41
+ 46 37
= 7 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
v n8
= 9 55
imp 56 13
all 57
imp 58 13
v n20
* 1 60
s 61
+ 62 2
s 8
* 64 19
s 65
= 63 66
imp 67 13
all 68
imp 69 13
* 2 66
+ 71 61
= 26 72
imp 73 13
all 74
imp 75 13
imp 76 13
imp 70 77
imp 78 13
imp 35 79
imp 59 80
all 81
all 82
s 26
+ 84 2
s 0
* 86 1
s 87
= 85 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 26
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 83 102
imp 103 13
imp 104 13
imp 54 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 37 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 37
imp 122 13
all 123
imp 124 13
= 2 36
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 37 36
* 131 131
+ 132 37
+ 36 133
* 134 134
+ 135 36
+ 19 136
* 137 137
+ 138 19
+ 37 139
* 140 140
+ 141 37
+ 2 142
* 143 143
+ 144 2
= 7 145
imp 146 13
imp 130 147
imp 148 13
imp 149 13
imp 113 150
imp 151 13
imp 152 13
all 153
imp 154 13
imp 155 13
all 156
imp 157 13
imp 35 158
imp 16 159
all 160
all 161
imp 162 13
imp 6 163
imp 164 13
imp 165 13
all 166
imp 167 13
imp 168 13
all 169
imp 170 13
v n5
s 172
+ 173 2
* 37 0
s 175
= 174 176
imp 177 13
all 178
imp 179 13
v n7
* 2 176
+ 182 172
= 181 183
imp 184 13
all 185
imp 186 13
imp 187 13
imp 180 188
imp 189 13
s 19
+ 191 2
v n11
= 192 193
imp 194 13
all 195
imp 196 13
v n9
* 191 198
s 199
= 9 200
imp 201 13
all 202
imp 203 13
v n10
* 2 200
+ 206 7
= 205 207
imp 208 13
all 209
imp 210 13
imp 211 13
imp 204 212
imp 213 13
s 191
* 215 198
s 216
= 18 217
imp 218 13
all 219
imp 220 13
* 2 217
+ 222 1
= 205 223
imp 224 13
all 225
imp 226 13
imp 227 13
imp 221 228
imp 229 13
+ 19 7
* 231 231
+ 232 19
= 172 233
= 26 5
v n18
s 236
= 9 237
imp 238 13
all 239
imp 240 13
s 198
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 205
= 247 248
imp 249 13
all 250
imp 251 13
= 2 37
imp 253 13
= 2 242
imp 254 255
imp 252 256
all 257
imp 258 13
imp 246 259
imp 260 13
* 242 2
= 262 236
imp 263 13
all 264
imp 265 13
= 262 7
imp 267 13
all 268
imp 269 13
imp 270 13
imp 266 271
imp 272 13
imp 273 13
imp 261 274
imp 275 13
v n21
s 277
v n12
* 278 279
v n14
= 280 281
+ 55 181
* 283 283
+ 284 55
+ 198 285
* 286 286
+ 287 198
+ 205 288
* 289 289
+ 290 205
+ 193 291
* 292 292
+ 293 193
+ 279 294
* 295 295
+ 296 279
s 297
+ 298 2
v n15
s 300
* 301 236
s 302
= 299 303
imp 304 13
all 305
imp 306 13
v n19
* 2 303
+ 309 297
= 308 310
imp 311 13
all 312
imp 313 13
imp 314 13
imp 307 315
imp 316 13
+ 7 1
* 318 318
+ 319 7
+ 19 320
* 321 321
+ 322 19
+ 26 323
* 324 324
+ 325 26
+ 172 326
* 327 327
+ 328 172
+ 0 329
* 330 330
+ 331 0
s 332
+ 333 2
* 11 236
s 335
= 334 336
imp 337 13
all 338
imp 339 13
* 2 336
+ 341 332
= 308 342
imp 343 13
all 344
imp 345 13
imp 346 13
imp 340 347
imp 348 13
* 193 26
* 205 172
+ 198 7
+ 55 19
+ 181 2
+ 0 1
+ 354 355
* 356 356
+ 357 354
+ 353 358
* 359 359
+ 360 353
+ 352 361
* 362 362
+ 363 352
+ 351 364
* 365 365
+ 366 351
+ 350 367
* 368 368
+ 369 350
= 10 370
imp 371 13
imp 349 372
imp 373 13
imp 374 13
imp 317 375
imp 376 13
imp 377 13
imp 282 378
imp 379 13
imp 380 13
all 381
imp 382 13
imp 383 13
all 384
imp 385 13
imp 386 13
all 387
imp 388 13
imp 389 13
all 390
imp 391 13
imp 392 13
all 393
imp 394 13
imp 395 13
all 396
imp 397 13
imp 398 13
all 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
imp 407 13
all 408
imp 409 13
imp 410 13
all 411
imp 412 13
imp 413 13
all 414
imp 415 13
imp 416 13
all 417
imp 418 13
imp 276 419
imp 276 13
* 8 172
s 422
= 18 423
imp 424 13
all 425
imp 426 13
* 2 423
+ 428 1
= 0 429
imp 430 13
all 431
imp 432 13
imp 433 13
imp 427 434
imp 435 13
+ 7 5
* 437 437
+ 438 7
+ 19 439
* 440 440
+ 441 19
+ 26 442
* 443 443
+ 444 26
+ 172 445
* 446 446
+ 447 172
= 0 448
imp 449 13
all 450
imp 451 13
imp 452 13
all 453
imp 454 13
imp 455 13
all 456
imp 457 13
imp 458 13
all 459
imp 460 13
imp 461 13
all 462
imp 463 13
imp 464 13
all 465
imp 466 13
imp 467 13
imp 436 468
imp 469 13
imp 421 470
imp 471 13
imp 420 472
imp 473 13
imp 35 474
imp 241 475
all 476
all 477
imp 478 13
imp 235 479
imp 480 13
imp 481 13
imp 234 482
imp 483 13
imp 484 13
all 485
imp 486 13
imp 487 13
all 488
imp 489 13
imp 490 13
all 491
imp 492 13
imp 493 13
all 494
imp 495 13
imp 230 496
imp 214 497
imp 197 498
all 499
all 500
all 501
s 55
* 503 0
s 504
= 85 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 26
= 181 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 172 5
imp 35 467
imp 16 520
all 521
all 522
imp 523 13
imp 519 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
all 530
imp 531 13
imp 532 13
imp 518 533
imp 534 13
imp 535 13
imp 502 536
imp 537 13
imp 538 13
imp 190 539
imp 540 13
imp 541 13
imp 171 542
imp 543 13
= 39 205
imp 545 13
all 546
imp 547 13
= 39 19
imp 549 13
all 550
imp 551 13
= 247 26
imp 553 13
all 554
imp 555 13
= 2 19
imp 254 557
imp 556 558
all 559
imp 560 13
imp 552 561
imp 562 13
= 9 181
imp 564 13
all 565
imp 566 13
* 1 300
s 568
+ 569 2
= 570 66
imp 571 13
all 572
imp 573 13
+ 71 568
= 26 575
imp 576 13
all 577
imp 578 13
imp 579 13
imp 574 580
imp 581 13
imp 35 582
imp 567 583
all 584
all 585
* 173 1
s 587
= 192 588
imp 589 13
all 590
imp 591 13
* 2 588
+ 593 19
= 7 594
imp 595 13
all 596
imp 597 13
imp 598 13
imp 592 599
imp 600 13
imp 601 13
imp 586 602
imp 603 13
imp 604 13
imp 54 605
imp 606 13
imp 607 13
all 608
imp 609 13
imp 610 13
all 611
imp 612 13
* 172 1
+ 7 614
* 172 2
+ 37 616
= 615 617
imp 618 13
all 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
imp 613 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 119 13
all 631
imp 632 13
= 18 19
imp 634 13
all 635
imp 636 13
= 9 0
imp 638 13
all 639
imp 640 13
v n16
* 1 642
s 643
+ 644 2
= 645 66
imp 646 13
all 647
imp 648 13
+ 71 643
= 26 650
imp 651 13
all 652
imp 653 13
imp 654 13
imp 649 655
imp 656 13
imp 35 657
imp 641 658
all 659
all 660
* 84 1
s 662
= 192 663
imp 664 13
all 665
imp 666 13
* 2 663
+ 668 19
= 7 669
imp 670 13
all 671
imp 672 13
imp 673 13
imp 667 674
imp 675 13
imp 676 13
imp 661 677
imp 678 13
imp 679 13
imp 54 680
imp 681 13
imp 682 13
all 683
imp 684 13
imp 685 13
all 686
imp 687 13
* 0 1
+ 7 689
* 0 2
+ 37 691
= 690 692
imp 693 13
all 694
imp 695 13
imp 696 13
all 697
imp 698 13
imp 699 13
imp 688 700
imp 701 13
imp 702 13
all 703
imp 704 13
imp 705 13
imp 637 706
imp 633 707
all 708
= 39 1
imp 710 13
all 711
imp 712 13
= 247 7
imp 714 13
all 715
imp 716 13
= 2 1
imp 254 718
imp 717 719
all 720
imp 721 13
imp 713 722
imp 723 13
= 247 198
imp 725 13
all 726
imp 727 13
* 19 2
= 729 1
imp 730 13
all 731
imp 732 13
imp 733 13
= 114 301
imp 735 13
all 736
imp 737 13
+ 55 2
= 739 36
imp 740 13
all 741
imp 742 13
= 114 181
imp 744 13
all 745
imp 746 13
s 181
+ 748 2
s 642
= 749 750
imp 751 13
all 752
imp 753 13
= 3 36
imp 755 13
all 756
imp 757 13
v n17
= 247 759
imp 760 13
all 761
imp 762 13
= 247 55
imp 764 13
all 765
imp 766 13
imp 763 767
imp 724 768
imp 758 769
all 770
* 55 2
= 772 181
imp 773 13
all 774
imp 775 13
* 198 2
= 777 181
imp 778 13
all 779
imp 780 13
* 198 55
* 782 2
= 783 181
imp 784 13
all 785
imp 786 13
imp 781 787
s 320
+ 789 2
* 37 300
s 791
= 790 792
imp 793 13
all 794
imp 795 13
* 2 792
+ 797 320
= 642 798
imp 799 13
all 800
imp 801 13
imp 802 13
imp 796 803
imp 804 13
+ 26 19
* 806 806
+ 807 26
+ 172 808
* 809 809
+ 810 172
+ 0 811
* 812 812
+ 813 0
+ 181 814
* 815 815
+ 816 181
+ 55 817
* 818 818
+ 819 55
s 820
+ 821 2
* 242 1
s 823
= 822 824
imp 825 13
all 826
imp 827 13
* 2 824
+ 829 820
= 7 830
imp 831 13
all 832
imp 833 13
imp 834 13
imp 828 835
imp 836 13
imp 837 13
imp 805 838
imp 839 13
imp 840 13
all 841
imp 842 13
imp 843 13
all 844
imp 845 13
+ 10 2
= 847 37
imp 848 13
all 849
imp 850 13
= 7 36
imp 851 852
= 55 36
imp 854 852
* 1 236
s 856
+ 857 2
= 858 66
imp 859 13
all 860
imp 861 13
+ 71 856
= 26 863
imp 864 13
all 865
imp 866 13
imp 867 13
imp 862 868
imp 869 13
imp 35 870
imp 59 871
all 872
all 873
= 192 88
imp 875 13
all 876
imp 877 13
+ 93 19
= 7 879
imp 880 13
all 881
imp 882 13
imp 883 13
imp 878 884
imp 885 13
imp 886 13
imp 874 887
imp 888 13
imp 889 13
imp 54 890
imp 891 13
imp 892 13
all 893
imp 894 13
imp 895 13
all 896
imp 897 13
* 2 1
= 899 198
imp 900 13
imp 898 901
imp 902 13
imp 903 13
all 904
imp 905 13
= 39 10
imp 907 13
all 908
imp 909 13
imp 854 13
* 10 2
= 912 1
imp 913 13
all 914
imp 915 13
imp 916 13
imp 911 917
imp 910 918
imp 919 13
imp 906 920
imp 921 13
imp 922 13
imp 855 923
imp 924 13
imp 925 13
imp 853 926
imp 927 13
imp 928 13
all 929
imp 930 13
= 1 36
imp 851 932
= 181 36
imp 934 932
imp 567 871
all 936
all 937
imp 938 602
imp 939 13
imp 940 13
imp 54 941
imp 942 13
imp 943 13
all 944
imp 945 13
imp 946 13
all 947
imp 948 13
= 899 55
imp 950 13
imp 949 951
imp 952 13
imp 953 13
all 954
imp 955 13
imp 934 13
imp 957 917
imp 910 958
imp 959 13
imp 956 960
imp 961 13
imp 962 13
imp 935 963
imp 964 13
imp 965 13
imp 933 966
imp 967 13
imp 968 13
all 969
imp 970 13
= 1 2
imp 971 972
imp 931 973
all 974
all 975
imp 846 976
imp 788 977
imp 776 978
imp 771 979
imp 754 980
imp 747 981
imp 743 982
imp 738 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
imp 734 991
imp 728 992
imp 724 993
imp 709 994
imp 630 995
imp 118 996
imp 563 997
imp 548 998
imp 544 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
imp 1010 1000
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
= 181 5
s 281
= 9 1023
imp 1024 13
all 1025
imp 1026 13
* 1 277
s 1028
+ 1029 2
= 1030 66
imp 1031 13
all 1032
imp 1033 13
+ 71 1028
= 26 1035
imp 1036 13
all 1037
imp 1038 13
imp 1039 13
imp 1034 1040
imp 1041 13
imp 35 1042
imp 59 1043
all 1044
all 1045
imp 1046 102
imp 1047 13
imp 1048 13
imp 54 1049
imp 1050 13
imp 1051 13
all 1052
imp 1053 13
imp 1054 13
all 1055
imp 1056 13
imp 1057 150
imp 1058 13
imp 1059 13
all 1060
imp 1061 13
imp 1062 13
all 1063
imp 1064 13
imp 35 1065
imp 1027 1066
all 1067
all 1068
imp 1069 13
imp 1022 1070
imp 1071 13
imp 1072 13
all 1073
imp 1074 13
imp 1075 13
all 1076
imp 1077 13
+ 86 2
* 37 181
s 1080
= 1079 1081
imp 1082 13
all 1083
imp 1084 13
* 2 1081
+ 1086 0
= 55 1087
imp 1088 13
all 1089
imp 1090 13
imp 1091 13
imp 1085 1092
imp 1093 13
= 192 279
imp 1095 13
all 1096
imp 1097 13
* 191 205
s 1099
= 9 1100
imp 1101 13
all 1102
imp 1103 13
* 2 1100
+ 1105 7
= 193 1106
imp 1107 13
all 1108
imp 1109 13
imp 1110 13
imp 1104 1111
imp 1112 13
* 215 205
s 1114
= 18 1115
imp 1116 13
all 1117
imp 1118 13
* 2 1115
+ 1120 1
= 193 1121
imp 1122 13
all 1123
imp 1124 13
imp 1125 13
imp 1119 1126
imp 1127 13
s 308
= 9 1129
imp 1130 13
all 1131
imp 1132 13
= 262 308
imp 1134 13
all 1135
imp 1136 13
imp 1137 271
imp 1138 13
imp 1139 13
imp 261 1140
imp 1141 13
imp 1142 419
imp 1142 13
imp 1144 470
imp 1145 13
imp 1143 1146
imp 1147 13
imp 35 1148
imp 1133 1149
all 1150
all 1151
imp 1152 13
imp 235 1153
imp 1154 13
imp 1155 13
imp 234 1156
imp 1157 13
imp 1158 13
all 1159
imp 1160 13
imp 1161 13
all 1162
imp 1163 13
imp 1164 13
all 1165
imp 1166 13
imp 1167 13
all 1168
imp 1169 13
imp 1128 1170
imp 1113 1171
imp 1098 1172
all 1173
all 1174
all 1175
* 242 181
s 1177
= 174 1178
imp 1179 13
all 1180
imp 1181 13
* 2 1178
+ 1183 172
= 55 1184
imp 1185 13
all 1186
imp 1187 13
imp 1188 13
imp 1182 1189
imp 1190 13
imp 1027 520
all 1192
all 1193
imp 1194 13
imp 6 1195
imp 1196 13
imp 1197 13
all 1198
imp 1199 13
imp 1200 13
all 1201
imp 1202 13
imp 1203 13
imp 1191 1204
imp 1205 13
imp 1206 13
imp 1176 1207
imp 1208 13
imp 1209 13
imp 1094 1210
imp 1211 13
imp 1212 13
imp 1078 1213
imp 1214 13
= 39 193
imp 1216 13
all 1217
imp 1218 13
= 39 26
imp 1220 13
all 1221
imp 1222 13
= 247 172
imp 1224 13
all 1225
imp 1226 13
= 2 26
imp 254 1228
imp 1227 1229
all 1230
imp 1231 13
imp 1223 1232
imp 1233 13
= 114 19
imp 1235 13
all 1236
imp 1237 13
imp 59 658
all 1239
all 1240
imp 1241 887
imp 1242 13
imp 1243 13
imp 54 1244
imp 1245 13
imp 1246 13
all 1247
imp 1248 13
imp 1249 13
all 1250
imp 1251 13
imp 1252 700
imp 1253 13
imp 1254 13
all 1255
imp 1256 13
= 18 26
imp 1258 13
all 1259
imp 1260 13
* 1 759
s 1262
+ 1263 2
= 1264 66
imp 1265 13
all 1266
imp 1267 13
+ 71 1262
= 26 1269
imp 1270 13
all 1271
imp 1272 13
imp 1273 13
imp 1268 1274
imp 1275 13
imp 35 1276
imp 641 1277
all 1278
all 1279
imp 1280 677
imp 1281 13
imp 1282 13
imp 54 1283
imp 1284 13
imp 1285 13
all 1286
imp 1287 13
imp 1288 13
all 1289
imp 1290 13
* 181 1
+ 7 1292
* 181 2
+ 37 1294
= 1293 1295
imp 1296 13
all 1297
imp 1298 13
imp 1299 13
all 1300
imp 1301 13
imp 1302 13
imp 1291 1303
imp 1304 13
imp 1305 13
all 1306
imp 1307 13
imp 1308 13
imp 1261 1309
imp 633 1310
all 1311
= 39 7
imp 1313 13
all 1314
imp 1315 13
= 247 19
imp 1317 13
all 1318
imp 1319 13
= 2 7
imp 254 1321
imp 1320 1322
all 1323
imp 1324 13
imp 1316 1325
imp 1326 13
* 7 2
= 1328 205
imp 1329 13
all 1330
imp 1331 13
* 26 2
= 1333 7
imp 1334 13
all 1335
imp 1336 13
imp 1337 13
+ 503 2
= 1339 750
imp 1340 13
all 1341
imp 1342 13
+ 198 2
= 1344 55
imp 1345 13
all 1346
imp 1347 13
s 759
= 749 1349
imp 1350 13
all 1351
imp 1352 13
= 3 198
imp 1354 13
all 1355
imp 1356 13
= 247 236
imp 1358 13
all 1359
imp 1360 13
imp 1361 767
imp 724 1362
imp 1357 1363
all 1364
* 205 2
= 1366 181
imp 1367 13
all 1368
imp 1369 13
* 205 198
* 1371 2
= 1372 181
imp 1373 13
all 1374
imp 1375 13
imp 1370 1376
* 248 642
s 1378
= 790 1379
imp 1380 13
all 1381
imp 1382 13
* 2 1379
+ 1384 320
= 759 1385
imp 1386 13
all 1387
imp 1388 13
imp 1389 13
imp 1383 1390
imp 1391 13
imp 1392 838
imp 1393 13
imp 1394 13
all 1395
imp 1396 13
imp 1397 13
all 1398
imp 1399 13
+ 281 2
= 1401 37
imp 1402 13
all 1403
imp 1404 13
imp 1405 852
* 1 308
s 1407
+ 1408 2
= 1409 66
imp 1410 13
all 1411
imp 1412 13
+ 71 1407
= 26 1414
imp 1415 13
all 1416
imp 1417 13
imp 1418 13
imp 1413 1419
imp 1420 13
imp 35 1421
imp 59 1422
all 1423
all 1424
imp 1425 887
imp 1426 13
imp 1427 13
imp 54 1428
imp 1429 13
imp 1430 13
all 1431
imp 1432 13
imp 1433 13
all 1434
imp 1435 13
imp 1436 901
imp 1437 13
imp 1438 13
all 1439
imp 1440 13
= 39 281
imp 1442 13
all 1443
imp 1444 13
* 281 2
= 1446 1
imp 1447 13
all 1448
imp 1449 13
imp 1450 13
imp 911 1451
imp 1445 1452
imp 1453 13
imp 1441 1454
imp 1455 13
imp 1456 13
imp 855 1457
imp 1458 13
imp 1459 13
imp 1406 1460
imp 1461 13
imp 1462 13
all 1463
imp 1464 13
imp 1405 932
imp 567 1422
all 1467
all 1468
imp 1469 602
imp 1470 13
imp 1471 13
imp 54 1472
imp 1473 13
imp 1474 13
all 1475
imp 1476 13
imp 1477 13
all 1478
imp 1479 13
imp 1480 951
imp 1481 13
imp 1482 13
all 1483
imp 1484 13
imp 957 1451
imp 1445 1486
imp 1487 13
imp 1485 1488
imp 1489 13
imp 1490 13
imp 935 1491
imp 1492 13
imp 1493 13
imp 1466 1494
imp 1495 13
imp 1496 13
all 1497
imp 1498 13
imp 1499 972
imp 1465 1500
all 1501
all 1502
imp 1400 1503
imp 1377 1504
imp 781 1505
imp 1365 1506
imp 1353 1507
imp 747 1508
imp 1348 1509
imp 1343 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
s 503
+ 1519 2
= 1520 750
imp 1521 13
all 1522
imp 1523 13
= 1344 503
imp 1525 13
all 1526
imp 1527 13
= 3 242
imp 1529 13
all 1530
imp 1531 13
imp 1532 1363
all 1533
s 248
* 1535 642
s 1536
= 790 1537
imp 1538 13
all 1539
imp 1540 13
* 2 1537
+ 1542 320
= 759 1543
imp 1544 13
all 1545
imp 1546 13
imp 1547 13
imp 1541 1548
imp 1549 13
imp 1550 838
imp 1551 13
imp 1552 13
all 1553
imp 1554 13
imp 1555 13
all 1556
imp 1557 13
imp 1558 1503
imp 1377 1559
imp 781 1560
imp 1534 1561
imp 1353 1562
imp 747 1563
imp 1528 1564
imp 1524 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
imp 1518 1573
imp 1338 1574
imp 1332 1575
imp 1327 1576
imp 1312 1577
imp 1257 1578
imp 1238 1579
imp 1234 1580
imp 1219 1581
imp 1215 1582
all 1583
all 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
imp 1594 1583
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1518
imp 734 1607
imp 728 1608
imp 724 1609
imp 709 1610
imp 630 1611
imp 118 1612
imp 563 1613
imp 548 1614
imp 544 1615
imp 1594 1616
imp 1010 1617
all 1618
all 1619
all 1620
all 1621
all 1622
all 1623
all 1624
all 1625
all 1626
all 1627
= 247 205
imp 1629 13
all 1630
imp 1631 13
= 1333 1
imp 1633 13
all 1634
imp 1635 13
imp 1636 13
= 1339 1349
imp 1638 13
all 1639
imp 1640 13
= 749 237
imp 1642 13
all 1643
imp 1644 13
= 247 308
imp 1646 13
all 1647
imp 1648 13
imp 1649 767
imp 724 1650
imp 1357 1651
all 1652
* 193 2
= 1654 181
imp 1655 13
all 1656
imp 1657 13
* 193 198
* 1659 2
= 1660 181
imp 1661 13
all 1662
imp 1663 13
imp 1658 1664
* 248 759
s 1666
= 790 1667
imp 1668 13
all 1669
imp 1670 13
* 2 1667
+ 1672 320
= 236 1673
imp 1674 13
all 1675
imp 1676 13
imp 1677 13
imp 1671 1678
imp 1679 13
imp 1680 838
imp 1681 13
imp 1682 13
all 1683
imp 1684 13
imp 1685 13
all 1686
imp 1687 13
+ 300 2
= 1689 37
imp 1690 13
all 1691
imp 1692 13
imp 1693 852
imp 83 887
imp 1695 13
imp 1696 13
imp 54 1697
imp 1698 13
imp 1699 13
all 1700
imp 1701 13
imp 1702 13
all 1703
imp 1704 13
imp 1705 901
imp 1706 13
imp 1707 13
all 1708
imp 1709 13
= 39 300
imp 1711 13
all 1712
imp 1713 13
* 300 2
= 1715 1
imp 1716 13
all 1717
imp 1718 13
imp 1719 13
imp 911 1720
imp 1714 1721
imp 1722 13
imp 1710 1723
imp 1724 13
imp 1725 13
imp 855 1726
imp 1727 13
imp 1728 13
imp 1694 1729
imp 1730 13
imp 1731 13
all 1732
imp 1733 13
imp 1693 932
imp 567 80
all 1736
all 1737
imp 1738 602
imp 1739 13
imp 1740 13
imp 54 1741
imp 1742 13
imp 1743 13
all 1744
imp 1745 13
imp 1746 13
all 1747
imp 1748 13
imp 1749 951
imp 1750 13
imp 1751 13
all 1752
imp 1753 13
imp 957 1720
imp 1714 1755
imp 1756 13
imp 1754 1757
imp 1758 13
imp 1759 13
imp 935 1760
imp 1761 13
imp 1762 13
imp 1735 1763
imp 1764 13
imp 1765 13
all 1766
imp 1767 13
imp 1768 972
imp 1734 1769
all 1770
all 1771
imp 1688 1772
imp 1665 1773
imp 781 1774
imp 1653 1775
imp 1645 1776
imp 747 1777
imp 1348 1778
imp 1641 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
all 1786
all 1787
imp 1637 1788
imp 1632 1789
imp 724 1790
imp 1312 1791
imp 1257 1792
imp 1238 1793
imp 1234 1794
imp 1219 1795
imp 1215 1796
imp 1594 1797
imp 1010 1798
= 55 5
= 9 301
imp 1801 13
all 1802
imp 1803 13
v n22
* 1 1805
s 1806
+ 1807 2
= 1808 66
imp 1809 13
all 1810
imp 1811 13
+ 71 1806
= 26 1813
imp 1814 13
all 1815
imp 1816 13
imp 1817 13
imp 1812 1818
imp 1819 13
imp 35 1820
imp 59 1821
all 1822
all 1823
imp 1824 102
imp 1825 13
imp 1826 13
imp 54 1827
imp 1828 13
imp 1829 13
all 1830
imp 1831 13
imp 1832 13
all 1833
imp 1834 13
imp 1835 150
imp 1836 13
imp 1837 13
all 1838
imp 1839 13
imp 1840 13
all 1841
imp 1842 13
imp 35 1843
imp 1804 1844
all 1845
all 1846
imp 1847 13
imp 1800 1848
imp 1849 13
imp 1850 13
all 1851
imp 1852 13
imp 1853 13
all 1854
imp 1855 13
* 37 55
s 1857
= 749 1858
imp 1859 13
all 1860
imp 1861 13
* 2 1858
+ 1863 181
= 198 1864
imp 1865 13
all 1866
imp 1867 13
imp 1868 13
imp 1862 1869
imp 1870 13
= 192 10
imp 1872 13
all 1873
imp 1874 13
* 191 193
s 1876
= 9 1877
imp 1878 13
all 1879
imp 1880 13
* 2 1877
+ 1882 7
= 279 1883
imp 1884 13
all 1885
imp 1886 13
imp 1887 13
imp 1881 1888
imp 1889 13
* 215 193
s 1891
= 18 1892
imp 1893 13
all 1894
imp 1895 13
* 2 1892
+ 1897 1
= 279 1898
imp 1899 13
all 1900
imp 1901 13
imp 1902 13
imp 1896 1903
imp 1904 13
s 60
= 9 1906
imp 1907 13
all 1908
imp 1909 13
= 262 60
imp 1911 13
all 1912
imp 1913 13
imp 1914 271
imp 1915 13
imp 1916 13
imp 261 1917
imp 1918 13
imp 1919 419
imp 1919 13
imp 1921 470
imp 1922 13
imp 1920 1923
imp 1924 13
imp 35 1925
imp 1910 1926
all 1927
all 1928
imp 1929 13
imp 235 1930
imp 1931 13
imp 1932 13
imp 234 1933
imp 1934 13
imp 1935 13
all 1936
imp 1937 13
imp 1938 13
all 1939
imp 1940 13
imp 1941 13
all 1942
imp 1943 13
imp 1944 13
all 1945
imp 1946 13
imp 1905 1947
imp 1890 1948
imp 1875 1949
all 1950
all 1951
all 1952
* 248 55
s 1954
= 1079 1955
imp 1956 13
all 1957
imp 1958 13
* 2 1955
+ 1960 0
= 198 1961
imp 1962 13
all 1963
imp 1964 13
imp 1965 13
imp 1959 1966
imp 1967 13
imp 1804 520
all 1969
all 1970
imp 1971 13
imp 1022 1972
imp 1973 13
imp 1974 13
all 1975
imp 1976 13
imp 1977 13
all 1978
imp 1979 13
imp 1980 13
imp 1968 1981
imp 1982 13
imp 1983 13
imp 1953 1984
imp 1985 13
imp 1986 13
imp 1871 1987
imp 1988 13
imp 1989 13
imp 1856 1990
imp 1991 13
= 39 279
imp 1993 13
all 1994
imp 1995 13
= 39 172
imp 1997 13
all 1998
imp 1999 13
= 247 0
imp 2001 13
all 2002
imp 2003 13
= 2 172
imp 254 2005
imp 2004 2006
all 2007
imp 2008 13
imp 2000 2009
imp 2010 13
imp 567 1277
all 2012
all 2013
imp 2014 602
imp 2015 13
imp 2016 13
imp 54 2017
imp 2018 13
imp 2019 13
all 2020
imp 2021 13
imp 2022 13
all 2023
imp 2024 13
imp 2025 1303
imp 2026 13
imp 2027 13
all 2028
imp 2029 13
imp 641 871
all 2031
all 2032
imp 2033 677
imp 2034 13
imp 2035 13
imp 54 2036
imp 2037 13
imp 2038 13
all 2039
imp 2040 13
imp 2041 13
all 2042
imp 2043 13
* 55 1
+ 7 2045
+ 37 772
= 2046 2047
imp 2048 13
all 2049
imp 2050 13
imp 2051 13
all 2052
imp 2053 13
imp 2054 13
imp 2044 2055
imp 2056 13
imp 2057 13
all 2058
imp 2059 13
imp 2060 13
imp 637 2061
imp 633 2062
all 2063
= 247 193
imp 2065 13
all 2066
imp 2067 13
= 616 1
imp 2069 13
all 2070
imp 2071 13
imp 2072 13
= 1339 237
imp 2074 13
all 2075
imp 2076 13
= 749 1129
imp 2078 13
all 2079
imp 2080 13
= 247 60
imp 2082 13
all 2083
imp 2084 13
imp 2085 767
imp 724 2086
imp 1357 2087
all 2088
* 248 236
s 2090
= 790 2091
imp 2092 13
all 2093
imp 2094 13
* 2 2091
+ 2096 320
= 308 2097
imp 2098 13
all 2099
imp 2100 13
imp 2101 13
imp 2095 2102
imp 2103 13
imp 2104 838
imp 2105 13
imp 2106 13
all 2107
imp 2108 13
imp 2109 13
all 2110
imp 2111 13
+ 642 2
= 2113 37
imp 2114 13
all 2115
imp 2116 13
imp 2117 852
imp 1046 887
imp 2119 13
imp 2120 13
imp 54 2121
imp 2122 13
imp 2123 13
all 2124
imp 2125 13
imp 2126 13
all 2127
imp 2128 13
imp 2129 901
imp 2130 13
imp 2131 13
all 2132
imp 2133 13
= 39 642
imp 2135 13
all 2136
imp 2137 13
* 642 2
= 2139 1
imp 2140 13
all 2141
imp 2142 13
imp 2143 13
imp 911 2144
imp 2138 2145
imp 2146 13
imp 2134 2147
imp 2148 13
imp 2149 13
imp 855 2150
imp 2151 13
imp 2152 13
imp 2118 2153
imp 2154 13
imp 2155 13
all 2156
imp 2157 13
imp 2117 932
imp 567 1043
all 2160
all 2161
imp 2162 602
imp 2163 13
imp 2164 13
imp 54 2165
imp 2166 13
imp 2167 13
all 2168
imp 2169 13
imp 2170 13
all 2171
imp 2172 13
imp 2173 951
imp 2174 13
imp 2175 13
all 2176
imp 2177 13
imp 957 2144
imp 2138 2179
imp 2180 13
imp 2178 2181
imp 2182 13
imp 2183 13
imp 935 2184
imp 2185 13
imp 2186 13
imp 2159 2187
imp 2188 13
imp 2189 13
all 2190
imp 2191 13
imp 2192 972
imp 2158 2193
all 2194
all 2195
imp 2112 2196
imp 1377 2197
imp 781 2198
imp 2089 2199
imp 2081 2200
imp 747 2201
imp 1348 2202
imp 2077 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
all 2211
imp 2073 2212
imp 2068 2213
imp 724 2214
imp 2064 2215
imp 2030 2216
imp 118 2217
imp 2011 2218
imp 1996 2219
imp 1992 2220
imp 1594 2221
imp 1010 2222
all 2223
= 198 5
= 9 750
imp 2226 13
all 2227
imp 2228 13
v n23
* 1 2230
s 2231
+ 2232 2
= 2233 66
imp 2234 13
all 2235
imp 2236 13
+ 71 2231
= 26 2238
imp 2239 13
all 2240
imp 2241 13
imp 2242 13
imp 2237 2243
imp 2244 13
imp 35 2245
imp 59 2246
all 2247
all 2248
imp 2249 102
imp 2250 13
imp 2251 13
imp 54 2252
imp 2253 13
imp 2254 13
all 2255
imp 2256 13
imp 2257 13
all 2258
imp 2259 13
imp 2260 150
imp 2261 13
imp 2262 13
all 2263
imp 2264 13
imp 2265 13
all 2266
imp 2267 13
imp 35 2268
imp 2229 2269
all 2270
all 2271
imp 2272 13
imp 2225 2273
imp 2274 13
imp 2275 13
all 2276
imp 2277 13
imp 2278 13
all 2279
imp 2280 13
* 37 198
s 2282
= 1339 2283
imp 2284 13
all 2285
imp 2286 13
* 2 2283
+ 2288 55
= 205 2289
imp 2290 13
all 2291
imp 2292 13
imp 2293 13
imp 2287 2294
imp 2295 13
= 192 281
imp 2297 13
all 2298
imp 2299 13
* 191 279
s 2301
= 9 2302
imp 2303 13
all 2304
imp 2305 13
* 2 2302
+ 2307 7
= 10 2308
imp 2309 13
all 2310
imp 2311 13
imp 2312 13
imp 2306 2313
imp 2314 13
* 215 279
s 2316
= 18 2317
imp 2318 13
all 2319
imp 2320 13
* 2 2317
+ 2322 1
= 10 2323
imp 2324 13
all 2325
imp 2326 13
imp 2327 13
imp 2321 2328
imp 2329 13
= 9 278
imp 2331 13
all 2332
imp 2333 13
= 262 277
imp 2335 13
all 2336
imp 2337 13
imp 2338 271
imp 2339 13
imp 2340 13
imp 261 2341
imp 2342 13
imp 2343 419
imp 2343 13
imp 2345 470
imp 2346 13
imp 2344 2347
imp 2348 13
imp 35 2349
imp 2334 2350
all 2351
all 2352
imp 2353 13
imp 235 2354
imp 2355 13
imp 2356 13
imp 234 2357
imp 2358 13
imp 2359 13
all 2360
imp 2361 13
imp 2362 13
all 2363
imp 2364 13
imp 2365 13
all 2366
imp 2367 13
imp 2368 13
all 2369
imp 2370 13
imp 2330 2371
imp 2315 2372
imp 2300 2373
all 2374
all 2375
all 2376
s 193
* 2378 198
s 2379
= 749 2380
imp 2381 13
all 2382
imp 2383 13
* 2 2380
+ 2385 181
= 205 2386
imp 2387 13
all 2388
imp 2389 13
imp 2390 13
imp 2384 2391
imp 2392 13
imp 2229 520
all 2394
all 2395
imp 2396 13
imp 1800 2397
imp 2398 13
imp 2399 13
all 2400
imp 2401 13
imp 2402 13
all 2403
imp 2404 13
imp 2405 13
imp 2393 2406
imp 2407 13
imp 2408 13
imp 2377 2409
imp 2410 13
imp 2411 13
imp 2296 2412
imp 2413 13
imp 2414 13
imp 2281 2415
imp 2416 13
imp 949 625
imp 2418 13
imp 2419 13
all 2420
imp 2421 13
imp 641 1422
all 2423
all 2424
imp 2425 677
imp 2426 13
imp 2427 13
imp 54 2428
imp 2429 13
imp 2430 13
all 2431
imp 2432 13
imp 2433 13
all 2434
imp 2435 13
imp 2436 700
imp 2437 13
imp 2438 13
all 2439
imp 2440 13
imp 2441 13
imp 637 2442
imp 633 2443
all 2444
= 247 279
imp 2446 13
all 2447
imp 2448 13
= 1339 1129
imp 2450 13
all 2451
imp 2452 13
= 749 1906
imp 2454 13
all 2455
imp 2456 13
= 247 277
imp 2458 13
all 2459
imp 2460 13
imp 2461 767
imp 724 2462
imp 1357 2463
all 2464
* 248 308
s 2466
= 790 2467
imp 2468 13
all 2469
imp 2470 13
* 2 2467
+ 2472 320
= 60 2473
imp 2474 13
all 2475
imp 2476 13
imp 2477 13
imp 2471 2478
imp 2479 13
imp 2480 838
imp 2481 13
imp 2482 13
all 2483
imp 2484 13
imp 2485 13
all 2486
imp 2487 13
imp 2488 1503
imp 1377 2489
imp 781 2490
imp 2465 2491
imp 2457 2492
imp 747 2493
imp 1348 2494
imp 2453 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
imp 734 2504
imp 2449 2505
imp 724 2506
imp 2445 2507
imp 2422 2508
imp 118 2509
imp 563 2510
imp 910 2511
imp 2417 2512
imp 1594 2513
imp 1010 2514
all 2515
all 2516
= 205 5
= 9 1349
imp 2519 13
all 2520
imp 2521 13
v n24
* 1 2523
s 2524
+ 2525 2
= 2526 66
imp 2527 13
all 2528
imp 2529 13
+ 71 2524
= 26 2531
imp 2532 13
all 2533
imp 2534 13
imp 2535 13
imp 2530 2536
imp 2537 13
imp 35 2538
imp 59 2539
all 2540
all 2541
imp 2542 102
imp 2543 13
imp 2544 13
imp 54 2545
imp 2546 13
imp 2547 13
all 2548
imp 2549 13
imp 2550 13
all 2551
imp 2552 13
imp 2553 150
imp 2554 13
imp 2555 13
all 2556
imp 2557 13
imp 2558 13
all 2559
imp 2560 13
imp 35 2561
imp 2522 2562
all 2563
all 2564
imp 2565 13
imp 2518 2566
imp 2567 13
imp 2568 13
all 2569
imp 2570 13
imp 2571 13
all 2572
imp 2573 13
+ 242 2
* 37 205
s 2576
= 2575 2577
imp 2578 13
all 2579
imp 2580 13
* 2 2577
+ 2582 198
= 193 2583
imp 2584 13
all 2585
imp 2586 13
imp 2587 13
imp 2581 2588
imp 2589 13
= 192 300
imp 2591 13
all 2592
imp 2593 13
* 191 10
s 2595
= 9 2596
imp 2597 13
all 2598
imp 2599 13
* 2 2596
+ 2601 7
= 281 2602
imp 2603 13
all 2604
imp 2605 13
imp 2606 13
imp 2600 2607
imp 2608 13
* 215 10
s 2610
= 18 2611
imp 2612 13
all 2613
imp 2614 13
* 2 2611
+ 2616 1
= 281 2617
imp 2618 13
all 2619
imp 2620 13
imp 2621 13
imp 2615 2622
imp 2623 13
s 1805
= 9 2625
imp 2626 13
all 2627
imp 2628 13
= 262 1805
imp 2630 13
all 2631
imp 2632 13
imp 2633 271
imp 2634 13
imp 2635 13
imp 261 2636
imp 2637 13
imp 2638 419
imp 2638 13
imp 2640 470
imp 2641 13
imp 2639 2642
imp 2643 13
imp 35 2644
imp 2629 2645
all 2646
all 2647
imp 2648 13
imp 235 2649
imp 2650 13
imp 2651 13
imp 234 2652
imp 2653 13
imp 2654 13
all 2655
imp 2656 13
imp 2657 13
all 2658
imp 2659 13
imp 2660 13
all 2661
imp 2662 13
imp 2663 13
all 2664
imp 2665 13
imp 2624 2666
imp 2609 2667
imp 2594 2668
all 2669
all 2670
all 2671
s 279
* 2673 205
s 2674
= 85 2675
imp 2676 13
all 2677
imp 2678 13
* 2 2675
+ 2680 26
= 193 2681
imp 2682 13
all 2683
imp 2684 13
imp 2685 13
imp 2679 2686
imp 2687 13
imp 2522 520
all 2689
all 2690
imp 2691 13
imp 519 2692
imp 2693 13
imp 2694 13
all 2695
imp 2696 13
imp 2697 13
all 2698
imp 2699 13
imp 2700 13
imp 2688 2701
imp 2702 13
imp 2703 13
imp 2672 2704
imp 2705 13
imp 2706 13
imp 2590 2707
imp 2708 13
imp 2709 13
imp 2574 2710
imp 2711 13
imp 1480 625
imp 2713 13
imp 2714 13
all 2715
imp 2716 13
imp 641 80
all 2718
all 2719
imp 2720 677
imp 2721 13
imp 2722 13
imp 54 2723
imp 2724 13
imp 2725 13
all 2726
imp 2727 13
imp 2728 13
all 2729
imp 2730 13
imp 2731 700
imp 2732 13
imp 2733 13
all 2734
imp 2735 13
imp 2736 13
imp 637 2737
imp 633 2738
all 2739
= 247 10
imp 2741 13
all 2742
imp 2743 13
= 1339 1906
imp 2745 13
all 2746
imp 2747 13
= 749 278
imp 2749 13
all 2750
imp 2751 13
= 247 1805
imp 2753 13
all 2754
imp 2755 13
imp 2756 767
imp 724 2757
imp 1357 2758
all 2759
* 248 60
s 2761
= 790 2762
imp 2763 13
all 2764
imp 2765 13
* 2 2762
+ 2767 320
= 277 2768
imp 2769 13
all 2770
imp 2771 13
imp 2772 13
imp 2766 2773
imp 2774 13
imp 2775 838
imp 2776 13
imp 2777 13
all 2778
imp 2779 13
imp 2780 13
all 2781
imp 2782 13
imp 2783 1503
imp 1377 2784
imp 781 2785
imp 2760 2786
imp 2752 2787
imp 747 2788
imp 1348 2789
imp 2748 2790
all 2791
all 2792
all 2793
all 2794
all 2795
all 2796
all 2797
all 2798
imp 734 2799
imp 2744 2800
imp 724 2801
imp 2740 2802
imp 2717 2803
imp 118 2804
imp 563 2805
imp 1445 2806
imp 2712 2807
imp 1594 2808
imp 1010 2809
all 2810
all 2811
all 2812
v n25
* 1 2814
s 2815
+ 2816 2
= 2817 66
imp 2818 13
all 2819
imp 2820 13
+ 71 2815
= 26 2822
imp 2823 13
all 2824
imp 2825 13
imp 2826 13
imp 2821 2827
imp 2828 13
imp 35 2829
imp 59 2830
all 2831
all 2832
imp 2833 102
imp 2834 13
imp 2835 13
imp 54 2836
imp 2837 13
imp 2838 13
all 2839
imp 2840 13
imp 2841 13
all 2842
imp 2843 13
imp 2844 150
imp 2845 13
imp 2846 13
all 2847
imp 2848 13
imp 2849 13
all 2850
imp 2851 13
imp 35 2852
imp 241 2853
all 2854
all 2855
imp 2856 13
imp 6 2857
imp 2858 13
imp 2859 13
all 2860
imp 2861 13
imp 2862 13
all 2863
imp 2864 13
* 37 193
s 2866
= 174 2867
imp 2868 13
all 2869
imp 2870 13
* 2 2867
+ 2872 172
= 279 2873
imp 2874 13
all 2875
imp 2876 13
imp 2877 13
imp 2871 2878
imp 2879 13
= 192 642
imp 2881 13
all 2882
imp 2883 13
* 191 281
s 2885
= 9 2886
imp 2887 13
all 2888
imp 2889 13
* 2 2886
+ 2891 7
= 300 2892
imp 2893 13
all 2894
imp 2895 13
imp 2896 13
imp 2890 2897
imp 2898 13
* 215 281
s 2900
= 18 2901
imp 2902 13
all 2903
imp 2904 13
* 2 2901
+ 2906 1
= 300 2907
imp 2908 13
all 2909
imp 2910 13
imp 2911 13
imp 2905 2912
imp 2913 13
s 2230
= 9 2915
imp 2916 13
all 2917
imp 2918 13
= 262 2230
imp 2920 13
all 2921
imp 2922 13
imp 2923 271
imp 2924 13
imp 2925 13
imp 261 2926
imp 2927 13
imp 2928 419
imp 2928 13
imp 2930 470
imp 2931 13
imp 2929 2932
imp 2933 13
imp 35 2934
imp 2919 2935
all 2936
all 2937
imp 2938 13
imp 235 2939
imp 2940 13
imp 2941 13
imp 234 2942
imp 2943 13
imp 2944 13
all 2945
imp 2946 13
imp 2947 13
all 2948
imp 2949 13
imp 2950 13
all 2951
imp 2952 13
imp 2953 13
all 2954
imp 2955 13
imp 2914 2956
imp 2899 2957
imp 2884 2958
all 2959
all 2960
all 2961
* 11 193
s 2963
= 85 2964
imp 2965 13
all 2966
imp 2967 13
* 2 2964
+ 2969 26
= 279 2970
imp 2971 13
all 2972
imp 2973 13
imp 2974 13
imp 2968 2975
imp 2976 13
imp 241 520
all 2978
all 2979
imp 2980 13
imp 519 2981
imp 2982 13
imp 2983 13
all 2984
imp 2985 13
imp 2986 13
all 2987
imp 2988 13
imp 2989 13
imp 2977 2990
imp 2991 13
imp 2992 13
imp 2962 2993
imp 2994 13
imp 2995 13
imp 2880 2996
imp 2997 13
imp 2998 13
imp 2865 2999
imp 3000 13
imp 1749 625
imp 3002 13
imp 3003 13
all 3004
imp 3005 13
imp 641 1043
all 3007
all 3008
imp 3009 677
imp 3010 13
imp 3011 13
imp 54 3012
imp 3013 13
imp 3014 13
all 3015
imp 3016 13
imp 3017 13
all 3018
imp 3019 13
imp 3020 700
imp 3021 13
imp 3022 13
all 3023
imp 3024 13
imp 3025 13
imp 637 3026
imp 633 3027
all 3028
= 247 281
imp 3030 13
all 3031
imp 3032 13
= 1339 278
imp 3034 13
all 3035
imp 3036 13
= 749 2625
imp 3038 13
all 3039
imp 3040 13
= 247 2230
imp 3042 13
all 3043
imp 3044 13
imp 3045 767
imp 724 3046
imp 1357 3047
all 3048
* 248 277
s 3050
= 790 3051
imp 3052 13
all 3053
imp 3054 13
* 2 3051
+ 3056 320
= 1805 3057
imp 3058 13
all 3059
imp 3060 13
imp 3061 13
imp 3055 3062
imp 3063 13
imp 3064 838
imp 3065 13
imp 3066 13
all 3067
imp 3068 13
imp 3069 13
all 3070
imp 3071 13
imp 3072 1503
imp 1377 3073
imp 781 3074
imp 3049 3075
imp 3041 3076
imp 747 3077
imp 1348 3078
imp 3037 3079
all 3080
all 3081
all 3082
all 3083
all 3084
all 3085
all 3086
all 3087
imp 734 3088
imp 3033 3089
imp 724 3090
imp 3029 3091
imp 3006 3092
imp 118 3093
imp 563 3094
imp 1714 3095
imp 3001 3096
imp 1594 3097
imp 1010 3098
all 3099
all 3100
all 3101
all 3102
v n26
* 1 3104
s 3105
+ 3106 2
= 3107 66
imp 3108 13
all 3109
imp 3110 13
+ 71 3105
= 26 3112
imp 3113 13
all 3114
imp 3115 13
imp 3116 13
imp 3111 3117
imp 3118 13
imp 35 3119
imp 59 3120
all 3121
all 3122
imp 3123 102
imp 3124 13
imp 3125 13
imp 54 3126
imp 3127 13
imp 3128 13
all 3129
imp 3130 13
imp 3131 13
all 3132
imp 3133 13
imp 3134 150
imp 3135 13
imp 3136 13
all 3137
imp 3138 13
imp 3139 13
all 3140
imp 3141 13
imp 35 3142
imp 1133 3143
all 3144
all 3145
imp 3146 13
imp 6 3147
imp 3148 13
imp 3149 13
all 3150
imp 3151 13
imp 3152 13
all 3153
imp 3154 13
= 10 183
imp 3156 13
all 3157
imp 3158 13
imp 3159 13
imp 180 3160
imp 3161 13
= 192 759
imp 3163 13
all 3164
imp 3165 13
= 642 207
imp 3167 13
all 3168
imp 3169 13
imp 3170 13
imp 204 3171
imp 3172 13
= 642 223
imp 3174 13
all 3175
imp 3176 13
imp 3177 13
imp 221 3178
imp 3179 13
s 2523
= 9 3181
imp 3182 13
all 3183
imp 3184 13
= 262 2523
imp 3186 13
all 3187
imp 3188 13
imp 3189 271
imp 3190 13
imp 3191 13
imp 261 3192
imp 3193 13
imp 3194 419
imp 3194 13
imp 3196 470
imp 3197 13
imp 3195 3198
imp 3199 13
imp 35 3200
imp 3185 3201
all 3202
all 3203
imp 3204 13
imp 235 3205
imp 3206 13
imp 3207 13
imp 234 3208
imp 3209 13
imp 3210 13
all 3211
imp 3212 13
imp 3213 13
all 3214
imp 3215 13
imp 3216 13
all 3217
imp 3218 13
imp 3219 13
all 3220
imp 3221 13
imp 3180 3222
imp 3173 3223
imp 3166 3224
all 3225
all 3226
all 3227
* 1023 0
s 3229
= 85 3230
imp 3231 13
all 3232
imp 3233 13
* 2 3230
+ 3235 26
= 10 3236
imp 3237 13
all 3238
imp 3239 13
imp 3240 13
imp 3234 3241
imp 3242 13
imp 1133 520
all 3244
all 3245
imp 3246 13
imp 519 3247
imp 3248 13
imp 3249 13
all 3250
imp 3251 13
imp 3252 13
all 3253
imp 3254 13
imp 3255 13
imp 3243 3256
imp 3257 13
imp 3258 13
imp 3228 3259
imp 3260 13
imp 3261 13
imp 3162 3262
imp 3263 13
imp 3264 13
imp 3155 3265
imp 3266 13
imp 2173 625
imp 3268 13
imp 3269 13
all 3270
imp 3271 13
imp 641 1821
all 3273
all 3274
imp 3275 677
imp 3276 13
imp 3277 13
imp 54 3278
imp 3279 13
imp 3280 13
all 3281
imp 3282 13
imp 3283 13
all 3284
imp 3285 13
imp 3286 700
imp 3287 13
imp 3288 13
all 3289
imp 3290 13
imp 3291 13
imp 637 3292
imp 633 3293
all 3294
= 247 300
imp 3296 13
all 3297
imp 3298 13
= 1339 2625
imp 3300 13
all 3301
imp 3302 13
= 749 2915
imp 3304 13
all 3305
imp 3306 13
= 247 2523
imp 3308 13
all 3309
imp 3310 13
imp 3311 767
imp 724 3312
imp 1357 3313
all 3314
= 2230 1385
imp 3316 13
all 3317
imp 3318 13
imp 3319 13
imp 1383 3320
imp 3321 13
imp 3322 838
imp 3323 13
imp 3324 13
all 3325
imp 3326 13
imp 3327 13
all 3328
imp 3329 13
imp 3330 1503
imp 1377 3331
imp 781 3332
imp 3315 3333
imp 3307 3334
imp 747 3335
imp 1348 3336
imp 3303 3337
all 3338
all 3339
all 3340
all 3341
all 3342
all 3343
all 3344
all 3345
imp 734 3346
imp 3299 3347
imp 724 3348
imp 3295 3349
imp 3272 3350
imp 118 3351
imp 563 3352
imp 2138 3353
imp 3267 3354
imp 1594 3355
imp 1010 3356
all 3357
all 3358
all 3359
all 3360
all 3361
v n27
* 1 3363
s 3364
+ 3365 2
= 3366 66
imp 3367 13
all 3368
imp 3369 13
+ 71 3364
= 26 3371
imp 3372 13
all 3373
imp 3374 13
imp 3375 13
imp 3370 3376
imp 3377 13
imp 35 3378
imp 59 3379
all 3380
all 3381
imp 3382 102
imp 3383 13
imp 3384 13
imp 54 3385
imp 3386 13
imp 3387 13
all 3388
imp 3389 13
imp 3390 13
all 3391
imp 3392 13
imp 3393 150
imp 3394 13
imp 3395 13
all 3396
imp 3397 13
imp 3398 13
all 3399
imp 3400 13
imp 35 3401
imp 1910 3402
all 3403
all 3404
imp 3405 13
imp 6 3406
imp 3407 13
imp 3408 13
all 3409
imp 3410 13
imp 3411 13
all 3412
imp 3413 13
= 192 236
imp 3415 13
all 3416
imp 3417 13
s 2814
= 9 3419
imp 3420 13
all 3421
imp 3422 13
= 262 2814
imp 3424 13
all 3425
imp 3426 13
imp 3427 271
imp 3428 13
imp 3429 13
imp 261 3430
imp 3431 13
imp 3432 419
imp 3432 13
imp 3434 470
imp 3435 13
imp 3433 3436
imp 3437 13
imp 35 3438
imp 3423 3439
all 3440
all 3441
imp 3442 13
imp 235 3443
imp 3444 13
imp 3445 13
imp 234 3446
imp 3447 13
imp 3448 13
all 3449
imp 3450 13
imp 3451 13
all 3452
imp 3453 13
imp 3454 13
all 3455
imp 3456 13
imp 3457 13
all 3458
imp 3459 13
imp 230 3460
imp 214 3461
imp 3418 3462
all 3463
all 3464
all 3465
* 301 0
s 3467
= 85 3468
imp 3469 13
all 3470
imp 3471 13
* 2 3468
+ 3473 26
= 181 3474
imp 3475 13
all 3476
imp 3477 13
imp 3478 13
imp 3472 3479
imp 3480 13
imp 1910 520
all 3482
all 3483
imp 3484 13
imp 519 3485
imp 3486 13
imp 3487 13
all 3488
imp 3489 13
imp 3490 13
all 3491
imp 3492 13
imp 3493 13
imp 3481 3494
imp 3495 13
imp 3496 13
imp 3466 3497
imp 3498 13
imp 3499 13
imp 190 3500
imp 3501 13
imp 3502 13
imp 3414 3503
imp 3504 13
= 39 759
imp 3506 13
all 3507
imp 3508 13
imp 567 1821
all 3510
all 3511
imp 3512 602
imp 3513 13
imp 3514 13
imp 54 3515
imp 3516 13
imp 3517 13
all 3518
imp 3519 13
imp 3520 13
all 3521
imp 3522 13
imp 3523 625
imp 3524 13
imp 3525 13
all 3526
imp 3527 13
imp 641 2246
all 3529
all 3530
imp 3531 677
imp 3532 13
imp 3533 13
imp 54 3534
imp 3535 13
imp 3536 13
all 3537
imp 3538 13
imp 3539 13
all 3540
imp 3541 13
imp 3542 700
imp 3543 13
imp 3544 13
all 3545
imp 3546 13
imp 3547 13
imp 637 3548
imp 633 3549
all 3550
= 247 642
imp 3552 13
all 3553
imp 3554 13
= 1339 2915
imp 3556 13
all 3557
imp 3558 13
= 749 3181
imp 3560 13
all 3561
imp 3562 13
= 247 2814
imp 3564 13
all 3565
imp 3566 13
imp 3567 767
imp 724 3568
imp 1357 3569
all 3570
imp 3571 1506
imp 3563 3572
imp 747 3573
imp 1348 3574
imp 3559 3575
all 3576
all 3577
all 3578
all 3579
all 3580
all 3581
all 3582
all 3583
imp 734 3584
imp 3555 3585
imp 724 3586
imp 3551 3587
imp 3528 3588
imp 118 3589
imp 563 3590
imp 3509 3591
imp 3505 3592
imp 1594 3593
imp 1010 3594
all 3595
all 3596
all 3597
all 3598
all 3599
all 3600
v n28
* 1 3602
s 3603
+ 3604 2
= 3605 66
imp 3606 13
all 3607
imp 3608 13
+ 71 3603
= 26 3610
imp 3611 13
all 3612
imp 3613 13
imp 3614 13
imp 3609 3615
imp 3616 13
imp 35 3617
imp 59 3618
all 3619
all 3620
imp 3621 102
imp 3622 13
imp 3623 13
imp 54 3624
imp 3625 13
imp 3626 13
all 3627
imp 3628 13
imp 3629 13
all 3630
imp 3631 13
imp 3632 150
imp 3633 13
imp 3634 13
all 3635
imp 3636 13
imp 3637 13
all 3638
imp 3639 13
imp 35 3640
imp 2334 3641
all 3642
all 3643
imp 3644 13
imp 6 3645
imp 3646 13
imp 3647 13
all 3648
imp 3649 13
imp 3650 13
all 3651
imp 3652 13
s 3104
= 9 3654
imp 3655 13
all 3656
imp 3657 13
= 262 3104
imp 3659 13
all 3660
imp 3661 13
imp 3662 271
imp 3663 13
imp 3664 13
imp 261 3665
imp 3666 13
imp 3667 419
imp 3667 13
imp 3669 470
imp 3670 13
imp 3668 3671
imp 3672 13
imp 35 3673
imp 3658 3674
all 3675
all 3676
imp 3677 13
imp 235 3678
imp 3679 13
imp 3680 13
imp 234 3681
imp 3682 13
imp 3683 13
all 3684
imp 3685 13
imp 3686 13
all 3687
imp 3688 13
imp 3689 13
all 3690
imp 3691 13
imp 3692 13
all 3693
imp 3694 13
imp 230 3695
imp 214 3696
imp 197 3697
all 3698
all 3699
all 3700
imp 2334 520
all 3702
all 3703
imp 3704 13
imp 519 3705
imp 3706 13
imp 3707 13
all 3708
imp 3709 13
imp 3710 13
all 3711
imp 3712 13
imp 3713 13
imp 518 3714
imp 3715 13
imp 3716 13
imp 3701 3717
imp 3718 13
imp 3719 13
imp 190 3720
imp 3721 13
imp 3722 13
imp 3653 3723
imp 3724 13
= 39 236
imp 3726 13
all 3727
imp 3728 13
imp 567 2246
all 3730
all 3731
imp 3732 602
imp 3733 13
imp 3734 13
imp 54 3735
imp 3736 13
imp 3737 13
all 3738
imp 3739 13
imp 3740 13
all 3741
imp 3742 13
imp 3743 625
imp 3744 13
imp 3745 13
all 3746
imp 3747 13
imp 641 2539
all 3749
all 3750
imp 3751 677
imp 3752 13
imp 3753 13
imp 54 3754
imp 3755 13
imp 3756 13
all 3757
imp 3758 13
imp 3759 13
all 3760
imp 3761 13
imp 3762 700
imp 3763 13
imp 3764 13
all 3765
imp 3766 13
imp 3767 13
imp 637 3768
imp 633 3769
all 3770
= 749 3419
imp 3772 13
all 3773
imp 3774 13
= 247 3104
imp 3776 13
all 3777
imp 3778 13
imp 3779 767
imp 724 3780
imp 1357 3781
all 3782
imp 3783 1506
imp 3775 3784
imp 747 3785
imp 1348 3786
imp 1343 3787
all 3788
all 3789
all 3790
all 3791
all 3792
all 3793
all 3794
all 3795
imp 734 3796
imp 763 3797
imp 724 3798
imp 3771 3799
imp 3748 3800
imp 118 3801
imp 563 3802
imp 3729 3803
imp 3725 3804
imp 1594 3805
imp 1010 3806
all 3807
all 3808
all 3809
all 3810
all 3811
all 3812
all 3813
v n29
* 1 3815
s 3816
+ 3817 2
= 3818 66
imp 3819 13
all 3820
imp 3821 13
+ 71 3816
= 26 3823
imp 3824 13
all 3825
imp 3826 13
imp 3827 13
imp 3822 3828
imp 3829 13
imp 35 3830
imp 59 3831
all 3832
all 3833
imp 3834 102
imp 3835 13
imp 3836 13
imp 54 3837
imp 3838 13
imp 3839 13
all 3840
imp 3841 13
imp 3842 13
all 3843
imp 3844 13
imp 3845 150
imp 3846 13
imp 3847 13
all 3848
imp 3849 13
imp 3850 13
all 3851
imp 3852 13
imp 35 3853
imp 16 3854
all 3855
all 3856
imp 3857 13
imp 6 3858
imp 3859 13
imp 3860 13
all 3861
imp 3862 13
imp 3863 13
all 3864
imp 3865 13
imp 3866 542
imp 3867 13
= 39 308
imp 3869 13
all 3870
imp 3871 13
imp 567 2539
all 3873
all 3874
imp 3875 602
imp 3876 13
imp 3877 13
imp 54 3878
imp 3879 13
imp 3880 13
all 3881
imp 3882 13
imp 3883 13
all 3884
imp 3885 13
imp 3886 625
imp 3887 13
imp 3888 13
all 3889
imp 3890 13
imp 641 2830
all 3892
all 3893
imp 3894 677
imp 3895 13
imp 3896 13
imp 54 3897
imp 3898 13
imp 3899 13
all 3900
imp 3901 13
imp 3902 13
all 3903
imp 3904 13
imp 3905 700
imp 3906 13
imp 3907 13
all 3908
imp 3909 13
imp 3910 13
imp 637 3911
imp 633 3912
all 3913
imp 3914 1610
imp 3891 3915
imp 118 3916
imp 563 3917
imp 3872 3918
imp 3868 3919
imp 1594 3920
imp 1010 3921
all 3922
all 3923
all 3924
all 3925
all 3926
all 3927
all 3928
all 3929
hyp
spec 1627 198 3931
spec 3930 55 3932
spec 3814 181 3933
spec 3601 0 3934
spec 3362 172 3935
spec 3103 26 3936
spec 2813 19 3937
spec 2517 7 3938
spec 2224 1 3939
spec 1799 2 3940
mp 1010 3941 3931
mp 1594 3942 3931
gen 3943
gen 3944
gen 3945
gen 3946
gen 3947
gen 3948
gen 3949
gen 3950
gen 3951
gen 3952
intro 3953
intro 3954
intro 3955
all 1574
ind 1518
= 114 750
imp 3959 13
all 3960
imp 3961 13
imp 758 1363
all 3963
* 205 55
* 3965 2
= 3966 181
imp 3967 13
all 3968
imp 3969 13
imp 1370 3970
* 37 642
s 3972
= 790 3973
imp 3974 13
all 3975
imp 3976 13
* 2 3973
+ 3978 320
= 759 3979
imp 3980 13
all 3981
imp 3982 13
imp 3983 13
imp 3977 3984
imp 3985 13
imp 3986 838
imp 3987 13
imp 3988 13
all 3989
imp 3990 13
imp 3991 13
all 3992
imp 3993 13
imp 3994 1503
imp 3971 3995
imp 776 3996
imp 3964 3997
imp 1353 3998
imp 747 3999
imp 743 4000
imp 3962 4001
all 4002
all 4003
all 4004
all 4005
all 4006
all 4007
all 4008
imp 1637 4009
imp 1632 4010
imp 724 4011
imp 1312 4012
imp 1257 4013
imp 1238 4014
imp 1234 4015
imp 1219 4016
imp 1215 4017
imp 1010 4018
= 114 1349
imp 4020 13
all 4021
imp 4022 13
imp 758 1651
all 4024
* 37 759
s 4026
= 790 4027
imp 4028 13
all 4029
imp 4030 13
* 2 4027
+ 4032 320
= 236 4033
imp 4034 13
all 4035
imp 4036 13
imp 4037 13
imp 4031 4038
imp 4039 13
imp 4040 838
imp 4041 13
imp 4042 13
all 4043
imp 4044 13
imp 4045 13
all 4046
imp 4047 13
imp 4048 1772
imp 788 4049
imp 776 4050
imp 4025 4051
imp 1645 4052
imp 747 4053
imp 743 4054
imp 4023 4055
all 4056
all 4057
all 4058
all 4059
all 4060
all 4061
all 4062
imp 2073 4063
imp 2068 4064
imp 724 4065
imp 2064 4066
imp 2030 4067
imp 118 4068
imp 2011 4069
imp 1996 4070
imp 1992 4071
imp 1010 4072
all 4073
= 114 237
imp 4075 13
all 4076
imp 4077 13
imp 758 2087
all 4079
* 37 236
s 4081
= 790 4082
imp 4083 13
all 4084
imp 4085 13
* 2 4082
+ 4087 320
= 308 4088
imp 4089 13
all 4090
imp 4091 13
imp 4092 13
imp 4086 4093
imp 4094 13
imp 4095 838
imp 4096 13
imp 4097 13
all 4098
imp 4099 13
imp 4100 13
all 4101
imp 4102 13
imp 4103 976
imp 788 4104
imp 776 4105
imp 4080 4106
imp 2081 4107
imp 747 4108
imp 743 4109
imp 4078 4110
all 4111
all 4112
all 4113
all 4114
all 4115
all 4116
all 4117
imp 734 4118
imp 2449 4119
imp 724 4120
imp 2445 4121
imp 2422 4122
imp 118 4123
imp 563 4124
imp 910 4125
imp 2417 4126
imp 1010 4127
all 4128
all 4129
= 114 1129
imp 4131 13
all 4132
imp 4133 13
imp 758 2463
all 4135
* 37 308
s 4137
= 790 4138
imp 4139 13
all 4140
imp 4141 13
* 2 4138
+ 4143 320
= 60 4144
imp 4145 13
all 4146
imp 4147 13
imp 4148 13
imp 4142 4149
imp 4150 13
imp 4151 838
imp 4152 13
imp 4153 13
all 4154
imp 4155 13
imp 4156 13
all 4157
imp 4158 13
imp 4159 976
imp 788 4160
imp 776 4161
imp 4136 4162
imp 2457 4163
imp 747 4164
imp 743 4165
imp 4134 4166
all 4167
all 4168
all 4169
all 4170
all 4171
all 4172
all 4173
imp 734 4174
imp 2744 4175
imp 724 4176
imp 2740 4177
imp 2717 4178
imp 118 4179
imp 563 4180
imp 1445 4181
imp 2712 4182
imp 1010 4183
all 4184
all 4185
all 4186
= 114 1906
imp 4188 13
all 4189
imp 4190 13
imp 758 2758
all 4192
* 37 60
s 4194
= 790 4195
imp 4196 13
all 4197
imp 4198 13
* 2 4195
+ 4200 320
= 277 4201
imp 4202 13
all 4203
imp 4204 13
imp 4205 13
imp 4199 4206
imp 4207 13
imp 4208 838
imp 4209 13
imp 4210 13
all 4211
imp 4212 13
imp 4213 13
all 4214
imp 4215 13
imp 4216 976
imp 788 4217
imp 776 4218
imp 4193 4219
imp 2752 4220
imp 747 4221
imp 743 4222
imp 4191 4223
all 4224
all 4225
all 4226
all 4227
all 4228
all 4229
all 4230
imp 734 4231
imp 3033 4232
imp 724 4233
imp 3029 4234
imp 3006 4235
imp 118 4236
imp 563 4237
imp 1714 4238
imp 3001 4239
imp 1010 4240
all 4241
all 4242
all 4243
all 4244
= 114 278
imp 4246 13
all 4247
imp 4248 13
imp 758 3047
all 4250
= 1805 798
imp 4252 13
all 4253
imp 4254 13
imp 4255 13
imp 796 4256
imp 4257 13
imp 4258 838
imp 4259 13
imp 4260 13
all 4261
imp 4262 13
imp 4263 13
all 4264
imp 4265 13
imp 4266 976
imp 788 4267
imp 776 4268
imp 4251 4269
imp 3041 4270
imp 747 4271
imp 743 4272
imp 4249 4273
all 4274
all 4275
all 4276
all 4277
all 4278
all 4279
all 4280
imp 734 4281
imp 3299 4282
imp 724 4283
imp 3295 4284
imp 3272 4285
imp 118 4286
imp 563 4287
imp 2138 4288
imp 3267 4289
imp 1010 4290
all 4291
all 4292
all 4293
all 4294
all 4295
= 114 2625
imp 4297 13
all 4298
imp 4299 13
imp 758 3313
all 4301
imp 4302 979
imp 3307 4303
imp 747 4304
imp 743 4305
imp 4300 4306
all 4307
all 4308
all 4309
all 4310
all 4311
all 4312
all 4313
imp 734 4314
imp 3555 4315
imp 724 4316
imp 3551 4317
imp 3528 4318
imp 118 4319
imp 563 4320
imp 3509 4321
imp 3505 4322
imp 1010 4323
all 4324
all 4325
all 4326
all 4327
all 4328
all 4329
imp 758 3569
all 4331
imp 4332 979
imp 3563 4333
imp 747 4334
imp 743 4335
imp 738 4336
all 4337
all 4338
all 4339
all 4340
all 4341
all 4342
all 4343
imp 734 4344
imp 763 4345
imp 724 4346
imp 3771 4347
imp 3748 4348
imp 118 4349
imp 563 4350
imp 3729 4351
imp 3725 4352
imp 1010 4353
all 4354
all 4355
all 4356
all 4357
all 4358
all 4359
all 4360
imp 3914 994
imp 3891 4362
imp 118 4363
imp 563 4364
imp 3872 4365
imp 3868 4366
imp 1010 4367
all 4368
all 4369
all 4370
all 4371
all 4372
all 4373
all 4374
all 4375
spec 1020 198 3931
spec 4376 55 4377
spec 4361 181 4378
spec 4330 0 4379
spec 4296 172 4380
spec 4245 26 4381
spec 4187 19 4382
spec 4130 7 4383
spec 4074 1 4384
spec 4019 2 4385
mp 1010 4386 3931
mp 544 4387 3931
mp 548 4388 3931
mp 563 4389 3931
mp 118 4390 3931
mp 630 4391 3931
mp 709 4392 3931
mp 724 4393 3931
mp 728 4394 3931
mp 734 4395 3931
mp 991 3958 4396
= 114 26
imp 4398 13
all 4399
imp 4400 13
= 9 198
imp 4402 13
all 4403
imp 4404 13
imp 4405 1277
all 4406
all 4407
* 748 1
s 4409
= 192 4410
imp 4411 13
all 4412
imp 4413 13
* 2 4410
+ 4415 19
= 7 4416
imp 4417 13
all 4418
imp 4419 13
imp 4420 13
imp 4414 4421
imp 4422 13
imp 4423 13
imp 4408 4424
imp 4425 13
imp 4426 13
imp 54 4427
imp 4428 13
imp 4429 13
all 4430
imp 4431 13
imp 4432 13
all 4433
imp 4434 13
imp 4435 1303
imp 4436 13
imp 4437 13
all 4438
imp 4439 13
= 18 172
imp 4441 13
all 4442
imp 4443 13
imp 4444 2061
imp 633 4445
all 4446
= 729 193
imp 4448 13
all 4449
imp 4450 13
= 616 19
imp 4452 13
all 4453
imp 4454 13
imp 4455 13
+ 205 2
= 4457 55
imp 4458 13
all 4459
imp 4460 13
* 193 205
* 4462 2
= 4463 181
imp 4464 13
all 4465
imp 4466 13
imp 1658 4467
imp 4468 1773
imp 1370 4469
imp 1653 4470
imp 1645 4471
imp 747 4472
imp 4461 4473
imp 1641 4474
all 4475
all 4476
all 4477
all 4478
all 4479
all 4480
all 4481
= 1520 1349
imp 4483 13
all 4484
imp 4485 13
= 4457 503
imp 4487 13
all 4488
imp 4489 13
imp 1532 1651
all 4491
* 1535 759
s 4493
= 790 4494
imp 4495 13
all 4496
imp 4497 13
* 2 4494
+ 4499 320
= 236 4500
imp 4501 13
all 4502
imp 4503 13
imp 4504 13
imp 4498 4505
imp 4506 13
imp 4507 838
imp 4508 13
imp 4509 13
all 4510
imp 4511 13
imp 4512 13
all 4513
imp 4514 13
imp 4515 1772
imp 4468 4516
imp 1370 4517
imp 4492 4518
imp 1645 4519
imp 747 4520
imp 4490 4521
imp 4486 4522
all 4523
all 4524
all 4525
all 4526
all 4527
all 4528
all 4529
imp 4482 4530
imp 4456 4531
imp 4451 4532
imp 563 4533
imp 4447 4534
imp 4440 4535
imp 4401 4536
imp 2011 4537
imp 1996 4538
imp 1992 4539
imp 1594 4540
= 39 0
imp 4542 13
all 4543
imp 4544 13
= 247 181
imp 4546 13
all 4547
imp 4548 13
= 2 0
imp 254 4550
imp 4549 4551
all 4552
imp 4553 13
imp 4545 4554
imp 4555 13
= 114 172
imp 4557 13
all 4558
imp 4559 13
= 9 205
imp 4561 13
all 4562
imp 4563 13
imp 4564 871
all 4565
all 4566
* 503 1
s 4568
= 192 4569
imp 4570 13
all 4571
imp 4572 13
* 2 4569
+ 4574 19
= 7 4575
imp 4576 13
all 4577
imp 4578 13
imp 4579 13
imp 4573 4580
imp 4581 13
imp 4582 13
imp 4567 4583
imp 4584 13
imp 4585 13
imp 54 4586
imp 4587 13
imp 4588 13
all 4589
imp 4590 13
imp 4591 13
all 4592
imp 4593 13
imp 4594 2055
imp 4595 13
imp 4596 13
all 4597
imp 4598 13
= 18 0
imp 4600 13
all 4601
imp 4602 13
* 198 1
+ 7 4604
+ 37 777
= 4605 4606
imp 4607 13
all 4608
imp 4609 13
imp 4610 13
all 4611
imp 4612 13
imp 4613 13
imp 2436 4614
imp 4615 13
imp 4616 13
all 4617
imp 4618 13
imp 4619 13
imp 4603 4620
imp 633 4621
all 4622
= 1328 279
imp 4624 13
all 4625
imp 4626 13
= 691 7
imp 4628 13
all 4629
imp 4630 13
imp 4631 13
* 279 2
= 4633 181
imp 4634 13
all 4635
imp 4636 13
* 279 198
* 4638 2
= 4639 181
imp 4640 13
all 4641
imp 4642 13
imp 4637 4643
imp 4644 2197
imp 781 4645
imp 2089 4646
imp 2081 4647
imp 747 4648
imp 1348 4649
imp 2077 4650
all 4651
all 4652
all 4653
all 4654
all 4655
all 4656
all 4657
= 1520 237
imp 4659 13
all 4660
imp 4661 13
imp 1532 2087
all 4663
* 1535 236
s 4665
= 790 4666
imp 4667 13
all 4668
imp 4669 13
* 2 4666
+ 4671 320
= 308 4672
imp 4673 13
all 4674
imp 4675 13
imp 4676 13
imp 4670 4677
imp 4678 13
imp 4679 838
imp 4680 13
imp 4681 13
all 4682
imp 4683 13
imp 4684 13
all 4685
imp 4686 13
imp 4687 2196
imp 4644 4688
imp 781 4689
imp 4664 4690
imp 2081 4691
imp 747 4692
imp 1528 4693
imp 4662 4694
all 4695
all 4696
all 4697
all 4698
all 4699
all 4700
all 4701
imp 4658 4702
imp 4632 4703
imp 4627 4704
imp 1327 4705
imp 4623 4706
imp 4599 4707
imp 4560 4708
imp 4556 4709
imp 910 4710
imp 2417 4711
imp 1594 4712
all 4713
= 1339 2675
imp 4715 13
all 4716
imp 4717 13
+ 2680 55
= 193 4719
imp 4720 13
all 4721
imp 4722 13
imp 4723 13
imp 4718 4724
imp 4725 13
imp 2225 2692
imp 4727 13
imp 4728 13
all 4729
imp 4730 13
imp 4731 13
all 4732
imp 4733 13
imp 4734 13
imp 4726 4735
imp 4736 13
imp 4737 13
imp 2672 4738
imp 4739 13
imp 4740 13
imp 2590 4741
imp 4742 13
imp 4743 13
imp 2574 4744
imp 4745 13
= 39 181
imp 4747 13
all 4748
imp 4749 13
= 2 181
imp 254 4751
imp 767 4752
all 4753
imp 4754 13
imp 4750 4755
imp 4756 13
imp 1436 4614
imp 4758 13
imp 4759 13
all 4760
imp 4761 13
* 205 1
+ 7 4763
+ 37 1366
= 4764 4765
imp 4766 13
all 4767
imp 4768 13
imp 4769 13
all 4770
imp 4771 13
imp 4772 13
imp 2731 4773
imp 4774 13
imp 4775 13
all 4776
imp 4777 13
imp 4778 13
imp 1261 4779
imp 633 4780
all 4781
= 1328 10
imp 4783 13
all 4784
imp 4785 13
= 1294 7
imp 4787 13
all 4788
imp 4789 13
imp 4790 13
+ 759 2
= 4792 37
imp 4793 13
all 4794
imp 4795 13
imp 4796 852
imp 1824 887
imp 4798 13
imp 4799 13
imp 54 4800
imp 4801 13
imp 4802 13
all 4803
imp 4804 13
imp 4805 13
all 4806
imp 4807 13
imp 4808 901
imp 4809 13
imp 4810 13
all 4811
imp 4812 13
* 759 2
= 4814 1
imp 4815 13
all 4816
imp 4817 13
imp 4818 13
imp 911 4819
imp 3509 4820
imp 4821 13
imp 4813 4822
imp 4823 13
imp 4824 13
imp 855 4825
imp 4826 13
imp 4827 13
imp 4797 4828
imp 4829 13
imp 4830 13
all 4831
imp 4832 13
imp 4796 932
imp 3523 951
imp 4835 13
imp 4836 13
all 4837
imp 4838 13
imp 957 4819
imp 3509 4840
imp 4841 13
imp 4839 4842
imp 4843 13
imp 4844 13
imp 935 4845
imp 4846 13
imp 4847 13
imp 4834 4848
imp 4849 13
imp 4850 13
all 4851
imp 4852 13
imp 4853 972
imp 4833 4854
all 4855
all 4856
imp 2488 4857
imp 1377 4858
imp 781 4859
imp 2465 4860
imp 2457 4861
imp 747 4862
imp 1348 4863
imp 2453 4864
all 4865
all 4866
all 4867
all 4868
all 4869
all 4870
all 4871
= 1520 1129
imp 4873 13
all 4874
imp 4875 13
imp 1532 2463
all 4877
* 1535 308
s 4879
= 790 4880
imp 4881 13
all 4882
imp 4883 13
* 2 4880
+ 4885 320
= 60 4886
imp 4887 13
all 4888
imp 4889 13
imp 4890 13
imp 4884 4891
imp 4892 13
imp 4893 838
imp 4894 13
imp 4895 13
all 4896
imp 4897 13
imp 4898 13
all 4899
imp 4900 13
imp 4901 4857
imp 1377 4902
imp 781 4903
imp 4878 4904
imp 2457 4905
imp 747 4906
imp 1528 4907
imp 4876 4908
all 4909
all 4910
all 4911
all 4912
all 4913
all 4914
all 4915
imp 4872 4916
imp 4791 4917
imp 4786 4918
imp 1327 4919
imp 4782 4920
imp 4762 4921
imp 1238 4922
imp 4757 4923
imp 1445 4924
imp 4746 4925
imp 1594 4926
all 4927
all 4928
= 193 5
imp 4930 2857
imp 4931 13
imp 4932 13
all 4933
imp 4934 13
imp 4935 13
all 4936
imp 4937 13
+ 248 2
= 4939 2867
imp 4940 13
all 4941
imp 4942 13
+ 2872 205
= 279 4944
imp 4945 13
all 4946
imp 4947 13
imp 4948 13
imp 4943 4949
imp 4950 13
= 2575 2964
imp 4952 13
all 4953
imp 4954 13
+ 2969 198
= 279 4956
imp 4957 13
all 4958
imp 4959 13
imp 4960 13
imp 4955 4961
imp 4962 13
imp 2518 2981
imp 4964 13
imp 4965 13
all 4966
imp 4967 13
imp 4968 13
all 4969
imp 4970 13
imp 4971 13
imp 4963 4972
imp 4973 13
imp 4974 13
imp 2962 4975
imp 4976 13
imp 4977 13
imp 4951 4978
imp 4979 13
imp 4980 13
imp 4938 4981
imp 4982 13
imp 1705 700
imp 4984 13
imp 4985 13
all 4986
imp 4987 13
imp 3020 1303
imp 4989 13
imp 4990 13
all 4991
imp 4992 13
imp 4993 13
imp 1261 4994
imp 633 4995
all 4996
= 1328 281
imp 4998 13
all 4999
imp 5000 13
= 1520 1906
imp 5002 13
all 5003
imp 5004 13
imp 1532 2758
all 5006
* 1535 60
s 5008
= 790 5009
imp 5010 13
all 5011
imp 5012 13
* 2 5009
+ 5014 320
= 277 5015
imp 5016 13
all 5017
imp 5018 13
imp 5019 13
imp 5013 5020
imp 5021 13
imp 5022 838
imp 5023 13
imp 5024 13
all 5025
imp 5026 13
imp 5027 13
all 5028
imp 5029 13
imp 5030 1503
imp 1377 5031
imp 781 5032
imp 5007 5033
imp 2752 5034
imp 747 5035
imp 1528 5036
imp 5005 5037
all 5038
all 5039
all 5040
all 5041
all 5042
all 5043
all 5044
imp 2798 5045
imp 1338 5046
imp 5001 5047
imp 1327 5048
imp 4997 5049
imp 4988 5050
imp 1238 5051
imp 1234 5052
imp 1714 5053
imp 4983 5054
imp 1594 5055
all 5056
all 5057
all 5058
= 279 5
imp 5060 3147
imp 5061 13
imp 5062 13
all 5063
imp 5064 13
imp 5065 13
all 5066
imp 5067 13
+ 2378 2
* 37 279
s 5070
= 5069 5071
imp 5072 13
all 5073
imp 5074 13
* 2 5071
+ 5076 193
= 10 5077
imp 5078 13
all 5079
imp 5080 13
imp 5081 13
imp 5075 5082
imp 5083 13
* 191 300
s 5085
= 9 5086
imp 5087 13
all 5088
imp 5089 13
* 2 5086
+ 5091 7
= 642 5092
imp 5093 13
all 5094
imp 5095 13
imp 5096 13
imp 5090 5097
imp 5098 13
* 215 300
s 5100
= 18 5101
imp 5102 13
all 5103
imp 5104 13
* 2 5101
+ 5106 1
= 642 5107
imp 5108 13
all 5109
imp 5110 13
imp 5111 13
imp 5105 5112
imp 5113 13
imp 5114 3222
imp 5099 5115
imp 3166 5116
all 5117
all 5118
all 5119
* 1023 279
s 5121
= 174 5122
imp 5123 13
all 5124
imp 5125 13
* 2 5122
+ 5127 172
= 10 5128
imp 5129 13
all 5130
imp 5131 13
imp 5132 13
imp 5126 5133
imp 5134 13
imp 6 3247
imp 5136 13
imp 5137 13
all 5138
imp 5139 13
imp 5140 13
all 5141
imp 5142 13
imp 5143 13
imp 5135 5144
imp 5145 13
imp 5146 13
imp 5120 5147
imp 5148 13
imp 5149 13
imp 5084 5150
imp 5151 13
imp 5152 13
imp 5068 5153
imp 5154 13
imp 2129 700
imp 5156 13
imp 5157 13
all 5158
imp 5159 13
imp 3286 1303
imp 5161 13
imp 5162 13
all 5163
imp 5164 13
imp 5165 13
imp 1261 5166
imp 633 5167
all 5168
= 1328 300
imp 5170 13
all 5171
imp 5172 13
= 1520 278
imp 5174 13
all 5175
imp 5176 13
imp 1532 3047
all 5178
* 1535 277
s 5180
= 790 5181
imp 5182 13
all 5183
imp 5184 13
* 2 5181
+ 5186 320
= 1805 5187
imp 5188 13
all 5189
imp 5190 13
imp 5191 13
imp 5185 5192
imp 5193 13
imp 5194 838
imp 5195 13
imp 5196 13
all 5197
imp 5198 13
imp 5199 13
all 5200
imp 5201 13
imp 5202 1503
imp 1377 5203
imp 781 5204
imp 5179 5205
imp 3041 5206
imp 747 5207
imp 1528 5208
imp 5177 5209
all 5210
all 5211
all 5212
all 5213
all 5214
all 5215
all 5216
imp 3087 5217
imp 1338 5218
imp 5173 5219
imp 1327 5220
imp 5169 5221
imp 5160 5222
imp 1238 5223
imp 1234 5224
imp 2138 5225
imp 5155 5226
imp 1594 5227
all 5228
all 5229
all 5230
all 5231
imp 1022 3406
imp 5233 13
imp 5234 13
all 5235
imp 5236 13
imp 5237 13
all 5238
imp 5239 13
* 37 10
s 5241
= 1079 5242
imp 5243 13
all 5244
imp 5245 13
* 2 5242
+ 5247 0
= 281 5248
imp 5249 13
all 5250
imp 5251 13
imp 5252 13
imp 5246 5253
imp 5254 13
* 191 642
s 5256
= 9 5257
imp 5258 13
all 5259
imp 5260 13
* 2 5257
+ 5262 7
= 759 5263
imp 5264 13
all 5265
imp 5266 13
imp 5267 13
imp 5261 5268
imp 5269 13
* 215 642
s 5271
= 18 5272
imp 5273 13
all 5274
imp 5275 13
* 2 5272
+ 5277 1
= 759 5278
imp 5279 13
all 5280
imp 5281 13
imp 5282 13
imp 5276 5283
imp 5284 13
imp 5285 3460
imp 5270 5286
imp 3418 5287
all 5288
all 5289
all 5290
* 301 10
s 5292
= 174 5293
imp 5294 13
all 5295
imp 5296 13
* 2 5293
+ 5298 172
= 281 5299
imp 5300 13
all 5301
imp 5302 13
imp 5303 13
imp 5297 5304
imp 5305 13
imp 6 3485
imp 5307 13
imp 5308 13
all 5309
imp 5310 13
imp 5311 13
all 5312
imp 5313 13
imp 5314 13
imp 5306 5315
imp 5316 13
imp 5317 13
imp 5291 5318
imp 5319 13
imp 5320 13
imp 5255 5321
imp 5322 13
imp 5323 13
imp 5240 5324
imp 5325 13
imp 4808 700
imp 5327 13
imp 5328 13
all 5329
imp 5330 13
imp 3542 1303
imp 5332 13
imp 5333 13
all 5334
imp 5335 13
imp 5336 13
imp 1261 5337
imp 633 5338
all 5339
= 1328 642
imp 5341 13
all 5342
imp 5343 13
* 248 1805
s 5345
= 790 5346
imp 5347 13
all 5348
imp 5349 13
* 2 5346
+ 5351 320
= 2230 5352
imp 5353 13
all 5354
imp 5355 13
imp 5356 13
imp 5350 5357
imp 5358 13
imp 5359 838
imp 5360 13
imp 5361 13
all 5362
imp 5363 13
imp 5364 13
all 5365
imp 5366 13
imp 5367 1503
imp 1377 5368
imp 781 5369
imp 3315 5370
imp 3307 5371
imp 747 5372
imp 1348 5373
imp 3303 5374
all 5375
all 5376
all 5377
all 5378
all 5379
all 5380
all 5381
= 1520 2625
imp 5383 13
all 5384
imp 5385 13
imp 1532 3313
all 5387
* 1535 1805
s 5389
= 790 5390
imp 5391 13
all 5392
imp 5393 13
* 2 5390
+ 5395 320
= 2230 5396
imp 5397 13
all 5398
imp 5399 13
imp 5400 13
imp 5394 5401
imp 5402 13
imp 5403 838
imp 5404 13
imp 5405 13
all 5406
imp 5407 13
imp 5408 13
all 5409
imp 5410 13
imp 5411 1503
imp 1377 5412
imp 781 5413
imp 5388 5414
imp 3307 5415
imp 747 5416
imp 1528 5417
imp 5386 5418
all 5419
all 5420
all 5421
all 5422
all 5423
all 5424
all 5425
imp 5382 5426
imp 1338 5427
imp 5344 5428
imp 1327 5429
imp 5340 5430
imp 5331 5431
imp 1238 5432
imp 1234 5433
imp 3509 5434
imp 5326 5435
imp 1594 5436
all 5437
all 5438
all 5439
all 5440
all 5441
imp 1022 3645
imp 5443 13
imp 5444 13
all 5445
imp 5446 13
imp 5447 13
all 5448
imp 5449 13
= 300 1087
imp 5451 13
all 5452
imp 5453 13
imp 5454 13
imp 1085 5455
imp 5456 13
= 192 308
imp 5458 13
all 5459
imp 5460 13
= 236 1106
imp 5462 13
all 5463
imp 5464 13
imp 5465 13
imp 1104 5466
imp 5467 13
= 236 1121
imp 5469 13
all 5470
imp 5471 13
imp 5472 13
imp 1119 5473
imp 5474 13
imp 5475 3695
imp 5468 5476
imp 5461 5477
all 5478
all 5479
all 5480
* 750 181
s 5482
= 174 5483
imp 5484 13
all 5485
imp 5486 13
* 2 5483
+ 5488 172
= 300 5489
imp 5490 13
all 5491
imp 5492 13
imp 5493 13
imp 5487 5494
imp 5495 13
imp 6 3705
imp 5497 13
imp 5498 13
all 5499
imp 5500 13
imp 5501 13
all 5502
imp 5503 13
imp 5504 13
imp 5496 5505
imp 5506 13
imp 5507 13
imp 5481 5508
imp 5509 13
imp 5510 13
imp 5457 5511
imp 5512 13
imp 5513 13
imp 5450 5514
imp 5515 13
imp 2249 887
imp 5517 13
imp 5518 13
imp 54 5519
imp 5520 13
imp 5521 13
all 5522
imp 5523 13
imp 5524 13
all 5525
imp 5526 13
imp 5527 700
imp 5528 13
imp 5529 13
all 5530
imp 5531 13
imp 3762 1303
imp 5533 13
imp 5534 13
all 5535
imp 5536 13
imp 5537 13
imp 1261 5538
imp 633 5539
all 5540
= 1328 759
imp 5542 13
all 5543
imp 5544 13
= 2523 1385
imp 5546 13
all 5547
imp 5548 13
imp 5549 13
imp 1383 5550
imp 5551 13
imp 5552 838
imp 5553 13
imp 5554 13
all 5555
imp 5556 13
imp 5557 13
all 5558
imp 5559 13
imp 5560 1503
imp 1377 5561
imp 781 5562
imp 3571 5563
imp 3563 5564
imp 747 5565
imp 1348 5566
imp 3559 5567
all 5568
all 5569
all 5570
all 5571
all 5572
all 5573
all 5574
= 1520 2915
imp 5576 13
all 5577
imp 5578 13
imp 1532 3569
all 5580
= 2523 1543
imp 5582 13
all 5583
imp 5584 13
imp 5585 13
imp 1541 5586
imp 5587 13
imp 5588 838
imp 5589 13
imp 5590 13
all 5591
imp 5592 13
imp 5593 13
all 5594
imp 5595 13
imp 5596 1503
imp 1377 5597
imp 781 5598
imp 5581 5599
imp 3563 5600
imp 747 5601
imp 1528 5602
imp 5579 5603
all 5604
all 5605
all 5606
all 5607
all 5608
all 5609
all 5610
imp 5575 5611
imp 1338 5612
imp 5545 5613
imp 1327 5614
imp 5541 5615
imp 5532 5616
imp 1238 5617
imp 1234 5618
imp 3729 5619
imp 5516 5620
imp 1594 5621
all 5622
all 5623
all 5624
all 5625
all 5626
all 5627
imp 2629 3854
all 5629
all 5630
imp 5631 13
imp 1022 5632
imp 5633 13
imp 5634 13
all 5635
imp 5636 13
imp 5637 13
all 5638
imp 5639 13
= 192 60
imp 5641 13
all 5642
imp 5643 13
s 3363
= 9 5645
imp 5646 13
all 5647
imp 5648 13
= 262 3363
imp 5650 13
all 5651
imp 5652 13
imp 5653 271
imp 5654 13
imp 5655 13
imp 261 5656
imp 5657 13
imp 5658 419
imp 5658 13
imp 5660 470
imp 5661 13
imp 5659 5662
imp 5663 13
imp 35 5664
imp 5649 5665
all 5666
all 5667
imp 5668 13
imp 235 5669
imp 5670 13
imp 5671 13
imp 234 5672
imp 5673 13
imp 5674 13
all 5675
imp 5676 13
imp 5677 13
all 5678
imp 5679 13
imp 5680 13
all 5681
imp 5682 13
imp 5683 13
all 5684
imp 5685 13
imp 1128 5686
imp 1113 5687
imp 5644 5688
all 5689
all 5690
all 5691
* 1349 181
s 5693
= 174 5694
imp 5695 13
all 5696
imp 5697 13
* 2 5694
+ 5699 172
= 55 5700
imp 5701 13
all 5702
imp 5703 13
imp 5704 13
imp 5698 5705
imp 5706 13
imp 2629 520
all 5708
all 5709
imp 5710 13
imp 6 5711
imp 5712 13
imp 5713 13
all 5714
imp 5715 13
imp 5716 13
all 5717
imp 5718 13
imp 5719 13
imp 5707 5720
imp 5721 13
imp 5722 13
imp 5692 5723
imp 5724 13
imp 5725 13
imp 1094 5726
imp 5727 13
imp 5728 13
imp 5640 5729
imp 5730 13
imp 2542 887
imp 5732 13
imp 5733 13
imp 54 5734
imp 5735 13
imp 5736 13
all 5737
imp 5738 13
imp 5739 13
all 5740
imp 5741 13
imp 5742 700
imp 5743 13
imp 5744 13
all 5745
imp 5746 13
imp 3905 1303
imp 5748 13
imp 5749 13
all 5750
imp 5751 13
imp 5752 13
imp 1261 5753
imp 633 5754
all 5755
= 1328 236
imp 5757 13
all 5758
imp 5759 13
= 1339 3181
imp 5761 13
all 5762
imp 5763 13
imp 5764 3787
all 5765
all 5766
all 5767
all 5768
all 5769
all 5770
all 5771
= 1520 3181
imp 5773 13
all 5774
imp 5775 13
imp 1532 3781
all 5777
imp 5778 1561
imp 3775 5779
imp 747 5780
imp 1528 5781
imp 5776 5782
all 5783
all 5784
all 5785
all 5786
all 5787
all 5788
all 5789
imp 5772 5790
imp 1338 5791
imp 5760 5792
imp 1327 5793
imp 5756 5794
imp 5747 5795
imp 1238 5796
imp 1234 5797
imp 3872 5798
imp 5731 5799
imp 1594 5800
all 5801
all 5802
all 5803
all 5804
all 5805
all 5806
all 5807
v n30
* 1 5809
s 5810
+ 5811 2
= 5812 66
imp 5813 13
all 5814
imp 5815 13
+ 71 5810
= 26 5817
imp 5818 13
all 5819
imp 5820 13
imp 5821 13
imp 5816 5822
imp 5823 13
imp 35 5824
imp 59 5825
all 5826
all 5827
imp 5828 102
imp 5829 13
imp 5830 13
imp 54 5831
imp 5832 13
imp 5833 13
all 5834
imp 5835 13
imp 5836 13
all 5837
imp 5838 13
imp 5839 150
imp 5840 13
imp 5841 13
all 5842
imp 5843 13
imp 5844 13
all 5845
imp 5846 13
imp 35 5847
imp 2919 5848
all 5849
all 5850
imp 5851 13
imp 1022 5852
imp 5853 13
imp 5854 13
all 5855
imp 5856 13
imp 5857 13
all 5858
imp 5859 13
s 3602
= 9 5861
imp 5862 13
all 5863
imp 5864 13
= 262 3602
imp 5866 13
all 5867
imp 5868 13
imp 5869 271
imp 5870 13
imp 5871 13
imp 261 5872
imp 5873 13
imp 5874 419
imp 5874 13
imp 5876 470
imp 5877 13
imp 5875 5878
imp 5879 13
imp 35 5880
imp 5865 5881
all 5882
all 5883
imp 5884 13
imp 235 5885
imp 5886 13
imp 5887 13
imp 234 5888
imp 5889 13
imp 5890 13
all 5891
imp 5892 13
imp 5893 13
all 5894
imp 5895 13
imp 5896 13
all 5897
imp 5898 13
imp 5899 13
all 5900
imp 5901 13
imp 1128 5902
imp 1113 5903
imp 1098 5904
all 5905
all 5906
all 5907
imp 2919 520
all 5909
all 5910
imp 5911 13
imp 6 5912
imp 5913 13
imp 5914 13
all 5915
imp 5916 13
imp 5917 13
all 5918
imp 5919 13
imp 5920 13
imp 1191 5921
imp 5922 13
imp 5923 13
imp 5908 5924
imp 5925 13
imp 5926 13
imp 1094 5927
imp 5928 13
imp 5929 13
imp 5860 5930
imp 5931 13
= 39 60
imp 5933 13
all 5934
imp 5935 13
imp 2833 887
imp 5937 13
imp 5938 13
imp 54 5939
imp 5940 13
imp 5941 13
all 5942
imp 5943 13
imp 5944 13
all 5945
imp 5946 13
imp 5947 700
imp 5948 13
imp 5949 13
all 5950
imp 5951 13
imp 641 3120
all 5953
all 5954
imp 5955 677
imp 5956 13
imp 5957 13
imp 54 5958
imp 5959 13
imp 5960 13
all 5961
imp 5962 13
imp 5963 13
all 5964
imp 5965 13
imp 5966 1303
imp 5967 13
imp 5968 13
all 5969
imp 5970 13
imp 5971 13
imp 1261 5972
imp 633 5973
all 5974
= 1328 308
imp 5976 13
all 5977
imp 5978 13
= 749 3654
imp 5980 13
all 5981
imp 5982 13
= 247 3363
imp 5984 13
all 5985
imp 5986 13
imp 5987 767
imp 724 5988
imp 1357 5989
all 5990
imp 5991 1506
imp 5983 5992
imp 747 5993
imp 1348 5994
imp 1343 5995
all 5996
all 5997
all 5998
all 5999
all 6000
all 6001
all 6002
imp 1532 5989
all 6004
imp 6005 1561
imp 5983 6006
imp 747 6007
imp 1528 6008
imp 1524 6009
all 6010
all 6011
all 6012
all 6013
all 6014
all 6015
all 6016
imp 6003 6017
imp 1338 6018
imp 5979 6019
imp 1327 6020
imp 5975 6021
imp 5952 6022
imp 1238 6023
imp 1234 6024
imp 5936 6025
imp 5932 6026
imp 1594 6027
all 6028
all 6029
all 6030
all 6031
all 6032
all 6033
all 6034
all 6035
v n31
* 1 6037
s 6038
+ 6039 2
= 6040 66
imp 6041 13
all 6042
imp 6043 13
+ 71 6038
= 26 6045
imp 6046 13
all 6047
imp 6048 13
imp 6049 13
imp 6044 6050
imp 6051 13
imp 35 6052
imp 59 6053
all 6054
all 6055
imp 6056 102
imp 6057 13
imp 6058 13
imp 54 6059
imp 6060 13
imp 6061 13
all 6062
imp 6063 13
imp 6064 13
all 6065
imp 6066 13
imp 6067 150
imp 6068 13
imp 6069 13
all 6070
imp 6071 13
imp 6072 13
all 6073
imp 6074 13
imp 35 6075
imp 1027 6076
all 6077
all 6078
imp 6079 13
imp 1022 6080
imp 6081 13
imp 6082 13
all 6083
imp 6084 13
imp 6085 13
all 6086
imp 6087 13
imp 6088 1213
imp 6089 13
= 39 277
imp 6091 13
all 6092
imp 6093 13
imp 3123 887
imp 6095 13
imp 6096 13
imp 54 6097
imp 6098 13
imp 6099 13
all 6100
imp 6101 13
imp 6102 13
all 6103
imp 6104 13
imp 6105 700
imp 6106 13
imp 6107 13
all 6108
imp 6109 13
imp 641 3379
all 6111
all 6112
imp 6113 677
imp 6114 13
imp 6115 13
imp 54 6116
imp 6117 13
imp 6118 13
all 6119
imp 6120 13
imp 6121 13
all 6122
imp 6123 13
imp 6124 1303
imp 6125 13
imp 6126 13
all 6127
imp 6128 13
imp 6129 13
imp 1261 6130
imp 633 6131
all 6132
imp 6133 1577
imp 6110 6134
imp 1238 6135
imp 1234 6136
imp 6094 6137
imp 6090 6138
imp 1594 6139
all 6140
all 6141
all 6142
all 6143
all 6144
all 6145
all 6146
all 6147
all 6148
spec 1605 205 3931
spec 6149 198 6150
spec 6036 55 6151
spec 5808 181 6152
spec 5628 0 6153
spec 5442 172 6154
spec 5232 26 6155
spec 5059 19 6156
spec 4929 7 6157
spec 4714 1 6158
spec 4541 2 6159
mp 1594 6160 3931
mp 1215 6161 3931
mp 1219 6162 3931
mp 1234 6163 3931
mp 1238 6164 3931
mp 1257 6165 3931
mp 1312 6166 3931
mp 1327 6167 3931
mp 1332 6168 3931
mp 1338 6169 3931
mp 1518 6170 3931
intro 6171
gen 6172
mp 3957 4397 6173
intro 6174
intro 6175
intro 6176
intro 6177
intro 6178
intro 6179
intro 6180
intro 6181
intro 6182
intro 6183
intro 6184
gen 6185
gen 6186
gen 6187
gen 6188
gen 6189
gen 6190
gen 6191
gen 6192
gen 6193
gen 6194
mp 1628 3956 6195
intro 6196
all 4712
all 4926
all 6199
all 5055
all 6201
all 6202
all 5227
all 6204
all 6205
all 6206
all 5436
all 6208
all 6209
all 6210
all 6211
all 5621
all 6213
all 6214
all 6215
all 6216
all 6217
all 5800
all 6219
all 6220
all 6221
all 6222
all 6223
all 6224
all 6027
all 6226
all 6227
all 6228
all 6229
all 6230
all 6231
all 6232
all 6139
all 6234
all 6235
all 6236
all 6237
all 6238
all 6239
all 6240
all 6241
spec 1593 205 3931
spec 6242 198 6243
spec 6233 55 6244
spec 6225 181 6245
spec 6218 0 6246
spec 6212 172 6247
spec 6207 26 6248
spec 6203 19 6249
spec 6200 7 6250
spec 6198 1 6251
spec 4540 2 6252
intro 6253
gen 6254
gen 6255
gen 6256
gen 6257
gen 6258
gen 6259
gen 6260
gen 6261
gen 6262
gen 6263
gen 6264
mp 1606 6197 6265
intro 6266
all 4072
all 4127
all 6269
all 4183
all 6271
all 6272
all 4240
all 6274
all 6275
all 6276
all 4290
all 6278
all 6279
all 6280
all 6281
all 4323
all 6283
all 6284
all 6285
all 6286
all 6287
all 4353
all 6289
all 6290
all 6291
all 6292
all 6293
all 6294
all 4367
all 6296
all 6297
all 6298
all 6299
all 6300
all 6301
all 6302
spec 1009 198 3931
spec 6303 55 6304
spec 6295 181 6305
spec 6288 0 6306
spec 6282 172 6307
spec 6277 26 6308
spec 6273 19 6309
spec 6270 7 6310
spec 6268 1 6311
spec 4018 2 6312
intro 6313
gen 6314
gen 6315
gen 6316
gen 6317
gen 6318
gen 6319
gen 6320
gen 6321
gen 6322
gen 6323
mp 1021 6267 6324"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
