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
* 19 2
= 725 1
imp 726 13
all 727
imp 728 13
imp 729 13
s 281
+ 731 2
v n22
s 733
= 732 734
imp 735 13
all 736
imp 737 13
= 732 300
imp 739 13
all 740
imp 741 13
= 114 10
imp 743 13
all 744
imp 745 13
* 300 10
s 747
+ 748 2
v n23
s 750
= 749 751
imp 752 13
all 753
imp 754 13
= 3 300
imp 756 13
all 757
imp 758 13
v n24
= 247 760
imp 761 13
all 762
imp 763 13
= 247 281
imp 765 13
all 766
imp 767 13
imp 764 768
imp 724 769
imp 759 770
all 771
* 642 2
= 773 747
imp 774 13
all 775
imp 776 13
* 642 300
* 778 2
= 779 747
imp 780 13
all 781
imp 782 13
imp 777 783
s 320
+ 785 2
s 642
* 787 733
s 788
= 786 789
imp 790 13
all 791
imp 792 13
* 2 789
+ 794 320
= 750 795
imp 796 13
all 797
imp 798 13
imp 799 13
imp 793 800
imp 801 13
+ 205 198
* 803 803
+ 804 205
+ 193 805
* 806 806
+ 807 193
+ 279 808
* 809 809
+ 810 279
+ 10 811
* 812 812
+ 813 10
+ 281 814
* 815 815
+ 816 281
s 817
+ 818 2
* 301 1
s 820
= 819 821
imp 822 13
all 823
imp 824 13
* 2 821
+ 826 817
= 7 827
imp 828 13
all 829
imp 830 13
imp 831 13
imp 825 832
imp 833 13
imp 834 13
imp 802 835
imp 836 13
imp 837 13
all 838
imp 839 13
imp 840 13
all 841
imp 842 13
+ 26 19
* 844 844
+ 845 26
+ 172 846
* 847 847
+ 848 172
+ 0 849
* 850 850
+ 851 0
+ 181 852
* 853 853
+ 854 181
+ 55 855
* 856 856
+ 857 55
s 858
+ 859 2
v n17
* 861 300
s 862
* 863 1
s 864
= 860 865
imp 866 13
all 867
imp 868 13
* 2 865
+ 870 858
= 7 871
imp 872 13
all 873
imp 874 13
imp 875 13
imp 869 876
imp 877 13
imp 878 13
imp 802 879
imp 880 13
imp 881 13
all 882
imp 883 13
imp 884 13
all 885
imp 886 13
+ 60 2
= 888 37
imp 889 13
all 890
imp 891 13
= 7 36
imp 892 893
= 55 36
imp 895 893
v n25
* 1 897
s 898
+ 899 2
= 900 66
imp 901 13
all 902
imp 903 13
+ 71 898
= 26 905
imp 906 13
all 907
imp 908 13
imp 909 13
imp 904 910
imp 911 13
imp 35 912
imp 59 913
all 914
all 915
= 192 88
imp 917 13
all 918
imp 919 13
+ 93 19
= 7 921
imp 922 13
all 923
imp 924 13
imp 925 13
imp 920 926
imp 927 13
imp 928 13
imp 916 929
imp 930 13
imp 931 13
imp 54 932
imp 933 13
imp 934 13
all 935
imp 936 13
imp 937 13
all 938
imp 939 13
* 2 1
= 941 198
imp 942 13
imp 940 943
imp 944 13
imp 945 13
all 946
imp 947 13
= 39 60
imp 949 13
all 950
imp 951 13
imp 895 13
* 60 2
= 954 1
imp 955 13
all 956
imp 957 13
imp 958 13
imp 953 959
imp 952 960
imp 961 13
imp 948 962
imp 963 13
imp 964 13
imp 896 965
imp 966 13
imp 967 13
imp 894 968
imp 969 13
imp 970 13
all 971
imp 972 13
= 1 36
imp 892 974
= 281 36
imp 976 974
imp 567 913
all 978
all 979
imp 980 602
imp 981 13
imp 982 13
imp 54 983
imp 984 13
imp 985 13
all 986
imp 987 13
imp 988 13
all 989
imp 990 13
= 941 300
imp 992 13
imp 991 993
imp 994 13
imp 995 13
all 996
imp 997 13
imp 976 13
imp 999 959
imp 952 1000
imp 1001 13
imp 998 1002
imp 1003 13
imp 1004 13
imp 977 1005
imp 1006 13
imp 1007 13
imp 975 1008
imp 1009 13
imp 1010 13
all 1011
imp 1012 13
= 1 2
imp 1013 1014
imp 973 1015
all 1016
all 1017
= 181 36
imp 1019 893
= 941 55
imp 1021 13
imp 940 1022
imp 1023 13
imp 1024 13
all 1025
imp 1026 13
imp 1019 13
imp 1028 959
imp 952 1029
imp 1030 13
imp 1027 1031
imp 1032 13
imp 1033 13
imp 1020 1034
imp 1035 13
imp 1036 13
imp 894 1037
imp 1038 13
imp 1039 13
all 1040
imp 1041 13
= 10 36
imp 1043 974
= 941 281
imp 1045 13
imp 991 1046
imp 1047 13
imp 1048 13
all 1049
imp 1050 13
imp 1043 13
imp 1052 959
imp 952 1053
imp 1054 13
imp 1051 1055
imp 1056 13
imp 1057 13
imp 1044 1058
imp 1059 13
imp 1060 13
imp 975 1061
imp 1062 13
imp 1063 13
all 1064
imp 1065 13
imp 1066 1014
imp 1042 1067
all 1068
all 1069
imp 1070 13
imp 1018 1071
imp 1072 13
imp 887 1073
imp 843 1074
imp 784 1075
imp 772 1076
imp 755 1077
imp 746 1078
imp 742 1079
imp 738 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
imp 730 1095
imp 724 1096
imp 709 1097
imp 630 1098
imp 118 1099
imp 563 1100
imp 548 1101
imp 544 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
= 19 5
= 9 248
imp 1115 13
all 1116
imp 1117 13
* 1 861
s 1119
+ 1120 2
= 1121 66
imp 1122 13
all 1123
imp 1124 13
+ 71 1119
= 26 1126
imp 1127 13
all 1128
imp 1129 13
imp 1130 13
imp 1125 1131
imp 1132 13
imp 35 1133
imp 59 1134
all 1135
all 1136
imp 1137 102
imp 1138 13
imp 1139 13
imp 54 1140
imp 1141 13
imp 1142 13
all 1143
imp 1144 13
imp 1145 13
all 1146
imp 1147 13
imp 1148 150
imp 1149 13
imp 1150 13
all 1151
imp 1152 13
imp 1153 13
all 1154
imp 1155 13
imp 35 1156
imp 1118 1157
all 1158
all 1159
imp 1160 13
imp 1114 1161
imp 1162 13
imp 1163 13
all 1164
imp 1165 13
imp 1166 13
all 1167
imp 1168 13
* 37 19
s 1170
= 9 1171
imp 1172 13
all 1173
imp 1174 13
* 2 1171
+ 1176 7
= 26 1177
imp 1178 13
all 1179
imp 1180 13
imp 1181 13
imp 1175 1182
imp 1183 13
= 192 55
imp 1185 13
all 1186
imp 1187 13
* 191 0
s 1189
= 9 1190
imp 1191 13
all 1192
imp 1193 13
* 2 1190
+ 1195 7
= 181 1196
imp 1197 13
all 1198
imp 1199 13
imp 1200 13
imp 1194 1201
imp 1202 13
* 215 0
s 1204
= 18 1205
imp 1206 13
all 1207
imp 1208 13
* 2 1205
+ 1210 1
= 181 1211
imp 1212 13
all 1213
imp 1214 13
imp 1215 13
imp 1209 1216
imp 1217 13
= 9 301
imp 1219 13
all 1220
imp 1221 13
= 262 300
imp 1223 13
all 1224
imp 1225 13
imp 1226 271
imp 1227 13
imp 1228 13
imp 261 1229
imp 1230 13
imp 1231 419
imp 1231 13
imp 1233 470
imp 1234 13
imp 1232 1235
imp 1236 13
imp 35 1237
imp 1222 1238
all 1239
all 1240
imp 1241 13
imp 235 1242
imp 1243 13
imp 1244 13
imp 234 1245
imp 1246 13
imp 1247 13
all 1248
imp 1249 13
imp 1250 13
all 1251
imp 1252 13
imp 1253 13
all 1254
imp 1255 13
imp 1256 13
all 1257
imp 1258 13
imp 1218 1259
imp 1203 1260
imp 1188 1261
all 1262
all 1263
all 1264
* 173 19
s 1266
= 18 1267
imp 1268 13
all 1269
imp 1270 13
* 2 1267
+ 1272 1
= 26 1273
imp 1274 13
all 1275
imp 1276 13
imp 1277 13
imp 1271 1278
imp 1279 13
= 7 5
imp 1118 520
all 1282
all 1283
imp 1284 13
imp 1281 1285
imp 1286 13
imp 1287 13
all 1288
imp 1289 13
imp 1290 13
all 1291
imp 1292 13
imp 1293 13
imp 1280 1294
imp 1295 13
imp 1296 13
imp 1265 1297
imp 1298 13
imp 1299 13
imp 1184 1300
imp 1301 13
imp 1302 13
imp 1169 1303
imp 1304 13
= 39 181
imp 1306 13
all 1307
imp 1308 13
+ 503 2
= 1310 11
imp 1311 13
all 1312
imp 1313 13
= 114 181
imp 1315 13
all 1316
imp 1317 13
s 181
+ 1319 2
= 1320 731
imp 1321 13
all 1322
imp 1323 13
* 248 10
s 1325
= 786 1326
imp 1327 13
all 1328
imp 1329 13
* 2 1326
+ 1331 320
= 281 1332
imp 1333 13
all 1334
imp 1335 13
imp 1336 13
imp 1330 1337
imp 1338 13
* 242 1
s 1340
= 860 1341
imp 1342 13
all 1343
imp 1344 13
* 2 1341
+ 1346 858
= 7 1347
imp 1348 13
all 1349
imp 1350 13
imp 1351 13
imp 1345 1352
imp 1353 13
imp 1354 13
imp 1339 1355
imp 1356 13
imp 1357 13
all 1358
imp 1359 13
imp 1360 13
all 1361
imp 1362 13
= 114 0
imp 1364 13
all 1365
imp 1366 13
= 114 172
imp 1368 13
all 1369
imp 1370 13
= 9 279
imp 1372 13
all 1373
imp 1374 13
* 1 750
s 1376
+ 1377 2
= 1378 66
imp 1379 13
all 1380
imp 1381 13
+ 71 1376
= 26 1383
imp 1384 13
all 1385
imp 1386 13
imp 1387 13
imp 1382 1388
imp 1389 13
imp 35 1390
imp 1375 1391
all 1392
all 1393
+ 86 2
* 248 1
s 1396
= 1395 1397
imp 1398 13
all 1399
imp 1400 13
* 2 1397
+ 1402 0
= 7 1403
imp 1404 13
all 1405
imp 1406 13
imp 1407 13
imp 1401 1408
imp 1409 13
imp 1410 13
imp 1394 1411
imp 1412 13
imp 1413 13
imp 54 1414
imp 1415 13
imp 1416 13
all 1417
imp 1418 13
imp 1419 13
all 1420
imp 1421 13
= 9 193
imp 1423 13
all 1424
imp 1425 13
imp 1426 1391
all 1427
all 1428
= 174 1341
imp 1430 13
all 1431
imp 1432 13
+ 1346 172
= 7 1434
imp 1435 13
all 1436
imp 1437 13
imp 1438 13
imp 1433 1439
imp 1440 13
imp 1441 13
imp 1429 1442
imp 1443 13
imp 1444 13
imp 54 1445
imp 1446 13
imp 1447 13
all 1448
imp 1449 13
imp 1450 13
all 1451
imp 1452 13
= 9 205
imp 1454 13
all 1455
imp 1456 13
* 1 38
s 1458
+ 1459 2
= 1460 66
imp 1461 13
all 1462
imp 1463 13
+ 71 1458
= 26 1465
imp 1466 13
all 1467
imp 1468 13
imp 1469 13
imp 1464 1470
imp 1471 13
imp 35 1472
imp 1457 1473
all 1474
all 1475
* 503 1
s 1477
= 85 1478
imp 1479 13
all 1480
imp 1481 13
* 2 1478
+ 1483 26
= 7 1484
imp 1485 13
all 1486
imp 1487 13
imp 1488 13
imp 1482 1489
imp 1490 13
imp 1491 13
imp 1476 1492
imp 1493 13
imp 1494 13
imp 54 1495
imp 1496 13
imp 1497 13
all 1498
imp 1499 13
imp 1500 13
all 1501
imp 1502 13
= 9 198
imp 1504 13
all 1505
imp 1506 13
imp 1507 1473
all 1508
all 1509
* 1319 1
s 1511
= 192 1512
imp 1513 13
all 1514
imp 1515 13
* 2 1512
+ 1517 19
= 7 1518
imp 1519 13
all 1520
imp 1521 13
imp 1522 13
imp 1516 1523
imp 1524 13
imp 1525 13
imp 1510 1526
imp 1527 13
imp 1528 13
imp 54 1529
imp 1530 13
imp 1531 13
all 1532
imp 1533 13
imp 1534 13
all 1535
imp 1536 13
+ 205 2
= 1538 26
imp 1539 13
all 1540
imp 1541 13
+ 26 2
* 205 7
= 1543 1544
imp 1545 13
all 1546
imp 1547 13
+ 198 2
= 1549 19
imp 1550 13
all 1551
imp 1552 13
+ 19 2
* 198 1
= 1554 1555
imp 1556 13
all 1557
imp 1558 13
imp 1559 13
imp 1553 1560
imp 1561 13
imp 1562 13
imp 1548 1563
imp 1564 13
imp 1565 13
imp 1542 1566
imp 1567 13
imp 1537 1568
imp 1503 1569
imp 1453 1570
imp 1422 1571
all 1572
all 1573
all 1574
all 1575
imp 1576 13
imp 1371 1577
imp 1578 13
imp 1579 13
imp 1367 1580
imp 1581 13
imp 1363 1582
imp 1324 1583
imp 1318 1584
imp 1314 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
imp 1309 1594
imp 1305 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
= 39 172
imp 1604 13
all 1605
imp 1606 13
= 247 0
imp 1608 13
all 1609
imp 1610 13
= 2 172
imp 254 1612
imp 1611 1613
all 1614
imp 1615 13
imp 1607 1616
imp 1617 13
= 114 26
imp 1619 13
all 1620
imp 1621 13
= 114 19
imp 1623 13
all 1624
imp 1625 13
+ 55 2
= 1627 37
imp 1628 13
all 1629
imp 1630 13
imp 1631 893
= 0 36
imp 1633 893
* 1 10
s 1635
+ 1636 2
= 1637 66
imp 1638 13
all 1639
imp 1640 13
+ 71 1635
= 26 1642
imp 1643 13
all 1644
imp 1645 13
imp 1646 13
imp 1641 1647
imp 1648 13
imp 35 1649
imp 59 1650
all 1651
all 1652
imp 1653 929
imp 1654 13
imp 1655 13
imp 54 1656
imp 1657 13
imp 1658 13
all 1659
imp 1660 13
imp 1661 13
all 1662
imp 1663 13
= 941 181
imp 1665 13
imp 1664 1666
imp 1667 13
imp 1668 13
all 1669
imp 1670 13
= 39 55
imp 1672 13
all 1673
imp 1674 13
imp 1633 13
* 55 2
= 1677 1
imp 1678 13
all 1679
imp 1680 13
imp 1681 13
imp 1676 1682
imp 1675 1683
imp 1684 13
imp 1671 1685
imp 1686 13
imp 1687 13
imp 1634 1688
imp 1689 13
imp 1690 13
imp 1632 1691
imp 1692 13
imp 1693 13
all 1694
imp 1695 13
imp 1631 974
= 26 36
imp 1698 974
imp 567 1650
all 1700
all 1701
imp 1702 602
imp 1703 13
imp 1704 13
imp 54 1705
imp 1706 13
imp 1707 13
all 1708
imp 1709 13
imp 1710 13
all 1711
imp 1712 13
= 941 172
imp 1714 13
imp 1713 1715
imp 1716 13
imp 1717 13
all 1718
imp 1719 13
imp 1698 13
imp 1721 1682
imp 1675 1722
imp 1723 13
imp 1720 1724
imp 1725 13
imp 1726 13
imp 1699 1727
imp 1728 13
imp 1729 13
imp 1697 1730
imp 1731 13
imp 1732 13
all 1733
imp 1734 13
imp 1735 1014
imp 1696 1736
all 1737
all 1738
= 172 36
imp 1740 893
= 941 0
imp 1742 13
imp 1664 1743
imp 1744 13
imp 1745 13
all 1746
imp 1747 13
imp 1740 13
imp 1749 1682
imp 1675 1750
imp 1751 13
imp 1748 1752
imp 1753 13
imp 1754 13
imp 1741 1755
imp 1756 13
imp 1757 13
imp 1632 1758
imp 1759 13
imp 1760 13
all 1761
imp 1762 13
= 19 36
imp 1764 974
= 941 26
imp 1766 13
imp 1713 1767
imp 1768 13
imp 1769 13
all 1770
imp 1771 13
imp 1764 13
imp 1773 1682
imp 1675 1774
imp 1775 13
imp 1772 1776
imp 1777 13
imp 1778 13
imp 1765 1779
imp 1780 13
imp 1781 13
imp 1697 1782
imp 1783 13
imp 1784 13
all 1785
imp 1786 13
imp 1787 1014
imp 1763 1788
all 1789
all 1790
* 0 172
= 1792 36
imp 1793 893
* 181 0
= 941 1795
imp 1796 13
imp 1664 1797
imp 1798 13
imp 1799 13
all 1800
imp 1801 13
imp 1793 13
imp 1803 1682
imp 1675 1804
imp 1805 13
imp 1802 1806
imp 1807 13
imp 1808 13
imp 1794 1809
imp 1810 13
imp 1811 13
imp 1632 1812
imp 1813 13
imp 1814 13
all 1815
imp 1816 13
* 26 19
= 1818 36
imp 1819 974
* 172 26
= 941 1821
imp 1822 13
imp 1713 1823
imp 1824 13
imp 1825 13
all 1826
imp 1827 13
imp 1819 13
imp 1829 1682
imp 1675 1830
imp 1831 13
imp 1828 1832
imp 1833 13
imp 1834 13
imp 1820 1835
imp 1836 13
imp 1837 13
imp 1697 1838
imp 1839 13
imp 1840 13
all 1841
imp 1842 13
imp 1843 1014
imp 1817 1844
all 1845
all 1846
imp 1791 1847
imp 1739 1848
imp 633 1849
imp 118 1850
imp 1626 1851
imp 1622 1852
imp 1618 1853
all 1854
all 1855
all 1856
all 1857
all 1858
= 281 5
= 9 278
imp 1861 13
all 1862
imp 1863 13
v n28
* 1 1865
s 1866
+ 1867 2
= 1868 66
imp 1869 13
all 1870
imp 1871 13
+ 71 1866
= 26 1873
imp 1874 13
all 1875
imp 1876 13
imp 1877 13
imp 1872 1878
imp 1879 13
imp 35 1880
imp 59 1881
all 1882
all 1883
imp 1884 102
imp 1885 13
imp 1886 13
imp 54 1887
imp 1888 13
imp 1889 13
all 1890
imp 1891 13
imp 1892 13
all 1893
imp 1894 13
imp 1895 150
imp 1896 13
imp 1897 13
all 1898
imp 1899 13
imp 1900 13
all 1901
imp 1902 13
imp 35 1903
imp 1864 1904
all 1905
all 1906
imp 1907 13
imp 1860 1908
imp 1909 13
imp 1910 13
all 1911
imp 1912 13
imp 1913 13
all 1914
imp 1915 13
+ 11 2
* 37 281
s 1918
= 1917 1919
imp 1920 13
all 1921
imp 1922 13
* 2 1919
+ 1924 10
= 300 1925
imp 1926 13
all 1927
imp 1928 13
imp 1929 13
imp 1923 1930
imp 1931 13
= 192 308
imp 1933 13
all 1934
imp 1935 13
* 191 861
s 1937
= 9 1938
imp 1939 13
all 1940
imp 1941 13
* 2 1938
+ 1943 7
= 236 1944
imp 1945 13
all 1946
imp 1947 13
imp 1948 13
imp 1942 1949
imp 1950 13
* 215 861
s 1952
= 18 1953
imp 1954 13
all 1955
imp 1956 13
* 2 1953
+ 1958 1
= 236 1959
imp 1960 13
all 1961
imp 1962 13
imp 1963 13
imp 1957 1964
imp 1965 13
v n26
s 1967
= 9 1968
imp 1969 13
all 1970
imp 1971 13
= 262 1967
imp 1973 13
all 1974
imp 1975 13
imp 1976 271
imp 1977 13
imp 1978 13
imp 261 1979
imp 1980 13
imp 1981 419
imp 1981 13
imp 1983 470
imp 1984 13
imp 1982 1985
imp 1986 13
imp 35 1987
imp 1972 1988
all 1989
all 1990
imp 1991 13
imp 235 1992
imp 1993 13
imp 1994 13
imp 234 1995
imp 1996 13
imp 1997 13
all 1998
imp 1999 13
imp 2000 13
all 2001
imp 2002 13
imp 2003 13
all 2004
imp 2005 13
imp 2006 13
all 2007
imp 2008 13
imp 1966 2009
imp 1951 2010
imp 1936 2011
all 2012
all 2013
all 2014
s 279
+ 2016 2
* 787 281
s 2018
= 2017 2019
imp 2020 13
all 2021
imp 2022 13
* 2 2019
+ 2024 279
= 300 2025
imp 2026 13
all 2027
imp 2028 13
imp 2029 13
imp 2023 2030
imp 2031 13
= 10 5
imp 1864 520
all 2034
all 2035
imp 2036 13
imp 2033 2037
imp 2038 13
imp 2039 13
all 2040
imp 2041 13
imp 2042 13
all 2043
imp 2044 13
imp 2045 13
imp 2032 2046
imp 2047 13
imp 2048 13
imp 2015 2049
imp 2050 13
imp 2051 13
imp 1932 2052
imp 2053 13
imp 2054 13
imp 1916 2055
imp 2056 13
= 39 236
imp 2058 13
all 2059
imp 2060 13
= 39 193
imp 2062 13
all 2063
imp 2064 13
= 247 279
imp 2066 13
all 2067
imp 2068 13
= 2 193
imp 254 2070
imp 2069 2071
all 2072
imp 2073 13
imp 2065 2074
imp 2075 13
= 114 205
imp 2077 13
all 2078
imp 2079 13
= 9 300
imp 2081 13
all 2082
imp 2083 13
imp 2084 1391
all 2085
all 2086
* 11 1
s 2088
= 192 2089
imp 2090 13
all 2091
imp 2092 13
* 2 2089
+ 2094 19
= 7 2095
imp 2096 13
all 2097
imp 2098 13
imp 2099 13
imp 2093 2100
imp 2101 13
imp 2102 13
imp 2087 2103
imp 2104 13
imp 2105 13
imp 54 2106
imp 2107 13
imp 2108 13
all 2109
imp 2110 13
imp 2111 13
all 2112
imp 2113 13
* 10 1
+ 7 2115
* 10 2
+ 37 2117
= 2116 2118
imp 2119 13
all 2120
imp 2121 13
imp 2122 13
all 2123
imp 2124 13
imp 2125 13
imp 2114 2126
imp 2127 13
imp 2128 13
all 2129
imp 2130 13
= 18 193
imp 2132 13
all 2133
imp 2134 13
* 1 760
s 2136
+ 2137 2
= 2138 66
imp 2139 13
all 2140
imp 2141 13
+ 71 2136
= 26 2143
imp 2144 13
all 2145
imp 2146 13
imp 2147 13
imp 2142 2148
imp 2149 13
imp 35 2150
imp 641 2151
all 2152
all 2153
imp 2154 677
imp 2155 13
imp 2156 13
imp 54 2157
imp 2158 13
imp 2159 13
all 2160
imp 2161 13
imp 2162 13
all 2163
imp 2164 13
* 281 1
+ 7 2166
* 281 2
+ 37 2168
= 2167 2169
imp 2170 13
all 2171
imp 2172 13
imp 2173 13
all 2174
imp 2175 13
imp 2176 13
imp 2165 2177
imp 2178 13
imp 2179 13
all 2180
imp 2181 13
imp 2182 13
imp 2135 2183
imp 633 2184
all 2185
= 39 198
imp 2187 13
all 2188
imp 2189 13
= 247 205
imp 2191 13
all 2192
imp 2193 13
= 2 198
imp 254 2195
imp 2194 2196
all 2197
imp 2198 13
imp 2190 2199
imp 2200 13
* 198 2
= 2202 861
imp 2203 13
all 2204
imp 2205 13
* 193 2
= 2207 198
imp 2208 13
all 2209
imp 2210 13
imp 2211 13
s 503
+ 2213 2
= 2214 787
imp 2215 13
all 2216
imp 2217 13
= 1549 503
imp 2219 13
all 2220
imp 2221 13
s 861
= 1320 2223
imp 2224 13
all 2225
imp 2226 13
= 3 242
imp 2228 13
all 2229
imp 2230 13
= 247 236
imp 2232 13
all 2233
imp 2234 13
= 247 55
imp 2236 13
all 2237
imp 2238 13
imp 2235 2239
imp 724 2240
imp 2231 2241
all 2242
= 2202 181
imp 2244 13
all 2245
imp 2246 13
* 205 2
= 2248 181
imp 2249 13
all 2250
imp 2251 13
* 205 198
* 2253 2
= 2254 181
imp 2255 13
all 2256
imp 2257 13
imp 2252 2258
s 248
* 2260 642
s 2261
= 786 2262
imp 2263 13
all 2264
imp 2265 13
* 2 2262
+ 2267 320
= 861 2268
imp 2269 13
all 2270
imp 2271 13
imp 2272 13
imp 2266 2273
imp 2274 13
imp 2275 1355
imp 2276 13
imp 2277 13
all 2278
imp 2279 13
imp 2280 13
all 2281
imp 2282 13
= 39 503
imp 2284 13
all 2285
imp 2286 13
= 247 242
imp 2288 13
all 2289
imp 2290 13
= 2 503
imp 254 2292
imp 2291 2293
all 2294
imp 2295 13
imp 2287 2296
imp 2297 13
* 503 2
= 2299 861
imp 2300 13
all 2301
imp 2302 13
= 2299 181
imp 2304 13
all 2305
imp 2306 13
imp 2307 13
imp 2303 2308
imp 2309 13
imp 2310 13
imp 2298 2311
imp 2312 13
s 60
* 2314 279
= 2315 308
v n29
* 751 2317
s 2318
= 786 2319
imp 2320 13
all 2321
imp 2322 13
v n30
* 2 2319
+ 2325 320
= 2324 2326
imp 2327 13
all 2328
imp 2329 13
imp 2330 13
imp 2323 2331
imp 2332 13
* 734 1
s 2334
= 819 2335
imp 2336 13
all 2337
imp 2338 13
* 2 2335
+ 2340 817
= 7 2341
imp 2342 13
all 2343
imp 2344 13
imp 2345 13
imp 2339 2346
imp 2347 13
imp 2348 13
imp 2333 2349
imp 2350 13
imp 2351 13
all 2352
imp 2353 13
imp 2354 13
all 2355
imp 2356 13
= 860 821
imp 2358 13
all 2359
imp 2360 13
+ 826 858
= 7 2362
imp 2363 13
all 2364
imp 2365 13
imp 2366 13
imp 2361 2367
imp 2368 13
imp 2369 13
imp 2333 2370
imp 2371 13
imp 2372 13
all 2373
imp 2374 13
imp 2375 13
all 2376
imp 2377 13
+ 281 10
* 2379 2379
+ 2380 281
+ 300 2381
* 2382 2382
+ 2383 300
+ 642 2384
* 2385 2385
+ 2386 642
+ 861 2387
* 2388 2388
+ 2389 861
+ 236 2390
* 2391 2391
+ 2392 236
= 2393 370
imp 2394 13
imp 2378 2395
imp 2396 13
imp 2397 13
imp 2357 2398
imp 2399 13
imp 2400 13
imp 2316 2401
imp 2402 13
imp 2403 13
all 2404
imp 2405 13
imp 2406 13
all 2407
imp 2408 13
imp 2409 13
all 2410
imp 2411 13
imp 2412 13
all 2413
imp 2414 13
imp 2415 13
all 2416
imp 2417 13
imp 2418 13
all 2419
imp 2420 13
imp 2421 13
all 2422
imp 2423 13
imp 2424 13
all 2425
imp 2426 13
imp 2427 13
all 2428
imp 2429 13
imp 2430 13
all 2431
imp 2432 13
imp 2433 13
all 2434
imp 2435 13
imp 2436 13
all 2437
imp 2438 13
imp 2439 13
all 2440
imp 2441 13
imp 2313 2442
imp 2313 13
* 248 642
s 2445
= 786 2446
imp 2447 13
all 2448
imp 2449 13
* 2 2446
+ 2451 320
= 861 2452
imp 2453 13
all 2454
imp 2455 13
imp 2456 13
imp 2450 2457
imp 2458 13
imp 2459 1355
imp 2460 13
imp 2461 13
all 2462
imp 2463 13
imp 2464 13
all 2465
imp 2466 13
+ 181 0
* 2468 2468
+ 2469 181
+ 55 2470
* 2471 2471
+ 2472 55
+ 198 2473
* 2474 2474
+ 2475 198
+ 205 2476
* 2477 2477
+ 2478 205
+ 193 2479
* 2480 2480
+ 2481 193
= 2482 448
imp 2483 13
all 2484
imp 2485 13
imp 2486 13
all 2487
imp 2488 13
imp 2489 13
all 2490
imp 2491 13
imp 2492 13
all 2493
imp 2494 13
imp 2495 13
all 2496
imp 2497 13
imp 2498 13
all 2499
imp 2500 13
imp 2501 13
imp 2467 2502
imp 2503 13
imp 2444 2504
imp 2505 13
imp 2443 2506
imp 2507 13
= 1319 55
+ 281 2
= 2510 37
imp 2511 13
all 2512
imp 2513 13
imp 2514 893
* 1 308
s 2516
+ 2517 2
= 2518 66
imp 2519 13
all 2520
imp 2521 13
+ 71 2516
= 26 2523
imp 2524 13
all 2525
imp 2526 13
imp 2527 13
imp 2522 2528
imp 2529 13
imp 35 2530
imp 59 2531
all 2532
all 2533
imp 2534 929
imp 2535 13
imp 2536 13
imp 54 2537
imp 2538 13
imp 2539 13
all 2540
imp 2541 13
imp 2542 13
all 2543
imp 2544 13
imp 2545 943
imp 2546 13
imp 2547 13
all 2548
imp 2549 13
= 39 281
imp 2551 13
all 2552
imp 2553 13
= 2168 1
imp 2555 13
all 2556
imp 2557 13
imp 2558 13
imp 953 2559
imp 2554 2560
imp 2561 13
imp 2550 2562
imp 2563 13
imp 2564 13
imp 896 2565
imp 2566 13
imp 2567 13
imp 2515 2568
imp 2569 13
imp 2570 13
all 2571
imp 2572 13
imp 2514 974
imp 1019 974
imp 567 2531
all 2576
all 2577
imp 2578 602
imp 2579 13
imp 2580 13
imp 54 2581
imp 2582 13
imp 2583 13
all 2584
imp 2585 13
imp 2586 13
all 2587
imp 2588 13
imp 2589 1022
imp 2590 13
imp 2591 13
all 2592
imp 2593 13
imp 1028 2559
imp 2554 2595
imp 2596 13
imp 2594 2597
imp 2598 13
imp 2599 13
imp 2575 2600
imp 2601 13
imp 2602 13
imp 2574 2603
imp 2604 13
imp 2605 13
all 2606
imp 2607 13
imp 2608 1014
imp 2573 2609
all 2610
all 2611
imp 2509 2612
imp 2508 2613
imp 2283 2614
imp 2259 2615
imp 2247 2616
imp 2243 2617
imp 2227 2618
imp 1318 2619
imp 2222 2620
imp 2218 2621
imp 2212 2622
imp 2206 2623
imp 2201 2624
imp 2186 2625
imp 2131 2626
imp 2080 2627
imp 2076 2628
imp 2061 2629
imp 2057 2630
all 2631
all 2632
all 2633
all 2634
all 2635
all 2636
all 2637
all 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
imp 1859 2649
imp 1603 2650
imp 1113 2651"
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
= 25 18
imp 114 89
all 115
imp 116 89
all 117
all 118
= 8 6
imp 120 89
all 121
imp 122 89
all 123
= 5 1
= 25 5
imp 126 89
all 127
imp 128 89
imp 125 129
all 130
all 131
v n3
+ 133 1
= 134 17
imp 135 89
all 136
imp 137 89
= 134 5
imp 139 89
all 140
imp 141 89
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 1
= 149 133
imp 150 89
all 151
imp 152 89
+ 148 17
+ 154 1
+ 133 5
= 155 156
imp 157 89
all 158
imp 159 89
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 17
+ 167 1
* 133 5
= 168 169
imp 170 89
all 171
imp 172 89
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 1
= 180 18
imp 181 89
all 182
imp 183 89
imp 184 138
all 185
all 186
all 187
s 17
+ 189 1
= 190 6
imp 191 89
all 192
imp 193 89
imp 129 194
all 195
all 196
= 7 5
imp 198 89
all 199
imp 200 89
imp 201 89
all 202
= 190 5
imp 204 89
all 205
imp 206 89
imp 125 89
imp 207 208
all 209
all 210
= 1 0
imp 212 89
s 1
= 5 214
imp 215 89
all 216
imp 217 89
imp 213 218
all 219
imp 129 89
= 8 17
imp 222 89
all 223
imp 224 89
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 8 0
imp 237 212
all 238
all 239
* 17 214
* 5 214
= 241 242
imp 243 37
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
+ 148 133
s 252
+ 253 1
= 254 18
imp 255 89
all 256
imp 257 89
* 252 252
+ 259 148
s 260
+ 261 1
* 18 18
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 258 268
all 269
all 270
all 271
all 272
+ 133 17
* 274 274
+ 275 133
* 8 8
+ 277 5
= 276 278
= 274 8
imp 279 280
all 281
all 282
all 283
all 284
= 133 5
= 17 1
imp 287 89
imp 286 288
imp 289 89
imp 279 290
all 291
all 292
all 293
all 294
s 51
+ 296 1
= 297 17
imp 298 89
all 299
imp 300 89
= 59 133
imp 302 89
all 303
imp 304 89
= 1 51
imp 306 89
= 1 17
imp 307 308
imp 305 309
all 310
imp 311 89
imp 301 312
imp 313 89
= 297 5
imp 315 89
all 316
imp 317 89
= 59 17
imp 319 89
all 320
imp 321 89
= 1 5
imp 307 323
imp 322 324
all 325
imp 326 89
imp 318 327
imp 328 89
= 70 5
imp 330 89
all 331
imp 332 89
imp 333 125
imp 125 333
imp 335 89
imp 334 336
imp 337 89
imp 329 338
imp 314 339
all 340
all 341
imp 237 89
all 343
imp 344 89
imp 345 212
all 346
imp 322 322
imp 102 348
all 349
imp 350 89
imp 92 351
imp 352 89
imp 353 89
imp 102 354
imp 355 89
all 356
+ 51 1
= 358 5
imp 359 89
all 360
imp 361 89
imp 362 218
all 363
= 358 6
imp 365 89
all 366
imp 367 89
all 368
s 133
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
= 7 133
imp 389 89
all 390
imp 391 89
+ 69 1
= 393 133
imp 394 89
imp 392 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 362 403
all 404
all 405
= 17 0
= 1 133
imp 407 408
= 358 133
imp 410 89
all 411
imp 412 89
* 133 1
+ 414 5
= 415 148
imp 416 89
all 417
imp 418 89
imp 419 89
imp 392 420
imp 421 89
imp 413 422
imp 423 89
imp 409 424
imp 425 89
imp 397 426
all 427
all 428
all 429
all 430
= 5 0
imp 432 308
= 358 17
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
+ 70 5
= 442 133
imp 443 89
all 444
imp 445 89
imp 446 89
imp 441 447
imp 448 89
imp 437 449
imp 450 89
imp 433 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 194 129
all 459
all 460
= 59 148
imp 462 89
all 463
imp 464 89
imp 305 322
imp 465 466
all 467
imp 468 89
imp 322 469
imp 470 89
imp 471 89
imp 305 472
imp 473 89
imp 465 322
imp 305 475
all 476
imp 477 89
imp 305 478
imp 479 89
imp 480 89
imp 322 481
imp 482 89
imp 474 483
all 484
all 485
all 486
= 414 17
imp 488 89
all 489
imp 490 89
= 414 18
imp 492 89
all 493
imp 494 89
= 414 5
imp 496 89
all 497
imp 498 89
imp 495 499
imp 491 500
all 501
all 502
all 503
imp 495 491
imp 499 505
all 506
all 507
all 508
+ 17 169
+ 0 414
= 510 511
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 333
all 519
all 520
v n5
* 522 5
+ 148 523
* 522 1
+ 133 525
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
+ 133 523
+ 17 525
= 534 535
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
= 524 535
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 542 549
imp 533 550
all 551
all 552
all 553
all 554
* 148 5
+ 133 556
* 148 1
+ 17 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
+ 17 556
+ 133 558
= 567 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 566 575
all 576
all 577
all 578
= 558 133
imp 580 89
all 581
imp 582 89
imp 566 542
imp 583 584
all 585
all 586
all 587
all 588
imp 333 518
all 590
all 591
= 59 522
imp 593 89
all 594
imp 595 89
imp 596 322
imp 465 597
all 598
imp 599 89
imp 465 600
imp 601 89
imp 602 89
imp 305 603
imp 604 89
imp 305 597
all 606
imp 607 89
imp 465 608
imp 609 89
imp 610 89
imp 322 611
imp 612 89
imp 605 613
imp 533 614
all 615
all 616
all 617
all 618
imp 407 432
= 7 148
imp 621 89
all 622
imp 623 89
* 133 17
+ 625 1
= 626 148
imp 627 89
imp 624 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 413 633
imp 634 89
imp 620 635
imp 636 89
imp 397 637
all 638
all 639
all 640
all 641
imp 432 212
imp 437 400
imp 644 89
imp 643 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
all 651
imp 221 441
all 653
all 654
s 148
+ 656 1
s 522
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 133
= 664 522
* 656 1
+ 666 17
= 667 522
imp 668 225
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
+ 370 1
= 678 522
imp 679 89
all 680
imp 681 89
* 148 133
+ 683 17
= 684 522
imp 685 89
imp 682 686
imp 687 89
= 7 522
imp 689 89
all 690
imp 691 89
+ 556 1
= 693 522
imp 694 89
imp 692 695
imp 696 89
imp 697 290
imp 688 698
all 699
all 700
all 701
all 702
all 703
all 704
imp 426 397
imp 637 706
imp 413 707
all 708
all 709
all 710
all 711
imp 426 394
imp 637 713
all 714
all 715
all 716
all 717
+ 148 414
= 510 719
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 453 726
all 727
all 728
all 729
= 133 0
= 5 17
imp 731 732
= 358 148
imp 734 89
all 735
imp 736 89
= 190 148
imp 738 89
all 739
imp 740 89
+ 558 17
= 742 133
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
imp 737 749
imp 750 89
imp 733 751
imp 752 89
imp 596 475
all 754
imp 755 89
imp 305 756
imp 757 89
imp 758 89
imp 465 759
imp 760 89
imp 613 761
imp 753 762
all 763
all 764
all 765
all 766
= 25 133
imp 768 89
all 769
imp 770 89
imp 474 89
all 772
imp 773 89
imp 771 774
all 775
all 776
all 777
all 774
all 779
imp 333 499
imp 491 781
all 782
all 783
all 784
* 625 1
= 786 169
imp 787 89
all 788
imp 789 89
imp 333 790
all 791
all 792
all 793
imp 407 89
imp 790 333
imp 795 796
all 797
all 798
all 799
= 414 522
imp 801 89
all 802
imp 803 89
= 414 148
imp 805 89
all 806
imp 807 89
v n6
= 59 809
imp 810 89
all 811
imp 812 89
imp 596 465
imp 813 814
all 815
imp 816 89
imp 808 817
imp 818 89
imp 819 89
imp 804 820
imp 821 89
* 17 522
= 59 823
imp 824 89
all 825
imp 826 89
* 17 148
= 59 828
imp 829 89
all 830
imp 831 89
* 17 133
= 59 833
imp 834 89
all 835
imp 836 89
imp 832 837
imp 827 838
imp 822 839
all 840
all 841
all 842
all 843
all 844
all 335
all 846
imp 322 306
imp 305 848
all 849
= 55 17
imp 851 89
all 852
imp 853 89
= 59 51
imp 855 89
all 856
imp 857 89
imp 322 858
imp 305 859
all 860
imp 861 89
imp 97 862
imp 863 89
imp 864 89
imp 854 865
imp 866 89
imp 850 867
all 868
all 869
= 414 69
imp 871 89
all 872
imp 873 89
imp 491 874
all 875
all 876
all 877
imp 305 306
imp 322 879
all 880
= 59 625
imp 882 89
all 883
imp 884 89
imp 885 305
imp 305 885
imp 887 89
imp 886 888
imp 889 89
imp 881 890
all 891
all 892
all 893
imp 465 306
imp 322 895
all 896
imp 885 322
imp 322 885
imp 899 89
imp 898 900
imp 901 89
imp 897 902
all 903
all 904
all 905
= 809 278
v n13
s 908
= 190 909
imp 910 89
all 911
imp 912 89
* 189 133
s 914
= 7 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 5
= 148 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
* 51 5
s 929
= 297 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 51
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
v n8
= 190 944
imp 945 89
all 946
imp 947 89
v n20
* 5 949
s 950
+ 951 1
s 189
* 953 133
s 954
= 952 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 950
= 148 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 928 968
imp 948 969
all 970
all 971
s 809
* 973 5
s 974
= 657 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 148
= 17 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
imp 988 89
imp 972 989
imp 990 89
imp 991 89
imp 943 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 437 359
= 25 51
imp 1002 89
all 1003
imp 1004 89
imp 1005 212
imp 1006 89
imp 1001 1007
imp 1008 89
+ 51 0
* 1010 1010
+ 1011 51
+ 0 1012
* 1013 1013
+ 1014 0
+ 133 1015
* 1016 1016
+ 1017 133
+ 51 1018
* 1019 1019
+ 1020 51
+ 1 1021
* 1022 1022
+ 1023 1
= 17 1024
imp 1025 89
imp 1009 1026
imp 1027 89
imp 1028 89
imp 1000 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 928 1037
imp 913 1038
all 1039
all 1040
imp 1041 89
imp 907 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
+ 658 1
* 51 809
s 1052
= 1051 1053
imp 1054 89
all 1055
imp 1056 89
v n7
* 1 1053
+ 1059 522
= 1058 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1057 1065
imp 1066 89
v n11
= 678 1068
imp 1069 89
all 1070
imp 1071 89
v n9
* 370 1073
s 1074
= 190 1075
imp 1076 89
all 1077
imp 1078 89
v n10
* 1 1075
+ 1081 17
= 1080 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1079 1087
imp 1088 89
s 370
* 1090 1073
s 1091
= 7 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 5
= 1080 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
= 522 276
= 148 278
v n18
s 1108
= 190 1109
imp 1110 89
all 1111
imp 1112 89
s 1073
= 297 1114
imp 1115 89
all 1116
imp 1117 89
s 1080
= 59 1119
imp 1120 89
all 1121
imp 1122 89
= 1 1114
imp 307 1124
imp 1123 1125
all 1126
imp 1127 89
imp 1118 1128
imp 1129 89
* 1114 1
= 1131 1108
imp 1132 89
all 1133
imp 1134 89
= 1131 17
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1135 1140
imp 1141 89
imp 1142 89
imp 1130 1143
imp 1144 89
v n21
s 1146
v n12
* 1147 1148
v n14
= 1149 1150
+ 944 1058
* 1152 1152
+ 1153 944
+ 1073 1154
* 1155 1155
+ 1156 1073
+ 1080 1157
* 1158 1158
+ 1159 1080
+ 1068 1160
* 1161 1161
+ 1162 1068
+ 1148 1163
* 1164 1164
+ 1165 1148
s 1166
+ 1167 1
v n15
s 1169
* 1170 1108
s 1171
= 1168 1172
imp 1173 89
all 1174
imp 1175 89
v n19
* 1 1172
+ 1178 1166
= 1177 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1176 1184
imp 1185 89
+ 133 264
* 1187 1187
+ 1188 133
+ 148 1189
* 1190 1190
+ 1191 148
+ 522 1192
* 1193 1193
+ 1194 522
+ 809 1195
* 1196 1196
+ 1197 809
s 1198
+ 1199 1
* 909 1108
s 1201
= 1200 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 1198
= 1177 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
* 1068 148
* 1080 522
+ 1073 17
+ 944 133
+ 1058 1
+ 809 5
+ 1220 1221
* 1222 1222
+ 1223 1220
+ 1219 1224
* 1225 1225
+ 1226 1219
+ 1218 1227
* 1228 1228
+ 1229 1218
+ 1217 1230
* 1231 1231
+ 1232 1217
+ 1216 1233
* 1234 1234
+ 1235 1216
= 908 1236
imp 1237 89
imp 1215 1238
imp 1239 89
imp 1240 89
imp 1186 1241
imp 1242 89
imp 1243 89
imp 1151 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1145 1285
imp 1145 89
* 189 522
s 1288
= 7 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 5
= 809 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
+ 17 278
* 1303 1303
+ 1304 17
+ 133 1305
* 1306 1306
+ 1307 133
+ 148 1308
* 1309 1309
+ 1310 148
+ 522 1311
* 1312 1312
+ 1313 522
= 809 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1302 1334
imp 1335 89
imp 1287 1336
imp 1337 89
imp 1286 1338
imp 1339 89
imp 928 1340
imp 1113 1341
all 1342
all 1343
imp 1344 89
imp 1107 1345
imp 1346 89
imp 1347 89
imp 1106 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1105 1362
imp 1089 1363
imp 1072 1364
all 1365
all 1366
all 1367
s 944
* 1369 809
s 1370
= 657 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 148
= 1058 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
= 522 278
imp 928 1333
imp 913 1386
all 1387
all 1388
imp 1389 89
imp 1385 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1384 1399
imp 1400 89
imp 1401 89
imp 1368 1402
imp 1403 89
imp 1404 89
imp 1067 1405
imp 1406 89
imp 1407 89
imp 1050 1408
imp 1409 89
= 297 1080
imp 1411 89
all 1412
imp 1413 89
= 297 133
imp 1415 89
all 1416
imp 1417 89
imp 307 408
imp 465 1419
all 1420
imp 1421 89
imp 1418 1422
imp 1423 89
= 190 1058
imp 1425 89
all 1426
imp 1427 89
* 5 1169
s 1429
+ 1430 1
= 1431 955
imp 1432 89
all 1433
imp 1434 89
+ 960 1429
= 148 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 928 1443
imp 1428 1444
all 1445
all 1446
* 658 5
s 1448
= 678 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 133
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
imp 1462 89
imp 1447 1463
imp 1464 89
imp 1465 89
imp 943 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
+ 17 523
+ 51 525
= 1475 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1474 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
= 190 809
imp 1490 89
all 1491
imp 1492 89
v n16
* 5 1494
s 1495
+ 1496 1
= 1497 955
imp 1498 89
all 1499
imp 1500 89
+ 960 1495
= 148 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 928 1509
imp 1493 1510
all 1511
all 1512
s 663
= 678 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 133
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
imp 1513 1528
imp 1529 89
imp 1530 89
imp 943 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
* 809 5
+ 17 1540
* 809 1
+ 51 1542
= 1541 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1539 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 392 1557
imp 362 1558
all 1559
imp 499 89
s 1150
+ 1562 1
v n22
s 1564
= 1563 1565
imp 1566 89
all 1567
imp 1568 89
= 1563 1169
imp 1570 89
all 1571
imp 1572 89
= 358 908
imp 1574 89
all 1575
imp 1576 89
* 1169 908
s 1578
+ 1579 1
v n23
s 1581
= 1580 1582
imp 1583 89
all 1584
imp 1585 89
= 8 1169
imp 1587 89
all 1588
imp 1589 89
v n24
= 59 1591
imp 1592 89
all 1593
imp 1594 89
= 59 1150
imp 1596 89
all 1597
imp 1598 89
imp 1595 1599
imp 329 1600
imp 1590 1601
all 1602
* 1494 1
= 1604 1578
imp 1605 89
all 1606
imp 1607 89
* 1494 1169
* 1609 1
= 1610 1578
imp 1611 89
all 1612
imp 1613 89
imp 1608 1614
s 264
+ 1616 1
s 1494
* 1618 1564
s 1619
= 1617 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 264
= 1581 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
+ 1080 1073
* 1634 1634
+ 1635 1080
+ 1068 1636
* 1637 1637
+ 1638 1068
+ 1148 1639
* 1640 1640
+ 1641 1148
+ 908 1642
* 1643 1643
+ 1644 908
+ 1150 1645
* 1646 1646
+ 1647 1150
s 1648
+ 1649 1
* 1170 5
s 1651
= 1650 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 1648
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1633 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
+ 522 260
* 1675 1675
+ 1676 522
+ 809 1677
* 1678 1678
+ 1679 809
+ 1058 1680
* 1681 1681
+ 1682 1058
+ 944 1683
* 1684 1684
+ 1685 944
s 1686
+ 1687 1
v n17
* 1689 1169
s 1690
* 1691 5
s 1692
= 1688 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 1686
= 17 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 1706 89
imp 1633 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
+ 949 1
= 1716 51
imp 1717 89
all 1718
imp 1719 89
imp 1720 407
= 944 0
imp 1722 407
v n25
* 5 1724
s 1725
+ 1726 1
= 1727 955
imp 1728 89
all 1729
imp 1730 89
+ 960 1725
= 148 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 928 1739
imp 948 1740
all 1741
all 1742
= 678 975
imp 1744 89
all 1745
imp 1746 89
+ 980 133
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1755 89
imp 1743 1756
imp 1757 89
imp 1758 89
imp 943 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
= 64 1073
imp 1768 89
imp 1767 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
= 297 949
imp 1775 89
all 1776
imp 1777 89
imp 1722 89
* 949 1
= 1780 5
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1778 1786
imp 1787 89
imp 1774 1788
imp 1789 89
imp 1790 89
imp 1723 1791
imp 1792 89
imp 1793 89
imp 1721 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1720 432
= 1150 0
imp 1801 432
imp 1428 1740
all 1803
all 1804
imp 1805 1463
imp 1806 89
imp 1807 89
imp 943 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
= 64 1169
imp 1817 89
imp 1816 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1801 89
imp 1824 1785
imp 1778 1825
imp 1826 89
imp 1823 1827
imp 1828 89
imp 1829 89
imp 1802 1830
imp 1831 89
imp 1832 89
imp 1800 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 125
imp 1799 1839
all 1840
all 1841
= 1058 0
imp 1843 407
= 64 944
imp 1845 89
imp 1767 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1843 89
imp 1852 1785
imp 1778 1853
imp 1854 89
imp 1851 1855
imp 1856 89
imp 1857 89
imp 1844 1858
imp 1859 89
imp 1860 89
imp 1721 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 908 0
imp 1867 432
= 64 1150
imp 1869 89
imp 1816 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1867 89
imp 1876 1785
imp 1778 1877
imp 1878 89
imp 1875 1879
imp 1880 89
imp 1881 89
imp 1868 1882
imp 1883 89
imp 1884 89
imp 1800 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 125
imp 1866 1891
all 1892
all 1893
imp 1894 89
imp 1842 1895
imp 1896 89
imp 1715 1897
imp 1674 1898
imp 1615 1899
imp 1603 1900
imp 1586 1901
imp 1577 1902
imp 1573 1903
imp 1569 1904
all 1905
all 1906
all 1907
all 1908
all 1909
all 1910
all 1911
all 1912
all 1913
all 1914
all 1915
all 1916
all 1917
all 1918
imp 1561 1919
imp 329 1920
imp 1560 1921
imp 1489 1922
imp 437 1923
imp 1424 1924
imp 1414 1925
imp 1410 1926
all 1927
all 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
imp 1937 1927
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1946
all 1947
= 5 70
imp 1949 362
imp 437 1950
all 1951
all 1952
all 1953
= 8 656
imp 1955 89
all 1956
imp 1957 89
imp 596 305
imp 329 1959
imp 1958 1960
all 1961
= 297 370
imp 1963 89
all 1964
imp 1965 89
= 59 656
imp 1967 89
all 1968
imp 1969 89
= 1 370
imp 307 1971
imp 1970 1972
all 1973
imp 1974 89
imp 1966 1975
imp 1976 89
* 189 1
= 5 1978
= 8 148
imp 1980 89
all 1981
imp 1982 89
imp 329 597
imp 1983 1984
all 1985
imp 1979 1986
imp 1977 1987
imp 1962 1988
all 1989
all 1990
all 1991
all 1992
= 133 278
= 190 1119
imp 1995 89
all 1996
imp 1997 89
* 5 1689
s 1999
+ 2000 1
= 2001 955
imp 2002 89
all 2003
imp 2004 89
+ 960 1999
= 148 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2005 2011
imp 2012 89
imp 928 2013
imp 948 2014
all 2015
all 2016
imp 2017 989
imp 2018 89
imp 2019 89
imp 943 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 1029
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 928 2036
imp 1998 2037
all 2038
all 2039
imp 2040 89
imp 1994 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
* 51 133
s 2050
= 190 2051
imp 2052 89
all 2053
imp 2054 89
* 1 2051
+ 2056 17
= 148 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
= 678 944
imp 2065 89
all 2066
imp 2067 89
* 370 809
s 2069
= 190 2070
imp 2071 89
all 2072
imp 2073 89
* 1 2070
+ 2075 17
= 1058 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
* 1090 809
s 2084
= 7 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 5
= 1058 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
= 190 1170
imp 2099 89
all 2100
imp 2101 89
= 1131 1169
imp 2103 89
all 2104
imp 2105 89
imp 2106 1140
imp 2107 89
imp 2108 89
imp 1130 2109
imp 2110 89
imp 2111 1285
imp 2111 89
imp 2113 1336
imp 2114 89
imp 2112 2115
imp 2116 89
imp 928 2117
imp 2102 2118
all 2119
all 2120
imp 2121 89
imp 1107 2122
imp 2123 89
imp 2124 89
imp 1106 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2098 2139
imp 2083 2140
imp 2068 2141
all 2142
all 2143
all 2144
* 658 133
s 2146
= 7 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 5
= 148 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
= 17 278
imp 1998 1386
all 2162
all 2163
imp 2164 89
imp 2161 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2160 2174
imp 2175 89
imp 2176 89
imp 2145 2177
imp 2178 89
imp 2179 89
imp 2064 2180
imp 2181 89
imp 2182 89
imp 2049 2183
imp 2184 89
= 297 1058
imp 2186 89
all 2187
imp 2188 89
+ 1369 1
= 2190 909
imp 2191 89
all 2192
imp 2193 89
= 358 1058
imp 2195 89
all 2196
imp 2197 89
s 1058
+ 2199 1
= 2200 1562
imp 2201 89
all 2202
imp 2203 89
* 1119 908
s 2205
= 1617 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 264
= 1150 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
* 1114 5
s 2220
= 1688 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 1686
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 89
imp 2219 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
= 358 809
imp 2244 89
all 2245
imp 2246 89
= 358 522
imp 2248 89
all 2249
imp 2250 89
= 190 1148
imp 2252 89
all 2253
imp 2254 89
* 5 1581
s 2256
+ 2257 1
= 2258 955
imp 2259 89
all 2260
imp 2261 89
+ 960 2256
= 148 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 928 2270
imp 2255 2271
all 2272
all 2273
+ 973 1
* 1119 5
s 2276
= 2275 2277
imp 2278 89
all 2279
imp 2280 89
* 1 2277
+ 2282 809
= 17 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2290 89
imp 2274 2291
imp 2292 89
imp 2293 89
imp 943 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 190 1068
imp 2303 89
all 2304
imp 2305 89
imp 2306 2271
all 2307
all 2308
= 1051 2221
imp 2310 89
all 2311
imp 2312 89
+ 2226 522
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 89
imp 2309 2322
imp 2323 89
imp 2324 89
imp 943 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 190 1080
imp 2334 89
all 2335
imp 2336 89
* 5 296
s 2338
+ 2339 1
= 2340 955
imp 2341 89
all 2342
imp 2343 89
+ 960 2338
= 148 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 928 2352
imp 2337 2353
all 2354
all 2355
* 1369 5
s 2357
= 657 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 148
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 89
imp 2356 2372
imp 2373 89
imp 2374 89
imp 943 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
= 190 1073
imp 2384 89
all 2385
imp 2386 89
imp 2387 2353
all 2388
all 2389
* 2199 5
s 2391
= 678 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 133
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2390 2406
imp 2407 89
imp 2408 89
imp 943 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
+ 1080 1
= 2418 148
imp 2419 89
all 2420
imp 2421 89
* 1080 17
= 149 2423
imp 2424 89
all 2425
imp 2426 89
+ 1073 1
= 2428 133
imp 2429 89
all 2430
imp 2431 89
* 1073 5
= 134 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 89
imp 2427 2441
imp 2442 89
imp 2443 89
imp 2422 2444
imp 2445 89
imp 2417 2446
imp 2383 2447
imp 2333 2448
imp 2302 2449
all 2450
all 2451
all 2452
all 2453
imp 2454 89
imp 2251 2455
imp 2456 89
imp 2457 89
imp 2247 2458
imp 2459 89
imp 2243 2460
imp 2204 2461
imp 2198 2462
imp 2194 2463
all 2464
all 2465
all 2466
all 2467
all 2468
all 2469
all 2470
all 2471
imp 2189 2472
imp 2185 2473
all 2474
all 2475
all 2476
all 2477
all 2478
all 2479
all 2480
imp 2481 2474
all 2482
all 2483
all 2484
all 2485
all 2486
all 2487
all 2488
imp 1949 225
imp 413 2490
all 2491
all 2492
all 2493
= 297 522
imp 2495 89
all 2496
imp 2497 89
= 1 522
imp 307 2499
imp 813 2500
all 2501
imp 2502 89
imp 2498 2503
imp 2504 89
+ 944 1
= 2506 51
imp 2507 89
all 2508
imp 2509 89
imp 2510 407
= 809 0
imp 2512 407
* 5 908
s 2514
+ 2515 1
= 2516 955
imp 2517 89
all 2518
imp 2519 89
+ 960 2514
= 148 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2520 2526
imp 2527 89
imp 928 2528
imp 948 2529
all 2530
all 2531
imp 2532 1756
imp 2533 89
imp 2534 89
imp 943 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
= 64 1058
imp 2544 89
imp 2543 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
= 297 944
imp 2551 89
all 2552
imp 2553 89
imp 2512 89
* 944 1
= 2556 5
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2554 2562
imp 2563 89
imp 2550 2564
imp 2565 89
imp 2566 89
imp 2513 2567
imp 2568 89
imp 2569 89
imp 2511 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2510 432
= 148 0
imp 2577 432
imp 1428 2529
all 2579
all 2580
imp 2581 1463
imp 2582 89
imp 2583 89
imp 943 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
= 64 522
imp 2593 89
imp 2592 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2577 89
imp 2600 2561
imp 2554 2601
imp 2602 89
imp 2599 2603
imp 2604 89
imp 2605 89
imp 2578 2606
imp 2607 89
imp 2608 89
imp 2576 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 125
imp 2575 2615
all 2616
all 2617
= 522 0
imp 2619 407
= 64 809
imp 2621 89
imp 2543 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2619 89
imp 2628 2561
imp 2554 2629
imp 2630 89
imp 2627 2631
imp 2632 89
imp 2633 89
imp 2620 2634
imp 2635 89
imp 2636 89
imp 2511 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 731 432
= 64 148
imp 2644 89
imp 2592 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 731 89
imp 2651 2561
imp 2554 2652
imp 2653 89
imp 2650 2654
imp 2655 89
imp 2656 89
imp 2643 2657
imp 2658 89
imp 2659 89
imp 2576 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 125
imp 2642 2666
all 2667
all 2668
* 809 522
= 2670 0
imp 2671 407
* 1058 809
= 64 2673
imp 2674 89
imp 2543 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2671 89
imp 2681 2561
imp 2554 2682
imp 2683 89
imp 2680 2684
imp 2685 89
imp 2686 89
imp 2672 2687
imp 2688 89
imp 2689 89
imp 2511 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 683 0
imp 2696 432
* 522 148
= 64 2698
imp 2699 89
imp 2592 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2696 89
imp 2706 2561
imp 2554 2707
imp 2708 89
imp 2705 2709
imp 2710 89
imp 2711 89
imp 2697 2712
imp 2713 89
imp 2714 89
imp 2576 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 125
imp 2695 2721
all 2722
all 2723
imp 2669 2724
imp 2618 2725
imp 362 2726
imp 437 2727
imp 413 2728
imp 737 2729
imp 2505 2730
all 2731
all 2732
all 2733
all 2734
all 2735
imp 2736 2731
all 2737
all 2738
all 2739
all 2740
all 2741
+ 809 1
= 2743 51
imp 2744 89
all 2745
imp 2746 89
imp 2747 407
imp 2577 407
* 5 1068
s 2750
+ 2751 1
= 2752 955
imp 2753 89
all 2754
imp 2755 89
+ 960 2750
= 148 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 928 2764
imp 948 2765
all 2766
all 2767
imp 2768 1756
imp 2769 89
imp 2770 89
imp 943 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 2594
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 297 809
imp 2785 89
all 2786
imp 2787 89
= 1542 5
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2600 2793
imp 2788 2794
imp 2795 89
imp 2784 2796
imp 2797 89
imp 2798 89
imp 2749 2799
imp 2800 89
imp 2801 89
imp 2748 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2747 432
imp 1428 2765
all 2809
all 2810
imp 2811 1463
imp 2812 89
imp 2813 89
imp 943 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 2645
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2651 2793
imp 2788 2828
imp 2829 89
imp 2827 2830
imp 2831 89
imp 2832 89
imp 2643 2833
imp 2834 89
imp 2835 89
imp 2808 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 125
imp 2807 2842
all 2843
all 2844
imp 731 407
imp 2779 2645
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 2830
imp 2852 89
imp 2853 89
imp 2846 2854
imp 2855 89
imp 2856 89
imp 2748 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2822 2594
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 2796
imp 2868 89
imp 2869 89
imp 2578 2870
imp 2871 89
imp 2872 89
imp 2808 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 125
imp 2862 2879
all 2880
all 2881
imp 2845 2882
all 2883
all 2884
all 2885
= 1150 278
= 190 1147
imp 2888 89
all 2889
imp 2890 89
v n28
* 5 2892
s 2893
+ 2894 1
= 2895 955
imp 2896 89
all 2897
imp 2898 89
+ 960 2893
= 148 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 928 2907
imp 948 2908
all 2909
all 2910
imp 2911 989
imp 2912 89
imp 2913 89
imp 943 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 1029
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 928 2930
imp 2891 2931
all 2932
all 2933
imp 2934 89
imp 2887 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
+ 909 1
* 51 1150
s 2945
= 2944 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 908
= 1169 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
= 678 1177
imp 2960 89
all 2961
imp 2962 89
* 370 1689
s 2964
= 190 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 17
= 1108 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
* 1090 1689
s 2979
= 7 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 5
= 1108 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
v n26
s 2994
= 190 2995
imp 2996 89
all 2997
imp 2998 89
= 1131 2994
imp 3000 89
all 3001
imp 3002 89
imp 3003 1140
imp 3004 89
imp 3005 89
imp 1130 3006
imp 3007 89
imp 3008 1285
imp 3008 89
imp 3010 1336
imp 3011 89
imp 3009 3012
imp 3013 89
imp 928 3014
imp 2999 3015
all 3016
all 3017
imp 3018 89
imp 1107 3019
imp 3020 89
imp 3021 89
imp 1106 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 2993 3036
imp 2978 3037
imp 2963 3038
all 3039
all 3040
all 3041
s 1148
+ 3043 1
* 1618 1150
s 3045
= 3044 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 1148
= 1169 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
= 908 278
imp 2891 1386
all 3061
all 3062
imp 3063 89
imp 3060 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3059 3073
imp 3074 89
imp 3075 89
imp 3042 3076
imp 3077 89
imp 3078 89
imp 2959 3079
imp 3080 89
imp 3081 89
imp 2943 3082
imp 3083 89
= 297 1108
imp 3085 89
all 3086
imp 3087 89
= 297 1068
imp 3089 89
all 3090
imp 3091 89
= 59 1148
imp 3093 89
all 3094
imp 3095 89
= 1 1068
imp 307 3097
imp 3096 3098
all 3099
imp 3100 89
imp 3092 3101
imp 3102 89
= 358 1080
imp 3104 89
all 3105
imp 3106 89
= 190 1169
imp 3108 89
all 3109
imp 3110 89
imp 3111 2271
all 3112
all 3113
* 909 5
s 3115
= 678 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 133
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 89
imp 3114 3130
imp 3131 89
imp 3132 89
imp 943 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
* 908 5
+ 17 3142
* 908 1
+ 51 3144
= 3143 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3141 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
= 7 1068
imp 3159 89
all 3160
imp 3161 89
* 5 1591
s 3163
+ 3164 1
= 3165 955
imp 3166 89
all 3167
imp 3168 89
+ 960 3163
= 148 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 928 3177
imp 1493 3178
all 3179
all 3180
imp 3181 1528
imp 3182 89
imp 3183 89
imp 943 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
* 1150 5
+ 17 3193
* 1150 1
+ 51 3195
= 3194 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3192 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3162 3210
imp 362 3211
all 3212
= 297 1073
imp 3214 89
all 3215
imp 3216 89
= 59 1080
imp 3218 89
all 3219
imp 3220 89
= 1 1073
imp 307 3222
imp 3221 3223
all 3224
imp 3225 89
imp 3217 3226
imp 3227 89
* 1073 1
= 3229 1689
imp 3230 89
all 3231
imp 3232 89
* 1068 1
= 3234 1073
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
s 1369
+ 3240 1
= 3241 1618
imp 3242 89
all 3243
imp 3244 89
= 2428 1369
imp 3246 89
all 3247
imp 3248 89
s 1689
= 2200 3250
imp 3251 89
all 3252
imp 3253 89
= 8 1114
imp 3255 89
all 3256
imp 3257 89
= 59 1108
imp 3259 89
all 3260
imp 3261 89
= 59 944
imp 3263 89
all 3264
imp 3265 89
imp 3262 3266
imp 329 3267
imp 3258 3268
all 3269
= 3229 1058
imp 3271 89
all 3272
imp 3273 89
* 1080 1
= 3275 1058
imp 3276 89
all 3277
imp 3278 89
* 1080 1073
* 3280 1
= 3281 1058
imp 3282 89
all 3283
imp 3284 89
imp 3279 3285
s 1119
* 3287 1494
s 3288
= 1617 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 264
= 1689 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3302 2235
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 297 1369
imp 3311 89
all 3312
imp 3313 89
= 59 1114
imp 3315 89
all 3316
imp 3317 89
= 1 1369
imp 307 3319
imp 3318 3320
all 3321
imp 3322 89
imp 3314 3323
imp 3324 89
* 1369 1
= 3326 1689
imp 3327 89
all 3328
imp 3329 89
= 3326 1058
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3330 3335
imp 3336 89
imp 3337 89
imp 3325 3338
imp 3339 89
s 949
* 3341 1148
= 3342 1177
v n29
* 1582 3344
s 3345
= 1617 3346
imp 3347 89
all 3348
imp 3349 89
v n30
* 1 3346
+ 3352 264
= 3351 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3350 3358
imp 3359 89
* 1565 5
s 3361
= 1650 3362
imp 3363 89
all 3364
imp 3365 89
* 1 3362
+ 3367 1648
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3366 3373
imp 3374 89
imp 3375 89
imp 3360 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 1688 1652
imp 3385 89
all 3386
imp 3387 89
+ 1657 1686
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
imp 3360 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
+ 1150 908
* 3406 3406
+ 3407 1150
+ 1169 3408
* 3409 3409
+ 3410 1169
+ 1494 3411
* 3412 3412
+ 3413 1494
+ 1689 3414
* 3415 3415
+ 3416 1689
+ 1108 3417
* 3418 3418
+ 3419 1108
= 3420 1236
imp 3421 89
imp 3405 3422
imp 3423 89
imp 3424 89
imp 3384 3425
imp 3426 89
imp 3427 89
imp 3343 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3340 3469
imp 3340 89
* 1119 1494
s 3472
= 1617 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 264
= 1689 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
imp 3486 2235
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
+ 1058 809
* 3495 3495
+ 3496 1058
+ 944 3497
* 3498 3498
+ 3499 944
+ 1073 3500
* 3501 3501
+ 3502 1073
+ 1080 3503
* 3504 3504
+ 3505 1080
+ 1068 3506
* 3507 3507
+ 3508 1068
= 3509 1314
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3494 3529
imp 3530 89
imp 3471 3531
imp 3532 89
imp 3470 3533
imp 3534 89
= 2199 944
+ 1150 1
= 3537 51
imp 3538 89
all 3539
imp 3540 89
imp 3541 407
* 5 1177
s 3543
+ 3544 1
= 3545 955
imp 3546 89
all 3547
imp 3548 89
+ 960 3543
= 148 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3549 3555
imp 3556 89
imp 928 3557
imp 948 3558
all 3559
all 3560
imp 3561 1756
imp 3562 89
imp 3563 89
imp 943 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 1769
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 297 1150
imp 3578 89
all 3579
imp 3580 89
= 3195 5
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 1779 3586
imp 3581 3587
imp 3588 89
imp 3577 3589
imp 3590 89
imp 3591 89
imp 1723 3592
imp 3593 89
imp 3594 89
imp 3542 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3541 432
imp 1843 432
imp 1428 3558
all 3603
all 3604
imp 3605 1463
imp 3606 89
imp 3607 89
imp 943 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 1846
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 1852 3586
imp 3581 3622
imp 3623 89
imp 3621 3624
imp 3625 89
imp 3626 89
imp 3602 3627
imp 3628 89
imp 3629 89
imp 3601 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 125
imp 3600 3636
all 3637
all 3638
imp 3536 3639
imp 3535 3640
imp 3310 3641
imp 3286 3642
imp 3274 3643
imp 3270 3644
imp 3254 3645
imp 2198 3646
imp 3249 3647
imp 3245 3648
imp 3239 3649
imp 3233 3650
imp 3228 3651
imp 3213 3652
imp 3158 3653
imp 3107 3654
imp 3103 3655
imp 3088 3656
imp 3084 3657
imp 2736 3658
imp 2481 3659
imp 1937 3660
all 3661
all 3662
all 3663
all 3664
all 3665
all 3666
all 3667
all 3668
all 3669
all 3670
all 3671
all 3672
all 3673
all 3674
all 3675
all 3676
all 3677
all 3678
= 1169 278
= 190 1565
imp 3681 89
all 3682
imp 3683 89
* 5 3344
s 3685
+ 3686 1
= 3687 955
imp 3688 89
all 3689
imp 3690 89
+ 960 3685
= 148 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 928 3699
imp 948 3700
all 3701
all 3702
imp 3703 989
imp 3704 89
imp 3705 89
imp 943 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 1029
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 928 3722
imp 3684 3723
all 3724
all 3725
imp 3726 89
imp 3680 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
* 51 1169
s 3736
= 1563 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 1150
= 1494 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
= 678 949
imp 3751 89
all 3752
imp 3753 89
* 370 1108
s 3755
= 190 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 17
= 1177 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
* 1090 1108
s 3770
= 7 3771
imp 3772 89
all 3773
imp 3774 89
* 1 3771
+ 3776 5
= 1177 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3775 3782
imp 3783 89
v n27
s 3785
= 190 3786
imp 3787 89
all 3788
imp 3789 89
= 1131 3785
imp 3791 89
all 3792
imp 3793 89
imp 3794 1140
imp 3795 89
imp 3796 89
imp 1130 3797
imp 3798 89
imp 3799 1285
imp 3799 89
imp 3801 1336
imp 3802 89
imp 3800 3803
imp 3804 89
imp 928 3805
imp 3790 3806
all 3807
all 3808
imp 3809 89
imp 1107 3810
imp 3811 89
imp 3812 89
imp 1106 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3784 3827
imp 3769 3828
imp 3754 3829
all 3830
all 3831
all 3832
* 3250 1169
s 3834
= 2944 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 908
= 1494 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3684 1386
all 3849
all 3850
imp 3851 89
imp 2887 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3848 3861
imp 3862 89
imp 3863 89
imp 3833 3864
imp 3865 89
imp 3866 89
imp 3750 3867
imp 3868 89
imp 3869 89
imp 3735 3870
imp 3871 89
= 297 1177
imp 3873 89
all 3874
imp 3875 89
= 297 1148
imp 3877 89
all 3878
imp 3879 89
= 59 908
imp 3881 89
all 3882
imp 3883 89
= 1 1148
imp 307 3885
imp 3884 3886
all 3887
imp 3888 89
imp 3880 3889
imp 3890 89
= 358 1068
imp 3892 89
all 3893
imp 3894 89
= 190 1494
imp 3896 89
all 3897
imp 3898 89
imp 3899 3178
all 3900
all 3901
* 1562 5
s 3903
= 678 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 133
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 89
imp 3902 3918
imp 3919 89
imp 3920 89
imp 943 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 3204
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
= 7 1148
imp 3935 89
all 3936
imp 3937 89
imp 1493 1740
all 3939
all 3940
imp 3941 1528
imp 3942 89
imp 3943 89
imp 943 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
* 1169 5
+ 17 3953
* 1169 1
+ 51 3955
= 3954 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3952 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3938 3970
imp 362 3971
all 3972
= 59 1068
imp 3974 89
all 3975
imp 3976 89
= 1 1080
imp 307 3978
imp 3977 3979
all 3980
imp 3981 89
imp 1414 3982
imp 3983 89
= 3275 1108
imp 3985 89
all 3986
imp 3987 89
* 1148 1
= 3989 1080
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
s 1114
+ 3995 1
= 3996 3250
imp 3997 89
all 3998
imp 3999 89
= 2418 1114
imp 4001 89
all 4002
imp 4003 89
= 358 944
imp 4005 89
all 4006
imp 4007 89
= 2190 1109
imp 4009 89
all 4010
imp 4011 89
= 8 1119
imp 4013 89
all 4014
imp 4015 89
= 59 1177
imp 4017 89
all 4018
imp 4019 89
= 59 1073
imp 4021 89
all 4022
imp 4023 89
imp 4020 4024
imp 329 4025
imp 4016 4026
all 4027
= 3275 944
imp 4029 89
all 4030
imp 4031 89
= 3234 944
imp 4033 89
all 4034
imp 4035 89
* 1068 1080
* 4037 1
= 4038 944
imp 4039 89
all 4040
imp 4041 89
imp 4036 4042
s 1068
s 4044
* 4045 1689
s 4046
= 1617 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 264
= 1108 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
+ 522 133
* 4061 4061
+ 4062 522
+ 809 4063
* 4064 4064
+ 4065 809
+ 1058 4066
* 4067 4067
+ 4068 1058
+ 944 4069
* 4070 4070
+ 4071 944
+ 1073 4072
* 4073 4073
+ 4074 1073
s 4075
+ 4076 1
= 4077 2277
imp 4078 89
all 4079
imp 4080 89
+ 2282 4075
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 89
imp 4060 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 1131 944
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 1135 4103
imp 4104 89
imp 4105 89
imp 1130 4106
imp 4107 89
= 1149 949
s 1591
* 4110 3351
s 4111
= 1617 4112
imp 4113 89
all 4114
imp 4115 89
v n31
* 1 4112
+ 4118 264
= 4117 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4116 4124
imp 4125 89
* 1582 5
s 4127
= 1650 4128
imp 4129 89
all 4130
imp 4131 89
* 1 4128
+ 4133 1648
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4132 4139
imp 4140 89
imp 4141 89
imp 4126 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4126 3397
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
+ 1169 908
* 4159 4159
+ 4160 1169
+ 1494 4161
* 4162 4162
+ 4163 1494
+ 1689 4164
* 4165 4165
+ 4166 1689
+ 1108 4167
* 4168 4168
+ 4169 1108
+ 1177 4170
* 4171 4171
+ 4172 1177
= 4173 1236
imp 4174 89
imp 4158 4175
imp 4176 89
imp 4177 89
imp 4150 4178
imp 4179 89
imp 4180 89
imp 4109 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4108 4222
imp 4108 89
* 4044 1689
s 4225
= 1617 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 264
= 1108 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 4090
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
+ 944 809
* 4248 4248
+ 4249 944
+ 1073 4250
* 4251 4251
+ 4252 1073
+ 1080 4253
* 4254 4254
+ 4255 1080
+ 1068 4256
* 4257 4257
+ 4258 1068
+ 1148 4259
* 4260 4260
+ 4261 1148
= 4262 1314
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4247 4282
imp 4283 89
imp 4224 4284
imp 4285 89
imp 4223 4286
imp 4287 89
= 1369 1073
+ 1169 1
= 4290 51
imp 4291 89
all 4292
imp 4293 89
imp 4294 407
= 1073 0
imp 4296 407
imp 972 1756
imp 4298 89
imp 4299 89
imp 943 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
= 64 1080
imp 4309 89
imp 4308 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
= 297 1169
imp 4316 89
all 4317
imp 4318 89
imp 4296 89
= 3955 5
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4320 4325
imp 4319 4326
imp 4327 89
imp 4315 4328
imp 4329 89
imp 4330 89
imp 4297 4331
imp 4332 89
imp 4333 89
imp 4295 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4294 432
imp 1722 432
imp 1428 969
all 4342
all 4343
imp 4344 1463
imp 4345 89
imp 4346 89
imp 943 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 1769
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 1779 4325
imp 4319 4361
imp 4362 89
imp 4360 4363
imp 4364 89
imp 4365 89
imp 4341 4366
imp 4367 89
imp 4368 89
imp 4340 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 125
imp 4339 4375
all 4376
all 4377
imp 4289 4378
imp 4288 4379
imp 4098 4380
imp 4043 4381
imp 4032 4382
imp 4028 4383
imp 4012 4384
imp 4008 4385
imp 4004 4386
imp 4000 4387
imp 3994 4388
imp 3988 4389
imp 3984 4390
imp 3973 4391
imp 3934 4392
imp 3895 4393
imp 3891 4394
imp 3876 4395
imp 3872 4396
imp 2736 4397
imp 2481 4398
imp 1937 4399
= 1494 278
= 190 1582
imp 4402 89
all 4403
imp 4404 89
* 5 3351
s 4406
+ 4407 1
= 4408 955
imp 4409 89
all 4410
imp 4411 89
+ 960 4406
= 148 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 928 4420
imp 948 4421
all 4422
all 4423
imp 4424 989
imp 4425 89
imp 4426 89
imp 943 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 1029
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 928 4443
imp 4405 4444
all 4445
all 4446
imp 4447 89
imp 4401 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
+ 1170 1
* 51 1494
s 4458
= 4457 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 1169
= 1689 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
= 678 1146
imp 4473 89
all 4474
imp 4475 89
* 370 1177
s 4477
= 190 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 17
= 949 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
* 1090 1177
s 4492
= 7 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 5
= 949 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
s 2892
= 190 4507
imp 4508 89
all 4509
imp 4510 89
= 1131 2892
imp 4512 89
all 4513
imp 4514 89
imp 4515 1140
imp 4516 89
imp 4517 89
imp 1130 4518
imp 4519 89
imp 4520 1285
imp 4520 89
imp 4522 1336
imp 4523 89
imp 4521 4524
imp 4525 89
imp 928 4526
imp 4511 4527
all 4528
all 4529
imp 4530 89
imp 1107 4531
imp 4532 89
imp 4533 89
imp 1106 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4506 4548
imp 4491 4549
imp 4476 4550
all 4551
all 4552
all 4553
* 1109 1494
s 4555
= 1563 4556
imp 4557 89
all 4558
imp 4559 89
* 1 4556
+ 4561 1150
= 1689 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4560 4567
imp 4568 89
imp 4405 1386
all 4570
all 4571
imp 4572 89
imp 3680 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4569 4582
imp 4583 89
imp 4584 89
imp 4554 4585
imp 4586 89
imp 4587 89
imp 4472 4588
imp 4589 89
imp 4590 89
imp 4456 4591
imp 4592 89
= 297 908
imp 4594 89
all 4595
imp 4596 89
= 1 908
imp 307 4598
imp 1599 4599
all 4600
imp 4601 89
imp 4597 4602
imp 4603 89
= 358 1148
imp 4605 89
all 4606
imp 4607 89
= 190 1689
imp 4609 89
all 4610
imp 4611 89
imp 4612 1740
all 4613
all 4614
= 678 1652
imp 4616 89
all 4617
imp 4618 89
+ 1657 133
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
imp 4615 4628
imp 4629 89
imp 4630 89
imp 943 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 3964
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
= 7 908
imp 4645 89
all 4646
imp 4647 89
* 5 2994
s 4649
+ 4650 1
= 4651 955
imp 4652 89
all 4653
imp 4654 89
+ 960 4649
= 148 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 928 4663
imp 1493 4664
all 4665
all 4666
imp 4667 1528
imp 4668 89
imp 4669 89
imp 943 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
* 1494 5
+ 17 4679
+ 51 1604
= 4680 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4678 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4648 4695
imp 362 4696
all 4697
= 3234 1177
imp 4699 89
all 4700
imp 4701 89
= 3144 1068
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
+ 3287 1
= 4708 1109
imp 4709 89
all 4710
imp 4711 89
+ 1068 1
= 4713 1119
imp 4714 89
all 4715
imp 4716 89
= 358 1073
imp 4718 89
all 4719
imp 4720 89
+ 1114 1
s 1177
= 4722 4723
imp 4724 89
all 4725
imp 4726 89
= 8 4044
imp 4728 89
all 4729
imp 4730 89
= 59 949
imp 4732 89
all 4733
imp 4734 89
imp 4735 3221
imp 329 4736
imp 4731 4737
all 4738
= 3989 1073
imp 4740 89
all 4741
imp 4742 89
* 1148 1068
* 4744 1
= 4745 1073
imp 4746 89
all 4747
imp 4748 89
imp 4743 4749
s 3043
* 4751 1108
s 4752
= 1617 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 264
= 1177 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
+ 1058 260
* 4767 4767
+ 4768 1058
+ 944 4769
* 4770 4770
+ 4771 944
+ 1073 4772
* 4773 4773
+ 4774 1073
+ 1080 4775
* 4776 4776
+ 4777 1080
s 4778
+ 4779 1
* 4044 5
s 4781
= 4780 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 4778
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
imp 4795 89
imp 4766 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
= 297 1119
imp 4805 89
all 4806
imp 4807 89
= 59 4044
imp 4809 89
all 4810
imp 4811 89
= 1 1119
imp 307 4813
imp 4812 4814
all 4815
imp 4816 89
imp 4808 4817
imp 4818 89
* 1119 1
= 4820 1177
imp 4821 89
all 4822
imp 4823 89
= 4820 1073
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4824 4829
imp 4830 89
imp 4831 89
imp 4819 4832
imp 4833 89
* 1565 1148
= 4835 1146
s 1724
* 4837 4117
s 4838
= 1617 4839
imp 4840 89
all 4841
imp 4842 89
v n32
* 1 4839
+ 4845 264
= 4844 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4843 4851
imp 4852 89
* 4110 5
s 4854
= 1650 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 1648
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
imp 4868 89
imp 4853 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4853 3397
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
+ 1689 3408
* 4886 4886
+ 4887 1689
+ 1108 4888
* 4889 4889
+ 4890 1108
+ 1177 4891
* 4892 4892
+ 4893 1177
+ 949 4894
* 4895 4895
+ 4896 949
= 4897 1236
imp 4898 89
imp 4885 4899
imp 4900 89
imp 4901 89
imp 4877 4902
imp 4903 89
imp 4904 89
imp 4836 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4834 4946
imp 4834 89
* 3043 1108
s 4949
= 1617 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 264
= 1177 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
imp 4963 4796
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
+ 1080 3497
* 4972 4972
+ 4973 1080
+ 1068 4974
* 4975 4975
+ 4976 1068
+ 1148 4977
* 4978 4978
+ 4979 1148
+ 908 4980
* 4981 4981
+ 4982 908
= 4983 1314
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4971 5003
imp 5004 89
imp 4948 5005
imp 5006 89
imp 4947 5007
imp 5008 89
= 1114 1080
+ 1494 1
= 5011 51
imp 5012 89
all 5013
imp 5014 89
imp 5015 407
= 1080 0
imp 5017 407
* 5 1146
s 5019
+ 5020 1
= 5021 955
imp 5022 89
all 5023
imp 5024 89
+ 960 5019
= 148 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
imp 928 5033
imp 948 5034
all 5035
all 5036
imp 5037 1756
imp 5038 89
imp 5039 89
imp 943 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
= 64 1068
imp 5049 89
imp 5048 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
= 297 1494
imp 5056 89
all 5057
imp 5058 89
imp 5017 89
= 1604 5
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5060 5065
imp 5059 5066
imp 5067 89
imp 5055 5068
imp 5069 89
imp 5070 89
imp 5018 5071
imp 5072 89
imp 5073 89
imp 5016 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5015 432
imp 4296 432
imp 1428 5034
all 5082
all 5083
imp 5084 1463
imp 5085 89
imp 5086 89
imp 943 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 4310
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 4320 5065
imp 5059 5101
imp 5102 89
imp 5100 5103
imp 5104 89
imp 5105 89
imp 5081 5106
imp 5107 89
imp 5108 89
imp 5080 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 125
imp 5079 5115
all 5116
all 5117
imp 5010 5118
imp 5009 5119
imp 4804 5120
imp 4750 5121
imp 3238 5122
imp 4739 5123
imp 4727 5124
imp 4721 5125
imp 4717 5126
imp 4712 5127
imp 4707 5128
imp 4702 5129
imp 3103 5130
imp 4698 5131
imp 4644 5132
imp 4608 5133
imp 4604 5134
imp 1778 5135
imp 4593 5136
imp 2736 5137
imp 2481 5138
imp 1937 5139
all 5140
= 1689 278
= 190 4110
imp 5143 89
all 5144
imp 5145 89
* 5 4117
s 5147
+ 5148 1
= 5149 955
imp 5150 89
all 5151
imp 5152 89
+ 960 5147
= 148 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 928 5161
imp 948 5162
all 5163
all 5164
imp 5165 989
imp 5166 89
imp 5167 89
imp 943 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 1029
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 928 5184
imp 5146 5185
all 5186
all 5187
imp 5188 89
imp 5142 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
+ 1618 1
* 51 1689
s 5199
= 5198 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 1494
= 1108 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
= 678 1564
imp 5214 89
all 5215
imp 5216 89
* 370 949
s 5218
= 190 5219
imp 5220 89
all 5221
imp 5222 89
* 1 5219
+ 5224 17
= 1146 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5223 5230
imp 5231 89
* 1090 949
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 1146 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
s 3344
= 190 5248
imp 5249 89
all 5250
imp 5251 89
= 1131 3344
imp 5253 89
all 5254
imp 5255 89
imp 5256 1140
imp 5257 89
imp 5258 89
imp 1130 5259
imp 5260 89
imp 5261 1285
imp 5261 89
imp 5263 1336
imp 5264 89
imp 5262 5265
imp 5266 89
imp 928 5267
imp 5252 5268
all 5269
all 5270
imp 5271 89
imp 1107 5272
imp 5273 89
imp 5274 89
imp 1106 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5247 5289
imp 5232 5290
imp 5217 5291
all 5292
all 5293
all 5294
* 4723 1689
s 5296
= 4457 5297
imp 5298 89
all 5299
imp 5300 89
* 1 5297
+ 5302 1169
= 1108 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5301 5308
imp 5309 89
imp 5146 1386
all 5311
all 5312
imp 5313 89
imp 4401 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5310 5323
imp 5324 89
imp 5325 89
imp 5295 5326
imp 5327 89
imp 5328 89
imp 5213 5329
imp 5330 89
imp 5331 89
imp 5197 5332
imp 5333 89
= 297 1146
imp 5335 89
all 5336
imp 5337 89
= 59 1169
imp 5339 89
all 5340
imp 5341 89
= 1 1150
imp 307 5343
imp 5342 5344
all 5345
imp 5346 89
imp 3581 5347
imp 5348 89
= 190 1108
imp 5350 89
all 5351
imp 5352 89
imp 5353 4664
all 5354
all 5355
* 1618 5
s 5357
= 678 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 133
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 89
imp 5356 5372
imp 5373 89
imp 5374 89
imp 943 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 4689
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
= 7 1150
imp 5389 89
all 5390
imp 5391 89
* 5 3785
s 5393
+ 5394 1
= 5395 955
imp 5396 89
all 5397
imp 5398 89
+ 960 5393
= 148 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
imp 928 5407
imp 1493 5408
all 5409
all 5410
imp 5411 1528
imp 5412 89
imp 5413 89
imp 943 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
* 1689 5
+ 17 5423
* 1689 1
+ 51 5425
= 5424 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5422 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5392 5440
imp 362 5441
all 5442
= 3989 949
imp 5444 89
all 5445
imp 5446 89
= 3195 1148
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
+ 4045 1
= 5453 4723
imp 5454 89
all 5455
imp 5456 89
+ 1148 1
= 5458 4044
imp 5459 89
all 5460
imp 5461 89
+ 1119 1
= 5463 3341
imp 5464 89
all 5465
imp 5466 89
= 8 3043
imp 5468 89
all 5469
imp 5470 89
= 59 1146
imp 5472 89
all 5473
imp 5474 89
imp 5475 3977
imp 329 5476
imp 5471 5477
all 5478
= 3144 1080
imp 5480 89
all 5481
imp 5482 89
* 908 1148
* 5484 1
= 5485 1080
imp 5486 89
all 5487
imp 5488 89
imp 5483 5489
s 909
* 5491 1177
s 5492
= 1617 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 264
= 949 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
+ 1073 1677
* 5507 5507
+ 5508 1073
+ 1080 5509
* 5510 5510
+ 5511 1080
+ 1068 5512
* 5513 5513
+ 5514 1068
s 5515
+ 5516 1
* 3043 5
s 5518
= 5517 5519
imp 5520 89
all 5521
imp 5522 89
* 1 5519
+ 5524 5515
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
imp 5532 89
imp 5506 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
= 297 4044
imp 5542 89
all 5543
imp 5544 89
= 59 3043
imp 5546 89
all 5547
imp 5548 89
= 1 4044
imp 307 5550
imp 5549 5551
all 5552
imp 5553 89
imp 5545 5554
imp 5555 89
* 4044 1
= 5557 949
imp 5558 89
all 5559
imp 5560 89
= 5557 1080
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5561 5566
imp 5567 89
imp 5568 89
imp 5556 5569
imp 5570 89
* 1582 1148
= 5572 1564
* 2995 4844
s 5574
= 1617 5575
imp 5576 89
all 5577
imp 5578 89
v n33
* 1 5575
+ 5581 264
= 5580 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5579 5587
imp 5588 89
* 4837 5
s 5590
= 1650 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 1648
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
imp 5604 89
imp 5589 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5589 3397
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
+ 1177 3411
* 5622 5622
+ 5623 1177
+ 949 5624
* 5625 5625
+ 5626 949
+ 1146 5627
* 5628 5628
+ 5629 1146
= 5630 1236
imp 5631 89
imp 5621 5632
imp 5633 89
imp 5634 89
imp 5613 5635
imp 5636 89
imp 5637 89
imp 5573 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5571 5679
imp 5571 89
* 909 1177
s 5682
= 1617 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 264
= 949 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
imp 5696 5533
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
+ 1148 3500
* 5705 5705
+ 5706 1148
+ 908 5707
* 5708 5708
+ 5709 908
+ 1150 5710
* 5711 5711
+ 5712 1150
= 5713 1314
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5704 5733
imp 5734 89
imp 5681 5735
imp 5736 89
imp 5680 5737
imp 5738 89
= 1119 1068
+ 1689 1
= 5741 51
imp 5742 89
all 5743
imp 5744 89
imp 5745 407
= 1068 0
imp 5747 407
* 5 1564
s 5749
+ 5750 1
= 5751 955
imp 5752 89
all 5753
imp 5754 89
+ 960 5749
= 148 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5755 5761
imp 5762 89
imp 928 5763
imp 948 5764
all 5765
all 5766
imp 5767 1756
imp 5768 89
imp 5769 89
imp 943 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
= 64 1148
imp 5779 89
imp 5778 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 297 1689
imp 5786 89
all 5787
imp 5788 89
imp 5747 89
= 5425 5
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5790 5795
imp 5789 5796
imp 5797 89
imp 5785 5798
imp 5799 89
imp 5800 89
imp 5748 5801
imp 5802 89
imp 5803 89
imp 5746 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5745 432
imp 5017 432
imp 1428 5764
all 5812
all 5813
imp 5814 1463
imp 5815 89
imp 5816 89
imp 943 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 5050
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5060 5795
imp 5789 5831
imp 5832 89
imp 5830 5833
imp 5834 89
imp 5835 89
imp 5811 5836
imp 5837 89
imp 5838 89
imp 5810 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 125
imp 5809 5845
all 5846
all 5847
imp 5740 5848
imp 5739 5849
imp 5541 5850
imp 5490 5851
imp 3993 5852
imp 5479 5853
imp 5467 5854
imp 3107 5855
imp 5462 5856
imp 5457 5857
imp 5452 5858
imp 5447 5859
imp 3891 5860
imp 5443 5861
imp 5388 5862
imp 1577 5863
imp 5349 5864
imp 5338 5865
imp 5334 5866
imp 2736 5867
imp 2481 5868
imp 1937 5869
all 5870
all 5871
= 1108 278
= 190 4837
imp 5874 89
all 5875
imp 5876 89
* 5 4844
s 5878
+ 5879 1
= 5880 955
imp 5881 89
all 5882
imp 5883 89
+ 960 5878
= 148 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 928 5892
imp 948 5893
all 5894
all 5895
imp 5896 989
imp 5897 89
imp 5898 89
imp 943 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 1029
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 928 5915
imp 5877 5916
all 5917
all 5918
imp 5919 89
imp 5873 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
+ 3250 1
* 51 1108
s 5930
= 5929 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 1689
= 1177 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
= 678 1581
imp 5945 89
all 5946
imp 5947 89
* 370 1146
s 5949
= 190 5950
imp 5951 89
all 5952
imp 5953 89
* 1 5950
+ 5955 17
= 1564 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5954 5961
imp 5962 89
* 1090 1146
s 5964
= 7 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 5
= 1564 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
s 3351
= 190 5979
imp 5980 89
all 5981
imp 5982 89
= 1131 3351
imp 5984 89
all 5985
imp 5986 89
imp 5987 1140
imp 5988 89
imp 5989 89
imp 1130 5990
imp 5991 89
imp 5992 1285
imp 5992 89
imp 5994 1336
imp 5995 89
imp 5993 5996
imp 5997 89
imp 928 5998
imp 5983 5999
all 6000
all 6001
imp 6002 89
imp 1107 6003
imp 6004 89
imp 6005 89
imp 1106 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 5978 6020
imp 5963 6021
imp 5948 6022
all 6023
all 6024
all 6025
* 3341 1108
s 6027
= 5198 6028
imp 6029 89
all 6030
imp 6031 89
* 1 6028
+ 6033 1494
= 1177 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6032 6039
imp 6040 89
imp 5877 1386
all 6042
all 6043
imp 6044 89
imp 5142 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6041 6054
imp 6055 89
imp 6056 89
imp 6026 6057
imp 6058 89
imp 6059 89
imp 5944 6060
imp 6061 89
imp 6062 89
imp 5928 6063
imp 6064 89
= 297 1564
imp 6066 89
all 6067
imp 6068 89
= 59 1494
imp 6070 89
all 6071
imp 6072 89
= 1 1169
imp 307 6074
imp 6073 6075
all 6076
imp 6077 89
imp 4319 6078
imp 6079 89
= 358 1150
imp 6081 89
all 6082
imp 6083 89
= 190 1177
imp 6085 89
all 6086
imp 6087 89
imp 6088 5408
all 6089
all 6090
* 3250 5
s 6092
= 678 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 133
= 17 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
imp 6106 89
imp 6091 6107
imp 6108 89
imp 6109 89
imp 943 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 5434
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
= 7 1169
imp 6124 89
all 6125
imp 6126 89
imp 1493 2908
all 6128
all 6129
imp 6130 1528
imp 6131 89
imp 6132 89
imp 943 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
* 1108 5
+ 17 6142
* 1108 1
+ 51 6144
= 6143 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6141 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6127 6159
imp 362 6160
all 6161
= 3144 1146
imp 6163 89
all 6164
imp 6165 89
= 3955 908
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
+ 4751 1
= 6172 3341
imp 6173 89
all 6174
imp 6175 89
+ 908 1
= 6177 3043
imp 6178 89
all 6179
imp 6180 89
+ 4044 1
= 6182 1147
imp 6183 89
all 6184
imp 6185 89
= 8 909
imp 6187 89
all 6188
imp 6189 89
= 59 1564
imp 6191 89
all 6192
imp 6193 89
imp 6194 3096
imp 329 6195
imp 6190 6196
all 6197
= 3195 1068
imp 6199 89
all 6200
imp 6201 89
* 1150 908
* 6203 1
= 6204 1068
imp 6205 89
all 6206
imp 6207 89
imp 6202 6208
s 1562
* 6210 949
s 6211
= 1617 6212
imp 6213 89
all 6214
imp 6215 89
* 1 6212
+ 6217 264
= 1146 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6216 6223
imp 6224 89
+ 1068 1680
* 6226 6226
+ 6227 1068
+ 1148 6228
* 6229 6229
+ 6230 1148
s 6231
+ 6232 1
= 6233 3116
imp 6234 89
all 6235
imp 6236 89
+ 3121 6231
= 17 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 89
imp 6225 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 297 3043
imp 6255 89
all 6256
imp 6257 89
= 59 909
imp 6259 89
all 6260
imp 6261 89
= 1 3043
imp 307 6263
imp 6262 6264
all 6265
imp 6266 89
imp 6258 6267
imp 6268 89
* 3043 1
= 6270 1146
imp 6271 89
all 6272
imp 6273 89
= 6270 1068
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6274 6279
imp 6280 89
imp 6281 89
imp 6269 6282
imp 6283 89
* 4110 1148
= 6285 1581
* 3786 5580
s 6287
= 1617 6288
imp 6289 89
all 6290
imp 6291 89
v n34
* 1 6288
+ 6294 264
= 6293 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6292 6300
imp 6301 89
* 2995 5
s 6303
= 1650 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 1648
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
imp 6317 89
imp 6302 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6302 3397
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
+ 1146 3414
* 6335 6335
+ 6336 1146
+ 1564 6337
* 6338 6338
+ 6339 1564
= 6340 1236
imp 6341 89
imp 6334 6342
imp 6343 89
imp 6344 89
imp 6326 6345
imp 6346 89
imp 6347 89
imp 6286 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6284 6389
imp 6284 89
* 1562 949
s 6392
= 1617 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 264
= 1146 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6406 6246
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
+ 1150 3503
* 6415 6415
+ 6416 1150
+ 1169 6417
* 6418 6418
+ 6419 1169
= 6420 1314
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6414 6440
imp 6441 89
imp 6391 6442
imp 6443 89
imp 6390 6444
imp 6445 89
= 4044 1148
+ 1108 1
= 6448 51
imp 6449 89
all 6450
imp 6451 89
imp 6452 407
= 1148 0
imp 6454 407
imp 948 2271
all 6456
all 6457
imp 6458 1756
imp 6459 89
imp 6460 89
imp 943 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
= 64 908
imp 6470 89
imp 6469 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6454 89
= 6144 5
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6477 6482
imp 3088 6483
imp 6484 89
imp 6476 6485
imp 6486 89
imp 6487 89
imp 6455 6488
imp 6489 89
imp 6490 89
imp 6453 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6452 432
imp 5747 432
imp 1428 2271
all 6499
all 6500
imp 6501 1463
imp 6502 89
imp 6503 89
imp 943 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 5780
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 5790 6482
imp 3088 6518
imp 6519 89
imp 6517 6520
imp 6521 89
imp 6522 89
imp 6498 6523
imp 6524 89
imp 6525 89
imp 6497 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 125
imp 6496 6532
all 6533
all 6534
imp 6447 6535
imp 6446 6536
imp 6254 6537
imp 6209 6538
imp 4706 6539
imp 6198 6540
imp 6186 6541
imp 3895 6542
imp 6181 6543
imp 6176 6544
imp 6171 6545
imp 6166 6546
imp 4604 6547
imp 6162 6548
imp 6123 6549
imp 6084 6550
imp 6080 6551
imp 6069 6552
imp 6065 6553
imp 2736 6554
imp 2481 6555
imp 1937 6556
all 6557
all 6558
all 6559
= 1177 278
* 5 5580
s 6562
+ 6563 1
= 6564 955
imp 6565 89
all 6566
imp 6567 89
+ 960 6562
= 148 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 928 6576
imp 948 6577
all 6578
all 6579
imp 6580 989
imp 6581 89
imp 6582 89
imp 943 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 1029
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 928 6599
imp 2999 6600
all 6601
all 6602
imp 6603 89
imp 6561 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
+ 1109 1
* 51 1177
s 6614
= 6613 6615
imp 6616 89
all 6617
imp 6618 89
* 1 6615
+ 6620 1108
= 949 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6619 6626
imp 6627 89
= 678 1591
imp 6629 89
all 6630
imp 6631 89
* 370 1564
s 6633
= 190 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 17
= 1581 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
* 1090 1564
s 6648
= 7 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 5
= 1581 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
s 4117
= 190 6663
imp 6664 89
all 6665
imp 6666 89
= 1131 4117
imp 6668 89
all 6669
imp 6670 89
imp 6671 1140
imp 6672 89
imp 6673 89
imp 1130 6674
imp 6675 89
imp 6676 1285
imp 6676 89
imp 6678 1336
imp 6679 89
imp 6677 6680
imp 6681 89
imp 928 6682
imp 6667 6683
all 6684
all 6685
imp 6686 89
imp 1107 6687
imp 6688 89
imp 6689 89
imp 1106 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6662 6704
imp 6647 6705
imp 6632 6706
all 6707
all 6708
all 6709
* 1147 1177
s 6711
= 5929 6712
imp 6713 89
all 6714
imp 6715 89
* 1 6712
+ 6717 1689
= 949 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6716 6723
imp 6724 89
imp 2999 1386
all 6726
all 6727
imp 6728 89
imp 5873 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6725 6738
imp 6739 89
imp 6740 89
imp 6710 6741
imp 6742 89
imp 6743 89
imp 6628 6744
imp 6745 89
imp 6746 89
imp 6612 6747
imp 6748 89
= 297 1581
imp 6750 89
all 6751
imp 6752 89
= 59 1689
imp 6754 89
all 6755
imp 6756 89
= 1 1494
imp 307 6758
imp 6757 6759
all 6760
imp 6761 89
imp 5059 6762
imp 6763 89
= 358 1169
imp 6765 89
all 6766
imp 6767 89
= 190 949
imp 6769 89
all 6770
imp 6771 89
imp 6772 2908
all 6773
all 6774
* 1109 5
s 6776
= 678 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 133
= 17 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
imp 6790 89
imp 6775 6791
imp 6792 89
imp 6793 89
imp 943 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 6153
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
= 7 1494
imp 6808 89
all 6809
imp 6810 89
imp 1493 3700
all 6812
all 6813
imp 6814 1528
imp 6815 89
imp 6816 89
imp 943 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
* 1177 5
+ 17 6826
* 1177 1
+ 51 6828
= 6827 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6825 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6811 6843
imp 362 6844
all 6845
= 3195 1564
imp 6847 89
all 6848
imp 6849 89
= 1604 1150
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
+ 5491 1
= 6856 1147
imp 6857 89
all 6858
imp 6859 89
= 3537 909
imp 6861 89
all 6862
imp 6863 89
= 3044 1565
imp 6865 89
all 6866
imp 6867 89
= 8 1562
imp 6869 89
all 6870
imp 6871 89
= 59 1581
imp 6873 89
all 6874
imp 6875 89
imp 6876 3884
imp 329 6877
imp 6872 6878
all 6879
= 3955 1148
imp 6881 89
all 6882
imp 6883 89
* 1169 1150
* 6885 1
= 6886 1148
imp 6887 89
all 6888
imp 6889 89
imp 6884 6890
s 1170
* 6892 1146
s 6893
= 1617 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 264
= 1564 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
+ 908 1683
* 6908 6908
+ 6909 908
s 6910
+ 6911 1
= 6912 3904
imp 6913 89
all 6914
imp 6915 89
+ 3909 6910
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 89
imp 6907 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
= 297 909
imp 6934 89
all 6935
imp 6936 89
= 59 1562
imp 6938 89
all 6939
imp 6940 89
= 1 909
imp 307 6942
imp 6941 6943
all 6944
imp 6945 89
imp 6937 6946
imp 6947 89
* 909 1
= 6949 1564
imp 6950 89
all 6951
imp 6952 89
= 6949 1148
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6953 6958
imp 6959 89
imp 6960 89
imp 6948 6961
imp 6962 89
* 4837 1148
= 6964 1591
* 4507 6293
s 6966
= 1617 6967
imp 6968 89
all 6969
imp 6970 89
v n35
* 1 6967
+ 6973 264
= 6972 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6971 6979
imp 6980 89
* 3786 5
s 6982
= 1650 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 1648
= 17 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
imp 6996 89
imp 6981 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 6981 3397
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
+ 1581 3417
* 7014 7014
+ 7015 1581
= 7016 1236
imp 7017 89
imp 7013 7018
imp 7019 89
imp 7020 89
imp 7005 7021
imp 7022 89
imp 7023 89
imp 6965 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 6963 7065
imp 6963 89
* 1170 1146
s 7068
= 1617 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 264
= 1564 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
imp 7082 6925
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
+ 1494 3506
* 7091 7091
+ 7092 1494
= 7093 1314
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7090 7113
imp 7114 89
imp 7067 7115
imp 7116 89
imp 7066 7117
imp 7118 89
= 3043 908
+ 1177 1
= 7121 51
imp 7122 89
all 7123
imp 7124 89
imp 7125 407
imp 1867 407
imp 948 3178
all 7128
all 7129
imp 7130 1756
imp 7131 89
imp 7132 89
imp 943 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 1870
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
= 6828 5
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 1876 7151
imp 3876 7152
imp 7153 89
imp 7146 7154
imp 7155 89
imp 7156 89
imp 7127 7157
imp 7158 89
imp 7159 89
imp 7126 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7125 432
imp 1428 3178
all 7167
all 7168
imp 7169 1463
imp 7170 89
imp 7171 89
imp 943 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 1846
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 1852 7151
imp 3876 7186
imp 7187 89
imp 7185 7188
imp 7189 89
imp 7190 89
imp 3602 7191
imp 7192 89
imp 7193 89
imp 7166 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 125
imp 7165 7200
all 7201
all 7202
imp 7120 7203
imp 7119 7204
imp 6933 7205
imp 6891 7206
imp 5451 7207
imp 6880 7208
imp 6868 7209
imp 4608 7210
imp 6864 7211
imp 6860 7212
imp 6855 7213
imp 6850 7214
imp 5349 7215
imp 6846 7216
imp 6807 7217
imp 6768 7218
imp 6764 7219
imp 6753 7220
imp 6749 7221
imp 2736 7222
imp 2481 7223
imp 1937 7224
all 7225
all 7226
all 7227
all 7228
= 949 278
* 5 6293
s 7231
+ 7232 1
= 7233 955
imp 7234 89
all 7235
imp 7236 89
+ 960 7231
= 148 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7237 7243
imp 7244 89
imp 928 7245
imp 948 7246
all 7247
all 7248
imp 7249 989
imp 7250 89
imp 7251 89
imp 943 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 1029
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 928 7268
imp 3790 7269
all 7270
all 7271
imp 7272 89
imp 7230 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
+ 4723 1
* 51 949
s 7283
= 7282 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 1177
= 1146 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
= 678 1724
imp 7298 89
all 7299
imp 7300 89
* 370 1581
s 7302
= 190 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 17
= 1591 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
* 1090 1581
s 7317
= 7 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 5
= 1591 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
s 4844
= 190 7332
imp 7333 89
all 7334
imp 7335 89
= 1131 4844
imp 7337 89
all 7338
imp 7339 89
imp 7340 1140
imp 7341 89
imp 7342 89
imp 1130 7343
imp 7344 89
imp 7345 1285
imp 7345 89
imp 7347 1336
imp 7348 89
imp 7346 7349
imp 7350 89
imp 928 7351
imp 7336 7352
all 7353
all 7354
imp 7355 89
imp 1107 7356
imp 7357 89
imp 7358 89
imp 1106 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7331 7373
imp 7316 7374
imp 7301 7375
all 7376
all 7377
all 7378
* 1565 949
s 7380
= 6613 7381
imp 7382 89
all 7383
imp 7384 89
* 1 7381
+ 7386 1108
= 1146 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7385 7392
imp 7393 89
imp 3790 1386
all 7395
all 7396
imp 7397 89
imp 6561 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7394 7407
imp 7408 89
imp 7409 89
imp 7379 7410
imp 7411 89
imp 7412 89
imp 7297 7413
imp 7414 89
imp 7415 89
imp 7281 7416
imp 7417 89
= 297 1591
imp 7419 89
all 7420
imp 7421 89
= 1 1689
imp 307 7423
imp 3262 7424
all 7425
imp 7426 89
imp 5789 7427
imp 7428 89
= 358 1494
imp 7430 89
all 7431
imp 7432 89
= 190 1146
imp 7434 89
all 7435
imp 7436 89
imp 7437 3700
all 7438
all 7439
* 4723 5
s 7441
= 678 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 133
= 17 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
imp 7455 89
imp 7440 7456
imp 7457 89
imp 7458 89
imp 943 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 6837
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
= 7 1689
imp 7473 89
all 7474
imp 7475 89
imp 1493 4421
all 7477
all 7478
imp 7479 1528
imp 7480 89
imp 7481 89
imp 943 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 949 5
+ 17 7491
+ 51 1780
= 7492 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7490 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7476 7507
imp 362 7508
all 7509
= 3955 1581
imp 7511 89
all 7512
imp 7513 89
= 5425 1169
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
+ 6210 1
= 7520 1565
imp 7521 89
all 7522
imp 7523 89
= 4290 1562
imp 7525 89
all 7526
imp 7527 89
= 2944 1582
imp 7529 89
all 7530
imp 7531 89
= 8 1170
imp 7533 89
all 7534
imp 7535 89
imp 7536 1601
all 7537
= 1604 908
imp 7539 89
all 7540
imp 7541 89
= 1610 908
imp 7543 89
all 7544
imp 7545 89
imp 7542 7546
s 1618
* 7548 1564
s 7549
= 1617 7550
imp 7551 89
all 7552
imp 7553 89
* 1 7550
+ 7555 264
= 1581 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7554 7561
imp 7562 89
imp 7563 3397
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
= 297 1562
imp 7572 89
all 7573
imp 7574 89
= 59 1170
imp 7576 89
all 7577
imp 7578 89
= 1 1562
imp 307 7580
imp 7579 7581
all 7582
imp 7583 89
imp 7575 7584
imp 7585 89
* 1562 1
= 7587 1581
imp 7588 89
all 7589
imp 7590 89
= 7587 908
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7591 7596
imp 7597 89
imp 7598 89
imp 7586 7599
imp 7600 89
* 2995 1148
= 7602 1724
* 5248 6972
s 7604
= 1617 7605
imp 7606 89
all 7607
imp 7608 89
v n36
* 1 7605
+ 7611 264
= 7610 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7609 7617
imp 7618 89
* 4507 5
s 7620
= 1650 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 1648
= 17 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
imp 7634 89
imp 7619 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7619 3397
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 3422
imp 7652 89
imp 7653 89
imp 7643 7654
imp 7655 89
imp 7656 89
imp 7603 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7601 7698
imp 7601 89
imp 1633 3397
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 3529
imp 7709 89
imp 7700 7710
imp 7711 89
imp 7699 7712
imp 7713 89
= 909 1150
imp 1816 1846
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 1855
imp 7721 89
imp 7722 89
imp 3602 7723
imp 7724 89
imp 7725 89
imp 1800 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 125
imp 1799 7732
all 7733
all 7734
imp 7715 7735
imp 7714 7736
imp 7571 7737
imp 7547 7738
imp 6170 7739
imp 7538 7740
imp 7532 7741
imp 1577 7742
imp 7528 7743
imp 7524 7744
imp 7519 7745
imp 7514 7746
imp 6080 7747
imp 7510 7748
imp 7472 7749
imp 7433 7750
imp 7429 7751
imp 7422 7752
imp 7418 7753
imp 2736 7754
imp 2481 7755
imp 1937 7756
all 7757
all 7758
all 7759
all 7760
all 7761
= 1146 278
* 5 6972
s 7764
+ 7765 1
= 7766 955
imp 7767 89
all 7768
imp 7769 89
+ 960 7764
= 148 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7770 7776
imp 7777 89
imp 928 7778
imp 948 7779
all 7780
all 7781
imp 7782 989
imp 7783 89
imp 7784 89
imp 943 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 1029
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 928 7801
imp 4511 7802
all 7803
all 7804
imp 7805 89
imp 7763 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
+ 3341 1
* 51 1146
s 7816
= 7815 7817
imp 7818 89
all 7819
imp 7820 89
* 1 7817
+ 7822 949
= 1564 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7821 7828
imp 7829 89
= 678 2994
imp 7831 89
all 7832
imp 7833 89
* 370 1591
s 7835
= 190 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 17
= 1724 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7840 7847
imp 7848 89
* 1090 1591
s 7850
= 7 7851
imp 7852 89
all 7853
imp 7854 89
* 1 7851
+ 7856 5
= 1724 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7855 7862
imp 7863 89
s 5580
= 190 7865
imp 7866 89
all 7867
imp 7868 89
= 1131 5580
imp 7870 89
all 7871
imp 7872 89
imp 7873 1140
imp 7874 89
imp 7875 89
imp 1130 7876
imp 7877 89
imp 7878 1285
imp 7878 89
imp 7880 1336
imp 7881 89
imp 7879 7882
imp 7883 89
imp 928 7884
imp 7869 7885
all 7886
all 7887
imp 7888 89
imp 1107 7889
imp 7890 89
imp 7891 89
imp 1106 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7864 7906
imp 7849 7907
imp 7834 7908
all 7909
all 7910
all 7911
* 1582 1146
s 7913
= 7282 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 1177
= 1564 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
imp 4511 1386
all 7928
all 7929
imp 7930 89
imp 7230 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7927 7940
imp 7941 89
imp 7942 89
imp 7912 7943
imp 7944 89
imp 7945 89
imp 7830 7946
imp 7947 89
imp 7948 89
imp 7814 7949
imp 7950 89
= 297 1724
imp 7952 89
all 7953
imp 7954 89
= 1 1108
imp 307 7956
imp 4020 7957
all 7958
imp 7959 89
imp 3088 7960
imp 7961 89
= 358 1689
imp 7963 89
all 7964
imp 7965 89
= 190 1564
imp 7967 89
all 7968
imp 7969 89
imp 7970 4421
all 7971
all 7972
* 3341 5
s 7974
= 678 7975
imp 7976 89
all 7977
imp 7978 89
* 1 7975
+ 7980 133
= 17 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7979 7986
imp 7987 89
imp 7988 89
imp 7973 7989
imp 7990 89
imp 7991 89
imp 943 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 7501
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
= 7 1108
imp 8006 89
all 8007
imp 8008 89
imp 1493 5162
all 8010
all 8011
imp 8012 1528
imp 8013 89
imp 8014 89
imp 943 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
* 1146 5
+ 17 8024
* 1146 1
+ 51 8026
= 8025 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8023 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8009 8041
imp 362 8042
all 8043
= 1604 1591
imp 8045 89
all 8046
imp 8047 89
= 6144 1494
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
+ 6892 1
= 8054 1582
imp 8055 89
all 8056
imp 8057 89
= 5011 1170
imp 8059 89
all 8060
imp 8061 89
= 2200 4110
imp 8063 89
all 8064
imp 8065 89
= 8 1618
imp 8067 89
all 8068
imp 8069 89
= 59 1724
imp 8071 89
all 8072
imp 8073 89
imp 8074 3266
imp 329 8075
imp 8070 8076
all 8077
= 1604 1058
imp 8079 89
all 8080
imp 8081 89
= 5425 1058
imp 8083 89
all 8084
imp 8085 89
* 1689 1494
* 8087 1
= 8088 1058
imp 8089 89
all 8090
imp 8091 89
imp 8086 8092
s 3250
* 8094 1581
s 8095
= 1617 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 264
= 1591 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
imp 8109 2235
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
= 297 1170
imp 8118 89
all 8119
imp 8120 89
= 59 1618
imp 8122 89
all 8123
imp 8124 89
= 1 1170
imp 307 8126
imp 8125 8127
all 8128
imp 8129 89
imp 8121 8130
imp 8131 89
* 1170 1
= 8133 1591
imp 8134 89
all 8135
imp 8136 89
= 8133 1058
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8137 8142
imp 8143 89
imp 8144 89
imp 8132 8145
imp 8146 89
* 3786 1148
= 8148 1177
* 5979 7610
s 8150
= 1617 8151
imp 8152 89
all 8153
imp 8154 89
v n37
* 1 8151
+ 8157 264
= 8156 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8155 8163
imp 8164 89
imp 8165 3376
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8165 3397
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 3422
imp 8182 89
imp 8183 89
imp 8173 8184
imp 8185 89
imp 8186 89
imp 8149 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8147 8228
imp 8147 89
* 3250 1581
s 8231
= 1617 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 264
= 1591 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
imp 8245 2235
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 3529
imp 8254 89
imp 8230 8255
imp 8256 89
imp 8229 8257
imp 8258 89
= 1562 1169
+ 1146 1
= 8261 51
imp 8262 89
all 8263
imp 8264 89
imp 8265 407
imp 948 4664
all 8267
all 8268
imp 8269 1756
imp 8270 89
imp 8271 89
imp 943 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 1769
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
= 8026 5
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 1779 8290
imp 5338 8291
imp 8292 89
imp 8285 8293
imp 8294 89
imp 8295 89
imp 1723 8296
imp 8297 89
imp 8298 89
imp 8266 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8265 432
imp 1428 4664
all 8306
all 8307
imp 8308 1463
imp 8309 89
imp 8310 89
imp 943 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 1846
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 1852 8290
imp 5338 8325
imp 8326 89
imp 8324 8327
imp 8328 89
imp 8329 89
imp 3602 8330
imp 8331 89
imp 8332 89
imp 8305 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 125
imp 8304 8339
all 8340
all 8341
imp 8260 8342
imp 8259 8343
imp 8117 8344
imp 8093 8345
imp 8082 8346
imp 8078 8347
imp 8066 8348
imp 2198 8349
imp 8062 8350
imp 8058 8351
imp 8053 8352
imp 8048 8353
imp 6764 8354
imp 8044 8355
imp 8005 8356
imp 7966 8357
imp 7962 8358
imp 7955 8359
imp 7951 8360
imp 2736 8361
imp 2481 8362
imp 1937 8363
all 8364
all 8365
all 8366
all 8367
all 8368
all 8369
= 1564 278
* 5 7610
s 8372
+ 8373 1
= 8374 955
imp 8375 89
all 8376
imp 8377 89
+ 960 8372
= 148 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8378 8384
imp 8385 89
imp 928 8386
imp 948 8387
all 8388
all 8389
imp 8390 989
imp 8391 89
imp 8392 89
imp 943 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 1029
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 928 8409
imp 5252 8410
all 8411
all 8412
imp 8413 89
imp 8371 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
+ 1147 1
* 51 1564
s 8424
= 8423 8425
imp 8426 89
all 8427
imp 8428 89
* 1 8425
+ 8430 1146
= 1581 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8429 8436
imp 8437 89
= 678 3785
imp 8439 89
all 8440
imp 8441 89
* 370 1724
s 8443
= 190 8444
imp 8445 89
all 8446
imp 8447 89
* 1 8444
+ 8449 17
= 2994 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
* 1090 1724
s 8458
= 7 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 5
= 2994 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
s 6293
= 190 8473
imp 8474 89
all 8475
imp 8476 89
= 1131 6293
imp 8478 89
all 8479
imp 8480 89
imp 8481 1140
imp 8482 89
imp 8483 89
imp 1130 8484
imp 8485 89
imp 8486 1285
imp 8486 89
imp 8488 1336
imp 8489 89
imp 8487 8490
imp 8491 89
imp 928 8492
imp 8477 8493
all 8494
all 8495
imp 8496 89
imp 1107 8497
imp 8498 89
imp 8499 89
imp 1106 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8472 8514
imp 8457 8515
imp 8442 8516
all 8517
all 8518
all 8519
* 4110 1564
s 8521
= 7815 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 949
= 1581 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
imp 5252 1386
all 8536
all 8537
imp 8538 89
imp 7763 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 8535 8548
imp 8549 89
imp 8550 89
imp 8520 8551
imp 8552 89
imp 8553 89
imp 8438 8554
imp 8555 89
imp 8556 89
imp 8422 8557
imp 8558 89
= 297 2994
imp 8560 89
all 8561
imp 8562 89
= 1 1177
imp 307 8564
imp 4735 8565
all 8566
imp 8567 89
imp 3876 8568
imp 8569 89
= 358 1108
imp 8571 89
all 8572
imp 8573 89
= 190 1581
imp 8575 89
all 8576
imp 8577 89
imp 8578 5162
all 8579
all 8580
* 1147 5
s 8582
= 678 8583
imp 8584 89
all 8585
imp 8586 89
* 1 8583
+ 8588 133
= 17 8589
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 8587 8594
imp 8595 89
imp 8596 89
imp 8581 8597
imp 8598 89
imp 8599 89
imp 943 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 8035
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
= 7 1177
imp 8614 89
all 8615
imp 8616 89
imp 1493 5893
all 8618
all 8619
imp 8620 1528
imp 8621 89
imp 8622 89
imp 943 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
* 1564 5
+ 17 8632
* 1564 1
+ 51 8634
= 8633 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8631 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8617 8649
imp 362 8650
all 8651
= 5425 1724
imp 8653 89
all 8654
imp 8655 89
= 6828 1689
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
= 3241 4110
imp 8662 89
all 8663
imp 8664 89
= 5741 1369
imp 8666 89
all 8667
imp 8668 89
= 2200 4837
imp 8670 89
all 8671
imp 8672 89
= 59 2994
imp 8674 89
all 8675
imp 8676 89
imp 8677 3266
imp 329 8678
imp 3258 8679
all 8680
= 6144 1058
imp 8682 89
all 8683
imp 8684 89
* 1108 1689
* 8686 1
= 8687 1058
imp 8688 89
all 8689
imp 8690 89
imp 8685 8691
* 3287 1591
s 8693
= 1617 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 264
= 1724 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 2235
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
= 3326 1724
imp 8716 89
all 8717
imp 8718 89
imp 8719 3335
imp 8720 89
imp 8721 89
imp 3325 8722
imp 8723 89
* 1582 8156
s 8725
= 1617 8726
imp 8727 89
all 8728
imp 8729 89
v n38
* 1 8726
+ 8732 264
= 8731 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8730 8738
imp 8739 89
imp 8740 3376
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8740 3397
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 3422
imp 8757 89
imp 8758 89
imp 8748 8759
imp 8760 89
imp 8761 89
imp 3343 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8724 8803
imp 8724 89
* 1119 1591
s 8806
= 1617 8807
imp 8808 89
all 8809
imp 8810 89
* 1 8807
+ 8812 264
= 1724 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8811 8818
imp 8819 89
imp 8820 2235
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 3529
imp 8829 89
imp 8805 8830
imp 8831 89
imp 8804 8832
imp 8833 89
= 2199 1494
+ 1564 1
= 8836 51
imp 8837 89
all 8838
imp 8839 89
imp 8840 407
imp 948 5408
all 8842
all 8843
imp 8844 1756
imp 8845 89
imp 8846 89
imp 943 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 1769
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
= 8634 5
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 1779 8865
imp 6069 8866
imp 8867 89
imp 8860 8868
imp 8869 89
imp 8870 89
imp 1723 8871
imp 8872 89
imp 8873 89
imp 8841 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8840 432
imp 1428 5408
all 8881
all 8882
imp 8883 1463
imp 8884 89
imp 8885 89
imp 943 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 1846
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 1852 8865
imp 6069 8900
imp 8901 89
imp 8899 8902
imp 8903 89
imp 8904 89
imp 3602 8905
imp 8906 89
imp 8907 89
imp 8880 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 125
imp 8879 8914
all 8915
all 8916
imp 8835 8917
imp 8834 8918
imp 8715 8919
imp 8692 8920
imp 8086 8921
imp 8681 8922
imp 8673 8923
imp 2198 8924
imp 8669 8925
imp 8665 8926
imp 8661 8927
imp 8656 8928
imp 7429 8929
imp 8652 8930
imp 8613 8931
imp 8574 8932
imp 8570 8933
imp 8563 8934
imp 8559 8935
imp 2736 8936
imp 2481 8937
imp 1937 8938
all 8939
all 8940
all 8941
all 8942
all 8943
all 8944
all 8945
= 1581 278
* 5 8156
s 8948
+ 8949 1
= 8950 955
imp 8951 89
all 8952
imp 8953 89
+ 960 8948
= 148 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8954 8960
imp 8961 89
imp 928 8962
imp 948 8963
all 8964
all 8965
imp 8966 989
imp 8967 89
imp 8968 89
imp 943 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 1029
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 928 8985
imp 5983 8986
all 8987
all 8988
imp 8989 89
imp 8947 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
+ 1565 1
* 51 1581
s 9000
= 8999 9001
imp 9002 89
all 9003
imp 9004 89
* 1 9001
+ 9006 1564
= 1591 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9005 9012
imp 9013 89
= 678 2892
imp 9015 89
all 9016
imp 9017 89
* 370 2994
s 9019
= 190 9020
imp 9021 89
all 9022
imp 9023 89
* 1 9020
+ 9025 17
= 3785 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9024 9031
imp 9032 89
* 1090 2994
s 9034
= 7 9035
imp 9036 89
all 9037
imp 9038 89
* 1 9035
+ 9040 5
= 3785 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9039 9046
imp 9047 89
s 6972
= 190 9049
imp 9050 89
all 9051
imp 9052 89
= 1131 6972
imp 9054 89
all 9055
imp 9056 89
imp 9057 1140
imp 9058 89
imp 9059 89
imp 1130 9060
imp 9061 89
imp 9062 1285
imp 9062 89
imp 9064 1336
imp 9065 89
imp 9063 9066
imp 9067 89
imp 928 9068
imp 9053 9069
all 9070
all 9071
imp 9072 89
imp 1107 9073
imp 9074 89
imp 9075 89
imp 1106 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9048 9090
imp 9033 9091
imp 9018 9092
all 9093
all 9094
all 9095
* 4837 1581
s 9097
= 8423 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 1146
= 1591 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
imp 5983 1386
all 9112
all 9113
imp 9114 89
imp 8371 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 9111 9124
imp 9125 89
imp 9126 89
imp 9096 9127
imp 9128 89
imp 9129 89
imp 9014 9130
imp 9131 89
imp 9132 89
imp 8998 9133
imp 9134 89
= 297 3785
imp 9136 89
all 9137
imp 9138 89
= 1 949
imp 307 9140
imp 5475 9141
all 9142
imp 9143 89
imp 1778 9144
imp 9145 89
= 358 1177
imp 9147 89
all 9148
imp 9149 89
= 190 1591
imp 9151 89
all 9152
imp 9153 89
imp 9154 5893
all 9155
all 9156
= 678 3362
imp 9158 89
all 9159
imp 9160 89
+ 3367 133
= 17 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9161 9167
imp 9168 89
imp 9169 89
imp 9157 9170
imp 9171 89
imp 9172 89
imp 943 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 8643
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
= 7 949
imp 9187 89
all 9188
imp 9189 89
imp 1493 6577
all 9191
all 9192
imp 9193 1528
imp 9194 89
imp 9195 89
imp 943 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
* 1581 5
+ 17 9205
* 1581 1
+ 51 9207
= 9206 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9204 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9190 9222
imp 362 9223
all 9224
= 3229 2994
imp 9226 89
all 9227
imp 9228 89
= 1780 1073
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
= 3241 4837
imp 9235 89
all 9236
imp 9237 89
= 2200 2995
imp 9239 89
all 9240
imp 9241 89
= 59 3785
imp 9243 89
all 9244
imp 9245 89
imp 9246 3266
imp 329 9247
imp 3258 9248
all 9249
= 6828 1058
imp 9251 89
all 9252
imp 9253 89
* 1177 1073
* 9255 1
= 9256 1058
imp 9257 89
all 9258
imp 9259 89
imp 9254 9260
* 3287 1724
s 9262
= 1617 9263
imp 9264 89
all 9265
imp 9266 89
* 1 9263
+ 9268 264
= 2994 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9267 9274
imp 9275 89
imp 9276 2235
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
= 3326 2994
imp 9285 89
all 9286
imp 9287 89
imp 9288 3335
imp 9289 89
imp 9290 89
imp 3325 9291
imp 9292 89
* 1582 8731
s 9294
= 1617 9295
imp 9296 89
all 9297
imp 9298 89
v n39
* 1 9295
+ 9301 264
= 9300 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9299 9307
imp 9308 89
imp 9309 3376
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9309 3397
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 3422
imp 9326 89
imp 9327 89
imp 9317 9328
imp 9329 89
imp 9330 89
imp 3343 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9293 9372
imp 9293 89
* 1119 1724
s 9375
= 1617 9376
imp 9377 89
all 9378
imp 9379 89
* 1 9376
+ 9381 264
= 2994 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9380 9387
imp 9388 89
imp 9389 2235
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 3529
imp 9398 89
imp 9374 9399
imp 9400 89
imp 9373 9401
imp 9402 89
+ 1581 1
= 9404 51
imp 9405 89
all 9406
imp 9407 89
imp 9408 407
imp 2911 1756
imp 9410 89
imp 9411 89
imp 943 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 1769
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
= 9207 5
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 1779 9430
imp 6753 9431
imp 9432 89
imp 9425 9433
imp 9434 89
imp 9435 89
imp 1723 9436
imp 9437 89
imp 9438 89
imp 9409 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9408 432
imp 1428 2908
all 9446
all 9447
imp 9448 1463
imp 9449 89
imp 9450 89
imp 943 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 1846
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 1852 9430
imp 6753 9465
imp 9466 89
imp 9464 9467
imp 9468 89
imp 9469 89
imp 3602 9470
imp 9471 89
imp 9472 89
imp 9445 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 125
imp 9444 9479
all 9480
all 9481
imp 3536 9482
imp 9403 9483
imp 9284 9484
imp 9261 9485
imp 3274 9486
imp 9250 9487
imp 9242 9488
imp 2198 9489
imp 3249 9490
imp 9238 9491
imp 9234 9492
imp 9229 9493
imp 3228 9494
imp 9225 9495
imp 9186 9496
imp 9150 9497
imp 9146 9498
imp 9139 9499
imp 9135 9500
imp 2736 9501
imp 2481 9502
imp 1937 9503
all 9504
all 9505
all 9506
all 9507
all 9508
all 9509
all 9510
all 9511
= 1591 278
* 5 8731
s 9514
+ 9515 1
= 9516 955
imp 9517 89
all 9518
imp 9519 89
+ 960 9514
= 148 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9520 9526
imp 9527 89
imp 928 9528
imp 948 9529
all 9530
all 9531
imp 9532 989
imp 9533 89
imp 9534 89
imp 943 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 1029
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 928 9551
imp 6667 9552
all 9553
all 9554
imp 9555 89
imp 9513 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
+ 1582 1
* 51 1591
s 9566
= 9565 9567
imp 9568 89
all 9569
imp 9570 89
* 1 9567
+ 9572 1581
= 1724 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9571 9578
imp 9579 89
= 678 3344
imp 9581 89
all 9582
imp 9583 89
* 370 3785
s 9585
= 190 9586
imp 9587 89
all 9588
imp 9589 89
* 1 9586
+ 9591 17
= 2892 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9590 9597
imp 9598 89
* 1090 3785
s 9600
= 7 9601
imp 9602 89
all 9603
imp 9604 89
* 1 9601
+ 9606 5
= 2892 9607
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9605 9612
imp 9613 89
s 7610
= 190 9615
imp 9616 89
all 9617
imp 9618 89
= 1131 7610
imp 9620 89
all 9621
imp 9622 89
imp 9623 1140
imp 9624 89
imp 9625 89
imp 1130 9626
imp 9627 89
imp 9628 1285
imp 9628 89
imp 9630 1336
imp 9631 89
imp 9629 9632
imp 9633 89
imp 928 9634
imp 9619 9635
all 9636
all 9637
imp 9638 89
imp 1107 9639
imp 9640 89
imp 9641 89
imp 1106 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9614 9656
imp 9599 9657
imp 9584 9658
all 9659
all 9660
all 9661
* 2995 1591
s 9663
= 8999 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 1564
= 1724 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
imp 6667 1386
all 9678
all 9679
imp 9680 89
imp 8947 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9677 9690
imp 9691 89
imp 9692 89
imp 9662 9693
imp 9694 89
imp 9695 89
imp 9580 9696
imp 9697 89
imp 9698 89
imp 9564 9699
imp 9700 89
= 297 2892
imp 9702 89
all 9703
imp 9704 89
= 1 1146
imp 307 9706
imp 6194 9707
all 9708
imp 9709 89
imp 5338 9710
imp 9711 89
imp 3111 6577
all 9713
all 9714
imp 9715 3130
imp 9716 89
imp 9717 89
imp 943 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 9216
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 1493 7246
all 9732
all 9733
imp 9734 1528
imp 9735 89
imp 9736 89
imp 943 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
* 1591 5
+ 17 9746
* 1591 1
+ 51 9748
= 9747 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9745 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 3162 9763
imp 362 9764
all 9765
= 3229 3785
imp 9767 89
all 9768
imp 9769 89
= 8026 1073
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
= 3241 2995
imp 9776 89
all 9777
imp 9778 89
= 2200 3786
imp 9780 89
all 9781
imp 9782 89
= 59 2892
imp 9784 89
all 9785
imp 9786 89
imp 9787 3266
imp 329 9788
imp 3258 9789
all 9790
* 3287 2994
s 9792
= 1617 9793
imp 9794 89
all 9795
imp 9796 89
* 1 9793
+ 9798 264
= 3785 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
imp 9806 2235
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
= 3326 3785
imp 9815 89
all 9816
imp 9817 89
imp 9818 3335
imp 9819 89
imp 9820 89
imp 3325 9821
imp 9822 89
* 1582 9300
s 9824
= 1617 9825
imp 9826 89
all 9827
imp 9828 89
v n40
* 1 9825
+ 9831 264
= 9830 9832
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9829 9837
imp 9838 89
imp 9839 3376
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9839 3397
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 3422
imp 9856 89
imp 9857 89
imp 9847 9858
imp 9859 89
imp 9860 89
imp 3343 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9823 9902
imp 9823 89
* 1119 2994
s 9905
= 1617 9906
imp 9907 89
all 9908
imp 9909 89
* 1 9906
+ 9911 264
= 3785 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
imp 9919 2235
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 3529
imp 9928 89
imp 9904 9929
imp 9930 89
imp 9903 9931
imp 9932 89
+ 1591 1
= 9934 51
imp 9935 89
all 9936
imp 9937 89
imp 9938 407
imp 3703 1756
imp 9940 89
imp 9941 89
imp 943 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 1769
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
= 9748 5
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 1779 9960
imp 7422 9961
imp 9962 89
imp 9955 9963
imp 9964 89
imp 9965 89
imp 1723 9966
imp 9967 89
imp 9968 89
imp 9939 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9938 432
imp 1428 3700
all 9976
all 9977
imp 9978 1463
imp 9979 89
imp 9980 89
imp 943 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 1846
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 1852 9960
imp 7422 9995
imp 9996 89
imp 9994 9997
imp 9998 89
imp 9999 89
imp 3602 10000
imp 10001 89
imp 10002 89
imp 9975 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 125
imp 9974 10009
all 10010
all 10011
imp 3536 10012
imp 9933 10013
imp 9814 10014
imp 3286 10015
imp 3274 10016
imp 9791 10017
imp 9783 10018
imp 2198 10019
imp 3249 10020
imp 9779 10021
imp 9775 10022
imp 9770 10023
imp 3228 10024
imp 9766 10025
imp 9731 10026
imp 3107 10027
imp 9712 10028
imp 9705 10029
imp 9701 10030
imp 2736 10031
imp 2481 10032
imp 1937 10033
all 10034
all 10035
all 10036
all 10037
all 10038
all 10039
all 10040
all 10041
all 10042
= 1724 278
* 5 9300
s 10045
+ 10046 1
= 10047 955
imp 10048 89
all 10049
imp 10050 89
+ 960 10045
= 148 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 10051 10057
imp 10058 89
imp 928 10059
imp 948 10060
all 10061
all 10062
imp 10063 989
imp 10064 89
imp 10065 89
imp 943 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 1029
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 928 10082
imp 7336 10083
all 10084
all 10085
imp 10086 89
imp 10044 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
+ 4110 1
* 51 1724
s 10097
= 10096 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 1591
= 2994 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
= 678 3351
imp 10112 89
all 10113
imp 10114 89
* 370 2892
s 10116
= 190 10117
imp 10118 89
all 10119
imp 10120 89
* 1 10117
+ 10122 17
= 3344 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10121 10128
imp 10129 89
* 1090 2892
s 10131
= 7 10132
imp 10133 89
all 10134
imp 10135 89
* 1 10132
+ 10137 5
= 3344 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10136 10143
imp 10144 89
s 8156
= 190 10146
imp 10147 89
all 10148
imp 10149 89
= 1131 8156
imp 10151 89
all 10152
imp 10153 89
imp 10154 1140
imp 10155 89
imp 10156 89
imp 1130 10157
imp 10158 89
imp 10159 1285
imp 10159 89
imp 10161 1336
imp 10162 89
imp 10160 10163
imp 10164 89
imp 928 10165
imp 10150 10166
all 10167
all 10168
imp 10169 89
imp 1107 10170
imp 10171 89
imp 10172 89
imp 1106 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10145 10187
imp 10130 10188
imp 10115 10189
all 10190
all 10191
all 10192
* 3786 1724
s 10194
= 9565 10195
imp 10196 89
all 10197
imp 10198 89
* 1 10195
+ 10200 1581
= 2994 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 10199 10206
imp 10207 89
imp 7336 1386
all 10209
all 10210
imp 10211 89
imp 9513 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10208 10221
imp 10222 89
imp 10223 89
imp 10193 10224
imp 10225 89
imp 10226 89
imp 10111 10227
imp 10228 89
imp 10229 89
imp 10095 10230
imp 10231 89
= 297 3344
imp 10233 89
all 10234
imp 10235 89
imp 3111 7246
all 10237
all 10238
imp 10239 3130
imp 10240 89
imp 10241 89
imp 943 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 3153
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 1493 7779
all 10256
all 10257
imp 10258 1528
imp 10259 89
imp 10260 89
imp 943 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 3204
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 3162 10275
imp 362 10276
all 10277
= 3229 2892
imp 10279 89
all 10280
imp 10281 89
= 3241 3786
imp 10283 89
all 10284
imp 10285 89
= 2200 4507
imp 10287 89
all 10288
imp 10289 89
= 59 3344
imp 10291 89
all 10292
imp 10293 89
imp 10294 3266
imp 329 10295
imp 3258 10296
all 10297
* 3287 3785
s 10299
= 1617 10300
imp 10301 89
all 10302
imp 10303 89
* 1 10300
+ 10305 264
= 2892 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10304 10311
imp 10312 89
imp 10313 2235
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
= 3326 2892
imp 10322 89
all 10323
imp 10324 89
imp 10325 3335
imp 10326 89
imp 10327 89
imp 3325 10328
imp 10329 89
* 1582 9830
s 10331
= 1617 10332
imp 10333 89
all 10334
imp 10335 89
v n41
* 1 10332
+ 10338 264
= 10337 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10336 10344
imp 10345 89
imp 10346 3376
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10346 3397
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 3422
imp 10363 89
imp 10364 89
imp 10354 10365
imp 10366 89
imp 10367 89
imp 3343 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10330 10409
imp 10330 89
* 1119 3785
s 10412
= 1617 10413
imp 10414 89
all 10415
imp 10416 89
* 1 10413
+ 10418 264
= 2892 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10417 10424
imp 10425 89
imp 10426 2235
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 3529
imp 10435 89
imp 10411 10436
imp 10437 89
imp 10410 10438
imp 10439 89
imp 10440 3640
imp 10321 10441
imp 3286 10442
imp 3274 10443
imp 10298 10444
imp 10290 10445
imp 2198 10446
imp 3249 10447
imp 10286 10448
imp 3239 10449
imp 10282 10450
imp 3228 10451
imp 10278 10452
imp 10255 10453
imp 3107 10454
imp 3103 10455
imp 10236 10456
imp 10232 10457
imp 2736 10458
imp 2481 10459
imp 1937 10460
all 10461
all 10462
all 10463
all 10464
all 10465
all 10466
all 10467
all 10468
all 10469
all 10470
= 2994 278
* 5 9830
s 10473
+ 10474 1
= 10475 955
imp 10476 89
all 10477
imp 10478 89
+ 960 10473
= 148 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10479 10485
imp 10486 89
imp 928 10487
imp 948 10488
all 10489
all 10490
imp 10491 989
imp 10492 89
imp 10493 89
imp 943 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 1029
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 928 10510
imp 7869 10511
all 10512
all 10513
imp 10514 89
imp 10472 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
+ 4837 1
* 51 2994
s 10525
= 10524 10526
imp 10527 89
all 10528
imp 10529 89
* 1 10526
+ 10531 1724
= 3785 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10530 10537
imp 10538 89
= 678 4117
imp 10540 89
all 10541
imp 10542 89
* 370 3344
s 10544
= 190 10545
imp 10546 89
all 10547
imp 10548 89
* 1 10545
+ 10550 17
= 3351 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10549 10556
imp 10557 89
* 1090 3344
s 10559
= 7 10560
imp 10561 89
all 10562
imp 10563 89
* 1 10560
+ 10565 5
= 3351 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10564 10571
imp 10572 89
s 8731
= 190 10574
imp 10575 89
all 10576
imp 10577 89
= 1131 8731
imp 10579 89
all 10580
imp 10581 89
imp 10582 1140
imp 10583 89
imp 10584 89
imp 1130 10585
imp 10586 89
imp 10587 1285
imp 10587 89
imp 10589 1336
imp 10590 89
imp 10588 10591
imp 10592 89
imp 928 10593
imp 10578 10594
all 10595
all 10596
imp 10597 89
imp 1107 10598
imp 10599 89
imp 10600 89
imp 1106 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10573 10615
imp 10558 10616
imp 10543 10617
all 10618
all 10619
all 10620
* 4507 2994
s 10622
= 3044 10623
imp 10624 89
all 10625
imp 10626 89
* 1 10623
+ 10628 1148
= 3785 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10627 10634
imp 10635 89
imp 7869 1386
all 10637
all 10638
imp 10639 89
imp 3060 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 10636 10649
imp 10650 89
imp 10651 89
imp 10621 10652
imp 10653 89
imp 10654 89
imp 10539 10655
imp 10656 89
imp 10657 89
imp 10523 10658
imp 10659 89
= 297 3351
imp 10661 89
all 10662
imp 10663 89
imp 3111 7779
all 10665
all 10666
imp 10667 3130
imp 10668 89
imp 10669 89
imp 943 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 3153
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 1493 8387
all 10684
all 10685
imp 10686 1528
imp 10687 89
imp 10688 89
imp 943 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 3204
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 3162 10703
imp 362 10704
all 10705
= 3229 3344
imp 10707 89
all 10708
imp 10709 89
= 3241 4507
imp 10711 89
all 10712
imp 10713 89
= 2200 5248
imp 10715 89
all 10716
imp 10717 89
= 59 3351
imp 10719 89
all 10720
imp 10721 89
imp 10722 3266
imp 329 10723
imp 3258 10724
all 10725
* 3287 2892
s 10727
= 1617 10728
imp 10729 89
all 10730
imp 10731 89
* 1 10728
+ 10733 264
= 3344 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10732 10739
imp 10740 89
imp 10741 2235
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
= 3326 3344
imp 10750 89
all 10751
imp 10752 89
imp 10753 3335
imp 10754 89
imp 10755 89
imp 3325 10756
imp 10757 89
* 1582 10337
s 10759
= 1617 10760
imp 10761 89
all 10762
imp 10763 89
v n42
* 1 10760
+ 10766 264
= 10765 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 10764 10772
imp 10773 89
imp 10774 3376
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10774 3397
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 3422
imp 10791 89
imp 10792 89
imp 10782 10793
imp 10794 89
imp 10795 89
imp 3343 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10758 10837
imp 10758 89
* 1119 2892
s 10840
= 1617 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 264
= 3344 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
imp 10854 2235
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 3529
imp 10863 89
imp 10839 10864
imp 10865 89
imp 10838 10866
imp 10867 89
imp 10868 3640
imp 10749 10869
imp 3286 10870
imp 3274 10871
imp 10726 10872
imp 10718 10873
imp 2198 10874
imp 3249 10875
imp 10714 10876
imp 3239 10877
imp 10710 10878
imp 3228 10879
imp 10706 10880
imp 10683 10881
imp 3107 10882
imp 3103 10883
imp 10664 10884
imp 10660 10885
imp 2736 10886
imp 2481 10887
imp 1937 10888
all 10889
all 10890
all 10891
all 10892
all 10893
all 10894
all 10895
all 10896
all 10897
all 10898
all 10899
* 5 10337
s 10901
+ 10902 1
= 10903 955
imp 10904 89
all 10905
imp 10906 89
+ 960 10901
= 148 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10907 10913
imp 10914 89
imp 928 10915
imp 948 10916
all 10917
all 10918
imp 10919 989
imp 10920 89
imp 10921 89
imp 943 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 1029
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 928 10938
imp 8477 10939
all 10940
all 10941
imp 10942 89
imp 2887 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
* 51 3785
s 10952
= 2944 10953
imp 10954 89
all 10955
imp 10956 89
* 1 10953
+ 10958 908
= 2892 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10957 10964
imp 10965 89
= 678 4844
imp 10967 89
all 10968
imp 10969 89
* 370 3351
s 10971
= 190 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 17
= 4117 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
* 1090 3351
s 10986
= 7 10987
imp 10988 89
all 10989
imp 10990 89
* 1 10987
+ 10992 5
= 4117 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10991 10998
imp 10999 89
s 9300
= 190 11001
imp 11002 89
all 11003
imp 11004 89
= 1131 9300
imp 11006 89
all 11007
imp 11008 89
imp 11009 1140
imp 11010 89
imp 11011 89
imp 1130 11012
imp 11013 89
imp 11014 1285
imp 11014 89
imp 11016 1336
imp 11017 89
imp 11015 11018
imp 11019 89
imp 928 11020
imp 11005 11021
all 11022
all 11023
imp 11024 89
imp 1107 11025
imp 11026 89
imp 11027 89
imp 1106 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11000 11042
imp 10985 11043
imp 10970 11044
all 11045
all 11046
all 11047
* 5248 3785
s 11049
= 3044 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 1148
= 2892 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
imp 8477 1386
all 11064
all 11065
imp 11066 89
imp 3060 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 11063 11076
imp 11077 89
imp 11078 89
imp 11048 11079
imp 11080 89
imp 11081 89
imp 10966 11082
imp 11083 89
imp 11084 89
imp 10951 11085
imp 11086 89
= 297 4117
imp 11088 89
all 11089
imp 11090 89
imp 3111 8387
all 11092
all 11093
imp 11094 3130
imp 11095 89
imp 11096 89
imp 943 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 3153
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 1493 8963
all 11111
all 11112
imp 11113 1528
imp 11114 89
imp 11115 89
imp 943 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 3204
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 3162 11130
imp 362 11131
all 11132
= 3229 3351
imp 11134 89
all 11135
imp 11136 89
= 3241 5248
imp 11138 89
all 11139
imp 11140 89
= 2200 5979
imp 11142 89
all 11143
imp 11144 89
= 59 4117
imp 11146 89
all 11147
imp 11148 89
imp 11149 3266
imp 329 11150
imp 3258 11151
all 11152
* 3287 3344
s 11154
= 1617 11155
imp 11156 89
all 11157
imp 11158 89
* 1 11155
+ 11160 264
= 3351 11161
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11159 11166
imp 11167 89
imp 11168 2235
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
= 3326 3351
imp 11177 89
all 11178
imp 11179 89
imp 11180 3335
imp 11181 89
imp 11182 89
imp 3325 11183
imp 11184 89
* 1582 10765
s 11186
= 1617 11187
imp 11188 89
all 11189
imp 11190 89
v n43
* 1 11187
+ 11193 264
= 11192 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11191 11199
imp 11200 89
imp 11201 3376
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11201 3397
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 3422
imp 11218 89
imp 11219 89
imp 11209 11220
imp 11221 89
imp 11222 89
imp 3343 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11185 11264
imp 11185 89
* 1119 3344
s 11267
= 1617 11268
imp 11269 89
all 11270
imp 11271 89
* 1 11268
+ 11273 264
= 3351 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11272 11279
imp 11280 89
imp 11281 2235
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 3529
imp 11290 89
imp 11266 11291
imp 11292 89
imp 11265 11293
imp 11294 89
imp 11295 3640
imp 11176 11296
imp 3286 11297
imp 3274 11298
imp 11153 11299
imp 11145 11300
imp 2198 11301
imp 3249 11302
imp 11141 11303
imp 3239 11304
imp 11137 11305
imp 3228 11306
imp 11133 11307
imp 11110 11308
imp 3107 11309
imp 3103 11310
imp 11091 11311
imp 11087 11312
imp 2736 11313
imp 2481 11314
imp 1937 11315
all 11316
all 11317
all 11318
all 11319
all 11320
all 11321
all 11322
all 11323
all 11324
all 11325
all 11326
all 11327
* 5 10765
s 11329
+ 11330 1
= 11331 955
imp 11332 89
all 11333
imp 11334 89
+ 960 11329
= 148 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11335 11341
imp 11342 89
imp 928 11343
imp 948 11344
all 11345
all 11346
imp 11347 989
imp 11348 89
imp 11349 89
imp 943 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 1029
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 928 11366
imp 9053 11367
all 11368
all 11369
imp 11370 89
imp 2887 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
= 3344 2952
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 2950 11384
imp 11385 89
= 678 5580
imp 11387 89
all 11388
imp 11389 89
= 4844 2971
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 2969 11395
imp 11396 89
= 4844 2986
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 2984 11402
imp 11403 89
s 9830
= 190 11405
imp 11406 89
all 11407
imp 11408 89
= 1131 9830
imp 11410 89
all 11411
imp 11412 89
imp 11413 1140
imp 11414 89
imp 11415 89
imp 1130 11416
imp 11417 89
imp 11418 1285
imp 11418 89
imp 11420 1336
imp 11421 89
imp 11419 11422
imp 11423 89
imp 928 11424
imp 11409 11425
all 11426
all 11427
imp 11428 89
imp 1107 11429
imp 11430 89
imp 11431 89
imp 1106 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11404 11446
imp 11397 11447
imp 11390 11448
all 11449
all 11450
all 11451
* 5979 1150
s 11453
= 3044 11454
imp 11455 89
all 11456
imp 11457 89
* 1 11454
+ 11459 1148
= 3344 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11458 11465
imp 11466 89
imp 9053 1386
all 11468
all 11469
imp 11470 89
imp 3060 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 11467 11480
imp 11481 89
imp 11482 89
imp 11452 11483
imp 11484 89
imp 11485 89
imp 11386 11486
imp 11487 89
imp 11488 89
imp 11379 11489
imp 11490 89
= 297 4844
imp 11492 89
all 11493
imp 11494 89
imp 3111 8963
all 11496
all 11497
imp 11498 3130
imp 11499 89
imp 11500 89
imp 943 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 3153
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 1493 9529
all 11515
all 11516
imp 11517 1528
imp 11518 89
imp 11519 89
imp 943 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 3204
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
imp 3162 11534
imp 362 11535
all 11536
= 3229 4117
imp 11538 89
all 11539
imp 11540 89
= 3241 5979
imp 11542 89
all 11543
imp 11544 89
= 2200 6663
imp 11546 89
all 11547
imp 11548 89
= 59 4844
imp 11550 89
all 11551
imp 11552 89
imp 11553 3266
imp 329 11554
imp 3258 11555
all 11556
= 4117 3295
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 3293 11562
imp 11563 89
imp 11564 2235
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
= 3326 4117
imp 11573 89
all 11574
imp 11575 89
imp 11576 3335
imp 11577 89
imp 11578 89
imp 3325 11579
imp 11580 89
v n44
= 11582 3353
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 3350 11587
imp 11588 89
imp 11589 3376
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11589 3397
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 3422
imp 11606 89
imp 11607 89
imp 11597 11608
imp 11609 89
imp 11610 89
imp 3343 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11581 11652
imp 11581 89
= 4117 3479
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 3477 11659
imp 11660 89
imp 11661 2235
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 3529
imp 11670 89
imp 11654 11671
imp 11672 89
imp 11653 11673
imp 11674 89
imp 11675 3640
imp 11572 11676
imp 3286 11677
imp 3274 11678
imp 11557 11679
imp 11549 11680
imp 2198 11681
imp 3249 11682
imp 11545 11683
imp 3239 11684
imp 11541 11685
imp 3228 11686
imp 11537 11687
imp 11514 11688
imp 3107 11689
imp 3103 11690
imp 11495 11691
imp 11491 11692
imp 2736 11693
imp 2481 11694
imp 1937 11695
all 11696
all 11697
all 11698
all 11699
all 11700
all 11701
all 11702
all 11703
all 11704
all 11705
all 11706
all 11707
all 11708
* 5 11192
s 11710
+ 11711 1
= 11712 955
imp 11713 89
all 11714
imp 11715 89
+ 960 11710
= 148 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 11716 11722
imp 11723 89
imp 928 11724
imp 948 11725
all 11726
all 11727
imp 11728 989
imp 11729 89
imp 11730 89
imp 943 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 1029
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 928 11747
imp 9619 11748
all 11749
all 11750
imp 11751 89
imp 2887 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
= 678 6293
imp 11761 89
all 11762
imp 11763 89
s 10337
= 190 11765
imp 11766 89
all 11767
imp 11768 89
= 1131 10337
imp 11770 89
all 11771
imp 11772 89
imp 11773 1140
imp 11774 89
imp 11775 89
imp 1130 11776
imp 11777 89
imp 11778 1285
imp 11778 89
imp 11780 1336
imp 11781 89
imp 11779 11782
imp 11783 89
imp 928 11784
imp 11769 11785
all 11786
all 11787
imp 11788 89
imp 1107 11789
imp 11790 89
imp 11791 89
imp 1106 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 2993 11806
imp 2978 11807
imp 11764 11808
all 11809
all 11810
all 11811
* 6663 1150
s 11813
= 3044 11814
imp 11815 89
all 11816
imp 11817 89
* 1 11814
+ 11819 1148
= 1169 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11818 11825
imp 11826 89
imp 9619 1386
all 11828
all 11829
imp 11830 89
imp 3060 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11827 11840
imp 11841 89
imp 11842 89
imp 11812 11843
imp 11844 89
imp 11845 89
imp 2959 11846
imp 11847 89
imp 11848 89
imp 11760 11849
imp 11850 89
= 297 5580
imp 11852 89
all 11853
imp 11854 89
imp 3111 9529
all 11856
all 11857
imp 11858 3130
imp 11859 89
imp 11860 89
imp 943 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11869 3153
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 1493 10060
all 11875
all 11876
imp 11877 1528
imp 11878 89
imp 11879 89
imp 943 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 3204
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 3162 11894
imp 362 11895
all 11896
= 3229 4844
imp 11898 89
all 11899
imp 11900 89
= 3241 6663
imp 11902 89
all 11903
imp 11904 89
= 2200 7332
imp 11906 89
all 11907
imp 11908 89
= 59 5580
imp 11910 89
all 11911
imp 11912 89
imp 11913 3266
imp 329 11914
imp 3258 11915
all 11916
= 3326 4844
imp 11918 89
all 11919
imp 11920 89
imp 11921 3335
imp 11922 89
imp 11923 89
imp 3325 11924
imp 11925 89
imp 11926 3469
imp 11926 89
imp 11928 3531
imp 11929 89
imp 11927 11930
imp 11931 89
imp 11932 3640
imp 3310 11933
imp 3286 11934
imp 3274 11935
imp 11917 11936
imp 11909 11937
imp 2198 11938
imp 3249 11939
imp 11905 11940
imp 3239 11941
imp 11901 11942
imp 3228 11943
imp 11897 11944
imp 11874 11945
imp 3107 11946
imp 3103 11947
imp 11855 11948
imp 11851 11949
imp 2736 11950
imp 2481 11951
imp 1937 11952
all 11953
all 11954
all 11955
all 11956
all 11957
all 11958
all 11959
all 11960
all 11961
all 11962
all 11963
all 11964
all 11965
all 11966
* 5 11582
s 11968
+ 11969 1
= 11970 955
imp 11971 89
all 11972
imp 11973 89
+ 960 11968
= 148 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 928 11982
imp 948 11983
all 11984
all 11985
imp 11986 989
imp 11987 89
imp 11988 89
imp 943 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 1029
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 928 12005
imp 10150 12006
all 12007
all 12008
imp 12009 89
imp 2887 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
s 10765
= 190 12019
imp 12020 89
all 12021
imp 12022 89
= 1131 10765
imp 12024 89
all 12025
imp 12026 89
imp 12027 1140
imp 12028 89
imp 12029 89
imp 1130 12030
imp 12031 89
imp 12032 1285
imp 12032 89
imp 12034 1336
imp 12035 89
imp 12033 12036
imp 12037 89
imp 928 12038
imp 12023 12039
all 12040
all 12041
imp 12042 89
imp 1107 12043
imp 12044 89
imp 12045 89
imp 1106 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 2993 12060
imp 2978 12061
imp 2963 12062
all 12063
all 12064
all 12065
imp 10150 1386
all 12067
all 12068
imp 12069 89
imp 3060 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 3059 12079
imp 12080 89
imp 12081 89
imp 12066 12082
imp 12083 89
imp 12084 89
imp 2959 12085
imp 12086 89
imp 12087 89
imp 12018 12088
imp 12089 89
= 297 6293
imp 12091 89
all 12092
imp 12093 89
imp 3111 10060
all 12095
all 12096
imp 12097 3130
imp 12098 89
imp 12099 89
imp 943 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 3153
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 1493 10488
all 12114
all 12115
imp 12116 1528
imp 12117 89
imp 12118 89
imp 943 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 3204
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 3162 12133
imp 362 12134
all 12135
= 3229 5580
imp 12137 89
all 12138
imp 12139 89
= 2200 7865
imp 12141 89
all 12142
imp 12143 89
= 59 6293
imp 12145 89
all 12146
imp 12147 89
imp 12148 3266
imp 329 12149
imp 3258 12150
all 12151
= 3326 5580
imp 12153 89
all 12154
imp 12155 89
imp 12156 3335
imp 12157 89
imp 12158 89
imp 3325 12159
imp 12160 89
imp 12161 3469
imp 12161 89
imp 12163 3531
imp 12164 89
imp 12162 12165
imp 12166 89
imp 12167 3640
imp 3310 12168
imp 3286 12169
imp 3274 12170
imp 12152 12171
imp 12144 12172
imp 2198 12173
imp 3249 12174
imp 3245 12175
imp 3239 12176
imp 12140 12177
imp 3228 12178
imp 12136 12179
imp 12113 12180
imp 3107 12181
imp 3103 12182
imp 12094 12183
imp 12090 12184
imp 2736 12185
imp 2481 12186
imp 1937 12187
all 12188
all 12189
all 12190
all 12191
all 12192
all 12193
all 12194
all 12195
all 12196
all 12197
all 12198
all 12199
all 12200
all 12201
all 12202
v n45
* 5 12204
s 12205
+ 12206 1
= 12207 955
imp 12208 89
all 12209
imp 12210 89
+ 960 12205
= 148 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12211 12217
imp 12218 89
imp 928 12219
imp 948 12220
all 12221
all 12222
imp 12223 989
imp 12224 89
imp 12225 89
imp 943 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 1029
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 928 12242
imp 2891 12243
all 12244
all 12245
imp 12246 89
imp 2887 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 3082
imp 12256 89
= 297 6972
imp 12258 89
all 12259
imp 12260 89
imp 3111 10488
all 12262
all 12263
imp 12264 3130
imp 12265 89
imp 12266 89
imp 943 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 3153
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 1493 10916
all 12281
all 12282
imp 12283 1528
imp 12284 89
imp 12285 89
imp 943 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 3204
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
imp 3162 12300
imp 362 12301
all 12302
imp 12303 3652
imp 12280 12304
imp 3107 12305
imp 3103 12306
imp 12261 12307
imp 12257 12308
imp 2736 12309
imp 2481 12310
imp 1937 12311
all 12312
all 12313
all 12314
all 12315
all 12316
all 12317
all 12318
all 12319
all 12320
all 12321
all 12322
all 12323
all 12324
all 12325
all 12326
all 12327
hyp
spec 3678 1689 12329
spec 12328 1494 12330
spec 12203 1169 12331
spec 11967 1150 12332
spec 11709 908 12333
spec 11328 1148 12334
spec 10900 1068 12335
spec 10471 1080 12336
spec 10043 1073 12337
spec 9512 944 12338
spec 8946 1058 12339
spec 8370 809 12340
spec 7762 522 12341
spec 7229 148 12342
spec 6560 133 12343
spec 5872 17 12344
spec 5141 5 12345
spec 4400 1 12346
mp 1937 12347 12329
mp 2481 12348 12329
mp 2736 12349 12329
gen 12350
gen 12351
gen 12352
gen 12353
gen 12354
gen 12355
gen 12356
gen 12357
gen 12358
gen 12359
gen 12360
gen 12361
gen 12362
gen 12363
gen 12364
gen 12365
gen 12366
gen 12367
intro 12368
intro 12369
intro 12370
intro 12371
mp 3470 12329 12329
intro 12373
intro 12374
mp 3534 12329 12375
intro 12376
dne 12377
mp 3340 12378 12329
imp 6454 432
imp 7180 6471
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 6477 7151
imp 3876 12386
imp 12387 89
imp 12385 12388
imp 12389 89
imp 12390 89
imp 12380 12391
imp 12392 89
imp 12393 89
imp 7166 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 125
imp 7165 12400
all 12401
all 12402
imp 1801 407
imp 1767 1818
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 1827
imp 12410 89
imp 12411 89
imp 12404 12412
imp 12413 89
imp 12414 89
imp 1721 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 1891
all 12421
all 12422
= 1169 0
imp 12424 407
= 64 1494
imp 12426 89
imp 8280 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12424 89
imp 12433 8290
imp 5338 12434
imp 12435 89
imp 12432 12436
imp 12437 89
imp 12438 89
imp 12425 12439
imp 12440 89
imp 12441 89
imp 8266 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 8319 1818
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 1824 8290
imp 5338 12453
imp 12454 89
imp 12452 12455
imp 12456 89
imp 12457 89
imp 1802 12458
imp 12459 89
imp 12460 89
imp 8305 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 125
imp 12447 12467
all 12468
all 12469
= 1494 0
imp 12471 407
= 64 1689
imp 12473 89
imp 8855 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12471 89
imp 12480 8865
imp 6069 12481
imp 12482 89
imp 12479 12483
imp 12484 89
imp 12485 89
imp 12472 12486
imp 12487 89
imp 12488 89
imp 8841 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12424 432
imp 8894 12427
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12433 8865
imp 6069 12501
imp 12502 89
imp 12500 12503
imp 12504 89
imp 12505 89
imp 12495 12506
imp 12507 89
imp 12508 89
imp 8880 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 125
imp 12494 12515
all 12516
all 12517
= 1689 0
imp 12519 407
= 64 1108
imp 12521 89
imp 9420 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12519 89
imp 12528 9430
imp 6753 12529
imp 12530 89
imp 12527 12531
imp 12532 89
imp 12533 89
imp 12520 12534
imp 12535 89
imp 12536 89
imp 9409 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12471 432
imp 9459 12474
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12480 9430
imp 6753 12549
imp 12550 89
imp 12548 12551
imp 12552 89
imp 12553 89
imp 12543 12554
imp 12555 89
imp 12556 89
imp 9445 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 125
imp 12542 12563
all 12564
all 12565
= 1108 0
imp 12567 407
= 64 1177
imp 12569 89
imp 9950 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12567 89
imp 12576 9960
imp 7422 12577
imp 12578 89
imp 12575 12579
imp 12580 89
imp 12581 89
imp 12568 12582
imp 12583 89
imp 12584 89
imp 9939 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12519 432
imp 9989 12522
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12528 9960
imp 7422 12597
imp 12598 89
imp 12596 12599
imp 12600 89
imp 12601 89
imp 12591 12602
imp 12603 89
imp 12604 89
imp 9975 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 125
imp 12590 12611
all 12612
all 12613
+ 1724 1
= 12615 51
imp 12616 89
all 12617
imp 12618 89
imp 12619 407
= 1177 0
imp 12621 407
imp 4424 1756
imp 12623 89
imp 12624 89
imp 943 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
= 64 949
imp 12634 89
imp 12633 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12621 89
* 1724 1
= 12642 5
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 12641 12647
imp 7955 12648
imp 12649 89
imp 12640 12650
imp 12651 89
imp 12652 89
imp 12622 12653
imp 12654 89
imp 12655 89
imp 12620 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12619 432
imp 12567 432
imp 1428 4421
all 12664
all 12665
imp 12666 1463
imp 12667 89
imp 12668 89
imp 943 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 12570
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12576 12647
imp 7955 12683
imp 12684 89
imp 12682 12685
imp 12686 89
imp 12687 89
imp 12663 12688
imp 12689 89
imp 12690 89
imp 12662 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 125
imp 12661 12697
all 12698
all 12699
+ 2994 1
= 12701 51
imp 12702 89
all 12703
imp 12704 89
imp 12705 407
= 949 0
imp 12707 407
imp 5165 1756
imp 12709 89
imp 12710 89
imp 943 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
= 64 1146
imp 12720 89
imp 12719 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12707 89
* 2994 1
= 12728 5
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12727 12733
imp 8563 12734
imp 12735 89
imp 12726 12736
imp 12737 89
imp 12738 89
imp 12708 12739
imp 12740 89
imp 12741 89
imp 12706 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12705 432
imp 12621 432
imp 1428 5162
all 12750
all 12751
imp 12752 1463
imp 12753 89
imp 12754 89
imp 943 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 12635
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12641 12733
imp 8563 12769
imp 12770 89
imp 12768 12771
imp 12772 89
imp 12773 89
imp 12749 12774
imp 12775 89
imp 12776 89
imp 12748 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 125
imp 12747 12783
all 12784
all 12785
+ 3785 1
= 12787 51
imp 12788 89
all 12789
imp 12790 89
imp 12791 407
= 1146 0
imp 12793 407
imp 5896 1756
imp 12795 89
imp 12796 89
imp 943 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
= 64 1564
imp 12806 89
imp 12805 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12793 89
* 3785 1
= 12814 5
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12813 12819
imp 9139 12820
imp 12821 89
imp 12812 12822
imp 12823 89
imp 12824 89
imp 12794 12825
imp 12826 89
imp 12827 89
imp 12792 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12791 432
imp 12707 432
imp 1428 5893
all 12836
all 12837
imp 12838 1463
imp 12839 89
imp 12840 89
imp 943 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 12721
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12727 12819
imp 9139 12855
imp 12856 89
imp 12854 12857
imp 12858 89
imp 12859 89
imp 12835 12860
imp 12861 89
imp 12862 89
imp 12834 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 125
imp 12833 12869
all 12870
all 12871
imp 12805 1818
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 1824 12819
imp 9139 12878
imp 12879 89
imp 12877 12880
imp 12881 89
imp 12882 89
imp 12404 12883
imp 12884 89
imp 12885 89
imp 12792 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12849 1769
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 1779 12819
imp 9139 12897
imp 12898 89
imp 12896 12899
imp 12900 89
imp 12901 89
imp 4341 12902
imp 12903 89
imp 12904 89
imp 12834 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 125
imp 12891 12911
all 12912
all 12913
imp 12805 1870
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 1876 12819
imp 9139 12920
imp 12921 89
imp 12919 12922
imp 12923 89
imp 12924 89
imp 7127 12925
imp 12926 89
imp 12927 89
imp 12792 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12849 1846
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 1852 12819
imp 9139 12939
imp 12940 89
imp 12938 12941
imp 12942 89
imp 12943 89
imp 3602 12944
imp 12945 89
imp 12946 89
imp 12834 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 125
imp 12933 12953
all 12954
all 12955
imp 12956 89
imp 12914 12957
imp 12958 89
imp 5353 10060
all 12960
all 12961
= 2275 5358
imp 12963 89
all 12964
imp 12965 89
+ 5363 809
= 17 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
imp 12974 89
imp 12962 12975
imp 12976 89
imp 12977 89
imp 943 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 4612 10060
all 12987
all 12988
= 1051 1652
imp 12990 89
all 12991
imp 12992 89
+ 1657 522
= 17 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 89
imp 12989 13002
imp 13003 89
imp 13004 89
imp 943 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 3899 2353
all 13014
all 13015
= 657 3904
imp 13017 89
all 13018
imp 13019 89
+ 3909 148
= 17 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13020 13026
imp 13027 89
imp 13028 89
imp 13016 13029
imp 13030 89
imp 13031 89
imp 943 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 3111 2353
all 13041
all 13042
imp 13043 3130
imp 13044 89
imp 13045 89
imp 943 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
= 5011 148
imp 13055 89
all 13056
imp 13057 89
* 1494 17
= 149 13059
imp 13060 89
all 13061
imp 13062 89
= 4290 133
imp 13064 89
all 13065
imp 13066 89
= 134 3953
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13067 13072
imp 13073 89
imp 13074 89
imp 13063 13075
imp 13076 89
imp 13077 89
imp 13058 13078
imp 13079 89
imp 13054 13080
imp 13040 13081
imp 13013 13082
imp 12986 13083
all 13084
all 13085
all 13086
all 13087
imp 13088 89
imp 3895 13089
imp 13090 89
imp 13091 89
imp 4608 13092
imp 13093 89
imp 2255 10060
all 13095
all 13096
imp 13097 2291
imp 13098 89
imp 13099 89
imp 943 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 2306 10060
all 13109
all 13110
imp 13111 2322
imp 13112 89
imp 13113 89
imp 943 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 2448
imp 13108 13123
all 13124
all 13125
all 13126
all 13127
imp 13128 89
imp 2251 13129
imp 13130 89
imp 13131 89
imp 2247 13132
imp 13133 89
= 1108 1216
= 1689 1217
= 1494 1218
= 1169 1219
= 1150 1220
= 908 1221
imp 13140 89
imp 13139 13141
imp 13142 89
imp 13143 89
imp 13138 13144
imp 13145 89
imp 13146 89
imp 13137 13147
imp 13148 89
imp 13149 89
imp 13136 13150
imp 13151 89
imp 13152 89
imp 13135 13153
imp 13154 89
+ 2892 1
= 13156 51
imp 13157 89
all 13158
imp 13159 89
imp 13160 407
imp 6580 1756
imp 13162 89
imp 13163 89
imp 943 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 2645
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
* 2892 1
= 13178 5
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 2651 13183
imp 9705 13184
imp 13185 89
imp 13177 13186
imp 13187 89
imp 13188 89
imp 2846 13189
imp 13190 89
imp 13191 89
imp 13161 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13160 432
imp 12793 432
imp 1428 6577
all 13200
all 13201
imp 13202 1463
imp 13203 89
imp 13204 89
imp 943 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 12807
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 12813 13183
imp 9705 13219
imp 13220 89
imp 13218 13221
imp 13222 89
imp 13223 89
imp 13199 13224
imp 13225 89
imp 13226 89
imp 13198 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 125
imp 13197 13233
all 13234
all 13235
refl 1108
law 13237
subst 8564 1108 1216 12329 13238
* 1169 944
= 13240 0
imp 13241 407
* 1494 1073
= 64 13243
imp 13244 89
imp 13172 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13241 89
imp 13251 13183
imp 9705 13252
imp 13253 89
imp 13250 13254
imp 13255 89
imp 13256 89
imp 13242 13257
imp 13258 89
imp 13259 89
imp 13161 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13213 2645
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 13186
imp 13271 89
imp 13272 89
imp 2643 13273
imp 13274 89
imp 13275 89
imp 13198 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 125
imp 13265 13282
all 13283
all 13284
refl 1689
law 13286
subst 7956 1689 1217 12329 13287
* 522 1080
* 1068 809
= 1 13290
* 1 1068
= 3234 13292
spec 66 1080 12329
spec 13293 522 13294
refl 1217
law 13296
subst 13291 1217 13289 13295 13297
imp 12805 1846
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 12941
imp 13304 89
imp 13305 89
imp 1844 13306
imp 13307 89
imp 13308 89
imp 12792 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 12849 1870
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 12922
imp 13320 89
imp 13321 89
imp 1868 13322
imp 13323 89
imp 13324 89
imp 12834 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 125
imp 13314 13331
all 13332
all 13333
= 1 1591
imp 307 13335
imp 8074 13336
all 13337
imp 13338 89
imp 7422 13339
imp 13340 89
= 1 1724
imp 307 13342
imp 8677 13343
all 13344
imp 13345 89
imp 7955 13346
imp 13347 89
imp 13172 12427
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 12433 13183
imp 9705 13354
imp 13355 89
imp 13353 13356
imp 13357 89
imp 13358 89
imp 12425 13359
imp 13360 89
imp 13361 89
imp 13161 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13213 4310
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 4320 13183
imp 9705 13373
imp 13374 89
imp 13372 13375
imp 13376 89
imp 13377 89
imp 5081 13378
imp 13379 89
imp 13380 89
imp 13198 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13386 125
imp 13367 13387
all 13388
all 13389
imp 13172 1769
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 1779 13183
imp 9705 13396
imp 13397 89
imp 13395 13398
imp 13399 89
imp 13400 89
imp 1723 13401
imp 13402 89
imp 13403 89
imp 13161 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 13282
all 13410
all 13411
* 1073 133
= 13413 0
imp 13414 432
* 1080 148
= 64 13416
imp 13417 89
imp 13213 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13414 89
imp 13424 13183
imp 9705 13425
imp 13426 89
imp 13423 13427
imp 13428 89
imp 13429 89
imp 13415 13430
imp 13431 89
imp 13432 89
imp 13198 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 125
imp 13265 13439
all 13440
all 13441
imp 13412 13442
imp 13390 13443
imp 362 13444
imp 2198 13445
imp 2247 13446
imp 1577 13447
imp 13348 13448
imp 2736 13449
= 1 2994
imp 307 13451
imp 9246 13452
all 13453
imp 13454 89
imp 8563 13455
imp 13456 89
+ 3344 1
= 13458 51
imp 13459 89
all 13460
imp 13461 89
imp 13462 407
imp 7249 1756
imp 13464 89
imp 13465 89
imp 943 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 12474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
* 3344 1
= 13480 5
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 12480 13485
imp 10236 13486
imp 13487 89
imp 13479 13488
imp 13489 89
imp 13490 89
imp 12472 13491
imp 13492 89
imp 13493 89
imp 13463 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13462 432
imp 1428 7246
all 13501
all 13502
imp 13503 1463
imp 13504 89
imp 13505 89
imp 943 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 2594
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 2600 13485
imp 10236 13520
imp 13521 89
imp 13519 13522
imp 13523 89
imp 13524 89
imp 2578 13525
imp 13526 89
imp 13527 89
imp 13500 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 125
imp 13499 13534
all 13535
all 13536
imp 13474 4310
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 4320 13485
imp 10236 13543
imp 13544 89
imp 13542 13545
imp 13546 89
imp 13547 89
imp 4297 13548
imp 13549 89
imp 13550 89
imp 13463 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13514 2645
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 2651 13485
imp 10236 13562
imp 13563 89
imp 13561 13564
imp 13565 89
imp 13566 89
imp 2643 13567
imp 13568 89
imp 13569 89
imp 13500 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 125
imp 13556 13576
all 13577
all 13578
= 13243 0
imp 13580 407
* 1689 1080
= 64 13582
imp 13583 89
imp 13474 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13580 89
imp 13590 13485
imp 10236 13591
imp 13592 89
imp 13589 13593
imp 13594 89
imp 13595 89
imp 13581 13596
imp 13597 89
imp 13598 89
imp 13463 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13514 2700
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 2706 13485
imp 10236 13610
imp 13611 89
imp 13609 13612
imp 13613 89
imp 13614 89
imp 2697 13615
imp 13616 89
imp 13617 89
imp 13500 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 125
imp 13604 13624
all 13625
all 13626
imp 13579 13627
imp 13537 13628
imp 362 13629
imp 437 13630
imp 2198 13631
imp 6084 13632
imp 13457 13633
imp 2736 13634
all 13635
= 1 3785
imp 307 13637
imp 9787 13638
all 13639
imp 13640 89
imp 9139 13641
imp 13642 89
+ 3351 1
= 13644 51
imp 13645 89
all 13646
imp 13647 89
imp 13648 407
imp 7782 1756
imp 13650 89
imp 13651 89
imp 943 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 12522
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
* 3351 1
= 13666 5
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 12528 13671
imp 10664 13672
imp 13673 89
imp 13665 13674
imp 13675 89
imp 13676 89
imp 12520 13677
imp 13678 89
imp 13679 89
imp 13649 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13648 432
imp 1428 7779
all 13687
all 13688
imp 13689 1463
imp 13690 89
imp 13691 89
imp 943 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 13700 2594
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 2600 13671
imp 10664 13706
imp 13707 89
imp 13705 13708
imp 13709 89
imp 13710 89
imp 2578 13711
imp 13712 89
imp 13713 89
imp 13686 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 125
imp 13685 13720
all 13721
all 13722
imp 13660 2622
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 2628 13671
imp 10664 13729
imp 13730 89
imp 13728 13731
imp 13732 89
imp 13733 89
imp 2620 13734
imp 13735 89
imp 13736 89
imp 13649 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13700 2645
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 2651 13671
imp 10664 13748
imp 13749 89
imp 13747 13750
imp 13751 89
imp 13752 89
imp 2643 13753
imp 13754 89
imp 13755 89
imp 13686 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 125
imp 13742 13762
all 13763
all 13764
* 1689 522
= 13766 0
imp 13767 407
* 1108 809
= 64 13769
imp 13770 89
imp 13660 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13767 89
imp 13777 13671
imp 10664 13778
imp 13779 89
imp 13776 13780
imp 13781 89
imp 13782 89
imp 13768 13783
imp 13784 89
imp 13785 89
imp 13649 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13700 2700
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 2706 13671
imp 10664 13797
imp 13798 89
imp 13796 13799
imp 13800 89
imp 13801 89
imp 2697 13802
imp 13803 89
imp 13804 89
imp 13686 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 125
imp 13791 13811
all 13812
all 13813
imp 13765 13814
imp 13723 13815
imp 362 13816
imp 437 13817
imp 413 13818
imp 6768 13819
imp 13643 13820
imp 2736 13821
all 13822
all 13823
= 1 2892
imp 307 13825
imp 10294 13826
all 13827
imp 13828 89
imp 9705 13829
imp 13830 89
+ 4117 1
= 13832 51
imp 13833 89
all 13834
imp 13835 89
imp 13836 407
imp 8390 1756
imp 13838 89
imp 13839 89
imp 943 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 2545
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
* 4117 1
= 13854 5
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 2555 13859
imp 11091 13860
imp 13861 89
imp 13853 13862
imp 13863 89
imp 13864 89
imp 2513 13865
imp 13866 89
imp 13867 89
imp 13837 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13836 432
imp 1428 8387
all 13875
all 13876
imp 13877 1463
imp 13878 89
imp 13879 89
imp 943 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 2594
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 2600 13859
imp 11091 13894
imp 13895 89
imp 13893 13896
imp 13897 89
imp 13898 89
imp 2578 13899
imp 13900 89
imp 13901 89
imp 13874 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 125
imp 13873 13908
all 13909
all 13910
imp 13848 2622
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 2628 13859
imp 11091 13917
imp 13918 89
imp 13916 13919
imp 13920 89
imp 13921 89
imp 2620 13922
imp 13923 89
imp 13924 89
imp 13837 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13888 2645
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 2651 13859
imp 11091 13936
imp 13937 89
imp 13935 13938
imp 13939 89
imp 13940 89
imp 2643 13941
imp 13942 89
imp 13943 89
imp 13874 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 125
imp 13930 13950
all 13951
all 13952
imp 13848 2675
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 2681 13859
imp 11091 13959
imp 13960 89
imp 13958 13961
imp 13962 89
imp 13963 89
imp 2672 13964
imp 13965 89
imp 13966 89
imp 13837 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13888 2700
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 2706 13859
imp 11091 13978
imp 13979 89
imp 13977 13980
imp 13981 89
imp 13982 89
imp 2697 13983
imp 13984 89
imp 13985 89
imp 13874 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 125
imp 13972 13992
all 13993
all 13994
imp 13953 13995
imp 13911 13996
imp 362 13997
imp 437 13998
imp 413 13999
imp 737 14000
imp 13831 14001
imp 2736 14002
all 14003
all 14004
all 14005
spec 2741 1581 12329
spec 14006 1068 14007
spec 13824 148 14008
spec 13636 522 14009
spec 13450 1080 14010
mp 2736 14011 12329
mp 13341 14012 12329
mp 4608 14013 12329
mp 2251 14014 12329
mp 2247 14015 12329
mp 3895 14016 12329
mp 12914 14017 12329
imp 13172 1818
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 1824 13183
imp 9705 14024
imp 14025 89
imp 14023 14026
imp 14027 89
imp 14028 89
imp 12404 14029
imp 14030 89
imp 14031 89
imp 13161 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 13282
all 14038
all 14039
imp 13213 1818
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 14026
imp 14046 89
imp 14047 89
imp 1802 14048
imp 14049 89
imp 14050 89
imp 13198 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 125
imp 13197 14057
all 14058
all 14059
imp 14040 14060
imp 13474 2594
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 13522
imp 14067 89
imp 14068 89
imp 2749 14069
imp 14070 89
imp 14071 89
imp 13463 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 13576
all 14078
all 14079
imp 13474 2645
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 13564
imp 14086 89
imp 14087 89
imp 2846 14088
imp 14089 89
imp 14090 89
imp 13463 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 13534
all 14097
all 14098
imp 14080 14099
all 14100
spec 2885 1581 12329
spec 14101 1080 14102
spec 14061 148 14103
mp 12956 14104 12329
mp 13334 14018 14105
subst 13285 13289 1217 13298 14106
subst 13285 1217 1689 13288 14107
subst 13236 1216 1108 13239 14108
intro 14109
mp 13140 12329 12329
intro 14111
intro 14112
mp 13142 12329 14113
intro 14114
dne 14115
mp 13140 14110 14116
intro 14117
mp 13139 12329 12329
intro 14119
intro 14120
mp 13142 12329 14121
intro 14122
dne 14123
mp 13139 14118 14124
intro 14125
mp 13143 12329 12329
intro 14127
intro 14128
mp 13145 12329 14129
intro 14130
dne 14131
mp 13143 14126 14132
intro 14133
mp 13138 12329 12329
intro 14135
intro 14136
mp 13145 12329 14137
intro 14138
dne 14139
mp 13138 14134 14140
intro 14141
mp 13146 12329 12329
intro 14143
intro 14144
mp 13148 12329 14145
intro 14146
dne 14147
mp 13146 14142 14148
intro 14149
mp 13137 12329 12329
intro 14151
intro 14152
mp 13148 12329 14153
intro 14154
dne 14155
mp 13137 14150 14156
intro 14157
mp 13149 12329 12329
intro 14159
intro 14160
mp 13151 12329 14161
intro 14162
dne 14163
mp 13149 14158 14164
intro 14165
mp 13136 12329 12329
intro 14167
intro 14168
mp 13151 12329 14169
intro 14170
dne 14171
mp 13136 14166 14172
intro 14173
mp 13152 12329 12329
intro 14175
intro 14176
mp 13154 12329 14177
intro 14178
dne 14179
mp 13152 14174 14180
intro 14181
mp 13135 12329 12329
intro 14183
intro 14184
mp 13154 12329 14185
intro 14186
dne 14187
mp 13135 14182 14188
intro 14189
= 3417 1233
imp 14191 89
imp 13135 14192
imp 14193 89
= 3414 1230
imp 14195 89
imp 13136 14196
imp 14197 89
= 3411 1227
imp 14199 89
imp 13137 14200
imp 14201 89
= 3408 1224
imp 14203 89
imp 13138 14204
imp 14205 89
mp 13140 14119 12329
intro 14207
intro 14208
mp 13140 14209 14116
intro 14210
mp 13139 14211 14124
intro 14212
+ 1169 1150
* 14214 14214
+ 14215 1169
+ 944 5
+ 14217 1
* 14218 14218
+ 14219 14217
= 14216 14220
= 1169 14217
= 1150 1
imp 14223 89
imp 14222 14224
imp 14225 89
imp 14221 14226
+ 1494 1169
* 14228 14228
+ 14229 1494
= 14230 278
= 1494 5
= 1169 1
imp 14233 89
imp 14232 14234
imp 14235 89
imp 14231 14236
all 14237
+ 1689 17
* 14239 14239
+ 14240 1689
= 14241 278
= 1689 5
imp 14243 288
imp 14244 89
imp 14242 14245
all 14246
all 14247
spec 294 1150 12329
spec 14248 908 14249
spec 14238 1220 14250
spec 14227 1221 14251
mp 14203 14252 12329
mp 13143 14213 14253
mp 13143 14135 14254
intro 14255
intro 14256
mp 14203 12329 12329
intro 14258
intro 14259
mp 14205 12329 14260
intro 14261
dne 14262
mp 14203 14257 14263
intro 14264
mp 14205 12329 14137
intro 14266
dne 14267
mp 13138 14265 14268
intro 14269
+ 1494 14216
* 14271 14271
+ 14272 1494
+ 1073 148
+ 14274 1
* 14275 14275
+ 14276 14274
= 14273 14277
= 1494 14274
= 14216 1
imp 14280 89
imp 14279 14281
imp 14282 89
imp 14278 14283
+ 1689 14230
* 14285 14285
+ 14286 1689
= 14287 278
= 14230 1
imp 14289 89
imp 14243 14290
imp 14291 89
imp 14288 14292
all 14293
+ 1108 17
* 14295 14295
+ 14296 1108
= 14297 278
= 1108 5
imp 14299 288
imp 14300 89
imp 14298 14301
all 14302
all 14303
spec 294 1169 12329
spec 14304 3408 14305
spec 14294 1219 14306
spec 14284 1224 14307
mp 14199 14308 12329
mp 14206 14270 14309
mp 13146 14151 14310
intro 14311
intro 14312
mp 14199 12329 12329
intro 14314
intro 14315
mp 14201 12329 14316
intro 14317
dne 14318
mp 14199 14313 14319
intro 14320
mp 14201 12329 14153
intro 14322
dne 14323
mp 13137 14321 14324
intro 14325
+ 1689 14273
* 14327 14327
+ 14328 1689
+ 1080 133
+ 14330 1
* 14331 14331
+ 14332 14330
= 14329 14333
= 1689 14330
= 14273 1
imp 14336 89
imp 14335 14337
imp 14338 89
imp 14334 14339
+ 1108 14287
* 14341 14341
+ 14342 1108
= 14343 278
= 14287 1
imp 14345 89
imp 14299 14346
imp 14347 89
imp 14344 14348
all 14349
+ 1177 17
* 14351 14351
+ 14352 1177
= 14353 278
= 1177 5
imp 14355 288
imp 14356 89
imp 14354 14357
all 14358
all 14359
spec 294 1494 12329
spec 14360 3411 14361
spec 14350 1218 14362
spec 14340 1227 14363
mp 14195 14364 12329
mp 14202 14326 14365
mp 13149 14167 14366
intro 14367
intro 14368
mp 14195 12329 12329
intro 14370
intro 14371
mp 14197 12329 14372
intro 14373
dne 14374
mp 14195 14369 14375
intro 14376
mp 14197 12329 14169
intro 14378
dne 14379
mp 13136 14377 14380
intro 14381
+ 1108 14329
* 14383 14383
+ 14384 1108
+ 13290 1
* 14386 14386
+ 14387 13290
= 14385 14388
= 1108 13290
= 14329 1
imp 14391 89
imp 14390 14392
imp 14393 89
imp 14389 14394
+ 1177 14343
* 14396 14396
+ 14397 1177
= 14398 278
= 14343 1
imp 14400 89
imp 14355 14401
imp 14402 89
imp 14399 14403
all 14404
+ 949 17
* 14406 14406
+ 14407 949
= 14408 278
= 949 5
imp 14410 288
imp 14411 89
imp 14409 14412
all 14413
all 14414
spec 294 1689 12329
spec 14415 3414 14416
spec 14405 1217 14417
spec 14395 1230 14418
mp 14191 14419 12329
mp 14198 14382 14420
mp 13152 14183 14421
intro 14422
intro 14423
mp 14191 12329 12329
intro 14425
intro 14426
mp 14193 12329 14427
intro 14428
dne 14429
mp 14191 14424 14430
intro 14431
mp 14193 12329 14185
intro 14433
dne 14434
mp 13135 14432 14435
intro 14436
+ 1177 14385
* 14438 14438
+ 14439 1177
* 1148 522
+ 14441 1
* 14442 14442
+ 14443 14441
= 14440 14444
= 1177 14441
= 14385 1
imp 14447 89
imp 14446 14448
imp 14449 89
imp 14445 14450
+ 949 14398
* 14452 14452
+ 14453 949
= 14454 278
= 14398 1
imp 14456 89
imp 14410 14457
imp 14458 89
imp 14455 14459
all 14460
+ 1146 17
* 14462 14462
+ 14463 1146
= 14464 278
= 1146 5
imp 14466 288
imp 14467 89
imp 14465 14468
all 14469
all 14470
spec 294 1108 12329
spec 14471 3417 14472
spec 14461 1216 14473
spec 14451 1233 14474
mp 3421 14475 12329
mp 14194 14437 14476
mp 13155 14190 14477
intro 14478
mp 13128 12329 12329
intro 14480
intro 14481
mp 13130 12329 14482
intro 14483
dne 14484
mp 13128 14479 14485
intro 14486
mp 2251 12329 12329
intro 14488
intro 14489
mp 13130 12329 14490
intro 14491
dne 14492
mp 2251 14487 14493
intro 14494
mp 13131 12329 12329
intro 14496
intro 14497
mp 13133 12329 14498
intro 14499
dne 14500
mp 13131 14495 14501
intro 14502
mp 2247 12329 12329
intro 14504
intro 14505
mp 13133 12329 14506
intro 14507
dne 14508
mp 2247 14503 14509
intro 14510
= 2944 5979
imp 14512 89
all 14513
imp 14514 89
= 8423 5248
imp 14516 89
all 14517
imp 14518 89
= 8999 5979
imp 14520 89
all 14521
imp 14522 89
= 1563 6663
imp 14524 89
all 14525
imp 14526 89
= 4077 5358
imp 14528 89
all 14529
imp 14530 89
+ 5363 4075
= 17 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
imp 14539 89
imp 4126 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
= 190 908
imp 14549 89
all 14550
imp 14551 89
imp 14552 10488
all 14553
all 14554
= 2275 4782
imp 14556 89
all 14557
imp 14558 89
+ 4787 809
= 17 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14559 14565
imp 14566 89
imp 14567 89
imp 14555 14568
imp 14569 89
imp 14570 89
imp 943 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 2255 10488
all 14580
all 14581
= 1051 2277
imp 14583 89
all 14584
imp 14585 89
+ 2282 522
= 17 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14586 14592
imp 14593 89
imp 14594 89
imp 14582 14595
imp 14596 89
imp 14597 89
imp 943 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 2306 2353
all 14607
all 14608
= 657 2221
imp 14610 89
all 14611
imp 14612 89
+ 2226 148
= 17 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14613 14619
imp 14620 89
imp 14621 89
imp 14609 14622
imp 14623 89
imp 14624 89
imp 943 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
= 4713 148
imp 14634 89
all 14635
imp 14636 89
* 1068 17
= 149 14638
imp 14639 89
all 14640
imp 14641 89
= 2418 133
imp 14643 89
all 14644
imp 14645 89
* 1080 5
= 134 14647
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
imp 14654 89
imp 14642 14655
imp 14656 89
imp 14657 89
imp 14637 14658
imp 14659 89
imp 2417 14660
imp 14633 14661
imp 14606 14662
imp 14579 14663
all 14664
all 14665
all 14666
all 14667
imp 14668 89
imp 2247 14669
imp 14670 89
imp 14671 89
imp 2198 14672
imp 14673 89
imp 14548 14674
imp 14527 14675
imp 6084 14676
imp 14523 14677
= 9565 6663
imp 14679 89
all 14680
imp 14681 89
= 4457 7332
imp 14683 89
all 14684
imp 14685 89
= 4780 6093
imp 14687 89
all 14688
imp 14689 89
+ 6098 4778
= 17 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 14690 14696
imp 14697 89
imp 14698 89
imp 4853 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
= 190 1150
imp 14708 89
all 14709
imp 14710 89
imp 14711 10916
all 14712
all 14713
= 2275 5519
imp 14715 89
all 14716
imp 14717 89
+ 5524 809
= 17 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14718 14724
imp 14725 89
imp 14726 89
imp 14714 14727
imp 14728 89
imp 14729 89
imp 943 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14552 10916
all 14739
all 14740
= 1051 4782
imp 14742 89
all 14743
imp 14744 89
+ 4787 522
= 17 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14745 14751
imp 14752 89
imp 14753 89
imp 14741 14754
imp 14755 89
imp 14756 89
imp 943 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
= 5458 148
imp 14766 89
all 14767
imp 14768 89
* 1148 17
= 149 14770
imp 14771 89
all 14772
imp 14773 89
= 4713 133
imp 14775 89
all 14776
imp 14777 89
* 1068 5
= 134 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14778 14784
imp 14785 89
imp 14786 89
imp 14774 14787
imp 14788 89
imp 14789 89
imp 14769 14790
imp 14791 89
imp 2417 14792
imp 2383 14793
imp 14765 14794
imp 14738 14795
all 14796
all 14797
all 14798
all 14799
imp 14800 89
imp 2198 14801
imp 14802 89
imp 14803 89
imp 4008 14804
imp 14805 89
imp 14707 14806
imp 14686 14807
imp 6768 14808
imp 14682 14809
all 14810
= 10096 7332
imp 14812 89
all 14813
imp 14814 89
= 5198 7865
imp 14816 89
all 14817
imp 14818 89
= 5517 6777
imp 14820 89
all 14821
imp 14822 89
+ 6782 5515
= 17 14824
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
imp 14823 14829
imp 14830 89
imp 14831 89
imp 5589 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 3111 11344
all 14841
all 14842
= 2275 3116
imp 14844 89
all 14845
imp 14846 89
+ 3121 809
= 17 14848
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 14847 14853
imp 14854 89
imp 14855 89
imp 14843 14856
imp 14857 89
imp 14858 89
imp 943 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 2306 11344
all 14868
all 14869
imp 14870 2322
imp 14871 89
imp 14872 89
imp 943 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
= 6177 148
imp 14882 89
all 14883
imp 14884 89
* 908 17
= 149 14886
imp 14887 89
all 14888
imp 14889 89
= 5458 133
imp 14891 89
all 14892
imp 14893 89
* 1148 5
= 134 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14894 14900
imp 14901 89
imp 14902 89
imp 14890 14903
imp 14904 89
imp 14905 89
imp 14885 14906
imp 14907 89
imp 2417 14908
imp 2383 14909
imp 14881 14910
imp 14867 14911
all 14912
all 14913
all 14914
all 14915
imp 14916 89
imp 4008 14917
imp 14918 89
imp 14919 89
imp 4721 14920
imp 14921 89
imp 14840 14922
imp 14819 14923
imp 7433 14924
imp 14815 14925
all 14926
all 14927
= 10524 7865
imp 14929 89
all 14930
imp 14931 89
= 5929 8473
imp 14933 89
all 14934
imp 14935 89
= 6233 7442
imp 14937 89
all 14938
imp 14939 89
+ 7447 6231
= 17 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14940 14946
imp 14947 89
imp 14948 89
imp 6302 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 2255 11725
all 14958
all 14959
imp 14960 2291
imp 14961 89
imp 14962 89
imp 943 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 2306 11725
all 14972
all 14973
imp 14974 2322
imp 14975 89
imp 14976 89
imp 943 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
= 3537 148
imp 14986 89
all 14987
imp 14988 89
* 1150 17
= 149 14990
imp 14991 89
all 14992
imp 14993 89
= 6177 133
imp 14995 89
all 14996
imp 14997 89
= 134 3142
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14998 15003
imp 15004 89
imp 15005 89
imp 14994 15006
imp 15007 89
imp 15008 89
imp 14989 15009
imp 15010 89
imp 2417 15011
imp 2383 15012
imp 14985 15013
imp 14971 15014
all 15015
all 15016
all 15017
all 15018
imp 15019 89
imp 4721 15020
imp 15021 89
imp 15022 89
imp 3107 15023
imp 15024 89
imp 14957 15025
imp 14936 15026
imp 7966 15027
imp 14932 15028
all 15029
all 15030
all 15031
+ 2995 1
= 15033 8473
imp 15034 89
all 15035
imp 15036 89
= 6613 9049
imp 15038 89
all 15039
imp 15040 89
= 6912 7975
imp 15042 89
all 15043
imp 15044 89
+ 7980 6910
= 17 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15045 15051
imp 15052 89
imp 15053 89
imp 6981 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 2255 11983
all 15063
all 15064
imp 15065 2291
imp 15066 89
imp 15067 89
imp 943 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 2306 11983
all 15077
all 15078
imp 15079 2322
imp 15080 89
imp 15081 89
imp 943 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
= 4290 148
imp 15091 89
all 15092
imp 15093 89
* 1169 17
= 149 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 2441
imp 15100 89
imp 15101 89
imp 15094 15102
imp 15103 89
imp 2417 15104
imp 2383 15105
imp 15090 15106
imp 15076 15107
all 15108
all 15109
all 15110
all 15111
imp 15112 89
imp 2251 15113
imp 15114 89
imp 15115 89
imp 3895 15116
imp 15117 89
imp 15062 15118
imp 15041 15119
imp 8574 15120
imp 15037 15121
all 15122
all 15123
all 15124
all 15125
+ 3786 1
= 15127 9049
imp 15128 89
all 15129
imp 15130 89
= 7282 9615
imp 15132 89
all 15133
imp 15134 89
= 1688 8583
imp 15136 89
all 15137
imp 15138 89
+ 8588 1686
= 17 15140
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 15139 15145
imp 15146 89
imp 15147 89
imp 7619 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 2255 12220
all 15157
all 15158
imp 15159 2291
imp 15160 89
imp 15161 89
imp 943 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 2306 12220
all 15171
all 15172
imp 15173 2322
imp 15174 89
imp 15175 89
imp 943 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 2448
imp 15170 15185
all 15186
all 15187
all 15188
all 15189
imp 15190 89
imp 2251 15191
imp 15192 89
imp 15193 89
imp 2247 15194
imp 15195 89
imp 15156 15196
imp 15135 15197
imp 9150 15198
imp 15131 15199
all 15200
all 15201
all 15202
all 15203
all 15204
+ 4507 1
= 15206 9615
imp 15207 89
all 15208
imp 15209 89
= 2200 10146
imp 15211 89
all 15212
imp 15213 89
imp 8165 2235
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
v n46
* 5 15223
s 15224
+ 15225 1
= 15226 955
imp 15227 89
all 15228
imp 15229 89
+ 960 15224
= 148 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15230 15236
imp 15237 89
imp 928 15238
imp 2255 15239
all 15240
all 15241
imp 15242 2291
imp 15243 89
imp 15244 89
imp 943 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 2306 15239
all 15254
all 15255
imp 15256 2322
imp 15257 89
imp 15258 89
imp 943 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 2448
imp 15253 15268
all 15269
all 15270
all 15271
all 15272
imp 15273 89
imp 2251 15274
imp 15275 89
imp 15276 89
imp 2247 15277
imp 15278 89
imp 15222 15279
imp 15214 15280
imp 2198 15281
imp 15210 15282
all 15283
all 15284
all 15285
all 15286
all 15287
all 15288
= 2190 10146
imp 15290 89
all 15291
imp 15292 89
= 2200 10574
imp 15294 89
all 15295
imp 15296 89
* 1119 8156
s 15298
= 1617 15299
imp 15300 89
all 15301
imp 15302 89
* 1 15299
+ 15304 264
= 8731 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15303 15310
imp 15311 89
imp 15312 2235
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
v n47
* 5 15321
s 15322
+ 15323 1
= 15324 955
imp 15325 89
all 15326
imp 15327 89
+ 960 15322
= 148 15329
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 15328 15334
imp 15335 89
imp 928 15336
imp 2255 15337
all 15338
all 15339
imp 15340 2291
imp 15341 89
imp 15342 89
imp 943 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 2306 15337
all 15352
all 15353
imp 15354 2322
imp 15355 89
imp 15356 89
imp 943 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 2448
imp 15351 15366
all 15367
all 15368
all 15369
all 15370
imp 15371 89
imp 2251 15372
imp 15373 89
imp 15374 89
imp 2247 15375
imp 15376 89
imp 15320 15377
imp 15297 15378
imp 2198 15379
imp 15293 15380
all 15381
all 15382
all 15383
all 15384
all 15385
all 15386
all 15387
= 3785 278
imp 15389 10943
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
= 15033 10953
imp 15398 89
all 15399
imp 15400 89
+ 10958 2994
= 2892 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
= 10524 11050
imp 15410 89
all 15411
imp 15412 89
+ 11055 1724
= 2892 15414
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15413 15419
imp 15420 89
imp 10472 11067
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 15421 15430
imp 15431 89
imp 15432 89
imp 11048 15433
imp 15434 89
imp 15435 89
imp 15409 15436
imp 15437 89
imp 15438 89
imp 15397 15439
imp 15440 89
= 2892 278
imp 15442 11371
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
* 51 2892
s 15451
= 15127 15452
imp 15453 89
all 15454
imp 15455 89
* 1 15452
+ 15457 3785
= 3344 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15456 15463
imp 15464 89
* 370 4117
s 15466
= 190 15467
imp 15468 89
all 15469
imp 15470 89
* 1 15467
+ 15472 17
= 4844 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15471 15478
imp 15479 89
* 1090 4117
s 15481
= 7 15482
imp 15483 89
all 15484
imp 15485 89
* 1 15482
+ 15487 5
= 4844 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15486 15493
imp 15494 89
imp 15495 11446
imp 15480 15496
imp 11390 15497
all 15498
all 15499
all 15500
* 5979 2892
s 15502
= 7 15503
imp 15504 89
all 15505
imp 15506 89
* 1 15503
+ 15508 5
= 3344 15509
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 15507 15514
imp 15515 89
imp 2161 11471
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 15516 15525
imp 15526 89
imp 15527 89
imp 15501 15528
imp 15529 89
imp 15530 89
imp 15465 15531
imp 15532 89
imp 15533 89
imp 15450 15534
imp 15535 89
= 2190 10574
imp 15537 89
all 15538
imp 15539 89
= 2200 11001
imp 15541 89
all 15542
imp 15543 89
* 1119 8731
s 15545
= 1617 15546
imp 15547 89
all 15548
imp 15549 89
* 1 15546
+ 15551 264
= 9300 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15550 15557
imp 15558 89
imp 15559 2235
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
v n48
* 5 15568
s 15569
+ 15570 1
= 15571 955
imp 15572 89
all 15573
imp 15574 89
+ 960 15569
= 148 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15575 15581
imp 15582 89
imp 928 15583
imp 2255 15584
all 15585
all 15586
imp 15587 2291
imp 15588 89
imp 15589 89
imp 943 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 2306 15584
all 15599
all 15600
imp 15601 2322
imp 15602 89
imp 15603 89
imp 943 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 15612 2448
imp 15598 15613
all 15614
all 15615
all 15616
all 15617
imp 15618 89
imp 2251 15619
imp 15620 89
imp 15621 89
imp 2247 15622
imp 15623 89
imp 15567 15624
imp 15544 15625
imp 2198 15626
imp 15540 15627
all 15628
all 15629
all 15630
all 15631
all 15632
all 15633
all 15634
all 15635
imp 11495 15636
imp 15536 15637
imp 2481 15638
imp 1994 11752
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
* 51 3344
s 15648
= 190 15649
imp 15650 89
all 15651
imp 15652 89
* 1 15649
+ 15654 17
= 3351 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15653 15660
imp 15661 89
* 370 4844
s 15663
= 190 15664
imp 15665 89
all 15666
imp 15667 89
* 1 15664
+ 15669 17
= 5580 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15668 15675
imp 15676 89
* 1090 4844
s 15678
= 7 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 5
= 5580 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
imp 15692 11806
imp 15677 15693
imp 11764 15694
all 15695
all 15696
all 15697
* 6663 3344
s 15699
= 7 15700
imp 15701 89
all 15702
imp 15703 89
* 1 15700
+ 15705 5
= 3351 15706
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 15704 15711
imp 15712 89
imp 2161 11831
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15713 15722
imp 15723 89
imp 15724 89
imp 15698 15725
imp 15726 89
imp 15727 89
imp 15662 15728
imp 15729 89
imp 15730 89
imp 15647 15731
imp 15732 89
= 2190 11001
imp 15734 89
all 15735
imp 15736 89
= 2200 11405
imp 15738 89
all 15739
imp 15740 89
* 1119 9300
s 15742
= 1617 15743
imp 15744 89
all 15745
imp 15746 89
* 1 15743
+ 15748 264
= 9830 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15747 15754
imp 15755 89
imp 15756 2235
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
v n49
* 5 15765
s 15766
+ 15767 1
= 15768 955
imp 15769 89
all 15770
imp 15771 89
+ 960 15766
= 148 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15772 15778
imp 15779 89
imp 928 15780
imp 2255 15781
all 15782
all 15783
imp 15784 2291
imp 15785 89
imp 15786 89
imp 943 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 2306 15781
all 15796
all 15797
imp 15798 2322
imp 15799 89
imp 15800 89
imp 943 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 2448
imp 15795 15810
all 15811
all 15812
all 15813
all 15814
imp 15815 89
imp 2251 15816
imp 15817 89
imp 15818 89
imp 2247 15819
imp 15820 89
imp 15764 15821
imp 15741 15822
imp 2198 15823
imp 15737 15824
all 15825
all 15826
all 15827
all 15828
all 15829
all 15830
all 15831
all 15832
imp 11855 15833
imp 15733 15834
imp 2481 15835
all 15836
imp 1994 12010
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
= 4117 2057
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 2055 15850
imp 15851 89
= 678 6972
imp 15853 89
all 15854
imp 15855 89
= 6293 2076
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 2074 15861
imp 15862 89
= 6293 2091
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 2089 15868
imp 15869 89
imp 15870 12060
imp 15863 15871
imp 15856 15872
all 15873
all 15874
all 15875
* 7332 133
s 15877
= 7 15878
imp 15879 89
all 15880
imp 15881 89
* 1 15878
+ 15883 5
= 4117 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15882 15889
imp 15890 89
imp 2161 12070
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15891 15900
imp 15901 89
imp 15902 89
imp 15876 15903
imp 15904 89
imp 15905 89
imp 15852 15906
imp 15907 89
imp 15908 89
imp 15845 15909
imp 15910 89
= 2190 11405
imp 15912 89
all 15913
imp 15914 89
= 2200 11765
imp 15916 89
all 15917
imp 15918 89
= 10337 2212
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 2210 15924
imp 15925 89
imp 15926 2235
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
v n50
* 5 15935
s 15936
+ 15937 1
= 15938 955
imp 15939 89
all 15940
imp 15941 89
+ 960 15936
= 148 15943
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 15942 15948
imp 15949 89
imp 928 15950
imp 2255 15951
all 15952
all 15953
imp 15954 2291
imp 15955 89
imp 15956 89
imp 943 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 2306 15951
all 15966
all 15967
imp 15968 2322
imp 15969 89
imp 15970 89
imp 943 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 2448
imp 15965 15980
all 15981
all 15982
all 15983
all 15984
imp 15985 89
imp 2251 15986
imp 15987 89
imp 15988 89
imp 2247 15989
imp 15990 89
imp 15934 15991
imp 15919 15992
imp 2198 15993
imp 15915 15994
all 15995
all 15996
all 15997
all 15998
all 15999
all 16000
all 16001
all 16002
imp 12094 16003
imp 15911 16004
imp 2481 16005
all 16006
all 16007
imp 10578 12243
all 16009
all 16010
imp 16011 89
imp 1994 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
= 678 7610
imp 16021 89
all 16022
imp 16023 89
s 11192
= 190 16025
imp 16026 89
all 16027
imp 16028 89
= 1131 11192
imp 16030 89
all 16031
imp 16032 89
imp 16033 1140
imp 16034 89
imp 16035 89
imp 1130 16036
imp 16037 89
imp 16038 1285
imp 16038 89
imp 16040 1336
imp 16041 89
imp 16039 16042
imp 16043 89
imp 928 16044
imp 16029 16045
all 16046
all 16047
imp 16048 89
imp 1107 16049
imp 16050 89
imp 16051 89
imp 1106 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 2098 16066
imp 2083 16067
imp 16024 16068
all 16069
all 16070
all 16071
* 7865 133
s 16073
= 7 16074
imp 16075 89
all 16076
imp 16077 89
* 1 16074
+ 16079 5
= 148 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16078 16085
imp 16086 89
imp 10578 1386
all 16088
all 16089
imp 16090 89
imp 2161 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16087 16100
imp 16101 89
imp 16102 89
imp 16072 16103
imp 16104 89
imp 16105 89
imp 2064 16106
imp 16107 89
imp 16108 89
imp 16020 16109
imp 16110 89
= 2190 11765
imp 16112 89
all 16113
imp 16114 89
= 2200 12019
imp 16116 89
all 16117
imp 16118 89
v n51
* 5 16120
s 16121
+ 16122 1
= 16123 955
imp 16124 89
all 16125
imp 16126 89
+ 960 16121
= 148 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 928 16135
imp 2255 16136
all 16137
all 16138
imp 16139 2291
imp 16140 89
imp 16141 89
imp 943 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 2306 16136
all 16151
all 16152
imp 16153 2322
imp 16154 89
imp 16155 89
imp 943 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 2448
imp 16150 16165
all 16166
all 16167
all 16168
all 16169
imp 16170 89
imp 2251 16171
imp 16172 89
imp 16173 89
imp 2247 16174
imp 16175 89
imp 2243 16176
imp 16119 16177
imp 2198 16178
imp 16115 16179
all 16180
all 16181
all 16182
all 16183
all 16184
all 16185
all 16186
all 16187
imp 12261 16188
imp 16111 16189
imp 2481 16190
all 16191
all 16192
all 16193
imp 948 15239
all 16195
all 16196
imp 16197 989
imp 16198 89
imp 16199 89
imp 943 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 1029
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 928 16216
imp 11005 16217
all 16218
all 16219
imp 16220 89
imp 1994 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
s 11582
= 190 16230
imp 16231 89
all 16232
imp 16233 89
= 1131 11582
imp 16235 89
all 16236
imp 16237 89
imp 16238 1140
imp 16239 89
imp 16240 89
imp 1130 16241
imp 16242 89
imp 16243 1285
imp 16243 89
imp 16245 1336
imp 16246 89
imp 16244 16247
imp 16248 89
imp 928 16249
imp 16234 16250
all 16251
all 16252
imp 16253 89
imp 1107 16254
imp 16255 89
imp 16256 89
imp 1106 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 2098 16271
imp 2083 16272
imp 2068 16273
all 16274
all 16275
all 16276
imp 11005 1386
all 16278
all 16279
imp 16280 89
imp 2161 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 2160 16290
imp 16291 89
imp 16292 89
imp 16277 16293
imp 16294 89
imp 16295 89
imp 2064 16296
imp 16297 89
imp 16298 89
imp 16229 16299
imp 16300 89
= 297 7610
imp 16302 89
all 16303
imp 16304 89
= 2200 16025
imp 16306 89
all 16307
imp 16308 89
v n52
* 5 16310
s 16311
+ 16312 1
= 16313 955
imp 16314 89
all 16315
imp 16316 89
+ 960 16311
= 148 16318
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 16317 16323
imp 16324 89
imp 928 16325
imp 2255 16326
all 16327
all 16328
imp 16329 2291
imp 16330 89
imp 16331 89
imp 943 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 2306 16326
all 16341
all 16342
imp 16343 2322
imp 16344 89
imp 16345 89
imp 943 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 2448
imp 16340 16355
all 16356
all 16357
all 16358
all 16359
imp 16360 89
imp 2251 16361
imp 16362 89
imp 16363 89
imp 2247 16364
imp 16365 89
imp 2243 16366
imp 16309 16367
imp 2198 16368
imp 2194 16369
all 16370
all 16371
all 16372
all 16373
all 16374
all 16375
all 16376
all 16377
imp 16305 16378
imp 16301 16379
imp 2481 16380
all 16381
all 16382
all 16383
all 16384
imp 948 15337
all 16386
all 16387
imp 16388 989
imp 16389 89
imp 16390 89
imp 943 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 1029
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
all 16405
imp 16406 89
imp 928 16407
imp 1998 16408
all 16409
all 16410
imp 16411 89
imp 1994 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 2183
imp 16421 89
= 297 8156
imp 16423 89
all 16424
imp 16425 89
v n53
* 5 16427
s 16428
+ 16429 1
= 16430 955
imp 16431 89
all 16432
imp 16433 89
+ 960 16428
= 148 16435
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 16434 16440
imp 16441 89
imp 928 16442
imp 2255 16443
all 16444
all 16445
imp 16446 2291
imp 16447 89
imp 16448 89
imp 943 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 2306 16443
all 16458
all 16459
imp 16460 2322
imp 16461 89
imp 16462 89
imp 943 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 2448
imp 16457 16472
all 16473
all 16474
all 16475
all 16476
imp 16477 89
imp 2251 16478
imp 16479 89
imp 16480 89
imp 2247 16481
imp 16482 89
imp 2243 16483
imp 2204 16484
imp 2198 16485
imp 2194 16486
all 16487
all 16488
all 16489
all 16490
all 16491
all 16492
all 16493
all 16494
imp 16426 16495
imp 16422 16496
imp 2481 16497
all 16498
all 16499
all 16500
all 16501
all 16502
spec 2488 3351 12329
spec 16503 3344 16504
spec 16385 2892 16505
spec 16194 3785 16506
spec 16008 2994 16507
spec 15837 1724 16508
spec 15639 1591 16509
mp 2481 16510 12329
mp 15441 16511 12329
mp 11091 16512 12329
spec 15388 949 16513
spec 15289 1148 16514
spec 15205 522 16515
spec 15126 148 16516
spec 15032 133 16517
spec 14928 17 16518
spec 14811 5 16519
spec 14678 1 16520
= 13458 5248
imp 16522 89
all 16523
imp 16524 89
= 8423 3344
imp 16526 89
all 16527
imp 16528 89
= 8999 3351
imp 16530 89
all 16531
imp 16532 89
= 13644 5
imp 16534 89
all 16535
imp 16536 89
= 8999 5
imp 16538 89
all 16539
imp 16540 89
imp 16537 16541
imp 16533 16542
= 9565 17
imp 16544 89
all 16545
imp 16546 89
= 9565 5
imp 16548 89
all 16549
imp 16550 89
imp 129 16551
imp 16547 16552
all 16553
spec 146 3341 12329
spec 16554 2892 16555
spec 16543 4507 16556
s 1147
+ 16558 1
= 16559 5248
imp 16560 89
all 16561
imp 16562 89
s 1565
+ 16564 1
= 16565 6
imp 16566 89
all 16567
imp 16568 89
imp 16569 16541
spec 460 3341 12329
spec 16570 2892 16571
mp 16563 16572 12329
mp 16529 16557 16573
spec 123 2892 12329
mp 16525 16574 16575
mp 14519 16521 16576
= 1177 3342
= 358 949
imp 16579 89
all 16580
imp 16581 89
= 358 1146
imp 16583 89
all 16584
imp 16585 89
* 1147 1
= 949 16587
imp 16588 362
imp 16586 16589
* 1565 1
= 5 16591
imp 16592 362
imp 437 16593
all 16594
spec 1953 3341 12329
spec 16595 1177 16596
spec 16590 1148 16597
mp 16582 16598 12329
* 1147 908
= 1 16600
refl 3342
law 16602
subst 16601 3342 1177 12329 16603
mp 16578 16599 16604
mp 1577 16577 16605
= 7815 5979
imp 16607 89
all 16608
imp 16609 89
= 2944 3341
imp 16611 89
all 16612
imp 16613 89
= 1563 1147
imp 16615 89
all 16616
imp 16617 89
= 8423 5
imp 16619 89
all 16620
imp 16621 89
= 1563 5
imp 16623 89
all 16624
imp 16625 89
imp 16622 16626
imp 16618 16627
= 4457 17
imp 16629 89
all 16630
imp 16631 89
= 4457 5
imp 16633 89
all 16634
imp 16635 89
imp 129 16636
imp 16632 16637
all 16638
spec 146 3043 12329
spec 16639 4723 16640
spec 16628 5248 16641
= 6177 949
imp 16643 89
all 16644
imp 16645 89
= 3537 5
imp 16647 89
all 16648
imp 16649 89
= 1563 6
imp 16651 89
all 16652
imp 16653 89
imp 16650 16654
spec 196 1148 12329
spec 16655 1177 16656
= 358 1147
imp 16658 89
all 16659
imp 16660 89
= 358 1565
imp 16662 89
all 16663
imp 16664 89
= 8 1146
imp 16666 89
all 16667
imp 16668 89
imp 16588 16669
imp 16665 16670
= 358 1582
imp 16672 89
all 16673
imp 16674 89
imp 16592 225
imp 16675 16676
all 16677
spec 2493 3341 12329
spec 16678 1177 16679
spec 16671 1148 16680
spec 368 949 12329
mp 16661 16681 16682
mp 16578 16683 16604
mp 16646 16657 16684
mp 16614 16642 16685
mp 16610 16686 12329
mp 14515 16606 16687
mp 3405 16688 12329
mp 13134 14511 16689
intro 16690
mp 13088 12329 12329
intro 16692
intro 16693
mp 13090 12329 16694
intro 16695
dne 16696
mp 13088 16691 16697
intro 16698
mp 3895 12329 12329
intro 16700
intro 16701
mp 13090 12329 16702
intro 16703
dne 16704
mp 3895 16699 16705
intro 16706
mp 13091 12329 12329
intro 16708
intro 16709
mp 13093 12329 16710
intro 16711
dne 16712
mp 13091 16707 16713
intro 16714
mp 4608 12329 12329
intro 16716
intro 16717
mp 13093 12329 16718
intro 16719
dne 16720
mp 4608 16715 16721
intro 16722
= 8423 6663
imp 16724 89
all 16725
imp 16726 89
+ 1068 133
* 16728 16728
+ 16729 1068
+ 1148 16730
* 16731 16731
+ 16732 1148
+ 908 16733
* 16734 16734
+ 16735 908
+ 1150 16736
* 16737 16737
+ 16738 1150
+ 1169 16739
* 16740 16740
+ 16741 1169
s 16742
+ 16743 1
= 16744 4128
imp 16745 89
all 16746
imp 16747 89
+ 4133 16742
= 17 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 16748 16754
imp 16755 89
imp 16756 89
imp 4126 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
imp 6088 10488
all 16766
all 16767
= 2275 6093
imp 16769 89
all 16770
imp 16771 89
+ 6098 809
= 17 16773
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16772 16778
imp 16779 89
imp 16780 89
imp 16768 16781
imp 16782 89
imp 16783 89
imp 943 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 5353 10488
all 16793
all 16794
= 1051 5358
imp 16796 89
all 16797
imp 16798 89
+ 5363 522
= 17 16800
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16799 16805
imp 16806 89
imp 16807 89
imp 16795 16808
imp 16809 89
imp 16810 89
imp 943 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 4612 2353
all 16820
all 16821
= 657 1652
imp 16823 89
all 16824
imp 16825 89
+ 1657 148
= 17 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16826 16832
imp 16833 89
imp 16834 89
imp 16822 16835
imp 16836 89
imp 16837 89
imp 943 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
= 5741 148
imp 16847 89
all 16848
imp 16849 89
* 1689 17
= 149 16851
imp 16852 89
all 16853
imp 16854 89
= 5011 133
imp 16856 89
all 16857
imp 16858 89
= 134 4679
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16859 16864
imp 16865 89
imp 16866 89
imp 16855 16867
imp 16868 89
imp 16869 89
imp 16850 16870
imp 16871 89
imp 2417 16872
imp 16846 16873
imp 16819 16874
imp 16792 16875
all 16876
all 16877
all 16878
all 16879
imp 16880 89
imp 4608 16881
imp 16882 89
imp 16883 89
imp 1577 16884
imp 16885 89
imp 16765 16886
imp 16727 16887
imp 16586 16888
imp 14523 16889
= 358 1564
imp 16891 89
all 16892
imp 16893 89
= 8999 7332
imp 16895 89
all 16896
imp 16897 89
+ 908 260
* 16899 16899
+ 16900 908
+ 1150 16901
* 16902 16902
+ 16903 1150
+ 1169 16904
* 16905 16905
+ 16906 1169
+ 1494 16907
* 16908 16908
+ 16909 1494
s 16910
+ 16911 1
= 16912 4855
imp 16913 89
all 16914
imp 16915 89
+ 4860 16910
= 17 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 16916 16922
imp 16923 89
imp 16924 89
imp 4853 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 6772 10916
all 16934
all 16935
= 2275 6777
imp 16937 89
all 16938
imp 16939 89
+ 6782 809
= 17 16941
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16940 16946
imp 16947 89
imp 16948 89
imp 16936 16949
imp 16950 89
imp 16951 89
imp 943 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 6088 10916
all 16961
all 16962
= 1051 6093
imp 16964 89
all 16965
imp 16966 89
+ 6098 522
= 17 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16967 16973
imp 16974 89
imp 16975 89
imp 16963 16976
imp 16977 89
imp 16978 89
imp 943 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
= 6448 148
imp 16988 89
all 16989
imp 16990 89
* 1108 17
= 149 16992
imp 16993 89
all 16994
imp 16995 89
= 5741 133
imp 16997 89
all 16998
imp 16999 89
= 134 5423
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 17000 17005
imp 17006 89
imp 17007 89
imp 16996 17008
imp 17009 89
imp 17010 89
imp 16991 17011
imp 17012 89
imp 2417 17013
imp 2383 17014
imp 16987 17015
imp 16960 17016
all 17017
all 17018
all 17019
all 17020
imp 17021 89
imp 1577 17022
imp 17023 89
imp 17024 89
imp 6084 17025
imp 17026 89
imp 16933 17027
imp 16898 17028
imp 16894 17029
imp 14682 17030
all 17031
= 358 1581
imp 17033 89
all 17034
imp 17035 89
= 9565 7865
imp 17037 89
all 17038
imp 17039 89
+ 1169 1677
* 17041 17041
+ 17042 1169
+ 1494 17043
* 17044 17044
+ 17045 1494
+ 1689 17046
* 17047 17047
+ 17048 1689
s 17049
+ 17050 1
= 17051 5591
imp 17052 89
all 17053
imp 17054 89
+ 5596 17049
= 17 17056
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 17055 17061
imp 17062 89
imp 17063 89
imp 5589 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 7437 11344
all 17073
all 17074
= 2275 7442
imp 17076 89
all 17077
imp 17078 89
+ 7447 809
= 17 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
imp 17079 17085
imp 17086 89
imp 17087 89
imp 17075 17088
imp 17089 89
imp 17090 89
imp 943 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
= 7121 148
imp 17100 89
all 17101
imp 17102 89
* 1177 17
= 149 17104
imp 17105 89
all 17106
imp 17107 89
= 6448 133
imp 17109 89
all 17110
imp 17111 89
= 134 6142
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17112 17117
imp 17118 89
imp 17119 89
imp 17108 17120
imp 17121 89
imp 17122 89
imp 17103 17123
imp 17124 89
imp 2417 17125
imp 2383 17126
imp 14881 17127
imp 17099 17128
all 17129
all 17130
all 17131
all 17132
imp 17133 89
imp 6084 17134
imp 17135 89
imp 17136 89
imp 6768 17137
imp 17138 89
imp 17072 17139
imp 17040 17140
imp 17036 17141
imp 14815 17142
all 17143
all 17144
= 358 1591
imp 17146 89
all 17147
imp 17148 89
= 10096 8473
imp 17150 89
all 17151
imp 17152 89
+ 1689 1680
* 17154 17154
+ 17155 1689
+ 1108 17156
* 17157 17157
+ 17158 1108
s 17159
+ 17160 1
= 17161 6304
imp 17162 89
all 17163
imp 17164 89
+ 6309 17159
= 17 17166
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 17165 17171
imp 17172 89
imp 17173 89
imp 6302 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
= 1716 148
imp 17183 89
all 17184
imp 17185 89
* 949 17
= 149 17187
imp 17188 89
all 17189
imp 17190 89
= 7121 133
imp 17192 89
all 17193
imp 17194 89
= 134 6826
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 17195 17200
imp 17201 89
imp 17202 89
imp 17191 17203
imp 17204 89
imp 17205 89
imp 17186 17206
imp 17207 89
imp 2417 17208
imp 2383 17209
imp 14985 17210
imp 14971 17211
all 17212
all 17213
all 17214
all 17215
imp 17216 89
imp 6768 17217
imp 17218 89
imp 17219 89
imp 7433 17220
imp 17221 89
imp 17182 17222
imp 17153 17223
imp 17149 17224
imp 14932 17225
all 17226
all 17227
all 17228
= 358 1724
imp 17230 89
all 17231
imp 17232 89
= 10524 9049
imp 17234 89
all 17235
imp 17236 89
+ 1177 1683
* 17238 17238
+ 17239 1177
s 17240
+ 17241 1
= 17242 6983
imp 17243 89
all 17244
imp 17245 89
+ 6988 17240
= 17 17247
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
imp 17246 17252
imp 17253 89
imp 17254 89
imp 6981 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
= 8261 148
imp 17264 89
all 17265
imp 17266 89
* 1146 17
= 149 17268
imp 17269 89
all 17270
imp 17271 89
imp 17272 2441
imp 17273 89
imp 17274 89
imp 17267 17275
imp 17276 89
imp 2417 17277
imp 2383 17278
imp 15090 17279
imp 15076 17280
all 17281
all 17282
all 17283
all 17284
imp 17285 89
imp 2251 17286
imp 17287 89
imp 17288 89
imp 7966 17289
imp 17290 89
imp 17263 17291
imp 17237 17292
imp 17233 17293
imp 15037 17294
all 17295
all 17296
all 17297
all 17298
= 358 2994
imp 17300 89
all 17301
imp 17302 89
= 15033 9615
imp 17304 89
all 17305
imp 17306 89
= 1688 7621
imp 17308 89
all 17309
imp 17310 89
+ 7626 1686
= 17 17312
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 17311 17317
imp 17318 89
imp 17319 89
imp 7619 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17328 15196
imp 17307 17329
imp 17303 17330
imp 15131 17331
all 17332
all 17333
all 17334
all 17335
all 17336
spec 15289 1177 16514
spec 17337 1068 17338
spec 17299 1080 17339
spec 17229 1073 17340
spec 17145 944 17341
spec 17032 1058 17342
spec 16890 809 17343
mp 14519 17344 16576
mp 16582 17345 12329
mp 16610 17346 12329
mp 3384 17347 12329
mp 13094 16723 17348
intro 17349
mp 12956 12329 12329
intro 17351
intro 17352
mp 12958 12329 17353
intro 17354
dne 17355
mp 12956 17350 17356
intro 17357
mp 12914 12329 12329
intro 17359
intro 17360
mp 12958 12329 17361
intro 17362
dne 17363
mp 12914 17358 17364
intro 17365
* 1591 1169
s 17367
* 17368 5
s 17369
= 1650 17370
imp 17371 89
all 17372
imp 17373 89
* 1 17370
+ 17375 1648
= 17 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17374 17381
imp 17382 89
imp 17383 89
imp 3360 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
* 1564 908
= 9207 17393
imp 17394 89
all 17395
imp 17396 89
* 1581 1564
* 17398 1
= 17399 17393
imp 17400 89
all 17401
imp 17402 89
imp 17397 17403
= 8 1564
imp 17405 89
all 17406
imp 17407 89
imp 11149 1599
imp 329 17409
imp 17408 17410
all 17411
s 17393
+ 17413 1
= 17414 5979
imp 17415 89
all 17416
imp 17417 89
= 8423 1564
imp 17419 89
all 17420
imp 17421 89
= 8999 1581
imp 17423 89
all 17424
imp 17425 89
* 1581 1150
s 17427
+ 17428 1
= 17429 6663
imp 17430 89
all 17431
imp 17432 89
= 8 1581
imp 17434 89
all 17435
imp 17436 89
imp 11553 5342
imp 329 17438
imp 17437 17439
all 17440
= 9748 17427
imp 17442 89
all 17443
imp 17444 89
* 1591 1581
* 17446 1
= 17447 17427
imp 17448 89
all 17449
imp 17450 89
imp 17445 17451
+ 522 148
* 17453 17453
+ 17454 522
+ 809 17455
* 17456 17456
+ 17457 809
+ 1058 17458
* 17459 17459
+ 17460 1058
+ 944 17461
* 17462 17462
+ 17463 944
+ 1073 17464
* 17465 17465
+ 17466 1073
s 17467
+ 17468 1
= 17469 5358
imp 17470 89
all 17471
imp 17472 89
+ 5363 17467
= 17 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17473 17479
imp 17480 89
imp 17481 89
imp 4126 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
* 1724 1494
s 17491
* 17492 5
s 17493
= 16744 17494
imp 17495 89
all 17496
imp 17497 89
* 1 17494
+ 17499 16742
= 17 17500
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17498 17505
imp 17506 89
imp 17507 89
imp 4126 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 13213 1769
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 13398
imp 17522 89
imp 17523 89
imp 4341 17524
imp 17525 89
imp 17526 89
imp 13198 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 125
imp 14037 17533
all 17534
all 17535
imp 17536 89
imp 13390 17537
imp 17538 89
imp 17516 17539
imp 17490 17540
imp 17452 17541
imp 17441 17542
imp 17433 17543
imp 6084 17544
imp 17426 17545
imp 14523 17546
= 9565 1591
imp 17548 89
all 17549
imp 17550 89
+ 17368 1
= 17552 7332
imp 17553 89
all 17554
imp 17555 89
= 8 1591
imp 17557 89
all 17558
imp 17559 89
imp 11913 6073
imp 329 17561
imp 17560 17562
all 17563
= 12642 17367
imp 17565 89
all 17566
imp 17567 89
* 1724 1591
* 17569 1
= 17570 17367
imp 17571 89
all 17572
imp 17573 89
imp 17568 17574
+ 809 522
* 17576 17576
+ 17577 809
+ 1058 17578
* 17579 17579
+ 17580 1058
+ 944 17581
* 17582 17582
+ 17583 944
+ 1073 17584
* 17585 17585
+ 17586 1073
+ 1080 17587
* 17588 17588
+ 17589 1080
s 17590
+ 17591 1
= 17592 6093
imp 17593 89
all 17594
imp 17595 89
+ 6098 17590
= 17 17597
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17596 17602
imp 17603 89
imp 17604 89
imp 4853 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
* 2994 1689
s 17614
* 17615 5
s 17616
= 16912 17617
imp 17618 89
all 17619
imp 17620 89
* 1 17617
+ 17622 16910
= 17 17623
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 17621 17628
imp 17629 89
imp 17630 89
imp 4853 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 13514 5050
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 5060 13485
imp 10236 17645
imp 17646 89
imp 17644 17647
imp 17648 89
imp 17649 89
imp 5811 17650
imp 17651 89
imp 17652 89
imp 13500 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 125
imp 13499 17659
all 17660
all 17661
imp 13474 12427
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 12433 13485
imp 10236 17668
imp 17669 89
imp 17667 17670
imp 17671 89
imp 17672 89
imp 12425 17673
imp 17674 89
imp 17675 89
imp 13463 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 13514 4310
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 13545
imp 17687 89
imp 17688 89
imp 5081 17689
imp 17690 89
imp 17691 89
imp 13500 17692
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
imp 17697 125
imp 17681 17698
all 17699
all 17700
imp 17701 89
imp 17662 17702
imp 17703 89
imp 17639 17704
imp 17613 17705
imp 17575 17706
imp 17564 17707
imp 17556 17708
imp 6768 17709
imp 17551 17710
imp 14682 17711
all 17712
= 10096 1724
imp 17714 89
all 17715
imp 17716 89
+ 17492 1
= 17718 7865
imp 17719 89
all 17720
imp 17721 89
= 8 1724
imp 17723 89
all 17724
imp 17725 89
imp 12148 6757
imp 329 17727
imp 17726 17728
all 17729
= 12728 17491
imp 17731 89
all 17732
imp 17733 89
* 2994 1724
* 17735 1
= 17736 17491
imp 17737 89
all 17738
imp 17739 89
imp 17734 17740
s 3509
+ 17742 1
= 17743 6777
imp 17744 89
all 17745
imp 17746 89
+ 6782 3509
= 17 17748
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 17747 17753
imp 17754 89
imp 17755 89
imp 5589 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
* 3785 1108
s 17765
* 17766 5
s 17767
= 17051 17768
imp 17769 89
all 17770
imp 17771 89
* 1 17768
+ 17773 17049
= 17 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 17772 17779
imp 17780 89
imp 17781 89
imp 5589 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 13700 5780
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 5790 13671
imp 10664 17796
imp 17797 89
imp 17795 17798
imp 17799 89
imp 17800 89
imp 6498 17801
imp 17802 89
imp 17803 89
imp 13686 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 125
imp 13685 17810
all 17811
all 17812
imp 13660 12474
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 12480 13671
imp 10664 17819
imp 17820 89
imp 17818 17821
imp 17822 89
imp 17823 89
imp 12472 17824
imp 17825 89
imp 17826 89
imp 13649 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 13700 5050
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 5060 13671
imp 10664 17838
imp 17839 89
imp 17837 17840
imp 17841 89
imp 17842 89
imp 5811 17843
imp 17844 89
imp 17845 89
imp 13686 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 125
imp 17832 17852
all 17853
all 17854
imp 17855 89
imp 17813 17856
imp 17857 89
imp 17790 17858
imp 17764 17859
imp 17741 17860
imp 17730 17861
imp 17722 17862
imp 7433 17863
imp 17717 17864
imp 14815 17865
all 17866
all 17867
= 10524 2994
imp 17869 89
all 17870
imp 17871 89
+ 17615 1
= 17873 8473
imp 17874 89
all 17875
imp 17876 89
= 8 2994
imp 17878 89
all 17879
imp 17880 89
= 59 6972
imp 17882 89
all 17883
imp 17884 89
imp 17885 3262
imp 329 17886
imp 17881 17887
all 17888
= 12814 17614
imp 17890 89
all 17891
imp 17892 89
* 3785 2994
* 17894 1
= 17895 17614
imp 17896 89
all 17897
imp 17898 89
imp 17893 17899
= 1168 7442
imp 17901 89
all 17902
imp 17903 89
+ 7447 1166
= 17 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17904 17910
imp 17911 89
imp 17912 89
imp 6302 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
* 2892 1177
s 17922
* 17923 5
s 17924
= 17161 17925
imp 17926 89
all 17927
imp 17928 89
* 1 17925
+ 17930 17159
= 17 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 17929 17936
imp 17937 89
imp 17938 89
imp 6302 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 13848 12570
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 12576 13859
imp 11091 17953
imp 17954 89
imp 17952 17955
imp 17956 89
imp 17957 89
imp 12568 17958
imp 17959 89
imp 17960 89
imp 13837 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 13888 6471
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 6477 13859
imp 11091 17972
imp 17973 89
imp 17971 17974
imp 17975 89
imp 17976 89
imp 12380 17977
imp 17978 89
imp 17979 89
imp 13874 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17985 125
imp 17966 17986
all 17987
all 17988
imp 13848 12522
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 12528 13859
imp 11091 17995
imp 17996 89
imp 17994 17997
imp 17998 89
imp 17999 89
imp 12520 18000
imp 18001 89
imp 18002 89
imp 13837 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 13888 5780
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 5790 13859
imp 11091 18014
imp 18015 89
imp 18013 18016
imp 18017 89
imp 18018 89
imp 6498 18019
imp 18020 89
imp 18021 89
imp 13874 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 125
imp 18008 18028
all 18029
all 18030
imp 18031 89
imp 17989 18032
imp 18033 89
imp 17947 18034
imp 17921 18035
imp 17900 18036
imp 17889 18037
imp 17877 18038
imp 7966 18039
imp 17872 18040
imp 14932 18041
all 18042
all 18043
all 18044
= 15033 3785
imp 18046 89
all 18047
imp 18048 89
+ 17766 1
= 18050 9049
imp 18051 89
all 18052
imp 18053 89
= 8 3785
imp 18055 89
all 18056
imp 18057 89
= 59 7610
imp 18059 89
all 18060
imp 18061 89
imp 18062 4020
imp 329 18063
imp 18058 18064
all 18065
= 13178 17765
imp 18067 89
all 18068
imp 18069 89
* 2892 3785
* 18071 1
= 18072 17765
imp 18073 89
all 18074
imp 18075 89
imp 18070 18076
+ 1073 944
* 18078 18078
+ 18079 1073
+ 1080 18080
* 18081 18081
+ 18082 1080
+ 1068 18083
* 18084 18084
+ 18085 1068
+ 1148 18086
* 18087 18087
+ 18088 1148
+ 908 18089
* 18090 18090
+ 18091 908
s 18092
+ 18093 1
= 18094 7975
imp 18095 89
all 18096
imp 18097 89
+ 7980 18092
= 17 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18098 18104
imp 18105 89
imp 18106 89
imp 6981 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
* 3344 949
s 18116
* 18117 5
s 18118
= 17242 18119
imp 18120 89
all 18121
imp 18122 89
* 1 18119
+ 18124 17240
= 17 18125
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18123 18130
imp 18131 89
imp 18132 89
imp 6981 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
+ 4844 1
= 18142 51
imp 18143 89
all 18144
imp 18145 89
imp 18146 407
imp 8966 1756
imp 18148 89
imp 18149 89
imp 943 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 18158 12635
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
* 4844 1
= 18164 5
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
imp 12641 18169
imp 11495 18170
imp 18171 89
imp 18163 18172
imp 18173 89
imp 18174 89
imp 12622 18175
imp 18176 89
imp 18177 89
imp 18147 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18146 432
imp 1428 8963
all 18185
all 18186
imp 18187 1463
imp 18188 89
imp 18189 89
imp 943 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 1870
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 1876 18169
imp 11495 18204
imp 18205 89
imp 18203 18206
imp 18207 89
imp 18208 89
imp 1868 18209
imp 18210 89
imp 18211 89
imp 18184 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18217 125
imp 18183 18218
all 18219
all 18220
imp 18158 1846
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 1852 18169
imp 11495 18227
imp 18228 89
imp 18226 18229
imp 18230 89
imp 18231 89
imp 1844 18232
imp 18233 89
imp 18234 89
imp 18147 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18198 6471
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 6477 18169
imp 11495 18246
imp 18247 89
imp 18245 18248
imp 18249 89
imp 18250 89
imp 12380 18251
imp 18252 89
imp 18253 89
imp 18184 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 18259 125
imp 18240 18260
all 18261
all 18262
imp 18263 89
imp 18221 18264
imp 18265 89
imp 18141 18266
imp 18115 18267
imp 18077 18268
imp 18066 18269
imp 18054 18270
imp 8574 18271
imp 18049 18272
imp 15037 18273
all 18274
all 18275
all 18276
all 18277
= 15127 2892
imp 18279 89
all 18280
imp 18281 89
+ 17923 1
= 18283 9615
imp 18284 89
all 18285
imp 18286 89
= 8 2892
imp 18288 89
all 18289
imp 18290 89
= 59 8156
imp 18292 89
all 18293
imp 18294 89
imp 18295 4735
imp 329 18296
imp 18291 18297
all 18298
= 13480 17922
imp 18300 89
all 18301
imp 18302 89
* 3344 2892
* 18304 1
= 18305 17922
imp 18306 89
all 18307
imp 18308 89
imp 18303 18309
= 1650 8583
imp 18311 89
all 18312
imp 18313 89
+ 8588 1648
= 17 18315
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
imp 18314 18320
imp 18321 89
imp 18322 89
imp 7619 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
* 3351 1146
s 18332
* 18333 5
s 18334
= 1688 18335
imp 18336 89
all 18337
imp 18338 89
* 1 18335
+ 18340 1686
= 17 18341
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
imp 18339 18346
imp 18347 89
imp 18348 89
imp 7619 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
+ 5580 1
= 18358 51
imp 18359 89
all 18360
imp 18361 89
imp 18362 407
imp 9532 1756
imp 18364 89
imp 18365 89
imp 943 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18374 1769
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
* 5580 1
= 18380 5
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 1779 18385
imp 11855 18386
imp 18387 89
imp 18379 18388
imp 18389 89
imp 18390 89
imp 1723 18391
imp 18392 89
imp 18393 89
imp 18363 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 18362 432
imp 1428 9529
all 18401
all 18402
imp 18403 1463
imp 18404 89
imp 18405 89
imp 943 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 18414 1818
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 1824 18385
imp 11855 18420
imp 18421 89
imp 18419 18422
imp 18423 89
imp 18424 89
imp 1802 18425
imp 18426 89
imp 18427 89
imp 18400 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 125
imp 18399 18434
all 18435
all 18436
imp 18374 1846
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 1852 18385
imp 11855 18443
imp 18444 89
imp 18442 18445
imp 18446 89
imp 18447 89
imp 1844 18448
imp 18449 89
imp 18450 89
imp 18363 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18414 1870
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 1876 18385
imp 11855 18462
imp 18463 89
imp 18461 18464
imp 18465 89
imp 18466 89
imp 1868 18467
imp 18468 89
imp 18469 89
imp 18400 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 125
imp 18456 18476
all 18477
all 18478
imp 18479 89
imp 18437 18480
imp 18481 89
imp 18357 18482
imp 18331 18483
imp 18310 18484
imp 18299 18485
imp 18287 18486
imp 9150 18487
imp 18282 18488
imp 15131 18489
all 18490
all 18491
all 18492
all 18493
all 18494
= 15206 3344
imp 18496 89
all 18497
imp 18498 89
+ 18117 1
= 18500 10146
imp 18501 89
all 18502
imp 18503 89
= 8 3344
imp 18505 89
all 18506
imp 18507 89
= 59 8731
imp 18509 89
all 18510
imp 18511 89
imp 18512 5475
imp 329 18513
imp 18508 18514
all 18515
= 13666 18116
imp 18517 89
all 18518
imp 18519 89
* 3351 3344
* 18521 1
= 18522 18116
imp 18523 89
all 18524
imp 18525 89
imp 18520 18526
+ 1068 1073
* 18528 18528
+ 18529 1068
+ 1148 18530
* 18531 18531
+ 18532 1148
+ 908 18533
* 18534 18534
+ 18535 908
+ 1150 18536
* 18537 18537
+ 18538 1150
+ 1169 18539
* 18540 18540
+ 18541 1169
s 18542
+ 18543 1
= 18544 3362
imp 18545 89
all 18546
imp 18547 89
+ 3367 18542
= 17 18549
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 18548 18554
imp 18555 89
imp 18556 89
imp 8165 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
* 4117 1564
s 18566
* 18567 5
s 18568
= 1688 18569
imp 18570 89
all 18571
imp 18572 89
* 1 18569
+ 18574 1686
= 17 18575
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
imp 18573 18580
imp 18581 89
imp 18582 89
imp 8165 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
+ 6293 1
= 18592 51
imp 18593 89
all 18594
imp 18595 89
imp 18596 407
imp 10063 1756
imp 18598 89
imp 18599 89
imp 943 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 18608 1769
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
* 6293 1
= 18614 5
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 1779 18619
imp 12094 18620
imp 18621 89
imp 18613 18622
imp 18623 89
imp 18624 89
imp 1723 18625
imp 18626 89
imp 18627 89
imp 18597 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18596 432
imp 1428 10060
all 18635
all 18636
imp 18637 1463
imp 18638 89
imp 18639 89
imp 943 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
imp 18648 12427
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 12433 18619
imp 12094 18654
imp 18655 89
imp 18653 18656
imp 18657 89
imp 18658 89
imp 12495 18659
imp 18660 89
imp 18661 89
imp 18634 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
imp 18667 125
imp 18633 18668
all 18669
all 18670
imp 18608 1846
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 1852 18619
imp 12094 18677
imp 18678 89
imp 18676 18679
imp 18680 89
imp 18681 89
imp 1844 18682
imp 18683 89
imp 18684 89
imp 18597 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18648 1818
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 1824 18619
imp 12094 18696
imp 18697 89
imp 18695 18698
imp 18699 89
imp 18700 89
imp 1802 18701
imp 18702 89
imp 18703 89
imp 18634 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 125
imp 18690 18710
all 18711
all 18712
imp 18713 89
imp 18671 18714
imp 18715 89
imp 18591 18716
imp 18565 18717
imp 18527 18718
imp 18516 18719
imp 18504 18720
imp 16582 18721
imp 18499 18722
imp 15210 18723
all 18724
all 18725
all 18726
all 18727
all 18728
all 18729
+ 5248 1
= 18731 10146
imp 18732 89
all 18733
imp 18734 89
= 18731 3351
imp 18736 89
all 18737
imp 18738 89
+ 18333 1
= 18740 10574
imp 18741 89
all 18742
imp 18743 89
= 8 3351
imp 18745 89
all 18746
imp 18747 89
= 59 9300
imp 18749 89
all 18750
imp 18751 89
imp 18752 6194
imp 329 18753
imp 18748 18754
all 18755
= 13854 18332
imp 18757 89
all 18758
imp 18759 89
* 4117 3351
* 18761 1
= 18762 18332
imp 18763 89
all 18764
imp 18765 89
imp 18760 18766
* 6663 8156
s 18768
= 1617 18769
imp 18770 89
all 18771
imp 18772 89
* 1 18769
+ 18774 264
= 8731 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 18773 18780
imp 18781 89
+ 908 1636
* 18783 18783
+ 18784 908
+ 1150 18785
* 18786 18786
+ 18787 1150
+ 1169 18788
* 18789 18789
+ 18790 1169
+ 1494 18791
* 18792 18792
+ 18793 1494
s 18794
+ 18795 1
= 18796 4128
imp 18797 89
all 18798
imp 18799 89
+ 4133 18794
= 17 18801
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 18800 18806
imp 18807 89
imp 18808 89
imp 18782 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
* 4844 1581
s 18818
* 18819 5
s 18820
= 1688 18821
imp 18822 89
all 18823
imp 18824 89
* 1 18821
+ 18826 1686
= 17 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 18825 18832
imp 18833 89
imp 18834 89
imp 18782 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
+ 6972 1
= 18844 51
imp 18845 89
all 18846
imp 18847 89
imp 18848 407
imp 10491 1756
imp 18850 89
imp 18851 89
imp 943 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18860 1769
imp 18861 89
imp 18862 89
all 18863
imp 18864 89
* 6972 1
= 18866 5
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
imp 1779 18871
imp 12261 18872
imp 18873 89
imp 18865 18874
imp 18875 89
imp 18876 89
imp 1723 18877
imp 18878 89
imp 18879 89
imp 18849 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18848 432
imp 1428 10488
all 18887
all 18888
imp 18889 1463
imp 18890 89
imp 18891 89
imp 943 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18900 12474
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 12480 18871
imp 12261 18906
imp 18907 89
imp 18905 18908
imp 18909 89
imp 18910 89
imp 12543 18911
imp 18912 89
imp 18913 89
imp 18886 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 125
imp 18885 18920
all 18921
all 18922
imp 18860 1846
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 1852 18871
imp 12261 18929
imp 18930 89
imp 18928 18931
imp 18932 89
imp 18933 89
imp 1844 18934
imp 18935 89
imp 18936 89
imp 18849 18937
imp 18938 89
imp 18939 89
all 18940
imp 18941 89
imp 18900 12427
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 12433 18871
imp 12261 18948
imp 18949 89
imp 18947 18950
imp 18951 89
imp 18952 89
imp 12495 18953
imp 18954 89
imp 18955 89
imp 18886 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 125
imp 18942 18962
all 18963
all 18964
imp 18965 89
imp 18923 18966
imp 18967 89
imp 18843 18968
imp 18817 18969
imp 18767 18970
imp 18756 18971
imp 18744 18972
imp 16586 18973
imp 18739 18974
imp 18735 18975
all 18976
all 18977
all 18978
all 18979
all 18980
all 18981
all 18982
+ 5979 1
= 18984 10574
imp 18985 89
all 18986
imp 18987 89
= 18984 4117
imp 18989 89
all 18990
imp 18991 89
+ 18567 1
= 18993 11001
imp 18994 89
all 18995
imp 18996 89
= 8 4117
imp 18998 89
all 18999
imp 19000 89
= 59 9830
imp 19002 89
all 19003
imp 19004 89
imp 19005 6876
imp 329 19006
imp 19001 19007
all 19008
= 18164 18566
imp 19010 89
all 19011
imp 19012 89
* 4844 4117
* 19014 1
= 19015 18566
imp 19016 89
all 19017
imp 19018 89
imp 19013 19019
* 7332 8731
s 19021
= 1617 19022
imp 19023 89
all 19024
imp 19025 89
* 1 19022
+ 19027 264
= 9300 19028
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
imp 19026 19033
imp 19034 89
+ 1169 1639
* 19036 19036
+ 19037 1169
+ 1494 19038
* 19039 19039
+ 19040 1494
+ 1689 19041
* 19042 19042
+ 19043 1689
s 19044
+ 19045 1
= 19046 4855
imp 19047 89
all 19048
imp 19049 89
+ 4860 19044
= 17 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 19050 19056
imp 19057 89
imp 19058 89
imp 19035 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
* 5580 1591
s 19068
* 19069 5
s 19070
= 1688 19071
imp 19072 89
all 19073
imp 19074 89
* 1 19071
+ 19076 1686
= 17 19077
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 19075 19082
imp 19083 89
imp 19084 89
imp 19035 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
+ 7610 1
= 19094 51
imp 19095 89
all 19096
imp 19097 89
imp 19098 407
imp 10919 1756
imp 19100 89
imp 19101 89
imp 943 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 1769
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
* 7610 1
= 19116 5
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
imp 1779 19121
imp 16305 19122
imp 19123 89
imp 19115 19124
imp 19125 89
imp 19126 89
imp 1723 19127
imp 19128 89
imp 19129 89
imp 19099 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
imp 19098 432
imp 1428 10916
all 19137
all 19138
imp 19139 1463
imp 19140 89
imp 19141 89
imp 943 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 12522
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 12528 19121
imp 16305 19156
imp 19157 89
imp 19155 19158
imp 19159 89
imp 19160 89
imp 12591 19161
imp 19162 89
imp 19163 89
imp 19136 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 19169 125
imp 19135 19170
all 19171
all 19172
imp 19110 1846
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 1852 19121
imp 16305 19179
imp 19180 89
imp 19178 19181
imp 19182 89
imp 19183 89
imp 1844 19184
imp 19185 89
imp 19186 89
imp 19099 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
imp 19150 12474
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
imp 12480 19121
imp 16305 19198
imp 19199 89
imp 19197 19200
imp 19201 89
imp 19202 89
imp 12543 19203
imp 19204 89
imp 19205 89
imp 19136 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 19211 125
imp 19192 19212
all 19213
all 19214
imp 19215 89
imp 19173 19216
imp 19217 89
imp 19093 19218
imp 19067 19219
imp 19020 19220
imp 19009 19221
imp 18997 19222
imp 16894 19223
imp 18992 19224
imp 18988 19225
all 19226
all 19227
all 19228
all 19229
all 19230
all 19231
all 19232
all 19233
+ 6663 1
= 19235 11001
imp 19236 89
all 19237
imp 19238 89
= 19235 4844
imp 19240 89
all 19241
imp 19242 89
+ 18819 1
= 19244 11405
imp 19245 89
all 19246
imp 19247 89
= 8 4844
imp 19249 89
all 19250
imp 19251 89
= 59 10337
imp 19253 89
all 19254
imp 19255 89
imp 19256 1595
imp 329 19257
imp 19252 19258
all 19259
= 18380 18818
imp 19261 89
all 19262
imp 19263 89
* 5580 4844
* 19265 1
= 19266 18818
imp 19267 89
all 19268
imp 19269 89
imp 19264 19270
* 7865 9300
s 19272
= 1617 19273
imp 19274 89
all 19275
imp 19276 89
* 1 19273
+ 19278 264
= 9830 19279
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 19277 19284
imp 19285 89
+ 1689 1642
* 19287 19287
+ 19288 1689
+ 1108 19289
* 19290 19290
+ 19291 1108
s 19292
+ 19293 1
= 19294 5591
imp 19295 89
all 19296
imp 19297 89
+ 5596 19292
= 17 19299
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
imp 19298 19304
imp 19305 89
imp 19306 89
imp 19286 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
* 6293 1724
s 19316
* 19317 5
s 19318
= 1688 19319
imp 19320 89
all 19321
imp 19322 89
* 1 19319
+ 19324 1686
= 17 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19323 19330
imp 19331 89
imp 19332 89
imp 19286 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
+ 8156 1
= 19342 51
imp 19343 89
all 19344
imp 19345 89
imp 19346 407
imp 11347 1756
imp 19348 89
imp 19349 89
imp 943 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 19358 1769
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
* 8156 1
= 19364 5
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 1779 19369
imp 16426 19370
imp 19371 89
imp 19363 19372
imp 19373 89
imp 19374 89
imp 1723 19375
imp 19376 89
imp 19377 89
imp 19347 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19346 432
imp 1428 11344
all 19385
all 19386
imp 19387 1463
imp 19388 89
imp 19389 89
imp 943 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 12570
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 12576 19369
imp 16426 19404
imp 19405 89
imp 19403 19406
imp 19407 89
imp 19408 89
imp 12663 19409
imp 19410 89
imp 19411 89
imp 19384 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
imp 19417 125
imp 19383 19418
all 19419
all 19420
imp 19358 1846
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 1852 19369
imp 16426 19427
imp 19428 89
imp 19426 19429
imp 19430 89
imp 19431 89
imp 1844 19432
imp 19433 89
imp 19434 89
imp 19347 19435
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
imp 19398 12522
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 12528 19369
imp 16426 19446
imp 19447 89
imp 19445 19448
imp 19449 89
imp 19450 89
imp 12591 19451
imp 19452 89
imp 19453 89
imp 19384 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19459 125
imp 19440 19460
all 19461
all 19462
imp 19463 89
imp 19421 19464
imp 19465 89
imp 19341 19466
imp 19315 19467
imp 19271 19468
imp 19260 19469
imp 19248 19470
imp 17036 19471
imp 19243 19472
imp 19239 19473
all 19474
all 19475
all 19476
all 19477
all 19478
all 19479
all 19480
all 19481
all 19482
+ 7332 1
= 19484 11405
imp 19485 89
all 19486
imp 19487 89
= 19484 5580
imp 19489 89
all 19490
imp 19491 89
+ 19069 1
= 19493 11765
imp 19494 89
all 19495
imp 19496 89
= 8 5580
imp 19498 89
all 19499
imp 19500 89
= 59 10765
imp 19502 89
all 19503
imp 19504 89
imp 19505 8074
imp 329 19506
imp 19501 19507
all 19508
= 18614 19068
imp 19510 89
all 19511
imp 19512 89
* 6293 5580
* 19514 1
= 19515 19068
imp 19516 89
all 19517
imp 19518 89
imp 19513 19519
* 8473 9830
s 19521
= 1617 19522
imp 19523 89
all 19524
imp 19525 89
* 1 19522
+ 19527 264
= 10337 19528
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
imp 19526 19533
imp 19534 89
+ 1177 1645
* 19536 19536
+ 19537 1177
s 19538
+ 19539 1
= 19540 6304
imp 19541 89
all 19542
imp 19543 89
+ 6309 19538
= 17 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
imp 19544 19550
imp 19551 89
imp 19552 89
imp 19535 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
* 6972 2994
s 19562
* 19563 5
s 19564
= 1688 19565
imp 19566 89
all 19567
imp 19568 89
* 1 19565
+ 19570 1686
= 17 19571
imp 19572 89
all 19573
imp 19574 89
imp 19575 89
imp 19569 19576
imp 19577 89
imp 19578 89
imp 19535 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
+ 8731 1
= 19588 51
imp 19589 89
all 19590
imp 19591 89
imp 19592 407
imp 11728 1756
imp 19594 89
imp 19595 89
imp 943 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 1769
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
= 297 8731
imp 19610 89
all 19611
imp 19612 89
* 8731 1
= 19614 5
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 1779 19619
imp 19613 19620
imp 19621 89
imp 19609 19622
imp 19623 89
imp 19624 89
imp 1723 19625
imp 19626 89
imp 19627 89
imp 19593 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19592 432
imp 1428 11725
all 19635
all 19636
imp 19637 1463
imp 19638 89
imp 19639 89
imp 943 19640
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 12635
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 12641 19619
imp 19613 19654
imp 19655 89
imp 19653 19656
imp 19657 89
imp 19658 89
imp 12749 19659
imp 19660 89
imp 19661 89
imp 19634 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 125
imp 19633 19668
all 19669
all 19670
imp 19604 1846
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 1852 19619
imp 19613 19677
imp 19678 89
imp 19676 19679
imp 19680 89
imp 19681 89
imp 1844 19682
imp 19683 89
imp 19684 89
imp 19593 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19648 1870
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 1876 19619
imp 19613 19696
imp 19697 89
imp 19695 19698
imp 19699 89
imp 19700 89
imp 1868 19701
imp 19702 89
imp 19703 89
imp 19634 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 125
imp 19690 19710
all 19711
all 19712
imp 19713 89
imp 19671 19714
imp 19715 89
imp 19587 19716
imp 19561 19717
imp 19520 19718
imp 19509 19719
imp 19497 19720
imp 17149 19721
imp 19492 19722
imp 19488 19723
all 19724
all 19725
all 19726
all 19727
all 19728
all 19729
all 19730
all 19731
all 19732
all 19733
+ 7865 1
= 19735 11765
imp 19736 89
all 19737
imp 19738 89
= 19735 6293
imp 19740 89
all 19741
imp 19742 89
+ 19317 1
= 19744 12019
imp 19745 89
all 19746
imp 19747 89
= 8 6293
imp 19749 89
all 19750
imp 19751 89
= 59 11192
imp 19753 89
all 19754
imp 19755 89
imp 19756 8677
imp 329 19757
imp 19752 19758
all 19759
= 18866 19316
imp 19761 89
all 19762
imp 19763 89
* 6972 6293
* 19765 1
= 19766 19316
imp 19767 89
all 19768
imp 19769 89
imp 19764 19770
* 9049 10337
s 19772
= 1617 19773
imp 19774 89
all 19775
imp 19776 89
* 1 19773
+ 19778 264
= 10765 19779
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 19777 19784
imp 19785 89
imp 19786 6997
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
* 7610 3785
s 19795
* 19796 5
s 19797
= 1688 19798
imp 19799 89
all 19800
imp 19801 89
* 1 19798
+ 19803 1686
= 17 19804
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 19802 19809
imp 19810 89
imp 19811 89
imp 19786 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
+ 9300 1
= 19821 51
imp 19822 89
all 19823
imp 19824 89
imp 19825 407
imp 11986 1756
imp 19827 89
imp 19828 89
imp 943 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 19837 1769
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
= 297 9300
imp 19843 89
all 19844
imp 19845 89
* 9300 1
= 19847 5
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 1779 19852
imp 19846 19853
imp 19854 89
imp 19842 19855
imp 19856 89
imp 19857 89
imp 1723 19858
imp 19859 89
imp 19860 89
imp 19826 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19825 432
imp 1428 11983
all 19868
all 19869
imp 19870 1463
imp 19871 89
imp 19872 89
imp 943 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
all 19879
imp 19880 89
imp 19881 1818
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 1824 19852
imp 19846 19887
imp 19888 89
imp 19886 19889
imp 19890 89
imp 19891 89
imp 1802 19892
imp 19893 89
imp 19894 89
imp 19867 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 19900 125
imp 19866 19901
all 19902
all 19903
imp 19837 1846
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 1852 19852
imp 19846 19910
imp 19911 89
imp 19909 19912
imp 19913 89
imp 19914 89
imp 1844 19915
imp 19916 89
imp 19917 89
imp 19826 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 19881 1870
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 1876 19852
imp 19846 19929
imp 19930 89
imp 19928 19931
imp 19932 89
imp 19933 89
imp 1868 19934
imp 19935 89
imp 19936 89
imp 19867 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 125
imp 19923 19943
all 19944
all 19945
imp 19946 89
imp 19904 19947
imp 19948 89
imp 19820 19949
imp 19794 19950
imp 19771 19951
imp 19760 19952
imp 19748 19953
imp 17233 19954
imp 19743 19955
imp 19739 19956
all 19957
all 19958
all 19959
all 19960
all 19961
all 19962
all 19963
all 19964
all 19965
all 19966
all 19967
+ 8473 1
= 19969 12019
imp 19970 89
all 19971
imp 19972 89
= 19969 6972
imp 19974 89
all 19975
imp 19976 89
* 6972 908
s 19978
+ 19979 1
= 19980 16025
imp 19981 89
all 19982
imp 19983 89
= 8 6972
imp 19985 89
all 19986
imp 19987 89
= 59 11582
imp 19989 89
all 19990
imp 19991 89
imp 19992 1599
imp 329 19993
imp 19988 19994
all 19995
= 19116 19978
imp 19997 89
all 19998
imp 19999 89
* 7610 6972
* 20001 1
= 20002 19978
imp 20003 89
all 20004
imp 20005 89
imp 20000 20006
* 9615 10765
s 20008
= 1617 20009
imp 20010 89
all 20011
imp 20012 89
* 1 20009
+ 20014 264
= 11192 20015
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 20013 20020
imp 20021 89
imp 20022 1666
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
* 8156 1169
s 20031
* 20032 5
s 20033
= 1688 20034
imp 20035 89
all 20036
imp 20037 89
* 1 20034
+ 20039 1686
= 17 20040
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
imp 20038 20045
imp 20046 89
imp 20047 89
imp 20022 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
+ 9830 1
= 20057 51
imp 20058 89
all 20059
imp 20060 89
imp 20061 407
imp 12223 1756
imp 20063 89
imp 20064 89
imp 943 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 20073 1769
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
= 297 9830
imp 20079 89
all 20080
imp 20081 89
* 9830 1
= 20083 5
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 1779 20088
imp 20082 20089
imp 20090 89
imp 20078 20091
imp 20092 89
imp 20093 89
imp 1723 20094
imp 20095 89
imp 20096 89
imp 20062 20097
imp 20098 89
imp 20099 89
all 20100
imp 20101 89
imp 20061 432
imp 1428 12220
all 20104
all 20105
imp 20106 1463
imp 20107 89
imp 20108 89
imp 943 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
imp 20117 1818
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 1824 20088
imp 20082 20123
imp 20124 89
imp 20122 20125
imp 20126 89
imp 20127 89
imp 1802 20128
imp 20129 89
imp 20130 89
imp 20103 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 125
imp 20102 20137
all 20138
all 20139
imp 20073 1846
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 1852 20088
imp 20082 20146
imp 20147 89
imp 20145 20148
imp 20149 89
imp 20150 89
imp 1844 20151
imp 20152 89
imp 20153 89
imp 20062 20154
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
imp 20117 1870
imp 20160 89
imp 20161 89
all 20162
imp 20163 89
imp 1876 20088
imp 20082 20165
imp 20166 89
imp 20164 20167
imp 20168 89
imp 20169 89
imp 1868 20170
imp 20171 89
imp 20172 89
imp 20103 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 125
imp 20159 20179
all 20180
all 20181
imp 20182 89
imp 20140 20183
imp 20184 89
imp 20056 20185
imp 20030 20186
imp 20007 20187
imp 19996 20188
imp 19984 20189
imp 1577 20190
imp 19977 20191
imp 19973 20192
all 20193
all 20194
all 20195
all 20196
all 20197
all 20198
all 20199
all 20200
all 20201
all 20202
all 20203
all 20204
= 1563 16025
imp 20206 89
all 20207
imp 20208 89
= 1563 7610
imp 20210 89
all 20211
imp 20212 89
* 7610 908
s 20214
+ 20215 1
= 20216 16230
imp 20217 89
all 20218
imp 20219 89
= 59 12204
imp 20221 89
all 20222
imp 20223 89
imp 20224 1599
imp 329 20225
imp 1590 20226
all 20227
= 19364 20214
imp 20229 89
all 20230
imp 20231 89
* 8156 7610
* 20233 1
= 20234 20214
imp 20235 89
all 20236
imp 20237 89
imp 20232 20238
* 1618 11192
s 20240
= 1617 20241
imp 20242 89
all 20243
imp 20244 89
* 1 20241
+ 20246 264
= 11582 20247
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
imp 20245 20252
imp 20253 89
imp 20254 1666
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
* 8731 1169
s 20263
* 20264 5
s 20265
= 1688 20266
imp 20267 89
all 20268
imp 20269 89
* 1 20266
+ 20271 1686
= 17 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 20270 20277
imp 20278 89
imp 20279 89
imp 20254 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
all 20286
imp 20287 89
+ 10337 1
= 20289 51
imp 20290 89
all 20291
imp 20292 89
imp 20293 407
imp 16197 1756
imp 20295 89
imp 20296 89
imp 943 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
imp 20305 1769
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
= 297 10337
imp 20311 89
all 20312
imp 20313 89
* 10337 1
= 20315 5
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
imp 1779 20320
imp 20314 20321
imp 20322 89
imp 20310 20323
imp 20324 89
imp 20325 89
imp 1723 20326
imp 20327 89
imp 20328 89
imp 20294 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
imp 20293 432
imp 1428 15239
all 20336
all 20337
imp 20338 1463
imp 20339 89
imp 20340 89
imp 943 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 1818
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
imp 1824 20320
imp 20314 20355
imp 20356 89
imp 20354 20357
imp 20358 89
imp 20359 89
imp 1802 20360
imp 20361 89
imp 20362 89
imp 20335 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 20368 125
imp 20334 20369
all 20370
all 20371
imp 20305 1846
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 1852 20320
imp 20314 20378
imp 20379 89
imp 20377 20380
imp 20381 89
imp 20382 89
imp 1844 20383
imp 20384 89
imp 20385 89
imp 20294 20386
imp 20387 89
imp 20388 89
all 20389
imp 20390 89
imp 20349 1870
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 1876 20320
imp 20314 20397
imp 20398 89
imp 20396 20399
imp 20400 89
imp 20401 89
imp 1868 20402
imp 20403 89
imp 20404 89
imp 20335 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
imp 20410 125
imp 20391 20411
all 20412
all 20413
imp 20414 89
imp 20372 20415
imp 20416 89
imp 20288 20417
imp 20262 20418
imp 20239 20419
imp 20228 20420
imp 20220 20421
imp 1577 20422
imp 20213 20423
imp 20209 20424
all 20425
all 20426
all 20427
all 20428
all 20429
all 20430
all 20431
all 20432
all 20433
all 20434
all 20435
all 20436
all 20437
= 9748 1564
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
= 1 1564
imp 307 20444
imp 6876 20445
all 20446
imp 20447 89
imp 6069 20448
imp 20449 89
= 7 1591
imp 20451 89
all 20452
imp 20453 89
* 3785 5
+ 17 20455
+ 51 12814
= 20456 20457
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
imp 11124 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
imp 20454 20471
imp 362 20472
all 20473
= 190 2892
imp 20475 89
all 20476
imp 20477 89
imp 20478 8387
all 20479
all 20480
= 678 6304
imp 20482 89
all 20483
imp 20484 89
+ 6309 133
= 17 20486
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
imp 20485 20491
imp 20492 89
imp 20493 89
imp 20481 20494
imp 20495 89
imp 20496 89
imp 943 20497
imp 20498 89
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
all 20503
imp 20504 89
* 2994 5
+ 17 20506
+ 51 12728
= 20507 20508
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
imp 20505 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
= 15033 15503
imp 20522 89
all 20523
imp 20524 89
+ 15508 2994
= 3344 20526
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
imp 20525 20531
imp 20532 89
imp 15389 11471
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
imp 20533 20542
imp 20543 89
imp 20544 89
imp 15501 20545
imp 20546 89
imp 20547 89
imp 15465 20548
imp 20549 89
imp 20550 89
imp 15450 20551
imp 20552 89
= 190 3344
imp 20554 89
all 20555
imp 20556 89
imp 20557 8963
all 20558
all 20559
= 678 6983
imp 20561 89
all 20562
imp 20563 89
+ 6988 133
= 17 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
imp 20572 89
imp 20560 20573
imp 20574 89
imp 20575 89
imp 943 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20584 20465
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
= 7 1724
imp 20590 89
all 20591
imp 20592 89
* 2892 5
+ 17 20594
+ 51 13178
= 20595 20596
imp 20597 89
all 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
imp 11528 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
imp 20593 20610
imp 362 20611
all 20612
= 1563 16230
imp 20614 89
all 20615
imp 20616 89
s 12204
= 1580 20618
imp 20619 89
all 20620
imp 20621 89
= 59 15223
imp 20623 89
all 20624
imp 20625 89
imp 20626 1599
imp 329 20627
imp 1590 20628
all 20629
= 19614 1578
imp 20631 89
all 20632
imp 20633 89
* 20263 1
= 20635 1578
imp 20636 89
all 20637
imp 20638 89
imp 20634 20639
* 1618 11582
s 20641
= 1617 20642
imp 20643 89
all 20644
imp 20645 89
* 1 20642
+ 20647 264
= 12204 20648
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 20646 20653
imp 20654 89
imp 20655 1666
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
imp 20655 1707
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
+ 10765 1
= 20672 51
imp 20673 89
all 20674
imp 20675 89
imp 20676 407
imp 16388 1756
imp 20678 89
imp 20679 89
imp 943 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 1769
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
= 297 10765
imp 20694 89
all 20695
imp 20696 89
* 10765 1
= 20698 5
imp 20699 89
all 20700
imp 20701 89
imp 20702 89
imp 1779 20703
imp 20697 20704
imp 20705 89
imp 20693 20706
imp 20707 89
imp 20708 89
imp 1723 20709
imp 20710 89
imp 20711 89
imp 20677 20712
imp 20713 89
imp 20714 89
all 20715
imp 20716 89
imp 20676 432
imp 1428 15337
all 20719
all 20720
imp 20721 1463
imp 20722 89
imp 20723 89
imp 943 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20732 1818
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 1824 20703
imp 20697 20738
imp 20739 89
imp 20737 20740
imp 20741 89
imp 20742 89
imp 1802 20743
imp 20744 89
imp 20745 89
imp 20718 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 125
imp 20717 20752
all 20753
all 20754
imp 20688 1846
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 1852 20703
imp 20697 20761
imp 20762 89
imp 20760 20763
imp 20764 89
imp 20765 89
imp 1844 20766
imp 20767 89
imp 20768 89
imp 20677 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
imp 20732 1870
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 1876 20703
imp 20697 20780
imp 20781 89
imp 20779 20782
imp 20783 89
imp 20784 89
imp 1868 20785
imp 20786 89
imp 20787 89
imp 20718 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
imp 20793 125
imp 20774 20794
all 20795
all 20796
imp 20797 89
imp 20755 20798
imp 20799 89
imp 20671 20800
imp 20663 20801
imp 20640 20802
imp 20630 20803
imp 20622 20804
imp 1577 20805
imp 1573 20806
imp 20617 20807
all 20808
all 20809
all 20810
all 20811
all 20812
all 20813
all 20814
all 20815
all 20816
all 20817
all 20818
all 20819
all 20820
all 20821
imp 12647 20822
imp 329 20823
imp 20613 20824
imp 20589 20825
imp 17149 20826
imp 13348 20827
imp 11495 20828
imp 20553 20829
imp 1937 20830
= 3344 278
imp 20832 11752
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
= 15206 15649
imp 20841 89
all 20842
imp 20843 89
+ 15654 2892
= 3351 20845
imp 20846 89
all 20847
imp 20848 89
imp 20849 89
imp 20844 20850
imp 20851 89
= 15127 15700
imp 20853 89
all 20854
imp 20855 89
+ 15705 3785
= 3351 20857
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 20856 20862
imp 20863 89
imp 15442 11831
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 20864 20873
imp 20874 89
imp 20875 89
imp 15698 20876
imp 20877 89
imp 20878 89
imp 20852 20879
imp 20880 89
imp 20881 89
imp 20840 20882
imp 20883 89
imp 18414 20604
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
* 3344 5
+ 17 20890
+ 51 13480
= 20891 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
imp 11888 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 392 20906
imp 362 20907
all 20908
= 1563 20618
imp 20910 89
all 20911
imp 20912 89
s 15223
= 1580 20914
imp 20915 89
all 20916
imp 20917 89
= 59 15321
imp 20919 89
all 20920
imp 20921 89
imp 20922 1599
imp 329 20923
imp 1590 20924
all 20925
* 1618 12204
s 20927
= 1617 20928
imp 20929 89
all 20930
imp 20931 89
* 1 20928
+ 20933 264
= 15223 20934
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
imp 20932 20939
imp 20940 89
imp 20941 1666
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20941 1707
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
+ 11192 1
= 20958 51
imp 20959 89
all 20960
imp 20961 89
imp 20962 407
imp 948 15584
all 20964
all 20965
imp 20966 1756
imp 20967 89
imp 20968 89
imp 943 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 20977 1769
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
= 297 11192
imp 20983 89
all 20984
imp 20985 89
* 11192 1
= 20987 5
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 1779 20992
imp 20986 20993
imp 20994 89
imp 20982 20995
imp 20996 89
imp 20997 89
imp 1723 20998
imp 20999 89
imp 21000 89
imp 20963 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 20962 432
imp 1428 15584
all 21008
all 21009
imp 21010 1463
imp 21011 89
imp 21012 89
imp 943 21013
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 1818
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 1824 20992
imp 20986 21027
imp 21028 89
imp 21026 21029
imp 21030 89
imp 21031 89
imp 1802 21032
imp 21033 89
imp 21034 89
imp 21007 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 21040 125
imp 21006 21041
all 21042
all 21043
imp 20977 1846
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 1852 20992
imp 20986 21050
imp 21051 89
imp 21049 21052
imp 21053 89
imp 21054 89
imp 1844 21055
imp 21056 89
imp 21057 89
imp 20963 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 21021 1870
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 1876 20992
imp 20986 21069
imp 21070 89
imp 21068 21071
imp 21072 89
imp 21073 89
imp 1868 21074
imp 21075 89
imp 21076 89
imp 21007 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 21082 125
imp 21063 21083
all 21084
all 21085
imp 21086 89
imp 21044 21087
imp 21088 89
imp 20957 21089
imp 20949 21090
imp 1615 21091
imp 20926 21092
imp 20918 21093
imp 1577 21094
imp 1573 21095
imp 20913 21096
all 21097
all 21098
all 21099
all 21100
all 21101
all 21102
all 21103
all 21104
all 21105
all 21106
all 21107
all 21108
all 21109
all 21110
imp 12733 21111
imp 329 21112
imp 20909 21113
imp 20889 21114
imp 437 21115
imp 13457 21116
imp 11855 21117
imp 20884 21118
imp 1937 21119
all 21120
= 3351 278
imp 21122 12010
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
* 51 3351
s 21131
= 18731 21132
imp 21133 89
all 21134
imp 21135 89
* 1 21132
+ 21137 3344
= 4117 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 21136 21143
imp 21144 89
* 370 5580
s 21146
= 190 21147
imp 21148 89
all 21149
imp 21150 89
* 1 21147
+ 21152 17
= 6293 21153
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 21151 21158
imp 21159 89
* 1090 5580
s 21161
= 7 21162
imp 21163 89
all 21164
imp 21165 89
* 1 21162
+ 21167 5
= 6293 21168
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 21166 21173
imp 21174 89
imp 21175 12060
imp 21160 21176
imp 15856 21177
all 21178
all 21179
all 21180
* 7332 3351
s 21182
= 15206 21183
imp 21184 89
all 21185
imp 21186 89
* 1 21183
+ 21188 2892
= 4117 21189
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 21187 21194
imp 21195 89
imp 20832 12070
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
imp 21196 21205
imp 21206 89
imp 21207 89
imp 21181 21208
imp 21209 89
imp 21210 89
imp 21145 21211
imp 21212 89
imp 21213 89
imp 21130 21214
imp 21215 89
imp 18648 1484
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 12127 1551
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 392 21227
imp 362 21228
all 21229
= 1563 20914
imp 21231 89
all 21232
imp 21233 89
s 15321
= 1580 21235
imp 21236 89
all 21237
imp 21238 89
= 59 15568
imp 21240 89
all 21241
imp 21242 89
imp 21243 1599
imp 329 21244
imp 1590 21245
all 21246
* 1618 15223
s 21248
= 1617 21249
imp 21250 89
all 21251
imp 21252 89
* 1 21249
+ 21254 264
= 15321 21255
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
imp 21253 21260
imp 21261 89
imp 21262 1666
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21262 1707
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21278 1897
imp 21270 21279
imp 1615 21280
imp 21247 21281
imp 21239 21282
imp 1577 21283
imp 1573 21284
imp 21234 21285
all 21286
all 21287
all 21288
all 21289
all 21290
all 21291
all 21292
all 21293
all 21294
all 21295
all 21296
all 21297
all 21298
all 21299
imp 1561 21300
imp 329 21301
imp 21230 21302
imp 21221 21303
imp 437 21304
imp 1424 21305
imp 12094 21306
imp 21216 21307
imp 1937 21308
all 21309
all 21310
= 4117 278
imp 21312 16012
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
* 51 4117
s 21321
= 18984 21322
imp 21323 89
all 21324
imp 21325 89
* 1 21322
+ 21327 3351
= 4844 21328
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
imp 21326 21333
imp 21334 89
* 370 6293
s 21336
= 190 21337
imp 21338 89
all 21339
imp 21340 89
* 1 21337
+ 21342 17
= 6972 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 21341 21348
imp 21349 89
* 1090 6293
s 21351
= 7 21352
imp 21353 89
all 21354
imp 21355 89
* 1 21352
+ 21357 5
= 6972 21358
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
imp 21356 21363
imp 21364 89
imp 21365 16066
imp 21350 21366
imp 16024 21367
all 21368
all 21369
all 21370
* 7865 4117
s 21372
= 657 21373
imp 21374 89
all 21375
imp 21376 89
* 1 21373
+ 21378 148
= 4844 21379
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 21377 21384
imp 21385 89
imp 1385 16091
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
imp 21386 21395
imp 21396 89
imp 21397 89
imp 21371 21398
imp 21399 89
imp 21400 89
imp 21335 21401
imp 21402 89
imp 21403 89
imp 21320 21404
imp 21405 89
imp 18900 1484
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 12294 1551
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
imp 392 21417
imp 362 21418
all 21419
= 1563 21235
imp 21421 89
all 21422
imp 21423 89
s 15568
= 1580 21425
imp 21426 89
all 21427
imp 21428 89
= 59 15765
imp 21430 89
all 21431
imp 21432 89
imp 21433 1599
imp 329 21434
imp 1590 21435
all 21436
* 1618 15321
s 21438
= 1617 21439
imp 21440 89
all 21441
imp 21442 89
* 1 21439
+ 21444 264
= 15568 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
imp 21443 21450
imp 21451 89
imp 21452 1666
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
all 21458
imp 21459 89
imp 21452 1707
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21468 1897
imp 21460 21469
imp 1615 21470
imp 21437 21471
imp 21429 21472
imp 1577 21473
imp 1573 21474
imp 21424 21475
all 21476
all 21477
all 21478
all 21479
all 21480
all 21481
all 21482
all 21483
all 21484
all 21485
all 21486
all 21487
all 21488
all 21489
imp 1561 21490
imp 329 21491
imp 21420 21492
imp 21411 21493
imp 437 21494
imp 1424 21495
imp 12261 21496
imp 21406 21497
imp 1937 21498
all 21499
all 21500
all 21501
imp 907 16221
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
* 51 4844
s 21511
= 1051 21512
imp 21513 89
all 21514
imp 21515 89
* 1 21512
+ 21517 522
= 5580 21518
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 21516 21523
imp 21524 89
= 678 8156
imp 21526 89
all 21527
imp 21528 89
* 370 6972
s 21530
= 190 21531
imp 21532 89
all 21533
imp 21534 89
* 1 21531
+ 21536 17
= 7610 21537
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 21535 21542
imp 21543 89
* 1090 6972
s 21545
= 7 21546
imp 21547 89
all 21548
imp 21549 89
* 1 21546
+ 21551 5
= 7610 21552
imp 21553 89
all 21554
imp 21555 89
imp 21556 89
imp 21550 21557
imp 21558 89
imp 21559 16271
imp 21544 21560
imp 21529 21561
all 21562
all 21563
all 21564
* 8473 4844
s 21566
= 657 21567
imp 21568 89
all 21569
imp 21570 89
* 1 21567
+ 21572 148
= 5580 21573
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
imp 21571 21578
imp 21579 89
imp 1385 16281
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
imp 21580 21589
imp 21590 89
imp 21591 89
imp 21565 21592
imp 21593 89
imp 21594 89
imp 21525 21595
imp 21596 89
imp 21597 89
imp 21510 21598
imp 21599 89
imp 19150 1484
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 1493 11344
all 21606
all 21607
imp 21608 1528
imp 21609 89
imp 21610 89
imp 943 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21619 1551
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
imp 392 21625
imp 362 21626
all 21627
= 1563 21425
imp 21629 89
all 21630
imp 21631 89
s 15765
= 1580 21633
imp 21634 89
all 21635
imp 21636 89
= 59 15935
imp 21638 89
all 21639
imp 21640 89
imp 21641 1599
imp 329 21642
imp 1590 21643
all 21644
* 1618 15568
s 21646
= 1617 21647
imp 21648 89
all 21649
imp 21650 89
* 1 21647
+ 21652 264
= 15765 21653
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 21651 21658
imp 21659 89
imp 21660 1666
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21660 1707
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 1897
imp 21668 21677
imp 1615 21678
imp 21645 21679
imp 21637 21680
imp 1577 21681
imp 1573 21682
imp 21632 21683
all 21684
all 21685
all 21686
all 21687
all 21688
all 21689
all 21690
all 21691
all 21692
all 21693
all 21694
all 21695
all 21696
all 21697
imp 1561 21698
imp 329 21699
imp 21628 21700
imp 21605 21701
imp 437 21702
imp 1424 21703
imp 16305 21704
imp 21600 21705
imp 1937 21706
all 21707
all 21708
all 21709
all 21710
imp 11409 16408
all 21712
all 21713
imp 21714 89
imp 907 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
= 6293 1060
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
imp 1057 21728
imp 21729 89
= 678 8731
imp 21731 89
all 21732
imp 21733 89
= 8156 1082
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
imp 1079 21739
imp 21740 89
= 8156 1098
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 1096 21746
imp 21747 89
= 190 20618
imp 21749 89
all 21750
imp 21751 89
= 1131 12204
imp 21753 89
all 21754
imp 21755 89
imp 21756 1140
imp 21757 89
imp 21758 89
imp 1130 21759
imp 21760 89
imp 21761 1285
imp 21761 89
imp 21763 1336
imp 21764 89
imp 21762 21765
imp 21766 89
imp 928 21767
imp 21752 21768
all 21769
all 21770
imp 21771 89
imp 1107 21772
imp 21773 89
imp 21774 89
imp 1106 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21748 21789
imp 21741 21790
imp 21734 21791
all 21792
all 21793
all 21794
* 9049 809
s 21796
= 657 21797
imp 21798 89
all 21799
imp 21800 89
* 1 21797
+ 21802 148
= 6293 21803
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 21801 21808
imp 21809 89
imp 11409 1386
all 21811
all 21812
imp 21813 89
imp 1385 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
imp 21810 21823
imp 21824 89
imp 21825 89
imp 21795 21826
imp 21827 89
imp 21828 89
imp 21730 21829
imp 21830 89
imp 21831 89
imp 21723 21832
imp 21833 89
imp 19398 1484
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 1493 11725
all 21840
all 21841
imp 21842 1528
imp 21843 89
imp 21844 89
imp 943 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 21853 1551
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 392 21859
imp 362 21860
all 21861
= 1563 21633
imp 21863 89
all 21864
imp 21865 89
s 15935
= 1580 21867
imp 21868 89
all 21869
imp 21870 89
= 59 16120
imp 21872 89
all 21873
imp 21874 89
imp 21875 1599
imp 329 21876
imp 1590 21877
all 21878
= 15935 1626
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 1624 21884
imp 21885 89
imp 21886 1666
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21886 1707
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 1897
imp 21894 21903
imp 1615 21904
imp 21879 21905
imp 21871 21906
imp 1577 21907
imp 1573 21908
imp 21866 21909
all 21910
all 21911
all 21912
all 21913
all 21914
all 21915
all 21916
all 21917
all 21918
all 21919
all 21920
all 21921
all 21922
all 21923
imp 1561 21924
imp 329 21925
imp 21862 21926
imp 21839 21927
imp 437 21928
imp 1424 21929
imp 16426 21930
imp 21834 21931
imp 1937 21932
all 21933
all 21934
all 21935
all 21936
all 21937
imp 20966 989
imp 21939 89
imp 21940 89
imp 943 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
all 21947
imp 21948 89
imp 21949 1029
imp 21950 89
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 928 21957
imp 11769 21958
all 21959
all 21960
imp 21961 89
imp 907 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
= 678 9300
imp 21971 89
all 21972
imp 21973 89
= 190 20914
imp 21975 89
all 21976
imp 21977 89
= 1131 15223
imp 21979 89
all 21980
imp 21981 89
imp 21982 1140
imp 21983 89
imp 21984 89
imp 1130 21985
imp 21986 89
imp 21987 1285
imp 21987 89
imp 21989 1336
imp 21990 89
imp 21988 21991
imp 21992 89
imp 928 21993
imp 21978 21994
all 21995
all 21996
imp 21997 89
imp 1107 21998
imp 21999 89
imp 22000 89
imp 1106 22001
imp 22002 89
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 1105 22015
imp 1089 22016
imp 21974 22017
all 22018
all 22019
all 22020
* 9615 809
s 22022
= 657 22023
imp 22024 89
all 22025
imp 22026 89
* 1 22023
+ 22028 148
= 1058 22029
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
imp 22027 22034
imp 22035 89
imp 11769 1386
all 22037
all 22038
imp 22039 89
imp 1385 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
imp 22036 22049
imp 22050 89
imp 22051 89
imp 22021 22052
imp 22053 89
imp 22054 89
imp 1067 22055
imp 22056 89
imp 22057 89
imp 21970 22058
imp 22059 89
imp 19648 1484
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
imp 1493 11983
all 22066
all 22067
imp 22068 1528
imp 22069 89
imp 22070 89
imp 943 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 22079 1551
imp 22080 89
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
imp 392 22085
imp 362 22086
all 22087
= 1563 21867
imp 22089 89
all 22090
imp 22091 89
s 16120
= 1580 22093
imp 22094 89
all 22095
imp 22096 89
= 59 16310
imp 22098 89
all 22099
imp 22100 89
imp 22101 1599
imp 329 22102
imp 1590 22103
all 22104
imp 22105 1900
imp 22097 22106
imp 1577 22107
imp 1573 22108
imp 22092 22109
all 22110
all 22111
all 22112
all 22113
all 22114
all 22115
all 22116
all 22117
all 22118
all 22119
all 22120
all 22121
all 22122
all 22123
imp 1561 22124
imp 329 22125
imp 22088 22126
imp 22065 22127
imp 437 22128
imp 1424 22129
imp 19613 22130
imp 22060 22131
imp 1937 22132
all 22133
all 22134
all 22135
all 22136
all 22137
all 22138
imp 948 15781
all 22140
all 22141
imp 22142 989
imp 22143 89
imp 22144 89
imp 943 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
imp 22153 1029
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 928 22161
imp 12023 22162
all 22163
all 22164
imp 22165 89
imp 907 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
= 190 21235
imp 22175 89
all 22176
imp 22177 89
= 1131 15321
imp 22179 89
all 22180
imp 22181 89
imp 22182 1140
imp 22183 89
imp 22184 89
imp 1130 22185
imp 22186 89
imp 22187 1285
imp 22187 89
imp 22189 1336
imp 22190 89
imp 22188 22191
imp 22192 89
imp 928 22193
imp 22178 22194
all 22195
all 22196
imp 22197 89
imp 1107 22198
imp 22199 89
imp 22200 89
imp 1106 22201
imp 22202 89
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
all 22213
imp 22214 89
imp 1105 22215
imp 1089 22216
imp 1072 22217
all 22218
all 22219
all 22220
imp 12023 1386
all 22222
all 22223
imp 22224 89
imp 1385 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
imp 1384 22234
imp 22235 89
imp 22236 89
imp 22221 22237
imp 22238 89
imp 22239 89
imp 1067 22240
imp 22241 89
imp 22242 89
imp 22174 22243
imp 22244 89
imp 19881 1484
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 1493 12220
all 22251
all 22252
imp 22253 1528
imp 22254 89
imp 22255 89
imp 943 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 22264 1551
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
imp 392 22270
imp 362 22271
all 22272
s 16310
= 1580 22274
imp 22275 89
all 22276
imp 22277 89
= 59 16427
imp 22279 89
all 22280
imp 22281 89
imp 22282 1599
imp 329 22283
imp 1590 22284
all 22285
imp 22286 1900
imp 22278 22287
imp 1577 22288
imp 1573 22289
imp 1569 22290
all 22291
all 22292
all 22293
all 22294
all 22295
all 22296
all 22297
all 22298
all 22299
all 22300
all 22301
all 22302
all 22303
all 22304
imp 1561 22305
imp 329 22306
imp 22273 22307
imp 22250 22308
imp 437 22309
imp 1424 22310
imp 19846 22311
imp 22245 22312
imp 1937 22313
all 22314
all 22315
all 22316
all 22317
all 22318
all 22319
all 22320
imp 948 15951
all 22322
all 22323
imp 22324 989
imp 22325 89
imp 22326 89
imp 943 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22335 1029
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 928 22343
imp 913 22344
all 22345
all 22346
imp 22347 89
imp 907 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 22356 1408
imp 22357 89
imp 20117 1484
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 1493 15239
all 22364
all 22365
imp 22366 1528
imp 22367 89
imp 22368 89
imp 943 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 1551
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
imp 392 22383
imp 362 22384
all 22385
imp 22386 1921
imp 22363 22387
imp 437 22388
imp 1424 22389
imp 20082 22390
imp 22358 22391
imp 1937 22392
all 22393
all 22394
all 22395
all 22396
all 22397
all 22398
all 22399
all 22400
spec 1947 3351 12329
spec 22401 3344 22402
spec 22321 2892 22403
spec 22139 3785 22404
spec 21938 2994 22405
spec 21711 1724 22406
spec 21502 1591 22407
spec 21311 1581 22408
spec 21121 1564 22409
spec 20831 1146 22410
mp 1937 22411 12329
mp 15441 22412 12329
mp 11091 22413 12329
mp 13341 22414 12329
mp 17036 22415 12329
mp 20521 22416 12329
mp 20474 22417 12329
mp 20450 22418 12329
mp 20443 22419 12329
spec 20438 949 22420
spec 20205 1148 22421
spec 19968 522 22422
spec 19734 148 22423
spec 19483 133 22424
spec 19234 17 22425
spec 18983 5 22426
spec 18730 1 22427
spec 18495 1068 22428
spec 18278 1080 22429
spec 18045 1073 22430
spec 17868 944 22431
spec 17713 1058 22432
spec 17547 809 22433
mp 14519 22434 16576
spec 107 3341 12329
subst 16541 3341 1146 12329 22436
mp 17422 22435 22437
mp 1577 22438 16605
= 7 6663
imp 22440 89
all 22441
imp 22442 89
* 1146 1148
= 1 17393
= 17393 1
* 1 908
= 17393 22447
= 1 1147
refl 3341
law 22450
subst 22449 3341 1146 12329 22451
refl 22444
law 22453
subst 22448 1146 3341 22452 22454
subst 22446 3342 1177 12329 22455
subst 22445 22444 1177 22456 22454
subst 22443 1177 22444 22457 12329
mp 17418 22439 22458
= 297 1147
imp 22460 89
all 22461
imp 22462 89
= 59 1565
imp 22464 89
all 22465
imp 22466 89
imp 307 22449
imp 22467 22468
all 22469
imp 22470 89
imp 22463 22471
imp 22472 89
= 8 1565
imp 22474 89
all 22475
imp 22476 89
imp 11149 5475
imp 329 22478
imp 22477 22479
all 22480
= 8 1582
imp 22482 89
all 22483
imp 22484 89
imp 11553 6194
imp 329 22486
imp 22485 22487
all 22488
= 297 1565
imp 22490 89
all 22491
imp 22492 89
= 59 1582
imp 22494 89
all 22495
imp 22496 89
= 1 1565
imp 307 22498
imp 22497 22499
all 22500
imp 22501 89
imp 22493 22502
imp 22503 89
imp 11553 322
imp 329 22505
imp 17437 22506
all 22507
imp 16588 22508
imp 22504 22509
imp 22489 22510
= 8 4110
imp 22512 89
all 22513
imp 22514 89
imp 11913 305
imp 329 22516
imp 22515 22517
all 22518
= 297 1582
imp 22520 89
all 22521
imp 22522 89
= 59 4110
imp 22524 89
all 22525
imp 22526 89
= 1 1582
imp 307 22528
imp 22527 22529
all 22530
imp 22531 89
imp 22523 22532
imp 22533 89
imp 11913 322
imp 329 22535
imp 17560 22536
all 22537
imp 16592 22538
imp 22534 22539
imp 22519 22540
all 22541
imp 12148 305
imp 329 22543
imp 1958 22544
all 22545
imp 12148 322
imp 329 22547
imp 1983 22548
all 22549
imp 1979 22550
imp 1977 22551
imp 22546 22552
all 22553
all 22554
spec 1992 3344 12329
spec 22555 949 22556
spec 22542 1177 22557
spec 22511 1148 22558
mp 22481 22559 12329
mp 22473 22560 12329
mp 16578 22561 16604
mp 17412 22459 22562
= 17447 5
imp 22564 89
all 22565
imp 22566 89
imp 9959 22567
subst 22568 1177 22444 22457 12329
mp 17404 22563 22569
mp 3405 22570 12329
+ 1068 1080
* 22572 22572
+ 22573 1068
+ 1148 22574
* 22575 22575
+ 22576 1148
+ 908 22577
* 22578 22578
+ 22579 908
+ 1150 22580
* 22581 22581
+ 22582 1150
+ 1169 22583
* 22584 22584
+ 22585 1169
s 22586
+ 22587 1
* 370 5
s 22589
= 22588 22590
imp 22591 89
all 22592
imp 22593 89
* 1 22590
+ 22595 22586
= 17 22596
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
imp 22594 22601
imp 22602 89
imp 22603 89
imp 4126 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 22609 89
all 22610
imp 22611 89
subst 22612 1177 22444 22457 12329
mp 17392 22571 22613
mp 12959 17366 22614
intro 22615
mp 3421 12329 12329
intro 22617
intro 22618
mp 3423 12329 22619
intro 22620
dne 22621
mp 3421 22616 22622
intro 22623
mp 3405 12329 12329
intro 22625
intro 22626
mp 3423 12329 22627
intro 22628
dne 22629
mp 3405 22624 22630
intro 22631
mp 3424 12329 12329
intro 22633
intro 22634
mp 3426 12329 22635
intro 22636
dne 22637
mp 3424 22632 22638
intro 22639
mp 3384 12329 12329
intro 22641
intro 22642
mp 3426 12329 22643
intro 22644
dne 22645
mp 3384 22640 22646
intro 22647
mp 3427 12329 12329
intro 22649
intro 22650
mp 3429 12329 22651
intro 22652
dne 22653
mp 3427 22648 22654
intro 22655
mp 3343 12329 12329
intro 22657
intro 22658
mp 3429 12329 22659
intro 22660
dne 22661
mp 3343 22656 22662
intro 22663
mp 3430 22664 12329
mp 12872 12329 22665
intro 22666
gen 22667
mp 3432 12329 22668
intro 22669
dne 22670
mp 12786 12329 22671
intro 22672
gen 22673
mp 3435 12329 22674
intro 22675
dne 22676
mp 12700 12329 22677
intro 22678
gen 22679
mp 3438 12329 22680
intro 22681
dne 22682
mp 12614 12329 22683
intro 22684
gen 22685
mp 3441 12329 22686
intro 22687
dne 22688
mp 12566 12329 22689
intro 22690
gen 22691
mp 3444 12329 22692
intro 22693
dne 22694
mp 12518 12329 22695
intro 22696
gen 22697
mp 3447 12329 22698
intro 22699
dne 22700
mp 12470 12329 22701
intro 22702
gen 22703
mp 3450 12329 22704
intro 22705
dne 22706
mp 12423 12329 22707
intro 22708
gen 22709
mp 3453 12329 22710
intro 22711
dne 22712
mp 12403 12329 22713
intro 22714
gen 22715
mp 3456 12329 22716
intro 22717
dne 22718
mp 6535 12329 22719
intro 22720
gen 22721
mp 3459 12329 22722
intro 22723
dne 22724
mp 5848 12329 22725
intro 22726
gen 22727
mp 3462 12329 22728
intro 22729
dne 22730
mp 5118 12329 22731
intro 22732
gen 22733
mp 3465 12329 22734
intro 22735
dne 22736
mp 4378 12329 22737
intro 22738
gen 22739
mp 3468 12379 22740
intro 22741
dne 22742
intro 22743
mp 3334 12329 12329
intro 22745
intro 22746
mp 3336 12329 22747
intro 22748
dne 22749
mp 3334 22744 22750
intro 22751
mp 3330 12329 12329
intro 22753
intro 22754
mp 3336 12329 22755
intro 22756
dne 22757
mp 3330 22752 22758
intro 22759
mp 3337 12329 12329
intro 22761
intro 22762
mp 3339 12329 22763
intro 22764
dne 22765
mp 3337 22760 22766
intro 22767
mp 3325 12329 12329
intro 22769
intro 22770
mp 3339 12329 22771
intro 22772
dne 22773
mp 3325 22768 22774
intro 22775
mp 3340 22776 12329
intro 22777
imp 3266 89
imp 3262 22779
imp 22780 89
imp 22781 89
imp 329 22782
imp 22783 89
refl 2199
law 22785
subst 3319 2199 944 12329 22786
imp 3274 89
imp 3233 22788
imp 22789 89
mp 3228 12329 12329
mp 3233 12329 12329
mp 3274 22792 12329
intro 22793
mp 22790 22791 22794
intro 22795
subst 22784 944 2199 22787 22796
mp 3340 22778 22797
intro 22798
intro 22799
intro 22800
intro 22801
intro 22802
intro 22803
intro 22804
intro 22805
intro 22806
intro 22807
intro 22808
intro 22809
intro 22810
intro 22811
intro 22812
intro 22813
intro 22814
intro 22815
intro 22816
intro 22817
intro 22818
intro 22819
gen 22820
gen 22821
gen 22822
gen 22823
gen 22824
gen 22825
gen 22826
gen 22827
gen 22828
gen 22829
gen 22830
gen 22831
gen 22832
gen 22833
gen 22834
gen 22835
gen 22836
gen 22837
mp 3679 12372 22838
intro 22839
= 1220 51
imp 22841 89
all 22842
imp 22843 89
imp 22844 407
* 5 1148
s 22846
+ 22847 1
= 22848 955
imp 22849 89
all 22850
imp 22851 89
+ 960 22846
= 148 22853
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 22852 22858
imp 22859 89
imp 928 22860
imp 948 22861
all 22862
all 22863
imp 22864 1756
imp 22865 89
imp 22866 89
imp 943 22867
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
imp 22875 2622
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
* 1058 1
= 22881 5
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
imp 2628 22886
imp 2189 22887
imp 22888 89
imp 22880 22889
imp 22890 89
imp 22891 89
imp 2620 22892
imp 22893 89
imp 22894 89
imp 22845 22895
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
imp 22844 432
imp 1428 22861
all 22902
all 22903
imp 22904 1463
imp 22905 89
imp 22906 89
imp 943 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
imp 22915 2594
imp 22916 89
imp 22917 89
all 22918
imp 22919 89
imp 2600 22886
imp 2189 22921
imp 22922 89
imp 22920 22923
imp 22924 89
imp 22925 89
imp 2578 22926
imp 22927 89
imp 22928 89
imp 22901 22929
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
imp 22934 125
imp 22900 22935
imp 2619 432
imp 2592 2622
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 2631
imp 22943 89
imp 22944 89
imp 22937 22945
imp 22946 89
imp 22947 89
imp 2576 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 125
imp 2575 22954
all 22955
spec 22956 1 12329
spec 22936 5 22957
mp 2878 22958 12329
mp 2862 22959 12329
refl 1
law 22961
subst 323 1 5 22960 22962
intro 22963
intro 22964
gen 22965
gen 22966
intro 22967
gen 22968
gen 22969
gen 22970
mp 2886 22840 22971
intro 22972
= 59 1058
imp 22974 89
all 22975
imp 22976 89
= 1 809
imp 307 22978
imp 22977 22979
all 22980
imp 22981 89
imp 2788 22982
imp 22983 89
= 2428 51
imp 22985 89
all 22986
imp 22987 89
imp 22988 407
* 5 1150
s 22990
+ 22991 1
= 22992 955
imp 22993 89
all 22994
imp 22995 89
+ 960 22990
= 148 22997
imp 22998 89
all 22999
imp 23000 89
imp 23001 89
imp 22996 23002
imp 23003 89
imp 928 23004
imp 948 23005
all 23006
all 23007
imp 23008 1756
imp 23009 89
imp 23010 89
imp 943 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 1846
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
= 3229 5
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
imp 1852 23029
imp 3217 23030
imp 23031 89
imp 23024 23032
imp 23033 89
imp 23034 89
imp 1844 23035
imp 23036 89
imp 23037 89
imp 22989 23038
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
imp 22988 432
imp 1428 23005
all 23045
all 23046
imp 23047 1463
imp 23048 89
imp 23049 89
imp 943 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 23058 2622
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
imp 2628 23029
imp 3217 23064
imp 23065 89
imp 23063 23066
imp 23067 89
imp 23068 89
imp 22937 23069
imp 23070 89
imp 23071 89
imp 23044 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 23077 125
imp 23043 23078
all 23079
all 23080
imp 23019 2545
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
imp 2555 23029
imp 3217 23087
imp 23088 89
imp 23086 23089
imp 23090 89
imp 23091 89
imp 2513 23092
imp 23093 89
imp 23094 89
imp 22989 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23058 2645
imp 23101 89
imp 23102 89
all 23103
imp 23104 89
imp 2651 23029
imp 3217 23106
imp 23107 89
imp 23105 23108
imp 23109 89
imp 23110 89
imp 2643 23111
imp 23112 89
imp 23113 89
imp 23044 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
imp 23119 125
imp 23100 23120
all 23121
all 23122
= 2673 0
imp 23124 407
* 944 1058
= 64 23126
imp 23127 89
imp 23019 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 23124 89
imp 23134 23029
imp 3217 23135
imp 23136 89
imp 23133 23137
imp 23138 89
imp 23139 89
imp 23125 23140
imp 23141 89
imp 23142 89
imp 22989 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
* 522 133
= 23149 0
imp 23150 432
* 809 148
= 64 23152
imp 23153 89
imp 23058 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23150 89
imp 23160 23029
imp 3217 23161
imp 23162 89
imp 23159 23163
imp 23164 89
imp 23165 89
imp 23151 23166
imp 23167 89
imp 23168 89
imp 23044 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
imp 23174 125
imp 23148 23175
all 23176
all 23177
imp 23123 23178
imp 23081 23179
imp 362 23180
imp 413 23181
imp 737 23182
imp 2251 23183
imp 22984 23184
= 1 1058
imp 307 23186
imp 3266 23187
all 23188
imp 23189 89
imp 2189 23190
imp 23191 89
= 2418 51
imp 23193 89
all 23194
imp 23195 89
imp 23196 407
imp 948 1444
all 23198
all 23199
imp 23200 1756
imp 23201 89
imp 23202 89
imp 943 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
imp 23211 1769
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
= 3275 5
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
imp 1779 23221
imp 1414 23222
imp 23223 89
imp 23216 23224
imp 23225 89
imp 23226 89
imp 1723 23227
imp 23228 89
imp 23229 89
imp 23197 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23196 432
imp 1474 2594
imp 23237 89
imp 23238 89
all 23239
imp 23240 89
imp 2600 23221
imp 1414 23242
imp 23243 89
imp 23241 23244
imp 23245 89
imp 23246 89
imp 2578 23247
imp 23248 89
imp 23249 89
imp 23236 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 125
imp 23235 23256
all 23257
all 23258
imp 23211 1846
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 1852 23221
imp 1414 23265
imp 23266 89
imp 23264 23267
imp 23268 89
imp 23269 89
imp 1844 23270
imp 23271 89
imp 23272 89
imp 23197 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 1474 2645
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 2651 23221
imp 1414 23284
imp 23285 89
imp 23283 23286
imp 23287 89
imp 23288 89
imp 2643 23289
imp 23290 89
imp 23291 89
imp 23236 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23297 125
imp 23278 23298
all 23299
all 23300
= 23126 0
imp 23302 407
* 1073 944
= 64 23304
imp 23305 89
imp 23211 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 23302 89
imp 23312 23221
imp 1414 23313
imp 23314 89
imp 23311 23315
imp 23316 89
imp 23317 89
imp 23303 23318
imp 23319 89
imp 23320 89
imp 23197 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 1474 2700
imp 23327 89
imp 23328 89
all 23329
imp 23330 89
imp 2706 23221
imp 1414 23332
imp 23333 89
imp 23331 23334
imp 23335 89
imp 23336 89
imp 2697 23337
imp 23338 89
imp 23339 89
imp 23236 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 23345 125
imp 23326 23346
all 23347
all 23348
imp 23301 23349
imp 23259 23350
imp 362 23351
imp 437 23352
imp 2251 23353
imp 2247 23354
imp 23192 23355
all 23356
= 1 944
imp 307 23358
imp 4024 23359
all 23360
imp 23361 89
imp 2554 23362
imp 23363 89
= 4713 51
imp 23365 89
all 23366
imp 23367 89
imp 23368 407
imp 948 1510
all 23370
all 23371
imp 23372 1756
imp 23373 89
imp 23374 89
imp 943 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 23383 4310
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
= 3234 5
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 4320 23393
imp 3092 23394
imp 23395 89
imp 23388 23396
imp 23397 89
imp 23398 89
imp 4297 23399
imp 23400 89
imp 23401 89
imp 23369 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23368 432
imp 1428 1510
all 23409
all 23410
imp 23411 1463
imp 23412 89
imp 23413 89
imp 943 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 2594
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 2600 23393
imp 3092 23428
imp 23429 89
imp 23427 23430
imp 23431 89
imp 23432 89
imp 2578 23433
imp 23434 89
imp 23435 89
imp 23408 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 125
imp 23407 23442
all 23443
all 23444
imp 23383 2622
imp 23446 89
imp 23447 89
all 23448
imp 23449 89
imp 2628 23393
imp 3092 23451
imp 23452 89
imp 23450 23453
imp 23454 89
imp 23455 89
imp 2620 23456
imp 23457 89
imp 23458 89
imp 23369 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 23422 2645
imp 23465 89
imp 23466 89
all 23467
imp 23468 89
imp 2651 23393
imp 3092 23470
imp 23471 89
imp 23469 23472
imp 23473 89
imp 23474 89
imp 2643 23475
imp 23476 89
imp 23477 89
imp 23408 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 125
imp 23464 23484
all 23485
all 23486
* 1073 522
= 23488 0
imp 23489 407
* 1080 809
= 64 23491
imp 23492 89
imp 23383 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 23489 89
imp 23499 23393
imp 3092 23500
imp 23501 89
imp 23498 23502
imp 23503 89
imp 23504 89
imp 23490 23505
imp 23506 89
imp 23507 89
imp 23369 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 23422 2700
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 2706 23393
imp 3092 23519
imp 23520 89
imp 23518 23521
imp 23522 89
imp 23523 89
imp 2697 23524
imp 23525 89
imp 23526 89
imp 23408 23527
imp 23528 89
imp 23529 89
all 23530
imp 23531 89
imp 23532 125
imp 23513 23533
all 23534
all 23535
imp 23487 23536
imp 23445 23537
imp 362 23538
imp 437 23539
imp 413 23540
imp 2198 23541
imp 23364 23542
all 23543
all 23544
= 5458 51
imp 23546 89
all 23547
imp 23548 89
imp 23549 407
imp 2017 1756
imp 23551 89
imp 23552 89
imp 943 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 23561 2545
imp 23562 89
imp 23563 89
all 23564
imp 23565 89
= 3989 5
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
imp 2555 23571
imp 3880 23572
imp 23573 89
imp 23566 23574
imp 23575 89
imp 23576 89
imp 2513 23577
imp 23578 89
imp 23579 89
imp 23550 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 23549 432
imp 1428 2014
all 23587
all 23588
imp 23589 1463
imp 23590 89
imp 23591 89
imp 943 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 23597 89
all 23598
imp 23599 89
imp 23600 2594
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 2600 23571
imp 3880 23606
imp 23607 89
imp 23605 23608
imp 23609 89
imp 23610 89
imp 2578 23611
imp 23612 89
imp 23613 89
imp 23586 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
imp 23619 125
imp 23585 23620
all 23621
all 23622
imp 23561 2622
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 2628 23571
imp 3880 23629
imp 23630 89
imp 23628 23631
imp 23632 89
imp 23633 89
imp 2620 23634
imp 23635 89
imp 23636 89
imp 23550 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23600 2645
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 2651 23571
imp 3880 23648
imp 23649 89
imp 23647 23650
imp 23651 89
imp 23652 89
imp 2643 23653
imp 23654 89
imp 23655 89
imp 23586 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 23661 125
imp 23642 23662
all 23663
all 23664
imp 23561 2675
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 2681 23571
imp 3880 23671
imp 23672 89
imp 23670 23673
imp 23674 89
imp 23675 89
imp 2672 23676
imp 23677 89
imp 23678 89
imp 23550 23679
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 23600 2700
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 2706 23571
imp 3880 23690
imp 23691 89
imp 23689 23692
imp 23693 89
imp 23694 89
imp 2697 23695
imp 23696 89
imp 23697 89
imp 23586 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 125
imp 23684 23704
all 23705
all 23706
imp 23665 23707
imp 23623 23708
imp 362 23709
imp 437 23710
imp 413 23711
imp 737 23712
imp 3228 23713
all 23714
all 23715
all 23716
spec 2735 148 12329
spec 23717 133 23718
spec 23545 17 23719
spec 23357 5 23720
spec 23185 1 23721
intro 23722
gen 23723
gen 23724
gen 23725
gen 23726
gen 23727
mp 2742 22973 23728
intro 23729
+ 929 1
= 23731 17
imp 23732 89
all 23733
imp 23734 89
= 8 929
imp 23736 89
all 23737
imp 23738 89
* 51 17
= 25 23740
imp 23741 89
all 23742
imp 23743 89
+ 23740 1
= 23745 5
imp 23746 89
all 23747
imp 23748 89
imp 23749 129
imp 23744 23750
spec 146 1 12329
spec 145 55 23752
spec 23751 5 23753
= 1 55
spec 131 1 12329
spec 130 55 23756
= 1 929
spec 56 1 12329
refl 55
law 23760
subst 23758 55 1 23759 23761
mp 23755 23757 23762
mp 23739 23754 23763
+ 169 1
= 23765 17
imp 23766 89
all 23767
imp 23768 89
= 23731 169
imp 23770 89
all 23771
imp 23772 89
= 23745 167
imp 23774 89
all 23775
imp 23776 89
= 168 5
imp 23778 89
all 23779
imp 23780 89
imp 23781 23749
imp 23777 23782
+ 2050 1
= 23784 17
imp 23785 89
all 23786
imp 23787 89
= 23784 5
imp 23789 89
all 23790
imp 23791 89
imp 129 23792
imp 23788 23793
all 23794
spec 146 55 12329
spec 23795 70 23796
spec 23783 5 23797
= 23745 556
imp 23799 89
all 23800
imp 23801 89
imp 129 23802
imp 737 23803
= 23745 523
imp 23805 89
all 23806
imp 23807 89
imp 129 23808
imp 2251 23809
all 23810
= 23745 169
imp 23812 89
all 23813
imp 23814 89
imp 129 23815
imp 413 23816
all 23817
all 23818
spec 178 51 12329
spec 23819 17 23820
spec 23811 1 23821
spec 23804 1 23822
mp 413 23823 12329
spec 107 1 12329
mp 107 23824 23825
mp 23773 23798 23826
= 169 1
imp 23828 23781
spec 131 70 12329
spec 23829 5 23830
refl 5
law 23832
subst 308 5 70 12329 23833
mp 330 23831 23834
mp 23769 23827 23835
mp 23735 23764 23836
intro 23837
intro 23838
gen 23839
gen 23840
gen 23841
mp 2494 23730 23842
intro 23843
= 190 4044
imp 23845 89
all 23846
imp 23847 89
* 5 1108
s 23849
+ 23850 1
= 23851 955
imp 23852 89
all 23853
imp 23854 89
+ 960 23849
= 148 23856
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 23855 23861
imp 23862 89
imp 928 23863
imp 948 23864
all 23865
all 23866
imp 23867 989
imp 23868 89
imp 23869 89
imp 943 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23878 1029
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 928 23886
imp 23848 23887
all 23888
all 23889
imp 23890 89
imp 1107 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
all 23897
imp 23898 89
* 51 148
s 23900
= 678 23901
imp 23902 89
all 23903
imp 23904 89
* 1 23901
+ 23906 133
= 522 23907
imp 23908 89
all 23909
imp 23910 89
imp 23911 89
imp 23905 23912
imp 23913 89
= 678 1073
imp 23915 89
all 23916
imp 23917 89
* 370 1058
s 23919
= 190 23920
imp 23921 89
all 23922
imp 23923 89
* 1 23920
+ 23925 17
= 944 23926
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
imp 23924 23931
imp 23932 89
* 1090 1058
s 23934
= 7 23935
imp 23936 89
all 23937
imp 23938 89
* 1 23935
+ 23940 5
= 944 23941
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
imp 23939 23946
imp 23947 89
= 190 1618
imp 23949 89
all 23950
imp 23951 89
= 1131 1494
imp 23953 89
all 23954
imp 23955 89
imp 23956 1140
imp 23957 89
imp 23958 89
imp 1130 23959
imp 23960 89
imp 23961 1285
imp 23961 89
imp 23963 1336
imp 23964 89
imp 23962 23965
imp 23966 89
imp 928 23967
imp 23952 23968
all 23969
all 23970
imp 23971 89
imp 1107 23972
imp 23973 89
imp 23974 89
imp 1106 23975
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
imp 23948 23989
imp 23933 23990
imp 23918 23991
all 23992
all 23993
all 23994
* 973 148
s 23996
= 7 23997
imp 23998 89
all 23999
imp 24000 89
* 1 23997
+ 24002 5
= 522 24003
imp 24004 89
all 24005
imp 24006 89
imp 24007 89
imp 24001 24008
imp 24009 89
imp 23848 1386
all 24011
all 24012
imp 24013 89
imp 2161 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 24010 24023
imp 24024 89
imp 24025 89
imp 23995 24026
imp 24027 89
imp 24028 89
imp 23914 24029
imp 24030 89
imp 24031 89
imp 23899 24032
imp 24033 89
= 2190 1562
imp 24035 89
all 24036
imp 24037 89
= 2200 1170
imp 24039 89
all 24040
imp 24041 89
* 1119 1150
s 24043
= 1617 24044
imp 24045 89
all 24046
imp 24047 89
* 1 24044
+ 24049 264
= 1169 24050
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 24048 24055
imp 24056 89
imp 24057 2235
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
all 24063
imp 24064 89
imp 2255 3178
all 24066
all 24067
imp 24068 2291
imp 24069 89
imp 24070 89
imp 943 24071
imp 24072 89
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
imp 2306 3178
all 24080
all 24081
imp 24082 2322
imp 24083 89
imp 24084 89
imp 943 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 24093 2448
imp 24079 24094
all 24095
all 24096
all 24097
all 24098
imp 24099 89
imp 2251 24100
imp 24101 89
imp 24102 89
imp 2247 24103
imp 24104 89
imp 24065 24105
imp 24042 24106
imp 2198 24107
imp 24038 24108
all 24109
all 24110
all 24111
all 24112
all 24113
all 24114
all 24115
all 24116
imp 2554 24117
imp 24034 24118
= 190 3043
imp 24120 89
all 24121
imp 24122 89
imp 3561 989
imp 24124 89
imp 24125 89
imp 943 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 1029
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
all 24140
imp 24141 89
imp 928 24142
imp 24123 24143
all 24144
all 24145
imp 24146 89
imp 1994 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
* 51 522
s 24156
= 190 24157
imp 24158 89
all 24159
imp 24160 89
* 1 24157
+ 24162 17
= 809 24163
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
imp 24161 24168
imp 24169 89
= 678 1080
imp 24171 89
all 24172
imp 24173 89
* 370 944
s 24175
= 190 24176
imp 24177 89
all 24178
imp 24179 89
* 1 24176
+ 24181 17
= 1073 24182
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 24180 24187
imp 24188 89
* 1090 944
s 24190
= 7 24191
imp 24192 89
all 24193
imp 24194 89
* 1 24191
+ 24196 5
= 1073 24197
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 24195 24202
imp 24203 89
= 190 3250
imp 24205 89
all 24206
imp 24207 89
= 1131 1689
imp 24209 89
all 24210
imp 24211 89
imp 24212 1140
imp 24213 89
imp 24214 89
imp 1130 24215
imp 24216 89
imp 24217 1285
imp 24217 89
imp 24219 1336
imp 24220 89
imp 24218 24221
imp 24222 89
imp 928 24223
imp 24208 24224
all 24225
all 24226
imp 24227 89
imp 1107 24228
imp 24229 89
imp 24230 89
imp 1106 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24204 24245
imp 24189 24246
imp 24174 24247
all 24248
all 24249
all 24250
* 2199 522
s 24252
= 7 24253
imp 24254 89
all 24255
imp 24256 89
* 1 24253
+ 24258 5
= 809 24259
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
imp 24257 24264
imp 24265 89
imp 24123 1386
all 24267
all 24268
imp 24269 89
imp 2161 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
imp 24266 24279
imp 24280 89
imp 24281 89
imp 24251 24282
imp 24283 89
imp 24284 89
imp 24170 24285
imp 24286 89
imp 24287 89
imp 24155 24288
imp 24289 89
= 2190 1170
imp 24291 89
all 24292
imp 24293 89
= 2200 1618
imp 24295 89
all 24296
imp 24297 89
* 1119 1169
s 24299
= 1617 24300
imp 24301 89
all 24302
imp 24303 89
* 1 24300
+ 24305 264
= 1494 24306
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 24304 24311
imp 24312 89
imp 24313 2235
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
all 24319
imp 24320 89
imp 2255 1740
all 24322
all 24323
imp 24324 2291
imp 24325 89
imp 24326 89
imp 943 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 2306 1740
all 24336
all 24337
imp 24338 2322
imp 24339 89
imp 24340 89
imp 943 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
imp 24349 2448
imp 24335 24350
all 24351
all 24352
all 24353
all 24354
imp 24355 89
imp 2251 24356
imp 24357 89
imp 24358 89
imp 2247 24359
imp 24360 89
imp 24321 24361
imp 24298 24362
imp 2198 24363
imp 24294 24364
all 24365
all 24366
all 24367
all 24368
all 24369
all 24370
all 24371
all 24372
imp 3217 24373
imp 24290 24374
all 24375
imp 1994 1042
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
= 1058 2057
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
imp 2055 24389
imp 24390 89
= 1080 2076
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
imp 2074 24396
imp 24397 89
= 1080 2091
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
imp 2089 24403
imp 24404 89
imp 24405 1362
imp 24398 24406
imp 1072 24407
all 24408
all 24409
all 24410
* 1369 133
s 24412
= 7 24413
imp 24414 89
all 24415
imp 24416 89
* 1 24413
+ 24418 5
= 1058 24419
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
imp 24417 24424
imp 24425 89
imp 2161 1390
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 24426 24435
imp 24436 89
imp 24437 89
imp 24411 24438
imp 24439 89
imp 24440 89
imp 24391 24441
imp 24442 89
imp 24443 89
imp 24384 24444
imp 24445 89
= 2190 1618
imp 24447 89
all 24448
imp 24449 89
= 1689 2212
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
imp 2210 24455
imp 24456 89
imp 24457 2235
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 2255 4664
all 24466
all 24467
imp 24468 2291
imp 24469 89
imp 24470 89
imp 943 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 2306 4664
all 24480
all 24481
imp 24482 2322
imp 24483 89
imp 24484 89
imp 943 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
imp 24493 2448
imp 24479 24494
all 24495
all 24496
all 24497
all 24498
imp 24499 89
imp 2251 24500
imp 24501 89
imp 24502 89
imp 2247 24503
imp 24504 89
imp 24465 24505
imp 3254 24506
imp 2198 24507
imp 24450 24508
all 24509
all 24510
all 24511
all 24512
all 24513
all 24514
all 24515
all 24516
imp 1414 24517
imp 24446 24518
all 24519
all 24520
= 190 1562
imp 24522 89
all 24523
imp 24524 89
imp 5037 989
imp 24526 89
imp 24527 89
imp 943 24528
imp 24529 89
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
imp 24536 1029
imp 24537 89
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
all 24542
imp 24543 89
imp 928 24544
imp 24525 24545
all 24546
all 24547
imp 24548 89
imp 1994 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
all 24555
imp 24556 89
= 678 1148
imp 24558 89
all 24559
imp 24560 89
= 190 4723
imp 24562 89
all 24563
imp 24564 89
= 1131 1177
imp 24566 89
all 24567
imp 24568 89
imp 24569 1140
imp 24570 89
imp 24571 89
imp 1130 24572
imp 24573 89
imp 24574 1285
imp 24574 89
imp 24576 1336
imp 24577 89
imp 24575 24578
imp 24579 89
imp 928 24580
imp 24565 24581
all 24582
all 24583
imp 24584 89
imp 1107 24585
imp 24586 89
imp 24587 89
imp 1106 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
imp 2098 24602
imp 2083 24603
imp 24561 24604
all 24605
all 24606
all 24607
* 1114 133
s 24609
= 7 24610
imp 24611 89
all 24612
imp 24613 89
* 1 24610
+ 24615 5
= 148 24616
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
imp 24614 24621
imp 24622 89
imp 24525 1386
all 24624
all 24625
imp 24626 89
imp 2161 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
imp 24632 89
all 24633
imp 24634 89
imp 24635 89
imp 24623 24636
imp 24637 89
imp 24638 89
imp 24608 24639
imp 24640 89
imp 24641 89
imp 2064 24642
imp 24643 89
imp 24644 89
imp 24557 24645
imp 24646 89
= 2190 3250
imp 24648 89
all 24649
imp 24650 89
= 2200 1109
imp 24652 89
all 24653
imp 24654 89
imp 2255 5408
all 24656
all 24657
imp 24658 2291
imp 24659 89
imp 24660 89
imp 943 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 2306 5408
all 24670
all 24671
imp 24672 2322
imp 24673 89
imp 24674 89
imp 943 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 2448
imp 24669 24684
all 24685
all 24686
all 24687
all 24688
imp 24689 89
imp 2251 24690
imp 24691 89
imp 24692 89
imp 2247 24693
imp 24694 89
imp 2243 24695
imp 24655 24696
imp 2198 24697
imp 24651 24698
all 24699
all 24700
all 24701
all 24702
all 24703
all 24704
all 24705
all 24706
imp 3092 24707
imp 24647 24708
all 24709
all 24710
all 24711
imp 5767 989
imp 24713 89
imp 24714 89
imp 943 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
imp 24723 1029
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 928 24731
imp 2102 24732
all 24733
all 24734
imp 24735 89
imp 1994 24736
imp 24737 89
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
all 24742
imp 24743 89
= 190 3341
imp 24745 89
all 24746
imp 24747 89
= 1131 949
imp 24749 89
all 24750
imp 24751 89
imp 24752 1140
imp 24753 89
imp 24754 89
imp 1130 24755
imp 24756 89
imp 24757 1285
imp 24757 89
imp 24759 1336
imp 24760 89
imp 24758 24761
imp 24762 89
imp 928 24763
imp 24748 24764
all 24765
all 24766
imp 24767 89
imp 1107 24768
imp 24769 89
imp 24770 89
imp 1106 24771
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 2098 24785
imp 2083 24786
imp 2068 24787
all 24788
all 24789
all 24790
imp 2102 1386
all 24792
all 24793
imp 24794 89
imp 2161 24795
imp 24796 89
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
all 24801
imp 24802 89
imp 24803 89
imp 2160 24804
imp 24805 89
imp 24806 89
imp 24791 24807
imp 24808 89
imp 24809 89
imp 2064 24810
imp 24811 89
imp 24812 89
imp 24744 24813
imp 24814 89
= 2200 4723
imp 24816 89
all 24817
imp 24818 89
imp 2255 2908
all 24820
all 24821
imp 24822 2291
imp 24823 89
imp 24824 89
imp 943 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 2306 2908
all 24834
all 24835
imp 24836 2322
imp 24837 89
imp 24838 89
imp 943 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
imp 24847 2448
imp 24833 24848
all 24849
all 24850
all 24851
all 24852
imp 24853 89
imp 2251 24854
imp 24855 89
imp 24856 89
imp 2247 24857
imp 24858 89
imp 2243 24859
imp 24819 24860
imp 2198 24861
imp 2194 24862
all 24863
all 24864
all 24865
all 24866
all 24867
all 24868
all 24869
all 24870
imp 3880 24871
imp 24815 24872
all 24873
all 24874
all 24875
all 24876
imp 6458 989
imp 24878 89
imp 24879 89
imp 943 24880
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 24888 1029
imp 24889 89
imp 24890 89
all 24891
imp 24892 89
imp 24893 89
all 24894
imp 24895 89
imp 928 24896
imp 1998 24897
all 24898
all 24899
imp 24900 89
imp 1994 24901
imp 24902 89
imp 24903 89
all 24904
imp 24905 89
imp 24906 89
all 24907
imp 24908 89
imp 24909 2183
imp 24910 89
imp 2255 3700
all 24912
all 24913
imp 24914 2291
imp 24915 89
imp 24916 89
imp 943 24917
imp 24918 89
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
all 24923
imp 24924 89
imp 2306 3700
all 24926
all 24927
imp 24928 2322
imp 24929 89
imp 24930 89
imp 943 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
all 24937
imp 24938 89
imp 24939 2448
imp 24925 24940
all 24941
all 24942
all 24943
all 24944
imp 24945 89
imp 2251 24946
imp 24947 89
imp 24948 89
imp 2247 24949
imp 24950 89
imp 2243 24951
imp 2204 24952
imp 2198 24953
imp 2194 24954
all 24955
all 24956
all 24957
all 24958
all 24959
all 24960
all 24961
all 24962
imp 4597 24963
imp 24911 24964
all 24965
all 24966
all 24967
all 24968
all 24969
spec 2480 809 12329
spec 24970 522 24971
spec 24877 148 24972
spec 24712 133 24973
spec 24521 17 24974
spec 24376 5 24975
spec 24119 1 24976
intro 24977
gen 24978
gen 24979
gen 24980
gen 24981
gen 24982
gen 24983
gen 24984
mp 2489 23844 24985
intro 24986
imp 1970 89
* 656 17
= 59 24989
imp 24990 89
all 24991
imp 24992 89
imp 24993 322
imp 322 24993
imp 24995 89
imp 24994 24996
= 59 658
imp 24998 89
all 24999
imp 25000 89
imp 25001 306
imp 322 25002
all 25003
= 59 973
imp 25005 89
all 25006
imp 25007 89
imp 25008 306
imp 322 25009
all 25010
= 59 2146
imp 25012 89
all 25013
imp 25014 89
imp 25015 305
imp 305 25015
imp 25017 89
imp 25016 25018
imp 25019 89
imp 25011 25020
= 59 2199
imp 25022 89
all 25023
imp 25024 89
imp 25025 306
imp 322 25026
all 25027
* 973 17
= 59 25029
imp 25030 89
all 25031
imp 25032 89
imp 25033 322
imp 322 25033
imp 25035 89
imp 25034 25036
imp 25037 89
imp 25028 25038
all 25039
spec 905 370 12329
spec 25040 5 25041
spec 25021 1 25042
= 70 658
imp 25044 89
all 25045
imp 25046 89
mp 311 12329 12329
intro 25048
intro 25049
mp 313 12329 25050
intro 25051
dne 25052
spec 310 1 25053
mp 322 25054 12329
mp 307 25055 12329
subst 25008 1 5 25056 12329
mp 25047 12329 25057
intro 25058
dne 25059
intro 25060
intro 25061
gen 25062
mp 25004 25043 25063
mp 24994 12329 12329
intro 25065
intro 25066
mp 24997 25064 25067
intro 25068
dne 25069
= 8 658
imp 25071 89
all 25072
imp 25073 89
imp 813 465
imp 329 25075
imp 25074 25076
spec 25077 1 12329
= 149 656
imp 25079 89
all 25080
imp 25081 89
= 25 522
imp 25083 89
all 25084
imp 25085 89
+ 522 1
= 25087 5
imp 25088 89
all 25089
imp 25090 89
imp 25091 129
imp 25086 25092
spec 145 133 23752
spec 25093 370 25094
mp 1983 25095 12329
spec 123 133 12329
mp 25082 25096 25097
mp 1958 25078 25098
mp 329 25099 12329
mp 596 25100 12329
subst 333 17 22589 12329 25101
mp 24993 25070 25102
intro 25103
= 7 656
imp 25105 89
all 25106
imp 25107 89
spec 210 1 12329
spec 209 370 25109
spec 196 1 12329
spec 195 133 25111
mp 1983 25112 12329
mp 25108 25110 25113
imp 1970 1971
imp 1971 1970
imp 25116 89
imp 25115 25117
= 297 656
imp 25119 89
all 25120
imp 25121 89
= 1 656
imp 307 25123
imp 25001 25124
all 25125
imp 25126 89
imp 25122 25127
imp 25128 89
spec 341 1 12329
spec 340 370 25130
mp 329 25131 12329
mp 25129 25132 12329
mp 25115 12329 12329
intro 25134
intro 25135
mp 25118 25133 25136
intro 25137
dne 25138
mp 1970 25139 12329
mp 1971 25114 25140
intro 25141
mp 24988 25104 25142
intro 25143
intro 25144
intro 25145
gen 25146
intro 25147
intro 25148
intro 25149
gen 25150
gen 25151
gen 25152
gen 25153
mp 1993 24987 25154
intro 25155
= 0 1
imp 25157 89
imp 25158 362
imp 112 25159
spec 231 0 12329
spec 25160 1 25161
spec 112 1 12329
mp 112 25162 25163
= 0 5
imp 362 25158
spec 210 0 12329
spec 25166 5 25167
mp 437 25168 12329
= 414 0
subst 323 1 0 12329 22962
mul0 17
law 25172
subst 25170 0 1 25171 25173
subst 287 70 0 25174 12329
subst 308 5 0 25175 23833
mp 25165 25169 25176
intro 25177
refl 0
law 25179
subst 212 0 1 12329 25180
mp 212 25178 25181
intro 25182
mp 25158 25164 25183
intro 25184
intro 25185
gen 25186
gen 25187
gen 25188
mp 1954 25156 25189
intro 25190
= 1058 278
imp 25192 24549
imp 25193 89
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
all 25198
imp 25199 89
* 51 1058
s 25201
= 2275 25202
imp 25203 89
all 25204
imp 25205 89
* 1 25202
+ 25207 809
= 944 25208
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 25206 25213
imp 25214 89
* 370 1080
s 25216
= 190 25217
imp 25218 89
all 25219
imp 25220 89
* 1 25217
+ 25222 17
= 1068 25223
imp 25224 89
all 25225
imp 25226 89
imp 25227 89
imp 25221 25228
imp 25229 89
* 1090 1080
s 25231
= 7 25232
imp 25233 89
all 25234
imp 25235 89
* 1 25232
+ 25237 5
= 1068 25238
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
imp 25236 25243
imp 25244 89
imp 25245 24602
imp 25230 25246
imp 24561 25247
all 25248
all 25249
all 25250
* 1114 1058
s 25252
= 1051 25253
imp 25254 89
all 25255
imp 25256 89
* 1 25253
+ 25258 522
= 944 25259
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 25257 25264
imp 25265 89
imp 907 24627
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
imp 25274 89
imp 25266 25275
imp 25276 89
imp 25277 89
imp 25251 25278
imp 25279 89
imp 25280 89
imp 25215 25281
imp 25282 89
imp 25283 89
imp 25200 25284
imp 25285 89
= 297 148
imp 25287 89
all 25288
imp 25289 89
= 1 148
imp 307 25291
imp 596 25292
all 25293
imp 25294 89
imp 25290 25295
imp 25296 89
imp 23383 1551
imp 25298 89
imp 25299 89
all 25300
imp 25301 89
imp 1493 2014
all 25303
all 25304
imp 25305 1528
imp 25306 89
imp 25307 89
imp 943 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
* 1058 5
+ 17 25317
+ 51 22881
= 25318 25319
imp 25320 89
all 25321
imp 25322 89
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
imp 25316 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
imp 25332 89
imp 624 25333
imp 362 25334
all 25335
= 558 5
imp 25337 89
all 25338
imp 25339 89
imp 25340 89
= 1563 1582
imp 25342 89
all 25343
imp 25344 89
= 1580 4110
imp 25346 89
all 25347
imp 25348 89
imp 8074 1599
imp 329 25350
imp 1590 25351
all 25352
= 5425 1578
imp 25354 89
all 25355
imp 25356 89
* 1690 1
= 25358 1578
imp 25359 89
all 25360
imp 25361 89
imp 25357 25362
* 1618 1581
s 25364
= 1617 25365
imp 25366 89
all 25367
imp 25368 89
* 1 25365
+ 25370 264
= 1591 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 25369 25376
imp 25377 89
imp 25378 1666
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25383 89
all 25384
imp 25385 89
imp 25378 1707
imp 25387 89
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
all 25392
imp 25393 89
imp 8304 12467
all 25395
all 25396
imp 8280 1846
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25402 8327
imp 25403 89
imp 25404 89
imp 1844 25405
imp 25406 89
imp 25407 89
imp 8266 25408
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 8319 1870
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 1876 8290
imp 5338 25419
imp 25420 89
imp 25418 25421
imp 25422 89
imp 25423 89
imp 1868 25424
imp 25425 89
imp 25426 89
imp 8305 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 125
imp 25413 25433
all 25434
all 25435
imp 25436 89
imp 25397 25437
imp 25438 89
imp 25394 25439
imp 25386 25440
imp 25363 25441
imp 25353 25442
imp 25349 25443
imp 1577 25444
imp 1573 25445
imp 25345 25446
all 25447
all 25448
all 25449
all 25450
all 25451
all 25452
all 25453
all 25454
all 25455
all 25456
all 25457
all 25458
all 25459
all 25460
imp 25341 25461
imp 329 25462
imp 25336 25463
imp 25302 25464
imp 413 25465
imp 25297 25466
imp 3092 25467
imp 25286 25468
= 944 278
imp 25470 24736
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
* 51 944
s 25479
= 2200 25480
imp 25481 89
all 25482
imp 25483 89
* 1 25480
+ 25485 1058
= 1073 25486
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
imp 25484 25491
imp 25492 89
= 678 908
imp 25494 89
all 25495
imp 25496 89
* 370 1068
s 25498
= 190 25499
imp 25500 89
all 25501
imp 25502 89
* 1 25499
+ 25504 17
= 1148 25505
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
imp 25503 25510
imp 25511 89
* 1090 1068
s 25513
= 7 25514
imp 25515 89
all 25516
imp 25517 89
* 1 25514
+ 25519 5
= 1148 25520
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
imp 25518 25525
imp 25526 89
imp 25527 24785
imp 25512 25528
imp 25497 25529
all 25530
all 25531
all 25532
* 1119 944
s 25534
= 2275 25535
imp 25536 89
all 25537
imp 25538 89
* 1 25535
+ 25540 809
= 1073 25541
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 25539 25546
imp 25547 89
imp 25192 24795
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
imp 25556 89
imp 25548 25557
imp 25558 89
imp 25559 89
imp 25533 25560
imp 25561 89
imp 25562 89
imp 25493 25563
imp 25564 89
imp 25565 89
imp 25478 25566
imp 25567 89
imp 23600 25327
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
imp 1493 23864
all 25574
all 25575
imp 25576 1528
imp 25577 89
imp 25578 89
imp 943 25579
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
* 944 5
+ 17 25588
+ 51 2556
= 25589 25590
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 25587 25598
imp 25599 89
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 392 25604
imp 362 25605
all 25606
= 525 5
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
= 1563 4110
imp 25613 89
all 25614
imp 25615 89
= 1580 4837
imp 25617 89
all 25618
imp 25619 89
imp 8677 1599
imp 329 25621
imp 1590 25622
all 25623
* 1618 1591
s 25625
= 1617 25626
imp 25627 89
all 25628
imp 25629 89
* 1 25626
+ 25631 264
= 1724 25632
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
imp 25630 25637
imp 25638 89
imp 25639 1666
imp 25640 89
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
all 25645
imp 25646 89
imp 25639 1707
imp 25648 89
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
imp 8894 1818
imp 25656 89
imp 25657 89
all 25658
imp 25659 89
imp 1824 8865
imp 6069 25661
imp 25662 89
imp 25660 25663
imp 25664 89
imp 25665 89
imp 1802 25666
imp 25667 89
imp 25668 89
imp 8880 25669
imp 25670 89
imp 25671 89
all 25672
imp 25673 89
imp 25674 125
imp 8879 25675
all 25676
all 25677
imp 8855 1846
imp 25679 89
imp 25680 89
all 25681
imp 25682 89
imp 25683 8902
imp 25684 89
imp 25685 89
imp 1844 25686
imp 25687 89
imp 25688 89
imp 8841 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 8894 1870
imp 25695 89
imp 25696 89
all 25697
imp 25698 89
imp 1876 8865
imp 6069 25700
imp 25701 89
imp 25699 25702
imp 25703 89
imp 25704 89
imp 1868 25705
imp 25706 89
imp 25707 89
imp 8880 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 25713 125
imp 25694 25714
all 25715
all 25716
imp 25717 89
imp 25678 25718
imp 25719 89
imp 25655 25720
imp 25647 25721
imp 1615 25722
imp 25624 25723
imp 25620 25724
imp 1577 25725
imp 1573 25726
imp 25616 25727
all 25728
all 25729
all 25730
all 25731
all 25732
all 25733
all 25734
all 25735
all 25736
all 25737
all 25738
all 25739
all 25740
all 25741
imp 25612 25742
imp 329 25743
imp 25607 25744
imp 25573 25745
imp 437 25746
imp 2505 25747
imp 3880 25748
imp 25568 25749
all 25750
= 1073 278
imp 23952 24897
all 25753
all 25754
imp 25755 89
imp 25752 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 25761 89
all 25762
imp 25763 89
* 51 1073
s 25765
= 2190 25766
imp 25767 89
all 25768
imp 25769 89
* 1 25766
+ 25771 944
= 1080 25772
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
imp 25770 25777
imp 25778 89
= 678 1150
imp 25780 89
all 25781
imp 25782 89
* 370 1148
s 25784
= 190 25785
imp 25786 89
all 25787
imp 25788 89
* 1 25785
+ 25790 17
= 908 25791
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
imp 25789 25796
imp 25797 89
* 1090 1148
s 25799
= 7 25800
imp 25801 89
all 25802
imp 25803 89
* 1 25800
+ 25805 5
= 908 25806
imp 25807 89
all 25808
imp 25809 89
imp 25810 89
imp 25804 25811
imp 25812 89
= 1131 1146
imp 25814 89
all 25815
imp 25816 89
imp 25817 1140
imp 25818 89
imp 25819 89
imp 1130 25820
imp 25821 89
imp 25822 1285
imp 25822 89
imp 25824 1336
imp 25825 89
imp 25823 25826
imp 25827 89
imp 928 25828
imp 2891 25829
all 25830
all 25831
imp 25832 89
imp 1107 25833
imp 25834 89
imp 25835 89
imp 1106 25836
imp 25837 89
imp 25838 89
all 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 25813 25850
imp 25798 25851
imp 25783 25852
all 25853
all 25854
all 25855
* 4044 1073
s 25857
= 2200 25858
imp 25859 89
all 25860
imp 25861 89
* 1 25858
+ 25863 1058
= 1080 25864
imp 25865 89
all 25866
imp 25867 89
imp 25868 89
imp 25862 25869
imp 25870 89
imp 23952 1386
all 25872
all 25873
imp 25874 89
imp 25470 25875
imp 25876 89
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
imp 25883 89
imp 25871 25884
imp 25885 89
imp 25886 89
imp 25856 25887
imp 25888 89
imp 25889 89
imp 25779 25890
imp 25891 89
imp 25892 89
imp 25764 25893
imp 25894 89
imp 1428 23864
all 25896
all 25897
imp 25898 1463
imp 25899 89
imp 25900 89
imp 943 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
imp 25909 1484
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
imp 1493 3558
all 25915
all 25916
imp 25917 1528
imp 25918 89
imp 25919 89
imp 943 25920
imp 25921 89
imp 25922 89
all 25923
imp 25924 89
imp 25925 89
all 25926
imp 25927 89
imp 25928 1551
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 25933 89
imp 392 25934
imp 362 25935
all 25936
= 1563 4837
imp 25938 89
all 25939
imp 25940 89
= 1580 2995
imp 25942 89
all 25943
imp 25944 89
imp 9246 1599
imp 329 25946
imp 1590 25947
all 25948
* 1618 1724
s 25950
= 1617 25951
imp 25952 89
all 25953
imp 25954 89
* 1 25951
+ 25956 264
= 2994 25957
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
imp 25955 25962
imp 25963 89
imp 25964 1666
imp 25965 89
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
all 25970
imp 25971 89
imp 25964 1707
imp 25973 89
imp 25974 89
all 25975
imp 25976 89
imp 25977 89
all 25978
imp 25979 89
imp 25980 1897
imp 25972 25981
imp 1615 25982
imp 25949 25983
imp 25945 25984
imp 1577 25985
imp 1573 25986
imp 25941 25987
all 25988
all 25989
all 25990
all 25991
all 25992
all 25993
all 25994
all 25995
all 25996
all 25997
all 25998
all 25999
all 26000
all 26001
imp 1561 26002
imp 329 26003
imp 25937 26004
imp 25914 26005
imp 437 26006
imp 1424 26007
imp 4597 26008
imp 25895 26009
all 26010
all 26011
= 1080 278
imp 7130 989
imp 26014 89
imp 26015 89
imp 943 26016
imp 26017 89
imp 26018 89
all 26019
imp 26020 89
imp 26021 89
all 26022
imp 26023 89
imp 26024 1029
imp 26025 89
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
all 26030
imp 26031 89
imp 928 26032
imp 24208 26033
all 26034
all 26035
imp 26036 89
imp 26013 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
* 51 1080
s 26046
= 4722 26047
imp 26048 89
all 26049
imp 26050 89
* 1 26047
+ 26052 1073
= 1068 26053
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
imp 26051 26058
imp 26059 89
= 678 1169
imp 26061 89
all 26062
imp 26063 89
* 370 908
s 26065
= 190 26066
imp 26067 89
all 26068
imp 26069 89
* 1 26066
+ 26071 17
= 1150 26072
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 26070 26077
imp 26078 89
* 1090 908
s 26080
= 7 26081
imp 26082 89
all 26083
imp 26084 89
* 1 26081
+ 26086 5
= 1150 26087
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
imp 26085 26092
imp 26093 89
= 1131 1564
imp 26095 89
all 26096
imp 26097 89
imp 26098 1140
imp 26099 89
imp 26100 89
imp 1130 26101
imp 26102 89
imp 26103 1285
imp 26103 89
imp 26105 1336
imp 26106 89
imp 26104 26107
imp 26108 89
imp 928 26109
imp 3684 26110
all 26111
all 26112
imp 26113 89
imp 1107 26114
imp 26115 89
imp 26116 89
imp 1106 26117
imp 26118 89
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
all 26123
imp 26124 89
imp 26125 89
all 26126
imp 26127 89
imp 26128 89
all 26129
imp 26130 89
imp 26094 26131
imp 26079 26132
imp 26064 26133
all 26134
all 26135
all 26136
* 3043 1080
s 26138
= 657 26139
imp 26140 89
all 26141
imp 26142 89
* 1 26139
+ 26144 148
= 1068 26145
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
imp 26143 26150
imp 26151 89
imp 24208 1386
all 26153
all 26154
imp 26155 89
imp 1385 26156
imp 26157 89
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
imp 26152 26165
imp 26166 89
imp 26167 89
imp 26137 26168
imp 26169 89
imp 26170 89
imp 26060 26171
imp 26172 89
imp 26173 89
imp 26045 26174
imp 26175 89
imp 3616 1484
imp 26177 89
imp 26178 89
all 26179
imp 26180 89
imp 1493 969
all 26182
all 26183
imp 26184 1528
imp 26185 89
imp 26186 89
imp 943 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 26195 1551
imp 26196 89
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 392 26201
imp 362 26202
all 26203
= 1563 2995
imp 26205 89
all 26206
imp 26207 89
= 1580 3786
imp 26209 89
all 26210
imp 26211 89
imp 9787 1599
imp 329 26213
imp 1590 26214
all 26215
* 1618 2994
s 26217
= 1617 26218
imp 26219 89
all 26220
imp 26221 89
* 1 26218
+ 26223 264
= 3785 26224
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
imp 26222 26229
imp 26230 89
imp 26231 1666
imp 26232 89
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
all 26237
imp 26238 89
imp 26231 1707
imp 26240 89
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
all 26245
imp 26246 89
imp 26247 1897
imp 26239 26248
imp 1615 26249
imp 26216 26250
imp 26212 26251
imp 1577 26252
imp 1573 26253
imp 26208 26254
all 26255
all 26256
all 26257
all 26258
all 26259
all 26260
all 26261
all 26262
all 26263
all 26264
all 26265
all 26266
all 26267
all 26268
imp 1561 26269
imp 329 26270
imp 26204 26271
imp 26181 26272
imp 437 26273
imp 1424 26274
imp 3581 26275
imp 26176 26276
all 26277
all 26278
all 26279
imp 1743 989
imp 26281 89
imp 26282 89
imp 943 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
imp 26291 1029
imp 26292 89
imp 26293 89
all 26294
imp 26295 89
imp 26296 89
all 26297
imp 26298 89
imp 928 26299
imp 1113 26300
all 26301
all 26302
imp 26303 89
imp 907 26304
imp 26305 89
imp 26306 89
all 26307
imp 26308 89
imp 26309 89
all 26310
imp 26311 89
* 51 1068
s 26313
= 1051 26314
imp 26315 89
all 26316
imp 26317 89
* 1 26314
+ 26319 522
= 1148 26320
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
imp 26318 26325
imp 26326 89
= 678 1494
imp 26328 89
all 26329
imp 26330 89
* 370 1150
s 26332
= 190 26333
imp 26334 89
all 26335
imp 26336 89
* 1 26333
+ 26338 17
= 1169 26339
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
imp 26337 26344
imp 26345 89
* 1090 1150
s 26347
= 7 26348
imp 26349 89
all 26350
imp 26351 89
* 1 26348
+ 26353 5
= 1169 26354
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
imp 26352 26359
imp 26360 89
= 1131 1581
imp 26362 89
all 26363
imp 26364 89
imp 26365 1140
imp 26366 89
imp 26367 89
imp 1130 26368
imp 26369 89
imp 26370 1285
imp 26370 89
imp 26372 1336
imp 26373 89
imp 26371 26374
imp 26375 89
imp 928 26376
imp 4405 26377
all 26378
all 26379
imp 26380 89
imp 1107 26381
imp 26382 89
imp 26383 89
imp 1106 26384
imp 26385 89
imp 26386 89
all 26387
imp 26388 89
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
all 26396
imp 26397 89
imp 26361 26398
imp 26346 26399
imp 26331 26400
all 26401
all 26402
all 26403
* 909 1068
s 26405
= 657 26406
imp 26407 89
all 26408
imp 26409 89
* 1 26406
+ 26411 148
= 1148 26412
imp 26413 89
all 26414
imp 26415 89
imp 26416 89
imp 26410 26417
imp 26418 89
imp 1113 1386
all 26420
all 26421
imp 26422 89
imp 1385 26423
imp 26424 89
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
imp 26419 26432
imp 26433 89
imp 26434 89
imp 26404 26435
imp 26436 89
imp 26437 89
imp 26327 26438
imp 26439 89
imp 26440 89
imp 26312 26441
imp 26442 89
imp 4355 1484
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 1493 5034
all 26449
all 26450
imp 26451 1528
imp 26452 89
imp 26453 89
imp 943 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 26462 1551
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
imp 392 26468
imp 362 26469
all 26470
= 1563 3786
imp 26472 89
all 26473
imp 26474 89
= 1580 4507
imp 26476 89
all 26477
imp 26478 89
imp 10294 1599
imp 329 26480
imp 1590 26481
all 26482
* 1618 3785
s 26484
= 1617 26485
imp 26486 89
all 26487
imp 26488 89
* 1 26485
+ 26490 264
= 2892 26491
imp 26492 89
all 26493
imp 26494 89
imp 26495 89
imp 26489 26496
imp 26497 89
imp 26498 1666
imp 26499 89
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
imp 26498 1707
imp 26507 89
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
all 26512
imp 26513 89
imp 26514 1897
imp 26506 26515
imp 1615 26516
imp 26483 26517
imp 26479 26518
imp 1577 26519
imp 1573 26520
imp 26475 26521
all 26522
all 26523
all 26524
all 26525
all 26526
all 26527
all 26528
all 26529
all 26530
all 26531
all 26532
all 26533
all 26534
all 26535
imp 1561 26536
imp 329 26537
imp 26471 26538
imp 26448 26539
imp 437 26540
imp 1424 26541
imp 4319 26542
imp 26443 26543
all 26544
all 26545
all 26546
all 26547
imp 8269 989
imp 26549 89
imp 26550 89
imp 943 26551
imp 26552 89
imp 26553 89
all 26554
imp 26555 89
imp 26556 89
all 26557
imp 26558 89
imp 26559 1029
imp 26560 89
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 928 26567
imp 24565 26568
all 26569
all 26570
imp 26571 89
imp 907 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
all 26578
imp 26579 89
= 908 1060
imp 26581 89
all 26582
imp 26583 89
imp 26584 89
imp 1057 26585
imp 26586 89
= 678 1689
imp 26588 89
all 26589
imp 26590 89
= 1494 1082
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
imp 1079 26596
imp 26597 89
= 1494 1098
imp 26599 89
all 26600
imp 26601 89
imp 26602 89
imp 1096 26603
imp 26604 89
= 1131 1591
imp 26606 89
all 26607
imp 26608 89
imp 26609 1140
imp 26610 89
imp 26611 89
imp 1130 26612
imp 26613 89
imp 26614 1285
imp 26614 89
imp 26616 1336
imp 26617 89
imp 26615 26618
imp 26619 89
imp 928 26620
imp 5146 26621
all 26622
all 26623
imp 26624 89
imp 1107 26625
imp 26626 89
imp 26627 89
imp 1106 26628
imp 26629 89
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
all 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
imp 26605 26642
imp 26598 26643
imp 26591 26644
all 26645
all 26646
all 26647
* 1562 809
s 26649
= 657 26650
imp 26651 89
all 26652
imp 26653 89
* 1 26650
+ 26655 148
= 908 26656
imp 26657 89
all 26658
imp 26659 89
imp 26660 89
imp 26654 26661
imp 26662 89
imp 24565 1386
all 26664
all 26665
imp 26666 89
imp 1385 26667
imp 26668 89
imp 26669 89
all 26670
imp 26671 89
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
imp 26663 26676
imp 26677 89
imp 26678 89
imp 26648 26679
imp 26680 89
imp 26681 89
imp 26587 26682
imp 26683 89
imp 26684 89
imp 26580 26685
imp 26686 89
imp 5095 1484
imp 26688 89
imp 26689 89
all 26690
imp 26691 89
imp 1493 5764
all 26693
all 26694
imp 26695 1528
imp 26696 89
imp 26697 89
imp 943 26698
imp 26699 89
imp 26700 89
all 26701
imp 26702 89
imp 26703 89
all 26704
imp 26705 89
imp 26706 1551
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 392 26712
imp 362 26713
all 26714
= 1563 4507
imp 26716 89
all 26717
imp 26718 89
= 1580 5248
imp 26720 89
all 26721
imp 26722 89
imp 10722 1599
imp 329 26724
imp 1590 26725
all 26726
= 3344 1626
imp 26728 89
all 26729
imp 26730 89
imp 26731 89
imp 1624 26732
imp 26733 89
imp 26734 1666
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 26739 89
all 26740
imp 26741 89
imp 26734 1707
imp 26743 89
imp 26744 89
all 26745
imp 26746 89
imp 26747 89
all 26748
imp 26749 89
imp 26750 1897
imp 26742 26751
imp 1615 26752
imp 26727 26753
imp 26723 26754
imp 1577 26755
imp 1573 26756
imp 26719 26757
all 26758
all 26759
all 26760
all 26761
all 26762
all 26763
all 26764
all 26765
all 26766
all 26767
all 26768
all 26769
all 26770
all 26771
imp 1561 26772
imp 329 26773
imp 26715 26774
imp 26692 26775
imp 437 26776
imp 1424 26777
imp 5059 26778
imp 26687 26779
all 26780
all 26781
all 26782
all 26783
all 26784
imp 8844 989
imp 26786 89
imp 26787 89
imp 943 26788
imp 26789 89
imp 26790 89
all 26791
imp 26792 89
imp 26793 89
all 26794
imp 26795 89
imp 26796 1029
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 928 26804
imp 24748 26805
all 26806
all 26807
imp 26808 89
imp 907 26809
imp 26810 89
imp 26811 89
all 26812
imp 26813 89
imp 26814 89
all 26815
imp 26816 89
= 678 1108
imp 26818 89
all 26819
imp 26820 89
= 1131 1724
imp 26822 89
all 26823
imp 26824 89
imp 26825 1140
imp 26826 89
imp 26827 89
imp 1130 26828
imp 26829 89
imp 26830 1285
imp 26830 89
imp 26832 1336
imp 26833 89
imp 26831 26834
imp 26835 89
imp 928 26836
imp 5877 26837
all 26838
all 26839
imp 26840 89
imp 1107 26841
imp 26842 89
imp 26843 89
imp 1106 26844
imp 26845 89
imp 26846 89
all 26847
imp 26848 89
imp 26849 89
all 26850
imp 26851 89
imp 26852 89
all 26853
imp 26854 89
imp 26855 89
all 26856
imp 26857 89
imp 1105 26858
imp 1089 26859
imp 26821 26860
all 26861
all 26862
all 26863
* 1170 809
s 26865
= 657 26866
imp 26867 89
all 26868
imp 26869 89
* 1 26866
+ 26871 148
= 1058 26872
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
imp 26870 26877
imp 26878 89
imp 24748 1386
all 26880
all 26881
imp 26882 89
imp 1385 26883
imp 26884 89
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
all 26889
imp 26890 89
imp 26891 89
imp 26879 26892
imp 26893 89
imp 26894 89
imp 26864 26895
imp 26896 89
imp 26897 89
imp 1067 26898
imp 26899 89
imp 26900 89
imp 26817 26901
imp 26902 89
imp 5825 1484
imp 26904 89
imp 26905 89
all 26906
imp 26907 89
imp 1493 2271
all 26909
all 26910
imp 26911 1528
imp 26912 89
imp 26913 89
imp 943 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 26919 89
all 26920
imp 26921 89
imp 26922 1551
imp 26923 89
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
imp 392 26928
imp 362 26929
all 26930
= 1563 5248
imp 26932 89
all 26933
imp 26934 89
= 1580 5979
imp 26936 89
all 26937
imp 26938 89
imp 1590 17410
all 26940
imp 26941 1900
imp 26939 26942
imp 1577 26943
imp 1573 26944
imp 26935 26945
all 26946
all 26947
all 26948
all 26949
all 26950
all 26951
all 26952
all 26953
all 26954
all 26955
all 26956
all 26957
all 26958
all 26959
imp 1561 26960
imp 329 26961
imp 26931 26962
imp 26908 26963
imp 437 26964
imp 1424 26965
imp 5789 26966
imp 26903 26967
all 26968
all 26969
all 26970
all 26971
all 26972
all 26973
imp 907 2935
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
imp 1105 3036
imp 1089 26983
imp 1072 26984
all 26985
all 26986
all 26987
imp 1385 3064
imp 26989 89
imp 26990 89
all 26991
imp 26992 89
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 1384 26997
imp 26998 89
imp 26999 89
imp 26988 27000
imp 27001 89
imp 27002 89
imp 1067 27003
imp 27004 89
imp 27005 89
imp 26982 27006
imp 27007 89
imp 6512 1484
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
imp 3192 1551
imp 27014 89
imp 27015 89
all 27016
imp 27017 89
imp 27018 89
imp 392 27019
imp 362 27020
all 27021
= 1580 6663
imp 27023 89
all 27024
imp 27025 89
imp 11553 1599
imp 329 27027
imp 1590 27028
all 27029
imp 27030 1900
imp 27026 27031
imp 1577 27032
imp 1573 27033
imp 1569 27034
all 27035
all 27036
all 27037
all 27038
all 27039
all 27040
all 27041
all 27042
all 27043
all 27044
all 27045
all 27046
all 27047
all 27048
imp 1561 27049
imp 329 27050
imp 27022 27051
imp 27013 27052
imp 437 27053
imp 1424 27054
imp 3088 27055
imp 27008 27056
all 27057
all 27058
all 27059
all 27060
all 27061
all 27062
all 27063
imp 913 3723
all 27065
all 27066
imp 27067 89
imp 907 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
all 27074
imp 27075 89
imp 27076 1408
imp 27077 89
imp 7180 1484
imp 27079 89
imp 27080 89
all 27081
imp 27082 89
imp 3952 1551
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 392 27089
imp 362 27090
all 27091
imp 27092 1921
imp 27083 27093
imp 437 27094
imp 1424 27095
imp 3876 27096
imp 27078 27097
all 27098
all 27099
all 27100
all 27101
all 27102
all 27103
all 27104
all 27105
spec 1936 1073 12329
spec 27106 944 27107
spec 27064 1058 27108
spec 26974 809 27109
spec 26785 522 27110
spec 26548 148 27111
spec 26280 133 27112
spec 26012 17 27113
spec 25751 5 27114
spec 25469 1 27115
intro 27116
gen 27117
gen 27118
gen 27119
gen 27120
gen 27121
gen 27122
gen 27123
gen 27124
gen 27125
gen 27126
mp 1948 25191 27127
intro 27128
imp 837 322
imp 322 837
imp 27131 89
imp 27130 27132
imp 596 306
imp 322 27134
all 27135
* 133 148
= 59 27137
imp 27138 89
all 27139
imp 27140 89
imp 27141 305
imp 305 27141
imp 27143 89
imp 27142 27144
imp 27145 89
imp 27136 27146
= 59 167
imp 27148 89
all 27149
imp 27150 89
imp 27151 465
imp 465 27151
imp 27153 89
imp 27152 27154
imp 27155 89
imp 881 27156
all 27157
spec 893 5 12329
spec 27158 17 27159
spec 27147 1 27160
mp 897 27161 12329
mp 27130 12329 12329
intro 27163
intro 27164
mp 27133 27162 27165
intro 27166
dne 27167
* 5 17
* 1 133
= 414 27170
spec 66 17 12329
spec 27171 5 27172
subst 333 69 27169 27173 12329
mp 837 27168 27174
intro 27175
mp 898 12329 27176
= 1 625
refl 69
law 27179
subst 27178 69 27169 27173 27180
= 70 133
imp 27182 89
all 27183
imp 27184 89
= 70 169
imp 27186 89
all 27187
imp 27188 89
imp 27185 27189
spec 877 1 12329
spec 876 5 27191
spec 27190 17 27192
mp 322 27193 12329
subst 333 27169 69 27181 27194
intro 27195
mp 899 27177 27196
intro 27197
intro 27198
gen 27199
gen 27200
gen 27201
mp 906 27129 27202
intro 27203
* 17 51
spec 53 17 12329
= 59 169
imp 27207 89
all 27208
imp 27209 89
imp 305 858
imp 322 27211
all 27212
imp 27213 89
imp 854 27214
imp 27215 89
imp 27216 89
imp 97 27217
imp 27218 89
= 55 133
imp 27220 89
all 27221
imp 27222 89
imp 465 858
imp 305 27224
all 27225
imp 27226 89
imp 27223 27227
imp 27228 89
imp 27229 89
imp 854 27230
imp 27231 89
= 59 683
imp 27233 89
all 27234
imp 27235 89
* 148 51
= 59 27237
imp 27238 89
all 27239
imp 27240 89
imp 27236 27241
imp 27151 27242
imp 27232 27243
= 55 148
imp 27245 89
all 27246
imp 27247 89
imp 596 858
imp 465 27249
all 27250
imp 27251 89
imp 27248 27252
imp 27253 89
imp 27254 89
imp 27223 27255
imp 27256 89
= 59 27205
imp 27258 89
all 27259
imp 27260 89
imp 832 27261
imp 837 27262
imp 27257 27263
all 27264
imp 596 25075
all 27266
imp 27267 89
imp 804 27268
imp 27269 89
imp 27270 89
imp 808 27271
imp 27272 89
imp 827 837
imp 832 27274
imp 27273 27275
all 27276
all 27277
spec 844 1 12329
spec 843 5 27279
spec 27278 51 27280
spec 27265 17 27281
spec 27244 1 27282
spec 869 1 12329
spec 868 5 27284
mp 881 27285 12329
mp 27219 27283 27286
* 1 17
= 27288 70
spec 27208 17 12329
= 1 169
spec 27171 1 27172
refl 70
law 27293
subst 27291 70 27288 27292 27294
mp 27289 27290 27295
intro 27296
mp 27210 27287 27297
mp 885 27298 12329
subst 333 27205 17 27206 27299
intro 27300
mp 886 12329 27301
= 70 148
imp 27303 89
all 27304
imp 27305 89
= 70 556
imp 27307 89
all 27308
imp 27309 89
imp 27306 27310
spec 876 17 27191
spec 27311 5 27312
mp 305 27313 12329
intro 27314
mp 887 27302 27315
intro 27316
intro 27317
gen 27318
gen 27319
gen 27320
mp 894 27204 27321
intro 27322
= 558 625
imp 27324 89
all 27325
imp 27326 89
* 133 64
= 27328 69
spec 27325 64 12329
* 148 27169
= 27331 1
* 414 5
* 556 17
= 27334 27288
refl 27333
law 27336
subst 27335 414 17 12329 27337
= 1 27334
* 556 1
* 148 59
= 27340 27341
* 523 1
* 522 59
= 27343 27344
all 27345
spec 86 133 12329
spec 27346 1 27347
spec 27342 5 27348
subst 27339 27333 27328 27349 27337
subst 27332 27333 69 27338 27350
mp 27329 27330 27351
intro 27352
mp 27327 12329 27353
intro 27354
gen 27355
mp 490 12329 27356
intro 27357
dne 27358
intro 27359
gen 27360
gen 27361
gen 27362
mp 878 27323 27363
intro 27364
spec 97 5 12329
mp 854 12329 27366
spec 97 1 12329
mp 97 12329 27368
spec 846 1 12329
spec 335 51 27370
imp 465 879
spec 27372 1 12329
mp 305 27373 12329
mp 322 27374 12329
mp 306 27371 27375
intro 27376
intro 27377
gen 27378
mp 861 27369 27379
intro 27380
mp 864 27367 27381
intro 27382
intro 27383
gen 27384
gen 27385
mp 870 27365 27386
intro 27387
spec 92 5 12329
subst 499 5 1 12329 27389
intro 27390
gen 27391
gen 27392
mp 847 27388 27393
intro 27394
imp 432 89
* 133 809
= 59 27397
imp 27398 89
all 27399
imp 27400 89
* 133 522
= 59 27402
imp 27403 89
all 27404
imp 27405 89
* 148 1058
= 59 27407
imp 27408 89
all 27409
imp 27410 89
* 148 809
= 59 27412
imp 27413 89
all 27414
imp 27415 89
imp 27416 322
imp 27411 27417
all 27418
imp 27419 89
imp 27406 27420
imp 27421 89
imp 27422 89
imp 27401 27423
imp 27424 89
imp 27425 89
all 27426
* 522 944
= 59 27428
imp 27429 89
all 27430
imp 27431 89
imp 27432 466
all 27433
imp 27434 89
imp 322 27435
imp 27436 89
imp 27437 89
imp 27411 27438
imp 27439 89
imp 27440 89
all 27441
imp 27442 89
* 5 133
* 5 148
spec 779 27445 12329
spec 27443 27444 27446
= 70 27137
imp 27448 89
all 27449
imp 27450 89
= 414 27402
imp 27452 89
all 27453
imp 27454 89
= 414 27397
imp 27456 89
all 27457
imp 27458 89
mp 27422 12329 12329
intro 27460
intro 27461
mp 27424 12329 27462
intro 27463
dne 27464
mp 27419 12329 12329
intro 27466
intro 27467
mp 27421 27465 27468
intro 27469
dne 27470
spec 27418 17 27471
= 823 823
spec 27457 522 12329
refl 823
law 27475
mp 27473 27474 27476
intro 27477
mp 27459 27472 27478
= 828 828
spec 27453 148 12329
refl 828
law 27482
mp 27480 27481 27483
intro 27484
mp 27455 27479 27485
* 148 522
= 414 27487
imp 27488 89
all 27489
imp 27490 89
= 70 27487
imp 27492 89
all 27493
imp 27494 89
imp 499 25340
imp 583 27496
= 525 17
imp 27498 89
all 27499
imp 27500 89
imp 333 25611
imp 27501 27502
all 27503
spec 784 17 12329
spec 27504 5 27505
spec 27497 27137 27506
= 414 27412
imp 27508 89
all 27509
imp 27510 89
= 414 27407
imp 27512 89
all 27513
imp 27514 89
* 522 1058
= 59 27516
imp 27517 89
all 27518
imp 27519 89
imp 27520 305
imp 27432 27521
= 70 27412
imp 27523 89
all 27524
imp 27525 89
all 27522
imp 27527 89
imp 27526 27528
= 70 27407
imp 27530 89
all 27531
imp 27532 89
imp 27529 89
imp 27534 89
imp 27533 27535
mp 27534 12329 12329
intro 27537
intro 27538
mp 27536 12329 27539
intro 27540
dne 27541
mp 27527 12329 12329
intro 27543
intro 27544
mp 27529 27542 27545
intro 27546
dne 27547
spec 27522 17 27548
mp 27515 27549 12329
mp 27511 27550 12329
mp 491 27507 27551
* 522 809
= 59 27553
imp 27554 89
all 27555
imp 27556 89
* 522 17
* 27558 1
= 27559 523
imp 27560 89
all 27561
imp 27562 89
imp 333 27563
* 809 17
* 27565 1
= 27566 1540
imp 27567 89
all 27568
imp 27569 89
imp 333 27570
all 27571
spec 793 133 12329
spec 27572 1 27573
spec 27564 148 27574
imp 22977 813
imp 3266 27576
= 525 809
imp 27578 89
all 27579
imp 27580 89
all 27577
imp 27582 89
imp 27581 27583
= 525 1058
imp 27585 89
all 27586
imp 27587 89
imp 27584 89
imp 27589 89
imp 27588 27590
mp 27589 12329 12329
intro 27592
intro 27593
mp 27591 12329 27594
intro 27595
dne 27596
mp 27582 12329 12329
intro 27598
intro 27599
mp 27584 27597 27600
intro 27601
dne 27602
spec 27577 1 27603
= 27340 27407
imp 27605 89
all 27606
imp 27607 89
imp 27563 333
imp 2600 27609
imp 27570 333
imp 2628 27611
all 27612
spec 799 133 12329
spec 27613 1 27614
spec 27610 809 27615
mp 2651 27616 12329
= 1 556
refl 414
law 27619
subst 27618 414 5 12329 27620
mp 27533 12329 12329
intro 27622
intro 27623
mp 27536 12329 27624
intro 27625
dne 27626
subst 27432 5 414 27621 27627
mp 27608 27617 27628
mp 22977 27604 27629
= 27340 27412
imp 27631 89
all 27632
imp 27633 89
spec 27610 522 27615
mp 2651 27635 12329
mp 27526 12329 12329
intro 27637
intro 27638
mp 27529 27542 27639
intro 27640
dne 27641
subst 27520 5 414 27621 27642
mp 27634 27636 27643
mp 813 27630 27644
mp 596 27575 27645
subst 27557 414 5 12329 27646
mp 27495 27552 27647
mp 27491 12329 27648
intro 27649
gen 27650
mp 498 27486 27651
intro 27652
dne 27653
mp 27451 12329 27654
intro 27655
gen 27656
mp 27427 27447 27657
intro 27658
dne 27659
mp 837 12329 27660
intro 27661
= 1 833
= 27170 0
subst 308 5 0 12329 23833
spec 49 17 12329
subst 27664 0 5 27665 27666
refl 27169
law 27668
subst 27663 27169 0 27667 27669
spec 102 1 12329
subst 333 0 27169 27670 27671
mp 837 12329 27672
intro 27673
mp 27396 27662 27674
intro 27675
dne 27676
intro 27677
intro 27678
intro 27679
gen 27680
gen 27681
gen 27682
gen 27683
gen 27684
mp 845 27395 27685
intro 27686
spec 489 1 12329
= 148 214
imp 27689 89
all 27690
spec 219 133 12329
mp 2651 27692 12329
= 169 17
* 169 214
= 27695 241
* 167 214
* 133 214
= 27697 27698
= 167 133
imp 27699 27700
* 23149 214
= 27702 242
= 23149 5
imp 27703 27704
all 27705
spec 250 169 12329
spec 27706 17 27707
spec 27701 1 27708
* 167 1
= 27710 414
* 167 522
= 27712 1
* 683 5
* 2698 17
= 27715 1
* 1 522
= 525 27717
spec 66 148 12329
spec 27718 17 27719
subst 27716 167 828 27720 12329
* 5 27137
= 1 27715
* 27137 5
* 27487 17
= 27725 1
* 133 27445
* 148 823
= 27728 1
* 27444 148
* 828 1
* 17 558
= 27731 27732
* 169 1
* 133 59
= 27734 27735
all 27736
spec 86 5 12329
spec 27737 133 27738
spec 27733 148 27739
* 169 148
= 27712 27717
* 1 148
= 558 27743
spec 66 133 12329
spec 27744 5 27745
refl 27741
law 27747
subst 27742 169 27444 27746 27748
= 1 27712
* 148 70
= 27710 27751
spec 27346 5 27347
spec 27752 148 27753
subst 27750 27741 27727 27754 27748
subst 27729 27741 27730 27749 27755
subst 27729 27730 27722 27740 27756
* 133 556
* 148 27558
= 27759 558
spec 27718 5 27719
refl 27758
law 27762
subst 27760 556 27445 27761 27763
* 27487 1
* 148 525
= 27765 27766
spec 27346 148 27347
spec 27767 5 27768
subst 27726 27758 27727 27764 27769
subst 27726 27727 27722 27757 27770
= 27715 27288
spec 27718 133 27719
refl 27714
law 27774
subst 27772 683 27137 27773 27775
subst 27716 27724 27722 27771 27776
subst 27723 27714 27722 27777 27775
subst 27713 27730 27722 27740 27749
subst 27713 27722 27714 27778 27779
subst 27713 27714 828 27721 27780
subst 27711 148 214 12329 27781
mp 27696 27709 27782
mp 27694 12329 27783
intro 27784
gen 27785
mp 27691 27693 27786
intro 27787
dne 27788
mp 330 27688 27789
intro 27790
mp 491 12329 27791
intro 27792
gen 27793
mp 789 12329 27794
intro 27795
dne 27796
intro 27797
intro 27798
gen 27799
gen 27800
gen 27801
mp 800 27687 27802
intro 27803
* 683 1
= 27805 167
imp 27806 89
all 27807
imp 27808 89
spec 27807 1 12329
= 27714 1
* 133 70
* 148 169
= 27813 558
refl 27812
law 27815
subst 27814 70 5 12329 27816
* 1 833
= 1 27813
= 27813 1
* 133 27288
* 148 27444
= 27822 1
* 1 625
* 5 683
= 27825 59
spec 27744 17 27745
refl 27824
law 27828
subst 27826 625 833 27827 27829
* 27170 17
* 27445 1
* 5 558
= 27832 27833
spec 86 1 12329
spec 85 133 27835
spec 27834 17 27836
* 414 17
* 556 133
= 27839 27170
spec 27744 1 27745
refl 27838
law 27842
subst 27840 414 27170 27841 27843
= 1 27839
spec 27342 17 27348
subst 27845 27838 27821 27846 27843
subst 27823 27838 27831 27844 27847
subst 27823 27831 27824 27837 27848
subst 27823 27824 27818 27830 27849
subst 27814 70 27288 27292 27816
subst 27820 27821 27818 27850 27851
subst 27819 27812 27818 27852 27816
* 833 1
= 27724 1
* 17 27170
= 27727 1
* 27288 133
* 27444 1
* 5 414
= 27859 27860
spec 85 17 27835
spec 27861 133 27862
* 70 133
= 27741 27743
refl 27864
law 27866
subst 27865 70 27288 27292 27867
= 1 27741
all 27342
spec 86 17 12329
spec 27870 1 27871
spec 27736 133 27872
subst 27869 27864 27856 27873 27867
subst 27857 27864 27858 27868 27874
subst 27857 27858 27818 27863 27875
* 17 414
= 27758 414
refl 27877
law 27879
subst 27878 414 27170 27841 27880
* 27137 1
* 133 558
= 27882 27883
spec 27870 133 27871
spec 27884 1 27885
subst 27855 27877 27856 27881 27886
subst 27855 27856 27818 27876 27887
= 27714 64
refl 786
law 27890
subst 27889 625 833 27827 27891
subst 27811 27854 27818 27888 27892
subst 27811 27818 27812 27853 27893
subst 27811 27812 169 27817 27894
mp 787 27810 27895
intro 27896
mp 27809 12329 27897
intro 27898
gen 27899
mp 332 12329 27900
intro 27901
dne 27902
intro 27903
gen 27904
gen 27905
gen 27906
mp 794 27804 27907
intro 27908
= 558 17
imp 27910 89
all 27911
imp 27912 89
= 525 133
imp 27914 89
all 27915
imp 27916 89
= 27341 17
spec 27915 59 12329
* 522 69
= 27920 1
* 27558 5
= 27922 1
= 27922 64
refl 27340
law 27925
subst 27924 556 133 12329 27926
subst 27923 414 17 12329 27927
= 1 27922
* 522 70
= 27559 27930
* 1540 1
* 809 59
= 27932 27933
all 27934
spec 86 148 12329
spec 27935 5 27936
spec 27931 1 27937
subst 27929 27340 27341 27938 27926
subst 27921 27340 17 27928 27939
mp 27918 27919 27940
intro 27941
mp 27917 12329 27942
intro 27943
gen 27944
mp 490 12329 27945
intro 27946
dne 27947
mp 27913 12329 27948
intro 27949
gen 27950
mp 490 12329 27951
intro 27952
dne 27953
intro 27954
intro 27955
gen 27956
gen 27957
gen 27958
mp 785 27909 27959
intro 27960
= 25 17
imp 27962 89
all 27963
imp 27964 89
= 134 133
imp 27966 89
all 27967
imp 27968 89
imp 596 466
all 27970
imp 27971 89
imp 322 27972
imp 27973 89
imp 27974 89
imp 465 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27969 27980
= 25 148
imp 27982 89
all 27983
imp 27984 89
imp 27985 774
all 27986
spec 777 5 12329
spec 27987 5 27988
spec 27981 1 27989
spec 107 5 12329
mp 27965 27990 27991
gen 27992
gen 27993
mp 780 27961 27994
intro 27995
= 25 370
imp 27997 89
all 27998
imp 27999 89
imp 28000 774
all 28001
all 28002
imp 777 28003
all 28004
= 25 0
imp 28006 89
all 28007
imp 28008 89
imp 28009 774
all 28010
all 28011
ind 777
imp 305 348
all 28014
imp 28015 89
imp 92 28016
imp 28017 89
imp 28018 89
imp 322 28019
imp 28020 89
spec 772 1 12329
= 70 17
imp 28023 89
all 28024
imp 28025 89
imp 305 305
imp 322 28027
all 28028
imp 28029 89
imp 28026 28030
imp 28031 89
imp 28032 89
imp 333 28033
imp 28034 89
spec 346 5 12329
mp 28009 28036 12329
subst 308 5 0 28037 23833
spec 356 1 12329
subst 28035 0 5 28038 28039
mp 28021 28022 28040
intro 28041
intro 28042
gen 28043
gen 28044
mp 28012 28013 28045
imp 407 323
= 415 17
imp 28048 89
all 28049
imp 28050 89
imp 28051 89
imp 392 28052
imp 28053 89
imp 413 28054
imp 28055 89
imp 28047 28056
imp 28057 89
imp 28058 89
all 28059
spec 457 1 12329
spec 456 5 28061
imp 761 89
all 28063
imp 28064 89
imp 613 89
all 28066
imp 25086 774
= 25 809
imp 28069 89
all 28070
imp 28071 89
imp 28072 774
all 28073
spec 28074 1 12329
spec 28068 17 28075
spec 460 1 12329
spec 459 133 28077
= 134 656
imp 28079 89
all 28080
imp 28081 89
= 149 5
imp 28083 89
all 28084
imp 28085 89
imp 28086 207
imp 741 28087
= 678 17
imp 28089 89
all 28090
imp 28091 89
= 678 5
imp 28093 89
all 28094
imp 28095 89
imp 129 28096
imp 28092 28097
all 28098
spec 146 214 12329
spec 28099 17 28100
spec 28088 370 28101
mp 28055 12329 12329
intro 28103
intro 28104
mp 28057 12329 28105
intro 28106
dne 28107
= 0 17
imp 28109 89
= 2 133
imp 28111 89
all 28112
imp 28113 89
spec 25160 17 25161
spec 112 17 12329
mp 28114 28115 28116
subst 212 0 17 12329 25180
mp 407 12329 28118
intro 28119
mp 28110 28117 28120
mp 413 28108 28121
mp 392 12329 12329
intro 28123
intro 28124
mp 28053 28122 28125
intro 28126
dne 28127
mp 392 28102 28128
mp 28082 28129 12329
mp 25108 28078 28130
mp 1983 28076 28131
imp 813 597
all 28133
imp 28134 89
imp 465 28135
imp 28136 89
imp 28137 89
imp 596 28138
imp 28139 89
imp 28140 89
all 28141
imp 28142 89
spec 28141 1 12329
= 17 133
imp 2577 28145
+ 525 133
= 28147 148
imp 28148 89
all 28149
imp 28150 89
imp 28151 89
imp 682 28152
imp 28153 89
imp 2251 28154
imp 28155 89
imp 28146 28156
imp 28157 89
imp 813 322
imp 465 28159
all 28160
imp 28161 89
imp 596 28162
imp 28163 89
imp 28164 89
imp 305 28165
imp 28166 89
imp 28167 28140
imp 28158 28168
= 5 148
imp 2619 28170
+ 1542 17
= 28172 522
imp 28173 89
all 28174
imp 28175 89
imp 28176 89
imp 1493 28177
imp 28178 89
imp 2247 28179
imp 28180 89
imp 28171 28181
imp 28182 89
imp 22977 322
imp 305 28184
all 28185
imp 28186 89
imp 813 28187
imp 28188 89
imp 28189 89
imp 322 28190
imp 28191 89
imp 22977 28159
all 28193
imp 28194 89
imp 596 28195
imp 28196 89
imp 28197 89
imp 813 28198
imp 28199 89
imp 28192 28200
imp 28183 28201
all 28202
imp 2512 732
+ 22881 17
= 28205 133
imp 28206 89
all 28207
imp 28208 89
imp 28209 89
imp 1428 28210
imp 28211 89
imp 2198 28212
imp 28213 89
imp 28204 28214
imp 28215 89
imp 3266 322
imp 305 28217
all 28218
imp 28219 89
imp 22977 28220
imp 28221 89
imp 28222 89
imp 322 28223
imp 28224 89
imp 3266 475
all 28226
imp 28227 89
imp 305 28228
imp 28229 89
imp 28230 89
imp 22977 28231
imp 28232 89
imp 28225 28233
imp 28216 28234
all 28235
all 28236
spec 766 133 12329
spec 28237 17 28238
spec 28203 5 28239
spec 28169 1 28240
mp 753 28241 12329
mp 613 28242 12329
mp 761 28144 28243
intro 28244
mp 28143 12329 28245
intro 28246
gen 28247
mp 28067 28132 28248
intro 28249
dne 28250
mp 28065 12329 28251
intro 28252
gen 28253
mp 28060 28062 28254
intro 28255
dne 28256
mp 774 12329 28257
intro 28258
subst 28035 0 5 27665 28039
mp 28021 28022 28260
intro 28261
mp 774 12329 28262
intro 28263
mp 27396 28259 28264
intro 28265
dne 28266
intro 28267
gen 28268
gen 28269
intro 28270
gen 28271
mp 28005 28046 28272
mp 778 27996 28273
intro 28274
imp 596 28159
all 28276
imp 28277 89
imp 596 28278
imp 28279 89
imp 28280 89
imp 465 28281
imp 28282 89
imp 28283 28140
imp 813 466
all 28285
imp 28286 89
imp 322 28287
imp 28288 89
imp 28289 89
imp 596 28290
imp 28291 89
imp 305 28159
all 28293
imp 28294 89
imp 596 28295
imp 28296 89
imp 28297 89
imp 322 28298
imp 28299 89
imp 28292 28300
all 28301
spec 486 17 12329
spec 28302 133 28303
spec 28284 1 28304
+ 148 525
= 534 28306
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
all 28311
imp 28312 89
+ 148 1540
+ 522 1542
= 28314 28315
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28167 28283
imp 28322 28323
+ 522 25317
+ 133 22881
= 28325 28326
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
imp 596 28184
all 28334
imp 28335 89
imp 813 28336
imp 28337 89
imp 28338 89
imp 465 28339
imp 28340 89
imp 28341 28192
imp 28333 28342
all 28343
+ 148 25588
+ 133 2556
= 28345 28346
imp 28347 89
all 28348
imp 28349 89
imp 28350 89
all 28351
imp 28352 89
imp 465 28217
all 28354
imp 28355 89
imp 22977 28356
imp 28357 89
imp 28358 89
imp 305 28359
imp 28360 89
imp 28361 28225
imp 28353 28362
all 28363
all 28364
spec 618 133 12329
spec 28365 5 28366
spec 28344 17 28367
spec 28324 1 28368
imp 2577 408
+ 525 5
= 28371 148
imp 28372 89
all 28373
imp 28374 89
imp 28375 89
imp 692 28376
imp 28377 89
imp 2251 28378
imp 28379 89
imp 28370 28380
imp 28381 89
= 1541 28315
imp 28383 89
all 28384
imp 28385 89
imp 28386 89
all 28387
imp 28388 89
imp 28382 28389
imp 432 25291
= 442 522
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
imp 441 28396
imp 28397 89
imp 437 28398
imp 28399 89
imp 28391 28400
imp 28401 89
+ 809 414
= 510 28403
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
all 28408
imp 28409 89
imp 28402 28410
all 28411
spec 729 17 12329
spec 28412 133 28413
spec 28390 5 28414
mp 753 28415 12329
mp 28313 28369 28416
mp 613 28417 12329
mp 605 28305 28418
intro 28419
intro 28420
gen 28421
gen 28422
gen 28423
gen 28424
mp 767 28275 28425
intro 28426
imp 407 212
= 23765 148
imp 28429 89
imp 624 28430
imp 28431 89
imp 28432 89
all 28433
imp 28434 89
imp 413 28435
imp 28436 89
imp 28428 28437
imp 28438 89
imp 28439 89
all 28440
= 393 522
imp 28442 89
imp 392 28443
imp 28444 89
imp 28445 89
all 28446
imp 28447 89
imp 437 28448
imp 28449 89
imp 643 28450
imp 28451 89
imp 28452 89
all 28453
imp 28454 89
spec 651 17 12329
spec 28455 5 28456
+ 522 558
= 557 28458
imp 28459 89
all 28460
imp 28461 89
imp 28462 89
all 28463
imp 28464 89
spec 28463 1 12329
+ 5 70
* 17 0
+ 133 28468
= 28467 28469
spec 721 0 12329
= 510 1
+ 169 17
= 28473 1
* 133 0
+ 148 28475
= 1 28476
= 28476 1
+ 133 0
add0 133
law 28480
= 28476 149
refl 28469
law 28483
subst 28482 28468 0 25173 28484
subst 28478 28479 133 28481 28485
subst 28477 28469 133 28486 28484
= 5 133
imp 407 28488
= 190 133
imp 28490 89
all 28491
imp 28492 89
+ 414 17
= 28494 148
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
imp 28493 28499
imp 28500 89
imp 413 28501
imp 28502 89
imp 28489 28503
imp 28504 89
= 168 522
imp 28506 89
imp 692 28507
imp 28508 89
imp 28509 89
all 28510
imp 28511 89
imp 737 28512
imp 28513 89
imp 2643 28514
imp 28515 89
imp 731 25291
+ 558 5
= 28518 522
imp 28519 89
all 28520
imp 28521 89
imp 28522 89
imp 624 28523
imp 28524 89
imp 737 28525
imp 28526 89
imp 28517 28527
imp 28528 89
imp 28529 28429
imp 28516 28530
= 7 809
imp 28532 89
all 28533
imp 28534 89
+ 27558 1
= 28536 809
imp 28537 89
imp 28535 28538
imp 28539 89
imp 28540 89
all 28541
imp 28542 89
imp 2251 28543
imp 28544 89
imp 2578 28545
imp 28546 89
imp 2577 2499
= 28371 809
imp 28549 89
all 28550
imp 28551 89
imp 28552 89
imp 692 28553
imp 28554 89
imp 2251 28555
imp 28556 89
imp 28548 28557
imp 28558 89
imp 28559 694
imp 28547 28560
all 28561
= 626 1058
imp 28563 89
imp 624 28564
imp 28565 89
imp 28566 89
all 28567
imp 28568 89
imp 413 28569
imp 28570 89
imp 620 28571
imp 28572 89
imp 407 22978
= 415 1058
imp 28575 89
all 28576
imp 28577 89
imp 28578 89
imp 392 28579
imp 28580 89
imp 413 28581
imp 28582 89
imp 28574 28583
imp 28584 89
= 393 809
imp 28585 28586
imp 28573 28587
all 28588
all 28589
spec 717 133 12329
spec 28590 17 28591
spec 28562 1 28592
spec 28531 5 28593
mp 28439 28594 12329
mp 28505 28595 12329
subst 28474 133 28469 28487 28596
+ 27288 5
= 1 28473
= 28473 42
refl 442
law 28601
subst 28600 70 27288 27292 28602
subst 28599 442 28598 28603 28602
+ 5 27288
= 25 42
spec 15 5 12329
spec 28606 27288 28607
= 510 25
refl 28467
law 28610
subst 28609 70 27288 27292 28611
subst 28472 28605 28598 28608 28612
subst 28472 28598 442 28604 28613
subst 28472 442 28469 28597 28614
mp 28470 28471 28615
intro 28616
mp 723 28466 28617
intro 28618
mp 28465 12329 28619
intro 28620
gen 28621
mp 28441 28457 28622
intro 28623
dne 28624
intro 28625
gen 28626
gen 28627
gen 28628
mp 730 28427 28629
intro 28630
+ 683 1
= 28632 522
imp 28633 89
imp 692 28634
imp 28635 89
imp 28636 89
all 28637
imp 28638 89
imp 737 28639
imp 28640 89
imp 2846 28641
imp 28642 89
imp 28529 630
imp 28643 28644
imp 737 28645
imp 28559 697
imp 28547 28647
imp 2251 28648
all 28649
imp 28586 89
imp 392 28651
imp 28652 89
imp 28585 28653
imp 28573 28654
imp 413 28655
all 28656
all 28657
spec 711 133 12329
spec 28658 17 28659
spec 28650 5 28660
spec 28646 1 28661
mp 413 28662 28121
mp 637 28663 12329
mp 426 28664 12329
mp 394 12329 12329
intro 28666
intro 28667
mp 396 28665 28668
intro 28669
dne 28670
mp 394 12329 28671
intro 28672
+ 625 5
= 28674 1
mp 409 12329 12329
intro 28676
intro 28677
mp 425 12329 28678
intro 28679
dne 28680
mp 407 28681 12329
spec 3 1 12329
= 28674 13
= 625 1
* 0 5
spec 49 5 12329
= 625 27288
subst 28688 17 0 12329 27180
subst 28685 28686 0 28687 28689
refl 393
law 28691
subst 28684 69 0 28690 28692
subst 28675 2 1 28683 28693
subst 28675 1 133 28682 28694
mp 394 12329 28695
intro 28696
mp 795 28673 28697
intro 28698
dne 28699
intro 28700
intro 28701
gen 28702
gen 28703
gen 28704
gen 28705
mp 718 28631 28706
intro 28707
mp 634 12329 12329
intro 28709
intro 28710
mp 636 12329 28711
intro 28712
dne 28713
mp 413 28714 12329
= 28674 148
imp 28716 89
imp 741 28717
imp 28718 89
= 742 522
imp 28720 89
all 28721
imp 28722 89
imp 28723 89
imp 741 28724
imp 28725 89
imp 682 28721
imp 28727 89
+ 2698 1
= 28729 809
imp 28730 89
imp 28535 28731
imp 28732 89
= 133 1
imp 732 89
imp 28734 28735
= 190 522
imp 28737 89
all 28738
imp 28739 89
+ 683 5
= 28741 522
imp 28742 89
imp 28740 28743
imp 28744 89
= 678 809
imp 28746 89
all 28747
imp 28748 89
+ 2698 17
= 28750 809
imp 28751 89
imp 28749 28752
imp 28753 89
+ 523 1
= 28755 809
imp 28756 89
imp 28535 28757
imp 28758 89
= 148 5
imp 28760 288
imp 28761 89
imp 28759 28762
imp 28754 28763
= 657 1058
imp 28765 89
all 28766
imp 28767 89
+ 2670 133
= 28769 1058
imp 28770 89
imp 28768 28771
imp 28772 89
= 7 1058
imp 28774 89
all 28775
imp 28776 89
+ 1540 1
= 28778 1058
imp 28779 89
imp 28777 28780
imp 28781 89
= 522 5
imp 28734 89
imp 28783 28784
imp 28785 89
imp 28782 28786
imp 28773 28787
all 28788
+ 2673 17
= 28790 944
imp 28791 89
imp 2068 28792
imp 28793 89
= 7 944
imp 28795 89
all 28796
imp 28797 89
+ 25317 1
= 28799 944
imp 28800 89
imp 28798 28801
imp 28802 89
= 809 5
imp 28804 288
imp 28805 89
imp 28803 28806
imp 28794 28807
all 28808
all 28809
* 944 133
+ 28811 17
= 28812 1073
imp 28813 89
imp 23918 28814
imp 28815 89
= 7 1073
imp 28817 89
all 28818
imp 28819 89
+ 25588 1
= 28821 1073
imp 28822 89
imp 28820 28823
imp 28824 89
imp 28825 290
imp 28816 28826
all 28827
all 28828
all 28829
= 684 1080
imp 28831 89
imp 682 28832
imp 28833 89
= 693 1080
imp 28835 89
imp 692 28836
imp 28837 89
imp 28838 290
imp 28834 28839
all 28840
all 28841
all 28842
all 28843
spec 704 522 12329
spec 28844 148 28845
spec 28830 133 28846
spec 28810 5 28847
spec 28789 1 28848
spec 28764 17 28849
mp 28745 28850 12329
mp 28728 28851 12329
mp 732 12329 12329
intro 28853
intro 28854
mp 28736 28852 28855
intro 28856
dne 28857
subst 28733 5 17 28858 12329
intro 28859
mp 682 12329 12329
mp 28720 28861 12329
intro 28862
mp 28728 28860 28863
mp 688 12329 28864
intro 28865
gen 28866
mp 28722 12329 28867
intro 28868
dne 28869
intro 28870
mp 28723 12329 12329
intro 28872
intro 28873
mp 28725 12329 28874
intro 28875
dne 28876
mp 28723 28871 28877
intro 28878
mp 741 12329 12329
intro 28880
intro 28881
mp 28725 12329 28882
intro 28883
dne 28884
mp 741 28879 28885
intro 28886
imp 731 28170
imp 737 28726
imp 28889 89
imp 28888 28890
mp 28889 12329 12329
intro 28892
intro 28893
mp 28891 12329 28894
intro 28895
dne 28896
mp 737 28897 12329
mp 28726 28887 28898
intro 28899
mp 627 12329 12329
intro 28901
intro 28902
mp 629 12329 28903
intro 28904
dne 28905
mp 627 28900 28906
intro 28907
mp 624 12329 12329
intro 28909
intro 28910
mp 629 12329 28911
intro 28912
dne 28913
mp 624 28908 28914
intro 28915
mp 630 28916 12329
mp 28719 12329 28917
intro 28918
gen 28919
mp 632 28715 28920
intro 28921
dne 28922
intro 28923
intro 28924
intro 28925
gen 28926
gen 28927
gen 28928
gen 28929
mp 712 28708 28930
intro 28931
= 522 214
imp 28933 89
all 28934
spec 363 148 12329
= 358 370
imp 28937 89
all 28938
imp 28939 89
= 358 656
imp 28941 89
all 28942
imp 28943 89
= 657 5
imp 28945 89
all 28946
imp 28947 89
imp 28948 362
imp 28944 28949
imp 129 362
imp 437 28951
all 28952
spec 146 51 12329
spec 28953 189 28954
spec 28950 148 28955
imp 112 368
spec 196 0 12329
spec 28957 17 28958
mp 28114 28959 28116
mp 28940 28956 28960
intro 28861
intro 28962
mp 687 12329 28963
intro 28964
dne 28965
mp 682 28961 28966
mp 2251 28936 28967
= 148 17
imp 286 89
imp 28969 28970
imp 28971 89
= 657 6
imp 28973 89
all 28974
imp 28975 89
* 214 148
+ 28977 133
= 28978 809
imp 28979 89
imp 28976 28980
imp 28981 89
* 214 17
+ 28983 5
= 28984 809
imp 28985 89
imp 194 28986
imp 28987 89
= 134 522
imp 28989 89
all 28990
imp 28991 89
= 25087 133
imp 28993 89
all 28994
imp 28995 89
= 2743 5
imp 28997 89
all 28998
imp 28999 89
= 8 809
imp 29001 89
all 29002
imp 29003 89
= 522 1
imp 29004 29005
imp 29000 29006
spec 235 148 12329
spec 29007 17 29008
= 678 189
imp 29010 89
all 29011
imp 29012 89
* 6 133
+ 29014 17
= 29015 1058
+ 58 148
= 29017 1058
imp 29018 1983
imp 29016 29019
imp 29013 29020
= 657 370
imp 29022 89
all 29023
imp 29024 89
* 189 5
+ 29026 133
= 29027 944
+ 1978 522
= 29029 944
imp 29030 225
imp 29028 29031
imp 29025 29032
all 29033
= 1051 656
imp 29035 89
all 29036
imp 29037 89
+ 22589 148
= 29039 1073
+ 375 17
= 29041 1073
imp 29042 225
imp 29040 29043
imp 29038 29044
all 29045
all 29046
= 664 1080
= 667 1080
imp 29049 225
imp 29048 29050
imp 662 29051
all 29052
all 29053
all 29054
= 664 1068
= 667 1068
imp 29057 225
imp 29056 29058
imp 662 29059
all 29060
all 29061
all 29062
all 29063
spec 676 809 12329
spec 29064 1 29065
spec 29055 5 29066
spec 29047 133 29067
spec 29034 17 29068
spec 29021 148 29069
mp 194 29070 12329
mp 28985 29071 12329
mp 28979 29072 12329
mp 28996 29009 29073
= 1051 189
imp 29075 89
all 29076
imp 29077 89
* 6 522
+ 29079 148
= 29080 1058
+ 58 17
= 29082 1058
imp 29083 29004
imp 29081 29084
imp 29078 29085
= 2275 370
imp 29087 89
all 29088
imp 29089 89
+ 29026 522
= 29091 944
+ 1978 133
= 29093 944
imp 29094 225
imp 29092 29095
imp 29090 29096
all 29097
= 2200 656
imp 29099 89
all 29100
imp 29101 89
+ 22589 809
= 29103 1073
imp 29104 29043
imp 29102 29105
all 29106
all 29107
spec 29055 133 29066
spec 29108 5 29109
spec 29098 148 29110
spec 29086 17 29111
mp 28976 29112 12329
mp 28979 29113 12329
mp 28985 29114 12329
mp 28992 29074 29115
mp 28969 12329 29116
+ 28977 5
= 28978 29118
+ 1 148
= 29120 42
imp 29121 28969
+ 1 522
= 29123 13
imp 29124 28783
all 29125
spec 46 133 12329
spec 29126 5 29127
spec 29122 28977 29128
= 29080 1
= 1058 1
= 29015 29082
refl 148
law 29133
subst 2499 148 17 29116 29134
refl 28984
law 29136
subst 29132 17 148 29135 29137
= 1 29015
subst 29139 28984 809 12329 29137
subst 29131 28984 29118 29138 29140
subst 29130 809 29118 29141 12329
mp 29119 29129 29142
mp 286 29117 29143
intro 29144
intro 29145
mp 28985 12329 12329
intro 29147
intro 29148
mp 28987 12329 29149
intro 29150
dne 29151
mp 28985 29146 29152
intro 29153
mp 194 12329 12329
intro 29155
intro 29156
mp 28987 12329 29157
intro 29158
dne 29159
mp 194 29154 29160
intro 29161
+ 27170 17
= 29163 1058
imp 29164 89
imp 28096 29165
imp 29166 89
subst 29167 522 214 12329 12329
mp 28988 29162 29168
intro 29169
mp 28979 12329 12329
intro 29171
intro 29172
mp 28981 12329 29173
intro 29174
dne 29175
mp 28979 29170 29176
intro 29177
mp 28976 12329 12329
intro 29179
intro 29180
mp 28981 12329 29181
intro 29182
dne 29183
mp 28976 29178 29184
intro 29185
= 1051 5
imp 29187 89
all 29188
imp 29189 89
+ 27717 148
= 29191 1058
imp 29192 89
imp 29190 29193
imp 29194 89
subst 29195 522 214 12329 12329
mp 28982 29186 29196
mp 28972 12329 29197
intro 29198
gen 29199
mp 28935 28968 29200
intro 29201
dne 29202
intro 29203
intro 29204
gen 29205
gen 29206
gen 29207
gen 29208
gen 29209
gen 29210
mp 705 28932 29211
intro 29212
* 658 17
+ 29214 148
s 29215
+ 29216 1
= 29217 29215
imp 29218 89
all 29219
imp 29220 89
spec 202 664 12329
+ 1448 133
+ 29223 1
= 29224 29215
imp 29225 89
all 29226
imp 29227 89
= 29217 29223
imp 29229 89
all 29230
imp 29231 89
* 973 133
+ 29233 522
s 29234
+ 29235 1
+ 25029 148
= 29236 29237
imp 29238 89
all 29239
imp 29240 89
+ 29237 1
= 29242 5
imp 29243 89
all 29244
imp 29245 89
= 29236 5
imp 29247 89
all 29248
imp 29249 89
imp 29246 29250
imp 29241 29251
* 2199 148
+ 29253 809
s 29254
+ 29255 1
= 29256 17
imp 29257 89
all 29258
imp 29259 89
= 29256 5
imp 29261 89
all 29262
imp 29263 89
imp 129 29264
imp 29260 29265
all 29266
s 664
spec 146 29268 12329
spec 29267 667 29269
spec 29252 664 29270
+ 29214 658
+ 29272 1
= 29273 29223
imp 29274 89
all 29275
imp 29276 89
= 29217 29272
imp 29278 89
all 29279
imp 29280 89
+ 29233 973
= 29236 29282
imp 29283 89
all 29284
imp 29285 89
+ 29282 1
= 29287 5
imp 29288 89
all 29289
imp 29290 89
imp 29291 29250
imp 29286 29292
+ 663 656
spec 29267 29294 29269
spec 29293 667 29295
+ 29214 656
+ 29297 1
= 29298 29272
imp 29299 89
all 29300
imp 29301 89
= 29217 29297
imp 29303 89
all 29304
imp 29305 89
+ 29233 658
= 29236 29307
imp 29308 89
all 29309
imp 29310 89
+ 29307 1
= 29312 5
imp 29313 89
all 29314
imp 29315 89
imp 29316 29250
imp 29311 29317
+ 663 370
spec 29267 29319 29269
spec 29318 29294 29320
= 29268 29319
= 29216 1
imp 29323 29250
spec 131 29268 12329
spec 29324 29319 29325
= 1 29297
addS 663 133
law 29328
refl 29319
law 29330
subst 29327 29319 29268 29329 29331
mp 29322 29326 29332
mp 29306 29321 29333
+ 29214 1
= 29335 29214
imp 29336 89
all 29337
imp 29338 89
+ 29233 1
= 29340 29233
imp 29341 89
all 29342
imp 29343 89
+ 29233 5
= 29312 29345
imp 29346 89
all 29347
imp 29348 89
imp 29190 29349
imp 29344 29350
+ 29253 1
= 29352 29253
imp 29353 89
all 29354
imp 29355 89
+ 29253 17
+ 29357 1
+ 29253 5
= 29358 29359
imp 29360 89
all 29361
imp 29362 89
imp 129 29363
imp 29356 29364
all 29365
* 1369 522
+ 29367 1
= 29368 133
imp 29369 89
all 29370
imp 29371 89
+ 29367 17
+ 29373 1
= 29374 156
imp 29375 89
all 29376
imp 29377 89
imp 129 29378
imp 29372 29379
all 29380
all 29381
spec 165 663 12329
spec 29382 663 29383
spec 29366 370 29384
spec 29351 656 29385
spec 107 663 12329
mp 29339 29386 29387
mp 662 29388 12329
mp 29302 29334 29389
mp 29281 29296 29390
+ 1448 1
= 29392 29223
imp 29393 89
all 29394
imp 29395 89
= 29273 1448
imp 29397 89
all 29398
imp 29399 89
= 29287 25029
imp 29401 89
all 29402
imp 29403 89
+ 25029 1
= 29405 5
imp 29406 89
all 29407
imp 29408 89
imp 29409 29291
imp 29404 29410
+ 29253 2199
+ 29412 1
= 29413 17
imp 29414 89
all 29415
imp 29416 89
= 29413 5
imp 29418 89
all 29419
imp 29420 89
imp 129 29421
imp 29417 29422
all 29423
spec 146 29294 12329
spec 29424 666 29425
spec 29411 667 29426
* 658 189
+ 29428 1
= 29429 1448
imp 29430 89
all 29431
imp 29432 89
= 29273 29428
imp 29434 89
all 29435
imp 29436 89
* 973 370
= 29287 29438
imp 29439 89
all 29440
imp 29441 89
+ 29438 1
= 29443 5
imp 29444 89
all 29445
imp 29446 89
imp 29447 29291
imp 29442 29448
* 656 6
spec 29424 29450 29425
spec 29449 666 29451
= 29294 29450
= 29272 1
imp 29454 29291
spec 131 29294 12329
spec 29455 29450 29456
= 1 29428
mulS 656 5
law 29459
refl 29450
law 29461
subst 29458 29450 29294 29460 29462
mp 29453 29457 29463
mp 29437 29452 29464
= 1051 658
imp 29466 89
all 29467
imp 29468 89
= 2275 973
imp 29470 89
all 29471
imp 29472 89
= 29443 974
imp 29474 89
all 29475
imp 29476 89
imp 28096 29477
imp 29473 29478
= 2200 2199
imp 29480 89
all 29481
imp 29482 89
* 2199 17
+ 29484 1
= 29485 2391
imp 29486 89
all 29487
imp 29488 89
imp 129 29489
imp 29483 29490
all 29491
= 2190 133
imp 29493 89
all 29494
imp 29495 89
* 1369 17
+ 29497 1
= 29498 169
imp 29499 89
all 29500
imp 29501 89
imp 129 29502
imp 29496 29503
all 29504
all 29505
spec 178 656 12329
spec 29506 656 29507
spec 29492 6 29508
spec 29479 1 29509
spec 107 656 12329
mp 29469 29510 29511
mp 207 29512 12329
mp 29433 29465 29513
mp 29400 29427 29514
= 667 667
spec 29394 17 12329
refl 667
law 29518
mp 29516 29517 29519
intro 29520
mp 29396 29515 29521
mp 29277 29391 29522
mp 29232 29271 29523
= 667 664
= 29223 1
imp 29526 29246
spec 131 667 12329
spec 29527 664 29528
= 1 29215
refl 664
law 29531
subst 29530 664 522 12329 29532
subst 29526 522 664 29533 12329
mp 29525 29529 29534
mp 29228 29524 29535
mp 29221 29222 29536
intro 29537
imp 225 89
spec 654 1 12329
spec 653 5 29540
mp 29539 29541 12329
mp 207 29538 29542
intro 29543
dne 29544
intro 29545
intro 29546
intro 29547
gen 29548
gen 29549
gen 29550
gen 29551
gen 29552
gen 29553
mp 677 29213 29554
intro 29555
imp 323 89
spec 231 1 12329
spec 230 5 29558
imp 142 89
= 8 133
imp 29561 89
all 29562
imp 29563 89
imp 29560 29564
spec 227 5 12329
spec 29565 1 29566
mp 221 29567 12329
mp 225 29559 29568
imp 287 142
spec 131 5 12329
spec 29570 1 29571
subst 323 1 5 12329 22962
mp 125 29572 29573
mp 129 12329 29574
intro 29575
mp 29557 29569 29576
intro 29577
gen 29578
gen 29579
mp 655 29556 29580
intro 29581
= 393 148
imp 29583 89
imp 392 29584
imp 29585 89
imp 29586 89
all 29587
imp 29588 89
imp 29589 89
all 29590
imp 29591 89
imp 362 29592
spec 405 5 12329
spec 29593 1 29594
mp 212 12329 25181
intro 29596
mp 25158 25164 29597
mp 362 29595 29598
imp 28441 89
imp 731 212
imp 697 89
all 29602
imp 29603 89
imp 737 29604
imp 29605 89
imp 29601 29606
imp 29607 89
imp 29608 89
all 29609
imp 29610 89
spec 29609 5 12329
imp 630 28643
imp 697 28547
all 29614
imp 28653 28573
all 29616
all 29617
spec 641 133 12329
spec 29618 17 29619
spec 29615 5 29620
spec 29613 1 29621
mp 397 29622 12329
mp 637 29612 29623
intro 29624
mp 29611 12329 29625
intro 29626
gen 29627
mp 399 12329 29628
intro 29629
dne 29630
mp 29600 12329 29631
intro 29632
gen 29633
mp 402 29599 29634
intro 29635
dne 29636
mp 650 12329 29637
intro 29638
= 0 0
imp 212 29640
* 5 0
+ 29642 1
= 29643 17
imp 29644 89
imp 441 29645
imp 29646 89
imp 29647 89
all 29648
imp 29649 89
imp 362 29650
imp 29651 89
imp 29641 29652
imp 29653 89
spec 648 0 12329
intro 25180
mp 29641 12329 29656
spec 25166 1 25167
mp 362 29658 12329
mp 25157 29659 25171
intro 29660
dne 29661
intro 29662
mp 29651 29657 29663
intro 29664
mp 29654 29655 29665
intro 29666
mp 650 12329 29667
intro 29668
mp 213 29639 29669
intro 29670
dne 29671
gen 29672
gen 29673
mp 652 29582 29674
intro 29675
spec 25166 17 25167
= 358 189
imp 29678 89
all 29679
imp 29680 89
imp 207 362
imp 29681 29682
spec 28953 214 28954
spec 29683 17 29684
spec 28957 1 28958
mp 112 29686 25163
mp 368 29685 29687
mp 396 12329 28125
intro 29689
dne 29690
mp 392 29688 29691
mp 413 29677 29692
refl 17
law 29694
subst 408 17 0 12329 29695
mp 28109 29693 29696
intro 29697
dne 29698
intro 29699
mp 620 12329 29700
spec 631 1 12329
mp 397 29702 12329
intro 29703
intro 29704
mp 634 29701 29705
intro 29706
intro 29707
gen 29708
gen 29709
gen 29710
gen 29711
mp 642 29676 29712
intro 29713
+ 133 69
+ 0 70
= 29715 29716
imp 29717 89
all 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
spec 520 1 12329
spec 519 5 29724
+ 148 69
= 29726 29716
imp 29727 89
all 29728
imp 29729 89
imp 29730 89
all 29731
imp 29732 89
+ 148 70
= 29715 29734
imp 29735 89
all 29736
imp 29737 89
imp 29738 89
all 29739
imp 29740 89
+ 148 169
+ 522 414
= 29742 29743
imp 29744 89
all 29745
imp 29746 89
imp 29747 89
all 29748
imp 29749 89
+ 522 169
+ 17 414
= 29751 29752
imp 29753 89
all 29754
imp 29755 89
imp 29756 89
all 29757
imp 29758 89
= 29742 29752
imp 29760 89
all 29761
imp 29762 89
imp 29763 89
all 29764
imp 29765 89
imp 29759 29766
imp 29750 29767
+ 522 556
= 29769 568
imp 29770 89
all 29771
imp 29772 89
imp 29773 89
all 29774
imp 29775 89
= 29769 559
imp 29777 89
all 29778
imp 29779 89
imp 29780 89
all 29781
imp 29782 89
imp 566 29783
imp 29776 29784
all 29785
spec 554 1 12329
spec 553 5 29787
spec 29786 17 29788
spec 29768 0 29789
+ 133 70
= 29726 29791
imp 29792 89
all 29793
imp 29794 89
imp 29795 89
all 29796
imp 29797 89
= 510 29743
imp 29799 89
all 29800
imp 29801 89
imp 29802 89
all 29803
imp 29804 89
imp 29759 29805
spec 578 1 12329
spec 577 17 29807
spec 29806 5 29808
= 70 522
imp 29810 89
all 29811
imp 29812 89
+ 522 1540
+ 17 1542
= 29814 29815
imp 29816 89
all 29817
imp 29818 89
imp 29819 89
all 29820
imp 29821 89
imp 29822 29759
imp 29813 29823
= 414 809
imp 29825 89
all 29826
imp 29827 89
+ 133 25317
+ 17 22881
= 29829 29830
imp 29831 89
all 29832
imp 29833 89
imp 29834 89
all 29835
imp 29836 89
imp 29837 566
imp 29828 29838
all 29839
spec 588 1 12329
spec 587 133 29841
spec 29840 17 29842
spec 29824 5 29843
mp 602 12329 12329
intro 29845
intro 29846
mp 604 12329 29847
intro 29848
dne 29849
mp 465 12329 12329
intro 29851
intro 29852
mp 601 29850 29853
intro 29854
dne 29855
mp 465 29844 29856
mp 533 29857 12329
mp 29798 29809 29858
mp 29741 29790 29859
spec 591 1 12329
spec 590 17 29861
mp 305 12329 12329
intro 29863
intro 29864
mp 604 12329 29865
intro 29866
dne 29867
mp 305 29862 29868
mp 29733 29860 29869
mp 29723 29725 29870
mp 322 12329 29871
mp 465 12329 29856
imp 813 305
imp 596 29874
all 29875
imp 29876 89
imp 29813 29877
imp 29878 89
imp 29879 89
imp 27306 29880
mp 29879 12329 12329
intro 29882
intro 29883
mp 29881 12329 29884
intro 29885
dne 29886
mp 29876 12329 12329
intro 29888
intro 29889
mp 29878 29887 29890
intro 29891
dne 29892
spec 29875 1 29893
+ 522 69
= 29895 29716
imp 29896 89
all 29897
imp 29898 89
imp 29899 89
all 29900
imp 29901 89
spec 519 133 29724
= 29895 29734
imp 29904 89
all 29905
imp 29906 89
imp 29907 89
all 29908
imp 29909 89
+ 809 169
= 29911 29743
imp 29912 89
all 29913
imp 29914 89
imp 29915 89
all 29916
imp 29917 89
= 29911 29752
imp 29919 89
all 29920
imp 29921 89
imp 29922 89
all 29923
imp 29924 89
imp 29759 29925
imp 29918 29926
+ 1058 556
= 29928 568
imp 29929 89
all 29930
imp 29931 89
imp 29932 89
all 29933
imp 29934 89
= 29928 559
imp 29936 89
all 29937
imp 29938 89
imp 29939 89
all 29940
imp 29941 89
imp 566 29942
imp 29935 29943
all 29944
spec 553 133 29787
spec 29945 17 29946
spec 29927 0 29947
+ 522 70
= 29726 29949
imp 29950 89
all 29951
imp 29952 89
imp 29953 89
all 29954
imp 29955 89
spec 29806 133 29808
= 70 809
imp 29958 89
all 29959
imp 29960 89
= 28325 29830
imp 29962 89
all 29963
imp 29964 89
imp 29965 89
all 29966
imp 29967 89
imp 29968 29759
imp 29961 29969
= 414 1058
imp 29971 89
all 29972
imp 29973 89
+ 133 25588
+ 17 2556
= 29975 29976
imp 29977 89
all 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 29983 566
imp 29974 29984
all 29985
spec 587 148 29841
spec 29986 17 29987
spec 29970 133 29988
mp 596 29989 12329
+ 148 1542
= 29814 29991
imp 29992 89
all 29993
imp 29994 89
imp 29995 89
all 29996
imp 29997 89
+ 809 25317
= 29999 29830
imp 30000 89
all 30001
imp 30002 89
imp 30003 89
all 30004
imp 30005 89
+ 809 22881
= 25318 30007
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
imp 30006 30014
= 25589 28346
imp 30016 89
all 30017
imp 30018 89
imp 30019 89
all 30020
imp 30021 89
imp 29983 30022
all 30023
spec 578 148 12329
spec 30024 133 30025
spec 30015 17 30026
mp 29998 30027 12329
mp 28322 29990 30028
mp 29956 29957 30029
mp 29910 29948 30030
mp 305 29862 12329
mp 29733 30031 30032
mp 29902 29903 30033
mp 465 29894 30034
mp 596 30035 12329
intro 30036
intro 30037
gen 30038
mp 607 29873 30039
intro 30040
mp 610 29872 30041
intro 30042
intro 30043
intro 30044
gen 30045
gen 30046
gen 30047
gen 30048
mp 619 29714 30049
intro 30050
+ 0 558
= 557 30052
imp 30053 89
all 30054
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
+ 17 28475
= 30060 511
imp 30061 89
all 30062
imp 30063 89
spec 30057 0 12329
+ 5 28468
= 30066 29716
spec 30062 1 12329
= 30060 1
+ 0 169
= 1 30070
= 30070 1
+ 0 27288
spec 3 27288 12329
= 30070 2
refl 29716
law 30076
subst 30075 70 27288 27292 30077
subst 30072 30073 27288 30074 30078
subst 30071 29716 27288 30079 30077
subst 23828 27288 29716 30080 27292
subst 27291 70 5 12329 27294
subst 287 70 29716 30081 30082
+ 5 0
add0 5
law 30085
= 30060 25
refl 30066
law 30088
subst 30087 28468 0 25173 30089
subst 30069 30084 5 30086 30090
subst 30069 5 29716 30083 30091
mp 30067 30068 30092
intro 30093
mp 30064 30065 30094
intro 30095
mp 30059 12329 30096
intro 30097
gen 30098
mp 332 12329 30099
intro 30100
dne 30101
intro 30102
gen 30103
gen 30104
mp 592 30051 30105
intro 30106
+ 133 1542
= 28314 30108
imp 30109 89
all 30110
imp 30111 89
imp 30112 89
all 30113
imp 30114 89
+ 148 22881
= 28325 30116
imp 30117 89
all 30118
imp 30119 89
imp 30120 89
all 30121
imp 30122 89
+ 809 25588
+ 522 2556
= 30124 30125
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
all 30130
imp 30131 89
* 1058 625
+ 522 30133
= 30134 30116
imp 30135 89
all 30136
imp 30137 89
spec 30130 69 12329
* 809 69
+ 148 30140
* 809 70
+ 133 30142
= 30141 30143
spec 30136 70 12329
= 30134 1
* 27565 5
+ 148 30147
* 1058 133
* 30149 17
+ 522 30150
= 30151 1
+ 522 27565
= 30153 1
= 28314 1
+ 133 27566
* 30149 5
+ 148 30157
= 30158 1
* 17 809
* 1 30160
+ 30161 133
* 1058 169
+ 148 30163
= 1 30164
= 30164 1
+ 133 30161
= 149 29120
spec 15 133 12329
spec 30168 30161 30169
= 30164 149
= 30163 1
* 809 27288
* 1058 27444
= 30174 1
* 1 27565
* 5 30149
= 30177 59
* 1 1058
= 22881 30179
spec 66 809 12329
spec 30180 17 30181
refl 30176
law 30183
subst 30178 27565 30160 30182 30184
* 1 809
* 30186 17
* 5 1058
* 30188 1
* 5 22881
= 30189 30190
spec 85 809 27835
spec 30191 17 30192
* 1542 17
* 25317 133
= 30195 27170
spec 30180 1 30181
refl 30194
law 30198
subst 30196 1542 30186 30197 30199
= 1 30195
* 25317 1
* 1058 59
= 30202 30203
* 25588 1
* 944 59
= 30205 30206
all 30207
spec 86 809 12329
spec 30208 1 30209
spec 30204 17 30210
subst 30201 30194 30173 30211 30199
subst 30175 30194 30187 30200 30212
subst 30175 30187 30176 30193 30213
subst 30175 30176 30161 30185 30214
= 30163 22881
refl 30142
law 30217
subst 30216 70 27288 27292 30218
subst 30172 30173 30161 30215 30219
refl 30143
law 30221
subst 30171 30142 30161 30220 30222
subst 30166 30167 30162 30170 30223
subst 30165 30143 30162 30224 30222
= 30158 149
= 30157 1
* 30160 1
* 133 1058
* 30229 5
= 30230 1
* 17 30186
* 133 30188
= 30233 1
* 27288 809
spec 27861 809 27862
* 70 809
* 169 1058
= 30238 30179
refl 30237
law 30240
subst 30239 70 27288 27292 30241
= 1 30238
spec 27736 809 27872
subst 30243 30237 30232 30244 30241
subst 30234 30237 30235 30242 30245
subst 30234 30235 30161 30236 30246
* 17 1542
* 133 25317
= 30249 414
refl 30248
law 30251
subst 30250 1542 30186 30197 30252
* 30229 1
* 133 22881
= 30254 30255
spec 27870 809 27871
spec 30256 1 30257
subst 30231 30248 30232 30253 30258
subst 30231 30232 30161 30247 30259
= 30157 64
refl 27566
law 30262
subst 30261 27565 30160 30182 30263
subst 30227 30228 30161 30260 30264
refl 30156
law 30266
subst 30226 27566 30161 30265 30267
subst 30159 30167 30162 30170 30268
subst 30159 30162 30143 30225 30269
+ 148 64
= 28314 30271
= 1 30149
refl 27565
law 30274
subst 30273 27565 522 12329 30275
refl 526
law 30277
subst 30272 522 27565 30276 30278
subst 30155 30156 30143 30270 30279
subst 30154 526 30143 30280 12329
+ 522 27288
= 30151 30282
refl 30148
law 30284
subst 30283 27565 522 12329 30285
subst 30152 524 30143 30281 30286
* 5 30160
+ 30288 148
= 1 30151
+ 148 30288
= 25087 29123
spec 15 148 12329
spec 30292 30288 30293
= 30151 25087
= 30150 1
* 30160 5
* 30229 17
= 30298 1
* 5 809
* 17 30300
* 17 1058
* 133 30302
= 30303 1
* 27169 809
= 27854 27877
spec 27737 17 27738
spec 30306 809 30307
* 69 809
* 625 1058
= 30310 30179
refl 30309
law 30312
subst 30311 69 27169 27173 30313
= 1 30310
= 786 27812
spec 27870 5 27871
spec 30316 809 30317
subst 30315 30309 30301 30318 30313
subst 30304 30309 30305 30314 30319
subst 30304 30305 30288 30308 30320
* 17 1540
* 1058 17
* 133 30323
= 30324 414
spec 30180 5 30181
refl 30322
law 30327
subst 30325 1540 30300 30326 30328
spec 30256 5 30257
subst 30299 30322 30301 30329 30330
subst 30299 30301 30288 30321 30331
= 30150 27288
refl 30147
law 30334
subst 30333 27565 30160 30182 30335
subst 30296 30297 30288 30332 30336
subst 30295 30147 30288 30337 30285
subst 30152 30291 30289 30294 30338
subst 30290 30148 30289 30339 30285
= 30134 25087
= 30133 1
* 809 27169
* 1058 833
= 30344 1
* 5 27565
* 17 30149
= 30347 70
refl 30346
law 30349
subst 30348 27565 30160 30182 30350
* 30300 17
* 30302 1
* 17 22881
= 30353 30354
spec 27737 809 27738
spec 30355 17 30356
* 1540 17
* 30323 133
= 30359 27170
refl 30358
law 30361
subst 30360 1540 30300 30326 30362
= 1 30359
* 30323 1
* 1058 70
= 30365 30366
spec 30208 5 30209
spec 30367 17 30368
subst 30364 30358 30343 30369 30362
subst 30345 30358 30352 30363 30370
subst 30345 30352 30346 30357 30371
subst 30345 30346 30288 30351 30372
= 30133 22881
refl 30140
law 30375
subst 30374 69 27169 27173 30376
subst 30342 30343 30288 30373 30377
refl 30141
law 30379
subst 30341 30140 30288 30378 30380
subst 30146 30291 30289 30294 30381
subst 30146 30289 30148 30340 30382
subst 30146 30148 30143 30287 30383
mp 30144 30145 30384
intro 30385
mp 30138 30139 30386
intro 30387
mp 30132 12329 30388
intro 30389
gen 30390
mp 529 12329 30391
intro 30392
dne 30393
mp 30123 12329 30394
intro 30395
gen 30396
mp 532 12329 30397
intro 30398
dne 30399
mp 30115 12329 30400
intro 30401
gen 30402
mp 582 12329 30403
intro 30404
dne 30405
intro 30406
intro 30407
gen 30408
gen 30409
gen 30410
gen 30411
mp 589 30107 30412
intro 30413
spec 28320 1 12329
= 559 557
spec 28308 5 12329
+ 148 27558
= 1 30418
refl 557
law 30420
subst 30419 557 559 12329 30421
mp 30416 30417 30422
intro 30423
mp 28310 30415 30424
intro 30425
mp 28322 12329 30426
intro 30427
gen 30428
mp 562 12329 30429
intro 30430
dne 30431
mp 28313 12329 30432
intro 30433
gen 30434
mp 565 12329 30435
intro 30436
dne 30437
intro 30438
gen 30439
gen 30440
gen 30441
mp 579 30414 30442
intro 30443
= 29814 30108
imp 30445 89
all 30446
imp 30447 89
imp 30448 89
all 30449
imp 30450 89
= 29999 30116
imp 30452 89
all 30453
imp 30454 89
imp 30455 89
all 30456
imp 30457 89
+ 1058 25588
= 30459 30125
imp 30460 89
all 30461
imp 30462 89
imp 30463 89
all 30464
imp 30465 89
+ 944 2433
+ 809 3229
= 30467 30468
imp 30469 89
all 30470
imp 30471 89
imp 30472 89
all 30473
imp 30474 89
* 944 154
+ 1058 30476
= 30477 30125
imp 30478 89
all 30479
imp 30480 89
spec 30473 156 12329
* 1058 156
+ 809 30483
* 1058 25
+ 148 30485
= 30484 30486
spec 30479 25 12329
= 30477 1
+ 809 30149
+ 30490 25317
* 944 148
+ 1058 30492
* 944 17
+ 30493 30494
= 30495 1
+ 522 30323
+ 30497 25317
+ 809 28811
+ 30499 30494
= 30500 1
+ 28325 30323
+ 809 30494
+ 30503 28811
= 30504 1
+ 30116 30323
+ 522 25588
+ 30507 28811
= 30508 1
+ 30302 148
+ 30179 30510
* 944 156
+ 522 30512
= 1 30513
= 30513 1
+ 30179 30302
+ 148 30516
* 5 944
* 133 944
+ 30518 30519
+ 522 30520
= 30521 1
+ 148 30302
+ 30179 30523
+ 522 30519
+ 30518 30525
+ 30518 1
= 30526 30527
spec 30292 30302 30293
refl 30524
law 30530
subst 30528 30523 30510 30529 30531
+ 522 30527
+ 30518 25087
= 30533 30534
+ 809 8
+ 5 2743
= 30536 30537
all 30538
spec 34 148 12329
spec 30539 30179 30540
spec 30535 30302 30541
subst 30522 30524 30511 30532 30542
= 30513 25087
= 30512 1
* 1058 42
+ 5 133
* 944 30547
= 30548 1
+ 22881 30323
+ 25588 28811
= 30551 1
+ 30179 30323
+ 30518 28811
= 30554 30527
* 1 944
= 2556 30556
spec 66 1058 12329
spec 30557 17 30558
refl 30553
law 30560
subst 30555 30323 30302 30559 30561
+ 1 28811
= 30551 30563
spec 30557 1 30558
refl 30550
law 30566
subst 30564 22881 30179 30565 30567
subst 30552 30553 30516 30562 30568
* 944 8
+ 25588 2556
= 30570 30571
* 1073 8
+ 2433 3229
= 30573 30574
all 30575
spec 74 1058 12329
spec 30576 1 30577
spec 30572 17 30578
subst 30549 30550 30516 30569 30579
= 30512 2556
+ 1 133
= 134 30582
spec 15 17 12329
spec 30583 1 30584
refl 30485
law 30586
subst 30581 25 42 30585 30587
subst 30545 30546 30516 30580 30588
refl 30486
law 30590
subst 30544 30485 30516 30589 30591
subst 30515 30517 30511 30543 30592
subst 30514 30486 30511 30593 30591
+ 30179 148
+ 30595 30302
+ 30518 522
+ 30597 30519
= 30598 1
+ 30597 1
= 30600 30534
* 17 1073
+ 30602 5
+ 30603 1
+ 30602 8
= 30604 30605
all 30606
spec 23 30179 12329
spec 30607 148 30608
spec 30601 30302 30609
subst 30599 30524 30511 30532 30610
+ 30595 30323
+ 30597 28811
= 30613 30600
refl 30612
law 30615
subst 30614 30323 30302 30559 30616
= 30508 30563
= 30507 1
+ 148 30179
spec 30292 30179 30293
= 30507 25087
refl 30116
law 30623
subst 30622 22881 30179 30565 30624
subst 30619 30620 30595 30621 30625
refl 30506
law 30627
subst 30618 30116 30595 30626 30628
subst 30509 30612 30596 30617 30629
subst 30509 30596 30511 30611 30630
subst 30509 30511 30486 30594 30631
= 30504 30563
refl 30502
law 30634
subst 30633 28325 30116 12329 30635
subst 30505 30506 30486 30632 30636
+ 30302 522
+ 30188 30638
= 1 30504
+ 30188 522
+ 30641 30302
* 17 944
+ 30643 809
+ 30644 30519
= 30645 1
+ 522 30302
+ 30188 30647
+ 809 30519
+ 30643 30649
+ 30643 1
= 30650 30651
+ 1 809
= 2743 30653
spec 15 522 12329
spec 30654 30302 30655
refl 30648
law 30657
subst 30652 30647 30638 30656 30658
+ 30644 1
+ 30643 2743
= 30660 30661
* 133 1073
+ 30663 5
+ 30664 1
+ 30663 8
= 30665 30666
all 30667
spec 23 30188 12329
spec 30668 522 30669
spec 30662 30302 30670
subst 30646 30648 30639 30659 30671
+ 30641 30323
+ 30644 28811
= 30674 30660
refl 30673
law 30676
subst 30675 30323 30302 30559 30677
= 30503 1
+ 522 30188
spec 30654 30188 30655
= 30503 2743
spec 30557 5 30558
refl 28325
law 30684
subst 30682 25317 30188 30683 30685
subst 30679 30680 30641 30681 30686
subst 30633 28325 30641 30687 30635
subst 30505 30673 30642 30678 30688
subst 30505 30642 30639 30672 30689
subst 30640 30502 30639 30690 30635
+ 30638 30188
+ 30519 809
+ 30693 30643
= 30694 1
+ 30302 30641
+ 30519 30651
+ 30519 1
+ 30643 30698
= 30697 30699
* 148 1073
+ 30701 8
+ 30701 1
+ 5 30703
= 30702 30704
all 30705
spec 34 30302 12329
spec 30706 30188 30707
spec 30700 522 30708
+ 30302 30680
+ 809 30643
+ 30519 30711
= 30712 30698
refl 30710
law 30714
subst 30713 30680 30641 30681 30715
+ 30693 1
+ 30519 2743
= 30717 30718
+ 30701 5
+ 30720 1
= 30721 30702
all 30722
spec 23 30302 12329
spec 30723 522 30724
spec 30719 30188 30725
subst 30695 30710 30696 30716 30726
subst 30695 30696 30639 30709 30727
+ 30638 25317
+ 30693 30494
= 30730 30717
refl 30729
law 30732
subst 30731 25317 30188 30683 30733
+ 1 30494
= 30500 30735
= 30499 1
= 30499 2743
refl 30497
law 30739
subst 30738 30323 30302 30559 30740
subst 30737 30647 30638 30656 30741
refl 30498
law 30743
subst 30736 30497 30638 30742 30744
subst 30501 30729 30692 30734 30745
subst 30501 30692 30639 30728 30746
subst 30501 30639 30502 30691 30747
subst 30501 30502 30486 30637 30748
= 30495 30735
refl 30491
law 30751
subst 30750 30490 30497 12329 30752
subst 30496 30498 30486 30749 30753
+ 30229 809
+ 30188 30755
= 1 30495
+ 30755 30188
* 148 944
+ 30759 1058
+ 30760 30643
= 30761 1
+ 30188 809
+ 30229 30763
+ 30759 30651
+ 30759 1
+ 30643 30766
= 30765 30767
* 522 1073
+ 30769 8
+ 30769 1
+ 5 30771
= 30770 30772
all 30773
spec 34 30229 12329
spec 30774 30188 30775
spec 30768 809 30776
+ 809 30188
+ 30229 30778
+ 1058 30643
+ 30759 30780
= 30781 30766
+ 1 1058
= 1220 30783
spec 15 809 12329
spec 30784 30188 30785
refl 30779
law 30787
subst 30782 30778 30763 30786 30788
+ 30760 1
+ 30759 1220
= 30790 30791
+ 30769 5
+ 30793 1
= 30794 30770
all 30795
spec 23 30229 12329
spec 30796 809 30797
spec 30792 30188 30798
subst 30762 30779 30764 30789 30799
subst 30762 30764 30756 30777 30800
+ 30755 25317
+ 30760 30494
= 30803 30790
refl 30802
law 30805
subst 30804 25317 30188 30683 30806
= 30493 1
+ 809 30229
spec 30784 30229 30785
= 30493 1220
spec 30557 133 30558
refl 30490
law 30813
subst 30811 30149 30229 30812 30814
subst 30808 30809 30755 30810 30815
subst 30750 30490 30755 30816 30752
subst 30496 30802 30758 30807 30817
subst 30496 30758 30756 30801 30818
subst 30757 30491 30756 30819 30752
+ 30188 30229
+ 809 30821
+ 30643 30759
+ 1058 30823
= 30824 1
+ 30188 30809
+ 1058 30759
+ 30643 30827
= 30828 30651
refl 30826
law 30830
subst 30829 30809 30755 30810 30831
+ 1058 30651
+ 30643 1220
= 30833 30834
+ 944 8
+ 5 2506
= 30836 30837
all 30838
spec 34 809 12329
spec 30839 30188 30840
spec 30835 30229 30841
subst 30825 30826 30756 30832 30842
= 30477 1220
= 30476 1
* 1058 30547
+ 17 148
* 944 30847
= 30848 1
+ 25317 30149
+ 30494 30492
= 30851 1
+ 30188 30149
+ 30643 30492
= 30854 30651
refl 30853
law 30856
subst 30855 30149 30229 30812 30857
+ 1 30492
= 30851 30859
refl 30850
law 30861
subst 30860 25317 30188 30683 30862
subst 30852 30853 30821 30858 30863
* 944 25
+ 30494 2556
= 30865 30866
spec 30576 5 30577
spec 30867 133 30868
subst 30849 30850 30821 30864 30869
= 30476 2556
spec 30168 5 30169
refl 30483
law 30873
subst 30871 156 30547 30872 30874
subst 30845 30846 30821 30870 30875
refl 30484
law 30877
subst 30844 30483 30821 30876 30878
subst 30489 30822 30756 30843 30879
subst 30489 30756 30491 30820 30880
subst 30489 30491 30486 30754 30881
mp 30487 30488 30882
intro 30883
mp 30481 30482 30884
intro 30885
mp 30475 12329 30886
intro 30887
gen 30888
mp 30119 12329 30889
intro 30890
dne 30891
mp 30466 12329 30892
intro 30893
gen 30894
mp 30122 12329 30895
intro 30896
dne 30897
mp 30458 12329 30898
intro 30899
gen 30900
mp 529 12329 30901
intro 30902
dne 30903
mp 30451 12329 30904
intro 30905
gen 30906
mp 532 12329 30907
intro 30908
dne 30909
intro 30910
intro 30911
gen 30912
gen 30913
gen 30914
gen 30915
mp 555 30444 30916
intro 30917
+ 133 167
= 558 30919
imp 30920 89
all 30921
imp 30922 89
= 558 167
imp 30924 89
all 30925
imp 30926 89
+ 148 5
= 525 30928
imp 30929 89
all 30930
imp 30931 89
= 525 148
imp 30933 89
all 30934
imp 30935 89
imp 30932 30936
imp 25611 30937
= 1542 18
imp 30939 89
all 30940
imp 30941 89
= 1542 17
imp 30943 89
all 30944
imp 30945 89
imp 30942 30946
imp 2792 30947
all 30948
spec 508 133 12329
spec 30949 17 30950
spec 30938 169 30951
= 169 169
spec 30925 5 12329
refl 169
law 30955
mp 30953 30954 30956
intro 30957
mp 30927 30952 30958
= 414 510
spec 30921 1 12329
= 556 1
= 1 30919
refl 510
law 30964
subst 30963 510 511 12329 30965
+ 0 556
= 1 30967
= 30967 1
+ 0 27170
spec 3 27170 12329
= 30967 2
refl 511
law 30973
subst 30972 414 27170 27841 30974
subst 30969 30970 27170 30971 30975
subst 30968 511 27170 30976 30974
subst 30962 27170 511 30977 27841
subst 30962 511 510 30966 30978
mp 30960 30961 30979
intro 30980
mp 30923 30959 30981
mp 583 12329 30982
intro 30983
gen 30984
mp 514 12329 30985
intro 30986
dne 30987
mp 491 12329 30988
intro 30989
gen 30990
mp 517 12329 30991
intro 30992
dne 30993
intro 30994
gen 30995
gen 30996
mp 521 30918 30997
intro 30998
+ 5 17
= 414 31000
imp 31001 89
all 31002
imp 31003 89
= 558 18
imp 31005 89
all 31006
imp 31007 89
imp 31008 25340
imp 27913 31009
= 525 18
imp 31011 89
all 31012
imp 31013 89
imp 31014 25611
imp 27501 31015
all 31016
spec 503 17 12329
spec 31017 1 31018
spec 31010 5 31019
mp 499 31020 12329
spec 28606 1 28607
subst 25340 8 13 31022 12329
mp 31004 31021 31023
intro 31024
intro 31025
gen 31026
gen 31027
gen 31028
mp 509 30999 31029
intro 31030
= 558 274
imp 31032 89
all 31033
+ 252 1
= 31035 148
imp 31036 89
all 31037
imp 31038 89
spec 102 148 12329
subst 2792 0 17 29696 31040
intro 31041
= 134 0
imp 31043 89
all 31044
imp 31045 89
spec 346 17 12329
+ 133 148
+ 31048 1
+ 0 148
= 31049 31050
imp 31051 89
all 31052
imp 31053 89
+ 30928 1
+ 0 5
= 31055 31056
imp 31057 89
all 31058
imp 31059 89
= 149 0
imp 31061 89
all 31062
imp 31063 89
imp 31060 31064
+ 522 5
+ 31066 1
= 31067 18
imp 31068 89
all 31069
imp 31070 89
= 25087 17
imp 31072 89
all 31073
imp 31074 89
imp 31071 31075
all 31076
spec 187 17 12329
spec 31077 0 31078
spec 31065 133 31079
= 31035 31050
imp 31081 89
all 31082
imp 31083 89
= 31049 252
imp 31085 89
all 31086
imp 31087 89
+ 148 522
+ 31089 1
= 31090 17453
imp 31091 89
all 31092
imp 31093 89
+ 17453 1
= 31095 5
imp 31096 89
all 31097
imp 31098 89
= 31090 5
imp 31100 89
all 31101
imp 31102 89
imp 31099 31103
imp 31094 31104
+ 0 133
+ 522 809
+ 31107 1
= 31108 17
imp 31109 89
all 31110
imp 31111 89
= 31108 5
imp 31113 89
all 31114
imp 31115 89
imp 129 31116
imp 31112 31117
all 31118
+ 17 133
spec 146 31120 12329
spec 31119 274 31121
spec 31105 31106 31122
= 31120 274
= 31048 1
imp 31125 31103
spec 131 31120 12329
spec 31126 274 31127
= 1 252
spec 30168 17 30169
refl 274
law 31131
subst 31129 274 31120 31130 31132
mp 31124 31128 31133
mp 31088 31123 31134
= 149 31050
imp 31136 89
all 31137
imp 31138 89
= 31095 522
imp 31140 89
all 31141
imp 31142 89
imp 25091 31099
imp 31143 31144
+ 17576 1
= 31146 17
imp 31147 89
all 31148
imp 31149 89
= 31146 5
imp 31151 89
all 31152
imp 31153 89
imp 129 31154
imp 31150 31155
all 31156
spec 146 274 12329
spec 31157 133 31158
spec 31145 31106 31159
mp 31039 31160 12329
= 133 31106
= 148 1
imp 31163 25091
spec 131 133 12329
spec 31164 31106 31165
= 1 31050
spec 3 133 12329
refl 31106
law 31169
subst 31167 31106 133 31168 31170
mp 31162 31166 31171
mp 31139 31161 31172
mp 31084 31135 31173
mp 31054 31080 31174
mp 31046 31047 31175
mp 407 31042 31176
intro 31177
= 28755 148
imp 31179 89
all 31180
imp 31181 89
= 31035 523
imp 31183 89
all 31184
imp 31185 89
= 31095 27565
imp 31187 89
all 31188
imp 31189 89
+ 27565 1
= 31191 5
imp 31192 89
all 31193
imp 31194 89
imp 31195 31099
imp 31190 31196
spec 31157 558 31158
spec 31197 133 31198
= 274 558
= 252 1
imp 31201 31099
spec 131 274 12329
spec 31202 558 31203
= 1 523
refl 558
law 31206
subst 31205 558 274 12329 31207
mp 31200 31204 31208
mp 31186 31199 31209
= 28536 148
imp 31211 89
all 31212
imp 31213 89
= 28755 27558
imp 31215 89
all 31216
imp 31217 89
* 809 133
= 31191 31219
imp 31220 89
all 31221
imp 31222 89
+ 31219 1
= 31224 5
imp 31225 89
all 31226
imp 31227 89
imp 31228 31195
imp 31223 31229
+ 30149 1
= 31231 17
imp 31232 89
all 31233
imp 31234 89
= 31231 5
imp 31236 89
all 31237
imp 31238 89
imp 129 31239
imp 31235 31240
all 31241
spec 146 558 12329
spec 31242 556 31243
spec 31230 133 31244
= 25087 522
imp 31246 89
all 31247
imp 31248 89
= 2743 809
imp 31250 89
all 31251
imp 31252 89
= 31191 1540
imp 31254 89
all 31255
imp 31256 89
imp 129 31257
imp 31253 31258
= 1220 1058
imp 31260 89
all 31261
imp 31262 89
+ 30323 1
= 31264 25317
imp 31265 89
all 31266
imp 31267 89
imp 129 31268
imp 31263 31269
all 31270
= 2506 133
imp 31272 89
all 31273
imp 31274 89
+ 30494 1
= 31276 169
imp 31277 89
all 31278
imp 31279 89
imp 129 31280
imp 31275 31281
all 31282
all 31283
spec 178 148 12329
spec 31284 148 31285
spec 31271 1 31286
spec 31259 5 31287
spec 107 148 12329
mp 31249 31288 31289
mp 225 31290 29568
mp 31218 31245 31291
= 556 133
= 27558 1
imp 31294 31228
spec 131 556 12329
spec 31295 133 31296
mp 31293 31297 12329
mp 31214 31292 31298
mp 31182 31210 31299
mp 31039 31178 31300
mp 27917 12329 31301
intro 31302
= 1542 148
imp 31304 89
all 31305
imp 31306 89
spec 31305 1 12329
= 28306 252
+ 1 1540
= 31310 29120
= 1540 148
imp 31311 31312
+ 1 30323
= 31314 13
= 30323 5
imp 31315 31316
all 31317
spec 46 525 12329
spec 31318 133 31319
spec 31313 148 31320
= 29814 1
+ 27558 525
+ 31219 1540
= 31324 1
* 522 25
* 809 156
= 31327 1
= 31327 1542
refl 31326
law 31330
subst 31329 25 5 12329 31331
subst 31328 523 252 12329 31332
= 1 31327
* 809 134
+ 31219 1542
= 31335 31336
* 1058 8
+ 25317 22881
= 31338 31339
all 31340
spec 74 522 12329
spec 31341 17 31342
spec 31337 1 31343
subst 31334 31326 31323 31344 31331
subst 31325 31326 252 31333 31345
= 29814 31310
= 1 31219
refl 27558
law 31349
subst 31348 27558 148 12329 31350
refl 28306
law 31352
subst 31347 148 27558 31351 31353
subst 31322 31323 252 31346 31354
mp 31309 31321 31355
mp 27914 31308 31356
intro 31357
mp 31307 12329 31358
intro 31359
gen 31360
mp 128 12329 31361
intro 31362
dne 31363
mp 27917 12329 31364
intro 31365
mp 221 31303 31366
intro 31367
dne 31368
mp 27917 12329 31369
intro 31370
gen 31371
mp 31034 12329 31372
intro 31373
dne 31374
mp 27913 12329 31375
intro 31376
gen 31377
mp 490 12329 31378
intro 31379
dne 31380
intro 31381
intro 31382
gen 31383
gen 31384
gen 31385
mp 504 31031 31386
intro 31387
mp 471 12329 12329
intro 31389
intro 31390
mp 473 12329 31391
intro 31392
dne 31393
mp 322 12329 12329
intro 31395
intro 31396
mp 470 31394 31397
intro 31398
dne 31399
mp 322 12329 31400
mp 473 12329 29865
intro 31402
dne 31403
mp 305 12329 31404
imp 465 305
imp 596 31406
all 31407
imp 31408 89
imp 27185 31409
imp 31410 89
imp 31411 89
imp 27306 31412
mp 31411 12329 12329
intro 31414
intro 31415
mp 31413 12329 31416
intro 31417
dne 31418
mp 31408 12329 12329
intro 31420
intro 31421
mp 31410 31419 31422
intro 31423
dne 31424
spec 31407 1 31425
mp 465 31426 12329
mp 305 31427 12329
intro 31428
intro 31429
gen 31430
mp 477 31405 31431
intro 31432
mp 480 31401 31433
intro 31434
intro 31435
gen 31436
gen 31437
gen 31438
mp 487 31388 31439
intro 31440
+ 17 51
+ 31442 1
+ 5 51
= 31443 31444
imp 31445 89
all 31446
imp 31447 89
= 31055 18
imp 31449 89
all 31450
imp 31451 89
= 149 17
imp 31453 89
all 31454
imp 31455 89
imp 31452 31456
all 31457
spec 187 5 12329
spec 31458 1 31459
spec 185 51 31460
= 190 31444
imp 31462 89
all 31463
imp 31464 89
= 31443 189
imp 31466 89
all 31467
imp 31468 89
+ 133 51
+ 31470 1
= 31471 370
imp 31472 89
all 31473
imp 31474 89
= 31471 5
imp 31476 89
all 31477
imp 31478 89
imp 28096 31479
imp 31475 31480
+ 1 51
+ 148 51
+ 31483 1
= 31484 17
imp 31485 89
all 31486
imp 31487 89
= 31484 5
imp 31489 89
all 31490
imp 31491 89
imp 129 31492
imp 31488 31493
all 31494
spec 146 31444 12329
spec 31495 6 31496
spec 31481 31482 31497
= 31444 6
= 31442 1
imp 31500 31479
spec 131 31444 12329
spec 31501 6 31502
+ 51 5
= 1 189
= 189 1
spec 28606 51 28607
= 1 31442
s 30084
+ 17 0
s 31510
= 31511 214
refl 31509
law 31513
subst 31512 30084 5 30086 31514
addS 5 0
law 31516
subst 31500 31509 6 31515 31517
refl 31444
law 31519
subst 31508 31444 6 31518 31520
subst 31506 31444 31504 31507 31521
refl 6
law 31523
subst 31505 6 31504 31522 31524
subst 31500 31504 6 31525 31507
mp 31499 31503 31526
mp 31469 31498 31527
= 7 31444
imp 31529 89
all 31530
imp 31531 89
imp 207 28096
imp 29013 31533
= 657 17
imp 31535 89
all 31536
imp 31537 89
imp 129 28948
imp 31538 31539
all 31540
spec 146 6 12329
spec 31541 214 31542
spec 31534 31482 31543
mp 194 31544 12329
= 214 31482
= 6 1
imp 31547 207
spec 131 214 12329
spec 31548 31482 31549
= 1 31444
spec 15 1 12329
spec 14 51 31552
refl 31482
law 31554
subst 31551 31482 358 31553 31555
= 31444 1
+ 1 0
s 31558
= 31509 214
add0 1
law 31561
refl 31559
law 31563
subst 31560 31558 1 31562 31564
addS 1 0
law 31566
subst 31557 31559 214 31565 31567
subst 31551 31482 214 31568 31555
subst 31547 31482 358 31553 31569
subst 31547 358 31482 31556 31570
mp 31546 31550 31571
mp 31532 31545 31572
mp 31465 31528 31573
mp 31448 31461 31574
intro 31575
gen 31576
gen 31577
mp 461 31441 31578
intro 31579
imp 426 89
all 31581
imp 31582 89
imp 28529 89
all 31584
imp 31585 89
spec 31584 1 12329
imp 630 28529
imp 697 28559
all 31589
imp 28653 28585
all 31591
all 31592
spec 430 133 12329
spec 31593 17 31594
spec 31590 5 31595
spec 31588 1 31596
mp 397 31597 12329
mp 426 31587 31598
intro 31599
mp 31586 12329 31600
intro 31601
gen 31602
mp 399 12329 31603
intro 31604
dne 31605
mp 31583 12329 31606
intro 31607
gen 31608
mp 402 29599 31609
intro 31610
dne 31611
mp 456 12329 31612
intro 31613
= 5 5
imp 212 31615
+ 59 17
= 31617 17
imp 31618 89
all 31619
imp 31620 89
imp 31621 89
imp 207 31622
imp 31623 89
imp 362 31624
imp 31625 89
imp 31616 31626
imp 31627 89
spec 454 5 12329
intro 23833
mp 31616 12329 31630
mp 31625 31631 29663
intro 31632
mp 31628 31629 31633
intro 31634
mp 456 12329 31635
intro 31636
mp 213 31614 31637
intro 31638
dne 31639
gen 31640
gen 31641
mp 458 31580 31642
intro 31643
mp 409 12329 29700
mp 392 12329 29691
spec 417 5 12329
mp 396 12329 28668
intro 31648
dne 31649
mp 394 31647 31650
intro 31651
mp 419 31646 31652
intro 31653
intro 31654
mp 423 31645 31655
intro 31656
intro 31657
gen 31658
gen 31659
gen 31660
gen 31661
mp 431 31644 31662
intro 31663
spec 363 1 12329
mp 362 31665 12329
imp 28435 89
all 31667
imp 31668 89
imp 28448 89
all 31670
imp 31671 89
subst 308 5 214 12329 23833
= 7 189
imp 31674 89
all 31675
imp 31676 89
+ 1978 5
= 31678 148
imp 31679 89
all 31680
imp 31681 89
imp 31682 89
imp 31677 31683
imp 31684 89
imp 31685 89
all 31686
spec 387 1 12329
spec 386 17 31688
+ 22589 1
= 31690 522
imp 31691 89
imp 25108 31692
imp 31693 89
imp 31694 89
all 31695
imp 31696 89
imp 31697 89
all 31698
imp 31699 89
= 7 658
imp 31701 89
all 31702
imp 31703 89
+ 663 1
= 31705 809
imp 31706 89
imp 31704 31707
imp 31708 89
imp 31709 89
all 31710
imp 31711 89
imp 31712 89
all 31713
imp 31714 89
spec 31713 1 12329
= 190 370
imp 31717 89
all 31718
imp 31719 89
imp 31720 31680
imp 31721 89
spec 31695 5 12329
mp 31720 12329 12329
mp 31679 31724 12329
intro 31725
mp 31722 31723 31726
intro 31727
mp 31697 31716 31728
intro 31729
mp 31715 12329 31730
intro 31731
gen 31732
mp 31681 12329 31733
intro 31734
dne 31735
intro 31736
mp 31682 12329 12329
intro 31738
intro 31739
mp 31684 12329 31740
intro 31741
dne 31742
mp 31682 31737 31743
intro 31744
mp 31677 12329 12329
intro 31746
intro 31747
mp 31684 12329 31748
intro 31749
dne 31750
mp 31677 31745 31751
intro 31752
mp 31685 31753 12329
mp 31700 12329 31754
intro 31755
gen 31756
mp 31687 31689 31757
intro 31758
dne 31759
subst 31672 214 5 31673 31760
mp 31669 12329 31761
intro 31762
gen 31763
mp 217 31666 31764
intro 31765
dne 31766
intro 31767
gen 31768
gen 31769
mp 406 31664 31770
intro 31771
= 376 189
imp 31773 89
all 31774
imp 31775 89
imp 31776 89
imp 374 31777
imp 31778 89
imp 31779 89
all 31780
imp 31781 89
imp 386 31782
all 31783
= 31678 0
imp 31785 89
all 31786
imp 31787 89
imp 31788 89
imp 31677 31789
imp 31790 89
imp 31791 89
all 31792
imp 31793 89
ind 386
+ 58 0
= 31796 0
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
imp 368 31801
imp 31802 89
spec 31792 0 12329
spec 368 1 12329
mp 368 12329 31805
* 214 0
+ 31807 0
= 31808 0
spec 31798 0 12329
* 6 0
+ 31811 0
= 31812 1
mul0 214
law 31814
add0 31807
law 31816
subst 31813 31807 0 31815 31817
mp 31809 31810 31818
intro 31819
mp 31800 31806 31820
intro 31821
mp 31803 31804 31822
intro 31823
mp 31794 31795 31824
+ 666 5
= 31826 370
imp 31827 89
all 31828
imp 31829 89
imp 31830 89
imp 25108 31831
imp 31832 89
imp 31833 89
all 31834
imp 31835 89
mp 380 12329 12329
intro 31837
intro 31838
mp 382 12329 31839
intro 31840
dne 31841
* 658 1
+ 31843 5
= 31844 656
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
imp 31704 31849
imp 31850 89
imp 31851 89
all 31852
imp 31853 89
= 6 370
imp 31855 89
+ 953 1
= 31857 656
imp 31858 89
all 31859
imp 31860 89
+ 666 189
= 31862 370
imp 31863 89
all 31864
imp 31865 89
imp 31866 89
imp 31861 31867
imp 31868 89
spec 31852 6 12329
= 190 656
imp 31871 89
all 31872
imp 31873 89
imp 31506 89
+ 1090 1
= 31876 5
imp 31877 89
all 31878
imp 31879 89
imp 31875 31880
imp 28096 31881
spec 231 6 12329
spec 31882 370 31883
mp 31874 31884 12329
mp 31856 31885 12329
mp 31861 12329 31886
+ 375 6
= 31888 189
spec 31864 1 12329
+ 663 189
= 31891 1
s 376
+ 663 17
s 31894
= 31895 214
refl 31893
law 31897
subst 31896 376 17 12329 31898
addS 375 5
law 31900
subst 31892 31893 189 31899 31901
mp 31889 31890 31902
intro 31903
mp 31866 31887 31904
intro 31905
mp 31869 31870 31906
intro 31907
mp 31854 12329 31908
intro 31909
+ 666 0
= 31911 370
imp 31912 89
all 31913
imp 31914 89
imp 31915 89
imp 28944 31916
imp 31917 89
spec 31852 0 12329
spec 368 133 12329
mp 28944 12329 31920
* 370 214
+ 31922 0
= 31923 189
spec 31913 214 12329
+ 29450 0
= 31926 1
+ 375 370
= 29294 1
+ 64 1
+ 64 189
= 31930 31931
subst 31505 6 370 12329 31524
refl 370
law 31934
subst 25123 370 6 31933 31935
+ 58 6
refl 31937
law 31938
subst 31932 6 370 31936 31939
subst 31929 31888 189 31902 31940
mulS 370 1
law 31942
add0 31922
law 31944
subst 31927 31922 31928 31943 31945
subst 31927 31928 189 31941 31946
mp 31924 31925 31947
intro 31948
mp 31915 31921 31949
intro 31950
mp 31918 31919 31951
intro 31952
mp 31854 12329 31953
intro 31954
mp 31856 31910 31955
intro 31956
dne 31957
mp 31854 12329 31958
intro 31959
gen 31960
mp 379 31842 31961
intro 31962
dne 31963
intro 31964
mp 374 12329 12329
intro 31966
intro 31967
mp 382 12329 31968
intro 31969
dne 31970
mp 374 31965 31971
mp 31836 12329 31972
intro 31973
gen 31974
mp 385 12329 31975
intro 31976
dne 31977
intro 31978
gen 31979
mp 31784 31825 31980
gen 31981
mp 388 31772 31982
intro 31983
gen 29687
mp 369 31984 31985
intro 31986
spec 219 1 12329
mp 213 31988 29661
intro 31989
gen 31990
mp 364 31987 31991
intro 31992
mp 102 12329 27671
spec 92 1 12329
mp 92 12329 31995
intro 12329
intro 31997
gen 31998
mp 350 31996 31999
intro 32000
mp 353 31994 32001
intro 32002
gen 32003
mp 357 31993 32004
intro 32005
spec 235 1 12329
spec 234 0 32007
mp 345 32008 12329
mp 112 32009 25163
intro 32010
gen 32011
mp 347 32006 32012
intro 32013
= 5 51
imp 32015 89
mp 326 12329 12329
intro 32017
intro 32018
mp 328 12329 32019
intro 32020
dne 32021
spec 325 5 32022
mp 333 32023 12329
= 51 5
= 51 1
imp 32026 89
imp 318 32027
spec 210 51 12329
spec 32028 5 32029
mp 301 12329 12329
intro 32031
intro 32032
mp 313 12329 32033
intro 32034
dne 32035
mp 301 32030 32036
subst 308 5 51 12329 23833
mp 32025 32037 32038
intro 32039
mp 32016 32024 32040
intro 32041
mp 334 12329 32042
mp 335 32043 27391
intro 32044
intro 32045
intro 32046
gen 32047
gen 32048
mp 342 32014 32049
intro 32050
mp 286 12329 12329
= 274 134
= 30582 13
imp 32054 286
= 29120 13
imp 32056 28760
all 32057
spec 46 17 12329
spec 32058 1 32059
spec 32055 133 32060
= 13 30928
refl 133
law 32063
subst 25291 133 5 12329 32064
subst 308 5 133 32065 23833
refl 134
law 32067
subst 32062 133 5 32066 32068
subst 31201 8 134 32069 12329
mp 32053 32061 32070
mp 287 32052 32071
intro 32072
intro 32073
+ 275 5
= 276 32075
spec 29122 275 29128
= 260 1
* 1 1
+ 32079 17
+ 259 17
= 32080 32081
= 1 18
subst 31129 274 8 12329 31132
refl 8
law 32085
subst 32083 8 274 32084 32086
refl 32075
law 32088
subst 32082 274 8 32087 32089
subst 32078 278 32075 32090 12329
mp 32076 32077 32091
mp 286 32074 32092
intro 32093
* 25 25
+ 32095 17
= 260 32096
= 252 25
imp 32097 32098
= 17455 278
= 17453 8
imp 32100 32101
all 32102
+ 809 17
* 32104 32104
+ 32105 809
= 32106 278
= 32104 8
imp 32107 32108
all 32109
all 32110
spec 284 133 12329
spec 32111 17 32112
spec 32103 5 32113
spec 32099 1 32114
mp 279 32115 12329
mp 280 32094 32116
intro 32117
gen 32118
gen 32119
gen 32120
gen 32121
mp 295 32051 32122
intro 32123
= 31035 18
imp 32125 89
all 32126
imp 32127 89
imp 32128 89
= 278 276
= 1617 260
imp 32131 89
all 32132
imp 32133 89
s 276
+ 32135 1
= 32136 5
imp 32137 89
all 32138
imp 32139 89
= 264 1
imp 32141 89
imp 32140 32142
spec 210 278 12329
spec 32143 276 32144
s 18
+ 32146 1
= 32147 252
imp 32148 89
all 32149
imp 32150 89
s 274
+ 32152 1
= 32153 31066
imp 32154 89
all 32155
imp 32156 89
* 31066 31066
+ 32158 522
= 32136 32159
imp 32160 89
all 32161
imp 32162 89
imp 32157 32163
s 4061
+ 32165 1
= 32166 18
imp 32167 89
all 32168
imp 32169 89
s 4063
+ 32171 1
= 32172 264
imp 32173 89
all 32174
imp 32175 89
imp 32170 32176
all 32177
all 32178
spec 272 5 12329
spec 32179 1 32180
spec 270 133 32181
spec 32164 17 32182
= 8 274
imp 32184 89
= 19 252
imp 32186 89
all 32187
imp 32188 89
+ 274 1
= 32190 5
imp 32191 89
all 32192
imp 32193 89
= 18 1
imp 32195 89
= 32153 5
imp 32197 89
all 32198
imp 32199 89
imp 32196 32200
imp 32194 32201
spec 231 8 12329
spec 32202 274 32203
imp 31099 89
= 8 17453
imp 32206 89
all 32207
imp 32208 89
imp 32205 32209
spec 227 274 12329
spec 32210 8 32211
mp 32129 32212 12329
mp 32189 32204 32213
subst 32083 8 274 12329 32086
mp 280 12329 32215
intro 32216
mp 32185 32214 32217
mp 32151 32183 32218
mp 32134 32145 32219
= 1 260
refl 276
law 32222
subst 32221 276 278 12329 32223
mp 32130 32220 32224
mp 89 12329 32225
intro 32226
s 17455
+ 32228 1
= 32229 5
imp 32230 89
all 32231
imp 32232 89
imp 32078 89
imp 32233 32234
spec 210 276 12329
spec 32235 278 32236
s 17453
+ 32238 1
= 32239 156
imp 32240 89
all 32241
imp 32242 89
* 156 156
+ 32244 133
= 32229 32245
imp 32246 89
all 32247
imp 32248 89
imp 32243 32249
s 17576
+ 32251 1
= 32252 18
imp 32253 89
all 32254
imp 32255 89
s 17578
+ 32257 1
= 32258 264
imp 32259 89
all 32260
imp 32261 89
imp 32256 32262
all 32263
+ 1058 133
s 32265
+ 32266 1
= 32267 18
imp 32268 89
all 32269
imp 32270 89
* 32265 32265
+ 32272 1058
s 32273
+ 32274 1
= 32275 264
imp 32276 89
all 32277
imp 32278 89
imp 32271 32279
all 32280
all 32281
spec 272 133 12329
spec 32282 17 32283
spec 32264 5 32284
spec 32250 1 32285
imp 280 89
imp 31201 89
= 32239 5
imp 32289 89
all 32290
imp 32291 89
imp 32288 32292
imp 31099 32293
spec 231 274 12329
spec 32294 8 32295
mp 32128 32296 12329
mp 32287 32297 12329
mp 258 32286 32298
mp 268 32237 32299
mp 279 32300 12329
mp 89 12329 32301
intro 32302
mp 32129 32227 32303
intro 32304
dne 32305
intro 32306
dne 32307
intro 32308
gen 32309
gen 32310
gen 32311
gen 32312
mp 285 32124 32313
intro 32314
+ 259 252
s 32316
+ 32317 1
= 32318 264
imp 32319 89
all 32320
imp 32321 89
= 262 32317
imp 32323 89
all 32324
imp 32325 89
+ 17454 17453
s 32327
= 32229 32328
imp 32329 89
all 32330
imp 32331 89
+ 32328 1
= 32333 5
imp 32334 89
all 32335
imp 32336 89
imp 32337 32233
imp 32332 32338
= 32258 17
imp 32340 89
all 32341
imp 32342 89
= 32258 5
imp 32344 89
all 32345
imp 32346 89
imp 129 32347
imp 32343 32348
all 32349
+ 275 274
s 32351
spec 146 32135 12329
spec 32350 32352 32353
spec 32339 278 32354
+ 260 1
= 32356 32316
imp 32357 89
all 32358
imp 32359 89
+ 17455 1
= 32361 5
imp 32362 89
all 32363
imp 32364 89
= 32229 6
imp 32366 89
all 32367
imp 32368 89
imp 32365 32369
spec 196 276 12329
spec 32370 32351 32371
= 149 252
imp 32373 89
all 32374
imp 32375 89
+ 259 1
= 32377 259
imp 32378 89
all 32379
imp 32380 89
+ 17454 1
= 32382 17454
imp 32383 89
all 32384
imp 32385 89
+ 17454 5
= 32361 32387
imp 32388 89
all 32389
imp 32390 89
imp 25091 32391
imp 32386 32392
+ 17577 1
= 32394 17577
imp 32395 89
all 32396
imp 32397 89
+ 17577 17
+ 32399 1
+ 17577 5
= 32400 32401
imp 32402 89
all 32403
imp 32404 89
imp 129 32405
imp 32398 32406
all 32407
+ 3496 1
= 32409 133
imp 32410 89
all 32411
imp 32412 89
+ 3496 17
+ 32414 1
= 32415 156
imp 32416 89
all 32417
imp 32418 89
imp 129 32419
imp 32413 32420
all 32421
all 32422
spec 165 275 12329
spec 32423 275 32424
spec 32408 133 32425
spec 32393 274 32426
spec 107 275 12329
mp 32381 32427 32428
= 25087 31066
imp 32430 89
all 32431
imp 32432 89
spec 118 133 12329
spec 32433 17 32434
mp 32376 32429 32435
mp 32360 32372 32436
mp 32326 32355 32437
* 253 253
+ 32439 1
= 32440 264
imp 32441 89
all 32442
imp 32443 89
= 32318 32439
imp 32445 89
all 32446
imp 32447 89
* 32238 32238
= 32333 32449
imp 32450 89
all 32451
imp 32452 89
+ 32449 1
= 32454 5
imp 32455 89
all 32456
imp 32457 89
imp 32458 32337
imp 32453 32459
+ 17577 17576
s 32461
+ 32462 1
= 32463 17
imp 32464 89
all 32465
imp 32466 89
= 32463 5
imp 32468 89
all 32469
imp 32470 89
imp 129 32471
imp 32467 32472
all 32473
* 32152 32152
spec 146 32352 12329
spec 32474 32475 32476
spec 32460 278 32477
+ 32352 274
= 32479 32475
spec 32446 274 12329
+ 32317 252
= 32482 1
* 17 17
* 133 133
+ 133 32485
+ 133 32486
+ 833 32487
+ 833 32488
+ 32484 32489
+ 17 32490
+ 17 32491
+ 51 32492
= 1 32439
= 32439 1
+ 51 31120
* 32496 32496
+ 51 31048
* 32498 32498
= 32499 1
+ 833 32486
+ 833 32501
+ 32484 32502
+ 17 32503
+ 32496 32504
* 148 148
+ 148 32506
+ 27137 32507
+ 27137 32508
+ 32485 32509
+ 133 32510
+ 32498 32511
= 32512 1
+ 31120 32504
+ 51 32514
+ 31048 32511
+ 51 32516
= 32517 358
= 32516 1
+ 133 32504
+ 17 32520
+ 148 32511
+ 133 32522
= 32523 134
= 32522 1
+ 133 32503
+ 17 32526
+ 148 32510
+ 133 32528
= 32529 134
= 32528 1
+ 133 32502
+ 32484 32532
+ 148 32509
+ 32485 32534
+ 32485 1
= 32535 32536
= 32534 1
+ 133 32501
+ 833 32539
+ 148 32508
+ 27137 32541
+ 27137 1
= 32542 32543
+ 148 32543
+ 27137 149
= 32545 32546
+ 522 8
+ 5 25087
= 32548 32549
all 32550
spec 34 133 12329
spec 32551 833 32552
spec 32547 32486 32553
refl 32540
law 32555
subst 32544 32539 32488 32554 32556
spec 32547 32501 32553
subst 32538 32540 32489 32557 32558
refl 32533
law 32560
subst 32537 32532 32489 32559 32561
+ 148 32536
+ 32485 149
= 32563 32564
spec 32551 32484 32552
spec 32565 32502 32566
subst 32531 32533 32490 32562 32567
refl 32527
law 32569
subst 32530 32526 32490 32568 32570
+ 148 134
+ 133 149
= 32572 32573
spec 32551 17 32552
spec 32574 32503 32575
subst 32525 32527 32491 32571 32576
refl 32521
law 32578
subst 32524 32520 32491 32577 32579
= 31049 32573
+ 148 8
= 31055 32582
all 32583
spec 23 17 12329
spec 32584 133 32585
spec 32581 32504 32586
subst 32519 32521 32492 32580 32587
refl 32515
law 32589
subst 32518 32514 32492 32588 32590
+ 32498 1
+ 51 31049
= 32592 32593
+ 31504 1
+ 51 8
= 32595 32596
all 32597
spec 23 51 12329
spec 32598 31120 32599
spec 32594 32504 32600
subst 32513 32515 32493 32591 32601
* 51 32496
* 31120 32496
+ 32603 32604
* 51 32498
* 31048 32498
+ 32606 32607
= 32608 1
+ 32496 32604
+ 32498 32607
= 32611 32592
= 32607 1
+ 32484 833
+ 17 32614
+ 32615 32501
+ 32485 27137
+ 133 32617
+ 32618 32508
= 32619 1
+ 32614 32501
+ 17 32621
+ 32617 32508
+ 133 32623
= 32624 134
+ 32617 1
+ 32485 32543
= 32626 32627
+ 32506 5
+ 32629 1
+ 32506 8
= 32630 32631
all 32632
spec 23 32484 12329
spec 32633 833 32634
spec 32628 32501 32635
refl 32622
law 32637
subst 32625 32621 32503 32636 32638
+ 32618 1
+ 133 32626
= 32640 32641
spec 32584 32614 32585
spec 32642 32501 32643
subst 32620 32622 32504 32639 32644
* 17 32496
* 133 32496
+ 32646 32647
* 133 32498
* 148 32498
+ 32649 32650
= 32651 1
+ 32615 32647
+ 32618 32650
= 32654 32640
= 32650 1
+ 833 32485
+ 133 32657
spec 32547 32485 32553
* 133 51
* 133 31120
+ 32660 32661
* 148 31048
+ 27237 32663
= 32664 1
+ 133 32661
+ 148 32663
= 32667 149
= 32663 1
+ 625 32485
+ 683 32506
+ 1 32506
= 32671 32672
refl 32670
law 32674
subst 32673 625 833 27827 32675
* 148 134
+ 683 558
= 32677 32678
* 522 8
+ 523 525
= 32680 32681
all 32682
spec 74 133 12329
spec 32683 17 32684
spec 32679 133 32685
subst 32669 32670 32657 32676 32686
refl 32666
law 32688
subst 32668 32661 32657 32687 32689
+ 1 32663
= 32664 32691
spec 53 133 12329
refl 32662
law 32694
subst 32692 32660 133 32693 32695
subst 32665 32666 32658 32690 32696
* 148 358
+ 27237 558
= 32698 32699
spec 32683 51 32684
spec 32700 31120 32701
subst 32656 32662 32658 32697 32702
subst 32656 32658 32501 32659 32703
refl 32653
law 32705
subst 32655 32647 32501 32704 32706
+ 1 32650
= 32651 32708
= 32649 1
* 17 31120
+ 27205 32711
* 133 31048
+ 32660 32713
= 32714 1
+ 17 32711
+ 133 32713
= 32717 134
* 133 134
+ 32485 414
= 32719 32720
* 148 8
+ 556 558
= 32722 32723
all 32724
spec 74 17 12329
spec 32725 17 32726
spec 32721 133 32727
refl 32716
law 32729
subst 32718 32711 32614 32728 32730
+ 1 32713
= 32714 32732
refl 32712
law 32734
subst 32733 27205 17 27206 32735
subst 32715 32716 32615 32731 32736
* 133 358
+ 32660 414
= 32738 32739
spec 32725 51 32726
spec 32740 31120 32741
subst 32710 32712 32615 32737 32742
refl 32648
law 32744
subst 32709 32646 32615 32743 32745
subst 32652 32653 32616 32707 32746
* 31048 1
+ 414 558
= 32748 32749
* 30928 1
+ 558 59
= 32751 32752
all 32753
spec 80 17 12329
spec 32754 133 32755
spec 32750 32496 32756
subst 32613 32648 32616 32747 32757
subst 32613 32616 32504 32645 32758
refl 32610
law 32760
subst 32612 32604 32504 32759 32761
+ 1 32607
= 32608 32763
= 32606 1
* 51 51
* 51 31120
+ 32766 32767
* 51 31048
+ 32766 32769
= 32770 1
+ 51 32767
+ 51 32769
= 32773 358
= 32769 1
+ 23740 2050
+ 2050 23900
= 32777 1
+ 17 2050
+ 133 23900
= 32780 134
spec 56 133 12329
refl 32779
law 32783
subst 32781 2050 133 32782 32784
+ 1 23900
= 32777 32786
spec 56 17 12329
refl 32776
law 32789
subst 32787 23740 17 32788 32790
subst 32778 32779 31120 32785 32791
* 51 134
+ 2050 55
= 32793 32794
* 51 8
+ 929 55
= 32796 32797
all 32798
spec 74 51 12329
spec 32799 17 32800
spec 32795 133 32801
subst 32775 32776 31120 32792 32802
refl 32772
law 32804
subst 32774 32767 31120 32803 32805
+ 1 32769
= 32770 32807
spec 56 51 12329
refl 32768
law 32810
subst 32808 32766 51 32809 32811
subst 32771 32772 32496 32806 32812
* 51 358
+ 32766 55
= 32814 32815
spec 32799 51 32800
spec 32816 31120 32817
subst 32765 32768 32496 32813 32818
refl 32605
law 32820
subst 32764 32603 32496 32819 32821
subst 32609 32610 32505 32762 32822
* 32498 1
+ 55 32748
= 32824 32825
* 31504 1
+ 55 59
= 32827 32828
all 32829
spec 80 51 12329
spec 32830 31120 32831
spec 32826 32496 32832
subst 32500 32605 32505 32823 32833
subst 32500 32505 32493 32602 32834
* 32496 32152
* 32498 253
= 32837 32824
= 253 1
+ 31120 51
+ 31048 51
= 32841 1
+ 51 133
+ 17 32843
+ 133 358
+ 51 134
= 32845 32846
+ 5 149
= 32582 32848
all 32849
spec 34 17 12329
spec 32850 51 32851
spec 32847 133 32852
+ 17 31470
+ 133 31483
= 32855 134
spec 30168 51 30169
refl 32854
law 32858
subst 32856 31470 32843 32857 32859
spec 32581 51 32586
subst 32842 32854 32844 32860 32861
subst 32842 32844 32496 32853 32862
s 31120
= 1 32841
+ 31120 0
s 32866
+ 31048 0
s 32868
= 32869 214
add0 31120
law 32871
refl 32867
law 32873
subst 32870 32866 31120 32872 32874
addS 31120 0
law 32876
subst 32842 32867 32864 32875 32877
refl 32840
law 32879
subst 32865 32840 32864 32878 32880
= 253 214
refl 32152
law 32883
subst 32882 274 31120 31130 32884
subst 32839 32864 32840 32881 32885
subst 32839 32840 32496 32863 32886
refl 32836
law 32888
subst 32838 32152 32496 32887 32889
* 1 253
= 32439 32891
refl 32475
law 32893
subst 32892 32152 32496 32887 32894
subst 32495 32836 32497 32890 32895
subst 32495 32497 32493 32835 32896
subst 32494 32475 32493 32897 32894
+ 51 32504
+ 32899 31120
+ 51 32511
+ 32901 31048
= 32902 1
+ 32504 31120
+ 51 32904
+ 32511 31048
+ 51 32906
= 32907 358
= 32906 1
+ 32503 31120
+ 17 32910
+ 32510 31048
+ 133 32912
= 32913 134
= 32912 1
+ 17 32489
+ 32484 32916
+ 32485 134
+ 133 32536
= 32918 32919
+ 32506 1
+ 5 32921
= 32631 32922
all 32923
spec 34 32484 12329
spec 32924 17 32925
spec 32920 32489 32926
+ 32502 31120
+ 32484 32928
+ 32509 31048
+ 32485 32930
= 32931 32536
= 32930 1
+ 17 32488
+ 833 32934
+ 27137 134
+ 133 32543
= 32936 32937
+ 27487 8
+ 27487 1
+ 5 32940
= 32939 32941
all 32942
spec 34 833 12329
spec 32943 17 32944
spec 32938 32488 32945
+ 32501 31120
+ 833 32947
+ 32508 31048
+ 27137 32949
= 32950 32543
= 32949 1
+ 17 32487
+ 833 32953
spec 32938 32487 32945
+ 32486 31120
+ 833 32956
+ 32507 31048
+ 27137 32958
= 32959 32543
= 32958 1
+ 17 32486
+ 133 32962
spec 32574 32486 32575
+ 32485 31120
+ 133 32965
+ 32506 31048
+ 148 32967
= 32968 149
= 32967 1
+ 32485 133
+ 17 32971
+ 32506 148
+ 133 32973
= 32974 134
= 32921 32672
spec 15 32485 12329
spec 32976 133 32977
refl 32972
law 32979
subst 32975 32971 32486 32978 32980
+ 32506 134
+ 133 32921
= 32982 32983
* 522 522
+ 32985 8
+ 32985 1
+ 5 32987
= 32986 32988
all 32989
spec 34 32485 12329
spec 32990 17 32991
spec 32984 133 32992
subst 32970 32972 32962 32981 32993
refl 32966
law 32995
subst 32969 32965 32962 32994 32996
+ 32507 1
+ 148 32921
= 32998 32999
= 31067 32548
all 33001
spec 23 133 12329
spec 33002 32485 33003
spec 33000 31120 33004
subst 32961 32966 32963 32997 33005
subst 32961 32963 32953 32964 33006
refl 32957
law 33008
subst 32960 32956 32953 33007 33009
+ 32508 1
+ 27137 32998
= 33011 33012
+ 27487 5
+ 33014 1
= 33015 32939
all 33016
spec 23 833 12329
spec 33017 32486 33018
spec 33013 31120 33019
subst 32952 32957 32954 33010 33020
subst 32952 32954 32934 32955 33021
refl 32948
law 33023
subst 32951 32947 32934 33022 33024
+ 32509 1
+ 27137 33011
= 33026 33027
spec 33017 32501 33018
spec 33028 31120 33029
subst 32933 32948 32935 33025 33030
subst 32933 32935 32916 32946 33031
refl 32929
law 33033
subst 32932 32928 32916 33032 33034
+ 32510 1
+ 32485 33026
= 33036 33037
spec 32633 32502 32634
spec 33038 31120 33039
subst 32915 32929 32917 33035 33040
subst 32915 32917 32491 32927 33041
refl 32911
law 33043
subst 32914 32910 32491 33042 33044
+ 32511 1
+ 133 33036
= 33046 33047
spec 32584 32503 32585
spec 33048 31120 33049
subst 32909 32911 32492 33045 33050
refl 32905
law 33052
subst 32908 32904 32492 33051 33053
+ 32901 1
+ 51 33046
= 33055 33056
spec 32598 32504 32599
spec 33057 31120 33058
subst 32903 32905 32493 33054 33059
+ 32899 274
+ 32901 252
= 33062 33055
refl 33061
law 33064
subst 33063 274 31120 31130 33065
+ 1 252
= 32482 33067
= 32317 1
+ 32504 51
+ 32511 51
= 33071 1
+ 51 32503
+ 17 33073
spec 32847 32503 32852
+ 32503 51
+ 17 33076
+ 32510 51
+ 133 33078
= 33079 134
= 33078 1
+ 51 32502
+ 32484 33082
+ 32485 358
+ 51 32536
= 33084 33085
spec 32924 51 32925
spec 33086 32502 33087
+ 32502 51
+ 32484 33089
+ 32509 51
+ 32485 33091
= 33092 32536
= 33091 1
+ 51 32501
+ 833 33095
+ 27137 358
+ 51 32543
= 33097 33098
spec 32943 51 32944
spec 33099 32501 33100
+ 32501 51
+ 833 33102
+ 32508 51
+ 27137 33104
= 33105 32543
= 33104 1
+ 51 32486
+ 833 33108
spec 33099 32486 33100
+ 32486 51
+ 833 33111
+ 32507 51
+ 27137 33113
= 33114 32543
= 33113 1
+ 51 32485
+ 133 33117
+ 148 358
+ 51 149
= 33119 33120
spec 32551 51 32552
spec 33121 32485 33122
+ 32485 51
+ 133 33124
+ 32506 51
+ 148 33126
= 33127 149
spec 32976 51 32977
refl 33125
law 33130
subst 33128 33124 33117 33129 33131
spec 33000 51 33004
subst 33116 33125 33118 33132 33133
subst 33116 33118 33108 33123 33134
refl 33112
law 33136
subst 33115 33111 33108 33135 33137
spec 33013 51 33019
subst 33107 33112 33109 33138 33139
subst 33107 33109 33095 33110 33140
refl 33103
law 33142
subst 33106 33102 33095 33141 33143
spec 33028 51 33029
subst 33094 33103 33096 33144 33145
subst 33094 33096 33082 33101 33146
refl 33090
law 33148
subst 33093 33089 33082 33147 33149
spec 33038 51 33039
subst 33081 33090 33083 33150 33151
subst 33081 33083 33073 33088 33152
refl 33077
law 33154
subst 33080 33076 33073 33153 33155
spec 33048 51 33049
subst 33072 33077 33074 33156 33157
subst 33072 33074 32899 33075 33158
s 32504
= 1 33071
+ 32504 0
s 33162
+ 32511 0
s 33164
= 33165 214
add0 32504
law 33167
refl 33163
law 33169
subst 33166 33162 32504 33168 33170
addS 32504 0
law 33172
subst 33072 33163 33160 33171 33173
refl 33070
law 33175
subst 33161 33070 33160 33174 33176
= 32317 214
= 32316 1
+ 833 32657
+ 32484 33180
+ 33181 31120
+ 27137 32506
+ 27137 33183
+ 32485 33184
+ 33185 31048
= 33186 1
+ 17 32502
+ 32484 33188
spec 32920 32502 32926
+ 33180 31120
+ 32484 33191
+ 33184 31048
+ 32485 33193
= 33194 32536
= 33193 1
+ 17 32501
+ 833 33197
spec 32938 32501 32945
+ 32657 31120
+ 833 33200
+ 33183 31048
+ 27137 33202
= 33203 32543
= 33202 1
+ 833 32962
spec 32938 32486 32945
+ 833 32965
+ 27137 32967
= 33209 32543
refl 33208
law 33211
subst 33210 32965 32962 32994 33212
+ 33183 1
+ 27137 32921
= 33214 33215
spec 33017 32485 33018
spec 33216 31120 33217
subst 33205 33208 33206 33213 33218
subst 33205 33206 33197 33207 33219
refl 33201
law 33221
subst 33204 33200 33197 33220 33222
+ 33184 1
+ 27137 33214
= 33224 33225
spec 33017 32657 33018
spec 33226 31120 33227
subst 33196 33201 33198 33223 33228
subst 33196 33198 33188 33199 33229
refl 33192
law 33231
subst 33195 33191 33188 33230 33232
+ 33185 1
+ 32485 33224
= 33234 33235
spec 32633 33180 32634
spec 33236 31120 33237
subst 33187 33192 33189 33233 33238
subst 33187 33189 32504 33190 33239
+ 33181 274
+ 33185 252
= 33242 33234
refl 33241
law 33244
subst 33243 274 31120 31130 33245
= 32316 33067
= 259 1
* 31120 31120
* 31048 31048
= 33250 1
+ 32614 32657
spec 32628 32657 32635
+ 32711 32661
+ 32713 32663
= 33255 1
+ 32614 32661
+ 32617 32663
= 33258 32626
refl 33257
law 33260
subst 33259 32661 32657 32687 33261
= 33255 32691
refl 33254
law 33264
subst 33263 32711 32614 32728 33265
subst 33256 33257 33252 33262 33266
spec 32750 31120 32756
subst 33251 33254 33252 33267 33268
subst 33251 33252 33181 33253 33269
* 31120 274
* 31048 252
= 33272 32748
refl 33271
law 33274
subst 33273 274 31120 31130 33275
* 1 252
= 259 33277
refl 275
law 33279
subst 33278 274 31120 31130 33280
subst 33248 33271 33249 33276 33281
subst 33248 33249 33181 33270 33282
refl 32351
law 33284
subst 33247 275 33181 33283 33285
subst 33179 33241 33182 33246 33286
subst 33179 33182 32504 33240 33287
refl 32352
law 33289
subst 33178 32351 32504 33288 33290
subst 33069 33160 33070 33177 33291
subst 33069 33070 32899 33159 33292
refl 32479
law 33294
subst 33068 32352 32899 33293 33295
subst 32483 33061 32900 33066 33296
subst 32483 32900 32493 33060 33297
subst 32483 32493 32475 32898 33298
mp 32480 32481 33299
intro 33300
mp 32448 32478 33301
+ 263 1
= 33303 264
imp 33304 89
all 33305
imp 33306 89
= 32440 263
imp 33308 89
all 33309
imp 33310 89
= 32454 275
imp 33312 89
all 33313
imp 33314 89
+ 275 1
= 33316 5
imp 33317 89
all 33318
imp 33319 89
imp 33320 32458
imp 33315 33321
* 32251 32251
+ 33323 1
= 33324 17
imp 33325 89
all 33326
imp 33327 89
= 33324 5
imp 33329 89
all 33330
imp 33331 89
imp 129 33332
imp 33328 33333
all 33334
spec 146 32475 12329
spec 33335 277 33336
spec 33322 278 33337
= 32239 274
imp 33339 89
all 33340
imp 33341 89
* 274 5
= 32454 33343
imp 33344 89
all 33345
imp 33346 89
imp 32292 33347
imp 33342 33348
= 32252 252
imp 33350 89
all 33351
imp 33352 89
* 32251 17
+ 33354 1
* 252 5
= 33355 33356
imp 33357 89
all 33358
imp 33359 89
imp 129 33360
imp 33353 33361
all 33362
s 3495
+ 33364 1
= 33365 133
imp 33366 89
all 33367
imp 33368 89
* 33364 17
+ 33370 1
= 33371 169
imp 33372 89
all 33373
imp 33374 89
imp 129 33375
imp 33369 33376
all 33377
all 33378
spec 178 32152 12329
spec 33379 8 33380
spec 33363 32152 33381
spec 33349 8 33382
mp 258 33383 12329
mp 258 33384 12329
mp 33311 33338 33385
= 33316 32075
imp 33387 89
all 33388
imp 33389 89
spec 118 277 12329
spec 33390 5 33391
mp 33307 33386 33392
mp 32444 33302 33393
mp 32322 32438 33394
intro 33395
gen 33396
gen 33397
gen 33398
gen 33399
mp 273 32315 33400
intro 33401
imp 138 89
= 242 241
= 134 148
imp 33405 89
all 33406
imp 33407 89
= 241 27698
imp 33409 28145
imp 33408 33410
= 27698 242
imp 33412 286
imp 31456 33413
all 33414
spec 247 5 12329
spec 33415 17 33416
spec 33411 1 33417
imp 28086 89
imp 33419 1983
spec 227 17 12329
spec 33420 5 33421
mp 33403 33422 12329
mp 771 33418 33423
* 133 6
= 1 33425
refl 241
law 33427
subst 33426 241 242 12329 33428
mp 33404 33424 33429
subst 308 5 17 33430 23833
mp 37 12329 33431
intro 33432
= 27698 241
= 133 17
imp 33434 33435
imp 153 33436
* 148 214
= 33438 242
imp 33439 28760
imp 31075 33440
all 33441
spec 247 17 12329
spec 33442 5 33443
spec 33437 1 33444
mp 138 33445 12329
mp 243 33446 12329
mp 37 12329 33447
intro 33448
mp 33403 33433 33449
intro 33450
dne 33451
intro 33452
gen 33453
gen 33454
gen 33455
mp 251 33402 33456
intro 33457
* 1 6
= 33459 0
= 148 149
+ 148 0
= 1 33462
refl 28479
law 33464
subst 33463 28479 133 28481 33465
subst 33461 0 1 25171 33466
subst 31163 134 17 12329 33467
intro 33468
= 31930 0
+ 27169 1
= 33471 0
imp 33472 212
spec 239 64 12329
spec 33473 1 33474
+ 27169 5
= 33476 1
* 5 189
= 1 33478
mulS 1 5
law 33480
refl 33459
law 33482
subst 33479 33459 31930 33481 33483
subst 33477 33459 0 12329 33484
mp 33470 33475 33485
mp 212 33469 33486
intro 33487
+ 33425 33459
+ 33425 0
= 33489 33490
+ 1 33478
= 33492 31558
= 33478 0
imp 33493 33494
* 17 370
+ 1 33496
= 33497 13
= 33496 5
imp 33498 33499
all 33500
spec 46 33459 12329
spec 33501 0 33502
spec 33495 33425 33503
* 148 189
+ 33505 33478
= 33506 1
* 134 6
* 30928 189
= 33509 1
* 17 6
* 133 189
= 33512 1
+ 33505 0
= 1 33514
add0 33425
law 33516
refl 33490
law 33518
subst 33515 33490 33425 33517 33519
= 1 33505
refl 33425
law 33522
subst 33521 33425 33511 12329 33523
subst 33513 33425 33490 33520 33524
* 1 189
= 33509 33526
refl 33508
law 33528
subst 33527 134 17 12329 33529
subst 33510 33511 33490 33525 33530
+ 27444 133
+ 64 33532
+ 1 33533
= 1 33509
* 30582 31504
+ 5 148
+ 51 17
* 33537 33538
= 33539 1
+ 1 64
+ 33541 33532
+ 5 27169
+ 33543 1
+ 5 33471
= 33544 33545
spec 23 1 12329
spec 22 64 33547
spec 33546 33532 33548
* 1 31504
* 133 31504
+ 33550 33551
* 5 33538
* 148 33538
+ 33553 33554
= 33555 1
+ 33541 33551
+ 33543 33554
= 33558 33544
= 33554 1
+ 133 27444
spec 30168 27444 30169
+ 32660 169
+ 27237 167
= 33564 1
+ 133 169
+ 148 167
= 33567 149
refl 33566
law 33569
subst 33568 169 27444 27746 33570
+ 1 167
= 33564 33572
refl 33563
law 33574
subst 33573 32660 133 32693 33575
subst 33565 33566 33561 33571 33576
spec 32700 5 32701
subst 33560 33563 33561 33577 33578
subst 33560 33561 33532 33562 33579
refl 33557
law 33581
subst 33559 33551 33532 33580 33582
+ 1 33554
= 33555 33584
= 33553 1
+ 52 64
* 5 51
+ 33588 27169
+ 1 27169
= 33589 33590
spec 53 1 12329
refl 33587
law 33593
subst 33591 52 1 33592 33594
* 5 358
+ 33588 59
= 33596 33597
spec 74 1 12329
spec 73 51 33599
spec 33598 5 33600
subst 33586 33587 33541 33595 33601
refl 33552
law 33603
subst 33585 33550 33541 33602 33604
subst 33556 33557 33542 33583 33605
* 33537 1
+ 59 558
= 33607 33608
spec 80 1 12329
spec 79 133 33610
spec 33609 31504 33611
subst 33540 33552 33542 33606 33612
subst 33540 33542 33534 33549 33613
* 30582 6
* 33537 189
= 33616 33607
refl 33615
law 33618
subst 33617 6 31504 31522 33619
spec 30168 1 30169
subst 33527 134 30582 33621 33529
subst 33510 33615 33536 33620 33622
subst 33510 33536 33534 33614 33623
subst 33535 33508 33534 33624 33529
+ 33532 33541
+ 828 148
+ 33627 33543
= 33628 1
+ 64 133
+ 1 33630
+ 27444 33631
+ 27169 148
+ 5 33633
+ 828 33634
= 33635 1
+ 27444 33630
+ 1 33637
+ 828 33633
+ 5 33639
= 33640 8
+ 828 33471
+ 828 1
+ 27169 33643
= 33642 33644
+ 27402 8
+ 27402 1
+ 5 33647
= 33646 33648
all 33649
spec 34 27444 12329
spec 33650 64 33651
spec 33645 133 33652
refl 33638
law 33654
subst 33641 33637 33533 33653 33655
+ 828 8
+ 5 33643
= 33657 33658
spec 33650 1 33651
spec 33659 33630 33660
subst 33636 33638 33534 33656 33661
+ 133 33541
+ 27444 33663
+ 148 33543
+ 828 33665
= 33666 33643
= 33665 1
+ 133 64
+ 1 33669
+ 148 27169
+ 5 33671
= 33672 8
spec 30168 64 30169
refl 33670
law 33675
subst 33673 33669 33630 33674 33676
spec 32551 1 32552
spec 32849 64 33678
subst 33668 33670 33631 33677 33679
refl 33664
law 33681
subst 33667 33663 33631 33680 33682
+ 33627 1
+ 828 149
= 33684 33685
+ 27402 5
+ 33687 1
= 33688 33646
all 33689
spec 23 27444 12329
spec 33690 133 33691
spec 33686 33541 33692
subst 33629 33664 33632 33683 33693
subst 33629 33632 33534 33662 33694
+ 33532 33459
+ 33627 33478
= 33697 33684
= 33478 1
= 33478 59
subst 33700 6 31504 31522 33483
subst 33699 33550 33541 33602 33701
refl 33696
law 33703
subst 33698 33459 33541 33702 33704
= 33506 33492
= 33505 1
= 33505 558
subst 33708 6 31504 31522 33523
subst 33707 33551 33532 33580 33709
refl 33489
law 33711
subst 33706 33425 33532 33710 33712
subst 33507 33696 33626 33705 33713
subst 33507 33626 33534 33695 33714
subst 33507 33534 33508 33625 33715
subst 33507 33508 33490 33531 33716
mp 33491 33504 33717
mp 33460 33488 33718
mp 33435 12329 33719
intro 33720
gen 33721
mp 137 12329 33722
intro 33723
dne 33724
intro 33725
intro 33726
gen 33727
gen 33728
gen 33729
mp 248 33458 33730
intro 33731
+ 5 214
= 33733 0
= 214 0
imp 33734 33735
imp 238 33736
all 33737
= 31558 0
imp 33739 29640
ind 238
mp 33740 33741 29656
= 9 0
nz 8
law 33744
= 32146 1
+ 17 6
= 1 33747
addS 5 1
law 33749
refl 33733
law 33751
subst 33748 33733 9 33750 33752
subst 33746 33733 0 12329 33753
mp 33743 33745 33754
intro 33755
dne 33756
intro 33757
intro 33758
gen 33759
mp 33738 33742 33760
gen 33761
mp 240 33732 33762
intro 33763
= 190 17
imp 33765 89
all 33766
imp 33767 89
spec 202 5 12329
spec 31541 1 31542
spec 28098 5 33770
imp 288 28096
imp 142 33772
spec 231 5 12329
spec 33773 1 33774
mp 129 33775 12329
mp 208 33776 12329
mp 207 33771 33777
mp 225 33778 12329
mp 33768 33769 33779
intro 33780
dne 33781
intro 33782
intro 33783
gen 33784
gen 33785
mp 236 33764 33786
intro 33787
mp 213 31988 12329
= 657 133
imp 33790 89
all 33791
imp 33792 89
spec 33791 1 12329
+ 656 5
= 33795 1
= 1 154
refl 156
law 33798
subst 33797 156 17 12329 33799
subst 408 17 156 33800 29695
= 33795 149
+ 51 30582
+ 133 214
+ 148 6
= 1 33805
= 33805 1
+ 148 31504
= 33808 1
+ 51 30928
= 33810 358
refl 32846
law 33812
subst 33811 134 30582 33621 33813
spec 33121 1 33122
subst 33809 32846 33803 33814 33815
= 33805 149
refl 33804
law 33818
subst 33817 214 358 31570 33819
subst 33807 32845 33803 33816 33820
subst 33806 33804 33803 33821 33819
+ 32843 1
+ 51 148
+ 33824 5
= 33825 1
+ 33824 1
= 33827 33120
spec 32598 133 32599
spec 33828 1 33829
subst 33826 32846 33803 33814 33830
= 33795 13
= 656 1
= 1 31483
= 31483 1
s 28479
s 33462
= 33837 214
refl 33836
law 33839
subst 33838 28479 133 28481 33840
addS 133 0
law 33842
subst 33835 33836 370 33841 33843
refl 31470
law 33845
subst 33834 31470 370 33844 33846
subst 33833 31470 32843 32857 33847
refl 678
law 33849
subst 33832 370 32843 33848 33850
subst 33796 33823 33803 33831 33851
subst 33796 33803 33804 33822 33852
subst 33802 214 5 31673 33853
subst 33796 156 17 33801 33854
mp 28089 33794 33855
intro 33856
mp 33793 12329 33857
intro 33858
gen 33859
mp 217 33789 33860
intro 33861
dne 33862
mp 28092 12329 33863
intro 33864
= 133 134
= 1 28479
add0 17
law 33868
refl 31510
law 33870
subst 33867 31510 17 33869 33871
subst 33866 0 1 25171 33872
subst 28734 25 5 12329 33873
mp 37 12329 33874
intro 33875
dne 33876
mp 28092 12329 33877
intro 33878
mp 213 33865 33879
intro 33880
dne 33881
mp 28092 12329 33882
intro 33883
gen 33884
mp 128 12329 33885
intro 33886
dne 33887
intro 33888
intro 33889
gen 33890
gen 33891
mp 232 33788 33892
intro 33893
imp 207 89
= 8 189
imp 33896 89
all 33897
imp 33898 89
imp 33895 33899
all 33900
imp 227 33901
all 33902
imp 112 89
imp 33904 345
all 33905
ind 227
mp 112 12329 25163
intro 33908
dne 33909
intro 33910
gen 33911
mp 33906 33907 33912
spec 195 17 25111
spec 33420 1 12329
imp 28086 28976
spec 196 17 12329
spec 33916 1 33917
mp 142 33918 12329
subst 28948 214 5 31673 33919
mp 28092 12329 33920
intro 33921
mp 29560 33915 33922
mp 29564 33914 33923
subst 1958 214 5 31673 33924
mp 28000 12329 33925
intro 33926
gen 33927
mp 217 33789 33928
intro 33929
dne 33930
mp 33899 12329 33931
intro 33932
= 8 370
imp 33934 89
all 33935
imp 33936 89
spec 112 6 12329
subst 33937 0 1 25171 33938
mp 33899 12329 33939
intro 33940
mp 213 33933 33941
intro 33942
dne 33943
intro 33944
gen 33945
intro 33946
gen 33947
mp 33903 33913 33948
mp 228 33894 33949
intro 33950
imp 33735 89
= 6 214
imp 33953 89
all 33954
imp 33955 89
imp 33952 33956
imp 219 33957
all 33958
imp 29640 89
= 0 214
imp 33961 89
all 33962
imp 33963 89
imp 33960 33964
ind 219
mp 29640 12329 25180
intro 33967
dne 33968
intro 33969
mp 33965 33966 33970
= 214 214
spec 33954 1 12329
refl 214
law 33974
mp 33972 33973 33975
intro 33976
intro 33977
intro 33978
gen 33979
mp 33959 33971 33980
mp 220 33951 33981
intro 33982
mp 207 33771 12329
spec 130 5 23756
subst 308 5 1 12329 23833
mp 323 33985 33986
mp 225 33984 33987
mp 33768 33769 33988
intro 33989
intro 33990
gen 33991
gen 33992
mp 211 33983 33993
intro 33994
nz 1
law 33996
= 33733 30084
+ 1 6
= 33999 31558
= 6 0
imp 34000 34001
+ 1 189
= 34003 13
= 189 5
imp 34004 34005
all 34006
spec 46 214 12329
spec 34007 0 34008
spec 34002 5 34009
= 33747 1
+ 189 5
= 34012 1
= 1 31510
refl 30084
law 34015
subst 34014 30084 5 30086 34016
subst 34013 5 30084 34017 12329
+ 51 13
= 1 34012
+ 33538 5
= 34021 1
+ 51 18
= 34023 358
refl 32596
law 34025
subst 34024 8 13 31022 34026
+ 33538 1
+ 51 25
= 34028 34029
spec 32598 5 32599
spec 34030 1 34031
subst 34022 32596 34019 34027 34032
= 34012 13
refl 7
law 34035
subst 34034 6 31504 31522 34036
subst 34013 32595 34019 34033 34037
subst 34020 7 34019 34038 34036
+ 5 358
+ 17 31504
= 34041 1
+ 17 358
= 34043 34029
+ 133 8
+ 5 134
= 34045 34046
all 34047
spec 34 5 12329
spec 34048 51 34049
spec 34044 1 34050
subst 34042 32596 34019 34027 34051
= 33747 25
subst 34053 214 358 31570 33752
subst 34011 34040 34019 34052 34054
subst 34011 34019 7 34039 34055
subst 34011 7 30084 34018 34056
mp 33998 34010 34057
mp 33735 33997 34058
mp 89 12329 34059
intro 34060
gen 34061
mp 200 12329 34062
intro 34063
dne 34064
intro 34065
gen 34066
mp 203 33995 34067
intro 34068
spec 29011 1 12329
+ 370 5
= 34071 214
= 1 156
refl 25
law 34074
subst 34073 25 5 12329 34075
subst 308 5 25 34076 23833
= 34071 1
+ 51 42
s 25
s 156
= 1 34081
= 34081 1
+ 42 51
+ 30547 51
= 34085 1
+ 1 33538
= 34040 32596
spec 34 1 12329
spec 33 51 34089
spec 34088 17 34090
+ 1 31442
+ 5 31470
= 34093 8
spec 30583 51 30584
refl 34092
law 34096
subst 34094 31442 33538 34095 34097
+ 30547 1
= 34099 34046
spec 22 17 33547
spec 34100 51 34101
subst 34086 34092 34087 34098 34102
subst 34086 34087 34079 34091 34103
s 42
= 1 34085
+ 42 0
s 34107
+ 30547 0
s 34109
= 34110 214
add0 42
law 34112
refl 34108
law 34114
subst 34111 34107 42 34113 34115
addS 42 0
law 34117
subst 34086 34108 34105 34116 34118
refl 34084
law 34120
subst 34106 34084 34105 34119 34121
= 34081 214
refl 34080
law 34124
subst 34123 25 42 30585 34125
subst 34083 34105 34084 34122 34126
subst 34083 34084 34079 34104 34127
subst 34082 34080 34079 34128 34125
+ 32843 5
= 34130 1
+ 51 156
= 34132 358
refl 34029
law 34134
subst 34133 25 42 30585 34135
= 33823 32846
spec 32598 17 32599
spec 34137 1 34138
subst 34131 34029 34079 34136 34139
= 34071 13
= 370 1
= 1 31470
= 31470 1
= 33836 214
refl 31511
law 34146
subst 34145 31510 17 33869 34147
addS 17 0
law 34149
subst 34144 31511 189 34148 34150
refl 31442
law 34152
subst 34143 31442 189 34151 34153
subst 34142 31442 33538 34095 34154
refl 190
law 34156
subst 34141 189 33538 34155 34157
subst 34078 34028 34079 34140 34158
subst 34078 34079 34080 34129 34159
subst 34072 25 5 34077 34160
mp 191 34070 34161
intro 34162
mp 29013 12329 34163
intro 34164
gen 34165
mp 128 12329 34166
intro 34167
dne 34168
intro 34169
gen 34170
gen 34171
mp 197 34069 34172
intro 34173
spec 151 1 12329
+ 134 5
= 34176 18
= 31055 134
= 30928 133
imp 34178 34179
+ 522 17
+ 34181 1
= 34182 8
= 34181 5
imp 34183 34184
all 34185
spec 40 134 12329
spec 34186 17 34187
spec 34180 5 34188
+ 30928 17
= 34190 1
+ 1 30547
+ 154 5
= 1 34193
= 34193 1
+ 30847 5
= 34196 1
+ 5 30582
spec 34048 1 34049
spec 32 133 34199
+ 17 30928
= 34201 25
refl 34046
law 34203
subst 34202 134 30582 33621 34204
+ 30847 1
+ 17 149
= 34206 34207
= 180 34045
all 34209
spec 23 5 12329
spec 34210 133 34211
spec 34208 1 34212
subst 34197 34046 34198 34205 34213
subst 34197 34198 34192 34200 34214
= 34193 13
refl 180
law 34217
subst 34216 156 30547 30872 34218
subst 34195 34099 34192 34215 34219
subst 34194 180 34192 34220 34218
+ 30582 5
+ 33537 17
= 34223 1
+ 1 156
+ 5 154
= 34226 8
refl 34225
law 34228
subst 34227 156 30547 30872 34229
+ 33537 1
= 34231 32848
spec 22 133 33547
spec 34232 5 34233
subst 34224 34225 34192 34230 34234
= 34190 42
refl 34176
law 34237
subst 34236 134 30582 33621 34238
subst 34191 34222 34192 34235 34239
subst 34191 34192 180 34221 34240
subst 34191 180 18 12329 34241
mp 34177 34189 34242
mp 135 34175 34243
intro 34244
mp 153 12329 34245
intro 34246
gen 34247
mp 183 12329 34248
intro 34249
dne 34250
intro 34251
gen 34252
gen 34253
gen 34254
mp 188 34174 34255
intro 34256
+ 23149 1
= 34258 167
imp 34259 89
all 34260
imp 34261 89
+ 23152 1
= 34263 23149
imp 34264 89
all 34265
imp 34266 89
+ 27444 558
+ 23149 34268
= 34269 167
spec 34265 34268 12329
+ 828 64
+ 23152 34272
= 34273 27170
= 1 32104
refl 31066
law 34276
subst 34275 31066 148 12329 34277
subst 2499 148 31066 34278 29134
* 32104 5
+ 828 34280
+ 23152 34281
* 32104 1
= 34282 34283
= 1 30928
subst 34285 134 17 12329 32068
subst 408 17 134 34286 29695
= 34282 1
+ 27444 27402
+ 27717 34289
+ 64 34290
* 31066 134
* 32104 30928
= 1 34293
= 34293 1
+ 5 522
* 34296 30582
+ 17 809
* 34298 33537
= 34299 1
+ 64 27444
+ 27717 27402
+ 34301 34302
+ 27169 828
+ 30300 27412
+ 34304 34305
= 34306 1
+ 27444 34302
+ 64 34308
+ 828 34305
+ 27169 34310
= 34311 33471
+ 30300 1
+ 828 34313
+ 30300 33643
= 34314 34315
spec 33650 27717 33651
spec 34316 27402 34317
refl 34309
law 34319
subst 34312 34308 34290 34318 34320
+ 34304 1
= 34322 33644
+ 833 5
+ 34324 1
+ 833 8
= 34325 34326
all 34327
spec 23 64 12329
spec 34328 27444 34329
spec 34323 34302 34330
subst 34307 34309 34291 34321 34331
* 5 30582
* 522 30582
+ 34333 34334
* 17 33537
* 809 33537
+ 34336 34337
= 34338 1
+ 34301 34334
+ 34304 34337
= 34341 34322
= 34337 1
+ 525 23149
+ 1540 23152
= 34345 1
+ 27717 23149
+ 30300 23152
= 34348 34313
= 1542 30186
spec 66 522 12329
spec 34350 133 34351
refl 34347
law 34353
subst 34349 23149 27402 34352 34354
+ 1 23152
= 34345 34356
spec 34350 1 34351
refl 34344
law 34359
subst 34357 525 27717 34358 34360
subst 34346 34347 34302 34355 34361
* 809 8
+ 1540 1542
= 34363 34364
spec 31341 1 31342
spec 34365 133 34366
subst 34343 34344 34302 34362 34367
refl 34340
law 34369
subst 34342 34334 34302 34368 34370
+ 1 34337
= 34338 34372
= 34336 1
+ 59 27444
+ 69 828
+ 1 828
= 34376 34377
= 70 27288
spec 66 5 12329
spec 34379 1 34380
refl 34375
law 34382
subst 34378 59 64 34381 34383
* 133 8
+ 169 414
= 34385 34386
all 34387
spec 74 5 12329
spec 34388 1 34389
spec 72 133 34390
subst 34374 34375 34301 34384 34391
refl 34335
law 34393
subst 34373 34333 34301 34392 34394
subst 34339 34340 34303 34371 34395
* 34298 1
+ 70 1542
= 34397 34398
* 156 1
+ 414 59
= 34400 34401
all 34402
spec 80 5 12329
spec 34403 522 34404
spec 34399 30582 34405
subst 34300 34335 34303 34396 34406
subst 34300 34303 34291 34332 34407
* 34296 134
* 34298 30928
= 34410 34397
refl 34409
law 34412
subst 34411 134 30582 33621 34413
* 1 30928
= 34293 34415
spec 30654 5 30655
refl 34292
law 34418
subst 34416 31066 34296 34417 34419
subst 34295 34409 34297 34414 34420
subst 34295 34297 34291 34408 34421
subst 34294 34292 34291 34422 34419
+ 27717 27444
+ 64 34424
+ 27402 34425
+ 30300 828
+ 27169 34427
+ 27412 34428
= 34429 1
+ 27402 34424
+ 64 34431
+ 27412 34427
+ 27169 34433
= 34434 33471
= 34433 1
+ 27402 27444
+ 27717 34437
+ 27412 828
+ 30300 34439
= 34440 34313
+ 27412 1
+ 1 27412
= 34442 34443
spec 15 27402 12329
spec 34444 27444 34445
refl 34438
law 34447
subst 34441 34437 34289 34446 34448
+ 27412 34313
+ 30300 34442
= 34450 34451
+ 27516 8
+ 27516 1
+ 5 34454
= 34453 34455
all 34456
spec 34 27402 12329
spec 34457 27717 34458
spec 34452 27444 34459
subst 34436 34438 34290 34449 34460
refl 34432
law 34462
subst 34435 34431 34290 34461 34463
+ 27412 33471
+ 27169 34442
= 34465 34466
spec 34457 64 34458
spec 34467 34424 34468
subst 34430 34432 34291 34464 34469
* 31066 1
+ 27444 34471
+ 27402 34472
+ 27412 34281
= 34474 34442
= 34281 1
+ 64 27717
+ 27444 34477
+ 27169 30300
+ 828 34479
= 34480 1
+ 27444 27717
+ 64 34482
+ 828 30300
+ 27169 34484
= 34485 33471
= 33643 34377
spec 15 27444 12329
spec 34487 27717 34488
refl 34483
law 34490
subst 34486 34482 34424 34489 34491
spec 33645 27717 33652
subst 34481 34483 34425 34492 34493
= 34281 33643
= 34280 1
* 34296 1
* 34298 5
= 34498 1
+ 59 525
+ 69 1540
= 34501 1
+ 64 525
+ 27169 1540
= 34504 33471
refl 34503
law 34506
subst 34505 525 27717 34358 34507
= 34501 31310
refl 34500
law 34510
subst 34509 59 64 34381 34511
subst 34502 34503 34477 34508 34512
spec 34399 1 34405
subst 34499 34500 34477 34513 34514
= 34280 64
refl 34471
law 34517
subst 34516 31066 34296 34417 34518
subst 34496 34497 34477 34515 34519
refl 34472
law 34521
subst 34495 34471 34477 34520 34522
subst 34476 34478 34425 34494 34523
refl 34473
law 34525
subst 34475 34472 34425 34524 34526
+ 1 34281
= 34282 34528
+ 23149 34472
refl 34530
law 34531
subst 34529 23149 27402 34352 34532
subst 34288 34473 34426 34527 34533
subst 34288 34426 34291 34470 34534
subst 34288 34291 34292 34423 34535
subst 34284 134 17 34287 34536
subst 34274 31066 148 34279 34537
mp 34270 34271 34538
intro 34539
mp 34267 12329 34540
intro 34541
gen 34542
mp 137 12329 34543
intro 34544
dne 34545
mp 34262 12329 34546
intro 34547
gen 34548
mp 152 12329 34549
intro 34550
dne 34551
intro 34552
intro 34553
gen 34554
gen 34555
gen 34556
gen 34557
mp 179 34257 34558
intro 34559
+ 4061 1
= 34561 154
imp 34562 89
all 34563
imp 34564 89
+ 809 148
+ 34566 1
= 34567 4061
imp 34568 89
all 34569
imp 34570 89
+ 4061 8
= 34572 154
spec 34569 8 12329
+ 34566 18
= 34575 30582
+ 32104 1
= 34575 34577
= 34575 1
+ 133 522
+ 5 34580
+ 1 34581
+ 31066 134
+ 32104 30928
= 1 34584
= 34584 1
+ 34296 30582
+ 34298 33537
= 34588 1
+ 1 34580
+ 5 34590
spec 32 34580 34199
+ 522 30582
+ 5 34593
+ 809 33537
+ 17 34595
= 34596 25
= 34595 1
+ 1 4061
+ 5 34566
= 34600 8
spec 30654 133 30655
refl 34599
law 34603
subst 34601 4061 34580 34602 34604
+ 1058 8
+ 5 1220
= 34606 34607
all 34608
spec 34 522 12329
spec 34609 1 34610
spec 30538 133 34611
subst 34598 34599 34590 34605 34612
refl 34594
law 34614
subst 34597 34593 34590 34613 34615
+ 34298 1
+ 17 2743
= 34617 34618
spec 34210 522 34211
spec 34619 30582 34620
subst 34589 34594 34591 34616 34621
subst 34589 34591 34582 34592 34622
+ 34296 134
+ 34298 30928
= 34625 34617
refl 34624
law 34627
subst 34626 134 30582 33621 34628
+ 1 30928
= 34584 34630
refl 34583
law 34632
subst 34631 31066 34296 34417 34633
subst 34586 34624 34587 34629 34634
subst 34586 34587 34582 34623 34635
subst 34585 34583 34582 34636 34633
+ 34580 13
+ 148 809
+ 34639 31000
= 34640 1
+ 1 34296
+ 133 34642
+ 5 34298
+ 148 34644
= 34645 1
+ 133 34296
+ 1 34647
+ 148 34298
+ 5 34649
= 34650 8
+ 148 25
= 34652 34207
spec 32551 5 32552
spec 34653 522 34654
refl 34648
law 34656
subst 34651 34647 34581 34655 34657
spec 32849 34296 33678
subst 34646 34648 34582 34658 34659
+ 522 13
+ 133 34661
+ 809 31000
+ 148 34663
= 34664 149
= 34663 1
+ 1 31066
+ 5 32104
= 34668 8
refl 34667
law 34670
subst 34669 31066 34296 34417 34671
spec 30538 5 34611
subst 34666 34667 34642 34672 34673
refl 34662
law 34675
subst 34665 34661 34642 34674 34676
+ 34639 1
+ 148 2743
= 34678 34679
spec 33002 522 33003
spec 34680 13 34681
subst 34641 34662 34643 34677 34682
subst 34641 34643 34582 34660 34683
+ 34580 8
+ 34639 18
= 34686 34678
refl 34685
law 34688
subst 34687 8 13 31022 34689
+ 1 18
= 34575 34691
refl 34572
law 34693
subst 34692 4061 34580 34602 34694
subst 34579 34685 34638 34690 34695
subst 34579 34638 34582 34684 34696
subst 34579 34582 34583 34637 34697
subst 34578 134 17 34287 34698
subst 34576 31066 148 34279 34699
mp 34573 34574 34700
intro 34701
mp 34571 12329 34702
intro 34703
gen 34704
mp 137 12329 34705
intro 34706
dne 34707
mp 34565 12329 34708
intro 34709
gen 34710
mp 152 12329 34711
intro 34712
dne 34713
intro 34714
intro 34715
gen 34716
gen 34717
gen 34718
gen 34719
mp 166 34560 34720
intro 34721
= 32582 17
spec 28994 8 12329
+ 522 18
= 34725 1
= 34725 13
= 1 34181
refl 30928
law 34729
subst 34728 30928 133 12329 34730
subst 25291 133 30928 34731 32064
+ 1 33537
+ 34181 5
= 1 34734
= 34734 1
+ 17 522
+ 34737 5
= 34738 1
+ 5 29120
spec 32 148 34199
+ 17 31066
= 34742 25
spec 30292 1 30293
refl 32848
law 34745
subst 34743 149 29120 34744 34746
+ 34737 1
+ 17 25087
= 34748 34749
spec 34210 148 34211
spec 34750 1 34751
subst 34739 32848 34740 34747 34752
subst 34739 34740 34733 34741 34753
= 34734 13
spec 30292 5 30293
refl 31055
law 34757
subst 34755 30928 33537 34756 34758
subst 34736 34231 34733 34754 34759
subst 34735 31055 34733 34760 34758
+ 148 13
+ 522 31000
= 34763 1
+ 5 34181
= 34765 8
refl 34630
law 34767
subst 34766 30928 33537 34756 34768
spec 30539 1 30540
spec 32550 5 34770
subst 34764 34630 34733 34769 34771
= 34725 25087
refl 32582
law 34774
subst 34773 8 13 31022 34775
subst 34726 34762 34733 34772 34776
subst 34726 34733 31055 34761 34777
subst 34727 30928 133 34732 34778
subst 34726 134 17 34287 34779
mp 34723 34724 34780
intro 34781
mp 28996 12329 34782
intro 34783
gen 34784
mp 137 12329 34785
intro 34786
dne 34787
mp 31456 12329 34788
intro 34789
gen 34790
mp 137 12329 34791
intro 34792
dne 34793
intro 34794
intro 34795
gen 34796
gen 34797
gen 34798
mp 147 34722 34799
intro 34800
= 30084 1
spec 127 0 12329
= 31510 1
subst 34804 5 1 12329 30086
mp 34802 34803 34805
intro 34806
intro 34807
gen 34808
gen 34809
mp 132 34801 34810
intro 34811
= 31482 214
spec 121 51 12329
= 1 6
subst 34815 214 358 31570 33975
subst 31557 358 214 34816 31553
mp 34813 34814 34817
intro 34818
gen 34819
mp 124 34812 34820
intro 34821
= 8 8
spec 115 1 12329
mp 34823 34824 32086
intro 34825
gen 34826
gen 34827
mp 119 34822 34828
intro 34829
spec 110 1 12329
mp 3 34831 28683
intro 34832
gen 34833
mp 113 34830 34834
intro 34835
= 31558 1
spec 105 0 12329
mp 34837 34838 31562
intro 34839
gen 34840
mp 108 34836 34841
intro 34842
* 1 0
= 34844 0
spec 100 0 12329
mul0 1
law 34847
mp 34845 34846 34848
intro 34849
gen 34850
mp 103 34843 34851
intro 34852
spec 95 1 12329
mp 56 34854 23759
intro 34855
gen 34856
mp 98 34853 34857
intro 34858
spec 90 51 12329
mp 53 34860 33592
intro 34861
gen 34862
mp 93 34859 34863
intro 34864
* 69 214
* 17 242
= 34866 34867
imp 84 34868
all 34869
* 59 0
* 5 34844
= 34871 34872
ind 84
* 69 0
= 34875 1
= 28468 70
= 1 29642
refl 34844
law 34879
subst 34878 34844 0 34848 34880
refl 29642
law 34882
subst 34877 0 34844 34881 34883
= 1 28468
mul0 5
law 34886
subst 34885 29642 0 34887 34883
subst 25157 29642 34872 34884 34888
mul0 59
law 34890
subst 34876 0 34872 34889 34891
mp 34873 34874 34892
* 625 6
= 34894 1
+ 82 69
* 625 5
+ 34897 625
= 34898 1
+ 83 69
* 133 69
+ 34901 625
= 34902 1
+ 59 5
* 17 34904
+ 69 17
* 133 34906
= 34907 414
= 1 33511
mulS 5 1
law 34910
refl 242
law 34912
subst 34909 242 34904 34911 34913
refl 34905
law 34915
subst 34908 34904 242 34914 34916
= 1 34907
* 133 393
+ 34901 414
= 34919 34920
spec 32725 59 32726
spec 34921 5 34922
subst 34918 34905 34900 34923 34916
subst 34903 34905 34867 34917 34924
+ 1 625
= 34898 34926
refl 34896
law 34928
subst 34927 82 83 12329 34929
subst 34899 34900 34867 34925 34930
mulS 69 1
law 34932
subst 34895 34896 34867 34931 34933
intro 34934
gen 34935
mp 34870 34893 34936
gen 34937
gen 34938
mp 87 34865 34939
intro 34940
= 33343 1
* 1 18
* 5 274
= 34944 1
+ 27288 64
+ 27444 27169
= 34947 1
+ 70 64
+ 169 27169
= 34950 23765
spec 66 1 12329
spec 65 5 34952
refl 34949
law 34954
subst 34951 64 59 34953 34955
= 34947 33590
spec 65 17 34952
refl 34946
law 34959
subst 34957 27288 70 34958 34960
subst 34948 34949 77 34956 34961
* 5 134
+ 27444 59
= 34963 34964
spec 73 17 33599
spec 34965 5 34966
subst 34945 34946 77 34962 34967
* 274 1
* 1 274
= 34969 34970
spec 66 18 12329
spec 34971 1 34972
subst 34942 34943 77 34968 34973
gen 34974
gen 34975
gen 34976
mp 81 34941 34977
intro 34978
* 17 33733
+ 69 241
= 34980 34981
imp 72 34982
all 34983
* 5 31558
+ 59 29642
= 34985 34986
ind 72
* 17 30084
= 34989 1
= 69 1
+ 59 0
+ 69 0
= 34993 393
refl 34992
law 34995
subst 34994 0 29642 34888 34996
= 1 34993
add0 59
law 34999
subst 34998 34992 59 35000 34996
subst 34991 34992 34986 34997 35001
= 34989 70
refl 34985
law 35004
subst 35003 31558 1 31562 35005
subst 34990 59 34986 35002 35006
mp 34987 34988 35007
* 133 33747
= 35009 1
* 17 9
* 133 32146
= 35012 1
+ 68 17
* 133 18
+ 35015 133
= 35016 1
+ 71 17
+ 625 169
+ 35019 133
= 35020 1
+ 70 17
+ 69 35022
+ 169 133
+ 625 35024
= 35025 626
mulS 17 1
law 35027
subst 33426 241 35022 35028 33428
refl 35023
law 35030
subst 35026 35022 241 35029 35031
+ 35019 1
+ 625 23765
= 35033 35034
+ 28741 1
+ 683 8
= 35036 35037
all 35038
spec 23 69 12329
spec 35039 70 35040
spec 35035 17 35041
subst 35021 35023 34981 35032 35042
= 35016 30582
refl 35014
law 35045
subst 35044 68 71 12329 35046
subst 35017 35018 34981 35043 35047
mulS 17 8
law 35049
subst 35013 35014 34981 35048 35050
= 35009 414
refl 34980
law 35053
subst 35052 33733 9 33750 35054
subst 35010 35011 34981 35051 35055
intro 35056
gen 35057
mp 34984 35008 35058
gen 35059
gen 35060
mp 75 34979 35061
intro 35062
* 214 5
= 242 35064
imp 65 35065
all 35066
= 34844 48
ind 65
= 29642 1
= 1 28686
spec 49 1 12329
refl 48
law 35073
subst 35071 48 0 35072 35074
subst 35070 0 48 35075 34848
mp 35068 35069 35076
= 33511 1
= 34906 1
+ 64 5
* 6 17
= 1 35081
spec 62 1 12329
spec 61 5 35083
refl 35064
law 35085
subst 35082 35064 35080 35084 35086
= 34906 42
refl 34904
law 35089
subst 35088 59 64 12329 35090
subst 35079 35080 35064 35087 35091
subst 35078 34904 35064 35092 34911
intro 35093
gen 35094
mp 35067 35077 35095
gen 35096
mp 67 35063 35097
intro 35098
* 6 214
+ 242 214
= 35100 35101
imp 61 35102
all 35103
+ 34844 0
= 31807 35105
ind 61
= 31811 1
+ 29642 0
= 1 35109
add0 34844
law 35111
refl 35105
law 35113
subst 35110 35105 34844 35112 35114
subst 25157 34844 35105 35115 34881
subst 35108 0 35105 35116 31815
mp 35106 35107 35117
* 189 6
= 35119 1
+ 29026 189
= 35121 1
+ 60 6
+ 69 5
+ 35124 189
= 35125 1
+ 60 5
s 35127
+ 35124 17
s 35129
= 35130 1
+ 34904 1
s 35132
+ 34906 5
s 35134
= 35135 1
+ 34904 214
+ 34906 6
= 35138 33999
refl 35137
law 35140
subst 35139 34904 242 34914 35141
= 1 35138
addS 34904 1
law 35144
subst 35143 35137 35133 35145 35141
subst 35136 35137 35101 35142 35146
= 35130 214
+ 35124 1
+ 393 5
= 35149 35150
+ 28674 1
+ 626 5
= 35152 35153
all 35154
spec 29 59 12329
spec 35155 1 35156
spec 35151 5 35157
refl 35128
law 35159
subst 35148 35127 35132 35158 35160
subst 35131 35133 35101 35147 35161
addS 60 5
law 35163
subst 35126 35128 35101 35162 35164
= 35121 34003
subst 35166 58 60 12329 31939
subst 35122 35123 35101 35165 35167
mulS 6 1
law 35169
subst 35120 31937 35101 35168 35170
intro 35171
gen 35172
mp 35104 35118 35173
gen 35174
mp 63 35099 35175
intro 35176
* 51 214
= 35178 214
imp 56 35179
all 35180
* 51 0
= 35182 0
ind 56
mul0 51
law 35185
mp 35183 35184 35186
* 51 6
= 35188 1
+ 55 51
+ 929 51
= 35191 1
+ 55 0
s 35193
+ 929 0
s 35195
= 35196 1
s 55
= 930 214
refl 35198
law 35200
subst 35199 55 1 12329 35201
= 35196 214
add0 55
law 35204
refl 35194
law 35206
subst 35203 35193 55 35205 35207
subst 35197 35198 214 35202 35208
addS 55 0
law 35210
subst 35192 35194 214 35209 35211
mulS 51 1
law 35213
subst 35189 35190 214 35212 35214
intro 35215
gen 35216
mp 35181 35187 35217
mp 57 35177 35218
intro 35219
= 33588 1
+ 34844 1
+ 29642 5
= 35223 1
= 35223 13
refl 35222
law 35226
subst 35225 34844 0 34848 35227
subst 35224 2 1 28683 35228
mulS 1 0
law 35230
subst 35221 35222 1 35229 35231
gen 35232
mp 54 35220 35233
intro 35234
* 0 214
= 35236 0
imp 49 35237
all 35238
* 0 0
= 35240 0
ind 49
mul0 0
law 35243
mp 35241 35242 35244
* 0 6
= 35246 1
+ 48 0
+ 28686 0
= 35249 1
add0 48
law 35251
subst 35250 48 0 12329 35252
mulS 0 1
law 35254
subst 35247 35248 0 35253 35255
intro 35256
gen 35257
mp 35239 35245 35258
mp 50 35235 35259
intro 35260
= 134 25
imp 35262 33435
= 149 8
imp 35264 28760
all 35265
spec 40 17 12329
spec 35266 5 35267
spec 35263 1 35268
= 156 1
= 30547 1
spec 14 5 31552
subst 35271 13 8 35272 12329
subst 35270 42 8 35273 30585
mp 36 35269 35274
intro 35275
gen 35276
gen 35277
gen 35278
mp 47 35261 35279
intro 35280
+ 17 214
= 35282 33733
imp 35283 37
imp 38 35284
all 35285
= 30084 31558
imp 35287 125
ind 38
subst 34804 31558 1 31562 12329
subst 287 30084 1 35290 34017
intro 35291
mp 35288 35289 35292
= 34080 9
inj 25 8
law 35295
+ 133 6
= 35297 1
subst 35298 33733 9 33750 12329
= 1 35297
addS 17 1
law 35301
refl 35282
law 35303
subst 35300 35282 34080 35302 35304
subst 34083 35282 9 35299 35305
mp 35294 35296 35306
mp 36 12329 35307
intro 35308
intro 35309
gen 35310
mp 35286 35293 35311
gen 35312
gen 35313
mp 41 35281 35314
intro 35315
+ 133 18
= 35317 1
+ 274 5
= 35319 1
+ 31000 1
+ 31120 1
+ 17 134
= 35322 35323
spec 34210 17 34211
spec 35324 1 35325
= 35319 13
spec 30583 5 30584
refl 19
law 35329
subst 35327 18 31000 35328 35330
subst 35320 35321 31 35326 35331
= 1 35319
+ 133 25
= 32190 35334
spec 32584 5 32585
spec 35335 1 35336
subst 35333 19 20 35337 35330
subst 35318 19 31 35332 35338
gen 35339
gen 35340
gen 35341
mp 35 35316 35342
intro 35343
+ 17 13
+ 156 17
= 1 35346
spec 32584 1 32585
spec 34209 5 35348
refl 26
law 35350
subst 35347 26 35345 35349 35351
= 35317 134
refl 20
law 35354
subst 35353 8 13 31022 35355
subst 35318 35345 26 35352 35356
subst 35320 20 26 35357 35337
gen 35358
gen 35359
gen 35360
mp 30 35344 35361
intro 35362
+ 18 214
+ 17 33733
= 35364 35365
imp 21 35366
all 35367
+ 8 0
+ 5 31558
= 35369 35370
ind 21
+ 18 0
= 35373 1
= 18 25
= 1 30084
refl 31558
law 35377
subst 35376 31558 1 31562 35378
subst 35375 1 31558 35379 32086
add0 8
law 35381
subst 35374 8 35370 35380 35382
mp 35371 35372 35383
+ 274 6
= 35385 1
s 19
s 35319
= 35388 1
s 20
s 35317
= 35391 1
+ 17 9
+ 133 32146
= 35394 134
refl 35393
law 35396
subst 35395 9 33733 33753 35397
= 1 35394
addS 17 8
law 35400
subst 35399 35393 35390 35401 35397
subst 35392 35393 35365 35398 35402
= 35388 214
refl 35387
law 35405
subst 35404 19 20 12329 35406
subst 35389 35390 35365 35403 35407
addS 18 1
law 35409
subst 35386 35387 35365 35408 35410
intro 35411
gen 35412
mp 35368 35384 35413
gen 35414
gen 35415
mp 24 35363 35416
intro 35417
+ 214 5
= 33733 35419
imp 14 35420
all 35421
= 31558 2
ind 14
= 1 31056
refl 2
law 35426
subst 35425 2 1 28683 35427
subst 34802 1 2 35428 31562
mp 35423 35424 35429
s 13
+ 6 17
= 1 35432
spec 11 1 12329
spec 10 5 35434
refl 35419
law 35436
subst 35433 35419 35431 35435 35437
= 32146 214
refl 9
law 35440
subst 35439 8 13 12329 35441
subst 33746 35431 35419 35438 35442
subst 34011 9 35419 35443 33750
intro 35444
gen 35445
mp 35422 35430 35446
gen 35447
mp 16 35418 35448
intro 35449
+ 6 214
s 33733
= 35451 35452
imp 10 35453
all 35454
+ 214 0
= 35456 31559
ind 10
+ 6 0
= 35459 1
subst 33953 1 31558 35379 33975
add0 214
law 35462
subst 35460 214 31559 35461 35463
mp 35457 35458 35464
+ 189 6
= 35466 1
s 7
s 34012
= 35469 1
s 9
s 32146
= 35472 214
refl 35471
law 35474
subst 35473 9 33733 33753 35475
= 35469 214
refl 35468
law 35478
subst 35477 7 9 12329 35479
subst 35470 35471 35452 35476 35480
addS 6 1
law 35482
subst 35467 35468 35452 35481 35483
intro 35484
gen 35485
mp 35455 35465 35486
gen 35487
mp 12 35450 35488
intro 35489
+ 0 214
= 35491 214
imp 3 35492
all 35493
+ 0 0
= 35495 0
ind 3
add0 0
law 35498
mp 35496 35497 35499
+ 0 6
= 35501 1
s 2
s 31056
= 35504 214
refl 35503
law 35506
subst 35505 2 1 12329 35507
addS 0 1
law 35509
subst 35502 35503 214 35508 35510
intro 35511
gen 35512
mp 35494 35500 35513
mp 4 35490 35514"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 16
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 16 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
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
