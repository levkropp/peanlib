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
  peanis_table% "v n13
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n20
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
v n27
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
v n6
s 86
* 87 1
s 88
= 85 89
imp 90 13
all 91
imp 92 13
* 2 89
+ 94 26
= 7 95
imp 96 13
all 97
imp 98 13
imp 99 13
imp 93 100
imp 101 13
imp 102 13
imp 83 103
imp 104 13
imp 105 13
imp 54 106
imp 107 13
imp 108 13
all 109
imp 110 13
imp 111 13
all 112
imp 113 13
+ 37 2
= 115 7
imp 116 13
all 117
imp 118 13
= 115 1
imp 119 120
+ 7 2
= 122 37
imp 123 13
all 124
imp 125 13
= 2 36
imp 126 127
imp 128 13
imp 121 129
imp 130 13
+ 37 36
* 132 132
+ 133 37
+ 36 134
* 135 135
+ 136 36
+ 19 137
* 138 138
+ 139 19
+ 37 140
* 141 141
+ 142 37
+ 2 143
* 144 144
+ 145 2
= 7 146
imp 147 13
imp 131 148
imp 149 13
imp 150 13
imp 114 151
imp 152 13
imp 153 13
all 154
imp 155 13
imp 156 13
all 157
imp 158 13
imp 35 159
imp 16 160
all 161
all 162
imp 163 13
imp 6 164
imp 165 13
imp 166 13
all 167
imp 168 13
imp 169 13
all 170
imp 171 13
v n12
s 173
+ 174 2
* 37 0
s 176
= 175 177
imp 178 13
all 179
imp 180 13
v n14
* 2 177
+ 183 173
= 182 184
imp 185 13
all 186
imp 187 13
imp 188 13
imp 181 189
imp 190 13
s 19
+ 192 2
v n18
= 193 194
imp 195 13
all 196
imp 197 13
v n16
* 192 199
s 200
= 9 201
imp 202 13
all 203
imp 204 13
v n17
* 2 201
+ 207 7
= 206 208
imp 209 13
all 210
imp 211 13
imp 212 13
imp 205 213
imp 214 13
s 192
* 216 199
s 217
= 18 218
imp 219 13
all 220
imp 221 13
* 2 218
+ 223 1
= 206 224
imp 225 13
all 226
imp 227 13
imp 228 13
imp 222 229
imp 230 13
v n5
+ 19 7
* 233 233
+ 234 19
= 232 235
= 26 5
v n25
s 238
= 9 239
imp 240 13
all 241
imp 242 13
v n9
s 244
= 39 245
imp 246 13
all 247
imp 248 13
* 1 2
v n10
s 251
= 250 252
imp 253 13
all 254
imp 255 13
= 2 37
imp 257 13
= 2 245
imp 258 259
imp 256 260
all 261
imp 262 13
imp 249 263
imp 264 13
* 245 2
= 266 238
imp 267 13
all 268
imp 269 13
= 266 7
imp 271 13
all 272
imp 273 13
imp 274 13
imp 270 275
imp 276 13
imp 277 13
imp 265 278
imp 279 13
v n21
s 281
* 282 173
= 283 182
v n11
v n7
+ 55 286
* 287 287
+ 288 55
+ 244 289
* 290 290
+ 291 244
+ 251 292
* 293 293
+ 294 251
+ 285 295
* 296 296
+ 297 285
+ 173 298
* 299 299
+ 300 173
s 301
+ 302 2
v n15
s 304
* 305 194
s 306
= 303 307
imp 308 13
all 309
imp 310 13
v n19
* 2 307
+ 313 301
= 312 314
imp 315 13
all 316
imp 317 13
imp 318 13
imp 311 319
imp 320 13
+ 7 1
* 322 322
+ 323 7
+ 19 324
* 325 325
+ 326 19
+ 26 327
* 328 328
+ 329 26
+ 232 330
* 331 331
+ 332 232
+ 86 333
* 334 334
+ 335 86
s 336
+ 337 2
s 0
* 339 194
s 340
= 338 341
imp 342 13
all 343
imp 344 13
* 2 341
+ 346 336
= 312 347
imp 348 13
all 349
imp 350 13
imp 351 13
imp 345 352
imp 353 13
* 285 26
* 251 232
+ 244 7
+ 55 19
+ 286 2
+ 86 1
+ 359 360
* 361 361
+ 362 359
+ 358 363
* 364 364
+ 365 358
+ 357 366
* 367 367
+ 368 357
+ 356 369
* 370 370
+ 371 356
+ 355 372
* 373 373
+ 374 355
= 0 375
imp 376 13
imp 354 377
imp 378 13
imp 379 13
imp 321 380
imp 381 13
imp 382 13
imp 284 383
imp 384 13
imp 385 13
all 386
imp 387 13
imp 388 13
all 389
imp 390 13
imp 391 13
all 392
imp 393 13
imp 394 13
all 395
imp 396 13
imp 397 13
all 398
imp 399 13
imp 400 13
all 401
imp 402 13
imp 403 13
all 404
imp 405 13
imp 406 13
all 407
imp 408 13
imp 409 13
all 410
imp 411 13
imp 412 13
all 413
imp 414 13
imp 415 13
all 416
imp 417 13
imp 418 13
all 419
imp 420 13
imp 421 13
all 422
imp 423 13
imp 280 424
imp 280 13
* 8 232
s 427
= 18 428
imp 429 13
all 430
imp 431 13
* 2 428
+ 433 1
= 86 434
imp 435 13
all 436
imp 437 13
imp 438 13
imp 432 439
imp 440 13
+ 7 5
* 442 442
+ 443 7
+ 19 444
* 445 445
+ 446 19
+ 26 447
* 448 448
+ 449 26
+ 232 450
* 451 451
+ 452 232
= 86 453
imp 454 13
all 455
imp 456 13
imp 457 13
all 458
imp 459 13
imp 460 13
all 461
imp 462 13
imp 463 13
all 464
imp 465 13
imp 466 13
all 467
imp 468 13
imp 469 13
all 470
imp 471 13
imp 472 13
imp 441 473
imp 474 13
imp 426 475
imp 476 13
imp 425 477
imp 478 13
imp 35 479
imp 243 480
all 481
all 482
imp 483 13
imp 237 484
imp 485 13
imp 486 13
imp 236 487
imp 488 13
imp 489 13
all 490
imp 491 13
imp 492 13
all 493
imp 494 13
imp 495 13
all 496
imp 497 13
imp 498 13
all 499
imp 500 13
imp 231 501
imp 215 502
imp 198 503
all 504
all 505
all 506
s 285
+ 508 2
* 305 0
s 510
= 509 511
imp 512 13
all 513
imp 514 13
* 2 511
+ 516 285
= 182 517
imp 518 13
all 519
imp 520 13
imp 521 13
imp 515 522
imp 523 13
= 173 5
imp 35 472
imp 16 526
all 527
all 528
imp 529 13
imp 525 530
imp 531 13
imp 532 13
all 533
imp 534 13
imp 535 13
all 536
imp 537 13
imp 538 13
imp 524 539
imp 540 13
imp 541 13
imp 507 542
imp 543 13
imp 544 13
imp 191 545
imp 546 13
imp 547 13
imp 172 548
imp 549 13
= 39 206
imp 551 13
all 552
imp 553 13
+ 252 2
= 555 305
imp 556 13
all 557
imp 558 13
= 115 244
imp 560 13
all 561
imp 562 13
+ 245 2
s 199
= 564 565
imp 566 13
all 567
imp 568 13
= 3 285
imp 570 13
all 571
imp 572 13
= 39 1
imp 574 13
all 575
imp 576 13
= 250 7
imp 578 13
all 579
imp 580 13
= 2 1
imp 258 582
imp 581 583
all 584
imp 585 13
imp 577 586
imp 587 13
= 250 206
imp 589 13
all 590
imp 591 13
= 250 251
imp 593 13
all 594
imp 595 13
imp 592 596
imp 588 597
imp 573 598
all 599
s 324
+ 601 2
* 174 304
s 603
= 602 604
imp 605 13
all 606
imp 607 13
* 2 604
+ 609 324
= 199 610
imp 611 13
all 612
imp 613 13
imp 614 13
imp 608 615
imp 616 13
+ 86 232
* 618 618
+ 619 86
+ 286 620
* 621 621
+ 622 286
+ 55 623
* 624 624
+ 625 55
+ 244 626
* 627 627
+ 628 244
+ 251 629
* 630 630
+ 631 251
s 632
+ 633 2
* 508 1
s 635
= 634 636
imp 637 13
all 638
imp 639 13
* 2 636
+ 641 632
= 7 642
imp 643 13
all 644
imp 645 13
imp 646 13
imp 640 647
imp 648 13
imp 649 13
imp 617 650
imp 651 13
imp 652 13
all 653
imp 654 13
imp 655 13
all 656
imp 657 13
= 9 182
imp 659 13
all 660
imp 661 13
* 1 38
s 663
+ 664 2
= 665 66
imp 666 13
all 667
imp 668 13
+ 71 663
= 26 670
imp 671 13
all 672
imp 673 13
imp 674 13
imp 669 675
imp 676 13
imp 35 677
imp 662 678
all 679
all 680
* 174 1
s 682
= 85 683
imp 684 13
all 685
imp 686 13
* 2 683
+ 688 26
= 7 689
imp 690 13
all 691
imp 692 13
imp 693 13
imp 687 694
imp 695 13
imp 696 13
imp 681 697
imp 698 13
imp 699 13
imp 54 700
imp 701 13
imp 702 13
all 703
imp 704 13
imp 705 13
all 706
imp 707 13
= 9 86
imp 709 13
all 710
imp 711 13
imp 712 678
all 713
all 714
* 84 1
s 716
= 193 717
imp 718 13
all 719
imp 720 13
* 2 717
+ 722 19
= 7 723
imp 724 13
all 725
imp 726 13
imp 727 13
imp 721 728
imp 729 13
imp 730 13
imp 715 731
imp 732 13
imp 733 13
imp 54 734
imp 735 13
imp 736 13
all 737
imp 738 13
imp 739 13
all 740
imp 741 13
= 18 206
imp 743 13
all 744
imp 745 13
s 286
+ 747 2
= 748 55
imp 749 13
all 750
imp 751 13
imp 746 752
imp 742 753
imp 708 754
imp 658 755
imp 600 756
imp 569 757
imp 563 758
imp 559 759
imp 554 760
imp 550 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778"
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
= 7 17
imp 296 89
all 297
imp 298 89
imp 221 299
all 300
all 301
s 148
+ 303 1
v n5
s 305
= 304 306
imp 307 89
all 308
imp 309 89
* 303 5
+ 311 133
= 312 305
* 303 1
+ 314 17
= 315 305
imp 316 225
imp 313 317
imp 310 318
all 319
all 320
all 321
all 322
all 323
all 324
s 133
= 190 326
imp 327 89
all 328
imp 329 89
* 326 1
+ 331 17
= 332 148
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
= 7 326
imp 340 89
all 341
imp 342 89
+ 331 5
= 344 148
imp 345 89
all 346
imp 347 89
imp 348 89
imp 343 349
imp 350 89
imp 351 125
imp 339 352
all 353
all 354
all 355
all 356
* 189 133
s 358
= 7 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 5
= 148 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
* 359 1
+ 373 5
= 374 148
imp 375 89
all 376
imp 377 89
imp 378 89
imp 363 379
imp 380 89
imp 372 381
all 382
all 383
all 384
all 385
* 326 148
s 387
= 190 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 17
= 305 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
= 7 388
imp 402 89
all 403
imp 404 89
+ 393 5
= 305 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 413 125
imp 401 414
all 415
all 416
all 417
all 418
all 419
+ 51 1
= 421 5
imp 422 89
all 423
imp 424 89
imp 425 218
all 426
= 421 6
imp 428 89
all 429
imp 430 89
all 431
= 344 17
imp 433 89
all 434
imp 435 89
imp 436 89
imp 343 437
imp 438 89
imp 439 89
all 440
imp 441 89
all 442
all 443
imp 381 372
all 445
all 446
all 447
all 448
imp 372 89
all 450
imp 451 89
all 452
all 453
all 454
s 51
+ 456 1
* 51 5
s 458
= 457 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 51
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
v n6
s 473
= 190 474
imp 475 89
all 476
imp 477 89
v n7
* 5 479
s 480
+ 481 1
s 189
* 483 133
s 484
= 482 485
imp 486 89
all 487
imp 488 89
* 1 485
+ 490 480
= 148 491
imp 492 89
all 493
imp 494 89
imp 495 89
imp 489 496
imp 497 89
imp 372 498
imp 478 499
all 500
all 501
+ 326 1
s 303
* 504 5
s 505
= 503 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 133
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 502 520
imp 521 89
imp 522 89
imp 472 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
= 190 479
imp 532 89
all 533
imp 534 89
v n8
* 5 536
s 537
+ 538 1
= 539 485
imp 540 89
all 541
imp 542 89
+ 490 537
= 148 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 372 551
imp 535 552
all 553
all 554
* 306 5
s 556
= 503 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 133
= 17 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 570 89
imp 555 571
imp 572 89
imp 573 89
imp 472 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
* 1 133
= 5 583
imp 584 89
imp 582 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 531 590
all 591
all 592
all 593
= 190 0
imp 595 89
all 596
imp 597 89
* 5 473
s 599
+ 600 1
= 601 485
imp 602 89
all 603
imp 604 89
+ 490 599
= 148 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 605 611
imp 612 89
imp 372 613
imp 598 614
all 615
all 616
= 503 459
imp 618 89
all 619
imp 620 89
+ 464 133
= 17 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 89
imp 617 630
imp 631 89
imp 632 89
imp 472 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
= 1 51
imp 641 642
all 643
all 644
= 421 17
imp 646 89
all 647
imp 648 89
= 421 69
imp 650 89
all 651
imp 652 89
imp 425 653
imp 649 654
all 655
all 656
= 190 473
imp 658 89
all 659
imp 660 89
imp 661 499
all 662
all 663
s 311
= 503 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 133
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 664 679
imp 680 89
imp 681 89
imp 472 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 425
all 691
all 692
imp 425 693
all 694
= 304 557
imp 696 89
all 697
imp 698 89
+ 562 148
= 17 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 707 89
imp 555 708
imp 709 89
imp 710 89
imp 472 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 582 125
imp 719 720
all 721
all 722
all 723
all 724
* 133 1
= 726 17
imp 727 89
all 728
imp 729 89
= 726 69
imp 731 89
all 732
imp 733 89
imp 730 734
all 735
all 736
all 737
imp 194 129
all 739
all 740
= 25 69
imp 742 89
all 743
imp 744 89
imp 425 745
all 746
all 747
= 8 133
imp 749 89
all 750
imp 751 89
= 59 17
imp 753 89
all 754
imp 755 89
imp 752 756
imp 425 757
all 758
imp 142 89
imp 759 760
imp 761 89
imp 762 89
imp 425 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
* 5 5
* 5 771
s 772
= 58 773
imp 774 89
all 775
imp 776 89
imp 425 777
all 778
* 133 17
* 780 59
* 169 70
= 781 782
all 783
all 784
all 785
all 786
= 421 148
imp 788 89
all 789
imp 790 89
= 8 148
imp 792 89
all 793
imp 794 89
= 59 305
imp 796 89
all 797
imp 798 89
imp 795 799
imp 425 800
all 801
= 25 133
imp 803 89
all 804
imp 805 89
* 189 305
s 807
* 808 5
* 326 305
s 810
* 811 1
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 299 820
imp 806 821
imp 802 822
imp 791 823
all 824
all 825
all 826
all 827
s 70
* 5 829
+ 830 1
* 17 831
s 832
s 69
* 834 829
= 833 835
all 836
all 837
all 838
= 59 133
imp 840 89
all 841
imp 842 89
imp 225 843
imp 425 844
all 845
= 7 133
imp 847 89
all 848
imp 849 89
* 6 148
s 851
* 852 1
* 388 17
s 854
= 853 855
imp 856 89
all 857
imp 858 89
imp 850 859
all 860
imp 861 89
all 862
imp 863 89
imp 846 864
imp 649 865
all 866
all 867
s 331
+ 780 5
* 869 870
+ 17 871
* 1 870
+ 873 17
* 874 326
+ 875 5
= 872 876
all 877
all 878
all 879
all 880
* 388 1
= 882 5
imp 883 89
all 884
imp 885 89
+ 305 5
= 887 394
imp 888 89
all 889
imp 890 89
imp 891 89
imp 392 892
imp 893 89
imp 886 894
imp 401 895
all 896
all 897
all 898
all 899
all 900
= 421 133
imp 902 89
all 903
imp 904 89
= 59 148
imp 906 89
all 907
imp 908 89
imp 752 909
imp 425 910
all 911
= 5 394
imp 913 89
all 914
imp 915 89
imp 916 89
imp 392 917
imp 918 89
= 190 305
imp 920 89
all 921
imp 922 89
* 189 473
s 924
= 7 925
imp 926 89
all 927
imp 928 89
* 1 925
+ 930 5
= 479 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 929 936
imp 937 89
= 133 931
imp 939 89
all 940
imp 941 89
imp 942 89
imp 929 943
imp 944 89
imp 938 945
imp 923 946
all 947
all 948
imp 949 89
imp 919 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 752 955
imp 912 956
imp 905 957
all 958
all 959
all 960
all 961
imp 372 795
all 963
all 964
all 965
all 966
= 149 5
imp 968 89
all 969
imp 970 89
* 189 148
s 972
= 7 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 5
= 133 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 938 986
imp 923 987
all 988
all 989
imp 990 89
all 991
imp 992 89
imp 971 993
imp 759 994
imp 425 995
all 996
all 997
all 998
all 999
* 189 479
s 1001
= 7 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 5
= 536 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
imp 1015 372
imp 661 1016
all 1017
all 1018
imp 1019 89
imp 678 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
all 1030
all 1031
* 189 536
s 1033
= 7 1034
imp 1035 89
all 1036
imp 1037 89
v n9
* 1 1034
+ 1040 5
= 1039 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1038 1046
imp 1047 89
imp 1048 938
imp 923 1049
all 1050
all 1051
= 190 133
imp 1053 89
all 1054
imp 1055 89
= 305 979
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 977 1061
imp 1062 89
imp 1063 938
imp 1056 1064
imp 1052 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
* 133 305
s 1074
+ 1075 1
= 1076 506
imp 1077 89
all 1078
imp 1079 89
+ 511 1074
= 17 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1080 1086
imp 1087 89
imp 1088 89
imp 502 1089
imp 1090 89
imp 1091 89
imp 472 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 690 1100
all 1101
all 1102
all 1103
* 5 305
s 1105
+ 1106 1
= 1107 485
imp 1108 89
all 1109
imp 1110 89
+ 490 1105
= 148 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1111 1117
imp 1118 89
imp 372 1119
imp 598 1120
all 1121
all 1122
imp 472 89
imp 1123 1124
imp 1125 89
imp 1126 89
imp 472 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
all 1135
= 190 51
imp 1137 89
all 1138
imp 1139 89
imp 1140 1120
all 1141
all 1142
* 456 5
s 1144
= 503 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 133
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1143 1159
imp 1160 89
imp 1161 89
imp 472 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
all 1170
imp 690 89
all 1172
imp 1173 89
all 1174
all 1175
* 5 1039
s 1177
+ 1178 1
= 1179 485
imp 1180 89
all 1181
imp 1182 89
+ 490 1177
= 148 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1183 1189
imp 1190 89
imp 372 1191
imp 661 1192
all 1193
all 1194
imp 1195 679
imp 1196 89
imp 1197 89
imp 472 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
+ 536 473
= 190 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 1192
all 1212
all 1213
* 305 133
s 1215
+ 1216 1
+ 473 148
s 1218
* 1219 5
s 1220
= 1217 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 1215
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
imp 1214 1235
imp 1236 89
imp 1237 89
imp 472 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1206 1246
all 1247
all 1248
imp 690 1249
all 1250
all 1251
all 1252
= 304 133
imp 1254 89
all 1255
imp 1256 89
s 167
+ 1258 1
= 1259 169
imp 1260 89
all 1261
imp 1262 89
imp 129 1263
imp 649 1264
imp 1257 1265
all 1266
all 1267
all 1268
all 1269
s 479
= 190 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 552
all 1276
all 1277
s 306
* 1279 5
s 1280
= 503 1281
imp 1282 89
all 1283
imp 1284 89
* 1 1281
+ 1286 133
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
imp 1294 89
imp 1278 1295
imp 1296 89
imp 1297 89
imp 472 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
* 5 133
= 1 1307
imp 1306 1308
imp 719 1309
all 1310
all 1311
all 1312
all 1313
= 457 17
imp 1315 89
all 1316
imp 1317 89
imp 642 89
= 1 17
imp 1319 1320
imp 843 1321
all 1322
imp 1323 89
imp 1318 1324
imp 1325 89
= 457 5
imp 1327 89
all 1328
imp 1329 89
= 1 5
imp 1319 1331
imp 756 1332
all 1333
imp 1334 89
imp 1330 1335
imp 1336 89
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 1341 125
imp 125 1341
imp 1343 89
imp 1342 1344
imp 1345 89
imp 1337 1346
imp 1326 1347
all 1348
all 1349
imp 237 89
all 1351
imp 1352 89
imp 1353 212
all 1354
imp 756 756
imp 102 1356
all 1357
imp 1358 89
imp 92 1359
imp 1360 89
imp 1361 89
imp 102 1362
imp 1363 89
all 1364
+ 69 1
= 1366 133
imp 1367 89
imp 850 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 425 1376
all 1377
all 1378
= 17 0
= 1 133
imp 1380 1381
+ 726 5
= 1383 148
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 850 1388
imp 1389 89
imp 905 1390
imp 1391 89
imp 1382 1392
imp 1393 89
imp 1370 1394
all 1395
all 1396
all 1397
all 1398
= 5 0
imp 1400 1320
+ 70 5
= 1402 133
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 299 1407
imp 1408 89
imp 649 1409
imp 1410 89
imp 1401 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
all 1416
all 1417
imp 843 756
imp 909 1419
all 1420
imp 1421 89
imp 756 1422
imp 1423 89
imp 1424 89
imp 843 1425
imp 1426 89
imp 909 756
imp 843 1428
all 1429
imp 1430 89
imp 843 1431
imp 1432 89
imp 1433 89
imp 756 1434
imp 1435 89
imp 1427 1436
all 1437
all 1438
all 1439
= 726 18
imp 1441 89
all 1442
imp 1443 89
= 726 5
imp 1445 89
all 1446
imp 1447 89
imp 1444 1448
imp 730 1449
all 1450
all 1451
all 1452
imp 1444 730
imp 1448 1454
all 1455
all 1456
all 1457
+ 17 169
+ 0 726
= 1459 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 1341
all 1468
all 1469
* 305 5
+ 148 1471
* 305 1
+ 133 1473
= 1472 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
+ 133 1471
+ 17 1473
= 1482 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 1472 1483
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1490 1497
imp 1481 1498
all 1499
all 1500
all 1501
all 1502
* 148 5
+ 133 1504
* 148 1
+ 17 1506
= 1505 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
+ 17 1504
+ 133 1506
= 1515 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1514 1523
all 1524
all 1525
all 1526
= 1506 133
imp 1528 89
all 1529
imp 1530 89
imp 1514 1490
imp 1531 1532
all 1533
all 1534
all 1535
all 1536
imp 1341 1467
all 1538
all 1539
imp 799 756
imp 909 1541
all 1542
imp 1543 89
imp 909 1544
imp 1545 89
imp 1546 89
imp 843 1547
imp 1548 89
imp 843 1541
all 1550
imp 1551 89
imp 909 1552
imp 1553 89
imp 1554 89
imp 756 1555
imp 1556 89
imp 1549 1557
imp 1481 1558
all 1559
all 1560
all 1561
all 1562
imp 1380 1400
= 7 148
imp 1565 89
all 1566
imp 1567 89
+ 780 1
= 1569 148
imp 1570 89
imp 1568 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 905 1576
imp 1577 89
imp 1564 1578
imp 1579 89
imp 1370 1580
all 1581
all 1582
all 1583
all 1584
imp 1400 212
imp 649 1373
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
all 1593
all 1594
= 503 305
imp 1596 89
all 1597
imp 1598 89
* 148 133
+ 1600 17
= 1601 305
imp 1602 89
imp 1599 1603
imp 1604 89
= 7 305
imp 1606 89
all 1607
imp 1608 89
+ 1504 1
= 1610 305
imp 1611 89
imp 1609 1612
imp 1613 89
imp 1614 290
imp 1605 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
imp 1394 1370
imp 1580 1623
imp 905 1624
all 1625
all 1626
all 1627
all 1628
imp 1394 1367
imp 1580 1630
all 1631
all 1632
all 1633
all 1634
+ 148 726
= 1459 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1413 1643
all 1644
all 1645
all 1646
= 133 0
= 5 17
imp 1648 1649
= 190 148
imp 1651 89
all 1652
imp 1653 89
+ 1506 17
= 1655 133
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 791 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 799 1428
all 1667
imp 1668 89
imp 843 1669
imp 1670 89
imp 1671 89
imp 909 1672
imp 1673 89
imp 1557 1674
imp 1666 1675
all 1676
all 1677
all 1678
all 1679
imp 1427 89
all 1681
imp 1682 89
imp 806 1683
all 1684
all 1685
all 1686
all 1683
all 1688
imp 1341 1448
imp 730 1690
all 1691
all 1692
all 1693
* 780 1
= 1695 169
imp 1696 89
all 1697
imp 1698 89
imp 1341 1699
all 1700
all 1701
all 1702
imp 1380 89
imp 1699 1341
imp 1704 1705
all 1706
all 1707
all 1708
= 726 305
imp 1710 89
all 1711
imp 1712 89
= 726 148
imp 1714 89
all 1715
imp 1716 89
= 59 473
imp 1718 89
all 1719
imp 1720 89
imp 799 909
imp 1721 1722
all 1723
imp 1724 89
imp 1717 1725
imp 1726 89
imp 1727 89
imp 1713 1728
imp 1729 89
* 17 305
= 59 1731
imp 1732 89
all 1733
imp 1734 89
* 17 148
= 59 1736
imp 1737 89
all 1738
imp 1739 89
* 17 133
= 59 1741
imp 1742 89
all 1743
imp 1744 89
imp 1740 1745
imp 1735 1746
imp 1730 1747
all 1748
all 1749
all 1750
all 1751
all 1752
all 1343
all 1754
imp 756 642
imp 843 1756
all 1757
= 55 17
imp 1759 89
all 1760
imp 1761 89
= 59 51
imp 1763 89
all 1764
imp 1765 89
imp 756 1766
imp 843 1767
all 1768
imp 1769 89
imp 97 1770
imp 1771 89
imp 1772 89
imp 1762 1773
imp 1774 89
imp 1758 1775
all 1776
all 1777
imp 843 642
imp 756 1779
all 1780
= 59 780
imp 1782 89
all 1783
imp 1784 89
imp 1785 843
imp 843 1785
imp 1787 89
imp 1786 1788
imp 1789 89
imp 1781 1790
all 1791
all 1792
all 1793
imp 909 642
imp 756 1795
all 1796
imp 1785 756
imp 756 1785
imp 1799 89
imp 1798 1800
imp 1801 89
imp 1797 1802
all 1803
all 1804
all 1805
s 154
+ 1807 1
= 1808 156
imp 1809 89
all 1810
imp 1811 89
imp 129 1812
imp 1257 1813
all 1814
all 1815
all 1816
all 1817
imp 213 129
imp 1341 1819
all 1820
all 1821
= 190 536
imp 1823 89
all 1824
imp 1825 89
imp 1826 1192
all 1827
all 1828
* 474 5
s 1830
= 304 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 148
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1829 1845
imp 1846 89
imp 1847 89
imp 472 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 535 1192
all 1857
all 1858
imp 1859 571
imp 1860 89
imp 1861 89
imp 472 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 1341
imp 1856 1871
imp 153 1872
all 1873
all 1874
all 1875
all 1876
all 1877
= 421 305
imp 1879 89
all 1880
imp 1881 89
imp 1870 129
imp 1856 1883
imp 153 1884
imp 1882 1885
all 1886
all 1887
all 1888
all 1889
all 1890
= 305 278
v n12
s 1893
= 190 1894
imp 1895 89
all 1896
imp 1897 89
v n19
* 5 1899
s 1900
+ 1901 1
= 1902 485
imp 1903 89
all 1904
imp 1905 89
+ 490 1900
= 148 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1906 1912
imp 1913 89
imp 372 1914
imp 1826 1915
all 1916
all 1917
imp 1918 1845
imp 1919 89
imp 1920 89
imp 472 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 649 422
= 25 51
imp 1931 89
all 1932
imp 1933 89
imp 1934 212
imp 1935 89
imp 1930 1936
imp 1937 89
+ 51 0
* 1939 1939
+ 1940 51
+ 0 1941
* 1942 1942
+ 1943 0
+ 133 1944
* 1945 1945
+ 1946 133
+ 51 1947
* 1948 1948
+ 1949 51
+ 1 1950
* 1951 1951
+ 1952 1
= 17 1953
imp 1954 89
imp 1938 1955
imp 1956 89
imp 1957 89
imp 1929 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 372 1966
imp 1898 1967
all 1968
all 1969
imp 1970 89
imp 1892 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
* 51 305
s 1980
= 304 1981
imp 1982 89
all 1983
imp 1984 89
* 1 1981
+ 1986 148
= 473 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1985 1992
imp 1993 89
v n10
= 503 1995
imp 1996 89
all 1997
imp 1998 89
* 326 536
s 2000
= 190 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 17
= 1039 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
s 326
* 2015 536
s 2016
= 7 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 5
= 1039 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
= 305 276
= 148 278
v n17
s 2033
= 190 2034
imp 2035 89
all 2036
imp 2037 89
s 1039
= 457 2039
imp 2040 89
all 2041
imp 2042 89
s 1995
= 59 2044
imp 2045 89
all 2046
imp 2047 89
= 1 2039
imp 1319 2049
imp 2048 2050
all 2051
imp 2052 89
imp 2043 2053
imp 2054 89
* 2039 1
= 2056 2033
imp 2057 89
all 2058
imp 2059 89
= 2056 17
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2060 2065
imp 2066 89
imp 2067 89
imp 2055 2068
imp 2069 89
v n21
s 2071
* 2072 1893
v n14
= 2073 2074
v n11
+ 536 479
* 2077 2077
+ 2078 536
+ 1039 2079
* 2080 2080
+ 2081 1039
+ 1995 2082
* 2083 2083
+ 2084 1995
+ 2076 2085
* 2086 2086
+ 2087 2076
+ 1893 2088
* 2089 2089
+ 2090 1893
s 2091
+ 2092 1
v n15
s 2094
v n18
* 2095 2096
s 2097
= 2093 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 2091
= 1899 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
+ 133 264
* 2112 2112
+ 2113 133
+ 148 2114
* 2115 2115
+ 2116 148
+ 305 2117
* 2118 2118
+ 2119 305
+ 473 2120
* 2121 2121
+ 2122 473
s 2123
+ 2124 1
v n13
s 2126
* 2127 2096
s 2128
= 2125 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 2123
= 1899 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
* 2076 148
* 1995 305
+ 1039 17
+ 536 133
+ 479 1
+ 473 5
+ 2147 2148
* 2149 2149
+ 2150 2147
+ 2146 2151
* 2152 2152
+ 2153 2146
+ 2145 2154
* 2155 2155
+ 2156 2145
+ 2144 2157
* 2158 2158
+ 2159 2144
+ 2143 2160
* 2161 2161
+ 2162 2143
= 2126 2163
imp 2164 89
imp 2142 2165
imp 2166 89
imp 2167 89
imp 2111 2168
imp 2169 89
imp 2170 89
imp 2075 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2070 2212
imp 2070 89
= 7 808
imp 2215 89
all 2216
imp 2217 89
* 1 808
+ 2219 5
= 473 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
+ 17 278
* 2228 2228
+ 2229 17
+ 133 2230
* 2231 2231
+ 2232 133
+ 148 2233
* 2234 2234
+ 2235 148
+ 305 2236
* 2237 2237
+ 2238 305
= 473 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2227 2259
imp 2260 89
imp 2214 2261
imp 2262 89
imp 2213 2263
imp 2264 89
imp 372 2265
imp 2038 2266
all 2267
all 2268
imp 2269 89
imp 2032 2270
imp 2271 89
imp 2272 89
imp 2031 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2030 2287
imp 2014 2288
imp 1999 2289
all 2290
all 2291
all 2292
* 1271 305
s 2294
= 503 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 133
= 473 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 372 2258
imp 1898 2309
all 2310
all 2311
imp 2312 89
imp 2032 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2308 2322
imp 2323 89
imp 2324 89
imp 2293 2325
imp 2326 89
imp 2327 89
imp 1994 2328
imp 2329 89
imp 2330 89
imp 1979 2331
imp 2332 89
s 536
= 190 2334
imp 2335 89
all 2336
imp 2337 89
s 264
+ 2339 1
* 51 479
s 2341
= 2340 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 264
= 536 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
imp 2355 679
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
* 5 2094
s 2364
+ 2365 1
= 2366 485
imp 2367 89
all 2368
imp 2369 89
+ 490 2364
= 148 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 372 2378
imp 1826 2379
all 2380
all 2381
imp 2382 1845
imp 2383 89
imp 2384 89
imp 472 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 1958
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2363 2401
imp 2338 2402
imp 2333 2403
all 2404
all 2405
all 2406
all 2407
all 2408
all 2409
all 2410
all 2411
all 2412
imp 690 142
imp 649 2414
imp 905 2415
all 2416
all 2417
all 2418
= 457 148
imp 2420 89
all 2421
imp 2422 89
= 25 1144
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 225 2428
imp 2429 89
imp 2430 89
imp 425 2431
imp 2432 89
imp 1938 2433
imp 719 2434
imp 905 2435
imp 2423 2436
all 2437
all 2438
all 2439
all 2440
= 473 278
= 190 2127
imp 2443 89
all 2444
imp 2445 89
v n20
* 5 2447
s 2448
+ 2449 1
= 2450 485
imp 2451 89
all 2452
imp 2453 89
+ 490 2448
= 148 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2454 2460
imp 2461 89
imp 372 2462
imp 1826 2463
all 2464
all 2465
imp 2466 1845
imp 2467 89
imp 2468 89
imp 472 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 1958
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 372 2485
imp 2446 2486
all 2487
all 2488
imp 2489 89
imp 2442 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
+ 306 1
* 51 473
s 2500
= 2499 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 305
= 479 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
= 503 2076
imp 2515 89
all 2516
imp 2517 89
* 326 1039
s 2519
= 190 2520
imp 2521 89
all 2522
imp 2523 89
* 1 2520
+ 2525 17
= 1995 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2524 2531
imp 2532 89
* 2015 1039
s 2534
= 7 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 5
= 1995 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
s 2096
= 190 2549
imp 2550 89
all 2551
imp 2552 89
= 2056 2096
imp 2554 89
all 2555
imp 2556 89
imp 2557 2065
imp 2558 89
imp 2559 89
imp 2055 2560
imp 2561 89
imp 2562 2212
imp 2562 89
imp 2564 2261
imp 2565 89
imp 2563 2566
imp 2567 89
imp 372 2568
imp 2553 2569
all 2570
all 2571
imp 2572 89
imp 2032 2573
imp 2574 89
imp 2575 89
imp 2031 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2548 2590
imp 2533 2591
imp 2518 2592
all 2593
all 2594
all 2595
* 2334 473
s 2597
= 304 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 148
= 479 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2446 2309
all 2612
all 2613
imp 2614 89
imp 1892 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2611 2624
imp 2625 89
imp 2626 89
imp 2596 2627
imp 2628 89
imp 2629 89
imp 2514 2630
imp 2631 89
imp 2632 89
imp 2498 2633
imp 2634 89
= 503 536
imp 2636 89
all 2637
imp 2638 89
= 190 2039
imp 2640 89
all 2641
imp 2642 89
* 1279 536
s 2644
= 2340 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 264
= 1039 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
imp 2658 679
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
= 457 326
imp 2667 89
all 2668
imp 2669 89
= 59 303
imp 2671 89
all 2672
imp 2673 89
= 1 326
imp 1319 2675
imp 2674 2676
all 2677
imp 2678 89
imp 2670 2679
imp 2680 89
= 331 1039
imp 2682 89
all 2683
imp 2684 89
= 331 17
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2685 2690
imp 2691 89
imp 2692 89
imp 2681 2693
imp 2694 89
* 2095 1893
= 2696 2074
* 2549 2071
s 2698
= 2340 2699
imp 2700 89
all 2701
imp 2702 89
v n22
* 1 2699
+ 2705 264
= 2704 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2703 2711
imp 2712 89
+ 1995 1039
* 2714 2714
+ 2715 1995
+ 2076 2716
* 2717 2717
+ 2718 2076
+ 1893 2719
* 2720 2720
+ 2721 1893
+ 2126 2722
* 2723 2723
+ 2724 2126
+ 2074 2725
* 2726 2726
+ 2727 2074
s 2728
+ 2729 1
* 2034 5
s 2731
= 2730 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 2728
= 17 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 89
imp 2713 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
+ 305 260
* 2755 2755
+ 2756 305
+ 473 2757
* 2758 2758
+ 2759 473
+ 479 2760
* 2761 2761
+ 2762 479
+ 536 2763
* 2764 2764
+ 2765 536
s 2766
+ 2767 1
* 2095 5
s 2769
= 2768 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 2766
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 89
imp 2713 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 2165
imp 2793 89
imp 2794 89
imp 2754 2795
imp 2796 89
imp 2797 89
imp 2697 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2695 2839
imp 2695 89
* 306 536
s 2842
= 2340 2843
imp 2844 89
all 2845
imp 2846 89
* 1 2843
+ 2848 264
= 1039 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
imp 2856 679
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 2259
imp 2865 89
imp 2841 2866
imp 2867 89
imp 2840 2868
imp 2869 89
imp 2666 2870
imp 2643 2871
imp 2639 2872
imp 2635 2873
all 2874
all 2875
all 2876
all 2877
all 2878
all 2879
all 2880
all 2881
all 2882
all 2883
= 5 70
imp 2885 425
imp 649 2886
all 2887
all 2888
all 2889
imp 2885 225
imp 905 2891
all 2892
all 2893
all 2894
= 133 278
= 190 2044
imp 2897 89
all 2898
imp 2899 89
* 5 2033
s 2901
+ 2902 1
= 2903 485
imp 2904 89
all 2905
imp 2906 89
+ 490 2901
= 148 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
imp 372 2915
imp 1826 2916
all 2917
all 2918
imp 2919 1845
imp 2920 89
imp 2921 89
imp 472 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 1958
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 372 2938
imp 2900 2939
all 2940
all 2941
imp 2942 89
imp 2896 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
* 51 133
s 2952
= 190 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 17
= 148 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
* 326 473
s 2967
= 190 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 17
= 479 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
* 2015 473
s 2982
= 7 2983
imp 2984 89
all 2985
imp 2986 89
* 1 2983
+ 2988 5
= 479 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2987 2994
imp 2995 89
= 190 2095
imp 2997 89
all 2998
imp 2999 89
= 2056 2094
imp 3001 89
all 3002
imp 3003 89
imp 3004 2065
imp 3005 89
imp 3006 89
imp 2055 3007
imp 3008 89
imp 3009 2212
imp 3009 89
imp 3011 2261
imp 3012 89
imp 3010 3013
imp 3014 89
imp 372 3015
imp 3000 3016
all 3017
all 3018
imp 3019 89
imp 2032 3020
imp 3021 89
imp 3022 89
imp 2031 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 2996 3037
imp 2981 3038
imp 2639 3039
all 3040
all 3041
all 3042
* 306 133
s 3044
= 7 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 5
= 148 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
= 17 278
imp 2900 2309
all 3060
all 3061
imp 3062 89
imp 3059 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3058 3072
imp 3073 89
imp 3074 89
imp 3043 3075
imp 3076 89
imp 3077 89
imp 2966 3078
imp 3079 89
imp 3080 89
imp 2951 3081
imp 3082 89
= 457 479
imp 3084 89
all 3085
imp 3086 89
+ 2334 1
= 3088 2127
imp 3089 89
all 3090
imp 3091 89
= 421 479
imp 3093 89
all 3094
imp 3095 89
+ 1271 1
s 2074
= 3097 3098
imp 3099 89
all 3100
imp 3101 89
* 2044 2126
s 3103
= 2340 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 264
= 2074 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
* 2039 5
s 3118
= 2768 3119
imp 3120 89
all 3121
imp 3122 89
* 1 3119
+ 3124 2766
= 17 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3123 3130
imp 3131 89
imp 3132 89
imp 3117 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 421 473
imp 3142 89
all 3143
imp 3144 89
= 190 1893
imp 3146 89
all 3147
imp 3148 89
v n23
* 5 3150
s 3151
+ 3152 1
= 3153 485
imp 3154 89
all 3155
imp 3156 89
+ 490 3151
= 148 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 372 3165
imp 3149 3166
all 3167
all 3168
+ 474 1
* 2044 5
s 3171
= 3170 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 473
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3169 3186
imp 3187 89
imp 3188 89
imp 472 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 190 2076
imp 3198 89
all 3199
imp 3200 89
imp 3201 3166
all 3202
all 3203
= 2499 3119
imp 3205 89
all 3206
imp 3207 89
+ 3124 305
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 3216 89
imp 3204 3217
imp 3218 89
imp 3219 89
imp 472 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
= 190 1995
imp 3229 89
all 3230
imp 3231 89
* 5 456
s 3233
+ 3234 1
= 3235 485
imp 3236 89
all 3237
imp 3238 89
+ 490 3233
= 148 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 372 3247
imp 3232 3248
all 3249
all 3250
* 2334 5
s 3252
= 304 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 148
= 17 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
imp 3266 89
imp 3251 3267
imp 3268 89
imp 3269 89
imp 472 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
= 190 1039
imp 3279 89
all 3280
imp 3281 89
imp 3282 3248
all 3283
all 3284
* 1271 5
s 3286
= 503 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 133
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3285 3301
imp 3302 89
imp 3303 89
imp 472 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
+ 1995 1
= 3313 148
imp 3314 89
all 3315
imp 3316 89
* 1995 17
= 149 3318
imp 3319 89
all 3320
imp 3321 89
+ 1039 1
= 3323 133
imp 3324 89
all 3325
imp 3326 89
* 1039 5
= 134 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3335 89
imp 3322 3336
imp 3337 89
imp 3338 89
imp 3317 3339
imp 3340 89
imp 3312 3341
imp 3278 3342
imp 3228 3343
imp 3197 3344
all 3345
all 3346
all 3347
all 3348
imp 3349 89
imp 1882 3350
imp 3351 89
imp 3352 89
imp 3145 3353
imp 3354 89
imp 3141 3355
imp 3102 3356
imp 3096 3357
imp 3092 3358
all 3359
all 3360
all 3361
all 3362
all 3363
all 3364
all 3365
all 3366
imp 3087 3367
imp 3083 3368
all 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
= 7 473
imp 3377 89
all 3378
imp 3379 89
= 149 17
imp 3381 89
all 3382
imp 3383 89
* 17 473
+ 3385 1
= 3386 133
imp 3387 89
all 3388
imp 3389 89
= 134 1471
imp 3391 89
all 3392
imp 3393 89
= 304 305
imp 3395 89
all 3396
imp 3397 89
imp 3394 3398
imp 3390 3399
imp 3384 3400
imp 3380 3401
imp 791 3402
all 3403
all 3404
all 3405
all 3406
all 3407
all 3408
+ 2039 1
= 3410 3098
imp 3411 89
all 3412
imp 3413 89
= 3088 2095
imp 3415 89
all 3416
imp 3417 89
s 2076
* 3419 2074
s 3420
= 2340 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 264
= 2094 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
+ 305 148
* 3435 3435
+ 3436 305
+ 473 3437
* 3438 3438
+ 3439 473
+ 479 3440
* 3441 3441
+ 3442 479
+ 536 3443
* 3444 3444
+ 3445 536
+ 1039 3446
* 3447 3447
+ 3448 1039
s 3449
+ 3450 1
= 3451 3172
imp 3452 89
all 3453
imp 3454 89
+ 3177 3449
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3455 3461
imp 3462 89
imp 3463 89
imp 3434 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
= 190 2126
imp 3473 89
all 3474
imp 3475 89
imp 3476 3248
all 3477
all 3478
* 3419 5
s 3480
= 503 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 133
= 17 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3494 89
imp 3479 3495
imp 3496 89
imp 3497 89
imp 472 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
+ 274 1
= 3507 5
imp 3508 89
all 3509
imp 3510 89
imp 3506 3511
imp 3472 3512
imp 3418 3513
imp 3414 3514
all 3515
all 3516
all 3517
all 3518
all 3519
all 3520
all 3521
all 3522
all 3523
imp 3083 3524
all 3525
all 3526
all 3527
all 3528
all 3529
all 3530
all 3531
imp 1337 1541
imp 752 3533
all 3534
imp 795 3533
all 3536
imp 3535 3537
imp 138 3538
all 3539
all 3540
all 3541
all 3542
= 8 303
imp 3544 89
all 3545
imp 3546 89
imp 799 843
imp 1337 3548
imp 3547 3549
all 3550
= 331 148
imp 3552 89
all 3553
imp 3554 89
imp 3555 2690
imp 3556 89
imp 3557 89
imp 2681 3558
imp 3559 89
* 5 17
= 331 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3555 3566
imp 3567 89
imp 3568 89
imp 2681 3569
imp 3570 89
imp 3560 3571
imp 3571 3560
imp 3573 89
imp 3572 3574
imp 3575 89
imp 3551 3576
all 3577
all 3578
all 3579
all 3580
* 189 1
= 5 3582
imp 3583 3537
imp 2681 3584
imp 3551 3585
all 3586
all 3587
all 3588
all 3589
+ 2095 1
s 2447
= 3591 3592
imp 3593 89
all 3594
imp 3595 89
= 457 2074
imp 3597 89
all 3598
imp 3599 89
= 59 2094
imp 3601 89
all 3602
imp 3603 89
= 1 2074
imp 1319 3605
imp 3604 3606
all 3607
imp 3608 89
imp 3600 3609
imp 3610 89
= 3591 2074
imp 3612 89
all 3613
imp 3614 89
= 421 2126
imp 3616 89
all 3617
imp 3618 89
* 2074 2126
s 3620
+ 3621 1
= 3622 2072
imp 3623 89
all 3624
imp 3625 89
v n16
= 8 3627
imp 3628 89
all 3629
imp 3630 89
= 59 2704
imp 3632 89
all 3633
imp 3634 89
= 59 2074
imp 3636 89
all 3637
imp 3638 89
imp 3635 3639
imp 1337 3640
imp 3631 3641
all 3642
* 2034 2447
s 3644
= 2340 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 264
= 2071 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
= 2730 2770
imp 3659 89
all 3660
imp 3661 89
+ 2775 2728
= 17 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 3670 89
imp 3658 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
* 3627 2094
s 3680
* 3681 5
s 3682
= 2768 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 2766
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
imp 3696 89
imp 3658 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
* 2126 1039
= 133 3706
* 2126 536
= 17 3708
imp 3709 89
imp 3707 3710
imp 3711 89
imp 3705 3712
imp 3679 3713
imp 3643 3714
imp 3626 3715
imp 3619 3716
imp 3615 3717
imp 3611 3718
imp 3596 3719
all 3720
all 3721
all 3722
all 3723
all 3724
all 3725
all 3726
all 3727
all 3728
all 3729
all 3730
all 3731
all 3732
all 3733
all 3734
imp 3083 3735
all 3736
all 3737
all 3738
all 3739
all 3740
all 3741
all 3742
= 457 133
imp 3744 89
all 3745
imp 3746 89
+ 169 17
s 3748
+ 3749 1
= 3750 870
imp 3751 89
all 3752
imp 3753 89
imp 299 3754
imp 3747 3755
all 3756
all 3757
all 3758
= 8 1039
imp 3760 89
all 3761
imp 3762 89
= 59 536
imp 3764 89
all 3765
imp 3766 89
imp 3604 3767
imp 1337 3768
imp 3763 3769
all 3770
= 503 148
imp 3772 89
all 3773
imp 3774 89
imp 3141 3775
imp 3771 3776
imp 3102 3777
imp 3096 3778
imp 3092 3779
all 3780
all 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
imp 3083 3788
all 3789
all 3790
all 3791
all 3792
all 3793
all 3794
all 3795
* 5 2704
s 3797
+ 3798 1
= 3799 485
imp 3800 89
all 3801
imp 3802 89
+ 490 3797
= 148 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
imp 372 3811
imp 3201 3812
all 3813
all 3814
= 503 3119
imp 3816 89
all 3817
imp 3818 89
+ 3124 133
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 3815 3828
imp 3829 89
imp 3830 89
imp 472 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 661 3166
all 3842
all 3843
imp 3844 679
imp 3845 89
imp 3846 89
imp 472 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
hyp
spec 1175 3627 3859
spec 3858 305 3860
= 3088 1039
imp 3862 89
all 3863
imp 3864 89
imp 3204 3828
imp 3866 89
imp 3867 89
imp 472 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
v n24
* 5 3879
s 3880
+ 3881 1
= 3882 485
imp 3883 89
all 3884
imp 3885 89
+ 490 3880
= 148 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3886 3892
imp 3893 89
imp 372 3894
imp 661 3895
all 3896
all 3897
imp 3898 679
imp 3899 89
imp 3900 89
imp 472 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
spec 1175 2033 3859
spec 3912 305 3913
= 3410 1995
imp 3915 89
all 3916
imp 3917 89
imp 3201 3248
all 3919
all 3920
imp 3921 3828
imp 3922 89
imp 3923 89
imp 472 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 661 3248
all 3935
all 3936
imp 3937 679
imp 3938 89
imp 3939 89
imp 472 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
spec 1175 456 3859
spec 3951 305 3952
+ 2044 1
= 3954 2076
imp 3955 89
all 3956
imp 3957 89
+ 3419 1
= 3959 1893
imp 3960 89
all 3961
imp 3962 89
= 421 1893
imp 3964 89
all 3965
imp 3966 89
= 421 2076
imp 3968 89
all 3969
imp 3970 89
= 190 2096
imp 3972 89
all 3973
imp 3974 89
v n29
* 5 3976
s 3977
+ 3978 1
= 3979 485
imp 3980 89
all 3981
imp 3982 89
+ 490 3977
= 148 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
imp 372 3991
imp 3975 3992
all 3993
all 3994
s 3627
* 3996 5
s 3997
= 3170 3998
imp 3999 89
all 4000
imp 4001 89
* 1 3998
+ 4003 473
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4002 4009
imp 4010 89
imp 4011 89
imp 3995 4012
imp 4013 89
imp 4014 89
imp 472 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 190 2033
imp 4024 89
all 4025
imp 4026 89
imp 4027 3992
all 4028
all 4029
= 2499 2770
imp 4031 89
all 4032
imp 4033 89
+ 2775 305
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4034 4040
imp 4041 89
imp 4042 89
imp 4030 4043
imp 4044 89
imp 4045 89
imp 472 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
= 190 3627
imp 4055 89
all 4056
imp 4057 89
imp 4058 3248
all 4059
all 4060
* 3098 5
s 4062
= 304 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 148
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
imp 4076 89
imp 4061 4077
imp 4078 89
imp 4079 89
imp 472 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
= 190 2094
imp 4089 89
all 4090
imp 4091 89
imp 4092 3248
all 4093
all 4094
* 2127 5
s 4096
= 503 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 133
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4095 4111
imp 4112 89
imp 4113 89
imp 472 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
+ 3627 1
= 4123 148
imp 4124 89
all 4125
imp 4126 89
* 3627 17
= 149 4128
imp 4129 89
all 4130
imp 4131 89
+ 2094 1
= 4133 133
imp 4134 89
all 4135
imp 4136 89
* 2094 5
= 134 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4145 89
imp 4132 4146
imp 4147 89
imp 4148 89
imp 4127 4149
imp 4150 89
imp 4122 4151
imp 4088 4152
imp 4054 4153
imp 4023 4154
all 4155
all 4156
all 4157
all 4158
imp 4159 89
imp 3971 4160
imp 4161 89
imp 4162 89
imp 3967 4163
imp 4164 89
+ 1893 1
= 4166 148
imp 4167 89
all 4168
imp 4169 89
* 1893 17
= 149 4171
imp 4172 89
all 4173
imp 4174 89
+ 2076 1
= 4176 133
imp 4177 89
all 4178
imp 4179 89
* 2076 5
= 134 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
imp 4188 89
imp 4175 4189
imp 4190 89
imp 4191 89
imp 4170 4192
imp 4193 89
* 133 2071
+ 4195 1
= 4196 148
imp 4197 89
all 4198
imp 4199 89
= 190 2071
imp 4201 89
all 4202
imp 4203 89
= 7 2704
imp 4205 89
all 4206
imp 4207 89
* 148 2704
+ 4209 1
= 4210 305
imp 4211 89
all 4212
imp 4213 89
+ 305 1
* 2126 5
= 4215 4216
imp 4217 89
all 4218
imp 4219 89
+ 1894 1
= 4221 2126
imp 4222 89
all 4223
imp 4224 89
imp 4220 4225
imp 4214 4226
imp 4170 4227
imp 4208 4228
imp 3967 4229
= 7 3150
imp 4231 89
all 4232
imp 4233 89
+ 2126 1
= 4235 17
imp 4236 89
all 4237
imp 4238 89
* 17 3150
+ 4240 1
= 4241 473
imp 4242 89
all 4243
imp 4244 89
+ 473 1
* 2074 5
= 4246 4247
imp 4248 89
all 4249
imp 4250 89
+ 2127 1
= 4252 2074
imp 4253 89
all 4254
imp 4255 89
imp 4251 4256
imp 4245 4257
imp 4239 4258
imp 4234 4259
imp 3619 4260
all 4261
= 421 2074
imp 4263 89
all 4264
imp 4265 89
= 7 3879
imp 4267 89
all 4268
imp 4269 89
+ 2074 1
= 4271 17
imp 4272 89
all 4273
imp 4274 89
* 17 3879
+ 4276 1
= 4277 133
imp 4278 89
all 4279
imp 4280 89
+ 3098 1
= 4282 2094
imp 4283 89
all 4284
imp 4285 89
imp 4142 4286
imp 4281 4287
imp 4275 4288
imp 4270 4289
imp 4266 4290
all 4291
all 4292
v n25
= 7 4294
imp 4295 89
all 4296
imp 4297 89
* 17 4294
+ 4299 1
= 4300 133
imp 4301 89
all 4302
imp 4303 89
* 3627 5
= 134 4305
imp 4306 89
all 4307
imp 4308 89
= 304 3627
imp 4310 89
all 4311
imp 4312 89
imp 4309 4313
imp 4304 4314
imp 3384 4315
imp 4298 4316
imp 791 4317
all 4318
all 4319
all 4320
v n26
= 7 4322
imp 4323 89
all 4324
imp 4325 89
* 17 4322
+ 4327 1
= 4328 133
imp 4329 89
all 4330
imp 4331 89
imp 4332 3399
imp 3384 4333
imp 4326 4334
imp 791 4335
all 4336
all 4337
all 4338
all 4339
spec 3408 2447 3859
spec 4340 2076 4341
spec 4321 1995 4342
spec 4293 133 4343
spec 4262 17 4344
spec 4230 5 4345
mp 3971 4346 3859
= 2499 2071
imp 4348 89
all 4349
imp 4350 89
= 190 306
imp 4352 89
all 4353
imp 4354 89
= 503 474
imp 4356 89
all 4357
imp 4358 89
= 3170 5
imp 4360 89
all 4361
imp 4362 89
= 503 5
imp 4364 89
all 4365
imp 4366 89
imp 4363 4367
imp 4359 4368
= 304 17
imp 4370 89
all 4371
imp 4372 89
= 304 5
imp 4374 89
all 4375
imp 4376 89
imp 129 4377
imp 4373 4378
all 4379
spec 146 6 3859
spec 4380 303 4381
spec 4369 2447 4382
= 25 305
imp 4384 89
all 4385
imp 4386 89
= 503 6
imp 4388 89
all 4389
imp 4390 89
imp 142 4391
spec 196 5 3859
spec 4392 148 4393
= 3097 3253
imp 4395 89
all 4396
imp 4397 89
+ 3258 479
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 3251 4407
imp 4408 89
imp 4409 89
imp 472 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 3149 3248
all 4419
all 4420
= 304 3172
imp 4422 89
all 4423
imp 4424 89
+ 3177 148
= 17 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4425 4431
imp 4432 89
imp 4433 89
imp 4421 4434
imp 4435 89
imp 4436 89
imp 472 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
+ 536 1
= 4446 473
imp 4447 89
all 4448
imp 4449 89
= 421 456
imp 4451 89
all 4452
imp 4453 89
= 3323 479
imp 4455 89
all 4456
imp 4457 89
= 2499 3481
imp 4459 89
all 4460
imp 4461 89
+ 3486 305
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 4470 89
imp 3479 4471
imp 4472 89
imp 4473 89
imp 472 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 3932 142
imp 4482 4483
imp 4458 4484
imp 4454 4485
= 3313 536
imp 4487 89
all 4488
imp 4489 89
= 190 2074
imp 4491 89
all 4492
imp 4493 89
imp 4494 3248
all 4495
all 4496
* 1894 5
s 4498
= 304 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 148
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
imp 4512 89
imp 4497 4513
imp 4514 89
imp 4515 89
imp 472 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
= 503 3172
imp 4525 89
all 4526
imp 4527 89
+ 3177 133
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 89
imp 4421 4537
imp 4538 89
imp 4539 89
imp 472 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 129
imp 4524 4549
imp 4490 4550
imp 4454 4551
all 4552
= 304 4097
imp 4554 89
all 4555
imp 4556 89
+ 4102 148
= 17 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 89
imp 4095 4566
imp 4567 89
imp 4568 89
imp 472 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 535 3248
all 4578
all 4579
imp 4580 571
imp 4581 89
imp 4582 89
imp 472 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 129
imp 4577 4592
imp 4180 4593
imp 4454 4594
all 4595
all 4596
imp 1826 3248
all 4598
all 4599
imp 4600 1845
imp 4601 89
imp 4602 89
imp 472 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 4592
imp 153 4612
imp 4454 4613
all 4614
all 4615
all 4616
spec 1890 456 3859
spec 4617 479 4618
spec 4597 305 4619
spec 4553 5 4620
spec 4486 148 4621
spec 431 51 3859
mp 4454 4622 4623
+ 2077 1
= 4625 473
imp 4626 89
all 4627
imp 4628 89
= 4446 2077
imp 4630 89
all 4631
imp 4632 89
+ 1039 536
= 3323 4634
imp 4635 89
all 4636
imp 4637 89
+ 4634 1
= 4639 5
imp 4640 89
all 4641
imp 4642 89
= 3323 5
imp 4644 89
all 4645
imp 4646 89
imp 4643 4647
imp 4638 4648
= 3313 17
imp 4650 89
all 4651
imp 4652 89
= 3313 5
imp 4654 89
all 4655
imp 4656 89
imp 129 4657
imp 4653 4658
all 4659
+ 479 473
spec 146 479 3859
spec 4660 4661 4662
spec 4649 305 4663
= 4661 4661
spec 4631 473 3859
refl 4661
law 4667
mp 4665 4666 4668
intro 4669
mp 4633 4664 4670
imp 3975 3248
all 4672
all 4673
= 3088 3998
imp 4675 89
all 4676
imp 4677 89
+ 4003 536
= 17 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
imp 4686 89
imp 4674 4687
imp 4688 89
imp 4689 89
imp 472 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
* 3996 1899
s 4699
= 2340 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 264
= 2447 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
imp 4713 3671
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
= 4252 3592
imp 4722 89
all 4723
imp 4724 89
s 1899
= 4282 4726
imp 4727 89
all 4728
imp 4729 89
= 4282 2072
imp 4731 89
all 4732
imp 4733 89
+ 2076 1995
* 4735 4735
+ 4736 2076
+ 1893 4737
* 4738 4738
+ 4739 1893
+ 2126 4740
* 4741 4741
+ 4742 2126
+ 2074 4743
* 4744 4744
+ 4745 2074
+ 2094 4746
* 4747 4747
+ 4748 2094
s 4749
+ 4750 1
= 4751 3998
imp 4752 89
all 4753
imp 4754 89
+ 4003 4749
= 17 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 4763 89
imp 3658 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
= 190 1899
imp 4773 89
all 4774
imp 4775 89
imp 4776 3248
all 4777
all 4778
= 503 2732
imp 4780 89
all 4781
imp 4782 89
+ 2737 133
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
imp 4791 89
imp 4779 4792
imp 4793 89
imp 4794 89
imp 472 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 4643
imp 4772 4804
imp 4734 4805
imp 3596 4806
+ 3996 1
= 4808 2072
imp 4809 89
all 4810
imp 4811 89
s 2704
= 3591 4813
imp 4814 89
all 4815
imp 4816 89
+ 1893 148
* 4818 4818
+ 4819 1893
+ 2126 4820
* 4821 4821
+ 4822 2126
+ 2074 4823
* 4824 4824
+ 4825 2074
+ 2094 4826
* 4827 4827
+ 4828 2094
+ 3627 4829
* 4830 4830
+ 4831 3627
s 4832
+ 4833 1
= 4834 2732
imp 4835 89
all 4836
imp 4837 89
+ 2737 4832
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 2713 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
= 190 2447
imp 4856 89
all 4857
imp 4858 89
imp 4859 3248
all 4860
all 4861
* 2549 5
s 4863
= 503 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 133
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 89
imp 4862 4878
imp 4879 89
imp 4880 89
imp 472 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
+ 1995 17
+ 4890 1
= 4891 5
imp 4892 89
all 4893
imp 4894 89
imp 4889 4895
imp 4855 4896
imp 4817 4897
imp 4812 4898
all 4899
+ 2034 1
= 4901 4813
imp 4902 89
all 4903
imp 4904 89
s 3150
= 4808 4906
imp 4907 89
all 4908
imp 4909 89
* 4726 2704
s 4911
= 2340 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 264
= 3150 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
+ 2074 3437
* 4926 4926
+ 4927 2074
+ 2094 4928
* 4929 4929
+ 4930 2094
+ 3627 4931
* 4932 4932
+ 4933 3627
+ 2033 4934
* 4935 4935
+ 4936 2033
s 4937
+ 4938 1
= 4939 4864
imp 4940 89
all 4941
imp 4942 89
+ 4869 4937
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4951 89
imp 4925 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4204 3248
all 4961
all 4962
* 4726 5
s 4964
= 503 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 133
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
imp 4978 89
imp 4963 4979
imp 4980 89
imp 4981 89
imp 472 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 3511
imp 4960 4991
imp 4910 4992
imp 4905 4993
all 4994
all 4995
+ 2549 1
= 4997 4906
imp 4998 89
all 4999
imp 5000 89
s 3879
= 4901 5002
imp 5003 89
all 5004
imp 5005 89
* 3592 3150
s 5007
= 2340 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 264
= 3879 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
+ 3627 3440
* 5022 5022
+ 5023 3627
+ 2033 5024
* 5025 5025
+ 5026 2033
+ 2096 5027
* 5028 5028
+ 5029 2096
s 5030
+ 5031 1
= 5032 4965
imp 5033 89
all 5034
imp 5035 89
+ 4970 5030
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
imp 5044 89
imp 5021 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
= 190 2704
imp 5054 89
all 5055
imp 5056 89
imp 5057 3248
all 5058
all 5059
* 3592 5
s 5061
= 503 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 133
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
imp 5075 89
imp 5060 5076
imp 5077 89
imp 5078 89
imp 472 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 3511
imp 5053 5088
imp 5006 5089
imp 5001 5090
all 5091
all 5092
all 5093
+ 4726 1
= 5095 5002
imp 5096 89
all 5097
imp 5098 89
s 4294
= 4997 5100
imp 5101 89
all 5102
imp 5103 89
* 2072 3879
s 5105
= 2340 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 264
= 4294 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
+ 2096 3443
* 5120 5120
+ 5121 2096
+ 1899 5122
* 5123 5123
+ 5124 1899
s 5125
+ 5126 1
= 5127 5062
imp 5128 89
all 5129
imp 5130 89
+ 5067 5125
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 5119 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
= 190 3150
imp 5149 89
all 5150
imp 5151 89
imp 5152 3248
all 5153
all 5154
* 2072 5
s 5156
= 503 5157
imp 5158 89
all 5159
imp 5160 89
* 1 5157
+ 5162 133
= 17 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
imp 5170 89
imp 5155 5171
imp 5172 89
imp 5173 89
imp 472 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 3511
imp 5148 5183
imp 5104 5184
imp 5099 5185
all 5186
all 5187
all 5188
all 5189
+ 3592 1
= 5191 5100
imp 5192 89
all 5193
imp 5194 89
s 4322
= 5095 5196
imp 5197 89
all 5198
imp 5199 89
* 4813 4294
s 5201
= 2340 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 264
= 4322 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
+ 2447 3446
* 5216 5216
+ 5217 2447
s 5218
+ 5219 1
= 5220 5157
imp 5221 89
all 5222
imp 5223 89
+ 5162 5218
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 5215 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
= 190 3879
imp 5242 89
all 5243
imp 5244 89
imp 5245 3248
all 5246
all 5247
* 4813 5
s 5249
= 503 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 133
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 5263 89
imp 5248 5264
imp 5265 89
imp 5266 89
imp 472 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 3511
imp 5241 5276
imp 5200 5277
imp 5195 5278
all 5279
all 5280
all 5281
all 5282
all 5283
+ 2072 1
= 5285 5196
imp 5286 89
all 5287
imp 5288 89
v n27
s 5290
= 5191 5291
imp 5292 89
all 5293
imp 5294 89
* 4906 4322
s 5296
= 2340 5297
imp 5298 89
all 5299
imp 5300 89
* 1 5297
+ 5302 264
= 5290 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5301 5308
imp 5309 89
= 3451 5250
imp 5311 89
all 5312
imp 5313 89
+ 5255 3449
= 17 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
imp 5322 89
imp 5310 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
= 190 4294
imp 5332 89
all 5333
imp 5334 89
imp 5335 3248
all 5336
all 5337
* 4906 5
s 5339
= 503 5340
imp 5341 89
all 5342
imp 5343 89
* 1 5340
+ 5345 133
= 17 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5344 5351
imp 5352 89
imp 5353 89
imp 5338 5354
imp 5355 89
imp 5356 89
imp 472 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 3511
imp 5331 5366
imp 5295 5367
imp 5289 5368
all 5369
all 5370
all 5371
all 5372
all 5373
all 5374
+ 4813 1
= 5376 5291
imp 5377 89
all 5378
imp 5379 89
v n28
s 5381
= 3088 5382
imp 5383 89
all 5384
imp 5385 89
* 5002 5290
s 5387
= 2340 5388
imp 5389 89
all 5390
imp 5391 89
* 1 5388
+ 5393 264
= 5381 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
imp 5401 3464
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
= 190 4322
imp 5410 89
all 5411
imp 5412 89
imp 5413 3248
all 5414
all 5415
* 5002 5
s 5417
= 503 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 133
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
imp 5431 89
imp 5416 5432
imp 5433 89
imp 5434 89
imp 472 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 3511
imp 5409 5444
imp 5386 5445
imp 5380 5446
all 5447
all 5448
all 5449
all 5450
all 5451
all 5452
all 5453
= 3410 5382
imp 5455 89
all 5456
imp 5457 89
s 3976
= 3088 5459
imp 5460 89
all 5461
imp 5462 89
* 3419 5381
s 5464
= 2340 5465
imp 5466 89
all 5467
imp 5468 89
* 1 5465
+ 5470 264
= 3976 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5469 5476
imp 5477 89
imp 5478 3464
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 3512
imp 5463 5487
imp 5458 5488
all 5489
all 5490
all 5491
all 5492
all 5493
all 5494
all 5495
all 5496
= 2033 278
= 190 5002
imp 5499 89
all 5500
imp 5501 89
v n31
* 5 5503
s 5504
+ 5505 1
= 5506 485
imp 5507 89
all 5508
imp 5509 89
+ 490 5504
= 148 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5510 5516
imp 5517 89
imp 372 5518
imp 1826 5519
all 5520
all 5521
imp 5522 1845
imp 5523 89
imp 5524 89
imp 472 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 1958
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 372 5541
imp 5502 5542
all 5543
all 5544
imp 5545 89
imp 5498 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
* 51 2033
s 5555
= 4808 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 3627
= 2096 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
= 503 2704
imp 5570 89
all 5571
imp 5572 89
* 326 2447
s 5574
= 190 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 17
= 2071 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
* 2015 2447
s 5589
= 7 5590
imp 5591 89
all 5592
imp 5593 89
* 1 5590
+ 5595 5
= 2071 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
= 190 5459
imp 5604 89
all 5605
imp 5606 89
= 2056 3976
imp 5608 89
all 5609
imp 5610 89
imp 5611 2065
imp 5612 89
imp 5613 89
imp 2055 5614
imp 5615 89
imp 5616 2212
imp 5616 89
imp 5618 2261
imp 5619 89
imp 5617 5620
imp 5621 89
imp 372 5622
imp 5607 5623
all 5624
all 5625
imp 5626 89
imp 2032 5627
imp 5628 89
imp 5629 89
imp 2031 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5603 5644
imp 5588 5645
imp 5573 5646
all 5647
all 5648
all 5649
* 4726 2033
s 5651
= 3591 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 2094
= 2096 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
= 3627 278
imp 5502 2309
all 5667
all 5668
imp 5669 89
imp 5666 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5665 5679
imp 5680 89
imp 5681 89
imp 5650 5682
imp 5683 89
imp 5684 89
imp 5569 5685
imp 5686 89
imp 5687 89
imp 5554 5688
imp 5689 89
= 2096 278
= 190 5100
imp 5692 89
all 5693
imp 5694 89
v n32
* 5 5696
s 5697
+ 5698 1
= 5699 485
imp 5700 89
all 5701
imp 5702 89
+ 490 5697
= 148 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 372 5711
imp 1826 5712
all 5713
all 5714
imp 5715 1845
imp 5716 89
imp 5717 89
imp 472 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 1958
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 372 5734
imp 5695 5735
all 5736
all 5737
imp 5738 89
imp 5691 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
* 51 2096
s 5748
= 4901 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 2033
= 1899 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
= 503 3150
imp 5763 89
all 5764
imp 5765 89
* 326 2071
s 5767
= 190 5768
imp 5769 89
all 5770
imp 5771 89
* 1 5768
+ 5773 17
= 2704 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5772 5779
imp 5780 89
* 2015 2071
s 5782
= 7 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 5
= 2704 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
v n30
s 5797
= 190 5798
imp 5799 89
all 5800
imp 5801 89
= 2056 5797
imp 5803 89
all 5804
imp 5805 89
imp 5806 2065
imp 5807 89
imp 5808 89
imp 2055 5809
imp 5810 89
imp 5811 2212
imp 5811 89
imp 5813 2261
imp 5814 89
imp 5812 5815
imp 5816 89
imp 372 5817
imp 5802 5818
all 5819
all 5820
imp 5821 89
imp 2032 5822
imp 5823 89
imp 5824 89
imp 2031 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5796 5839
imp 5781 5840
imp 5766 5841
all 5842
all 5843
all 5844
* 3592 2096
s 5846
= 7 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 5
= 1899 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
imp 5695 2309
all 5861
all 5862
imp 5863 89
imp 3059 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5860 5873
imp 5874 89
imp 5875 89
imp 5845 5876
imp 5877 89
imp 5878 89
imp 5762 5879
imp 5880 89
imp 5881 89
imp 5747 5882
imp 5883 89
= 3410 5459
imp 5885 89
all 5886
imp 5887 89
= 3088 5798
imp 5889 89
all 5890
imp 5891 89
* 3419 3976
s 5893
= 2340 5894
imp 5895 89
all 5896
imp 5897 89
* 1 5894
+ 5899 264
= 5797 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5898 5905
imp 5906 89
imp 5907 3464
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 3512
imp 5892 5916
imp 5888 5917
all 5918
all 5919
all 5920
all 5921
all 5922
all 5923
all 5924
all 5925
all 5926
imp 5884 5927
= 190 5196
imp 5929 89
all 5930
imp 5931 89
v n33
* 5 5933
s 5934
+ 5935 1
= 5936 485
imp 5937 89
all 5938
imp 5939 89
+ 490 5934
= 148 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5940 5946
imp 5947 89
imp 372 5948
imp 1826 5949
all 5950
all 5951
imp 5952 1845
imp 5953 89
imp 5954 89
imp 472 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 1958
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 372 5971
imp 5932 5972
all 5973
all 5974
imp 5975 89
imp 2896 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
* 51 1899
s 5985
= 190 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 17
= 2447 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
= 503 3879
imp 6000 89
all 6001
imp 6002 89
* 326 2704
s 6004
= 190 6005
imp 6006 89
all 6007
imp 6008 89
* 1 6005
+ 6010 17
= 3150 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6009 6016
imp 6017 89
* 2015 2704
s 6019
= 7 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 5
= 3150 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
s 5503
= 190 6034
imp 6035 89
all 6036
imp 6037 89
= 2056 5503
imp 6039 89
all 6040
imp 6041 89
imp 6042 2065
imp 6043 89
imp 6044 89
imp 2055 6045
imp 6046 89
imp 6047 2212
imp 6047 89
imp 6049 2261
imp 6050 89
imp 6048 6051
imp 6052 89
imp 372 6053
imp 6038 6054
all 6055
all 6056
imp 6057 89
imp 2032 6058
imp 6059 89
imp 6060 89
imp 2031 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6033 6075
imp 6018 6076
imp 6003 6077
all 6078
all 6079
all 6080
* 2072 1899
s 6082
= 7 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 5
= 2447 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
imp 5932 2309
all 6097
all 6098
imp 6099 89
imp 3059 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6096 6109
imp 6110 89
imp 6111 89
imp 6081 6112
imp 6113 89
imp 6114 89
imp 5999 6115
imp 6116 89
imp 6117 89
imp 5984 6118
imp 6119 89
= 3410 5798
imp 6121 89
all 6122
imp 6123 89
= 3088 6034
imp 6125 89
all 6126
imp 6127 89
* 3419 5797
s 6129
= 2340 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 264
= 5503 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
imp 6143 3464
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 3512
imp 6128 6152
imp 6124 6153
all 6154
all 6155
all 6156
all 6157
all 6158
all 6159
all 6160
all 6161
all 6162
imp 6120 6163
all 6164
= 190 5291
imp 6166 89
all 6167
imp 6168 89
v n34
* 5 6170
s 6171
+ 6172 1
= 6173 485
imp 6174 89
all 6175
imp 6176 89
+ 490 6171
= 148 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 372 6185
imp 1826 6186
all 6187
all 6188
imp 6189 1845
imp 6190 89
imp 6191 89
imp 472 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 1958
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 372 6208
imp 6169 6209
all 6210
all 6211
imp 6212 89
imp 2896 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
= 2071 2959
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 2957 6226
imp 6227 89
= 503 4294
imp 6229 89
all 6230
imp 6231 89
= 3879 2974
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 2972 6237
imp 6238 89
= 3879 2989
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 2987 6244
imp 6245 89
s 5696
= 190 6247
imp 6248 89
all 6249
imp 6250 89
= 2056 5696
imp 6252 89
all 6253
imp 6254 89
imp 6255 2065
imp 6256 89
imp 6257 89
imp 2055 6258
imp 6259 89
imp 6260 2212
imp 6260 89
imp 6262 2261
imp 6263 89
imp 6261 6264
imp 6265 89
imp 372 6266
imp 6251 6267
all 6268
all 6269
imp 6270 89
imp 2032 6271
imp 6272 89
imp 6273 89
imp 2031 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6246 6288
imp 6239 6289
imp 6232 6290
all 6291
all 6292
all 6293
* 4813 133
s 6295
= 7 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 5
= 2071 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6169 2309
all 6310
all 6311
imp 6312 89
imp 3059 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6309 6322
imp 6323 89
imp 6324 89
imp 6294 6325
imp 6326 89
imp 6327 89
imp 6228 6328
imp 6329 89
imp 6330 89
imp 6221 6331
imp 6332 89
= 3410 6034
imp 6334 89
all 6335
imp 6336 89
= 3088 6247
imp 6338 89
all 6339
imp 6340 89
= 5696 3427
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 3425 6346
imp 6347 89
imp 6348 3464
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 3512
imp 6341 6357
imp 6337 6358
all 6359
all 6360
all 6361
all 6362
all 6363
all 6364
all 6365
all 6366
all 6367
imp 6333 6368
all 6369
all 6370
= 190 5382
imp 6372 89
all 6373
imp 6374 89
v n35
* 5 6376
s 6377
+ 6378 1
= 6379 485
imp 6380 89
all 6381
imp 6382 89
+ 490 6377
= 148 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
imp 372 6391
imp 1826 6392
all 6393
all 6394
imp 6395 1845
imp 6396 89
imp 6397 89
imp 472 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 1958
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 372 6414
imp 6375 6415
all 6416
all 6417
imp 6418 89
imp 2896 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
= 503 4322
imp 6428 89
all 6429
imp 6430 89
s 5933
= 190 6432
imp 6433 89
all 6434
imp 6435 89
= 2056 5933
imp 6437 89
all 6438
imp 6439 89
imp 6440 2065
imp 6441 89
imp 6442 89
imp 2055 6443
imp 6444 89
imp 6445 2212
imp 6445 89
imp 6447 2261
imp 6448 89
imp 6446 6449
imp 6450 89
imp 372 6451
imp 6436 6452
all 6453
all 6454
imp 6455 89
imp 2032 6456
imp 6457 89
imp 6458 89
imp 2031 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 2996 6473
imp 2981 6474
imp 6431 6475
all 6476
all 6477
all 6478
* 4906 133
s 6480
= 7 6481
imp 6482 89
all 6483
imp 6484 89
* 1 6481
+ 6486 5
= 148 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6485 6492
imp 6493 89
imp 6375 2309
all 6495
all 6496
imp 6497 89
imp 3059 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6494 6507
imp 6508 89
imp 6509 89
imp 6479 6510
imp 6511 89
imp 6512 89
imp 2966 6513
imp 6514 89
imp 6515 89
imp 6427 6516
imp 6517 89
= 3410 6247
imp 6519 89
all 6520
imp 6521 89
= 3088 6432
imp 6523 89
all 6524
imp 6525 89
imp 6526 3513
imp 6522 6527
all 6528
all 6529
all 6530
all 6531
all 6532
all 6533
all 6534
all 6535
all 6536
imp 6518 6537
all 6538
all 6539
all 6540
v n36
* 5 6542
s 6543
+ 6544 1
= 6545 485
imp 6546 89
all 6547
imp 6548 89
+ 490 6543
= 148 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 372 6557
imp 1826 6558
all 6559
all 6560
imp 6561 1845
imp 6562 89
imp 6563 89
imp 472 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 1958
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 372 6580
imp 5607 6581
all 6582
all 6583
imp 6584 89
imp 2896 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
s 6170
= 190 6594
imp 6595 89
all 6596
imp 6597 89
= 2056 6170
imp 6599 89
all 6600
imp 6601 89
imp 6602 2065
imp 6603 89
imp 6604 89
imp 2055 6605
imp 6606 89
imp 6607 2212
imp 6607 89
imp 6609 2261
imp 6610 89
imp 6608 6611
imp 6612 89
imp 372 6613
imp 6598 6614
all 6615
all 6616
imp 6617 89
imp 2032 6618
imp 6619 89
imp 6620 89
imp 2031 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 2996 6635
imp 2981 6636
imp 2639 6637
all 6638
all 6639
all 6640
imp 5607 2309
all 6642
all 6643
imp 6644 89
imp 3059 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 3058 6654
imp 6655 89
imp 6656 89
imp 6641 6657
imp 6658 89
imp 6659 89
imp 2966 6660
imp 6661 89
imp 6662 89
imp 6593 6663
imp 6664 89
= 3088 6594
imp 6666 89
all 6667
imp 6668 89
imp 6669 3513
imp 3414 6670
all 6671
all 6672
all 6673
all 6674
all 6675
all 6676
all 6677
all 6678
all 6679
imp 6665 6680
all 6681
all 6682
all 6683
all 6684
v n37
* 5 6686
s 6687
+ 6688 1
= 6689 485
imp 6690 89
all 6691
imp 6692 89
+ 490 6687
= 148 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
imp 372 6701
imp 1826 6702
all 6703
all 6704
imp 6705 1845
imp 6706 89
imp 6707 89
imp 472 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 1958
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 372 6724
imp 2900 6725
all 6726
all 6727
imp 6728 89
imp 2896 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 3081
imp 6738 89
imp 6739 3524
all 6740
all 6741
all 6742
all 6743
all 6744
spec 3531 2447 3859
spec 6745 1899 6746
spec 6685 2096 6747
spec 6541 2033 6748
spec 6371 3627 6749
spec 6165 2094 6750
spec 5928 2074 6751
mp 5690 6752 3859
spec 5497 2126 6753
spec 5454 1893 6754
spec 5375 2076 6755
spec 5284 1995 6756
spec 5190 1039 6757
spec 5094 536 6758
spec 4996 479 6759
spec 4900 473 6760
spec 4807 305 6761
mp 4730 6762 3859
mp 4725 6763 3859
mp 4721 6764 3859
mp 4698 6765 3859
mp 4629 4671 6766
mp 4450 4624 6767
mp 4445 6768 3859
mp 4418 6769 3859
mp 4387 4394 6770
mp 4355 4383 6771
mp 4351 6772 3859
mp 4204 4347 6773
mp 4180 6774 3859
* 5 4294
s 6776
+ 6777 1
= 6778 485
imp 6779 89
all 6780
imp 6781 89
+ 490 6776
= 148 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 372 6790
imp 4494 6791
all 6792
all 6793
= 3170 4499
imp 6795 89
all 6796
imp 6797 89
+ 4504 473
= 17 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
imp 6806 89
imp 6794 6807
imp 6808 89
imp 6809 89
imp 472 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 2446 6791
all 6819
all 6820
* 305 3150
s 6822
+ 6823 1
s 3419
* 6825 5
s 6826
= 6824 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 6822
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6840 89
imp 6821 6841
imp 6842 89
imp 6843 89
imp 472 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
= 421 2071
imp 6853 89
all 6854
imp 6855 89
= 421 2704
imp 6857 89
all 6858
imp 6859 89
= 190 3098
imp 6861 89
all 6862
imp 6863 89
* 5 4322
s 6865
+ 6866 1
= 6867 485
imp 6868 89
all 6869
imp 6870 89
+ 490 6865
= 148 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6871 6877
imp 6878 89
imp 372 6879
imp 6864 6880
all 6881
all 6882
* 473 3879
s 6884
+ 6885 1
s 1894
* 6887 5
s 6888
= 6886 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 6884
= 17 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
imp 6902 89
imp 6883 6903
imp 6904 89
imp 6905 89
imp 472 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 4092 6880
all 6915
all 6916
imp 6917 4111
imp 6918 89
imp 6919 89
imp 472 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
= 4210 5
imp 6929 89
all 6930
imp 6931 89
imp 6928 6932
imp 6914 6933
imp 3958 6934
imp 6860 6935
= 421 3150
imp 6937 89
all 6938
imp 6939 89
* 5 5290
s 6941
+ 6942 1
= 6943 485
imp 6944 89
all 6945
imp 6946 89
+ 490 6941
= 148 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6947 6953
imp 6954 89
imp 372 6955
imp 3000 6956
all 6957
all 6958
s 2127
* 6960 5
s 6961
= 304 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 148
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
imp 6975 89
imp 6959 6976
imp 6977 89
imp 6978 89
imp 472 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 4058 6956
all 6988
all 6989
= 503 4063
imp 6991 89
all 6992
imp 6993 89
+ 4068 133
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 89
imp 6990 7003
imp 7004 89
imp 7005 89
imp 472 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 129
imp 6987 7015
imp 3963 7016
imp 6940 7017
all 7018
* 17 2447
= 421 3879
imp 7021 89
all 7022
imp 7023 89
= 4221 133
imp 7025 89
all 7026
imp 7027 89
= 190 3996
imp 7029 89
all 7030
imp 7031 89
* 5 5381
s 7033
+ 7034 1
= 7035 485
imp 7036 89
all 7037
imp 7038 89
+ 490 7033
= 148 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7039 7045
imp 7046 89
imp 372 7047
imp 7032 7048
all 7049
all 7050
s 3098
* 7052 5
s 7053
= 304 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 148
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
imp 7067 89
imp 7051 7068
imp 7069 89
imp 7070 89
imp 472 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 535 7048
all 7080
all 7081
imp 7082 571
imp 7083 89
imp 7084 89
imp 472 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 129
imp 7079 7094
imp 7028 7095
imp 7024 7096
all 7097
all 7098
= 421 4294
imp 7100 89
all 7101
imp 7102 89
imp 1826 3992
all 7104
all 7105
imp 7106 1845
imp 7107 89
imp 7108 89
imp 472 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 535 3992
all 7118
all 7119
imp 7120 571
imp 7121 89
imp 7122 89
imp 472 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 129
imp 7117 7132
imp 153 7133
imp 7103 7134
all 7135
all 7136
all 7137
spec 1890 2447 3859
spec 7138 2334 7139
spec 7099 1039 7140
spec 7019 7020 7141
spec 6936 133 7142
= 457 2071
imp 7144 89
all 7145
imp 7146 89
imp 1330 425
imp 4454 7148
imp 129 425
imp 649 7150
all 7151
spec 146 51 3859
spec 7152 456 7153
spec 7149 2447 7154
spec 123 51 3859
mp 4454 7155 7156
mp 7147 7157 3859
mp 6856 7143 7158
= 8 2094
imp 7160 89
all 7161
imp 7162 89
= 59 2071
imp 7164 89
all 7165
imp 7166 89
imp 7167 3639
imp 1337 7168
imp 7163 7169
all 7170
imp 3635 3604
imp 1337 7172
imp 3631 7173
all 7174
+ 2076 133
* 7176 7176
+ 7177 2076
+ 1893 7178
* 7179 7179
+ 7180 1893
+ 2126 7181
* 7182 7182
+ 7183 2126
+ 2074 7184
* 7185 7185
+ 7186 2074
+ 2094 7187
* 7188 7188
+ 7189 2094
s 7190
+ 7191 1
= 7192 3998
imp 7193 89
all 7194
imp 7195 89
+ 4003 7190
= 17 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7196 7202
imp 7203 89
imp 7204 89
imp 3658 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 3958
imp 7175 7214
imp 4734 7215
imp 4266 7216
imp 3596 7217
= 421 2094
imp 7219 89
all 7220
imp 7221 89
= 8 2033
imp 7223 89
all 7224
imp 7225 89
= 59 3150
imp 7227 89
all 7228
imp 7229 89
= 59 3627
imp 7231 89
all 7232
imp 7233 89
imp 7230 7234
imp 1337 7235
imp 7226 7236
all 7237
+ 2126 260
* 7239 7239
+ 7240 2126
+ 2074 7241
* 7242 7242
+ 7243 2074
+ 2094 7244
* 7245 7245
+ 7246 2094
+ 3627 7247
* 7248 7248
+ 7249 3627
s 7250
+ 7251 1
= 7252 2732
imp 7253 89
all 7254
imp 7255 89
+ 2737 7250
= 17 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 7264 89
imp 2713 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 3963
imp 7238 7274
imp 4817 7275
imp 7222 7276
imp 4812 7277
all 7278
= 421 3627
imp 7280 89
all 7281
imp 7282 89
= 8 2096
imp 7284 89
all 7285
imp 7286 89
= 59 3879
imp 7288 89
all 7289
imp 7290 89
= 59 2033
imp 7292 89
all 7293
imp 7294 89
imp 7291 7295
imp 1337 7296
imp 7287 7297
all 7298
+ 2094 2757
* 7300 7300
+ 7301 2094
+ 3627 7302
* 7303 7303
+ 7304 3627
+ 2033 7305
* 7306 7306
+ 7307 2033
s 7308
+ 7309 1
= 7310 4864
imp 7311 89
all 7312
imp 7313 89
+ 4869 7308
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 4925 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
= 503 2126
imp 7332 89
all 7333
imp 7334 89
imp 7331 7335
imp 7299 7336
imp 4910 7337
imp 7283 7338
imp 4905 7339
all 7340
all 7341
= 421 2033
imp 7343 89
all 7344
imp 7345 89
= 8 1899
imp 7347 89
all 7348
imp 7349 89
= 59 4294
imp 7351 89
all 7352
imp 7353 89
= 59 2096
imp 7355 89
all 7356
imp 7357 89
imp 7354 7358
imp 1337 7359
imp 7350 7360
all 7361
+ 2033 2760
* 7363 7363
+ 7364 2033
+ 2096 7365
* 7366 7366
+ 7367 2096
s 7368
+ 7369 1
= 7370 4965
imp 7371 89
all 7372
imp 7373 89
+ 4970 7368
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
imp 7382 89
imp 5021 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 3775
imp 7362 7392
imp 5006 7393
imp 7346 7394
imp 5001 7395
all 7396
all 7397
all 7398
= 421 2096
imp 7400 89
all 7401
imp 7402 89
= 8 2447
imp 7404 89
all 7405
imp 7406 89
= 59 4322
imp 7408 89
all 7409
imp 7410 89
= 59 1899
imp 7412 89
all 7413
imp 7414 89
imp 7411 7415
imp 1337 7416
imp 7407 7417
all 7418
+ 1899 2763
* 7420 7420
+ 7421 1899
s 7422
+ 7423 1
= 7424 5062
imp 7425 89
all 7426
imp 7427 89
+ 5067 7422
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7428 7434
imp 7435 89
imp 7436 89
imp 5119 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 3775
imp 7419 7446
imp 5104 7447
imp 7403 7448
imp 5099 7449
all 7450
all 7451
all 7452
all 7453
= 421 1899
imp 7455 89
all 7456
imp 7457 89
= 8 2071
imp 7459 89
all 7460
imp 7461 89
= 59 5290
imp 7463 89
all 7464
imp 7465 89
= 59 2447
imp 7467 89
all 7468
imp 7469 89
imp 7466 7470
imp 1337 7471
imp 7462 7472
all 7473
= 2768 5157
imp 7475 89
all 7476
imp 7477 89
+ 5162 2766
= 17 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7478 7484
imp 7485 89
imp 7486 89
imp 5215 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 3775
imp 7474 7496
imp 5200 7497
imp 7458 7498
imp 5195 7499
all 7500
all 7501
all 7502
all 7503
all 7504
= 3097 5291
imp 7506 89
all 7507
imp 7508 89
= 8 2704
imp 7510 89
all 7511
imp 7512 89
= 59 5381
imp 7514 89
all 7515
imp 7516 89
imp 7517 3767
imp 1337 7518
imp 7513 7519
all 7520
imp 5310 3133
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 3775
imp 7521 7530
imp 7509 7531
imp 3096 7532
imp 5289 7533
all 7534
all 7535
all 7536
all 7537
all 7538
all 7539
= 3088 5291
imp 7541 89
all 7542
imp 7543 89
= 3097 5382
imp 7545 89
all 7546
imp 7547 89
= 59 3976
imp 7549 89
all 7550
imp 7551 89
imp 7552 3767
imp 1337 7553
imp 3763 7554
all 7555
* 2044 5290
s 7557
= 2340 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 264
= 5381 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7571 3133
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 3775
imp 7556 7580
imp 7548 7581
imp 3096 7582
imp 7544 7583
all 7584
all 7585
all 7586
all 7587
all 7588
all 7589
all 7590
= 3097 5459
imp 7592 89
all 7593
imp 7594 89
= 59 5797
imp 7596 89
all 7597
imp 7598 89
imp 7599 3767
imp 1337 7600
imp 3763 7601
all 7602
* 2044 5381
s 7604
= 2340 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 264
= 3976 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
imp 7618 3133
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 3775
imp 7603 7627
imp 7595 7628
imp 3096 7629
imp 5386 7630
all 7631
all 7632
all 7633
all 7634
all 7635
all 7636
all 7637
all 7638
imp 5884 7639
= 3097 5798
imp 7641 89
all 7642
imp 7643 89
= 59 5503
imp 7645 89
all 7646
imp 7647 89
imp 7648 3767
imp 1337 7649
imp 3763 7650
all 7651
* 2044 3976
s 7653
= 2340 7654
imp 7655 89
all 7656
imp 7657 89
* 1 7654
+ 7659 264
= 5797 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7658 7665
imp 7666 89
imp 7667 3133
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 3775
imp 7652 7676
imp 7644 7677
imp 3096 7678
imp 5463 7679
all 7680
all 7681
all 7682
all 7683
all 7684
all 7685
all 7686
all 7687
imp 6120 7688
all 7689
= 3097 6034
imp 7691 89
all 7692
imp 7693 89
= 59 5696
imp 7695 89
all 7696
imp 7697 89
imp 7698 3767
imp 1337 7699
imp 3763 7700
all 7701
= 5503 3110
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 3108 7707
imp 7708 89
imp 7709 3133
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 3775
imp 7702 7718
imp 7694 7719
imp 3096 7720
imp 5892 7721
all 7722
all 7723
all 7724
all 7725
all 7726
all 7727
all 7728
all 7729
imp 6333 7730
all 7731
all 7732
= 3097 6247
imp 7734 89
all 7735
imp 7736 89
= 59 5933
imp 7738 89
all 7739
imp 7740 89
imp 7741 3767
imp 1337 7742
imp 3763 7743
all 7744
imp 7745 3776
imp 7737 7746
imp 3096 7747
imp 6128 7748
all 7749
all 7750
all 7751
all 7752
all 7753
all 7754
all 7755
all 7756
imp 6518 7757
all 7758
all 7759
all 7760
= 3097 6432
imp 7762 89
all 7763
imp 7764 89
= 59 6170
imp 7766 89
all 7767
imp 7768 89
imp 7769 3767
imp 1337 7770
imp 3763 7771
all 7772
imp 7773 3776
imp 7765 7774
imp 3096 7775
imp 3092 7776
all 7777
all 7778
all 7779
all 7780
all 7781
all 7782
all 7783
all 7784
imp 6665 7785
all 7786
all 7787
all 7788
all 7789
imp 6739 3788
all 7791
all 7792
all 7793
all 7794
all 7795
spec 3795 2447 3859
spec 7796 1899 7797
spec 7790 2096 7798
spec 7761 2033 7799
spec 7733 3627 7800
spec 7690 2094 7801
spec 7640 2074 7802
mp 5690 7803 3859
spec 7591 2126 7804
spec 7540 1893 7805
spec 7505 2076 7806
spec 7454 1995 7807
spec 7399 1039 7808
spec 7342 536 7809
spec 7279 479 7810
spec 7218 473 7811
mp 4730 7812 3859
mp 3619 7813 3859
mp 4725 7814 3859
mp 7171 7815 3859
mp 4721 7816 3859
mp 3918 7159 7817
imp 3476 6791
all 7819
all 7820
imp 7821 4471
imp 7822 89
imp 7823 89
imp 472 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 4494 6880
all 7833
all 7834
= 503 4499
imp 7836 89
all 7837
imp 7838 89
+ 4504 133
= 17 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7839 7845
imp 7846 89
imp 7847 89
imp 7835 7848
imp 7849 89
imp 7850 89
imp 472 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
* 133 3879
s 7860
+ 7861 1
= 7862 6889
imp 7863 89
all 7864
imp 7865 89
+ 6894 7860
= 17 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
imp 7874 89
imp 6883 7875
imp 7876 89
imp 7877 89
imp 472 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7859 7886
imp 661 6956
all 7888
all 7889
imp 7890 679
imp 7891 89
imp 7892 89
imp 472 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 478 6956
all 7902
all 7903
* 133 4294
s 7905
+ 7906 1
= 7907 506
imp 7908 89
all 7909
imp 7910 89
+ 511 7905
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 89
imp 7904 7920
imp 7921 89
imp 7922 89
imp 472 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7901 7931
all 7932
spec 1103 2447 3859
spec 7933 536 7934
spec 7887 17 7935
mp 7832 7936 3859
mp 6852 7818 7937
mp 6818 7938 3859
mp 4200 6775 7939
mp 4175 7940 3859
intro 7941
mp 4185 3859 3859
intro 7943
intro 7944
mp 4187 3859 7945
intro 7946
dne 7947
mp 4185 7942 7948
intro 7949
mp 4180 3859 3859
intro 7951
intro 7952
mp 4187 3859 7953
intro 7954
dne 7955
mp 4180 7950 7956
intro 7957
mp 4188 3859 3859
intro 7959
intro 7960
mp 4190 3859 7961
intro 7962
dne 7963
mp 4188 7958 7964
intro 7965
mp 4175 3859 3859
intro 7967
intro 7968
mp 4190 3859 7969
intro 7970
dne 7971
mp 4175 7966 7972
intro 7973
mp 4191 3859 3859
intro 7975
intro 7976
mp 4193 3859 7977
intro 7978
dne 7979
mp 4191 7974 7980
intro 7981
mp 4170 3859 3859
intro 7983
intro 7984
mp 4193 3859 7985
intro 7986
dne 7987
mp 4170 7982 7988
intro 7989
= 3097 4097
imp 7991 89
all 7992
imp 7993 89
+ 4102 479
= 17 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7994 8000
imp 8001 89
imp 8002 89
imp 6917 8003
imp 8004 89
imp 8005 89
imp 472 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 7835 6807
imp 8015 89
imp 8016 89
imp 472 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
= 4235 305
imp 8026 89
all 8027
imp 8028 89
* 2126 133
= 4215 8030
imp 8031 89
all 8032
imp 8033 89
* 1893 5
= 149 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 4170 8040
imp 8041 89
imp 8042 89
imp 8034 8043
imp 8044 89
imp 8045 89
imp 8029 8046
imp 8047 89
imp 4548 8048
imp 4482 8049
imp 8025 8050
imp 8014 8051
= 3088 4063
imp 8053 89
all 8054
imp 8055 89
+ 4068 536
= 17 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
imp 8064 89
imp 6990 8065
imp 8066 89
imp 8067 89
imp 472 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 4092 6956
all 8077
all 8078
imp 8079 8003
imp 8080 89
imp 8081 89
imp 472 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 4271 473
imp 8091 89
all 8092
imp 8093 89
* 2074 17
= 4246 8095
imp 8096 89
all 8097
imp 8098 89
imp 4220 89
imp 8029 8100
imp 8101 89
imp 8102 89
imp 8099 8103
imp 8104 89
imp 8105 89
imp 8094 8106
imp 8107 89
imp 3506 8108
imp 4524 8109
imp 8090 8110
imp 8076 8111
all 8112
imp 4027 7048
all 8114
all 8115
= 3410 2770
imp 8117 89
all 8118
imp 8119 89
+ 2775 1039
= 17 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8120 8126
imp 8127 89
imp 8128 89
imp 8116 8129
imp 8130 89
imp 8131 89
imp 472 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 4058 7048
all 8141
all 8142
= 2499 4063
imp 8144 89
all 8145
imp 8146 89
+ 4068 305
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 89
imp 8143 8156
imp 8157 89
imp 8158 89
imp 472 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 4497 7848
imp 8168 89
imp 8169 89
imp 472 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
= 4133 479
imp 8179 89
all 8180
imp 8181 89
* 2094 17
= 2147 8183
imp 8184 89
all 8185
imp 8186 89
= 4271 133
imp 8188 89
all 8189
imp 8190 89
= 134 4247
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8191 8196
imp 8197 89
imp 8198 89
imp 8187 8199
imp 8200 89
imp 8201 89
imp 8182 8202
imp 8203 89
imp 8178 8204
imp 4577 8205
imp 8167 8206
imp 8140 8207
all 8208
all 8209
spec 4158 133 3859
spec 8210 17 8211
spec 8113 5 8212
spec 8052 1 8213
mp 6818 8214 3859
mp 7832 8215 3859
mp 4445 8216 3859
mp 3932 8217 3859
mp 4194 7990 8218
intro 8219
mp 4159 3859 3859
intro 8221
intro 8222
mp 4161 3859 8223
intro 8224
dne 8225
mp 4159 8220 8226
intro 8227
mp 3971 3859 3859
intro 8229
intro 8230
mp 4161 3859 8231
intro 8232
dne 8233
mp 3971 8228 8234
intro 8235
mp 4162 3859 3859
intro 8237
intro 8238
mp 4164 3859 8239
intro 8240
dne 8241
mp 4162 8236 8242
intro 8243
mp 3967 3859 3859
intro 8245
intro 8246
mp 4164 3859 8247
intro 8248
dne 8249
mp 3967 8244 8250
intro 8251
* 5 5797
s 8253
+ 8254 1
= 8255 485
imp 8256 89
all 8257
imp 8258 89
+ 490 8253
= 148 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8259 8265
imp 8266 89
imp 372 8267
imp 4776 8268
all 8269
all 8270
= 3170 2732
imp 8272 89
all 8273
imp 8274 89
+ 2737 473
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 8271 8284
imp 8285 89
imp 8286 89
imp 472 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 3975 8268
all 8296
all 8297
= 2499 3998
imp 8299 89
all 8300
imp 8301 89
+ 4003 305
= 17 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8310 89
imp 8298 8311
imp 8312 89
imp 8313 89
imp 472 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 4027 3248
all 8323
all 8324
= 304 2770
imp 8326 89
all 8327
imp 8328 89
+ 2775 148
= 17 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8329 8335
imp 8336 89
imp 8337 89
imp 8325 8338
imp 8339 89
imp 8340 89
imp 472 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
+ 2033 1
= 8350 148
imp 8351 89
all 8352
imp 8353 89
* 2033 17
= 149 8355
imp 8356 89
all 8357
imp 8358 89
= 4123 133
imp 8360 89
all 8361
imp 8362 89
imp 4309 89
imp 8363 8364
imp 8365 89
imp 8366 89
imp 8359 8367
imp 8368 89
imp 8369 89
imp 8354 8370
imp 8371 89
imp 3312 8372
imp 8349 8373
imp 8322 8374
imp 8295 8375
all 8376
all 8377
all 8378
all 8379
imp 8380 89
imp 3967 8381
imp 8382 89
imp 8383 89
imp 3619 8384
imp 8385 89
imp 7213 8386
imp 4734 8387
imp 4266 8388
imp 3596 8389
imp 4859 5519
all 8391
all 8392
= 3170 4864
imp 8394 89
all 8395
imp 8396 89
+ 4869 473
= 17 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8397 8403
imp 8404 89
imp 8405 89
imp 8393 8406
imp 8407 89
imp 8408 89
imp 472 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 4776 5519
all 8418
all 8419
= 2499 2732
imp 8421 89
all 8422
imp 8423 89
+ 2737 305
= 17 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8424 8430
imp 8431 89
imp 8432 89
imp 8420 8433
imp 8434 89
imp 8435 89
imp 472 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
+ 2096 1
= 8445 148
imp 8446 89
all 8447
imp 8448 89
* 2096 17
= 149 8450
imp 8451 89
all 8452
imp 8453 89
= 8350 133
imp 8455 89
all 8456
imp 8457 89
* 2033 5
= 134 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 89
imp 8454 8467
imp 8468 89
imp 8469 89
imp 8449 8470
imp 8471 89
imp 3312 8472
imp 3278 8473
imp 8444 8474
imp 8417 8475
all 8476
all 8477
all 8478
all 8479
imp 8480 89
imp 3619 8481
imp 8482 89
imp 8483 89
imp 4266 8484
imp 8485 89
imp 7273 8486
imp 4817 8487
imp 7222 8488
imp 4812 8489
all 8490
imp 4204 5712
all 8492
all 8493
= 3170 4965
imp 8495 89
all 8496
imp 8497 89
+ 4970 473
= 17 8499
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8498 8504
imp 8505 89
imp 8506 89
imp 8494 8507
imp 8508 89
imp 8509 89
imp 472 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 3201 5712
all 8519
all 8520
imp 8521 3217
imp 8522 89
imp 8523 89
imp 472 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
+ 1899 1
= 8533 148
imp 8534 89
all 8535
imp 8536 89
* 1899 17
= 149 8538
imp 8539 89
all 8540
imp 8541 89
= 8445 133
imp 8543 89
all 8544
imp 8545 89
* 2096 5
= 134 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 8546 8552
imp 8553 89
imp 8554 89
imp 8542 8555
imp 8556 89
imp 8557 89
imp 8537 8558
imp 8559 89
imp 3312 8560
imp 3278 8561
imp 8532 8562
imp 8518 8563
all 8564
all 8565
all 8566
all 8567
imp 8568 89
imp 4266 8569
imp 8570 89
imp 8571 89
imp 7222 8572
imp 8573 89
imp 7331 8574
imp 4910 8575
imp 7283 8576
imp 4905 8577
all 8578
all 8579
imp 3149 5949
all 8581
all 8582
imp 8583 3186
imp 8584 89
imp 8585 89
imp 472 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 3201 5949
all 8595
all 8596
imp 8597 3217
imp 8598 89
imp 8599 89
imp 472 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
+ 2447 1
= 8609 148
imp 8610 89
all 8611
imp 8612 89
* 2447 17
= 149 8614
imp 8615 89
all 8616
imp 8617 89
= 8533 133
imp 8619 89
all 8620
imp 8621 89
* 1899 5
= 134 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8622 8628
imp 8629 89
imp 8630 89
imp 8618 8631
imp 8632 89
imp 8633 89
imp 8613 8634
imp 8635 89
imp 3312 8636
imp 3278 8637
imp 8608 8638
imp 8594 8639
all 8640
all 8641
all 8642
all 8643
imp 8644 89
imp 7222 8645
imp 8646 89
imp 8647 89
imp 7283 8648
imp 8649 89
imp 7391 8650
imp 5006 8651
imp 7346 8652
imp 5001 8653
all 8654
all 8655
all 8656
imp 3149 6186
all 8658
all 8659
imp 8660 3186
imp 8661 89
imp 8662 89
imp 472 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 3201 6186
all 8672
all 8673
imp 8674 3217
imp 8675 89
imp 8676 89
imp 472 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
+ 2071 1
= 8686 148
imp 8687 89
all 8688
imp 8689 89
* 2071 17
= 149 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 3336
imp 8696 89
imp 8697 89
imp 8690 8698
imp 8699 89
imp 3312 8700
imp 3278 8701
imp 8685 8702
imp 8671 8703
all 8704
all 8705
all 8706
all 8707
imp 8708 89
imp 1882 8709
imp 8710 89
imp 8711 89
imp 7346 8712
imp 8713 89
imp 7445 8714
imp 5104 8715
imp 7403 8716
imp 5099 8717
all 8718
all 8719
all 8720
all 8721
imp 3149 6392
all 8723
all 8724
imp 8725 3186
imp 8726 89
imp 8727 89
imp 472 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 3201 6392
all 8737
all 8738
imp 8739 3217
imp 8740 89
imp 8741 89
imp 472 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 3343
imp 8736 8751
all 8752
all 8753
all 8754
all 8755
imp 8756 89
imp 1882 8757
imp 8758 89
imp 8759 89
imp 3145 8760
imp 8761 89
imp 7495 8762
imp 5200 8763
imp 7458 8764
imp 5195 8765
all 8766
all 8767
all 8768
all 8769
all 8770
imp 3149 6558
all 8772
all 8773
imp 8774 3186
imp 8775 89
imp 8776 89
imp 472 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 3201 6558
all 8786
all 8787
imp 8788 3217
imp 8789 89
imp 8790 89
imp 472 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 3343
imp 8785 8800
all 8801
all 8802
all 8803
all 8804
imp 8805 89
imp 1882 8806
imp 8807 89
imp 8808 89
imp 3145 8809
imp 8810 89
imp 7529 8811
imp 7509 8812
imp 3096 8813
imp 5289 8814
all 8815
all 8816
all 8817
all 8818
all 8819
all 8820
imp 3149 6702
all 8822
all 8823
imp 8824 3186
imp 8825 89
imp 8826 89
imp 472 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 3201 6702
all 8836
all 8837
imp 8838 3217
imp 8839 89
imp 8840 89
imp 472 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 3343
imp 8835 8850
all 8851
all 8852
all 8853
all 8854
imp 8855 89
imp 1882 8856
imp 8857 89
imp 8858 89
imp 3145 8859
imp 8860 89
imp 7579 8861
imp 7548 8862
imp 3096 8863
imp 7544 8864
all 8865
all 8866
all 8867
all 8868
all 8869
all 8870
all 8871
= 457 2704
imp 8873 89
all 8874
imp 8875 89
v n38
* 5 8877
s 8878
+ 8879 1
= 8880 485
imp 8881 89
all 8882
imp 8883 89
+ 490 8878
= 148 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 372 8892
imp 3149 8893
all 8894
all 8895
imp 8896 3186
imp 8897 89
imp 8898 89
imp 472 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 3201 8893
all 8908
all 8909
imp 8910 3217
imp 8911 89
imp 8912 89
imp 472 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 3343
imp 8907 8922
all 8923
all 8924
all 8925
all 8926
imp 8927 89
imp 1882 8928
imp 8929 89
imp 8930 89
imp 3145 8931
imp 8932 89
imp 7626 8933
imp 7595 8934
imp 3096 8935
imp 5386 8936
all 8937
all 8938
all 8939
all 8940
all 8941
all 8942
all 8943
all 8944
imp 8876 8945
imp 5884 8946
= 457 3150
imp 8948 89
all 8949
imp 8950 89
v n39
* 5 8952
s 8953
+ 8954 1
= 8955 485
imp 8956 89
all 8957
imp 8958 89
+ 490 8953
= 148 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8959 8965
imp 8966 89
imp 372 8967
imp 3149 8968
all 8969
all 8970
imp 8971 3186
imp 8972 89
imp 8973 89
imp 472 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 3201 8968
all 8983
all 8984
imp 8985 3217
imp 8986 89
imp 8987 89
imp 472 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 3343
imp 8982 8997
all 8998
all 8999
all 9000
all 9001
imp 9002 89
imp 1882 9003
imp 9004 89
imp 9005 89
imp 3145 9006
imp 9007 89
imp 7675 9008
imp 7644 9009
imp 3096 9010
imp 5463 9011
all 9012
all 9013
all 9014
all 9015
all 9016
all 9017
all 9018
all 9019
imp 8951 9020
imp 6120 9021
all 9022
= 457 3879
imp 9024 89
all 9025
imp 9026 89
v n40
* 5 9028
s 9029
+ 9030 1
= 9031 485
imp 9032 89
all 9033
imp 9034 89
+ 490 9029
= 148 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 372 9043
imp 3149 9044
all 9045
all 9046
imp 9047 3186
imp 9048 89
imp 9049 89
imp 472 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 3201 9044
all 9059
all 9060
imp 9061 3217
imp 9062 89
imp 9063 89
imp 472 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 3343
imp 9058 9073
all 9074
all 9075
all 9076
all 9077
imp 9078 89
imp 1882 9079
imp 9080 89
imp 9081 89
imp 3145 9082
imp 9083 89
imp 7717 9084
imp 7694 9085
imp 3096 9086
imp 5892 9087
all 9088
all 9089
all 9090
all 9091
all 9092
all 9093
all 9094
all 9095
imp 9027 9096
imp 6333 9097
all 9098
all 9099
= 457 4294
imp 9101 89
all 9102
imp 9103 89
v n41
* 5 9105
s 9106
+ 9107 1
= 9108 485
imp 9109 89
all 9110
imp 9111 89
+ 490 9106
= 148 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
imp 372 9120
imp 3149 9121
all 9122
all 9123
imp 9124 3186
imp 9125 89
imp 9126 89
imp 472 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 3201 9121
all 9136
all 9137
imp 9138 3217
imp 9139 89
imp 9140 89
imp 472 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 3343
imp 9135 9150
all 9151
all 9152
all 9153
all 9154
imp 9155 89
imp 1882 9156
imp 9157 89
imp 9158 89
imp 3145 9159
imp 9160 89
imp 3141 9161
imp 7737 9162
imp 3096 9163
imp 6128 9164
all 9165
all 9166
all 9167
all 9168
all 9169
all 9170
all 9171
all 9172
imp 9104 9173
imp 6518 9174
all 9175
all 9176
all 9177
= 457 4322
imp 9179 89
all 9180
imp 9181 89
v n42
* 5 9183
s 9184
+ 9185 1
= 9186 485
imp 9187 89
all 9188
imp 9189 89
+ 490 9184
= 148 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
imp 372 9198
imp 3149 9199
all 9200
all 9201
imp 9202 3186
imp 9203 89
imp 9204 89
imp 472 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 3201 9199
all 9214
all 9215
imp 9216 3217
imp 9217 89
imp 9218 89
imp 472 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 3343
imp 9213 9228
all 9229
all 9230
all 9231
all 9232
imp 9233 89
imp 1882 9234
imp 9235 89
imp 9236 89
imp 3145 9237
imp 9238 89
imp 3141 9239
imp 7765 9240
imp 3096 9241
imp 3092 9242
all 9243
all 9244
all 9245
all 9246
all 9247
all 9248
all 9249
all 9250
imp 9182 9251
imp 6665 9252
all 9253
all 9254
all 9255
all 9256
= 457 5290
imp 9258 89
all 9259
imp 9260 89
v n43
* 5 9262
s 9263
+ 9264 1
= 9265 485
imp 9266 89
all 9267
imp 9268 89
+ 490 9263
= 148 9270
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 9269 9275
imp 9276 89
imp 372 9277
imp 3149 9278
all 9279
all 9280
imp 9281 3186
imp 9282 89
imp 9283 89
imp 472 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 3201 9278
all 9293
all 9294
imp 9295 3217
imp 9296 89
imp 9297 89
imp 472 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 3343
imp 9292 9307
all 9308
all 9309
all 9310
all 9311
imp 9312 89
imp 1882 9313
imp 9314 89
imp 9315 89
imp 3145 9316
imp 9317 89
imp 3141 9318
imp 3102 9319
imp 3096 9320
imp 3092 9321
all 9322
all 9323
all 9324
all 9325
all 9326
all 9327
all 9328
all 9329
imp 9261 9330
imp 6739 9331
all 9332
all 9333
all 9334
all 9335
all 9336
spec 3375 2447 3859
spec 9337 1899 9338
spec 9257 2096 9339
spec 9178 2033 9340
spec 9100 3627 9341
spec 9023 2094 9342
spec 8947 2074 9343
mp 5690 9344 3859
mp 7147 9345 3859
spec 8872 2126 9346
spec 8821 1893 9347
spec 8771 2076 9348
spec 8722 1995 9349
spec 8657 1039 9350
spec 8580 536 9351
spec 8491 479 9352
spec 8390 473 9353
mp 4730 9354 3859
mp 3619 9355 3859
mp 4725 9356 3859
mp 4721 9357 3859
mp 4165 8252 9358
mp 3963 3859 9359
intro 9360
gen 9361
mp 3934 3953 9362
intro 9363
dne 9364
mp 3958 3859 9365
intro 9366
gen 9367
mp 3934 3953 9368
intro 9369
dne 9370
mp 3918 3859 9371
intro 9372
gen 9373
mp 3878 3914 9374
intro 9375
dne 9376
mp 3865 3859 9377
intro 9378
gen 9379
mp 3841 3861 9380
intro 9381
dne 9382
intro 9383
intro 9384
intro 9385
intro 9386
intro 9387
intro 9388
intro 9389
intro 9390
intro 9391
intro 9392
gen 9393
gen 9394
gen 9395
gen 9396
gen 9397
gen 9398
gen 9399
gen 9400
gen 9401
gen 9402
gen 9403
gen 9404
gen 9405
gen 9406
gen 9407
gen 9408
gen 9409
intro 9410
s 2334
+ 9412 1
= 9413 2127
imp 9414 89
all 9415
imp 9416 89
= 8 2039
imp 9418 89
all 9419
imp 9420 89
imp 9421 3769
all 9422
s 2044
* 9424 2126
s 9425
= 2340 9426
imp 9427 89
all 9428
imp 9429 89
* 1 9426
+ 9431 264
= 2074 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9430 9437
imp 9438 89
imp 9439 3133
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 3775
imp 9423 9448
imp 3102 9449
imp 3096 9450
imp 9417 9451
all 9452
all 9453
all 9454
all 9455
all 9456
all 9457
all 9458
imp 3787 9459
all 9460
= 421 1894
imp 9462 89
all 9463
imp 9464 89
= 3097 2127
imp 9466 89
all 9467
imp 9468 89
imp 3639 3767
imp 1337 9470
imp 1353 9471
all 9472
* 51 1893
s 9474
= 2340 9475
imp 9476 89
all 9477
imp 9478 89
* 1 9475
+ 9480 264
= 2126 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9479 9486
imp 9487 89
imp 9488 3133
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 3775
imp 9473 9497
imp 9469 9498
imp 3096 9499
imp 9465 9500
all 9501
all 9502
all 9503
all 9504
all 9505
all 9506
all 9507
ind 3787
imp 3476 2463
all 9510
all 9511
= 304 3481
imp 9513 89
all 9514
imp 9515 89
+ 3486 148
= 17 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9516 9522
imp 9523 89
imp 9524 89
imp 9512 9525
imp 9526 89
imp 9527 89
imp 472 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
+ 148 276
* 9537 9537
+ 9538 148
+ 305 9539
* 9540 9540
+ 9541 305
+ 473 9542
* 9543 9543
+ 9544 473
+ 479 9545
* 9546 9546
+ 9547 479
+ 536 1944
* 9549 9549
+ 9550 536
+ 51 9551
* 9552 9552
+ 9553 51
+ 1 9554
* 9555 9555
+ 9556 1
= 9548 9557
imp 9558 89
imp 1938 9559
imp 9560 89
imp 9561 89
imp 9536 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
= 1995 278
imp 1826 3895
all 9571
all 9572
imp 9573 1845
imp 9574 89
imp 9575 89
imp 472 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 1958
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 372 9592
imp 2038 9593
all 9594
all 9595
imp 9596 89
imp 9570 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
* 51 1995
s 9606
= 3410 9607
imp 9608 89
all 9609
imp 9610 89
* 1 9607
+ 9612 1039
= 2076 9613
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9611 9618
imp 9619 89
= 503 2094
imp 9621 89
all 9622
imp 9623 89
* 326 2126
s 9625
= 190 9626
imp 9627 89
all 9628
imp 9629 89
* 1 9626
+ 9631 17
= 2074 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9630 9637
imp 9638 89
* 2015 2126
s 9640
= 7 9641
imp 9642 89
all 9643
imp 9644 89
* 1 9641
+ 9646 5
= 2074 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9645 9652
imp 9653 89
= 190 4813
imp 9655 89
all 9656
imp 9657 89
= 2056 2704
imp 9659 89
all 9660
imp 9661 89
imp 9662 2065
imp 9663 89
imp 9664 89
imp 2055 9665
imp 9666 89
imp 9667 2212
imp 9667 89
imp 9669 2261
imp 9670 89
imp 9668 9671
imp 9672 89
imp 372 9673
imp 9658 9674
all 9675
all 9676
imp 9677 89
imp 2032 9678
imp 9679 89
imp 9680 89
imp 2031 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9654 9695
imp 9639 9696
imp 9624 9697
all 9698
all 9699
all 9700
* 1894 1995
s 9702
= 3088 9703
imp 9704 89
all 9705
imp 9706 89
* 1 9703
+ 9708 536
= 2076 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9707 9714
imp 9715 89
= 1039 278
imp 2038 2309
all 9718
all 9719
imp 9720 89
imp 9717 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9716 9730
imp 9731 89
imp 9732 89
imp 9701 9733
imp 9734 89
imp 9735 89
imp 9620 9736
imp 9737 89
imp 9738 89
imp 9605 9739
imp 9740 89
= 2076 278
imp 1826 6791
all 9743
all 9744
imp 9745 1845
imp 9746 89
imp 9747 89
imp 472 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 1958
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 372 9764
imp 2553 9765
all 9766
all 9767
imp 9768 89
imp 9742 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
* 51 2076
s 9778
= 3954 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 1995
= 1893 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
= 503 3627
imp 9793 89
all 9794
imp 9795 89
* 326 2074
s 9797
= 190 9798
imp 9799 89
all 9800
imp 9801 89
* 1 9798
+ 9803 17
= 2094 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9802 9809
imp 9810 89
* 2015 2074
s 9812
= 7 9813
imp 9814 89
all 9815
imp 9816 89
* 1 9813
+ 9818 5
= 2094 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9817 9824
imp 9825 89
= 190 4906
imp 9827 89
all 9828
imp 9829 89
= 2056 3150
imp 9831 89
all 9832
imp 9833 89
imp 9834 2065
imp 9835 89
imp 9836 89
imp 2055 9837
imp 9838 89
imp 9839 2212
imp 9839 89
imp 9841 2261
imp 9842 89
imp 9840 9843
imp 9844 89
imp 372 9845
imp 9830 9846
all 9847
all 9848
imp 9849 89
imp 2032 9850
imp 9851 89
imp 9852 89
imp 2031 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9826 9867
imp 9811 9868
imp 9796 9869
all 9870
all 9871
all 9872
* 2127 2076
s 9874
= 3410 9875
imp 9876 89
all 9877
imp 9878 89
* 1 9875
+ 9880 1039
= 1893 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
imp 9879 9886
imp 9887 89
imp 2553 2309
all 9889
all 9890
imp 9891 89
imp 9570 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9888 9901
imp 9902 89
imp 9903 89
imp 9873 9904
imp 9905 89
imp 9906 89
imp 9792 9907
imp 9908 89
imp 9909 89
imp 9777 9910
imp 9911 89
= 3088 3098
imp 9913 89
all 9914
imp 9915 89
* 51 2126
s 9917
= 2340 9918
imp 9919 89
all 9920
imp 9921 89
* 1 9918
+ 9923 264
= 2074 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9922 9929
imp 9930 89
imp 9931 4537
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
* 5 2071
s 9940
+ 9941 1
= 9942 485
imp 9943 89
all 9944
imp 9945 89
+ 490 9940
= 148 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 372 9954
imp 4494 9955
all 9956
all 9957
imp 9958 4513
imp 9959 89
imp 9960 89
imp 472 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
+ 1039 1944
* 9970 9970
+ 9971 1039
+ 51 9972
* 9973 9973
+ 9974 51
+ 1 9975
* 9976 9976
+ 9977 1
= 17 9978
imp 9979 89
imp 1938 9980
imp 9981 89
imp 9982 89
imp 9969 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9939 9991
imp 9916 9992
imp 9912 9993
= 1893 278
= 190 4726
imp 9996 89
all 9997
imp 9998 89
imp 1826 6880
all 10000
all 10001
imp 10002 1845
imp 10003 89
imp 10004 89
imp 472 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 1958
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 372 10021
imp 9999 10022
all 10023
all 10024
imp 10025 89
imp 9995 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
= 3959 9475
imp 10035 89
all 10036
imp 10037 89
+ 9480 2076
= 2126 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10038 10044
imp 10045 89
= 503 2033
imp 10047 89
all 10048
imp 10049 89
* 326 2094
s 10051
= 190 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 17
= 3627 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
* 2015 2094
s 10066
= 7 10067
imp 10068 89
all 10069
imp 10070 89
* 1 10067
+ 10072 5
= 3627 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10071 10078
imp 10079 89
= 2056 3879
imp 10081 89
all 10082
imp 10083 89
imp 10084 2065
imp 10085 89
imp 10086 89
imp 2055 10087
imp 10088 89
imp 10089 2212
imp 10089 89
imp 10091 2261
imp 10092 89
imp 10090 10093
imp 10094 89
imp 372 10095
imp 5502 10096
all 10097
all 10098
imp 10099 89
imp 2032 10100
imp 10101 89
imp 10102 89
imp 2031 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10080 10117
imp 10065 10118
imp 10050 10119
all 10120
all 10121
all 10122
* 3098 1893
s 10124
= 3954 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 1995
= 2126 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
imp 9999 2309
all 10139
all 10140
imp 10141 89
imp 9742 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10138 10151
imp 10152 89
imp 10153 89
imp 10123 10154
imp 10155 89
imp 10156 89
imp 10046 10157
imp 10158 89
imp 10159 89
imp 10034 10160
imp 10161 89
* 51 2074
s 10163
= 2340 10164
imp 10165 89
all 10166
imp 10167 89
* 1 10164
+ 10169 264
= 2094 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 10168 10175
imp 10176 89
imp 10177 679
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 1826 3812
all 10186
all 10187
imp 10188 1845
imp 10189 89
imp 10190 89
imp 472 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 1958
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10185 10207
imp 3000 10208
imp 10162 10209
all 10210
= 2126 278
= 190 3592
imp 10213 89
all 10214
imp 10215 89
imp 1826 6956
all 10217
all 10218
imp 10219 1845
imp 10220 89
imp 10221 89
imp 472 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 1958
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 372 10238
imp 10216 10239
all 10240
all 10241
imp 10242 89
imp 10212 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
= 4221 9918
imp 10252 89
all 10253
imp 10254 89
+ 9923 1893
= 2074 10256
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10255 10261
imp 10262 89
= 503 2096
imp 10264 89
all 10265
imp 10266 89
* 326 3627
s 10268
= 190 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 17
= 2033 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
* 2015 3627
s 10283
= 7 10284
imp 10285 89
all 10286
imp 10287 89
* 1 10284
+ 10289 5
= 2033 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10288 10295
imp 10296 89
= 2056 4294
imp 10298 89
all 10299
imp 10300 89
imp 10301 2065
imp 10302 89
imp 10303 89
imp 2055 10304
imp 10305 89
imp 10306 2212
imp 10306 89
imp 10308 2261
imp 10309 89
imp 10307 10310
imp 10311 89
imp 372 10312
imp 5695 10313
all 10314
all 10315
imp 10316 89
imp 2032 10317
imp 10318 89
imp 10319 89
imp 2031 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10297 10334
imp 10282 10335
imp 10267 10336
all 10337
all 10338
all 10339
* 2095 2126
s 10341
= 503 10342
imp 10343 89
all 10344
imp 10345 89
* 1 10342
+ 10347 133
= 2074 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10346 10353
imp 10354 89
imp 10216 2309
all 10356
all 10357
imp 10358 89
imp 2032 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10355 10368
imp 10369 89
imp 10370 89
imp 10340 10371
imp 10372 89
imp 10373 89
imp 10263 10374
imp 10375 89
imp 10376 89
imp 10251 10377
imp 10378 89
* 51 2094
s 10380
= 2340 10381
imp 10382 89
all 10383
imp 10384 89
* 1 10381
+ 10386 264
= 3627 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
imp 10394 679
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 1826 3166
all 10403
all 10404
imp 10405 1845
imp 10406 89
imp 10407 89
imp 472 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 1958
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10402 10424
imp 7032 10425
imp 10379 10426
all 10427
all 10428
= 190 2072
imp 10430 89
all 10431
imp 10432 89
imp 1826 7048
all 10434
all 10435
imp 10436 1845
imp 10437 89
imp 10438 89
imp 472 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 1958
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 372 10455
imp 10433 10456
all 10457
all 10458
imp 10459 89
imp 1892 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
= 304 10164
imp 10469 89
all 10470
imp 10471 89
+ 10169 148
= 2094 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10472 10478
imp 10479 89
= 503 1899
imp 10481 89
all 10482
imp 10483 89
* 326 2033
s 10485
= 190 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 17
= 2096 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
* 2015 2033
s 10500
= 7 10501
imp 10502 89
all 10503
imp 10504 89
* 1 10501
+ 10506 5
= 2096 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10505 10512
imp 10513 89
= 2056 4322
imp 10515 89
all 10516
imp 10517 89
imp 10518 2065
imp 10519 89
imp 10520 89
imp 2055 10521
imp 10522 89
imp 10523 2212
imp 10523 89
imp 10525 2261
imp 10526 89
imp 10524 10527
imp 10528 89
imp 372 10529
imp 5932 10530
all 10531
all 10532
imp 10533 89
imp 2032 10534
imp 10535 89
imp 10536 89
imp 2031 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10514 10551
imp 10499 10552
imp 10484 10553
all 10554
all 10555
all 10556
* 3996 2074
s 10558
= 503 10559
imp 10560 89
all 10561
imp 10562 89
* 1 10559
+ 10564 133
= 2094 10565
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10563 10570
imp 10571 89
imp 10433 2309
all 10573
all 10574
imp 10575 89
imp 2032 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10572 10585
imp 10586 89
imp 10587 89
imp 10557 10588
imp 10589 89
imp 10590 89
imp 10480 10591
imp 10592 89
imp 10593 89
imp 10468 10594
imp 10595 89
* 51 3627
s 10597
= 2340 10598
imp 10599 89
all 10600
imp 10601 89
* 1 10598
+ 10603 264
= 2033 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10602 10609
imp 10610 89
imp 10611 679
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 9592
imp 2038 10620
imp 10596 10621
all 10622
all 10623
all 10624
imp 7117 1958
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 372 10633
imp 9658 10634
all 10635
all 10636
imp 10637 89
imp 1892 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
= 3627 1987
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 1985 10651
imp 10652 89
= 503 2447
imp 10654 89
all 10655
imp 10656 89
= 1899 2007
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 2005 10662
imp 10663 89
= 1899 2023
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 2021 10669
imp 10670 89
= 2056 5290
imp 10672 89
all 10673
imp 10674 89
imp 10675 2065
imp 10676 89
imp 10677 89
imp 2055 10678
imp 10679 89
imp 10680 2212
imp 10680 89
imp 10682 2261
imp 10683 89
imp 10681 10684
imp 10685 89
imp 372 10686
imp 6169 10687
all 10688
all 10689
imp 10690 89
imp 2032 10691
imp 10692 89
imp 10693 89
imp 2031 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10671 10708
imp 10664 10709
imp 10657 10710
all 10711
all 10712
all 10713
* 2034 305
s 10715
= 503 10716
imp 10717 89
all 10718
imp 10719 89
* 1 10716
+ 10721 133
= 3627 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10720 10727
imp 10728 89
imp 9658 2309
all 10730
all 10731
imp 10732 89
imp 2032 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10729 10742
imp 10743 89
imp 10744 89
imp 10714 10745
imp 10746 89
imp 10747 89
imp 10653 10748
imp 10749 89
imp 10750 89
imp 10646 10751
imp 10752 89
= 2096 2348
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 2346 10758
imp 10759 89
imp 10760 679
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 9764
imp 2553 10769
imp 10753 10770
all 10771
all 10772
all 10773
all 10774
imp 1826 8268
all 10776
all 10777
imp 10778 1845
imp 10779 89
imp 10780 89
imp 472 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 1958
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 372 10797
imp 9830 10798
all 10799
all 10800
imp 10801 89
imp 1892 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
= 503 2071
imp 10811 89
all 10812
imp 10813 89
= 2056 5381
imp 10815 89
all 10816
imp 10817 89
imp 10818 2065
imp 10819 89
imp 10820 89
imp 2055 10821
imp 10822 89
imp 10823 2212
imp 10823 89
imp 10825 2261
imp 10826 89
imp 10824 10827
imp 10828 89
imp 372 10829
imp 6375 10830
all 10831
all 10832
imp 10833 89
imp 2032 10834
imp 10835 89
imp 10836 89
imp 2031 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 2030 10851
imp 2014 10852
imp 10814 10853
all 10854
all 10855
all 10856
* 2549 305
s 10858
= 503 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 133
= 473 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
imp 9830 2309
all 10873
all 10874
imp 10875 89
imp 2032 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10872 10885
imp 10886 89
imp 10887 89
imp 10857 10888
imp 10889 89
imp 10890 89
imp 1994 10891
imp 10892 89
imp 10893 89
imp 10810 10894
imp 10895 89
imp 2363 10021
imp 9999 10897
imp 10896 10898
all 10899
all 10900
all 10901
all 10902
all 10903
imp 1892 5546
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 2030 5644
imp 2014 10913
imp 1999 10914
all 10915
all 10916
all 10917
imp 2032 5670
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 2308 10927
imp 10928 89
imp 10929 89
imp 10918 10930
imp 10931 89
imp 10932 89
imp 1994 10933
imp 10934 89
imp 10935 89
imp 10912 10936
imp 10937 89
imp 2363 10238
imp 10216 10939
imp 10938 10940
all 10941
all 10942
all 10943
all 10944
all 10945
all 10946
imp 1898 5735
all 10948
all 10949
imp 10950 89
imp 1892 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 2331
imp 10960 89
imp 2363 10455
imp 2338 10962
imp 10961 10963
all 10964
all 10965
all 10966
all 10967
all 10968
all 10969
all 10970
spec 2412 2126 3859
spec 10971 1893 10972
spec 10947 2076 10973
spec 10904 1995 10974
spec 10775 1039 10975
spec 10625 536 10976
spec 10429 479 10977
spec 10211 473 10978
spec 9994 2239 10979
mp 9741 10980 3859
mp 9469 10981 3859
mp 9496 10982 3859
= 2499 473
imp 10984 89
all 10985
imp 10986 89
= 479 1
= 473 51
= 305 536
= 148 0
= 133 51
imp 10992 1704
imp 10993 89
imp 10994 89
imp 10991 10995
imp 10996 89
imp 10997 89
imp 10990 10998
imp 10999 89
imp 11000 89
imp 10989 11001
imp 11002 89
imp 11003 89
imp 10988 11004
imp 11005 89
= 7 479
imp 11007 89
all 11008
imp 11009 89
= 1 305
refl 148
law 11012
subst 11011 148 0 3859 11013
= 1 473
refl 305
law 11016
subst 11015 305 536 3859 11017
subst 425 536 305 11018 3859
subst 11010 0 148 11014 11019
intro 11020
mp 1380 3859 3859
intro 11022
intro 11023
mp 10993 3859 11024
intro 11025
dne 11026
mp 1380 11021 11027
intro 11028
mp 10992 3859 3859
intro 11030
intro 11031
mp 10993 3859 11032
intro 11033
dne 11034
mp 10992 11029 11035
intro 11036
mp 10994 3859 3859
intro 11038
intro 11039
mp 10996 3859 11040
intro 11041
dne 11042
mp 10994 11037 11043
intro 11044
mp 10991 3859 3859
intro 11046
intro 11047
mp 10996 3859 11048
intro 11049
dne 11050
mp 10991 11045 11051
intro 11052
mp 10997 3859 3859
intro 11054
intro 11055
mp 10999 3859 11056
intro 11057
dne 11058
mp 10997 11053 11059
intro 11060
mp 10990 3859 3859
intro 11062
intro 11063
mp 10999 3859 11064
intro 11065
dne 11066
mp 10990 11061 11067
intro 11068
mp 11000 3859 3859
intro 11070
intro 11071
mp 11002 3859 11072
intro 11073
dne 11074
mp 11000 11069 11075
intro 11076
mp 10989 3859 3859
intro 11078
intro 11079
mp 11002 3859 11080
intro 11081
dne 11082
mp 10989 11077 11083
intro 11084
mp 11003 3859 3859
intro 11086
intro 11087
mp 11005 3859 11088
intro 11089
dne 11090
mp 11003 11085 11091
intro 11092
mp 10988 3859 3859
intro 11094
intro 11095
mp 11005 3859 11096
intro 11097
dne 11098
mp 10988 11093 11099
intro 11100
= 9545 9554
imp 11102 89
imp 10988 11103
imp 11104 89
= 9542 9551
imp 11106 89
imp 10989 11107
imp 11108 89
= 9539 1944
imp 11110 89
imp 10990 11111
imp 11112 89
= 276 1941
imp 11114 89
imp 10991 11115
imp 11116 89
mp 1380 11030 3859
intro 11118
intro 11119
mp 1380 11120 11027
intro 11121
mp 10992 11122 11035
intro 11123
* 421 421
+ 11125 51
= 260 11126
= 148 51
= 133 1
imp 11129 89
imp 11128 11130
imp 11131 89
imp 11127 11132
= 3437 278
= 305 5
= 148 1
imp 11136 89
imp 11135 11137
imp 11138 89
imp 11134 11139
all 11140
+ 473 17
* 11142 11142
+ 11143 473
= 11144 278
= 473 5
imp 11146 288
imp 11147 89
imp 11145 11148
all 11149
all 11150
spec 294 133 3859
spec 11151 17 11152
spec 11141 51 11153
spec 11133 0 11154
mp 11114 11155 3859
mp 10994 11124 11156
mp 10994 11046 11157
intro 11158
intro 11159
mp 11114 3859 3859
intro 11161
intro 11162
mp 11116 3859 11163
intro 11164
dne 11165
mp 11114 11160 11166
intro 11167
mp 11116 3859 11048
intro 11169
dne 11170
mp 10991 11168 11171
intro 11172
* 2 2
+ 11174 0
= 2757 11175
= 305 0
= 260 1
imp 11178 89
imp 11177 11179
imp 11180 89
imp 11176 11181
= 3440 278
= 3437 1
imp 11184 89
imp 11146 11185
imp 11186 89
imp 11183 11187
all 11188
+ 479 17
* 11190 11190
+ 11191 479
= 11192 278
= 479 5
imp 11194 288
imp 11195 89
imp 11193 11196
all 11197
all 11198
spec 294 148 3859
spec 11199 276 11200
spec 11189 0 11201
spec 11182 1941 11202
mp 11110 11203 3859
mp 11117 11173 11204
mp 10997 11062 11205
intro 11206
intro 11207
mp 11110 3859 3859
intro 11209
intro 11210
mp 11112 3859 11211
intro 11212
dne 11213
mp 11110 11208 11214
intro 11215
mp 11112 3859 11064
intro 11217
dne 11218
mp 10990 11216 11219
intro 11220
* 3323 3323
+ 11222 1039
= 2760 11223
= 473 1039
= 2757 1
imp 11226 89
imp 11225 11227
imp 11228 89
imp 11224 11229
= 3443 278
= 3440 1
imp 11232 89
imp 11194 11233
imp 11234 89
imp 11231 11235
all 11236
+ 536 17
* 11238 11238
+ 11239 536
= 11240 278
= 536 5
imp 11242 288
imp 11243 89
imp 11241 11244
all 11245
all 11246
spec 294 305 3859
spec 11247 9539 11248
spec 11237 536 11249
spec 11230 1944 11250
mp 11106 11251 3859
mp 11113 11221 11252
mp 11000 11078 11253
intro 11254
intro 11255
mp 11106 3859 3859
intro 11257
intro 11258
mp 11108 3859 11259
intro 11260
dne 11261
mp 11106 11256 11262
intro 11263
mp 11108 3859 11080
intro 11265
dne 11266
mp 10989 11264 11267
intro 11268
= 2763 11126
= 479 51
= 2760 1
imp 11272 89
imp 11271 11273
imp 11274 89
imp 11270 11275
= 3446 278
= 3443 1
imp 11278 89
imp 11242 11279
imp 11280 89
imp 11277 11281
all 11282
* 2145 2145
+ 11284 1039
= 11285 278
= 1039 5
imp 11287 288
imp 11288 89
imp 11286 11289
all 11290
all 11291
spec 294 473 3859
spec 11292 9542 11293
spec 11283 51 11294
spec 11276 9551 11295
mp 11102 11296 3859
mp 11109 11269 11297
mp 11003 11094 11298
intro 11299
intro 11300
mp 11102 3859 3859
intro 11302
intro 11303
mp 11104 3859 11304
intro 11305
dne 11306
mp 11102 11301 11307
intro 11308
mp 11104 3859 11096
intro 11310
dne 11311
mp 10988 11309 11312
intro 11313
= 2766 278
= 2763 1
imp 11316 89
imp 11242 11317
imp 11318 89
imp 11315 11319
= 3449 278
= 3446 1
imp 11322 89
imp 11287 11323
imp 11324 89
imp 11321 11325
all 11326
* 4890 4890
+ 11328 1995
= 11329 278
= 1995 5
imp 11331 288
imp 11332 89
imp 11330 11333
all 11334
all 11335
spec 294 479 3859
spec 11336 9545 11337
spec 11327 1 11338
spec 11320 9554 11339
mp 9558 11340 3859
mp 11105 11314 11341
mp 11006 11101 11342
intro 11343
mp 9558 3859 3859
intro 11345
intro 11346
mp 9560 3859 11347
intro 11348
dne 11349
mp 9558 11344 11350
intro 11351
mp 1938 3859 3859
intro 11353
intro 11354
mp 9560 3859 11355
intro 11356
dne 11357
mp 1938 11352 11358
intro 11359
mp 9561 3859 3859
intro 11361
intro 11362
mp 9563 3859 11363
intro 11364
dne 11365
mp 9561 11360 11366
intro 11367
mp 9536 3859 3859
intro 11369
intro 11370
mp 9563 3859 11371
intro 11372
dne 11373
mp 9536 11368 11374
intro 11375
mp 9564 11376 3859
mp 10987 3859 11377
intro 11378
gen 11379
mp 9566 3859 11380
intro 11381
dne 11382
mp 3398 3859 11383
intro 11384
gen 11385
mp 9569 10983 11386
intro 11387
dne 11388
intro 11389
intro 11390
intro 11391
intro 11392
intro 11393
gen 11394
gen 11395
gen 11396
gen 11397
gen 11398
gen 11399
gen 11400
mp 9508 9509 11401
= 457 2334
imp 11403 89
all 11404
imp 11405 89
= 59 2039
imp 11407 89
all 11408
imp 11409 89
= 1 2334
imp 1319 11411
imp 11410 11412
all 11413
imp 11414 89
imp 11406 11415
imp 11416 89
* 2334 1
= 11418 2074
imp 11419 89
all 11420
imp 11421 89
= 11418 479
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11422 11427
imp 11428 89
imp 11429 89
imp 11417 11430
imp 11431 89
* 3592 1893
= 11433 1899
= 2730 5250
imp 11435 89
all 11436
imp 11437 89
+ 5255 2728
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11438 11444
imp 11445 89
imp 11446 89
imp 5310 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 5310 2784
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
+ 2074 2126
* 11464 11464
+ 11465 2074
+ 2094 11466
* 11467 11467
+ 11468 2094
+ 3627 11469
* 11470 11470
+ 11471 3627
+ 2033 11472
* 11473 11473
+ 11474 2033
+ 2096 11475
* 11476 11476
+ 11477 2096
= 11478 2163
imp 11479 89
imp 11463 11480
imp 11481 89
imp 11482 89
imp 11455 11483
imp 11484 89
imp 11485 89
imp 11434 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11432 11527
imp 11432 89
* 4661 4661
+ 11530 479
+ 536 11531
* 11532 11532
+ 11533 536
+ 1039 11534
* 11535 11535
+ 11536 1039
+ 1995 11537
* 11538 11538
+ 11539 1995
+ 2076 11540
* 11541 11541
+ 11542 2076
= 11543 2239
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 3141 11563
imp 11564 89
imp 11529 11565
imp 11566 89
imp 11528 11567
imp 11568 89
= 421 536
imp 11570 89
all 11571
imp 11572 89
= 8 1995
imp 11574 89
all 11575
imp 11576 89
= 59 1039
imp 11578 89
all 11579
imp 11580 89
imp 7234 11581
imp 1337 11582
imp 11577 11583
all 11584
+ 305 133
* 11586 11586
+ 11587 305
+ 473 11588
* 11589 11589
+ 11590 473
+ 479 11591
* 11592 11592
+ 11593 479
+ 536 11594
* 11595 11595
+ 11596 536
+ 1039 11597
* 11598 11598
+ 11599 1039
s 11600
+ 11601 1
= 11602 3172
imp 11603 89
all 11604
imp 11605 89
+ 3177 11600
= 17 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11606 11612
imp 11613 89
imp 11614 89
imp 3434 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 3398
imp 11585 11624
imp 3418 11625
imp 11573 11626
imp 3414 11627
= 3954 2095
imp 11629 89
all 11630
imp 11631 89
= 421 1039
imp 11633 89
all 11634
imp 11635 89
= 3410 3996
imp 11637 89
all 11638
imp 11639 89
= 8 2076
imp 11641 89
all 11642
imp 11643 89
= 59 1995
imp 11645 89
all 11646
imp 11647 89
imp 7295 11648
imp 1337 11649
imp 11644 11650
all 11651
* 1894 2094
s 11653
= 2340 11654
imp 11655 89
all 11656
imp 11657 89
* 1 11654
+ 11659 264
= 3627 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11658 11665
imp 11666 89
+ 479 260
* 11668 11668
+ 11669 479
+ 536 11670
* 11671 11671
+ 11672 536
+ 1039 11673
* 11674 11674
+ 11675 1039
+ 1995 11676
* 11677 11677
+ 11678 1995
s 11679
+ 11680 1
= 11681 3481
imp 11682 89
all 11683
imp 11684 89
+ 3486 11679
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 11693 89
imp 11667 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 10987
imp 11652 11703
imp 11640 11704
imp 11636 11705
imp 11632 11706
all 11707
= 3959 3996
imp 11709 89
all 11710
imp 11711 89
= 421 1995
imp 11713 89
all 11714
imp 11715 89
= 3954 2034
imp 11717 89
all 11718
imp 11719 89
= 8 1893
imp 11721 89
all 11722
imp 11723 89
= 59 2076
imp 11725 89
all 11726
imp 11727 89
imp 7358 11728
imp 1337 11729
imp 11724 11730
all 11731
* 2127 3627
s 11733
= 2340 11734
imp 11735 89
all 11736
imp 11737 89
* 1 11734
+ 11739 264
= 2033 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11738 11745
imp 11746 89
+ 1039 2757
* 11748 11748
+ 11749 1039
+ 1995 11750
* 11751 11751
+ 11752 1995
+ 2076 11753
* 11754 11754
+ 11755 2076
s 11756
+ 11757 1
= 11758 4499
imp 11759 89
all 11760
imp 11761 89
+ 4504 11756
= 17 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11762 11768
imp 11769 89
imp 11770 89
imp 11747 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
= 503 479
imp 11780 89
all 11781
imp 11782 89
imp 11779 11783
imp 11732 11784
imp 11720 11785
imp 11716 11786
imp 11712 11787
all 11788
all 11789
= 4221 2034
imp 11791 89
all 11792
imp 11793 89
= 3959 2549
imp 11795 89
all 11796
imp 11797 89
= 8 2126
imp 11799 89
all 11800
imp 11801 89
= 59 1893
imp 11803 89
all 11804
imp 11805 89
imp 7415 11806
imp 1337 11807
imp 11802 11808
all 11809
* 3098 2033
s 11811
= 2340 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 264
= 2096 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
+ 2076 2760
* 11826 11826
+ 11827 2076
+ 1893 11828
* 11829 11829
+ 11830 1893
s 11831
+ 11832 1
= 11833 4097
imp 11834 89
all 11835
imp 11836 89
+ 4102 11831
= 17 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11837 11843
imp 11844 89
imp 11845 89
imp 11825 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 3775
imp 11810 11855
imp 11798 11856
imp 3971 11857
imp 11794 11858
all 11859
all 11860
all 11861
= 4252 2549
imp 11863 89
all 11864
imp 11865 89
= 4221 4726
imp 11867 89
all 11868
imp 11869 89
= 8 2074
imp 11871 89
all 11872
imp 11873 89
= 59 2126
imp 11875 89
all 11876
imp 11877 89
imp 7470 11878
imp 1337 11879
imp 11874 11880
all 11881
= 2340 2098
imp 11883 89
all 11884
imp 11885 89
+ 2103 264
= 1899 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
+ 2126 2763
* 11895 11895
+ 11896 2126
s 11897
+ 11898 1
= 11899 4063
imp 11900 89
all 11901
imp 11902 89
+ 4068 11897
= 17 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11903 11909
imp 11910 89
imp 11911 89
imp 11894 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 3775
imp 11882 11921
imp 11870 11922
imp 3967 11923
imp 11866 11924
all 11925
all 11926
all 11927
all 11928
imp 4713 2784
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 3775
imp 7171 11938
imp 4725 11939
imp 3619 11940
imp 4730 11941
all 11942
all 11943
all 11944
all 11945
all 11946
= 3097 2072
imp 11948 89
all 11949
imp 11950 89
imp 3635 3767
imp 1337 11952
imp 3631 11953
all 11954
imp 3658 3133
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 3775
imp 11955 11964
imp 11951 11965
imp 3096 11966
imp 3596 11967
all 11968
all 11969
all 11970
all 11971
all 11972
all 11973
spec 11974 473 3859
spec 11947 305 11975
spec 11929 148 11976
spec 11862 133 11977
spec 11790 17 11978
spec 11708 5 11979
spec 11628 1 11980
= 4235 2127
imp 11982 89
all 11983
imp 11984 89
= 3088 2126
imp 11986 89
all 11987
imp 11988 89
= 3410 2074
imp 11990 89
all 11991
imp 11992 89
= 4271 5
imp 11994 89
all 11995
imp 11996 89
= 3410 5
imp 11998 89
all 11999
imp 12000 89
imp 11997 12001
imp 11993 12002
= 3954 17
imp 12004 89
all 12005
imp 12006 89
= 3954 5
imp 12008 89
all 12009
imp 12010 89
imp 129 12011
imp 12007 12012
all 12013
spec 146 1271 3859
spec 12014 1893 12015
spec 12003 1894 12016
s 2039
+ 12018 1
= 12019 6
imp 12020 89
all 12021
imp 12022 89
imp 12023 12001
spec 740 1271 3859
spec 12024 1893 12025
mp 9417 12026 3859
mp 11989 12017 12027
spec 123 1893 3859
mp 11985 12028 12029
mp 3092 11981 12030
mp 3096 12031 3859
mp 3102 12032 3859
= 4446 2334
imp 12034 89
all 12035
imp 12036 89
= 3323 2039
imp 12038 89
all 12039
imp 12040 89
= 8 2044
imp 12042 89
all 12043
imp 12044 89
imp 7234 756
imp 1337 12046
imp 12045 12047
all 12048
imp 11577 12047
all 12050
imp 12049 12051
imp 12041 12052
imp 7295 756
imp 1337 12054
imp 752 12055
all 12056
imp 11644 12055
all 12058
imp 12057 12059
imp 4653 12060
all 12061
imp 7358 756
imp 1337 12063
imp 752 12064
all 12065
imp 795 12064
all 12067
imp 12066 12068
imp 138 12069
all 12070
all 12071
spec 3542 2126 3859
spec 12072 479 12073
spec 12062 1271 12074
spec 12053 473 12075
spec 123 479 3859
mp 12037 12076 12077
mp 9423 12078 3859
mp 3771 12033 12079
mp 3141 12080 3859
intro 12081
mp 11562 3859 3859
intro 12083
intro 12084
mp 11564 3859 12085
intro 12086
dne 12087
mp 11562 12082 12088
intro 12089
mp 3141 3859 3859
intro 12091
intro 12092
mp 11564 3859 12093
intro 12094
dne 12095
mp 3141 12090 12096
intro 12097
mp 11566 3859 3859
intro 12099
intro 12100
mp 11568 3859 12101
intro 12102
dne 12103
mp 11529 12104 3859
mp 11565 12098 12105
mp 3775 3859 12106
intro 12107
mp 11528 3859 3859
intro 12109
intro 12110
mp 11568 3859 12111
intro 12112
dne 12113
mp 11432 12114 3859
= 3170 479
imp 12116 89
all 12117
imp 12118 89
= 3097 536
imp 12120 89
all 12121
imp 12122 89
= 3591 3627
imp 12124 89
all 12125
imp 12126 89
= 4808 2033
imp 12128 89
all 12129
imp 12130 89
* 3592 133
= 1039 12132
* 3592 17
= 536 12134
imp 12135 89
imp 12133 12136
imp 12137 89
= 2096 2143
= 2033 2144
= 3627 2145
= 2094 2146
= 2074 2147
= 2126 2148
imp 12144 89
imp 12143 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
imp 12150 89
imp 12141 12151
imp 12152 89
imp 12153 89
imp 12140 12154
imp 12155 89
imp 12156 89
imp 12139 12157
imp 12158 89
= 7 2096
imp 12160 89
all 12161
imp 12162 89
= 1 3627
refl 2094
law 12165
subst 12164 2094 2146 3859 12166
+ 1995 305
s 12168
+ 12169 1
= 12170 5
imp 12171 89
all 12172
imp 12173 89
= 1 2033
refl 3627
law 12176
subst 12175 3627 2145 3859 12177
+ 5 305
s 12179
+ 12180 1
+ 2076 148
= 12181 12182
imp 12183 89
all 12184
imp 12185 89
= 1 1039
refl 536
law 12188
subst 12187 536 12134 3859 12189
* 4813 148
+ 12191 305
s 12192
+ 12193 1
+ 5 148
= 12194 12195
imp 12196 89
all 12197
imp 12198 89
= 1 1995
refl 1039
law 12201
subst 12200 1039 12132 3859 12202
= 457 2072
imp 12204 89
all 12205
imp 12206 89
= 457 4813
imp 12208 89
all 12209
imp 12210 89
+ 5249 305
s 12212
+ 12213 1
* 4813 305
+ 12215 5
= 12214 12216
imp 12217 89
all 12218
imp 12219 89
imp 1609 12220
imp 12211 12221
= 457 4906
imp 12223 89
all 12224
imp 12225 89
+ 5339 17
s 12227
+ 12228 1
* 4906 17
+ 12230 5
= 12229 12231
imp 12232 89
all 12233
imp 12234 89
imp 299 12235
imp 12226 12236
all 12237
spec 3758 3592 3859
spec 12238 133 12239
spec 12222 17 12240
= 59 4813
imp 12242 89
all 12243
imp 12244 89
= 1 2072
imp 1319 12246
imp 12245 12247
all 12248
imp 12249 89
imp 12207 12250
mp 12207 3859 3859
intro 12252
intro 12253
mp 12251 3859 12254
intro 12255
dne 12256
mp 12207 12241 12257
imp 7517 3639
imp 1337 12259
imp 7513 12260
all 12261
= 4252 5291
imp 12263 89
all 12264
imp 12265 89
= 4282 5382
imp 12267 89
all 12268
imp 12269 89
= 8 3150
imp 12271 89
all 12272
imp 12273 89
imp 7552 3604
imp 1337 12275
imp 12274 12276
all 12277
= 11602 3998
imp 12279 89
all 12280
imp 12281 89
+ 4003 11600
= 17 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12282 12288
imp 12289 89
imp 12290 89
imp 5401 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 3398
imp 12278 12300
imp 12270 12301
imp 4266 12302
imp 5380 12303
+ 4906 1
= 12305 5382
imp 12306 89
all 12307
imp 12308 89
= 3591 5459
imp 12310 89
all 12311
imp 12312 89
= 8 3879
imp 12314 89
all 12315
imp 12316 89
imp 7599 7234
imp 1337 12318
imp 12317 12319
all 12320
* 5100 5381
s 12322
= 2340 12323
imp 12324 89
all 12325
imp 12326 89
* 1 12323
+ 12328 264
= 3976 12329
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
imp 12327 12334
imp 12335 89
= 11681 2732
imp 12337 89
all 12338
imp 12339 89
+ 2737 11679
= 17 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 12340 12346
imp 12347 89
imp 12348 89
imp 12336 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 10987
imp 12321 12358
imp 12313 12359
imp 7222 12360
imp 12309 12361
all 12362
+ 5002 1
= 12364 5459
imp 12365 89
all 12366
imp 12367 89
= 4808 5798
imp 12369 89
all 12370
imp 12371 89
= 8 4294
imp 12373 89
all 12374
imp 12375 89
imp 7648 7295
imp 1337 12377
imp 12376 12378
all 12379
* 5196 3976
s 12381
= 2340 12382
imp 12383 89
all 12384
imp 12385 89
* 1 12382
+ 12387 264
= 5797 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12386 12393
imp 12394 89
= 11758 4864
imp 12396 89
all 12397
imp 12398 89
+ 4869 11756
= 17 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12399 12405
imp 12406 89
imp 12407 89
imp 12395 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 11783
imp 12380 12417
imp 12372 12418
imp 7283 12419
imp 12368 12420
all 12421
all 12422
+ 5100 1
= 12424 5798
imp 12425 89
all 12426
imp 12427 89
= 4901 6034
imp 12429 89
all 12430
imp 12431 89
= 8 4322
imp 12433 89
all 12434
imp 12435 89
imp 7698 7358
imp 1337 12437
imp 12436 12438
all 12439
* 5291 5797
s 12441
= 2340 12442
imp 12443 89
all 12444
imp 12445 89
* 1 12442
+ 12447 264
= 5503 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12446 12453
imp 12454 89
= 11833 4965
imp 12456 89
all 12457
imp 12458 89
+ 4970 11831
= 17 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12459 12465
imp 12466 89
imp 12467 89
imp 12455 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 3775
imp 12440 12477
imp 12432 12478
imp 7346 12479
imp 12428 12480
all 12481
all 12482
all 12483
+ 5196 1
= 12485 6034
imp 12486 89
all 12487
imp 12488 89
= 4997 6247
imp 12490 89
all 12491
imp 12492 89
= 8 5290
imp 12494 89
all 12495
imp 12496 89
imp 7741 7415
imp 1337 12498
imp 12497 12499
all 12500
* 5382 5503
s 12502
= 2340 12503
imp 12504 89
all 12505
imp 12506 89
* 1 12503
+ 12508 264
= 5696 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12507 12514
imp 12515 89
= 11899 5062
imp 12517 89
all 12518
imp 12519 89
+ 5067 11897
= 17 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12520 12526
imp 12527 89
imp 12528 89
imp 12516 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 3775
imp 12501 12538
imp 12493 12539
imp 7403 12540
imp 12489 12541
all 12542
all 12543
all 12544
all 12545
+ 5291 1
= 12547 6247
imp 12548 89
all 12549
imp 12550 89
= 5095 6432
imp 12552 89
all 12553
imp 12554 89
= 8 5381
imp 12556 89
all 12557
imp 12558 89
imp 7769 7470
imp 1337 12560
imp 12559 12561
all 12562
* 5459 5696
s 12564
= 2340 12565
imp 12566 89
all 12567
imp 12568 89
* 1 12565
+ 12570 264
= 5933 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12569 12576
imp 12577 89
imp 12578 7487
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 3775
imp 12563 12587
imp 12555 12588
imp 7458 12589
imp 12551 12590
all 12591
all 12592
all 12593
all 12594
all 12595
+ 5382 1
= 12597 6432
imp 12598 89
all 12599
imp 12600 89
= 3097 6594
imp 12602 89
all 12603
imp 12604 89
= 8 3976
imp 12606 89
all 12607
imp 12608 89
= 59 6376
imp 12610 89
all 12611
imp 12612 89
imp 12613 3767
imp 1337 12614
imp 12609 12615
all 12616
* 5798 5933
s 12618
= 2340 12619
imp 12620 89
all 12621
imp 12622 89
* 1 12619
+ 12624 264
= 6170 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12623 12630
imp 12631 89
imp 12632 3133
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 3775
imp 12617 12641
imp 12605 12642
imp 3096 12643
imp 12601 12644
all 12645
all 12646
all 12647
all 12648
all 12649
all 12650
spec 12651 1893 3859
spec 12596 305 12652
spec 12546 148 12653
spec 12484 133 12654
spec 12423 17 12655
spec 12363 5 12656
spec 12304 1 12657
+ 4322 1
= 12659 5196
imp 12660 89
all 12661
imp 12662 89
= 5285 4322
imp 12664 89
all 12665
imp 12666 89
= 5376 5290
imp 12668 89
all 12669
imp 12670 89
+ 5290 1
= 12672 5
imp 12673 89
all 12674
imp 12675 89
= 5376 5
imp 12677 89
all 12678
imp 12679 89
imp 12676 12680
imp 12671 12681
= 12305 17
imp 12683 89
all 12684
imp 12685 89
= 12305 5
imp 12687 89
all 12688
imp 12689 89
imp 129 12690
imp 12686 12691
all 12692
spec 146 3592 3859
spec 12693 4294 12694
spec 12682 5100 12695
s 2072
+ 12697 1
= 12698 5196
imp 12699 89
all 12700
imp 12701 89
s 4813
+ 12703 1
= 12704 6
imp 12705 89
all 12706
imp 12707 89
imp 12708 12680
spec 740 3592 3859
spec 12709 4294 12710
mp 12702 12711 3859
mp 12667 12696 12712
spec 123 4294 3859
mp 12663 12713 12714
mp 5289 12658 12715
= 1899 11433
= 421 2447
imp 12718 89
all 12719
imp 12720 89
* 2072 1
= 2447 12722
imp 12723 425
imp 6856 12724
* 4813 1
= 5 12726
imp 12727 425
imp 649 12728
all 12729
spec 2889 3592 3859
spec 12730 1899 12731
spec 12725 1893 12732
mp 12721 12733 3859
* 2072 2126
= 1 12735
refl 11433
law 12737
subst 12736 11433 1899 3859 12738
mp 12717 12734 12739
mp 3619 12716 12740
= 5285 5
imp 12742 89
all 12743
imp 12744 89
= 4282 5
imp 12746 89
all 12747
imp 12748 89
imp 12745 12749
imp 4734 12750
= 3591 17
imp 12752 89
all 12753
imp 12754 89
= 3591 5
imp 12756 89
all 12757
imp 12758 89
imp 129 12759
imp 12755 12760
all 12761
spec 146 1894 3859
spec 12762 4726 12763
spec 12751 5196 12764
= 4235 2447
imp 12766 89
all 12767
imp 12768 89
= 4282 6
imp 12770 89
all 12771
imp 12772 89
imp 11997 12773
spec 196 1893 3859
spec 12774 1899 12775
= 421 2072
imp 12777 89
all 12778
imp 12779 89
= 421 4813
imp 12781 89
all 12782
imp 12783 89
imp 12723 7462
imp 12784 12785
= 421 4906
imp 12787 89
all 12788
imp 12789 89
imp 12727 225
imp 12790 12791
all 12792
spec 2894 3592 3859
spec 12793 1899 12794
spec 12786 1893 12795
spec 431 2447 3859
mp 12780 12796 12797
mp 12717 12798 12739
mp 12769 12776 12799
mp 4725 12765 12800
mp 5295 12801 3859
mp 12266 12741 12802
imp 12251 89
= 8 4813
imp 12805 89
all 12806
imp 12807 89
imp 7517 7167
imp 1337 12809
imp 12808 12810
all 12811
= 8 4906
imp 12813 89
all 12814
imp 12815 89
imp 7552 3635
imp 1337 12817
imp 12816 12818
all 12819
= 59 4906
imp 12821 89
all 12822
imp 12823 89
= 1 4813
imp 1319 12825
imp 12824 12826
all 12827
imp 12828 89
imp 12211 12829
imp 12830 89
imp 7552 756
imp 1337 12832
imp 12274 12833
all 12834
imp 12723 12835
imp 12831 12836
imp 12820 12837
= 8 5002
imp 12839 89
all 12840
imp 12841 89
imp 7599 843
imp 1337 12843
imp 12842 12844
all 12845
= 59 5002
imp 12847 89
all 12848
imp 12849 89
= 1 4906
imp 1319 12851
imp 12850 12852
all 12853
imp 12854 89
imp 12226 12855
imp 12856 89
imp 7599 756
imp 1337 12858
imp 12317 12859
all 12860
imp 12727 12861
imp 12857 12862
imp 12846 12863
all 12864
imp 7648 843
imp 1337 12866
imp 3547 12867
all 12868
imp 7648 756
imp 1337 12870
imp 795 12871
all 12872
imp 3583 12873
imp 2681 12874
imp 12869 12875
all 12876
all 12877
spec 3589 4322 3859
spec 12878 2447 12879
spec 12865 1899 12880
spec 12838 1893 12881
mp 12812 12882 3859
mp 12804 12883 3859
mp 12717 12884 12739
mp 12262 12803 12885
mp 11463 12886 3859
mp 3775 12258 12887
subst 12199 12132 1039 12203 12888
subst 12186 12134 536 12190 12889
subst 12174 2145 3627 12178 12890
subst 12163 2146 2094 12167 12891
intro 12892
mp 12144 3859 3859
intro 12894
intro 12895
mp 12146 3859 12896
intro 12897
dne 12898
mp 12144 12893 12899
intro 12900
mp 12143 3859 3859
intro 12902
intro 12903
mp 12146 3859 12904
intro 12905
dne 12906
mp 12143 12901 12907
intro 12908
mp 12147 3859 3859
intro 12910
intro 12911
mp 12149 3859 12912
intro 12913
dne 12914
mp 12147 12909 12915
intro 12916
mp 12142 3859 3859
intro 12918
intro 12919
mp 12149 3859 12920
intro 12921
dne 12922
mp 12142 12917 12923
intro 12924
mp 12150 3859 3859
intro 12926
intro 12927
mp 12152 3859 12928
intro 12929
dne 12930
mp 12150 12925 12931
intro 12932
mp 12141 3859 3859
intro 12934
intro 12935
mp 12152 3859 12936
intro 12937
dne 12938
mp 12141 12933 12939
intro 12940
mp 12153 3859 3859
intro 12942
intro 12943
mp 12155 3859 12944
intro 12945
dne 12946
mp 12153 12941 12947
intro 12948
mp 12140 3859 3859
intro 12950
intro 12951
mp 12155 3859 12952
intro 12953
dne 12954
mp 12140 12949 12955
intro 12956
mp 12156 3859 3859
intro 12958
intro 12959
mp 12158 3859 12960
intro 12961
dne 12962
mp 12156 12957 12963
intro 12964
mp 12139 3859 3859
intro 12966
intro 12967
mp 12158 3859 12968
intro 12969
dne 12970
mp 12139 12965 12971
intro 12972
= 11475 2160
imp 12974 89
imp 12139 12975
imp 12976 89
= 11472 2157
imp 12978 89
imp 12140 12979
imp 12980 89
= 11469 2154
imp 12982 89
imp 12141 12983
imp 12984 89
= 11466 2151
imp 12986 89
imp 12142 12987
imp 12988 89
mp 12144 12902 3859
intro 12990
intro 12991
mp 12144 12992 12899
intro 12993
mp 12143 12994 12907
intro 12995
+ 2094 2074
* 12997 12997
+ 12998 2094
+ 536 5
+ 13000 1
* 13001 13001
+ 13002 13000
= 12999 13003
= 2094 13000
= 2074 1
imp 13006 89
imp 13005 13007
imp 13008 89
imp 13004 13009
+ 3627 2094
* 13011 13011
+ 13012 3627
= 13013 278
= 3627 5
= 2094 1
imp 13016 89
imp 13015 13017
imp 13018 89
imp 13014 13019
all 13020
+ 2033 17
* 13022 13022
+ 13023 2033
= 13024 278
= 2033 5
imp 13026 288
imp 13027 89
imp 13025 13028
all 13029
all 13030
spec 294 2074 3859
spec 13031 2126 13032
spec 13021 2147 13033
spec 13010 2148 13034
mp 12986 13035 3859
mp 12147 12996 13036
mp 12147 12918 13037
intro 13038
intro 13039
mp 12986 3859 3859
intro 13041
intro 13042
mp 12988 3859 13043
intro 13044
dne 13045
mp 12986 13040 13046
intro 13047
mp 12988 3859 12920
intro 13049
dne 13050
mp 12142 13048 13051
intro 13052
+ 3627 12999
* 13054 13054
+ 13055 3627
+ 1039 148
+ 13057 1
* 13058 13058
+ 13059 13057
= 13056 13060
= 3627 13057
= 12999 1
imp 13063 89
imp 13062 13064
imp 13065 89
imp 13061 13066
+ 2033 13013
* 13068 13068
+ 13069 2033
= 13070 278
= 13013 1
imp 13072 89
imp 13026 13073
imp 13074 89
imp 13071 13075
all 13076
+ 2096 17
* 13078 13078
+ 13079 2096
= 13080 278
= 2096 5
imp 13082 288
imp 13083 89
imp 13081 13084
all 13085
all 13086
spec 294 2094 3859
spec 13087 11466 13088
spec 13077 2146 13089
spec 13067 2151 13090
mp 12982 13091 3859
mp 12989 13053 13092
mp 12150 12934 13093
intro 13094
intro 13095
mp 12982 3859 3859
intro 13097
intro 13098
mp 12984 3859 13099
intro 13100
dne 13101
mp 12982 13096 13102
intro 13103
mp 12984 3859 12936
intro 13105
dne 13106
mp 12141 13104 13107
intro 13108
+ 2033 13056
* 13110 13110
+ 13111 2033
+ 1995 133
+ 13113 1
* 13114 13114
+ 13115 13113
= 13112 13116
= 2033 13113
= 13056 1
imp 13119 89
imp 13118 13120
imp 13121 89
imp 13117 13122
+ 2096 13070
* 13124 13124
+ 13125 2096
= 13126 278
= 13070 1
imp 13128 89
imp 13082 13129
imp 13130 89
imp 13127 13131
all 13132
+ 1899 17
* 13134 13134
+ 13135 1899
= 13136 278
= 1899 5
imp 13138 288
imp 13139 89
imp 13137 13140
all 13141
all 13142
spec 294 3627 3859
spec 13143 11469 13144
spec 13133 2145 13145
spec 13123 2154 13146
mp 12978 13147 3859
mp 12985 13109 13148
mp 12153 12950 13149
intro 13150
intro 13151
mp 12978 3859 3859
intro 13153
intro 13154
mp 12980 3859 13155
intro 13156
dne 13157
mp 12978 13152 13158
intro 13159
mp 12980 3859 12952
intro 13161
dne 13162
mp 12140 13160 13163
intro 13164
+ 2096 13112
* 13166 13166
+ 13167 2096
* 2076 473
+ 13169 1
* 13170 13170
+ 13171 13169
= 13168 13172
= 2096 13169
= 13112 1
imp 13175 89
imp 13174 13176
imp 13177 89
imp 13173 13178
+ 1899 13126
* 13180 13180
+ 13181 1899
= 13182 278
= 13126 1
imp 13184 89
imp 13138 13185
imp 13186 89
imp 13183 13187
all 13188
+ 2447 17
* 13190 13190
+ 13191 2447
= 13192 278
= 2447 5
imp 13194 288
imp 13195 89
imp 13193 13196
all 13197
all 13198
spec 294 2033 3859
spec 13199 11472 13200
spec 13189 2144 13201
spec 13179 2157 13202
mp 12974 13203 3859
mp 12981 13165 13204
mp 12156 12966 13205
intro 13206
intro 13207
mp 12974 3859 3859
intro 13209
intro 13210
mp 12976 3859 13211
intro 13212
dne 13213
mp 12974 13208 13214
intro 13215
mp 12976 3859 12968
intro 13217
dne 13218
mp 12139 13216 13219
intro 13220
+ 1899 13168
* 13222 13222
+ 13223 1899
* 1893 305
+ 13225 1
* 13226 13226
+ 13227 13225
= 13224 13228
= 1899 13225
= 13168 1
imp 13231 89
imp 13230 13232
imp 13233 89
imp 13229 13234
+ 2447 13182
* 13236 13236
+ 13237 2447
= 13238 278
= 13182 1
imp 13240 89
imp 13194 13241
imp 13242 89
imp 13239 13243
all 13244
+ 2071 17
* 13246 13246
+ 13247 2071
= 13248 278
= 2071 5
imp 13250 288
imp 13251 89
imp 13249 13252
all 13253
all 13254
spec 294 2096 3859
spec 13255 11475 13256
spec 13245 2143 13257
spec 13235 2160 13258
mp 11479 13259 3859
mp 12977 13221 13260
mp 12159 12973 13261
intro 13262
mp 12135 3859 3859
intro 13264
intro 13265
mp 12137 3859 13266
intro 13267
dne 13268
mp 12135 13263 13269
intro 13270
mp 12133 3859 3859
intro 13272
intro 13273
mp 12137 3859 13274
intro 13275
dne 13276
mp 12133 13271 13277
intro 13278
* 4906 2094
s 13280
* 13281 5
s 13282
= 2730 13283
imp 13284 89
all 13285
imp 13286 89
* 1 13283
+ 13288 2728
= 17 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13287 13294
imp 13295 89
imp 13296 89
imp 5310 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
s 12735
+ 13306 1
= 13307 5291
imp 13308 89
all 13309
imp 13310 89
= 5285 2072
imp 13312 89
all 13313
imp 13314 89
= 5376 4813
imp 13316 89
all 13317
imp 13318 89
* 4813 2074
s 13320
+ 13321 1
= 13322 5382
imp 13323 89
all 13324
imp 13325 89
= 3451 3998
imp 13327 89
all 13328
imp 13329 89
+ 4003 3449
= 17 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
imp 13338 89
imp 5401 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
* 5002 3627
s 13348
* 13349 5
s 13350
= 7192 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 7190
= 17 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
imp 13364 89
imp 5401 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
* 2072 148
= 1995 13374
* 2072 133
= 1039 13376
imp 13377 89
imp 13375 13378
imp 13379 89
imp 13373 13380
imp 13347 13381
imp 12278 13382
imp 13326 13383
imp 4266 13384
imp 13319 13385
imp 12831 13386
imp 5380 13387
= 12305 4906
imp 13389 89
all 13390
imp 13391 89
+ 13281 1
= 13393 5459
imp 13394 89
all 13395
imp 13396 89
+ 473 305
* 13398 13398
+ 13399 473
+ 479 13400
* 13401 13401
+ 13402 479
+ 536 13403
* 13404 13404
+ 13405 536
+ 1039 13406
* 13407 13407
+ 13408 1039
+ 1995 13409
* 13410 13410
+ 13411 1995
s 13412
+ 13413 1
= 13414 2732
imp 13415 89
all 13416
imp 13417 89
+ 2737 13412
= 17 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 13426 89
imp 12336 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
* 5100 2033
s 13436
* 13437 5
s 13438
= 7252 13439
imp 13440 89
all 13441
imp 13442 89
* 1 13439
+ 13444 7250
= 17 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 13443 13450
imp 13451 89
imp 13452 89
imp 12336 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
= 2076 12215
= 1995 12191
imp 13463 89
imp 13462 13464
imp 13465 89
imp 13461 13466
imp 13435 13467
imp 12321 13468
imp 13397 13469
imp 7222 13470
imp 13392 13471
imp 12857 13472
imp 12309 13473
all 13474
= 457 5002
imp 13476 89
all 13477
imp 13478 89
= 59 5100
imp 13480 89
all 13481
imp 13482 89
= 1 5002
imp 1319 13484
imp 13483 13485
all 13486
imp 13487 89
imp 13479 13488
imp 13489 89
= 12364 5002
imp 13491 89
all 13492
imp 13493 89
+ 13349 1
= 13495 5798
imp 13496 89
all 13497
imp 13498 89
s 11543
+ 13500 1
= 13501 4864
imp 13502 89
all 13503
imp 13504 89
+ 4869 11543
= 17 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
imp 13513 89
imp 12395 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
* 5196 2096
s 13523
* 13524 5
s 13525
= 7310 13526
imp 13527 89
all 13528
imp 13529 89
* 1 13526
+ 13531 7308
= 17 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13530 13537
imp 13538 89
imp 13539 89
imp 12395 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
* 4906 473
= 1893 13549
* 4906 305
= 17 13551
imp 13552 89
imp 13550 13553
imp 13554 89
imp 13548 13555
imp 13522 13556
imp 12380 13557
imp 13499 13558
imp 7283 13559
imp 13494 13560
imp 13490 13561
imp 12368 13562
all 13563
all 13564
= 457 5100
imp 13566 89
all 13567
imp 13568 89
= 59 5196
imp 13570 89
all 13571
imp 13572 89
= 1 5100
imp 1319 13574
imp 13573 13575
all 13576
imp 13577 89
imp 13569 13578
imp 13579 89
= 12424 5100
imp 13581 89
all 13582
imp 13583 89
+ 13437 1
= 13585 6034
imp 13586 89
all 13587
imp 13588 89
= 2093 4965
imp 13590 89
all 13591
imp 13592 89
+ 4970 2091
= 17 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13593 13599
imp 13600 89
imp 13601 89
imp 12455 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
* 5291 1899
s 13611
* 13612 5
s 13613
= 7370 13614
imp 13615 89
all 13616
imp 13617 89
* 1 13614
+ 13619 7368
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13618 13625
imp 13626 89
imp 13627 89
imp 12455 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
* 5002 479
= 133 13637
* 5002 473
= 17 13639
imp 13640 89
imp 13638 13641
imp 13642 89
imp 13636 13643
imp 13610 13644
imp 12440 13645
imp 13589 13646
imp 7346 13647
imp 13584 13648
imp 13580 13649
imp 12428 13650
all 13651
all 13652
all 13653
= 457 5196
imp 13655 89
all 13656
imp 13657 89
= 59 5291
imp 13659 89
all 13660
imp 13661 89
= 1 5196
imp 1319 13663
imp 13662 13664
all 13665
imp 13666 89
imp 13658 13667
imp 13668 89
= 12485 5196
imp 13670 89
all 13671
imp 13672 89
+ 13524 1
= 13674 6247
imp 13675 89
all 13676
imp 13677 89
* 4634 4634
+ 13679 1039
+ 1995 13680
* 13681 13681
+ 13682 1995
+ 2076 13683
* 13684 13684
+ 13685 2076
+ 1893 13686
* 13687 13687
+ 13688 1893
+ 2126 13689
* 13690 13690
+ 13691 2126
s 13692
+ 13693 1
= 13694 5062
imp 13695 89
all 13696
imp 13697 89
+ 5067 13692
= 17 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
imp 13706 89
imp 12516 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
* 5382 2447
s 13716
* 13717 5
s 13718
= 7424 13719
imp 13720 89
all 13721
imp 13722 89
* 1 13719
+ 13724 7422
= 17 13725
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13723 13730
imp 13731 89
imp 13732 89
imp 12516 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
* 5100 536
= 133 13742
* 5100 479
= 17 13744
imp 13745 89
imp 13743 13746
imp 13747 89
imp 13741 13748
imp 13715 13749
imp 12501 13750
imp 13678 13751
imp 7403 13752
imp 13673 13753
imp 13669 13754
imp 12489 13755
all 13756
all 13757
all 13758
all 13759
= 457 5291
imp 13761 89
all 13762
imp 13763 89
= 59 5382
imp 13765 89
all 13766
imp 13767 89
= 1 5291
imp 1319 13769
imp 13768 13770
all 13771
imp 13772 89
imp 13764 13773
imp 13774 89
= 12547 5291
imp 13776 89
all 13777
imp 13778 89
+ 13612 1
= 13780 6432
imp 13781 89
all 13782
imp 13783 89
= 2730 5157
imp 13785 89
all 13786
imp 13787 89
+ 5162 2728
= 17 13789
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 13788 13794
imp 13795 89
imp 13796 89
imp 12578 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
* 5459 2071
s 13806
* 13807 5
s 13808
= 2768 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 2766
= 17 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
imp 13822 89
imp 12578 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
* 5196 1039
= 133 13832
* 5196 536
= 17 13834
imp 13835 89
imp 13833 13836
imp 13837 89
imp 13831 13838
imp 13805 13839
imp 12563 13840
imp 13784 13841
imp 7458 13842
imp 13779 13843
imp 13775 13844
imp 12551 13845
all 13846
all 13847
all 13848
all 13849
all 13850
= 457 5382
imp 13852 89
all 13853
imp 13854 89
= 59 5459
imp 13856 89
all 13857
imp 13858 89
= 1 5382
imp 1319 13860
imp 13859 13861
all 13862
imp 13863 89
imp 13855 13864
imp 13865 89
= 12597 5382
imp 13867 89
all 13868
imp 13869 89
+ 13717 1
= 13871 6594
imp 13872 89
all 13873
imp 13874 89
imp 12613 7167
imp 1337 13876
imp 12609 13877
all 13878
+ 2076 1039
* 13880 13880
+ 13881 2076
+ 1893 13882
* 13883 13883
+ 13884 1893
+ 2126 13885
* 13886 13886
+ 13887 2126
+ 2074 13888
* 13889 13889
+ 13890 2074
+ 2094 13891
* 13892 13892
+ 13893 2094
s 13894
+ 13895 1
= 13896 5250
imp 13897 89
all 13898
imp 13899 89
+ 5255 13894
= 17 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13900 13906
imp 13907 89
imp 13908 89
imp 12632 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
* 5798 2704
s 13918
* 13919 5
s 13920
= 2768 13921
imp 13922 89
all 13923
imp 13924 89
* 1 13921
+ 13926 2766
= 17 13927
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
imp 13925 13932
imp 13933 89
imp 13934 89
imp 12632 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
* 5291 1995
= 133 13944
* 5291 1039
= 17 13946
imp 13947 89
imp 13945 13948
imp 13949 89
imp 13943 13950
imp 13917 13951
imp 13879 13952
imp 13875 13953
imp 12721 13954
imp 13870 13955
imp 13866 13956
imp 12601 13957
all 13958
all 13959
all 13960
all 13961
all 13962
all 13963
+ 5459 1
= 13965 6594
imp 13966 89
all 13967
imp 13968 89
= 457 5459
imp 13970 89
all 13971
imp 13972 89
= 59 5798
imp 13974 89
all 13975
imp 13976 89
= 1 5459
imp 1319 13978
imp 13977 13979
all 13980
imp 13981 89
imp 13973 13982
imp 13983 89
= 13965 5459
imp 13985 89
all 13986
imp 13987 89
+ 13807 1
s 6376
= 13989 13990
imp 13991 89
all 13992
imp 13993 89
= 8 5797
imp 13995 89
all 13996
imp 13997 89
= 59 6542
imp 13999 89
all 14000
imp 14001 89
imp 14002 3635
imp 1337 14003
imp 13998 14004
all 14005
* 6034 6170
s 14007
= 2340 14008
imp 14009 89
all 14010
imp 14011 89
* 1 14008
+ 14013 264
= 6376 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14012 14019
imp 14020 89
+ 2126 2716
* 14022 14022
+ 14023 2126
+ 2074 14024
* 14025 14025
+ 14026 2074
+ 2094 14027
* 14028 14028
+ 14029 2094
+ 3627 14030
* 14031 14031
+ 14032 3627
s 14033
+ 14034 1
= 14035 5340
imp 14036 89
all 14037
imp 14038 89
+ 5345 14033
= 17 14040
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 14039 14045
imp 14046 89
imp 14047 89
imp 14021 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
* 6034 3150
s 14057
* 14058 5
s 14059
= 2768 14060
imp 14061 89
all 14062
imp 14063 89
* 1 14060
+ 14065 2766
= 17 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14064 14071
imp 14072 89
imp 14073 89
imp 14021 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
* 5382 2076
= 133 14083
* 5382 1995
= 17 14085
imp 14086 89
imp 14084 14087
imp 14088 89
imp 14082 14089
imp 14056 14090
imp 14006 14091
imp 13994 14092
imp 6856 14093
imp 13988 14094
imp 13984 14095
imp 13969 14096
all 14097
all 14098
all 14099
all 14100
all 14101
all 14102
all 14103
+ 5798 1
= 14105 13990
imp 14106 89
all 14107
imp 14108 89
= 457 5798
imp 14110 89
all 14111
imp 14112 89
= 59 6034
imp 14114 89
all 14115
imp 14116 89
= 1 5798
imp 1319 14118
imp 14117 14119
all 14120
imp 14121 89
imp 14113 14122
imp 14123 89
= 14105 5798
imp 14125 89
all 14126
imp 14127 89
+ 13919 1
s 6542
= 14129 14130
imp 14131 89
all 14132
imp 14133 89
= 8 5503
imp 14135 89
all 14136
imp 14137 89
= 59 6686
imp 14139 89
all 14140
imp 14141 89
imp 14142 7230
imp 1337 14143
imp 14138 14144
all 14145
* 6247 6376
s 14147
= 2340 14148
imp 14149 89
all 14150
imp 14151 89
* 1 14148
+ 14153 264
= 6542 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14152 14159
imp 14160 89
+ 2094 2719
* 14162 14162
+ 14163 2094
+ 3627 14164
* 14165 14165
+ 14166 3627
+ 2033 14167
* 14168 14168
+ 14169 2033
s 14170
+ 14171 1
= 14172 5418
imp 14173 89
all 14174
imp 14175 89
+ 5423 14170
= 17 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14176 14182
imp 14183 89
imp 14184 89
imp 14161 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
* 6247 3879
s 14194
* 14195 5
s 14196
= 2768 14197
imp 14198 89
all 14199
imp 14200 89
* 1 14197
+ 14202 2766
= 17 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 14201 14208
imp 14209 89
imp 14210 89
imp 14161 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
* 5459 1893
= 133 14220
* 5459 536
= 17 14222
imp 14223 89
imp 14221 14224
imp 14225 89
imp 14219 14226
imp 14193 14227
imp 14146 14228
imp 14134 14229
imp 6860 14230
imp 14128 14231
imp 14124 14232
imp 14109 14233
all 14234
all 14235
all 14236
all 14237
all 14238
all 14239
all 14240
all 14241
+ 6034 1
= 14243 14130
imp 14244 89
all 14245
imp 14246 89
= 457 6034
imp 14248 89
all 14249
imp 14250 89
= 59 6247
imp 14252 89
all 14253
imp 14254 89
= 1 6034
imp 1319 14256
imp 14255 14257
all 14258
imp 14259 89
imp 14251 14260
imp 14261 89
= 14243 6034
imp 14263 89
all 14264
imp 14265 89
+ 14058 1
s 6686
= 14267 14268
imp 14269 89
all 14270
imp 14271 89
= 8 5696
imp 14273 89
all 14274
imp 14275 89
= 59 8877
imp 14277 89
all 14278
imp 14279 89
imp 14280 7291
imp 1337 14281
imp 14276 14282
all 14283
* 6432 6542
s 14285
= 2340 14286
imp 14287 89
all 14288
imp 14289 89
* 1 14286
+ 14291 264
= 6686 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14290 14297
imp 14298 89
+ 2033 2722
* 14300 14300
+ 14301 2033
+ 2096 14302
* 14303 14303
+ 14304 2096
s 14305
+ 14306 1
* 5100 5
s 14308
= 14307 14309
imp 14310 89
all 14311
imp 14312 89
* 1 14309
+ 14314 14305
= 17 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14313 14320
imp 14321 89
imp 14322 89
imp 14299 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
* 6432 4294
s 14332
* 14333 5
s 14334
= 2768 14335
imp 14336 89
all 14337
imp 14338 89
* 1 14335
+ 14340 2766
= 17 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14339 14346
imp 14347 89
imp 14348 89
imp 14299 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
* 5798 1039
= 133 14358
* 5798 536
= 17 14360
imp 14361 89
imp 14359 14362
imp 14363 89
imp 14357 14364
imp 14331 14365
imp 14284 14366
imp 14272 14367
imp 6940 14368
imp 14266 14369
imp 14262 14370
imp 14247 14371
all 14372
all 14373
all 14374
all 14375
all 14376
all 14377
all 14378
all 14379
all 14380
+ 6247 1
= 14382 14268
imp 14383 89
all 14384
imp 14385 89
= 457 6247
imp 14387 89
all 14388
imp 14389 89
= 59 6432
imp 14391 89
all 14392
imp 14393 89
= 1 6247
imp 1319 14395
imp 14394 14396
all 14397
imp 14398 89
imp 14390 14399
imp 14400 89
= 14382 6247
imp 14402 89
all 14403
imp 14404 89
+ 14195 1
s 8877
= 14406 14407
imp 14408 89
all 14409
imp 14410 89
= 8 5933
imp 14412 89
all 14413
imp 14414 89
= 59 8952
imp 14416 89
all 14417
imp 14418 89
imp 14419 7354
imp 1337 14420
imp 14415 14421
all 14422
* 6594 6686
s 14424
= 2340 14425
imp 14426 89
all 14427
imp 14428 89
* 1 14425
+ 14430 264
= 8877 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 14429 14436
imp 14437 89
+ 1899 2725
* 14439 14439
+ 14440 1899
s 14441
+ 14442 1
* 5196 5
s 14444
= 14443 14445
imp 14446 89
all 14447
imp 14448 89
* 1 14445
+ 14450 14441
= 17 14451
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 14449 14456
imp 14457 89
imp 14458 89
imp 14438 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
* 6594 4322
s 14468
* 14469 5
s 14470
= 2768 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 2766
= 17 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
imp 14484 89
imp 14438 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
* 6034 1039
= 133 14494
* 6034 536
= 17 14496
imp 14497 89
imp 14495 14498
imp 14499 89
imp 14493 14500
imp 14467 14501
imp 14423 14502
imp 14411 14503
imp 7024 14504
imp 14405 14505
imp 14401 14506
imp 14386 14507
all 14508
all 14509
all 14510
all 14511
all 14512
all 14513
all 14514
all 14515
all 14516
all 14517
+ 6432 1
= 14519 14407
imp 14520 89
all 14521
imp 14522 89
= 457 6432
imp 14524 89
all 14525
imp 14526 89
= 59 6594
imp 14528 89
all 14529
imp 14530 89
= 1 6432
imp 1319 14532
imp 14531 14533
all 14534
imp 14535 89
imp 14527 14536
imp 14537 89
= 14519 6432
imp 14539 89
all 14540
imp 14541 89
+ 14333 1
s 8952
= 14543 14544
imp 14545 89
all 14546
imp 14547 89
= 8 6170
imp 14549 89
all 14550
imp 14551 89
= 59 9028
imp 14553 89
all 14554
imp 14555 89
imp 14556 7411
imp 1337 14557
imp 14552 14558
all 14559
* 13990 8877
s 14561
= 2340 14562
imp 14563 89
all 14564
imp 14565 89
* 1 14562
+ 14567 264
= 8952 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14566 14573
imp 14574 89
* 5291 5
s 14576
= 2730 14577
imp 14578 89
all 14579
imp 14580 89
* 1 14577
+ 14582 2728
= 17 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14581 14588
imp 14589 89
imp 14590 89
imp 14575 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
* 13990 5290
s 14600
* 14601 5
s 14602
= 2768 14603
imp 14604 89
all 14605
imp 14606 89
* 1 14603
+ 14608 2766
= 17 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14607 14614
imp 14615 89
imp 14616 89
imp 14575 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
* 6247 1039
= 133 14626
* 6247 536
= 17 14628
imp 14629 89
imp 14627 14630
imp 14631 89
imp 14625 14632
imp 14599 14633
imp 14560 14634
imp 14548 14635
imp 7103 14636
imp 14542 14637
imp 14538 14638
imp 14523 14639
all 14640
all 14641
all 14642
all 14643
all 14644
all 14645
all 14646
all 14647
all 14648
all 14649
all 14650
+ 6594 1
= 14652 14544
imp 14653 89
all 14654
imp 14655 89
= 457 6594
imp 14657 89
all 14658
imp 14659 89
= 59 13990
imp 14661 89
all 14662
imp 14663 89
= 1 6594
imp 1319 14665
imp 14664 14666
all 14667
imp 14668 89
imp 14660 14669
imp 14670 89
= 14652 6594
imp 14672 89
all 14673
imp 14674 89
* 6594 2126
s 14676
+ 14677 1
s 9028
= 14678 14679
imp 14680 89
all 14681
imp 14682 89
= 8 6376
imp 14684 89
all 14685
imp 14686 89
= 59 9105
imp 14688 89
all 14689
imp 14690 89
imp 14691 3639
imp 1337 14692
imp 14687 14693
all 14694
* 14130 8952
s 14696
= 2340 14697
imp 14698 89
all 14699
imp 14700 89
* 1 14697
+ 14702 264
= 9028 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14701 14708
imp 14709 89
imp 14710 3671
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
* 14130 2094
s 14719
* 14720 5
s 14721
= 2768 14722
imp 14723 89
all 14724
imp 14725 89
* 1 14722
+ 14727 2766
= 17 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 14726 14733
imp 14734 89
imp 14735 89
imp 14710 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
* 6432 1039
= 133 14745
* 6432 536
= 17 14747
imp 14748 89
imp 14746 14749
imp 14750 89
imp 14744 14751
imp 14718 14752
imp 14695 14753
imp 14683 14754
imp 3619 14755
imp 14675 14756
imp 14671 14757
imp 14656 14758
all 14759
all 14760
all 14761
all 14762
all 14763
all 14764
all 14765
all 14766
all 14767
all 14768
all 14769
all 14770
+ 13990 1
= 14772 14679
imp 14773 89
all 14774
imp 14775 89
= 14772 2074
imp 14777 89
all 14778
imp 14779 89
s 9105
= 3622 14781
imp 14782 89
all 14783
imp 14784 89
= 8 6542
imp 14786 89
all 14787
imp 14788 89
= 59 9183
imp 14790 89
all 14791
imp 14792 89
imp 14793 3639
imp 1337 14794
imp 14789 14795
all 14796
* 14268 9028
s 14798
= 2340 14799
imp 14800 89
all 14801
imp 14802 89
* 1 14799
+ 14804 264
= 9105 14805
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
imp 14803 14810
imp 14811 89
imp 14812 3671
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14812 3697
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 3712
imp 14820 14829
imp 14797 14830
imp 14785 14831
imp 3619 14832
imp 14780 14833
imp 3611 14834
imp 14776 14835
all 14836
all 14837
all 14838
all 14839
all 14840
all 14841
all 14842
all 14843
all 14844
all 14845
all 14846
all 14847
all 14848
= 3591 14781
imp 14850 89
all 14851
imp 14852 89
s 9183
= 3622 14854
imp 14855 89
all 14856
imp 14857 89
= 59 9262
imp 14859 89
all 14860
imp 14861 89
imp 14862 3639
imp 1337 14863
imp 3631 14864
all 14865
* 2034 9105
s 14867
= 2340 14868
imp 14869 89
all 14870
imp 14871 89
* 1 14868
+ 14873 264
= 9183 14874
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 14872 14879
imp 14880 89
imp 14881 3671
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14881 3697
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 3712
imp 14889 14898
imp 14866 14899
imp 14858 14900
imp 3619 14901
imp 3615 14902
imp 3611 14903
imp 14853 14904
all 14905
all 14906
all 14907
all 14908
all 14909
all 14910
all 14911
all 14912
all 14913
all 14914
all 14915
all 14916
all 14917
all 14918
= 3879 278
imp 1826 8893
all 14921
all 14922
imp 14923 1845
imp 14924 89
imp 14925 89
imp 472 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 1958
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 372 14942
imp 6038 14943
all 14944
all 14945
imp 14946 89
imp 14920 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
* 51 3879
s 14956
= 12305 14957
imp 14958 89
all 14959
imp 14960 89
* 1 14957
+ 14962 3150
= 4294 14963
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 14961 14968
imp 14969 89
= 503 3976
imp 14971 89
all 14972
imp 14973 89
* 326 5290
s 14975
= 190 14976
imp 14977 89
all 14978
imp 14979 89
* 1 14976
+ 14981 17
= 5381 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14980 14987
imp 14988 89
* 2015 5290
s 14990
= 7 14991
imp 14992 89
all 14993
imp 14994 89
* 1 14991
+ 14996 5
= 5381 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14995 15002
imp 15003 89
= 190 14130
imp 15005 89
all 15006
imp 15007 89
= 2056 6542
imp 15009 89
all 15010
imp 15011 89
imp 15012 2065
imp 15013 89
imp 15014 89
imp 2055 15015
imp 15016 89
imp 15017 2212
imp 15017 89
imp 15019 2261
imp 15020 89
imp 15018 15021
imp 15022 89
imp 372 15023
imp 15008 15024
all 15025
all 15026
imp 15027 89
imp 2032 15028
imp 15029 89
imp 15030 89
imp 2031 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15004 15045
imp 14989 15046
imp 14974 15047
all 15048
all 15049
all 15050
* 5196 3879
s 15052
= 5376 15053
imp 15054 89
all 15055
imp 15056 89
* 1 15053
+ 15058 2704
= 4294 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 15057 15064
imp 15065 89
= 3150 278
imp 6038 2309
all 15068
all 15069
imp 15070 89
imp 15067 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 15066 15080
imp 15081 89
imp 15082 89
imp 15051 15083
imp 15084 89
imp 15085 89
imp 14970 15086
imp 15087 89
imp 15088 89
imp 14955 15089
imp 15090 89
= 4294 278
imp 1826 8968
all 15093
all 15094
imp 15095 1845
imp 15096 89
imp 15097 89
imp 472 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 1958
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 372 15114
imp 6251 15115
all 15116
all 15117
imp 15118 89
imp 15092 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
* 51 4294
s 15128
= 12364 15129
imp 15130 89
all 15131
imp 15132 89
* 1 15129
+ 15134 3879
= 4322 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15133 15140
imp 15141 89
= 503 5797
imp 15143 89
all 15144
imp 15145 89
* 326 5381
s 15147
= 190 15148
imp 15149 89
all 15150
imp 15151 89
* 1 15148
+ 15153 17
= 3976 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
* 2015 5381
s 15162
= 7 15163
imp 15164 89
all 15165
imp 15166 89
* 1 15163
+ 15168 5
= 3976 15169
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15167 15174
imp 15175 89
= 190 14268
imp 15177 89
all 15178
imp 15179 89
= 2056 6686
imp 15181 89
all 15182
imp 15183 89
imp 15184 2065
imp 15185 89
imp 15186 89
imp 2055 15187
imp 15188 89
imp 15189 2212
imp 15189 89
imp 15191 2261
imp 15192 89
imp 15190 15193
imp 15194 89
imp 372 15195
imp 15180 15196
all 15197
all 15198
imp 15199 89
imp 2032 15200
imp 15201 89
imp 15202 89
imp 2031 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15176 15217
imp 15161 15218
imp 15146 15219
all 15220
all 15221
all 15222
* 5291 4294
s 15224
= 7 15225
imp 15226 89
all 15227
imp 15228 89
* 1 15225
+ 15230 5
= 4322 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15229 15236
imp 15237 89
imp 6251 2309
all 15239
all 15240
imp 15241 89
imp 3059 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15238 15251
imp 15252 89
imp 15253 89
imp 15223 15254
imp 15255 89
imp 15256 89
imp 15142 15257
imp 15258 89
imp 15259 89
imp 15127 15260
imp 15261 89
= 3591 14854
imp 15263 89
all 15264
imp 15265 89
s 9262
= 3622 15267
imp 15268 89
all 15269
imp 15270 89
v n44
= 59 15272
imp 15273 89
all 15274
imp 15275 89
imp 15276 3639
imp 1337 15277
imp 3631 15278
all 15279
* 2034 9183
s 15281
= 2340 15282
imp 15283 89
all 15284
imp 15285 89
* 1 15282
+ 15287 264
= 9262 15288
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 15286 15293
imp 15294 89
imp 15295 3671
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15295 3697
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 3712
imp 15303 15312
imp 15280 15313
imp 15271 15314
imp 3619 15315
imp 3615 15316
imp 3611 15317
imp 15266 15318
all 15319
all 15320
all 15321
all 15322
all 15323
all 15324
all 15325
all 15326
all 15327
all 15328
all 15329
all 15330
all 15331
all 15332
all 15333
imp 15262 15334
imp 1826 9044
all 15336
all 15337
imp 15338 1845
imp 15339 89
imp 15340 89
imp 472 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 1958
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 372 15357
imp 6436 15358
all 15359
all 15360
imp 15361 89
imp 2896 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
* 51 4322
s 15371
= 190 15372
imp 15373 89
all 15374
imp 15375 89
* 1 15372
+ 15377 17
= 5290 15378
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 15376 15383
imp 15384 89
= 503 5503
imp 15386 89
all 15387
imp 15388 89
* 326 3976
s 15390
= 190 15391
imp 15392 89
all 15393
imp 15394 89
* 1 15391
+ 15396 17
= 5797 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15395 15402
imp 15403 89
* 2015 3976
s 15405
= 7 15406
imp 15407 89
all 15408
imp 15409 89
* 1 15406
+ 15411 5
= 5797 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15410 15417
imp 15418 89
= 190 14407
imp 15420 89
all 15421
imp 15422 89
= 2056 8877
imp 15424 89
all 15425
imp 15426 89
imp 15427 2065
imp 15428 89
imp 15429 89
imp 2055 15430
imp 15431 89
imp 15432 2212
imp 15432 89
imp 15434 2261
imp 15435 89
imp 15433 15436
imp 15437 89
imp 372 15438
imp 15423 15439
all 15440
all 15441
imp 15442 89
imp 2032 15443
imp 15444 89
imp 15445 89
imp 2031 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15419 15460
imp 15404 15461
imp 15389 15462
all 15463
all 15464
all 15465
* 5382 4322
s 15467
= 7 15468
imp 15469 89
all 15470
imp 15471 89
* 1 15468
+ 15473 5
= 5290 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15472 15479
imp 15480 89
imp 6436 2309
all 15482
all 15483
imp 15484 89
imp 3059 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
imp 15481 15494
imp 15495 89
imp 15496 89
imp 15466 15497
imp 15498 89
imp 15499 89
imp 15385 15500
imp 15501 89
imp 15502 89
imp 15370 15503
imp 15504 89
= 3591 15267
imp 15506 89
all 15507
imp 15508 89
s 15272
= 3622 15510
imp 15511 89
all 15512
imp 15513 89
v n45
= 59 15515
imp 15516 89
all 15517
imp 15518 89
imp 15519 3639
imp 1337 15520
imp 3631 15521
all 15522
* 2034 9262
s 15524
= 2340 15525
imp 15526 89
all 15527
imp 15528 89
* 1 15525
+ 15530 264
= 15272 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15529 15536
imp 15537 89
imp 15538 3671
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15538 3697
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15554 3712
imp 15546 15555
imp 15523 15556
imp 15514 15557
imp 3619 15558
imp 3615 15559
imp 3611 15560
imp 15509 15561
all 15562
all 15563
all 15564
all 15565
all 15566
all 15567
all 15568
all 15569
all 15570
all 15571
all 15572
all 15573
all 15574
all 15575
all 15576
imp 15505 15577
all 15578
imp 1826 9121
all 15580
all 15581
imp 15582 1845
imp 15583 89
imp 15584 89
imp 472 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 15593 1958
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 372 15601
imp 6598 15602
all 15603
all 15604
imp 15605 89
imp 2896 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
= 5381 2959
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 2957 15619
imp 15620 89
= 503 5696
imp 15622 89
all 15623
imp 15624 89
= 5503 2974
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 2972 15630
imp 15631 89
= 5503 2989
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 2987 15637
imp 15638 89
= 190 14544
imp 15640 89
all 15641
imp 15642 89
= 2056 8952
imp 15644 89
all 15645
imp 15646 89
imp 15647 2065
imp 15648 89
imp 15649 89
imp 2055 15650
imp 15651 89
imp 15652 2212
imp 15652 89
imp 15654 2261
imp 15655 89
imp 15653 15656
imp 15657 89
imp 372 15658
imp 15643 15659
all 15660
all 15661
imp 15662 89
imp 2032 15663
imp 15664 89
imp 15665 89
imp 2031 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15639 15680
imp 15632 15681
imp 15625 15682
all 15683
all 15684
all 15685
* 5459 133
s 15687
= 7 15688
imp 15689 89
all 15690
imp 15691 89
* 1 15688
+ 15693 5
= 5381 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15692 15699
imp 15700 89
imp 6598 2309
all 15702
all 15703
imp 15704 89
imp 3059 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
imp 15701 15714
imp 15715 89
imp 15716 89
imp 15686 15717
imp 15718 89
imp 15719 89
imp 15621 15720
imp 15721 89
imp 15722 89
imp 15614 15723
imp 15724 89
= 3591 15510
imp 15726 89
all 15727
imp 15728 89
s 15515
= 3622 15730
imp 15731 89
all 15732
imp 15733 89
v n46
= 59 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 3639
imp 1337 15740
imp 3631 15741
all 15742
= 15515 3651
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 3649 15748
imp 15749 89
imp 15750 3671
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15750 3697
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15766 3712
imp 15758 15767
imp 15743 15768
imp 15734 15769
imp 3619 15770
imp 3615 15771
imp 3611 15772
imp 15729 15773
all 15774
all 15775
all 15776
all 15777
all 15778
all 15779
all 15780
all 15781
all 15782
all 15783
all 15784
all 15785
all 15786
all 15787
all 15788
imp 15725 15789
all 15790
all 15791
= 190 13990
imp 15793 89
all 15794
imp 15795 89
imp 1826 9199
all 15797
all 15798
imp 15799 1845
imp 15800 89
imp 15801 89
imp 472 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 1958
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 372 15818
imp 15796 15819
all 15820
all 15821
imp 15822 89
imp 2896 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
= 503 5933
imp 15832 89
all 15833
imp 15834 89
= 190 14679
imp 15836 89
all 15837
imp 15838 89
= 2056 9028
imp 15840 89
all 15841
imp 15842 89
imp 15843 2065
imp 15844 89
imp 15845 89
imp 2055 15846
imp 15847 89
imp 15848 2212
imp 15848 89
imp 15850 2261
imp 15851 89
imp 15849 15852
imp 15853 89
imp 372 15854
imp 15839 15855
all 15856
all 15857
imp 15858 89
imp 2032 15859
imp 15860 89
imp 15861 89
imp 2031 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 2996 15876
imp 2981 15877
imp 15835 15878
all 15879
all 15880
all 15881
* 5798 133
s 15883
= 7 15884
imp 15885 89
all 15886
imp 15887 89
* 1 15884
+ 15889 5
= 148 15890
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 15888 15895
imp 15896 89
imp 15796 2309
all 15898
all 15899
imp 15900 89
imp 3059 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15897 15910
imp 15911 89
imp 15912 89
imp 15882 15913
imp 15914 89
imp 15915 89
imp 2966 15916
imp 15917 89
imp 15918 89
imp 15831 15919
imp 15920 89
= 3591 15730
imp 15922 89
all 15923
imp 15924 89
s 15735
= 3622 15926
imp 15927 89
all 15928
imp 15929 89
v n47
= 59 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 3639
imp 1337 15936
imp 3631 15937
all 15938
imp 15939 3714
imp 15930 15940
imp 3619 15941
imp 3615 15942
imp 3611 15943
imp 15925 15944
all 15945
all 15946
all 15947
all 15948
all 15949
all 15950
all 15951
all 15952
all 15953
all 15954
all 15955
all 15956
all 15957
all 15958
all 15959
imp 15921 15960
all 15961
all 15962
all 15963
imp 1826 9278
all 15965
all 15966
imp 15967 1845
imp 15968 89
imp 15969 89
imp 472 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 1958
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 372 15986
imp 15008 15987
all 15988
all 15989
imp 15990 89
imp 2896 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
= 190 14781
imp 16000 89
all 16001
imp 16002 89
= 2056 9105
imp 16004 89
all 16005
imp 16006 89
imp 16007 2065
imp 16008 89
imp 16009 89
imp 2055 16010
imp 16011 89
imp 16012 2212
imp 16012 89
imp 16014 2261
imp 16015 89
imp 16013 16016
imp 16017 89
imp 372 16018
imp 16003 16019
all 16020
all 16021
imp 16022 89
imp 2032 16023
imp 16024 89
imp 16025 89
imp 2031 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 2996 16040
imp 2981 16041
imp 2639 16042
all 16043
all 16044
all 16045
imp 15008 2309
all 16047
all 16048
imp 16049 89
imp 3059 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 3058 16059
imp 16060 89
imp 16061 89
imp 16046 16062
imp 16063 89
imp 16064 89
imp 2966 16065
imp 16066 89
imp 16067 89
imp 15999 16068
imp 16069 89
s 15931
= 3622 16071
imp 16072 89
all 16073
imp 16074 89
v n48
= 59 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 3639
imp 1337 16081
imp 3631 16082
all 16083
imp 16084 3714
imp 16075 16085
imp 3619 16086
imp 3615 16087
imp 3611 16088
imp 3596 16089
all 16090
all 16091
all 16092
all 16093
all 16094
all 16095
all 16096
all 16097
all 16098
all 16099
all 16100
all 16101
all 16102
all 16103
all 16104
imp 16070 16105
all 16106
all 16107
all 16108
all 16109
* 5 15272
s 16111
+ 16112 1
= 16113 485
imp 16114 89
all 16115
imp 16116 89
+ 490 16111
= 148 16118
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 16117 16123
imp 16124 89
imp 372 16125
imp 1826 16126
all 16127
all 16128
imp 16129 1845
imp 16130 89
imp 16131 89
imp 472 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 1958
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
imp 372 16148
imp 2900 16149
all 16150
all 16151
imp 16152 89
imp 2896 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 3081
imp 16162 89
imp 16163 3735
all 16164
all 16165
all 16166
all 16167
all 16168
spec 3742 5290 3859
spec 16169 4322 16170
spec 16110 4294 16171
spec 15964 3879 16172
spec 15792 3150 16173
spec 15579 2704 16174
spec 15335 2071 16175
mp 15091 16176 3859
spec 14919 2447 16177
spec 14849 3592 16178
spec 14771 1893 16179
spec 14651 305 16180
spec 14518 148 16181
spec 14381 133 16182
spec 14242 17 16183
spec 14104 5 16184
spec 13964 1 16185
spec 13851 2076 16186
spec 13760 1995 16187
spec 13654 1039 16188
spec 13565 536 16189
spec 13475 479 16190
spec 13388 473 16191
mp 5289 16192 12715
mp 12804 16193 3859
spec 107 3592 3859
mp 13315 16194 16195
mp 3619 16196 12740
= 7 5382
imp 16198 89
all 16199
imp 16200 89
subst 16201 1899 11433 12739 3859
mp 13311 16197 16202
mp 12262 16203 12885
mp 11463 16204 3859
* 326 5
s 16206
= 4751 16207
imp 16208 89
all 16209
imp 16210 89
* 1 16207
+ 16212 4749
= 17 16213
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
imp 16211 16218
imp 16219 89
imp 16220 89
imp 5401 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
subst 16229 1899 11433 12739 3859
mp 13305 16205 16230
mp 12138 13279 16231
intro 16232
mp 11479 3859 3859
intro 16234
intro 16235
mp 11481 3859 16236
intro 16237
dne 16238
mp 11479 16233 16239
intro 16240
mp 11463 3859 3859
intro 16242
intro 16243
mp 11481 3859 16244
intro 16245
dne 16246
mp 11463 16241 16247
intro 16248
mp 11482 3859 3859
intro 16250
intro 16251
mp 11484 3859 16252
intro 16253
dne 16254
mp 11482 16249 16255
intro 16256
mp 11455 3859 3859
intro 16258
intro 16259
mp 11484 3859 16260
intro 16261
dne 16262
mp 11455 16257 16263
intro 16264
mp 11485 3859 3859
intro 16266
intro 16267
mp 11487 3859 16268
intro 16269
dne 16270
mp 11485 16265 16271
intro 16272
mp 11434 3859 3859
intro 16274
intro 16275
mp 11487 3859 16276
intro 16277
dne 16278
mp 11434 16273 16279
intro 16280
mp 11488 16281 3859
mp 12131 3859 16282
intro 16283
gen 16284
mp 11490 3859 16285
intro 16286
dne 16287
mp 12127 3859 16288
intro 16289
gen 16290
mp 11493 3859 16291
intro 16292
dne 16293
mp 4286 3859 16294
intro 16295
gen 16296
mp 11496 3859 16297
intro 16298
dne 16299
mp 4256 3859 16300
intro 16301
gen 16302
mp 11499 3859 16303
intro 16304
dne 16305
mp 4225 3859 16306
intro 16307
gen 16308
mp 11502 3859 16309
intro 16310
dne 16311
mp 3963 3859 16312
intro 16313
gen 16314
mp 11505 3859 16315
intro 16316
dne 16317
mp 3958 3859 16318
intro 16319
gen 16320
mp 11508 3859 16321
intro 16322
dne 16323
mp 3918 3859 16324
intro 16325
gen 16326
mp 11511 3859 16327
intro 16328
dne 16329
mp 3865 3859 16330
intro 16331
gen 16332
mp 11514 3859 16333
intro 16334
dne 16335
mp 12123 3859 16336
intro 16337
gen 16338
mp 11517 3859 16339
intro 16340
dne 16341
mp 12119 3859 16342
intro 16343
gen 16344
mp 11520 3859 16345
intro 16346
dne 16347
mp 10987 3859 16348
intro 16349
gen 16350
mp 11523 3859 16351
intro 16352
dne 16353
mp 3398 3859 16354
intro 16355
gen 16356
mp 11526 12115 16357
intro 16358
dne 16359
intro 16360
mp 11426 3859 3859
intro 16362
intro 16363
mp 11428 3859 16364
intro 16365
dne 16366
mp 11426 16361 16367
intro 16368
mp 11422 3859 3859
intro 16370
intro 16371
mp 11428 3859 16372
intro 16373
dne 16374
mp 11422 16369 16375
intro 16376
mp 11429 3859 3859
intro 16378
intro 16379
mp 11431 3859 16380
intro 16381
dne 16382
mp 11429 16377 16383
intro 16384
mp 11417 3859 3859
intro 16386
intro 16387
mp 11431 3859 16388
intro 16389
dne 16390
mp 11417 16385 16391
intro 16392
mp 11432 16393 3859
mp 3775 3859 16394
intro 16395
mp 11529 12108 16396
intro 16397
dne 16398
intro 16399
* 6825 2074
s 16401
= 2340 16402
imp 16403 89
all 16404
imp 16405 89
* 1 16402
+ 16407 264
= 2094 16408
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 16406 16413
imp 16414 89
imp 16415 4537
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
= 2056 536
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
imp 3004 16428
imp 16429 89
imp 16430 89
imp 2055 16431
imp 16432 89
= 2073 2447
= 2730 5340
imp 16435 89
all 16436
imp 16437 89
+ 5345 2728
= 17 16439
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
imp 16438 16444
imp 16445 89
imp 16446 89
imp 5401 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 5401 2784
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 2165
imp 16464 89
imp 16465 89
imp 16455 16466
imp 16467 89
imp 16468 89
imp 16434 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 16433 16510
imp 16433 89
imp 3434 4537
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 2259
imp 16521 89
imp 16512 16522
imp 16523 89
imp 16511 16524
imp 16525 89
imp 16423 16526
imp 3418 16527
imp 11993 16528
imp 10162 16529
= 3959 10342
imp 16531 89
all 16532
imp 16533 89
+ 10347 2076
= 2074 16535
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 16534 16540
imp 16541 89
imp 9995 10359
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 16542 16551
imp 16552 89
imp 16553 89
imp 10340 16554
imp 16555 89
imp 16556 89
imp 10263 16557
imp 16558 89
imp 16559 89
imp 10251 16560
imp 16561 89
= 3954 2094
imp 16563 89
all 16564
imp 16565 89
* 6887 2094
s 16567
= 2340 16568
imp 16569 89
all 16570
imp 16571 89
* 1 16568
+ 16573 264
= 3627 16574
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 16572 16579
imp 16580 89
imp 16581 679
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
= 457 2044
imp 16590 89
all 16591
imp 16592 89
= 59 3419
imp 16594 89
all 16595
imp 16596 89
= 1 2044
imp 1319 16598
imp 16597 16599
all 16600
imp 16601 89
imp 16593 16602
imp 16603 89
* 2044 1
= 16605 3627
imp 16606 89
all 16607
imp 16608 89
= 16605 17
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 16609 16614
imp 16615 89
imp 16616 89
imp 16604 16617
imp 16618 89
* 4813 1893
= 16620 2074
imp 12336 2746
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 12336 2784
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 2165
imp 16638 89
imp 16639 89
imp 16629 16640
imp 16641 89
imp 16642 89
imp 16621 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16619 16684
imp 16619 89
imp 11667 679
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 2259
imp 16695 89
imp 16686 16696
imp 16697 89
imp 16685 16698
imp 16699 89
imp 16589 16700
imp 7032 16701
imp 16566 16702
imp 16562 16703
all 16704
= 2074 278
imp 16706 10460
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
= 4252 10164
imp 16715 89
all 16716
imp 16717 89
+ 10169 2126
= 2094 16719
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
imp 16718 16724
imp 16725 89
= 4221 10559
imp 16727 89
all 16728
imp 16729 89
+ 10564 1893
= 2094 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16730 16736
imp 16737 89
imp 10212 10576
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 16738 16747
imp 16748 89
imp 16749 89
imp 10557 16750
imp 16751 89
imp 16752 89
imp 16726 16753
imp 16754 89
imp 16755 89
imp 16714 16756
imp 16757 89
* 1279 3627
s 16759
= 2340 16760
imp 16761 89
all 16762
imp 16763 89
* 1 16760
+ 16765 264
= 2033 16766
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
imp 16764 16771
imp 16772 89
imp 16773 679
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
= 331 2033
imp 16782 89
all 16783
imp 16784 89
imp 16785 2690
imp 16786 89
imp 16787 89
imp 2681 16788
imp 16789 89
* 2549 3976
s 16791
= 2340 16792
imp 16793 89
all 16794
imp 16795 89
* 1 16792
+ 16797 264
= 5797 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
imp 16805 2746
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16805 2784
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 2165
imp 16822 89
imp 16823 89
imp 16813 16824
imp 16825 89
imp 16826 89
imp 2697 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16790 16868
imp 16790 89
* 306 3627
s 16871
= 2340 16872
imp 16873 89
all 16874
imp 16875 89
* 1 16872
+ 16877 264
= 2033 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16876 16883
imp 16884 89
imp 16885 679
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 2259
imp 16894 89
imp 16870 16895
imp 16896 89
imp 16869 16897
imp 16898 89
imp 16781 16899
imp 2038 16900
imp 9796 16901
imp 16758 16902
all 16903
all 16904
= 2094 278
imp 16906 10638
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
= 4282 10381
imp 16915 89
all 16916
imp 16917 89
+ 10386 2074
= 3627 16919
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
imp 16918 16924
imp 16925 89
* 326 2096
s 16927
= 190 16928
imp 16929 89
all 16930
imp 16931 89
* 1 16928
+ 16933 17
= 1899 16934
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 16932 16939
imp 16940 89
* 2015 2096
s 16942
= 7 16943
imp 16944 89
all 16945
imp 16946 89
* 1 16943
+ 16948 5
= 1899 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16947 16954
imp 16955 89
imp 16956 10708
imp 16941 16957
imp 10657 16958
all 16959
all 16960
all 16961
* 2034 2094
s 16963
= 304 16964
imp 16965 89
all 16966
imp 16967 89
* 1 16964
+ 16969 148
= 3627 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16968 16975
imp 16976 89
imp 1892 10733
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16977 16986
imp 16987 89
imp 16988 89
imp 16962 16989
imp 16990 89
imp 16991 89
imp 16926 16992
imp 16993 89
imp 16994 89
imp 16914 16995
imp 16996 89
* 1279 2033
s 16998
= 2340 16999
imp 17000 89
all 17001
imp 17002 89
* 1 16999
+ 17004 264
= 2096 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17003 17010
imp 17011 89
imp 17012 679
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
= 331 2096
imp 17021 89
all 17022
imp 17023 89
imp 17024 2690
imp 17025 89
imp 17026 89
imp 2681 17027
imp 17028 89
* 2549 5797
s 17030
= 2340 17031
imp 17032 89
all 17033
imp 17034 89
* 1 17031
+ 17036 264
= 5503 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17035 17042
imp 17043 89
imp 17044 2746
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17044 2784
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 17060 2165
imp 17061 89
imp 17062 89
imp 17052 17063
imp 17064 89
imp 17065 89
imp 2697 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17029 17107
imp 17029 89
* 306 2033
s 17110
= 2340 17111
imp 17112 89
all 17113
imp 17114 89
* 1 17111
+ 17116 264
= 2096 17117
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
imp 17115 17122
imp 17123 89
imp 17124 679
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17132 2259
imp 17133 89
imp 17109 17134
imp 17135 89
imp 17108 17136
imp 17137 89
imp 17020 17138
imp 2553 17139
imp 10050 17140
imp 16997 17141
all 17142
all 17143
all 17144
imp 2442 10802
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
= 2499 10598
imp 17154 89
all 17155
imp 17156 89
+ 10603 305
= 2033 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17157 17163
imp 17164 89
* 326 1899
s 17166
= 190 17167
imp 17168 89
all 17169
imp 17170 89
* 1 17167
+ 17172 17
= 2447 17173
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 17171 17178
imp 17179 89
* 2015 1899
s 17181
= 7 17182
imp 17183 89
all 17184
imp 17185 89
* 1 17182
+ 17187 5
= 2447 17188
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 17186 17193
imp 17194 89
imp 17195 10851
imp 17180 17196
imp 10814 17197
all 17198
all 17199
all 17200
* 2549 3627
s 17202
= 304 17203
imp 17204 89
all 17205
imp 17206 89
* 1 17203
+ 17208 148
= 2033 17209
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
imp 17207 17214
imp 17215 89
imp 1892 10876
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
imp 17216 17225
imp 17226 89
imp 17227 89
imp 17201 17228
imp 17229 89
imp 17230 89
imp 17165 17231
imp 17232 89
imp 17233 89
imp 17153 17234
imp 17235 89
* 1279 2096
s 17237
= 2340 17238
imp 17239 89
all 17240
imp 17241 89
* 1 17238
+ 17243 264
= 1899 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17242 17249
imp 17250 89
imp 17251 679
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
= 331 1899
imp 17260 89
all 17261
imp 17262 89
imp 17263 2690
imp 17264 89
imp 17265 89
imp 2681 17266
imp 17267 89
* 2549 5503
s 17269
= 2340 17270
imp 17271 89
all 17272
imp 17273 89
* 1 17270
+ 17275 264
= 5696 17276
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 17274 17281
imp 17282 89
imp 17283 2746
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17283 2784
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 2165
imp 17300 89
imp 17301 89
imp 17291 17302
imp 17303 89
imp 17304 89
imp 2697 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17268 17346
imp 17268 89
* 306 2096
s 17349
= 2340 17350
imp 17351 89
all 17352
imp 17353 89
* 1 17350
+ 17355 264
= 1899 17356
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
imp 17354 17361
imp 17362 89
imp 17363 679
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17371 2259
imp 17372 89
imp 17348 17373
imp 17374 89
imp 17347 17375
imp 17376 89
imp 17259 17377
imp 9999 17378
imp 10267 17379
imp 17236 17380
all 17381
all 17382
all 17383
all 17384
imp 2442 5546
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
= 2096 2507
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 2505 17398
imp 17399 89
= 2071 2526
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
imp 2524 17405
imp 17406 89
= 2071 2541
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 2539 17412
imp 17413 89
imp 17414 5644
imp 17407 17415
imp 5573 17416
all 17417
all 17418
all 17419
* 4726 473
s 17421
= 304 17422
imp 17423 89
all 17424
imp 17425 89
* 1 17422
+ 17427 148
= 2096 17428
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 17426 17433
imp 17434 89
imp 1892 5670
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 17435 17444
imp 17445 89
imp 17446 89
imp 17420 17447
imp 17448 89
imp 17449 89
imp 17400 17450
imp 17451 89
imp 17452 89
imp 17393 17453
imp 17454 89
= 2447 2651
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 2649 17460
imp 17461 89
imp 17462 679
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
= 331 2447
imp 17471 89
all 17472
imp 17473 89
imp 17474 2690
imp 17475 89
imp 17476 89
imp 2681 17477
imp 17478 89
= 5933 2706
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 2703 17484
imp 17485 89
imp 17486 2746
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17486 2784
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 2165
imp 17503 89
imp 17504 89
imp 17494 17505
imp 17506 89
imp 17507 89
imp 2697 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17479 17549
imp 17479 89
= 2447 2849
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 2847 17556
imp 17557 89
imp 17558 679
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 2259
imp 17567 89
imp 17551 17568
imp 17569 89
imp 17550 17570
imp 17571 89
imp 17470 17572
imp 10216 17573
imp 10484 17574
imp 17455 17575
all 17576
all 17577
all 17578
all 17579
all 17580
imp 2442 5739
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 2548 5839
imp 2533 17590
imp 5766 17591
all 17592
all 17593
all 17594
* 3592 473
s 17596
= 304 17597
imp 17598 89
all 17599
imp 17600 89
* 1 17597
+ 17602 148
= 479 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17601 17608
imp 17609 89
imp 1892 5864
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
imp 17610 17619
imp 17620 89
imp 17621 89
imp 17595 17622
imp 17623 89
imp 17624 89
imp 2514 17625
imp 17626 89
imp 17627 89
imp 17589 17628
imp 17629 89
= 331 2071
imp 17631 89
all 17632
imp 17633 89
imp 17634 2690
imp 17635 89
imp 17636 89
imp 2681 17637
imp 17638 89
imp 17639 2839
imp 17639 89
imp 17641 2866
imp 17642 89
imp 17640 17643
imp 17644 89
imp 2666 17645
imp 10433 17646
imp 10657 17647
imp 17630 17648
all 17649
all 17650
all 17651
all 17652
all 17653
all 17654
imp 2442 5976
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 2548 6075
imp 2533 17664
imp 2518 17665
all 17666
all 17667
all 17668
imp 1892 6100
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 2611 17678
imp 17679 89
imp 17680 89
imp 17669 17681
imp 17682 89
imp 17683 89
imp 2514 17684
imp 17685 89
imp 17686 89
imp 17663 17687
imp 17688 89
= 331 2704
imp 17690 89
all 17691
imp 17692 89
imp 17693 2690
imp 17694 89
imp 17695 89
imp 2681 17696
imp 17697 89
imp 17698 2839
imp 17698 89
imp 17700 2866
imp 17701 89
imp 17699 17702
imp 17703 89
imp 2666 17704
imp 9658 17705
imp 2639 17706
imp 17689 17707
all 17708
all 17709
all 17710
all 17711
all 17712
all 17713
all 17714
imp 2446 6209
all 17716
all 17717
imp 17718 89
imp 2442 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 2633
imp 17728 89
imp 17729 2873
all 17730
all 17731
all 17732
all 17733
all 17734
all 17735
all 17736
all 17737
spec 2883 2074 3859
spec 17738 2126 17739
spec 17715 1893 17740
spec 17655 2076 17741
spec 17581 1995 17742
spec 17385 1039 17743
spec 17145 536 17744
spec 16905 479 17745
spec 16705 473 17746
spec 16530 2239 17747
mp 9912 17748 3859
mp 11989 17749 12027
mp 3102 17750 3859
mp 9447 17751 3859
mp 11569 16400 17752
intro 17753
intro 17754
intro 17755
intro 17756
intro 17757
gen 17758
gen 17759
gen 17760
gen 17761
gen 17762
gen 17763
gen 17764
intro 17765
gen 17766
mp 9461 11402 17767
intro 17768
gen 17769
gen 17770
gen 17771
gen 17772
gen 17773
gen 17774
gen 17775
mp 3796 9411 17776
intro 17777
= 133 214
imp 17779 89
all 17780
spec 426 17 3859
spec 7149 17 7154
mp 4454 17783 7156
mp 3747 17784 3859
mp 905 17782 17785
+ 167 133
s 17787
+ 17788 1
= 17789 1601
imp 17790 89
all 17791
imp 17792 89
+ 1215 148
s 17794
+ 17795 1
= 17796 5
imp 17797 89
all 17798
imp 17799 89
+ 5 17
+ 70 17801
+ 17 133
+ 169 17803
+ 583 17
= 17804 17805
= 1 148
refl 133
law 17808
subst 17807 133 214 3859 17809
= 17804 1
* 1 17
+ 17812 17801
* 214 17
+ 17814 5
* 6 133
+ 17816 17
= 1 17817
= 17817 1
+ 17812 17
+ 17820 5
+ 1307 133
+ 17822 17
= 17823 1
+ 17812 18
+ 1307 274
+ 1307 1
= 17826 17827
+ 1 133
= 134 17829
spec 15 17 3859
spec 17830 5 17831
refl 17825
law 17833
subst 17828 18 17801 17832 17834
+ 17822 1
+ 1307 134
= 17836 17837
+ 1736 5
+ 17839 1
+ 1736 8
= 17840 17841
all 17842
spec 23 17812 3859
spec 17843 17 17844
spec 17838 5 17845
subst 17824 17825 17813 17835 17846
= 17817 42
= 17816 1
* 421 17
+ 51 5
* 17851 133
= 17852 1
+ 17 17812
spec 17830 17812 17831
* 51 17
+ 17856 17812
+ 2952 1307
+ 1 1307
= 17858 17859
spec 56 17 3859
refl 17857
law 17862
subst 17860 17856 17 17861 17863
* 17851 1
+ 55 59
= 17865 17866
all 17867
spec 80 51 3859
spec 17868 1 17869
spec 17867 17 17870
subst 17853 17857 17854 17864 17871
subst 17853 17854 17820 17855 17872
= 17816 583
= 6 1
+ 1 51
spec 15 1 3859
spec 14 51 17877
+ 5 51
= 1 17879
= 17879 1
+ 1 0
s 17882
+ 5 0
s 17884
= 17885 214
add0 1
law 17887
refl 17883
law 17889
subst 17886 17882 1 17888 17890
addS 1 0
law 17892
subst 17881 17883 214 17891 17893
refl 17876
law 17895
subst 17880 17876 214 17894 17896
subst 17875 17876 421 17878 17897
refl 17814
law 17899
subst 17874 214 421 17898 17900
subst 17849 17850 17820 17873 17901
refl 17815
law 17903
subst 17848 17814 17820 17902 17904
subst 17819 17821 17813 17847 17905
subst 17818 17815 17813 17906 17904
+ 1 17803
= 17804 17908
= 726 583
spec 66 17 3859
spec 17910 1 17911
refl 17802
law 17913
subst 17909 70 17812 17912 17914
subst 17811 17813 17815 17907 17915
subst 17806 214 133 17810 17916
+ 133 148
+ 167 17918
= 7 17919
imp 17920 89
all 17921
imp 17922 89
+ 59 17801
+ 69 17803
+ 17812 133
= 17925 17926
= 17925 1
+ 64 17801
* 214 5
+ 17930 17
* 6 17
+ 17932 133
= 1 17933
= 17933 1
+ 64 5
+ 17936 17
+ 3561 17
+ 17938 1
+ 3561 25
= 17939 17940
+ 1741 5
+ 17942 1
+ 1741 8
= 17943 17944
all 17945
spec 23 64 3859
spec 17946 5 17947
spec 17941 17 17948
= 17933 17829
= 17932 1
* 421 5
* 17851 17
= 17953 1
+ 5 64
= 25 42
spec 15 5 3859
spec 17956 64 17957
+ 458 64
+ 17856 3561
+ 1 3561
= 17960 17961
spec 56 5 3859
refl 17959
law 17964
subst 17962 458 5 17963 17965
spec 17867 5 17870
subst 17954 17959 17955 17966 17967
subst 17954 17955 17936 17958 17968
= 17932 17812
refl 17930
law 17971
subst 17970 214 421 17898 17972
subst 17951 17952 17936 17969 17973
refl 17931
law 17975
subst 17950 17930 17936 17974 17976
subst 17935 17937 17929 17949 17977
subst 17934 17931 17929 17978 17976
= 17925 17908
= 70 17812
spec 66 5 3859
spec 17981 1 17982
refl 17924
law 17984
subst 17980 59 64 17983 17985
subst 17928 17929 17931 17979 17986
subst 17927 214 133 17810 17987
+ 17803 1
= 17989 17803
imp 17990 89
all 17991
imp 17992 89
+ 834 1
= 17994 169
imp 17995 89
all 17996
imp 17997 89
s 780
+ 17999 1
= 18000 167
imp 18001 89
all 18002
imp 18003 89
+ 17918 1
= 18005 5
imp 18006 89
all 18007
imp 18008 89
+ 780 17918
s 18010
+ 18011 1
+ 167 5
= 18012 18013
imp 18014 89
all 18015
imp 18016 89
imp 18009 18017
imp 18004 18018
s 1600
+ 18020 1
= 18021 1215
imp 18022 89
all 18023
imp 18024 89
s 1601
+ 18026 1
+ 1215 5
= 18027 18028
imp 18029 89
all 18030
imp 18031 89
imp 129 18032
imp 18025 18033
all 18034
* 305 148
s 18036
+ 18037 1
= 18038 133
imp 18039 89
all 18040
imp 18041 89
+ 18036 17
s 18043
+ 18044 1
= 18045 156
imp 18046 89
all 18047
imp 18048 89
imp 129 18049
imp 18042 18050
all 18051
all 18052
spec 1817 59 3859
spec 18053 70 18054
spec 18035 17801 18055
spec 18019 17801 18056
= 18000 1504
imp 18058 89
all 18059
imp 18060 89
imp 129 18061
imp 649 18062
imp 3775 18063
= 1259 1471
imp 18065 89
all 18066
imp 18067 89
imp 129 18068
imp 649 18069
imp 3398 18070
all 18071
= 2499 133
imp 18073 89
all 18074
imp 18075 89
* 305 17
s 18077
+ 18078 1
= 18079 169
imp 18080 89
all 18081
imp 18082 89
imp 129 18083
imp 649 18084
imp 18076 18085
all 18086
all 18087
spec 1269 5 3859
spec 18088 17 18089
spec 18072 1 18090
spec 18064 1 18091
mp 1056 18092 3859
= 457 6
imp 18094 89
all 18095
imp 18096 89
imp 18097 425
spec 740 51 3859
spec 18098 1 18099
subst 1330 133 214 3859 3859
mp 18097 18100 18101
mp 425 18093 18102
spec 107 1 3859
mp 107 18103 18104
mp 17998 18057 18105
spec 107 17801 3859
mp 17993 18106 18107
subst 17923 17924 3748 17988 18108
subst 17800 17802 870 17917 18109
mp 17793 3859 18110
intro 18111
gen 18112
mp 17781 17786 18113
intro 18114
dne 18115
intro 18116
intro 18117
gen 18118
gen 18119
gen 18120
mp 3759 17778 18121
intro 18122
s 2095
+ 18124 1
= 18125 3592
imp 18126 89
all 18127
imp 18128 89
= 18125 2074
imp 18130 89
all 18131
imp 18132 89
= 8 3996
imp 18134 89
all 18135
imp 18136 89
imp 18137 3641
all 18138
s 2034
* 18140 2447
s 18141
= 2340 18142
imp 18143 89
all 18144
imp 18145 89
* 1 18142
+ 18147 264
= 2071 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
imp 18146 18153
imp 18154 89
imp 18155 3671
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 18155 3697
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 18171 3712
imp 18163 18172
imp 18139 18173
imp 3626 18174
imp 3619 18175
imp 18133 18176
imp 3611 18177
imp 18129 18178
all 18179
all 18180
all 18181
all 18182
all 18183
all 18184
all 18185
all 18186
all 18187
all 18188
all 18189
all 18190
all 18191
all 18192
imp 3734 18193
all 18194
= 421 4726
imp 18196 89
all 18197
imp 18198 89
= 3622 3592
imp 18200 89
all 18201
imp 18202 89
imp 1353 7169
all 18204
= 2340 5986
imp 18206 89
all 18207
imp 18208 89
+ 5991 264
= 2447 18210
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
imp 18209 18215
imp 18216 89
imp 18217 3671
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18217 3697
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 3712
imp 18225 18234
imp 18205 18235
imp 18203 18236
imp 3619 18237
imp 4266 18238
imp 3611 18239
imp 18199 18240
all 18241
all 18242
all 18243
all 18244
all 18245
all 18246
all 18247
all 18248
all 18249
all 18250
all 18251
all 18252
all 18253
all 18254
ind 3734
imp 4776 6956
all 18257
all 18258
= 304 2732
imp 18260 89
all 18261
imp 18262 89
+ 2737 148
= 17 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18263 18269
imp 18270 89
imp 18271 89
imp 18259 18272
imp 18273 89
imp 18274 89
imp 472 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
+ 2074 1944
* 18284 18284
+ 18285 2074
+ 51 18286
* 18287 18287
+ 18288 51
+ 1 18289
* 18290 18290
+ 18291 1
= 13692 18292
imp 18293 89
imp 1938 18294
imp 18295 89
imp 18296 89
imp 18283 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
all 18303
= 4808 5847
imp 18305 89
all 18306
imp 18307 89
+ 5852 3627
= 1899 18309
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
imp 18308 18314
imp 18315 89
imp 5498 5864
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 18316 18325
imp 18326 89
imp 18327 89
imp 5845 18328
imp 18329 89
imp 18330 89
imp 5762 18331
imp 18332 89
imp 18333 89
imp 5747 18334
imp 18335 89
* 51 2447
s 18337
= 2340 18338
imp 18339 89
all 18340
imp 18341 89
* 1 18338
+ 18343 264
= 2071 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 18342 18349
imp 18350 89
= 503 3998
imp 18352 89
all 18353
imp 18354 89
+ 4003 133
= 17 18356
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 18355 18361
imp 18362 89
imp 18363 89
imp 18351 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 4859 7048
all 18373
all 18374
= 304 4864
imp 18376 89
all 18377
imp 18378 89
+ 4869 148
= 17 18380
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 18379 18385
imp 18386 89
imp 18387 89
imp 18375 18388
imp 18389 89
imp 18390 89
imp 472 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
+ 2094 1944
* 18400 18400
+ 18401 2094
+ 51 18402
* 18403 18403
+ 18404 51
+ 1 18405
* 18406 18406
+ 18407 1
= 17 18408
imp 18409 89
imp 1938 18410
imp 18411 89
imp 18412 89
imp 18399 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18372 18421
imp 4734 18422
imp 18336 18423
= 1899 278
imp 18425 5976
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
= 4997 5986
imp 18434 89
all 18435
imp 18436 89
+ 5991 2096
= 2447 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 18437 18443
imp 18444 89
= 4901 6083
imp 18446 89
all 18447
imp 18448 89
+ 6088 2033
= 2447 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18449 18455
imp 18456 89
imp 5691 6100
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 18457 18466
imp 18467 89
imp 18468 89
imp 6081 18469
imp 18470 89
imp 18471 89
imp 18445 18472
imp 18473 89
imp 18474 89
imp 18433 18475
imp 18476 89
* 51 2071
s 18478
= 2340 18479
imp 18480 89
all 18481
imp 18482 89
* 1 18479
+ 18484 264
= 2704 18485
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
imp 18483 18490
imp 18491 89
imp 18492 679
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18500 10633
imp 9658 18501
imp 18477 18502
all 18503
= 2447 278
imp 18505 6213
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
= 5095 18338
imp 18514 89
all 18515
imp 18516 89
+ 18343 1899
= 2071 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 18517 18523
imp 18524 89
* 326 3150
s 18526
= 190 18527
imp 18528 89
all 18529
imp 18530 89
* 1 18527
+ 18532 17
= 3879 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 18531 18538
imp 18539 89
* 2015 3150
s 18541
= 7 18542
imp 18543 89
all 18544
imp 18545 89
* 1 18542
+ 18547 5
= 3879 18548
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
imp 18546 18553
imp 18554 89
imp 18555 6288
imp 18540 18556
imp 6232 18557
all 18558
all 18559
all 18560
* 4813 2447
s 18562
= 503 18563
imp 18564 89
all 18565
imp 18566 89
* 1 18563
+ 18568 133
= 2071 18569
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 18567 18574
imp 18575 89
imp 2032 6313
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
imp 18576 18585
imp 18586 89
imp 18587 89
imp 18561 18588
imp 18589 89
imp 18590 89
imp 18525 18591
imp 18592 89
imp 18593 89
imp 18513 18594
imp 18595 89
* 51 2704
s 18597
= 2340 18598
imp 18599 89
all 18600
imp 18601 89
* 1 18598
+ 18603 264
= 3150 18604
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
imp 18602 18609
imp 18610 89
imp 18611 679
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 10797
imp 9830 18620
imp 18596 18621
all 18622
all 18623
imp 1892 6419
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
= 304 18479
imp 18633 89
all 18634
imp 18635 89
+ 18484 148
= 2704 18637
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 18636 18642
imp 18643 89
* 326 3879
s 18645
= 190 18646
imp 18647 89
all 18648
imp 18649 89
* 1 18646
+ 18651 17
= 4294 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 18650 18657
imp 18658 89
* 2015 3879
s 18660
= 7 18661
imp 18662 89
all 18663
imp 18664 89
* 1 18661
+ 18666 5
= 4294 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18665 18672
imp 18673 89
imp 18674 6473
imp 18659 18675
imp 6431 18676
all 18677
all 18678
all 18679
* 4906 2071
s 18681
= 503 18682
imp 18683 89
all 18684
imp 18685 89
* 1 18682
+ 18687 133
= 2704 18688
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 18686 18693
imp 18694 89
imp 2032 6498
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
imp 18695 18704
imp 18705 89
imp 18706 89
imp 18680 18707
imp 18708 89
imp 18709 89
imp 18644 18710
imp 18711 89
imp 18712 89
imp 18632 18713
imp 18714 89
* 51 3150
s 18716
= 2340 18717
imp 18718 89
all 18719
imp 18720 89
* 1 18717
+ 18722 264
= 3879 18723
imp 18724 89
all 18725
imp 18726 89
imp 18727 89
imp 18721 18728
imp 18729 89
imp 18730 679
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 5541
imp 5502 18739
imp 18715 18740
all 18741
all 18742
all 18743
imp 1892 6585
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
= 3150 1987
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 1985 18757
imp 18758 89
= 503 5290
imp 18760 89
all 18761
imp 18762 89
= 4322 2007
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 2005 18768
imp 18769 89
= 4322 2023
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 2021 18775
imp 18776 89
imp 18777 6635
imp 18770 18778
imp 18763 18779
all 18780
all 18781
all 18782
* 5002 305
s 18784
= 503 18785
imp 18786 89
all 18787
imp 18788 89
* 1 18785
+ 18790 133
= 3150 18791
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
imp 18789 18796
imp 18797 89
imp 2032 6645
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 18798 18807
imp 18808 89
imp 18809 89
imp 18783 18810
imp 18811 89
imp 18812 89
imp 18759 18813
imp 18814 89
imp 18815 89
imp 18752 18816
imp 18817 89
= 4294 2348
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 2346 18823
imp 18824 89
imp 18825 679
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 5734
imp 5695 18834
imp 18818 18835
all 18836
all 18837
all 18838
all 18839
imp 5802 6725
all 18841
all 18842
imp 18843 89
imp 1892 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
= 503 5381
imp 18853 89
all 18854
imp 18855 89
= 2056 6376
imp 18857 89
all 18858
imp 18859 89
imp 18860 2065
imp 18861 89
imp 18862 89
imp 2055 18863
imp 18864 89
imp 18865 2212
imp 18865 89
imp 18867 2261
imp 18868 89
imp 18866 18869
imp 18870 89
imp 372 18871
imp 15796 18872
all 18873
all 18874
imp 18875 89
imp 2032 18876
imp 18877 89
imp 18878 89
imp 2031 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 2030 18893
imp 2014 18894
imp 18856 18895
all 18896
all 18897
all 18898
* 5100 305
s 18900
= 503 18901
imp 18902 89
all 18903
imp 18904 89
* 1 18901
+ 18906 133
= 473 18907
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 18905 18912
imp 18913 89
imp 5802 2309
all 18915
all 18916
imp 18917 89
imp 2032 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18914 18927
imp 18928 89
imp 18929 89
imp 18899 18930
imp 18931 89
imp 18932 89
imp 1994 18933
imp 18934 89
imp 18935 89
imp 18852 18936
imp 18937 89
imp 2363 5971
imp 5932 18939
imp 18938 18940
all 18941
all 18942
all 18943
all 18944
all 18945
imp 1892 14947
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 2030 15045
imp 2014 18955
imp 1999 18956
all 18957
all 18958
all 18959
imp 2032 15071
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
imp 2308 18969
imp 18970 89
imp 18971 89
imp 18960 18972
imp 18973 89
imp 18974 89
imp 1994 18975
imp 18976 89
imp 18977 89
imp 18954 18978
imp 18979 89
imp 2363 6208
imp 6169 18981
imp 18980 18982
all 18983
all 18984
all 18985
all 18986
all 18987
all 18988
imp 1898 15115
all 18990
all 18991
imp 18992 89
imp 1892 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 2331
imp 19002 89
imp 2363 6414
imp 2338 19004
imp 19003 19005
all 19006
all 19007
all 19008
all 19009
all 19010
all 19011
all 19012
spec 2412 2447 3859
spec 19013 1899 19014
spec 18989 2096 19015
spec 18946 2033 19016
spec 18840 3627 19017
spec 18744 2094 19018
spec 18624 2074 19019
spec 18504 1893 19020
spec 18424 11543 19021
mp 5690 19022 3859
= 4252 3621
imp 19024 89
all 19025
imp 19026 89
* 2094 2074
s 19028
= 4282 19029
imp 19030 89
all 19031
imp 19032 89
+ 19029 1
= 19034 5
imp 19035 89
all 19036
imp 19037 89
imp 19038 12749
imp 19033 19039
* 2126 1893
s 19041
spec 12762 19042 12763
spec 19040 4726 19043
= 4235 3620
imp 19045 89
all 19046
imp 19047 89
spec 12774 19041 12775
+ 9917 1
= 19050 3620
imp 19051 89
all 19052
imp 19053 89
= 4235 9917
imp 19055 89
all 19056
imp 19057 89
= 4271 10163
imp 19059 89
all 19060
imp 19061 89
+ 10163 1
= 19063 5
imp 19064 89
all 19065
imp 19066 89
imp 19067 11997
imp 19062 19068
= 4133 17
imp 19070 89
all 19071
imp 19072 89
= 4133 5
imp 19074 89
all 19075
imp 19076 89
imp 129 19077
imp 19073 19078
all 19079
spec 146 1893 3859
spec 19080 9474 19081
spec 19069 19041 19082
= 1893 9474
= 2126 1
imp 19085 11997
spec 131 1893 3859
spec 19086 9474 19087
= 1 9917
spec 56 1893 3859
refl 9474
law 19091
subst 19089 9474 1893 19090 19092
mp 19084 19088 19093
mp 19058 19083 19094
+ 3620 1
= 19096 3620
imp 19097 89
all 19098
imp 19099 89
= 19063 19028
imp 19101 89
all 19102
imp 19103 89
+ 19028 1
= 19105 5
imp 19106 89
all 19107
imp 19108 89
imp 19109 19067
imp 19104 19110
+ 10380 1
= 19112 17
imp 19113 89
all 19114
imp 19115 89
= 19112 5
imp 19117 89
all 19118
imp 19119 89
imp 129 19120
imp 19116 19121
all 19122
spec 146 9474 3859
spec 19123 19041 19124
spec 19111 19041 19125
= 4235 2126
imp 19127 89
all 19128
imp 19129 89
= 19063 4138
imp 19131 89
all 19132
imp 19133 89
imp 11997 19134
imp 7222 19135
+ 17856 1
= 19137 4305
imp 19138 89
all 19139
imp 19140 89
imp 129 19141
imp 7283 19142
all 19143
= 19137 169
imp 19145 89
all 19146
imp 19147 89
imp 129 19148
imp 905 19149
all 19150
all 19151
spec 178 51 3859
spec 19152 2126 19153
spec 19144 1893 19154
spec 19136 1893 19155
spec 7149 2126 7154
mp 4454 19157 7156
mp 3600 3859 3859
intro 19159
intro 19160
mp 3610 3859 19161
intro 19162
dne 19163
mp 3600 19158 19164
mp 4266 19156 19165
spec 107 1893 3859
mp 19130 19166 19167
mp 19054 19126 19168
= 19041 19041
= 3620 1
imp 19171 19109
spec 131 19041 3859
spec 19172 19041 19173
refl 19041
law 19175
mp 19170 19174 19176
mp 19100 19169 19177
mp 19054 19095 19178
mp 19048 19049 19179
mp 19027 19044 19180
mp 18203 19181 3859
mp 4725 19023 19182
mp 18225 19183 3859
* 2074 1995
= 148 19185
* 2074 1039
= 133 19187
imp 19188 89
imp 19186 19189
imp 19190 89
* 2094 2076
= 305 19192
* 2094 1995
= 148 19194
imp 19195 89
imp 19193 19196
imp 19197 89
= 1893 51
= 2076 2074
= 1995 0
= 1039 51
= 536 0
imp 19203 89
imp 19202 19204
imp 19205 89
imp 19206 89
imp 19201 19207
imp 19208 89
imp 19209 89
imp 19200 19210
imp 19211 89
imp 19212 89
imp 19199 19213
imp 19214 89
imp 19215 89
imp 19085 19216
imp 19217 89
* 2704 2071
= 190 19219
imp 19220 89
all 19221
imp 19222 89
imp 19223 3992
all 19224
all 19225
* 2447 1899
s 19227
* 19228 5
s 19229
= 304 19230
imp 19231 89
all 19232
imp 19233 89
* 1 19230
+ 19235 148
= 17 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
imp 19234 19241
imp 19242 89
imp 19243 89
imp 19226 19244
imp 19245 89
imp 19246 89
imp 472 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
* 2033 3627
+ 19256 1944
* 19257 19257
+ 19258 19256
+ 51 19259
* 19260 19260
+ 19261 51
+ 1 19262
* 19263 19263
+ 19264 1
= 3449 19265
imp 19266 89
imp 1938 19267
imp 19268 89
imp 19269 89
imp 19255 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
all 19276
* 2096 2033
s 19278
* 19279 5
s 19280
= 13414 19281
imp 19282 89
all 19283
imp 19284 89
* 1 19281
+ 19286 13412
= 17 19287
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19285 19292
imp 19293 89
imp 19294 89
imp 18492 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
+ 3681 1
= 19304 4813
imp 19305 89
all 19306
imp 19307 89
= 4997 18563
imp 19309 89
all 19310
imp 19311 89
+ 18568 2096
= 2071 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19312 19318
imp 19319 89
imp 18425 6313
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
imp 19320 19329
imp 19330 89
imp 19331 89
imp 18561 19332
imp 19333 89
imp 19334 89
imp 18525 19335
imp 19336 89
imp 19337 89
imp 18513 19338
imp 19339 89
s 19256
+ 19341 1
= 19342 4906
imp 19343 89
all 19344
imp 19345 89
* 1899 2096
s 19347
* 19348 5
s 19349
= 503 19350
imp 19351 89
all 19352
imp 19353 89
* 1 19350
+ 19355 133
= 17 19356
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 19354 19361
imp 19362 89
imp 19363 89
imp 18611 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
* 3150 2704
= 190 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 8268
all 19378
all 19379
* 2071 2447
s 19381
* 19382 5
s 19383
= 304 19384
imp 19385 89
all 19386
imp 19387 89
* 1 19384
+ 19389 148
= 17 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19388 19395
imp 19396 89
imp 19397 89
imp 19380 19398
imp 19399 89
imp 19400 89
imp 472 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
+ 19278 1944
* 19410 19410
+ 19411 19278
+ 51 19412
* 19413 19413
+ 19414 51
+ 1 19415
* 19416 19416
+ 19417 1
= 17 19418
imp 19419 89
imp 1938 19420
imp 19421 89
imp 19422 89
imp 19409 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19372 19431
imp 19346 19432
imp 19340 19433
= 2071 278
imp 19435 6419
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
= 5191 18479
imp 19444 89
all 19445
imp 19446 89
+ 18484 2447
= 2704 19448
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
imp 19447 19453
imp 19454 89
= 5095 18682
imp 19456 89
all 19457
imp 19458 89
+ 18687 1899
= 2704 19460
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
imp 19459 19465
imp 19466 89
imp 18505 6498
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 19467 19476
imp 19477 89
imp 19478 89
imp 18680 19479
imp 19480 89
imp 19481 89
imp 19455 19482
imp 19483 89
imp 19484 89
imp 19443 19485
imp 19486 89
imp 19487 18740
all 19488
= 2704 278
imp 19490 6585
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
= 5285 18598
imp 19499 89
all 19500
imp 19501 89
+ 18603 2071
= 3150 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 19502 19508
imp 19509 89
* 326 4294
s 19511
= 190 19512
imp 19513 89
all 19514
imp 19515 89
* 1 19512
+ 19517 17
= 4322 19518
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 19516 19523
imp 19524 89
* 2015 4294
s 19526
= 7 19527
imp 19528 89
all 19529
imp 19530 89
* 1 19527
+ 19532 5
= 4322 19533
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 19531 19538
imp 19539 89
imp 19540 6635
imp 19525 19541
imp 18763 19542
all 19543
all 19544
all 19545
* 5002 2704
s 19547
= 503 19548
imp 19549 89
all 19550
imp 19551 89
* 1 19548
+ 19553 133
= 3150 19554
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
imp 19552 19559
imp 19560 89
imp 19561 18807
imp 19562 89
imp 19563 89
imp 19546 19564
imp 19565 89
imp 19566 89
imp 19510 19567
imp 19568 89
imp 19569 89
imp 19498 19570
imp 19571 89
= 2340 14957
imp 19573 89
all 19574
imp 19575 89
+ 14962 264
= 4294 19577
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 19576 19582
imp 19583 89
imp 19584 679
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 5734
imp 5695 19593
imp 19572 19594
all 19595
all 19596
= 304 18717
imp 19598 89
all 19599
imp 19600 89
+ 18722 148
= 3879 19602
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
imp 19601 19607
imp 19608 89
* 326 4322
s 19610
= 190 19611
imp 19612 89
all 19613
imp 19614 89
* 1 19611
+ 19616 17
= 5290 19617
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 19615 19622
imp 19623 89
* 2015 4322
s 19625
= 7 19626
imp 19627 89
all 19628
imp 19629 89
* 1 19626
+ 19631 5
= 5290 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19630 19637
imp 19638 89
imp 19639 18893
imp 19624 19640
imp 18856 19641
all 19642
all 19643
all 19644
* 5100 3150
s 19646
= 503 19647
imp 19648 89
all 19649
imp 19650 89
* 1 19647
+ 19652 133
= 3879 19653
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
imp 19651 19658
imp 19659 89
imp 19660 18927
imp 19661 89
imp 19662 89
imp 19645 19663
imp 19664 89
imp 19665 89
imp 19609 19666
imp 19667 89
imp 19668 89
imp 18852 19669
imp 19670 89
= 2340 15129
imp 19672 89
all 19673
imp 19674 89
+ 15134 264
= 4322 19676
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 19675 19681
imp 19682 89
imp 19683 679
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 5971
imp 5932 19692
imp 19671 19693
all 19694
all 19695
all 19696
= 4294 1987
imp 19698 89
all 19699
imp 19700 89
imp 19701 89
imp 1985 19702
imp 19703 89
= 5381 2007
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 2005 19709
imp 19710 89
= 5381 2023
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 2021 19716
imp 19717 89
imp 19718 15045
imp 19711 19719
imp 14974 19720
all 19721
all 19722
all 19723
* 5196 305
s 19725
= 503 19726
imp 19727 89
all 19728
imp 19729 89
* 1 19726
+ 19731 133
= 4294 19732
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 19730 19737
imp 19738 89
imp 19739 18969
imp 19740 89
imp 19741 89
imp 19724 19742
imp 19743 89
imp 19744 89
imp 19704 19745
imp 19746 89
imp 19747 89
imp 18954 19748
imp 19749 89
= 5290 2348
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 2346 19755
imp 19756 89
imp 19757 679
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 6208
imp 6169 19766
imp 19750 19767
all 19768
all 19769
all 19770
all 19771
imp 1892 15119
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 2030 15217
imp 2014 19781
imp 15146 19782
all 19783
all 19784
all 19785
* 5291 305
s 19787
= 503 19788
imp 19789 89
all 19790
imp 19791 89
* 1 19788
+ 19793 133
= 473 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 19792 19799
imp 19800 89
imp 2032 15242
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19801 19810
imp 19811 89
imp 19812 89
imp 19786 19813
imp 19814 89
imp 19815 89
imp 1994 19816
imp 19817 89
imp 19818 89
imp 19780 19819
imp 19820 89
imp 6375 19004
imp 19821 19822
all 19823
all 19824
all 19825
all 19826
all 19827
imp 1892 15362
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 2030 15460
imp 2014 19837
imp 1999 19838
all 19839
all 19840
all 19841
imp 2032 15485
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 2308 19851
imp 19852 89
imp 19853 89
imp 19842 19854
imp 19855 89
imp 19856 89
imp 1994 19857
imp 19858 89
imp 19859 89
imp 19836 19860
imp 19861 89
imp 2363 6580
imp 5607 19863
imp 19862 19864
all 19865
all 19866
all 19867
all 19868
all 19869
all 19870
imp 1898 15602
all 19872
all 19873
imp 19874 89
imp 1892 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 2331
imp 19884 89
imp 2363 6724
imp 2338 19886
imp 19885 19887
all 19888
all 19889
all 19890
all 19891
all 19892
all 19893
all 19894
spec 2412 2704 3859
spec 19895 2071 19896
spec 19871 2447 19897
spec 19828 1899 19898
spec 19772 2096 19899
spec 19697 2033 19900
spec 19597 3627 19901
spec 19489 19028 19902
spec 19434 9548 19903
mp 18477 19904 3859
mp 19308 19905 3859
mp 19303 19906 3859
* 3627 1893
= 473 19908
* 3627 2076
= 305 19910
imp 19911 89
imp 19909 19912
imp 19913 89
* 2033 2126
= 479 19915
* 2033 1893
= 473 19917
imp 19918 89
imp 19916 19919
imp 19920 89
= 1039 1
= 536 51
= 479 19256
= 473 0
= 305 51
imp 10991 89
imp 19926 19927
imp 19928 89
imp 19929 89
imp 19925 19930
imp 19931 89
imp 19932 89
imp 19924 19933
imp 19934 89
imp 19935 89
imp 19923 19936
imp 19937 89
imp 19938 89
imp 19922 19939
imp 19940 89
* 2096 2074
= 1 19942
= 1 536
refl 479
law 19945
subst 19944 479 19256 3859 19946
* 2096 1
= 19278 19948
refl 2126
law 19950
subst 3605 2126 3627 3859 19951
refl 19256
law 19953
subst 19949 3627 2126 19952 19954
subst 19943 19256 479 19947 19955
mp 19916 3859 19956
* 2096 2126
= 1 19958
= 1 479
refl 473
law 19961
subst 19960 473 0 3859 19962
= 0 19948
= 1 2126
refl 1893
law 19966
subst 19965 1893 0 3859 19967
* 2096 0
= 1 19969
* 2033 0
mul0 2033
law 19972
refl 19971
law 19974
subst 19970 19971 0 19973 19975
subst 19964 0 1893 19968 19976
subst 19959 0 473 19963 19977
mp 19918 19957 19978
intro 19979
intro 19980
mp 19928 3859 11048
intro 19982
dne 19983
mp 10991 19981 19984
intro 19985
mp 19926 3859 3859
intro 19987
intro 19988
mp 19928 3859 19989
intro 19990
dne 19991
mp 19926 19986 19992
intro 19993
mp 19929 3859 3859
intro 19995
intro 19996
mp 19931 3859 19997
intro 19998
dne 19999
mp 19929 19994 20000
intro 20001
mp 19925 3859 3859
intro 20003
intro 20004
mp 19931 3859 20005
intro 20006
dne 20007
mp 19925 20002 20008
intro 20009
mp 19932 3859 3859
intro 20011
intro 20012
mp 19934 3859 20013
intro 20014
dne 20015
mp 19932 20010 20016
intro 20017
mp 19924 3859 3859
intro 20019
intro 20020
mp 19934 3859 20021
intro 20022
dne 20023
mp 19924 20018 20024
intro 20025
mp 19935 3859 3859
intro 20027
intro 20028
mp 19937 3859 20029
intro 20030
dne 20031
mp 19935 20026 20032
intro 20033
mp 19923 3859 3859
intro 20035
intro 20036
mp 19937 3859 20037
intro 20038
dne 20039
mp 19923 20034 20040
intro 20041
mp 19938 3859 3859
intro 20043
intro 20044
mp 19940 3859 20045
intro 20046
dne 20047
mp 19938 20042 20048
intro 20049
mp 19922 3859 3859
intro 20051
intro 20052
mp 19940 3859 20053
intro 20054
dne 20055
mp 19922 20050 20056
intro 20057
= 3446 19262
imp 20059 89
imp 19922 20060
imp 20061 89
= 3443 19259
imp 20063 89
imp 19923 20064
imp 20065 89
= 3440 1944
imp 20067 89
imp 19924 20068
imp 20069 89
= 3437 1941
imp 20071 89
imp 19925 20072
imp 20073 89
mp 10991 19987 3859
intro 20075
intro 20076
mp 10991 20077 19984
intro 20078
mp 19926 20079 19992
intro 20080
= 13400 11126
= 305 1
imp 20083 89
imp 10989 20084
imp 20085 89
imp 20082 20086
= 11531 278
= 473 1
imp 20089 89
imp 11194 20090
imp 20091 89
imp 20088 20092
all 20093
spec 11247 148 11248
spec 20094 51 20095
spec 20087 0 20096
mp 20071 20097 3859
mp 19929 20081 20098
mp 19929 20003 20099
intro 20100
intro 20101
mp 20071 3859 3859
intro 20103
intro 20104
mp 20073 3859 20105
intro 20106
dne 20107
mp 20071 20102 20108
intro 20109
mp 20073 3859 20005
intro 20111
dne 20112
mp 19925 20110 20113
intro 20114
= 13403 11175
= 479 0
= 13400 1
imp 20118 89
imp 20117 20119
imp 20120 89
imp 20116 20121
= 11534 278
= 11531 1
imp 20124 89
imp 11242 20125
imp 20126 89
imp 20123 20127
all 20128
spec 11292 3437 11293
spec 20129 0 20130
spec 20122 1941 20131
mp 20067 20132 3859
mp 20074 20115 20133
mp 19932 20019 20134
intro 20135
intro 20136
mp 20067 3859 3859
intro 20138
intro 20139
mp 20069 3859 20140
intro 20141
dne 20142
mp 20067 20137 20143
intro 20144
mp 20069 3859 20021
intro 20146
dne 20147
mp 19924 20145 20148
intro 20149
+ 19278 1
* 20151 20151
+ 20152 19278
= 13406 20153
= 536 19278
= 13403 1
imp 20156 89
imp 20155 20157
imp 20158 89
imp 20154 20159
= 11537 278
= 11534 1
imp 20162 89
imp 11287 20163
imp 20164 89
imp 20161 20165
all 20166
spec 11336 3440 11337
spec 20167 19256 20168
spec 20160 1944 20169
mp 20063 20170 3859
mp 20070 20150 20171
mp 19935 20035 20172
intro 20173
intro 20174
mp 20063 3859 3859
intro 20176
intro 20177
mp 20065 3859 20178
intro 20179
dne 20180
mp 20063 20175 20181
intro 20182
mp 20065 3859 20037
intro 20184
dne 20185
mp 19923 20183 20186
intro 20187
= 13409 11126
= 13406 1
imp 20190 89
imp 19202 20191
imp 20192 89
imp 20189 20193
= 11540 278
= 11537 1
imp 20196 89
imp 11331 20197
imp 20198 89
imp 20195 20199
all 20200
+ 2076 17
* 20202 20202
+ 20203 2076
= 20204 278
= 2076 5
imp 20206 288
imp 20207 89
imp 20205 20208
all 20209
all 20210
spec 294 536 3859
spec 20211 3443 20212
spec 20201 51 20213
spec 20194 19259 20214
mp 20059 20215 3859
mp 20066 20188 20216
mp 19938 20051 20217
intro 20218
intro 20219
mp 20059 3859 3859
intro 20221
intro 20222
mp 20061 3859 20223
intro 20224
dne 20225
mp 20059 20220 20226
intro 20227
mp 20061 3859 20053
intro 20229
dne 20230
mp 19922 20228 20231
intro 20232
= 13412 278
= 13409 1
imp 20235 89
imp 11331 20236
imp 20237 89
imp 20234 20238
= 11543 278
= 11540 1
imp 20241 89
imp 20206 20242
imp 20243 89
imp 20240 20244
all 20245
+ 1893 17
* 20247 20247
+ 20248 1893
= 20249 278
= 1893 5
imp 20251 288
imp 20252 89
imp 20250 20253
all 20254
all 20255
spec 294 1039 3859
spec 20256 3446 20257
spec 20246 1 20258
spec 20239 19262 20259
mp 19266 20260 3859
mp 20062 20233 20261
mp 19941 20058 20262
intro 20263
mp 19266 3859 3859
intro 20265
intro 20266
mp 19268 3859 20267
intro 20268
dne 20269
mp 19266 20264 20270
intro 20271
mp 19268 3859 11355
intro 20273
dne 20274
mp 1938 20272 20275
intro 20276
mp 19269 3859 3859
intro 20278
intro 20279
mp 19271 3859 20280
intro 20281
dne 20282
mp 19269 20277 20283
intro 20284
mp 19255 3859 3859
intro 20286
intro 20287
mp 19271 3859 20288
intro 20289
dne 20290
mp 19255 20285 20291
intro 20292
mp 19272 20293 3859
mp 19921 3859 20294
intro 20295
gen 20296
mp 19274 3859 20297
intro 20298
dne 20299
mp 19914 3859 20300
intro 20301
gen 20302
mp 19277 19907 20303
intro 20304
dne 20305
intro 20306
mp 19203 3859 3859
intro 20308
intro 20309
mp 19205 3859 20310
intro 20311
dne 20312
mp 19203 20307 20313
intro 20314
mp 19202 3859 3859
intro 20316
intro 20317
mp 19205 3859 20318
intro 20319
dne 20320
mp 19202 20315 20321
intro 20322
mp 19206 3859 3859
intro 20324
intro 20325
mp 19208 3859 20326
intro 20327
dne 20328
mp 19206 20323 20329
intro 20330
mp 19201 3859 3859
intro 20332
intro 20333
mp 19208 3859 20334
intro 20335
dne 20336
mp 19201 20331 20337
intro 20338
mp 19209 3859 3859
intro 20340
intro 20341
mp 19211 3859 20342
intro 20343
dne 20344
mp 19209 20339 20345
intro 20346
mp 19200 3859 3859
intro 20348
intro 20349
mp 19211 3859 20350
intro 20351
dne 20352
mp 19200 20347 20353
intro 20354
mp 19212 3859 3859
intro 20356
intro 20357
mp 19214 3859 20358
intro 20359
dne 20360
mp 19212 20355 20361
intro 20362
mp 19199 3859 3859
intro 20364
intro 20365
mp 19214 3859 20366
intro 20367
dne 20368
mp 19199 20363 20369
intro 20370
mp 19215 3859 3859
intro 20372
intro 20373
mp 19217 3859 20374
intro 20375
dne 20376
mp 19215 20371 20377
intro 20378
mp 19085 3859 3859
intro 20380
intro 20381
mp 19217 3859 20382
intro 20383
dne 20384
mp 19085 20379 20385
intro 20386
= 13689 18289
imp 20388 89
imp 19085 20389
imp 20390 89
= 13686 18286
imp 20392 89
imp 19199 20393
imp 20394 89
= 13683 1944
imp 20396 89
imp 19200 20397
imp 20398 89
= 13680 1941
imp 20400 89
imp 19201 20401
imp 20402 89
mp 19203 20316 3859
intro 20404
intro 20405
mp 19203 20406 20313
intro 20407
mp 19202 20408 20321
intro 20409
= 2716 11126
= 1995 51
imp 19922 89
imp 20412 20413
imp 20414 89
imp 20411 20415
= 4737 278
= 1995 1
imp 20418 89
imp 20206 20419
imp 20420 89
imp 20417 20421
all 20422
spec 20256 536 20257
spec 20423 51 20424
spec 20416 0 20425
mp 20400 20426 3859
mp 19206 20410 20427
mp 19206 20332 20428
intro 20429
intro 20430
mp 20400 3859 3859
intro 20432
intro 20433
mp 20402 3859 20434
intro 20435
dne 20436
mp 20400 20431 20437
intro 20438
mp 20402 3859 20334
intro 20440
dne 20441
mp 19201 20439 20442
intro 20443
= 2719 11175
= 2076 0
= 2716 1
imp 20447 89
imp 20446 20448
imp 20449 89
imp 20445 20450
= 4740 278
= 4737 1
imp 20453 89
imp 20251 20454
imp 20455 89
imp 20452 20456
all 20457
+ 2126 17
* 20459 20459
+ 20460 2126
= 20461 278
= 2126 5
imp 20463 288
imp 20464 89
imp 20462 20465
all 20466
all 20467
spec 294 1995 3859
spec 20468 13680 20469
spec 20458 0 20470
spec 20451 1941 20471
mp 20396 20472 3859
mp 20403 20444 20473
mp 19209 20348 20474
intro 20475
intro 20476
mp 20396 3859 3859
intro 20478
intro 20479
mp 20398 3859 20480
intro 20481
dne 20482
mp 20396 20477 20483
intro 20484
mp 20398 3859 20350
intro 20486
dne 20487
mp 19200 20485 20488
intro 20489
* 4133 4133
+ 20491 2094
= 2722 20492
= 1893 2094
= 2719 1
imp 20495 89
imp 20494 20496
imp 20497 89
imp 20493 20498
= 4743 278
= 4740 1
imp 20501 89
imp 20463 20502
imp 20503 89
imp 20500 20504
all 20505
+ 2074 17
* 20507 20507
+ 20508 2074
= 20509 278
= 2074 5
imp 20511 288
imp 20512 89
imp 20510 20513
all 20514
all 20515
spec 294 2076 3859
spec 20516 13683 20517
spec 20506 2074 20518
spec 20499 1944 20519
mp 20392 20520 3859
mp 20399 20490 20521
mp 19212 20364 20522
intro 20523
intro 20524
mp 20392 3859 3859
intro 20526
intro 20527
mp 20394 3859 20528
intro 20529
dne 20530
mp 20392 20525 20531
intro 20532
mp 20394 3859 20366
intro 20534
dne 20535
mp 19199 20533 20536
intro 20537
= 2725 11126
= 2126 51
= 2722 1
imp 20541 89
imp 20540 20542
imp 20543 89
imp 20539 20544
= 4746 278
= 4743 1
imp 20547 89
imp 20511 20548
imp 20549 89
imp 20546 20550
all 20551
+ 2094 17
* 20553 20553
+ 20554 2094
= 20555 278
= 2094 5
imp 20557 288
imp 20558 89
imp 20556 20559
all 20560
all 20561
spec 294 1893 3859
spec 20562 13686 20563
spec 20552 51 20564
spec 20545 18286 20565
mp 20388 20566 3859
mp 20395 20538 20567
mp 19215 20380 20568
intro 20569
intro 20570
mp 20388 3859 3859
intro 20572
intro 20573
mp 20390 3859 20574
intro 20575
dne 20576
mp 20388 20571 20577
intro 20578
mp 20390 3859 20382
intro 20580
dne 20581
mp 19085 20579 20582
intro 20583
= 2728 278
= 2725 1
imp 20586 89
imp 20511 20587
imp 20588 89
imp 20585 20589
= 4749 278
= 4746 1
imp 20592 89
imp 20557 20593
imp 20594 89
imp 20591 20595
all 20596
+ 3627 17
* 20598 20598
+ 20599 3627
= 20600 278
imp 13015 288
imp 20602 89
imp 20601 20603
all 20604
all 20605
spec 294 2126 3859
spec 20606 13689 20607
spec 20597 1 20608
spec 20590 18289 20609
mp 18293 20610 3859
mp 20391 20584 20611
mp 19218 20387 20612
intro 20613
mp 18293 3859 3859
intro 20615
intro 20616
mp 18295 3859 20617
intro 20618
dne 20619
mp 18293 20614 20620
intro 20621
mp 18295 3859 11355
intro 20623
dne 20624
mp 1938 20622 20625
intro 20626
mp 18296 3859 3859
intro 20628
intro 20629
mp 18298 3859 20630
intro 20631
dne 20632
mp 18296 20627 20633
intro 20634
mp 18283 3859 3859
intro 20636
intro 20637
mp 18298 3859 20638
intro 20639
dne 20640
mp 18283 20635 20641
intro 20642
mp 18299 20643 3859
mp 19198 3859 20644
intro 20645
gen 20646
mp 18301 3859 20647
intro 20648
dne 20649
mp 19191 3859 20650
intro 20651
gen 20652
mp 18304 19184 20653
intro 20654
dne 20655
intro 20656
intro 20657
intro 20658
intro 20659
intro 20660
intro 20661
intro 20662
intro 20663
gen 20664
gen 20665
gen 20666
gen 20667
gen 20668
gen 20669
gen 20670
gen 20671
gen 20672
gen 20673
gen 20674
gen 20675
gen 20676
gen 20677
mp 18255 18256 20678
= 457 2095
imp 20680 89
all 20681
imp 20682 89
= 59 3996
imp 20684 89
all 20685
imp 20686 89
= 1 2095
imp 1319 20688
imp 20687 20689
all 20690
imp 20691 89
imp 20683 20692
imp 20693 89
* 2095 1
= 20695 2071
imp 20696 89
all 20697
imp 20698 89
= 20695 2126
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 20699 20704
imp 20705 89
imp 20706 89
imp 20694 20707
imp 20708 89
* 5291 1893
= 20710 4294
* 5382 5
s 20712
= 2730 20713
imp 20714 89
all 20715
imp 20716 89
* 1 20713
+ 20718 2728
= 17 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20717 20724
imp 20725 89
imp 20726 89
imp 12632 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 12632 2784
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
+ 2447 1899
* 20744 20744
+ 20745 2447
+ 2071 20746
* 20747 20747
+ 20748 2071
+ 2704 20749
* 20750 20750
+ 20751 2704
+ 3150 20752
* 20753 20753
+ 20754 3150
+ 3879 20755
* 20756 20756
+ 20757 3879
= 20758 2163
imp 20759 89
imp 20743 20760
imp 20761 89
imp 20762 89
imp 20735 20763
imp 20764 89
imp 20765 89
imp 20711 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20709 20807
imp 20709 89
+ 2126 1893
* 20810 20810
+ 20811 2126
+ 2074 20812
* 20813 20813
+ 20814 2074
+ 2094 20815
* 20816 20816
+ 20817 2094
+ 3627 20818
* 20819 20819
+ 20820 3627
+ 2033 20821
* 20822 20822
+ 20823 2033
= 20824 2239
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 3679 20844
imp 20845 89
imp 20809 20846
imp 20847 89
imp 20808 20848
imp 20849 89
= 20695 3620
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
imp 20699 20855
imp 20856 89
imp 20857 89
imp 20694 20858
imp 20859 89
* 4322 4294
= 20710 20861
* 3976 5381
s 20863
* 20864 5
s 20865
= 2730 20866
imp 20867 89
all 20868
imp 20869 89
* 1 20866
+ 20871 2728
= 17 20872
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
imp 20870 20877
imp 20878 89
imp 20879 89
imp 12632 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
all 20886
imp 20887 89
imp 20743 11480
imp 20889 89
imp 20890 89
imp 20888 20891
imp 20892 89
imp 20893 89
imp 20862 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
imp 20860 20935
imp 20860 89
imp 3705 11563
imp 20938 89
imp 20937 20939
imp 20940 89
imp 20936 20941
imp 20942 89
= 457 2094
imp 20944 89
all 20945
imp 20946 89
= 1 2094
imp 1319 20948
imp 7234 20949
all 20950
imp 20951 89
imp 20947 20952
imp 20953 89
= 4808 2094
imp 20955 89
all 20956
imp 20957 89
= 19034 4813
imp 20959 89
all 20960
imp 20961 89
imp 7230 3604
imp 1337 20963
imp 7226 20964
all 20965
imp 2713 4764
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
* 19341 5
s 20975
= 11602 20976
imp 20977 89
all 20978
imp 20979 89
* 1 20976
+ 20981 11600
= 17 20982
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
imp 20980 20987
imp 20988 89
imp 20989 89
imp 2713 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 19191
imp 20974 20999
imp 20966 21000
imp 20962 21001
imp 4266 21002
imp 20958 21003
imp 20954 21004
imp 4812 21005
= 457 3627
imp 21007 89
all 21008
imp 21009 89
imp 1319 12164
imp 7295 21011
all 21012
imp 21013 89
imp 21010 21014
imp 21015 89
= 4901 3627
imp 21017 89
all 21018
imp 21019 89
= 19304 4906
imp 21021 89
all 21022
imp 21023 89
imp 7291 7234
imp 1337 21025
imp 7287 21026
all 21027
+ 1893 2076
* 21029 21029
+ 21030 1893
+ 2126 21031
* 21032 21032
+ 21033 2126
+ 2074 21034
* 21035 21035
+ 21036 2074
+ 2094 21037
* 21038 21038
+ 21039 2094
+ 3627 21040
* 21041 21041
+ 21042 3627
s 21043
+ 21044 1
= 21045 2732
imp 21046 89
all 21047
imp 21048 89
+ 2737 21043
= 17 21050
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
imp 21049 21055
imp 21056 89
imp 21057 89
imp 4925 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
= 11681 19281
imp 21067 89
all 21068
imp 21069 89
+ 19286 11679
= 17 21071
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 21070 21076
imp 21077 89
imp 21078 89
imp 4925 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
imp 21087 19198
imp 21066 21088
imp 21028 21089
imp 21024 21090
imp 7222 21091
imp 21020 21092
imp 21016 21093
imp 4905 21094
all 21095
= 457 2033
imp 21097 89
all 21098
imp 21099 89
imp 1319 12175
imp 7358 21101
all 21102
imp 21103 89
imp 21100 21104
imp 21105 89
= 4997 2033
imp 21107 89
all 21108
imp 21109 89
= 19342 5002
imp 21111 89
all 21112
imp 21113 89
imp 7354 7295
imp 1337 21115
imp 7350 21116
all 21117
s 20824
+ 21119 1
= 21120 4864
imp 21121 89
all 21122
imp 21123 89
+ 4869 20824
= 17 21125
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 21124 21130
imp 21131 89
imp 21132 89
imp 5021 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
all 21139
imp 21140 89
= 11758 19350
imp 21142 89
all 21143
imp 21144 89
+ 19355 11756
= 17 21146
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 21145 21151
imp 21152 89
imp 21153 89
imp 5021 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
= 17 19910
imp 21163 89
imp 19909 21164
imp 21165 89
imp 21162 21166
imp 21141 21167
imp 21118 21168
imp 21114 21169
imp 7283 21170
imp 21110 21171
imp 21106 21172
imp 5001 21173
all 21174
all 21175
= 457 2096
imp 21177 89
all 21178
imp 21179 89
= 1 2096
imp 1319 21181
imp 7415 21182
all 21183
imp 21184 89
imp 21180 21185
imp 21186 89
= 5095 2096
imp 21188 89
all 21189
imp 21190 89
+ 19279 1
= 21192 5100
imp 21193 89
all 21194
imp 21195 89
imp 7411 7358
imp 1337 21197
imp 7407 21198
all 21199
s 11478
+ 21201 1
= 21202 4965
imp 21203 89
all 21204
imp 21205 89
+ 4970 11478
= 17 21207
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 21206 21212
imp 21213 89
imp 21214 89
imp 5119 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
= 11833 19230
imp 21224 89
all 21225
imp 21226 89
+ 19235 11831
= 17 21228
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
imp 21227 21233
imp 21234 89
imp 21235 89
imp 5119 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
= 133 19915
= 17 19917
imp 21246 89
imp 21245 21247
imp 21248 89
imp 21244 21249
imp 21223 21250
imp 21200 21251
imp 21196 21252
imp 7346 21253
imp 21191 21254
imp 21187 21255
imp 5099 21256
all 21257
all 21258
all 21259
= 457 1899
imp 21261 89
all 21262
imp 21263 89
= 1 1899
imp 1319 21265
imp 7470 21266
all 21267
imp 21268 89
imp 21264 21269
imp 21270 89
= 5191 1899
imp 21272 89
all 21273
imp 21274 89
+ 19348 1
= 21276 5196
imp 21277 89
all 21278
imp 21279 89
imp 7466 7415
imp 1337 21281
imp 7462 21282
all 21283
s 13224
+ 21285 1
= 21286 5062
imp 21287 89
all 21288
imp 21289 89
+ 5067 13224
= 17 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 21290 21296
imp 21297 89
imp 21298 89
imp 5215 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
= 11899 19384
imp 21308 89
all 21309
imp 21310 89
+ 19389 11897
= 17 21312
imp 21313 89
all 21314
imp 21315 89
imp 21316 89
imp 21311 21317
imp 21318 89
imp 21319 89
imp 5215 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
= 133 19942
= 17 19958
imp 21330 89
imp 21329 21331
imp 21332 89
imp 21328 21333
imp 21307 21334
imp 21284 21335
imp 21280 21336
imp 7403 21337
imp 21275 21338
imp 21271 21339
imp 5195 21340
all 21341
all 21342
all 21343
all 21344
= 457 2447
imp 21346 89
all 21347
imp 21348 89
= 1 2447
imp 1319 21350
imp 7167 21351
all 21352
imp 21353 89
imp 21349 21354
imp 21355 89
= 5285 2447
imp 21357 89
all 21358
imp 21359 89
+ 19228 1
= 21361 5291
imp 21362 89
all 21363
imp 21364 89
imp 7517 7470
imp 1337 21366
imp 7513 21367
all 21368
s 13238
+ 21370 1
= 21371 5157
imp 21372 89
all 21373
imp 21374 89
+ 5162 13238
= 17 21376
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 21375 21381
imp 21382 89
imp 21383 89
imp 5310 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
s 19219
* 21393 5
s 21394
= 2768 21395
imp 21396 89
all 21397
imp 21398 89
* 1 21395
+ 21400 2766
= 17 21401
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 21399 21406
imp 21407 89
imp 21408 89
imp 5310 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
all 21415
imp 21416 89
* 1899 2094
= 133 21418
* 1899 2074
= 17 21420
imp 21421 89
imp 21419 21422
imp 21423 89
imp 21417 21424
imp 21392 21425
imp 21369 21426
imp 21365 21427
imp 7458 21428
imp 21360 21429
imp 21356 21430
imp 5289 21431
all 21432
all 21433
all 21434
all 21435
all 21436
= 1 2071
imp 1319 21438
imp 3635 21439
all 21440
imp 21441 89
imp 7147 21442
imp 21443 89
= 5376 2071
imp 21445 89
all 21446
imp 21447 89
+ 19382 1
= 21449 5382
imp 21450 89
all 21451
imp 21452 89
imp 7552 7167
imp 1337 21454
imp 12274 21455
all 21456
+ 2033 1039
* 21458 21458
+ 21459 2033
+ 2096 21460
* 21461 21461
+ 21462 2096
+ 1899 21463
* 21464 21464
+ 21465 1899
+ 2447 21466
* 21467 21467
+ 21468 2447
+ 2071 21469
* 21470 21470
+ 21471 2071
s 21472
+ 21473 1
= 21474 5250
imp 21475 89
all 21476
imp 21477 89
+ 5255 21472
= 17 21479
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
imp 21478 21484
imp 21485 89
imp 21486 89
imp 5401 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
s 19373
* 21496 5
s 21497
= 2768 21498
imp 21499 89
all 21500
imp 21501 89
* 1 21498
+ 21503 2766
= 17 21504
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
imp 21502 21509
imp 21510 89
imp 21511 89
imp 5401 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
* 2447 3627
= 133 21521
* 2447 2094
= 17 21523
imp 21524 89
imp 21522 21525
imp 21526 89
imp 21520 21527
imp 21495 21528
imp 21457 21529
imp 21453 21530
imp 12721 21531
imp 21448 21532
imp 21444 21533
imp 5380 21534
all 21535
all 21536
all 21537
all 21538
all 21539
all 21540
= 1 2704
imp 1319 21542
imp 7230 21543
all 21544
imp 21545 89
imp 8876 21546
imp 21547 89
= 12305 2704
imp 21549 89
all 21550
imp 21551 89
+ 21393 1
= 21553 5459
imp 21554 89
all 21555
imp 21556 89
imp 7599 3635
imp 1337 21558
imp 12317 21559
all 21560
+ 1899 2716
* 21562 21562
+ 21563 1899
+ 2447 21564
* 21565 21565
+ 21566 2447
+ 2071 21567
* 21568 21568
+ 21569 2071
+ 2704 21570
* 21571 21571
+ 21572 2704
s 21573
+ 21574 1
= 21575 5340
imp 21576 89
all 21577
imp 21578 89
+ 5345 21573
= 17 21580
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21579 21585
imp 21586 89
imp 21587 89
imp 12336 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
* 3879 3150
s 21597
* 21598 5
s 21599
= 2768 21600
imp 21601 89
all 21602
imp 21603 89
* 1 21600
+ 21605 2766
= 17 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 21604 21611
imp 21612 89
imp 21613 89
imp 12336 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
* 2071 2033
= 133 21623
* 2071 3627
= 17 21625
imp 21626 89
imp 21624 21627
imp 21628 89
imp 21622 21629
imp 21596 21630
imp 21561 21631
imp 21557 21632
imp 6856 21633
imp 21552 21634
imp 21548 21635
imp 12309 21636
all 21637
all 21638
all 21639
all 21640
all 21641
all 21642
all 21643
= 1 3150
imp 1319 21645
imp 7291 21646
all 21647
imp 21648 89
imp 8951 21649
imp 21650 89
= 12364 3150
imp 21652 89
all 21653
imp 21654 89
+ 21496 1
= 21656 5798
imp 21657 89
all 21658
imp 21659 89
imp 7648 7230
imp 1337 21661
imp 12376 21662
all 21663
+ 2071 2719
* 21665 21665
+ 21666 2071
+ 2704 21667
* 21668 21668
+ 21669 2704
+ 3150 21670
* 21671 21671
+ 21672 3150
s 21673
+ 21674 1
= 21675 5418
imp 21676 89
all 21677
imp 21678 89
+ 5423 21673
= 17 21680
imp 21681 89
all 21682
imp 21683 89
imp 21684 89
imp 21679 21685
imp 21686 89
imp 21687 89
imp 12395 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
* 4294 3879
s 21697
* 21698 5
s 21699
= 2768 21700
imp 21701 89
all 21702
imp 21703 89
* 1 21700
+ 21705 2766
= 17 21706
imp 21707 89
all 21708
imp 21709 89
imp 21710 89
imp 21704 21711
imp 21712 89
imp 21713 89
imp 12395 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
* 2704 2096
= 133 21723
* 2704 536
= 17 21725
imp 21726 89
imp 21724 21727
imp 21728 89
imp 21722 21729
imp 21696 21730
imp 21664 21731
imp 21660 21732
imp 6860 21733
imp 21655 21734
imp 21651 21735
imp 12368 21736
all 21737
all 21738
all 21739
all 21740
all 21741
all 21742
all 21743
all 21744
= 1 3879
imp 1319 21746
imp 7354 21747
all 21748
imp 21749 89
imp 9027 21750
imp 21751 89
= 12424 3879
imp 21753 89
all 21754
imp 21755 89
+ 21598 1
= 21757 6034
imp 21758 89
all 21759
imp 21760 89
imp 7698 7291
imp 1337 21762
imp 12436 21763
all 21764
+ 3150 2722
* 21766 21766
+ 21767 3150
+ 3879 21768
* 21769 21769
+ 21770 3879
s 21771
+ 21772 1
= 21773 14309
imp 21774 89
all 21775
imp 21776 89
+ 14314 21771
= 17 21778
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
imp 21777 21783
imp 21784 89
imp 21785 89
imp 12455 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
s 20861
* 21795 5
s 21796
= 2768 21797
imp 21798 89
all 21799
imp 21800 89
* 1 21797
+ 21802 2766
= 17 21803
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 21801 21808
imp 21809 89
imp 21810 89
imp 12455 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
* 3150 1039
= 133 21820
* 3150 536
= 17 21822
imp 21823 89
imp 21821 21824
imp 21825 89
imp 21819 21826
imp 21794 21827
imp 21765 21828
imp 21761 21829
imp 6940 21830
imp 21756 21831
imp 21752 21832
imp 12428 21833
all 21834
all 21835
all 21836
all 21837
all 21838
all 21839
all 21840
all 21841
all 21842
= 1 4294
imp 1319 21844
imp 7411 21845
all 21846
imp 21847 89
imp 9104 21848
imp 21849 89
= 12485 4294
imp 21851 89
all 21852
imp 21853 89
+ 21698 1
= 21855 6247
imp 21856 89
all 21857
imp 21858 89
imp 7741 7354
imp 1337 21860
imp 12497 21861
all 21862
+ 4294 2725
* 21864 21864
+ 21865 4294
s 21866
+ 21867 1
= 21868 14445
imp 21869 89
all 21870
imp 21871 89
+ 14450 21866
= 17 21873
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
imp 21872 21878
imp 21879 89
imp 21880 89
imp 12516 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
* 5290 4322
s 21890
* 21891 5
s 21892
= 2768 21893
imp 21894 89
all 21895
imp 21896 89
* 1 21893
+ 21898 2766
= 17 21899
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
imp 21897 21904
imp 21905 89
imp 21906 89
imp 12516 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
* 3879 1039
= 133 21916
* 3879 536
= 17 21918
imp 21919 89
imp 21917 21920
imp 21921 89
imp 21915 21922
imp 21889 21923
imp 21863 21924
imp 21859 21925
imp 7024 21926
imp 21854 21927
imp 21850 21928
imp 12489 21929
all 21930
all 21931
all 21932
all 21933
all 21934
all 21935
all 21936
all 21937
all 21938
all 21939
= 1 4322
imp 1319 21941
imp 7466 21942
all 21943
imp 21944 89
imp 9182 21945
imp 21946 89
= 12547 4322
imp 21948 89
all 21949
imp 21950 89
+ 21795 1
= 21952 6432
imp 21953 89
all 21954
imp 21955 89
imp 7769 7411
imp 1337 21957
imp 12559 21958
all 21959
imp 12578 14591
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
* 5381 5290
s 21969
* 21970 5
s 21971
= 2768 21972
imp 21973 89
all 21974
imp 21975 89
* 1 21972
+ 21977 2766
= 17 21978
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
imp 21976 21983
imp 21984 89
imp 21985 89
imp 12578 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
* 4294 1039
= 133 21995
* 4294 536
= 17 21997
imp 21998 89
imp 21996 21999
imp 22000 89
imp 21994 22001
imp 21968 22002
imp 21960 22003
imp 21956 22004
imp 7103 22005
imp 21951 22006
imp 21947 22007
imp 12551 22008
all 22009
all 22010
all 22011
all 22012
all 22013
all 22014
all 22015
all 22016
all 22017
all 22018
all 22019
= 1 5290
imp 1319 22021
imp 7517 22022
all 22023
imp 22024 89
imp 9261 22025
imp 22026 89
= 12597 5290
imp 22028 89
all 22029
imp 22030 89
* 5290 2126
s 22032
+ 22033 1
= 22034 6594
imp 22035 89
all 22036
imp 22037 89
imp 12613 3639
imp 1337 22039
imp 12609 22040
all 22041
imp 12632 3671
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
* 3976 2094
s 22051
* 22052 5
s 22053
= 2768 22054
imp 22055 89
all 22056
imp 22057 89
* 1 22054
+ 22059 2766
= 17 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
imp 22058 22065
imp 22066 89
imp 22067 89
imp 12632 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
* 4322 1039
= 133 22077
* 4322 536
= 17 22079
imp 22080 89
imp 22078 22081
imp 22082 89
imp 22076 22083
imp 22050 22084
imp 22042 22085
imp 22038 22086
imp 3619 22087
imp 22031 22088
imp 22027 22089
imp 12601 22090
all 22091
all 22092
all 22093
all 22094
all 22095
all 22096
all 22097
all 22098
all 22099
all 22100
all 22101
all 22102
= 13965 2074
imp 22104 89
all 22105
imp 22106 89
= 3622 13990
imp 22108 89
all 22109
imp 22110 89
imp 14002 3639
imp 1337 22112
imp 13998 22113
all 22114
imp 14021 3671
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
imp 14021 3697
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22131 3712
imp 22123 22132
imp 22115 22133
imp 22111 22134
imp 3619 22135
imp 22107 22136
imp 3611 22137
imp 13969 22138
all 22139
all 22140
all 22141
all 22142
all 22143
all 22144
all 22145
all 22146
all 22147
all 22148
all 22149
all 22150
all 22151
spec 22152 2126 3859
spec 22103 1893 22153
spec 22020 2076 22154
spec 21940 1995 22155
spec 21843 1039 22156
spec 21745 536 22157
spec 21644 479 22158
spec 21541 473 22159
spec 21437 305 22160
spec 21345 148 22161
spec 21260 133 22162
spec 21176 17 22163
spec 21096 5 22164
spec 21006 1 22165
= 8609 3592
imp 22167 89
all 22168
imp 22169 89
= 3591 2447
imp 22171 89
all 22172
imp 22173 89
= 4808 2071
imp 22175 89
all 22176
imp 22177 89
= 8686 5
imp 22179 89
all 22180
imp 22181 89
= 4808 5
imp 22183 89
all 22184
imp 22185 89
imp 22182 22186
imp 22178 22187
= 4901 17
imp 22189 89
all 22190
imp 22191 89
= 4901 5
imp 22193 89
all 22194
imp 22195 89
imp 129 22196
imp 22192 22197
all 22198
spec 146 3098 3859
spec 22199 1899 22200
spec 22188 4726 22201
s 3996
+ 22203 1
= 22204 6
imp 22205 89
all 22206
imp 22207 89
imp 22208 22186
spec 740 3098 3859
spec 22209 1899 22210
mp 18129 22211 3859
mp 22174 22202 22212
spec 123 1899 3859
mp 22170 22213 22214
mp 3596 22166 22215
mp 3611 22216 3859
= 3591 2095
imp 22218 89
all 22219
imp 22220 89
= 4808 3996
imp 22222 89
all 22223
imp 22224 89
imp 22186 22186
imp 22225 22226
spec 22199 3098 22200
spec 22227 2126 22228
spec 107 3098 3859
mp 22221 22229 22230
= 3591 18124
imp 22232 89
all 22233
imp 22234 89
= 4808 22203
imp 22236 89
all 22237
imp 22238 89
= 22204 5
imp 22240 89
all 22241
imp 22242 89
imp 22243 22186
imp 22239 22244
spec 22199 7052 22200
spec 22245 2126 22246
spec 123 3098 3859
mp 22235 22247 22248
mp 18133 22249 3859
mp 3615 22231 22250
mp 3615 22217 22251
mp 3619 22252 3859
mp 3626 22253 3859
= 4133 2095
imp 22255 89
all 22256
imp 22257 89
= 4123 3996
imp 22259 89
all 22260
imp 22261 89
= 8 2034
imp 22263 89
all 22264
imp 22265 89
imp 7230 756
imp 1337 22267
imp 22266 22268
all 22269
imp 7226 22268
all 22271
imp 22270 22272
imp 22262 22273
= 8350 17
imp 22275 89
all 22276
imp 22277 89
imp 7291 756
imp 1337 22279
imp 752 22280
all 22281
imp 7287 22280
all 22283
imp 22282 22284
imp 22278 22285
all 22286
imp 7354 756
imp 1337 22288
imp 752 22289
all 22290
imp 795 22289
all 22292
imp 22291 22293
imp 138 22294
all 22295
all 22296
spec 3542 2447 3859
spec 22297 2074 22298
spec 22287 3098 22299
spec 22274 1893 22300
spec 123 2074 3859
mp 22258 22301 22302
mp 18139 22303 3859
mp 3643 22254 22304
mp 3679 22305 3859
mp 3705 22306 3859
intro 22307
mp 20938 3859 12085
intro 22309
dne 22310
mp 11562 22308 22311
intro 22312
mp 3705 3859 3859
intro 22314
intro 22315
mp 20938 3859 22316
intro 22317
dne 22318
mp 3705 22313 22319
intro 22320
mp 20940 3859 3859
intro 22322
intro 22323
mp 20942 3859 22324
intro 22325
dne 22326
mp 20937 22327 3859
mp 20939 22321 22328
intro 22329
mp 20843 3859 3859
intro 22331
intro 22332
mp 20845 3859 22333
intro 22334
dne 22335
mp 20843 22330 22336
intro 22337
mp 3679 3859 3859
intro 22339
intro 22340
mp 20845 3859 22341
intro 22342
dne 22343
mp 3679 22338 22344
intro 22345
mp 20847 3859 3859
intro 22347
intro 22348
mp 20849 3859 22349
intro 22350
dne 22351
mp 20809 22352 3859
mp 20846 22346 22353
intro 22354
imp 20709 20860
imp 20860 20709
imp 22357 89
imp 22356 22358
imp 22266 20964
all 22360
= 457 3996
imp 22362 89
all 22363
imp 22364 89
= 59 2034
imp 22366 89
all 22367
imp 22368 89
= 1 3996
imp 1319 22370
imp 22369 22371
all 22372
imp 22373 89
imp 22365 22374
imp 22375 89
* 3996 1
= 22377 2704
imp 22378 89
all 22379
imp 22380 89
= 22377 2074
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
imp 22381 22386
imp 22387 89
imp 22388 89
imp 22376 22389
imp 22390 89
* 5 2074
= 22377 22392
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
imp 22381 22397
imp 22398 89
imp 22399 89
imp 22376 22400
imp 22401 89
imp 22391 22402
imp 22402 22391
imp 22404 89
imp 22403 22405
imp 22406 89
imp 22361 22407
= 8 2549
imp 22409 89
all 22410
imp 22411 89
imp 7291 843
imp 1337 22413
imp 22412 22414
all 22415
= 457 2034
imp 22417 89
all 22418
imp 22419 89
= 59 2549
imp 22421 89
all 22422
imp 22423 89
= 1 2034
imp 1319 22425
imp 22424 22426
all 22427
imp 22428 89
imp 22420 22429
imp 22430 89
* 2034 1
= 22432 3150
imp 22433 89
all 22434
imp 22435 89
= 22432 17
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
imp 22436 22441
imp 22442 89
imp 22443 89
imp 22431 22444
imp 22445 89
= 22432 3561
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22436 22451
imp 22452 89
imp 22453 89
imp 22431 22454
imp 22455 89
imp 22446 22456
imp 22456 22446
imp 22458 89
imp 22457 22459
imp 22460 89
imp 22416 22461
all 22462
imp 7354 843
imp 1337 22464
imp 3547 22465
all 22466
= 331 3879
imp 22468 89
all 22469
imp 22470 89
imp 22471 2690
imp 22472 89
imp 22473 89
imp 2681 22474
imp 22475 89
imp 22471 3566
imp 22477 89
imp 22478 89
imp 2681 22479
imp 22480 89
imp 22476 22481
imp 22481 22476
imp 22483 89
imp 22482 22484
imp 22485 89
imp 22467 22486
all 22487
all 22488
spec 3580 2447 3859
spec 22489 2074 22490
spec 22463 1893 22491
spec 22408 2126 22492
mp 18139 22493 3859
mp 22357 3859 3859
intro 22495
intro 22496
mp 22359 22494 22497
intro 22498
dne 22499
mp 20860 22500 3859
mp 20709 3859 22501
intro 22502
mp 20937 22355 22503
mp 3712 3859 22504
intro 22505
mp 20808 3859 3859
intro 22507
intro 22508
mp 20849 3859 22509
intro 22510
dne 22511
mp 20709 22512 3859
= 536 19942
= 479 19958
imp 22515 89
imp 22514 22516
imp 22517 89
= 1039 21418
= 536 21420
imp 22520 89
imp 22519 22521
imp 22522 89
= 1995 21521
= 1039 21523
imp 22525 89
imp 22524 22526
imp 22527 89
= 2076 21623
= 1995 21625
imp 22530 89
imp 22529 22531
imp 22532 89
= 1893 21723
* 2704 2033
= 2076 22535
imp 22536 89
imp 22534 22537
imp 22538 89
* 3150 1899
= 2126 22540
* 3150 2096
= 1893 22542
imp 22543 89
imp 22541 22544
imp 22545 89
* 3879 2447
= 2074 22547
* 3879 1899
= 2126 22549
imp 22550 89
imp 22548 22551
imp 22552 89
* 4294 2071
= 2094 22554
* 4294 2447
= 2074 22556
imp 22557 89
imp 22555 22558
imp 22559 89
* 4322 2704
= 3627 22561
* 4322 2071
= 2094 22563
imp 22564 89
imp 22562 22565
imp 22566 89
* 14679 1893
* 8952 8877
= 22568 22569
* 15267 15735
s 22571
= 2340 22572
imp 22573 89
all 22574
imp 22575 89
* 1 22572
+ 22577 264
= 15931 22578
imp 22579 89
all 22580
imp 22581 89
imp 22582 89
imp 22576 22583
imp 22584 89
* 9183 9105
s 22586
* 22587 5
s 22588
= 2730 22589
imp 22590 89
all 22591
imp 22592 89
* 1 22589
+ 22594 2728
= 17 22595
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
imp 22593 22600
imp 22601 89
imp 22602 89
imp 22585 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 22585 2784
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
+ 5290 4322
* 22620 22620
+ 22621 5290
+ 5381 22622
* 22623 22623
+ 22624 5381
+ 3976 22625
* 22626 22626
+ 22627 3976
+ 5797 22628
* 22629 22629
+ 22630 5797
+ 5503 22631
* 22632 22632
+ 22633 5503
= 22634 2163
imp 22635 89
imp 22619 22636
imp 22637 89
imp 22638 89
imp 22611 22639
imp 22640 89
imp 22641 89
imp 22570 22642
imp 22643 89
imp 22644 89
all 22645
imp 22646 89
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
all 22663
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
all 22681
* 5382 1
= 22683 6170
imp 22684 89
all 22685
imp 22686 89
= 22683 21890
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
imp 22687 22692
imp 22693 89
imp 22694 89
imp 13866 22695
imp 22696 89
imp 22682 89
imp 22697 22698
imp 22697 89
+ 2033 3627
* 22701 22701
+ 22702 2033
+ 2096 22703
* 22704 22704
+ 22705 2096
+ 1899 22706
* 22707 22707
+ 22708 1899
+ 2447 22709
* 22710 22710
+ 22711 2447
+ 2071 22712
* 22713 22713
+ 22714 2071
s 22715
+ 22716 1
= 22717 20866
imp 22718 89
all 22719
imp 22720 89
+ 20871 22715
= 17 22722
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
imp 22721 22727
imp 22728 89
imp 22729 89
imp 12632 22730
imp 22731 89
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
= 20758 2239
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
imp 22756 89
imp 22757 89
imp 22738 22758
imp 22759 89
imp 22700 22760
imp 22761 89
imp 22699 22762
mp 22699 3859 3859
intro 22764
intro 22765
mp 22763 3859 22766
intro 22767
dne 22768
mp 22697 22769 3859
* 5290 3150
= 2033 22771
* 5290 2704
= 3627 22773
imp 22774 89
imp 22772 22775
imp 22776 89
* 5381 3879
= 2096 22778
* 5381 3150
= 2033 22780
imp 22781 89
imp 22779 22782
imp 22783 89
* 3976 4294
= 1899 22785
* 3976 3879
= 2096 22787
imp 22788 89
imp 22786 22789
imp 22790 89
* 5797 4322
= 2447 22792
* 5797 4294
= 1899 22794
imp 22795 89
imp 22793 22796
imp 22797 89
* 5503 5290
= 2071 22799
* 5503 4322
= 2447 22801
imp 22802 89
imp 22800 22803
imp 22804 89
* 5696 5381
= 2704 22806
* 5696 5290
= 2071 22808
imp 22809 89
imp 22807 22810
imp 22811 89
* 5933 3976
= 3150 22813
* 5933 5381
= 2704 22815
imp 22816 89
imp 22814 22817
imp 22818 89
* 6170 5797
= 3879 22820
* 6170 3976
= 3150 22822
imp 22823 89
imp 22821 22824
imp 22825 89
* 6376 5503
= 4294 22827
* 6376 5797
= 3879 22829
imp 22830 89
imp 22828 22831
imp 22832 89
* 6542 5696
= 4322 22834
* 6542 5503
= 4294 22836
imp 22837 89
imp 22835 22838
imp 22839 89
* 6686 5933
= 5290 22841
* 6686 5696
= 4322 22843
imp 22844 89
imp 22842 22845
imp 22846 89
* 8877 6170
= 5381 22848
* 8877 5933
= 5290 22850
imp 22851 89
imp 22849 22852
imp 22853 89
* 8952 6376
= 3976 22855
* 8952 6170
= 5381 22857
imp 22858 89
imp 22856 22859
imp 22860 89
* 8952 2704
= 1039 22862
* 8952 2071
= 536 22864
imp 22865 89
imp 22863 22866
imp 22867 89
* 8952 3627
= 133 22869
* 8952 2094
= 17 22871
imp 22872 89
imp 22870 22873
imp 22874 89
* 3879 2033
= 6686 22876
= 6542 22542
+ 2704 2094
= 6376 22879
+ 2071 3627
= 6170 22881
+ 2447 2126
= 5933 22883
+ 1899 2074
= 5696 22885
imp 22886 89
imp 22884 22887
imp 22888 89
imp 22889 89
imp 22882 22890
imp 22891 89
imp 22892 89
imp 22880 22893
imp 22894 89
imp 22895 89
imp 22878 22896
imp 22897 89
imp 22898 89
imp 22877 22899
imp 22900 89
= 5503 2143
= 5797 2144
= 3976 2145
= 5381 2146
= 5290 2147
= 4322 2148
imp 22907 89
imp 22906 22908
imp 22909 89
imp 22910 89
imp 22905 22911
imp 22912 89
imp 22913 89
imp 22904 22914
imp 22915 89
imp 22916 89
imp 22903 22917
imp 22918 89
imp 22919 89
imp 22902 22920
imp 22921 89
* 9028 6542
= 1 22923
= 1 5797
refl 3976
law 22926
subst 22925 3976 2145 3859 22927
= 17829 22923
subst 12200 1039 22862 3859 12202
* 9028 3150
+ 22931 1
= 22932 22923
refl 17
law 22934
subst 1381 17 22871 3859 22935
* 9028 3627
+ 22931 22937
* 9028 1
= 22938 22939
= 1 6542
refl 6376
law 22942
subst 22941 6376 22879 3859 22943
= 22938 1
* 2094 8952
* 2704 8952
+ 22946 22947
* 8952 22879
+ 3150 3627
* 9028 22950
= 1 22951
= 22951 1
+ 2094 2704
* 8952 22954
+ 3627 3150
* 9028 22956
= 22957 1
+ 22871 22862
+ 22937 22931
= 22960 1
+ 22946 22862
* 3627 9028
+ 22963 22931
+ 22963 1
= 22964 22965
* 1 9028
= 22939 22967
spec 66 8952 3859
spec 22968 2704 22969
refl 22962
law 22971
subst 22966 22862 22947 22970 22972
+ 1 22931
= 22960 22974
spec 22968 2094 22969
refl 22959
law 22977
subst 22975 22871 22946 22976 22978
subst 22961 22962 22948 22973 22979
* 9028 4123
+ 22937 22939
= 22981 22982
* 9105 8
* 9105 5
* 9105 1
+ 22985 22986
= 22984 22987
all 22988
spec 74 8952 3859
spec 22989 2094 22990
spec 22983 2704 22991
subst 22958 22959 22948 22980 22992
= 22951 22939
+ 3150 1
+ 1 3150
= 22995 22996
spec 15 2704 3859
spec 22997 2094 22998
refl 22949
law 23000
subst 22994 22879 22954 22999 23001
subst 22953 22955 22948 22993 23002
subst 22952 22949 22948 23003 23001
+ 22947 22946
* 3150 9028
+ 23006 1
+ 1 23006
= 23007 23008
spec 15 22947 3859
spec 23009 22946 23010
+ 22947 22871
+ 23006 22937
= 23013 23007
refl 23012
law 23015
subst 23014 22871 22946 22976 23016
+ 1 22937
= 22938 23018
+ 22862 22871
refl 23020
law 23021
subst 23019 22862 22947 22970 23022
subst 22945 23012 23005 23017 23023
subst 22945 23005 22948 23011 23024
subst 22945 22948 22949 23004 23025
subst 22940 22879 6376 22944 23026
subst 22933 22871 17 22936 23027
subst 22929 22862 1039 22930 23028
subst 22924 2145 3976 22928 23029
mp 22856 3859 23030
* 9028 6376
= 1 23032
= 1 3976
refl 5381
law 23035
subst 23034 5381 2146 3859 23036
+ 1 148
= 23038 23032
subst 12187 536 22864 3859 12189
* 9028 2704
+ 23041 1
= 23042 23032
subst 17807 133 22869 3859 17809
* 9028 2033
+ 23041 23045
= 23046 22939
= 1 6376
refl 6170
law 23049
subst 23048 6170 22881 3859 23050
= 23046 1
* 3627 8952
* 2071 8952
+ 23053 23054
* 8952 22881
+ 2704 2033
* 9028 23057
= 1 23058
= 23058 1
+ 3627 2071
* 8952 23061
+ 2033 2704
* 9028 23063
= 23064 1
+ 22869 22864
+ 23045 23041
= 23067 1
+ 23053 22864
* 2033 9028
+ 23070 23041
+ 23070 1
= 23071 23072
spec 22968 2071 22969
refl 23069
law 23075
subst 23073 22864 23054 23074 23076
+ 1 23041
= 23067 23078
spec 22968 3627 22969
refl 23066
law 23081
subst 23079 22869 23053 23080 23082
subst 23068 23069 23055 23077 23083
* 9028 8350
+ 23045 22939
= 23085 23086
spec 22989 3627 22990
spec 23087 2071 23088
subst 23065 23066 23055 23084 23089
= 23058 22939
+ 2704 1
+ 1 2704
= 23092 23093
spec 15 2071 3859
spec 23094 3627 23095
refl 23056
law 23097
subst 23091 22881 23061 23096 23098
subst 23060 23062 23055 23090 23099
subst 23059 23056 23055 23100 23098
+ 23054 23053
* 2704 9028
+ 23103 1
+ 1 23103
= 23104 23105
spec 15 23054 3859
spec 23106 23053 23107
+ 23054 22869
+ 23103 23045
= 23110 23104
refl 23109
law 23112
subst 23111 22869 23053 23080 23113
+ 1 23045
= 23046 23115
+ 22864 22869
refl 23117
law 23118
subst 23116 22864 23054 23074 23119
subst 23052 23109 23102 23114 23120
subst 23052 23102 23055 23108 23121
subst 23052 23055 23056 23101 23122
subst 23047 22881 6170 23051 23123
subst 23043 22869 133 23044 23124
subst 23039 22864 536 23040 23125
subst 23033 2146 5381 23037 23126
mp 22858 23031 23127
intro 23128
intro 23129
mp 22907 3859 3859
intro 23131
intro 23132
mp 22909 3859 23133
intro 23134
dne 23135
mp 22907 23130 23136
intro 23137
mp 22906 3859 3859
intro 23139
intro 23140
mp 22909 3859 23141
intro 23142
dne 23143
mp 22906 23138 23144
intro 23145
mp 22910 3859 3859
intro 23147
intro 23148
mp 22912 3859 23149
intro 23150
dne 23151
mp 22910 23146 23152
intro 23153
mp 22905 3859 3859
intro 23155
intro 23156
mp 22912 3859 23157
intro 23158
dne 23159
mp 22905 23154 23160
intro 23161
mp 22913 3859 3859
intro 23163
intro 23164
mp 22915 3859 23165
intro 23166
dne 23167
mp 22913 23162 23168
intro 23169
mp 22904 3859 3859
intro 23171
intro 23172
mp 22915 3859 23173
intro 23174
dne 23175
mp 22904 23170 23176
intro 23177
mp 22916 3859 3859
intro 23179
intro 23180
mp 22918 3859 23181
intro 23182
dne 23183
mp 22916 23178 23184
intro 23185
mp 22903 3859 3859
intro 23187
intro 23188
mp 22918 3859 23189
intro 23190
dne 23191
mp 22903 23186 23192
intro 23193
mp 22919 3859 3859
intro 23195
intro 23196
mp 22921 3859 23197
intro 23198
dne 23199
mp 22919 23194 23200
intro 23201
mp 22902 3859 3859
intro 23203
intro 23204
mp 22921 3859 23205
intro 23206
dne 23207
mp 22902 23202 23208
intro 23209
= 22631 2160
imp 23211 89
imp 22902 23212
imp 23213 89
= 22628 2157
imp 23215 89
imp 22903 23216
imp 23217 89
= 22625 2154
imp 23219 89
imp 22904 23220
imp 23221 89
= 22622 2151
imp 23223 89
imp 22905 23224
imp 23225 89
mp 22907 23139 3859
intro 23227
intro 23228
mp 22907 23229 23136
intro 23230
mp 22906 23231 23144
intro 23232
+ 5381 5290
* 23234 23234
+ 23235 5381
= 23236 13003
= 5381 13000
= 5290 1
imp 23239 89
imp 23238 23240
imp 23241 89
imp 23237 23242
+ 3976 5381
* 23244 23244
+ 23245 3976
= 23246 278
= 3976 5
= 5381 1
imp 23249 89
imp 23248 23250
imp 23251 89
imp 23247 23252
all 23253
+ 5797 17
* 23255 23255
+ 23256 5797
= 23257 278
= 5797 5
imp 23259 288
imp 23260 89
imp 23258 23261
all 23262
all 23263
spec 294 5290 3859
spec 23264 4322 23265
spec 23254 2147 23266
spec 23243 2148 23267
mp 23223 23268 3859
mp 22910 23233 23269
mp 22910 23155 23270
intro 23271
intro 23272
mp 23223 3859 3859
intro 23274
intro 23275
mp 23225 3859 23276
intro 23277
dne 23278
mp 23223 23273 23279
intro 23280
mp 23225 3859 23157
intro 23282
dne 23283
mp 22905 23281 23284
intro 23285
+ 3976 23236
* 23287 23287
+ 23288 3976
= 23289 13060
= 3976 13057
= 23236 1
imp 23292 89
imp 23291 23293
imp 23294 89
imp 23290 23295
+ 5797 23246
* 23297 23297
+ 23298 5797
= 23299 278
= 23246 1
imp 23301 89
imp 23259 23302
imp 23303 89
imp 23300 23304
all 23305
+ 5503 17
* 23307 23307
+ 23308 5503
= 23309 278
= 5503 5
imp 23311 288
imp 23312 89
imp 23310 23313
all 23314
all 23315
spec 294 5381 3859
spec 23316 22622 23317
spec 23306 2146 23318
spec 23296 2151 23319
mp 23219 23320 3859
mp 23226 23286 23321
mp 22913 23171 23322
intro 23323
intro 23324
mp 23219 3859 3859
intro 23326
intro 23327
mp 23221 3859 23328
intro 23329
dne 23330
mp 23219 23325 23331
intro 23332
mp 23221 3859 23173
intro 23334
dne 23335
mp 22904 23333 23336
intro 23337
+ 5797 23289
* 23339 23339
+ 23340 5797
= 23341 13116
= 5797 13113
= 23289 1
imp 23344 89
imp 23343 23345
imp 23346 89
imp 23342 23347
+ 5503 23299
* 23349 23349
+ 23350 5503
= 23351 278
= 23299 1
imp 23353 89
imp 23311 23354
imp 23355 89
imp 23352 23356
all 23357
+ 5696 17
* 23359 23359
+ 23360 5696
= 23361 278
= 5696 5
imp 23363 288
imp 23364 89
imp 23362 23365
all 23366
all 23367
spec 294 3976 3859
spec 23368 22625 23369
spec 23358 2145 23370
spec 23348 2154 23371
mp 23215 23372 3859
mp 23222 23338 23373
mp 22916 23187 23374
intro 23375
intro 23376
mp 23215 3859 3859
intro 23378
intro 23379
mp 23217 3859 23380
intro 23381
dne 23382
mp 23215 23377 23383
intro 23384
mp 23217 3859 23189
intro 23386
dne 23387
mp 22903 23385 23388
intro 23389
+ 5503 23341
* 23391 23391
+ 23392 5503
= 23393 13172
= 5503 13169
= 23341 1
imp 23396 89
imp 23395 23397
imp 23398 89
imp 23394 23399
+ 5696 23351
* 23401 23401
+ 23402 5696
= 23403 278
= 23351 1
imp 23405 89
imp 23363 23406
imp 23407 89
imp 23404 23408
all 23409
+ 5933 17
* 23411 23411
+ 23412 5933
= 23413 278
= 5933 5
imp 23415 288
imp 23416 89
imp 23414 23417
all 23418
all 23419
spec 294 5797 3859
spec 23420 22628 23421
spec 23410 2144 23422
spec 23400 2157 23423
mp 23211 23424 3859
mp 23218 23390 23425
mp 22919 23203 23426
intro 23427
intro 23428
mp 23211 3859 3859
intro 23430
intro 23431
mp 23213 3859 23432
intro 23433
dne 23434
mp 23211 23429 23435
intro 23436
mp 23213 3859 23205
intro 23438
dne 23439
mp 22902 23437 23440
intro 23441
+ 5696 23393
* 23443 23443
+ 23444 5696
= 23445 13228
= 5696 13225
= 23393 1
imp 23448 89
imp 23447 23449
imp 23450 89
imp 23446 23451
+ 5933 23403
* 23453 23453
+ 23454 5933
= 23455 278
= 23403 1
imp 23457 89
imp 23415 23458
imp 23459 89
imp 23456 23460
all 23461
+ 6170 17
* 23463 23463
+ 23464 6170
= 23465 278
= 6170 5
imp 23467 288
imp 23468 89
imp 23466 23469
all 23470
all 23471
spec 294 5503 3859
spec 23472 22631 23473
spec 23462 2143 23474
spec 23452 2160 23475
mp 22635 23476 3859
mp 23214 23442 23477
mp 22922 23210 23478
intro 23479
mp 22886 3859 3859
intro 23481
intro 23482
mp 22888 3859 23483
intro 23484
dne 23485
mp 22886 23480 23486
intro 23487
mp 22884 3859 3859
intro 23489
intro 23490
mp 22888 3859 23491
intro 23492
dne 23493
mp 22884 23488 23494
intro 23495
mp 22889 3859 3859
intro 23497
intro 23498
mp 22891 3859 23499
intro 23500
dne 23501
mp 22889 23496 23502
intro 23503
mp 22882 3859 3859
intro 23505
intro 23506
mp 22891 3859 23507
intro 23508
dne 23509
mp 22882 23504 23510
intro 23511
mp 22892 3859 3859
intro 23513
intro 23514
mp 22894 3859 23515
intro 23516
dne 23517
mp 22892 23512 23518
intro 23519
mp 22880 3859 3859
intro 23521
intro 23522
mp 22894 3859 23523
intro 23524
dne 23525
mp 22880 23520 23526
intro 23527
mp 22895 3859 3859
intro 23529
intro 23530
mp 22897 3859 23531
intro 23532
dne 23533
mp 22895 23528 23534
intro 23535
mp 22878 3859 3859
intro 23537
intro 23538
mp 22897 3859 23539
intro 23540
dne 23541
mp 22878 23536 23542
intro 23543
mp 22898 3859 3859
intro 23545
intro 23546
mp 22900 3859 23547
intro 23548
dne 23549
mp 22898 23544 23550
intro 23551
mp 22877 3859 3859
intro 23553
intro 23554
mp 22900 3859 23555
intro 23556
dne 23557
mp 22877 23552 23558
intro 23559
+ 5933 5696
* 23561 23561
+ 23562 5933
+ 6170 23563
* 23564 23564
+ 23565 6170
+ 6376 23566
* 23567 23567
+ 23568 6376
+ 6542 23569
* 23570 23570
+ 23571 6542
+ 22883 22885
* 23573 23573
+ 23574 22883
+ 22881 23575
* 23576 23576
+ 23577 22881
+ 22879 23578
* 23579 23579
+ 23580 22879
+ 22542 23581
* 23582 23582
+ 23583 22542
= 23572 23584
imp 23585 89
imp 22877 23586
imp 23587 89
= 23569 23581
imp 23589 89
imp 22878 23590
imp 23591 89
= 23566 23578
imp 23593 89
imp 22880 23594
imp 23595 89
= 23563 23575
imp 23597 89
imp 22882 23598
imp 23599 89
mp 22886 23489 3859
intro 23601
intro 23602
mp 22886 23603 23486
intro 23604
mp 22884 23605 23494
intro 23606
+ 6170 5933
* 23608 23608
+ 23609 6170
+ 2071 2074
+ 23611 1
* 23612 23612
+ 23613 23611
= 23610 23614
= 6170 23611
= 5933 1
imp 23617 89
imp 23616 23618
imp 23619 89
imp 23615 23620
+ 6376 6170
* 23622 23622
+ 23623 6376
= 23624 278
= 6376 5
= 6170 1
imp 23627 89
imp 23626 23628
imp 23629 89
imp 23625 23630
all 23631
+ 6542 17
* 23633 23633
+ 23634 6542
= 23635 278
= 6542 5
imp 23637 288
imp 23638 89
imp 23636 23639
all 23640
all 23641
spec 294 5933 3859
spec 23642 5696 23643
spec 23632 22883 23644
spec 23621 22885 23645
mp 23597 23646 3859
mp 22889 23607 23647
mp 22889 23505 23648
intro 23649
intro 23650
mp 23597 3859 3859
intro 23652
intro 23653
mp 23599 3859 23654
intro 23655
dne 23656
mp 23597 23651 23657
intro 23658
mp 23599 3859 23507
intro 23660
dne 23661
mp 22882 23659 23662
intro 23663
+ 6376 23610
* 23665 23665
+ 23666 6376
+ 23057 1
* 23668 23668
+ 23669 23057
= 23667 23670
= 6376 23057
= 23610 1
imp 23673 89
imp 23672 23674
imp 23675 89
imp 23671 23676
+ 6542 23624
* 23678 23678
+ 23679 6542
= 23680 278
= 23624 1
imp 23682 89
imp 23637 23683
imp 23684 89
imp 23681 23685
all 23686
+ 6686 17
* 23688 23688
+ 23689 6686
= 23690 278
= 6686 5
imp 23692 288
imp 23693 89
imp 23691 23694
all 23695
all 23696
spec 294 6170 3859
spec 23697 23563 23698
spec 23687 22881 23699
spec 23677 23575 23700
mp 23593 23701 3859
mp 23600 23664 23702
mp 22892 23521 23703
intro 23704
intro 23705
mp 23593 3859 3859
intro 23707
intro 23708
mp 23595 3859 23709
intro 23710
dne 23711
mp 23593 23706 23712
intro 23713
mp 23595 3859 23523
intro 23715
dne 23716
mp 22880 23714 23717
intro 23718
+ 6542 23667
* 23720 23720
+ 23721 6542
+ 22950 1
* 23723 23723
+ 23724 22950
= 23722 23725
= 6542 22950
= 23667 1
imp 23728 89
imp 23727 23729
imp 23730 89
imp 23726 23731
+ 6686 23680
* 23733 23733
+ 23734 6686
= 23735 278
= 23680 1
imp 23737 89
imp 23692 23738
imp 23739 89
imp 23736 23740
all 23741
+ 8877 17
* 23743 23743
+ 23744 8877
= 23745 278
= 8877 5
imp 23747 288
imp 23748 89
imp 23746 23749
all 23750
all 23751
spec 294 6376 3859
spec 23752 23566 23753
spec 23742 22879 23754
spec 23732 23578 23755
mp 23589 23756 3859
mp 23596 23719 23757
mp 22895 23537 23758
intro 23759
intro 23760
mp 23589 3859 3859
intro 23762
intro 23763
mp 23591 3859 23764
intro 23765
dne 23766
mp 23589 23761 23767
intro 23768
mp 23591 3859 23539
intro 23770
dne 23771
mp 22878 23769 23772
intro 23773
+ 6686 23722
* 23775 23775
+ 23776 6686
+ 22549 1
* 23778 23778
+ 23779 22549
= 23777 23780
= 6686 22549
= 23722 1
imp 23783 89
imp 23782 23784
imp 23785 89
imp 23781 23786
+ 8877 23735
* 23788 23788
+ 23789 8877
= 23790 278
= 23735 1
imp 23792 89
imp 23747 23793
imp 23794 89
imp 23791 23795
all 23796
+ 8952 17
* 23798 23798
+ 23799 8952
= 23800 278
= 8952 5
imp 23802 288
imp 23803 89
imp 23801 23804
all 23805
all 23806
spec 294 6542 3859
spec 23807 23569 23808
spec 23797 22542 23809
spec 23787 23581 23810
mp 23585 23811 3859
mp 23592 23774 23812
mp 22898 23553 23813
intro 23814
intro 23815
mp 23585 3859 3859
intro 23817
intro 23818
mp 23587 3859 23819
intro 23820
dne 23821
mp 23585 23816 23822
intro 23823
mp 23587 3859 23555
intro 23825
dne 23826
mp 22877 23824 23827
intro 23828
+ 6686 23572
* 23830 23830
+ 23831 6686
+ 22876 23584
* 23833 23833
+ 23834 22876
= 23832 23835
+ 8877 23777
* 23837 23837
+ 23838 8877
* 4294 2096
+ 23840 1
* 23841 23841
+ 23842 23840
= 23839 23843
= 8877 23840
= 23777 1
imp 23846 89
imp 23845 23847
imp 23848 89
imp 23844 23849
+ 8952 23790
* 23851 23851
+ 23852 8952
= 23853 278
= 23790 1
imp 23855 89
imp 23802 23856
imp 23857 89
imp 23854 23858
all 23859
+ 9028 17
* 23861 23861
+ 23862 9028
= 23863 278
= 9028 5
imp 23865 288
imp 23866 89
imp 23864 23867
all 23868
all 23869
spec 294 6686 3859
spec 23870 23572 23871
spec 23860 22876 23872
spec 23850 23584 23873
mp 23836 23874 3859
mp 23588 23829 23875
mp 22901 23560 23876
intro 23877
mp 22872 3859 3859
intro 23879
intro 23880
mp 22874 3859 23881
intro 23882
dne 23883
mp 22872 23878 23884
intro 23885
mp 22870 3859 3859
intro 23887
intro 23888
mp 22874 3859 23889
intro 23890
dne 23891
mp 22870 23886 23892
intro 23893
* 9183 5381
s 23895
* 23896 5
s 23897
= 2768 23898
imp 23899 89
all 23900
imp 23901 89
* 1 23898
+ 23903 2766
= 17 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23902 23909
imp 23910 89
imp 23911 89
imp 22585 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
= 22717 20713
imp 23921 89
all 23922
imp 23923 89
+ 20718 22715
= 17 23925
imp 23926 89
all 23927
imp 23928 89
imp 23929 89
imp 23924 23930
imp 23931 89
imp 23932 89
imp 22585 23933
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
all 23939
imp 23940 89
= 8 9183
imp 23942 89
all 23943
imp 23944 89
imp 16080 7466
imp 1337 23946
imp 23945 23947
all 23948
* 9028 4322
s 23950
+ 23951 1
= 23952 16071
imp 23953 89
all 23954
imp 23955 89
= 421 4322
imp 23957 89
all 23958
imp 23959 89
+ 14781 1
= 23961 9028
imp 23962 89
all 23963
imp 23964 89
= 457 9028
imp 23966 89
all 23967
imp 23968 89
= 1 9028
imp 1319 23970
imp 14691 23971
all 23972
imp 23973 89
imp 23969 23974
imp 23975 89
= 23961 15926
imp 23977 89
all 23978
imp 23979 89
+ 14854 1
= 23981 16071
imp 23982 89
all 23983
imp 23984 89
= 457 9105
imp 23986 89
all 23987
imp 23988 89
= 1 9105
imp 1319 23990
imp 14793 23991
all 23992
imp 23993 89
imp 23989 23994
imp 23995 89
= 23981 9105
imp 23997 89
all 23998
imp 23999 89
= 421 5290
imp 24001 89
all 24002
imp 24003 89
* 9105 5290
s 24005
+ 24006 1
s 16076
= 24007 24008
imp 24009 89
all 24010
imp 24011 89
= 8 9262
imp 24013 89
all 24014
imp 24015 89
v n49
= 59 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 7517
imp 1337 24022
imp 24016 24023
all 24024
* 15510 15931
s 24026
= 2340 24027
imp 24028 89
all 24029
imp 24030 89
* 1 24027
+ 24032 264
= 16076 24033
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
imp 24031 24038
imp 24039 89
+ 2096 2033
* 24041 24041
+ 24042 2096
+ 1899 24043
* 24044 24044
+ 24045 1899
+ 2447 24046
* 24047 24047
+ 24048 2447
+ 2071 24049
* 24050 24050
+ 24051 2071
+ 2704 24052
* 24053 24053
+ 24054 2704
s 24055
+ 24056 1
* 5459 5
s 24058
= 24057 24059
imp 24060 89
all 24061
imp 24062 89
* 1 24059
+ 24064 24055
= 17 24065
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 24063 24070
imp 24071 89
imp 24072 89
imp 24040 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
all 24079
imp 24080 89
* 9262 3976
s 24082
* 24083 5
s 24084
= 11602 24085
imp 24086 89
all 24087
imp 24088 89
* 1 24085
+ 24090 11600
= 17 24091
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
imp 24089 24096
imp 24097 89
imp 24098 89
imp 24040 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
= 148 23045
= 133 22937
imp 24109 89
imp 24108 24110
imp 24111 89
imp 24107 24112
imp 24081 24113
imp 24025 24114
imp 24012 24115
imp 24004 24116
imp 24000 24117
imp 23996 24118
imp 23985 24119
+ 15267 1
= 24121 24008
imp 24122 89
all 24123
imp 24124 89
= 457 9183
imp 24126 89
all 24127
imp 24128 89
= 1 9183
imp 1319 24130
imp 14862 24131
all 24132
imp 24133 89
imp 24129 24134
imp 24135 89
= 24121 9183
imp 24137 89
all 24138
imp 24139 89
= 421 5381
imp 24141 89
all 24142
imp 24143 89
+ 23896 1
s 24017
= 24145 24146
imp 24147 89
all 24148
imp 24149 89
= 8 15272
imp 24151 89
all 24152
imp 24153 89
v n50
= 59 24155
imp 24156 89
all 24157
imp 24158 89
imp 24159 7552
imp 1337 24160
imp 24154 24161
all 24162
* 15730 16076
s 24164
= 2340 24165
imp 24166 89
all 24167
imp 24168 89
* 1 24165
+ 24170 264
= 24017 24171
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
imp 24169 24176
imp 24177 89
+ 1899 2096
* 24179 24179
+ 24180 1899
+ 2447 24181
* 24182 24182
+ 24183 2447
+ 2071 24184
* 24185 24185
+ 24186 2071
+ 2704 24187
* 24188 24188
+ 24189 2704
+ 3150 24190
* 24191 24191
+ 24192 3150
s 24193
+ 24194 1
* 5798 5
s 24196
= 24195 24197
imp 24198 89
all 24199
imp 24200 89
* 1 24197
+ 24202 24193
= 17 24203
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
imp 24201 24208
imp 24209 89
imp 24210 89
imp 24178 24211
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
* 15272 5797
s 24220
* 24221 5
s 24222
= 11681 24223
imp 24224 89
all 24225
imp 24226 89
* 1 24223
+ 24228 11679
= 17 24229
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
imp 24227 24234
imp 24235 89
imp 24236 89
imp 24178 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
* 9105 2096
= 305 24246
* 9105 2033
= 148 24248
imp 24249 89
imp 24247 24250
imp 24251 89
imp 24245 24252
imp 24219 24253
imp 24163 24254
imp 24150 24255
imp 24144 24256
imp 24140 24257
imp 24136 24258
imp 24125 24259
all 24260
+ 15510 1
= 24262 24146
imp 24263 89
all 24264
imp 24265 89
= 457 9262
imp 24267 89
all 24268
imp 24269 89
= 1 9262
imp 1319 24271
imp 15276 24272
all 24273
imp 24274 89
imp 24270 24275
imp 24276 89
= 24262 9262
imp 24278 89
all 24279
imp 24280 89
= 421 3976
imp 24282 89
all 24283
imp 24284 89
+ 24083 1
s 24155
= 24286 24287
imp 24288 89
all 24289
imp 24290 89
= 8 15515
imp 24292 89
all 24293
imp 24294 89
v n51
= 59 24296
imp 24297 89
all 24298
imp 24299 89
imp 24300 7599
imp 1337 24301
imp 24295 24302
all 24303
* 15926 24017
s 24305
= 2340 24306
imp 24307 89
all 24308
imp 24309 89
* 1 24306
+ 24311 264
= 24155 24312
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
imp 24310 24317
imp 24318 89
s 20758
+ 24320 1
* 6034 5
s 24322
= 24321 24323
imp 24324 89
all 24325
imp 24326 89
* 1 24323
+ 24328 20758
= 17 24329
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
imp 24327 24334
imp 24335 89
imp 24336 89
imp 24319 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
* 15515 5503
s 24346
* 24347 5
s 24348
= 11758 24349
imp 24350 89
all 24351
imp 24352 89
* 1 24349
+ 24354 11756
= 17 24355
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
imp 24353 24360
imp 24361 89
imp 24362 89
imp 24319 24363
imp 24364 89
imp 24365 89
all 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
* 9183 1899
= 473 24372
* 9183 2096
= 17 24374
imp 24375 89
imp 24373 24376
imp 24377 89
imp 24371 24378
imp 24345 24379
imp 24304 24380
imp 24291 24381
imp 24285 24382
imp 24281 24383
imp 24277 24384
imp 24266 24385
all 24386
all 24387
+ 15730 1
= 24389 24287
imp 24390 89
all 24391
imp 24392 89
= 457 15272
imp 24394 89
all 24395
imp 24396 89
= 1 15272
imp 1319 24398
imp 15519 24399
all 24400
imp 24401 89
imp 24397 24402
imp 24403 89
= 24389 15272
imp 24405 89
all 24406
imp 24407 89
= 421 5797
imp 24409 89
all 24410
imp 24411 89
+ 24221 1
s 24296
= 24413 24414
imp 24415 89
all 24416
imp 24417 89
= 8 15735
imp 24419 89
all 24420
imp 24421 89
v n52
= 59 24423
imp 24424 89
all 24425
imp 24426 89
imp 24427 7648
imp 1337 24428
imp 24422 24429
all 24430
* 16071 24155
s 24432
= 2340 24433
imp 24434 89
all 24435
imp 24436 89
* 1 24433
+ 24438 264
= 24296 24439
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 24437 24444
imp 24445 89
+ 2071 2447
* 24447 24447
+ 24448 2071
+ 2704 24449
* 24450 24450
+ 24451 2704
+ 3150 24452
* 24453 24453
+ 24454 3150
+ 3879 24455
* 24456 24456
+ 24457 3879
+ 4294 24458
* 24459 24459
+ 24460 4294
s 24461
+ 24462 1
* 6247 5
s 24464
= 24463 24465
imp 24466 89
all 24467
imp 24468 89
* 1 24465
+ 24470 24461
= 17 24471
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
imp 24469 24476
imp 24477 89
imp 24478 89
imp 24446 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
* 15735 5696
s 24488
* 24489 5
s 24490
= 11833 24491
imp 24492 89
all 24493
imp 24494 89
* 1 24491
+ 24496 11831
= 17 24497
imp 24498 89
all 24499
imp 24500 89
imp 24501 89
imp 24495 24502
imp 24503 89
imp 24504 89
imp 24446 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
* 9262 2447
= 133 24514
* 9262 1899
= 17 24516
imp 24517 89
imp 24515 24518
imp 24519 89
imp 24513 24520
imp 24487 24521
imp 24431 24522
imp 24418 24523
imp 24412 24524
imp 24408 24525
imp 24404 24526
imp 24393 24527
all 24528
all 24529
all 24530
+ 15926 1
= 24532 24414
imp 24533 89
all 24534
imp 24535 89
= 457 15515
imp 24537 89
all 24538
imp 24539 89
= 1 15515
imp 1319 24541
imp 15739 24542
all 24543
imp 24544 89
imp 24540 24545
imp 24546 89
= 24532 15515
imp 24548 89
all 24549
imp 24550 89
= 421 5503
imp 24552 89
all 24553
imp 24554 89
+ 24347 1
s 24423
= 24556 24557
imp 24558 89
all 24559
imp 24560 89
= 8 15931
imp 24562 89
all 24563
imp 24564 89
v n53
= 59 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 7698
imp 1337 24571
imp 24565 24572
all 24573
* 24008 24296
s 24575
= 2340 24576
imp 24577 89
all 24578
imp 24579 89
* 1 24576
+ 24581 264
= 24423 24582
imp 24583 89
all 24584
imp 24585 89
imp 24586 89
imp 24580 24587
imp 24588 89
+ 2704 2071
* 24590 24590
+ 24591 2704
+ 3150 24592
* 24593 24593
+ 24594 3150
+ 3879 24595
* 24596 24596
+ 24597 3879
+ 4294 24598
* 24599 24599
+ 24600 4294
+ 4322 24601
* 24602 24602
+ 24603 4322
s 24604
+ 24605 1
* 6432 5
s 24607
= 24606 24608
imp 24609 89
all 24610
imp 24611 89
* 1 24608
+ 24613 24604
= 17 24614
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
imp 24612 24619
imp 24620 89
imp 24621 89
imp 24589 24622
imp 24623 89
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
* 15931 5933
s 24631
* 24632 5
s 24633
= 11899 24634
imp 24635 89
all 24636
imp 24637 89
* 1 24634
+ 24639 11897
= 17 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 24638 24645
imp 24646 89
imp 24647 89
imp 24589 24648
imp 24649 89
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
all 24654
imp 24655 89
* 15272 2071
= 133 24657
* 15272 2447
= 17 24659
imp 24660 89
imp 24658 24661
imp 24662 89
imp 24656 24663
imp 24630 24664
imp 24574 24665
imp 24561 24666
imp 24555 24667
imp 24551 24668
imp 24547 24669
imp 24536 24670
all 24671
all 24672
all 24673
all 24674
+ 16071 1
= 24676 24557
imp 24677 89
all 24678
imp 24679 89
= 457 15735
imp 24681 89
all 24682
imp 24683 89
= 1 15735
imp 1319 24685
imp 15935 24686
all 24687
imp 24688 89
imp 24684 24689
imp 24690 89
= 24676 15735
imp 24692 89
all 24693
imp 24694 89
= 421 5696
imp 24696 89
all 24697
imp 24698 89
+ 24489 1
s 24566
= 24700 24701
imp 24702 89
all 24703
imp 24704 89
= 8 16076
imp 24706 89
all 24707
imp 24708 89
v n54
= 59 24710
imp 24711 89
all 24712
imp 24713 89
imp 24714 7741
imp 1337 24715
imp 24709 24716
all 24717
* 24146 24423
s 24719
= 2340 24720
imp 24721 89
all 24722
imp 24723 89
* 1 24720
+ 24725 264
= 24566 24726
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
imp 24724 24731
imp 24732 89
+ 3150 2704
* 24734 24734
+ 24735 3150
+ 3879 24736
* 24737 24737
+ 24738 3879
+ 4294 24739
* 24740 24740
+ 24741 4294
+ 4322 24742
* 24743 24743
+ 24744 4322
+ 5290 24745
* 24746 24746
+ 24747 5290
s 24748
+ 24749 1
* 6594 5
s 24751
= 24750 24752
imp 24753 89
all 24754
imp 24755 89
* 1 24752
+ 24757 24748
= 17 24758
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
imp 24756 24763
imp 24764 89
imp 24765 89
imp 24733 24766
imp 24767 89
imp 24768 89
all 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
* 16076 6170
s 24775
* 24776 5
s 24777
= 2768 24778
imp 24779 89
all 24780
imp 24781 89
* 1 24778
+ 24783 2766
= 17 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
imp 24782 24789
imp 24790 89
imp 24791 89
imp 24733 24792
imp 24793 89
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
all 24798
imp 24799 89
* 15515 2704
= 133 24801
* 15515 2071
= 17 24803
imp 24804 89
imp 24802 24805
imp 24806 89
imp 24800 24807
imp 24774 24808
imp 24718 24809
imp 24705 24810
imp 24699 24811
imp 24695 24812
imp 24691 24813
imp 24680 24814
all 24815
all 24816
all 24817
all 24818
all 24819
+ 24008 1
= 24821 24701
imp 24822 89
all 24823
imp 24824 89
= 457 15931
imp 24826 89
all 24827
imp 24828 89
= 1 15931
imp 1319 24830
imp 16080 24831
all 24832
imp 24833 89
imp 24829 24834
imp 24835 89
= 24821 15931
imp 24837 89
all 24838
imp 24839 89
= 421 5933
imp 24841 89
all 24842
imp 24843 89
+ 24632 1
s 24710
= 24845 24846
imp 24847 89
all 24848
imp 24849 89
= 8 24017
imp 24851 89
all 24852
imp 24853 89
v n55
= 59 24855
imp 24856 89
all 24857
imp 24858 89
imp 24859 7769
imp 1337 24860
imp 24854 24861
all 24862
* 24287 24566
s 24864
= 2340 24865
imp 24866 89
all 24867
imp 24868 89
* 1 24865
+ 24870 264
= 24710 24871
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
imp 24869 24876
imp 24877 89
+ 3879 1039
* 24879 24879
+ 24880 3879
+ 4294 24881
* 24882 24882
+ 24883 4294
+ 4322 24884
* 24885 24885
+ 24886 4322
+ 5290 24887
* 24888 24888
+ 24889 5290
+ 5381 24890
* 24891 24891
+ 24892 5381
s 24893
+ 24894 1
* 13990 5
s 24896
= 24895 24897
imp 24898 89
all 24899
imp 24900 89
* 1 24897
+ 24902 24893
= 17 24903
imp 24904 89
all 24905
imp 24906 89
imp 24907 89
imp 24901 24908
imp 24909 89
imp 24910 89
imp 24878 24911
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
* 24017 6376
s 24920
* 24921 5
s 24922
= 2768 24923
imp 24924 89
all 24925
imp 24926 89
* 1 24923
+ 24928 2766
= 17 24929
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
imp 24927 24934
imp 24935 89
imp 24936 89
imp 24878 24937
imp 24938 89
imp 24939 89
all 24940
imp 24941 89
imp 24942 89
all 24943
imp 24944 89
* 15735 3150
= 133 24946
* 15735 2704
= 17 24948
imp 24949 89
imp 24947 24950
imp 24951 89
imp 24945 24952
imp 24919 24953
imp 24863 24954
imp 24850 24955
imp 24844 24956
imp 24840 24957
imp 24836 24958
imp 24825 24959
all 24960
all 24961
all 24962
all 24963
all 24964
all 24965
+ 24146 1
= 24967 24846
imp 24968 89
all 24969
imp 24970 89
= 457 16076
imp 24972 89
all 24973
imp 24974 89
= 1 16076
imp 1319 24976
imp 24021 24977
all 24978
imp 24979 89
imp 24975 24980
imp 24981 89
= 24967 16076
imp 24983 89
all 24984
imp 24985 89
= 421 6170
imp 24987 89
all 24988
imp 24989 89
+ 24776 1
s 24855
= 24991 24992
imp 24993 89
all 24994
imp 24995 89
= 8 24155
imp 24997 89
all 24998
imp 24999 89
v n56
= 59 25001
imp 25002 89
all 25003
imp 25004 89
imp 25005 12613
imp 1337 25006
imp 25000 25007
all 25008
* 24414 24710
s 25010
= 2340 25011
imp 25012 89
all 25013
imp 25014 89
* 1 25011
+ 25016 264
= 24855 25017
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
imp 25015 25022
imp 25023 89
+ 4322 2716
* 25025 25025
+ 25026 4322
+ 5290 25027
* 25028 25028
+ 25029 5290
+ 5381 25030
* 25031 25031
+ 25032 5381
+ 3976 25033
* 25034 25034
+ 25035 3976
s 25036
+ 25037 1
* 14130 5
s 25039
= 25038 25040
imp 25041 89
all 25042
imp 25043 89
* 1 25040
+ 25045 25036
= 17 25046
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 25044 25051
imp 25052 89
imp 25053 89
imp 25024 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
* 24155 6542
s 25063
* 25064 5
s 25065
= 2768 25066
imp 25067 89
all 25068
imp 25069 89
* 1 25066
+ 25071 2766
= 17 25072
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
imp 25070 25077
imp 25078 89
imp 25079 89
imp 25024 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
* 15931 3879
= 133 25089
* 15931 3150
= 17 25091
imp 25092 89
imp 25090 25093
imp 25094 89
imp 25088 25095
imp 25062 25096
imp 25009 25097
imp 24996 25098
imp 24990 25099
imp 24986 25100
imp 24982 25101
imp 24971 25102
all 25103
all 25104
all 25105
all 25106
all 25107
all 25108
all 25109
+ 24287 1
= 25111 24992
imp 25112 89
all 25113
imp 25114 89
= 457 24017
imp 25116 89
all 25117
imp 25118 89
= 1 24017
imp 1319 25120
imp 24159 25121
all 25122
imp 25123 89
imp 25119 25124
imp 25125 89
= 25111 24017
imp 25127 89
all 25128
imp 25129 89
= 421 6376
imp 25131 89
all 25132
imp 25133 89
+ 24921 1
s 25001
= 25135 25136
imp 25137 89
all 25138
imp 25139 89
= 8 24296
imp 25141 89
all 25142
imp 25143 89
v n57
= 59 25145
imp 25146 89
all 25147
imp 25148 89
imp 25149 14002
imp 1337 25150
imp 25144 25151
all 25152
* 24557 24855
s 25154
= 2340 25155
imp 25156 89
all 25157
imp 25158 89
* 1 25155
+ 25160 264
= 25001 25161
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
imp 25159 25166
imp 25167 89
+ 5381 2719
* 25169 25169
+ 25170 5381
+ 3976 25171
* 25172 25172
+ 25173 3976
+ 5797 25174
* 25175 25175
+ 25176 5797
s 25177
+ 25178 1
* 14268 5
s 25180
= 25179 25181
imp 25182 89
all 25183
imp 25184 89
* 1 25181
+ 25186 25177
= 17 25187
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
imp 25185 25192
imp 25193 89
imp 25194 89
imp 25168 25195
imp 25196 89
imp 25197 89
all 25198
imp 25199 89
imp 25200 89
all 25201
imp 25202 89
* 24296 6686
s 25204
* 25205 5
s 25206
= 2768 25207
imp 25208 89
all 25209
imp 25210 89
* 1 25207
+ 25212 2766
= 17 25213
imp 25214 89
all 25215
imp 25216 89
imp 25217 89
imp 25211 25218
imp 25219 89
imp 25220 89
imp 25168 25221
imp 25222 89
imp 25223 89
all 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
* 16076 4294
= 133 25230
* 16076 536
= 17 25232
imp 25233 89
imp 25231 25234
imp 25235 89
imp 25229 25236
imp 25203 25237
imp 25153 25238
imp 25140 25239
imp 25134 25240
imp 25130 25241
imp 25126 25242
imp 25115 25243
all 25244
all 25245
all 25246
all 25247
all 25248
all 25249
all 25250
all 25251
+ 24414 1
= 25253 25136
imp 25254 89
all 25255
imp 25256 89
= 457 24155
imp 25258 89
all 25259
imp 25260 89
= 1 24155
imp 1319 25262
imp 24300 25263
all 25264
imp 25265 89
imp 25261 25266
imp 25267 89
= 25253 24155
imp 25269 89
all 25270
imp 25271 89
= 421 6542
imp 25273 89
all 25274
imp 25275 89
+ 25064 1
s 25145
= 25277 25278
imp 25279 89
all 25280
imp 25281 89
= 8 24423
imp 25283 89
all 25284
imp 25285 89
v n58
= 59 25287
imp 25288 89
all 25289
imp 25290 89
imp 25291 14142
imp 1337 25292
imp 25286 25293
all 25294
* 24701 25001
s 25296
= 2340 25297
imp 25298 89
all 25299
imp 25300 89
* 1 25297
+ 25302 264
= 25145 25303
imp 25304 89
all 25305
imp 25306 89
imp 25307 89
imp 25301 25308
imp 25309 89
+ 5797 2722
* 25311 25311
+ 25312 5797
+ 5503 25313
* 25314 25314
+ 25315 5503
s 25316
+ 25317 1
* 14407 5
s 25319
= 25318 25320
imp 25321 89
all 25322
imp 25323 89
* 1 25320
+ 25325 25316
= 17 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25324 25331
imp 25332 89
imp 25333 89
imp 25310 25334
imp 25335 89
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
* 24423 8877
s 25343
* 25344 5
s 25345
= 2768 25346
imp 25347 89
all 25348
imp 25349 89
* 1 25346
+ 25351 2766
= 17 25352
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 25350 25357
imp 25358 89
imp 25359 89
imp 25310 25360
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
* 24017 1039
= 133 25369
* 24017 536
= 17 25371
imp 25372 89
imp 25370 25373
imp 25374 89
imp 25368 25375
imp 25342 25376
imp 25295 25377
imp 25282 25378
imp 25276 25379
imp 25272 25380
imp 25268 25381
imp 25257 25382
all 25383
all 25384
all 25385
all 25386
all 25387
all 25388
all 25389
all 25390
all 25391
+ 24557 1
= 25393 25278
imp 25394 89
all 25395
imp 25396 89
= 457 24296
imp 25398 89
all 25399
imp 25400 89
= 1 24296
imp 1319 25402
imp 24427 25403
all 25404
imp 25405 89
imp 25401 25406
imp 25407 89
= 25393 24296
imp 25409 89
all 25410
imp 25411 89
= 421 6686
imp 25413 89
all 25414
imp 25415 89
+ 25205 1
s 25287
= 25417 25418
imp 25419 89
all 25420
imp 25421 89
= 8 24566
imp 25423 89
all 25424
imp 25425 89
v n59
= 59 25427
imp 25428 89
all 25429
imp 25430 89
imp 25431 14280
imp 1337 25432
imp 25426 25433
all 25434
* 24846 25145
s 25436
= 2340 25437
imp 25438 89
all 25439
imp 25440 89
* 1 25437
+ 25442 264
= 25287 25443
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 25441 25448
imp 25449 89
+ 5696 2725
* 25451 25451
+ 25452 5696
s 25453
+ 25454 1
* 14544 5
s 25456
= 25455 25457
imp 25458 89
all 25459
imp 25460 89
* 1 25457
+ 25462 25453
= 17 25463
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
imp 25461 25468
imp 25469 89
imp 25470 89
imp 25450 25471
imp 25472 89
imp 25473 89
all 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
* 24566 8952
s 25480
* 25481 5
s 25482
= 2768 25483
imp 25484 89
all 25485
imp 25486 89
* 1 25483
+ 25488 2766
= 17 25489
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
imp 25487 25494
imp 25495 89
imp 25496 89
imp 25450 25497
imp 25498 89
imp 25499 89
all 25500
imp 25501 89
imp 25502 89
all 25503
imp 25504 89
* 24155 1039
= 133 25506
* 24155 536
= 17 25508
imp 25509 89
imp 25507 25510
imp 25511 89
imp 25505 25512
imp 25479 25513
imp 25435 25514
imp 25422 25515
imp 25416 25516
imp 25412 25517
imp 25408 25518
imp 25397 25519
all 25520
all 25521
all 25522
all 25523
all 25524
all 25525
all 25526
all 25527
all 25528
all 25529
+ 24701 1
= 25531 25418
imp 25532 89
all 25533
imp 25534 89
= 457 24423
imp 25536 89
all 25537
imp 25538 89
= 1 24423
imp 1319 25540
imp 24570 25541
all 25542
imp 25543 89
imp 25539 25544
imp 25545 89
= 25531 24423
imp 25547 89
all 25548
imp 25549 89
= 421 8877
imp 25551 89
all 25552
imp 25553 89
+ 25344 1
s 25427
= 25555 25556
imp 25557 89
all 25558
imp 25559 89
= 8 24710
imp 25561 89
all 25562
imp 25563 89
v n60
= 59 25565
imp 25566 89
all 25567
imp 25568 89
imp 25569 14419
imp 1337 25570
imp 25564 25571
all 25572
* 24992 25287
s 25574
= 2340 25575
imp 25576 89
all 25577
imp 25578 89
* 1 25575
+ 25580 264
= 25427 25581
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
imp 25579 25586
imp 25587 89
* 14679 5
s 25589
= 2730 25590
imp 25591 89
all 25592
imp 25593 89
* 1 25590
+ 25595 2728
= 17 25596
imp 25597 89
all 25598
imp 25599 89
imp 25600 89
imp 25594 25601
imp 25602 89
imp 25603 89
imp 25588 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
* 24710 9028
s 25613
* 25614 5
s 25615
= 2768 25616
imp 25617 89
all 25618
imp 25619 89
* 1 25616
+ 25621 2766
= 17 25622
imp 25623 89
all 25624
imp 25625 89
imp 25626 89
imp 25620 25627
imp 25628 89
imp 25629 89
imp 25588 25630
imp 25631 89
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
all 25636
imp 25637 89
* 24296 1039
= 133 25639
* 24296 536
= 17 25641
imp 25642 89
imp 25640 25643
imp 25644 89
imp 25638 25645
imp 25612 25646
imp 25573 25647
imp 25560 25648
imp 25554 25649
imp 25550 25650
imp 25546 25651
imp 25535 25652
all 25653
all 25654
all 25655
all 25656
all 25657
all 25658
all 25659
all 25660
all 25661
all 25662
all 25663
+ 24846 1
= 25665 25556
imp 25666 89
all 25667
imp 25668 89
= 457 24566
imp 25670 89
all 25671
imp 25672 89
= 1 24566
imp 1319 25674
imp 24714 25675
all 25676
imp 25677 89
imp 25673 25678
imp 25679 89
= 25665 24566
imp 25681 89
all 25682
imp 25683 89
* 24566 2126
s 25685
+ 25686 1
s 25565
= 25687 25688
imp 25689 89
all 25690
imp 25691 89
= 8 24855
imp 25693 89
all 25694
imp 25695 89
v n61
= 59 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 3639
imp 1337 25702
imp 25696 25703
all 25704
* 25136 25427
s 25706
= 2340 25707
imp 25708 89
all 25709
imp 25710 89
* 1 25707
+ 25712 264
= 25565 25713
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
imp 25711 25718
imp 25719 89
imp 25720 3671
imp 25721 89
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
all 25726
imp 25727 89
* 24855 2094
s 25729
* 25730 5
s 25731
= 2768 25732
imp 25733 89
all 25734
imp 25735 89
* 1 25732
+ 25737 2766
= 17 25738
imp 25739 89
all 25740
imp 25741 89
imp 25742 89
imp 25736 25743
imp 25744 89
imp 25745 89
imp 25720 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25751 89
all 25752
imp 25753 89
* 24423 1039
= 133 25755
* 24423 536
= 17 25757
imp 25758 89
imp 25756 25759
imp 25760 89
imp 25754 25761
imp 25728 25762
imp 25705 25763
imp 25692 25764
imp 3619 25765
imp 25684 25766
imp 25680 25767
imp 25669 25768
all 25769
all 25770
all 25771
all 25772
all 25773
all 25774
all 25775
all 25776
all 25777
all 25778
all 25779
all 25780
+ 24992 1
= 25782 25688
imp 25783 89
all 25784
imp 25785 89
= 25782 2074
imp 25787 89
all 25788
imp 25789 89
s 25697
= 3622 25791
imp 25792 89
all 25793
imp 25794 89
= 8 25001
imp 25796 89
all 25797
imp 25798 89
v n62
= 59 25800
imp 25801 89
all 25802
imp 25803 89
imp 25804 3639
imp 1337 25805
imp 25799 25806
all 25807
* 25278 25565
s 25809
= 2340 25810
imp 25811 89
all 25812
imp 25813 89
* 1 25810
+ 25815 264
= 25697 25816
imp 25817 89
all 25818
imp 25819 89
imp 25820 89
imp 25814 25821
imp 25822 89
imp 25823 3671
imp 25824 89
imp 25825 89
all 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
imp 25823 3697
imp 25832 89
imp 25833 89
all 25834
imp 25835 89
imp 25836 89
all 25837
imp 25838 89
imp 25839 3712
imp 25831 25840
imp 25808 25841
imp 25795 25842
imp 3619 25843
imp 25790 25844
imp 3611 25845
imp 25786 25846
all 25847
all 25848
all 25849
all 25850
all 25851
all 25852
all 25853
all 25854
all 25855
all 25856
all 25857
all 25858
all 25859
spec 25860 8952 3859
spec 25781 4294 25861
spec 25664 2096 25862
spec 25530 2033 25863
spec 25392 3627 25864
spec 25252 2094 25865
spec 25110 2074 25866
spec 24966 2126 25867
spec 24820 305 25868
spec 24675 148 25869
spec 24531 133 25870
spec 24388 17 25871
spec 24261 5 25872
spec 24120 1 25873
+ 15735 1
= 25875 15926
imp 25876 89
all 25877
imp 25878 89
= 23961 15735
imp 25880 89
all 25881
imp 25882 89
= 23981 15931
imp 25884 89
all 25885
imp 25886 89
+ 15931 1
= 25888 5
imp 25889 89
all 25890
imp 25891 89
= 23981 5
imp 25893 89
all 25894
imp 25895 89
imp 25892 25896
imp 25887 25897
= 24121 17
imp 25899 89
all 25900
imp 25901 89
= 24121 5
imp 25903 89
all 25904
imp 25905 89
imp 129 25906
imp 25902 25907
all 25908
spec 146 14679 3859
spec 25909 15515 25910
spec 25898 15730 25911
s 14781
+ 25913 1
= 25914 15926
imp 25915 89
all 25916
imp 25917 89
s 14854
+ 25919 1
= 25920 6
imp 25921 89
all 25922
imp 25923 89
imp 25924 25896
spec 740 14679 3859
spec 25925 15515 25926
mp 25918 25927 3859
mp 25883 25912 25928
spec 123 15515 3859
mp 25879 25929 25930
mp 23980 25874 25931
mp 23976 25932 3859
= 23961 14781
imp 25934 89
all 25935
imp 25936 89
= 23981 14854
imp 25938 89
all 25939
imp 25940 89
imp 25896 25896
imp 25941 25942
spec 25909 14679 25910
spec 25943 8952 25944
spec 107 14679 3859
mp 25937 25945 25946
= 25914 9028
imp 25948 89
all 25949
imp 25950 89
= 23961 25913
imp 25952 89
all 25953
imp 25954 89
= 23981 25919
imp 25956 89
all 25957
imp 25958 89
= 25920 5
imp 25960 89
all 25961
imp 25962 89
imp 25963 25896
imp 25959 25964
s 14679
spec 25909 25966 25910
spec 25965 8952 25967
spec 123 14679 3859
mp 25955 25968 25969
mp 25951 25970 3859
mp 23965 25947 25971
mp 23965 25933 25972
* 14679 4294
= 8877 25974
= 421 8952
imp 25976 89
all 25977
imp 25978 89
= 421 9028
imp 25980 89
all 25981
imp 25982 89
* 14781 1
= 8952 25984
imp 25985 425
imp 25983 25986
* 14854 1
= 5 25988
imp 25989 425
imp 649 25990
all 25991
spec 2889 14679 3859
spec 25992 8877 25993
spec 25987 4294 25994
mp 25979 25995 3859
* 14781 4322
= 1 25997
refl 25974
law 25999
subst 25998 25974 8877 3859 26000
mp 25975 25996 26001
mp 23960 25973 26002
* 9028 8952
s 26004
+ 26005 1
= 26006 16071
imp 26007 89
all 26008
imp 26009 89
= 23952 26005
imp 26011 89
all 26012
imp 26013 89
* 9105 9028
s 26015
= 24007 26016
imp 26017 89
all 26018
imp 26019 89
+ 26016 1
= 26021 5
imp 26022 89
all 26023
imp 26024 89
= 24007 5
imp 26026 89
all 26027
imp 26028 89
imp 26025 26029
imp 26020 26030
= 24145 17
imp 26032 89
all 26033
imp 26034 89
= 24145 5
imp 26036 89
all 26037
imp 26038 89
imp 129 26039
imp 26035 26040
all 26041
s 22569
* 8952 4294
s 26044
spec 146 26045 3859
spec 26042 26043 26046
spec 26031 15926 26047
+ 23950 1
= 26049 26004
imp 26050 89
all 26051
imp 26052 89
+ 24005 1
= 26054 5
imp 26055 89
all 26056
imp 26057 89
= 24007 6
imp 26059 89
all 26060
imp 26061 89
imp 26058 26062
spec 196 26044 3859
spec 26063 22569 26064
= 12659 8952
imp 26066 89
all 26067
imp 26068 89
+ 9028 1
= 26070 9028
imp 26071 89
all 26072
imp 26073 89
+ 9105 1
= 26075 9105
imp 26076 89
all 26077
imp 26078 89
= 26054 22985
imp 26080 89
all 26081
imp 26082 89
imp 12676 26083
imp 26079 26084
+ 9183 1
= 26086 9183
imp 26087 89
all 26088
imp 26089 89
* 9183 17
+ 26091 1
* 9183 5
= 26092 26093
imp 26094 89
all 26095
imp 26096 89
imp 129 26097
imp 26090 26098
all 26099
+ 9262 1
= 26101 133
imp 26102 89
all 26103
imp 26104 89
* 9262 17
+ 26106 1
= 26107 169
imp 26108 89
all 26109
imp 26110 89
imp 129 26111
imp 26105 26112
all 26113
all 26114
spec 178 8952 3859
spec 26115 8952 26116
spec 26100 4294 26117
spec 26085 8877 26118
spec 107 8952 3859
mp 26074 26119 26120
= 421 14781
imp 26122 89
all 26123
imp 26124 89
= 421 14854
imp 26126 89
all 26127
imp 26128 89
= 8 9028
imp 26130 89
all 26131
imp 26132 89
imp 25985 26133
imp 26129 26134
= 421 15267
imp 26136 89
all 26137
imp 26138 89
imp 25989 225
imp 26139 26140
all 26141
spec 2894 14679 3859
spec 26142 8877 26143
spec 26135 4294 26144
spec 431 9028 3859
mp 26125 26145 26146
mp 25975 26147 26001
mp 26069 26121 26148
mp 26053 26065 26149
mp 26014 26048 26150
mp 26010 26151 3859
mp 23956 26003 26152
= 457 14781
imp 26154 89
all 26155
imp 26156 89
= 59 14854
imp 26158 89
all 26159
imp 26160 89
= 1 14781
imp 1319 26162
imp 26161 26163
all 26164
imp 26165 89
imp 26157 26166
imp 26167 89
= 8 14854
imp 26169 89
all 26170
imp 26171 89
imp 16080 14556
imp 1337 26173
imp 26172 26174
all 26175
= 8 15267
imp 26177 89
all 26178
imp 26179 89
imp 24021 14691
imp 1337 26181
imp 26180 26182
all 26183
= 457 14854
imp 26185 89
all 26186
imp 26187 89
= 59 15267
imp 26189 89
all 26190
imp 26191 89
= 1 14854
imp 1319 26193
imp 26192 26194
all 26195
imp 26196 89
imp 26188 26197
imp 26198 89
imp 24021 756
imp 1337 26200
imp 24016 26201
all 26202
imp 25985 26203
imp 26199 26204
imp 26184 26205
= 8 15510
imp 26207 89
all 26208
imp 26209 89
imp 24159 843
imp 1337 26211
imp 26210 26212
all 26213
= 457 15267
imp 26215 89
all 26216
imp 26217 89
= 59 15510
imp 26219 89
all 26220
imp 26221 89
= 1 15267
imp 1319 26223
imp 26222 26224
all 26225
imp 26226 89
imp 26218 26227
imp 26228 89
imp 24159 756
imp 1337 26230
imp 24154 26231
all 26232
imp 25989 26233
imp 26229 26234
imp 26214 26235
all 26236
imp 24300 843
imp 1337 26238
imp 3547 26239
all 26240
imp 24300 756
imp 1337 26242
imp 795 26243
all 26244
imp 3583 26245
imp 2681 26246
imp 26241 26247
all 26248
all 26249
spec 3589 15735 3859
spec 26250 9028 26251
spec 26237 8877 26252
spec 26206 4294 26253
mp 26176 26254 3859
mp 26168 26255 3859
mp 25975 26256 26001
mp 23949 26153 26257
mp 23941 26258 3859
= 3451 16207
imp 26260 89
all 26261
imp 26262 89
+ 16212 3449
= 17 26264
imp 26265 89
all 26266
imp 26267 89
imp 26268 89
imp 26263 26269
imp 26270 89
imp 26271 89
imp 24040 26272
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
= 14781 214
imp 26281 89
all 26282
= 14679 0
imp 26284 89
spec 219 14679 3859
= 0 14679
= 0 1
imp 26288 89
imp 425 26289
spec 210 0 3859
spec 26290 14679 26291
mp 26125 26292 26146
refl 14679
law 26294
subst 26162 14679 0 3859 26295
mp 26287 26293 26296
intro 26297
mp 26285 26286 26298
= 2126 23950
* 2126 214
* 23950 214
= 26301 26302
* 2074 214
* 24005 214
= 26304 26305
= 2074 24005
imp 26306 26307
* 2094 214
= 26309 242
imp 26310 20557
all 26311
spec 250 2126 3859
spec 26312 23950 26313
spec 26308 1 26314
* 2074 1
* 24005 1
= 26316 26317
* 2074 14854
= 26319 1
* 14781 2126
* 23950 14781
* 14854 2074
= 26323 1
= 26015 1
* 9028 25997
* 14854 5290
* 9105 26327
= 26328 1
* 4322 9028
* 9028 9105
* 4322 26331
+ 26330 26332
* 24005 14854
= 1 26334
= 26334 1
+ 51 9105
* 26330 26337
* 5290 9105
+ 51 9183
* 26339 26340
= 26341 1
* 26330 51
* 26330 9105
+ 26343 26344
* 26339 51
* 26339 9183
+ 26346 26347
= 26348 1
+ 26330 26344
+ 26339 26347
+ 26339 1
= 26351 26352
* 26339 1
* 5290 22986
= 26354 26355
* 5381 5
* 26357 1
* 5381 59
= 26358 26359
all 26360
spec 86 4322 3859
spec 26361 9028 26362
spec 26356 9105 26363
refl 26350
law 26365
subst 26353 26344 26332 26364 26366
+ 1 26347
= 26348 26368
spec 53 26330 3859
refl 26345
law 26371
subst 26369 26343 26330 26370 26372
subst 26349 26350 26333 26367 26373
* 26339 421
+ 26346 26354
= 26375 26376
* 5381 9183
* 26378 8
* 26378 5
* 26378 1
+ 26380 26381
= 26379 26382
all 26383
spec 74 26330 3859
spec 26384 51 26385
spec 26377 9105 26386
subst 26342 26345 26333 26374 26387
* 26330 14781
* 26339 14854
= 26390 26354
= 14854 1
+ 9105 51
+ 1 9183
= 26086 26394
spec 15 9105 3859
spec 26395 51 26396
+ 9183 51
= 1 26398
= 26398 1
+ 9105 0
s 26401
+ 9183 0
s 26403
= 26404 214
add0 9105
law 26406
refl 26402
law 26408
subst 26405 26401 9105 26407 26409
addS 9105 0
law 26411
subst 26400 26402 14781 26410 26412
refl 26393
law 26414
subst 26399 26393 14781 26413 26415
subst 26392 26393 26337 26397 26416
refl 26389
law 26418
subst 26391 14781 26337 26417 26419
* 1 14854
= 26334 26421
* 1 9105
= 22986 26423
spec 66 9028 3859
spec 26424 4322 26425
refl 26322
law 26427
subst 26422 23950 26330 26426 26428
subst 26336 26389 26338 26420 26429
subst 26336 26338 26333 26388 26430
subst 26335 26322 26333 26431 26428
* 4322 9105
+ 4322 26433
* 9028 26434
* 5290 9183
+ 5290 26436
* 9105 26437
= 26438 1
* 9028 26433
+ 23950 26440
* 9105 26436
+ 24005 26442
= 26443 1
+ 26330 26440
+ 26339 26442
= 26446 26352
= 26442 1
* 23950 9105
* 24005 9183
* 1 9183
= 26450 26451
refl 26449
law 26453
subst 26452 23950 26330 26426 26454
= 1 26450
* 5290 1
* 9105 26457
= 26317 26458
* 26093 1
* 9183 59
= 26460 26461
all 26462
spec 86 9028 3859
spec 26463 4322 26464
spec 26459 9105 26465
subst 26456 26449 26440 26466 26454
subst 26448 26449 26344 26455 26467
subst 26448 26344 26332 26364 26468
refl 26445
law 26470
subst 26447 26440 26332 26469 26471
+ 1 26442
= 26443 26473
refl 26441
law 26475
subst 26474 23950 26330 26426 26476
subst 26444 26445 26333 26472 26477
* 9105 12672
+ 24005 22986
= 26479 26480
* 9183 8
* 9183 1
+ 26093 26483
= 26482 26484
all 26485
spec 74 9028 3859
spec 26486 4322 26487
spec 26481 26433 26488
subst 26439 26441 26333 26478 26489
= 26328 22986
= 26327 1
* 26337 4322
* 26340 5290
= 26494 1
* 9105 4322
+ 15371 26496
* 51 5290
* 9183 5290
+ 26498 26499
= 26500 1
+ 4322 26496
+ 5290 26499
= 26503 12672
= 26483 26451
spec 66 9105 3859
spec 26505 4322 26506
refl 26502
law 26508
subst 26504 26496 26433 26507 26509
+ 1 26499
= 26500 26511
spec 56 4322 3859
refl 26497
law 26514
subst 26512 15371 4322 26513 26515
subst 26501 26502 26434 26510 26516
* 26340 1
+ 55 26483
= 26518 26519
spec 17868 9105 17869
spec 26520 4322 26521
subst 26495 26497 26434 26517 26522
* 1 5290
= 26327 26524
refl 25997
law 26526
subst 26525 14781 26337 26417 26527
subst 26492 26493 26434 26523 26528
refl 26326
law 26530
subst 26491 25997 26434 26529 26531
subst 26329 26435 26333 26490 26532
subst 26329 26333 26322 26432 26533
= 26015 22986
= 1 26327
subst 26536 25997 8952 3859 26527
refl 26004
law 26538
subst 26535 8952 25997 26537 26539
subst 26325 26326 26322 26534 26540
subst 26324 26004 26322 26541 3859
* 2126 9105
+ 2126 26543
= 1 26323
* 26337 2126
* 26340 2074
= 26547 1
* 9105 2126
+ 9917 26549
* 9183 2074
+ 10163 26551
= 26552 1
+ 2126 26549
+ 2074 26551
= 26555 4271
spec 26505 2126 26506
refl 26554
law 26558
subst 26556 26549 26543 26557 26559
+ 1 26551
= 26552 26561
spec 56 2126 3859
refl 26550
law 26564
subst 26562 9917 2126 26563 26565
subst 26553 26554 26544 26560 26566
spec 26520 2126 26521
subst 26548 26550 26544 26567 26568
* 1 2074
= 26323 26570
refl 26321
law 26572
subst 26571 14781 26337 26417 26573
subst 26324 26546 26544 26569 26574
subst 26545 26321 26544 26575 26573
* 2126 26337
* 2074 26340
= 26578 1
* 2126 51
+ 26580 26543
* 2074 51
* 2074 9183
+ 26582 26583
+ 1 26583
= 26584 26585
spec 53 2126 3859
refl 26581
law 26588
subst 26586 26580 2126 26587 26589
* 2074 421
+ 26582 26316
= 26591 26592
* 2094 8
* 2094 1
+ 4138 26595
= 26594 26596
all 26597
spec 74 2126 3859
spec 26598 51 26599
spec 26593 9105 26600
subst 26579 26581 26544 26590 26601
= 26319 26316
* 2126 14781
refl 26604
law 26605
subst 26603 14781 26337 26417 26606
subst 26320 26577 26544 26602 26607
subst 26320 26544 26321 26576 26608
subst 26320 26321 26322 26542 26609
subst 26318 14781 214 3859 26610
mp 26303 26315 26611
mp 26300 3859 26612
intro 26613
gen 26614
mp 26283 26299 26615
intro 26616
dne 26617
subst 26280 1893 26044 26618 3859
mp 23920 26259 26619
mp 22875 23894 26620
intro 26621
mp 22865 3859 3859
intro 26623
intro 26624
mp 22867 3859 26625
intro 26626
dne 26627
mp 22865 26622 26628
intro 26629
mp 22863 3859 3859
intro 26631
intro 26632
mp 22867 3859 26633
intro 26634
dne 26635
mp 22863 26630 26636
intro 26637
* 14781 5
s 26639
= 24750 26640
imp 26641 89
all 26642
imp 26643 89
* 1 26640
+ 26645 24748
= 17 26646
imp 26647 89
all 26648
imp 26649 89
imp 26650 89
imp 26644 26651
imp 26652 89
imp 26653 89
imp 22585 26654
imp 26655 89
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
all 26660
imp 26661 89
imp 23945 26174
all 26663
= 26021 24008
imp 26665 89
all 26666
imp 26667 89
imp 24016 26182
all 26669
+ 3879 3150
* 26671 26671
+ 26672 3879
+ 4294 26673
* 26674 26674
+ 26675 4294
+ 4322 26676
* 26677 26677
+ 26678 4322
+ 5290 26679
* 26680 26680
+ 26681 5290
+ 5381 26682
* 26683 26683
+ 26684 5381
s 26685
+ 26686 1
* 14854 5
s 26688
= 26687 26689
imp 26690 89
all 26691
imp 26692 89
* 1 26689
+ 26694 26685
= 17 26695
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
imp 26693 26700
imp 26701 89
imp 26702 89
imp 24040 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
* 9262 9183
s 26712
* 26713 5
s 26714
= 7192 26715
imp 26716 89
all 26717
imp 26718 89
* 1 26715
+ 26720 7190
= 17 26721
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
imp 26719 26726
imp 26727 89
imp 26728 89
imp 24040 26729
imp 26730 89
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
all 26735
imp 26736 89
= 1995 22931
= 1039 23041
imp 26739 89
imp 26738 26740
imp 26741 89
imp 26737 26742
imp 26711 26743
imp 26670 26744
imp 26668 26745
imp 25983 26746
imp 24000 26747
imp 23996 26748
imp 23985 26749
= 421 9105
imp 26751 89
all 26752
imp 26753 89
+ 22587 1
= 26755 24146
imp 26756 89
all 26757
imp 26758 89
imp 24159 14793
imp 1337 26760
imp 24154 26761
all 26762
+ 4294 3879
* 26764 26764
+ 26765 4294
+ 4322 26766
* 26767 26767
+ 26768 4322
+ 5290 26769
* 26770 26770
+ 26771 5290
+ 5381 26772
* 26773 26773
+ 26774 5381
+ 3976 26775
* 26776 26776
+ 26777 3976
s 26778
+ 26779 1
* 15267 5
s 26781
= 26780 26782
imp 26783 89
all 26784
imp 26785 89
* 1 26782
+ 26787 26778
= 17 26788
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 26786 26793
imp 26794 89
imp 26795 89
imp 24178 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
* 15272 9262
s 26805
* 26806 5
s 26807
= 7252 26808
imp 26809 89
all 26810
imp 26811 89
* 1 26808
+ 26813 7250
= 17 26814
imp 26815 89
all 26816
imp 26817 89
imp 26818 89
imp 26812 26819
imp 26820 89
imp 26821 89
imp 24178 26822
imp 26823 89
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
* 9105 3879
= 2076 26831
* 9105 3150
= 1995 26833
imp 26834 89
imp 26832 26835
imp 26836 89
imp 26830 26837
imp 26804 26838
imp 26763 26839
imp 26759 26840
imp 26754 26841
imp 24140 26842
imp 24136 26843
imp 24125 26844
all 26845
= 421 9183
imp 26847 89
all 26848
imp 26849 89
+ 26713 1
= 26851 24287
imp 26852 89
all 26853
imp 26854 89
imp 24300 14862
imp 1337 26856
imp 24295 26857
all 26858
+ 4322 4294
* 26860 26860
+ 26861 4322
+ 5290 26862
* 26863 26863
+ 26864 5290
+ 5381 26865
* 26866 26866
+ 26867 5381
+ 3976 26868
* 26869 26869
+ 26870 3976
+ 5797 26871
* 26872 26872
+ 26873 5797
s 26874
+ 26875 1
* 15510 5
s 26877
= 26876 26878
imp 26879 89
all 26880
imp 26881 89
* 1 26878
+ 26883 26874
= 17 26884
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 26882 26889
imp 26890 89
imp 26891 89
imp 24319 26892
imp 26893 89
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
all 26898
imp 26899 89
* 15515 15272
s 26901
* 26902 5
s 26903
= 7310 26904
imp 26905 89
all 26906
imp 26907 89
* 1 26904
+ 26909 7308
= 17 26910
imp 26911 89
all 26912
imp 26913 89
imp 26914 89
imp 26908 26915
imp 26916 89
imp 26917 89
imp 24319 26918
imp 26919 89
imp 26920 89
all 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
* 9183 4294
= 1893 26927
* 9183 3879
= 17 26929
imp 26930 89
imp 26928 26931
imp 26932 89
imp 26926 26933
imp 26900 26934
imp 26859 26935
imp 26855 26936
imp 26850 26937
imp 24281 26938
imp 24277 26939
imp 24266 26940
all 26941
all 26942
= 421 9262
imp 26944 89
all 26945
imp 26946 89
+ 26806 1
= 26948 24414
imp 26949 89
all 26950
imp 26951 89
imp 24427 15276
imp 1337 26953
imp 24422 26954
all 26955
s 22634
+ 26957 1
* 15730 5
s 26959
= 26958 26960
imp 26961 89
all 26962
imp 26963 89
* 1 26960
+ 26965 22634
= 17 26966
imp 26967 89
all 26968
imp 26969 89
imp 26970 89
imp 26964 26971
imp 26972 89
imp 26973 89
imp 24446 26974
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
* 15735 15515
s 26983
* 26984 5
s 26985
= 7370 26986
imp 26987 89
all 26988
imp 26989 89
* 1 26986
+ 26991 7368
= 17 26992
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26990 26997
imp 26998 89
imp 26999 89
imp 24446 27000
imp 27001 89
imp 27002 89
all 27003
imp 27004 89
imp 27005 89
all 27006
imp 27007 89
* 9262 4322
= 133 27009
* 9262 4294
= 17 27011
imp 27012 89
imp 27010 27013
imp 27014 89
imp 27008 27015
imp 26982 27016
imp 26956 27017
imp 26952 27018
imp 26947 27019
imp 24408 27020
imp 24404 27021
imp 24393 27022
all 27023
all 27024
all 27025
= 421 15272
imp 27027 89
all 27028
imp 27029 89
+ 26902 1
= 27031 24557
imp 27032 89
all 27033
imp 27034 89
imp 24570 15519
imp 1337 27036
imp 24565 27037
all 27038
s 23445
+ 27040 1
* 15926 5
s 27042
= 27041 27043
imp 27044 89
all 27045
imp 27046 89
* 1 27043
+ 27048 23445
= 17 27049
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 27047 27054
imp 27055 89
imp 27056 89
imp 24589 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
* 15931 15735
s 27066
* 27067 5
s 27068
= 7424 27069
imp 27070 89
all 27071
imp 27072 89
* 1 27069
+ 27074 7422
= 17 27075
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
imp 27073 27080
imp 27081 89
imp 27082 89
imp 24589 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
all 27089
imp 27090 89
* 15272 5290
= 133 27092
* 15272 4322
= 17 27094
imp 27095 89
imp 27093 27096
imp 27097 89
imp 27091 27098
imp 27065 27099
imp 27039 27100
imp 27035 27101
imp 27030 27102
imp 24551 27103
imp 24547 27104
imp 24536 27105
all 27106
all 27107
all 27108
all 27109
= 421 15515
imp 27111 89
all 27112
imp 27113 89
+ 26984 1
= 27115 24701
imp 27116 89
all 27117
imp 27118 89
imp 24714 15739
imp 1337 27120
imp 24709 27121
all 27122
s 23455
+ 27124 1
* 16071 5
s 27126
= 27125 27127
imp 27128 89
all 27129
imp 27130 89
* 1 27127
+ 27132 23455
= 17 27133
imp 27134 89
all 27135
imp 27136 89
imp 27137 89
imp 27131 27138
imp 27139 89
imp 27140 89
imp 24733 27141
imp 27142 89
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
all 27147
imp 27148 89
* 16076 15931
s 27150
* 27151 5
s 27152
= 2768 27153
imp 27154 89
all 27155
imp 27156 89
* 1 27153
+ 27158 2766
= 17 27159
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 27157 27164
imp 27165 89
imp 27166 89
imp 24733 27167
imp 27168 89
imp 27169 89
all 27170
imp 27171 89
imp 27172 89
all 27173
imp 27174 89
* 15515 5381
= 133 27176
* 15515 5290
= 17 27178
imp 27179 89
imp 27177 27180
imp 27181 89
imp 27175 27182
imp 27149 27183
imp 27123 27184
imp 27119 27185
imp 27114 27186
imp 24695 27187
imp 24691 27188
imp 24680 27189
all 27190
all 27191
all 27192
all 27193
all 27194
= 421 15735
imp 27196 89
all 27197
imp 27198 89
+ 27067 1
= 27200 24846
imp 27201 89
all 27202
imp 27203 89
imp 24859 15935
imp 1337 27205
imp 24854 27206
all 27207
+ 5797 1039
* 27209 27209
+ 27210 5797
+ 5503 27211
* 27212 27212
+ 27213 5503
+ 5696 27214
* 27215 27215
+ 27216 5696
+ 5933 27217
* 27218 27218
+ 27219 5933
+ 6170 27220
* 27221 27221
+ 27222 6170
s 27223
+ 27224 1
* 24008 5
s 27226
= 27225 27227
imp 27228 89
all 27229
imp 27230 89
* 1 27227
+ 27232 27223
= 17 27233
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
imp 27231 27238
imp 27239 89
imp 27240 89
imp 24878 27241
imp 27242 89
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
* 24017 16076
s 27250
* 27251 5
s 27252
= 2768 27253
imp 27254 89
all 27255
imp 27256 89
* 1 27253
+ 27258 2766
= 17 27259
imp 27260 89
all 27261
imp 27262 89
imp 27263 89
imp 27257 27264
imp 27265 89
imp 27266 89
imp 24878 27267
imp 27268 89
imp 27269 89
all 27270
imp 27271 89
imp 27272 89
all 27273
imp 27274 89
* 15735 3976
= 133 27276
* 15735 5381
= 17 27278
imp 27279 89
imp 27277 27280
imp 27281 89
imp 27275 27282
imp 27249 27283
imp 27208 27284
imp 27204 27285
imp 27199 27286
imp 24840 27287
imp 24836 27288
imp 24825 27289
all 27290
all 27291
all 27292
all 27293
all 27294
all 27295
= 421 15931
imp 27297 89
all 27298
imp 27299 89
+ 27151 1
= 27301 24992
imp 27302 89
all 27303
imp 27304 89
imp 25005 16080
imp 1337 27306
imp 25000 27307
all 27308
+ 5696 2716
* 27310 27310
+ 27311 5696
+ 5933 27312
* 27313 27313
+ 27314 5933
+ 6170 27315
* 27316 27316
+ 27317 6170
+ 6376 27318
* 27319 27319
+ 27320 6376
s 27321
+ 27322 1
* 24146 5
s 27324
= 27323 27325
imp 27326 89
all 27327
imp 27328 89
* 1 27325
+ 27330 27321
= 17 27331
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
imp 27329 27336
imp 27337 89
imp 27338 89
imp 25024 27339
imp 27340 89
imp 27341 89
all 27342
imp 27343 89
imp 27344 89
all 27345
imp 27346 89
* 24155 24017
s 27348
* 27349 5
s 27350
= 2768 27351
imp 27352 89
all 27353
imp 27354 89
* 1 27351
+ 27356 2766
= 17 27357
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 27355 27362
imp 27363 89
imp 27364 89
imp 25024 27365
imp 27366 89
imp 27367 89
all 27368
imp 27369 89
imp 27370 89
all 27371
imp 27372 89
* 15931 5797
= 133 27374
* 15931 3976
= 17 27376
imp 27377 89
imp 27375 27378
imp 27379 89
imp 27373 27380
imp 27347 27381
imp 27309 27382
imp 27305 27383
imp 27300 27384
imp 24986 27385
imp 24982 27386
imp 24971 27387
all 27388
all 27389
all 27390
all 27391
all 27392
all 27393
all 27394
= 421 16076
imp 27396 89
all 27397
imp 27398 89
+ 27251 1
= 27400 25136
imp 27401 89
all 27402
imp 27403 89
imp 25149 24021
imp 1337 27405
imp 25144 27406
all 27407
+ 6170 2719
* 27409 27409
+ 27410 6170
+ 6376 27411
* 27412 27412
+ 27413 6376
+ 6542 27414
* 27415 27415
+ 27416 6542
s 27417
+ 27418 1
* 24287 5
s 27420
= 27419 27421
imp 27422 89
all 27423
imp 27424 89
* 1 27421
+ 27426 27417
= 17 27427
imp 27428 89
all 27429
imp 27430 89
imp 27431 89
imp 27425 27432
imp 27433 89
imp 27434 89
imp 25168 27435
imp 27436 89
imp 27437 89
all 27438
imp 27439 89
imp 27440 89
all 27441
imp 27442 89
* 24296 24155
s 27444
* 27445 5
s 27446
= 2768 27447
imp 27448 89
all 27449
imp 27450 89
* 1 27447
+ 27452 2766
= 17 27453
imp 27454 89
all 27455
imp 27456 89
imp 27457 89
imp 27451 27458
imp 27459 89
imp 27460 89
imp 25168 27461
imp 27462 89
imp 27463 89
all 27464
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
* 16076 5503
= 133 27470
imp 27471 25234
imp 27472 89
imp 27469 27473
imp 27443 27474
imp 27408 27475
imp 27404 27476
imp 27399 27477
imp 25130 27478
imp 25126 27479
imp 25115 27480
all 27481
all 27482
all 27483
all 27484
all 27485
all 27486
all 27487
all 27488
= 421 24017
imp 27490 89
all 27491
imp 27492 89
+ 27349 1
= 27494 25278
imp 27495 89
all 27496
imp 27497 89
imp 25291 24159
imp 1337 27499
imp 25286 27500
all 27501
+ 6542 2722
* 27503 27503
+ 27504 6542
+ 6686 27505
* 27506 27506
+ 27507 6686
s 27508
+ 27509 1
* 24414 5
s 27511
= 27510 27512
imp 27513 89
all 27514
imp 27515 89
* 1 27512
+ 27517 27508
= 17 27518
imp 27519 89
all 27520
imp 27521 89
imp 27522 89
imp 27516 27523
imp 27524 89
imp 27525 89
imp 25310 27526
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
all 27532
imp 27533 89
* 24423 24296
s 27535
* 27536 5
s 27537
= 2768 27538
imp 27539 89
all 27540
imp 27541 89
* 1 27538
+ 27543 2766
= 17 27544
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
imp 27542 27549
imp 27550 89
imp 27551 89
imp 25310 27552
imp 27553 89
imp 27554 89
all 27555
imp 27556 89
imp 27557 89
all 27558
imp 27559 89
imp 27560 25375
imp 27534 27561
imp 27502 27562
imp 27498 27563
imp 27493 27564
imp 25272 27565
imp 25268 27566
imp 25257 27567
all 27568
all 27569
all 27570
all 27571
all 27572
all 27573
all 27574
all 27575
all 27576
= 421 24155
imp 27578 89
all 27579
imp 27580 89
+ 27445 1
= 27582 25418
imp 27583 89
all 27584
imp 27585 89
imp 25431 24300
imp 1337 27587
imp 25426 27588
all 27589
+ 8877 2725
* 27591 27591
+ 27592 8877
s 27593
+ 27594 1
* 24557 5
s 27596
= 27595 27597
imp 27598 89
all 27599
imp 27600 89
* 1 27597
+ 27602 27593
= 17 27603
imp 27604 89
all 27605
imp 27606 89
imp 27607 89
imp 27601 27608
imp 27609 89
imp 27610 89
imp 25450 27611
imp 27612 89
imp 27613 89
all 27614
imp 27615 89
imp 27616 89
all 27617
imp 27618 89
* 24566 24423
s 27620
* 27621 5
s 27622
= 2768 27623
imp 27624 89
all 27625
imp 27626 89
* 1 27623
+ 27628 2766
= 17 27629
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 27627 27634
imp 27635 89
imp 27636 89
imp 25450 27637
imp 27638 89
imp 27639 89
all 27640
imp 27641 89
imp 27642 89
all 27643
imp 27644 89
imp 27645 25512
imp 27619 27646
imp 27590 27647
imp 27586 27648
imp 27581 27649
imp 25412 27650
imp 25408 27651
imp 25397 27652
all 27653
all 27654
all 27655
all 27656
all 27657
all 27658
all 27659
all 27660
all 27661
all 27662
= 421 24296
imp 27664 89
all 27665
imp 27666 89
+ 27536 1
= 27668 25556
imp 27669 89
all 27670
imp 27671 89
imp 25569 24427
imp 1337 27673
imp 25564 27674
all 27675
* 24701 5
s 27677
= 2730 27678
imp 27679 89
all 27680
imp 27681 89
* 1 27678
+ 27683 2728
= 17 27684
imp 27685 89
all 27686
imp 27687 89
imp 27688 89
imp 27682 27689
imp 27690 89
imp 27691 89
imp 25588 27692
imp 27693 89
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
all 27698
imp 27699 89
* 24710 24566
s 27701
* 27702 5
s 27703
= 2768 27704
imp 27705 89
all 27706
imp 27707 89
* 1 27704
+ 27709 2766
= 17 27710
imp 27711 89
all 27712
imp 27713 89
imp 27714 89
imp 27708 27715
imp 27716 89
imp 27717 89
imp 25588 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
imp 27726 25645
imp 27700 27727
imp 27676 27728
imp 27672 27729
imp 27667 27730
imp 25550 27731
imp 25546 27732
imp 25535 27733
all 27734
all 27735
all 27736
all 27737
all 27738
all 27739
all 27740
all 27741
all 27742
all 27743
all 27744
spec 25781 8877 25861
spec 27745 3879 27746
spec 27663 3150 27747
spec 27577 2704 27748
spec 27489 2071 27749
spec 27395 2447 27750
spec 27296 1899 27751
spec 27195 2076 27752
spec 27110 1995 27753
spec 27026 1039 27754
spec 26943 536 27755
spec 26846 479 27756
spec 26750 473 27757
mp 23980 27758 25931
mp 23976 27759 3859
mp 23965 27760 25972
mp 25979 27761 3859
mp 26010 27762 3859
= 26075 14781
imp 27764 89
all 27765
imp 27766 89
= 26086 14854
imp 27768 89
all 27769
imp 27770 89
imp 26180 26201
all 27772
imp 27773 26203
imp 27771 27774
= 26101 17
imp 27776 89
all 27777
imp 27778 89
imp 752 26231
all 27780
imp 27781 26233
imp 27779 27782
all 27783
imp 752 26243
all 27785
imp 27786 26245
imp 138 27787
all 27788
all 27789
spec 3542 15735 3859
spec 27790 9028 27791
spec 27784 14679 27792
spec 27775 8877 27793
spec 123 9028 3859
mp 27767 27794 27795
mp 26176 27796 3859
mp 26664 27763 27797
mp 26662 27798 3859
mp 22611 27799 3859
mp 22868 26638 27800
intro 27801
mp 22635 3859 3859
intro 27803
intro 27804
mp 22637 3859 27805
intro 27806
dne 27807
mp 22635 27802 27808
intro 27809
mp 22619 3859 3859
intro 27811
intro 27812
mp 22637 3859 27813
intro 27814
dne 27815
mp 22619 27810 27816
intro 27817
mp 22638 3859 3859
intro 27819
intro 27820
mp 22640 3859 27821
intro 27822
dne 27823
mp 22638 27818 27824
intro 27825
mp 22611 3859 3859
intro 27827
intro 27828
mp 22640 3859 27829
intro 27830
dne 27831
mp 22611 27826 27832
intro 27833
mp 22641 3859 3859
intro 27835
intro 27836
mp 22643 3859 27837
intro 27838
dne 27839
mp 22641 27834 27840
intro 27841
mp 22570 3859 3859
intro 27843
intro 27844
mp 22643 3859 27845
intro 27846
dne 27847
mp 22570 27842 27848
intro 27849
mp 22644 27850 3859
mp 22861 3859 27851
intro 27852
gen 27853
mp 22646 3859 27854
intro 27855
dne 27856
mp 22854 3859 27857
intro 27858
gen 27859
mp 22649 3859 27860
intro 27861
dne 27862
mp 22847 3859 27863
intro 27864
gen 27865
mp 22652 3859 27866
intro 27867
dne 27868
mp 22840 3859 27869
intro 27870
gen 27871
mp 22655 3859 27872
intro 27873
dne 27874
mp 22833 3859 27875
intro 27876
gen 27877
mp 22658 3859 27878
intro 27879
dne 27880
mp 22826 3859 27881
intro 27882
gen 27883
mp 22661 3859 27884
intro 27885
dne 27886
mp 22819 3859 27887
intro 27888
gen 27889
mp 22664 3859 27890
intro 27891
dne 27892
mp 22812 3859 27893
intro 27894
gen 27895
mp 22667 3859 27896
intro 27897
dne 27898
mp 22805 3859 27899
intro 27900
gen 27901
mp 22670 3859 27902
intro 27903
dne 27904
mp 22798 3859 27905
intro 27906
gen 27907
mp 22673 3859 27908
intro 27909
dne 27910
mp 22791 3859 27911
intro 27912
gen 27913
mp 22676 3859 27914
intro 27915
dne 27916
mp 22784 3859 27917
intro 27918
gen 27919
mp 22679 3859 27920
intro 27921
dne 27922
mp 22777 3859 27923
intro 27924
gen 27925
mp 22682 22770 27926
intro 27927
dne 27928
intro 27929
mp 20759 3859 3859
intro 27931
intro 27932
mp 20761 3859 27933
intro 27934
dne 27935
mp 20759 27930 27936
intro 27937
mp 20743 3859 3859
intro 27939
intro 27940
mp 20761 3859 27941
intro 27942
dne 27943
mp 20743 27938 27944
intro 27945
mp 20762 3859 3859
intro 27947
intro 27948
mp 20764 3859 27949
intro 27950
dne 27951
mp 20762 27946 27952
intro 27953
mp 20735 3859 3859
intro 27955
intro 27956
mp 20764 3859 27957
intro 27958
dne 27959
mp 20735 27954 27960
intro 27961
mp 20765 3859 3859
intro 27963
intro 27964
mp 20767 3859 27965
intro 27966
dne 27967
mp 20765 27962 27968
intro 27969
mp 20711 3859 3859
intro 27971
intro 27972
mp 20767 3859 27973
intro 27974
dne 27975
mp 20711 27970 27976
intro 27977
mp 20768 27978 3859
mp 22567 3859 27979
intro 27980
gen 27981
mp 20770 3859 27982
intro 27983
dne 27984
mp 22560 3859 27985
intro 27986
gen 27987
mp 20773 3859 27988
intro 27989
dne 27990
mp 22553 3859 27991
intro 27992
gen 27993
mp 20776 3859 27994
intro 27995
dne 27996
mp 22546 3859 27997
intro 27998
gen 27999
mp 20779 3859 28000
intro 28001
dne 28002
mp 22539 3859 28003
intro 28004
gen 28005
mp 20782 3859 28006
intro 28007
dne 28008
mp 22533 3859 28009
intro 28010
gen 28011
mp 20785 3859 28012
intro 28013
dne 28014
mp 22528 3859 28015
intro 28016
gen 28017
mp 20788 3859 28018
intro 28019
dne 28020
mp 22523 3859 28021
intro 28022
gen 28023
mp 20791 3859 28024
intro 28025
dne 28026
mp 22518 3859 28027
intro 28028
gen 28029
mp 20794 3859 28030
intro 28031
dne 28032
mp 19921 3859 28033
intro 28034
gen 28035
mp 20797 3859 28036
intro 28037
dne 28038
mp 19914 3859 28039
intro 28040
gen 28041
mp 20800 3859 28042
intro 28043
dne 28044
mp 19198 3859 28045
intro 28046
gen 28047
mp 20803 3859 28048
intro 28049
dne 28050
mp 19191 3859 28051
intro 28052
gen 28053
mp 20806 22513 28054
intro 28055
dne 28056
intro 28057
mp 22356 3859 3859
intro 28059
intro 28060
mp 22359 22494 28061
intro 28062
dne 28063
mp 20709 28064 3859
mp 20860 28058 28065
intro 28066
mp 20703 3859 3859
intro 28068
intro 28069
mp 20705 3859 28070
intro 28071
dne 28072
mp 20703 28067 28073
intro 28074
mp 20699 3859 3859
intro 28076
intro 28077
mp 20705 3859 28078
intro 28079
dne 28080
mp 20699 28075 28081
intro 28082
mp 20706 3859 3859
intro 28084
intro 28085
mp 20708 3859 28086
intro 28087
dne 28088
mp 20706 28083 28089
intro 28090
mp 20694 3859 3859
intro 28092
intro 28093
mp 20708 3859 28094
intro 28095
dne 28096
mp 20694 28091 28097
intro 28098
mp 20709 28099 3859
mp 3712 3859 28100
intro 28101
mp 20809 22506 28102
intro 28103
dne 28104
intro 28105
s 2549
* 28107 2071
s 28108
= 2340 28109
imp 28110 89
all 28111
imp 28112 89
* 1 28109
+ 28114 264
= 2704 28115
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
imp 28113 28120
imp 28121 89
= 503 20976
imp 28123 89
all 28124
imp 28125 89
+ 20981 133
= 17 28127
imp 28128 89
all 28129
imp 28130 89
imp 28131 89
imp 28126 28132
imp 28133 89
imp 28134 89
imp 28122 28135
imp 28136 89
imp 28137 89
all 28138
imp 28139 89
imp 28140 89
all 28141
imp 28142 89
= 22377 19028
imp 28144 89
all 28145
imp 28146 89
imp 28147 89
imp 22381 28148
imp 28149 89
imp 28150 89
imp 22376 28151
imp 28152 89
* 5382 1893
= 28154 21890
* 5797 3976
s 28156
* 28157 5
s 28158
= 2730 28159
imp 28160 89
all 28161
imp 28162 89
* 1 28159
+ 28164 2728
= 17 28165
imp 28166 89
all 28167
imp 28168 89
imp 28169 89
imp 28163 28170
imp 28171 89
imp 28172 89
imp 14021 28173
imp 28174 89
imp 28175 89
all 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
imp 14021 2784
imp 28182 89
imp 28183 89
all 28184
imp 28185 89
imp 28186 89
all 28187
imp 28188 89
imp 28189 2165
imp 28190 89
imp 28191 89
imp 28181 28192
imp 28193 89
imp 28194 89
imp 28155 28195
imp 28196 89
imp 28197 89
all 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
all 28204
imp 28205 89
imp 28206 89
all 28207
imp 28208 89
imp 28209 89
all 28210
imp 28211 89
imp 28212 89
all 28213
imp 28214 89
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
all 28219
imp 28220 89
imp 28221 89
all 28222
imp 28223 89
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
all 28228
imp 28229 89
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
imp 28153 28236
imp 28153 89
imp 2713 28135
imp 28239 89
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
imp 28246 2259
imp 28247 89
imp 28238 28248
imp 28249 89
imp 28237 28250
imp 28251 89
imp 28143 28252
imp 20962 28253
imp 22178 28254
imp 18477 28255
= 4901 2704
imp 28257 89
all 28258
imp 28259 89
s 4726
* 28261 2704
s 28262
= 2340 28263
imp 28264 89
all 28265
imp 28266 89
* 1 28263
+ 28268 264
= 3150 28269
imp 28270 89
all 28271
imp 28272 89
imp 28273 89
imp 28267 28274
imp 28275 89
imp 28276 679
imp 28277 89
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
= 14220 2074
imp 14161 2746
imp 28286 89
imp 28287 89
all 28288
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 14161 2784
imp 28294 89
imp 28295 89
all 28296
imp 28297 89
imp 28298 89
all 28299
imp 28300 89
imp 28301 2165
imp 28302 89
imp 28303 89
imp 28293 28304
imp 28305 89
imp 28306 89
imp 28285 28307
imp 28308 89
imp 28309 89
all 28310
imp 28311 89
imp 28312 89
all 28313
imp 28314 89
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
all 28319
imp 28320 89
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
all 28325
imp 28326 89
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
imp 28333 89
all 28334
imp 28335 89
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
all 28340
imp 28341 89
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
all 28346
imp 28347 89
imp 22446 28348
imp 22446 89
imp 4925 679
imp 28351 89
imp 28352 89
all 28353
imp 28354 89
imp 28355 89
all 28356
imp 28357 89
imp 28358 2259
imp 28359 89
imp 28350 28360
imp 28361 89
imp 28349 28362
imp 28363 89
imp 28284 28364
imp 9830 28365
imp 28260 28366
imp 19340 28367
all 28368
* 1279 3150
s 28370
= 2340 28371
imp 28372 89
all 28373
imp 28374 89
* 1 28371
+ 28376 264
= 3879 28377
imp 28378 89
all 28379
imp 28380 89
imp 28381 89
imp 28375 28382
imp 28383 89
imp 28384 679
imp 28385 89
imp 28386 89
all 28387
imp 28388 89
imp 28389 89
all 28390
imp 28391 89
* 2549 6542
s 28393
= 2340 28394
imp 28395 89
all 28396
imp 28397 89
* 1 28394
+ 28399 264
= 6686 28400
imp 28401 89
all 28402
imp 28403 89
imp 28404 89
imp 28398 28405
imp 28406 89
imp 28407 2746
imp 28408 89
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
all 28413
imp 28414 89
imp 28407 2784
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28423 2165
imp 28424 89
imp 28425 89
imp 28415 28426
imp 28427 89
imp 28428 89
imp 2697 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
imp 28434 89
all 28435
imp 28436 89
imp 28437 89
all 28438
imp 28439 89
imp 28440 89
all 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
all 28447
imp 28448 89
imp 28449 89
all 28450
imp 28451 89
imp 28452 89
all 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
imp 28458 89
all 28459
imp 28460 89
imp 28461 89
all 28462
imp 28463 89
imp 28464 89
all 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 22476 28470
imp 22476 89
* 306 3150
s 28473
= 2340 28474
imp 28475 89
all 28476
imp 28477 89
* 1 28474
+ 28479 264
= 3879 28480
imp 28481 89
all 28482
imp 28483 89
imp 28484 89
imp 28478 28485
imp 28486 89
imp 28487 679
imp 28488 89
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 28495 2259
imp 28496 89
imp 28472 28497
imp 28498 89
imp 28471 28499
imp 28500 89
imp 28392 28501
imp 5502 28502
imp 5766 28503
imp 19487 28504
all 28505
all 28506
= 304 19548
imp 28508 89
all 28509
imp 28510 89
+ 19553 148
= 3150 28512
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
imp 28511 28517
imp 28518 89
imp 1892 6645
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
all 28525
imp 28526 89
imp 28527 89
imp 28519 28528
imp 28529 89
imp 28530 89
imp 19546 28531
imp 28532 89
imp 28533 89
imp 19510 28534
imp 28535 89
imp 28536 89
imp 19498 28537
imp 28538 89
* 1279 3879
s 28540
= 2340 28541
imp 28542 89
all 28543
imp 28544 89
* 1 28541
+ 28546 264
= 4294 28547
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
imp 28545 28552
imp 28553 89
imp 28554 679
imp 28555 89
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
= 331 4294
imp 28563 89
all 28564
imp 28565 89
imp 28566 2690
imp 28567 89
imp 28568 89
imp 2681 28569
imp 28570 89
* 2549 6686
s 28572
= 2340 28573
imp 28574 89
all 28575
imp 28576 89
* 1 28573
+ 28578 264
= 8877 28579
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 28577 28584
imp 28585 89
imp 28586 2746
imp 28587 89
imp 28588 89
all 28589
imp 28590 89
imp 28591 89
all 28592
imp 28593 89
imp 28586 2784
imp 28595 89
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
imp 28602 2165
imp 28603 89
imp 28604 89
imp 28594 28605
imp 28606 89
imp 28607 89
imp 2697 28608
imp 28609 89
imp 28610 89
all 28611
imp 28612 89
imp 28613 89
all 28614
imp 28615 89
imp 28616 89
all 28617
imp 28618 89
imp 28619 89
all 28620
imp 28621 89
imp 28622 89
all 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28628 89
all 28629
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 28634 89
all 28635
imp 28636 89
imp 28637 89
all 28638
imp 28639 89
imp 28640 89
all 28641
imp 28642 89
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
imp 28571 28649
imp 28571 89
* 306 3879
s 28652
= 2340 28653
imp 28654 89
all 28655
imp 28656 89
* 1 28653
+ 28658 264
= 4294 28659
imp 28660 89
all 28661
imp 28662 89
imp 28663 89
imp 28657 28664
imp 28665 89
imp 28666 679
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
imp 28671 89
all 28672
imp 28673 89
imp 28674 2259
imp 28675 89
imp 28651 28676
imp 28677 89
imp 28650 28678
imp 28679 89
imp 28562 28680
imp 5695 28681
imp 6003 28682
imp 28539 28683
all 28684
all 28685
all 28686
imp 2442 18844
imp 28688 89
imp 28689 89
all 28690
imp 28691 89
imp 28692 89
all 28693
imp 28694 89
= 2499 18717
imp 28696 89
all 28697
imp 28698 89
+ 18722 305
= 3879 28700
imp 28701 89
all 28702
imp 28703 89
imp 28704 89
imp 28699 28705
imp 28706 89
= 304 19647
imp 28708 89
all 28709
imp 28710 89
+ 19652 148
= 3879 28712
imp 28713 89
all 28714
imp 28715 89
imp 28716 89
imp 28711 28717
imp 28718 89
imp 1892 18918
imp 28720 89
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
imp 28727 89
imp 28719 28728
imp 28729 89
imp 28730 89
imp 19645 28731
imp 28732 89
imp 28733 89
imp 28707 28734
imp 28735 89
imp 28736 89
imp 28695 28737
imp 28738 89
* 1279 4294
s 28740
= 2340 28741
imp 28742 89
all 28743
imp 28744 89
* 1 28741
+ 28746 264
= 4322 28747
imp 28748 89
all 28749
imp 28750 89
imp 28751 89
imp 28745 28752
imp 28753 89
imp 28754 679
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
imp 28759 89
all 28760
imp 28761 89
= 331 4322
imp 28763 89
all 28764
imp 28765 89
imp 28766 2690
imp 28767 89
imp 28768 89
imp 2681 28769
imp 28770 89
* 2549 8877
s 28772
= 2340 28773
imp 28774 89
all 28775
imp 28776 89
* 1 28773
+ 28778 264
= 8952 28779
imp 28780 89
all 28781
imp 28782 89
imp 28783 89
imp 28777 28784
imp 28785 89
imp 28786 2746
imp 28787 89
imp 28788 89
all 28789
imp 28790 89
imp 28791 89
all 28792
imp 28793 89
imp 28786 2784
imp 28795 89
imp 28796 89
all 28797
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
imp 28802 2165
imp 28803 89
imp 28804 89
imp 28794 28805
imp 28806 89
imp 28807 89
imp 2697 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
imp 28819 89
all 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
imp 28831 89
all 28832
imp 28833 89
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
all 28841
imp 28842 89
imp 28843 89
all 28844
imp 28845 89
imp 28846 89
all 28847
imp 28848 89
imp 28771 28849
imp 28771 89
* 306 4294
s 28852
= 2340 28853
imp 28854 89
all 28855
imp 28856 89
* 1 28853
+ 28858 264
= 4322 28859
imp 28860 89
all 28861
imp 28862 89
imp 28863 89
imp 28857 28864
imp 28865 89
imp 28866 679
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 28871 89
all 28872
imp 28873 89
imp 28874 2259
imp 28875 89
imp 28851 28876
imp 28877 89
imp 28850 28878
imp 28879 89
imp 28762 28880
imp 5932 28881
imp 6232 28882
imp 28739 28883
all 28884
all 28885
all 28886
all 28887
imp 2442 14947
imp 28889 89
imp 28890 89
all 28891
imp 28892 89
imp 28893 89
all 28894
imp 28895 89
= 4294 2507
imp 28897 89
all 28898
imp 28899 89
imp 28900 89
imp 2505 28901
imp 28902 89
= 5381 2526
imp 28904 89
all 28905
imp 28906 89
imp 28907 89
imp 2524 28908
imp 28909 89
= 5381 2541
imp 28911 89
all 28912
imp 28913 89
imp 28914 89
imp 2539 28915
imp 28916 89
imp 28917 15045
imp 28910 28918
imp 14974 28919
all 28920
all 28921
all 28922
* 5196 473
s 28924
= 304 28925
imp 28926 89
all 28927
imp 28928 89
* 1 28925
+ 28930 148
= 4294 28931
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
imp 28929 28936
imp 28937 89
imp 1892 15071
imp 28939 89
imp 28940 89
all 28941
imp 28942 89
imp 28943 89
all 28944
imp 28945 89
imp 28946 89
imp 28938 28947
imp 28948 89
imp 28949 89
imp 28923 28950
imp 28951 89
imp 28952 89
imp 28903 28953
imp 28954 89
imp 28955 89
imp 28896 28956
imp 28957 89
= 5290 2651
imp 28959 89
all 28960
imp 28961 89
imp 28962 89
imp 2649 28963
imp 28964 89
imp 28965 679
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
imp 28970 89
all 28971
imp 28972 89
= 331 5290
imp 28974 89
all 28975
imp 28976 89
imp 28977 2690
imp 28978 89
imp 28979 89
imp 2681 28980
imp 28981 89
= 9028 2706
imp 28983 89
all 28984
imp 28985 89
imp 28986 89
imp 2703 28987
imp 28988 89
imp 28989 2746
imp 28990 89
imp 28991 89
all 28992
imp 28993 89
imp 28994 89
all 28995
imp 28996 89
imp 28989 2784
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
imp 29002 89
all 29003
imp 29004 89
imp 29005 2165
imp 29006 89
imp 29007 89
imp 28997 29008
imp 29009 89
imp 29010 89
imp 2697 29011
imp 29012 89
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
all 29017
imp 29018 89
imp 29019 89
all 29020
imp 29021 89
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
all 29026
imp 29027 89
imp 29028 89
all 29029
imp 29030 89
imp 29031 89
all 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 29040 89
all 29041
imp 29042 89
imp 29043 89
all 29044
imp 29045 89
imp 29046 89
all 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
imp 28982 29052
imp 28982 89
= 5290 2849
imp 29055 89
all 29056
imp 29057 89
imp 29058 89
imp 2847 29059
imp 29060 89
imp 29061 679
imp 29062 89
imp 29063 89
all 29064
imp 29065 89
imp 29066 89
all 29067
imp 29068 89
imp 29069 2259
imp 29070 89
imp 29054 29071
imp 29072 89
imp 29053 29073
imp 29074 89
imp 28973 29075
imp 6169 29076
imp 6431 29077
imp 28958 29078
all 29079
all 29080
all 29081
all 29082
all 29083
imp 2442 15119
imp 29085 89
imp 29086 89
all 29087
imp 29088 89
imp 29089 89
all 29090
imp 29091 89
imp 2548 15217
imp 2533 29093
imp 15146 29094
all 29095
all 29096
all 29097
* 5291 473
s 29099
= 304 29100
imp 29101 89
all 29102
imp 29103 89
* 1 29100
+ 29105 148
= 479 29106
imp 29107 89
all 29108
imp 29109 89
imp 29110 89
imp 29104 29111
imp 29112 89
imp 1892 15242
imp 29114 89
imp 29115 89
all 29116
imp 29117 89
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
imp 29113 29122
imp 29123 89
imp 29124 89
imp 29098 29125
imp 29126 89
imp 29127 89
imp 2514 29128
imp 29129 89
imp 29130 89
imp 29092 29131
imp 29132 89
= 331 5381
imp 29134 89
all 29135
imp 29136 89
imp 29137 2690
imp 29138 89
imp 29139 89
imp 2681 29140
imp 29141 89
imp 29142 2839
imp 29142 89
imp 29144 2866
imp 29145 89
imp 29143 29146
imp 29147 89
imp 2666 29148
imp 6375 29149
imp 18763 29150
imp 29133 29151
all 29152
all 29153
all 29154
all 29155
all 29156
all 29157
imp 2442 15362
imp 29159 89
imp 29160 89
all 29161
imp 29162 89
imp 29163 89
all 29164
imp 29165 89
imp 2548 15460
imp 2533 29167
imp 2518 29168
all 29169
all 29170
all 29171
imp 1892 15485
imp 29173 89
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
imp 29180 89
imp 2611 29181
imp 29182 89
imp 29183 89
imp 29172 29184
imp 29185 89
imp 29186 89
imp 2514 29187
imp 29188 89
imp 29189 89
imp 29166 29190
imp 29191 89
= 331 3976
imp 29193 89
all 29194
imp 29195 89
imp 29196 2690
imp 29197 89
imp 29198 89
imp 2681 29199
imp 29200 89
imp 29201 2839
imp 29201 89
imp 29203 2866
imp 29204 89
imp 29202 29205
imp 29206 89
imp 2666 29207
imp 5607 29208
imp 2639 29209
imp 29192 29210
all 29211
all 29212
all 29213
all 29214
all 29215
all 29216
all 29217
imp 2446 15602
all 29219
all 29220
imp 29221 89
imp 2442 29222
imp 29223 89
imp 29224 89
all 29225
imp 29226 89
imp 29227 89
all 29228
imp 29229 89
imp 29230 2633
imp 29231 89
imp 29232 2873
all 29233
all 29234
all 29235
all 29236
all 29237
all 29238
all 29239
all 29240
spec 2883 2071 3859
spec 29241 2447 29242
spec 29218 1899 29243
spec 29158 2096 29244
spec 29084 2033 29245
spec 28888 3627 29246
spec 28687 2094 29247
spec 28507 2074 29248
spec 28369 19041 29249
spec 28256 2239 29250
mp 18336 29251 3859
mp 22174 29252 22212
mp 3626 29253 3859
mp 18171 29254 3859
mp 20943 28106 29255
intro 29256
= 4252 2072
imp 29258 89
all 29259
imp 29260 89
= 4282 4813
imp 29262 89
all 29263
imp 29264 89
imp 28122 18364
imp 29266 89
imp 29267 89
all 29268
imp 29269 89
imp 29270 89
all 29271
imp 29272 89
= 28154 4322
= 2730 24059
imp 29275 89
all 29276
imp 29277 89
+ 24064 2728
= 17 29279
imp 29280 89
all 29281
imp 29282 89
imp 29283 89
imp 29278 29284
imp 29285 89
imp 29286 89
imp 14021 29287
imp 29288 89
imp 29289 89
all 29290
imp 29291 89
imp 29292 89
all 29293
imp 29294 89
imp 29295 28192
imp 29296 89
imp 29297 89
imp 29274 29298
imp 29299 89
imp 29300 89
all 29301
imp 29302 89
imp 29303 89
all 29304
imp 29305 89
imp 29306 89
all 29307
imp 29308 89
imp 29309 89
all 29310
imp 29311 89
imp 29312 89
all 29313
imp 29314 89
imp 29315 89
all 29316
imp 29317 89
imp 29318 89
all 29319
imp 29320 89
imp 29321 89
all 29322
imp 29323 89
imp 29324 89
all 29325
imp 29326 89
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
all 29331
imp 29332 89
imp 29333 89
all 29334
imp 29335 89
imp 29336 89
all 29337
imp 29338 89
imp 22391 29339
imp 22391 89
imp 2713 18364
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
imp 29346 89
all 29347
imp 29348 89
imp 29349 2259
imp 29350 89
imp 29341 29351
imp 29352 89
imp 29340 29353
imp 29354 89
imp 29273 29355
imp 29265 29356
imp 22178 29357
imp 18477 29358
spec 28369 1893 29249
spec 29359 11543 29360
mp 18336 29361 3859
mp 22174 29362 22212
spec 19040 3592 19043
mp 19027 29364 19180
mp 3626 29365 3859
mp 29261 29363 29366
mp 18163 29367 3859
mp 20850 29257 29368
intro 29369
intro 29370
intro 29371
intro 29372
intro 29373
intro 29374
intro 29375
intro 29376
gen 29377
gen 29378
gen 29379
gen 29380
gen 29381
gen 29382
gen 29383
gen 29384
gen 29385
gen 29386
gen 29387
gen 29388
gen 29389
gen 29390
intro 29391
gen 29392
mp 18195 20679 29393
intro 29394
gen 29395
gen 29396
gen 29397
gen 29398
gen 29399
gen 29400
gen 29401
mp 3743 18123 29402
intro 29403
imp 2674 89
* 303 17
= 59 29406
imp 29407 89
all 29408
imp 29409 89
imp 29410 756
imp 756 29410
imp 29412 89
imp 29411 29413
= 59 306
imp 29415 89
all 29416
imp 29417 89
imp 29418 642
imp 756 29419
all 29420
= 59 474
imp 29422 89
all 29423
imp 29424 89
imp 29425 642
imp 756 29426
all 29427
= 59 3044
imp 29429 89
all 29430
imp 29431 89
imp 29432 843
imp 843 29432
imp 29434 89
imp 29433 29435
imp 29436 89
imp 29428 29437
= 59 1271
imp 29439 89
all 29440
imp 29441 89
imp 29442 642
imp 756 29443
all 29444
* 474 17
= 59 29446
imp 29447 89
all 29448
imp 29449 89
imp 29450 756
imp 756 29450
imp 29452 89
imp 29451 29453
imp 29454 89
imp 29445 29455
all 29456
spec 1805 326 3859
spec 29457 5 29458
spec 29438 1 29459
= 70 306
imp 29461 89
all 29462
imp 29463 89
mp 1323 3859 3859
intro 29465
intro 29466
mp 1325 3859 29467
intro 29468
dne 29469
spec 1322 1 29470
mp 756 29471 3859
mp 1319 29472 3859
subst 29425 1 5 29473 3859
mp 29464 3859 29474
intro 29475
dne 29476
intro 29477
intro 29478
gen 29479
mp 29421 29460 29480
mp 29411 3859 3859
intro 29482
intro 29483
mp 29414 29481 29484
intro 29485
dne 29486
= 8 306
imp 29488 89
all 29489
imp 29490 89
imp 1721 909
imp 1337 29492
imp 29491 29493
spec 29494 1 3859
= 149 303
imp 29496 89
all 29497
imp 29498 89
= 4215 5
imp 29500 89
all 29501
imp 29502 89
imp 29503 129
imp 4387 29504
spec 146 1 3859
spec 145 133 29506
spec 29505 326 29507
mp 795 29508 3859
spec 123 133 3859
mp 29499 29509 29510
mp 3547 29495 29511
mp 1337 29512 3859
mp 799 29513 3859
subst 1341 17 16206 3859 29514
mp 29410 29487 29515
intro 29516
= 7 303
imp 29518 89
all 29519
imp 29520 89
spec 210 1 3859
spec 209 326 29522
spec 196 1 3859
spec 195 133 29524
mp 795 29525 3859
mp 29521 29523 29526
imp 2674 2675
imp 2675 2674
imp 29529 89
imp 29528 29530
= 457 303
imp 29532 89
all 29533
imp 29534 89
= 1 303
imp 1319 29536
imp 29418 29537
all 29538
imp 29539 89
imp 29535 29540
imp 29541 89
spec 1349 1 3859
spec 1348 326 29543
mp 1337 29544 3859
mp 29542 29545 3859
mp 29528 3859 3859
intro 29547
intro 29548
mp 29531 29546 29549
intro 29550
dne 29551
mp 2674 29552 3859
mp 2675 29527 29553
intro 29554
mp 29405 29517 29555
intro 29556
intro 29557
intro 29558
gen 29559
intro 29560
intro 29561
intro 29562
gen 29563
gen 29564
gen 29565
gen 29566
mp 3590 29404 29567
intro 29568
mp 2681 3859 3859
mp 3555 3859 3859
= 314 5
imp 29572 89
all 29573
imp 29574 89
= 314 133
imp 29576 89
all 29577
imp 29578 89
= 314 169
imp 29580 89
all 29581
imp 29582 89
imp 29579 29583
* 306 1
= 29585 17
imp 29586 89
all 29587
imp 29588 89
= 29585 69
imp 29590 89
all 29591
imp 29592 89
imp 29589 29593
all 29594
spec 737 189 3859
spec 29595 5 29596
spec 29584 1 29597
mp 2689 29598 3859
subst 29575 59 64 17983 29599
mp 3565 29571 29600
intro 29601
mp 3568 29570 29602
intro 29603
intro 29604
mp 2689 3859 3859
intro 29606
intro 29607
mp 3556 3859 29608
intro 29609
dne 29610
mp 2689 29605 29611
intro 29612
intro 29571
intro 29614
mp 3556 3859 29615
intro 29616
dne 29617
mp 3555 29613 29618
intro 29619
mp 3557 3859 3859
intro 29621
intro 29622
mp 3559 3859 29623
intro 29624
dne 29625
mp 3557 29620 29626
intro 29627
intro 29570
intro 29629
mp 3559 3859 29630
intro 29631
dne 29632
mp 2681 29628 29633
intro 29634
mp 3560 29635 3859
intro 29636
mp 3572 3859 29637
= 503 326
imp 29639 89
all 29640
imp 29641 89
spec 3550 189 3859
spec 107 189 3859
mp 29642 29643 29644
mp 2681 29645 3859
mp 3555 29646 3859
mp 2689 29571 29647
intro 29648
mp 3557 29570 29649
intro 29650
intro 29651
mp 3565 3859 3859
intro 29653
intro 29654
mp 3567 3859 29655
intro 29656
dne 29657
mp 3565 29652 29658
intro 29659
mp 3567 3859 29615
intro 29661
dne 29662
mp 3555 29660 29663
intro 29664
mp 3568 3859 3859
intro 29666
intro 29667
mp 3570 3859 29668
intro 29669
dne 29670
mp 3568 29665 29671
intro 29672
mp 3570 3859 29630
intro 29674
dne 29675
mp 2681 29673 29676
intro 29677
mp 3571 29678 3859
intro 29679
mp 3573 29638 29680
intro 29681
intro 29682
gen 29683
gen 29684
gen 29685
gen 29686
mp 3581 29569 29687
intro 29688
imp 1721 843
imp 1337 29690
imp 795 29691
spec 29692 1 3859
spec 29505 17 29507
mp 795 29694 3859
mp 153 29695 3859
mp 752 29693 29696
mp 1337 29697 3859
mp 799 29698 3859
intro 29699
intro 29700
intro 29701
gen 29702
intro 29703
intro 29704
gen 29705
gen 29706
gen 29707
gen 29708
mp 3543 29689 29709
intro 29710
= 12019 3098
imp 29712 89
all 29713
imp 29714 89
imp 16415 3464
imp 29716 89
imp 29717 89
all 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
imp 2446 3248
all 29724
all 29725
= 503 6827
imp 29727 89
all 29728
imp 29729 89
+ 6832 133
= 17 29731
imp 29732 89
all 29733
imp 29734 89
imp 29735 89
imp 29730 29736
imp 29737 89
imp 29738 89
imp 29726 29739
imp 29740 89
imp 29741 89
imp 472 29742
imp 29743 89
imp 29744 89
all 29745
imp 29746 89
imp 29747 89
all 29748
imp 29749 89
imp 29750 3511
imp 29723 29751
imp 3418 29752
imp 29715 29753
all 29754
all 29755
all 29756
all 29757
all 29758
all 29759
all 29760
all 29761
imp 3523 29762
all 29763
= 421 2127
imp 29765 89
all 29766
imp 29767 89
imp 9931 3464
imp 29769 89
imp 29770 89
all 29771
imp 29772 89
imp 29773 89
all 29774
imp 29775 89
imp 598 3248
all 29777
all 29778
imp 29779 630
imp 29780 89
imp 29781 89
imp 472 29782
imp 29783 89
imp 29784 89
all 29785
imp 29786 89
imp 29787 89
all 29788
imp 29789 89
imp 29790 3511
imp 29776 29791
imp 9916 29792
imp 29768 29793
all 29794
all 29795
all 29796
all 29797
all 29798
all 29799
all 29800
all 29801
ind 3523
= 2766 9978
imp 29804 89
imp 1938 29805
imp 29806 89
imp 29807 89
imp 9969 29808
imp 29809 89
imp 29810 89
all 29811
imp 29812 89
imp 29813 89
all 29814
= 3410 2095
imp 29816 89
all 29817
imp 29818 89
imp 10177 3495
imp 29820 89
imp 29821 89
all 29822
imp 29823 89
imp 29824 89
all 29825
imp 29826 89
imp 4092 3812
all 29828
all 29829
imp 29830 4566
imp 29831 89
imp 29832 89
imp 472 29833
imp 29834 89
imp 29835 89
all 29836
imp 29837 89
imp 29838 89
all 29839
imp 29840 89
+ 1995 1944
* 29842 29842
+ 29843 1995
+ 51 29844
* 29845 29845
+ 29846 51
+ 1 29847
* 29848 29848
+ 29849 1
= 17 29850
imp 29851 89
imp 1938 29852
imp 29853 89
imp 29854 89
imp 29841 29855
imp 29856 89
imp 29857 89
all 29858
imp 29859 89
imp 29860 89
all 29861
imp 29862 89
imp 29827 29863
imp 29819 29864
imp 10162 29865
imp 16562 10426
all 29867
imp 16726 10591
imp 29869 89
imp 29870 89
imp 16714 29871
imp 29872 89
imp 29873 10621
all 29874
all 29875
= 304 10381
imp 29877 89
all 29878
imp 29879 89
+ 10386 148
= 3627 29881
imp 29882 89
all 29883
imp 29884 89
imp 29885 89
imp 29880 29886
imp 29887 89
= 503 16964
imp 29889 89
all 29890
imp 29891 89
+ 16969 133
= 3627 29893
imp 29894 89
all 29895
imp 29896 89
imp 29897 89
imp 29892 29898
imp 29899 89
imp 29900 10742
imp 29901 89
imp 29902 89
imp 16962 29903
imp 29904 89
imp 29905 89
imp 29888 29906
imp 29907 89
imp 29908 89
imp 10646 29909
imp 29910 89
= 2340 5556
imp 29912 89
all 29913
imp 29914 89
+ 5561 264
= 2096 29916
imp 29917 89
all 29918
imp 29919 89
imp 29920 89
imp 29915 29921
imp 29922 89
imp 29923 679
imp 29924 89
imp 29925 89
all 29926
imp 29927 89
imp 29928 89
all 29929
imp 29930 89
imp 29931 9764
imp 2553 29932
imp 29911 29933
all 29934
all 29935
all 29936
= 2033 1987
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
imp 1985 29942
imp 29943 89
= 2447 2007
imp 29945 89
all 29946
imp 29947 89
imp 29948 89
imp 2005 29949
imp 29950 89
= 2447 2023
imp 29952 89
all 29953
imp 29954 89
imp 29955 89
imp 2021 29956
imp 29957 89
imp 29958 10851
imp 29951 29959
imp 10814 29960
all 29961
all 29962
all 29963
= 2033 10865
imp 29965 89
all 29966
imp 29967 89
imp 29968 89
imp 10863 29969
imp 29970 89
imp 29971 10885
imp 29972 89
imp 29973 89
imp 29964 29974
imp 29975 89
imp 29976 89
imp 29944 29977
imp 29978 89
imp 29979 89
imp 10810 29980
imp 29981 89
= 1899 2348
imp 29983 89
all 29984
imp 29985 89
imp 29986 89
imp 2346 29987
imp 29988 89
imp 29989 679
imp 29990 89
imp 29991 89
all 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
imp 29997 10021
imp 9999 29998
imp 29982 29999
all 30000
all 30001
all 30002
all 30003
imp 5573 10914
all 30005
all 30006
all 30007
* 4726 305
s 30009
= 503 30010
imp 30011 89
all 30012
imp 30013 89
* 1 30010
+ 30015 133
= 473 30016
imp 30017 89
all 30018
imp 30019 89
imp 30020 89
imp 30014 30021
imp 30022 89
imp 30023 10927
imp 30024 89
imp 30025 89
imp 30008 30026
imp 30027 89
imp 30028 89
imp 1994 30029
imp 30030 89
imp 30031 89
imp 10912 30032
imp 30033 89
imp 30034 10940
all 30035
all 30036
all 30037
all 30038
all 30039
imp 1892 5739
imp 30041 89
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
all 30046
imp 30047 89
imp 2030 5839
imp 2014 30049
imp 1999 30050
all 30051
all 30052
all 30053
imp 2032 5864
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
imp 30059 89
all 30060
imp 30061 89
imp 30062 89
imp 2308 30063
imp 30064 89
imp 30065 89
imp 30054 30066
imp 30067 89
imp 30068 89
imp 1994 30069
imp 30070 89
imp 30071 89
imp 30048 30072
imp 30073 89
imp 10433 10962
imp 30074 30075
all 30076
all 30077
all 30078
all 30079
all 30080
all 30081
imp 1898 5972
all 30083
all 30084
imp 30085 89
imp 1892 30086
imp 30087 89
imp 30088 89
all 30089
imp 30090 89
imp 30091 89
all 30092
imp 30093 89
imp 30094 2331
imp 30095 89
imp 2363 10633
imp 2338 30097
imp 30096 30098
all 30099
all 30100
all 30101
all 30102
all 30103
all 30104
all 30105
spec 2412 2074 3859
spec 30106 2126 30107
spec 30082 1893 30108
spec 30040 2076 30109
spec 30004 1995 30110
spec 29937 1039 30111
spec 29876 536 30112
spec 29868 479 30113
spec 29866 2123 30114
mp 9912 30115 3859
mp 9916 30116 3859
mp 29776 30117 3859
+ 252 1
= 30119 17
imp 30120 89
all 30121
imp 30122 89
+ 3435 1
= 30124 133
imp 30125 89
all 30126
imp 30127 89
= 536 1
imp 1648 89
imp 11128 30130
imp 30131 89
imp 30132 89
imp 11177 30133
imp 30134 89
imp 30135 89
imp 11225 30136
imp 30137 89
imp 30138 89
imp 11271 30139
imp 30140 89
imp 30141 89
imp 30129 30142
imp 30143 89
+ 12179 1
= 30145 148
imp 30146 89
all 30147
imp 30148 89
subst 11011 148 51 3859 11013
+ 17851 1
= 30151 148
imp 30152 89
all 30153
imp 30154 89
subst 17807 133 0 3859 17809
+ 1939 1
= 30157 5
imp 30158 89
all 30159
imp 30160 89
= 2499 459
imp 30162 89
all 30163
imp 30164 89
+ 464 305
= 17 30166
imp 30167 89
all 30168
imp 30169 89
imp 30170 89
imp 30165 30171
imp 30172 89
imp 30173 89
imp 29779 30174
imp 30175 89
imp 30176 89
imp 472 30177
imp 30178 89
imp 30179 89
all 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 29790 642
spec 644 456 3859
spec 30186 17 30187
mp 30185 30188 3859
subst 1381 17 51 30189 22935
= 1939 51
= 1939 1
imp 30192 30161
spec 131 1939 3859
spec 30193 51 30194
add0 51
law 30196
mp 30191 30195 30197
subst 30161 51 17 30190 30198
subst 30155 0 133 30156 30199
subst 30149 51 148 30150 30200
intro 30201
mp 1648 3859 3859
intro 30203
intro 30204
mp 30131 3859 30205
intro 30206
dne 30207
mp 1648 30202 30208
intro 30209
mp 11128 3859 3859
intro 30211
intro 30212
mp 30131 3859 30213
intro 30214
dne 30215
mp 11128 30210 30216
intro 30217
mp 30132 3859 3859
intro 30219
intro 30220
mp 30134 3859 30221
intro 30222
dne 30223
mp 30132 30218 30224
intro 30225
mp 11177 3859 3859
intro 30227
intro 30228
mp 30134 3859 30229
intro 30230
dne 30231
mp 11177 30226 30232
intro 30233
mp 30135 3859 3859
intro 30235
intro 30236
mp 30137 3859 30237
intro 30238
dne 30239
mp 30135 30234 30240
intro 30241
mp 11225 3859 3859
intro 30243
intro 30244
mp 30137 3859 30245
intro 30246
dne 30247
mp 11225 30242 30248
intro 30249
mp 30138 3859 3859
intro 30251
intro 30252
mp 30140 3859 30253
intro 30254
dne 30255
mp 30138 30250 30256
intro 30257
mp 11271 3859 3859
intro 30259
intro 30260
mp 30140 3859 30261
intro 30262
dne 30263
mp 11271 30258 30264
intro 30265
mp 30141 3859 3859
intro 30267
intro 30268
mp 30143 3859 30269
intro 30270
dne 30271
mp 30141 30266 30272
intro 30273
mp 30129 3859 3859
intro 30275
intro 30276
mp 30143 3859 30277
intro 30278
dne 30279
mp 30129 30274 30280
intro 30281
= 2763 9975
imp 30283 89
imp 30129 30284
imp 30285 89
= 2760 9972
imp 30287 89
imp 11271 30288
imp 30289 89
= 2757 1944
imp 30291 89
imp 11225 30292
imp 30293 89
= 260 1941
imp 30295 89
imp 11177 30296
imp 30297 89
mp 1648 30211 3859
intro 30299
intro 30300
mp 1648 30301 30208
intro 30302
mp 11128 30303 30216
intro 30304
= 3437 11126
imp 19926 11137
imp 30307 89
imp 30306 30308
= 13400 278
imp 11146 20084
imp 30311 89
imp 30310 30312
all 30313
spec 11199 133 11200
spec 30314 51 30315
spec 30309 0 30316
mp 30295 30317 3859
mp 30132 30305 30318
mp 30132 30227 30319
intro 30320
intro 30321
mp 30295 3859 3859
intro 30323
intro 30324
mp 30297 3859 30325
intro 30326
dne 30327
mp 30295 30322 30328
intro 30329
mp 30297 3859 30229
intro 30331
dne 30332
mp 11177 30330 30333
intro 30334
= 3440 11175
imp 19925 11185
imp 30337 89
imp 30336 30338
= 13403 278
imp 11194 20119
imp 30341 89
imp 30340 30342
all 30343
spec 11247 260 11248
spec 30344 0 30345
spec 30339 1941 30346
mp 30291 30347 3859
mp 30298 30335 30348
mp 30135 30243 30349
intro 30350
intro 30351
mp 30291 3859 3859
intro 30353
intro 30354
mp 30293 3859 30355
intro 30356
dne 30357
mp 30291 30352 30358
intro 30359
mp 30293 3859 30245
intro 30361
dne 30362
mp 11225 30360 30363
intro 30364
* 3313 3313
+ 30366 1995
= 3443 30367
= 479 1995
imp 30369 11233
imp 30370 89
imp 30368 30371
= 13406 278
imp 11242 20157
imp 30374 89
imp 30373 30375
all 30376
spec 11292 2757 11293
spec 30377 1039 30378
spec 30372 1944 30379
mp 30287 30380 3859
mp 30294 30365 30381
mp 30138 30259 30382
intro 30383
intro 30384
mp 30287 3859 3859
intro 30386
intro 30387
mp 30289 3859 30388
intro 30389
dne 30390
mp 30287 30385 30391
intro 30392
mp 30289 3859 30261
intro 30394
dne 30395
mp 11271 30393 30396
intro 30397
= 3446 11126
imp 19923 11279
imp 30400 89
imp 30399 30401
= 13409 278
imp 11287 20191
imp 30404 89
imp 30403 30405
all 30406
spec 11336 2760 11337
spec 30407 51 30408
spec 30402 9972 30409
mp 30283 30410 3859
mp 30290 30398 30411
mp 30141 30275 30412
intro 30413
intro 30414
mp 30283 3859 3859
intro 30416
intro 30417
mp 30285 3859 30418
intro 30419
dne 30420
mp 30283 30415 30421
intro 30422
mp 30285 3859 30277
intro 30424
dne 30425
mp 30129 30423 30426
intro 30427
all 20239
spec 20211 2763 20212
spec 30429 1 30430
spec 11326 9975 30431
mp 29804 30432 3859
mp 30286 30428 30433
mp 30144 30282 30434
intro 30435
mp 29804 3859 3859
intro 30437
intro 30438
mp 29806 3859 30439
intro 30440
dne 30441
mp 29804 30436 30442
intro 30443
mp 29806 3859 11355
intro 30445
dne 30446
mp 1938 30444 30447
intro 30448
mp 29807 3859 3859
intro 30450
intro 30451
mp 29809 3859 30452
intro 30453
dne 30454
mp 29807 30449 30455
intro 30456
mp 9969 3859 3859
intro 30458
intro 30459
mp 29809 3859 30460
intro 30461
dne 30462
mp 9969 30457 30463
intro 30464
mp 29810 30465 3859
mp 30128 3859 30466
intro 30467
gen 30468
mp 29812 3859 30469
intro 30470
dne 30471
mp 30123 3859 30472
intro 30473
gen 30474
mp 29815 30118 30475
intro 30476
dne 30477
intro 30478
intro 30479
intro 30480
intro 30481
gen 30482
gen 30483
gen 30484
gen 30485
gen 30486
gen 30487
gen 30488
gen 30489
mp 29802 29803 30490
imp 8178 89
all 30492
spec 3951 536 3952
= 16605 1039
imp 30495 89
all 30496
imp 30497 89
imp 30498 89
imp 16609 30499
imp 30500 89
imp 30501 89
imp 16604 30502
imp 30503 89
= 16620 2071
= 2730 5418
imp 30506 89
all 30507
imp 30508 89
+ 5423 2728
= 17 30510
imp 30511 89
all 30512
imp 30513 89
imp 30514 89
imp 30509 30515
imp 30516 89
imp 30517 89
imp 12336 30518
imp 30519 89
imp 30520 89
all 30521
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
= 13238 2163
imp 30527 89
imp 16637 30528
imp 30529 89
imp 30530 89
imp 30526 30531
imp 30532 89
imp 30533 89
imp 30505 30534
imp 30535 89
imp 30536 89
all 30537
imp 30538 89
imp 30539 89
all 30540
imp 30541 89
imp 30542 89
all 30543
imp 30544 89
imp 30545 89
all 30546
imp 30547 89
imp 30548 89
all 30549
imp 30550 89
imp 30551 89
all 30552
imp 30553 89
imp 30554 89
all 30555
imp 30556 89
imp 30557 89
all 30558
imp 30559 89
imp 30560 89
all 30561
imp 30562 89
imp 30563 89
all 30564
imp 30565 89
imp 30566 89
all 30567
imp 30568 89
imp 30569 89
all 30570
imp 30571 89
imp 30572 89
all 30573
imp 30574 89
imp 30504 30575
imp 30504 89
= 13414 3481
imp 30578 89
all 30579
imp 30580 89
+ 3486 13412
= 17 30582
imp 30583 89
all 30584
imp 30585 89
imp 30586 89
imp 30581 30587
imp 30588 89
imp 30589 89
imp 11667 30590
imp 30591 89
imp 30592 89
all 30593
imp 30594 89
imp 30595 89
all 30596
imp 30597 89
= 13692 2239
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
all 30603
imp 30604 89
imp 30605 89
all 30606
imp 30607 89
imp 30608 89
all 30609
imp 30610 89
imp 30611 89
all 30612
imp 30613 89
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
imp 30598 30618
imp 30619 89
imp 30577 30620
imp 30621 89
imp 30576 30622
imp 30623 89
= 30124 5
imp 30625 89
all 30626
imp 30627 89
* 1 456
imp 6864 3248
all 30630
all 30631
= 304 6889
imp 30633 89
all 30634
imp 30635 89
+ 6894 148
= 17 30637
imp 30638 89
all 30639
imp 30640 89
imp 30641 89
imp 30636 30642
imp 30643 89
imp 30644 89
imp 30632 30645
imp 30646 89
imp 30647 89
imp 472 30648
imp 30649 89
imp 30650 89
all 30651
imp 30652 89
imp 30653 89
all 30654
imp 30655 89
imp 3000 3248
all 30657
all 30658
= 503 6962
imp 30660 89
all 30661
imp 30662 89
+ 6967 133
= 17 30664
imp 30665 89
all 30666
imp 30667 89
imp 30668 89
imp 30663 30669
imp 30670 89
imp 30671 89
imp 30659 30672
imp 30673 89
imp 30674 89
imp 472 30675
imp 30676 89
imp 30677 89
all 30678
imp 30679 89
imp 30680 89
all 30681
imp 30682 89
= 1 3233
imp 30683 30684
imp 4577 30685
imp 7032 3248
all 30687
all 30688
= 503 7054
imp 30690 89
all 30691
imp 30692 89
+ 7059 133
= 17 30694
imp 30695 89
all 30696
imp 30697 89
imp 30698 89
imp 30693 30699
imp 30700 89
imp 30701 89
imp 30689 30702
imp 30703 89
imp 30704 89
imp 472 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 30710 89
all 30711
imp 30712 89
imp 30713 30684
imp 4088 30714
all 30715
imp 4580 708
imp 30717 89
imp 30718 89
imp 472 30719
imp 30720 89
imp 30721 89
all 30722
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
imp 1275 3248
all 30728
all 30729
imp 30730 1295
imp 30731 89
imp 30732 89
imp 472 30733
imp 30734 89
imp 30735 89
all 30736
imp 30737 89
imp 30738 89
all 30739
imp 30740 89
imp 30741 30684
imp 30727 30742
all 30743
all 30744
spec 1313 456 3859
spec 30745 1039 30746
spec 30716 1 30747
spec 30686 5 30748
mp 8178 30749 3859
mp 30656 30750 3859
refl 5
law 30752
subst 1320 5 30629 30751 30753
= 8 3233
imp 30755 89
all 30756
imp 30757 89
= 30119 5
imp 30759 89
all 30760
imp 30761 89
= 30124 17
imp 30763 89
all 30764
imp 30765 89
imp 129 30628
imp 30766 30767
+ 13398 1
= 30769 17
imp 30770 89
all 30771
imp 30772 89
= 30769 5
imp 30774 89
all 30775
imp 30776 89
imp 129 30777
imp 30773 30778
all 30779
spec 146 274 3859
spec 30780 1 30781
spec 30768 30629 30782
= 13501 4499
imp 30784 89
all 30785
imp 30786 89
+ 4504 11543
= 17 30788
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
imp 30787 30793
imp 30794 89
imp 30795 89
imp 11747 30796
imp 30797 89
imp 30798 89
all 30799
imp 30800 89
imp 30801 89
all 30802
imp 30803 89
imp 4122 30628
imp 30804 30805
imp 11720 30806
imp 11712 30807
+ 536 148
* 30809 30809
+ 30810 536
+ 1039 30811
* 30812 30812
+ 30813 1039
+ 1995 30814
* 30815 30815
+ 30816 1995
+ 2076 30817
* 30818 30818
+ 30819 2076
+ 1893 30820
* 30821 30821
+ 30822 1893
s 30823
+ 30824 1
= 30825 4097
imp 30826 89
all 30827
imp 30828 89
+ 4102 30823
= 17 30830
imp 30831 89
all 30832
imp 30833 89
imp 30834 89
imp 30829 30835
imp 30836 89
imp 30837 89
imp 11825 30838
imp 30839 89
imp 30840 89
all 30841
imp 30842 89
imp 30843 89
all 30844
imp 30845 89
imp 4061 7003
imp 30847 89
imp 30848 89
imp 472 30849
imp 30850 89
imp 30851 89
all 30852
imp 30853 89
imp 30854 89
all 30855
imp 30856 89
+ 11142 1
= 30858 5
imp 30859 89
all 30860
imp 30861 89
imp 30857 30862
imp 30846 30863
imp 11798 30864
imp 11794 30865
all 30866
+ 1995 3437
* 30868 30868
+ 30869 1995
+ 2076 30870
* 30871 30871
+ 30872 2076
+ 1893 30873
* 30874 30874
+ 30875 1893
+ 2126 30876
* 30877 30877
+ 30878 2126
s 30879
+ 30880 1
= 30881 4063
imp 30882 89
all 30883
imp 30884 89
+ 4068 30879
= 17 30886
imp 30887 89
all 30888
imp 30889 89
imp 30890 89
imp 30885 30891
imp 30892 89
imp 30893 89
imp 11894 30894
imp 30895 89
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
all 30900
imp 30901 89
= 503 2770
imp 30903 89
all 30904
imp 30905 89
+ 2775 133
= 17 30907
imp 30908 89
all 30909
imp 30910 89
imp 30911 89
imp 30906 30912
imp 30913 89
imp 30914 89
imp 8325 30915
imp 30916 89
imp 30917 89
imp 472 30918
imp 30919 89
imp 30920 89
all 30921
imp 30922 89
imp 30923 89
all 30924
imp 30925 89
imp 30926 3511
imp 30902 30927
imp 11870 30928
imp 11866 30929
all 30930
all 30931
+ 1893 3440
* 30933 30933
+ 30934 1893
+ 2126 30935
* 30936 30936
+ 30937 2126
+ 2074 30938
* 30939 30939
+ 30940 2074
s 30941
+ 30942 1
= 30943 2770
imp 30944 89
all 30945
imp 30946 89
+ 2775 30941
= 17 30948
imp 30949 89
all 30950
imp 30951 89
imp 30952 89
imp 30947 30953
imp 30954 89
imp 30955 89
imp 4713 30956
imp 30957 89
imp 30958 89
all 30959
imp 30960 89
imp 30961 89
all 30962
imp 30963 89
imp 4674 18364
imp 30965 89
imp 30966 89
imp 472 30967
imp 30968 89
imp 30969 89
all 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 30975 3511
imp 30964 30976
imp 4725 30977
imp 4730 30978
all 30979
all 30980
all 30981
+ 2074 3443
* 30983 30983
+ 30984 2074
+ 2094 30985
* 30986 30986
+ 30987 2094
s 30988
+ 30989 1
= 30990 3998
imp 30991 89
all 30992
imp 30993 89
+ 4003 30988
= 17 30995
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
imp 30994 31000
imp 31001 89
imp 31002 89
imp 3658 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
imp 31008 89
all 31009
imp 31010 89
imp 4803 3511
imp 31011 31012
imp 4734 31013
imp 3596 31014
all 31015
all 31016
all 31017
all 31018
+ 3627 3446
* 31020 31020
+ 31021 3627
s 31022
+ 31023 1
= 31024 2732
imp 31025 89
all 31026
imp 31027 89
+ 2737 31022
= 17 31029
imp 31030 89
all 31031
imp 31032 89
imp 31033 89
imp 31028 31034
imp 31035 89
imp 31036 89
imp 2713 31037
imp 31038 89
imp 31039 89
all 31040
imp 31041 89
imp 31042 89
all 31043
imp 31044 89
imp 4889 3511
imp 31045 31046
imp 4817 31047
imp 4812 31048
all 31049
all 31050
all 31051
all 31052
all 31053
= 3451 4864
imp 31055 89
all 31056
imp 31057 89
+ 4869 3449
= 17 31059
imp 31060 89
all 31061
imp 31062 89
imp 31063 89
imp 31058 31064
imp 31065 89
imp 31066 89
imp 4925 31067
imp 31068 89
imp 31069 89
all 31070
imp 31071 89
imp 31072 89
all 31073
imp 31074 89
imp 31075 4991
imp 4910 31076
imp 4905 31077
all 31078
all 31079
all 31080
all 31081
all 31082
all 31083
= 3088 5002
imp 31085 89
all 31086
imp 31087 89
imp 5021 3464
imp 31089 89
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
all 31094
imp 31095 89
imp 31096 5088
imp 31088 31097
imp 5001 31098
all 31099
all 31100
all 31101
all 31102
all 31103
all 31104
all 31105
spec 31106 536 3859
spec 31084 479 31107
spec 31054 473 31108
spec 31019 305 31109
spec 30982 148 31110
spec 30932 133 31111
spec 30867 17 31112
spec 30808 1 31113
= 3959 3627
imp 31115 89
all 31116
imp 31117 89
= 4123 5
imp 31119 89
all 31120
imp 31121 89
= 3959 5
imp 31123 89
all 31124
imp 31125 89
imp 31122 31126
imp 31118 31127
= 4221 17
imp 31129 89
all 31130
imp 31131 89
= 4221 5
imp 31133 89
all 31134
imp 31135 89
imp 129 31136
imp 31132 31137
all 31138
spec 146 2039 3859
spec 31139 2074 31140
spec 31128 3098 31141
+ 9424 1
= 31143 2095
imp 31144 89
all 31145
imp 31146 89
+ 6825 1
= 31148 6
imp 31149 89
all 31150
imp 31151 89
imp 31152 31126
spec 740 2039 3859
spec 31153 2074 31154
mp 31147 31155 3859
mp 16566 31142 31156
mp 22258 31157 22302
mp 11632 31114 31158
mp 11640 31159 3859
mp 30598 31160 3859
mp 8178 31161 3859
mp 30762 30783 31162
* 5 51
+ 31164 1
= 31165 3233
imp 31166 89
all 31167
imp 31168 89
= 8 31164
imp 31170 89
all 31171
imp 31172 89
* 17 51
= 25 31174
imp 31175 89
all 31176
imp 31177 89
+ 31174 1
= 31179 5
imp 31180 89
all 31181
imp 31182 89
imp 31183 129
imp 31178 31184
spec 145 52 29506
spec 31185 30629 31186
= 1 52
spec 131 1 3859
spec 130 52 31189
= 1 31164
spec 53 1 3859
refl 52
law 31193
subst 31191 52 1 31192 31194
mp 31188 31190 31195
mp 31173 31187 31196
+ 3233 1
= 31198 3233
imp 31199 89
all 31200
imp 31201 89
* 17 456
= 31179 31203
imp 31204 89
all 31205
imp 31206 89
+ 31203 1
= 31208 5
imp 31209 89
all 31210
imp 31211 89
imp 31212 31183
imp 31207 31213
* 133 51
+ 31215 1
= 31216 17
imp 31217 89
all 31218
imp 31219 89
= 31216 5
imp 31221 89
all 31222
imp 31223 89
imp 129 31224
imp 31220 31225
all 31226
spec 146 52 3859
spec 31227 30629 31228
spec 31214 30629 31229
= 25 17
imp 31231 89
all 31232
imp 31233 89
= 31179 69
imp 31235 89
all 31236
imp 31237 89
imp 425 31238
imp 31234 31239
= 134 133
imp 31241 89
all 31242
imp 31243 89
= 1569 169
imp 31245 89
all 31246
imp 31247 89
imp 129 31248
imp 31244 31249
all 31250
spec 178 1 3859
spec 177 1 31252
spec 31251 51 31253
spec 31240 456 31254
mp 107 31255 18104
mp 4454 31256 7156
mp 31169 31230 31257
= 30629 30629
= 3233 1
imp 31260 31212
spec 131 30629 3859
spec 31261 30629 31262
refl 30629
law 31264
mp 31259 31263 31265
mp 31202 31258 31266
mp 31169 31197 31267
mp 30758 31163 31268
subst 30628 30629 5 30754 31269
intro 31270
mp 30617 3859 3859
intro 31272
intro 31273
mp 30619 3859 31274
intro 31275
dne 31276
mp 30617 31271 31277
intro 31278
mp 30598 3859 3859
intro 31280
intro 31281
mp 30619 3859 31282
intro 31283
dne 31284
mp 30598 31279 31285
intro 31286
mp 30621 3859 3859
intro 31288
intro 31289
mp 30623 3859 31290
intro 31291
dne 31292
mp 30577 31293 3859
mp 30620 31287 31294
mp 30123 3859 31295
intro 31296
mp 30576 3859 3859
intro 31298
intro 31299
mp 30623 3859 31300
intro 31301
dne 31302
mp 30504 31303 3859
= 30769 148
imp 31305 89
all 31306
imp 31307 89
+ 4661 1
= 31309 305
imp 31310 89
all 31311
imp 31312 89
= 4639 479
imp 31314 89
all 31315
imp 31316 89
+ 2714 1
= 31318 536
imp 31319 89
all 31320
imp 31321 89
+ 4735 1
= 31323 1039
imp 31324 89
all 31325
imp 31326 89
+ 21029 1
= 31328 1995
imp 31329 89
all 31330
imp 31331 89
+ 20810 1
= 31333 2076
imp 31334 89
all 31335
imp 31336 89
+ 11464 1
= 31338 1893
imp 31339 89
all 31340
imp 31341 89
+ 12997 1
= 31343 2126
imp 31344 89
all 31345
imp 31346 89
+ 13011 1
= 31348 2074
imp 31349 89
all 31350
imp 31351 89
+ 22701 1
= 31353 2094
imp 31354 89
all 31355
imp 31356 89
= 2447 2143
= 1899 2144
= 2096 2145
= 2033 2146
= 3627 2147
= 2094 2148
imp 31363 89
imp 31362 31364
imp 31365 89
imp 31366 89
imp 31361 31367
imp 31368 89
imp 31369 89
imp 31360 31370
imp 31371 89
imp 31372 89
imp 31359 31373
imp 31374 89
imp 31375 89
imp 31358 31376
imp 31377 89
+ 5 2033
+ 31379 1
= 31380 3627
imp 31381 89
all 31382
imp 31383 89
subst 12175 3627 2147 3859 12177
+ 2145 5
+ 31386 1
= 31387 3627
imp 31388 89
all 31389
imp 31390 89
subst 12164 2094 2148 3859 12166
+ 2145 2146
+ 31393 1
= 31394 5
imp 31395 89
all 31396
imp 31397 89
* 2126 456
imp 6169 3248
all 31400
all 31401
s 5100
* 31403 5
s 31404
= 4901 31405
imp 31406 89
all 31407
imp 31408 89
* 1 31405
+ 31410 2033
= 17 31411
imp 31412 89
all 31413
imp 31414 89
imp 31415 89
imp 31409 31416
imp 31417 89
imp 31418 89
imp 31402 31419
imp 31420 89
imp 31421 89
imp 472 31422
imp 31423 89
imp 31424 89
all 31425
imp 31426 89
imp 31427 89
all 31428
imp 31429 89
= 190 5290
imp 31431 89
all 31432
imp 31433 89
imp 31434 3248
all 31435
all 31436
= 4808 14309
imp 31438 89
all 31439
imp 31440 89
+ 14314 3627
= 17 31442
imp 31443 89
all 31444
imp 31445 89
imp 31446 89
imp 31441 31447
imp 31448 89
imp 31449 89
imp 31437 31450
imp 31451 89
imp 31452 89
imp 472 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
all 31459
imp 31460 89
= 190 5381
imp 31462 89
all 31463
imp 31464 89
imp 31465 3248
all 31466
all 31467
= 4901 14445
imp 31469 89
all 31470
imp 31471 89
+ 14450 2033
= 17 31473
imp 31474 89
all 31475
imp 31476 89
imp 31477 89
imp 31472 31478
imp 31479 89
imp 31480 89
imp 31468 31481
imp 31482 89
imp 31483 89
imp 472 31484
imp 31485 89
imp 31486 89
all 31487
imp 31488 89
imp 31489 89
all 31490
imp 31491 89
imp 6375 3248
all 31493
all 31494
s 5196
* 31496 5
s 31497
= 503 31498
imp 31499 89
all 31500
imp 31501 89
* 1 31498
+ 31503 133
= 17 31504
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
imp 31502 31509
imp 31510 89
imp 31511 89
imp 31495 31512
imp 31513 89
imp 31514 89
imp 472 31515
imp 31516 89
imp 31517 89
all 31518
imp 31519 89
imp 31520 89
all 31521
imp 31522 89
* 2074 456
= 1 31524
imp 31523 31525
imp 31492 31526
= 190 3976
imp 31528 89
all 31529
imp 31530 89
imp 31531 3248
all 31532
all 31533
= 304 14577
imp 31535 89
all 31536
imp 31537 89
+ 14582 148
= 17 31539
imp 31540 89
all 31541
imp 31542 89
imp 31543 89
imp 31538 31544
imp 31545 89
imp 31546 89
imp 31534 31547
imp 31548 89
imp 31549 89
imp 472 31550
imp 31551 89
imp 31552 89
all 31553
imp 31554 89
imp 31555 89
all 31556
imp 31557 89
imp 5607 3248
all 31559
all 31560
s 5291
* 31562 5
s 31563
= 503 31564
imp 31565 89
all 31566
imp 31567 89
* 1 31564
+ 31569 133
= 17 31570
imp 31571 89
all 31572
imp 31573 89
imp 31574 89
imp 31568 31575
imp 31576 89
imp 31577 89
imp 31561 31578
imp 31579 89
imp 31580 89
imp 472 31581
imp 31582 89
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
all 31587
imp 31588 89
imp 31589 30684
imp 31558 31590
all 31591
spec 30745 2704 30746
spec 31592 2126 31593
spec 31527 2074 31594
mp 31461 31595 3859
mp 31430 31596 3859
refl 2074
law 31598
subst 20948 2074 31399 31597 31599
+ 2077 18
+ 31601 1
= 31602 31524
imp 31603 89
all 31604
imp 31605 89
+ 13000 11190
+ 31607 1
= 31608 31601
imp 31609 89
all 31610
imp 31611 89
+ 4634 274
= 31394 31613
imp 31614 89
all 31615
imp 31616 89
+ 31613 1
= 31618 5
imp 31619 89
all 31620
imp 31621 89
imp 31622 31398
imp 31617 31623
+ 13113 13057
+ 31625 1
= 31626 17
imp 31627 89
all 31628
imp 31629 89
= 31626 5
imp 31631 89
all 31632
imp 31633 89
imp 129 31634
imp 31630 31635
all 31636
+ 4661 8
spec 146 2149 3859
spec 31637 31638 31639
spec 31624 31399 31640
= 2149 31638
= 31607 1
imp 31643 31398
spec 131 2149 3859
spec 31644 31638 31645
+ 473 479
+ 5 31647
+ 1 31648
= 1 31601
= 31601 1
+ 31647 13
+ 479 536
+ 31653 17801
= 31654 1
+ 5 479
+ 1 31656
+ 473 31657
+ 17 536
+ 5 31659
+ 479 31660
= 31661 1
+ 473 31656
+ 1 31663
+ 479 31659
+ 5 31665
= 31666 8
+ 479 25
+ 17 2147
= 31668 31669
+ 536 8
+ 5 4446
= 31671 31672
all 31673
spec 34 473 3859
spec 31674 5 31675
spec 31670 479 31676
refl 31664
law 31678
subst 31667 31663 31648 31677 31679
+ 479 8
+ 5 2147
= 31681 31682
spec 31674 1 31675
spec 31683 31656 31684
subst 31662 31664 31649 31680 31685
+ 479 13
+ 473 31687
+ 536 17801
+ 479 31689
= 31690 2147
= 31689 1
+ 479 5
+ 1 31693
+ 5 11238
= 31695 8
+ 1 536
= 4446 31697
spec 15 479 3859
spec 31698 5 31699
refl 31694
law 31701
subst 31696 31693 31656 31700 31702
+ 1039 8
+ 5 3323
= 31704 31705
all 31706
spec 34 479 3859
spec 31707 1 31708
spec 31673 5 31709
subst 31692 31694 31657 31703 31710
refl 31688
law 31712
subst 31691 31687 31657 31711 31713
+ 31653 1
+ 479 4446
= 31715 31716
= 13001 31671
all 31718
spec 23 473 3859
spec 31719 479 31720
spec 31717 13 31721
subst 31655 31688 31658 31714 31722
subst 31655 31658 31649 31686 31723
+ 31647 8
+ 31653 18
= 31726 31715
spec 17956 1 17957
refl 31725
law 31729
subst 31727 8 13 31728 31730
+ 1 18
= 31601 31732
spec 31698 473 31699
refl 31638
law 31735
subst 31733 4661 31647 31734 31736
subst 31651 31725 31652 31731 31737
subst 31651 31652 31649 31724 31738
subst 31650 31638 31649 31739 31736
+ 1 479
+ 5 473
+ 31741 31742
+ 5 536
+ 17 479
+ 31744 31745
= 31746 1
+ 479 31742
+ 1 31748
+ 536 31745
+ 5 31750
= 31751 8
= 31750 1
+ 5 4661
+ 17 2077
= 31755 25
refl 31754
law 31757
subst 31756 4661 31647 31734 31758
+ 536 25
+ 17 4446
= 31760 31761
spec 31707 5 31708
spec 31762 473 31763
subst 31753 31754 31648 31759 31764
refl 31749
law 31766
subst 31752 31748 31648 31765 31767
+ 31744 1
= 31769 31672
spec 23 1 3859
spec 22 479 31771
spec 31770 31742 31772
subst 31747 31749 31649 31768 31773
+ 31741 2148
+ 31744 11190
= 31776 31769
= 2147 31741
spec 15 473 3859
spec 31778 5 31779
refl 31775
law 31781
subst 31777 2148 31742 31780 31782
+ 1 11190
= 31607 31784
spec 31698 1 31699
refl 2149
law 31787
subst 31785 2147 31741 31786 31788
subst 31643 31775 31743 31783 31789
subst 31643 31743 31649 31774 31790
subst 31643 31649 31638 31740 31791
mp 31642 31646 31792
mp 31612 31641 31793
+ 2074 2074
+ 31795 1
= 31796 31524
imp 31797 89
all 31798
imp 31799 89
= 31602 31795
imp 31801 89
all 31802
imp 31803 89
+ 2094 2094
= 31618 31805
imp 31806 89
all 31807
imp 31808 89
+ 31805 1
= 31810 5
imp 31811 89
all 31812
imp 31813 89
imp 31814 31622
imp 31809 31815
+ 2714 252
+ 31817 1
= 31818 17
imp 31819 89
all 31820
imp 31821 89
= 31818 5
imp 31823 89
all 31824
imp 31825 89
imp 129 31826
imp 31822 31827
all 31828
+ 2126 2126
spec 146 31638 3859
spec 31829 31830 31831
spec 31816 31399 31832
= 19 2074
imp 31834 89
all 31835
imp 31836 89
= 4625 2074
imp 31838 89
all 31839
imp 31840 89
= 4639 2094
imp 31842 89
all 31843
imp 31844 89
+ 2094 5
= 31618 31846
imp 31847 89
all 31848
imp 31849 89
imp 3511 31850
imp 31845 31851
= 31318 3627
imp 31853 89
all 31854
imp 31855 89
+ 2714 17
+ 31857 1
+ 3627 5
= 31858 31859
imp 31860 89
all 31861
imp 31862 89
imp 129 31863
imp 31856 31864
all 31865
= 31323 133
imp 31867 89
all 31868
imp 31869 89
+ 4735 17
+ 31871 1
= 31872 156
imp 31873 89
all 31874
imp 31875 89
imp 129 31876
imp 31870 31877
all 31878
all 31879
spec 165 4661 3859
spec 31880 2126 31881
spec 31866 8 31882
spec 31852 2126 31883
= 5376 5459
imp 31885 89
all 31886
imp 31887 89
= 12305 5798
imp 31889 89
all 31890
imp 31891 89
= 4751 14309
imp 31893 89
all 31894
imp 31895 89
+ 14314 4749
= 17 31897
imp 31898 89
all 31899
imp 31900 89
imp 31901 89
imp 31896 31902
imp 31903 89
imp 31904 89
imp 12395 31905
imp 31906 89
imp 31907 89
all 31908
imp 31909 89
imp 31910 89
all 31911
imp 31912 89
= 503 14445
imp 31914 89
all 31915
imp 31916 89
+ 14450 133
= 17 31918
imp 31919 89
all 31920
imp 31921 89
imp 31922 89
imp 31917 31923
imp 31924 89
imp 31925 89
imp 31468 31926
imp 31927 89
imp 31928 89
imp 472 31929
imp 31930 89
imp 31931 89
all 31932
imp 31933 89
imp 31934 89
all 31935
imp 31936 89
imp 31937 4643
imp 31913 31938
imp 31892 31939
imp 12368 31940
= 12364 6034
imp 31942 89
all 31943
imp 31944 89
= 4834 14445
imp 31946 89
all 31947
imp 31948 89
+ 14450 4832
= 17 31950
imp 31951 89
all 31952
imp 31953 89
imp 31954 89
imp 31949 31955
imp 31956 89
imp 31957 89
imp 12455 31958
imp 31959 89
imp 31960 89
all 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
= 503 14577
imp 31967 89
all 31968
imp 31969 89
+ 14582 133
= 17 31971
imp 31972 89
all 31973
imp 31974 89
imp 31975 89
imp 31970 31976
imp 31977 89
imp 31978 89
imp 31534 31979
imp 31980 89
imp 31981 89
imp 472 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 31987 89
all 31988
imp 31989 89
imp 31990 4895
imp 31966 31991
imp 31945 31992
imp 12428 31993
all 31994
= 12424 6247
imp 31996 89
all 31997
imp 31998 89
= 4939 14577
imp 32000 89
all 32001
imp 32002 89
+ 14582 4937
= 17 32004
imp 32005 89
all 32006
imp 32007 89
imp 32008 89
imp 32003 32009
imp 32010 89
imp 32011 89
imp 12516 32012
imp 32013 89
imp 32014 89
all 32015
imp 32016 89
imp 32017 89
all 32018
imp 32019 89
= 190 5797
imp 32021 89
all 32022
imp 32023 89
imp 32024 3248
all 32025
all 32026
= 503 20713
imp 32028 89
all 32029
imp 32030 89
+ 20718 133
= 17 32032
imp 32033 89
all 32034
imp 32035 89
imp 32036 89
imp 32031 32037
imp 32038 89
imp 32039 89
imp 32027 32040
imp 32041 89
imp 32042 89
imp 472 32043
imp 32044 89
imp 32045 89
all 32046
imp 32047 89
imp 32048 89
all 32049
imp 32050 89
imp 32051 3511
imp 32020 32052
imp 31999 32053
imp 12489 32054
all 32055
all 32056
= 12485 6432
imp 32058 89
all 32059
imp 32060 89
= 5032 20713
imp 32062 89
all 32063
imp 32064 89
+ 20718 5030
= 17 32066
imp 32067 89
all 32068
imp 32069 89
imp 32070 89
imp 32065 32071
imp 32072 89
imp 32073 89
imp 12578 32074
imp 32075 89
imp 32076 89
all 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
= 190 5503
imp 32083 89
all 32084
imp 32085 89
imp 32086 3248
all 32087
all 32088
= 503 24059
imp 32090 89
all 32091
imp 32092 89
+ 24064 133
= 17 32094
imp 32095 89
all 32096
imp 32097 89
imp 32098 89
imp 32093 32099
imp 32100 89
imp 32101 89
imp 32089 32102
imp 32103 89
imp 32104 89
imp 472 32105
imp 32106 89
imp 32107 89
all 32108
imp 32109 89
imp 32110 89
all 32111
imp 32112 89
imp 32113 3511
imp 32082 32114
imp 32061 32115
imp 12551 32116
all 32117
all 32118
all 32119
= 12547 6594
imp 32121 89
all 32122
imp 32123 89
= 5127 24059
imp 32125 89
all 32126
imp 32127 89
+ 24064 5125
= 17 32129
imp 32130 89
all 32131
imp 32132 89
imp 32133 89
imp 32128 32134
imp 32135 89
imp 32136 89
imp 12632 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
all 32143
imp 32144 89
= 190 5696
imp 32146 89
all 32147
imp 32148 89
imp 32149 3248
all 32150
all 32151
= 503 24197
imp 32153 89
all 32154
imp 32155 89
+ 24202 133
= 17 32157
imp 32158 89
all 32159
imp 32160 89
imp 32161 89
imp 32156 32162
imp 32163 89
imp 32164 89
imp 32152 32165
imp 32166 89
imp 32167 89
imp 472 32168
imp 32169 89
imp 32170 89
all 32171
imp 32172 89
imp 32173 89
all 32174
imp 32175 89
imp 32176 3511
imp 32145 32177
imp 32124 32178
imp 12601 32179
all 32180
all 32181
all 32182
all 32183
= 12597 13990
imp 32185 89
all 32186
imp 32187 89
= 5220 24197
imp 32189 89
all 32190
imp 32191 89
+ 24202 5218
= 17 32193
imp 32194 89
all 32195
imp 32196 89
imp 32197 89
imp 32192 32198
imp 32199 89
imp 32200 89
imp 14021 32201
imp 32202 89
imp 32203 89
all 32204
imp 32205 89
imp 32206 89
all 32207
imp 32208 89
= 190 5933
imp 32210 89
all 32211
imp 32212 89
imp 32213 3248
all 32214
all 32215
= 503 24323
imp 32217 89
all 32218
imp 32219 89
+ 24328 133
= 17 32221
imp 32222 89
all 32223
imp 32224 89
imp 32225 89
imp 32220 32226
imp 32227 89
imp 32228 89
imp 32216 32229
imp 32230 89
imp 32231 89
imp 472 32232
imp 32233 89
imp 32234 89
all 32235
imp 32236 89
imp 32237 89
all 32238
imp 32239 89
imp 32240 3511
imp 32209 32241
imp 32188 32242
imp 13969 32243
all 32244
all 32245
all 32246
all 32247
all 32248
= 13965 14130
imp 32250 89
all 32251
imp 32252 89
= 3451 24323
imp 32254 89
all 32255
imp 32256 89
+ 24328 3449
= 17 32258
imp 32259 89
all 32260
imp 32261 89
imp 32262 89
imp 32257 32263
imp 32264 89
imp 32265 89
imp 14161 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
= 190 6170
imp 32275 89
all 32276
imp 32277 89
imp 32278 3248
all 32279
all 32280
= 503 24465
imp 32282 89
all 32283
imp 32284 89
+ 24470 133
= 17 32286
imp 32287 89
all 32288
imp 32289 89
imp 32290 89
imp 32285 32291
imp 32292 89
imp 32293 89
imp 32281 32294
imp 32295 89
imp 32296 89
imp 472 32297
imp 32298 89
imp 32299 89
all 32300
imp 32301 89
imp 32302 89
all 32303
imp 32304 89
imp 32305 3511
imp 32274 32306
imp 32253 32307
imp 14109 32308
all 32309
all 32310
all 32311
all 32312
all 32313
all 32314
= 3088 14268
imp 32316 89
all 32317
imp 32318 89
imp 14299 3464
imp 32320 89
imp 32321 89
all 32322
imp 32323 89
imp 32324 89
all 32325
imp 32326 89
= 190 6376
imp 32328 89
all 32329
imp 32330 89
imp 32331 3248
all 32332
all 32333
= 503 24608
imp 32335 89
all 32336
imp 32337 89
+ 24613 133
= 17 32339
imp 32340 89
all 32341
imp 32342 89
imp 32343 89
imp 32338 32344
imp 32345 89
imp 32346 89
imp 32334 32347
imp 32348 89
imp 32349 89
imp 472 32350
imp 32351 89
imp 32352 89
all 32353
imp 32354 89
imp 32355 89
all 32356
imp 32357 89
imp 32358 3511
imp 32327 32359
imp 32319 32360
imp 14247 32361
all 32362
all 32363
all 32364
all 32365
all 32366
all 32367
all 32368
spec 32369 2071 3859
spec 32315 2076 32370
spec 32249 1995 32371
spec 32184 1039 32372
spec 32120 536 32373
spec 32057 479 32374
spec 31995 473 32375
spec 31941 2126 32376
+ 5381 1
= 32378 5382
imp 32379 89
all 32380
imp 32381 89
= 12305 5381
imp 32383 89
all 32384
imp 32385 89
= 12364 3976
imp 32387 89
all 32388
imp 32389 89
+ 3976 1
= 32391 5
imp 32392 89
all 32393
imp 32394 89
= 12364 5
imp 32396 89
all 32397
imp 32398 89
imp 32395 32399
imp 32390 32400
= 12424 17
imp 32402 89
all 32403
imp 32404 89
= 12424 5
imp 32406 89
all 32407
imp 32408 89
imp 129 32409
imp 32405 32410
all 32411
spec 146 4813 3859
spec 32412 5290 32413
spec 32401 5291 32414
s 4906
+ 32416 1
= 32417 5382
imp 32418 89
all 32419
imp 32420 89
s 5002
+ 32422 1
= 32423 6
imp 32424 89
all 32425
imp 32426 89
imp 32427 32399
spec 740 4813 3859
spec 32428 5290 32429
mp 32421 32430 3859
mp 32386 32415 32431
spec 123 5290 3859
mp 32382 32432 32433
mp 12309 32377 32434
mp 31888 32435 3859
mp 30526 32436 3859
mp 31461 32437 3859
mp 31841 31884 32438
= 4252 5459
imp 32440 89
all 32441
imp 32442 89
= 4282 5798
imp 32444 89
all 32445
imp 32446 89
imp 12395 13339
imp 32448 89
imp 32449 89
all 32450
imp 32451 89
imp 32452 89
all 32453
imp 32454 89
imp 31937 3511
imp 32455 32456
imp 32447 32457
imp 12368 32458
= 3591 6034
imp 32460 89
all 32461
imp 32462 89
* 1218 1218
+ 32464 473
+ 479 32465
* 32466 32466
+ 32467 479
+ 536 32468
* 32469 32469
+ 32470 536
+ 1039 32471
* 32472 32472
+ 32473 1039
+ 1995 32474
* 32475 32475
+ 32476 1995
s 32477
+ 32478 1
= 32479 2732
imp 32480 89
all 32481
imp 32482 89
+ 2737 32477
= 17 32484
imp 32485 89
all 32486
imp 32487 89
imp 32488 89
imp 32483 32489
imp 32490 89
imp 32491 89
imp 12455 32492
imp 32493 89
imp 32494 89
all 32495
imp 32496 89
imp 32497 89
all 32498
imp 32499 89
= 155 5
imp 32501 89
all 32502
imp 32503 89
imp 31990 32504
imp 32500 32505
imp 32463 32506
imp 12428 32507
all 32508
= 4808 6247
imp 32510 89
all 32511
imp 32512 89
+ 536 3437
* 32514 32514
+ 32515 536
+ 1039 32516
* 32517 32517
+ 32518 1039
+ 1995 32519
* 32520 32520
+ 32521 1995
+ 2076 32522
* 32523 32523
+ 32524 2076
s 32525
+ 32526 1
= 32527 4864
imp 32528 89
all 32529
imp 32530 89
+ 4869 32525
= 17 32532
imp 32533 89
all 32534
imp 32535 89
imp 32536 89
imp 32531 32537
imp 32538 89
imp 32539 89
imp 12516 32540
imp 32541 89
imp 32542 89
all 32543
imp 32544 89
imp 32545 89
all 32546
imp 32547 89
imp 32548 32052
imp 32513 32549
imp 12489 32550
all 32551
all 32552
= 4901 6432
imp 32554 89
all 32555
imp 32556 89
+ 1995 3440
* 32558 32558
+ 32559 1995
+ 2076 32560
* 32561 32561
+ 32562 2076
+ 1893 32563
* 32564 32564
+ 32565 1893
s 32566
+ 32567 1
= 32568 4965
imp 32569 89
all 32570
imp 32571 89
+ 4970 32566
= 17 32573
imp 32574 89
all 32575
imp 32576 89
imp 32577 89
imp 32572 32578
imp 32579 89
imp 32580 89
imp 12578 32581
imp 32582 89
imp 32583 89
all 32584
imp 32585 89
imp 32586 89
all 32587
imp 32588 89
imp 32589 32114
imp 32557 32590
imp 12551 32591
all 32592
all 32593
all 32594
= 4997 6594
imp 32596 89
all 32597
imp 32598 89
+ 1893 3443
* 32600 32600
+ 32601 1893
+ 2126 32602
* 32603 32603
+ 32604 2126
s 32605
+ 32606 1
= 32607 5062
imp 32608 89
all 32609
imp 32610 89
+ 5067 32605
= 17 32612
imp 32613 89
all 32614
imp 32615 89
imp 32616 89
imp 32611 32617
imp 32618 89
imp 32619 89
imp 12632 32620
imp 32621 89
imp 32622 89
all 32623
imp 32624 89
imp 32625 89
all 32626
imp 32627 89
imp 32628 32177
imp 32599 32629
imp 12601 32630
all 32631
all 32632
all 32633
all 32634
= 5095 13990
imp 32636 89
all 32637
imp 32638 89
+ 2074 3446
* 32640 32640
+ 32641 2074
s 32642
+ 32643 1
= 32644 5157
imp 32645 89
all 32646
imp 32647 89
+ 5162 32642
= 17 32649
imp 32650 89
all 32651
imp 32652 89
imp 32653 89
imp 32648 32654
imp 32655 89
imp 32656 89
imp 14021 32657
imp 32658 89
imp 32659 89
all 32660
imp 32661 89
imp 32662 89
all 32663
imp 32664 89
imp 32665 32241
imp 32639 32666
imp 13969 32667
all 32668
all 32669
all 32670
all 32671
all 32672
= 5191 14130
imp 32674 89
all 32675
imp 32676 89
imp 14161 5323
imp 32678 89
imp 32679 89
all 32680
imp 32681 89
imp 32682 89
all 32683
imp 32684 89
imp 32685 32306
imp 32677 32686
imp 14109 32687
all 32688
all 32689
all 32690
all 32691
all 32692
all 32693
spec 32369 1893 3859
spec 32694 305 32695
spec 32673 148 32696
spec 32635 133 32697
spec 32595 17 32698
spec 32553 5 32699
spec 32509 1 32700
spec 32459 2126 32701
mp 12309 32702 32434
= 4252 4813
imp 32704 89
all 32705
imp 32706 89
= 4282 4906
imp 32708 89
all 32709
imp 32710 89
imp 12690 12749
imp 32711 32712
spec 12762 2072 12763
spec 32713 5382 32714
= 4235 2704
imp 32716 89
all 32717
imp 32718 89
spec 12774 2071 12775
= 2071 16620
= 421 5002
imp 32722 89
all 32723
imp 32724 89
* 4906 1
= 2704 32726
imp 32727 12274
imp 32725 32728
= 421 5100
imp 32730 89
all 32731
imp 32732 89
* 5002 1
= 5 32734
imp 32735 225
imp 32733 32736
all 32737
spec 2894 4813 3859
spec 32738 2071 32739
spec 32729 1893 32740
spec 431 2704 3859
mp 12790 32741 32742
* 4906 2126
= 1 32744
refl 16620
law 32746
subst 32745 16620 2071 3859 32747
mp 32721 32743 32748
mp 32719 32720 32749
mp 32707 32715 32750
mp 31888 32751 3859
mp 32443 32703 32752
mp 16637 32753 3859
mp 31461 32754 3859
mp 31837 32439 32755
mp 31804 31833 32756
= 31830 31399
= 31795 1
imp 32759 31814
spec 131 31830 3859
spec 32760 31399 32761
= 31524 1
+ 51 51
* 2126 32764
* 2074 32764
= 32766 1
+ 26580 26580
+ 26582 26582
= 32769 1
+ 2126 26580
+ 2074 26582
= 32772 4271
refl 32771
law 32774
subst 32773 26580 2126 26587 32775
+ 1 26582
= 32769 32777
refl 32768
law 32779
subst 32778 26580 2126 26587 32780
subst 32770 32771 31830 32776 32781
spec 26593 51 26600
subst 32767 32768 31830 32782 32783
= 31524 26316
= 1 32764
= 32764 1
s 1939
= 32788 214
refl 32788
law 32790
subst 32789 1939 51 30197 32791
addS 51 0
law 32793
subst 32787 32788 456 32792 32794
refl 32764
law 32796
subst 32786 32764 456 32795 32797
refl 31399
law 32799
subst 32785 456 32764 32798 32800
subst 32763 32765 31830 32784 32801
subst 31525 31399 31830 32802 32800
mp 32758 32762 32803
mp 31800 32757 32804
mp 31606 31794 32805
subst 31398 31399 2074 31600 32806
subst 31391 2148 2094 31392 32807
subst 31384 2147 3627 31385 32808
intro 32809
mp 31363 3859 3859
intro 32811
intro 32812
mp 31365 3859 32813
intro 32814
dne 32815
mp 31363 32810 32816
intro 32817
mp 31362 3859 3859
intro 32819
intro 32820
mp 31365 3859 32821
intro 32822
dne 32823
mp 31362 32818 32824
intro 32825
mp 31366 3859 3859
intro 32827
intro 32828
mp 31368 3859 32829
intro 32830
dne 32831
mp 31366 32826 32832
intro 32833
mp 31361 3859 3859
intro 32835
intro 32836
mp 31368 3859 32837
intro 32838
dne 32839
mp 31361 32834 32840
intro 32841
mp 31369 3859 3859
intro 32843
intro 32844
mp 31371 3859 32845
intro 32846
dne 32847
mp 31369 32842 32848
intro 32849
mp 31360 3859 3859
intro 32851
intro 32852
mp 31371 3859 32853
intro 32854
dne 32855
mp 31360 32850 32856
intro 32857
mp 31372 3859 3859
intro 32859
intro 32860
mp 31374 3859 32861
intro 32862
dne 32863
mp 31372 32858 32864
intro 32865
mp 31359 3859 3859
intro 32867
intro 32868
mp 31374 3859 32869
intro 32870
dne 32871
mp 31359 32866 32872
intro 32873
mp 31375 3859 3859
intro 32875
intro 32876
mp 31377 3859 32877
intro 32878
dne 32879
mp 31375 32874 32880
intro 32881
mp 31358 3859 3859
intro 32883
intro 32884
mp 31377 3859 32885
intro 32886
dne 32887
mp 31358 32882 32888
intro 32889
= 13182 2160
imp 32891 89
imp 31358 32892
imp 32893 89
= 13126 2157
imp 32895 89
imp 31359 32896
imp 32897 89
= 13070 2154
imp 32899 89
imp 31360 32900
imp 32901 89
= 13013 2151
imp 32903 89
imp 31361 32904
imp 32905 89
mp 31363 32819 3859
intro 32907
intro 32908
mp 31363 32909 32816
intro 32910
mp 31362 32911 32824
intro 32912
= 22703 13003
= 2033 13000
= 3627 1
imp 32916 89
imp 32915 32917
imp 32918 89
imp 32914 32919
= 24043 278
= 2033 1
imp 32922 89
imp 13082 32923
imp 32924 89
imp 32921 32925
all 32926
spec 13143 2094 13144
spec 32927 2147 32928
spec 32920 2148 32929
mp 32903 32930 3859
mp 31366 32913 32931
mp 31366 32835 32932
intro 32933
intro 32934
mp 32903 3859 3859
intro 32936
intro 32937
mp 32905 3859 32938
intro 32939
dne 32940
mp 32903 32935 32941
intro 32942
mp 32905 3859 32837
intro 32944
dne 32945
mp 31361 32943 32946
intro 32947
= 22706 13060
= 2096 13057
= 22703 1
imp 32951 89
imp 32950 32952
imp 32953 89
imp 32949 32954
= 24046 278
= 24043 1
imp 32957 89
imp 13138 32958
imp 32959 89
imp 32956 32960
all 32961
spec 13199 13013 13200
spec 32962 2146 32963
spec 32955 2151 32964
mp 32899 32965 3859
mp 32906 32948 32966
mp 31369 32851 32967
intro 32968
intro 32969
mp 32899 3859 3859
intro 32971
intro 32972
mp 32901 3859 32973
intro 32974
dne 32975
mp 32899 32970 32976
intro 32977
mp 32901 3859 32853
intro 32979
dne 32980
mp 31360 32978 32981
intro 32982
= 22709 13116
= 1899 13113
= 22706 1
imp 32986 89
imp 32985 32987
imp 32988 89
imp 32984 32989
= 24049 278
= 24046 1
imp 32992 89
imp 13194 32993
imp 32994 89
imp 32991 32995
all 32996
spec 13255 13070 13256
spec 32997 2145 32998
spec 32990 2154 32999
mp 32895 33000 3859
mp 32902 32983 33001
mp 31372 32867 33002
intro 33003
intro 33004
mp 32895 3859 3859
intro 33006
intro 33007
mp 32897 3859 33008
intro 33009
dne 33010
mp 32895 33005 33011
intro 33012
mp 32897 3859 32869
intro 33014
dne 33015
mp 31359 33013 33016
intro 33017
= 22712 13172
= 2447 13169
= 22709 1
imp 33021 89
imp 33020 33022
imp 33023 89
imp 33019 33024
= 24052 278
= 24049 1
imp 33027 89
imp 13250 33028
imp 33029 89
imp 33026 33030
all 33031
+ 2704 17
* 33033 33033
+ 33034 2704
= 33035 278
= 2704 5
imp 33037 288
imp 33038 89
imp 33036 33039
all 33040
all 33041
spec 294 1899 3859
spec 33042 13126 33043
spec 33032 2144 33044
spec 33025 2157 33045
mp 32891 33046 3859
mp 32898 33018 33047
mp 31375 32883 33048
intro 33049
intro 33050
mp 32891 3859 3859
intro 33052
intro 33053
mp 32893 3859 33054
intro 33055
dne 33056
mp 32891 33051 33057
intro 33058
mp 32893 3859 32885
intro 33060
dne 33061
mp 31358 33059 33062
intro 33063
= 22715 13228
= 2071 13225
= 22712 1
imp 33067 89
imp 33066 33068
imp 33069 89
imp 33065 33070
= 24055 278
= 24052 1
imp 33073 89
imp 33037 33074
imp 33075 89
imp 33072 33076
all 33077
+ 3150 17
* 33079 33079
+ 33080 3150
= 33081 278
= 3150 5
imp 33083 288
imp 33084 89
imp 33082 33085
all 33086
all 33087
spec 294 2447 3859
spec 33088 13182 33089
spec 33078 2143 33090
spec 33071 2160 33091
mp 30527 33092 3859
mp 32894 33064 33093
mp 31378 32890 33094
intro 33095
mp 30527 3859 3859
intro 33097
intro 33098
mp 30529 3859 33099
intro 33100
dne 33101
mp 30527 33096 33102
intro 33103
mp 16637 3859 3859
intro 33105
intro 33106
mp 30529 3859 33107
intro 33108
dne 33109
mp 16637 33104 33110
intro 33111
mp 30530 3859 3859
intro 33113
intro 33114
mp 30532 3859 33115
intro 33116
dne 33117
mp 30530 33112 33118
intro 33119
mp 30526 3859 3859
intro 33121
intro 33122
mp 30532 3859 33123
intro 33124
dne 33125
mp 30526 33120 33126
intro 33127
mp 30533 3859 3859
intro 33129
intro 33130
mp 30535 3859 33131
intro 33132
dne 33133
mp 30533 33128 33134
intro 33135
mp 30505 3859 3859
intro 33137
intro 33138
mp 30535 3859 33139
intro 33140
dne 33141
mp 30505 33136 33142
intro 33143
mp 30536 33144 3859
mp 31357 3859 33145
intro 33146
gen 33147
mp 30538 3859 33148
intro 33149
dne 33150
mp 31352 3859 33151
intro 33152
gen 33153
mp 30541 3859 33154
intro 33155
dne 33156
mp 31347 3859 33157
intro 33158
gen 33159
mp 30544 3859 33160
intro 33161
dne 33162
mp 31342 3859 33163
intro 33164
gen 33165
mp 30547 3859 33166
intro 33167
dne 33168
mp 31337 3859 33169
intro 33170
gen 33171
mp 30550 3859 33172
intro 33173
dne 33174
mp 31332 3859 33175
intro 33176
gen 33177
mp 30553 3859 33178
intro 33179
dne 33180
mp 31327 3859 33181
intro 33182
gen 33183
mp 30556 3859 33184
intro 33185
dne 33186
mp 31322 3859 33187
intro 33188
gen 33189
mp 30559 3859 33190
intro 33191
dne 33192
mp 31317 3859 33193
intro 33194
gen 33195
mp 30562 3859 33196
intro 33197
dne 33198
mp 4629 3859 33199
intro 33200
gen 33201
mp 30565 3859 33202
intro 33203
dne 33204
mp 31313 3859 33205
intro 33206
gen 33207
mp 30568 3859 33208
intro 33209
dne 33210
mp 31308 3859 33211
intro 33212
gen 33213
mp 30571 3859 33214
intro 33215
dne 33216
mp 30128 3859 33217
intro 33218
gen 33219
mp 30574 31304 33220
intro 33221
dne 33222
mp 30123 3859 33223
intro 33224
mp 30577 31297 33225
intro 33226
dne 33227
intro 33228
imp 16581 30590
imp 33230 89
imp 33231 89
all 33232
imp 33233 89
imp 33234 89
all 33235
imp 33236 89
* 6960 3627
s 33238
= 2340 33239
imp 33240 89
all 33241
imp 33242 89
* 1 33239
+ 33244 264
= 2033 33245
imp 33246 89
all 33247
imp 33248 89
imp 33249 89
imp 33243 33250
imp 33251 89
imp 33252 7848
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
imp 33257 89
all 33258
imp 33259 89
= 457 3419
imp 33261 89
all 33262
imp 33263 89
= 59 1894
imp 33265 89
all 33266
imp 33267 89
= 1 3419
imp 1319 33269
imp 33268 33270
all 33271
imp 33272 89
imp 33264 33273
imp 33274 89
* 3419 1
= 33276 2033
imp 33277 89
all 33278
imp 33279 89
= 33276 1995
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
imp 33280 33285
imp 33286 89
imp 33287 89
imp 33275 33288
imp 33289 89
* 4906 1893
= 33291 2704
= 2730 14309
imp 33293 89
all 33294
imp 33295 89
+ 14314 2728
= 17 33297
imp 33298 89
all 33299
imp 33300 89
imp 33301 89
imp 33296 33302
imp 33303 89
imp 33304 89
imp 12395 33305
imp 33306 89
imp 33307 89
all 33308
imp 33309 89
imp 33310 89
all 33311
imp 33312 89
imp 12395 2784
imp 33314 89
imp 33315 89
all 33316
imp 33317 89
imp 33318 89
all 33319
imp 33320 89
imp 33321 2165
imp 33322 89
imp 33323 89
imp 33313 33324
imp 33325 89
imp 33326 89
imp 33292 33327
imp 33328 89
imp 33329 89
all 33330
imp 33331 89
imp 33332 89
all 33333
imp 33334 89
imp 33335 89
all 33336
imp 33337 89
imp 33338 89
all 33339
imp 33340 89
imp 33341 89
all 33342
imp 33343 89
imp 33344 89
all 33345
imp 33346 89
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
all 33351
imp 33352 89
imp 33353 89
all 33354
imp 33355 89
imp 33356 89
all 33357
imp 33358 89
imp 33359 89
all 33360
imp 33361 89
imp 33362 89
all 33363
imp 33364 89
imp 33365 89
all 33366
imp 33367 89
imp 33290 33368
imp 33290 89
imp 11747 7848
imp 33371 89
imp 33372 89
all 33373
imp 33374 89
imp 33375 89
all 33376
imp 33377 89
imp 33378 2259
imp 33379 89
imp 33370 33380
imp 33381 89
imp 33369 33382
imp 33383 89
imp 33260 33384
imp 11720 33385
imp 31118 33386
imp 16758 33387
= 4252 16964
imp 33389 89
all 33390
imp 33391 89
+ 16969 2126
= 3627 33393
imp 33394 89
all 33395
imp 33396 89
imp 33397 89
imp 33392 33398
imp 33399 89
imp 16706 10733
imp 33401 89
imp 33402 89
all 33403
imp 33404 89
imp 33405 89
all 33406
imp 33407 89
imp 33408 89
imp 33400 33409
imp 33410 89
imp 33411 89
imp 16962 33412
imp 33413 89
imp 33414 89
imp 16926 33415
imp 33416 89
imp 33417 89
imp 16914 33418
imp 33419 89
= 4221 2033
imp 33421 89
all 33422
imp 33423 89
* 7052 2033
s 33425
= 2340 33426
imp 33427 89
all 33428
imp 33429 89
* 1 33426
+ 33431 264
= 2096 33432
imp 33433 89
all 33434
imp 33435 89
imp 33436 89
imp 33430 33437
imp 33438 89
imp 33439 679
imp 33440 89
imp 33441 89
all 33442
imp 33443 89
imp 33444 89
all 33445
imp 33446 89
= 457 1894
imp 33448 89
all 33449
imp 33450 89
= 59 2127
imp 33452 89
all 33453
imp 33454 89
= 1 1894
imp 1319 33456
imp 33455 33457
all 33458
imp 33459 89
imp 33451 33460
imp 33461 89
* 1894 1
= 33463 2096
imp 33464 89
all 33465
imp 33466 89
= 33463 17
imp 33468 89
all 33469
imp 33470 89
imp 33471 89
imp 33467 33472
imp 33473 89
imp 33474 89
imp 33462 33475
imp 33476 89
* 5002 1893
= 33478 2074
imp 12455 2746
imp 33480 89
imp 33481 89
all 33482
imp 33483 89
imp 33484 89
all 33485
imp 33486 89
imp 12455 2784
imp 33488 89
imp 33489 89
all 33490
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
imp 33495 2165
imp 33496 89
imp 33497 89
imp 33487 33498
imp 33499 89
imp 33500 89
imp 33479 33501
imp 33502 89
imp 33503 89
all 33504
imp 33505 89
imp 33506 89
all 33507
imp 33508 89
imp 33509 89
all 33510
imp 33511 89
imp 33512 89
all 33513
imp 33514 89
imp 33515 89
all 33516
imp 33517 89
imp 33518 89
all 33519
imp 33520 89
imp 33521 89
all 33522
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
imp 33527 89
all 33528
imp 33529 89
imp 33530 89
all 33531
imp 33532 89
imp 33533 89
all 33534
imp 33535 89
imp 33536 89
all 33537
imp 33538 89
imp 33539 89
all 33540
imp 33541 89
imp 33477 33542
imp 33477 89
imp 11825 679
imp 33545 89
imp 33546 89
all 33547
imp 33548 89
imp 33549 89
all 33550
imp 33551 89
imp 33552 2259
imp 33553 89
imp 33544 33554
imp 33555 89
imp 33543 33556
imp 33557 89
imp 33447 33558
imp 2553 33559
imp 33424 33560
imp 33420 33561
all 33562
imp 5666 10802
imp 33564 89
imp 33565 89
all 33566
imp 33567 89
imp 33568 89
all 33569
imp 33570 89
= 3591 10598
imp 33572 89
all 33573
imp 33574 89
+ 10603 2094
= 2033 33576
imp 33577 89
all 33578
imp 33579 89
imp 33580 89
imp 33575 33581
imp 33582 89
= 4282 17203
imp 33584 89
all 33585
imp 33586 89
+ 17208 2074
= 2033 33588
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
imp 33587 33593
imp 33594 89
imp 16906 10876
imp 33596 89
imp 33597 89
all 33598
imp 33599 89
imp 33600 89
all 33601
imp 33602 89
imp 33603 89
imp 33595 33604
imp 33605 89
imp 33606 89
imp 17201 33607
imp 33608 89
imp 33609 89
imp 33583 33610
imp 33611 89
imp 33612 89
imp 33571 33613
imp 33614 89
imp 33615 17380
all 33616
all 33617
= 304 5652
imp 33619 89
all 33620
imp 33621 89
+ 5657 148
= 2096 33623
imp 33624 89
all 33625
imp 33626 89
imp 33627 89
imp 33622 33628
imp 33629 89
imp 33630 17444
imp 33631 89
imp 33632 89
imp 5650 33633
imp 33634 89
imp 33635 89
imp 5569 33636
imp 33637 89
imp 33638 89
imp 5554 33639
imp 33640 89
* 1279 1899
s 33642
= 2340 33643
imp 33644 89
all 33645
imp 33646 89
* 1 33643
+ 33648 264
= 2447 33649
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
imp 33647 33654
imp 33655 89
imp 33656 679
imp 33657 89
imp 33658 89
all 33659
imp 33660 89
imp 33661 89
all 33662
imp 33663 89
* 2549 5696
s 33665
= 2340 33666
imp 33667 89
all 33668
imp 33669 89
* 1 33666
+ 33671 264
= 5933 33672
imp 33673 89
all 33674
imp 33675 89
imp 33676 89
imp 33670 33677
imp 33678 89
imp 33679 2746
imp 33680 89
imp 33681 89
all 33682
imp 33683 89
imp 33684 89
all 33685
imp 33686 89
imp 33679 2784
imp 33688 89
imp 33689 89
all 33690
imp 33691 89
imp 33692 89
all 33693
imp 33694 89
imp 33695 2165
imp 33696 89
imp 33697 89
imp 33687 33698
imp 33699 89
imp 33700 89
imp 2697 33701
imp 33702 89
imp 33703 89
all 33704
imp 33705 89
imp 33706 89
all 33707
imp 33708 89
imp 33709 89
all 33710
imp 33711 89
imp 33712 89
all 33713
imp 33714 89
imp 33715 89
all 33716
imp 33717 89
imp 33718 89
all 33719
imp 33720 89
imp 33721 89
all 33722
imp 33723 89
imp 33724 89
all 33725
imp 33726 89
imp 33727 89
all 33728
imp 33729 89
imp 33730 89
all 33731
imp 33732 89
imp 33733 89
all 33734
imp 33735 89
imp 33736 89
all 33737
imp 33738 89
imp 33739 89
all 33740
imp 33741 89
imp 17479 33742
* 306 1899
s 33744
= 2340 33745
imp 33746 89
all 33747
imp 33748 89
* 1 33745
+ 33750 264
= 2447 33751
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
imp 33749 33756
imp 33757 89
imp 33758 679
imp 33759 89
imp 33760 89
all 33761
imp 33762 89
imp 33763 89
all 33764
imp 33765 89
imp 33766 2259
imp 33767 89
imp 17551 33768
imp 33769 89
imp 33743 33770
imp 33771 89
imp 33664 33772
imp 10216 33773
imp 10484 33774
imp 33641 33775
all 33776
all 33777
all 33778
= 2499 5749
imp 33780 89
all 33781
imp 33782 89
+ 5754 305
= 1899 33784
imp 33785 89
all 33786
imp 33787 89
imp 33788 89
imp 33783 33789
imp 33790 89
= 304 5847
imp 33792 89
all 33793
imp 33794 89
+ 5852 148
= 1899 33796
imp 33797 89
all 33798
imp 33799 89
imp 33800 89
imp 33795 33801
imp 33802 89
imp 33803 17619
imp 33804 89
imp 33805 89
imp 5845 33806
imp 33807 89
imp 33808 89
imp 33791 33809
imp 33810 89
imp 33811 89
imp 17589 33812
imp 33813 89
* 1279 2447
s 33815
= 2340 33816
imp 33817 89
all 33818
imp 33819 89
* 1 33816
+ 33821 264
= 2071 33822
imp 33823 89
all 33824
imp 33825 89
imp 33826 89
imp 33820 33827
imp 33828 89
imp 33829 679
imp 33830 89
imp 33831 89
all 33832
imp 33833 89
imp 33834 89
all 33835
imp 33836 89
* 2549 5933
s 33838
= 2340 33839
imp 33840 89
all 33841
imp 33842 89
* 1 33839
+ 33844 264
= 6170 33845
imp 33846 89
all 33847
imp 33848 89
imp 33849 89
imp 33843 33850
imp 33851 89
imp 33852 2746
imp 33853 89
imp 33854 89
all 33855
imp 33856 89
imp 33857 89
all 33858
imp 33859 89
imp 33852 2784
imp 33861 89
imp 33862 89
all 33863
imp 33864 89
imp 33865 89
all 33866
imp 33867 89
imp 33868 2165
imp 33869 89
imp 33870 89
imp 33860 33871
imp 33872 89
imp 33873 89
imp 2697 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
imp 33885 89
all 33886
imp 33887 89
imp 33888 89
all 33889
imp 33890 89
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
all 33895
imp 33896 89
imp 33897 89
all 33898
imp 33899 89
imp 33900 89
all 33901
imp 33902 89
imp 33903 89
all 33904
imp 33905 89
imp 33906 89
all 33907
imp 33908 89
imp 33909 89
all 33910
imp 33911 89
imp 33912 89
all 33913
imp 33914 89
imp 17639 33915
* 306 2447
s 33917
= 2340 33918
imp 33919 89
all 33920
imp 33921 89
* 1 33918
+ 33923 264
= 2071 33924
imp 33925 89
all 33926
imp 33927 89
imp 33928 89
imp 33922 33929
imp 33930 89
imp 33931 679
imp 33932 89
imp 33933 89
all 33934
imp 33935 89
imp 33936 89
all 33937
imp 33938 89
imp 33939 2259
imp 33940 89
imp 17641 33941
imp 33942 89
imp 33916 33943
imp 33944 89
imp 33837 33945
imp 10433 33946
imp 10657 33947
imp 33814 33948
all 33949
all 33950
all 33951
all 33952
= 2447 2507
imp 33954 89
all 33955
imp 33956 89
imp 33957 89
imp 2505 33958
imp 33959 89
= 3150 2526
imp 33961 89
all 33962
imp 33963 89
imp 33964 89
imp 2524 33965
imp 33966 89
= 3150 2541
imp 33968 89
all 33969
imp 33970 89
imp 33971 89
imp 2539 33972
imp 33973 89
imp 33974 6075
imp 33967 33975
imp 6003 33976
all 33977
all 33978
all 33979
* 2072 473
s 33981
= 304 33982
imp 33983 89
all 33984
imp 33985 89
* 1 33982
+ 33987 148
= 2447 33988
imp 33989 89
all 33990
imp 33991 89
imp 33992 89
imp 33986 33993
imp 33994 89
imp 33995 17678
imp 33996 89
imp 33997 89
imp 33980 33998
imp 33999 89
imp 34000 89
imp 33960 34001
imp 34002 89
imp 34003 89
imp 17663 34004
imp 34005 89
= 2704 2651
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
imp 2649 34011
imp 34012 89
imp 34013 679
imp 34014 89
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
all 34019
imp 34020 89
= 6376 2706
imp 34022 89
all 34023
imp 34024 89
imp 34025 89
imp 2703 34026
imp 34027 89
imp 34028 2746
imp 34029 89
imp 34030 89
all 34031
imp 34032 89
imp 34033 89
all 34034
imp 34035 89
imp 34028 2784
imp 34037 89
imp 34038 89
all 34039
imp 34040 89
imp 34041 89
all 34042
imp 34043 89
imp 34044 2165
imp 34045 89
imp 34046 89
imp 34036 34047
imp 34048 89
imp 34049 89
imp 2697 34050
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
all 34056
imp 34057 89
imp 34058 89
all 34059
imp 34060 89
imp 34061 89
all 34062
imp 34063 89
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
all 34068
imp 34069 89
imp 34070 89
all 34071
imp 34072 89
imp 34073 89
all 34074
imp 34075 89
imp 34076 89
all 34077
imp 34078 89
imp 34079 89
all 34080
imp 34081 89
imp 34082 89
all 34083
imp 34084 89
imp 34085 89
all 34086
imp 34087 89
imp 34088 89
all 34089
imp 34090 89
imp 17698 34091
= 2704 2849
imp 34093 89
all 34094
imp 34095 89
imp 34096 89
imp 2847 34097
imp 34098 89
imp 34099 679
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
all 34105
imp 34106 89
imp 34107 2259
imp 34108 89
imp 17700 34109
imp 34110 89
imp 34092 34111
imp 34112 89
imp 34021 34113
imp 9658 34114
imp 10814 34115
imp 34006 34116
all 34117
all 34118
all 34119
all 34120
all 34121
imp 2442 6213
imp 34123 89
imp 34124 89
all 34125
imp 34126 89
imp 34127 89
all 34128
imp 34129 89
imp 2548 6288
imp 2533 34131
imp 6232 34132
all 34133
all 34134
all 34135
* 4813 473
s 34137
= 304 34138
imp 34139 89
all 34140
imp 34141 89
* 1 34138
+ 34143 148
= 479 34144
imp 34145 89
all 34146
imp 34147 89
imp 34148 89
imp 34142 34149
imp 34150 89
imp 1892 6313
imp 34152 89
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
all 34157
imp 34158 89
imp 34159 89
imp 34151 34160
imp 34161 89
imp 34162 89
imp 34136 34163
imp 34164 89
imp 34165 89
imp 2514 34166
imp 34167 89
imp 34168 89
imp 34130 34169
imp 34170 89
= 331 3150
imp 34172 89
all 34173
imp 34174 89
imp 34175 2690
imp 34176 89
imp 34177 89
imp 2681 34178
imp 34179 89
imp 34180 2839
imp 34180 89
imp 34182 2866
imp 34183 89
imp 34181 34184
imp 34185 89
imp 2666 34186
imp 9830 34187
imp 5573 34188
imp 34171 34189
all 34190
all 34191
all 34192
all 34193
all 34194
all 34195
imp 2442 6419
imp 34197 89
imp 34198 89
all 34199
imp 34200 89
imp 34201 89
all 34202
imp 34203 89
imp 2548 6473
imp 2533 34205
imp 2518 34206
all 34207
all 34208
all 34209
imp 1892 6498
imp 34211 89
imp 34212 89
all 34213
imp 34214 89
imp 34215 89
all 34216
imp 34217 89
imp 34218 89
imp 2611 34219
imp 34220 89
imp 34221 89
imp 34210 34222
imp 34223 89
imp 34224 89
imp 2514 34225
imp 34226 89
imp 34227 89
imp 34204 34228
imp 34229 89
imp 22476 2839
imp 28472 2866
imp 34232 89
imp 34231 34233
imp 34234 89
imp 2666 34235
imp 5502 34236
imp 2639 34237
imp 34230 34238
all 34239
all 34240
all 34241
all 34242
all 34243
all 34244
all 34245
imp 2446 6581
all 34247
all 34248
imp 34249 89
imp 2442 34250
imp 34251 89
imp 34252 89
all 34253
imp 34254 89
imp 34255 89
all 34256
imp 34257 89
imp 34258 2633
imp 34259 89
imp 34260 2873
all 34261
all 34262
all 34263
all 34264
all 34265
all 34266
all 34267
all 34268
spec 2883 3627 3859
spec 34269 2094 34270
spec 34246 2074 34271
spec 34196 2126 34272
spec 34122 1893 34273
spec 33953 2076 34274
spec 33779 1995 34275
spec 33618 1039 34276
spec 33563 536 34277
spec 33388 9548 34278
mp 16562 34279 3859
mp 16566 34280 31156
mp 11640 34281 3859
mp 33237 34282 3859
mp 30624 33229 34283
mp 30123 3859 34284
intro 34285
gen 34286
mp 30493 30494 34287
intro 34288
dne 34289
intro 34290
intro 34291
intro 34292
intro 34293
gen 34294
gen 34295
gen 34296
gen 34297
gen 34298
gen 34299
gen 34300
gen 34301
intro 34302
gen 34303
mp 29764 30491 34304
intro 34305
gen 34306
gen 34307
gen 34308
gen 34309
gen 34310
gen 34311
gen 34312
mp 3532 29711 34313
intro 34314
= 4215 148
imp 34316 89
all 34317
imp 34318 89
imp 34319 89
= 4246 5
imp 34321 89
all 34322
imp 34323 89
imp 34324 89
imp 34325 3380
spec 301 148 3859
spec 34326 133 34327
s 1471
+ 34329 1
= 34330 1471
imp 34331 89
all 34332
imp 34333 89
spec 202 1506 3859
* 148 473
+ 34336 1
= 34337 1471
imp 34338 89
all 34339
imp 34340 89
= 34330 34336
imp 34342 89
all 34343
imp 34344 89
* 473 17
s 34346
+ 34347 1
* 305 479
= 34348 34349
imp 34350 89
all 34351
imp 34352 89
+ 34349 1
= 34354 5
imp 34355 89
all 34356
imp 34357 89
= 34348 5
imp 34359 89
all 34360
imp 34361 89
imp 34358 34362
imp 34353 34363
* 479 133
s 34365
+ 34366 1
= 34367 17
imp 34368 89
all 34369
imp 34370 89
= 34367 5
imp 34372 89
all 34373
imp 34374 89
imp 129 34375
imp 34371 34376
all 34377
s 1506
spec 146 34379 3859
spec 34378 1074 34380
spec 34364 1506 34381
s 1504
+ 34383 1
= 34384 34336
imp 34385 89
all 34386
imp 34387 89
= 34330 34383
imp 34389 89
all 34390
imp 34391 89
= 34348 18078
imp 34393 89
all 34394
imp 34395 89
= 18079 5
imp 34397 89
all 34398
imp 34399 89
imp 34400 34362
imp 34396 34401
s 726
spec 34378 34403 34380
spec 34402 1074 34404
+ 1471 1
= 34406 1504
imp 34407 89
all 34408
imp 34409 89
+ 34346 1
= 34411 5
imp 34412 89
all 34413
imp 34414 89
= 34348 6
imp 34416 89
all 34417
imp 34418 89
imp 34415 34419
spec 196 1506 3859
spec 34420 726 34421
= 4246 305
imp 34423 89
all 34424
imp 34425 89
= 34411 1471
imp 34427 89
all 34428
imp 34429 89
imp 129 34430
imp 34426 34431
= 2147 473
imp 34433 89
all 34434
imp 34435 89
* 479 17
+ 34437 1
* 473 5
= 34438 34439
imp 34440 89
all 34441
imp 34442 89
imp 129 34443
imp 34436 34444
all 34445
= 4446 133
imp 34447 89
all 34448
imp 34449 89
* 536 17
+ 34451 1
= 34452 169
imp 34453 89
all 34454
imp 34455 89
imp 129 34456
imp 34450 34457
all 34458
all 34459
spec 178 148 3859
spec 34460 133 34461
spec 34446 1 34462
spec 34432 1 34463
mp 34319 34464 3859
mp 107 34465 18104
mp 34410 34422 34466
mp 34392 34405 34467
= 7 34349
imp 34469 89
all 34470
imp 34471 89
= 1 1504
* 1 148
= 1506 34474
spec 66 133 3859
spec 34475 1 34476
refl 726
law 34478
subst 34473 726 583 34477 34479
s 1731
+ 34481 1
= 34482 5
imp 34483 89
all 34484
imp 34485 89
* 473 1
* 1 473
= 34487 34488
spec 66 305 3859
spec 34489 133 34490
= 149 148
imp 34492 89
all 34493
imp 34494 89
* 479 5
= 34482 34496
imp 34497 89
all 34498
imp 34499 89
imp 29503 34500
imp 1882 34501
imp 535 34502
* 536 5
= 18000 34504
imp 34505 89
all 34506
imp 34507 89
imp 129 34508
imp 649 34509
imp 2639 34510
all 34511
spec 1269 1 3859
spec 1268 305 34513
spec 34512 133 34514
spec 34503 133 34515
mp 3380 34516 3859
mp 791 34517 3859
spec 107 133 3859
mp 34495 34518 34519
subst 34486 1215 1074 34491 34520
subst 34472 583 726 34480 34521
mp 34388 34468 34522
mp 34345 34382 34523
= 3386 1471
imp 34525 89
all 34526
imp 34527 89
= 34337 3385
imp 34529 89
all 34530
imp 34531 89
* 133 479
= 34354 34533
imp 34534 89
all 34535
imp 34536 89
+ 34533 1
= 34538 5
imp 34539 89
all 34540
imp 34541 89
imp 34542 34358
imp 34537 34543
* 473 536
+ 34545 1
= 34546 17
imp 34547 89
all 34548
imp 34549 89
= 34546 5
imp 34551 89
all 34552
imp 34553 89
imp 129 34554
imp 34550 34555
all 34556
spec 146 1074 3859
spec 34557 1105 34558
spec 34544 1506 34559
= 4246 473
imp 34561 89
all 34562
imp 34563 89
= 4215 133
imp 34565 89
all 34566
imp 34567 89
= 2147 5
imp 34569 89
all 34570
imp 34571 89
= 34354 169
imp 34573 89
all 34574
imp 34575 89
imp 34572 34576
imp 34568 34577
= 4246 148
imp 34579 89
all 34580
imp 34581 89
= 34411 1504
imp 34583 89
all 34584
imp 34585 89
imp 129 34586
imp 34582 34587
all 34588
= 2147 133
imp 34590 89
all 34591
imp 34592 89
= 34438 169
imp 34594 89
all 34595
imp 34596 89
imp 129 34597
imp 34593 34598
all 34599
all 34600
spec 178 133 3859
spec 34601 5 34602
spec 34589 305 34603
spec 34578 305 34604
mp 3384 34605 3859
spec 107 305 3859
mp 34564 34606 34607
mp 34532 34560 34608
= 34538 148
imp 34610 89
all 34611
imp 34612 89
imp 971 34542
imp 34613 34614
* 148 536
+ 34616 1
= 34617 17
imp 34618 89
all 34619
imp 34620 89
= 34617 5
imp 34622 89
all 34623
imp 34624 89
imp 129 34625
imp 34621 34626
all 34627
spec 146 1105 3859
spec 34628 17 34629
spec 34615 1506 34630
mp 3390 34631 3859
mp 3394 34632 3859
mp 34528 34609 34633
mp 34341 34524 34634
mp 34334 34335 34635
intro 34636
mp 34320 34328 34637
intro 34638
intro 34639
intro 34640
intro 34641
intro 34642
gen 34643
gen 34644
gen 34645
gen 34646
gen 34647
gen 34648
mp 3409 34315 34649
intro 34650
imp 9447 3355
imp 3102 34652
imp 3096 34653
imp 9417 34654
all 34655
all 34656
all 34657
all 34658
all 34659
all 34660
all 34661
imp 3366 34662
all 34663
imp 3149 3812
all 34665
all 34666
imp 34667 3186
imp 34668 89
imp 34669 89
imp 472 34670
imp 34671 89
imp 34672 89
all 34673
imp 34674 89
imp 34675 89
all 34676
imp 34677 89
imp 3815 3217
imp 34679 89
imp 34680 89
imp 472 34681
imp 34682 89
imp 34683 89
all 34684
imp 34685 89
imp 34686 89
all 34687
imp 34688 89
imp 34689 3343
imp 34678 34690
all 34691
all 34692
all 34693
all 34694
imp 34695 89
imp 1882 34696
imp 34697 89
imp 34698 89
imp 3145 34699
imp 34700 89
imp 9496 34701
imp 9469 34702
imp 3096 34703
imp 9465 34704
all 34705
all 34706
all 34707
all 34708
all 34709
all 34710
all 34711
ind 3366
imp 3476 3166
all 34714
all 34715
= 3170 3481
imp 34717 89
all 34718
imp 34719 89
+ 3486 473
= 17 34721
imp 34722 89
all 34723
imp 34724 89
imp 34725 89
imp 34720 34726
imp 34727 89
imp 34728 89
imp 34716 34729
imp 34730 89
imp 34731 89
imp 472 34732
imp 34733 89
imp 34734 89
all 34735
imp 34736 89
imp 34737 89
all 34738
imp 34739 89
= 2499 3172
imp 34741 89
all 34742
imp 34743 89
+ 3177 305
= 17 34745
imp 34746 89
all 34747
imp 34748 89
imp 34749 89
imp 34744 34750
imp 34751 89
imp 34752 89
imp 3169 34753
imp 34754 89
imp 34755 89
imp 472 34756
imp 34757 89
imp 34758 89
all 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
= 304 3119
imp 34765 89
all 34766
imp 34767 89
+ 3124 148
= 17 34769
imp 34770 89
all 34771
imp 34772 89
imp 34773 89
imp 34768 34774
imp 34775 89
imp 34776 89
imp 3921 34777
imp 34778 89
imp 34779 89
imp 472 34780
imp 34781 89
imp 34782 89
all 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
= 503 3253
imp 34789 89
all 34790
imp 34791 89
+ 3258 133
= 17 34793
imp 34794 89
all 34795
imp 34796 89
imp 34797 89
imp 34792 34798
imp 34799 89
imp 34800 89
imp 3251 34801
imp 34802 89
imp 34803 89
imp 472 34804
imp 34805 89
imp 34806 89
all 34807
imp 34808 89
imp 34809 89
all 34810
imp 34811 89
= 4176 148
imp 34813 89
all 34814
imp 34815 89
* 2076 17
= 149 34817
imp 34818 89
all 34819
imp 34820 89
= 3313 133
imp 34822 89
all 34823
imp 34824 89
* 1995 5
= 134 34826
imp 34827 89
all 34828
imp 34829 89
imp 34830 89
imp 34825 34831
imp 34832 89
imp 34833 89
imp 34821 34834
imp 34835 89
imp 34836 89
imp 34816 34837
imp 34838 89
imp 34812 34839
imp 34788 34840
imp 34764 34841
imp 34740 34842
all 34843
all 34844
all 34845
all 34846
imp 34847 89
imp 3145 34848
imp 34849 89
imp 34850 89
imp 3096 34851
imp 34852 89
imp 4494 3895
all 34854
all 34855
imp 34856 6807
imp 34857 89
imp 34858 89
imp 472 34859
imp 34860 89
imp 34861 89
all 34862
imp 34863 89
imp 34864 89
all 34865
imp 34866 89
imp 3476 3895
all 34868
all 34869
imp 34870 4471
imp 34871 89
imp 34872 89
imp 472 34873
imp 34874 89
imp 34875 89
all 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 3932 4194
imp 4445 34882
imp 34881 34883
imp 34867 34884
all 34885
all 34886
all 34887
all 34888
imp 34889 89
imp 3096 34890
imp 34891 89
imp 34892 89
imp 11573 34893
imp 34894 89
subst 19944 479 1 3859 19946
subst 425 1 479 34896 3859
mp 11573 3859 34897
subst 19960 473 51 3859 19962
spec 107 51 3859
subst 425 51 473 34899 34900
mp 3096 3859 34901
= 133 305
= 17 51
= 5 456
= 8 305
imp 34906 89
all 34907
imp 34908 89
= 1 1893
refl 2076
law 34911
subst 34910 2076 148 3859 34912
subst 17807 133 305 3859 17809
subst 34324 305 133 34914 3859
subst 34909 148 2076 34913 34915
mp 4170 3859 34916
= 8 8030
imp 34918 89
all 34919
imp 34920 89
= 2147 1307
imp 34922 89
all 34923
imp 34924 89
= 2147 34439
imp 34926 89
all 34927
imp 34928 89
subst 1320 5 456 3859 30753
* 456 148
* 148 456
* 456 305
= 34933 1
+ 148 148
* 305 456
= 1 34936
= 34936 1
* 148 32764
* 305 32764
= 34940 1
* 148 51
+ 34942 34942
* 305 51
+ 34944 34944
= 34945 1
+ 148 34942
+ 305 34944
= 34948 4215
spec 53 148 3859
refl 34947
law 34951
subst 34949 34942 148 34950 34952
+ 1 34944
= 34945 34954
refl 34943
law 34956
subst 34955 34942 148 34950 34957
subst 34946 34947 34935 34953 34958
* 305 421
+ 34944 1473
= 34960 34961
* 473 8
+ 34439 34487
= 34963 34964
all 34965
spec 74 148 3859
spec 34966 51 34967
spec 34962 51 34968
subst 34941 34943 34935 34959 34969
= 34936 1473
refl 34932
law 34972
subst 34971 456 32764 32798 34973
subst 34938 34939 34935 34970 34974
subst 34937 34932 34935 34975 34973
* 32764 148
* 32764 305
= 34978 1
* 51 148
+ 34980 34980
+ 1980 1980
= 34982 1
+ 148 34980
+ 305 1980
= 34985 4215
spec 56 148 3859
refl 34984
law 34988
subst 34986 34980 148 34987 34989
+ 1 1980
= 34982 34991
refl 34981
law 34993
subst 34992 34980 148 34987 34994
subst 34983 34984 34935 34990 34995
* 32764 1
+ 55 55
= 34997 34998
spec 17868 51 17869
spec 34999 148 35000
subst 34979 34981 34935 34996 35001
* 1 305
= 34933 35003
refl 34931
law 35005
subst 35004 456 32764 32798 35006
subst 34934 34977 34935 35002 35007
subst 34934 34935 34932 34976 35008
subst 34572 34931 34932 35009 3859
subst 34929 456 5 34930 35010
subst 34925 148 2076 34913 35011
subst 34921 305 133 34914 35012
mp 4175 3859 35013
= 1 2076
refl 1995
law 35016
subst 35015 1995 51 3859 35017
subst 1381 17 51 3859 22935
subst 425 51 17 35019 34900
subst 795 51 1995 35018 35020
mp 4180 3859 35021
= 8 4171
imp 35023 89
all 35024
imp 35025 89
= 421 3561
imp 35027 89
all 35028
imp 35029 89
= 421 458
imp 35031 89
all 35032
imp 35033 89
refl 1
law 35035
subst 1331 1 51 3859 35036
* 51 51
= 51 35038
= 51 1
imp 35040 425
spec 131 51 3859
spec 35041 35038 35042
= 1 35038
spec 56 51 3859
refl 35038
law 35046
subst 35044 35038 51 35045 35047
mp 35039 35043 35048
subst 35034 51 1 35037 35049
subst 35030 51 1995 35018 35050
subst 35026 51 17 35019 35051
mp 4185 35022 35052
intro 35053
mp 4188 35014 35054
intro 35055
mp 4191 34917 35056
intro 35057
intro 35058
spec 30186 1 30187
imp 923 3248
all 35061
all 35062
= 304 16207
imp 35064 89
all 35065
imp 35066 89
+ 16212 148
= 17 35068
imp 35069 89
all 35070
imp 35071 89
imp 35072 89
imp 35067 35073
imp 35074 89
imp 35075 89
imp 35063 35076
imp 35077 89
imp 35078 89
imp 472 35079
imp 35080 89
imp 35081 89
all 35082
imp 35083 89
imp 35084 89
all 35085
imp 35086 89
subst 35087 473 0 3859 3859
mp 29790 35060 35088
mp 642 35059 35089
intro 35090
imp 1140 3248
all 35092
all 35093
s 456
+ 35095 1
= 35096 1145
imp 35097 89
all 35098
imp 35099 89
+ 1150 456
= 17 35101
imp 35102 89
all 35103
imp 35104 89
imp 35105 89
imp 35100 35106
imp 35107 89
imp 35108 89
imp 35094 35109
imp 35110 89
imp 35111 89
imp 472 35112
imp 35113 89
imp 35114 89
all 35115
imp 35116 89
imp 35117 89
all 35118
imp 35119 89
= 304 1145
imp 35121 89
all 35122
imp 35123 89
+ 1150 148
= 17 35125
imp 35126 89
all 35127
imp 35128 89
imp 35129 89
imp 35124 35130
imp 35131 89
imp 35132 89
imp 35094 35133
imp 35134 89
imp 35135 89
imp 472 35136
imp 35137 89
imp 35138 89
all 35139
imp 35140 89
imp 35141 89
all 35142
imp 35143 89
= 2499 1145
imp 35145 89
all 35146
imp 35147 89
+ 1150 305
= 17 35149
imp 35150 89
all 35151
imp 35152 89
imp 35153 89
imp 35148 35154
imp 35155 89
imp 35156 89
imp 35094 35157
imp 35158 89
imp 35159 89
imp 472 35160
imp 35161 89
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 35094 1159
imp 35169 89
imp 35170 89
imp 472 35171
imp 35172 89
imp 35173 89
all 35174
imp 35175 89
imp 35176 89
all 35177
imp 35178 89
imp 35179 287
imp 35168 35180
imp 35179 125
imp 35144 35182
all 35183
imp 4591 125
imp 30727 35185
all 35186
all 35187
spec 724 456 3859
spec 35188 51 35189
spec 35184 5 35190
spec 35181 456 35191
= 2499 16207
imp 35193 89
all 35194
imp 35195 89
+ 16212 305
= 17 35197
imp 35198 89
all 35199
imp 35200 89
imp 35201 89
imp 35196 35202
imp 35203 89
imp 35204 89
imp 35063 35205
imp 35206 89
imp 35207 89
imp 472 35208
imp 35209 89
imp 35210 89
all 35211
imp 35212 89
imp 35213 89
all 35214
imp 35215 89
subst 35216 479 51 3859 3859
mp 35144 35192 35217
spec 1170 456 3859
mp 35120 35218 35219
mp 34905 35091 35220
intro 35221
imp 598 3895
all 35223
all 35224
imp 35225 30174
imp 35226 89
imp 35227 89
imp 472 35228
imp 35229 89
imp 35230 89
all 35231
imp 35232 89
imp 35233 89
all 35234
imp 35235 89
imp 598 6791
all 35237
all 35238
imp 35239 630
imp 35240 89
imp 35241 89
imp 472 35242
imp 35243 89
imp 35244 89
all 35245
imp 35246 89
imp 35247 89
all 35248
imp 35249 89
imp 35250 642
spec 644 1899 3859
spec 35251 17 35252
imp 923 6791
all 35254
all 35255
= 3170 16207
imp 35257 89
all 35258
imp 35259 89
+ 16212 473
= 17 35261
imp 35262 89
all 35263
imp 35264 89
imp 35265 89
imp 35260 35266
imp 35267 89
imp 35268 89
imp 35256 35269
imp 35270 89
imp 35271 89
imp 472 35272
imp 35273 89
imp 35274 89
all 35275
imp 35276 89
imp 35277 89
all 35278
imp 35279 89
subst 35280 536 0 3859 3859
mp 35236 35253 35281
mp 34904 35222 35282
intro 35283
imp 4027 3895
all 35285
all 35286
= 3088 2770
imp 35288 89
all 35289
imp 35290 89
+ 2775 536
= 17 35292
imp 35293 89
all 35294
imp 35295 89
imp 35296 89
imp 35291 35297
imp 35298 89
imp 35299 89
imp 35287 35300
imp 35301 89
imp 35302 89
imp 472 35303
imp 35304 89
imp 35305 89
all 35306
imp 35307 89
imp 35308 89
all 35309
imp 35310 89
= 3170 2770
imp 35312 89
all 35313
imp 35314 89
+ 2775 473
= 17 35316
imp 35317 89
all 35318
imp 35319 89
imp 35320 89
imp 35315 35321
imp 35322 89
imp 35323 89
imp 35287 35324
imp 35325 89
imp 35326 89
imp 472 35327
imp 35328 89
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
all 35333
imp 35334 89
imp 3975 6791
all 35336
all 35337
= 3097 3998
imp 35339 89
all 35340
imp 35341 89
+ 4003 479
= 17 35343
imp 35344 89
all 35345
imp 35346 89
imp 35347 89
imp 35342 35348
imp 35349 89
imp 35350 89
imp 35338 35351
imp 35352 89
imp 35353 89
imp 472 35354
imp 35355 89
imp 35356 89
all 35357
imp 35358 89
imp 35359 89
all 35360
imp 35361 89
imp 35338 18364
imp 35363 89
imp 35364 89
imp 472 35365
imp 35366 89
imp 35367 89
all 35368
imp 35369 89
imp 35370 89
all 35371
imp 35372 89
imp 35373 11136
imp 35362 35374
imp 4776 6880
all 35376
all 35377
imp 35378 18272
imp 35379 89
imp 35380 89
imp 472 35381
imp 35382 89
imp 35383 89
all 35384
imp 35385 89
imp 35386 89
all 35387
imp 35388 89
imp 35378 4792
imp 35390 89
imp 35391 89
imp 472 35392
imp 35393 89
imp 35394 89
all 35395
imp 35396 89
imp 35397 89
all 35398
imp 35399 89
imp 35400 125
imp 35389 35401
all 35402
imp 535 6956
all 35404
all 35405
imp 35406 708
imp 35407 89
imp 35408 89
imp 472 35409
imp 35410 89
imp 35411 89
all 35412
imp 35413 89
imp 35414 89
all 35415
imp 35416 89
imp 35406 571
imp 35418 89
imp 35419 89
imp 472 35420
imp 35421 89
imp 35422 89
all 35423
imp 35424 89
imp 35425 89
all 35426
imp 35427 89
imp 35428 125
imp 35417 35429
all 35430
all 35431
spec 724 1899 3859
spec 35432 1893 35433
spec 35403 133 35434
spec 35375 305 35435
= 3097 16207
imp 35437 89
all 35438
imp 35439 89
+ 16212 479
= 17 35441
imp 35442 89
all 35443
imp 35444 89
imp 35445 89
imp 35440 35446
imp 35447 89
imp 35448 89
imp 35256 35449
imp 35450 89
imp 35451 89
imp 472 35452
imp 35453 89
imp 35454 89
all 35455
imp 35456 89
imp 35457 89
all 35458
imp 35459 89
subst 35460 1039 1893 3859 3859
mp 35335 35436 35461
mp 35311 35462 3859
mp 34903 35284 35463
intro 35464
intro 35465
intro 35466
intro 35467
gen 35468
gen 35469
gen 35470
gen 35471
mp 34889 34902 35472
intro 35473
mp 34892 34898 35474
intro 35475
intro 35476
mp 2427 3859 3859
intro 35478
intro 35479
mp 2429 3859 35480
intro 35481
dne 35482
mp 2427 35477 35483
intro 35484
mp 225 3859 3859
intro 35486
intro 35487
mp 2429 3859 35488
intro 35489
dne 35490
mp 225 35485 35491
intro 35492
mp 2430 3859 3859
intro 35494
intro 35495
mp 2432 3859 35496
intro 35497
dne 35498
mp 2430 35493 35499
intro 35500
mp 425 3859 3859
intro 35502
intro 35503
mp 2432 3859 35504
intro 35505
dne 35506
mp 425 35501 35507
intro 35508
= 2499 4499
imp 35510 89
all 35511
imp 35512 89
+ 4504 305
= 17 35514
imp 35515 89
all 35516
imp 35517 89
imp 35518 89
imp 35513 35519
imp 35520 89
imp 35521 89
imp 9958 35522
imp 35523 89
imp 35524 89
imp 472 35525
imp 35526 89
imp 35527 89
all 35528
imp 35529 89
imp 35530 89
all 35531
imp 35532 89
imp 905 646
= 134 51
imp 35535 89
all 35536
imp 35537 89
imp 35538 212
imp 35539 89
imp 35534 35540
imp 35541 89
= 134 1144
imp 35543 89
all 35544
imp 35545 89
imp 35546 89
imp 752 35547
imp 35548 89
imp 35549 89
imp 425 35550
imp 35551 89
imp 35542 35552
imp 35533 35553
imp 11716 35554
imp 21100 35555
imp 29841 2434
imp 3971 35557
imp 21180 35558
all 35559
imp 535 3166
all 35561
all 35562
imp 35563 708
imp 35564 89
imp 35565 89
imp 472 35566
imp 35567 89
imp 35568 89
all 35569
imp 35570 89
imp 35571 89
all 35572
imp 35573 89
imp 35574 2434
imp 905 35575
imp 21264 35576
all 35577
all 35578
spec 2440 2094 3859
spec 35579 536 35580
spec 35560 5 35581
spec 35556 1 35582
mp 21010 35583 3859
mp 11636 35584 3859
mp 9536 35585 3859
mp 1938 35586 3859
mp 2433 35509 35587
intro 35588
mp 1380 35589 11027
intro 35590
mp 10992 35591 11035
intro 35592
mp 10994 35593 11043
intro 35594
mp 10991 35595 11051
intro 35596
mp 10997 35597 11059
intro 35598
mp 10990 35599 11067
intro 35600
mp 11000 35601 11075
intro 35602
mp 10989 35603 11083
intro 35604
mp 11003 35605 11091
intro 35606
mp 10988 35607 11099
intro 35608
mp 11006 35609 11342
intro 35610
mp 9558 35611 11350
intro 35612
mp 1938 35613 11358
intro 35614
mp 9561 35615 11366
intro 35616
mp 9536 35617 11374
intro 35618
mp 9564 35619 3859
mp 34895 3859 35620
intro 35621
gen 35622
mp 9566 3859 35623
intro 35624
dne 35625
mp 34853 3859 35626
intro 35627
gen 35628
mp 9569 10983 35629
intro 35630
dne 35631
intro 35632
intro 35633
intro 35634
intro 35635
gen 35636
gen 35637
gen 35638
gen 35639
gen 35640
gen 35641
gen 35642
mp 34712 34713 35643
imp 34870 34729
imp 35645 89
imp 35646 89
imp 472 35647
imp 35648 89
imp 35649 89
all 35650
imp 35651 89
imp 35652 89
all 35653
imp 35654 89
imp 3149 3895
all 35656
all 35657
imp 35658 34753
imp 35659 89
imp 35660 89
imp 472 35661
imp 35662 89
imp 35663 89
all 35664
imp 35665 89
imp 35666 89
all 35667
imp 35668 89
imp 3312 34839
imp 34788 35670
imp 35669 35671
imp 35655 35672
all 35673
all 35674
all 35675
all 35676
imp 35677 89
imp 3145 35678
imp 35679 89
imp 35680 89
imp 3096 35681
imp 35682 89
imp 11623 35683
imp 3418 35684
imp 11573 35685
imp 3414 35686
imp 3312 4194
imp 3278 35688
imp 7832 35689
imp 6818 35690
all 35691
all 35692
all 35693
all 35694
imp 35695 89
imp 3096 35696
imp 35697 89
imp 35698 89
imp 11573 35699
imp 35700 89
imp 11702 35701
imp 11640 35702
imp 11636 35703
imp 11632 35704
all 35705
= 3170 4097
imp 35707 89
all 35708
imp 35709 89
+ 4102 473
= 17 35711
imp 35712 89
all 35713
imp 35714 89
imp 35715 89
imp 35710 35716
imp 35717 89
imp 35718 89
imp 6917 35719
imp 35720 89
imp 35721 89
imp 472 35722
imp 35723 89
imp 35724 89
all 35725
imp 35726 89
imp 35727 89
all 35728
imp 35729 89
imp 3201 6880
all 35731
all 35732
imp 35733 3217
imp 35734 89
imp 35735 89
imp 472 35736
imp 35737 89
imp 35738 89
all 35739
imp 35740 89
imp 35741 89
all 35742
imp 35743 89
= 4235 148
imp 35745 89
all 35746
imp 35747 89
* 2126 17
= 149 35749
imp 35750 89
all 35751
imp 35752 89
= 4166 133
imp 35754 89
all 35755
imp 35756 89
= 134 8035
imp 35758 89
all 35759
imp 35760 89
imp 35761 89
imp 35757 35762
imp 35763 89
imp 35764 89
imp 35753 35765
imp 35766 89
imp 35767 89
imp 35748 35768
imp 35769 89
imp 3312 35770
imp 3278 35771
imp 35744 35772
imp 35730 35773
all 35774
all 35775
all 35776
all 35777
imp 35778 89
imp 11573 35779
imp 35780 89
imp 35781 89
imp 11636 35782
imp 35783 89
imp 11779 35784
imp 11720 35785
imp 11716 35786
imp 11712 35787
all 35788
all 35789
imp 3149 6956
all 35791
all 35792
imp 35793 3186
imp 35794 89
imp 35795 89
imp 472 35796
imp 35797 89
imp 35798 89
all 35799
imp 35800 89
imp 35801 89
all 35802
imp 35803 89
imp 3201 6956
all 35805
all 35806
imp 35807 3217
imp 35808 89
imp 35809 89
imp 472 35810
imp 35811 89
imp 35812 89
all 35813
imp 35814 89
imp 35815 89
all 35816
imp 35817 89
= 4271 148
imp 35819 89
all 35820
imp 35821 89
= 149 8095
imp 35823 89
all 35824
imp 35825 89
= 4235 133
imp 35827 89
all 35828
imp 35829 89
= 134 4216
imp 35831 89
all 35832
imp 35833 89
imp 35834 89
imp 35830 35835
imp 35836 89
imp 35837 89
imp 35826 35838
imp 35839 89
imp 35840 89
imp 35822 35841
imp 35842 89
imp 3312 35843
imp 3278 35844
imp 35818 35845
imp 35804 35846
all 35847
all 35848
all 35849
all 35850
imp 35851 89
imp 11636 35852
imp 35853 89
imp 35854 89
imp 11716 35855
imp 35856 89
imp 11854 35857
imp 11798 35858
imp 3971 35859
imp 11794 35860
all 35861
all 35862
all 35863
imp 3149 7048
all 35865
all 35866
imp 35867 3186
imp 35868 89
imp 35869 89
imp 472 35870
imp 35871 89
imp 35872 89
all 35873
imp 35874 89
imp 35875 89
all 35876
imp 35877 89
imp 3201 7048
all 35879
all 35880
imp 35881 3217
imp 35882 89
imp 35883 89
imp 472 35884
imp 35885 89
imp 35886 89
all 35887
imp 35888 89
imp 35889 89
all 35890
imp 35891 89
= 4133 148
imp 35893 89
all 35894
imp 35895 89
= 149 8183
imp 35897 89
all 35898
imp 35899 89
imp 35900 3336
imp 35901 89
imp 35902 89
imp 35896 35903
imp 35904 89
imp 3312 35905
imp 3278 35906
imp 35892 35907
imp 35878 35908
all 35909
all 35910
all 35911
all 35912
imp 35913 89
imp 1882 35914
imp 35915 89
imp 35916 89
imp 3971 35917
imp 35918 89
imp 11920 35919
imp 11870 35920
imp 3967 35921
imp 11866 35922
all 35923
all 35924
all 35925
all 35926
imp 3149 3992
all 35928
all 35929
imp 35930 3186
imp 35931 89
imp 35932 89
imp 472 35933
imp 35934 89
imp 35935 89
all 35936
imp 35937 89
imp 35938 89
all 35939
imp 35940 89
imp 3201 3992
all 35942
all 35943
imp 35944 3217
imp 35945 89
imp 35946 89
imp 472 35947
imp 35948 89
imp 35949 89
all 35950
imp 35951 89
imp 35952 89
all 35953
imp 35954 89
imp 35955 3343
imp 35941 35956
all 35957
all 35958
all 35959
all 35960
imp 35961 89
imp 1882 35962
imp 35963 89
imp 35964 89
imp 3145 35965
imp 35966 89
imp 11937 35967
imp 4725 35968
imp 3619 35969
imp 4730 35970
all 35971
all 35972
all 35973
all 35974
all 35975
imp 3149 8268
all 35977
all 35978
imp 35979 3186
imp 35980 89
imp 35981 89
imp 472 35982
imp 35983 89
imp 35984 89
all 35985
imp 35986 89
imp 35987 89
all 35988
imp 35989 89
imp 3201 8268
all 35991
all 35992
imp 35993 3217
imp 35994 89
imp 35995 89
imp 472 35996
imp 35997 89
imp 35998 89
all 35999
imp 36000 89
imp 36001 89
all 36002
imp 36003 89
imp 36004 3343
imp 35990 36005
all 36006
all 36007
all 36008
all 36009
imp 36010 89
imp 1882 36011
imp 36012 89
imp 36013 89
imp 3145 36014
imp 36015 89
imp 11963 36016
imp 11951 36017
imp 3096 36018
imp 3596 36019
all 36020
all 36021
all 36022
all 36023
all 36024
all 36025
spec 36026 473 3859
spec 35976 305 36027
spec 35927 148 36028
spec 35864 133 36029
spec 35790 17 36030
spec 35706 5 36031
spec 35687 1 36032
mp 3092 36033 12030
mp 3096 36034 3859
mp 3102 36035 3859
mp 3141 36036 3859
intro 36037
mp 11562 36038 12088
intro 36039
mp 3141 36040 12096
intro 36041
mp 11565 36042 12105
mp 3355 3859 36043
intro 36044
imp 35669 34841
imp 35655 36046
all 36047
all 36048
all 36049
all 36050
imp 36051 89
imp 3145 36052
imp 36053 89
imp 36054 89
imp 3096 36055
imp 36056 89
imp 7832 34883
imp 6818 36058
all 36059
all 36060
all 36061
all 36062
imp 36063 89
imp 3096 36064
imp 36065 89
imp 36066 89
imp 11573 36067
imp 36068 89
imp 7835 35522
imp 36070 89
imp 36071 89
imp 472 36072
imp 36073 89
imp 36074 89
all 36075
imp 36076 89
imp 36077 89
all 36078
imp 36079 89
imp 3479 9525
imp 36081 89
imp 36082 89
imp 472 36083
imp 36084 89
imp 36085 89
all 36086
imp 36087 89
imp 36088 89
all 36089
imp 36090 89
imp 4548 35770
imp 36091 36092
imp 36080 36093
imp 35730 36094
all 36095
all 36096
all 36097
all 36098
imp 36099 89
imp 11573 36100
imp 36101 89
imp 36102 89
imp 11636 36103
imp 36104 89
= 3170 4063
imp 36106 89
all 36107
imp 36108 89
+ 4068 473
= 17 36110
imp 36111 89
all 36112
imp 36113 89
imp 36114 89
imp 36109 36115
imp 36116 89
imp 36117 89
imp 6990 36118
imp 36119 89
imp 36120 89
imp 472 36121
imp 36122 89
imp 36123 89
all 36124
imp 36125 89
imp 36126 89
all 36127
imp 36128 89
= 2499 4097
imp 36130 89
all 36131
imp 36132 89
+ 4102 305
= 17 36134
imp 36135 89
all 36136
imp 36137 89
imp 36138 89
imp 36133 36139
imp 36140 89
imp 36141 89
imp 8079 36142
imp 36143 89
imp 36144 89
imp 472 36145
imp 36146 89
imp 36147 89
all 36148
imp 36149 89
imp 36150 89
all 36151
imp 36152 89
imp 3506 35843
imp 4524 36154
imp 36153 36155
imp 36129 36156
all 36157
all 36158
all 36159
all 36160
imp 36161 89
imp 11636 36162
imp 36163 89
imp 36164 89
imp 11716 36165
imp 36166 89
imp 8116 35324
imp 36168 89
imp 36169 89
imp 472 36170
imp 36171 89
imp 36172 89
all 36173
imp 36174 89
imp 36175 89
all 36176
imp 36177 89
imp 35900 8199
imp 36179 89
imp 36180 89
imp 35896 36181
imp 36182 89
imp 8178 36183
imp 4577 36184
imp 8167 36185
imp 36178 36186
all 36187
all 36188
all 36189
all 36190
imp 36191 89
imp 11716 36192
imp 36193 89
imp 36194 89
imp 3971 36195
imp 36196 89
imp 30857 8372
imp 8349 36198
imp 8322 36199
imp 8295 36200
all 36201
all 36202
all 36203
all 36204
imp 36205 89
imp 3967 36206
imp 36207 89
imp 36208 89
imp 3619 36209
imp 36210 89
= 304 3998
imp 36212 89
all 36213
imp 36214 89
+ 4003 148
= 17 36216
imp 36217 89
all 36218
imp 36219 89
imp 36220 89
imp 36215 36221
imp 36222 89
imp 36223 89
imp 4674 36224
imp 36225 89
imp 36226 89
imp 472 36227
imp 36228 89
imp 36229 89
all 36230
imp 36231 89
imp 36232 89
all 36233
imp 36234 89
imp 30926 8472
imp 36235 36236
imp 8444 36237
imp 8417 36238
all 36239
all 36240
all 36241
all 36242
imp 36243 89
imp 3619 36244
imp 36245 89
imp 36246 89
imp 4266 36247
imp 36248 89
imp 4859 5712
all 36250
all 36251
= 2499 4864
imp 36253 89
all 36254
imp 36255 89
+ 4869 305
= 17 36257
imp 36258 89
all 36259
imp 36260 89
imp 36261 89
imp 36256 36262
imp 36263 89
imp 36264 89
imp 36252 36265
imp 36266 89
imp 36267 89
imp 472 36268
imp 36269 89
imp 36270 89
all 36271
imp 36272 89
imp 36273 89
all 36274
imp 36275 89
imp 4779 18272
imp 36277 89
imp 36278 89
imp 472 36279
imp 36280 89
imp 36281 89
all 36282
imp 36283 89
imp 36284 89
all 36285
imp 36286 89
imp 30975 8560
imp 36287 36288
imp 36276 36289
imp 8518 36290
all 36291
all 36292
all 36293
all 36294
imp 36295 89
imp 4266 36296
imp 36297 89
imp 36298 89
imp 7222 36299
imp 36300 89
imp 5057 5949
all 36302
all 36303
= 3170 5062
imp 36305 89
all 36306
imp 36307 89
+ 5067 473
= 17 36309
imp 36310 89
all 36311
imp 36312 89
imp 36313 89
imp 36308 36314
imp 36315 89
imp 36316 89
imp 36304 36317
imp 36318 89
imp 36319 89
imp 472 36320
imp 36321 89
imp 36322 89
all 36323
imp 36324 89
imp 36325 89
all 36326
imp 36327 89
imp 4204 5949
all 36329
all 36330
= 2499 4965
imp 36332 89
all 36333
imp 36334 89
+ 4970 305
= 17 36336
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
imp 36335 36341
imp 36342 89
imp 36343 89
imp 36331 36344
imp 36345 89
imp 36346 89
imp 472 36347
imp 36348 89
imp 36349 89
all 36350
imp 36351 89
imp 36352 89
all 36353
imp 36354 89
imp 4862 18388
imp 36356 89
imp 36357 89
imp 472 36358
imp 36359 89
imp 36360 89
all 36361
imp 36362 89
imp 36363 89
all 36364
imp 36365 89
imp 4803 8636
imp 36366 36367
imp 36355 36368
imp 36328 36369
all 36370
all 36371
all 36372
all 36373
imp 36374 89
imp 7222 36375
imp 36376 89
imp 36377 89
imp 7283 36378
imp 36379 89
imp 5152 6186
all 36381
all 36382
= 3170 5157
imp 36384 89
all 36385
imp 36386 89
+ 5162 473
= 17 36388
imp 36389 89
all 36390
imp 36391 89
imp 36392 89
imp 36387 36393
imp 36394 89
imp 36395 89
imp 36383 36396
imp 36397 89
imp 36398 89
imp 472 36399
imp 36400 89
imp 36401 89
all 36402
imp 36403 89
imp 36404 89
all 36405
imp 36406 89
imp 5057 6186
all 36408
all 36409
= 2499 5062
imp 36411 89
all 36412
imp 36413 89
+ 5067 305
= 17 36415
imp 36416 89
all 36417
imp 36418 89
imp 36419 89
imp 36414 36420
imp 36421 89
imp 36422 89
imp 36410 36423
imp 36424 89
imp 36425 89
imp 472 36426
imp 36427 89
imp 36428 89
all 36429
imp 36430 89
imp 36431 89
all 36432
imp 36433 89
= 304 4965
imp 36435 89
all 36436
imp 36437 89
+ 4970 148
= 17 36439
imp 36440 89
all 36441
imp 36442 89
imp 36443 89
imp 36438 36444
imp 36445 89
imp 36446 89
imp 4963 36447
imp 36448 89
imp 36449 89
imp 472 36450
imp 36451 89
imp 36452 89
all 36453
imp 36454 89
imp 36455 89
all 36456
imp 36457 89
= 8609 133
imp 36459 89
all 36460
imp 36461 89
* 2447 5
= 134 36463
imp 36464 89
all 36465
imp 36466 89
imp 36467 89
imp 36462 36468
imp 36469 89
imp 36470 89
imp 8695 36471
imp 36472 89
imp 36473 89
imp 8690 36474
imp 36475 89
imp 4889 36476
imp 36458 36477
imp 36434 36478
imp 36407 36479
all 36480
all 36481
all 36482
all 36483
imp 36484 89
imp 7283 36485
imp 36486 89
imp 36487 89
imp 7346 36488
imp 36489 89
imp 5245 6392
all 36491
all 36492
= 3170 5250
imp 36494 89
all 36495
imp 36496 89
+ 5255 473
= 17 36498
imp 36499 89
all 36500
imp 36501 89
imp 36502 89
imp 36497 36503
imp 36504 89
imp 36505 89
imp 36493 36506
imp 36507 89
imp 36508 89
imp 472 36509
imp 36510 89
imp 36511 89
all 36512
imp 36513 89
imp 36514 89
all 36515
imp 36516 89
imp 5152 6392
all 36518
all 36519
= 2499 5157
imp 36521 89
all 36522
imp 36523 89
+ 5162 305
= 17 36525
imp 36526 89
all 36527
imp 36528 89
imp 36529 89
imp 36524 36530
imp 36531 89
imp 36532 89
imp 36520 36533
imp 36534 89
imp 36535 89
imp 472 36536
imp 36537 89
imp 36538 89
all 36539
imp 36540 89
imp 36541 89
all 36542
imp 36543 89
= 304 5062
imp 36545 89
all 36546
imp 36547 89
+ 5067 148
= 17 36549
imp 36550 89
all 36551
imp 36552 89
imp 36553 89
imp 36548 36554
imp 36555 89
imp 36556 89
imp 5060 36557
imp 36558 89
imp 36559 89
imp 472 36560
imp 36561 89
imp 36562 89
all 36563
imp 36564 89
imp 36565 89
all 36566
imp 36567 89
= 23092 148
imp 36569 89
all 36570
imp 36571 89
* 2704 17
= 149 36573
imp 36574 89
all 36575
imp 36576 89
= 8686 133
imp 36578 89
all 36579
imp 36580 89
* 2071 5
= 134 36582
imp 36583 89
all 36584
imp 36585 89
imp 36586 89
imp 36581 36587
imp 36588 89
imp 36589 89
imp 36577 36590
imp 36591 89
imp 36592 89
imp 36572 36593
imp 36594 89
imp 4990 36595
imp 36568 36596
imp 36544 36597
imp 36517 36598
all 36599
all 36600
all 36601
all 36602
imp 36603 89
imp 7346 36604
imp 36605 89
imp 36606 89
imp 7403 36607
imp 36608 89
imp 5335 6558
all 36610
all 36611
= 3170 5340
imp 36613 89
all 36614
imp 36615 89
+ 5345 473
= 17 36617
imp 36618 89
all 36619
imp 36620 89
imp 36621 89
imp 36616 36622
imp 36623 89
imp 36624 89
imp 36612 36625
imp 36626 89
imp 36627 89
imp 472 36628
imp 36629 89
imp 36630 89
all 36631
imp 36632 89
imp 36633 89
all 36634
imp 36635 89
imp 5245 6558
all 36637
all 36638
= 2499 5250
imp 36640 89
all 36641
imp 36642 89
+ 5255 305
= 17 36644
imp 36645 89
all 36646
imp 36647 89
imp 36648 89
imp 36643 36649
imp 36650 89
imp 36651 89
imp 36639 36652
imp 36653 89
imp 36654 89
imp 472 36655
imp 36656 89
imp 36657 89
all 36658
imp 36659 89
imp 36660 89
all 36661
imp 36662 89
= 304 5157
imp 36664 89
all 36665
imp 36666 89
+ 5162 148
= 17 36668
imp 36669 89
all 36670
imp 36671 89
imp 36672 89
imp 36667 36673
imp 36674 89
imp 36675 89
imp 5155 36676
imp 36677 89
imp 36678 89
imp 472 36679
imp 36680 89
imp 36681 89
all 36682
imp 36683 89
imp 36684 89
all 36685
imp 36686 89
= 22995 148
imp 36688 89
all 36689
imp 36690 89
* 3150 17
= 149 36692
imp 36693 89
all 36694
imp 36695 89
= 23092 133
imp 36697 89
all 36698
imp 36699 89
* 2704 5
= 134 36701
imp 36702 89
all 36703
imp 36704 89
imp 36705 89
imp 36700 36706
imp 36707 89
imp 36708 89
imp 36696 36709
imp 36710 89
imp 36711 89
imp 36691 36712
imp 36713 89
imp 5087 36714
imp 36687 36715
imp 36663 36716
imp 36636 36717
all 36718
all 36719
all 36720
all 36721
imp 36722 89
imp 7403 36723
imp 36724 89
imp 36725 89
imp 7458 36726
imp 36727 89
imp 3975 6558
all 36729
all 36730
imp 36731 4012
imp 36732 89
imp 36733 89
imp 472 36734
imp 36735 89
imp 36736 89
all 36737
imp 36738 89
imp 36739 89
all 36740
imp 36741 89
imp 4027 6558
all 36743
all 36744
imp 36745 4043
imp 36746 89
imp 36747 89
imp 472 36748
imp 36749 89
imp 36750 89
all 36751
imp 36752 89
imp 36753 89
all 36754
imp 36755 89
imp 36756 4153
imp 36742 36757
all 36758
all 36759
all 36760
all 36761
imp 36762 89
imp 3971 36763
imp 36764 89
imp 36765 89
imp 3967 36766
imp 36767 89
refl 2096
law 36769
subst 21265 2096 2143 3859 36770
= 421 4216
imp 36772 89
all 36773
imp 36774 89
imp 425 36775
imp 3619 36776
spec 656 2076 3859
spec 36777 148 36778
mp 3967 36779 3859
mp 1882 36780 3859
subst 425 2143 2096 36771 36781
mp 7458 3859 36782
refl 2033
law 36784
subst 21181 2033 2144 3859 36785
= 421 8035
imp 36787 89
all 36788
imp 36789 89
imp 425 36790
imp 3967 36791
spec 656 1995 3859
spec 36792 305 36793
mp 3971 36794 3859
mp 3145 36795 3859
subst 425 2144 2033 36786 36796
mp 7403 3859 36797
imp 4776 6702
all 36799
all 36800
imp 36801 4792
imp 36802 89
imp 36803 89
imp 472 36804
imp 36805 89
imp 36806 89
all 36807
imp 36808 89
imp 36809 89
all 36810
imp 36811 89
imp 36812 89
all 36813
imp 661 8893
all 36815
all 36816
imp 36817 679
imp 36818 89
imp 36819 89
imp 472 36820
imp 36821 89
imp 36822 89
all 36823
imp 36824 89
imp 36825 89
all 36826
imp 36827 89
imp 36828 89
all 36829
imp 36830 89
spec 1175 5503 3859
spec 36831 2126 36832
+ 3879 1
= 36834 305
imp 36835 89
all 36836
imp 36837 89
* 3879 133
= 4215 36839
imp 36840 89
all 36841
imp 36842 89
imp 36696 89
imp 36691 36844
imp 36845 89
imp 36846 89
imp 36843 36847
imp 36848 89
imp 36849 89
imp 36838 36850
imp 36851 89
imp 4776 8893
all 36853
all 36854
imp 36855 4792
imp 36856 89
imp 36857 89
imp 472 36858
imp 36859 89
imp 36860 89
all 36861
imp 36862 89
imp 36863 89
all 36864
imp 36865 89
imp 36866 89
all 36867
imp 661 8968
all 36869
all 36870
imp 36871 679
imp 36872 89
imp 36873 89
imp 472 36874
imp 36875 89
imp 36876 89
all 36877
imp 36878 89
imp 36879 89
all 36880
imp 36881 89
imp 36882 89
all 36883
imp 36884 89
spec 1175 5696 3859
spec 36885 2126 36886
+ 4294 1
= 36888 473
imp 36889 89
all 36890
imp 36891 89
* 4294 148
= 4246 36893
imp 36894 89
all 36895
imp 36896 89
imp 36843 89
imp 36838 36898
imp 36899 89
imp 36900 89
imp 36897 36901
imp 36902 89
imp 36903 89
imp 36892 36904
imp 36905 89
imp 4803 89
all 36907
spec 3951 2126 3952
= 12659 479
imp 36910 89
all 36911
imp 36912 89
* 4322 305
= 2147 36914
imp 36915 89
all 36916
imp 36917 89
imp 36897 89
imp 36892 36919
imp 36920 89
imp 36921 89
imp 36918 36922
imp 36923 89
imp 36924 89
imp 36913 36925
imp 36926 89
= 12672 536
imp 36928 89
all 36929
imp 36930 89
* 5290 473
= 4446 36932
imp 36933 89
all 36934
imp 36935 89
imp 36918 89
imp 36913 36937
imp 36938 89
imp 36939 89
imp 36936 36940
imp 36941 89
imp 36942 89
imp 36931 36943
imp 36944 89
imp 4027 9121
all 36946
all 36947
imp 36948 30915
imp 36949 89
imp 36950 89
imp 472 36951
imp 36952 89
imp 36953 89
all 36954
imp 36955 89
imp 36956 89
all 36957
imp 36958 89
imp 36959 89
all 36960
imp 661 9199
all 36962
all 36963
imp 36964 679
imp 36965 89
imp 36966 89
imp 472 36967
imp 36968 89
imp 36969 89
all 36970
imp 36971 89
imp 36972 89
all 36973
imp 36974 89
imp 36975 89
all 36976
imp 36977 89
spec 1175 6376 3859
spec 36978 2076 36979
= 32378 1039
imp 36981 89
all 36982
imp 36983 89
* 5381 479
= 3323 36985
imp 36986 89
all 36987
imp 36988 89
imp 36936 89
imp 36931 36990
imp 36991 89
imp 36992 89
imp 36989 36993
imp 36994 89
imp 36995 89
imp 36984 36996
imp 36997 89
imp 4027 9199
all 36999
all 37000
imp 37001 30915
imp 37002 89
imp 37003 89
imp 472 37004
imp 37005 89
imp 37006 89
all 37007
imp 37008 89
imp 37009 89
all 37010
imp 37011 89
imp 37012 89
all 37013
imp 661 9278
all 37015
all 37016
imp 37017 679
imp 37018 89
imp 37019 89
imp 472 37020
imp 37021 89
imp 37022 89
all 37023
imp 37024 89
imp 37025 89
all 37026
imp 37027 89
imp 37028 89
all 37029
imp 37030 89
spec 1175 6542 3859
spec 37031 2076 37032
= 32391 1995
imp 37034 89
all 37035
imp 37036 89
* 3976 536
= 3313 37038
imp 37039 89
all 37040
imp 37041 89
imp 36989 89
imp 36984 37043
imp 37044 89
imp 37045 89
imp 37042 37046
imp 37047 89
imp 37048 89
imp 37037 37049
imp 37050 89
imp 30926 89
all 37052
spec 3951 2076 3952
+ 5797 1
= 37055 2076
imp 37056 89
all 37057
imp 37058 89
* 5797 1039
= 4176 37060
imp 37061 89
all 37062
imp 37063 89
imp 37042 89
imp 37037 37065
imp 37066 89
imp 37067 89
imp 37064 37068
imp 37069 89
imp 37070 89
imp 37059 37071
imp 37072 89
+ 5503 1
= 37074 1893
imp 37075 89
all 37076
imp 37077 89
* 5503 1995
= 4166 37079
imp 37080 89
all 37081
imp 37082 89
imp 37064 89
imp 37059 37084
imp 37085 89
imp 37086 89
imp 37083 37087
imp 37088 89
imp 37089 89
imp 37078 37090
imp 37091 89
= 36834 536
imp 37093 89
all 37094
imp 37095 89
* 3879 473
= 4446 37097
imp 37098 89
all 37099
imp 37100 89
= 22995 479
imp 37102 89
all 37103
imp 37104 89
* 3150 305
= 2147 37106
imp 37107 89
all 37108
imp 37109 89
imp 37110 89
imp 37105 37111
imp 37112 89
imp 37113 89
imp 37101 37114
imp 37115 89
imp 37116 89
imp 37096 37117
imp 37118 89
= 2076 34437
* 473 133
= 1995 37121
= 1039 1473
= 536 1504
* 3150 3627
= 1 5503
refl 5797
law 37127
subst 37126 5797 37125 3859 37128
= 23841 5
imp 37130 89
all 37131
imp 37132 89
subst 34910 2076 34437 3859 34912
= 36888 1039
imp 37135 89
all 37136
imp 37137 89
= 8445 5
imp 37139 89
all 37140
imp 37141 89
= 23841 3328
imp 37143 89
all 37144
imp 37145 89
imp 37142 37146
imp 37138 37147
= 12659 1995
imp 37149 89
all 37150
imp 37151 89
* 4322 17
+ 37153 1
= 37154 34826
imp 37155 89
all 37156
imp 37157 89
imp 129 37158
imp 37152 37159
all 37160
= 12672 133
imp 37162 89
all 37163
imp 37164 89
* 5290 17
+ 37166 1
= 37167 169
imp 37168 89
all 37169
imp 37170 89
imp 129 37171
imp 37165 37172
all 37173
all 37174
spec 178 3150 3859
spec 37175 479 37176
spec 37161 3627 37177
spec 37148 17 37178
mp 37096 37179 3859
mp 8458 37180 3859
subst 37133 34437 2076 37134 37181
subst 11802 37125 5797 37129 37182
mp 37078 3859 37183
* 5696 2076
= 8 37185
imp 37186 89
all 37187
imp 37188 89
* 1039 148
+ 37190 1
* 5 2076
= 37191 37192
imp 37193 89
all 37194
imp 37195 89
* 23840 5
= 37191 37197
imp 37198 89
all 37199
imp 37200 89
subst 12200 1039 1473 3859 12202
* 536 133
+ 37203 1
* 22876 34439
= 37204 37205
imp 37206 89
all 37207
imp 37208 89
= 37204 37203
imp 37210 89
all 37211
imp 37212 89
= 37191 37190
imp 37214 89
all 37215
imp 37216 89
= 37191 5
imp 37218 89
all 37219
imp 37220 89
imp 37221 37221
imp 37217 37222
* 37125 1473
+ 2144 1
= 37225 17
imp 37226 89
all 37227
imp 37228 89
= 37225 5
imp 37230 89
all 37231
imp 37232 89
imp 129 37233
imp 37229 37234
all 37235
spec 146 34437 3859
spec 37236 34437 37237
spec 37223 37224 37238
= 34437 34437
= 37203 1
imp 37241 37221
spec 131 34437 3859
spec 37242 34437 37243
refl 34437
law 37245
mp 37240 37244 37246
mp 37213 37239 37247
* 37097 8459
+ 37249 1
= 37250 37205
imp 37251 89
all 37252
imp 37253 89
= 37204 37249
imp 37255 89
all 37256
imp 37257 89
* 4294 479
* 37259 8450
= 37191 37260
imp 37261 89
all 37262
imp 37263 89
+ 37260 1
= 37265 5
imp 37266 89
all 37267
imp 37268 89
imp 37269 37221
imp 37264 37270
* 3627 1
* 37106 37272
spec 37236 37273 37237
spec 37271 37224 37274
= 3323 37259
imp 37276 89
all 37277
imp 37278 89
* 37259 5
= 37191 37280
imp 37281 89
all 37282
imp 37283 89
imp 971 37284
imp 37279 37285
= 3313 22079
imp 37287 89
all 37288
imp 37289 89
+ 3318 1
* 22079 5
= 37291 37292
imp 37293 89
all 37294
imp 37295 89
imp 129 37296
imp 37290 37297
all 37298
+ 34817 1
= 37300 169
imp 37301 89
all 37302
imp 37303 89
imp 129 37304
imp 4180 37305
all 37306
all 37307
spec 178 479 3859
spec 37308 37106 37309
spec 37299 17 37310
spec 37286 37272 37311
mp 37101 37312 3859
mp 8463 37313 3859
mp 37258 37275 37314
= 37273 37224
= 37249 1
imp 37317 37269
spec 131 37273 3859
spec 37318 37224 37319
* 3627 3150
* 305 37321
* 1 37322
= 1 37205
= 37205 1
* 37321 35003
* 2033 3879
* 37327 599
= 37328 1
* 1 6822
* 3627 37330
* 5 6884
* 2033 37332
= 37333 1
* 3627 6822
* 1 37335
* 2033 6884
* 5 37337
= 37338 59
= 37337 1
* 305 3627
* 37341 3150
* 473 2033
* 37343 1
* 2033 1
* 473 37345
= 37344 37346
* 34496 1
* 479 59
= 37348 37349
all 37350
spec 86 305 3859
spec 37351 3627 37352
spec 37347 3150 37353
* 3627 305
* 37355 3150
* 2033 473
* 37357 3879
* 1 3879
= 37358 37359
* 1 2033
= 37345 37361
spec 66 3627 3859
spec 37362 305 37363
refl 37356
law 37365
subst 37360 37355 37341 37364 37366
= 1 37358
* 37357 1
* 2033 34487
= 37369 37370
* 8547 1
* 2096 59
= 37372 37373
all 37374
spec 86 3627 3859
spec 37375 305 37376
spec 37371 3150 37377
subst 37368 37356 37335 37378 37366
subst 37340 37356 37342 37367 37379
subst 37340 37342 37322 37354 37380
refl 37336
law 37382
subst 37339 37335 37322 37381 37383
* 1 3627
* 37385 6822
* 2901 1
* 5 37345
= 37387 37388
spec 86 1 3859
spec 85 3627 37390
spec 37389 6822 37391
* 37272 6822
* 8459 6884
* 1 6884
= 37394 37395
spec 37362 1 37363
refl 37393
law 37398
subst 37396 37272 37385 37397 37399
= 1 37394
* 8459 1
* 2033 59
= 37402 37403
spec 37375 1 37376
spec 37404 6822 37405
subst 37401 37393 37331 37406 37399
subst 37334 37393 37386 37400 37407
subst 37334 37386 37336 37392 37408
subst 37334 37336 37323 37384 37409
* 3150 35003
* 3627 37411
* 3879 599
* 2033 37413
= 37414 37345
= 37413 1
* 1 37106
* 5 37097
= 37418 59
* 3879 1
= 37420 37359
spec 66 3150 3859
spec 37421 305 37422
refl 37417
law 37424
subst 37419 37106 6822 37423 37425
* 1 3150
* 37427 305
* 3880 1
* 5 37420
= 37429 37430
spec 85 3150 37390
spec 37431 305 37432
* 3150 1
* 37434 305
* 3879 5
* 37436 473
= 37437 34488
spec 37421 1 37422
refl 37435
law 37440
subst 37438 37434 37427 37439 37441
= 1 37437
* 37436 1
* 3879 59
= 37444 37445
* 4294 5
* 37447 1
* 4294 59
= 37448 37449
all 37450
spec 86 3150 3859
spec 37451 1 37452
spec 37446 305 37453
subst 37443 37435 37411 37454 37441
subst 37416 37435 37428 37442 37455
subst 37416 37428 37417 37433 37456
subst 37416 37417 37330 37426 37457
refl 37412
law 37459
subst 37415 37411 37330 37458 37460
* 37327 1
* 2033 37420
= 37462 37463
spec 37375 3150 37376
spec 37464 35003 37465
subst 37329 37412 37331 37461 37466
subst 37329 37331 37323 37410 37467
* 37321 1473
* 37327 34439
= 37470 37462
spec 34489 1 34490
refl 37469
law 37473
subst 37471 1473 35003 37472 37474
* 1 34439
= 37205 37476
spec 37421 3627 37422
refl 37224
law 37479
subst 37477 37125 37321 37478 37480
subst 37325 37469 37326 37475 37481
subst 37325 37326 37323 37468 37482
subst 37324 37224 37323 37483 37480
* 6822 37385
* 6884 2901
= 37486 1
* 1 37321
* 305 37488
* 5 37327
* 473 37490
= 37491 1
* 35003 37321
* 599 1
* 5 34487
= 37494 37495
spec 85 305 37390
spec 37496 37321 37497
* 1473 37321
* 34439 37327
* 1 37327
= 37500 37501
refl 37499
law 37503
subst 37502 1473 35003 37472 37504
= 1 37500
* 34439 1
* 473 59
= 37507 37508
spec 37351 1 37352
spec 37509 37321 37510
subst 37506 37499 37489 37511 37504
subst 37492 37499 37493 37505 37512
subst 37492 37493 37323 37498 37513
* 3150 37385
* 305 37515
* 3879 2901
* 473 37517
= 37518 34487
= 37517 1
* 1 37125
* 5 22876
= 37522 59
refl 37521
law 37524
subst 37523 37125 37321 37478 37525
* 37427 3627
spec 37431 3627 37432
* 37434 3627
* 37436 2033
= 37530 37361
refl 37529
law 37532
subst 37531 37434 37427 37439 37533
= 1 37530
spec 37446 3627 37453
subst 37535 37529 37515 37536 37533
subst 37520 37529 37527 37534 37537
subst 37520 37527 37521 37528 37538
subst 37520 37521 37488 37526 37539
refl 37516
law 37541
subst 37519 37515 37488 37540 37542
* 6884 1
* 473 37420
= 37544 37545
spec 37351 3150 37352
spec 37546 37385 37547
subst 37487 37516 37489 37543 37548
subst 37487 37489 37323 37514 37549
* 6822 37272
* 6884 8459
= 37552 37544
refl 37551
law 37554
subst 37553 37272 37385 37397 37555
* 1 8459
= 37249 37557
refl 37273
law 37559
subst 37558 37106 6822 37423 37560
subst 37317 37551 37485 37556 37561
subst 37317 37485 37323 37550 37562
subst 37317 37323 37224 37484 37563
mp 37316 37320 37564
mp 37254 37315 37565
mp 37209 37248 37566
subst 37201 1473 1039 37202 37567
subst 37196 37125 5797 37129 37568
subst 37189 34437 2076 37134 37569
mp 37083 3859 37570
subst 22925 3976 22535 3859 22927
= 23778 5
imp 37573 89
all 37574
imp 37575 89
subst 35015 1995 37121 3859 35017
= 8533 5
imp 37578 89
all 37579
imp 37580 89
= 23778 34504
imp 37582 89
all 37583
imp 37584 89
imp 37581 37585
imp 37096 37586
* 4294 17
+ 37588 1
= 37589 3328
imp 37590 89
all 37591
imp 37592 89
imp 129 37593
imp 37138 37594
all 37595
= 12659 133
imp 37597 89
all 37598
imp 37599 89
= 37154 169
imp 37601 89
all 37602
imp 37603 89
imp 129 37604
imp 37600 37605
all 37606
all 37607
spec 178 2704 3859
spec 37608 473 37609
spec 37596 2033 37610
spec 37587 133 37611
mp 37105 37612 3859
mp 8449 37613 3859
subst 37576 37121 1995 37577 37614
subst 11724 22535 3976 37572 37615
mp 37059 3859 37616
= 8 37079
imp 37618 89
all 37619
imp 37620 89
* 536 305
+ 37622 1
* 5 1995
= 37623 37624
imp 37625 89
all 37626
imp 37627 89
* 22549 5
= 37623 37629
imp 37630 89
all 37631
imp 37632 89
subst 12187 536 1504 3859 12189
* 479 148
+ 37635 1
* 22542 18077
= 37636 37637
imp 37638 89
all 37639
imp 37640 89
= 37636 37635
imp 37642 89
all 37643
imp 37644 89
= 37623 37622
imp 37646 89
all 37647
imp 37648 89
= 37623 5
imp 37650 89
all 37651
imp 37652 89
imp 37653 37653
imp 37649 37654
* 22535 1504
* 1039 473
+ 37657 1
= 37658 17
imp 37659 89
all 37660
imp 37661 89
= 37658 5
imp 37663 89
all 37664
imp 37665 89
imp 129 37666
imp 37662 37667
all 37668
spec 146 37121 3859
spec 37669 37121 37670
spec 37655 37656 37671
= 37121 37121
= 37635 1
imp 37674 37653
spec 131 37121 3859
spec 37675 37121 37676
refl 37121
law 37678
mp 37673 37677 37679
mp 37645 37672 37680
* 37106 8450
+ 37682 1
= 37683 37637
imp 37684 89
all 37685
imp 37686 89
= 37636 37682
imp 37688 89
all 37689
imp 37690 89
* 1899 133
* 37097 37692
= 37623 37693
imp 37694 89
all 37695
imp 37696 89
+ 37693 1
= 37698 5
imp 37699 89
all 37700
imp 37701 89
imp 37702 37653
imp 37697 37703
* 2704 148
* 37705 8459
spec 37669 37706 37670
spec 37704 37656 37707
* 37097 5
= 37623 37709
imp 37710 89
all 37711
imp 37712 89
imp 29503 37713
imp 37101 37714
* 1039 17
+ 37716 1
= 37717 37280
imp 37718 89
all 37719
imp 37720 89
imp 129 37721
imp 37279 37722
all 37723
= 37291 169
imp 37725 89
all 37726
imp 37727 89
imp 129 37728
imp 34825 37729
all 37730
all 37731
spec 178 473 3859
spec 37732 37705 37733
spec 37724 133 37734
spec 37715 8459 37735
mp 37110 37736 3859
mp 8454 37737 3859
mp 37691 37708 37738
= 37706 37656
= 37682 1
imp 37741 37702
spec 131 37706 3859
spec 37742 37656 37743
* 2033 2704
* 148 37745
* 5 37746
= 1 37637
= 37637 1
* 5 148
* 37745 37750
* 2096 3150
* 37752 1731
= 37753 1
* 5 4209
* 2033 37755
* 17 6822
* 2096 37757
= 37758 1
* 2033 4209
* 5 37760
* 2096 6822
* 17 37762
= 37763 70
= 37762 1
* 148 2033
* 37766 2704
* 305 2096
* 37768 1
* 305 19948
= 37769 37770
all 37509
spec 86 148 3859
spec 37772 2033 37773
spec 37771 2704 37774
* 2033 148
* 37776 2704
* 2096 305
* 37778 3150
= 37779 37427
* 1 2096
= 19948 37781
spec 66 2033 3859
spec 37782 148 37783
refl 37777
law 37785
subst 37780 37776 37766 37784 37786
= 1 37779
* 37778 1
* 2096 1473
= 37789 37790
* 8623 1
* 1899 59
= 37792 37793
all 37794
spec 86 2033 3859
spec 37795 148 37796
spec 37791 2704 37797
subst 37788 37777 37760 37798 37786
subst 37765 37777 37767 37787 37799
subst 37765 37767 37746 37775 37800
refl 37761
law 37802
subst 37764 37760 37746 37801 37803
* 2901 4209
* 17 2096
* 37806 1
* 17 19948
= 37807 37808
* 169 1
* 133 59
= 37810 37811
all 37812
spec 86 5 3859
spec 37813 2033 37814
spec 37809 4209 37815
* 8459 4209
* 8450 6822
= 37818 37330
spec 37782 5 37783
refl 37817
law 37821
subst 37819 8459 2901 37820 37822
= 1 37818
* 8450 1
* 2096 70
= 37825 37826
spec 37795 5 37796
spec 37827 4209 37828
subst 37824 37817 37756 37829 37822
subst 37759 37817 37805 37823 37830
subst 37759 37805 37761 37816 37831
subst 37759 37761 37747 37804 37832
* 2704 37750
* 2033 37834
* 3150 1731
* 2096 37836
= 37837 19948
= 37836 1
* 5 37705
* 17 37106
= 37841 70
= 37434 37427
spec 66 2704 3859
spec 37843 148 37844
refl 37840
law 37846
subst 37842 37705 4209 37845 37847
* 3797 148
* 4240 1
* 17 37434
= 37850 37851
spec 37813 2704 37814
spec 37852 148 37853
* 36701 148
* 36692 305
= 37856 35003
spec 37843 5 37844
refl 37855
law 37859
subst 37857 36701 3797 37858 37860
= 1 37856
* 36692 1
* 3150 70
= 37863 37864
all 37446
spec 86 2704 3859
spec 37866 5 37867
spec 37865 148 37868
subst 37862 37855 37834 37869 37860
subst 37839 37855 37849 37861 37870
subst 37839 37849 37840 37854 37871
subst 37839 37840 37755 37848 37872
refl 37835
law 37874
subst 37838 37834 37755 37873 37875
* 37752 1
* 2096 37434
= 37877 37878
spec 37795 2704 37796
spec 37879 37750 37880
subst 37754 37835 37756 37876 37881
subst 37754 37756 37747 37833 37882
* 37745 1504
* 37752 18077
= 37885 37877
= 1473 35003
spec 66 148 3859
spec 37887 5 37888
refl 37884
law 37890
subst 37886 1504 37750 37889 37891
* 1 18077
= 37637 37893
spec 37843 2033 37844
refl 37656
law 37896
subst 37894 22535 37745 37895 37897
subst 37749 37884 37751 37892 37898
subst 37749 37751 37747 37883 37899
subst 37748 37656 37747 37900 37897
* 4209 2901
* 6822 37806
= 37903 1
* 5 37745
* 148 37905
* 17 37752
* 305 37907
= 37908 1
* 37750 37745
* 1731 1
* 17 1473
= 37911 37912
spec 37813 148 37814
spec 37913 37745 37914
* 1504 37745
* 18077 37752
* 1 37752
= 37917 37918
refl 37916
law 37920
subst 37919 1504 37750 37889 37921
= 1 37917
* 18077 1
* 305 70
= 37924 37925
spec 37772 5 37773
spec 37926 37745 37927
subst 37923 37916 37906 37928 37921
subst 37909 37916 37910 37922 37929
subst 37909 37910 37747 37915 37930
* 2704 2901
* 148 37932
* 3150 37806
* 305 37934
= 37935 1473
= 37934 1
* 5 22535
* 17 22542
= 37939 70
refl 37938
law 37941
subst 37940 22535 37745 37895 37942
* 3797 2033
spec 37852 2033 37853
* 36701 2033
* 36692 2096
= 37947 37781
refl 37946
law 37949
subst 37948 36701 3797 37858 37950
= 1 37947
spec 37865 2033 37868
subst 37952 37946 37932 37953 37950
subst 37937 37946 37944 37951 37954
subst 37937 37944 37938 37945 37955
subst 37937 37938 37905 37943 37956
refl 37933
law 37958
subst 37936 37932 37905 37957 37959
* 6822 1
* 305 37434
= 37961 37962
spec 37772 2704 37773
spec 37963 2901 37964
subst 37904 37933 37906 37960 37965
subst 37904 37906 37747 37931 37966
* 4209 8459
* 6822 8450
= 37969 37961
refl 37968
law 37971
subst 37970 8459 2901 37820 37972
* 1 8450
= 37682 37974
refl 37706
law 37976
subst 37975 37705 4209 37845 37977
subst 37741 37968 37902 37973 37978
subst 37741 37902 37747 37967 37979
subst 37741 37747 37656 37901 37980
mp 37740 37744 37981
mp 37687 37739 37982
mp 37641 37681 37983
subst 37633 1504 536 37634 37984
subst 37628 22535 3976 37572 37985
subst 37621 37121 1995 37577 37986
mp 37064 37617 37987
intro 37988
mp 37086 37571 37989
intro 37990
mp 37089 37184 37991
intro 37992
intro 37993
+ 3150 2096
= 190 37995
imp 37996 89
all 37997
imp 37998 89
imp 37999 3248
all 38000
all 38001
s 37635
+ 38003 1
s 22881
* 38005 5
s 38006
= 38004 38007
imp 38008 89
all 38009
imp 38010 89
* 1 38007
+ 38012 37635
= 17 38013
imp 38014 89
all 38015
imp 38016 89
imp 38017 89
imp 38011 38018
imp 38019 89
imp 38020 89
imp 38002 38021
imp 38022 89
imp 38023 89
imp 472 38024
imp 38025 89
imp 38026 89
all 38027
imp 38028 89
imp 38029 89
all 38030
imp 38031 89
= 3959 38007
imp 38033 89
all 38034
imp 38035 89
+ 38012 2076
= 17 38037
imp 38038 89
all 38039
imp 38040 89
imp 38041 89
imp 38036 38042
imp 38043 89
imp 38044 89
imp 38002 38045
imp 38046 89
imp 38047 89
imp 472 38048
imp 38049 89
imp 38050 89
all 38051
imp 38052 89
imp 38053 89
all 38054
imp 38055 89
+ 3879 1899
= 190 38057
imp 38058 89
all 38059
imp 38060 89
imp 38061 3248
all 38062
all 38063
s 23057
* 38065 5
s 38066
= 4221 38067
imp 38068 89
all 38069
imp 38070 89
* 1 38067
+ 38072 1893
= 17 38073
imp 38074 89
all 38075
imp 38076 89
imp 38077 89
imp 38071 38078
imp 38079 89
imp 38080 89
imp 38064 38081
imp 38082 89
imp 38083 89
imp 472 38084
imp 38085 89
imp 38086 89
all 38087
imp 38088 89
imp 38089 89
all 38090
imp 38091 89
= 503 38067
imp 38093 89
all 38094
imp 38095 89
+ 38072 133
= 17 38097
imp 38098 89
all 38099
imp 38100 89
imp 38101 89
imp 38096 38102
imp 38103 89
imp 38104 89
imp 38064 38105
imp 38106 89
imp 38107 89
imp 472 38108
imp 38109 89
imp 38110 89
all 38111
imp 38112 89
imp 38113 89
all 38114
imp 38115 89
imp 38116 19922
imp 38092 38117
+ 4294 2447
= 190 38119
imp 38120 89
all 38121
imp 38122 89
imp 38123 3248
all 38124
all 38125
s 37995
* 38127 5
s 38128
= 304 38129
imp 38130 89
all 38131
imp 38132 89
* 1 38129
+ 38134 148
= 17 38135
imp 38136 89
all 38137
imp 38138 89
imp 38139 89
imp 38133 38140
imp 38141 89
imp 38142 89
imp 38126 38143
imp 38144 89
imp 38145 89
imp 472 38146
imp 38147 89
imp 38148 89
all 38149
imp 38150 89
imp 38151 89
all 38152
imp 38153 89
= 503 38129
imp 38155 89
all 38156
imp 38157 89
+ 38134 133
= 17 38159
imp 38160 89
all 38161
imp 38162 89
imp 38163 89
imp 38158 38164
imp 38165 89
imp 38166 89
imp 38126 38167
imp 38168 89
imp 38169 89
imp 472 38170
imp 38171 89
imp 38172 89
all 38173
imp 38174 89
imp 38175 89
all 38176
imp 38177 89
imp 38178 125
imp 38154 38179
all 38180
+ 2096 2126
spec 35188 38182 35189
spec 38181 536 38183
spec 38118 1504 38184
= 4221 16207
imp 38186 89
all 38187
imp 38188 89
+ 16212 1893
= 17 38190
imp 38191 89
all 38192
imp 38193 89
imp 38194 89
imp 38189 38195
imp 38196 89
imp 38197 89
imp 35063 38198
imp 38199 89
imp 38200 89
imp 472 38201
imp 38202 89
imp 38203 89
all 38204
imp 38205 89
imp 38206 89
all 38207
imp 38208 89
subst 38209 4294 38182 3859 3859
mp 38056 38185 38210
s 37203
+ 38212 1
= 38213 38067
imp 38214 89
all 38215
imp 38216 89
+ 38072 37203
= 17 38218
imp 38219 89
all 38220
imp 38221 89
imp 38222 89
imp 38217 38223
imp 38224 89
imp 38225 89
imp 38064 38226
imp 38227 89
imp 38228 89
imp 472 38229
imp 38230 89
imp 38231 89
all 38232
imp 38233 89
imp 38234 89
all 38235
imp 38236 89
imp 4803 38237
+ 4294 473
= 190 38239
imp 38240 89
all 38241
imp 38242 89
imp 38243 3248
all 38244
all 38245
* 1039 133
s 38247
+ 38248 1
+ 3150 148
s 38250
* 38251 5
s 38252
= 38249 38253
imp 38254 89
all 38255
imp 38256 89
* 1 38253
+ 38258 38247
= 17 38259
imp 38260 89
all 38261
imp 38262 89
imp 38263 89
imp 38257 38264
imp 38265 89
imp 38266 89
imp 38246 38267
imp 38268 89
imp 38269 89
imp 472 38270
imp 38271 89
imp 38272 89
all 38273
imp 38274 89
imp 38275 89
all 38276
imp 38277 89
imp 3948 38278
all 38279
= 3097 5157
imp 38281 89
all 38282
imp 38283 89
+ 5162 479
= 17 38285
imp 38286 89
all 38287
imp 38288 89
imp 38289 89
imp 38284 38290
imp 38291 89
imp 38292 89
imp 5155 38293
imp 38294 89
imp 38295 89
imp 472 38296
imp 38297 89
imp 38298 89
all 38299
imp 38300 89
imp 38301 89
all 38302
imp 38303 89
+ 4322 473
= 190 38305
imp 38306 89
all 38307
imp 38308 89
imp 38309 3248
all 38310
all 38311
+ 3879 148
s 38313
* 38314 5
s 38315
= 1217 38316
imp 38317 89
all 38318
imp 38319 89
* 1 38316
+ 38321 1215
= 17 38322
imp 38323 89
all 38324
imp 38325 89
imp 38326 89
imp 38320 38327
imp 38328 89
imp 38329 89
imp 38312 38330
imp 38331 89
imp 38332 89
imp 472 38333
imp 38334 89
imp 38335 89
all 38336
imp 38337 89
imp 38338 89
all 38339
imp 38340 89
imp 3948 38341
all 38342
all 38343
imp 5275 38344
imp 1211 3248
all 38346
all 38347
imp 38348 1235
imp 38349 89
imp 38350 89
imp 472 38351
imp 38352 89
imp 38353 89
all 38354
imp 38355 89
imp 38356 89
all 38357
imp 38358 89
imp 3948 38359
all 38360
all 38361
imp 3948 38362
all 38363
spec 1252 456 3859
spec 38364 2096 38365
spec 38345 148 38366
mp 38304 38367 3859
spec 38280 2126 38368
spec 38238 5 38369
mp 36235 38370 3859
mp 38032 38211 38371
mp 37124 37994 38372
intro 38373
+ 3879 2033
= 190 38375
imp 38376 89
all 38377
imp 38378 89
imp 38379 3248
all 38380
all 38381
s 22879
* 38383 5
s 38384
= 38213 38385
imp 38386 89
all 38387
imp 38388 89
* 1 38385
+ 38390 37203
= 17 38391
imp 38392 89
all 38393
imp 38394 89
imp 38395 89
imp 38389 38396
imp 38397 89
imp 38398 89
imp 38382 38399
imp 38400 89
imp 38401 89
imp 472 38402
imp 38403 89
imp 38404 89
all 38405
imp 38406 89
imp 38407 89
all 38408
imp 38409 89
= 4221 38385
imp 38411 89
all 38412
imp 38413 89
+ 38390 1893
= 17 38415
imp 38416 89
all 38417
imp 38418 89
imp 38419 89
imp 38414 38420
imp 38421 89
imp 38422 89
imp 38382 38423
imp 38424 89
imp 38425 89
imp 472 38426
imp 38427 89
imp 38428 89
all 38429
imp 38430 89
imp 38431 89
all 38432
imp 38433 89
+ 4294 2096
= 190 38435
imp 38436 89
all 38437
imp 38438 89
imp 38439 3248
all 38440
all 38441
s 22950
* 38443 5
s 38444
= 4252 38445
imp 38446 89
all 38447
imp 38448 89
* 1 38445
+ 38450 2126
= 17 38451
imp 38452 89
all 38453
imp 38454 89
imp 38455 89
imp 38449 38456
imp 38457 89
imp 38458 89
imp 38442 38459
imp 38460 89
imp 38461 89
imp 472 38462
imp 38463 89
imp 38464 89
all 38465
imp 38466 89
imp 38467 89
all 38468
imp 38469 89
= 503 38445
imp 38471 89
all 38472
imp 38473 89
+ 38450 133
= 17 38475
imp 38476 89
all 38477
imp 38478 89
imp 38479 89
imp 38474 38480
imp 38481 89
imp 38482 89
imp 38442 38483
imp 38484 89
imp 38485 89
imp 472 38486
imp 38487 89
imp 38488 89
all 38489
imp 38490 89
imp 38491 89
all 38492
imp 38493 89
imp 38494 20418
imp 38470 38495
+ 4322 1899
= 190 38497
imp 38498 89
all 38499
imp 38500 89
imp 38501 3248
all 38502
all 38503
s 38375
* 38505 5
s 38506
= 304 38507
imp 38508 89
all 38509
imp 38510 89
* 1 38507
+ 38512 148
= 17 38513
imp 38514 89
all 38515
imp 38516 89
imp 38517 89
imp 38511 38518
imp 38519 89
imp 38520 89
imp 38504 38521
imp 38522 89
imp 38523 89
imp 472 38524
imp 38525 89
imp 38526 89
all 38527
imp 38528 89
imp 38529 89
all 38530
imp 38531 89
= 503 38507
imp 38533 89
all 38534
imp 38535 89
+ 38512 133
= 17 38537
imp 38538 89
all 38539
imp 38540 89
imp 38541 89
imp 38536 38542
imp 38543 89
imp 38544 89
imp 38504 38545
imp 38546 89
imp 38547 89
imp 472 38548
imp 38549 89
imp 38550 89
all 38551
imp 38552 89
imp 38553 89
all 38554
imp 38555 89
imp 38556 125
imp 38532 38557
all 38558
+ 1899 1893
spec 35188 38560 35189
spec 38559 1039 38561
spec 38496 1473 38562
= 4252 16207
imp 38564 89
all 38565
imp 38566 89
+ 16212 2126
= 17 38568
imp 38569 89
all 38570
imp 38571 89
imp 38572 89
imp 38567 38573
imp 38574 89
imp 38575 89
imp 35063 38576
imp 38577 89
imp 38578 89
imp 472 38579
imp 38580 89
imp 38581 89
all 38582
imp 38583 89
imp 38584 89
all 38585
imp 38586 89
subst 38587 4322 38560 3859 3859
mp 38434 38563 38588
= 38249 38445
imp 38590 89
all 38591
imp 38592 89
+ 38450 38247
= 17 38594
imp 38595 89
all 38596
imp 38597 89
imp 38598 89
imp 38593 38599
imp 38600 89
imp 38601 89
imp 38442 38602
imp 38603 89
imp 38604 89
imp 472 38605
imp 38606 89
imp 38607 89
all 38608
imp 38609 89
imp 38610 89
all 38611
imp 38612 89
imp 30975 38613
* 1995 133
s 38615
+ 38616 1
= 38617 38316
imp 38618 89
all 38619
imp 38620 89
+ 38321 38615
= 17 38622
imp 38623 89
all 38624
imp 38625 89
imp 38626 89
imp 38621 38627
imp 38628 89
imp 38629 89
imp 38312 38630
imp 38631 89
imp 38632 89
imp 472 38633
imp 38634 89
imp 38635 89
all 38636
imp 38637 89
imp 38638 89
all 38639
imp 38640 89
imp 3948 38641
all 38642
= 3088 5250
imp 38644 89
all 38645
imp 38646 89
+ 5255 536
= 17 38648
imp 38649 89
all 38650
imp 38651 89
imp 38652 89
imp 38647 38653
imp 38654 89
imp 38655 89
imp 5248 38656
imp 38657 89
imp 38658 89
imp 472 38659
imp 38660 89
imp 38661 89
all 38662
imp 38663 89
imp 38664 89
all 38665
imp 38666 89
+ 5290 473
= 190 38668
imp 38669 89
all 38670
imp 38671 89
imp 38672 3248
all 38673
all 38674
+ 4294 148
s 38676
* 38677 5
s 38678
= 1217 38679
imp 38680 89
all 38681
imp 38682 89
* 1 38679
+ 38684 1215
= 17 38685
imp 38686 89
all 38687
imp 38688 89
imp 38689 89
imp 38683 38690
imp 38691 89
imp 38692 89
imp 38675 38693
imp 38694 89
imp 38695 89
imp 472 38696
imp 38697 89
imp 38698 89
all 38699
imp 38700 89
imp 38701 89
all 38702
imp 38703 89
imp 3948 38704
all 38705
all 38706
imp 5365 38707
spec 38364 1899 38365
spec 38708 305 38709
mp 38667 38710 3859
spec 38643 1893 38711
spec 38614 1 38712
mp 30926 38713 3859
mp 38410 38589 38714
mp 37123 38374 38715
intro 38716
imp 38123 16126
all 38718
all 38719
s 37657
+ 38721 1
= 38722 38129
imp 38723 89
all 38724
imp 38725 89
+ 38134 37657
= 17 38727
imp 38728 89
all 38729
imp 38730 89
imp 38731 89
imp 38726 38732
imp 38733 89
imp 38734 89
imp 38720 38735
imp 38736 89
imp 38737 89
imp 472 38738
imp 38739 89
imp 38740 89
all 38741
imp 38742 89
imp 38743 89
all 38744
imp 38745 89
= 4252 38129
imp 38747 89
all 38748
imp 38749 89
+ 38134 2126
= 17 38751
imp 38752 89
all 38753
imp 38754 89
imp 38755 89
imp 38750 38756
imp 38757 89
imp 38758 89
imp 38720 38759
imp 38760 89
imp 38761 89
imp 472 38762
imp 38763 89
imp 38764 89
all 38765
imp 38766 89
imp 38767 89
all 38768
imp 38769 89
+ 4322 2071
= 190 38771
imp 38772 89
all 38773
imp 38774 89
* 5 15515
s 38776
+ 38777 1
= 38778 485
imp 38779 89
all 38780
imp 38781 89
+ 490 38776
= 148 38783
imp 38784 89
all 38785
imp 38786 89
imp 38787 89
imp 38782 38788
imp 38789 89
imp 372 38790
imp 38775 38791
all 38792
all 38793
s 38057
* 38795 5
s 38796
= 4282 38797
imp 38798 89
all 38799
imp 38800 89
* 1 38797
+ 38802 2074
= 17 38803
imp 38804 89
all 38805
imp 38806 89
imp 38807 89
imp 38801 38808
imp 38809 89
imp 38810 89
imp 38794 38811
imp 38812 89
imp 38813 89
imp 472 38814
imp 38815 89
imp 38816 89
all 38817
imp 38818 89
imp 38819 89
all 38820
imp 38821 89
= 503 38797
imp 38823 89
all 38824
imp 38825 89
+ 38802 133
= 17 38827
imp 38828 89
all 38829
imp 38830 89
imp 38831 89
imp 38826 38832
imp 38833 89
imp 38834 89
imp 38794 38835
imp 38836 89
imp 38837 89
imp 472 38838
imp 38839 89
imp 38840 89
all 38841
imp 38842 89
imp 38843 89
all 38844
imp 38845 89
= 2076 1
imp 38846 38847
imp 38822 38848
+ 5290 2704
= 190 38850
imp 38851 89
all 38852
imp 38853 89
* 5 15735
s 38855
+ 38856 1
= 38857 485
imp 38858 89
all 38859
imp 38860 89
+ 490 38855
= 148 38862
imp 38863 89
all 38864
imp 38865 89
imp 38866 89
imp 38861 38867
imp 38868 89
imp 372 38869
imp 38854 38870
all 38871
all 38872
s 38119
* 38874 5
s 38875
= 304 38876
imp 38877 89
all 38878
imp 38879 89
* 1 38876
+ 38881 148
= 17 38882
imp 38883 89
all 38884
imp 38885 89
imp 38886 89
imp 38880 38887
imp 38888 89
imp 38889 89
imp 38873 38890
imp 38891 89
imp 38892 89
imp 472 38893
imp 38894 89
imp 38895 89
all 38896
imp 38897 89
imp 38898 89
all 38899
imp 38900 89
= 503 38876
imp 38902 89
all 38903
imp 38904 89
+ 38881 133
= 17 38906
imp 38907 89
all 38908
imp 38909 89
imp 38910 89
imp 38905 38911
imp 38912 89
imp 38913 89
imp 38873 38914
imp 38915 89
imp 38916 89
imp 472 38917
imp 38918 89
imp 38919 89
all 38920
imp 38921 89
imp 38922 89
all 38923
imp 38924 89
imp 38925 125
imp 38901 38926
all 38927
* 5 15931
s 38929
+ 38930 1
= 38931 485
imp 38932 89
all 38933
imp 38934 89
+ 490 38929
= 148 38936
imp 38937 89
all 38938
imp 38939 89
imp 38940 89
imp 38935 38941
imp 38942 89
imp 372 38943
imp 535 38944
all 38945
all 38946
imp 38947 708
imp 38948 89
imp 38949 89
imp 472 38950
imp 38951 89
imp 38952 89
all 38953
imp 38954 89
imp 38955 89
all 38956
imp 38957 89
imp 38947 571
imp 38959 89
imp 38960 89
imp 472 38961
imp 38962 89
imp 38963 89
all 38964
imp 38965 89
imp 38966 89
all 38967
imp 38968 89
imp 38969 125
imp 38958 38970
all 38971
all 38972
+ 2447 2094
spec 724 8952 3859
spec 38973 38974 38975
spec 38928 1995 38976
spec 38849 37121 38977
imp 923 38791
all 38979
all 38980
= 4282 16207
imp 38982 89
all 38983
imp 38984 89
+ 16212 2074
= 17 38986
imp 38987 89
all 38988
imp 38989 89
imp 38990 89
imp 38985 38991
imp 38992 89
imp 38993 89
imp 38981 38994
imp 38995 89
imp 38996 89
imp 472 38997
imp 38998 89
imp 38999 89
all 39000
imp 39001 89
imp 39002 89
all 39003
imp 39004 89
subst 39005 5290 38974 3859 3859
mp 38770 38978 39006
imp 4859 16126
all 39008
all 39009
imp 39010 8406
imp 39011 89
imp 39012 89
imp 472 39013
imp 39014 89
imp 39015 89
all 39016
imp 39017 89
imp 39018 89
all 39019
imp 39020 89
imp 4204 38791
all 39022
all 39023
imp 39024 4979
imp 39025 89
imp 39026 89
imp 472 39027
imp 39028 89
imp 39029 89
all 39030
imp 39031 89
imp 39032 89
all 39033
imp 39034 89
= 38617 38797
imp 39036 89
all 39037
imp 39038 89
+ 38802 38615
= 17 39040
imp 39041 89
all 39042
imp 39043 89
imp 39044 89
imp 39039 39045
imp 39046 89
imp 39047 89
imp 38794 39048
imp 39049 89
imp 39050 89
imp 472 39051
imp 39052 89
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
all 39057
imp 39058 89
imp 39035 39059
imp 661 38870
all 39061
all 39062
imp 39063 679
imp 39064 89
imp 39065 89
imp 472 39066
imp 39067 89
imp 39068 89
all 39069
imp 39070 89
imp 39071 89
all 39072
imp 39073 89
imp 38672 38870
all 39075
all 39076
* 2076 133
s 39078
+ 39079 1
= 39080 38679
imp 39081 89
all 39082
imp 39083 89
+ 38684 39078
= 17 39085
imp 39086 89
all 39087
imp 39088 89
imp 39089 89
imp 39084 39090
imp 39091 89
imp 39092 89
imp 39077 39093
imp 39094 89
imp 39095 89
imp 472 39096
imp 39097 89
imp 39098 89
all 39099
imp 39100 89
imp 39101 89
all 39102
imp 39103 89
imp 39074 39104
all 39105
imp 5335 16126
all 39107
all 39108
= 3410 5340
imp 39110 89
all 39111
imp 39112 89
+ 5345 1039
= 17 39114
imp 39115 89
all 39116
imp 39117 89
imp 39118 89
imp 39113 39119
imp 39120 89
imp 39121 89
imp 39109 39122
imp 39123 89
imp 39124 89
imp 472 39125
imp 39126 89
imp 39127 89
all 39128
imp 39129 89
imp 39130 89
all 39131
imp 39132 89
imp 5413 38791
all 39134
all 39135
imp 39136 5432
imp 39137 89
imp 39138 89
imp 472 39139
imp 39140 89
imp 39141 89
all 39142
imp 39143 89
imp 39144 89
all 39145
imp 39146 89
imp 661 38944
all 39148
all 39149
imp 39150 679
imp 39151 89
imp 39152 89
imp 472 39153
imp 39154 89
imp 39155 89
all 39156
imp 39157 89
imp 39158 89
all 39159
imp 39160 89
+ 5381 473
= 190 39162
imp 39163 89
all 39164
imp 39165 89
imp 39166 38944
all 39167
all 39168
+ 4322 148
s 39170
* 39171 5
s 39172
= 1217 39173
imp 39174 89
all 39175
imp 39176 89
* 1 39173
+ 39178 1215
= 17 39179
imp 39180 89
all 39181
imp 39182 89
imp 39183 89
imp 39177 39184
imp 39185 89
imp 39186 89
imp 39169 39187
imp 39188 89
imp 39189 89
imp 472 39190
imp 39191 89
imp 39192 89
all 39193
imp 39194 89
imp 39195 89
all 39196
imp 39197 89
imp 39161 39198
all 39199
all 39200
imp 39147 39201
* 5 16076
s 39203
+ 39204 1
= 39205 485
imp 39206 89
all 39207
imp 39208 89
+ 490 39203
= 148 39210
imp 39211 89
all 39212
imp 39213 89
imp 39214 89
imp 39209 39215
imp 39216 89
imp 372 39217
imp 661 39218
all 39219
all 39220
imp 39221 679
imp 39222 89
imp 39223 89
imp 472 39224
imp 39225 89
imp 39226 89
all 39227
imp 39228 89
imp 39229 89
all 39230
imp 39231 89
imp 1211 39218
all 39233
all 39234
imp 39235 1235
imp 39236 89
imp 39237 89
imp 472 39238
imp 39239 89
imp 39240 89
all 39241
imp 39242 89
imp 39243 89
all 39244
imp 39245 89
imp 39232 39246
all 39247
all 39248
imp 39074 39249
all 39250
spec 1252 8952 3859
spec 39251 2447 39252
spec 39202 473 39253
mp 39133 39254 3859
spec 39106 2094 39255
spec 39060 133 39256
mp 39021 39257 3859
mp 38746 39007 39258
mp 37122 38717 39259
intro 39260
imp 38501 16126
all 39262
all 39263
s 2144
+ 39265 1
= 39266 38507
imp 39267 89
all 39268
imp 39269 89
+ 38512 2144
= 17 39271
imp 39272 89
all 39273
imp 39274 89
imp 39275 89
imp 39270 39276
imp 39277 89
imp 39278 89
imp 39264 39279
imp 39280 89
imp 39281 89
imp 472 39282
imp 39283 89
imp 39284 89
all 39285
imp 39286 89
imp 39287 89
all 39288
imp 39289 89
= 4282 38507
imp 39291 89
all 39292
imp 39293 89
+ 38512 2074
= 17 39295
imp 39296 89
all 39297
imp 39298 89
imp 39299 89
imp 39294 39300
imp 39301 89
imp 39302 89
imp 39264 39303
imp 39304 89
imp 39305 89
imp 472 39306
imp 39307 89
imp 39308 89
all 39309
imp 39310 89
imp 39311 89
all 39312
imp 39313 89
+ 5290 2447
= 190 39315
imp 39316 89
all 39317
imp 39318 89
imp 39319 38791
all 39320
all 39321
s 38435
* 39323 5
s 39324
= 3591 39325
imp 39326 89
all 39327
imp 39328 89
* 1 39325
+ 39330 2094
= 17 39331
imp 39332 89
all 39333
imp 39334 89
imp 39335 89
imp 39329 39336
imp 39337 89
imp 39338 89
imp 39322 39339
imp 39340 89
imp 39341 89
imp 472 39342
imp 39343 89
imp 39344 89
all 39345
imp 39346 89
imp 39347 89
all 39348
imp 39349 89
= 503 39325
imp 39351 89
all 39352
imp 39353 89
+ 39330 133
= 17 39355
imp 39356 89
all 39357
imp 39358 89
imp 39359 89
imp 39354 39360
imp 39361 89
imp 39362 89
imp 39322 39363
imp 39364 89
imp 39365 89
imp 472 39366
imp 39367 89
imp 39368 89
all 39369
imp 39370 89
imp 39371 89
all 39372
imp 39373 89
= 1893 1
imp 39374 39375
imp 39350 39376
+ 5381 2071
= 190 39378
imp 39379 89
all 39380
imp 39381 89
imp 39382 38870
all 39383
all 39384
s 38497
* 39386 5
s 39387
= 304 39388
imp 39389 89
all 39390
imp 39391 89
* 1 39388
+ 39393 148
= 17 39394
imp 39395 89
all 39396
imp 39397 89
imp 39398 89
imp 39392 39399
imp 39400 89
imp 39401 89
imp 39385 39402
imp 39403 89
imp 39404 89
imp 472 39405
imp 39406 89
imp 39407 89
all 39408
imp 39409 89
imp 39410 89
all 39411
imp 39412 89
= 503 39388
imp 39414 89
all 39415
imp 39416 89
+ 39393 133
= 17 39418
imp 39419 89
all 39420
imp 39421 89
imp 39422 89
imp 39417 39423
imp 39424 89
imp 39425 89
imp 39385 39426
imp 39427 89
imp 39428 89
imp 472 39429
imp 39430 89
imp 39431 89
all 39432
imp 39433 89
imp 39434 89
all 39435
imp 39436 89
imp 39437 125
imp 39413 39438
all 39439
spec 38973 23611 38975
spec 39440 2076 39441
spec 39377 34437 39442
= 3591 16207
imp 39444 89
all 39445
imp 39446 89
+ 16212 2094
= 17 39448
imp 39449 89
all 39450
imp 39451 89
imp 39452 89
imp 39447 39453
imp 39454 89
imp 39455 89
imp 38981 39456
imp 39457 89
imp 39458 89
imp 472 39459
imp 39460 89
imp 39461 89
all 39462
imp 39463 89
imp 39464 89
all 39465
imp 39466 89
subst 39467 5381 23611 3859 3859
mp 39314 39443 39468
imp 4776 16126
all 39470
all 39471
imp 39472 8433
imp 39473 89
imp 39474 89
imp 472 39475
imp 39476 89
imp 39477 89
all 39478
imp 39479 89
imp 39480 89
all 39481
imp 39482 89
imp 4859 38791
all 39484
all 39485
imp 39486 4878
imp 39487 89
imp 39488 89
imp 472 39489
imp 39490 89
imp 39491 89
all 39492
imp 39493 89
imp 39494 89
all 39495
imp 39496 89
= 39080 39325
imp 39498 89
all 39499
imp 39500 89
+ 39330 39078
= 17 39502
imp 39503 89
all 39504
imp 39505 89
imp 39506 89
imp 39501 39507
imp 39508 89
imp 39509 89
imp 39322 39510
imp 39511 89
imp 39512 89
imp 472 39513
imp 39514 89
imp 39515 89
all 39516
imp 39517 89
imp 39518 89
all 39519
imp 39520 89
imp 39497 39521
imp 39166 38870
all 39523
all 39524
* 1893 133
s 39526
+ 39527 1
= 39528 39173
imp 39529 89
all 39530
imp 39531 89
+ 39178 39526
= 17 39533
imp 39534 89
all 39535
imp 39536 89
imp 39537 89
imp 39532 39538
imp 39539 89
imp 39540 89
imp 39525 39541
imp 39542 89
imp 39543 89
imp 472 39544
imp 39545 89
imp 39546 89
all 39547
imp 39548 89
imp 39549 89
all 39550
imp 39551 89
imp 39074 39552
all 39553
imp 5413 16126
all 39555
all 39556
= 3954 5418
imp 39558 89
all 39559
imp 39560 89
+ 5423 1995
= 17 39562
imp 39563 89
all 39564
imp 39565 89
imp 39566 89
imp 39561 39567
imp 39568 89
imp 39569 89
imp 39557 39570
imp 39571 89
imp 39572 89
imp 472 39573
imp 39574 89
imp 39575 89
all 39576
imp 39577 89
imp 39578 89
all 39579
imp 39580 89
imp 31434 38791
all 39582
all 39583
= 503 14309
imp 39585 89
all 39586
imp 39587 89
+ 14314 133
= 17 39589
imp 39590 89
all 39591
imp 39592 89
imp 39593 89
imp 39588 39594
imp 39595 89
imp 39596 89
imp 39584 39597
imp 39598 89
imp 39599 89
imp 472 39600
imp 39601 89
imp 39602 89
all 39603
imp 39604 89
imp 39605 89
all 39606
imp 39607 89
+ 3976 473
= 190 39609
imp 39610 89
all 39611
imp 39612 89
imp 39613 38944
all 39614
all 39615
+ 5290 148
s 39617
* 39618 5
s 39619
= 1217 39620
imp 39621 89
all 39622
imp 39623 89
* 1 39620
+ 39625 1215
= 17 39626
imp 39627 89
all 39628
imp 39629 89
imp 39630 89
imp 39624 39631
imp 39632 89
imp 39633 89
imp 39616 39634
imp 39635 89
imp 39636 89
imp 472 39637
imp 39638 89
imp 39639 89
all 39640
imp 39641 89
imp 39642 89
all 39643
imp 39644 89
imp 39161 39645
all 39646
all 39647
imp 39608 39648
spec 39251 2071 39252
spec 39649 479 39650
mp 39581 39651 3859
spec 39554 2074 39652
spec 39522 17 39653
mp 39483 39654 3859
mp 39290 39469 39655
mp 37120 39261 39656
intro 39657
mp 8463 3859 3859
intro 39659
intro 39660
mp 8465 3859 39661
intro 39662
dne 39663
mp 8463 39658 39664
intro 39665
mp 8458 3859 3859
intro 39667
intro 39668
mp 8465 3859 39669
intro 39670
dne 39671
mp 8458 39666 39672
intro 39673
mp 8466 3859 3859
intro 39675
intro 39676
mp 8468 3859 39677
intro 39678
dne 39679
mp 8466 39674 39680
intro 39681
mp 8454 3859 3859
intro 39683
intro 39684
mp 8468 3859 39685
intro 39686
dne 39687
mp 8454 39682 39688
intro 39689
mp 8469 3859 3859
intro 39691
intro 39692
mp 8471 3859 39693
intro 39694
dne 39695
mp 8469 39690 39696
intro 39697
mp 8449 3859 3859
intro 39699
intro 39700
mp 8471 3859 39701
intro 39702
dne 39703
mp 8449 39698 39704
intro 39705
= 3097 4965
imp 39707 89
all 39708
imp 39709 89
+ 4970 479
= 17 39711
imp 39712 89
all 39713
imp 39714 89
imp 39715 89
imp 39710 39716
imp 39717 89
imp 39718 89
imp 39024 39719
imp 39720 89
imp 39721 89
imp 472 39722
imp 39723 89
imp 39724 89
all 39725
imp 39726 89
imp 39727 89
all 39728
imp 39729 89
imp 39486 8406
imp 39731 89
imp 39732 89
imp 472 39733
imp 39734 89
imp 39735 89
all 39736
imp 39737 89
imp 39738 89
all 39739
imp 39740 89
imp 4779 8433
imp 39742 89
imp 39743 89
imp 472 39744
imp 39745 89
imp 39746 89
all 39747
imp 39748 89
imp 39749 89
all 39750
imp 39751 89
= 8533 305
imp 39753 89
all 39754
imp 39755 89
= 4215 37692
imp 39757 89
all 39758
imp 39759 89
= 149 8547
imp 39761 89
all 39762
imp 39763 89
imp 39764 89
imp 8449 39765
imp 39766 89
imp 39767 89
imp 39760 39768
imp 39769 89
imp 39770 89
imp 39756 39771
imp 39772 89
imp 30975 39773
imp 39752 39774
imp 39741 39775
imp 39730 39776
imp 5057 38870
all 39778
all 39779
= 3088 5062
imp 39781 89
all 39782
imp 39783 89
+ 5067 536
= 17 39785
imp 39786 89
all 39787
imp 39788 89
imp 39789 89
imp 39784 39790
imp 39791 89
imp 39792 89
imp 39780 39793
imp 39794 89
imp 39795 89
imp 472 39796
imp 39797 89
imp 39798 89
all 39799
imp 39800 89
imp 39801 89
all 39802
imp 39803 89
imp 4204 38870
all 39805
all 39806
imp 39807 39719
imp 39808 89
imp 39809 89
imp 472 39810
imp 39811 89
imp 39812 89
all 39813
imp 39814 89
imp 39815 89
all 39816
imp 39817 89
= 8609 473
imp 39819 89
all 39820
imp 39821 89
= 4246 8614
imp 39823 89
all 39824
imp 39825 89
= 4215 8623
imp 39827 89
all 39828
imp 39829 89
imp 39830 89
imp 39756 39831
imp 39832 89
imp 39833 89
imp 39826 39834
imp 39835 89
imp 39836 89
imp 39822 39837
imp 39838 89
imp 4803 39839
imp 36366 39840
imp 39818 39841
imp 39804 39842
all 39843
imp 5152 38944
all 39845
all 39846
= 3410 5157
imp 39848 89
all 39849
imp 39850 89
+ 5162 1039
= 17 39852
imp 39853 89
all 39854
imp 39855 89
imp 39856 89
imp 39851 39857
imp 39858 89
imp 39859 89
imp 39847 39860
imp 39861 89
imp 39862 89
imp 472 39863
imp 39864 89
imp 39865 89
all 39866
imp 39867 89
imp 39868 89
all 39869
imp 39870 89
imp 5057 38944
all 39872
all 39873
imp 39874 36423
imp 39875 89
imp 39876 89
imp 472 39877
imp 39878 89
imp 39879 89
all 39880
imp 39881 89
imp 39882 89
all 39883
imp 39884 89
= 8686 479
imp 39886 89
all 39887
imp 39888 89
= 2147 8691
imp 39890 89
all 39891
imp 39892 89
imp 39893 36471
imp 39894 89
imp 39895 89
imp 39889 39896
imp 39897 89
imp 4889 39898
imp 36458 39899
imp 39885 39900
imp 39871 39901
all 39902
all 39903
imp 5245 39218
all 39905
all 39906
imp 39907 36506
imp 39908 89
imp 39909 89
imp 472 39910
imp 39911 89
imp 39912 89
all 39913
imp 39914 89
imp 39915 89
all 39916
imp 39917 89
imp 5152 39218
all 39919
all 39920
imp 39921 36533
imp 39922 89
imp 39923 89
imp 472 39924
imp 39925 89
imp 39926 89
all 39927
imp 39928 89
imp 39929 89
all 39930
imp 39931 89
imp 39932 36597
imp 39918 39933
all 39934
all 39935
all 39936
spec 39937 133 3859
spec 39904 17 39938
spec 39844 5 39939
spec 39777 1 39940
mp 39021 39941 3859
mp 39483 39942 3859
mp 36235 39943 3859
mp 30926 39944 3859
mp 8472 39706 39945
intro 39946
mp 37110 3859 3859
intro 39948
intro 39949
mp 37112 3859 39950
intro 39951
dne 39952
mp 37110 39947 39953
intro 39954
mp 37105 3859 3859
intro 39956
intro 39957
mp 37112 3859 39958
intro 39959
dne 39960
mp 37105 39955 39961
intro 39962
mp 37113 3859 3859
intro 39964
intro 39965
mp 37115 3859 39966
intro 39967
dne 39968
mp 37113 39963 39969
intro 39970
mp 37101 3859 3859
intro 39972
intro 39973
mp 37115 3859 39974
intro 39975
dne 39976
mp 37101 39971 39977
intro 39978
mp 37116 3859 3859
intro 39980
intro 39981
mp 37118 3859 39982
intro 39983
dne 39984
mp 37116 39979 39985
intro 39986
mp 37096 3859 3859
intro 39988
intro 39989
mp 37118 3859 39990
intro 39991
dne 39992
mp 37096 39987 39993
intro 39994
= 3959 14309
imp 39996 89
all 39997
imp 39998 89
+ 14314 2076
= 17 40000
imp 40001 89
all 40002
imp 40003 89
imp 40004 89
imp 39999 40005
imp 40006 89
imp 40007 89
imp 39584 40008
imp 40009 89
imp 40010 89
imp 472 40011
imp 40012 89
imp 40013 89
all 40014
imp 40015 89
imp 40016 89
all 40017
imp 40018 89
imp 39136 39570
imp 40020 89
imp 40021 89
imp 472 40022
imp 40023 89
imp 40024 89
all 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 5338 39122
imp 40031 89
imp 40032 89
imp 472 40033
imp 40034 89
imp 40035 89
all 40036
imp 40037 89
imp 40038 89
all 40039
imp 40040 89
= 4446 37436
imp 40042 89
all 40043
imp 40044 89
imp 40045 89
imp 37096 40046
imp 40047 89
imp 40048 89
imp 37279 40049
imp 40050 89
imp 40051 89
imp 37138 40052
imp 40053 89
imp 5275 40054
imp 40041 40055
imp 40030 40056
imp 40019 40057
imp 31465 38870
all 40059
all 40060
= 4221 14445
imp 40062 89
all 40063
imp 40064 89
+ 14450 1893
= 17 40066
imp 40067 89
all 40068
imp 40069 89
imp 40070 89
imp 40065 40071
imp 40072 89
imp 40073 89
imp 40061 40074
imp 40075 89
imp 40076 89
imp 472 40077
imp 40078 89
imp 40079 89
all 40080
imp 40081 89
imp 40082 89
all 40083
imp 40084 89
imp 31434 38870
all 40086
all 40087
imp 40088 40008
imp 40089 89
imp 40090 89
imp 472 40091
imp 40092 89
imp 40093 89
all 40094
imp 40095 89
imp 40096 89
all 40097
imp 40098 89
= 304 5418
imp 40100 89
all 40101
imp 40102 89
+ 5423 148
= 17 40104
imp 40105 89
all 40106
imp 40107 89
imp 40108 89
imp 40103 40109
imp 40110 89
imp 40111 89
imp 5416 40112
imp 40113 89
imp 40114 89
imp 472 40115
imp 40116 89
imp 40117 89
all 40118
imp 40119 89
imp 40120 89
all 40121
imp 40122 89
= 3313 37153
imp 40124 89
all 40125
imp 40126 89
= 3323 37447
imp 40128 89
all 40129
imp 40130 89
imp 40131 89
imp 37138 40132
imp 40133 89
imp 40134 89
imp 40127 40135
imp 40136 89
imp 40137 89
imp 37152 40138
imp 40139 89
imp 5365 40140
imp 40123 40141
imp 40099 40142
imp 40085 40143
all 40144
imp 31531 38944
all 40146
all 40147
= 4252 14577
imp 40149 89
all 40150
imp 40151 89
+ 14582 2126
= 17 40153
imp 40154 89
all 40155
imp 40156 89
imp 40157 89
imp 40152 40158
imp 40159 89
imp 40160 89
imp 40148 40161
imp 40162 89
imp 40163 89
imp 472 40164
imp 40165 89
imp 40166 89
all 40167
imp 40168 89
imp 40169 89
all 40170
imp 40171 89
imp 31465 38944
all 40173
all 40174
= 2499 14445
imp 40176 89
all 40177
imp 40178 89
+ 14450 305
= 17 40180
imp 40181 89
all 40182
imp 40183 89
imp 40184 89
imp 40179 40185
imp 40186 89
imp 40187 89
imp 40175 40188
imp 40189 89
imp 40190 89
imp 472 40191
imp 40192 89
imp 40193 89
all 40194
imp 40195 89
imp 40196 89
all 40197
imp 40198 89
= 304 14309
imp 40200 89
all 40201
imp 40202 89
+ 14314 148
= 17 40204
imp 40205 89
all 40206
imp 40207 89
imp 40208 89
imp 40203 40209
imp 40210 89
imp 40211 89
imp 31437 40212
imp 40213 89
imp 40214 89
imp 472 40215
imp 40216 89
imp 40217 89
all 40218
imp 40219 89
imp 40220 89
all 40221
imp 40222 89
= 12672 2076
imp 40224 89
all 40225
imp 40226 89
= 4176 37166
imp 40228 89
all 40229
imp 40230 89
* 4322 5
= 134 40232
imp 40233 89
all 40234
imp 40235 89
imp 40236 89
imp 37600 40237
imp 40238 89
imp 40239 89
imp 40231 40240
imp 40241 89
imp 40242 89
imp 40227 40243
imp 40244 89
imp 5443 40245
imp 40223 40246
imp 40199 40247
imp 40172 40248
all 40249
all 40250
imp 32024 39218
all 40252
all 40253
= 3170 20713
imp 40255 89
all 40256
imp 40257 89
+ 20718 473
= 17 40259
imp 40260 89
all 40261
imp 40262 89
imp 40263 89
imp 40258 40264
imp 40265 89
imp 40266 89
imp 40254 40267
imp 40268 89
imp 40269 89
imp 472 40270
imp 40271 89
imp 40272 89
all 40273
imp 40274 89
imp 40275 89
all 40276
imp 40277 89
imp 31531 39218
all 40279
all 40280
= 2499 14577
imp 40282 89
all 40283
imp 40284 89
+ 14582 305
= 17 40286
imp 40287 89
all 40288
imp 40289 89
imp 40290 89
imp 40285 40291
imp 40292 89
imp 40293 89
imp 40281 40294
imp 40295 89
imp 40296 89
imp 472 40297
imp 40298 89
imp 40299 89
all 40300
imp 40301 89
imp 40302 89
all 40303
imp 40304 89
= 304 14445
imp 40306 89
all 40307
imp 40308 89
+ 14450 148
= 17 40310
imp 40311 89
all 40312
imp 40313 89
imp 40314 89
imp 40309 40315
imp 40316 89
imp 40317 89
imp 31468 40318
imp 40319 89
imp 40320 89
imp 472 40321
imp 40322 89
imp 40323 89
all 40324
imp 40325 89
imp 40326 89
all 40327
imp 40328 89
imp 31437 39597
imp 40330 89
imp 40331 89
imp 472 40332
imp 40333 89
imp 40334 89
all 40335
imp 40336 89
imp 40337 89
all 40338
imp 40339 89
= 32378 148
imp 40341 89
all 40342
imp 40343 89
* 5381 17
= 149 40345
imp 40346 89
all 40347
imp 40348 89
* 5290 5
= 134 40350
imp 40351 89
all 40352
imp 40353 89
imp 40354 89
imp 37165 40355
imp 40356 89
imp 40357 89
imp 40349 40358
imp 40359 89
imp 40360 89
imp 40344 40361
imp 40362 89
imp 40340 40363
imp 40329 40364
imp 40305 40365
imp 40278 40366
all 40367
all 40368
all 40369
spec 40370 479 3859
spec 40251 473 40371
spec 40145 305 40372
spec 40058 148 40373
mp 39581 40374 3859
mp 39133 40375 3859
mp 38667 40376 3859
mp 38304 40377 3859
mp 37119 39995 40378
mp 37092 3859 40379
intro 40380
gen 40381
mp 37053 37054 40382
intro 40383
dne 40384
mp 37073 3859 40385
intro 40386
gen 40387
mp 37053 37054 40388
intro 40389
dne 40390
mp 37051 3859 40391
intro 40392
gen 40393
mp 37014 37033 40394
intro 40395
dne 40396
mp 36998 3859 40397
intro 40398
gen 40399
mp 36961 36980 40400
intro 40401
dne 40402
mp 36945 3859 40403
intro 40404
gen 40405
mp 36908 36909 40406
intro 40407
dne 40408
mp 36927 3859 40409
intro 40410
gen 40411
mp 36908 36909 40412
intro 40413
dne 40414
mp 36906 3859 40415
intro 40416
gen 40417
mp 36868 36887 40418
intro 40419
dne 40420
mp 36852 3859 40421
intro 40422
gen 40423
mp 36814 36833 40424
intro 40425
dne 40426
intro 40427
intro 40428
intro 40429
intro 40430
gen 40431
gen 40432
gen 40433
gen 40434
mp 36722 36798 40435
intro 40436
mp 36725 36783 40437
intro 40438
intro 40439
mp 12144 40440 12899
intro 40441
mp 12143 40442 12907
intro 40443
mp 12147 40444 12915
intro 40445
mp 12142 40446 12923
intro 40447
mp 12150 40448 12931
intro 40449
mp 12141 40450 12939
intro 40451
mp 12153 40452 12947
intro 40453
mp 12140 40454 12955
intro 40455
mp 12156 40456 12963
intro 40457
mp 12139 40458 12971
intro 40459
mp 12159 40460 13261
intro 40461
mp 8805 3859 3859
intro 40463
intro 40464
mp 8807 3859 40465
intro 40466
dne 40467
mp 8805 40462 40468
intro 40469
mp 1882 3859 3859
intro 40471
intro 40472
mp 8807 3859 40473
intro 40474
dne 40475
mp 1882 40470 40476
intro 40477
mp 8808 3859 3859
intro 40479
intro 40480
mp 8810 3859 40481
intro 40482
dne 40483
mp 8808 40478 40484
intro 40485
mp 3145 3859 3859
intro 40487
intro 40488
mp 8810 3859 40489
intro 40490
dne 40491
mp 3145 40486 40492
intro 40493
imp 3476 6702
all 40495
all 40496
imp 40497 34729
imp 40498 89
imp 40499 89
imp 472 40500
imp 40501 89
imp 40502 89
all 40503
imp 40504 89
imp 40505 89
all 40506
imp 40507 89
imp 8824 34753
imp 40509 89
imp 40510 89
imp 472 40511
imp 40512 89
imp 40513 89
all 40514
imp 40515 89
imp 40516 89
all 40517
imp 40518 89
imp 40519 35671
imp 40508 40520
all 40521
all 40522
all 40523
all 40524
imp 40525 89
imp 3145 40526
imp 40527 89
imp 40528 89
imp 3096 40529
imp 40530 89
imp 12299 40531
imp 12270 40532
imp 4266 40533
imp 5380 40534
imp 4494 8893
all 40536
all 40537
imp 40538 6807
imp 40539 89
imp 40540 89
imp 472 40541
imp 40542 89
imp 40543 89
all 40544
imp 40545 89
imp 40546 89
all 40547
imp 40548 89
imp 3476 8893
all 40550
all 40551
imp 40552 4471
imp 40553 89
imp 40554 89
imp 472 40555
imp 40556 89
imp 40557 89
all 40558
imp 40559 89
imp 40560 89
all 40561
imp 40562 89
imp 40563 35689
imp 40549 40564
all 40565
all 40566
all 40567
all 40568
imp 40569 89
imp 3096 40570
imp 40571 89
imp 40572 89
imp 11573 40573
imp 40574 89
imp 12357 40575
imp 12313 40576
imp 7222 40577
imp 12309 40578
all 40579
imp 4092 8968
all 40581
all 40582
imp 40583 35719
imp 40584 89
imp 40585 89
imp 472 40586
imp 40587 89
imp 40588 89
all 40589
imp 40590 89
imp 40591 89
all 40592
imp 40593 89
imp 8996 35772
imp 40594 40595
all 40596
all 40597
all 40598
all 40599
imp 40600 89
imp 11573 40601
imp 40602 89
imp 40603 89
imp 11636 40604
imp 40605 89
imp 12416 40606
imp 12372 40607
imp 7283 40608
imp 12368 40609
all 40610
all 40611
imp 9072 35845
imp 9058 40613
all 40614
all 40615
all 40616
all 40617
imp 40618 89
imp 11636 40619
imp 40620 89
imp 40621 89
imp 11716 40622
imp 40623 89
imp 12476 40624
imp 12432 40625
imp 7346 40626
imp 12428 40627
all 40628
all 40629
all 40630
imp 9149 35907
imp 9135 40632
all 40633
all 40634
all 40635
all 40636
imp 40637 89
imp 1882 40638
imp 40639 89
imp 40640 89
imp 3971 40641
imp 40642 89
imp 12537 40643
imp 12493 40644
imp 7403 40645
imp 12489 40646
all 40647
all 40648
all 40649
all 40650
imp 12586 9239
imp 12555 40652
imp 7458 40653
imp 12551 40654
all 40655
all 40656
all 40657
all 40658
all 40659
imp 12640 9318
imp 12605 40661
imp 3096 40662
imp 12601 40663
all 40664
all 40665
all 40666
all 40667
all 40668
all 40669
spec 40670 1893 3859
spec 40660 305 40671
spec 40651 148 40672
spec 40631 133 40673
spec 40612 17 40674
spec 40580 5 40675
spec 40535 1 40676
mp 5289 40677 12715
mp 3619 40678 12740
mp 12266 40679 12802
mp 11463 40680 3859
mp 8811 40494 40681
intro 40682
mp 36762 3859 3859
intro 40684
intro 40685
mp 36764 3859 40686
intro 40687
dne 40688
mp 36762 40683 40689
intro 40690
mp 36764 3859 8231
intro 40692
dne 40693
mp 3971 40691 40694
intro 40695
mp 36765 3859 3859
intro 40697
intro 40698
mp 36767 3859 40699
intro 40700
dne 40701
mp 36765 40696 40702
intro 40703
mp 36767 3859 8247
intro 40705
dne 40706
mp 3967 40704 40707
intro 40708
= 5285 5382
imp 40710 89
all 40711
imp 40712 89
= 7192 5340
imp 40714 89
all 40715
imp 40716 89
+ 5345 7190
= 17 40718
imp 40719 89
all 40720
imp 40721 89
imp 40722 89
imp 40717 40723
imp 40724 89
imp 40725 89
imp 5401 40726
imp 40727 89
imp 40728 89
all 40729
imp 40730 89
imp 40731 89
all 40732
imp 40733 89
imp 36801 8284
imp 40735 89
imp 40736 89
imp 472 40737
imp 40738 89
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
all 40743
imp 40744 89
imp 3975 6702
all 40746
all 40747
imp 40748 8311
imp 40749 89
imp 40750 89
imp 472 40751
imp 40752 89
imp 40753 89
all 40754
imp 40755 89
imp 40756 89
all 40757
imp 40758 89
imp 40759 8374
imp 40745 40760
all 40761
all 40762
all 40763
all 40764
imp 40765 89
imp 3967 40766
imp 40767 89
imp 40768 89
imp 3619 40769
imp 40770 89
imp 40734 40771
imp 40713 40772
imp 6856 40773
imp 5380 40774
= 7252 5418
imp 40776 89
all 40777
imp 40778 89
+ 5423 7250
= 17 40780
imp 40781 89
all 40782
imp 40783 89
imp 40784 89
imp 40779 40785
imp 40786 89
imp 40787 89
imp 12336 40788
imp 40789 89
imp 40790 89
all 40791
imp 40792 89
imp 40793 89
all 40794
imp 40795 89
imp 4859 8893
all 40797
all 40798
imp 40799 8406
imp 40800 89
imp 40801 89
imp 472 40802
imp 40803 89
imp 40804 89
all 40805
imp 40806 89
imp 40807 89
all 40808
imp 40809 89
imp 36855 8433
imp 40811 89
imp 40812 89
imp 472 40813
imp 40814 89
imp 40815 89
all 40816
imp 40817 89
imp 40818 89
all 40819
imp 40820 89
imp 40821 8474
imp 40810 40822
all 40823
all 40824
all 40825
all 40826
imp 40827 89
imp 3619 40828
imp 40829 89
imp 40830 89
imp 4266 40831
imp 40832 89
imp 40796 40833
imp 31888 40834
imp 6860 40835
imp 12309 40836
all 40837
= 7310 14309
imp 40839 89
all 40840
imp 40841 89
+ 14314 7308
= 17 40843
imp 40844 89
all 40845
imp 40846 89
imp 40847 89
imp 40842 40848
imp 40849 89
imp 40850 89
imp 12395 40851
imp 40852 89
imp 40853 89
all 40854
imp 40855 89
imp 40856 89
all 40857
imp 40858 89
imp 4204 8968
all 40860
all 40861
imp 40862 8507
imp 40863 89
imp 40864 89
imp 472 40865
imp 40866 89
imp 40867 89
all 40868
imp 40869 89
imp 40870 89
all 40871
imp 40872 89
imp 8996 8562
imp 40873 40874
all 40875
all 40876
all 40877
all 40878
imp 40879 89
imp 4266 40880
imp 40881 89
imp 40882 89
imp 7222 40883
imp 40884 89
imp 40859 40885
imp 31892 40886
imp 6940 40887
imp 12368 40888
all 40889
all 40890
= 7370 14445
imp 40892 89
all 40893
imp 40894 89
+ 14450 7368
= 17 40896
imp 40897 89
all 40898
imp 40899 89
imp 40900 89
imp 40895 40901
imp 40902 89
imp 40903 89
imp 12455 40904
imp 40905 89
imp 40906 89
all 40907
imp 40908 89
imp 40909 89
all 40910
imp 40911 89
imp 9072 8638
imp 9058 40913
all 40914
all 40915
all 40916
all 40917
imp 40918 89
imp 7222 40919
imp 40920 89
imp 40921 89
imp 7283 40922
imp 40923 89
imp 40912 40924
imp 31945 40925
imp 7024 40926
imp 12428 40927
all 40928
all 40929
all 40930
= 7424 14577
imp 40932 89
all 40933
imp 40934 89
+ 14582 7422
= 17 40936
imp 40937 89
all 40938
imp 40939 89
imp 40940 89
imp 40935 40941
imp 40942 89
imp 40943 89
imp 12516 40944
imp 40945 89
imp 40946 89
all 40947
imp 40948 89
imp 40949 89
all 40950
imp 40951 89
imp 9149 8702
imp 9135 40953
all 40954
all 40955
all 40956
all 40957
imp 40958 89
imp 1882 40959
imp 40960 89
imp 40961 89
imp 7346 40962
imp 40963 89
imp 40952 40964
imp 31999 40965
imp 7103 40966
imp 12489 40967
all 40968
all 40969
all 40970
all 40971
= 2768 20713
imp 40973 89
all 40974
imp 40975 89
+ 20718 2766
= 17 40977
imp 40978 89
all 40979
imp 40980 89
imp 40981 89
imp 40976 40982
imp 40983 89
imp 40984 89
imp 12578 40985
imp 40986 89
imp 40987 89
all 40988
imp 40989 89
imp 40990 89
all 40991
imp 40992 89
imp 40993 9239
imp 32061 40994
imp 23960 40995
imp 12551 40996
all 40997
all 40998
all 40999
all 41000
all 41001
spec 40670 1899 3859
spec 41002 2076 41003
spec 40972 1995 41004
spec 40931 1039 41005
spec 40891 536 41006
spec 40838 479 41007
spec 40775 473 41008
mp 5289 41009 12715
mp 12721 41010 3859
mp 5295 41011 3859
mp 11455 41012 3859
mp 36768 40709 41013
intro 41014
mp 11479 41015 16239
intro 41016
mp 11463 41017 16247
intro 41018
mp 11482 41019 16255
intro 41020
mp 11455 41021 16263
intro 41022
mp 11485 41023 16271
intro 41024
mp 11434 41025 16279
intro 41026
mp 11488 41027 3859
mp 36728 3859 41028
intro 41029
gen 41030
mp 11490 3859 41031
intro 41032
dne 41033
mp 36609 3859 41034
intro 41035
gen 41036
mp 11493 3859 41037
intro 41038
dne 41039
mp 36490 3859 41040
intro 41041
gen 41042
mp 11496 3859 41043
intro 41044
dne 41045
mp 36380 3859 41046
intro 41047
gen 41048
mp 11499 3859 41049
intro 41050
dne 41051
mp 36301 3859 41052
intro 41053
gen 41054
mp 11502 3859 41055
intro 41056
dne 41057
mp 36249 3859 41058
intro 41059
gen 41060
mp 11505 3859 41061
intro 41062
dne 41063
mp 36211 3859 41064
intro 41065
gen 41066
mp 11508 3859 41067
intro 41068
dne 41069
mp 4165 3859 41070
intro 41071
gen 41072
mp 11511 3859 41073
intro 41074
dne 41075
mp 36197 3859 41076
intro 41077
gen 41078
mp 11514 3859 41079
intro 41080
dne 41081
mp 36167 3859 41082
intro 41083
gen 41084
mp 11517 3859 41085
intro 41086
dne 41087
mp 36105 3859 41088
intro 41089
gen 41090
mp 11520 3859 41091
intro 41092
dne 41093
mp 36069 3859 41094
intro 41095
gen 41096
mp 11523 3859 41097
intro 41098
dne 41099
mp 36057 3859 41100
intro 41101
gen 41102
mp 11526 12115 41103
intro 41104
dne 41105
mp 3355 3859 41106
intro 41107
mp 11529 36045 41108
intro 41109
dne 41110
intro 41111
mp 11569 41112 17752
intro 41113
intro 41114
intro 41115
intro 41116
gen 41117
gen 41118
gen 41119
gen 41120
gen 41121
gen 41122
gen 41123
intro 41124
gen 41125
mp 34664 35644 41126
intro 41127
intro 41128
gen 41129
gen 41130
gen 41131
gen 41132
gen 41133
gen 41134
gen 41135
mp 3376 34651 41136
intro 41137
+ 458 1
= 41139 17
imp 41140 89
all 41141
imp 41142 89
= 8 458
imp 41144 89
all 41145
imp 41146 89
= 25 17856
imp 41148 89
all 41149
imp 41150 89
= 19137 5
imp 41152 89
all 41153
imp 41154 89
imp 41155 129
imp 41151 41156
spec 145 55 29506
spec 41157 5 41158
= 1 55
spec 130 55 31189
= 1 458
spec 56 1 3859
refl 55
law 41164
subst 41162 55 1 41163 41165
mp 41160 41161 41166
mp 41147 41159 41167
+ 169 1
= 41169 17
imp 41170 89
all 41171
imp 41172 89
= 41139 169
imp 41174 89
all 41175
imp 41176 89
= 19137 167
imp 41178 89
all 41179
imp 41180 89
= 168 5
imp 41182 89
all 41183
imp 41184 89
imp 41185 41155
imp 41181 41186
+ 2952 1
= 41188 17
imp 41189 89
all 41190
imp 41191 89
= 41188 5
imp 41193 89
all 41194
imp 41195 89
imp 129 41196
imp 41192 41197
all 41198
spec 146 55 3859
spec 41199 70 41200
spec 41187 5 41201
= 19137 1504
imp 41203 89
all 41204
imp 41205 89
imp 129 41206
imp 791 41207
= 19137 1471
imp 41209 89
all 41210
imp 41211 89
imp 129 41212
imp 1882 41213
all 41214
spec 19152 17 19153
spec 41215 1 41216
spec 41208 1 41217
mp 905 41218 3859
mp 107 41219 18104
mp 41177 41202 41220
= 169 1
imp 41222 41185
spec 131 70 3859
spec 41223 5 41224
subst 1320 5 70 3859 30753
mp 1338 41225 41226
mp 41173 41221 41227
mp 41143 41168 41228
intro 41229
intro 41230
gen 41231
gen 41232
gen 41233
mp 2895 41138 41234
intro 41235
imp 26289 425
imp 112 41237
spec 231 0 3859
spec 41238 1 41239
spec 112 1 3859
mp 112 41240 41241
= 0 5
spec 26290 5 26291
mp 649 41244 3859
= 726 0
subst 1331 1 0 3859 35036
mul0 17
law 41248
subst 41246 0 1 41247 41249
subst 287 70 0 41250 3859
subst 1320 5 0 41251 30753
mp 41243 41245 41252
intro 41253
refl 0
law 41255
subst 212 0 1 3859 41256
mp 212 41254 41257
intro 41258
mp 26289 41242 41259
intro 41260
intro 41261
gen 41262
gen 41263
gen 41264
mp 2890 41236 41265
intro 41266
* 303 479
s 41268
= 7 41269
imp 41270 89
all 41271
imp 41272 89
* 1 41269
+ 41274 5
= 536 41275
imp 41276 89
all 41277
imp 41278 89
imp 41279 89
imp 41273 41280
imp 41281 89
imp 41282 89
all 41283
imp 1048 89
all 41285
imp 41286 89
= 1995 365
imp 41288 89
all 41289
imp 41290 89
imp 41291 89
imp 363 41292
imp 41293 89
imp 41294 89
all 41295
imp 41296 89
all 41297
spec 454 473 3859
spec 41298 305 41299
spec 41287 17 41300
= 314 1995
imp 41302 89
all 41303
imp 41304 89
imp 29579 89
imp 41305 41306
imp 41307 89
imp 41308 89
imp 29542 41309
imp 41310 89
* 3996 1893
= 41312 2094
= 2730 4864
imp 41314 89
all 41315
imp 41316 89
+ 4869 2728
= 17 41318
imp 41319 89
all 41320
imp 41321 89
imp 41322 89
imp 41317 41323
imp 41324 89
imp 41325 89
imp 4925 41326
imp 41327 89
imp 41328 89
all 41329
imp 41330 89
imp 41331 89
all 41332
imp 41333 89
imp 4925 2784
imp 41335 89
imp 41336 89
all 41337
imp 41338 89
imp 41339 89
all 41340
imp 41341 89
= 2074 2163
imp 41343 89
imp 41342 41344
imp 41345 89
imp 41346 89
imp 41334 41347
imp 41348 89
imp 41349 89
imp 41313 41350
imp 41351 89
imp 41352 89
all 41353
imp 41354 89
imp 41355 89
all 41356
imp 41357 89
imp 41358 89
all 41359
imp 41360 89
imp 41361 89
all 41362
imp 41363 89
imp 41364 89
all 41365
imp 41366 89
imp 41367 89
all 41368
imp 41369 89
imp 41370 89
all 41371
imp 41372 89
imp 41373 89
all 41374
imp 41375 89
imp 41376 89
all 41377
imp 41378 89
imp 41379 89
all 41380
imp 41381 89
imp 41382 89
all 41383
imp 41384 89
imp 41385 89
all 41386
imp 41387 89
imp 41388 89
all 41389
imp 41390 89
imp 41311 41391
imp 41311 89
* 474 1039
s 41394
= 2340 41395
imp 41396 89
all 41397
imp 41398 89
* 1 41395
+ 41400 264
= 1995 41401
imp 41402 89
all 41403
imp 41404 89
imp 41405 89
imp 41399 41406
imp 41407 89
imp 41408 708
imp 41409 89
imp 41410 89
all 41411
imp 41412 89
imp 41413 89
all 41414
imp 41415 89
= 479 2239
imp 41417 89
all 41418
imp 41419 89
imp 41420 89
all 41421
imp 41422 89
imp 41423 89
all 41424
imp 41425 89
imp 41426 89
all 41427
imp 41428 89
imp 41429 89
all 41430
imp 41431 89
imp 41432 89
all 41433
imp 41434 89
imp 41435 89
imp 41416 41436
imp 41437 89
imp 41393 41438
imp 41439 89
imp 41392 41440
imp 41441 89
= 7 2645
imp 41443 89
all 41444
imp 41445 89
+ 2650 5
= 1039 41447
imp 41448 89
all 41449
imp 41450 89
imp 41451 89
imp 41446 41452
imp 41453 89
imp 41454 89
all 41455
* 189 1039
s 41457
= 7 41458
imp 41459 89
all 41460
imp 41461 89
* 1 41458
+ 41463 5
= 1995 41464
imp 41465 89
all 41466
imp 41467 89
imp 41468 89
imp 41462 41469
imp 41470 89
imp 41471 89
all 41472
imp 41473 89
= 2076 365
imp 41475 89
all 41476
imp 41477 89
imp 41478 89
imp 363 41479
imp 41480 89
imp 41481 89
all 41482
imp 41483 89
all 41484
spec 454 479 3859
spec 41485 473 41486
spec 41474 326 41487
= 457 306
imp 41489 89
all 41490
imp 41491 89
= 1 306
imp 1319 41493
imp 29425 41494
all 41495
imp 41496 89
imp 41492 41497
imp 41498 89
= 29585 2076
imp 41500 89
all 41501
imp 41502 89
= 29585 148
imp 41504 89
all 41505
imp 41506 89
imp 41507 89
imp 41503 41508
imp 41509 89
imp 41510 89
imp 41499 41511
imp 41512 89
* 2034 1893
= 41514 3627
= 2730 4965
imp 41516 89
all 41517
imp 41518 89
+ 4970 2728
= 17 41520
imp 41521 89
all 41522
imp 41523 89
imp 41524 89
imp 41519 41525
imp 41526 89
imp 41527 89
imp 5021 41528
imp 41529 89
imp 41530 89
all 41531
imp 41532 89
imp 41533 89
all 41534
imp 41535 89
imp 5021 2784
imp 41537 89
imp 41538 89
all 41539
imp 41540 89
imp 41541 89
all 41542
imp 41543 89
= 2094 2163
imp 41545 89
imp 41544 41546
imp 41547 89
imp 41548 89
imp 41536 41549
imp 41550 89
imp 41551 89
imp 41515 41552
imp 41553 89
imp 41554 89
all 41555
imp 41556 89
imp 41557 89
all 41558
imp 41559 89
imp 41560 89
all 41561
imp 41562 89
imp 41563 89
all 41564
imp 41565 89
imp 41566 89
all 41567
imp 41568 89
imp 41569 89
all 41570
imp 41571 89
imp 41572 89
all 41573
imp 41574 89
imp 41575 89
all 41576
imp 41577 89
imp 41578 89
all 41579
imp 41580 89
imp 41581 89
all 41582
imp 41583 89
imp 41584 89
all 41585
imp 41586 89
imp 41587 89
all 41588
imp 41589 89
imp 41590 89
all 41591
imp 41592 89
imp 41513 41593
imp 41513 89
* 1271 1995
s 41596
= 2340 41597
imp 41598 89
all 41599
imp 41600 89
* 1 41597
+ 41602 264
= 2076 41603
imp 41604 89
all 41605
imp 41606 89
imp 41607 89
imp 41601 41608
imp 41609 89
= 2499 1831
imp 41611 89
all 41612
imp 41613 89
+ 1836 305
= 17 41615
imp 41616 89
all 41617
imp 41618 89
imp 41619 89
imp 41614 41620
imp 41621 89
imp 41622 89
imp 41610 41623
imp 41624 89
imp 41625 89
all 41626
imp 41627 89
imp 41628 89
all 41629
imp 41630 89
= 536 2239
imp 41632 89
all 41633
imp 41634 89
imp 41635 89
all 41636
imp 41637 89
imp 41638 89
all 41639
imp 41640 89
imp 41641 89
all 41642
imp 41643 89
imp 41644 89
all 41645
imp 41646 89
imp 41647 89
all 41648
imp 41649 89
imp 41650 89
imp 41631 41651
imp 41652 89
imp 41595 41653
imp 41654 89
imp 41594 41655
imp 41656 89
= 33276 17
imp 41658 89
all 41659
imp 41660 89
imp 41661 89
imp 33280 41662
imp 41663 89
imp 41664 89
imp 33275 41665
imp 41666 89
= 33291 2074
imp 41668 2171
imp 41669 89
imp 41670 89
all 41671
imp 41672 89
imp 41673 89
all 41674
imp 41675 89
imp 41676 89
all 41677
imp 41678 89
imp 41679 89
all 41680
imp 41681 89
imp 41682 89
all 41683
imp 41684 89
imp 41685 89
all 41686
imp 41687 89
imp 41688 89
all 41689
imp 41690 89
imp 41691 89
all 41692
imp 41693 89
imp 41694 89
all 41695
imp 41696 89
imp 41697 89
all 41698
imp 41699 89
imp 41700 89
all 41701
imp 41702 89
imp 41703 89
all 41704
imp 41705 89
imp 41706 89
all 41707
imp 41708 89
imp 41667 41709
imp 41667 89
imp 41711 2261
imp 41712 89
imp 41710 41713
imp 41714 89
imp 372 41715
imp 2038 41716
all 41717
all 41718
imp 41719 89
imp 2032 41720
imp 41721 89
imp 41722 89
imp 2031 41723
imp 41724 89
imp 41725 89
all 41726
imp 41727 89
imp 41728 89
all 41729
imp 41730 89
imp 41731 89
all 41732
imp 41733 89
imp 41734 89
all 41735
= 190 2843
imp 41737 89
all 41738
imp 41739 89
+ 2848 17
= 1039 41741
imp 41742 89
all 41743
imp 41744 89
imp 41745 89
imp 41740 41746
imp 41747 89
= 2499 1995
imp 41749 89
all 41750
imp 41751 89
= 3170 2076
imp 41753 89
all 41754
imp 41755 89
= 503 41395
imp 41757 89
all 41758
imp 41759 89
+ 41400 133
= 1995 41761
imp 41762 89
all 41763
imp 41764 89
imp 41765 89
imp 41760 41766
imp 41767 89
s 474
* 41769 1039
s 41770
= 7 41771
imp 41772 89
all 41773
imp 41774 89
* 1 41771
+ 41776 5
= 1995 41777
imp 41778 89
all 41779
imp 41780 89
imp 41781 89
imp 41775 41782
imp 41783 89
= 473 276
imp 33479 2171
imp 41786 89
imp 41787 89
all 41788
imp 41789 89
imp 41790 89
all 41791
imp 41792 89
imp 41793 89
all 41794
imp 41795 89
imp 41796 89
all 41797
imp 41798 89
imp 41799 89
all 41800
imp 41801 89
imp 41802 89
all 41803
imp 41804 89
imp 41805 89
all 41806
imp 41807 89
imp 41808 89
all 41809
imp 41810 89
imp 41811 89
all 41812
imp 41813 89
imp 41814 89
all 41815
imp 41816 89
imp 41817 89
all 41818
imp 41819 89
imp 41820 89
all 41821
imp 41822 89
imp 41823 89
all 41824
imp 41825 89
imp 33477 41826
imp 33544 2261
imp 41828 89
imp 41827 41829
imp 41830 89
imp 372 41831
imp 2553 41832
all 41833
all 41834
imp 41835 89
imp 2032 41836
imp 41837 89
imp 41838 89
imp 41785 41839
imp 41840 89
imp 41841 89
all 41842
imp 41843 89
imp 41844 89
all 41845
imp 41846 89
imp 41847 89
all 41848
imp 41849 89
imp 41850 89
all 41851
imp 41852 89
imp 41784 41853
imp 41768 41854
imp 41756 41855
= 3097 1893
imp 41857 89
all 41858
imp 41859 89
= 190 41597
imp 41861 89
all 41862
imp 41863 89
+ 41602 17
= 2076 41865
imp 41866 89
all 41867
imp 41868 89
imp 41869 89
imp 41864 41870
imp 41871 89
s 1271
* 41873 1995
s 41874
= 7 41875
imp 41876 89
all 41877
imp 41878 89
* 1 41875
+ 41880 5
= 2076 41881
imp 41882 89
all 41883
imp 41884 89
imp 41885 89
imp 41879 41886
imp 41887 89
= 457 2127
imp 41889 89
all 41890
imp 41891 89
= 59 3098
imp 41893 89
all 41894
imp 41895 89
= 1 2127
imp 1319 41897
imp 41896 41898
all 41899
imp 41900 89
imp 41892 41901
imp 41902 89
* 2127 1
= 41904 1899
imp 41905 89
all 41906
imp 41907 89
= 41904 17
imp 41909 89
all 41910
imp 41911 89
imp 41912 89
imp 41908 41913
imp 41914 89
imp 41915 89
imp 41903 41916
imp 41917 89
* 5100 1893
= 41919 2074
imp 41920 2171
imp 41921 89
imp 41922 89
all 41923
imp 41924 89
imp 41925 89
all 41926
imp 41927 89
imp 41928 89
all 41929
imp 41930 89
imp 41931 89
all 41932
imp 41933 89
imp 41934 89
all 41935
imp 41936 89
imp 41937 89
all 41938
imp 41939 89
imp 41940 89
all 41941
imp 41942 89
imp 41943 89
all 41944
imp 41945 89
imp 41946 89
all 41947
imp 41948 89
imp 41949 89
all 41950
imp 41951 89
imp 41952 89
all 41953
imp 41954 89
imp 41955 89
all 41956
imp 41957 89
imp 41958 89
all 41959
imp 41960 89
imp 41918 41961
imp 41918 89
imp 41963 2261
imp 41964 89
imp 41962 41965
imp 41966 89
imp 372 41967
imp 9999 41968
all 41969
all 41970
imp 41971 89
imp 2032 41972
imp 41973 89
imp 41974 89
imp 2031 41975
imp 41976 89
imp 41977 89
all 41978
imp 41979 89
imp 41980 89
all 41981
imp 41982 89
imp 41983 89
all 41984
imp 41985 89
imp 41986 89
all 41987
imp 41988 89
imp 41888 41989
imp 41872 41990
imp 41860 41991
all 41992
* 326 2076
s 41994
= 190 41995
imp 41996 89
all 41997
imp 41998 89
* 1 41995
+ 42000 17
= 1893 42001
imp 42002 89
all 42003
imp 42004 89
imp 42005 89
imp 41999 42006
imp 42007 89
* 2015 2076
s 42009
= 7 42010
imp 42011 89
all 42012
imp 42013 89
* 1 42010
+ 42015 5
= 1893 42016
imp 42017 89
all 42018
imp 42019 89
imp 42020 89
imp 42014 42021
imp 42022 89
= 2056 2447
imp 42024 89
all 42025
imp 42026 89
imp 42027 2065
imp 42028 89
imp 42029 89
imp 2055 42030
imp 42031 89
imp 42032 2212
imp 42032 89
imp 42034 2261
imp 42035 89
imp 42033 42036
imp 42037 89
imp 372 42038
imp 10216 42039
all 42040
all 42041
imp 42042 89
imp 2032 42043
imp 42044 89
imp 42045 89
imp 2031 42046
imp 42047 89
imp 42048 89
all 42049
imp 42050 89
imp 42051 89
all 42052
imp 42053 89
imp 42054 89
all 42055
imp 42056 89
imp 42057 89
all 42058
imp 42059 89
imp 42023 42060
imp 42008 42061
imp 7335 42062
all 42063
all 42064
spec 42065 148 3859
spec 41993 5 42066
spec 41856 1 42067
mp 41752 42068 3859
mp 41748 42069 3859
mp 41454 42070 3859
= 457 474
imp 42072 89
all 42073
imp 42074 89
= 1 474
imp 1319 42076
imp 29442 42077
all 42078
imp 42079 89
imp 42075 42080
imp 42081 89
* 474 1
= 42083 1893
imp 42084 89
all 42085
imp 42086 89
= 42083 305
imp 42088 89
all 42089
imp 42090 89
imp 42091 89
imp 42087 42092
imp 42093 89
imp 42094 89
imp 42082 42095
imp 42096 89
* 2549 1893
= 42098 2033
= 2730 5062
imp 42100 89
all 42101
imp 42102 89
+ 5067 2728
= 17 42104
imp 42105 89
all 42106
imp 42107 89
imp 42108 89
imp 42103 42109
imp 42110 89
imp 42111 89
imp 5119 42112
imp 42113 89
imp 42114 89
all 42115
imp 42116 89
imp 42117 89
all 42118
imp 42119 89
imp 5119 2784
imp 42121 89
imp 42122 89
all 42123
imp 42124 89
imp 42125 89
all 42126
imp 42127 89
= 3627 2163
imp 42129 89
imp 42128 42130
imp 42131 89
imp 42132 89
imp 42120 42133
imp 42134 89
imp 42135 89
imp 42099 42136
imp 42137 89
imp 42138 89
all 42139
imp 42140 89
imp 42141 89
all 42142
imp 42143 89
imp 42144 89
all 42145
imp 42146 89
imp 42147 89
all 42148
imp 42149 89
imp 42150 89
all 42151
imp 42152 89
imp 42153 89
all 42154
imp 42155 89
imp 42156 89
all 42157
imp 42158 89
imp 42159 89
all 42160
imp 42161 89
imp 42162 89
all 42163
imp 42164 89
imp 42165 89
all 42166
imp 42167 89
imp 42168 89
all 42169
imp 42170 89
imp 42171 89
all 42172
imp 42173 89
imp 42174 89
all 42175
imp 42176 89
imp 42097 42177
imp 42097 89
* 2334 2076
s 42180
= 2340 42181
imp 42182 89
all 42183
imp 42184 89
* 1 42181
+ 42186 264
= 1893 42187
imp 42188 89
all 42189
imp 42190 89
imp 42191 89
imp 42185 42192
imp 42193 89
= 3170 3287
imp 42195 89
all 42196
imp 42197 89
+ 3292 473
= 17 42199
imp 42200 89
all 42201
imp 42202 89
imp 42203 89
imp 42198 42204
imp 42205 89
imp 42206 89
imp 42194 42207
imp 42208 89
imp 42209 89
all 42210
imp 42211 89
imp 42212 89
all 42213
imp 42214 89
= 1039 2239
imp 42216 89
all 42217
imp 42218 89
imp 42219 89
all 42220
imp 42221 89
imp 42222 89
all 42223
imp 42224 89
imp 42225 89
all 42226
imp 42227 89
imp 42228 89
all 42229
imp 42230 89
imp 42231 89
all 42232
imp 42233 89
imp 42234 89
imp 42215 42235
imp 42236 89
imp 42179 42237
imp 42238 89
imp 42178 42239
imp 42240 89
= 457 1271
imp 42242 89
all 42243
imp 42244 89
= 59 2334
imp 42246 89
all 42247
imp 42248 89
= 1 1271
imp 1319 42250
imp 42249 42251
all 42252
imp 42253 89
imp 42245 42254
imp 42255 89
* 1271 1
= 42257 2126
imp 42258 89
all 42259
imp 42260 89
= 42257 473
imp 42262 89
all 42263
imp 42264 89
imp 42265 89
imp 42261 42266
imp 42267 89
imp 42268 89
imp 42256 42269
imp 42270 89
* 4726 1893
= 42272 2096
imp 5215 13797
imp 42274 89
imp 42275 89
all 42276
imp 42277 89
imp 42278 89
all 42279
imp 42280 89
imp 5215 2784
imp 42282 89
imp 42283 89
all 42284
imp 42285 89
imp 42286 89
all 42287
imp 42288 89
= 2033 2163
imp 42290 89
imp 42289 42291
imp 42292 89
imp 42293 89
imp 42281 42294
imp 42295 89
imp 42296 89
imp 42273 42297
imp 42298 89
imp 42299 89
all 42300
imp 42301 89
imp 42302 89
all 42303
imp 42304 89
imp 42305 89
all 42306
imp 42307 89
imp 42308 89
all 42309
imp 42310 89
imp 42311 89
all 42312
imp 42313 89
imp 42314 89
all 42315
imp 42316 89
imp 42317 89
all 42318
imp 42319 89
imp 42320 89
all 42321
imp 42322 89
imp 42323 89
all 42324
imp 42325 89
imp 42326 89
all 42327
imp 42328 89
imp 42329 89
all 42330
imp 42331 89
imp 42332 89
all 42333
imp 42334 89
imp 42335 89
all 42336
imp 42337 89
imp 42271 42338
imp 42271 89
* 2039 1893
s 42341
= 2340 42342
imp 42343 89
all 42344
imp 42345 89
* 1 42342
+ 42347 264
= 2126 42348
imp 42349 89
all 42350
imp 42351 89
imp 42352 89
imp 42346 42353
imp 42354 89
imp 42355 4407
imp 42356 89
imp 42357 89
all 42358
imp 42359 89
imp 42360 89
all 42361
imp 42362 89
= 1995 2239
imp 42364 89
all 42365
imp 42366 89
imp 42367 89
all 42368
imp 42369 89
imp 42370 89
all 42371
imp 42372 89
imp 42373 89
all 42374
imp 42375 89
imp 42376 89
all 42377
imp 42378 89
imp 42379 89
all 42380
imp 42381 89
imp 42382 89
imp 42363 42383
imp 42384 89
imp 42340 42385
imp 42386 89
imp 42339 42387
imp 42388 89
= 2096 2163
imp 42390 89
imp 11463 42391
imp 42392 89
imp 42393 89
imp 11455 42394
imp 42395 89
imp 42396 89
imp 11434 42397
imp 42398 89
imp 42399 89
all 42400
imp 42401 89
imp 42402 89
all 42403
imp 42404 89
imp 42405 89
all 42406
imp 42407 89
imp 42408 89
all 42409
imp 42410 89
imp 42411 89
all 42412
imp 42413 89
imp 42414 89
all 42415
imp 42416 89
imp 42417 89
all 42418
imp 42419 89
imp 42420 89
all 42421
imp 42422 89
imp 42423 89
all 42424
imp 42425 89
imp 42426 89
all 42427
imp 42428 89
imp 42429 89
all 42430
imp 42431 89
imp 42432 89
all 42433
imp 42434 89
imp 42435 89
all 42436
imp 42437 89
imp 11432 42438
= 3088 3119
imp 42440 89
all 42441
imp 42442 89
+ 3124 536
= 17 42444
imp 42445 89
all 42446
imp 42447 89
imp 42448 89
imp 42443 42449
imp 42450 89
imp 42451 89
imp 3117 42452
imp 42453 89
imp 42454 89
all 42455
imp 42456 89
imp 42457 89
all 42458
imp 42459 89
= 2076 2239
imp 42461 89
all 42462
imp 42463 89
imp 42464 89
all 42465
imp 42466 89
imp 42467 89
all 42468
imp 42469 89
imp 42470 89
all 42471
imp 42472 89
imp 42473 89
all 42474
imp 42475 89
imp 42476 89
all 42477
imp 42478 89
imp 42479 89
imp 42460 42480
imp 42481 89
imp 11529 42482
imp 42483 89
imp 42439 42484
imp 42485 89
= 1899 2163
imp 42487 89
imp 16463 42488
imp 42489 89
imp 42490 89
imp 16455 42491
imp 42492 89
imp 42493 89
imp 16434 42494
imp 42495 89
imp 42496 89
all 42497
imp 42498 89
imp 42499 89
all 42500
imp 42501 89
imp 42502 89
all 42503
imp 42504 89
imp 42505 89
all 42506
imp 42507 89
imp 42508 89
all 42509
imp 42510 89
imp 42511 89
all 42512
imp 42513 89
imp 42514 89
all 42515
imp 42516 89
imp 42517 89
all 42518
imp 42519 89
imp 42520 89
all 42521
imp 42522 89
imp 42523 89
all 42524
imp 42525 89
imp 42526 89
all 42527
imp 42528 89
imp 42529 89
all 42530
imp 42531 89
imp 42532 89
all 42533
imp 42534 89
imp 16433 42535
= 3410 3172
imp 42537 89
all 42538
imp 42539 89
+ 3177 1039
= 17 42541
imp 42542 89
all 42543
imp 42544 89
imp 42545 89
imp 42540 42546
imp 42547 89
imp 42548 89
imp 3434 42549
imp 42550 89
imp 42551 89
all 42552
imp 42553 89
imp 42554 89
all 42555
imp 42556 89
= 1893 2239
imp 42558 89
all 42559
imp 42560 89
imp 42561 89
all 42562
imp 42563 89
imp 42564 89
all 42565
imp 42566 89
imp 42567 89
all 42568
imp 42569 89
imp 42570 89
all 42571
imp 42572 89
imp 42573 89
all 42574
imp 42575 89
imp 42576 89
imp 42557 42577
imp 42578 89
imp 16512 42579
imp 42580 89
imp 42536 42581
imp 42582 89
= 262 42342
imp 42584 89
all 42585
imp 42586 89
+ 42347 260
= 2126 42588
imp 42589 89
all 42590
imp 42591 89
imp 42592 89
imp 42587 42593
imp 42594 89
* 12018 1893
s 42596
= 2340 42597
imp 42598 89
all 42599
imp 42600 89
* 1 42597
+ 42602 264
= 2126 42603
imp 42604 89
all 42605
imp 42606 89
imp 42607 89
imp 42601 42608
imp 42609 89
imp 16415 42549
imp 42611 89
imp 42612 89
all 42613
imp 42614 89
imp 42615 89
all 42616
= 2447 2163
imp 42618 89
imp 16637 42619
imp 42620 89
imp 42621 89
imp 30526 42622
imp 42623 89
imp 42624 89
imp 30505 42625
imp 42626 89
imp 42627 89
all 42628
imp 42629 89
imp 42630 89
all 42631
imp 42632 89
imp 42633 89
all 42634
imp 42635 89
imp 42636 89
all 42637
imp 42638 89
imp 42639 89
all 42640
imp 42641 89
imp 42642 89
all 42643
imp 42644 89
imp 42645 89
all 42646
imp 42647 89
imp 42648 89
all 42649
imp 42650 89
imp 42651 89
all 42652
imp 42653 89
imp 42654 89
all 42655
imp 42656 89
imp 42657 89
all 42658
imp 42659 89
imp 42660 89
all 42661
imp 42662 89
imp 42663 89
all 42664
imp 42665 89
imp 30504 42666
= 3954 3481
imp 42668 89
all 42669
imp 42670 89
+ 3486 1995
= 17 42672
imp 42673 89
all 42674
imp 42675 89
imp 42676 89
imp 42671 42677
imp 42678 89
imp 42679 89
imp 11667 42680
imp 42681 89
imp 42682 89
all 42683
imp 42684 89
imp 42685 89
all 42686
imp 42687 89
= 2126 2239
imp 42689 89
all 42690
imp 42691 89
imp 42692 89
all 42693
imp 42694 89
imp 42695 89
all 42696
imp 42697 89
imp 42698 89
all 42699
imp 42700 89
imp 42701 89
all 42702
imp 42703 89
imp 42704 89
all 42705
imp 42706 89
imp 42707 89
imp 42688 42708
imp 42709 89
imp 30577 42710
imp 42711 89
imp 42667 42712
imp 42713 89
= 2071 2163
imp 42715 89
imp 33321 42716
imp 42717 89
imp 42718 89
imp 33313 42719
imp 42720 89
imp 42721 89
imp 33292 42722
imp 42723 89
imp 42724 89
all 42725
imp 42726 89
imp 42727 89
all 42728
imp 42729 89
imp 42730 89
all 42731
imp 42732 89
imp 42733 89
all 42734
imp 42735 89
imp 42736 89
all 42737
imp 42738 89
imp 42739 89
all 42740
imp 42741 89
imp 42742 89
all 42743
imp 42744 89
imp 42745 89
all 42746
imp 42747 89
imp 42748 89
all 42749
imp 42750 89
imp 42751 89
all 42752
imp 42753 89
imp 42754 89
all 42755
imp 42756 89
imp 42757 89
all 42758
imp 42759 89
imp 42760 89
all 42761
imp 42762 89
imp 33290 42763
= 3959 4499
imp 42765 89
all 42766
imp 42767 89
+ 4504 2076
= 17 42769
imp 42770 89
all 42771
imp 42772 89
imp 42773 89
imp 42768 42774
imp 42775 89
imp 42776 89
imp 11747 42777
imp 42778 89
imp 42779 89
all 42780
imp 42781 89
imp 42782 89
all 42783
imp 42784 89
= 2074 2239
imp 42786 89
all 42787
imp 42788 89
imp 42789 89
all 42790
imp 42791 89
imp 42792 89
all 42793
imp 42794 89
imp 42795 89
all 42796
imp 42797 89
imp 42798 89
all 42799
imp 42800 89
imp 42801 89
all 42802
imp 42803 89
imp 42804 89
imp 42785 42805
imp 42806 89
imp 33370 42807
imp 42808 89
imp 42764 42809
imp 42810 89
= 5 133
imp 1320 89
imp 42812 42813
imp 42814 89
* 4906 2096
s 42816
= 2093 42817
imp 42818 89
all 42819
imp 42820 89
* 1 42817
+ 42822 2091
= 1899 42823
imp 42824 89
all 42825
imp 42826 89
imp 42827 89
imp 42821 42828
imp 42829 89
imp 2142 42716
imp 42831 89
imp 42832 89
imp 42830 42833
imp 42834 89
imp 42835 89
imp 33292 42836
imp 42837 89
imp 42838 89
all 42839
imp 42840 89
imp 42841 89
all 42842
imp 42843 89
imp 42844 89
all 42845
imp 42846 89
imp 42847 89
all 42848
imp 42849 89
imp 42850 89
all 42851
imp 42852 89
imp 42853 89
all 42854
imp 42855 89
imp 42856 89
all 42857
imp 42858 89
imp 42859 89
all 42860
imp 42861 89
imp 42862 89
all 42863
imp 42864 89
imp 42865 89
all 42866
imp 42867 89
imp 42868 89
all 42869
imp 42870 89
imp 42871 89
all 42872
imp 42873 89
imp 42874 89
all 42875
imp 42876 89
imp 33290 42877
* 2044 305
s 42879
= 3410 42880
imp 42881 89
all 42882
imp 42883 89
* 1 42880
+ 42885 1039
= 473 42886
imp 42887 89
all 42888
imp 42889 89
imp 42890 89
imp 42884 42891
imp 42892 89
imp 42893 42805
imp 42894 89
imp 33370 42895
imp 42896 89
imp 42878 42897
imp 42898 89
mp 42878 3859 3859
intro 42900
intro 42901
mp 42898 3859 42902
intro 42903
dne 42904
mp 33290 42905 3859
= 33478 3150
= 2730 14445
imp 42908 89
all 42909
imp 42910 89
+ 14450 2728
= 17 42912
imp 42913 89
all 42914
imp 42915 89
imp 42916 89
imp 42911 42917
imp 42918 89
imp 42919 89
imp 12455 42920
imp 42921 89
imp 42922 89
all 42923
imp 42924 89
imp 42925 89
all 42926
imp 42927 89
= 2704 2163
imp 42929 89
imp 33495 42930
imp 42931 89
imp 42932 89
imp 42928 42933
imp 42934 89
imp 42935 89
imp 42907 42936
imp 42937 89
imp 42938 89
all 42939
imp 42940 89
imp 42941 89
all 42942
imp 42943 89
imp 42944 89
all 42945
imp 42946 89
imp 42947 89
all 42948
imp 42949 89
imp 42950 89
all 42951
imp 42952 89
imp 42953 89
all 42954
imp 42955 89
imp 42956 89
all 42957
imp 42958 89
imp 42959 89
all 42960
imp 42961 89
imp 42962 89
all 42963
imp 42964 89
imp 42965 89
all 42966
imp 42967 89
imp 42968 89
all 42969
imp 42970 89
imp 42971 89
all 42972
imp 42973 89
imp 42974 89
all 42975
imp 42976 89
= 41919 3879
imp 12516 14591
imp 42979 89
imp 42980 89
all 42981
imp 42982 89
imp 42983 89
all 42984
imp 42985 89
imp 12516 2784
imp 42987 89
imp 42988 89
all 42989
imp 42990 89
imp 42991 89
all 42992
imp 42993 89
= 3150 2163
imp 42995 89
imp 42994 42996
imp 42997 89
imp 42998 89
imp 42986 42999
imp 43000 89
imp 43001 89
imp 42978 43002
imp 43003 89
imp 43004 89
all 43005
imp 43006 89
imp 43007 89
all 43008
imp 43009 89
imp 43010 89
all 43011
imp 43012 89
imp 43013 89
all 43014
imp 43015 89
imp 43016 89
all 43017
imp 43018 89
imp 43019 89
all 43020
imp 43021 89
imp 43022 89
all 43023
imp 43024 89
imp 43025 89
all 43026
imp 43027 89
imp 43028 89
all 43029
imp 43030 89
imp 43031 89
all 43032
imp 43033 89
imp 43034 89
all 43035
imp 43036 89
imp 43037 89
all 43038
imp 43039 89
imp 43040 89
all 43041
imp 43042 89
* 5196 1893
= 43044 4294
imp 12578 20727
imp 43046 89
imp 43047 89
all 43048
imp 43049 89
imp 43050 89
all 43051
imp 43052 89
imp 12578 2784
imp 43054 89
imp 43055 89
all 43056
imp 43057 89
imp 43058 89
all 43059
imp 43060 89
= 3879 2163
imp 43062 89
imp 43061 43063
imp 43064 89
imp 43065 89
imp 43053 43066
imp 43067 89
imp 43068 89
imp 43045 43069
imp 43070 89
imp 43071 89
all 43072
imp 43073 89
imp 43074 89
all 43075
imp 43076 89
imp 43077 89
all 43078
imp 43079 89
imp 43080 89
all 43081
imp 43082 89
imp 43083 89
all 43084
imp 43085 89
imp 43086 89
all 43087
imp 43088 89
imp 43089 89
all 43090
imp 43091 89
imp 43092 89
all 43093
imp 43094 89
imp 43095 89
all 43096
imp 43097 89
imp 43098 89
all 43099
imp 43100 89
imp 43101 89
all 43102
imp 43103 89
imp 43104 89
all 43105
imp 43106 89
imp 43107 89
all 43108
imp 43109 89
= 20710 4322
imp 12632 29287
imp 43112 89
imp 43113 89
all 43114
imp 43115 89
imp 43116 89
all 43117
imp 43118 89
= 4294 2163
imp 43120 89
imp 20743 43121
imp 43122 89
imp 43123 89
imp 43119 43124
imp 43125 89
imp 43126 89
imp 43111 43127
imp 43128 89
imp 43129 89
all 43130
imp 43131 89
imp 43132 89
all 43133
imp 43134 89
imp 43135 89
all 43136
imp 43137 89
imp 43138 89
all 43139
imp 43140 89
imp 43141 89
all 43142
imp 43143 89
imp 43144 89
all 43145
imp 43146 89
imp 43147 89
all 43148
imp 43149 89
imp 43150 89
all 43151
imp 43152 89
imp 43153 89
all 43154
imp 43155 89
imp 43156 89
all 43157
imp 43158 89
imp 43159 89
all 43160
imp 43161 89
imp 43162 89
all 43163
imp 43164 89
imp 43165 89
all 43166
imp 43167 89
= 28154 5290
= 2730 24197
imp 43170 89
all 43171
imp 43172 89
+ 24202 2728
= 17 43174
imp 43175 89
all 43176
imp 43177 89
imp 43178 89
imp 43173 43179
imp 43180 89
imp 43181 89
imp 14021 43182
imp 43183 89
imp 43184 89
all 43185
imp 43186 89
imp 43187 89
all 43188
imp 43189 89
= 4322 2163
imp 43191 89
imp 28189 43192
imp 43193 89
imp 43194 89
imp 43190 43195
imp 43196 89
imp 43197 89
imp 43169 43198
imp 43199 89
imp 43200 89
all 43201
imp 43202 89
imp 43203 89
all 43204
imp 43205 89
imp 43206 89
all 43207
imp 43208 89
imp 43209 89
all 43210
imp 43211 89
imp 43212 89
all 43213
imp 43214 89
imp 43215 89
all 43216
imp 43217 89
imp 43218 89
all 43219
imp 43220 89
imp 43221 89
all 43222
imp 43223 89
imp 43224 89
all 43225
imp 43226 89
imp 43227 89
all 43228
imp 43229 89
imp 43230 89
all 43231
imp 43232 89
imp 43233 89
all 43234
imp 43235 89
imp 43236 89
all 43237
imp 43238 89
= 14220 5381
= 2730 24323
imp 43241 89
all 43242
imp 43243 89
+ 24328 2728
= 17 43245
imp 43246 89
all 43247
imp 43248 89
imp 43249 89
imp 43244 43250
imp 43251 89
imp 43252 89
imp 14161 43253
imp 43254 89
imp 43255 89
all 43256
imp 43257 89
imp 43258 89
all 43259
imp 43260 89
= 5290 2163
imp 43262 89
imp 28301 43263
imp 43264 89
imp 43265 89
imp 43261 43266
imp 43267 89
imp 43268 89
imp 43240 43269
imp 43270 89
imp 43271 89
all 43272
imp 43273 89
imp 43274 89
all 43275
imp 43276 89
imp 43277 89
all 43278
imp 43279 89
imp 43280 89
all 43281
imp 43282 89
imp 43283 89
all 43284
imp 43285 89
imp 43286 89
all 43287
imp 43288 89
imp 43289 89
all 43290
imp 43291 89
imp 43292 89
all 43293
imp 43294 89
imp 43295 89
all 43296
imp 43297 89
imp 43298 89
all 43299
imp 43300 89
imp 43301 89
all 43302
imp 43303 89
imp 43304 89
all 43305
imp 43306 89
imp 43307 89
all 43308
imp 43309 89
* 5798 1893
= 43311 3976
= 2730 24465
imp 43313 89
all 43314
imp 43315 89
+ 24470 2728
= 17 43317
imp 43318 89
all 43319
imp 43320 89
imp 43321 89
imp 43316 43322
imp 43323 89
imp 43324 89
imp 14299 43325
imp 43326 89
imp 43327 89
all 43328
imp 43329 89
imp 43330 89
all 43331
imp 43332 89
imp 14299 2784
imp 43334 89
imp 43335 89
all 43336
imp 43337 89
imp 43338 89
all 43339
imp 43340 89
= 5381 2163
imp 43342 89
imp 43341 43343
imp 43344 89
imp 43345 89
imp 43333 43346
imp 43347 89
imp 43348 89
imp 43312 43349
imp 43350 89
imp 43351 89
all 43352
imp 43353 89
imp 43354 89
all 43355
imp 43356 89
imp 43357 89
all 43358
imp 43359 89
imp 43360 89
all 43361
imp 43362 89
imp 43363 89
all 43364
imp 43365 89
imp 43366 89
all 43367
imp 43368 89
imp 43369 89
all 43370
imp 43371 89
imp 43372 89
all 43373
imp 43374 89
imp 43375 89
all 43376
imp 43377 89
imp 43378 89
all 43379
imp 43380 89
imp 43381 89
all 43382
imp 43383 89
imp 43384 89
all 43385
imp 43386 89
imp 43387 89
all 43388
imp 43389 89
* 6034 1893
= 43391 5797
= 2730 24608
imp 43393 89
all 43394
imp 43395 89
+ 24613 2728
= 17 43397
imp 43398 89
all 43399
imp 43400 89
imp 43401 89
imp 43396 43402
imp 43403 89
imp 43404 89
imp 14438 43405
imp 43406 89
imp 43407 89
all 43408
imp 43409 89
imp 43410 89
all 43411
imp 43412 89
imp 14438 2784
imp 43414 89
imp 43415 89
all 43416
imp 43417 89
imp 43418 89
all 43419
imp 43420 89
= 3976 2163
imp 43422 89
imp 43421 43423
imp 43424 89
imp 43425 89
imp 43413 43426
imp 43427 89
imp 43428 89
imp 43392 43429
imp 43430 89
imp 43431 89
all 43432
imp 43433 89
imp 43434 89
all 43435
imp 43436 89
imp 43437 89
all 43438
imp 43439 89
imp 43440 89
all 43441
imp 43442 89
imp 43443 89
all 43444
imp 43445 89
imp 43446 89
all 43447
imp 43448 89
imp 43449 89
all 43450
imp 43451 89
imp 43452 89
all 43453
imp 43454 89
imp 43455 89
all 43456
imp 43457 89
imp 43458 89
all 43459
imp 43460 89
imp 43461 89
all 43462
imp 43463 89
imp 43464 89
all 43465
imp 43466 89
imp 43467 89
all 43468
imp 43469 89
* 6247 1893
= 43471 5503
= 2730 24752
imp 43473 89
all 43474
imp 43475 89
+ 24757 2728
= 17 43477
imp 43478 89
all 43479
imp 43480 89
imp 43481 89
imp 43476 43482
imp 43483 89
imp 43484 89
imp 14575 43485
imp 43486 89
imp 43487 89
all 43488
imp 43489 89
imp 43490 89
all 43491
imp 43492 89
imp 14575 2784
imp 43494 89
imp 43495 89
all 43496
imp 43497 89
imp 43498 89
all 43499
imp 43500 89
= 5797 2163
imp 43502 89
imp 43501 43503
imp 43504 89
imp 43505 89
imp 43493 43506
imp 43507 89
imp 43508 89
imp 43472 43509
imp 43510 89
imp 43511 89
all 43512
imp 43513 89
imp 43514 89
all 43515
imp 43516 89
imp 43517 89
all 43518
imp 43519 89
imp 43520 89
all 43521
imp 43522 89
imp 43523 89
all 43524
imp 43525 89
imp 43526 89
all 43527
imp 43528 89
imp 43529 89
all 43530
imp 43531 89
imp 43532 89
all 43533
imp 43534 89
imp 43535 89
all 43536
imp 43537 89
imp 43538 89
all 43539
imp 43540 89
imp 43541 89
all 43542
imp 43543 89
imp 43544 89
all 43545
imp 43546 89
imp 43547 89
all 43548
imp 43549 89
* 6432 1893
= 43551 5696
= 2730 24897
imp 43553 89
all 43554
imp 43555 89
+ 24902 2728
= 17 43557
imp 43558 89
all 43559
imp 43560 89
imp 43561 89
imp 43556 43562
imp 43563 89
imp 43564 89
imp 14710 43565
imp 43566 89
imp 43567 89
all 43568
imp 43569 89
imp 43570 89
all 43571
imp 43572 89
imp 14710 2784
imp 43574 89
imp 43575 89
all 43576
imp 43577 89
imp 43578 89
all 43579
imp 43580 89
= 5503 2163
imp 43582 89
imp 43581 43583
imp 43584 89
imp 43585 89
imp 43573 43586
imp 43587 89
imp 43588 89
imp 43552 43589
imp 43590 89
imp 43591 89
all 43592
imp 43593 89
imp 43594 89
all 43595
imp 43596 89
imp 43597 89
all 43598
imp 43599 89
imp 43600 89
all 43601
imp 43602 89
imp 43603 89
all 43604
imp 43605 89
imp 43606 89
all 43607
imp 43608 89
imp 43609 89
all 43610
imp 43611 89
imp 43612 89
all 43613
imp 43614 89
imp 43615 89
all 43616
imp 43617 89
imp 43618 89
all 43619
imp 43620 89
imp 43621 89
all 43622
imp 43623 89
imp 43624 89
all 43625
imp 43626 89
imp 43627 89
all 43628
imp 43629 89
* 6594 1893
= 43631 5933
= 2730 25040
imp 43633 89
all 43634
imp 43635 89
+ 25045 2728
= 17 43637
imp 43638 89
all 43639
imp 43640 89
imp 43641 89
imp 43636 43642
imp 43643 89
imp 43644 89
imp 14812 43645
imp 43646 89
imp 43647 89
all 43648
imp 43649 89
imp 43650 89
all 43651
imp 43652 89
imp 14812 2784
imp 43654 89
imp 43655 89
all 43656
imp 43657 89
imp 43658 89
all 43659
imp 43660 89
= 5696 2163
imp 43662 89
imp 43661 43663
imp 43664 89
imp 43665 89
imp 43653 43666
imp 43667 89
imp 43668 89
imp 43632 43669
imp 43670 89
imp 43671 89
all 43672
imp 43673 89
imp 43674 89
all 43675
imp 43676 89
imp 43677 89
all 43678
imp 43679 89
imp 43680 89
all 43681
imp 43682 89
imp 43683 89
all 43684
imp 43685 89
imp 43686 89
all 43687
imp 43688 89
imp 43689 89
all 43690
imp 43691 89
imp 43692 89
all 43693
imp 43694 89
imp 43695 89
all 43696
imp 43697 89
imp 43698 89
all 43699
imp 43700 89
imp 43701 89
all 43702
imp 43703 89
imp 43704 89
all 43705
imp 43706 89
imp 43707 89
all 43708
imp 43709 89
* 13990 1893
= 43711 6170
* 14407 9105
s 43713
= 2340 43714
imp 43715 89
all 43716
imp 43717 89
* 1 43714
+ 43719 264
= 9183 43720
imp 43721 89
all 43722
imp 43723 89
imp 43724 89
imp 43718 43725
imp 43726 89
= 2730 25181
imp 43728 89
all 43729
imp 43730 89
+ 25186 2728
= 17 43732
imp 43733 89
all 43734
imp 43735 89
imp 43736 89
imp 43731 43737
imp 43738 89
imp 43739 89
imp 43727 43740
imp 43741 89
imp 43742 89
all 43743
imp 43744 89
imp 43745 89
all 43746
imp 43747 89
imp 43727 2784
imp 43749 89
imp 43750 89
all 43751
imp 43752 89
imp 43753 89
all 43754
imp 43755 89
= 5933 2163
imp 43757 89
imp 43756 43758
imp 43759 89
imp 43760 89
imp 43748 43761
imp 43762 89
imp 43763 89
imp 43712 43764
imp 43765 89
imp 43766 89
all 43767
imp 43768 89
imp 43769 89
all 43770
imp 43771 89
imp 43772 89
all 43773
imp 43774 89
imp 43775 89
all 43776
imp 43777 89
imp 43778 89
all 43779
imp 43780 89
imp 43781 89
all 43782
imp 43783 89
imp 43784 89
all 43785
imp 43786 89
imp 43787 89
all 43788
imp 43789 89
imp 43790 89
all 43791
imp 43792 89
imp 43793 89
all 43794
imp 43795 89
imp 43796 89
all 43797
imp 43798 89
imp 43799 89
all 43800
imp 43801 89
imp 43802 89
all 43803
imp 43804 89
* 14130 1893
= 43806 6376
* 14544 9183
s 43808
= 2340 43809
imp 43810 89
all 43811
imp 43812 89
* 1 43809
+ 43814 264
= 9262 43815
imp 43816 89
all 43817
imp 43818 89
imp 43819 89
imp 43813 43820
imp 43821 89
= 2730 25320
imp 43823 89
all 43824
imp 43825 89
+ 25325 2728
= 17 43827
imp 43828 89
all 43829
imp 43830 89
imp 43831 89
imp 43826 43832
imp 43833 89
imp 43834 89
imp 43822 43835
imp 43836 89
imp 43837 89
all 43838
imp 43839 89
imp 43840 89
all 43841
imp 43842 89
imp 43822 2784
imp 43844 89
imp 43845 89
all 43846
imp 43847 89
imp 43848 89
all 43849
imp 43850 89
= 6170 2163
imp 43852 89
imp 43851 43853
imp 43854 89
imp 43855 89
imp 43843 43856
imp 43857 89
imp 43858 89
imp 43807 43859
imp 43860 89
imp 43861 89
all 43862
imp 43863 89
imp 43864 89
all 43865
imp 43866 89
imp 43867 89
all 43868
imp 43869 89
imp 43870 89
all 43871
imp 43872 89
imp 43873 89
all 43874
imp 43875 89
imp 43876 89
all 43877
imp 43878 89
imp 43879 89
all 43880
imp 43881 89
imp 43882 89
all 43883
imp 43884 89
imp 43885 89
all 43886
imp 43887 89
imp 43888 89
all 43889
imp 43890 89
imp 43891 89
all 43892
imp 43893 89
imp 43894 89
all 43895
imp 43896 89
imp 43897 89
all 43898
imp 43899 89
* 13990 3879
= 43901 6170
= 2768 14577
imp 43903 89
all 43904
imp 43905 89
+ 14582 2766
= 17 43907
imp 43908 89
all 43909
imp 43910 89
imp 43911 89
imp 43906 43912
imp 43913 89
imp 43914 89
imp 43727 43915
imp 43916 89
imp 43917 89
all 43918
imp 43919 89
imp 43920 89
all 43921
imp 43922 89
imp 43923 43758
imp 43924 89
imp 43925 89
imp 43748 43926
imp 43927 89
imp 43928 89
imp 43902 43929
imp 43930 89
imp 43931 89
all 43932
imp 43933 89
imp 43934 89
all 43935
imp 43936 89
imp 43937 89
all 43938
imp 43939 89
imp 43940 89
all 43941
imp 43942 89
imp 43943 89
all 43944
imp 43945 89
imp 43946 89
all 43947
imp 43948 89
imp 43949 89
all 43950
imp 43951 89
imp 43952 89
all 43953
imp 43954 89
imp 43955 89
all 43956
imp 43957 89
imp 43958 89
all 43959
imp 43960 89
imp 43961 89
all 43962
imp 43963 89
imp 43964 89
all 43965
imp 43966 89
spec 43898 1893 3859
* 6594 3150
= 43969 5933
= 21868 25040
imp 43971 89
all 43972
imp 43973 89
+ 25045 21866
= 17 43975
imp 43976 89
all 43977
imp 43978 89
imp 43979 89
imp 43974 43980
imp 43981 89
imp 43982 89
imp 14812 43983
imp 43984 89
imp 43985 89
all 43986
imp 43987 89
imp 43988 89
all 43989
imp 43990 89
= 2768 14445
imp 43992 89
all 43993
imp 43994 89
+ 14450 2766
= 17 43996
imp 43997 89
all 43998
imp 43999 89
imp 44000 89
imp 43995 44001
imp 44002 89
imp 44003 89
imp 14812 44004
imp 44005 89
imp 44006 89
all 44007
imp 44008 89
imp 44009 89
all 44010
imp 44011 89
+ 37705 2160
* 44013 44013
+ 44014 37705
= 5696 44015
imp 44016 89
imp 44012 44017
imp 44018 89
imp 44019 89
imp 43991 44020
imp 44021 89
imp 44022 89
imp 43970 44023
imp 44024 89
imp 44025 89
all 44026
imp 44027 89
imp 44028 89
all 44029
imp 44030 89
imp 44031 89
all 44032
imp 44033 89
imp 44034 89
all 44035
imp 44036 89
imp 44037 89
all 44038
imp 44039 89
imp 44040 89
all 44041
imp 44042 89
imp 44043 89
all 44044
imp 44045 89
imp 44046 89
all 44047
imp 44048 89
imp 44049 89
all 44050
imp 44051 89
imp 44052 89
all 44053
imp 44054 89
imp 44055 89
all 44056
imp 44057 89
spec 43965 2076 3859
* 6432 2704
= 44060 5696
= 21773 24897
imp 44062 89
all 44063
imp 44064 89
+ 24902 21771
= 17 44066
imp 44067 89
all 44068
imp 44069 89
imp 44070 89
imp 44065 44071
imp 44072 89
imp 44073 89
imp 14710 44074
imp 44075 89
imp 44076 89
all 44077
imp 44078 89
imp 44079 89
all 44080
imp 44081 89
= 2768 14309
imp 44083 89
all 44084
imp 44085 89
+ 14314 2766
= 17 44087
imp 44088 89
all 44089
imp 44090 89
imp 44091 89
imp 44086 44092
imp 44093 89
imp 44094 89
imp 14710 44095
imp 44096 89
imp 44097 89
all 44098
imp 44099 89
imp 44100 89
all 44101
imp 44102 89
* 2071 148
* 2447 305
+ 44105 2157
* 44106 44106
+ 44107 44105
+ 44104 44108
* 44109 44109
+ 44110 44104
= 5503 44111
imp 44112 89
imp 44103 44113
imp 44114 89
imp 44115 89
imp 44082 44116
imp 44117 89
imp 44118 89
imp 44061 44119
imp 44120 89
imp 44121 89
all 44122
imp 44123 89
imp 44124 89
all 44125
imp 44126 89
imp 44127 89
all 44128
imp 44129 89
imp 44130 89
all 44131
imp 44132 89
imp 44133 89
all 44134
imp 44135 89
imp 44136 89
all 44137
imp 44138 89
imp 44139 89
all 44140
imp 44141 89
imp 44142 89
all 44143
imp 44144 89
imp 44145 89
all 44146
imp 44147 89
imp 44148 89
all 44149
imp 44150 89
spec 44056 1995 3859
* 6247 2071
= 44153 5503
= 21675 24752
imp 44155 89
all 44156
imp 44157 89
+ 24757 21673
= 17 44159
imp 44160 89
all 44161
imp 44162 89
imp 44163 89
imp 44158 44164
imp 44165 89
imp 44166 89
imp 14575 44167
imp 44168 89
imp 44169 89
all 44170
imp 44171 89
imp 44172 89
all 44173
imp 44174 89
= 2768 5418
imp 44176 89
all 44177
imp 44178 89
+ 5423 2766
= 17 44180
imp 44181 89
all 44182
imp 44183 89
imp 44184 89
imp 44179 44185
imp 44186 89
imp 44187 89
imp 14575 44188
imp 44189 89
imp 44190 89
all 44191
imp 44192 89
imp 44193 89
all 44194
imp 44195 89
* 2447 148
* 1899 305
+ 13078 2154
* 44199 44199
+ 44200 13078
+ 44198 44201
* 44202 44202
+ 44203 44198
+ 44197 44204
* 44205 44205
+ 44206 44197
= 5797 44207
imp 44208 89
imp 44196 44209
imp 44210 89
imp 44211 89
imp 44175 44212
imp 44213 89
imp 44214 89
imp 44154 44215
imp 44216 89
imp 44217 89
all 44218
imp 44219 89
imp 44220 89
all 44221
imp 44222 89
imp 44223 89
all 44224
imp 44225 89
imp 44226 89
all 44227
imp 44228 89
imp 44229 89
all 44230
imp 44231 89
imp 44232 89
all 44233
imp 44234 89
imp 44235 89
all 44236
imp 44237 89
imp 44238 89
all 44239
imp 44240 89
imp 44241 89
all 44242
imp 44243 89
spec 44149 1039 3859
* 6034 2447
= 44246 5797
= 21575 24608
imp 44248 89
all 44249
imp 44250 89
+ 24613 21573
= 17 44252
imp 44253 89
all 44254
imp 44255 89
imp 44256 89
imp 44251 44257
imp 44258 89
imp 44259 89
imp 14438 44260
imp 44261 89
imp 44262 89
all 44263
imp 44264 89
imp 44265 89
all 44266
imp 44267 89
= 2768 5340
imp 44269 89
all 44270
imp 44271 89
+ 5345 2766
= 17 44273
imp 44274 89
all 44275
imp 44276 89
imp 44277 89
imp 44272 44278
imp 44279 89
imp 44280 89
imp 14438 44281
imp 44282 89
imp 44283 89
all 44284
imp 44285 89
imp 44286 89
all 44287
imp 44288 89
* 1899 148
+ 3627 133
+ 44291 2151
* 44292 44292
+ 44293 44291
+ 13022 44294
* 44295 44295
+ 44296 13022
+ 37778 44297
* 44298 44298
+ 44299 37778
+ 44290 44300
* 44301 44301
+ 44302 44290
= 3976 44303
imp 44304 89
imp 44289 44305
imp 44306 89
imp 44307 89
imp 44268 44308
imp 44309 89
imp 44310 89
imp 44247 44311
imp 44312 89
imp 44313 89
all 44314
imp 44315 89
imp 44316 89
all 44317
imp 44318 89
imp 44319 89
all 44320
imp 44321 89
imp 44322 89
all 44323
imp 44324 89
imp 44325 89
all 44326
imp 44327 89
imp 44328 89
all 44329
imp 44330 89
imp 44331 89
all 44332
imp 44333 89
imp 44334 89
all 44335
imp 44336 89
spec 44242 536 3859
* 5798 1899
= 44339 3976
= 21474 24465
imp 44341 89
all 44342
imp 44343 89
+ 24470 21472
= 17 44345
imp 44346 89
all 44347
imp 44348 89
imp 44349 89
imp 44344 44350
imp 44351 89
imp 44352 89
imp 14299 44353
imp 44354 89
imp 44355 89
all 44356
imp 44357 89
imp 44358 89
all 44359
imp 44360 89
= 2768 5250
imp 44362 89
all 44363
imp 44364 89
+ 5255 2766
= 17 44366
imp 44367 89
all 44368
imp 44369 89
imp 44370 89
imp 44365 44371
imp 44372 89
imp 44373 89
imp 14299 44374
imp 44375 89
imp 44376 89
all 44377
imp 44378 89
imp 44379 89
all 44380
imp 44381 89
* 2096 148
* 2033 305
+ 2094 133
+ 4271 2148
* 44386 44386
+ 44387 4271
+ 44385 44388
* 44389 44389
+ 44390 44385
+ 20598 44391
* 44392 44392
+ 44393 20598
+ 44384 44394
* 44395 44395
+ 44396 44384
+ 44383 44397
* 44398 44398
+ 44399 44383
= 5381 44400
imp 44401 89
imp 44382 44402
imp 44403 89
imp 44404 89
imp 44361 44405
imp 44406 89
imp 44407 89
imp 44340 44408
imp 44409 89
imp 44410 89
all 44411
imp 44412 89
imp 44413 89
all 44414
imp 44415 89
imp 44416 89
all 44417
imp 44418 89
imp 44419 89
all 44420
imp 44421 89
imp 44422 89
all 44423
imp 44424 89
imp 44425 89
all 44426
imp 44427 89
imp 44428 89
all 44429
imp 44430 89
spec 44335 479 3859
* 5459 2096
= 44433 5381
= 21371 24323
imp 44435 89
all 44436
imp 44437 89
+ 24328 13238
= 17 44439
imp 44440 89
all 44441
imp 44442 89
imp 44443 89
imp 44438 44444
imp 44445 89
imp 44446 89
imp 14161 44447
imp 44448 89
imp 44449 89
all 44450
imp 44451 89
imp 44452 89
all 44453
imp 44454 89
imp 14161 7487
imp 44456 89
imp 44457 89
all 44458
imp 44459 89
imp 44460 89
all 44461
imp 44462 89
+ 2074 133
+ 1893 5
+ 4235 44465
* 44466 44466
+ 44467 4235
+ 44464 44468
* 44469 44469
+ 44470 44464
+ 20553 44471
* 44472 44472
+ 44473 20553
+ 37355 44474
* 44475 44475
+ 44476 37355
+ 37776 44477
* 44478 44478
+ 44479 37776
= 5290 44480
imp 44481 89
imp 44463 44482
imp 44483 89
imp 44484 89
imp 44455 44485
imp 44486 89
imp 44487 89
imp 44434 44488
imp 44489 89
imp 44490 89
all 44491
imp 44492 89
imp 44493 89
all 44494
imp 44495 89
imp 44496 89
all 44497
imp 44498 89
imp 44499 89
all 44500
imp 44501 89
imp 44502 89
all 44503
imp 44504 89
imp 44505 89
all 44506
imp 44507 89
spec 44429 473 3859
* 5382 2033
= 44510 5290
= 21286 24197
imp 44512 89
all 44513
imp 44514 89
+ 24202 13224
= 17 44516
imp 44517 89
all 44518
imp 44519 89
imp 44520 89
imp 44515 44521
imp 44522 89
imp 44523 89
imp 14021 44524
imp 44525 89
imp 44526 89
all 44527
imp 44528 89
imp 44529 89
all 44530
imp 44531 89
imp 14021 12529
imp 44533 89
imp 44534 89
all 44535
imp 44536 89
imp 44537 89
all 44538
imp 44539 89
* 3627 148
+ 2126 133
+ 2076 5
+ 4166 44543
* 44544 44544
+ 44545 4166
+ 44542 44546
* 44547 44547
+ 44548 44542
+ 20507 44549
* 44550 44550
+ 44551 20507
+ 19194 44552
* 44553 44553
+ 44554 19194
+ 44541 44555
* 44556 44556
+ 44557 44541
= 4322 44558
imp 44559 89
imp 44540 44560
imp 44561 89
imp 44562 89
imp 44532 44563
imp 44564 89
imp 44565 89
imp 44511 44566
imp 44567 89
imp 44568 89
all 44569
imp 44570 89
imp 44571 89
all 44572
imp 44573 89
imp 44574 89
all 44575
imp 44576 89
imp 44577 89
all 44578
imp 44579 89
imp 44580 89
all 44581
imp 44582 89
spec 44506 305 3859
* 5291 3627
= 44585 4322
= 21202 24059
imp 44587 89
all 44588
imp 44589 89
+ 24064 11478
= 17 44591
imp 44592 89
all 44593
imp 44594 89
imp 44595 89
imp 44590 44596
imp 44597 89
imp 44598 89
imp 12632 44599
imp 44600 89
imp 44601 89
all 44602
imp 44603 89
imp 44604 89
all 44605
imp 44606 89
imp 12632 12468
imp 44608 89
imp 44609 89
all 44610
imp 44611 89
imp 44612 89
all 44613
imp 44614 89
* 2094 536
+ 1893 133
+ 1995 5
+ 4176 44618
* 44619 44619
+ 44620 4176
+ 44617 44621
* 44622 44622
+ 44623 44617
+ 20459 44624
* 44625 44625
+ 44626 20459
+ 19187 44627
* 44628 44628
+ 44629 19187
+ 44616 44630
* 44631 44631
+ 44632 44616
= 4294 44633
imp 44634 89
imp 44615 44635
imp 44636 89
imp 44637 89
imp 44607 44638
imp 44639 89
imp 44640 89
imp 44586 44641
imp 44642 89
imp 44643 89
all 44644
imp 44645 89
imp 44646 89
all 44647
imp 44648 89
imp 44649 89
all 44650
imp 44651 89
imp 44652 89
all 44653
imp 44654 89
spec 44581 148 3859
* 5196 2094
= 44657 4294
= 21120 20713
imp 44659 89
all 44660
imp 44661 89
+ 20718 20824
= 17 44663
imp 44664 89
all 44665
imp 44666 89
imp 44667 89
imp 44662 44668
imp 44669 89
imp 44670 89
imp 12578 44671
imp 44672 89
imp 44673 89
all 44674
imp 44675 89
imp 44676 89
all 44677
imp 44678 89
imp 12578 12408
imp 44680 89
imp 44681 89
all 44682
imp 44683 89
imp 44684 89
all 44685
imp 44686 89
* 2074 479
+ 2076 473
+ 1039 5
+ 3313 44690
* 44691 44691
+ 44692 3313
+ 44689 44693
* 44694 44694
+ 44695 44689
+ 20247 44696
* 44697 44697
+ 44698 20247
+ 3708 44699
* 44700 44700
+ 44701 3708
+ 44688 44702
* 44703 44703
+ 44704 44688
= 3879 44705
imp 44706 89
imp 44687 44707
imp 44708 89
imp 44709 89
imp 44679 44710
imp 44711 89
imp 44712 89
imp 44658 44713
imp 44714 89
imp 44715 89
all 44716
imp 44717 89
imp 44718 89
all 44719
imp 44720 89
imp 44721 89
all 44722
imp 44723 89
spec 44653 133 3859
* 5100 2074
= 44726 3879
= 21045 14577
imp 44728 89
all 44729
imp 44730 89
+ 14582 21043
= 17 44732
imp 44733 89
all 44734
imp 44735 89
imp 44736 89
imp 44731 44737
imp 44738 89
imp 44739 89
imp 12516 44740
imp 44741 89
imp 44742 89
all 44743
imp 44744 89
imp 44745 89
all 44746
imp 44747 89
imp 12516 12349
imp 44749 89
imp 44750 89
all 44751
imp 44752 89
imp 44753 89
all 44754
imp 44755 89
* 2126 473
* 1893 479
+ 3323 13000
* 44759 44759
+ 44760 3323
+ 12168 44761
* 44762 44762
+ 44763 12168
+ 12182 44764
* 44765 44765
+ 44766 12182
+ 44758 44767
* 44768 44768
+ 44769 44758
+ 44757 44770
* 44771 44771
+ 44772 44757
= 3150 44773
imp 44774 89
imp 44756 44775
imp 44776 89
imp 44777 89
imp 44748 44778
imp 44779 89
imp 44780 89
imp 44727 44781
imp 44782 89
imp 44783 89
all 44784
imp 44785 89
imp 44786 89
all 44787
imp 44788 89
spec 44722 17 3859
* 5002 2126
= 44791 3150
= 4751 14445
imp 44793 89
all 44794
imp 44795 89
+ 14450 4749
= 17 44797
imp 44798 89
all 44799
imp 44800 89
imp 44801 89
imp 44796 44802
imp 44803 89
imp 44804 89
imp 12455 44805
imp 44806 89
imp 44807 89
all 44808
imp 44809 89
imp 44810 89
all 44811
imp 44812 89
imp 12455 12291
imp 44814 89
imp 44815 89
all 44816
imp 44817 89
imp 44818 89
all 44819
imp 44820 89
+ 4446 11190
* 44822 44822
+ 44823 4446
+ 13057 44824
* 44825 44825
+ 44826 13057
+ 13113 44827
* 44828 44828
+ 44829 13113
+ 13169 44830
* 44831 44831
+ 44832 13169
+ 13225 44833
* 44834 44834
+ 44835 13225
= 2704 44836
imp 44837 89
imp 44821 44838
imp 44839 89
imp 44840 89
imp 44813 44841
imp 44842 89
imp 44843 89
imp 44792 44844
imp 44845 89
imp 44846 89
all 44847
imp 44848 89
spec 44787 5 3859
spec 44847 1 3859
mp 33292 3859 3859
+ 2447 5
* 44853 44853
+ 44854 2447
s 44855
+ 44856 1
= 44857 12323
imp 44858 89
all 44859
imp 44860 89
+ 12328 44855
= 3976 44862
imp 44863 89
all 44864
imp 44865 89
imp 44866 89
imp 44861 44867
imp 44868 89
= 13694 5418
imp 44870 89
all 44871
imp 44872 89
+ 5423 13692
= 2447 44874
imp 44875 89
all 44876
imp 44877 89
imp 44878 89
imp 44873 44879
imp 44880 89
imp 44881 89
imp 44869 44882
imp 44883 89
imp 44884 89
all 44885
imp 44886 89
spec 33311 2096 3859
s 24181
+ 44889 1
= 44890 5388
imp 44891 89
all 44892
imp 44893 89
+ 5393 24181
= 5381 44895
imp 44896 89
all 44897
imp 44898 89
imp 44899 89
imp 44894 44900
imp 44901 89
imp 42830 89
imp 44902 44903
imp 44904 89
spec 44885 2033 3859
mp 44902 3859 3859
mp 42830 44907 3859
intro 44908
mp 44905 44906 44909
intro 44910
mp 44887 44888 44911
intro 44912
mp 33313 3859 44913
s 9548
+ 44915 1
= 44916 4063
imp 44917 89
all 44918
imp 44919 89
+ 4068 9548
= 2447 44921
imp 44922 89
all 44923
imp 44924 89
imp 44925 89
imp 44920 44926
imp 44927 89
imp 44928 89
imp 44869 44929
imp 44930 89
imp 44931 89
all 44932
imp 44933 89
spec 33319 2096 3859
imp 2142 89
imp 44902 44936
imp 44937 89
spec 44932 2033 3859
mp 2142 44907 3859
intro 44940
mp 44938 44939 44941
intro 44942
mp 44934 44935 44943
intro 44944
mp 33321 3859 44945
mp 42715 44946 3859
intro 44947
mp 42718 44914 44948
intro 44949
mp 42721 44852 44950
intro 44951
mp 42724 44851 44952
intro 44953
mp 44849 44850 44954
intro 44955
mp 44789 44790 44956
intro 44957
mp 44724 44725 44958
intro 44959
mp 44655 44656 44960
intro 44961
mp 44583 44584 44962
intro 44963
mp 44508 44509 44964
intro 44965
mp 44431 44432 44966
intro 44967
mp 44337 44338 44968
intro 44969
mp 44244 44245 44970
intro 44971
mp 44151 44152 44972
intro 44973
mp 44058 44059 44974
intro 44975
mp 43967 43968 44976
intro 44977
intro 44978
mp 42715 3859 3859
intro 44980
intro 44981
mp 42831 3859 44982
intro 44983
dne 44984
mp 42715 44979 44985
intro 44986
mp 2142 3859 3859
intro 44988
intro 44989
mp 42831 3859 44990
intro 44991
dne 44992
mp 2142 44987 44993
intro 44994
mp 42832 3859 3859
intro 44996
intro 44997
mp 42834 3859 44998
intro 44999
dne 45000
mp 42832 44995 45001
intro 45002
mp 42830 3859 3859
intro 45004
intro 45005
mp 42834 3859 45006
intro 45007
dne 45008
mp 42830 45003 45009
intro 45010
mp 42835 3859 3859
intro 45012
intro 45013
mp 42837 3859 45014
intro 45015
dne 45016
mp 42835 45011 45017
intro 45018
intro 44852
intro 45020
mp 42837 3859 45021
intro 45022
dne 45023
mp 33292 45019 45024
intro 45025
mp 42838 45026 3859
mp 43900 3859 45027
intro 45028
gen 45029
mp 42840 3859 45030
intro 45031
dne 45032
mp 43805 3859 45033
intro 45034
gen 45035
mp 42843 3859 45036
intro 45037
dne 45038
mp 43710 3859 45039
intro 45040
gen 45041
mp 42846 3859 45042
intro 45043
dne 45044
mp 43630 3859 45045
intro 45046
gen 45047
mp 42849 3859 45048
intro 45049
dne 45050
mp 43550 3859 45051
intro 45052
gen 45053
mp 42852 3859 45054
intro 45055
dne 45056
mp 43470 3859 45057
intro 45058
gen 45059
mp 42855 3859 45060
intro 45061
dne 45062
mp 43390 3859 45063
intro 45064
gen 45065
mp 42858 3859 45066
intro 45067
dne 45068
mp 43310 3859 45069
intro 45070
gen 45071
mp 42861 3859 45072
intro 45073
dne 45074
mp 43239 3859 45075
intro 45076
gen 45077
mp 42864 3859 45078
intro 45079
dne 45080
mp 43168 3859 45081
intro 45082
gen 45083
mp 42867 3859 45084
intro 45085
dne 45086
mp 43110 3859 45087
intro 45088
gen 45089
mp 42870 3859 45090
intro 45091
dne 45092
mp 43043 3859 45093
intro 45094
gen 45095
mp 42873 3859 45096
intro 45097
dne 45098
mp 42977 3859 45099
intro 45100
gen 45101
mp 42876 42906 45102
intro 45103
dne 45104
intro 45105
mp 42764 3859 45106
* 31693 31693
+ 45108 479
s 45109
+ 45110 1
= 45111 11654
imp 45112 89
all 45113
imp 45114 89
+ 11659 45109
= 3627 45116
imp 45117 89
all 45118
imp 45119 89
imp 45120 89
imp 45115 45121
imp 45122 89
= 479 42672
imp 45124 89
all 45125
imp 45126 89
imp 45127 89
imp 42671 45128
imp 45129 89
imp 45130 89
imp 45123 45131
imp 45132 89
imp 45133 89
all 45134
imp 45135 89
spec 42783 305 3859
s 13400
+ 45138 1
= 45139 3421
imp 45140 89
all 45141
imp 45142 89
+ 3426 13400
= 2094 45144
imp 45145 89
all 45146
imp 45147 89
imp 45148 89
imp 45143 45149
imp 45150 89
imp 42893 89
imp 45151 45152
imp 45153 89
spec 45134 148 3859
mp 45151 3859 3859
mp 42893 45156 3859
intro 45157
mp 45154 45155 45158
intro 45159
mp 45136 45137 45160
intro 45161
mp 42785 3859 45162
mp 42804 45163 3859
intro 45164
intro 45165
mp 42804 3859 3859
intro 45167
intro 45168
mp 42894 3859 45169
intro 45170
dne 45171
mp 42804 45166 45172
intro 45173
mp 42893 3859 3859
intro 45175
intro 45176
mp 42894 3859 45177
intro 45178
dne 45179
mp 42893 45174 45180
intro 45181
mp 42896 3859 3859
intro 45183
intro 45184
mp 42898 3859 45185
intro 45186
dne 45187
mp 33370 45188 3859
mp 42895 45182 45189
intro 45190
mp 42808 45107 45191
intro 45192
intro 45193
* 2044 133
s 45195
= 3410 45196
imp 45197 89
all 45198
imp 45199 89
* 1 45196
+ 45201 1039
= 148 45202
imp 45203 89
all 45204
imp 45205 89
imp 45206 89
imp 45200 45207
imp 45208 89
* 3419 148
s 45210
= 7 45211
imp 45212 89
all 45213
imp 45214 89
* 1 45211
+ 45216 5
= 305 45217
imp 45218 89
all 45219
imp 45220 89
imp 45221 89
imp 45215 45222
imp 45223 89
= 33463 2076
imp 45225 89
all 45226
imp 45227 89
imp 45228 89
imp 33467 45229
imp 45230 89
imp 45231 89
imp 33462 45232
imp 45233 89
* 5002 1899
s 45235
= 2093 45236
imp 45237 89
all 45238
imp 45239 89
* 1 45236
+ 45241 2091
= 2447 45242
imp 45243 89
all 45244
imp 45245 89
imp 45246 89
imp 45240 45247
imp 45248 89
* 2127 1899
s 45250
= 2125 45251
imp 45252 89
all 45253
imp 45254 89
* 1 45251
+ 45256 2123
= 2447 45257
imp 45258 89
all 45259
imp 45260 89
imp 45261 89
imp 45255 45262
imp 45263 89
imp 45264 2165
imp 45265 89
imp 45266 89
imp 45249 45267
imp 45268 89
imp 45269 89
imp 42907 45270
imp 45271 89
imp 45272 89
all 45273
imp 45274 89
imp 45275 89
all 45276
imp 45277 89
imp 45278 89
all 45279
imp 45280 89
imp 45281 89
all 45282
imp 45283 89
imp 45284 89
all 45285
imp 45286 89
imp 45287 89
all 45288
imp 45289 89
imp 45290 89
all 45291
imp 45292 89
imp 45293 89
all 45294
imp 45295 89
imp 45296 89
all 45297
imp 45298 89
imp 45299 89
all 45300
imp 45301 89
imp 45302 89
all 45303
imp 45304 89
imp 45305 89
all 45306
imp 45307 89
imp 45308 89
all 45309
imp 45310 89
imp 45234 45311
imp 45234 89
* 3419 473
s 45314
= 7 45315
imp 45316 89
all 45317
imp 45318 89
* 1 45315
+ 45320 5
= 479 45321
imp 45322 89
all 45323
imp 45324 89
imp 45325 89
imp 45319 45326
imp 45327 89
imp 45328 2259
imp 45329 89
imp 45313 45330
imp 45331 89
imp 45312 45332
imp 45333 89
imp 45224 45334
imp 11798 45335
* 2095 2447
s 45337
= 2093 45338
imp 45339 89
all 45340
imp 45341 89
* 1 45338
+ 45343 2091
= 2071 45344
imp 45345 89
all 45346
imp 45347 89
imp 45348 89
imp 45342 45349
imp 45350 89
* 2127 2447
s 45352
= 2125 45353
imp 45354 89
all 45355
imp 45356 89
* 1 45353
+ 45358 2123
= 2071 45359
imp 45360 89
all 45361
imp 45362 89
imp 45363 89
imp 45357 45364
imp 45365 89
imp 45366 2165
imp 45367 89
imp 45368 89
imp 45351 45369
imp 45370 89
imp 45371 89
imp 41920 45372
imp 45373 89
imp 45374 89
all 45375
imp 45376 89
imp 45377 89
all 45378
imp 45379 89
imp 45380 89
all 45381
imp 45382 89
imp 45383 89
all 45384
imp 45385 89
imp 45386 89
all 45387
imp 45388 89
imp 45389 89
all 45390
imp 45391 89
imp 45392 89
all 45393
imp 45394 89
imp 45395 89
all 45396
imp 45397 89
imp 45398 89
all 45399
imp 45400 89
imp 45401 89
all 45402
imp 45403 89
imp 45404 89
all 45405
imp 45406 89
imp 45407 89
all 45408
imp 45409 89
imp 45410 89
all 45411
imp 45412 89
imp 41918 45413
imp 1015 2259
imp 45415 89
imp 41963 45416
imp 45417 89
imp 45414 45418
imp 45419 89
imp 2227 45420
imp 9999 45421
all 45422
spec 45423 1039 3859
spec 45336 536 45424
mp 11720 45425 3859
= 305 42672
imp 45427 89
all 45428
imp 45429 89
imp 45430 89
imp 42671 45431
imp 45432 89
* 3419 17
s 45434
= 3954 45435
imp 45436 89
all 45437
imp 45438 89
* 1 45435
+ 45440 1995
= 5 45441
imp 45442 89
all 45443
imp 45444 89
imp 45445 89
imp 45439 45446
imp 45447 89
subst 45448 5 133 3859 3859
subst 45433 1 17 3859 45449
mp 45209 45426 45450
mp 42899 45194 45451
intro 45452
mp 1320 3859 3859
intro 45454
intro 45455
mp 42814 3859 45456
intro 45457
dne 45458
mp 1320 45453 45459
intro 45460
mp 42812 3859 3859
intro 45462
intro 45463
mp 42814 3859 45464
intro 45465
dne 45466
mp 42812 45461 45467
intro 45468
= 278 276
* 149 149
+ 45471 148
= 264 45472
= 17 148
imp 45474 208
imp 45475 89
imp 45473 45476
* 154 154
+ 45478 148
= 45479 278
= 148 5
imp 45481 288
imp 45482 89
imp 45480 45483
all 45484
all 45485
spec 294 5 3859
spec 45486 1 45487
spec 292 133 45488
spec 45477 17 45489
= 262 16402
imp 45491 89
all 45492
imp 45493 89
+ 16407 260
= 2094 45495
imp 45496 89
all 45497
imp 45498 89
imp 45499 89
imp 45494 45500
imp 45501 89
s 276
+ 45503 1
= 45504 16568
imp 45505 89
all 45506
imp 45507 89
+ 16573 276
= 3627 45509
imp 45510 89
all 45511
imp 45512 89
imp 45513 89
imp 45508 45514
imp 45515 89
= 7 16568
imp 45517 89
all 45518
imp 45519 89
+ 16573 5
= 3627 45521
imp 45522 89
all 45523
imp 45524 89
imp 45525 89
imp 45520 45526
imp 45527 89
= 264 1
imp 45528 45529
imp 45516 45530
= 190 33239
imp 45532 89
all 45533
imp 45534 89
+ 33244 17
= 2033 45536
imp 45537 89
all 45538
imp 45539 89
imp 45540 89
imp 45535 45541
imp 45542 89
= 7 33239
imp 45544 89
all 45545
imp 45546 89
+ 33244 5
= 2033 45548
imp 45549 89
all 45550
imp 45551 89
imp 45552 89
imp 45547 45553
imp 45554 89
imp 45555 125
imp 45543 45556
all 45557
= 7 10486
imp 45559 89
all 45560
imp 45561 89
+ 10491 5
= 2096 45563
imp 45564 89
all 45565
imp 45566 89
imp 45567 89
imp 45562 45568
imp 45569 89
imp 45570 125
imp 10499 45571
all 45572
all 45573
= 1899 394
imp 45575 89
all 45576
imp 45577 89
imp 45578 89
imp 392 45579
imp 45580 89
= 1899 406
imp 45582 89
all 45583
imp 45584 89
imp 45585 89
imp 405 45586
imp 45587 89
imp 45588 125
imp 45581 45589
all 45590
all 45591
all 45592
spec 419 2074 3859
spec 45593 2126 45594
spec 45574 2044 45595
spec 45558 278 45596
spec 45531 276 45597
mp 16415 45598 3859
mp 45502 45599 3859
mp 45470 45490 45600
mp 42815 45469 45601
intro 45602
mp 42548 3859 3859
intro 45604
intro 45605
mp 42611 3859 45606
intro 45607
dne 45608
mp 42548 45603 45609
intro 45610
mp 16415 3859 3859
intro 45612
intro 45613
mp 42611 3859 45614
intro 45615
dne 45616
mp 16415 45611 45617
intro 45618
mp 42612 45619 3859
mp 42811 3859 45620
intro 45621
gen 45622
mp 42614 3859 45623
intro 45624
dne 45625
mp 42714 3859 45626
intro 45627
gen 45628
mp 42617 3859 45629
intro 45630
dne 45631
intro 45632
= 7 9426
imp 45634 89
all 45635
imp 45636 89
+ 9431 5
= 2074 45638
imp 45639 89
all 45640
imp 45641 89
imp 45642 89
imp 45637 45643
imp 45644 89
subst 45645 148 278 3859 3859
mp 42610 45633 45646
intro 45647
= 7 3104
imp 45649 89
all 45650
imp 45651 89
+ 3109 5
= 2074 45653
imp 45654 89
all 45655
imp 45656 89
imp 45657 89
imp 45652 45658
imp 45659 89
subst 45660 305 276 3859 3859
mp 42595 45648 45661
intro 45662
mp 41719 3859 3859
intro 45664
intro 45665
mp 41721 3859 45666
intro 45667
dne 45668
mp 41719 45663 45669
intro 45670
mp 2032 3859 3859
intro 45672
intro 45673
mp 41721 3859 45674
intro 45675
dne 45676
mp 2032 45671 45677
intro 45678
mp 41722 3859 3859
intro 45680
intro 45681
mp 41724 3859 45682
intro 45683
dne 45684
mp 41722 45679 45685
intro 45686
mp 2031 3859 3859
intro 45688
intro 45689
mp 41724 3859 45690
intro 45691
dne 45692
mp 2031 45687 45693
intro 45694
mp 41725 45695 3859
mp 42583 3859 45696
intro 45697
gen 45698
mp 41727 3859 45699
intro 45700
dne 45701
mp 42486 3859 45702
intro 45703
gen 45704
mp 41730 3859 45705
intro 45706
dne 45707
mp 42389 3859 45708
intro 45709
gen 45710
mp 41733 3859 45711
intro 45712
dne 45713
mp 42241 3859 45714
intro 45715
gen 45716
mp 41736 42071 45717
intro 45718
dne 45719
mp 41657 3859 45720
intro 45721
gen 45722
mp 41456 41488 45723
intro 45724
dne 45725
mp 41442 3859 45726
intro 45727
gen 45728
mp 41284 41301 45729
intro 45730
dne 45731
intro 45732
mp 2623 3859 3859
intro 45734
intro 45735
mp 2625 3859 45736
intro 45737
dne 45738
mp 2623 45733 45739
intro 45740
mp 2611 3859 3859
intro 45742
intro 45743
mp 2625 3859 45744
intro 45745
dne 45746
mp 2611 45741 45747
intro 45748
mp 2626 3859 3859
intro 45750
intro 45751
mp 2628 3859 45752
intro 45753
dne 45754
mp 2626 45749 45755
intro 45756
mp 2596 3859 3859
intro 45758
intro 45759
mp 2628 3859 45760
intro 45761
dne 45762
mp 2596 45757 45763
intro 45764
mp 2629 3859 3859
intro 45766
intro 45767
mp 2631 3859 45768
intro 45769
dne 45770
mp 2629 45765 45771
intro 45772
mp 2514 3859 3859
intro 45774
intro 45775
mp 2631 3859 45776
intro 45777
dne 45778
mp 2514 45773 45779
intro 45780
mp 2632 3859 3859
intro 45782
intro 45783
mp 2634 3859 45784
intro 45785
dne 45786
mp 2632 45781 45787
intro 45788
mp 2498 3859 3859
intro 45790
intro 45791
mp 2634 3859 45792
intro 45793
dne 45794
mp 2498 45789 45795
intro 45796
mp 2635 45797 3859
intro 45798
intro 45799
intro 45800
intro 45801
gen 45802
gen 45803
gen 45804
gen 45805
gen 45806
gen 45807
gen 45808
gen 45809
gen 45810
gen 45811
mp 2884 41267 45812
intro 45813
+ 32764 1
= 45815 17879
imp 45816 89
all 45817
imp 45818 89
= 30151 18
imp 45820 89
all 45821
imp 45822 89
imp 45823 649
all 45824
spec 187 51 3859
spec 45825 1 45826
spec 45824 51 45827
= 457 17879
imp 45829 89
all 45830
imp 45831 89
= 45815 456
imp 45833 89
all 45834
imp 45835 89
= 45815 5
imp 45837 89
all 45838
imp 45839 89
imp 1330 45840
imp 45836 45841
= 45815 17
imp 45843 89
all 45844
imp 45845 89
imp 129 45840
imp 45846 45847
all 45848
spec 146 32764 3859
spec 45849 456 45850
spec 45842 17876 45851
= 32764 456
imp 32787 45840
spec 131 32764 3859
spec 45854 456 45855
= 1 456
refl 456
law 45858
subst 45857 456 32764 32798 45859
mp 45853 45856 45860
mp 45836 45852 45861
= 25 17879
imp 45863 89
all 45864
imp 45865 89
imp 142 1330
imp 3747 45867
imp 129 1330
imp 1318 45869
all 45870
spec 146 456 3859
spec 45871 5 45872
spec 45868 17876 45873
mp 1318 45874 3859
= 5 17876
imp 287 142
spec 131 5 3859
spec 45877 17876 45878
subst 17880 17876 421 17878 17896
= 1 17851
refl 421
law 45882
subst 45881 421 5 3859 45883
subst 287 421 17876 45880 45884
mp 45876 45879 45885
mp 45866 45875 45886
mp 45832 45862 45887
mp 45819 45828 45888
mp 425 3859 45889
imp 129 129
imp 31234 45891
spec 145 1 29506
spec 45892 5 45893
= 1 1
spec 130 1 31189
mp 45895 45896 35036
mp 107 45894 45897
= 25 189
imp 45899 89
all 45900
imp 45901 89
imp 207 129
imp 45902 45903
spec 145 214 29506
spec 45904 5 45905
spec 123 1 3859
mp 123 45906 45907
= 214 5
imp 17875 207
spec 131 214 3859
spec 45910 5 45911
subst 17875 421 5 3859 17898
mp 45909 45912 45913
mp 299 45908 45914
mp 225 45898 45915
mp 225 3859 45916
= 30151 1144
imp 45918 89
all 45919
imp 45920 89
= 25 17851
imp 45922 89
all 45923
imp 45924 89
+ 51 17
= 134 45926
imp 45927 89
all 45928
imp 45929 89
+ 45926 1
= 45931 5
imp 45932 89
all 45933
imp 45934 89
imp 45935 142
imp 45930 45936
* 456 1
imp 129 971
imp 3384 45939
all 45940
spec 146 5 3859
spec 45941 421 45942
spec 45937 45938 45943
= 5 421
spec 45877 421 45878
mp 45945 45946 45884
mp 45925 45944 45947
+ 5 5
+ 45949 1
= 45950 1144
imp 45951 89
all 45952
imp 45953 89
= 30151 45949
imp 45955 89
all 45956
imp 45957 89
+ 17 17
= 45931 45959
imp 45960 89
all 45961
imp 45962 89
+ 45959 1
= 45964 5
imp 45965 89
all 45966
imp 45967 89
imp 45968 45935
imp 45963 45969
+ 51 133
+ 45971 1
= 45972 17
imp 45973 89
all 45974
imp 45975 89
= 45972 5
imp 45977 89
all 45978
imp 45979 89
imp 129 45980
imp 45976 45981
all 45982
+ 1 1
spec 146 421 3859
spec 45983 45984 45985
spec 45970 45938 45986
= 45931 18
imp 45988 89
all 45989
imp 45990 89
imp 129 45991
imp 649 45992
= 45931 156
imp 45994 89
all 45995
imp 45996 89
imp 129 45997
imp 905 45998
all 45999
all 46000
spec 165 51 3859
spec 46001 1 46002
spec 46000 1 46003
spec 45993 1 46004
mp 425 46005 45889
mp 107 46006 18104
mp 45958 45987 46007
= 45984 45938
= 45949 1
imp 46010 45968
spec 131 45984 3859
spec 46011 45938 46012
= 1 1144
= 1144 1
* 32764 5
= 46016 1
+ 458 458
= 46018 1
+ 1 55
+ 5 458
= 46021 8
refl 46020
law 46023
subst 46022 55 1 41163 46024
+ 1 458
= 46018 46026
refl 34998
law 46028
subst 46027 55 1 41163 46029
subst 46019 46020 45984 46025 46030
spec 34999 1 35000
subst 46017 34998 45984 46031 46032
= 1144 64
refl 45938
law 46035
subst 46034 456 32764 32798 46036
subst 46015 34997 45984 46033 46037
subst 46014 45938 45984 46038 46036
mp 46009 46013 46039
mp 45954 46008 46040
mp 45921 45948 46041
mp 2427 45917 46042
intro 46043
mp 2430 45890 46044
intro 46045
intro 46046
mp 1930 3859 3859
intro 46048
intro 46049
mp 1937 3859 46050
intro 46051
dne 46052
spec 7149 5 7154
mp 4454 46054 7156
mp 1318 46055 3859
mp 649 46053 46056
mp 422 46047 46057
intro 46058
= 457 305
imp 46060 89
all 46061
imp 46062 89
imp 29503 1330
imp 46063 46064
spec 45871 133 45872
spec 46065 5 46066
mp 2423 46067 3859
= 503 1831
imp 46069 89
all 46070
imp 46071 89
+ 1836 133
= 17 46073
imp 46074 89
all 46075
imp 46076 89
imp 46077 89
imp 46072 46078
imp 46079 89
imp 46080 89
imp 1829 46081
imp 46082 89
imp 46083 89
imp 472 46084
imp 46085 89
imp 46086 89
all 46087
imp 46088 89
imp 46089 89
all 46090
imp 46091 89
imp 46092 29503
imp 791 46093
imp 1882 46094
s 37624
+ 46096 1
= 46097 485
imp 46098 89
all 46099
imp 46100 89
+ 490 37624
= 148 46102
imp 46103 89
all 46104
imp 46105 89
imp 46106 89
imp 46101 46107
imp 46108 89
imp 372 46109
imp 661 46110
all 46111
all 46112
imp 46113 679
imp 46114 89
imp 46115 89
imp 472 46116
imp 46117 89
imp 46118 89
all 46119
imp 46120 89
imp 46121 89
all 46122
imp 46123 89
imp 46124 34324
imp 649 46125
imp 3145 46126
all 46127
spec 2418 133 3859
spec 46128 17 46129
spec 46095 5 46130
spec 7149 133 7154
mp 4454 46132 7156
mp 2423 46133 3859
mp 791 46131 46134
mp 905 46135 3859
mp 719 46136 3859
mp 3384 46068 46137
mp 1318 46059 46138
intro 46139
intro 46140
intro 46141
intro 46142
gen 46143
gen 46144
gen 46145
gen 46146
mp 2441 45814 46147
intro 46148
= 17 214
imp 46150 89
all 46151
spec 426 5 3859
mp 649 46153 3859
= 17 34474
imp 46155 89
imp 1206 46156
imp 46157 89
imp 46158 89
all 46159
imp 4355 552
all 46161
all 46162
* 2015 5
s 46164
= 304 46165
imp 46166 89
all 46167
imp 46168 89
* 1 46165
+ 46170 148
= 17 46171
imp 46172 89
all 46173
imp 46174 89
imp 46175 89
imp 46169 46176
imp 46177 89
imp 46178 89
imp 46163 46179
imp 46180 89
imp 46181 89
imp 472 46182
imp 46183 89
imp 46184 89
all 46185
imp 46186 89
imp 46187 89
all 46188
imp 46189 89
imp 478 1192
all 46191
all 46192
imp 46193 520
imp 46194 89
imp 46195 89
imp 472 46196
imp 46197 89
imp 46198 89
all 46199
imp 46200 89
imp 46201 89
all 46202
imp 46203 89
imp 535 46110
all 46205
all 46206
imp 46207 571
imp 46208 89
imp 46209 89
imp 472 46210
imp 46211 89
imp 46212 89
all 46213
imp 46214 89
imp 46215 89
all 46216
imp 46217 89
= 5 35003
imp 46219 89
imp 46218 46220
imp 46221 89
imp 46222 89
all 46223
imp 46224 89
imp 46204 46225
imp 478 46110
all 46227
all 46228
imp 46229 520
imp 46230 89
imp 46231 89
imp 472 46232
imp 46233 89
imp 46234 89
all 46235
imp 46236 89
imp 46237 89
all 46238
imp 46239 89
s 37192
+ 46241 1
= 46242 485
imp 46243 89
all 46244
imp 46245 89
+ 490 37192
= 148 46247
imp 46248 89
all 46249
imp 46250 89
imp 46251 89
imp 46246 46252
imp 46253 89
imp 372 46254
imp 535 46255
all 46256
all 46257
imp 46258 571
imp 46259 89
imp 46260 89
imp 472 46261
imp 46262 89
imp 46263 89
all 46264
imp 46265 89
imp 46266 89
all 46267
imp 46268 89
= 5 34488
imp 46270 89
imp 46269 46271
imp 46272 89
imp 46273 89
all 46274
imp 46275 89
imp 46240 46276
all 46277
spec 593 133 3859
spec 46278 1 46279
spec 46226 5 46280
imp 923 1192
all 46282
all 46283
imp 46284 35205
imp 46285 89
imp 46286 89
imp 472 46287
imp 46288 89
imp 46289 89
all 46290
imp 46291 89
imp 46292 89
all 46293
imp 46294 89
subst 46295 17 214 3859 3859
mp 46190 46281 46296
+ 1980 1
= 46298 133
imp 46299 89
all 46300
imp 46301 89
= 4215 1980
imp 46303 89
all 46304
imp 46305 89
= 4246 2500
imp 46307 89
all 46308
imp 46309 89
+ 2500 1
= 46311 5
imp 46312 89
all 46313
imp 46314 89
imp 46315 34324
imp 46310 46316
= 2147 17
imp 46318 89
all 46319
imp 46320 89
imp 129 34572
imp 46321 46322
all 46323
spec 146 148 3859
spec 46324 34980 46325
spec 46317 17 46326
= 148 34980
imp 20083 34324
spec 131 148 3859
spec 46329 34980 46330
= 1 1980
refl 34980
law 46333
subst 46332 34980 148 34987 46334
mp 46328 46331 46335
mp 46306 46327 46336
+ 1105 1
= 46338 133
imp 46339 89
all 46340
imp 46341 89
= 46298 1105
imp 46343 89
all 46344
imp 46345 89
= 46311 3385
imp 46347 89
all 46348
imp 46349 89
= 3386 5
imp 46351 89
all 46352
imp 46353 89
imp 46354 46315
imp 46350 46355
+ 2341 1
= 46357 17
imp 46358 89
all 46359
imp 46360 89
= 46357 5
imp 46362 89
all 46363
imp 46364 89
imp 129 46365
imp 46361 46366
all 46367
spec 146 34980 3859
spec 46368 34474 46369
spec 46356 17 46370
= 4215 305
imp 46372 89
all 46373
imp 46374 89
= 46311 69
imp 46376 89
all 46377
imp 46378 89
imp 34324 46379
imp 649 46380
spec 19152 1 19153
spec 19151 148 46382
spec 46381 148 46383
imp 46218 425
imp 661 46255
all 46386
all 46387
imp 46388 679
imp 46389 89
imp 46390 89
imp 472 46391
imp 46392 89
imp 46393 89
all 46394
imp 46395 89
imp 46396 89
all 46397
imp 46398 89
imp 46399 425
all 46400
spec 694 148 3859
mp 1882 46402 3859
spec 46401 5 46403
spec 46385 1 46404
mp 1206 46405 3859
mp 425 46384 46406
spec 107 148 3859
mp 46375 46407 46408
mp 46346 46371 46409
= 34474 17
= 1105 1
imp 46412 46354
spec 131 34474 3859
spec 46413 17 46414
subst 1381 17 34474 3859 22935
mp 46411 46415 46416
mp 46342 46410 46417
mp 46302 46337 46418
intro 46419
mp 46155 3859 3859
intro 46421
intro 46422
mp 46157 3859 46423
intro 46424
dne 46425
mp 46155 46420 46426
intro 46427
mp 1206 3859 3859
intro 46429
intro 46430
mp 46157 3859 46431
intro 46432
dne 46433
mp 1206 46428 46434
intro 46435
mp 46158 46436 3859
mp 34568 3859 46437
intro 46438
gen 46439
mp 46160 46297 46440
intro 46441
dne 46442
mp 3384 3859 46443
intro 46444
gen 46445
mp 46152 46154 46446
intro 46447
dne 46448
intro 46449
intro 46450
intro 46451
gen 46452
gen 46453
gen 46454
mp 2419 46149 46455
intro 46456
* 5 3627
s 46458
+ 46459 1
= 46460 485
imp 46461 89
all 46462
imp 46463 89
+ 490 46458
= 148 46465
imp 46466 89
all 46467
imp 46468 89
imp 46469 89
imp 46464 46470
imp 46471 89
imp 372 46472
imp 3282 46473
all 46474
all 46475
= 304 3287
imp 46477 89
all 46478
imp 46479 89
+ 3292 148
= 17 46481
imp 46482 89
all 46483
imp 46484 89
imp 46485 89
imp 46480 46486
imp 46487 89
imp 46488 89
imp 46476 46489
imp 46490 89
imp 46491 89
imp 472 46492
imp 46493 89
imp 46494 89
all 46495
imp 46496 89
imp 46497 89
all 46498
imp 46499 89
+ 148 1944
* 46501 46501
+ 46502 148
+ 51 46503
* 46504 46504
+ 46505 51
+ 1 46506
* 46507 46507
+ 46508 1
= 133 46509
imp 46510 89
imp 1938 46511
imp 46512 89
imp 46513 89
imp 46500 46514
imp 46515 89
imp 46516 89
all 46517
imp 46518 89
imp 46519 89
all 46520
imp 46521 89
imp 3232 2916
all 46523
all 46524
imp 46525 3267
imp 46526 89
imp 46527 89
imp 472 46528
imp 46529 89
imp 46530 89
all 46531
imp 46532 89
imp 46533 89
all 46534
imp 46535 89
+ 305 1944
* 46537 46537
+ 46538 305
+ 51 46539
* 46540 46540
+ 46541 51
+ 1 46542
* 46543 46543
+ 46544 1
= 148 46545
imp 46546 89
imp 1938 46547
imp 46548 89
imp 46549 89
imp 46536 46550
imp 46551 89
imp 46552 89
all 46553
imp 46554 89
imp 46555 89
all 46556
imp 46557 89
= 479 278
imp 1826 9955
all 46560
all 46561
imp 46562 1845
imp 46563 89
imp 46564 89
imp 472 46565
imp 46566 89
imp 46567 89
all 46568
imp 46569 89
imp 46570 89
all 46571
imp 46572 89
imp 46573 1958
imp 46574 89
imp 46575 89
all 46576
imp 46577 89
imp 46578 89
all 46579
imp 46580 89
imp 372 46581
imp 6864 46582
all 46583
all 46584
imp 46585 89
imp 46559 46586
imp 46587 89
imp 46588 89
all 46589
imp 46590 89
imp 46591 89
all 46592
* 5 2096
s 46594
+ 46595 1
= 46596 485
imp 46597 89
all 46598
imp 46599 89
+ 490 46594
= 148 46601
imp 46602 89
all 46603
imp 46604 89
imp 46605 89
imp 46600 46606
imp 46607 89
imp 372 46608
imp 3201 46609
all 46610
all 46611
imp 46612 34777
imp 46613 89
imp 46614 89
imp 472 46615
imp 46616 89
imp 46617 89
all 46618
imp 46619 89
imp 46620 89
all 46621
imp 46622 89
+ 473 1944
* 46624 46624
+ 46625 473
+ 51 46626
* 46627 46627
+ 46628 51
+ 1 46629
* 46630 46630
+ 46631 1
= 305 46632
imp 46633 89
imp 1938 46634
imp 46635 89
imp 46636 89
imp 46623 46637
imp 46638 89
imp 46639 89
all 46640
imp 46641 89
imp 46642 89
all 46643
imp 46644 89
imp 3149 1915
all 46646
all 46647
imp 46648 4434
imp 46649 89
imp 46650 89
imp 472 46651
imp 46652 89
imp 46653 89
all 46654
imp 46655 89
imp 46656 89
all 46657
imp 46658 89
+ 479 1944
* 46660 46660
+ 46661 479
+ 51 46662
* 46663 46663
+ 46664 51
+ 1 46665
* 46666 46666
+ 46667 1
= 473 46668
imp 46669 89
imp 1938 46670
imp 46671 89
imp 46672 89
imp 46659 46673
imp 46674 89
imp 46675 89
all 46676
imp 46677 89
imp 46678 89
all 46679
imp 46680 89
= 3170 1894
imp 46682 89
all 46683
imp 46684 89
* 1271 17
s 46686
= 7 46687
imp 46688 89
all 46689
imp 46690 89
* 1 46687
+ 46692 5
= 133 46693
imp 46694 89
all 46695
imp 46696 89
imp 46697 89
imp 46691 46698
imp 46699 89
= 17 9557
imp 46701 89
imp 1938 46702
imp 46703 89
imp 46704 89
imp 9536 46705
imp 46706 89
imp 46707 89
all 46708
imp 46709 89
imp 46710 89
all 46711
imp 46712 89
imp 46700 46713
imp 9469 46714
spec 46584 305 3859
spec 46715 148 46716
mp 46685 46717 3859
= 133 42199
imp 46719 89
all 46720
imp 46721 89
imp 46722 89
imp 42198 46723
imp 46724 89
* 1271 148
s 46726
= 3170 46727
imp 46728 89
all 46729
imp 46730 89
* 1 46727
+ 46732 473
= 5 46733
imp 46734 89
all 46735
imp 46736 89
imp 46737 89
imp 46731 46738
imp 46739 89
subst 46740 133 5 3859 3859
subst 46725 17 1 3859 46741
mp 41622 46718 46742
intro 46743
mp 287 3859 3859
intro 46745
intro 46746
mp 289 3859 46747
intro 46748
dne 46749
mp 287 46744 46750
intro 46751
mp 286 3859 3859
intro 46753
intro 46754
mp 289 3859 46755
intro 46756
dne 46757
mp 286 46752 46758
intro 46759
* 25 25
+ 46761 17
= 260 46762
= 148 17
imp 46764 11130
imp 46765 89
imp 46763 46766
spec 11141 5 11153
spec 46767 1 46768
* 51 1039
s 46770
= 3088 46771
imp 46772 89
all 46773
imp 46774 89
* 1 46771
+ 46776 536
= 1995 46777
imp 46778 89
all 46779
imp 46780 89
imp 46781 89
imp 46775 46782
imp 46783 89
= 262 46771
imp 46785 89
all 46786
imp 46787 89
+ 46776 260
= 1995 46789
imp 46790 89
all 46791
imp 46792 89
imp 46793 89
imp 46788 46794
imp 46795 89
s 3437
+ 46797 1
= 46798 9607
imp 46799 89
all 46800
imp 46801 89
+ 9612 3437
= 2076 46803
imp 46804 89
all 46805
imp 46806 89
imp 46807 89
imp 46802 46808
imp 46809 89
= 7 9607
imp 46811 89
all 46812
imp 46813 89
+ 9612 5
= 2076 46815
imp 46816 89
all 46817
imp 46818 89
imp 46819 89
imp 46814 46820
imp 46821 89
imp 46822 11178
imp 46810 46823
= 190 9779
imp 46825 89
all 46826
imp 46827 89
+ 9784 17
= 1893 46829
imp 46830 89
all 46831
imp 46832 89
imp 46833 89
imp 46828 46834
imp 46835 89
= 7 9779
imp 46837 89
all 46838
imp 46839 89
+ 9784 5
= 1893 46841
imp 46842 89
all 46843
imp 46844 89
imp 46845 89
imp 46840 46846
imp 46847 89
imp 46848 125
imp 46836 46849
all 46850
* 326 1893
s 46852
= 190 46853
imp 46854 89
all 46855
imp 46856 89
* 1 46853
+ 46858 17
= 2126 46859
imp 46860 89
all 46861
imp 46862 89
imp 46863 89
imp 46857 46864
imp 46865 89
= 7 46853
imp 46867 89
all 46868
imp 46869 89
+ 46858 5
= 2126 46871
imp 46872 89
all 46873
imp 46874 89
imp 46875 89
imp 46870 46876
imp 46877 89
imp 46878 125
imp 46866 46879
all 46880
all 46881
= 2074 394
imp 46883 89
all 46884
imp 46885 89
imp 46886 89
imp 392 46887
imp 46888 89
= 2074 406
imp 46890 89
all 46891
imp 46892 89
imp 46893 89
imp 405 46894
imp 46895 89
imp 46896 125
imp 46889 46897
all 46898
all 46899
all 46900
spec 419 1039 3859
spec 46901 536 46902
spec 46882 0 46903
spec 46851 276 46904
spec 46824 479 46905
mp 46796 46906 3859
mp 46784 46907 3859
subst 11178 479 278 3859 46908
mp 279 46769 46909
mp 290 46760 46910
intro 46911
mp 46585 3859 3859
intro 46913
intro 46914
mp 46587 3859 46915
intro 46916
dne 46917
mp 46585 46912 46918
intro 46919
mp 46559 3859 3859
intro 46921
intro 46922
mp 46587 3859 46923
intro 46924
dne 46925
mp 46559 46920 46926
intro 46927
mp 46588 46928 3859
mp 46681 3859 46929
intro 46930
gen 46931
mp 46590 3859 46932
intro 46933
dne 46934
mp 46645 3859 46935
intro 46936
gen 46937
mp 46593 3859 46938
intro 46939
dne 46940
intro 46941
mp 678 3859 3859
intro 46943
intro 46944
mp 2356 3859 46945
intro 46946
dne 46947
mp 678 46942 46948
intro 46949
mp 2355 3859 3859
intro 46951
intro 46952
mp 2356 3859 46953
intro 46954
dne 46955
mp 2355 46950 46956
intro 46957
mp 2357 46958 3859
mp 46558 3859 46959
intro 46960
gen 46961
mp 2359 3859 46962
intro 46963
dne 46964
mp 46522 3859 46965
intro 46966
gen 46967
mp 2362 3859 46968
intro 46969
dne 46970
intro 46971
mp 2321 3859 3859
intro 46973
intro 46974
mp 2323 3859 46975
intro 46976
dne 46977
mp 2321 46972 46978
intro 46979
mp 2308 3859 3859
intro 46981
intro 46982
mp 2323 3859 46983
intro 46984
dne 46985
mp 2308 46980 46986
intro 46987
mp 2324 3859 3859
intro 46989
intro 46990
mp 2326 3859 46991
intro 46992
dne 46993
mp 2324 46988 46994
intro 46995
mp 2293 3859 3859
intro 46997
intro 46998
mp 2326 3859 46999
intro 47000
dne 47001
mp 2293 46996 47002
intro 47003
mp 2327 3859 3859
intro 47005
intro 47006
mp 2329 3859 47007
intro 47008
dne 47009
mp 2327 47004 47010
intro 47011
mp 1994 3859 3859
intro 47013
intro 47014
mp 2329 3859 47015
intro 47016
dne 47017
mp 1994 47012 47018
intro 47019
mp 2330 3859 3859
intro 47021
intro 47022
mp 2332 3859 47023
intro 47024
dne 47025
mp 2330 47020 47026
intro 47027
mp 1979 3859 3859
intro 47029
intro 47030
mp 2332 3859 47031
intro 47032
dne 47033
mp 1979 47028 47034
intro 47035
mp 2333 47036 3859
intro 47037
intro 47038
intro 47039
gen 47040
gen 47041
gen 47042
gen 47043
gen 47044
gen 47045
gen 47046
gen 47047
gen 47048
mp 2413 46457 47049
intro 47050
imp 213 142
imp 1448 47052
spec 1821 5 3859
spec 47053 1 47054
imp 3282 46110
all 47056
all 47057
= 2499 3287
imp 47059 89
all 47060
imp 47061 89
+ 3292 305
= 17 47063
imp 47064 89
all 47065
imp 47066 89
imp 47067 89
imp 47062 47068
imp 47069 89
imp 47070 89
imp 47058 47071
imp 47072 89
imp 47073 89
imp 472 47074
imp 47075 89
imp 47076 89
all 47077
imp 47078 89
imp 47079 89
all 47080
imp 47081 89
imp 1826 46110
all 47083
all 47084
imp 47085 46081
imp 47086 89
imp 47087 89
imp 472 47088
imp 47089 89
imp 47090 89
all 47091
imp 47092 89
imp 47093 89
all 47094
imp 47095 89
imp 47096 1448
imp 47082 47097
imp 34319 47098
imp 3232 46255
all 47100
all 47101
imp 47102 3267
imp 47103 89
imp 47104 89
imp 472 47105
imp 47106 89
imp 47107 89
all 47108
imp 47109 89
imp 47110 89
all 47111
imp 47112 89
imp 3282 46255
all 47114
all 47115
imp 47116 3301
imp 47117 89
imp 47118 89
imp 472 47119
imp 47120 89
imp 47121 89
all 47122
imp 47123 89
imp 47124 89
all 47125
imp 47126 89
imp 47127 1341
imp 47113 47128
imp 34426 47129
all 47130
* 5 1893
s 47132
+ 47133 1
= 47134 485
imp 47135 89
all 47136
imp 47137 89
+ 490 47132
= 148 47139
imp 47140 89
all 47141
imp 47142 89
imp 47143 89
imp 47138 47144
imp 47145 89
imp 372 47146
imp 3201 47147
all 47148
all 47149
imp 47150 34777
imp 47151 89
imp 47152 89
imp 472 47153
imp 47154 89
imp 47155 89
all 47156
imp 47157 89
imp 47158 89
all 47159
imp 47160 89
imp 535 47147
all 47162
all 47163
imp 47164 571
imp 47165 89
imp 47166 89
imp 472 47167
imp 47168 89
imp 47169 89
all 47170
imp 47171 89
imp 47172 89
all 47173
imp 47174 89
imp 47175 1341
imp 47161 47176
imp 34593 47177
all 47178
all 47179
* 5 2126
s 47181
+ 47182 1
= 47183 485
imp 47184 89
all 47185
imp 47186 89
+ 490 47181
= 148 47188
imp 47189 89
all 47190
imp 47191 89
imp 47192 89
imp 47187 47193
imp 47194 89
imp 372 47195
imp 1826 47196
all 47197
all 47198
imp 47199 1845
imp 47200 89
imp 47201 89
imp 472 47202
imp 47203 89
imp 47204 89
all 47205
imp 47206 89
imp 47207 89
all 47208
imp 47209 89
imp 535 47196
all 47211
all 47212
imp 47213 571
imp 47214 89
imp 47215 89
imp 472 47216
imp 47217 89
imp 47218 89
all 47219
imp 47220 89
imp 47221 89
all 47222
imp 47223 89
imp 47224 1341
imp 47210 47225
imp 153 47226
all 47227
all 47228
all 47229
spec 1877 148 3859
spec 47230 133 47231
spec 47180 17 47232
spec 47131 5 47233
spec 47099 1 47234
mp 153 47235 3859
mp 1856 47236 3859
mp 1870 47237 3859
mp 1341 47055 47238
spec 26290 1 26291
imp 47096 425
spec 46401 17 46403
spec 47241 1 47242
mp 1870 47243 3859
mp 425 47240 47244
mp 26288 47245 41247
intro 47246
mp 213 47239 47247
intro 47248
intro 47249
intro 47250
intro 47251
gen 47252
gen 47253
gen 47254
gen 47255
gen 47256
mp 1891 47051 47257
intro 47258
imp 46399 89
all 47260
imp 661 47147
all 47262
all 47263
imp 47264 679
imp 47265 89
imp 47266 89
imp 472 47267
imp 47268 89
imp 47269 89
all 47270
imp 47271 89
imp 47272 89
all 47273
imp 47274 89
imp 47275 89
all 47276
imp 47277 89
spec 1175 305 3859
spec 47278 1 47279
= 1473 5
imp 47281 89
all 47282
imp 47283 89
imp 47116 47071
imp 47285 89
imp 47286 89
imp 472 47287
imp 47288 89
imp 47289 89
all 47290
imp 47291 89
imp 47292 89
all 47293
imp 47294 89
s 37121
+ 47296 1
= 47297 3287
imp 47298 89
all 47299
imp 47300 89
+ 3292 37121
= 17 47302
imp 47303 89
all 47304
imp 47305 89
imp 47306 89
imp 47301 47307
imp 47308 89
imp 47309 89
imp 47116 47310
imp 47311 89
imp 47312 89
imp 472 47313
imp 47314 89
imp 47315 89
all 47316
imp 47317 89
imp 47318 89
all 47319
imp 47320 89
imp 3232 47147
all 47322
all 47323
= 38004 3253
imp 47325 89
all 47326
imp 47327 89
+ 3258 37635
= 17 47329
imp 47330 89
all 47331
imp 47332 89
imp 47333 89
imp 47328 47334
imp 47335 89
imp 47336 89
imp 47324 47337
imp 47338 89
imp 47339 89
imp 472 47340
imp 47341 89
imp 47342 89
all 47343
imp 47344 89
imp 47345 89
all 47346
imp 47347 89
imp 47324 34801
imp 47349 89
imp 47350 89
imp 472 47351
imp 47352 89
imp 47353 89
all 47354
imp 47355 89
imp 47356 89
all 47357
imp 47358 89
= 1504 1
imp 47359 47360
imp 47348 47361
imp 3201 47196
all 47363
all 47364
imp 47365 34777
imp 47366 89
imp 47367 89
imp 472 47368
imp 47369 89
imp 47370 89
all 47371
imp 47372 89
imp 47373 89
all 47374
imp 47375 89
imp 47365 3828
imp 47377 89
imp 47378 89
imp 472 47379
imp 47380 89
imp 47381 89
all 47382
imp 47383 89
imp 47384 89
all 47385
imp 47386 89
imp 47387 125
imp 47376 47388
all 47389
s 22392
+ 47391 1
= 47392 485
imp 47393 89
all 47394
imp 47395 89
+ 490 22392
= 148 47397
imp 47398 89
all 47399
imp 47400 89
imp 47401 89
imp 47396 47402
imp 47403 89
imp 372 47404
imp 535 47405
all 47406
all 47407
imp 47408 708
imp 47409 89
imp 47410 89
imp 472 47411
imp 47412 89
imp 47413 89
all 47414
imp 47415 89
imp 47416 89
all 47417
imp 47418 89
imp 47408 571
imp 47420 89
imp 47421 89
imp 472 47422
imp 47423 89
imp 47424 89
all 47425
imp 47426 89
imp 47427 89
all 47428
imp 47429 89
imp 47430 125
imp 47419 47431
all 47432
all 47433
spec 724 473 3859
spec 47434 148 47435
spec 47390 726 47436
spec 47362 17 47437
imp 923 47147
all 47439
all 47440
= 38004 16207
imp 47442 89
all 47443
imp 47444 89
+ 16212 37635
= 17 47446
imp 47447 89
all 47448
imp 47449 89
imp 47450 89
imp 47445 47451
imp 47452 89
imp 47453 89
imp 47441 47454
imp 47455 89
imp 47456 89
imp 472 47457
imp 47458 89
imp 47459 89
all 47460
imp 47461 89
imp 47462 89
all 47463
imp 47464 89
+ 2076 479
= 190 47466
imp 47467 89
all 47468
imp 47469 89
imp 47470 47147
all 47471
all 47472
+ 1039 305
s 47474
* 47475 5
s 47476
= 34367 47477
imp 47478 89
all 47479
imp 47480 89
* 1 47477
+ 47482 34365
= 17 47483
imp 47484 89
all 47485
imp 47486 89
imp 47487 89
imp 47481 47488
imp 47489 89
imp 47490 89
imp 47473 47491
imp 47492 89
imp 47493 89
imp 472 47494
imp 47495 89
imp 47496 89
all 47497
imp 47498 89
imp 47499 89
all 47500
imp 47501 89
imp 47175 47502
imp 661 47196
all 47504
all 47505
imp 47506 679
imp 47507 89
imp 47508 89
imp 472 47509
imp 47510 89
imp 47511 89
all 47512
imp 47513 89
imp 47514 89
all 47515
imp 47516 89
+ 1893 473
= 190 47518
imp 47519 89
all 47520
imp 47521 89
imp 47522 47196
all 47523
all 47524
+ 1995 148
s 47526
* 47527 5
s 47528
= 38213 47529
imp 47530 89
all 47531
imp 47532 89
* 1 47529
+ 47534 37203
= 17 47535
imp 47536 89
all 47537
imp 47538 89
imp 47539 89
imp 47533 47540
imp 47541 89
imp 47542 89
imp 47525 47543
imp 47544 89
imp 47545 89
imp 472 47546
imp 47547 89
imp 47548 89
all 47549
imp 47550 89
imp 47551 89
all 47552
imp 47553 89
imp 47517 47554
all 47555
= 3170 3253
imp 47557 89
all 47558
imp 47559 89
+ 3258 473
= 17 47561
imp 47562 89
all 47563
imp 47564 89
imp 47565 89
imp 47560 47566
imp 47567 89
imp 47568 89
imp 47102 47569
imp 47570 89
imp 47571 89
imp 472 47572
imp 47573 89
imp 47574 89
all 47575
imp 47576 89
imp 47577 89
all 47578
imp 47579 89
imp 47150 3828
imp 47581 89
imp 47582 89
imp 472 47583
imp 47584 89
imp 47585 89
all 47586
imp 47587 89
imp 47588 89
all 47589
imp 47590 89
imp 661 47405
all 47592
all 47593
imp 47594 679
imp 47595 89
imp 47596 89
imp 472 47597
imp 47598 89
imp 47599 89
all 47600
imp 47601 89
imp 47602 89
all 47603
imp 47604 89
+ 2126 473
= 190 47606
imp 47607 89
all 47608
imp 47609 89
imp 47610 47405
all 47611
all 47612
s 12182
* 47614 5
s 47615
= 1217 47616
imp 47617 89
all 47618
imp 47619 89
* 1 47616
+ 47621 1215
= 17 47622
imp 47623 89
all 47624
imp 47625 89
imp 47626 89
imp 47620 47627
imp 47628 89
imp 47629 89
imp 47613 47630
imp 47631 89
imp 47632 89
imp 472 47633
imp 47634 89
imp 47635 89
all 47636
imp 47637 89
imp 47638 89
all 47639
imp 47640 89
imp 47605 47641
all 47642
all 47643
imp 47591 47644
imp 661 2379
all 47646
all 47647
imp 47648 679
imp 47649 89
imp 47650 89
imp 472 47651
imp 47652 89
imp 47653 89
all 47654
imp 47655 89
imp 47656 89
all 47657
imp 47658 89
imp 1211 2379
all 47660
all 47661
imp 47662 1235
imp 47663 89
imp 47664 89
imp 472 47665
imp 47666 89
imp 47667 89
all 47668
imp 47669 89
imp 47670 89
all 47671
imp 47672 89
imp 47659 47673
all 47674
all 47675
imp 47517 47676
all 47677
spec 1252 473 3859
spec 47678 305 47679
spec 47645 133 47680
mp 47580 47681 3859
spec 47556 5 47682
spec 47503 1 47683
mp 46399 47684 3859
subst 47465 887 148 3859 47685
mp 47321 47438 47686
mp 47295 47687 3859
= 726 726
= 1506 1504
imp 47690 89
spec 47691 1 3859
mp 47689 47692 34479
intro 47693
subst 47284 726 17 47688 47694
mp 1531 3859 47695
intro 47696
gen 47697
mp 47261 47280 47698
intro 47699
dne 47700
mp 730 3859 47701
intro 47702
gen 47703
mp 152 3859 47704
intro 47705
dne 47706
intro 47707
intro 47708
intro 47709
gen 47710
gen 47711
gen 47712
gen 47713
gen 47714
mp 1878 47259 47715
intro 47716
= 134 169
imp 47718 89
all 47719
imp 47720 89
= 149 167
imp 47722 89
all 47723
imp 47724 89
imp 41185 971
imp 47725 47726
= 4215 17
imp 47728 89
all 47729
imp 47730 89
imp 129 29503
imp 47731 47732
all 47733
spec 146 17 3859
spec 47734 70 47735
spec 47727 5 47736
= 149 1504
imp 47738 89
all 47739
imp 47740 89
imp 425 47741
spec 747 17 3859
spec 47742 1 47743
mp 212 3859 41257
intro 47745
mp 26289 41242 47746
mp 425 47744 47747
mp 47721 47737 47748
mp 1338 41225 3859
mp 41173 47749 47750
intro 47751
* 17 0
= 169 726
refl 70
law 47755
subst 47754 1 0 3859 47756
subst 41222 47753 0 41249 47757
= 1 169
subst 47759 70 5 3859 47756
subst 287 70 0 47758 47760
mp 1400 3859 47761
intro 47762
mp 213 47752 47763
mp 138 3859 47764
intro 47765
gen 47766
mp 1340 3859 47767
intro 47768
dne 47769
intro 47770
intro 47771
gen 47772
gen 47773
mp 1822 47717 47774
intro 47775
+ 303 17
+ 47777 1
= 47778 156
imp 47779 89
all 47780
imp 47781 89
= 1808 47777
imp 47783 89
all 47784
imp 47785 89
s 11586
+ 47787 1
+ 306 133
= 47788 47789
imp 47790 89
all 47791
imp 47792 89
+ 47789 1
= 47794 5
imp 47795 89
all 47796
imp 47797 89
= 47788 5
imp 47799 89
all 47800
imp 47801 89
imp 47798 47802
imp 47793 47803
+ 1219 1
= 47805 17
imp 47806 89
all 47807
imp 47808 89
= 47805 5
imp 47810 89
all 47811
imp 47812 89
imp 129 47813
imp 47809 47814
all 47815
+ 326 5
s 156
spec 146 47818 3859
spec 47816 47817 47819
spec 47804 25 47820
= 47818 47817
= 1807 1
imp 47823 47802
spec 131 47818 3859
spec 47824 47817 47825
= 1 47777
s 149
= 304 47828
spec 11 133 3859
spec 47829 5 47830
refl 47817
law 47832
subst 47827 47817 47818 47831 47833
mp 47822 47826 47834
mp 47786 47821 47835
= 2499 148
imp 47837 89
all 47838
imp 47839 89
+ 148 5
= 47794 47841
imp 47842 89
all 47843
imp 47844 89
imp 142 47845
imp 47840 47846
= 3170 305
imp 47848 89
all 47849
imp 47850 89
+ 474 17
+ 47852 1
= 47853 887
imp 47854 89
all 47855
imp 47856 89
imp 129 47857
imp 47851 47858
all 47859
= 3097 133
imp 47861 89
all 47862
imp 47863 89
+ 1271 17
+ 47865 1
= 47866 156
imp 47867 89
all 47868
imp 47869 89
imp 129 47870
imp 47864 47871
all 47872
all 47873
spec 165 326 3859
spec 47874 17 47875
spec 47860 5 47876
spec 47847 1 47877
mp 1257 47878 3859
mp 129 47879 3859
mp 47782 47836 47880
intro 47881
intro 47882
gen 47883
gen 47884
gen 47885
gen 47886
mp 1818 47776 47887
intro 47888
imp 1745 756
imp 756 1745
imp 47891 89
imp 47890 47892
imp 799 642
imp 756 47894
all 47895
* 133 148
= 59 47897
imp 47898 89
all 47899
imp 47900 89
imp 47901 843
imp 843 47901
imp 47903 89
imp 47902 47904
imp 47905 89
imp 47896 47906
= 59 167
imp 47908 89
all 47909
imp 47910 89
imp 47911 909
imp 909 47911
imp 47913 89
imp 47912 47914
imp 47915 89
imp 1781 47916
all 47917
spec 1793 5 3859
spec 47918 17 47919
spec 47907 1 47920
mp 1797 47921 3859
mp 47890 3859 3859
intro 47923
intro 47924
mp 47893 47922 47925
intro 47926
dne 47927
spec 17910 5 17911
subst 1341 69 3561 47929 3859
mp 1745 47928 47930
intro 47931
mp 1798 3859 47932
= 1 780
refl 69
law 47935
subst 47934 69 3561 47929 47936
= 70 133
imp 47938 89
all 47939
imp 47940 89
= 70 169
imp 47942 89
all 47943
imp 47944 89
imp 47941 47945
spec 737 1 3859
spec 736 5 47947
spec 47946 17 47948
mp 756 47949 3859
subst 1341 3561 69 47937 47950
intro 47951
mp 1799 47933 47952
intro 47953
intro 47954
gen 47955
gen 47956
gen 47957
mp 1806 47889 47958
intro 47959
spec 53 17 3859
= 59 169
imp 47962 89
all 47963
imp 47964 89
imp 843 1766
imp 756 47966
all 47967
imp 47968 89
imp 1762 47969
imp 47970 89
imp 47971 89
imp 97 47972
imp 47973 89
= 55 133
imp 47975 89
all 47976
imp 47977 89
imp 909 1766
imp 843 47979
all 47980
imp 47981 89
imp 47978 47982
imp 47983 89
imp 47984 89
imp 1762 47985
imp 47986 89
= 59 1600
imp 47988 89
all 47989
imp 47990 89
= 59 34942
imp 47992 89
all 47993
imp 47994 89
imp 47991 47995
imp 47911 47996
imp 47987 47997
= 55 148
imp 47999 89
all 48000
imp 48001 89
imp 799 1766
imp 909 48003
all 48004
imp 48005 89
imp 48002 48006
imp 48007 89
imp 48008 89
imp 47978 48009
imp 48010 89
= 59 31174
imp 48012 89
all 48013
imp 48014 89
imp 1740 48015
imp 1745 48016
imp 48011 48017
all 48018
imp 799 29492
all 48020
imp 48021 89
imp 1713 48022
imp 48023 89
imp 48024 89
imp 1717 48025
imp 48026 89
imp 1735 1745
imp 1740 48028
imp 48027 48029
all 48030
all 48031
spec 1752 1 3859
spec 1751 5 48033
spec 48032 51 48034
spec 48019 17 48035
spec 47998 1 48036
spec 1777 1 3859
spec 1776 5 48038
mp 1781 48039 3859
mp 47974 48037 48040
= 17812 70
spec 47963 17 3859
subst 47759 70 17812 17912 47756
mp 48042 48043 48044
intro 48045
mp 47965 48041 48046
mp 1785 48047 3859
subst 1341 31174 17 47961 48048
intro 48049
mp 1786 3859 48050
= 70 148
imp 48052 89
all 48053
imp 48054 89
= 70 1504
imp 48056 89
all 48057
imp 48058 89
imp 48055 48059
spec 736 17 47947
spec 48060 5 48061
mp 843 48062 3859
intro 48063
mp 1787 48051 48064
intro 48065
intro 48066
gen 48067
gen 48068
gen 48069
mp 1794 47960 48070
intro 48071
spec 97 5 3859
mp 1762 3859 48073
spec 97 1 3859
mp 97 3859 48075
spec 1754 1 3859
spec 1343 51 48077
imp 909 1779
spec 48079 1 3859
mp 843 48080 3859
mp 756 48081 3859
mp 642 48078 48082
intro 48083
intro 48084
gen 48085
mp 1769 48076 48086
intro 48087
mp 1772 48074 48088
intro 48089
intro 48090
gen 48091
gen 48092
mp 1778 48072 48093
intro 48094
spec 92 5 3859
subst 1448 5 1 3859 48096
intro 48097
gen 48098
gen 48099
mp 1755 48095 48100
intro 48101
imp 1400 89
* 133 473
= 59 48104
imp 48105 89
all 48106
imp 48107 89
= 59 1074
imp 48109 89
all 48110
imp 48111 89
* 148 479
= 59 48113
imp 48114 89
all 48115
imp 48116 89
= 59 34336
imp 48118 89
all 48119
imp 48120 89
imp 48121 756
imp 48117 48122
all 48123
imp 48124 89
imp 48112 48125
imp 48126 89
imp 48127 89
imp 48108 48128
imp 48129 89
imp 48130 89
all 48131
* 305 536
= 59 48133
imp 48134 89
all 48135
imp 48136 89
imp 48137 1419
all 48138
imp 48139 89
imp 756 48140
imp 48141 89
imp 48142 89
imp 48117 48143
imp 48144 89
imp 48145 89
all 48146
imp 48147 89
spec 1688 37750 3859
spec 48148 1307 48149
= 70 47897
imp 48151 89
all 48152
imp 48153 89
= 726 1074
imp 48155 89
all 48156
imp 48157 89
= 726 48104
imp 48159 89
all 48160
imp 48161 89
mp 48127 3859 3859
intro 48163
intro 48164
mp 48129 3859 48165
intro 48166
dne 48167
mp 48124 3859 3859
intro 48169
intro 48170
mp 48126 48168 48171
intro 48172
dne 48173
spec 48123 17 48174
= 1731 1731
spec 48160 305 3859
refl 1731
law 48178
mp 48176 48177 48179
intro 48180
mp 48162 48175 48181
= 1736 1736
spec 48156 148 3859
refl 1736
law 48185
mp 48183 48184 48186
intro 48187
mp 48158 48182 48188
* 148 305
= 726 48190
imp 48191 89
all 48192
imp 48193 89
= 70 48190
imp 48195 89
all 48196
imp 48197 89
= 1506 5
imp 48199 89
all 48200
imp 48201 89
imp 1448 48202
imp 1531 48203
= 1473 17
imp 48205 89
all 48206
imp 48207 89
imp 1341 47284
imp 48208 48209
all 48210
spec 1693 17 3859
spec 48211 5 48212
spec 48204 47897 48213
= 726 34336
imp 48215 89
all 48216
imp 48217 89
= 726 48113
imp 48219 89
all 48220
imp 48221 89
= 59 34349
imp 48223 89
all 48224
imp 48225 89
imp 48226 843
imp 48137 48227
= 70 34336
imp 48229 89
all 48230
imp 48231 89
all 48228
imp 48233 89
imp 48232 48234
= 70 48113
imp 48236 89
all 48237
imp 48238 89
imp 48235 89
imp 48240 89
imp 48239 48241
mp 48240 3859 3859
intro 48243
intro 48244
mp 48242 3859 48245
intro 48246
dne 48247
mp 48233 3859 3859
intro 48249
intro 48250
mp 48235 48248 48251
intro 48252
dne 48253
spec 48228 17 48254
mp 48222 48255 3859
mp 48218 48256 3859
mp 730 48214 48257
* 305 473
= 59 48259
imp 48260 89
all 48261
imp 48262 89
= 37924 1471
imp 48264 89
all 48265
imp 48266 89
imp 1341 48267
* 34346 1
= 48269 34439
imp 48270 89
all 48271
imp 48272 89
imp 1341 48273
all 48274
spec 1702 133 3859
spec 48275 1 48276
spec 48268 148 48277
= 59 479
imp 48279 89
all 48280
imp 48281 89
imp 48282 1721
imp 3767 48283
= 1473 473
imp 48285 89
all 48286
imp 48287 89
all 48284
imp 48289 89
imp 48288 48290
= 1473 479
imp 48292 89
all 48293
imp 48294 89
imp 48291 89
imp 48296 89
imp 48295 48297
mp 48296 3859 3859
intro 48299
intro 48300
mp 48298 3859 48301
intro 48302
dne 48303
mp 48289 3859 3859
intro 48305
intro 48306
mp 48291 48304 48307
intro 48308
dne 48309
spec 48284 1 48310
* 1504 1
= 48312 48113
imp 48313 89
all 48314
imp 48315 89
imp 48267 1341
imp 19927 48317
imp 11177 89
imp 48273 1341
imp 48319 48320
all 48321
spec 1708 133 3859
spec 48322 1 48323
spec 48318 473 48324
mp 30130 48325 3859
subst 34473 726 5 3859 34479
mp 48239 3859 3859
intro 48328
intro 48329
mp 48242 3859 48330
intro 48331
dne 48332
subst 48137 5 726 48327 48333
mp 48316 48326 48334
mp 48282 48311 48335
= 48312 34336
imp 48337 89
all 48338
imp 48339 89
spec 48318 305 48324
mp 30130 48341 3859
mp 48232 3859 3859
intro 48343
intro 48344
mp 48235 48248 48345
intro 48346
dne 48347
subst 48226 5 726 48327 48348
mp 48340 48342 48349
mp 1721 48336 48350
mp 799 48278 48351
subst 48263 726 5 3859 48352
mp 48198 48258 48353
mp 48194 3859 48354
intro 48355
gen 48356
mp 1447 48189 48357
intro 48358
dne 48359
mp 48154 3859 48360
intro 48361
gen 48362
mp 48132 48150 48363
intro 48364
dne 48365
mp 1745 3859 48366
intro 48367
= 1 1741
= 583 0
subst 1320 5 0 3859 30753
spec 49 17 3859
subst 48370 0 5 48371 48372
refl 3561
law 48374
subst 48369 3561 0 48373 48375
spec 102 1 3859
subst 1341 0 3561 48376 48377
mp 1745 3859 48378
intro 48379
mp 48103 48368 48380
intro 48381
dne 48382
intro 48383
intro 48384
intro 48385
gen 48386
gen 48387
gen 48388
gen 48389
gen 48390
mp 1753 48102 48391
intro 48392
spec 728 1 3859
= 148 214
imp 48395 89
all 48396
spec 219 133 3859
mp 30130 48398 3859
= 169 17
* 169 214
= 48401 241
* 167 214
* 133 214
= 48403 48404
= 167 133
imp 48405 48406
* 1215 214
= 48408 242
= 1215 5
imp 48409 48410
all 48411
spec 250 169 3859
spec 48412 17 48413
spec 48407 1 48414
* 167 1
= 48416 726
* 167 305
= 48418 1
* 1600 5
* 18036 17
= 48421 1
spec 37887 17 37888
subst 48422 167 1736 48423 3859
* 5 47897
= 1 48421
* 47897 5
* 48190 17
= 48428 1
* 133 37750
* 148 1731
= 48431 1
* 1307 148
* 1736 1
* 17 1506
= 48434 48435
spec 37813 133 37814
spec 48436 148 48437
* 169 148
= 48418 35003
spec 34475 5 34476
refl 48439
law 48442
subst 48440 169 1307 48441 48443
= 1 48418
* 148 70
= 48416 48446
* 1471 1
* 305 59
= 48448 48449
all 48450
spec 86 133 3859
spec 48451 5 48452
spec 48447 148 48453
subst 48445 48439 48430 48454 48443
subst 48432 48439 48433 48444 48455
subst 48432 48433 48425 48438 48456
* 133 1504
* 148 18077
= 48459 1506
refl 48458
law 48461
subst 48460 1504 37750 37889 48462
* 48190 1
* 148 1473
= 48464 48465
spec 48451 148 48452
spec 48466 5 48467
subst 48429 48458 48430 48463 48468
subst 48429 48430 48425 48457 48469
= 48421 17812
spec 37887 133 37888
refl 48420
law 48473
subst 48471 1600 47897 48472 48474
subst 48422 48427 48425 48470 48475
subst 48426 48420 48425 48476 48474
subst 48419 48433 48425 48438 48444
subst 48419 48425 48420 48477 48478
subst 48419 48420 1736 48424 48479
subst 48417 148 214 3859 48480
mp 48402 48415 48481
mp 48400 3859 48482
intro 48483
gen 48484
mp 48397 48399 48485
intro 48486
dne 48487
mp 1338 48394 48488
intro 48489
mp 730 3859 48490
intro 48491
gen 48492
mp 1698 3859 48493
intro 48494
dne 48495
intro 48496
intro 48497
gen 48498
gen 48499
gen 48500
mp 1709 48393 48501
intro 48502
* 1600 1
= 48504 167
imp 48505 89
all 48506
imp 48507 89
spec 48506 1 3859
= 48420 1
* 133 70
* 148 169
= 48512 1506
refl 48511
law 48514
subst 48513 70 5 3859 48515
* 1 1741
= 1 48512
= 48512 1
* 133 17812
* 148 1307
= 48521 1
* 1 780
* 5 1600
= 48524 59
spec 34475 17 34476
refl 48523
law 48527
subst 48525 780 1741 48526 48528
* 583 17
* 37750 1
* 5 1506
= 48531 48532
spec 85 133 37390
spec 48533 17 48534
* 726 17
* 1504 133
= 48537 583
refl 48536
law 48539
subst 48538 726 583 34477 48540
= 1 48537
* 148 59
= 48312 48543
spec 48451 1 48452
spec 48544 17 48545
subst 48542 48536 48520 48546 48540
subst 48522 48536 48530 48541 48547
subst 48522 48530 48523 48535 48548
subst 48522 48523 48517 48529 48549
subst 48513 70 17812 17912 48515
subst 48519 48520 48517 48550 48551
subst 48518 48511 48517 48552 48515
* 1741 1
= 48427 1
* 17 583
= 48430 1
* 17812 133
* 1307 1
* 5 726
= 48559 48560
spec 85 17 37390
spec 48561 133 48562
* 70 133
= 48439 34474
refl 48564
law 48566
subst 48565 70 17812 17912 48567
= 1 48439
all 48544
spec 86 17 3859
spec 48570 1 48571
spec 37812 133 48572
subst 48569 48564 48556 48573 48567
subst 48557 48564 48558 48568 48574
subst 48557 48558 48517 48563 48575
* 17 726
= 48458 726
refl 48577
law 48579
subst 48578 726 583 34477 48580
* 47897 1
* 133 1506
= 48582 48583
spec 48570 133 48571
spec 48584 1 48585
subst 48555 48577 48556 48581 48586
subst 48555 48556 48517 48576 48587
= 48420 64
refl 1695
law 48590
subst 48589 780 1741 48526 48591
subst 48510 48554 48517 48588 48592
subst 48510 48517 48511 48553 48593
subst 48510 48511 169 48516 48594
mp 1696 48509 48595
intro 48596
mp 48508 3859 48597
intro 48598
gen 48599
mp 1340 3859 48600
intro 48601
dne 48602
intro 48603
gen 48604
gen 48605
gen 48606
mp 1703 48503 48607
intro 48608
= 1506 17
imp 48610 89
all 48611
imp 48612 89
= 1473 133
imp 48614 89
all 48615
imp 48616 89
= 48543 17
spec 48615 59 3859
* 305 69
= 48620 1
* 18077 5
= 48622 1
= 48622 64
refl 48312
law 48625
subst 48624 1504 133 3859 48626
subst 48623 726 17 3859 48627
= 1 48622
spec 37926 1 37927
subst 48629 48312 48543 48630 48626
subst 48621 48312 17 48628 48631
mp 48618 48619 48632
intro 48633
mp 48617 3859 48634
intro 48635
gen 48636
mp 729 3859 48637
intro 48638
dne 48639
mp 48613 3859 48640
intro 48641
gen 48642
mp 729 3859 48643
intro 48644
dne 48645
intro 48646
intro 48647
gen 48648
gen 48649
gen 48650
mp 1694 48609 48651
intro 48652
imp 799 1419
all 48654
imp 48655 89
imp 756 48656
imp 48657 89
imp 48658 89
imp 909 48659
imp 48660 89
imp 48661 89
all 48662
imp 48663 89
imp 31244 48664
= 25 148
imp 48666 89
all 48667
imp 48668 89
imp 48669 1683
all 48670
spec 1686 5 3859
spec 48671 5 48672
spec 48665 1 48673
spec 107 5 3859
mp 31234 48674 48675
gen 48676
gen 48677
mp 1689 48653 48678
intro 48679
= 25 326
imp 48681 89
all 48682
imp 48683 89
imp 48684 1683
all 48685
all 48686
imp 1686 48687
all 48688
= 25 0
imp 48690 89
all 48691
imp 48692 89
imp 48693 1683
all 48694
all 48695
ind 1686
imp 843 1356
all 48698
imp 48699 89
imp 92 48700
imp 48701 89
imp 48702 89
imp 756 48703
imp 48704 89
spec 1681 1 3859
= 70 17
imp 48707 89
all 48708
imp 48709 89
imp 843 843
imp 756 48711
all 48712
imp 48713 89
imp 48710 48714
imp 48715 89
imp 48716 89
imp 1341 48717
imp 48718 89
spec 1354 5 3859
mp 48693 48720 3859
subst 1320 5 0 48721 30753
spec 1364 1 3859
subst 48719 0 5 48722 48723
mp 48705 48706 48724
intro 48725
intro 48726
gen 48727
gen 48728
mp 48696 48697 48729
imp 1380 1331
= 1383 17
imp 48732 89
all 48733
imp 48734 89
imp 48735 89
imp 850 48736
imp 48737 89
imp 905 48738
imp 48739 89
imp 48731 48740
imp 48741 89
imp 48742 89
all 48743
spec 1417 1 3859
spec 1416 5 48745
imp 1674 89
all 48747
imp 48748 89
imp 1557 89
all 48750
imp 4387 1683
= 25 473
imp 48753 89
all 48754
imp 48755 89
imp 48756 1683
all 48757
spec 48758 1 3859
spec 48752 17 48759
spec 740 1 3859
spec 739 133 48761
= 134 303
imp 48763 89
all 48764
imp 48765 89
imp 971 207
imp 1654 48767
= 503 17
imp 48769 89
all 48770
imp 48771 89
imp 129 4367
imp 48772 48773
all 48774
spec 146 214 3859
spec 48775 17 48776
spec 48768 326 48777
mp 48739 3859 3859
intro 48779
intro 48780
mp 48741 3859 48781
intro 48782
dne 48783
= 0 17
imp 48785 89
= 2 133
imp 48787 89
all 48788
imp 48789 89
spec 41238 17 41239
spec 112 17 3859
mp 48790 48791 48792
subst 212 0 17 3859 41256
mp 1380 3859 48794
intro 48795
mp 48786 48793 48796
mp 905 48784 48797
mp 850 3859 3859
intro 48799
intro 48800
mp 48737 48798 48801
intro 48802
dne 48803
mp 850 48778 48804
mp 48766 48805 3859
mp 29521 48762 48806
mp 795 48760 48807
imp 1721 1541
all 48809
imp 48810 89
imp 909 48811
imp 48812 89
imp 48813 89
imp 799 48814
imp 48815 89
imp 48816 89
all 48817
imp 48818 89
spec 48817 1 3859
= 17 133
imp 10991 48821
+ 1473 133
= 48823 148
imp 48824 89
all 48825
imp 48826 89
imp 48827 89
imp 1599 48828
imp 48829 89
imp 1882 48830
imp 48831 89
imp 48822 48832
imp 48833 89
imp 1721 756
imp 909 48835
all 48836
imp 48837 89
imp 799 48838
imp 48839 89
imp 48840 89
imp 843 48841
imp 48842 89
imp 48843 48816
imp 48834 48844
= 5 148
imp 11177 48846
+ 34487 17
= 48848 305
imp 48849 89
all 48850
imp 48851 89
imp 48852 89
imp 661 48853
imp 48854 89
imp 3145 48855
imp 48856 89
imp 48847 48857
imp 48858 89
imp 48282 756
imp 843 48860
all 48861
imp 48862 89
imp 1721 48863
imp 48864 89
imp 48865 89
imp 756 48866
imp 48867 89
imp 48282 48835
all 48869
imp 48870 89
imp 799 48871
imp 48872 89
imp 48873 89
imp 1721 48874
imp 48875 89
imp 48868 48876
imp 48859 48877
all 48878
imp 19925 1649
* 479 1
+ 48881 17
= 48882 133
imp 48883 89
all 48884
imp 48885 89
imp 48886 89
imp 535 48887
imp 48888 89
imp 3096 48889
imp 48890 89
imp 48880 48891
imp 48892 89
imp 3767 756
imp 843 48894
all 48895
imp 48896 89
imp 48282 48897
imp 48898 89
imp 48899 89
imp 756 48900
imp 48901 89
imp 3767 1428
all 48903
imp 48904 89
imp 843 48905
imp 48906 89
imp 48907 89
imp 48282 48908
imp 48909 89
imp 48902 48910
imp 48893 48911
all 48912
all 48913
spec 1679 133 3859
spec 48914 17 48915
spec 48879 5 48916
spec 48845 1 48917
mp 1666 48918 3859
mp 1557 48919 3859
mp 1674 48820 48920
intro 48921
mp 48819 3859 48922
intro 48923
gen 48924
mp 48751 48808 48925
intro 48926
dne 48927
mp 48749 3859 48928
intro 48929
gen 48930
mp 48744 48746 48931
intro 48932
dne 48933
mp 1683 3859 48934
intro 48935
subst 48719 0 5 48371 48723
mp 48705 48706 48937
intro 48938
mp 1683 3859 48939
intro 48940
mp 48103 48936 48941
intro 48942
dne 48943
intro 48944
gen 48945
gen 48946
intro 48947
gen 48948
mp 48689 48730 48949
mp 1687 48680 48950
intro 48951
imp 799 48835
all 48953
imp 48954 89
imp 799 48955
imp 48956 89
imp 48957 89
imp 909 48958
imp 48959 89
imp 48960 48816
imp 1721 1419
all 48962
imp 48963 89
imp 756 48964
imp 48965 89
imp 48966 89
imp 799 48967
imp 48968 89
imp 843 48835
all 48970
imp 48971 89
imp 799 48972
imp 48973 89
imp 48974 89
imp 756 48975
imp 48976 89
imp 48969 48977
all 48978
spec 1439 17 3859
spec 48979 133 48980
spec 48961 1 48981
+ 148 1473
= 1482 48983
imp 48984 89
all 48985
imp 48986 89
imp 48987 89
all 48988
imp 48989 89
+ 148 34439
+ 305 34487
= 48991 48992
imp 48993 89
all 48994
imp 48995 89
imp 48996 89
all 48997
imp 48998 89
imp 48843 48960
imp 48999 49000
+ 305 34496
+ 133 48881
= 49002 49003
imp 49004 89
all 49005
imp 49006 89
imp 49007 89
all 49008
imp 49009 89
imp 799 48860
all 49011
imp 49012 89
imp 1721 49013
imp 49014 89
imp 49015 89
imp 909 49016
imp 49017 89
imp 49018 48868
imp 49010 49019
all 49020
+ 148 34504
* 536 1
+ 133 49023
= 49022 49024
imp 49025 89
all 49026
imp 49027 89
imp 49028 89
all 49029
imp 49030 89
imp 909 48894
all 49032
imp 49033 89
imp 48282 49034
imp 49035 89
imp 49036 89
imp 843 49037
imp 49038 89
imp 49039 48902
imp 49031 49040
all 49041
all 49042
spec 1562 133 3859
spec 49043 5 49044
spec 49021 17 49045
spec 49001 1 49046
imp 10991 1381
+ 1473 5
= 49049 148
imp 49050 89
all 49051
imp 49052 89
imp 49053 89
imp 1609 49054
imp 49055 89
imp 1882 49056
imp 49057 89
imp 49048 49058
imp 49059 89
+ 17 34439
= 49061 48992
imp 49062 89
all 49063
imp 49064 89
imp 49065 89
all 49066
imp 49067 89
imp 49060 49068
imp 1400 17807
= 1402 305
imp 49071 89
all 49072
imp 49073 89
imp 49074 89
imp 299 49075
imp 49076 89
imp 649 49077
imp 49078 89
imp 49070 49079
imp 49080 89
+ 473 726
= 1459 49082
imp 49083 89
all 49084
imp 49085 89
imp 49086 89
all 49087
imp 49088 89
imp 49081 49089
all 49090
spec 1646 17 3859
spec 49091 133 49092
spec 49069 5 49093
mp 1666 49094 3859
mp 48990 49047 49095
mp 1557 49096 3859
mp 1549 48982 49097
intro 49098
intro 49099
gen 49100
gen 49101
gen 49102
gen 49103
mp 1680 48952 49104
intro 49105
imp 1380 212
= 41169 148
imp 49108 89
imp 1568 49109
imp 49110 89
imp 49111 89
all 49112
imp 49113 89
imp 905 49114
imp 49115 89
imp 49107 49116
imp 49117 89
imp 49118 89
all 49119
= 1366 305
imp 49121 89
imp 850 49122
imp 49123 89
imp 49124 89
all 49125
imp 49126 89
imp 649 49127
imp 49128 89
imp 1586 49129
imp 49130 89
imp 49131 89
all 49132
imp 49133 89
spec 1594 17 3859
spec 49134 5 49135
+ 305 1506
= 1505 49137
imp 49138 89
all 49139
imp 49140 89
imp 49141 89
all 49142
imp 49143 89
spec 49142 1 3859
+ 5 70
+ 133 47753
= 49146 49147
spec 1638 0 3859
= 1459 1
= 3748 1
* 133 0
+ 148 49152
= 1 49153
= 49153 1
+ 133 0
add0 133
law 49157
= 49153 149
refl 49147
law 49160
subst 49159 47753 0 41249 49161
subst 49155 49156 133 49158 49162
subst 49154 49147 133 49163 49161
imp 1380 42812
+ 726 17
= 49166 148
imp 49167 89
all 49168
imp 49169 89
imp 49170 89
imp 1056 49171
imp 49172 89
imp 905 49173
imp 49174 89
imp 49165 49175
imp 49176 89
imp 1648 1400
= 168 305
imp 49179 89
imp 1609 49180
imp 49181 89
imp 49182 89
all 49183
imp 49184 89
imp 791 49185
imp 49186 89
imp 49178 49187
imp 49188 89
imp 1648 17807
+ 1506 5
= 49191 305
imp 49192 89
all 49193
imp 49194 89
imp 49195 89
imp 1568 49196
imp 49197 89
imp 791 49198
imp 49199 89
imp 49190 49200
imp 49201 89
imp 49202 49108
imp 49189 49203
imp 10991 1400
+ 18077 1
= 49206 473
imp 49207 89
imp 3380 49208
imp 49209 89
imp 49210 89
all 49211
imp 49212 89
imp 1882 49213
imp 49214 89
imp 49205 49215
imp 49216 89
imp 10991 11011
= 49049 473
imp 49219 89
all 49220
imp 49221 89
imp 49222 89
imp 1609 49223
imp 49224 89
imp 1882 49225
imp 49226 89
imp 49218 49227
imp 49228 89
imp 49229 1611
imp 49217 49230
all 49231
= 1569 479
imp 49233 89
imp 1568 49234
imp 49235 89
imp 49236 89
all 49237
imp 49238 89
imp 905 49239
imp 49240 89
imp 1564 49241
imp 49242 89
imp 1380 11015
= 1383 479
imp 49245 89
all 49246
imp 49247 89
imp 49248 89
imp 850 49249
imp 49250 89
imp 905 49251
imp 49252 89
imp 49244 49253
imp 49254 89
= 1366 473
imp 49255 49256
imp 49243 49257
all 49258
all 49259
spec 1634 133 3859
spec 49260 17 49261
spec 49232 1 49262
spec 49204 5 49263
mp 49118 49264 3859
mp 49177 49265 3859
subst 49151 133 49147 49164 49266
+ 17812 5
= 1 3748
= 3748 42
refl 1402
law 49271
subst 49270 70 17812 17912 49272
subst 49269 1402 49268 49273 49272
+ 5 17812
spec 17956 17812 17957
= 1459 25
refl 49146
law 49278
subst 49277 70 17812 17912 49279
subst 49150 49275 49268 49276 49280
subst 49150 49268 1402 49274 49281
subst 49150 1402 49147 49267 49282
mp 49148 49149 49283
intro 49284
mp 1640 49145 49285
intro 49286
mp 49144 3859 49287
intro 49288
gen 49289
mp 49120 49136 49290
intro 49291
dne 49292
intro 49293
gen 49294
gen 49295
gen 49296
mp 1647 49106 49297
intro 49298
imp 1648 1380
+ 1600 1
= 49301 305
imp 49302 89
imp 1609 49303
imp 49304 89
imp 49305 89
all 49306
imp 49307 89
imp 791 49308
imp 49309 89
imp 49300 49310
imp 49311 89
imp 49202 1573
imp 49312 49313
imp 791 49314
imp 49229 1614
imp 49217 49316
imp 1882 49317
all 49318
imp 49256 89
imp 850 49320
imp 49321 89
imp 49255 49322
imp 49243 49323
imp 905 49324
all 49325
all 49326
spec 1628 133 3859
spec 49327 17 49328
spec 49319 5 49329
spec 49315 1 49330
mp 905 49331 48797
mp 1580 49332 3859
mp 1394 49333 3859
mp 1367 3859 3859
intro 49335
intro 49336
mp 1369 49334 49337
intro 49338
dne 49339
mp 1367 3859 49340
intro 49341
= 870 1
mp 1382 3859 3859
intro 49344
intro 49345
mp 1393 3859 49346
intro 49347
dne 49348
mp 1380 49349 3859
spec 3 1 3859
= 870 13
= 780 1
* 0 5
spec 49 5 3859
= 780 17812
subst 49356 17 0 3859 47936
subst 49353 49354 0 49355 49357
refl 1366
law 49359
subst 49352 69 0 49358 49360
subst 49343 2 1 49351 49361
subst 49343 1 133 49350 49362
mp 1367 3859 49363
intro 49364
mp 1704 49342 49365
intro 49366
dne 49367
intro 49368
intro 49369
gen 49370
gen 49371
gen 49372
gen 49373
mp 1635 49299 49374
intro 49375
mp 1577 3859 3859
intro 49377
intro 49378
mp 1579 3859 49379
intro 49380
dne 49381
mp 905 49382 3859
= 870 148
imp 49384 89
imp 1654 49385
imp 49386 89
= 1655 305
imp 49388 89
all 49389
imp 49390 89
imp 49391 89
imp 1654 49392
imp 49393 89
imp 1599 49389
imp 49395 89
+ 18036 1
= 49397 473
imp 49398 89
imp 3380 49399
imp 49400 89
imp 1649 89
imp 11129 49402
+ 1600 5
= 49404 305
imp 49405 89
imp 923 49406
imp 49407 89
= 503 473
imp 49409 89
all 49410
imp 49411 89
= 18043 473
imp 49413 89
imp 49412 49414
imp 49415 89
= 34406 473
imp 49417 89
imp 3380 49418
imp 49419 89
imp 49420 45483
imp 49416 49421
= 304 479
imp 49423 89
all 49424
imp 49425 89
* 473 305
+ 49427 133
= 49428 479
imp 49429 89
imp 49426 49430
imp 49431 89
+ 34439 1
= 49433 479
imp 49434 89
imp 11010 49435
imp 49436 89
imp 11135 11130
imp 49438 89
imp 49437 49439
imp 49432 49440
all 49441
* 479 473
+ 49443 17
= 49444 536
imp 49445 89
imp 2639 49446
imp 49447 89
= 7 536
imp 49449 89
all 49450
imp 49451 89
+ 34496 1
= 49453 536
imp 49454 89
imp 49452 49455
imp 49456 89
imp 49457 11148
imp 49448 49458
all 49459
all 49460
= 503 1039
imp 49462 89
all 49463
imp 49464 89
+ 37203 17
= 49466 1039
imp 49467 89
imp 49465 49468
imp 49469 89
= 7 1039
imp 49471 89
all 49472
imp 49473 89
+ 34504 1
= 49475 1039
imp 49476 89
imp 49474 49477
imp 49478 89
imp 49479 290
imp 49470 49480
all 49481
all 49482
all 49483
= 1601 1995
imp 49485 89
imp 1599 49486
imp 49487 89
= 1610 1995
imp 49489 89
imp 1609 49490
imp 49491 89
imp 49492 290
imp 49488 49493
all 49494
all 49495
all 49496
all 49497
spec 1621 305 3859
spec 49498 148 49499
spec 49484 133 49500
spec 49461 5 49501
spec 49442 1 49502
spec 49422 17 49503
mp 49408 49504 3859
mp 49396 49505 3859
mp 1649 3859 3859
intro 49507
intro 49508
mp 49403 49506 49509
intro 49510
dne 49511
subst 49401 5 17 49512 3859
intro 49513
mp 1599 3859 3859
mp 49388 49515 3859
intro 49516
mp 49396 49514 49517
mp 1605 3859 49518
intro 49519
gen 49520
mp 49390 3859 49521
intro 49522
dne 49523
intro 49524
mp 49391 3859 3859
intro 49526
intro 49527
mp 49393 3859 49528
intro 49529
dne 49530
mp 49391 49525 49531
intro 49532
mp 1654 3859 3859
intro 49534
intro 49535
mp 49393 3859 49536
intro 49537
dne 49538
mp 1654 49533 49539
intro 49540
imp 1648 48846
imp 791 49394
imp 49543 89
imp 49542 49544
mp 49543 3859 3859
intro 49546
intro 49547
mp 49545 3859 49548
intro 49549
dne 49550
mp 791 49551 3859
mp 49394 49541 49552
intro 49553
mp 1570 3859 3859
intro 49555
intro 49556
mp 1572 3859 49557
intro 49558
dne 49559
mp 1570 49554 49560
intro 49561
mp 1568 3859 3859
intro 49563
intro 49564
mp 1572 3859 49565
intro 49566
dne 49567
mp 1568 49562 49568
intro 49569
mp 1573 49570 3859
mp 49387 3859 49571
intro 49572
gen 49573
mp 1575 49383 49574
intro 49575
dne 49576
intro 49577
intro 49578
intro 49579
gen 49580
gen 49581
gen 49582
gen 49583
mp 1629 49376 49584
intro 49585
= 305 214
imp 49587 89
all 49588
spec 426 148 3859
= 421 326
imp 49591 89
all 49592
imp 49593 89
= 421 303
imp 49595 89
all 49596
imp 49597 89
imp 4377 425
imp 49598 49599
spec 7152 189 7153
spec 49600 148 49601
imp 112 431
spec 196 0 3859
spec 49603 17 49604
mp 48790 49605 48792
mp 49594 49602 49606
intro 49515
intro 49608
mp 1604 3859 49609
intro 49610
dne 49611
mp 1599 49607 49612
mp 1882 49590 49613
imp 286 89
imp 46764 49615
imp 49616 89
= 304 6
imp 49618 89
all 49619
imp 49620 89
* 214 148
+ 49622 133
= 49623 473
imp 49624 89
imp 49621 49625
imp 49626 89
= 17815 473
imp 49628 89
imp 194 49629
imp 49630 89
= 134 305
imp 49632 89
all 49633
imp 49634 89
= 8 473
imp 49636 89
all 49637
imp 49638 89
imp 49639 20083
imp 34324 49640
spec 235 148 3859
spec 49641 17 49642
= 503 189
imp 49644 89
all 49645
imp 49646 89
= 17817 479
+ 58 148
= 49649 479
imp 49650 795
imp 49648 49651
imp 49647 49652
= 304 326
imp 49654 89
all 49655
imp 49656 89
* 189 5
+ 49658 133
= 49659 536
+ 3582 305
= 49661 536
imp 49662 225
imp 49660 49663
imp 49657 49664
all 49665
= 2499 303
imp 49667 89
all 49668
imp 49669 89
+ 16206 148
= 49671 1039
= 332 1039
imp 49673 225
imp 49672 49674
imp 49670 49675
all 49676
all 49677
= 312 1995
= 315 1995
imp 49680 225
imp 49679 49681
imp 310 49682
all 49683
all 49684
all 49685
= 312 2076
= 315 2076
imp 49688 225
imp 49687 49689
imp 310 49690
all 49691
all 49692
all 49693
all 49694
spec 324 473 3859
spec 49695 1 49696
spec 49686 5 49697
spec 49678 133 49698
spec 49666 17 49699
spec 49653 148 49700
mp 194 49701 3859
mp 49628 49702 3859
mp 49624 49703 3859
mp 34568 49643 49704
= 2499 189
imp 49706 89
all 49707
imp 49708 89
* 6 305
+ 49710 148
= 49711 479
+ 58 17
= 49713 479
imp 49714 49639
imp 49712 49715
imp 49709 49716
= 3170 326
imp 49718 89
all 49719
imp 49720 89
+ 49658 305
= 49722 536
+ 3582 133
= 49724 536
imp 49725 225
imp 49723 49726
imp 49721 49727
all 49728
= 3097 303
imp 49730 89
all 49731
imp 49732 89
+ 16206 473
= 49734 1039
imp 49735 49674
imp 49733 49736
all 49737
all 49738
spec 49686 133 49697
spec 49739 5 49740
spec 49729 148 49741
spec 49717 17 49742
mp 49621 49743 3859
mp 49624 49744 3859
mp 49628 49745 3859
mp 49635 49705 49746
mp 46764 3859 49747
+ 49622 5
= 49623 49749
= 23038 42
imp 49751 46764
+ 1 305
= 49753 13
imp 49754 11135
all 49755
spec 46 133 3859
spec 49756 5 49757
spec 49752 49622 49758
= 49711 1
= 17817 49713
subst 11011 148 17 49747 11013
subst 49761 17 148 49762 17904
subst 17818 17815 473 3859 17904
subst 10988 17815 49749 49763 49764
subst 49760 473 49749 49765 3859
mp 49750 49759 49766
mp 286 49748 49767
intro 49768
intro 49769
mp 49628 3859 3859
intro 49771
intro 49772
mp 49630 3859 49773
intro 49774
dne 49775
mp 49628 49770 49776
intro 49777
mp 194 3859 3859
intro 49779
intro 49780
mp 49630 3859 49781
intro 49782
dne 49783
mp 194 49778 49784
intro 49785
= 17805 479
imp 49787 89
imp 4367 49788
imp 49789 89
subst 49790 305 214 3859 3859
mp 49631 49786 49791
intro 49792
mp 49624 3859 3859
intro 49794
intro 49795
mp 49626 3859 49796
intro 49797
dne 49798
mp 49624 49793 49799
intro 49800
mp 49621 3859 3859
intro 49802
intro 49803
mp 49626 3859 49804
intro 49805
dne 49806
mp 49621 49801 49807
intro 49808
= 2499 5
imp 49810 89
all 49811
imp 49812 89
+ 35003 148
= 49814 479
imp 49815 89
imp 49813 49816
imp 49817 89
subst 49818 305 214 3859 3859
mp 49627 49809 49819
mp 49617 3859 49820
intro 49821
gen 49822
mp 49589 49614 49823
intro 49824
dne 49825
intro 49826
intro 49827
gen 49828
gen 49829
gen 49830
gen 49831
gen 49832
gen 49833
mp 1622 49586 49834
intro 49835
= 1366 148
imp 49837 89
imp 850 49838
imp 49839 89
imp 49840 89
all 49841
imp 49842 89
imp 49843 89
all 49844
imp 49845 89
imp 425 49846
spec 1378 5 3859
spec 49847 1 49848
mp 425 49849 47747
imp 49120 89
imp 1648 212
imp 1614 89
all 49853
imp 49854 89
imp 791 49855
imp 49856 89
imp 49852 49857
imp 49858 89
imp 49859 89
all 49860
imp 49861 89
spec 49860 5 3859
imp 1573 49312
imp 1614 49217
all 49865
imp 49322 49243
all 49867
all 49868
spec 1584 133 3859
spec 49869 17 49870
spec 49866 5 49871
spec 49864 1 49872
mp 1370 49873 3859
mp 1580 49863 49874
intro 49875
mp 49862 3859 49876
intro 49877
gen 49878
mp 1372 3859 49879
intro 49880
dne 49881
mp 49851 3859 49882
intro 49883
gen 49884
mp 1375 49850 49885
intro 49886
dne 49887
mp 1593 3859 49888
intro 49889
= 0 0
imp 212 49891
* 5 0
+ 49893 1
= 49894 17
imp 49895 89
imp 299 49896
imp 49897 89
imp 49898 89
all 49899
imp 49900 89
imp 425 49901
imp 49902 89
imp 49892 49903
imp 49904 89
spec 1591 0 3859
intro 41256
mp 49892 3859 49907
mp 425 47240 3859
mp 26288 49909 41247
intro 49910
dne 49911
intro 49912
mp 49902 49908 49913
intro 49914
mp 49905 49906 49915
intro 49916
mp 1593 3859 49917
intro 49918
mp 213 49890 49919
intro 49920
dne 49921
gen 49922
gen 49923
mp 1595 49836 49924
intro 49925
spec 26290 17 26291
= 421 189
imp 49928 89
all 49929
imp 49930 89
imp 207 425
imp 49931 49932
spec 7152 214 7153
spec 49933 17 49934
spec 49603 1 49604
mp 112 49936 41241
mp 431 49935 49937
mp 1369 3859 48801
intro 49939
dne 49940
mp 850 49938 49941
mp 905 49927 49942
subst 1381 17 0 3859 22935
mp 48785 49943 49944
intro 49945
dne 49946
intro 49947
mp 1564 3859 49948
spec 1574 1 3859
mp 1370 49950 3859
intro 49951
intro 49952
mp 1577 49949 49953
intro 49954
intro 49955
gen 49956
gen 49957
gen 49958
gen 49959
mp 1585 49926 49960
intro 49961
+ 133 69
+ 0 70
= 49963 49964
imp 49965 89
all 49966
imp 49967 89
imp 49968 89
all 49969
imp 49970 89
spec 1469 1 3859
spec 1468 5 49972
+ 148 69
= 49974 49964
imp 49975 89
all 49976
imp 49977 89
imp 49978 89
all 49979
imp 49980 89
+ 148 70
= 49963 49982
imp 49983 89
all 49984
imp 49985 89
imp 49986 89
all 49987
imp 49988 89
+ 148 169
+ 305 726
= 49990 49991
imp 49992 89
all 49993
imp 49994 89
imp 49995 89
all 49996
imp 49997 89
+ 305 169
+ 17 726
= 49999 50000
imp 50001 89
all 50002
imp 50003 89
imp 50004 89
all 50005
imp 50006 89
= 49990 50000
imp 50008 89
all 50009
imp 50010 89
imp 50011 89
all 50012
imp 50013 89
imp 50007 50014
imp 49998 50015
+ 305 1504
= 50017 1516
imp 50018 89
all 50019
imp 50020 89
imp 50021 89
all 50022
imp 50023 89
= 50017 1507
imp 50025 89
all 50026
imp 50027 89
imp 50028 89
all 50029
imp 50030 89
imp 1514 50031
imp 50024 50032
all 50033
spec 1502 1 3859
spec 1501 5 50035
spec 50034 17 50036
spec 50016 0 50037
+ 133 70
= 49974 50039
imp 50040 89
all 50041
imp 50042 89
imp 50043 89
all 50044
imp 50045 89
= 1459 49991
imp 50047 89
all 50048
imp 50049 89
imp 50050 89
all 50051
imp 50052 89
imp 50007 50053
spec 1526 1 3859
spec 1525 17 50055
spec 50054 5 50056
= 70 305
imp 50058 89
all 50059
imp 50060 89
+ 305 34439
+ 17 34487
= 50062 50063
imp 50064 89
all 50065
imp 50066 89
imp 50067 89
all 50068
imp 50069 89
imp 50070 50007
imp 50061 50071
= 726 473
imp 50073 89
all 50074
imp 50075 89
+ 133 34496
+ 17 48881
= 50077 50078
imp 50079 89
all 50080
imp 50081 89
imp 50082 89
all 50083
imp 50084 89
imp 50085 1514
imp 50076 50086
all 50087
spec 1536 1 3859
spec 1535 133 50089
spec 50088 17 50090
spec 50072 5 50091
mp 1546 3859 3859
intro 50093
intro 50094
mp 1548 3859 50095
intro 50096
dne 50097
mp 909 3859 3859
intro 50099
intro 50100
mp 1545 50098 50101
intro 50102
dne 50103
mp 909 50092 50104
mp 1481 50105 3859
mp 50046 50057 50106
mp 49989 50038 50107
spec 1539 1 3859
spec 1538 17 50109
mp 843 3859 3859
intro 50111
intro 50112
mp 1548 3859 50113
intro 50114
dne 50115
mp 843 50110 50116
mp 49981 50108 50117
mp 49971 49973 50118
mp 756 3859 50119
mp 909 3859 50104
imp 799 29690
all 50122
imp 50123 89
imp 50061 50124
imp 50125 89
imp 50126 89
imp 48055 50127
mp 50126 3859 3859
intro 50129
intro 50130
mp 50128 3859 50131
intro 50132
dne 50133
mp 50123 3859 3859
intro 50135
intro 50136
mp 50125 50134 50137
intro 50138
dne 50139
spec 50122 1 50140
+ 305 69
= 50142 49964
imp 50143 89
all 50144
imp 50145 89
imp 50146 89
all 50147
imp 50148 89
spec 1468 133 49972
= 50142 49982
imp 50151 89
all 50152
imp 50153 89
imp 50154 89
all 50155
imp 50156 89
+ 473 169
= 50158 49991
imp 50159 89
all 50160
imp 50161 89
imp 50162 89
all 50163
imp 50164 89
= 50158 50000
imp 50166 89
all 50167
imp 50168 89
imp 50169 89
all 50170
imp 50171 89
imp 50007 50172
imp 50165 50173
+ 479 1504
= 50175 1516
imp 50176 89
all 50177
imp 50178 89
imp 50179 89
all 50180
imp 50181 89
= 50175 1507
imp 50183 89
all 50184
imp 50185 89
imp 50186 89
all 50187
imp 50188 89
imp 1514 50189
imp 50182 50190
all 50191
spec 1501 133 50035
spec 50192 17 50193
spec 50174 0 50194
+ 305 70
= 49974 50196
imp 50197 89
all 50198
imp 50199 89
imp 50200 89
all 50201
imp 50202 89
spec 50054 133 50056
= 70 473
imp 50205 89
all 50206
imp 50207 89
= 49002 50078
imp 50209 89
all 50210
imp 50211 89
imp 50212 89
all 50213
imp 50214 89
imp 50215 50007
imp 50208 50216
= 726 479
imp 50218 89
all 50219
imp 50220 89
+ 133 34504
+ 17 49023
= 50222 50223
imp 50224 89
all 50225
imp 50226 89
imp 50227 89
all 50228
imp 50229 89
imp 50230 1514
imp 50221 50231
all 50232
spec 1535 148 50089
spec 50233 17 50234
spec 50217 133 50235
mp 799 50236 3859
+ 148 34487
= 50062 50238
imp 50239 89
all 50240
imp 50241 89
imp 50242 89
all 50243
imp 50244 89
+ 473 34496
= 50246 50078
imp 50247 89
all 50248
imp 50249 89
imp 50250 89
all 50251
imp 50252 89
+ 17 34496
+ 473 48881
= 50254 50255
imp 50256 89
all 50257
imp 50258 89
imp 50259 89
all 50260
imp 50261 89
imp 50253 50262
+ 17 34504
= 50264 49024
imp 50265 89
all 50266
imp 50267 89
imp 50268 89
all 50269
imp 50270 89
imp 50230 50271
all 50272
spec 1526 148 3859
spec 50273 133 50274
spec 50263 17 50275
mp 50245 50276 3859
mp 48999 50237 50277
mp 50203 50204 50278
mp 50157 50195 50279
mp 843 50110 3859
mp 49981 50280 50281
mp 50149 50150 50282
mp 909 50141 50283
mp 799 50284 3859
intro 50285
intro 50286
gen 50287
mp 1551 50121 50288
intro 50289
mp 1554 50120 50290
intro 50291
intro 50292
intro 50293
gen 50294
gen 50295
gen 50296
gen 50297
mp 1563 49962 50298
intro 50299
+ 0 1506
= 1505 50301
imp 50302 89
all 50303
imp 50304 89
imp 50305 89
all 50306
imp 50307 89
+ 17 49152
= 50309 1460
imp 50310 89
all 50311
imp 50312 89
spec 50306 0 3859
+ 5 47753
= 50315 49964
spec 50311 1 3859
= 50309 1
+ 0 169
= 1 50319
= 50319 1
+ 0 17812
spec 3 17812 3859
= 50319 2
refl 49964
law 50325
subst 50324 70 17812 17912 50326
subst 50321 50322 17812 50323 50327
subst 50320 49964 17812 50328 50326
subst 41222 17812 49964 50329 17912
subst 287 70 49964 50330 47760
add0 5
law 50332
= 50309 25
refl 50315
law 50335
subst 50334 47753 0 41249 50336
subst 50318 17884 5 50333 50337
subst 50318 5 49964 50331 50338
mp 50316 50317 50339
intro 50340
mp 50313 50314 50341
intro 50342
mp 50308 3859 50343
intro 50344
gen 50345
mp 1340 3859 50346
intro 50347
dne 50348
intro 50349
gen 50350
gen 50351
mp 1540 50300 50352
intro 50353
+ 133 34487
= 48991 50355
imp 50356 89
all 50357
imp 50358 89
imp 50359 89
all 50360
imp 50361 89
+ 148 48881
= 49002 50363
imp 50364 89
all 50365
imp 50366 89
imp 50367 89
all 50368
imp 50369 89
+ 473 34504
+ 305 49023
= 50371 50372
imp 50373 89
all 50374
imp 50375 89
imp 50376 89
all 50377
imp 50378 89
* 479 780
+ 305 50380
= 50381 50363
imp 50382 89
all 50383
imp 50384 89
spec 50377 69 3859
* 473 69
+ 148 50387
* 473 70
+ 133 50389
= 50388 50390
spec 50383 70 3859
= 50381 1
* 34346 5
+ 148 50394
* 34365 17
+ 305 50396
= 50397 1
+ 305 34346
= 50399 1
= 48991 1
+ 133 48269
* 34365 5
+ 148 50403
= 50404 1
* 1 3385
+ 50406 133
* 479 169
+ 148 50408
= 1 50409
= 50409 1
+ 133 50406
= 149 23038
spec 15 133 3859
spec 50413 50406 50414
= 50409 149
= 50408 1
* 473 17812
* 479 1307
= 50419 1
* 1 34346
* 5 34365
= 50422 59
* 1 479
= 48881 50424
spec 66 473 3859
spec 50425 17 50426
refl 50421
law 50428
subst 50423 34346 3385 50427 50429
* 34488 17
* 480 1
* 5 48881
= 50432 50433
spec 85 473 37390
spec 50434 17 50435
* 34487 17
* 34496 133
= 50438 583
spec 50425 1 50426
refl 50437
law 50441
subst 50439 34487 34488 50440 50442
= 1 50438
* 34504 1
* 536 59
= 50445 50446
all 50447
spec 86 473 3859
spec 50448 1 50449
spec 37350 17 50450
subst 50444 50437 50418 50451 50442
subst 50420 50437 50431 50443 50452
subst 50420 50431 50421 50436 50453
subst 50420 50421 50406 50430 50454
= 50408 48881
refl 50389
law 50457
subst 50456 70 17812 17912 50458
subst 50417 50418 50406 50455 50459
refl 50390
law 50461
subst 50416 50389 50406 50460 50462
subst 50411 50412 50407 50415 50463
subst 50410 50390 50407 50464 50462
= 50404 149
= 50403 1
* 3385 1
* 34533 5
= 50469 1
* 17 34488
* 133 480
= 50472 1
* 17812 473
spec 48561 473 48562
* 70 473
* 169 479
= 50477 50424
refl 50476
law 50479
subst 50478 70 17812 17912 50480
= 1 50477
spec 37812 473 48572
subst 50482 50476 50471 50483 50480
subst 50473 50476 50474 50481 50484
subst 50473 50474 50406 50475 50485
* 17 34487
* 133 34496
= 50488 726
refl 50487
law 50490
subst 50489 34487 34488 50440 50491
* 34533 1
* 133 48881
= 50493 50494
spec 48570 473 48571
spec 50495 1 50496
subst 50470 50487 50471 50492 50497
subst 50470 50471 50406 50486 50498
= 50403 64
refl 48269
law 50501
subst 50500 34346 3385 50427 50502
subst 50467 50468 50406 50499 50503
refl 50402
law 50505
subst 50466 48269 50406 50504 50506
subst 50405 50412 50407 50415 50507
subst 50405 50407 50390 50465 50508
+ 148 64
= 48991 50510
= 1 34365
refl 34346
law 50513
subst 50512 34346 305 3859 50514
refl 1474
law 50516
subst 50511 305 34346 50515 50517
subst 50401 50402 50390 50509 50518
subst 50400 1474 50390 50519 3859
+ 305 17812
= 50397 50521
refl 50395
law 50523
subst 50522 34346 305 3859 50524
subst 50398 1472 50390 50520 50525
* 5 3385
+ 50527 148
= 1 50397
+ 148 50527
= 4215 49753
spec 15 148 3859
spec 50531 50527 50532
= 50397 4215
= 50396 1
* 3385 5
* 34533 17
= 50537 1
* 17 599
* 17 479
* 133 50540
= 50541 1
* 3561 473
= 48554 48577
spec 37813 17 37814
spec 50544 473 50545
* 69 473
* 780 479
= 50548 50424
refl 50547
law 50550
subst 50549 69 3561 47929 50551
= 1 50548
= 1695 48511
spec 48570 5 48571
spec 50554 473 50555
subst 50553 50547 50539 50556 50551
subst 50542 50547 50543 50552 50557
subst 50542 50543 50527 50546 50558
* 17 34439
* 133 34437
= 50561 726
spec 50425 5 50426
refl 50560
law 50564
subst 50562 34439 599 50563 50565
spec 50495 5 50496
subst 50538 50560 50539 50566 50567
subst 50538 50539 50527 50559 50568
= 50396 17812
refl 50394
law 50571
subst 50570 34346 3385 50427 50572
subst 50535 50536 50527 50569 50573
subst 50534 50394 50527 50574 50524
subst 50398 50530 50528 50533 50575
subst 50529 50395 50528 50576 50524
= 50381 4215
= 50380 1
* 473 3561
* 479 1741
= 50581 1
* 5 34346
* 17 34365
= 50584 70
refl 50583
law 50586
subst 50585 34346 3385 50427 50587
* 599 17
* 50540 1
* 17 48881
= 50590 50591
spec 37813 473 37814
spec 50592 17 50593
* 34439 17
* 34437 133
= 50596 583
refl 50595
law 50598
subst 50597 34439 599 50563 50599
= 1 50596
* 34437 1
* 479 70
= 50602 50603
spec 50448 5 50449
spec 50604 17 50605
subst 50601 50595 50580 50606 50599
subst 50582 50595 50589 50600 50607
subst 50582 50589 50583 50594 50608
subst 50582 50583 50527 50588 50609
= 50380 48881
refl 50387
law 50612
subst 50611 69 3561 47929 50613
subst 50579 50580 50527 50610 50614
refl 50388
law 50616
subst 50578 50387 50527 50615 50617
subst 50393 50530 50528 50533 50618
subst 50393 50528 50395 50577 50619
subst 50393 50395 50390 50526 50620
mp 50391 50392 50621
intro 50622
mp 50385 50386 50623
intro 50624
mp 50379 3859 50625
intro 50626
gen 50627
mp 1477 3859 50628
intro 50629
dne 50630
mp 50370 3859 50631
intro 50632
gen 50633
mp 1480 3859 50634
intro 50635
dne 50636
mp 50362 3859 50637
intro 50638
gen 50639
mp 1530 3859 50640
intro 50641
dne 50642
intro 50643
intro 50644
gen 50645
gen 50646
gen 50647
gen 50648
mp 1537 50354 50649
intro 50650
spec 48997 1 3859
= 1507 1505
spec 48985 5 3859
+ 148 18077
= 1 50655
refl 1505
law 50657
subst 50656 1505 1507 3859 50658
mp 50653 50654 50659
intro 50660
mp 48987 50652 50661
intro 50662
mp 48999 3859 50663
intro 50664
gen 50665
mp 1510 3859 50666
intro 50667
dne 50668
mp 48990 3859 50669
intro 50670
gen 50671
mp 1513 3859 50672
intro 50673
dne 50674
intro 50675
gen 50676
gen 50677
gen 50678
mp 1527 50651 50679
intro 50680
= 50062 50355
imp 50682 89
all 50683
imp 50684 89
imp 50685 89
all 50686
imp 50687 89
= 50246 50363
imp 50689 89
all 50690
imp 50691 89
imp 50692 89
all 50693
imp 50694 89
+ 479 34504
= 50696 50372
imp 50697 89
all 50698
imp 50699 89
imp 50700 89
all 50701
imp 50702 89
+ 536 3328
* 1039 1
+ 473 50705
= 50704 50706
imp 50707 89
all 50708
imp 50709 89
imp 50710 89
all 50711
imp 50712 89
* 536 154
+ 479 50714
= 50715 50372
imp 50716 89
all 50717
imp 50718 89
spec 50711 156 3859
* 479 156
+ 473 50721
* 479 25
+ 148 50723
= 50722 50724
spec 50717 25 3859
= 50715 1
+ 473 34365
+ 50728 34496
* 536 148
+ 479 50730
+ 50731 34451
= 50732 1
+ 305 34437
+ 50734 34496
+ 473 37203
+ 50736 34451
= 50737 1
+ 49002 34437
+ 473 34451
+ 50740 37203
= 50741 1
+ 50363 34437
+ 305 34504
+ 50744 37203
= 50745 1
+ 50540 148
+ 50424 50747
* 536 156
+ 305 50749
= 1 50750
= 50750 1
+ 50424 50540
+ 148 50753
* 133 536
+ 537 50755
+ 305 50756
= 50757 1
+ 148 50540
+ 50424 50759
+ 305 50755
+ 537 50761
+ 537 1
= 50762 50763
spec 50531 50540 50532
refl 50760
law 50766
subst 50764 50759 50747 50765 50767
+ 305 50763
+ 537 4215
= 50769 50770
+ 473 8
+ 5 4246
= 50772 50773
all 50774
spec 34 148 3859
spec 50775 50424 50776
spec 50771 50540 50777
subst 50758 50760 50748 50768 50778
= 50750 4215
= 50749 1
* 479 42
+ 5 133
* 536 50783
= 50784 1
+ 48881 34437
+ 34504 37203
= 50787 1
+ 50424 34437
+ 537 37203
= 50790 50763
* 1 536
= 49023 50792
spec 66 479 3859
spec 50793 17 50794
refl 50789
law 50796
subst 50791 34437 50540 50795 50797
+ 1 37203
= 50787 50799
spec 50793 1 50794
refl 50786
law 50802
subst 50800 48881 50424 50801 50803
subst 50788 50789 50753 50798 50804
* 536 8
+ 34504 49023
= 50806 50807
* 1039 8
+ 3328 50705
= 50809 50810
all 50811
spec 74 479 3859
spec 50812 1 50813
spec 50808 17 50814
subst 50785 50786 50753 50805 50815
= 50749 49023
spec 17830 1 17831
refl 50723
law 50819
subst 50817 25 42 50818 50820
subst 50781 50782 50753 50816 50821
refl 50724
law 50823
subst 50780 50723 50753 50822 50824
subst 50752 50754 50748 50779 50825
subst 50751 50724 50748 50826 50824
+ 50424 148
+ 50828 50540
+ 537 305
+ 50830 50755
= 50831 1
+ 50830 1
= 50833 50770
* 17 1039
+ 50835 5
+ 50836 1
+ 50835 8
= 50837 50838
all 50839
spec 23 50424 3859
spec 50840 148 50841
spec 50834 50540 50842
subst 50832 50760 50748 50768 50843
+ 50828 34437
+ 50830 37203
= 50846 50833
refl 50845
law 50848
subst 50847 34437 50540 50795 50849
= 50745 50799
= 50744 1
+ 148 50424
spec 50531 50424 50532
= 50744 4215
refl 50363
law 50856
subst 50855 48881 50424 50801 50857
subst 50852 50853 50828 50854 50858
refl 50743
law 50860
subst 50851 50363 50828 50859 50861
subst 50746 50845 50829 50850 50862
subst 50746 50829 50748 50844 50863
subst 50746 50748 50724 50827 50864
= 50741 50799
refl 50739
law 50867
subst 50866 49002 50363 3859 50868
subst 50742 50743 50724 50865 50869
+ 50540 305
+ 480 50871
= 1 50741
+ 480 305
+ 50874 50540
* 17 536
+ 50876 473
+ 50877 50755
= 50878 1
+ 305 50540
+ 480 50880
+ 473 50755
+ 50876 50882
+ 50876 1
= 50883 50884
+ 1 473
= 4246 50886
spec 15 305 3859
spec 50887 50540 50888
refl 50881
law 50890
subst 50885 50880 50871 50889 50891
+ 50877 1
+ 50876 4246
= 50893 50894
* 133 1039
+ 50896 5
+ 50897 1
+ 50896 8
= 50898 50899
all 50900
spec 23 480 3859
spec 50901 305 50902
spec 50895 50540 50903
subst 50879 50881 50872 50892 50904
+ 50874 34437
+ 50877 37203
= 50907 50893
refl 50906
law 50909
subst 50908 34437 50540 50795 50910
= 50740 1
+ 305 480
spec 50887 480 50888
= 50740 4246
spec 50793 5 50794
refl 49002
law 50917
subst 50915 34496 480 50916 50918
subst 50912 50913 50874 50914 50919
subst 50866 49002 50874 50920 50868
subst 50742 50906 50875 50911 50921
subst 50742 50875 50872 50905 50922
subst 50873 50739 50872 50923 50868
+ 50871 480
+ 50755 473
+ 50926 50876
= 50927 1
+ 50540 50874
+ 50755 50884
+ 50755 1
+ 50876 50931
= 50930 50932
* 148 1039
+ 50934 8
+ 50934 1
+ 5 50936
= 50935 50937
all 50938
spec 34 50540 3859
spec 50939 480 50940
spec 50933 305 50941
+ 50540 50913
+ 473 50876
+ 50755 50944
= 50945 50931
refl 50943
law 50947
subst 50946 50913 50874 50914 50948
+ 50926 1
+ 50755 4246
= 50950 50951
+ 50934 5
+ 50953 1
= 50954 50935
all 50955
spec 23 50540 3859
spec 50956 305 50957
spec 50952 480 50958
subst 50928 50943 50929 50949 50959
subst 50928 50929 50872 50942 50960
+ 50871 34496
+ 50926 34451
= 50963 50950
refl 50962
law 50965
subst 50964 34496 480 50916 50966
+ 1 34451
= 50737 50968
= 50736 1
= 50736 4246
refl 50734
law 50972
subst 50971 34437 50540 50795 50973
subst 50970 50880 50871 50889 50974
refl 50735
law 50976
subst 50969 50734 50871 50975 50977
subst 50738 50962 50925 50967 50978
subst 50738 50925 50872 50961 50979
subst 50738 50872 50739 50924 50980
subst 50738 50739 50724 50870 50981
= 50732 50968
refl 50729
law 50984
subst 50983 50728 50734 3859 50985
subst 50733 50735 50724 50982 50986
+ 34533 473
+ 480 50988
= 1 50732
+ 50988 480
+ 34616 479
+ 50992 50876
= 50993 1
+ 480 473
+ 34533 50995
+ 34616 50884
+ 50876 34617
= 50997 50998
* 305 1039
+ 51000 8
+ 51000 1
+ 5 51002
= 51001 51003
all 51004
spec 34 34533 3859
spec 51005 480 51006
spec 50999 473 51007
+ 473 480
+ 34533 51009
+ 479 50876
+ 34616 51011
= 51012 34617
spec 31778 480 31779
refl 51010
law 51015
subst 51013 51009 50995 51014 51016
+ 50992 1
+ 34616 2147
= 51018 51019
+ 51000 5
+ 51021 1
= 51022 51001
all 51023
spec 23 34533 3859
spec 51024 473 51025
spec 51020 480 51026
subst 50994 51010 50996 51017 51027
subst 50994 50996 50989 51008 51028
+ 50988 34496
+ 50992 34451
= 51031 51018
refl 51030
law 51033
subst 51032 34496 480 50916 51034
= 50731 1
+ 473 34533
spec 31778 34533 31779
= 50731 2147
spec 50793 133 50794
refl 50728
law 51041
subst 51039 34365 34533 51040 51042
subst 51036 51037 50988 51038 51043
subst 50983 50728 50988 51044 50985
subst 50733 51030 50991 51035 51045
subst 50733 50991 50989 51029 51046
subst 50990 50729 50989 51047 50985
+ 480 34533
+ 473 51049
+ 50876 34616
+ 479 51051
= 51052 1
+ 480 51037
+ 479 34616
+ 50876 51055
= 51056 50884
refl 51054
law 51058
subst 51057 51037 50988 51038 51059
+ 479 50884
+ 50876 2147
= 51061 51062
spec 31674 480 31675
spec 51063 34533 51064
subst 51053 51054 50989 51060 51065
= 50715 2147
= 50714 1
* 479 50783
+ 17 148
* 536 51070
= 51071 1
+ 34496 34365
+ 34451 50730
= 51074 1
+ 480 34365
+ 50876 50730
= 51077 50884
refl 51076
law 51079
subst 51078 34365 34533 51040 51080
+ 1 50730
= 51074 51082
refl 51073
law 51084
subst 51083 34496 480 50916 51085
subst 51075 51076 51049 51081 51086
* 536 25
+ 34451 49023
= 51088 51089
spec 50812 5 50813
spec 51090 133 51091
subst 51072 51073 51049 51087 51092
= 50714 49023
spec 50413 5 50414
refl 50721
law 51096
subst 51094 156 50783 51095 51097
subst 51068 51069 51049 51093 51098
refl 50722
law 51100
subst 51067 50721 51049 51099 51101
subst 50727 51050 50989 51066 51102
subst 50727 50989 50729 51048 51103
subst 50727 50729 50724 50987 51104
mp 50725 50726 51105
intro 51106
mp 50719 50720 51107
intro 51108
mp 50713 3859 51109
intro 51110
gen 51111
mp 50366 3859 51112
intro 51113
dne 51114
mp 50703 3859 51115
intro 51116
gen 51117
mp 50369 3859 51118
intro 51119
dne 51120
mp 50695 3859 51121
intro 51122
gen 51123
mp 1477 3859 51124
intro 51125
dne 51126
mp 50688 3859 51127
intro 51128
gen 51129
mp 1480 3859 51130
intro 51131
dne 51132
intro 51133
intro 51134
gen 51135
gen 51136
gen 51137
gen 51138
mp 1503 50681 51139
intro 51140
+ 133 167
= 1506 51142
imp 51143 89
all 51144
imp 51145 89
= 1506 167
imp 51147 89
all 51148
imp 51149 89
= 1473 47841
imp 51151 89
all 51152
imp 51153 89
= 1473 148
imp 51155 89
all 51156
imp 51157 89
imp 51154 51158
imp 47284 51159
= 34487 5
imp 51161 89
all 51162
imp 51163 89
= 34487 18
imp 51165 89
all 51166
imp 51167 89
= 34487 17
imp 51169 89
all 51170
imp 51171 89
imp 51168 51172
imp 51164 51173
all 51174
spec 1457 133 3859
spec 51175 17 51176
spec 51160 169 51177
= 169 169
spec 51148 5 3859
refl 169
law 51181
mp 51179 51180 51182
intro 51183
mp 51150 51178 51184
= 726 1459
spec 51144 1 3859
= 1 51142
refl 1459
law 51189
subst 51188 1459 1460 3859 51190
+ 0 1504
= 1 51192
= 51192 1
+ 0 583
spec 3 583 3859
= 51192 2
refl 1460
law 51198
subst 51197 726 583 34477 51199
subst 51194 51195 583 51196 51200
subst 51193 1460 583 51201 51199
subst 47360 583 1460 51202 34477
subst 47360 1460 1459 51191 51203
mp 51186 51187 51204
intro 51205
mp 51146 51185 51206
mp 1531 3859 51207
intro 51208
gen 51209
mp 1463 3859 51210
intro 51211
dne 51212
mp 730 3859 51213
intro 51214
gen 51215
mp 1466 3859 51216
intro 51217
dne 51218
intro 51219
gen 51220
gen 51221
mp 1470 51141 51222
intro 51223
= 726 17801
imp 51225 89
all 51226
imp 51227 89
= 1506 18
imp 51229 89
all 51230
imp 51231 89
imp 51232 48202
imp 48613 51233
= 1473 18
imp 51235 89
all 51236
imp 51237 89
imp 51238 47284
imp 48208 51239
all 51240
spec 1452 17 3859
spec 51241 1 51242
spec 51234 5 51243
mp 1448 51244 3859
subst 48202 8 13 31728 3859
mp 51228 51245 51246
intro 51247
intro 51248
gen 51249
gen 51250
gen 51251
mp 1458 51224 51252
intro 51253
= 1506 274
imp 51255 89
all 51256
= 30119 148
imp 51258 89
all 51259
imp 51260 89
spec 102 148 3859
subst 51164 0 17 49944 51262
intro 51263
= 134 0
imp 51265 89
all 51266
imp 51267 89
spec 1354 17 3859
+ 0 148
= 18005 51270
imp 51271 89
all 51272
imp 51273 89
+ 47841 1
+ 0 5
= 51275 51276
imp 51277 89
all 51278
imp 51279 89
= 149 0
imp 51281 89
all 51282
imp 51283 89
imp 51280 51284
+ 887 1
= 51286 18
imp 51287 89
all 51288
imp 51289 89
imp 51290 47731
all 51291
spec 187 17 3859
spec 51292 0 51293
spec 51285 133 51294
= 30119 51270
imp 51296 89
all 51297
imp 51298 89
= 18005 252
imp 51300 89
all 51301
imp 51302 89
+ 148 305
+ 51304 1
= 51305 3435
imp 51306 89
all 51307
imp 51308 89
= 51305 5
imp 51310 89
all 51311
imp 51312 89
imp 30628 51313
imp 51309 51314
+ 0 133
+ 305 473
+ 51317 1
= 51318 17
imp 51319 89
all 51320
imp 51321 89
= 51318 5
imp 51323 89
all 51324
imp 51325 89
imp 129 51326
imp 51322 51327
all 51328
spec 146 17803 3859
spec 51329 274 51330
spec 51315 51316 51331
= 17803 274
= 17918 1
imp 51334 51313
spec 131 17803 3859
spec 51335 274 51336
= 1 252
spec 50413 17 50414
refl 274
law 51340
subst 51338 274 17803 51339 51341
mp 51333 51337 51342
mp 51303 51332 51343
= 149 51270
imp 51345 89
all 51346
imp 51347 89
= 30124 305
imp 51349 89
all 51350
imp 51351 89
imp 29503 30628
imp 51352 51353
spec 30780 133 30781
spec 51354 51316 51355
mp 51261 51356 3859
= 133 51316
imp 11136 29503
spec 131 133 3859
spec 51359 51316 51360
= 1 51270
spec 3 133 3859
refl 51316
law 51364
subst 51362 51316 133 51363 51365
mp 51358 51361 51366
mp 51348 51357 51367
mp 51299 51344 51368
mp 51274 51295 51369
mp 51268 51269 51370
mp 1380 51264 51371
intro 51372
= 34406 148
imp 51374 89
all 51375
imp 51376 89
= 30119 1471
imp 51378 89
all 51379
imp 51380 89
= 30124 34346
imp 51382 89
all 51383
imp 51384 89
imp 34415 30628
imp 51385 51386
spec 30780 1506 30781
spec 51387 133 51388
= 274 1506
= 252 1
imp 51391 30628
spec 131 274 3859
spec 51392 1506 51393
= 1 1471
refl 1506
law 51396
subst 51395 1506 274 3859 51397
mp 51390 51394 51398
mp 51381 51389 51399
= 49206 148
imp 51401 89
all 51402
imp 51403 89
= 34406 18077
imp 51405 89
all 51406
imp 51407 89
= 34411 37121
imp 51409 89
all 51410
imp 51411 89
+ 37121 1
= 51413 5
imp 51414 89
all 51415
imp 51416 89
imp 51417 34415
imp 51412 51418
+ 34365 1
= 51420 17
imp 51421 89
all 51422
imp 51423 89
= 51420 5
imp 51425 89
all 51426
imp 51427 89
imp 129 51428
imp 51424 51429
all 51430
spec 146 1506 3859
spec 51431 1504 51432
spec 51419 133 51433
= 34411 34439
imp 51435 89
all 51436
imp 51437 89
imp 129 51438
imp 34564 51439
= 2147 479
imp 51441 89
all 51442
imp 51443 89
= 34438 34496
imp 51445 89
all 51446
imp 51447 89
imp 129 51448
imp 51444 51449
all 51450
spec 34460 148 34461
spec 51451 1 51452
spec 51440 5 51453
mp 46375 51454 46408
imp 760 752
spec 227 5 3859
spec 51456 1 51457
mp 221 51458 3859
mp 225 51455 51459
mp 51408 51434 51460
= 1504 133
= 18077 1
imp 51463 51417
spec 131 1504 3859
spec 51464 133 51465
mp 51462 51466 3859
mp 51404 51461 51467
mp 51377 51400 51468
mp 51261 51373 51469
mp 48617 3859 51470
intro 51471
= 34487 148
imp 51473 89
all 51474
imp 51475 89
spec 51474 1 3859
= 48983 252
+ 1 34439
= 51479 23038
= 34439 148
imp 51480 51481
+ 1 34437
= 51483 13
= 34437 5
imp 51484 51485
all 51486
spec 46 1473 3859
spec 51487 133 51488
spec 51482 148 51489
= 50062 1
+ 18077 1473
+ 37121 34439
= 51493 1
* 305 25
* 473 156
= 51496 1
= 51496 34487
refl 51495
law 51499
subst 51498 25 5 3859 51500
subst 51497 1471 252 3859 51501
= 1 51496
* 473 134
+ 37121 34487
= 51504 51505
* 479 8
+ 34496 48881
= 51507 51508
all 51509
spec 74 305 3859
spec 51510 17 51511
spec 51506 1 51512
subst 51503 51495 51492 51513 51500
subst 51494 51495 252 51502 51514
= 50062 51479
= 1 37121
refl 18077
law 51518
subst 51517 18077 148 3859 51519
refl 48983
law 51521
subst 51516 148 18077 51520 51522
subst 51491 51492 252 51515 51523
mp 51478 51490 51524
mp 48614 51477 51525
intro 51526
mp 51476 3859 51527
intro 51528
gen 51529
mp 128 3859 51530
intro 51531
dne 51532
mp 48617 3859 51533
intro 51534
mp 221 51472 51535
intro 51536
dne 51537
mp 48617 3859 51538
intro 51539
gen 51540
mp 51257 3859 51541
intro 51542
dne 51543
mp 48613 3859 51544
intro 51545
gen 51546
mp 729 3859 51547
intro 51548
dne 51549
intro 51550
intro 51551
gen 51552
gen 51553
gen 51554
mp 1453 51254 51555
intro 51556
mp 1424 3859 3859
intro 51558
intro 51559
mp 1426 3859 51560
intro 51561
dne 51562
mp 756 3859 3859
intro 51564
intro 51565
mp 1423 51563 51566
intro 51567
dne 51568
mp 756 3859 51569
mp 1426 3859 50113
intro 51571
dne 51572
mp 843 3859 51573
imp 909 843
imp 799 51575
all 51576
imp 51577 89
imp 47941 51578
imp 51579 89
imp 51580 89
imp 48055 51581
mp 51580 3859 3859
intro 51583
intro 51584
mp 51582 3859 51585
intro 51586
dne 51587
mp 51577 3859 3859
intro 51589
intro 51590
mp 51579 51588 51591
intro 51592
dne 51593
spec 51576 1 51594
mp 909 51595 3859
mp 843 51596 3859
intro 51597
intro 51598
gen 51599
mp 1430 51574 51600
intro 51601
mp 1433 51570 51602
intro 51603
intro 51604
gen 51605
gen 51606
gen 51607
mp 1440 51557 51608
intro 51609
imp 1394 89
all 51611
imp 51612 89
imp 49202 89
all 51614
imp 51615 89
spec 51614 1 3859
imp 1573 49202
imp 1614 49229
all 51619
imp 49322 49255
all 51621
all 51622
spec 1398 133 3859
spec 51623 17 51624
spec 51620 5 51625
spec 51618 1 51626
mp 1370 51627 3859
mp 1394 51617 51628
intro 51629
mp 51616 3859 51630
intro 51631
gen 51632
mp 1372 3859 51633
intro 51634
dne 51635
mp 51613 3859 51636
intro 51637
gen 51638
mp 1375 49850 51639
intro 51640
dne 51641
mp 1416 3859 51642
intro 51643
= 5 5
imp 212 51645
+ 59 17
= 51647 17
imp 51648 89
all 51649
imp 51650 89
imp 51651 89
imp 207 51652
imp 51653 89
imp 425 51654
imp 51655 89
imp 51646 51656
imp 51657 89
spec 1414 5 3859
intro 30753
mp 51646 3859 51660
mp 51655 51661 49913
intro 51662
mp 51658 51659 51663
intro 51664
mp 1416 3859 51665
intro 51666
mp 213 51644 51667
intro 51668
dne 51669
gen 51670
gen 51671
mp 1418 51610 51672
intro 51673
mp 1382 3859 49948
mp 850 3859 49941
spec 1385 5 3859
mp 1369 3859 49337
intro 51678
dne 51679
mp 1367 51677 51680
intro 51681
mp 1387 51676 51682
intro 51683
intro 51684
mp 1391 51675 51685
intro 51686
intro 51687
gen 51688
gen 51689
gen 51690
gen 51691
mp 1399 51674 51692
intro 51693
spec 426 1 3859
mp 425 51695 3859
imp 49114 89
all 51697
imp 51698 89
imp 49127 89
all 51700
imp 51701 89
subst 1320 5 214 3859 30753
= 7 189
imp 51704 89
all 51705
imp 51706 89
+ 3582 5
= 51708 148
imp 51709 89
all 51710
imp 51711 89
imp 51712 89
imp 51707 51713
imp 51714 89
imp 51715 89
all 51716
spec 443 1 3859
spec 442 17 51718
+ 16206 1
= 51720 305
imp 51721 89
imp 29521 51722
imp 51723 89
imp 51724 89
all 51725
imp 51726 89
imp 51727 89
all 51728
imp 51729 89
= 7 306
imp 51731 89
all 51732
imp 51733 89
+ 311 1
= 51735 473
imp 51736 89
imp 51734 51737
imp 51738 89
imp 51739 89
all 51740
imp 51741 89
imp 51742 89
all 51743
imp 51744 89
spec 51743 1 3859
imp 330 51710
imp 51747 89
spec 51725 5 3859
mp 330 3859 3859
mp 51709 51750 3859
intro 51751
mp 51748 51749 51752
intro 51753
mp 51727 51746 51754
intro 51755
mp 51745 3859 51756
intro 51757
gen 51758
mp 51711 3859 51759
intro 51760
dne 51761
intro 51762
mp 51712 3859 3859
intro 51764
intro 51765
mp 51714 3859 51766
intro 51767
dne 51768
mp 51712 51763 51769
intro 51770
mp 51707 3859 3859
intro 51772
intro 51773
mp 51714 3859 51774
intro 51775
dne 51776
mp 51707 51771 51777
intro 51778
mp 51715 51779 3859
mp 51730 3859 51780
intro 51781
gen 51782
mp 51717 51719 51783
intro 51784
dne 51785
subst 51702 214 5 51703 51786
mp 51699 3859 51787
intro 51788
gen 51789
mp 217 51696 51790
intro 51791
dne 51792
intro 51793
gen 51794
gen 51795
mp 1379 51694 51796
intro 51797
mp 102 3859 48377
spec 92 1 3859
mp 92 3859 51800
intro 3859
intro 51802
gen 51803
mp 1358 51801 51804
intro 51805
mp 1361 51799 51806
intro 51807
gen 51808
mp 1365 51798 51809
intro 51810
spec 235 1 3859
spec 234 0 51812
mp 1353 51813 3859
mp 112 51814 41241
intro 51815
gen 51816
mp 1355 51811 51817
intro 51818
= 5 51
imp 51820 89
mp 1334 3859 3859
intro 51822
intro 51823
mp 1336 3859 51824
intro 51825
dne 51826
spec 1333 5 51827
mp 1341 51828 3859
= 51 5
imp 35040 89
imp 1330 51831
spec 210 51 3859
spec 51832 5 51833
mp 1318 3859 3859
intro 51835
intro 51836
mp 1325 3859 51837
intro 51838
dne 51839
mp 1318 51834 51840
subst 1320 5 51 3859 30753
mp 51830 51841 51842
intro 51843
mp 51821 51829 51844
intro 51845
mp 1342 3859 51846
mp 1343 51847 48098
intro 51848
intro 51849
intro 51850
gen 51851
gen 51852
mp 1350 51819 51853
intro 51854
s 34336
+ 51856 1
= 51857 1281
imp 51858 89
all 51859
imp 51860 89
+ 1286 34336
= 17 51862
imp 51863 89
all 51864
imp 51865 89
imp 51866 89
imp 51861 51867
imp 51868 89
imp 51869 89
imp 1278 51870
imp 51871 89
imp 51872 89
imp 472 51873
imp 51874 89
imp 51875 89
all 51876
imp 51877 89
imp 51878 89
all 51879
imp 51880 89
imp 2338 1192
all 51882
all 51883
* 41769 5
s 51885
= 304 51886
imp 51887 89
all 51888
imp 51889 89
* 1 51886
+ 51891 148
= 17 51892
imp 51893 89
all 51894
imp 51895 89
imp 51896 89
imp 51890 51897
imp 51898 89
imp 51899 89
imp 51884 51900
imp 51901 89
imp 51902 89
imp 472 51903
imp 51904 89
imp 51905 89
all 51906
imp 51907 89
imp 51908 89
all 51909
imp 51910 89
= 503 51886
imp 51912 89
all 51913
imp 51914 89
+ 51891 133
= 17 51916
imp 51917 89
all 51918
imp 51919 89
imp 51920 89
imp 51915 51921
imp 51922 89
imp 51923 89
imp 51884 51924
imp 51925 89
imp 51926 89
imp 472 51927
imp 51928 89
imp 51929 89
all 51930
imp 51931 89
imp 51932 89
all 51933
imp 51934 89
imp 51935 125
imp 51911 51936
imp 2643 46110
all 51938
all 51939
* 41873 5
s 51941
= 304 51942
imp 51943 89
all 51944
imp 51945 89
* 1 51942
+ 51947 148
= 17 51948
imp 51949 89
all 51950
imp 51951 89
imp 51952 89
imp 51946 51953
imp 51954 89
imp 51955 89
imp 51940 51956
imp 51957 89
imp 51958 89
imp 472 51959
imp 51960 89
imp 51961 89
all 51962
imp 51963 89
imp 51964 89
all 51965
imp 51966 89
= 503 51942
imp 51968 89
all 51969
imp 51970 89
+ 51947 133
= 17 51972
imp 51973 89
all 51974
imp 51975 89
imp 51976 89
imp 51971 51977
imp 51978 89
imp 51979 89
imp 51940 51980
imp 51981 89
imp 51982 89
imp 472 51983
imp 51984 89
imp 51985 89
all 51986
imp 51987 89
imp 51988 89
all 51989
imp 51990 89
imp 51991 125
imp 51967 51992
all 51993
imp 46258 708
imp 51995 89
imp 51996 89
imp 472 51997
imp 51998 89
imp 51999 89
all 52000
imp 52001 89
imp 52002 89
all 52003
imp 52004 89
imp 46269 125
imp 52005 52006
all 52007
all 52008
spec 724 133 3859
spec 52009 189 52010
spec 51994 1 52011
spec 51937 1307 52012
mp 1306 52013 3859
s 34533
+ 52015 1
= 52016 51886
imp 52017 89
all 52018
imp 52019 89
+ 51891 34533
= 17 52021
imp 52022 89
all 52023
imp 52024 89
imp 52025 89
imp 52020 52026
imp 52027 89
imp 52028 89
imp 51884 52029
imp 52030 89
imp 52031 89
imp 472 52032
imp 52033 89
imp 52034 89
all 52035
imp 52036 89
imp 52037 89
all 52038
imp 52039 89
imp 46092 52040
s 50755
+ 52042 1
= 52043 506
imp 52044 89
all 52045
imp 52046 89
+ 511 50755
= 17 52048
imp 52049 89
all 52050
imp 52051 89
imp 52052 89
imp 52047 52053
imp 52054 89
imp 52055 89
imp 46229 52056
imp 52057 89
imp 52058 89
imp 472 52059
imp 52060 89
imp 52061 89
all 52062
imp 52063 89
imp 52064 89
all 52065
imp 52066 89
imp 46124 52067
all 52068
spec 1103 133 3859
spec 52069 17 52070
spec 52041 5 52071
mp 719 52072 3859
mp 51881 52014 52073
intro 52074
intro 52075
gen 52076
gen 52077
gen 52078
gen 52079
mp 1314 51855 52080
intro 52081
+ 29406 1
= 52083 169
imp 52084 89
all 52085
imp 52086 89
= 1259 29406
imp 52088 89
all 52089
imp 52090 89
= 1217 3044
imp 52092 89
all 52093
imp 52094 89
+ 3044 1
= 52096 5
imp 52097 89
all 52098
imp 52099 89
= 1217 5
imp 52101 89
all 52102
imp 52103 89
imp 52100 52104
imp 52095 52105
* 473 148
s 52107
+ 52108 1
= 52109 17
imp 52110 89
all 52111
imp 52112 89
= 52109 5
imp 52114 89
all 52115
imp 52116 89
imp 129 52117
imp 52113 52118
all 52119
s 169
spec 146 52121 3859
spec 52120 16206 52122
spec 52106 70 52123
+ 167 51
+ 52125 1
= 52126 29406
imp 52127 89
all 52128
imp 52129 89
= 1259 52125
imp 52131 89
all 52132
imp 52133 89
+ 1215 51
= 1217 52135
imp 52136 89
all 52137
imp 52138 89
+ 52135 1
= 52140 5
imp 52141 89
all 52142
imp 52143 89
imp 52144 52104
imp 52139 52145
+ 169 51
spec 52120 52147 52122
spec 52146 16206 52148
= 52121 52147
= 1258 1
imp 52151 52104
spec 131 52121 3859
spec 52152 52147 52153
+ 51 1307
= 1 52125
= 52125 1
+ 1307 51
+ 1736 1
+ 1 1736
= 52159 52160
spec 15 1307 3859
spec 52161 51 52162
= 52125 17876
refl 52147
law 52165
subst 52164 169 1307 48441 52166
subst 52157 52158 52155 52163 52167
subst 52156 52147 52155 52168 52166
s 1307
+ 1736 51
= 1 52171
= 52171 1
+ 1307 0
s 52174
+ 1736 0
s 52176
= 52177 214
add0 1307
law 52179
refl 52175
law 52181
subst 52178 52174 1307 52180 52182
addS 1307 0
law 52184
subst 52173 52175 52170 52183 52185
refl 52158
law 52187
subst 52172 52158 52170 52186 52188
= 1258 214
refl 52121
law 52191
subst 52190 169 1307 48441 52192
subst 52151 52170 52158 52189 52193
subst 52151 52158 52155 52163 52194
subst 52151 52155 52147 52169 52195
mp 52150 52154 52196
mp 52134 52149 52197
+ 167 17
+ 52199 1
= 52200 29406
imp 52201 89
all 52202
imp 52203 89
= 52126 52199
imp 52205 89
all 52206
imp 52207 89
+ 1215 133
= 52140 52209
imp 52210 89
all 52211
imp 52212 89
+ 52209 1
= 52214 5
imp 52215 89
all 52216
imp 52217 89
imp 52218 52144
imp 52213 52219
+ 52107 51
+ 52221 1
= 52222 17
imp 52223 89
all 52224
imp 52225 89
= 52222 5
imp 52227 89
all 52228
imp 52229 89
imp 129 52230
imp 52226 52231
all 52232
+ 169 5
spec 146 52147 3859
spec 52233 52234 52235
spec 52220 16206 52236
= 168 167
imp 52238 89
all 52239
imp 52240 89
+ 1215 1
= 52242 1215
imp 52243 89
all 52244
imp 52245 89
= 52140 18028
imp 52247 89
all 52248
imp 52249 89
imp 425 52250
imp 52246 52251
+ 52107 1
= 52253 52107
imp 52254 89
all 52255
imp 52256 89
+ 52107 17
+ 52258 1
+ 52107 5
= 52259 52260
imp 52261 89
all 52262
imp 52263 89
imp 129 52264
imp 52257 52265
all 52266
* 479 305
+ 52268 1
= 52269 133
imp 52270 89
all 52271
imp 52272 89
+ 52268 17
+ 52274 1
= 52275 156
imp 52276 89
all 52277
imp 52278 89
imp 129 52279
imp 52273 52280
all 52281
all 52282
spec 165 169 3859
spec 52283 169 52284
spec 52267 51 52285
spec 52252 5 52286
spec 107 169 3859
mp 52241 52287 52288
mp 649 52289 3859
mp 52208 52237 52290
= 52234 16206
= 52199 1
imp 52293 52218
spec 131 52234 3859
spec 52294 16206 52295
+ 5 1307
= 1 29406
= 29406 1
* 45971 5
+ 51 148
* 52301 17
= 52302 1
+ 458 169
+ 17856 167
= 52305 1
+ 5 169
+ 17 167
= 52308 25
refl 52307
law 52310
subst 52309 169 1307 48441 52311
+ 1 167
= 52305 52313
refl 52304
law 52315
subst 52314 458 5 17963 52316
subst 52306 52307 52297 52312 52317
* 52301 1
+ 55 1506
= 52319 52320
spec 17868 133 17869
spec 52321 5 52322
subst 52303 52304 52297 52318 52323
= 29406 17812
= 303 1
+ 133 51
spec 50413 51 50414
+ 148 51
= 1 52329
= 52329 1
s 49156
+ 148 0
s 52333
= 52334 214
refl 52332
law 52336
subst 52335 49156 133 49158 52337
addS 133 0
law 52339
subst 52331 52332 326 52338 52340
refl 52327
law 52342
subst 52330 52327 326 52341 52343
subst 52326 52327 45971 52328 52344
refl 16206
law 52346
subst 52325 326 45971 52345 52347
subst 52299 52300 52297 52324 52348
subst 52298 16206 52297 52349 52347
+ 1307 5
spec 52161 5 52162
= 52199 42
refl 52234
law 52354
subst 52353 169 1307 48441 52355
subst 52293 52351 52297 52352 52356
subst 52293 52297 16206 52350 52357
mp 52292 52296 52358
mp 52204 52291 52359
mp 52130 52198 52360
mp 52091 52124 52361
= 52096 1504
imp 52363 89
all 52364
imp 52365 89
imp 142 52366
imp 47840 52367
+ 29446 1
= 52369 1471
imp 52370 89
all 52371
imp 52372 89
imp 129 52373
imp 47851 52374
all 52375
+ 46686 1
= 52377 169
imp 52378 89
all 52379
imp 52380 89
imp 129 52381
imp 47864 52382
all 52383
all 52384
spec 178 326 3859
spec 52385 17 52386
spec 52376 5 52387
spec 52368 1 52388
mp 1257 52389 3859
mp 129 52390 3859
mp 52087 52362 52391
intro 52392
intro 52393
intro 52394
gen 52395
gen 52396
gen 52397
gen 52398
mp 1270 52082 52399
intro 52400
+ 536 474
= 190 52402
imp 52403 89
all 52404
imp 52405 89
imp 52406 1192
all 52407
all 52408
+ 473 303
s 52410
* 52411 5
s 52412
= 1217 52413
imp 52414 89
all 52415
imp 52416 89
* 1 52413
+ 52418 1215
= 17 52419
imp 52420 89
all 52421
imp 52422 89
imp 52423 89
imp 52417 52424
imp 52425 89
imp 52426 89
imp 52409 52427
imp 52428 89
imp 52429 89
imp 472 52430
imp 52431 89
imp 52432 89
all 52433
imp 52434 89
imp 52435 89
all 52436
imp 52437 89
imp 46204 52438
all 52439
imp 1248 52440
all 52441
imp 598 552
all 52443
all 52444
imp 52445 630
imp 52446 89
imp 52447 89
imp 472 52448
imp 52449 89
imp 52450 89
all 52451
imp 52452 89
imp 52453 89
all 52454
imp 52455 89
+ 479 0
= 190 52457
imp 52458 89
all 52459
imp 52460 89
imp 52461 552
all 52462
all 52463
+ 305 0
s 52465
* 52466 5
s 52467
= 18021 52468
imp 52469 89
all 52470
imp 52471 89
* 1 52468
+ 52473 1600
= 17 52474
imp 52475 89
all 52476
imp 52477 89
imp 52478 89
imp 52472 52479
imp 52480 89
imp 52481 89
imp 52464 52482
imp 52483 89
imp 52484 89
imp 472 52485
imp 52486 89
imp 52487 89
all 52488
imp 52489 89
imp 52490 89
all 52491
imp 52492 89
imp 52456 52493
all 52494
ind 1248
+ 536 0
= 190 52497
imp 52498 89
all 52499
imp 52500 89
imp 52501 1192
all 52502
all 52503
+ 473 0
s 52505
* 52506 5
s 52507
= 503 52508
imp 52509 89
all 52510
imp 52511 89
* 1 52508
+ 52513 133
= 17 52514
imp 52515 89
all 52516
imp 52517 89
imp 52518 89
imp 52512 52519
imp 52520 89
imp 52521 89
imp 52504 52522
imp 52523 89
imp 52524 89
imp 472 52525
imp 52526 89
imp 52527 89
all 52528
imp 52529 89
imp 52530 89
all 52531
imp 52532 89
= 1 69
imp 598 1192
all 52535
all 52536
imp 52537 630
imp 52538 89
imp 52539 89
imp 472 52540
imp 52541 89
imp 52542 89
all 52543
imp 52544 89
imp 52545 89
all 52546
imp 52547 89
imp 52548 642
spec 644 133 3859
spec 52549 1 52550
mp 52456 52551 3859
subst 1331 1 51 52552 35036
spec 53 5 3859
subst 48707 51 1 52553 52554
refl 59
law 52556
subst 52534 59 5 52555 52557
+ 17 0
= 1 49156
add0 17
law 52561
refl 52559
law 52563
subst 52560 52559 17 52562 52564
subst 46295 17 52559 52565 3859
subst 52533 5 59 52558 52566
intro 52567
gen 52568
mp 52495 52496 52569
imp 1275 46110
all 52571
all 52572
imp 52573 1295
imp 52574 89
imp 52575 89
imp 472 52576
imp 52577 89
imp 52578 89
all 52579
imp 52580 89
imp 52581 89
all 52582
imp 52583 89
imp 1826 46255
all 52585
all 52586
imp 52587 46081
imp 52588 89
imp 52589 89
imp 472 52590
imp 52591 89
imp 52592 89
all 52593
imp 52594 89
imp 52595 89
all 52596
imp 52597 89
imp 52598 46271
imp 52599 89
imp 52600 89
all 52601
imp 52602 89
imp 52584 52603
imp 478 46255
all 52605
all 52606
imp 52607 520
imp 52608 89
imp 52609 89
imp 472 52610
imp 52611 89
imp 52612 89
all 52613
imp 52614 89
imp 52615 89
all 52616
imp 52617 89
= 5 50424
imp 52619 89
imp 47175 52620
imp 52621 89
imp 52622 89
all 52623
imp 52624 89
imp 52618 52625
all 52626
spec 593 148 3859
spec 52627 5 52628
spec 52604 1 52629
mp 46204 52630 3859
+ 1039 1271
= 190 52632
imp 52633 89
all 52634
imp 52635 89
imp 52636 46110
all 52637
all 52638
+ 479 306
s 52640
* 52641 5
s 52642
= 52109 52643
imp 52644 89
all 52645
imp 52646 89
* 1 52643
+ 52648 52107
= 17 52649
imp 52650 89
all 52651
imp 52652 89
imp 52653 89
imp 52647 52654
imp 52655 89
imp 52656 89
imp 52639 52657
imp 52658 89
imp 52659 89
imp 472 52660
imp 52661 89
imp 52662 89
all 52663
imp 52664 89
imp 52665 89
all 52666
imp 52667 89
+ 1995 2334
= 190 52669
imp 52670 89
all 52671
imp 52672 89
imp 52673 46255
all 52674
all 52675
s 52402
* 52677 5
s 52678
= 503 52679
imp 52680 89
all 52681
imp 52682 89
* 1 52679
+ 52684 133
= 17 52685
imp 52686 89
all 52687
imp 52688 89
imp 52689 89
imp 52683 52690
imp 52691 89
imp 52692 89
imp 52676 52693
imp 52694 89
imp 52695 89
imp 472 52696
imp 52697 89
imp 52698 89
all 52699
imp 52700 89
imp 52701 89
all 52702
imp 52703 89
* 726 305
* 1504 473
= 52706 1
* 133 35003
* 148 599
= 52709 1506
subst 1320 5 35003 3859 30753
refl 52708
law 52712
subst 52710 35003 5 52711 52713
* 1 1074
= 1 52709
= 52709 1
* 583 305
spec 48533 305 48534
= 52706 34488
refl 52705
law 52721
subst 52720 726 583 34477 52722
= 1 52706
spec 48544 305 48545
subst 52724 52705 52708 52725 52722
subst 52717 52705 52718 52723 52726
subst 52717 52718 52715 52719 52727
subst 52716 52708 52715 52728 52713
subst 52707 52718 52715 52719 52723
subst 52707 52715 52708 52729 52730
subst 52707 52708 169 52714 52731
imp 923 46255
all 52733
all 52734
* 37635 1039
s 52736
+ 52737 1
= 52738 16207
imp 52739 89
all 52740
imp 52741 89
+ 16212 52736
= 17 52743
imp 52744 89
all 52745
imp 52746 89
imp 52747 89
imp 52742 52748
imp 52749 89
imp 52750 89
imp 52735 52751
imp 52752 89
imp 52753 89
imp 472 52754
imp 52755 89
imp 52756 89
all 52757
imp 52758 89
imp 52759 89
all 52760
imp 52761 89
+ 148 189
= 47787 1
+ 51 51070
+ 305 326
= 1 52766
= 52766 1
+ 148 45926
+ 305 45971
= 52770 1
+ 51 154
+ 51 11586
= 52773 421
spec 50531 17 50532
refl 52772
law 52776
subst 52774 154 51070 52775 52777
+ 305 421
+ 51 4215
= 52779 52780
spec 50775 51 50776
spec 52781 17 52782
subst 52771 52772 52765 52778 52783
= 52766 4215
= 326 1
+ 17 51
spec 17830 51 17831
= 1 52327
= 52327 1
s 52559
= 52332 214
refl 52791
law 52793
subst 52792 52559 17 52562 52794
addS 17 0
law 52796
subst 52790 52791 189 52795 52797
refl 52787
law 52799
subst 52789 52787 189 52798 52800
subst 52786 52787 45926 52788 52801
refl 52763
law 52803
subst 52785 189 45926 52802 52804
subst 52768 52769 52765 52784 52805
subst 52767 52763 52765 52806 52804
+ 51070 51
+ 133 305
+ 52809 51
= 52810 1
+ 17 52301
+ 133 421
+ 51 134
= 52813 52814
+ 148 8
+ 5 149
= 52816 52817
all 52818
spec 34 17 3859
spec 52819 51 52820
spec 52815 148 52821
+ 17 52329
+ 305 51
+ 133 52824
= 52825 134
spec 50531 51 50532
refl 52823
law 52828
subst 52826 52329 52301 52827 52829
+ 52809 1
+ 133 4215
= 52831 52832
= 51275 52816
all 52834
spec 23 17 3859
spec 52835 148 52836
spec 52833 51 52837
subst 52811 52823 52812 52830 52838
subst 52811 52812 52765 52822 52839
s 51070
= 1 52810
+ 51070 0
s 52843
+ 52809 0
s 52845
= 52846 214
add0 51070
law 52848
refl 52844
law 52850
subst 52847 52843 51070 52849 52851
addS 51070 0
law 52853
subst 52811 52844 52841 52852 52854
refl 52808
law 52856
subst 52842 52808 52841 52855 52857
= 47787 214
refl 1807
law 52860
subst 52859 154 51070 52775 52861
subst 52764 52841 52808 52858 52862
subst 52764 52808 52765 52840 52863
subst 52764 52765 52763 52807 52864
+ 1039 479
= 190 52866
imp 52867 89
all 52868
imp 52869 89
imp 52870 46110
all 52871
all 52872
+ 479 305
s 52874
* 52875 5
s 52876
= 47297 52877
imp 52878 89
all 52879
imp 52880 89
* 1 52877
+ 52882 37121
= 17 52883
imp 52884 89
all 52885
imp 52886 89
imp 52887 89
imp 52881 52888
imp 52889 89
imp 52890 89
imp 52873 52891
imp 52892 89
imp 52893 89
imp 472 52894
imp 52895 89
imp 52896 89
all 52897
imp 52898 89
imp 52899 89
all 52900
imp 52901 89
+ 1995 536
= 190 52903
imp 52904 89
all 52905
imp 52906 89
imp 52907 46255
all 52908
all 52909
s 1207
* 52911 5
s 52912
= 503 52913
imp 52914 89
all 52915
imp 52916 89
* 1 52913
+ 52918 133
= 17 52919
imp 52920 89
all 52921
imp 52922 89
imp 52923 89
imp 52917 52924
imp 52925 89
imp 52926 89
imp 52910 52927
imp 52928 89
imp 52929 89
imp 472 52930
imp 52931 89
imp 52932 89
all 52933
imp 52934 89
imp 52935 89
all 52936
imp 52937 89
s 52903
= 190 52939
imp 52940 89
all 52941
imp 52942 89
imp 52943 46255
all 52944
all 52945
s 50896
+ 52947 1
s 52911
* 52949 5
s 52950
= 52948 52951
imp 52952 89
all 52953
imp 52954 89
* 1 52951
+ 52956 50896
= 17 52957
imp 52958 89
all 52959
imp 52960 89
imp 52961 89
imp 52955 52962
imp 52963 89
imp 52964 89
imp 52946 52965
imp 52966 89
imp 52967 89
imp 472 52968
imp 52969 89
imp 52970 89
all 52971
imp 52972 89
imp 52973 89
all 52974
imp 52975 89
imp 52938 52976
imp 478 47147
all 52978
all 52979
* 133 1995
s 52981
+ 52982 1
= 52983 506
imp 52984 89
all 52985
imp 52986 89
+ 511 52981
= 17 52988
imp 52989 89
all 52990
imp 52991 89
imp 52992 89
imp 52987 52993
imp 52994 89
imp 52995 89
imp 52980 52996
imp 52997 89
imp 52998 89
imp 472 52999
imp 53000 89
imp 53001 89
all 53002
imp 53003 89
imp 53004 89
all 53005
imp 53006 89
imp 47275 53007
all 53008
spec 1103 305 3859
spec 53009 154 53010
spec 52977 726 53011
= 34367 52913
imp 53013 89
all 53014
imp 53015 89
+ 52918 34365
= 17 53017
imp 53018 89
all 53019
imp 53020 89
imp 53021 89
imp 53016 53022
imp 53023 89
imp 53024 89
imp 52910 53025
imp 53026 89
imp 53027 89
imp 472 53028
imp 53029 89
imp 53030 89
all 53031
imp 53032 89
imp 53033 89
all 53034
imp 53035 89
imp 52598 53036
spec 53037 1 3859
mp 46218 53038 3859
mp 52902 53012 53039
subst 52762 1807 52763 52865 53040
subst 52704 52705 169 52732 53041
intro 53042
mp 46219 3859 3859
intro 53044
intro 53045
mp 46221 3859 53046
intro 53047
dne 53048
mp 46219 53043 53049
intro 53050
mp 46218 3859 3859
intro 53052
intro 53053
mp 46221 3859 53054
intro 53055
dne 53056
mp 46218 53051 53057
intro 53058
mp 46222 53059 3859
mp 52668 3859 53060
intro 53061
gen 53062
mp 46224 52631 53063
intro 53064
dne 53065
intro 53066
gen 53067
intro 53068
gen 53069
mp 52442 52570 53070
intro 53071
gen 53072
gen 53073
gen 53074
mp 1253 52401 53075
intro 53076
imp 531 89
all 53078
imp 53079 89
imp 1174 53080
all 53081
imp 641 89
all 53083
imp 53084 89
ind 1174
spec 53083 51 3859
spec 1135 1 3859
mp 1135 53087 53088
intro 53089
mp 53085 53086 53090
imp 1306 89
all 53092
imp 53093 89
spec 53092 17812 3859
s 48104
+ 53096 1
= 53097 1281
imp 53098 89
all 53099
imp 53100 89
+ 1286 48104
= 17 53102
imp 53103 89
all 53104
imp 53105 89
imp 53106 89
imp 53101 53107
imp 53108 89
imp 53109 89
imp 1278 53110
imp 53111 89
imp 53112 89
imp 472 53113
imp 53114 89
imp 53115 89
all 53116
imp 53117 89
imp 53118 89
all 53119
imp 53120 89
imp 582 53121
= 52016 506
imp 53123 89
all 53124
imp 53125 89
+ 511 34533
= 17 53127
imp 53128 89
all 53129
imp 53130 89
imp 53131 89
imp 53126 53132
imp 53133 89
imp 53134 89
imp 46193 53135
imp 53136 89
imp 53137 89
imp 472 53138
imp 53139 89
imp 53140 89
all 53141
imp 53142 89
imp 53143 89
all 53144
imp 53145 89
imp 1206 53146
all 53147
spec 1103 17 3859
spec 53148 5 53149
spec 53122 1 53150
mp 690 53151 3859
mp 1100 53095 53152
intro 53153
mp 53094 3859 53154
intro 53155
gen 53156
mp 1173 3859 53157
intro 53158
dne 53159
intro 53160
gen 53161
mp 53082 53091 53162
gen 53163
mp 1176 53077 53164
intro 53165
imp 1140 614
all 53167
all 53168
imp 53169 1159
imp 53170 89
imp 53171 89
imp 472 53172
imp 53173 89
imp 53174 89
all 53175
imp 53176 89
imp 53177 89
all 53178
imp 53179 89
s 47897
+ 53181 1
= 53182 1145
imp 53183 89
all 53184
imp 53185 89
+ 1150 47897
= 17 53187
imp 53188 89
all 53189
imp 53190 89
imp 53191 89
imp 53186 53192
imp 53193 89
imp 53194 89
imp 53169 53195
imp 53196 89
imp 53197 89
imp 472 53198
imp 53199 89
imp 53200 89
all 53201
imp 53202 89
imp 53203 89
all 53204
imp 53205 89
imp 641 53206
spec 1103 1 3859
spec 1102 0 53208
spec 53207 51 53209
mp 1135 53210 53088
subst 53180 55 1 41163 53211
gen 53212
mp 1171 53166 53213
intro 53214
= 51 465
imp 53216 89
all 53217
imp 53218 89
imp 53219 89
imp 463 53220
imp 53221 89
= 51 365
imp 53223 89
all 53224
imp 53225 89
imp 53226 89
imp 363 53227
imp 53228 89
s 37750
+ 53230 1
= 53231 485
imp 53232 89
all 53233
imp 53234 89
+ 490 37750
= 51 53236
imp 53237 89
all 53238
imp 53239 89
imp 53240 89
imp 53235 53241
imp 53242 89
imp 53229 53243
imp 598 53244
all 53245
all 53246
imp 53222 89
imp 53247 53248
imp 53249 89
imp 53250 89
imp 53222 53251
imp 53252 89
imp 53253 89
all 53254
imp 53255 89
spec 1133 51 3859
s 35038
= 457 53258
imp 53259 89
all 53260
imp 53261 89
* 1 53258
+ 53263 51
= 51 53264
imp 53265 89
all 53266
imp 53267 89
imp 53268 89
imp 53262 53269
imp 53270 89
* 189 51
s 53272
= 7 53273
imp 53274 89
all 53275
imp 53276 89
* 1 53273
+ 53278 5
= 51 53279
imp 53280 89
all 53281
imp 53282 89
imp 53283 89
imp 53277 53284
imp 53285 89
+ 52170 1
* 483 51
s 53288
= 53287 53289
imp 53290 89
all 53291
imp 53292 89
* 1 53289
+ 53294 1307
= 51 53295
imp 53296 89
all 53297
imp 53298 89
imp 53299 89
imp 53293 53300
imp 53301 89
imp 53286 53302
imp 598 53303
all 53304
all 53305
imp 53271 89
imp 53306 53307
imp 53308 89
imp 53309 89
imp 53271 53310
imp 53311 89
spec 53254 51 3859
+ 456 0
= 53314 53258
spec 53260 0 3859
= 53314 1
= 1 53258
= 53258 1
= 53258 214
refl 53258
law 53321
subst 53320 35038 51 35045 53322
subst 53319 456 32764 32798 53323
subst 53318 53258 32764 53324 53322
+ 32764 0
add0 32764
law 53327
= 53314 17882
refl 53314
law 53330
subst 53329 456 32764 32798 53331
subst 53317 53326 32764 53328 53332
subst 53317 32764 53258 53325 53333
mp 53315 53316 53334
intro 53335
mp 53262 3859 53336
* 0 53258
+ 53338 51
= 51 53339
spec 53266 0 3859
= 1 53339
= 53339 1
+ 0 51
spec 3 51 3859
= 53339 17876
= 53338 1
* 0 32764
spec 49 32764 3859
= 53338 48
refl 53338
law 53351
subst 53350 53258 32764 53324 53352
subst 53347 53348 0 53349 53353
refl 53339
law 53355
subst 53346 53338 0 53354 53356
subst 53343 53344 51 53345 53357
subst 53342 53339 51 53358 53356
mp 53340 53341 53359
intro 53360
mp 53268 53337 53361
intro 53362
mp 53271 3859 53363
= 190 17
imp 53365 89
all 53366
imp 53367 89
spec 202 5 3859
= 2 17
imp 53370 89
all 53371
imp 53372 89
= 503 0
imp 53374 89
all 53375
imp 53376 89
imp 112 4367
imp 53377 53378
spec 4380 0 4381
spec 53379 5 53380
mp 598 53381 3859
spec 112 5 3859
mp 53373 53382 53383
mp 53368 53369 53384
intro 53385
dne 53386
intro 53387
intro 53388
gen 53389
gen 53390
mp 53306 3859 53391
mp 53271 53392 53363
intro 53393
mp 53309 53364 53394
intro 53395
mp 53312 53313 53396
intro 53397
mp 53256 53257 53398
intro 53399
gen 53400
mp 1136 53215 53401
intro 53402
s 34349
+ 53404 1
= 53405 51886
imp 53406 89
all 53407
imp 53408 89
+ 51891 34349
= 17 53410
imp 53411 89
all 53412
imp 53413 89
imp 53414 89
imp 53409 53415
imp 53416 89
imp 53417 89
imp 51884 53418
imp 53419 89
imp 53420 89
imp 472 53421
imp 53422 89
imp 53423 89
all 53424
imp 53425 89
imp 53426 89
all 53427
imp 53428 89
imp 2227 372
imp 2338 53430
all 53431
all 53432
imp 53433 89
imp 53417 53434
imp 53435 89
imp 53436 89
all 53437
imp 53438 89
imp 53439 89
all 53440
imp 938 372
imp 2643 53442
all 53443
all 53444
imp 53445 89
imp 51979 53446
imp 53447 89
imp 53448 89
all 53449
imp 53450 89
imp 53451 89
all 53452
imp 53453 89
= 1039 1008
imp 53455 89
all 53456
imp 53457 89
imp 53458 89
imp 1006 53459
imp 53460 89
imp 53461 372
imp 661 53462
all 53463
all 53464
imp 53465 89
imp 678 53466
imp 53467 89
imp 53468 89
all 53469
imp 53470 89
imp 53471 89
all 53472
imp 53473 89
all 53474
all 53475
spec 1031 5 3859
spec 53476 1 53477
spec 1029 326 53478
spec 53454 1736 53479
s 34545
+ 53481 1
= 53482 51942
imp 53483 89
all 53484
imp 53485 89
+ 51947 34545
= 17 53487
imp 53488 89
all 53489
imp 53490 89
imp 53491 89
imp 53486 53492
imp 53493 89
imp 53494 89
imp 51940 53495
imp 53496 89
imp 53497 89
imp 472 53498
imp 53499 89
imp 53500 89
all 53501
imp 53502 89
imp 53503 89
all 53504
imp 53505 89
imp 2900 46255
all 53507
all 53508
* 479 1039
s 53510
+ 53511 1
* 9412 5
s 53513
= 53512 53514
imp 53515 89
all 53516
imp 53517 89
* 1 53514
+ 53519 53510
= 17 53520
imp 53521 89
all 53522
imp 53523 89
imp 53524 89
imp 53518 53525
imp 53526 89
imp 53527 89
imp 53509 53528
imp 53529 89
imp 53530 89
imp 472 53531
imp 53532 89
imp 53533 89
all 53534
imp 53535 89
imp 53536 89
all 53537
imp 53538 89
= 133 465
imp 53540 89
all 53541
imp 53542 89
imp 53543 89
imp 463 53544
imp 53545 89
= 305 365
imp 53547 89
all 53548
imp 53549 89
imp 53550 89
imp 363 53551
imp 53552 89
= 305 46102
imp 53554 89
all 53555
imp 53556 89
imp 53557 89
imp 46101 53558
imp 53559 89
imp 53553 53560
imp 2643 53561
all 53562
all 53563
= 133 53487
imp 53565 89
all 53566
imp 53567 89
imp 53568 89
imp 53486 53569
imp 53570 89
imp 53571 89
imp 53564 53572
imp 53573 89
imp 53574 89
imp 53546 53575
imp 53576 89
imp 53577 89
all 53578
imp 53579 89
spec 53537 5 3859
spec 53578 1 3859
= 457 2953
imp 53583 89
all 53584
imp 53585 89
+ 2958 51
= 148 53587
imp 53588 89
all 53589
imp 53590 89
imp 53591 89
imp 53586 53592
imp 53593 89
= 421 474
imp 53595 89
all 53596
imp 53597 89
= 421 1271
imp 53599 89
all 53600
imp 53601 89
s 34980
= 7 53603
imp 53604 89
all 53605
imp 53606 89
* 1 53603
+ 53608 5
= 305 53609
imp 53610 89
all 53611
imp 53612 89
imp 53613 89
imp 53607 53614
imp 53615 89
s 17856
= 7 53617
imp 53618 89
all 53619
imp 53620 89
* 1 53617
+ 53622 5
= 133 53623
imp 53624 89
all 53625
imp 53626 89
imp 53627 89
imp 53621 53628
imp 53629 89
imp 53616 53630
imp 53602 53631
spec 53432 0 3859
spec 53632 51 53633
spec 431 305 3859
mp 53598 53634 53635
mp 53594 53636 3859
mp 472 3859 53637
= 5 479
imp 53639 89
* 483 305
s 53641
= 1179 53642
imp 53643 89
all 53644
imp 53645 89
* 1 53642
+ 53647 1177
= 473 53648
imp 53649 89
all 53650
imp 53651 89
imp 53652 89
imp 53646 53653
imp 53654 89
+ 483 1
= 53656 2334
imp 53657 89
all 53658
imp 53659 89
+ 2015 1
= 53661 2039
imp 53662 89
all 53663
imp 53664 89
* 2015 148
s 53666
= 7 53667
imp 53668 89
all 53669
imp 53670 89
* 1 53667
+ 53672 5
= 305 53673
imp 53674 89
all 53675
imp 53676 89
imp 53677 89
imp 53671 53678
imp 53679 89
imp 2996 53680
imp 53665 53681
imp 1015 2227
imp 2900 53683
all 53684
spec 53685 6 3859
spec 53682 50792 53686
= 53661 6
imp 53688 89
all 53689
imp 53690 89
imp 4367 53691
spec 196 6 3859
spec 53692 479 53693
mp 1826 53694 3859
mp 53660 53687 53695
= 7 2968
imp 53697 89
all 53698
imp 53699 89
+ 2973 5
= 479 53701
imp 53702 89
all 53703
imp 53704 89
imp 53705 89
imp 53700 53706
imp 53707 89
= 46097 2983
imp 53709 89
all 53710
imp 53711 89
+ 2988 37624
= 479 53713
imp 53714 89
all 53715
imp 53716 89
imp 53717 89
imp 53712 53718
imp 53719 89
imp 53708 53720
imp 49465 53721
* 483 479
s 53723
= 46242 53724
imp 53725 89
all 53726
imp 53727 89
* 1 53724
+ 53729 37192
= 536 53730
imp 53731 89
all 53732
imp 53733 89
imp 53734 89
imp 53728 53735
imp 53736 89
imp 1015 53737
imp 3232 53738
all 53739
spec 53740 5 3859
spec 53722 1 53741
mp 1826 53742 3859
all 53685
= 190 3419
imp 53745 89
all 53746
imp 53747 89
imp 53748 1049
all 53749
all 53750
= 503 2039
imp 53752 89
all 53753
imp 53754 89
imp 413 53708
imp 53755 53756
imp 53751 53757
imp 41471 1015
imp 1898 53759
all 53760
all 53761
imp 2227 1015
imp 2900 53763
imp 53762 53764
all 53765
* 189 1995
s 53767
= 7 53768
imp 53769 89
all 53770
imp 53771 89
* 1 53768
+ 53773 5
= 2076 53774
imp 53775 89
all 53776
imp 53777 89
imp 53778 89
imp 53772 53779
imp 53780 89
imp 53781 1048
imp 923 53782
all 53783
all 53784
imp 938 1048
imp 1056 53786
imp 53785 53787
all 53788
all 53789
* 189 2076
s 53791
= 7 53792
imp 53793 89
all 53794
imp 53795 89
* 1 53792
+ 53797 5
= 1893 53798
imp 53799 89
all 53800
imp 53801 89
imp 53802 89
imp 53796 53803
imp 53804 89
= 1995 931
imp 53806 89
all 53807
imp 53808 89
imp 53809 89
imp 929 53810
imp 53811 89
imp 53805 53812
imp 923 53813
all 53814
all 53815
= 536 979
imp 53817 89
all 53818
imp 53819 89
imp 53820 89
imp 977 53821
imp 53822 89
imp 53823 41471
imp 1056 53824
imp 53816 53825
all 53826
all 53827
all 53828
* 189 1893
s 53830
= 7 53831
imp 53832 89
all 53833
imp 53834 89
* 1 53831
+ 53836 5
= 2126 53837
imp 53838 89
all 53839
imp 53840 89
imp 53841 89
imp 53835 53842
imp 53843 89
imp 53844 938
imp 923 53845
all 53846
all 53847
imp 1063 53781
imp 1056 53849
imp 53848 53850
all 53851
all 53852
all 53853
all 53854
= 2074 1041
imp 53856 89
all 53857
imp 53858 89
imp 53859 89
imp 1038 53860
imp 53861 89
imp 53862 938
imp 923 53863
all 53864
all 53865
= 1893 931
imp 53867 89
all 53868
imp 53869 89
imp 53870 89
imp 929 53871
imp 53872 89
imp 1063 53873
imp 1056 53874
imp 53866 53875
all 53876
all 53877
all 53878
all 53879
all 53880
spec 1072 305 3859
spec 53881 148 53882
spec 53855 133 53883
spec 53829 17 53884
spec 53790 1271 53885
spec 53766 5 53886
spec 53758 1 53887
mp 53744 53888 3859
mp 2338 53889 3859
mp 372 53890 3859
mp 2227 53743 53891
mp 53655 53696 53892
intro 53893
= 25 536
imp 53895 89
all 53896
imp 53897 89
imp 288 4367
imp 142 53899
spec 231 5 3859
spec 53900 479 53901
imp 4391 142
spec 740 5 3859
spec 53903 479 53904
mp 2338 53905 3859
mp 53898 53902 53906
mp 53640 53907 3859
mp 1826 53894 53908
mp 1191 3859 53909
intro 53910
* 17 1995
s 53912
+ 53913 1
s 6
* 53915 148
s 53916
= 53914 53917
imp 53918 89
all 53919
imp 53920 89
* 1 53917
+ 53922 53912
= 305 53923
imp 53924 89
all 53925
imp 53926 89
imp 53927 89
imp 53921 53928
imp 53929 89
subst 1320 5 479 3859 30753
* 12018 148
s 53932
= 46097 53933
imp 53934 89
all 53935
imp 53936 89
* 1 53933
+ 53938 37624
= 305 53939
imp 53940 89
all 53941
imp 53942 89
imp 53943 89
imp 53937 53944
imp 53945 89
* 2334 133
s 53947
= 7 53948
imp 53949 89
all 53950
imp 53951 89
* 1 53948
+ 53953 5
= 148 53954
imp 53955 89
all 53956
imp 53957 89
imp 53958 89
imp 53952 53959
imp 53960 89
= 3097 53948
imp 53962 89
all 53963
imp 53964 89
+ 53953 479
= 148 53966
imp 53967 89
all 53968
imp 53969 89
imp 53970 89
imp 53965 53971
imp 53972 89
* 2039 148
s 53974
= 3088 53975
imp 53976 89
all 53977
imp 53978 89
* 1 53975
+ 53980 536
= 305 53981
imp 53982 89
all 53983
imp 53984 89
imp 53985 89
imp 53979 53986
imp 53987 89
= 7 53975
imp 53989 89
all 53990
imp 53991 89
+ 53980 5
= 305 53993
imp 53994 89
all 53995
imp 53996 89
imp 53997 89
imp 53992 53998
imp 53999 89
imp 54000 10988
imp 53988 54001
= 190 42880
imp 54003 89
all 54004
imp 54005 89
+ 42885 17
= 473 54007
imp 54008 89
all 54009
imp 54010 89
imp 54011 89
imp 54006 54012
imp 54013 89
= 7 42880
imp 54015 89
all 54016
imp 54017 89
+ 42885 5
= 473 54019
imp 54020 89
all 54021
imp 54022 89
imp 54023 89
imp 54018 54024
imp 54025 89
imp 54026 125
imp 54014 54027
all 54028
imp 53708 125
imp 2981 54030
all 54031
all 54032
= 536 394
imp 54034 89
all 54035
imp 54036 89
imp 54037 89
imp 392 54038
imp 54039 89
= 536 406
imp 54041 89
all 54042
imp 54043 89
imp 54044 89
imp 405 54045
imp 54046 89
imp 54047 125
imp 54040 54048
all 54049
all 54050
all 54051
spec 419 133 3859
spec 54052 17 54053
spec 54033 479 54054
spec 54029 473 54055
spec 54002 1 54056
* 2334 305
s 54058
= 3097 54059
imp 54060 89
all 54061
imp 54062 89
* 1 54059
+ 54064 479
= 473 54065
imp 54066 89
all 54067
imp 54068 89
imp 54069 89
imp 54063 54070
imp 54071 89
= 3088 2334
imp 54073 89
all 54074
imp 54075 89
= 3410 2039
imp 54077 89
all 54078
imp 54079 89
* 2039 473
s 54081
= 7 54082
imp 54083 89
all 54084
imp 54085 89
* 1 54082
+ 54087 5
= 479 54088
imp 54089 89
all 54090
imp 54091 89
imp 54092 89
imp 54086 54093
imp 54094 89
imp 54095 54000
imp 54080 54096
spec 53685 479 3859
spec 54097 473 54098
spec 107 1271 3859
mp 54076 54099 54100
mp 54072 54101 3859
mp 53973 54057 54102
= 190 852
imp 54104 89
all 54105
imp 54106 89
* 1 852
+ 54108 17
= 305 54109
imp 54110 89
all 54111
imp 54112 89
imp 54113 89
imp 54107 54114
imp 54115 89
subst 54116 5 479 3859 3859
mp 53961 54103 54117
subst 53946 473 1 54118 3859
subst 53930 479 5 53931 54119
mp 1191 3859 54120
intro 54121
mp 53640 53911 54122
intro 54123
dne 54124
intro 54125
intro 54126
gen 54127
gen 54128
mp 51884 3859 54129
mp 53417 54130 3859
intro 54131
mp 53420 53638 54132
intro 54133
mp 53423 53582 54134
intro 54135
mp 53580 53581 54136
intro 54137
intro 54138
mp 53433 3859 3859
intro 54140
intro 54141
mp 53435 3859 54142
intro 54143
dne 54144
mp 53433 54139 54145
intro 54146
mp 53417 3859 3859
intro 54148
intro 54149
mp 53435 3859 54150
intro 54151
dne 54152
mp 53417 54147 54153
intro 54154
mp 53436 54155 3859
mp 53539 3859 54156
intro 54157
gen 54158
mp 53438 3859 54159
intro 54160
dne 54161
mp 53506 3859 54162
intro 54163
gen 54164
mp 53441 53480 54165
intro 54166
dne 54167
intro 54168
mp 680 3859 46945
intro 54170
dne 54171
mp 678 54169 54172
intro 54173
mp 664 3859 3859
intro 54175
intro 54176
mp 680 3859 54177
intro 54178
dne 54179
mp 664 54174 54180
intro 54181
mp 681 3859 3859
intro 54183
intro 54184
mp 683 3859 54185
intro 54186
dne 54187
mp 681 54182 54188
intro 54189
mp 472 3859 3859
intro 54191
intro 54192
mp 683 3859 54193
intro 54194
dne 54195
mp 472 54190 54196
intro 54197
mp 684 54198 3859
mp 53429 3859 54199
intro 54200
gen 54201
mp 686 3859 54202
intro 54203
dne 54204
mp 51881 3859 54205
intro 54206
gen 54207
mp 689 3859 54208
intro 54209
dne 54210
intro 54211
gen 54212
gen 54213
gen 54214
mp 1104 53403 54215
intro 54216
* 326 479
s 54218
= 7 54219
imp 54220 89
all 54221
imp 54222 89
* 1 54219
+ 54224 5
= 536 54225
imp 54226 89
all 54227
imp 54228 89
imp 54229 89
imp 54223 54230
imp 54231 89
imp 54232 89
all 54233
spec 41287 5 41300
= 190 54219
imp 54236 89
all 54237
imp 54238 89
+ 54224 17
= 536 54240
imp 54241 89
all 54242
imp 54243 89
imp 54244 89
imp 54239 54245
imp 54246 89
* 303 536
s 54248
= 7 54249
imp 54250 89
all 54251
imp 54252 89
* 1 54249
+ 54254 5
= 1039 54255
imp 54256 89
all 54257
imp 54258 89
imp 54259 89
imp 54253 54260
imp 54261 89
= 190 811
imp 54263 89
all 54264
imp 54265 89
* 1 811
+ 54267 17
= 473 54268
imp 54269 89
all 54270
imp 54271 89
imp 54272 89
imp 54266 54273
imp 54274 89
= 7 811
imp 54276 89
all 54277
imp 54278 89
+ 54267 5
= 473 54280
imp 54281 89
all 54282
imp 54283 89
imp 54284 89
imp 54279 54285
imp 54286 89
* 303 473
s 54288
= 190 54289
imp 54290 89
all 54291
imp 54292 89
* 1 54289
+ 54294 17
= 479 54295
imp 54296 89
all 54297
imp 54298 89
imp 54299 89
imp 54293 54300
imp 54301 89
= 7 54289
imp 54303 89
all 54304
imp 54305 89
+ 54294 5
= 479 54307
imp 54308 89
all 54309
imp 54310 89
imp 54311 89
imp 54306 54312
imp 54313 89
imp 54314 125
imp 54302 54315
* 306 479
s 54317
= 190 54318
imp 54319 89
all 54320
imp 54321 89
* 1 54318
+ 54323 17
= 536 54324
imp 54325 89
all 54326
imp 54327 89
imp 54328 89
imp 54322 54329
imp 54330 89
= 7 54318
imp 54332 89
all 54333
imp 54334 89
+ 54323 5
= 536 54336
imp 54337 89
all 54338
imp 54339 89
imp 54340 89
imp 54335 54341
imp 54342 89
imp 54343 125
imp 54331 54344
all 54345
= 7 2001
imp 54347 89
all 54348
imp 54349 89
+ 2006 5
= 1039 54351
imp 54352 89
all 54353
imp 54354 89
imp 54355 89
imp 54350 54356
imp 54357 89
imp 54358 125
imp 2014 54359
all 54360
all 54361
= 1995 394
imp 54363 89
all 54364
imp 54365 89
imp 54366 89
imp 392 54367
imp 54368 89
= 1995 406
imp 54370 89
all 54371
imp 54372 89
imp 54373 89
imp 405 54374
imp 54375 89
imp 54376 125
imp 54369 54377
all 54378
all 54379
all 54380
spec 419 305 3859
spec 54381 148 54382
spec 54362 17 54383
spec 54346 1 54384
spec 54316 5 54385
imp 54262 54314
imp 3398 54387
imp 661 53759
all 54389
spec 54390 17 3859
spec 54388 1 54391
mp 3775 54392 3859
mp 54232 54393 3859
mp 54287 54386 54394
mp 54275 54395 3859
subst 54262 1 5 54396 3859
mp 54247 3859 54397
intro 54398
gen 54399
mp 54234 54235 54400
intro 54401
dne 54402
intro 54403
intro 54404
intro 54405
gen 54406
gen 54407
gen 54408
gen 54409
gen 54410
gen 54411
gen 54412
mp 1073 54217 54413
intro 54414
imp 795 756
imp 425 54416
all 54417
+ 305 17
+ 54419 1
= 54420 5
imp 54421 89
all 54422
imp 54423 89
imp 54424 89
imp 54418 54425
imp 54426 89
imp 54427 89
imp 425 54428
imp 54429 89
imp 54430 89
all 54431
+ 473 133
+ 54433 1
= 54434 5
imp 54435 89
all 54436
imp 54437 89
imp 54438 89
imp 759 54439
imp 54440 89
imp 54441 89
imp 425 54442
imp 54443 89
imp 54444 89
all 54445
imp 54446 89
spec 769 134 3859
spec 54447 5 54448
imp 1048 372
imp 535 54450
all 54451
all 54452
imp 54453 89
imp 707 54454
imp 54455 89
imp 54456 89
all 54457
imp 54458 89
imp 54459 89
all 54460
imp 54461 89
imp 1015 986
imp 661 54463
all 54464
all 54465
imp 54466 89
all 54467
imp 34909 756
imp 425 54469
all 54470
imp 1048 986
imp 535 54472
all 54473
all 54474
imp 54475 89
all 54476
imp 54477 89
imp 34324 54478
imp 54471 54479
imp 425 54480
imp 41471 986
imp 923 54482
all 54483
all 54484
imp 54485 89
all 54486
imp 54487 89
imp 34572 54488
imp 759 54489
imp 425 54490
all 54491
= 4446 5
imp 54493 89
all 54494
imp 54495 89
= 2076 931
imp 54497 89
all 54498
imp 54499 89
imp 54500 89
imp 929 54501
imp 54502 89
imp 54503 986
imp 923 54504
all 54505
all 54506
imp 54507 89
all 54508
imp 54509 89
imp 54496 54510
imp 759 54511
imp 425 54512
all 54513
all 54514
spec 999 148 3859
spec 54515 133 54516
spec 54492 17 54517
spec 54481 1 54518
mp 425 54519 3859
mp 54418 54520 3859
= 4215 54419
imp 54522 89
all 54523
imp 54524 89
= 4246 54433
imp 54526 89
all 54527
imp 54528 89
imp 54438 34324
imp 54529 54530
spec 46324 47841 46325
spec 54531 1 54532
= 47841 47841
spec 54523 5 3859
refl 47841
law 54536
mp 54534 54535 54537
intro 54538
mp 54525 54533 54539
mp 54424 54540 3859
mp 29503 54521 54541
imp 41471 372
imp 1826 54543
all 54544
all 54545
imp 54546 89
imp 41622 54547
imp 54548 89
imp 54549 89
all 54550
imp 54551 89
imp 54552 89
all 54553
imp 54554 89
= 304 3045
imp 54556 89
all 54557
imp 54558 89
+ 3050 148
= 5 54560
imp 54561 89
all 54562
imp 54563 89
imp 54564 89
imp 54559 54565
imp 54566 89
= 148 2220
imp 54568 89
all 54569
imp 54570 89
imp 54571 89
imp 2218 54572
imp 54573 89
= 133 2220
imp 54575 89
all 54576
imp 54577 89
imp 54578 89
imp 2218 54579
imp 54580 89
imp 54574 54581
imp 535 54582
all 54583
all 54584
imp 54585 89
imp 54567 54586
imp 54587 89
imp 54588 89
all 54589
imp 34909 843
imp 425 54591
all 54592
imp 49639 909
imp 425 54594
all 54595
* 474 148
s 54597
= 190 54598
imp 54599 89
all 54600
imp 54601 89
* 1 54598
+ 54603 17
= 5 54604
imp 54605 89
all 54606
imp 54607 89
imp 54608 89
imp 54602 54609
imp 54610 89
= 305 931
imp 54612 89
all 54613
imp 54614 89
imp 54615 89
imp 929 54616
imp 54617 89
imp 54618 945
imp 1826 54619
all 54620
all 54621
imp 54622 89
imp 54611 54623
imp 54624 89
imp 54625 89
all 54626
imp 54627 89
imp 752 54628
imp 54596 54629
imp 905 54630
imp 752 799
imp 425 54632
all 54633
= 5 54268
imp 54635 89
all 54636
imp 54637 89
imp 54638 89
imp 54266 54639
imp 54640 89
= 473 1008
imp 54642 89
all 54643
imp 54644 89
imp 54645 89
imp 1006 54646
imp 54647 89
= 133 1008
imp 54649 89
all 54650
imp 54651 89
imp 54652 89
imp 1006 54653
imp 54654 89
imp 54648 54655
imp 923 54656
all 54657
all 54658
imp 54659 89
imp 54641 54660
imp 54661 89
imp 54662 89
all 54663
imp 54664 89
imp 795 54665
imp 54634 54666
imp 791 54667
all 54668
spec 961 1 3859
spec 960 5 54670
spec 54669 133 54671
spec 54631 17 54672
mp 649 54673 3859
mp 54593 54674 3859
= 54434 17
imp 54676 89
all 54677
imp 54678 89
= 134 54433
imp 54680 89
all 54681
imp 54682 89
+ 479 148
= 149 54684
imp 54685 89
all 54686
imp 54687 89
+ 54684 1
= 54689 5
imp 54690 89
all 54691
imp 54692 89
imp 54693 971
imp 54688 54694
spec 47734 54419 47735
spec 54695 5 54696
+ 17 305
= 54698 54419
spec 54681 305 3859
spec 17830 305 17831
mp 54699 54700 54701
intro 54702
mp 54683 54697 54703
mp 54679 54704 3859
mp 138 54675 54705
imp 53781 372
imp 3282 54707
all 54708
all 54709
imp 54710 89
imp 42206 54711
imp 54712 89
imp 54713 89
all 54714
imp 54715 89
imp 54716 89
all 54717
imp 54718 89
spec 54717 1 3859
imp 1048 54581
imp 535 54721
all 54722
all 54723
imp 54724 89
imp 54567 54725
imp 54726 89
spec 54550 17 3859
mp 54567 3859 3859
= 305 53701
imp 54730 89
all 54731
imp 54732 89
imp 54733 89
imp 53700 54734
imp 54735 89
= 148 53701
imp 54737 89
all 54738
imp 54739 89
imp 54740 89
imp 53700 54741
imp 54742 89
imp 54736 54743
imp 2639 54744
= 305 1008
imp 54746 89
all 54747
imp 54748 89
imp 54749 89
imp 1006 54750
imp 54751 89
imp 54648 54752
imp 3282 54753
all 54754
spec 54755 5 3859
spec 54745 1 54756
mp 535 54757 3859
= 7 2520
imp 54759 89
all 54760
imp 54761 89
+ 2525 5
= 1995 54763
imp 54764 89
all 54765
imp 54766 89
imp 54767 89
imp 54762 54768
imp 54769 89
imp 54770 54736
imp 2639 54771
imp 53781 54648
imp 3282 54773
all 54774
spec 54775 5 3859
spec 54772 1 54776
mp 535 54777 3859
mp 1048 54778 3859
mp 54574 54758 54779
intro 54780
intro 54781
gen 54782
gen 54783
mp 54724 54729 54784
intro 54785
mp 54727 54728 54786
intro 54787
mp 54552 54720 54788
intro 54789
intro 54790
mp 54585 3859 3859
intro 54792
intro 54793
mp 54587 3859 54794
intro 54795
dne 54796
mp 54585 54791 54797
intro 54798
intro 54729
intro 54800
mp 54587 3859 54801
intro 54802
dne 54803
mp 54567 54799 54804
intro 54805
mp 54588 54806 3859
mp 54719 3859 54807
intro 54808
gen 54809
mp 54590 54706 54810
intro 54811
dne 54812
mp 54555 3859 54813
intro 54814
gen 54815
mp 54468 54542 54816
intro 54817
dne 54818
intro 54819
mp 54424 3859 3859
intro 54821
intro 54822
mp 54426 3859 54823
intro 54824
dne 54825
mp 54424 54820 54826
intro 54827
mp 54418 3859 3859
intro 54829
intro 54830
mp 54426 3859 54831
intro 54832
dne 54833
mp 54418 54828 54834
intro 54835
mp 54427 3859 3859
intro 54837
intro 54838
mp 54429 3859 54839
intro 54840
dne 54841
mp 54427 54836 54842
intro 54843
mp 54429 3859 35504
intro 54845
dne 54846
mp 425 54844 54847
intro 54848
mp 54430 54849 3859
mp 54462 3859 54850
intro 54851
gen 54852
mp 54432 54449 54853
intro 54854
dne 54855
gen 54856
gen 54857
gen 54858
gen 54859
mp 1032 54415 54860
intro 54861
imp 1015 54581
imp 1654 54863
all 54864
all 54865
imp 54866 89
all 54867
imp 54868 89
imp 752 54869
all 54870
spec 54870 5 3859
mp 31234 54872 48675
intro 54873
= 190 303
imp 54875 89
all 54876
imp 54877 89
imp 54878 54863
all 54879
all 54880
imp 54881 89
all 54882
imp 54883 89
imp 850 54884
imp 54870 54885
all 54886
imp 598 987
all 54888
all 54889
imp 54890 89
all 54891
imp 54892 89
imp 53373 54893
ind 54870
= 0 365
imp 54896 89
all 54897
imp 54898 89
imp 54899 89
imp 363 54900
imp 54901 89
imp 2227 54902
imp 598 54903
all 54904
all 54905
spec 54891 0 3859
mp 54906 54907 53391
intro 54908
intro 54909
mp 54894 54895 54910
mp 752 3859 3859
imp 1048 945
imp 4355 54913
all 54914
all 54915
imp 54916 89
all 54917
imp 54918 89
imp 53708 89
all 54920
imp 1015 89
all 54922
imp 54923 89
= 1039 365
imp 54925 89
all 54926
imp 54927 89
imp 54928 89
imp 363 54929
imp 54930 89
imp 54931 89
all 54932
imp 54933 89
all 54934
spec 454 305 3859
spec 54935 148 54936
spec 54924 5 54937
imp 41471 54655
imp 478 54939
all 54940
all 54941
imp 54942 89
all 54943
imp 54944 89
* 303 305
s 54946
= 190 54947
imp 54948 89
all 54949
imp 54950 89
* 1 54947
+ 54952 17
= 5 54953
imp 54954 89
all 54955
imp 54956 89
imp 54957 89
imp 54951 54958
imp 54959 89
imp 54752 54655
imp 661 54961
all 54962
all 54963
imp 54964 89
imp 54960 54965
imp 54966 89
imp 54967 89
all 54968
imp 34909 1721
imp 425 54970
all 54971
* 306 473
s 54973
= 190 54974
imp 54975 89
all 54976
imp 54977 89
* 1 54974
+ 54979 17
= 5 54980
imp 54981 89
all 54982
imp 54983 89
imp 54984 89
imp 54978 54985
imp 54986 89
= 473 1041
imp 54988 89
all 54989
imp 54990 89
imp 54991 89
imp 1038 54992
imp 54993 89
= 133 1041
imp 54995 89
all 54996
imp 54997 89
imp 54998 89
imp 1038 54999
imp 55000 89
imp 54994 55001
imp 535 55002
all 55003
all 55004
imp 55005 89
imp 54987 55006
imp 55007 89
imp 55008 89
all 55009
imp 55010 89
imp 34909 55011
imp 54972 55012
imp 1882 55013
imp 752 48282
imp 425 55015
all 55016
= 5 54240
imp 55018 89
all 55019
imp 55020 89
imp 55021 89
imp 54239 55022
imp 55023 89
= 479 41464
imp 55025 89
all 55026
imp 55027 89
imp 55028 89
imp 41462 55029
imp 55030 89
= 133 41464
imp 55032 89
all 55033
imp 55034 89
imp 55035 89
imp 41462 55036
imp 55037 89
imp 55031 55038
imp 923 55039
all 55040
all 55041
imp 55042 89
imp 55024 55043
imp 55044 89
imp 55045 89
all 55046
imp 55047 89
imp 49639 55048
imp 55017 55049
imp 3145 55050
all 55051
= 536 931
imp 55053 89
all 55054
imp 55055 89
imp 55056 89
imp 929 55057
imp 55058 89
imp 55059 945
imp 923 55060
all 55061
all 55062
imp 55063 89
imp 919 55064
imp 55065 89
imp 55066 89
all 55067
imp 55068 89
imp 752 55069
imp 912 55070
imp 905 55071
all 55072
all 55073
spec 961 5 3859
spec 55074 133 55075
spec 55052 17 55076
spec 55014 1 55077
mp 791 55078 3859
= 8 479
imp 55080 89
all 55081
imp 55082 89
imp 55083 1721
imp 425 55084
spec 55085 1 3859
mp 425 55086 3859
= 149 473
imp 55088 89
all 55089
imp 55090 89
spec 29505 305 29507
mp 795 55092 3859
mp 55091 55093 3859
mp 49639 55087 55094
intro 55095
intro 55096
gen 55097
mp 802 55079 55098
= 2147 148
imp 55100 89
all 55101
imp 55102 89
imp 54496 129
imp 53898 55104
spec 145 473 29506
spec 55105 133 55106
= 8 536
imp 55108 89
all 55109
imp 55110 89
imp 41282 55111
imp 1048 3763
all 55113
imp 41294 11577
all 55115
all 55116
spec 966 473 3859
spec 55117 305 55118
spec 55114 17 55119
spec 55112 1 55120
mp 53708 55121 3859
mp 55083 55107 55122
mp 55103 55123 3859
mp 795 55099 55124
imp 53781 55001
imp 1275 55126
all 55127
all 55128
imp 55129 89
all 55130
imp 55131 89
spec 55130 1 3859
= 5 305
imp 55134 89
= 473 54351
imp 55136 89
all 55137
imp 55138 89
imp 55139 89
imp 54350 55140
imp 55141 89
= 148 54351
imp 55143 89
all 55144
imp 55145 89
imp 55146 89
imp 54350 55147
imp 55148 89
imp 55142 55149
imp 11783 55150
= 305 41464
imp 55152 89
all 55153
imp 55154 89
imp 55155 89
imp 41462 55156
imp 55157 89
imp 55031 55158
imp 1826 55159
all 55160
spec 55161 5 3859
spec 55151 1 55162
mp 661 55163 3859
* 326 1995
s 55165
= 7 55166
imp 55167 89
all 55168
imp 55169 89
* 1 55166
+ 55171 5
= 2076 55172
imp 55173 89
all 55174
imp 55175 89
imp 55176 89
imp 55170 55177
imp 55178 89
imp 55179 55142
imp 11783 55180
imp 53805 55031
imp 1826 55182
all 55183
spec 55184 5 3859
spec 55181 1 55185
mp 661 55186 3859
mp 41471 55187 3859
mp 54752 55164 55188
intro 55189
spec 53900 305 53901
spec 53903 305 53904
mp 478 55192 3859
mp 48756 55191 55193
mp 55135 55194 3859
mp 661 55190 55195
mp 54655 3859 55196
intro 55197
* 6 536
s 55199
= 190 55200
imp 55201 89
all 55202
imp 55203 89
* 1 55200
+ 55205 17
= 148 55206
imp 55207 89
all 55208
imp 55209 89
imp 55210 89
imp 55204 55211
imp 55212 89
subst 1320 5 305 3859 30753
= 7 41395
imp 55215 89
all 55216
imp 55217 89
+ 41400 5
= 1995 55219
imp 55220 89
all 55221
imp 55222 89
imp 55223 89
imp 55218 55224
imp 55225 89
* 1271 536
s 55227
= 7 55228
imp 55229 89
all 55230
imp 55231 89
* 1 55228
+ 55233 5
= 148 55234
imp 55235 89
all 55236
imp 55237 89
imp 55238 89
imp 55232 55239
imp 55240 89
= 304 41395
imp 55242 89
all 55243
imp 55244 89
+ 41400 148
= 1995 55246
imp 55247 89
all 55248
imp 55249 89
imp 55250 89
imp 55245 55251
imp 55252 89
= 2499 41597
imp 55254 89
all 55255
imp 55256 89
+ 41602 305
= 2076 55258
imp 55259 89
all 55260
imp 55261 89
imp 55262 89
imp 55257 55263
imp 55264 89
= 7 41597
imp 55266 89
all 55267
imp 55268 89
+ 41602 5
= 2076 55270
imp 55271 89
all 55272
imp 55273 89
imp 55274 89
imp 55269 55275
imp 55276 89
imp 55277 11136
imp 55265 55278
= 190 42181
imp 55280 89
all 55281
imp 55282 89
+ 42186 17
= 1893 55284
imp 55285 89
all 55286
imp 55287 89
imp 55288 89
imp 55283 55289
imp 55290 89
= 7 42181
imp 55292 89
all 55293
imp 55294 89
+ 42186 5
= 1893 55296
imp 55297 89
all 55298
imp 55299 89
imp 55300 89
imp 55295 55301
imp 55302 89
imp 55303 125
imp 55291 55304
all 55305
spec 46882 305 46903
spec 55306 133 55307
spec 55279 1 55308
mp 55253 55309 3859
mp 55226 55310 3859
subst 55241 133 1 55311 3859
intro 55312
* 6 1995
s 55314
= 190 55315
imp 55316 89
all 55317
imp 55318 89
* 1 55315
+ 55320 17
= 2076 55321
imp 55322 89
all 55323
imp 55324 89
imp 55325 89
imp 55319 55326
imp 55327 89
subst 11015 305 5 55214 11017
subst 55328 5 305 55329 3859
mp 55226 55313 55330
subst 55213 305 5 55214 55331
mp 54655 3859 55332
intro 55333
mp 55135 55198 55334
intro 55335
dne 55336
intro 55337
intro 55338
gen 55339
gen 55340
mp 54942 55133 55341
intro 55342
intro 55343
mp 54964 3859 3859
intro 55345
intro 55346
mp 54966 3859 55347
intro 55348
dne 55349
mp 54964 55344 55350
intro 55351
mp 54960 3859 3859
intro 55353
intro 55354
mp 54966 3859 55355
intro 55356
dne 55357
mp 54960 55352 55358
intro 55359
mp 54967 55360 3859
mp 55132 3859 55361
intro 55362
gen 55363
mp 54969 55125 55364
intro 55365
dne 55366
mp 54945 3859 55367
intro 55368
gen 55369
mp 54921 54938 55370
intro 55371
dne 55372
mp 54919 3859 55373
intro 55374
gen 55375
mp 54868 54912 55376
intro 55377
dne 55378
intro 55379
spec 45904 17 45905
mp 123 55381 45907
mp 850 55382 3859
mp 752 55380 55383
intro 55384
intro 55385
gen 55386
mp 54887 54911 55387
mp 54871 54874 55388
intro 55389
intro 55390
intro 55391
gen 55392
gen 55393
gen 55394
gen 55395
mp 1000 54862 55396
intro 55397
mp 369 3859 3859
intro 55399
intro 55400
mp 371 3859 55401
intro 55402
dne 55403
+ 5 364
= 55405 148
spec 4385 364 3859
* 5 388
+ 17 55408
= 55409 1
subst 11011 148 365 3859 11013
spec 17956 364 17957
subst 55410 365 148 55411 55412
mp 55406 55407 55413
intro 55414
mp 4387 3859 55415
intro 55416
gen 55417
mp 368 55404 55418
intro 55419
dne 55420
intro 55421
gen 55422
gen 55423
gen 55424
gen 55425
mp 967 55398 55426
intro 55427
s 49710
* 55429 1
* 54947 17
s 55431
= 55430 55432
imp 55433 89
all 55434
imp 55435 89
imp 1568 55436
all 55437
imp 55438 89
all 55439
imp 225 799
imp 425 55441
all 55442
* 6 473
s 55444
* 55445 1
* 2968 17
s 55447
= 55446 55448
imp 55449 89
all 55450
imp 55451 89
imp 850 55452
all 55453
imp 55454 89
all 55455
imp 55456 89
imp 55443 55457
imp 791 55458
spec 867 17 3859
spec 55459 5 55460
mp 905 55461 3859
mp 912 55462 3859
= 503 54947
imp 55464 89
all 55465
imp 55466 89
+ 54952 133
= 5 55468
imp 55469 89
all 55470
imp 55471 89
imp 55472 89
imp 55467 55473
imp 55474 89
imp 1015 54655
imp 661 55476
all 55477
all 55478
imp 55479 89
imp 55475 55480
imp 55481 89
imp 55482 89
all 55483
imp 55484 89
* 388 5
s 55486
* 387 305
+ 55488 17
* 55487 55489
+ 305 55490
= 55491 394
imp 55492 89
all 55493
imp 55494 89
imp 55495 89
imp 392 55496
imp 55497 89
* 54974 133
s 55499
* 54973 479
+ 55501 148
* 55500 55502
+ 479 55503
= 55504 931
imp 55505 89
all 55506
imp 55507 89
imp 55508 89
imp 929 55509
imp 55510 89
imp 938 55511
imp 923 55512
all 55513
all 55514
imp 55515 89
imp 55498 55516
imp 55517 89
s 373
* 358 148
+ 55520 5
* 55519 55521
+ 148 55522
spec 55483 55523 3859
= 25 387
imp 55525 89
all 55526
imp 55527 89
spec 4392 358 4393
= 149 387
imp 55530 89
all 55531
imp 55532 89
imp 29503 142
imp 49635 55534
spec 45941 133 45942
spec 55535 358 55536
mp 48669 55537 3859
+ 34980 1
= 55539 387
imp 55540 89
all 55541
imp 55542 89
= 149 34980
imp 55544 89
all 55545
imp 55546 89
= 46298 5
imp 55548 89
all 55549
imp 55550 89
imp 55551 29503
imp 46306 55552
= 4246 17
imp 55554 89
all 55555
imp 55556 89
imp 129 34324
imp 55557 55558
all 55559
spec 146 133 3859
spec 55560 2952 55561
spec 55553 358 55562
= 133 2952
spec 51359 2952 51360
= 1 34980
spec 56 133 3859
refl 2952
law 55568
subst 55566 2952 133 55567 55569
mp 55564 55565 55570
mp 55547 55563 55571
= 46298 311
imp 55573 89
all 55574
imp 55575 89
imp 29503 55576
imp 49598 55577
= 421 306
imp 55579 89
all 55580
imp 55581 89
= 19137 556
imp 55583 89
all 55584
imp 55585 89
imp 129 55586
imp 55582 55587
all 55588
spec 19152 189 19153
spec 55589 133 55590
spec 55578 133 55591
spec 431 17 3859
mp 49594 55592 55593
mp 34495 55594 34519
mp 55543 55572 55595
mp 55533 55538 55596
mp 55528 55529 55597
mp 392 3859 55598
* 1 55521
+ 55600 148
* 55601 359
+ 55602 5
= 55523 55603
spec 55493 55601 3859
s 882
* 55606 55489
+ 305 55607
* 1 55489
+ 55609 305
* 55610 388
+ 55611 17
= 55608 55612
* 54947 1
s 55614
* 54946 473
+ 55616 5
* 55615 55617
+ 473 55618
* 1 55617
+ 55620 473
* 55621 54947
+ 55622 5
= 55619 55623
all 55624
* 54974 1
s 55626
* 54973 17
+ 55628 5
* 55627 55629
+ 17 55630
* 1 55629
+ 55632 17
* 55633 54974
+ 55634 5
= 55631 55635
all 55636
all 55637
spec 880 358 3859
spec 55638 148 55639
spec 55625 5 55640
spec 55613 1 55641
mp 55604 55605 55642
intro 55643
mp 55495 55599 55644
intro 55645
mp 55498 3859 55646
* 925 1
= 55648 55503
imp 55649 89
all 55650
imp 55651 89
* 54219 1
= 55653 5
imp 55654 89
all 55655
imp 55656 89
= 13000 54240
imp 55658 89
all 55659
imp 55660 89
imp 55661 89
imp 54239 55662
imp 55663 89
imp 55657 55664
imp 54247 55665
+ 55616 133
* 55432 55667
= 190 54249
imp 55669 89
all 55670
imp 55671 89
+ 54254 17
= 1039 55673
imp 55674 89
all 55675
imp 55676 89
imp 55677 89
imp 55672 55678
imp 55679 89
* 54249 1
= 55681 5
imp 55682 89
all 55683
imp 55684 89
= 44690 55673
imp 55686 89
all 55687
imp 55688 89
imp 55689 89
imp 55672 55690
imp 55691 89
imp 55685 55692
imp 55680 55693
all 55694
* 2520 1
= 55696 5
imp 55697 89
all 55698
imp 55699 89
= 44618 2526
imp 55701 89
all 55702
imp 55703 89
imp 55704 89
imp 2524 55705
imp 55706 89
imp 55700 55707
imp 2533 55708
all 55709
all 55710
= 2076 394
imp 55712 89
all 55713
imp 55714 89
imp 55715 89
imp 392 55716
imp 55717 89
= 44543 394
imp 55719 89
all 55720
imp 55721 89
imp 55722 89
imp 392 55723
imp 55724 89
imp 886 55725
imp 55718 55726
all 55727
all 55728
all 55729
spec 900 473 3859
spec 55730 305 55731
spec 55711 5 55732
spec 55695 1 55733
spec 55666 55668 55734
mp 938 55735 3859
= 55648 55500
imp 55737 89
all 55738
imp 55739 89
* 474 479
s 55741
* 55742 148
s 55743
= 55653 55744
imp 55745 89
all 55746
imp 55747 89
* 55744 5
= 55653 55749
imp 55750 89
all 55751
imp 55752 89
imp 55748 55753
= 55681 17
imp 55755 89
all 55756
imp 55757 89
= 55681 69
imp 55759 89
all 55760
imp 55761 89
imp 55758 55762
all 55763
spec 737 55429 3859
spec 55764 55432 55765
spec 55754 55667 55766
* 6 479
s 55768
* 55769 1
= 55770 55744
imp 55771 89
all 55772
imp 55773 89
imp 3380 55774
spec 55775 5 3859
mp 923 55776 3859
mp 55740 55767 55777
mp 55652 55736 55778
intro 55779
intro 55780
gen 55781
gen 55782
mp 55515 55647 55783
intro 55784
mp 55518 55524 55785
intro 55786
mp 55485 3859 55787
intro 55788
gen 55789
mp 55440 55463 55790
intro 55791
dne 55792
intro 55793
intro 55794
intro 55795
gen 55796
gen 55797
gen 55798
gen 55799
mp 962 55428 55800
intro 55801
mp 392 3859 3859
intro 55803
intro 55804
mp 400 3859 55805
intro 55806
dne 55807
mp 392 3859 55808
mp 398 3859 3859
intro 55810
intro 55811
mp 400 3859 55812
intro 55813
dne 55814
= 11142 55468
imp 55816 89
all 55817
imp 55818 89
= 55614 17
imp 55820 89
all 55821
+ 479 133
+ 54979 148
= 55823 55824
imp 55825 89
all 55826
imp 55827 89
* 8 54947
+ 55829 133
= 11142 55830
spec 55826 8 3859
* 18 54974
+ 55833 148
= 17829 55834
* 5 54947
+ 55836 133
subst 19960 473 55837 3859 19962
* 17 54974
+ 55839 148
+ 55840 1
= 55841 55834
* 54974 5
= 1 55843
refl 55614
law 55845
subst 55844 55614 17 3859 55846
subst 1381 17 55614 55847 22935
+ 55840 55843
= 55849 1
* 1 48190
* 5 48190
+ 1105 133
+ 55852 55853
+ 5 55854
+ 35003 55855
+ 55851 55856
+ 1 55857
= 1 55834
= 55834 1
+ 55852 1105
+ 5 55861
+ 35003 55862
+ 55851 55863
+ 1 55864
+ 55865 133
* 5 48259
* 17 48259
+ 55868 3385
+ 17 55869
+ 599 55870
+ 55867 55871
+ 5 55872
+ 55873 148
= 55874 1
+ 55864 133
+ 1 55876
+ 55872 148
+ 5 55878
= 55879 8
= 55878 1
+ 55863 133
+ 55851 55882
+ 55871 148
+ 55867 55884
+ 55867 1
= 55885 55886
= 55884 1
+ 55862 133
+ 35003 55889
+ 55870 148
+ 599 55891
+ 599 1
= 55892 55893
= 55891 1
+ 55861 133
+ 5 55896
+ 55869 148
+ 17 55898
= 55899 25
+ 55869 1
+ 55868 3386
= 55901 55902
* 473 479
* 133 55904
+ 55905 5
+ 55906 1
+ 55905 8
= 55907 55908
all 55909
spec 23 55852 3859
spec 55910 1105 55911
spec 55903 133 55912
refl 55897
law 55914
subst 55900 55896 55854 55913 55915
+ 55870 1
+ 17 55901
= 55917 55918
+ 133 8
= 180 55920
all 55921
spec 23 5 3859
spec 55922 55861 55923
spec 55919 133 55924
subst 55895 55897 55855 55916 55925
refl 55890
law 55927
subst 55894 55889 55855 55926 55928
+ 55871 1
+ 599 55917
= 55930 55931
+ 50540 5
+ 55933 1
+ 50540 8
= 55934 55935
all 55936
spec 23 35003 3859
spec 55937 55862 55938
spec 55932 133 55939
subst 55888 55890 55856 55929 55940
refl 55883
law 55942
subst 55887 55882 55856 55941 55943
+ 55872 1
+ 55867 55930
= 55945 55946
* 17 55904
+ 55948 5
+ 55949 1
+ 55948 8
= 55950 55951
all 55952
spec 23 55851 3859
spec 55953 55863 55954
spec 55947 133 55955
subst 55881 55883 55857 55944 55956
refl 55877
law 55958
subst 55880 55876 55857 55957 55959
+ 55873 1
+ 5 55945
= 55961 55962
spec 22 55864 31771
spec 55963 133 55964
subst 55875 55877 55858 55960 55965
= 55834 23038
= 55833 1
+ 48190 305
+ 51 55969
* 13 55970
+ 48259 473
+ 51 55972
* 17801 55973
= 55974 1
+ 55851 35003
+ 1 55976
+ 55977 55862
+ 55867 599
+ 5 55979
+ 55980 55870
= 55981 1
+ 55976 55862
+ 1 55983
+ 55979 55870
+ 5 55985
= 55986 8
+ 55979 1
+ 55867 55893
= 55988 55989
spec 55953 35003 55954
spec 55990 55862 55991
refl 55984
law 55993
subst 55987 55983 55864 55992 55994
+ 55980 1
+ 5 55988
= 55996 55997
spec 22 55976 31771
spec 55998 55862 55999
subst 55982 55984 55865 55995 56000
* 1 55970
* 5 55970
+ 56002 56003
* 5 55973
* 17 55973
+ 56005 56006
= 56007 1
+ 55977 56003
+ 55980 56006
= 56010 55996
= 56006 1
* 5 55969
+ 31164 56013
* 17 55972
+ 31174 56015
= 56016 1
+ 5 56013
+ 17 56015
= 56019 25
+ 48259 1
* 17 56021
+ 55868 70
= 56022 56023
* 133 8
+ 169 726
= 56025 56026
all 56027
spec 74 5 3859
spec 56028 48190 56029
spec 56024 305 56030
refl 56018
law 56032
subst 56020 56013 55861 56031 56033
+ 1 56015
= 56016 56035
refl 56014
law 56037
subst 56036 31164 5 52554 56038
subst 56017 56018 55862 56034 56039
* 17 421
+ 31174 70
= 56041 56042
spec 56028 51 56029
spec 56043 55969 56044
subst 56012 56014 55862 56040 56045
refl 56009
law 56047
subst 56011 56003 55862 56046 56048
+ 1 56006
= 56007 56050
= 56005 1
* 1 55969
+ 52 56053
* 5 55972
+ 31164 56055
= 56056 1
+ 1 56053
+ 5 56055
= 56059 8
* 5 56021
+ 55867 59
= 56061 56062
spec 74 1 3859
spec 73 48190 56064
spec 56063 305 56065
refl 56058
law 56067
subst 56060 56053 55976 56066 56068
+ 1 56055
= 56056 56070
refl 56054
law 56072
subst 56071 52 1 31192 56073
subst 56057 56058 55977 56069 56074
* 5 421
+ 31164 59
= 56076 56077
spec 73 51 56064
spec 56078 55969 56079
subst 56052 56054 55977 56075 56080
refl 56004
law 56082
subst 56051 56002 55977 56081 56083
subst 56008 56009 55978 56049 56084
* 17801 1
+ 59 70
= 56086 56087
spec 80 1 3859
spec 79 5 56089
spec 56088 55970 56090
subst 55975 56004 55978 56085 56091
subst 55975 55978 55865 56001 56092
* 13 54947
* 17801 54974
= 56095 56086
= 54974 1
+ 55969 51
+ 55972 51
= 56099 1
+ 51 305
+ 48190 56101
+ 48259 421
+ 51 56021
= 56103 56104
+ 55904 8
+ 55904 1
+ 5 56107
= 56106 56108
all 56109
spec 34 48190 3859
spec 56110 51 56111
spec 56105 305 56112
+ 48190 52824
+ 473 51
+ 48259 56115
= 56116 56021
spec 50887 51 50888
refl 56114
law 56119
subst 56117 52824 56101 56118 56120
+ 55972 1
+ 48259 4246
= 56122 56123
+ 55904 5
+ 56125 1
= 56126 56106
all 56127
spec 23 48190 3859
spec 56128 305 56129
spec 56124 51 56130
subst 56100 56114 56102 56121 56131
subst 56100 56102 55970 56113 56132
s 55969
= 1 56099
+ 55969 0
s 56136
+ 55972 0
s 56138
= 56139 214
add0 55969
law 56141
refl 56137
law 56143
subst 56140 56136 55969 56142 56144
addS 55969 0
law 56146
subst 56100 56137 56134 56145 56147
refl 56098
law 56149
subst 56135 56098 56134 56148 56150
= 54974 214
= 54973 1
* 52301 305
* 56101 473
= 56155 1
+ 305 48190
spec 50887 48190 50888
+ 1980 48190
+ 2500 48259
+ 1 48259
= 56160 56161
spec 56 305 3859
refl 56159
law 56164
subst 56162 1980 305 56163 56165
* 56101 1
+ 55 1473
= 56167 56168
spec 17868 148 17869
spec 56169 305 56170
subst 56156 56159 56157 56166 56171
subst 56156 56157 55969 56158 56172
= 54973 34488
= 306 1
= 1 52824
= 52824 1
= 52466 214
add0 148
law 56179
refl 52334
law 56181
subst 56178 52333 148 56180 56182
addS 148 0
law 56184
subst 56177 52334 303 56183 56185
refl 52329
law 56187
subst 56176 52329 303 56186 56188
subst 56175 52329 52301 52827 56189
refl 54946
law 56191
subst 56174 303 52301 56190 56192
subst 56153 56154 55969 56173 56193
refl 54947
law 56195
subst 56152 54946 55969 56194 56196
subst 56097 56134 56098 56151 56197
subst 56097 56098 55970 56133 56198
refl 56094
law 56200
subst 56096 54947 55970 56199 56201
= 55833 54979
refl 55829
law 56204
subst 56203 8 13 31728 56205
subst 55968 56094 55971 56202 56206
subst 55968 55971 55865 56093 56207
refl 55830
law 56209
subst 55967 55829 55865 56208 56210
subst 55860 55866 55858 55966 56211
subst 55859 55830 55858 56212 56210
+ 55855 55977
+ 3385 148
+ 55868 56215
+ 17 56216
+ 56217 55980
= 56218 1
+ 35003 55854
+ 55851 56220
+ 1 56221
+ 5 56222
+ 599 56216
+ 55867 56224
+ 5 56225
+ 17 56226
= 56227 1
+ 5 56221
+ 1 56229
+ 17 56225
+ 5 56231
= 56232 8
= 56231 1
+ 5 56220
+ 55851 56235
+ 17 56224
+ 55867 56237
= 56238 55886
+ 17 55893
+ 599 25
= 56240 56241
+ 5 134
= 55920 56243
all 56244
spec 34 5 3859
spec 56245 35003 56246
spec 56242 55854 56247
refl 56236
law 56249
subst 56239 56235 55856 56248 56250
+ 17 55886
+ 55867 25
= 56252 56253
spec 56245 55851 56246
spec 56254 56220 56255
subst 56234 56236 55857 56251 56256
refl 56230
law 56258
subst 56233 56229 55857 56257 56259
spec 56245 1 56246
spec 32 56221 56261
subst 56228 56230 55858 56260 56262
+ 55854 55977
+ 5 56264
+ 56216 55980
+ 17 56266
= 56267 25
= 56266 1
+ 35003 55853
+ 55851 56270
+ 1 56271
+ 55852 56272
+ 599 56215
+ 55867 56274
+ 5 56275
+ 55868 56276
= 56277 1
+ 55852 56271
+ 1 56279
+ 55868 56275
+ 5 56281
= 56282 8
= 56281 1
+ 55852 56270
+ 55851 56285
+ 55868 56274
+ 55867 56287
= 56288 55886
+ 55868 55893
+ 55868 1
+ 599 56291
= 56290 56292
+ 55905 1
+ 5 56294
= 55908 56295
all 56296
spec 34 55852 3859
spec 56297 35003 56298
spec 56293 55853 56299
refl 56286
law 56301
subst 56289 56285 56220 56300 56302
+ 55868 55886
+ 55867 56291
= 56304 56305
spec 56297 55851 56298
spec 56306 56270 56307
subst 56284 56286 56221 56303 56308
refl 56280
law 56310
subst 56283 56279 56221 56309 56311
+ 55868 8
+ 5 56291
= 56313 56314
spec 56297 1 56298
spec 56315 56271 56316
subst 56278 56280 56222 56312 56317
+ 55853 55977
+ 55852 56319
+ 56215 55980
+ 55868 56321
= 56322 56291
= 56321 1
+ 35003 133
+ 55851 56325
+ 1 56326
+ 1105 56327
+ 599 148
+ 55867 56329
+ 5 56330
+ 3385 56331
= 56332 1
+ 1105 56326
+ 1 56334
+ 3385 56330
+ 5 56336
= 56337 8
= 56336 1
+ 1105 56325
+ 55851 56340
+ 3385 56329
+ 55867 56342
= 56343 55886
+ 3385 55893
+ 599 3386
= 56345 56346
+ 34533 8
+ 5 34538
= 56348 56349
all 56350
spec 34 1105 3859
spec 56351 35003 56352
spec 56347 133 56353
refl 56341
law 56355
subst 56344 56340 56270 56354 56356
+ 3385 55886
+ 55867 3386
= 56358 56359
spec 56351 55851 56352
spec 56360 56325 56361
subst 56339 56341 56271 56357 56362
refl 56335
law 56364
subst 56338 56334 56271 56363 56365
+ 3385 8
+ 5 3386
= 56367 56368
spec 56351 1 56352
spec 56369 56326 56370
subst 56333 56335 56272 56366 56371
+ 133 55977
+ 1105 56373
+ 148 55980
+ 3385 56375
= 56376 3386
= 56375 1
+ 133 55976
+ 1 56379
+ 148 55979
+ 5 56381
= 56382 8
= 56381 1
+ 133 35003
+ 55851 56385
+ 148 599
+ 55867 56387
= 56388 55886
spec 50413 35003 50414
refl 56386
law 56391
subst 56389 56385 56325 56390 56392
+ 148 55886
+ 55867 149
= 56394 56395
+ 305 8
+ 5 4215
= 56397 56398
all 56399
spec 34 133 3859
spec 56400 55851 56401
spec 56396 35003 56402
subst 56384 56386 56326 56393 56403
refl 56380
law 56405
subst 56383 56379 56326 56404 56406
spec 56400 1 56401
spec 52818 55976 56408
subst 56378 56380 56327 56407 56409
refl 56374
law 56411
subst 56377 56373 56327 56410 56412
+ 56215 1
+ 3385 149
= 56414 56415
+ 34533 5
+ 56417 1
= 56418 56348
all 56419
spec 23 1105 3859
spec 56420 133 56421
spec 56416 55977 56422
subst 56324 56374 56328 56413 56423
subst 56324 56328 56272 56372 56424
refl 56320
law 56426
subst 56323 56319 56272 56425 56427
+ 56216 1
+ 55868 56414
= 56429 56430
spec 55910 55853 55911
spec 56431 55977 56432
subst 56269 56320 56273 56428 56433
subst 56269 56273 56222 56318 56434
refl 56265
law 56436
subst 56268 56264 56222 56435 56437
+ 56217 1
+ 17 56429
= 56439 56440
spec 55922 55854 55923
spec 56441 55977 56442
subst 56219 56265 56223 56438 56443
subst 56219 56223 55858 56263 56444
+ 55855 55614
+ 56217 55843
= 56447 56439
= 55843 1
* 55970 1
* 55973 5
= 56451 1
* 55969 1
+ 55 56453
* 55972 5
+ 458 56455
= 56456 1
+ 1 56453
+ 5 56455
= 56459 8
= 56455 1
+ 48464 1473
* 48259 5
+ 56463 34439
= 56464 1
+ 55851 1473
+ 55867 34439
= 56467 55886
refl 56466
law 56469
subst 56468 1473 35003 37472 56470
= 56464 51479
= 56463 1
* 148 35003
* 305 599
= 56475 1
* 34474 305
* 1105 1
* 5 1473
= 56478 56479
spec 85 148 37390
spec 56480 305 56481
* 1506 305
* 1471 473
= 56484 34488
spec 37887 1 37888
refl 56483
law 56487
subst 56485 1506 34474 56486 56488
= 1 56484
spec 37772 1 37773
spec 48450 305 56491
subst 56490 56483 56474 56492 56488
subst 56476 56483 56477 56489 56493
subst 56476 56477 55851 56482 56494
* 305 34439
= 56496 1473
refl 48465
law 56498
subst 56497 1473 35003 37472 56499
* 48259 1
* 305 34487
= 56501 56502
spec 37772 305 37773
spec 56503 1 56504
subst 56473 48465 56474 56500 56505
subst 56473 56474 55851 56495 56506
refl 56462
law 56508
subst 56472 48464 55851 56507 56509
subst 56465 56466 55976 56471 56510
* 55972 1
+ 56501 34487
= 56512 56513
* 56125 1
* 55904 1
+ 56516 59
= 56515 56517
all 56518
spec 80 48190 3859
spec 56519 305 56520
spec 56514 1 56521
subst 56461 56462 55976 56511 56522
refl 56458
law 56524
subst 56460 56453 55976 56523 56525
+ 1 56455
= 56456 56527
refl 56454
law 56529
subst 56528 55 1 41163 56530
subst 56457 56458 55977 56526 56531
* 55973 1
+ 55 56512
= 56533 56534
spec 17868 55969 17869
spec 56535 1 56536
subst 56452 56454 55977 56532 56537
= 55843 64
subst 56539 54947 55970 56199 55846
subst 56449 56450 55977 56538 56540
refl 56446
law 56542
subst 56448 55614 55977 56541 56543
+ 1 55843
= 55849 56545
= 55840 1
= 55840 23038
= 55839 1
= 55839 70
refl 55836
law 56551
subst 56550 54947 55970 56199 56552
subst 56549 56003 55862 56046 56553
refl 55837
law 56555
subst 56548 55836 55862 56554 56556
subst 56547 55889 55855 55926 56557
+ 55837 55614
refl 56559
law 56560
subst 56546 55837 55855 56558 56561
subst 55850 56446 56214 56544 56562
subst 55850 56214 55858 56445 56563
subst 55850 55858 55830 56213 56564
subst 55842 55614 17 55848 56565
subst 55835 55837 473 55838 56566
mp 55831 55832 56567
intro 56568
mp 55828 3859 56569
intro 56570
gen 56571
mp 55822 3859 56572
intro 56573
dne 56574
mp 55819 3859 56575
intro 56576
gen 56577
mp 397 55815 56578
intro 56579
dne 56580
mp 891 55809 56581
intro 56582
intro 56583
intro 56584
gen 56585
gen 56586
gen 56587
gen 56588
gen 56589
mp 901 55802 56590
intro 56591
* 665 1601
+ 133 56593
= 56594 1
* 1 1307
* 133 133
* 17 56597
* 1 56598
+ 17 1741
+ 5 56600
+ 56599 56601
+ 48517 56602
+ 56596 56603
+ 64 56604
* 5 1601
+ 56606 133
* 56607 303
+ 56608 17
= 1 56609
= 56609 1
+ 56599 56600
+ 48517 56612
+ 56596 56613
+ 64 56614
+ 56615 5
* 5 1736
* 148 148
* 133 56618
* 5 56619
+ 133 47897
+ 56620 56621
+ 48425 56622
+ 56617 56623
+ 3561 56624
+ 56625 17
= 56626 1
+ 56614 5
+ 64 56628
+ 56624 17
+ 3561 56630
+ 3561 1
= 56631 56632
= 56630 1
+ 56613 5
+ 56596 56635
+ 56623 17
+ 56617 56637
+ 56617 1
= 56638 56639
= 56637 1
+ 56612 5
+ 48517 56642
+ 56622 17
+ 48425 56644
+ 48425 1
= 56645 56646
= 56644 1
+ 56600 5
+ 56599 56649
+ 56621 17
+ 56620 56651
+ 56620 1
= 56652 56653
= 56651 1
+ 5 1741
+ 17 56656
+ 133 25
+ 17 134
= 56658 56659
spec 52819 5 52820
spec 56660 1741 56661
+ 17 17942
+ 47897 17
+ 133 56664
= 56665 134
+ 47897 1
+ 1 47897
= 56667 56668
spec 15 1741 3859
spec 56669 5 56670
refl 56663
law 56672
subst 56666 17942 56656 56671 56673
+ 56621 1
+ 133 56667
= 56675 56676
spec 52835 1741 52836
spec 56677 5 56678
subst 56655 56663 56657 56674 56679
subst 56655 56657 56601 56662 56680
refl 56650
law 56682
subst 56654 56649 56601 56681 56683
+ 56622 1
+ 56620 56675
= 56685 56686
* 305 305
* 148 56688
* 17 56689
+ 56690 5
+ 56691 1
+ 56690 8
= 56692 56693
all 56694
spec 23 56599 3859
spec 56695 56600 56696
spec 56687 5 56697
subst 56648 56650 56602 56684 56698
refl 56643
law 56700
subst 56647 56642 56602 56699 56701
+ 56623 1
+ 48425 56685
= 56703 56704
* 17 48190
+ 56706 5
+ 56707 1
+ 56706 8
= 56708 56709
all 56710
spec 23 48517 3859
spec 56711 56612 56712
spec 56705 5 56713
subst 56641 56643 56603 56702 56714
refl 56636
law 56716
subst 56640 56635 56603 56715 56717
+ 56624 1
+ 56617 56703
= 56719 56720
* 17 1074
+ 56722 5
+ 56723 1
+ 56722 8
= 56724 56725
all 56726
spec 23 56596 3859
spec 56727 56613 56728
spec 56721 5 56729
subst 56634 56636 56604 56718 56730
refl 56629
law 56732
subst 56633 56628 56604 56731 56733
+ 56625 1
+ 3561 56719
= 56735 56736
spec 17946 56614 17947
spec 56737 5 56738
subst 56627 56629 56605 56734 56739
= 56609 42
= 56608 1
+ 48517 17
+ 64 56743
* 56744 45971
+ 48425 133
+ 3561 56746
* 56747 52301
= 56748 1
+ 64 56596
+ 56750 56613
+ 3561 56617
+ 56752 1
+ 3561 56639
= 56753 56754
spec 17946 56596 17947
spec 56755 56613 56756
* 64 45971
* 56743 45971
+ 56758 56759
* 3561 52301
* 56746 52301
+ 56761 56762
= 56763 1
+ 56750 56759
+ 56752 56762
= 56766 56753
= 56762 1
+ 48517 56599
+ 56769 56600
+ 48425 56620
+ 56771 1
+ 48425 56653
= 56772 56773
spec 56711 56599 56712
spec 56774 56600 56775
* 48517 45971
* 17 45971
+ 56777 56778
* 48425 52301
* 133 52301
+ 56780 56781
= 56782 1
+ 56769 56778
+ 56771 56781
= 56785 56772
= 56781 1
+ 31174 1741
+ 31215 47897
= 56789 56668
refl 56788
law 56791
subst 56790 31174 17 47961 56792
* 133 421
+ 31215 726
= 56794 56795
* 148 8
+ 1504 1506
= 56797 56798
all 56799
spec 74 17 3859
spec 56800 51 56801
spec 56796 133 56802
subst 56787 56788 56600 56793 56803
refl 56784
law 56805
subst 56786 56778 56600 56804 56806
+ 1 56781
= 56782 56808
= 56780 1
* 48517 51
* 48517 133
+ 56811 56812
* 48425 51
* 48425 148
+ 56814 56815
= 56816 1
+ 48517 56812
+ 48425 56815
= 56819 56646
= 56815 1
* 1741 133
* 1 56822
* 47897 148
* 5 56824
= 56825 59
spec 48584 133 48585
refl 56823
law 56828
subst 56826 56822 56598 56827 56829
* 48425 1
* 5 48582
= 56831 56832
spec 85 1741 37390
spec 56833 133 56834
subst 56821 56823 56599 56830 56835
refl 56818
law 56837
subst 56820 56812 56599 56836 56838
+ 1 56815
= 56816 56840
spec 53 48517 3859
refl 56813
law 56843
subst 56841 56811 48517 56842 56844
subst 56817 56818 56769 56839 56845
* 48425 421
+ 56814 56831
= 56847 56848
* 56706 8
* 56706 5
* 56706 1
+ 56851 56852
= 56850 56853
all 56854
spec 74 48517 3859
spec 56855 51 56856
spec 56849 133 56857
subst 56810 56813 56769 56846 56858
refl 56779
law 56860
subst 56809 56777 56769 56859 56861
subst 56783 56784 56770 56807 56862
* 56746 1
+ 56831 726
= 56864 56865
* 56707 1
+ 56852 59
= 56867 56868
all 56869
spec 80 48517 3859
spec 56870 17 56871
spec 56866 45971 56872
subst 56768 56779 56770 56863 56873
subst 56768 56770 56613 56776 56874
refl 56765
law 56876
subst 56767 56759 56613 56875 56877
+ 1 56762
= 56763 56879
= 56761 1
* 64 51
* 64 133
+ 56882 56883
* 3561 51
* 3561 148
+ 56885 56886
= 56887 1
+ 64 56883
+ 3561 56886
= 56890 56632
* 3561 1
* 5 70
= 56892 56893
spec 85 5 37390
spec 56894 133 56895
refl 56889
law 56897
subst 56891 56883 56596 56896 56898
+ 1 56886
= 56887 56900
spec 53 64 3859
refl 56884
law 56903
subst 56901 56882 64 56902 56904
subst 56888 56889 56750 56899 56905
* 3561 421
+ 56885 56892
= 56907 56908
* 1741 8
* 1741 5
+ 56911 48554
= 56910 56912
all 56913
spec 74 64 3859
spec 56914 51 56915
spec 56909 133 56916
subst 56881 56884 56750 56906 56917
refl 56760
law 56919
subst 56880 56758 56750 56918 56920
subst 56764 56765 56751 56878 56921
* 56747 1
+ 56892 56864
= 56923 56924
* 17942 1
+ 48554 59
= 56926 56927
all 56928
spec 80 64 3859
spec 56929 56743 56930
spec 56925 45971 56931
subst 56749 56760 56751 56922 56932
subst 56749 56751 56615 56757 56933
* 56744 326
* 56747 303
= 56936 56923
refl 56935
law 56938
subst 56937 326 45971 52345 56939
* 1 303
= 56608 56941
= 56607 1
+ 64 48517
+ 56944 17
+ 3561 48425
+ 56946 1
+ 3561 56646
= 56947 56948
spec 17946 48517 17947
spec 56949 17 56950
= 56607 17829
= 56606 1
* 1 56656
* 5 25
+ 3561 59
= 56955 56956
spec 73 5 56064
spec 56957 1741 56958
= 56606 59
= 1601 1
= 1601 42
refl 870
law 56963
subst 56962 780 1741 48526 56964
subst 56961 17942 56656 56671 56965
refl 873
law 56967
subst 56960 870 56656 56966 56968
subst 56953 56954 56944 56959 56969
refl 874
law 56971
subst 56952 873 56944 56970 56972
subst 56943 56945 56744 56951 56973
refl 875
law 56975
subst 56942 874 56744 56974 56976
subst 56742 56935 56745 56940 56977
subst 56742 56745 56615 56934 56978
refl 876
law 56980
subst 56741 875 56615 56979 56981
subst 56611 56616 56605 56740 56982
subst 56610 876 56605 56983 56981
+ 56599 56656
+ 48517 56985
+ 56596 56986
+ 64 56987
+ 17 56988
+ 17 47897
+ 56620 56990
+ 48425 56991
+ 56617 56992
+ 3561 56993
+ 133 56994
= 56995 1
+ 17 56987
+ 64 56997
+ 133 56993
+ 3561 56999
= 57000 56632
= 56999 1
+ 17 56986
+ 56596 57003
+ 133 56992
+ 56617 57005
= 57006 56639
= 57005 1
+ 17 56985
+ 48517 57009
+ 133 56991
+ 48425 57011
= 57012 56646
= 57011 1
+ 56599 56657
+ 133 56990
+ 56620 57016
= 57017 56653
refl 57015
law 57019
subst 57018 56657 56601 56662 57020
+ 133 56653
+ 56620 134
= 57022 57023
spec 52819 56599 52820
spec 57024 56656 57025
subst 57014 57015 56602 57021 57026
refl 57010
law 57028
subst 57013 57009 56602 57027 57029
+ 133 56646
+ 48425 134
= 57031 57032
spec 52819 48517 52820
spec 57033 56985 57034
subst 57008 57010 56603 57030 57035
refl 57004
law 57037
subst 57007 57003 56603 57036 57038
+ 133 56639
+ 56617 134
= 57040 57041
spec 52819 56596 52820
spec 57042 56986 57043
subst 57002 57004 56604 57039 57044
refl 56998
law 57046
subst 57001 56997 56604 57045 57047
+ 133 56632
+ 3561 134
= 57049 57050
spec 52819 64 52820
spec 57051 56987 57052
subst 56996 56998 56605 57048 57053
= 56594 134
= 56593 1
+ 1 583
+ 51 57057
* 57058 56656
+ 5 37750
+ 51 57060
* 57061 56990
= 57062 1
+ 56596 56769
+ 64 57064
+ 56656 57065
+ 56617 56771
+ 3561 57067
+ 56990 57068
= 57069 1
+ 56599 1741
+ 48517 57071
+ 56596 57072
+ 64 57073
+ 5 57074
+ 56620 47897
+ 48425 57076
+ 56617 57077
+ 3561 57078
+ 17 57079
= 57080 1
+ 5 57073
+ 64 57082
+ 17 57078
+ 3561 57084
= 57085 56632
= 57084 1
+ 5 57072
+ 56596 57088
+ 17 57077
+ 56617 57090
= 57091 56639
= 57090 1
+ 5 57071
+ 48517 57094
+ 17 57076
+ 48425 57096
= 57097 56646
+ 17 56653
+ 56620 25
= 57099 57100
spec 56245 56599 56246
spec 57101 1741 57102
refl 57095
law 57104
subst 57098 57094 56985 57103 57105
+ 17 56646
+ 48425 25
= 57107 57108
spec 56245 48517 56246
spec 57109 57071 57110
subst 57093 57095 56986 57106 57111
refl 57089
law 57113
subst 57092 57088 56986 57112 57114
+ 17 56639
+ 56617 25
= 57116 57117
spec 56245 56596 56246
spec 57118 57072 57119
subst 57087 57089 56987 57115 57120
refl 57083
law 57122
subst 57086 57082 56987 57121 57123
+ 17 56632
= 57125 17940
spec 56245 64 56246
spec 57126 57073 57127
subst 57081 57083 56988 57124 57128
+ 1741 57065
+ 5 57130
+ 47897 57068
+ 17 57132
= 57133 25
= 57132 1
+ 1741 57064
+ 64 57136
+ 47897 57067
+ 3561 57138
= 57139 56632
= 57138 1
+ 1741 56769
+ 56596 57142
+ 47897 56771
+ 56617 57144
= 57145 56639
= 57144 1
+ 1741 56599
+ 48517 57148
+ 47897 56620
+ 48425 57150
= 57151 56646
spec 56669 56599 56670
refl 57149
law 57154
subst 57152 57148 57071 57153 57155
+ 47897 56646
+ 48425 56667
= 57157 57158
+ 48190 8
+ 48190 1
+ 5 57161
= 57160 57162
all 57163
spec 34 1741 3859
spec 57164 48517 57165
spec 57159 56599 57166
subst 57147 57149 57072 57156 57167
refl 57143
law 57169
subst 57146 57142 57072 57168 57170
+ 47897 56639
+ 56617 56667
= 57172 57173
spec 57164 56596 57165
spec 57174 56769 57175
subst 57141 57143 57073 57171 57176
refl 57137
law 57178
subst 57140 57136 57073 57177 57179
+ 47897 56632
+ 3561 56667
= 57181 57182
spec 57164 64 57165
spec 57183 57064 57184
subst 57135 57137 57074 57180 57185
refl 57131
law 57187
subst 57134 57130 57074 57186 57188
+ 56990 1
+ 17 56667
= 57190 57191
spec 55922 1741 55923
spec 57192 57065 57193
subst 57070 57131 57075 57189 57194
subst 57070 57075 56988 57129 57195
* 51 56656
* 57057 56656
+ 57197 57198
* 51 56990
* 57060 56990
+ 57200 57201
= 57202 1
+ 56656 57198
+ 56990 57201
= 57205 57190
= 57201 1
+ 56596 56599
+ 56944 57208
+ 56617 56620
+ 56946 57210
= 57211 1
+ 48517 57208
+ 64 57213
+ 48425 57210
+ 3561 57215
= 57216 56632
+ 48425 56639
+ 56617 56646
= 57218 57219
+ 56706 1
+ 5 57221
= 56709 57222
all 57223
spec 34 48517 3859
spec 57224 56596 57225
spec 57220 56599 57226
refl 57214
law 57228
subst 57217 57213 57064 57227 57229
spec 56949 57208 56950
subst 57212 57214 57065 57230 57231
* 583 56656
+ 56954 57233
* 5 56990
* 37750 56990
+ 57235 57236
= 57237 1
+ 56944 57233
+ 56946 57236
= 57240 56947
= 57236 1
* 583 5
* 583 1741
+ 57243 57244
* 37750 17
* 37750 47897
+ 57246 57247
= 57248 1
+ 56596 57244
+ 56617 57247
= 57251 56639
= 57247 1
* 133 1741
* 1 57254
* 148 47897
* 5 57256
= 57257 59
= 57256 1
* 780 133
* 1600 148
= 57261 34474
refl 57260
law 57263
subst 57262 780 1741 48526 57264
= 1 57261
* 148 726
= 48504 57267
spec 48451 17 48452
spec 57268 133 57269
subst 57266 57260 57254 57270 57264
subst 57259 57260 56822 57265 57271
subst 57259 56822 56598 56827 57272
refl 57255
law 57274
subst 57258 57254 56598 57273 57275
spec 48533 1741 48534
subst 57253 57255 56599 57276 57277
refl 57250
law 57279
subst 57252 57244 56599 57278 57280
+ 1 57247
= 57248 57282
= 57246 1
* 1 169
* 5 167
= 57286 59
refl 57285
law 57288
subst 57287 169 1307 48441 57289
spec 48533 5 48534
subst 57284 57285 56596 57290 57291
refl 57245
law 57293
subst 57283 57243 56596 57292 57294
subst 57249 57250 57208 57281 57295
* 37750 25
+ 57246 48531
= 57297 57298
* 1731 8
* 1731 5
+ 57301 37911
= 57300 57302
all 57303
spec 74 583 3859
spec 57304 5 57305
spec 57299 1741 57306
subst 57242 57245 57208 57296 57307
refl 57239
law 57309
subst 57241 57233 57208 57308 57310
+ 1 57236
= 57237 57312
refl 57234
law 57314
subst 57313 56954 56944 56959 57315
subst 57238 57239 57209 57311 57316
* 57060 1
+ 59 48531
= 57318 57319
spec 79 583 56089
spec 57320 56656 57321
subst 57207 57234 57209 57317 57322
subst 57207 57209 57065 57232 57323
refl 57204
law 57325
subst 57206 57198 57065 57324 57326
+ 1 57201
= 57202 57328
= 57200 1
* 51 1741
+ 458 57331
* 51 47897
+ 17856 57333
= 57334 1
+ 5 57331
+ 17 57333
= 57337 25
spec 56 1741 3859
refl 57336
law 57340
subst 57338 57331 1741 57339 57341
+ 1 57333
= 57334 57343
refl 57332
law 57345
subst 57344 458 5 17963 57346
subst 57335 57336 56656 57342 57347
* 51 25
+ 17856 55
= 57349 57350
* 51 8
+ 458 55
= 57352 57353
all 57354
spec 74 51 3859
spec 57355 5 57356
spec 57351 1741 57357
subst 57330 57332 56656 57348 57358
refl 57199
law 57360
subst 57329 57197 56656 57359 57361
subst 57203 57204 57066 57327 57362
* 57061 1
+ 55 57318
= 57364 57365
spec 17868 57057 17869
spec 57366 56656 57367
subst 57063 57199 57066 57363 57368
subst 57063 57066 56988 57196 57369
* 57058 870
* 57061 1601
= 57372 57364
refl 57371
law 57374
subst 57373 870 56656 56966 57375
* 1 1601
= 56593 57377
= 665 1
+ 57057 51
+ 57060 51
= 57381 1
+ 51 583
+ 1 57383
+ 5 421
+ 51 8
= 57385 57386
spec 34 1 3859
spec 33 51 57388
spec 57387 583 57389
+ 583 51
+ 1 57391
+ 37750 51
+ 5 57393
= 57394 8
+ 37750 1
+ 1 37750
= 57396 57397
spec 15 583 3859
spec 57398 51 57399
refl 57392
law 57401
subst 57395 57391 57383 57400 57402
+ 57060 1
+ 5 57396
= 57404 57405
spec 22 583 31771
spec 57406 51 57407
subst 57382 57392 57384 57403 57408
subst 57382 57384 57058 57390 57409
s 57057
= 1 57381
+ 57057 0
s 57413
+ 57060 0
s 57415
= 57416 214
add0 57057
law 57418
refl 57414
law 57420
subst 57417 57413 57057 57419 57421
addS 57057 0
law 57423
subst 57382 57414 57411 57422 57424
refl 57380
law 57426
subst 57412 57380 57411 57425 57427
= 665 214
= 311 1
* 45971 1
* 52301 5
= 57432 1
+ 55 726
+ 458 1504
= 57435 1
+ 1 726
+ 5 1504
= 57438 8
refl 57437
law 57440
subst 57439 726 583 34477 57441
+ 1 1504
= 57435 57443
refl 57434
law 57445
subst 57444 55 1 41163 57446
subst 57436 57437 57057 57442 57447
spec 52321 1 52322
subst 57433 57434 57057 57448 57449
= 311 64
refl 331
law 57452
subst 57451 326 45971 52345 57453
subst 57430 57431 57057 57450 57454
refl 869
law 57456
subst 57429 331 57057 57455 57457
subst 57379 57411 57380 57428 57458
subst 57379 57380 57058 57410 57459
refl 871
law 57461
subst 57378 869 57058 57460 57462
subst 57056 57371 57059 57376 57463
subst 57056 57059 56988 57370 57464
refl 872
law 57466
subst 57055 871 56988 57465 57467
subst 56595 56989 56605 57054 57468
subst 56595 56605 876 56984 57469
gen 57470
gen 57471
gen 57472
gen 57473
mp 881 56592 57474
intro 57475
imp 850 55436
all 57477
imp 57478 89
all 57479
imp 57480 89
imp 225 57481
all 57482
spec 57482 1 3859
mp 107 57484 18104
intro 57485
imp 343 55436
all 57487
imp 57488 89
all 57489
imp 57490 89
imp 299 57491
imp 57482 57492
all 57493
= 7 0
imp 57495 89
all 57496
imp 57497 89
imp 57498 859
all 57499
imp 57500 89
all 57501
imp 57502 89
imp 112 57503
ind 57482
s 17816
* 57506 1
* 359 0
s 57508
= 57507 57509
imp 57510 89
all 57511
imp 57512 89
imp 57498 57513
all 57514
spec 57501 0 3859
spec 202 1 3859
imp 112 207
imp 598 57518
spec 48775 0 48776
spec 57519 1 57520
mp 57498 57521 3859
mp 112 57522 41241
mp 201 57517 57523
intro 57524
dne 57525
intro 57526
gen 57527
mp 57515 57516 57528
intro 57529
intro 57530
mp 57504 57505 57531
mp 299 45908 3859
mp 225 3859 57533
* 54974 17
s 57535
= 55446 57536
imp 57537 89
all 57538
imp 57539 89
imp 29521 57540
all 57541
imp 57542 89
all 57543
imp 57544 89
* 811 5
= 57546 55615
imp 57547 89
all 57548
imp 57549 89
imp 57550 89
all 57551
* 925 5
= 57553 55627
imp 57554 89
all 57555
imp 57556 89
imp 57557 89
all 57558
imp 57559 89
imp 1568 57560
imp 34495 57561
imp 54972 57562
imp 1882 57563
imp 49639 48282
imp 425 57565
all 57566
* 1002 5
s 55653
= 57568 57569
imp 57570 89
all 57571
imp 57572 89
imp 57573 89
all 57574
imp 57575 89
imp 299 57576
imp 4387 57577
imp 57567 57578
imp 3145 57579
all 57580
imp 795 3767
imp 425 57582
all 57583
* 1034 5
* 2001 1
s 57586
= 57585 57587
imp 57588 89
all 57589
imp 57590 89
imp 57591 89
all 57592
imp 57593 89
imp 299 57594
imp 806 57595
imp 57584 57596
imp 3096 57597
all 57598
all 57599
spec 827 133 3859
spec 57600 17 57601
spec 57581 17 57602
spec 57564 5 57603
mp 791 57604 3859
mp 802 57605 3859
spec 107 17 3859
mp 31244 57606 57607
mp 1056 57608 3859
* 55742 17
s 57610
= 55770 57611
imp 57612 89
all 57613
imp 57614 89
imp 51734 57615
all 57616
imp 57617 89
all 57618
imp 57619 89
= 7 474
imp 57621 89
all 57622
imp 57623 89
* 55200 1
* 55228 17
s 57626
= 57625 57627
imp 57628 89
all 57629
imp 57630 89
imp 57624 57631
all 57632
imp 57633 89
all 57634
imp 57635 89
* 148 57611
+ 57637 17
* 55742 57638
s 57639
= 55770 57640
imp 57641 89
all 57642
imp 57643 89
imp 51734 57644
all 57645
* 17 55615
+ 57647 1
spec 57634 57648 3859
* 1034 1
= 57650 5
imp 57651 89
all 57652
imp 57653 89
s 55843
* 55500 57655
* 133 57655
+ 57657 5
* 54974 57658
s 57659
= 1 57640
* 55742 1
s 57662
* 148 57663
+ 57664 1
* 55742 57665
s 57666
* 55744 57663
= 57667 57668
* 55228 1
s 57670
* 5 57671
+ 57672 1
* 55228 57673
s 57674
* 55228 5
s 57676
* 57677 57671
= 57675 57678
all 57679
spec 838 54974 3859
spec 57680 133 57681
spec 57669 5 57682
refl 57660
law 57684
subst 57661 57660 57656 57683 57685
imp 17807 89
* 55744 57611
= 55770 57688
imp 57689 89
all 57690
imp 57691 89
* 55228 305
s 57693
= 57650 57694
imp 57695 89
all 57696
imp 57697 89
* 57694 5
= 57650 57699
imp 57700 89
all 57701
imp 57702 89
imp 57698 57703
= 55696 17
imp 57705 89
all 57706
imp 57707 89
= 55696 69
imp 57709 89
all 57710
imp 57711 89
imp 57708 57712
all 57713
* 214 473
s 57715
spec 737 57716 3859
spec 57714 55500 57717
spec 57704 57655 57718
= 57625 57694
imp 57720 89
all 57721
imp 57722 89
imp 3380 57723
spec 57724 1 3859
spec 231 1 3859
spec 230 148 57726
spec 739 148 48761
mp 51734 57728 3859
mp 34909 57727 57729
mp 57687 57730 3859
mp 1609 57725 57731
mp 55774 57719 57732
mp 57692 3859 57733
intro 57734
* 55228 133
s 57736
* 57694 57737
= 57625 57738
imp 57739 89
all 57740
imp 57741 89
subst 1331 1 148 3859 35036
* 474 536
s 57744
* 57745 1
= 57746 5
imp 57747 89
all 57748
imp 57749 89
* 57655 55500
= 1 57688
* 55744 1
* 1 55744
= 57753 57754
spec 66 55500 3859
spec 57755 57655 57756
refl 57656
law 57758
subst 57752 57656 57751 57757 57759
* 54318 1
= 57761 57611
imp 57762 89
all 57763
imp 57764 89
= 57746 57737
imp 57766 89
all 57767
imp 57768 89
* 57737 5
= 57746 57770
imp 57771 89
all 57772
imp 57773 89
imp 57769 57774
* 1271 1039
s 57776
* 57777 1
= 57778 17
imp 57779 89
all 57780
imp 57781 89
= 57778 69
imp 57783 89
all 57784
imp 57785 89
imp 57782 57786
all 57787
spec 737 54289 3859
spec 57788 57655 57789
spec 57775 55500 57790
* 54289 17
= 57792 57655
spec 57763 17 3859
mp 57793 57794 3859
intro 57795
mp 57765 57791 57796
subst 57750 57751 57656 57760 57797
subst 57742 148 1 57743 57798
mp 57692 3859 57799
intro 57800
mp 57687 57735 57801
intro 57802
dne 57803
subst 57654 57656 57660 57686 57804
intro 57805
gen 57806
mp 57646 57649 57807
intro 57808
mp 57636 3859 57809
intro 57810
gen 57811
mp 57549 3859 57812
intro 57813
dne 57814
mp 57620 3859 57815
intro 57816
gen 57817
mp 57552 57609 57818
intro 57819
dne 57820
mp 57545 3859 57821
intro 57822
gen 57823
mp 57480 57534 57824
intro 57825
dne 57826
intro 57827
intro 57828
gen 57829
mp 57494 57532 57830
mp 57483 57486 57831
intro 57832
intro 57833
gen 57834
gen 57835
mp 868 57476 57836
intro 57837
* 17 52121
+ 57839 5
* 133 57840
s 57841
= 57842 1
* 17 17
* 5 57844
* 1 57845
+ 17812 3561
+ 57846 57847
+ 51 57848
* 17999 52121
= 1 57850
= 57850 1
+ 51 3561
+ 51 17812
* 57853 57854
+ 51 1741
* 57856 52155
= 57857 1
+ 57846 3561
+ 57854 57859
* 5 56598
+ 57861 1741
+ 52155 57862
= 57863 1
+ 17812 57859
+ 51 57865
+ 1307 57862
+ 51 57867
= 57868 421
+ 57861 1
+ 1307 57870
+ 57861 17827
= 57871 57872
+ 5 52159
= 17841 57874
all 57875
spec 34 17812 3859
spec 57876 57846 57877
spec 57873 3561 57878
refl 57866
law 57880
subst 57869 57865 57848 57879 57881
+ 52155 1
+ 51 17827
= 57883 57884
= 30151 57386
all 57886
spec 23 51 3859
spec 57887 17812 57888
spec 57885 57859 57889
subst 57864 57866 57849 57882 57890
* 51 57854
* 3561 57854
+ 57892 57893
* 51 52155
* 1741 52155
+ 57895 57896
= 57897 1
+ 57854 57893
+ 52155 57896
= 57900 57883
= 57896 1
+ 3561 57846
+ 1741 1
+ 1 1741
= 57904 57905
spec 15 3561 3859
spec 57906 57846 57907
* 3561 17812
+ 56885 57909
* 1741 51
* 1741 1307
+ 57911 57912
= 57913 1
+ 3561 57909
+ 1741 57912
= 57916 57904
= 57912 1
* 1 57844
* 5 57919
* 5 56597
* 17 57921
= 57922 1
* 64 57844
spec 56894 57844 56895
* 59 57844
* 69 56597
* 1 56597
= 57927 57928
refl 57926
law 57930
subst 57929 59 64 17983 57931
= 1 57927
spec 37813 1 37814
spec 84 57844 57934
subst 57933 57926 57920 57935 57931
subst 57923 57926 57924 57932 57936
subst 57923 57924 57846 57925 57937
* 17 17812
* 5 57939
* 133 1307
* 17 57941
= 57942 70
= 57941 1
* 17812 17
spec 48561 17 48562
* 70 17
* 169 133
= 57948 583
refl 57947
law 57950
subst 57949 70 17812 17912 57951
= 1 57948
spec 37812 17 48572
subst 57953 57947 57939 57954 57951
subst 57944 57947 57945 57952 57955
subst 57944 57945 57919 57946 57956
refl 57940
law 57958
subst 57943 57939 57919 57957 57959
spec 50544 17812 50545
subst 57918 57940 57920 57960 57961
subst 57918 57920 57846 57938 57962
refl 57915
law 57964
subst 57917 57909 57846 57963 57965
+ 1 57912
= 57913 57967
spec 53 3561 3859
refl 57910
law 57970
subst 57968 56885 3561 57969 57971
subst 57914 57915 57903 57966 57972
* 1741 421
+ 57911 48554
= 57974 57975
* 47897 8
+ 48427 48582
= 57977 57978
all 57979
spec 74 3561 3859
spec 57980 51 57981
spec 57976 17812 57982
subst 57902 57910 57903 57973 57983
subst 57902 57903 57859 57908 57984
refl 57899
law 57986
subst 57901 57893 57859 57985 57987
+ 1 57896
= 57897 57989
= 57895 1
* 51 17812
+ 35038 57992
* 51 1307
+ 35038 57994
= 57995 1
+ 51 57992
+ 51 57994
= 57998 421
spec 56 17812 3859
refl 57997
law 58001
subst 57999 57992 17812 58000 58002
+ 1 57994
= 57995 58004
refl 57993
law 58006
subst 58005 35038 51 35045 58007
subst 57996 57997 57854 58003 58008
* 51 421
+ 35038 55
= 58010 58011
spec 57355 51 57356
spec 58012 17812 58013
subst 57991 57993 57854 58009 58014
refl 57894
law 58016
subst 57990 57892 57854 58015 58017
subst 57898 57899 57860 57988 58018
* 57856 1
+ 55 48554
= 58020 58021
spec 17868 3561 17869
spec 58022 57854 58023
subst 57858 57894 57860 58019 58024
subst 57858 57860 57849 57891 58025
* 57853 829
* 57856 52121
= 58028 58020
= 52121 1
+ 17812 51
= 17827 17859
spec 15 17812 3859
spec 58032 51 58033
s 17812
= 1 52158
= 52158 1
+ 17812 0
s 58038
= 52175 214
add0 17812
law 58041
refl 58039
law 58043
subst 58040 58038 17812 58042 58044
addS 17812 0
law 58046
subst 58037 58039 58035 58045 58047
refl 58031
law 58049
subst 58036 58031 58035 58048 58050
= 52121 214
refl 829
law 58053
subst 58052 70 17812 17912 58054
subst 58030 58035 58031 58051 58055
subst 58030 58031 57854 58034 58056
refl 58027
law 58058
subst 58029 829 57854 58057 58059
* 1 52121
= 57850 58061
= 17999 1
+ 3561 51
spec 57906 51 57907
s 3561
+ 1741 51
= 1 58067
= 58067 1
+ 3561 0
s 58070
+ 1741 0
s 58072
= 58073 214
add0 3561
law 58075
refl 58071
law 58077
subst 58074 58070 3561 58076 58078
addS 3561 0
law 58080
subst 58069 58071 58066 58079 58081
refl 58064
law 58083
subst 58068 58064 58066 58082 58084
= 17999 214
refl 834
law 58087
subst 58086 69 3561 47929 58088
subst 58063 58066 58064 58085 58089
subst 58063 58064 57853 58065 58090
refl 835
law 58092
subst 58062 834 57853 58091 58093
subst 57852 58027 57855 58060 58094
subst 57852 57855 57849 58026 58095
subst 57851 835 57849 58096 58093
+ 57848 51
+ 1307 1741
+ 57861 58099
+ 58100 51
= 58101 1
+ 51 57847
+ 57846 58103
+ 57861 421
+ 51 57870
= 58105 58106
* 17 56619
+ 58108 8
+ 58108 1
+ 5 58110
= 58109 58111
all 58112
spec 34 57846 3859
spec 58113 51 58114
spec 58107 57847 58115
+ 57847 51
+ 57846 58117
+ 58099 51
+ 57861 58119
= 58120 57870
= 58119 1
+ 17812 57853
+ 1307 421
= 58124 57884
spec 57876 51 57877
spec 58125 3561 58126
+ 17812 58064
+ 1307 58067
= 58129 17827
refl 58128
law 58131
subst 58130 58064 57853 58065 58132
+ 58099 1
+ 1307 57904
= 58134 58135
spec 17843 3561 17844
spec 58136 51 58137
subst 58122 58128 58123 58133 58138
subst 58122 58123 58103 58127 58139
refl 58118
law 58141
subst 58121 58117 58103 58140 58142
+ 58100 1
+ 57861 58134
= 58144 58145
+ 58108 5
+ 58147 1
= 58148 58109
all 58149
spec 23 57846 3859
spec 58150 57847 58151
spec 58146 51 58152
subst 58102 58118 58104 58143 58153
subst 58102 58104 57849 58116 58154
s 57848
= 1 58101
+ 57848 0
s 58158
+ 58100 0
s 58160
= 58161 214
add0 57848
law 58163
refl 58159
law 58165
subst 58162 58158 57848 58164 58166
addS 57848 0
law 58168
subst 58102 58159 58156 58167 58169
refl 58098
law 58171
subst 58157 58098 58156 58170 58172
= 57842 214
= 57841 1
* 1 3561
+ 58176 5
+ 1 58177
* 17 58178
* 5 1741
+ 58180 17
+ 5 58181
* 133 58182
= 58183 1
* 17 58177
+ 70 58185
* 133 58181
+ 169 58187
= 58188 1
+ 17812 58185
+ 1307 58187
= 58191 17827
= 58187 1
* 17 58176
+ 58194 69
* 133 58180
+ 58196 780
= 58197 1
+ 57846 69
+ 57861 780
= 58200 57870
refl 58199
law 58202
subst 58201 69 3561 47929 58203
+ 1 780
= 58197 58205
= 58196 1
* 17 3561
* 1 58208
* 5 57254
= 58210 59
= 57254 1
* 3561 17
spec 50544 17 50545
* 69 17
= 57260 583
refl 58215
law 58217
subst 58216 69 3561 47929 58218
= 1 57260
spec 50554 17 50555
subst 58220 58215 58208 58221 58218
subst 58212 58215 58213 58219 58222
subst 58212 58213 57845 58214 58223
refl 58209
law 58225
subst 58211 58208 57845 58224 58226
* 17812 3561
spec 48561 3561 48562
* 70 3561
* 169 1741
= 58231 48517
refl 58230
law 58233
subst 58232 70 17812 17912 58234
= 1 58231
spec 37812 3561 48572
subst 58236 58230 58194 58237 58234
subst 58207 58230 58228 58235 58238
subst 58207 58228 58209 58229 58239
subst 58207 58209 57846 58227 58240
refl 58195
law 58242
subst 58206 58194 57846 58241 58243
subst 58198 58199 57859 58204 58244
+ 58180 1
* 133 58246
+ 58196 726
= 58247 58248
spec 56800 58176 56801
spec 58249 5 58250
subst 58193 58195 57859 58245 58251
refl 58190
law 58253
subst 58192 58185 57859 58252 58254
+ 1 58187
= 58188 58256
refl 58186
law 58258
subst 58257 70 17812 17912 58259
subst 58189 58190 57865 58255 58260
spec 56800 1 56801
spec 56027 58177 58262
subst 58184 58186 57865 58261 58263
subst 58184 57865 57848 57879 58264
= 57841 726
= 57840 1
+ 58177 1
+ 58181 5
= 58269 1
+ 58176 13
+ 58180 8
+ 5 58246
= 58272 58273
* 17 47897
+ 58275 8
+ 58275 1
+ 5 58277
= 58276 58278
all 58279
spec 34 58176 3859
spec 58280 1 58281
spec 58274 5 58282
+ 58176 8
+ 58180 18
= 58285 58246
refl 58284
law 58287
subst 58286 8 13 31728 58288
+ 58181 1
+ 58180 25
= 58290 58291
+ 58275 5
+ 58293 1
= 58294 58276
all 58295
spec 23 58176 3859
spec 58296 5 58297
spec 58292 1 58298
subst 58270 58284 58271 58289 58299
subst 58270 58271 58178 58283 58300
= 57840 13
= 57839 1
* 5 57854
* 17 52155
= 58305 1
+ 5 58176
spec 17956 58176 17957
* 5 17812
+ 31164 58309
* 17 1307
+ 31174 58311
= 58312 1
+ 5 58309
+ 17 58311
= 58315 25
= 58311 1
* 64 17
spec 56894 17 56895
* 59 17
* 69 133
= 58321 583
refl 58320
law 58323
subst 58322 59 64 17983 58324
= 1 58321
spec 84 17 57934
subst 58326 58320 58309 58327 58324
subst 58317 58320 58318 58325 58328
subst 58317 58318 58176 58319 58329
refl 58314
law 58331
subst 58316 58309 58176 58330 58332
+ 1 58311
= 58312 58334
refl 58310
law 58336
subst 58335 31164 5 52554 58337
subst 58313 58314 58307 58333 58338
spec 56043 17812 56044
subst 58306 58310 58307 58339 58340
subst 58306 58307 58177 58308 58341
= 57839 70
refl 830
law 58344
subst 58343 829 57854 58057 58345
subst 58303 58304 58177 58342 58346
refl 831
law 58348
subst 58302 830 58177 58347 58349
subst 58267 58268 58178 58301 58350
refl 832
law 58352
subst 58266 831 58178 58351 58353
subst 58175 58179 57848 58265 58354
refl 833
law 58356
subst 58174 832 57848 58355 58357
subst 57843 58156 58098 58173 58358
subst 57843 58098 57849 58155 58359
subst 57843 57849 835 58097 58360
gen 58361
gen 58362
gen 58363
mp 839 57838 58364
intro 58365
* 2968 5
* 54289 1
s 58368
= 58367 58369
imp 58370 89
all 58371
imp 58372 89
imp 58373 89
all 58374
imp 58375 89
= 58 305
imp 58377 89
all 58378
spec 54971 214 3859
spec 431 1 3859
mp 431 58380 58381
= 134 148
imp 58383 89
all 58384
imp 58385 89
spec 48768 133 48777
+ 214 5
= 58388 17
spec 848 5 3859
+ 6 17
= 58391 1
+ 51 13
+ 189 5
= 1 58394
= 58394 1
+ 45926 5
= 58397 1
+ 51 18
= 58399 421
refl 57386
law 58401
subst 58400 8 13 31728 58402
+ 51 25
= 45931 58404
spec 57887 5 57888
spec 58405 1 58406
subst 58398 57386 58393 58403 58407
= 58394 13
= 189 1
spec 17956 51 17957
= 1 52787
= 52787 1
= 52791 214
refl 17885
law 58415
subst 58414 17884 5 50333 58416
addS 5 0
law 58418
subst 58413 17885 6 58417 58419
refl 17879
law 58421
subst 58412 17879 6 58420 58422
subst 58410 17879 17851 58411 58423
refl 7
law 58425
subst 58409 6 17851 58424 58426
subst 58396 30151 58393 58408 58427
subst 58395 7 58393 58428 58426
+ 421 5
spec 57887 1 57888
spec 57886 5 58431
= 58391 42
refl 58388
law 58434
subst 58433 214 421 17898 58435
subst 58392 58430 58393 58432 58436
subst 58392 58393 7 58429 58437
subst 58392 7 17 3859 58438
mp 58389 58390 58439
intro 58440
mp 850 58387 58441
mp 58386 58442 3859
mp 1568 58382 58443
* 41269 5
s 57761
= 58445 58446
imp 58447 89
all 58448
imp 58449 89
imp 58450 89
all 58451
imp 58452 89
* 2968 1
* 2967 2967
* 2967 58455
s 58456
= 58454 58457
imp 58458 89
all 58459
= 421 2967
imp 58461 89
all 58462
imp 58463 89
spec 778 807 3859
= 421 311
imp 58466 89
all 58467
imp 58468 89
imp 425 58469
imp 49598 58470
spec 656 189 3859
spec 58471 305 58472
mp 49594 58473 55593
mp 3145 58474 3859
mp 58464 58465 58475
* 2843 5
s 57746
= 58477 58478
imp 58479 89
all 58480
imp 58481 89
imp 58482 89
all 58483
imp 58484 89
* 303 41268
* 29406 58486
+ 58487 5
* 41269 58488
= 58489 58446
imp 58490 89
all 58491
imp 58492 89
* 326 2967
* 16206 58494
+ 58495 1
spec 58483 58496 3859
* 2968 58496
* 54289 58495
s 58499
= 58498 58500
spec 58491 58495 3859
= 58489 1
* 2968 58495
+ 58504 58454
* 41269 58487
+ 58506 58445
= 58507 1
+ 58504 58457
* 41268 41268
* 41268 58510
s 58511
+ 58506 58512
= 58513 1
* 924 58495
s 58515
+ 58504 58516
* 54218 58487
s 58518
+ 58506 58519
= 58520 1
+ 2968 924
* 58522 58495
s 58523
+ 41269 54218
* 58525 58487
s 58526
* 1 58487
s 58528
= 58527 58529
= 1 54318
= 54318 1
+ 326 189
* 58533 473
s 58534
+ 303 326
* 58536 479
s 58537
= 58538 1
+ 2967 924
s 58540
= 1 58525
+ 41269 1
+ 41268 1
s 58544
= 58543 58545
spec 11 2967 3859
spec 58546 924 58547
refl 58522
law 58549
subst 58542 58522 58541 58548 58550
= 58538 214
* 58536 1
+ 314 331
= 58553 58554
+ 306 5
* 58556 1
+ 29585 59
= 58557 58558
all 58559
spec 80 326 3859
spec 58560 189 58561
spec 58555 473 58562
refl 58535
law 58564
subst 58552 58534 58540 58563 58565
subst 58539 58541 58522 58551 58566
s 50424
= 54318 58568
+ 326 17
s 58570
= 1 58536
addS 326 17
law 58573
refl 58533
law 58575
subst 58572 58533 58571 58574 58576
= 306 214
+ 303 133
= 1 58579
refl 58570
law 58581
subst 58580 58570 148 3859 58582
refl 303
law 58584
subst 58578 148 58570 58583 58585
subst 56175 58571 58533 58577 58586
refl 54289
law 58588
subst 58569 303 58533 58587 58589
subst 58532 58535 58522 58567 58590
subst 58531 54289 58522 58591 58589
refl 58524
law 58593
subst 58530 58522 54289 58592 58594
+ 58504 58515
s 58596
+ 58506 58518
s 58598
= 58599 214
= 1 58526
* 58525 1
* 41269 1
* 54218 1
+ 58603 58604
= 58602 58605
+ 2843 5
* 58607 1
* 2843 1
+ 58609 59
= 58608 58610
all 58611
spec 80 2968 3859
spec 58612 924 58613
spec 58606 58495 58614
refl 58523
law 58616
subst 58601 58523 58596 58615 58617
refl 58597
law 58619
subst 58600 58596 58523 58618 58620
addS 58504 58515
law 58622
subst 58521 58597 58524 58621 58623
subst 58521 58524 58500 58595 58624
+ 58506 214
= 58513 58626
= 1 58518
= 58518 1
* 189 16206
* 473 58494
* 58630 58631
* 479 58486
* 1 58633
= 58634 58511
* 326 29406
= 1 58636
= 58636 1
* 326 49658
* 326 17
* 303 58640
= 58641 314
refl 58639
law 58643
subst 58642 49658 473 3859 58644
+ 58180 1307
+ 3561 58646
+ 5 58647
= 1 58641
= 58641 1
+ 5 3561
* 45971 58651
* 52301 56600
= 58653 1
+ 58651 58646
+ 56600 1
+ 17 57904
= 58656 58657
spec 55922 3561 55923
spec 58658 58646 58659
* 51 58651
* 133 58651
+ 58661 58662
* 51 56600
* 148 56600
+ 58664 58665
= 58666 1
+ 58651 58662
+ 56600 58665
= 58669 58656
= 58665 1
+ 1307 58180
spec 52161 58180 52162
* 133 3561
+ 169 58674
* 148 1741
+ 167 58676
= 58677 1
+ 1307 58674
+ 1736 58676
= 58680 52159
= 58676 1
* 5 780
* 17 1600
= 58684 70
refl 58683
law 58686
subst 58685 780 1741 48526 58687
* 1307 17
spec 48436 17 48437
* 169 17
* 167 133
= 58692 583
refl 58691
law 58694
subst 58693 169 1307 48441 58695
= 1 58692
spec 48447 17 48453
subst 58697 58691 58674 58698 58695
subst 58682 58691 58689 58696 58699
subst 58682 58689 58683 58690 58700
subst 58682 58683 58180 58688 58701
refl 58679
law 58703
subst 58681 58674 58180 58702 58704
+ 1 58676
= 58677 58706
refl 58675
law 58708
subst 58707 169 1307 48441 58709
subst 58678 58679 58672 58705 58710
* 148 25
+ 167 1506
= 58712 58713
* 305 8
+ 1471 1473
= 58715 58716
all 58717
spec 74 133 3859
spec 58718 5 58719
spec 58714 3561 58720
subst 58671 58675 58672 58711 58721
subst 58671 58672 58646 58673 58722
refl 58668
law 58724
subst 58670 58662 58646 58723 58725
+ 1 58665
= 58666 58727
= 58664 1
* 51 3561
+ 458 58730
+ 17856 57331
= 58732 1
+ 5 58730
+ 17 57331
= 58735 25
spec 56 3561 3859
refl 58734
law 58738
subst 58736 58730 3561 58737 58739
+ 1 57331
= 58732 58741
refl 58731
law 58743
subst 58742 458 5 17963 58744
subst 58733 58734 58651 58740 58745
spec 57351 3561 57357
subst 58729 58731 58651 58746 58747
refl 58663
law 58749
subst 58728 58661 58651 58748 58750
subst 58667 58668 58655 58726 58751
spec 52321 58651 52322
subst 58654 58663 58655 58752 58753
subst 58654 58655 58648 58660 58754
* 45971 49658
* 52301 58640
= 58757 52319
= 58640 1
* 45926 5
* 45971 17
= 58761 1
+ 458 69
+ 17856 780
= 58764 1
+ 5 69
+ 17 780
= 58767 25
refl 58766
law 58769
subst 58768 69 3561 47929 58770
= 58764 58205
refl 58763
law 58773
subst 58772 458 5 17963 58774
subst 58765 58766 58651 58771 58775
= 57431 57434
spec 17868 17 17869
spec 58777 5 58778
subst 58762 58763 58651 58776 58779
= 58640 17812
refl 49658
law 58782
subst 58781 189 45926 52802 58783
subst 58759 58760 58651 58780 58784
refl 58756
law 58786
subst 58758 49658 58651 58785 58787
* 1 58640
= 58641 58789
subst 58790 326 45971 52345 58644
subst 58650 58756 58652 58788 58791
subst 58650 58652 58648 58755 58792
subst 58649 58639 58648 58793 58644
* 45926 52297
+ 17 1736
* 45971 58796
= 58797 1
+ 3561 58180
+ 52297 58799
+ 1741 58275
+ 58796 58801
= 58802 1
+ 1307 58799
+ 5 58804
+ 1736 58801
+ 17 58806
= 58807 25
= 58806 1
+ 3561 58672
+ 1736 58275
+ 1741 58811
= 58812 57904
refl 58810
law 58814
subst 58813 58672 58646 58673 58815
+ 1736 57904
+ 1741 52159
= 58817 58818
+ 1074 8
+ 1074 1
+ 5 58821
= 58820 58822
all 58823
spec 34 1307 3859
spec 58824 3561 58825
spec 58819 58180 58826
subst 58809 58810 58647 58816 58827
refl 58805
law 58829
subst 58808 58804 58647 58828 58830
+ 58796 1
+ 17 52159
= 58832 58833
spec 55922 1307 55923
spec 58834 58799 58835
subst 58803 58805 58648 58831 58836
* 51 52297
* 17 52297
+ 58838 58839
* 51 58796
* 133 58796
+ 58841 58842
= 58843 1
+ 52297 58839
+ 58796 58842
= 58846 58832
= 58842 1
+ 69 58311
* 133 1736
+ 780 58850
= 58851 1
+ 3561 58311
+ 1741 58850
= 58854 57904
= 58850 1
* 3561 133
spec 50544 133 50545
* 780 148
= 58859 34474
refl 58321
law 58861
subst 58860 69 3561 47929 58862
= 1 58859
spec 50554 133 50555
subst 58864 58321 58311 58865 58862
subst 58856 58321 58857 58863 58866
subst 58856 58857 58180 58858 58867
refl 58853
law 58869
subst 58855 58311 58180 58868 58870
+ 1 58850
= 58851 58872
refl 58849
law 58874
subst 58873 69 3561 47929 58875
subst 58852 58853 58799 58871 58876
* 133 25
+ 780 726
= 58878 58879
spec 56800 5 56801
spec 58880 1307 58881
subst 58848 58849 58799 58877 58882
refl 58845
law 58884
subst 58847 58839 58799 58883 58885
+ 1 58842
= 58843 58887
= 58841 1
+ 458 57994
* 51 1736
+ 17856 58891
= 58892 1
+ 5 57994
+ 17 58891
= 58895 25
spec 56 1307 3859
refl 58894
law 58898
subst 58896 57994 1307 58897 58899
+ 1 58891
= 58892 58901
refl 58890
law 58903
subst 58902 458 5 17963 58904
subst 58893 58894 52297 58900 58905
spec 57351 1307 57357
subst 58889 58890 52297 58906 58907
refl 58840
law 58909
subst 58888 58838 52297 58908 58910
subst 58844 58845 58800 58886 58911
spec 58777 52297 58778
subst 58798 58840 58800 58912 58913
subst 58798 58800 58648 58837 58914
* 45926 16206
* 45971 29406
= 58917 57431
refl 58916
law 58919
subst 58918 16206 52297 52349 58920
* 1 29406
= 58636 58922
refl 58630
law 58924
subst 58923 189 45926 52802 58925
subst 58638 58916 58795 58921 58926
subst 58638 58795 58648 58915 58927
subst 58638 58648 58639 58794 58928
subst 58638 58639 2967 58645 58929
subst 58637 58630 2967 58930 58925
* 41268 1
= 58932 58511
= 1 58633
= 58633 1
* 473 326
* 58936 2967
* 479 303
* 58938 41268
* 1 41268
= 58939 58940
spec 50425 326 50426
refl 58937
law 58943
subst 58941 58936 2967 58942 58944
= 1 58939
* 58938 1
* 479 314
= 58947 58948
spec 50448 326 50449
spec 58949 2967 58950
subst 58946 58937 58631 58951 58944
subst 58935 58937 58455 58945 58952
refl 58631
law 58954
subst 58934 58631 58455 58953 58955
refl 58456
law 58957
subst 58933 58455 58631 58956 58958
subst 58635 2967 58630 58931 58959
* 29406 1
* 54218 58961
* 58636 48881
= 58962 58963
* 54248 59
* 311 49023
= 58965 58966
all 58967
* 306 17
* 58969 59
* 556 70
= 58970 58971
all 58972
all 58973
spec 786 189 3859
spec 58974 473 58975
spec 58968 16206 58976
spec 58964 58494 58977
subst 58629 58632 58456 58960 58978
refl 58515
law 58980
subst 58628 58515 58456 58979 58981
refl 58509
law 58983
subst 58627 58456 58515 58982 58984
subst 58514 58517 58500 58625 58985
+ 58506 1
= 58507 58987
refl 58505
law 58989
subst 58988 58454 58457 3859 58990
subst 58508 58509 58500 58986 58991
+ 58487 1
* 41269 58993
+ 58506 58603
= 58994 58995
* 2843 8
+ 58477 58609
= 58997 58998
all 58999
spec 74 2968 3859
spec 59000 58495 59001
spec 58996 1 59002
subst 58503 58505 58500 58992 59003
mp 58501 58502 59004
intro 59005
mp 58493 58497 59006
intro 59007
mp 58485 3859 59008
intro 59009
gen 59010
mp 58460 58476 59011
intro 59012
dne 59013
mp 58453 3859 59014
intro 59015
gen 59016
mp 58379 58444 59017
intro 59018
dne 59019
mp 58376 3859 59020
intro 59021
gen 59022
mp 298 3859 59023
intro 59024
dne 59025
intro 59026
intro 59027
intro 59028
intro 59029
gen 59030
gen 59031
gen 59032
gen 59033
mp 828 58366 59034
intro 59035
* 1600 69
= 59037 1
* 133 83
* 133 69
* 148 59040
= 59041 1
* 133 56893
* 167 169
= 1 59044
spec 48447 70 48453
refl 782
law 59047
subst 59045 782 59043 59046 59048
= 59041 1506
= 59040 1
* 17 169
= 1 59052
= 59052 1
= 59052 70
refl 56893
law 59056
subst 59055 70 17812 17912 59057
subst 59054 58309 58176 58330 59058
subst 59053 56893 58176 59059 59057
* 17 64
= 58674 1
* 1 69
= 58683 59
refl 59063
law 59065
subst 59064 69 3561 47929 59066
* 17812 5
spec 48561 5 48562
* 70 5
= 58691 17812
refl 59070
law 59072
subst 59071 70 17812 17912 59073
= 1 58691
spec 37812 5 48572
subst 59075 59070 59061 59076 59073
subst 59062 59070 59068 59074 59077
subst 59062 59068 59063 59069 59078
subst 59062 59063 58176 59067 59079
= 59040 726
refl 83
law 59082
subst 59081 59 64 17983 59083
subst 59051 59061 58176 59080 59084
subst 59051 58176 56893 59060 59085
refl 59039
law 59087
subst 59050 83 56893 59086 59088
subst 59042 59043 782 59049 59089
spec 57268 59 57269
subst 59038 59039 782 59090 59091
gen 59092
gen 59093
gen 59094
gen 59095
mp 787 59036 59096
intro 59097
* 17 57844
s 59099
= 3582 59100
imp 59101 89
all 59102
imp 59103 89
s 59
* 6 59105
= 59106 773
spec 59102 59105 3859
s 64
* 214 59109
* 1 1
* 1 59111
s 59112
= 59110 59113
* 6 5
s 59115
* 53915 59116
= 59117 1
+ 59111 59112
+ 59111 59119
+ 59111 59120
+ 1 59121
+ 1 59122
+ 1 59123
+ 51 59124
+ 51 59125
* 214 214
* 214 59127
s 59128
* 6 6
* 6 59130
s 59131
= 1 59132
= 59132 1
+ 59125 51
+ 771 772
+ 771 59136
+ 771 59137
+ 5 59138
+ 5 59139
+ 5 59140
+ 51 59141
+ 59142 51
= 59143 1
+ 59124 51
+ 51 59145
+ 59141 51
+ 51 59147
= 59148 421
= 59147 1
+ 51 59123
+ 1 59151
spec 57387 59123 57389
+ 59123 51
+ 1 59154
+ 59140 51
+ 5 59156
= 59157 8
= 59156 1
+ 51 59122
+ 1 59160
spec 57387 59122 57389
+ 59122 51
+ 1 59163
+ 59139 51
+ 5 59165
= 59166 8
= 59165 1
+ 51 59121
+ 1 59169
spec 57387 59121 57389
+ 59121 51
+ 1 59172
+ 59138 51
+ 5 59174
= 59175 8
= 59174 1
+ 51 59120
+ 59111 59178
+ 771 421
+ 771 1
+ 51 59181
= 59180 59182
+ 57844 8
+ 57844 1
+ 5 59185
= 59184 59186
all 59187
spec 34 59111 3859
spec 59188 51 59189
spec 59183 59120 59190
+ 59120 51
+ 59111 59192
+ 59137 51
+ 771 59194
= 59195 59181
= 59194 1
+ 51 59119
+ 59111 59198
spec 59183 59119 59190
+ 59119 51
+ 59111 59201
+ 59136 51
+ 771 59203
= 59204 59181
= 59203 1
+ 51 59112
+ 59111 59207
spec 59183 59112 59190
+ 59112 51
+ 59111 59210
+ 772 51
+ 771 59212
= 59213 59181
+ 772 1
+ 1 772
= 59215 59216
spec 15 59112 3859
spec 59217 51 59218
refl 59211
law 59220
subst 59214 59210 59207 59219 59221
+ 59136 1
+ 771 59215
= 59223 59224
+ 57844 5
+ 59226 1
= 59227 59184
all 59228
spec 23 59111 3859
spec 59229 59112 59230
spec 59225 51 59231
subst 59206 59211 59208 59222 59232
subst 59206 59208 59198 59209 59233
refl 59202
law 59235
subst 59205 59201 59198 59234 59236
+ 59137 1
+ 771 59223
= 59238 59239
spec 59229 59119 59230
spec 59240 51 59241
subst 59197 59202 59199 59237 59242
subst 59197 59199 59178 59200 59243
refl 59193
law 59245
subst 59196 59192 59178 59244 59246
+ 59138 1
+ 771 59238
= 59248 59249
spec 59229 59120 59230
spec 59250 51 59251
subst 59177 59193 59179 59247 59252
subst 59177 59179 59169 59191 59253
refl 59173
law 59255
subst 59176 59172 59169 59254 59256
+ 59139 1
+ 5 59248
= 59258 59259
spec 22 59121 31771
spec 59260 51 59261
subst 59168 59173 59170 59257 59262
subst 59168 59170 59160 59171 59263
refl 59164
law 59265
subst 59167 59163 59160 59264 59266
+ 59140 1
+ 5 59258
= 59268 59269
spec 22 59122 31771
spec 59270 51 59271
subst 59159 59164 59161 59267 59272
subst 59159 59161 59151 59162 59273
refl 59155
law 59275
subst 59158 59154 59151 59274 59276
+ 59141 1
+ 5 59268
= 59278 59279
spec 22 59123 31771
spec 59280 51 59281
subst 59150 59155 59152 59277 59282
subst 59150 59152 59125 59153 59283
refl 59146
law 59285
subst 59149 59145 59125 59284 59286
+ 59142 1
+ 51 59278
= 59288 59289
spec 57887 59124 57888
spec 59290 51 59291
subst 59144 59146 59126 59287 59292
s 59125
= 1 59143
+ 59125 0
s 59296
+ 59142 0
s 59298
= 59299 214
add0 59125
law 59301
refl 59297
law 59303
subst 59300 59296 59125 59302 59304
addS 59125 0
law 59306
subst 59144 59297 59294 59305 59307
refl 59135
law 59309
subst 59295 59135 59294 59308 59310
= 59132 214
= 59131 1
+ 1 59111
+ 1 59314
+ 51 59315
* 421 59316
+ 5 771
+ 5 59318
+ 51 59319
* 17851 59320
= 59321 1
+ 1 59120
+ 59316 59323
+ 5 59137
+ 59320 59325
= 59326 1
+ 59315 59323
+ 51 59328
+ 59319 59325
+ 51 59330
= 59331 421
= 59330 1
+ 59314 59323
+ 1 59334
+ 59318 59325
+ 5 59336
= 59337 8
= 59336 1
+ 59111 59323
+ 1 59340
+ 771 59325
+ 5 59342
= 59343 8
+ 771 8
+ 5 59181
= 59345 59346
spec 59188 1 59189
spec 59347 59120 59348
refl 59341
law 59350
subst 59344 59340 59122 59349 59351
+ 59318 1
= 59353 59346
spec 22 59111 31771
spec 59354 59323 59355
subst 59339 59341 59123 59352 59356
refl 59335
law 59358
subst 59338 59334 59123 59357 59359
+ 59319 1
+ 5 59353
= 59361 59362
spec 22 59314 31771
spec 59363 59323 59364
subst 59333 59335 59124 59360 59365
refl 59329
law 59367
subst 59332 59328 59124 59366 59368
+ 59320 1
+ 51 59361
= 59370 59371
spec 57887 59315 57888
spec 59372 59323 59373
subst 59327 59329 59125 59369 59374
* 51 59316
* 1 59316
+ 59376 59377
* 51 59320
* 5 59320
+ 59379 59380
= 59381 1
+ 59316 59377
+ 59320 59380
= 59384 59370
= 59380 1
* 1 59315
+ 52 59387
* 5 59319
+ 31164 59389
= 59390 1
+ 1 59387
+ 5 59389
= 59393 8
= 59389 1
* 1 59314
+ 59111 59396
* 5 59318
+ 771 59398
= 59399 59181
* 5 8
+ 771 59
= 59401 59402
spec 73 1 56064
spec 59403 59111 59404
refl 59397
law 59406
subst 59400 59396 59119 59405 59407
spec 59403 59314 59404
subst 59395 59397 59120 59408 59409
refl 59392
law 59411
subst 59394 59387 59120 59410 59412
+ 1 59389
= 59390 59414
refl 59388
law 59416
subst 59415 52 1 31192 59417
subst 59391 59392 59323 59413 59418
spec 56078 59315 56079
subst 59386 59388 59323 59419 59420
refl 59383
law 59422
subst 59385 59377 59323 59421 59423
+ 1 59380
= 59381 59425
= 59379 1
* 51 59315
+ 35038 59428
* 51 59319
+ 35038 59430
= 59431 1
+ 51 59428
+ 51 59430
= 59434 421
= 59430 1
* 51 59314
+ 55 59437
* 51 59318
+ 458 59439
= 59440 1
+ 1 59437
+ 5 59439
= 59443 8
= 59439 1
* 51 59111
+ 55 59446
* 51 771
+ 458 59448
= 59449 1
+ 1 59446
+ 5 59448
= 59452 8
spec 56 59111 3859
refl 59451
law 59455
subst 59453 59446 59111 59454 59456
+ 1 59448
= 59449 59458
refl 59447
law 59460
subst 59459 55 1 41163 59461
subst 59450 59451 59314 59457 59462
spec 57355 1 57356
spec 57354 59111 59464
subst 59445 59447 59314 59463 59465
refl 59442
law 59467
subst 59444 59437 59314 59466 59468
+ 1 59439
= 59440 59470
refl 59438
law 59472
subst 59471 55 1 41163 59473
subst 59441 59442 59315 59469 59474
spec 57354 59314 59464
subst 59436 59438 59315 59475 59476
refl 59433
law 59478
subst 59435 59428 59315 59477 59479
+ 1 59430
= 59431 59481
refl 59429
law 59483
subst 59482 35038 51 35045 59484
subst 59432 59433 59316 59480 59485
spec 58012 59315 58013
subst 59427 59429 59316 59486 59487
refl 59378
law 59489
subst 59426 59376 59316 59488 59490
subst 59382 59383 59324 59424 59491
spec 17867 59316 17870
subst 59322 59378 59324 59492 59493
subst 59322 59324 59125 59375 59494
* 421 59127
* 17851 59130
= 59497 17865
= 59130 1
* 17851 17851
= 59500 1
+ 421 59314
spec 57886 59314 58431
* 1 421
+ 58010 59504
* 51 17851
* 5 17851
+ 59506 59507
= 59508 1
+ 421 59504
+ 17851 59507
= 59511 30151
= 59507 1
+ 52 59111
+ 31164 771
+ 1 771
= 59515 59516
refl 59514
law 59518
subst 59517 52 1 31192 59519
spec 56078 1 56079
subst 59513 59514 59314 59520 59521
refl 59510
law 59523
subst 59512 59504 59314 59522 59524
+ 1 59507
= 59508 59526
= 59506 1
+ 35038 458
= 59529 1
+ 51 55
+ 51 458
= 59532 421
refl 59531
law 59534
subst 59533 55 1 41163 59535
= 59529 46026
refl 58011
law 59538
subst 59537 35038 51 35045 59539
subst 59530 59531 421 59536 59540
spec 58012 1 58013
subst 59528 58011 421 59541 59542
refl 59505
law 59544
subst 59527 58010 421 59543 59545
subst 59509 59510 59502 59525 59546
spec 17867 421 17870
subst 59501 59505 59502 59547 59548
subst 59501 59502 59316 59503 59549
* 421 214
* 17851 6
= 59552 17865
refl 59551
law 59554
subst 59553 214 421 17898 59555
* 1 6
= 59130 59557
refl 59127
law 59559
subst 59558 214 421 17898 59560
subst 59499 59551 11125 59556 59561
subst 59499 11125 59316 59550 59562
refl 59496
law 59564
subst 59498 59127 59316 59563 59565
* 1 59130
= 59131 59567
refl 59128
law 59569
subst 59568 214 421 17898 59570
subst 59313 59496 59317 59566 59571
subst 59313 59317 59125 59495 59572
refl 59129
law 59574
subst 59312 59128 59125 59573 59575
subst 59134 59294 59135 59311 59576
subst 59134 59135 59126 59293 59577
subst 59133 59129 59126 59578 59575
+ 51 421
+ 51 59314
* 59580 59581
+ 51 17851
+ 51 59318
* 59583 59584
= 59585 1
+ 1 59323
+ 51 59587
+ 59581 59588
+ 5 59325
+ 51 59590
+ 59584 59591
= 59592 1
+ 59314 59588
+ 51 59594
+ 59318 59591
+ 51 59596
= 59597 421
= 59596 1
+ 59111 59588
+ 1 59600
+ 771 59591
+ 5 59602
= 59603 8
= 59602 1
+ 59111 59587
+ 51 59606
+ 771 59590
+ 51 59608
= 59609 421
= 59608 1
spec 59347 59323 59348
subst 59611 59341 59123 59352 59612
refl 59607
law 59614
subst 59610 59606 59123 59613 59615
spec 59183 59587 59190
subst 59605 59607 59151 59616 59617
refl 59601
law 59619
subst 59604 59600 59151 59618 59620
spec 59354 59588 59355
subst 59599 59601 59152 59621 59622
subst 59599 59152 59125 59153 59623
refl 59595
law 59625
subst 59598 59594 59125 59624 59626
+ 59584 1
+ 51 59353
= 59628 59629
spec 57887 59314 57888
spec 59630 59588 59631
subst 59593 59595 59126 59627 59632
* 51 59581
* 421 59581
+ 59634 59635
* 51 59584
* 17851 59584
+ 59637 59638
= 59639 1
+ 59581 59635
+ 59584 59638
= 59642 59628
= 59638 1
+ 1 59119
+ 59581 59645
+ 5 59136
+ 59584 59647
= 59648 1
+ 59314 59645
+ 51 59650
+ 59318 59647
+ 51 59652
= 59653 421
= 59652 1
+ 59111 59645
+ 1 59656
+ 771 59647
+ 5 59658
= 59659 8
spec 59347 59119 59348
refl 59657
law 59662
subst 59660 59656 59323 59661 59663
spec 59354 59645 59355
subst 59655 59657 59587 59664 59665
refl 59651
law 59667
subst 59654 59650 59587 59666 59668
spec 59630 59645 59631
subst 59649 59651 59588 59669 59670
* 1 59581
+ 59634 59672
* 5 59584
+ 59637 59674
= 59675 1
+ 59581 59672
+ 59584 59674
= 59678 59628
= 59674 1
+ 52 59396
+ 31164 59398
= 59682 1
+ 1 59396
+ 5 59398
= 59685 8
refl 59684
law 59687
subst 59686 59396 59119 59405 59688
+ 1 59398
= 59682 59690
refl 59681
law 59692
subst 59691 52 1 31192 59693
subst 59683 59684 59645 59689 59694
spec 56078 59314 56079
subst 59680 59681 59645 59695 59696
refl 59677
law 59698
subst 59679 59672 59645 59697 59699
+ 1 59674
= 59675 59701
= 59637 1
+ 35038 59437
+ 35038 59439
= 59705 1
+ 51 59437
+ 51 59439
= 59708 421
refl 59707
law 59710
subst 59709 59437 59314 59466 59711
= 59705 59470
refl 59704
law 59714
subst 59713 35038 51 35045 59715
subst 59706 59707 59581 59712 59716
spec 58012 59314 58013
subst 59703 59704 59581 59717 59718
refl 59673
law 59720
subst 59702 59634 59581 59719 59721
subst 59676 59677 59646 59700 59722
spec 17867 59581 17870
subst 59644 59673 59646 59723 59724
subst 59644 59646 59588 59671 59725
refl 59641
law 59727
subst 59643 59635 59588 59726 59728
+ 1 59638
= 59639 59730
refl 59636
law 59732
subst 59731 59634 59581 59719 59733
subst 59640 59641 59589 59729 59734
* 59583 1
+ 55 17865
= 59736 59737
spec 17868 421 17869
spec 59738 59581 59739
subst 59586 59636 59589 59735 59740
subst 59586 59589 59126 59633 59741
* 214 1
s 59743
* 59580 59744
* 59583 59116
= 59746 59736
= 59116 1
+ 59314 51
+ 59318 51
= 59750 1
+ 51 59111
+ 1 59752
spec 57387 59111 57389
+ 59111 51
+ 1 59755
+ 771 51
+ 5 59757
= 59758 8
= 59181 59516
spec 15 59111 3859
spec 59760 51 59761
refl 59756
law 59763
subst 59759 59755 59752 59762 59764
spec 59354 51 59355
subst 59751 59756 59753 59765 59766
subst 59751 59753 59581 59754 59767
s 59314
= 1 59750
+ 59314 0
s 59771
+ 59318 0
s 59773
= 59774 214
add0 59314
law 59776
refl 59772
law 59778
subst 59775 59771 59314 59777 59779
addS 59314 0
law 59781
subst 59751 59772 59769 59780 59782
refl 59749
law 59784
subst 59770 59749 59769 59783 59785
= 59116 214
= 59115 1
* 421 1
* 17851 5
= 59790 1
+ 55 59111
+ 458 771
= 59793 59516
refl 59792
law 59795
subst 59794 55 1 41163 59796
spec 17867 1 17870
subst 59791 59792 59314 59797 59798
= 59115 64
refl 59743
law 59801
subst 59800 214 421 17898 59802
subst 59788 59789 59314 59799 59803
refl 59744
law 59805
subst 59787 59743 59314 59804 59806
subst 59748 59769 59749 59786 59807
subst 59748 59749 59581 59768 59808
refl 59745
law 59810
subst 59747 59744 59581 59809 59811
* 1 59116
= 59117 59813
s 214
= 53915 1
+ 421 51
+ 17851 51
= 59818 1
+ 51 17876
+ 51 17879
= 59821 421
refl 59820
law 59823
subst 59822 17876 421 17878 59824
spec 57886 51 58431
subst 59819 59820 59580 59825 59826
s 421
= 1 59818
+ 421 0
s 59830
+ 17851 0
s 59832
= 59833 214
add0 421
law 59835
refl 59831
law 59837
subst 59834 59830 421 59836 59838
addS 421 0
law 59840
subst 59819 59831 59828 59839 59841
refl 59817
law 59843
subst 59829 59817 59828 59842 59844
= 53915 214
refl 59815
law 59847
subst 59846 214 421 17898 59848
subst 59816 59828 59817 59845 59849
subst 59816 59817 59580 59827 59850
* 59815 59744
refl 59852
law 59853
subst 59814 59815 59580 59851 59854
subst 59118 59745 59582 59812 59855
subst 59118 59582 59126 59742 59856
subst 59118 59126 59129 59579 59857
subst 59114 214 5 51703 59858
mp 59107 59108 59859
intro 59860
mp 59104 3859 59861
intro 59862
gen 59863
mp 217 51696 59864
intro 59865
dne 59866
intro 59867
gen 59868
mp 779 59098 59869
intro 59870
= 8 326
imp 59872 89
all 59873
imp 59874 89
imp 59875 756
imp 425 59876
all 59877
imp 59878 760
imp 59879 89
imp 59880 89
imp 425 59881
imp 59882 89
imp 59883 89
all 59884
imp 59885 89
imp 768 59886
all 59887
imp 1353 756
imp 425 59889
all 59890
imp 59891 221
imp 59892 89
imp 59893 89
imp 425 59894
imp 59895 89
imp 59896 89
all 59897
imp 59898 89
ind 768
= 59 189
imp 59901 89
all 59902
imp 59903 89
imp 1353 59904
imp 425 59905
all 59906
imp 123 89
imp 59907 59908
imp 59909 89
imp 59910 89
imp 431 59911
imp 59912 89
spec 59897 214 3859
mp 431 3859 58381
= 421 0
imp 59916 89
all 59917
imp 59918 89
spec 202 0 3859
spec 7152 1 7153
spec 7151 0 59921
mp 425 59922 3859
mp 1353 59923 3859
mp 59919 59920 59924
intro 59925
dne 59926
intro 59927
intro 59928
gen 59929
mp 59907 3859 59930
mp 123 59931 45907
intro 59932
mp 59910 59915 59933
intro 59934
mp 59913 59914 59935
intro 59936
mp 59899 59900 59937
imp 3547 756
imp 425 59939
all 59940
imp 971 89
imp 59941 59942
imp 59943 89
imp 59944 89
imp 425 59945
imp 59946 89
imp 59947 89
all 59948
imp 59949 89
* 5 189
= 421 59951
imp 59952 89
all 59953
imp 59954 89
* 17 326
= 59 59956
imp 59957 89
all 59958
imp 59959 89
imp 59875 59960
imp 425 59961
all 59962
= 134 59951
imp 59964 89
all 59965
imp 59966 89
imp 59967 89
imp 59963 59968
imp 59969 89
imp 59970 89
imp 59955 59971
imp 59972 89
spec 59948 59557 3859
spec 656 1 3859
spec 655 6 59975
mp 425 59976 3859
spec 431 5 3859
mp 49931 59977 59978
mp 59955 3859 59979
= 1 189
imp 59981 89
spec 47946 189 47948
imp 795 843
imp 425 59984
spec 59985 1 3859
mp 425 59986 3859
spec 739 17 48761
spec 230 189 57726
mp 59875 59989 3859
mp 59982 59990 3859
mp 343 59988 59991
mp 752 59987 59992
mp 756 59983 59993
mp 59960 3859 59994
intro 59995
= 64 59951
spec 59958 5 3859
= 17812 59956
subst 1331 1 189 3859 35036
* 1 326
= 331 60001
spec 66 189 3859
spec 60002 5 60003
subst 59999 189 1 60000 60004
mp 59997 59998 60005
intro 60006
mp 59960 3859 60007
intro 60008
mp 59982 59996 60009
intro 60010
dne 60011
intro 60012
intro 60013
gen 60014
mp 59963 3859 60015
= 8 59951
imp 60017 89
all 60018
imp 60019 89
spec 47734 1 47735
spec 45940 59557 60021
mp 142 60022 3859
spec 747 1 3859
spec 746 6 60024
mp 49931 60025 59978
mp 60020 60023 60026
mp 59967 60016 60027
intro 60028
mp 59970 59980 60029
intro 60030
mp 59973 59974 60031
intro 60032
intro 60033
mp 142 3859 3859
intro 60035
intro 60036
mp 761 3859 60037
intro 60038
dne 60039
mp 142 60034 60040
intro 60041
mp 759 3859 3859
intro 60043
intro 60044
mp 761 3859 60045
intro 60046
dne 60047
mp 759 60042 60048
intro 60049
mp 762 3859 3859
intro 60051
intro 60052
mp 764 3859 60053
intro 60054
dne 60055
mp 762 60050 60056
intro 60057
mp 764 3859 35504
intro 60059
dne 60060
mp 425 60058 60061
intro 60062
mp 765 60063 3859
mp 59950 3859 60064
intro 60065
gen 60066
mp 767 3859 60067
intro 60068
dne 60069
intro 60070
gen 60071
mp 59888 59938 60072
gen 60073
mp 770 59871 60074
intro 60075
= 134 31215
imp 60077 89
all 60078
imp 60079 89
imp 31224 142
imp 60080 60081
spec 45941 31164 45942
spec 60082 59 60083
= 5 31164
spec 45877 31164 45878
= 1 31174
refl 31164
law 60088
subst 60087 31164 5 52554 60089
mp 60085 60086 60090
mp 31178 60084 60091
= 31216 169
imp 60093 89
all 60094
imp 60095 89
imp 425 60096
imp 31244 60097
= 168 1504
imp 60099 89
all 60100
imp 60101 89
imp 129 60102
imp 34495 60103
all 60104
= 49206 169
imp 60106 89
all 60107
imp 60108 89
imp 129 60109
imp 34568 60110
all 60111
all 60112
spec 178 5 3859
spec 60113 5 60114
spec 60105 51 60115
spec 60098 1 60116
mp 31234 60117 48675
mp 425 60118 3859
mp 31238 60092 60119
intro 60120
gen 60121
gen 60122
mp 748 60076 60123
intro 60124
+ 52787 1
= 60126 17879
imp 60127 89
all 60128
imp 60129 89
= 51275 18
imp 60131 89
all 60132
imp 60133 89
imp 60134 3384
all 60135
spec 187 5 3859
spec 60136 1 60137
spec 185 51 60138
= 190 17879
imp 60140 89
all 60141
imp 60142 89
= 60126 189
imp 60144 89
all 60145
imp 60146 89
+ 52327 1
= 60148 326
imp 60149 89
all 60150
imp 60151 89
= 60148 5
imp 60153 89
all 60154
imp 60155 89
imp 4367 60156
imp 60152 60157
+ 52329 1
= 60159 17
imp 60160 89
all 60161
imp 60162 89
= 60159 5
imp 60164 89
all 60165
imp 60166 89
imp 129 60167
imp 60163 60168
all 60169
spec 146 17879 3859
spec 60170 6 60171
spec 60158 17876 60172
= 17879 6
imp 58413 60156
spec 131 17879 3859
spec 60175 6 60176
refl 6
law 60178
subst 59981 6 17851 58424 60179
subst 58413 17851 6 60180 58411
mp 60174 60177 60181
mp 60147 60173 60182
= 7 17879
imp 60184 89
all 60185
imp 60186 89
imp 207 4367
imp 49647 60188
spec 4380 214 4381
spec 60189 17876 60190
mp 194 60191 3859
= 214 17876
spec 45910 17876 45911
subst 17875 421 17876 45880 17898
mp 60193 60194 60195
mp 60187 60192 60196
mp 60143 60183 60197
mp 60130 60139 60198
intro 60199
gen 60200
gen 60201
mp 741 60125 60202
intro 60203
= 1506 780
imp 60205 89
all 60206
imp 60207 89
* 133 64
= 60209 69
spec 60206 64 3859
* 148 3561
= 60212 1
* 726 5
* 1504 17
= 60215 17812
refl 60214
law 60217
subst 60216 726 17 3859 60218
= 1 60215
spec 48544 5 48545
subst 60220 60214 60209 60221 60218
subst 60213 60214 69 60219 60222
mp 60210 60211 60223
intro 60224
mp 60208 3859 60225
intro 60226
gen 60227
mp 729 3859 60228
intro 60229
dne 60230
intro 60231
gen 60232
gen 60233
gen 60234
mp 738 60204 60235
intro 60236
= 304 1281
imp 60238 89
all 60239
imp 60240 89
+ 1286 148
= 17 60242
imp 60243 89
all 60244
imp 60245 89
imp 60246 89
imp 60241 60247
imp 60248 89
imp 60249 89
imp 1278 60250
imp 60251 89
imp 60252 89
imp 472 60253
imp 60254 89
imp 60255 89
all 60256
imp 60257 89
imp 60258 89
all 60259
imp 60260 89
imp 1306 125
imp 60261 60262
all 60263
all 60264
imp 723 60265
all 60266
imp 598 499
all 60268
all 60269
= 304 459
imp 60271 89
all 60272
imp 60273 89
+ 464 148
= 17 60275
imp 60276 89
all 60277
imp 60278 89
imp 60279 89
imp 60274 60280
imp 60281 89
imp 60282 89
imp 60270 60283
imp 60284 89
imp 60285 89
imp 472 60286
imp 60287 89
imp 60288 89
all 60289
imp 60290 89
imp 60291 89
all 60292
imp 60293 89
imp 60270 630
imp 60295 89
imp 60296 89
imp 472 60297
imp 60298 89
imp 60299 89
all 60300
imp 60301 89
imp 60302 89
all 60303
imp 60304 89
imp 60305 125
imp 60294 60306
all 60307
all 60308
ind 723
imp 52456 642
spec 644 17 3859
spec 60311 1 60312
mp 60305 60313 3859
subst 1331 1 51 60314 35036
spec 60311 5 60312
mp 60294 60316 3859
subst 287 51 1 60315 60317
intro 60318
intro 60319
gen 60320
gen 60321
mp 60309 60310 60322
imp 46092 46156
imp 60324 89
imp 60325 89
all 60326
imp 47058 3301
imp 60328 89
imp 60329 89
imp 472 60330
imp 60331 89
imp 60332 89
all 60333
imp 60334 89
imp 60335 89
all 60336
imp 60337 89
imp 60338 46220
imp 60339 89
imp 60340 89
all 60341
imp 60342 89
imp 51935 60343
spec 46278 17 46279
spec 60344 5 60345
mp 60261 60346 3859
= 17 35003
imp 60348 89
imp 60338 60349
imp 60350 89
imp 60351 89
all 60352
imp 47102 34801
imp 60354 89
imp 60355 89
imp 472 60356
imp 60357 89
imp 60358 89
all 60359
imp 60360 89
imp 60361 89
all 60362
imp 60363 89
imp 60364 46271
imp 60365 89
imp 60366 89
all 60367
imp 60368 89
imp 51991 60369
spec 52627 133 52628
spec 60370 5 60371
mp 51911 60372 3859
= 133 17
= 3385 1
mp 60348 3859 3859
intro 60376
intro 60377
mp 60350 3859 60378
intro 60379
dne 60380
subst 1381 17 35003 60381 22935
= 3385 34488
imp 47058 46489
imp 60384 89
imp 60385 89
imp 472 60386
imp 60387 89
imp 60388 89
all 60389
imp 60390 89
imp 60391 89
all 60392
imp 60393 89
= 2499 3253
imp 60395 89
all 60396
imp 60397 89
+ 3258 305
= 17 60399
imp 60400 89
all 60401
imp 60402 89
imp 60403 89
imp 60398 60404
imp 60405 89
imp 60406 89
imp 47102 60407
imp 60408 89
imp 60409 89
imp 472 60410
imp 60411 89
imp 60412 89
all 60413
imp 60414 89
imp 60415 89
all 60416
imp 60417 89
imp 60364 287
imp 60418 60419
imp 47591 125
imp 47161 60421
all 60422
spec 60423 5 3859
spec 60420 1 60424
= 133 1105
imp 60426 89
imp 60394 60427
mp 60394 3859 3859
intro 60429
intro 60430
mp 60428 3859 60431
intro 60432
dne 60433
mp 60394 60425 60434
mp 60338 3859 3859
intro 60436
intro 60437
mp 60350 3859 60438
intro 60439
dne 60440
mp 60338 60435 60441
refl 1105
law 60443
subst 60383 5 1 60442 60444
subst 60375 35003 17 60382 60445
mp 60426 3859 3859
intro 60447
intro 60448
mp 60428 3859 60449
intro 60450
dne 60451
subst 11136 1105 17 60446 60452
mp 60374 3859 60453
intro 60454
gen 60455
mp 60353 60373 60456
intro 60457
dne 60458
mp 37 3859 60459
intro 60460
gen 60461
mp 60327 60347 60462
intro 60463
dne 60464
intro 60465
intro 60466
gen 60467
gen 60468
intro 60469
gen 60470
mp 60267 60323 60471
gen 60472
mp 725 60237 60473
intro 60474
imp 531 425
all 60476
imp 692 60477
all 60478
imp 641 425
all 60480
ind 692
imp 60305 642
spec 644 5 3859
spec 60483 1 60484
mp 641 60485 3859
subst 1331 1 51 60486 35036
subst 425 51 1 60487 34900
intro 60488
gen 60489
mp 60481 60482 60490
= 5 34474
imp 60492 89
imp 46092 60493
imp 60494 89
imp 60495 89
all 60496
imp 60497 89
imp 1306 60498
all 46226
spec 593 17 3859
spec 60500 5 60501
spec 60499 1 60502
mp 531 60503 3859
mp 584 3859 3859
intro 60505
intro 60506
mp 586 3859 60507
intro 60508
dne 60509
subst 1320 5 583 60510 30753
spec 655 133 59975
imp 46092 425
spec 60513 1 3859
mp 582 3859 3859
intro 60515
intro 60516
mp 586 3859 60517
intro 60518
dne 60519
mp 582 60514 60520
mp 425 60512 60521
mp 791 60522 3859
subst 425 583 5 60511 60523
mp 649 3859 60524
intro 60525
gen 60526
mp 589 60504 60527
intro 60528
dne 60529
intro 60530
gen 60531
intro 60532
gen 60533
mp 60479 60491 60534
intro 60535
gen 60536
mp 695 60475 60537
intro 60538
+ 35038 1
= 60540 69
imp 60541 89
all 60542
imp 60543 89
= 421 35038
imp 60545 89
all 60546
imp 60547 89
= 60540 5
imp 60549 89
all 60550
imp 60551 89
imp 60552 425
imp 60548 60553
spec 7152 35038 7153
spec 60554 59 60555
mp 60548 60556 35049
= 60540 169
imp 60558 89
all 60559
imp 60560 89
imp 425 60561
imp 905 60562
all 41208
spec 19152 5 19153
spec 60564 51 60565
spec 60563 1 60566
mp 649 60567 3859
mp 425 60568 3859
mp 60544 60557 60569
intro 60570
intro 60571
gen 60572
gen 60573
mp 657 60539 60574
intro 60575
= 304 53617
imp 60577 89
all 60578
imp 60579 89
+ 53622 148
= 133 60581
imp 60582 89
all 60583
imp 60584 89
imp 60585 89
imp 60580 60586
imp 60587 89
imp 53630 11129
imp 60588 60589
= 7 2953
imp 60591 89
all 60592
imp 60593 89
+ 2958 5
= 148 60595
imp 60596 89
all 60597
imp 60598 89
imp 60599 89
imp 60594 60600
imp 60601 89
imp 60602 125
imp 2966 60603
all 60604
= 473 394
imp 60606 89
all 60607
imp 60608 89
imp 60609 89
imp 392 60610
imp 60611 89
= 473 406
imp 60613 89
all 60614
imp 60615 89
imp 60616 89
imp 405 60617
imp 60618 89
imp 60619 125
imp 60612 60620
all 60621
all 60622
all 60623
spec 419 5 3859
spec 60624 1 60625
spec 417 0 60626
spec 60605 17 60627
spec 60590 51 60628
mp 629 60629 3859
mp 472 60630 3859
intro 60631
mp 629 3859 3859
intro 60633
intro 60634
mp 631 3859 60635
intro 60636
dne 60637
mp 629 60632 60638
intro 60639
mp 617 3859 3859
intro 60641
intro 60642
mp 631 3859 60643
intro 60644
dne 60645
mp 617 60640 60646
intro 60647
mp 632 3859 3859
intro 60649
intro 60650
mp 634 3859 60651
intro 60652
dne 60653
mp 632 60648 60654
intro 60655
mp 634 3859 54193
intro 60657
dne 60658
mp 472 60656 60659
intro 60660
mp 635 60661 3859
mp 34904 3859 60662
intro 60663
gen 60664
mp 637 3859 60665
intro 60666
dne 60667
mp 51820 3859 60668
intro 60669
gen 60670
mp 640 3859 60671
intro 60672
dne 60673
intro 60674
gen 60675
gen 60676
mp 645 60576 60677
intro 60678
imp 60327 89
= 133 35003
imp 60681 89
imp 60338 60682
imp 60683 89
imp 60684 89
all 60685
imp 60686 89
s 58969
= 7 60688
imp 60689 89
all 60690
imp 60691 89
* 1 60688
+ 60693 5
= 133 60694
imp 60695 89
all 60696
imp 60697 89
imp 60698 89
imp 60692 60699
imp 60700 89
imp 60701 89
all 60702
imp 53553 89
all 60704
imp 60705 89
all 60706
spec 454 5 3859
spec 60707 1 60708
spec 452 133 60709
= 148 34488
imp 60711 89
imp 60364 60712
imp 60713 89
imp 60714 89
all 60715
imp 60716 89
spec 60715 1 3859
= 148 465
imp 60719 89
all 60720
imp 60721 89
imp 60722 89
imp 463 60723
imp 60724 89
= 473 365
imp 60726 89
all 60727
imp 60728 89
imp 60729 89
imp 363 60730
imp 60731 89
= 473 1184
imp 60733 89
all 60734
imp 60735 89
imp 60736 89
imp 1183 60737
imp 60738 89
imp 60732 60739
imp 1826 60740
all 60741
all 60742
= 190 1831
imp 60744 89
all 60745
imp 60746 89
+ 1836 17
= 148 60748
imp 60749 89
all 60750
imp 60751 89
imp 60752 89
imp 60747 60753
imp 60754 89
imp 60755 89
imp 60743 60756
imp 60757 89
imp 60758 89
imp 60725 60759
imp 60760 89
imp 60761 89
all 60762
imp 60763 89
spec 60336 17 3859
= 457 53617
imp 60766 89
all 60767
imp 60768 89
+ 53622 51
= 133 60770
imp 60771 89
all 60772
imp 60773 89
imp 60774 89
imp 60769 60775
imp 60776 89
* 483 148
s 60778
= 539 60779
imp 60780 89
all 60781
imp 60782 89
* 1 60779
+ 60784 537
= 305 60785
imp 60786 89
all 60787
imp 60788 89
imp 60789 89
imp 60783 60790
imp 60791 89
imp 1063 60792
imp 535 60793
all 60794
all 60795
imp 60796 60702
imp 60797 89
imp 60798 89
imp 60777 60799
imp 60800 89
spec 60762 5 3859
mp 60777 3859 3859
= 503 2334
imp 60804 89
all 60805
imp 60806 89
* 2015 305
s 60808
= 1179 60809
imp 60810 89
all 60811
imp 60812 89
* 1 60809
+ 60814 1177
= 473 60815
imp 60816 89
all 60817
imp 60818 89
imp 60819 89
imp 60813 60820
imp 60821 89
imp 54287 60822
imp 60807 60823
* 483 473
s 60825
= 46097 60826
imp 60827 89
all 60828
imp 60829 89
* 1 60826
+ 60831 37624
= 479 60832
imp 60833 89
all 60834
imp 60835 89
imp 60836 89
imp 60830 60837
imp 60838 89
imp 938 60839
imp 2643 60840
all 60841
spec 60842 5 3859
spec 60824 1 60843
= 2147 1271
imp 60845 89
all 60846
imp 60847 89
imp 54496 4367
imp 2639 60849
spec 4380 473 4381
spec 60850 474 60851
mp 535 60852 3859
spec 123 473 3859
mp 60848 60853 60854
mp 1275 60844 60855
mp 1063 60856 3859
intro 60857
intro 60858
gen 60859
gen 60860
mp 60796 3859 60861
mp 60701 60862 3859
intro 60863
mp 60798 60803 60864
intro 60865
mp 60801 60802 60866
intro 60867
mp 60764 60765 60868
intro 60869
mp 60338 3859 60870
* 1279 17
s 60872
= 601 60873
imp 60874 89
all 60875
imp 60876 89
* 1 60873
+ 60878 599
= 133 60879
imp 60880 89
all 60881
imp 60882 89
imp 60883 89
imp 60877 60884
imp 60885 89
= 304 60873
imp 60887 89
all 60888
imp 60889 89
+ 60878 148
= 133 60891
imp 60892 89
all 60893
imp 60894 89
imp 60895 89
imp 60890 60896
imp 60897 89
* 41769 133
s 60899
= 2499 60900
imp 60901 89
all 60902
imp 60903 89
* 1 60900
+ 60905 305
= 148 60906
imp 60907 89
all 60908
imp 60909 89
imp 60910 89
imp 60904 60911
imp 60912 89
= 7 60900
imp 60914 89
all 60915
imp 60916 89
+ 60905 5
= 148 60918
imp 60919 89
all 60920
imp 60921 89
imp 60922 89
imp 60917 60923
imp 60924 89
imp 60925 11136
imp 60913 60926
* 41873 148
s 60928
= 190 60929
imp 60930 89
all 60931
imp 60932 89
* 1 60929
+ 60934 17
= 305 60935
imp 60936 89
all 60937
imp 60938 89
imp 60939 89
imp 60933 60940
imp 60941 89
= 7 60929
imp 60943 89
all 60944
imp 60945 89
+ 60934 5
= 305 60947
imp 60948 89
all 60949
imp 60950 89
imp 60951 89
imp 60946 60952
imp 60953 89
imp 60954 125
imp 60942 60955
all 60956
imp 54287 125
imp 54275 60958
all 60959
all 60960
= 479 394
imp 60962 89
all 60963
imp 60964 89
imp 60965 89
imp 392 60966
imp 60967 89
= 479 406
imp 60969 89
all 60970
imp 60971 89
imp 60972 89
imp 405 60973
imp 60974 89
imp 60975 125
imp 60968 60976
all 60977
all 60978
all 60979
spec 419 17 3859
spec 60980 5 60981
spec 60961 303 60982
spec 60957 133 60983
spec 60927 35003 60984
mp 60898 60985 3859
= 2499 306
imp 60987 89
all 60988
imp 60989 89
= 3170 474
imp 60991 89
all 60992
imp 60993 89
* 474 133
s 60995
= 7 60996
imp 60997 89
all 60998
imp 60999 89
* 1 60996
+ 61001 5
= 148 61002
imp 61003 89
all 61004
imp 61005 89
imp 61006 89
imp 61000 61007
imp 61008 89
= 482 60900
imp 61010 89
all 61011
imp 61012 89
+ 60905 480
= 148 61014
imp 61015 89
all 61016
imp 61017 89
imp 61018 89
imp 61013 61019
imp 61020 89
imp 61009 61021
imp 60994 61022
imp 1275 60793
all 61024
spec 61025 148 3859
spec 61023 1 61026
spec 107 303 3859
mp 60990 61027 61028
mp 60701 61029 3859
mp 60886 60986 61030
mp 60681 60871 61031
intro 61032
mp 60684 60718 61033
intro 61034
mp 60717 3859 61035
intro 61036
gen 61037
mp 60703 60710 61038
intro 61039
dne 61040
intro 61041
mp 519 3859 3859
intro 61043
intro 61044
mp 521 3859 61045
intro 61046
dne 61047
mp 519 61042 61048
intro 61049
mp 502 3859 3859
intro 61051
intro 61052
mp 521 3859 61053
intro 61054
dne 61055
mp 502 61050 61056
intro 61057
mp 522 3859 3859
intro 61059
intro 61060
mp 524 3859 61061
intro 61062
dne 61063
mp 522 61058 61064
intro 61065
mp 524 3859 54193
intro 61067
dne 61068
mp 472 61066 61069
intro 61070
mp 525 61071 3859
mp 60687 3859 61072
intro 61073
gen 61074
mp 527 3859 61075
intro 61076
dne 61077
mp 60680 3859 61078
intro 61079
gen 61080
mp 530 3859 61081
intro 61082
dne 61083
intro 61084
gen 61085
gen 61086
gen 61087
mp 594 60679 61088
intro 61089
imp 381 89
all 61091
+ 882 5
= 61093 17
imp 61094 89
all 61095
imp 61096 89
imp 61097 89
imp 405 61098
imp 61099 89
imp 61100 89
all 61101
imp 61102 89
spec 443 17930 3859
spec 61103 17 61104
imp 413 89
all 61106
imp 61107 89
spec 61106 1 3859
= 61093 305
imp 61110 89
all 61111
imp 61112 89
imp 61113 89
imp 405 61114
imp 61115 89
imp 61116 413
* 808 1
+ 61118 5
= 61119 473
imp 61120 89
all 61121
imp 61122 89
imp 61123 89
imp 2218 61124
imp 61125 89
imp 61126 2227
all 61127
= 374 479
imp 61129 89
all 61130
imp 61131 89
imp 61132 89
imp 363 61133
imp 61134 89
= 479 365
imp 61136 89
all 61137
imp 61138 89
imp 61139 89
imp 363 61140
imp 61141 89
imp 61135 61142
all 61143
all 61144
spec 448 133 3859
spec 61145 17 61146
spec 61128 5 61147
spec 61117 1 61148
mp 381 61149 3859
mp 372 61109 61150
intro 61151
mp 61108 3859 61152
intro 61153
gen 61154
mp 61092 61105 61155
intro 61156
dne 61157
gen 61158
gen 61159
gen 61160
mp 455 61090 61161
intro 61162
mp 363 3859 3859
intro 61164
intro 61165
mp 380 3859 61166
intro 61167
dne 61168
mp 363 3859 61169
mp 378 3859 3859
intro 61171
intro 61172
mp 380 3859 61173
intro 61174
dne 61175
spec 396 1 3859
+ 55486 17
= 61178 42
= 882 393
spec 66 359 3859
spec 61180 1 61181
refl 374
law 61183
subst 61179 373 364 61182 61184
= 1 61178
subst 61186 374 148 3859 61184
subst 20083 374 365 61185 61187
mp 366 61177 61188
intro 61189
mp 398 3859 61190
intro 61191
gen 61192
mp 377 61176 61193
intro 61194
dne 61195
mp 369 61170 61196
intro 61197
intro 61198
gen 61199
gen 61200
gen 61201
gen 61202
mp 449 61163 61203
intro 61204
= 344 189
imp 61206 89
all 61207
imp 61208 89
imp 61209 89
imp 343 61210
imp 61211 89
imp 61212 89
all 61213
imp 61214 89
imp 442 61215
all 61216
= 51708 0
imp 61218 89
all 61219
imp 61220 89
imp 61221 89
imp 51707 61222
imp 61223 89
imp 61224 89
all 61225
imp 61226 89
ind 442
+ 58 0
= 61229 0
imp 61230 89
all 61231
imp 61232 89
imp 61233 89
imp 431 61234
imp 61235 89
spec 61225 0 3859
* 214 0
+ 61238 0
= 61239 0
spec 61231 0 3859
* 6 0
+ 61242 0
= 61243 1
mul0 214
law 61245
add0 61238
law 61247
subst 61244 61238 0 61246 61248
mp 61240 61241 61249
intro 61250
mp 61233 59915 61251
intro 61252
mp 61236 61237 61253
intro 61254
mp 61227 61228 61255
+ 314 5
= 61257 326
imp 61258 89
all 61259
imp 61260 89
imp 61261 89
imp 29521 61262
imp 61263 89
imp 61264 89
all 61265
imp 61266 89
mp 436 3859 3859
intro 61268
intro 61269
mp 438 3859 61270
intro 61271
dne 61272
+ 29585 5
= 61274 303
imp 61275 89
all 61276
imp 61277 89
imp 61278 89
imp 51734 61279
imp 61280 89
imp 61281 89
all 61282
imp 61283 89
= 6 326
imp 61285 89
= 53656 303
imp 61287 89
all 61288
imp 61289 89
+ 314 189
= 61291 326
imp 61292 89
all 61293
imp 61294 89
imp 61295 89
imp 61290 61296
imp 61297 89
spec 61282 6 3859
imp 58410 89
= 53661 5
imp 61301 89
all 61302
imp 61303 89
imp 61300 61304
imp 4367 61305
spec 231 6 3859
spec 61306 326 61307
mp 54878 61308 3859
mp 61286 61309 3859
mp 61290 3859 61310
+ 331 6
= 61312 189
spec 61293 1 3859
+ 311 189
= 61315 1
s 344
+ 311 17
s 61318
= 61319 214
refl 61317
law 61321
subst 61320 344 17 3859 61322
addS 331 5
law 61324
subst 61316 61317 189 61323 61325
mp 61313 61314 61326
intro 61327
mp 61295 61311 61328
intro 61329
mp 61298 61299 61330
intro 61331
mp 61284 3859 61332
intro 61333
+ 314 0
= 61335 326
imp 61336 89
all 61337
imp 61338 89
imp 61339 89
imp 49598 61340
imp 61341 89
spec 61282 0 3859
spec 431 133 3859
mp 49598 3859 61344
* 326 214
+ 61346 0
= 61347 189
spec 61337 214 3859
* 303 6
+ 61350 0
= 61351 1
+ 331 326
+ 311 303
= 61354 1
+ 64 1
+ 64 189
= 61356 61357
subst 59981 6 326 3859 60179
refl 326
law 61360
subst 29536 326 6 61359 61361
+ 58 6
refl 61363
law 61364
subst 61358 6 326 61362 61365
subst 61355 61312 189 61326 61366
mulS 326 1
law 61368
add0 61346
law 61370
subst 61352 61346 61353 61369 61371
subst 61352 61353 189 61367 61372
mp 61348 61349 61373
intro 61374
mp 61339 61345 61375
intro 61376
mp 61342 61343 61377
intro 61378
mp 61284 3859 61379
intro 61380
mp 61286 61334 61381
intro 61382
dne 61383
mp 61284 3859 61384
intro 61385
gen 61386
mp 435 61273 61387
intro 61388
dne 61389
intro 61390
mp 343 3859 3859
intro 61392
intro 61393
mp 438 3859 61394
intro 61395
dne 61396
mp 343 61391 61397
mp 61267 3859 61398
intro 61399
gen 61400
mp 441 3859 61401
intro 61402
dne 61403
intro 61404
gen 61405
mp 61217 61256 61406
gen 61407
mp 444 61205 61408
intro 61409
gen 49937
mp 432 61410 61411
intro 61412
spec 219 1 3859
mp 213 61414 49911
intro 61415
gen 61416
mp 427 61413 61417
intro 61418
+ 882 17
= 61420 305
imp 61421 89
all 61422
imp 61423 89
imp 61424 89
imp 392 61425
imp 61426 89
+ 55614 133
= 61428 473
imp 61429 89
all 61430
imp 61431 89
imp 61432 89
imp 55467 61433
imp 61434 89
= 7 54947
imp 61436 89
all 61437
imp 61438 89
+ 55614 5
= 61440 473
imp 61441 89
all 61442
imp 61443 89
imp 61444 89
imp 61439 61445
imp 61446 89
imp 61447 287
imp 61435 61448
+ 55626 17
= 61450 479
imp 61451 89
all 61452
imp 61453 89
imp 61454 89
imp 54978 61455
imp 61456 89
= 7 54974
imp 61458 89
all 61459
imp 61460 89
+ 55626 5
= 61462 479
imp 61463 89
all 61464
imp 61465 89
imp 61466 89
imp 61461 61467
imp 61468 89
imp 61469 125
imp 61457 61470
all 61471
= 332 536
imp 61473 89
all 61474
imp 61475 89
imp 61476 89
imp 330 61477
imp 61478 89
= 344 536
imp 61480 89
all 61481
imp 61482 89
imp 61483 89
imp 343 61484
imp 61485 89
imp 61486 125
imp 61479 61487
all 61488
all 61489
spec 356 148 3859
spec 61490 358 61491
spec 61472 5 61492
spec 61449 1 61493
+ 54952 5
= 473 61495
imp 61496 89
all 61497
imp 61498 89
imp 61499 89
imp 61439 61500
imp 61501 89
imp 61502 61447
+ 55648 5
= 61504 479
imp 61505 89
all 61506
imp 61507 89
imp 61508 89
imp 929 61509
imp 61510 89
imp 938 61511
all 61512
= 536 365
imp 61514 89
all 61515
imp 61516 89
imp 61517 89
imp 363 61518
imp 61519 89
= 374 536
imp 61521 89
all 61522
imp 61523 89
imp 61524 89
imp 363 61525
imp 61526 89
imp 61520 61527
all 61528
all 61529
spec 385 148 3859
spec 61530 133 61531
spec 61513 17 61532
spec 61503 5 61533
mp 401 61534 3859
mp 61427 61494 61535
spec 61503 1 61533
mp 413 61537 3859
mp 61116 61536 61538
intro 61539
intro 61540
gen 61541
gen 61542
gen 61543
gen 61544
gen 61545
mp 420 61419 61546
intro 61547
mp 371 3859 61166
intro 61549
dne 61550
mp 363 3859 61551
spec 61422 1 3859
= 61178 1
subst 61554 365 148 55411 61185
mp 375 61553 61555
intro 61556
mp 61424 3859 61557
intro 61558
gen 61559
mp 368 55404 61560
intro 61561
dne 61562
mp 378 61552 61563
intro 61564
intro 61565
gen 61566
gen 61567
gen 61568
gen 61569
mp 386 61548 61570
intro 61571
imp 316 89
all 61573
= 312 61318
= 23038 17829
= 148 133
imp 61576 61577
spec 49756 17 49757
spec 61578 311 61579
+ 58969 148
= 61581 1
+ 29585 133
+ 58969 133
= 61583 61584
imp 752 287
imp 142 61586
spec 235 5 3859
spec 61587 1 61588
= 503 306
imp 61590 89
all 61591
imp 61592 89
= 304 474
imp 61594 89
all 61595
imp 61596 89
+ 556 133
= 61598 473
+ 29585 148
= 61600 473
imp 61601 225
imp 61599 61602
imp 61597 61603
= 2499 1271
imp 61605 89
all 61606
imp 61607 89
+ 1830 148
= 61609 479
+ 42083 305
= 61611 479
imp 61612 225
imp 61610 61613
imp 61608 61614
all 61615
= 3170 2334
imp 61617 89
all 61618
imp 61619 89
+ 3286 305
= 61621 536
+ 42257 17
= 61623 536
imp 61624 225
imp 61622 61625
imp 61620 61626
all 61627
all 61628
= 304 2039
imp 61630 89
all 61631
imp 61632 89
+ 3252 133
= 61634 1039
+ 11418 17
= 61636 1039
imp 61637 225
imp 61635 61638
imp 61633 61639
all 61640
all 61641
all 61642
all 49686
spec 324 305 3859
spec 61644 148 61645
spec 61643 17 61646
spec 61629 133 61647
spec 61616 1 61648
spec 61604 5 61649
mp 61593 61650 3859
mp 316 61651 3859
mp 313 61652 3859
mp 129 61589 61653
= 2499 474
imp 61655 89
all 61656
imp 61657 89
= 61581 473
= 61583 473
imp 61660 752
imp 61659 61661
imp 61658 61662
= 3170 1271
imp 61664 89
all 61665
imp 61666 89
+ 1830 305
= 61668 479
+ 42083 148
= 61670 479
imp 61671 225
imp 61669 61672
imp 61667 61673
all 61674
= 3097 2334
imp 61676 89
all 61677
imp 61678 89
+ 3286 473
= 61680 536
imp 61681 61625
imp 61679 61682
all 61683
all 61684
spec 61643 133 61646
spec 61685 17 61686
spec 61675 5 61687
spec 61663 1 61688
mp 310 61689 3859
mp 313 61690 3859
mp 316 61691 3859
mp 225 61654 61692
subst 1320 5 1 61693 30753
subst 1331 1 5 61694 35036
refl 61318
law 61696
subst 61585 5 1 61695 61697
= 1 61598
refl 315
law 61700
subst 61699 315 305 3859 61701
subst 20089 315 61318 61698 61702
subst 61582 305 61318 61703 3859
mp 61575 61580 61704
mp 60374 3859 61705
intro 61706
gen 61707
mp 61574 3859 61708
intro 61709
dne 61710
mp 37 3859 61711
intro 61712
gen 61713
mp 335 3859 61714
intro 61715
dne 61716
intro 61717
mp 348 3859 3859
intro 61719
intro 61720
mp 350 3859 61721
intro 61722
dne 61723
mp 348 61718 61724
intro 61725
mp 350 3859 61394
intro 61727
dne 61728
mp 343 61726 61729
intro 61730
mp 351 61731 3859
intro 61732
mp 336 3859 3859
intro 61734
intro 61735
mp 338 3859 61736
intro 61737
dne 61738
mp 336 61733 61739
intro 61740
intro 51750
intro 61742
mp 338 3859 61743
intro 61744
dne 61745
mp 330 61741 61746
intro 61747
mp 339 61748 3859
intro 61749
intro 61750
gen 61751
gen 61752
gen 61753
gen 61754
mp 357 61572 61755
intro 61756
s 61581
+ 61758 1
= 61759 61581
imp 61760 89
all 61761
imp 61762 89
spec 202 312 3859
+ 61598 1
= 61765 61581
imp 61766 89
all 61767
imp 61768 89
= 61759 61598
imp 61770 89
all 61771
imp 61772 89
+ 60995 305
s 61774
+ 61775 1
+ 29446 148
= 61776 61777
imp 61778 89
all 61779
imp 61780 89
+ 61777 1
= 61782 5
imp 61783 89
all 61784
imp 61785 89
= 61776 5
imp 61787 89
all 61788
imp 61789 89
imp 61786 61790
imp 61781 61791
+ 46726 473
s 61793
+ 61794 1
= 61795 17
imp 61796 89
all 61797
imp 61798 89
= 61795 5
imp 61800 89
all 61801
imp 61802 89
imp 129 61803
imp 61799 61804
all 61805
s 312
spec 146 61807 3859
spec 61806 315 61808
spec 61792 312 61809
+ 58969 306
+ 61811 1
= 61812 61598
imp 61813 89
all 61814
imp 61815 89
= 61759 61811
imp 61817 89
all 61818
imp 61819 89
+ 60995 474
= 61776 61821
imp 61822 89
all 61823
imp 61824 89
+ 61821 1
= 61826 5
imp 61827 89
all 61828
imp 61829 89
imp 61830 61790
imp 61825 61831
spec 61806 61354 61808
spec 61832 315 61833
+ 58969 303
+ 61835 1
= 61836 61811
imp 61837 89
all 61838
imp 61839 89
= 61759 61835
imp 61841 89
all 61842
imp 61843 89
+ 60995 306
= 61776 61845
imp 61846 89
all 61847
imp 61848 89
+ 61845 1
= 61850 5
imp 61851 89
all 61852
imp 61853 89
imp 61854 61790
imp 61849 61855
+ 311 326
spec 61806 61857 61808
spec 61856 61354 61858
= 61807 61857
= 61758 1
imp 61861 61790
spec 131 61807 3859
spec 61862 61857 61863
= 1 61835
addS 311 133
law 61866
refl 61857
law 61868
subst 61865 61857 61807 61867 61869
mp 61860 61864 61870
mp 61844 61859 61871
+ 58969 1
= 61873 58969
imp 61874 89
all 61875
imp 61876 89
+ 60995 1
= 61878 60995
imp 61879 89
all 61880
imp 61881 89
+ 60995 5
= 61850 61883
imp 61884 89
all 61885
imp 61886 89
imp 49813 61887
imp 61882 61888
+ 46726 1
= 61890 46726
imp 61891 89
all 61892
imp 61893 89
+ 46726 17
+ 61895 1
+ 46726 5
= 61896 61897
imp 61898 89
all 61899
imp 61900 89
imp 129 61901
imp 61894 61902
all 61903
+ 54058 1
= 61905 133
imp 61906 89
all 61907
imp 61908 89
+ 54058 17
+ 61910 1
= 61911 156
imp 61912 89
all 61913
imp 61914 89
imp 129 61915
imp 61909 61916
all 61917
all 61918
spec 165 311 3859
spec 61919 311 61920
spec 61904 326 61921
spec 61889 303 61922
spec 107 311 3859
mp 61877 61923 61924
mp 310 61925 3859
mp 61840 61872 61926
mp 61820 61834 61927
+ 556 1
= 61929 61598
imp 61930 89
all 61931
imp 61932 89
= 61812 556
imp 61934 89
all 61935
imp 61936 89
= 61826 29446
imp 61938 89
all 61939
imp 61940 89
= 52369 5
imp 61942 89
all 61943
imp 61944 89
imp 61945 61830
imp 61941 61946
+ 46726 1271
+ 61948 1
= 61949 17
imp 61950 89
all 61951
imp 61952 89
= 61949 5
imp 61954 89
all 61955
imp 61956 89
imp 129 61957
imp 61953 61958
all 61959
spec 146 61354 3859
spec 61960 314 61961
spec 61947 315 61962
* 306 189
+ 61964 1
= 61965 556
imp 61966 89
all 61967
imp 61968 89
= 61812 61964
imp 61970 89
all 61971
imp 61972 89
* 474 326
= 61826 61974
imp 61975 89
all 61976
imp 61977 89
+ 61974 1
= 61979 5
imp 61980 89
all 61981
imp 61982 89
imp 61983 61830
imp 61978 61984
spec 61960 61350 61961
spec 61985 314 61986
= 61354 61350
= 61811 1
imp 61989 61830
spec 131 61354 3859
spec 61990 61350 61991
= 1 61964
mulS 303 5
law 61994
refl 61350
law 61996
subst 61993 61350 61354 61995 61997
mp 61988 61992 61998
mp 61973 61987 61999
= 61979 1830
imp 62001 89
all 62002
imp 62003 89
imp 4367 62004
imp 60994 62005
= 3097 1271
imp 62007 89
all 62008
imp 62009 89
= 52377 3286
imp 62011 89
all 62012
imp 62013 89
imp 129 62014
imp 62010 62015
all 62016
= 3088 133
imp 62018 89
all 62019
imp 62020 89
* 2334 17
+ 62022 1
= 62023 169
imp 62024 89
all 62025
imp 62026 89
imp 129 62027
imp 62021 62028
all 62029
all 62030
spec 178 303 3859
spec 62031 303 62032
spec 62017 6 62033
spec 62006 1 62034
mp 60990 62035 61028
mp 207 62036 3859
mp 61969 62000 62037
mp 61937 61963 62038
= 315 315
spec 61931 17 3859
mp 62040 62041 61701
intro 62042
mp 61933 62039 62043
mp 61816 61928 62044
mp 61773 61810 62045
= 315 312
= 61598 1
imp 62048 61786
spec 131 315 3859
spec 62049 312 62050
= 1 61581
refl 312
law 62053
subst 62052 312 305 3859 62054
subst 62048 305 312 62055 3859
mp 62047 62051 62056
mp 61769 62046 62057
mp 61763 61764 62058
intro 62059
imp 225 89
spec 301 1 3859
spec 300 5 62062
mp 62061 62063 3859
mp 207 62060 62064
intro 62065
dne 62066
intro 62067
intro 62068
intro 62069
gen 62070
gen 62071
gen 62072
gen 62073
gen 62074
gen 62075
mp 325 61757 62076
intro 62077
imp 1331 89
spec 230 5 57726
mp 225 62080 51459
spec 45877 1 45878
subst 1331 1 5 3859 35036
mp 125 62082 62083
mp 129 3859 62084
intro 62085
mp 62079 62081 62086
intro 62087
gen 62088
gen 62089
mp 302 62078 62090
intro 62091
= 274 134
= 17829 13
imp 62094 286
= 23038 13
imp 62096 45481
all 62097
spec 46 17 3859
spec 62098 1 62099
spec 62095 133 62100
= 13 47841
subst 17807 133 5 3859 17809
subst 1320 5 133 62103 30753
refl 134
law 62105
subst 62102 133 5 62104 62106
subst 51391 8 134 62107 3859
mp 62093 62101 62108
mp 287 46753 62109
intro 62110
intro 62111
+ 275 5
= 276 62113
spec 49752 275 49758
+ 59111 17
+ 259 17
= 62116 62117
= 1 18
subst 51338 274 8 3859 51341
refl 8
law 62121
subst 62119 8 274 62120 62122
refl 62113
law 62124
subst 62118 274 8 62123 62125
subst 11178 278 62113 62126 3859
mp 62114 62115 62127
mp 286 62112 62128
intro 62129
= 252 25
imp 46763 62131
= 3435 8
imp 11134 62133
all 62134
= 11142 8
imp 11145 62136
all 62137
all 62138
spec 284 133 3859
spec 62139 17 62140
spec 62135 5 62141
spec 62132 1 62142
mp 279 62143 3859
mp 280 62130 62144
intro 62145
gen 62146
gen 62147
gen 62148
gen 62149
mp 295 62092 62150
intro 62151
= 30119 18
imp 62153 89
all 62154
imp 62155 89
imp 62156 89
= 2340 260
imp 62158 89
all 62159
imp 62160 89
= 45504 5
imp 62162 89
all 62163
imp 62164 89
imp 45529 89
imp 62165 62166
spec 210 278 3859
spec 62167 276 62168
s 18
+ 62170 1
= 62171 252
imp 62172 89
all 62173
imp 62174 89
s 274
+ 62176 1
= 62177 887
imp 62178 89
all 62179
imp 62180 89
* 887 887
+ 62182 305
= 45504 62183
imp 62184 89
all 62185
imp 62186 89
imp 62181 62187
= 47788 18
imp 62189 89
all 62190
imp 62191 89
s 11588
+ 62193 1
= 62194 264
imp 62195 89
all 62196
imp 62197 89
imp 62192 62198
all 62199
all 62200
spec 272 5 3859
spec 62201 1 62202
spec 270 133 62203
spec 62188 17 62204
= 8 274
imp 62206 89
= 19 252
imp 62208 89
all 62209
imp 62210 89
= 18 1
imp 62212 89
= 62177 5
imp 62214 89
all 62215
imp 62216 89
imp 62213 62217
imp 3511 62218
spec 231 8 3859
spec 62219 274 62220
imp 30628 89
= 8 3435
imp 62223 89
all 62224
imp 62225 89
imp 62222 62226
spec 227 274 3859
spec 62227 8 62228
mp 62157 62229 3859
mp 62211 62221 62230
subst 62119 8 274 3859 62122
mp 280 3859 62232
intro 62233
mp 62207 62231 62234
mp 62175 62205 62235
mp 62161 62169 62236
= 1 260
refl 276
law 62239
subst 62238 276 278 3859 62240
mp 45470 62237 62241
mp 89 3859 62242
intro 62243
= 46798 5
imp 62245 89
all 62246
imp 62247 89
imp 62248 11179
spec 210 276 3859
spec 62249 278 62250
s 3435
+ 62252 1
= 62253 156
imp 62254 89
all 62255
imp 62256 89
* 156 156
+ 62258 133
= 46798 62259
imp 62260 89
all 62261
imp 62262 89
imp 62257 62263
s 13398
+ 62265 1
= 62266 18
imp 62267 89
all 62268
imp 62269 89
= 45139 264
imp 62271 89
all 62272
imp 62273 89
imp 62270 62274
all 62275
s 55823
+ 62277 1
= 62278 18
imp 62279 89
all 62280
imp 62281 89
* 55823 55823
+ 62283 479
s 62284
+ 62285 1
= 62286 264
imp 62287 89
all 62288
imp 62289 89
imp 62282 62290
all 62291
all 62292
spec 272 133 3859
spec 62293 17 62294
spec 62276 5 62295
spec 62264 1 62296
imp 280 89
imp 51391 89
= 62253 5
imp 62300 89
all 62301
imp 62302 89
imp 62299 62303
imp 30628 62304
spec 231 274 3859
spec 62305 8 62306
mp 62156 62307 3859
mp 62298 62308 3859
mp 258 62297 62309
mp 268 62251 62310
mp 279 62311 3859
mp 89 3859 62312
intro 62313
mp 62157 62244 62314
intro 62315
dne 62316
intro 62317
dne 62318
intro 62319
gen 62320
gen 62321
gen 62322
gen 62323
mp 285 62152 62324
intro 62325
+ 259 252
s 62327
+ 62328 1
= 62329 264
imp 62330 89
all 62331
imp 62332 89
= 262 62328
imp 62334 89
all 62335
imp 62336 89
+ 3436 3435
s 62338
= 46798 62339
imp 62340 89
all 62341
imp 62342 89
+ 62339 1
= 62344 5
imp 62345 89
all 62346
imp 62347 89
imp 62348 62248
imp 62343 62349
= 45139 17
imp 62351 89
all 62352
imp 62353 89
= 45139 5
imp 62355 89
all 62356
imp 62357 89
imp 129 62358
imp 62354 62359
all 62360
+ 275 274
s 62362
spec 146 45503 3859
spec 62361 62363 62364
spec 62350 278 62365
+ 260 1
= 62367 62327
imp 62368 89
all 62369
imp 62370 89
+ 3437 1
= 62372 5
imp 62373 89
all 62374
imp 62375 89
= 46798 6
imp 62377 89
all 62378
imp 62379 89
imp 62376 62380
spec 196 276 3859
spec 62381 62362 62382
= 149 252
imp 62384 89
all 62385
imp 62386 89
+ 259 1
= 62388 259
imp 62389 89
all 62390
imp 62391 89
+ 3436 1
= 62393 3436
imp 62394 89
all 62395
imp 62396 89
+ 3436 5
= 62372 62398
imp 62399 89
all 62400
imp 62401 89
imp 29503 62402
imp 62397 62403
+ 13399 1
= 62405 13399
imp 62406 89
all 62407
imp 62408 89
+ 13399 17
+ 62410 1
+ 13399 5
= 62411 62412
imp 62413 89
all 62414
imp 62415 89
imp 129 62416
imp 62409 62417
all 62418
+ 11530 1
= 62420 133
imp 62421 89
all 62422
imp 62423 89
+ 11530 17
+ 62425 1
= 62426 156
imp 62427 89
all 62428
imp 62429 89
imp 129 62430
imp 62424 62431
all 62432
all 62433
spec 165 275 3859
spec 62434 275 62435
spec 62419 133 62436
spec 62404 274 62437
spec 107 275 3859
mp 62392 62438 62439
= 4215 887
imp 62441 89
all 62442
imp 62443 89
spec 118 133 3859
spec 62444 17 62445
mp 62387 62440 62446
mp 62371 62383 62447
mp 62337 62366 62448
* 253 253
+ 62450 1
= 62451 264
imp 62452 89
all 62453
imp 62454 89
= 62329 62450
imp 62456 89
all 62457
imp 62458 89
* 62252 62252
= 62344 62460
imp 62461 89
all 62462
imp 62463 89
+ 62460 1
= 62465 5
imp 62466 89
all 62467
imp 62468 89
imp 62469 62348
imp 62464 62470
+ 13399 13398
s 62472
+ 62473 1
= 62474 17
imp 62475 89
all 62476
imp 62477 89
= 62474 5
imp 62479 89
all 62480
imp 62481 89
imp 129 62482
imp 62478 62483
all 62484
* 62176 62176
spec 146 62363 3859
spec 62485 62486 62487
spec 62471 278 62488
+ 62363 274
= 62490 62486
spec 62457 274 3859
+ 62328 252
= 62493 1
+ 133 56597
+ 133 62495
+ 1741 62496
+ 1741 62497
+ 57844 62498
+ 17 62499
+ 17 62500
+ 51 62501
= 1 62450
= 62450 1
+ 51 17803
* 62505 62505
+ 51 17918
* 62507 62507
= 62508 1
+ 1741 62495
+ 1741 62510
+ 57844 62511
+ 17 62512
+ 62505 62513
+ 148 56618
+ 47897 62515
+ 47897 62516
+ 56597 62517
+ 133 62518
+ 62507 62519
= 62520 1
+ 17803 62513
+ 51 62522
+ 17918 62519
+ 51 62524
= 62525 421
= 62524 1
+ 133 62513
+ 17 62528
+ 148 62519
+ 133 62530
= 62531 134
= 62530 1
+ 133 62512
+ 17 62534
+ 148 62518
+ 133 62536
= 62537 134
= 62536 1
+ 133 62511
+ 57844 62540
+ 148 62517
+ 56597 62542
+ 56597 1
= 62543 62544
= 62542 1
+ 133 62510
+ 1741 62547
+ 148 62516
+ 47897 62549
= 62550 56667
+ 148 56667
+ 47897 149
= 62552 62553
spec 56400 1741 56401
spec 62554 62495 62555
refl 62548
law 62557
subst 62551 62547 62497 62556 62558
spec 62554 62510 62555
subst 62546 62548 62498 62559 62560
refl 62541
law 62562
subst 62545 62540 62498 62561 62563
+ 148 62544
+ 56597 149
= 62565 62566
spec 56400 57844 56401
spec 62567 62511 62568
subst 62539 62541 62499 62564 62569
refl 62535
law 62571
subst 62538 62534 62499 62570 62572
+ 148 134
+ 133 149
= 62574 62575
spec 56400 17 56401
spec 62576 62512 62577
subst 62533 62535 62500 62573 62578
refl 62529
law 62580
subst 62532 62528 62500 62579 62581
= 18005 62575
spec 52835 133 52836
spec 62583 62513 62584
subst 62527 62529 62501 62582 62585
refl 62523
law 62587
subst 62526 62522 62501 62586 62588
+ 62507 1
+ 51 18005
= 62590 62591
spec 57887 17803 57888
spec 62592 62513 62593
subst 62521 62523 62502 62589 62594
* 51 62505
* 17803 62505
+ 62596 62597
* 51 62507
* 17918 62507
+ 62599 62600
= 62601 1
+ 62505 62597
+ 62507 62600
= 62604 62590
= 62600 1
+ 57844 1741
+ 17 62607
+ 62608 62510
+ 56597 47897
+ 133 62610
+ 62611 62516
= 62612 1
+ 62607 62510
+ 17 62614
+ 62610 62516
+ 133 62616
= 62617 134
+ 62610 1
+ 56597 56667
= 62619 62620
+ 56618 5
+ 62622 1
+ 56618 8
= 62623 62624
all 62625
spec 23 57844 3859
spec 62626 1741 62627
spec 62621 62510 62628
refl 62615
law 62630
subst 62618 62614 62512 62629 62631
+ 62611 1
+ 133 62619
= 62633 62634
spec 52835 62607 52836
spec 62635 62510 62636
subst 62613 62615 62513 62632 62637
* 17 62505
* 133 62505
+ 62639 62640
* 133 62507
* 148 62507
+ 62642 62643
= 62644 1
+ 62608 62640
+ 62611 62643
= 62647 62633
= 62643 1
+ 1741 56597
+ 133 62650
spec 62554 56597 62555
* 133 17803
+ 31215 62653
* 148 17918
+ 34942 62655
= 62656 1
+ 133 62653
+ 148 62655
= 62659 149
= 62655 1
+ 780 56597
+ 1600 56618
+ 1 56618
= 62663 62664
refl 62662
law 62666
subst 62665 780 1741 48526 62667
* 148 134
+ 1600 1506
= 62669 62670
spec 58718 17 58719
spec 62671 133 62672
subst 62661 62662 62650 62668 62673
refl 62658
law 62675
subst 62660 62653 62650 62674 62676
+ 1 62655
= 62656 62678
spec 53 133 3859
refl 62654
law 62681
subst 62679 31215 133 62680 62682
subst 62657 62658 62651 62677 62683
* 148 421
+ 34942 1506
= 62685 62686
spec 58718 51 58719
spec 62687 17803 62688
subst 62649 62654 62651 62684 62689
subst 62649 62651 62510 62652 62690
refl 62646
law 62692
subst 62648 62640 62510 62691 62693
+ 1 62643
= 62644 62695
= 62642 1
* 17 17803
+ 31174 62698
* 133 17918
+ 31215 62700
= 62701 1
+ 17 62698
+ 133 62700
= 62704 134
* 133 134
+ 56597 726
= 62706 62707
spec 56800 17 56801
spec 62708 133 62709
refl 62703
law 62711
subst 62705 62698 62607 62710 62712
+ 1 62700
= 62701 62714
refl 62699
law 62716
subst 62715 31174 17 47961 62717
subst 62702 62703 62608 62713 62718
spec 56796 17803 56802
subst 62697 62699 62608 62719 62720
refl 62641
law 62722
subst 62696 62639 62608 62721 62723
subst 62645 62646 62609 62694 62724
* 17918 1
+ 726 1506
= 62726 62727
* 47841 1
+ 1506 59
= 62729 62730
all 62731
spec 80 17 3859
spec 62732 133 62733
spec 62728 62505 62734
subst 62606 62641 62609 62725 62735
subst 62606 62609 62513 62638 62736
refl 62603
law 62738
subst 62605 62597 62513 62737 62739
+ 1 62600
= 62601 62741
= 62599 1
* 51 17803
+ 35038 62744
* 51 17918
+ 35038 62746
= 62747 1
+ 51 62744
+ 51 62746
= 62750 421
= 62746 1
+ 17856 2952
+ 2952 34980
= 62754 1
+ 17 2952
+ 133 34980
= 62757 134
refl 62756
law 62759
subst 62758 2952 133 55567 62760
+ 1 34980
= 62754 62762
refl 62753
law 62764
subst 62763 17856 17 17861 62765
subst 62755 62756 17803 62761 62766
* 51 134
+ 2952 55
= 62768 62769
spec 57355 17 57356
spec 62770 133 62771
subst 62752 62753 17803 62767 62772
refl 62749
law 62774
subst 62751 62744 17803 62773 62775
+ 1 62746
= 62747 62777
refl 62745
law 62779
subst 62778 35038 51 35045 62780
subst 62748 62749 62505 62776 62781
spec 58012 17803 58013
subst 62743 62745 62505 62782 62783
refl 62598
law 62785
subst 62742 62596 62505 62784 62786
subst 62602 62603 62514 62740 62787
* 62507 1
+ 55 62726
= 62789 62790
spec 17868 17803 17869
spec 62791 62505 62792
subst 62509 62598 62514 62788 62793
subst 62509 62514 62502 62595 62794
* 62505 62176
* 62507 253
= 62797 62789
= 253 1
+ 17803 51
+ 17918 51
= 62801 1
+ 17 45971
spec 52815 133 52821
+ 17 52327
+ 133 52329
= 62806 134
refl 62805
law 62808
subst 62807 52327 45971 52328 62809
spec 62583 51 62584
subst 62802 62805 62803 62810 62811
subst 62802 62803 62505 62804 62812
s 17803
= 1 62801
+ 17803 0
s 62816
+ 17918 0
s 62818
= 62819 214
add0 17803
law 62821
refl 62817
law 62823
subst 62820 62816 17803 62822 62824
addS 17803 0
law 62826
subst 62802 62817 62814 62825 62827
refl 62800
law 62829
subst 62815 62800 62814 62828 62830
= 253 214
refl 62176
law 62833
subst 62832 274 17803 51339 62834
subst 62799 62814 62800 62831 62835
subst 62799 62800 62505 62813 62836
refl 62796
law 62838
subst 62798 62176 62505 62837 62839
* 1 253
= 62450 62841
refl 62486
law 62843
subst 62842 62176 62505 62837 62844
subst 62504 62796 62506 62840 62845
subst 62504 62506 62502 62795 62846
subst 62503 62486 62502 62847 62844
+ 51 62513
+ 62849 17803
+ 51 62519
+ 62851 17918
= 62852 1
+ 62513 17803
+ 51 62854
+ 62519 17918
+ 51 62856
= 62857 421
= 62856 1
+ 62512 17803
+ 17 62860
+ 62518 17918
+ 133 62862
= 62863 134
= 62862 1
+ 17 62498
+ 57844 62866
+ 56597 134
+ 133 62544
= 62868 62869
+ 56618 1
+ 5 62871
= 62624 62872
all 62873
spec 34 57844 3859
spec 62874 17 62875
spec 62870 62498 62876
+ 62511 17803
+ 57844 62878
+ 62517 17918
+ 56597 62880
= 62881 62544
= 62880 1
+ 17 62497
+ 1741 62884
+ 47897 134
= 62886 56676
spec 57164 17 57165
spec 62887 62497 62888
+ 62510 17803
+ 1741 62890
+ 62516 17918
+ 47897 62892
= 62893 56667
= 62892 1
+ 17 62496
+ 1741 62896
spec 62887 62496 62888
+ 62495 17803
+ 1741 62899
+ 62515 17918
+ 47897 62901
= 62902 56667
= 62901 1
+ 17 62495
+ 133 62905
spec 62576 62495 62577
+ 56597 17803
+ 133 62908
+ 56618 17918
+ 148 62910
= 62911 149
= 62910 1
+ 56597 133
+ 17 62914
+ 56618 148
+ 133 62916
= 62917 134
= 62871 62664
spec 15 56597 3859
spec 62919 133 62920
refl 62915
law 62922
subst 62918 62914 62495 62921 62923
+ 56618 134
+ 133 62871
= 62925 62926
+ 56688 8
+ 56688 1
+ 5 62929
= 62928 62930
all 62931
spec 34 56597 3859
spec 62932 17 62933
spec 62927 133 62934
subst 62913 62915 62905 62924 62935
refl 62909
law 62937
subst 62912 62908 62905 62936 62938
+ 62515 1
+ 148 62871
= 62940 62941
= 51286 56397
all 62943
spec 23 133 3859
spec 62944 56597 62945
spec 62942 17803 62946
subst 62904 62909 62906 62939 62947
subst 62904 62906 62896 62907 62948
refl 62900
law 62950
subst 62903 62899 62896 62949 62951
+ 62516 1
+ 47897 62940
= 62953 62954
+ 48190 5
+ 62956 1
= 62957 57160
all 62958
spec 23 1741 3859
spec 62959 62495 62960
spec 62955 17803 62961
subst 62895 62900 62897 62952 62962
subst 62895 62897 62884 62898 62963
refl 62891
law 62965
subst 62894 62890 62884 62964 62966
+ 62517 1
+ 47897 62953
= 62968 62969
spec 62959 62510 62960
spec 62970 17803 62971
subst 62883 62891 62885 62967 62972
subst 62883 62885 62866 62889 62973
refl 62879
law 62975
subst 62882 62878 62866 62974 62976
+ 62518 1
+ 56597 62968
= 62978 62979
spec 62626 62511 62627
spec 62980 17803 62981
subst 62865 62879 62867 62977 62982
subst 62865 62867 62500 62877 62983
refl 62861
law 62985
subst 62864 62860 62500 62984 62986
+ 62519 1
+ 133 62978
= 62988 62989
spec 52835 62512 52836
spec 62990 17803 62991
subst 62859 62861 62501 62987 62992
refl 62855
law 62994
subst 62858 62854 62501 62993 62995
+ 62851 1
+ 51 62988
= 62997 62998
spec 57887 62513 57888
spec 62999 17803 63000
subst 62853 62855 62502 62996 63001
+ 62849 274
+ 62851 252
= 63004 62997
refl 63003
law 63006
subst 63005 274 17803 51339 63007
+ 1 252
= 62493 63009
= 62328 1
+ 62513 51
+ 62519 51
= 63013 1
+ 51 62512
+ 17 63015
spec 52815 62512 52821
+ 62512 51
+ 17 63018
+ 62518 51
+ 133 63020
= 63021 134
= 63020 1
+ 51 62511
+ 57844 63024
+ 56597 421
+ 51 62544
= 63026 63027
spec 62874 51 62875
spec 63028 62511 63029
+ 62511 51
+ 57844 63031
+ 62517 51
+ 56597 63033
= 63034 62544
= 63033 1
+ 51 62510
+ 1741 63037
+ 47897 421
+ 51 56667
= 63039 63040
spec 57164 51 57165
spec 63041 62510 63042
+ 62510 51
+ 1741 63044
+ 62516 51
+ 47897 63046
= 63047 56667
= 63046 1
+ 51 62495
+ 1741 63050
spec 63041 62495 63042
+ 62495 51
+ 1741 63053
+ 62515 51
+ 47897 63055
= 63056 56667
= 63055 1
+ 51 56597
+ 133 63059
+ 148 421
+ 51 149
= 63061 63062
spec 56400 51 56401
spec 63063 56597 63064
+ 56597 51
+ 133 63066
+ 56618 51
+ 148 63068
= 63069 149
spec 62919 51 62920
refl 63067
law 63072
subst 63070 63066 63059 63071 63073
spec 62942 51 62946
subst 63058 63067 63060 63074 63075
subst 63058 63060 63050 63065 63076
refl 63054
law 63078
subst 63057 63053 63050 63077 63079
spec 62955 51 62961
subst 63049 63054 63051 63080 63081
subst 63049 63051 63037 63052 63082
refl 63045
law 63084
subst 63048 63044 63037 63083 63085
spec 62970 51 62971
subst 63036 63045 63038 63086 63087
subst 63036 63038 63024 63043 63088
refl 63032
law 63090
subst 63035 63031 63024 63089 63091
spec 62980 51 62981
subst 63023 63032 63025 63092 63093
subst 63023 63025 63015 63030 63094
refl 63019
law 63096
subst 63022 63018 63015 63095 63097
spec 62990 51 62991
subst 63014 63019 63016 63098 63099
subst 63014 63016 62849 63017 63100
s 62513
= 1 63013
+ 62513 0
s 63104
+ 62519 0
s 63106
= 63107 214
add0 62513
law 63109
refl 63105
law 63111
subst 63108 63104 62513 63110 63112
addS 62513 0
law 63114
subst 63014 63105 63102 63113 63115
refl 63012
law 63117
subst 63103 63012 63102 63116 63118
= 62328 214
= 62327 1
+ 1741 62650
+ 57844 63122
+ 63123 17803
+ 47897 56618
+ 47897 63125
+ 56597 63126
+ 63127 17918
= 63128 1
+ 17 62511
+ 57844 63130
spec 62870 62511 62876
+ 63122 17803
+ 57844 63133
+ 63126 17918
+ 56597 63135
= 63136 62544
= 63135 1
+ 17 62510
+ 1741 63139
spec 62887 62510 62888
+ 62650 17803
+ 1741 63142
+ 63125 17918
+ 47897 63144
= 63145 56667
= 63144 1
+ 1741 62905
spec 62887 62495 62888
+ 1741 62908
+ 47897 62910
= 63151 56667
refl 63150
law 63153
subst 63152 62908 62905 62936 63154
+ 63125 1
+ 47897 62871
= 63156 63157
spec 62959 56597 62960
spec 63158 17803 63159
subst 63147 63150 63148 63155 63160
subst 63147 63148 63139 63149 63161
refl 63143
law 63163
subst 63146 63142 63139 63162 63164
+ 63126 1
+ 47897 63156
= 63166 63167
spec 62959 62650 62960
spec 63168 17803 63169
subst 63138 63143 63140 63165 63170
subst 63138 63140 63130 63141 63171
refl 63134
law 63173
subst 63137 63133 63130 63172 63174
+ 63127 1
+ 56597 63166
= 63176 63177
spec 62626 63122 62627
spec 63178 17803 63179
subst 63129 63134 63131 63175 63180
subst 63129 63131 62513 63132 63181
+ 63123 274
+ 63127 252
= 63184 63176
refl 63183
law 63186
subst 63185 274 17803 51339 63187
= 62327 63009
= 259 1
* 17803 17803
* 17918 17918
= 63192 1
+ 62607 62650
spec 62621 62650 62628
+ 62698 62653
+ 62700 62655
= 63197 1
+ 62607 62653
+ 62610 62655
= 63200 62619
refl 63199
law 63202
subst 63201 62653 62650 62674 63203
= 63197 62678
refl 63196
law 63206
subst 63205 62698 62607 62710 63207
subst 63198 63199 63194 63204 63208
spec 62728 17803 62734
subst 63193 63196 63194 63209 63210
subst 63193 63194 63123 63195 63211
* 17803 274
* 17918 252
= 63214 62726
refl 63213
law 63216
subst 63215 274 17803 51339 63217
* 1 252
= 259 63219
refl 275
law 63221
subst 63220 274 17803 51339 63222
subst 63190 63213 63191 63218 63223
subst 63190 63191 63123 63212 63224
refl 62362
law 63226
subst 63189 275 63123 63225 63227
subst 63121 63183 63124 63188 63228
subst 63121 63124 62513 63182 63229
refl 62363
law 63231
subst 63120 62362 62513 63230 63232
subst 63011 63102 63012 63119 63233
subst 63011 63012 62849 63101 63234
refl 62490
law 63236
subst 63010 62363 62849 63235 63237
subst 62494 63003 62850 63008 63238
subst 62494 62850 62502 63002 63239
subst 62494 62502 62486 62848 63240
mp 62491 62492 63241
intro 63242
mp 62459 62489 63243
+ 263 1
= 63245 264
imp 63246 89
all 63247
imp 63248 89
= 62451 263
imp 63250 89
all 63251
imp 63252 89
= 62465 275
imp 63254 89
all 63255
imp 63256 89
+ 275 1
= 63258 5
imp 63259 89
all 63260
imp 63261 89
imp 63262 62469
imp 63257 63263
* 62265 62265
+ 63265 1
= 63266 17
imp 63267 89
all 63268
imp 63269 89
= 63266 5
imp 63271 89
all 63272
imp 63273 89
imp 129 63274
imp 63270 63275
all 63276
spec 146 62486 3859
spec 63277 277 63278
spec 63264 278 63279
= 62253 274
imp 63281 89
all 63282
imp 63283 89
* 274 5
= 62465 63285
imp 63286 89
all 63287
imp 63288 89
imp 62303 63289
imp 63284 63290
= 62266 252
imp 63292 89
all 63293
imp 63294 89
* 62265 17
+ 63296 1
* 252 5
= 63297 63298
imp 63299 89
all 63300
imp 63301 89
imp 129 63302
imp 63295 63303
all 63304
s 4661
+ 63306 1
= 63307 133
imp 63308 89
all 63309
imp 63310 89
* 63306 17
+ 63312 1
= 63313 169
imp 63314 89
all 63315
imp 63316 89
imp 129 63317
imp 63311 63318
all 63319
all 63320
spec 178 62176 3859
spec 63321 8 63322
spec 63305 62176 63323
spec 63291 8 63324
mp 258 63325 3859
mp 258 63326 3859
mp 63253 63280 63327
= 63258 62113
imp 63329 89
all 63330
imp 63331 89
spec 118 277 3859
spec 63332 5 63333
mp 63249 63328 63334
mp 62455 63244 63335
mp 62333 62449 63336
intro 63337
gen 63338
gen 63339
gen 63340
gen 63341
mp 273 62326 63342
intro 63343
imp 138 89
= 242 241
= 241 48404
imp 63347 48821
imp 58386 63348
= 48404 242
imp 63350 286
imp 3384 63351
all 63352
spec 247 5 3859
spec 63353 17 63354
spec 63349 1 63355
imp 59942 795
spec 227 17 3859
spec 63357 5 63358
mp 63345 63359 3859
mp 806 63356 63360
* 133 6
= 1 63362
refl 241
law 63364
subst 63363 241 242 3859 63365
mp 63346 63361 63366
subst 1320 5 17 63367 30753
mp 37 3859 63368
intro 63369
= 48404 241
imp 63371 60374
imp 153 63372
* 148 214
= 63374 242
imp 63375 45481
imp 47731 63376
all 63377
spec 247 17 3859
spec 63378 5 63379
spec 63373 1 63380
mp 138 63381 3859
mp 243 63382 3859
mp 37 3859 63383
intro 63384
mp 63345 63370 63385
intro 63386
dne 63387
intro 63388
gen 63389
gen 63390
gen 63391
mp 251 63344 63392
intro 63393
= 59557 0
= 148 149
= 1 52333
refl 49156
law 63398
subst 63397 49156 133 49158 63399
subst 63396 0 1 41247 63400
subst 11136 134 17 3859 63401
intro 63402
= 61356 0
= 56632 0
imp 63405 212
spec 239 64 3859
spec 63406 1 63407
+ 3561 5
= 63409 1
= 1 59951
mulS 1 5
law 63412
refl 59557
law 63414
subst 63411 59557 61356 63413 63415
subst 63410 59557 0 3859 63416
mp 63404 63408 63417
mp 212 63403 63418
intro 63419
+ 63362 59557
+ 63362 0
= 63421 63422
+ 1 59951
= 63424 17882
= 59951 0
imp 63425 63426
+ 1 59956
= 63428 13
= 59956 5
imp 63429 63430
all 63431
spec 46 59557 3859
spec 63432 0 63433
spec 63427 63362 63434
* 148 189
+ 63436 59951
= 63437 1
* 134 6
* 47841 189
= 63440 1
* 17 6
* 133 189
= 63443 1
+ 63436 0
= 1 63445
add0 63362
law 63447
refl 63422
law 63449
subst 63446 63422 63362 63448 63450
= 1 63436
refl 63362
law 63453
subst 63452 63362 63442 3859 63454
subst 63444 63362 63422 63451 63455
* 1 189
= 63440 63457
refl 63439
law 63459
subst 63458 134 17 3859 63460
subst 63441 63442 63422 63456 63461
+ 64 17822
+ 1 63463
= 1 63440
* 17829 17851
* 12195 45926
= 63467 1
+ 1 64
+ 63469 17822
+ 58651 1
+ 5 56632
= 63471 63472
spec 22 64 31771
spec 63473 17822 63474
* 1 17851
* 133 17851
+ 63476 63477
* 5 45926
* 148 45926
+ 63479 63480
= 63481 1
+ 63469 63477
+ 58651 63480
= 63484 63471
= 63480 1
+ 133 1307
spec 50413 1307 50414
+ 31215 169
+ 34942 167
= 63490 1
+ 133 169
+ 148 167
= 63493 149
refl 63492
law 63495
subst 63494 169 1307 48441 63496
= 63490 52313
refl 63489
law 63499
subst 63498 31215 133 62680 63500
subst 63491 63492 63487 63497 63501
spec 62687 5 62688
subst 63486 63489 63487 63502 63503
subst 63486 63487 17822 63488 63504
refl 63483
law 63506
subst 63485 63477 17822 63505 63507
+ 1 63480
= 63481 63509
= 63479 1
+ 52 64
+ 31164 3561
= 63513 17961
refl 63512
law 63515
subst 63514 52 1 31192 63516
spec 56078 5 56079
subst 63511 63512 63469 63517 63518
refl 63478
law 63520
subst 63510 63476 63469 63519 63521
subst 63482 63483 63470 63508 63522
* 12195 1
+ 59 1506
= 63524 63525
spec 79 133 56089
spec 63526 17851 63527
subst 63468 63478 63470 63523 63528
subst 63468 63470 63464 63475 63529
* 17829 6
* 12195 189
= 63532 63524
refl 63531
law 63534
subst 63533 6 17851 58424 63535
spec 50413 1 50414
subst 63458 134 17829 63537 63460
subst 63441 63531 63466 63536 63538
subst 63441 63466 63464 63530 63539
subst 63465 63439 63464 63540 63460
+ 17822 63469
+ 1736 148
+ 63543 58651
= 63544 1
+ 64 133
+ 1 63546
+ 1307 63547
+ 3561 148
+ 5 63549
+ 1736 63550
= 63551 1
+ 1307 63546
+ 1 63553
+ 1736 63549
+ 5 63555
= 63556 8
+ 1736 56632
+ 3561 52159
= 63558 63559
spec 58824 64 58825
spec 63560 133 63561
refl 63554
law 63563
subst 63557 63553 63463 63562 63564
spec 58824 1 58825
spec 57875 63546 63566
subst 63552 63554 63464 63565 63567
+ 133 63469
+ 1307 63569
+ 148 58651
+ 1736 63571
= 63572 52159
= 63571 1
+ 133 64
+ 1 63575
+ 148 3561
+ 5 63577
= 63578 8
spec 50413 64 50414
refl 63576
law 63581
subst 63579 63575 63546 63580 63582
spec 52818 64 56408
subst 63574 63576 63547 63583 63584
refl 63570
law 63586
subst 63573 63569 63547 63585 63587
+ 63543 1
+ 1736 149
= 63589 63590
+ 1074 5
+ 63592 1
= 63593 58820
all 63594
spec 23 1307 3859
spec 63595 133 63596
spec 63591 63469 63597
subst 63545 63570 63548 63588 63598
subst 63545 63548 63464 63568 63599
+ 17822 59557
+ 63543 59951
= 63602 63589
= 59951 1
= 59951 59
subst 63605 6 17851 58424 63415
subst 63604 63476 63469 63519 63606
refl 63601
law 63608
subst 63603 59557 63469 63607 63609
= 63437 63424
= 63436 1
= 63436 1506
subst 63613 6 17851 58424 63454
subst 63612 63477 17822 63505 63614
refl 63421
law 63616
subst 63611 63362 17822 63615 63617
subst 63438 63601 63542 63610 63618
subst 63438 63542 63464 63600 63619
subst 63438 63464 63439 63541 63620
subst 63438 63439 63422 63462 63621
mp 63423 63435 63622
mp 63395 63420 63623
mp 60374 3859 63624
intro 63625
gen 63626
mp 137 3859 63627
intro 63628
dne 63629
intro 63630
intro 63631
gen 63632
gen 63633
gen 63634
mp 248 63394 63635
intro 63636
+ 5 214
= 63638 0
= 214 0
imp 63639 63640
imp 238 63641
all 63642
= 17882 0
imp 63644 49891
ind 238
mp 63645 63646 49907
= 9 0
nz 8
law 63649
= 62170 1
+ 17 6
= 1 63652
addS 5 1
law 63654
refl 63638
law 63656
subst 63653 63638 9 63655 63657
subst 63651 63638 0 3859 63658
mp 63648 63650 63659
intro 63660
dne 63661
intro 63662
intro 63663
gen 63664
mp 63643 63647 63665
gen 63666
mp 240 63637 63667
intro 63668
spec 4380 1 4381
spec 48774 5 63670
spec 53900 1 53901
mp 129 63672 3859
mp 208 63673 3859
mp 207 63671 63674
mp 225 63675 3859
mp 53368 53369 63676
intro 63677
dne 63678
intro 63679
intro 63680
gen 63681
gen 63682
mp 236 63669 63683
intro 63684
mp 213 61414 3859
spec 1255 1 3859
+ 303 5
= 63688 1
= 1 154
refl 156
law 63691
subst 63690 156 17 3859 63692
subst 1381 17 156 63693 22935
= 63688 149
+ 51 17829
+ 133 214
+ 148 6
= 1 63698
= 63698 1
+ 148 17851
= 63701 1
+ 51 47841
= 63703 421
refl 52814
law 63705
subst 63704 134 17829 63537 63706
spec 63063 1 63064
subst 63702 52814 63696 63707 63708
= 63698 149
refl 63697
law 63711
subst 63710 214 421 17898 63712
subst 63700 52813 63696 63709 63713
subst 63699 63697 63696 63714 63712
+ 52301 5
= 63716 1
+ 52301 1
= 63718 63062
spec 57887 133 57888
spec 63719 1 63720
subst 63717 52814 63696 63707 63721
= 63688 13
refl 503
law 63724
subst 63723 326 45971 52345 63725
subst 63689 45972 63696 63722 63726
subst 63689 63696 63697 63715 63727
subst 63695 214 5 51703 63728
subst 63689 156 17 63694 63729
mp 48769 63687 63730
intro 63731
mp 1257 3859 63732
intro 63733
gen 63734
mp 217 63686 63735
intro 63736
dne 63737
mp 48772 3859 63738
intro 63739
= 133 134
subst 63741 0 1 41247 52565
subst 11129 25 5 3859 63742
mp 37 3859 63743
intro 63744
dne 63745
mp 48772 3859 63746
intro 63747
mp 213 63740 63748
intro 63749
dne 63750
mp 48772 3859 63751
intro 63752
gen 63753
mp 128 3859 63754
intro 63755
dne 63756
intro 63757
intro 63758
gen 63759
gen 63760
mp 232 63685 63761
intro 63762
imp 207 89
= 8 189
imp 63765 89
all 63766
imp 63767 89
imp 63764 63768
all 63769
imp 227 63770
all 63771
imp 112 89
imp 63773 1353
all 63774
ind 227
mp 112 3859 41241
intro 63777
dne 63778
intro 63779
gen 63780
mp 63775 63776 63781
spec 195 17 29524
spec 63357 1 3859
imp 971 49621
spec 196 17 3859
spec 63785 1 63786
mp 142 63787 3859
subst 4377 214 5 51703 63788
mp 48772 3859 63789
intro 63790
mp 760 63784 63791
mp 752 63783 63792
subst 3547 214 5 51703 63793
mp 48684 3859 63794
intro 63795
gen 63796
mp 217 63686 63797
intro 63798
dne 63799
mp 63768 3859 63800
intro 63801
spec 112 6 3859
subst 59875 0 1 41247 63803
mp 63768 3859 63804
intro 63805
mp 213 63802 63806
intro 63807
dne 63808
intro 63809
gen 63810
intro 63811
gen 63812
mp 63772 63782 63813
mp 228 63763 63814
intro 63815
imp 63640 89
= 6 214
imp 63818 89
all 63819
imp 63820 89
imp 63817 63821
imp 219 63822
all 63823
imp 49891 89
= 0 214
imp 63826 89
all 63827
imp 63828 89
imp 63825 63829
ind 219
mp 49891 3859 41256
intro 63832
dne 63833
intro 63834
mp 63830 63831 63835
= 214 214
spec 63819 1 3859
refl 214
law 63839
mp 63837 63838 63840
intro 63841
intro 63842
intro 63843
gen 63844
mp 63824 63836 63845
mp 220 63816 63846
intro 63847
mp 207 63671 3859
spec 130 5 31189
subst 1320 5 1 3859 30753
mp 1331 63850 63851
mp 225 63849 63852
mp 53368 53369 63853
intro 63854
intro 63855
gen 63856
gen 63857
mp 211 63848 63858
intro 63859
nz 1
law 63861
= 63638 17884
+ 1 6
= 63864 17882
= 6 0
imp 63865 63866
+ 1 189
= 63868 13
= 189 5
imp 63869 63870
all 63871
spec 46 214 3859
spec 63872 0 63873
spec 63867 5 63874
= 63652 1
= 1 52559
refl 17884
law 63878
subst 63877 17884 5 50333 63879
subst 58396 5 17884 63880 3859
+ 17 17851
= 63882 1
+ 17 421
= 63884 58404
spec 56245 51 56246
spec 63885 1 63886
subst 63883 57386 58393 58403 63887
= 63652 25
subst 63889 214 421 17898 63657
subst 63876 57385 58393 63888 63890
subst 63876 58393 7 58429 63891
subst 63876 7 17884 63881 63892
mp 63863 63875 63893
mp 63640 63862 63894
mp 89 3859 63895
intro 63896
gen 63897
mp 200 3859 63898
intro 63899
dne 63900
intro 63901
gen 63902
mp 203 63860 63903
intro 63904
spec 49645 1 3859
= 47817 214
= 1 156
refl 25
law 63909
subst 63908 25 5 3859 63910
subst 1320 5 25 63911 30753
= 47817 1
+ 51 42
s 25
= 1 47818
= 47818 1
+ 42 51
+ 50783 51
= 63919 1
+ 1 45926
spec 57387 17 57389
+ 1 52787
+ 5 52327
= 63924 8
refl 63923
law 63926
subst 63925 52787 45926 52788 63927
+ 50783 1
= 63929 56243
spec 22 17 31771
spec 63930 51 63931
subst 63920 63923 63921 63928 63932
subst 63920 63921 63914 63922 63933
s 42
= 1 63919
+ 42 0
s 63937
+ 50783 0
s 63939
= 63940 214
add0 42
law 63942
refl 63938
law 63944
subst 63941 63937 42 63943 63945
addS 42 0
law 63947
subst 63920 63938 63935 63946 63948
refl 63918
law 63950
subst 63936 63918 63935 63949 63951
= 47818 214
refl 63915
law 63954
subst 63953 25 42 50818 63955
subst 63917 63935 63918 63952 63956
subst 63917 63918 63914 63934 63957
subst 63916 63915 63914 63958 63955
+ 45971 5
= 63960 1
+ 51 156
= 63962 421
refl 58404
law 63964
subst 63963 25 42 50818 63965
= 45972 52814
spec 57887 17 57888
spec 63967 1 63968
subst 63961 58404 63914 63966 63969
= 47817 13
refl 190
law 63972
subst 63971 189 45926 52802 63973
subst 63913 45931 63914 63970 63974
subst 63913 63914 63915 63959 63975
subst 63907 25 5 63912 63976
mp 191 63906 63977
intro 63978
mp 49647 3859 63979
intro 63980
gen 63981
mp 128 3859 63982
intro 63983
dne 63984
intro 63985
gen 63986
gen 63987
mp 197 63905 63988
intro 63989
spec 151 1 3859
+ 134 5
= 63992 18
= 51275 134
= 47841 133
imp 63994 63995
= 54420 8
= 54419 5
imp 63997 63998
all 63999
spec 40 134 3859
spec 64000 17 64001
spec 63996 5 64002
+ 47841 17
= 64004 1
+ 1 50783
+ 154 5
= 1 64007
= 64007 1
+ 51070 5
= 64010 1
+ 5 17829
spec 32 133 56261
+ 17 47841
= 64014 25
refl 56243
law 64016
subst 64015 134 17829 63537 64017
+ 51070 1
+ 17 149
= 64019 64020
spec 55922 133 55923
spec 64021 1 64022
subst 64011 56243 64012 64018 64023
subst 64011 64012 64006 64013 64024
= 64007 13
refl 180
law 64027
subst 64026 156 50783 51095 64028
subst 64009 63929 64006 64025 64029
subst 64008 180 64006 64030 64028
+ 17829 5
+ 12195 17
= 64033 1
+ 1 156
+ 5 154
= 64036 8
refl 64035
law 64038
subst 64037 156 50783 51095 64039
+ 12195 1
= 64041 52817
spec 22 133 31771
spec 64042 5 64043
subst 64034 64035 64006 64040 64044
= 64004 42
refl 63992
law 64047
subst 64046 134 17829 63537 64048
subst 64005 64032 64006 64045 64049
subst 64005 64006 180 64031 64050
subst 64005 180 18 3859 64051
mp 63993 64003 64052
mp 135 63991 64053
intro 64054
mp 153 3859 64055
intro 64056
gen 64057
mp 183 3859 64058
intro 64059
dne 64060
intro 64061
gen 64062
gen 64063
gen 64064
mp 188 63990 64065
intro 64066
= 52242 167
imp 64068 89
all 64069
imp 64070 89
= 52253 1215
imp 64072 89
all 64073
imp 64074 89
+ 1307 1506
+ 1215 64076
= 64077 167
spec 64073 64076 3859
+ 1736 64
+ 52107 64080
= 64081 583
= 1 11142
refl 887
law 64084
subst 64083 887 148 3859 64085
subst 11011 148 887 64086 11013
* 11142 5
+ 1736 64088
+ 52107 64089
* 11142 1
= 64090 64091
= 1 47841
subst 64093 134 17 3859 62106
subst 1381 17 134 64094 22935
= 64090 1
+ 1307 1074
+ 35003 64097
+ 64 64098
* 887 134
* 11142 47841
= 1 64101
= 64101 1
* 12179 17829
+ 17 473
* 64105 12195
= 64106 1
+ 64 1307
+ 35003 1074
+ 64108 64109
+ 3561 1736
+ 599 34336
+ 64111 64112
= 64113 1
+ 1307 64109
+ 64 64115
+ 1736 64112
+ 3561 64117
= 64118 56632
+ 1736 55893
+ 599 52159
= 64120 64121
spec 58824 35003 58825
spec 64122 1074 64123
refl 64116
law 64125
subst 64119 64115 64098 64124 64126
+ 64111 1
= 64128 63559
spec 17946 1307 17947
spec 64129 64109 64130
subst 64114 64116 64099 64127 64131
* 5 17829
* 305 17829
+ 64133 64134
* 17 12195
* 473 12195
+ 64136 64137
= 64138 1
+ 64108 64134
+ 64111 64137
= 64141 64128
= 64137 1
+ 1473 1215
+ 34439 52107
= 64145 1
+ 35003 1215
+ 599 52107
= 64148 55893
refl 64147
law 64150
subst 64149 1215 1074 34491 64151
+ 1 52107
= 64145 64153
refl 64144
law 64155
subst 64154 1473 35003 37472 64156
subst 64146 64147 64109 64152 64157
spec 51510 1 51511
spec 34965 133 64159
subst 64143 64144 64109 64158 64160
refl 64140
law 64162
subst 64142 64134 64109 64161 64163
+ 1 64137
= 64138 64165
= 64136 1
+ 59 1307
+ 69 1736
= 64169 52160
refl 64168
law 64171
subst 64170 59 64 17983 64172
spec 56028 1 56029
spec 72 133 64174
subst 64167 64168 64108 64173 64175
refl 64135
law 64177
subst 64166 64133 64108 64176 64178
subst 64139 64140 64110 64164 64179
* 64105 1
+ 70 34487
= 64181 64182
* 156 1
+ 726 59
= 64184 64185
all 64186
spec 80 5 3859
spec 64187 305 64188
spec 64183 17829 64189
subst 64107 64135 64110 64180 64190
subst 64107 64110 64099 64132 64191
* 12179 134
* 64105 47841
= 64194 64181
refl 64193
law 64196
subst 64195 134 17829 63537 64197
* 1 47841
= 64101 64199
spec 50887 5 50888
refl 64100
law 64202
subst 64200 887 12179 64201 64203
subst 64103 64193 64104 64198 64204
subst 64103 64104 64099 64192 64205
subst 64102 64100 64099 64206 64203
+ 35003 1307
+ 64 64208
+ 1074 64209
+ 599 1736
+ 3561 64211
+ 34336 64212
= 64213 1
+ 1074 64208
+ 64 64215
+ 34336 64211
+ 3561 64217
= 64218 56632
= 64217 1
+ 1074 1307
+ 35003 64221
+ 34336 1736
+ 599 64223
= 64224 55893
+ 1 34336
= 34337 64226
spec 15 1074 3859
spec 64227 1307 64228
refl 64222
law 64230
subst 64225 64221 64097 64229 64231
+ 34336 55893
+ 599 34337
= 64233 64234
+ 34349 8
+ 5 34354
= 64236 64237
all 64238
spec 34 1074 3859
spec 64239 35003 64240
spec 64235 1307 64241
subst 64220 64222 64098 64232 64242
refl 64216
law 64244
subst 64219 64215 64098 64243 64245
+ 34336 56632
+ 3561 34337
= 64247 64248
spec 64239 64 64240
spec 64249 64208 64250
subst 64214 64216 64099 64246 64251
* 887 1
+ 1307 64253
+ 1074 64254
+ 34336 64089
= 64256 34337
= 64089 1
+ 64 35003
+ 1307 64259
+ 3561 599
+ 1736 64261
= 64262 1
+ 1307 35003
+ 64 64264
+ 1736 599
+ 3561 64266
= 64267 56632
spec 52161 35003 52162
refl 64265
law 64270
subst 64268 64264 64208 64269 64271
spec 63560 35003 63561
subst 64263 64265 64209 64272 64273
= 64089 52159
= 64088 1
* 12179 1
* 64105 5
= 64278 1
+ 59 1473
+ 69 34439
= 64281 1
+ 64 1473
+ 3561 34439
= 64284 56632
refl 64283
law 64286
subst 64285 1473 35003 37472 64287
= 64281 51479
refl 64280
law 64290
subst 64289 59 64 17983 64291
subst 64282 64283 64259 64288 64292
spec 64183 1 64189
subst 64279 64280 64259 64293 64294
= 64088 64
refl 64253
law 64297
subst 64296 887 12179 64201 64298
subst 64276 64277 64259 64295 64299
refl 64254
law 64301
subst 64275 64253 64259 64300 64302
subst 64258 64260 64209 64274 64303
refl 64255
law 64305
subst 64257 64254 64209 64304 64306
+ 1 64089
= 64090 64308
+ 1215 64254
refl 64310
law 64311
subst 64309 1215 1074 34491 64312
subst 64096 64255 64210 64307 64313
subst 64096 64210 64099 64252 64314
subst 64096 64099 64100 64207 64315
subst 64092 134 17 64095 64316
subst 64082 887 148 64087 64317
mp 64078 64079 64318
intro 64319
mp 64075 3859 64320
intro 64321
gen 64322
mp 137 3859 64323
intro 64324
dne 64325
mp 64071 3859 64326
intro 64327
gen 64328
mp 152 3859 64329
intro 64330
dne 64331
intro 64332
intro 64333
gen 64334
gen 64335
gen 64336
gen 64337
mp 179 64067 64338
intro 64339
+ 11586 1
= 64341 154
imp 64342 89
all 64343
imp 64344 89
+ 1218 1
= 64346 11586
imp 64347 89
all 64348
imp 64349 89
+ 11586 8
= 64351 154
spec 64348 8 3859
+ 1218 18
= 64354 17829
= 64354 30858
= 64354 1
+ 5 52809
+ 1 64358
+ 887 134
+ 11142 47841
= 1 64361
= 64361 1
+ 12179 17829
+ 64105 12195
= 64365 1
+ 1 52809
+ 5 64367
spec 32 52809 56261
+ 305 17829
+ 5 64370
+ 473 12195
+ 17 64372
= 64373 25
= 64372 1
+ 1 11586
+ 5 1218
= 64377 8
spec 50887 133 50888
refl 64376
law 64380
subst 64378 11586 52809 64379 64381
all 31683
spec 34 305 3859
spec 64383 1 64384
spec 50774 133 64385
subst 64375 64376 64367 64382 64386
refl 64371
law 64388
subst 64374 64370 64367 64387 64389
+ 64105 1
+ 17 4246
= 64391 64392
spec 55922 305 55923
spec 64393 17829 64394
subst 64366 64371 64368 64390 64395
subst 64366 64368 64359 64369 64396
+ 12179 134
+ 64105 47841
= 64399 64391
refl 64398
law 64401
subst 64400 134 17829 63537 64402
+ 1 47841
= 64361 64404
refl 64360
law 64406
subst 64405 887 12179 64201 64407
subst 64363 64398 64364 64403 64408
subst 64363 64364 64359 64397 64409
subst 64362 64360 64359 64410 64407
+ 52809 13
+ 148 473
+ 64413 17801
= 64414 1
+ 1 12179
+ 133 64416
+ 5 64105
+ 148 64418
= 64419 1
+ 133 12179
+ 1 64421
+ 148 64105
+ 5 64423
= 64424 8
+ 148 25
= 64426 64020
spec 56400 5 56401
spec 64427 305 64428
refl 64422
law 64430
subst 64425 64421 64358 64429 64431
spec 52818 12179 56408
subst 64420 64422 64359 64432 64433
+ 305 13
+ 133 64435
+ 473 17801
+ 148 64437
= 64438 149
= 64437 1
+ 1 887
+ 5 11142
= 64442 8
refl 64441
law 64444
subst 64443 887 12179 64201 64445
spec 50774 5 64385
subst 64440 64441 64416 64446 64447
refl 64436
law 64449
subst 64439 64435 64416 64448 64450
+ 64413 1
+ 148 4246
= 64452 64453
spec 62944 305 62945
spec 64454 13 64455
subst 64415 64436 64417 64451 64456
subst 64415 64417 64359 64434 64457
+ 52809 8
+ 64413 18
= 64460 64452
refl 64459
law 64462
subst 64461 8 13 31728 64463
= 64354 31732
refl 64351
law 64466
subst 64465 11586 52809 64379 64467
subst 64357 64459 64412 64464 64468
subst 64357 64412 64359 64458 64469
subst 64357 64359 64360 64411 64470
subst 64356 134 17 64095 64471
subst 64355 887 148 64087 64472
mp 64352 64353 64473
intro 64474
mp 64350 3859 64475
intro 64476
gen 64477
mp 137 3859 64478
intro 64479
dne 64480
mp 64345 3859 64481
intro 64482
gen 64483
mp 152 3859 64484
intro 64485
dne 64486
intro 64487
intro 64488
gen 64489
gen 64490
gen 64491
gen 64492
mp 166 64340 64493
intro 64494
= 52816 17
spec 34566 8 3859
+ 305 18
= 64498 1
= 64498 13
= 1 54419
subst 64501 47841 133 3859 54537
subst 17807 133 47841 64502 17809
+ 1 12195
+ 54419 5
= 1 64505
= 64505 1
+ 54698 5
= 64508 1
+ 5 23038
spec 32 148 56261
+ 17 887
= 64512 25
spec 50531 1 50532
refl 52817
law 64515
subst 64513 149 23038 64514 64516
+ 54698 1
+ 17 4215
= 64518 64519
spec 55922 148 55923
spec 64520 1 64521
subst 64509 52817 64510 64517 64522
subst 64509 64510 64504 64511 64523
= 64505 13
spec 50531 5 50532
refl 51275
law 64527
subst 64525 47841 12195 64526 64528
subst 64507 64041 64504 64524 64529
subst 64506 51275 64504 64530 64528
+ 148 13
+ 305 17801
= 64533 1
+ 5 54419
= 64535 8
refl 64404
law 64537
subst 64536 47841 12195 64526 64538
spec 50775 1 50776
spec 56399 5 64540
subst 64534 64404 64504 64539 64541
= 64498 4215
refl 52816
law 64544
subst 64543 8 13 31728 64545
subst 64499 64532 64504 64542 64546
subst 64499 64504 51275 64531 64547
subst 64500 47841 133 64503 64548
subst 64499 134 17 64095 64549
mp 64496 64497 64550
intro 64551
mp 34568 3859 64552
intro 64553
gen 64554
mp 137 3859 64555
intro 64556
dne 64557
mp 3384 3859 64558
intro 64559
gen 64560
mp 137 3859 64561
intro 64562
dne 64563
intro 64564
intro 64565
gen 64566
gen 64567
gen 64568
mp 147 64495 64569
intro 64570
= 17884 1
spec 127 0 3859
= 52559 1
subst 64574 5 1 3859 50333
mp 64572 64573 64575
intro 64576
intro 64577
gen 64578
gen 64579
mp 132 64571 64580
intro 64581
= 17876 214
spec 121 51 3859
= 1 6
subst 64585 214 421 17898 63840
subst 17881 421 214 64586 17878
mp 64583 64584 64587
intro 64588
gen 64589
mp 124 64582 64590
intro 64591
= 8 8
spec 115 1 3859
mp 64593 64594 62122
intro 64595
gen 64596
gen 64597
mp 119 64592 64598
intro 64599
spec 110 1 3859
mp 3 64601 49351
intro 64602
gen 64603
mp 113 64600 64604
intro 64605
= 17882 1
spec 105 0 3859
mp 64607 64608 17888
intro 64609
gen 64610
mp 108 64606 64611
intro 64612
* 1 0
= 64614 0
spec 100 0 3859
mul0 1
law 64617
mp 64615 64616 64618
intro 64619
gen 64620
mp 103 64613 64621
intro 64622
spec 95 1 3859
mp 56 64624 41163
intro 64625
gen 64626
mp 98 64623 64627
intro 64628
spec 90 51 3859
mp 53 64630 31192
intro 64631
gen 64632
mp 93 64629 64633
intro 64634
* 69 214
* 17 242
= 64636 64637
imp 84 64638
all 64639
* 59 0
* 5 64614
= 64641 64642
ind 84
* 69 0
= 64645 1
= 47753 70
= 1 49893
refl 64614
law 64649
subst 64648 64614 0 64618 64650
refl 49893
law 64652
subst 64647 0 64614 64651 64653
= 1 47753
mul0 5
law 64656
subst 64655 49893 0 64657 64653
subst 26288 49893 64642 64654 64658
mul0 59
law 64660
subst 64646 0 64642 64659 64661
mp 64643 64644 64662
* 780 6
= 64664 1
+ 82 69
* 780 5
+ 64667 780
= 64668 1
+ 83 69
+ 59040 780
= 64671 1
+ 59 5
* 17 64673
+ 69 17
* 133 64675
= 64676 726
= 1 63442
mulS 5 1
law 64679
refl 242
law 64681
subst 64678 242 64673 64680 64682
refl 64674
law 64684
subst 64677 64673 242 64683 64685
= 1 64676
* 133 1366
+ 59040 726
= 64688 64689
spec 56800 59 56801
spec 64690 5 64691
subst 64687 64674 64670 64692 64685
subst 64672 64674 64637 64686 64693
= 64668 58205
refl 64666
law 64696
subst 64695 82 83 3859 64697
subst 64669 64670 64637 64694 64698
mulS 69 1
law 64700
subst 64665 64666 64637 64699 64701
intro 64702
gen 64703
mp 64640 64663 64704
gen 64705
gen 64706
mp 87 64635 64707
intro 64708
= 63285 1
* 1 18
* 5 274
= 64712 1
+ 17812 64
+ 1307 3561
= 64715 1
+ 70 64
+ 169 3561
= 64718 41169
spec 66 1 3859
spec 65 5 64720
refl 64717
law 64722
subst 64719 64 59 64721 64723
= 64715 17961
spec 65 17 64720
refl 64714
law 64727
subst 64725 17812 70 64726 64728
subst 64716 64717 77 64724 64729
* 5 134
+ 1307 59
= 64731 64732
spec 73 17 56064
spec 64733 5 64734
subst 64713 64714 77 64730 64735
* 274 1
* 1 274
= 64737 64738
spec 66 18 3859
spec 64739 1 64740
subst 64710 64711 77 64736 64741
gen 64742
gen 64743
gen 64744
mp 81 64709 64745
intro 64746
* 17 63638
+ 69 241
= 64748 64749
imp 72 64750
all 64751
* 5 17882
+ 59 49893
= 64753 64754
ind 72
* 17 17884
= 64757 1
= 69 1
+ 59 0
+ 69 0
= 64761 1366
refl 64760
law 64763
subst 64762 0 49893 64658 64764
= 1 64761
add0 59
law 64767
subst 64766 64760 59 64768 64764
subst 64759 64760 64754 64765 64769
= 64757 70
refl 64753
law 64772
subst 64771 17882 1 17888 64773
subst 64758 59 64754 64770 64774
mp 64755 64756 64775
* 133 63652
= 64777 1
* 17 9
* 133 62170
= 64780 1
+ 68 17
* 133 18
+ 64783 133
= 64784 1
+ 71 17
+ 780 169
+ 64787 133
= 64788 1
+ 70 17
+ 69 64790
+ 169 133
+ 780 64792
= 64793 1569
mulS 17 1
law 64795
subst 63363 241 64790 64796 63365
refl 64791
law 64798
subst 64794 64790 241 64797 64799
+ 64787 1
+ 780 41169
= 64801 64802
+ 49404 1
+ 1600 8
= 64804 64805
all 64806
spec 23 69 3859
spec 64807 70 64808
spec 64803 17 64809
subst 64789 64791 64749 64800 64810
= 64784 17829
refl 64782
law 64813
subst 64812 68 71 3859 64814
subst 64785 64786 64749 64811 64815
mulS 17 8
law 64817
subst 64781 64782 64749 64816 64818
= 64777 726
refl 64748
law 64821
subst 64820 63638 9 63655 64822
subst 64778 64779 64749 64819 64823
intro 64824
gen 64825
mp 64752 64776 64826
gen 64827
gen 64828
mp 75 64747 64829
intro 64830
= 242 17930
imp 65 64832
all 64833
= 64614 48
ind 65
= 49893 1
= 1 49354
spec 49 1 3859
refl 48
law 64840
subst 64838 48 0 64839 64841
subst 64837 0 48 64842 64618
mp 64835 64836 64843
= 63442 1
= 64675 1
= 1 17932
spec 62 1 3859
spec 61 5 64848
subst 64847 17930 17936 64849 17972
= 64675 42
refl 64673
law 64852
subst 64851 59 64 3859 64853
subst 64846 17936 17930 64850 64854
subst 64845 64673 17930 64855 64680
intro 64856
gen 64857
mp 64834 64844 64858
gen 64859
mp 67 64831 64860
intro 64861
* 6 214
+ 242 214
= 64863 64864
imp 61 64865
all 64866
+ 64614 0
= 61238 64868
ind 61
= 61242 1
+ 49893 0
= 1 64872
add0 64614
law 64874
refl 64868
law 64876
subst 64873 64868 64614 64875 64877
subst 26288 64614 64868 64878 64651
subst 64871 0 64868 64879 61246
mp 64869 64870 64880
* 189 6
= 64882 1
+ 49658 189
= 64884 1
+ 60 6
+ 69 5
+ 64887 189
= 64888 1
+ 60 5
s 64890
+ 64887 17
s 64892
= 64893 1
+ 64673 1
s 64895
+ 64675 5
s 64897
= 64898 1
+ 64673 214
+ 64675 6
= 64901 63864
refl 64900
law 64903
subst 64902 64673 242 64683 64904
= 1 64901
addS 64673 1
law 64907
subst 64906 64900 64896 64908 64904
subst 64899 64900 64864 64905 64909
= 64893 214
+ 64887 1
+ 1366 5
= 64912 64913
+ 870 1
+ 1569 5
= 64915 64916
all 64917
spec 29 59 3859
spec 64918 1 64919
spec 64914 5 64920
refl 64891
law 64922
subst 64911 64890 64895 64921 64923
subst 64894 64896 64864 64910 64924
addS 60 5
law 64926
subst 64889 64891 64864 64925 64927
= 64884 63868
subst 64929 58 60 3859 61365
subst 64885 64886 64864 64928 64930
mulS 6 1
law 64932
subst 64883 61363 64864 64931 64933
intro 64934
gen 64935
mp 64867 64881 64936
gen 64937
mp 63 64862 64938
intro 64939
* 51 214
= 64941 214
imp 56 64942
all 64943
* 51 0
= 64945 0
ind 56
mul0 51
law 64948
mp 64946 64947 64949
* 51 6
= 64951 1
+ 55 51
+ 458 51
= 64954 1
+ 55 0
s 64956
+ 458 0
s 64958
= 64959 1
s 55
= 459 214
refl 64961
law 64963
subst 64962 55 1 3859 64964
= 64959 214
add0 55
law 64967
refl 64957
law 64969
subst 64966 64956 55 64968 64970
subst 64960 64961 214 64965 64971
addS 55 0
law 64973
subst 64955 64957 214 64972 64974
mulS 51 1
law 64976
subst 64952 64953 214 64975 64977
intro 64978
gen 64979
mp 64944 64950 64980
mp 57 64940 64981
intro 64982
= 31164 1
+ 64614 1
+ 49893 5
= 64986 1
= 64986 13
refl 64985
law 64989
subst 64988 64614 0 64618 64990
subst 64987 2 1 49351 64991
mulS 1 0
law 64993
subst 64984 64985 1 64992 64994
gen 64995
mp 54 64983 64996
intro 64997
* 0 214
= 64999 0
imp 49 65000
all 65001
* 0 0
= 65003 0
ind 49
mul0 0
law 65006
mp 65004 65005 65007
* 0 6
= 65009 1
+ 48 0
+ 49354 0
= 65012 1
add0 48
law 65014
subst 65013 48 0 3859 65015
mulS 0 1
law 65017
subst 65010 65011 0 65016 65018
intro 65019
gen 65020
mp 65002 65008 65021
mp 50 64998 65022
intro 65023
= 134 25
imp 65025 60374
= 149 8
imp 65027 45481
all 65028
spec 40 17 3859
spec 65029 5 65030
spec 65026 1 65031
= 156 1
= 50783 1
spec 14 5 17877
subst 65034 13 8 65035 3859
subst 65033 42 8 65036 50818
mp 36 65032 65037
intro 65038
gen 65039
gen 65040
gen 65041
mp 47 65024 65042
intro 65043
+ 17 214
= 65045 63638
imp 65046 37
imp 38 65047
all 65048
= 17884 17882
imp 65050 125
ind 38
subst 64574 17882 1 17888 3859
subst 287 17884 1 65053 63880
intro 65054
mp 65051 65052 65055
= 63915 9
inj 25 8
law 65058
+ 133 6
= 65060 1
subst 65061 63638 9 63655 3859
= 1 65060
addS 17 1
law 65064
refl 65045
law 65066
subst 65063 65045 63915 65065 65067
subst 63917 65045 9 65062 65068
mp 65057 65059 65069
mp 36 3859 65070
intro 65071
intro 65072
gen 65073
mp 65049 65056 65074
gen 65075
gen 65076
mp 41 65044 65077
intro 65078
+ 133 18
= 65080 1
+ 274 5
= 65082 1
+ 17801 1
= 17989 56659
spec 55922 17 55923
spec 65085 1 65086
= 65082 13
refl 19
law 65089
subst 65088 18 17801 17832 65090
subst 65083 65084 31 65087 65091
= 1 65082
= 3507 56658
spec 52835 5 52836
spec 65094 1 65095
subst 65093 19 20 65096 65090
subst 65081 19 31 65092 65097
gen 65098
gen 65099
gen 65100
mp 35 65079 65101
intro 65102
+ 17 13
+ 156 17
= 1 65105
spec 52835 1 52836
spec 55921 5 65107
refl 26
law 65109
subst 65106 26 65104 65108 65110
= 65080 134
refl 20
law 65113
subst 65112 8 13 31728 65114
subst 65081 65104 26 65111 65115
subst 65083 20 26 65116 65096
gen 65117
gen 65118
gen 65119
mp 30 65103 65120
intro 65121
+ 18 214
+ 17 63638
= 65123 65124
imp 21 65125
all 65126
+ 8 0
+ 5 17882
= 65128 65129
ind 21
+ 18 0
= 65132 1
= 18 25
= 1 17884
refl 17882
law 65136
subst 65135 17882 1 17888 65137
subst 65134 1 17882 65138 62122
add0 8
law 65140
subst 65133 8 65129 65139 65141
mp 65130 65131 65142
+ 274 6
= 65144 1
s 19
s 65082
= 65147 1
s 20
s 65080
= 65150 1
+ 17 9
+ 133 62170
= 65153 134
refl 65152
law 65155
subst 65154 9 63638 63658 65156
= 1 65153
addS 17 8
law 65159
subst 65158 65152 65149 65160 65156
subst 65151 65152 65124 65157 65161
= 65147 214
refl 65146
law 65164
subst 65163 19 20 3859 65165
subst 65148 65149 65124 65162 65166
addS 18 1
law 65168
subst 65145 65146 65124 65167 65169
intro 65170
gen 65171
mp 65127 65143 65172
gen 65173
gen 65174
mp 24 65122 65175
intro 65176
= 63638 58388
imp 14 65178
all 65179
= 17882 2
ind 14
= 1 51276
refl 2
law 65184
subst 65183 2 1 49351 65185
subst 64572 1 2 65186 17888
mp 65181 65182 65187
s 13
= 1 58391
spec 11 1 3859
spec 10 5 65191
subst 65190 58388 65189 65192 58435
= 62170 214
refl 9
law 65195
subst 65194 8 13 3859 65196
subst 63651 65189 58388 65193 65197
subst 63876 9 58388 65198 63655
intro 65199
gen 65200
mp 65180 65188 65201
gen 65202
mp 16 65177 65203
intro 65204
+ 6 214
s 63638
= 65206 65207
imp 10 65208
all 65209
+ 214 0
= 65211 17883
ind 10
+ 6 0
= 65214 1
subst 63818 1 17882 65138 63840
add0 214
law 65217
subst 65215 214 17883 65216 65218
mp 65212 65213 65219
+ 189 6
= 65221 1
s 7
s 58394
= 65224 1
s 9
s 62170
= 65227 214
refl 65226
law 65229
subst 65228 9 63638 63658 65230
= 65224 214
refl 65223
law 65233
subst 65232 7 9 3859 65234
subst 65225 65226 65207 65231 65235
addS 6 1
law 65237
subst 65222 65223 65207 65236 65238
intro 65239
gen 65240
mp 65210 65220 65241
gen 65242
mp 12 65205 65243
intro 65244
+ 0 214
= 65246 214
imp 3 65247
all 65248
+ 0 0
= 65250 0
ind 3
add0 0
law 65253
mp 65251 65252 65254
+ 0 6
= 65256 1
s 2
s 51276
= 65259 214
refl 65258
law 65261
subst 65260 2 1 3859 65262
addS 0 1
law 65264
subst 65257 65258 214 65263 65265
intro 65266
gen 65267
mp 65249 65255 65268
mp 4 65245 65269"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 12
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 11
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 3
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part24.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 11 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 3 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 3 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 1 result24 bodyOk)))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, ((((n5 = (((n17 + n18) * (n17 + n18)) + n17)) → ((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n1)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (n26 * n0)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = n21) → False)) → False) → (((Nat.succ 0) + n22) = n21)) → ((((∀ n23 : Nat, (((n21 + n23) = (Nat.succ 0)) → False)) → False) → (n22 = 0)) → False)) → False) → ((n20 = (((n22 + ((((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19)) * ((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19))) + (Nat.succ 0))) * (n22 + ((((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19)) * ((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19))) + (Nat.succ 0)))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ 0) * n4))) + n5)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n4))) → False)) → False) → (((∀ n20 : Nat, ((n3 = ((n20 * (Nat.succ ((Nat.succ n17) * n4))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n4))) → False)) → False) → (((∀ n20 : Nat, ((n3 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n4))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n18 = (((n20 + n21) * (n20 + n21)) + n20)) → ((((n19 = (((n22 + n23) * (n22 + n23)) + n22)) → ((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ n1)) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ n17)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((n26 * n27) = (Nat.succ n17)) → False)) → False) → (((n26 = (Nat.succ 0)) → False) → (n26 = (Nat.succ n17))))) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n17) * n26) = n1) → False)) → False) → (((∀ n26 : Nat, ((((Nat.succ n17) * n26) = n24) → False)) → False) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((∀ n37 : Nat, (((∀ n38 : Nat, ((((((Nat.succ n17) * n26) = n24) → (((((((∀ n39 : Nat, ((((Nat.succ (((n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28))) + n27)) + n39) = (Nat.succ ((Nat.succ n24) * n21))) → False)) → False) → (((∀ n39 : Nat, ((n20 = ((n39 * (Nat.succ ((Nat.succ n24) * n21))) + (((n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28))) + n27))) → False)) → False) → False)) → False) → (((((((∀ n39 : Nat, ((((Nat.succ (((n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34)) * (n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34))) + n33)) + n39) = (Nat.succ ((Nat.succ n26) * n21))) → False)) → False) → (((∀ n39 : Nat, ((n20 = ((n39 * (Nat.succ ((Nat.succ n26) * n21))) + (((n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34)) * (n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34))) + n33))) → False)) → False) → False)) → False) → ((n25 = ((((n27 * n34) + ((((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36))) * ((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36)))) + (n28 * n33))) * ((n27 * n34) + ((((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36))) * ((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36)))) + (n28 * n33)))) + (n27 * n34))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ n17)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((n26 * n27) = (Nat.succ n17)) → False)) → False) → (((n26 = (Nat.succ 0)) → False) → (n26 = (Nat.succ n17))))) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n17) * n26) = n1) → False)) → False) → (((∀ n26 : Nat, ((((Nat.succ n17) * n26) = n24) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n24) * n21))) + n25)) → False)) → False) → False)) → False) → (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((n25 = (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n2) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, ((((n6 = (((n17 + n18) * (n17 + n18)) + n17)) → ((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n1)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, ((n20 = (((n21 + (((n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23)) * (n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23)) * (n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23))) + n22))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n7) + n17) = (Nat.succ n2)) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n8) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ n1)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 + n18) = n7) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False) → (((∀ n18 : Nat, (((n17 * n18) = n1) → False)) → False) → ((∀ n18 : Nat, (((n17 * n18) = n8) → False)) → False))))) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n19 : Nat, ((n3 = ((n19 * (Nat.succ ((Nat.succ n7) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (((n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10)) * (n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10))) + n9)) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + (((n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10)) * (n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10))) + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ (Nat.succ 0)))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n15) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ (Nat.succ 0)))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n15) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n15) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → ((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n9) → False)) → False)))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∃ n17 : Nat, (∃ n18 : Nat, ((n5 = (((n17 + n18) * (n17 + n18)) + n17)) ∧ (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n1))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ (n26 * n0)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n0))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n21)))))))) ∧ ((((∃ n23 : Nat, (((Nat.succ 0) + n23) = n21)) → (((Nat.succ 0) + n22) = n21)) ∧ ((∃ n23 : Nat, ((n21 + n23) = (Nat.succ 0))) → (n22 = 0))) ∧ (n20 = (((n22 + ((((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19)) * ((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19))) + (Nat.succ 0))) * (n22 + ((((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19)) * ((Nat.succ 0) + (((n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n19 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n19))) + (Nat.succ 0)))) + n22))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ 0) * n4))) + n5)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n4)))) ∧ (∃ n20 : Nat, (n3 = ((n20 * (Nat.succ ((Nat.succ n17) * n4))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n4)))) ∧ (∃ n20 : Nat, (n3 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n4))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n18 = (((n20 + n21) * (n20 + n21)) + n20)) ∧ ((n19 = (((n22 + n23) * (n22 + n23)) + n22)) ∧ (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ n1))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ n17))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, ((n26 * n27) = (Nat.succ n17))) → (((n26 = (Nat.succ 0)) → False) → (n26 = (Nat.succ n17)))))) ∧ ((∃ n26 : Nat, (((Nat.succ n17) * n26) = n1)) ∧ (∃ n26 : Nat, (((Nat.succ n17) * n26) = n24)))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (∃ n37 : Nat, (∃ n38 : Nat, ((((Nat.succ n17) * n26) = n24) ∧ (((∃ n39 : Nat, (((Nat.succ (((n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28))) + n27)) + n39) = (Nat.succ ((Nat.succ n24) * n21)))) ∧ (∃ n39 : Nat, (n20 = ((n39 * (Nat.succ ((Nat.succ n24) * n21))) + (((n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29)) * (n28 + (((n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30)) * (n29 + (((n30 + (((n31 + n32) * (n31 + n32)) + n31)) * (n30 + (((n31 + n32) * (n31 + n32)) + n31))) + n30))) + n29))) + n28))) + n27))))) ∧ (((∃ n39 : Nat, (((Nat.succ (((n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34)) * (n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34))) + n33)) + n39) = (Nat.succ ((Nat.succ n26) * n21)))) ∧ (∃ n39 : Nat, (n20 = ((n39 * (Nat.succ ((Nat.succ n26) * n21))) + (((n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34)) * (n33 + (((n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35)) * (n34 + (((n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36)) * (n35 + (((n36 + (((n37 + n38) * (n37 + n38)) + n37)) * (n36 + (((n37 + n38) * (n37 + n38)) + n37))) + n36))) + n35))) + n34))) + n33))))) ∧ (n25 = ((((n27 * n34) + ((((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36))) * ((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36)))) + (n28 * n33))) * ((n27 * n34) + ((((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36))) * ((n28 * n33) + ((((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35))) * ((n29 + n36) + ((((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38))) * ((n30 + n35) + ((((n31 + n38) + (n32 + n37)) * ((n31 + n38) + (n32 + n37))) + (n31 + n38)))) + (n30 + n35)))) + (n29 + n36)))) + (n28 * n33)))) + (n27 * n34)))))))))))))))))))) ∧ (((((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ n17))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, ((n26 * n27) = (Nat.succ n17))) → (((n26 = (Nat.succ 0)) → False) → (n26 = (Nat.succ n17)))))) ∧ ((∃ n26 : Nat, (((Nat.succ n17) * n26) = n1)) ∧ (∃ n26 : Nat, (((Nat.succ n17) * n26) = n24)))) → False) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n24) * n21))) + n25)))) ∧ (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (n25 = (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))))))))))))))))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n2) * n4))) + n6)))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((n6 = (((n17 + n18) * (n17 + n18)) + n17)) ∧ (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n1))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (n20 = (((n21 + (((n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23)) * (n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23)) * (n22 + (((n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24)) * (n23 + (((n24 + (((n25 + n26) * (n25 + n26)) + n25)) * (n24 + (((n25 + n26) * (n25 + n26)) + n25))) + n24))) + n23))) + n22))) + n21))))))))))))))))))) → ((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = n0)) → ((∃ n17 : Nat, (((Nat.succ n7) + n17) = (Nat.succ n2))) → ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n8)) → ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ n1))) → ((∀ n17 : Nat, ((∃ n18 : Nat, ((n17 + n18) = n7)) → (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17))))) → ((∃ n18 : Nat, ((n17 * n18) = n1)) → (∃ n18 : Nat, ((n17 * n18) = n8)))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n19 : Nat, (n3 = ((n19 * (Nat.succ ((Nat.succ n7) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))))) ∧ ((∃ n19 : Nat, (((Nat.succ (((n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10)) * (n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10))) + n9)) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + (((n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10)) * (n9 + (((n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11)) * (n10 + (((n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12)) * (n11 + (((n12 + (((n13 + n14) * (n13 + n14)) + n13)) * (n12 + (((n13 + n14) * (n13 + n14)) + n13))) + n12))) + n11))) + n10))) + n9)))))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ (Nat.succ 0)))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)))))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n15)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ (Nat.succ 0)))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n15) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n15) * n18))) + n16)))))))) → ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n0)) → (∃ n17 : Nat, (((Nat.succ n10) + n17) = n9))))))))))))))))))))))))))))) :=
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
