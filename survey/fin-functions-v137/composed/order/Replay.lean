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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
+ 1 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
* 1 11
s 33
= 4 34
imp 35 7
all 36
imp 37 7
v n2
* 3 34
+ 40 1
= 39 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 38 46
imp 47 7
s 39
+ 49 3
v n8
= 50 51
imp 52 7
all 53
imp 54 7
s 11
+ 56 3
* 49 28
s 58
= 57 59
imp 60 7
all 61
imp 62 7
v n4
* 3 59
+ 65 11
= 64 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 63 71
imp 72 7
v n9
* 11 74
s 75
+ 76 3
s 49
* 78 28
s 79
= 77 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 75
= 64 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
imp 73 93
imp 55 94
all 95
all 96
s 28
+ 98 3
s 13
* 100 11
s 101
= 99 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 28
= 39 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 97 116
imp 117 7
imp 118 7
imp 48 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
v n7
* 128 11
+ 39 129
* 128 3
+ 1 131
= 130 132
imp 133 7
all 134
imp 135 7
imp 136 7
all 137
imp 138 7
imp 139 7
imp 127 140
imp 141 7
imp 142 7
all 143
imp 144 7
= 27 11
imp 146 7
all 147
imp 148 7
= 57 64
imp 150 7
all 151
imp 152 7
= 50 13
imp 154 7
all 155
imp 156 7
v n10
* 11 158
s 159
+ 160 3
= 161 80
imp 162 7
all 163
imp 164 7
+ 85 159
= 64 166
imp 167 7
all 168
imp 169 7
imp 170 7
imp 165 171
imp 172 7
imp 73 173
imp 157 174
all 175
all 176
s 64
* 178 11
s 179
= 99 180
imp 181 7
all 182
imp 183 7
* 3 180
+ 185 28
= 39 186
imp 187 7
all 188
imp 189 7
imp 190 7
imp 184 191
imp 192 7
imp 193 7
imp 177 194
imp 195 7
imp 196 7
imp 48 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 202 7
all 203
imp 204 7
* 51 11
+ 39 206
* 51 3
+ 1 208
= 207 209
imp 210 7
all 211
imp 212 7
imp 213 7
all 214
imp 215 7
imp 216 7
imp 205 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 222 7
imp 153 223
imp 149 224
all 225
* 49 11
s 227
+ 228 3
= 229 80
imp 230 7
all 231
imp 232 7
+ 85 227
= 64 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 233 239
imp 240 7
imp 73 241
imp 157 242
all 243
all 244
imp 245 194
imp 246 7
imp 247 7
imp 48 248
imp 249 7
imp 250 7
all 251
imp 252 7
imp 253 7
all 254
imp 255 7
= 12 64
imp 257 7
all 258
imp 259 7
= 50 5
imp 261 7
all 262
imp 263 7
* 64 11
+ 13 265
* 64 3
+ 1 267
= 266 268
imp 269 7
all 270
imp 271 7
imp 272 7
all 273
imp 274 7
imp 275 7
imp 264 276
imp 277 7
imp 260 278
imp 256 279
imp 226 280
imp 145 281
imp 32 282
imp 26 283
all 284
all 285
all 286
all 287
all 288"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
* 183 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 278 1
+ 283 5
= 284 142
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
* 1 278
+ 292 5
= 142 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 282 298
imp 299 89
imp 291 300
all 301
all 302
all 303
all 304
imp 300 89
all 306
imp 307 89
all 308
all 309
all 310
= 7 17
imp 312 89
all 313
imp 314 89
imp 215 315
all 316
all 317
s 142
+ 319 1
v n5
s 321
= 320 322
imp 323 89
all 324
imp 325 89
* 319 5
+ 327 127
= 328 321
* 319 1
+ 330 17
= 331 321
imp 332 219
imp 329 333
imp 326 334
all 335
all 336
all 337
all 338
all 339
all 340
= 184 258
imp 342 89
all 343
imp 344 89
+ 263 17
= 346 142
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
= 264 142
imp 354 89
all 355
imp 356 89
imp 357 89
imp 262 358
imp 359 89
imp 360 119
imp 353 361
all 362
all 363
all 364
all 365
imp 300 291
all 367
all 368
all 369
all 370
* 258 142
s 372
= 184 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 17
= 321 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 7 373
imp 387 89
all 388
imp 389 89
+ 378 5
= 321 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 119
imp 386 399
all 400
all 401
all 402
all 403
all 404
s 51
+ 406 1
* 51 5
s 408
= 407 409
imp 410 89
all 411
imp 412 89
* 1 409
+ 414 51
= 17 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
v n6
s 423
= 184 424
imp 425 89
all 426
imp 427 89
v n7
* 5 429
s 430
+ 431 1
s 183
* 433 127
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 430
= 142 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 300 448
imp 428 449
all 450
all 451
+ 258 1
s 319
* 454 5
s 455
= 453 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 127
= 17 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
imp 469 89
imp 452 470
imp 471 89
imp 472 89
imp 422 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
= 184 429
imp 482 89
all 483
imp 484 89
v n8
* 5 486
s 487
+ 488 1
= 489 435
imp 490 89
all 491
imp 492 89
+ 440 487
= 142 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 493 499
imp 500 89
imp 300 501
imp 485 502
all 503
all 504
* 322 5
s 506
= 453 507
imp 508 89
all 509
imp 510 89
* 1 507
+ 512 127
= 17 513
imp 514 89
all 515
imp 516 89
imp 517 89
imp 511 518
imp 519 89
imp 520 89
imp 505 521
imp 522 89
imp 523 89
imp 422 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 529 89
all 530
imp 531 89
* 1 127
= 5 533
imp 534 89
imp 532 535
imp 536 89
imp 537 89
all 538
imp 539 89
imp 481 540
all 541
all 542
all 543
= 25 69
imp 545 89
all 546
imp 547 89
imp 250 548
all 549
all 550
= 70 5
imp 552 89
all 553
imp 554 89
imp 207 123
imp 555 556
all 557
all 558
= 48 5
imp 560 89
all 561
imp 562 89
imp 563 206
all 564
= 59 17
imp 566 89
all 567
imp 568 89
imp 569 119
imp 555 570
all 571
all 572
= 59 51
imp 574 89
all 575
imp 576 89
= 1 51
imp 577 578
all 579
= 407 5
imp 581 89
all 582
imp 583 89
imp 578 89
= 1 5
imp 585 586
imp 569 587
all 588
imp 589 89
imp 584 590
imp 591 89
imp 577 89
imp 592 593
all 594
imp 231 89
all 596
imp 597 89
imp 598 206
all 599
* 127 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 18
imp 606 89
all 607
imp 608 89
= 601 5
imp 610 89
all 611
imp 612 89
imp 609 613
imp 605 614
all 615
all 616
all 617
imp 609 605
imp 613 619
all 620
all 621
all 622
+ 17 163
+ 0 601
= 624 625
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 555
all 633
all 634
* 321 5
+ 142 636
* 321 1
+ 127 638
= 637 639
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
+ 127 636
+ 17 638
= 647 648
imp 649 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
= 637 648
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 655 662
imp 646 663
all 664
all 665
all 666
all 667
* 142 5
+ 127 669
* 142 1
+ 17 671
= 670 672
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
+ 17 669
+ 127 671
= 680 681
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 679 688
all 689
all 690
all 691
imp 555 632
all 693
all 694
= 601 69
imp 696 89
all 697
imp 698 89
imp 605 699
all 700
all 701
all 702
imp 555 613
imp 605 704
all 705
all 706
all 707
= 184 0
imp 709 89
all 710
imp 711 89
* 183 5
s 713
+ 714 1
= 715 435
imp 716 89
all 717
imp 718 89
+ 440 713
= 142 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 719 725
imp 726 89
imp 300 727
imp 712 728
all 729
all 730
imp 422 89
imp 731 732
imp 733 89
imp 734 89
imp 422 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
= 246 17
imp 744 89
all 745
imp 746 89
= 246 69
imp 748 89
all 749
imp 750 89
imp 250 751
imp 747 752
all 753
all 754
imp 188 123
all 756
all 757
= 8 127
imp 759 89
all 760
imp 761 89
imp 762 569
imp 250 763
all 764
imp 136 89
imp 765 766
imp 767 89
imp 768 89
imp 250 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
* 5 5
* 5 777
s 778
= 58 779
imp 780 89
all 781
imp 782 89
imp 250 783
all 784
* 127 17
* 786 59
* 163 70
= 787 788
all 789
all 790
all 791
all 792
= 246 142
imp 794 89
all 795
imp 796 89
= 8 142
imp 798 89
all 799
imp 800 89
= 59 321
imp 802 89
all 803
imp 804 89
imp 801 805
imp 250 806
all 807
= 25 127
imp 809 89
all 810
imp 811 89
* 183 321
s 813
* 814 5
* 258 321
s 816
* 817 1
s 818
= 815 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 315 826
imp 812 827
imp 808 828
imp 797 829
all 830
all 831
all 832
all 833
s 70
* 5 835
+ 836 1
* 17 837
s 838
s 69
* 840 835
= 839 841
all 842
all 843
all 844
= 59 127
imp 846 89
all 847
imp 848 89
imp 219 849
imp 250 850
all 851
= 7 127
imp 853 89
all 854
imp 855 89
* 6 142
s 857
* 858 1
* 373 17
s 860
= 859 861
imp 862 89
all 863
imp 864 89
imp 856 865
all 866
imp 867 89
all 868
imp 869 89
imp 852 870
imp 747 871
all 872
all 873
s 263
+ 786 5
* 875 876
+ 17 877
* 1 876
+ 879 17
* 880 258
+ 881 5
= 878 882
all 883
all 884
all 885
all 886
* 373 1
= 888 5
imp 889 89
all 890
imp 891 89
+ 321 5
= 893 379
imp 894 89
all 895
imp 896 89
imp 897 89
imp 377 898
imp 899 89
imp 892 900
imp 386 901
all 902
all 903
all 904
all 905
all 906
= 246 127
imp 908 89
all 909
imp 910 89
= 59 142
imp 912 89
all 913
imp 914 89
imp 762 915
imp 250 916
all 917
= 5 379
imp 919 89
all 920
imp 921 89
imp 922 89
imp 377 923
imp 924 89
= 184 321
imp 926 89
all 927
imp 928 89
* 183 423
s 930
= 7 931
imp 932 89
all 933
imp 934 89
* 1 931
+ 936 5
= 429 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
= 127 937
imp 945 89
all 946
imp 947 89
imp 948 89
imp 935 949
imp 950 89
imp 944 951
imp 929 952
all 953
all 954
imp 955 89
imp 925 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 762 961
imp 918 962
imp 911 963
all 964
all 965
all 966
all 967
imp 300 801
all 969
all 970
all 971
all 972
= 143 5
imp 974 89
all 975
imp 976 89
* 183 142
s 978
= 7 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 5
= 127 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 944 992
imp 929 993
all 994
all 995
imp 996 89
all 997
imp 998 89
imp 977 999
imp 765 1000
imp 250 1001
all 1002
all 1003
all 1004
all 1005
s 327
= 453 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 127
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
= 184 423
imp 1021 89
all 1022
imp 1023 89
* 183 429
s 1025
= 7 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 5
= 486 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 300
imp 1024 1040
all 1041
all 1042
imp 1043 89
imp 1020 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
all 1052
all 1053
all 1054
all 1055
* 183 486
s 1057
= 7 1058
imp 1059 89
all 1060
imp 1061 89
v n9
* 1 1058
+ 1064 5
= 1063 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1062 1070
imp 1071 89
imp 1072 944
imp 929 1073
all 1074
all 1075
= 184 127
imp 1077 89
all 1078
imp 1079 89
= 321 985
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 983 1085
imp 1086 89
imp 1087 944
imp 1080 1088
imp 1076 1089
all 1090
all 1091
all 1092
all 1093
all 1094
all 1095
all 1096
imp 1024 728
all 1098
all 1099
imp 1020 89
imp 1100 1101
imp 1102 89
imp 1103 89
imp 422 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 428 728
all 1113
all 1114
* 319 127
s 1116
+ 1117 1
= 1118 456
imp 1119 89
all 1120
imp 1121 89
+ 461 1116
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1122 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 422 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1112 1142
all 1143
all 1144
imp 1112 89
all 1146
imp 1147 89
all 1148
imp 1115 470
imp 1150 89
imp 1151 89
imp 422 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 485 728
all 1161
all 1162
imp 1163 521
imp 1164 89
imp 1165 89
imp 422 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
* 183 1
= 5 1175
imp 1176 89
imp 1174 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1160 1182
all 1183
all 1184
imp 1112 555
imp 747 1186
all 1187
all 1188
imp 119 555
all 1190
all 1191
= 453 409
imp 1193 89
all 1194
imp 1195 89
+ 414 127
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1196 1202
imp 1203 89
imp 1204 89
imp 731 1205
imp 1206 89
imp 1207 89
imp 422 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 578
all 1217
= 320 507
imp 1219 89
all 1220
imp 1221 89
+ 512 142
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 1163 1231
imp 1232 89
imp 1233 89
imp 422 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1174 119
imp 1242 1243
all 1244
all 1245
all 1246
+ 486 423
= 184 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 728
all 1253
all 1254
+ 423 142
s 1256
* 1257 5
s 1258
= 453 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 422 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 613
all 1285
all 1286
imp 1112 1287
all 1288
all 1289
= 184 486
imp 1291 89
all 1292
imp 1293 89
imp 1294 728
all 1295
all 1296
* 424 5
s 1298
= 320 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 142
= 17 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
imp 1297 1313
imp 1314 89
imp 1315 89
imp 422 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1174 555
imp 1324 1325
all 1326
all 1327
imp 123 1328
all 1329
all 1330
imp 1112 613
all 1332
imp 123 1333
imp 747 1334
all 1335
all 1336
= 0 0
imp 201 1338
+ 142 127
= 1340 321
v n10
= 184 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 728
all 1347
all 1348
+ 322 1
s 486
* 1351 5
s 1352
= 1350 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 321
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
imp 1349 1367
imp 1368 89
imp 1369 89
imp 422 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 184 1063
imp 1379 89
all 1380
imp 1381 89
imp 1382 728
all 1383
all 1384
s 429
* 1386 5
s 1387
= 320 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 142
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1385 1402
imp 1403 89
imp 1404 89
imp 422 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 453 1299
imp 1414 89
all 1415
imp 1416 89
+ 1304 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1297 1426
imp 1427 89
imp 1428 89
imp 422 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
* 59 0
= 1438 17
imp 1439 89
imp 1437 1440
imp 1441 89
imp 1442 89
imp 1413 1443
imp 1444 89
imp 1445 89
imp 1378 1446
imp 1447 89
imp 1448 89
imp 1341 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 219 1463
imp 1464 89
imp 1339 1465
imp 1466 89
imp 201 1467
all 1468
all 1469
+ 321 127
= 1471 423
v n11
= 184 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 728
all 1478
all 1479
s 1063
* 1481 5
s 1482
= 1350 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 321
= 17 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1496 89
imp 1480 1497
imp 1498 89
imp 1499 89
imp 422 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
= 320 1353
imp 1509 89
all 1510
imp 1511 89
+ 1358 142
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 1520 89
imp 1349 1521
imp 1522 89
imp 1523 89
imp 422 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
* 59 142
= 1533 17
+ 1386 1
= 1535 423
imp 1536 89
all 1537
imp 1538 89
= 142 0
imp 1539 1540
+ 423 1
= 1542 429
imp 1543 89
all 1544
imp 1545 89
+ 1063 127
= 1547 1342
v n15
= 184 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 728
all 1554
all 1555
v n13
s 1557
* 1558 5
s 1559
= 1350 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 321
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1556 1574
imp 1575 89
imp 1576 89
imp 422 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
v n14
= 184 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 728
all 1591
all 1592
v n12
s 1594
* 1595 5
s 1596
= 320 1597
imp 1598 89
all 1599
imp 1600 89
* 1 1597
+ 1602 142
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
imp 1610 89
imp 1593 1611
imp 1612 89
imp 1613 89
imp 422 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
* 59 486
= 1623 17
imp 1624 89
imp 1437 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 1630 89
imp 1585 1631
imp 1632 89
imp 1633 89
imp 1548 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1546 1648
imp 1649 89
imp 1541 1650
imp 1651 89
imp 1534 1652
imp 1437 1653
imp 1532 1654
imp 1508 1655
imp 1472 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
= 7 0
imp 1665 89
all 1666
imp 1667 89
= 51 0
imp 1668 1669
+ 0 127
= 1671 142
= 1350 1388
imp 1673 89
all 1674
imp 1675 89
+ 1393 321
= 17 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 1385 1685
imp 1686 89
imp 1687 89
imp 422 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
= 320 409
imp 1697 89
all 1698
imp 1699 89
+ 414 142
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1708 89
imp 731 1709
imp 1710 89
imp 1711 89
imp 422 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
* 59 51
= 1721 17
imp 1722 89
imp 1437 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 1728 89
imp 1696 1729
imp 1730 89
imp 1731 89
imp 1672 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 112 1746
imp 1747 89
imp 1670 1748
imp 1749 89
all 1750
imp 201 89
imp 1752 219
all 1753
all 1754
imp 1437 1534
imp 1532 1756
imp 1508 1757
imp 1472 1758
imp 1652 1759
all 1760
all 1761
all 1762
all 1763
all 1764
all 1765
all 1766
+ 258 17
= 1768 142
= 1350 142
imp 1770 89
all 1771
imp 1772 89
= 5 0
imp 1773 1774
= 143 321
imp 1776 89
all 1777
imp 1778 89
+ 429 127
= 1780 486
= 184 1557
imp 1782 89
all 1783
imp 1784 89
imp 1785 728
all 1786
all 1787
s 1473
* 1789 5
s 1790
= 1350 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 321
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
imp 1804 89
imp 1788 1805
imp 1806 89
imp 1807 89
imp 422 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
= 184 1594
imp 1817 89
all 1818
imp 1819 89
imp 1820 728
all 1821
all 1822
s 1342
* 1824 5
s 1825
= 320 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 142
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
imp 1839 89
imp 1823 1840
imp 1841 89
imp 1842 89
imp 422 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
* 59 321
= 1852 17
imp 1853 89
imp 1437 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1858 89
imp 1859 89
imp 1816 1860
imp 1861 89
imp 1862 89
imp 1781 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1779 1877
imp 1878 89
imp 1775 1879
imp 1880 89
= 1350 319
imp 1882 89
all 1883
imp 1884 89
imp 1885 206
= 320 321
imp 1887 89
all 1888
imp 1889 89
+ 1386 127
= 1891 486
= 184 1595
imp 1893 89
all 1894
imp 1895 89
imp 1896 728
all 1897
all 1898
s 1824
* 1900 5
s 1901
= 320 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 142
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1899 1916
imp 1917 89
imp 1918 89
imp 422 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1534 89
imp 1437 1928
imp 1929 89
imp 1930 89
imp 1927 1931
imp 1932 89
imp 1933 89
imp 1816 1934
imp 1935 89
imp 1936 89
imp 1892 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1890 1951
imp 1952 89
imp 1886 1953
imp 1954 89
s 322
+ 1956 1
= 1957 319
imp 1958 89
all 1959
imp 1960 89
imp 1961 231
= 1891 1351
= 184 1558
imp 1964 89
all 1965
imp 1966 89
imp 1967 728
all 1968
all 1969
s 1789
* 1971 5
s 1972
= 1350 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 321
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
imp 1986 89
imp 1970 1987
imp 1988 89
imp 1989 89
imp 422 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
+ 321 142
* 59 1999
= 2000 17
imp 2001 89
imp 1437 2002
imp 2003 89
imp 2004 89
imp 1927 2005
imp 2006 89
imp 2007 89
imp 1998 2008
imp 2009 89
imp 2010 89
imp 1963 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 326 2025
imp 2026 89
imp 1962 2027
imp 2028 89
imp 1955 2029
imp 1881 2030
imp 1769 2031
all 2032
all 2033
all 2034
all 2035
all 2036
imp 1112 250
all 2038
all 2039
= 453 17
imp 2041 89
all 2042
imp 2043 89
imp 2044 206
imp 1532 1931
imp 2046 89
imp 2047 89
imp 1508 2048
imp 2049 89
imp 2050 89
imp 1472 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 812 2065
imp 2066 89
imp 2045 2067
imp 2068 89
imp 2069 206
imp 2044 2070
all 2071
all 2072
all 2073
= 320 127
imp 2075 89
all 2076
imp 2077 89
imp 2078 1774
= 128 142
imp 2080 89
all 2081
imp 2082 89
+ 423 127
= 2084 429
= 1350 1826
imp 2086 89
all 2087
imp 2088 89
+ 1831 321
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
imp 2097 89
imp 1823 2098
imp 2099 89
imp 2100 89
imp 422 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
= 320 1483
imp 2110 89
all 2111
imp 2112 89
+ 1488 142
= 17 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2113 2119
imp 2120 89
imp 2121 89
imp 1480 2122
imp 2123 89
imp 2124 89
imp 422 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 1857
imp 2134 89
imp 2135 89
imp 2109 2136
imp 2137 89
imp 2138 89
imp 2085 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2083 2153
imp 2154 89
imp 2079 2155
imp 2156 89
imp 2078 206
imp 2133 1931
imp 2159 89
imp 2160 89
imp 2109 2161
imp 2162 89
imp 2163 89
imp 2085 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2083 2178
imp 2179 89
imp 2158 2180
imp 2181 89
imp 2182 119
imp 2157 2183
all 2184
all 2185
all 2186
all 2187
imp 195 1669
= 1340 142
imp 1413 1726
imp 2191 89
imp 2192 89
imp 1696 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 107 2210
imp 2211 89
imp 2189 2212
imp 2213 89
all 2214
= 320 258
imp 2216 89
all 2217
imp 2218 89
imp 2219 206
= 453 142
imp 2221 89
all 2222
imp 2223 89
+ 424 127
= 2225 429
= 184 1789
imp 2227 89
all 2228
imp 2229 89
imp 2230 728
all 2231
all 2232
s 1481
* 2234 5
s 2235
= 320 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 142
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 2249 89
imp 2233 2250
imp 2251 89
imp 2252 89
imp 422 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1931
imp 2262 89
imp 2263 89
imp 2109 2264
imp 2265 89
imp 2266 89
imp 2226 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2224 2281
imp 2282 89
imp 2220 2283
imp 2284 89
+ 454 1
= 2286 258
imp 2287 89
all 2288
imp 2289 89
imp 2290 231
= 453 319
imp 2292 89
all 2293
imp 2294 89
= 2225 1386
= 1350 1902
imp 2297 89
all 2298
imp 2299 89
+ 1907 321
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2308 89
imp 1899 2309
imp 2310 89
imp 2311 89
imp 422 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2261 2005
imp 2321 89
imp 2322 89
imp 2320 2323
imp 2324 89
imp 2325 89
imp 2296 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2295 2340
imp 2341 89
imp 2291 2342
imp 2343 89
imp 2285 2344
imp 2157 2345
all 2346
all 2347
all 2348
all 2349
imp 2069 89
all 2351
imp 2352 89
all 2353
all 2354
* 5 321
s 2356
+ 2357 1
= 2358 435
imp 2359 89
all 2360
imp 2361 89
+ 440 2356
= 142 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2369 89
imp 300 2370
imp 712 2371
all 2372
all 2373
imp 2374 732
imp 2375 89
imp 2376 89
imp 422 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
all 2385
imp 1024 449
all 2387
all 2388
imp 2389 1101
imp 2390 89
imp 2391 89
imp 422 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 127 321
s 2401
+ 2402 1
= 2403 456
imp 2404 89
all 2405
imp 2406 89
+ 461 2401
= 17 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2415 89
imp 452 2416
imp 2417 89
imp 2418 89
imp 422 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2400 2427
all 2428
all 2429
all 2430
imp 2400 89
all 2432
imp 2433 89
all 2434
all 2435
* 5 423
s 2437
+ 2438 1
= 2439 435
imp 2440 89
all 2441
imp 2442 89
+ 440 2437
= 142 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 300 2451
imp 712 2452
all 2453
all 2454
imp 2455 1205
imp 2456 89
imp 2457 89
imp 422 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 578
all 2467
all 2468
= 17 0
imp 1961 2470
* 59 423
= 2472 17
imp 2473 89
imp 1437 2474
imp 2475 89
imp 2476 89
imp 1927 2477
imp 2478 89
imp 2479 89
imp 1998 2480
imp 2481 89
imp 2482 89
imp 1963 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 326 2497
imp 2498 89
imp 2471 2499
imp 2500 89
= 17 8
imp 1955 2502
imp 1881 2503
imp 2501 2504
all 2505
all 2506
all 2507
all 2508
all 2509
imp 505 1231
imp 2511 89
imp 2512 89
imp 422 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 532 119
imp 2521 2522
all 2523
all 2524
all 2525
all 2526
= 184 1386
imp 2528 89
all 2529
imp 2530 89
imp 2531 502
all 2532
all 2533
* 1956 5
s 2535
= 453 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 127
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2534 2550
imp 2551 89
imp 2552 89
imp 422 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
* 5 127
= 1 2562
imp 2561 2563
imp 2521 2564
all 2565
all 2566
all 2567
all 2568
imp 812 216
imp 132 206
imp 2571 89
imp 2570 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
all 2577
all 2578
imp 569 569
imp 102 2580
all 2581
imp 2582 89
imp 92 2583
imp 2584 89
imp 2585 89
imp 102 2586
imp 2587 89
all 2588
+ 69 1
= 2590 127
imp 2591 89
imp 856 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 250 2600
all 2601
all 2602
= 1 127
imp 2470 2604
+ 601 5
= 2606 142
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 856 2611
imp 2612 89
imp 911 2613
imp 2614 89
imp 2605 2615
imp 2616 89
imp 2594 2617
all 2618
all 2619
all 2620
all 2621
= 1 17
imp 1774 2623
+ 70 5
= 2625 127
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 315 2630
imp 2631 89
imp 747 2632
imp 2633 89
imp 2624 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
all 2639
all 2640
imp 849 569
imp 915 2642
all 2643
imp 2644 89
imp 569 2645
imp 2646 89
imp 2647 89
imp 849 2648
imp 2649 89
imp 915 569
imp 849 2651
all 2652
imp 2653 89
imp 849 2654
imp 2655 89
imp 2656 89
imp 569 2657
imp 2658 89
imp 2650 2659
all 2660
all 2661
all 2662
= 671 127
imp 2664 89
all 2665
imp 2666 89
imp 679 655
imp 2667 2668
all 2669
all 2670
all 2671
all 2672
imp 805 569
imp 915 2674
all 2675
imp 2676 89
imp 915 2677
imp 2678 89
imp 2679 89
imp 849 2680
imp 2681 89
imp 849 2674
all 2683
imp 2684 89
imp 915 2685
imp 2686 89
imp 2687 89
imp 569 2688
imp 2689 89
imp 2682 2690
imp 646 2691
all 2692
all 2693
all 2694
all 2695
imp 2470 1774
= 7 142
imp 2698 89
all 2699
imp 2700 89
+ 786 1
= 2702 142
imp 2703 89
imp 2701 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 911 2709
imp 2710 89
imp 2697 2711
imp 2712 89
imp 2594 2713
all 2714
all 2715
all 2716
all 2717
imp 1774 206
imp 747 2597
imp 2720 89
imp 2719 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
all 2726
all 2727
= 453 321
imp 2729 89
all 2730
imp 2731 89
* 142 127
+ 2733 17
= 2734 321
imp 2735 89
imp 2732 2736
imp 2737 89
= 7 321
imp 2739 89
all 2740
imp 2741 89
+ 669 1
= 2743 321
imp 2744 89
imp 2742 2745
imp 2746 89
= 127 5
= 17 1
imp 2749 89
imp 2748 2750
imp 2751 89
imp 2747 2752
imp 2738 2753
all 2754
all 2755
all 2756
all 2757
all 2758
all 2759
imp 2617 2594
imp 2713 2761
imp 911 2762
all 2763
all 2764
all 2765
all 2766
imp 2617 2591
imp 2713 2768
all 2769
all 2770
all 2771
all 2772
+ 142 601
= 624 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2636 2781
all 2782
all 2783
all 2784
= 127 0
= 5 17
imp 2786 2787
= 184 142
imp 2789 89
all 2790
imp 2791 89
+ 671 17
= 2793 127
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 797 2800
imp 2801 89
imp 2788 2802
imp 2803 89
imp 805 2651
all 2805
imp 2806 89
imp 849 2807
imp 2808 89
imp 2809 89
imp 915 2810
imp 2811 89
imp 2690 2812
imp 2804 2813
all 2814
all 2815
all 2816
all 2817
imp 2650 89
all 2819
imp 2820 89
imp 812 2821
all 2822
all 2823
all 2824
all 2821
all 2826
* 786 1
= 2828 163
imp 2829 89
all 2830
imp 2831 89
imp 555 2832
all 2833
all 2834
all 2835
imp 2470 89
imp 2832 555
imp 2837 2838
all 2839
all 2840
all 2841
= 601 321
imp 2843 89
all 2844
imp 2845 89
= 601 142
imp 2847 89
all 2848
imp 2849 89
= 59 423
imp 2851 89
all 2852
imp 2853 89
imp 805 915
imp 2854 2855
all 2856
imp 2857 89
imp 2850 2858
imp 2859 89
imp 2860 89
imp 2846 2861
imp 2862 89
* 17 321
= 59 2864
imp 2865 89
all 2866
imp 2867 89
* 17 142
= 59 2869
imp 2870 89
all 2871
imp 2872 89
* 17 127
= 59 2874
imp 2875 89
all 2876
imp 2877 89
imp 2873 2878
imp 2868 2879
imp 2863 2880
all 2881
all 2882
all 2883
all 2884
all 2885
imp 569 578
imp 849 2887
all 2888
= 55 17
imp 2890 89
all 2891
imp 2892 89
imp 569 577
imp 849 2894
all 2895
imp 2896 89
imp 97 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
imp 2889 2902
all 2903
all 2904
imp 849 578
imp 569 2906
all 2907
= 59 786
imp 2909 89
all 2910
imp 2911 89
imp 2912 849
imp 849 2912
imp 2914 89
imp 2913 2915
imp 2916 89
imp 2908 2917
all 2918
all 2919
all 2920
imp 915 578
imp 569 2922
all 2923
imp 2912 569
imp 569 2912
imp 2926 89
imp 2925 2927
imp 2928 89
imp 2924 2929
all 2930
all 2931
all 2932
imp 613 132
imp 1112 2934
all 2935
all 2936
imp 592 2937
all 2938
= 407 321
imp 2940 89
all 2941
imp 2942 89
= 1 321
imp 585 2944
imp 2854 2945
all 2946
imp 2947 89
imp 2943 2948
imp 2949 89
+ 321 1
= 2951 17
imp 2952 89
all 2953
imp 2954 89
+ 127 17
= 2956 5
imp 2792 206
= 143 17
imp 2959 89
all 2960
imp 2961 89
= 1780 321
imp 1851 1931
imp 2964 89
imp 2965 89
imp 1378 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2962 2983
imp 2984 89
imp 2958 2985
imp 2986 89
= 638 5
imp 2988 89
all 2989
imp 2990 89
imp 2987 2991
imp 2957 2992
imp 2955 2993
imp 2732 2994
imp 1890 2995
imp 2950 2996
all 2997
all 2998
all 2999
all 3000
all 3001
= 407 127
imp 3003 89
all 3004
imp 3005 89
imp 585 2604
imp 915 3007
all 3008
imp 3009 89
imp 3006 3010
imp 3011 89
imp 132 120
imp 812 206
imp 3014 89
imp 3013 3015
imp 3016 89
imp 3017 2701
all 3018
imp 1080 206
= 2084 321
imp 1378 2161
imp 3022 89
imp 3023 89
imp 3021 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 132 3038
imp 3039 89
imp 3020 3040
imp 3041 89
= 671 5
imp 3043 89
all 3044
imp 3045 89
imp 3042 3046
all 3047
imp 136 3048
imp 3019 3049
imp 1080 3050
imp 3012 3051
all 3052
all 3053
all 3054
= 407 17
imp 3056 89
all 3057
imp 3058 89
imp 585 2623
imp 849 3060
all 3061
imp 3062 89
imp 3059 3063
imp 3064 89
imp 2069 613
all 3066
imp 315 3067
imp 207 3068
imp 3065 3069
all 3070
all 3071
+ 17 601
= 624 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
all 3080
all 3081
+ 148 636
+ 2956 638
= 3083 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 646 3091
all 3092
all 3093
all 3094
all 3095
+ 17 142
+ 3097 636
+ 17 127
+ 3099 638
= 3098 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 646 3107
all 3108
all 3109
all 3110
all 3111
* 423 5
+ 321 3113
* 423 1
+ 142 3115
= 3114 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
+ 127 3113
+ 17 3115
= 3124 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
+ 1471 3113
+ 148 3115
= 3133 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3132 3141
imp 3123 3142
all 3143
all 3144
all 3145
all 3146
all 3147
= 184 17
imp 3149 89
all 3150
imp 3151 89
imp 3152 206
= 25 17
imp 3154 89
all 3155
imp 3156 89
= 1471 321
imp 1378 2048
imp 3159 89
imp 3160 89
imp 3158 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3157 3175
imp 3176 89
imp 3153 3177
imp 3178 89
imp 3179 578
all 3180
all 3181
* 5 0
s 3183
+ 3184 1
= 3185 435
imp 3186 89
all 3187
imp 3188 89
+ 440 3183
= 142 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3189 3195
imp 3196 89
imp 300 3197
imp 428 3198
all 3199
all 3200
imp 3201 470
imp 3202 89
imp 3203 89
imp 422 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 206
all 3213
all 3214
imp 3107 646
all 3216
all 3217
all 3218
all 3219
+ 2956 671
= 670 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 613
imp 613 3228
imp 3230 89
imp 3229 3231
imp 3232 89
all 3233
all 3234
all 3235
imp 646 3046
imp 3046 646
imp 3238 89
imp 3237 3239
imp 3240 89
imp 120 3241
all 3242
all 3243
all 3244
all 3245
+ 2401 3113
* 127 142
+ 3248 3115
= 3247 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
= 3115 163
imp 3257 89
all 3258
imp 3259 89
imp 3260 555
all 3261
+ 321 69
+ 142 70
= 3263 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3262 3271
imp 3256 3272
all 3273
all 3274
all 3275
all 3276
all 3277
imp 805 2887
all 3279
+ 2869 636
+ 2874 638
= 3281 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 646
imp 3280 3290
all 3291
all 3292
all 3293
all 3294
imp 555 89
imp 2889 3296
imp 3296 2889
imp 3298 89
imp 3297 3299
imp 3300 89
imp 3065 3301
all 3302
all 3303
imp 2889 2908
all 3305
all 3306
+ 161 636
+ 786 638
= 3308 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 646 3316
all 3317
all 3318
all 3319
all 3320
* 5 1063
s 3322
+ 3323 1
= 3324 435
imp 3325 89
all 3326
imp 3327 89
+ 440 3322
= 142 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 300 3336
imp 1024 3337
all 3338
all 3339
imp 3340 1101
imp 3341 89
imp 3342 89
imp 422 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 1252 3337
all 3352
all 3353
* 321 127
s 3355
+ 3356 1
= 3357 1259
imp 3358 89
all 3359
imp 3360 89
+ 1264 3355
= 17 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3361 3367
imp 3368 89
imp 3369 89
imp 3354 3370
imp 3371 89
imp 3372 89
imp 422 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3351 3381
all 3382
all 3383
imp 2400 3384
all 3385
all 3386
all 3387
imp 646 3289
all 3389
all 3390
all 3391
all 3392
+ 3355 3113
+ 161 3115
= 3394 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3132 3402
imp 3123 3403
all 3404
all 3405
all 3406
all 3407
all 3408
+ 17 636
+ 51 638
= 3410 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 2400 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 605 89
imp 3424 3425
imp 250 3426
imp 3012 3427
all 3428
all 3429
all 3430
imp 1294 3337
all 3432
all 3433
imp 3434 1426
imp 3435 89
imp 3436 89
imp 422 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
* 429 5
+ 17 3446
* 429 1
+ 51 3448
= 3447 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3445 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 915 929
imp 1112 3463
imp 3462 3464
imp 911 3465
imp 2950 3466
all 3467
all 3468
all 3469
all 3470
all 3471
= 246 409
imp 3473 89
all 3474
imp 3475 89
+ 414 0
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
+ 1481 1
= 3485 321
imp 3486 89
all 3487
imp 3488 89
imp 3489 1774
= 2951 1063
imp 3491 89
all 3492
imp 3493 89
+ 486 127
= 3495 1594
v n17
= 184 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 728
all 3502
all 3503
s 1549
* 3505 5
s 3506
= 1350 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 321
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 3520 89
imp 3504 3521
imp 3522 89
imp 3523 89
imp 422 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
= 320 1791
imp 3533 89
all 3534
imp 3535 89
+ 1796 142
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 1788 3545
imp 3546 89
imp 3547 89
imp 422 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 1857
imp 3557 89
imp 3558 89
imp 3532 3559
imp 3560 89
imp 3561 89
imp 3496 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3494 3576
imp 3577 89
imp 3490 3578
imp 3579 89
* 5 1594
s 3581
+ 3582 1
= 3583 435
imp 3584 89
all 3585
imp 3586 89
+ 440 3581
= 142 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3587 3593
imp 3594 89
imp 300 3595
imp 1382 3596
all 3597
all 3598
= 453 1388
imp 3600 89
all 3601
imp 3602 89
+ 1393 127
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 89
imp 3599 3612
imp 3613 89
imp 3614 89
imp 422 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
= 17 59
imp 3624 89
imp 3623 3625
imp 3626 89
imp 3627 89
imp 3580 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
s 18
+ 3637 1
s 258
* 3639 142
s 3640
= 3638 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 18
= 321 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 89
imp 3636 3655
imp 3656 89
imp 3657 89
imp 386 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 1668 3666
all 3667
imp 3668 89
imp 3484 3669
imp 3670 89
imp 3671 89
imp 3484 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
all 3680
all 3681
= 7 423
imp 3683 89
all 3684
imp 3685 89
+ 1595 1
= 3687 321
imp 3688 89
all 3689
imp 3690 89
imp 3691 1774
= 2951 1594
imp 3693 89
all 3694
imp 3695 89
= 3495 1549
v n20
= 184 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 728
all 3703
all 3704
v n18
s 3706
* 3707 5
s 3708
= 1350 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 321
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3705 3723
imp 3724 89
imp 3725 89
imp 422 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 3559
imp 3735 89
imp 3736 89
imp 3697 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3696 3751
imp 3752 89
imp 3692 3753
imp 3754 89
* 5 1549
s 3756
+ 3757 1
= 3758 435
imp 3759 89
all 3760
imp 3761 89
+ 440 3756
= 142 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 300 3770
imp 1382 3771
all 3772
all 3773
imp 3774 3612
imp 3775 89
imp 3776 89
imp 422 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 3625
imp 3786 89
imp 3787 89
imp 3755 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 3655
imp 3797 89
imp 3798 89
imp 386 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3686 3807
all 3808
imp 3809 89
imp 1230 3810
imp 3811 89
imp 3812 89
imp 3484 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
= 1535 321
imp 3822 89
all 3823
imp 3824 89
imp 3825 1774
= 2951 429
imp 3827 89
all 3828
imp 3829 89
= 3495 1342
imp 1585 3559
imp 3832 89
imp 3833 89
imp 3831 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3830 3848
imp 3849 89
imp 3826 3850
imp 3851 89
* 5 1342
s 3853
+ 3854 1
= 3855 435
imp 3856 89
all 3857
imp 3858 89
+ 440 3853
= 142 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3859 3865
imp 3866 89
imp 300 3867
imp 1382 3868
all 3869
all 3870
imp 3871 3612
imp 3872 89
imp 3873 89
imp 422 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 3625
imp 3883 89
imp 3884 89
imp 3852 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
s 1340
+ 3894 1
= 3895 2536
imp 3896 89
all 3897
imp 3898 89
+ 2541 1340
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
= 7 424
imp 3908 89
all 3909
imp 3910 89
imp 3911 3807
all 3912
imp 3913 89
imp 3907 3914
imp 3915 89
imp 3916 89
imp 3484 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3893 3925
imp 3821 3926
all 3927
all 3928
all 3929
all 3930
all 3931
+ 1789 1
= 3933 321
imp 3934 89
all 3935
imp 3936 89
imp 3937 1774
= 2951 1473
imp 3939 89
all 3940
imp 3941 89
= 3495 1586
v n19
= 184 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 728
all 3949
all 3950
s 3497
* 3952 5
s 3953
= 1350 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 321
= 17 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
imp 3967 89
imp 3951 3968
imp 3969 89
imp 3970 89
imp 422 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 3559
imp 3980 89
imp 3981 89
imp 3943 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3942 3996
imp 3997 89
imp 3938 3998
imp 3999 89
* 5 1586
s 4001
+ 4002 1
= 4003 435
imp 4004 89
all 4005
imp 4006 89
+ 440 4001
= 142 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 300 4015
imp 1382 4016
all 4017
all 4018
imp 4019 3612
imp 4020 89
imp 4021 89
imp 422 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 3625
imp 4031 89
imp 4032 89
imp 4000 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 3655
imp 4042 89
imp 4043 89
imp 386 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 2742 4052
all 4053
imp 4054 89
imp 1020 4055
imp 4056 89
imp 4057 89
imp 3484 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
all 4069
all 4070
all 4071
= 7 322
imp 4073 89
all 4074
imp 4075 89
imp 4076 4052
all 4077
imp 4078 89
imp 469 4079
imp 4080 89
imp 4081 89
imp 3484 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
= 7 429
imp 4091 89
all 4092
imp 4093 89
+ 1558 1
= 4095 321
imp 4096 89
all 4097
imp 4098 89
imp 4099 1774
= 2951 1557
imp 4101 89
all 4102
imp 4103 89
v n16
= 3495 4105
v n21
= 184 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 728
all 4112
all 4113
s 3944
* 4115 5
s 4116
= 1350 4117
imp 4118 89
all 4119
imp 4120 89
* 1 4117
+ 4122 321
= 17 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4121 4128
imp 4129 89
imp 4130 89
imp 4114 4131
imp 4132 89
imp 4133 89
imp 422 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 3559
imp 4143 89
imp 4144 89
imp 4106 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4104 4159
imp 4160 89
imp 4100 4161
imp 4162 89
* 5 4105
s 4164
+ 4165 1
= 4166 435
imp 4167 89
all 4168
imp 4169 89
+ 440 4164
= 142 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4170 4176
imp 4177 89
imp 300 4178
imp 1382 4179
all 4180
all 4181
imp 4182 3612
imp 4183 89
imp 4184 89
imp 422 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 3625
imp 4194 89
imp 4195 89
imp 4163 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 3655
imp 4205 89
imp 4206 89
imp 386 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4094 4215
all 4216
imp 4217 89
imp 1312 4218
imp 4219 89
imp 4220 89
imp 3484 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
+ 1351 1
= 4230 423
imp 4231 89
all 4232
imp 4233 89
imp 4234 1774
= 1542 486
imp 4236 89
all 4237
imp 4238 89
= 1547 1473
= 184 4105
imp 4241 89
all 4242
imp 4243 89
imp 4244 728
all 4245
all 4246
s 1586
* 4248 5
s 4249
= 1350 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 321
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
imp 4263 89
imp 4247 4264
imp 4265 89
imp 4266 89
imp 422 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 1622 1857
imp 4276 89
imp 4277 89
imp 4275 4278
imp 4279 89
imp 4280 89
imp 4240 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4239 4295
imp 4296 89
imp 4235 4297
imp 4298 89
* 5 1473
s 4300
+ 4301 1
= 4302 435
imp 4303 89
all 4304
imp 4305 89
+ 440 4300
= 142 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4306 4312
imp 4313 89
imp 300 4314
imp 1346 4315
all 4316
all 4317
= 453 1353
imp 4319 89
all 4320
imp 4321 89
+ 1358 127
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 89
imp 4318 4331
imp 4332 89
imp 4333 89
imp 422 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 3625
imp 4343 89
imp 4344 89
imp 4299 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 2502 89
imp 4353 4354
imp 4355 89
imp 4356 89
imp 4229 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4090 4365
all 4366
all 4367
all 4368
all 4369
+ 1824 1
= 4371 321
imp 4372 89
all 4373
imp 4374 89
imp 4375 1774
= 2951 1342
imp 4377 89
all 4378
imp 4379 89
= 3495 1557
= 184 3706
imp 4382 89
all 4383
imp 4384 89
imp 4385 728
all 4386
all 4387
s 4105
* 4389 5
s 4390
= 1350 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 321
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4404 89
imp 4388 4405
imp 4406 89
imp 4407 89
imp 422 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 3559
imp 4417 89
imp 4418 89
imp 4381 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4380 4433
imp 4434 89
imp 4376 4435
imp 4436 89
* 5 1557
s 4438
+ 4439 1
= 4440 435
imp 4441 89
all 4442
imp 4443 89
+ 440 4438
= 142 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
imp 300 4452
imp 1382 4453
all 4454
all 4455
imp 4456 3612
imp 4457 89
imp 4458 89
imp 422 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 3625
imp 4468 89
imp 4469 89
imp 4437 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 3655
imp 4479 89
imp 4480 89
imp 386 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 1668 4489
all 4490
imp 4491 89
imp 1204 4492
imp 4493 89
imp 4494 89
imp 3484 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 206
all 4504
all 4505
all 4506
= 1350 0
imp 4508 89
all 4509
imp 4510 89
imp 4511 1774
= 2 321
imp 4513 89
all 4514
imp 4515 89
= 1671 486
imp 1720 1857
imp 4518 89
imp 4519 89
imp 1816 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4516 4537
imp 4538 89
imp 4512 4539
imp 4540 89
imp 712 502
all 4542
all 4543
imp 4544 1205
imp 4545 89
imp 4546 89
imp 422 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 3625
imp 4556 89
imp 4557 89
imp 4541 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 578
all 4567
all 4568
all 4569
* 406 5
s 4571
= 453 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 127
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
= 7 51
imp 4586 89
all 4587
imp 4588 89
imp 4589 4489
all 4590
imp 4591 89
imp 4585 4592
imp 4593 89
imp 4594 89
imp 3484 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 578
all 4604
all 4605
all 4606
s 1351
+ 4608 1
= 4609 424
imp 4610 89
all 4611
imp 4612 89
imp 4613 1774
+ 424 1
= 4615 1351
imp 4616 89
all 4617
imp 4618 89
+ 1481 127
= 4620 1789
= 184 4389
imp 4622 89
all 4623
imp 4624 89
imp 4625 728
all 4626
all 4627
s 4248
* 4629 5
s 4630
= 1350 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 321
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4644 89
imp 4628 4645
imp 4646 89
imp 4647 89
imp 422 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
= 184 4248
imp 4657 89
all 4658
imp 4659 89
imp 4660 728
all 4661
all 4662
s 1595
* 4664 5
s 4665
= 320 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 142
= 17 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 4679 89
imp 4663 4680
imp 4681 89
imp 4682 89
imp 422 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 1857
imp 4692 89
imp 4693 89
imp 4656 4694
imp 4695 89
imp 4696 89
imp 4621 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4619 4711
imp 4712 89
imp 4614 4713
imp 4714 89
= 184 1824
imp 4716 89
all 4717
imp 4718 89
imp 4719 4315
all 4720
all 4721
* 4608 5
s 4723
= 453 4724
imp 4725 89
all 4726
imp 4727 89
* 1 4724
+ 4729 127
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4728 4735
imp 4736 89
imp 4737 89
imp 4722 4738
imp 4739 89
imp 4740 89
imp 422 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
= 142 59
imp 4750 89
imp 4749 4751
imp 4752 89
imp 4753 89
imp 4715 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 4230 424
imp 4763 89
all 4764
imp 4765 89
imp 4766 1774
= 4615 486
imp 4768 89
all 4769
imp 4770 89
= 4620 1473
imp 4275 4694
imp 4773 89
imp 4774 89
imp 4772 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4771 4789
imp 4790 89
imp 4767 4791
imp 4792 89
= 127 59
imp 4794 89
imp 4749 4795
imp 4796 89
imp 4797 89
imp 4793 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
+ 5 671
= 17 4807
imp 4353 4808
imp 4806 4809
imp 4762 4810
all 4811
all 4812
all 4813
all 4814
all 4815
all 4816
s 424
* 4818 5
s 4819
= 1350 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 321
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
= 7 1386
imp 4834 89
all 4835
imp 4836 89
s 1558
+ 4838 1
= 4839 321
imp 4840 89
all 4841
imp 4842 89
imp 4843 1774
= 2951 1558
imp 4845 89
all 4846
imp 4847 89
= 3495 4389
s 4107
= 184 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 728
all 4855
all 4856
s 4115
* 4858 5
s 4859
= 1350 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 321
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
imp 4873 89
imp 4857 4874
imp 4875 89
imp 4876 89
imp 422 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 3559
imp 4886 89
imp 4887 89
imp 4849 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4848 4902
imp 4903 89
imp 4844 4904
imp 4905 89
imp 4906 4196
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 3655
imp 4915 89
imp 4916 89
imp 386 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4837 4925
all 4926
imp 4927 89
imp 4833 4928
imp 4929 89
imp 4930 89
imp 3484 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
= 320 4820
imp 4940 89
all 4941
imp 4942 89
+ 4825 142
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4837 4215
all 4952
imp 4953 89
imp 4951 4954
imp 4955 89
imp 4956 89
imp 3484 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 1425 4218
imp 4966 89
imp 4967 89
imp 3484 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 4808
imp 4965 4977
imp 4939 4978
all 4979
all 4980
all 4981
all 4982
all 4983
all 4984
imp 520 3810
imp 4986 89
imp 4987 89
imp 3484 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 119
imp 3821 4997
all 4998
all 4999
all 5000
all 5001
all 5002
= 320 17
imp 5004 89
all 5005
imp 5006 89
= 4615 142
imp 5008 89
all 5009
imp 5010 89
imp 5011 1774
= 143 423
imp 5013 89
all 5014
imp 5015 89
= 1780 1063
= 1350 1597
imp 5018 89
all 5019
imp 5020 89
+ 1602 321
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 1593 5030
imp 5031 89
imp 5032 89
imp 422 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 1860
imp 5042 89
imp 5043 89
imp 5017 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5016 5058
imp 5059 89
imp 5012 5060
imp 5061 89
imp 3445 3625
imp 5063 89
imp 5064 89
imp 5062 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 206
imp 5007 5074
all 5075
all 5076
all 5077
all 5078
imp 3580 4033
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 3655
imp 5088 89
imp 5089 89
imp 386 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 4076 5098
all 5099
imp 5100 89
imp 469 5101
imp 5102 89
imp 5103 89
imp 3484 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
* 5 1386
s 5113
+ 5114 1
= 5115 435
imp 5116 89
all 5117
imp 5118 89
+ 440 5113
= 142 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 300 5127
imp 1024 5128
all 5129
all 5130
imp 5131 1101
imp 5132 89
imp 5133 89
imp 422 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5112 5142
all 5143
all 5144
all 5145
= 407 142
imp 5147 89
all 5148
imp 5149 89
= 1 142
imp 585 5151
imp 805 5152
all 5153
imp 5154 89
imp 5150 5155
imp 5156 89
imp 5073 3046
imp 2792 5158
imp 747 5159
imp 5157 5160
all 5161
all 5162
all 5163
all 5164
imp 4090 3418
all 5166
imp 856 5167
all 5168
imp 3065 5169
all 5170
all 5171
= 4615 423
imp 5173 89
all 5174
imp 5175 89
imp 5176 1774
= 1542 423
imp 5178 89
all 5179
imp 5180 89
= 1547 1063
imp 5041 4278
imp 5183 89
imp 5184 89
imp 5182 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5181 5199
imp 5200 89
imp 5177 5201
imp 5202 89
imp 1346 3337
all 5204
all 5205
imp 5206 4331
imp 5207 89
imp 5208 89
imp 422 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 4795
imp 5218 89
imp 5219 89
imp 5203 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 1294 449
all 5229
all 5230
imp 5231 1426
imp 5232 89
imp 5233 89
imp 422 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 119
imp 5228 5243
all 5244
all 5245
all 5246
all 5247
imp 1294 5128
all 5249
all 5250
imp 5251 1313
imp 5252 89
imp 5253 89
imp 422 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
+ 183 638
= 647 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5242 5270
imp 5262 5271
imp 5157 5272
all 5273
all 5274
all 5275
all 5276
imp 485 2452
all 5278
all 5279
imp 5280 521
imp 5281 89
imp 5282 89
imp 422 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 688
all 5292
all 5293
imp 592 5294
all 5295
imp 2667 89
+ 51 5
= 5298 127
imp 797 5299
= 143 51
imp 5301 89
all 5302
imp 5303 89
imp 5304 1774
imp 5305 89
imp 5300 5306
imp 5307 89
imp 2400 3418
imp 5308 5309
imp 5297 5310
imp 5157 5311
all 5312
all 5313
all 5314
all 5315
imp 805 578
imp 915 5317
all 5318
imp 5319 5310
imp 5157 5320
all 5321
all 5322
all 5323
all 5324
+ 17 3113
+ 51 3115
= 5326 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 532 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
+ 429 423
= 184 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 502
all 5346
all 5347
s 1999
* 5349 5
s 5350
= 453 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 127
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
imp 5364 89
imp 5348 5365
imp 5366 89
imp 5367 89
imp 422 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 5335
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 1024 502
all 5382
all 5383
imp 5384 1101
imp 5385 89
imp 5386 89
imp 422 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 5335
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5381 5400
imp 5340 5401
all 5402
all 5403
all 5404
all 5405
imp 5400 5381
imp 5340 5407
all 5408
all 5409
all 5410
all 5411
* 429 423
= 184 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 502
all 5418
all 5419
* 321 142
s 5421
* 5422 5
s 5423
= 453 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 127
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
imp 5437 89
imp 5420 5438
imp 5439 89
imp 5440 89
imp 422 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 5335
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
all 5454
imp 3424 5455
all 5456
all 5457
all 5458
imp 3351 3457
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 856 5465
imp 250 5466
all 5467
imp 5400 555
imp 5468 5469
imp 5340 5470
imp 747 5471
all 5472
all 5473
all 5474
all 5475
imp 5400 89
imp 315 5477
imp 250 5478
all 5479
+ 142 69
+ 51 70
= 5481 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5480 5489
imp 3424 5490
imp 250 5491
imp 3012 5492
all 5493
all 5494
all 5495
+ 423 669
+ 51 671
= 5497 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
hyp
= 407 423
imp 5507 89
all 5508
imp 5509 89
= 59 429
imp 5511 89
all 5512
imp 5513 89
= 1 423
imp 585 5515
imp 5514 5516
all 5517
imp 5518 89
imp 5510 5519
imp 5520 89
* 486 5
+ 17 5522
* 486 1
+ 51 5524
= 5523 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 3882 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
= 453 423
imp 5539 89
all 5540
imp 5541 89
imp 805 5542
imp 1174 5543
imp 5538 5544
imp 797 5545
imp 5521 5546
= 407 429
imp 5548 89
all 5549
imp 5550 89
= 59 486
imp 5552 89
all 5553
imp 5554 89
= 1 429
imp 585 5556
imp 5555 5557
all 5558
imp 5559 89
imp 5551 5560
imp 5561 89
= 246 321
imp 5563 89
all 5564
imp 5565 89
* 1063 5
+ 17 5567
* 1063 1
+ 51 5569
= 5568 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 4342 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 2854 485
imp 1112 5584
imp 5583 5585
imp 5566 5586
imp 5562 5587
all 5588
= 407 486
imp 5590 89
all 5591
imp 5592 89
= 59 1063
imp 5594 89
all 5595
imp 5596 89
= 1 486
imp 585 5598
imp 5597 5599
all 5600
imp 5601 89
imp 5593 5602
imp 5603 89
imp 1294 3596
all 5605
all 5606
imp 5607 1426
imp 5608 89
imp 5609 89
imp 422 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
* 1342 5
+ 17 5619
* 1342 1
+ 51 5621
= 5620 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5618 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5514 1294
imp 1112 5636
imp 5635 5637
imp 911 5638
imp 5604 5639
all 5640
all 5641
= 407 1063
imp 5643 89
all 5644
imp 5645 89
= 59 1342
imp 5647 89
all 5648
imp 5649 89
= 1 1063
imp 585 5651
imp 5650 5652
all 5653
imp 5654 89
imp 5646 5655
imp 5656 89
* 1473 5
+ 17 5658
* 1473 1
+ 51 5660
= 5659 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 3445 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 915 1382
imp 1112 5675
imp 5674 5676
imp 911 5677
imp 5657 5678
all 5679
all 5680
all 5681
spec 3471 142 5506
spec 5682 127 5683
spec 5642 17 5684
spec 5589 5 5685
spec 5547 1 5686
mp 2950 5687 5506
mp 911 5688 5506
mp 3462 5689 5506
mp 1112 5690 5506
mp 915 5691 5506
mp 929 5506 5692
imp 1024 3868
all 5694
all 5695
imp 5696 1101
imp 5697 89
imp 5698 89
imp 422 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 5533
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 2701 5713
imp 250 5714
all 5715
imp 1024 4315
all 5717
all 5718
imp 5719 1101
imp 5720 89
imp 5721 89
imp 422 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 5578
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 315 5736
imp 250 5737
all 5738
+ 429 69
= 5740 5482
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5739 5747
imp 5712 5748
imp 250 5749
imp 5521 5750
imp 2400 5578
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5395 5630
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 315 5762
imp 250 5763
all 5764
+ 486 69
= 5766 5482
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5765 5773
imp 5756 5774
imp 250 5775
imp 5562 5776
all 5777
spec 5495 142 5506
spec 5778 127 5779
spec 5751 17 5780
mp 2950 5781 5506
mp 911 5782 5506
mp 3462 5783 5506
mp 5716 5784 5506
mp 5505 5693 5785
intro 5786
intro 5787
intro 5788
intro 5789
intro 5790
intro 5791
intro 5792
gen 5793
gen 5794
gen 5795
gen 5796
gen 5797
intro 5798
imp 797 908
imp 5304 206
imp 5801 89
imp 5800 5802
imp 5803 89
imp 5804 89
all 5805
= 25 321
imp 5807 89
all 5808
imp 5809 89
imp 5810 798
imp 2955 206
imp 5812 89
imp 5811 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
spec 2578 17 5506
spec 5818 51 5819
+ 321 163
+ 51 601
= 5821 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5395 89
all 5830
imp 3351 89
all 5832
imp 5833 89
spec 2435 17 5506
spec 5834 1 5835
imp 485 3337
all 5837
all 5838
imp 5839 521
imp 5840 89
imp 5841 89
imp 422 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 3457
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
+ 429 636
= 5856 648
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
+ 0 51
spec 3 51 5506
+ 5864 638
= 3410 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
+ 5 51
+ 17 51
= 5875 1
= 5298 142
imp 5566 5877
= 2951 51
imp 5879 89
all 5880
imp 5881 89
imp 5882 1774
imp 5883 89
imp 5878 5884
mp 5878 5506 5506
intro 5886
intro 5887
mp 5885 5506 5888
intro 5889
dne 5890
= 246 406
imp 5892 89
all 5893
imp 5894 89
imp 584 250
imp 5895 5896
imp 123 250
imp 747 5898
all 5899
spec 140 51 5506
spec 5900 406 5901
spec 5897 142 5902
spec 117 51 5506
mp 5895 5903 5904
mp 2943 5506 5506
intro 5906
intro 5907
mp 2949 5506 5908
intro 5909
dne 5910
mp 2943 5905 5911
mp 5566 5891 5912
= 25 42
spec 15 5 5506
spec 5914 51 5915
subst 5876 5298 142 5913 5916
+ 0 671
= 670 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
+ 0 638
= 637 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
+ 0 17
+ 5934 638
= 3083 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5933 5942
+ 127 3115
= 3114 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
+ 321 17
+ 5952 3113
+ 2956 3115
= 5953 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5951 5961
all 5962
+ 142 3446
+ 127 3448
= 5964 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
+ 148 3446
+ 2956 3448
= 5973 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5972 5981
all 5982
all 5983
spec 3095 17 5506
spec 5984 5 5985
spec 5963 0 5986
spec 5943 51 5987
= 3410 5926
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 3046 5995
spec 694 17 5506
spec 5996 5 5997
mp 605 5998 5506
mp 5925 5988 5999
subst 5873 5874 142 5917 6000
subst 5863 5864 51 5865 6001
intro 6002
imp 2742 5736
imp 250 6004
all 6005
imp 5712 3046
imp 6006 6007
imp 5538 6008
imp 797 6009
imp 485 4315
all 6011
all 6012
imp 6013 521
imp 6014 89
imp 6015 89
imp 422 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 5578
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 1024 3596
all 6030
all 6031
imp 6032 1101
imp 6033 89
imp 6034 89
imp 422 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 5630
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 856 6049
imp 250 6050
all 6051
imp 5735 555
imp 6052 6053
imp 6029 6054
imp 747 6055
all 6056
imp 532 5630
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 3351 5669
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 856 6068
imp 250 6069
all 6070
imp 5761 555
imp 6071 6072
imp 6062 6073
imp 747 6074
all 6075
all 6076
spec 5475 142 5506
spec 6077 127 6078
spec 6057 17 6079
spec 6010 5 6080
mp 911 6081 5506
mp 3462 6082 5506
mp 5716 6083 5506
mp 5855 6084 5506
mp 605 6003 6085
intro 6086
spec 5853 1 5506
mp 5395 5506 5506
imp 5885 89
imp 2854 578
imp 805 6091
all 6092
imp 5514 578
imp 2854 6094
all 6095
= 246 423
imp 6097 89
all 6098
imp 6099 89
+ 51 17
= 6101 321
imp 6100 6102
= 1542 51
imp 6104 89
all 6105
imp 6106 89
imp 6107 2470
imp 6108 89
imp 6103 6109
imp 6110 89
imp 5850 3456
imp 6111 6112
imp 6096 6113
imp 5521 6114
imp 5555 578
imp 5514 6116
all 6117
= 246 429
imp 6119 89
all 6120
imp 6121 89
= 5298 423
imp 6122 6123
+ 429 1
= 6125 51
imp 6126 89
all 6127
imp 6128 89
imp 6129 1774
imp 6130 89
imp 6124 6131
imp 6132 89
imp 5707 5532
imp 6133 6134
imp 6118 6135
imp 5562 6136
all 6137
imp 5597 578
imp 915 6139
all 6140
= 246 486
imp 6142 89
all 6143
imp 6144 89
= 5298 429
imp 6145 6146
+ 486 1
= 6148 51
imp 6149 89
all 6150
imp 6151 89
imp 6152 1774
imp 6153 89
imp 6147 6154
imp 6155 89
imp 2400 5577
imp 6156 6157
imp 6141 6158
imp 5604 6159
all 6160
all 6161
spec 5324 142 5506
spec 6162 127 6163
spec 6138 5 6164
spec 6115 1 6165
mp 2950 6166 5506
imp 2854 5317
all 6168
imp 5514 2887
all 6170
imp 569 6094
all 6172
imp 6171 6173
spec 3306 142 5506
spec 6174 127 6175
= 3115 321
imp 6177 89
all 6178
imp 6179 89
= 3448 423
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 5735 6185
imp 250 6186
imp 5562 6187
imp 2400 5630
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
= 5524 17
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6193 6198
imp 250 6199
imp 5604 6200
all 6201
spec 3430 321 5506
spec 6202 142 6203
spec 6188 127 6204
mp 5521 6205 5506
mp 797 6206 5506
mp 5538 6207 5506
mp 5518 5506 5506
intro 6209
intro 6210
mp 5520 5506 6211
intro 6212
dne 6213
spec 5517 1 6214
mp 2854 6215 5506
mp 585 6216 5506
subst 2854 1 321 6217 5506
mp 6180 6208 6218
intro 6219
dne 6220
intro 6221
intro 6222
gen 6223
mp 6169 6176 6224
mp 6093 6167 6225
mp 6090 6226 5506
mp 5395 6227 5506
mp 5334 6089 6228
intro 6229
mp 5397 6088 6230
intro 6231
mp 5855 6087 6232
mp 5505 5506 6233
intro 6234
gen 6235
mp 5831 5836 6236
intro 6237
dne 6238
mp 5829 5506 6239
intro 6240
gen 6241
mp 5806 5820 6242
intro 6243
dne 6244
intro 6245
intro 6246
intro 6247
intro 6248
gen 6249
gen 6250
gen 6251
mp 5496 5799 6252
intro 6253
+ 163 1
= 6255 17
imp 6256 89
imp 2701 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
spec 2602 1 5506
spec 2601 5 6265
mp 747 6266 5506
spec 6005 1 5506
= 0 1
imp 6269 89
imp 6270 250
imp 112 6271
spec 225 0 5506
spec 6272 1 6273
spec 112 1 5506
mp 112 6274 6275
refl 0
law 6277
subst 206 0 1 5506 6278
mp 206 5506 6279
intro 6280
mp 6270 6276 6281
mp 250 6268 6282
mp 2701 6283 5506
* 1063 429
+ 6285 423
= 184 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 3868
all 6291
all 6292
* 429 321
+ 6294 142
s 6295
* 6296 5
s 6297
= 453 6298
imp 6299 89
all 6300
imp 6301 89
* 1 6298
+ 6303 127
= 17 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6302 6309
imp 6310 89
imp 6311 89
imp 6293 6312
imp 6313 89
imp 6314 89
imp 422 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 5533
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
= 184 6285
imp 6329 89
all 6330
imp 6331 89
imp 6332 3868
all 6333
all 6334
s 6294
* 6336 5
s 6337
= 453 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 127
= 17 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
imp 6351 89
imp 6335 6352
imp 6353 89
imp 6354 89
imp 422 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 5533
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
* 1342 486
= 184 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 4315
all 6374
all 6375
* 486 423
s 6377
* 6378 5
s 6379
= 453 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 127
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6376 6394
imp 6395 89
imp 6396 89
imp 422 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 5578
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
+ 6369 423
= 184 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 4315
all 6416
all 6417
+ 6377 142
s 6419
* 6420 5
s 6421
= 453 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 127
= 17 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
imp 6435 89
imp 6418 6436
imp 6437 89
imp 6438 89
imp 422 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 5578
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 5735
imp 6410 6453
imp 485 3596
all 6455
all 6456
imp 6457 521
imp 6458 89
imp 6459 89
imp 422 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 5630
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 5345 3596
all 6474
all 6475
imp 6476 5365
imp 6477 89
imp 6478 89
imp 422 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 5630
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 6048
imp 6473 6493
all 6494
imp 532 5669
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 5376 5669
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 5395 5669
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6505 6510
imp 6500 6511
all 6512
all 6513
spec 5405 321 5506
spec 6514 142 6515
spec 6495 163 6516
spec 6454 1 6517
* 1342 423
= 184 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 4315
all 6524
all 6525
* 486 142
s 6527
* 6528 5
s 6529
= 453 6530
imp 6531 89
all 6532
imp 6533 89
* 1 6530
+ 6535 127
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6534 6541
imp 6542 89
imp 6543 89
imp 6526 6544
imp 6545 89
imp 6546 89
imp 422 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 5578
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 5417 3596
all 6561
all 6562
imp 6563 5438
imp 6564 89
imp 6565 89
imp 422 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 5630
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
all 6579
imp 5735 6580
imp 5449 5669
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
all 6586
imp 6193 6587
all 6588
spec 5458 321 5506
spec 6589 142 6590
spec 6581 127 6591
mp 5538 6592 5506
spec 6560 5 6593
mp 6368 6518 6594
+ 161 5
= 1 6596
refl 6255
law 6598
subst 6597 6255 17 5506 6599
subst 5735 17 6255 6600 5506
mp 6328 6595 6601
mp 5712 6284 6602
intro 6603
dne 6604
mp 2667 5506 6605
intro 6606
= 163 17
spec 2665 5 5506
= 161 1
= 161 162
refl 1
law 6612
subst 586 1 0 5506 6613
+ 163 0
+ 161 0
= 1 6616
= 6616 1
+ 2562 0
add0 2562
law 6620
+ 1 0
= 6616 6622
* 1 142
= 671 6624
spec 66 127 5506
spec 6625 5 6626
refl 6615
law 6628
subst 6623 163 2562 6627 6629
subst 6618 6619 2562 6621 6630
subst 6617 6615 2562 6631 6629
subst 6610 2562 6615 6632 6627
subst 6611 0 1 6614 6633
subst 6610 6255 17 5506 6634
mp 6608 6609 6635
intro 6636
mp 2667 5506 6637
intro 6638
mp 207 6607 6639
intro 6640
dne 6641
intro 6642
mp 6256 5506 5506
intro 6644
intro 6645
mp 6258 5506 6646
intro 6647
dne 6648
mp 6256 6643 6649
intro 6650
mp 2701 5506 5506
intro 6652
intro 6653
mp 6258 5506 6654
intro 6655
dne 6656
mp 2701 6651 6657
intro 6658
mp 6259 6659 5506
mp 2667 5506 6660
intro 6661
gen 6662
mp 6261 5506 6663
intro 6664
dne 6665
mp 605 5506 6666
intro 6667
gen 6668
mp 6264 6267 6669
intro 6670
dne 6671
intro 6672
intro 6673
intro 6674
intro 6675
gen 6676
gen 6677
gen 6678
gen 6679
mp 5476 6254 6680
intro 6681
* 429 424
= 184 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 502
all 6688
all 6689
* 321 319
s 6691
* 6692 5
s 6693
= 453 6694
imp 6695 89
all 6696
imp 6697 89
* 1 6694
+ 6699 127
= 17 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6698 6705
imp 6706 89
imp 6707 89
imp 6690 6708
imp 6709 89
imp 6710 89
imp 422 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 5335
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 5454 6724
all 6725
* 423 0
= 184 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 449
all 6732
all 6733
* 142 0
s 6735
* 6736 5
s 6737
= 453 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 127
= 17 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
imp 6751 89
imp 6734 6752
imp 6753 89
imp 6754 89
imp 422 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 3419
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
ind 5454
* 1 0
= 1 3183
mul0 1
law 6772
refl 6770
law 6774
subst 6771 6770 0 6773 6775
imp 2455 732
imp 6777 89
imp 6778 89
imp 422 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
+ 51 669
= 6788 5498
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6787 6796
imp 6797 89
imp 712 449
all 6799
all 6800
imp 6801 1205
imp 6802 89
imp 6803 89
imp 422 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 3419
imp 6813 89
imp 6814 89
spec 6815 51 5506
spec 2385 5 5506
mp 6787 5506 6817
= 3410 648
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
spec 3081 17 5506
spec 6825 51 6826
mp 6795 6818 6827
intro 6828
mp 6798 6816 6829
intro 6830
subst 5400 0 6770 6776 6831
mp 6768 6769 6832
+ 59 5
+ 69 17
= 6835 1
+ 64 5
* 17 6
= 1 6838
= 6838 1
* 5 246
* 17 5298
= 6842 1
+ 5 64
spec 5914 64 5915
* 5 51
+ 6846 59
* 17 51
+ 6848 69
= 6849 1
+ 5 59
+ 17 69
= 6852 25
* 1 17
= 70 6854
spec 66 5 5506
spec 6855 1 6856
refl 6851
law 6858
subst 6853 59 64 6857 6859
+ 1 69
= 6849 6861
spec 53 5 5506
refl 6847
law 6864
subst 6862 6846 5 6863 6865
subst 6850 6851 6844 6860 6866
* 17 246
+ 6848 70
= 6868 6869
* 127 8
+ 163 601
= 6871 6872
all 6873
spec 74 5 5506
spec 6874 51 6875
spec 6870 1 6876
subst 6843 6847 6844 6867 6877
subst 6843 6844 6837 6845 6878
= 6838 70
= 6 1
+ 1 51
spec 15 1 5506
spec 14 51 6883
= 1 5874
= 5874 1
s 6622
+ 5 0
s 6888
= 6889 208
add0 1
law 6891
refl 6887
law 6893
subst 6890 6622 1 6892 6894
addS 1 0
law 6896
subst 6886 6887 208 6895 6897
refl 6882
law 6899
subst 6885 6882 208 6898 6900
subst 6881 6882 246 6884 6901
refl 236
law 6903
subst 6880 208 246 6902 6904
subst 6840 6841 6837 6879 6905
subst 6839 236 6837 6906 6904
= 6835 42
refl 6834
law 6909
subst 6908 59 64 6857 6910
subst 6836 6837 236 6907 6911
* 486 429
= 184 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 3337
all 6918
all 6919
* 423 321
s 6921
* 6922 5
s 6923
= 453 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 127
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 89
imp 6920 6938
imp 6939 89
imp 6940 89
imp 422 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 3457
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
+ 6913 423
= 184 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 3337
all 6960
all 6961
+ 6921 142
s 6963
* 6964 5
s 6965
= 453 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 127
= 17 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
imp 6979 89
imp 6962 6980
imp 6981 89
imp 6982 89
imp 422 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 3457
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 5464 6996
imp 6954 6997
imp 485 3868
all 6999
all 7000
imp 7001 521
imp 7002 89
imp 7003 89
imp 422 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 5533
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 5345 3868
all 7018
all 7019
imp 7020 5365
imp 7021 89
imp 7022 89
imp 422 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 5533
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 5712 7036
imp 7017 7037
all 7038
imp 532 5578
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 5395 5578
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 5376 5578
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7049 7054
imp 7044 7055
all 7056
all 7057
spec 5411 127 5506
spec 7058 17 7059
spec 7039 59 7060
spec 6998 5 7061
mp 5454 7062 5506
mp 5340 7063 5506
subst 5464 6834 236 6912 7064
intro 7065
gen 7066
mp 6726 6833 7067
intro 7068
gen 7069
gen 7070
gen 7071
mp 5459 6682 7072
intro 7073
+ 486 429
= 184 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 3337
all 7080
all 7081
+ 423 321
s 7083
* 7084 5
s 7085
= 453 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 127
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
imp 7099 89
imp 7082 7100
imp 7101 89
imp 7102 89
imp 422 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 3457
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
+ 1063 486
= 184 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 3868
all 7122
all 7123
s 5341
* 7125 5
s 7126
= 453 7127
imp 7128 89
all 7129
imp 7130 89
* 1 7127
+ 7132 127
= 17 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7131 7138
imp 7139 89
imp 7140 89
imp 7124 7141
imp 7142 89
imp 7143 89
imp 422 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 5533
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
s 2733
+ 7158 1
= 7159 7086
imp 7160 89
all 7161
imp 7162 89
+ 7091 2733
= 17 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7163 7169
imp 7170 89
imp 7171 89
imp 7082 7172
imp 7173 89
imp 7174 89
imp 422 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
+ 786 3446
= 7184 3449
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7183 7192
imp 7193 89
spec 7155 59 5506
imp 1294 3868
all 7196
all 7197
imp 7198 1426
imp 7199 89
imp 7200 89
imp 422 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
= 3357 7127
imp 7210 89
all 7211
imp 7212 89
+ 7132 3355
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
imp 7221 89
imp 7124 7222
imp 7223 89
imp 7224 89
imp 422 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7209 7233
+ 1342 423
= 184 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 4315
all 7240
all 7241
* 423 127
s 7243
+ 7244 1
+ 486 142
s 7246
* 7247 5
s 7248
= 7245 7249
imp 7250 89
all 7251
imp 7252 89
* 1 7249
+ 7254 7243
= 17 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7253 7260
imp 7261 89
imp 7262 89
imp 7242 7263
imp 7264 89
imp 7265 89
imp 422 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 5730 7274
all 7275
imp 3434 1313
imp 7277 89
imp 7278 89
imp 422 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
+ 1473 423
= 184 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 3596
all 7293
all 7294
+ 1063 142
s 7296
* 7297 5
s 7298
= 3357 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 3355
= 17 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
imp 7312 89
imp 7295 7313
imp 7314 89
imp 7315 89
imp 422 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 6043 7324
all 7325
all 7326
imp 3882 7327
imp 1024 4453
all 7329
all 7330
imp 7331 1101
imp 7332 89
imp 7333 89
imp 422 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 1252 4453
all 7343
all 7344
imp 7345 3370
imp 7346 89
imp 7347 89
imp 422 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7342 7356
all 7357
all 7358
imp 5730 7359
all 7360
spec 3387 142 5506
spec 7361 127 7362
spec 7328 5 7363
mp 7287 7364 5506
spec 7276 17 7365
spec 7234 1 7366
mp 5850 7367 5506
mp 7183 5506 7368
+ 2733 5522
+ 17 5524
= 7370 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
* 51 51
spec 56 51 5506
+ 7379 5524
= 5523 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
refl 59
law 7389
+ 127 3446
= 7391 3449
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
+ 142 5522
= 7399 5525
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
+ 127 5522
= 7407 7371
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
* 51 17
+ 7415 5524
= 7370 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7414 7423
imp 7406 7424
+ 321 5567
= 7426 5570
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
+ 127 5567
+ 17 5569
= 7434 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
+ 3355 5567
+ 7415 5569
= 7443 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7442 7451
imp 7433 7452
all 7453
+ 423 5619
+ 142 5621
= 7455 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
+ 127 5619
+ 17 5621
= 7464 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
+ 7243 5619
+ 161 5621
= 7473 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7472 7481
imp 7463 7482
all 7483
all 7484
+ 321 5658
+ 142 5660
= 7486 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
+ 127 5658
+ 17 5660
= 7495 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
+ 3355 5658
+ 161 5660
= 7504 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7503 7512
imp 7494 7513
all 7514
all 7515
all 7516
spec 3408 321 5506
spec 7517 5 7518
spec 7485 51 7519
spec 7454 1 7520
spec 7425 51 7521
mp 7398 7522 5506
mp 3456 7523 5506
subst 7388 59 59 7390 7524
subst 7378 7379 51 7380 7525
mp 7191 7369 7526
intro 7527
mp 7194 7195 7528
intro 7529
intro 7530
mp 3456 5506 5506
intro 7532
intro 7533
mp 5851 5506 7534
intro 7535
dne 7536
mp 3456 7531 7537
intro 7538
mp 5850 5506 5506
intro 7540
intro 7541
mp 5851 5506 7542
intro 7543
dne 7544
mp 5850 7539 7545
intro 7546
mp 5852 7547 5506
mp 7157 5506 7548
intro 7549
gen 7550
mp 5854 5506 7551
intro 7552
dne 7553
intro 7554
mp 5334 5506 5506
intro 7556
intro 7557
mp 5336 5506 7558
intro 7559
dne 7560
mp 5334 7555 7561
intro 7562
mp 532 5506 5506
intro 7564
intro 7565
mp 5336 5506 7566
intro 7567
dne 7568
mp 532 7563 7569
intro 7570
mp 5337 7571 5506
mp 7116 5506 7572
intro 7573
gen 7574
mp 5339 5506 7575
intro 7576
dne 7577
intro 7578
intro 7579
gen 7580
gen 7581
gen 7582
gen 7583
mp 5412 7074 7584
intro 7585
imp 7209 5533
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7209 89
all 7592
imp 5730 89
all 7594
imp 7595 89
spec 2435 142 5506
spec 7596 17 7597
imp 1382 4315
all 7599
all 7600
imp 7601 3612
imp 7602 89
imp 7603 89
imp 422 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 5578
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
spec 7615 1 5506
mp 7209 5506 5506
+ 161 5522
= 7620 5525
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
+ 161 5524
= 5523 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
+ 3355 5569
= 7434 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
= 7443 7435
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 7442
imp 7643 7651
+ 142 5619
+ 127 5621
= 7653 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
= 7653 7465
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7472 7668
imp 7661 7669
all 7670
+ 142 5658
+ 127 5660
= 7672 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
= 7672 7496
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7503 7687
imp 7680 7688
all 7689
all 7690
spec 667 423 5506
spec 7691 1 7692
spec 7671 70 7693
spec 7652 51 7694
= 7620 7371
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
= 5568 7636
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7650 7709
= 5620 7654
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7472 7717
all 7718
spec 691 423 5506
spec 7719 70 7720
spec 7710 1 7721
spec 56 1 5506
* 51 127
+ 7724 5569
= 5568 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
refl 70
law 7733
* 321 17
+ 7735 5567
= 7736 7444
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7433 7743
= 7455 7654
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
* 423 17
+ 7752 5619
+ 786 5621
= 7753 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7751 7761
all 7762
+ 161 5658
+ 786 5660
= 7764 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7680 7772
all 7773
all 7774
spec 3320 423 5506
spec 7775 17 7776
spec 7763 51 7777
spec 7744 1 7778
mp 7406 7779 5506
subst 7732 70 70 7734 7780
subst 7650 55 1 7723 7781
mp 7702 7722 7782
mp 7635 7695 7783
= 1 163
= 320 7127
imp 7786 89
all 7787
imp 7788 89
+ 7132 142
= 17 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 89
imp 7124 7798
imp 7799 89
imp 7800 89
imp 422 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
+ 1342 1063
= 184 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 4315
all 7815
all 7816
* 423 142
s 7818
+ 7819 1
s 7075
* 7821 5
s 7822
= 7820 7823
imp 7824 89
all 7825
imp 7826 89
* 1 7823
+ 7828 7818
= 17 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7827 7834
imp 7835 89
imp 7836 89
imp 7817 7837
imp 7838 89
imp 7839 89
imp 422 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
= 453 7823
imp 7849 89
all 7850
imp 7851 89
+ 7828 127
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 7860 89
imp 7817 7861
imp 7862 89
imp 7863 89
imp 422 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 163 1
imp 7872 7873
imp 7848 7874
+ 1473 1342
= 184 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 3596
all 7881
all 7882
s 7117
* 7884 5
s 7885
= 320 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 142
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
imp 7899 89
imp 7883 7900
imp 7901 89
imp 7902 89
imp 422 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
= 453 7886
imp 7912 89
all 7913
imp 7914 89
+ 7891 127
= 17 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
imp 7923 89
imp 7883 7924
imp 7925 89
imp 7926 89
imp 422 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 119
imp 7911 7936
all 7937
imp 485 4453
all 7939
all 7940
imp 7941 1231
imp 7942 89
imp 7943 89
imp 422 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7941 521
imp 7953 89
imp 7954 89
imp 422 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 119
imp 7952 7964
all 7965
all 7966
spec 2526 321 5506
spec 7967 1340 7968
spec 7938 70 7969
spec 7875 5 7970
= 7245 7823
imp 7972 89
all 7973
imp 7974 89
+ 7828 7243
= 17 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
imp 7983 89
imp 7817 7984
imp 7985 89
imp 7986 89
imp 422 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7612 7995
* 429 127
s 7997
+ 7998 1
= 7999 7299
imp 8000 89
all 8001
imp 8002 89
+ 7304 7997
= 17 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8003 8009
imp 8010 89
imp 8011 89
imp 7295 8012
imp 8013 89
imp 8014 89
imp 422 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 6043 8023
all 8024
imp 3871 1685
imp 8026 89
imp 8027 89
imp 422 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
+ 1594 423
= 184 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 4453
all 8042
all 8043
+ 1342 142
s 8045
* 8046 5
s 8047
= 3357 8048
imp 8049 89
all 8050
imp 8051 89
* 1 8048
+ 8053 3355
= 17 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
imp 8061 89
imp 8044 8062
imp 8063 89
imp 8064 89
imp 422 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 7342 8073
all 8074
all 8075
imp 4342 8076
imp 1024 4016
all 8078
all 8079
imp 8080 1101
imp 8081 89
imp 8082 89
imp 422 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 1252 4016
all 8092
all 8093
imp 8094 3370
imp 8095 89
imp 8096 89
imp 422 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8091 8105
all 8106
all 8107
imp 6043 8108
all 8109
spec 3387 321 5506
spec 8110 142 8111
spec 8077 17 8112
mp 8036 8113 5506
spec 8025 127 8114
spec 7996 1 8115
mp 7209 8116 5506
mp 7233 7971 8117
mp 7809 8118 5506
subst 7785 70 5 8119 7734
subst 5577 5 70 8120 5506
mp 7627 7784 8121
mp 5532 7619 8122
intro 8123
mp 7588 7618 8124
intro 8125
mp 7617 5506 8126
intro 8127
gen 8128
mp 7593 7598 8129
intro 8130
dne 8131
intro 8132
mp 7112 5506 7534
intro 8134
dne 8135
mp 3456 8133 8136
intro 8137
mp 7111 5506 5506
intro 8139
intro 8140
mp 7112 5506 8141
intro 8142
dne 8143
mp 7111 8138 8144
intro 8145
mp 7113 8146 5506
mp 7591 5506 8147
intro 8148
gen 8149
mp 7115 5506 8150
intro 8151
dne 8152
intro 8153
mp 5334 8154 7561
intro 8155
mp 532 8156 7569
intro 8157
mp 5337 8158 5506
mp 5855 5506 8159
intro 8160
gen 8161
mp 5339 5506 8162
intro 8163
dne 8164
intro 8165
intro 8166
gen 8167
gen 8168
gen 8169
gen 8170
mp 5406 7586 8171
intro 8172
= 638 142
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
= 6101 142
imp 5566 8179
imp 5882 2470
imp 8181 89
imp 8180 8182
imp 8183 89
imp 532 5334
imp 8184 8185
imp 8178 8186
imp 2950 8187
imp 6180 89
= 5298 321
imp 6100 8190
imp 6107 1774
imp 8192 89
imp 8191 8193
imp 8194 89
imp 3351 3456
imp 8195 8196
imp 8189 8197
imp 5521 8198
all 8199
= 3448 127
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 2400 5532
imp 6133 8206
imp 8205 8207
imp 5562 8208
all 8209
all 8210
spec 5315 127 5506
spec 8211 17 8212
spec 8200 5 8213
spec 8188 1 8214
mp 5157 8215 5506
imp 805 2922
all 8217
imp 8218 5297
imp 5297 8218
imp 8220 89
imp 8219 8221
imp 2854 2887
all 8223
imp 2991 89
imp 8224 8225
imp 8225 8224
imp 8227 89
imp 8226 8228
imp 8229 89
imp 2950 8230
spec 3303 127 5506
spec 8231 17 8232
mp 5157 8233 5506
mp 8219 5506 5506
intro 8235
intro 8236
mp 8222 8234 8237
intro 8238
dne 8239
imp 569 5317
all 8241
imp 3280 8242
spec 3306 17 5506
spec 8243 127 8244
mp 5319 8245 5506
mp 8218 8240 8246
mp 5297 8216 8247
mp 5308 8248 5506
mp 2400 8249 5506
intro 8250
intro 8251
intro 8252
intro 8253
gen 8254
gen 8255
gen 8256
gen 8257
mp 5325 8173 8258
intro 8259
* 142 51
+ 8261 638
= 3308 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
+ 2874 3113
+ 6848 3115
= 8270 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
= 3124 5327
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8278 8285
imp 8224 8286
+ 2869 3446
+ 2874 3448
= 8288 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 5972
imp 6171 8297
all 8298
imp 5555 2887
all 8300
+ 2869 5522
+ 2874 5524
= 8302 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
+ 127 5524
= 7399 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8310 8318
imp 8301 8319
all 8320
all 8321
spec 3294 127 5506
spec 8322 1 8323
spec 8299 51 8324
spec 8287 17 8325
mp 2947 5506 5506
intro 8327
intro 8328
mp 2949 5506 8329
intro 8330
dne 8331
spec 2946 1 8332
mp 805 8333 5506
mp 585 8334 5506
subst 805 1 142 8335 5506
mp 8177 5506 8336
intro 8337
dne 8338
intro 8339
intro 8340
gen 8341
mp 8218 8326 8342
* 321 51
+ 8344 3115
= 5326 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
= 601 533
spec 66 17 5506
spec 8353 1 8354
subst 7785 70 6854 8355 7734
= 3247 3125
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
* 127 51
= 1 8364
spec 53 17 5506
refl 6848
law 8367
subst 8365 6848 17 8366 8368
= 2403 1299
imp 8370 89
all 8371
imp 8372 89
+ 1304 2401
= 17 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 89
imp 5231 8382
imp 8383 89
imp 8384 89
imp 422 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 1382 502
all 8394
all 8395
imp 8396 3612
imp 8397 89
imp 8398 89
imp 422 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
+ 321 3115
= 5326 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8407 8415
imp 1346 2452
all 8417
all 8418
imp 8419 4331
imp 8420 89
imp 8421 89
imp 422 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
= 3447 5965
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8430 8437
all 8438
spec 5295 127 5506
mp 5157 8440 5506
spec 8439 17 8441
spec 8416 6854 8442
imp 929 502
all 8444
all 8445
* 142 423
s 8447
+ 8448 1
* 258 5
s 8450
= 8449 8451
imp 8452 89
all 8453
imp 8454 89
* 1 8451
+ 8456 8447
= 17 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8455 8462
imp 8463 89
imp 8464 89
imp 8446 8465
imp 8466 89
imp 8467 89
imp 422 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
= 183 1
mp 5300 5506 5506
intro 8478
intro 8479
mp 5307 5506 8480
intro 8481
dne 8482
spec 5897 127 5902
mp 5895 8484 5904
mp 5150 5506 5506
intro 8486
intro 8487
mp 5156 5506 8488
intro 8489
dne 8490
mp 5150 8485 8491
mp 797 8483 8492
= 1 5875
+ 17 0
s 8495
= 8496 208
add0 5
law 8498
refl 6889
law 8500
subst 8497 6888 5 8499 8501
addS 5 0
law 8503
subst 5876 6889 6 8502 8504
refl 5874
law 8506
subst 8494 5874 6 8505 8507
subst 8477 5874 5298 5916 8508
subst 8477 5298 127 8493 8509
* 127 423
s 8511
+ 8512 1
= 8513 2536
imp 8514 89
all 8515
imp 8516 89
+ 2541 8511
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 2534 8526
imp 8527 89
imp 8528 89
imp 422 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 532 8537
imp 428 3337
all 8539
all 8540
* 127 429
s 8542
+ 8543 1
= 8544 456
imp 8545 89
all 8546
imp 8547 89
+ 461 8542
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 8541 8557
imp 8558 89
imp 8559 89
imp 422 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 3351 8568
all 8569
spec 2430 17 5506
spec 8570 5 8571
spec 8538 1 8572
mp 2400 8573 5506
subst 8476 6 127 8510 8574
mp 8393 8443 8575
subst 8363 17 6848 8369 8576
subst 8352 6854 70 8356 8577
mp 8269 8343 8578
intro 8579
intro 8580
intro 8581
intro 8582
gen 8583
gen 8584
gen 8585
gen 8586
mp 5316 8260 8587
intro 8588
* 5 424
s 8590
+ 8591 1
= 8592 435
imp 8593 89
all 8594
imp 8595 89
+ 440 8590
= 142 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8596 8602
imp 8603 89
imp 300 8604
imp 485 8605
all 8606
all 8607
imp 8608 521
imp 8609 89
imp 8610 89
imp 422 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
+ 258 671
= 680 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8619 8627
all 8628
imp 5293 8629
all 8630
imp 1024 3198
all 8632
all 8633
imp 8634 1101
imp 8635 89
imp 8636 89
imp 422 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 632
all 8646
ind 5293
= 17 208
imp 8649 89
all 8650
spec 251 5 5506
spec 5897 5 5902
mp 5895 8653 5904
mp 3059 5506 5506
intro 8655
intro 8656
mp 3064 5506 8657
intro 8658
dne 8659
mp 3059 8654 8660
mp 747 8652 8661
= 184 322
imp 8663 89
all 8664
imp 8665 89
imp 8666 3198
all 8667
all 8668
* 3639 5
s 8670
= 320 8671
imp 8672 89
all 8673
imp 8674 89
* 1 8671
+ 8676 142
= 17 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8675 8682
imp 8683 89
imp 8684 89
imp 8669 8685
imp 8686 89
imp 8687 89
imp 422 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
spec 3214 1 5506
spec 3213 5 8697
imp 929 3198
all 8699
all 8700
= 1350 8451
imp 8702 89
all 8703
imp 8704 89
+ 8456 321
= 17 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8705 8711
imp 8712 89
imp 8713 89
imp 8701 8714
imp 8715 89
imp 8716 89
imp 422 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
subst 8725 17 208 5506 5506
mp 8696 8698 8726
refl 5
law 8728
subst 2623 5 0 8727 8729
spec 6825 0 6826
subst 5995 0 5 8730 8731
mp 5925 5506 8732
intro 8733
gen 8734
mp 8651 8662 8735
intro 8736
dne 8737
intro 8738
gen 8739
mp 8647 8648 8740
imp 5242 89
all 8742
imp 5831 89
spec 2435 5 5506
spec 8744 17 8745
+ 319 638
= 647 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
+ 183 636
= 8755 8747
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
+ 142 3113
+ 258 3115
= 8763 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
+ 258 3113
= 8772 3125
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
= 8763 3125
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8779 8786
imp 8771 8787
+ 321 3446
= 8789 5965
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
+ 17 3448
= 7391 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
= 8789 8797
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8804 8811
imp 8796 8812
all 8813
= 7399 7371
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 7414 8821
imp 8318 8822
all 8823
all 8824
spec 667 127 5506
spec 8825 5 8826
spec 8814 208 8827
spec 8788 183 8828
* 5 1351
s 8830
+ 8831 1
= 8832 435
imp 8833 89
all 8834
imp 8835 89
+ 440 8830
= 142 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 300 8844
imp 1382 8845
all 8846
all 8847
imp 8848 1685
imp 8849 89
imp 8850 89
imp 422 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
+ 183 3115
= 8763 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8407 8867
imp 8859 8868
imp 2950 8869
* 5 1481
s 8871
+ 8872 1
= 8873 435
imp 8874 89
all 8875
imp 8876 89
+ 440 8871
= 142 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8877 8883
imp 8884 89
imp 300 8885
imp 1346 8886
all 8887
all 8888
imp 8889 1521
imp 8890 89
imp 8891 89
imp 422 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
+ 183 3448
= 7391 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 5217 8908
imp 8900 8909
imp 5521 8910
all 8911
imp 1477 5128
all 8913
all 8914
imp 8915 2122
imp 8916 89
imp 8917 89
imp 422 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 1477 449
all 8927
all 8928
= 453 1483
imp 8930 89
all 8931
imp 8932 89
+ 1488 127
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8941 89
imp 8929 8942
imp 8943 89
imp 8944 89
imp 422 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
+ 183 5524
= 7407 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8953 8961
imp 8926 8962
imp 5562 8963
all 8964
all 8965
spec 5276 127 5506
spec 8966 17 8967
spec 8912 5 8968
spec 8870 1 8969
mp 5157 8970 5506
mp 5262 8971 5506
mp 5242 8972 5506
mp 5270 8829 8973
+ 322 3115
= 5326 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
= 1 6
refl 208
law 8984
subst 8983 208 246 6902 8985
subst 6886 246 208 8986 6884
+ 127 51
+ 8988 3113
= 8989 3125
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
= 8988 1
= 1 258
= 258 1
+ 1 127
= 128 9000
spec 15 17 5506
spec 9001 51 9002
= 1 8988
+ 127 0
s 9005
= 9006 208
add0 17
law 9008
refl 8496
law 9010
subst 9007 8495 17 9009 9011
addS 17 0
law 9013
subst 8997 8496 183 9012 9014
refl 5875
law 9016
subst 9004 5875 183 9015 9017
subst 8999 5875 6101 9003 9018
refl 183
law 9020
subst 8998 183 6101 9019 9021
subst 8997 6101 183 9022 9003
+ 51 636
= 9024 3411
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
+ 142 638
= 3410 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
= 3124 8408
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
+ 51 3113
= 9047 3125
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
+ 5952 3115
= 8989 9055
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9054 9062
imp 9046 9063
+ 423 3448
= 5964 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
+ 1340 3446
+ 423 17
+ 9074 3448
= 9073 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 8804 9082
imp 9072 9083
all 9084
+ 321 5522
+ 142 5524
= 9086 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
+ 1471 5522
+ 148 5524
= 9095 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 7414 9103
imp 9094 9104
all 9105
all 9106
+ 142 5569
= 7426 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
+ 1471 5567
+ 148 5569
= 9116 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 7442 9124
imp 9115 9125
all 9126
all 9127
all 9128
spec 3147 127 5506
spec 9129 1 9130
spec 9107 17 9131
spec 9085 51 9132
spec 9064 51 9133
spec 8416 1 5506
mp 5242 9135 5506
mp 9039 9134 9136
= 5326 3125
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
spec 3081 127 5506
spec 9144 51 9145
mp 9031 9137 9146
subst 8996 5875 183 9023 9147
subst 8982 6882 208 8987 9148
mp 8762 8974 9149
mp 8754 5506 9150
intro 9151
gen 9152
mp 8743 8746 9153
intro 9154
dne 9155
intro 9156
gen 9157
intro 9158
gen 9159
mp 8631 8741 9160
intro 9161
gen 9162
mp 5296 8589 9163
intro 9164
s 1386
* 9166 5
s 9167
= 453 9168
imp 9169 89
all 9170
imp 9171 89
* 1 9168
+ 9173 127
= 17 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
= 7 1351
imp 9182 89
all 9183
imp 9184 89
imp 9185 3807
all 9186
imp 9187 89
imp 9181 9188
imp 9189 89
imp 9190 89
imp 3484 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 2742 4215
all 9202
imp 9203 89
imp 1020 9204
imp 9205 89
imp 9206 89
imp 3484 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
+ 4248 1
= 9219 321
imp 9220 89
all 9221
imp 9222 89
imp 9223 1774
= 2951 1586
imp 9225 89
all 9226
imp 9227 89
= 3495 3497
v n22
= 184 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 728
all 9235
all 9236
s 3698
* 9238 5
s 9239
= 1350 9240
imp 9241 89
all 9242
imp 9243 89
* 1 9240
+ 9245 321
= 17 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9244 9251
imp 9252 89
imp 9253 89
imp 9237 9254
imp 9255 89
imp 9256 89
imp 422 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 3559
imp 9266 89
imp 9267 89
imp 9229 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9228 9282
imp 9283 89
imp 9224 9284
imp 9285 89
imp 9286 4033
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 3655
imp 9295 89
imp 9296 89
imp 386 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 2742 9305
all 9306
imp 9307 89
imp 1020 9308
imp 9309 89
imp 9310 89
imp 3484 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
all 9322
spec 4071 127 5506
spec 9323 17 9324
spec 9218 258 9325
= 7 1342
imp 9327 89
all 9328
imp 9329 89
* 5 3497
s 9331
+ 9332 1
= 9333 435
imp 9334 89
all 9335
imp 9336 89
+ 440 9331
= 142 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9337 9343
imp 9344 89
imp 300 9345
imp 1382 9346
all 9347
all 9348
imp 9349 3612
imp 9350 89
imp 9351 89
imp 422 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 3625
imp 9361 89
imp 9362 89
imp 9286 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 3655
imp 9372 89
imp 9373 89
imp 386 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9330 9382
all 9383
imp 9384 89
imp 2121 9385
imp 9386 89
imp 9387 89
imp 3484 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
= 3485 1063
imp 9397 89
all 9398
imp 9399 89
imp 9400 1774
+ 1063 1
= 9402 1063
imp 9403 89
all 9404
imp 9405 89
+ 1594 127
= 9407 1594
= 320 3507
imp 9409 89
all 9410
imp 9411 89
+ 3512 142
= 17 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9412 9418
imp 9419 89
imp 9420 89
imp 3504 9421
imp 9422 89
imp 9423 89
imp 422 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 1857
imp 9433 89
imp 9434 89
imp 3532 9435
imp 9436 89
imp 9437 89
imp 9408 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9406 9452
imp 9453 89
imp 9401 9454
imp 9455 89
imp 1785 3596
all 9457
all 9458
= 453 1791
imp 9460 89
all 9461
imp 9462 89
+ 1796 127
= 17 9464
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9463 9469
imp 9470 89
imp 9471 89
imp 9459 9472
imp 9473 89
imp 9474 89
imp 422 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 3625
imp 9484 89
imp 9485 89
imp 9456 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 4354
imp 9495 89
imp 9496 89
imp 9396 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
= 7 1481
imp 9505 89
all 9506
imp 9507 89
imp 9508 4215
all 9509
imp 9510 89
imp 4737 9511
imp 9512 89
imp 9513 89
imp 3484 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
= 7 1473
imp 9523 89
all 9524
imp 9525 89
+ 3505 1
= 9527 321
imp 9528 89
all 9529
imp 9530 89
imp 9531 1774
= 2951 1549
imp 9533 89
all 9534
imp 9535 89
= 3495 3706
v n23
= 184 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 728
all 9543
all 9544
* 4850 5
s 9546
= 1350 9547
imp 9548 89
all 9549
imp 9550 89
* 1 9547
+ 9552 321
= 17 9553
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9551 9558
imp 9559 89
imp 9560 89
imp 9545 9561
imp 9562 89
imp 9563 89
imp 422 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 3559
imp 9573 89
imp 9574 89
imp 9537 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9536 9589
imp 9590 89
imp 9532 9591
imp 9592 89
* 5 3706
s 9594
+ 9595 1
= 9596 435
imp 9597 89
all 9598
imp 9599 89
+ 440 9594
= 142 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 300 9608
imp 1382 9609
all 9610
all 9611
imp 9612 3612
imp 9613 89
imp 9614 89
imp 422 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 3625
imp 9624 89
imp 9625 89
imp 9593 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 3655
imp 9635 89
imp 9636 89
imp 386 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9526 9645
all 9646
imp 9647 89
imp 1839 9648
imp 9649 89
imp 9650 89
imp 3484 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
= 4371 1342
imp 9660 89
all 9661
imp 9662 89
imp 9663 1774
+ 1342 1
= 9665 1342
imp 9666 89
all 9667
imp 9668 89
+ 1557 127
= 9670 1557
= 320 4391
imp 9672 89
all 9673
imp 9674 89
+ 4396 142
= 17 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9683 89
imp 4388 9684
imp 9685 89
imp 9686 89
imp 422 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 1857
imp 9696 89
imp 9697 89
imp 4416 9698
imp 9699 89
imp 9700 89
imp 9671 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9669 9715
imp 9716 89
imp 9664 9717
imp 9718 89
imp 1590 4453
all 9720
all 9721
= 453 1597
imp 9723 89
all 9724
imp 9725 89
+ 1602 127
= 17 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9726 9732
imp 9733 89
imp 9734 89
imp 9722 9735
imp 9736 89
imp 9737 89
imp 422 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 3625
imp 9747 89
imp 9748 89
imp 9719 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 4354
imp 9758 89
imp 9759 89
imp 9659 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9522 9768
imp 4076 9382
all 9770
imp 9771 89
imp 469 9772
imp 9773 89
imp 9774 89
imp 3484 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
+ 4389 1
= 9784 321
imp 9785 89
all 9786
imp 9787 89
imp 9788 1774
= 2951 4105
imp 9790 89
all 9791
imp 9792 89
= 3495 3944
v n24
= 184 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 728
all 9800
all 9801
s 9230
* 9803 5
s 9804
= 1350 9805
imp 9806 89
all 9807
imp 9808 89
* 1 9805
+ 9810 321
= 17 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9809 9816
imp 9817 89
imp 9818 89
imp 9802 9819
imp 9820 89
imp 9821 89
imp 422 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 3559
imp 9831 89
imp 9832 89
imp 9794 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9793 9847
imp 9848 89
imp 9789 9849
imp 9850 89
* 5 3944
s 9852
+ 9853 1
= 9854 435
imp 9855 89
all 9856
imp 9857 89
+ 440 9852
= 142 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
imp 300 9866
imp 1382 9867
all 9868
all 9869
imp 9870 3612
imp 9871 89
imp 9872 89
imp 422 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 3625
imp 9882 89
imp 9883 89
imp 9851 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 3655
imp 9893 89
imp 9894 89
imp 386 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 4094 9903
all 9904
imp 9905 89
imp 1312 9906
imp 9907 89
imp 9908 89
imp 3484 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
= 3933 423
imp 9918 89
all 9919
imp 9920 89
imp 9921 1774
= 1542 1473
imp 9923 89
all 9924
imp 9925 89
= 1547 1586
imp 3979 4278
imp 9928 89
imp 9929 89
imp 9927 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9926 9944
imp 9945 89
imp 9922 9946
imp 9947 89
imp 1346 4016
all 9949
all 9950
imp 9951 4331
imp 9952 89
imp 9953 89
imp 422 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 3625
imp 9963 89
imp 9964 89
imp 9948 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 4354
imp 9974 89
imp 9975 89
imp 9917 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9783 9984
all 9985
imp 9593 4033
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 3655
imp 9995 89
imp 9996 89
imp 386 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 4076 10005
all 10006
imp 10007 89
imp 469 10008
imp 10009 89
imp 10010 89
imp 3484 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
+ 3952 1
= 10020 321
imp 10021 89
all 10022
imp 10023 89
imp 10024 1774
= 2951 3497
imp 10026 89
all 10027
imp 10028 89
= 3495 3698
v n25
= 184 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 728
all 10036
all 10037
s 9538
* 10039 5
s 10040
= 1350 10041
imp 10042 89
all 10043
imp 10044 89
* 1 10041
+ 10046 321
= 17 10047
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 10045 10052
imp 10053 89
imp 10054 89
imp 10038 10055
imp 10056 89
imp 10057 89
imp 422 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 3559
imp 10067 89
imp 10068 89
imp 10030 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10029 10083
imp 10084 89
imp 10025 10085
imp 10086 89
imp 10087 4196
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 3655
imp 10096 89
imp 10097 89
imp 386 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 4094 10106
all 10107
imp 10108 89
imp 1312 10109
imp 10110 89
imp 10111 89
imp 3484 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
= 3687 423
imp 10121 89
all 10122
imp 10123 89
imp 10124 1774
= 1542 1594
imp 10126 89
all 10127
imp 10128 89
= 1547 1549
imp 3734 4278
imp 10131 89
imp 10132 89
imp 10130 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10129 10147
imp 10148 89
imp 10125 10149
imp 10150 89
imp 10151 4345
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 4354
imp 10160 89
imp 10161 89
imp 10120 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10019 10170
all 10171
all 10172
spec 4369 142 5506
spec 10173 127 10174
spec 9986 142 10175
spec 9769 1 10176
mp 9199 10177 5506
+ 319 3448
= 8789 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
+ 423 5522
+ 322 5524
= 10187 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
+ 424 5569
= 5568 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
* 5 1824
s 10204
+ 10205 1
= 10206 435
imp 10207 89
all 10208
imp 10209 89
+ 440 10204
= 142 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 10210 10216
imp 10217 89
imp 300 10218
imp 1477 10219
all 10220
all 10221
imp 10222 1497
imp 10223 89
imp 10224 89
imp 422 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
= 1535 1483
imp 10234 89
all 10235
imp 10236 89
+ 1488 429
= 17 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
imp 10245 89
imp 10222 10246
imp 10247 89
imp 10248 89
imp 422 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
* 5 1789
s 10258
+ 10259 1
= 10260 435
imp 10261 89
all 10262
imp 10263 89
+ 440 10258
= 142 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10264 10270
imp 10271 89
imp 300 10272
imp 1820 10273
all 10274
all 10275
= 4230 1826
imp 10277 89
all 10278
imp 10279 89
+ 1831 486
= 17 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10280 10286
imp 10287 89
imp 10288 89
imp 10276 10289
imp 10290 89
imp 10291 89
imp 422 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
= 453 1826
imp 10301 89
all 10302
imp 10303 89
+ 1831 127
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10304 10310
imp 10311 89
imp 10312 89
imp 10276 10313
imp 10314 89
imp 10315 89
imp 422 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
= 321 1
imp 10324 10325
imp 10300 10326
* 5 1595
s 10328
+ 10329 1
= 10330 435
imp 10331 89
all 10332
imp 10333 89
+ 440 10328
= 142 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10334 10340
imp 10341 89
imp 300 10342
imp 1785 10343
all 10344
all 10345
imp 10346 3545
imp 10347 89
imp 10348 89
imp 422 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10346 9472
imp 10358 89
imp 10359 89
imp 422 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 119
imp 10357 10369
all 10370
* 5 1558
s 10372
+ 10373 1
= 10374 435
imp 10375 89
all 10376
imp 10377 89
+ 440 10372
= 142 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10378 10384
imp 10385 89
imp 300 10386
imp 485 10387
all 10388
all 10389
imp 10390 1231
imp 10391 89
imp 10392 89
imp 422 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10390 521
imp 10402 89
imp 10403 89
imp 422 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 119
imp 10401 10413
all 10414
all 10415
spec 2526 322 5506
spec 10416 423 10417
spec 10371 142 10418
spec 10327 17 10419
mp 10257 10420 5506
= 1350 2236
imp 10422 89
all 10423
imp 10424 89
+ 2241 321
= 17 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10425 10431
imp 10432 89
= 7 1824
imp 10434 89
all 10435
imp 10436 89
imp 10437 9382
all 10438
imp 10439 89
imp 10433 10440
imp 10441 89
imp 10442 89
imp 3484 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
= 453 1902
imp 10452 89
all 10453
imp 10454 89
+ 1907 127
= 17 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
= 7 1789
imp 10464 89
all 10465
imp 10466 89
imp 10467 9645
all 10468
imp 10469 89
imp 10463 10470
imp 10471 89
imp 10472 89
imp 3484 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 10324
imp 3580 9884
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 3655
imp 10491 89
imp 10492 89
imp 386 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 4076 10501
all 10502
imp 10503 89
imp 469 10504
imp 10505 89
imp 10506 89
imp 3484 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 1024 10343
all 10516
all 10517
imp 10518 1101
imp 10519 89
imp 10520 89
imp 422 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10515 10529
all 10530
spec 5145 321 5506
spec 10531 423 10532
spec 10482 17 10533
mp 10451 10534 5506
mp 10233 10421 10535
refl 142
law 10537
subst 2944 142 17 10536 10538
refl 17
law 10540
subst 2604 17 8 5506 10541
+ 1340 5567
= 10543 7435
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
+ 51 127
= 1 319
= 319 1
+ 1 142
= 143 10554
spec 15 127 5506
spec 10555 51 10556
+ 142 51
= 1 10558
= 10558 1
+ 142 0
s 10561
= 10562 208
add0 127
law 10564
refl 9006
law 10566
subst 10563 9005 127 10565 10567
addS 127 0
law 10569
subst 10560 9006 258 10568 10570
refl 8988
law 10572
subst 10559 8988 258 10571 10573
subst 10553 8988 10551 10557 10574
refl 258
law 10576
subst 10552 258 10551 10575 10577
+ 321 5524
= 5523 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
= 7407 5525
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
+ 142 5567
= 10594 5570
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
+ 6101 5569
= 10543 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 7442 10609
imp 10601 10610
+ 321 5619
= 10612 5622
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
+ 1471 5619
+ 6101 5621
= 10620 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 7472 10628
imp 10619 10629
all 10630
+ 423 5658
= 10632 7487
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
+ 2084 5658
+ 148 5660
= 10640 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 7503 10648
imp 10639 10649
all 10650
all 10651
* 1594 5
+ 321 10653
* 1594 1
+ 142 10655
= 10654 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
+ 127 10653
+ 17 10655
= 10664 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
+ 1471 10653
+ 148 10655
= 10673 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10672 10681
imp 10663 10682
all 10683
all 10684
all 10685
spec 3147 423 5506
spec 10686 5 10687
spec 10652 51 10688
spec 10631 1 10689
spec 10611 127 10690
= 429 208
imp 10692 89
all 10693
spec 251 423 5506
spec 5897 423 5902
mp 5895 10696 5904
mp 5551 5506 5506
intro 10698
intro 10699
mp 5561 5506 10700
intro 10701
dne 10702
mp 5551 10697 10703
mp 6122 10695 10704
= 1350 8671
imp 10706 89
all 10707
imp 10708 89
+ 8676 321
= 17 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10709 10715
imp 10716 89
= 7 319
imp 10718 89
all 10719
imp 10720 89
imp 10721 9645
all 10722
imp 10723 89
imp 10717 10724
imp 10725 89
imp 10726 89
imp 3484 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 4076 9903
all 10736
imp 10737 89
imp 469 10738
imp 10739 89
imp 10740 89
imp 3484 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 5629
= 7 486
imp 10751 89
all 10752
imp 10753 89
= 7 1063
imp 10755 89
all 10756
imp 10757 89
* 5 3698
s 10759
+ 10760 1
= 10761 435
imp 10762 89
all 10763
imp 10764 89
+ 440 10759
= 142 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10765 10771
imp 10772 89
imp 300 10773
imp 1382 10774
all 10775
all 10776
imp 10777 3612
imp 10778 89
imp 10779 89
imp 422 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 3625
imp 10789 89
imp 10790 89
imp 10087 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 3655
imp 10800 89
imp 10801 89
imp 386 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 4076 10810
all 10811
imp 10812 89
imp 469 10813
imp 10814 89
imp 10815 89
imp 3484 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 5668
all 10825
imp 10758 10826
+ 3707 1
= 10828 321
imp 10829 89
all 10830
imp 10831 89
imp 10832 1774
= 2951 3706
imp 10834 89
all 10835
imp 10836 89
= 3495 4107
v n26
= 184 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 728
all 10844
all 10845
s 9795
* 10847 5
s 10848
= 1350 10849
imp 10850 89
all 10851
imp 10852 89
* 1 10849
+ 10854 321
= 17 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10853 10860
imp 10861 89
imp 10862 89
imp 10846 10863
imp 10864 89
imp 10865 89
imp 422 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 3559
imp 10875 89
imp 10876 89
imp 10838 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10837 10891
imp 10892 89
imp 10833 10893
imp 10894 89
imp 10895 4033
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10903 3655
imp 10904 89
imp 10905 89
imp 386 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 4076 10914
all 10915
imp 10916 89
imp 469 10917
imp 10918 89
imp 10919 89
imp 3484 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
+ 17 10653
+ 51 10655
= 10929 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10928 10937
all 10938
imp 9330 10939
all 10940
imp 5657 10941
spec 5171 429 5506
spec 10942 423 10943
mp 5604 10944 5506
spec 10827 1 10945
refl 429
law 10947
subst 5598 429 208 5506 10948
spec 107 208 5506
subst 201 208 429 10949 10950
mp 10754 10946 10951
spec 10750 17 10952
= 4615 8451
imp 10954 89
all 10955
imp 10956 89
+ 8456 423
= 17 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10957 10963
imp 10964 89
imp 2701 9903
all 10966
imp 10967 89
imp 10965 10968
imp 10969 89
imp 10970 89
imp 3484 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
subst 10979 429 208 5506 5506
mp 10735 10953 10980
mp 10601 5506 10981
intro 10982
gen 10983
mp 10694 10705 10984
intro 10985
dne 10986
mp 10593 10691 10987
imp 1477 3868
all 10989
all 10990
= 4615 1483
imp 10992 89
all 10993
imp 10994 89
+ 1488 423
= 17 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10995 11001
imp 11002 89
imp 11003 89
imp 10991 11004
imp 11005 89
imp 11006 89
imp 422 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 9746 4795
imp 11016 89
imp 11017 89
imp 9719 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 1820 4315
all 11027
all 11028
imp 11029 10313
imp 11030 89
imp 11031 89
imp 422 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 119
imp 11026 11041
= 3933 1473
imp 11043 89
all 11044
imp 11045 89
imp 11046 1774
+ 1473 1
= 11048 1473
imp 11049 89
all 11050
imp 11051 89
+ 1586 127
= 11053 1586
= 320 3954
imp 11055 89
all 11056
imp 11057 89
+ 3959 142
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11058 11064
imp 11065 89
imp 11066 89
imp 3951 11067
imp 11068 89
imp 11069 89
imp 422 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 1857
imp 11079 89
imp 11080 89
imp 3979 11081
imp 11082 89
imp 11083 89
imp 11054 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11052 11098
imp 11099 89
imp 11047 11100
imp 11101 89
imp 1553 4016
all 11103
all 11104
= 453 1560
imp 11106 89
all 11107
imp 11108 89
+ 1565 127
= 17 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11109 11115
imp 11116 89
imp 11117 89
imp 11105 11118
imp 11119 89
imp 11120 89
imp 422 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 4795
imp 11130 89
imp 11131 89
imp 11102 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 9483 119
imp 11140 11141
all 11142
= 3687 1594
imp 11144 89
all 11145
imp 11146 89
imp 11147 1774
+ 1594 1
= 11149 1594
imp 11150 89
all 11151
imp 11152 89
+ 1549 127
= 11154 1549
= 320 3709
imp 11156 89
all 11157
imp 11158 89
+ 3714 142
= 17 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11159 11165
imp 11166 89
imp 11167 89
imp 3705 11168
imp 11169 89
imp 11170 89
imp 422 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 1857
imp 11180 89
imp 11181 89
imp 3734 11182
imp 11183 89
imp 11184 89
imp 11155 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11153 11199
imp 11200 89
imp 11148 11201
imp 11202 89
imp 4244 3337
all 11204
all 11205
= 453 4250
imp 11207 89
all 11208
imp 11209 89
+ 4255 127
= 17 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 89
imp 11206 11219
imp 11220 89
imp 11221 89
imp 422 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 4795
imp 11231 89
imp 11232 89
imp 11203 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 1590 449
all 11242
all 11243
imp 11244 9735
imp 11245 89
imp 11246 89
imp 422 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 119
imp 11241 11256
all 11257
all 11258
spec 5247 423 5506
spec 11259 321 11260
spec 11143 1 11261
spec 11042 127 11262
mp 9494 11263 5506
mp 11015 11264 5506
= 5568 7435
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
spec 3081 423 5506
spec 11272 1 11273
subst 7442 1 127 11265 11274
mp 10586 10988 11275
subst 10550 10551 258 10578 11276
subst 10203 8 17 10542 11277
subst 10203 17 142 10539 11278
intro 11279
mp 2502 5506 5506
intro 11281
intro 11282
mp 9495 5506 11283
intro 11284
dne 11285
mp 2502 11280 11286
intro 11287
mp 9494 5506 5506
intro 11289
intro 11290
mp 9495 5506 11291
intro 11292
dne 11293
mp 9494 11288 11294
intro 11295
mp 9496 5506 5506
intro 11297
intro 11298
mp 9498 5506 11299
intro 11300
dne 11301
mp 9496 11296 11302
intro 11303
mp 9396 5506 5506
intro 11305
intro 11306
mp 9498 5506 11307
intro 11308
dne 11309
mp 9396 11304 11310
intro 11311
mp 9499 11312 5506
mp 10195 5506 11313
intro 11314
gen 11315
mp 9501 5506 11316
intro 11317
dne 11318
mp 10186 5506 11319
intro 11320
gen 11321
mp 9504 10178 11322
intro 11323
dne 11324
mp 8771 5506 11325
intro 11326
gen 11327
mp 9201 9326 11328
intro 11329
dne 11330
intro 11331
intro 11332
intro 11333
gen 11334
gen 11335
gen 11336
gen 11337
mp 5277 9165 11338
intro 11339
= 127 17
= 142 1
= 69 1
= 408 1
spec 56 17 5506
= 408 55
imp 5206 1367
imp 11347 89
imp 11348 89
imp 422 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 10991 2122
imp 11358 89
imp 11359 89
imp 422 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 10991 8942
imp 11369 89
imp 11370 89
imp 422 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 119
imp 11368 11380
imp 11029 1840
imp 11382 89
imp 11383 89
imp 422 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 11041
all 11393
imp 6457 1231
imp 11395 89
imp 11396 89
imp 422 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 6468 119
imp 11405 11406
all 11407
all 11408
spec 2526 142 5506
spec 11409 321 11410
spec 11394 1 11411
spec 11381 17 11412
mp 5217 11413 5506
mp 11357 11414 5506
refl 55
law 11416
subst 11346 1 17 11415 11417
subst 11344 7415 17 11345 11418
= 69 64
= 1535 429
imp 11421 89
all 11422
imp 11423 89
imp 11424 206
= 6125 429
imp 11426 89
all 11427
imp 11428 89
+ 1342 127
= 11430 1342
= 320 1560
imp 11432 89
all 11433
imp 11434 89
+ 1565 142
= 17 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
imp 11443 89
imp 1556 11444
imp 11445 89
imp 11446 89
imp 422 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 1931
imp 11456 89
imp 11457 89
imp 1585 11458
imp 11459 89
imp 11460 89
imp 11431 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11429 11475
imp 11476 89
imp 11425 11477
imp 11478 89
imp 11479 578
spec 3181 321 5506
spec 11480 5 11481
mp 5203 11482 5506
subst 11420 5 51 11483 7390
subst 11343 55 17 11419 11484
subst 11342 59 17 11485 5506
intro 11486
mp 4794 5506 5506
intro 11488
intro 11489
mp 5218 5506 11490
intro 11491
dne 11492
mp 4794 11487 11493
intro 11494
mp 5217 5506 5506
intro 11496
intro 11497
mp 5218 5506 11498
intro 11499
dne 11500
mp 5217 11495 11501
intro 11502
mp 5219 5506 5506
intro 11504
intro 11505
mp 5221 5506 11506
intro 11507
dne 11508
mp 5219 11503 11509
intro 11510
mp 5203 5506 5506
intro 11512
intro 11513
mp 5221 5506 11514
intro 11515
dne 11516
mp 5203 11511 11517
intro 11518
mp 5222 11519 5506
mp 11341 5506 11520
intro 11521
gen 11522
mp 5224 5506 11523
intro 11524
dne 11525
mp 37 5506 11526
intro 11527
gen 11528
mp 5227 5506 11529
intro 11530
dne 11531
intro 11532
intro 11533
gen 11534
gen 11535
gen 11536
gen 11537
mp 5248 11340 11538
intro 11539
s 6
+ 11541 1
= 11542 127
imp 11543 89
all 11544
imp 11545 89
s 454
* 11547 5
s 11548
= 453 11549
imp 11550 89
all 11551
imp 11552 89
* 1 11549
+ 11554 127
= 17 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11553 11560
imp 11561 89
= 7 1956
imp 11563 89
all 11564
imp 11565 89
imp 11566 4052
all 11567
imp 11568 89
imp 11562 11569
imp 11570 89
imp 11571 89
imp 3484 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 3418
all 11581
imp 11546 11582
imp 5168 11583
all 11584
= 680 5498
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 4603 11592
all 11593
imp 747 11594
ind 5168
imp 4589 4052
all 11597
imp 11598 89
imp 4585 11599
imp 11600 89
imp 11601 89
imp 3484 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 578
imp 3755 4470
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 3655
imp 11620 89
imp 11621 89
imp 386 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 4589 11630
all 11631
imp 11632 89
imp 4585 11633
imp 11634 89
imp 11635 89
imp 3484 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 578
all 11645
spec 4606 17 5506
spec 11646 5 11647
spec 11611 1 11648
mp 4603 11649 5506
subst 586 1 51 11650 6613
subst 3418 51 1 11651 6827
intro 11652
gen 11653
intro 11654
mp 11595 11596 11655
imp 4749 3625
imp 11657 89
imp 11658 89
imp 4793 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 4354
imp 11668 89
imp 11669 89
imp 4965 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
s 1956
* 11678 5
s 11679
= 453 11680
imp 11681 89
all 11682
imp 11683 89
* 1 11680
+ 11685 127
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11684 11691
imp 11692 89
= 7 4818
imp 11694 89
all 11695
imp 11696 89
imp 11697 3807
all 11698
imp 11699 89
imp 11693 11700
imp 11701 89
imp 11702 89
imp 3484 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
= 320 9168
imp 11712 89
all 11713
imp 11714 89
+ 9173 142
= 17 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11715 11721
imp 11722 89
imp 9185 9382
all 11724
imp 11725 89
imp 11723 11726
imp 11727 89
imp 11728 89
imp 3484 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
= 3485 1386
imp 11738 89
all 11739
imp 11740 89
imp 11741 1774
= 1535 1063
imp 11743 89
all 11744
imp 11745 89
+ 1824 127
= 11747 1594
= 184 3505
imp 11749 89
all 11750
imp 11751 89
imp 11752 728
all 11753
all 11754
* 4838 5
s 11756
= 320 11757
imp 11758 89
all 11759
imp 11760 89
* 1 11757
+ 11762 142
= 17 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11761 11768
imp 11769 89
imp 11770 89
imp 11755 11771
imp 11772 89
imp 11773 89
imp 422 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 1857
imp 11783 89
imp 11784 89
imp 3532 11785
imp 11786 89
imp 11787 89
imp 11748 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11746 11802
imp 11803 89
imp 11742 11804
imp 11805 89
imp 2230 3596
all 11807
all 11808
= 453 2236
imp 11810 89
all 11811
imp 11812 89
+ 2241 127
= 17 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 89
imp 11809 11822
imp 11823 89
imp 11824 89
imp 422 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 3625
imp 11834 89
imp 11835 89
imp 11806 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 4354
imp 11845 89
imp 11846 89
imp 11737 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11711 11855
imp 4076 4215
all 11857
imp 11858 89
imp 469 11859
imp 11860 89
imp 11861 89
imp 3484 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 4094 9645
all 11871
imp 11872 89
imp 1312 11873
imp 11874 89
imp 11875 89
imp 3484 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
= 4371 423
imp 11885 89
all 11886
imp 11887 89
imp 11888 1774
= 1542 1342
imp 11890 89
all 11891
imp 11892 89
= 1547 1557
imp 4416 4278
imp 11895 89
imp 11896 89
imp 11894 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11893 11911
imp 11912 89
imp 11889 11913
imp 11914 89
imp 1346 4453
all 11916
all 11917
imp 11918 4331
imp 11919 89
imp 11920 89
imp 422 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 3625
imp 11930 89
imp 11931 89
imp 11915 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 4354
imp 11941 89
imp 11942 89
imp 11884 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11870 11951
all 11952
imp 4076 9305
all 11954
imp 11955 89
imp 469 11956
imp 11957 89
imp 11958 89
imp 3484 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 9851 4196
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 3655
imp 11976 89
imp 11977 89
imp 386 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 4094 11986
all 11987
imp 11988 89
imp 1312 11989
imp 11990 89
imp 11991 89
imp 3484 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 9948 4345
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 4354
imp 12009 89
imp 12010 89
imp 12000 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 11967 12019
all 12020
all 12021
spec 4369 127 5506
spec 12022 17 12023
spec 11953 6 12024
spec 11856 1 12025
mp 11580 12026 5506
= 5964 3449
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
+ 1340 5522
= 12035 7371
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
+ 51 0
add0 51
law 12044
+ 0 3448
= 3447 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
+ 6101 5524
= 12035 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 7414 12061
imp 7406 12062
= 9116 10602
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 7442 12070
imp 7433 12071
all 12072
+ 2084 5619
+ 148 5621
= 12074 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 7472 12082
imp 7463 12083
all 12084
all 12085
+ 1471 5658
= 12087 10641
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 7503 12094
imp 7494 12095
all 12096
all 12097
all 12098
spec 3147 321 5506
spec 12099 5 12100
spec 12086 51 12101
spec 12073 1 12102
spec 12063 0 12103
imp 9181 11726
imp 12105 89
imp 12106 89
imp 3484 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 5532
= 320 423
imp 12117 89
all 12118
imp 12119 89
= 2286 423
imp 12121 89
all 12122
imp 12123 89
= 320 454
imp 12125 89
all 12126
imp 12127 89
= 1350 1956
imp 12129 89
all 12130
imp 12131 89
= 1957 5
imp 12133 89
all 12134
imp 12135 89
= 1350 5
imp 12137 89
all 12138
imp 12139 89
imp 12136 12140
imp 12132 12141
= 4615 17
imp 12143 89
all 12144
imp 12145 89
= 4615 5
imp 12147 89
all 12148
imp 12149 89
imp 123 12150
imp 12146 12151
all 12152
spec 140 258 5506
spec 12153 3639 12154
spec 12142 321 12155
spec 117 258 5506
mp 12128 12156 12157
mp 12124 12158 5506
mp 12120 5506 12159
spec 12116 5 12160
mp 4965 12161 5506
mp 7398 12104 12162
= 3115 5
imp 12164 89
all 12165
imp 12166 89
= 3448 5
imp 12168 89
all 12169
imp 12170 89
+ 0 5524
= 5523 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12171 12179
spec 694 321 5506
spec 12180 1 12181
= 246 319
imp 12183 89
all 12184
imp 12185 89
= 246 322
imp 12187 89
all 12188
imp 12189 89
= 1957 429
imp 12191 89
all 12192
imp 12193 89
imp 11844 12171
imp 12194 12195
imp 12190 12196
imp 5562 12197
= 4371 142
imp 12199 89
all 12200
imp 12201 89
imp 12202 1774
= 143 1342
imp 12204 89
all 12205
imp 12206 89
= 1780 1557
imp 4416 1860
imp 12209 89
imp 12210 89
imp 12208 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12207 12225
imp 12226 89
imp 12203 12227
imp 12228 89
imp 1294 4453
all 12230
all 12231
imp 12232 1426
imp 12233 89
imp 12234 89
imp 422 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 3625
imp 12244 89
imp 12245 89
imp 12229 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
= 5524 5
imp 12255 89
all 12256
imp 12257 89
imp 12254 12258
imp 1294 12259
imp 747 12260
imp 5604 12261
all 12262
= 3933 142
imp 12264 89
all 12265
imp 12266 89
imp 12267 1774
= 143 1473
imp 12269 89
all 12270
imp 12271 89
= 1780 1586
imp 3979 1860
imp 12274 89
imp 12275 89
imp 12273 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12272 12290
imp 12291 89
imp 12268 12292
imp 12293 89
imp 12294 5065
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
= 5569 5
imp 12303 89
all 12304
imp 12305 89
imp 12302 12306
imp 1382 12307
imp 747 12308
imp 5657 12309
all 12310
all 12311
spec 5164 321 5506
spec 12312 142 12313
spec 12263 258 12314
spec 12198 1 12315
mp 5521 12316 5506
spec 256 127 5506
mp 12186 12317 12318
mp 12124 12319 5506
mp 11667 12320 5506
mp 12167 12182 12321
mp 12053 12163 12322
subst 12042 12043 51 12045 12323
subst 5532 8 17 10542 12324
intro 12325
mp 11668 5506 11283
intro 12327
dne 12328
mp 2502 12326 12329
intro 12330
mp 11667 5506 5506
intro 12332
intro 12333
mp 11668 5506 12334
intro 12335
dne 12336
mp 11667 12331 12337
intro 12338
mp 11669 5506 5506
intro 12340
intro 12341
mp 11671 5506 12342
intro 12343
dne 12344
mp 11669 12339 12345
intro 12346
mp 4965 5506 5506
intro 12348
intro 12349
mp 11671 5506 12350
intro 12351
dne 12352
mp 4965 12347 12353
intro 12354
mp 11672 12355 5506
mp 12034 5506 12356
intro 12357
gen 12358
mp 11674 5506 12359
intro 12360
dne 12361
mp 8285 5506 12362
intro 12363
gen 12364
mp 11677 12027 12365
intro 12366
dne 12367
intro 12368
gen 12369
intro 12370
intro 12371
gen 12372
mp 11585 11656 12373
intro 12374
gen 12375
gen 12376
mp 5172 11540 12377
intro 12378
= 638 17
imp 12380 89
all 12381
imp 12382 89
= 3115 127
imp 12384 89
all 12385
imp 12386 89
subst 2604 17 59 5506 10541
= 3115 17
imp 12389 89
all 12390
imp 12391 89
= 3448 163
imp 12393 89
all 12394
imp 12395 89
imp 8204 12396
= 5524 69
imp 12398 89
all 12399
imp 12400 89
imp 6197 12401
all 12402
spec 702 321 5506
spec 12403 5 12404
spec 12397 1 12405
imp 3825 206
imp 3556 1931
imp 12408 89
imp 12409 89
imp 1585 12410
imp 12411 89
imp 12412 89
imp 3831 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 3830 12427
imp 12428 89
imp 12407 12429
imp 12430 89
imp 12431 12171
imp 2786 89
= 4230 17
imp 12434 89
all 12435
imp 12436 89
imp 12437 206
= 25 486
imp 12439 89
all 12440
imp 12441 89
= 1471 1473
imp 4275 2048
imp 12444 89
imp 12445 89
imp 12443 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12442 12460
imp 12461 89
imp 12438 12462
imp 12463 89
imp 12464 12258
all 12465
imp 4094 12466
imp 207 12467
imp 5562 12468
spec 3071 321 5506
spec 12469 127 12470
mp 5521 12471 5506
= 0 127
imp 250 6270
spec 204 0 5506
spec 12474 127 12475
mp 797 12476 5506
refl 127
law 12478
subst 5151 127 0 5506 12479
mp 12473 12477 12480
intro 12481
mp 12433 12472 12482
mp 12120 12483 5506
spec 12432 5 12484
mp 5062 12485 5506
mp 12392 12406 12486
subst 12171 59 17 12388 12487
intro 12488
mp 3624 5506 5506
intro 12490
intro 12491
mp 5063 5506 12492
intro 12493
dne 12494
mp 3624 12489 12495
intro 12496
mp 3445 5506 5506
intro 12498
intro 12499
mp 5063 5506 12500
intro 12501
dne 12502
mp 3445 12497 12503
intro 12504
mp 5064 5506 5506
intro 12506
intro 12507
mp 5066 5506 12508
intro 12509
dne 12510
mp 5064 12505 12511
intro 12512
mp 5062 5506 5506
intro 12514
intro 12515
mp 5066 5506 12516
intro 12517
dne 12518
mp 5062 12513 12519
intro 12520
mp 5067 12521 5506
mp 12387 5506 12522
intro 12523
gen 12524
mp 5069 5506 12525
intro 12526
dne 12527
mp 12383 5506 12528
intro 12529
gen 12530
mp 5072 5506 12531
intro 12532
dne 12533
intro 12534
intro 12535
intro 12536
intro 12537
gen 12538
gen 12539
gen 12540
gen 12541
mp 5165 12379 12542
intro 12543
+ 2234 1
= 12545 321
imp 12546 89
all 12547
imp 12548 89
imp 12549 1774
= 2951 1481
imp 12551 89
all 12552
imp 12553 89
= 3495 1595
= 184 3952
imp 12556 89
all 12557
imp 12558 89
imp 12559 728
all 12560
all 12561
s 3505
* 12563 5
s 12564
= 1350 12565
imp 12566 89
all 12567
imp 12568 89
* 1 12565
+ 12570 321
= 17 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12569 12576
imp 12577 89
imp 12578 89
imp 12562 12579
imp 12580 89
imp 12581 89
imp 422 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 3559
imp 12591 89
imp 12592 89
imp 12555 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12554 12607
imp 12608 89
imp 12550 12609
imp 12610 89
imp 12611 4033
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 3655
imp 12620 89
imp 12621 89
imp 386 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 11566 12630
all 12631
imp 12632 89
imp 11562 12633
imp 12634 89
imp 12635 89
imp 3484 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 428 5128
all 12645
all 12646
imp 12647 470
imp 12648 89
imp 12649 89
imp 422 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12644 12658
all 12659
imp 5144 12660
all 12661
imp 5566 1774
= 2951 0
imp 12664 89
all 12665
imp 12666 89
= 3495 0
= 1350 409
imp 12669 89
all 12670
imp 12671 89
+ 414 321
= 17 12673
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 12672 12678
imp 12679 89
imp 12680 89
imp 731 12681
imp 12682 89
imp 12683 89
imp 422 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 3559
imp 12693 89
imp 12694 89
imp 12668 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12667 12709
imp 12710 89
imp 12663 12711
imp 12712 89
imp 12713 4470
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 3655
imp 12722 89
imp 12723 89
imp 386 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 4589 12732
all 12733
imp 12734 89
imp 4585 12735
imp 12736 89
imp 12737 89
imp 3484 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 712 8605
all 12747
all 12748
imp 12749 1205
imp 12750 89
imp 12751 89
imp 422 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12746 12760
all 12761
ind 5144
imp 712 5128
all 12764
all 12765
imp 12766 1205
imp 12767 89
imp 12768 89
imp 422 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12713 4033
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 3655
imp 12786 89
imp 12787 89
imp 386 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 4589 12796
all 12797
imp 12798 89
imp 4585 12799
imp 12800 89
imp 12801 89
imp 3484 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 578
imp 12746 578
all 12812
spec 4606 0 5506
spec 12813 5 12814
spec 12811 1 12815
mp 12746 12816 5506
subst 586 1 51 12817 6613
spec 2385 6 5506
subst 12777 51 1 12818 12819
intro 12820
gen 12821
mp 12762 12763 12822
imp 4437 3788
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 3655
imp 12832 89
imp 12833 89
imp 386 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 3911 12842
all 12843
imp 12844 89
imp 2549 12845
imp 12846 89
imp 12847 89
imp 3484 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 4000 4196
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 3655
imp 12867 89
imp 12868 89
imp 386 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 2742 12877
all 12878
imp 12879 89
imp 1020 12880
imp 12881 89
imp 12882 89
imp 3484 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 3755 4033
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 3655
imp 12903 89
imp 12904 89
imp 386 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 2742 12913
all 12914
imp 12915 89
imp 1020 12916
imp 12917 89
imp 12918 89
imp 3484 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
all 12930
spec 4071 5 5506
spec 12931 17 12932
spec 12894 6 12933
imp 2531 8845
all 12935
all 12936
= 320 2536
imp 12938 89
all 12939
imp 12940 89
+ 2541 142
= 17 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12941 12947
imp 12948 89
imp 12949 89
imp 12937 12950
imp 12951 89
imp 12952 89
imp 422 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
s 4818
* 12962 5
s 12963
= 453 12964
imp 12965 89
all 12966
imp 12967 89
* 1 12964
+ 12969 127
= 17 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12968 12975
imp 12976 89
= 7 9166
imp 12978 89
all 12979
imp 12980 89
imp 12981 12877
all 12982
imp 12983 89
imp 12977 12984
imp 12985 89
imp 12986 89
imp 3484 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 3755 9363
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 3655
imp 13006 89
imp 13007 89
imp 386 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 2742 13016
all 13017
imp 13018 89
imp 1020 13019
imp 13020 89
imp 13021 89
imp 3484 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 4163 4033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 3655
imp 13042 89
imp 13043 89
imp 386 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 2742 13052
all 13053
imp 13054 89
imp 1020 13055
imp 13056 89
imp 13057 89
imp 3484 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
all 13069
spec 4071 17 5506
spec 13070 127 13071
spec 13033 433 13072
= 184 1351
imp 13074 89
all 13075
imp 13076 89
imp 13077 8886
all 13078
all 13079
imp 4833 89
imp 13080 13081
imp 13082 89
imp 13083 89
imp 422 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
= 320 4724
imp 13093 89
all 13094
imp 13095 89
+ 4729 142
= 17 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13096 13102
imp 13103 89
imp 4163 9626
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 3655
imp 13113 89
imp 13114 89
imp 386 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 9508 13123
all 13124
imp 13125 89
imp 13104 13126
imp 13127 89
imp 13128 89
imp 3484 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
= 4230 1351
imp 13138 89
all 13139
imp 13140 89
imp 13141 1774
= 4230 486
imp 13143 89
all 13144
imp 13145 89
+ 1789 127
= 13147 1473
= 320 4631
imp 13149 89
all 13150
imp 13151 89
+ 4636 142
= 17 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 89
imp 4628 13161
imp 13162 89
imp 13163 89
imp 422 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 1857
imp 13173 89
imp 13174 89
imp 4275 13175
imp 13176 89
imp 13177 89
imp 13148 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13146 13192
imp 13193 89
imp 13142 13194
imp 13195 89
imp 1896 4453
all 13197
all 13198
imp 10463 89
imp 13199 13200
imp 13201 89
imp 13202 89
imp 422 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 3625
imp 13212 89
imp 13213 89
imp 13196 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 4354
imp 13223 89
imp 13224 89
imp 13137 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
s 9166
* 13233 5
s 13234
= 453 13235
imp 13236 89
all 13237
imp 13238 89
* 1 13235
+ 13240 127
= 17 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13239 13246
imp 13247 89
= 7 4608
imp 13249 89
all 13250
imp 13251 89
imp 13252 13016
all 13253
imp 13254 89
imp 13248 13255
imp 13256 89
imp 13257 89
imp 3484 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 9286 9884
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 3655
imp 13275 89
imp 13276 89
imp 386 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 10437 13285
all 13286
imp 13287 89
imp 2249 13288
imp 13289 89
imp 13290 89
imp 3484 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
= 3485 1481
imp 13300 89
all 13301
imp 13302 89
imp 13303 1774
+ 1595 127
= 13305 1594
= 320 12565
imp 13307 89
all 13308
imp 13309 89
+ 12570 142
= 17 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13310 13316
imp 13317 89
imp 13318 89
imp 12562 13319
imp 13320 89
imp 13321 89
imp 422 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 1857
imp 13331 89
imp 13332 89
imp 3532 13333
imp 13334 89
imp 13335 89
imp 13306 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 9400 13350
imp 13351 89
imp 13304 13352
imp 13353 89
imp 1967 4016
all 13355
all 13356
= 453 1973
imp 13358 89
all 13359
imp 13360 89
+ 1978 127
= 17 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13361 13367
imp 13368 89
imp 13369 89
imp 13357 13370
imp 13371 89
imp 13372 89
imp 422 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 3625
imp 13382 89
imp 13383 89
imp 13354 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 4354
imp 13393 89
imp 13394 89
imp 13299 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13266 13403
imp 4076 13123
all 13405
imp 13406 89
imp 469 13407
imp 13408 89
imp 13409 89
imp 3484 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 9593 10791
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 3655
imp 13427 89
imp 13428 89
imp 386 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 4094 13437
all 13438
imp 13439 89
imp 1312 13440
imp 13441 89
imp 13442 89
imp 3484 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 1346 3771
all 13452
all 13453
imp 13454 4331
imp 13455 89
imp 13456 89
imp 422 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 3625
imp 13466 89
imp 13467 89
imp 11915 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 4354
imp 13477 89
imp 13478 89
imp 13451 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13418 13487
all 13488
spec 12022 142 12023
spec 13489 258 13490
spec 13404 1 13491
mp 12995 13492 5506
= 184 1481
imp 13494 89
all 13495
imp 13496 89
imp 13497 10219
all 13498
all 13499
= 4615 9168
imp 13501 89
all 13502
imp 13503 89
+ 9173 423
= 17 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13504 13510
imp 13511 89
imp 13512 89
imp 13500 13513
imp 13514 89
imp 13515 89
imp 422 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 4719 10273
all 13525
all 13526
= 1535 4724
imp 13528 89
all 13529
imp 13530 89
+ 4729 429
= 17 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13531 13537
imp 13538 89
imp 13539 89
imp 13527 13540
imp 13541 89
imp 13542 89
imp 422 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 2230 10343
all 13552
all 13553
imp 13554 11822
imp 13555 89
imp 13556 89
imp 422 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
* 127 424
+ 17 7243
* 429 142
+ 127 13568
= 13569 1
+ 127 7243
+ 142 13568
= 13572 1
+ 127 8511
* 142 1386
= 1 13575
= 13575 1
+ 51 423
* 127 13578
+ 51 429
* 142 13580
= 13581 1
+ 8364 8511
* 142 429
+ 8261 13584
+ 1 13584
= 13585 13586
spec 53 127 5506
refl 13583
law 13589
subst 13587 8364 127 13588 13590
* 142 246
+ 8261 671
= 13592 13593
* 321 8
+ 636 638
= 13595 13596
all 13597
spec 74 127 5506
spec 13598 51 13599
spec 13594 423 13600
subst 13582 13583 13574 13591 13601
= 13575 671
= 1386 1
+ 423 51
+ 1 429
= 6125 13606
spec 15 423 5506
spec 13607 51 13608
+ 429 51
= 1 13610
= 13610 1
+ 423 0
s 13613
+ 429 0
s 13615
= 13616 208
add0 423
law 13618
refl 13614
law 13620
subst 13617 13613 423 13619 13621
addS 423 0
law 13623
subst 13612 13614 424 13622 13624
refl 13605
law 13626
subst 13611 13605 424 13625 13627
subst 13604 13605 13578 13609 13628
refl 13566
law 13630
subst 13603 424 13578 13629 13631
subst 13577 13579 13574 13602 13632
subst 13576 13566 13574 13633 13631
= 13572 143
* 1 429
= 3448 13636
spec 66 423 5506
spec 13637 127 13638
refl 13571
law 13640
subst 13635 7243 8511 13639 13641
subst 13573 13574 13566 13634 13642
+ 1 13568
= 13569 13644
= 127 1
= 18 1
+ 142 5
= 13648 1
= 13648 143
= 4615 424
imp 13651 89
all 13652
imp 13653 89
= 1535 1386
imp 13655 89
all 13656
imp 13657 89
imp 13392 206
imp 13658 13659
imp 1294 3771
all 13661
all 13662
imp 13663 1426
imp 13664 89
imp 13665 89
imp 422 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 3625
imp 13675 89
imp 13676 89
imp 12229 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 206
imp 12437 13686
all 13687
= 3485 17
imp 13689 89
all 13690
imp 13691 89
imp 12302 206
imp 13692 13693
all 13694
all 13695
spec 5078 321 5506
spec 13696 423 13697
spec 13688 322 13698
spec 13660 1 13699
spec 107 322 5506
mp 13654 13700 13701
mp 13222 13702 5506
refl 128
law 13704
subst 13650 1 0 13703 13705
subst 13649 9005 127 10565 13706
= 18 13
= 4615 4724
imp 13709 89
all 13710
imp 13711 89
+ 4729 423
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 13126
imp 13721 89
imp 13722 89
imp 3484 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 10433 13288
imp 13732 89
imp 13733 89
imp 3484 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 11821 13288
imp 13743 89
imp 13744 89
imp 3484 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 2749
imp 13742 13754
imp 10467 13437
all 13756
imp 13757 89
imp 1915 13758
imp 13759 89
imp 13760 89
imp 3484 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 10463 13758
imp 13770 89
imp 13771 89
imp 3484 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 119
imp 13769 13781
all 13782
* 5 4107
s 13784
+ 13785 1
= 13786 435
imp 13787 89
all 13788
imp 13789 89
+ 440 13784
= 142 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13790 13796
imp 13797 89
imp 300 13798
imp 1382 13799
all 13800
all 13801
imp 13802 3612
imp 13803 89
imp 13804 89
imp 422 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 3625
imp 13814 89
imp 13815 89
imp 9851 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13824 3655
imp 13825 89
imp 13826 89
imp 386 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 3686 13835
all 13836
imp 13837 89
imp 1230 13838
imp 13839 89
imp 13840 89
imp 3484 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 520 13838
imp 13850 89
imp 13851 89
imp 3484 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13860 119
imp 13849 13861
all 13862
all 13863
imp 10087 3788
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 3655
imp 13873 89
imp 13874 89
imp 386 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 3686 13883
all 13884
imp 13885 89
imp 1230 13886
imp 13887 89
imp 13888 89
imp 3484 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 520 13886
imp 13898 89
imp 13899 89
imp 3484 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 119
imp 13897 13909
all 13910
all 13911
all 13912
spec 5002 321 5506
spec 13913 423 13914
spec 13864 322 13915
spec 13783 5 13916
spec 13755 127 13917
mp 13137 13918 5506
mp 13731 13919 5506
refl 8
law 13921
subst 13708 5 127 13920 13922
subst 13647 128 127 13707 13923
subst 13646 8 127 13924 5506
refl 13567
law 13926
subst 13645 17 127 13925 13927
subst 13570 13571 13566 13643 13928
s 4608
* 13930 5
s 13931
= 1350 13932
imp 13933 89
all 13934
imp 13935 89
* 1 13932
+ 13937 321
= 17 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13936 13943
imp 13944 89
= 7 2234
imp 13946 89
all 13947
imp 13948 89
imp 13949 13123
all 13950
imp 13951 89
imp 13945 13952
imp 13953 89
imp 13954 89
imp 3484 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
= 1535 13932
imp 13964 89
all 13965
imp 13966 89
+ 13937 429
= 17 13968
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 13967 13973
imp 13974 89
imp 4906 9626
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 3655
imp 13984 89
imp 13985 89
imp 386 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13949 13994
all 13995
imp 13996 89
imp 13975 13997
imp 13998 89
imp 13999 89
imp 3484 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
s 2234
* 14009 5
s 14010
= 4230 14011
imp 14012 89
all 14013
imp 14014 89
* 1 14011
+ 14016 486
= 17 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14015 14022
imp 14023 89
= 7 1900
imp 14025 89
all 14026
imp 14027 89
+ 4629 1
= 14029 321
imp 14030 89
all 14031
imp 14032 89
imp 14033 1774
= 2951 4248
imp 14035 89
all 14036
imp 14037 89
= 3495 3952
= 184 9803
imp 14040 89
all 14041
imp 14042 89
imp 14043 728
all 14044
all 14045
s 9238
* 14047 5
s 14048
= 1350 14049
imp 14050 89
all 14051
imp 14052 89
* 1 14049
+ 14054 321
= 17 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 14053 14060
imp 14061 89
imp 14062 89
imp 14046 14063
imp 14064 89
imp 14065 89
imp 422 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 3559
imp 14075 89
imp 14076 89
imp 14039 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14038 14091
imp 14092 89
imp 14034 14093
imp 14094 89
imp 14095 9884
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 3655
imp 14104 89
imp 14105 89
imp 386 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14028 14114
all 14115
imp 14116 89
imp 14024 14117
imp 14118 89
imp 14119 89
imp 3484 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
= 4615 14011
imp 14129 89
all 14130
imp 14131 89
+ 14016 423
= 17 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14028 13285
all 14141
imp 14142 89
imp 14140 14143
imp 14144 89
imp 14145 89
imp 3484 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
= 321 5965
imp 13753 14155
imp 14154 14156
imp 14128 14157
s 1900
* 14159 5
s 14160
= 3485 14161
imp 14162 89
all 14163
imp 14164 89
* 1 14161
+ 14166 1063
= 17 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 14165 14172
imp 14173 89
= 7 1971
imp 14175 89
all 14176
imp 14177 89
+ 12563 1
= 14179 321
imp 14180 89
all 14181
imp 14182 89
imp 14183 1774
= 2951 3505
imp 14185 89
all 14186
imp 14187 89
= 3495 3707
= 184 10039
imp 14190 89
all 14191
imp 14192 89
imp 14193 728
all 14194
all 14195
s 4850
* 14197 5
s 14198
= 1350 14199
imp 14200 89
all 14201
imp 14202 89
* 1 14199
+ 14204 321
= 17 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14203 14210
imp 14211 89
imp 14212 89
imp 14196 14213
imp 14214 89
imp 14215 89
imp 422 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 3559
imp 14225 89
imp 14226 89
imp 14189 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14188 14241
imp 14242 89
imp 14184 14243
imp 14244 89
imp 14245 10791
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 3655
imp 14254 89
imp 14255 89
imp 386 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14178 14264
all 14265
imp 14266 89
imp 14174 14267
imp 14268 89
imp 14269 89
imp 3484 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
= 320 14161
imp 14279 89
all 14280
imp 14281 89
+ 14166 142
= 17 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 14282 14288
imp 14289 89
imp 14178 13437
all 14291
imp 14292 89
imp 14290 14293
imp 14294 89
imp 14295 89
imp 3484 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
+ 5 5524
= 423 14305
imp 13780 14306
imp 14304 14307
imp 14278 14308
all 14309
s 1971
* 14311 5
s 14312
= 1350 14313
imp 14314 89
all 14315
imp 14316 89
* 1 14313
+ 14318 321
= 17 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14317 14324
imp 14325 89
= 7 4664
imp 14327 89
all 14328
imp 14329 89
s 4389
+ 14331 1
= 14332 321
imp 14333 89
all 14334
imp 14335 89
imp 14336 1774
= 2951 4389
imp 14338 89
all 14339
imp 14340 89
= 3495 4115
= 184 10847
imp 14343 89
all 14344
imp 14345 89
imp 14346 728
all 14347
all 14348
s 9803
* 14350 5
s 14351
= 1350 14352
imp 14353 89
all 14354
imp 14355 89
* 1 14352
+ 14357 321
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14356 14363
imp 14364 89
imp 14365 89
imp 14349 14366
imp 14367 89
imp 14368 89
imp 422 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14377 3559
imp 14378 89
imp 14379 89
imp 14342 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14341 14394
imp 14395 89
imp 14337 14396
imp 14397 89
imp 14398 13816
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 3655
imp 14407 89
imp 14408 89
imp 386 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14330 14417
all 14418
imp 14419 89
imp 14326 14420
imp 14421 89
imp 14422 89
imp 3484 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
= 320 14313
imp 14432 89
all 14433
imp 14434 89
+ 14318 142
= 17 14436
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 14435 14441
imp 14442 89
imp 14330 13835
all 14444
imp 14445 89
imp 14443 14446
imp 14447 89
imp 14448 89
imp 3484 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
= 7 1595
imp 14458 89
all 14459
imp 14460 89
imp 14461 13835
all 14462
imp 14463 89
imp 13369 14464
imp 14465 89
imp 14466 89
imp 3484 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
+ 5 5569
= 17 14476
imp 14475 14477
imp 14457 14478
imp 14431 14479
all 14480
all 14481
s 3952
+ 14483 1
= 14484 321
imp 14485 89
all 14486
imp 14487 89
imp 14488 1774
= 2951 3952
imp 14490 89
all 14491
imp 14492 89
= 3495 9238
s 10031
= 184 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 728
all 14500
all 14501
s 10039
* 14503 5
s 14504
= 1350 14505
imp 14506 89
all 14507
imp 14508 89
* 1 14505
+ 14510 321
= 17 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
imp 14518 89
imp 14502 14519
imp 14520 89
imp 14521 89
imp 422 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 14530 3559
imp 14531 89
imp 14532 89
imp 14494 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14493 14547
imp 14548 89
imp 14489 14549
imp 14550 89
* 5 9230
s 14552
+ 14553 1
= 14554 435
imp 14555 89
all 14556
imp 14557 89
+ 440 14552
= 142 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14558 14564
imp 14565 89
imp 300 14566
imp 1382 14567
all 14568
all 14569
imp 14570 3612
imp 14571 89
imp 14572 89
imp 422 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 3625
imp 14582 89
imp 14583 89
imp 14551 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 3655
imp 14593 89
imp 14594 89
imp 386 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 4837 14603
all 14604
imp 14605 89
imp 4833 14606
imp 14607 89
imp 14608 89
imp 3484 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 10087 14584
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 3655
imp 14626 89
imp 14627 89
imp 386 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 4837 14636
all 14637
imp 14638 89
imp 4951 14639
imp 14640 89
imp 14641 89
imp 3484 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 4094 14636
all 14651
imp 14652 89
imp 1425 14653
imp 14654 89
imp 14655 89
imp 3484 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
+ 5 5621
= 17 14665
imp 14664 14666
imp 14650 14667
imp 14617 14668
all 14669
all 14670
all 14671
s 3707
+ 14673 1
= 14674 321
imp 14675 89
all 14676
imp 14677 89
imp 14678 1774
= 2951 3707
imp 14680 89
all 14681
imp 14682 89
= 3495 4850
s 10839
= 184 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 728
all 14690
all 14691
s 10847
* 14693 5
s 14694
= 1350 14695
imp 14696 89
all 14697
imp 14698 89
* 1 14695
+ 14700 321
= 17 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 14699 14706
imp 14707 89
imp 14708 89
imp 14692 14709
imp 14710 89
imp 14711 89
imp 422 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 3559
imp 14721 89
imp 14722 89
imp 14684 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14683 14737
imp 14738 89
imp 14679 14739
imp 14740 89
imp 14741 4196
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 3655
imp 14750 89
imp 14751 89
imp 386 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 4837 14760
all 14761
imp 14762 89
imp 4833 14763
imp 14764 89
imp 14765 89
imp 3484 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 10895 4196
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 3655
imp 14783 89
imp 14784 89
imp 386 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 4837 14793
all 14794
imp 14795 89
imp 4951 14796
imp 14797 89
imp 14798 89
imp 3484 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 4094 14793
all 14808
imp 14809 89
imp 1425 14810
imp 14811 89
imp 14812 89
imp 3484 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14821 4808
imp 14807 14822
imp 14774 14823
all 14824
all 14825
all 14826
all 14827
spec 4984 321 5506
spec 14828 423 14829
spec 14672 322 14830
spec 14482 142 14831
spec 14310 17 14832
spec 14158 127 14833
mp 14008 14834 5506
mp 13963 14835 5506
mp 13731 14836 5506
subst 10325 13567 13566 13929 14837
subst 2944 142 13566 14838 10538
imp 1346 10273
all 14840
all 14841
= 4615 1353
imp 14843 89
all 14844
imp 14845 89
+ 1358 423
= 17 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14846 14852
imp 14853 89
imp 14854 89
imp 14842 14855
imp 14856 89
imp 14857 89
imp 422 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 1477 10343
all 14867
all 14868
imp 14869 8942
imp 14870 89
imp 14871 89
imp 422 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
* 127 1824
s 14881
+ 14882 1
= 14883 2236
imp 14884 89
all 14885
imp 14886 89
+ 2241 14881
= 17 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14887 14893
imp 14894 89
imp 14895 89
imp 13554 14896
imp 14897 89
imp 14898 89
imp 422 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14880 14907
imp 1024 10387
all 14909
all 14910
imp 14911 1101
imp 14912 89
imp 14913 89
imp 422 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 428 10387
all 14923
all 14924
* 127 1789
s 14926
+ 14927 1
= 14928 456
imp 14929 89
all 14930
imp 14931 89
+ 461 14926
= 17 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14932 14938
imp 14939 89
imp 14940 89
imp 14925 14941
imp 14942 89
imp 14943 89
imp 422 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14922 14952
all 14953
spec 2430 424 5506
spec 14954 321 14955
spec 14908 127 14956
imp 13753 14880
spec 14958 127 5506
mp 13731 14959 5506
mp 14866 14957 14960
subst 13565 13566 142 14839 14961
intro 14962
mp 13223 5506 11283
intro 14964
dne 14965
mp 2502 14963 14966
intro 14967
mp 13222 5506 5506
intro 14969
intro 14970
mp 13223 5506 14971
intro 14972
dne 14973
mp 13222 14968 14974
intro 14975
mp 13224 5506 5506
intro 14977
intro 14978
mp 13226 5506 14979
intro 14980
dne 14981
mp 13224 14976 14982
intro 14983
mp 13137 5506 5506
intro 14985
intro 14986
mp 13226 5506 14987
intro 14988
dne 14989
mp 13137 14984 14990
intro 14991
mp 13227 14992 5506
mp 13551 5506 14993
intro 14994
gen 14995
mp 13229 5506 14996
intro 14997
dne 14998
mp 13524 5506 14999
intro 15000
gen 15001
mp 13232 13493 15002
intro 15003
dne 15004
mp 13092 5506 15005
intro 15006
gen 15007
mp 12997 13073 15008
intro 15009
dne 15010
mp 12961 5506 15011
intro 15012
gen 15013
mp 12858 12934 15014
intro 15015
dne 15016
intro 15017
gen 15018
intro 15019
gen 15020
mp 12662 12823 15021
gen 15022
mp 5146 12544 15023
intro 15024
spec 49 1 5506
imp 12431 206
imp 3825 15027
imp 12464 206
imp 12437 15029
all 15030
spec 2073 321 5506
spec 15031 127 15032
spec 15028 5 15033
mp 5011 15034 5506
mp 5062 15035 5506
subst 11420 5 0 15036 7390
subst 11343 48 0 15026 15037
subst 13646 59 0 15038 5506
intro 15039
mp 3624 15040 12495
intro 15041
mp 3445 15042 12503
intro 15043
mp 5064 15044 12511
intro 15045
mp 5062 15046 12519
intro 15047
mp 5067 15048 5506
mp 2470 5506 15049
intro 15050
gen 15051
mp 5069 5506 15052
intro 15053
dne 15054
mp 1774 5506 15055
intro 15056
gen 15057
mp 5072 5506 15058
intro 15059
dne 15060
intro 15061
intro 15062
gen 15063
gen 15064
gen 15065
gen 15066
mp 5079 15025 15067
intro 15068
imp 12949 3914
imp 15070 89
imp 15071 89
imp 3484 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 2549 3914
imp 15081 89
imp 15082 89
imp 3484 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 119
imp 15080 15092
all 15093
all 15094
imp 5000 15095
all 15096
imp 1668 4052
all 15098
imp 15099 89
imp 1708 15100
imp 15101 89
imp 15102 89
imp 3484 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 1204 15100
imp 15112 89
imp 15113 89
imp 3484 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 119
imp 15111 15123
all 15124
all 15125
ind 5000
imp 1668 3807
all 15128
imp 15129 89
imp 1204 15130
imp 15131 89
imp 15132 89
imp 3484 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 206
imp 4163 4470
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 3655
imp 15151 89
imp 15152 89
imp 386 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 1668 15161
all 15162
imp 15163 89
imp 1204 15164
imp 15165 89
imp 15166 89
imp 3484 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 206
all 15176
spec 4506 127 5506
spec 15177 17 15178
spec 15142 1 15179
mp 15122 15180 5506
subst 586 1 0 15181 6613
spec 15142 5 15179
mp 15111 15183 5506
subst 2749 0 1 15182 15184
intro 15185
intro 15186
gen 15187
gen 15188
mp 15126 15127 15189
imp 10754 9382
all 15191
imp 15192 89
imp 1401 15193
imp 15194 89
imp 15195 89
imp 3484 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
= 3485 429
imp 15205 89
all 15206
imp 15207 89
imp 15208 1774
= 6125 1063
imp 15210 89
all 15211
imp 15212 89
= 11430 1594
imp 11455 1857
imp 15215 89
imp 15216 89
imp 3532 15217
imp 15218 89
imp 15219 89
imp 15214 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 15213 15234
imp 15235 89
imp 15209 15236
imp 15237 89
imp 1477 3596
all 15239
all 15240
imp 15241 8942
imp 15242 89
imp 15243 89
imp 422 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 3625
imp 15253 89
imp 15254 89
imp 15238 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
= 127 8
imp 15264 89
imp 15263 15265
imp 15266 89
imp 15267 89
imp 15204 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
= 453 4820
imp 15276 89
all 15277
imp 15278 89
+ 4825 127
= 17 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15279 15285
imp 15286 89
imp 15287 4954
imp 15288 89
imp 15289 89
imp 3484 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 10758 9645
all 15299
imp 15300 89
imp 1520 15301
imp 15302 89
imp 15303 89
imp 3484 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
= 4371 486
imp 15313 89
all 15314
imp 15315 89
imp 15316 1774
= 6148 1342
imp 15318 89
all 15319
imp 15320 89
+ 1473 127
= 15322 1557
= 320 4250
imp 15324 89
all 15325
imp 15326 89
+ 4255 142
= 17 15328
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15327 15333
imp 15334 89
imp 15335 89
imp 4247 15336
imp 15337 89
imp 15338 89
imp 422 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 15347 1857
imp 15348 89
imp 15349 89
imp 4416 15350
imp 15351 89
imp 15352 89
imp 15323 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
imp 15321 15367
imp 15368 89
imp 15317 15369
imp 15370 89
imp 1820 4453
all 15372
all 15373
imp 15374 10313
imp 15375 89
imp 15376 89
imp 422 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 3625
imp 15386 89
imp 15387 89
imp 15371 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 4354
imp 15397 89
imp 15398 89
imp 15312 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15298 15407
spec 9986 17 10175
spec 15408 5 15409
mp 15080 15410 5506
imp 9330 9903
all 15412
imp 15413 89
imp 2121 15414
imp 15415 89
imp 15416 89
imp 3484 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
= 3933 1063
imp 15426 89
all 15427
imp 15428 89
imp 15429 1774
= 9402 1473
imp 15431 89
all 15432
imp 15433 89
= 9407 1586
imp 3979 9435
imp 15436 89
imp 15437 89
imp 15435 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15434 15452
imp 15453 89
imp 15430 15454
imp 15455 89
imp 1785 4016
all 15457
all 15458
imp 15459 9472
imp 15460 89
imp 15461 89
imp 422 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 3625
imp 15471 89
imp 15472 89
imp 15456 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
= 142 8
imp 15482 89
imp 15481 15483
imp 15484 89
imp 15485 89
imp 15425 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
= 1350 9168
imp 15494 89
all 15495
imp 15496 89
+ 9173 321
= 17 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
imp 15505 11726
imp 15506 89
imp 15507 89
imp 3484 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 9508 9645
all 15517
imp 15518 89
imp 4737 15519
imp 15520 89
imp 15521 89
imp 3484 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 9526 10810
all 15531
imp 15532 89
imp 1839 15533
imp 15534 89
imp 15535 89
imp 3484 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
= 3687 1342
imp 15545 89
all 15546
imp 15547 89
imp 15548 1774
= 9665 1594
imp 15550 89
all 15551
imp 15552 89
= 9670 1549
imp 3734 9698
imp 15555 89
imp 15556 89
imp 15554 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15553 15571
imp 15572 89
imp 15549 15573
imp 15574 89
imp 1590 3771
all 15576
all 15577
imp 15578 9735
imp 15579 89
imp 15580 89
imp 422 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 3625
imp 15590 89
imp 15591 89
imp 15575 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 4354
imp 15601 89
imp 15602 89
imp 15544 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15530 15611
imp 10895 13816
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 3655
imp 15621 89
imp 15622 89
imp 386 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 4094 15631
all 15632
imp 15633 89
imp 1312 15634
imp 15635 89
imp 15636 89
imp 3484 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
= 4095 423
imp 15646 89
all 15647
imp 15648 89
imp 15649 1774
= 1542 1557
imp 15651 89
all 15652
imp 15653 89
= 1547 4105
imp 4142 4278
imp 15656 89
imp 15657 89
imp 15655 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15654 15672
imp 15673 89
imp 15650 15674
imp 15675 89
imp 1346 4179
all 15677
all 15678
imp 15679 4331
imp 15680 89
imp 15681 89
imp 422 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15690 3625
imp 15691 89
imp 15692 89
imp 15676 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15701 4354
imp 15702 89
imp 15703 89
imp 15645 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 10749 15712
all 15713
imp 10087 4033
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 3655
imp 15723 89
imp 15724 89
imp 386 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 4076 15733
all 15734
imp 15735 89
imp 469 15736
imp 15737 89
imp 15738 89
imp 3484 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
+ 4115 1
= 15748 321
imp 15749 89
all 15750
imp 15751 89
imp 15752 1774
= 2951 3944
imp 15754 89
all 15755
imp 15756 89
= 3495 9230
v n27
= 184 15759
imp 15760 89
all 15761
imp 15762 89
imp 15763 728
all 15764
all 15765
* 14495 5
s 15767
= 1350 15768
imp 15769 89
all 15770
imp 15771 89
* 1 15768
+ 15773 321
= 17 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15772 15779
imp 15780 89
imp 15781 89
imp 15766 15782
imp 15783 89
imp 15784 89
imp 422 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15793 3559
imp 15794 89
imp 15795 89
imp 15758 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15757 15810
imp 15811 89
imp 15753 15812
imp 15813 89
imp 15814 4196
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 3655
imp 15823 89
imp 15824 89
imp 386 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 4094 15833
all 15834
imp 15835 89
imp 1312 15836
imp 15837 89
imp 15838 89
imp 3484 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
= 9219 423
imp 15848 89
all 15849
imp 15850 89
imp 15851 1774
= 1542 1586
imp 15853 89
all 15854
imp 15855 89
= 1547 3497
imp 9265 4278
imp 15858 89
imp 15859 89
imp 15857 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15856 15874
imp 15875 89
imp 15852 15876
imp 15877 89
imp 15878 4345
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 4354
imp 15887 89
imp 15888 89
imp 15847 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15747 15897
all 15898
all 15899
spec 4369 423 5506
spec 15900 321 15901
spec 15714 142 15902
spec 15612 17 15903
mp 15516 15904 5506
= 142 127
= 321 142
= 423 1
= 1340 1
subst 2944 142 8 5506 10538
= 9000 18
imp 11003 15414
imp 15912 89
imp 15913 89
imp 3484 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
= 1535 1826
imp 15923 89
all 15924
imp 15925 89
+ 1831 429
= 17 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15926 15932
imp 15933 89
imp 15934 15533
imp 15935 89
imp 15936 89
imp 3484 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 10312 15533
imp 15946 89
imp 15947 89
imp 3484 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 11342
imp 15945 15957
= 7 1594
imp 15959 89
all 15960
imp 15961 89
imp 15962 15631
all 15963
imp 15964 89
imp 3544 15965
imp 15966 89
imp 15967 89
imp 3484 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 9471 15965
imp 15977 89
imp 15978 89
imp 3484 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 119
imp 15976 15988
all 15989
spec 15990 127 5506
spec 15958 5 15991
mp 15922 15992 5506
mp 15425 15993 5506
subst 5151 127 5 15994 12479
= 25 18
imp 15470 4751
imp 15997 89
imp 15998 89
imp 15456 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
= 142 17
= 4095 1473
imp 16008 89
all 16009
imp 16010 89
imp 16011 1774
= 11048 1557
imp 16013 89
all 16014
imp 16015 89
= 11053 4105
imp 4142 11081
imp 16018 89
imp 16019 89
imp 16017 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16016 16034
imp 16035 89
imp 16012 16036
imp 16037 89
imp 1553 4179
all 16039
all 16040
imp 16041 11118
imp 16042 89
imp 16043 89
imp 422 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 4751
imp 16053 89
imp 16054 89
imp 16038 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
= 321 127
= 423 142
= 429 1
= 2733 1
* 5 17
= 2874 1
subst 2944 142 59 5506 10538
= 2874 70
imp 16041 1574
imp 16071 89
imp 16072 89
imp 422 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 4244 9346
all 16082
all 16083
= 4615 4250
imp 16085 89
all 16086
imp 16087 89
+ 4255 423
= 17 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16088 16094
imp 16095 89
imp 16096 89
imp 16084 16097
imp 16098 89
imp 16099 89
imp 422 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16084 11219
imp 16109 89
imp 16110 89
imp 422 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 13646
imp 16108 16120
imp 3501 9609
all 16122
all 16123
imp 16124 9421
imp 16125 89
imp 16126 89
imp 422 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
= 453 3507
imp 16136 89
all 16137
imp 16138 89
+ 3512 127
= 17 16140
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 16139 16145
imp 16146 89
imp 16147 89
imp 16124 16148
imp 16149 89
imp 16150 89
imp 422 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 16159 119
imp 16135 16160
all 16161
imp 485 9867
all 16163
all 16164
imp 16165 1231
imp 16166 89
imp 16167 89
imp 422 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16165 521
imp 16177 89
imp 16178 89
imp 422 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 119
imp 16176 16188
all 16189
all 16190
spec 2526 1473 5506
spec 16191 1342 16192
spec 16162 17 16193
spec 16121 1 16194
mp 16081 16195 5506
mp 16052 16196 5506
refl 16067
law 16198
subst 16070 17 1 16197 16199
subst 16068 59 142 16069 16200
= 2733 533
imp 16011 2786
* 59 429
= 16204 17
imp 16205 89
imp 1437 16206
imp 16207 89
imp 16208 89
imp 11078 16209
imp 16210 89
imp 16211 89
imp 4142 16212
imp 16213 89
imp 16214 89
imp 16017 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16016 16229
imp 16230 89
imp 16203 16231
imp 16232 89
= 9219 1594
imp 16234 89
all 16235
imp 16236 89
imp 16237 1540
= 11149 1586
imp 16239 89
all 16240
imp 16241 89
= 11154 3497
imp 11179 1628
imp 16244 89
imp 16245 89
imp 9265 16246
imp 16247 89
imp 16248 89
imp 16243 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16242 16263
imp 16264 89
imp 16238 16265
imp 16266 89
imp 16237 206
imp 11179 1931
imp 16269 89
imp 16270 89
imp 9265 16271
imp 16272 89
imp 16273 89
imp 16243 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16242 16288
imp 16289 89
imp 16268 16290
imp 16291 89
imp 16292 11342
imp 16267 16293
= 9527 1557
imp 16295 89
all 16296
imp 16297 89
imp 16298 1774
+ 1557 1
= 16300 1549
imp 16301 89
all 16302
imp 16303 89
+ 4105 127
= 16305 3706
= 320 4117
imp 16307 89
all 16308
imp 16309 89
+ 4122 142
= 17 16311
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 16310 16316
imp 16317 89
imp 16318 89
imp 4114 16319
imp 16320 89
imp 16321 89
imp 422 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16330 1857
imp 16331 89
imp 16332 89
imp 9572 16333
imp 16334 89
imp 16335 89
imp 16306 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16304 16350
imp 16351 89
imp 16299 16352
imp 16353 89
imp 16298 206
imp 16330 1931
imp 16356 89
imp 16357 89
imp 9572 16358
imp 16359 89
imp 16360 89
imp 16306 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16304 16375
imp 16376 89
imp 16355 16377
imp 16378 89
imp 16379 119
imp 16354 16380
all 16381
= 9784 127
imp 16383 89
all 16384
imp 16385 89
imp 16386 1774
= 128 4105
imp 16388 89
all 16389
imp 16390 89
= 2084 3944
imp 9830 2136
imp 16393 89
imp 16394 89
imp 16392 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16391 16409
imp 16410 89
imp 16387 16411
imp 16412 89
imp 16386 206
imp 9830 2161
imp 16415 89
imp 16416 89
imp 16392 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16391 16431
imp 16432 89
imp 16414 16433
imp 16434 89
imp 16435 119
imp 16413 16436
all 16437
all 16438
spec 2187 1594 5506
spec 16439 1342 16440
spec 16382 127 16441
spec 16294 5 16442
mp 16233 16443 5506
mp 16038 16444 5506
refl 786
law 16446
subst 16202 127 5 16445 16447
subst 16066 16067 142 16201 16448
subst 16065 786 142 16449 5506
intro 16450
mp 4750 5506 5506
intro 16452
intro 16453
mp 16053 5506 16454
intro 16455
dne 16456
mp 4750 16451 16457
intro 16458
mp 16052 5506 5506
intro 16460
intro 16461
mp 16053 5506 16462
intro 16463
dne 16464
mp 16052 16459 16465
intro 16466
mp 16054 5506 5506
intro 16468
intro 16469
mp 16056 5506 16470
intro 16471
dne 16472
mp 16054 16467 16473
intro 16474
mp 16038 5506 5506
intro 16476
intro 16477
mp 16056 5506 16478
intro 16479
dne 16480
mp 16038 16475 16481
intro 16482
mp 16057 16483 5506
mp 16064 5506 16484
intro 16485
gen 16486
mp 16059 5506 16487
intro 16488
dne 16489
mp 16063 5506 16490
intro 16491
gen 16492
mp 16062 5506 16493
intro 16494
dne 16495
intro 16496
mp 15997 5506 16454
intro 16498
dne 16499
mp 4750 16497 16500
intro 16501
mp 15470 5506 5506
intro 16503
intro 16504
mp 15997 5506 16505
intro 16506
dne 16507
mp 15470 16502 16508
intro 16509
mp 15998 5506 5506
intro 16511
intro 16512
mp 16000 5506 16513
intro 16514
dne 16515
mp 15998 16510 16516
intro 16517
mp 15456 5506 5506
intro 16519
intro 16520
mp 16000 5506 16521
intro 16522
dne 16523
mp 15456 16518 16524
intro 16525
mp 16001 16526 5506
mp 16007 5506 16527
intro 16528
gen 16529
mp 16003 5506 16530
intro 16531
dne 16532
mp 2748 5506 16533
intro 16534
gen 16535
mp 16006 5506 16536
intro 16537
dne 16538
subst 2604 17 1 16539 10541
subst 15996 1 17 16540 13922
subst 15911 5 127 15995 16541
subst 15909 8 142 15910 16542
subst 15908 2956 142 16543 5506
intro 16544
mp 15482 5506 5506
intro 16546
intro 16547
mp 15484 5506 16548
intro 16549
dne 16550
mp 15482 16545 16551
intro 16552
mp 15481 5506 5506
intro 16554
intro 16555
mp 15484 5506 16556
intro 16557
dne 16558
mp 15481 16553 16559
intro 16560
mp 15485 5506 5506
intro 16562
intro 16563
mp 15487 5506 16564
intro 16565
dne 16566
mp 15485 16561 16567
intro 16568
mp 15425 5506 5506
intro 16570
intro 16571
mp 15487 5506 16572
intro 16573
dne 16574
mp 15425 16569 16575
intro 16576
mp 15488 16577 5506
mp 15907 5506 16578
intro 16579
gen 16580
mp 15490 5506 16581
intro 16582
dne 16583
mp 15906 5506 16584
intro 16585
gen 16586
mp 15493 15905 16587
intro 16588
dne 16589
intro 16590
mp 15264 5506 5506
intro 16592
intro 16593
mp 15266 5506 16594
intro 16595
dne 16596
mp 15264 16591 16597
intro 16598
mp 15263 5506 5506
intro 16600
intro 16601
mp 15266 5506 16602
intro 16603
dne 16604
mp 15263 16599 16605
intro 16606
mp 15267 5506 5506
intro 16608
intro 16609
mp 15269 5506 16610
intro 16611
dne 16612
mp 15267 16607 16613
intro 16614
mp 15204 5506 5506
intro 16616
intro 16617
mp 15269 5506 16618
intro 16619
dne 16620
mp 15204 16615 16621
intro 16622
mp 15270 16623 5506
mp 11341 5506 16624
intro 16625
gen 16626
mp 15272 5506 16627
intro 16628
dne 16629
mp 37 5506 16630
intro 16631
gen 16632
mp 15275 15411 16633
intro 16634
dne 16635
intro 16636
intro 16637
gen 16638
gen 16639
intro 16640
gen 16641
mp 15097 15190 16642
gen 16643
gen 16644
mp 5003 15069 16645
intro 16646
= 1350 12964
imp 16648 89
all 16649
imp 16650 89
+ 12969 321
= 17 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 16651 16657
imp 16658 89
imp 12981 4925
all 16660
imp 16661 89
imp 16659 16662
imp 16663 89
imp 16664 89
imp 3484 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
= 320 12964
imp 16674 89
all 16675
imp 16676 89
+ 12969 142
= 17 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 16677 16683
imp 16684 89
imp 12981 4215
all 16686
imp 16687 89
imp 16685 16688
imp 16689 89
imp 16690 89
imp 3484 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 15298 4808
imp 16699 16700
imp 16673 16701
all 16702
all 16703
all 16704
imp 4982 16705
all 16706
= 1350 4572
imp 16708 89
all 16709
imp 16710 89
+ 4577 321
= 17 16712
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16711 16717
imp 16718 89
+ 4664 1
= 16720 321
imp 16721 89
all 16722
imp 16723 89
imp 16724 1774
= 2951 1595
imp 16726 89
all 16727
imp 16728 89
= 3495 3505
= 184 9238
imp 16731 89
all 16732
imp 16733 89
imp 16734 728
all 16735
all 16736
* 14673 5
s 16738
= 1350 16739
imp 16740 89
all 16741
imp 16742 89
* 1 16739
+ 16744 321
= 17 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 16743 16750
imp 16751 89
imp 16752 89
imp 16737 16753
imp 16754 89
imp 16755 89
imp 422 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 3559
imp 16765 89
imp 16766 89
imp 16730 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16729 16781
imp 16782 89
imp 16725 16783
imp 16784 89
imp 16785 3788
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 3655
imp 16794 89
imp 16795 89
imp 386 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 4589 16804
all 16805
imp 16806 89
imp 16719 16807
imp 16808 89
imp 16809 89
imp 3484 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
= 320 4572
imp 16819 89
all 16820
imp 16821 89
+ 4577 142
= 17 16823
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 16822 16828
imp 16829 89
imp 4589 3807
all 16831
imp 16832 89
imp 16830 16833
imp 16834 89
imp 16835 89
imp 3484 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
+ 5 601
= 17 16845
imp 15141 16846
imp 16844 16847
imp 16818 16848
all 16849
all 16850
all 16851
ind 4982
= 51 1
* 127 0
+ 51 16855
+ 51 6735
= 16857 1
+ 5 16855
+ 17 6735
= 16860 672
imp 1668 4215
all 16862
imp 16863 89
imp 1204 16864
imp 16865 89
imp 16866 89
imp 3484 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 206
imp 9286 4470
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 3655
imp 16885 89
imp 16886 89
imp 386 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 1668 16895
all 16896
imp 16897 89
imp 1204 16898
imp 16899 89
imp 16900 89
imp 3484 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 16909 206
all 16910
spec 4506 142 5506
spec 16911 127 16912
spec 16876 1 16913
mp 15141 16914 5506
subst 586 1 0 16915 6613
refl 16859
law 16917
subst 16861 0 1 16916 16918
+ 1 6735
= 16857 16920
imp 4589 4215
all 16922
imp 16923 89
imp 4585 16924
imp 16925 89
imp 16926 89
imp 3484 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 578
imp 4589 16895
all 16937
imp 16938 89
imp 4585 16939
imp 16940 89
imp 16941 89
imp 3484 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 16950 578
all 16951
spec 4606 142 5506
spec 16952 127 16953
spec 16936 5 16954
mp 16844 16955 5506
subst 2623 5 51 16956 8729
refl 16856
law 16958
subst 16921 51 5 16957 16959
subst 16858 16859 16845 16919 16960
= 1 16857
= 16857 246
mul0 127
law 16964
subst 16963 16855 0 16965 16959
subst 16858 12043 51 12045 16966
subst 16962 16856 51 16967 16959
subst 16854 16856 16845 16961 16968
imp 4589 4925
all 16970
imp 16971 89
imp 4585 16972
imp 16973 89
imp 16974 89
imp 3484 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16983 578
imp 14095 4470
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16992 3655
imp 16993 89
imp 16994 89
imp 386 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 4589 17003
all 17004
imp 17005 89
imp 4585 17006
imp 17007 89
imp 17008 89
imp 3484 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 578
all 17018
spec 4606 319 5506
spec 17019 127 17020
spec 16984 17 17021
mp 16818 17022 5506
subst 13646 51 16845 16969 17023
intro 17024
intro 17025
intro 17026
gen 17027
gen 17028
gen 17029
mp 16852 16853 17030
imp 14245 9626
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17039 3655
imp 17040 89
imp 17041 89
imp 386 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 9508 17050
all 17051
imp 17052 89
imp 13104 17053
imp 17054 89
imp 17055 89
imp 3484 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
+ 1900 1
= 17065 1351
imp 17066 89
all 17067
imp 17068 89
imp 17069 1774
= 4230 1824
imp 17071 89
all 17072
imp 17073 89
= 13147 1558
= 184 3707
imp 17076 89
all 17077
imp 17078 89
imp 17079 728
all 17080
all 17081
* 14331 5
s 17083
= 1350 17084
imp 17085 89
all 17086
imp 17087 89
* 1 17084
+ 17089 321
= 17 17090
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
imp 17088 17095
imp 17096 89
imp 17097 89
imp 17082 17098
imp 17099 89
imp 17100 89
imp 422 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 13175
imp 17110 89
imp 17111 89
imp 17075 17112
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17074 17126
imp 17127 89
imp 17070 17128
imp 17129 89
imp 17130 13214
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 15483
imp 17139 89
imp 17140 89
imp 17064 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 14095 9363
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
imp 17156 3655
imp 17157 89
imp 17158 89
imp 386 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 13252 17167
all 17168
imp 17169 89
imp 13248 17170
imp 17171 89
imp 17172 89
imp 3484 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 14398 9884
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17189 3655
imp 17190 89
imp 17191 89
imp 386 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 10437 17200
all 17201
imp 17202 89
imp 2249 17203
imp 17204 89
imp 17205 89
imp 3484 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
+ 1971 1
= 17215 1481
imp 17216 89
all 17217
imp 17218 89
imp 17219 1774
= 3485 1789
imp 17221 89
all 17222
imp 17223 89
= 13305 4248
= 184 4115
imp 17226 89
all 17227
imp 17228 89
imp 17229 728
all 17230
all 17231
* 14483 5
s 17233
= 1350 17234
imp 17235 89
all 17236
imp 17237 89
* 1 17234
+ 17239 321
= 17 17240
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 17238 17245
imp 17246 89
imp 17247 89
imp 17232 17248
imp 17249 89
imp 17250 89
imp 422 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17259 13333
imp 17260 89
imp 17261 89
imp 17225 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17224 17276
imp 17277 89
imp 17220 17278
imp 17279 89
imp 17280 13384
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 4354
imp 17289 89
imp 17290 89
imp 17214 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17181 17299
imp 4076 17050
all 17301
imp 17302 89
imp 469 17303
imp 17304 89
imp 17305 89
imp 3484 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 14551 10791
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 3655
imp 17323 89
imp 17324 89
imp 386 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 4094 17333
all 17334
imp 17335 89
imp 1312 17336
imp 17337 89
imp 17338 89
imp 3484 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
= 16720 423
imp 17348 89
all 17349
imp 17350 89
imp 17351 1774
= 1542 1595
imp 17353 89
all 17354
imp 17355 89
= 1547 3505
imp 16764 4278
imp 17358 89
imp 17359 89
imp 17357 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17356 17374
imp 17375 89
imp 17352 17376
imp 17377 89
imp 17378 13468
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 4354
imp 17387 89
imp 17388 89
imp 17347 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17314 17397
all 17398
imp 14398 4033
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 3655
imp 17408 89
imp 17409 89
imp 386 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 4076 17418
all 17419
imp 17420 89
imp 469 17421
imp 17422 89
imp 17423 89
imp 3484 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 4094 14760
all 17433
imp 17434 89
imp 1312 17435
imp 17436 89
imp 17437 89
imp 3484 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
= 4839 423
imp 17447 89
all 17448
imp 17449 89
imp 17450 1774
= 1542 1558
imp 17452 89
all 17453
imp 17454 89
= 1547 4389
imp 4885 4278
imp 17457 89
imp 17458 89
imp 17456 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17455 17473
imp 17474 89
imp 17451 17475
imp 17476 89
imp 17477 4345
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 4354
imp 17486 89
imp 17487 89
imp 17446 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17432 17496
all 17497
all 17498
spec 4369 322 5506
spec 17499 142 17500
spec 17399 258 17501
spec 17300 17 17502
mp 16673 17503 5506
= 127 3410
+ 127 7752
= 142 17506
imp 10467 10810
all 17508
imp 17509 89
imp 1915 17510
imp 17511 89
imp 17512 89
imp 3484 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
= 3687 1824
imp 17522 89
all 17523
imp 17524 89
imp 17525 1774
= 4371 1594
imp 17527 89
all 17528
imp 17529 89
+ 1558 127
= 17531 1549
= 320 17084
imp 17533 89
all 17534
imp 17535 89
+ 17089 142
= 17 17537
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 17536 17542
imp 17543 89
imp 17544 89
imp 17082 17545
imp 17546 89
imp 17547 89
imp 422 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 17556 1857
imp 17557 89
imp 17558 89
imp 3734 17559
imp 17560 89
imp 17561 89
imp 17532 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17530 17576
imp 17577 89
imp 17526 17578
imp 17579 89
imp 4660 3771
all 17581
all 17582
= 453 4666
imp 17584 89
all 17585
imp 17586 89
+ 4671 127
= 17 17588
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 17587 17593
imp 17594 89
imp 17595 89
imp 17583 17596
imp 17597 89
imp 17598 89
imp 422 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 17607 3625
imp 17608 89
imp 17609 89
imp 17580 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
= 321 8
imp 17619 89
imp 17618 17620
imp 17621 89
imp 17622 89
imp 17521 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
= 4615 13932
imp 17631 89
all 17632
imp 17633 89
+ 13937 423
= 17 17635
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
imp 17634 17640
imp 17641 89
imp 13949 9645
all 17643
imp 17644 89
imp 17642 17645
imp 17646 89
imp 17647 89
imp 3484 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
= 453 14011
imp 17657 89
all 17658
imp 17659 89
+ 14016 127
= 17 17661
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
imp 17660 17666
imp 17667 89
imp 14028 9903
all 17669
imp 17670 89
imp 17668 17671
imp 17672 89
imp 17673 89
imp 3484 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
= 320 1973
imp 17683 89
all 17684
imp 17685 89
+ 1978 142
= 17 17687
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 17686 17692
imp 17693 89
imp 14461 15631
all 17695
imp 17696 89
imp 17694 17697
imp 17698 89
imp 17699 89
imp 3484 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
= 4095 1789
imp 17709 89
all 17710
imp 17711 89
imp 17712 1774
= 3933 1557
imp 17714 89
all 17715
imp 17716 89
+ 4248 127
= 17718 4105
= 320 17234
imp 17720 89
all 17721
imp 17722 89
+ 17239 142
= 17 17724
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 17723 17729
imp 17730 89
imp 17731 89
imp 17232 17732
imp 17733 89
imp 17734 89
imp 422 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 1857
imp 17744 89
imp 17745 89
imp 4142 17746
imp 17747 89
imp 17748 89
imp 17719 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17717 17763
imp 17764 89
imp 17713 17765
imp 17766 89
imp 11752 4179
all 17768
all 17769
= 453 11757
imp 17771 89
all 17772
imp 17773 89
+ 11762 127
= 17 17775
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 17774 17780
imp 17781 89
imp 17782 89
imp 17770 17783
imp 17784 89
imp 17785 89
imp 422 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 17794 3625
imp 17795 89
imp 17796 89
imp 17767 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 4354
imp 17806 89
imp 17807 89
imp 17708 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17682 17816
imp 15814 14584
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17825 3655
imp 17826 89
imp 17827 89
imp 386 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 4094 17836
all 17837
imp 17838 89
imp 1312 17839
imp 17840 89
imp 17841 89
imp 3484 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 1346 9346
all 17851
all 17852
imp 17853 4331
imp 17854 89
imp 17855 89
imp 422 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 3625
imp 17865 89
imp 17866 89
imp 15878 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 4354
imp 17876 89
imp 17877 89
imp 17850 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 10824 17886
all 17887
+ 9238 1
= 17889 321
imp 17890 89
all 17891
imp 17892 89
imp 17893 1774
= 2951 3698
imp 17895 89
all 17896
imp 17897 89
= 3495 9538
v n28
= 184 17900
imp 17901 89
all 17902
imp 17903 89
imp 17904 728
all 17905
all 17906
* 14685 5
s 17908
= 1350 17909
imp 17910 89
all 17911
imp 17912 89
* 1 17909
+ 17914 321
= 17 17915
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
imp 17913 17920
imp 17921 89
imp 17922 89
imp 17907 17923
imp 17924 89
imp 17925 89
imp 422 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 3559
imp 17935 89
imp 17936 89
imp 17899 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 17898 17951
imp 17952 89
imp 17894 17953
imp 17954 89
imp 17955 4196
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 3655
imp 17964 89
imp 17965 89
imp 386 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 4094 17974
all 17975
imp 17976 89
imp 1312 17977
imp 17978 89
imp 17979 89
imp 3484 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
= 9527 423
imp 17989 89
all 17990
imp 17991 89
imp 17992 1774
= 1542 1549
imp 17994 89
all 17995
imp 17996 89
= 1547 3706
imp 9572 4278
imp 17999 89
imp 18000 89
imp 17998 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 17997 18015
imp 18016 89
imp 17993 18017
imp 18018 89
imp 18019 4345
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 4354
imp 18028 89
imp 18029 89
imp 17988 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 10928 18038
all 18039
all 18040
spec 4369 429 5506
spec 18041 423 18042
spec 17888 322 18043
spec 17817 127 18044
mp 17656 18045 5506
+ 142 7997
= 321 18047
+ 321 6527
= 423 18049
= 7 1557
imp 18051 89
all 18052
imp 18053 89
imp 18054 17836
all 18055
imp 18056 89
imp 1610 18057
imp 18058 89
imp 18059 89
imp 3484 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 16237 1774
imp 9265 11182
imp 18070 89
imp 18071 89
imp 16243 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 16242 18086
imp 18087 89
imp 18069 18088
imp 18089 89
imp 16119 3625
imp 18091 89
imp 18092 89
imp 18090 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
= 423 8
imp 18102 89
imp 18101 18103
imp 18104 89
imp 18105 89
imp 18068 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
= 1535 1902
imp 18114 89
all 18115
imp 18116 89
+ 1907 429
= 17 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18117 18123
imp 18124 89
imp 18125 17510
imp 18126 89
imp 18127 89
imp 3484 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 13369 17697
imp 18137 89
imp 18138 89
imp 3484 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
= 7 1586
imp 18148 89
all 18149
imp 18150 89
* 5 9538
s 18152
+ 18153 1
= 18154 435
imp 18155 89
all 18156
imp 18157 89
+ 440 18152
= 142 18159
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
imp 18158 18164
imp 18165 89
imp 300 18166
imp 1382 18167
all 18168
all 18169
imp 18170 3612
imp 18171 89
imp 18172 89
imp 422 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 18181 3625
imp 18182 89
imp 18183 89
imp 17955 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18192 3655
imp 18193 89
imp 18194 89
imp 386 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18151 18203
all 18204
imp 18205 89
imp 11443 18206
imp 18207 89
imp 18208 89
imp 3484 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 16159 3625
imp 18218 89
imp 18219 89
imp 16354 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 4354
imp 18229 89
imp 18230 89
imp 18217 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18147 18239
imp 4076 17836
all 18241
imp 18242 89
imp 469 18243
imp 18244 89
imp 18245 89
imp 3484 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
+ 4850 1
= 18255 321
imp 18256 89
all 18257
imp 18258 89
imp 18259 1774
= 2951 4107
imp 18261 89
all 18262
imp 18263 89
= 3495 9795
v n29
= 184 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 728
all 18271
all 18272
s 15759
* 18274 5
s 18275
= 1350 18276
imp 18277 89
all 18278
imp 18279 89
* 1 18276
+ 18281 321
= 17 18282
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 18280 18287
imp 18288 89
imp 18289 89
imp 18273 18290
imp 18291 89
imp 18292 89
imp 422 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 18301 3559
imp 18302 89
imp 18303 89
imp 18265 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18264 18318
imp 18319 89
imp 18260 18320
imp 18321 89
* 5 9795
s 18323
+ 18324 1
= 18325 435
imp 18326 89
all 18327
imp 18328 89
+ 440 18323
= 142 18330
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
imp 18329 18335
imp 18336 89
imp 300 18337
imp 1382 18338
all 18339
all 18340
imp 18341 3612
imp 18342 89
imp 18343 89
imp 422 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
all 18350
imp 18351 89
imp 18352 3625
imp 18353 89
imp 18354 89
imp 18322 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 3655
imp 18364 89
imp 18365 89
imp 386 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 4094 18374
all 18375
imp 18376 89
imp 1312 18377
imp 18378 89
imp 18379 89
imp 3484 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
= 9784 423
imp 18389 89
all 18390
imp 18391 89
imp 18392 1774
= 1542 4105
imp 18394 89
all 18395
imp 18396 89
= 1547 3944
imp 9830 4278
imp 18399 89
imp 18400 89
imp 18398 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18397 18415
imp 18416 89
imp 18393 18417
imp 18418 89
imp 1346 9867
all 18420
all 18421
imp 18422 4331
imp 18423 89
imp 18424 89
imp 422 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 3625
imp 18434 89
imp 18435 89
imp 18419 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 4354
imp 18445 89
imp 18446 89
imp 18388 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18254 18455
all 18456
imp 17955 4033
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18465 3655
imp 18466 89
imp 18467 89
imp 386 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 4076 18476
all 18477
imp 18478 89
imp 469 18479
imp 18480 89
imp 18481 89
imp 3484 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
+ 9803 1
= 18491 321
imp 18492 89
all 18493
imp 18494 89
imp 18495 1774
= 2951 9230
imp 18497 89
all 18498
imp 18499 89
= 3495 10031
v n30
= 184 18502
imp 18503 89
all 18504
imp 18505 89
imp 18506 728
all 18507
all 18508
s 17900
* 18510 5
s 18511
= 1350 18512
imp 18513 89
all 18514
imp 18515 89
* 1 18512
+ 18517 321
= 17 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 18516 18523
imp 18524 89
imp 18525 89
imp 18509 18526
imp 18527 89
imp 18528 89
imp 422 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 3559
imp 18538 89
imp 18539 89
imp 18501 18540
imp 18541 89
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18500 18554
imp 18555 89
imp 18496 18556
imp 18557 89
imp 18558 4196
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18566 3655
imp 18567 89
imp 18568 89
imp 386 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 4094 18577
all 18578
imp 18579 89
imp 1312 18580
imp 18581 89
imp 18582 89
imp 3484 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
= 10020 423
imp 18592 89
all 18593
imp 18594 89
imp 18595 1774
= 1542 3497
imp 18597 89
all 18598
imp 18599 89
= 1547 3698
imp 10066 4278
imp 18602 89
imp 18603 89
imp 18601 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18600 18618
imp 18619 89
imp 18596 18620
imp 18621 89
imp 18622 4345
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 4354
imp 18631 89
imp 18632 89
imp 18591 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18490 18641
all 18642
all 18643
spec 4369 1063 5506
spec 18644 486 18645
spec 18457 429 18646
spec 18240 142 18647
mp 18136 18648 5506
* 1063 321
+ 423 18650
= 429 18651
+ 429 6519
= 486 18653
= 1063 1
= 7083 1
+ 7464 142
* 1473 17
+ 142 18658
+ 18659 321
= 18660 1
+ 7464 7465
+ 18659 7495
= 18663 1
* 1342 8
+ 2956 18665
* 1473 18
+ 1340 18667
= 18668 1
+ 429 18665
+ 486 18667
+ 486 5660
= 18671 18672
refl 423
law 18674
subst 5556 423 8 5506 18675
refl 18670
law 18677
subst 18673 8 423 18676 18678
+ 1 18667
= 18668 18680
subst 5598 429 2956 5506 10948
refl 18666
law 18683
subst 18681 2956 429 18682 18684
subst 18669 18670 18653 18679 18685
* 1 1342
+ 3853 3099
+ 18687 18688
= 1 18668
+ 18687 3853
+ 3099 18691
+ 127 142
* 17 1473
+ 4300 18694
+ 18693 18695
= 18696 1
+ 3853 127
+ 18687 18698
+ 17 18699
+ 18694 142
+ 4300 18701
+ 127 18702
= 18703 1
+ 17 18698
+ 18687 18705
+ 127 18701
+ 4300 18707
+ 4300 1
= 18708 18709
+ 18694 1
+ 127 18711
+ 18694 128
= 18712 18713
+ 142 8
+ 5 143
= 18715 18716
all 18717
spec 34 17 5506
spec 18718 3853 18719
spec 18714 127 18720
refl 18706
law 18722
subst 18710 18705 18688 18721 18723
+ 127 18709
+ 4300 128
= 18725 18726
spec 18718 18687 18719
spec 18727 18698 18728
subst 18704 18706 18689 18724 18729
+ 127 18691
+ 17 18731
+ 142 18695
+ 127 18733
= 18734 128
= 18733 1
+ 127 3853
+ 18687 18737
+ 142 18694
+ 4300 18739
= 18740 18709
spec 10555 3853 10556
refl 18738
law 18743
subst 18741 18737 18698 18742 18744
+ 142 18709
+ 4300 143
= 18746 18747
+ 321 8
+ 5 2951
= 18749 18750
all 18751
spec 34 127 5506
spec 18752 18687 18753
spec 18748 3853 18754
subst 18736 18738 18699 18745 18755
refl 18732
law 18757
subst 18735 18731 18699 18756 18758
+ 18693 1
+ 127 143
= 18760 18761
+ 13648 1
= 18763 18715
all 18764
spec 23 17 5506
spec 18765 127 18766
spec 18762 18691 18767
subst 18697 18732 18700 18759 18768
subst 18697 18700 18689 18730 18769
+ 3099 18665
+ 18693 18667
= 18772 18760
= 18667 1
* 1342 13
+ 5 17
* 1473 18776
= 18777 1
+ 5621 5619
+ 5658 18658
= 18780 1
+ 18687 5619
+ 4300 18658
= 18783 18709
* 1 1473
= 5660 18785
spec 66 1342 5506
spec 18786 5 18787
refl 18782
law 18789
subst 18784 5619 3853 18788 18790
+ 1 18658
= 18780 18792
spec 18786 1 18787
refl 18779
law 18795
subst 18793 5621 18687 18794 18796
subst 18781 18782 18691 18791 18797
* 1473 8
+ 5658 5660
= 18799 18800
* 1594 8
+ 10653 10655
= 18802 18803
all 18804
spec 74 1342 5506
spec 18805 1 18806
spec 18801 5 18807
subst 18778 18779 18691 18798 18808
= 18667 5660
spec 5914 1 5915
refl 18665
law 18812
subst 18810 8 13 18811 18813
subst 18774 18775 18691 18809 18814
refl 18771
law 18816
subst 18773 18665 18691 18815 18817
spec 10555 17 10556
subst 18681 2956 3099 18819 18684
subst 18669 18771 18692 18818 18820
subst 18669 18692 18689 18770 18821
subst 18690 18666 18689 18822 18684
+ 18687 17
+ 18698 18824
+ 4300 127
+ 18701 18826
= 18827 1
+ 18687 3099
+ 3853 18829
+ 18694 18709
+ 4300 18711
= 18831 18832
* 127 1594
+ 18834 8
+ 18834 1
+ 5 18836
= 18835 18837
all 18838
spec 34 3853 5506
spec 18839 18687 18840
spec 18833 3099 18841
+ 127 18824
+ 3853 18843
+ 142 18826
+ 18694 18845
= 18846 18711
= 18845 1
+ 18687 2956
+ 4300 1340
= 18850 18709
refl 18849
law 18852
subst 18851 2956 3099 18819 18853
spec 18748 17 18754
subst 18848 18849 18829 18854 18855
refl 18844
law 18857
subst 18847 18843 18829 18856 18858
+ 18701 1
+ 18694 143
= 18860 18861
+ 18834 5
+ 18863 1
= 18864 18835
all 18865
spec 23 3853 5506
spec 18866 127 18867
spec 18862 18824 18868
subst 18828 18844 18830 18859 18869
subst 18828 18830 18689 18842 18870
+ 18698 7465
+ 18701 7495
= 18873 18860
= 7495 1
+ 17 18687
spec 9001 18687 9002
= 7495 128
refl 7465
law 18879
subst 18878 5621 18687 18794 18880
subst 18875 18876 18824 18877 18881
refl 18872
law 18883
subst 18874 7465 18824 18882 18884
+ 1 7495
= 18663 18886
= 18659 1
= 18659 143
refl 7464
law 18890
subst 18889 5619 3853 18788 18891
subst 18888 18737 18698 18742 18892
refl 18662
law 18894
subst 18887 7464 18698 18893 18895
subst 18664 18872 18825 18885 18896
subst 18664 18825 18689 18871 18897
subst 18664 18689 18666 18823 18898
subst 18664 18666 18653 18686 18899
+ 18659 1
= 18660 18901
= 9219 1595
imp 18903 89
all 18904
imp 18905 89
imp 18906 1774
= 3687 1586
imp 18908 89
all 18909
imp 18910 89
+ 3505 127
= 18912 3497
= 320 16739
imp 18914 89
all 18915
imp 18916 89
+ 16744 142
= 17 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18917 18923
imp 18924 89
imp 18925 89
imp 16737 18926
imp 18927 89
imp 18928 89
imp 422 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18937 1857
imp 18938 89
imp 18939 89
imp 9265 18940
imp 18941 89
imp 18942 89
imp 18913 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18911 18957
imp 18958 89
imp 18907 18959
imp 18960 89
imp 4625 9346
all 18962
all 18963
= 453 4631
imp 18965 89
all 18966
imp 18967 89
+ 4636 127
= 17 18969
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
imp 18968 18974
imp 18975 89
imp 18976 89
imp 18964 18977
imp 18978 89
imp 18979 89
imp 422 18980
imp 18981 89
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18988 4751
imp 18989 89
imp 18990 89
imp 18961 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
= 14029 1595
imp 19000 89
all 19001
imp 19002 89
imp 19003 1774
= 3687 4248
imp 19005 89
all 19006
imp 19007 89
= 18912 3952
imp 14074 18940
imp 19010 89
imp 19011 89
imp 19009 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19008 19026
imp 19027 89
imp 19004 19028
imp 19029 89
= 423 59
imp 19031 89
imp 18988 19032
imp 19033 89
imp 19034 89
imp 19030 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
= 14179 1558
imp 19044 89
all 19045
imp 19046 89
imp 19047 1774
= 4095 3505
imp 19049 89
all 19050
imp 19051 89
+ 4389 127
= 19053 3707
= 320 4860
imp 19055 89
all 19056
imp 19057 89
+ 4865 142
= 17 19059
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 19058 19064
imp 19065 89
imp 19066 89
imp 4857 19067
imp 19068 89
imp 19069 89
imp 422 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 1857
imp 19079 89
imp 19080 89
imp 14224 19081
imp 19082 89
imp 19083 89
imp 19054 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19052 19098
imp 19099 89
imp 19048 19100
imp 19101 89
imp 12559 9609
all 19103
all 19104
= 453 12565
imp 19106 89
all 19107
imp 19108 89
+ 12570 127
= 17 19110
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 19109 19115
imp 19116 89
imp 19117 89
imp 19105 19118
imp 19119 89
imp 19120 89
imp 422 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
= 429 59
imp 19130 89
imp 19129 19131
imp 19132 89
imp 19133 89
imp 19102 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
= 9527 1558
imp 19143 89
all 19144
imp 19145 89
imp 19146 1774
= 4095 1549
imp 19148 89
all 19149
imp 19150 89
= 19053 3706
imp 9572 19081
imp 19153 89
imp 19154 89
imp 19152 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 19151 19169
imp 19170 89
imp 19147 19171
imp 19172 89
= 321 59
imp 19174 89
imp 19129 19175
imp 19176 89
imp 19177 89
imp 19173 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
= 321 7673
imp 18228 19187
imp 19186 19188
imp 19142 19189
= 14332 4248
imp 19191 89
all 19192
imp 19193 89
imp 19194 1774
= 9219 4389
imp 19196 89
all 19197
imp 19198 89
+ 3952 127
= 19200 4115
= 320 14049
imp 19202 89
all 19203
imp 19204 89
+ 14054 142
= 17 19206
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
imp 19205 19211
imp 19212 89
imp 19213 89
imp 14046 19214
imp 19215 89
imp 19216 89
imp 422 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 1857
imp 19226 89
imp 19227 89
imp 14377 19228
imp 19229 89
imp 19230 89
imp 19201 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
imp 19199 19245
imp 19246 89
imp 19195 19247
imp 19248 89
imp 17079 9867
all 19250
all 19251
= 453 17084
imp 19253 89
all 19254
imp 19255 89
+ 17089 127
= 17 19257
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 19256 19262
imp 19263 89
imp 19264 89
imp 19252 19265
imp 19266 89
imp 19267 89
imp 422 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
= 486 59
imp 19277 89
imp 19276 19278
imp 19279 89
imp 19280 89
imp 19249 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
= 9784 4248
imp 19290 89
all 19291
imp 19292 89
imp 19293 1774
= 9219 4105
imp 19295 89
all 19296
imp 19297 89
= 19200 3944
imp 9830 19228
imp 19300 89
imp 19301 89
imp 19299 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19298 19316
imp 19317 89
imp 19294 19318
imp 19319 89
imp 19276 4795
imp 19321 89
imp 19322 89
imp 19320 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
= 9784 1586
imp 19332 89
all 19333
imp 19334 89
imp 19335 1774
+ 1586 1
= 19337 4105
imp 19338 89
all 19339
imp 19340 89
+ 3497 127
= 19342 3944
= 320 9240
imp 19344 89
all 19345
imp 19346 89
+ 9245 142
= 17 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19347 19353
imp 19354 89
imp 19355 89
imp 9237 19356
imp 19357 89
imp 19358 89
imp 422 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
imp 19367 1857
imp 19368 89
imp 19369 89
imp 9830 19370
imp 19371 89
imp 19372 89
imp 19343 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 19341 19387
imp 19388 89
imp 19336 19389
imp 19390 89
imp 4385 9867
all 19392
all 19393
= 453 4391
imp 19395 89
all 19396
imp 19397 89
+ 4396 127
= 17 19399
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
imp 19398 19404
imp 19405 89
imp 19406 89
imp 19394 19407
imp 19408 89
imp 19409 89
imp 422 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 3625
imp 19419 89
imp 19420 89
imp 19391 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
+ 5 10655
= 423 19430
imp 19429 19431
imp 19331 19432
imp 19289 19433
all 19434
= 14484 3505
imp 19436 89
all 19437
imp 19438 89
imp 19439 1774
= 9527 3952
imp 19441 89
all 19442
imp 19443 89
+ 3707 127
= 19445 9238
= 320 14199
imp 19447 89
all 19448
imp 19449 89
+ 14204 142
= 17 19451
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 19450 19456
imp 19457 89
imp 19458 89
imp 14196 19459
imp 19460 89
imp 19461 89
imp 422 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 1857
imp 19471 89
imp 19472 89
imp 14530 19473
imp 19474 89
imp 19475 89
imp 19446 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19444 19490
imp 19491 89
imp 19440 19492
imp 19493 89
imp 17229 10774
all 19495
all 19496
= 453 17234
imp 19498 89
all 19499
imp 19500 89
+ 17239 127
= 17 19502
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
imp 19501 19507
imp 19508 89
imp 19509 89
imp 19497 19510
imp 19511 89
imp 19512 89
imp 422 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 4751
imp 19522 89
imp 19523 89
imp 19494 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
= 10020 3505
imp 19533 89
all 19534
imp 19535 89
imp 19536 1774
= 9527 3497
imp 19538 89
all 19539
imp 19540 89
= 19445 3698
imp 10066 19473
imp 19543 89
imp 19544 89
imp 19542 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19541 19559
imp 19560 89
imp 19537 19561
imp 19562 89
imp 19521 4795
imp 19564 89
imp 19565 89
imp 19563 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
= 10020 1549
imp 19575 89
all 19576
imp 19577 89
imp 19578 1774
+ 1549 1
= 19580 3497
imp 19581 89
all 19582
imp 19583 89
+ 3706 127
= 19585 3698
= 320 9547
imp 19587 89
all 19588
imp 19589 89
+ 9552 142
= 17 19591
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
imp 19590 19596
imp 19597 89
imp 19598 89
imp 9545 19599
imp 19600 89
imp 19601 89
imp 422 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 1857
imp 19611 89
imp 19612 89
imp 10066 19613
imp 19614 89
imp 19615 89
imp 19586 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19584 19630
imp 19631 89
imp 19579 19632
imp 19633 89
imp 3948 10774
all 19635
all 19636
= 453 3954
imp 19638 89
all 19639
imp 19640 89
+ 3959 127
= 17 19642
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 19641 19647
imp 19648 89
imp 19649 89
imp 19637 19650
imp 19651 89
imp 19652 89
imp 422 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 3625
imp 19662 89
imp 19663 89
imp 19634 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
* 1557 1
+ 5 19673
= 17 19674
imp 19672 19675
imp 19574 19676
imp 19532 19677
all 19678
all 19679
= 14674 424
imp 19681 89
all 19682
imp 19683 89
imp 19684 1774
= 4615 3707
imp 19686 89
all 19687
imp 19688 89
= 4620 4850
imp 14720 4694
imp 19691 89
imp 19692 89
imp 19690 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 19689 19707
imp 19708 89
imp 19685 19709
imp 19710 89
imp 4719 13799
all 19712
all 19713
imp 19714 4738
imp 19715 89
imp 19716 89
imp 422 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19725 4751
imp 19726 89
imp 19727 89
imp 19711 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
= 10828 424
imp 19737 89
all 19738
imp 19739 89
imp 19740 1774
= 4615 3706
imp 19742 89
all 19743
imp 19744 89
= 4620 4107
imp 10874 4694
imp 19747 89
imp 19748 89
imp 19746 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19745 19763
imp 19764 89
imp 19741 19765
imp 19766 89
imp 19725 4795
imp 19768 89
imp 19769 89
imp 19767 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
all 19776
imp 19777 89
= 10828 423
imp 19779 89
all 19780
imp 19781 89
imp 19782 1774
= 1542 3706
imp 19784 89
all 19785
imp 19786 89
= 1547 4107
imp 10874 4278
imp 19789 89
imp 19790 89
imp 19788 19791
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19787 19805
imp 19806 89
imp 19783 19807
imp 19808 89
imp 1346 13799
all 19810
all 19811
imp 19812 4331
imp 19813 89
imp 19814 89
imp 422 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 3625
imp 19824 89
imp 19825 89
imp 19809 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
* 1586 1
+ 5 19835
= 17 19836
imp 19834 19837
imp 19778 19838
imp 19736 19839
all 19840
all 19841
all 19842
+ 4858 1
= 19844 424
imp 19845 89
all 19846
imp 19847 89
imp 19848 1774
= 4615 4115
imp 19850 89
all 19851
imp 19852 89
= 4620 9803
= 184 18274
imp 19855 89
all 19856
imp 19857 89
imp 19858 728
all 19859
all 19860
s 14495
* 19862 5
s 19863
= 1350 19864
imp 19865 89
all 19866
imp 19867 89
* 1 19864
+ 19869 321
= 17 19870
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 19868 19875
imp 19876 89
imp 19877 89
imp 19861 19878
imp 19879 89
imp 19880 89
imp 422 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 19889 4694
imp 19890 89
imp 19891 89
imp 19854 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19853 19906
imp 19907 89
imp 19849 19908
imp 19909 89
imp 19910 4754
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
= 15748 424
imp 19919 89
all 19920
imp 19921 89
imp 19922 1774
= 4615 3944
imp 19924 89
all 19925
imp 19926 89
= 4620 9230
imp 15793 4694
imp 19929 89
imp 19930 89
imp 19928 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
imp 19927 19945
imp 19946 89
imp 19923 19947
imp 19948 89
imp 19949 4798
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
= 15748 423
imp 19958 89
all 19959
imp 19960 89
imp 19961 1774
= 1542 3944
imp 19963 89
all 19964
imp 19965 89
= 1547 9230
imp 15793 4278
imp 19968 89
imp 19969 89
imp 19967 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19966 19984
imp 19985 89
imp 19962 19986
imp 19987 89
imp 19988 4345
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 4808
imp 19957 19997
imp 19918 19998
all 19999
all 20000
all 20001
all 20002
spec 4816 1473 5506
spec 20003 1342 20004
spec 19843 1063 20005
spec 19680 142 20006
spec 19435 17 20007
spec 19190 1 20008
mp 19043 20009 5506
mp 18999 20010 5506
mp 18101 20011 5506
refl 18657
law 20013
subst 18902 142 7465 20012 20014
subst 18661 18662 18653 18900 20015
+ 1 321
= 7083 20017
= 4615 4666
imp 20019 89
all 20020
imp 20021 89
+ 4671 423
= 17 20023
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
imp 20022 20028
imp 20029 89
= 7 1558
imp 20031 89
all 20032
imp 20033 89
imp 20034 17836
all 20035
imp 20036 89
imp 20030 20037
imp 20038 89
imp 20039 89
imp 3484 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
= 4230 4666
imp 20049 89
all 20050
imp 20051 89
+ 4671 486
= 17 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
= 19844 321
imp 20061 89
all 20062
imp 20063 89
imp 20064 1774
= 2951 4115
imp 20066 89
all 20067
imp 20068 89
= 3495 9803
imp 19889 3559
imp 20071 89
imp 20072 89
imp 20070 20073
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20069 20087
imp 20088 89
imp 20065 20089
imp 20090 89
imp 20091 14584
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
imp 20099 3655
imp 20100 89
imp 20101 89
imp 386 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20034 20110
all 20111
imp 20112 89
imp 20060 20113
imp 20114 89
imp 20115 89
imp 3484 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
= 3485 11757
imp 20125 89
all 20126
imp 20127 89
+ 11762 1063
= 17 20129
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20128 20134
imp 20135 89
= 7 4248
imp 20137 89
all 20138
imp 20139 89
+ 14047 1
= 20141 321
imp 20142 89
all 20143
imp 20144 89
imp 20145 1774
= 2951 9238
imp 20147 89
all 20148
imp 20149 89
= 3495 10039
= 184 18510
imp 20152 89
all 20153
imp 20154 89
imp 20155 728
all 20156
all 20157
s 14685
* 20159 5
s 20160
= 1350 20161
imp 20162 89
all 20163
imp 20164 89
* 1 20161
+ 20166 321
= 17 20167
imp 20168 89
all 20169
imp 20170 89
imp 20171 89
imp 20165 20172
imp 20173 89
imp 20174 89
imp 20158 20175
imp 20176 89
imp 20177 89
imp 422 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
all 20184
imp 20185 89
imp 20186 3559
imp 20187 89
imp 20188 89
imp 20151 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20150 20203
imp 20204 89
imp 20146 20205
imp 20206 89
imp 20207 18184
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 3655
imp 20216 89
imp 20217 89
imp 386 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20140 20226
all 20227
imp 20228 89
imp 20136 20229
imp 20230 89
imp 20231 89
imp 3484 20232
imp 20233 89
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
= 1535 11757
imp 20241 89
all 20242
imp 20243 89
+ 11762 429
= 17 20245
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
imp 20244 20250
imp 20251 89
imp 20140 18203
all 20253
imp 20254 89
imp 20252 20255
imp 20256 89
imp 20257 89
imp 3484 20258
imp 20259 89
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
all 20264
imp 20265 89
imp 11117 18206
imp 20267 89
imp 20268 89
imp 3484 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
= 423 7487
imp 20277 20278
imp 20266 20279
imp 20240 20280
= 4371 4631
imp 20282 89
all 20283
imp 20284 89
+ 4636 1342
= 17 20286
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 20285 20291
imp 20292 89
= 7 3505
imp 20294 89
all 20295
imp 20296 89
+ 14197 1
= 20298 321
imp 20299 89
all 20300
imp 20301 89
imp 20302 1774
= 2951 4850
imp 20304 89
all 20305
imp 20306 89
= 3495 10847
s 18266
= 184 20309
imp 20310 89
all 20311
imp 20312 89
imp 20313 728
all 20314
all 20315
s 18274
* 20317 5
s 20318
= 1350 20319
imp 20320 89
all 20321
imp 20322 89
* 1 20319
+ 20324 321
= 17 20325
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 20323 20330
imp 20331 89
imp 20332 89
imp 20316 20333
imp 20334 89
imp 20335 89
imp 422 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 3559
imp 20345 89
imp 20346 89
imp 20308 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 20307 20361
imp 20362 89
imp 20303 20363
imp 20364 89
imp 20365 18355
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 3655
imp 20374 89
imp 20375 89
imp 386 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20297 20384
all 20385
imp 20386 89
imp 20293 20387
imp 20388 89
imp 20389 89
imp 3484 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
all 20396
imp 20397 89
imp 20297 18374
all 20399
imp 20400 89
imp 13160 20401
imp 20402 89
imp 20403 89
imp 3484 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
= 7 1549
imp 20413 89
all 20414
imp 20415 89
imp 20416 18374
all 20417
imp 20418 89
imp 11218 20419
imp 20420 89
imp 20421 89
imp 3484 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
= 429 19430
imp 20430 20431
imp 20412 20432
imp 20398 20433
all 20434
= 7 4389
imp 20436 89
all 20437
imp 20438 89
+ 14350 1
= 20440 321
imp 20441 89
all 20442
imp 20443 89
imp 20444 1774
= 2951 9803
imp 20446 89
all 20447
imp 20448 89
= 3495 14495
s 18502
= 184 20451
imp 20452 89
all 20453
imp 20454 89
imp 20455 728
all 20456
all 20457
s 18510
* 20459 5
s 20460
= 1350 20461
imp 20462 89
all 20463
imp 20464 89
* 1 20461
+ 20466 321
= 17 20467
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
imp 20465 20472
imp 20473 89
imp 20474 89
imp 20458 20475
imp 20476 89
imp 20477 89
imp 422 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 3559
imp 20487 89
imp 20488 89
imp 20450 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
imp 20449 20503
imp 20504 89
imp 20445 20505
imp 20506 89
* 5 10031
s 20508
+ 20509 1
= 20510 435
imp 20511 89
all 20512
imp 20513 89
+ 440 20508
= 142 20515
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
imp 20514 20520
imp 20521 89
imp 300 20522
imp 1382 20523
all 20524
all 20525
imp 20526 3612
imp 20527 89
imp 20528 89
imp 422 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 3625
imp 20538 89
imp 20539 89
imp 20507 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 20548 3655
imp 20549 89
imp 20550 89
imp 386 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20439 20559
all 20560
imp 20561 89
imp 12578 20562
imp 20563 89
imp 20564 89
imp 3484 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 18558 20540
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 3655
imp 20582 89
imp 20583 89
imp 386 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 20439 20592
all 20593
imp 20594 89
imp 13318 20595
imp 20596 89
imp 20597 89
imp 3484 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
= 7 4105
imp 20607 89
all 20608
imp 20609 89
imp 20610 20592
all 20611
imp 20612 89
imp 16147 20613
imp 20614 89
imp 20615 89
imp 3484 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
imp 20624 19675
imp 20606 20625
imp 20573 20626
all 20627
all 20628
spec 20629 321 5506
spec 20435 127 20630
spec 20281 5 20631
mp 20124 20632 5506
mp 20048 20633 5506
mp 18068 20634 5506
refl 1999
law 20636
subst 20018 321 7464 20635 20637
subst 18656 18657 18653 20016 20638
subst 18655 1999 18653 20639 5506
intro 20640
mp 18102 5506 5506
intro 20642
intro 20643
mp 18104 5506 20644
intro 20645
dne 20646
mp 18102 20641 20647
intro 20648
mp 18101 5506 5506
intro 20650
intro 20651
mp 18104 5506 20652
intro 20653
dne 20654
mp 18101 20649 20655
intro 20656
mp 18105 5506 5506
intro 20658
intro 20659
mp 18107 5506 20660
intro 20661
dne 20662
mp 18105 20657 20663
intro 20664
mp 18068 5506 5506
intro 20666
intro 20667
mp 18107 5506 20668
intro 20669
dne 20670
mp 18068 20665 20671
intro 20672
mp 18108 20673 5506
mp 18654 5506 20674
intro 20675
gen 20676
mp 18110 5506 20677
intro 20678
dne 20679
mp 18652 5506 20680
intro 20681
gen 20682
mp 18113 18649 20683
intro 20684
dne 20685
intro 20686
mp 17619 5506 5506
intro 20688
intro 20689
mp 17621 5506 20690
intro 20691
dne 20692
mp 17619 20687 20693
intro 20694
mp 17618 5506 5506
intro 20696
intro 20697
mp 17621 5506 20698
intro 20699
dne 20700
mp 17618 20695 20701
intro 20702
mp 17622 5506 5506
intro 20704
intro 20705
mp 17624 5506 20706
intro 20707
dne 20708
mp 17622 20703 20709
intro 20710
mp 17521 5506 5506
intro 20712
intro 20713
mp 17624 5506 20714
intro 20715
dne 20716
mp 17521 20711 20717
intro 20718
mp 17625 20719 5506
mp 18050 5506 20720
intro 20721
gen 20722
mp 17627 5506 20723
intro 20724
dne 20725
mp 18048 5506 20726
intro 20727
gen 20728
mp 17630 18046 20729
intro 20730
dne 20731
intro 20732
mp 17139 5506 16548
intro 20734
dne 20735
mp 15482 20733 20736
intro 20737
mp 17138 5506 5506
intro 20739
intro 20740
mp 17139 5506 20741
intro 20742
dne 20743
mp 17138 20738 20744
intro 20745
mp 17140 5506 5506
intro 20747
intro 20748
mp 17142 5506 20749
intro 20750
dne 20751
mp 17140 20746 20752
intro 20753
mp 17064 5506 5506
intro 20755
intro 20756
mp 17142 5506 20757
intro 20758
dne 20759
mp 17064 20754 20760
intro 20761
mp 17143 20762 5506
mp 17507 5506 20763
intro 20764
gen 20765
mp 17145 5506 20766
intro 20767
dne 20768
mp 17505 5506 20769
intro 20770
gen 20771
mp 17148 17504 20772
intro 20773
dne 20774
intro 20775
intro 20776
intro 20777
gen 20778
gen 20779
gen 20780
intro 20781
gen 20782
mp 16707 17031 20783
gen 20784
gen 20785
mp 4985 16647 20786
intro 20787
= 4371 1351
imp 20789 89
all 20790
imp 20791 89
imp 20792 1774
= 4230 1342
imp 20794 89
all 20795
imp 20796 89
= 13147 1557
imp 4416 13175
imp 20799 89
imp 20800 89
imp 20798 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20797 20815
imp 20816 89
imp 20793 20817
imp 20818 89
imp 13211 19175
imp 20820 89
imp 20821 89
imp 20819 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 15589 19032
imp 20830 89
imp 20831 89
imp 15575 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
= 6921 1
+ 5 127
* 20841 142
* 3097 321
= 20843 1
* 5 142
+ 3248 20845
* 142 321
+ 20847 2864
= 20848 1
+ 786 20845
+ 2733 2864
= 20851 1
* 5 18687
+ 786 20853
* 17 4300
+ 2733 20855
= 20856 1
* 1342 59
+ 786 20858
* 1473 69
+ 2733 20860
= 20861 1
+ 429 20858
+ 486 20860
= 20864 18672
subst 5556 423 59 5506 18675
refl 20863
law 20867
subst 20865 59 423 20866 20868
+ 1 20860
= 20861 20870
subst 5598 429 786 5506 10948
refl 20859
law 20873
subst 20871 786 429 20872 20874
subst 20862 20863 18653 20869 20875
* 1 3853
+ 20877 2874
= 1 20861
+ 2874 20877
+ 3248 1
+ 1 3248
= 20881 20882
spec 15 2874 5506
spec 20883 20877 20884
+ 2874 20858
+ 3248 20860
= 20887 20881
= 20860 1
* 1342 64
* 1473 16067
= 20891 1
* 1 5619
* 5 18658
= 20894 59
refl 20893
law 20896
subst 20895 5619 3853 18788 20897
* 18687 5
* 4300 1
* 5 5660
= 20900 20901
spec 86 1 5506
spec 85 1342 20903
spec 20902 5 20904
* 5621 5
* 5658 17
= 20907 6854
refl 20906
law 20909
subst 20908 5621 18687 18794 20910
= 1 20907
* 5658 1
* 1473 59
= 20913 20914
* 10653 1
* 1594 59
= 20916 20917
all 20918
spec 86 1342 5506
spec 20919 1 20920
spec 20915 5 20921
subst 20912 20906 20890 20922 20910
subst 20892 20906 20899 20911 20923
subst 20892 20899 20893 20905 20924
subst 20892 20893 20877 20898 20925
= 20860 5660
refl 20858
law 20928
subst 20927 59 64 6857 20929
subst 20889 20890 20877 20926 20930
refl 20886
law 20932
subst 20888 20858 20877 20931 20933
spec 6625 17 6626
subst 20871 786 2874 20935 20874
subst 20862 20886 20880 20934 20936
subst 20862 20880 20878 20885 20937
subst 20879 20859 20878 20938 20874
+ 2874 20853
+ 3248 20855
= 20941 20881
= 20855 1
* 64 1342
* 16067 1
* 5 70
= 20945 20946
spec 85 5 20903
spec 20947 1342 20948
* 59 1342
* 69 1473
= 20951 18785
refl 20950
law 20953
subst 20952 59 64 6857 20954
= 1 20951
* 163 1
* 127 59
= 20957 20958
all 20959
spec 86 5 5506
spec 20960 1 20961
spec 84 1342 20962
subst 20956 20950 20853 20963 20954
subst 20943 20950 20944 20955 20964
subst 20943 20944 20877 20949 20965
refl 20940
law 20967
subst 20942 20853 20877 20966 20968
+ 1 20855
= 20856 20970
refl 20854
law 20972
subst 20971 786 2874 20935 20973
subst 20857 20940 20880 20969 20974
subst 20857 20880 20878 20885 20975
subst 20857 20878 20859 20939 20976
subst 20857 20859 18653 20876 20977
+ 2733 70
= 20851 20979
= 1535 4666
imp 20981 89
all 20982
imp 20983 89
+ 4671 429
= 17 20985
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
imp 20984 20990
imp 20991 89
imp 20992 89
imp 17583 20993
imp 20994 89
imp 20995 89
imp 422 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 16041 11444
imp 21005 89
imp 21006 89
imp 422 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
= 1 4300
imp 17794 21016
imp 21015 21017
imp 16084 15336
imp 21019 89
imp 21020 89
imp 422 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
= 1 3581
imp 18988 21030
imp 21029 21031
all 21032
imp 485 9609
all 21034
all 21035
imp 21036 1231
imp 21037 89
imp 21038 89
imp 422 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
imp 2531 9609
all 21048
all 21049
imp 21050 2550
imp 21051 89
imp 21052 89
imp 422 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
= 1 4438
imp 21061 21062
imp 21047 21063
all 21064
all 21065
spec 2568 1342 5506
spec 21066 1063 21067
spec 21033 1 21068
spec 21018 142 21069
mp 15589 21070 5506
mp 21004 21071 5506
refl 20850
law 21073
subst 20980 142 18687 21072 21074
subst 20852 20854 18653 20978 21075
+ 671 2864
= 20848 21077
= 1350 4666
imp 21079 89
all 21080
imp 21081 89
+ 4671 321
= 17 21083
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 21082 21088
imp 21089 89
imp 21090 89
imp 17583 21091
imp 21092 89
imp 21093 89
imp 422 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
= 4230 11757
imp 21103 89
all 21104
imp 21105 89
+ 11762 486
= 17 21107
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
imp 21106 21112
imp 21113 89
imp 21114 89
imp 17770 21115
imp 21116 89
imp 21117 89
imp 422 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 17794 10325
imp 21126 21127
imp 18964 13161
imp 21129 89
imp 21130 89
imp 422 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 18988 119
imp 21139 21140
all 21141
imp 21036 521
imp 21143 89
imp 21144 89
imp 422 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 21153 119
imp 21047 21154
all 21155
all 21156
spec 2526 1342 5506
spec 21157 1481 21158
spec 21142 142 21159
spec 21128 17 21160
mp 21004 21161 5506
mp 21102 21162 5506
refl 20846
law 21164
subst 21078 142 17 21163 21165
subst 20849 20850 18653 21076 21166
+ 20845 3248
= 1 20848
+ 20847 1
+ 1 20847
= 21170 21171
spec 15 3248 5506
spec 21172 20845 21173
subst 21169 20846 21168 21174 21165
* 3097 1
+ 70 671
= 21176 21177
* 150 1
+ 601 59
= 21179 21180
all 21181
spec 80 5 5506
spec 21182 127 21183
spec 21178 142 21184
subst 20844 21168 20846 21175 21185
subst 20844 20846 18653 21167 21186
* 1 321
= 6921 21188
imp 17525 2786
imp 17556 16209
imp 21191 89
imp 21192 89
imp 3734 21193
imp 21194 89
imp 21195 89
imp 17532 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 17530 21210
imp 21211 89
imp 21190 21212
imp 21213 89
= 16720 1824
imp 21215 89
all 21216
imp 21217 89
= 321 0
imp 21218 21219
= 4371 1595
imp 21221 89
all 21222
imp 21223 89
= 17531 3505
* 59 1063
= 21226 17
imp 21227 89
imp 1437 21228
imp 21229 89
imp 21230 89
imp 17556 21231
imp 21232 89
imp 21233 89
imp 16764 21234
imp 21235 89
imp 21236 89
imp 21225 21237
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21224 21251
imp 21252 89
imp 21220 21253
imp 21254 89
= 4839 1789
imp 21256 89
all 21257
imp 21258 89
= 423 0
imp 21259 21260
= 3933 1558
imp 21262 89
all 21263
imp 21264 89
= 17718 4389
= 20950 17
imp 21267 89
imp 1437 21268
imp 21269 89
imp 21270 89
imp 17743 21271
imp 21272 89
imp 21273 89
imp 4885 21274
imp 21275 89
imp 21276 89
imp 21266 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21265 21291
imp 21292 89
imp 21261 21293
imp 21294 89
imp 16011 2470
imp 11078 2477
imp 21297 89
imp 21298 89
imp 4142 21299
imp 21300 89
imp 21301 89
imp 16017 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 16016 21316
imp 21317 89
imp 21296 21318
imp 21319 89
imp 17712 206
imp 17743 1931
imp 21322 89
imp 21323 89
imp 4142 21324
imp 21325 89
imp 21326 89
imp 17719 21327
imp 21328 89
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 17717 21341
imp 21342 89
imp 21321 21343
imp 21344 89
= 423 25
imp 21345 21346
imp 21320 21347
imp 21295 21348
= 429 0
imp 19003 21350
* 59 1473
= 21352 17
imp 21353 89
imp 1437 21354
imp 21355 89
imp 21356 89
imp 18937 21357
imp 21358 89
imp 21359 89
imp 14074 21360
imp 21361 89
imp 21362 89
imp 19009 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 19008 21377
imp 21378 89
imp 21351 21379
imp 21380 89
imp 18906 206
imp 18937 1931
imp 21383 89
imp 21384 89
imp 9265 21385
imp 21386 89
imp 21387 89
imp 18913 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 18911 21402
imp 21403 89
imp 21382 21404
imp 21405 89
= 429 8
imp 21406 21407
imp 18090 21408
imp 21381 21409
all 21410
imp 19047 2470
imp 19078 2477
imp 21413 89
imp 21414 89
imp 14224 21415
imp 21416 89
imp 21417 89
imp 19054 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 19052 21432
imp 21433 89
imp 21412 21434
imp 21435 89
imp 19146 206
imp 19078 1931
imp 21438 89
imp 21439 89
imp 9572 21440
imp 21441 89
imp 21442 89
imp 19152 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
imp 19151 21457
imp 21458 89
imp 21437 21459
imp 21460 89
imp 21461 2502
imp 16354 21462
imp 21436 21463
all 21464
all 21465
= 14332 319
imp 21467 89
all 21468
imp 21469 89
imp 21470 2470
= 320 4389
imp 21472 89
all 21473
imp 21474 89
= 1891 4115
imp 14377 2480
imp 21477 89
imp 21478 89
imp 21476 21479
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 21484 89
all 21485
imp 21486 89
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
imp 21475 21493
imp 21494 89
imp 21471 21495
imp 21496 89
= 9784 142
imp 21498 89
all 21499
imp 21500 89
imp 21501 1774
= 143 4105
imp 21503 89
all 21504
imp 21505 89
= 1780 3944
imp 9830 1860
imp 21508 89
imp 21509 89
imp 21507 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21506 21524
imp 21525 89
imp 21502 21526
imp 21527 89
= 9784 319
imp 21529 89
all 21530
imp 21531 89
imp 21532 206
= 320 4105
imp 21534 89
all 21535
imp 21536 89
= 1891 3944
imp 9830 1934
imp 21539 89
imp 21540 89
imp 21538 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21537 21555
imp 21556 89
imp 21533 21557
imp 21558 89
imp 21559 2502
imp 21528 21560
imp 21497 21561
all 21562
all 21563
all 21564
spec 2509 1473 5506
spec 21565 1063 21566
spec 21466 321 21567
spec 21411 5 21568
spec 21349 127 21569
mp 21255 21570 5506
mp 15575 21571 5506
mp 21214 21572 5506
refl 5421
law 21574
subst 21189 321 20841 21573 21575
subst 20840 20842 18653 21187 21576
subst 18655 5421 18653 21577 5506
intro 21578
mp 19031 5506 5506
intro 21580
intro 21581
mp 20830 5506 21582
intro 21583
dne 21584
mp 19031 21579 21585
intro 21586
mp 15589 5506 5506
intro 21588
intro 21589
mp 20830 5506 21590
intro 21591
dne 21592
mp 15589 21587 21593
intro 21594
mp 20831 5506 5506
intro 21596
intro 21597
mp 20833 5506 21598
intro 21599
dne 21600
mp 20831 21595 21601
intro 21602
mp 15575 5506 5506
intro 21604
intro 21605
mp 20833 5506 21606
intro 21607
dne 21608
mp 15575 21603 21609
intro 21610
mp 20834 21611 5506
mp 18654 5506 21612
intro 21613
gen 21614
mp 20836 5506 21615
intro 21616
dne 21617
mp 18652 5506 21618
intro 21619
gen 21620
mp 20839 5506 21621
intro 21622
dne 21623
intro 21624
mp 19174 5506 5506
intro 21626
intro 21627
mp 20820 5506 21628
intro 21629
dne 21630
mp 19174 21625 21631
intro 21632
mp 13211 5506 5506
intro 21634
intro 21635
mp 20820 5506 21636
intro 21637
dne 21638
mp 13211 21633 21639
intro 21640
mp 20821 5506 5506
intro 21642
intro 21643
mp 20823 5506 21644
intro 21645
dne 21646
mp 20821 21641 21647
intro 21648
mp 20819 5506 5506
intro 21650
intro 21651
mp 20823 5506 21652
intro 21653
dne 21654
mp 20819 21649 21655
intro 21656
mp 20824 21657 5506
mp 18050 5506 21658
intro 21659
gen 21660
mp 20826 5506 21661
intro 21662
dne 21663
mp 18048 5506 21664
intro 21665
gen 21666
mp 20829 5506 21667
intro 21668
dne 21669
intro 21670
mp 4752 5506 16454
intro 21672
dne 21673
mp 4750 21671 21674
intro 21675
mp 4749 5506 5506
intro 21677
intro 21678
mp 4752 5506 21679
intro 21680
dne 21681
mp 4749 21676 21682
intro 21683
mp 4753 5506 5506
intro 21685
intro 21686
mp 4755 5506 21687
intro 21688
dne 21689
mp 4753 21684 21690
intro 21691
mp 4715 5506 5506
intro 21693
intro 21694
mp 4755 5506 21695
intro 21696
dne 21697
mp 4715 21692 21698
intro 21699
mp 4756 21700 5506
mp 17507 5506 21701
intro 21702
gen 21703
mp 4758 5506 21704
intro 21705
dne 21706
mp 17505 5506 21707
intro 21708
gen 21709
mp 4761 5506 21710
intro 21711
dne 21712
intro 21713
intro 21714
intro 21715
gen 21716
gen 21717
gen 21718
gen 21719
gen 21720
gen 21721
mp 4817 20788 21722
intro 21723
imp 1708 15130
imp 21725 89
imp 21726 89
imp 3484 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
= 1535 0
imp 21736 89
all 21737
imp 21738 89
imp 21739 1774
= 2 429
imp 21741 89
all 21742
imp 21743 89
= 1671 1342
imp 1585 4520
imp 21746 89
imp 21747 89
imp 21745 21748
imp 21749 89
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21744 21762
imp 21763 89
imp 21740 21764
imp 21765 89
imp 712 3868
all 21767
all 21768
imp 21769 1205
imp 21770 89
imp 21771 89
imp 422 21772
imp 21773 89
imp 21774 89
all 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21780 3625
imp 21781 89
imp 21782 89
imp 21766 21783
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 4354
imp 21792 89
imp 21793 89
imp 21735 21794
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 1708 16864
imp 21802 89
imp 21803 89
imp 3484 21804
imp 21805 89
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
= 4230 0
imp 21813 89
all 21814
imp 21815 89
imp 21816 1774
= 2 486
imp 21818 89
all 21819
imp 21820 89
= 1671 1473
imp 4275 4520
imp 21823 89
imp 21824 89
imp 21822 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 21821 21839
imp 21840 89
imp 21817 21841
imp 21842 89
imp 712 4315
all 21844
all 21845
imp 21846 1205
imp 21847 89
imp 21848 89
imp 422 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
all 21855
imp 21856 89
imp 21857 3625
imp 21858 89
imp 21859 89
imp 21843 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 21868 4354
imp 21869 89
imp 21870 89
imp 21812 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 11610 21879
imp 4076 3807
all 21881
imp 21882 89
imp 469 21883
imp 21884 89
imp 21885 89
imp 3484 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 4094 9382
all 21895
imp 21896 89
imp 1312 21897
imp 21898 89
imp 21899 89
imp 3484 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
= 3485 423
imp 21909 89
all 21910
imp 21911 89
imp 21912 1774
= 1542 1063
imp 21914 89
all 21915
imp 21916 89
= 1547 1594
imp 3532 4278
imp 21919 89
imp 21920 89
imp 21918 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21917 21935
imp 21936 89
imp 21913 21937
imp 21938 89
imp 1346 3596
all 21940
all 21941
imp 21942 4331
imp 21943 89
imp 21944 89
imp 422 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 3625
imp 21954 89
imp 21955 89
imp 21939 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
imp 21964 4354
imp 21965 89
imp 21966 89
imp 21908 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 21894 21975
all 21976
imp 4076 13052
all 21978
imp 21979 89
imp 469 21980
imp 21981 89
imp 21982 89
imp 3484 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 9593 4196
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 21999 3655
imp 22000 89
imp 22001 89
imp 386 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 4094 22010
all 22011
imp 22012 89
imp 1312 22013
imp 22014 89
imp 22015 89
imp 3484 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
imp 11915 4345
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
imp 22032 4354
imp 22033 89
imp 22034 89
imp 22024 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
imp 21991 22043
all 22044
all 22045
spec 4369 17 5506
spec 22046 5 22047
spec 21977 0 22048
spec 21880 1 22049
mp 4603 22050 5506
= 5 51
= 17 51
+ 0 5
= 22054 1
= 22054 2
imp 21868 578
= 3485 0
imp 22058 89
all 22059
imp 22060 89
imp 22061 1774
= 2 1063
imp 22063 89
all 22064
imp 22065 89
= 1671 1594
imp 3532 4520
imp 22068 89
imp 22069 89
imp 22067 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
all 22082
imp 22083 89
imp 22066 22084
imp 22085 89
imp 22062 22086
imp 22087 89
imp 22088 4558
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
imp 22096 578
all 22097
spec 4569 142 5506
spec 22098 127 22099
spec 22057 1 22100
mp 21791 22101 5506
refl 2
law 22103
subst 22056 1 51 22102 22104
subst 22055 5864 51 5865 22105
spec 16876 5 16913
mp 21735 22107 5506
subst 13708 5 0 22108 13922
subst 13647 2 51 22106 22109
subst 13646 8 51 22110 5506
intro 22111
mp 21792 5506 11283
intro 22113
dne 22114
mp 2502 22112 22115
intro 22116
mp 21791 5506 5506
intro 22118
intro 22119
mp 21792 5506 22120
intro 22121
dne 22122
mp 21791 22117 22123
intro 22124
mp 21793 5506 5506
intro 22126
intro 22127
mp 21795 5506 22128
intro 22129
dne 22130
mp 21793 22125 22131
intro 22132
mp 21735 5506 5506
intro 22134
intro 22135
mp 21795 5506 22136
intro 22137
dne 22138
mp 21735 22133 22139
intro 22140
mp 21796 22141 5506
mp 22053 5506 22142
intro 22143
gen 22144
mp 21798 5506 22145
intro 22146
dne 22147
mp 22052 5506 22148
intro 22149
gen 22150
mp 21801 22051 22151
intro 22152
dne 22153
intro 22154
gen 22155
gen 22156
gen 22157
mp 4607 21724 22158
intro 22159
imp 712 3337
all 22161
all 22162
imp 22163 1205
imp 22164 89
imp 22165 89
imp 422 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 22174 578
spec 2468 127 5506
spec 22175 1 22176
mp 4555 22177 5506
subst 11346 1 51 22178 11417
subst 11344 7379 51 7380 22179
imp 4511 1669
imp 1816 1729
imp 22182 89
imp 22183 89
imp 4517 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
imp 4516 22198
imp 22199 89
imp 22181 22200
imp 22201 89
= 4615 0
imp 22203 89
all 22204
imp 22205 89
imp 22206 2470
= 2 423
imp 22208 89
all 22209
imp 22210 89
= 1671 1063
imp 1720 2477
imp 22213 89
imp 22214 89
imp 5041 22215
imp 22216 89
imp 22217 89
imp 22212 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
all 22230
imp 22231 89
imp 22211 22232
imp 22233 89
imp 22207 22234
imp 22235 89
imp 22206 206
imp 1720 1931
imp 22238 89
imp 22239 89
imp 5041 22240
imp 22241 89
imp 22242 89
imp 22212 22243
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22211 22257
imp 22258 89
imp 22237 22259
imp 22260 89
imp 22261 2749
imp 22236 22262
imp 21739 206
imp 1585 22240
imp 22265 89
imp 22266 89
imp 21745 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
imp 21744 22281
imp 22282 89
imp 22264 22283
imp 22284 89
imp 22285 119
imp 21766 22286
all 22287
= 4230 127
imp 22289 89
all 22290
imp 22291 89
imp 22292 1774
= 128 486
imp 22294 89
all 22295
imp 22296 89
= 2084 1473
imp 4275 2136
imp 22299 89
imp 22300 89
imp 22298 22301
imp 22302 89
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22297 22315
imp 22316 89
imp 22293 22317
imp 22318 89
imp 22292 206
imp 4275 2161
imp 22321 89
imp 22322 89
imp 22298 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22297 22337
imp 22338 89
imp 22320 22339
imp 22340 89
imp 22341 119
imp 22319 22342
all 22343
all 22344
spec 2187 142 5506
spec 22345 0 22346
spec 22288 5 22347
spec 22263 51 22348
mp 4541 22349 5506
spec 1750 142 5506
mp 22202 22350 22351
subst 11420 5 51 22352 7390
subst 11343 55 51 22180 22353
subst 13646 59 51 22354 5506
intro 22355
mp 4556 5506 12492
intro 22357
dne 22358
mp 3624 22356 22359
intro 22360
mp 4555 5506 5506
intro 22362
intro 22363
mp 4556 5506 22364
intro 22365
dne 22366
mp 4555 22361 22367
intro 22368
mp 4557 5506 5506
intro 22370
intro 22371
mp 4559 5506 22372
intro 22373
dne 22374
mp 4557 22369 22375
intro 22376
mp 4541 5506 5506
intro 22378
intro 22379
mp 4559 5506 22380
intro 22381
dne 22382
mp 4541 22377 22383
intro 22384
mp 4560 22385 5506
mp 22053 5506 22386
intro 22387
gen 22388
mp 4562 5506 22389
intro 22390
dne 22391
mp 22052 5506 22392
intro 22393
gen 22394
mp 4565 5506 22395
intro 22396
dne 22397
intro 22398
gen 22399
gen 22400
gen 22401
mp 4570 22160 22402
intro 22403
s 7415
= 320 22405
imp 22406 89
all 22407
imp 22408 89
* 1 22405
+ 22410 142
= 127 22411
imp 22412 89
all 22413
imp 22414 89
imp 22415 89
imp 22409 22416
imp 22417 89
= 7 22405
imp 22419 89
all 22420
imp 22421 89
+ 22410 5
= 127 22423
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
imp 22422 22428
imp 22429 89
imp 22430 13646
imp 22418 22431
s 7724
= 184 22433
imp 22434 89
all 22435
imp 22436 89
* 1 22433
+ 22438 17
= 142 22439
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 22437 22444
imp 22445 89
= 7 22433
imp 22447 89
all 22448
imp 22449 89
+ 22438 5
= 142 22451
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22450 22456
imp 22457 89
imp 22458 119
imp 22446 22459
all 22460
= 423 379
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
imp 377 22466
imp 22467 89
= 423 391
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 390 22473
imp 22474 89
imp 22475 119
imp 22468 22476
all 22477
all 22478
all 22479
spec 404 5 5506
spec 22480 1 22481
spec 402 0 22482
spec 22461 17 22483
spec 22432 0 22484
mp 1204 22485 5506
mp 3484 22486 5506
intro 22487
mp 4491 5506 5506
intro 22489
intro 22490
mp 4493 5506 22491
intro 22492
dne 22493
mp 4491 22488 22494
intro 22495
mp 1204 5506 5506
intro 22497
intro 22498
mp 4493 5506 22499
intro 22500
dne 22501
mp 1204 22496 22502
intro 22503
mp 4494 5506 5506
intro 22505
intro 22506
mp 4496 5506 22507
intro 22508
dne 22509
mp 4494 22504 22510
intro 22511
mp 3484 5506 5506
intro 22513
intro 22514
mp 4496 5506 22515
intro 22516
dne 22517
mp 3484 22512 22518
intro 22519
mp 4497 22520 5506
mp 2470 5506 22521
intro 22522
gen 22523
mp 4499 5506 22524
intro 22525
dne 22526
mp 1774 5506 22527
intro 22528
gen 22529
mp 4502 5506 22530
intro 22531
dne 22532
intro 22533
gen 22534
gen 22535
gen 22536
mp 4507 22404 22537
intro 22538
imp 15275 89
imp 15396 15483
imp 22541 89
imp 22542 89
imp 15312 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
* 424 127
s 22552
= 184 22553
imp 22554 89
all 22555
imp 22556 89
* 1 22553
+ 22558 17
= 142 22559
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
imp 22557 22564
imp 22565 89
* 4818 127
s 22567
= 3638 22568
imp 22569 89
all 22570
imp 22571 89
* 1 22568
+ 22573 18
= 142 22574
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
imp 22572 22579
imp 22580 89
imp 22581 89
imp 15396 22582
imp 22583 89
imp 22584 89
imp 22566 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
all 22591
= 320 319
imp 22593 89
all 22594
imp 22595 89
spec 4077 127 5506
spec 107 258 5506
mp 22596 22597 22598
imp 15481 17620
imp 22600 89
imp 22601 89
imp 15425 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 15600 18103
imp 22611 89
imp 22612 89
imp 15544 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
imp 1496 15414
imp 22622 89
imp 22623 89
imp 3484 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
all 22630
imp 22631 89
= 321 25
imp 22633 89
imp 15481 22634
imp 22635 89
imp 22636 89
imp 22632 22637
imp 22638 89
imp 22639 89
all 22640
imp 22641 89
spec 22619 5 5506
spec 22640 1 5506
= 321 3477
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
imp 3476 22649
imp 22650 89
= 321 3604
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
imp 3603 22656
imp 22657 89
= 486 379
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
imp 377 22663
imp 22664 89
= 486 3647
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 3645 22670
imp 22671 89
imp 22672 89
imp 9371 22673
imp 22674 89
imp 22675 89
imp 22665 22676
imp 22677 89
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 10754 22684
all 22685
imp 22686 89
imp 22658 22687
imp 22688 89
imp 22689 89
imp 22651 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
spec 15310 127 5506
= 246 22433
imp 22697 89
all 22698
imp 22699 89
+ 22438 0
= 142 22701
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
imp 22700 22706
imp 22707 89
* 258 423
s 22709
= 184 22710
imp 22711 89
all 22712
imp 22713 89
* 1 22710
+ 22715 17
= 429 22716
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 22714 22721
imp 22722 89
* 3639 423
s 22724
= 3638 22725
imp 22726 89
all 22727
imp 22728 89
* 1 22725
+ 22730 18
= 429 22731
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
imp 22729 22736
imp 22737 89
imp 22738 89
imp 4204 22739
imp 22740 89
imp 22741 89
imp 22723 22742
imp 22743 89
imp 22744 89
all 22745
imp 22746 89
imp 22747 89
all 22748
imp 22749 89
imp 4094 22750
all 22751
imp 22752 89
imp 22566 22753
imp 22754 89
imp 22755 89
imp 22708 22756
imp 22757 89
spec 22693 17 5506
mp 22708 5506 5506
mp 22566 5506 5506
* 258 429
s 22762
= 184 22763
imp 22764 89
all 22765
imp 22766 89
* 1 22763
+ 22768 17
= 486 22769
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
imp 22767 22774
imp 22775 89
* 3639 429
s 22777
= 3638 22778
imp 22779 89
all 22780
imp 22781 89
* 1 22778
+ 22783 18
= 486 22784
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
imp 22782 22789
imp 22790 89
imp 22791 89
imp 9371 22792
imp 22793 89
imp 22794 89
imp 22776 22795
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 9185 22803
spec 22804 1 5506
= 6125 1386
imp 22806 89
all 22807
imp 22808 89
= 6148 5
imp 22810 89
all 22811
imp 22812 89
imp 22813 201
imp 1294 22814
= 453 5
imp 22816 89
all 22817
imp 22818 89
imp 123 22819
imp 2044 22820
all 22821
spec 140 208 5506
spec 22822 423 22823
spec 22815 424 22824
mp 4094 22825 5506
spec 117 423 5506
mp 22809 22826 22827
mp 4837 22805 22828
intro 22829
gen 22830
mp 22752 22761 22831
intro 22832
mp 22755 22760 22833
intro 22834
mp 22758 22759 22835
intro 22836
mp 22695 22696 22837
intro 22838
mp 15312 5506 22839
mp 15396 5506 5506
= 1350 22568
imp 22842 89
all 22843
imp 22844 89
+ 22573 321
= 142 22846
imp 22847 89
all 22848
imp 22849 89
imp 22850 89
imp 22845 22851
imp 22852 89
* 9166 142
s 22854
= 4615 22855
imp 22856 89
all 22857
imp 22858 89
* 1 22855
+ 22860 423
= 321 22861
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
imp 22859 22866
imp 22867 89
= 7 22855
imp 22869 89
all 22870
imp 22871 89
+ 22860 5
= 321 22873
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 22872 22878
imp 22879 89
imp 22880 10325
imp 22868 22881
* 4608 321
s 22883
= 184 22884
imp 22885 89
all 22886
imp 22887 89
* 1 22884
+ 22889 17
= 423 22890
imp 22891 89
all 22892
imp 22893 89
imp 22894 89
imp 22888 22895
imp 22896 89
= 7 22884
imp 22898 89
all 22899
imp 22900 89
+ 22889 5
= 423 22902
imp 22903 89
all 22904
imp 22905 89
imp 22906 89
imp 22901 22907
imp 22908 89
imp 22909 119
imp 22897 22910
all 22911
= 7 22710
imp 22913 89
all 22914
imp 22915 89
+ 22715 5
= 429 22917
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
imp 22916 22922
imp 22923 89
imp 22924 119
imp 22723 22925
all 22926
all 22927
= 486 391
imp 22929 89
all 22930
imp 22931 89
imp 22932 89
imp 390 22933
imp 22934 89
imp 22935 119
imp 22665 22936
all 22937
all 22938
all 22939
spec 404 127 5506
spec 22940 17 22941
spec 22928 322 22942
spec 22912 142 22943
spec 22882 8 22944
mp 22853 22945 5506
mp 22581 22946 5506
mp 15482 22841 22947
intro 22948
mp 22542 22840 22949
intro 22950
mp 22545 22644 22951
intro 22952
mp 22642 22643 22953
intro 22954
intro 22955
mp 22581 5506 5506
intro 22957
intro 22958
mp 22583 5506 22959
intro 22960
dne 22961
mp 22581 22956 22962
intro 22963
intro 22841
intro 22965
mp 22583 5506 22966
intro 22967
dne 22968
mp 15396 22964 22969
intro 22970
mp 22584 5506 5506
intro 22972
intro 22973
mp 22586 5506 22974
intro 22975
dne 22976
mp 22584 22971 22977
intro 22978
intro 22761
intro 22980
mp 22586 5506 22981
intro 22982
dne 22983
mp 22566 22979 22984
intro 22985
mp 22587 22986 5506
mp 22621 5506 22987
intro 22988
gen 22989
mp 22589 5506 22990
intro 22991
dne 22992
mp 22610 5506 22993
intro 22994
gen 22995
mp 22592 22599 22996
intro 22997
dne 22998
intro 22999
mp 4078 5506 5506
intro 23001
intro 23002
mp 4080 5506 23003
intro 23004
dne 23005
mp 4078 23000 23006
intro 23007
mp 469 5506 5506
intro 23009
intro 23010
mp 4080 5506 23011
intro 23012
dne 23013
mp 469 23008 23014
intro 23015
mp 4081 5506 5506
intro 23017
intro 23018
mp 4083 5506 23019
intro 23020
dne 23021
mp 4081 23016 23022
intro 23023
mp 4083 5506 22515
intro 23025
dne 23026
mp 3484 23024 23027
intro 23028
mp 4084 23029 5506
mp 22551 5506 23030
intro 23031
gen 23032
mp 4086 5506 23033
intro 23034
dne 23035
mp 22540 5506 23036
intro 23037
gen 23038
mp 4089 5506 23039
intro 23040
dne 23041
intro 23042
gen 23043
gen 23044
gen 23045
gen 23046
mp 4370 22539 23047
intro 23048
imp 4090 89
all 23050
imp 23051 89
imp 4069 23052
all 23053
imp 4503 89
all 23055
imp 23056 89
ind 4069
spec 23055 0 5506
imp 4437 3628
imp 23060 89
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 3655
imp 23068 89
imp 23069 89
imp 386 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 1668 23078
all 23079
imp 23080 89
imp 3484 23081
imp 23082 89
imp 23083 89
imp 3484 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
spec 3681 5 5506
spec 23092 1 23093
mp 3680 23059 23094
intro 23095
mp 23057 23058 23096
imp 15091 89
all 23098
imp 23099 89
imp 3893 89
all 23101
= 1350 127
imp 23103 89
all 23104
imp 23105 89
imp 23106 206
= 128 321
imp 23108 89
all 23109
imp 23110 89
= 2084 486
imp 1816 2161
imp 23113 89
imp 23114 89
imp 23112 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23111 23129
imp 23130 89
imp 23107 23131
imp 23132 89
imp 23133 89
all 23134
imp 12146 206
= 25 423
imp 23137 89
all 23138
imp 23139 89
= 1471 1063
imp 5041 2048
imp 23142 89
imp 23143 89
imp 23141 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 23140 23158
imp 23159 89
imp 23136 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
spec 2354 127 5506
spec 23165 5 23166
imp 4353 89
all 23168
imp 23169 89
imp 3445 89
all 23171
imp 5707 89
all 23173
imp 23174 89
spec 2435 127 5506
spec 23175 17 23176
imp 15263 89
all 23178
imp 23179 89
= 786 59
imp 23181 89
imp 4342 23182
imp 23183 89
imp 23184 89
imp 4299 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
spec 23178 59 5506
imp 3825 2470
imp 3556 2477
imp 23196 89
imp 23197 89
imp 1585 23198
imp 23199 89
imp 23200 89
imp 3831 23201
imp 23202 89
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 3830 23215
imp 23216 89
imp 23195 23217
imp 23218 89
= 69 70
imp 23220 89
imp 3882 23221
imp 23222 89
imp 23223 89
imp 23219 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
spec 23191 5 5506
= 59 59
imp 23231 89
imp 3445 23232
imp 23233 89
imp 23234 89
imp 5062 23235
imp 23236 89
spec 23227 1 5506
mp 23231 12498 7390
intro 23239
mp 23234 12514 23240
intro 23241
mp 23237 23238 23242
intro 23243
mp 23229 23230 23244
intro 23245
mp 23193 23194 23246
intro 23247
mp 23180 5506 23248
intro 23249
gen 23250
mp 23172 23177 23251
intro 23252
dne 23253
mp 23170 5506 23254
intro 23255
gen 23256
mp 23135 23167 23257
intro 23258
dne 23259
imp 15298 89
all 23261
imp 23262 89
spec 23261 8 5506
= 1350 1299
imp 23265 89
all 23266
imp 23267 89
+ 1304 321
= 17 23269
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
imp 23268 23274
imp 23275 89
imp 23276 4218
imp 23277 89
imp 23278 89
imp 3484 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
s 1471
+ 23288 1
= 23289 4820
imp 23290 89
all 23291
imp 23292 89
+ 4825 1471
= 17 23294
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
imp 23293 23299
imp 23300 89
imp 23301 4954
imp 23302 89
imp 23303 89
imp 3484 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 4353 23312
imp 23287 23313
= 3895 9168
imp 23315 89
all 23316
imp 23317 89
+ 9173 1340
= 17 23319
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 23318 23324
imp 23325 89
imp 23326 11726
imp 23327 89
imp 23328 89
imp 3484 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 15263 23337
imp 15204 23338
all 23339
imp 3686 9645
all 23341
imp 23342 89
imp 1230 23343
imp 23344 89
imp 23345 89
imp 3484 23346
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 3911 9645
all 23355
imp 23356 89
imp 3907 23357
imp 23358 89
imp 23359 89
imp 3484 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
all 23366
imp 23367 89
imp 4478 23368
imp 23354 23369
all 23370
all 23371
imp 9851 3788
imp 23373 89
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 3655
imp 23381 89
imp 23382 89
imp 386 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 3686 23391
all 23392
imp 23393 89
imp 1230 23394
imp 23395 89
imp 23396 89
imp 3484 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 4000 3885
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
all 23411
imp 23412 89
imp 3911 23391
all 23414
imp 23415 89
imp 3907 23416
imp 23417 89
imp 23418 89
imp 3484 23419
imp 23420 89
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 23413 23427
imp 23405 23428
all 23429
all 23430
all 23431
spec 3931 142 5506
spec 23432 127 23433
spec 23372 17 23434
spec 23340 5 23435
spec 23314 1 23436
mp 3821 23437 5506
mp 3893 23438 5506
mp 3925 23264 23439
intro 23440
mp 23263 5506 23441
intro 23442
gen 23443
mp 23102 23260 23444
intro 23445
dne 23446
mp 23100 5506 23447
intro 23448
gen 23449
mp 4068 5506 23450
intro 23451
dne 23452
intro 23453
gen 23454
mp 23054 23097 23455
gen 23456
gen 23457
mp 4072 23049 23458
intro 23459
+ 5349 1
= 23461 4820
imp 23462 89
all 23463
imp 23464 89
+ 4825 1999
= 17 23466
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
imp 23465 23471
imp 23472 89
imp 23473 4954
imp 23474 89
imp 23475 89
imp 3484 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
+ 7084 1
= 23485 9168
imp 23486 89
all 23487
imp 23488 89
+ 9173 7083
= 17 23490
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
imp 23489 23495
imp 23496 89
imp 23497 11726
imp 23498 89
imp 23499 89
imp 3484 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
= 7 814
imp 23509 89
all 23510
imp 23511 89
* 1 814
+ 23513 5
= 423 23514
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
imp 23512 23519
imp 23520 89
imp 23521 300
imp 13497 23522
all 23523
all 23524
imp 23525 89
imp 23497 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 944 300
imp 4719 23534
all 23535
all 23536
imp 23537 89
imp 4737 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
= 1063 1032
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
imp 1030 23551
imp 23552 89
imp 23553 300
imp 1024 23554
all 23555
all 23556
imp 23557 89
imp 1020 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
all 23564
imp 23565 89
all 23566
all 23567
spec 1055 5 5506
spec 23568 1 23569
spec 1053 319 23570
spec 23546 2956 23571
+ 7125 1
= 23573 4724
imp 23574 89
all 23575
imp 23576 89
+ 4729 5341
= 17 23578
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
imp 23577 23583
imp 23584 89
imp 23585 15519
imp 23586 89
imp 23587 89
imp 3484 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
+ 7821 1
= 23597 2236
imp 23598 89
all 23599
imp 23600 89
+ 2241 7075
= 17 23602
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
imp 23601 23607
imp 23608 89
imp 10437 9903
all 23610
imp 23611 89
imp 23609 23612
imp 23613 89
imp 23614 89
imp 3484 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
= 127 3477
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
imp 3476 23628
imp 23629 89
= 127 23578
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
imp 23577 23635
imp 23636 89
= 423 3647
imp 23638 89
all 23639
imp 23640 89
imp 23641 89
imp 3645 23642
imp 23643 89
imp 23644 89
imp 9634 23645
imp 23646 89
imp 23647 89
imp 22468 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 9508 23656
all 23657
imp 23658 89
imp 23637 23659
imp 23660 89
imp 23661 89
imp 23630 23662
imp 23663 89
imp 23664 89
all 23665
imp 23666 89
spec 23621 5 5506
spec 23665 1 5506
= 246 1386
imp 23670 89
all 23671
imp 23672 89
= 246 1351
imp 23674 89
all 23675
imp 23676 89
* 51 142
s 23678
= 7 23679
imp 23680 89
all 23681
imp 23682 89
* 1 23679
+ 23684 5
= 321 23685
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
imp 23683 23690
imp 23691 89
imp 23692 22430
imp 23677 23693
spec 23524 0 5506
spec 23694 0 23695
spec 256 423 5506
mp 23673 23696 23697
mp 22708 23698 5506
mp 3484 5506 23699
mp 23497 5506 5506
imp 5556 89
imp 9371 22739
imp 23703 89
imp 23704 89
imp 22723 23705
imp 23706 89
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
all 23711
imp 9634 22792
imp 23713 89
imp 23714 89
imp 22776 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 10758 23723
spec 23724 1 5506
mp 10754 23725 5506
* 319 321
s 23727
= 184 23728
imp 23729 89
all 23730
imp 23731 89
* 1 23728
+ 23733 17
= 423 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23732 23739
imp 23740 89
imp 1346 9609
all 23742
all 23743
imp 23744 4331
imp 23745 89
imp 23746 89
imp 422 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
all 23753
imp 23754 89
imp 23755 3625
imp 23756 89
imp 23757 89
imp 18019 23758
imp 23759 89
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
* 454 321
s 23767
= 3638 23768
imp 23769 89
all 23770
imp 23771 89
* 1 23768
+ 23773 18
= 423 23774
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 23772 23779
imp 23780 89
imp 23781 89
imp 23766 23782
imp 23783 89
imp 23784 89
imp 23741 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
* 322 423
s 23794
= 184 23795
imp 23796 89
all 23797
imp 23798 89
* 1 23795
+ 23800 17
= 429 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23799 23806
imp 23807 89
= 9784 429
imp 23809 89
all 23810
imp 23811 89
imp 23812 1774
= 6125 4105
imp 23814 89
all 23815
imp 23816 89
= 11430 3944
imp 9830 15217
imp 23819 89
imp 23820 89
imp 23818 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 23817 23835
imp 23836 89
imp 23813 23837
imp 23838 89
imp 1477 9867
all 23840
all 23841
imp 23842 8942
imp 23843 89
imp 23844 89
imp 422 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
imp 23853 3625
imp 23854 89
imp 23855 89
imp 23839 23856
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
* 1956 423
s 23865
= 3638 23866
imp 23867 89
all 23868
imp 23869 89
* 1 23866
+ 23871 18
= 429 23872
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
imp 23870 23877
imp 23878 89
imp 23879 89
imp 23864 23880
imp 23881 89
imp 23882 89
imp 23808 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
= 453 23728
imp 23892 89
all 23893
imp 23894 89
+ 23733 127
= 423 23896
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
imp 23895 23901
imp 23902 89
s 150
+ 23904 1
= 23905 23768
imp 23906 89
all 23907
imp 23908 89
+ 23773 150
= 423 23910
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
imp 23909 23915
imp 23916 89
imp 23917 89
imp 23766 23918
imp 23919 89
imp 23920 89
imp 23903 23921
imp 23922 89
imp 23923 89
all 23924
imp 23925 89
spec 23889 5 5506
spec 23924 1 5506
= 453 1824
imp 23929 89
all 23930
imp 23931 89
= 320 1789
imp 23933 89
all 23934
imp 23935 89
* 319 429
s 23937
= 7 23938
imp 23939 89
all 23940
imp 23941 89
* 1 23938
+ 23943 5
= 486 23944
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
imp 23942 23949
imp 23950 89
= 7 23728
imp 23952 89
all 23953
imp 23954 89
+ 23733 5
= 423 23956
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
imp 23955 23961
imp 23962 89
imp 23951 23963
imp 23936 23964
imp 1896 1073
all 23966
spec 23967 17 5506
spec 23965 5 23968
mp 23932 23969 5506
mp 22723 23970 5506
mp 386 5506 23971
mp 9371 5506 5506
+ 3639 1
= 23974 1824
imp 23975 89
all 23976
imp 23977 89
= 2286 1789
imp 23979 89
all 23980
imp 23981 89
* 454 429
s 23983
= 7 23984
imp 23985 89
all 23986
imp 23987 89
* 1 23984
+ 23989 5
= 486 23990
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
imp 23988 23995
imp 23996 89
= 7 23768
imp 23998 89
all 23999
imp 24000 89
+ 23773 5
= 423 24002
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 24001 24007
imp 24008 89
imp 23997 24009
imp 23982 24010
spec 23967 183 5506
spec 24011 8 24012
= 453 1342
imp 24014 89
all 24015
imp 24016 89
= 320 5
imp 24018 89
all 24019
imp 24020 89
= 2286 6
imp 24022 89
all 24023
imp 24024 89
imp 24021 24025
spec 190 183 5506
spec 24026 1063 24027
mp 24017 24028 5506
mp 23978 24013 24029
mp 22738 24030 5506
mp 3654 23973 24031
intro 24032
mp 9373 23972 24033
intro 24034
mp 9376 23928 24035
intro 24036
mp 23926 23927 24037
intro 24038
intro 24039
mp 22738 5506 5506
intro 24041
intro 24042
mp 23703 5506 24043
intro 24044
dne 24045
mp 22738 24040 24046
intro 24047
intro 23973
intro 24049
mp 23703 5506 24050
intro 24051
dne 24052
mp 9371 24048 24053
intro 24054
mp 23704 5506 5506
intro 24056
intro 24057
mp 23706 5506 24058
intro 24059
dne 24060
mp 23704 24055 24061
intro 24062
mp 22723 5506 5506
intro 24064
intro 24065
mp 23706 5506 24066
intro 24067
dne 24068
mp 22723 24063 24069
intro 24070
mp 23707 24071 5506
mp 23891 5506 24072
intro 24073
gen 24074
mp 23709 5506 24075
intro 24076
dne 24077
mp 23793 5506 24078
intro 24079
gen 24080
mp 23712 23726 24081
intro 24082
dne 24083
intro 24084
= 8 486
imp 24086 89
all 24087
imp 24088 89
spec 225 1 5506
spec 224 429 24090
spec 757 1 5506
spec 756 429 24092
mp 9185 24093 5506
mp 24089 24091 24094
mp 23702 24095 5506
mp 10754 24085 24096
mp 9382 5506 24097
intro 24098
= 184 817
imp 24100 89
all 24101
imp 24102 89
* 1 817
+ 24104 17
= 423 24105
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
imp 24103 24110
imp 24111 89
* 3639 321
s 24113
= 3638 24114
imp 24115 89
all 24116
imp 24117 89
* 1 24114
+ 24119 18
= 423 24120
imp 24121 89
all 24122
imp 24123 89
imp 24124 89
imp 24118 24125
imp 24126 89
imp 24127 89
imp 9634 24128
imp 24129 89
imp 24130 89
imp 24112 24131
imp 24132 89
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
subst 586 1 429 5506 6613
* 1481 127
s 24141
= 4230 24142
imp 24143 89
all 24144
imp 24145 89
* 1 24142
+ 24147 486
= 142 24148
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
imp 24146 24153
imp 24154 89
imp 16052 3625
imp 24156 89
imp 24157 89
imp 16038 24158
imp 24159 89
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
+ 486 5
s 24167
+ 24168 1
* 2234 127
s 24170
= 24169 24171
imp 24172 89
all 24173
imp 24174 89
* 1 24171
+ 24176 24167
= 142 24177
imp 24178 89
all 24179
imp 24180 89
imp 24181 89
imp 24175 24182
imp 24183 89
imp 24184 89
imp 24166 24185
imp 24186 89
imp 24187 89
imp 24155 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
* 1824 142
s 24194
= 184 24195
imp 24196 89
all 24197
imp 24198 89
* 1 24195
+ 24200 17
= 321 24201
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
imp 24199 24206
imp 24207 89
* 1900 142
s 24209
= 3638 24210
imp 24211 89
all 24212
imp 24213 89
* 1 24210
+ 24215 18
= 321 24216
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
imp 24214 24221
imp 24222 89
imp 24223 89
imp 18101 24224
imp 24225 89
imp 24226 89
imp 24208 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
spec 24233 423 5506
* 1351 17
s 24235
= 1535 24236
imp 24237 89
all 24238
imp 24239 89
* 1 24236
+ 24241 429
= 127 24242
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
imp 24240 24247
imp 24248 89
imp 15589 19131
imp 24250 89
imp 24251 89
imp 15575 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
* 4608 17
s 24261
= 23573 24262
imp 24263 89
all 24264
imp 24265 89
* 1 24262
+ 24267 5341
= 127 24268
imp 24269 89
all 24270
imp 24271 89
imp 24272 89
imp 24266 24273
imp 24274 89
imp 24275 89
imp 24260 24276
imp 24277 89
imp 24278 89
imp 24249 24279
imp 24280 89
spec 24191 321 5506
* 1351 142
s 24283
= 1535 24284
imp 24285 89
all 24286
imp 24287 89
* 1 24284
+ 24289 429
= 321 24290
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
imp 24288 24295
imp 24296 89
* 1481 321
s 24298
= 7 24299
imp 24300 89
all 24301
imp 24302 89
* 1 24299
+ 24304 5
= 423 24305
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
imp 24303 24310
imp 24311 89
= 7 24142
imp 24313 89
all 24314
imp 24315 89
+ 24147 5
= 142 24317
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
imp 24316 24322
imp 24323 89
imp 24312 24324
imp 13303 24325
imp 944 1087
imp 4719 24327
all 24328
spec 24329 429 5506
spec 24326 423 24330
spec 107 1386 5506
mp 13141 24331 24332
mp 24297 24333 5506
mp 24249 5506 24334
mp 24260 5506 5506
mp 24275 24336 5506
intro 24337
mp 24278 24335 24338
intro 24339
mp 24281 24282 24340
intro 24341
mp 24193 24234 24342
intro 24343
subst 24139 429 1 24140 24344
mp 9382 5506 24345
intro 24346
mp 23702 24099 24347
intro 24348
dne 24349
intro 24350
gen 24351
mp 11725 23701 24352
intro 24353
mp 23499 23700 24354
intro 24355
mp 23502 23669 24356
intro 24357
mp 23667 23668 24358
intro 24359
intro 24360
mp 23525 5506 5506
intro 24362
intro 24363
mp 23527 5506 24364
intro 24365
dne 24366
mp 23525 24361 24367
intro 24368
intro 23701
intro 24370
mp 23527 5506 24371
intro 24372
dne 24373
mp 23497 24369 24374
intro 24375
mp 23528 24376 5506
mp 23623 5506 24377
intro 24378
gen 24379
mp 23530 5506 24380
intro 24381
dne 24382
mp 23596 5506 24383
intro 24384
gen 24385
mp 23533 23572 24386
intro 24387
dne 24388
intro 24389
mp 3809 5506 5506
intro 24391
intro 24392
mp 3811 5506 24393
intro 24394
dne 24395
mp 3809 24390 24396
intro 24397
mp 1230 5506 5506
intro 24399
intro 24400
mp 3811 5506 24401
intro 24402
dne 24403
mp 1230 24398 24404
intro 24405
mp 3812 5506 5506
intro 24407
intro 24408
mp 3814 5506 24409
intro 24410
dne 24411
mp 3812 24406 24412
intro 24413
mp 3814 5506 22515
intro 24415
dne 24416
mp 3484 24414 24417
intro 24418
mp 3815 24419 5506
mp 23508 5506 24420
intro 24421
gen 24422
mp 3817 5506 24423
intro 24424
dne 24425
mp 23484 5506 24426
intro 24427
gen 24428
mp 3820 5506 24429
intro 24430
dne 24431
intro 24432
intro 24433
gen 24434
gen 24435
gen 24436
gen 24437
gen 24438
mp 3932 23460 24439
intro 24440
= 0 3477
imp 24442 89
all 24443
imp 24444 89
imp 24445 89
imp 3476 24446
imp 24447 89
= 0 379
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
imp 377 24453
imp 24454 89
= 4230 321
imp 24456 89
all 24457
imp 24458 89
imp 24459 1774
= 2951 486
imp 24461 89
all 24462
imp 24463 89
= 3495 1473
imp 4275 3559
imp 24466 89
imp 24467 89
imp 24465 24468
imp 24469 89
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 24464 24482
imp 24483 89
imp 24460 24484
imp 24485 89
imp 7612 3625
imp 24487 89
imp 24488 89
imp 24486 24489
imp 24490 89
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
all 24495
imp 24496 89
= 0 3647
imp 24498 89
all 24499
imp 24500 89
imp 24501 89
imp 3645 24502
imp 24503 89
imp 24504 89
imp 24497 24505
imp 24506 89
imp 24507 89
imp 24455 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
imp 1668 24516
all 24517
imp 24518 89
imp 24448 24519
imp 24520 89
imp 24521 89
imp 24448 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
spec 3678 0 5506
* 51 0
s 24529
= 246 24530
imp 24531 89
all 24532
imp 24533 89
* 1 24530
+ 24535 0
= 0 24536
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
imp 24534 24541
imp 24542 89
* 258 0
s 24544
= 184 24545
imp 24546 89
all 24547
imp 24548 89
* 1 24545
+ 24550 17
= 0 24551
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
imp 24549 24556
imp 24557 89
* 3639 0
s 24559
= 3638 24560
imp 24561 89
all 24562
imp 24563 89
* 1 24560
+ 24565 18
= 0 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
imp 24564 24571
imp 24572 89
imp 24573 89
imp 3893 24574
imp 24575 89
imp 24576 89
imp 24558 24577
imp 24578 89
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
all 24583
imp 24584 89
imp 1668 24585
all 24586
imp 24587 89
imp 24543 24588
imp 24589 89
imp 24590 89
imp 24543 24591
imp 24592 89
spec 24525 0 5506
spec 256 24529 5506
mp 24534 5506 24595
* 0 24530
+ 24597 0
= 0 24598
spec 24538 0 5506
= 1 24598
= 24598 1
+ 0 0
add0 0
law 24604
= 24598 6622
= 24597 1
* 0 51
spec 49 51 5506
= 24597 48
= 24530 208
mul0 51
law 24612
refl 24530
law 24614
subst 24611 24529 0 24613 24615
refl 24597
law 24617
subst 24610 24530 51 24616 24618
subst 24607 24608 0 24609 24619
refl 24598
law 24621
subst 24606 24597 0 24620 24622
subst 24602 24603 0 24605 24623
subst 24601 24598 0 24624 24622
mp 24599 24600 24625
intro 24626
mp 24540 24596 24627
intro 24628
mp 24543 5506 24629
spec 196 1 5506
imp 112 201
imp 712 24632
spec 22822 0 22823
spec 24633 1 24634
mp 1668 24635 5506
mp 112 24636 6275
mp 195 24631 24637
intro 24638
dne 24639
intro 24640
gen 24641
mp 24587 24630 24642
intro 24643
mp 24590 24630 24644
intro 24645
mp 24593 24594 24646
intro 24647
mp 24527 24528 24648
intro 24649
gen 24650
gen 24651
mp 3682 24441 24652
intro 24653
imp 2955 89
= 1542 5
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
imp 24660 3686
spec 317 142 5506
spec 24661 5 24662
imp 5712 8189
imp 250 24664
imp 5521 24665
= 3448 17
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 5756 24671
imp 250 24672
imp 5562 24673
all 24674
spec 3430 142 5506
spec 24675 127 24676
spec 24666 17 24677
mp 2950 24678 5506
mp 911 24679 5506
mp 3462 24680 5506
imp 555 12167
imp 12392 24682
imp 555 12171
imp 24670 24684
all 24685
spec 707 142 5506
spec 24686 1 24687
spec 24683 127 24688
imp 1174 12167
imp 1112 12171
all 24691
imp 24659 24692
imp 6100 24693
spec 1336 142 5506
spec 24694 5 24695
mp 5566 24696 5912
mp 2955 24697 5506
spec 24690 1 24698
mp 1112 24699 5506
mp 2991 24689 24700
mp 915 24701 5506
mp 8177 24681 24702
intro 24703
mp 24655 24663 24704
intro 24705
intro 24706
intro 24707
intro 24708
intro 24709
gen 24710
gen 24711
gen 24712
gen 24713
gen 24714
mp 3472 24654 24715
intro 24716
mp 747 8652 5506
= 17 6624
imp 24719 89
imp 3351 24720
imp 24721 89
imp 24722 89
all 24723
imp 8666 502
all 24725
all 24726
imp 24727 8685
imp 24728 89
imp 24729 89
imp 422 24730
imp 24731 89
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
imp 8541 470
imp 24739 89
imp 24740 89
imp 422 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
= 5 21188
imp 24750 89
imp 7012 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
imp 24749 24756
imp 428 3868
all 24758
all 24759
imp 24760 470
imp 24761 89
imp 24762 89
imp 422 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
all 24769
imp 24770 89
* 1 423
= 5 24772
imp 24773 89
imp 6024 24774
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 24771 24779
all 24780
spec 543 127 5506
spec 24781 1 24782
spec 24757 5 24783
imp 929 3337
all 24785
all 24786
imp 24787 8714
imp 24788 89
imp 24789 89
imp 422 24790
imp 24791 89
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
subst 24798 17 208 5506 5506
mp 24738 24784 24799
= 3115 51
imp 24801 89
all 24802
imp 24803 89
spec 594 321 5506
mp 5521 24805 5506
+ 51 3446
= 24807 12046
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 12179 12171
spec 634 321 5506
spec 24815 51 24816
= 5964 12046
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
+ 142 3448
= 24807 24825
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
+ 51 5522
= 24833 10579
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
= 9086 7371
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
= 24833 7371
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
all 24852
imp 24853 89
imp 24847 24854
imp 24840 24855
+ 51 5567
+ 127 5569
= 24857 24858
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
= 24857 7435
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
all 24870
imp 24871 89
imp 7442 24872
imp 24865 24873
all 24874
all 7671
spec 667 321 5506
spec 24876 51 24877
spec 24875 17 24878
spec 24856 0 24879
imp 24847 10586
= 5568 24858
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 7442 24888
all 24889
spec 691 321 5506
spec 24890 17 24891
spec 24881 51 24892
mp 12034 24893 5506
mp 24832 24880 24894
spec 12180 17 12181
subst 2604 17 6624 5506 10541
= 638 21188
spec 66 142 5506
spec 24898 1 24899
= 3448 3113
imp 24901 89
all 24902
imp 24903 89
imp 6184 24904
spec 12403 142 12404
spec 24905 1 24906
mp 6180 24907 5506
subst 12171 671 6624 24900 24908
subst 12171 6624 17 24897 24909
mp 12387 24896 24910
mp 24824 24895 24911
mp 24814 24817 24912
mp 24804 24806 24913
intro 24914
mp 24719 5506 5506
intro 24916
intro 24917
mp 24721 5506 24918
intro 24919
dne 24920
mp 24719 24915 24921
intro 24922
mp 3351 5506 5506
intro 24924
intro 24925
mp 24721 5506 24926
intro 24927
dne 24928
mp 3351 24923 24929
intro 24930
mp 24722 24931 5506
mp 89 5506 24932
intro 24933
gen 24934
mp 24724 24800 24935
intro 24936
dne 24937
mp 89 5506 24938
intro 24939
gen 24940
mp 8651 24718 24941
intro 24942
dne 24943
intro 24944
mp 3418 5506 5506
intro 24946
intro 24947
mp 3420 5506 24948
intro 24949
dne 24950
mp 3418 24945 24951
intro 24952
mp 2400 5506 5506
intro 24954
intro 24955
mp 3420 5506 24956
intro 24957
dne 24958
mp 2400 24953 24959
intro 24960
mp 3421 24961 5506
mp 89 5506 24962
intro 24963
gen 24964
mp 3423 5506 24965
intro 24966
dne 24967
intro 24968
intro 24969
intro 24970
intro 24971
gen 24972
gen 24973
gen 24974
mp 3431 24717 24975
intro 24976
+ 2733 3113
= 24978 3395
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
+ 2733 3115
= 3394 24986
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
+ 7818 3446
+ 5421 3448
= 24994 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
+ 5421 3446
= 25003 8797
imp 25004 89
all 25005
imp 25006 89
imp 25007 89
all 25008
imp 25009 89
= 24994 8797
imp 25011 89
all 25012
imp 25013 89
imp 25014 89
all 25015
imp 25016 89
imp 25010 25017
imp 25002 25018
+ 6294 5522
= 25020 8311
imp 25021 89
all 25022
imp 25023 89
imp 25024 89
all 25025
imp 25026 89
= 25020 7371
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
imp 7414 25034
imp 25027 25035
all 25036
= 10594 24858
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
all 25042
imp 25043 89
= 10594 7435
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
all 25049
imp 25050 89
imp 7442 25051
imp 25044 25052
all 25053
all 25054
spec 667 142 5506
spec 25055 163 25056
spec 25037 69 25057
spec 25019 70 25058
+ 423 3446
+ 321 3448
= 25060 25061
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
all 25066
imp 25067 89
+ 7752 3446
+ 7735 3448
= 25069 25070
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25068 25077
+ 429 5522
= 25079 8311
imp 25080 89
all 25081
imp 25082 89
imp 25083 89
all 25084
imp 25085 89
* 429 17
+ 25087 5522
+ 786 5524
= 25088 25089
imp 25090 89
all 25091
imp 25092 89
imp 25093 89
all 25094
imp 25095 89
imp 25086 25096
all 25097
+ 161 5567
+ 786 5569
= 25099 25100
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 25044 25107
all 25108
all 25109
spec 3320 142 5506
spec 25110 127 25111
spec 25098 17 25112
spec 25078 5 25113
mp 3123 25114 5506
mp 24993 25059 25115
imp 5972 8296
= 9086 8311
imp 25118 89
all 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
+ 2864 5522
= 25125 8303
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 25124 25132
all 25133
+ 2869 5567
+ 2874 5569
= 25135 25136
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
imp 25044 25143
all 25144
all 25145
spec 3392 142 5506
spec 25146 5 25147
spec 25134 1 25148
spec 25117 17 25149
mp 3132 25150 5506
mp 24985 25116 25151
intro 25152
intro 25153
gen 25154
gen 25155
gen 25156
gen 25157
gen 25158
mp 3409 24977 25159
intro 25160
+ 8447 3446
+ 20847 3448
= 25162 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
* 423 786
+ 2401 25171
= 25172 3249
imp 25173 89
all 25174
imp 25175 89
spec 25168 69 5506
* 321 69
+ 2869 25178
* 321 70
+ 2874 25180
= 25179 25181
spec 25174 70 5506
= 25172 1
* 17 637
+ 321 7752
* 127 25186
= 25187 1
* 17 639
* 127 8763
= 25190 1
* 1 2864
+ 25192 2874
* 423 163
+ 3248 25194
= 1 25195
= 25195 1
+ 2874 25192
spec 20883 25192 20884
= 25195 20881
= 25194 1
* 321 6854
* 423 2562
= 25203 1
* 1 7735
* 5 7243
= 25206 59
= 3115 24772
spec 66 321 5506
spec 25208 17 25209
refl 25205
law 25211
subst 25207 7735 2864 25210 25212
* 21188 17
* 2437 1
* 5 3115
= 25215 25216
spec 85 321 20903
spec 25217 17 25218
* 638 17
* 3113 127
= 25221 533
spec 25208 1 25209
refl 25220
law 25224
subst 25222 638 21188 25223 25225
= 1 25221
* 3113 1
* 423 59
= 25228 25229
* 3446 1
* 429 59
= 25231 25232
all 25233
spec 86 321 5506
spec 25234 1 25235
spec 25230 17 25236
subst 25227 25220 25202 25237 25225
subst 25204 25220 25214 25226 25238
subst 25204 25214 25205 25219 25239
subst 25204 25205 25192 25213 25240
= 25194 3115
refl 25180
law 25243
subst 25242 70 6854 8355 25244
subst 25201 25202 25192 25241 25245
refl 25181
law 25247
subst 25200 25180 25192 25246 25248
subst 25197 25198 25193 25199 25249
subst 25196 25181 25193 25250 25248
+ 21188 127
* 17 25252
+ 2437 142
* 127 25254
= 25255 1
* 17 21188
+ 25257 2874
* 127 2437
+ 25259 3248
= 25260 20882
= 25259 1
* 6854 321
* 2562 1
* 5 601
= 25264 25265
spec 85 17 20903
spec 25266 321 25267
* 70 321
* 163 423
= 25270 24772
refl 25269
law 25272
subst 25271 70 6854 8355 25273
= 1 25270
* 669 1
* 142 59
= 25276 25277
all 25278
spec 86 17 5506
spec 25279 1 25280
spec 20959 321 25281
subst 25275 25269 25257 25282 25273
subst 25262 25269 25263 25274 25283
subst 25262 25263 25192 25268 25284
refl 25258
law 25286
subst 25261 25257 25192 25285 25287
+ 2437 1
* 127 25289
+ 25259 601
= 25290 25291
* 142 8
+ 669 671
= 25293 25294
all 25295
spec 74 17 5506
spec 25296 21188 25297
spec 25292 127 25298
subst 25256 25258 25193 25288 25299
= 25190 601
= 8763 1
+ 127 21188
spec 10555 21188 10556
= 8763 143
refl 639
law 25306
subst 25305 638 21188 25223 25307
subst 25302 25303 25252 25304 25308
refl 25189
law 25310
subst 25301 639 25252 25309 25311
subst 25191 25253 25193 25300 25312
subst 25191 25193 25181 25251 25313
= 25187 601
refl 25185
law 25316
subst 25315 637 639 5506 25317
subst 25188 25189 25181 25314 25318
* 5 2864
+ 25320 2869
= 1 25187
+ 2356 142
* 17 25323
* 17 423
+ 25325 321
* 127 25326
= 25327 1
* 17 2356
+ 25329 2869
* 127 25325
+ 25331 2401
+ 1 2401
= 25332 25333
= 25331 1
* 16067 321
* 2874 1
* 17 601
= 25337 25338
spec 20960 17 20961
spec 25339 321 25340
* 69 321
* 786 423
= 25343 24772
spec 8353 5 8354
refl 25342
law 25346
subst 25344 69 16067 25345 25347
= 1 25343
* 127 70
= 2828 25350
spec 25279 5 25280
spec 25351 321 25352
subst 25349 25342 25329 25353 25347
subst 25335 25342 25336 25348 25354
subst 25335 25336 25320 25341 25355
refl 25330
law 25357
subst 25334 25329 25320 25356 25358
+ 25325 1
* 127 25360
+ 25331 601
= 25361 25362
spec 25296 2356 25297
spec 25363 142 25364
subst 25328 25330 25321 25359 25365
= 25186 1
+ 142 2356
= 2951 20017
spec 15 142 5506
spec 25369 2356 25370
= 25186 2951
spec 25208 5 25209
refl 637
law 25374
subst 25372 636 2356 25373 25375
subst 25367 25368 25323 25371 25376
subst 25315 637 25323 25377 25317
subst 25188 25324 25321 25366 25378
subst 25322 25185 25321 25379 25317
+ 2869 25320
+ 2401 1
= 25382 25333
spec 15 2869 5506
spec 25383 25320 25384
= 25172 25382
= 25171 1
* 321 16067
* 423 2874
= 25389 1
* 5 7735
* 17 7243
= 25392 70
refl 25391
law 25394
subst 25393 7735 2864 25210 25395
* 2356 17
* 25325 1
* 17 3115
= 25398 25399
spec 20960 321 20961
spec 25400 17 25401
* 636 17
* 7752 127
= 25404 533
refl 25403
law 25406
subst 25405 636 2356 25373 25407
= 1 25404
* 7752 1
* 423 70
= 25410 25411
spec 25234 5 25235
spec 25412 17 25413
subst 25409 25403 25388 25414 25407
subst 25390 25403 25397 25408 25415
subst 25390 25397 25391 25402 25416
subst 25390 25391 25320 25396 25417
= 25171 3115
refl 25178
law 25420
subst 25419 69 16067 25345 25421
subst 25387 25388 25320 25418 25422
refl 25179
law 25424
subst 25386 25178 25320 25423 25425
subst 25184 25381 25321 25385 25426
subst 25184 25321 25185 25380 25427
subst 25184 25185 25181 25319 25428
mp 25182 25183 25429
intro 25430
mp 25176 25177 25431
intro 25432
mp 25170 5506 25433
intro 25434
gen 25435
mp 642 5506 25436
intro 25437
dne 25438
mp 3256 5506 25439
intro 25440
gen 25441
mp 645 5506 25442
intro 25443
dne 25444
intro 25445
gen 25446
gen 25447
gen 25448
gen 25449
mp 3393 25161 25450
intro 25451
+ 486 424
= 184 25453
imp 25454 89
all 25455
imp 25456 89
imp 25457 3337
all 25458
all 25459
+ 423 319
s 25461
* 25462 5
s 25463
= 3357 25464
imp 25465 89
all 25466
imp 25467 89
* 1 25464
+ 25469 3355
= 17 25470
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
imp 25468 25475
imp 25476 89
imp 25477 89
imp 25460 25478
imp 25479 89
imp 25480 89
imp 422 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 24749 25489
all 25490
imp 3383 25491
all 25492
= 184 13615
imp 25494 89
all 25495
imp 25496 89
imp 25497 502
all 25498
all 25499
+ 321 0
s 25501
* 25502 5
s 25503
= 7159 25504
imp 25505 89
all 25506
imp 25507 89
* 1 25504
+ 25509 2733
= 17 25510
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 25508 25515
imp 25516 89
imp 25517 89
imp 25500 25518
imp 25519 89
imp 25520 89
imp 422 25521
imp 25522 89
imp 25523 89
all 25524
imp 25525 89
imp 25526 89
all 25527
imp 25528 89
imp 4555 25529
all 25530
ind 3383
+ 486 0
= 184 25533
imp 25534 89
all 25535
imp 25536 89
imp 25537 3337
all 25538
all 25539
* 13614 5
s 25541
= 453 25542
imp 25543 89
all 25544
imp 25545 89
* 1 25542
+ 25547 127
= 17 25548
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
imp 25546 25553
imp 25554 89
imp 25555 89
imp 25540 25556
imp 25557 89
imp 25558 89
imp 422 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
= 1 69
= 70 17
subst 586 1 51 22178 6613
subst 25569 51 1 25570 6863
subst 25568 59 5 25571 7390
= 1 9005
refl 8495
law 25574
subst 25573 8495 17 9009 25575
subst 24798 17 8495 25576 5506
subst 25567 5 59 25572 25577
intro 25578
gen 25579
mp 25531 25532 25580
imp 2531 3868
all 25582
all 25583
imp 25584 2550
imp 25585 89
imp 25586 89
imp 422 25587
imp 25588 89
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
all 25593
imp 25594 89
imp 1294 4315
all 25596
all 25597
imp 25598 1426
imp 25599 89
imp 25600 89
imp 422 25601
imp 25602 89
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
imp 25609 24774
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
imp 25595 25614
imp 428 4315
all 25616
all 25617
imp 25618 470
imp 25619 89
imp 25620 89
imp 422 25621
imp 25622 89
imp 25623 89
all 25624
imp 25625 89
imp 25626 89
all 25627
imp 25628 89
= 5 13636
imp 25630 89
imp 6468 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
imp 25629 25636
all 25637
spec 543 142 5506
spec 25638 5 25639
spec 25615 1 25640
mp 24749 25641 5506
+ 1063 1386
= 184 25643
imp 25644 89
all 25645
imp 25646 89
imp 25647 3868
all 25648
all 25649
+ 429 322
s 25651
* 25652 5
s 25653
= 7820 25654
imp 25655 89
all 25656
imp 25657 89
* 1 25654
+ 25659 7818
= 17 25660
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 25658 25665
imp 25666 89
imp 25667 89
imp 25650 25668
imp 25669 89
imp 25670 89
imp 422 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
+ 1342 1351
= 184 25680
imp 25681 89
all 25682
imp 25683 89
imp 25684 4315
all 25685
all 25686
s 25453
* 25688 5
s 25689
= 453 25690
imp 25691 89
all 25692
imp 25693 89
* 1 25690
+ 25695 127
= 17 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 25694 25701
imp 25702 89
imp 25703 89
imp 25687 25704
imp 25705 89
imp 25706 89
imp 422 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
* 601 321
* 669 423
= 25717 1
* 127 21188
* 142 2437
= 25720 671
subst 2623 5 21188 5506 8729
refl 25719
law 25723
subst 25721 21188 5 25722 25724
* 1 2401
= 1 25720
= 25720 1
* 533 321
* 20845 1
* 5 671
= 25730 25731
spec 85 127 20903
spec 25732 321 25733
= 25717 24772
spec 6625 1 6626
refl 25716
law 25737
subst 25735 601 533 25736 25738
= 1 25717
* 636 1
* 321 59
= 25741 25742
all 25743
spec 86 127 5506
spec 25744 1 25745
spec 25278 321 25746
subst 25740 25716 25719 25747 25738
subst 25728 25716 25729 25739 25748
subst 25728 25729 25726 25734 25749
subst 25727 25719 25726 25750 25724
subst 25718 25729 25726 25734 25739
subst 25718 25726 25719 25751 25752
subst 25718 25719 163 25725 25753
imp 929 4315
all 25755
all 25756
* 13568 1063
s 25758
+ 25759 1
= 25760 8451
imp 25761 89
all 25762
imp 25763 89
+ 8456 25758
= 17 25765
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
imp 25764 25770
imp 25771 89
imp 25772 89
imp 25757 25773
imp 25774 89
imp 25775 89
imp 422 25776
imp 25777 89
imp 25778 89
all 25779
imp 25780 89
imp 25781 89
all 25782
imp 25783 89
s 148
+ 142 183
= 23288 1
+ 51 3097
+ 321 258
= 1 25789
= 25789 1
+ 142 6101
+ 321 10551
= 25793 1
+ 51 148
+ 51 1471
= 25796 246
spec 25369 17 25370
refl 25795
law 25799
subst 25797 148 3097 25798 25800
+ 321 246
+ 51 2951
= 25802 25803
+ 423 8
+ 5 1542
= 25805 25806
all 25807
spec 34 142 5506
spec 25808 51 25809
spec 25804 17 25810
subst 25794 25795 25788 25801 25811
= 25789 2951
refl 25786
law 25814
subst 25813 183 6101 9019 25815
subst 25791 25792 25788 25812 25816
subst 25790 25786 25788 25817 25815
+ 3097 51
+ 127 321
+ 25820 51
= 25821 1
+ 51 142
+ 17 25823
+ 127 246
+ 51 128
= 25825 25826
spec 18718 51 18719
spec 25827 142 25828
+ 17 10558
+ 321 51
+ 127 25831
= 25832 128
spec 25369 51 25370
refl 25830
law 25835
subst 25833 10558 25823 25834 25836
+ 25820 1
+ 127 2951
= 25838 25839
spec 18765 142 18766
spec 25840 51 25841
subst 25822 25830 25824 25837 25842
subst 25822 25824 25788 25829 25843
s 3097
= 1 25821
+ 3097 0
s 25847
+ 25820 0
s 25849
= 25850 208
add0 3097
law 25852
refl 25848
law 25854
subst 25851 25847 3097 25853 25855
addS 3097 0
law 25857
subst 25822 25848 25845 25856 25858
refl 25819
law 25860
subst 25846 25819 25845 25859 25861
= 23288 208
refl 25785
law 25864
subst 25863 148 3097 25798 25865
subst 25787 25845 25819 25862 25866
subst 25787 25819 25788 25844 25867
subst 25787 25788 25786 25818 25868
+ 1063 429
= 184 25870
imp 25871 89
all 25872
imp 25873 89
imp 25874 3868
all 25875
all 25876
+ 429 321
s 25878
* 25879 5
s 25880
= 7245 25881
imp 25882 89
all 25883
imp 25884 89
* 1 25881
+ 25886 7243
= 17 25887
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 25885 25892
imp 25893 89
imp 25894 89
imp 25877 25895
imp 25896 89
imp 25897 89
imp 422 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
+ 1342 486
= 184 25907
imp 25908 89
all 25909
imp 25910 89
imp 25911 4315
all 25912
all 25913
s 1248
* 25915 5
s 25916
= 453 25917
imp 25918 89
all 25919
imp 25920 89
* 1 25917
+ 25922 127
= 17 25923
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
imp 25921 25928
imp 25929 89
imp 25930 89
imp 25914 25931
imp 25932 89
imp 25933 89
imp 422 25934
imp 25935 89
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
all 25940
imp 25941 89
s 25907
= 184 25943
imp 25944 89
all 25945
imp 25946 89
imp 25947 4315
all 25948
all 25949
* 127 1063
s 25951
+ 25952 1
s 25915
* 25954 5
s 25955
= 25953 25956
imp 25957 89
all 25958
imp 25959 89
* 1 25956
+ 25961 25951
= 17 25962
imp 25963 89
all 25964
imp 25965 89
imp 25966 89
imp 25960 25967
imp 25968 89
imp 25969 89
imp 25950 25970
imp 25971 89
imp 25972 89
imp 422 25973
imp 25974 89
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 25942 25981
imp 428 3596
all 25983
all 25984
* 127 1342
s 25986
+ 25987 1
= 25988 456
imp 25989 89
all 25990
imp 25991 89
+ 461 25986
= 17 25993
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
imp 25992 25998
imp 25999 89
imp 26000 89
imp 25985 26001
imp 26002 89
imp 26003 89
imp 422 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 6043 26012
all 26013
spec 2430 321 5506
spec 26014 148 26015
spec 25982 601 26016
= 7999 25917
imp 26018 89
all 26019
imp 26020 89
+ 25922 7997
= 17 26022
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
imp 26021 26027
imp 26028 89
imp 26029 89
imp 25914 26030
imp 26031 89
imp 26032 89
imp 422 26033
imp 26034 89
imp 26035 89
all 26036
imp 26037 89
imp 26038 89
all 26039
imp 26040 89
imp 25609 26041
spec 26042 1 5506
mp 7012 26043 5506
mp 25906 26017 26044
subst 25784 25785 25786 25869 26045
subst 25715 25716 163 25754 26046
intro 26047
mp 24750 5506 5506
intro 26049
intro 26050
mp 24752 5506 26051
intro 26052
dne 26053
mp 24750 26048 26054
intro 26055
mp 7012 5506 5506
intro 26057
intro 26058
mp 24752 5506 26059
intro 26060
dne 26061
mp 7012 26056 26062
intro 26063
mp 24753 26064 5506
mp 25679 5506 26065
intro 26066
gen 26067
mp 24755 25642 26068
intro 26069
dne 26070
intro 26071
gen 26072
intro 26073
gen 26074
mp 25493 25581 26075
intro 26076
gen 26077
gen 26078
gen 26079
mp 3388 25452 26080
intro 26081
+ 3355 25171
= 26083 24986
imp 26084 89
all 26085
imp 26086 89
spec 25000 69 5506
+ 161 25178
+ 786 25180
= 26089 26090
spec 26085 70 5506
= 26083 1
* 637 17
* 25186 127
= 26095 1
* 639 17
* 8763 127
= 26098 1
+ 2733 25194
= 1 26100
= 26100 1
+ 1 25194
= 26100 26103
refl 26090
law 26105
subst 26104 786 2874 20935 26106
subst 26102 25181 25198 25249 26107
subst 26102 25198 25193 25199 26108
subst 26101 26090 25193 26109 26106
* 25252 17
* 25254 127
= 26112 1
+ 25214 786
* 2437 127
+ 26115 2733
= 26116 1
+ 25192 786
* 5 8511
+ 26119 2733
+ 26119 1
= 26120 26121
refl 26118
law 26123
subst 26122 786 2874 20935 26124
+ 1 2733
= 26116 26126
= 26115 1
subst 26128 25205 25192 25213 25219
refl 26114
law 26130
subst 26127 25214 25192 26129 26131
subst 26117 26118 25193 26125 26132
* 25254 1
+ 25215 671
= 26134 26135
* 17 429
+ 26137 5
* 26138 1
* 26137 1
+ 26140 59
= 26139 26141
all 26142
spec 80 21188 5506
spec 26143 127 26144
spec 26136 17 26145
subst 26113 26114 25193 26133 26146
= 26098 533
refl 26097
law 26149
subst 26148 639 25252 25309 26150
subst 26099 26111 25193 26147 26151
subst 26099 25193 26090 26110 26152
= 26095 533
refl 26094
law 26155
subst 26154 637 639 5506 26156
subst 26096 26097 26090 26153 26157
= 1 26095
* 25323 17
* 25326 127
= 26161 1
+ 25397 161
* 25325 127
+ 26164 3355
= 26165 1
+ 25320 161
* 17 8511
+ 26168 3355
+ 26168 1
= 26169 26170
spec 24898 17 24899
refl 26167
law 26173
subst 26171 161 2869 26172 26174
+ 1 3355
= 26165 26176
= 26164 1
subst 26178 25391 25320 25396 25402
refl 26163
law 26180
subst 26177 25397 25320 26179 26181
subst 26166 26167 25321 26175 26182
* 25326 1
+ 25398 638
= 26184 26185
+ 8542 5
* 26187 1
* 8542 1
+ 26189 59
= 26188 26190
all 26191
spec 80 2356 5506
spec 26192 142 26193
spec 26186 17 26194
subst 26162 26163 25321 26183 26195
subst 26154 637 25323 25377 26156
subst 26096 26160 25321 26196 26197
subst 26159 26094 25321 26198 26156
+ 1 25171
= 26083 26200
refl 26089
law 26202
subst 26201 161 2869 26172 26203
subst 26093 25179 25381 25426 26204
subst 26093 25381 25321 25385 26205
subst 26093 25321 26094 26199 26206
subst 26093 26094 26090 26158 26207
mp 26091 26092 26208
intro 26209
mp 26087 26088 26210
intro 26211
mp 25002 5506 26212
intro 26213
gen 26214
mp 642 5506 26215
intro 26216
dne 26217
mp 24993 5506 26218
intro 26219
gen 26220
mp 645 5506 26221
intro 26222
dne 26223
intro 26224
gen 26225
gen 26226
gen 26227
gen 26228
mp 3321 26082 26229
intro 26230
imp 915 2906
spec 26232 1 5506
mp 849 26233 5506
mp 569 26234 5506
intro 26235
intro 26236
gen 26237
intro 26238
gen 26239
gen 26240
mp 3307 26231 26241
intro 26242
= 51 5
imp 16854 89
imp 584 26245
spec 204 51 5506
spec 26246 5 26247
mp 3059 26248 8660
subst 2623 5 51 5506 8729
mp 26244 26249 26250
intro 26251
imp 25569 89
all 26253
imp 26254 89
spec 2888 5 5506
spec 92 5 5506
mp 26255 26256 26257
mp 555 26258 5506
mp 22052 26252 26259
intro 26260
intro 26261
mp 3297 5506 26262
mp 3009 5506 5506
intro 26264
intro 26265
mp 3011 5506 26266
intro 26267
dne 26268
spec 3008 1 26269
mp 849 26270 5506
mp 585 26271 5506
subst 849 1 17 26272 5506
mp 605 5506 26273
intro 26274
dne 26275
intro 26276
intro 26277
gen 26278
intro 26279
mp 3298 26263 26280
intro 26281
intro 26282
gen 26283
gen 26284
mp 3304 26243 26285
intro 26286
= 638 69
imp 26288 89
all 26289
imp 26290 89
imp 26291 2991
all 26292
+ 8511 3446
+ 2401 3448
= 26294 26295
imp 26296 89
all 26297
imp 26298 89
imp 26299 89
all 26300
imp 26301 89
imp 12396 555
all 26303
+ 423 69
+ 321 70
= 26305 26306
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
all 26311
imp 26312 89
imp 26304 26313
imp 26302 26314
all 26315
+ 8542 5522
+ 3248 5524
= 26317 26318
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
= 5524 163
imp 26326 89
all 26327
imp 26328 89
imp 26329 555
all 26330
= 5740 3264
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26331 26338
imp 26325 26339
all 26340
all 26341
+ 2401 5567
+ 3248 5569
= 26343 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
all 26349
imp 26350 89
= 5569 163
imp 26352 89
all 26353
imp 26354 89
imp 26355 555
all 26356
imp 26357 3271
imp 26351 26358
all 26359
all 26360
all 26361
spec 3277 127 5506
spec 26362 17 26363
spec 26342 5 26364
spec 26316 1 26365
spec 3273 127 26366
mp 3289 26367 5506
= 638 16067
imp 26369 89
all 26370
imp 26371 89
imp 26372 2991
imp 2991 26372
imp 26374 89
imp 26373 26375
imp 2854 2906
all 26377
imp 2878 569
imp 569 2878
imp 26380 89
imp 26379 26381
imp 26382 89
imp 2924 26383
spec 2920 1 5506
spec 2919 5 26385
spec 26384 142 26386
mp 26378 26387 5506
mp 26373 5506 5506
intro 26389
intro 26390
mp 26376 26388 26391
intro 26392
dne 26393
subst 12167 59 64 6857 5506
mp 26372 26394 26395
intro 26396
gen 26397
mp 26293 26368 26398
intro 26399
intro 26400
gen 26401
gen 26402
gen 26403
gen 26404
mp 3295 26287 26405
intro 26406
imp 147 89
= 5481 26306
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
= 5821 3073
imp 26416 89
all 26417
imp 26418 89
imp 26419 89
all 26420
imp 26421 89
+ 321 601
= 624 26423
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
all 26428
imp 26429 89
imp 26422 26430
spec 691 1 5506
spec 690 17 26432
spec 26431 127 26433
= 2951 5
imp 26435 89
all 26436
imp 26437 89
imp 26438 89
= 8 321
imp 26440 89
all 26441
imp 26442 89
imp 26439 26443
spec 221 127 5506
spec 26444 17 26445
mp 26408 26446 5506
+ 423 601
= 5821 26448
imp 26449 89
all 26450
imp 26451 89
imp 26452 89
all 26453
imp 26454 89
imp 26455 555
imp 555 26455
imp 26457 89
imp 26456 26458
+ 429 671
= 5497 26460
imp 26461 89
all 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 26467 613
imp 613 26467
imp 26469 89
imp 26468 26470
imp 26471 89
imp 1776 26472
= 5856 639
imp 26474 89
all 26475
imp 26476 89
imp 26477 89
all 26478
imp 26479 89
imp 26480 3046
imp 3046 26480
imp 26482 89
imp 26481 26483
imp 26484 89
imp 26435 26485
all 26486
= 8763 5944
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26494 2991
imp 2991 26494
imp 26496 89
imp 26495 26497
imp 26498 89
imp 120 26499
all 26500
all 26501
spec 3245 5 5506
spec 26502 127 26503
spec 26487 142 26504
spec 26473 1 26505
mp 2080 26506 5506
mp 26457 5506 5506
intro 26508
intro 26509
mp 26459 26507 26510
intro 26511
dne 26512
= 3448 669
imp 26514 89
all 26515
imp 26516 89
imp 26517 613
spec 26518 1 5506
+ 20847 3446
+ 8447 3448
= 26520 26521
imp 26522 89
all 26523
imp 26524 89
imp 26525 89
all 26526
imp 26527 89
imp 26528 3260
imp 3260 26528
imp 26530 89
imp 26529 26531
+ 2874 70
= 26533 2869
= 20881 2401
* 321 423
+ 26536 5522
* 321 429
+ 26538 5524
= 26537 26539
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
all 26544
imp 26545 89
imp 26546 12171
imp 12171 26546
imp 26548 89
imp 26547 26549
imp 26550 89
imp 26535 26551
= 21170 5
* 423 429
+ 26554 5567
= 26555 24858
imp 26556 89
all 26557
imp 26558 89
imp 26559 89
all 26560
imp 26561 89
imp 26562 12258
imp 12258 26562
imp 26564 89
imp 26563 26565
imp 26566 89
imp 26553 26567
all 26568
imp 7661 12306
imp 12306 7661
imp 26571 89
imp 26570 26572
imp 26573 89
imp 120 26574
all 26575
all 26576
spec 3245 321 5506
spec 26577 2874 26578
spec 26569 2869 26579
spec 26552 70 26580
+ 3248 163
= 26582 1
* 17 128
* 127 13648
= 26585 601
refl 26584
law 26587
subst 26586 128 142 5506 26588
+ 6854 2874
= 1 26585
= 26585 1
* 17 9000
+ 5 142
* 127 26594
= 26595 1
+ 70 2874
+ 163 3248
= 26598 20882
refl 26597
law 26600
subst 26599 70 6854 8355 26601
spec 25296 1 25297
spec 6873 127 26603
subst 26596 26597 26590 26602 26604
spec 10555 1 10556
subst 26586 128 9000 26606 26588
subst 26592 26593 26590 26605 26607
subst 26591 26584 26590 26608 26588
+ 2874 6854
spec 20883 6854 20884
= 26582 20881
refl 26533
law 26613
subst 26612 70 6854 8355 26614
subst 26583 26610 26590 26611 26615
subst 26583 26590 26584 26609 26616
subst 26583 26584 2869 26589 26617
mp 26534 26581 26618
mp 26529 5506 5506
intro 26620
intro 26621
mp 26532 26619 26622
intro 26623
dne 26624
+ 26538 5522
= 26626 7371
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
all 26631
imp 26632 89
= 5523 26539
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26633 26640
spec 24890 2869 24891
spec 26641 2874 26642
mp 25170 26643 5506
mp 26528 26625 26644
mp 3260 26519 26645
mp 555 26513 26646
mp 26455 5506 26647
intro 26648
gen 26649
mp 2082 26447 26650
intro 26651
dne 26652
mp 26415 26434 26653
mp 3271 5506 26654
intro 26655
+ 423 163
= 26657 26423
imp 26658 89
all 26659
imp 26660 89
imp 26661 89
all 26662
imp 26663 89
imp 26664 555
imp 555 26664
imp 26666 89
imp 26665 26667
= 2951 142
+ 429 669
+ 423 671
= 26670 26671
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
all 26676
imp 26677 89
imp 26678 613
imp 613 26678
imp 26680 89
imp 26679 26681
imp 26682 89
imp 26669 26683
+ 486 636
= 26685 639
imp 26686 89
all 26687
imp 26688 89
imp 26689 89
all 26690
imp 26691 89
imp 26692 3046
imp 3046 26692
imp 26694 89
imp 26693 26695
imp 26696 89
imp 24656 26697
all 26698
spec 26502 142 26503
spec 26699 127 26700
spec 26684 1 26701
mp 144 26702 5506
mp 26666 5506 5506
intro 26704
intro 26705
mp 26668 26703 26706
intro 26707
dne 26708
imp 25170 3260
imp 3260 25170
imp 26711 89
imp 26710 26712
+ 2869 70
= 26714 2874
= 25382 3248
+ 26536 5524
= 26626 26717
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
imp 26724 12171
imp 12171 26724
imp 26726 89
imp 26725 26727
imp 26728 89
imp 26716 26729
+ 8447 1
= 26731 5
* 423 486
+ 26733 5567
= 26734 24858
imp 26735 89
all 26736
imp 26737 89
imp 26738 89
all 26739
imp 26740 89
imp 26741 12258
imp 12258 26741
imp 26743 89
imp 26742 26744
imp 26745 89
imp 26732 26746
all 26747
spec 26577 2869 26578
spec 26748 2874 26749
spec 26730 70 26750
+ 2401 163
= 26752 1
* 17 143
* 127 893
= 26755 601
refl 26754
law 26757
subst 26756 143 127 5506 26758
+ 6854 2869
= 1 26755
= 26755 1
* 17 10554
+ 5 321
* 127 26764
= 26765 1
+ 70 2869
+ 163 2401
= 26768 25333
refl 26767
law 26770
subst 26769 70 6854 8355 26771
spec 6873 142 26603
subst 26766 26767 26760 26772 26773
spec 25369 1 25370
subst 26756 143 10554 26775 26758
subst 26762 26763 26760 26774 26776
subst 26761 26754 26760 26777 26758
+ 2869 6854
spec 25383 6854 25384
= 26752 25382
refl 26714
law 26782
subst 26781 70 6854 8355 26783
subst 26753 26779 26760 26780 26784
subst 26753 26760 26754 26778 26785
subst 26753 26754 2874 26759 26786
mp 26715 26751 26787
mp 26710 5506 5506
intro 26789
intro 26790
mp 26713 26788 26791
intro 26792
dne 26793
mp 25170 26794 5506
mp 3260 26519 26795
mp 555 26709 26796
mp 26664 5506 26797
intro 26798
gen 26799
mp 146 5506 26800
intro 26801
dne 26802
mp 3271 5506 26803
intro 26804
mp 26408 26656 26805
intro 26806
dne 26807
intro 26808
intro 26809
gen 26810
gen 26811
gen 26812
gen 26813
gen 26814
mp 3278 26407 26815
intro 26816
+ 148 638
= 637 26818
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26825 3046
imp 3046 26825
imp 26827 89
imp 26826 26828
= 3114 9055
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
imp 26836 2991
imp 2991 26836
imp 26838 89
imp 26837 26839
imp 26840 89
= 7391 5974
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
all 26846
imp 26847 89
imp 26848 12167
imp 12167 26848
imp 26850 89
imp 26849 26851
imp 26852 89
all 26853
spec 3235 127 5506
spec 26854 17 26855
spec 26841 1 26856
mp 26826 5506 5506
intro 26858
intro 26859
mp 26829 26857 26860
intro 26861
dne 26862
= 3114 3125
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
= 1 150
refl 25
law 26872
subst 26871 25 5 5506 26873
subst 26870 5 25 26874 5506
mp 26825 26863 26875
intro 26876
mp 3237 5506 26877
mp 26827 5506 5506
intro 26879
intro 26880
mp 26829 26857 26881
intro 26882
dne 26883
mp 3046 26884 5506
subst 26870 25 5 5506 26885
intro 26886
mp 3238 26878 26887
intro 26888
intro 26889
gen 26890
gen 26891
gen 26892
gen 26893
mp 3246 26817 26894
intro 26895
= 680 5918
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 5995 3046
spec 634 17 5506
spec 26904 1 26905
+ 2956 669
+ 9005 671
= 26907 26908
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
all 26913
imp 26914 89
+ 3099 636
+ 8495 638
= 26916 26917
imp 26918 89
all 26919
imp 26920 89
imp 26921 89
all 26922
imp 26923 89
= 647 5926
imp 26925 89
all 26926
imp 26927 89
imp 26928 89
all 26929
imp 26930 89
imp 26924 26931
+ 3097 3113
+ 3099 3115
= 26933 26934
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
all 26939
imp 26940 89
imp 26941 26494
all 26942
+ 3097 3446
+ 3099 3448
= 26944 26945
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
all 26950
imp 26951 89
imp 26952 5972
all 26953
all 26954
spec 3219 17 5506
spec 26955 1 26956
spec 26943 0 26957
spec 26932 5 26958
+ 1340 636
= 26960 648
imp 26961 89
all 26962
imp 26963 89
imp 26964 89
all 26965
imp 26966 89
= 1 8495
refl 6888
law 26969
subst 26968 6888 5 8499 26970
imp 662 9039
= 5326 5944
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 3132 26979
all 26980
spec 691 17 5506
spec 26981 5 26982
spec 26972 8 26983
mp 3228 26984 5506
subst 9039 8 8 13922 26985
subst 26967 5 6888 26971 26986
mp 26915 26959 26987
mp 26903 26906 26988
intro 26989
mp 3229 5506 26990
= 26907 681
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
all 26996
imp 26997 89
+ 1340 638
= 3410 26999
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
all 27004
imp 27005 89
imp 26967 27006
spec 26981 8 26982
spec 27007 5 27008
+ 10561 638
= 3410 27010
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
all 27015
imp 27016 89
imp 26931 26924
imp 26494 26941
all 27019
imp 5972 26952
all 27021
all 27022
spec 3111 17 5506
spec 27023 1 27024
spec 27020 0 27025
spec 27018 5 27026
spec 5996 1 5997
mp 613 27028 5506
mp 26903 27027 27029
subst 27017 8 8 13922 27030
subst 26967 6888 5 8499 27031
mp 26998 27009 27032
intro 27033
mp 3230 26991 27034
intro 27035
gen 27036
gen 27037
gen 27038
mp 3236 26896 27039
intro 27040
= 25186 3116
imp 27042 89
all 27043
imp 27044 89
spec 25066 5 5506
spec 27043 1 5506
+ 17 637
+ 17 639
= 27048 27049
+ 1 25186
+ 1 8763
= 27051 27052
= 25186 8763
imp 27053 27054
+ 423 7997
+ 1 27056
= 27057 13
= 27056 5
imp 27058 27059
all 27060
spec 46 637 5506
spec 27061 639 27062
spec 27055 17 27063
+ 127 25186
= 27065 1
+ 25820 7752
= 27067 1
+ 18693 3113
= 27069 1
+ 21188 3099
+ 127 8763
= 1 27072
= 27072 1
+ 17 25252
+ 127 25289
+ 2437 128
= 27076 27077
spec 18718 21188 18719
spec 27078 127 27079
= 27072 128
refl 27049
law 27082
subst 27081 639 25252 25309 27083
subst 27074 27075 27071 27080 27084
subst 27073 27049 27071 27085 27083
+ 3099 21188
+ 18693 2437
= 27088 1
+ 17 25303
+ 142 2437
+ 127 27091
= 27092 128
refl 27090
law 27094
subst 27093 25303 25252 25304 27095
spec 18762 21188 18767
subst 27089 27090 27075 27096 27097
subst 27089 27075 27071 27080 27098
= 27069 18760
refl 3100
law 27101
subst 27100 638 21188 25223 27102
subst 27070 27087 27071 27099 27103
subst 27070 27071 27049 27086 27104
subst 27068 3100 27049 27105 5506
+ 2356 3097
= 1 27067
+ 3097 2356
+ 25820 25325
= 27110 1
+ 17 25323
+ 127 25360
+ 25325 128
= 27113 27114
spec 18718 2356 18719
spec 27115 142 27116
+ 17 25368
+ 321 25325
+ 127 27119
= 27120 128
refl 27118
law 27122
subst 27121 25368 25323 25371 27123
spec 25840 2356 25841
subst 27111 27118 27112 27124 27125
subst 27111 27112 27107 27117 27126
= 27067 25838
refl 3098
law 27129
subst 27128 636 2356 25373 27130
subst 27068 27109 27107 27127 27131
subst 27108 3098 27107 27132 27130
= 27065 128
refl 27048
law 27135
subst 27134 637 25323 25377 27136
subst 27066 27112 27107 27117 27137
subst 27066 27107 3098 27133 27138
subst 27066 3098 27049 27106 27139
mp 27050 27064 27140
mp 640 27047 27141
intro 27142
mp 27045 27046 27143
intro 27144
mp 25068 5506 27145
intro 27146
gen 27147
mp 3103 5506 27148
intro 27149
dne 27150
mp 3123 5506 27151
intro 27152
gen 27153
mp 3106 5506 27154
intro 27155
dne 27156
intro 27157
gen 27158
gen 27159
gen 27160
gen 27161
mp 3220 27041 27162
intro 27163
imp 485 3198
all 27165
all 27166
imp 27167 521
imp 27168 89
imp 27169 89
imp 422 27170
imp 27171 89
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
= 5 6770
imp 27179 89
imp 27178 27180
imp 27181 89
imp 27182 89
all 27183
imp 2531 3198
all 27185
all 27186
imp 27187 2550
imp 27188 89
imp 27189 89
imp 422 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
imp 1294 3198
all 27199
all 27200
imp 27201 1426
imp 27202 89
imp 27203 89
imp 422 27204
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
all 27210
imp 27211 89
imp 27212 27180
imp 27213 89
imp 27214 89
all 27215
imp 27216 89
imp 27198 27217
imp 27184 89
imp 3212 27219
all 27220
spec 543 0 5506
spec 27221 5 27222
spec 27218 1 27223
mp 3212 27224 5506
subst 2749 6770 0 6773 5506
intro 27226
mp 27179 5506 5506
intro 27228
intro 27229
mp 27181 5506 27230
intro 27231
dne 27232
mp 27179 27227 27233
intro 27234
mp 27178 5506 5506
intro 27236
intro 27237
mp 27181 5506 27238
intro 27239
dne 27240
mp 27178 27235 27241
intro 27242
mp 27182 27243 5506
mp 1774 5506 27244
intro 27245
gen 27246
mp 27184 27225 27247
intro 27248
dne 27249
intro 27250
gen 27251
gen 27252
mp 3215 27164 27253
intro 27254
imp 3152 1669
imp 1532 1726
imp 27257 89
imp 27258 89
imp 1378 27259
imp 27260 89
imp 27261 89
imp 3158 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
all 27274
imp 27275 89
imp 3157 27276
imp 27277 89
imp 27256 27278
imp 27279 89
= 453 127
imp 27281 89
all 27282
imp 27283 89
imp 27284 1774
= 128 127
imp 27286 89
all 27287
imp 27288 89
= 2084 423
imp 1508 2136
imp 27291 89
imp 27292 89
imp 27290 27293
imp 27294 89
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
all 27299
imp 27300 89
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
imp 27289 27307
imp 27308 89
imp 27285 27309
imp 27310 89
imp 27284 206
imp 1508 2161
imp 27313 89
imp 27314 89
imp 27290 27315
imp 27316 89
imp 27317 89
all 27318
imp 27319 89
imp 27320 89
all 27321
imp 27322 89
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
imp 27289 27329
imp 27330 89
imp 27312 27331
imp 27332 89
imp 27333 119
imp 27311 27334
= 320 142
imp 27336 89
all 27337
imp 27338 89
imp 27339 1774
= 143 142
imp 27341 89
all 27342
imp 27343 89
= 1780 429
imp 2109 1860
imp 27346 89
imp 27347 89
imp 27345 27348
imp 27349 89
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
all 27354
imp 27355 89
imp 27356 89
all 27357
imp 27358 89
imp 27359 89
all 27360
imp 27361 89
imp 27344 27362
imp 27363 89
imp 27340 27364
imp 27365 89
imp 27339 206
imp 2109 2966
imp 27368 89
imp 27369 89
imp 27345 27370
imp 27371 89
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
all 27376
imp 27377 89
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
all 27382
imp 27383 89
imp 27344 27384
imp 27385 89
imp 27367 27386
imp 27387 89
imp 27388 119
imp 27366 27389
all 27390
imp 23106 1774
imp 1816 2136
imp 27393 89
imp 27394 89
imp 23112 27395
imp 27396 89
imp 27397 89
all 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
all 27404
imp 27405 89
imp 27406 89
all 27407
imp 27408 89
imp 23111 27409
imp 27410 89
imp 27392 27411
imp 27412 89
imp 23133 119
imp 27413 27414
all 27415
all 27416
spec 2187 5 5506
spec 27417 5 27418
spec 27391 1 27419
spec 27335 51 27420
mp 3179 27421 5506
spec 2214 5 5506
mp 27280 27422 27423
intro 27424
gen 27425
gen 27426
mp 3182 27255 27427
intro 27428
+ 1340 3113
= 27430 3134
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
all 27435
imp 27436 89
+ 1340 3115
= 3133 27438
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
+ 1256 3446
+ 1999 3448
= 27446 27447
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
all 27452
imp 27453 89
+ 1999 3446
= 27455 8797
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
all 27460
imp 27461 89
= 27446 8797
imp 27463 89
all 27464
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
imp 27462 27469
imp 27454 27470
+ 25878 5522
= 27472 8311
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
= 27472 7371
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
all 27484
imp 27485 89
imp 7414 27486
imp 27479 27487
all 27488
spec 25055 150 25056
spec 27489 18 27490
spec 27471 25 27491
+ 9074 3446
+ 5952 3448
= 27493 27494
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
all 27499
imp 27500 89
imp 25068 27501
+ 429 17
+ 27503 5522
+ 2956 5524
= 27504 27505
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
all 27510
imp 27511 89
imp 25086 27512
all 27513
+ 148 5567
+ 2956 5569
= 27515 27516
imp 27517 89
all 27518
imp 27519 89
imp 27520 89
all 27521
imp 27522 89
imp 25044 27523
all 27524
all 27525
spec 3095 142 5506
spec 27526 127 27527
spec 27514 17 27528
spec 27502 5 27529
mp 3123 27530 5506
mp 27445 27492 27531
+ 17 321
+ 27533 5522
+ 3099 5524
= 27534 27535
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
imp 25124 27542
all 27543
+ 3097 5567
+ 3099 5569
= 27545 27546
imp 27547 89
all 27548
imp 27549 89
imp 27550 89
all 27551
imp 27552 89
imp 25044 27553
all 27554
all 27555
spec 3111 142 5506
spec 27556 5 27557
spec 27544 1 27558
spec 27021 17 27559
mp 3132 27560 5506
mp 27437 27532 27561
intro 27562
intro 27563
gen 27564
gen 27565
gen 27566
gen 27567
gen 27568
mp 3148 27429 27569
intro 27570
+ 25820 3113
+ 18693 3115
= 27572 27573
imp 27574 89
all 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
+ 142 423
+ 27581 3446
+ 142 321
+ 27583 3448
= 27582 27584
imp 27585 89
all 27586
imp 27587 89
imp 27588 89
all 27589
imp 27590 89
= 27067 27573
imp 27592 89
all 27593
imp 27594 89
spec 27589 5 5506
spec 27593 1 5506
= 1 27069
subst 27598 3100 27071 27104 27102
subst 27074 27071 3100 27599 27085
subst 27134 637 639 5506 27136
subst 27066 27049 3100 27600 27601
= 1 27065
subst 27603 27048 27107 27138 27136
subst 27068 27107 27048 27604 27132
subst 27068 27048 3100 27602 27605
mp 3101 27597 27606
intro 27607
mp 27595 27596 27608
intro 27609
mp 27591 5506 27610
intro 27611
gen 27612
mp 642 5506 27613
intro 27614
dne 27615
mp 27580 5506 27616
intro 27617
gen 27618
mp 645 5506 27619
intro 27620
dne 27621
intro 27622
gen 27623
gen 27624
gen 27625
gen 27626
mp 3112 27571 27627
intro 27628
+ 1471 7752
= 27630 27438
imp 27631 89
all 27632
imp 27633 89
spec 27452 5 5506
spec 27632 1 5506
= 27630 1
+ 637 17
+ 25186 127
= 27639 1
+ 639 17
+ 8763 127
= 27642 1
= 1 27430
= 27430 1
+ 1 3113
= 27430 27646
refl 3084
law 27648
subst 27647 2956 3099 18819 27649
subst 27645 3100 27087 27103 27650
subst 27645 27087 27071 27099 27651
subst 27644 3084 27071 27652 27649
+ 25252 17
+ 25254 127
= 27655 1
+ 21188 2956
+ 2437 1340
= 27658 25289
refl 27657
law 27660
subst 27659 2956 3099 18819 27661
+ 25254 1
+ 2437 143
= 27663 27664
+ 26138 1
+ 26137 8
= 27666 27667
all 27668
spec 23 21188 5506
spec 27669 127 27670
spec 27665 17 27671
subst 27656 27657 27071 27662 27672
= 27642 9000
refl 27641
law 27675
subst 27674 639 25252 25309 27676
subst 27643 27654 27071 27673 27677
subst 27643 27071 3084 27653 27678
= 27639 9000
refl 27638
law 27681
subst 27680 637 639 5506 27682
subst 27640 27641 3084 27679 27683
= 1 27639
+ 25323 17
+ 25326 127
= 27687 1
+ 2356 148
+ 25325 1471
= 27690 25360
refl 27689
law 27692
subst 27691 148 3097 25798 27693
+ 25326 1
+ 25325 2951
= 27695 27696
+ 26187 1
+ 8542 8
= 27698 27699
all 27700
spec 23 2356 5506
spec 27701 142 27702
spec 27697 17 27703
subst 27688 27689 27107 27694 27704
subst 27680 637 25323 25377 27682
subst 27640 27686 27107 27705 27706
subst 27685 27638 27107 27707 27682
+ 1 7752
= 27630 27709
refl 3083
law 27711
subst 27710 148 3097 25798 27712
subst 27637 3098 27109 27131 27713
subst 27637 27109 27107 27127 27714
subst 27637 27107 27638 27708 27715
subst 27637 27638 3084 27684 27716
mp 3085 27636 27717
intro 27718
mp 27634 27635 27719
intro 27720
mp 27454 5506 27721
intro 27722
gen 27723
mp 642 5506 27724
intro 27725
dne 27726
mp 27445 5506 27727
intro 27728
gen 27729
mp 645 5506 27730
intro 27731
dne 27732
intro 27733
gen 27734
gen 27735
gen 27736
gen 27737
mp 3096 27629 27738
intro 27739
* 17 0
+ 5 27741
+ 5 70
= 27742 27743
imp 27744 89
all 27745
imp 27746 89
spec 3078 0 5506
+ 1 3183
= 27749 27749
spec 27745 0 5506
refl 27749
law 27752
mp 27750 27751 27753
intro 27754
mp 27747 27748 27755
intro 27756
gen 27757
gen 27758
mp 3082 27740 27759
intro 27760
imp 2574 856
all 27762
imp 3017 2742
all 27764
imp 3042 2991
all 27766
imp 977 27767
imp 27765 27768
imp 2792 27769
imp 5157 27770
all 27771
spec 3054 5 5506
spec 27772 1 27773
spec 3052 5 27774
mp 3065 27775 5506
mp 315 27776 5506
+ 5298 1
= 27778 127
imp 27779 89
all 27780
imp 27781 89
= 7 5298
imp 27783 89
all 27784
imp 27785 89
= 184 6101
imp 27787 89
all 27788
imp 27789 89
+ 6101 1
= 27791 5
imp 27792 89
all 27793
imp 27794 89
imp 27795 201
imp 27790 27796
spec 22822 246 22823
spec 27797 17 27798
= 208 246
imp 6881 201
spec 125 208 5506
spec 27801 246 27802
mp 27800 27803 6902
mp 27786 27799 27804
= 19 127
imp 27806 89
all 27807
imp 27808 89
= 27778 18
imp 27810 89
all 27811
imp 27812 89
= 27791 2956
imp 27814 89
all 27815
imp 27816 89
+ 2956 1
= 27818 5
imp 27819 89
all 27820
imp 27821 89
imp 27822 27795
imp 27817 27823
+ 10551 1
= 27825 17
imp 27826 89
all 27827
imp 27828 89
= 27825 5
imp 27830 89
all 27831
imp 27832 89
imp 123 27833
imp 27829 27834
all 27835
spec 140 246 5506
spec 27836 8 27837
spec 27824 17 27838
= 27791 150
imp 27840 89
all 27841
imp 27842 89
imp 123 27843
imp 911 27844
= 27791 13648
imp 27846 89
all 27847
imp 27848 89
imp 123 27849
imp 797 27850
all 27851
all 27845
all 27853
spec 159 51 5506
spec 27854 5 27855
spec 27852 1 27856
spec 27845 1 27857
= 0 5
imp 27859 89
= 2 17
imp 27861 89
all 27862
imp 27863 89
spec 6272 5 6273
spec 112 5 5506
mp 27864 27865 27866
subst 206 0 5 5506 6278
mp 1774 5506 27868
intro 27869
mp 27860 27867 27870
mp 747 27858 27871
spec 107 1 5506
mp 107 27872 27873
mp 27813 27839 27874
imp 13647 27822
spec 125 8 5506
spec 27876 17 27877
mp 2570 5506 5506
intro 27879
intro 27880
mp 2573 5506 27881
intro 27882
dne 27883
= 25 183
imp 27885 89
all 27886
imp 27887 89
= 128 258
imp 27889 89
all 27890
imp 27891 89
imp 22819 136
imp 27892 27893
imp 123 977
imp 2962 27895
all 27896
spec 140 5 5506
spec 27897 6 27898
spec 27894 17 27899
spec 117 5 5506
mp 27888 27900 27901
mp 1080 27902 5506
mp 812 27884 27903
mp 216 27878 27904
mp 27809 27875 27905
mp 27782 27805 27906
intro 27907
gen 27908
mp 27763 27777 27909
spec 107 5 5506
mp 3157 27910 27911
intro 27912
intro 27913
intro 27914
gen 27915
gen 27916
mp 3072 27761 27917
intro 27918
imp 147 129
imp 2083 206
imp 27921 89
imp 27920 27922
imp 27923 89
imp 27924 89
all 27925
= 25 142
imp 27927 89
all 27928
imp 27929 89
imp 27930 759
imp 2962 206
imp 27932 89
imp 27931 27933
imp 27934 89
imp 27935 89
all 27936
imp 27937 89
spec 2578 5 5506
spec 27938 17 27939
imp 2224 1774
= 1780 423
imp 1508 1860
imp 27943 89
imp 27944 89
imp 27942 27945
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
imp 27950 89
all 27951
imp 27952 89
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
all 27957
imp 27958 89
imp 147 27959
imp 27960 89
imp 27941 27961
imp 27962 89
= 2951 127
imp 27964 89
all 27965
imp 27966 89
= 1350 423
imp 27968 89
all 27969
imp 27970 89
= 1542 142
imp 27972 89
all 27973
imp 27974 89
= 13648 127
imp 1890 206
imp 26669 89
all 27978
imp 27979 89
= 3495 429
imp 2109 12410
imp 27982 89
imp 27983 89
imp 27981 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
imp 27980 27998
imp 27999 89
imp 27977 28000
imp 28001 89
imp 28002 12167
imp 27976 28003
imp 27975 28004
imp 1024 28005
imp 27971 28006
imp 5521 28007
= 4615 429
imp 28009 89
all 28010
imp 28011 89
= 453 429
imp 28013 89
all 28014
imp 28015 89
= 6125 17
imp 28017 89
all 28018
imp 28019 89
= 5952 5
imp 1024 206
= 1542 17
imp 28023 89
all 28024
imp 28025 89
= 1547 321
imp 1622 1931
imp 28028 89
imp 28029 89
imp 1378 28030
imp 28031 89
imp 28032 89
imp 28027 28033
imp 28034 89
imp 28035 89
all 28036
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
imp 28041 89
all 28042
imp 28043 89
imp 28044 89
all 28045
imp 28046 89
imp 28026 28047
imp 28048 89
imp 28022 28049
imp 28050 89
imp 28051 12171
imp 28021 28052
imp 28020 28053
imp 28016 28054
imp 28012 28055
imp 5562 28056
all 28057
= 1535 486
imp 28059 89
all 28060
imp 28061 89
= 453 486
imp 28063 89
all 28064
imp 28065 89
= 6148 17
imp 28067 89
all 28068
imp 28069 89
= 9074 5
imp 485 206
= 11430 321
imp 1378 11458
imp 28074 89
imp 28075 89
imp 28073 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
imp 28084 89
all 28085
imp 28086 89
imp 28087 89
all 28088
imp 28089 89
imp 28020 28090
imp 28091 89
imp 28072 28092
imp 28093 89
imp 28094 12258
imp 28071 28095
imp 28070 28096
imp 28066 28097
imp 28062 28098
imp 5604 28099
all 28100
all 28101
= 320 1063
imp 28103 89
all 28104
imp 28105 89
= 453 1063
imp 28107 89
all 28108
imp 28109 89
= 9402 17
imp 28111 89
all 28112
imp 28113 89
imp 2987 12306
imp 2957 28115
imp 28114 28116
imp 28110 28117
imp 28106 28118
imp 5657 28119
all 28120
all 28121
all 28122
spec 3001 142 5506
spec 28123 127 28124
spec 28102 1 28125
spec 28058 17 28126
spec 28008 5 28127
mp 2950 28128 5506
mp 1890 28129 5506
imp 27980 144
imp 1779 206
imp 28132 89
imp 28131 28133
imp 28134 89
imp 28135 3686
spec 28136 1 5506
mp 27924 28137 5506
mp 2742 28130 28138
mp 27967 28139 5506
mp 27920 5506 5506
intro 28141
intro 28142
mp 27923 5506 28143
intro 28144
dne 28145
= 143 319
imp 28147 89
all 28148
imp 28149 89
= 2951 322
imp 28151 89
all 28152
imp 28153 89
imp 12140 26438
imp 28154 28155
imp 123 24659
imp 28026 28157
all 28158
spec 140 127 5506
spec 28159 258 28160
spec 28156 17 28161
spec 117 127 5506
mp 28150 28162 28163
imp 24659 12140
imp 27971 28165
spec 12153 142 12154
spec 28166 17 28167
mp 1890 28168 5506
mp 27967 28169 5506
mp 2078 28164 28170
mp 147 28146 28171
mp 129 28140 28172
mp 27963 28173 5506
mp 12383 5506 28174
intro 28175
gen 28176
mp 27926 27940 28177
intro 28178
dne 28179
intro 28180
gen 28181
intro 28182
intro 28183
intro 28184
intro 28185
gen 28186
gen 28187
gen 28188
mp 3055 27919 28189
intro 28190
imp 1174 89
all 28192
spec 1148 5 5506
imp 1349 4331
imp 28195 89
imp 28196 89
imp 422 28197
imp 28198 89
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
all 28206
spec 1148 142 5506
= 5524 142
imp 28209 89
all 28210
imp 28211 89
= 5524 669
imp 28213 89
all 28214
imp 28215 89
imp 28216 28212
imp 28212 28216
imp 28218 89
imp 28217 28219
imp 5597 2887
all 28221
= 59 7735
imp 28223 89
all 28224
imp 28225 89
imp 28226 805
imp 805 28226
imp 28228 89
imp 28227 28229
imp 28230 89
imp 2908 28231
= 59 7752
imp 28233 89
all 28234
imp 28235 89
imp 28236 2854
imp 2854 28236
imp 28238 89
imp 28237 28239
imp 28240 89
imp 2908 28241
all 28242
spec 2920 127 5506
spec 28243 1 28244
spec 28232 429 28245
= 5569 17
imp 28247 89
all 28248
imp 28249 89
spec 196 423 5506
= 9402 429
imp 28252 89
all 28253
imp 28254 89
= 9665 5
imp 28256 89
all 28257
imp 28258 89
= 4230 5
imp 28260 89
all 28261
imp 28262 89
imp 28259 28263
imp 20797 28264
= 3485 5
imp 28266 89
all 28267
imp 28268 89
imp 123 28269
imp 13692 28270
all 28271
spec 140 424 5506
spec 28272 486 28273
spec 28265 423 28274
mp 11746 28275 5506
imp 1823 10313
imp 28277 89
imp 28278 89
imp 422 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
all 28285
imp 28286 89
= 5621 5
imp 28288 89
all 28289
imp 28290 89
= 9665 486
imp 28292 89
all 28293
imp 28294 89
imp 28291 28295
imp 28287 28296
= 5660 5
imp 28298 89
all 28299
imp 28300 89
= 11048 17
imp 28302 89
all 28303
imp 28304 89
imp 28301 28305
imp 1112 28306
all 28307
spec 2938 486 5506
mp 5657 28309 5506
spec 28308 423 28310
spec 28297 5 28311
mp 2133 28312 5506
mp 28250 28313 5506
mp 28255 28276 28314
mp 11424 28251 28315
intro 28316
mp 5654 5506 5506
intro 28318
intro 28319
mp 5656 5506 28320
intro 28321
dne 28322
spec 5653 1 28323
mp 5597 28324 5506
mp 585 28325 5506
subst 849 1 486 28326 5506
mp 28250 28317 28327
intro 28328
dne 28329
intro 28330
intro 28331
gen 28332
mp 28222 28246 28333
mp 28217 5506 5506
intro 28335
intro 28336
mp 28220 28334 28337
intro 28338
dne 28339
* 669 17
= 5524 28341
imp 28342 89
all 28343
imp 28344 89
imp 28345 28216
imp 28216 28345
imp 28347 89
imp 28346 28348
imp 5597 2906
all 28350
* 7735 127
= 59 28352
imp 28353 89
all 28354
imp 28355 89
imp 28356 28226
imp 28226 28356
imp 28358 89
imp 28357 28359
imp 28360 89
imp 2924 28361
* 7243 17
= 59 28363
imp 28364 89
all 28365
imp 28366 89
= 59 7243
imp 28368 89
all 28369
imp 28370 89
imp 28367 28371
imp 28371 28367
imp 28373 89
imp 28372 28374
imp 28375 89
imp 2908 28376
all 28377
spec 2920 601 5506
spec 28378 5 28379
spec 28362 429 28380
= 5569 127
imp 28382 89
all 28383
imp 28384 89
spec 196 429 5506
= 9402 486
imp 28387 89
all 28388
imp 28389 89
= 4230 1063
imp 28391 89
all 28392
imp 28393 89
= 3485 1342
imp 28395 89
all 28396
imp 28397 89
imp 28259 28269
imp 28398 28399
= 4371 17
imp 28401 89
all 28402
imp 28403 89
= 4371 5
imp 28405 89
all 28406
imp 28407 89
imp 123 28408
imp 28404 28409
all 28410
spec 140 1386 5506
spec 28411 486 28412
spec 28400 429 28413
mp 28394 28414 5506
imp 1788 9472
imp 28416 89
imp 28417 89
imp 422 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28423 89
all 28424
imp 28425 89
= 9665 1063
imp 28427 89
all 28428
imp 28429 89
imp 28291 28430
imp 28426 28431
spec 28308 429 28310
spec 28432 17 28433
mp 2109 28434 5506
mp 28385 28435 5506
mp 28390 28415 28436
mp 13146 28386 28437
intro 28438
subst 915 1 486 28326 5506
mp 28385 28439 28440
intro 28441
dne 28442
intro 28443
intro 28444
gen 28445
mp 28351 28381 28446
mp 28346 5506 5506
intro 28448
intro 28449
mp 28349 28447 28450
intro 28451
dne 28452
* 59 127
* 601 5
* 69 142
= 28456 1
* 1 2562
= 1 28341
= 28341 1
* 533 5
* 20845 17
= 28462 1
* 1 163
* 5 161
= 28465 59
refl 28464
law 28467
subst 28466 163 2562 6627 28468
spec 25732 5 25733
subst 28463 28464 28458 28469 28470
= 28341 6854
refl 28455
law 28473
subst 28472 601 533 25736 28474
subst 28460 28461 28458 28471 28475
subst 28459 28455 28458 28476 28474
* 64 127
spec 20947 127 20948
= 28456 6624
refl 28454
law 28481
subst 28480 59 64 6857 28482
subst 28457 28478 28458 28479 28483
subst 28457 28458 28455 28477 28484
= 1 28456
= 7083 142
= 1350 429
imp 28488 89
all 28489
imp 28490 89
imp 28491 2786
= 6125 321
imp 28493 89
all 28494
imp 28495 89
= 11430 486
imp 11455 16209
imp 28498 89
imp 28499 89
imp 1816 28500
imp 28501 89
imp 28502 89
imp 28497 28503
imp 28504 89
imp 28505 89
all 28506
imp 28507 89
imp 28508 89
all 28509
imp 28510 89
imp 28511 89
all 28512
imp 28513 89
imp 28514 89
all 28515
imp 28516 89
imp 28496 28517
imp 28518 89
imp 28492 28519
imp 28520 89
imp 4771 1540
= 6148 423
imp 28523 89
all 28524
imp 28525 89
= 15322 1063
imp 15347 1628
imp 28528 89
imp 28529 89
imp 5041 28530
imp 28531 89
imp 28532 89
imp 28527 28533
imp 28534 89
imp 28535 89
all 28536
imp 28537 89
imp 28538 89
all 28539
imp 28540 89
imp 28541 89
all 28542
imp 28543 89
imp 28544 89
all 28545
imp 28546 89
imp 28526 28547
imp 28548 89
imp 28522 28549
imp 28550 89
= 5341 321
imp 1349 14855
imp 28553 89
imp 28554 89
imp 422 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
all 28561
imp 28562 89
imp 1480 8942
imp 28564 89
imp 28565 89
imp 422 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
all 28572
imp 28573 89
* 70 142
= 28575 127
imp 28574 28576
imp 2109 28577
imp 28563 28578
imp 28552 28579
imp 28551 28580
imp 11746 21219
= 9407 1342
imp 9432 21231
imp 28584 89
imp 28585 89
imp 1585 28586
imp 28587 89
imp 28588 89
imp 28583 28589
imp 28590 89
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
all 28595
imp 28596 89
imp 28597 89
all 28598
imp 28599 89
imp 28600 89
all 28601
imp 28602 89
imp 28255 28603
imp 28604 89
imp 28582 28605
imp 28606 89
= 7075 423
imp 1480 10246
imp 28609 89
imp 28610 89
imp 422 28611
imp 28612 89
imp 28613 89
all 28614
imp 28615 89
imp 28616 89
all 28617
imp 28618 89
= 1852 142
imp 28287 28620
imp 3556 28621
imp 28619 28622
imp 28608 28623
imp 28607 28624
all 28625
imp 20797 21260
= 9670 1473
imp 9695 21271
imp 28629 89
imp 28630 89
imp 4275 28631
imp 28632 89
imp 28633 89
imp 28628 28634
imp 28635 89
imp 28636 89
all 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 28295 28648
imp 28649 89
imp 28627 28650
imp 28651 89
= 7117 429
imp 28426 2473
imp 1622 28654
imp 2109 28655
imp 28653 28656
imp 28652 28657
all 28658
all 28659
= 3485 1473
imp 28661 89
all 28662
imp 28663 89
imp 28664 21350
= 11048 1063
imp 28666 89
all 28667
imp 28668 89
= 11053 1594
imp 11078 21357
imp 28671 89
imp 28672 89
imp 3532 28673
imp 28674 89
imp 28675 89
imp 28670 28676
imp 28677 89
imp 28678 89
all 28679
imp 28680 89
imp 28681 89
all 28682
imp 28683 89
imp 28684 89
all 28685
imp 28686 89
imp 28687 89
all 28688
imp 28689 89
imp 28669 28690
imp 28691 89
imp 28665 28692
imp 28693 89
imp 1437 16205
imp 11455 28695
imp 1816 28696
imp 28497 28697
imp 28694 28698
all 28699
all 28700
all 28701
imp 17530 1540
= 11149 1342
imp 28704 89
all 28705
imp 28706 89
= 11154 1557
imp 4416 16246
imp 28709 89
imp 28710 89
imp 28708 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
imp 28716 89
all 28717
imp 28718 89
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
all 28723
imp 28724 89
imp 28707 28725
imp 28726 89
imp 28703 28727
imp 28728 89
imp 15347 1756
imp 5041 28730
imp 28527 28731
imp 28729 28732
all 28733
all 28734
all 28735
all 28736
imp 9921 1540
imp 3979 1631
imp 28739 89
imp 28740 89
imp 9927 28741
imp 28742 89
imp 28743 89
all 28744
imp 28745 89
imp 28746 89
all 28747
imp 28748 89
imp 28749 89
all 28750
imp 28751 89
imp 28752 89
all 28753
imp 28754 89
imp 9926 28755
imp 28756 89
imp 28738 28757
imp 28758 89
= 1471 1342
imp 1585 1757
imp 28760 28761
imp 28759 28762
all 28763
all 28764
all 28765
all 28766
all 28767
spec 1766 142 5506
spec 28768 423 28769
spec 28737 127 28770
spec 28702 321 28771
spec 28660 17 28772
spec 28626 5 28773
spec 28581 1 28774
mp 28521 28775 5506
mp 28487 28776 5506
mp 1696 28777 5506
mp 2133 28778 5506
mp 28205 28779 5506
subst 28486 28454 17 28780 28482
imp 28205 12306
= 6148 321
imp 28783 89
all 28784
imp 28785 89
= 246 1063
imp 28787 89
all 28788
imp 28789 89
= 9402 5
imp 28791 89
all 28792
imp 28793 89
imp 1112 28291
all 28795
imp 28794 28796
imp 28790 28797
spec 1336 429 5506
spec 28798 142 28799
spec 5897 429 5902
mp 5895 28801 5904
mp 5593 5506 5506
intro 28803
intro 28804
mp 5603 5506 28805
intro 28806
dne 28807
mp 5593 28802 28808
mp 6145 28800 28809
mp 28786 28810 5506
spec 28782 17 28811
mp 1696 28812 5506
subst 12306 17 28454 28781 28813
subst 12306 28454 28455 28485 28814
mp 28345 28453 28815
mp 28216 28340 28816
mp 28212 5506 28817
intro 28818
gen 28819
mp 28207 28208 28820
intro 28821
dne 28822
mp 8204 5506 28823
intro 28824
gen 28825
mp 28207 28208 28826
intro 28827
dne 28828
mp 12392 5506 28829
intro 28830
gen 28831
mp 28193 28194 28832
intro 28833
dne 28834
intro 28835
intro 28836
intro 28837
intro 28838
intro 28839
intro 28840
gen 28841
gen 28842
gen 28843
gen 28844
gen 28845
mp 3002 28191 28846
intro 28847
= 128 183
imp 28849 89
all 28850
imp 28851 89
imp 613 28852
imp 1160 28853
all 28854
imp 2936 28855
all 28856
= 25 0
imp 28858 89
all 28859
imp 28860 89
imp 555 28861
imp 1216 28862
all 28863
ind 2936
= 70 51
imp 28866 89
all 28867
imp 28868 89
spec 594 5 5506
mp 3065 28870 5506
spec 1217 1 5506
mp 1216 28872 5506
subst 613 1 51 28873 5506
mp 28869 28871 28874
intro 28875
dne 28876
intro 28877
intro 28878
gen 28879
mp 28864 28865 28880
imp 2531 728
all 28882
all 28883
imp 28884 2550
imp 28885 89
imp 28886 89
imp 422 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
= 5 263
imp 28896 89
imp 1437 28897
imp 28898 89
imp 28899 89
all 28900
imp 28901 89
imp 28895 28902
spec 1184 5 5506
spec 28903 1 28904
mp 1160 28905 5506
= 143 258
imp 28907 89
all 28908
imp 28909 89
= 671 258
imp 28911 89
all 28912
imp 28913 89
imp 28914 89
imp 977 26438
imp 27980 28916
spec 28159 17 28160
spec 28917 183 28918
imp 2991 27980
imp 1437 28920
spec 28921 1 5506
mp 1174 28922 5506
= 671 8450
imp 28924 89
all 28925
imp 28926 89
imp 28927 3046
imp 3046 28927
imp 28929 89
imp 28928 28930
= 59 319
imp 28932 89
all 28933
imp 28934 89
imp 28935 578
imp 805 28936
all 28937
= 59 322
imp 28939 89
all 28940
imp 28941 89
imp 28942 578
imp 569 28943
all 28944
* 319 17
= 59 28946
imp 28947 89
all 28948
imp 28949 89
imp 28950 569
imp 569 28950
imp 28952 89
imp 28951 28953
imp 28954 89
imp 28945 28955
= 59 424
imp 28957 89
all 28958
imp 28959 89
imp 28960 578
imp 569 28961
all 28962
* 322 17
= 59 28964
imp 28965 89
all 28966
imp 28967 89
imp 28968 569
imp 569 28968
imp 28970 89
imp 28969 28971
imp 28972 89
imp 28963 28973
all 28974
spec 2932 183 5506
spec 28975 1 28976
spec 28956 127 28977
= 638 319
imp 28979 89
all 28980
imp 28981 89
subst 28942 1 142 8335 5506
mp 28982 5506 28983
intro 28984
dne 28985
intro 28986
intro 28987
gen 28988
mp 28938 28978 28989
mp 28928 5506 5506
intro 28991
intro 28992
mp 28931 28990 28993
intro 28994
dne 28995
subst 2991 5 1175 5506 5506
mp 28927 28996 28997
mp 3046 28923 28998
mp 147 28919 28999
spec 117 17 5506
mp 27892 29000 29001
mp 28910 5506 29002
intro 29003
= 183 0
imp 29005 89
imp 207 26438
imp 2991 29007
spec 558 127 5506
spec 29008 183 29009
mp 28914 29010 5506
nz 17
law 29012
mp 29006 29011 29013
mp 28910 5506 29014
intro 29015
mp 28915 29004 29016
intro 29017
dne 29018
intro 29019
mp 1176 5506 5506
intro 29021
intro 29022
mp 1178 5506 29023
intro 29024
dne 29025
mp 1176 29020 29026
intro 29027
mp 1174 5506 5506
intro 29029
intro 29030
mp 1178 5506 29031
intro 29032
dne 29033
mp 1174 29028 29034
intro 29035
mp 1179 29036 5506
mp 28910 5506 29037
intro 29038
gen 29039
mp 1181 28906 29040
intro 29041
dne 29042
intro 29043
intro 29044
gen 29045
intro 29046
gen 29047
mp 28857 28881 29048
intro 29049
gen 29050
mp 2939 28848 29051
intro 29052
= 59 3248
imp 29054 89
all 29055
imp 29056 89
imp 29057 849
imp 849 29057
imp 29059 89
imp 29058 29060
imp 29061 89
imp 8242 29062
= 59 161
imp 29064 89
all 29065
imp 29066 89
imp 29067 915
imp 915 29067
imp 29069 89
imp 29068 29070
imp 29071 89
imp 2908 29072
all 29073
spec 2920 5 5506
spec 29074 17 29075
spec 29063 1 29076
mp 2924 29077 5506
mp 26379 5506 5506
intro 29079
intro 29080
mp 26382 29078 29081
intro 29082
dne 29083
subst 555 69 16067 25345 5506
mp 2878 29084 29085
intro 29086
mp 2925 5506 29087
= 1 786
refl 69
law 29090
subst 29089 69 16067 25345 29091
= 70 127
imp 29093 89
all 29094
imp 29095 89
= 70 163
imp 29097 89
all 29098
imp 29099 89
imp 29096 29100
spec 702 1 5506
spec 701 5 29102
spec 29101 17 29103
mp 569 29104 5506
subst 555 16067 69 29092 29105
intro 29106
mp 2926 29088 29107
intro 29108
intro 29109
gen 29110
gen 29111
gen 29112
mp 2933 29053 29113
intro 29114
= 59 163
imp 29116 89
all 29117
imp 29118 89
imp 849 577
imp 569 29120
all 29121
imp 29122 89
imp 2893 29123
imp 29124 89
imp 29125 89
imp 97 29126
imp 29127 89
= 55 127
imp 29129 89
all 29130
imp 29131 89
imp 915 577
imp 849 29133
all 29134
imp 29135 89
imp 29132 29136
imp 29137 89
imp 29138 89
imp 2893 29139
imp 29140 89
= 59 2733
imp 29142 89
all 29143
imp 29144 89
= 59 8261
imp 29146 89
all 29147
imp 29148 89
imp 29145 29149
imp 29067 29150
imp 29141 29151
= 55 142
imp 29153 89
all 29154
imp 29155 89
imp 805 577
imp 915 29157
all 29158
imp 29159 89
imp 29156 29160
imp 29161 89
imp 29162 89
imp 29132 29163
imp 29164 89
= 59 6848
imp 29166 89
all 29167
imp 29168 89
imp 2873 29169
imp 2878 29170
imp 29165 29171
all 29172
imp 2854 915
imp 805 29174
all 29175
imp 29176 89
imp 2846 29177
imp 29178 89
imp 29179 89
imp 2850 29180
imp 29181 89
imp 2868 2878
imp 2873 29183
imp 29182 29184
all 29185
all 29186
spec 2885 1 5506
spec 2884 5 29188
spec 29187 51 29189
spec 29173 17 29190
spec 29152 1 29191
spec 2904 1 5506
spec 2903 5 29193
mp 2908 29194 5506
mp 29128 29192 29195
= 6854 70
spec 29117 17 5506
mp 29197 29198 8356
intro 29199
mp 29119 29196 29200
mp 2912 29201 5506
subst 555 6848 17 8366 29202
intro 29203
mp 2913 5506 29204
= 70 142
imp 29206 89
all 29207
imp 29208 89
= 70 669
imp 29210 89
all 29211
imp 29212 89
imp 29209 29213
spec 701 17 29102
spec 29214 5 29215
mp 849 29216 5506
intro 29217
mp 2914 29205 29218
intro 29219
intro 29220
gen 29221
gen 29222
gen 29223
mp 2921 29115 29224
intro 29225
spec 97 5 5506
mp 2893 5506 29227
spec 97 1 5506
mp 97 5506 29229
spec 1191 1 5506
spec 1190 51 29231
mp 578 29232 26235
intro 29233
intro 29234
gen 29235
mp 2896 29230 29236
intro 29237
mp 2899 29228 29238
intro 29239
intro 29240
gen 29241
gen 29242
mp 2905 29226 29243
intro 29244
imp 1774 89
= 59 8511
imp 29247 89
all 29248
imp 29249 89
= 59 2401
imp 29251 89
all 29252
imp 29253 89
= 59 13584
imp 29255 89
all 29256
imp 29257 89
= 59 8447
imp 29259 89
all 29260
imp 29261 89
imp 29262 569
imp 29258 29263
all 29264
imp 29265 89
imp 29254 29266
imp 29267 89
imp 29268 89
imp 29250 29269
imp 29270 89
imp 29271 89
all 29272
* 321 486
= 59 29274
imp 29275 89
all 29276
imp 29277 89
imp 29278 2642
all 29279
imp 29280 89
imp 569 29281
imp 29282 89
imp 29283 89
imp 29258 29284
imp 29285 89
imp 29286 89
all 29287
imp 29288 89
spec 2826 20845 5506
spec 29289 2562 29290
= 70 3248
imp 29292 89
all 29293
imp 29294 89
= 601 2401
imp 29296 89
all 29297
imp 29298 89
= 601 8511
imp 29300 89
all 29301
imp 29302 89
mp 29268 5506 5506
intro 29304
intro 29305
mp 29270 5506 29306
intro 29307
dne 29308
mp 29265 5506 5506
intro 29310
intro 29311
mp 29267 29309 29312
intro 29313
dne 29314
spec 29264 17 29315
= 2864 2864
spec 29301 321 5506
refl 2864
law 29319
mp 29317 29318 29320
intro 29321
mp 29303 29316 29322
= 2869 2869
spec 29297 142 5506
refl 2869
law 29326
mp 29324 29325 29327
intro 29328
mp 29299 29323 29329
= 601 20847
imp 29331 89
all 29332
imp 29333 89
= 70 20847
imp 29335 89
all 29336
imp 29337 89
imp 613 3046
imp 2667 29339
imp 555 2991
imp 12383 29341
all 29342
spec 707 17 5506
spec 29343 5 29344
spec 29340 3248 29345
= 601 8447
imp 29347 89
all 29348
imp 29349 89
= 601 13584
imp 29351 89
all 29352
imp 29353 89
= 59 26538
imp 29355 89
all 29356
imp 29357 89
imp 29358 849
imp 29278 29359
= 70 8447
imp 29361 89
all 29362
imp 29363 89
all 29360
imp 29365 89
imp 29364 29366
= 70 13584
imp 29368 89
all 29369
imp 29370 89
imp 29367 89
imp 29372 89
imp 29371 29373
mp 29372 5506 5506
intro 29375
intro 29376
mp 29374 5506 29377
intro 29378
dne 29379
mp 29365 5506 5506
intro 29381
intro 29382
mp 29367 29380 29383
intro 29384
dne 29385
spec 29360 17 29386
mp 29354 29387 5506
mp 29350 29388 5506
mp 605 29346 29389
= 59 26536
imp 29391 89
all 29392
imp 29393 89
* 7735 1
= 29395 636
imp 29396 89
all 29397
imp 29398 89
imp 555 29399
= 25410 3113
imp 29401 89
all 29402
imp 29403 89
imp 555 29404
all 29405
spec 2835 127 5506
spec 29406 1 29407
spec 29400 142 29408
imp 5514 2854
imp 5555 29410
= 638 423
imp 29412 89
all 29413
imp 29414 89
all 29411
imp 29416 89
imp 29415 29417
= 638 429
imp 29419 89
all 29420
imp 29421 89
imp 29418 89
imp 29423 89
imp 29422 29424
mp 29423 5506 5506
intro 29426
intro 29427
mp 29425 5506 29428
intro 29429
dne 29430
mp 29416 5506 5506
intro 29432
intro 29433
mp 29418 29431 29434
intro 29435
dne 29436
spec 29411 1 29437
= 25276 13584
imp 29439 89
all 29440
imp 29441 89
imp 1540 89
imp 29399 555
imp 29443 29444
imp 21219 89
imp 29404 555
imp 29446 29447
all 29448
spec 2841 127 5506
spec 29449 1 29450
spec 29445 423 29451
mp 12433 29452 5506
= 1 669
refl 601
law 29455
subst 29454 601 5 5506 29456
mp 29371 5506 5506
intro 29458
intro 29459
mp 29374 5506 29460
intro 29461
dne 29462
subst 29278 5 601 29457 29463
mp 29442 29453 29464
mp 5514 29438 29465
= 25276 8447
imp 29467 89
all 29468
imp 29469 89
spec 29445 321 29451
mp 12433 29471 5506
mp 29364 5506 5506
intro 29473
intro 29474
mp 29367 29380 29475
intro 29476
dne 29477
subst 29358 5 601 29457 29478
mp 29470 29472 29479
mp 2854 29466 29480
mp 805 29409 29481
subst 29394 601 5 5506 29482
mp 29338 29390 29483
mp 29334 5506 29484
intro 29485
gen 29486
mp 612 29330 29487
intro 29488
dne 29489
mp 29295 5506 29490
intro 29491
gen 29492
mp 29273 29291 29493
intro 29494
dne 29495
mp 2878 5506 29496
intro 29497
= 1 2874
= 533 0
subst 2623 5 0 5506 8729
spec 49 17 5506
subst 29500 0 5 29501 29502
subst 29499 16067 0 29503 16199
spec 102 1 5506
subst 555 0 16067 29504 29505
mp 2878 5506 29506
intro 29507
mp 29246 29498 29508
intro 29509
dne 29510
intro 29511
intro 29512
intro 29513
gen 29514
gen 29515
gen 29516
gen 29517
gen 29518
mp 2886 29245 29519
intro 29520
spec 603 1 5506
= 142 208
imp 29523 89
all 29524
spec 213 127 5506
mp 12433 29526 5506
* 163 208
= 29528 235
* 161 208
* 127 208
= 29530 29531
= 161 127
imp 29532 29533
* 3355 208
= 29535 236
= 3355 5
imp 29536 29537
all 29538
spec 244 163 5506
spec 29539 17 29540
spec 29534 1 29541
* 161 1
= 29543 601
* 161 321
= 29545 1
* 2733 5
* 5421 17
= 29548 1
subst 29549 161 2869 26172 5506
* 5 3248
= 1 29548
* 3248 5
* 20847 17
= 29554 1
* 127 20845
* 142 2864
= 29557 1
* 2562 142
* 2869 1
* 17 671
= 29560 29561
spec 20960 127 20961
spec 29562 142 29563
* 163 142
= 29545 21188
refl 29565
law 29567
subst 29566 163 2562 6627 29568
= 1 29545
* 142 70
= 29543 29571
spec 25744 5 25745
spec 29572 142 29573
subst 29570 29565 29556 29574 29568
subst 29558 29565 29559 29569 29575
subst 29558 29559 29551 29564 29576
* 127 669
* 142 7735
= 29579 671
spec 24898 5 24899
refl 29578
law 29582
subst 29580 669 20845 29581 29583
* 20847 1
* 142 638
= 29585 29586
spec 25744 142 25745
spec 29587 5 29588
subst 29555 29578 29556 29584 29589
subst 29555 29556 29551 29577 29590
= 29548 6854
spec 24898 127 24899
refl 29547
law 29594
subst 29592 2733 3248 29593 29595
subst 29549 29553 29551 29591 29596
subst 29552 29547 29551 29597 29595
subst 29546 29559 29551 29564 29569
subst 29546 29551 29547 29598 29599
subst 29546 29547 2869 29550 29600
subst 29544 142 208 5506 29601
mp 29529 29542 29602
mp 6608 5506 29603
intro 29604
gen 29605
mp 29525 29527 29606
intro 29607
dne 29608
mp 552 29522 29609
intro 29610
mp 605 5506 29611
intro 29612
gen 29613
mp 2831 5506 29614
intro 29615
dne 29616
intro 29617
intro 29618
gen 29619
gen 29620
gen 29621
mp 2842 29521 29622
intro 29623
* 2733 1
= 29625 161
imp 29626 89
all 29627
imp 29628 89
spec 29627 1 5506
= 29547 1
* 142 163
= 29632 671
refl 25350
law 29634
subst 29633 70 5 5506 29635
* 1 2874
= 1 29632
= 29632 1
* 127 6854
* 142 2562
= 29641 1
* 1 786
* 5 2733
= 29644 59
refl 29643
law 29646
subst 29645 786 2874 20935 29647
* 533 17
spec 25732 17 25733
* 601 17
* 669 127
= 29652 533
refl 29651
law 29654
subst 29653 601 533 25736 29655
= 1 29652
spec 25278 17 25746
subst 29657 29651 29640 29658 29655
subst 29642 29651 29649 29656 29659
subst 29642 29649 29643 29650 29660
subst 29642 29643 29637 29648 29661
subst 29633 70 6854 8355 29635
subst 29639 29640 29637 29662 29663
subst 29638 25350 29637 29664 29635
= 29553 1
* 17 533
= 29556 1
* 6854 127
spec 25266 127 25267
* 70 127
= 29565 6624
refl 29671
law 29673
subst 29672 70 6854 8355 29674
= 1 29565
spec 20959 127 25281
subst 29676 29671 29667 29677 29674
subst 29668 29671 29669 29675 29678
subst 29668 29669 29637 29670 29679
= 29578 601
refl 25338
law 29682
subst 29681 601 533 25736 29683
* 3248 1
* 127 671
= 29685 29686
spec 25279 127 25280
spec 29687 1 29688
subst 29666 25338 29667 29684 29689
subst 29666 29667 29637 29680 29690
= 29547 64
refl 2828
law 29693
subst 29692 786 2874 20935 29694
subst 29631 25337 29637 29691 29695
subst 29631 29637 25350 29665 29696
subst 29631 25350 163 29636 29697
mp 2829 29630 29698
intro 29699
mp 29629 5506 29700
intro 29701
gen 29702
mp 554 5506 29703
intro 29704
dne 29705
intro 29706
gen 29707
gen 29708
gen 29709
mp 2836 29624 29710
intro 29711
imp 805 2642
all 29713
imp 29714 89
imp 569 29715
imp 29716 89
imp 29717 89
imp 915 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
imp 27289 29723
imp 27930 2821
all 29725
spec 2824 5 5506
spec 29726 5 29727
spec 29724 1 29728
mp 3157 29729 27911
gen 29730
gen 29731
mp 2827 29712 29732
intro 29733
= 25 258
imp 29735 89
all 29736
imp 29737 89
imp 29738 2821
all 29739
all 29740
imp 2824 29741
all 29742
imp 28861 2821
all 29744
all 29745
ind 2824
imp 849 2580
all 29748
imp 29749 89
imp 92 29750
imp 29751 89
imp 29752 89
imp 569 29753
imp 29754 89
spec 2819 1 5506
imp 849 849
imp 569 29757
all 29758
imp 29759 89
imp 26255 29760
imp 29761 89
imp 29762 89
imp 555 29763
imp 29764 89
spec 599 5 5506
mp 28861 29766 5506
subst 2623 5 0 29767 8729
spec 2588 1 5506
subst 29765 0 5 29768 29769
mp 29755 29756 29770
intro 29771
intro 29772
gen 29773
gen 29774
mp 29746 29747 29775
imp 2470 586
= 2606 17
imp 29778 89
all 29779
imp 29780 89
imp 29781 89
imp 856 29782
imp 29783 89
imp 911 29784
imp 29785 89
imp 29777 29786
imp 29787 89
imp 29788 89
all 29789
spec 2640 1 5506
spec 2639 5 29791
imp 2812 89
all 29793
imp 29794 89
imp 2690 89
all 29796
imp 5810 2821
imp 23140 2821
all 29799
spec 29800 1 5506
spec 29798 17 29801
spec 756 127 24092
= 128 319
imp 29804 89
all 29805
imp 29806 89
imp 977 201
imp 2792 29808
spec 22822 17 22823
spec 29809 258 29810
mp 29785 5506 5506
intro 29812
intro 29813
mp 29787 5506 29814
intro 29815
dne 29816
= 0 17
imp 29818 89
= 2 127
imp 29820 89
all 29821
imp 29822 89
spec 6272 17 6273
spec 112 17 5506
mp 29823 29824 29825
subst 206 0 17 5506 6278
mp 2470 5506 29827
intro 29828
mp 29819 29826 29829
mp 911 29817 29830
mp 856 5506 5506
intro 29832
intro 29833
mp 29783 29831 29834
intro 29835
dne 29836
mp 856 29811 29837
mp 29807 29838 5506
mp 10721 29803 29839
mp 801 29802 29840
imp 2854 2674
all 29842
imp 29843 89
imp 915 29844
imp 29845 89
imp 29846 89
imp 805 29847
imp 29848 89
imp 29849 89
all 29850
imp 29851 89
spec 29850 1 5506
= 17 127
imp 1540 29854
+ 638 127
= 29856 142
imp 29857 89
all 29858
imp 29859 89
imp 29860 89
imp 2732 29861
imp 29862 89
imp 5566 29863
imp 29864 89
imp 29855 29865
imp 29866 89
imp 2854 569
imp 915 29868
all 29869
imp 29870 89
imp 805 29871
imp 29872 89
imp 29873 89
imp 849 29874
imp 29875 89
imp 29876 29849
imp 29867 29877
= 5 142
imp 21219 29879
+ 3115 17
= 29881 321
imp 29882 89
all 29883
imp 29884 89
imp 29885 89
imp 1024 29886
imp 29887 89
imp 6100 29888
imp 29889 89
imp 29880 29890
imp 29891 89
imp 5514 569
imp 849 29893
all 29894
imp 29895 89
imp 2854 29896
imp 29897 89
imp 29898 89
imp 569 29899
imp 29900 89
imp 5514 29868
all 29902
imp 29903 89
imp 805 29904
imp 29905 89
imp 29906 89
imp 2854 29907
imp 29908 89
imp 29901 29909
imp 29892 29910
all 29911
imp 21260 2787
+ 3448 17
= 29914 127
imp 29915 89
all 29916
imp 29917 89
imp 29918 89
imp 485 29919
imp 29920 89
imp 6122 29921
imp 29922 89
imp 29913 29923
imp 29924 89
imp 5555 569
imp 849 29926
all 29927
imp 29928 89
imp 5514 29929
imp 29930 89
imp 29931 89
imp 569 29932
imp 29933 89
imp 5555 2651
all 29935
imp 29936 89
imp 849 29937
imp 29938 89
imp 29939 89
imp 5514 29940
imp 29941 89
imp 29934 29942
imp 29925 29943
all 29944
all 29945
spec 2817 127 5506
spec 29946 17 29947
spec 29912 5 29948
spec 29878 1 29949
mp 2804 29950 5506
mp 2690 29951 5506
mp 2812 29853 29952
intro 29953
mp 29852 5506 29954
intro 29955
gen 29956
mp 29797 29841 29957
intro 29958
dne 29959
mp 29795 5506 29960
intro 29961
gen 29962
mp 29790 29792 29963
intro 29964
dne 29965
mp 2821 5506 29966
intro 29967
subst 29765 0 5 29501 29769
mp 29755 29756 29969
intro 29970
mp 2821 5506 29971
intro 29972
mp 29246 29968 29973
intro 29974
dne 29975
intro 29976
gen 29977
gen 29978
intro 29979
gen 29980
mp 29743 29776 29981
mp 2825 29734 29982
intro 29983
imp 805 29868
all 29985
imp 29986 89
imp 805 29987
imp 29988 89
imp 29989 89
imp 915 29990
imp 29991 89
imp 29992 29849
imp 2854 2642
all 29994
imp 29995 89
imp 569 29996
imp 29997 89
imp 29998 89
imp 805 29999
imp 30000 89
imp 849 29868
all 30002
imp 30003 89
imp 805 30004
imp 30005 89
imp 30006 89
imp 569 30007
imp 30008 89
imp 30001 30009
all 30010
spec 2662 17 5506
spec 30011 127 30012
spec 29993 1 30013
= 647 9032
imp 30015 89
all 30016
imp 30017 89
imp 30018 89
all 30019
imp 30020 89
= 8763 8408
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
all 30026
imp 30027 89
imp 29876 29992
imp 30028 30029
imp 805 29893
all 30031
imp 30032 89
imp 2854 30033
imp 30034 89
imp 30035 89
imp 915 30036
imp 30037 89
imp 30038 29901
imp 8796 30039
all 30040
imp 915 29926
all 30042
imp 30043 89
imp 5514 30044
imp 30045 89
imp 30046 89
imp 849 30047
imp 30048 89
imp 30049 29934
imp 8318 30050
all 30051
all 30052
spec 2695 127 5506
spec 30053 5 30054
spec 30041 17 30055
spec 30030 1 30056
imp 1540 2604
+ 638 5
= 30059 142
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
imp 2742 30064
imp 30065 89
imp 5566 30066
imp 30067 89
imp 30058 30068
imp 30069 89
imp 30070 8415
imp 1774 5151
= 2625 321
imp 30073 89
all 30074
imp 30075 89
imp 30076 89
imp 315 30077
imp 30078 89
imp 747 30079
imp 30080 89
imp 30072 30081
imp 30082 89
= 624 26448
imp 30084 89
all 30085
imp 30086 89
imp 30087 89
all 30088
imp 30089 89
imp 30083 30090
all 30091
spec 2784 17 5506
spec 30092 127 30093
spec 30071 5 30094
mp 2804 30095 5506
mp 30021 30057 30096
mp 2690 30097 5506
mp 2682 30014 30098
intro 30099
intro 30100
gen 30101
gen 30102
gen 30103
gen 30104
mp 2818 29984 30105
intro 30106
imp 2470 206
= 6255 142
imp 30109 89
imp 2701 30110
imp 30111 89
imp 30112 89
all 30113
imp 30114 89
imp 911 30115
imp 30116 89
imp 30108 30117
imp 30118 89
imp 30119 89
all 30120
= 2590 321
imp 30122 89
imp 856 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 747 30128
imp 30129 89
imp 2719 30130
imp 30131 89
imp 30132 89
all 30133
imp 30134 89
spec 2727 17 5506
spec 30135 5 30136
+ 321 671
= 670 30138
imp 30139 89
all 30140
imp 30141 89
imp 30142 89
all 30143
imp 30144 89
spec 30143 1 5506
+ 127 27741
= 27743 30147
spec 2776 0 5506
= 624 1
+ 163 17
= 30151 1
+ 142 16855
= 1 30153
= 30153 1
= 30153 143
mul0 17
law 30157
refl 30147
law 30159
subst 30156 27741 0 30158 30160
subst 30155 9005 127 10565 30161
subst 30154 30147 127 30162 30160
= 5 127
imp 2470 30164
+ 601 17
= 30166 142
imp 30167 89
all 30168
imp 30169 89
imp 30170 89
imp 1080 30171
imp 30172 89
imp 911 30173
imp 30174 89
imp 30165 30175
imp 30176 89
imp 2786 1774
= 162 321
imp 30179 89
imp 2742 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 797 30185
imp 30186 89
imp 30178 30187
imp 30188 89
imp 2786 5151
+ 671 5
= 30191 321
imp 30192 89
all 30193
imp 30194 89
imp 30195 89
imp 2701 30196
imp 30197 89
imp 797 30198
imp 30199 89
imp 30190 30200
imp 30201 89
imp 30202 30109
imp 30189 30203
imp 1540 1774
+ 7735 1
= 30206 423
imp 30207 89
imp 3686 30208
imp 30209 89
imp 30210 89
all 30211
imp 30212 89
imp 5566 30213
imp 30214 89
imp 30205 30215
imp 30216 89
imp 1540 2944
= 30059 423
imp 30219 89
all 30220
imp 30221 89
imp 30222 89
imp 2742 30223
imp 30224 89
imp 5566 30225
imp 30226 89
imp 30218 30227
imp 30228 89
imp 30229 2744
imp 30217 30230
all 30231
= 2702 429
imp 30233 89
imp 2701 30234
imp 30235 89
imp 30236 89
all 30237
imp 30238 89
imp 911 30239
imp 30240 89
imp 2697 30241
imp 30242 89
imp 2470 5515
= 2606 429
imp 30245 89
all 30246
imp 30247 89
imp 30248 89
imp 856 30249
imp 30250 89
imp 911 30251
imp 30252 89
imp 30244 30253
imp 30254 89
= 2590 423
imp 30255 30256
imp 30243 30257
all 30258
all 30259
spec 2772 127 5506
spec 30260 17 30261
spec 30232 1 30262
spec 30204 5 30263
mp 30119 30264 5506
mp 30177 30265 5506
subst 30152 127 30147 30163 30266
+ 6854 5
= 1 30151
= 30151 42
refl 2625
law 30271
subst 30270 70 6854 8355 30272
subst 30269 2625 30268 30273 30272
+ 5 6854
spec 5914 6854 5915
= 624 25
refl 27743
law 30278
subst 30277 70 6854 8355 30279
subst 30150 30275 30268 30276 30280
subst 30150 30268 2625 30274 30281
subst 30150 2625 30147 30267 30282
mp 30148 30149 30283
intro 30284
mp 2778 30146 30285
intro 30286
mp 30145 5506 30287
intro 30288
gen 30289
mp 30121 30137 30290
intro 30291
dne 30292
intro 30293
gen 30294
gen 30295
gen 30296
mp 2785 30107 30297
intro 30298
imp 2786 2470
+ 2733 1
= 30301 321
imp 30302 89
imp 2742 30303
imp 30304 89
imp 30305 89
all 30306
imp 30307 89
imp 797 30308
imp 30309 89
imp 30300 30310
imp 30311 89
imp 30202 2706
imp 30312 30313
imp 797 30314
imp 30229 2747
imp 30217 30316
imp 5566 30317
all 30318
imp 30256 89
imp 856 30320
imp 30321 89
imp 30255 30322
imp 30243 30323
imp 911 30324
all 30325
all 30326
spec 2766 127 5506
spec 30327 17 30328
spec 30319 5 30329
spec 30315 1 30330
mp 911 30331 29830
mp 2713 30332 5506
mp 2617 30333 5506
mp 2591 5506 5506
intro 30335
intro 30336
mp 2593 30334 30337
intro 30338
dne 30339
mp 2591 5506 30340
intro 30341
= 876 1
mp 2605 5506 5506
intro 30344
intro 30345
mp 2616 5506 30346
intro 30347
dne 30348
mp 2470 30349 5506
spec 3 1 5506
= 876 13
= 786 1
* 0 5
spec 49 5 5506
= 786 6854
subst 30356 17 0 5506 29091
subst 30353 30354 0 30355 30357
refl 2590
law 30359
subst 30352 69 0 30358 30360
subst 30343 2 1 30351 30361
subst 30343 1 127 30350 30362
mp 2591 5506 30363
intro 30364
mp 2837 30342 30365
intro 30366
dne 30367
intro 30368
intro 30369
gen 30370
gen 30371
gen 30372
gen 30373
mp 2773 30299 30374
intro 30375
mp 2710 5506 5506
intro 30377
intro 30378
mp 2712 5506 30379
intro 30380
dne 30381
mp 911 30382 5506
= 876 142
imp 30384 89
imp 2792 30385
imp 30386 89
= 2793 321
imp 30388 89
all 30389
imp 30390 89
imp 30391 89
imp 2792 30392
imp 30393 89
imp 2732 30389
imp 30395 89
+ 5421 1
= 30397 423
imp 30398 89
imp 3686 30399
imp 30400 89
imp 2787 89
imp 13646 30402
+ 2733 5
= 30404 321
imp 30405 89
imp 929 30406
imp 30407 89
+ 5421 17
= 30409 423
imp 30410 89
imp 5542 30411
imp 30412 89
+ 636 1
= 30414 423
imp 30415 89
imp 3686 30416
imp 30417 89
= 142 5
imp 30419 2750
imp 30420 89
imp 30418 30421
imp 30413 30422
= 320 429
imp 30424 89
all 30425
imp 30426 89
+ 6921 127
= 30428 429
imp 30429 89
imp 30427 30430
imp 30431 89
+ 3113 1
= 30433 429
imp 30434 89
imp 4094 30435
imp 30436 89
= 321 5
imp 13646 89
imp 30438 30439
imp 30440 89
imp 30437 30441
imp 30432 30442
all 30443
+ 5413 17
= 30445 486
imp 30446 89
imp 28066 30447
imp 30448 89
+ 3446 1
= 30450 486
imp 30451 89
imp 10754 30452
imp 30453 89
= 423 5
imp 30455 2750
imp 30456 89
imp 30454 30457
imp 30449 30458
all 30459
all 30460
* 486 127
+ 30462 17
= 30463 1063
imp 30464 89
imp 28110 30465
imp 30466 89
+ 5522 1
= 30468 1063
imp 30469 89
imp 10758 30470
imp 30471 89
imp 30472 2752
imp 30467 30473
all 30474
all 30475
all 30476
= 2734 1342
imp 30478 89
imp 2732 30479
imp 30480 89
= 2743 1342
imp 30482 89
imp 2742 30483
imp 30484 89
imp 30485 2752
imp 30481 30486
all 30487
all 30488
all 30489
all 30490
spec 2759 321 5506
spec 30491 142 30492
spec 30477 127 30493
spec 30461 5 30494
spec 30444 1 30495
spec 30423 17 30496
mp 30408 30497 5506
mp 30396 30498 5506
mp 2787 5506 5506
intro 30500
intro 30501
mp 30403 30499 30502
intro 30503
dne 30504
subst 30401 5 17 30505 5506
intro 30506
mp 2732 5506 5506
mp 30388 30508 5506
intro 30509
mp 30396 30507 30510
mp 2738 5506 30511
intro 30512
gen 30513
mp 30390 5506 30514
intro 30515
dne 30516
intro 30517
mp 30391 5506 5506
intro 30519
intro 30520
mp 30393 5506 30521
intro 30522
dne 30523
mp 30391 30518 30524
intro 30525
mp 2792 5506 5506
intro 30527
intro 30528
mp 30393 5506 30529
intro 30530
dne 30531
mp 2792 30526 30532
intro 30533
imp 2786 29879
imp 797 30394
imp 30536 89
imp 30535 30537
mp 30536 5506 5506
intro 30539
intro 30540
mp 30538 5506 30541
intro 30542
dne 30543
mp 797 30544 5506
mp 30394 30534 30545
intro 30546
mp 2703 5506 5506
intro 30548
intro 30549
mp 2705 5506 30550
intro 30551
dne 30552
mp 2703 30547 30553
intro 30554
mp 2705 5506 6654
intro 30556
dne 30557
mp 2701 30555 30558
intro 30559
mp 2706 30560 5506
mp 30387 5506 30561
intro 30562
gen 30563
mp 2708 30383 30564
intro 30565
dne 30566
intro 30567
intro 30568
intro 30569
gen 30570
gen 30571
gen 30572
gen 30573
mp 2767 30376 30574
intro 30575
= 321 208
imp 30577 89
all 30578
spec 251 142 5506
= 246 258
imp 30581 89
all 30582
imp 30583 89
imp 24021 250
imp 12186 30585
spec 5900 183 5901
spec 30586 142 30587
imp 112 256
spec 190 0 5506
spec 30589 17 30590
mp 29823 30591 29825
mp 30584 30588 30592
intro 30508
intro 30594
mp 2737 5506 30595
intro 30596
dne 30597
mp 2732 30593 30598
mp 5566 30580 30599
imp 2748 89
imp 16007 30601
imp 30602 89
= 320 6
imp 30604 89
all 30605
imp 30606 89
* 208 142
+ 30608 127
= 30609 423
imp 30610 89
imp 30607 30611
imp 30612 89
* 208 17
+ 30614 5
= 30615 423
imp 30616 89
imp 188 30617
imp 30618 89
= 8 423
imp 30620 89
all 30621
imp 30622 89
imp 30623 10325
imp 24659 30624
spec 229 142 5506
spec 30625 17 30626
= 453 183
imp 30628 89
all 30629
imp 30630 89
* 6 127
+ 30632 17
= 30633 429
+ 58 142
= 30635 429
imp 30636 801
imp 30634 30637
imp 30631 30638
+ 713 127
= 30640 486
+ 1175 321
= 30642 486
imp 30643 219
imp 30641 30644
imp 2219 30645
all 30646
+ 8450 142
= 30648 1063
= 346 1063
imp 30650 219
imp 30649 30651
imp 1885 30652
all 30653
all 30654
= 328 1342
= 331 1342
imp 30657 219
imp 30656 30658
imp 326 30659
all 30660
all 30661
all 30662
= 328 1473
= 331 1473
imp 30665 219
imp 30664 30666
imp 326 30667
all 30668
all 30669
all 30670
all 30671
spec 340 423 5506
spec 30672 1 30673
spec 30663 5 30674
spec 30655 127 30675
spec 30647 17 30676
spec 30639 142 30677
mp 188 30678 5506
mp 30616 30679 5506
mp 30610 30680 5506
mp 27967 30627 30681
= 1350 183
imp 30683 89
all 30684
imp 30685 89
* 6 321
+ 30687 142
= 30688 429
+ 58 17
= 30690 429
imp 30691 30623
imp 30689 30692
imp 30686 30693
= 4615 258
imp 30695 89
all 30696
imp 30697 89
+ 713 321
= 30699 486
+ 1175 127
= 30701 486
imp 30702 219
imp 30700 30703
imp 30698 30704
all 30705
= 1535 319
imp 30707 89
all 30708
imp 30709 89
+ 8450 423
= 30711 1063
imp 30712 30651
imp 30710 30713
all 30714
all 30715
spec 30663 127 30674
spec 30716 5 30717
spec 30706 142 30718
spec 30694 17 30719
mp 30607 30720 5506
mp 30610 30721 5506
mp 30616 30722 5506
mp 23111 30682 30723
mp 16007 5506 30724
+ 30608 5
= 30609 30726
= 10554 42
imp 30728 16007
= 20017 13
imp 30730 30438
all 30731
spec 46 127 5506
spec 30732 5 30733
spec 30729 30608 30734
= 30688 1
= 30633 30690
subst 2944 142 17 30724 10538
refl 30615
law 30739
subst 30737 17 142 30738 30740
= 1 30633
subst 30742 30615 423 5506 30740
subst 16065 30615 30726 30741 30743
subst 30736 423 30726 30744 5506
mp 30727 30735 30745
mp 2748 30725 30746
intro 30747
intro 30748
mp 30616 5506 5506
intro 30750
intro 30751
mp 30618 5506 30752
intro 30753
dne 30754
mp 30616 30749 30755
intro 30756
mp 188 5506 5506
intro 30758
intro 30759
mp 30618 5506 30760
intro 30761
dne 30762
mp 188 30757 30763
intro 30764
+ 533 17
= 30766 429
imp 30767 89
imp 22819 30768
imp 30769 89
subst 30770 321 208 5506 5506
mp 30619 30765 30771
intro 30772
mp 30610 5506 5506
intro 30774
intro 30775
mp 30612 5506 30776
intro 30777
dne 30778
mp 30610 30773 30779
intro 30780
mp 30607 5506 5506
intro 30782
intro 30783
mp 30612 5506 30784
intro 30785
dne 30786
mp 30607 30781 30787
intro 30788
+ 21188 142
= 30790 429
imp 30791 89
imp 12140 30792
imp 30793 89
subst 30794 321 208 5506 5506
mp 30613 30789 30795
mp 30603 5506 30796
intro 30797
gen 30798
mp 30579 30600 30799
intro 30800
dne 30801
intro 30802
intro 30803
gen 30804
gen 30805
gen 30806
gen 30807
gen 30808
gen 30809
mp 2760 30576 30810
intro 30811
= 2590 142
imp 30813 89
imp 856 30814
imp 30815 89
imp 30816 89
all 30817
imp 30818 89
imp 30819 89
all 30820
imp 30821 89
imp 250 30822
spec 2602 5 5506
spec 30823 1 30824
mp 250 30825 6282
imp 30121 89
imp 2786 206
imp 2747 89
all 30829
imp 30830 89
imp 797 30831
imp 30832 89
imp 30828 30833
imp 30834 89
imp 30835 89
all 30836
imp 30837 89
spec 30836 5 5506
imp 2706 30312
imp 2747 30217
all 30841
imp 30322 30243
all 30843
all 30844
spec 2717 127 5506
spec 30845 17 30846
spec 30842 5 30847
spec 30840 1 30848
mp 2594 30849 5506
mp 2713 30839 30850
intro 30851
mp 30838 5506 30852
intro 30853
gen 30854
mp 2596 5506 30855
intro 30856
dne 30857
mp 30827 5506 30858
intro 30859
gen 30860
mp 2599 30826 30861
intro 30862
dne 30863
mp 2726 5506 30864
intro 30865
imp 206 1338
+ 3183 1
= 30868 17
imp 30869 89
imp 315 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 250 30875
imp 30876 89
imp 30867 30877
imp 30878 89
spec 2724 0 5506
intro 6278
mp 30867 5506 30881
spec 12474 1 12475
mp 250 30883 5506
mp 6269 30884 6614
intro 30885
dne 30886
intro 30887
mp 30876 30882 30888
intro 30889
mp 30879 30880 30890
intro 30891
mp 2726 5506 30892
intro 30893
mp 207 30866 30894
intro 30895
dne 30896
gen 30897
gen 30898
mp 2728 30812 30899
intro 30900
spec 12474 17 12475
= 246 183
imp 30903 89
all 30904
imp 30905 89
imp 201 250
imp 30906 30907
spec 5900 208 5901
spec 30908 17 30909
spec 30589 1 30590
mp 112 30911 6275
mp 256 30910 30912
mp 2593 5506 29834
intro 30914
dne 30915
mp 856 30913 30916
mp 911 30902 30917
subst 2604 17 0 5506 10541
mp 29818 30918 30919
intro 30920
dne 30921
intro 30922
mp 2697 5506 30923
spec 2707 1 5506
mp 2594 30925 5506
intro 30926
intro 30927
mp 2710 30924 30928
intro 30929
intro 30930
gen 30931
gen 30932
gen 30933
gen 30934
mp 2718 30901 30935
intro 30936
+ 127 69
+ 0 70
= 30938 30939
imp 30940 89
all 30941
imp 30942 89
imp 30943 89
all 30944
imp 30945 89
spec 634 1 5506
spec 633 5 30947
= 5481 30939
imp 30949 89
all 30950
imp 30951 89
imp 30952 89
all 30953
imp 30954 89
= 30938 3264
imp 30956 89
all 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
+ 142 163
= 30963 26423
imp 30964 89
all 30965
imp 30966 89
imp 30967 89
all 30968
imp 30969 89
= 30963 3073
imp 30971 89
all 30972
imp 30973 89
imp 30974 89
all 30975
imp 30976 89
imp 26422 30977
imp 30970 30978
+ 321 669
= 30980 681
imp 30981 89
all 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
= 30980 672
imp 30988 89
all 30989
imp 30990 89
imp 30991 89
all 30992
imp 30993 89
imp 679 30994
imp 30987 30995
all 30996
spec 667 1 5506
spec 666 5 30998
spec 30997 17 30999
spec 30979 0 31000
+ 127 70
= 5481 31002
imp 31003 89
all 31004
imp 31005 89
imp 31006 89
all 31007
imp 31008 89
spec 26431 5 26433
= 70 321
imp 31011 89
all 31012
imp 31013 89
imp 26870 26422
imp 31014 31015
= 601 423
imp 31017 89
all 31018
imp 31019 89
imp 8804 679
imp 31020 31021
all 31022
spec 2672 1 5506
spec 2671 127 31024
spec 31023 17 31025
spec 31016 5 31026
mp 2679 5506 5506
intro 31028
intro 31029
mp 2681 5506 31030
intro 31031
dne 31032
mp 915 5506 5506
intro 31034
intro 31035
mp 2678 31033 31036
intro 31037
dne 31038
mp 915 31027 31039
mp 646 31040 5506
mp 31009 31010 31041
mp 30962 31001 31042
spec 694 1 5506
spec 693 17 31044
mp 849 5506 5506
intro 31046
intro 31047
mp 2681 5506 31048
intro 31049
dne 31050
mp 849 31045 31051
mp 30955 31043 31052
mp 30946 30948 31053
mp 569 5506 31054
mp 915 5506 31039
imp 2854 849
imp 805 31057
all 31058
imp 31059 89
imp 31014 31060
imp 31061 89
imp 31062 89
imp 29209 31063
mp 31062 5506 5506
intro 31065
intro 31066
mp 31064 5506 31067
intro 31068
dne 31069
mp 31059 5506 5506
intro 31071
intro 31072
mp 31061 31070 31073
intro 31074
dne 31075
spec 31058 1 31076
= 3263 30939
imp 31078 89
all 31079
imp 31080 89
imp 31081 89
all 31082
imp 31083 89
spec 633 127 30947
= 26657 3073
imp 31086 89
all 31087
imp 31088 89
imp 31089 89
all 31090
imp 31091 89
imp 26422 31092
imp 26664 31093
= 26670 681
imp 31095 89
all 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
= 26670 672
imp 31102 89
all 31103
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
imp 679 31108
imp 31101 31109
all 31110
spec 666 127 30998
spec 31111 17 31112
spec 31094 0 31113
= 70 423
imp 31115 89
all 31116
imp 31117 89
imp 8811 26422
imp 31118 31119
= 601 429
imp 31121 89
all 31122
imp 31123 89
imp 7414 679
imp 31124 31125
all 31126
spec 2671 142 31024
spec 31127 17 31128
spec 31120 127 31129
mp 805 31130 5506
= 25060 8797
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
all 31136
imp 31137 89
= 3447 9065
imp 31139 89
all 31140
imp 31141 89
imp 31142 89
all 31143
imp 31144 89
imp 31138 31145
= 5523 8311
imp 31147 89
all 31148
imp 31149 89
imp 31150 89
all 31151
imp 31152 89
imp 7414 31153
all 31154
spec 691 142 5506
spec 31155 127 31156
spec 31146 17 31157
mp 3123 31158 5506
mp 30028 31131 31159
mp 26415 26434 31160
mp 3271 31114 31161
mp 849 31045 5506
mp 30955 31162 31163
mp 31084 31085 31164
mp 915 31077 31165
mp 805 31166 5506
intro 31167
intro 31168
gen 31169
mp 2684 31056 31170
intro 31171
mp 2687 31055 31172
intro 31173
intro 31174
intro 31175
gen 31176
gen 31177
gen 31178
gen 31179
mp 2696 30937 31180
intro 31181
= 8789 24825
imp 31183 89
all 31184
imp 31185 89
imp 31186 89
all 31187
imp 31188 89
= 10187 10579
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
* 429 786
+ 321 31197
= 31198 24825
imp 31199 89
all 31200
imp 31201 89
spec 31194 69 5506
* 423 69
+ 142 31204
+ 127 25411
= 31205 31206
spec 31200 70 5506
= 31198 1
* 7752 5
+ 142 31210
* 7997 17
+ 321 31212
= 31213 1
+ 127 25410
* 7997 5
+ 142 31216
= 31217 1
* 1 25325
+ 31219 127
* 429 163
+ 142 31221
= 1 31222
= 31222 1
+ 127 31219
spec 10555 31219 10556
= 31222 143
= 31221 1
* 423 6854
* 429 2562
= 31230 1
* 1 7752
* 5 7997
= 31233 59
spec 13637 17 13638
refl 31232
law 31236
subst 31234 7752 25325 31235 31237
* 24772 17
* 430 1
* 5 3448
= 31240 31241
spec 85 423 20903
spec 31242 17 31243
* 3115 17
* 3446 127
= 31246 533
spec 13637 1 13638
refl 31245
law 31249
subst 31247 3115 24772 31248 31250
= 1 31246
* 5522 1
* 486 59
= 31253 31254
all 31255
spec 86 423 5506
spec 31256 1 31257
spec 25233 17 31258
subst 31252 31245 31229 31259 31250
subst 31231 31245 31239 31251 31260
subst 31231 31239 31232 31244 31261
subst 31231 31232 31219 31238 31262
= 31221 3448
refl 25411
law 31265
subst 31264 70 6854 8355 31266
subst 31228 31229 31219 31263 31267
refl 31206
law 31269
subst 31227 25411 31219 31268 31270
subst 31224 31225 31220 31226 31271
subst 31223 31206 31220 31272 31270
= 31217 143
= 31216 1
* 8542 5
= 31276 1
* 17 24772
* 127 430
= 31279 1
* 6854 423
spec 25266 423 25267
* 70 423
* 163 429
= 31284 13636
refl 31283
law 31286
subst 31285 70 6854 8355 31287
= 1 31284
spec 20959 423 25281
subst 31289 31283 31278 31290 31287
subst 31280 31283 31281 31288 31291
subst 31280 31281 31219 31282 31292
* 127 3446
= 31294 601
refl 25399
law 31296
subst 31295 3115 24772 31248 31297
* 127 3448
= 26189 31299
spec 25279 423 25280
spec 31300 1 31301
subst 31277 25399 31278 31298 31302
subst 31277 31278 31219 31293 31303
= 31216 64
refl 25410
law 31306
subst 31305 7752 25325 31235 31307
subst 31275 25398 31219 31304 31308
refl 31215
law 31310
subst 31274 25410 31219 31309 31311
subst 31218 31225 31220 31226 31312
subst 31218 31220 31206 31273 31313
+ 142 64
= 8763 31315
= 1 7997
refl 7752
law 31318
subst 31317 7752 321 5506 31319
subst 31316 321 7752 31320 25307
subst 25302 31215 31206 31314 31321
subst 25367 639 31206 31322 5506
+ 321 6854
= 31213 31324
refl 31211
law 31326
subst 31325 7752 321 5506 31327
subst 31214 637 31206 31323 31328
* 5 25325
+ 31330 142
= 1 31213
+ 142 31330
spec 25369 31330 25370
= 31213 2951
= 31212 1
* 25325 5
* 8542 17
= 31338 1
* 17 2437
* 127 26137
= 31341 1
* 16067 423
spec 25339 423 25340
* 69 423
* 786 429
= 31346 13636
refl 31345
law 31348
subst 31347 69 16067 25345 31349
= 1 31346
spec 25351 423 25352
subst 31351 31345 31340 31352 31349
subst 31342 31345 31343 31350 31353
subst 31342 31343 31330 31344 31354
* 17 3113
* 127 25087
= 31357 601
spec 13637 5 13638
refl 31356
law 31360
subst 31358 3113 2437 31359 31361
spec 31300 5 31301
subst 31339 31356 31340 31362 31363
subst 31339 31340 31330 31355 31364
= 31212 6854
refl 31210
law 31367
subst 31366 7752 25325 31235 31368
subst 31336 31337 31330 31365 31369
subst 31335 31210 31330 31370 31327
subst 31214 31333 31331 31334 31371
subst 31332 31211 31331 31372 31327
= 31198 2951
= 31197 1
* 423 16067
* 429 2874
= 31377 1
* 5 7752
* 17 7997
= 31380 70
refl 31379
law 31382
subst 31381 7752 25325 31235 31383
* 2437 17
* 17 3448
= 26140 31386
spec 20960 423 20961
spec 31387 17 31388
* 3113 17
* 25087 127
= 31391 533
refl 31390
law 31393
subst 31392 3113 2437 31359 31394
= 1 31391
* 25087 1
* 429 70
= 31397 31398
spec 31256 5 31257
spec 31399 17 31400
subst 31396 31390 31376 31401 31394
subst 31378 31390 31385 31395 31402
subst 31378 31385 31379 31389 31403
subst 31378 31379 31330 31384 31404
= 31197 3448
refl 31204
law 31407
subst 31406 69 16067 25345 31408
subst 31375 31376 31330 31405 31409
refl 31205
law 31411
subst 31374 31204 31330 31410 31412
subst 31209 31333 31331 31334 31413
subst 31209 31331 31211 31373 31414
subst 31209 31211 31206 31329 31415
mp 31207 31208 31416
intro 31417
mp 31202 31203 31418
intro 31419
mp 31196 5506 31420
intro 31421
gen 31422
mp 642 5506 31423
intro 31424
dne 31425
mp 31189 5506 31426
intro 31427
gen 31428
mp 645 5506 31429
intro 31430
dne 31431
mp 26494 5506 31432
intro 31433
gen 31434
mp 2666 5506 31435
intro 31436
dne 31437
intro 31438
intro 31439
gen 31440
gen 31441
gen 31442
gen 31443
mp 2673 31182 31444
intro 31445
mp 2647 5506 5506
intro 31447
intro 31448
mp 2649 5506 31449
intro 31450
dne 31451
mp 569 5506 5506
intro 31453
intro 31454
mp 2646 31452 31455
intro 31456
dne 31457
mp 569 5506 31458
mp 2649 5506 31048
intro 31460
dne 31461
mp 849 5506 31462
imp 915 849
imp 805 31464
all 31465
imp 31466 89
imp 29096 31467
imp 31468 89
imp 31469 89
imp 29209 31470
mp 31469 5506 5506
intro 31472
intro 31473
mp 31471 5506 31474
intro 31475
dne 31476
mp 31466 5506 5506
intro 31478
intro 31479
mp 31468 31477 31480
intro 31481
dne 31482
spec 31465 1 31483
mp 915 31484 5506
mp 849 31485 5506
intro 31486
intro 31487
gen 31488
mp 2653 31463 31489
intro 31490
mp 2656 31459 31491
intro 31492
intro 31493
gen 31494
gen 31495
gen 31496
mp 2663 31446 31497
intro 31498
imp 2617 89
all 31500
imp 31501 89
imp 30202 89
all 31503
imp 31504 89
spec 31503 1 5506
imp 2706 30202
imp 2747 30229
all 31508
imp 30322 30255
all 31510
all 31511
spec 2621 127 5506
spec 31512 17 31513
spec 31509 5 31514
spec 31507 1 31515
mp 2594 31516 5506
mp 2617 31506 31517
intro 31518
mp 31505 5506 31519
intro 31520
gen 31521
mp 2596 5506 31522
intro 31523
dne 31524
mp 31502 5506 31525
intro 31526
gen 31527
mp 2599 30826 31528
intro 31529
dne 31530
mp 2639 5506 31531
intro 31532
= 5 5
imp 206 31534
+ 59 17
= 31536 17
imp 31537 89
all 31538
imp 31539 89
imp 31540 89
imp 201 31541
imp 31542 89
imp 250 31543
imp 31544 89
imp 31535 31545
imp 31546 89
spec 2637 5 5506
intro 8729
mp 31535 5506 31549
mp 31544 31550 30888
intro 31551
mp 31547 31548 31552
intro 31553
mp 2639 5506 31554
intro 31555
mp 207 31533 31556
intro 31557
dne 31558
gen 31559
gen 31560
mp 2641 31499 31561
intro 31562
mp 2605 5506 30923
mp 856 5506 30916
spec 2608 5 5506
mp 2593 5506 30337
intro 31567
dne 31568
mp 2591 31566 31569
intro 31570
mp 2610 31565 31571
intro 31572
intro 31573
mp 2614 31564 31574
intro 31575
intro 31576
gen 31577
gen 31578
gen 31579
gen 31580
mp 2622 31563 31581
intro 31582
spec 251 1 5506
mp 250 31584 5506
imp 30115 89
all 31586
imp 31587 89
imp 30128 89
all 31589
imp 31590 89
subst 2623 5 208 5506 8729
= 7 183
imp 31593 89
all 31594
imp 31595 89
+ 1175 5
= 31597 142
imp 31598 89
all 31599
imp 31600 89
imp 31601 89
imp 31596 31602
imp 31603 89
imp 31604 89
all 31605
spec 275 1 5506
spec 274 17 31607
+ 8450 1
= 31609 321
imp 31610 89
imp 10721 31611
imp 31612 89
imp 31613 89
all 31614
imp 31615 89
imp 31616 89
all 31617
imp 31618 89
+ 327 1
= 31620 423
imp 31621 89
imp 4076 31622
imp 31623 89
imp 31624 89
all 31625
imp 31626 89
imp 31627 89
all 31628
imp 31629 89
spec 31628 1 5506
imp 345 31599
imp 31632 89
spec 31614 5 5506
mp 345 5506 5506
mp 31598 31635 5506
intro 31636
mp 31633 31634 31637
intro 31638
mp 31616 31631 31639
intro 31640
mp 31630 5506 31641
intro 31642
gen 31643
mp 31600 5506 31644
intro 31645
dne 31646
intro 31647
mp 31601 5506 5506
intro 31649
intro 31650
mp 31603 5506 31651
intro 31652
dne 31653
mp 31601 31648 31654
intro 31655
mp 31596 5506 5506
intro 31657
intro 31658
mp 31603 5506 31659
intro 31660
dne 31661
mp 31596 31656 31662
intro 31663
mp 31604 31664 5506
mp 31619 5506 31665
intro 31666
gen 31667
mp 31606 31608 31668
intro 31669
dne 31670
subst 31591 208 5 31592 31671
mp 31588 5506 31672
intro 31673
gen 31674
mp 211 31585 31675
intro 31676
dne 31677
intro 31678
gen 31679
gen 31680
mp 2603 31583 31681
intro 31682
mp 102 5506 29505
spec 92 1 5506
mp 92 5506 31685
intro 5506
intro 31687
gen 31688
mp 2582 31686 31689
intro 31690
mp 2585 31684 31691
intro 31692
gen 31693
mp 2589 31683 31694
intro 31695
imp 766 762
spec 221 5 5506
spec 31697 1 31698
mp 215 31699 5506
imp 2083 809
imp 147 206
imp 31702 89
imp 31701 31703
imp 31704 89
imp 31705 89
all 31706
imp 31707 89
spec 31706 1 5506
mp 2570 5506 31687
mp 132 5506 5506
intro 31711
dne 31712
intro 31713
mp 2571 31710 31714
intro 31715
mp 2574 31709 31716
intro 31717
mp 31708 5506 31718
intro 31719
gen 31720
mp 218 31700 31721
intro 31722
dne 31723
mp 2577 5506 31724
intro 31725
= 6622 5
imp 219 31727
imp 123 1338
imp 31729 89
imp 31728 31730
imp 31731 89
spec 2575 0 5506
= 6888 1
spec 229 1 5506
spec 228 5 31735
mp 219 31736 5506
mp 123 31737 5506
subst 31734 1 5 31738 6892
intro 31739
mp 31728 5506 31740
mp 31729 31741 30881
intro 31742
mp 31732 31733 31743
intro 31744
mp 2577 5506 31745
intro 31746
mp 215 31726 31747
intro 31748
dne 31749
gen 31750
gen 31751
mp 2579 31696 31752
intro 31753
= 8449 2536
imp 31755 89
all 31756
imp 31757 89
+ 2541 8447
= 17 31759
imp 31760 89
all 31761
imp 31762 89
imp 31763 89
imp 31758 31764
imp 31765 89
imp 31766 89
imp 2534 31767
imp 31768 89
imp 31769 89
imp 422 31770
imp 31771 89
imp 31772 89
all 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
imp 13077 3337
all 31779
all 31780
imp 4951 89
imp 31781 31782
imp 31783 89
imp 31784 89
imp 422 31785
imp 31786 89
imp 31787 89
all 31788
imp 31789 89
imp 31790 89
all 31791
imp 31792 89
imp 15287 89
imp 31781 31794
imp 31795 89
imp 31796 89
imp 422 31797
imp 31798 89
imp 31799 89
all 31800
imp 31801 89
imp 31802 89
all 31803
imp 31804 89
imp 31805 119
imp 31793 31806
imp 13497 3868
all 31808
all 31809
imp 11723 89
imp 31810 31811
imp 31812 89
imp 31813 89
imp 422 31814
imp 31815 89
imp 31816 89
all 31817
imp 31818 89
imp 31819 89
all 31820
imp 31821 89
imp 9181 89
imp 31810 31823
imp 31824 89
imp 31825 89
imp 422 31826
imp 31827 89
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
imp 31834 119
imp 31822 31835
all 31836
imp 6013 1231
imp 31838 89
imp 31839 89
imp 422 31840
imp 31841 89
imp 31842 89
all 31843
imp 31844 89
imp 31845 89
all 31846
imp 31847 89
imp 6024 119
imp 31848 31849
all 31850
all 31851
spec 2526 127 5506
spec 31852 183 31853
spec 31837 1 31854
spec 31807 2562 31855
mp 2561 31856 5506
= 8544 4820
imp 31858 89
all 31859
imp 31860 89
+ 4825 8542
= 17 31862
imp 31863 89
all 31864
imp 31865 89
imp 31866 89
imp 31861 31867
imp 31868 89
imp 31869 89
imp 31781 31870
imp 31871 89
imp 31872 89
imp 422 31873
imp 31874 89
imp 31875 89
all 31876
imp 31877 89
imp 31878 89
all 31879
imp 31880 89
imp 3445 31881
* 127 486
s 31883
+ 31884 1
= 31885 456
imp 31886 89
all 31887
imp 31888 89
+ 461 31883
= 17 31890
imp 31891 89
all 31892
imp 31893 89
imp 31894 89
imp 31889 31895
imp 31896 89
imp 31897 89
imp 24760 31898
imp 31899 89
imp 31900 89
imp 422 31901
imp 31902 89
imp 31903 89
all 31904
imp 31905 89
imp 31906 89
all 31907
imp 31908 89
imp 5707 31909
all 31910
spec 2430 127 5506
spec 31911 17 31912
spec 31882 5 31913
mp 2521 31914 5506
mp 31778 31857 31915
intro 31916
intro 31917
gen 31918
gen 31919
gen 31920
gen 31921
mp 2569 31754 31922
intro 31923
imp 2534 12950
imp 31925 89
imp 31926 89
imp 422 31927
imp 31928 89
imp 31929 89
all 31930
imp 31931 89
imp 31932 89
all 31933
imp 31934 89
imp 2561 119
imp 31935 31936
all 31937
all 31938
imp 2525 31939
all 31940
imp 6801 1709
imp 31942 89
imp 31943 89
imp 422 31944
imp 31945 89
imp 31946 89
all 31947
imp 31948 89
imp 31949 89
all 31950
imp 31951 89
imp 6812 119
imp 31952 31953
all 31954
all 31955
ind 2525
imp 4555 578
spec 2468 17 5506
spec 31958 1 31959
mp 6812 31960 5506
subst 586 1 51 31961 6613
spec 31958 5 31959
mp 31952 31963 5506
subst 2749 51 1 31962 31964
intro 31965
intro 31966
gen 31967
gen 31968
mp 31956 31957 31969
imp 3445 24720
imp 31971 89
imp 31972 89
all 31973
imp 3882 24751
imp 31975 89
imp 31976 89
all 31977
imp 31978 89
imp 31805 31979
spec 24781 17 24782
spec 31980 5 31981
mp 31935 31982 5506
= 17 21188
imp 31984 89
imp 3882 31985
imp 31986 89
imp 31987 89
all 31988
imp 4342 24774
imp 31990 89
imp 31991 89
all 31992
imp 31993 89
imp 31834 31994
spec 25638 127 25639
spec 31995 5 31996
mp 31793 31997 5506
= 25325 1
mp 31984 5506 5506
intro 32000
intro 32001
mp 31986 5506 32002
intro 32003
dne 32004
subst 2604 17 21188 32005 10541
= 25325 24772
imp 3871 1402
imp 32008 89
imp 32009 89
imp 422 32010
imp 32011 89
imp 32012 89
all 32013
imp 32014 89
imp 32015 89
all 32016
imp 32017 89
imp 4318 1367
imp 32019 89
imp 32020 89
imp 422 32021
imp 32022 89
imp 32023 89
all 32024
imp 32025 89
imp 32026 89
all 32027
imp 32028 89
imp 4342 2749
imp 32029 32030
imp 15241 2122
imp 32032 89
imp 32033 89
imp 422 32034
imp 32035 89
imp 32036 89
all 32037
imp 32038 89
imp 32039 89
all 32040
imp 32041 89
imp 15252 119
imp 32042 32043
all 32044
spec 32045 5 5506
spec 32031 1 32046
= 127 2356
imp 32048 89
imp 32018 32049
mp 32018 5506 5506
intro 32051
intro 32052
mp 32050 5506 32053
intro 32054
dne 32055
mp 32018 32047 32056
mp 3882 5506 5506
intro 32058
intro 32059
mp 31986 5506 32060
intro 32061
dne 32062
mp 3882 32057 32063
refl 2356
law 32065
subst 32007 5 1 32064 32066
subst 31999 21188 17 32006 32067
mp 32048 5506 5506
intro 32069
intro 32070
mp 32050 5506 32071
intro 32072
dne 32073
subst 11342 2356 17 32068 32074
mp 11341 5506 32075
intro 32076
gen 32077
mp 31989 31998 32078
intro 32079
dne 32080
mp 37 5506 32081
intro 32082
gen 32083
mp 31974 31983 32084
intro 32085
dne 32086
intro 32087
intro 32088
gen 32089
gen 32090
intro 32091
gen 32092
mp 31941 31970 32093
gen 32094
mp 2527 31924 32095
intro 32096
+ 4818 1
= 32098 322
imp 32099 89
all 32100
imp 32101 89
imp 32102 2786
= 1350 424
imp 32104 89
all 32105
imp 32106 89
+ 1351 127
= 32108 1481
imp 4663 21091
imp 32110 89
imp 32111 89
imp 422 32112
imp 32113 89
imp 32114 89
all 32115
imp 32116 89
imp 32117 89
all 32118
imp 32119 89
imp 17694 89
imp 1970 32121
imp 32122 89
imp 32123 89
imp 422 32124
imp 32125 89
imp 32126 89
all 32127
imp 32128 89
imp 32129 89
all 32130
imp 32131 89
imp 32132 16209
imp 32133 89
imp 32134 89
imp 32120 32135
imp 32136 89
imp 32137 89
imp 32109 32138
imp 32139 89
imp 32140 89
all 32141
imp 32142 89
imp 32143 89
all 32144
imp 32145 89
imp 32146 89
all 32147
imp 32148 89
imp 32149 89
all 32150
imp 32151 89
imp 32107 32152
imp 32153 89
imp 32103 32154
imp 32155 89
imp 32102 206
imp 32132 1931
imp 32158 89
imp 32159 89
imp 32120 32160
imp 32161 89
imp 32162 89
imp 32109 32163
imp 32164 89
imp 32165 89
all 32166
imp 32167 89
imp 32168 89
all 32169
imp 32170 89
imp 32171 89
all 32172
imp 32173 89
imp 32174 89
all 32175
imp 32176 89
imp 32107 32177
imp 32178 89
imp 32157 32179
imp 32180 89
imp 32181 13646
imp 32156 32182
+ 9166 1
= 32184 424
imp 32185 89
all 32186
imp 32187 89
imp 32188 1774
= 4615 1386
imp 32190 89
all 32191
imp 32192 89
= 4620 1824
= 1350 11757
imp 32195 89
all 32196
imp 32197 89
+ 11762 321
= 17 32199
imp 32200 89
all 32201
imp 32202 89
imp 32203 89
imp 32198 32204
imp 32205 89
imp 32206 89
imp 11755 32207
imp 32208 89
imp 32209 89
imp 422 32210
imp 32211 89
imp 32212 89
all 32213
imp 32214 89
imp 32215 89
all 32216
imp 32217 89
imp 32218 4694
imp 32219 89
imp 32220 89
imp 32194 32221
imp 32222 89
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
all 32227
imp 32228 89
imp 32229 89
all 32230
imp 32231 89
imp 32232 89
all 32233
imp 32234 89
imp 32193 32235
imp 32236 89
imp 32189 32237
imp 32238 89
imp 32188 206
imp 4691 1931
imp 32241 89
imp 32242 89
imp 32218 32243
imp 32244 89
imp 32245 89
imp 32194 32246
imp 32247 89
imp 32248 89
all 32249
imp 32250 89
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
all 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
imp 32193 32260
imp 32261 89
imp 32240 32262
imp 32263 89
imp 32264 119
imp 32239 32265
all 32266
= 4609 127
imp 32268 89
all 32269
imp 32270 89
imp 32271 1774
= 128 1351
imp 32273 89
all 32274
imp 32275 89
= 2084 1789
imp 4656 2136
imp 32278 89
imp 32279 89
imp 32277 32280
imp 32281 89
imp 32282 89
all 32283
imp 32284 89
imp 32285 89
all 32286
imp 32287 89
imp 32288 89
all 32289
imp 32290 89
imp 32291 89
all 32292
imp 32293 89
imp 32276 32294
imp 32295 89
imp 32272 32296
imp 32297 89
imp 32271 206
imp 4656 2161
imp 32300 89
imp 32301 89
imp 32277 32302
imp 32303 89
imp 32304 89
all 32305
imp 32306 89
imp 32307 89
all 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
imp 32313 89
all 32314
imp 32315 89
imp 32276 32316
imp 32317 89
imp 32299 32318
imp 32319 89
imp 32320 119
imp 32298 32321
all 32322
all 32323
spec 2187 319 5506
spec 32324 258 32325
spec 32267 17 32326
spec 32183 8 32327
mp 2501 32328 5506
= 4615 321
imp 32330 89
all 32331
imp 32332 89
imp 32333 2470
= 2951 423
imp 32335 89
all 32336
imp 32337 89
= 3495 1063
imp 5041 23198
imp 32340 89
imp 32341 89
imp 32339 32342
imp 32343 89
imp 32344 89
all 32345
imp 32346 89
imp 32347 89
all 32348
imp 32349 89
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
all 32354
imp 32355 89
imp 32338 32356
imp 32357 89
imp 32334 32358
imp 32359 89
= 4615 322
imp 32361 89
all 32362
imp 32363 89
imp 32364 206
= 32108 1063
imp 5041 32160
imp 32367 89
imp 32368 89
imp 32366 32369
imp 32370 89
imp 32371 89
all 32372
imp 32373 89
imp 32374 89
all 32375
imp 32376 89
imp 32377 89
all 32378
imp 32379 89
imp 32380 89
all 32381
imp 32382 89
imp 27971 32383
imp 32384 89
imp 32365 32385
imp 32386 89
imp 32102 28858
* 59 1256
= 32389 17
imp 32390 89
imp 1437 32391
imp 32392 89
imp 32393 89
imp 32132 32394
imp 32395 89
imp 32396 89
imp 32120 32397
imp 32398 89
imp 32399 89
imp 32109 32400
imp 32401 89
imp 32402 89
all 32403
imp 32404 89
imp 32405 89
all 32406
imp 32407 89
imp 32408 89
all 32409
imp 32410 89
imp 32411 89
all 32412
imp 32413 89
imp 32107 32414
imp 32415 89
imp 32388 32416
imp 32417 89
imp 32387 32418
imp 32360 32419
imp 1539 1774
imp 1585 4278
imp 32422 89
imp 32423 89
imp 1548 32424
imp 32425 89
imp 32426 89
all 32427
imp 32428 89
imp 32429 89
all 32430
imp 32431 89
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
all 32436
imp 32437 89
imp 1546 32438
imp 32439 89
imp 32421 32440
imp 32441 89
= 1535 424
imp 32443 89
all 32444
imp 32445 89
imp 32446 206
= 4620 1342
imp 1585 32243
imp 32449 89
imp 32450 89
imp 32448 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 32456 89
all 32457
imp 32458 89
imp 32459 89
all 32460
imp 32461 89
imp 32462 89
all 32463
imp 32464 89
imp 28012 32465
imp 32466 89
imp 32447 32467
imp 32468 89
imp 32188 231
imp 4691 2005
imp 32471 89
imp 32472 89
imp 32218 32473
imp 32474 89
imp 32475 89
imp 32194 32476
imp 32477 89
imp 32478 89
all 32479
imp 32480 89
imp 32481 89
all 32482
imp 32483 89
imp 32484 89
all 32485
imp 32486 89
imp 32487 89
all 32488
imp 32489 89
imp 32193 32490
imp 32491 89
imp 32470 32492
imp 32493 89
imp 32469 32494
imp 32442 32495
all 32496
= 4230 258
imp 32498 89
all 32499
imp 32500 89
imp 32501 206
= 2225 1473
imp 4275 2264
imp 32504 89
imp 32505 89
imp 32503 32506
imp 32507 89
imp 32508 89
all 32509
imp 32510 89
imp 32511 89
all 32512
imp 32513 89
imp 32514 89
all 32515
imp 32516 89
imp 32517 89
all 32518
imp 32519 89
imp 28066 32520
imp 32521 89
imp 32502 32522
imp 32523 89
= 4609 258
imp 32525 89
all 32526
imp 32527 89
imp 32528 231
= 453 1351
imp 32530 89
all 32531
imp 32532 89
= 2225 1789
imp 4656 2323
imp 32535 89
imp 32536 89
imp 32534 32537
imp 32538 89
imp 32539 89
all 32540
imp 32541 89
imp 32542 89
all 32543
imp 32544 89
imp 32545 89
all 32546
imp 32547 89
imp 32548 89
all 32549
imp 32550 89
imp 32533 32551
imp 32552 89
imp 32529 32553
imp 32554 89
imp 32524 32555
imp 22319 32556
all 32557
all 32558
spec 2349 142 5506
spec 32559 127 32560
spec 32497 5 32561
spec 32420 1 32562
mp 1881 32563 5506
mp 1955 32564 5506
mp 2029 32329 32565
intro 32566
intro 32567
intro 32568
gen 32569
gen 32570
gen 32571
gen 32572
gen 32573
mp 2510 32097 32574
intro 32575
spec 22432 51 22484
mp 1204 32577 5506
mp 422 32578 5506
intro 32579
mp 2456 5506 22499
intro 32581
dne 32582
mp 1204 32580 32583
intro 32584
mp 2455 5506 5506
intro 32586
intro 32587
mp 2456 5506 32588
intro 32589
dne 32590
mp 2455 32585 32591
intro 32592
mp 2457 5506 5506
intro 32594
intro 32595
mp 2459 5506 32596
intro 32597
dne 32598
mp 2457 32593 32599
intro 32600
mp 422 5506 5506
intro 32602
intro 32603
mp 2459 5506 32604
intro 32605
dne 32606
mp 422 32601 32607
intro 32608
mp 2460 32609 5506
mp 22053 5506 32610
intro 32611
gen 32612
mp 2462 5506 32613
intro 32614
dne 32615
mp 22052 5506 32616
intro 32617
gen 32618
mp 2465 5506 32619
intro 32620
dne 32621
intro 32622
gen 32623
gen 32624
mp 2469 32576 32625
intro 32626
imp 481 89
all 32628
imp 32629 89
imp 2434 32630
all 32631
imp 2466 89
all 32633
imp 32634 89
ind 2434
spec 32633 51 5506
spec 2385 1 5506
mp 2385 32637 32638
intro 32639
mp 32635 32636 32640
imp 2561 89
all 32642
imp 32643 89
spec 32642 6854 5506
mp 2427 32645 8574
intro 32646
mp 32644 5506 32647
intro 32648
gen 32649
mp 2433 5506 32650
intro 32651
dne 32652
intro 32653
gen 32654
mp 32632 32641 32655
gen 32656
mp 2436 32627 32657
intro 32658
s 26538
+ 32660 1
= 32661 4820
imp 32662 89
all 32663
imp 32664 89
+ 4825 26538
= 17 32666
imp 32667 89
all 32668
imp 32669 89
imp 32670 89
imp 32665 32671
imp 32672 89
imp 32673 89
imp 31781 32674
imp 32675 89
imp 32676 89
imp 422 32677
imp 32678 89
imp 32679 89
all 32680
imp 32681 89
imp 32682 89
all 32683
imp 32684 89
imp 13077 23522
all 32686
all 32687
imp 32688 89
imp 32673 32689
imp 32690 89
imp 32691 89
all 32692
imp 32693 89
imp 32694 89
all 32695
imp 13497 23534
all 32697
all 32698
imp 32699 89
imp 9181 32700
imp 32701 89
imp 32702 89
all 32703
imp 32704 89
imp 32705 89
all 32706
imp 32707 89
spec 1053 258 23570
spec 32708 2869 32709
s 26733
+ 32711 1
= 32712 9168
imp 32713 89
all 32714
imp 32715 89
+ 9173 26733
= 17 32717
imp 32718 89
all 32719
imp 32720 89
imp 32721 89
imp 32716 32722
imp 32723 89
imp 32724 89
imp 31810 32725
imp 32726 89
imp 32727 89
imp 422 32728
imp 32729 89
imp 32730 89
all 32731
imp 32732 89
imp 32733 89
all 32734
imp 32735 89
* 429 1063
s 32737
+ 32738 1
= 32739 4724
imp 32740 89
all 32741
imp 32742 89
+ 4729 32737
= 17 32744
imp 32745 89
all 32746
imp 32747 89
imp 32748 89
imp 32743 32749
imp 32750 89
imp 32751 89
imp 4722 32752
imp 32753 89
imp 32754 89
imp 422 32755
imp 32756 89
imp 32757 89
all 32758
imp 32759 89
imp 32760 89
all 32761
imp 32762 89
= 127 415
imp 32764 89
all 32765
imp 32766 89
imp 32767 89
imp 413 32768
imp 32769 89
= 321 293
imp 32771 89
all 32772
imp 32773 89
imp 32774 89
imp 282 32775
imp 32776 89
= 321 3860
imp 32778 89
all 32779
imp 32780 89
imp 32781 89
imp 3859 32782
imp 32783 89
imp 32777 32784
imp 13497 32785
all 32786
all 32787
= 127 32717
imp 32789 89
all 32790
imp 32791 89
imp 32792 89
imp 32716 32793
imp 32794 89
imp 32795 89
imp 32788 32796
imp 32797 89
imp 32798 89
imp 32770 32799
imp 32800 89
imp 32801 89
all 32802
imp 32803 89
spec 32761 5 5506
spec 32802 1 5506
= 407 22433
imp 32807 89
all 32808
imp 32809 89
+ 22438 51
= 142 32811
imp 32812 89
all 32813
imp 32814 89
imp 32815 89
imp 32810 32816
imp 32817 89
= 246 424
imp 32819 89
all 32820
imp 32821 89
imp 23673 23693
spec 32687 0 5506
spec 32823 51 32824
spec 256 321 5506
mp 32822 32825 32826
mp 32818 32827 5506
mp 422 5506 32828
= 5 429
imp 32830 89
* 433 321
s 32832
= 3324 32833
imp 32834 89
all 32835
imp 32836 89
* 1 32833
+ 32838 3322
= 423 32839
imp 32840 89
all 32841
imp 32842 89
imp 32843 89
imp 32837 32844
imp 32845 89
+ 433 1
= 32847 1351
imp 32848 89
all 32849
imp 32850 89
= 23974 1481
imp 32852 89
all 32853
imp 32854 89
= 7 22725
imp 32856 89
all 32857
imp 32858 89
+ 22730 5
= 429 32860
imp 32861 89
all 32862
imp 32863 89
imp 32864 89
imp 32859 32865
imp 32866 89
= 7 3641
imp 32868 89
all 32869
imp 32870 89
+ 3646 5
= 321 32872
imp 32873 89
all 32874
imp 32875 89
imp 32876 89
imp 32871 32877
imp 32878 89
imp 32867 32879
imp 32855 32880
* 1 486
imp 1039 23521
imp 4719 32883
all 32884
spec 32885 6 5506
spec 32881 32882 32886
= 23974 6
imp 32888 89
all 32889
imp 32890 89
imp 22819 32891
spec 190 6 5506
spec 32892 429 32893
mp 1294 32894 5506
mp 32851 32887 32895
= 3855 22725
imp 32897 89
all 32898
imp 32899 89
+ 22730 3853
= 429 32901
imp 32902 89
all 32903
imp 32904 89
imp 32905 89
imp 32900 32906
imp 32907 89
imp 22924 32908
imp 28110 32909
* 433 429
s 32911
= 4302 32912
imp 32913 89
all 32914
imp 32915 89
* 1 32912
+ 32917 4300
= 486 32918
imp 32919 89
all 32920
imp 32921 89
imp 32922 89
imp 32916 32923
imp 32924 89
imp 1039 32925
imp 1346 32926
all 32927
spec 32928 5 5506
spec 32910 1 32929
mp 1294 32930 5506
all 32885
imp 2230 1073
all 32933
all 32934
= 453 1481
imp 32936 89
all 32937
imp 32938 89
imp 398 22924
imp 32939 32940
imp 32935 32941
* 183 1063
s 32943
= 7 32944
imp 32945 89
all 32946
imp 32947 89
* 1 32944
+ 32949 5
= 1342 32950
imp 32951 89
all 32952
imp 32953 89
imp 32954 89
imp 32948 32955
imp 32956 89
imp 32957 1039
imp 1896 32958
all 32959
all 32960
imp 23521 1039
imp 4719 32962
imp 32961 32963
all 32964
* 183 1342
s 32966
= 7 32967
imp 32968 89
all 32969
imp 32970 89
* 1 32967
+ 32972 5
= 1473 32973
imp 32974 89
all 32975
imp 32976 89
imp 32977 89
imp 32971 32978
imp 32979 89
imp 32980 1072
imp 929 32981
all 32982
all 32983
imp 944 1072
imp 1080 32985
imp 32984 32986
all 32987
all 32988
* 183 1473
s 32990
= 7 32991
imp 32992 89
all 32993
imp 32994 89
* 1 32991
+ 32996 5
= 1594 32997
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
imp 32995 33002
imp 33003 89
= 1342 937
imp 33005 89
all 33006
imp 33007 89
imp 33008 89
imp 935 33009
imp 33010 89
imp 33004 33011
imp 929 33012
all 33013
all 33014
= 486 985
imp 33016 89
all 33017
imp 33018 89
imp 33019 89
imp 983 33020
imp 33021 89
imp 33022 32957
imp 1080 33023
imp 33015 33024
all 33025
all 33026
all 33027
* 183 1594
s 33029
= 7 33030
imp 33031 89
all 33032
imp 33033 89
* 1 33030
+ 33035 5
= 1557 33036
imp 33037 89
all 33038
imp 33039 89
imp 33040 89
imp 33034 33041
imp 33042 89
imp 33043 944
imp 929 33044
all 33045
all 33046
imp 1087 32980
imp 1080 33048
imp 33047 33049
all 33050
all 33051
all 33052
all 33053
= 1586 1065
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
imp 1062 33059
imp 33060 89
imp 33061 944
imp 929 33062
all 33063
all 33064
= 1594 937
imp 33066 89
all 33067
imp 33068 89
imp 33069 89
imp 935 33070
imp 33071 89
imp 1087 33072
imp 1080 33073
imp 33065 33074
all 33075
all 33076
all 33077
all 33078
all 33079
spec 1096 321 5506
spec 33080 142 33081
spec 33054 127 33082
spec 33028 17 33083
spec 32989 1386 33084
spec 32965 5 33085
spec 32942 1 33086
mp 32932 33087 5506
mp 13077 33088 5506
mp 300 33089 5506
mp 23521 32931 33090
mp 32846 32896 33091
intro 33092
imp 2750 22819
imp 136 33094
spec 225 5 5506
spec 33095 429 33096
= 453 6
imp 33098 89
all 33099
imp 33100 89
imp 33101 136
spec 757 5 5506
spec 33102 429 33103
mp 13077 33104 5506
mp 12442 33097 33105
mp 32831 33106 5506
mp 1294 33093 33107
mp 3336 5506 33108
intro 33109
* 17 1342
s 33111
+ 33112 1
* 11541 142
s 33114
= 33113 33115
imp 33116 89
all 33117
imp 33118 89
* 1 33115
+ 33120 33111
= 321 33121
imp 33122 89
all 33123
imp 33124 89
imp 33125 89
imp 33119 33126
imp 33127 89
subst 2623 5 429 5506 8729
* 2234 142
s 33130
= 3855 33131
imp 33132 89
all 33133
imp 33134 89
* 1 33131
+ 33136 3853
= 321 33137
imp 33138 89
all 33139
imp 33140 89
imp 33141 89
imp 33135 33142
imp 33143 89
* 1351 127
s 33145
= 7 33146
imp 33147 89
all 33148
imp 33149 89
* 1 33146
+ 33151 5
= 142 33152
imp 33153 89
all 33154
imp 33155 89
imp 33156 89
imp 33150 33157
imp 33158 89
= 1535 33146
imp 33160 89
all 33161
imp 33162 89
+ 33151 429
= 142 33164
imp 33165 89
all 33166
imp 33167 89
imp 33168 89
imp 33163 33169
imp 33170 89
* 1481 142
s 33172
= 4230 33173
imp 33174 89
all 33175
imp 33176 89
* 1 33173
+ 33178 486
= 321 33179
imp 33180 89
all 33181
imp 33182 89
imp 33183 89
imp 33177 33184
imp 33185 89
= 7 33173
imp 33187 89
all 33188
imp 33189 89
+ 33178 5
= 321 33191
imp 33192 89
all 33193
imp 33194 89
imp 33195 89
imp 33190 33196
imp 33197 89
imp 33198 16065
imp 33186 33199
* 1824 321
s 33201
= 184 33202
imp 33203 89
all 33204
imp 33205 89
* 1 33202
+ 33207 17
= 423 33208
imp 33209 89
all 33210
imp 33211 89
imp 33212 89
imp 33206 33213
imp 33214 89
= 7 33202
imp 33216 89
all 33217
imp 33218 89
+ 33207 5
= 423 33220
imp 33221 89
all 33222
imp 33223 89
imp 33224 89
imp 33219 33225
imp 33226 89
imp 33227 119
imp 33215 33228
all 33229
spec 22928 429 22942
spec 33230 423 33231
spec 33200 1 33232
* 1351 321
s 33234
= 1535 33235
imp 33236 89
all 33237
imp 33238 89
* 1 33235
+ 33240 429
= 423 33241
imp 33242 89
all 33243
imp 33244 89
imp 33245 89
imp 33239 33246
imp 33247 89
* 1481 423
s 33249
= 7 33250
imp 33251 89
all 33252
imp 33253 89
* 1 33250
+ 33255 5
= 429 33256
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
imp 33254 33261
imp 33262 89
imp 33263 33198
imp 13303 33264
spec 32885 429 5506
spec 33265 423 33266
mp 13141 33267 24332
mp 33248 33268 5506
mp 33171 33233 33269
= 184 858
imp 33271 89
all 33272
imp 33273 89
* 1 858
+ 33275 17
= 321 33276
imp 33277 89
all 33278
imp 33279 89
imp 33280 89
imp 33274 33281
imp 33282 89
subst 33283 5 429 5506 5506
mp 33159 33270 33284
subst 33144 423 1 33285 5506
subst 33128 429 5 33129 33286
mp 3336 5506 33287
intro 33288
mp 32831 33110 33289
intro 33290
dne 33291
intro 33292
intro 33293
gen 33294
gen 33295
mp 31781 5506 33296
mp 32673 33297 5506
intro 33298
mp 32676 32829 33299
intro 33300
mp 32679 32806 33301
intro 33302
mp 32804 32805 33303
intro 33304
intro 33305
mp 32688 5506 5506
intro 33307
intro 33308
mp 32690 5506 33309
intro 33310
dne 33311
mp 32688 33306 33312
intro 33313
mp 32673 5506 5506
intro 33315
intro 33316
mp 32690 5506 33317
intro 33318
dne 33319
mp 32673 33314 33320
intro 33321
mp 32691 33322 5506
mp 32763 5506 33323
intro 33324
gen 33325
mp 32693 5506 33326
intro 33327
dne 33328
mp 32736 5506 33329
intro 33330
gen 33331
mp 32696 32710 33332
intro 33333
dne 33334
intro 33335
mp 1020 5506 5506
intro 33337
intro 33338
mp 2390 5506 33339
intro 33340
dne 33341
mp 1020 33336 33342
intro 33343
mp 2389 5506 5506
intro 33345
intro 33346
mp 2390 5506 33347
intro 33348
dne 33349
mp 2389 33344 33350
intro 33351
mp 2391 5506 5506
intro 33353
intro 33354
mp 2393 5506 33355
intro 33356
dne 33357
mp 2391 33352 33358
intro 33359
mp 2393 5506 32604
intro 33361
dne 33362
mp 422 33360 33363
intro 33364
mp 2394 33365 5506
mp 32685 5506 33366
intro 33367
gen 33368
mp 2396 5506 33369
intro 33370
dne 33371
mp 31778 5506 33372
intro 33373
gen 33374
mp 2399 5506 33375
intro 33376
dne 33377
intro 33378
gen 33379
gen 33380
gen 33381
mp 2431 32659 33382
intro 33383
= 51 415
imp 33385 89
all 33386
imp 33387 89
imp 33388 89
imp 413 33389
imp 33390 89
= 51 293
imp 33392 89
all 33393
imp 33394 89
imp 33395 89
imp 282 33396
imp 33397 89
s 20845
+ 33399 1
= 33400 435
imp 33401 89
all 33402
imp 33403 89
+ 440 20845
= 51 33405
imp 33406 89
all 33407
imp 33408 89
imp 33409 89
imp 33404 33410
imp 33411 89
imp 33398 33412
imp 712 33413
all 33414
all 33415
imp 33391 89
imp 33416 33417
imp 33418 89
imp 33419 89
imp 33391 33420
imp 33421 89
imp 33422 89
all 33423
imp 33424 89
spec 2383 51 5506
s 7379
= 407 33427
imp 33428 89
all 33429
imp 33430 89
* 1 33427
+ 33432 51
= 51 33433
imp 33434 89
all 33435
imp 33436 89
imp 33437 89
imp 33431 33438
imp 33439 89
* 183 51
s 33441
= 7 33442
imp 33443 89
all 33444
imp 33445 89
* 1 33442
+ 33447 5
= 51 33448
imp 33449 89
all 33450
imp 33451 89
imp 33452 89
imp 33446 33453
imp 33454 89
s 2562
+ 33456 1
* 433 51
s 33458
= 33457 33459
imp 33460 89
all 33461
imp 33462 89
* 1 33459
+ 33464 2562
= 51 33465
imp 33466 89
all 33467
imp 33468 89
imp 33469 89
imp 33463 33470
imp 33471 89
imp 33455 33472
imp 712 33473
all 33474
all 33475
imp 33440 89
imp 33476 33477
imp 33478 89
imp 33479 89
imp 33440 33480
imp 33481 89
spec 33423 51 5506
+ 406 0
= 33484 33427
spec 33429 0 5506
= 33484 1
+ 51 51
= 1 33427
= 33427 1
= 1 33488
= 33488 1
s 12043
= 33493 208
refl 33493
law 33495
subst 33494 12043 51 12045 33496
addS 51 0
law 33498
subst 33492 33493 406 33497 33499
refl 33488
law 33501
subst 33491 33488 406 33500 33502
= 33427 208
refl 33427
law 33505
subst 33504 7379 51 7380 33506
subst 33490 406 33488 33503 33507
subst 33489 33427 33488 33508 33506
+ 33488 0
add0 33488
law 33511
= 33484 6622
refl 33484
law 33514
subst 33513 406 33488 33503 33515
subst 33487 33510 33488 33512 33516
subst 33487 33488 33427 33509 33517
mp 33485 33486 33518
intro 33519
mp 33431 5506 33520
* 0 33427
+ 33522 51
= 51 33523
spec 33435 0 5506
= 1 33523
= 33523 1
= 33523 6882
= 33522 1
* 0 33488
spec 49 33488 5506
= 33522 48
refl 33522
law 33533
subst 33532 33427 33488 33508 33534
subst 33529 33530 0 33531 33535
refl 33523
law 33537
subst 33528 33522 0 33536 33538
subst 33527 5864 51 5865 33539
subst 33526 33523 51 33540 33538
mp 33524 33525 33541
intro 33542
mp 33437 33521 33543
intro 33544
mp 33440 5506 33545
spec 196 5 5506
= 453 0
imp 33548 89
all 33549
imp 33550 89
imp 112 22819
imp 33551 33552
imp 123 24021
imp 5007 33554
all 33555
spec 140 6 5506
spec 33556 0 33557
spec 33553 5 33558
mp 712 33559 5506
mp 27864 33560 27866
mp 3152 33547 33561
intro 33562
dne 33563
intro 33564
intro 33565
gen 33566
gen 33567
mp 33476 5506 33568
mp 33440 33569 33545
intro 33570
mp 33479 33546 33571
intro 33572
mp 33482 33483 33573
intro 33574
mp 33425 33426 33575
intro 33576
gen 33577
mp 2386 33384 33578
intro 33579
= 23974 17
imp 33581 89
all 33582
imp 33583 89
imp 33584 206
= 1471 424
imp 10433 89
imp 2233 33587
imp 33588 89
imp 33589 89
imp 422 33590
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
all 33596
imp 33597 89
imp 33598 2048
imp 33599 89
imp 33600 89
imp 33586 33601
imp 33602 89
imp 33603 89
all 33604
imp 33605 89
imp 33606 89
all 33607
imp 33608 89
imp 33609 89
all 33610
imp 33611 89
imp 33612 89
all 33613
imp 33614 89
imp 29738 33615
imp 33616 89
imp 33585 33617
imp 33618 89
imp 33619 89
all 33620
imp 33621 89
all 33622
imp 2354 33623
all 33624
imp 747 206
= 1471 0
imp 12692 2048
imp 33628 89
imp 33629 89
imp 33627 33630
imp 33631 89
imp 33632 89
all 33633
imp 33634 89
imp 33635 89
all 33636
imp 33637 89
imp 33638 89
all 33639
imp 33640 89
imp 33641 89
all 33642
imp 33643 89
imp 28861 33644
imp 33645 89
imp 33626 33646
imp 33647 89
imp 33648 89
all 33649
imp 33650 89
all 33651
ind 2354
imp 250 1338
= 1340 0
imp 12692 1446
imp 33656 89
imp 33657 89
imp 33655 33658
imp 33659 89
imp 33660 89
all 33661
imp 33662 89
imp 33663 89
all 33664
imp 33665 89
imp 33666 89
all 33667
imp 33668 89
imp 33669 89
all 33670
imp 33671 89
imp 598 33672
imp 33673 89
imp 33654 33674
imp 33675 89
spec 33649 0 5506
imp 250 33676
spec 1469 0 5506
spec 33678 1 33679
mp 250 33680 6282
mp 33676 33677 33681
intro 33682
mp 33651 5506 33683
intro 33684
imp 250 1669
imp 12692 2193
imp 33687 89
imp 33688 89
imp 33655 33689
imp 33690 89
imp 33691 89
all 33692
imp 33693 89
imp 33694 89
all 33695
imp 33696 89
imp 33697 89
all 33698
imp 33699 89
imp 33700 89
all 33701
imp 33702 89
imp 598 33703
imp 33704 89
imp 33686 33705
imp 33706 89
spec 33649 51 5506
spec 1750 0 5506
subst 33707 0 1 6614 33709
mp 33707 33708 33710
intro 33711
mp 33651 5506 33712
intro 33713
mp 207 33685 33714
intro 33715
dne 33716
gen 33717
mp 33652 33653 33718
spec 213 1 5506
mp 207 33720 5506
= 2286 127
imp 33722 89
all 33723
imp 33724 89
imp 33725 206
= 2084 1386
imp 2320 2161
imp 33728 89
imp 33729 89
imp 33727 33730
imp 33731 89
imp 33732 89
all 33733
imp 33734 89
imp 33735 89
all 33736
imp 33737 89
imp 33738 89
all 33739
imp 33740 89
imp 33741 89
all 33742
imp 33743 89
imp 29807 33744
imp 33745 89
imp 33726 33746
imp 33747 89
imp 33748 89
all 33749
imp 33750 89
imp 5007 206
= 1471 429
imp 2109 2048
imp 33754 89
imp 33755 89
imp 33753 33756
imp 33757 89
imp 33758 89
all 33759
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
imp 33764 89
all 33765
imp 33766 89
imp 33767 89
all 33768
imp 33769 89
imp 27930 33770
imp 33771 89
imp 33752 33772
imp 33773 89
imp 33774 89
all 33775
= 1350 17
imp 33777 89
all 33778
imp 33779 89
imp 33780 206
= 1471 486
imp 1816 2048
imp 33783 89
imp 33784 89
imp 33782 33785
imp 33786 89
imp 33787 89
all 33788
imp 33789 89
imp 33790 89
all 33791
imp 33792 89
imp 33793 89
all 33794
imp 33795 89
imp 33796 89
all 33797
imp 33798 89
imp 5810 33799
imp 33800 89
imp 33781 33801
imp 33802 89
imp 33803 89
all 33804
imp 33805 89
spec 33806 1 5506
= 1957 142
imp 33808 89
all 33809
imp 33810 89
imp 33811 206
= 143 322
imp 33813 89
all 33814
imp 33815 89
= 1780 1351
imp 1998 2966
imp 33818 89
imp 33819 89
imp 33817 33820
imp 33821 89
imp 33822 89
all 33823
imp 33824 89
imp 33825 89
all 33826
imp 33827 89
imp 33828 89
all 33829
imp 33830 89
imp 33831 89
all 33832
imp 33833 89
imp 33816 33834
imp 33835 89
imp 33812 33836
imp 33837 89
imp 33838 89
all 33839
imp 33840 89
= 1350 258
imp 33842 89
all 33843
imp 33844 89
imp 33845 206
= 2225 486
imp 1816 2264
imp 33848 89
imp 33849 89
imp 33847 33850
imp 33851 89
imp 33852 89
all 33853
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 2732 33864
imp 33865 89
imp 33846 33866
imp 33867 89
imp 33868 89
all 33869
spec 23165 6 5506
= 32098 321
imp 33872 89
all 33873
imp 33874 89
imp 33875 206
= 2951 424
imp 33877 89
all 33878
imp 33879 89
= 3495 1481
imp 32120 12410
imp 33882 89
imp 33883 89
imp 33881 33884
imp 33885 89
imp 33886 89
all 33887
imp 33888 89
imp 33889 89
all 33890
imp 33891 89
imp 33892 89
all 33893
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
imp 33880 33898
imp 33899 89
imp 33876 33900
imp 33901 89
imp 33902 89
all 33903
imp 33904 89
imp 33811 231
imp 1851 2005
imp 33907 89
imp 33908 89
imp 1998 33909
imp 33910 89
imp 33911 89
imp 33817 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 33917 89
all 33918
imp 33919 89
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
all 33924
imp 33925 89
imp 33816 33926
imp 33927 89
imp 33906 33928
imp 33929 89
spec 33903 8 5506
= 32098 5
imp 33932 89
all 33933
imp 33934 89
= 18 0
imp 33935 33936
= 8 424
imp 33938 89
all 33939
imp 33940 89
= 1340 1481
* 59 7083
= 33943 17
imp 33944 89
imp 1437 33945
imp 33946 89
imp 33947 89
imp 1413 33948
imp 33949 89
imp 33950 89
imp 32120 33951
imp 33952 89
imp 33953 89
imp 33942 33954
imp 33955 89
imp 33956 89
all 33957
imp 33958 89
imp 33959 89
all 33960
imp 33961 89
imp 33962 89
all 33963
imp 33964 89
imp 33965 89
all 33966
imp 33967 89
imp 33941 33968
imp 33969 89
imp 33937 33970
imp 33971 89
subst 5151 127 183 5506 12479
imp 5011 2470
imp 1851 2477
imp 33975 89
imp 33976 89
imp 5041 33977
imp 33978 89
imp 33979 89
imp 5017 33980
imp 33981 89
imp 33982 89
all 33983
imp 33984 89
imp 33985 89
all 33986
imp 33987 89
imp 33988 89
all 33989
imp 33990 89
imp 33991 89
all 33992
imp 33993 89
imp 5016 33994
imp 33995 89
imp 33974 33996
imp 33997 89
= 4615 319
imp 33999 89
all 34000
imp 34001 89
imp 34002 206
= 1891 1063
imp 5041 1934
imp 34005 89
imp 34006 89
imp 34004 34007
imp 34008 89
imp 34009 89
all 34010
imp 34011 89
imp 34012 89
all 34013
imp 34014 89
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
all 34019
imp 34020 89
imp 12120 34021
imp 34022 89
imp 34003 34023
imp 34024 89
= 32098 319
imp 34026 89
all 34027
imp 34028 89
imp 34029 28858
= 320 424
imp 34031 89
all 34032
imp 34033 89
= 1891 1481
imp 1927 32394
imp 34036 89
imp 34037 89
imp 32120 34038
imp 34039 89
imp 34040 89
imp 34035 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
imp 34046 89
all 34047
imp 34048 89
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
imp 34034 34055
imp 34056 89
imp 34030 34057
imp 34058 89
imp 34025 34059
imp 33998 34060
= 1535 322
imp 34062 89
all 34063
imp 34064 89
imp 34065 206
= 32108 1342
imp 1585 32160
imp 34068 89
imp 34069 89
imp 34067 34070
imp 34071 89
imp 34072 89
all 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 34078 89
all 34079
imp 34080 89
imp 34081 89
all 34082
imp 34083 89
imp 28491 34084
imp 34085 89
imp 34066 34086
imp 34087 89
= 32184 322
imp 34089 89
all 34090
imp 34091 89
imp 34092 231
= 1350 1386
imp 34094 89
all 34095
imp 34096 89
= 32108 1824
imp 32132 2005
imp 34099 89
imp 34100 89
imp 32218 34101
imp 34102 89
imp 34103 89
imp 34098 34104
imp 34105 89
imp 34106 89
all 34107
imp 34108 89
imp 34109 89
all 34110
imp 34111 89
imp 34112 89
all 34113
imp 34114 89
imp 34115 89
all 34116
imp 34117 89
imp 34097 34118
imp 34119 89
imp 34093 34120
imp 34121 89
imp 34088 34122
imp 3852 34123
all 34124
spec 32559 17 32560
spec 34125 5 34126
spec 34061 1 34127
mp 27413 34128 5506
mp 33868 34129 5506
subst 33972 183 127 33973 34130
mp 33930 33931 34131
intro 34132
mp 33905 5506 34133
intro 34134
gen 34135
mp 33870 33871 34136
intro 34137
dne 34138
mp 33841 5506 34139
intro 34140
gen 34141
mp 33776 33807 34142
intro 34143
dne 34144
mp 33751 5506 34145
intro 34146
gen 34147
mp 211 33721 34148
intro 34149
dne 34150
mp 33622 5506 34151
intro 34152
= 32847 5
imp 34154 89
all 34155
imp 34156 89
imp 34157 1669
= 8 183
imp 34159 89
all 34160
imp 34161 89
= 1340 322
imp 4719 728
all 34164
all 34165
= 1350 4724
imp 34167 89
all 34168
imp 34169 89
+ 4729 321
= 17 34171
imp 34172 89
all 34173
imp 34174 89
imp 34175 89
imp 34170 34176
imp 34177 89
imp 34178 89
imp 34166 34179
imp 34180 89
imp 34181 89
imp 422 34182
imp 34183 89
imp 34184 89
all 34185
imp 34186 89
imp 34187 89
all 34188
imp 34189 89
imp 34190 2193
imp 34191 89
imp 34192 89
imp 34163 34193
imp 34194 89
imp 34195 89
all 34196
imp 34197 89
imp 34198 89
all 34199
imp 34200 89
imp 34201 89
all 34202
imp 34203 89
imp 34204 89
all 34205
imp 34206 89
imp 34162 34207
imp 34208 89
imp 34158 34209
imp 34210 89
spec 33620 51 5506
= 23974 5
imp 34213 89
all 34214
imp 34215 89
imp 34216 1669
= 8 258
imp 34218 89
all 34219
imp 34220 89
= 1340 424
imp 33598 2193
imp 34223 89
imp 34224 89
imp 34222 34225
imp 34226 89
imp 34227 89
all 34228
imp 34229 89
imp 34230 89
all 34231
imp 34232 89
imp 34233 89
all 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
imp 34221 34239
imp 34240 89
imp 34217 34241
imp 34242 89
spec 1750 6 5506
subst 34243 0 1 6614 34244
mp 34211 34212 34245
intro 34246
mp 33622 5506 34247
intro 34248
mp 207 34153 34249
intro 34250
dne 34251
gen 34252
intro 34253
gen 34254
mp 33625 33719 34255
mp 2355 33580 34256
intro 34257
imp 2078 89
imp 11341 89
imp 29854 89
imp 30439 24021
imp 977 34262
spec 225 17 5506
spec 34263 127 34264
imp 12140 89
imp 34266 26443
spec 1754 127 5506
spec 34267 17 34268
mp 34259 34269 5506
mp 2083 34265 34270
subst 2604 17 127 5506 10541
mp 11341 5506 34272
intro 34273
mp 34261 34271 34274
imp 1961 33936
imp 1927 33948
imp 34277 89
imp 34278 89
imp 1998 34279
imp 34280 89
imp 34281 89
imp 1963 34282
imp 34283 89
imp 34284 89
all 34285
imp 34286 89
imp 34287 89
all 34288
imp 34289 89
imp 34290 89
all 34291
imp 34292 89
imp 34293 89
all 34294
imp 34295 89
imp 326 34296
imp 34297 89
imp 34276 34298
imp 34299 89
imp 1885 1774
imp 1927 1857
imp 34302 89
imp 34303 89
imp 1816 34304
imp 34305 89
imp 34306 89
imp 1892 34307
imp 34308 89
imp 34309 89
all 34310
imp 34311 89
imp 34312 89
all 34313
imp 34314 89
imp 34315 89
all 34316
imp 34317 89
imp 34318 89
all 34319
imp 34320 89
imp 1890 34321
imp 34322 89
imp 34301 34323
imp 34324 89
imp 1773 2470
imp 1816 33977
imp 34327 89
imp 34328 89
imp 1781 34329
imp 34330 89
imp 34331 89
all 34332
imp 34333 89
imp 34334 89
all 34335
imp 34336 89
imp 34337 89
all 34338
imp 34339 89
imp 34340 89
all 34341
imp 34342 89
imp 1779 34343
imp 34344 89
imp 34326 34345
imp 34346 89
+ 319 5
= 34348 321
imp 32333 2786
imp 3556 16209
imp 34351 89
imp 34352 89
imp 5041 34353
imp 34354 89
imp 34355 89
imp 32339 34356
imp 34357 89
imp 34358 89
all 34359
imp 34360 89
imp 34361 89
all 34362
imp 34363 89
imp 34364 89
all 34365
imp 34366 89
imp 34367 89
all 34368
imp 34369 89
imp 32338 34370
imp 34371 89
imp 34350 34372
imp 34373 89
= 128 0
imp 32102 34375
+ 429 142
* 59 34377
= 34378 17
imp 34379 89
imp 1437 34380
imp 34381 89
imp 34382 89
imp 32132 34383
imp 34384 89
imp 34385 89
imp 32120 34386
imp 34387 89
imp 34388 89
imp 32109 34389
imp 34390 89
imp 34391 89
all 34392
imp 34393 89
imp 34394 89
all 34395
imp 34396 89
imp 34397 89
all 34398
imp 34399 89
imp 34400 89
all 34401
imp 34402 89
imp 32107 34403
imp 34404 89
imp 34376 34405
imp 34406 89
imp 32387 34407
imp 34374 34408
imp 34349 34409
+ 322 17
= 34411 423
imp 34412 32496
all 34413
+ 424 17
= 34415 429
= 4230 429
imp 34417 89
all 34418
imp 34419 89
imp 34420 1774
= 6125 486
imp 34422 89
all 34423
imp 34424 89
= 11430 1473
imp 4275 15217
imp 34427 89
imp 34428 89
imp 34426 34429
imp 34430 89
imp 34431 89
all 34432
imp 34433 89
imp 34434 89
all 34435
imp 34436 89
imp 34437 89
all 34438
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
imp 34425 34443
imp 34444 89
imp 34421 34445
imp 34446 89
= 4230 1386
imp 34448 89
all 34449
imp 34450 89
imp 34451 206
= 11747 1473
imp 11782 1931
imp 34454 89
imp 34455 89
imp 4275 34456
imp 34457 89
imp 34458 89
imp 34453 34459
imp 34460 89
imp 34461 89
all 34462
imp 34463 89
imp 34464 89
all 34465
imp 34466 89
imp 34467 89
all 34468
imp 34469 89
imp 34470 89
all 34471
imp 34472 89
imp 28062 34473
imp 34474 89
imp 34452 34475
imp 34476 89
= 4609 1386
imp 34478 89
all 34479
imp 34480 89
imp 34481 231
= 1535 1351
imp 34483 89
all 34484
imp 34485 89
= 11747 1789
imp 11782 2005
imp 34488 89
imp 34489 89
imp 4656 34490
imp 34491 89
imp 34492 89
imp 34487 34493
imp 34494 89
imp 34495 89
all 34496
imp 34497 89
imp 34498 89
all 34499
imp 34500 89
imp 34501 89
all 34502
imp 34503 89
imp 34504 89
all 34505
imp 34506 89
imp 34486 34507
imp 34508 89
imp 34482 34509
imp 34510 89
imp 34477 34511
imp 34447 34512
imp 34416 34513
all 34514
all 34515
= 1768 486
= 3485 142
imp 34518 89
all 34519
imp 34520 89
imp 34521 1774
= 143 1063
imp 34523 89
all 34524
imp 34525 89
= 1780 1594
imp 3532 1860
imp 34528 89
imp 34529 89
imp 34527 34530
imp 34531 89
imp 34532 89
all 34533
imp 34534 89
imp 34535 89
all 34536
imp 34537 89
imp 34538 89
all 34539
imp 34540 89
imp 34541 89
all 34542
imp 34543 89
imp 34526 34544
imp 34545 89
imp 34522 34546
imp 34547 89
= 3485 319
imp 34549 89
all 34550
imp 34551 89
imp 34552 206
= 1891 1594
imp 3532 1934
imp 34555 89
imp 34556 89
imp 34554 34557
imp 34558 89
imp 34559 89
all 34560
imp 34561 89
imp 34562 89
all 34563
imp 34564 89
imp 34565 89
all 34566
imp 34567 89
imp 34568 89
all 34569
imp 34570 89
imp 28106 34571
imp 34572 89
imp 34553 34573
imp 34574 89
= 12545 319
imp 34576 89
all 34577
imp 34578 89
imp 34579 231
= 320 1481
imp 34581 89
all 34582
imp 34583 89
= 1891 1595
imp 12590 2008
imp 34586 89
imp 34587 89
imp 34585 34588
imp 34589 89
imp 34590 89
all 34591
imp 34592 89
imp 34593 89
all 34594
imp 34595 89
imp 34596 89
all 34597
imp 34598 89
imp 34599 89
all 34600
imp 34601 89
imp 34584 34602
imp 34603 89
imp 34580 34604
imp 34605 89
imp 34575 34606
imp 34548 34607
imp 34517 34608
all 34609
all 34610
all 34611
spec 2036 142 5506
spec 34612 127 34613
spec 34516 1 34614
spec 34414 17 34615
spec 34410 5 34616
mp 2221 34617 5506
mp 34347 34618 5506
mp 34325 34619 5506
mp 34300 5506 34620
intro 34621
gen 34622
mp 2223 34275 34623
intro 34624
dne 34625
mp 2344 5506 34626
intro 34627
imp 1961 206
imp 1998 1934
imp 34630 89
imp 34631 89
imp 1963 34632
imp 34633 89
imp 34634 89
all 34635
imp 34636 89
imp 34637 89
all 34638
imp 34639 89
imp 34640 89
all 34641
imp 34642 89
imp 34643 89
all 34644
imp 34645 89
imp 326 34646
imp 34647 89
imp 34629 34648
imp 34649 89
= 1 18
= 13 51
imp 27284 1669
imp 2133 1726
imp 34654 89
imp 34655 89
imp 1508 34656
imp 34657 89
imp 34658 89
imp 27290 34659
imp 34660 89
imp 34661 89
all 34662
imp 34663 89
imp 34664 89
all 34665
imp 34666 89
imp 34667 89
all 34668
imp 34669 89
imp 34670 89
all 34671
imp 34672 89
imp 27289 34673
imp 34674 89
imp 34653 34675
imp 34676 89
imp 27339 2470
imp 2109 33977
imp 34679 89
imp 34680 89
imp 27345 34681
imp 34682 89
imp 34683 89
all 34684
imp 34685 89
imp 34686 89
all 34687
imp 34688 89
imp 34689 89
all 34690
imp 34691 89
imp 34692 89
all 34693
imp 34694 89
imp 27344 34695
imp 34696 89
imp 34678 34697
imp 34698 89
imp 27388 2749
imp 34699 34700
= 1350 321
imp 34702 89
all 34703
imp 34704 89
imp 34705 1774
= 2951 321
imp 34707 89
all 34708
imp 34709 89
= 3495 486
imp 1816 3559
imp 34712 89
imp 34713 89
imp 34711 34714
imp 34715 89
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
all 34720
imp 34721 89
imp 34722 89
all 34723
imp 34724 89
imp 34725 89
all 34726
imp 34727 89
imp 34710 34728
imp 34729 89
imp 34706 34730
imp 34731 89
imp 34705 206
imp 1816 12410
imp 34734 89
imp 34735 89
imp 34711 34736
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
imp 34741 89
all 34742
imp 34743 89
imp 34744 89
all 34745
imp 34746 89
imp 34747 89
all 34748
imp 34749 89
imp 34710 34750
imp 34751 89
imp 34733 34752
imp 34753 89
imp 34754 119
imp 34732 34755
all 34756
= 4615 127
imp 34758 89
all 34759
imp 34760 89
imp 34761 1774
= 128 423
imp 34763 89
all 34764
imp 34765 89
= 2084 1063
imp 5041 2136
imp 34768 89
imp 34769 89
imp 34767 34770
imp 34771 89
imp 34772 89
all 34773
imp 34774 89
imp 34775 89
all 34776
imp 34777 89
imp 34778 89
all 34779
imp 34780 89
imp 34781 89
all 34782
imp 34783 89
imp 34766 34784
imp 34785 89
imp 34762 34786
imp 34787 89
imp 34761 206
imp 5041 2161
imp 34790 89
imp 34791 89
imp 34767 34792
imp 34793 89
imp 34794 89
all 34795
imp 34796 89
imp 34797 89
all 34798
imp 34799 89
imp 34800 89
all 34801
imp 34802 89
imp 34803 89
all 34804
imp 34805 89
imp 34766 34806
imp 34807 89
imp 34789 34808
imp 34809 89
imp 34810 119
imp 34788 34811
all 34812
all 34813
spec 2187 17 5506
spec 34814 17 34815
spec 34757 5 34816
spec 34701 51 34817
imp 2701 2470
= 1780 142
imp 1696 33977
imp 34821 89
imp 34822 89
imp 34820 34823
imp 34824 89
imp 34825 89
all 34826
imp 34827 89
imp 34828 89
all 34829
imp 34830 89
imp 34831 89
all 34832
imp 34833 89
imp 34834 89
all 34835
imp 34836 89
imp 977 34837
imp 34838 89
imp 34819 34839
imp 34840 89
subst 34841 127 17 5506 5506
mp 27311 34818 34842
spec 2214 17 5506
mp 34677 34843 34844
subst 2623 5 51 34845 8729
= 246 51
imp 1955 206
imp 1885 34848
imp 23162 206
imp 12146 34850
all 34851
spec 2073 127 5506
spec 34852 183 34853
spec 34849 1 34854
subst 5151 127 17 5506 12479
spec 107 183 5506
subst 10721 17 127 34856 34857
mp 2219 34855 34858
mp 2285 34859 5506
subst 586 1 0 34860 6613
subst 34847 0 1 34861 12045
subst 34652 51 5 34846 34862
subst 34651 8 51 34863 13922
imp 10721 1669
= 1891 142
imp 1927 1726
imp 34867 89
imp 34868 89
imp 1696 34869
imp 34870 89
imp 34871 89
imp 34866 34872
imp 34873 89
imp 34874 89
all 34875
imp 34876 89
imp 34877 89
all 34878
imp 34879 89
imp 34880 89
all 34881
imp 34882 89
imp 34883 89
all 34884
imp 34885 89
imp 24021 34886
imp 34887 89
imp 34865 34888
imp 34889 89
= 258 208
subst 34891 17 127 34856 9021
spec 2214 183 5506
subst 34890 183 258 34892 34893
subst 34650 51 8 34864 34894
mp 2344 5506 34895
intro 34896
mp 34260 34628 34897
intro 34898
dne 34899
mp 2344 5506 34900
intro 34901
= 13 0
imp 1773 206
imp 1816 2966
imp 34905 89
imp 34906 89
imp 1781 34907
imp 34908 89
imp 34909 89
all 34910
imp 34911 89
imp 34912 89
all 34913
imp 34914 89
imp 34915 89
all 34916
imp 34917 89
imp 34918 89
all 34919
imp 34920 89
imp 1779 34921
imp 34922 89
imp 34904 34923
imp 34924 89
imp 34925 206
imp 1773 34926
spec 34852 17 34853
spec 34927 5 34928
mp 2078 34929 5506
mp 2157 34930 5506
subst 2623 5 0 34931 8729
= 2 0
imp 977 12140
imp 1773 34934
spec 12153 17 12154
spec 34935 183 34936
mp 2078 34937 5506
mp 27892 34938 29001
mp 2219 34855 34939
mp 2285 34940 5506
subst 586 1 0 34941 6613
subst 34933 0 1 34942 24605
subst 34903 0 5 34932 34943
subst 34651 8 0 34944 13922
imp 12136 1338
= 8 322
imp 34947 89
all 34948
imp 34949 89
= 1340 1351
imp 1998 1446
imp 34952 89
imp 34953 89
imp 34951 34954
imp 34955 89
imp 34956 89
all 34957
imp 34958 89
imp 34959 89
all 34960
imp 34961 89
imp 34962 89
all 34963
imp 34964 89
imp 34965 89
all 34966
imp 34967 89
imp 34950 34968
imp 34969 89
imp 34946 34970
imp 34971 89
imp 12136 34972
spec 1469 258 5506
spec 34973 183 34974
= 1957 6
imp 34976 89
all 34977
imp 34978 89
imp 12140 34979
spec 190 258 5506
spec 34980 17 34981
mp 2078 34982 5506
mp 2290 34975 34983
subst 34650 0 8 34945 34984
mp 2344 5506 34985
intro 34986
mp 34259 34902 34987
intro 34988
dne 34989
intro 34990
intro 34991
gen 34992
gen 34993
gen 34994
gen 34995
mp 2350 34258 34996
intro 34997
spec 1148 1 5506
* 52 51
= 35000 1
= 6888 5
= 8495 17
= 1721 5
imp 35004 34677
imp 1216 35005
imp 1242 35006
imp 1242 35007
imp 35003 35008
= 9005 127
imp 23276 89
imp 1297 35011
imp 35012 89
imp 35013 89
imp 422 35014
imp 35015 89
imp 35016 89
all 35017
imp 35018 89
imp 35019 89
all 35020
imp 35021 89
imp 27339 1669
imp 1851 1726
imp 35024 89
imp 35025 89
imp 2109 35026
imp 35027 89
imp 35028 89
imp 27345 35029
imp 35030 89
imp 35031 89
all 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
imp 35037 89
all 35038
imp 35039 89
imp 35040 89
all 35041
imp 35042 89
imp 27344 35043
imp 35044 89
imp 35023 35045
imp 35046 89
imp 1722 35047
imp 1216 35048
imp 1324 35049
imp 35022 35050
imp 35010 35051
all 35052
= 10561 142
imp 34705 1669
imp 3556 1726
imp 35056 89
imp 35057 89
imp 1816 35058
imp 35059 89
imp 35060 89
imp 34711 35061
imp 35062 89
imp 35063 89
all 35064
imp 35065 89
imp 35066 89
all 35067
imp 35068 89
imp 35069 89
all 35070
imp 35071 89
imp 35072 89
all 35073
imp 35074 89
imp 34710 35075
imp 35076 89
imp 35055 35077
imp 35078 89
imp 1722 35079
imp 1216 35080
imp 1413 35081
imp 1696 35082
imp 35054 35083
all 35084
all 35085
imp 5176 1669
imp 1622 1726
imp 35088 89
imp 35089 89
imp 5041 35090
imp 35091 89
imp 35092 89
imp 5182 35093
imp 35094 89
imp 35095 89
all 35096
imp 35097 89
imp 35098 89
all 35099
imp 35100 89
imp 35101 89
all 35102
imp 35103 89
imp 35104 89
all 35105
imp 35106 89
imp 5181 35107
imp 35108 89
imp 35087 35109
imp 35110 89
imp 1722 35111
imp 1437 35112
imp 1532 35113
imp 1378 35114
imp 3158 35115
all 35116
all 35117
all 35118
imp 11424 1540
imp 11455 1628
imp 35121 89
imp 35122 89
imp 1585 35123
imp 35124 89
imp 35125 89
imp 11431 35126
imp 35127 89
imp 35128 89
all 35129
imp 35130 89
imp 35131 89
all 35132
imp 35133 89
imp 35134 89
all 35135
imp 35136 89
imp 35137 89
all 35138
imp 35139 89
imp 11429 35140
imp 35141 89
imp 35120 35142
imp 35143 89
imp 1534 35144
imp 1437 35145
imp 2133 35146
imp 1508 35147
imp 27290 35148
all 35149
all 35150
all 35151
all 35152
imp 4234 1540
imp 4275 1631
imp 35155 89
imp 35156 89
imp 4240 35157
imp 35158 89
imp 35159 89
all 35160
imp 35161 89
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
imp 4239 35171
imp 35172 89
imp 35154 35173
imp 35174 89
imp 1534 35175
imp 1437 35176
imp 1532 35177
imp 2109 35178
imp 33753 35179
all 35180
all 35181
all 35182
all 35183
all 35184
spec 1663 5 5506
spec 35185 5 35186
spec 35153 51 35187
spec 35119 0 35188
spec 35086 1 35189
spec 35053 1 35190
spec 35009 51 35191
mp 35002 35192 8499
mp 1112 35193 5506
mp 1112 35194 5506
mp 743 35195 5506
* 6846 51
= 35197 1
spec 53 1 5506
= 35197 52
refl 35000
law 35201
subst 35200 52 1 35199 35202
subst 35198 52 1 35199 35203
mp 35001 35196 35204
mp 27280 5506 35205
intro 35206
gen 35207
mp 1147 34999 35208
intro 35209
dne 35210
gen 35211
mp 2215 34998 35212
intro 35213
imp 1437 89
all 35215
spec 1148 17 5506
= 69 208
imp 35218 89
all 35219
spec 213 59 5506
= 0 59
spec 12474 59 12475
= 246 163
imp 35224 89
all 35225
imp 35226 89
imp 250 35227
imp 911 35228
spec 754 5 5506
spec 35229 1 35230
imp 28287 250
spec 2039 423 5506
spec 35232 5 35233
mp 2133 35234 5506
mp 747 35231 35235
imp 1385 3612
imp 35237 89
imp 35238 89
imp 422 35239
imp 35240 89
imp 35241 89
all 35242
imp 35243 89
imp 35244 89
all 35245
imp 35246 89
imp 35247 250
spec 2039 127 5506
spec 35248 1 35249
mp 1437 35250 5506
mp 250 35236 35251
mp 751 35223 35252
subst 25568 59 0 5506 7390
mp 35222 35253 35254
intro 35255
mp 100 35221 35256
= 423 321
* 423 208
* 321 208
= 35259 35260
* 429 208
= 35262 35259
= 429 423
imp 35263 35264
* 486 208
= 35266 236
= 486 5
imp 35267 35268
all 35269
spec 244 423 5506
spec 35270 321 35271
spec 35265 1 35272
= 3448 3115
= 31346 1
= 25343 1
= 1 25171
subst 35277 25178 25320 25423 25421
subst 35276 25336 25320 25341 25348
subst 35276 25320 25178 35278 35279
= 4615 1791
imp 35281 89
all 35282
imp 35283 89
+ 1796 423
= 17 35285
imp 35286 89
all 35287
imp 35288 89
imp 35289 89
imp 35284 35290
imp 35291 89
imp 35292 89
imp 1788 35293
imp 35294 89
imp 35295 89
imp 422 35296
imp 35297 89
imp 35298 89
all 35299
imp 35300 89
imp 35301 89
all 35302
imp 35303 89
= 34377 486
= 3485 486
imp 35306 89
all 35307
imp 35308 89
imp 35309 21219
= 6148 1063
imp 35311 89
all 35312
imp 35313 89
= 15322 1594
imp 15347 21231
imp 35316 89
imp 35317 89
imp 3532 35318
imp 35319 89
imp 35320 89
imp 35315 35321
imp 35322 89
imp 35323 89
all 35324
imp 35325 89
imp 35326 89
all 35327
imp 35328 89
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
all 35333
imp 35334 89
imp 35314 35335
imp 35336 89
imp 35310 35337
imp 35338 89
= 4371 1063
imp 35340 89
all 35341
imp 35342 89
imp 35343 21260
= 9402 1342
imp 35345 89
all 35346
imp 35347 89
= 9407 1557
imp 9432 21271
imp 35350 89
imp 35351 89
imp 4416 35352
imp 35353 89
imp 35354 89
imp 35349 35355
imp 35356 89
imp 35357 89
all 35358
imp 35359 89
imp 35360 89
all 35361
imp 35362 89
imp 35363 89
all 35364
imp 35365 89
imp 35366 89
all 35367
imp 35368 89
imp 35348 35369
imp 35370 89
imp 35344 35371
imp 35372 89
+ 486 321
= 35374 1063
= 1535 1597
imp 35376 89
all 35377
imp 35378 89
+ 1602 429
= 17 35380
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
imp 35379 35385
imp 35386 89
imp 35387 89
imp 1593 35388
imp 35389 89
imp 35390 89
imp 422 35391
imp 35392 89
imp 35393 89
all 35394
imp 35395 89
imp 35396 89
all 35397
imp 35398 89
* 601 423
= 35400 142
imp 28205 35401
imp 35304 35402
imp 35399 35403
imp 35375 35404
imp 35373 35405
= 3933 1342
imp 35407 89
all 35408
imp 35409 89
imp 35410 21350
= 9665 1473
imp 35412 89
all 35413
imp 35414 89
= 9670 1586
imp 9695 21357
imp 35417 89
imp 35418 89
imp 3979 35419
imp 35420 89
imp 35421 89
imp 35416 35422
imp 35423 89
imp 35424 89
all 35425
imp 35426 89
imp 35427 89
all 35428
imp 35429 89
imp 35430 89
all 35431
imp 35432 89
imp 35433 89
all 35434
imp 35435 89
imp 35415 35436
imp 35437 89
imp 35411 35438
imp 35439 89
+ 1063 423
= 35441 1342
= 4230 1560
imp 35443 89
all 35444
imp 35445 89
+ 1565 486
= 17 35447
imp 35448 89
all 35449
imp 35450 89
imp 35451 89
imp 35446 35452
imp 35453 89
imp 35454 89
imp 1556 35455
imp 35456 89
imp 35457 89
imp 422 35458
imp 35459 89
imp 35460 89
all 35461
imp 35462 89
imp 35463 89
all 35464
imp 35465 89
= 16204 321
imp 28574 35467
imp 1622 35468
imp 35466 35469
imp 35442 35470
imp 35440 35471
all 35472
= 3687 1473
imp 35474 89
all 35475
imp 35476 89
= 486 0
imp 35477 35478
= 11048 1594
imp 35480 89
all 35481
imp 35482 89
= 11053 1549
* 59 1594
= 35485 17
imp 35486 89
imp 1437 35487
imp 35488 89
imp 35489 89
imp 11078 35490
imp 35491 89
imp 35492 89
imp 3734 35493
imp 35494 89
imp 35495 89
imp 35484 35496
imp 35497 89
imp 35498 89
all 35499
imp 35500 89
imp 35501 89
all 35502
imp 35503 89
imp 35504 89
all 35505
imp 35506 89
imp 35507 89
all 35508
imp 35509 89
imp 35483 35510
imp 35511 89
imp 35479 35512
imp 35513 89
+ 1342 429
= 35515 1473
imp 28287 1624
imp 11455 35517
imp 4275 35518
imp 35516 35519
imp 35514 35520
all 35521
all 35522
= 4095 1594
imp 35524 89
all 35525
imp 35526 89
= 1063 0
imp 35527 35528
= 11149 1557
imp 35530 89
all 35531
imp 35532 89
= 11154 4105
* 59 1557
= 35535 17
imp 35536 89
imp 1437 35537
imp 35538 89
imp 35539 89
imp 11179 35540
imp 35541 89
imp 35542 89
imp 4142 35543
imp 35544 89
imp 35545 89
imp 35534 35546
imp 35547 89
imp 35548 89
all 35549
imp 35550 89
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
imp 35557 89
all 35558
imp 35559 89
imp 35533 35560
imp 35561 89
imp 35529 35562
imp 35563 89
imp 1437 21227
imp 15347 35565
imp 3532 35566
imp 35315 35567
imp 35564 35568
all 35569
all 35570
all 35571
= 9219 1557
imp 35573 89
all 35574
imp 35575 89
imp 35576 1540
= 16300 1586
imp 35578 89
all 35579
imp 35580 89
= 16305 3497
imp 16330 1628
imp 35583 89
imp 35584 89
imp 9265 35585
imp 35586 89
imp 35587 89
imp 35582 35588
imp 35589 89
imp 35590 89
all 35591
imp 35592 89
imp 35593 89
all 35594
imp 35595 89
imp 35596 89
all 35597
imp 35598 89
imp 35599 89
all 35600
imp 35601 89
imp 35581 35602
imp 35603 89
imp 35577 35604
imp 35605 89
imp 9432 1756
imp 4416 35607
imp 35349 35608
imp 35606 35609
all 35610
all 35611
all 35612
all 35613
imp 17992 1540
imp 9572 1631
imp 35616 89
imp 35617 89
imp 17998 35618
imp 35619 89
imp 35620 89
all 35621
imp 35622 89
imp 35623 89
all 35624
imp 35625 89
imp 35626 89
all 35627
imp 35628 89
imp 35629 89
all 35630
imp 35631 89
imp 17997 35632
imp 35633 89
imp 35615 35634
imp 35635 89
= 1471 1586
imp 3979 1757
imp 35637 35638
imp 35636 35639
all 35640
all 35641
all 35642
all 35643
all 35644
spec 1766 486 5506
spec 35645 429 35646
spec 35614 321 35647
spec 35572 142 35648
spec 35523 127 35649
spec 35473 17 35650
spec 35406 5 35651
mp 35339 35652 5506
mp 35305 35653 5506
mp 35304 35654 5506
mp 2109 35655 5506
mp 1413 35656 5506
subst 25349 25342 127 35657 25347
subst 11342 25342 25178 35280 35658
imp 35309 21260
imp 15347 21271
imp 35661 89
imp 35662 89
imp 3532 35663
imp 35664 89
imp 35665 89
imp 35315 35666
imp 35667 89
imp 35668 89
all 35669
imp 35670 89
imp 35671 89
all 35672
imp 35673 89
imp 35674 89
all 35675
imp 35676 89
imp 35677 89
all 35678
imp 35679 89
imp 35314 35680
imp 35681 89
imp 35660 35682
imp 35683 89
imp 35343 21350
imp 9432 21357
imp 35686 89
imp 35687 89
imp 4416 35688
imp 35689 89
imp 35690 89
imp 35349 35691
imp 35692 89
imp 35693 89
all 35694
imp 35695 89
imp 35696 89
all 35697
imp 35698 89
imp 35699 89
all 35700
imp 35701 89
imp 35702 89
all 35703
imp 35704 89
imp 35348 35705
imp 35706 89
imp 35685 35707
imp 35708 89
* 601 429
= 35710 142
imp 28205 35711
imp 35304 35712
imp 35399 35713
imp 35375 35714
imp 35709 35715
imp 35410 35478
imp 9695 35490
imp 35718 89
imp 35719 89
imp 3979 35720
imp 35721 89
imp 35722 89
imp 35416 35723
imp 35724 89
imp 35725 89
all 35726
imp 35727 89
imp 35728 89
all 35729
imp 35730 89
imp 35731 89
all 35732
imp 35733 89
imp 35734 89
all 35735
imp 35736 89
imp 35415 35737
imp 35738 89
imp 35717 35739
imp 35740 89
= 1623 321
imp 28574 35742
imp 1622 35743
imp 35466 35744
imp 35442 35745
imp 35741 35746
all 35747
imp 35477 35528
imp 11078 35540
imp 35750 89
imp 35751 89
imp 3734 35752
imp 35753 89
imp 35754 89
imp 35484 35755
imp 35756 89
imp 35757 89
all 35758
imp 35759 89
imp 35760 89
all 35761
imp 35762 89
imp 35763 89
all 35764
imp 35765 89
imp 35766 89
all 35767
imp 35768 89
imp 35483 35769
imp 35770 89
imp 35749 35771
imp 35772 89
imp 28287 21227
imp 11455 35774
imp 4275 35775
imp 35516 35776
imp 35773 35777
all 35778
all 35779
= 1342 0
imp 35527 35781
* 59 1586
= 35783 17
imp 35784 89
imp 1437 35785
imp 35786 89
imp 35787 89
imp 11179 35788
imp 35789 89
imp 35790 89
imp 4142 35791
imp 35792 89
imp 35793 89
imp 35534 35794
imp 35795 89
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
imp 35802 89
all 35803
imp 35804 89
imp 35805 89
all 35806
imp 35807 89
imp 35533 35808
imp 35809 89
imp 35782 35810
imp 35811 89
imp 1437 21267
imp 15347 35813
imp 3532 35814
imp 35315 35815
imp 35812 35816
all 35817
all 35818
all 35819
spec 35614 423 35647
spec 35820 142 35821
spec 35780 127 35822
spec 35748 17 35823
spec 35716 5 35824
mp 35684 35825 5506
mp 35305 35826 5506
mp 35304 35827 5506
mp 2109 35828 5506
mp 1413 35829 5506
subst 35275 127 25178 35659 35830
subst 35275 31343 31330 31344 31350
subst 31351 31345 31330 35832 31349
subst 31375 31330 31345 35833 31410
subst 31375 31345 25178 35831 35834
subst 35274 69 208 5506 35835
mp 35261 35273 35836
mp 35258 5506 35837
intro 35838
gen 35839
mp 35220 35257 35840
intro 35841
dne 35842
mp 15907 5506 35843
intro 35844
gen 35845
mp 35216 35217 35846
intro 35847
dne 35848
mp 15906 5506 35849
intro 35850
gen 35851
mp 28207 28208 35852
intro 35853
dne 35854
mp 11341 5506 35855
intro 35856
gen 35857
mp 28207 28208 35858
intro 35859
dne 35860
mp 37 5506 35861
intro 35862
gen 35863
mp 2082 34270 35864
intro 35865
dne 35866
mp 119 5506 35867
intro 35868
spec 34927 1 34928
mp 2078 35870 5506
mp 2182 35871 5506
subst 586 1 0 35872 6613
subst 2749 0 1 35873 34931
mp 119 5506 35874
intro 35875
mp 34259 35869 35876
intro 35877
dne 35878
intro 35879
intro 35880
gen 35881
gen 35882
gen 35883
gen 35884
mp 2188 35214 35885
intro 35886
mp 2045 5506 5506
intro 35888
intro 35889
mp 2068 5506 35890
intro 35891
dne 35892
mp 2044 35893 5506
intro 35894
intro 35895
gen 35896
gen 35897
gen 35898
mp 2074 35887 35899
intro 35900
imp 1160 250
all 35902
imp 2039 35903
all 35904
imp 1216 250
all 35906
ind 2039
subst 586 1 51 28873 6613
spec 256 0 5506
subst 250 51 1 35909 35910
intro 35911
gen 35912
mp 35907 35908 35913
subst 2623 5 1175 5506 8729
= 246 327
imp 35916 89
all 35917
imp 35918 89
imp 250 35919
imp 12186 35920
spec 754 183 5506
spec 35921 1 35922
spec 256 17 5506
mp 30584 35923 35924
imp 1437 250
spec 35926 1 5506
mp 1174 35927 5506
mp 250 35925 35928
subst 250 1175 5 35915 35929
intro 35930
mp 1176 35931 29026
intro 35932
mp 1174 35933 29034
intro 35934
mp 1179 35935 5506
mp 747 5506 35936
intro 35937
gen 35938
mp 1181 28906 35939
intro 35940
dne 35941
intro 35942
gen 35943
intro 35944
gen 35945
mp 35905 35914 35946
mp 2040 35901 35947
intro 35948
imp 32102 33936
imp 32132 33948
imp 35951 89
imp 35952 89
imp 32120 35953
imp 35954 89
imp 35955 89
imp 32109 35956
imp 35957 89
imp 35958 89
all 35959
imp 35960 89
imp 35961 89
all 35962
imp 35963 89
imp 35964 89
all 35965
imp 35966 89
imp 35967 89
all 35968
imp 35969 89
imp 32107 35970
imp 35971 89
imp 35950 35972
imp 35973 89
= 2956 0
imp 32188 35975
* 59 5341
= 35977 17
imp 35978 89
imp 1437 35979
imp 35980 89
imp 35981 89
imp 4691 35982
imp 35983 89
imp 35984 89
imp 32218 35985
imp 35986 89
imp 35987 89
imp 32194 35988
imp 35989 89
imp 35990 89
all 35991
imp 35992 89
imp 35993 89
all 35994
imp 35995 89
imp 35996 89
all 35997
imp 35998 89
imp 35999 89
all 36000
imp 36001 89
imp 32193 36002
imp 36003 89
imp 35976 36004
imp 36005 89
imp 34481 33655
* 59 7075
= 36008 17
imp 36009 89
imp 1437 36010
imp 36011 89
imp 36012 89
imp 11782 36013
imp 36014 89
imp 36015 89
imp 4656 36016
imp 36017 89
imp 36018 89
imp 34487 36019
imp 36020 89
imp 36021 89
all 36022
imp 36023 89
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
all 36028
imp 36029 89
imp 36030 89
all 36031
imp 36032 89
imp 34486 36033
imp 36034 89
imp 36007 36035
imp 36036 89
* 322 1
* 1298 36038
* 36039 1340
* 1386 17
= 36040 36041
+ 33146 1
= 36043 4724
imp 36044 89
all 36045
imp 36046 89
+ 4729 33145
= 17 36048
imp 36049 89
all 36050
imp 36051 89
imp 36052 89
imp 36047 36053
imp 36054 89
imp 36055 89
imp 34166 36056
imp 36057 89
imp 36058 89
imp 422 36059
imp 36060 89
imp 36061 89
all 36062
imp 36063 89
imp 36064 89
all 36065
imp 36066 89
+ 33173 1
= 36068 2236
imp 36069 89
all 36070
imp 36071 89
+ 2241 33172
= 17 36073
imp 36074 89
all 36075
imp 36076 89
imp 36077 89
imp 36072 36078
imp 36079 89
imp 36080 89
imp 2233 36081
imp 36082 89
imp 36083 89
imp 422 36084
imp 36085 89
imp 36086 89
all 36087
imp 36088 89
imp 36089 89
all 36090
imp 36091 89
+ 33202 1
= 36093 1902
imp 36094 89
all 36095
imp 36096 89
+ 1907 33201
= 17 36098
imp 36099 89
all 36100
imp 36101 89
imp 36102 89
imp 36097 36103
imp 36104 89
imp 36105 89
imp 1899 36106
imp 36107 89
imp 36108 89
imp 422 36109
imp 36110 89
imp 36111 89
all 36112
imp 36113 89
imp 36114 89
all 36115
imp 36116 89
+ 424 322
= 36118 1386
+ 1386 424
= 36120 1351
* 1789 423
s 36122
+ 36123 1
= 36124 1973
imp 36125 89
all 36126
imp 36127 89
+ 1978 36122
= 17 36129
imp 36130 89
all 36131
imp 36132 89
imp 36133 89
imp 36128 36134
imp 36135 89
imp 36136 89
imp 1970 36137
imp 36138 89
imp 36139 89
imp 422 36140
imp 36141 89
imp 36142 89
all 36143
imp 36144 89
imp 36145 89
all 36146
imp 36147 89
imp 2233 11822
imp 36149 89
imp 36150 89
imp 422 36151
imp 36152 89
imp 36153 89
all 36154
imp 36155 89
imp 36156 89
all 36157
imp 36158 89
* 36041 1
* 36160 1999
= 36161 33145
= 12545 1351
imp 36163 89
all 36164
imp 36165 89
= 1999 0
imp 36166 36167
= 4230 1481
imp 36169 89
all 36170
imp 36171 89
= 13147 1595
* 59 7117
= 36174 17
imp 36175 89
imp 1437 36176
imp 36177 89
imp 36178 89
imp 13172 36179
imp 36180 89
imp 36181 89
imp 12590 36182
imp 36183 89
imp 36184 89
imp 36173 36185
imp 36186 89
imp 36187 89
all 36188
imp 36189 89
imp 36190 89
all 36191
imp 36192 89
imp 36193 89
all 36194
imp 36195 89
imp 36196 89
all 36197
imp 36198 89
imp 36172 36199
imp 36200 89
imp 36168 36201
imp 36202 89
imp 36162 36203
imp 36159 36204
imp 36117 36205
imp 36148 36206
imp 36121 36207
+ 1351 1386
= 36209 1481
* 1595 429
s 36211
+ 36212 1
= 36213 4666
imp 36214 89
all 36215
imp 36216 89
+ 4671 36211
= 17 36218
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
imp 36217 36223
imp 36224 89
imp 36225 89
imp 4663 36226
imp 36227 89
imp 36228 89
imp 422 36229
imp 36230 89
imp 36231 89
all 36232
imp 36233 89
imp 36234 89
all 36235
imp 36236 89
imp 1899 13200
imp 36238 89
imp 36239 89
imp 422 36240
imp 36241 89
imp 36242 89
all 36243
imp 36244 89
imp 36245 89
all 36246
imp 36247 89
= 33943 33172
= 17065 1481
imp 36250 89
all 36251
imp 36252 89
= 7083 0
imp 36253 36254
= 3485 1824
imp 36256 89
all 36257
imp 36258 89
= 13305 1558
* 59 7810
= 36261 17
imp 36262 89
imp 1437 36263
imp 36264 89
imp 36265 89
imp 13330 36266
imp 36267 89
imp 36268 89
imp 17109 36269
imp 36270 89
imp 36271 89
imp 36260 36272
imp 36273 89
imp 36274 89
all 36275
imp 36276 89
imp 36277 89
all 36278
imp 36279 89
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
all 36284
imp 36285 89
imp 36259 36286
imp 36287 89
imp 36255 36288
imp 36289 89
imp 36249 36290
imp 36248 36291
imp 32132 36292
imp 36237 36293
imp 36210 36294
all 36295
+ 1481 1351
= 36297 1824
imp 1970 13370
imp 36299 89
imp 36300 89
imp 422 36301
imp 36302 89
imp 36303 89
all 36304
imp 36305 89
imp 36306 89
all 36307
imp 36308 89
= 17215 1824
imp 36310 89
all 36311
imp 36312 89
= 5341 0
imp 36313 36314
= 4371 1789
imp 36316 89
all 36317
imp 36318 89
= 17531 4248
* 59 7876
= 36321 17
imp 36322 89
imp 1437 36323
imp 36324 89
imp 36325 89
imp 17556 36326
imp 36327 89
imp 36328 89
imp 17259 36329
imp 36330 89
imp 36331 89
imp 36320 36332
imp 36333 89
imp 36334 89
all 36335
imp 36336 89
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
all 36341
imp 36342 89
imp 36343 89
all 36344
imp 36345 89
imp 36319 36346
imp 36347 89
imp 36315 36348
imp 36349 89
imp 35978 36350
imp 36309 36351
imp 4691 36352
imp 32218 36353
imp 36298 36354
all 36355
all 36356
= 16720 1789
imp 36358 89
all 36359
imp 36360 89
= 7075 0
imp 36361 36362
= 3933 1595
imp 36364 89
all 36365
imp 36366 89
= 17718 3505
+ 1594 1473
* 59 36369
= 36370 17
imp 36371 89
imp 1437 36372
imp 36373 89
imp 36374 89
imp 17743 36375
imp 36376 89
imp 36377 89
imp 16764 36378
imp 36379 89
imp 36380 89
imp 36368 36381
imp 36382 89
imp 36383 89
all 36384
imp 36385 89
imp 36386 89
all 36387
imp 36388 89
imp 36389 89
all 36390
imp 36391 89
imp 36392 89
all 36393
imp 36394 89
imp 36367 36395
imp 36396 89
imp 36363 36397
imp 36398 89
imp 36009 36399
imp 1437 36400
imp 11782 36401
imp 4656 36402
imp 34487 36403
all 36404
all 36405
all 36406
= 4839 1595
imp 36408 89
all 36409
imp 36410 89
imp 36411 1540
= 3687 1558
imp 36413 89
all 36414
imp 36415 89
= 18912 4389
imp 18937 1628
imp 36418 89
imp 36419 89
imp 4885 36420
imp 36421 89
imp 36422 89
imp 36417 36423
imp 36424 89
imp 36425 89
all 36426
imp 36427 89
imp 36428 89
all 36429
imp 36430 89
imp 36431 89
all 36432
imp 36433 89
imp 36434 89
all 36435
imp 36436 89
imp 36416 36437
imp 36438 89
imp 36412 36439
imp 36440 89
imp 1534 36441
imp 1437 36442
imp 13172 36443
imp 12590 36444
imp 36173 36445
all 36446
all 36447
all 36448
all 36449
= 1471 1558
= 14029 423
imp 36452 89
all 36453
imp 36454 89
imp 36455 1540
= 1542 4248
imp 36457 89
all 36458
imp 36459 89
= 1547 3952
imp 14074 1631
imp 36462 89
imp 36463 89
imp 36461 36464
imp 36465 89
imp 36466 89
all 36467
imp 36468 89
imp 36469 89
all 36470
imp 36471 89
imp 36472 89
all 36473
imp 36474 89
imp 36475 89
all 36476
imp 36477 89
imp 36460 36478
imp 36479 89
imp 36456 36480
imp 36481 89
imp 1534 36482
imp 1437 36483
imp 1532 36484
imp 17109 36485
imp 36451 36486
all 36487
all 36488
all 36489
all 36490
all 36491
spec 1663 1386 5506
spec 36492 424 36493
spec 36450 1340 36494
spec 36407 322 36495
spec 36357 36041 36496
spec 36296 1298 36497
spec 36208 36038 36498
= 36120 1
+ 424 321
s 36501
+ 1386 423
s 36503
= 36504 208
refl 36502
law 36506
subst 36505 36501 429 5506 36507
+ 321 423
+ 51 36509
+ 51 36510
= 1 36504
= 36504 1
+ 36510 51
+ 423 429
+ 51 36515
+ 36516 51
= 36517 1
+ 36509 51
+ 51 36519
+ 36515 51
+ 51 36521
= 36522 246
= 36521 1
+ 321 13578
+ 423 246
+ 51 1542
= 36526 36527
+ 429 8
+ 5 6125
= 36529 36530
all 36531
spec 34 321 5506
spec 36532 51 36533
spec 36528 423 36534
+ 321 13605
+ 423 13610
= 36537 1542
refl 36536
law 36539
subst 36538 13605 13578 13609 36540
+ 36515 1
+ 423 6125
= 36542 36543
+ 429 5
+ 36545 1
= 36546 36529
all 36547
spec 23 321 5506
spec 36548 423 36549
spec 36544 51 36550
subst 36524 36536 36525 36541 36551
subst 36524 36525 36510 36535 36552
refl 36520
law 36554
subst 36523 36519 36510 36553 36555
+ 36516 1
+ 51 36542
= 36557 36558
+ 51 8
= 27778 36560
all 36561
spec 23 51 5506
spec 36562 36509 36563
spec 36559 51 36564
subst 36518 36520 36511 36556 36565
s 36510
= 1 36517
+ 36510 0
s 36569
+ 36516 0
s 36571
= 36572 208
add0 36510
law 36574
refl 36570
law 36576
subst 36573 36569 36510 36575 36577
addS 36510 0
law 36579
subst 36518 36570 36567 36578 36580
refl 36514
law 36582
subst 36568 36514 36567 36581 36583
= 36503 1
+ 13578 321
+ 13580 423
= 36587 1
+ 51 7083
+ 51 5341
= 36590 246
spec 13607 321 13608
refl 36589
law 36593
subst 36591 7083 36509 36592 36594
+ 13580 1
+ 51 6125
= 36596 36597
spec 36562 423 36563
spec 36598 321 36599
subst 36588 36589 36510 36595 36600
+ 1 423
= 36503 36602
refl 36501
law 36604
subst 36603 424 13578 13629 36605
subst 36585 36586 36510 36601 36606
subst 36505 36501 36510 36607 36507
subst 36513 36567 36514 36584 36608
subst 36513 36514 36511 36566 36609
subst 36512 36502 36511 36610 36507
+ 51 321
+ 13578 36612
+ 13580 13578
= 36614 1
+ 423 36612
+ 51 36616
+ 429 13578
+ 51 36618
= 36619 246
= 36618 1
+ 429 246
= 36622 36597
+ 486 8
+ 5 6148
= 36624 36625
all 36626
spec 34 423 5506
spec 36627 51 36628
spec 36623 321 36629
subst 36621 36589 36510 36595 36630
refl 36617
law 36632
subst 36620 36616 36510 36631 36633
spec 36598 36612 36599
subst 36615 36617 36511 36634 36635
+ 13578 322
+ 13580 424
= 36638 36596
= 424 1
= 1542 36602
spec 15 321 5506
spec 36641 51 36642
= 1 13605
= 13605 1
= 13614 208
add0 321
law 36647
refl 25502
law 36649
subst 36646 25501 321 36648 36650
addS 321 0
law 36652
subst 36645 25502 322 36651 36653
refl 25831
law 36655
subst 36644 25831 322 36654 36656
subst 36640 25831 36612 36643 36657
refl 36637
law 36659
subst 36639 322 36612 36658 36660
+ 1 424
= 36120 36662
refl 36118
law 36664
subst 36663 424 13578 13629 36665
subst 36500 36637 36613 36661 36666
subst 36500 36613 36511 36636 36667
subst 36500 36511 36502 36611 36668
subst 36500 36502 1386 36508 36669
mp 36119 36499 36670
* 1789 127
s 36672
+ 36673 1
= 36674 1973
imp 36675 89
all 36676
imp 36677 89
+ 1978 36672
= 17 36679
imp 36680 89
all 36681
imp 36682 89
imp 36683 89
imp 36678 36684
imp 36685 89
imp 36686 89
imp 1970 36687
imp 36688 89
imp 36689 89
imp 422 36690
imp 36691 89
imp 36692 89
all 36693
imp 36694 89
imp 36695 89
all 36696
imp 36697 89
imp 28426 36698
spec 1144 429 5506
spec 36699 17 36700
mp 2109 36701 5506
mp 36117 36671 36702
* 1824 127
s 36704
+ 36705 1
= 36706 1902
imp 36707 89
all 36708
imp 36709 89
+ 1907 36704
= 17 36711
imp 36712 89
all 36713
imp 36714 89
imp 36715 89
imp 36710 36716
imp 36717 89
imp 36718 89
imp 1899 36719
imp 36720 89
imp 36721 89
imp 422 36722
imp 36723 89
imp 36724 89
all 36725
imp 36726 89
imp 36727 89
all 36728
imp 36729 89
imp 28287 36730
spec 1144 423 5506
spec 36731 5 36732
mp 2133 36733 5506
mp 36092 36703 36734
+ 24142 1
= 36736 2236
imp 36737 89
all 36738
imp 36739 89
+ 2241 24141
= 17 36741
imp 36742 89
all 36743
imp 36744 89
imp 36745 89
imp 36740 36746
imp 36747 89
imp 36748 89
imp 2233 36749
imp 36750 89
imp 36751 89
imp 422 36752
imp 36753 89
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
imp 28574 36760
spec 1144 321 5506
spec 36761 1 36762
mp 28205 36763 5506
mp 36067 36735 36764
* 36041 1298
* 36766 1999
= 36767 1
* 5 36038
* 36769 142
* 424 36770
* 1298 1
* 36772 127
* 322 36773
+ 36771 36774
* 17 1298
* 36776 321
* 1386 36777
* 36041 5
* 36779 142
* 424 36780
+ 36778 36781
= 36782 1
* 424 17
+ 36784 28964
* 1386 127
+ 36786 22552
* 208 127
= 36787 36788
= 1 36503
subst 36790 36501 429 5506 36605
subst 5598 429 36501 36791 10948
= 36787 1
+ 2864 25325
+ 17 36794
+ 17 36795
* 36502 17
* 36504 127
= 1 36798
= 36798 1
* 36511 17
+ 51 36516
* 36802 127
= 36803 1
* 36510 17
+ 7415 36805
* 36516 127
+ 7724 36807
= 36808 1
+ 17 36805
+ 127 36807
= 36811 128
= 36807 1
* 36509 17
+ 7415 36814
* 36515 127
+ 7724 36816
= 36817 1
+ 17 36814
+ 127 36816
= 36820 128
= 36816 1
+ 7735 7752
+ 7243 7997
= 36824 1
+ 2864 7752
+ 8511 7997
+ 8511 1
= 36827 36828
refl 36826
law 36830
subst 36829 7752 25325 31235 36831
+ 1 7997
= 36824 36833
refl 36823
law 36835
subst 36834 7735 2864 25210 36836
subst 36825 36826 36794 36832 36837
* 36515 1
+ 3115 3448
= 36839 36840
* 36545 1
+ 3448 59
= 36842 36843
all 36844
spec 80 321 5506
spec 36845 423 36846
spec 36841 17 36847
subst 36822 36823 36794 36838 36848
refl 36819
law 36850
subst 36821 36814 36794 36849 36851
+ 1 36816
= 36817 36853
refl 36815
law 36855
subst 36854 7415 17 11345 36856
subst 36818 36819 36795 36852 36857
* 36516 1
+ 55 36839
= 36859 36860
* 5298 1
+ 55 59
= 36862 36863
all 36864
spec 80 51 5506
spec 36865 36509 36866
spec 36861 17 36867
subst 36813 36815 36795 36858 36868
refl 36810
law 36870
subst 36812 36805 36795 36869 36871
+ 1 36807
= 36808 36873
refl 36806
law 36875
subst 36874 7415 17 11345 36876
subst 36809 36810 36796 36872 36877
* 36802 1
+ 55 36859
= 36879 36880
spec 36865 36510 36866
spec 36881 17 36882
subst 36804 36806 36796 36878 36883
= 36798 533
refl 36797
law 36886
subst 36885 36502 36511 36610 36887
subst 36800 36801 36796 36884 36888
subst 36799 36797 36796 36889 36887
+ 17 25325
+ 17 2864
+ 36891 36892
+ 127 8542
+ 36894 13574
= 36895 1
+ 25325 36892
+ 17 36897
+ 8542 13574
+ 127 36899
= 36900 128
= 36899 1
+ 25325 2864
+ 17 36903
+ 8542 8511
+ 127 36905
= 36906 128
+ 8542 1
+ 1 8542
= 36908 36909
spec 15 25325 5506
spec 36910 2864 36911
refl 36904
law 36913
subst 36907 36903 36794 36912 36914
+ 8542 128
+ 127 36908
= 36916 36917
* 142 486
+ 36919 8
+ 36919 1
+ 5 36921
= 36920 36922
all 36923
spec 34 25325 5506
spec 36924 17 36925
spec 36918 2864 36926
subst 36902 36904 36795 36915 36927
refl 36898
law 36929
subst 36901 36897 36795 36928 36930
+ 36894 1
= 36932 36917
spec 18765 25325 18766
spec 36933 36892 36934
subst 36896 36898 36796 36931 36935
+ 36891 28964
+ 36894 22552
= 36938 36932
= 22552 1
* 36612 17
* 13578 127
= 36942 1
+ 7415 7735
+ 7724 7243
= 36945 1
+ 17 7735
= 13571 128
refl 36947
law 36949
subst 36948 7735 2864 25210 36950
+ 1 7243
= 36945 36952
refl 36944
law 36954
subst 36953 7415 17 11345 36955
subst 36946 36947 36892 36951 36956
* 13578 1
+ 55 3115
= 36958 36959
spec 36865 321 36866
spec 36960 17 36961
subst 36943 36944 36892 36957 36962
= 22552 533
refl 28964
law 36965
subst 36964 322 36612 36658 36966
subst 36940 36941 36892 36963 36967
refl 36937
law 36969
subst 36939 28964 36892 36968 36970
+ 1 22552
= 36787 36972
= 36786 1
* 13578 17
* 13580 127
= 36976 1
+ 7415 7752
+ 7724 7997
= 36979 1
+ 17 7752
+ 127 7997
= 36982 128
refl 36981
law 36984
subst 36983 7752 25325 31235 36985
= 36979 36833
refl 36978
law 36988
subst 36987 7415 17 11345 36989
subst 36980 36981 36891 36986 36990
* 13580 1
+ 55 3448
= 36992 36993
spec 36865 423 36866
spec 36994 17 36995
subst 36977 36978 36891 36991 36996
= 36786 533
refl 36784
law 36999
subst 36998 424 13578 13629 37000
subst 36974 36975 36891 36997 37001
refl 36785
law 37003
subst 36973 36784 36891 37002 37004
subst 36793 36937 36893 36971 37005
subst 36793 36893 36796 36936 37006
subst 36793 36796 36797 36890 37007
subst 36789 36501 429 36792 37008
* 1386 1
+ 37010 36781
= 37011 36787
= 1 36777
+ 423 322
= 37014 429
imp 34420 1540
imp 4275 35123
imp 37017 89
imp 37018 89
imp 34426 37019
imp 37020 89
imp 37021 89
all 37022
imp 37023 89
imp 37024 89
all 37025
imp 37026 89
imp 37027 89
all 37028
imp 37029 89
imp 37030 89
all 37031
imp 37032 89
imp 34425 37033
imp 37034 89
imp 37016 37035
imp 37036 89
+ 429 424
= 37038 486
= 25269 127
imp 36159 37040
imp 2109 37041
imp 35304 37042
imp 37039 37043
imp 35339 37044
+ 486 1386
= 37046 1063
= 2472 142
imp 36248 37048
imp 3556 37049
imp 35399 37050
imp 37047 37051
imp 35373 37052
all 37053
+ 1063 1351
= 37055 1342
imp 36309 16205
imp 1622 37057
imp 1585 37058
imp 37056 37059
imp 35440 37060
all 37061
all 37062
imp 1437 1624
imp 11455 37064
imp 4275 37065
imp 34426 37066
imp 35514 37067
all 37068
all 37069
all 37070
imp 35527 1540
imp 4142 16246
imp 37073 89
imp 37074 89
imp 35534 37075
imp 37076 89
imp 37077 89
all 37078
imp 37079 89
imp 37080 89
all 37081
imp 37082 89
imp 37083 89
all 37084
imp 37085 89
imp 37086 89
all 37087
imp 37088 89
imp 35533 37089
imp 37090 89
imp 37072 37091
imp 37092 89
imp 3532 28730
imp 35315 37094
imp 37093 37095
all 37096
all 37097
all 37098
all 37099
imp 15851 1540
imp 9265 1631
imp 37102 89
imp 37103 89
imp 15857 37104
imp 37105 89
imp 37106 89
all 37107
imp 37108 89
imp 37109 89
all 37110
imp 37111 89
imp 37112 89
all 37113
imp 37114 89
imp 37115 89
all 37116
imp 37117 89
imp 15856 37118
imp 37119 89
imp 37101 37120
imp 37121 89
= 1471 1557
imp 4416 1757
imp 37123 37124
imp 37122 37125
all 37126
all 37127
all 37128
all 37129
all 37130
spec 1766 429 5506
spec 37131 423 37132
spec 37100 142 37133
spec 37071 322 37134
spec 37063 17 37135
spec 37054 5 37136
spec 37045 36038 37137
mp 37037 37138 5506
= 37038 1
subst 36790 36501 36510 36607 36605
= 37038 6125
refl 37014
law 37143
subst 37142 322 36612 36658 37144
subst 37140 36616 36510 36631 37145
subst 37140 36510 36501 37141 37146
subst 37140 36501 429 5506 37147
mp 37015 37139 37148
mp 2109 37149 5506
mp 2133 37150 5506
mp 36067 37151 36764
refl 36770
law 37153
subst 37013 36770 17 37152 37154
* 424 1
+ 36786 37156
= 37157 36787
= 1 36780
= 36501 429
imp 34451 2786
imp 11782 16209
imp 37162 89
imp 37163 89
imp 4275 37164
imp 37165 89
imp 37166 89
imp 34453 37167
imp 37168 89
imp 37169 89
all 37170
imp 37171 89
imp 37172 89
all 37173
imp 37174 89
imp 37175 89
all 37176
imp 37177 89
imp 37178 89
all 37179
imp 37180 89
imp 28062 37181
imp 37182 89
imp 37161 37183
imp 37184 89
= 3485 1351
imp 37186 89
all 37187
imp 37188 89
imp 37189 1540
= 13147 1594
imp 13172 1628
imp 37192 89
imp 37193 89
imp 3532 37194
imp 37195 89
imp 37196 89
imp 37191 37197
imp 37198 89
imp 37199 89
all 37200
imp 37201 89
imp 37202 89
all 37203
imp 37204 89
imp 37205 89
all 37206
imp 37207 89
imp 37208 89
all 37209
imp 37210 89
imp 28394 37211
imp 37212 89
imp 37190 37213
imp 37214 89
= 36503 486
* 36160 142
= 37217 127
imp 28574 37218
imp 36117 37219
imp 35304 37220
imp 37216 37221
imp 37215 37222
= 4371 1481
imp 37224 89
all 37225
imp 37226 89
imp 37227 21219
= 13305 1557
imp 13330 21231
imp 37230 89
imp 37231 89
imp 4416 37232
imp 37233 89
imp 37234 89
imp 37229 37235
imp 37236 89
imp 37237 89
all 37238
imp 37239 89
imp 37240 89
all 37241
imp 37242 89
imp 37243 89
all 37244
imp 37245 89
imp 37246 89
all 37247
imp 37248 89
imp 28398 37249
imp 37250 89
imp 37228 37251
imp 37252 89
+ 1351 429
= 37254 1063
imp 32132 28621
imp 35399 37256
imp 37255 37257
imp 37253 37258
all 37259
= 3933 1824
imp 37261 89
all 37262
imp 37263 89
imp 37264 21260
= 4371 1473
imp 37266 89
all 37267
imp 37268 89
= 17531 1586
imp 17556 21271
imp 37271 89
imp 37272 89
imp 3979 37273
imp 37274 89
imp 37275 89
imp 37270 37276
imp 37277 89
imp 37278 89
all 37279
imp 37280 89
imp 37281 89
all 37282
imp 37283 89
imp 37284 89
all 37285
imp 37286 89
imp 37287 89
all 37288
imp 37289 89
imp 37269 37290
imp 37291 89
imp 37265 37292
imp 37293 89
+ 1481 486
= 37295 1342
imp 4691 28654
imp 1585 37297
imp 37296 37298
imp 37294 37299
all 37300
all 37301
= 3687 1789
imp 37303 89
all 37304
imp 37305 89
imp 37306 21350
= 3933 1594
imp 37308 89
all 37309
imp 37310 89
= 17718 1549
imp 17743 21357
imp 37313 89
imp 37314 89
imp 3734 37315
imp 37316 89
imp 37317 89
imp 37312 37318
imp 37319 89
imp 37320 89
all 37321
imp 37322 89
imp 37323 89
all 37324
imp 37325 89
imp 37326 89
all 37327
imp 37328 89
imp 37329 89
all 37330
imp 37331 89
imp 37311 37332
imp 37333 89
imp 37307 37334
imp 37335 89
imp 11782 28695
imp 4275 37337
imp 34453 37338
imp 37336 37339
all 37340
all 37341
all 37342
= 4095 1595
imp 37344 89
all 37345
imp 37346 89
imp 37347 1540
= 3687 1557
imp 37349 89
all 37350
imp 37351 89
= 18912 4105
imp 4142 36420
imp 37354 89
imp 37355 89
imp 37353 37356
imp 37357 89
imp 37358 89
all 37359
imp 37360 89
imp 37361 89
all 37362
imp 37363 89
imp 37364 89
all 37365
imp 37366 89
imp 37367 89
all 37368
imp 37369 89
imp 37352 37370
imp 37371 89
imp 37348 37372
imp 37373 89
imp 13172 1756
imp 3532 37375
imp 37191 37376
imp 37374 37377
all 37378
all 37379
all 37380
all 37381
spec 37131 424 37132
spec 37382 127 37383
spec 37343 321 37384
spec 37302 17 37385
spec 37260 1298 37386
spec 37223 1 37387
mp 37185 37388 5506
mp 37160 37389 5506
mp 2109 37390 5506
mp 36092 37391 36734
mp 28205 37392 5506
refl 36773
law 37394
subst 37159 36773 17 37393 37395
subst 37158 17 36773 37396 37004
subst 37012 17 36770 37155 37397
subst 36783 36785 36041 37009 37398
* 5 2401
* 1 37400
* 127 26536
* 5 37402
* 1 37403
* 1 26119
* 1 20845
* 5 20847
* 1 37407
* 142 26536
* 5 37409
* 1 37410
* 5 8447
* 1 37412
+ 37411 37413
+ 37408 37414
+ 37406 37415
+ 37405 37416
+ 37404 37417
+ 37401 37418
+ 28458 37419
= 1 36782
+ 37404 37405
+ 37401 37422
+ 28458 37423
+ 37416 37424
* 17 26536
* 5 37426
* 321 26554
* 17 37428
* 5 37429
* 17 26538
* 5 37431
+ 37430 37432
+ 37427 37433
+ 25320 37434
* 5 2869
* 17 8447
* 5 37437
* 142 26554
* 17 37439
* 5 37440
* 17 13584
* 5 37442
+ 37441 37443
+ 37438 37444
+ 37436 37445
+ 37435 37446
= 37447 1
+ 37405 37415
+ 37404 37449
+ 37401 37450
+ 28458 37451
+ 37406 37452
+ 37443 37434
+ 37441 37454
+ 37438 37455
+ 37436 37456
+ 25320 37457
= 37458 1
+ 37406 37451
+ 28458 37460
+ 25320 37456
+ 37436 37462
+ 37436 1
= 37463 37464
= 37462 1
+ 37406 37450
+ 37401 37467
+ 25320 37455
+ 37438 37469
+ 37438 1
= 37470 37471
= 37469 1
+ 37406 37449
+ 37404 37474
+ 25320 37454
+ 37441 37476
+ 37441 1
= 37477 37478
+ 37443 1
+ 25320 37480
+ 25320 1
+ 37443 37482
= 37481 37483
+ 26168 8
+ 5 26170
= 37485 37486
all 37487
spec 34 37406 5506
spec 37488 37405 37489
spec 37484 37415 37490
refl 37475
law 37492
subst 37479 37474 37417 37491 37493
+ 25320 37478
+ 37441 37482
= 37495 37496
spec 37488 37404 37489
spec 37497 37449 37498
subst 37473 37475 37418 37494 37499
refl 37468
law 37501
subst 37472 37467 37418 37500 37502
+ 25320 37471
+ 37438 37482
= 37504 37505
spec 37488 37401 37489
spec 37506 37450 37507
subst 37466 37468 37419 37503 37508
refl 37461
law 37510
subst 37465 37460 37419 37509 37511
+ 25320 37464
+ 37436 37482
= 37513 37514
spec 37488 28458 37489
spec 37515 37451 37516
subst 37459 37461 37420 37512 37517
+ 37415 37424
+ 37406 37519
+ 37434 37446
+ 25320 37521
= 37522 37482
= 37521 1
+ 37405 37414
+ 37404 37525
+ 37401 37526
+ 28458 37527
+ 37408 37528
+ 37443 37433
+ 37441 37530
+ 37438 37531
+ 37436 37532
+ 37427 37533
= 37534 1
+ 37408 37527
+ 28458 37536
+ 37427 37532
+ 37436 37538
= 37539 37464
= 37538 1
+ 37408 37526
+ 37401 37542
+ 37427 37531
+ 37438 37544
= 37545 37471
= 37544 1
+ 37408 37525
+ 37404 37548
+ 37427 37530
+ 37441 37550
= 37551 37478
+ 37427 37480
+ 37427 1
+ 37443 37554
= 37553 37555
* 127 26554
* 17 37557
+ 37558 8
+ 37558 1
+ 5 37560
= 37559 37561
all 37562
spec 34 37408 5506
spec 37563 37405 37564
spec 37556 37414 37565
refl 37549
law 37567
subst 37552 37548 37449 37566 37568
+ 37427 37478
+ 37441 37554
= 37570 37571
spec 37563 37404 37564
spec 37572 37525 37573
subst 37547 37549 37450 37569 37574
refl 37543
law 37576
subst 37546 37542 37450 37575 37577
+ 37427 37471
+ 37438 37554
= 37579 37580
spec 37563 37401 37564
spec 37581 37526 37582
subst 37541 37543 37451 37578 37583
refl 37537
law 37585
subst 37540 37536 37451 37584 37586
+ 37427 37464
+ 37436 37554
= 37588 37589
spec 37563 28458 37564
spec 37590 37527 37591
subst 37535 37537 37452 37587 37592
+ 37414 37424
+ 37408 37594
+ 37433 37446
+ 37427 37596
= 37597 37554
= 37596 1
+ 37405 37413
+ 37404 37600
+ 37401 37601
+ 28458 37602
+ 37411 37603
+ 37443 37432
+ 37441 37605
+ 37438 37606
+ 37436 37607
+ 37430 37608
= 37609 1
+ 37411 37602
+ 28458 37611
+ 37430 37607
+ 37436 37613
= 37614 37464
= 37613 1
+ 37411 37601
+ 37401 37617
+ 37430 37606
+ 37438 37619
= 37620 37471
= 37619 1
+ 37411 37600
+ 37404 37623
+ 37430 37605
+ 37441 37625
= 37626 37478
+ 37430 37480
+ 37430 1
+ 37443 37629
= 37628 37630
* 429 486
* 423 37632
* 127 37633
* 17 37634
+ 37635 8
+ 37635 1
+ 5 37637
= 37636 37638
all 37639
spec 34 37411 5506
spec 37640 37405 37641
spec 37631 37413 37642
refl 37624
law 37644
subst 37627 37623 37525 37643 37645
+ 37430 37478
+ 37441 37629
= 37647 37648
spec 37640 37404 37641
spec 37649 37600 37650
subst 37622 37624 37526 37646 37651
refl 37618
law 37653
subst 37621 37617 37526 37652 37654
+ 37430 37471
+ 37438 37629
= 37656 37657
spec 37640 37401 37641
spec 37658 37601 37659
subst 37616 37618 37527 37655 37660
refl 37612
law 37662
subst 37615 37611 37527 37661 37663
+ 37430 37464
+ 37436 37629
= 37665 37666
spec 37640 28458 37641
spec 37667 37602 37668
subst 37610 37612 37528 37664 37669
+ 37413 37424
+ 37411 37671
+ 37432 37446
+ 37430 37673
= 37674 37629
= 37673 1
+ 37413 37423
+ 28458 37677
+ 37432 37445
+ 37436 37679
= 37680 37464
= 37679 1
+ 37413 37422
+ 37401 37683
+ 37432 37444
+ 37438 37685
= 37686 37471
= 37685 1
+ 37413 37405
+ 37404 37689
+ 37432 37443
+ 37441 37691
= 37692 37478
+ 37432 1
+ 1 37432
= 37694 37695
spec 15 37413 5506
spec 37696 37405 37697
refl 37690
law 37699
subst 37693 37689 37600 37698 37700
+ 37432 37478
+ 37441 37694
= 37702 37703
* 127 26733
* 17 37705
+ 37706 8
+ 37706 1
+ 5 37708
= 37707 37709
all 37710
spec 34 37413 5506
spec 37711 37404 37712
spec 37704 37405 37713
subst 37688 37690 37601 37701 37714
refl 37684
law 37716
subst 37687 37683 37601 37715 37717
+ 37432 37471
+ 37438 37694
= 37719 37720
spec 37711 37401 37712
spec 37721 37422 37722
subst 37682 37684 37602 37718 37723
refl 37678
law 37725
subst 37681 37677 37602 37724 37726
+ 37432 37464
+ 37436 37694
= 37728 37729
spec 37711 28458 37712
spec 37730 37423 37731
subst 37676 37678 37603 37727 37732
refl 37672
law 37734
subst 37675 37671 37603 37733 37735
+ 37433 1
+ 37430 37694
= 37737 37738
+ 37635 5
+ 37740 1
= 37741 37636
all 37742
spec 23 37411 5506
spec 37743 37413 37744
spec 37739 37424 37745
subst 37599 37672 37604 37736 37746
subst 37599 37604 37528 37670 37747
refl 37595
law 37749
subst 37598 37594 37528 37748 37750
+ 37434 1
+ 37427 37737
= 37752 37753
+ 37558 5
+ 37755 1
= 37756 37559
all 37757
spec 23 37408 5506
spec 37758 37414 37759
spec 37754 37424 37760
subst 37524 37595 37529 37751 37761
subst 37524 37529 37452 37593 37762
refl 37520
law 37764
subst 37523 37519 37452 37763 37765
+ 37435 1
+ 25320 37752
= 37767 37768
+ 26168 5
+ 37770 1
= 37771 37485
all 37772
spec 23 37406 5506
spec 37773 37415 37774
spec 37769 37424 37775
subst 37448 37520 37453 37766 37776
subst 37448 37453 37420 37518 37777
+ 37416 36774
+ 37435 36781
= 37780 37767
= 36781 1
+ 28458 37405
* 36612 37783
+ 37436 37443
* 13578 37785
= 37786 1
+ 37401 37404
+ 37783 37788
+ 37438 37441
+ 37785 37790
= 37791 1
+ 37405 37788
+ 28458 37793
+ 37443 37790
+ 37436 37795
= 37796 37464
= 37795 1
+ 37405 37404
+ 37401 37799
+ 37443 37441
+ 37438 37801
= 37802 37471
+ 1 37443
= 37480 37804
spec 15 37405 5506
spec 37805 37404 37806
refl 37800
law 37808
subst 37803 37799 37422 37807 37809
+ 37443 37471
+ 37438 37480
= 37811 37812
* 127 29274
* 17 37814
+ 37815 8
+ 37815 1
+ 5 37817
= 37816 37818
all 37819
spec 34 37405 5506
spec 37820 37401 37821
spec 37813 37404 37822
subst 37798 37800 37423 37810 37823
refl 37794
law 37825
subst 37797 37793 37423 37824 37826
+ 37785 1
+ 37436 37480
= 37828 37829
* 17 2401
+ 37831 5
+ 37832 1
+ 37831 8
= 37833 37834
all 37835
spec 23 28458 5506
spec 37836 37405 37837
spec 37830 37788 37838
subst 37792 37794 37424 37827 37839
* 51 37783
* 321 37783
+ 37841 37842
* 51 37785
* 423 37785
+ 37844 37845
= 37846 1
+ 37783 37842
+ 37785 37845
= 37849 37828
= 37845 1
* 321 28458
* 321 37405
+ 37852 37853
* 423 37436
* 423 37443
+ 37855 37856
= 37857 1
+ 37401 37853
+ 37438 37856
= 37860 37471
= 37856 1
* 321 26119
* 1 37863
* 423 37442
* 5 37865
= 37866 59
= 37865 1
* 321 8511
* 5 37869
* 423 13584
* 17 37871
= 37872 70
= 37871 1
* 2401 423
* 8447 1
* 142 3115
= 37876 37877
spec 25744 321 25745
spec 37878 423 37879
* 3355 423
* 7818 429
= 37882 13636
spec 25208 127 25209
refl 37881
law 37885
subst 37883 3355 2401 37884 37886
= 1 37882
* 7818 1
* 423 671
= 37889 37890
spec 25234 127 25235
spec 37891 423 37892
subst 37888 37881 37869 37893 37886
subst 37874 37881 37875 37887 37894
subst 37874 37875 37402 37880 37895
refl 37870
law 37897
subst 37873 37869 37402 37896 37898
* 2356 8511
spec 25400 8511 25401
* 636 8511
* 7752 13584
* 1 13584
= 37903 37904
refl 37902
law 37906
subst 37905 636 2356 25373 37907
= 1 37903
spec 25412 8511 25413
subst 37909 37902 37863 37910 37907
subst 37868 37902 37900 37908 37911
subst 37868 37900 37870 37901 37912
subst 37868 37870 37403 37899 37913
refl 37864
law 37915
subst 37867 37863 37403 37914 37916
* 21188 26119
spec 25217 26119 25218
* 638 26119
* 3113 37442
* 1 37442
= 37921 37922
refl 37920
law 37924
subst 37923 638 21188 25223 37925
= 1 37921
spec 25230 26119 25236
subst 37927 37920 37853 37928 37925
subst 37862 37920 37918 37926 37929
subst 37862 37918 37864 37919 37930
subst 37862 37864 37404 37917 37931
refl 37859
law 37933
subst 37861 37853 37404 37932 37934
+ 1 37856
= 37857 37936
= 37855 1
* 321 2562
* 1 37939
* 423 2869
* 5 37941
= 37942 59
= 37941 1
* 5 3355
* 17 7818
= 37946 70
refl 37945
law 37948
subst 37947 3355 2401 37884 37949
* 2356 127
spec 25400 127 25401
* 636 127
* 7752 142
= 37954 6624
refl 37953
law 37956
subst 37955 636 2356 25373 37957
= 1 37954
spec 25412 127 25413
subst 37959 37953 37939 37960 37957
subst 37944 37953 37951 37958 37961
subst 37944 37951 37945 37952 37962
subst 37944 37945 37400 37950 37963
refl 37940
law 37965
subst 37943 37939 37400 37964 37966
* 21188 2562
spec 25217 2562 25218
* 638 2562
* 3113 2869
* 1 2869
= 37971 37972
refl 37970
law 37974
subst 37973 638 21188 25223 37975
= 1 37971
spec 25230 2562 25236
subst 37977 37970 37852 37978 37975
subst 37938 37970 37968 37976 37979
subst 37938 37968 37940 37969 37980
subst 37938 37940 37401 37967 37981
refl 37854
law 37983
subst 37937 37852 37401 37982 37984
subst 37858 37859 37788 37935 37985
* 423 37464
+ 37855 3115
= 37987 37988
* 429 8
+ 3446 3448
= 37990 37991
all 37992
spec 74 321 5506
spec 37993 28458 37994
spec 37989 37405 37995
subst 37851 37854 37788 37986 37996
refl 37848
law 37998
subst 37850 37842 37788 37997 37999
+ 1 37845
= 37846 38001
= 37844 1
* 51 28458
* 51 37405
+ 38004 38005
* 51 37436
* 51 37443
+ 38007 38008
= 38009 1
+ 28458 38005
+ 37436 38008
= 38012 37464
spec 56 37405 5506
refl 38011
law 38015
subst 38013 38005 37405 38014 38016
+ 1 38008
= 38009 38018
spec 56 28458 5506
refl 38006
law 38021
subst 38019 38004 28458 38020 38022
subst 38010 38011 37783 38017 38023
* 51 37464
+ 38007 55
= 38025 38026
* 51 8
+ 408 55
= 38028 38029
all 38030
spec 74 51 5506
spec 38031 28458 38032
spec 38027 37405 38033
subst 38003 38006 37783 38024 38034
refl 37843
law 38036
subst 38002 37841 37783 38035 38037
subst 37847 37848 37789 38000 38038
spec 36960 37783 36961
subst 37787 37843 37789 38039 38040
subst 37787 37789 37424 37840 38041
* 36612 36773
* 13578 36780
= 38044 36958
= 36780 1
* 1 2437
+ 64 38047
* 38048 127
* 5 26137
+ 16067 38050
* 38051 142
= 38052 1
* 38047 127
+ 28478 38054
* 16067 142
* 38050 142
+ 38056 38057
= 38058 1
+ 28458 38054
+ 37436 38057
= 38061 37464
= 38057 1
* 1 26115
* 26137 142
* 5 38065
= 38066 59
= 38065 1
* 17 13568
= 38069 70
refl 25206
law 38071
subst 38070 7243 8511 13639 38072
spec 31387 127 31388
subst 38068 25206 26119 38073 38074
refl 38064
law 38076
subst 38067 26115 26119 38075 38077
* 38050 1
* 5 26140
= 38079 38080
spec 85 2437 20903
spec 38081 127 38082
subst 38063 38064 37405 38078 38083
refl 38060
law 38085
subst 38062 38054 37405 38084 38086
+ 1 38057
= 38058 38088
refl 38055
law 38090
subst 38089 28478 28458 28479 38091
subst 38059 38060 37783 38087 38092
* 38051 1
+ 20945 38079
= 38094 38095
+ 2874 5
* 38097 1
+ 25337 59
= 38098 38099
all 38100
spec 80 64 5506
spec 38101 38047 38102
spec 38096 127 38103
subst 38053 38055 37783 38093 38104
= 36780 6624
= 36779 1
+ 5 2437
* 38108 1
+ 17 26137
* 38110 5
= 38111 1
+ 59 25215
* 26137 5
+ 69 38114
= 38115 1
+ 64 25215
+ 16067 38114
+ 16067 1
= 38118 38119
= 38114 1
* 5 24772
* 17 430
= 38123 1
* 64 423
spec 20947 423 20948
* 69 429
= 38127 13636
refl 2472
law 38129
subst 38128 59 64 6857 38130
= 1 38127
spec 84 423 20962
subst 38132 2472 38122 38133 38130
subst 38124 2472 38125 38131 38134
subst 38124 38125 38047 38126 38135
* 17 3446
= 38137 70
refl 25216
law 38139
subst 38138 3115 24772 31248 38140
spec 31387 1 31388
subst 38121 25216 38122 38141 38142
subst 38121 38122 38047 38136 38143
refl 38117
law 38145
subst 38120 25215 38047 38144 38146
+ 1 38114
= 38115 38148
refl 38113
law 38150
subst 38149 59 64 6857 38151
subst 38116 38117 38048 38147 38152
* 38110 1
+ 70 26140
= 38154 38155
spec 21182 2437 21183
spec 38156 1 38157
subst 38112 38113 38048 38153 38158
= 36779 64
= 36041 1
* 13578 5
* 13580 17
= 38163 1
+ 408 3113
+ 7415 25087
= 38166 1
+ 5 3113
+ 17 25087
= 38169 25
refl 38168
law 38171
subst 38170 3113 2437 31359 38172
+ 1 25087
= 38166 38174
spec 56 5 5506
refl 38165
law 38177
subst 38175 408 5 38176 38178
subst 38167 38168 38108 38173 38179
spec 36994 5 36995
subst 38164 38165 38108 38180 38181
= 36041 6854
refl 1298
law 38184
subst 38183 424 13578 13629 38185
subst 38161 38162 38108 38182 38186
refl 36772
law 38188
subst 38160 1298 38108 38187 38189
subst 38107 38109 38048 38159 38190
subst 38106 36772 38048 38191 37395
subst 38046 38049 37783 38105 38192
refl 38043
law 38194
subst 38045 36773 37783 38193 38195
* 1 36780
= 36781 38197
refl 36774
law 38199
subst 38198 322 36612 36658 38200
subst 37782 38043 37784 38196 38201
subst 37782 37784 37424 38042 38202
refl 37779
law 38204
subst 37781 36774 37424 38203 38205
+ 1 36781
= 36782 38207
= 36778 1
+ 37406 37408
* 13578 38210
+ 25320 37427
* 13580 38212
= 38213 1
+ 38210 37414
+ 38212 1
+ 25320 37554
= 38216 38217
spec 37773 37408 37774
spec 38218 37414 38219
* 51 38210
* 423 38210
+ 38221 38222
* 51 38212
* 429 38212
+ 38224 38225
= 38226 1
+ 38210 38222
+ 38212 38225
= 38229 38216
= 38225 1
+ 37413 37411
spec 37696 37411 37697
* 423 37406
* 423 37408
+ 38234 38235
* 429 25320
* 429 37427
+ 38237 38238
= 38239 1
+ 37413 38235
+ 37432 38238
= 38242 37694
= 38238 1
* 423 37407
* 1 38245
* 429 37426
* 5 38247
= 38248 59
= 38247 1
* 423 20847
* 5 38251
* 429 26536
* 17 38253
= 38254 70
= 38253 1
* 142 6921
* 321 5413
= 38258 638
spec 13637 321 13638
refl 38257
law 38261
subst 38259 6921 26536 38260 38262
* 8447 321
* 26538 1
* 321 3448
= 38265 38266
all 25230
spec 86 142 5506
spec 38268 423 38269
spec 38267 321 38270
* 7818 321
* 6294 423
= 38273 24772
spec 13637 142 13638
refl 38272
law 38276
subst 38274 7818 8447 38275 38277
= 1 38273
* 6294 1
* 429 638
= 38280 38281
spec 31256 142 31257
spec 38282 321 38283
subst 38279 38272 38251 38284 38277
subst 38256 38272 38264 38278 38285
subst 38256 38264 38257 38271 38286
subst 38256 38257 37409 38263 38287
refl 38252
law 38289
subst 38255 38251 37409 38288 38290
* 2437 20847
spec 31387 20847 31388
* 3113 20847
* 25087 26536
* 1 26536
= 38295 38296
refl 38294
law 38298
subst 38297 3113 2437 31359 38299
= 1 38295
spec 31399 20847 31400
subst 38301 38294 38245 38302 38299
subst 38250 38294 38292 38300 38303
subst 38250 38292 38252 38293 38304
subst 38250 38252 37410 38291 38305
refl 38246
law 38307
subst 38249 38245 37410 38306 38308
* 24772 37407
spec 31242 37407 31243
* 3115 37407
* 3446 37426
* 1 37426
= 38313 38314
refl 38312
law 38316
subst 38315 3115 24772 31248 38317
= 1 38313
spec 25233 37407 31258
subst 38319 38312 38235 38320 38317
subst 38244 38312 38310 38318 38321
subst 38244 38310 38246 38311 38322
subst 38244 38246 37411 38309 38323
refl 38241
law 38325
subst 38243 38235 37411 38324 38326
+ 1 38238
= 38239 38328
= 38237 1
* 423 20845
* 1 38331
* 429 2864
* 5 38333
= 38334 59
= 38333 1
* 5 7818
* 17 6294
= 38338 70
refl 38337
law 38340
subst 38339 7818 8447 38275 38341
* 2437 142
spec 31387 142 31388
* 3113 142
* 25087 321
= 38346 21188
refl 38345
law 38348
subst 38347 3113 2437 31359 38349
= 1 38346
spec 31399 142 31400
subst 38351 38345 38331 38352 38349
subst 38336 38345 38343 38350 38353
subst 38336 38343 38337 38344 38354
subst 38336 38337 37412 38342 38355
refl 38332
law 38357
subst 38335 38331 37412 38356 38358
* 24772 20845
spec 31242 20845 31243
* 3115 20845
* 3446 2864
= 38363 25192
refl 38362
law 38365
subst 38364 3115 24772 31248 38366
= 1 38363
spec 25233 20845 31258
subst 38368 38362 38234 38369 38366
subst 38330 38362 38360 38367 38370
subst 38330 38360 38332 38361 38371
subst 38330 38332 37413 38359 38372
refl 38236
law 38374
subst 38329 38234 37413 38373 38375
subst 38240 38241 38232 38327 38376
* 429 37482
+ 38237 3448
= 38378 38379
* 486 8
+ 5522 5524
= 38381 38382
all 38383
spec 74 423 5506
spec 38384 37406 38385
spec 38380 37408 38386
subst 38231 38236 38232 38377 38387
subst 38231 38232 37414 38233 38388
refl 38228
law 38390
subst 38230 38222 37414 38389 38391
+ 1 38225
= 38226 38393
= 38224 1
* 51 37406
* 51 37408
+ 38396 38397
* 51 25320
* 51 37427
+ 38399 38400
= 38401 1
+ 37406 38397
+ 25320 38400
= 38404 37482
spec 56 37408 5506
refl 38403
law 38407
subst 38405 38397 37408 38406 38408
+ 1 38400
= 38401 38410
spec 56 37406 5506
refl 38398
law 38413
subst 38411 38396 37406 38412 38414
subst 38402 38403 38210 38409 38415
* 51 37482
+ 38399 55
= 38417 38418
spec 38031 37406 38032
spec 38419 37408 38420
subst 38395 38398 38210 38416 38421
refl 38223
law 38423
subst 38394 38221 38210 38422 38424
subst 38227 38228 38215 38392 38425
spec 36994 38210 36995
subst 38214 38223 38215 38426 38427
subst 38214 38215 37416 38220 38428
* 13578 36770
* 13580 36777
= 38431 36992
= 36777 1
* 1 2356
+ 64 38434
* 38435 142
+ 16067 31330
* 38437 321
= 38438 1
* 64 142
* 38434 142
+ 38440 38441
* 31330 321
+ 25336 38443
= 38444 1
+ 37406 38441
+ 25320 38443
= 38447 37482
= 38443 1
* 2356 142
* 1 38450
* 25325 321
* 5 38452
= 38453 59
= 38452 1
* 5 5421
* 17 6921
= 38457 70
spec 25208 142 25209
refl 38456
law 38460
subst 38458 5421 20847 38459 38461
spec 25400 142 25401
subst 38455 38456 37407 38462 38463
refl 38451
law 38465
subst 38454 38450 37407 38464 38466
* 31330 1
* 5 25398
= 38468 38469
spec 85 2356 20903
spec 38470 142 38471
subst 38449 38451 37408 38467 38472
refl 38446
law 38474
subst 38448 38441 37408 38473 38475
+ 1 38443
= 38444 38477
spec 20947 142 20948
refl 38442
law 38480
subst 38478 38440 37406 38479 38481
subst 38445 38446 38210 38476 38482
* 38437 1
+ 20945 38468
= 38484 38485
spec 38101 38434 38102
spec 38486 142 38487
subst 38439 38442 38210 38483 38488
= 36777 21188
= 36776 1
+ 1 21188
* 5 38492
* 17 38108
= 38494 1
* 5 21188
+ 59 38496
+ 69 31340
= 38498 1
+ 64 38496
+ 16067 31340
= 38501 38119
= 31340 1
* 64 321
spec 20947 321 20948
= 31345 24772
refl 1852
law 38507
subst 38506 59 64 6857 38508
= 1 31345
spec 84 321 20962
subst 38510 1852 38496 38511 38508
subst 38503 1852 38504 38509 38512
subst 38503 38504 38434 38505 38513
refl 38500
law 38515
subst 38502 38496 38434 38514 38516
+ 1 31340
= 38498 38518
refl 38497
law 38520
subst 38519 59 64 6857 38521
subst 38499 38500 38435 38517 38522
spec 6874 1 6875
spec 72 21188 38524
subst 38495 38497 38435 38523 38525
= 36776 70
= 1298 1
* 36612 1
= 38162 1
+ 55 638
= 38165 1
+ 1 638
= 38168 8
refl 38533
law 38535
subst 38534 638 21188 25223 38536
= 38165 27646
refl 38531
law 38539
subst 38538 55 1 7723 38540
subst 38532 38533 38492 38537 38541
spec 36960 1 36961
subst 38530 38531 38492 38542 38543
= 1298 64
refl 36038
law 38546
subst 38545 322 36612 36658 38547
subst 38528 38529 38492 38544 38548
refl 36769
law 38550
subst 38527 36038 38492 38549 38551
subst 38491 38493 38435 38526 38552
subst 38490 36769 38435 38553 37154
subst 38433 38436 38210 38489 38554
refl 38430
law 38556
subst 38432 36770 38210 38555 38557
* 1 36777
= 36778 38559
refl 36771
law 38561
subst 38560 424 13578 13629 38562
subst 38209 38430 38211 38558 38563
subst 38209 38211 37416 38429 38564
refl 36775
law 38566
subst 38208 36771 37416 38565 38567
subst 36783 37779 37425 38206 38568
subst 36783 37425 37420 37778 38569
subst 37421 36775 37420 38570 38567
* 5 26536
* 1 38572
+ 38573 38047
+ 38434 38574
+ 64 38575
* 38576 18693
* 17 26554
* 5 38578
+ 38579 38050
+ 31330 38580
+ 16067 38581
* 38582 27583
= 38583 1
+ 28458 37406
+ 38585 37451
+ 37436 25320
+ 38587 37456
= 38588 1
+ 38587 1
= 38590 37514
spec 37836 37406 37837
spec 38591 37451 38592
subst 38589 37461 37420 37512 38593
* 64 18693
* 38575 18693
+ 38595 38596
* 16067 27583
* 38581 27583
+ 38598 38599
= 38600 1
+ 38585 38596
+ 38587 38599
= 38603 38590
= 38599 1
+ 37401 37408
+ 38606 37526
+ 37438 37427
+ 38608 37531
= 38609 1
+ 38608 1
= 38611 37580
* 127 26538
* 17 38613
+ 38614 5
+ 38615 1
+ 38614 8
= 38616 38617
all 38618
spec 23 37401 5506
spec 38619 37408 38620
spec 38612 37526 38621
subst 38610 37543 37451 37578 38622
* 38434 18693
* 38574 18693
+ 38624 38625
* 31330 27583
* 38580 27583
+ 38627 38628
= 38629 1
+ 38606 38625
+ 38608 38628
= 38632 38611
= 38628 1
+ 37404 37411
+ 38635 37600
+ 37441 37430
+ 38637 37605
= 38638 1
+ 38637 1
= 38640 37648
* 321 37632
* 127 38642
* 17 38643
+ 38644 5
+ 38645 1
+ 38644 8
= 38646 38647
all 38648
spec 23 37404 5506
spec 38649 37411 38650
spec 38641 37600 38651
subst 38639 37624 37526 37646 38652
* 38573 18693
* 38047 18693
+ 38654 38655
* 38579 27583
* 38050 27583
+ 38657 38658
= 38659 1
+ 38635 38655
+ 38637 38658
= 38662 38640
= 38658 1
* 38047 142
+ 38054 38665
* 38050 321
+ 38057 38667
= 38668 1
+ 37405 38665
+ 37443 38667
= 38671 37480
= 38667 1
* 1 38343
* 26137 321
* 5 38675
= 38676 59
= 38675 1
subst 38678 38337 37412 38342 38344
refl 38674
law 38680
subst 38677 38343 37412 38679 38681
spec 38081 142 38082
subst 38673 38674 37413 38682 38683
refl 38670
law 38685
subst 38672 38665 37413 38684 38686
+ 1 38667
= 38668 38688
refl 38666
law 38690
subst 38689 38054 37405 38084 38691
subst 38669 38670 37600 38687 38692
* 38050 143
+ 38057 38079
= 38694 38695
* 17 31883
* 38697 8
* 38697 5
* 38697 1
+ 38699 38700
= 38698 38701
all 38702
spec 74 38047 5506
spec 38703 127 38704
spec 38696 142 38705
subst 38664 38666 37600 38693 38706
refl 38661
law 38708
subst 38663 38655 37600 38707 38709
+ 1 38658
= 38659 38711
= 38657 1
* 38573 127
* 38573 142
+ 38714 38715
* 38579 142
* 38579 321
+ 38717 38718
= 38719 1
+ 37404 38715
+ 37441 38718
= 38722 37478
= 38718 1
* 38572 142
* 1 38725
* 38578 321
* 5 38727
= 38728 59
= 38727 1
* 26536 142
* 5 38731
* 26554 321
* 17 38733
= 38734 70
= 38733 1
* 321 8447
* 423 26538
= 38738 1
* 20847 423
* 26536 1
* 321 3115
= 38741 38742
spec 38268 321 38269
spec 38743 423 38744
* 5421 423
* 6921 429
= 38747 13636
refl 38746
law 38749
subst 38748 5421 20847 38459 38750
= 1 38747
* 6921 1
* 423 638
= 38753 38754
spec 25234 142 25235
spec 38755 423 38756
subst 38752 38746 38737 38757 38750
subst 38739 38746 38740 38751 38758
subst 38739 38740 37409 38745 38759
* 321 7818
* 423 6294
= 38762 3115
refl 38761
law 38764
subst 38763 7818 8447 38275 38765
* 26554 1
* 423 3448
= 38767 38768
spec 25234 423 25235
spec 38769 142 38770
subst 38736 38761 38737 38766 38771
subst 38736 38737 37409 38760 38772
refl 38732
law 38774
subst 38735 38731 37409 38773 38775
* 38578 1
* 17 38767
= 38777 38778
spec 20960 26536 20961
spec 38779 142 38780
subst 38730 38732 37410 38776 38781
refl 38726
law 38783
subst 38729 38725 37410 38782 38784
* 38579 1
* 5 38777
= 38786 38787
spec 85 38572 20903
spec 38788 142 38789
subst 38724 38726 37411 38785 38790
refl 38721
law 38792
subst 38723 38715 37411 38791 38793
+ 1 38718
= 38719 38795
= 38717 1
* 38572 127
* 1 38798
* 38578 142
* 5 38800
= 38801 59
= 38800 1
* 26536 127
* 5 38804
* 26554 142
* 17 38806
= 38807 70
= 38806 1
* 321 7243
* 423 13568
= 38811 3115
refl 38810
law 38813
subst 38812 7243 8511 13639 38814
spec 38769 127 38770
subst 38809 38810 37869 38815 38816
subst 38809 37869 37402 37896 38817
refl 38805
law 38819
subst 38808 38804 37402 38818 38820
spec 38779 127 38780
subst 38803 38805 37403 38821 38822
refl 38799
law 38824
subst 38802 38798 37403 38823 38825
spec 38788 127 38789
subst 38797 38799 37404 38826 38827
refl 38716
law 38829
subst 38796 38714 37404 38828 38830
subst 38720 38721 38635 38794 38831
* 38579 143
+ 38717 38786
= 38833 38834
* 127 37632
* 17 38836
* 38837 8
* 38837 5
* 38837 1
+ 38839 38840
= 38838 38841
all 38842
spec 74 38573 5506
spec 38843 127 38844
spec 38835 142 38845
subst 38713 38716 38635 38832 38846
refl 38656
law 38848
subst 38712 38654 38635 38847 38849
subst 38660 38661 38636 38710 38850
* 38580 1
+ 38786 38079
= 38852 38853
+ 38837 5
* 38855 1
+ 38840 59
= 38856 38857
all 38858
spec 80 38573 5506
spec 38859 38047 38860
spec 38854 18693 38861
subst 38634 38656 38636 38851 38862
subst 38634 38636 37526 38653 38863
refl 38631
law 38865
subst 38633 38625 37526 38864 38866
+ 1 38628
= 38629 38868
= 38627 1
* 38434 127
+ 38871 38441
* 31330 142
+ 38873 38443
= 38874 1
+ 37401 38441
+ 37438 38443
= 38877 37471
refl 38876
law 38879
subst 38878 38441 37408 38473 38880
= 38874 38477
= 38873 1
* 1 37951
* 25325 142
* 5 38885
= 38886 59
= 38885 1
subst 38888 37945 37400 37950 37952
refl 38884
law 38890
subst 38887 37951 37400 38889 38891
spec 38470 127 38471
subst 38883 38884 37401 38892 38893
refl 38872
law 38895
subst 38882 38871 37401 38894 38896
subst 38875 38876 38606 38881 38897
* 31330 143
+ 38873 38468
= 38899 38900
* 17 8542
* 38902 8
* 38902 5
* 38902 1
+ 38904 38905
= 38903 38906
all 38907
spec 74 38434 5506
spec 38908 127 38909
spec 38901 142 38910
subst 38870 38872 38606 38898 38911
refl 38626
law 38913
subst 38869 38624 38606 38912 38914
subst 38630 38631 38607 38867 38915
* 38581 1
+ 38468 38852
= 38917 38918
+ 38902 5
* 38920 1
+ 38905 59
= 38921 38922
all 38923
spec 80 38434 5506
spec 38924 38574 38925
spec 38919 18693 38926
subst 38605 38626 38607 38916 38927
subst 38605 38607 37451 38623 38928
refl 38602
law 38930
subst 38604 38596 37451 38929 38931
+ 1 38599
= 38600 38933
= 38598 1
+ 28478 38440
+ 38056 25336
= 38937 1
+ 28458 38440
+ 37436 25336
= 38940 37464
refl 38939
law 38942
subst 38941 38440 37406 38479 38943
+ 1 25336
= 38937 38945
refl 38936
law 38947
subst 38946 28478 28458 28479 38948
subst 38938 38939 38585 38944 38949
* 16067 143
+ 38056 20945
= 38951 38952
* 2874 8
* 2874 5
+ 38955 25337
= 38954 38956
all 38957
spec 74 64 5506
spec 38958 127 38959
spec 38953 142 38960
subst 38935 38936 38585 38950 38961
refl 38597
law 38963
subst 38934 38595 38585 38962 38964
subst 38601 38602 38586 38932 38965
* 38582 1
+ 20945 38917
= 38967 38968
spec 38101 38575 38102
spec 38969 18693 38970
subst 38584 38597 38586 38966 38971
subst 38584 38586 37420 38594 38972
* 38576 1340
* 38582 1999
= 38975 38967
spec 25369 127 25370
refl 38974
law 38978
subst 38976 1340 18693 38977 38979
* 1 1999
= 36767 38981
= 36766 1
* 38108 38492
* 38110 38108
= 38985 1
+ 38435 38574
+ 38437 1
+ 31330 1
+ 16067 38989
= 38988 38990
+ 38097 1
+ 2874 8
= 38992 38993
all 38994
spec 23 64 5506
spec 38995 38434 38996
spec 38991 38574 38997
* 2437 38492
+ 38493 38999
* 26137 38108
+ 38494 39001
= 39002 1
+ 38435 38999
+ 38437 39001
= 39005 38988
= 39001 1
+ 38047 38573
+ 38050 1
+ 1 38050
= 39009 39010
spec 15 38047 5506
spec 39011 38573 39012
* 2437 21188
+ 25215 39014
* 26137 2437
+ 38114 39016
= 39017 1
+ 38047 39014
+ 38050 39016
= 39020 39009
= 39016 1
* 5 38296
* 5 26554
* 17 39024
= 39025 1
* 64 26536
spec 20947 26536 20948
* 59 26536
* 69 26554
* 1 26554
= 39030 39031
refl 39029
law 39033
subst 39032 59 64 6857 39034
= 1 39030
spec 84 26536 20962
subst 39036 39029 39023 39037 39034
subst 39026 39029 39027 39035 39038
subst 39026 39027 38573 39028 39039
* 423 21188
* 5 39041
* 429 2437
* 17 39043
= 39044 70
= 39043 1
* 1 6921
* 5 5413
= 39048 59
refl 39047
law 39050
subst 39049 6921 26536 38260 39051
* 24772 321
spec 31242 321 31243
* 3115 321
* 3446 423
= 39056 24772
refl 39055
law 39058
subst 39057 3115 24772 31248 39059
= 1 39056
spec 25233 321 31258
subst 39061 39055 39041 39062 39059
subst 39046 39055 39053 39060 39063
subst 39046 39053 39047 39054 39064
subst 39046 39047 38296 39052 39065
refl 39042
law 39067
subst 39045 39041 38296 39066 39068
spec 31387 21188 31388
subst 39022 39042 39023 39069 39070
subst 39022 39023 38573 39040 39071
refl 39019
law 39073
subst 39021 39014 38573 39072 39074
+ 1 39016
= 39017 39076
refl 39015
law 39078
subst 39077 25215 38047 38144 39079
subst 39018 39019 39008 39075 39080
* 26137 8
+ 38114 26140
= 39082 39083
* 31883 8
* 31883 5
* 31883 1
+ 39086 39087
= 39085 39088
all 39089
spec 74 2437 5506
spec 39090 1 39091
spec 39084 21188 39092
subst 39007 39015 39008 39081 39093
subst 39007 39008 38574 39013 39094
refl 39004
law 39096
subst 39006 38999 38574 39095 39097
+ 1 39001
= 39002 39099
refl 39000
law 39101
subst 39100 38493 38435 38526 39102
subst 39003 39004 38987 39098 39103
spec 38156 38492 38157
subst 38986 39000 38987 39104 39105
subst 38986 38987 38576 38998 39106
* 38108 36038
* 38110 1298
= 39109 38154
refl 39108
law 39111
subst 39110 36038 38492 38549 39112
* 1 1298
= 36766 39114
refl 36039
law 39116
subst 39115 1298 38108 38187 39117
subst 38983 39108 38984 39113 39118
subst 38983 38984 38576 39107 39119
refl 36040
law 39121
subst 38982 36039 38576 39120 39122
subst 36768 38974 38577 38980 39123
subst 36768 38577 37420 38973 39124
subst 36768 37420 36775 38571 39125
subst 36768 36775 36041 37399 39126
mp 36042 36765 39127
mp 36037 5506 39128
intro 39129
gen 39130
mp 28207 28208 39131
intro 39132
dne 39133
mp 36006 5506 39134
intro 39135
gen 39136
mp 28207 28208 39137
intro 39138
dne 39139
mp 35974 5506 39140
intro 39141
gen 39142
mp 28207 28208 39143
intro 39144
dne 39145
intro 39146
intro 39147
intro 39148
gen 39149
gen 39150
gen 39151
gen 39152
gen 39153
mp 2037 35949 39154
intro 39155
mp 1649 5506 5506
intro 39157
intro 39158
mp 1651 5506 39159
intro 39160
dne 39161
spec 1544 127 5506
mp 1472 39163 5506
intro 39164
mp 1546 39162 39165
= 25342 127
= 25343 142
* 2733 429
= 39169 321
* 5421 486
= 39171 423
* 6921 1063
= 39173 1
= 3485 1560
imp 39175 89
all 39176
imp 39177 89
+ 1565 1063
= 17 39179
imp 39180 89
all 39181
imp 39182 89
imp 39183 89
imp 39178 39184
imp 39185 89
imp 39186 89
imp 1556 39187
imp 39188 89
imp 39189 89
imp 422 39190
imp 39191 89
imp 39192 89
all 39193
imp 39194 89
imp 39195 89
all 39196
imp 39197 89
= 4371 4250
imp 39199 89
all 39200
imp 39201 89
+ 4255 1342
= 17 39203
imp 39204 89
all 39205
imp 39206 89
imp 39207 89
imp 39202 39208
imp 39209 89
imp 39210 89
imp 4247 39211
imp 39212 89
imp 39213 89
imp 422 39214
imp 39215 89
imp 39216 89
all 39217
imp 39218 89
imp 39219 89
all 39220
imp 39221 89
imp 4247 11219
imp 39223 89
imp 39224 89
imp 422 39225
imp 39226 89
imp 39227 89
all 39228
imp 39229 89
imp 39230 89
all 39231
imp 39232 89
imp 39233 16065
imp 39222 39234
imp 3504 16148
imp 39236 89
imp 39237 89
imp 422 39238
imp 39239 89
imp 39240 89
all 39241
imp 39242 89
imp 39243 89
all 39244
imp 39245 89
imp 39246 119
imp 9432 39247
all 39248
spec 1246 1342 5506
spec 39249 423 39250
spec 39235 17 39251
mp 39198 39252 5506
mp 1585 39253 5506
subst 5556 423 17 39254 18675
* 21188 1063
= 39256 127
= 4230 1597
imp 39258 89
all 39259
imp 39260 89
+ 1602 486
= 17 39262
imp 39263 89
all 39264
imp 39265 89
imp 39266 89
imp 39261 39267
imp 39268 89
imp 39269 89
imp 1593 39270
imp 39271 89
imp 39272 89
imp 422 39273
imp 39274 89
imp 39275 89
all 39276
imp 39277 89
imp 39278 89
all 39279
imp 39280 89
imp 1556 11118
imp 39282 89
imp 39283 89
imp 422 39284
imp 39285 89
imp 39286 89
all 39287
imp 39288 89
imp 39289 89
all 39290
imp 39291 89
imp 39292 15908
imp 39198 39293
imp 39233 119
imp 15347 39295
all 39296
spec 1246 1063 5506
spec 39297 321 39298
spec 39294 5 39299
mp 39281 39300 5506
mp 1622 39301 5506
refl 321
law 39303
subst 5515 321 5 39302 39304
* 70 1063
= 39306 127
imp 15934 89
imp 1823 39308
imp 39309 89
imp 39310 89
imp 422 39311
imp 39312 89
imp 39313 89
all 39314
imp 39315 89
imp 39316 89
all 39317
imp 39318 89
= 4230 1791
imp 39320 89
all 39321
imp 39322 89
+ 1796 486
= 17 39324
imp 39325 89
all 39326
imp 39327 89
imp 39328 89
imp 39323 39329
imp 39330 89
imp 39331 89
imp 1788 39332
imp 39333 89
imp 39334 89
imp 422 39335
imp 39336 89
imp 39337 89
all 39338
imp 39339 89
imp 39340 89
all 39341
imp 39342 89
imp 28426 10325
imp 39343 39344
imp 1593 9735
imp 39346 89
imp 39347 89
imp 422 39348
imp 39349 89
imp 39350 89
all 39351
imp 39352 89
imp 39353 89
all 39354
imp 39355 89
imp 39356 119
imp 1622 39357
all 39358
spec 1246 429 5506
spec 39359 142 39360
spec 39345 1 39361
mp 39319 39362 5506
imp 929 728
all 39364
all 39365
= 320 8451
imp 39367 89
all 39368
imp 39369 89
+ 8456 142
= 17 39371
imp 39372 89
all 39373
imp 39374 89
imp 39375 89
imp 39370 39376
imp 39377 89
imp 39378 89
imp 39366 39379
imp 39380 89
imp 39381 89
imp 422 39382
imp 39383 89
imp 39384 89
all 39385
imp 39386 89
imp 39387 89
all 39388
imp 39389 89
= 1547 25870
+ 1 486
= 10554 39392
= 142 486
imp 39393 39394
spec 30732 429 30733
spec 39395 1063 39396
= 8045 1
= 1 25907
refl 25870
law 39400
subst 39399 25870 1342 5506 39401
subst 39398 1342 25870 39402 5506
mp 39391 39397 39403
subst 39390 127 429 39404 5506
mp 28287 39363 39405
subst 2944 142 1 39406 10538
subst 39307 1 142 39407 5506
subst 39257 5 321 39305 39408
subst 39174 17 423 39255 39409
intro 39410
mp 1624 5506 5506
intro 39412
intro 39413
mp 1626 5506 39414
intro 39415
dne 39416
mp 1624 39411 39417
intro 39418
mp 1437 5506 5506
intro 39420
intro 39421
mp 1626 5506 39422
intro 39423
dne 39424
mp 1437 39419 39425
intro 39426
mp 1627 5506 5506
intro 39428
intro 39429
mp 1629 5506 39430
intro 39431
dne 39432
mp 1627 39427 39433
intro 39434
mp 1622 5506 5506
intro 39436
intro 39437
mp 1629 5506 39438
intro 39439
dne 39440
mp 1622 39435 39441
intro 39442
mp 1630 5506 5506
intro 39444
intro 39445
mp 1632 5506 39446
intro 39447
dne 39448
mp 1630 39443 39449
intro 39450
mp 1585 5506 5506
intro 39452
intro 39453
mp 1632 5506 39454
intro 39455
dne 39456
mp 1585 39451 39457
intro 39458
mp 1633 5506 5506
intro 39460
intro 39461
mp 1635 5506 39462
intro 39463
dne 39464
mp 1633 39459 39465
intro 39466
mp 1548 5506 5506
intro 39468
intro 39469
mp 1635 5506 39470
intro 39471
dne 39472
mp 1548 39467 39473
intro 39474
mp 1636 39475 5506
mp 39172 5506 39476
intro 39477
gen 39478
mp 1638 5506 39479
intro 39480
dne 39481
mp 39170 5506 39482
intro 39483
gen 39484
mp 1641 5506 39485
intro 39486
dne 39487
mp 39168 5506 39488
intro 39489
gen 39490
mp 1644 5506 39491
intro 39492
dne 39493
mp 39167 5506 39494
intro 39495
gen 39496
mp 1647 39166 39497
intro 39498
dne 39499
intro 39500
intro 39501
intro 39502
intro 39503
intro 39504
gen 39505
gen 39506
gen 39507
gen 39508
gen 39509
gen 39510
gen 39511
mp 1767 39156 39512
intro 39513
imp 219 89
spec 317 1 5506
spec 316 5 39516
mp 39515 39517 5506
mp 201 5506 39518
intro 39519
dne 39520
intro 39521
gen 39522
gen 39523
mp 1755 39514 39524
intro 39525
imp 712 1669
= 1671 321
imp 1378 1729
imp 39529 89
imp 39530 89
imp 39528 39531
imp 39532 89
imp 39533 89
all 39534
imp 39535 89
imp 39536 89
all 39537
imp 39538 89
imp 39539 89
all 39540
imp 39541 89
imp 39542 89
all 39543
imp 39544 89
imp 27864 39545
imp 39546 89
imp 39527 39547
imp 39548 89
* 55 51
= 39550 1
= 22054 5
= 5934 17
= 39550 5
imp 33551 1669
= 1671 423
imp 1508 1729
imp 39557 89
imp 39558 89
imp 39556 39559
imp 39560 89
imp 39561 89
all 39562
imp 39563 89
imp 39564 89
all 39565
imp 39566 89
imp 39567 89
all 39568
imp 39569 89
imp 39570 89
all 39571
imp 39572 89
imp 29823 39573
imp 39574 89
imp 39555 39575
imp 39576 89
imp 39554 39577
imp 1174 39578
imp 743 39579
imp 1242 39580
imp 39553 39581
= 1671 127
= 320 0
imp 39584 89
all 39585
imp 39586 89
imp 39587 1669
= 2 142
imp 39589 89
all 39590
imp 39591 89
= 1671 429
imp 2109 1729
imp 39594 89
imp 39595 89
imp 39593 39596
imp 39597 89
imp 39598 89
all 39599
imp 39600 89
imp 39601 89
all 39602
imp 39603 89
imp 39604 89
all 39605
imp 39606 89
imp 39607 89
all 39608
imp 39609 89
imp 39592 39610
imp 39611 89
imp 39588 39612
imp 39613 89
imp 1722 39614
imp 1437 39615
imp 1720 39616
imp 35022 39617
imp 39583 39618
all 39619
+ 0 142
= 39621 142
imp 1722 22202
imp 35247 39623
imp 1720 39624
imp 1696 39625
imp 39622 39626
all 39627
all 39628
imp 22206 1669
imp 5041 1729
imp 39631 89
imp 39632 89
imp 22212 39633
imp 39634 89
imp 39635 89
all 39636
imp 39637 89
imp 39638 89
all 39639
imp 39640 89
imp 39641 89
all 39642
imp 39643 89
imp 39644 89
all 39645
imp 39646 89
imp 22211 39647
imp 39648 89
imp 39630 39649
imp 39650 89
imp 1722 39651
imp 1437 39652
imp 1720 39653
imp 1378 39654
imp 39528 39655
all 39656
all 39657
all 39658
imp 21739 1540
imp 1720 1628
imp 39661 89
imp 39662 89
imp 1585 39663
imp 39664 89
imp 39665 89
imp 21745 39666
imp 39667 89
imp 39668 89
all 39669
imp 39670 89
imp 39671 89
all 39672
imp 39673 89
imp 39674 89
all 39675
imp 39676 89
imp 39677 89
all 39678
imp 39679 89
imp 21744 39680
imp 39681 89
imp 39660 39682
imp 39683 89
imp 1534 39684
imp 1437 39685
imp 1720 39686
imp 1508 39687
imp 39556 39688
all 39689
all 39690
all 39691
all 39692
spec 35185 0 35186
spec 39693 51 39694
spec 39659 5 39695
spec 39629 1 39696
spec 39620 51 39697
spec 39582 1 39698
spec 3 5 5506
mp 39552 39699 39700
mp 1112 39701 5506
mp 743 39702 5506
mp 1112 39703 5506
* 408 51
= 39705 1
= 39705 52
refl 39550
law 39708
subst 39707 55 1 7723 39709
subst 39706 52 1 35199 39710
mp 39551 39704 39711
mp 39549 5506 39712
intro 39713
gen 39714
mp 1147 34999 39715
intro 39716
dne 39717
gen 39718
mp 1751 39526 39719
intro 39720
= 6125 5
imp 39722 89
all 39723
imp 39724 89
imp 39725 28263
imp 34420 39726
spec 28272 321 28273
spec 39727 423 39728
mp 1539 39729 5506
mp 1546 39730 39165
mp 11424 28251 39731
intro 39732
dne 39733
intro 39734
mp 1541 5506 39735
= 1248 1063
imp 28574 16206
imp 39738 89
imp 39739 89
imp 3556 39740
imp 39741 89
imp 39742 89
imp 5041 39743
imp 39744 89
imp 39745 89
imp 39737 39746
imp 39747 89
imp 39748 89
all 39749
imp 39750 89
imp 39751 89
all 39752
imp 39753 89
imp 39754 89
all 39755
imp 39756 89
spec 1646 127 5506
= 25878 486
= 1535 1791
imp 39760 89
all 39761
imp 39762 89
+ 1796 429
= 17 39764
imp 39765 89
all 39766
imp 39767 89
imp 39768 89
imp 39763 39769
imp 39770 89
imp 39771 89
imp 1788 39772
imp 39773 89
imp 39774 89
imp 422 39775
imp 39776 89
imp 39777 89
all 39778
imp 39779 89
imp 39780 89
all 39781
imp 39782 89
imp 37048 89
imp 28205 39784
imp 39785 89
imp 39786 89
imp 1851 39787
imp 39788 89
imp 39789 89
imp 39783 39790
imp 39791 89
imp 39792 89
imp 39759 39793
imp 39794 89
imp 39795 89
all 39796
imp 39797 89
imp 39798 89
all 39799
imp 39800 89
spec 39755 17 5506
= 1256 429
= 4615 1826
imp 39804 89
all 39805
imp 39806 89
+ 1831 423
= 17 39808
imp 39809 89
all 39810
imp 39811 89
imp 39812 89
imp 39807 39813
imp 39814 89
imp 39815 89
imp 1823 39816
imp 39817 89
imp 39818 89
imp 422 39819
imp 39820 89
imp 39821 89
all 39822
imp 39823 89
imp 39824 89
all 39825
imp 39826 89
imp 37040 89
imp 35247 39828
imp 39829 89
imp 39830 89
imp 1508 39831
imp 39832 89
imp 39833 89
imp 39827 39834
imp 39835 89
imp 39836 89
imp 39803 39837
imp 39838 89
imp 39839 89
all 39840
imp 39841 89
spec 39799 5 5506
spec 39840 1 5506
mp 1472 5506 5506
mp 1508 5506 5506
mp 1532 5506 5506
mp 1534 39420 5506
intro 39848
mp 1930 39847 39849
intro 39850
mp 2047 39846 39851
intro 39852
mp 2050 39845 39853
intro 39854
mp 2053 39844 39855
intro 39856
mp 39842 39843 39857
intro 39858
mp 39801 39802 39859
intro 39860
mp 39757 39758 39861
intro 39862
intro 39863
mp 1649 39736 39864
intro 39865
intro 39866
intro 39867
intro 39868
intro 39869
intro 39870
gen 39871
gen 39872
gen 39873
gen 39874
gen 39875
gen 39876
gen 39877
mp 1664 39721 39878
intro 39879
mp 1339 5506 30881
spec 33556 1 33557
spec 22821 5 39882
mp 201 39883 5506
mp 219 39884 5506
mp 3152 33547 39885
intro 39886
dne 39887
intro 39888
mp 1464 39881 39889
intro 39890
intro 39891
gen 39892
gen 39893
mp 1470 39880 39894
intro 39895
= 671 17
imp 39897 89
all 39898
imp 39899 89
all 24683
spec 707 127 5506
spec 39901 1 39902
spec 29342 5 39903
imp 35247 2991
imp 5566 39905
spec 1188 127 5506
spec 39906 1 39907
mp 797 39908 5506
mp 1437 39909 5506
mp 3046 39904 39910
imp 1437 555
imp 1413 39912
imp 35247 555
imp 1532 39914
all 39915
imp 2133 1325
all 39917
all 39918
imp 26438 39919
spec 1330 127 5506
spec 39920 17 39921
mp 147 39922 5506
spec 39916 1 39923
spec 39913 5 39924
mp 1437 39925 5506
mp 1242 39926 5506
mp 569 39911 39927
mp 39900 5506 39928
intro 39929
gen 39930
mp 35216 35217 39931
intro 39932
dne 39933
intro 39934
gen 39935
intro 39936
intro 39937
gen 39938
gen 39939
mp 1337 39896 39940
intro 39941
+ 1063 321
= 184 39943
imp 39944 89
all 39945
imp 39946 89
imp 39947 728
all 39948
all 39949
s 1780
* 39951 5
s 39952
= 320 39953
imp 39954 89
all 39955
imp 39956 89
* 1 39953
+ 39958 142
= 17 39959
imp 39960 89
all 39961
imp 39962 89
imp 39963 89
imp 39957 39964
imp 39965 89
imp 39966 89
imp 39950 39967
imp 39968 89
imp 39969 89
imp 422 39970
imp 39971 89
imp 39972 89
all 39973
imp 39974 89
imp 39975 89
all 39976
imp 39977 89
imp 7239 728
all 39979
all 39980
= 453 7249
imp 39982 89
all 39983
imp 39984 89
+ 7254 127
= 17 39986
imp 39987 89
all 39988
imp 39989 89
imp 39990 89
imp 39985 39991
imp 39992 89
imp 39993 89
imp 39981 39994
imp 39995 89
imp 39996 89
imp 422 39997
imp 39998 89
imp 39999 89
all 40000
imp 40001 89
imp 40002 89
all 40003
imp 40004 89
imp 40005 3046
imp 7292 728
all 40007
all 40008
= 453 7299
imp 40010 89
all 40011
imp 40012 89
+ 7304 127
= 17 40014
imp 40015 89
all 40016
imp 40017 89
imp 40018 89
imp 40013 40019
imp 40020 89
imp 40021 89
imp 40009 40022
imp 40023 89
imp 40024 89
imp 422 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 40030 89
all 40031
imp 40032 89
imp 40033 2991
all 40034
imp 8041 728
all 40036
all 40037
= 453 8048
imp 40039 89
all 40040
imp 40041 89
+ 8053 127
= 17 40043
imp 40044 89
all 40045
imp 40046 89
imp 40047 89
imp 40042 40048
imp 40049 89
imp 40050 89
imp 40038 40051
imp 40052 89
imp 40053 89
imp 422 40054
imp 40055 89
imp 40056 89
all 40057
imp 40058 89
imp 40059 89
all 40060
imp 40061 89
imp 40062 613
all 40063
all 40064
imp 28205 40065
spec 1289 142 5506
spec 40066 17 40067
mp 1696 40068 5506
spec 40035 1 40069
spec 40006 5 40070
imp 39366 8714
imp 40072 89
imp 40073 89
imp 422 40074
imp 40075 89
imp 40076 89
all 40077
imp 40078 89
imp 40079 89
all 40080
imp 40081 89
= 1 893
refl 143
law 40084
subst 40083 143 127 5506 40085
subst 40082 127 143 40086 5506
mp 39978 40071 40087
mp 605 5506 40088
intro 40089
gen 40090
mp 146 5506 40091
intro 40092
dne 40093
intro 40094
intro 40095
gen 40096
gen 40097
intro 40098
gen 40099
gen 40100
mp 1331 39942 40101
intro 40102
imp 25457 728
all 40104
all 40105
= 453 25464
imp 40107 89
all 40108
imp 40109 89
+ 25469 127
= 17 40111
imp 40112 89
all 40113
imp 40114 89
imp 40115 89
imp 40110 40116
imp 40117 89
imp 40118 89
imp 40106 40119
imp 40120 89
imp 40121 89
imp 422 40122
imp 40123 89
imp 40124 89
all 40125
imp 40126 89
imp 40127 89
all 40128
imp 40129 89
imp 40130 613
all 40131
imp 1286 40132
all 40133
imp 25497 728
all 40135
all 40136
= 453 25504
imp 40138 89
all 40139
imp 40140 89
+ 25509 127
= 17 40142
imp 40143 89
all 40144
imp 40145 89
imp 40146 89
imp 40141 40147
imp 40148 89
imp 40149 89
imp 40137 40150
imp 40151 89
imp 40152 89
imp 422 40153
imp 40154 89
imp 40155 89
all 40156
imp 40157 89
imp 40158 89
all 40159
imp 40160 89
imp 40161 555
all 40162
ind 1286
imp 2749 613
spec 1191 5 5506
spec 40165 1 40166
imp 1437 2749
imp 35022 40168
imp 35247 119
imp 1413 40170
all 40171
spec 1246 17 5506
spec 40172 5 40173
spec 40169 1 40174
mp 1242 40175 5506
subst 39390 8495 17 9009 5506
mp 1174 40176 40177
mp 119 40167 40178
intro 40179
gen 40180
mp 40163 40164 40181
imp 25874 728
all 40183
all 40184
= 453 25881
imp 40186 89
all 40187
imp 40188 89
+ 25886 127
= 17 40190
imp 40191 89
all 40192
imp 40193 89
imp 40194 89
imp 40189 40195
imp 40196 89
imp 40197 89
imp 40185 40198
imp 40199 89
imp 40200 89
imp 422 40201
imp 40202 89
imp 40203 89
all 40204
imp 40205 89
imp 40206 89
all 40207
imp 40208 89
* 25785 1
= 5 40210
imp 40211 89
imp 40209 40212
imp 40213 89
imp 40214 89
all 40215
= 184 25915
imp 40217 89
all 40218
imp 40219 89
imp 40220 728
all 40221
all 40222
s 1257
* 40224 5
s 40225
= 453 40226
imp 40227 89
all 40228
imp 40229 89
* 1 40226
+ 40231 127
= 17 40232
imp 40233 89
all 40234
imp 40235 89
imp 40236 89
imp 40230 40237
imp 40238 89
imp 40239 89
imp 40223 40240
imp 40241 89
imp 40242 89
imp 422 40243
imp 40244 89
imp 40245 89
all 40246
imp 40247 89
imp 40248 89
all 40249
imp 40250 89
s 25870
= 184 40252
imp 40253 89
all 40254
imp 40255 89
imp 40256 728
all 40257
all 40258
s 25879
* 40260 5
s 40261
= 453 40262
imp 40263 89
all 40264
imp 40265 89
* 1 40262
+ 40267 127
= 17 40268
imp 40269 89
all 40270
imp 40271 89
imp 40272 89
imp 40266 40273
imp 40274 89
imp 40275 89
imp 40259 40276
imp 40277 89
imp 40278 89
imp 422 40279
imp 40280 89
imp 40281 89
all 40282
imp 40283 89
imp 40284 89
all 40285
imp 40286 89
imp 25911 728
all 40288
all 40289
imp 40290 25931
imp 40291 89
imp 40292 89
imp 422 40293
imp 40294 89
imp 40295 89
all 40296
imp 40297 89
imp 40298 89
all 40299
imp 40300 89
* 23288 1
= 5 40302
imp 40303 89
imp 40301 40304
imp 40305 89
imp 40306 89
all 40307
imp 40308 89
imp 40287 40309
spec 1184 150 5506
spec 40310 1 40311
+ 127 6
= 25786 1
+ 51 20841
= 1 25785
= 25785 1
+ 20841 51
= 25819 1
+ 5 10551
+ 17 246
+ 51 25
= 40321 40322
+ 127 8
+ 5 128
= 40324 40325
all 40326
spec 34 5 5506
spec 40327 51 40328
spec 40323 127 40329
+ 5 8988
= 25830 25
refl 40331
law 40333
subst 40332 8988 10551 10557 40334
+ 3097 1
+ 17 143
= 40336 40337
= 174 40324
all 40339
spec 23 5 5506
spec 40340 127 40341
spec 40338 51 40342
subst 40319 40331 40320 40335 40343
subst 40319 40320 40315 40330 40344
s 20841
= 1 25819
+ 20841 0
s 40348
= 25848 208
add0 20841
law 40351
refl 40349
law 40353
subst 40350 40348 20841 40352 40354
addS 20841 0
law 40356
subst 40319 40349 40346 40355 40357
refl 40318
law 40359
subst 40347 40318 40346 40358 40360
= 25785 208
spec 10555 5 10556
refl 23904
law 40364
subst 40362 150 20841 40363 40365
subst 40317 40346 40318 40361 40366
subst 40317 40318 40315 40345 40367
subst 40316 23904 40315 40368 40365
+ 127 5298
= 25792 1
+ 51 150
= 25795 246
refl 40372
law 40374
subst 40373 150 20841 40363 40375
+ 142 246
+ 51 143
= 40377 40378
spec 18752 51 18753
spec 40379 5 40380
subst 40371 40372 40315 40376 40381
= 25786 143
refl 40313
law 40384
subst 40383 6 5298 8509 40385
subst 40314 40370 40315 40382 40386
subst 40314 40315 23904 40369 40387
subst 39390 40313 23904 40388 5506
mp 40251 40312 40389
subst 2623 5 40210 5506 8729
* 1 25785
* 5 23288
= 40393 1
+ 6854 6624
+ 1 40395
* 23288 5
= 1 40397
= 40397 1
* 25788 1
+ 51 25820
* 40401 5
= 40402 1
+ 55 21176
* 25820 5
+ 408 40405
= 40406 1
+ 1 21176
+ 5 40405
= 40409 8
= 40405 1
+ 163 636
= 40412 1
+ 6854 671
+ 2562 636
+ 2562 1
= 40415 40416
refl 40414
law 40418
subst 40417 671 6624 24900 40419
+ 1 636
= 40412 40421
refl 21177
law 40423
subst 40422 70 6854 8355 40424
subst 40413 40414 40395 40420 40425
* 25820 1
+ 601 638
= 40427 40428
* 13648 1
+ 671 59
= 40430 40431
all 40432
spec 80 17 5506
spec 40433 142 40434
spec 40429 1 40435
subst 40411 21177 40395 40426 40436
refl 40408
law 40438
subst 40410 21176 40395 40437 40439
+ 1 40405
= 40406 40441
refl 40404
law 40443
subst 40442 55 1 7723 40444
subst 40407 40408 40396 40440 40445
* 40401 1
+ 55 40427
= 40447 40448
spec 36865 3097 36866
spec 40449 1 40450
subst 40403 40404 40396 40446 40451
= 40397 64
refl 40210
law 40454
subst 40453 25785 25788 25868 40455
subst 40399 40400 40396 40452 40456
subst 40398 40210 40396 40457 40455
* 1 25788
* 5 40401
= 40460 1
* 1 3097
+ 52 40462
* 5 25820
+ 6846 40464
= 40465 1
+ 1 40462
+ 5 40464
= 40468 8
* 5 128
+ 2562 59
= 40470 40471
spec 74 1 5506
spec 73 17 40473
spec 40472 142 40474
refl 40467
law 40476
subst 40469 40462 40395 40475 40477
+ 1 40464
= 40465 40479
refl 40463
law 40481
subst 40480 52 1 35199 40482
subst 40466 40467 40396 40478 40483
= 6841 6847
spec 73 51 40473
spec 40485 3097 40486
subst 40461 40463 40396 40484 40487
= 40393 59
refl 40392
law 40490
subst 40489 25785 25788 25868 40491
subst 40394 40459 40396 40488 40492
subst 40394 40396 40210 40458 40493
imp 12383 26291
= 3115 69
imp 40496 89
all 40497
imp 40498 89
imp 12392 40499
all 40500
spec 702 127 5506
spec 40501 1 40502
spec 40495 25785 40503
imp 40301 2991
spec 40505 1 5506
mp 40209 40506 5506
mp 3046 40504 40507
subst 2991 40392 40210 40494 40508
subst 2991 40210 5 40391 40509
intro 40510
mp 40211 5506 5506
intro 40512
intro 40513
mp 40213 5506 40514
intro 40515
dne 40516
mp 40211 40511 40517
intro 40518
mp 40209 5506 5506
intro 40520
intro 40521
mp 40213 5506 40522
intro 40523
dne 40524
mp 40209 40519 40525
intro 40526
mp 40214 40527 5506
mp 39900 5506 40528
intro 40529
gen 40530
mp 40216 40390 40531
intro 40532
dne 40533
intro 40534
gen 40535
intro 40536
gen 40537
mp 40134 40182 40538
intro 40539
gen 40540
gen 40541
mp 1290 40103 40542
intro 40543
imp 28884 12950
imp 40545 89
imp 40546 89
imp 422 40547
imp 40548 89
imp 40549 89
all 40550
imp 40551 89
imp 40552 89
all 40553
imp 40554 89
imp 28895 119
imp 40555 40556
all 40557
all 40558
imp 1246 40559
all 40560
imp 1216 119
imp 1720 40562
all 40563
all 40564
ind 1246
spec 1217 5 5506
mp 1720 40567 5506
subst 2749 51 1 35909 40568
intro 40569
intro 40570
gen 40571
gen 40572
mp 40565 40566 40573
= 17 263
imp 40575 89
imp 1437 40576
imp 40577 89
imp 40578 89
all 40579
imp 13077 728
all 40581
all 40582
imp 40583 31794
imp 40584 89
imp 40585 89
imp 422 40586
imp 40587 89
imp 40588 89
all 40589
imp 40590 89
imp 40591 89
all 40592
imp 40593 89
= 5 330
imp 40595 89
imp 35247 40596
imp 40597 89
imp 40598 89
all 40599
imp 40600 89
imp 40594 40601
spec 1184 17 5506
spec 40602 5 40603
mp 40555 40604 5506
= 17 330
imp 40606 89
imp 35247 40607
imp 40608 89
imp 40609 89
all 40610
imp 40583 31782
imp 40612 89
imp 40613 89
imp 422 40614
imp 40615 89
imp 40616 89
all 40617
imp 40618 89
imp 40619 89
all 40620
imp 40621 89
imp 13497 728
all 40623
all 40624
imp 40625 31823
imp 40626 89
imp 40627 89
imp 422 40628
imp 40629 89
imp 40630 89
all 40631
imp 40632 89
imp 40633 89
all 40634
imp 40635 89
= 5 36038
imp 40637 89
imp 28205 40638
imp 40639 89
imp 40640 89
all 40641
imp 40642 89
imp 40636 40643
spec 1184 127 5506
spec 40644 5 40645
mp 40622 40646 5506
= 28964 1
mp 40606 5506 5506
intro 40649
intro 40650
mp 40608 5506 40651
intro 40652
dne 40653
subst 2604 17 330 40654 10541
= 28964 36038
imp 28205 2749
imp 1378 40657
imp 28574 119
imp 2133 40659
all 40660
spec 40661 5 5506
spec 40658 1 40662
= 127 327
imp 40664 89
imp 1413 40665
mp 1413 5506 5506
intro 40667
intro 40668
mp 40666 5506 40669
intro 40670
dne 40671
mp 1413 40663 40672
mp 35247 5506 5506
intro 40674
intro 40675
mp 40608 5506 40676
intro 40677
dne 40678
mp 35247 40673 40679
refl 327
law 40681
subst 40656 5 1 40680 40682
subst 40648 330 17 40655 40683
mp 40664 5506 5506
intro 40685
intro 40686
mp 40666 5506 40687
intro 40688
dne 40689
subst 11342 327 17 40684 40690
mp 11341 5506 40691
intro 40692
gen 40693
mp 40611 40647 40694
intro 40695
dne 40696
mp 37 5506 40697
intro 40698
gen 40699
mp 40580 40605 40700
intro 40701
dne 40702
intro 40703
intro 40704
gen 40705
gen 40706
intro 40707
gen 40708
mp 40561 40574 40709
mp 1247 40544 40710
intro 40711
mp 1206 5506 22499
intro 40713
dne 40714
mp 1204 32580 40715
intro 40716
mp 731 5506 5506
intro 40718
intro 40719
mp 1206 5506 40720
intro 40721
dne 40722
mp 731 40717 40723
intro 40724
mp 1207 5506 5506
intro 40726
intro 40727
mp 1209 5506 40728
intro 40729
dne 40730
mp 1207 40725 40731
intro 40732
mp 1209 5506 32604
intro 40734
dne 40735
mp 422 40733 40736
intro 40737
mp 1210 40738 5506
mp 22053 5506 40739
intro 40740
gen 40741
mp 1212 5506 40742
intro 40743
dne 40744
mp 22052 5506 40745
intro 40746
gen 40747
mp 1215 5506 40748
intro 40749
dne 40750
intro 40751
gen 40752
mp 1218 40712 40753
intro 40754
subst 613 5 1 5506 26257
intro 40756
gen 40757
gen 40758
mp 1192 40755 40759
intro 40760
= 17 58
imp 40762 89
imp 1112 40763
imp 40764 89
imp 40765 89
all 40766
imp 8666 728
all 40768
all 40769
imp 40770 8685
imp 40771 89
imp 40772 89
imp 422 40773
imp 40774 89
imp 40775 89
all 40776
imp 40777 89
imp 40778 89
all 40779
imp 40780 89
spec 1184 1 5506
spec 1183 5 40782
subst 40082 17 208 5506 5506
mp 40781 40783 40784
spec 2665 1 5506
= 669 1
subst 2604 17 58 5506 10541
= 669 64
subst 40789 127 6 5506 29456
subst 40787 58 17 40788 40790
mp 602 40786 40791
intro 40792
intro 40793
mp 40762 5506 5506
intro 40795
intro 40796
mp 40764 5506 40797
intro 40798
dne 40799
mp 40762 40794 40800
intro 40801
mp 1112 5506 5506
intro 40803
intro 40804
mp 40764 5506 40805
intro 40806
dne 40807
mp 1112 40802 40808
intro 40809
mp 40765 40810 5506
mp 2667 5506 40811
intro 40812
gen 40813
mp 40767 40785 40814
intro 40815
dne 40816
mp 605 5506 40817
intro 40818
gen 40819
mp 8651 24718 40820
intro 40821
dne 40822
intro 40823
intro 40824
gen 40825
gen 40826
mp 1189 40761 40827
intro 40828
imp 40580 89
= 127 330
imp 40831 89
imp 35247 40832
imp 40833 89
imp 40834 89
all 40835
imp 40836 89
s 28964
= 7 40838
imp 40839 89
all 40840
imp 40841 89
* 1 40838
+ 40843 5
= 127 40844
imp 40845 89
all 40846
imp 40847 89
imp 40848 89
imp 40842 40849
imp 40850 89
imp 40851 89
all 40852
imp 32777 89
all 40854
imp 40855 89
all 40856
spec 310 5 5506
spec 40857 1 40858
spec 308 127 40859
= 142 36038
imp 40861 89
imp 28205 40862
imp 40863 89
imp 40864 89
all 40865
imp 40866 89
spec 40865 1 5506
= 142 415
imp 40869 89
all 40870
imp 40871 89
imp 40872 89
imp 413 40873
imp 40874 89
= 423 293
imp 40876 89
all 40877
imp 40878 89
imp 40879 89
imp 282 40880
imp 40881 89
= 423 720
imp 40883 89
all 40884
imp 40885 89
imp 40886 89
imp 719 40887
imp 40888 89
imp 40882 40889
imp 1294 40890
all 40891
all 40892
= 184 1299
imp 40894 89
all 40895
imp 40896 89
+ 1304 17
= 142 40898
imp 40899 89
all 40900
imp 40901 89
imp 40902 89
imp 40897 40903
imp 40904 89
imp 40905 89
imp 40893 40906
imp 40907 89
imp 40908 89
imp 40875 40909
imp 40910 89
imp 40911 89
all 40912
imp 40913 89
spec 35245 17 5506
= 407 22405
imp 40916 89
all 40917
imp 40918 89
+ 22410 51
= 127 40920
imp 40921 89
all 40922
imp 40923 89
imp 40924 89
imp 40919 40925
imp 40926 89
* 433 142
s 40928
= 715 40929
imp 40930 89
all 40931
imp 40932 89
* 1 40929
+ 40934 713
= 321 40935
imp 40936 89
all 40937
imp 40938 89
imp 40939 89
imp 40933 40940
imp 40941 89
imp 1087 40942
imp 485 40943
all 40944
all 40945
imp 40946 40852
imp 40947 89
imp 40948 89
imp 40927 40949
imp 40950 89
spec 40912 5 5506
mp 40927 5506 5506
= 7 817
imp 40954 89
all 40955
imp 40956 89
+ 24104 5
= 423 40958
imp 40959 89
all 40960
imp 40961 89
imp 40962 89
imp 40957 40963
imp 40964 89
+ 8451 1
= 40966 24114
imp 40967 89
all 40968
imp 40969 89
+ 24119 8450
= 423 40971
imp 40972 89
all 40973
imp 40974 89
imp 40975 89
imp 40970 40976
imp 40977 89
imp 40965 40978
imp 32533 40979
* 433 423
s 40981
= 715 40982
imp 40983 89
all 40984
imp 40985 89
* 1 40982
+ 40987 713
= 429 40988
imp 40989 89
all 40990
imp 40991 89
imp 40992 89
imp 40986 40993
imp 40994 89
imp 944 40995
imp 13497 40996
all 40997
spec 40998 5 5506
spec 40980 1 40999
imp 22813 22819
imp 28066 41001
spec 33556 423 33557
spec 41002 424 41003
mp 485 41004 5506
mp 22809 41005 22827
mp 2531 41000 41006
mp 1087 41007 5506
intro 41008
intro 41009
gen 41010
gen 41011
mp 40946 5506 41012
mp 40851 41013 5506
intro 41014
mp 40948 40953 41015
intro 41016
mp 40951 40952 41017
intro 41018
mp 40914 40915 41019
intro 41020
mp 35247 5506 41021
+ 507 1
* 1956 17
s 41024
= 41023 41025
imp 41026 89
all 41027
imp 41028 89
* 1 41025
+ 41030 506
= 127 41031
imp 41032 89
all 41033
imp 41034 89
imp 41035 89
imp 41029 41036
imp 41037 89
= 320 41025
imp 41039 89
all 41040
imp 41041 89
+ 41030 142
= 127 41043
imp 41044 89
all 41045
imp 41046 89
imp 41047 89
imp 41042 41048
imp 41049 89
= 7 22568
imp 41051 89
all 41052
imp 41053 89
+ 22573 5
= 142 41055
imp 41056 89
all 41057
imp 41058 89
imp 41059 89
imp 41054 41060
imp 41061 89
imp 41062 11342
imp 22853 41063
= 184 22855
imp 41065 89
all 41066
imp 41067 89
+ 22860 17
= 321 41069
imp 41070 89
all 41071
imp 41072 89
imp 41073 89
imp 41068 41074
imp 41075 89
imp 22880 119
imp 41076 41077
all 41078
imp 40965 119
imp 24112 41080
all 41081
all 41082
= 429 379
imp 41084 89
all 41085
imp 41086 89
imp 41087 89
imp 377 41088
imp 41089 89
= 429 391
imp 41091 89
all 41092
imp 41093 89
imp 41094 89
imp 390 41095
imp 41096 89
imp 41097 119
imp 41090 41098
all 41099
all 41100
all 41101
spec 404 17 5506
spec 41102 5 41103
spec 41083 319 41104
spec 41079 127 41105
spec 41064 330 41106
mp 41050 41107 5506
= 1350 322
imp 41109 89
all 41110
imp 41111 89
= 7 22553
imp 41113 89
all 41114
imp 41115 89
+ 22558 5
= 142 41117
imp 41118 89
all 41119
imp 41120 89
imp 41121 89
imp 41116 41122
imp 41123 89
+ 1299 1
= 41125 22568
imp 41126 89
all 41127
imp 41128 89
+ 22573 1298
= 142 41130
imp 41131 89
all 41132
imp 41133 89
imp 41134 89
imp 41129 41135
imp 41136 89
imp 41124 41137
imp 13654 41138
imp 2531 40943
all 41140
spec 41141 142 5506
spec 41139 1 41142
spec 107 319 5506
mp 41112 41143 41144
mp 40851 41145 5506
mp 41038 41108 41146
mp 40831 41022 41147
intro 41148
mp 40834 40868 41149
intro 41150
mp 40867 5506 41151
intro 41152
gen 41153
mp 40853 40860 41154
intro 41155
dne 41156
intro 41157
mp 1150 5506 23011
intro 41159
dne 41160
mp 469 41158 41161
intro 41162
mp 1115 5506 5506
intro 41164
intro 41165
mp 1150 5506 41166
intro 41167
dne 41168
mp 1115 41163 41169
intro 41170
mp 1151 5506 5506
intro 41172
intro 41173
mp 1153 5506 41174
intro 41175
dne 41176
mp 1151 41171 41177
intro 41178
mp 1153 5506 32604
intro 41180
dne 41181
mp 422 41179 41182
intro 41183
mp 1154 41184 5506
mp 40837 5506 41185
intro 41186
gen 41187
mp 1156 5506 41188
intro 41189
dne 41190
mp 40830 5506 41191
intro 41192
gen 41193
mp 1159 5506 41194
intro 41195
dne 41196
intro 41197
gen 41198
gen 41199
mp 1185 40829 41200
intro 41201
imp 1160 89
all 41203
imp 41204 89
imp 1148 41205
all 41206
imp 1216 89
all 41208
imp 41209 89
ind 1148
spec 41208 51 5506
mp 743 41212 5506
intro 41213
mp 41210 41211 41214
imp 28895 89
all 41216
imp 41217 89
spec 41216 58 5506
* 322 127
s 41220
+ 41221 1
= 41222 2536
imp 41223 89
all 41224
imp 41225 89
+ 2541 41220
= 17 41227
imp 41228 89
all 41229
imp 41230 89
imp 41231 89
imp 41226 41232
imp 41233 89
imp 41234 89
imp 28884 41235
imp 41236 89
imp 41237 89
imp 422 41238
imp 41239 89
imp 41240 89
all 41241
imp 41242 89
imp 41243 89
all 41244
imp 41245 89
imp 1174 41246
spec 1144 5 5506
spec 41247 1 41248
mp 1112 41249 5506
mp 1142 41219 41250
intro 41251
mp 41218 5506 41252
intro 41253
gen 41254
mp 1147 5506 41255
intro 41256
dne 41257
intro 41258
gen 41259
mp 41207 41215 41260
mp 1149 41202 41261
intro 41262
* 322 142
s 41264
+ 41265 1
= 41266 2536
imp 41267 89
all 41268
imp 41269 89
+ 2541 41264
= 17 41271
imp 41272 89
all 41273
imp 41274 89
imp 41275 89
imp 41270 41276
imp 41277 89
imp 41278 89
imp 28884 41279
imp 41280 89
imp 41281 89
imp 422 41282
imp 41283 89
imp 41284 89
all 41285
imp 41286 89
imp 41287 89
all 41288
imp 41289 89
* 424 321
s 41291
+ 41292 1
= 41293 4820
imp 41294 89
all 41295
imp 41296 89
+ 4825 41291
= 17 41298
imp 41299 89
all 41300
imp 41301 89
imp 41302 89
imp 41297 41303
imp 41304 89
imp 41305 89
imp 40583 41306
imp 41307 89
imp 41308 89
imp 422 41309
imp 41310 89
imp 41311 89
all 41312
imp 41313 89
imp 41314 89
all 41315
imp 41316 89
imp 41305 32689
imp 41318 89
imp 41319 89
all 41320
imp 41321 89
imp 41322 89
all 41323
* 258 17
spec 32708 41325 32709
* 1386 423
s 41327
+ 41328 1
= 41329 9168
imp 41330 89
all 41331
imp 41332 89
+ 9173 41327
= 17 41334
imp 41335 89
all 41336
imp 41337 89
imp 41338 89
imp 41333 41339
imp 41340 89
imp 41341 89
imp 40625 41342
imp 41343 89
imp 41344 89
imp 422 41345
imp 41346 89
imp 41347 89
all 41348
imp 41349 89
imp 41350 89
all 41351
imp 41352 89
* 1351 429
s 41354
+ 41355 1
= 41356 4724
imp 41357 89
all 41358
imp 41359 89
+ 4729 41354
= 17 41361
imp 41362 89
all 41363
imp 41364 89
imp 41365 89
imp 41360 41366
imp 41367 89
imp 41368 89
imp 34166 41369
imp 41370 89
imp 41371 89
imp 422 41372
imp 41373 89
imp 41374 89
all 41375
imp 41376 89
imp 41377 89
all 41378
imp 41379 89
= 321 720
imp 41381 89
all 41382
imp 41383 89
imp 41384 89
imp 719 41385
imp 41386 89
imp 32777 41387
imp 13497 41388
all 41389
all 41390
= 127 41334
imp 41392 89
all 41393
imp 41394 89
imp 41395 89
imp 41333 41396
imp 41397 89
imp 41398 89
imp 41391 41399
imp 41400 89
imp 41401 89
imp 32770 41402
imp 41403 89
imp 41404 89
all 41405
imp 41406 89
spec 41378 5 5506
spec 41405 1 5506
= 715 32833
imp 41410 89
all 41411
imp 41412 89
+ 32838 713
= 423 41414
imp 41415 89
all 41416
imp 41417 89
imp 41418 89
imp 41413 41419
imp 41420 89
spec 32881 58 32886
mp 32851 41422 32895
= 40966 22725
imp 41424 89
all 41425
imp 41426 89
+ 22730 8450
= 429 41428
imp 41429 89
all 41430
imp 41431 89
imp 41432 89
imp 41427 41433
imp 41434 89
imp 22924 41435
imp 28110 41436
= 715 32912
imp 41438 89
all 41439
imp 41440 89
+ 32917 713
= 486 41442
imp 41443 89
all 41444
imp 41445 89
imp 41446 89
imp 41441 41447
imp 41448 89
imp 1039 41449
imp 1346 41450
all 41451
spec 41452 5 5506
spec 41437 1 41453
mp 1294 41454 5506
mp 23521 41455 33090
mp 41421 41423 41456
intro 41457
mp 1294 41458 33107
mp 727 5506 41459
intro 41460
* 6 17
s 41462
+ 41463 1
= 41464 33115
imp 41465 89
all 41466
imp 41467 89
+ 33120 41462
= 321 41469
imp 41470 89
all 41471
imp 41472 89
imp 41473 89
imp 41468 41474
imp 41475 89
+ 1483 1
= 41477 33131
imp 41478 89
all 41479
imp 41480 89
+ 33136 1482
= 321 41482
imp 41483 89
all 41484
imp 41485 89
imp 41486 89
imp 41481 41487
imp 41488 89
subst 41489 423 1 33285 5506
subst 41476 429 5 33129 41490
mp 727 5506 41491
intro 41492
mp 32831 41461 41493
intro 41494
dne 41495
intro 41496
intro 41497
gen 41498
gen 41499
mp 40583 5506 41500
mp 41305 41501 5506
intro 41502
mp 41308 32829 41503
intro 41504
mp 41311 41409 41505
intro 41506
mp 41407 41408 41507
intro 41508
intro 41509
mp 41318 5506 33309
intro 41511
dne 41512
mp 32688 41510 41513
intro 41514
mp 41305 5506 5506
intro 41516
intro 41517
mp 41318 5506 41518
intro 41519
dne 41520
mp 41305 41515 41521
intro 41522
mp 41319 41523 5506
mp 41380 5506 41524
intro 41525
gen 41526
mp 41321 5506 41527
intro 41528
dne 41529
mp 41353 5506 41530
intro 41531
gen 41532
mp 41324 41326 41533
intro 41534
dne 41535
intro 41536
mp 1102 5506 33339
intro 41538
dne 41539
mp 1020 41537 41540
intro 41541
mp 1100 5506 5506
intro 41543
intro 41544
mp 1102 5506 41545
intro 41546
dne 41547
mp 1100 41542 41548
intro 41549
mp 1103 5506 5506
intro 41551
intro 41552
mp 1105 5506 41553
intro 41554
dne 41555
mp 1103 41550 41556
intro 41557
mp 1105 5506 32604
intro 41559
dne 41560
mp 422 41558 41561
intro 41562
mp 1106 41563 5506
mp 41317 5506 41564
intro 41565
gen 41566
mp 1108 5506 41567
intro 41568
dne 41569
mp 41290 5506 41570
intro 41571
gen 41572
mp 1111 5506 41573
intro 41574
dne 41575
intro 41576
gen 41577
gen 41578
mp 1145 41263 41579
intro 41580
= 7 22763
imp 41582 89
all 41583
imp 41584 89
+ 22768 5
= 486 41586
imp 41587 89
all 41588
imp 41589 89
imp 41590 89
imp 41585 41591
imp 41592 89
imp 41593 89
all 41594
imp 1072 89
all 41596
imp 41597 89
= 1342 293
imp 41599 89
all 41600
imp 41601 89
imp 41602 89
imp 282 41603
imp 41604 89
imp 41605 89
all 41606
imp 41607 89
all 41608
spec 310 423 5506
spec 41609 321 41610
spec 41598 5 41611
* 319 486
s 41613
= 7 41614
imp 41615 89
all 41616
imp 41617 89
* 1 41614
+ 41619 5
= 1063 41620
imp 41621 89
all 41622
imp 41623 89
imp 41624 89
imp 41618 41625
imp 41626 89
* 319 423
s 41628
= 184 41629
imp 41630 89
all 41631
imp 41632 89
* 1 41629
+ 41634 17
= 429 41635
imp 41636 89
all 41637
imp 41638 89
imp 41639 89
imp 41633 41640
imp 41641 89
= 7 41629
imp 41643 89
all 41644
imp 41645 89
+ 41634 5
= 429 41647
imp 41648 89
all 41649
imp 41650 89
imp 41651 89
imp 41646 41652
imp 41653 89
imp 41654 119
imp 41642 41655
* 322 429
s 41657
= 184 41658
imp 41659 89
all 41660
imp 41661 89
* 1 41658
+ 41663 17
= 486 41664
imp 41665 89
all 41666
imp 41667 89
imp 41668 89
imp 41662 41669
imp 41670 89
= 7 41658
imp 41672 89
all 41673
imp 41674 89
+ 41663 5
= 486 41676
imp 41677 89
all 41678
imp 41679 89
imp 41680 89
imp 41675 41681
imp 41682 89
imp 41683 119
imp 41671 41684
all 41685
* 258 486
s 41687
= 184 41688
imp 41689 89
all 41690
imp 41691 89
* 1 41688
+ 41693 17
= 1063 41694
imp 41695 89
all 41696
imp 41697 89
imp 41698 89
imp 41692 41699
imp 41700 89
= 7 41688
imp 41702 89
all 41703
imp 41704 89
+ 41693 5
= 1063 41706
imp 41707 89
all 41708
imp 41709 89
imp 41710 89
imp 41705 41711
imp 41712 89
imp 41713 119
imp 41701 41714
all 41715
all 41716
= 1342 379
imp 41718 89
all 41719
imp 41720 89
imp 41721 89
imp 377 41722
imp 41723 89
= 1342 391
imp 41725 89
all 41726
imp 41727 89
imp 41728 89
imp 390 41729
imp 41730 89
imp 41731 119
imp 41724 41732
all 41733
all 41734
all 41735
spec 404 321 5506
spec 41736 142 41737
spec 41717 17 41738
spec 41686 1 41739
spec 41656 5 41740
imp 41627 41654
imp 1890 41742
imp 1024 32958
all 41744
spec 41745 17 5506
spec 41743 1 41746
mp 2224 41747 5506
mp 41593 41748 5506
mp 40965 41741 41749
mp 24112 41750 5506
subst 41627 1 5 41751 5506
mp 22776 5506 41752
intro 41753
gen 41754
mp 41595 41612 41755
intro 41756
dne 41757
intro 41758
intro 41759
intro 41760
gen 41761
gen 41762
gen 41763
gen 41764
gen 41765
gen 41766
gen 41767
mp 1097 41581 41768
intro 41769
imp 801 569
imp 250 41771
all 41772
+ 5952 1
= 41774 5
imp 41775 89
all 41776
imp 41777 89
imp 41778 89
imp 41773 41779
imp 41780 89
imp 41781 89
imp 250 41782
imp 41783 89
imp 41784 89
all 41785
+ 2084 1
= 41787 5
imp 41788 89
all 41789
imp 41790 89
imp 41791 89
imp 765 41792
imp 41793 89
imp 41794 89
imp 250 41795
imp 41796 89
imp 41797 89
all 41798
imp 41799 89
spec 775 128 5506
spec 41800 5 41801
imp 1072 300
imp 485 41803
all 41804
all 41805
imp 41806 89
imp 1230 41807
imp 41808 89
imp 41809 89
all 41810
imp 41811 89
imp 41812 89
all 41813
imp 41814 89
imp 1039 992
imp 1024 41816
all 41817
all 41818
imp 41819 89
all 41820
imp 26443 569
imp 250 41822
all 41823
imp 1072 992
imp 485 41825
all 41826
all 41827
imp 41828 89
all 41829
imp 41830 89
imp 24659 41831
imp 41824 41832
imp 250 41833
imp 32957 992
imp 929 41835
all 41836
all 41837
imp 41838 89
all 41839
imp 41840 89
imp 39725 41841
imp 765 41842
imp 250 41843
all 41844
= 1473 937
imp 41846 89
all 41847
imp 41848 89
imp 41849 89
imp 935 41850
imp 41851 89
imp 41852 992
imp 929 41853
all 41854
all 41855
imp 41856 89
all 41857
imp 41858 89
imp 22813 41859
imp 765 41860
imp 250 41861
all 41862
all 41863
spec 1005 142 5506
spec 41864 127 41865
spec 41845 17 41866
spec 41834 1 41867
mp 250 41868 5506
mp 41773 41869 5506
= 2951 5952
imp 41871 89
all 41872
imp 41873 89
= 1542 2084
imp 41875 89
all 41876
imp 41877 89
imp 41791 24659
imp 41878 41879
imp 123 39725
imp 28020 41881
all 41882
spec 140 142 5506
spec 41883 13648 41884
spec 41880 1 41885
= 13648 13648
spec 41872 5 5506
refl 13648
law 41889
mp 41887 41888 41890
intro 41891
mp 41874 41886 41892
mp 41778 41893 5506
mp 26438 41870 41894
imp 32957 300
imp 1294 41896
all 41897
all 41898
imp 41899 89
imp 23276 41900
imp 41901 89
imp 41902 89
all 41903
imp 41904 89
imp 41905 89
all 41906
imp 41907 89
= 320 41221
imp 41909 89
all 41910
imp 41911 89
* 1 41221
+ 41913 142
= 5 41914
imp 41915 89
all 41916
imp 41917 89
imp 41918 89
imp 41912 41919
imp 41920 89
= 142 23514
imp 41922 89
all 41923
imp 41924 89
imp 41925 89
imp 23512 41926
imp 41927 89
= 127 23514
imp 41929 89
all 41930
imp 41931 89
imp 41932 89
imp 23512 41933
imp 41934 89
imp 41928 41935
imp 485 41936
all 41937
all 41938
imp 41939 89
imp 41921 41940
imp 41941 89
imp 41942 89
all 41943
imp 26443 849
imp 250 41945
all 41946
imp 30623 915
imp 250 41948
all 41949
* 424 142
s 41951
= 184 41952
imp 41953 89
all 41954
imp 41955 89
* 1 41952
+ 41957 17
= 5 41958
imp 41959 89
all 41960
imp 41961 89
imp 41962 89
imp 41956 41963
imp 41964 89
= 321 937
imp 41966 89
all 41967
imp 41968 89
imp 41969 89
imp 935 41970
imp 41971 89
imp 41972 951
imp 1294 41973
all 41974
all 41975
imp 41976 89
imp 41965 41977
imp 41978 89
imp 41979 89
all 41980
imp 41981 89
imp 762 41982
imp 41950 41983
imp 911 41984
imp 762 805
imp 250 41986
all 41987
= 5 24105
imp 41989 89
all 41990
imp 41991 89
imp 41992 89
imp 24103 41993
imp 41994 89
= 423 1032
imp 41996 89
all 41997
imp 41998 89
imp 41999 89
imp 1030 42000
imp 42001 89
= 127 1032
imp 42003 89
all 42004
imp 42005 89
imp 42006 89
imp 1030 42007
imp 42008 89
imp 42002 42009
imp 929 42010
all 42011
all 42012
imp 42013 89
imp 41995 42014
imp 42015 89
imp 42016 89
all 42017
imp 42018 89
imp 801 42019
imp 41988 42020
imp 797 42021
all 42022
spec 967 1 5506
spec 966 5 42024
spec 42023 127 42025
spec 41985 17 42026
mp 747 42027 5506
mp 41947 42028 5506
= 41787 17
imp 42030 89
all 42031
imp 42032 89
= 128 2084
imp 42034 89
all 42035
imp 42036 89
= 143 34377
imp 42038 89
all 42039
imp 42040 89
+ 34377 1
= 42042 5
imp 42043 89
all 42044
imp 42045 89
imp 42046 977
imp 42041 42047
imp 123 26438
imp 2955 42049
all 42050
spec 140 17 5506
spec 42051 5952 42052
spec 42048 5 42053
= 27533 5952
spec 42035 321 5506
spec 9001 321 9002
mp 42055 42056 42057
intro 42058
mp 42037 42054 42059
mp 42033 42060 5506
mp 132 42029 42061
= 4615 1388
imp 42063 89
all 42064
imp 42065 89
+ 1393 423
= 17 42067
imp 42068 89
all 42069
imp 42070 89
imp 42071 89
imp 42066 42072
imp 42073 89
imp 32980 300
imp 1382 42075
all 42076
all 42077
imp 42078 89
imp 42074 42079
imp 42080 89
imp 42081 89
all 42082
imp 42083 89
imp 42084 89
all 42085
imp 42086 89
spec 42085 1 5506
imp 1072 41935
imp 485 42089
all 42090
all 42091
imp 42092 89
imp 41921 42093
imp 42094 89
spec 41903 17 5506
mp 41921 5506 5506
= 321 22917
imp 42098 89
all 42099
imp 42100 89
imp 42101 89
imp 22916 42102
imp 42103 89
= 142 22917
imp 42105 89
all 42106
imp 42107 89
imp 42108 89
imp 22916 42109
imp 42110 89
imp 42104 42111
imp 28066 42112
= 321 1032
imp 42114 89
all 42115
imp 42116 89
imp 42117 89
imp 1030 42118
imp 42119 89
imp 42002 42120
imp 1382 42121
all 42122
spec 42123 5 5506
spec 42113 1 42124
mp 485 42125 5506
* 258 1063
s 42127
= 7 42128
imp 42129 89
all 42130
imp 42131 89
* 1 42128
+ 42133 5
= 1342 42134
imp 42135 89
all 42136
imp 42137 89
imp 42138 89
imp 42132 42139
imp 42140 89
imp 42141 42104
imp 28066 42142
imp 32980 42002
imp 1382 42144
all 42145
spec 42146 5 5506
spec 42143 1 42147
mp 485 42148 5506
mp 1072 42149 5506
mp 41928 42126 42150
intro 42151
intro 42152
gen 42153
gen 42154
mp 42092 42097 42155
intro 42156
mp 42095 42096 42157
intro 42158
mp 41905 42088 42159
intro 42160
intro 42161
mp 41939 5506 5506
intro 42163
intro 42164
mp 41941 5506 42165
intro 42166
dne 42167
mp 41939 42162 42168
intro 42169
intro 42097
intro 42171
mp 41941 5506 42172
intro 42173
dne 42174
mp 41921 42170 42175
intro 42176
mp 41942 42177 5506
mp 42087 5506 42178
intro 42179
gen 42180
mp 41944 42062 42181
intro 42182
dne 42183
mp 41908 5506 42184
intro 42185
gen 42186
mp 41821 41895 42187
intro 42188
dne 42189
intro 42190
mp 41778 5506 5506
intro 42192
intro 42193
mp 41780 5506 42194
intro 42195
dne 42196
mp 41778 42191 42197
intro 42198
mp 41773 5506 5506
intro 42200
intro 42201
mp 41780 5506 42202
intro 42203
dne 42204
mp 41773 42199 42205
intro 42206
mp 41781 5506 5506
intro 42208
intro 42209
mp 41783 5506 42210
intro 42211
dne 42212
mp 41781 42207 42213
intro 42214
mp 250 5506 5506
intro 42216
intro 42217
mp 41783 5506 42218
intro 42219
dne 42220
mp 250 42215 42221
intro 42222
mp 41784 42223 5506
mp 41815 5506 42224
intro 42225
gen 42226
mp 41786 41802 42227
intro 42228
dne 42229
gen 42230
gen 42231
gen 42232
gen 42233
mp 1056 41770 42234
intro 42235
imp 1039 41935
imp 2792 42237
all 42238
all 42239
imp 42240 89
all 42241
imp 42242 89
imp 762 42243
all 42244
spec 42244 5 5506
mp 3157 42246 27911
intro 42247
= 184 319
imp 42249 89
all 42250
imp 42251 89
imp 42252 42237
all 42253
all 42254
imp 42255 89
all 42256
imp 42257 89
imp 856 42258
imp 42244 42259
all 42260
imp 712 993
all 42262
all 42263
imp 42264 89
all 42265
imp 42266 89
imp 27864 42267
ind 42244
= 0 293
imp 42270 89
all 42271
imp 42272 89
imp 42273 89
imp 282 42274
imp 42275 89
imp 23521 42276
imp 712 42277
all 42278
all 42279
spec 42265 0 5506
mp 42280 42281 33568
intro 42282
intro 42283
mp 42268 42269 42284
mp 762 5506 5506
imp 1072 951
imp 8666 42287
all 42288
all 42289
imp 42290 89
all 42291
imp 42292 89
imp 22924 89
all 42294
imp 1039 89
all 42296
imp 42297 89
= 1063 293
imp 42299 89
all 42300
imp 42301 89
imp 42302 89
imp 282 42303
imp 42304 89
imp 42305 89
all 42306
imp 42307 89
all 42308
spec 310 321 5506
spec 42309 142 42310
spec 42298 5 42311
imp 32957 42009
imp 428 42313
all 42314
all 42315
imp 42316 89
all 42317
imp 42318 89
= 5 23734
imp 42320 89
all 42321
imp 42322 89
imp 42323 89
imp 23732 42324
imp 42325 89
imp 42120 42009
imp 1024 42327
all 42328
all 42329
imp 42330 89
imp 42326 42331
imp 42332 89
imp 42333 89
all 42334
imp 26443 2854
imp 250 42336
all 42337
= 5 23801
imp 42339 89
all 42340
imp 42341 89
imp 42342 89
imp 23799 42343
imp 42344 89
= 423 1065
imp 42346 89
all 42347
imp 42348 89
imp 42349 89
imp 1062 42350
imp 42351 89
= 127 1065
imp 42353 89
all 42354
imp 42355 89
imp 42356 89
imp 1062 42357
imp 42358 89
imp 42352 42359
imp 485 42360
all 42361
all 42362
imp 42363 89
imp 42345 42364
imp 42365 89
imp 42366 89
all 42367
imp 42368 89
imp 26443 42369
imp 42338 42370
imp 5566 42371
imp 762 5514
imp 250 42373
all 42374
= 5 22769
imp 42376 89
all 42377
imp 42378 89
imp 42379 89
imp 22767 42380
imp 42381 89
= 429 32950
imp 42383 89
all 42384
imp 42385 89
imp 42386 89
imp 32948 42387
imp 42388 89
= 127 32950
imp 42390 89
all 42391
imp 42392 89
imp 42393 89
imp 32948 42394
imp 42395 89
imp 42389 42396
imp 929 42397
all 42398
all 42399
imp 42400 89
imp 42382 42401
imp 42402 89
imp 42403 89
all 42404
imp 42405 89
imp 30623 42406
imp 42375 42407
imp 6100 42408
all 42409
= 486 937
imp 42411 89
all 42412
imp 42413 89
imp 42414 89
imp 935 42415
imp 42416 89
imp 42417 951
imp 929 42418
all 42419
all 42420
imp 42421 89
imp 925 42422
imp 42423 89
imp 42424 89
all 42425
imp 42426 89
imp 762 42427
imp 918 42428
imp 911 42429
all 42430
all 42431
spec 967 5 5506
spec 42432 127 42433
spec 42410 17 42434
spec 42372 1 42435
mp 797 42436 5506
= 8 429
imp 42438 89
all 42439
imp 42440 89
imp 42441 2854
imp 250 42442
spec 42443 1 5506
mp 250 42444 5506
imp 26438 123
imp 5810 42446
spec 140 1 5506
spec 139 127 42448
spec 42447 321 42449
mp 801 42450 5506
mp 5016 42451 5506
mp 30623 42445 42452
intro 42453
intro 42454
gen 42455
mp 808 42437 42456
= 6125 142
imp 42458 89
all 42459
imp 42460 89
imp 22813 123
imp 12442 42462
spec 139 423 42448
spec 42463 127 42464
imp 23951 24089
= 8 1063
imp 42467 89
all 42468
imp 42469 89
imp 1072 42470
all 42471
= 8 1342
imp 42473 89
all 42474
imp 42475 89
imp 41605 42476
all 42477
all 42478
spec 972 423 5506
spec 42479 321 42480
spec 42472 17 42481
spec 42466 1 42482
mp 22924 42483 5506
mp 42441 42465 42484
mp 42461 42485 5506
mp 801 42457 42486
imp 32980 42359
imp 2531 42488
all 42489
all 42490
imp 42491 89
all 42492
imp 42493 89
spec 42492 1 5506
= 5 321
imp 42496 89
= 423 41706
imp 42498 89
all 42499
imp 42500 89
imp 42501 89
imp 41705 42502
imp 42503 89
= 142 41706
imp 42505 89
all 42506
imp 42507 89
imp 42508 89
imp 41705 42509
imp 42510 89
imp 42504 42511
imp 28016 42512
= 321 32950
imp 42514 89
all 42515
imp 42516 89
imp 42517 89
imp 32948 42518
imp 42519 89
imp 42389 42520
imp 1294 42521
all 42522
spec 42523 5 5506
spec 42513 1 42524
mp 1024 42525 5506
* 258 1342
s 42527
= 7 42528
imp 42529 89
all 42530
imp 42531 89
* 1 42528
+ 42533 5
= 1473 42534
imp 42535 89
all 42536
imp 42537 89
imp 42538 89
imp 42532 42539
imp 42540 89
imp 42541 42504
imp 28016 42542
imp 33004 42389
imp 1294 42544
all 42545
spec 42546 5 5506
spec 42543 1 42547
mp 1024 42548 5506
mp 32957 42549 5506
mp 42120 42526 42550
intro 42551
spec 33095 321 33096
spec 33102 321 33103
mp 428 42554 5506
mp 23140 42553 42555
mp 42497 42556 5506
mp 1024 42552 42557
mp 42009 5506 42558
intro 42559
* 6 486
s 42561
= 184 42562
imp 42563 89
all 42564
imp 42565 89
* 1 42562
+ 42567 17
= 142 42568
imp 42569 89
all 42570
imp 42571 89
imp 42572 89
imp 42566 42573
imp 42574 89
subst 2623 5 321 5506 8729
* 424 1063
s 42577
= 7 42578
imp 42579 89
all 42580
imp 42581 89
* 1 42578
+ 42583 5
= 1342 42584
imp 42585 89
all 42586
imp 42587 89
imp 42588 89
imp 42582 42589
imp 42590 89
* 1386 486
s 42592
= 7 42593
imp 42594 89
all 42595
imp 42596 89
* 1 42593
+ 42598 5
= 142 42599
imp 42600 89
all 42601
imp 42602 89
imp 42603 89
imp 42597 42604
imp 42605 89
= 320 42578
imp 42607 89
all 42608
imp 42609 89
+ 42583 142
= 1342 42611
imp 42612 89
all 42613
imp 42614 89
imp 42615 89
imp 42610 42616
imp 42617 89
* 1386 1342
s 42619
= 1350 42620
imp 42621 89
all 42622
imp 42623 89
* 1 42620
+ 42625 321
= 1473 42626
imp 42627 89
all 42628
imp 42629 89
imp 42630 89
imp 42624 42631
imp 42632 89
= 7 42620
imp 42634 89
all 42635
imp 42636 89
+ 42625 5
= 1473 42638
imp 42639 89
all 42640
imp 42641 89
imp 42642 89
imp 42637 42643
imp 42644 89
imp 42645 11342
imp 42633 42646
* 1351 1473
s 42648
= 184 42649
imp 42650 89
all 42651
imp 42652 89
* 1 42649
+ 42654 17
= 1594 42655
imp 42656 89
all 42657
imp 42658 89
imp 42659 89
imp 42653 42660
imp 42661 89
= 7 42649
imp 42663 89
all 42664
imp 42665 89
+ 42654 5
= 1594 42667
imp 42668 89
all 42669
imp 42670 89
imp 42671 89
imp 42666 42672
imp 42673 89
imp 42674 119
imp 42662 42675
all 42676
* 258 1594
s 42678
= 184 42679
imp 42680 89
all 42681
imp 42682 89
* 1 42679
+ 42684 17
= 1557 42685
imp 42686 89
all 42687
imp 42688 89
imp 42689 89
imp 42683 42690
imp 42691 89
= 7 42679
imp 42693 89
all 42694
imp 42695 89
+ 42684 5
= 1557 42697
imp 42698 89
all 42699
imp 42700 89
imp 42701 89
imp 42696 42702
imp 42703 89
imp 42704 119
imp 42692 42705
all 42706
all 42707
= 1586 379
imp 42709 89
all 42710
imp 42711 89
imp 42712 89
imp 377 42713
imp 42714 89
= 1586 391
imp 42716 89
all 42717
imp 42718 89
imp 42719 89
imp 390 42720
imp 42721 89
imp 42722 119
imp 42715 42723
all 42724
all 42725
all 42726
spec 404 1063 5506
spec 42727 486 42728
spec 42708 321 42729
spec 42677 127 42730
spec 42647 1 42731
mp 42618 42732 5506
mp 42591 42733 5506
subst 42606 127 1 42734 5506
intro 42735
* 6 1342
s 42737
= 184 42738
imp 42739 89
all 42740
imp 42741 89
* 1 42738
+ 42743 17
= 1473 42744
imp 42745 89
all 42746
imp 42747 89
imp 42748 89
imp 42742 42749
imp 42750 89
subst 5515 321 5 42576 39304
subst 42751 5 321 42752 5506
mp 42591 42736 42753
subst 42575 321 5 42576 42754
mp 42009 5506 42755
intro 42756
mp 42497 42560 42757
intro 42758
dne 42759
intro 42760
intro 42761
gen 42762
gen 42763
mp 42316 42495 42764
intro 42765
intro 42766
mp 42330 5506 5506
intro 42768
intro 42769
mp 42332 5506 42770
intro 42771
dne 42772
mp 42330 42767 42773
intro 42774
mp 42326 5506 5506
intro 42776
intro 42777
mp 42332 5506 42778
intro 42779
dne 42780
mp 42326 42775 42781
intro 42782
mp 42333 42783 5506
mp 42494 5506 42784
intro 42785
gen 42786
mp 42335 42487 42787
intro 42788
dne 42789
mp 42319 5506 42790
intro 42791
gen 42792
mp 42295 42312 42793
intro 42794
dne 42795
mp 42293 5506 42796
intro 42797
gen 42798
mp 42242 42286 42799
intro 42800
dne 42801
intro 42802
imp 201 123
imp 27888 42804
spec 139 208 42448
spec 42805 17 42806
spec 117 1 5506
mp 117 42807 42808
mp 856 42809 5506
mp 762 42803 42810
intro 42811
intro 42812
gen 42813
mp 42261 42285 42814
mp 42245 42248 42815
intro 42816
intro 42817
intro 42818
gen 42819
gen 42820
gen 42821
gen 42822
mp 1006 42236 42823
intro 42824
mp 297 5506 5506
intro 42826
intro 42827
mp 299 5506 42828
intro 42829
dne 42830
+ 5 292
= 42832 142
spec 5808 292 5506
* 5 373
+ 17 42835
= 42836 1
subst 2944 142 293 5506 10538
spec 5914 292 5915
subst 42837 293 142 42838 42839
mp 42833 42834 42840
intro 42841
mp 5810 5506 42842
intro 42843
gen 42844
mp 296 42831 42845
intro 42846
dne 42847
intro 42848
gen 42849
gen 42850
gen 42851
gen 42852
mp 973 42825 42853
intro 42854
s 30687
* 42856 1
* 23728 17
s 42858
= 42857 42859
imp 42860 89
all 42861
imp 42862 89
imp 2701 42863
all 42864
imp 42865 89
all 42866
imp 219 805
imp 250 42868
all 42869
* 6 423
s 42871
* 42872 1
* 22710 17
s 42874
= 42873 42875
imp 42876 89
all 42877
imp 42878 89
imp 856 42879
all 42880
imp 42881 89
all 42882
imp 42883 89
imp 42870 42884
imp 797 42885
spec 873 17 5506
spec 42886 5 42887
mp 911 42888 5506
mp 918 42889 5506
= 5 23896
imp 42891 89
all 42892
imp 42893 89
imp 42894 89
imp 23895 42895
imp 42896 89
imp 1039 42009
imp 1024 42898
all 42899
all 42900
imp 42901 89
imp 42897 42902
imp 42903 89
imp 42904 89
all 42905
imp 42906 89
* 373 5
s 42908
* 372 321
+ 42910 17
* 42909 42911
+ 321 42912
= 42913 379
imp 42914 89
all 42915
imp 42916 89
imp 42917 89
imp 377 42918
imp 42919 89
* 23795 127
s 42921
* 23794 429
+ 42923 142
* 42922 42924
+ 429 42925
= 42926 937
imp 42927 89
all 42928
imp 42929 89
imp 42930 89
imp 935 42931
imp 42932 89
imp 944 42933
imp 929 42934
all 42935
all 42936
imp 42937 89
imp 42920 42938
imp 42939 89
s 283
* 277 142
+ 42942 5
* 42941 42943
+ 142 42944
spec 42905 42945 5506
= 25 372
imp 42947 89
all 42948
imp 42949 89
imp 136 33101
spec 190 5 5506
spec 42951 277 42952
= 143 372
imp 42954 89
all 42955
imp 42956 89
imp 26438 136
imp 23111 42958
spec 27897 127 27898
spec 42959 277 42960
mp 27930 42961 5506
+ 23678 1
= 42963 372
imp 42964 89
all 42965
imp 42966 89
= 143 23678
imp 42968 89
all 42969
imp 42970 89
* 51 321
= 2951 42972
imp 42973 89
all 42974
imp 42975 89
+ 42972 1
= 42977 5
imp 42978 89
all 42979
imp 42980 89
imp 42981 26438
imp 42976 42982
spec 28159 7724 28160
spec 42983 277 42984
= 127 7724
imp 11342 26438
spec 125 127 5506
spec 42987 7724 42988
= 1 23678
spec 56 127 5506
refl 7724
law 42992
subst 42990 7724 127 42991 42993
mp 42986 42989 42994
mp 42971 42985 42995
= 42977 327
imp 42997 89
all 42998
imp 42999 89
imp 26438 43000
imp 12186 43001
+ 7415 1
= 43003 506
imp 43004 89
all 43005
imp 43006 89
imp 123 43007
imp 12190 43008
all 43009
= 43003 163
imp 43011 89
all 43012
imp 43013 89
imp 123 43014
imp 911 43015
all 43016
all 43017
spec 172 51 5506
spec 43018 183 43019
spec 43010 127 43020
spec 43002 127 43021
mp 30584 43022 35924
spec 107 127 5506
mp 27344 43023 43024
mp 42967 42996 43025
mp 42957 42962 43026
mp 42950 42953 43027
mp 377 5506 43028
* 1 42943
+ 43030 142
* 43031 278
+ 43032 5
= 42945 43033
spec 42915 43031 5506
s 888
* 43036 42911
+ 321 43037
* 1 42911
+ 43039 321
* 43040 373
+ 43041 17
= 43038 43042
* 23728 1
s 43044
* 23727 423
+ 43046 5
* 43045 43047
+ 423 43048
* 1 43047
+ 43050 423
* 43051 23728
+ 43052 5
= 43049 43053
all 43054
* 23795 1
s 43056
* 23794 17
+ 43058 5
* 43057 43059
+ 17 43060
* 1 43059
+ 43062 17
* 43063 23795
+ 43064 5
= 43061 43065
all 43066
all 43067
spec 886 277 5506
spec 43068 142 43069
spec 43055 5 43070
spec 43043 1 43071
mp 43034 43035 43072
intro 43073
mp 42917 43029 43074
intro 43075
mp 42920 5506 43076
* 931 1
= 43078 42925
imp 43079 89
all 43080
imp 43081 89
* 22763 1
= 43083 5
imp 43084 89
all 43085
imp 43086 89
= 24167 22769
imp 43088 89
all 43089
imp 43090 89
imp 43091 89
imp 22767 43092
imp 43093 89
imp 43087 43094
imp 22776 43095
+ 43046 127
* 42859 43097
= 184 41614
imp 43099 89
all 43100
imp 43101 89
+ 41619 17
= 1063 43103
imp 43104 89
all 43105
imp 43106 89
imp 43107 89
imp 43102 43108
imp 43109 89
* 41614 1
= 43111 5
imp 43112 89
all 43113
imp 43114 89
+ 1063 5
= 43116 43103
imp 43117 89
all 43118
imp 43119 89
imp 43120 89
imp 43102 43121
imp 43122 89
imp 43115 43123
imp 43110 43124
all 43125
= 184 42128
imp 43127 89
all 43128
imp 43129 89
+ 42133 17
= 1342 43131
imp 43132 89
all 43133
imp 43134 89
imp 43135 89
imp 43130 43136
imp 43137 89
* 42128 1
= 43139 5
imp 43140 89
all 43141
imp 43142 89
+ 1342 5
= 43144 43131
imp 43145 89
all 43146
imp 43147 89
imp 43148 89
imp 43130 43149
imp 43150 89
imp 43143 43151
imp 43138 43152
all 43153
all 43154
= 1473 379
imp 43156 89
all 43157
imp 43158 89
imp 43159 89
imp 377 43160
imp 43161 89
+ 1473 5
= 43163 379
imp 43164 89
all 43165
imp 43166 89
imp 43167 89
imp 377 43168
imp 43169 89
imp 892 43170
imp 43162 43171
all 43172
all 43173
all 43174
spec 906 423 5506
spec 43175 321 43176
spec 43155 5 43177
spec 43126 1 43178
spec 43096 43098 43179
mp 944 43180 5506
= 43078 42922
imp 43182 89
all 43183
imp 43184 89
* 424 429
s 43186
* 43187 142
s 43188
= 43083 43189
imp 43190 89
all 43191
imp 43192 89
* 43189 5
= 43083 43194
imp 43195 89
all 43196
imp 43197 89
imp 43193 43198
= 43111 17
imp 43200 89
all 43201
imp 43202 89
= 43111 69
imp 43204 89
all 43205
imp 43206 89
imp 43203 43207
all 43208
spec 702 42856 5506
spec 43209 42859 43210
spec 43199 43097 43211
* 6 429
s 43213
* 43214 1
= 43215 43189
imp 43216 89
all 43217
imp 43218 89
imp 3686 43219
spec 43220 5 5506
mp 929 43221 5506
mp 43185 43212 43222
mp 43082 43181 43223
intro 43224
intro 43225
gen 43226
gen 43227
mp 42937 43077 43228
intro 43229
mp 42940 42946 43230
intro 43231
mp 42907 5506 43232
intro 43233
gen 43234
mp 42867 42890 43235
intro 43236
dne 43237
intro 43238
intro 43239
intro 43240
gen 43241
gen 43242
gen 43243
gen 43244
mp 968 42855 43245
intro 43246
mp 377 5506 5506
intro 43248
intro 43249
mp 385 5506 43250
intro 43251
dne 43252
mp 377 5506 43253
mp 383 5506 5506
intro 43255
intro 43256
mp 385 5506 43257
intro 43258
dne 43259
= 9074 23896
imp 43261 89
all 43262
imp 43263 89
= 43044 17
imp 43265 89
all 43266
+ 23800 142
= 1780 43268
imp 43269 89
all 43270
imp 43271 89
* 8 23728
+ 43273 127
= 9074 43274
spec 43270 8 5506
* 18 23795
+ 43277 142
= 9000 43278
* 5 23728
+ 43280 127
subst 5556 423 43281 5506 18675
* 17 23795
+ 43283 142
+ 43284 1
= 43285 43278
* 23795 5
= 1 43287
refl 43044
law 43289
subst 43288 43044 17 5506 43290
subst 2604 17 43044 43291 10541
+ 43284 43287
= 43293 1
* 1 20847
+ 2356 127
+ 37407 43296
+ 5 43297
+ 21188 43298
+ 43295 43299
+ 1 43300
= 1 43278
= 43278 1
+ 37407 2356
+ 5 43304
+ 21188 43305
+ 43295 43306
+ 1 43307
+ 43308 127
+ 37426 25325
+ 17 43310
+ 2437 43311
+ 38572 43312
+ 5 43313
+ 43314 142
= 43315 1
+ 43307 127
+ 1 43317
+ 43313 142
+ 5 43319
= 43320 8
= 43319 1
+ 43306 127
+ 43295 43323
+ 43312 142
+ 38572 43325
+ 38572 1
= 43326 43327
= 43325 1
+ 43305 127
+ 21188 43330
+ 43311 142
+ 2437 43332
= 43333 25289
= 43332 1
+ 43304 127
+ 5 43336
+ 43310 142
+ 17 43338
= 43339 25
+ 43310 1
+ 37426 25360
= 43341 43342
+ 37557 5
+ 43344 1
+ 37557 8
= 43345 43346
all 43347
spec 23 37407 5506
spec 43348 2356 43349
spec 43343 127 43350
refl 43337
law 43352
subst 43340 43336 43297 43351 43353
+ 43311 1
+ 17 43341
= 43355 43356
spec 40340 43304 40341
spec 43357 127 43358
subst 43335 43337 43298 43354 43359
refl 43331
law 43361
subst 43334 43330 43298 43360 43362
+ 43312 1
+ 2437 43355
= 43364 43365
spec 27669 43305 27670
spec 43366 127 43367
subst 43329 43331 43299 43363 43368
refl 43324
law 43370
subst 43328 43323 43299 43369 43371
+ 43313 1
+ 38572 43364
= 43373 43374
+ 38578 5
+ 43376 1
+ 38578 8
= 43377 43378
all 43379
spec 23 43295 5506
spec 43380 43306 43381
spec 43375 127 43382
subst 43322 43324 43300 43372 43383
refl 43318
law 43385
subst 43321 43317 43300 43384 43386
+ 43314 1
+ 5 43373
= 43388 43389
spec 23 1 5506
spec 22 43307 43391
spec 43390 127 43392
subst 43316 43318 43301 43387 43393
= 43278 10554
= 43277 1
+ 20847 321
+ 51 43397
* 13 43398
+ 26536 423
+ 51 43400
* 18776 43401
= 43402 1
+ 43295 21188
+ 1 43404
+ 43405 43305
+ 38572 2437
+ 5 43407
+ 43408 43311
= 43409 1
+ 43404 43305
+ 1 43411
+ 43407 43311
+ 5 43413
= 43414 8
+ 43407 1
+ 38572 25289
= 43416 43417
spec 43380 21188 43381
spec 43418 43305 43419
refl 43412
law 43421
subst 43415 43411 43307 43420 43422
+ 43408 1
+ 5 43416
= 43424 43425
spec 22 43404 43391
spec 43426 43305 43427
subst 43410 43412 43308 43423 43428
* 1 43398
* 5 43398
+ 43430 43431
* 5 43401
* 17 43401
+ 43433 43434
= 43435 1
+ 43405 43431
+ 43408 43434
= 43438 43424
= 43434 1
* 5 43397
+ 6846 43441
* 17 43400
+ 6848 43443
= 43444 1
+ 5 43441
+ 17 43443
= 43447 25
+ 26536 1
* 17 43449
+ 37426 70
= 43450 43451
spec 6874 20847 6875
spec 43452 321 43453
refl 43446
law 43455
subst 43448 43441 43304 43454 43456
+ 1 43443
= 43444 43458
refl 43442
law 43460
subst 43459 6846 5 6863 43461
subst 43445 43446 43305 43457 43462
spec 6870 43397 6876
subst 43440 43442 43305 43463 43464
refl 43437
law 43466
subst 43439 43431 43305 43465 43467
+ 1 43434
= 43435 43469
= 43433 1
* 1 43397
+ 52 43472
* 5 43400
+ 6846 43474
= 43475 1
+ 1 43472
+ 5 43474
= 43478 8
* 5 43449
+ 38572 59
= 43480 43481
spec 73 20847 40473
spec 43482 321 43483
refl 43477
law 43485
subst 43479 43472 43404 43484 43486
+ 1 43474
= 43475 43488
refl 43473
law 43490
subst 43489 52 1 35199 43491
subst 43476 43477 43405 43487 43492
spec 40485 43397 40486
subst 43471 43473 43405 43493 43494
refl 43432
law 43496
subst 43470 43430 43405 43495 43497
subst 43436 43437 43406 43468 43498
* 18776 1
+ 59 70
= 43500 43501
spec 80 1 5506
spec 79 5 43503
spec 43502 43398 43504
subst 43403 43432 43406 43499 43505
subst 43403 43406 43308 43429 43506
* 13 23728
* 18776 23795
= 43509 43500
= 23795 1
+ 43397 51
+ 43400 51
= 43513 1
+ 20847 36612
+ 26536 246
+ 51 43449
= 43516 43517
+ 26554 8
+ 26554 1
+ 5 43520
= 43519 43521
all 43522
spec 34 20847 5506
spec 43523 51 43524
spec 43518 321 43525
+ 20847 25831
+ 26536 13605
= 43528 43449
refl 43527
law 43530
subst 43529 25831 36612 36643 43531
+ 43400 1
+ 26536 1542
= 43533 43534
+ 26554 5
+ 43536 1
= 43537 43519
all 43538
spec 23 20847 5506
spec 43539 321 43540
spec 43535 51 43541
subst 43514 43527 43515 43532 43542
subst 43514 43515 43398 43526 43543
s 43397
= 1 43513
+ 43397 0
s 43547
+ 43400 0
s 43549
= 43550 208
add0 43397
law 43552
refl 43548
law 43554
subst 43551 43547 43397 43553 43555
addS 43397 0
law 43557
subst 43514 43548 43545 43556 43558
refl 43512
law 43560
subst 43546 43512 43545 43559 43561
= 23795 208
= 23794 1
* 25823 321
* 36612 423
= 43566 1
+ 321 20847
spec 36641 20847 36642
+ 42972 20847
* 51 423
+ 43571 26536
+ 1 26536
= 43572 43573
spec 56 321 5506
refl 43570
law 43576
subst 43574 42972 321 43575 43577
= 38529 38531
spec 36865 142 36866
spec 43579 321 43580
subst 43567 43570 43568 43578 43581
subst 43567 43568 43397 43569 43582
= 23794 24772
= 322 1
= 1 25831
= 25831 1
= 25502 208
add0 142
law 43589
refl 10562
law 43591
subst 43588 10561 142 43590 43592
addS 142 0
law 43594
subst 43587 10562 319 43593 43595
refl 10558
law 43597
subst 43586 10558 319 43596 43598
subst 43585 10558 25823 25834 43599
refl 23727
law 43601
subst 43584 319 25823 43600 43602
subst 43564 43565 43397 43583 43603
refl 23728
law 43605
subst 43563 23727 43397 43604 43606
subst 43511 43545 43512 43562 43607
subst 43511 43512 43398 43544 43608
refl 43508
law 43610
subst 43510 23728 43398 43609 43611
= 43277 23800
refl 43273
law 43614
subst 43613 8 13 18811 43615
subst 43396 43508 43399 43612 43616
subst 43396 43399 43308 43507 43617
refl 43274
law 43619
subst 43395 43273 43308 43618 43620
subst 43303 43309 43301 43394 43621
subst 43302 43274 43301 43622 43620
+ 43298 43405
+ 25325 142
+ 37426 43625
+ 17 43626
+ 43627 43408
= 43628 1
+ 21188 43297
+ 43295 43630
+ 1 43631
+ 5 43632
+ 2437 43626
+ 38572 43634
+ 5 43635
+ 17 43636
= 43637 1
+ 5 43631
+ 1 43639
+ 17 43635
+ 5 43641
= 43642 8
= 43641 1
+ 5 43630
+ 43295 43645
+ 17 43634
+ 38572 43647
= 43648 43327
+ 17 25289
+ 2437 25
= 43650 43651
spec 40327 21188 40328
spec 43652 43297 43653
refl 43646
law 43655
subst 43649 43645 43299 43654 43656
+ 17 43327
+ 38572 25
= 43658 43659
spec 40327 43295 40328
spec 43660 43630 43661
subst 43644 43646 43300 43657 43662
refl 43640
law 43664
subst 43643 43639 43300 43663 43665
spec 40327 1 40328
spec 32 43631 43667
subst 43638 43640 43301 43666 43668
+ 43297 43405
+ 5 43670
+ 43626 43408
+ 17 43672
= 43673 25
= 43672 1
+ 21188 43296
+ 43295 43676
+ 1 43677
+ 37407 43678
+ 2437 43625
+ 38572 43680
+ 5 43681
+ 37426 43682
= 43683 1
+ 37407 43677
+ 1 43685
+ 37426 43681
+ 5 43687
= 43688 8
= 43687 1
+ 37407 43676
+ 43295 43691
+ 37426 43680
+ 38572 43693
= 43694 43327
+ 37426 25289
+ 37426 1
+ 2437 43697
= 43696 43698
+ 37557 1
+ 5 43700
= 43346 43701
all 43702
spec 34 37407 5506
spec 43703 21188 43704
spec 43699 43296 43705
refl 43692
law 43707
subst 43695 43691 43630 43706 43708
+ 37426 43327
+ 38572 43697
= 43710 43711
spec 43703 43295 43704
spec 43712 43676 43713
subst 43690 43692 43631 43709 43714
refl 43686
law 43716
subst 43689 43685 43631 43715 43717
+ 37426 8
+ 5 43697
= 43719 43720
spec 43703 1 43704
spec 43721 43677 43722
subst 43684 43686 43632 43718 43723
+ 43296 43405
+ 37407 43725
+ 43625 43408
+ 37426 43727
= 43728 43697
= 43727 1
+ 43295 25252
+ 1 43731
+ 2356 43732
+ 38572 25254
+ 5 43734
+ 25325 43735
= 43736 1
+ 2356 43731
+ 1 43738
+ 25325 43734
+ 5 43740
= 43741 8
= 43740 1
+ 2356 25252
+ 43295 43744
+ 25325 25254
+ 38572 43746
= 43747 43327
+ 25325 25289
+ 2437 25360
= 43749 43750
+ 5 36908
= 27699 43752
all 43753
spec 34 2356 5506
spec 43754 21188 43755
spec 43751 127 43756
refl 43745
law 43758
subst 43748 43744 43676 43757 43759
+ 25325 43327
+ 38572 25360
= 43761 43762
spec 43754 43295 43755
spec 43763 25252 43764
subst 43743 43745 43677 43760 43765
refl 43739
law 43767
subst 43742 43738 43677 43766 43768
+ 25325 8
+ 5 25360
= 43770 43771
spec 43754 1 43755
spec 43772 43731 43773
subst 43737 43739 43678 43769 43774
+ 127 43405
+ 2356 43776
+ 142 43408
+ 25325 43778
= 43779 25360
= 43778 1
+ 127 43404
+ 1 43782
+ 142 43407
+ 5 43784
= 43785 8
= 43784 1
+ 43295 25303
+ 38572 27091
= 43789 43327
refl 43788
law 43791
subst 43790 25303 25252 25304 43792
+ 142 43327
+ 38572 143
= 43794 43795
spec 18752 43295 18753
spec 43796 21188 43797
subst 43787 43788 43731 43793 43798
refl 43783
law 43800
subst 43786 43782 43731 43799 43801
spec 18752 1 18753
spec 18717 43404 43803
subst 43781 43783 43732 43802 43804
refl 43777
law 43806
subst 43780 43776 43732 43805 43807
+ 43625 1
+ 25325 143
= 43809 43810
spec 27701 127 27702
spec 43811 43405 43812
subst 43730 43777 43733 43808 43813
subst 43730 43733 43678 43775 43814
refl 43726
law 43816
subst 43729 43725 43678 43815 43817
+ 43626 1
+ 37426 43809
= 43819 43820
spec 43348 43296 43349
spec 43821 43405 43822
subst 43675 43726 43679 43818 43823
subst 43675 43679 43632 43724 43824
refl 43671
law 43826
subst 43674 43670 43632 43825 43827
+ 43627 1
+ 17 43819
= 43829 43830
spec 40340 43297 40341
spec 43831 43405 43832
subst 43629 43671 43633 43828 43833
subst 43629 43633 43301 43669 43834
+ 43298 43044
+ 43627 43287
= 43837 43829
= 43287 1
* 43398 1
* 43401 5
= 43841 1
* 43397 1
+ 55 43843
* 43400 5
+ 408 43845
= 43846 1
+ 1 43843
+ 5 43845
= 43849 8
= 43845 1
+ 29585 638
* 26536 5
+ 43853 3113
= 43854 1
+ 43295 638
+ 38572 3113
= 43857 43327
refl 43856
law 43859
subst 43858 638 21188 25223 43860
= 43854 27646
= 43853 1
* 142 21188
* 321 2437
= 43865 1
* 6624 321
* 2356 1
* 5 638
= 43868 43869
spec 85 142 20903
spec 43870 321 43871
* 671 321
* 636 423
= 43874 24772
refl 43873
law 43876
subst 43875 671 6624 24900 43877
= 1 43874
spec 38268 1 38269
spec 25743 321 43880
subst 43879 43873 43864 43881 43877
subst 43866 43873 43867 43878 43882
subst 43866 43867 43295 43872 43883
* 321 3113
= 43885 638
refl 29586
law 43887
subst 43886 638 21188 25223 43888
spec 38743 1 38744
subst 43863 29586 43864 43889 43890
subst 43863 43864 43295 43884 43891
refl 43852
law 43893
subst 43862 29585 43295 43892 43894
subst 43855 43856 43404 43861 43895
* 43400 1
+ 38741 3115
= 43897 43898
* 43536 1
+ 38767 59
= 43900 43901
all 43902
spec 80 20847 5506
spec 43903 321 43904
spec 43899 1 43905
subst 43851 43852 43404 43896 43906
refl 43848
law 43908
subst 43850 43843 43404 43907 43909
+ 1 43845
= 43846 43911
refl 43844
law 43913
subst 43912 55 1 7723 43914
subst 43847 43848 43405 43910 43915
* 43401 1
+ 55 43897
= 43917 43918
spec 36865 43397 36866
spec 43919 1 43920
subst 43842 43844 43405 43916 43921
= 43287 64
subst 43923 23728 43398 43609 43290
subst 43839 43840 43405 43922 43924
refl 43836
law 43926
subst 43838 43044 43405 43925 43927
+ 1 43287
= 43293 43929
= 43284 1
= 43284 10554
= 43283 1
= 43283 70
refl 43280
law 43935
subst 43934 23728 43398 43609 43936
subst 43933 43431 43305 43465 43937
refl 43281
law 43939
subst 43932 43280 43305 43938 43940
subst 43931 43330 43298 43360 43941
+ 43281 43044
refl 43943
law 43944
subst 43930 43281 43298 43942 43945
subst 43294 43836 43624 43928 43946
subst 43294 43624 43301 43835 43947
subst 43294 43301 43274 43623 43948
subst 43286 43044 17 43292 43949
subst 43279 43281 423 43282 43950
mp 43275 43276 43951
intro 43952
mp 43272 5506 43953
intro 43954
gen 43955
mp 43267 5506 43956
intro 43957
dne 43958
mp 43264 5506 43959
intro 43960
gen 43961
mp 382 43260 43962
intro 43963
dne 43964
mp 897 43254 43965
intro 43966
intro 43967
intro 43968
gen 43969
gen 43970
gen 43971
gen 43972
gen 43973
mp 907 43247 43974
intro 43975
* 1007 2734
+ 127 43977
= 43978 1
* 127 127
* 17 43980
* 1 43981
+ 17 2874
+ 5 43983
+ 43982 43984
+ 29637 43985
+ 28458 43986
+ 64 43987
* 5 2734
+ 43989 127
* 43990 319
+ 43991 17
= 1 43992
= 43992 1
+ 43982 43983
+ 29637 43995
+ 28458 43996
+ 64 43997
+ 43998 5
* 142 142
* 127 44000
* 5 44001
+ 127 3248
+ 44002 44003
+ 29551 44004
+ 37436 44005
+ 16067 44006
+ 44007 17
= 44008 1
+ 43997 5
+ 64 44010
+ 44006 17
+ 16067 44012
= 44013 38119
= 44012 1
+ 43996 5
+ 28458 44016
+ 44005 17
+ 37436 44018
= 44019 37464
= 44018 1
+ 43995 5
+ 29637 44022
+ 44004 17
+ 29551 44024
+ 29551 1
= 44025 44026
= 44024 1
+ 43983 5
+ 43982 44029
+ 44003 17
+ 44002 44031
+ 44002 1
= 44032 44033
= 44031 1
+ 5 2874
+ 17 44036
+ 127 25
+ 17 128
= 44038 44039
spec 18718 5 18719
spec 44040 2874 44041
+ 17 38097
+ 3248 17
+ 127 44044
= 44045 128
spec 20883 5 20884
refl 44043
law 44048
subst 44046 38097 44036 44047 44049
+ 44003 1
+ 127 20881
= 44051 44052
spec 18765 2874 18766
spec 44053 5 44054
subst 44035 44043 44037 44050 44055
subst 44035 44037 43984 44042 44056
refl 44030
law 44058
subst 44034 44029 43984 44057 44059
+ 44004 1
+ 44002 44051
= 44061 44062
* 321 321
* 142 44064
* 17 44065
+ 44066 5
+ 44067 1
+ 44066 8
= 44068 44069
all 44070
spec 23 43982 5506
spec 44071 43983 44072
spec 44063 5 44073
subst 44028 44030 43985 44060 44074
refl 44023
law 44076
subst 44027 44022 43985 44075 44077
+ 44005 1
+ 29551 44061
= 44079 44080
* 17 20847
+ 44082 5
+ 44083 1
+ 44082 8
= 44084 44085
all 44086
spec 23 29637 5506
spec 44087 43995 44088
spec 44081 5 44089
subst 44021 44023 43986 44078 44090
refl 44017
law 44092
subst 44020 44016 43986 44091 44093
+ 44006 1
+ 37436 44079
= 44095 44096
spec 37836 43996 37837
spec 44097 5 44098
subst 44015 44017 43987 44094 44099
refl 44011
law 44101
subst 44014 44010 43987 44100 44102
+ 44007 1
+ 16067 44095
= 44104 44105
spec 38995 43997 38996
spec 44106 5 44107
subst 44009 44011 43988 44103 44108
= 43992 42
= 43991 1
+ 29637 17
+ 64 44112
* 44113 10551
+ 29551 127
+ 16067 44115
* 44116 25823
= 44117 1
+ 64 28458
+ 44119 43996
+ 16067 37436
+ 44121 1
+ 16067 37464
= 44122 44123
spec 38995 28458 38996
spec 44124 43996 44125
* 64 10551
* 44112 10551
+ 44127 44128
* 16067 25823
* 44115 25823
+ 44130 44131
= 44132 1
+ 44119 44128
+ 44121 44131
= 44135 44122
= 44131 1
+ 29637 43982
+ 44138 43983
+ 29551 44002
+ 44140 1
+ 29551 44033
= 44141 44142
spec 44087 43982 44088
spec 44143 43983 44144
* 29637 10551
* 17 10551
+ 44146 44147
* 29551 25823
* 127 25823
+ 44149 44150
= 44151 1
+ 44138 44147
+ 44140 44150
= 44154 44141
= 44150 1
+ 6848 2874
+ 8364 3248
= 44158 20882
refl 44157
law 44160
subst 44159 6848 17 8366 44161
* 127 246
+ 8364 601
= 44163 44164
spec 25296 51 25297
spec 44165 127 44166
subst 44156 44157 43983 44162 44167
refl 44153
law 44169
subst 44155 44147 43983 44168 44170
+ 1 44150
= 44151 44172
= 44149 1
* 29637 51
* 29637 127
+ 44175 44176
* 29551 51
* 29551 142
+ 44178 44179
= 44180 1
+ 29637 44176
+ 29551 44179
= 44183 44026
= 44179 1
* 2874 127
* 1 44186
* 3248 142
* 5 44188
= 44189 59
spec 29687 127 29688
refl 44187
law 44192
subst 44190 44186 43981 44191 44193
* 29551 1
* 5 29685
= 44195 44196
spec 85 2874 20903
spec 44197 127 44198
subst 44185 44187 43982 44194 44199
refl 44182
law 44201
subst 44184 44176 43982 44200 44202
+ 1 44179
= 44180 44204
spec 53 29637 5506
refl 44177
law 44207
subst 44205 44175 29637 44206 44208
subst 44181 44182 44138 44203 44209
* 29551 246
+ 44178 44195
= 44211 44212
* 44082 8
* 44082 5
* 44082 1
+ 44215 44216
= 44214 44217
all 44218
spec 74 29637 5506
spec 44219 51 44220
spec 44213 127 44221
subst 44174 44177 44138 44210 44222
refl 44148
law 44224
subst 44173 44146 44138 44223 44225
subst 44152 44153 44139 44171 44226
* 44115 1
+ 44195 601
= 44228 44229
* 44083 1
+ 44216 59
= 44231 44232
all 44233
spec 80 29637 5506
spec 44234 17 44235
spec 44230 10551 44236
subst 44137 44148 44139 44227 44237
subst 44137 44139 43996 44145 44238
refl 44134
law 44240
subst 44136 44128 43996 44239 44241
+ 1 44131
= 44132 44243
= 44130 1
* 64 51
+ 44246 28478
* 16067 51
+ 44248 38056
= 44249 1
+ 64 28478
+ 16067 38056
= 44252 38119
refl 44251
law 44254
subst 44253 28478 28458 28479 44255
+ 1 38056
= 44249 44257
spec 53 64 5506
refl 44247
law 44260
subst 44258 44246 64 44259 44261
subst 44250 44251 44119 44256 44262
* 16067 246
+ 44248 20945
= 44264 44265
spec 38958 51 38959
spec 44266 127 44267
subst 44245 44247 44119 44263 44268
refl 44129
law 44270
subst 44244 44127 44119 44269 44271
subst 44133 44134 44120 44242 44272
* 44116 1
+ 20945 44228
= 44274 44275
spec 38101 44112 38102
spec 44276 10551 44277
subst 44118 44129 44120 44273 44278
subst 44118 44120 43998 44126 44279
* 44113 258
* 44116 319
= 44282 44274
refl 44281
law 44284
subst 44283 258 10551 10575 44285
* 1 319
= 43991 44287
= 43990 1
+ 64 29637
+ 44290 17
+ 16067 29551
+ 44292 1
+ 16067 44026
= 44293 44294
spec 38995 29637 38996
spec 44295 17 44296
= 43990 9000
= 43989 1
* 1 44036
* 5 25
+ 16067 59
= 44301 44302
spec 73 5 40473
spec 44303 2874 44304
= 43989 59
= 2734 1
= 2734 42
refl 876
law 44309
subst 44308 786 2874 20935 44310
subst 44307 38097 44036 44047 44311
refl 879
law 44313
subst 44306 876 44036 44312 44314
subst 44299 44300 44290 44305 44315
refl 880
law 44317
subst 44298 879 44290 44316 44318
subst 44289 44291 44113 44297 44319
refl 881
law 44321
subst 44288 880 44113 44320 44322
subst 44111 44281 44114 44286 44323
subst 44111 44114 43998 44280 44324
refl 882
law 44326
subst 44110 881 43998 44325 44327
subst 43994 43999 43988 44109 44328
subst 43993 882 43988 44329 44327
+ 43982 44036
+ 29637 44331
+ 28458 44332
+ 64 44333
+ 17 44334
+ 17 3248
+ 44002 44336
+ 29551 44337
+ 37436 44338
+ 16067 44339
+ 127 44340
= 44341 1
+ 17 44333
+ 64 44343
+ 127 44339
+ 16067 44345
= 44346 38119
= 44345 1
+ 17 44332
+ 28458 44349
+ 127 44338
+ 37436 44351
= 44352 37464
= 44351 1
+ 17 44331
+ 29637 44355
+ 127 44337
+ 29551 44357
= 44358 44026
= 44357 1
+ 43982 44037
+ 127 44336
+ 44002 44362
= 44363 44033
refl 44361
law 44365
subst 44364 44037 43984 44042 44366
+ 127 44033
+ 44002 128
= 44368 44369
spec 18718 43982 18719
spec 44370 44036 44371
subst 44360 44361 43985 44367 44372
refl 44356
law 44374
subst 44359 44355 43985 44373 44375
+ 127 44026
+ 29551 128
= 44377 44378
spec 18718 29637 18719
spec 44379 44331 44380
subst 44354 44356 43986 44376 44381
refl 44350
law 44383
subst 44353 44349 43986 44382 44384
+ 127 37464
+ 37436 128
= 44386 44387
spec 18718 28458 18719
spec 44388 44332 44389
subst 44348 44350 43987 44385 44390
refl 44344
law 44392
subst 44347 44343 43987 44391 44393
+ 127 38119
+ 16067 128
= 44395 44396
spec 18718 64 18719
spec 44397 44333 44398
subst 44342 44344 43988 44394 44399
= 43978 128
= 43977 1
+ 1 533
+ 51 44403
* 44404 44036
+ 5 20845
+ 51 44406
* 44407 44336
= 44408 1
+ 28458 44138
+ 64 44410
+ 44036 44411
+ 37436 44140
+ 16067 44413
+ 44336 44414
= 44415 1
+ 43982 2874
+ 29637 44417
+ 28458 44418
+ 64 44419
+ 5 44420
+ 44002 3248
+ 29551 44422
+ 37436 44423
+ 16067 44424
+ 17 44425
= 44426 1
+ 5 44419
+ 64 44428
+ 17 44424
+ 16067 44430
= 44431 38119
= 44430 1
+ 5 44418
+ 28458 44434
+ 17 44423
+ 37436 44436
= 44437 37464
= 44436 1
+ 5 44417
+ 29637 44440
+ 17 44422
+ 29551 44442
= 44443 44026
+ 17 44033
+ 44002 25
= 44445 44446
spec 40327 43982 40328
spec 44447 2874 44448
refl 44441
law 44450
subst 44444 44440 44331 44449 44451
+ 17 44026
+ 29551 25
= 44453 44454
spec 40327 29637 40328
spec 44455 44417 44456
subst 44439 44441 44332 44452 44457
refl 44435
law 44459
subst 44438 44434 44332 44458 44460
+ 17 37464
+ 37436 25
= 44462 44463
spec 40327 28458 40328
spec 44464 44418 44465
subst 44433 44435 44333 44461 44466
refl 44429
law 44468
subst 44432 44428 44333 44467 44469
+ 17 38119
+ 16067 25
= 44471 44472
spec 40327 64 40328
spec 44473 44419 44474
subst 44427 44429 44334 44470 44475
+ 2874 44411
+ 5 44477
+ 3248 44414
+ 17 44479
= 44480 25
= 44479 1
+ 2874 44410
+ 64 44483
+ 3248 44413
+ 16067 44485
= 44486 38119
= 44485 1
+ 2874 44138
+ 28458 44489
+ 3248 44140
+ 37436 44491
= 44492 37464
= 44491 1
+ 2874 43982
+ 29637 44495
+ 3248 44002
+ 29551 44497
= 44498 44026
spec 20883 43982 20884
refl 44496
law 44501
subst 44499 44495 44417 44500 44502
+ 3248 44026
+ 29551 20881
= 44504 44505
+ 20847 8
+ 5 21170
= 44507 44508
all 44509
spec 34 2874 5506
spec 44510 29637 44511
spec 44506 43982 44512
subst 44494 44496 44418 44503 44513
refl 44490
law 44515
subst 44493 44489 44418 44514 44516
+ 3248 37464
+ 37436 20881
= 44518 44519
spec 44510 28458 44511
spec 44520 44138 44521
subst 44488 44490 44419 44517 44522
refl 44484
law 44524
subst 44487 44483 44419 44523 44525
+ 3248 38119
+ 16067 20881
= 44527 44528
spec 44510 64 44511
spec 44529 44410 44530
subst 44482 44484 44420 44526 44531
refl 44478
law 44533
subst 44481 44477 44420 44532 44534
+ 44336 1
+ 17 20881
= 44536 44537
spec 40340 2874 40341
spec 44538 44411 44539
subst 44416 44478 44421 44535 44540
subst 44416 44421 44334 44476 44541
* 51 44036
* 44403 44036
+ 44543 44544
* 51 44336
* 44406 44336
+ 44546 44547
= 44548 1
+ 44036 44544
+ 44336 44547
= 44551 44536
= 44547 1
+ 28458 43982
+ 44290 44554
+ 37436 44002
+ 44292 44556
= 44557 1
+ 29637 44554
+ 64 44559
+ 29551 44556
+ 16067 44561
= 44562 38119
+ 29551 37464
+ 37436 44026
= 44564 44565
+ 44082 1
+ 5 44567
= 44085 44568
all 44569
spec 34 29637 5506
spec 44570 28458 44571
spec 44566 43982 44572
refl 44560
law 44574
subst 44563 44559 44410 44573 44575
spec 44295 44554 44296
subst 44558 44560 44411 44576 44577
* 533 44036
+ 44300 44579
* 5 44336
* 20845 44336
+ 44581 44582
= 44583 1
+ 44290 44579
+ 44292 44582
= 44586 44293
= 44582 1
* 533 2874
+ 28461 44589
* 20845 3248
+ 28462 44591
= 44592 1
+ 28458 44589
+ 37436 44591
= 44595 37464
= 44591 1
* 127 2874
* 1 44598
* 142 3248
* 5 44600
= 44601 59
= 44600 1
* 786 127
* 2733 142
= 44605 6624
refl 44604
law 44607
subst 44606 786 2874 20935 44608
= 1 44605
* 142 601
= 29625 44611
spec 25744 17 25745
spec 44612 127 44613
subst 44610 44604 44598 44614 44608
subst 44603 44604 44186 44609 44615
subst 44603 44186 43981 44191 44616
refl 44599
law 44618
subst 44602 44598 43981 44617 44619
spec 25732 2874 25733
subst 44597 44599 43982 44620 44621
refl 44594
law 44623
subst 44596 44589 43982 44622 44624
+ 1 44591
= 44592 44626
refl 44590
law 44628
subst 44627 28461 28458 28471 44629
subst 44593 44594 44554 44625 44630
* 20845 25
+ 28462 25730
= 44632 44633
* 2864 8
* 2864 5
* 2864 1
+ 44636 44637
= 44635 44638
all 44639
spec 74 533 5506
spec 44640 5 44641
spec 44634 2874 44642
subst 44588 44590 44554 44631 44643
refl 44585
law 44645
subst 44587 44579 44554 44644 44646
+ 1 44582
= 44583 44648
refl 44580
law 44650
subst 44649 44300 44290 44305 44651
subst 44584 44585 44555 44647 44652
* 44406 1
+ 59 25730
= 44654 44655
spec 79 533 43503
spec 44656 44036 44657
subst 44553 44580 44555 44653 44658
subst 44553 44555 44411 44578 44659
refl 44550
law 44661
subst 44552 44544 44411 44660 44662
+ 1 44547
= 44548 44664
= 44546 1
* 51 2874
+ 408 44667
* 51 3248
+ 7415 44669
= 44670 1
+ 5 44667
+ 17 44669
= 44673 25
spec 56 2874 5506
refl 44672
law 44676
subst 44674 44667 2874 44675 44677
+ 1 44669
= 44670 44679
refl 44668
law 44681
subst 44680 408 5 38176 44682
subst 44671 44672 44036 44678 44683
* 51 25
+ 7415 55
= 44685 44686
spec 38031 5 38032
spec 44687 2874 44688
subst 44666 44668 44036 44684 44689
refl 44545
law 44691
subst 44665 44543 44036 44690 44692
subst 44549 44550 44412 44663 44693
* 44407 1
+ 55 44654
= 44695 44696
spec 36865 44403 36866
spec 44697 44036 44698
subst 44409 44545 44412 44694 44699
subst 44409 44412 44334 44542 44700
* 44404 876
* 44407 2734
= 44703 44695
refl 44702
law 44705
subst 44704 876 44036 44312 44706
* 1 2734
= 43977 44708
= 1007 1
+ 44403 51
+ 44406 51
= 44712 1
+ 51 533
+ 1 44714
+ 5 246
= 44716 36560
spec 34 1 5506
spec 33 51 44718
spec 44717 533 44719
+ 533 51
+ 1 44721
+ 20845 51
+ 5 44723
= 44724 8
+ 20845 1
+ 1 20845
= 44726 44727
spec 15 533 5506
spec 44728 51 44729
refl 44722
law 44731
subst 44725 44721 44714 44730 44732
+ 44406 1
+ 5 44726
= 44734 44735
spec 22 533 43391
spec 44736 51 44737
subst 44713 44722 44715 44733 44738
subst 44713 44715 44404 44720 44739
s 44403
= 1 44712
+ 44403 0
s 44743
+ 44406 0
s 44745
= 44746 208
add0 44403
law 44748
refl 44744
law 44750
subst 44747 44743 44403 44749 44751
addS 44403 0
law 44753
subst 44713 44744 44741 44752 44754
refl 44711
law 44756
subst 44742 44711 44741 44755 44757
= 1007 208
= 327 1
* 10551 1
* 25823 5
= 44762 1
+ 55 601
+ 408 669
= 44765 1
+ 1 601
+ 5 669
= 44768 8
refl 44767
law 44770
subst 44769 601 533 25736 44771
+ 1 669
= 44765 44773
refl 44764
law 44775
subst 44774 55 1 7723 44776
subst 44766 44767 44403 44772 44777
* 25823 1
+ 55 671
= 44779 44780
spec 36865 127 36866
spec 44781 1 44782
subst 44763 44764 44403 44778 44783
= 327 64
refl 263
law 44786
subst 44785 258 10551 10575 44787
subst 44760 44761 44403 44784 44788
refl 875
law 44790
subst 44759 263 44403 44789 44791
subst 44710 44741 44711 44758 44792
subst 44710 44711 44404 44740 44793
refl 877
law 44795
subst 44709 875 44404 44794 44796
subst 44402 44702 44405 44707 44797
subst 44402 44405 44334 44701 44798
refl 878
law 44800
subst 44401 877 44334 44799 44801
subst 43979 44335 43988 44400 44802
subst 43979 43988 882 44330 44803
gen 44804
gen 44805
gen 44806
gen 44807
mp 887 43976 44808
intro 44809
imp 856 42863
all 44811
imp 44812 89
all 44813
imp 44814 89
imp 219 44815
all 44816
spec 44816 1 5506
mp 107 44818 27873
intro 44819
imp 262 42863
all 44821
imp 44822 89
all 44823
imp 44824 89
imp 315 44825
imp 44816 44826
all 44827
imp 1668 865
all 44829
imp 44830 89
all 44831
imp 44832 89
imp 112 44833
ind 44816
s 30632
* 44836 1
* 278 0
s 44838
= 44837 44839
imp 44840 89
all 44841
imp 44842 89
imp 1668 44843
all 44844
spec 44831 0 5506
mp 44845 44846 24642
intro 44847
intro 44848
mp 44834 44835 44849
spec 42805 5 42806
mp 117 44851 42808
mp 315 44852 5506
mp 219 5506 44853
* 23795 17
s 44855
= 42873 44856
imp 44857 89
all 44858
imp 44859 89
imp 10721 44860
all 44861
imp 44862 89
all 44863
imp 44864 89
* 817 5
= 44866 43045
imp 44867 89
all 44868
imp 44869 89
imp 44870 89
all 44871
* 931 5
= 44873 43057
imp 44874 89
all 44875
imp 44876 89
imp 44877 89
all 44878
imp 44879 89
imp 2701 44880
imp 27344 44881
imp 42338 44882
imp 5566 44883
imp 30623 5514
imp 250 44885
all 44886
* 1026 5
s 43083
= 44888 44889
imp 44890 89
all 44891
imp 44892 89
imp 44893 89
all 44894
imp 44895 89
imp 315 44896
imp 5810 44897
imp 44887 44898
imp 6100 44899
all 44900
imp 801 5555
imp 250 44902
all 44903
* 1058 5
* 41688 1
s 44906
= 44905 44907
imp 44908 89
all 44909
imp 44910 89
imp 44911 89
all 44912
imp 44913 89
imp 315 44914
imp 812 44915
imp 44904 44916
imp 6122 44917
all 44918
all 44919
spec 833 127 5506
spec 44920 17 44921
spec 44901 17 44922
spec 44884 5 44923
mp 797 44924 5506
mp 808 44925 5506
spec 107 17 5506
mp 27289 44926 44927
mp 1080 44928 5506
* 43187 17
s 44930
= 43215 44931
imp 44932 89
all 44933
imp 44934 89
imp 4076 44935
all 44936
imp 44937 89
all 44938
imp 44939 89
* 42562 1
* 42593 17
s 44942
= 44941 44943
imp 44944 89
all 44945
imp 44946 89
imp 3911 44947
all 44948
imp 44949 89
all 44950
imp 44951 89
* 142 44931
+ 44953 17
* 43187 44954
s 44955
= 43215 44956
imp 44957 89
all 44958
imp 44959 89
imp 4076 44960
all 44961
* 17 43045
+ 44963 1
spec 44950 44964 5506
* 1058 1
= 44966 5
imp 44967 89
all 44968
imp 44969 89
s 43287
* 42922 44971
* 127 44971
+ 44973 5
* 23795 44974
s 44975
= 1 44956
* 43187 1
s 44978
* 142 44979
+ 44980 1
* 43187 44981
s 44982
* 43189 44979
= 44983 44984
* 42593 1
s 44986
* 5 44987
+ 44988 1
* 42593 44989
s 44990
* 42593 5
s 44992
* 44993 44987
= 44991 44994
all 44995
spec 844 23795 5506
spec 44996 127 44997
spec 44985 5 44998
refl 44976
law 45000
subst 44977 44976 44972 44999 45001
imp 5151 89
* 43189 44931
= 43215 45004
imp 45005 89
all 45006
imp 45007 89
* 42593 321
s 45009
= 44966 45010
imp 45011 89
all 45012
imp 45013 89
* 45010 5
= 44966 45015
imp 45016 89
all 45017
imp 45018 89
imp 45014 45019
= 43139 17
imp 45021 89
all 45022
imp 45023 89
= 43139 69
imp 45025 89
all 45026
imp 45027 89
imp 45024 45028
all 45029
* 208 423
s 45031
spec 702 45032 5506
spec 45030 42922 45033
spec 45020 44971 45034
= 44941 45010
imp 45036 89
all 45037
imp 45038 89
imp 3686 45039
spec 45040 1 5506
spec 224 142 24090
spec 756 142 24092
mp 4076 45043 5506
mp 26443 45042 45044
mp 45003 45045 5506
mp 2742 45041 45046
mp 43219 45035 45047
mp 45008 5506 45048
intro 45049
* 42593 127
s 45051
* 45010 45052
= 44941 45053
imp 45054 89
all 45055
imp 45056 89
subst 586 1 142 5506 6613
* 424 486
s 45059
* 45060 1
= 45061 5
imp 45062 89
all 45063
imp 45064 89
* 44971 42922
= 1 45004
* 43189 1
* 1 43189
= 45068 45069
spec 66 42922 5506
spec 45070 44971 45071
refl 44972
law 45073
subst 45067 44972 45066 45072 45074
* 41658 1
= 45076 44931
imp 45077 89
all 45078
imp 45079 89
= 45061 45052
imp 45081 89
all 45082
imp 45083 89
* 45052 5
= 45061 45085
imp 45086 89
all 45087
imp 45088 89
imp 45084 45089
* 1386 1063
s 45091
* 45092 1
= 45093 17
imp 45094 89
all 45095
imp 45096 89
= 45093 69
imp 45098 89
all 45099
imp 45100 89
imp 45097 45101
all 45102
spec 702 41629 5506
spec 45103 44971 45104
spec 45090 42922 45105
* 41629 17
= 45107 44971
spec 45078 17 5506
mp 45108 45109 5506
intro 45110
mp 45080 45106 45111
subst 45065 45066 44972 45075 45112
subst 45057 142 1 45058 45113
mp 45008 5506 45114
intro 45115
mp 45003 45050 45116
intro 45117
dne 45118
subst 44970 44972 44976 45002 45119
intro 45120
gen 45121
mp 44962 44965 45122
intro 45123
mp 44952 5506 45124
intro 45125
gen 45126
mp 44869 5506 45127
intro 45128
dne 45129
mp 44940 5506 45130
intro 45131
gen 45132
mp 44872 44929 45133
intro 45134
dne 45135
mp 44865 5506 45136
intro 45137
gen 45138
mp 44814 44854 45139
intro 45140
dne 45141
intro 45142
intro 45143
gen 45144
mp 44828 44850 45145
mp 44817 44820 45146
intro 45147
intro 45148
gen 45149
gen 45150
mp 874 44810 45151
intro 45152
s 163
* 17 45154
+ 45155 5
* 127 45156
s 45157
= 45158 1
* 17 17
* 5 45160
* 1 45161
+ 6854 16067
+ 45162 45163
+ 51 45164
s 786
* 45166 45154
= 1 45167
= 45167 1
+ 51 16067
+ 51 6854
* 45170 45171
+ 51 2874
+ 51 2562
* 45173 45174
= 45175 1
+ 45162 16067
+ 45171 45177
* 5 43981
+ 45179 2874
+ 45174 45180
= 45181 1
+ 6854 45177
+ 51 45183
+ 2562 45180
+ 51 45185
= 45186 246
+ 45179 1
+ 2562 45188
+ 45179 40416
= 45189 45190
+ 2869 8
+ 2869 1
+ 5 45193
= 45192 45194
all 45195
spec 34 6854 5506
spec 45196 45162 45197
spec 45191 16067 45198
refl 45184
law 45200
subst 45187 45183 45164 45199 45201
+ 45174 1
+ 51 40416
= 45203 45204
spec 36562 6854 36563
spec 45205 45177 45206
subst 45182 45184 45165 45202 45207
* 51 45171
* 16067 45171
+ 45209 45210
* 51 45174
* 2874 45174
+ 45212 45213
= 45214 1
+ 45171 45210
+ 45174 45213
= 45217 45203
= 45213 1
+ 16067 45162
+ 2874 1
+ 1 2874
= 45221 45222
spec 15 16067 5506
spec 45223 45162 45224
* 16067 6854
+ 44248 45226
* 2874 51
* 2874 2562
+ 45228 45229
= 45230 1
+ 16067 45226
+ 2874 45229
= 45233 45221
= 45229 1
* 1 45160
* 5 45236
* 5 43980
* 17 45238
= 45239 1
* 64 45160
spec 20947 45160 20948
* 59 45160
* 69 43980
* 1 43980
= 45244 45245
refl 45243
law 45247
subst 45246 59 64 6857 45248
= 1 45244
spec 84 45160 20962
subst 45250 45243 45237 45251 45248
subst 45240 45243 45241 45249 45252
subst 45240 45241 45162 45242 45253
* 17 6854
* 5 45255
* 127 2562
* 17 45257
= 45258 70
= 45257 1
* 6854 17
spec 25266 17 25267
* 70 17
* 163 127
= 45264 533
refl 45263
law 45266
subst 45265 70 6854 8355 45267
= 1 45264
spec 20959 17 25281
subst 45269 45263 45255 45270 45267
subst 45260 45263 45261 45268 45271
subst 45260 45261 45236 45262 45272
refl 45256
law 45274
subst 45259 45255 45236 45273 45275
spec 25339 6854 25340
subst 45235 45256 45237 45276 45277
subst 45235 45237 45162 45254 45278
refl 45232
law 45280
subst 45234 45226 45162 45279 45281
+ 1 45229
= 45230 45283
spec 53 16067 5506
refl 45227
law 45286
subst 45284 44248 16067 45285 45287
subst 45231 45232 45220 45282 45288
* 2874 246
+ 45228 25337
= 45290 45291
* 3248 8
+ 29553 29685
= 45293 45294
all 45295
spec 74 16067 5506
spec 45296 51 45297
spec 45292 6854 45298
subst 45219 45227 45220 45289 45299
subst 45219 45220 45177 45225 45300
refl 45216
law 45302
subst 45218 45210 45177 45301 45303
+ 1 45213
= 45214 45305
= 45212 1
* 51 6854
+ 7379 45308
* 51 2562
+ 7379 45310
= 45311 1
+ 51 45308
+ 51 45310
= 45314 246
spec 56 6854 5506
refl 45313
law 45317
subst 45315 45308 6854 45316 45318
+ 1 45310
= 45311 45320
refl 45309
law 45322
subst 45321 7379 51 7380 45323
subst 45312 45313 45171 45319 45324
* 51 246
+ 7379 55
= 45326 45327
spec 38031 51 38032
spec 45328 6854 45329
subst 45307 45309 45171 45325 45330
refl 45211
law 45332
subst 45306 45209 45171 45331 45333
subst 45215 45216 45178 45304 45334
* 45173 1
+ 55 25337
= 45336 45337
spec 36865 16067 36866
spec 45338 45171 45339
subst 45176 45211 45178 45335 45340
subst 45176 45178 45165 45208 45341
* 45170 835
* 45173 45154
= 45344 45336
= 45154 1
+ 6854 51
+ 1 2562
= 40416 45348
spec 15 6854 5506
spec 45349 51 45350
s 6854
+ 2562 51
= 1 45353
= 45353 1
+ 6854 0
s 45356
s 6619
= 45358 208
add0 6854
law 45360
refl 45357
law 45362
subst 45359 45356 6854 45361 45363
addS 6854 0
law 45365
subst 45355 45357 45352 45364 45366
refl 45347
law 45368
subst 45354 45347 45352 45367 45369
= 45154 208
refl 835
law 45372
subst 45371 70 6854 8355 45373
subst 45346 45352 45347 45370 45374
subst 45346 45347 45171 45351 45375
refl 45343
law 45377
subst 45345 835 45171 45376 45378
* 1 45154
= 45167 45380
= 45166 1
+ 16067 51
spec 45223 51 45224
s 16067
+ 2874 51
= 1 45386
= 45386 1
+ 16067 0
s 45389
+ 2874 0
s 45391
= 45392 208
add0 16067
law 45394
refl 45390
law 45396
subst 45393 45389 16067 45395 45397
addS 16067 0
law 45399
subst 45388 45390 45385 45398 45400
refl 45383
law 45402
subst 45387 45383 45385 45401 45403
= 45166 208
refl 840
law 45406
subst 45405 69 16067 25345 45407
subst 45382 45385 45383 45404 45408
subst 45382 45383 45170 45384 45409
refl 841
law 45411
subst 45381 840 45170 45410 45412
subst 45169 45343 45172 45379 45413
subst 45169 45172 45165 45342 45414
subst 45168 841 45165 45415 45412
+ 45164 51
+ 2562 2874
+ 45179 45418
+ 45419 51
= 45420 1
+ 51 45163
+ 45162 45422
+ 45179 246
+ 51 45188
= 45424 45425
* 17 44001
+ 45427 8
+ 45427 1
+ 5 45429
= 45428 45430
all 45431
spec 34 45162 5506
spec 45432 51 45433
spec 45426 45163 45434
+ 45163 51
+ 45162 45436
+ 45418 51
+ 45179 45438
= 45439 45188
= 45438 1
+ 6854 45170
+ 2562 246
= 45443 45204
spec 45196 51 45197
spec 45444 16067 45445
+ 6854 45383
+ 2562 45386
= 45448 40416
refl 45447
law 45450
subst 45449 45383 45170 45384 45451
+ 45418 1
+ 2562 45221
= 45453 45454
+ 2869 5
+ 45456 1
= 45457 45192
all 45458
spec 23 6854 5506
spec 45459 16067 45460
spec 45455 51 45461
subst 45441 45447 45442 45452 45462
subst 45441 45442 45422 45446 45463
refl 45437
law 45465
subst 45440 45436 45422 45464 45466
+ 45419 1
+ 45179 45453
= 45468 45469
+ 45427 5
+ 45471 1
= 45472 45428
all 45473
spec 23 45162 5506
spec 45474 45163 45475
spec 45470 51 45476
subst 45421 45437 45423 45467 45477
subst 45421 45423 45165 45435 45478
s 45164
= 1 45420
+ 45164 0
s 45482
+ 45419 0
s 45484
= 45485 208
add0 45164
law 45487
refl 45483
law 45489
subst 45486 45482 45164 45488 45490
addS 45164 0
law 45492
subst 45421 45483 45480 45491 45493
refl 45417
law 45495
subst 45481 45417 45480 45494 45496
= 45158 208
= 45157 1
* 1 16067
+ 45500 5
+ 1 45501
* 17 45502
* 5 2874
+ 45504 17
+ 5 45505
* 127 45506
= 45507 1
* 17 45501
+ 70 45509
* 127 45505
+ 163 45511
= 45512 1
+ 6854 45509
+ 2562 45511
= 45515 40416
= 45511 1
* 17 45500
+ 45518 69
* 127 45504
+ 45520 786
= 45521 1
+ 45162 69
+ 45179 786
= 45524 45188
refl 45523
law 45526
subst 45525 69 16067 25345 45527
+ 1 786
= 45521 45529
= 45520 1
* 17 16067
* 1 45532
* 5 44598
= 45534 59
= 44598 1
* 16067 17
spec 25339 17 25340
* 69 17
= 44604 533
refl 45539
law 45541
subst 45540 69 16067 25345 45542
= 1 44604
spec 25351 17 25352
subst 45544 45539 45532 45545 45542
subst 45536 45539 45537 45543 45546
subst 45536 45537 45161 45538 45547
refl 45533
law 45549
subst 45535 45532 45161 45548 45550
* 6854 16067
spec 25266 16067 25267
* 70 16067
* 163 2874
= 45555 29637
refl 45554
law 45557
subst 45556 70 6854 8355 45558
= 1 45555
spec 20959 16067 25281
subst 45560 45554 45518 45561 45558
subst 45531 45554 45552 45559 45562
subst 45531 45552 45533 45553 45563
subst 45531 45533 45162 45551 45564
refl 45519
law 45566
subst 45530 45518 45162 45565 45567
subst 45522 45523 45177 45528 45568
+ 45504 1
* 127 45570
+ 45520 601
= 45571 45572
spec 25296 45500 25297
spec 45573 5 45574
subst 45517 45519 45177 45569 45575
refl 45514
law 45577
subst 45516 45509 45177 45576 45578
+ 1 45511
= 45512 45580
refl 45510
law 45582
subst 45581 70 6854 8355 45583
subst 45513 45514 45183 45579 45584
spec 6873 45501 26603
subst 45508 45510 45183 45585 45586
subst 45508 45183 45164 45199 45587
= 45157 601
= 45156 1
+ 45501 1
+ 45505 5
= 45592 1
+ 45500 13
+ 45504 8
+ 5 45570
= 45595 45596
* 17 3248
+ 45598 8
+ 45598 1
+ 5 45600
= 45599 45601
all 45602
spec 34 45500 5506
spec 45603 1 45604
spec 45597 5 45605
+ 45500 8
+ 45504 18
= 45608 45570
refl 45607
law 45610
subst 45609 8 13 18811 45611
+ 45505 1
+ 45504 25
= 45613 45614
+ 45598 5
+ 45616 1
= 45617 45599
all 45618
spec 23 45500 5506
spec 45619 5 45620
spec 45615 1 45621
subst 45593 45607 45594 45612 45622
subst 45593 45594 45502 45606 45623
= 45156 13
= 45155 1
* 5 45171
* 17 45174
= 45628 1
+ 5 45500
spec 5914 45500 5915
* 5 6854
+ 6846 45632
* 17 2562
+ 6848 45634
= 45635 1
+ 5 45632
+ 17 45634
= 45638 25
= 45634 1
* 64 17
spec 20947 17 20948
* 59 17
* 69 127
= 45644 533
refl 45643
law 45646
subst 45645 59 64 6857 45647
= 1 45644
spec 84 17 20962
subst 45649 45643 45632 45650 45647
subst 45640 45643 45641 45648 45651
subst 45640 45641 45500 45642 45652
refl 45637
law 45654
subst 45639 45632 45500 45653 45655
+ 1 45634
= 45635 45657
refl 45633
law 45659
subst 45658 6846 5 6863 45660
subst 45636 45637 45630 45656 45661
spec 6870 6854 6876
subst 45629 45633 45630 45662 45663
subst 45629 45630 45501 45631 45664
= 45155 70
refl 836
law 45667
subst 45666 835 45171 45376 45668
subst 45626 45627 45501 45665 45669
refl 837
law 45671
subst 45625 836 45501 45670 45672
subst 45590 45591 45502 45624 45673
refl 838
law 45675
subst 45589 837 45502 45674 45676
subst 45499 45503 45164 45588 45677
refl 839
law 45679
subst 45498 838 45164 45678 45680
subst 45159 45480 45417 45497 45681
subst 45159 45417 45165 45479 45682
subst 45159 45165 841 45416 45683
gen 45684
gen 45685
gen 45686
mp 845 45153 45687
intro 45688
* 22710 5
* 41629 1
s 45691
= 45690 45692
imp 45693 89
all 45694
imp 45695 89
imp 45696 89
all 45697
imp 45698 89
= 58 321
imp 45700 89
all 45701
spec 42337 208 5506
spec 256 1 5506
mp 256 45703 45704
spec 29809 127 29810
+ 208 5
= 45707 17
spec 854 5 5506
+ 6 17
= 45710 1
+ 51 13
+ 183 5
= 1 45713
= 45713 1
+ 6101 5
= 45716 1
+ 51 18
= 45718 246
refl 36560
law 45720
subst 45719 8 13 18811 45721
= 27791 40322
spec 36562 5 36563
spec 45723 1 45724
subst 45717 36560 45712 45722 45725
= 45713 13
refl 7
law 45728
subst 45727 6 5298 8509 45729
subst 45715 27778 45712 45726 45730
subst 45714 7 45712 45731 45729
+ 246 5
spec 36562 1 36563
spec 36561 5 45734
= 45710 42
refl 45707
law 45737
subst 45736 208 246 6902 45738
subst 45711 45733 45712 45735 45739
subst 45711 45712 7 45732 45740
subst 45711 7 17 5506 45741
mp 45708 45709 45742
intro 45743
mp 856 45706 45744
mp 2083 45745 5506
mp 2701 45705 45746
* 23938 5
s 45076
= 45748 45749
imp 45750 89
all 45751
imp 45752 89
imp 45753 89
all 45754
imp 45755 89
* 22710 1
* 22709 22709
* 22709 45758
s 45759
= 45757 45760
imp 45761 89
all 45762
= 246 22709
imp 45764 89
all 45765
imp 45766 89
spec 784 813 5506
spec 35921 321 35922
mp 30584 45769 35924
mp 6100 45770 5506
mp 45767 45768 45771
* 322 486
s 45773
* 45774 5
s 45061
= 45775 45776
imp 45777 89
all 45778
imp 45779 89
imp 45780 89
all 45781
imp 45782 89
* 319 23937
* 28946 45784
+ 45785 5
* 23938 45786
= 45787 45749
imp 45788 89
all 45789
imp 45790 89
* 258 22709
* 8450 45792
+ 45793 1
spec 45781 45794 5506
* 22710 45794
* 41629 45793
s 45797
= 45796 45798
spec 45789 45793 5506
= 45787 1
* 22710 45793
+ 45802 45757
* 23938 45785
+ 45804 45748
= 45805 1
+ 45802 45760
* 23937 23937
* 23937 45808
s 45809
+ 45804 45810
= 45811 1
* 930 45793
s 45813
+ 45802 45814
* 22762 45785
s 45816
+ 45804 45817
= 45818 1
+ 22710 930
* 45820 45793
s 45821
+ 23938 22762
* 45823 45785
s 45824
* 1 45785
s 45826
= 45825 45827
= 1 41658
= 41658 1
+ 258 183
* 45831 423
s 45832
+ 319 258
* 45834 429
s 45835
= 45836 1
+ 22709 930
s 45838
= 1 45823
+ 23938 1
+ 23937 1
s 45842
= 45841 45843
spec 11 22709 5506
spec 45844 930 45845
refl 45820
law 45847
subst 45840 45820 45839 45846 45848
= 45836 208
* 45834 1
+ 330 263
= 45851 45852
+ 322 5
* 45854 1
+ 36038 59
= 45855 45856
all 45857
spec 80 258 5506
spec 45858 183 45859
spec 45853 423 45860
refl 45833
law 45862
subst 45850 45832 45838 45861 45863
subst 45837 45839 45820 45849 45864
s 13636
= 41658 45866
s 1768
= 1 45834
addS 258 17
law 45870
refl 45831
law 45872
subst 45869 45831 45868 45871 45873
= 322 208
+ 319 127
= 1 45876
refl 1768
law 45878
subst 45877 1768 142 5506 45879
refl 319
law 45881
subst 45875 142 1768 45880 45882
subst 43585 45868 45831 45874 45883
refl 41629
law 45885
subst 45867 319 45831 45884 45886
subst 45830 45833 45820 45865 45887
subst 45829 41629 45820 45888 45886
refl 45822
law 45890
subst 45828 45820 41629 45889 45891
+ 45802 45813
s 45893
+ 45804 45816
s 45895
= 45896 208
= 1 45824
* 45823 1
* 23938 1
* 22762 1
+ 45900 45901
= 45899 45902
+ 45774 5
* 45904 1
* 45774 1
+ 45906 59
= 45905 45907
all 45908
spec 80 22710 5506
spec 45909 930 45910
spec 45903 45793 45911
refl 45821
law 45913
subst 45898 45821 45893 45912 45914
refl 45894
law 45916
subst 45897 45893 45821 45915 45917
addS 45802 45813
law 45919
subst 45819 45894 45822 45918 45920
subst 45819 45822 45798 45892 45921
+ 45804 208
= 45811 45923
= 1 45816
= 45816 1
* 183 8450
* 423 45792
* 45927 45928
* 429 45784
* 1 45930
= 45931 45809
* 258 28946
= 1 45933
= 45933 1
* 258 713
* 319 41325
= 45937 330
refl 45936
law 45939
subst 45938 713 423 5506 45940
+ 45504 2562
+ 16067 45942
+ 5 45943
= 1 45937
= 45937 1
+ 5 16067
* 10551 45947
* 25823 43983
= 45949 1
+ 45947 45942
+ 43983 1
+ 17 45221
= 45952 45953
spec 40340 16067 40341
spec 45954 45942 45955
* 51 45947
* 127 45947
+ 45957 45958
* 51 43983
* 142 43983
+ 45960 45961
= 45962 1
+ 45947 45958
+ 43983 45961
= 45965 45952
= 45961 1
+ 2562 45504
+ 1 2869
= 45193 45969
spec 15 2562 5506
spec 45970 45504 45971
* 127 16067
+ 163 45973
* 142 2874
+ 161 45975
= 45976 1
+ 2562 45973
+ 2869 45975
= 45979 45193
= 45975 1
* 5 786
* 17 2733
= 45983 70
refl 45982
law 45985
subst 45984 786 2874 20935 45986
* 2562 17
spec 29562 17 29563
* 163 17
* 161 127
= 45991 533
refl 45990
law 45993
subst 45992 163 2562 6627 45994
= 1 45991
spec 29572 17 29573
subst 45996 45990 45973 45997 45994
subst 45981 45990 45988 45995 45998
subst 45981 45988 45982 45989 45999
subst 45981 45982 45504 45987 46000
refl 45978
law 46002
subst 45980 45973 45504 46001 46003
+ 1 45975
= 45976 46005
refl 45974
law 46007
subst 46006 163 2562 6627 46008
subst 45977 45978 45968 46004 46009
* 142 25
+ 161 671
= 46011 46012
spec 13598 5 13599
spec 46013 16067 46014
subst 45967 45974 45968 46010 46015
subst 45967 45968 45942 45972 46016
refl 45964
law 46018
subst 45966 45958 45942 46017 46019
+ 1 45961
= 45962 46021
= 45960 1
* 51 16067
+ 408 46024
+ 7415 44667
= 46026 1
+ 5 46024
+ 17 44667
= 46029 25
spec 56 16067 5506
refl 46028
law 46032
subst 46030 46024 16067 46031 46033
+ 1 44667
= 46026 46035
refl 46025
law 46037
subst 46036 408 5 38176 46038
subst 46027 46028 45947 46034 46039
spec 44687 16067 44688
subst 46023 46025 45947 46040 46041
refl 45959
law 46043
subst 46022 45957 45947 46042 46044
subst 45963 45964 45951 46020 46045
spec 44781 45947 44782
subst 45950 45959 45951 46046 46047
subst 45950 45951 45944 45956 46048
* 10551 713
* 25823 41325
= 46051 44779
= 41325 1
* 6101 5
* 10551 17
= 46055 1
+ 408 69
+ 7415 786
= 46058 1
+ 5 69
+ 17 786
= 46061 25
refl 46060
law 46063
subst 46062 69 16067 25345 46064
= 46058 45529
refl 46057
law 46067
subst 46066 408 5 38176 46068
subst 46059 46060 45947 46065 46069
= 44761 44764
spec 36865 17 36866
spec 46071 5 46072
subst 46056 46057 45947 46070 46073
= 41325 6854
refl 713
law 46076
subst 46075 183 6101 9019 46077
subst 46053 46054 45947 46074 46078
refl 46050
law 46080
subst 46052 713 45947 46079 46081
* 1 41325
= 45937 46083
subst 46084 258 10551 10575 45940
subst 45946 46050 45948 46082 46085
subst 45946 45948 45944 46049 46086
subst 45945 45936 45944 46087 45940
+ 5 2562
* 6101 46089
+ 17 2869
* 10551 46091
= 46092 1
+ 16067 45504
+ 46089 46094
+ 2874 45598
+ 46091 46096
= 46097 1
+ 2562 46094
+ 5 46099
+ 2869 46096
+ 17 46101
= 46102 25
= 46101 1
+ 16067 45968
+ 2869 45598
+ 2874 46106
= 46107 45221
refl 46105
law 46109
subst 46108 45968 45942 45972 46110
+ 2869 45221
+ 2874 45193
= 46112 46113
+ 2401 8
+ 5 25382
= 46115 46116
all 46117
spec 34 2562 5506
spec 46118 16067 46119
spec 46114 45504 46120
subst 46104 46105 45943 46111 46121
refl 46100
law 46123
subst 46103 46099 45943 46122 46124
+ 46091 1
+ 17 45193
= 46126 46127
spec 40340 2562 40341
spec 46128 46094 46129
subst 46098 46100 45944 46125 46130
* 51 46089
* 17 46089
+ 46132 46133
* 51 46091
* 127 46091
+ 46135 46136
= 46137 1
+ 46089 46133
+ 46091 46136
= 46140 46126
= 46136 1
+ 69 45634
* 127 2869
+ 786 46144
= 46145 1
+ 16067 45634
+ 2874 46144
= 46148 45221
= 46144 1
* 16067 127
spec 25339 127 25340
* 786 142
= 46153 6624
refl 45644
law 46155
subst 46154 69 16067 25345 46156
= 1 46153
spec 25351 127 25352
subst 46158 45644 45634 46159 46156
subst 46150 45644 46151 46157 46160
subst 46150 46151 45504 46152 46161
refl 46147
law 46163
subst 46149 45634 45504 46162 46164
+ 1 46144
= 46145 46166
refl 46143
law 46168
subst 46167 69 16067 25345 46169
subst 46146 46147 46094 46165 46170
* 127 25
+ 786 601
= 46172 46173
spec 25296 5 25297
spec 46174 2562 46175
subst 46142 46143 46094 46171 46176
refl 46139
law 46178
subst 46141 46133 46094 46177 46179
+ 1 46136
= 46137 46181
= 46135 1
+ 408 45310
* 51 2869
+ 7415 46185
= 46186 1
+ 5 45310
+ 17 46185
= 46189 25
spec 56 2562 5506
refl 46188
law 46192
subst 46190 45310 2562 46191 46193
+ 1 46185
= 46186 46195
refl 46184
law 46197
subst 46196 408 5 38176 46198
subst 46187 46188 46089 46194 46199
spec 44687 2562 44688
subst 46183 46184 46089 46200 46201
refl 46134
law 46203
subst 46182 46132 46089 46202 46204
subst 46138 46139 46095 46180 46205
spec 46071 46089 46072
subst 46093 46134 46095 46206 46207
subst 46093 46095 45944 46131 46208
* 6101 8450
* 10551 28946
= 46211 44761
= 28946 1
* 10551 5
* 25823 17
= 46215 1
+ 408 163
+ 7415 161
= 46218 1
+ 5 163
+ 17 161
= 46221 25
refl 46220
law 46223
subst 46222 163 2562 6627 46224
+ 1 161
= 46218 46226
refl 46217
law 46228
subst 46227 408 5 38176 46229
subst 46219 46220 46089 46225 46230
spec 44781 5 44782
subst 46216 46217 46089 46231 46232
= 28946 6854
refl 8450
law 46235
subst 46234 258 10551 10575 46236
subst 46213 46214 46089 46233 46237
refl 46210
law 46239
subst 46212 8450 46089 46238 46240
* 1 28946
= 45933 46242
refl 45927
law 46244
subst 46243 183 6101 9019 46245
subst 45935 46210 46090 46241 46246
subst 45935 46090 45944 46209 46247
subst 45935 45944 45936 46088 46248
subst 45935 45936 22709 45941 46249
subst 45934 45927 22709 46250 46245
* 23937 1
= 46252 45809
= 1 45930
= 45930 1
* 423 258
* 46256 22709
* 429 319
* 46258 23937
* 1 23937
= 46259 46260
spec 13637 258 13638
refl 46257
law 46263
subst 46261 46256 22709 46262 46264
= 1 46259
* 46258 1
* 429 330
= 46267 46268
spec 31256 258 31257
spec 46269 22709 46270
subst 46266 46257 45928 46271 46264
subst 46255 46257 45758 46265 46272
refl 45928
law 46274
subst 46254 45928 45758 46273 46275
refl 45759
law 46277
subst 46253 45758 45928 46276 46278
subst 45932 22709 45927 46251 46279
* 28946 1
* 22762 46281
* 45933 3448
= 46282 46283
* 41613 59
* 327 5524
= 46285 46286
all 46287
* 28964 59
* 506 70
= 46289 46290
all 46291
all 46292
spec 792 183 5506
spec 46293 423 46294
spec 46288 8450 46295
spec 46284 45792 46296
subst 45926 45929 45759 46280 46297
refl 45813
law 46299
subst 45925 45813 45759 46298 46300
refl 45807
law 46302
subst 45924 45759 45813 46301 46303
subst 45812 45815 45798 45922 46304
+ 45804 1
= 45805 46306
refl 45803
law 46308
subst 46307 45757 45760 5506 46309
subst 45806 45807 45798 46305 46310
+ 45785 1
* 23938 46312
+ 45804 45900
= 46313 46314
* 45774 8
+ 45775 45906
= 46316 46317
all 46318
spec 74 22710 5506
spec 46319 45793 46320
spec 46315 1 46321
subst 45801 45803 45798 46311 46322
mp 45799 45800 46323
intro 46324
mp 45791 45795 46325
intro 46326
mp 45783 5506 46327
intro 46328
gen 46329
mp 45763 45772 46330
intro 46331
dne 46332
mp 45756 5506 46333
intro 46334
gen 46335
mp 45702 45747 46336
intro 46337
dne 46338
mp 45699 5506 46339
intro 46340
gen 46341
mp 314 5506 46342
intro 46343
dne 46344
intro 46345
intro 46346
intro 46347
intro 46348
gen 46349
gen 46350
gen 46351
gen 46352
mp 834 45689 46353
intro 46354
* 2733 69
= 46356 1
* 127 83
* 127 69
* 142 46359
= 46360 1
* 127 20946
* 161 163
= 1 46363
spec 29572 70 29573
refl 788
law 46366
subst 46364 788 46362 46365 46367
= 46360 671
= 46359 1
* 17 163
= 1 46371
= 46371 1
= 46371 70
refl 20946
law 46375
subst 46374 70 6854 8355 46376
subst 46373 45632 45500 45653 46377
subst 46372 20946 45500 46378 46376
* 17 64
= 45973 1
* 1 69
= 45982 59
refl 46382
law 46384
subst 46383 69 16067 25345 46385
* 6854 5
spec 25266 5 25267
* 70 5
= 45990 6854
refl 46389
law 46391
subst 46390 70 6854 8355 46392
= 1 45990
spec 20959 5 25281
subst 46394 46389 46380 46395 46392
subst 46381 46389 46387 46393 46396
subst 46381 46387 46382 46388 46397
subst 46381 46382 45500 46386 46398
= 46359 601
refl 83
law 46401
subst 46400 59 64 6857 46402
subst 46370 46380 45500 46399 46403
subst 46370 45500 20946 46379 46404
refl 46358
law 46406
subst 46369 83 20946 46405 46407
subst 46361 46362 788 46368 46408
spec 44612 59 44613
subst 46357 46358 788 46409 46410
gen 46411
gen 46412
gen 46413
gen 46414
mp 793 46355 46415
intro 46416
* 17 45160
s 46418
= 1175 46419
imp 46420 89
all 46421
imp 46422 89
s 59
* 6 46424
= 46425 779
spec 46421 46424 5506
s 64
* 208 46428
* 1 1
* 1 46430
s 46431
= 46429 46432
* 6 5
s 46434
* 11541 46435
= 46436 1
+ 46430 46431
+ 46430 46438
+ 46430 46439
+ 1 46440
+ 1 46441
+ 1 46442
+ 51 46443
+ 51 46444
* 208 208
* 208 46446
s 46447
* 6 6
* 6 46449
s 46450
= 1 46451
= 46451 1
+ 46444 51
+ 777 778
+ 777 46455
+ 777 46456
+ 5 46457
+ 5 46458
+ 5 46459
+ 51 46460
+ 46461 51
= 46462 1
+ 46443 51
+ 51 46464
+ 46460 51
+ 51 46466
= 46467 246
= 46466 1
+ 51 46442
+ 1 46470
spec 44717 46442 44719
+ 46442 51
+ 1 46473
+ 46459 51
+ 5 46475
= 46476 8
= 46475 1
+ 51 46441
+ 1 46479
spec 44717 46441 44719
+ 46441 51
+ 1 46482
+ 46458 51
+ 5 46484
= 46485 8
= 46484 1
+ 51 46440
+ 1 46488
spec 44717 46440 44719
+ 46440 51
+ 1 46491
+ 46457 51
+ 5 46493
= 46494 8
= 46493 1
+ 51 46439
+ 46430 46497
+ 777 246
+ 777 1
+ 51 46500
= 46499 46501
+ 45160 8
+ 45160 1
+ 5 46504
= 46503 46505
all 46506
spec 34 46430 5506
spec 46507 51 46508
spec 46502 46439 46509
+ 46439 51
+ 46430 46511
+ 46456 51
+ 777 46513
= 46514 46500
= 46513 1
+ 51 46438
+ 46430 46517
spec 46502 46438 46509
+ 46438 51
+ 46430 46520
+ 46455 51
+ 777 46522
= 46523 46500
= 46522 1
+ 51 46431
+ 46430 46526
spec 46502 46431 46509
+ 46431 51
+ 46430 46529
+ 778 51
+ 777 46531
= 46532 46500
+ 778 1
+ 1 778
= 46534 46535
spec 15 46431 5506
spec 46536 51 46537
refl 46530
law 46539
subst 46533 46529 46526 46538 46540
+ 46455 1
+ 777 46534
= 46542 46543
+ 45160 5
+ 46545 1
= 46546 46503
all 46547
spec 23 46430 5506
spec 46548 46431 46549
spec 46544 51 46550
subst 46525 46530 46527 46541 46551
subst 46525 46527 46517 46528 46552
refl 46521
law 46554
subst 46524 46520 46517 46553 46555
+ 46456 1
+ 777 46542
= 46557 46558
spec 46548 46438 46549
spec 46559 51 46560
subst 46516 46521 46518 46556 46561
subst 46516 46518 46497 46519 46562
refl 46512
law 46564
subst 46515 46511 46497 46563 46565
+ 46457 1
+ 777 46557
= 46567 46568
spec 46548 46439 46549
spec 46569 51 46570
subst 46496 46512 46498 46566 46571
subst 46496 46498 46488 46510 46572
refl 46492
law 46574
subst 46495 46491 46488 46573 46575
+ 46458 1
+ 5 46567
= 46577 46578
spec 22 46440 43391
spec 46579 51 46580
subst 46487 46492 46489 46576 46581
subst 46487 46489 46479 46490 46582
refl 46483
law 46584
subst 46486 46482 46479 46583 46585
+ 46459 1
+ 5 46577
= 46587 46588
spec 22 46441 43391
spec 46589 51 46590
subst 46478 46483 46480 46586 46591
subst 46478 46480 46470 46481 46592
refl 46474
law 46594
subst 46477 46473 46470 46593 46595
+ 46460 1
+ 5 46587
= 46597 46598
spec 22 46442 43391
spec 46599 51 46600
subst 46469 46474 46471 46596 46601
subst 46469 46471 46444 46472 46602
refl 46465
law 46604
subst 46468 46464 46444 46603 46605
+ 46461 1
+ 51 46597
= 46607 46608
spec 36562 46443 36563
spec 46609 51 46610
subst 46463 46465 46445 46606 46611
s 46444
= 1 46462
+ 46444 0
s 46615
+ 46461 0
s 46617
= 46618 208
add0 46444
law 46620
refl 46616
law 46622
subst 46619 46615 46444 46621 46623
addS 46444 0
law 46625
subst 46463 46616 46613 46624 46626
refl 46454
law 46628
subst 46614 46454 46613 46627 46629
= 46451 208
= 46450 1
+ 1 46430
+ 1 46633
+ 51 46634
* 246 46635
+ 5 777
+ 5 46637
+ 51 46638
* 5298 46639
= 46640 1
+ 1 46439
+ 46635 46642
+ 5 46456
+ 46639 46644
= 46645 1
+ 46634 46642
+ 51 46647
+ 46638 46644
+ 51 46649
= 46650 246
= 46649 1
+ 46633 46642
+ 1 46653
+ 46637 46644
+ 5 46655
= 46656 8
= 46655 1
+ 46430 46642
+ 1 46659
+ 777 46644
+ 5 46661
= 46662 8
+ 777 8
+ 5 46500
= 46664 46665
spec 46507 1 46508
spec 46666 46439 46667
refl 46660
law 46669
subst 46663 46659 46441 46668 46670
+ 46637 1
= 46672 46665
spec 22 46430 43391
spec 46673 46642 46674
subst 46658 46660 46442 46671 46675
refl 46654
law 46677
subst 46657 46653 46442 46676 46678
+ 46638 1
+ 5 46672
= 46680 46681
spec 22 46633 43391
spec 46682 46642 46683
subst 46652 46654 46443 46679 46684
refl 46648
law 46686
subst 46651 46647 46443 46685 46687
+ 46639 1
+ 51 46680
= 46689 46690
spec 36562 46634 36563
spec 46691 46642 46692
subst 46646 46648 46444 46688 46693
* 51 46635
* 1 46635
+ 46695 46696
* 51 46639
* 5 46639
+ 46698 46699
= 46700 1
+ 46635 46696
+ 46639 46699
= 46703 46689
= 46699 1
* 1 46634
+ 52 46706
* 5 46638
+ 6846 46708
= 46709 1
+ 1 46706
+ 5 46708
= 46712 8
= 46708 1
* 1 46633
+ 46430 46715
* 5 46637
+ 777 46717
= 46718 46500
* 5 8
+ 777 59
= 46720 46721
spec 73 1 40473
spec 46722 46430 46723
refl 46716
law 46725
subst 46719 46715 46438 46724 46726
spec 46722 46633 46723
subst 46714 46716 46439 46727 46728
refl 46711
law 46730
subst 46713 46706 46439 46729 46731
+ 1 46708
= 46709 46733
refl 46707
law 46735
subst 46734 52 1 35199 46736
subst 46710 46711 46642 46732 46737
spec 40485 46634 40486
subst 46705 46707 46642 46738 46739
refl 46702
law 46741
subst 46704 46696 46642 46740 46742
+ 1 46699
= 46700 46744
= 46698 1
* 51 46634
+ 7379 46747
* 51 46638
+ 7379 46749
= 46750 1
+ 51 46747
+ 51 46749
= 46753 246
= 46749 1
* 51 46633
+ 55 46756
* 51 46637
+ 408 46758
= 46759 1
+ 1 46756
+ 5 46758
= 46762 8
= 46758 1
* 51 46430
+ 55 46765
* 51 777
+ 408 46767
= 46768 1
+ 1 46765
+ 5 46767
= 46771 8
spec 56 46430 5506
refl 46770
law 46774
subst 46772 46765 46430 46773 46775
+ 1 46767
= 46768 46777
refl 46766
law 46779
subst 46778 55 1 7723 46780
subst 46769 46770 46633 46776 46781
spec 38031 1 38032
spec 38030 46430 46783
subst 46764 46766 46633 46782 46784
refl 46761
law 46786
subst 46763 46756 46633 46785 46787
+ 1 46758
= 46759 46789
refl 46757
law 46791
subst 46790 55 1 7723 46792
subst 46760 46761 46634 46788 46793
spec 38030 46633 46783
subst 46755 46757 46634 46794 46795
refl 46752
law 46797
subst 46754 46747 46634 46796 46798
+ 1 46749
= 46750 46800
refl 46748
law 46802
subst 46801 7379 51 7380 46803
subst 46751 46752 46635 46799 46804
spec 45328 46634 45329
subst 46746 46748 46635 46805 46806
refl 46697
law 46808
subst 46745 46695 46635 46807 46809
subst 46701 46702 46643 46743 46810
spec 36865 1 36866
spec 36864 46635 46812
subst 46641 46697 46643 46811 46813
subst 46641 46643 46444 46694 46814
* 246 46446
* 5298 46449
= 46817 36862
= 46449 1
* 246 246
* 5298 5298
= 46821 1
+ 246 46633
spec 36561 46633 45734
* 1 246
+ 45326 46825
* 51 5298
* 5 5298
+ 46827 46828
= 46829 1
+ 246 46825
+ 5298 46828
= 46832 27778
= 46828 1
+ 52 46430
+ 6846 777
+ 1 777
= 46836 46837
refl 46835
law 46839
subst 46838 52 1 35199 46840
spec 40485 1 40486
subst 46834 46835 46633 46841 46842
refl 46831
law 46844
subst 46833 46825 46633 46843 46845
+ 1 46828
= 46829 46847
= 46827 1
+ 7379 408
= 46850 1
+ 51 55
+ 51 408
= 46853 246
refl 46852
law 46855
subst 46854 55 1 7723 46856
+ 1 408
= 46850 46858
refl 45327
law 46860
subst 46859 7379 51 7380 46861
subst 46851 46852 246 46857 46862
spec 45328 1 45329
subst 46849 45327 246 46863 46864
refl 46826
law 46866
subst 46848 45326 246 46865 46867
subst 46830 46831 46823 46846 46868
spec 36864 246 46812
subst 46822 46826 46823 46869 46870
subst 46822 46823 46635 46824 46871
* 246 208
* 5298 6
= 46874 36862
refl 46873
law 46876
subst 46875 208 246 6902 46877
* 1 6
= 46449 46879
refl 46446
law 46881
subst 46880 208 246 6902 46882
subst 46819 46873 46820 46878 46883
subst 46819 46820 46635 46872 46884
refl 46816
law 46886
subst 46818 46446 46635 46885 46887
* 1 46449
= 46450 46889
refl 46447
law 46891
subst 46890 208 246 6902 46892
subst 46632 46816 46636 46888 46893
subst 46632 46636 46444 46815 46894
refl 46448
law 46896
subst 46631 46447 46444 46895 46897
subst 46453 46613 46454 46630 46898
subst 46453 46454 46445 46612 46899
subst 46452 46448 46445 46900 46897
+ 51 246
+ 51 46633
* 46902 46903
+ 51 5298
+ 51 46637
* 46905 46906
= 46907 1
+ 1 46642
+ 51 46909
+ 46903 46910
+ 5 46644
+ 51 46912
+ 46906 46913
= 46914 1
+ 46633 46910
+ 51 46916
+ 46637 46913
+ 51 46918
= 46919 246
= 46918 1
+ 46430 46910
+ 1 46922
+ 777 46913
+ 5 46924
= 46925 8
= 46924 1
+ 46430 46909
+ 51 46928
+ 777 46912
+ 51 46930
= 46931 246
= 46930 1
spec 46666 46642 46667
subst 46933 46660 46442 46671 46934
refl 46929
law 46936
subst 46932 46928 46442 46935 46937
spec 46502 46909 46509
subst 46927 46929 46470 46938 46939
refl 46923
law 46941
subst 46926 46922 46470 46940 46942
spec 46673 46910 46674
subst 46921 46923 46471 46943 46944
subst 46921 46471 46444 46472 46945
refl 46917
law 46947
subst 46920 46916 46444 46946 46948
+ 46906 1
+ 51 46672
= 46950 46951
spec 36562 46633 36563
spec 46952 46910 46953
subst 46915 46917 46445 46949 46954
* 51 46903
* 246 46903
+ 46956 46957
* 51 46906
* 5298 46906
+ 46959 46960
= 46961 1
+ 46903 46957
+ 46906 46960
= 46964 46950
= 46960 1
+ 1 46438
+ 46903 46967
+ 5 46455
+ 46906 46969
= 46970 1
+ 46633 46967
+ 51 46972
+ 46637 46969
+ 51 46974
= 46975 246
= 46974 1
+ 46430 46967
+ 1 46978
+ 777 46969
+ 5 46980
= 46981 8
spec 46666 46438 46667
refl 46979
law 46984
subst 46982 46978 46642 46983 46985
spec 46673 46967 46674
subst 46977 46979 46909 46986 46987
refl 46973
law 46989
subst 46976 46972 46909 46988 46990
spec 46952 46967 46953
subst 46971 46973 46910 46991 46992
* 1 46903
+ 46956 46994
* 5 46906
+ 46959 46996
= 46997 1
+ 46903 46994
+ 46906 46996
= 47000 46950
= 46996 1
+ 52 46715
+ 6846 46717
= 47004 1
+ 1 46715
+ 5 46717
= 47007 8
refl 47006
law 47009
subst 47008 46715 46438 46724 47010
+ 1 46717
= 47004 47012
refl 47003
law 47014
subst 47013 52 1 35199 47015
subst 47005 47006 46967 47011 47016
spec 40485 46633 40486
subst 47002 47003 46967 47017 47018
refl 46999
law 47020
subst 47001 46994 46967 47019 47021
+ 1 46996
= 46997 47023
= 46959 1
+ 7379 46756
+ 7379 46758
= 47027 1
+ 51 46756
+ 51 46758
= 47030 246
refl 47029
law 47032
subst 47031 46756 46633 46785 47033
= 47027 46789
refl 47026
law 47036
subst 47035 7379 51 7380 47037
subst 47028 47029 46903 47034 47038
spec 45328 46633 45329
subst 47025 47026 46903 47039 47040
refl 46995
law 47042
subst 47024 46956 46903 47041 47043
subst 46998 46999 46968 47022 47044
spec 36864 46903 46812
subst 46966 46995 46968 47045 47046
subst 46966 46968 46910 46993 47047
refl 46963
law 47049
subst 46965 46957 46910 47048 47050
+ 1 46960
= 46961 47052
refl 46958
law 47054
subst 47053 46956 46903 47041 47055
subst 46962 46963 46911 47051 47056
* 46905 1
+ 55 36862
= 47058 47059
spec 36865 246 36866
spec 47060 46903 47061
subst 46908 46958 46911 47057 47062
subst 46908 46911 46445 46955 47063
* 208 1
s 47065
* 46902 47066
* 46905 46435
= 47068 47058
= 46435 1
+ 46633 51
+ 46637 51
= 47072 1
+ 51 46430
+ 1 47074
spec 44717 46430 44719
+ 46430 51
+ 1 47077
+ 777 51
+ 5 47079
= 47080 8
= 46500 46837
spec 15 46430 5506
spec 47082 51 47083
refl 47078
law 47085
subst 47081 47077 47074 47084 47086
spec 46673 51 46674
subst 47073 47078 47075 47087 47088
subst 47073 47075 46903 47076 47089
s 46633
= 1 47072
+ 46633 0
s 47093
+ 46637 0
s 47095
= 47096 208
add0 46633
law 47098
refl 47094
law 47100
subst 47097 47093 46633 47099 47101
addS 46633 0
law 47103
subst 47073 47094 47091 47102 47104
refl 47071
law 47106
subst 47092 47071 47091 47105 47107
= 46435 208
= 46434 1
* 246 1
* 5298 5
= 47112 1
+ 55 46430
+ 408 777
= 47115 46837
refl 47114
law 47117
subst 47116 55 1 7723 47118
spec 36864 1 46812
subst 47113 47114 46633 47119 47120
= 46434 64
refl 47065
law 47123
subst 47122 208 246 6902 47124
subst 47110 47111 46633 47121 47125
refl 47066
law 47127
subst 47109 47065 46633 47126 47128
subst 47070 47091 47071 47108 47129
subst 47070 47071 46903 47090 47130
refl 47067
law 47132
subst 47069 47066 46903 47131 47133
* 1 46435
= 46436 47135
s 208
= 11541 1
+ 246 51
+ 5298 51
= 47140 1
+ 51 6882
+ 51 5874
= 47143 246
refl 47142
law 47145
subst 47144 6882 246 6884 47146
spec 36561 51 45734
subst 47141 47142 46902 47147 47148
s 246
= 1 47140
+ 246 0
s 47152
+ 5298 0
s 47154
= 47155 208
add0 246
law 47157
refl 47153
law 47159
subst 47156 47152 246 47158 47160
addS 246 0
law 47162
subst 47141 47153 47150 47161 47163
refl 47139
law 47165
subst 47151 47139 47150 47164 47166
= 11541 208
refl 47137
law 47169
subst 47168 208 246 6902 47170
subst 47138 47150 47139 47167 47171
subst 47138 47139 46902 47149 47172
* 47137 47066
refl 47174
law 47175
subst 47136 47137 46902 47173 47176
subst 46437 47067 46904 47134 47177
subst 46437 46904 46445 47064 47178
subst 46437 46445 46448 46901 47179
subst 46433 208 5 31592 47180
mp 46426 46427 47181
intro 47182
mp 46423 5506 47183
intro 47184
gen 47185
mp 211 31585 47186
intro 47187
dne 47188
intro 47189
gen 47190
mp 785 46417 47191
intro 47192
imp 34221 569
imp 250 47194
all 47195
imp 47196 766
imp 47197 89
imp 47198 89
imp 250 47199
imp 47200 89
imp 47201 89
all 47202
imp 47203 89
imp 774 47204
all 47205
imp 598 569
imp 250 47207
all 47208
imp 47209 215
imp 47210 89
imp 47211 89
imp 250 47212
imp 47213 89
imp 47214 89
all 47215
imp 47216 89
ind 774
= 59 183
imp 47219 89
all 47220
imp 47221 89
imp 598 47222
imp 250 47223
all 47224
imp 117 89
imp 47225 47226
imp 47227 89
imp 47228 89
imp 256 47229
imp 47230 89
spec 47215 208 5506
mp 256 5506 45704
= 246 0
imp 47234 89
all 47235
imp 47236 89
spec 196 0 5506
spec 5900 1 5901
spec 5899 0 47239
mp 250 47240 5506
mp 598 47241 5506
mp 47237 47238 47242
intro 47243
dne 47244
intro 47245
intro 47246
gen 47247
mp 47225 5506 47248
mp 117 47249 42808
intro 47250
mp 47228 47233 47251
intro 47252
mp 47231 47232 47253
intro 47254
mp 47217 47218 47255
= 8 319
imp 47257 89
all 47258
imp 47259 89
imp 47260 569
imp 250 47261
all 47262
imp 977 89
imp 47263 47264
imp 47265 89
imp 47266 89
imp 250 47267
imp 47268 89
imp 47269 89
all 47270
imp 47271 89
* 5 183
= 246 47273
imp 47274 89
all 47275
imp 47276 89
* 17 258
= 59 47278
imp 47279 89
all 47280
imp 47281 89
imp 34221 47282
imp 250 47283
all 47284
= 128 47273
imp 47286 89
all 47287
imp 47288 89
imp 47289 89
imp 47285 47290
imp 47291 89
imp 47292 89
imp 47277 47293
imp 47294 89
spec 47270 46879 5506
spec 754 1 5506
spec 753 6 47297
mp 250 47298 5506
spec 256 5 5506
mp 30906 47299 47300
mp 47277 5506 47301
= 1 183
imp 47303 89
spec 29101 183 29103
imp 801 849
imp 250 47306
spec 47307 1 5506
mp 250 47308 5506
spec 756 17 24092
spec 224 183 24090
mp 34221 47311 5506
mp 47304 47312 5506
mp 262 47310 47313
mp 762 47309 47314
mp 569 47305 47315
mp 47282 5506 47316
intro 47317
= 64 47273
spec 47280 5 5506
= 6854 47278
subst 586 1 183 5506 6613
* 1 258
= 263 47323
spec 66 183 5506
spec 47324 5 47325
subst 47321 183 1 47322 47326
mp 47319 47320 47327
intro 47328
mp 47282 5506 47329
intro 47330
mp 47304 47318 47331
intro 47332
dne 47333
intro 47334
intro 47335
gen 47336
mp 47285 5506 47337
= 8 47273
imp 47339 89
all 47340
imp 47341 89
spec 42051 1 42052
spec 27896 46879 47343
mp 136 47344 5506
spec 550 1 5506
spec 549 6 47346
mp 30906 47347 47300
mp 47342 47345 47348
mp 47289 47338 47349
intro 47350
mp 47292 47302 47351
intro 47352
mp 47295 47296 47353
intro 47354
intro 47355
mp 136 5506 5506
intro 47357
intro 47358
mp 767 5506 47359
intro 47360
dne 47361
mp 136 47356 47362
intro 47363
mp 765 5506 5506
intro 47365
intro 47366
mp 767 5506 47367
intro 47368
dne 47369
mp 765 47364 47370
intro 47371
mp 768 5506 5506
intro 47373
intro 47374
mp 770 5506 47375
intro 47376
dne 47377
mp 768 47372 47378
intro 47379
mp 770 5506 42218
intro 47381
dne 47382
mp 250 47380 47383
intro 47384
mp 771 47385 5506
mp 47272 5506 47386
intro 47387
gen 47388
mp 773 5506 47389
intro 47390
dne 47391
intro 47392
gen 47393
mp 47206 47256 47394
gen 47395
mp 776 47193 47396
intro 47397
+ 5875 1
= 47399 5874
imp 47400 89
all 47401
imp 47402 89
= 18763 18
imp 47404 89
all 47405
imp 47406 89
imp 47407 2962
all 47408
spec 181 5 5506
spec 47409 1 47410
spec 179 51 47411
= 184 5874
imp 47413 89
all 47414
imp 47415 89
= 47399 183
imp 47417 89
all 47418
imp 47419 89
+ 8988 1
= 47421 258
imp 47422 89
all 47423
imp 47424 89
= 47421 5
imp 47426 89
all 47427
imp 47428 89
imp 22819 47429
imp 47425 47430
+ 10558 1
= 47432 17
imp 47433 89
all 47434
imp 47435 89
= 47432 5
imp 47437 89
all 47438
imp 47439 89
imp 123 47440
imp 47436 47441
all 47442
spec 140 5874 5506
spec 47443 6 47444
spec 47431 6882 47445
= 5874 6
imp 5876 47429
spec 125 5874 5506
spec 47448 6 47449
refl 6
law 47451
subst 47303 6 5298 8509 47452
subst 5876 5298 6 47453 5916
mp 47447 47450 47454
mp 47420 47446 47455
= 7 5874
imp 47457 89
all 47458
imp 47459 89
imp 201 22819
imp 30631 47461
spec 33556 208 33557
spec 47462 6882 47463
mp 188 47464 5506
= 208 6882
spec 27801 6882 27802
subst 6885 6882 246 6884 6900
subst 6881 246 6882 47468 6902
mp 47466 47467 47469
mp 47460 47465 47470
mp 47416 47456 47471
mp 47403 47412 47472
intro 47473
gen 47474
gen 47475
mp 758 47398 47476
intro 47477
+ 7379 1
= 47479 69
imp 47480 89
all 47481
imp 47482 89
= 246 7379
imp 47484 89
all 47485
imp 47486 89
= 47479 5
imp 47488 89
all 47489
imp 47490 89
imp 47491 250
imp 47487 47492
spec 5900 7379 5901
spec 47493 59 47494
= 51 7379
imp 16854 250
spec 125 51 5506
spec 47497 7379 47498
= 1 7379
refl 7379
law 47501
subst 47500 7379 51 7380 47502
mp 47496 47499 47503
mp 47487 47495 47504
= 47479 163
imp 47506 89
all 47507
imp 47508 89
imp 250 47509
imp 911 47510
= 43003 669
imp 47512 89
all 47513
imp 47514 89
imp 123 47515
imp 797 47516
all 47517
spec 43018 5 43019
spec 47518 51 47519
spec 47511 1 47520
mp 747 47521 5506
mp 250 47522 5506
mp 47483 47505 47523
intro 47524
intro 47525
gen 47526
gen 47527
mp 755 47478 47528
intro 47529
= 51 720
imp 47531 89
all 47532
imp 47533 89
imp 47534 89
imp 719 47535
imp 47536 89
imp 33398 47537
imp 712 47538
all 47539
all 47540
imp 47541 33417
imp 47542 89
imp 47543 89
imp 33391 47544
imp 47545 89
imp 47546 89
all 47547
imp 47548 89
spec 741 51 5506
= 715 33459
imp 47551 89
all 47552
imp 47553 89
+ 33464 713
= 51 47555
imp 47556 89
all 47557
imp 47558 89
imp 47559 89
imp 47554 47560
imp 47561 89
imp 33455 47562
imp 712 47563
all 47564
all 47565
imp 47566 33477
imp 47567 89
imp 47568 89
imp 33440 47569
imp 47570 89
spec 47547 51 5506
mp 47566 5506 33568
mp 33440 47573 33545
intro 47574
mp 47568 33546 47575
intro 47576
mp 47571 47572 47577
intro 47578
mp 47549 47550 47579
intro 47580
mp 743 47530 47581
intro 47582
= 638 127
imp 47584 89
all 47585
imp 47586 89
= 25277 17
spec 47585 59 5506
= 25178 1
* 7735 5
= 47591 1
= 47591 64
refl 25276
law 47594
subst 47593 669 127 5506 47595
subst 47592 601 17 5506 47596
= 1 47591
= 29395 25180
spec 38268 5 38269
spec 47599 1 47600
subst 47598 25276 25277 47601 47595
subst 47590 25276 17 47597 47602
mp 47588 47589 47603
intro 47604
mp 47587 5506 47605
intro 47606
gen 47607
mp 604 5506 47608
intro 47609
dne 47610
mp 39900 5506 47611
intro 47612
gen 47613
mp 604 5506 47614
intro 47615
dne 47616
intro 47617
intro 47618
gen 47619
gen 47620
gen 47621
mp 708 47583 47622
intro 47623
= 671 786
imp 47625 89
all 47626
imp 47627 89
* 127 64
= 47629 69
spec 47626 64 5506
* 142 16067
= 47632 1
subst 28472 601 17 5506 28474
spec 25278 5 25746
subst 28459 28455 47629 47635 28474
subst 47633 28455 69 47634 47636
mp 47630 47631 47637
intro 47638
mp 47628 5506 47639
intro 47640
gen 47641
mp 604 5506 47642
intro 47643
dne 47644
intro 47645
gen 47646
gen 47647
gen 47648
mp 703 47624 47649
intro 47650
+ 17 16855
= 47652 625
imp 47653 89
all 47654
imp 47655 89
spec 5923 0 5506
= 27742 30939
spec 47654 1 5506
= 47652 1
+ 0 163
= 1 47661
= 47661 1
+ 0 6854
spec 3 6854 5506
= 47661 2
refl 30939
law 47667
subst 47666 70 6854 8355 47668
subst 47663 47664 6854 47665 47669
subst 47662 30939 6854 47670 47668
subst 7873 6854 30939 47671 8355
subst 7785 70 5 5506 7734
subst 2749 70 30939 47672 47673
= 47652 25
refl 27742
law 47676
subst 47675 27741 0 30158 47677
subst 47660 6888 5 8499 47678
subst 47660 5 30939 47674 47679
mp 47658 47659 47680
intro 47681
mp 47656 47657 47682
intro 47683
mp 5925 5506 47684
intro 47685
gen 47686
mp 554 5506 47687
intro 47688
dne 47689
intro 47690
gen 47691
gen 47692
mp 695 47651 47693
intro 47694
spec 30026 1 5506
= 672 670
spec 30016 5 5506
+ 142 7735
= 1 47699
refl 670
law 47701
subst 47700 670 672 5506 47702
mp 47697 47698 47703
intro 47704
mp 30018 47696 47705
intro 47706
mp 30028 5506 47707
intro 47708
gen 47709
mp 675 5506 47710
intro 47711
dne 47712
mp 30021 5506 47713
intro 47714
gen 47715
mp 678 5506 47716
intro 47717
dne 47718
intro 47719
gen 47720
gen 47721
gen 47722
mp 692 47695 47723
intro 47724
= 25060 24825
imp 47726 89
all 47727
imp 47728 89
imp 47729 89
all 47730
imp 47731 89
= 25079 10579
imp 47733 89
all 47734
imp 47735 89
imp 47736 89
all 47737
imp 47738 89
+ 486 5567
+ 423 5569
= 47740 47741
imp 47742 89
all 47743
imp 47744 89
imp 47745 89
all 47746
imp 47747 89
* 486 148
+ 429 47749
= 47750 10579
imp 47751 89
all 47752
imp 47753 89
spec 47746 150 5506
* 429 150
+ 423 47756
* 429 25
+ 142 47758
= 47757 47759
spec 47752 25 5506
= 47750 1
+ 27056 3446
+ 429 6527
* 486 17
+ 47764 47765
= 47766 1
+ 321 25087
+ 47768 3446
+ 423 30462
+ 47770 47765
= 47771 1
+ 8789 25087
+ 423 47765
+ 47774 30462
= 47775 1
+ 24825 25087
+ 9086 30462
= 47778 1
+ 26137 142
+ 13636 47780
* 486 150
+ 321 47782
= 1 47783
= 47783 1
+ 13636 26137
+ 142 47786
+ 487 31883
+ 321 47788
= 47789 1
+ 142 26137
+ 13636 47791
+ 321 31883
+ 487 47793
+ 487 1
= 47794 47795
spec 25369 26137 25370
refl 47792
law 47798
subst 47796 47791 47780 47797 47799
+ 321 47795
+ 487 2951
= 47801 47802
spec 25808 13636 25809
spec 47803 26137 47804
subst 47790 47792 47781 47800 47805
= 47783 2951
= 47782 1
* 429 42
* 486 20841
= 47810 1
+ 3448 25087
+ 5522 30462
= 47813 1
+ 13636 25087
+ 487 30462
= 47816 47795
= 5524 32882
spec 66 429 5506
spec 47818 17 47819
refl 47815
law 47821
subst 47817 25087 26137 47820 47822
+ 1 30462
= 47813 47824
spec 47818 1 47819
refl 47812
law 47827
subst 47825 3448 13636 47826 47828
subst 47814 47815 47786 47823 47829
* 1063 8
+ 5567 5569
= 47831 47832
all 47833
spec 74 429 5506
spec 47834 1 47835
spec 38383 17 47836
subst 47811 47812 47786 47830 47837
= 47782 5524
spec 9001 1 9002
refl 47758
law 47841
subst 47839 25 42 47840 47842
subst 47808 47809 47786 47838 47843
refl 47759
law 47845
subst 47807 47758 47786 47844 47846
subst 47785 47787 47781 47806 47847
subst 47784 47759 47781 47848 47846
+ 13636 142
+ 47850 26137
+ 487 321
+ 47852 31883
= 47853 1
+ 47852 1
= 47855 47802
* 17 1063
+ 47857 5
+ 47858 1
+ 47857 8
= 47859 47860
all 47861
spec 23 13636 5506
spec 47862 142 47863
spec 47856 26137 47864
subst 47854 47792 47781 47800 47865
+ 47850 25087
+ 47852 30462
= 47868 47855
refl 47867
law 47870
subst 47869 25087 26137 47820 47871
= 47778 47824
= 9086 1
+ 142 13636
spec 25369 13636 25370
= 9086 2951
refl 24825
law 47878
subst 47877 3448 13636 47826 47879
subst 47874 47875 47850 47876 47880
refl 47777
law 47882
subst 47873 24825 47850 47881 47883
subst 47779 47867 47851 47872 47884
subst 47779 47851 47781 47866 47885
subst 47779 47781 47759 47849 47886
= 47775 47824
refl 47773
law 47889
subst 47888 8789 24825 5506 47890
subst 47776 47777 47759 47887 47891
+ 26137 321
+ 430 47893
= 1 47775
+ 430 321
+ 47896 26137
* 17 486
+ 47898 423
+ 47899 31883
= 47900 1
+ 321 26137
+ 430 47902
+ 423 31883
+ 47898 47904
+ 47898 1
= 47905 47906
spec 36641 26137 36642
refl 47903
law 47909
subst 47907 47902 47893 47908 47910
+ 47899 1
+ 47898 1542
= 47912 47913
+ 25951 5
+ 47915 1
+ 25951 8
= 47916 47917
all 47918
spec 23 430 5506
spec 47919 321 47920
spec 47914 26137 47921
subst 47901 47903 47894 47911 47922
+ 47896 25087
+ 47899 30462
= 47925 47912
refl 47924
law 47927
subst 47926 25087 26137 47820 47928
= 47774 1
+ 321 430
spec 36641 430 36642
= 47774 1542
spec 47818 5 47819
refl 8789
law 47935
subst 47933 3446 430 47934 47936
subst 47930 47931 47896 47932 47937
subst 47888 8789 47896 47938 47890
subst 47776 47924 47897 47929 47939
subst 47776 47897 47894 47923 47940
subst 47895 47773 47894 47941 47890
+ 47893 430
+ 31883 423
+ 47944 47898
= 47945 1
+ 26137 47896
+ 31883 47906
+ 31883 1
+ 47898 47949
= 47948 47950
* 142 1063
+ 47952 8
+ 47952 1
+ 5 47954
= 47953 47955
all 47956
spec 34 26137 5506
spec 47957 430 47958
spec 47951 321 47959
+ 26137 47931
+ 423 47898
+ 31883 47962
= 47963 47949
refl 47961
law 47965
subst 47964 47931 47896 47932 47966
+ 47944 1
+ 31883 1542
= 47968 47969
+ 47952 5
+ 47971 1
= 47972 47953
all 47973
spec 23 26137 5506
spec 47974 321 47975
spec 47970 430 47976
subst 47946 47961 47947 47967 47977
subst 47946 47947 47894 47960 47978
+ 47893 3446
+ 47944 47765
= 47981 47968
refl 47980
law 47983
subst 47982 3446 430 47934 47984
+ 1 47765
= 47771 47986
= 47770 1
= 47770 1542
refl 47768
law 47990
subst 47989 25087 26137 47820 47991
subst 47988 47902 47893 47908 47992
refl 47769
law 47994
subst 47987 47768 47893 47993 47995
subst 47772 47980 47943 47985 47996
subst 47772 47943 47894 47979 47997
subst 47772 47894 47773 47942 47998
subst 47772 47773 47759 47892 47999
= 47766 47986
refl 47763
law 48002
subst 48001 27056 47768 5506 48003
subst 47767 47769 47759 48000 48004
+ 8542 423
+ 430 48006
= 1 47766
+ 48006 430
+ 36919 429
+ 48010 47898
= 48011 1
+ 430 423
+ 8542 48013
+ 36919 47906
+ 47898 36921
= 48015 48016
* 321 1063
+ 48018 8
+ 48018 1
+ 5 48020
= 48019 48021
all 48022
spec 34 8542 5506
spec 48023 430 48024
spec 48017 423 48025
+ 423 430
+ 8542 48027
+ 429 47898
+ 36919 48029
= 48030 36921
spec 13607 430 13608
refl 48028
law 48033
subst 48031 48027 48013 48032 48034
+ 48010 1
+ 36919 6125
= 48036 48037
+ 48018 5
+ 48039 1
= 48040 48019
all 48041
spec 23 8542 5506
spec 48042 423 48043
spec 48038 430 48044
subst 48012 48028 48014 48035 48045
subst 48012 48014 48007 48026 48046
+ 48006 3446
+ 48010 47765
= 48049 48036
refl 48048
law 48051
subst 48050 3446 430 47934 48052
= 47764 1
+ 423 8542
spec 13607 8542 13608
= 47764 6125
spec 47818 127 47819
refl 27056
law 48059
subst 48057 7997 8542 48058 48060
subst 48054 48055 48006 48056 48061
subst 48001 27056 48006 48062 48003
subst 47767 48048 48009 48053 48063
subst 47767 48009 48007 48047 48064
subst 48008 47763 48007 48065 48003
+ 430 8542
+ 423 48067
+ 47898 36919
+ 429 48069
= 48070 1
+ 430 48055
+ 429 36919
+ 47898 48073
= 48074 47906
refl 48072
law 48076
subst 48075 48055 48006 48056 48077
+ 429 47906
+ 47898 6125
= 48079 48080
spec 36627 430 36628
spec 48081 8542 48082
subst 48071 48072 48007 48078 48083
= 47750 6125
= 47749 1
* 429 20841
* 486 3097
= 48088 1
+ 3446 7997
+ 47765 6527
= 48091 1
+ 430 7997
+ 47898 6527
= 48094 47906
refl 48093
law 48096
subst 48095 7997 8542 48058 48097
+ 1 6527
= 48091 48099
refl 48090
law 48101
subst 48100 3446 430 47934 48102
subst 48092 48093 48067 48098 48103
* 486 25
+ 47765 5524
= 48105 48106
spec 47834 5 47835
spec 48107 127 48108
subst 48089 48090 48067 48104 48109
= 47749 5524
refl 47756
law 48112
subst 48111 150 20841 40363 48113
subst 48086 48087 48067 48110 48114
refl 47757
law 48116
subst 48085 47756 48067 48115 48117
subst 47762 48068 48007 48084 48118
subst 47762 48007 47763 48066 48119
subst 47762 47763 47759 48005 48120
mp 47760 47761 48121
intro 48122
mp 47754 47755 48123
intro 48124
mp 47748 5506 48125
intro 48126
gen 48127
mp 31185 5506 48128
intro 48129
dne 48130
mp 47739 5506 48131
intro 48132
gen 48133
mp 31188 5506 48134
intro 48135
dne 48136
mp 47732 5506 48137
intro 48138
gen 48139
mp 642 5506 48140
intro 48141
dne 48142
mp 5951 5506 48143
intro 48144
gen 48145
mp 645 5506 48146
intro 48147
dne 48148
intro 48149
intro 48150
gen 48151
gen 48152
gen 48153
gen 48154
mp 668 47725 48155
intro 48156
+ 127 161
= 671 48158
imp 48159 89
all 48160
imp 48161 89
= 671 161
imp 48163 89
all 48164
imp 48165 89
= 638 13648
imp 48167 89
all 48168
imp 48169 89
imp 48170 8177
imp 2991 48171
= 3115 18
imp 48173 89
all 48174
imp 48175 89
imp 48176 12392
imp 12167 48177
all 48178
spec 622 127 5506
spec 48179 17 48180
spec 48172 163 48181
= 163 163
spec 48164 5 5506
refl 163
law 48185
mp 48183 48184 48186
intro 48187
mp 48166 48182 48188
= 601 624
spec 48160 1 5506
= 1 48158
refl 624
law 48193
subst 48192 624 625 5506 48194
+ 0 669
= 1 48196
= 48196 1
+ 0 533
spec 3 533 5506
= 48196 2
refl 625
law 48202
subst 48201 601 533 25736 48203
subst 48198 48199 533 48200 48204
subst 48197 625 533 48205 48203
subst 40787 533 625 48206 25736
subst 40787 625 624 48195 48207
mp 48190 48191 48208
intro 48209
mp 48162 48189 48210
mp 2667 5506 48211
intro 48212
gen 48213
mp 628 5506 48214
intro 48215
dne 48216
mp 605 5506 48217
intro 48218
gen 48219
mp 631 5506 48220
intro 48221
dne 48222
intro 48223
gen 48224
gen 48225
mp 635 48157 48226
intro 48227
= 601 18776
imp 48229 89
all 48230
imp 48231 89
= 671 18
imp 48233 89
all 48234
imp 48235 89
imp 48236 3046
imp 39900 48237
= 638 18
imp 48239 89
all 48240
imp 48241 89
imp 48242 2991
imp 12383 48243
all 48244
spec 617 17 5506
spec 48245 1 48246
spec 48238 5 48247
mp 613 48248 5506
subst 3046 8 13 18811 5506
mp 48232 48249 48250
intro 48251
intro 48252
gen 48253
gen 48254
gen 48255
mp 623 48228 48256
intro 48257
= 671 2956
imp 48259 89
all 48260
+ 1340 1
= 48262 142
imp 48263 89
all 48264
imp 48265 89
spec 102 142 5506
subst 12167 0 17 30919 48267
intro 48268
imp 34375 89
all 48270
imp 48271 89
spec 599 17 5506
= 18760 39621
imp 48274 89
all 48275
imp 48276 89
= 18763 22054
imp 48278 89
all 48279
imp 48280 89
= 143 0
imp 48282 89
all 48283
imp 48284 89
imp 48281 48285
+ 893 1
= 48287 18
imp 48288 89
all 48289
imp 48290 89
imp 48291 2955
all 48292
spec 181 17 5506
spec 48293 0 48294
spec 48286 127 48295
= 48262 39621
imp 48297 89
all 48298
imp 48299 89
= 18760 1340
imp 48301 89
all 48302
imp 48303 89
+ 27583 1
= 48305 1999
imp 48306 89
all 48307
imp 48308 89
+ 1999 1
= 48310 5
imp 48311 89
all 48312
imp 48313 89
= 48305 5
imp 48315 89
all 48316
imp 48317 89
imp 48314 48318
imp 48309 48319
+ 36509 1
= 48321 17
imp 48322 89
all 48323
imp 48324 89
= 48321 5
imp 48326 89
all 48327
imp 48328 89
imp 123 48329
imp 48325 48330
all 48331
spec 140 3099 5506
spec 48332 2956 48333
spec 48320 1671 48334
= 3099 2956
= 18693 1
imp 48337 48318
spec 125 3099 5506
spec 48338 2956 48339
= 1 1340
refl 2956
law 48342
subst 48341 2956 3099 18819 48343
mp 48336 48340 48344
mp 48304 48335 48345
= 143 39621
imp 48347 89
all 48348
imp 48349 89
= 48310 321
imp 48351 89
all 48352
imp 48353 89
imp 26438 48314
imp 48354 48355
+ 7083 1
= 48357 17
imp 48358 89
all 48359
imp 48360 89
= 48357 5
imp 48362 89
all 48363
imp 48364 89
imp 123 48365
imp 48361 48366
all 48367
spec 140 2956 5506
spec 48368 127 48369
spec 48356 1671 48370
mp 48266 48371 5506
= 127 1671
spec 42987 1671 42988
= 1 39621
spec 3 127 5506
refl 1671
law 48377
subst 48375 1671 127 48376 48378
mp 48373 48374 48379
mp 48350 48372 48380
mp 48300 48346 48381
mp 48277 48296 48382
mp 48272 48273 48383
mp 2470 48269 48384
intro 48385
= 30414 142
imp 48387 89
all 48388
imp 48389 89
= 48262 636
imp 48391 89
all 48392
imp 48393 89
= 48310 7752
imp 48395 89
all 48396
imp 48397 89
+ 7752 1
= 48399 5
imp 48400 89
all 48401
imp 48402 89
imp 48403 48314
imp 48398 48404
spec 48368 671 48369
spec 48405 127 48406
= 2956 671
imp 15909 48314
spec 125 2956 5506
spec 48409 671 48410
= 1 636
refl 671
law 48413
subst 48412 671 2956 5506 48414
mp 48408 48411 48415
mp 48394 48407 48416
= 30206 142
imp 48418 89
all 48419
imp 48420 89
= 30414 7735
imp 48422 89
all 48423
imp 48424 89
= 48399 7243
imp 48426 89
all 48427
imp 48428 89
+ 7243 1
= 48430 5
imp 48431 89
all 48432
imp 48433 89
imp 48434 48403
imp 48429 48435
+ 7997 1
= 48437 17
imp 48438 89
all 48439
imp 48440 89
= 48437 5
imp 48442 89
all 48443
imp 48444 89
imp 123 48445
imp 48441 48446
all 48447
spec 140 671 5506
spec 48448 669 48449
spec 48436 127 48450
= 48399 3113
imp 48452 89
all 48453
imp 48454 89
imp 123 48455
imp 5181 48456
+ 25087 1
= 48458 3446
imp 48459 89
all 48460
imp 48461 89
imp 123 48462
imp 11429 48463
all 48464
= 6148 127
imp 48466 89
all 48467
imp 48468 89
+ 47765 1
= 48470 163
imp 48471 89
all 48472
imp 48473 89
imp 123 48474
imp 48469 48475
all 48476
all 48477
spec 172 142 5506
spec 48478 142 48479
spec 48465 1 48480
spec 48457 5 48481
spec 107 142 5506
mp 34710 48482 48483
mp 219 48484 31700
mp 48425 48451 48485
= 669 127
= 7735 1
imp 48488 48434
spec 125 669 5506
spec 48489 127 48490
mp 48487 48491 5506
mp 48421 48486 48492
mp 48390 48417 48493
mp 48266 48386 48494
mp 47587 5506 48495
intro 48496
= 3115 142
imp 48498 89
all 48499
imp 48500 89
spec 48499 1 5506
= 9032 1340
= 27646 10554
= 3113 142
imp 48504 48505
= 38174 13
= 25087 5
imp 48507 48508
all 48509
spec 46 638 5506
spec 48510 127 48511
spec 48506 142 48512
= 3114 1
+ 7735 638
+ 7243 3113
= 48516 1
* 321 25
* 423 150
= 48519 1
= 48519 3115
refl 48518
law 48522
subst 48521 25 5 5506 48523
subst 48520 636 1340 5506 48524
= 1 48519
* 423 128
+ 7243 3115
= 48527 48528
spec 37993 17 37994
spec 48529 1 48530
subst 48526 48518 48515 48531 48523
subst 48517 48518 1340 48525 48532
= 3114 27646
= 1 7243
refl 7735
law 48536
subst 48535 7735 142 5506 48537
refl 9032
law 48539
subst 48534 142 7735 48538 48540
subst 48514 48515 1340 48533 48541
mp 48503 48513 48542
mp 47584 48502 48543
intro 48544
mp 48501 5506 48545
intro 48546
gen 48547
mp 122 5506 48548
intro 48549
dne 48550
mp 47587 5506 48551
intro 48552
mp 215 48497 48553
intro 48554
dne 48555
mp 47587 5506 48556
intro 48557
gen 48558
mp 48261 5506 48559
intro 48560
dne 48561
mp 39900 5506 48562
intro 48563
gen 48564
mp 604 5506 48565
intro 48566
dne 48567
intro 48568
intro 48569
gen 48570
gen 48571
gen 48572
mp 618 48258 48573
intro 48574
spec 228 0 31735
mp 598 48576 5506
mp 112 48577 6275
intro 48578
gen 48579
mp 600 48575 48580
intro 48581
spec 26246 1 26247
mp 584 5506 5506
intro 48584
intro 48585
mp 591 5506 48586
intro 48587
dne 48588
mp 584 48583 48589
subst 586 1 51 5506 6613
mp 16854 48590 48591
intro 48592
spec 579 1 5506
mp 577 48594 5506
mp 578 48593 48595
intro 48596
intro 48597
gen 48598
mp 595 48582 48599
intro 48600
spec 572 1 5506
spec 571 51 48602
mp 577 48603 5506
mp 97 48604 29229
intro 48605
gen 48606
mp 580 48601 48607
intro 48608
imp 762 2749
imp 136 48610
spec 229 5 5506
spec 48611 1 48612
imp 207 136
imp 613 48614
spec 558 5 5506
spec 48615 1 48616
mp 555 48617 5506
mp 207 48618 5506
mp 123 48613 48619
spec 558 1 5506
spec 557 5 48621
mp 569 48622 5506
mp 29246 48623 5506
mp 219 48620 48624
mp 119 5506 48625
intro 48626
subst 119 0 5 29501 5506
intro 48628
= 48 17
imp 48630 89
all 48631
imp 48632 89
spec 564 5 5506
subst 849 1 0 5506 5506
mp 48633 48634 48635
mp 1774 48629 48636
subst 586 1 5 48637 6613
mp 119 5506 48638
intro 48639
mp 207 48627 48640
intro 48641
dne 48642
mp 119 5506 48643
intro 48644
subst 2749 0 1 6614 5506
intro 48646
spec 564 1 5506
subst 569 5 0 5506 5506
mp 563 48648 48649
mp 206 48647 48650
mp 119 5506 48651
intro 48652
mp 29246 48645 48653
intro 48654
dne 48655
intro 48656
intro 48657
gen 48658
gen 48659
mp 573 48609 48660
intro 48661
= 1 30354
refl 48
law 48664
subst 48663 48 5 5506 48665
subst 2749 48 0 15026 48666
mp 1774 5506 48667
intro 48668
gen 48669
mp 562 5506 48670
intro 48671
dne 48672
intro 48673
gen 48674
mp 565 48662 48675
intro 48676
all 6257
imp 48678 89
= 128 163
imp 48680 89
all 48681
imp 48682 89
= 143 161
imp 48684 89
all 48685
imp 48686 89
= 162 5
imp 48688 89
all 48689
imp 48690 89
imp 48691 977
imp 48687 48692
spec 42051 70 42052
spec 48693 5 48694
= 143 669
imp 48696 89
all 48697
imp 48698 89
imp 250 48699
spec 550 17 5506
spec 48700 1 48701
mp 250 48702 6282
mp 48683 48695 48703
imp 7873 48691
spec 125 70 5506
spec 48705 5 48706
mp 552 48707 5506
mp 48679 48704 48708
intro 48709
= 163 601
subst 48711 1 0 5506 7734
subst 7873 27741 0 30158 48712
subst 2749 70 0 48713 47673
mp 1774 5506 48714
intro 48715
mp 207 48710 48716
mp 132 5506 48717
intro 48718
gen 48719
mp 554 5506 48720
intro 48721
dne 48722
intro 48723
intro 48724
gen 48725
gen 48726
mp 559 48677 48727
intro 48728
+ 6848 1
= 48730 69
imp 48731 89
all 48732
imp 48733 89
= 25 6848
imp 48735 89
all 48736
imp 48737 89
= 128 8364
imp 48739 89
all 48740
imp 48741 89
+ 8364 1
= 48743 5
imp 48744 89
all 48745
imp 48746 89
imp 48747 136
imp 48742 48748
spec 27897 6846 27898
spec 48749 59 48750
= 5 6846
imp 2749 136
spec 125 5 5506
spec 48753 6846 48754
= 1 6848
refl 6846
law 48757
subst 48756 6846 5 6863 48758
mp 48752 48755 48759
mp 48738 48751 48760
= 48743 163
imp 48762 89
all 48763
imp 48764 89
imp 250 48765
imp 27289 48766
= 162 669
imp 48768 89
all 48769
imp 48770 89
imp 123 48771
imp 27344 48772
all 48773
= 30206 163
imp 48775 89
all 48776
imp 48777 89
imp 123 48778
imp 27967 48779
all 48780
all 48781
spec 172 5 5506
spec 48782 5 48783
spec 48774 51 48784
spec 48767 1 48785
mp 3157 48786 27911
mp 250 48787 5506
mp 48734 48761 48788
intro 48789
gen 48790
gen 48791
mp 551 48729 48792
intro 48793
imp 31974 89
= 127 21188
imp 48796 89
imp 3882 48797
imp 48798 89
imp 48799 89
all 48800
imp 48801 89
= 142 24772
imp 48803 89
imp 4342 48804
imp 48805 89
imp 48806 89
all 48807
imp 48808 89
spec 48807 1 5506
= 423 3329
imp 48811 89
all 48812
imp 48813 89
imp 48814 89
imp 3328 48815
imp 48816 89
imp 40882 48817
imp 1294 48818
all 48819
all 48820
imp 48821 40906
imp 48822 89
imp 48823 89
imp 40875 48824
imp 48825 89
imp 48826 89
all 48827
imp 48828 89
spec 3880 17 5506
= 489 40929
imp 48831 89
all 48832
imp 48833 89
+ 40934 487
= 321 48835
imp 48836 89
all 48837
imp 48838 89
imp 48839 89
imp 48834 48840
imp 48841 89
imp 1087 48842
imp 485 48843
all 48844
all 48845
imp 48846 40852
imp 48847 89
imp 48848 89
imp 40927 48849
imp 48850 89
spec 48827 5 5506
= 3324 24114
imp 48853 89
all 48854
imp 48855 89
+ 24119 3322
= 423 48857
imp 48858 89
all 48859
imp 48860 89
imp 48861 89
imp 48856 48862
imp 48863 89
imp 40965 48864
imp 32533 48865
= 3855 40982
imp 48867 89
all 48868
imp 48869 89
+ 40987 3853
= 429 48871
imp 48872 89
all 48873
imp 48874 89
imp 48875 89
imp 48870 48876
imp 48877 89
imp 944 48878
imp 13497 48879
all 48880
spec 48881 5 5506
spec 48866 1 48882
mp 2531 48883 41006
mp 1087 48884 5506
intro 48885
intro 48886
gen 48887
gen 48888
mp 48846 5506 48889
mp 40851 48890 5506
intro 48891
mp 48848 40953 48892
intro 48893
mp 48851 48852 48894
intro 48895
mp 48829 48830 48896
intro 48897
mp 3882 5506 48898
= 2439 41025
imp 48900 89
all 48901
imp 48902 89
+ 41030 2437
= 127 48904
imp 48905 89
all 48906
imp 48907 89
imp 48908 89
imp 48903 48909
imp 48910 89
spec 41064 21188 41106
mp 41050 48912 5506
= 432 22568
imp 48914 89
all 48915
imp 48916 89
+ 22573 430
= 142 48918
imp 48919 89
all 48920
imp 48921 89
imp 48922 89
imp 48917 48923
imp 48924 89
imp 41124 48925
imp 13654 48926
imp 2531 48843
all 48928
spec 48929 142 5506
spec 48927 1 48930
mp 41112 48931 41144
mp 40851 48932 5506
mp 48911 48913 48933
mp 48796 48899 48934
intro 48935
mp 48799 48810 48936
intro 48937
mp 48809 5506 48938
intro 48939
gen 48940
mp 40853 40860 48941
intro 48942
dne 48943
intro 48944
mp 471 5506 23011
intro 48946
dne 48947
mp 469 48945 48948
intro 48949
mp 452 5506 5506
intro 48951
intro 48952
mp 471 5506 48953
intro 48954
dne 48955
mp 452 48950 48956
intro 48957
mp 472 5506 5506
intro 48959
intro 48960
mp 474 5506 48961
intro 48962
dne 48963
mp 472 48958 48964
intro 48965
mp 474 5506 32604
intro 48967
dne 48968
mp 422 48966 48969
intro 48970
mp 475 48971 5506
mp 48802 5506 48972
intro 48973
gen 48974
mp 477 5506 48975
intro 48976
dne 48977
mp 48795 5506 48978
intro 48979
gen 48980
mp 480 5506 48981
intro 48982
dne 48983
intro 48984
gen 48985
gen 48986
gen 48987
mp 544 48794 48988
intro 48989
+ 888 5
= 48991 321
imp 48992 89
all 48993
imp 48994 89
imp 48995 89
imp 390 48996
imp 48997 89
+ 888 17
= 48999 321
imp 49000 89
all 49001
imp 49002 89
imp 49003 89
imp 377 49004
imp 49005 89
+ 43044 127
= 49007 423
imp 49008 89
all 49009
imp 49010 89
imp 49011 89
imp 23895 49012
imp 49013 89
+ 43044 5
= 49015 423
imp 49016 89
all 49017
imp 49018 89
imp 49019 89
imp 23955 49020
imp 49021 89
imp 49022 2749
imp 49014 49023
+ 43056 17
= 49025 429
imp 49026 89
all 49027
imp 49028 89
imp 49029 89
imp 23799 49030
imp 49031 89
= 7 23795
imp 49033 89
all 49034
imp 49035 89
+ 43056 5
= 49037 429
imp 49038 89
all 49039
imp 49040 89
imp 49041 89
imp 49036 49042
imp 49043 89
imp 49044 119
imp 49032 49045
all 49046
= 346 486
imp 49048 89
all 49049
imp 49050 89
imp 49051 89
imp 345 49052
imp 49053 89
= 264 486
imp 49055 89
all 49056
imp 49057 89
imp 49058 89
imp 262 49059
imp 49060 89
imp 49061 119
imp 49054 49062
all 49063
all 49064
spec 365 142 5506
spec 49065 277 49066
spec 49047 5 49067
spec 49024 1 49068
imp 23963 49022
+ 43078 5
= 49071 429
imp 49072 89
all 49073
imp 49074 89
imp 49075 89
imp 935 49076
imp 49077 89
imp 944 49078
all 49079
= 486 293
imp 49081 89
all 49082
imp 49083 89
imp 49084 89
imp 282 49085
imp 49086 89
= 284 486
imp 49088 89
all 49089
imp 49090 89
imp 49091 89
imp 282 49092
imp 49093 89
imp 49087 49094
all 49095
all 49096
spec 370 142 5506
spec 49097 127 49098
spec 49080 17 49099
spec 49070 5 49100
mp 386 49101 5506
mp 49006 49069 49102
spec 49070 1 49100
mp 398 49104 5506
mp 48998 49103 49105
intro 49106
intro 49107
gen 49108
gen 49109
gen 49110
gen 49111
gen 49112
mp 405 48990 49113
intro 49114
mp 282 5506 5506
intro 49116
intro 49117
mp 299 5506 49118
intro 49119
dne 49120
mp 282 5506 49121
spec 49001 1 5506
+ 42908 17
= 49124 1
= 49124 42
= 888 378
spec 66 278 5506
spec 49127 1 49128
refl 284
law 49130
subst 49126 283 292 49129 49131
subst 49125 293 142 42838 49132
mp 285 49123 49133
intro 49134
mp 49003 5506 49135
intro 49136
gen 49137
mp 296 42831 49138
intro 49139
dne 49140
mp 288 49122 49141
intro 49142
intro 49143
gen 49144
gen 49145
gen 49146
gen 49147
mp 371 49115 49148
intro 49149
imp 332 89
all 49151
+ 327 17
= 328 49153
= 10554 9000
imp 49155 15906
spec 30732 17 30733
spec 49156 327 49157
+ 28964 142
= 49159 1
+ 36038 127
+ 28964 127
= 49161 49162
= 453 322
imp 49164 89
all 49165
imp 49166 89
+ 506 127
= 49168 423
+ 36038 142
= 49170 423
imp 49171 219
imp 49169 49172
imp 34034 49173
+ 1298 142
= 49175 429
+ 37156 321
= 49177 429
imp 49178 219
imp 49176 49179
imp 34097 49180
all 49181
+ 1387 321
= 49183 486
+ 37010 17
= 49185 486
imp 49186 219
imp 49184 49187
imp 4619 49188
all 49189
all 49190
+ 1352 127
= 49192 1063
* 1351 1
+ 49194 17
= 49195 1063
imp 49196 219
imp 49193 49197
imp 34584 49198
all 49199
all 49200
all 49201
all 30663
spec 340 321 5506
spec 49203 142 49204
spec 49202 17 49205
spec 49191 127 49206
spec 49182 1 49207
spec 49174 5 49208
mp 49167 49209 5506
mp 332 49210 5506
mp 329 49211 5506
mp 123 48613 49212
= 49159 423
= 49161 423
imp 49215 762
imp 49214 49216
imp 32107 49217
+ 1298 321
= 49219 429
+ 37156 142
= 49221 429
imp 49222 219
imp 49220 49223
imp 32193 49224
all 49225
+ 1387 423
= 49227 486
imp 49228 49187
imp 34486 49229
all 49230
all 49231
spec 49202 127 49205
spec 49232 17 49233
spec 49226 5 49234
spec 49218 1 49235
mp 326 49236 5506
mp 329 49237 5506
mp 332 49238 5506
mp 219 49213 49239
subst 2623 5 1 49240 8729
subst 586 1 5 49241 6613
refl 49153
law 49243
subst 49163 5 1 49242 49244
= 1 49168
refl 331
law 49247
subst 49246 331 321 5506 49248
subst 15908 331 49153 49245 49249
subst 49160 321 49153 49250 5506
mp 49154 49158 49251
mp 11341 5506 49252
intro 49253
gen 49254
mp 49152 5506 49255
intro 49256
dne 49257
mp 37 5506 49258
intro 49259
gen 49260
mp 349 5506 49261
intro 49262
dne 49263
intro 49264
mp 357 5506 5506
intro 49266
intro 49267
mp 359 5506 49268
intro 49269
dne 49270
mp 357 49265 49271
intro 49272
mp 262 5506 5506
intro 49274
intro 49275
mp 359 5506 49276
intro 49277
dne 49278
mp 262 49273 49279
intro 49280
mp 360 49281 5506
intro 49282
mp 350 5506 5506
intro 49284
intro 49285
mp 352 5506 49286
intro 49287
dne 49288
mp 350 49283 49289
intro 49290
intro 31635
intro 49292
mp 352 5506 49293
intro 49294
dne 49295
mp 345 49291 49296
intro 49297
mp 353 49298 5506
intro 49299
intro 49300
gen 49301
gen 49302
gen 49303
gen 49304
mp 366 49150 49305
intro 49306
s 49159
+ 49308 1
= 49309 49159
imp 49310 89
all 49311
imp 49312 89
spec 196 328 5506
+ 49168 1
= 49315 49159
imp 49316 89
all 49317
imp 49318 89
= 49309 49168
imp 49320 89
all 49321
imp 49322 89
+ 22552 321
s 49324
+ 49325 1
+ 36784 142
= 49326 49327
imp 49328 89
all 49329
imp 49330 89
+ 49327 1
= 49332 5
imp 49333 89
all 49334
imp 49335 89
= 49326 5
imp 49337 89
all 49338
imp 49339 89
imp 49336 49340
imp 49331 49341
* 1386 142
+ 49343 423
s 49344
+ 49345 1
= 49346 17
imp 49347 89
all 49348
imp 49349 89
= 49346 5
imp 49351 89
all 49352
imp 49353 89
imp 123 49354
imp 49350 49355
all 49356
s 328
spec 140 49358 5506
spec 49357 331 49359
spec 49342 328 49360
+ 28964 322
+ 49362 1
= 49363 49168
imp 49364 89
all 49365
imp 49366 89
= 49309 49362
imp 49368 89
all 49369
imp 49370 89
+ 22552 424
= 49326 49372
imp 49373 89
all 49374
imp 49375 89
+ 49372 1
= 49377 5
imp 49378 89
all 49379
imp 49380 89
imp 49381 49340
imp 49376 49382
+ 327 319
spec 49357 49384 49359
spec 49383 331 49385
+ 28964 319
+ 49387 1
= 49388 49362
imp 49389 89
all 49390
imp 49391 89
= 49309 49387
imp 49393 89
all 49394
imp 49395 89
+ 22552 322
= 49326 49397
imp 49398 89
all 49399
imp 49400 89
+ 49397 1
= 49402 5
imp 49403 89
all 49404
imp 49405 89
imp 49406 49340
imp 49401 49407
+ 327 258
spec 49357 49409 49359
spec 49408 49384 49410
= 49358 49409
= 49308 1
imp 49413 49340
spec 125 49358 5506
spec 49414 49409 49415
= 1 49387
addS 327 127
law 49418
refl 49409
law 49420
subst 49417 49409 49358 49419 49421
mp 49412 49416 49422
mp 49396 49411 49423
+ 28964 1
= 49425 28964
imp 49426 89
all 49427
imp 49428 89
+ 22552 1
= 49430 22552
imp 49431 89
all 49432
imp 49433 89
+ 22552 5
= 49402 49435
imp 49436 89
all 49437
imp 49438 89
imp 12140 49439
imp 49434 49440
+ 49343 1
= 49442 49343
imp 49443 89
all 49444
imp 49445 89
+ 49343 17
+ 49447 1
+ 49343 5
= 49448 49449
imp 49450 89
all 49451
imp 49452 89
imp 123 49453
imp 49446 49454
all 49455
+ 33234 1
= 49457 127
imp 49458 89
all 49459
imp 49460 89
+ 33234 17
+ 49462 1
= 49463 150
imp 49464 89
all 49465
imp 49466 89
imp 123 49467
imp 49461 49468
all 49469
all 49470
spec 159 327 5506
spec 49471 327 49472
spec 49456 258 49473
spec 49441 319 49474
spec 107 327 5506
mp 49429 49475 49476
mp 326 49477 5506
mp 49392 49424 49478
mp 49371 49386 49479
+ 506 1
= 49481 49168
imp 49482 89
all 49483
imp 49484 89
= 49363 506
imp 49486 89
all 49487
imp 49488 89
= 49377 36784
imp 49490 89
all 49491
imp 49492 89
+ 36784 1
= 49494 5
imp 49495 89
all 49496
imp 49497 89
imp 49498 49381
imp 49493 49499
+ 49343 1386
+ 49501 1
= 49502 17
imp 49503 89
all 49504
imp 49505 89
= 49502 5
imp 49507 89
all 49508
imp 49509 89
imp 123 49510
imp 49506 49511
all 49512
spec 140 49384 5506
spec 49513 330 49514
spec 49500 331 49515
* 322 183
+ 49517 1
= 49518 506
imp 49519 89
all 49520
imp 49521 89
= 49363 49517
imp 49523 89
all 49524
imp 49525 89
* 424 258
= 49377 49527
imp 49528 89
all 49529
imp 49530 89
+ 49527 1
= 49532 5
imp 49533 89
all 49534
imp 49535 89
imp 49536 49381
imp 49531 49537
* 319 6
spec 49513 49539 49514
spec 49538 330 49540
= 49384 49539
= 49362 1
imp 49543 49381
spec 125 49384 5506
spec 49544 49539 49545
= 1 49517
mulS 319 5
law 49548
refl 49539
law 49550
subst 49547 49539 49384 49549 49551
mp 49542 49546 49552
mp 49526 49541 49553
= 49532 1298
imp 49555 89
all 49556
imp 49557 89
imp 22819 49558
imp 13654 49559
+ 36041 1
= 49561 1387
imp 49562 89
all 49563
imp 49564 89
imp 123 49565
imp 13658 49566
all 49567
+ 24235 1
= 49569 163
imp 49570 89
all 49571
imp 49572 89
imp 123 49573
imp 22292 49574
all 49575
all 49576
spec 172 319 5506
spec 49577 319 49578
spec 49568 6 49579
spec 49560 1 49580
mp 41112 49581 41144
mp 201 49582 5506
mp 49522 49554 49583
mp 49489 49516 49584
= 331 331
spec 49483 17 5506
mp 49586 49587 49248
intro 49588
mp 49485 49585 49589
mp 49367 49480 49590
mp 49323 49361 49591
= 331 328
= 49168 1
imp 49594 49336
spec 125 331 5506
spec 49595 328 49596
= 1 49159
refl 328
law 49599
subst 49598 328 321 5506 49600
subst 49594 321 328 49601 5506
mp 49593 49597 49602
mp 49319 49592 49603
mp 49313 49314 49604
intro 49605
mp 201 49606 39518
intro 49607
dne 49608
intro 49609
intro 49610
intro 49611
gen 49612
gen 49613
gen 49614
gen 49615
gen 49616
gen 49617
mp 341 49307 49618
intro 49619
imp 586 89
spec 224 5 24090
mp 219 49622 31700
spec 48753 1 48754
subst 586 1 5 5506 6613
mp 119 49624 49625
mp 123 5506 49626
intro 49627
mp 49621 49623 49628
intro 49629
gen 49630
gen 49631
mp 318 49620 49632
intro 49633
imp 291 89
all 49635
= 48991 17
imp 49637 89
all 49638
imp 49639 89
imp 49640 89
imp 390 49641
imp 49642 89
imp 49643 89
all 49644
imp 49645 89
* 208 5
spec 275 49647 5506
spec 49646 17 49648
imp 398 89
all 49650
imp 49651 89
spec 49650 1 5506
imp 48998 398
* 814 1
+ 49655 5
= 49656 423
imp 49657 89
all 49658
imp 49659 89
imp 49660 89
imp 23512 49661
imp 49662 89
imp 49663 23521
all 49664
= 284 429
imp 49666 89
all 49667
imp 49668 89
imp 49669 89
imp 282 49670
imp 49671 89
= 429 293
imp 49673 89
all 49674
imp 49675 89
imp 49676 89
imp 282 49677
imp 49678 89
imp 49672 49679
all 49680
all 49681
spec 304 127 5506
spec 49682 17 49683
spec 49665 5 49684
spec 49654 1 49685
mp 291 49686 5506
mp 300 49653 49687
intro 49688
mp 49652 5506 49689
intro 49690
gen 49691
mp 49636 49649 49692
intro 49693
dne 49694
gen 49695
gen 49696
gen 49697
mp 311 49634 49698
intro 49699
mp 290 5506 49118
intro 49701
dne 49702
mp 282 5506 49703
mp 288 5506 5506
intro 49705
intro 49706
mp 290 5506 49707
intro 49708
dne 49709
spec 381 1 5506
= 1 49124
subst 49712 284 142 5506 49131
subst 10325 284 293 49132 49713
mp 294 49711 49714
intro 49715
mp 383 5506 49716
intro 49717
gen 49718
mp 287 49710 49719
intro 49720
dne 49721
mp 297 49704 49722
intro 49723
intro 49724
gen 49725
gen 49726
gen 49727
gen 49728
mp 305 49700 49729
intro 49730
= 264 183
imp 49732 89
all 49733
imp 49734 89
imp 49735 89
imp 262 49736
imp 49737 89
imp 49738 89
all 49739
imp 49740 89
imp 274 49741
all 49742
= 31597 0
imp 49744 89
all 49745
imp 49746 89
imp 49747 89
imp 31596 49748
imp 49749 89
imp 49750 89
all 49751
imp 49752 89
ind 274
+ 58 0
= 49755 0
imp 49756 89
all 49757
imp 49758 89
imp 49759 89
imp 256 49760
imp 49761 89
spec 49751 0 5506
* 208 0
+ 49764 0
= 49765 0
spec 49757 0 5506
* 6 0
+ 49768 0
= 49769 1
mul0 208
law 49771
add0 49764
law 49773
subst 49770 49764 0 49772 49774
mp 49766 49767 49775
intro 49776
mp 49759 47233 49777
intro 49778
mp 49762 49763 49779
intro 49780
mp 49753 49754 49781
+ 330 5
= 49783 258
imp 49784 89
all 49785
imp 49786 89
imp 49787 89
imp 10721 49788
imp 49789 89
imp 49790 89
all 49791
imp 49792 89
mp 268 5506 5506
intro 49794
intro 49795
mp 270 5506 49796
intro 49797
dne 49798
+ 36038 5
= 49800 319
imp 49801 89
all 49802
imp 49803 89
imp 49804 89
imp 4076 49805
imp 49806 89
imp 49807 89
all 49808
imp 49809 89
= 6 258
imp 49811 89
= 32847 319
imp 49813 89
all 49814
imp 49815 89
+ 330 183
= 49817 258
imp 49818 89
all 49819
imp 49820 89
imp 49821 89
imp 49816 49822
imp 49823 89
spec 49808 6 5506
imp 8477 89
imp 49826 34216
imp 22819 49827
spec 225 6 5506
spec 49828 258 49829
mp 42252 49830 5506
mp 49812 49831 5506
mp 49816 5506 49832
+ 263 6
= 49834 183
spec 49819 1 5506
+ 327 183
= 49837 1
s 264
s 49153
= 49840 208
refl 49839
law 49842
subst 49841 264 17 5506 49843
addS 263 5
law 49845
subst 49838 49839 183 49844 49846
mp 49835 49836 49847
intro 49848
mp 49821 49833 49849
intro 49850
mp 49824 49825 49851
intro 49852
mp 49810 5506 49853
intro 49854
+ 330 0
= 49856 258
imp 49857 89
all 49858
imp 49859 89
imp 49860 89
imp 12186 49861
imp 49862 89
spec 49808 0 5506
mp 12186 5506 12318
* 258 208
+ 49866 0
= 49867 183
spec 49858 208 5506
+ 49539 0
= 49870 1
+ 263 258
= 49384 1
+ 64 1
+ 64 183
= 49874 49875
subst 47303 6 258 5506 47452
subst 10552 258 6 49877 10577
+ 58 6
refl 49879
law 49880
subst 49876 6 258 49878 49881
subst 49873 49834 183 49847 49882
mulS 258 1
law 49884
add0 49866
law 49886
subst 49871 49866 49872 49885 49887
subst 49871 49872 183 49883 49888
mp 49868 49869 49889
intro 49890
mp 49860 49865 49891
intro 49892
mp 49863 49864 49893
intro 49894
mp 49810 5506 49895
intro 49896
mp 49812 49855 49897
intro 49898
dne 49899
mp 49810 5506 49900
intro 49901
gen 49902
mp 267 49799 49903
intro 49904
dne 49905
intro 49906
mp 270 5506 49276
intro 49908
dne 49909
mp 262 49907 49910
mp 49793 5506 49911
intro 49912
gen 49913
mp 273 5506 49914
intro 49915
dne 49916
intro 49917
gen 49918
mp 49743 49782 49919
gen 49920
mp 276 49731 49921
intro 49922
gen 30912
mp 257 49923 49924
intro 49925
mp 207 33720 30886
intro 49927
gen 49928
mp 252 49926 49929
intro 49930
imp 132 89
= 236 235
= 235 29531
imp 49934 29854
imp 2083 49935
= 29531 236
imp 49937 2748
imp 2962 49938
all 49939
spec 241 5 5506
spec 49940 17 49941
spec 49936 1 49942
imp 47264 801
spec 221 17 5506
spec 49944 5 49945
mp 49932 49946 5506
mp 812 49943 49947
* 127 6
= 1 49949
refl 235
law 49951
subst 49950 235 236 5506 49952
mp 49933 49948 49953
subst 2623 5 17 49954 8729
mp 37 5506 49955
intro 49956
= 29531 235
imp 49958 11341
imp 147 49959
* 142 208
= 49961 236
imp 49962 30419
imp 2955 49963
all 49964
spec 241 17 5506
spec 49965 5 49966
spec 49960 1 49967
mp 132 49968 5506
mp 237 49969 5506
mp 37 5506 49970
intro 49971
mp 49932 49957 49972
intro 49973
dne 49974
intro 49975
gen 49976
gen 49977
gen 49978
mp 245 49931 49979
intro 49980
= 46879 0
= 142 143
= 1 10561
refl 9005
law 49985
subst 49984 9005 127 10565 49986
subst 49983 0 1 6614 49987
subst 11342 128 17 5506 49988
intro 49989
= 49874 0
= 38119 0
imp 49992 206
spec 233 64 5506
spec 49993 1 49994
+ 16067 5
= 49996 1
= 1 47273
mulS 1 5
law 49999
refl 46879
law 50001
subst 49998 46879 49874 50000 50002
subst 49997 46879 0 5506 50003
mp 49991 49995 50004
mp 206 49990 50005
intro 50006
+ 49949 46879
+ 49949 0
= 50008 50009
+ 1 47273
= 50011 6622
= 47273 0
imp 50012 50013
+ 1 47278
= 50015 13
= 47278 5
imp 50016 50017
all 50018
spec 46 46879 5506
spec 50019 0 50020
spec 50014 49949 50021
* 142 183
+ 50023 47273
= 50024 1
* 128 6
* 13648 183
= 50027 1
* 127 183
= 50029 1
+ 50023 0
= 1 50031
add0 49949
law 50033
refl 50009
law 50035
subst 50032 50009 49949 50034 50036
= 1 50023
refl 49949
law 50039
subst 50038 49949 6838 5506 50040
subst 50030 49949 50009 50037 50041
* 1 183
= 50027 50043
refl 50026
law 50045
subst 50044 128 17 5506 50046
subst 50028 6838 50009 50042 50047
+ 2562 127
+ 64 50049
+ 1 50050
= 1 50027
* 9000 5298
* 26594 6101
= 50054 1
+ 1 64
+ 50056 50049
+ 45947 1
+ 5 38119
= 50058 50059
spec 22 64 43391
spec 50060 50049 50061
* 1 5298
* 127 5298
+ 50063 50064
* 5 6101
* 142 6101
+ 50066 50067
= 50068 1
+ 50056 50064
+ 45947 50067
= 50071 50058
= 50067 1
+ 127 2562
spec 10555 2562 10556
+ 8364 163
+ 8261 161
= 50077 1
+ 127 163
+ 142 161
= 50080 143
refl 50079
law 50082
subst 50081 163 2562 6627 50083
= 50077 46226
refl 50076
law 50086
subst 50085 8364 127 13588 50087
subst 50078 50079 50074 50084 50088
spec 13594 5 13600
subst 50073 50076 50074 50089 50090
subst 50073 50074 50049 50075 50091
refl 50070
law 50093
subst 50072 50064 50049 50092 50094
+ 1 50067
= 50068 50096
= 50066 1
+ 52 64
+ 6846 16067
+ 1 16067
= 50100 50101
refl 50099
law 50103
subst 50102 52 1 35199 50104
spec 40485 5 40486
subst 50098 50099 50056 50105 50106
refl 50065
law 50108
subst 50097 50063 50056 50107 50109
subst 50069 50070 50057 50095 50110
* 26594 1
+ 59 671
= 50112 50113
spec 79 127 43503
spec 50114 5298 50115
subst 50055 50065 50057 50111 50116
subst 50055 50057 50051 50062 50117
* 9000 6
* 26594 183
= 50120 50112
refl 50119
law 50122
subst 50121 6 5298 8509 50123
subst 50044 128 9000 26606 50046
subst 50028 50119 50053 50124 50125
subst 50028 50053 50051 50118 50126
subst 50052 50026 50051 50127 50046
+ 50049 50056
+ 2869 142
+ 50130 45947
= 50131 1
+ 64 127
+ 1 50133
+ 2562 50134
+ 16067 142
+ 5 50136
+ 2869 50137
= 50138 1
+ 2562 50133
+ 1 50140
+ 2869 50136
+ 5 50142
= 50143 8
+ 2869 38119
+ 16067 45193
= 50145 50146
spec 46118 64 46119
spec 50147 127 50148
refl 50141
law 50150
subst 50144 50140 50050 50149 50151
spec 46118 1 46119
spec 45195 50133 50153
subst 50139 50141 50051 50152 50154
+ 127 50056
+ 2562 50156
+ 142 45947
+ 2869 50158
= 50159 45193
= 50158 1
+ 127 64
+ 1 50162
+ 142 16067
+ 5 50164
= 50165 8
spec 10555 64 10556
refl 50163
law 50168
subst 50166 50162 50133 50167 50169
spec 18717 64 43803
subst 50161 50163 50134 50170 50171
refl 50157
law 50173
subst 50160 50156 50134 50172 50174
+ 50130 1
+ 2869 143
= 50176 50177
+ 2401 5
+ 50179 1
= 50180 46115
all 50181
spec 23 2562 5506
spec 50182 127 50183
spec 50178 50056 50184
subst 50132 50157 50135 50175 50185
subst 50132 50135 50051 50155 50186
+ 50049 46879
+ 50130 47273
= 50189 50176
= 47273 1
= 47273 59
subst 50192 6 5298 8509 50002
subst 50191 50063 50056 50107 50193
refl 50188
law 50195
subst 50190 46879 50056 50194 50196
= 50024 50011
= 50023 1
= 50023 671
subst 50200 6 5298 8509 50040
subst 50199 50064 50049 50092 50201
refl 50008
law 50203
subst 50198 49949 50049 50202 50204
subst 50025 50188 50129 50197 50205
subst 50025 50129 50051 50187 50206
subst 50025 50051 50026 50128 50207
subst 50025 50026 50009 50048 50208
mp 50010 50022 50209
mp 49982 50007 50210
mp 11341 5506 50211
intro 50212
gen 50213
mp 131 5506 50214
intro 50215
dne 50216
intro 50217
intro 50218
gen 50219
gen 50220
gen 50221
mp 242 49981 50222
intro 50223
+ 5 208
= 50225 0
= 208 0
imp 50226 50227
imp 232 50228
all 50229
= 6622 0
imp 50231 1338
ind 232
mp 50232 50233 30881
= 9 0
nz 8
law 50236
= 3637 1
+ 17 6
= 1 50239
addS 5 1
law 50241
refl 50225
law 50243
subst 50240 50225 9 50242 50244
subst 50238 50225 0 5506 50245
mp 50235 50237 50246
intro 50247
dne 50248
intro 50249
intro 50250
gen 50251
mp 50230 50234 50252
gen 50253
mp 234 50224 50254
intro 50255
spec 33095 1 33096
mp 123 50257 5506
mp 202 50258 5506
mp 201 39883 50259
mp 219 50260 5506
mp 3152 33547 50261
intro 50262
dne 50263
intro 50264
intro 50265
gen 50266
gen 50267
mp 230 50256 50268
intro 50269
spec 2076 1 5506
= 34348 1
= 1 148
refl 150
law 50274
subst 50273 150 17 5506 50275
subst 2604 17 150 50276 10541
= 34348 143
+ 51 9000
+ 127 208
+ 142 6
= 1 50281
= 50281 1
+ 142 5298
= 50284 1
+ 51 13648
= 50286 246
refl 25826
law 50288
subst 50287 128 9000 26606 50289
spec 40379 1 40380
subst 50285 25826 50279 50290 50291
= 50281 143
refl 50280
law 50294
subst 50293 208 246 6902 50295
subst 50283 25825 50279 50292 50296
subst 50282 50280 50279 50297 50295
+ 25823 5
= 50299 1
+ 25823 1
= 50301 40378
spec 36562 127 36563
spec 50302 1 50303
subst 50300 25826 50279 50290 50304
= 34348 13
refl 453
law 50307
subst 50306 258 10551 10575 50308
subst 50272 27825 50279 50305 50309
subst 50272 50279 50280 50298 50310
subst 50278 208 5 31592 50311
subst 50272 150 17 50277 50312
mp 2041 50271 50313
intro 50314
mp 2078 5506 50315
intro 50316
gen 50317
mp 211 33721 50318
intro 50319
dne 50320
mp 2044 5506 50321
intro 50322
= 127 128
subst 50324 0 1 6614 25576
subst 13646 25 5 5506 50325
mp 37 5506 50326
intro 50327
dne 50328
mp 2044 5506 50329
intro 50330
mp 207 50323 50331
intro 50332
dne 50333
mp 2044 5506 50334
intro 50335
gen 50336
mp 122 5506 50337
intro 50338
dne 50339
intro 50340
intro 50341
gen 50342
gen 50343
mp 226 50270 50344
intro 50345
imp 1752 34162
all 50347
imp 221 50348
all 50349
imp 112 89
imp 50351 598
all 50352
ind 221
mp 112 5506 6275
intro 50355
dne 50356
intro 50357
gen 50358
mp 50353 50354 50359
spec 190 1 5506
spec 189 17 50361
spec 49944 1 5506
imp 977 30607
spec 190 17 5506
spec 50364 1 50365
mp 136 50366 5506
subst 24021 208 5 31592 50367
mp 2044 5506 50368
intro 50369
mp 766 50363 50370
mp 762 50362 50371
subst 47260 208 5 31592 50372
mp 29738 5506 50373
intro 50374
gen 50375
mp 211 33721 50376
intro 50377
dne 50378
mp 34162 5506 50379
intro 50380
spec 112 6 5506
subst 34221 0 1 6614 50382
mp 34162 5506 50383
intro 50384
mp 207 50381 50385
intro 50386
dne 50387
intro 50388
gen 50389
intro 50390
gen 50391
mp 50350 50360 50392
mp 222 50346 50393
intro 50394
imp 50227 89
= 6 208
imp 50397 89
all 50398
imp 50399 89
imp 50396 50400
imp 213 50401
all 50402
imp 1338 89
= 0 208
imp 50405 89
all 50406
imp 50407 89
imp 50404 50408
ind 213
mp 1338 5506 6278
intro 50411
dne 50412
intro 50413
mp 50409 50410 50414
= 208 208
spec 50398 1 5506
mp 50416 50417 8985
intro 50418
intro 50419
intro 50420
gen 50421
mp 50403 50415 50422
mp 214 50395 50423
intro 50424
spec 125 1 5506
spec 124 5 50426
subst 2623 5 1 5506 8729
mp 586 50427 50428
mp 219 39884 50429
mp 3152 33547 50430
intro 50431
intro 50432
gen 50433
gen 50434
mp 205 50425 50435
intro 50436
nz 1
law 50438
= 50225 6888
+ 1 6
= 50441 6622
= 6 0
imp 50442 50443
+ 1 183
= 50445 13
= 183 5
imp 50446 50447
all 50448
spec 46 208 5506
spec 50449 0 50450
spec 50444 5 50451
= 50239 1
subst 45715 5 6888 26971 5506
+ 17 5298
= 50455 1
spec 40323 1 40329
subst 50456 36560 45712 45722 50457
= 50239 25
subst 50459 208 246 6902 50244
subst 50453 44716 45712 50458 50460
subst 50453 45712 7 45732 50461
subst 50453 7 6888 50454 50462
mp 50440 50452 50463
mp 50227 50439 50464
mp 89 5506 50465
intro 50466
gen 50467
mp 194 5506 50468
intro 50469
dne 50470
intro 50471
gen 50472
mp 197 50437 50473
intro 50474
spec 30629 1 5506
+ 258 5
= 50477 208
subst 2623 5 25 26874 8729
= 50477 1
+ 51 42
s 25
= 1 23904
= 23904 1
+ 42 51
= 40318 1
+ 1 6101
spec 44717 17 44719
+ 1 5875
= 40331 8
refl 50489
law 50491
subst 50490 5875 6101 9003 50492
+ 20841 1
= 50494 40325
spec 22 17 43391
spec 50495 51 50496
subst 50486 50489 50487 50493 50497
subst 50486 50487 50481 50488 50498
s 42
= 1 40318
+ 42 0
s 50502
= 40349 208
add0 42
law 50505
refl 50503
law 50507
subst 50504 50502 42 50506 50508
addS 42 0
law 50510
subst 50486 50503 50500 50509 50511
refl 50485
law 50513
subst 50501 50485 50500 50512 50514
= 23904 208
refl 50482
law 50517
subst 50516 25 42 47840 50518
subst 50484 50500 50485 50515 50519
subst 50484 50485 50481 50499 50520
subst 50483 50482 50481 50521 50518
+ 10551 5
= 50523 1
= 40372 246
refl 40322
law 50526
subst 50525 25 42 47840 50527
= 27825 25826
spec 36562 17 36563
spec 50529 1 50530
subst 50524 40322 50481 50528 50531
= 50477 13
refl 184
law 50534
subst 50533 183 6101 9019 50535
subst 50480 27791 50481 50532 50536
subst 50480 50481 50482 50522 50537
subst 50478 25 5 50479 50538
mp 185 50476 50539
intro 50540
mp 30631 5506 50541
intro 50542
gen 50543
mp 122 5506 50544
intro 50545
dne 50546
intro 50547
gen 50548
gen 50549
mp 191 50475 50550
intro 50551
spec 145 1 5506
+ 128 5
= 50554 18
= 18763 128
imp 50556 27976
= 41774 8
imp 50558 28021
all 50559
spec 40 128 5506
spec 50560 17 50561
spec 50557 5 50562
+ 13648 17
= 50564 1
+ 1 20841
+ 148 5
= 1 50567
= 50567 1
+ 3097 5
= 50570 1
+ 5 9000
spec 32 127 43667
+ 17 13648
= 50574 25
refl 40325
law 50576
subst 50575 128 9000 26606 50577
spec 40338 1 40342
subst 50571 40325 50572 50578 50579
subst 50571 50572 50566 50573 50580
= 50567 13
refl 174
law 50583
subst 50582 150 20841 40363 50584
subst 50569 50494 50566 50581 50585
subst 50568 174 50566 50586 50584
+ 9000 5
+ 26594 17
= 50589 1
+ 1 150
+ 5 148
= 50592 8
refl 50591
law 50594
subst 50593 150 20841 40363 50595
+ 26594 1
= 50597 18716
spec 22 127 43391
spec 50598 5 50599
subst 50590 50591 50566 50596 50600
= 50564 42
refl 50554
law 50603
subst 50602 128 9000 26606 50604
subst 50565 50588 50566 50601 50605
subst 50565 50566 174 50587 50606
subst 50565 174 18 5506 50607
mp 50555 50563 50608
mp 129 50553 50609
intro 50610
mp 147 5506 50611
intro 50612
gen 50613
mp 177 5506 50614
intro 50615
dne 50616
intro 50617
gen 50618
gen 50619
gen 50620
mp 182 50552 50621
intro 50622
+ 3355 1
= 50624 161
imp 50625 89
all 50626
imp 50627 89
+ 7818 1
= 50629 3355
imp 50630 89
all 50631
imp 50632 89
+ 2562 671
+ 3355 50634
= 50635 161
spec 50631 50634 5506
+ 2869 64
+ 7818 50638
= 50639 533
= 1 9074
refl 893
law 50642
subst 50641 893 142 5506 50643
subst 2944 142 893 50644 10538
* 9074 5
+ 2869 50646
+ 7818 50647
* 9074 1
= 50648 50649
= 1 13648
subst 50651 128 17 5506 13705
subst 2604 17 128 50652 10541
= 50648 1
+ 2562 2401
+ 21188 50655
+ 64 50656
* 893 128
* 9074 13648
= 1 50659
= 50659 1
* 26764 9000
+ 17 423
* 50663 26594
= 50664 1
+ 64 2562
+ 21188 2401
+ 50666 50667
+ 16067 2869
+ 2437 8447
+ 50669 50670
= 50671 1
+ 2562 50667
+ 64 50673
+ 2869 50670
+ 16067 50675
= 50676 38119
+ 2869 25289
+ 2437 45193
= 50678 50679
spec 46118 21188 46119
spec 50680 2401 50681
refl 50674
law 50683
subst 50677 50673 50656 50682 50684
+ 50669 1
= 50686 50146
spec 38995 2562 38996
spec 50687 50667 50688
subst 50672 50674 50657 50685 50689
* 5 9000
* 321 9000
+ 50691 50692
* 17 26594
* 423 26594
+ 50694 50695
= 50696 1
+ 50666 50692
+ 50669 50695
= 50699 50686
= 50695 1
+ 638 3355
+ 3113 7818
= 50703 1
+ 21188 3355
+ 2437 7818
= 50706 25289
refl 50705
law 50708
subst 50707 3355 2401 37884 50709
+ 1 7818
= 50703 50711
refl 50702
law 50713
subst 50712 638 21188 25223 50714
subst 50704 50705 50667 50710 50715
* 423 8
+ 3113 3115
= 50717 50718
spec 37993 1 37994
spec 50719 127 50720
subst 50701 50702 50667 50716 50721
refl 50698
law 50723
subst 50700 50692 50667 50722 50724
+ 1 50695
= 50696 50726
= 50694 1
+ 59 2562
+ 69 2869
= 50730 45969
refl 50729
law 50732
subst 50731 59 64 6857 50733
spec 72 127 38524
subst 50728 50729 50666 50734 50735
refl 50693
law 50737
subst 50727 50691 50666 50736 50738
subst 50697 50698 50668 50725 50739
* 50663 1
+ 70 3115
= 50741 50742
spec 21182 321 21183
spec 50743 9000 50744
subst 50665 50693 50668 50740 50745
subst 50665 50668 50657 50690 50746
* 26764 128
* 50663 13648
= 50749 50741
refl 50748
law 50751
subst 50750 128 9000 26606 50752
* 1 13648
= 50659 50754
spec 36641 5 36642
refl 50658
law 50757
subst 50755 893 26764 50756 50758
subst 50661 50748 50662 50753 50759
subst 50661 50662 50657 50747 50760
subst 50660 50658 50657 50761 50758
+ 21188 2562
+ 64 50763
+ 2401 50764
+ 2437 2869
+ 16067 50766
+ 8447 50767
= 50768 1
+ 2401 50763
+ 64 50770
+ 8447 50766
+ 16067 50772
= 50773 38119
= 50772 1
+ 2401 2562
+ 21188 50776
+ 8447 2869
+ 2437 50778
= 50779 25289
+ 1 8447
= 26731 50781
spec 15 2401 5506
spec 50782 2562 50783
refl 50777
law 50785
subst 50780 50776 50655 50784 50786
+ 8447 25289
+ 2437 26731
= 50788 50789
+ 26538 8
+ 26538 1
+ 5 50792
= 50791 50793
all 50794
spec 34 2401 5506
spec 50795 21188 50796
spec 50790 2562 50797
subst 50775 50777 50656 50787 50798
refl 50771
law 50800
subst 50774 50770 50656 50799 50801
+ 8447 38119
+ 16067 26731
= 50803 50804
spec 50795 64 50796
spec 50805 50763 50806
subst 50769 50771 50657 50802 50807
* 893 1
+ 2562 50809
+ 2401 50810
+ 8447 50647
= 50812 26731
= 50647 1
+ 64 21188
+ 2562 50815
+ 16067 2437
+ 2869 50817
= 50818 1
+ 2562 21188
+ 64 50820
+ 2869 2437
+ 16067 50822
= 50823 38119
spec 45970 21188 45971
refl 50821
law 50826
subst 50824 50820 50763 50825 50827
spec 50147 21188 50148
subst 50819 50821 50764 50828 50829
= 50647 45193
= 50646 1
* 26764 1
* 50663 5
= 50834 1
+ 59 638
+ 69 3113
= 50837 1
+ 64 638
+ 16067 3113
= 50840 38119
refl 50839
law 50842
subst 50841 638 21188 25223 50843
= 50837 27646
refl 50836
law 50846
subst 50845 59 64 6857 50847
subst 50838 50839 50815 50844 50848
spec 50743 1 50744
subst 50835 50836 50815 50849 50850
= 50646 64
refl 50809
law 50853
subst 50852 893 26764 50756 50854
subst 50832 50833 50815 50851 50855
refl 50810
law 50857
subst 50831 50809 50815 50856 50858
subst 50814 50816 50764 50830 50859
refl 50811
law 50861
subst 50813 50810 50764 50860 50862
+ 1 50647
= 50648 50864
+ 3355 50810
refl 50866
law 50867
subst 50865 3355 2401 37884 50868
subst 50654 50811 50765 50863 50869
subst 50654 50765 50657 50808 50870
subst 50654 50657 50658 50762 50871
subst 50650 128 17 50653 50872
subst 50640 893 142 50645 50873
mp 50636 50637 50874
intro 50875
mp 50633 5506 50876
intro 50877
gen 50878
mp 131 5506 50879
intro 50880
dne 50881
mp 50628 5506 50882
intro 50883
gen 50884
mp 146 5506 50885
intro 50886
dne 50887
intro 50888
intro 50889
gen 50890
gen 50891
gen 50892
gen 50893
mp 173 50623 50894
intro 50895
+ 1471 1
= 50897 148
imp 50898 89
all 50899
imp 50900 89
+ 1256 1
= 50902 1471
imp 50903 89
all 50904
imp 50905 89
+ 1471 8
= 50907 148
spec 50904 8 5506
+ 1256 18
= 50910 9000
+ 9074 1
= 50910 50912
= 50910 1
+ 5 25820
+ 1 50915
+ 893 128
+ 9074 13648
= 1 50918
= 50918 1
+ 26764 9000
+ 50663 26594
= 50922 1
+ 1 25820
+ 5 50924
spec 32 25820 43667
+ 321 9000
+ 5 50927
+ 423 26594
+ 17 50929
= 50930 25
= 50929 1
+ 1 1471
+ 5 1256
= 50934 8
spec 36641 127 36642
refl 50933
law 50937
subst 50935 1471 25820 50936 50938
spec 36532 1 36533
spec 25807 127 50940
subst 50932 50933 50924 50939 50941
refl 50928
law 50943
subst 50931 50927 50924 50942 50944
+ 50663 1
+ 17 1542
= 50946 50947
spec 40340 321 40341
spec 50948 9000 50949
subst 50923 50928 50925 50945 50950
subst 50923 50925 50916 50926 50951
+ 26764 128
+ 50663 13648
= 50954 50946
refl 50953
law 50956
subst 50955 128 9000 26606 50957
+ 1 13648
= 50918 50959
refl 50917
law 50961
subst 50960 893 26764 50756 50962
subst 50920 50953 50921 50958 50963
subst 50920 50921 50916 50952 50964
subst 50919 50917 50916 50965 50962
+ 25820 13
+ 27581 18776
= 50968 1
+ 1 26764
+ 127 50970
+ 5 50663
+ 142 50972
= 50973 1
+ 127 26764
+ 1 50975
+ 142 50663
+ 5 50977
= 50978 8
+ 142 25
= 50980 40337
spec 18752 5 18753
spec 50981 321 50982
refl 50976
law 50984
subst 50979 50975 50915 50983 50985
spec 18717 26764 43803
subst 50974 50976 50916 50986 50987
+ 321 13
+ 127 50989
+ 423 18776
+ 142 50991
= 50992 143
= 50991 1
+ 1 893
+ 5 9074
= 50996 8
refl 50995
law 50998
subst 50997 893 26764 50756 50999
spec 25807 5 50940
subst 50994 50995 50970 51000 51001
refl 50990
law 51003
subst 50993 50989 50970 51002 51004
+ 27581 1
+ 142 1542
= 51006 51007
= 48287 18749
all 51009
spec 23 127 5506
spec 51010 321 51011
spec 51008 13 51012
subst 50969 50990 50971 51005 51013
subst 50969 50971 50916 50988 51014
+ 25820 8
+ 27581 18
= 51017 51006
refl 51016
law 51019
subst 51018 8 13 18811 51020
+ 1 18
= 50910 51022
refl 50907
law 51024
subst 51023 1471 25820 50936 51025
subst 50914 51016 50967 51021 51026
subst 50914 50967 50916 51015 51027
subst 50914 50916 50917 50966 51028
subst 50913 128 17 50653 51029
subst 50911 893 142 50645 51030
mp 50908 50909 51031
intro 51032
mp 50906 5506 51033
intro 51034
gen 51035
mp 131 5506 51036
intro 51037
dne 51038
mp 50901 5506 51039
intro 51040
gen 51041
mp 146 5506 51042
intro 51043
dne 51044
intro 51045
intro 51046
gen 51047
gen 51048
gen 51049
gen 51050
mp 160 50896 51051
intro 51052
= 18715 17
spec 27965 8 5506
+ 321 18
= 51056 1
= 51056 13
= 1 5952
subst 51059 13648 127 5506 41890
subst 5151 127 13648 51060 12479
+ 1 26594
+ 5952 5
= 1 51063
= 51063 1
+ 27533 5
= 51066 1
+ 5 10554
spec 32 142 43667
+ 17 893
= 51070 25
refl 18716
law 51072
subst 51071 143 10554 26775 51073
+ 27533 1
+ 17 2951
= 51075 51076
spec 40340 142 40341
spec 51077 1 51078
subst 51067 18716 51068 51074 51079
subst 51067 51068 51062 51069 51080
= 51063 13
spec 25369 5 25370
refl 18763
law 51084
subst 51082 13648 26594 51083 51085
subst 51065 50597 51062 51081 51086
subst 51064 18763 51062 51087 51085
+ 142 13
+ 321 18776
= 51090 1
+ 5 5952
= 51092 8
refl 50959
law 51094
subst 51093 13648 26594 51083 51095
spec 25808 1 25809
spec 18751 5 51097
subst 51091 50959 51062 51096 51098
= 51056 2951
refl 18715
law 51101
subst 51100 8 13 18811 51102
subst 51057 51089 51062 51099 51103
subst 51057 51062 18763 51088 51104
subst 51058 13648 127 51061 51105
subst 51057 128 17 50653 51106
mp 51054 51055 51107
intro 51108
mp 27967 5506 51109
intro 51110
gen 51111
mp 131 5506 51112
intro 51113
dne 51114
mp 2962 5506 51115
intro 51116
gen 51117
mp 131 5506 51118
intro 51119
dne 51120
intro 51121
intro 51122
gen 51123
gen 51124
gen 51125
mp 141 51053 51126
intro 51127
spec 121 0 5506
= 8495 1
subst 51130 5 1 5506 8499
mp 31734 51129 51131
intro 51132
intro 51133
gen 51134
gen 51135
mp 126 51128 51136
intro 51137
= 6882 208
spec 115 51 5506
mp 51139 51140 8987
intro 51141
gen 51142
mp 118 51138 51143
intro 51144
spec 110 1 5506
mp 3 51146 30351
intro 51147
gen 51148
mp 113 51145 51149
intro 51150
= 6622 1
spec 105 0 5506
mp 51152 51153 6892
intro 51154
gen 51155
mp 108 51151 51156
intro 51157
= 6770 0
spec 100 0 5506
mp 51159 51160 6773
intro 51161
gen 51162
mp 103 51158 51163
intro 51164
spec 95 1 5506
mp 56 51166 7723
intro 51167
gen 51168
mp 98 51165 51169
intro 51170
spec 90 51 5506
mp 53 51172 35199
intro 51173
gen 51174
mp 93 51171 51175
intro 51176
* 69 208
* 17 236
= 51178 51179
imp 84 51180
all 51181
* 5 6770
= 1438 51183
ind 84
* 69 0
= 51186 1
= 27741 70
refl 3183
law 51189
subst 51188 0 6770 6776 51190
= 1 27741
mul0 5
law 51193
subst 51192 3183 0 51194 51190
subst 6269 3183 51183 51191 51195
mul0 59
law 51197
subst 51187 0 51183 51196 51198
mp 51184 51185 51199
* 786 6
= 51201 1
+ 82 69
* 786 5
+ 51204 786
= 51205 1
+ 83 69
+ 46359 786
= 51208 1
* 17 6834
* 127 6835
= 51211 601
mulS 5 1
law 51213
subst 6839 236 6834 51214 6904
refl 51210
law 51216
subst 51212 6834 236 51215 51217
= 1 51211
* 127 2590
+ 46359 601
= 51220 51221
spec 25296 59 25297
spec 51222 5 51223
subst 51219 51210 51207 51224 51217
subst 51209 51210 51179 51218 51225
= 51205 45529
refl 51203
law 51228
subst 51227 82 83 5506 51229
subst 51206 51207 51179 51226 51230
mulS 69 1
law 51232
subst 51202 51203 51179 51231 51233
intro 51234
gen 51235
mp 51182 51200 51236
gen 51237
gen 51238
mp 87 51177 51239
intro 51240
* 2956 5
= 51242 1
* 1 18
* 5 2956
= 51245 1
+ 6854 64
+ 2562 16067
= 51248 1
+ 70 64
+ 163 16067
= 51251 6255
spec 66 1 5506
spec 65 5 51253
refl 51250
law 51255
subst 51252 64 59 51254 51256
= 51248 50101
spec 65 17 51253
refl 51247
law 51260
subst 51258 6854 70 51259 51261
subst 51249 51250 77 51257 51262
spec 40472 5 40474
subst 51246 51247 77 51263 51264
* 2956 1
* 1 2956
= 51266 51267
spec 66 18 5506
spec 51268 1 51269
subst 51243 51244 77 51265 51270
gen 51271
gen 51272
gen 51273
mp 81 51241 51274
intro 51275
* 17 50225
+ 69 235
= 51277 51278
imp 72 51279
all 51280
* 5 6622
+ 59 3183
= 51282 51283
ind 72
* 17 6888
= 51286 1
+ 59 0
+ 69 0
= 51289 2590
refl 51288
law 51291
subst 51290 0 3183 51195 51292
= 1 51289
add0 59
law 51295
subst 51294 51288 59 51296 51292
subst 11343 51288 51283 51293 51297
= 51286 70
refl 51282
law 51300
subst 51299 6622 1 6892 51301
subst 51287 59 51283 51298 51302
mp 51284 51285 51303
* 127 50239
= 51305 1
* 17 9
* 127 3637
= 51308 1
+ 68 17
* 127 18
+ 51311 127
= 51312 1
+ 71 17
+ 786 163
+ 51315 127
= 51316 1
+ 70 17
+ 69 51318
+ 163 127
+ 786 51320
= 51321 2702
mulS 17 1
law 51323
subst 49950 235 51318 51324 49952
refl 51319
law 51326
subst 51322 51318 235 51325 51327
+ 51315 1
+ 786 6255
= 51329 51330
+ 30404 1
+ 2733 8
= 51332 51333
all 51334
spec 23 69 5506
spec 51335 70 51336
spec 51331 17 51337
subst 51317 51319 51278 51328 51338
= 51312 9000
refl 51310
law 51341
subst 51340 68 71 5506 51342
subst 51313 51314 51278 51339 51343
mulS 17 8
law 51345
subst 51309 51310 51278 51344 51346
= 51305 601
refl 51277
law 51349
subst 51348 50225 9 50242 51350
subst 51306 51307 51278 51347 51351
intro 51352
gen 51353
mp 51281 51304 51354
gen 51355
gen 51356
mp 75 51276 51357
intro 51358
= 236 49647
imp 65 51360
all 51361
= 6770 48
ind 65
= 3183 1
subst 48663 48 0 15026 48665
subst 51365 0 48 51366 6773
mp 51363 51364 51367
= 1 41462
spec 62 1 5506
spec 61 5 51370
refl 49647
law 51372
subst 51369 49647 6837 51371 51373
subst 6908 59 64 5506 6910
subst 6836 6837 49647 51374 51375
subst 6840 6834 49647 51376 51214
intro 51377
gen 51378
mp 51362 51368 51379
gen 51380
mp 67 51359 51381
intro 51382
* 6 208
+ 236 208
= 51384 51385
imp 61 51386
all 51387
+ 6770 0
= 49764 51389
ind 61
= 49768 1
+ 3183 0
= 1 51393
add0 6770
law 51395
refl 51389
law 51397
subst 51394 51389 6770 51396 51398
subst 6269 6770 51389 51399 6776
subst 51392 0 51389 51400 49772
mp 51390 51391 51401
* 183 6
= 51403 1
+ 713 183
= 51405 1
+ 60 6
+ 69 5
+ 51408 183
= 51409 1
+ 60 5
s 51411
+ 51408 17
s 51413
= 51414 1
+ 6834 1
s 51416
+ 6835 5
s 51418
= 51419 1
+ 6834 208
+ 6835 6
= 51422 50441
refl 51421
law 51424
subst 51423 6834 236 51215 51425
= 1 51422
addS 6834 1
law 51428
subst 51427 51421 51417 51429 51425
subst 51420 51421 51385 51426 51430
= 51414 208
+ 51408 1
+ 2590 5
= 51433 51434
+ 876 1
+ 2702 5
= 51436 51437
all 51438
spec 29 59 5506
spec 51439 1 51440
spec 51435 5 51441
refl 51412
law 51443
subst 51432 51411 51416 51442 51444
subst 51415 51417 51385 51431 51445
addS 60 5
law 51447
subst 51410 51412 51385 51446 51448
= 51405 50445
subst 51450 58 60 5506 49881
subst 51406 51407 51385 51449 51451
mulS 6 1
law 51453
subst 51404 49879 51385 51452 51454
intro 51455
gen 51456
mp 51388 51402 51457
gen 51458
mp 63 51383 51459
intro 51460
* 51 208
= 51462 208
imp 56 51463
all 51464
= 24529 0
ind 56
mp 51466 51467 24613
* 51 6
= 51469 1
+ 55 51
+ 408 51
= 51472 1
+ 55 0
s 51474
+ 408 0
s 51476
= 51477 1
s 55
= 409 208
refl 51479
law 51481
subst 51480 55 1 5506 51482
= 51477 208
add0 55
law 51485
refl 51475
law 51487
subst 51484 51474 55 51486 51488
subst 51478 51479 208 51483 51489
addS 55 0
law 51491
subst 51473 51475 208 51490 51492
mulS 51 1
law 51494
subst 51470 51471 208 51493 51495
intro 51496
gen 51497
mp 51465 51468 51498
mp 57 51461 51499
intro 51500
= 6846 1
+ 6770 1
+ 3183 5
= 51504 1
= 51504 13
refl 51503
law 51507
subst 51506 6770 0 6773 51508
subst 51505 2 1 30351 51509
mulS 1 0
law 51511
subst 51502 51503 1 51510 51512
gen 51513
mp 54 51501 51514
intro 51515
* 0 208
= 51517 0
imp 49 51518
all 51519
* 0 0
= 51521 0
ind 49
mul0 0
law 51524
mp 51522 51523 51525
* 0 6
= 51527 1
+ 48 0
+ 30354 0
= 51530 1
add0 48
law 51532
subst 51531 48 0 5506 51533
mulS 0 1
law 51535
subst 51528 51529 0 51534 51536
intro 51537
gen 51538
mp 51520 51526 51539
mp 50 51516 51540
intro 51541
= 128 25
imp 51543 11341
= 143 8
imp 51545 30419
all 51546
spec 40 17 5506
spec 51547 5 51548
spec 51544 1 51549
= 150 1
= 20841 1
spec 14 5 6883
subst 51552 13 8 51553 5506
subst 51551 42 8 51554 47840
mp 36 51550 51555
intro 51556
gen 51557
gen 51558
gen 51559
mp 47 51542 51560
intro 51561
+ 17 208
= 51563 50225
imp 51564 37
imp 38 51565
all 51566
= 6888 6622
imp 51568 119
ind 38
subst 51130 6622 1 6892 5506
subst 2749 6888 1 51571 26971
intro 51572
mp 51569 51570 51573
= 50482 9
inj 25 8
law 51576
= 40313 1
subst 51578 50225 9 50242 5506
= 1 40313
addS 17 1
law 51581
refl 51563
law 51583
subst 51580 51563 50482 51582 51584
subst 50484 51563 9 51579 51585
mp 51575 51577 51586
mp 36 5506 51587
intro 51588
intro 51589
gen 51590
mp 51567 51574 51591
gen 51592
gen 51593
mp 41 51562 51594
intro 51595
+ 127 18
= 51597 1
+ 2956 5
= 51599 1
+ 18776 1
+ 3099 1
= 51602 44039
spec 40340 17 40341
spec 51603 1 51604
= 51599 13
spec 9001 5 9002
refl 19
law 51608
subst 51606 18 18776 51607 51609
subst 51600 51601 31 51605 51610
= 1 51599
= 27818 44038
spec 18765 5 18766
spec 51613 1 51614
subst 51612 19 20 51615 51609
subst 51598 19 31 51611 51616
gen 51617
gen 51618
gen 51619
mp 35 51596 51620
intro 51621
+ 17 13
+ 150 17
= 1 51624
spec 18765 1 18766
spec 40339 5 51626
refl 26
law 51628
subst 51625 26 51623 51627 51629
= 51597 128
refl 20
law 51632
subst 51631 8 13 18811 51633
subst 51598 51623 26 51630 51634
subst 51600 20 26 51635 51615
gen 51636
gen 51637
gen 51638
mp 30 51622 51639
intro 51640
+ 18 208
+ 17 50225
= 51642 51643
imp 21 51644
all 51645
+ 8 0
+ 5 6622
= 51647 51648
ind 21
+ 18 0
= 51651 1
= 18 25
= 1 6888
refl 6622
law 51655
subst 51654 6622 1 6892 51656
subst 51653 1 6622 51657 13922
add0 8
law 51659
subst 51652 8 51648 51658 51660
mp 51649 51650 51661
+ 2956 6
= 51663 1
s 19
s 51599
= 51666 1
s 20
s 51597
= 51669 1
+ 17 9
+ 127 3637
= 51672 128
refl 51671
law 51674
subst 51673 9 50225 50245 51675
= 1 51672
addS 17 8
law 51678
subst 51677 51671 51668 51679 51675
subst 51670 51671 51643 51676 51680
= 51666 208
refl 51665
law 51683
subst 51682 19 20 5506 51684
subst 51667 51668 51643 51681 51685
addS 18 1
law 51687
subst 51664 51665 51643 51686 51688
intro 51689
gen 51690
mp 51646 51662 51691
gen 51692
gen 51693
mp 24 51641 51694
intro 51695
= 50225 45707
imp 14 51697
all 51698
= 6622 2
ind 14
= 1 22054
subst 51702 2 1 30351 22104
subst 31734 1 2 51703 6892
mp 51700 51701 51704
s 13
= 1 45710
spec 11 1 5506
spec 10 5 51708
subst 51707 45707 51706 51709 45738
= 3637 208
refl 9
law 51712
subst 51711 8 13 5506 51713
subst 50238 51706 45707 51710 51714
subst 50453 9 45707 51715 50242
intro 51716
gen 51717
mp 51699 51705 51718
gen 51719
mp 16 51696 51720
intro 51721
+ 6 208
s 50225
= 51723 51724
imp 10 51725
all 51726
+ 208 0
= 51728 6887
ind 10
+ 6 0
= 51731 1
subst 50397 1 6622 51657 8985
add0 208
law 51734
subst 51732 208 6887 51733 51735
mp 51729 51730 51736
+ 183 6
= 51738 1
s 7
s 45713
= 51741 1
s 9
s 3637
= 51744 208
refl 51743
law 51746
subst 51745 9 50225 50245 51747
= 51741 208
refl 51740
law 51750
subst 51749 7 9 5506 51751
subst 51742 51743 51724 51748 51752
addS 6 1
law 51754
subst 51739 51740 51724 51753 51755
intro 51756
gen 51757
mp 51727 51737 51758
gen 51759
mp 12 51722 51760
intro 51761
+ 0 208
= 51763 208
imp 3 51764
all 51765
= 24603 0
ind 3
mp 51767 51768 24605
+ 0 6
= 51770 1
s 2
s 22054
= 51773 208
refl 51772
law 51775
subst 51774 2 1 5506 51776
addS 0 1
law 51778
subst 51771 51772 208 51777 51779
intro 51780
gen 51781
mp 51766 51769 51782
mp 4 51762 51783"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 11
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 8
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 11
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 6
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 5
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 3
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 2
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 5
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 2
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 3 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 11 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 10 result16
    (link Peanis.Theory.pa target part16.rest 8 result17
    (link Peanis.Theory.pa target part17.rest 11 result18
    (link Peanis.Theory.pa target part18.rest 6 result19
    (link Peanis.Theory.pa target part19.rest 5 result20
    (link Peanis.Theory.pa target part20.rest 3 result21
    (link Peanis.Theory.pa target part21.rest 2 result22
    (link Peanis.Theory.pa target part22.rest 5 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 2 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → False)))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))))))))))))))))) :=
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
