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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
= 27 11
imp 28 7
all 29
imp 30 7
* 1 11
s 32
= 4 33
imp 34 7
all 35
imp 36 7
v n2
* 3 33
+ 39 1
= 38 40
imp 41 7
all 42
imp 43 7
imp 44 7
imp 37 45
imp 46 7
s 38
+ 48 3
v n6
= 49 50
imp 51 7
all 52
imp 53 7
s 11
+ 55 3
* 48 5
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 11
= 13 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n7
* 11 72
s 73
+ 74 3
s 48
* 76 5
s 77
= 75 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 73
= 13 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
imp 71 91
imp 54 92
all 93
all 94
s 5
+ 96 3
s 13
* 98 11
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 5
= 38 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 95 114
imp 115 7
imp 116 7
imp 47 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
v n5
* 126 11
+ 38 127
* 126 3
+ 1 129
= 128 130
imp 131 7
all 132
imp 133 7
imp 134 7
all 135
imp 136 7
imp 137 7
imp 125 138
imp 139 7
imp 140 7
all 141
imp 142 7
* 5 3
= 144 38
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 31 150
imp 26 151
all 152
all 153
all 154"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
+ 51 1
= 226 5
imp 227 89
all 228
imp 229 89
imp 230 207
all 231
= 226 6
imp 233 89
all 234
imp 235 89
all 236
s 122
= 7 238
imp 239 89
all 240
imp 241 89
* 238 1
+ 243 5
= 244 17
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
imp 251 89
all 252
imp 253 89
all 254
all 255
* 178 122
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 137
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
* 1 258
+ 272 5
= 137 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 262 278
imp 279 89
imp 271 280
all 281
all 282
all 283
all 284
imp 280 89
all 286
imp 287 89
all 288
all 289
all 290
= 7 17
imp 292 89
all 293
imp 294 89
imp 210 295
all 296
all 297
s 137
+ 299 1
v n5
s 301
= 300 302
imp 303 89
all 304
imp 305 89
* 299 5
+ 307 122
= 308 301
* 299 1
+ 310 17
= 311 301
imp 312 214
imp 309 313
imp 306 314
all 315
all 316
all 317
all 318
all 319
all 320
= 179 238
imp 322 89
all 323
imp 324 89
+ 243 17
= 326 137
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
= 244 137
imp 334 89
all 335
imp 336 89
imp 337 89
imp 242 338
imp 339 89
imp 340 114
imp 333 341
all 342
all 343
all 344
all 345
imp 280 271
all 347
all 348
all 349
all 350
* 238 137
s 352
= 179 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 17
= 301 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
= 7 353
imp 367 89
all 368
imp 369 89
+ 358 5
= 301 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 370 376
imp 377 89
imp 378 114
imp 366 379
all 380
all 381
all 382
all 383
all 384
s 51
+ 386 1
* 51 5
s 388
= 387 389
imp 390 89
all 391
imp 392 89
* 1 389
+ 394 51
= 17 395
imp 396 89
all 397
imp 398 89
imp 399 89
imp 393 400
imp 401 89
v n6
s 403
= 179 404
imp 405 89
all 406
imp 407 89
v n7
* 5 409
s 410
+ 411 1
s 178
* 413 122
s 414
= 412 415
imp 416 89
all 417
imp 418 89
* 1 415
+ 420 410
= 137 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 419 426
imp 427 89
imp 280 428
imp 408 429
all 430
all 431
+ 238 1
s 299
* 434 5
s 435
= 433 436
imp 437 89
all 438
imp 439 89
* 1 436
+ 441 122
= 17 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 440 447
imp 448 89
imp 449 89
imp 432 450
imp 451 89
imp 452 89
imp 402 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
= 179 409
imp 462 89
all 463
imp 464 89
v n8
* 5 466
s 467
+ 468 1
= 469 415
imp 470 89
all 471
imp 472 89
+ 420 467
= 137 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 473 479
imp 480 89
imp 280 481
imp 465 482
all 483
all 484
* 302 5
s 486
= 433 487
imp 488 89
all 489
imp 490 89
* 1 487
+ 492 122
= 17 493
imp 494 89
all 495
imp 496 89
imp 497 89
imp 491 498
imp 499 89
imp 500 89
imp 485 501
imp 502 89
imp 503 89
imp 402 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
* 1 122
= 5 513
imp 514 89
imp 512 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 461 520
all 521
all 522
all 523
= 25 69
imp 525 89
all 526
imp 527 89
imp 230 528
all 529
all 530
= 70 5
imp 532 89
all 533
imp 534 89
imp 202 118
imp 535 536
all 537
all 538
= 48 5
imp 540 89
all 541
imp 542 89
imp 543 201
all 544
= 59 17
imp 546 89
all 547
imp 548 89
imp 549 114
imp 535 550
all 551
all 552
= 59 51
imp 554 89
all 555
imp 556 89
= 1 51
imp 557 558
all 559
= 387 5
imp 561 89
all 562
imp 563 89
imp 558 89
= 1 5
imp 565 566
imp 549 567
all 568
imp 569 89
imp 564 570
imp 571 89
imp 557 89
imp 572 573
all 574
= 8 0
imp 576 89
all 577
imp 578 89
imp 579 201
all 580
* 122 1
= 582 17
imp 583 89
all 584
imp 585 89
= 582 18
imp 587 89
all 588
imp 589 89
= 582 5
imp 591 89
all 592
imp 593 89
imp 590 594
imp 586 595
all 596
all 597
all 598
imp 590 586
imp 594 600
all 601
all 602
all 603
+ 17 158
+ 0 582
= 605 606
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 535
all 614
all 615
* 301 5
+ 137 617
* 301 1
+ 122 619
= 618 620
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
+ 122 617
+ 17 619
= 628 629
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
= 618 629
imp 637 89
all 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 636 643
imp 627 644
all 645
all 646
all 647
all 648
* 137 5
+ 122 650
* 137 1
+ 17 652
= 651 653
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
+ 17 650
+ 122 652
= 661 662
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 660 669
all 670
all 671
all 672
imp 535 613
all 674
all 675
= 582 69
imp 677 89
all 678
imp 679 89
imp 586 680
all 681
all 682
all 683
= 179 403
imp 685 89
all 686
imp 687 89
imp 688 429
all 689
all 690
s 307
= 433 692
imp 693 89
all 694
imp 695 89
* 1 692
+ 697 122
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 696 703
imp 704 89
imp 705 89
imp 691 706
imp 707 89
imp 708 89
imp 402 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
+ 17 617
+ 51 619
= 718 719
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 726 89
imp 717 727
imp 728 89
imp 729 89
all 730
hyp
= 17 203
imp 733 89
all 734
= 226 17
imp 736 89
all 737
imp 738 89
spec 231 5 732
mp 739 740 732
v n9
* 5 742
s 743
+ 744 1
= 745 415
imp 746 89
all 747
imp 748 89
+ 420 743
= 137 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 749 755
imp 756 89
imp 280 757
imp 688 758
all 759
all 760
imp 761 706
imp 762 89
imp 763 89
imp 402 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
* 1 137
= 17 773
imp 774 89
imp 772 775
imp 776 89
imp 777 89
all 778
= 179 302
imp 780 89
all 781
imp 782 89
imp 783 482
all 784
all 785
s 238
* 787 5
s 788
= 300 789
imp 790 89
all 791
imp 792 89
* 1 789
+ 794 137
= 17 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 793 800
imp 801 89
imp 802 89
imp 786 803
imp 804 89
imp 805 89
imp 402 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 408 758
all 815
all 816
imp 817 450
imp 818 89
imp 819 89
imp 402 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
v n10
* 5 829
s 830
+ 831 1
= 832 415
imp 833 89
all 834
imp 835 89
+ 420 830
= 137 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 280 844
imp 465 845
all 846
all 847
imp 848 501
imp 849 89
imp 850 89
imp 402 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
* 1 301
= 5 860
imp 861 89
imp 859 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
imp 408 845
all 869
all 870
imp 871 450
imp 872 89
imp 873 89
imp 402 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
v n11
* 5 883
s 884
+ 885 1
= 886 415
imp 887 89
all 888
imp 889 89
+ 420 884
= 137 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 890 896
imp 897 89
imp 280 898
imp 465 899
all 900
all 901
imp 902 501
imp 903 89
imp 904 89
imp 402 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
* 1 403
= 5 914
imp 915 89
imp 913 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 882 921
all 922
spec 523 122 732
spec 923 1 924
spec 868 5 925
= 179 301
imp 927 89
all 928
imp 929 89
imp 930 758
all 931
all 932
+ 302 1
* 238 5
s 935
= 934 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 301
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 933 950
imp 951 89
imp 952 89
imp 402 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
subst 961 17 203 732 732
mp 814 926 962
* 403 1
= 964 51
imp 965 89
all 966
imp 967 89
= 387 403
imp 969 89
all 970
imp 971 89
= 59 409
imp 973 89
all 974
imp 975 89
= 1 403
imp 565 977
imp 976 978
all 979
imp 980 89
imp 972 981
imp 982 89
spec 574 301 732
mp 983 984 732
* 409 5
+ 51 986
* 409 1
+ 0 988
= 987 989
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
* 466 5
+ 17 997
* 466 1
+ 0 999
= 998 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 988 5
imp 1008 89
all 1009
imp 1010 89
imp 1007 1011
spec 615 301 732
spec 1012 51 1013
+ 137 986
= 1015 989
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
+ 137 988
= 987 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
+ 51 997
+ 301 999
= 1031 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
+ 301 997
+ 17 999
= 1040 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 1031 1041
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1048 1055
imp 1039 1056
* 742 5
+ 51 1058
* 742 1
+ 122 1060
= 1059 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
+ 122 1058
+ 17 1060
= 1069 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
= 1059 1070
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1077 1084
imp 1068 1085
all 1086
* 829 5
+ 137 1088
* 829 1
+ 122 1090
= 1089 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
+ 122 1088
+ 17 1090
= 1099 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
= 1089 1100
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1107 1114
imp 1098 1115
all 1116
all 1117
spec 648 301 732
spec 1118 51 1119
spec 1087 17 1120
spec 1057 0 1121
+ 51 988
= 1015 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 998 1032
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1048 1137
+ 17 1058
= 1139 1061
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1077 1146
all 1147
spec 672 301 732
spec 1148 17 1149
spec 1138 51 1150
mp 1130 1151 732
mp 1030 1122 1152
= 964 122
imp 1154 89
all 1155
imp 1156 89
imp 1011 1007
spec 675 301 732
spec 1158 17 1159
= 1 122
refl 17
law 1162
subst 1161 17 773 732 1163
= 619 860
spec 66 137 732
spec 1165 1 1166
= 964 301
imp 1168 89
all 1169
imp 1170 89
= 988 403
imp 1172 89
all 1173
imp 1174 89
* 403 5
= 988 1176
imp 1177 89
all 1178
imp 1179 89
imp 1175 1180
= 999 17
imp 1182 89
all 1183
imp 1184 89
= 999 69
imp 1186 89
all 1187
imp 1188 89
imp 1185 1189
all 1190
spec 683 301 732
spec 1191 137 1192
spec 1181 1 1193
mp 1171 1194 732
subst 1011 652 773 1167 1195
subst 1011 773 17 1164 1196
mp 1157 1160 1197
mp 1022 1153 1198
mp 996 1014 1199
mp 968 985 1200
intro 1201
mp 774 732 732
intro 1203
intro 1204
mp 776 732 1205
intro 1206
dne 1207
mp 774 1202 1208
intro 1209
mp 772 732 732
intro 1211
intro 1212
mp 776 732 1213
intro 1214
dne 1215
mp 772 1210 1216
intro 1217
mp 777 1218 732
mp 89 732 1219
intro 1220
gen 1221
mp 779 963 1222
intro 1223
dne 1224
mp 89 732 1225
intro 1226
gen 1227
mp 735 741 1228
intro 1229
dne 1230
intro 1231
mp 726 732 732
intro 1233
intro 1234
mp 728 732 1235
intro 1236
dne 1237
mp 726 1232 1238
intro 1239
mp 717 732 732
intro 1241
intro 1242
mp 728 732 1243
intro 1244
dne 1245
mp 717 1240 1246
intro 1247
mp 729 1248 732
mp 89 732 1249
intro 1250
gen 1251
mp 731 732 1252
intro 1253
dne 1254
intro 1255
intro 1256
intro 1257
intro 1258
gen 1259
gen 1260
gen 1261
intro 1262
* 122 17
= 652 1264
imp 1265 89
all 1266
imp 1267 89
* 122 64
= 1269 69
spec 1266 64 732
* 5 17
* 137 1272
= 1273 1
* 582 5
* 650 17
* 1 17
= 1276 1277
refl 1275
law 1279
subst 1278 582 17 732 1280
= 1 1276
* 650 1
* 137 59
= 1283 1284
* 617 1
* 301 59
= 1286 1287
all 1288
spec 86 122 732
spec 1289 1 1290
spec 1285 5 1291
subst 1282 1275 1269 1292 1280
subst 1274 1275 69 1281 1293
mp 1270 1271 1294
intro 1295
mp 1268 732 1296
intro 1297
gen 1298
mp 585 732 1299
intro 1300
dne 1301
intro 1302
gen 1303
gen 1304
gen 1305
mp 684 1263 1306
intro 1307
+ 0 652
= 651 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
* 122 0
+ 17 1317
= 1318 606
imp 1319 89
all 1320
imp 1321 89
spec 1314 0 732
* 17 0
+ 5 1324
+ 0 70
= 1325 1326
spec 1320 1 732
= 1318 1
= 17 1
= 158 1
+ 0 158
= 1 1332
= 1332 1
+ 0 1277
spec 3 1277 732
= 1332 2
= 582 513
spec 66 17 732
spec 1338 1 1339
refl 1326
law 1341
subst 1337 70 1277 1340 1342
subst 1334 1335 1277 1336 1343
subst 1333 1326 1277 1344 1342
subst 1331 1277 1326 1345 1340
= 1 158
refl 70
law 1348
subst 1347 70 5 732 1349
subst 1330 70 1326 1346 1350
+ 5 0
add0 5
law 1353
= 1318 25
mul0 17
law 1356
refl 1325
law 1358
subst 1355 1324 0 1357 1359
subst 1329 1352 5 1354 1360
subst 1329 5 1326 1351 1361
mp 1327 1328 1362
intro 1363
mp 1322 1323 1364
intro 1365
mp 1316 732 1366
intro 1367
gen 1368
mp 534 732 1369
intro 1370
dne 1371
intro 1372
gen 1373
gen 1374
mp 676 1308 1375
intro 1376
+ 137 619
= 628 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
+ 137 1176
+ 301 964
= 1386 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
spec 1392 1 732
= 653 651
spec 1380 5 732
* 301 17
+ 137 1398
= 1 1399
refl 651
law 1401
subst 1400 651 653 732 1402
mp 1396 1397 1403
intro 1404
mp 1382 1395 1405
intro 1406
mp 1394 732 1407
intro 1408
gen 1409
mp 656 732 1410
intro 1411
dne 1412
mp 1385 732 1413
intro 1414
gen 1415
mp 659 732 1416
intro 1417
dne 1418
intro 1419
gen 1420
gen 1421
gen 1422
mp 673 1377 1423
intro 1424
+ 301 1176
+ 122 964
= 1426 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
+ 403 986
= 1435 1023
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
+ 301 986
= 1443 1023
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
+ 409 997
= 1450 1032
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
+ 466 1058
+ 403 1060
= 1458 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
* 466 143
+ 409 1467
= 1468 1032
imp 1469 89
all 1470
imp 1471 89
spec 1464 145 732
* 409 145
+ 403 1474
* 409 25
+ 137 1476
= 1475 1477
spec 1470 25 732
= 1468 1
* 409 122
+ 403 1481
+ 1482 986
* 466 137
+ 409 1484
* 466 17
+ 1485 1486
= 1487 1
* 409 17
+ 301 1489
+ 1490 986
* 466 122
+ 403 1492
+ 1493 1486
= 1494 1
+ 1443 1489
+ 403 1486
+ 1497 1492
= 1498 1
+ 1023 1489
+ 1040 1492
= 1501 1
* 1 409
* 17 409
+ 1504 137
+ 1503 1505
* 466 145
+ 301 1507
= 1 1508
= 1508 1
+ 1503 1504
+ 137 1511
* 122 466
+ 467 1513
+ 301 1514
= 1515 1
+ 137 1504
+ 1503 1517
+ 301 1513
+ 467 1519
+ 467 1
= 1520 1521
+ 301 1
+ 1 301
= 1523 1524
spec 15 137 732
spec 1525 1504 1526
refl 1518
law 1528
subst 1522 1517 1505 1527 1529
+ 301 1521
+ 467 1523
= 1531 1532
+ 403 8
+ 403 1
+ 5 1535
= 1534 1536
all 1537
spec 34 137 732
spec 1538 1503 1539
spec 1533 1504 1540
subst 1516 1518 1506 1530 1541
= 1508 1523
= 1507 1
* 409 42
+ 5 122
* 466 1546
= 1547 1
+ 988 1489
+ 997 1492
= 1550 1
+ 1503 1489
+ 467 1492
= 1553 1521
* 1 466
= 999 1555
spec 66 409 732
spec 1556 17 1557
refl 1552
law 1559
subst 1554 1489 1504 1558 1560
+ 1 1492
= 1550 1562
spec 1556 1 1557
refl 1549
law 1565
subst 1563 988 1503 1564 1566
subst 1551 1552 1511 1561 1567
* 466 8
+ 997 999
= 1569 1570
* 742 8
+ 1058 1060
= 1572 1573
all 1574
spec 74 409 732
spec 1575 1 1576
spec 1571 17 1577
subst 1548 1549 1511 1568 1578
= 1507 999
+ 1 122
= 123 1581
spec 15 17 732
spec 1582 1 1583
refl 1476
law 1585
subst 1580 25 42 1584 1586
subst 1544 1545 1511 1579 1587
refl 1477
law 1589
subst 1543 1476 1511 1588 1590
subst 1510 1512 1506 1542 1591
subst 1509 1477 1506 1592 1590
+ 1503 137
+ 1594 1504
+ 467 301
+ 1596 1513
= 1597 1
+ 1596 1
= 1599 1532
* 17 742
+ 1601 5
+ 1602 1
+ 1601 8
= 1603 1604
all 1605
spec 23 1503 732
spec 1606 137 1607
spec 1600 1504 1608
subst 1598 1518 1506 1530 1609
+ 1594 1489
+ 1596 1492
= 1612 1599
refl 1611
law 1614
subst 1613 1489 1504 1558 1615
= 1501 1562
= 1040 1
+ 137 1503
spec 1525 1503 1526
= 1040 1523
refl 1023
law 1622
subst 1621 988 1503 1564 1623
subst 1618 1619 1594 1620 1624
refl 1500
law 1626
subst 1617 1023 1594 1625 1627
subst 1502 1611 1595 1616 1628
subst 1502 1595 1506 1610 1629
subst 1502 1506 1477 1593 1630
= 1498 1562
refl 1496
law 1633
subst 1632 1443 1023 732 1634
subst 1499 1500 1477 1631 1635
+ 1504 301
+ 410 1637
= 1 1498
+ 410 301
+ 1640 1504
* 17 466
+ 1642 403
+ 1643 1513
= 1644 1
+ 301 1504
+ 410 1646
+ 403 1513
+ 1642 1648
+ 1642 1
= 1649 1650
+ 1 403
= 1535 1652
spec 15 301 732
spec 1653 1504 1654
refl 1647
law 1656
subst 1651 1646 1637 1655 1657
+ 1643 1
+ 1642 1535
= 1659 1660
* 122 742
+ 1662 5
+ 1663 1
+ 1662 8
= 1664 1665
all 1666
spec 23 410 732
spec 1667 301 1668
spec 1661 1504 1669
subst 1645 1647 1638 1658 1670
+ 1640 1489
+ 1643 1492
= 1673 1659
refl 1672
law 1675
subst 1674 1489 1504 1558 1676
= 1497 1
+ 301 410
spec 1653 410 1654
= 1497 1535
spec 1556 5 1557
refl 1443
law 1683
subst 1681 986 410 1682 1684
subst 1678 1679 1640 1680 1685
subst 1632 1443 1640 1686 1634
subst 1499 1672 1641 1677 1687
subst 1499 1641 1638 1671 1688
subst 1639 1496 1638 1689 1634
+ 1637 410
+ 1513 403
+ 1692 1642
= 1693 1
+ 1504 1640
+ 1513 1650
+ 1513 1
+ 1642 1697
= 1696 1698
* 137 742
+ 1700 8
+ 1700 1
+ 5 1702
= 1701 1703
all 1704
spec 34 1504 732
spec 1705 410 1706
spec 1699 301 1707
+ 1504 1679
+ 403 1642
+ 1513 1710
= 1711 1697
refl 1709
law 1713
subst 1712 1679 1640 1680 1714
+ 1692 1
+ 1513 1535
= 1716 1717
+ 1700 5
+ 1719 1
= 1720 1701
all 1721
spec 23 1504 732
spec 1722 301 1723
spec 1718 410 1724
subst 1694 1709 1695 1715 1725
subst 1694 1695 1638 1708 1726
+ 1637 986
+ 1692 1486
= 1729 1716
refl 1728
law 1731
subst 1730 986 410 1682 1732
+ 1 1486
= 1494 1734
= 1493 1
= 1493 1535
refl 1490
law 1738
subst 1737 1489 1504 1558 1739
subst 1736 1646 1637 1655 1740
refl 1491
law 1742
subst 1735 1490 1637 1741 1743
subst 1495 1728 1691 1733 1744
subst 1495 1691 1638 1727 1745
subst 1495 1638 1496 1690 1746
subst 1495 1496 1477 1636 1747
= 1487 1734
refl 1483
law 1750
subst 1749 1482 1490 732 1751
subst 1488 1491 1477 1748 1752
* 122 409
+ 1754 403
+ 410 1755
= 1 1487
+ 1755 410
* 137 466
+ 1759 409
+ 1760 1642
= 1761 1
+ 410 403
+ 1754 1763
+ 1759 1650
+ 1759 1
+ 1642 1766
= 1765 1767
* 301 742
+ 1769 8
+ 1769 1
+ 5 1771
= 1770 1772
all 1773
spec 34 1754 732
spec 1774 410 1775
spec 1768 403 1776
+ 403 410
+ 1754 1778
+ 409 1642
+ 1759 1780
= 1781 1766
+ 409 1
+ 1 409
= 1783 1784
spec 15 403 732
spec 1785 410 1786
refl 1779
law 1788
subst 1782 1778 1763 1787 1789
+ 1760 1
+ 1759 1783
= 1791 1792
+ 1769 5
+ 1794 1
= 1795 1770
all 1796
spec 23 1754 732
spec 1797 403 1798
spec 1793 410 1799
subst 1762 1779 1764 1790 1800
subst 1762 1764 1756 1777 1801
+ 1755 986
+ 1760 1486
= 1804 1791
refl 1803
law 1806
subst 1805 986 410 1682 1807
= 1485 1
+ 403 1754
spec 1785 1754 1786
= 1485 1783
spec 1556 122 1557
refl 1482
law 1814
subst 1812 1481 1754 1813 1815
subst 1809 1810 1755 1811 1816
subst 1749 1482 1755 1817 1751
subst 1488 1803 1758 1808 1818
subst 1488 1758 1756 1802 1819
subst 1757 1483 1756 1820 1751
+ 410 1754
+ 403 1822
+ 1642 1759
+ 409 1824
= 1825 1
+ 410 1810
+ 409 1759
+ 1642 1828
= 1829 1650
refl 1827
law 1831
subst 1830 1810 1755 1811 1832
+ 409 1650
+ 1642 1783
= 1834 1835
+ 466 8
+ 466 1
+ 5 1838
= 1837 1839
all 1840
spec 34 403 732
spec 1841 410 1842
spec 1836 1754 1843
subst 1826 1827 1756 1833 1844
= 1468 1783
= 1467 1
* 409 1546
+ 17 137
* 466 1849
= 1850 1
+ 986 1481
+ 1486 1484
= 1853 1
+ 410 1481
+ 1642 1484
= 1856 1650
refl 1855
law 1858
subst 1857 1481 1754 1813 1859
+ 1 1484
= 1853 1861
refl 1852
law 1863
subst 1862 986 410 1682 1864
subst 1854 1855 1822 1860 1865
* 466 25
+ 1486 999
= 1867 1868
spec 1575 5 1576
spec 1869 122 1870
subst 1851 1852 1822 1866 1871
= 1467 999
+ 1 137
= 138 1874
spec 15 122 732
spec 1875 5 1876
refl 1474
law 1878
subst 1873 145 1546 1877 1879
subst 1847 1848 1822 1872 1880
refl 1475
law 1882
subst 1846 1474 1822 1881 1883
subst 1480 1823 1756 1845 1884
subst 1480 1756 1483 1821 1885
subst 1480 1483 1477 1753 1886
mp 1478 1479 1887
intro 1888
mp 1472 1473 1889
intro 1890
mp 1466 732 1891
intro 1892
gen 1893
mp 1446 732 1894
intro 1895
dne 1896
mp 1457 732 1897
intro 1898
gen 1899
mp 1449 732 1900
intro 1901
dne 1902
mp 1442 732 1903
intro 1904
gen 1905
mp 623 732 1906
intro 1907
dne 1908
mp 1434 732 1909
intro 1910
gen 1911
mp 626 732 1912
intro 1913
dne 1914
intro 1915
intro 1916
gen 1917
gen 1918
gen 1919
gen 1920
mp 649 1425 1921
intro 1922
= 652 122
imp 1924 89
all 1925
imp 1926 89
+ 122 156
= 652 1928
imp 1929 89
all 1930
imp 1931 89
= 652 156
imp 1933 89
all 1934
imp 1935 89
= 619 5
imp 1937 89
all 1938
imp 1939 89
+ 137 5
= 619 1941
imp 1942 89
all 1943
imp 1944 89
= 619 137
imp 1946 89
all 1947
imp 1948 89
imp 1945 1949
imp 1940 1950
= 964 5
imp 1952 89
all 1953
imp 1954 89
= 964 18
imp 1956 89
all 1957
imp 1958 89
= 964 17
imp 1960 89
all 1961
imp 1962 89
imp 1959 1963
imp 1955 1964
all 1965
spec 603 122 732
spec 1966 17 1967
spec 1951 158 1968
= 158 158
spec 1934 5 732
refl 158
law 1972
mp 1970 1971 1973
intro 1974
mp 1936 1969 1975
= 582 605
spec 1930 1 732
= 650 1
= 1 1928
refl 605
law 1981
subst 1980 605 606 732 1982
+ 0 650
= 1 1984
= 1984 1
+ 0 513
spec 3 513 732
= 1984 2
= 652 773
spec 66 122 732
spec 1990 1 1991
refl 606
law 1993
subst 1989 582 513 1992 1994
subst 1986 1987 513 1988 1995
subst 1985 606 513 1996 1994
subst 1979 513 606 1997 1992
subst 1979 606 605 1983 1998
mp 1977 1978 1999
intro 2000
mp 1932 1976 2001
mp 1927 732 2002
intro 2003
gen 2004
mp 609 732 2005
intro 2006
dne 2007
mp 586 732 2008
intro 2009
gen 2010
mp 612 732 2011
intro 2012
dne 2013
intro 2014
gen 2015
gen 2016
mp 616 1923 2017
intro 2018
+ 5 17
= 582 2020
imp 2021 89
all 2022
imp 2023 89
= 652 17
imp 2025 89
all 2026
imp 2027 89
= 652 18
imp 2029 89
all 2030
imp 2031 89
= 652 5
imp 2033 89
all 2034
imp 2035 89
imp 2032 2036
imp 2028 2037
= 619 17
imp 2039 89
all 2040
imp 2041 89
= 619 18
imp 2043 89
all 2044
imp 2045 89
imp 2046 1940
imp 2042 2047
all 2048
spec 598 17 732
spec 2049 1 2050
spec 2038 5 2051
mp 594 2052 732
= 25 42
spec 15 5 732
spec 2054 1 2055
subst 2036 8 13 2056 732
mp 2024 2053 2057
intro 2058
intro 2059
gen 2060
gen 2061
gen 2062
mp 604 2019 2063
intro 2064
+ 122 17
= 652 2066
imp 2067 89
all 2068
= 619 122
imp 2070 89
all 2071
imp 2072 89
+ 137 122
+ 2074 1
= 2075 137
imp 2076 89
all 2077
imp 2078 89
= 17 0
subst 1161 17 0 732 1163
spec 97 137 732
subst 1955 0 17 2081 2082
intro 2083
= 123 0
imp 2085 89
all 2086
imp 2087 89
spec 580 17 732
+ 122 137
+ 2090 1
+ 0 137
= 2091 2092
imp 2093 89
all 2094
imp 2095 89
+ 1941 1
+ 0 5
= 2097 2098
imp 2099 89
all 2100
imp 2101 89
= 138 0
imp 2103 89
all 2104
imp 2105 89
imp 2102 2106
+ 301 5
+ 2108 1
= 2109 18
imp 2110 89
all 2111
imp 2112 89
= 1523 17
imp 2114 89
all 2115
imp 2116 89
imp 2113 2117
all 2118
spec 176 17 732
spec 2119 0 2120
spec 2107 122 2121
= 2075 2092
imp 2123 89
all 2124
imp 2125 89
= 2091 2074
imp 2127 89
all 2128
imp 2129 89
+ 137 301
+ 2131 1
+ 301 137
= 2132 2133
imp 2134 89
all 2135
imp 2136 89
+ 2133 1
= 2138 5
imp 2139 89
all 2140
imp 2141 89
= 2132 5
imp 2143 89
all 2144
imp 2145 89
imp 2142 2146
imp 2137 2147
+ 0 122
+ 301 403
+ 2150 1
= 2151 17
imp 2152 89
all 2153
imp 2154 89
= 2151 5
imp 2156 89
all 2157
imp 2158 89
imp 118 2159
imp 2155 2160
all 2161
+ 17 122
spec 135 2163 732
spec 2162 2066 2164
spec 2148 2149 2165
= 2163 2066
= 2090 1
imp 2168 2146
spec 120 2163 732
spec 2169 2066 2170
= 1 2074
spec 1875 17 1876
refl 2066
law 2174
subst 2172 2066 2163 2173 2175
mp 2167 2171 2176
mp 2130 2166 2177
= 138 2092
imp 2179 89
all 2180
imp 2181 89
= 2138 301
imp 2183 89
all 2184
imp 2185 89
= 1523 5
imp 2187 89
all 2188
imp 2189 89
imp 2190 2142
imp 2186 2191
+ 403 301
+ 2193 1
= 2194 17
imp 2195 89
all 2196
imp 2197 89
= 2194 5
imp 2199 89
all 2200
imp 2201 89
imp 118 2202
imp 2198 2203
all 2204
spec 135 2066 732
spec 2205 122 2206
spec 2192 2149 2207
mp 2079 2208 732
= 122 2149
= 137 1
imp 2211 2190
spec 120 122 732
spec 2212 2149 2213
= 1 2092
spec 3 122 732
refl 2149
law 2217
subst 2215 2149 122 2216 2218
mp 2210 2214 2219
mp 2182 2209 2220
mp 2126 2178 2221
mp 2096 2122 2222
mp 2088 2089 2223
mp 2080 2084 2224
intro 2225
+ 617 1
= 2227 137
imp 2228 89
all 2229
imp 2230 89
= 2075 617
imp 2232 89
all 2233
imp 2234 89
* 403 17
= 2138 2236
imp 2237 89
all 2238
imp 2239 89
+ 2236 1
= 2241 5
imp 2242 89
all 2243
imp 2244 89
imp 2245 2142
imp 2240 2246
spec 2205 652 2206
spec 2247 122 2248
= 2066 652
= 2074 1
imp 2251 2142
spec 120 2066 732
spec 2252 652 2253
= 1 617
refl 652
law 2256
subst 2255 652 2066 732 2257
mp 2250 2254 2258
mp 2235 2249 2259
+ 1398 1
= 2261 137
imp 2262 89
all 2263
imp 2264 89
= 2227 1398
imp 2266 89
all 2267
imp 2268 89
* 403 122
= 2241 2270
imp 2271 89
all 2272
imp 2273 89
+ 2270 1
= 2275 5
imp 2276 89
all 2277
imp 2278 89
imp 2279 2245
imp 2274 2280
+ 1481 1
= 2282 17
imp 2283 89
all 2284
imp 2285 89
= 2282 5
imp 2287 89
all 2288
imp 2289 89
imp 118 2290
imp 2286 2291
all 2292
spec 135 652 732
spec 2293 650 2294
spec 2281 122 2295
= 1523 301
imp 2297 89
all 2298
imp 2299 89
= 1535 403
imp 2301 89
all 2302
imp 2303 89
= 2241 1176
imp 2305 89
all 2306
imp 2307 89
imp 118 2308
imp 2304 2309
= 1783 409
imp 2311 89
all 2312
imp 2313 89
+ 1489 1
= 2315 986
imp 2316 89
all 2317
imp 2318 89
imp 118 2319
imp 2314 2320
all 2321
= 1838 122
imp 2323 89
all 2324
imp 2325 89
+ 1486 1
= 2327 158
imp 2328 89
all 2329
imp 2330 89
imp 118 2331
imp 2326 2332
all 2333
all 2334
spec 167 137 732
spec 2335 137 2336
spec 2322 1 2337
spec 2310 5 2338
spec 102 137 732
mp 2300 2339 2340
imp 131 89
= 8 122
imp 2343 89
all 2344
imp 2345 89
imp 2342 2346
spec 216 5 732
spec 2347 1 2348
mp 210 2349 732
mp 214 2341 2350
mp 2269 2296 2351
= 650 122
= 1398 1
imp 2354 2279
spec 120 650 732
spec 2355 122 2356
mp 2353 2357 732
mp 2265 2352 2358
mp 2231 2260 2359
mp 2079 2226 2360
mp 2073 732 2361
intro 2362
= 964 137
imp 2364 89
all 2365
imp 2366 89
spec 2365 1 732
= 1378 2074
+ 1 1176
= 2370 1874
= 1176 137
imp 2371 2372
+ 1 1489
= 2374 13
= 1489 5
imp 2375 2376
all 2377
spec 46 619 732
spec 2378 122 2379
spec 2373 137 2380
= 1426 1
+ 1398 619
+ 2270 1176
= 2384 1
* 301 25
* 403 145
= 2387 1
= 2387 964
refl 2386
law 2390
subst 2389 25 5 732 2391
subst 2388 617 2074 732 2392
= 1 2387
* 403 123
+ 2270 964
= 2395 2396
* 409 8
+ 986 988
= 2398 2399
all 2400
spec 74 301 732
spec 2401 17 2402
spec 2397 1 2403
subst 2394 2386 2383 2404 2391
subst 2385 2386 2074 2393 2405
= 1426 2370
= 1 2270
refl 1398
law 2409
subst 2408 1398 137 732 2410
refl 1378
law 2412
subst 2407 137 1398 2411 2413
subst 2382 2383 2074 2406 2414
mp 2369 2381 2415
mp 2070 2368 2416
intro 2417
mp 2367 732 2418
intro 2419
gen 2420
mp 117 732 2421
intro 2422
dne 2423
mp 2073 732 2424
intro 2425
mp 210 2363 2426
intro 2427
dne 2428
mp 2073 732 2429
intro 2430
gen 2431
mp 2069 732 2432
intro 2433
dne 2434
mp 2028 732 2435
intro 2436
gen 2437
mp 585 732 2438
intro 2439
dne 2440
intro 2441
intro 2442
gen 2443
gen 2444
gen 2445
mp 599 2065 2446
intro 2447
spec 224 1 732
spec 223 0 2449
mp 579 2450 732
spec 107 1 732
mp 107 2451 2452
intro 2453
gen 2454
mp 581 2448 2455
intro 2456
= 51 1
imp 2458 89
imp 564 2459
spec 199 51 732
spec 2460 1 2461
mp 564 732 732
intro 2463
intro 2464
mp 571 732 2465
intro 2466
dne 2467
mp 564 2462 2468
refl 1
law 2470
subst 566 1 51 732 2471
mp 2458 2469 2472
intro 2473
spec 559 1 732
mp 557 2475 732
mp 558 2474 2476
intro 2477
intro 2478
gen 2479
mp 575 2457 2480
intro 2481
spec 552 1 732
spec 551 51 2483
mp 557 2484 732
spec 92 1 732
mp 92 2485 2486
intro 2487
gen 2488
mp 560 2482 2489
intro 2490
= 5 0
imp 2492 89
imp 2346 1330
imp 131 2494
spec 224 5 732
spec 2495 1 2496
imp 202 131
imp 594 2498
spec 538 5 732
spec 2499 1 2500
mp 535 2501 732
mp 202 2502 732
mp 118 2497 2503
spec 538 1 732
spec 537 5 2505
mp 549 2506 732
mp 2493 2507 732
mp 214 2504 2508
mp 114 732 2509
intro 2510
= 1 17
refl 5
law 2513
subst 2512 5 0 732 2514
subst 114 0 5 2515 732
intro 2516
= 48 17
imp 2518 89
all 2519
imp 2520 89
spec 544 5 732
= 59 122
imp 2523 89
all 2524
imp 2525 89
subst 2526 1 0 732 732
mp 2521 2522 2527
mp 2492 2517 2528
subst 566 1 5 2529 2471
mp 114 732 2530
intro 2531
mp 202 2511 2532
intro 2533
dne 2534
mp 114 732 2535
intro 2536
subst 566 1 0 732 2471
subst 1330 0 1 2538 732
intro 2539
spec 544 1 732
subst 549 5 0 732 732
mp 543 2541 2542
mp 201 2540 2543
mp 114 732 2544
intro 2545
mp 2493 2537 2546
intro 2547
dne 2548
intro 2549
intro 2550
gen 2551
gen 2552
mp 553 2491 2553
intro 2554
spec 49 1 732
* 0 5
= 1 2557
refl 48
law 2559
subst 2558 48 5 732 2560
subst 1330 48 0 2556 2561
mp 2492 732 2562
intro 2563
gen 2564
mp 542 732 2565
intro 2566
dne 2567
intro 2568
gen 2569
mp 545 2555 2570
intro 2571
+ 158 1
= 2573 17
imp 2574 89
all 2575
imp 2576 89
= 123 158
imp 2578 89
all 2579
imp 2580 89
= 138 156
imp 2582 89
all 2583
imp 2584 89
= 157 5
imp 2586 89
all 2587
imp 2588 89
= 138 5
imp 2590 89
all 2591
imp 2592 89
imp 2589 2593
imp 2585 2594
imp 118 2190
imp 2117 2596
all 2597
spec 135 17 732
spec 2598 70 2599
spec 2595 5 2600
= 138 650
imp 2602 89
all 2603
imp 2604 89
imp 230 2605
spec 530 17 732
spec 2606 1 2607
= 0 1
imp 2609 89
imp 2610 230
imp 107 2611
spec 220 0 732
spec 2612 1 2613
mp 107 2614 2452
refl 0
law 2616
subst 201 0 1 732 2617
mp 201 732 2618
intro 2619
mp 2610 2615 2620
mp 230 2608 2621
mp 2581 2601 2622
imp 1331 2589
spec 120 70 732
spec 2624 5 2625
mp 532 2626 732
mp 2577 2623 2627
intro 2628
= 158 582
subst 2630 1 0 732 1349
subst 1331 1324 0 1357 2631
subst 1330 70 0 2632 1350
mp 2492 732 2633
intro 2634
mp 202 2629 2635
mp 127 732 2636
intro 2637
gen 2638
mp 534 732 2639
intro 2640
dne 2641
intro 2642
intro 2643
gen 2644
gen 2645
mp 539 2572 2646
intro 2647
* 17 51
+ 2649 1
= 2650 69
imp 2651 89
all 2652
imp 2653 89
= 25 2649
imp 2655 89
all 2656
imp 2657 89
* 122 51
= 123 2659
imp 2660 89
all 2661
imp 2662 89
+ 2659 1
= 2664 5
imp 2665 89
all 2666
imp 2667 89
imp 2668 131
imp 2663 2669
= 138 17
imp 2671 89
all 2672
imp 2673 89
imp 118 2593
imp 2674 2675
all 2676
* 5 51
spec 135 5 732
spec 2677 2678 2679
spec 2670 59 2680
= 5 2678
imp 1330 131
spec 120 5 732
spec 2683 2678 2684
= 1 2649
spec 53 5 732
refl 2678
law 2688
subst 2686 2678 5 2687 2689
mp 2682 2685 2690
mp 2658 2681 2691
= 25 17
imp 2693 89
all 2694
imp 2695 89
= 123 122
imp 2697 89
all 2698
imp 2699 89
= 2664 158
imp 2701 89
all 2702
imp 2703 89
imp 230 2704
imp 2700 2705
= 138 137
imp 2707 89
all 2708
imp 2709 89
= 157 650
imp 2711 89
all 2712
imp 2713 89
imp 118 2714
imp 2710 2715
all 2716
= 1523 122
imp 2718 89
all 2719
imp 2720 89
= 2261 158
imp 2722 89
all 2723
imp 2724 89
imp 118 2725
imp 2721 2726
all 2727
all 2728
spec 167 5 732
spec 2729 5 2730
spec 2717 51 2731
spec 2706 1 2732
spec 102 5 732
mp 2696 2733 2734
mp 230 2735 732
mp 2654 2692 2736
intro 2737
gen 2738
gen 2739
mp 531 2648 2740
intro 2741
= 179 466
imp 2743 89
all 2744
imp 2745 89
imp 2746 758
all 2747
all 2748
* 404 5
s 2750
= 433 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 122
= 17 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
imp 2764 89
imp 2749 2765
imp 2766 89
imp 2767 89
imp 402 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 775
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
= 179 742
imp 2782 89
all 2783
imp 2784 89
imp 2785 845
all 2786
all 2787
s 409
* 2789 5
s 2790
= 433 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 122
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2804 89
imp 2788 2805
imp 2806 89
imp 2807 89
imp 402 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
= 122 860
imp 2817 89
imp 2816 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
* 302 17
s 2824
= 7 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 5
= 122 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 89
all 2839
= 301 273
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 262 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
all 2850
spec 290 5 732
spec 2851 1 2852
spec 288 122 2853
= 179 829
imp 2855 89
all 2856
imp 2857 89
imp 2858 899
all 2859
all 2860
s 466
* 2862 5
s 2863
= 433 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 122
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2877 89
imp 2861 2878
imp 2879 89
imp 2880 89
imp 402 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 137 914
imp 2890 89
imp 2889 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
spec 2894 1 732
= 137 395
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 393 2902
imp 2903 89
= 403 273
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 262 2909
imp 2910 89
= 403 750
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 749 2916
imp 2917 89
imp 2911 2918
imp 2746 2919
all 2920
all 2921
= 179 2751
imp 2923 89
all 2924
imp 2925 89
+ 2756 17
= 137 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 2922 2935
imp 2936 89
imp 2937 89
imp 2904 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
spec 2814 17 732
* 51 17
s 2945
= 387 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 51
= 122 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
* 178 137
s 2960
= 7 2961
imp 2962 89
all 2963
imp 2964 89
* 1 2961
+ 2966 5
= 301 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2965 2972
imp 2973 89
* 413 137
s 2975
= 469 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 467
= 301 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2974 2989
imp 465 2990
all 2991
all 2992
imp 2993 2839
imp 2994 89
imp 2995 89
imp 2959 2996
imp 2997 89
spec 2941 5 732
mp 2959 732 732
= 179 2789
imp 3001 89
all 3002
imp 3003 89
= 433 2862
imp 3005 89
all 3006
imp 3007 89
* 238 301
s 3009
= 7 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 5
= 403 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
* 787 301
s 3024
= 745 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 743
= 403 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
imp 3023 3038
imp 3008 3039
s 742
= 179 3041
imp 3042 89
all 3043
imp 3044 89
* 178 403
s 3046
= 7 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 5
= 409 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
* 413 403
s 3061
= 832 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 830
= 409 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3060 3075
imp 3045 3076
all 3077
spec 3078 5 732
spec 3040 1 3079
= 1783 2789
imp 3081 89
all 3082
imp 3083 89
= 433 466
imp 3085 89
all 3086
imp 3087 89
= 1838 5
imp 3089 89
all 3090
imp 3091 89
= 433 5
imp 3093 89
all 3094
imp 3095 89
imp 3092 3096
imp 3088 3097
= 300 17
imp 3099 89
all 3100
imp 3101 89
= 300 5
imp 3103 89
all 3104
imp 3105 89
imp 118 3106
imp 3102 3107
all 3108
spec 135 6 732
spec 3109 403 3110
spec 3098 404 3111
mp 465 3112 732
spec 112 403 732
mp 3084 3113 3114
mp 3004 3080 3115
mp 2974 3116 732
intro 3117
intro 3118
gen 3119
gen 3120
mp 2993 732 3121
mp 2838 3122 732
intro 3123
mp 2995 3000 3124
intro 3125
mp 2998 2999 3126
intro 3127
mp 2943 2944 3128
intro 3129
mp 2816 732 3130
* 5 403
s 3132
+ 3133 1
s 302
* 3135 17
s 3136
= 3134 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 3132
= 122 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
= 300 3137
imp 3151 89
all 3152
imp 3153 89
+ 3142 137
= 122 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
s 404
* 3163 122
s 3164
= 934 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 301
= 137 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
= 7 3165
imp 3179 89
all 3180
imp 3181 89
+ 3170 5
= 137 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3190 2211
imp 3178 3191
s 2789
* 3193 137
s 3194
= 179 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 17
= 301 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
= 7 3195
imp 3209 89
all 3210
imp 3211 89
+ 3200 5
= 301 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 3220 114
imp 3208 3221
all 3222
= 179 3010
imp 3224 89
all 3225
imp 3226 89
+ 3015 17
= 403 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3023 114
imp 3235 3236
all 3237
all 3238
= 409 359
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 357 3244
imp 3245 89
= 409 371
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 370 3251
imp 3252 89
imp 3253 114
imp 3246 3254
all 3255
all 3256
all 3257
spec 384 17 732
spec 3258 5 3259
spec 3239 299 3260
spec 3223 122 3261
spec 3192 860 3262
mp 3162 3263 732
= 934 302
imp 3265 89
all 3266
imp 3267 89
+ 404 1
= 3269 404
imp 3270 89
all 3271
imp 3272 89
* 404 122
s 3274
= 7 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 5
= 137 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
= 412 3165
imp 3289 89
all 3290
imp 3291 89
+ 3170 410
= 137 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3292 3298
imp 3299 89
imp 3288 3300
imp 3273 3301
imp 3004 2990
all 3303
spec 3304 137 732
spec 3302 1 3305
spec 102 299 732
mp 3268 3306 3307
mp 2838 3308 732
mp 3150 3264 3309
mp 2817 3131 3310
intro 3311
mp 2820 2897 3312
intro 3313
mp 2896 732 3314
intro 3315
gen 3316
mp 2840 2854 3317
intro 3318
dne 3319
intro 3320
mp 449 732 732
intro 3322
intro 3323
mp 451 732 3324
intro 3325
dne 3326
mp 449 3321 3327
intro 3328
mp 432 732 732
intro 3330
intro 3331
mp 451 732 3332
intro 3333
dne 3334
mp 432 3329 3335
intro 3336
mp 452 732 732
intro 3338
intro 3339
mp 454 732 3340
intro 3341
dne 3342
mp 452 3337 3343
intro 3344
mp 402 732 732
intro 3346
intro 3347
mp 454 732 3348
intro 3349
dne 3350
mp 402 3345 3351
intro 3352
mp 455 3353 732
mp 2823 732 3354
intro 3355
gen 3356
mp 457 732 3357
intro 3358
dne 3359
mp 2781 732 3360
intro 3361
gen 3362
mp 460 732 3363
intro 3364
dne 3365
intro 3366
gen 3367
gen 3368
gen 3369
mp 524 2742 3370
intro 3371
* 353 1
+ 3373 5
= 3374 301
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 370 3379
imp 3380 89
+ 3373 17
= 3382 301
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 357 3387
imp 3388 89
* 299 301
s 3390
= 433 3391
imp 3392 89
all 3393
imp 3394 89
* 3391 1
+ 3396 122
= 3397 403
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
= 7 3391
imp 3405 89
all 3406
imp 3407 89
+ 3396 5
= 3409 403
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 1330
imp 3404 3417
* 302 403
s 3419
= 179 3420
imp 3421 89
all 3422
imp 3423 89
* 3420 1
+ 3425 17
= 3426 409
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3424 3431
imp 3432 89
= 7 3420
imp 3434 89
all 3435
imp 3436 89
+ 3425 5
= 3438 409
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 114
imp 3433 3446
all 3447
= 326 466
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 325 3453
imp 3454 89
= 244 466
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 242 3460
imp 3461 89
imp 3462 114
imp 3455 3463
all 3464
all 3465
spec 345 137 732
spec 3466 257 3467
spec 3448 5 3468
spec 3418 1 3469
* 1 3391
+ 3471 5
= 403 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3408 3477
imp 3478 89
imp 3479 3416
* 3047 1
+ 3481 5
= 3482 409
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3051 3487
imp 3488 89
imp 3060 3489
all 3490
= 466 273
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 262 3496
imp 3497 89
= 264 466
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 262 3503
imp 3504 89
imp 3498 3505
all 3506
all 3507
spec 350 137 732
spec 3508 122 3509
spec 3491 17 3510
spec 3480 5 3511
mp 366 3512 732
mp 3389 3470 3513
spec 3480 1 3511
mp 378 3515 732
mp 3381 3514 3516
intro 3517
intro 3518
gen 3519
gen 3520
gen 3521
gen 3522
gen 3523
mp 385 3372 3524
intro 3525
mp 262 732 732
intro 3527
intro 3528
mp 279 732 3529
intro 3530
dne 3531
mp 262 732 3532
mp 277 732 732
intro 3534
intro 3535
mp 279 732 3536
intro 3537
dne 3538
spec 3384 1 732
* 353 5
+ 3541 17
= 3542 1
= 1 301
refl 137
law 3545
subst 3544 137 273 732 3546
= 3542 42
= 3373 358
spec 66 258 732
spec 3549 1 3550
refl 264
law 3552
subst 3548 263 272 3551 3553
subst 3543 273 137 3547 3554
mp 265 3540 3555
intro 3556
mp 3386 732 3557
intro 3558
gen 3559
mp 276 3539 3560
intro 3561
dne 3562
mp 268 3533 3563
intro 3564
intro 3565
gen 3566
gen 3567
gen 3568
gen 3569
mp 351 3526 3570
intro 3571
imp 312 89
all 3573
= 122 17
+ 307 17
= 308 3576
= 1874 1581
= 137 122
imp 3578 3579
= 1524 13
= 301 5
imp 3581 3582
all 3583
spec 46 122 732
spec 3584 17 3585
spec 3580 307 3586
+ 2824 137
= 3588 1
= 403 1
* 302 1
+ 3591 122
+ 2824 122
= 3592 3593
= 433 302
imp 3595 89
all 3596
imp 3597 89
= 300 404
imp 3599 89
all 3600
imp 3601 89
+ 486 122
= 3603 403
+ 3591 137
= 3605 403
imp 3606 214
imp 3604 3607
imp 3602 3608
= 934 2789
imp 3610 89
all 3611
imp 3612 89
+ 2750 137
= 3614 409
* 404 1
+ 3616 301
= 3617 409
imp 3618 214
imp 3615 3619
imp 3613 3620
all 3621
= 3269 2862
imp 3623 89
all 3624
imp 3625 89
+ 2790 301
= 3627 466
* 2789 1
+ 3629 17
= 3630 466
imp 3631 214
imp 3628 3632
imp 3626 3633
all 3634
all 3635
= 300 3041
imp 3637 89
all 3638
imp 3639 89
+ 2863 122
= 3641 742
* 2862 1
+ 3643 17
= 3644 742
imp 3645 214
imp 3642 3646
imp 3640 3647
all 3648
all 3649
all 3650
= 308 829
= 311 829
imp 3653 214
imp 3652 3654
imp 306 3655
all 3656
all 3657
all 3658
all 3659
spec 320 301 732
spec 3660 137 3661
spec 3651 17 3662
spec 3636 122 3663
spec 3622 1 3664
spec 3609 5 3665
mp 3598 3666 732
mp 312 3667 732
mp 309 3668 732
mp 118 2497 3669
= 934 404
imp 3671 89
all 3672
imp 3673 89
= 3588 403
= 3592 403
imp 3676 2346
imp 3675 3677
imp 3674 3678
= 3269 2789
imp 3680 89
all 3681
imp 3682 89
+ 2750 301
= 3684 409
+ 3616 137
= 3686 409
imp 3687 214
imp 3685 3688
imp 3683 3689
all 3690
+ 2789 1
= 3692 2862
imp 3693 89
all 3694
imp 3695 89
+ 2790 403
= 3697 466
imp 3698 3632
imp 3696 3699
all 3700
all 3701
spec 3651 122 3662
spec 3702 17 3703
spec 3691 5 3704
spec 3679 1 3705
mp 306 3706 732
mp 309 3707 732
mp 312 3708 732
mp 214 3670 3709
subst 2512 5 1 3710 2514
subst 566 1 5 3711 2471
refl 3576
law 3713
subst 3594 5 1 3712 3714
= 1 3603
refl 311
law 3717
subst 3716 311 301 732 3718
subst 3590 311 3576 3715 3719
subst 3589 301 3576 3720 732
mp 3577 3587 3721
mp 3575 732 3722
intro 3723
gen 3724
mp 3574 732 3725
intro 3726
dne 3727
mp 37 732 3728
intro 3729
gen 3730
mp 329 732 3731
intro 3732
dne 3733
intro 3734
mp 337 732 732
intro 3736
intro 3737
mp 339 732 3738
intro 3739
dne 3740
mp 337 3735 3741
intro 3742
mp 242 732 732
intro 3744
intro 3745
mp 339 732 3746
intro 3747
dne 3748
mp 242 3743 3749
intro 3750
mp 340 3751 732
intro 3752
mp 330 732 732
intro 3754
intro 3755
mp 332 732 3756
intro 3757
dne 3758
mp 330 3753 3759
intro 3760
mp 325 732 732
intro 3762
intro 3763
mp 332 732 3764
intro 3765
dne 3766
mp 325 3761 3767
intro 3768
mp 333 3769 732
intro 3770
intro 3771
gen 3772
gen 3773
gen 3774
gen 3775
mp 346 3572 3776
intro 3777
s 3588
+ 3779 1
= 3780 3588
imp 3781 89
all 3782
imp 3783 89
spec 191 308 732
+ 3603 1
= 3786 3588
imp 3787 89
all 3788
imp 3789 89
= 3780 3603
imp 3791 89
all 3792
imp 3793 89
+ 3274 301
s 3795
+ 3796 1
* 404 17
+ 3798 137
= 3797 3799
imp 3800 89
all 3801
imp 3802 89
+ 3799 1
= 3804 5
imp 3805 89
all 3806
imp 3807 89
= 3797 5
imp 3809 89
all 3810
imp 3811 89
imp 3808 3812
imp 3803 3813
* 2789 137
+ 3815 403
s 3816
+ 3817 1
= 3818 17
imp 3819 89
all 3820
imp 3821 89
= 3818 5
imp 3823 89
all 3824
imp 3825 89
imp 118 3826
imp 3822 3827
all 3828
s 308
spec 135 3830 732
spec 3829 311 3831
spec 3814 308 3832
+ 2824 302
+ 3834 1
= 3835 3603
imp 3836 89
all 3837
imp 3838 89
= 3780 3834
imp 3840 89
all 3841
imp 3842 89
+ 3274 404
= 3797 3844
imp 3845 89
all 3846
imp 3847 89
+ 3844 1
= 3849 5
imp 3850 89
all 3851
imp 3852 89
imp 3853 3812
imp 3848 3854
+ 307 299
spec 3829 3856 3831
spec 3855 311 3857
+ 2824 299
+ 3859 1
= 3860 3834
imp 3861 89
all 3862
imp 3863 89
= 3780 3859
imp 3865 89
all 3866
imp 3867 89
+ 3274 302
= 3797 3869
imp 3870 89
all 3871
imp 3872 89
+ 3869 1
= 3874 5
imp 3875 89
all 3876
imp 3877 89
imp 3878 3812
imp 3873 3879
+ 307 238
spec 3829 3881 3831
spec 3880 3856 3882
= 3830 3881
= 3779 1
imp 3885 3812
spec 120 3830 732
spec 3886 3881 3887
= 1 3859
addS 307 122
law 3890
refl 3881
law 3892
subst 3889 3881 3830 3891 3893
mp 3884 3888 3894
mp 3868 3883 3895
+ 2824 1
= 3897 2824
imp 3898 89
all 3899
imp 3900 89
+ 3274 1
= 3902 3274
imp 3903 89
all 3904
imp 3905 89
= 934 5
imp 3907 89
all 3908
imp 3909 89
+ 3274 5
= 3874 3911
imp 3912 89
all 3913
imp 3914 89
imp 3910 3915
imp 3906 3916
+ 3815 1
= 3918 3815
imp 3919 89
all 3920
imp 3921 89
+ 3815 17
+ 3923 1
+ 3815 5
= 3924 3925
imp 3926 89
all 3927
imp 3928 89
imp 118 3929
imp 3922 3930
all 3931
* 2862 301
+ 3933 1
= 3934 122
imp 3935 89
all 3936
imp 3937 89
+ 3933 17
+ 3939 1
= 3940 145
imp 3941 89
all 3942
imp 3943 89
imp 118 3944
imp 3938 3945
all 3946
all 3947
spec 154 307 732
spec 3948 307 3949
spec 3932 238 3950
spec 3917 299 3951
spec 102 307 732
mp 3901 3952 3953
mp 306 3954 732
mp 3864 3896 3955
mp 3843 3858 3956
+ 486 1
= 3958 3603
imp 3959 89
all 3960
imp 3961 89
= 3835 486
imp 3963 89
all 3964
imp 3965 89
= 3849 3798
imp 3967 89
all 3968
imp 3969 89
+ 3798 1
= 3971 5
imp 3972 89
all 3973
imp 3974 89
imp 3975 3853
imp 3970 3976
+ 3815 2789
+ 3978 1
= 3979 17
imp 3980 89
all 3981
imp 3982 89
= 3979 5
imp 3984 89
all 3985
imp 3986 89
imp 118 3987
imp 3983 3988
all 3989
spec 135 3856 732
spec 3990 310 3991
spec 3977 311 3992
* 302 178
+ 3994 1
= 3995 486
imp 3996 89
all 3997
imp 3998 89
= 3835 3994
imp 4000 89
all 4001
imp 4002 89
* 404 238
= 3849 4004
imp 4005 89
all 4006
imp 4007 89
+ 4004 1
= 4009 5
imp 4010 89
all 4011
imp 4012 89
imp 4013 3853
imp 4008 4014
* 299 6
spec 3990 4016 3991
spec 4015 310 4017
= 3856 4016
= 3834 1
imp 4020 3853
spec 120 3856 732
spec 4021 4016 4022
= 1 3994
mulS 299 5
law 4025
refl 4016
law 4027
subst 4024 4016 3856 4026 4028
mp 4019 4023 4029
mp 4003 4018 4030
= 4009 2750
imp 4032 89
all 4033
imp 4034 89
imp 3096 4035
imp 3273 4036
= 3692 2789
imp 4038 89
all 4039
imp 4040 89
* 2789 17
+ 4042 1
= 4043 2790
imp 4044 89
all 4045
imp 4046 89
imp 118 4047
imp 4041 4048
all 4049
+ 2862 1
= 4051 122
imp 4052 89
all 4053
imp 4054 89
* 2862 17
+ 4056 1
= 4057 158
imp 4058 89
all 4059
imp 4060 89
imp 118 4061
imp 4055 4062
all 4063
all 4064
spec 167 299 732
spec 4065 299 4066
spec 4050 6 4067
spec 4037 1 4068
mp 3268 4069 3307
mp 196 4070 732
mp 3999 4031 4071
mp 3966 3993 4072
= 311 311
spec 3960 17 732
mp 4074 4075 3718
intro 4076
mp 3962 4073 4077
mp 3839 3957 4078
mp 3794 3833 4079
= 311 308
= 3603 1
imp 4082 3808
spec 120 311 732
spec 4083 308 4084
= 1 3588
refl 308
law 4087
subst 4086 308 301 732 4088
subst 4082 301 308 4089 732
mp 4081 4085 4090
mp 3790 4080 4091
mp 3784 3785 4092
intro 4093
imp 214 89
spec 297 1 732
spec 296 5 4096
mp 4095 4097 732
mp 196 4094 4098
intro 4099
dne 4100
intro 4101
intro 4102
intro 4103
gen 4104
gen 4105
gen 4106
gen 4107
gen 4108
gen 4109
mp 321 3778 4110
intro 4111
imp 566 89
spec 220 1 732
spec 219 5 4114
mp 214 4115 2350
spec 2683 1 2684
subst 566 1 5 732 2471
mp 114 4117 4118
mp 118 732 4119
intro 4120
mp 4113 4116 4121
intro 4122
gen 4123
gen 4124
mp 298 4112 4125
intro 4126
imp 271 89
all 4128
= 3374 17
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 370 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
* 203 5
spec 255 4140 732
spec 4139 17 4141
imp 378 89
all 4143
imp 4144 89
spec 4143 1 732
imp 3381 378
* 178 301
s 4148
= 7 4149
imp 4150 89
all 4151
imp 4152 89
* 4149 1
+ 4154 5
= 4155 403
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4153 4160
imp 4161 89
* 1 4149
+ 4163 5
= 403 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4153 4169
imp 4170 89
imp 4162 4171
all 4172
= 264 409
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 262 4178
imp 4179 89
= 409 273
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 262 4185
imp 4186 89
imp 4180 4187
all 4188
all 4189
spec 284 122 732
spec 4190 17 4191
spec 4173 5 4192
spec 4147 1 4193
mp 271 4194 732
mp 280 4146 4195
intro 4196
mp 4145 732 4197
intro 4198
gen 4199
mp 4129 4142 4200
intro 4201
dne 4202
gen 4203
gen 4204
gen 4205
mp 291 4127 4206
intro 4207
mp 270 732 3529
intro 4209
dne 4210
mp 262 732 4211
mp 268 732 732
intro 4213
intro 4214
mp 270 732 4215
intro 4216
dne 4217
spec 361 1 732
= 301 1
= 1 3542
subst 4221 264 137 732 3553
subst 4220 264 273 3554 4222
mp 274 4219 4223
intro 4224
mp 363 732 4225
intro 4226
gen 4227
mp 267 4218 4228
intro 4229
dne 4230
mp 277 4212 4231
intro 4232
intro 4233
gen 4234
gen 4235
gen 4236
gen 4237
mp 285 4208 4238
intro 4239
= 244 178
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 242 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 254 4250
all 4251
= 7 178
imp 4253 89
all 4254
imp 4255 89
* 178 1
+ 4257 5
= 4258 0
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
ind 254
+ 58 0
= 4270 0
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 236 4275
imp 4276 89
spec 4266 0 732
spec 236 1 732
mp 236 732 4279
* 203 0
+ 4281 0
= 4282 0
spec 4272 0 732
* 6 0
+ 4285 0
= 4286 1
mul0 203
law 4288
add0 4281
law 4290
subst 4287 4281 0 4289 4291
mp 4283 4284 4292
intro 4293
mp 4274 4280 4294
intro 4295
mp 4277 4278 4296
intro 4297
mp 4268 4269 4298
= 7 299
imp 4300 89
all 4301
imp 4302 89
+ 310 5
= 4304 238
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4303 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
mp 248 732 732
intro 4315
intro 4316
mp 250 732 4317
intro 4318
dne 4319
= 7 302
imp 4321 89
all 4322
imp 4323 89
+ 3591 5
= 4325 299
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
= 6 238
imp 4336 89
+ 413 1
= 4338 299
imp 4339 89
all 4340
imp 4341 89
+ 310 178
= 4343 238
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
spec 4333 6 732
= 179 299
imp 4352 89
all 4353
imp 4354 89
= 178 1
imp 4356 89
+ 787 1
= 4358 5
imp 4359 89
all 4360
imp 4361 89
imp 4357 4362
imp 3096 4363
spec 220 6 732
spec 4364 238 4365
mp 4355 4366 732
mp 4337 4367 732
mp 4342 732 4368
+ 243 6
= 4370 178
spec 4345 1 732
+ 307 178
= 4373 1
s 244
s 3576
= 4376 203
refl 4375
law 4378
subst 4377 244 17 732 4379
addS 243 5
law 4381
subst 4374 4375 178 4380 4382
mp 4371 4372 4383
intro 4384
mp 4347 4369 4385
intro 4386
mp 4350 4351 4387
intro 4388
mp 4335 732 4389
intro 4390
= 226 299
imp 4392 89
all 4393
imp 4394 89
+ 310 0
= 4396 238
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
spec 4333 0 732
spec 236 122 732
mp 4395 732 4405
* 238 203
+ 4407 0
= 4408 178
spec 4398 203 732
+ 4016 0
= 4411 1
+ 243 238
= 3856 1
+ 64 1
+ 64 178
= 4415 4416
= 1 299
= 1 178
refl 6
law 4420
subst 4419 6 238 732 4421
refl 238
law 4423
subst 4418 238 6 4422 4424
+ 58 6
refl 4426
law 4427
subst 4417 6 238 4425 4428
subst 4414 4370 178 4383 4429
mulS 238 1
law 4431
add0 4407
law 4433
subst 4412 4407 4413 4432 4434
subst 4412 4413 178 4430 4435
mp 4409 4410 4436
intro 4437
mp 4400 4406 4438
intro 4439
mp 4403 4404 4440
intro 4441
mp 4335 732 4442
intro 4443
mp 4337 4391 4444
intro 4445
dne 4446
mp 4335 732 4447
intro 4448
gen 4449
mp 247 4320 4450
intro 4451
dne 4452
intro 4453
mp 250 732 3746
intro 4455
dne 4456
mp 242 4454 4457
mp 4314 732 4458
intro 4459
gen 4460
mp 253 732 4461
intro 4462
dne 4463
intro 4464
gen 4465
mp 4252 4299 4466
gen 4467
mp 256 4240 4468
intro 4469
imp 107 236
spec 185 0 732
spec 4471 1 4472
mp 107 4473 2452
gen 4474
mp 237 4470 4475
intro 4476
spec 208 1 732
imp 230 2610
spec 199 0 732
spec 4479 1 4480
mp 230 4481 732
mp 2609 4482 2538
intro 4483
mp 202 4478 4484
intro 4485
gen 4486
mp 232 4477 4487
intro 4488
= 179 17
imp 4490 89
all 4491
imp 4492 89
spec 191 5 732
= 433 17
imp 4495 89
all 4496
imp 4497 89
imp 118 3096
imp 4498 4499
spec 3109 1 3110
spec 4500 5 4501
imp 1330 89
imp 4503 3096
imp 131 4504
spec 220 5 732
spec 4505 1 4506
mp 118 4507 732
mp 197 4508 732
mp 196 4502 4509
mp 214 4510 732
mp 4493 4494 4511
intro 4512
dne 4513
intro 4514
intro 4515
gen 4516
gen 4517
mp 225 4489 4518
intro 4519
mp 202 4478 732
= 300 122
imp 4522 89
all 4523
imp 4524 89
spec 4523 1 732
+ 299 5
= 4527 1
= 1 143
refl 145
law 4530
subst 4529 145 17 732 4531
subst 1161 17 145 4532 1163
= 4527 138
subst 2512 5 203 732 2514
+ 51 1581
+ 122 203
+ 137 6
= 1 4538
= 4538 1
+ 122 226
+ 51 5
+ 137 4542
= 4543 1
+ 51 123
+ 51 1941
= 4546 226
spec 1875 1 1876
refl 4545
law 4549
subst 4547 123 1581 4548 4550
+ 137 226
+ 51 138
= 4552 4553
+ 301 8
+ 5 1523
= 4555 4556
all 4557
spec 34 122 732
spec 4558 51 4559
spec 4554 1 4560
subst 4544 4545 4536 4551 4561
= 4538 138
= 6 1
+ 1 51
spec 15 1 732
spec 14 51 4566
+ 5 51
= 1 4568
= 4568 1
+ 1 0
s 4571
s 1352
= 4573 203
add0 1
law 4575
refl 4572
law 4577
subst 4574 4571 1 4576 4578
addS 1 0
law 4580
subst 4570 4572 203 4579 4581
refl 4565
law 4583
subst 4569 4565 203 4582 4584
subst 4564 4565 226 4567 4585
refl 4537
law 4587
subst 4563 203 226 4586 4588
subst 4540 4541 4536 4562 4589
subst 4539 4537 4536 4590 4588
+ 51 122
+ 4592 1
+ 51 137
+ 4594 5
= 4595 1
+ 4594 1
= 4597 4553
+ 4542 1
+ 51 8
= 4599 4600
all 4601
spec 23 51 732
spec 4602 122 4603
spec 4598 1 4604
subst 4596 4545 4536 4551 4605
= 4527 13
= 299 1
+ 122 51
spec 1875 51 1876
+ 137 51
= 1 4611
= 4611 1
+ 122 0
s 4614
+ 137 0
s 4616
= 4617 203
add0 122
law 4619
refl 4615
law 4621
subst 4618 4614 122 4620 4622
addS 122 0
law 4624
subst 4613 4615 238 4623 4625
refl 4609
law 4627
subst 4612 4609 238 4626 4628
subst 4608 4609 4592 4610 4629
refl 433
law 4631
subst 4607 238 4592 4630 4632
subst 4528 4593 4536 4606 4633
subst 4528 4536 4537 4591 4634
subst 4534 203 5 4535 4635
subst 4528 145 17 4533 4636
mp 4495 4526 4637
intro 4638
mp 4525 732 4639
intro 4640
gen 4641
mp 206 4521 4642
intro 4643
dne 4644
mp 4498 732 4645
intro 4646
= 122 1
= 122 123
= 1 4614
+ 17 0
add0 17
law 4652
refl 4651
law 4654
subst 4650 4651 17 4653 4655
subst 4649 0 1 2538 4656
subst 4648 25 5 732 4657
mp 37 732 4658
intro 4659
dne 4660
mp 4498 732 4661
intro 4662
mp 202 4647 4663
intro 4664
dne 4665
mp 4498 732 4666
intro 4667
gen 4668
mp 117 732 4669
intro 4670
dne 4671
intro 4672
intro 4673
gen 4674
gen 4675
mp 221 4520 4676
intro 4677
imp 196 89
= 8 178
imp 4680 89
all 4681
imp 4682 89
imp 4679 4683
all 4684
imp 216 4685
all 4686
imp 107 89
imp 4688 579
all 4689
ind 216
mp 107 732 2452
intro 4692
dne 4693
intro 4694
gen 4695
mp 4690 4691 4696
= 25 238
imp 4698 89
all 4699
imp 4700 89
= 8 299
imp 4702 89
all 4703
imp 4704 89
spec 185 1 732
spec 184 17 4706
imp 2593 89
= 8 137
imp 4709 89
all 4710
imp 4711 89
imp 4708 4712
spec 4713 1 732
= 300 6
imp 4715 89
all 4716
imp 4717 89
imp 2593 4718
spec 185 17 732
spec 4719 1 4720
mp 131 4721 732
subst 3106 203 5 4535 4722
mp 4498 732 4723
intro 4724
mp 2342 4714 4725
mp 2346 4707 4726
subst 4705 203 5 4535 4727
mp 4701 732 4728
intro 4729
gen 4730
mp 206 4521 4731
intro 4732
dne 4733
mp 4683 732 4734
intro 4735
= 8 238
imp 4737 89
all 4738
imp 4739 89
spec 107 6 732
subst 4740 0 1 2538 4741
mp 4683 732 4742
intro 4743
mp 202 4736 4744
intro 4745
dne 4746
intro 4747
gen 4748
intro 4749
gen 4750
mp 4687 4697 4751
mp 217 4678 4752
intro 4753
= 203 0
imp 4755 89
= 6 203
imp 4757 89
all 4758
imp 4759 89
imp 4756 4760
imp 208 4761
all 4762
= 0 0
imp 4764 89
= 0 203
imp 4766 89
all 4767
imp 4768 89
imp 4765 4769
ind 208
mp 4764 732 2617
intro 4772
dne 4773
intro 4774
mp 4770 4771 4775
= 203 203
spec 4758 1 732
refl 203
law 4779
mp 4777 4778 4780
intro 4781
intro 4782
intro 4783
gen 4784
mp 4763 4776 4785
mp 209 4754 4786
intro 4787
mp 196 4502 732
spec 120 1 732
spec 119 5 4790
subst 2512 5 1 732 2514
mp 566 4791 4792
mp 214 4789 4793
mp 4493 4494 4794
intro 4795
intro 4796
gen 4797
gen 4798
mp 200 4788 4799
intro 4800
nz 1
law 4802
+ 5 203
= 4804 1352
+ 1 6
= 4806 4571
= 6 0
imp 4807 4808
+ 1 178
= 4810 13
= 178 5
imp 4811 4812
all 4813
spec 46 203 732
spec 4814 0 4815
spec 4809 5 4816
+ 17 6
= 4818 1
+ 178 5
= 4820 1
= 1 4651
refl 1352
law 4823
subst 4822 1352 5 1354 4824
subst 4821 5 1352 4825 732
+ 51 13
= 1 4820
+ 51 17
+ 4829 5
= 4830 1
+ 51 18
= 4832 226
refl 4600
law 4834
subst 4833 8 13 2056 4835
+ 4829 1
+ 51 25
= 4837 4838
spec 4602 5 4603
spec 4839 1 4840
subst 4831 4600 4827 4836 4841
= 4820 13
spec 2054 51 2055
+ 17 51
= 1 4845
= 4845 1
s 4651
= 4848 203
refl 4573
law 4850
subst 4849 1352 5 1354 4851
addS 5 0
law 4853
subst 4847 4573 6 4852 4854
refl 4568
law 4856
subst 4846 4568 6 4855 4857
subst 4356 4568 4542 4844 4858
refl 7
law 4860
subst 4843 6 4542 4859 4861
subst 4821 4599 4827 4842 4862
subst 4828 7 4827 4863 4861
+ 5 226
+ 17 4542
= 4866 1
+ 17 226
= 4868 4838
+ 122 8
+ 5 123
= 4870 4871
all 4872
spec 34 5 732
spec 4873 51 4874
spec 4869 1 4875
subst 4867 4600 4827 4836 4876
= 4818 25
refl 4804
law 4879
subst 4878 203 226 4586 4880
subst 4819 4865 4827 4877 4881
subst 4819 4827 7 4864 4882
subst 4819 7 1352 4826 4883
mp 4805 4817 4884
mp 4755 4803 4885
mp 89 732 4886
intro 4887
gen 4888
mp 189 732 4889
intro 4890
dne 4891
intro 4892
gen 4893
mp 192 4801 4894
intro 4895
= 433 178
imp 4897 89
all 4898
imp 4899 89
spec 4898 1 732
+ 238 5
= 4902 203
= 1 145
refl 25
law 4905
subst 4904 25 5 732 4906
subst 2512 5 25 4907 2514
= 4902 1
+ 51 42
s 25
s 145
= 1 4912
= 4912 1
+ 42 51
+ 1546 51
= 4916 1
+ 1 4829
= 4865 4600
spec 34 1 732
spec 33 51 4920
spec 4919 17 4921
+ 1 4845
+ 5 4609
= 4924 8
spec 1582 51 1583
refl 4923
law 4927
subst 4925 4845 4829 4926 4928
+ 1546 1
= 4930 4871
spec 23 1 732
spec 22 17 4932
spec 4931 51 4933
subst 4917 4923 4918 4929 4934
subst 4917 4918 4910 4922 4935
s 42
= 1 4916
+ 42 0
s 4939
+ 1546 0
s 4941
= 4942 203
add0 42
law 4944
refl 4940
law 4946
subst 4943 4939 42 4945 4947
addS 42 0
law 4949
subst 4917 4940 4937 4948 4950
refl 4915
law 4952
subst 4938 4915 4937 4951 4953
= 4912 203
refl 4911
law 4956
subst 4955 25 42 1584 4957
subst 4914 4937 4915 4954 4958
subst 4914 4915 4910 4936 4959
subst 4913 4911 4910 4960 4957
+ 4592 5
= 4962 1
+ 51 145
= 4964 226
refl 4838
law 4966
subst 4965 25 42 1584 4967
= 4593 4545
spec 4602 17 4603
spec 4969 1 4970
subst 4963 4838 4910 4968 4971
= 4902 13
= 238 1
= 1 4609
= 4609 1
= 4615 203
refl 4848
law 4978
subst 4977 4651 17 4653 4979
addS 17 0
law 4981
subst 4976 4848 178 4980 4982
refl 4845
law 4984
subst 4975 4845 178 4983 4985
subst 4974 4845 4829 4926 4986
refl 179
law 4988
subst 4973 178 4829 4987 4989
subst 4909 4837 4910 4972 4990
subst 4909 4910 4911 4961 4991
subst 4903 25 5 4908 4992
mp 180 4901 4993
intro 4994
mp 4900 732 4995
intro 4996
gen 4997
mp 117 732 4998
intro 4999
dne 5000
intro 5001
gen 5002
gen 5003
mp 186 4896 5004
intro 5005
spec 140 1 732
+ 123 5
= 5008 18
= 2097 123
= 1941 122
imp 5010 5011
+ 301 17
+ 5013 1
= 5014 8
= 5013 5
imp 5015 5016
all 5017
spec 40 123 732
spec 5018 17 5019
spec 5012 5 5020
+ 1941 17
= 5022 1
+ 1 1546
+ 143 5
= 1 5025
= 5025 1
+ 1849 5
= 5028 1
+ 5 1581
spec 4873 1 4874
spec 32 122 5031
+ 17 1941
= 5033 25
refl 4871
law 5035
subst 5034 123 1581 4548 5036
+ 1849 1
+ 17 138
= 5038 5039
= 169 4870
all 5041
spec 23 5 732
spec 5042 122 5043
spec 5040 1 5044
subst 5029 4871 5030 5037 5045
subst 5029 5030 5024 5032 5046
= 5025 13
refl 169
law 5049
subst 5048 145 1546 1877 5050
subst 5027 4930 5024 5047 5051
subst 5026 169 5024 5052 5050
+ 1581 5
+ 5 137
+ 5055 17
= 5056 1
+ 1 145
+ 5 143
= 5059 8
refl 5058
law 5061
subst 5060 145 1546 1877 5062
+ 5055 1
+ 5 138
= 5064 5065
spec 22 122 4932
spec 5066 5 5067
subst 5057 5058 5024 5063 5068
= 5022 42
refl 5008
law 5071
subst 5070 123 1581 4548 5072
subst 5023 5054 5024 5069 5073
subst 5023 5024 169 5053 5074
subst 5023 169 18 732 5075
mp 5009 5021 5076
mp 124 5007 5077
intro 5078
mp 142 732 5079
intro 5080
gen 5081
mp 172 732 5082
intro 5083
dne 5084
intro 5085
gen 5086
gen 5087
gen 5088
mp 177 5006 5089
intro 5090
* 301 122
+ 5092 1
= 5093 156
imp 5094 89
all 5095
imp 5096 89
* 403 137
+ 5098 1
= 5099 5092
imp 5100 89
all 5101
imp 5102 89
* 5 122
+ 5104 652
+ 5092 5105
= 5106 156
spec 5101 5105 732
* 17 137
+ 5109 64
+ 5098 5110
= 5111 513
+ 403 17
= 1 5113
refl 2108
law 5115
subst 5114 2108 137 732 5116
subst 3544 137 2108 5117 3546
* 5113 5
+ 5109 5119
+ 5098 5120
* 5113 1
= 5121 5122
= 1 1941
refl 123
law 5125
subst 5124 123 17 732 5126
subst 1161 17 123 5127 1163
= 5121 1
* 122 301
+ 5104 5130
+ 860 5131
+ 64 5132
* 2108 123
* 5113 1941
= 1 5135
= 5135 1
+ 5 301
* 5138 1581
+ 17 403
* 5140 5055
= 5141 1
+ 64 5104
+ 860 5130
+ 5143 5144
+ 1272 5109
* 137 403
+ 3132 5147
+ 5146 5148
= 5149 1
+ 5104 5144
+ 64 5151
+ 5109 5148
+ 1272 5153
+ 1272 1
= 5154 5155
+ 3132 1
+ 5109 5157
+ 5109 1
+ 3132 5159
= 5158 5160
+ 5130 8
+ 5130 1
+ 5 5163
= 5162 5164
all 5165
spec 34 5104 732
spec 5166 860 5167
spec 5161 5130 5168
refl 5152
law 5170
subst 5156 5151 5132 5169 5171
+ 5146 1
+ 1272 5159
= 5173 5174
* 17 122
+ 5176 5
+ 5177 1
+ 5176 8
= 5178 5179
all 5180
spec 23 64 732
spec 5181 5104 5182
spec 5175 5144 5183
subst 5150 5152 5133 5172 5184
* 5 1581
* 301 1581
+ 5186 5187
* 17 5055
* 403 5055
+ 5189 5190
= 5191 1
+ 5143 5187
+ 5146 5190
= 5194 5173
= 5190 1
+ 619 5092
+ 1176 5098
= 5198 1
+ 860 5092
+ 3132 5098
= 5201 5157
= 964 914
spec 66 301 732
spec 5203 122 5204
refl 5200
law 5206
subst 5202 5092 5130 5205 5207
+ 1 5098
= 5198 5209
spec 5203 1 5204
refl 5197
law 5212
subst 5210 619 860 5211 5213
subst 5199 5200 5144 5208 5214
* 403 8
+ 1176 964
= 5216 5217
spec 2401 1 2402
spec 5218 122 5219
subst 5196 5197 5144 5215 5220
refl 5193
law 5222
subst 5195 5187 5144 5221 5223
+ 1 5190
= 5191 5225
= 5189 1
+ 59 5104
+ 69 5109
+ 1 5109
= 5229 5230
= 70 1277
spec 66 5 732
spec 5232 1 5233
refl 5228
law 5235
subst 5231 59 64 5234 5236
* 122 8
+ 158 582
= 5238 5239
all 5240
spec 74 5 732
spec 5241 1 5242
spec 72 122 5243
subst 5227 5228 5143 5237 5244
refl 5188
law 5246
subst 5226 5186 5143 5245 5247
subst 5192 5193 5145 5224 5248
* 5140 1
+ 70 964
= 5250 5251
* 145 1
+ 582 59
= 5253 5254
all 5255
spec 80 5 732
spec 5256 301 5257
spec 5252 1581 5258
subst 5142 5188 5145 5249 5259
subst 5142 5145 5133 5185 5260
* 5138 123
* 5140 1941
= 5263 5250
refl 5262
law 5265
subst 5264 123 1581 4548 5266
* 1 1941
= 5135 5268
spec 1653 5 1654
refl 5134
law 5271
subst 5269 2108 5138 5270 5272
subst 5137 5262 5139 5267 5273
subst 5137 5139 5133 5261 5274
subst 5136 5134 5133 5275 5272
+ 860 5104
+ 64 5277
+ 5130 5278
+ 3132 5109
+ 1272 5280
+ 5147 5281
= 5282 1
+ 5130 5277
+ 64 5284
+ 5147 5280
+ 1272 5286
= 5287 5155
= 5286 1
+ 5130 5104
+ 860 5290
+ 5147 5109
+ 3132 5292
= 5293 5157
+ 5147 1
+ 1 5147
= 5295 5296
spec 15 5130 732
spec 5297 5104 5298
refl 5291
law 5300
subst 5294 5290 5131 5299 5301
+ 5147 5157
+ 3132 5295
= 5303 5304
* 301 409
+ 5306 8
+ 5306 1
+ 5 5308
= 5307 5309
all 5310
spec 34 5130 732
spec 5311 860 5312
spec 5305 5104 5313
subst 5289 5291 5132 5302 5314
refl 5285
law 5316
subst 5288 5284 5132 5315 5317
+ 5147 5155
+ 1272 5295
= 5319 5320
spec 5311 64 5312
spec 5321 5277 5322
subst 5283 5285 5133 5318 5323
* 2108 1
+ 5104 5325
+ 5130 5326
+ 5147 5120
= 5328 5295
= 5120 1
+ 64 860
+ 5104 5331
+ 1272 3132
+ 5109 5333
= 5334 1
+ 5104 860
+ 64 5336
+ 5109 3132
+ 1272 5338
= 5339 5155
= 5159 5230
spec 15 5104 732
spec 5341 860 5342
refl 5337
law 5344
subst 5340 5336 5277 5343 5345
+ 5109 5155
= 5347 5174
spec 5166 64 5167
spec 5348 860 5349
subst 5335 5337 5278 5346 5350
= 5120 5159
= 5119 1
* 5138 1
* 5140 5
= 5355 1
+ 59 619
+ 69 1176
= 5358 1
+ 64 619
+ 1272 1176
= 5361 5155
refl 5360
law 5363
subst 5362 619 860 5211 5364
= 5358 2370
refl 5357
law 5367
subst 5366 59 64 5234 5368
subst 5359 5360 5331 5365 5369
spec 5252 1 5258
subst 5356 5357 5331 5370 5371
= 5119 64
refl 5325
law 5374
subst 5373 2108 5138 5270 5375
subst 5353 5354 5331 5372 5376
refl 5326
law 5378
subst 5352 5325 5331 5377 5379
subst 5330 5332 5278 5351 5380
refl 5327
law 5382
subst 5329 5326 5278 5381 5383
+ 1 5120
= 5121 5385
+ 5092 5326
refl 5387
law 5388
subst 5386 5092 5130 5205 5389
subst 5129 5327 5279 5384 5390
subst 5129 5279 5133 5324 5391
subst 5129 5133 5134 5276 5392
subst 5123 123 17 5128 5393
subst 5112 2108 137 5118 5394
mp 5107 5108 5395
intro 5396
mp 5103 732 5397
intro 5398
gen 5399
mp 126 732 5400
intro 5401
dne 5402
mp 5097 732 5403
intro 5404
gen 5405
mp 141 732 5406
intro 5407
dne 5408
intro 5409
intro 5410
gen 5411
gen 5412
gen 5413
gen 5414
mp 168 5091 5415
intro 5416
+ 301 122
+ 5418 1
= 5419 143
imp 5420 89
all 5421
imp 5422 89
+ 403 137
+ 5424 1
= 5425 5418
imp 5426 89
all 5427
imp 5428 89
+ 5418 8
= 5430 143
spec 5427 8 732
+ 5424 18
= 5433 1581
+ 5113 1
= 5433 5435
= 5433 1
+ 122 301
+ 5 5438
+ 1 5439
+ 2108 123
+ 5113 1941
= 1 5442
= 5442 1
+ 5138 1581
+ 5140 5055
= 5446 1
+ 1 5438
+ 5 5448
spec 32 5438 5031
+ 301 1581
+ 5 5451
+ 403 5055
+ 17 5453
= 5454 25
= 5453 1
+ 1 5418
+ 5 5424
= 5458 8
spec 1653 122 1654
refl 5457
law 5461
subst 5459 5418 5438 5460 5462
+ 409 8
+ 5 1783
= 5464 5465
all 5466
spec 34 301 732
spec 5467 1 5468
spec 1537 122 5469
subst 5456 5457 5448 5463 5470
refl 5452
law 5472
subst 5455 5451 5448 5471 5473
+ 5140 1
+ 17 1535
= 5475 5476
spec 5042 301 5043
spec 5477 1581 5478
subst 5447 5452 5449 5474 5479
subst 5447 5449 5440 5450 5480
+ 5138 123
+ 5140 1941
= 5483 5475
refl 5482
law 5485
subst 5484 123 1581 4548 5486
+ 1 1941
= 5442 5488
refl 5441
law 5490
subst 5489 2108 5138 5270 5491
subst 5444 5482 5445 5487 5492
subst 5444 5445 5440 5481 5493
subst 5443 5441 5440 5494 5491
+ 5438 13
+ 137 403
+ 5497 2020
= 5498 1
+ 1 5138
+ 122 5500
+ 5 5140
+ 137 5502
= 5503 1
+ 122 5138
+ 1 5505
+ 137 5140
+ 5 5507
= 5508 8
+ 137 25
= 5510 5039
spec 4558 5 4559
spec 5511 301 5512
refl 5506
law 5514
subst 5509 5505 5439 5513 5515
+ 137 8
= 5517 5065
spec 4558 1 4559
spec 5518 5138 5519
subst 5504 5506 5440 5516 5520
+ 301 13
+ 122 5522
+ 403 2020
+ 137 5524
= 5525 138
= 5524 1
+ 1 2108
+ 5 5113
= 5529 8
refl 5528
law 5531
subst 5530 2108 5138 5270 5532
spec 1537 5 5469
subst 5527 5528 5500 5533 5534
refl 5523
law 5536
subst 5526 5522 5500 5535 5537
+ 5497 1
+ 137 1535
= 5539 5540
= 2109 4555
all 5542
spec 23 122 732
spec 5543 301 5544
spec 5541 13 5545
subst 5499 5523 5501 5538 5546
subst 5499 5501 5440 5521 5547
+ 5438 8
+ 5497 18
= 5550 5539
refl 5549
law 5552
subst 5551 8 13 2056 5553
+ 1 18
= 5433 5555
refl 5430
law 5557
subst 5556 5418 5438 5460 5558
subst 5437 5549 5496 5554 5559
subst 5437 5496 5440 5548 5560
subst 5437 5440 5441 5495 5561
subst 5436 123 17 5128 5562
subst 5434 2108 137 5118 5563
mp 5431 5432 5564
intro 5565
mp 5429 732 5566
intro 5567
gen 5568
mp 126 732 5569
intro 5570
dne 5571
mp 5423 732 5572
intro 5573
gen 5574
mp 141 732 5575
intro 5576
dne 5577
intro 5578
intro 5579
gen 5580
gen 5581
gen 5582
gen 5583
mp 155 5417 5584
intro 5585
= 5517 17
spec 2719 8 732
+ 301 18
= 5589 1
= 5589 13
= 1 137
= 1 5013
refl 1941
law 5594
subst 5593 1941 122 732 5595
refl 122
law 5597
subst 5592 122 1941 5596 5598
+ 1 5055
+ 5013 5
= 1 5601
= 5601 1
+ 17 301
+ 5604 5
= 5605 1
+ 5 1874
spec 32 137 5031
+ 17 2108
= 5609 25
spec 1525 1 1526
refl 5065
law 5612
subst 5610 138 1874 5611 5613
+ 5604 1
+ 17 1523
= 5615 5616
spec 5042 137 5043
spec 5617 1 5618
subst 5606 5065 5607 5614 5619
subst 5606 5607 5600 5608 5620
= 5601 13
spec 1525 5 1526
refl 2097
law 5624
subst 5622 1941 5055 5623 5625
subst 5603 5064 5600 5621 5626
subst 5602 2097 5600 5627 5625
+ 137 13
+ 301 2020
= 5630 1
+ 5 5013
= 5632 8
refl 5488
law 5634
subst 5633 1941 5055 5623 5635
spec 1538 1 1539
spec 4557 5 5637
subst 5631 5488 5600 5636 5638
= 5589 1523
refl 5517
law 5641
subst 5640 8 13 2056 5642
subst 5590 5629 5600 5639 5643
subst 5590 5600 2097 5628 5644
subst 5591 1941 122 5599 5645
subst 5590 123 17 5128 5646
mp 5587 5588 5647
intro 5648
mp 2721 732 5649
intro 5650
gen 5651
mp 126 732 5652
intro 5653
dne 5654
mp 2674 732 5655
intro 5656
gen 5657
mp 126 732 5658
intro 5659
dne 5660
intro 5661
intro 5662
gen 5663
gen 5664
gen 5665
mp 136 5586 5666
intro 5667
= 1352 1
spec 116 0 732
= 4651 1
subst 5671 5 1 732 1354
mp 5669 5670 5672
intro 5673
intro 5674
gen 5675
gen 5676
mp 121 5668 5677
intro 5678
= 4565 203
spec 110 51 732
= 1 6
subst 5682 203 226 4586 4780
subst 4570 226 203 5683 4567
mp 5680 5681 5684
intro 5685
gen 5686
mp 113 5679 5687
intro 5688
spec 105 1 732
spec 3 1 732
mp 3 5690 5691
intro 5692
gen 5693
mp 108 5689 5694
intro 5695
= 4571 1
spec 100 0 732
mp 5697 5698 4576
intro 5699
gen 5700
mp 103 5696 5701
intro 5702
* 1 0
= 5704 0
spec 95 0 732
mul0 1
law 5707
mp 5705 5706 5708
intro 5709
gen 5710
mp 98 5703 5711
intro 5712
spec 90 1 732
spec 56 1 732
mp 56 5714 5715
intro 5716
gen 5717
mp 93 5713 5718
intro 5719
* 69 203
* 5 203
* 17 5722
= 5721 5723
imp 84 5724
all 5725
* 59 0
* 5 5704
= 5727 5728
ind 84
* 69 0
= 5731 1
* 5 0
= 1324 70
= 1 5733
refl 5704
law 5736
subst 5735 5704 0 5708 5737
refl 5733
law 5739
subst 5734 0 5704 5738 5740
= 1 1324
mul0 5
law 5743
subst 5742 5733 0 5744 5740
subst 2609 5733 5728 5741 5745
mul0 59
law 5747
subst 5732 0 5728 5746 5748
mp 5729 5730 5749
* 1264 6
= 5751 1
+ 82 69
* 1264 5
+ 5754 1264
= 5755 1
+ 83 69
* 122 69
+ 5758 1264
= 5759 1
+ 59 5
* 17 5761
+ 69 17
* 122 5763
= 5764 582
* 17 6
= 1 5766
mulS 5 1
law 5768
refl 5722
law 5770
subst 5767 5722 5761 5769 5771
refl 5762
law 5773
subst 5765 5761 5722 5772 5774
= 1 5764
+ 69 1
* 122 5777
+ 5758 582
= 5778 5779
* 137 8
+ 650 652
= 5781 5782
all 5783
spec 74 17 732
spec 5784 59 5785
spec 5780 5 5786
subst 5776 5762 5757 5787 5774
subst 5760 5762 5723 5775 5788
+ 1 1264
= 5755 5790
refl 5753
law 5792
subst 5791 82 83 732 5793
subst 5756 5757 5723 5789 5794
mulS 69 1
law 5796
subst 5752 5753 5723 5795 5797
intro 5798
gen 5799
mp 5726 5750 5800
gen 5801
gen 5802
mp 87 5720 5803
intro 5804
* 2066 5
= 5806 1
* 1 18
* 5 2066
= 5809 1
+ 1277 64
+ 5104 1272
= 5812 1
+ 70 64
+ 158 1272
= 5815 2573
spec 66 1 732
spec 65 5 5817
refl 5814
law 5819
subst 5816 64 59 5818 5820
+ 1 1272
= 5812 5822
spec 65 17 5817
refl 5811
law 5825
subst 5823 1277 70 5824 5826
subst 5813 5814 77 5821 5827
* 5 123
+ 5104 59
= 5829 5830
spec 74 1 732
spec 73 17 5832
spec 5831 5 5833
subst 5810 5811 77 5828 5834
* 2066 1
* 1 2066
= 5836 5837
spec 66 18 732
spec 5838 1 5839
subst 5807 5808 77 5835 5840
gen 5841
gen 5842
gen 5843
mp 81 5805 5844
intro 5845
* 17 4804
* 17 203
+ 69 5848
= 5847 5849
imp 72 5850
all 5851
* 5 4571
+ 59 5733
= 5853 5854
ind 72
* 17 1352
= 5857 1
= 69 1
+ 59 0
+ 69 0
= 5861 5777
refl 5860
law 5863
subst 5862 0 5733 5745 5864
= 1 5861
add0 59
law 5867
subst 5866 5860 59 5868 5864
subst 5859 5860 5854 5865 5869
= 5857 70
refl 5853
law 5872
subst 5871 4571 1 4576 5873
subst 5858 59 5854 5870 5874
mp 5855 5856 5875
* 122 4818
= 5877 1
* 17 9
s 18
* 122 5880
= 5881 1
+ 68 17
* 122 18
+ 5884 122
= 5885 1
+ 71 17
+ 1264 158
+ 5888 122
= 5889 1
+ 70 17
+ 69 5891
+ 158 122
+ 1264 5893
+ 1264 1
= 5894 5895
* 122 6
= 1 5897
mulS 17 1
law 5899
refl 5848
law 5901
subst 5898 5848 5891 5900 5902
refl 5892
law 5904
subst 5896 5891 5848 5903 5905
+ 5888 1
+ 1264 2573
= 5907 5908
* 137 122
+ 5910 5
+ 5911 1
+ 5910 8
= 5912 5913
all 5914
spec 23 69 732
spec 5915 70 5916
spec 5909 17 5917
subst 5890 5892 5849 5906 5918
= 5885 1581
refl 5883
law 5921
subst 5920 68 71 732 5922
subst 5886 5887 5849 5919 5923
mulS 17 8
law 5925
subst 5882 5883 5849 5924 5926
= 5877 582
addS 5 1
law 5929
refl 5847
law 5931
subst 5928 4804 9 5930 5932
subst 5878 5879 5849 5927 5933
intro 5934
gen 5935
mp 5852 5876 5936
gen 5937
gen 5938
mp 75 5846 5939
intro 5940
= 5722 4140
imp 65 5942
all 5943
= 5704 48
ind 65
= 5733 1
subst 2558 48 0 2556 2560
subst 5947 0 48 5948 5708
mp 5945 5946 5949
= 5766 1
= 5763 1
+ 64 5
* 6 17
= 1 5954
spec 62 1 732
spec 61 5 5956
refl 4140
law 5958
subst 5955 4140 5953 5957 5959
= 5763 42
refl 5761
law 5962
subst 5961 59 64 732 5963
subst 5952 5953 4140 5960 5964
subst 5951 5761 4140 5965 5769
intro 5966
gen 5967
mp 5944 5950 5968
gen 5969
mp 67 5941 5970
intro 5971
* 6 203
+ 5722 203
= 5973 5974
imp 61 5975
all 5976
+ 5704 0
= 4281 5978
ind 61
= 4285 1
+ 5733 0
= 1 5982
add0 5704
law 5984
refl 5978
law 5986
subst 5983 5978 5704 5985 5987
subst 2609 5704 5978 5988 5738
subst 5981 0 5978 5989 4289
mp 5979 5980 5990
* 178 6
= 5992 1
* 178 5
+ 5994 178
= 5995 1
+ 60 6
+ 69 5
+ 5998 178
= 5999 1
+ 60 5
s 6001
+ 5998 17
s 6003
= 6004 1
+ 5761 1
s 6006
+ 5763 5
s 6008
= 6009 1
+ 5761 203
+ 5763 6
= 6012 4806
refl 6011
law 6014
subst 6013 5761 5722 5772 6015
= 1 6012
addS 5761 1
law 6018
subst 6017 6011 6007 6019 6015
subst 6010 6011 5974 6016 6020
= 6004 203
+ 5998 1
+ 5777 5
= 6023 6024
+ 1264 5
+ 6026 1
+ 5895 5
= 6027 6028
all 6029
spec 29 59 732
spec 6030 1 6031
spec 6025 5 6032
refl 6002
law 6034
subst 6022 6001 6006 6033 6035
subst 6005 6007 5974 6021 6036
addS 60 5
law 6038
subst 6000 6002 5974 6037 6039
= 5995 4810
subst 6041 58 60 732 4428
subst 5996 5997 5974 6040 6042
mulS 6 1
law 6044
subst 5993 4426 5974 6043 6045
intro 6046
gen 6047
mp 5977 5991 6048
gen 6049
mp 63 5972 6050
intro 6051
* 51 203
= 6053 203
imp 56 6054
all 6055
* 51 0
= 6057 0
ind 56
mul0 51
law 6060
mp 6058 6059 6061
* 51 6
= 6063 1
+ 55 51
+ 388 51
= 6066 1
+ 55 0
s 6068
+ 388 0
s 6070
= 6071 1
s 55
= 389 203
refl 6073
law 6075
subst 6074 55 1 732 6076
= 6071 203
add0 55
law 6079
refl 6069
law 6081
subst 6078 6068 55 6080 6082
subst 6072 6073 203 6077 6083
addS 55 0
law 6085
subst 6067 6069 203 6084 6086
mulS 51 1
law 6088
subst 6064 6065 203 6087 6089
intro 6090
gen 6091
mp 6056 6062 6092
mp 57 6052 6093
intro 6094
= 2678 1
+ 5704 1
+ 5733 5
= 6098 1
= 6098 13
refl 6097
law 6101
subst 6100 5704 0 5708 6102
subst 6099 2 1 5691 6103
mulS 1 0
law 6105
subst 6096 6097 1 6104 6106
gen 6107
mp 54 6095 6108
intro 6109
* 0 203
= 6111 0
imp 49 6112
all 6113
* 0 0
= 6115 0
ind 49
mul0 0
law 6118
mp 6116 6117 6119
* 0 6
= 6121 1
+ 48 0
+ 2557 0
= 6124 1
add0 48
law 6126
subst 6125 48 0 732 6127
mulS 0 1
law 6129
subst 6122 6123 0 6128 6130
intro 6131
gen 6132
mp 6114 6120 6133
mp 50 6110 6134
intro 6135
= 123 25
imp 6137 3575
= 138 8
= 137 5
imp 6139 6140
all 6141
spec 40 17 732
spec 6142 5 6143
spec 6138 1 6144
= 145 1
= 1546 1
spec 14 5 4566
subst 6147 13 8 6148 732
subst 6146 42 8 6149 1584
mp 36 6145 6150
intro 6151
gen 6152
gen 6153
gen 6154
mp 47 6136 6155
intro 6156
+ 17 203
= 6158 4804
imp 6159 37
imp 38 6160
all 6161
= 1352 4571
imp 6163 114
ind 38
subst 5671 4571 1 4576 732
subst 1330 1352 1 6166 4825
intro 6167
mp 6164 6165 6168
= 4911 9
inj 25 8
law 6171
+ 122 6
= 6173 1
subst 6174 4804 9 5930 732
= 1 6173
addS 17 1
law 6177
refl 6158
law 6179
subst 6176 6158 4911 6178 6180
subst 4914 6158 9 6175 6181
mp 6170 6172 6182
mp 36 732 6183
intro 6184
intro 6185
gen 6186
mp 6162 6169 6187
gen 6188
gen 6189
mp 41 6157 6190
intro 6191
+ 122 18
= 6193 1
+ 2066 5
= 6195 1
+ 2020 1
+ 2163 1
+ 17 123
= 6198 6199
spec 5042 17 5043
spec 6200 1 6201
= 6195 13
spec 1582 5 1583
refl 19
law 6205
subst 6203 18 2020 6204 6206
subst 6196 6197 31 6202 6207
= 1 6195
+ 2066 1
+ 122 25
= 6210 6211
= 2097 5517
all 6213
spec 23 17 732
spec 6214 5 6215
spec 6212 1 6216
subst 6209 19 20 6217 6206
subst 6194 19 31 6208 6218
gen 6219
gen 6220
gen 6221
mp 35 6192 6222
intro 6223
+ 17 13
+ 145 17
= 1 6226
spec 6214 1 6215
spec 5041 5 6228
refl 26
law 6230
subst 6227 26 6225 6229 6231
= 6193 123
refl 20
law 6234
subst 6233 8 13 2056 6235
subst 6194 6225 26 6232 6236
subst 6196 20 26 6237 6217
gen 6238
gen 6239
gen 6240
mp 30 6224 6241
intro 6242
+ 18 203
+ 17 4804
= 6244 6245
imp 21 6246
all 6247
+ 8 0
+ 5 4571
= 6249 6250
ind 21
+ 18 0
= 6253 1
= 18 25
= 1 1352
refl 4571
law 6257
subst 6256 4571 1 4576 6258
refl 8
law 6260
subst 6255 1 4571 6259 6261
add0 8
law 6263
subst 6254 8 6250 6262 6264
mp 6251 6252 6265
+ 2066 6
= 6267 1
s 19
s 6195
= 6270 1
s 20
s 6193
= 6273 1
+ 17 9
+ 122 5880
= 6276 123
= 1 4818
subst 6278 4804 9 5930 4880
refl 6275
law 6280
subst 6277 9 4804 6279 6281
= 1 6276
addS 17 8
law 6284
subst 6283 6275 6272 6285 6281
subst 6274 6275 6245 6282 6286
= 6270 203
refl 6269
law 6289
subst 6288 19 20 732 6290
subst 6271 6272 6245 6287 6291
addS 18 1
law 6293
subst 6268 6269 6245 6292 6294
intro 6295
gen 6296
mp 6248 6266 6297
gen 6298
gen 6299
mp 24 6243 6300
intro 6301
+ 203 5
= 4804 6303
imp 14 6304
all 6305
= 4571 2
ind 14
= 1 2098
refl 2
law 6310
subst 6309 2 1 5691 6311
subst 5669 1 2 6312 4576
mp 6307 6308 6313
= 5880 1
s 13
+ 6 17
= 1 6317
spec 11 1 732
spec 10 5 6319
refl 6303
law 6321
subst 6318 6303 6316 6320 6322
= 5880 203
refl 9
law 6325
subst 6324 8 13 732 6326
subst 6315 6316 6303 6323 6327
subst 4819 9 6303 6328 5930
intro 6329
gen 6330
mp 6306 6314 6331
gen 6332
mp 16 6302 6333
intro 6334
+ 6 203
s 4804
= 6336 6337
imp 10 6338
all 6339
+ 203 0
= 6341 4572
ind 10
+ 6 0
= 6344 1
subst 4757 1 4571 6259 4780
add0 203
law 6347
subst 6345 203 4572 6346 6348
mp 6342 6343 6349
+ 178 6
= 6351 1
s 7
s 4820
= 6354 1
s 9
s 5880
= 6357 203
refl 6356
law 6359
subst 6358 9 4804 6279 6360
= 6354 203
refl 6353
law 6363
subst 6362 7 9 732 6364
subst 6355 6356 6337 6361 6365
addS 6 1
law 6367
subst 6352 6353 6337 6366 6368
intro 6369
gen 6370
mp 6340 6350 6371
gen 6372
mp 12 6335 6373
intro 6374
+ 0 203
= 6376 203
imp 3 6377
all 6378
+ 0 0
= 6380 0
ind 3
add0 0
law 6383
mp 6381 6382 6384
+ 0 6
= 6386 1
s 2
s 2098
= 6389 203
refl 6388
law 6391
subst 6390 2 1 732 6392
addS 0 1
law 6394
subst 6387 6388 203 6393 6395
intro 6396
gen 6397
mp 6379 6385 6398
mp 4 6375 6399"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 7 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) :=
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
