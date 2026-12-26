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
v n8
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n9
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
* 5 3
v n4
= 27 28
imp 29 7
all 30
imp 31 7
v n5
= 27 33
imp 34 7
all 35
imp 36 7
imp 37 7
* 1 11
s 39
= 4 40
imp 41 7
all 42
imp 43 7
v n2
* 3 40
+ 46 1
= 45 47
imp 48 7
all 49
imp 50 7
imp 51 7
imp 44 52
imp 53 7
s 45
+ 55 3
v n10
= 56 57
imp 58 7
all 59
imp 60 7
s 11
+ 62 3
v n3
* 55 64
s 65
= 63 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 11
= 28 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n11
* 11 80
s 81
+ 82 3
s 55
* 84 64
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 28 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 61 100
all 101
all 102
v n6
+ 104 1
s 105
+ 106 3
s 5
* 108 11
s 109
= 107 110
imp 111 7
all 112
imp 113 7
* 3 110
+ 115 105
= 45 116
imp 117 7
all 118
imp 119 7
imp 120 7
imp 114 121
imp 122 7
imp 123 7
imp 103 124
imp 125 7
imp 126 7
imp 54 127
imp 128 7
imp 129 7
all 130
imp 131 7
imp 132 7
all 133
imp 134 7
* 57 13
= 56 136
imp 137 7
all 138
imp 139 7
imp 140 100
all 141
all 142
+ 33 1
s 144
+ 145 3
v n7
* 5 147
s 148
* 149 11
s 150
= 146 151
imp 152 7
all 153
imp 154 7
* 3 151
+ 156 144
= 45 157
imp 158 7
all 159
imp 160 7
imp 161 7
imp 155 162
imp 163 7
imp 164 7
imp 143 165
imp 166 7
imp 167 7
imp 54 168
imp 169 7
imp 170 7
all 171
imp 172 7
imp 173 7
all 174
imp 175 7
= 56 104
imp 177 7
all 178
imp 179 7
v n12
* 11 181
s 182
+ 183 3
= 184 86
imp 185 7
all 186
imp 187 7
+ 91 182
= 28 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 188 194
imp 195 7
imp 79 196
imp 180 197
all 198
all 199
s 64
+ 201 3
s 28
* 203 11
s 204
= 202 205
imp 206 7
all 207
imp 208 7
* 3 205
+ 210 64
= 45 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 209 216
imp 217 7
imp 218 7
imp 200 219
imp 220 7
imp 221 7
imp 54 222
imp 223 7
imp 224 7
all 225
imp 226 7
imp 227 7
all 228
imp 229 7
= 12 64
imp 231 7
all 232
imp 233 7
= 12 28
imp 235 7
all 236
imp 237 7
imp 234 238
imp 238 234
imp 240 7
imp 239 241
imp 242 7
imp 230 243
imp 176 244
imp 135 245
imp 38 246
imp 32 247
imp 26 248
all 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
+ 17 163
* 127 1
+ 17 446
= 445 447
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
all 454
all 455
+ 51 1
= 457 6
imp 458 89
all 459
imp 460 89
all 461
= 294 17
imp 463 89
all 464
imp 465 89
imp 466 89
imp 293 467
imp 468 89
imp 469 89
all 470
imp 471 89
all 472
all 473
imp 331 322
all 475
all 476
all 477
all 478
imp 322 89
all 480
imp 481 89
all 482
all 483
all 484
s 392
= 184 486
imp 487 89
all 488
imp 489 89
v n7
* 5 491
s 492
+ 493 1
= 494 398
imp 495 89
all 496
imp 497 89
+ 403 492
= 142 499
imp 500 89
all 501
imp 502 89
imp 503 89
imp 498 504
imp 505 89
imp 322 506
imp 490 507
all 508
all 509
s 253
* 511 5
s 512
= 416 513
imp 514 89
all 515
imp 516 89
* 1 513
+ 518 127
= 17 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
imp 526 89
imp 510 527
imp 528 89
imp 529 89
imp 387 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
= 184 491
imp 539 89
all 540
imp 541 89
v n8
* 5 543
s 544
+ 545 1
= 546 398
imp 547 89
all 548
imp 549 89
+ 403 544
= 142 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 550 556
imp 557 89
imp 322 558
imp 542 559
all 560
all 561
* 256 5
s 563
= 416 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 127
= 17 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
imp 562 578
imp 579 89
imp 580 89
imp 387 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
* 1 127
= 5 590
imp 591 89
imp 589 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 538 597
all 598
all 599
all 600
* 255 5
+ 142 602
* 255 1
+ 127 604
= 603 605
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
+ 127 602
+ 17 604
= 613 614
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
= 603 614
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 621 628
imp 612 629
all 630
all 631
all 632
all 633
+ 148 602
+ 127 17
+ 636 604
= 635 637
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 612 644
all 645
all 646
all 647
all 648
+ 17 142
+ 650 602
+ 17 127
+ 652 604
= 651 653
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 612 660
all 661
all 662
all 663
all 664
* 392 5
+ 255 666
* 392 1
+ 142 668
= 667 669
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
+ 127 666
+ 17 668
= 677 678
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
+ 255 127
+ 686 666
+ 148 668
= 687 688
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 685 695
imp 676 696
all 697
all 698
all 699
all 700
all 701
= 70 5
imp 703 89
all 704
imp 705 89
+ 0 446
= 445 707
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 706 714
all 715
all 716
= 446 17
imp 718 89
all 719
imp 720 89
= 446 69
imp 722 89
all 723
imp 724 89
imp 721 725
all 726
all 727
all 728
imp 231 89
all 730
imp 731 89
imp 732 206
all 733
= 446 18
imp 735 89
all 736
imp 737 89
= 446 5
imp 739 89
all 740
imp 741 89
imp 738 742
imp 721 743
all 744
all 745
all 746
imp 738 721
imp 742 748
all 749
all 750
all 751
imp 714 706
all 753
all 754
* 142 5
+ 127 756
* 142 1
+ 17 758
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
+ 17 756
+ 127 758
= 767 768
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 766 775
all 776
all 777
all 778
* 5 255
s 780
+ 781 1
= 782 398
imp 783 89
all 784
imp 785 89
+ 403 780
= 142 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 786 792
imp 793 89
imp 322 794
imp 391 795
all 796
all 797
imp 387 89
imp 798 799
imp 800 89
imp 801 89
imp 387 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
all 810
= 457 17
imp 812 89
all 813
imp 814 89
= 457 5
imp 816 89
all 817
imp 818 89
= 457 69
imp 820 89
all 821
imp 822 89
imp 819 823
imp 815 824
all 825
all 826
imp 188 123
all 828
all 829
= 25 69
imp 831 89
all 832
imp 833 89
imp 819 834
all 835
all 836
= 8 127
imp 838 89
all 839
imp 840 89
= 59 17
imp 842 89
all 843
imp 844 89
imp 841 845
imp 819 846
all 847
imp 136 89
imp 848 849
imp 850 89
imp 851 89
imp 819 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
imp 819 212
all 860
* 5 5
* 5 862
s 863
= 58 864
imp 865 89
all 866
imp 867 89
imp 819 868
all 869
* 127 17
* 871 59
* 163 70
= 872 873
all 874
all 875
all 876
all 877
= 457 142
imp 879 89
all 880
imp 881 89
= 8 142
imp 883 89
all 884
imp 885 89
= 59 255
imp 887 89
all 888
imp 889 89
imp 886 890
imp 819 891
all 892
= 25 127
imp 894 89
all 895
imp 896 89
* 183 255
s 898
* 899 5
* 276 255
s 901
* 902 1
s 903
= 900 904
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 249 911
imp 897 912
imp 893 913
imp 882 914
all 915
all 916
all 917
all 918
s 70
* 5 920
+ 921 1
* 17 922
s 923
s 69
* 925 920
= 924 926
all 927
all 928
all 929
= 59 127
imp 931 89
all 932
imp 933 89
imp 219 934
imp 819 935
all 936
= 7 127
imp 938 89
all 939
imp 940 89
* 6 142
s 942
* 943 1
* 338 17
s 945
= 944 946
imp 947 89
all 948
imp 949 89
imp 941 950
all 951
imp 952 89
all 953
imp 954 89
imp 937 955
imp 815 956
all 957
all 958
s 281
+ 871 5
* 960 961
+ 17 962
* 1 961
+ 964 17
* 965 276
+ 966 5
= 963 967
all 968
all 969
all 970
all 971
* 338 1
= 973 5
imp 974 89
all 975
imp 976 89
+ 255 5
= 978 344
imp 979 89
all 980
imp 981 89
imp 982 89
imp 342 983
imp 984 89
imp 977 985
imp 351 986
all 987
all 988
all 989
all 990
all 991
= 457 127
imp 993 89
all 994
imp 995 89
= 59 142
imp 997 89
all 998
imp 999 89
imp 841 1000
imp 819 1001
all 1002
= 5 344
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 342 1008
imp 1009 89
= 184 255
imp 1011 89
all 1012
imp 1013 89
* 183 392
s 1015
= 7 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 5
= 491 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
= 127 1022
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1020 1034
imp 1035 89
imp 1029 1036
imp 1014 1037
all 1038
all 1039
imp 1040 89
imp 1010 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 841 1046
imp 1003 1047
imp 996 1048
all 1049
all 1050
all 1051
all 1052
imp 322 886
all 1054
all 1055
all 1056
all 1057
= 143 5
imp 1059 89
all 1060
imp 1061 89
* 183 142
s 1063
= 7 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 5
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1029 1077
imp 1014 1078
all 1079
all 1080
imp 1081 89
all 1082
imp 1083 89
imp 1062 1084
imp 848 1085
imp 819 1086
all 1087
all 1088
all 1089
all 1090
s 261
= 416 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 127
= 17 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
= 184 392
imp 1106 89
all 1107
imp 1108 89
* 183 491
s 1110
= 7 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 5
= 543 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 322
imp 1109 1125
all 1126
all 1127
imp 1128 89
imp 1105 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
all 1137
all 1138
all 1139
all 1140
* 183 543
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
v n9
* 1 1143
+ 1149 5
= 1148 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1147 1155
imp 1156 89
imp 1157 1029
imp 1014 1158
all 1159
all 1160
= 184 127
imp 1162 89
all 1163
imp 1164 89
= 255 1070
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1068 1170
imp 1171 89
imp 1172 1029
imp 1165 1173
imp 1161 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
imp 1109 507
all 1183
all 1184
imp 1105 89
imp 1185 1186
imp 1187 89
imp 1188 89
imp 387 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
* 127 255
s 1198
+ 1199 1
= 1200 513
imp 1201 89
all 1202
imp 1203 89
+ 518 1198
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
imp 1212 89
imp 510 1213
imp 1214 89
imp 1215 89
imp 387 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1197 1224
all 1225
all 1226
all 1227
imp 1197 89
all 1229
imp 1230 89
all 1231
all 1232
= 254 564
imp 1234 89
all 1235
imp 1236 89
+ 569 142
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 89
imp 562 1246
imp 1247 89
imp 1248 89
imp 387 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 589 119
imp 1257 1258
all 1259
all 1260
all 1261
all 1262
* 5 1148
s 1264
+ 1265 1
= 1266 398
imp 1267 89
all 1268
imp 1269 89
+ 403 1264
= 142 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 322 1278
imp 1109 1279
all 1280
all 1281
imp 1282 1186
imp 1283 89
imp 1284 89
imp 387 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
+ 543 392
= 184 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 1279
all 1299
all 1300
* 255 127
s 1302
+ 1303 1
+ 392 142
s 1305
* 1306 5
s 1307
= 1304 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 1302
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1301 1322
imp 1323 89
imp 1324 89
imp 387 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1293 1333
all 1334
all 1335
imp 1197 1336
all 1337
all 1338
all 1339
* 543 392
= 184 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 1279
all 1346
all 1347
* 392 142
s 1349
* 1350 5
s 1351
= 416 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 127
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1365 89
imp 1348 1366
imp 1367 89
imp 1368 89
imp 387 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1197 1377
all 1378
all 1379
imp 1197 1380
all 1381
all 1382
all 1383
imp 207 123
imp 706 1385
all 1386
all 1387
= 48 5
imp 1389 89
all 1390
imp 1391 89
imp 1392 206
all 1393
imp 845 119
imp 706 1395
all 1396
all 1397
= 59 51
imp 1399 89
all 1400
imp 1401 89
imp 1402 441
all 1403
= 372 5
imp 1405 89
all 1406
imp 1407 89
imp 441 89
= 1 5
imp 1409 1410
imp 845 1411
all 1412
imp 1413 89
imp 1408 1414
imp 1415 89
imp 1402 89
imp 1416 1417
all 1418
imp 845 845
imp 102 1420
all 1421
imp 1422 89
imp 92 1423
imp 1424 89
imp 1425 89
imp 102 1426
imp 1427 89
all 1428
+ 69 1
= 1430 127
imp 1431 89
imp 941 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 819 1440
all 1441
all 1442
= 17 0
= 1 127
imp 1444 1445
+ 446 5
= 1447 142
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 941 1452
imp 1453 89
imp 996 1454
imp 1455 89
imp 1446 1456
imp 1457 89
imp 1434 1458
all 1459
all 1460
all 1461
all 1462
= 5 0
= 1 17
imp 1464 1465
+ 70 5
= 1467 127
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 249 1472
imp 1473 89
imp 815 1474
imp 1475 89
imp 1466 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
all 1481
all 1482
imp 934 845
imp 1000 1484
all 1485
imp 1486 89
imp 845 1487
imp 1488 89
imp 1489 89
imp 934 1490
imp 1491 89
imp 1000 845
imp 934 1493
all 1494
imp 1495 89
imp 934 1496
imp 1497 89
imp 1498 89
imp 845 1499
imp 1500 89
imp 1492 1501
all 1502
all 1503
all 1504
= 758 127
imp 1506 89
all 1507
imp 1508 89
imp 766 621
imp 1509 1510
all 1511
all 1512
all 1513
all 1514
imp 890 845
imp 1000 1516
all 1517
imp 1518 89
imp 1000 1519
imp 1520 89
imp 1521 89
imp 934 1522
imp 1523 89
imp 934 1516
all 1525
imp 1526 89
imp 1000 1527
imp 1528 89
imp 1529 89
imp 845 1530
imp 1531 89
imp 1524 1532
imp 612 1533
all 1534
all 1535
all 1536
all 1537
imp 1444 1464
= 7 142
imp 1540 89
all 1541
imp 1542 89
+ 871 1
= 1544 142
imp 1545 89
imp 1543 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 996 1551
imp 1552 89
imp 1539 1553
imp 1554 89
imp 1434 1555
all 1556
all 1557
all 1558
all 1559
imp 1464 206
imp 815 1437
imp 1562 89
imp 1561 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
all 1568
all 1569
= 416 255
imp 1571 89
all 1572
imp 1573 89
* 142 127
+ 1575 17
= 1576 255
imp 1577 89
imp 1574 1578
imp 1579 89
= 7 255
imp 1581 89
all 1582
imp 1583 89
+ 756 1
= 1585 255
imp 1586 89
imp 1584 1587
imp 1588 89
= 127 5
= 17 1
imp 1591 89
imp 1590 1592
imp 1593 89
imp 1589 1594
imp 1580 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
imp 1458 1434
imp 1555 1603
imp 996 1604
all 1605
all 1606
all 1607
all 1608
imp 1458 1431
imp 1555 1610
all 1611
all 1612
all 1613
all 1614
+ 142 446
= 445 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1478 1623
all 1624
all 1625
all 1626
= 127 0
= 5 17
imp 1628 1629
= 184 142
imp 1631 89
all 1632
imp 1633 89
+ 758 17
= 1635 127
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 882 1642
imp 1643 89
imp 1630 1644
imp 1645 89
imp 890 1493
all 1647
imp 1648 89
imp 934 1649
imp 1650 89
imp 1651 89
imp 1000 1652
imp 1653 89
imp 1532 1654
imp 1646 1655
all 1656
all 1657
all 1658
all 1659
imp 1492 89
all 1661
imp 1662 89
imp 897 1663
all 1664
all 1665
all 1666
all 1663
all 1668
imp 706 742
imp 721 1670
all 1671
all 1672
all 1673
* 871 1
= 1675 163
imp 1676 89
all 1677
imp 1678 89
imp 706 1679
all 1680
all 1681
all 1682
imp 1444 89
imp 1679 706
imp 1684 1685
all 1686
all 1687
all 1688
= 446 255
imp 1690 89
all 1691
imp 1692 89
= 446 142
imp 1694 89
all 1695
imp 1696 89
= 59 392
imp 1698 89
all 1699
imp 1700 89
imp 890 1000
imp 1701 1702
all 1703
imp 1704 89
imp 1697 1705
imp 1706 89
imp 1707 89
imp 1693 1708
imp 1709 89
* 17 255
= 59 1711
imp 1712 89
all 1713
imp 1714 89
* 17 142
= 59 1716
imp 1717 89
all 1718
imp 1719 89
* 17 127
= 59 1721
imp 1722 89
all 1723
imp 1724 89
imp 1720 1725
imp 1715 1726
imp 1710 1727
all 1728
all 1729
all 1730
all 1731
all 1732
imp 119 706
all 1734
all 1735
imp 845 441
imp 934 1737
all 1738
= 55 17
imp 1740 89
all 1741
imp 1742 89
imp 845 1402
imp 934 1744
all 1745
imp 1746 89
imp 97 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1739 1752
all 1753
all 1754
imp 934 441
imp 845 1756
all 1757
= 59 871
imp 1759 89
all 1760
imp 1761 89
imp 1762 934
imp 934 1762
imp 1764 89
imp 1763 1765
imp 1766 89
imp 1758 1767
all 1768
all 1769
all 1770
imp 1000 441
imp 845 1772
all 1773
imp 1762 845
imp 845 1762
imp 1776 89
imp 1775 1777
imp 1778 89
imp 1774 1779
all 1780
all 1781
all 1782
imp 1416 89
imp 1410 89
imp 1785 89
imp 1409 1786
imp 1787 89
imp 1788 89
imp 845 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1784 1794
imp 1408 1795
all 1796
imp 1464 89
imp 207 1798
imp 706 1799
all 1800
all 1801
imp 249 89
imp 1408 1803
imp 1804 89
imp 1805 89
imp 845 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1784 1811
imp 1408 1812
all 1813
* 0 0
+ 1815 1
= 1816 0
imp 1817 89
all 1818
imp 1819 89
* 51 51
= 457 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 201 89
imp 1829 219
all 1830
all 1831
s 862
+ 1833 1
* 6 6
= 1834 1835
imp 1836 89
all 1837
imp 1838 89
all 1839
+ 862 1
= 1841 862
imp 1842 89
all 1843
imp 1844 89
imp 1839 89
imp 1845 1846
imp 1847 89
all 1848
= 1841 17
imp 1850 89
all 1851
imp 1852 89
= 184 1835
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1853 1858
imp 1859 89
= 1841 276
imp 1861 89
all 1862
imp 1863 89
s 276
+ 1865 1
= 1866 1835
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1860 1876
all 1877
all 1878
imp 1860 89
all 1880
imp 1881 89
all 1882
= 5 51
imp 1884 89
imp 202 1784
imp 1885 1886
imp 706 1887
all 1888
all 1889
= 372 17
imp 1891 89
all 1892
imp 1893 89
imp 201 1784
imp 1894 1895
imp 706 1896
all 1897
all 1898
= 254 127
imp 1900 89
all 1901
imp 1902 89
s 161
+ 1904 1
= 1905 163
imp 1906 89
all 1907
imp 1908 89
imp 123 1909
imp 815 1910
imp 1903 1911
all 1912
all 1913
all 1914
all 1915
= 7 862
imp 1917 89
all 1918
imp 1919 89
imp 1408 1920
all 1921
imp 1860 249
imp 1894 1923
all 1924
all 1925
all 1923
imp 1408 1927
all 1928
* 17 17
+ 1930 1
= 1931 127
imp 1932 89
all 1933
imp 1934 89
= 1841 127
imp 1936 89
all 1937
imp 1938 89
= 416 1835
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1939 1944
imp 1945 89
imp 1946 123
imp 1935 1947
all 1948
all 1949
all 1950
all 1947
imp 845 89
imp 1952 1953
imp 1408 1954
all 1955
imp 1956 89
imp 1408 1957
imp 1958 89
imp 1416 1959
imp 1959 1416
imp 1961 89
imp 1960 1962
imp 1963 89
all 1964
imp 934 89
imp 219 1966
imp 1408 1967
all 1968
imp 1409 1465
imp 934 1970
all 1971
imp 1972 89
imp 1894 1973
imp 1974 89
imp 1969 1975
imp 1857 1976
imp 1894 1977
all 1978
all 1979
= 372 371
imp 1981 89
all 1982
imp 1983 89
= 59 371
imp 1985 89
all 1986
imp 1987 89
= 1 371
imp 1409 1989
imp 1988 1990
all 1991
imp 1992 89
imp 1984 1993
imp 1994 89
imp 1416 1953
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1409 2000
all 2001
imp 934 1953
imp 1416 2003
all 2004
imp 2005 1739
all 2006
all 2007
imp 706 119
imp 1734 89
imp 2009 2010
imp 2011 89
imp 1416 2012
imp 1975 2013
all 2014
all 2015
+ 491 51
* 5 2017
s 2018
+ 2019 1
= 2020 398
imp 2021 89
all 2022
imp 2023 89
+ 403 2018
= 142 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 322 2032
imp 1109 2033
all 2034
all 2035
imp 2036 1186
imp 2037 89
imp 2038 89
imp 387 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
+ 446 51
= 5 2048
+ 17 666
= 2050 669
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2049 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2047 2063
all 2064
all 2065
imp 706 2066
all 2067
all 2068
= 758 17
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
= 604 5
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2079 89
imp 2049 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2047 2085
imp 2074 2086
imp 1509 2087
all 2088
all 2089
all 2090
all 2091
= 668 17
imp 2093 89
all 2094
imp 2095 89
= 668 127
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
= 184 543
imp 2102 89
all 2103
imp 2104 89
imp 2105 1279
all 2106
all 2107
+ 142 51
s 2109
+ 2110 1
* 486 5
s 2112
= 2111 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 2109
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2108 2127
imp 2128 89
imp 2129 89
imp 387 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
* 543 491
= 184 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 1279
all 2144
all 2145
* 392 255
s 2147
* 2148 5
s 2149
= 416 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 127
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2146 2164
imp 2165 89
imp 2166 89
imp 387 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
+ 70 51
= 5 2176
* 491 1
= 2178 5
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2175 2189
imp 2138 2190
imp 2101 2191
imp 2096 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
= 758 5
imp 2200 89
all 2201
imp 2202 89
imp 2203 1509
imp 1197 2204
all 2205
all 2206
imp 1975 2207
all 2208
all 2209
= 372 142
imp 2211 89
all 2212
imp 2213 89
= 1 142
imp 1409 2215
imp 890 2216
all 2217
imp 2218 89
imp 2214 2219
imp 2220 89
imp 2203 89
imp 1257 1739
imp 2222 2223
imp 2221 2224
all 2225
all 2226
all 2227
all 2228
= 372 255
imp 2230 89
all 2231
imp 2232 89
= 1 255
imp 1409 2234
imp 1701 2235
all 2236
imp 2237 89
imp 2233 2238
imp 2239 89
+ 256 1
= 2241 2113
imp 2242 89
all 2243
imp 2244 89
+ 2118 255
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 2108 2254
imp 2255 89
imp 2256 89
imp 387 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 725 721
imp 726 89
imp 2266 2267
imp 2268 89
imp 2265 2269
imp 2079 2270
imp 2240 2271
all 2272
all 2273
all 2274
all 2275
all 2276
+ 127 51
+ 758 51
= 2278 2279
* 1148 1
= 2281 5
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
imp 2289 89
all 2290
v n10
* 2292 1148
= 184 2293
imp 2294 89
all 2295
imp 2296 89
v n11
* 5 2298
s 2299
+ 2300 1
= 2301 398
imp 2302 89
all 2303
imp 2304 89
+ 403 2299
= 142 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 322 2313
imp 2297 2314
all 2315
all 2316
+ 255 51
s 2318
+ 2319 1
s 2139
* 2321 5
s 2322
= 2320 2323
imp 2324 89
all 2325
imp 2326 89
* 1 2323
+ 2328 2318
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
imp 2336 89
imp 2317 2337
imp 2338 89
imp 2339 89
imp 387 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 184 2292
imp 2349 89
all 2350
imp 2351 89
imp 2352 2314
all 2353
all 2354
+ 392 51
s 2356
+ 2357 1
s 543
* 2359 5
s 2360
= 2358 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 2356
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2374 89
imp 2355 2375
imp 2376 89
imp 2377 89
imp 387 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
* 543 1
= 2387 255
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
= 2387 142
imp 2393 89
all 2394
imp 2395 89
= 2281 255
imp 2397 89
all 2398
imp 2399 89
= 2281 392
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
= 184 2298
imp 2406 89
all 2407
imp 2408 89
v n12
* 5 2410
s 2411
+ 2412 1
= 2413 398
imp 2414 89
all 2415
imp 2416 89
+ 403 2411
= 142 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 322 2425
imp 2409 2426
all 2427
all 2428
s 2017
+ 2430 1
s 1148
* 2432 5
s 2433
= 2431 2434
imp 2435 89
all 2436
imp 2437 89
* 1 2434
+ 2439 2017
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2438 2445
imp 2446 89
imp 2447 89
imp 2429 2448
imp 2449 89
imp 2450 89
imp 387 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
* 2298 2292
= 184 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 2426
all 2465
all 2466
* 1148 543
s 2468
* 2469 5
s 2470
= 416 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 127
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 89
imp 2467 2485
imp 2486 89
imp 2487 89
imp 387 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
+ 604 51
= 5 2497
* 2292 1
= 2499 5
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2496 2510
imp 2459 2511
imp 2405 2512
imp 2400 2513
+ 17 51
= 2499 17
imp 2516 89
all 2517
imp 2518 89
= 2499 491
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
= 184 2410
imp 2525 89
all 2526
imp 2527 89
v n13
* 5 2529
s 2530
+ 2531 1
= 2532 398
imp 2533 89
all 2534
imp 2535 89
+ 403 2530
= 142 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 322 2544
imp 2528 2545
all 2546
all 2547
s 2292
* 2549 5
s 2550
= 2111 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 2109
= 17 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
imp 2564 89
imp 2548 2565
imp 2566 89
imp 2567 89
imp 387 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
* 2410 2298
= 184 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 2545
all 2582
all 2583
s 2293
* 2585 5
s 2586
= 416 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2584 2601
imp 2602 89
imp 2603 89
imp 387 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
* 2298 1
= 2613 5
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2618 89
imp 2177 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2612 2624
imp 2576 2625
imp 2524 2626
imp 2519 2627
all 2628
= 2613 17
imp 2630 89
all 2631
imp 2632 89
= 2613 127
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
= 184 2529
imp 2639 89
all 2640
imp 2641 89
v n14
* 5 2643
s 2644
+ 2645 1
= 2646 398
imp 2647 89
all 2648
imp 2649 89
+ 403 2644
= 142 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 322 2658
imp 2642 2659
all 2660
all 2661
s 2298
* 2663 5
s 2664
= 2111 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 2109
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 387 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
* 2529 491
= 184 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 2659
all 2696
all 2697
* 2298 255
s 2699
* 2700 5
s 2701
= 416 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 127
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 89
imp 2698 2716
imp 2717 89
imp 2718 89
imp 387 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
* 2410 1
= 2728 5
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2733 89
imp 2177 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2727 2739
imp 2690 2740
imp 2638 2741
imp 2633 2742
all 2743
all 2744
= 2728 17
imp 2746 89
all 2747
imp 2748 89
= 2728 127
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
v n15
* 5 2755
s 2756
+ 2757 1
= 2758 398
imp 2759 89
all 2760
imp 2761 89
+ 403 2756
= 142 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 322 2770
imp 2105 2771
all 2772
all 2773
imp 2774 2127
imp 2775 89
imp 2776 89
imp 387 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2143 2771
all 2786
all 2787
imp 2788 2164
imp 2789 89
imp 2790 89
imp 387 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
* 2529 1
= 2800 5
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2805 89
imp 2177 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2799 2811
imp 2785 2812
imp 2754 2813
imp 2749 2814
all 2815
all 2816
all 2817
= 2800 17
imp 2819 89
all 2820
imp 2821 89
= 2800 127
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
* 2643 1
= 2828 5
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2833 89
imp 2177 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2175 2839
imp 2138 2840
imp 2827 2841
imp 2822 2842
all 2843
all 2844
all 2845
all 2846
hyp
spec 2198 491 2848
spec 2847 392 2849
spec 2818 255 2850
spec 2745 142 2851
spec 2629 127 2852
spec 2514 2515 2853
mp 2396 2854 2848
mp 2392 2855 2848
mp 2386 2856 2848
mp 2348 2857 2848
= 70 142
imp 2859 89
all 2860
imp 2861 89
= 70 255
imp 2863 89
all 2864
imp 2865 89
imp 2862 2866
imp 2866 2862
imp 2868 89
imp 2867 2869
imp 2870 89
= 446 392
imp 2872 89
all 2873
imp 2874 89
imp 742 2875
imp 2875 742
imp 2877 89
imp 2876 2878
imp 2879 89
+ 51 127
+ 51 758
= 2881 2882
+ 1 142
+ 1 602
= 2884 2885
= 142 602
imp 2886 2887
+ 1 255
= 2889 13
= 255 5
imp 2890 2891
all 2892
spec 46 127 2848
spec 2893 758 2894
spec 2888 51 2895
+ 51 142
= 2897 1
= 2109 1
+ 602 51
= 2900 1
* 1 142
+ 51 2902
+ 51 602
= 1 2904
= 2904 457
* 1 255
= 604 2907
spec 66 142 2848
spec 2908 1 2909
refl 2882
law 2911
subst 2906 758 2902 2910 2912
subst 2905 2882 2903 2913 2912
+ 2902 51
+ 780 1
+ 1 780
= 2916 2917
spec 15 2902 2848
spec 2918 51 2919
+ 1 51
= 2900 2921
refl 2279
law 2923
subst 2922 758 2902 2910 2924
subst 2901 2915 2903 2920 2925
subst 2901 2903 2882 2914 2926
subst 2899 2279 2882 2927 2848
= 1 2109
= 143 2884
spec 15 127 2848
spec 2930 51 2931
refl 2278
law 2933
subst 2929 2278 2881 2932 2934
subst 2898 2278 2882 2928 2935
mp 2883 2896 2936
refl 127
law 2938
subst 2215 127 758 2937 2939
imp 542 2545
all 2941
all 2942
imp 2943 1246
imp 2944 89
imp 2945 89
imp 387 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
= 372 1148
imp 2955 89
all 2956
imp 2957 89
= 59 2292
imp 2959 89
all 2960
imp 2961 89
= 1 1148
imp 1409 2963
imp 2962 2964
all 2965
imp 2966 89
imp 2958 2967
imp 2968 89
= 372 2292
imp 2970 89
all 2971
imp 2972 89
= 59 2298
imp 2974 89
all 2975
imp 2976 89
= 1 2292
imp 1409 2978
imp 2977 2979
all 2980
imp 2981 89
imp 2973 2982
imp 2983 89
imp 2105 2659
all 2985
all 2986
imp 2987 2254
imp 2988 89
imp 2989 89
imp 387 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
= 446 666
imp 2999 89
all 3000
imp 3001 89
imp 3002 2875
imp 2875 3002
imp 3004 89
imp 3003 3005
imp 3006 89
imp 2998 3007
imp 2504 3008
imp 2984 3009
= 372 2298
imp 3011 89
all 3012
imp 3013 89
= 59 2410
imp 3015 89
all 3016
imp 3017 89
= 1 2298
imp 1409 3019
imp 3018 3020
all 3021
imp 3022 89
imp 3014 3023
imp 3024 89
= 184 1148
imp 3026 89
all 3027
imp 3028 89
imp 3029 2771
all 3030
all 3031
+ 486 1
s 491
* 3034 5
s 3035
= 3033 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 392
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
imp 3049 89
imp 3032 3050
imp 3051 89
imp 3052 89
imp 387 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 758 69
imp 3062 89
all 3063
imp 3064 89
imp 3065 2073
imp 2073 3065
imp 3067 89
imp 3066 3068
imp 3069 89
imp 3061 3070
imp 2618 3071
imp 3025 3072
all 3073
= 372 2410
imp 3075 89
all 3076
imp 3077 89
= 59 2529
imp 3079 89
all 3080
imp 3081 89
= 1 2410
imp 1409 3083
imp 3082 3084
all 3085
imp 3086 89
imp 3078 3087
imp 3088 89
v n16
* 5 3090
s 3091
+ 3092 1
= 3093 398
imp 3094 89
all 3095
imp 3096 89
+ 403 3091
= 142 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 322 3105
imp 2352 3106
all 3107
all 3108
= 2241 2361
imp 3110 89
all 3111
imp 3112 89
+ 2366 255
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 3109 3122
imp 3123 89
imp 3124 89
imp 387 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 2269
imp 2733 3134
imp 3089 3135
all 3136
all 3137
= 372 2529
imp 3139 89
all 3140
imp 3141 89
= 59 2643
imp 3143 89
all 3144
imp 3145 89
= 1 2529
imp 1409 3147
imp 3146 3148
all 3149
imp 3150 89
imp 3142 3151
imp 3152 89
v n17
* 5 3154
s 3155
+ 3156 1
= 3157 398
imp 3158 89
all 3159
imp 3160 89
+ 403 3155
= 142 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 322 3169
imp 2105 3170
all 3171
all 3172
imp 3173 2254
imp 3174 89
imp 3175 89
imp 387 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 2269
imp 2805 3185
imp 3153 3186
all 3187
all 3188
all 3189
spec 2276 543 2848
spec 3190 17 3191
spec 3138 5 3192
spec 3074 142 3193
spec 3010 1 3194
mp 2969 3195 2848
mp 2286 3196 2848
mp 2954 3197 2848
subst 2880 758 127 2940 3198
intro 3199
mp 2286 2848 2848
intro 3201
intro 3202
mp 2288 2848 3203
intro 3204
dne 3205
mp 2286 3200 3206
intro 3207
mp 2280 2848 2848
intro 3209
intro 3210
mp 2288 2848 3211
intro 3212
dne 3213
mp 2280 3208 3214
intro 3215
mp 2289 3216 2848
mp 2871 2848 3217
intro 3218
gen 3219
mp 2291 2858 3220
intro 3221
dne 3222
intro 3223
intro 3224
intro 3225
intro 3226
intro 3227
intro 3228
gen 3229
gen 3230
gen 3231
gen 3232
gen 3233
gen 3234
gen 3235
gen 3236
intro 3237
imp 1000 1737
all 3239
= 59 161
imp 3241 89
all 3242
imp 3243 89
imp 3244 1000
imp 1000 3244
imp 3246 89
imp 3245 3247
imp 3248 89
imp 1758 3249
all 3250
spec 1770 5 2848
spec 3251 1 3252
spec 1768 17 3253
= 372 392
imp 3255 89
all 3256
imp 3257 89
= 59 491
imp 3259 89
all 3260
imp 3261 89
= 1 392
imp 1409 3263
imp 3262 3264
all 3265
imp 3266 89
imp 3258 3267
imp 3268 89
= 668 5
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
* 5 2292
s 3275
+ 3276 1
= 3277 398
imp 3278 89
all 3279
imp 3280 89
+ 403 3275
= 142 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3281 3287
imp 3288 89
imp 322 3289
imp 3029 3290
all 3291
all 3292
imp 3293 3050
imp 3294 89
imp 3295 89
imp 387 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 890 1737
all 3305
imp 3304 3306
imp 3274 3307
imp 3269 3308
= 372 491
imp 3310 89
all 3311
imp 3312 89
= 59 543
imp 3314 89
all 3315
imp 3316 89
= 1 491
imp 1409 3318
imp 3317 3319
all 3320
imp 3321 89
imp 3313 3322
imp 3323 89
= 254 2361
imp 3325 89
all 3326
imp 3327 89
+ 2366 142
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3336 89
imp 2355 3337
imp 3338 89
imp 3339 89
imp 387 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 1739
imp 2183 3349
imp 3324 3350
all 3351
= 372 543
imp 3353 89
all 3354
imp 3355 89
= 59 1148
imp 3357 89
all 3358
imp 3359 89
= 1 543
imp 1409 3361
imp 3360 3362
all 3363
imp 3364 89
imp 3356 3365
imp 3366 89
= 2387 5
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 542 2426
all 3373
all 3374
imp 3375 1246
imp 3376 89
imp 3377 89
imp 387 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 1739
imp 3372 3387
imp 3367 3388
all 3389
all 3390
spec 2228 142 2848
spec 3391 127 3392
spec 3352 17 3393
spec 3309 1 3394
mp 2240 3395 2848
mp 2079 3396 2848
mp 2265 3397 2848
mp 3240 3254 3398
intro 3399
intro 3400
intro 3401
gen 3402
gen 3403
gen 3404
gen 3405
gen 3406
mp 2277 3238 3407
intro 3408
imp 1000 1953
imp 1416 3410
all 3411
imp 3412 3240
spec 2007 5 2848
spec 3413 1 3414
= 604 17
imp 3416 89
all 3417
imp 3418 89
imp 890 2215
imp 2215 890
imp 3421 89
imp 3420 3422
spec 2015 1 2848
spec 2014 142 3424
mp 1416 3425 2848
mp 2240 3426 2848
mp 3420 2848 2848
intro 3428
intro 3429
mp 3423 3427 3430
intro 3431
dne 3432
= 416 3036
imp 3434 89
all 3435
imp 3436 89
+ 3041 127
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 3293 3446
imp 3447 89
imp 3448 89
imp 387 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 70 392
imp 3458 89
all 3459
imp 3460 89
imp 706 3461
imp 3457 3462
imp 1109 2314
all 3464
all 3465
imp 3466 1186
imp 3467 89
imp 3468 89
imp 387 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
= 446 491
imp 3478 89
all 3479
imp 3480 89
imp 742 3481
imp 3477 3482
all 3483
spec 2209 1 2848
spec 2208 142 3485
mp 1416 3486 2848
spec 3484 127 3487
spec 3463 17 3488
mp 2265 3489 2848
mp 934 3490 2848
mp 890 3433 3491
subst 934 1 142 3492 2848
mp 3419 2848 3493
intro 3494
intro 3495
intro 3496
gen 3497
mp 2005 3415 3498
intro 3499
intro 3500
intro 3501
gen 3502
gen 3503
gen 3504
gen 3505
mp 2229 3409 3506
intro 3507
imp 538 2204
all 3509
imp 2206 3510
all 3511
imp 742 721
imp 440 3513
all 3514
ind 2206
= 446 51
imp 3517 89
all 3518
imp 3519 89
= 372 127
imp 3521 89
all 3522
imp 3523 89
imp 1409 1445
imp 1000 3525
all 3526
imp 3527 89
imp 3524 3528
imp 3529 89
spec 1418 17 2848
mp 3530 3531 2848
imp 391 507
all 3533
all 3534
imp 3535 429
imp 3536 89
imp 3537 89
imp 387 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 441
spec 443 5 2848
spec 3547 1 3548
mp 440 3549 2848
subst 2203 1 51 3550 2848
mp 3520 3532 3551
intro 3552
dne 3553
intro 3554
intro 3555
gen 3556
mp 3515 3516 3557
= 184 3034
imp 3559 89
all 3560
imp 3561 89
imp 3562 559
all 3563
all 3564
s 256
* 3566 5
s 3567
= 416 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 127
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
imp 3565 3582
imp 3583 89
imp 3584 89
imp 387 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 416 2113
imp 3594 89
all 3595
imp 3596 89
+ 2118 127
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 2108 3606
imp 3607 89
imp 3608 89
imp 387 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
= 5 2902
imp 3618 89
imp 3617 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3593 3624
imp 490 1279
all 3626
all 3627
imp 3628 527
imp 3629 89
imp 3630 89
imp 387 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 542 3290
all 3640
all 3641
imp 3642 578
imp 3643 89
imp 3644 89
imp 387 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
= 5 2907
imp 3654 89
imp 3653 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3639 3660
all 3661
spec 600 17 2848
spec 3662 5 3663
spec 3625 1 3664
mp 538 3665 2848
= 604 142
imp 3667 89
all 3668
imp 3669 89
* 5 142
= 604 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 3670
imp 3670 3675
imp 3677 89
imp 3676 3678
imp 1701 1737
all 3680
imp 1715 890
imp 890 1715
imp 3683 89
imp 3682 3684
imp 3685 89
imp 1758 3686
spec 1782 1 2848
spec 1781 127 3688
spec 3687 142 3689
mp 3266 2848 2848
intro 3691
intro 3692
mp 3268 2848 3693
intro 3694
dne 3695
spec 3265 1 3696
mp 1701 3697 2848
mp 1409 3698 2848
subst 934 1 255 3699 2848
mp 2096 2848 3700
intro 3701
dne 3702
intro 3703
intro 3704
gen 3705
mp 3681 3690 3706
mp 3676 2848 2848
intro 3708
intro 3709
mp 3679 3707 3710
intro 3711
dne 3712
mp 3675 3713 2848
mp 3670 2848 3714
intro 3715
= 668 255
imp 3717 89
all 3718
imp 3719 89
imp 3273 3720
imp 3617 3721
spec 3722 1 2848
mp 589 3723 2848
mp 2078 3724 2848
mp 3670 2848 3725
intro 3726
mp 2079 3716 3727
intro 3728
dne 3729
intro 3730
subst 3273 5 590 2848 2848
mp 3675 3731 3732
intro 3733
mp 591 2848 2848
intro 3735
intro 3736
mp 593 2848 3737
intro 3738
dne 3739
mp 591 3734 3740
intro 3741
mp 589 2848 2848
intro 3743
intro 3744
mp 593 2848 3745
intro 3746
dne 3747
mp 589 3742 3748
intro 3749
mp 594 3750 2848
mp 3670 2848 3751
intro 3752
gen 3753
mp 596 3666 3754
intro 3755
dne 3756
intro 3757
intro 3758
gen 3759
intro 3760
gen 3761
mp 3512 3558 3762
intro 3763
gen 3764
gen 3765
mp 2210 3508 3766
intro 3767
imp 2105 2033
all 3769
all 3770
imp 3771 3606
imp 3772 89
imp 3773 89
imp 387 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
+ 543 51
* 5 3785
s 3786
+ 3787 1
= 3788 398
imp 3789 89
all 3790
imp 3791 89
+ 403 3786
= 142 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3792 3798
imp 3799 89
imp 322 3800
imp 1109 3801
all 3802
all 3803
imp 3804 1186
imp 3805 89
imp 3806 89
imp 387 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
+ 5 51
spec 1232 3819 2848
spec 3818 17 3820
= 17 2048
imp 3372 89
imp 3822 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 2049 3823
imp 3829 89
imp 3830 89
all 3831
= 2178 142
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
= 2178 127
imp 3838 89
all 3839
imp 3840 89
imp 3029 3801
all 3842
all 3843
imp 3844 3446
imp 3845 89
imp 3846 89
imp 387 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
= 5 2279
imp 3856 2287
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3855 3861
imp 2392 3862
imp 2396 3863
= 2281 17
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
+ 1148 51
* 5 3870
s 3871
+ 3872 1
= 3873 398
imp 3874 89
all 3875
imp 3876 89
+ 403 3871
= 142 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 322 3885
imp 1109 3886
all 3887
all 3888
imp 3889 1186
imp 3890 89
imp 3891 89
imp 387 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 2510
imp 3869 3901
imp 2400 3902
all 3903
= 2499 127
imp 3905 89
all 3906
imp 3907 89
imp 2519 89
imp 2049 2619
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 2047 3914
imp 3909 3915
imp 3908 3916
all 3917
all 3918
spec 2091 392 2848
spec 3919 17 3920
spec 3904 127 3921
spec 3864 1 3922
mp 3841 3923 2848
mp 3837 3924 2848
mp 3782 3925 2848
= 127 2279
imp 3927 2287
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
spec 3930 1 2848
= 127 1
= 254 2323
imp 3935 89
all 3936
imp 3937 89
+ 2328 142
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 2317 3947
imp 3948 89
imp 3949 89
imp 387 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 2241 2323
imp 3959 89
all 3960
imp 3961 89
+ 2328 255
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
imp 2317 3971
imp 3972 89
imp 3973 89
imp 387 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
= 3033 2471
imp 3983 89
all 3984
imp 3985 89
+ 2476 392
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
imp 3994 89
imp 2467 3995
imp 3996 89
imp 3997 89
imp 387 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 2496 3934
imp 4006 4007
= 254 2587
imp 4009 89
all 4010
imp 4011 89
+ 2592 142
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 4020 89
imp 2584 4021
imp 4022 89
imp 4023 89
imp 387 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 2612 119
imp 4032 4033
all 4034
imp 542 2659
all 4036
all 4037
imp 4038 1246
imp 4039 89
imp 4040 89
imp 387 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4038 578
imp 4050 89
imp 4051 89
imp 387 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 119
imp 4049 4061
all 4062
all 4063
* 255 142
spec 1262 392 2848
spec 4064 4065 4066
spec 4035 17 4067
spec 4008 5 4068
mp 3982 4069 2848
= 254 3036
imp 4071 89
all 4072
imp 4073 89
+ 3041 142
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 4082 89
imp 3844 4083
imp 4084 89
imp 4085 89
imp 387 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 2352 3886
all 4095
all 4096
= 416 2361
imp 4098 89
all 4099
imp 4100 89
+ 2366 127
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 89
imp 4097 4110
imp 4111 89
imp 4112 89
imp 387 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 2496
+ 2292 51
* 5 4123
s 4124
+ 4125 1
= 4126 398
imp 4127 89
all 4128
imp 4129 89
+ 403 4124
= 142 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4130 4136
imp 4137 89
imp 322 4138
imp 1109 4139
all 4140
all 4141
imp 4142 1186
imp 4143 89
imp 4144 89
imp 387 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
* 2410 392
= 184 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 2545
all 4159
all 4160
* 2292 142
s 4162
* 4163 5
s 4164
= 416 4165
imp 4166 89
all 4167
imp 4168 89
* 1 4165
+ 4170 127
= 17 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
imp 4178 89
imp 4161 4179
imp 4180 89
imp 4181 89
imp 387 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4153 4190
all 4191
= 416 2434
imp 4193 89
all 4194
imp 4195 89
+ 2439 127
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 2429 4205
imp 4206 89
imp 4207 89
imp 387 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
* 2529 392
= 184 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 2659
all 4222
all 4223
* 2298 142
s 4225
* 4226 5
s 4227
= 416 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 127
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
imp 4241 89
imp 4224 4242
imp 4243 89
imp 4244 89
imp 387 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 1197 4253
all 4254
all 4255
imp 4216 4256
imp 1109 2545
all 4258
all 4259
imp 4260 1186
imp 4261 89
imp 4262 89
imp 387 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 1345 2771
all 4272
all 4273
imp 4274 1366
imp 4275 89
imp 4276 89
imp 387 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 1197 4285
all 4286
all 4287
imp 4271 4288
all 4289
spec 1383 392 2848
spec 4290 255 4291
spec 4257 2278 4292
mp 2386 4293 2848
spec 4192 142 4294
spec 4122 5 4295
mp 4094 4296 2848
mp 3958 4070 4297
subst 3934 5 2048 2848 4298
mp 3822 2848 4299
mp 3372 4300 2848
intro 4301
mp 3825 3933 4302
intro 4303
intro 4304
mp 3372 2848 2848
intro 4306
intro 4307
mp 3829 2848 4308
intro 4309
dne 4310
mp 3372 4305 4311
intro 4312
mp 2049 2848 2848
intro 4314
intro 4315
mp 3829 2848 4316
intro 4317
dne 4318
mp 2049 4313 4319
intro 4320
mp 3830 4321 2848
mp 3932 2848 4322
intro 4323
gen 4324
mp 3832 3926 4325
intro 4326
dne 4327
mp 3828 2848 4328
intro 4329
gen 4330
mp 3784 3821 4331
intro 4332
dne 4333
intro 4334
intro 4335
intro 4336
intro 4337
gen 4338
gen 4339
gen 4340
gen 4341
gen 4342
gen 4343
mp 2199 3768 4344
intro 4345
imp 542 3801
all 4347
all 4348
imp 4349 578
imp 4350 89
imp 4351 89
imp 387 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
* 491 5
+ 17 4361
+ 255 2178
= 4362 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 3856 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4360 4376
* 543 5
+ 17 4378
+ 142 2387
= 4379 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 2498 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 3900 4393
all 4394
* 1148 5
+ 17 4396
+ 142 2281
= 4397 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 2049 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 2047 4411
all 4412
all 4413
imp 2078 4414
spec 2068 127 2848
spec 4415 17 4416
mp 1509 4417 2848
spec 4395 5 4418
spec 4377 1 4419
mp 2047 4420 2848
= 17 2279
imp 3274 89
imp 4422 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
spec 4426 1 2848
= 604 127
imp 4430 89
all 4431
imp 4432 89
+ 142 666
+ 0 668
= 4434 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
+ 0 2178
= 4362 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 3273
spec 754 142 2848
spec 4451 17 4452
= 2050 4435
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
= 4434 678
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
+ 255 4361
+ 127 2178
= 4468 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
+ 127 4361
+ 17 2178
= 4477 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
= 4468 4478
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4485 4492
imp 4476 4493
+ 392 4378
+ 127 2387
= 4495 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
+ 127 4378
+ 17 2387
= 4504 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
= 4495 4505
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4512 4519
imp 4503 4520
all 4521
+ 142 4396
+ 127 2281
= 4523 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
+ 127 4396
+ 17 2281
= 4532 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
= 4523 4533
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4540 4547
imp 4531 4548
all 4549
all 4550
spec 633 142 2848
spec 4551 17 4552
spec 4522 1 4553
spec 4494 0 4554
= 4362 4469
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4485 4562
= 4379 4496
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4512 4570
all 4571
spec 778 142 2848
spec 4572 1 4573
spec 4563 17 4574
mp 2057 4575 2848
mp 4467 4555 4576
imp 3273 4450
spec 716 142 2848
spec 4578 1 4579
mp 2078 4580 2848
mp 4460 4577 4581
mp 4442 4453 4582
mp 4433 2848 4583
intro 4584
mp 2079 4314 4585
intro 4586
mp 2082 4429 4587
intro 4588
intro 4589
mp 2057 2848 2848
intro 4591
intro 4592
mp 2059 2848 4593
intro 4594
dne 4595
mp 2057 4590 4596
intro 4597
mp 2059 2848 4316
intro 4599
dne 4600
mp 2049 4598 4601
intro 4602
mp 2060 4603 2848
mp 4428 2848 4604
intro 4605
gen 4606
mp 2062 4421 4607
intro 4608
dne 4609
intro 4610
intro 4611
intro 4612
gen 4613
gen 4614
gen 4615
gen 4616
mp 2092 4346 4617
intro 4618
imp 490 2033
all 4620
all 4621
imp 4622 527
imp 4623 89
imp 4624 89
imp 387 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
+ 253 668
= 2050 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 2049 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4633 4647
all 4648
imp 2065 4649
all 4650
* 5 2356
s 4652
+ 4653 1
= 4654 398
imp 4655 89
all 4656
imp 4657 89
+ 403 4652
= 142 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 322 4666
imp 391 4667
all 4668
all 4669
imp 4670 429
imp 4671 89
imp 4672 89
imp 387 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
+ 17 602
+ 0 604
= 4682 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 2177 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4681 4696
all 4697
ind 2065
* 5 0
+ 4700 51
= 1 4701
+ 0 756
+ 0 758
= 4703 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4702 4712
imp 4713 89
spec 4694 0 2848
* 17 0
+ 4716 51
= 1 4717
= 4717 1
+ 0 51
spec 3 51 2848
= 4717 2921
mul0 5
law 4723
refl 4701
law 4725
subst 4722 4700 0 4724 4726
subst 4719 4720 51 4721 4727
subst 4718 4701 51 4728 4726
imp 391 2033
all 4730
all 4731
imp 4732 429
imp 4733 89
imp 4734 89
imp 387 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 441
spec 443 3819 2848
spec 4744 1 4745
mp 4681 4746 2848
subst 119 51 4701 4729 4747
mp 4702 2848 4748
= 4682 614
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
spec 455 17 2848
spec 4756 0 4757
mp 4711 4749 4758
intro 4759
mp 4714 4715 4760
intro 4761
intro 4762
gen 4763
mp 4698 4699 4764
* 1 2278
= 5 4766
imp 4767 89
imp 4360 4768
imp 4769 89
imp 4770 89
all 4771
imp 3562 3801
all 4773
all 4774
imp 4775 3582
imp 4776 89
imp 4777 89
imp 387 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 2105 3886
all 4787
all 4788
imp 4789 3606
imp 4790 89
imp 4791 89
imp 387 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
* 1 2109
= 5 4801
imp 4802 89
imp 4800 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4786 4808
imp 490 3886
all 4810
all 4811
imp 4812 527
imp 4813 89
imp 4814 89
imp 387 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 542 4139
all 4824
all 4825
imp 4826 578
imp 4827 89
imp 4828 89
imp 387 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
* 1 2318
= 5 4838
imp 4839 89
imp 4837 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4823 4845
all 4846
spec 600 2515 2848
spec 4847 5 4848
spec 4809 1 4849
mp 4633 4850 2848
+ 256 2178
= 4362 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4422 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
+ 392 2387
= 4379 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 2498 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4800 4879
spec 4880 1 2848
mp 4360 4881 2848
= 127 2497
+ 486 2387
= 4379 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4883 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
* 142 13
+ 4898 51
= 17 4899
+ 652 4361
= 4901 4852
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4900 4909
imp 4910 89
spec 4895 13 2848
* 5 2109
* 17 2318
= 4914 1
+ 756 5
* 255 17
+ 4917 17
= 4918 1
+ 756 2279
+ 4917 2900
= 4921 1
+ 2902 3671
+ 51 4923
+ 5 17
* 255 4925
+ 4926 51
= 1 4927
= 4927 1
+ 4923 51
+ 780 1711
+ 4931 51
= 4932 1
+ 51 3671
+ 2902 4934
+ 780 457
+ 51 2916
= 4936 4937
* 17 392
+ 4939 8
+ 4939 1
+ 5 4941
= 4940 4942
all 4943
spec 34 2902 2848
spec 4944 51 4945
spec 4938 3671 4946
+ 3671 51
+ 2902 4948
+ 1711 51
+ 780 4950
= 4951 2916
+ 1711 1
+ 1 1711
= 4953 4954
spec 15 3671 2848
spec 4955 51 4956
refl 4949
law 4958
subst 4952 4948 4934 4957 4959
+ 4931 1
+ 780 4953
= 4961 4962
+ 4939 5
+ 4964 1
= 4965 4940
all 4966
spec 23 2902 2848
spec 4967 3671 4968
spec 4963 51 4969
subst 4933 4949 4935 4960 4970
subst 4933 4935 4924 4947 4971
= 4927 2921
= 4926 1
+ 758 756
+ 602 4917
= 4976 1
+ 2902 756
+ 780 4917
= 4979 2916
spec 2908 5 2909
refl 4978
law 4982
subst 4980 756 3671 4981 4983
+ 1 4917
= 4976 4985
refl 4975
law 4987
subst 4986 758 2902 2910 4988
subst 4977 4978 4923 4984 4989
* 255 8
+ 602 604
= 4991 4992
* 392 8
+ 666 668
= 4994 4995
all 4996
spec 74 142 2848
spec 4997 1 4998
spec 4993 5 4999
subst 4974 4975 4923 4990 5000
refl 4899
law 5002
subst 4973 4898 4923 5001 5003
subst 4929 4930 4924 4972 5004
subst 4928 4899 4924 5005 5003
+ 3671 2903
+ 51 780
+ 1711 5008
= 5009 1
+ 3671 2902
+ 51 5011
+ 1711 780
+ 51 5013
= 5014 457
spec 4955 2902 4956
refl 5012
law 5017
subst 5015 5011 4923 5016 5018
+ 1711 457
+ 51 4953
= 5020 5021
* 127 392
+ 5023 8
+ 5023 1
+ 5 5025
= 5024 5026
all 5027
spec 34 3671 2848
spec 5028 51 5029
spec 5022 2902 5030
subst 5010 5012 4924 5019 5031
+ 3671 2279
+ 1711 2900
= 5034 4953
refl 5033
law 5036
subst 5035 2279 2903 2926 5037
+ 1 2900
= 4921 5039
refl 4920
law 5041
subst 5040 756 3671 4981 5042
subst 4922 5033 5007 5038 5043
subst 4922 5007 4924 5032 5044
subst 4922 4924 4899 5006 5045
+ 4917 1
= 4918 5047
refl 4916
law 5049
subst 5048 5 2279 2848 5050
subst 4919 4920 4899 5046 5051
+ 5 3671
= 1 4918
+ 3671 5
spec 4955 5 4956
= 4918 42
subst 5057 756 3671 4981 5050
subst 4919 5055 5053 5056 5058
subst 5054 4916 5053 5059 5050
* 5 2897
+ 51 255
* 17 5062
= 5063 1
* 5 51
+ 5065 3671
* 17 51
+ 5067 1711
= 5068 4954
spec 53 5 2848
refl 5066
law 5071
subst 5069 5065 5 5070 5072
* 17 457
+ 5067 70
= 5074 5075
* 127 8
+ 163 446
= 5077 5078
all 5079
spec 74 5 2848
spec 5080 51 5081
spec 5076 142 5082
subst 5064 5066 5053 5073 5083
= 4914 70
+ 255 1
= 5086 2889
spec 15 142 2848
spec 5087 51 5088
refl 4913
law 5090
subst 5085 2109 2897 5089 5091
subst 4915 5061 5053 5084 5092
subst 4915 5053 4916 5060 5093
subst 4915 4916 4899 5052 5094
subst 3934 4913 4899 5095 2848
mp 4900 2848 5096
+ 127 142
+ 5098 4378
= 5099 4505
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
= 1 253
= 253 1
+ 127 0
s 5109
+ 142 0
s 5111
= 5112 208
add0 127
law 5114
refl 5110
law 5116
subst 5113 5109 127 5115 5117
addS 127 0
law 5119
subst 2899 5110 276 5118 5120
subst 2929 2278 276 5121 2934
subst 5108 2278 2881 2932 5122
refl 276
law 5124
subst 5107 276 2881 5123 5125
subst 2899 2881 276 5126 2932
+ 2356 2387
= 4379 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
refl 13
law 5136
+ 51 2178
= 4477 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
= 4504 4866
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
+ 142 4378
= 5153 4505
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
+ 392 17
+ 5161 2387
= 5099 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5160 5169
imp 5152 5170
+ 491 2281
= 4523 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
+ 142 127
+ 5180 4396
+ 491 17
+ 5182 2281
= 5181 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 4540 5190
imp 5179 5191
all 5192
* 2292 5
+ 255 5194
+ 142 2499
= 5195 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
+ 127 5194
+ 17 2499
= 5204 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
+ 686 5194
+ 148 2499
= 5213 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5212 5221
imp 5203 5222
all 5223
all 5224
* 2298 5
+ 255 5226
+ 142 2613
= 5227 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
+ 127 5226
+ 17 2613
= 5236 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
+ 686 5226
+ 148 2613
= 5245 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5244 5253
imp 5235 5254
all 5255
all 5256
all 5257
spec 701 255 2848
spec 5258 1 5259
spec 5225 127 5260
spec 5193 5 5261
spec 5171 51 5262
mp 4370 5263 2848
+ 4720 2387
= 4379 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
refl 5
law 5273
subst 1465 5 2279 2848 5274
* 392 17
+ 5276 4361
= 5277 4443
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
* 491 127
+ 5285 4378
+ 0 2387
= 5286 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
+ 5285 17
+ 5295 4378
+ 0 17
+ 5297 2387
= 5296 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5294 5305
* 543 142
+ 5307 4396
= 5308 4524
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
+ 5307 17
+ 5316 4396
+ 636 2281
= 5317 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5315 5325
all 5326
+ 142 5194
+ 127 2499
= 5328 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
+ 148 5194
+ 636 2499
= 5337 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5336 5345
all 5346
all 5347
spec 648 255 2848
spec 5348 758 5349
spec 5327 0 5350
spec 5306 51 5351
= 668 602
imp 5353 89
all 5354
imp 5355 89
= 4379 5287
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 2182 5363
spec 716 255 2848
spec 5364 758 5365
= 2178 392
imp 5367 89
all 5368
imp 5369 89
= 2178 666
imp 5371 89
all 5372
imp 5373 89
imp 5370 5374
= 2387 17
imp 5376 89
all 5377
imp 5378 89
= 2387 69
imp 5380 89
all 5381
imp 5382 89
imp 5379 5383
all 5384
spec 728 255 2848
spec 5385 142 5386
spec 5375 1 5387
mp 3720 5388 2848
mp 5356 5366 5389
mp 5284 5352 5390
subst 5272 2279 5 5275 5391
subst 5160 4720 51 4721 5392
mp 5145 5264 5393
subst 5135 13 13 5137 5394
subst 5106 2278 276 5127 5395
mp 4908 5097 5396
intro 5397
mp 4911 4912 5398
intro 5399
intro 5400
mp 4370 2848 2848
intro 5402
intro 5403
mp 4372 2848 5404
intro 5405
dne 5406
mp 4370 5401 5407
intro 5408
mp 3856 2848 2848
intro 5410
intro 5411
mp 4372 2848 5412
intro 5413
dne 5414
mp 3856 5409 5415
intro 5416
mp 4373 5417 2848
mp 4897 2848 5418
intro 5419
gen 5420
mp 4375 4882 5421
intro 5422
dne 5423
intro 5424
mp 4767 2848 2848
intro 5426
intro 5427
mp 4769 2848 5428
intro 5429
dne 5430
mp 4767 5425 5431
intro 5432
mp 4360 2848 2848
intro 5434
intro 5435
mp 4769 2848 5436
intro 5437
dne 5438
mp 4360 5433 5439
intro 5440
mp 4770 5441 2848
mp 4865 2848 5442
intro 5443
gen 5444
mp 4772 4851 5445
intro 5446
dne 5447
intro 5448
gen 5449
intro 5450
gen 5451
mp 4651 4765 5452
intro 5453
gen 5454
gen 5455
mp 2069 4619 5456
intro 5457
mp 1413 2848 2848
intro 5459
intro 5460
mp 1415 2848 5461
intro 5462
dne 5463
spec 1412 5 5464
mp 706 5465 2848
= 51 5
= 51 1
imp 5468 89
imp 1408 5469
spec 204 51 2848
spec 5470 5 5471
mp 1894 2848 2848
intro 5473
intro 5474
mp 1974 2848 5475
intro 5476
dne 5477
mp 1894 5472 5478
subst 1465 5 51 2848 5274
mp 5467 5479 5480
intro 5481
mp 1885 5466 5482
intro 5483
mp 2009 2848 5484
spec 92 5 2848
subst 742 5 1 2848 5486
intro 5487
mp 1734 5485 5488
intro 5489
intro 5490
intro 5491
gen 5492
gen 5493
mp 2016 5458 5494
intro 5495
spec 2001 1 2848
mp 1409 5497 2848
imp 1000 89
imp 890 5499
imp 1416 5500
spec 5501 1 2848
mp 1416 5502 2848
= 70 127
imp 5504 89
all 5505
imp 5506 89
imp 742 706
imp 5507 5508
spec 1673 1 2848
spec 1672 5 5510
spec 5509 127 5511
mp 845 5512 2848
mp 2862 5513 2848
mp 1000 5503 5514
spec 5509 17 5511
mp 845 5516 2848
mp 5507 5517 2848
mp 934 5515 5518
intro 5519
mp 845 2848 2848
intro 5521
intro 5522
mp 1996 2848 5523
intro 5524
dne 5525
mp 845 5520 5526
intro 5527
mp 1416 2848 2848
intro 5529
intro 5530
mp 1996 2848 5531
intro 5532
dne 5533
mp 1416 5528 5534
intro 5535
mp 1997 5536 2848
mp 89 2848 5537
intro 5538
gen 5539
mp 1999 5498 5540
intro 5541
dne 5542
intro 5543
dne 5544
intro 5545
intro 5546
gen 5547
intro 5548
gen 5549
gen 5550
mp 2008 5496 5551
intro 5552
imp 249 2001
all 5554
all 5555
= 7 6
imp 5557 89
all 5558
imp 5559 89
= 7 183
imp 5561 89
all 5562
imp 5563 89
imp 5564 2001
spec 5555 208 2848
spec 5565 1 5566
spec 107 208 2848
mp 5560 5567 5568
gen 5569
intro 5570
all 5565
imp 5555 5572
all 5573
= 7 0
imp 5575 89
all 5576
imp 5577 89
imp 5578 2001
all 5579
ind 5555
spec 196 1 2848
imp 112 201
imp 391 5583
= 416 17
imp 5585 89
all 5586
imp 5587 89
= 416 5
imp 5589 89
all 5590
imp 5591 89
imp 123 5592
imp 5588 5593
all 5594
spec 140 208 2848
spec 5595 0 5596
spec 5584 1 5597
mp 5578 5598 2848
spec 112 1 2848
mp 112 5599 5600
mp 195 5582 5601
intro 5602
dne 5603
intro 5604
gen 5605
mp 5580 5581 5606
spec 1813 1 2848
imp 5469 1408
imp 819 5609
spec 225 51 2848
spec 5610 1 5611
= 0 1
imp 5613 89
imp 5614 819
imp 112 5615
spec 225 0 2848
spec 5616 1 5617
mp 112 5618 5600
refl 0
law 5620
subst 206 0 1 2848 5621
mp 206 2848 5622
intro 5623
mp 5614 5619 5624
mp 819 5612 5625
refl 51
law 5627
subst 441 51 1 2848 5628
mp 441 2848 5629
intro 5630
mp 5469 5626 5631
mp 1408 5608 5632
mp 1784 5633 2848
imp 1416 1966
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 941 2001
spec 5640 1 2848
mp 249 5641 2848
spec 5470 1 5471
mp 1408 5643 2848
refl 1
law 5645
subst 1410 1 51 2848 5646
mp 5468 5644 5647
intro 5648
mp 1409 5642 5649
imp 1416 5499
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
spec 5653 1 2848
mp 934 5529 5518
intro 5657
mp 5636 5656 5658
intro 5659
intro 5660
mp 845 5661 5526
intro 5662
mp 1416 5663 5534
intro 5664
mp 1997 5665 2848
mp 5655 2848 5666
intro 5667
gen 5668
mp 1999 5650 5669
intro 5670
dne 5671
intro 5672
mp 249 2848 2848
intro 5674
intro 5675
mp 1804 2848 5676
intro 5677
dne 5678
mp 249 5673 5679
intro 5680
mp 1408 2848 2848
intro 5682
intro 5683
mp 1804 2848 5684
intro 5685
dne 5686
mp 1408 5681 5687
intro 5688
mp 1805 2848 2848
intro 5690
intro 5691
mp 1807 2848 5692
intro 5693
dne 5694
mp 1805 5689 5695
intro 5696
mp 1807 2848 5523
intro 5698
dne 5699
mp 845 5697 5700
intro 5701
mp 1808 5702 2848
mp 5639 2848 5703
intro 5704
gen 5705
mp 1810 5634 5706
intro 5707
dne 5708
mp 2000 2848 5709
intro 5710
imp 92 89
imp 1416 5712
imp 5713 89
spec 1998 1 2848
spec 92 1 2848
mp 92 5529 5716
intro 5717
mp 5714 5715 5718
intro 5719
mp 2000 2848 5720
intro 5721
mp 1784 5711 5722
intro 5723
dne 5724
mp 2000 2848 5725
intro 5726
* 371 1
= 5728 5
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 1995 5733
imp 5734 89
spec 1998 371 2848
mp 1995 2848 2848
subst 1410 1 0 2848 5646
spec 102 371 2848
subst 5732 0 1 5738 5739
mp 5732 5737 5740
intro 5741
mp 5735 5736 5742
intro 5743
mp 2000 2848 5744
intro 5745
mp 207 5727 5746
intro 5747
dne 5748
intro 5749
intro 5750
imp 1543 2001
spec 5752 1 2848
imp 136 201
imp 1165 5754
spec 5595 5 5596
spec 5755 17 5756
mp 249 5757 2848
= 416 6
imp 5759 89
all 5760
imp 5761 89
imp 5762 136
spec 829 5 2848
spec 5763 17 5764
mp 280 5765 2848
mp 897 5758 5766
mp 941 5753 5767
intro 5768
gen 5769
mp 5555 5751 5770
intro 5771
gen 5772
intro 5773
gen 5774
mp 5574 5607 5775
mp 5556 5571 5776
mp 2002 5553 5777
intro 5778
= 8 51
imp 5780 89
all 5781
imp 5782 89
imp 1988 89
imp 5783 5784
imp 1408 5785
all 5786
s 371
+ 5788 1
* 371 371
= 5789 5790
imp 5791 89
all 5792
imp 5793 89
= 5789 1835
imp 5795 89
all 5796
imp 5797 89
imp 219 5784
imp 1408 5799
all 5800
imp 5801 1995
imp 5798 5802
imp 1984 5803
spec 1979 371 2848
spec 5804 51 5805
+ 371 0
= 5807 371
spec 1982 0 2848
= 5807 1
+ 51 51
= 1 5811
= 5811 1
+ 51 0
s 5814
= 5815 208
add0 51
law 5817
refl 5815
law 5819
subst 5816 5814 51 5818 5820
addS 51 0
law 5822
subst 5813 5815 371 5821 5823
refl 5811
law 5825
subst 5812 5811 371 5824 5826
refl 371
law 5828
subst 1989 371 5811 5827 5829
+ 5811 0
add0 5811
law 5832
+ 1 0
= 5807 5834
refl 5807
law 5836
subst 5835 371 5811 5827 5837
subst 5810 5831 5811 5833 5838
subst 5810 5811 371 5830 5839
mp 5808 5809 5840
intro 5841
mp 1984 5806 5842
+ 5788 51
= 5844 5790
spec 5792 51 2848
= 5844 1
+ 51 5811
+ 51 5848
= 1 5790
= 5790 1
* 5811 5811
= 5852 1
+ 5811 5811
+ 5811 1
+ 51 457
= 5855 5856
+ 51 5
+ 5858 1
+ 51 8
= 5859 5860
all 5861
spec 23 51 2848
spec 5862 51 5863
spec 5857 5811 5864
* 51 5811
+ 5866 5866
= 5867 1
+ 5811 5866
= 5869 5855
= 5866 1
+ 1821 1821
= 5872 1
+ 51 1821
= 5874 457
spec 56 51 2848
refl 5874
law 5877
subst 5875 1821 51 5876 5878
+ 1 1821
= 5872 5880
refl 5872
law 5882
subst 5881 1821 51 5876 5883
subst 5873 5874 5811 5879 5884
* 51 457
+ 1821 55
= 5886 5887
* 51 8
+ 373 55
= 5889 5890
all 5891
spec 74 51 2848
spec 5892 51 5893
spec 5888 51 5894
subst 5871 5872 5811 5885 5895
refl 5869
law 5897
subst 5870 5866 5811 5896 5898
+ 1 5866
= 5867 5900
refl 5867
law 5902
subst 5901 5866 5811 5896 5903
subst 5868 5869 5854 5899 5904
* 5811 1
+ 55 55
= 5906 5907
* 5858 1
+ 55 59
= 5909 5910
all 5911
spec 80 51 2848
spec 5912 51 5913
spec 5908 5811 5914
subst 5853 5867 5854 5905 5915
subst 5853 5854 5849 5865 5916
* 5811 371
= 5918 5906
refl 5918
law 5920
subst 5919 371 5811 5827 5921
* 1 371
= 5790 5923
refl 5790
law 5925
subst 5924 371 5811 5827 5926
subst 5851 5918 5852 5922 5927
subst 5851 5852 5849 5917 5928
subst 5850 5790 5849 5929 5926
+ 5848 51
= 5931 1
+ 5811 51
+ 51 5933
= 5934 457
spec 5857 51 5864
refl 5934
law 5937
subst 5935 5933 5848 5936 5938
+ 5848 1
+ 51 5855
= 5940 5941
spec 5862 5811 5863
spec 5942 51 5943
subst 5932 5934 5849 5939 5944
= 5844 2921
= 5788 1
s 5811
= 1 5933
= 5933 1
s 5831
= 5951 208
refl 5951
law 5953
subst 5952 5831 5811 5833 5954
addS 5811 0
law 5956
subst 5950 5951 5948 5955 5957
refl 5933
law 5959
subst 5949 5933 5948 5958 5960
= 5788 208
refl 5788
law 5963
subst 5962 371 5811 5827 5964
subst 5947 5948 5933 5961 5965
subst 5947 5933 5848 5936 5966
refl 5844
law 5968
subst 5946 5788 5848 5967 5969
subst 5847 5931 5849 5945 5970
subst 5847 5849 5790 5930 5971
mp 5845 5846 5972
intro 5973
mp 5794 5843 5974
= 372 51
imp 5976 89
all 5977
imp 5978 89
spec 196 51 2848
imp 123 1408
imp 1894 5981
all 5982
spec 140 371 2848
spec 5983 1 5984
spec 5982 51 5985
mp 1408 5986 2848
mp 5783 5987 2848
mp 5979 5980 5988
intro 5989
intro 5990
intro 5991
gen 5992
mp 5787 5975 5993
mp 1995 5779 5994
intro 5995
= 1841 142
imp 5997 89
all 5998
imp 5999 89
= 254 1835
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 6000 6005
imp 6006 89
imp 6007 123
all 6008
imp 6009 1966
imp 1408 6010
all 6011
imp 6012 89
imp 1894 6013
imp 6014 89
imp 1975 6015
imp 6015 1975
imp 6017 89
imp 6016 6018
spec 1964 5 2848
mp 6017 2848 2848
intro 6021
intro 6022
mp 6019 6020 6023
intro 6024
dne 6025
imp 841 5499
imp 1408 6027
spec 6028 1 2848
mp 1408 6029 2848
imp 5592 89
imp 6031 841
spec 1831 5 2848
spec 6032 1 6033
imp 6007 89
all 6035
spec 1882 17 2848
= 254 142
imp 6038 89
all 6039
imp 6040 89
spec 196 127 2848
* 276 276
+ 6043 1
= 6044 142
imp 6045 89
all 6046
imp 6047 89
= 254 6043
imp 6049 89
all 6050
imp 6051 89
* 253 253
= 2241 6053
imp 6054 89
all 6055
imp 6056 89
+ 6053 1
= 6058 5
imp 6059 89
all 6060
imp 6061 89
= 2241 5
imp 6063 89
all 6064
imp 6065 89
imp 6062 6066
imp 6057 6067
= 3033 17
imp 6069 89
all 6070
imp 6071 89
= 3033 5
imp 6073 89
all 6074
imp 6075 89
imp 123 6076
imp 6072 6077
all 6078
* 183 183
spec 140 276 2848
spec 6079 6080 6081
spec 6068 127 6082
mp 6052 6083 2848
= 6044 862
imp 6085 89
all 6086
imp 6087 89
= 6058 1930
imp 6089 89
all 6090
imp 6091 89
= 1931 5
imp 6093 89
all 6094
imp 6095 89
imp 6096 6062
imp 6092 6097
* 256 256
+ 6099 1
= 6100 17
imp 6101 89
all 6102
imp 6103 89
= 6100 5
imp 6105 89
all 6106
imp 6107 89
imp 123 6108
imp 6104 6109
all 6110
* 1 1
spec 140 6080 2848
spec 6111 6112 6113
spec 6098 127 6114
= 254 17
imp 6116 89
all 6117
imp 6118 89
= 254 5
imp 6120 89
all 6121
imp 6122 89
= 6058 69
imp 6124 89
all 6125
imp 6126 89
imp 6123 6127
imp 6119 6128
= 2241 127
imp 6130 89
all 6131
imp 6132 89
* 256 17
+ 6134 1
= 6135 163
imp 6136 89
all 6137
imp 6138 89
imp 123 6139
imp 6133 6140
all 6141
= 3033 127
imp 6143 89
all 6144
imp 6145 89
* 486 17
+ 6147 1
= 6148 163
imp 6149 89
all 6150
imp 6151 89
imp 123 6152
imp 6146 6153
all 6154
all 6155
spec 172 183 2848
spec 6156 1 6157
spec 6142 183 6158
spec 6129 1 6159
imp 136 6123
imp 1903 6161
= 2241 17
imp 6163 89
all 6164
imp 6165 89
imp 123 6066
imp 6166 6167
all 6168
spec 140 183 2848
spec 6169 5 6170
spec 6162 1 6171
mp 5588 6172 2848
= 1841 255
imp 6174 89
all 6175
imp 6176 89
= 2241 1835
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6177 6182
imp 6183 89
imp 6184 136
spec 6185 1 2848
mp 6007 6186 2848
mp 123 6173 6187
mp 5592 6160 6188
mp 5592 6189 6188
mp 6088 6115 6190
mp 6000 2848 2848
intro 6192
intro 6193
mp 6006 2848 6194
intro 6195
dne 6196
mp 6000 6191 6197
mp 6048 6084 6198
mp 6041 6042 6199
mp 89 2848 6200
intro 6201
gen 6202
mp 6036 6037 6203
intro 6204
dne 6205
intro 6206
mp 1829 6034 6207
mp 219 6030 6208
mp 934 6209 2848
intro 6210
intro 6211
intro 6212
gen 6213
mp 6012 5473 6214
intro 6215
mp 6015 6026 6216
intro 6217
intro 6218
intro 6219
gen 6220
gen 6221
mp 1980 5996 6222
intro 6223
mp 1415 2848 5684
intro 6225
dne 6226
mp 1408 2848 6227
imp 1946 89
all 6229
spec 1882 5 2848
imp 5592 1784
imp 3524 6232
imp 742 6233
spec 1898 5 2848
spec 6234 17 6235
mp 5507 6236 2848
mp 1894 6237 2848
= 416 183
imp 6239 89
all 6240
imp 6241 89
imp 201 5592
imp 6242 6243
imp 123 6123
imp 6119 6245
all 6246
spec 140 6 2848
spec 6247 208 6248
spec 6244 17 6249
imp 136 5762
spec 190 5 2848
spec 6251 1 6252
imp 6007 136
spec 6254 1 2848
mp 1946 6255 2848
mp 123 6253 6256
mp 188 6250 6257
imp 6007 1543
spec 1928 17 2848
mp 3524 2848 2848
intro 6261
intro 6262
mp 3529 2848 6263
intro 6264
dne 6265
mp 3524 6260 6266
spec 6259 1 6267
mp 1946 6268 2848
mp 941 6258 6269
mp 1165 6238 6270
mp 3530 6271 2848
mp 89 2848 6272
intro 6273
gen 6274
mp 6230 6231 6275
intro 6276
dne 6277
intro 6278
intro 6279
intro 6280
gen 6281
mp 1956 6228 6282
intro 6283
intro 6284
mp 1960 2848 6285
mp 1408 5608 2848
mp 1784 6287 2848
imp 6184 123
all 6289
imp 6290 5499
imp 1408 6291
spec 6292 1 2848
spec 1801 1 2848
spec 1800 17 6294
= 64 17
spec 932 5 2848
* 5 17
= 6298 1
= 1 69
* 1 17
= 70 6301
spec 66 5 2848
spec 6302 1 6303
refl 59
law 6305
subst 6300 59 64 6304 6306
subst 6299 59 17 2848 6307
mp 6296 6297 6308
intro 6309
mp 934 6295 6310
= 0 17
imp 819 5614
spec 204 0 2848
spec 6313 17 6314
= 457 371
imp 6316 89
all 6317
imp 6318 89
imp 1408 819
imp 6319 6320
imp 123 819
imp 815 6322
all 6323
spec 140 51 2848
spec 6324 371 6325
spec 6321 17 6326
spec 117 51 2848
mp 6319 6327 6328
mp 3524 6329 2848
mp 996 6315 6330
refl 17
law 6332
subst 1445 17 0 2848 6333
mp 6312 6331 6334
intro 6335
mp 1684 6311 6336
mp 206 6337 5622
intro 6338
mp 5614 5619 6339
mp 819 5612 6340
imp 5592 1592
spec 204 5 2848
spec 6342 17 6343
mp 1165 6344 2848
= 70 17
subst 6346 51 1 5647 5070
subst 6300 59 5 6347 6306
subst 1591 59 17 2848 6348
mp 1629 6345 6349
intro 6350
mp 441 6351 5629
intro 6352
mp 5469 6341 6353
mp 1408 6293 6354
= 1931 142
imp 6356 89
all 6357
imp 6358 89
* 127 127
+ 6360 1
= 6361 255
imp 6362 89
all 6363
imp 6364 89
imp 6365 6185
= 1931 392
imp 6367 89
all 6368
imp 6369 89
= 1841 392
imp 6371 89
all 6372
imp 6373 89
= 3033 1835
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6374 6379
imp 6380 89
imp 6381 123
imp 6370 6382
all 6383
spec 1950 127 2848
spec 6384 5 6385
spec 6366 1 6386
all 1546
imp 6388 89
= 1931 871
imp 6390 89
all 6391
imp 6392 89
= 6361 1575
imp 6394 89
all 6395
imp 6396 89
+ 1575 1
= 6398 5
imp 6399 89
all 6400
imp 6401 89
= 6361 5
imp 6403 89
all 6404
imp 6405 89
imp 6402 6406
imp 6397 6407
* 142 142
+ 6409 1
= 6410 17
imp 6411 89
all 6412
imp 6413 89
= 6410 5
imp 6415 89
all 6416
imp 6417 89
imp 123 6418
imp 6414 6419
all 6420
spec 140 862 2848
spec 6421 69 6422
spec 6408 127 6423
= 25 17
imp 6425 89
all 6426
imp 6427 89
= 128 142
imp 6429 89
all 6430
imp 6431 89
= 6361 756
imp 6433 89
all 6434
imp 6435 89
imp 136 6436
imp 6432 6437
= 143 255
imp 6439 89
all 6440
imp 6441 89
= 162 602
imp 6443 89
all 6444
imp 6445 89
imp 123 6446
imp 6442 6447
all 6448
= 5086 127
imp 6450 89
all 6451
imp 6452 89
= 5047 163
imp 6454 89
all 6455
imp 6456 89
imp 123 6457
imp 6453 6458
all 6459
all 6460
spec 172 5 2848
spec 6461 17 6462
spec 6449 5 6463
spec 6438 5 6464
imp 132 89
imp 1062 89
imp 6467 886
spec 221 17 2848
spec 6468 5 6469
mp 6466 6470 2848
mp 897 6465 6471
spec 107 5 2848
mp 6428 6472 6473
mp 6393 6424 6474
= 69 127
= 871 1
imp 6477 6402
spec 125 69 2848
spec 6478 127 6479
mp 6476 6480 2848
mp 6389 6475 6481
mp 6359 6387 6482
mp 6007 6483 2848
intro 6484
gen 6485
mp 6009 6355 6486
mp 934 6487 6310
mp 89 2848 6488
intro 6489
all 6254
spec 6292 5 2848
mp 1894 6492 2848
= 6361 142
imp 6494 89
all 6495
imp 6496 89
= 6410 255
imp 6498 89
all 6499
imp 6500 89
imp 6184 1062
imp 6501 6502
spec 6384 17 6385
spec 6503 1 6504
= 6361 871
imp 6506 89
all 6507
imp 6508 89
= 6410 1575
imp 6510 89
all 6511
imp 6512 89
imp 6402 6418
imp 6513 6514
* 255 255
+ 6516 1
= 6517 17
imp 6518 89
all 6519
imp 6520 89
= 6517 5
imp 6522 89
all 6523
imp 6524 89
imp 123 6525
imp 6521 6526
all 6527
spec 140 1930 2848
spec 6528 69 6529
spec 6515 127 6530
= 128 127
imp 6532 89
all 6533
imp 6534 89
= 143 142
imp 6536 89
all 6537
imp 6538 89
= 6410 756
imp 6540 89
all 6541
imp 6542 89
imp 1062 6543
imp 6539 6544
= 5086 255
imp 6546 89
all 6547
imp 6548 89
= 5047 602
imp 6550 89
all 6551
imp 6552 89
imp 123 6553
imp 6549 6554
all 6555
+ 392 1
= 6557 127
imp 6558 89
all 6559
imp 6560 89
+ 5276 1
= 6562 163
imp 6563 89
all 6564
imp 6565 89
imp 123 6566
imp 6561 6567
all 6568
all 6569
spec 172 17 2848
spec 6570 17 6571
spec 6556 17 6572
spec 6545 5 6573
spec 107 17 2848
mp 6535 6574 6575
mp 132 6576 2848
mp 6509 6531 6577
mp 6389 6578 6481
mp 6497 6505 6579
mp 6007 6580 2848
intro 6581
gen 6582
mp 6491 6493 6583
mp 5507 6584 2848
mp 89 2848 6585
intro 6586
mp 215 6490 6587
intro 6588
dne 6589
mp 89 2848 6590
intro 6591
gen 6592
mp 844 2848 6593
intro 6594
dne 6595
intro 6596
mp 249 6597 5679
intro 6598
mp 1408 6599 5687
intro 6600
mp 1805 6601 5695
intro 6602
mp 845 6603 5700
intro 6604
mp 1808 6605 2848
mp 89 2848 6606
intro 6607
gen 6608
mp 1810 6288 6609
intro 6610
dne 6611
intro 6612
dne 6613
intro 6614
mp 1956 2848 2848
intro 6616
intro 6617
mp 1958 2848 6618
intro 6619
dne 6620
mp 1956 6615 6621
intro 6622
mp 1958 2848 5684
intro 6624
dne 6625
mp 1408 6623 6626
intro 6627
mp 1959 6628 2848
intro 6629
mp 1961 6286 6630
intro 6631
gen 6632
mp 1965 6224 6633
intro 6634
spec 1831 1 2848
spec 1830 5 6636
= 416 127
imp 6638 89
all 6639
imp 6640 89
spec 196 17 2848
+ 1835 1
= 6643 127
imp 6644 89
all 6645
imp 6646 89
= 254 6080
imp 6648 89
all 6649
imp 6650 89
+ 6080 1
= 6652 5
imp 6653 89
all 6654
imp 6655 89
imp 6656 6123
imp 6651 6657
* 208 208
spec 6169 6659 6170
spec 6658 17 6660
mp 1943 2848 2848
intro 6662
intro 6663
mp 1945 2848 6664
intro 6665
dne 6666
mp 1943 6661 6667
= 6643 1930
imp 6669 89
all 6670
imp 6671 89
= 6652 6360
imp 6673 89
all 6674
imp 6675 89
imp 6406 6656
imp 6676 6677
= 6044 17
imp 6679 89
all 6680
imp 6681 89
= 6044 5
imp 6683 89
all 6684
imp 6685 89
imp 123 6686
imp 6682 6687
all 6688
spec 140 6659 2848
spec 6689 862 6690
spec 6678 17 6691
= 6652 163
imp 6693 89
all 6694
imp 6695 89
imp 201 6696
imp 1165 6697
= 416 142
imp 6699 89
all 6700
imp 6701 89
* 276 17
+ 6703 1
= 6704 756
imp 6705 89
all 6706
imp 6707 89
imp 123 6708
imp 6702 6709
all 6710
* 253 17
+ 6712 1
= 6713 163
imp 6714 89
all 6715
imp 6716 89
imp 123 6717
imp 1903 6718
all 6719
all 6720
spec 172 208 2848
spec 6721 5 6722
spec 6711 208 6723
spec 6698 5 6724
mp 249 6725 2848
mp 249 6726 2848
mp 6672 6692 6727
mp 1935 6728 2848
mp 6647 6668 6729
mp 6641 6642 6730
intro 6731
mp 1803 6637 6732
intro 6733
intro 6734
gen 6735
gen 6736
gen 6737
mp 1951 6635 6738
intro 6739
imp 1946 941
imp 3524 6741
spec 1925 5 2848
spec 6742 1 6743
mp 1894 6744 2848
mp 1860 6745 2848
intro 6746
gen 6747
intro 6748
gen 6749
mp 1929 6740 6750
intro 6751
imp 849 941
spec 251 5 2848
spec 6753 1 6754
= 184 17
imp 6756 89
all 6757
imp 6758 89
spec 196 5 2848
= 1931 17
imp 6761 89
all 6762
imp 6763 89
= 184 1930
imp 6765 89
all 6766
imp 6767 89
= 416 6360
imp 6769 89
all 6770
imp 6771 89
imp 6406 5592
imp 6772 6773
spec 6247 862 6248
spec 6774 5 6775
spec 1921 5 2848
mp 1894 6777 2848
mp 6768 6776 6778
= 1931 862
imp 6780 89
all 6781
imp 6782 89
= 6361 1930
imp 6784 89
all 6785
imp 6786 89
imp 6096 6406
imp 6787 6788
spec 6421 6112 6422
spec 6789 5 6790
= 6361 69
imp 6792 89
all 6793
imp 6794 89
imp 136 6795
imp 132 6796
spec 6461 1 6462
spec 170 5 6798
spec 6797 1 6799
mp 123 6800 2848
mp 123 6801 2848
mp 6783 6791 6802
mp 1853 2848 2848
intro 6804
intro 6805
mp 1859 2848 6806
intro 6807
dne 6808
mp 1853 6803 6809
mp 6764 6779 6810
mp 6759 6760 6811
intro 6812
mp 215 6755 6813
intro 6814
intro 6815
gen 6816
gen 6817
mp 1926 6752 6818
intro 6819
+ 374 1
= 6821 862
imp 6822 89
all 6823
imp 6824 89
= 7 374
imp 6826 89
all 6827
imp 6828 89
* 51 17
s 6830
= 184 6831
imp 6832 89
all 6833
imp 6834 89
+ 6831 1
= 6836 5
imp 6837 89
all 6838
imp 6839 89
imp 6840 201
imp 6835 6841
s 55
spec 5595 6843 5596
spec 6842 6112 6844
= 208 6843
= 6 1
imp 6847 201
spec 125 208 2848
spec 6848 6843 6849
= 1 374
= 374 1
spec 15 1 2848
spec 14 51 6853
= 1 3819
= 3819 1
s 5834
+ 5 0
s 6858
= 6859 208
add0 1
law 6861
refl 6857
law 6863
subst 6860 5834 1 6862 6864
addS 1 0
law 6866
subst 6856 6857 208 6865 6867
refl 2921
law 6869
subst 6855 2921 208 6868 6870
= 374 208
spec 56 1 2848
refl 6843
law 6874
subst 6872 55 1 6873 6875
subst 6852 208 2921 6871 6876
subst 6852 2921 457 6854 6877
subst 6851 6843 457 6878 6875
subst 6847 2921 457 6854 6871
subst 6847 457 6843 6879 6880
mp 6846 6850 6881
mp 6829 6845 6882
= 6836 1930
imp 6884 89
all 6885
imp 6886 89
imp 6096 6840
imp 6887 6888
* 51 127
s 6890
+ 6891 1
= 6892 17
imp 6893 89
all 6894
imp 6895 89
= 6892 5
imp 6897 89
all 6898
imp 6899 89
imp 123 6900
imp 6896 6901
all 6902
spec 140 6843 2848
spec 6903 6112 6904
spec 6889 6112 6905
= 6836 69
imp 6907 89
all 6908
imp 6909 89
imp 123 6910
imp 815 6911
imp 1894 6912
= 6836 163
imp 6914 89
all 6915
imp 6916 89
imp 123 6917
imp 815 6918
imp 3524 6919
all 6920
all 6921
spec 1915 51 2848
spec 6922 1 6923
spec 6921 1 6924
spec 6913 1 6925
mp 1408 6926 2848
spec 6321 1 6326
mp 6319 6928 6328
mp 1408 6929 2848
mp 819 6927 6930
spec 107 1 2848
mp 107 6931 6932
mp 6825 6906 6933
= 6112 6112
= 862 1
imp 6936 6096
spec 125 6112 2848
spec 6937 6112 6938
refl 6112
law 6940
mp 6935 6939 6941
mp 1845 6934 6942
mp 6825 6883 6943
intro 6944
gen 6945
mp 1922 6820 6946
intro 6947
= 1905 6712
imp 6949 89
all 6950
imp 6951 89
* 256 127
= 1304 6953
imp 6954 89
all 6955
imp 6956 89
+ 6953 1
= 6958 5
imp 6959 89
all 6960
imp 6961 89
= 1304 5
imp 6963 89
all 6964
imp 6965 89
imp 6962 6966
imp 6957 6967
+ 1350 1
= 6969 17
imp 6970 89
all 6971
imp 6972 89
= 6969 5
imp 6974 89
all 6975
imp 6976 89
imp 123 6977
imp 6973 6978
all 6979
* 276 5
s 163
spec 140 6982 2848
spec 6980 6981 6983
spec 6968 70 6984
+ 161 51
+ 6986 1
= 6987 6712
imp 6988 89
all 6989
imp 6990 89
= 1905 6986
imp 6992 89
all 6993
imp 6994 89
+ 1302 51
= 1304 6996
imp 6997 89
all 6998
imp 6999 89
+ 6996 1
= 7001 5
imp 7002 89
all 7003
imp 7004 89
imp 7005 6966
imp 7000 7006
+ 163 51
spec 6980 7008 6983
spec 7007 6981 7009
= 6982 7008
= 1904 1
imp 7012 6966
spec 125 6982 2848
spec 7013 7008 7014
* 5 127
+ 51 7016
= 1 6986
= 6986 1
+ 7016 51
+ 1716 1
+ 1 1716
= 7021 7022
spec 15 7016 2848
spec 7023 51 7024
= 6986 2921
= 758 2902
spec 66 127 2848
spec 7027 5 7028
refl 7008
law 7030
subst 7026 163 7016 7029 7031
subst 7019 7020 7017 7025 7032
subst 7018 7008 7017 7033 7031
s 7016
+ 1716 51
= 1 7036
= 7036 1
+ 7016 0
s 7039
+ 1716 0
s 7041
= 7042 208
add0 7016
law 7044
refl 7040
law 7046
subst 7043 7039 7016 7045 7047
addS 7016 0
law 7049
subst 7038 7040 7035 7048 7050
refl 7020
law 7052
subst 7037 7020 7035 7051 7053
= 1904 208
refl 6982
law 7056
subst 7055 163 7016 7029 7057
subst 7012 7035 7020 7054 7058
subst 7012 7020 7017 7025 7059
subst 7012 7017 7008 7034 7060
mp 7011 7015 7061
mp 6995 7010 7062
+ 161 17
+ 7064 1
= 7065 6712
imp 7066 89
all 7067
imp 7068 89
= 6987 7064
imp 7070 89
all 7071
imp 7072 89
+ 1302 127
= 7001 7074
imp 7075 89
all 7076
imp 7077 89
+ 7074 1
= 7079 5
imp 7080 89
all 7081
imp 7082 89
imp 7083 7005
imp 7078 7084
+ 1349 51
+ 7086 1
= 7087 17
imp 7088 89
all 7089
imp 7090 89
= 7087 5
imp 7092 89
all 7093
imp 7094 89
imp 123 7095
imp 7091 7096
all 7097
+ 163 5
spec 140 7008 2848
spec 7098 7099 7100
spec 7085 6981 7101
= 162 161
imp 7103 89
all 7104
imp 7105 89
+ 1302 1
= 7107 1302
imp 7108 89
all 7109
imp 7110 89
+ 1302 5
= 7001 7112
imp 7113 89
all 7114
imp 7115 89
imp 819 7116
imp 7111 7117
+ 1349 1
= 7119 1349
imp 7120 89
all 7121
imp 7122 89
+ 1349 17
+ 7124 1
+ 1349 5
= 7125 7126
imp 7127 89
all 7128
imp 7129 89
imp 123 7130
imp 7123 7131
all 7132
* 491 255
+ 7134 1
= 7135 127
imp 7136 89
all 7137
imp 7138 89
+ 7134 17
+ 7140 1
= 7141 150
imp 7142 89
all 7143
imp 7144 89
imp 123 7145
imp 7139 7146
all 7147
all 7148
spec 159 163 2848
spec 7149 163 7150
spec 7133 51 7151
spec 7118 5 7152
spec 107 163 2848
mp 7106 7153 7154
mp 815 7155 2848
mp 7073 7102 7156
= 7099 6981
= 7064 1
imp 7159 7083
spec 125 7099 2848
spec 7160 6981 7161
+ 5 7016
= 1 6712
= 6712 1
* 2881 5
* 2897 17
= 7167 1
+ 373 163
+ 6830 161
= 7170 1
+ 5 163
+ 17 161
= 7173 25
refl 7172
law 7175
subst 7174 163 7016 7029 7176
+ 1 161
= 7170 7178
spec 56 5 2848
refl 7169
law 7181
subst 7179 373 5 7180 7182
subst 7171 7172 7163 7177 7183
* 2897 1
+ 55 758
= 7185 7186
spec 5912 127 5913
spec 7187 5 7188
subst 7168 7169 7163 7184 7189
= 6712 6301
refl 6981
law 7192
subst 7191 276 2881 5123 7193
subst 7165 7166 7163 7190 7194
subst 7164 6981 7163 7195 7193
+ 7016 5
spec 7023 5 7024
= 7064 42
refl 7099
law 7200
subst 7199 163 7016 7029 7201
subst 7159 7197 7163 7198 7202
subst 7159 7163 6981 7196 7203
mp 7158 7162 7204
mp 7069 7157 7205
mp 6991 7063 7206
mp 6952 6985 7207
= 2241 142
imp 7209 89
all 7210
imp 7211 89
= 6958 756
imp 7213 89
all 7214
imp 7215 89
imp 136 7216
imp 7212 7217
= 3033 255
imp 7219 89
all 7220
imp 7221 89
= 6148 602
imp 7223 89
all 7224
imp 7225 89
imp 123 7226
imp 7222 7227
all 7228
+ 3034 1
= 7230 127
imp 7231 89
all 7232
imp 7233 89
* 3034 17
+ 7235 1
= 7236 163
imp 7237 89
all 7238
imp 7239 89
imp 123 7240
imp 7234 7241
all 7242
all 7243
spec 172 276 2848
spec 7244 17 7245
spec 7229 5 7246
spec 7218 1 7247
mp 1903 7248 2848
mp 123 7249 2848
mp 6717 7208 7250
intro 7251
intro 7252
intro 7253
gen 7254
gen 7255
gen 7256
gen 7257
mp 1916 6948 7258
intro 7259
= 17 51
imp 7261 89
imp 1592 1784
imp 7262 7263
imp 742 7264
spec 1889 5 2848
spec 7265 1 7266
mp 706 7267 2848
mp 1894 5472 2848
mp 5467 7269 5480
intro 7270
mp 1885 7268 7271
spec 6342 1 6343
mp 201 7273 2848
mp 202 7272 7274
intro 7275
intro 7276
intro 7277
gen 7278
gen 7279
mp 1899 7260 7280
intro 7281
mp 1885 5466 2848
mp 119 2848 7283
intro 7284
intro 7285
intro 7286
intro 7287
gen 7288
gen 7289
mp 1890 7282 7290
intro 7291
= 1841 183
imp 7293 89
all 7294
imp 7295 89
+ 396 1
= 7297 1835
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 1882 7307
all 7308
= 1841 0
imp 7310 89
all 7311
imp 7312 89
= 457 1835
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7313 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
ind 1882
spec 7321 0 2848
mp 1828 7325 2848
intro 7326
mp 7323 7324 7327
= 1841 253
imp 7329 89
all 7330
imp 7331 89
+ 511 1
= 7333 1835
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 1946 7343
spec 1878 5 2848
spec 7344 1 7345
mp 1860 7346 2848
mp 1876 2848 7347
intro 7348
gen 7349
mp 1881 2848 7350
intro 7351
dne 7352
intro 7353
gen 7354
mp 7309 7328 7355
mp 1883 7292 7356
intro 7357
= 6643 183
imp 7359 89
all 7360
imp 7361 89
s 6
* 7363 7363
= 7297 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7362 7369
imp 7370 89
spec 1874 208 2848
* 396 396
= 7 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 6656 7378
imp 7379 89
= 8 6080
imp 7381 89
all 7382
imp 7383 89
= 1835 1
imp 7384 7385
imp 6656 7386
spec 229 6659 2848
spec 7387 6 7388
= 1866 5
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
= 8 276
imp 7395 89
all 7396
imp 7397 89
imp 7394 7398
spec 1831 6 2848
spec 7399 6659 7400
mp 7302 7401 2848
mp 7362 7389 7402
mp 1857 2848 2848
intro 7404
intro 7405
mp 1859 2848 7406
intro 7407
dne 7408
mp 1857 7403 7409
spec 1848 208 2848
subst 7380 6659 6 7410 7411
mp 7371 7372 7412
intro 7413
mp 1876 2848 7414
intro 7415
spec 1874 1 2848
= 25 183
imp 7418 89
all 7419
imp 7420 89
imp 136 6096
imp 1935 7422
= 6361 17
imp 7424 89
all 7425
imp 7426 89
imp 123 6406
imp 7427 7428
all 7429
spec 140 6112 2848
spec 7430 5 7431
spec 7423 6 7432
mp 1853 7433 6809
spec 117 5 2848
mp 7421 7434 7435
mp 7296 2848 7436
mp 7301 7437 2848
intro 7438
mp 7304 7417 7439
intro 7440
mp 1876 2848 7441
intro 7442
mp 7302 7416 7443
intro 7444
dne 7445
intro 7446
gen 7447
gen 7448
mp 1879 7358 7449
intro 7450
spec 107 6112 2848
mp 1845 2848 7452
spec 1839 1 2848
mp 1839 7453 7454
intro 7455
gen 7456
mp 1849 7451 7457
intro 7458
s 6112
+ 1 1
+ 7460 7461
= 7462 6659
spec 1837 7461 2848
+ 5 5
+ 1833 7465
= 7466 1
+ 1 6112
+ 1 7468
+ 51 7469
= 1 1835
* 457 457
* 5858 5858
= 7473 1
+ 457 7468
spec 5862 1 5863
spec 5861 7468 7476
* 1 457
+ 5886 7478
* 51 5858
* 5 5858
+ 7480 7481
= 7482 1
+ 457 7478
+ 5858 7481
= 7485 5859
= 7481 1
+ 52 6112
+ 5065 862
+ 1 862
= 7489 7490
spec 53 1 2848
refl 7488
law 7493
subst 7491 52 1 7492 7494
* 5 457
+ 5065 59
= 7496 7497
spec 74 1 2848
spec 73 51 7499
spec 7498 1 7500
subst 7487 7488 7468 7495 7501
refl 7484
law 7503
subst 7486 7478 7468 7502 7504
+ 1 7481
= 7482 7506
= 7480 1
+ 1821 373
= 7509 1
+ 51 55
+ 51 373
= 7512 457
refl 7511
law 7514
subst 7513 55 1 6873 7515
+ 1 373
= 7509 7517
refl 5887
law 7519
subst 7518 1821 51 5876 7520
subst 7510 7511 457 7516 7521
spec 5888 1 5894
subst 7508 5887 457 7522 7523
refl 7479
law 7525
subst 7507 5886 457 7524 7526
subst 7483 7484 7475 7505 7527
spec 5912 1 5913
spec 5911 457 7529
subst 7474 7479 7475 7528 7530
subst 7474 7475 7470 7477 7531
* 457 208
* 5858 6
= 7534 5909
refl 7533
law 7536
subst 7535 208 457 6880 7537
* 1 6
= 1835 7539
refl 6659
law 7541
subst 7540 208 457 6880 7542
subst 7385 7533 7472 7538 7543
subst 7385 7472 7470 7532 7544
subst 7471 6659 7470 7545 7542
+ 51 6112
+ 7547 7461
+ 51 862
+ 7549 7465
= 7550 1
+ 6112 7461
+ 51 7552
+ 862 7465
+ 51 7554
= 7555 457
= 7554 1
+ 6112 1
+ 1 7558
+ 862 5
+ 5 7560
= 7561 8
= 1841 7490
spec 15 6112 2848
spec 7563 1 7564
refl 7559
law 7566
subst 7562 7558 7468 7565 7567
+ 862 8
+ 5 1841
= 7569 7570
+ 1930 8
+ 5 1931
= 7572 7573
all 7574
spec 34 6112 2848
spec 7575 1 7576
spec 7571 1 7577
subst 7557 7559 7469 7568 7578
refl 7553
law 7580
subst 7556 7552 7469 7579 7581
+ 7549 1
+ 51 1841
= 7583 7584
spec 5862 6112 5863
spec 7585 7461 7586
subst 7551 7553 7470 7582 7587
+ 1 7465
= 7466 7589
= 1833 1
+ 6112 51
spec 7563 51 7564
+ 862 51
= 1 7594
= 7594 1
+ 6112 0
s 7597
+ 862 0
s 7599
= 7600 208
add0 6112
law 7602
refl 7598
law 7604
subst 7601 7597 6112 7603 7605
addS 6112 0
law 7607
subst 7596 7598 7460 7606 7608
refl 7592
law 7610
subst 7595 7592 7460 7609 7611
subst 7591 7592 7547 7593 7612
refl 7462
law 7614
subst 7590 7460 7547 7613 7615
subst 7467 7548 7470 7588 7616
subst 7467 7470 6659 7546 7617
mp 7463 7464 7618
intro 7619
gen 7620
mp 1840 7459 7621
intro 7622
imp 219 89
spec 251 1 2848
spec 250 5 7625
mp 7624 7626 2848
mp 201 2848 7627
intro 7628
dne 7629
intro 7630
gen 7631
gen 7632
mp 1832 7623 7633
intro 7634
+ 1815 0
= 7636 0
spec 1818 0 2848
= 7636 1
+ 0 0
add0 0
law 7641
= 7636 5834
mul0 0
law 7644
refl 7636
law 7646
subst 7643 1815 0 7645 7647
subst 7639 7640 0 7642 7648
mp 7637 7638 7649
intro 7650
mp 1820 2848 7651
= 5814 1821
spec 1823 0 2848
= 5814 1
= 1 1821
refl 1821
law 7657
subst 7656 1821 51 5876 7658
subst 7655 51 1821 7659 5818
mp 7653 7654 7660
intro 7661
mp 1825 7652 7662
intro 7663
mp 1828 7635 7664
intro 7665
spec 1796 1 2848
mp 1408 7667 2848
mp 1784 7668 2848
imp 941 89
imp 1408 7670
imp 7671 89
imp 7672 89
imp 934 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
spec 7676 1 2848
spec 1800 5 6294
mp 845 7680 2848
= 0 5
spec 6313 5 6314
spec 6321 5 6326
mp 6319 7684 6328
mp 1894 7685 2848
mp 815 7683 7686
subst 1465 5 0 2848 5274
mp 7682 7687 7688
intro 7689
mp 1798 7681 7690
mp 206 7691 5622
intro 7692
mp 5614 5619 7693
mp 819 5612 7694
mp 5469 7695 5631
mp 1408 2848 7696
spec 225 1 2848
spec 224 5 7698
spec 1387 1 2848
spec 1386 5 7700
mp 845 7701 2848
mp 1798 7702 7690
mp 219 7699 7703
mp 1785 7704 2848
mp 249 7697 7705
intro 7706
mp 1805 5521 7707
intro 7708
mp 1808 7679 7709
intro 7710
intro 7711
mp 1785 2848 2848
intro 7713
intro 7714
mp 1787 2848 7715
intro 7716
dne 7717
mp 1785 7712 7718
intro 7719
mp 1409 2848 2848
intro 7721
intro 7722
mp 1787 2848 7723
intro 7724
dne 7725
mp 1409 7720 7726
intro 7727
mp 1788 2848 2848
intro 7729
intro 7730
mp 1790 2848 7731
intro 7732
dne 7733
mp 1788 7728 7734
intro 7735
mp 1790 2848 5523
intro 7737
dne 7738
mp 845 7736 7739
intro 7740
mp 1791 7741 2848
mp 7678 2848 7742
intro 7743
gen 7744
mp 1793 7669 7745
intro 7746
dne 7747
intro 7748
intro 7749
gen 7750
mp 1814 7666 7751
intro 7752
spec 1393 1 2848
subst 845 5 0 2848 2848
mp 1392 7754 7755
mp 206 2848 7756
intro 7757
intro 7758
intro 7759
gen 7760
gen 7761
mp 1802 7753 7762
intro 7763
imp 1465 89
imp 7765 89
imp 1409 7766
imp 7767 89
imp 7768 89
imp 934 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
spec 7772 1 2848
mp 1785 7721 2848
intro 7776
mp 1788 5521 7777
intro 7778
mp 1791 7775 7779
intro 7780
mp 7774 2848 7781
intro 7782
dne 7783
intro 7784
intro 7785
gen 7786
mp 1413 5682 7787
intro 7788
mp 1416 2848 7789
intro 7790
dne 7791
intro 7792
intro 7793
gen 7794
mp 1797 7764 7795
intro 7796
imp 1725 845
imp 845 1725
imp 7799 89
imp 7798 7800
imp 890 441
imp 845 7802
all 7803
* 127 142
= 59 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 934
imp 934 7809
imp 7811 89
imp 7810 7812
imp 7813 89
imp 7804 7814
spec 3251 17 3252
spec 7815 1 7816
mp 1774 7817 2848
mp 7798 2848 2848
intro 7819
intro 7820
mp 7801 7818 7821
intro 7822
dne 7823
= 446 590
spec 66 17 2848
spec 7825 5 7826
subst 706 69 6298 7827 2848
mp 1725 7824 7828
intro 7829
mp 1775 2848 7830
= 1 871
refl 69
law 7833
subst 7832 69 6298 7827 7834
= 70 163
imp 7836 89
all 7837
imp 7838 89
imp 5507 7839
spec 728 1 2848
spec 727 5 7841
spec 7840 17 7842
mp 845 7843 2848
subst 706 6298 69 7835 7844
intro 7845
mp 1776 7831 7846
intro 7847
intro 7848
gen 7849
gen 7850
gen 7851
mp 1783 7797 7852
intro 7853
spec 53 17 2848
= 59 163
imp 7856 89
all 7857
imp 7858 89
imp 934 1402
imp 845 7860
all 7861
imp 7862 89
imp 1743 7863
imp 7864 89
imp 7865 89
imp 97 7866
imp 7867 89
= 55 127
imp 7869 89
all 7870
imp 7871 89
imp 1000 1402
imp 934 7873
all 7874
imp 7875 89
imp 7872 7876
imp 7877 89
imp 7878 89
imp 1743 7879
imp 7880 89
= 59 1575
imp 7882 89
all 7883
imp 7884 89
* 142 51
= 59 7886
imp 7887 89
all 7888
imp 7889 89
imp 7885 7890
imp 3244 7891
imp 7881 7892
= 55 142
imp 7894 89
all 7895
imp 7896 89
imp 890 1402
imp 1000 7898
all 7899
imp 7900 89
imp 7897 7901
imp 7902 89
imp 7903 89
imp 7872 7904
imp 7905 89
= 59 5067
imp 7907 89
all 7908
imp 7909 89
imp 1720 7910
imp 1725 7911
imp 7906 7912
all 7913
imp 1701 1000
imp 890 7915
all 7916
imp 7917 89
imp 1693 7918
imp 7919 89
imp 7920 89
imp 1697 7921
imp 7922 89
imp 1715 1725
imp 1720 7924
imp 7923 7925
all 7926
all 7927
spec 1732 1 2848
spec 1731 5 7929
spec 7928 51 7930
spec 7914 17 7931
spec 7893 1 7932
spec 1754 1 2848
spec 1753 5 7934
mp 1758 7935 2848
mp 7868 7933 7936
= 6301 70
spec 7857 17 2848
= 1 163
spec 7825 1 7826
refl 70
law 7942
subst 7940 70 6301 7941 7943
mp 7938 7939 7944
intro 7945
mp 7859 7937 7946
mp 1762 7947 2848
subst 706 5067 17 7855 7948
intro 7949
mp 1763 2848 7950
= 70 756
imp 7952 89
all 7953
imp 7954 89
imp 2862 7955
spec 727 17 7841
spec 7956 5 7957
mp 934 7958 2848
intro 7959
mp 1764 7951 7960
intro 7961
intro 7962
gen 7963
gen 7964
gen 7965
mp 1771 7854 7966
intro 7967
spec 97 5 2848
mp 1743 2848 7969
spec 97 1 2848
mp 97 2848 7971
spec 1735 1 2848
spec 1734 51 7973
imp 1000 1756
spec 7975 1 2848
mp 934 7976 2848
mp 845 7977 2848
mp 441 7974 7978
intro 7979
intro 7980
gen 7981
mp 1746 7972 7982
intro 7983
mp 1749 7970 7984
intro 7985
intro 7986
gen 7987
gen 7988
mp 1755 7968 7989
intro 7990
gen 5488
gen 7992
mp 1736 7991 7993
intro 7994
= 59 5023
imp 7996 89
all 7997
imp 7998 89
= 59 1198
imp 8000 89
all 8001
imp 8002 89
* 142 491
= 59 8004
imp 8005 89
all 8006
imp 8007 89
* 142 392
= 59 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 845
imp 8008 8014
all 8015
imp 8016 89
imp 8003 8017
imp 8018 89
imp 8019 89
imp 7999 8020
imp 8021 89
imp 8022 89
all 8023
* 255 543
= 59 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 1484
all 8030
imp 8031 89
imp 845 8032
imp 8033 89
imp 8034 89
imp 8008 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
spec 1668 3671 2848
spec 8040 7016 8041
= 70 7805
imp 8043 89
all 8044
imp 8045 89
= 446 1198
imp 8047 89
all 8048
imp 8049 89
= 446 5023
imp 8051 89
all 8052
imp 8053 89
mp 8019 2848 2848
intro 8055
intro 8056
mp 8021 2848 8057
intro 8058
dne 8059
mp 8016 2848 2848
intro 8061
intro 8062
mp 8018 8060 8063
intro 8064
dne 8065
spec 8015 17 8066
= 1711 1711
spec 8052 255 2848
refl 1711
law 8070
mp 8068 8069 8071
intro 8072
mp 8054 8067 8073
= 1716 1716
spec 8048 142 2848
refl 1716
law 8077
mp 8075 8076 8078
intro 8079
mp 8050 8074 8080
* 142 255
= 446 8082
imp 8083 89
all 8084
imp 8085 89
= 70 8082
imp 8087 89
all 8088
imp 8089 89
imp 742 2203
imp 1509 8091
imp 706 2078
imp 3419 8093
all 8094
spec 1673 17 2848
spec 8095 5 8096
spec 8092 7805 8097
= 446 8009
imp 8099 89
all 8100
imp 8101 89
= 446 8004
imp 8103 89
all 8104
imp 8105 89
* 255 491
= 59 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 934
imp 8029 8112
= 70 8009
imp 8114 89
all 8115
imp 8116 89
all 8113
imp 8118 89
imp 8117 8119
= 70 8004
imp 8121 89
all 8122
imp 8123 89
imp 8120 89
imp 8125 89
imp 8124 8126
mp 8125 2848 2848
intro 8128
intro 8129
mp 8127 2848 8130
intro 8131
dne 8132
mp 8118 2848 2848
intro 8134
intro 8135
mp 8120 8133 8136
intro 8137
dne 8138
spec 8113 17 8139
mp 8106 8140 2848
mp 8102 8141 2848
mp 721 8098 8142
* 255 392
= 59 8144
imp 8145 89
all 8146
imp 8147 89
* 4917 1
= 8149 602
imp 8150 89
all 8151
imp 8152 89
imp 706 8153
* 5276 1
= 8155 666
imp 8156 89
all 8157
imp 8158 89
imp 706 8159
all 8160
spec 1682 127 2848
spec 8161 1 8162
spec 8154 142 8163
imp 3262 1701
imp 3317 8165
= 604 392
imp 8167 89
all 8168
imp 8169 89
all 8166
imp 8171 89
imp 8170 8172
= 604 491
imp 8174 89
all 8175
imp 8176 89
imp 8173 89
imp 8178 89
imp 8177 8179
mp 8178 2848 2848
intro 8181
intro 8182
mp 8180 2848 8183
intro 8184
dne 8185
mp 8171 2848 2848
intro 8187
intro 8188
mp 8173 8186 8189
intro 8190
dne 8191
spec 8166 1 8192
* 756 1
= 8194 8004
imp 8195 89
all 8196
imp 8197 89
imp 1628 89
= 142 0
imp 8200 89
imp 8153 706
imp 8201 8202
= 255 0
imp 8204 89
imp 8159 706
imp 8205 8206
all 8207
spec 1688 127 2848
spec 8208 1 8209
spec 8203 392 8210
mp 8199 8211 2848
= 1 756
refl 446
law 8214
subst 8213 446 5 2848 8215
mp 8124 2848 2848
intro 8217
intro 8218
mp 8127 2848 8219
intro 8220
dne 8221
subst 8029 5 446 8216 8222
mp 8198 8212 8223
mp 3262 8193 8224
= 8194 8009
imp 8226 89
all 8227
imp 8228 89
spec 8203 255 8210
mp 8199 8230 2848
mp 8117 2848 2848
intro 8232
intro 8233
mp 8120 8133 8234
intro 8235
dne 8236
subst 8111 5 446 8216 8237
mp 8229 8231 8238
mp 1701 8225 8239
mp 890 8164 8240
subst 8148 446 5 2848 8241
mp 8090 8143 8242
mp 8086 2848 8243
intro 8244
gen 8245
mp 741 8081 8246
intro 8247
dne 8248
mp 8046 2848 8249
intro 8250
gen 8251
mp 8024 8042 8252
intro 8253
dne 8254
mp 1725 2848 8255
intro 8256
= 1 1721
= 590 0
spec 49 17 2848
subst 8259 0 5 7688 8260
refl 6298
law 8262
subst 8258 6298 0 8261 8263
spec 102 1 2848
subst 706 0 6298 8264 8265
mp 1725 2848 8266
intro 8267
mp 1798 8257 8268
intro 8269
dne 8270
intro 8271
intro 8272
intro 8273
gen 8274
gen 8275
gen 8276
gen 8277
gen 8278
mp 1733 7995 8279
intro 8280
spec 719 1 2848
= 142 208
imp 8283 89
all 8284
spec 213 127 2848
mp 8199 8286 2848
= 163 17
* 163 208
= 8289 235
* 161 208
* 127 208
= 8291 8292
= 161 127
imp 8293 8294
* 1302 208
= 8296 236
= 1302 5
imp 8297 8298
all 8299
spec 244 163 2848
spec 8300 17 8301
spec 8295 1 8302
* 161 1
= 8304 446
* 161 255
= 8306 1
* 1575 5
* 4065 17
= 8309 1
spec 2908 17 2909
subst 8310 161 1716 8311 2848
* 5 7805
= 1 8309
* 7805 5
* 8082 17
= 8316 1
* 127 3671
* 142 1711
= 8319 1
* 7016 142
* 1716 1
* 17 758
= 8322 8323
* 163 1
* 127 59
= 8325 8326
all 8327
spec 86 5 2848
spec 8328 127 8329
spec 8324 142 8330
* 163 142
= 8306 2907
refl 8332
law 8334
subst 8333 163 7016 7029 8335
= 1 8306
* 142 70
= 8304 8338
* 602 1
* 255 59
= 8340 8341
all 8342
spec 86 127 2848
spec 8343 5 8344
spec 8339 142 8345
subst 8337 8332 8318 8346 8335
subst 8320 8332 8321 8336 8347
subst 8320 8321 8313 8331 8348
* 127 756
* 142 4917
= 8351 758
refl 8350
law 8353
subst 8352 756 3671 4981 8354
* 8082 1
* 142 604
= 8356 8357
spec 8343 142 8344
spec 8358 5 8359
subst 8317 8350 8318 8355 8360
subst 8317 8318 8313 8349 8361
= 8309 6301
spec 2908 127 2909
refl 8308
law 8365
subst 8363 1575 7805 8364 8366
subst 8310 8315 8313 8362 8367
subst 8314 8308 8313 8368 8366
subst 8307 8321 8313 8331 8336
subst 8307 8313 8308 8369 8370
subst 8307 8308 1716 8312 8371
subst 8305 142 208 2848 8372
mp 8290 8303 8373
mp 8288 2848 8374
intro 8375
gen 8376
mp 8285 8287 8377
intro 8378
dne 8379
mp 703 8282 8380
intro 8381
mp 721 2848 8382
intro 8383
gen 8384
mp 1678 2848 8385
intro 8386
dne 8387
intro 8388
intro 8389
gen 8390
gen 8391
gen 8392
mp 1689 8281 8393
intro 8394
* 1575 1
= 8396 161
imp 8397 89
all 8398
imp 8399 89
spec 8398 1 2848
= 8308 1
* 127 70
* 142 163
= 8404 758
refl 8403
law 8406
subst 8405 70 5 2848 8407
* 1 1721
= 1 8404
= 8404 1
* 127 6301
* 142 7016
= 8413 1
* 1 871
* 5 1575
= 8416 59
spec 7027 17 7028
refl 8415
law 8419
subst 8417 871 1721 8418 8420
* 590 17
* 3671 1
* 5 758
= 8423 8424
spec 86 1 2848
spec 85 127 8426
spec 8425 17 8427
* 446 17
* 756 127
= 8430 590
spec 7027 1 7028
refl 8429
law 8433
subst 8431 446 590 8432 8434
= 1 8430
* 142 59
= 8194 8437
spec 8343 1 8344
spec 8438 17 8439
subst 8436 8429 8412 8440 8434
subst 8414 8429 8422 8435 8441
subst 8414 8422 8415 8428 8442
subst 8414 8415 8409 8421 8443
subst 8405 70 6301 7941 8407
subst 8411 8412 8409 8444 8445
subst 8410 8403 8409 8446 8407
* 1721 1
= 8315 1
* 17 590
= 8318 1
* 6301 127
* 7016 1
* 5 446
= 8453 8454
spec 85 17 8426
spec 8455 127 8456
* 70 127
= 8332 2902
refl 8458
law 8460
subst 8459 70 6301 7941 8461
= 1 8332
all 8438
spec 86 17 2848
spec 8464 1 8465
spec 8327 127 8466
subst 8463 8458 8450 8467 8461
subst 8451 8458 8452 8462 8468
subst 8451 8452 8409 8457 8469
* 17 446
= 8350 446
refl 8471
law 8473
subst 8472 446 590 8432 8474
* 7805 1
* 127 758
= 8476 8477
spec 8464 127 8465
spec 8478 1 8479
subst 8449 8471 8450 8475 8480
subst 8449 8450 8409 8470 8481
= 8308 64
refl 1675
law 8484
subst 8483 871 1721 8418 8485
subst 8402 8448 8409 8482 8486
subst 8402 8409 8403 8447 8487
subst 8402 8403 163 8408 8488
mp 1676 8401 8489
intro 8490
mp 8400 2848 8491
intro 8492
gen 8493
mp 705 2848 8494
intro 8495
dne 8496
intro 8497
gen 8498
gen 8499
gen 8500
mp 1683 8395 8501
intro 8502
= 8437 17
spec 4431 59 2848
* 255 69
= 8506 1
* 4917 5
= 8508 1
= 8508 64
refl 8194
law 8511
subst 8510 756 127 2848 8512
subst 8509 446 17 2848 8513
= 1 8508
* 255 70
= 8149 8516
* 666 1
* 392 59
= 8518 8519
all 8520
spec 86 142 2848
spec 8521 5 8522
spec 8517 1 8523
subst 8515 8194 8437 8524 8512
subst 8507 8194 17 8514 8525
mp 8504 8505 8526
intro 8527
mp 4433 2848 8528
intro 8529
gen 8530
mp 720 2848 8531
intro 8532
dne 8533
mp 2073 2848 8534
intro 8535
gen 8536
mp 720 2848 8537
intro 8538
dne 8539
intro 8540
intro 8541
gen 8542
gen 8543
gen 8544
mp 1674 8503 8545
intro 8546
imp 890 1484
all 8548
imp 8549 89
imp 845 8550
imp 8551 89
imp 8552 89
imp 1000 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 6535 8558
= 25 142
imp 8560 89
all 8561
imp 8562 89
imp 8563 1663
all 8564
spec 1666 5 2848
spec 8565 5 8566
spec 8559 1 8567
mp 6428 8568 6473
gen 8569
gen 8570
mp 1669 8547 8571
intro 8572
= 25 276
imp 8574 89
all 8575
imp 8576 89
imp 8577 1663
all 8578
all 8579
imp 1666 8580
all 8581
= 25 0
imp 8583 89
all 8584
imp 8585 89
imp 8586 1663
all 8587
all 8588
ind 1666
imp 934 1420
all 8591
imp 8592 89
imp 92 8593
imp 8594 89
imp 8595 89
imp 845 8596
imp 8597 89
spec 1661 1 2848
imp 6346 89
all 8600
imp 8601 89
imp 934 934
imp 845 8603
all 8604
imp 8605 89
imp 8602 8606
imp 8607 89
imp 8608 89
imp 706 8609
imp 8610 89
spec 733 5 2848
mp 8586 8612 2848
subst 1465 5 0 8613 5274
spec 1428 1 2848
subst 8611 0 5 8614 8615
mp 8598 8599 8616
intro 8617
intro 8618
gen 8619
gen 8620
mp 8589 8590 8621
imp 1444 1410
= 1447 17
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 941 8628
imp 8629 89
imp 996 8630
imp 8631 89
imp 8623 8632
imp 8633 89
imp 8634 89
all 8635
spec 1482 1 2848
spec 1481 5 8637
imp 1654 89
all 8639
imp 8640 89
imp 1532 89
all 8642
= 25 255
imp 8644 89
all 8645
imp 8646 89
imp 8647 1663
= 25 392
imp 8649 89
all 8650
imp 8651 89
imp 8652 1663
all 8653
spec 8654 1 2848
spec 8648 17 8655
= 7 253
imp 8657 89
all 8658
imp 8659 89
spec 829 1 2848
spec 828 127 8661
= 128 253
imp 8663 89
all 8664
imp 8665 89
imp 1062 201
imp 1634 8667
spec 5595 17 5596
spec 8668 276 8669
mp 8631 2848 2848
intro 8671
intro 8672
mp 8633 2848 8673
intro 8674
dne 8675
imp 6312 89
= 2 127
imp 8678 89
all 8679
imp 8680 89
spec 5616 17 5617
spec 112 17 2848
mp 8681 8682 8683
subst 206 0 17 2848 5621
mp 1444 2848 8685
intro 8686
mp 8677 8684 8687
mp 996 8676 8688
mp 941 2848 2848
intro 8690
intro 8691
mp 8629 8689 8692
intro 8693
dne 8694
mp 941 8670 8695
mp 8666 8696 2848
mp 8660 8662 8697
mp 886 8656 8698
imp 1701 1516
all 8700
imp 8701 89
imp 1000 8702
imp 8703 89
imp 8704 89
imp 890 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
spec 8708 1 2848
= 17 127
imp 8200 8712
= 457 255
imp 8714 89
all 8715
imp 8716 89
+ 604 127
= 8718 142
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 1574 8723
imp 8724 89
imp 8717 8725
imp 8726 89
imp 8713 8727
imp 8728 89
imp 1701 845
imp 1000 8730
all 8731
imp 8732 89
imp 890 8733
imp 8734 89
imp 8735 89
imp 934 8736
imp 8737 89
imp 8738 8707
imp 8729 8739
= 5 142
imp 8204 8741
= 457 392
imp 8743 89
all 8744
imp 8745 89
+ 668 17
= 8747 255
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 1109 8752
imp 8753 89
imp 8746 8754
imp 8755 89
imp 8742 8756
imp 8757 89
imp 3262 845
imp 934 8759
all 8760
imp 8761 89
imp 1701 8762
imp 8763 89
imp 8764 89
imp 845 8765
imp 8766 89
imp 3262 8730
all 8768
imp 8769 89
imp 890 8770
imp 8771 89
imp 8772 89
imp 1701 8773
imp 8774 89
imp 8767 8775
imp 8758 8776
all 8777
= 392 0
imp 8779 1629
= 457 491
imp 8781 89
all 8782
imp 8783 89
+ 2178 17
= 8785 127
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 542 8790
imp 8791 89
imp 8784 8792
imp 8793 89
imp 8780 8794
imp 8795 89
imp 3317 845
imp 934 8797
all 8798
imp 8799 89
imp 3262 8800
imp 8801 89
imp 8802 89
imp 845 8803
imp 8804 89
imp 3317 1493
all 8806
imp 8807 89
imp 934 8808
imp 8809 89
imp 8810 89
imp 3262 8811
imp 8812 89
imp 8805 8813
imp 8796 8814
all 8815
all 8816
spec 1659 127 2848
spec 8817 17 8818
spec 8778 5 8819
spec 8740 1 8820
mp 1646 8821 2848
mp 1532 8822 2848
mp 1654 8711 8823
intro 8824
mp 8710 2848 8825
intro 8826
gen 8827
mp 8643 8699 8828
intro 8829
dne 8830
mp 8641 2848 8831
intro 8832
gen 8833
mp 8636 8638 8834
intro 8835
dne 8836
mp 1663 2848 8837
intro 8838
subst 8611 0 5 7688 8615
mp 8598 8599 8840
intro 8841
mp 1663 2848 8842
intro 8843
mp 1798 8839 8844
intro 8845
dne 8846
intro 8847
gen 8848
gen 8849
intro 8850
gen 8851
mp 8582 8622 8852
mp 1667 8573 8853
intro 8854
imp 890 8730
all 8856
imp 8857 89
imp 890 8858
imp 8859 89
imp 8860 89
imp 1000 8861
imp 8862 89
imp 8863 8707
imp 1701 1484
all 8865
imp 8866 89
imp 845 8867
imp 8868 89
imp 8869 89
imp 890 8870
imp 8871 89
imp 934 8730
all 8873
imp 8874 89
imp 890 8875
imp 8876 89
imp 8877 89
imp 845 8878
imp 8879 89
imp 8872 8880
all 8881
spec 1504 17 2848
spec 8882 127 8883
spec 8864 1 8884
+ 142 604
= 613 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
+ 255 668
= 4434 8894
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8738 8863
imp 8901 8902
imp 890 8759
all 8904
imp 8905 89
imp 1701 8906
imp 8907 89
imp 8908 89
imp 1000 8909
imp 8910 89
imp 8911 8767
imp 4476 8912
all 8913
= 5153 4496
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 1000 8797
all 8922
imp 8923 89
imp 3262 8924
imp 8925 89
imp 8926 89
imp 934 8927
imp 8928 89
imp 8929 8805
imp 8921 8930
all 8931
all 8932
spec 1537 127 2848
spec 8933 5 8934
spec 8914 17 8935
spec 8903 1 8936
imp 8200 1445
+ 604 5
= 8939 142
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 1584 8944
imp 8945 89
imp 8717 8946
imp 8947 89
imp 8938 8948
imp 8949 89
= 2050 8894
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8950 8957
imp 1464 2215
= 1467 255
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 249 8964
imp 8965 89
imp 815 8966
imp 8967 89
imp 8959 8968
imp 8969 89
+ 392 446
= 445 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8970 8978
all 8979
spec 1626 17 2848
spec 8980 127 8981
spec 8958 5 8982
mp 1646 8983 2848
mp 8893 8937 8984
mp 1532 8985 2848
mp 1524 8885 8986
intro 8987
intro 8988
gen 8989
gen 8990
gen 8991
gen 8992
mp 1660 8855 8993
intro 8994
imp 1444 206
+ 163 1
= 8997 142
imp 8998 89
imp 1543 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 996 9004
imp 9005 89
imp 8996 9006
imp 9007 89
imp 9008 89
all 9009
= 1430 255
imp 9011 89
imp 941 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 815 9017
imp 9018 89
imp 1561 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
spec 1569 17 2848
spec 9024 5 9025
+ 255 758
= 757 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
spec 9032 1 2848
+ 5 70
+ 127 4716
= 9036 9037
spec 1618 0 2848
= 445 1
+ 163 17
= 9041 1
* 127 0
+ 142 9043
= 1 9044
= 9044 1
= 9044 143
mul0 17
law 9048
refl 9037
law 9050
subst 9047 4716 0 9049 9051
subst 9046 5109 127 5115 9052
subst 9045 9037 127 9053 9051
= 5 127
imp 1444 9055
+ 446 17
= 9057 142
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 1165 9062
imp 9063 89
imp 996 9064
imp 9065 89
imp 9056 9066
imp 9067 89
imp 1628 1464
= 162 255
imp 9070 89
imp 1584 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 882 9076
imp 9077 89
imp 9069 9078
imp 9079 89
imp 1628 2215
+ 758 5
= 9082 255
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 1543 9087
imp 9088 89
imp 882 9089
imp 9090 89
imp 9081 9091
imp 9092 89
imp 9093 8998
imp 9080 9094
imp 8200 1464
= 7 392
imp 9097 89
all 9098
imp 9099 89
= 5047 392
imp 9101 89
imp 9100 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 8717 9107
imp 9108 89
imp 9096 9109
imp 9110 89
imp 8200 2234
= 8939 392
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 1584 9117
imp 9118 89
imp 8717 9119
imp 9120 89
imp 9112 9121
imp 9122 89
imp 9123 1586
imp 9111 9124
all 9125
= 1544 491
imp 9127 89
imp 1543 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 996 9133
imp 9134 89
imp 1539 9135
imp 9136 89
imp 1444 3263
= 1447 491
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 941 9143
imp 9144 89
imp 996 9145
imp 9146 89
imp 9138 9147
imp 9148 89
= 1430 392
imp 9149 9150
imp 9137 9151
all 9152
all 9153
spec 1614 127 2848
spec 9154 17 9155
spec 9126 1 9156
spec 9095 5 9157
mp 9008 9158 2848
mp 9068 9159 2848
subst 9042 127 9037 9054 9160
+ 6301 5
= 1 9041
= 9041 42
refl 1467
law 9165
subst 9164 70 6301 7941 9166
subst 9163 1467 9162 9167 9166
+ 5 6301
= 25 42
spec 15 5 2848
spec 9170 6301 9171
= 445 25
refl 9036
law 9174
subst 9173 70 6301 7941 9175
subst 9040 9169 9162 9172 9176
subst 9040 9162 1467 9168 9177
subst 9040 1467 9037 9161 9178
mp 9038 9039 9179
intro 9180
mp 1620 9035 9181
intro 9182
mp 9034 2848 9183
intro 9184
gen 9185
mp 9010 9026 9186
intro 9187
dne 9188
intro 9189
gen 9190
gen 9191
gen 9192
mp 1627 8995 9193
intro 9194
imp 1628 1444
= 6398 255
imp 9197 89
imp 1584 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 882 9203
imp 9204 89
imp 9196 9205
imp 9206 89
imp 9093 1548
imp 9207 9208
imp 882 9209
imp 9123 1589
imp 9111 9211
imp 8717 9212
all 9213
imp 9150 89
imp 941 9215
imp 9216 89
imp 9149 9217
imp 9137 9218
imp 996 9219
all 9220
all 9221
spec 1608 127 2848
spec 9222 17 9223
spec 9214 5 9224
spec 9210 1 9225
mp 996 9226 8688
mp 1555 9227 2848
mp 1458 9228 2848
mp 1431 2848 2848
intro 9230
intro 9231
mp 1433 9229 9232
intro 9233
dne 9234
mp 1431 2848 9235
intro 9236
= 961 1
mp 1446 2848 2848
intro 9239
intro 9240
mp 1457 2848 9241
intro 9242
dne 9243
mp 1444 9244 2848
spec 3 1 2848
= 961 13
* 0 5
spec 49 5 2848
= 871 6301
subst 9250 17 0 2848 7834
subst 6477 9248 0 9249 9251
refl 1430
law 9253
subst 9247 69 0 9252 9254
subst 9238 2 1 9246 9255
subst 9238 1 127 9245 9256
mp 1431 2848 9257
intro 9258
mp 1684 9237 9259
intro 9260
dne 9261
intro 9262
intro 9263
gen 9264
gen 9265
gen 9266
gen 9267
mp 1615 9195 9268
intro 9269
mp 1552 2848 2848
intro 9271
intro 9272
mp 1554 2848 9273
intro 9274
dne 9275
mp 996 9276 2848
= 961 142
imp 9278 89
imp 1634 9279
imp 9280 89
= 1635 255
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 1634 9286
imp 9287 89
imp 1574 9283
imp 9289 89
+ 4065 1
= 9291 392
imp 9292 89
imp 9100 9293
imp 9294 89
imp 1629 89
imp 3934 9296
+ 1575 5
= 9298 255
imp 9299 89
imp 1014 9300
imp 9301 89
= 416 392
imp 9303 89
all 9304
imp 9305 89
+ 4065 17
= 9307 392
imp 9308 89
imp 9306 9309
imp 9310 89
+ 602 1
= 9312 392
imp 9313 89
imp 9100 9314
imp 9315 89
= 142 5
imp 9317 1592
imp 9318 89
imp 9316 9319
imp 9311 9320
= 254 491
imp 9322 89
all 9323
imp 9324 89
+ 2147 127
= 9326 491
imp 9327 89
imp 9325 9328
imp 9329 89
= 7 491
imp 9331 89
all 9332
imp 9333 89
+ 666 1
= 9335 491
imp 9336 89
imp 9334 9337
imp 9338 89
imp 3934 89
imp 2891 9340
imp 9341 89
imp 9339 9342
imp 9330 9343
all 9344
= 416 543
imp 9346 89
all 9347
imp 9348 89
* 491 392
+ 9350 17
= 9351 543
imp 9352 89
imp 9349 9353
imp 9354 89
= 7 543
imp 9356 89
all 9357
imp 9358 89
+ 4361 1
= 9360 543
imp 9361 89
imp 9359 9362
imp 9363 89
= 392 5
imp 9365 1592
imp 9366 89
imp 9364 9367
imp 9355 9368
all 9369
all 9370
= 416 1148
imp 9372 89
all 9373
imp 9374 89
* 543 127
+ 9376 17
= 9377 1148
imp 9378 89
imp 9375 9379
imp 9380 89
= 7 1148
imp 9382 89
all 9383
imp 9384 89
+ 4378 1
= 9386 1148
imp 9387 89
imp 9385 9388
imp 9389 89
imp 9390 1594
imp 9381 9391
all 9392
all 9393
all 9394
= 1576 2292
imp 9396 89
imp 1574 9397
imp 9398 89
= 1585 2292
imp 9400 89
imp 1584 9401
imp 9402 89
imp 9403 1594
imp 9399 9404
all 9405
all 9406
all 9407
all 9408
spec 1601 255 2848
spec 9409 142 9410
spec 9395 127 9411
spec 9371 5 9412
spec 9345 1 9413
spec 9321 17 9414
mp 9302 9415 2848
mp 9290 9416 2848
mp 1629 2848 2848
intro 9418
intro 9419
mp 9297 9417 9420
intro 9421
dne 9422
subst 9295 5 17 9423 2848
intro 9424
mp 1574 2848 2848
mp 9282 9426 2848
intro 9427
mp 9290 9425 9428
mp 1580 2848 9429
intro 9430
gen 9431
mp 9284 2848 9432
intro 9433
dne 9434
intro 9435
mp 9285 2848 2848
intro 9437
intro 9438
mp 9287 2848 9439
intro 9440
dne 9441
mp 9285 9436 9442
intro 9443
mp 1634 2848 2848
intro 9445
intro 9446
mp 9287 2848 9447
intro 9448
dne 9449
mp 1634 9444 9450
intro 9451
imp 1628 8741
imp 882 9288
imp 9454 89
imp 9453 9455
mp 9454 2848 2848
intro 9457
intro 9458
mp 9456 2848 9459
intro 9460
dne 9461
mp 882 9462 2848
mp 9288 9452 9463
intro 9464
mp 1545 2848 2848
intro 9466
intro 9467
mp 1547 2848 9468
intro 9469
dne 9470
mp 1545 9465 9471
intro 9472
mp 1543 2848 2848
intro 9474
intro 9475
mp 1547 2848 9476
intro 9477
dne 9478
mp 1543 9473 9479
intro 9480
mp 1548 9481 2848
mp 9281 2848 9482
intro 9483
gen 9484
mp 1550 9277 9485
intro 9486
dne 9487
intro 9488
intro 9489
intro 9490
gen 9491
gen 9492
gen 9493
gen 9494
mp 1609 9270 9495
intro 9496
= 255 208
imp 9498 89
all 9499
spec 860 142 2848
= 457 276
imp 9502 89
all 9503
imp 9504 89
= 457 253
imp 9506 89
all 9507
imp 9508 89
imp 6123 819
imp 9509 9510
spec 6324 183 6325
spec 9511 142 9512
imp 112 461
spec 190 0 2848
spec 9514 17 9515
mp 8681 9516 8683
mp 9505 9513 9517
intro 9426
intro 9519
mp 1579 2848 9520
intro 9521
dne 9522
mp 1574 9518 9523
mp 8717 9501 9524
= 142 17
imp 1590 89
imp 9526 9527
imp 9528 89
= 254 6
imp 9530 89
all 9531
imp 9532 89
* 208 142
+ 9534 127
= 9535 392
imp 9536 89
imp 9533 9537
imp 9538 89
* 208 17
+ 9540 5
= 9541 392
imp 9542 89
imp 188 9543
imp 9544 89
= 128 255
imp 9546 89
all 9547
imp 9548 89
= 6557 5
imp 9550 89
all 9551
imp 9552 89
= 8 392
imp 9554 89
all 9555
imp 9556 89
= 255 1
imp 9557 9558
imp 9553 9559
spec 229 142 2848
spec 9560 17 9561
* 6 127
+ 9563 17
= 9564 491
+ 58 142
= 9566 491
imp 9567 886
imp 9565 9568
imp 6242 9569
= 254 276
imp 9571 89
all 9572
imp 9573 89
* 183 5
+ 9575 127
= 9576 543
* 183 1
+ 9578 255
= 9579 543
imp 9580 219
imp 9577 9581
imp 9574 9582
all 9583
= 2241 253
imp 9585 89
all 9586
imp 9587 89
+ 6981 142
= 9589 1148
= 282 1148
imp 9591 219
imp 9590 9592
imp 9588 9593
all 9594
all 9595
= 262 2292
= 265 2292
imp 9598 219
imp 9597 9599
imp 260 9600
all 9601
all 9602
all 9603
= 262 2298
= 265 2298
imp 9606 219
imp 9605 9607
imp 260 9608
all 9609
all 9610
all 9611
all 9612
spec 274 392 2848
spec 9613 1 9614
spec 9604 5 9615
spec 9596 127 9616
spec 9584 17 9617
spec 9570 142 9618
mp 188 9619 2848
mp 9542 9620 2848
mp 9536 9621 2848
mp 6453 9562 9622
= 2241 183
imp 9624 89
all 9625
imp 9626 89
* 6 255
+ 9628 142
= 9629 491
+ 58 17
= 9631 491
imp 9632 9557
imp 9630 9633
imp 9627 9634
= 3033 276
imp 9636 89
all 9637
imp 9638 89
+ 9575 255
= 9640 543
+ 9578 127
= 9642 543
imp 9643 219
imp 9641 9644
imp 9639 9645
all 9646
= 7230 253
imp 9648 89
all 9649
imp 9650 89
+ 6981 392
= 9652 1148
imp 9653 9592
imp 9651 9654
all 9655
all 9656
spec 9604 127 9615
spec 9657 5 9658
spec 9647 142 9659
spec 9635 17 9660
mp 9533 9661 2848
mp 9536 9662 2848
mp 9542 9663 2848
mp 9549 9623 9664
mp 9526 2848 9665
+ 9534 5
= 9535 9667
= 2884 42
imp 9669 9526
spec 2893 5 2894
spec 9670 9534 9671
= 9629 1
= 491 1
= 9564 9631
refl 142
law 9676
subst 2234 142 17 9665 9677
refl 9541
law 9679
subst 9675 17 142 9678 9680
= 1 9564
subst 9682 9541 392 2848 9680
subst 9674 9541 9667 9681 9683
subst 9673 392 9667 9684 2848
mp 9668 9672 9685
mp 1590 9666 9686
intro 9687
intro 9688
mp 9542 2848 2848
intro 9690
intro 9691
mp 9544 2848 9692
intro 9693
dne 9694
mp 9542 9689 9695
intro 9696
mp 188 2848 2848
intro 9698
intro 9699
mp 9544 2848 9700
intro 9701
dne 9702
mp 188 9697 9703
intro 9704
+ 590 17
= 9706 491
imp 9707 89
imp 5592 9708
imp 9709 89
subst 9710 255 208 2848 2848
mp 9545 9705 9711
intro 9712
mp 9536 2848 2848
intro 9714
intro 9715
mp 9538 2848 9716
intro 9717
dne 9718
mp 9536 9713 9719
intro 9720
mp 9533 2848 2848
intro 9722
intro 9723
mp 9538 2848 9724
intro 9725
dne 9726
mp 9533 9721 9727
intro 9728
+ 2907 142
= 9730 491
imp 9731 89
imp 6066 9732
imp 9733 89
subst 9734 255 208 2848 2848
mp 9539 9729 9735
mp 9529 2848 9736
intro 9737
gen 9738
mp 9500 9525 9739
intro 9740
dne 9741
intro 9742
intro 9743
gen 9744
gen 9745
gen 9746
gen 9747
gen 9748
gen 9749
mp 1602 9497 9750
intro 9751
= 1430 142
imp 9753 89
imp 941 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 819 9762
spec 1442 5 2848
spec 9763 1 9764
mp 819 9765 5625
imp 9010 89
imp 1628 206
imp 1589 89
all 9769
imp 9770 89
imp 882 9771
imp 9772 89
imp 9768 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
spec 9776 5 2848
imp 1548 9207
imp 1589 9111
all 9781
imp 9217 9137
all 9783
all 9784
spec 1559 127 2848
spec 9785 17 9786
spec 9782 5 9787
spec 9780 1 9788
mp 1434 9789 2848
mp 1555 9779 9790
intro 9791
mp 9778 2848 9792
intro 9793
gen 9794
mp 1436 2848 9795
intro 9796
dne 9797
mp 9767 2848 9798
intro 9799
gen 9800
mp 1439 9766 9801
intro 9802
dne 9803
mp 1568 2848 9804
intro 9805
= 0 0
imp 206 9807
+ 4700 1
= 9809 17
imp 9810 89
imp 249 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 819 9816
imp 9817 89
imp 9808 9818
imp 9819 89
spec 1566 0 2848
intro 5621
mp 9808 2848 9822
spec 6313 1 6314
mp 819 9824 2848
mp 5613 9825 5738
intro 9826
dne 9827
intro 9828
mp 9817 9823 9829
intro 9830
mp 9820 9821 9831
intro 9832
mp 1568 2848 9833
intro 9834
mp 207 9806 9835
intro 9836
dne 9837
gen 9838
gen 9839
mp 1570 9752 9840
intro 9841
= 457 183
imp 9843 89
all 9844
imp 9845 89
imp 201 819
imp 9846 9847
spec 6324 208 6325
spec 9848 17 9849
spec 9514 1 9515
mp 112 9851 5600
mp 461 9850 9852
mp 1433 2848 8692
intro 9854
dne 9855
mp 941 9853 9856
mp 996 6315 9857
mp 6312 9858 6334
intro 9859
dne 9860
intro 9861
mp 1539 2848 9862
spec 1549 1 2848
mp 1434 9864 2848
intro 9865
intro 9866
mp 1552 9863 9867
intro 9868
intro 9869
gen 9870
gen 9871
gen 9872
gen 9873
mp 1560 9842 9874
intro 9875
+ 127 69
+ 0 70
= 9877 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
spec 754 1 2848
spec 753 5 9886
+ 142 69
= 9888 9878
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
+ 142 70
= 9877 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
+ 142 163
+ 255 446
= 9904 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
+ 255 163
= 9913 447
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
= 9904 447
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9920 9927
imp 9912 9928
+ 255 756
= 9930 768
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
= 9930 759
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 766 9944
imp 9937 9945
all 9946
spec 633 1 2848
spec 632 5 9948
spec 9947 17 9949
spec 9929 0 9950
+ 127 70
= 9888 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
= 445 9905
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9920 9966
spec 778 1 2848
spec 777 17 9968
spec 9967 5 9969
= 667 678
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 9920
imp 2866 9978
imp 4485 766
imp 2875 9980
all 9981
spec 1514 1 2848
spec 1513 127 9983
spec 9982 17 9984
spec 9979 5 9985
mp 1521 2848 2848
intro 9987
intro 9988
mp 1523 2848 9989
intro 9990
dne 9991
mp 1000 2848 2848
intro 9993
intro 9994
mp 1520 9992 9995
intro 9996
dne 9997
mp 1000 9986 9998
mp 612 9999 2848
mp 9959 9970 10000
mp 9903 9951 10001
spec 716 1 2848
spec 715 17 10003
mp 934 2848 2848
intro 10005
intro 10006
mp 1523 2848 10007
intro 10008
dne 10009
mp 934 10004 10010
mp 9895 10002 10011
mp 9885 9887 10012
mp 845 2848 10013
mp 1000 2848 9998
imp 1701 934
imp 890 10016
all 10017
imp 10018 89
imp 2866 10019
imp 10020 89
imp 10021 89
imp 2862 10022
mp 10021 2848 2848
intro 10024
intro 10025
mp 10023 2848 10026
intro 10027
dne 10028
mp 10018 2848 2848
intro 10030
intro 10031
mp 10020 10029 10032
intro 10033
dne 10034
spec 10017 1 10035
+ 255 69
= 10037 9878
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
spec 753 127 9886
= 10037 9896
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
+ 392 163
= 10053 9905
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
= 10053 447
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 9920 10067
imp 10060 10068
+ 491 756
= 10070 768
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
= 10070 759
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 766 10084
imp 10077 10085
all 10086
spec 632 127 9948
spec 10087 17 10088
spec 10069 0 10089
+ 255 70
= 9888 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
spec 9967 127 9969
imp 4492 9920
imp 3461 10100
imp 4512 766
imp 3481 10102
all 10103
spec 1513 142 9983
spec 10104 17 10105
spec 10101 127 10106
mp 890 10107 2848
+ 392 4361
= 10109 4478
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
+ 392 2178
= 4362 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10116 10124
spec 4572 127 4573
spec 10125 17 10126
mp 676 10127 2848
mp 8901 10108 10128
mp 10098 10099 10129
mp 10052 10090 10130
mp 934 10004 2848
mp 9895 10131 10132
mp 10044 10045 10133
mp 1000 10036 10134
mp 890 10135 2848
intro 10136
intro 10137
gen 10138
mp 1526 10015 10139
intro 10140
mp 1529 10014 10141
intro 10142
intro 10143
intro 10144
gen 10145
gen 10146
gen 10147
gen 10148
mp 1538 9876 10149
intro 10150
+ 127 668
= 4434 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
+ 142 2178
= 4468 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
+ 255 2387
= 4495 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
* 491 871
+ 255 10176
= 10177 10160
imp 10178 89
all 10179
imp 10180 89
spec 10173 69 2848
* 392 69
+ 142 10183
* 392 70
+ 127 10185
= 10184 10186
spec 10179 70 2848
= 10177 1
* 5276 5
+ 142 10190
* 5285 17
+ 255 10192
= 10193 1
+ 255 5276
= 10195 1
= 4434 1
+ 127 8155
* 5285 5
+ 142 10199
= 10200 1
* 1 4939
+ 10202 127
* 491 163
+ 142 10204
= 1 10205
= 10205 1
+ 127 10202
spec 2930 10202 2931
= 10205 143
= 10204 1
* 392 6301
* 491 7016
= 10213 1
* 1 5276
* 5 5285
= 10216 59
* 1 491
= 2178 10218
spec 66 392 2848
spec 10219 17 10220
refl 10215
law 10222
subst 10217 5276 4939 10221 10223
* 1 392
* 10225 17
* 492 1
* 5 2178
= 10227 10228
spec 85 392 8426
spec 10229 17 10230
* 668 17
* 4361 127
= 10233 590
spec 10219 1 10220
refl 10232
law 10236
subst 10234 668 10225 10235 10237
= 1 10233
* 4361 1
* 491 59
= 10240 10241
* 4378 1
* 543 59
= 10243 10244
all 10245
spec 86 392 2848
spec 10246 1 10247
spec 10242 17 10248
subst 10239 10232 10212 10249 10237
subst 10214 10232 10226 10238 10250
subst 10214 10226 10215 10231 10251
subst 10214 10215 10202 10224 10252
= 10204 2178
refl 10185
law 10255
subst 10254 70 6301 7941 10256
subst 10211 10212 10202 10253 10257
refl 10186
law 10259
subst 10210 10185 10202 10258 10260
subst 10207 10208 10203 10209 10261
subst 10206 10186 10203 10262 10260
= 10200 143
= 10199 1
* 4939 1
* 127 491
* 10267 5
= 10268 1
* 17 10225
* 127 492
= 10271 1
* 6301 392
spec 8455 392 8456
* 70 392
* 163 491
= 10276 10218
refl 10275
law 10278
subst 10277 70 6301 7941 10279
= 1 10276
spec 8327 392 8466
subst 10281 10275 10270 10282 10279
subst 10272 10275 10273 10280 10283
subst 10272 10273 10202 10274 10284
* 17 668
* 127 4361
= 10287 446
refl 10286
law 10289
subst 10288 668 10225 10235 10290
* 10267 1
* 127 2178
= 10292 10293
spec 8464 392 8465
spec 10294 1 10295
subst 10269 10286 10270 10291 10296
subst 10269 10270 10202 10285 10297
= 10199 64
refl 8155
law 10300
subst 10299 5276 4939 10221 10301
subst 10265 10266 10202 10298 10302
refl 10198
law 10304
subst 10264 8155 10202 10303 10305
subst 10201 10208 10203 10209 10306
subst 10201 10203 10186 10263 10307
+ 142 64
= 4434 10309
= 1 5285
refl 5276
law 10312
subst 10311 5276 255 2848 10313
refl 605
law 10315
subst 10310 255 5276 10314 10316
subst 10197 10198 10186 10308 10317
subst 10196 605 10186 10318 2848
+ 255 6301
= 10193 10320
refl 10191
law 10322
subst 10321 5276 255 2848 10323
subst 10194 603 10186 10319 10324
* 5 4939
+ 10326 142
= 1 10193
+ 142 10326
spec 5087 10326 5088
= 10193 5086
= 10192 1
* 4939 5
* 10267 17
= 10334 1
* 17 393
* 17 491
* 127 10337
= 10338 1
* 6298 392
= 8448 8471
spec 8328 17 8329
spec 10341 392 10342
* 69 392
* 871 491
= 10345 10218
refl 10344
law 10347
subst 10346 69 6298 7827 10348
= 1 10345
= 1675 8403
spec 8464 5 8465
spec 10351 392 10352
subst 10350 10344 10336 10353 10348
subst 10339 10344 10340 10349 10354
subst 10339 10340 10326 10343 10355
* 17 666
* 491 17
* 127 10358
= 10359 446
spec 10219 5 10220
refl 10357
law 10362
subst 10360 666 393 10361 10363
spec 10294 5 10295
subst 10335 10357 10336 10364 10365
subst 10335 10336 10326 10356 10366
= 10192 6301
refl 10190
law 10369
subst 10368 5276 4939 10221 10370
subst 10332 10333 10326 10367 10371
subst 10331 10190 10326 10372 10323
subst 10194 10329 10327 10330 10373
subst 10328 10191 10327 10374 10323
= 10177 5086
= 10176 1
* 392 6298
* 491 1721
= 10379 1
* 5 5276
* 17 5285
= 10382 70
refl 10381
law 10384
subst 10383 5276 4939 10221 10385
* 393 17
* 10337 1
* 17 2178
= 10388 10389
spec 8328 392 8329
spec 10390 17 10391
* 666 17
* 10358 127
= 10394 590
refl 10393
law 10396
subst 10395 666 393 10361 10397
= 1 10394
* 10358 1
* 491 70
= 10400 10401
spec 10246 5 10247
spec 10402 17 10403
subst 10399 10393 10378 10404 10397
subst 10380 10393 10387 10398 10405
subst 10380 10387 10381 10392 10406
subst 10380 10381 10326 10386 10407
= 10176 2178
refl 10183
law 10410
subst 10409 69 6298 7827 10411
subst 10377 10378 10326 10408 10412
refl 10184
law 10414
subst 10376 10183 10326 10413 10415
subst 10189 10329 10327 10330 10416
subst 10189 10327 10191 10375 10417
subst 10189 10191 10186 10325 10418
mp 10187 10188 10419
intro 10420
mp 10181 10182 10421
intro 10422
mp 10175 2848 10423
intro 10424
gen 10425
mp 608 2848 10426
intro 10427
dne 10428
mp 10167 2848 10429
intro 10430
gen 10431
mp 611 2848 10432
intro 10433
dne 10434
mp 10159 2848 10435
intro 10436
gen 10437
mp 1508 2848 10438
intro 10439
dne 10440
intro 10441
intro 10442
gen 10443
gen 10444
gen 10445
gen 10446
mp 1515 10151 10447
intro 10448
mp 1489 2848 2848
intro 10450
intro 10451
mp 1491 2848 10452
intro 10453
dne 10454
mp 1488 10455 5523
intro 10456
dne 10457
mp 845 2848 10458
mp 1491 2848 10007
intro 10460
dne 10461
mp 934 2848 10462
imp 1000 934
imp 890 10464
all 10465
imp 10466 89
imp 5507 10467
imp 10468 89
imp 10469 89
imp 2862 10470
mp 10469 2848 2848
intro 10472
intro 10473
mp 10471 2848 10474
intro 10475
dne 10476
mp 10466 2848 2848
intro 10478
intro 10479
mp 10468 10477 10480
intro 10481
dne 10482
spec 10465 1 10483
mp 1000 10484 2848
mp 934 10485 2848
intro 10486
intro 10487
gen 10488
mp 1495 10463 10489
intro 10490
mp 1498 10459 10491
intro 10492
intro 10493
gen 10494
gen 10495
gen 10496
mp 1505 10449 10497
intro 10498
imp 1458 89
all 10500
imp 10501 89
imp 9093 89
all 10503
imp 10504 89
spec 10503 1 2848
imp 1548 9093
imp 1589 9123
all 10508
imp 9217 9149
all 10510
all 10511
spec 1462 127 2848
spec 10512 17 10513
spec 10509 5 10514
spec 10507 1 10515
mp 1434 10516 2848
mp 1458 10506 10517
intro 10518
mp 10505 2848 10519
intro 10520
gen 10521
mp 1436 2848 10522
intro 10523
dne 10524
mp 10502 2848 10525
intro 10526
gen 10527
mp 1439 9766 10528
intro 10529
dne 10530
mp 1481 2848 10531
intro 10532
= 5 5
imp 206 10534
+ 59 17
= 10536 17
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 201 10541
imp 10542 89
imp 819 10543
imp 10544 89
imp 10535 10545
imp 10546 89
spec 1479 5 2848
intro 5274
mp 10535 2848 10549
mp 10544 10550 9829
intro 10551
mp 10547 10548 10552
intro 10553
mp 1481 2848 10554
intro 10555
mp 207 10533 10556
intro 10557
dne 10558
gen 10559
gen 10560
mp 1483 10499 10561
intro 10562
mp 1446 2848 9862
mp 941 2848 9856
spec 1449 5 2848
mp 1433 2848 9232
intro 10567
dne 10568
mp 1431 10566 10569
intro 10570
mp 1451 10565 10571
intro 10572
intro 10573
mp 1455 10564 10574
intro 10575
intro 10576
gen 10577
gen 10578
gen 10579
gen 10580
mp 1463 10563 10581
intro 10582
spec 860 1 2848
mp 819 10584 2848
imp 9004 89
all 10586
imp 10587 89
imp 9017 89
all 10589
imp 10590 89
subst 1465 5 208 2848 5274
+ 9578 5
= 10593 142
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 5564 10598
imp 10599 89
imp 10600 89
all 10601
spec 473 1 2848
spec 472 17 10603
+ 6981 1
= 10605 255
imp 10606 89
imp 8660 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
= 7 256
imp 10616 89
all 10617
imp 10618 89
+ 261 1
= 10620 392
imp 10621 89
imp 10619 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
spec 10628 1 2848
imp 280 10595
imp 10632 89
spec 10610 5 2848
mp 280 2848 2848
mp 10594 10635 2848
intro 10636
mp 10633 10634 10637
intro 10638
mp 10612 10631 10639
intro 10640
mp 10630 2848 10641
intro 10642
gen 10643
mp 10596 2848 10644
intro 10645
dne 10646
intro 10647
mp 10597 2848 2848
intro 10649
intro 10650
mp 10599 2848 10651
intro 10652
dne 10653
mp 10597 10648 10654
intro 10655
mp 5564 2848 2848
intro 10657
intro 10658
mp 10599 2848 10659
intro 10660
dne 10661
mp 5564 10656 10662
intro 10663
mp 10600 10664 2848
mp 10615 2848 10665
intro 10666
gen 10667
mp 10602 10604 10668
intro 10669
dne 10670
subst 10591 208 5 10592 10671
mp 10588 2848 10672
intro 10673
gen 10674
mp 211 10585 10675
intro 10676
dne 10677
intro 10678
gen 10679
gen 10680
mp 1443 10583 10681
intro 10682
mp 102 2848 8265
mp 92 2848 5716
intro 2848
intro 10686
gen 10687
mp 1422 10685 10688
intro 10689
mp 1425 10684 10690
intro 10691
gen 10692
mp 1429 10683 10693
intro 10694
mp 1408 5643 6227
mp 5468 10696 5647
intro 10697
spec 1403 1 2848
mp 1402 10699 2848
mp 441 10698 10700
intro 10701
intro 10702
gen 10703
mp 1419 10695 10704
intro 10705
spec 1397 1 2848
spec 1396 51 10707
mp 1402 10708 2848
mp 97 10709 7971
intro 10710
gen 10711
mp 1404 10706 10712
intro 10713
imp 841 1591
imp 136 10715
spec 229 5 2848
spec 10716 1 10717
imp 207 136
imp 742 10719
spec 1387 5 2848
spec 10720 1 10721
mp 706 10722 2848
mp 207 10723 2848
mp 123 10718 10724
mp 1798 7702 2848
mp 219 10725 10726
mp 119 2848 10727
intro 10728
subst 119 0 5 7688 2848
intro 10730
= 48 17
imp 10732 89
all 10733
imp 10734 89
spec 1393 5 2848
subst 934 1 0 2848 2848
mp 10735 10736 10737
mp 1464 10731 10738
subst 1410 1 5 10739 5646
mp 119 2848 10740
intro 10741
mp 207 10729 10742
intro 10743
dne 10744
mp 119 2848 10745
intro 10746
subst 1591 0 1 5738 2848
intro 10748
mp 206 10749 7756
mp 119 2848 10750
intro 10751
mp 1798 10747 10752
intro 10753
dne 10754
intro 10755
intro 10756
gen 10757
gen 10758
mp 1398 10714 10759
intro 10760
spec 49 1 2848
= 1 9248
refl 48
law 10764
subst 10763 48 5 2848 10765
subst 1591 48 0 10762 10766
mp 1464 2848 10767
intro 10768
gen 10769
mp 1391 2848 10770
intro 10771
dne 10772
intro 10773
gen 10774
mp 1394 10761 10775
intro 10776
= 8997 17
imp 10778 89
all 10779
imp 10780 89
= 128 163
imp 10782 89
all 10783
imp 10784 89
= 143 161
imp 10786 89
all 10787
imp 10788 89
= 162 5
imp 10790 89
all 10791
imp 10792 89
imp 10793 1062
imp 10789 10794
= 5086 17
imp 10796 89
all 10797
imp 10798 89
= 5086 5
imp 10800 89
all 10801
imp 10802 89
imp 123 10803
imp 10799 10804
all 10805
spec 140 17 2848
spec 10806 70 10807
spec 10795 5 10808
= 143 756
imp 10810 89
all 10811
imp 10812 89
imp 819 10813
spec 836 17 2848
spec 10814 1 10815
mp 819 10816 5625
mp 10785 10809 10817
= 163 1
imp 10819 10793
spec 125 70 2848
spec 10820 5 10821
mp 703 10822 2848
mp 10781 10818 10823
intro 10824
= 163 446
subst 10826 1 0 2848 7943
subst 10819 4716 0 9049 10827
subst 7940 70 5 2848 7943
subst 1591 70 0 10828 10829
mp 1464 2848 10830
intro 10831
mp 207 10825 10832
mp 132 2848 10833
intro 10834
gen 10835
mp 705 2848 10836
intro 10837
dne 10838
intro 10839
intro 10840
gen 10841
gen 10842
mp 1388 10777 10843
intro 10844
* 543 486
= 184 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 1279
all 10851
all 10852
* 392 253
s 10854
* 10855 5
s 10856
= 416 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 127
= 17 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
imp 10870 89
imp 10853 10871
imp 10872 89
imp 10873 89
imp 387 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 538 10882
all 10883
imp 1379 10884
all 10885
* 491 0
= 184 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 559
all 10892
all 10893
* 255 0
s 10895
* 10896 5
s 10897
= 416 10898
imp 10899 89
all 10900
imp 10901 89
* 1 10898
+ 10903 127
= 17 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10902 10909
imp 10910 89
imp 10911 89
imp 10894 10912
imp 10913 89
imp 10914 89
imp 387 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 440 10923
all 10924
ind 1379
* 543 0
= 184 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 1279
all 10932
all 10933
* 392 0
s 10935
* 10936 5
s 10937
= 416 10938
imp 10939 89
all 10940
imp 10941 89
* 1 10938
+ 10943 127
= 17 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10942 10949
imp 10950 89
imp 10951 89
imp 10934 10952
imp 10953 89
imp 10954 89
imp 387 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
subst 1410 1 51 3550 5646
imp 1014 1279
all 10965
all 10966
s 6981
= 372 10968
imp 10969 89
all 10970
imp 10971 89
* 1 10968
+ 10973 51
= 17 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10972 10979
imp 10980 89
imp 10981 89
imp 10967 10982
imp 10983 89
imp 10984 89
imp 387 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
= 1 9043
refl 4716
law 10995
subst 10994 4716 0 9049 10996
spec 810 127 2848
subst 10993 0 4716 10997 10998
subst 10963 51 1 10964 10999
intro 11000
gen 11001
mp 10925 10926 11002
* 1148 3034
= 184 11004
imp 11005 89
all 11006
imp 11007 89
imp 11008 3290
all 11009
all 11010
* 491 256
s 11012
* 11013 5
s 11014
= 254 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 142
= 17 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
imp 11028 89
imp 11011 11029
imp 11030 89
imp 11031 89
imp 387 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
* 2292 2359
= 184 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 2314
all 11046
all 11047
s 10846
* 11049 5
s 11050
= 416 11051
imp 11052 89
all 11053
imp 11054 89
* 1 11051
+ 11056 127
= 17 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 11055 11062
imp 11063 89
imp 11064 89
imp 11048 11065
imp 11066 89
imp 11067 89
imp 387 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
subst 1465 5 590 2848 5274
imp 1014 2314
all 11078
all 11079
s 8004
+ 11081 1
= 11082 10968
imp 11083 89
all 11084
imp 11085 89
+ 10973 8004
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11086 11092
imp 11093 89
imp 11094 89
imp 11080 11095
imp 11096 89
imp 11097 89
imp 387 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
+ 161 142
* 142 183
+ 1302 255
= 11109 1
+ 1716 142
* 255 276
= 1 11112
= 11112 1
+ 51 17
* 142 11115
* 255 2881
= 11117 1
+ 142 1716
spec 5087 1716 5088
+ 7886 161
* 255 51
+ 11122 1302
= 11123 1
+ 142 161
+ 255 1302
= 11126 5086
refl 11125
law 11128
subst 11127 161 1716 8311 11129
+ 1 1302
= 11123 11131
spec 53 142 2848
refl 11121
law 11134
subst 11132 7886 142 11133 11135
subst 11124 11125 11119 11130 11136
* 255 457
+ 11122 604
= 11138 11139
spec 4997 51 4998
spec 11140 17 11141
subst 11118 11121 11119 11137 11142
subst 11118 11119 11111 11120 11143
= 11112 604
= 276 1
+ 1 127
= 128 11147
spec 15 17 2848
spec 11148 51 11149
= 1 2278
= 2278 1
+ 17 0
s 11153
= 5110 208
add0 17
law 11156
refl 11154
law 11158
subst 11155 11153 17 11157 11159
addS 17 0
law 11161
subst 11152 11154 183 11160 11162
refl 2515
law 11164
subst 11151 2515 183 11163 11165
subst 11146 2515 11115 11150 11166
refl 11108
law 11168
subst 11145 183 11115 11167 11169
subst 11114 11116 11111 11144 11170
subst 11113 11108 11111 11171 11169
= 11109 2889
refl 11107
law 11174
subst 11173 161 1716 8311 11175
subst 11110 11111 11108 11172 11176
imp 2355 4110
imp 11178 89
imp 11179 89
imp 387 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
* 2292 543
+ 11189 2292
= 184 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 2314
all 11195
all 11196
s 1575
+ 11198 1
+ 1341 543
s 11200
* 11201 5
s 11202
= 11199 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 1575
= 17 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
imp 11216 89
imp 11197 11217
imp 11218 89
imp 11219 89
imp 387 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11188 11228
imp 1109 2426
all 11230
all 11231
imp 11232 1186
imp 11233 89
imp 11234 89
imp 387 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
* 2298 1148
+ 11244 392
= 184 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 2426
all 11250
all 11251
* 1148 491
+ 11253 142
s 11254
* 11255 5
s 11256
= 1304 11257
imp 11258 89
all 11259
imp 11260 89
* 1 11257
+ 11262 1302
= 17 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11261 11268
imp 11269 89
imp 11270 89
imp 11252 11271
imp 11272 89
imp 11273 89
imp 387 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11243 11282
all 11283
= 184 11253
imp 11285 89
all 11286
imp 11287 89
imp 11288 3290
all 11289
all 11290
s 7134
* 11292 5
s 11293
= 416 11294
imp 11295 89
all 11296
imp 11297 89
* 1 11294
+ 11299 127
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11298 11305
imp 11306 89
imp 11307 89
imp 11291 11308
imp 11309 89
imp 11310 89
imp 387 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
= 184 11189
imp 11320 89
all 11321
imp 11322 89
imp 11323 2314
all 11324
all 11325
s 1341
* 11327 5
s 11328
= 416 11329
imp 11330 89
all 11331
imp 11332 89
* 1 11329
+ 11334 127
= 17 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11333 11340
imp 11341 89
imp 11342 89
imp 11326 11343
imp 11344 89
imp 11345 89
imp 387 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
* 2410 2292
+ 11355 392
= 184 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 2545
all 11361
all 11362
+ 11189 142
s 11364
* 11365 5
s 11366
= 1304 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 1302
= 17 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
imp 11380 89
imp 11363 11381
imp 11382 89
imp 11383 89
imp 387 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 4271 11392
all 11393
all 11394
imp 11354 11395
imp 1109 2659
all 11397
all 11398
imp 11399 1186
imp 11400 89
imp 11401 89
imp 387 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 1298 2659
all 11411
all 11412
imp 11413 1322
imp 11414 89
imp 11415 89
imp 387 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11410 11424
all 11425
all 11426
imp 11243 11427
all 11428
spec 1339 255 2848
spec 11429 161 11430
spec 11396 1 11431
imp 3617 11354
spec 11433 1 2848
mp 589 11434 2848
mp 11319 11432 11435
spec 11284 142 11436
spec 11229 127 11437
mp 3304 11438 2848
subst 11106 11107 11108 11177 11439
subst 11076 590 5 11077 11440
intro 11441
mp 591 11442 3740
intro 11443
mp 589 11444 3748
intro 11445
mp 594 11446 2848
mp 11040 2848 11447
intro 11448
gen 11449
mp 596 3666 11450
intro 11451
dne 11452
intro 11453
gen 11454
intro 11455
gen 11456
mp 10886 11003 11457
intro 11458
gen 11459
gen 11460
gen 11461
mp 1384 10845 11462
intro 11463
+ 543 486
= 184 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 1279
all 11470
all 11471
+ 392 253
s 11473
* 11474 5
s 11475
= 1304 11476
imp 11477 89
all 11478
imp 11479 89
* 1 11476
+ 11481 1302
= 17 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11480 11487
imp 11488 89
imp 11489 89
imp 11472 11490
imp 11491 89
imp 11492 89
imp 387 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 3639 11501
all 11502
imp 1335 11503
all 11504
imp 391 559
all 11506
all 11507
imp 11508 429
imp 11509 89
imp 11510 89
imp 387 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
+ 491 0
= 184 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 559
all 11525
all 11526
+ 255 0
s 11528
* 11529 5
s 11530
= 11199 11531
imp 11532 89
all 11533
imp 11534 89
* 1 11531
+ 11536 1575
= 17 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11535 11542
imp 11543 89
imp 11544 89
imp 11527 11545
imp 11546 89
imp 11547 89
imp 387 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11519 11556
all 11557
ind 1335
+ 543 0
= 184 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 1279
all 11565
all 11566
+ 392 0
s 11568
* 11569 5
s 11570
= 416 11571
imp 11572 89
all 11573
imp 11574 89
* 1 11571
+ 11576 127
= 17 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11575 11582
imp 11583 89
imp 11584 89
imp 11567 11585
imp 11586 89
imp 11587 89
imp 387 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 391 1279
all 11597
all 11598
imp 11599 429
imp 11600 89
imp 11601 89
imp 387 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 441
spec 443 127 2848
spec 11611 1 11612
mp 11519 11613 2848
subst 1410 1 51 11614 5646
subst 6346 51 1 11615 5070
subst 6300 59 5 11616 6306
= 2241 10968
imp 11618 89
all 11619
imp 11620 89
+ 10973 255
= 17 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11621 11627
imp 11628 89
imp 11629 89
imp 10967 11630
imp 11631 89
imp 11632 89
imp 387 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
= 1 5109
refl 11153
law 11643
subst 11642 11153 17 11157 11644
subst 11641 17 11153 11645 2848
subst 11596 5 59 11617 11646
intro 11647
gen 11648
mp 11558 11559 11649
imp 3562 3290
all 11651
all 11652
imp 11653 3582
imp 11654 89
imp 11655 89
imp 387 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 2105 2314
all 11665
all 11666
imp 11667 3606
imp 11668 89
imp 11669 89
imp 387 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
= 5 10225
imp 11679 89
imp 11678 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11664 11685
imp 490 2314
all 11687
all 11688
imp 11689 527
imp 11690 89
imp 11691 89
imp 387 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 3375 578
imp 11701 89
imp 11702 89
imp 387 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
= 5 10218
imp 11712 89
imp 11711 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11700 11718
all 11719
spec 600 142 2848
spec 11720 5 11721
spec 11686 1 11722
mp 3639 11723 2848
+ 1148 3034
= 184 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 3290
all 11730
all 11731
+ 491 256
s 11733
* 11734 5
s 11735
= 6969 11736
imp 11737 89
all 11738
imp 11739 89
* 1 11736
+ 11741 1349
= 17 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11740 11747
imp 11748 89
imp 11749 89
imp 11732 11750
imp 11751 89
imp 11752 89
imp 387 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
+ 2292 2359
= 184 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 2314
all 11767
all 11768
s 11465
* 11770 5
s 11771
= 416 11772
imp 11773 89
all 11774
imp 11775 89
* 1 11772
+ 11777 127
= 17 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11776 11783
imp 11784 89
imp 11785 89
imp 11769 11786
imp 11787 89
imp 11788 89
imp 387 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
* 446 255
* 756 392
= 11799 1
* 127 2907
* 142 393
= 11802 758
subst 1465 5 2907 2848 5274
refl 11801
law 11805
subst 11803 2907 5 11804 11806
* 1 1198
= 1 11802
= 11802 1
* 590 255
spec 8425 255 8427
= 11799 10225
refl 11798
law 11814
subst 11813 446 590 8432 11815
= 1 11799
spec 8438 255 8439
subst 11817 11798 11801 11818 11815
subst 11810 11798 11811 11816 11819
subst 11810 11811 11808 11812 11820
subst 11809 11801 11808 11821 11806
subst 11800 11811 11808 11812 11816
subst 11800 11808 11801 11822 11823
subst 11800 11801 163 11807 11824
* 491 142
* 11826 1148
s 11827
+ 11828 1
= 11829 10968
imp 11830 89
all 11831
imp 11832 89
+ 10973 11827
= 17 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 11841 89
imp 11080 11842
imp 11843 89
imp 11844 89
imp 387 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
s 148
+ 142 183
s 686
= 11856 1
+ 51 650
+ 255 276
= 1 11859
= 11859 1
+ 142 11115
+ 255 2881
= 11863 1
+ 51 148
+ 51 686
= 11866 457
spec 5087 17 5088
refl 11865
law 11869
subst 11867 148 650 11868 11870
+ 255 457
+ 51 5086
= 11872 11873
+ 392 8
+ 5 6557
= 11875 11876
all 11877
spec 34 142 2848
spec 11878 51 11879
spec 11874 17 11880
subst 11864 11865 11858 11871 11881
= 11859 5086
refl 11855
law 11884
subst 11883 183 11115 11167 11885
subst 11861 11862 11858 11882 11886
subst 11860 11855 11858 11887 11885
+ 650 51
+ 127 255
+ 11890 51
= 11891 1
+ 17 2897
+ 127 457
+ 51 128
= 11894 11895
+ 142 8
+ 5 143
= 11897 11898
all 11899
spec 34 17 2848
spec 11900 51 11901
spec 11896 142 11902
+ 17 2109
+ 127 2318
= 11905 128
refl 11904
law 11907
subst 11906 2109 2897 5089 11908
+ 11890 1
+ 127 5086
= 11910 11911
+ 142 5
+ 11913 1
= 11914 11897
all 11915
spec 23 17 2848
spec 11916 142 11917
spec 11912 51 11918
subst 11892 11904 11893 11909 11919
subst 11892 11893 11858 11903 11920
s 650
= 1 11891
+ 650 0
s 11924
+ 11890 0
s 11926
= 11927 208
add0 650
law 11929
refl 11925
law 11931
subst 11928 11924 650 11930 11932
addS 650 0
law 11934
subst 11892 11925 11922 11933 11935
refl 11889
law 11937
subst 11923 11889 11922 11936 11938
= 11856 208
refl 11854
law 11941
subst 11940 148 650 11868 11942
subst 11857 11922 11889 11939 11943
subst 11857 11889 11858 11921 11944
subst 11857 11858 11855 11888 11945
+ 1148 491
= 184 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 3290
all 11952
all 11953
* 392 127
s 11955
+ 11956 1
+ 491 255
s 11958
* 11959 5
s 11960
= 11957 11961
imp 11962 89
all 11963
imp 11964 89
* 1 11961
+ 11966 11955
= 17 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11965 11972
imp 11973 89
imp 11974 89
imp 11954 11975
imp 11976 89
imp 11977 89
imp 387 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
+ 2292 543
= 184 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 2314
all 11992
all 11993
s 1294
* 11995 5
s 11996
= 416 11997
imp 11998 89
all 11999
imp 12000 89
* 1 11997
+ 12002 127
= 17 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
imp 12010 89
imp 11994 12011
imp 12012 89
imp 12013 89
imp 387 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
s 11987
= 184 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 2314
all 12028
all 12029
* 127 1148
s 12031
+ 12032 1
s 11995
* 12034 5
s 12035
= 12033 12036
imp 12037 89
all 12038
imp 12039 89
* 1 12036
+ 12041 12031
= 17 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12040 12047
imp 12048 89
imp 12049 89
imp 12030 12050
imp 12051 89
imp 12052 89
imp 387 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12022 12061
imp 490 2426
all 12063
all 12064
* 127 2292
s 12066
+ 12067 1
= 12068 513
imp 12069 89
all 12070
imp 12071 89
+ 518 12066
= 17 12073
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 12072 12078
imp 12079 89
imp 12080 89
imp 12065 12081
imp 12082 89
imp 12083 89
imp 387 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 11243 12092
all 12093
spec 1227 255 2848
spec 12094 148 12095
spec 12062 446 12096
s 5285
+ 12098 1
= 12099 11997
imp 12100 89
all 12101
imp 12102 89
+ 12002 5285
= 17 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 12103 12109
imp 12110 89
imp 12111 89
imp 11994 12112
imp 12113 89
imp 12114 89
imp 387 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 11678 12123
spec 12124 1 2848
mp 3653 12125 2848
mp 11986 12097 12126
subst 11853 11854 11855 11946 12127
subst 11797 11798 163 11825 12128
intro 12129
mp 3654 2848 2848
intro 12131
intro 12132
mp 3656 2848 12133
intro 12134
dne 12135
mp 3654 12130 12136
intro 12137
mp 3653 2848 2848
intro 12139
intro 12140
mp 3656 2848 12141
intro 12142
dne 12143
mp 3653 12138 12144
intro 12145
mp 3657 12146 2848
mp 11761 2848 12147
intro 12148
gen 12149
mp 3659 11724 12150
intro 12151
dne 12152
intro 12153
gen 12154
intro 12155
gen 12156
mp 11505 11650 12157
intro 12158
gen 12159
gen 12160
gen 12161
mp 1340 11464 12162
intro 12163
= 254 3568
imp 12165 89
all 12166
imp 12167 89
+ 3573 142
= 17 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 12168 12174
imp 12175 89
imp 12176 89
imp 3565 12177
imp 12178 89
imp 12179 89
imp 387 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 3593 119
imp 12188 12189
all 12190
all 12191
imp 1261 12192
all 12193
= 254 374
imp 12195 89
all 12196
imp 12197 89
+ 379 142
= 17 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12198 12204
imp 12205 89
imp 12206 89
imp 3535 12207
imp 12208 89
imp 12209 89
imp 387 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 3546 119
imp 12218 12219
all 12220
all 12221
ind 1261
imp 11519 441
spec 443 17 2848
spec 12224 1 12225
mp 3546 12226 2848
subst 1410 1 51 12227 5646
spec 12224 5 12225
mp 12218 12229 2848
subst 1591 51 1 12228 12230
intro 12231
intro 12232
gen 12233
gen 12234
mp 12222 12223 12235
= 17 2902
imp 12237 89
imp 3617 12238
imp 12239 89
imp 12240 89
all 12241
= 184 2359
imp 12243 89
all 12244
imp 12245 89
imp 12246 1279
all 12247
all 12248
s 486
* 12250 5
s 12251
= 416 12252
imp 12253 89
all 12254
imp 12255 89
* 1 12252
+ 12257 127
= 17 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12256 12263
imp 12264 89
imp 12265 89
imp 12249 12266
imp 12267 89
imp 12268 89
imp 387 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 3457 3655
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12277 12282
imp 490 3290
all 12284
all 12285
imp 12286 527
imp 12287 89
imp 12288 89
imp 387 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 542 2314
all 12298
all 12299
imp 12300 578
imp 12301 89
imp 12302 89
imp 387 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 11680
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12297 12316
all 12317
spec 600 127 2848
spec 12318 17 12319
spec 12283 5 12320
mp 12188 12321 2848
= 17 2907
imp 12323 89
imp 3457 12324
imp 12325 89
imp 12326 89
all 12327
= 254 12252
imp 12329 89
all 12330
imp 12331 89
+ 12257 142
= 17 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 12340 89
imp 12249 12341
imp 12342 89
imp 12343 89
imp 387 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
= 184 2432
imp 12353 89
all 12354
imp 12355 89
imp 12356 3290
all 12357
all 12358
s 3034
* 12360 5
s 12361
= 416 12362
imp 12363 89
all 12364
imp 12365 89
* 1 12362
+ 12367 127
= 17 12368
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12366 12373
imp 12374 89
imp 12375 89
imp 12359 12376
imp 12377 89
imp 12378 89
imp 387 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 11188 11680
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12387 12392
spec 11720 127 11721
spec 12393 5 12394
mp 12352 12395 2848
= 127 17
= 142 1
= 4939 1
mp 12323 2848 2848
intro 12400
intro 12401
mp 12325 2848 12402
intro 12403
dne 12404
subst 1445 17 2907 12405 6333
= 4939 10225
imp 3293 4083
imp 12408 89
imp 12409 89
imp 387 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 2355 3122
imp 12419 89
imp 12420 89
imp 387 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 11188 1591
imp 12429 12430
= 254 2434
imp 12432 89
all 12433
imp 12434 89
+ 2439 142
= 17 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12435 12441
imp 12442 89
imp 12443 89
imp 2429 12444
imp 12445 89
imp 12446 89
imp 387 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 4216 119
imp 12455 12456
all 12457
spec 12458 5 2848
spec 12431 1 12459
= 127 780
imp 12461 89
imp 12418 12462
mp 12418 2848 2848
intro 12464
intro 12465
mp 12463 2848 12466
intro 12467
dne 12468
mp 12418 12460 12469
mp 3457 2848 2848
intro 12471
intro 12472
mp 12325 2848 12473
intro 12474
dne 12475
mp 3457 12470 12476
refl 780
law 12478
subst 12407 5 1 12477 12479
subst 12399 2907 17 12406 12480
mp 12461 2848 2848
intro 12482
intro 12483
mp 12463 2848 12484
intro 12485
dne 12486
subst 12398 780 17 12481 12487
mp 12397 2848 12488
intro 12489
gen 12490
mp 12328 12396 12491
intro 12492
dne 12493
mp 37 2848 12494
intro 12495
gen 12496
mp 12242 12322 12497
intro 12498
dne 12499
intro 12500
intro 12501
gen 12502
gen 12503
intro 12504
gen 12505
mp 12194 12236 12506
gen 12507
mp 1263 12164 12508
intro 12509
imp 538 89
all 12511
imp 12512 89
imp 1231 12513
all 12514
imp 440 89
all 12516
imp 12517 89
ind 1231
spec 12516 51 2848
spec 810 1 2848
mp 810 12520 12521
intro 12522
mp 12518 12519 12523
imp 3593 89
all 12525
imp 12526 89
spec 12525 6301 2848
s 5023
+ 12529 1
= 12530 3568
imp 12531 89
all 12532
imp 12533 89
+ 3573 5023
= 17 12535
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 12534 12540
imp 12541 89
imp 12542 89
imp 3565 12543
imp 12544 89
imp 12545 89
imp 387 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 589 12554
s 10267
+ 12556 1
= 12557 513
imp 12558 89
all 12559
imp 12560 89
+ 518 10267
= 17 12562
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 12561 12567
imp 12568 89
imp 12569 89
imp 3628 12570
imp 12571 89
imp 12572 89
imp 387 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 1293 12581
all 12582
spec 1227 17 2848
spec 12583 5 12584
spec 12555 1 12585
mp 1197 12586 2848
mp 1224 12528 12587
intro 12588
mp 12527 2848 12589
intro 12590
gen 12591
mp 1230 2848 12592
intro 12593
dne 12594
intro 12595
gen 12596
mp 12515 12524 12597
gen 12598
mp 1233 12510 12599
intro 12600
s 8009
+ 12602 1
= 12603 3568
imp 12604 89
all 12605
imp 12606 89
+ 3573 8009
= 17 12608
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 12607 12613
imp 12614 89
imp 12615 89
imp 3565 12616
imp 12617 89
imp 12618 89
imp 387 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
s 8107
+ 12628 1
= 12629 12252
imp 12630 89
all 12631
imp 12632 89
+ 12257 8107
= 17 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12633 12639
imp 12640 89
imp 12641 89
imp 12249 12642
imp 12643 89
imp 12644 89
imp 387 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
= 7 899
imp 12654 89
all 12655
imp 12656 89
* 1 899
+ 12658 5
= 392 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12657 12664
imp 12665 89
imp 12666 322
imp 12246 12667
all 12668
all 12669
imp 12670 89
imp 12641 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 1029 322
imp 12356 12679
all 12680
all 12681
imp 12682 89
imp 12375 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
= 1148 1117
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 1115 12696
imp 12697 89
imp 12698 322
imp 1109 12699
all 12700
all 12701
imp 12702 89
imp 1105 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
all 12711
all 12712
spec 1140 5 2848
spec 12713 1 12714
spec 1138 276 12715
spec 12691 1716 12716
* 392 543
s 12718
+ 12719 1
= 12720 12362
imp 12721 89
all 12722
imp 12723 89
+ 12367 12718
= 17 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12724 12730
imp 12731 89
imp 12732 89
imp 12359 12733
imp 12734 89
imp 12735 89
imp 387 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
= 184 2549
imp 12745 89
all 12746
imp 12747 89
imp 12748 2314
all 12749
all 12750
* 491 1148
s 12752
+ 12753 1
s 2359
* 12755 5
s 12756
= 12754 12757
imp 12758 89
all 12759
imp 12760 89
* 1 12757
+ 12762 12752
= 17 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12761 12768
imp 12769 89
imp 12770 89
imp 12751 12771
imp 12772 89
imp 12773 89
imp 387 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
= 127 380
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 378 12787
imp 12788 89
= 255 315
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 313 12794
imp 12795 89
= 255 3282
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 3281 12801
imp 12802 89
imp 12796 12803
imp 12356 12804
all 12805
all 12806
= 127 12725
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 12724 12812
imp 12813 89
imp 12814 89
imp 12807 12815
imp 12816 89
imp 12817 89
imp 12789 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
spec 12780 5 2848
spec 12821 1 2848
= 372 6891
imp 12826 89
all 12827
imp 12828 89
* 1 6891
+ 12830 51
= 142 12831
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12829 12836
imp 12837 89
= 457 486
imp 12839 89
all 12840
imp 12841 89
= 457 3034
imp 12843 89
all 12844
imp 12845 89
* 51 142
s 12847
= 7 12848
imp 12849 89
all 12850
imp 12851 89
* 1 12848
+ 12853 5
= 255 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12852 12859
imp 12860 89
= 7 6831
imp 12862 89
all 12863
imp 12864 89
* 1 6831
+ 12866 5
= 127 12867
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 12865 12872
imp 12873 89
imp 12861 12874
imp 12846 12875
spec 12669 0 2848
spec 12876 51 12877
spec 461 255 2848
mp 12842 12878 12879
mp 12838 12880 2848
mp 387 2848 12881
= 5 491
imp 12883 89
* 396 255
s 12885
= 1266 12886
imp 12887 89
all 12888
imp 12889 89
* 1 12886
+ 12891 1264
= 392 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12890 12897
imp 12898 89
= 7297 2359
imp 12900 89
all 12901
imp 12902 89
= 1866 2432
imp 12904 89
all 12905
imp 12906 89
* 1865 392
s 12908
= 7 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 5
= 491 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
* 1865 142
s 12923
= 7 12924
imp 12925 89
all 12926
imp 12927 89
* 1 12924
+ 12929 5
= 255 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12928 12935
imp 12936 89
imp 12922 12937
imp 12907 12938
* 1 543
imp 1124 12666
imp 12748 12941
all 12942
spec 12943 6 2848
spec 12939 12940 12944
= 1866 6
imp 12946 89
all 12947
imp 12948 89
imp 5592 12949
spec 190 6 2848
spec 12950 491 12951
mp 2105 12952 2848
mp 12903 12945 12953
* 276 392
s 12955
= 7 12956
imp 12957 89
all 12958
imp 12959 89
* 1 12956
+ 12961 5
= 491 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12960 12967
imp 12968 89
= 3277 12909
imp 12970 89
all 12971
imp 12972 89
+ 12914 3275
= 491 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12973 12979
imp 12980 89
imp 12969 12981
imp 9375 12982
* 396 491
s 12984
= 2301 12985
imp 12986 89
all 12987
imp 12988 89
* 1 12985
+ 12990 2299
= 543 12991
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 12989 12996
imp 12997 89
imp 1124 12998
imp 2352 12999
all 13000
spec 13001 5 2848
spec 12983 1 13002
mp 2105 13003 2848
all 12943
= 184 2663
imp 13006 89
all 13007
imp 13008 89
imp 13009 1158
all 13010
all 13011
= 416 2432
imp 13013 89
all 13014
imp 13015 89
imp 363 12969
imp 13016 13017
imp 13012 13018
s 2410
= 184 13020
imp 13021 89
all 13022
imp 13023 89
* 183 1148
s 13025
= 7 13026
imp 13027 89
all 13028
imp 13029 89
* 1 13026
+ 13031 5
= 2292 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13030 13037
imp 13038 89
imp 13039 1124
imp 13024 13040
all 13041
all 13042
imp 12666 1124
imp 12748 13044
imp 13043 13045
all 13046
* 183 2292
s 13048
= 7 13049
imp 13050 89
all 13051
imp 13052 89
* 1 13049
+ 13054 5
= 2298 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13053 13060
imp 13061 89
imp 13062 1157
imp 1014 13063
all 13064
all 13065
imp 1029 1157
imp 1165 13067
imp 13066 13068
all 13069
all 13070
* 183 2298
s 13072
= 7 13073
imp 13074 89
all 13075
imp 13076 89
* 1 13073
+ 13078 5
= 2410 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13077 13084
imp 13085 89
= 2292 1022
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 1020 13091
imp 13092 89
imp 13086 13093
imp 1014 13094
all 13095
all 13096
= 543 1070
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 1068 13102
imp 13103 89
imp 13104 13039
imp 1165 13105
imp 13097 13106
all 13107
all 13108
all 13109
* 183 2410
s 13111
= 7 13112
imp 13113 89
all 13114
imp 13115 89
* 1 13112
+ 13117 5
= 2529 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13116 13123
imp 13124 89
imp 13125 1029
imp 1014 13126
all 13127
all 13128
imp 1172 13062
imp 1165 13130
imp 13129 13131
all 13132
all 13133
all 13134
all 13135
= 2643 1150
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 1147 13141
imp 13142 89
imp 13143 1029
imp 1014 13144
all 13145
all 13146
= 2410 1022
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 1020 13152
imp 13153 89
imp 1172 13154
imp 1165 13155
imp 13147 13156
all 13157
all 13158
all 13159
all 13160
all 13161
spec 1181 255 2848
spec 13162 142 13163
spec 13136 127 13164
spec 13110 17 13165
spec 13071 3034 13166
spec 13047 5 13167
spec 13019 1 13168
mp 13005 13169 2848
mp 12246 13170 2848
mp 322 13171 2848
mp 12666 13004 13172
mp 12899 12954 13173
intro 13174
= 25 543
imp 13176 89
all 13177
imp 13178 89
imp 1592 5592
imp 136 13180
spec 225 5 2848
spec 13181 491 13182
spec 5763 491 5764
mp 12246 13184 2848
mp 13179 13183 13185
mp 12884 13186 2848
mp 2105 13175 13187
mp 1278 2848 13188
intro 13189
* 17 2292
s 13191
+ 13192 1
* 7363 142
s 13194
= 13193 13195
imp 13196 89
all 13197
imp 13198 89
* 1 13195
+ 13200 13191
= 255 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13199 13206
imp 13207 89
subst 1465 5 491 2848 5274
s 2432
* 13210 142
s 13211
= 3277 13212
imp 13213 89
all 13214
imp 13215 89
* 1 13212
+ 13217 3275
= 255 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13216 13223
imp 13224 89
* 2359 127
s 13226
= 7 13227
imp 13228 89
all 13229
imp 13230 89
* 1 13227
+ 13232 5
= 142 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13231 13238
imp 13239 89
= 7230 13227
imp 13241 89
all 13242
imp 13243 89
+ 13232 491
= 142 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13244 13250
imp 13251 89
+ 2359 1
* 2432 142
s 13254
= 13253 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 543
= 255 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
= 7 13255
imp 13269 89
all 13270
imp 13271 89
+ 13260 5
= 255 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13272 13278
imp 13279 89
imp 13280 9674
imp 13268 13281
* 2549 255
s 13283
= 184 13284
imp 13285 89
all 13286
imp 13287 89
* 1 13284
+ 13289 17
= 392 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13288 13295
imp 13296 89
= 7 13284
imp 13298 89
all 13299
imp 13300 89
+ 13289 5
= 392 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13301 13307
imp 13308 89
imp 13309 119
imp 13297 13310
all 13311
= 184 12956
imp 13313 89
all 13314
imp 13315 89
+ 12961 17
= 491 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13316 13322
imp 13323 89
imp 12969 119
imp 13324 13325
all 13326
all 13327
= 543 344
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 342 13333
imp 13334 89
= 543 356
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 355 13340
imp 13341 89
imp 13342 119
imp 13335 13343
all 13344
all 13345
all 13346
spec 369 127 2848
spec 13347 17 13348
spec 13328 491 13349
spec 13312 392 13350
spec 13282 1 13351
* 2359 255
s 13353
= 7230 13354
imp 13355 89
all 13356
imp 13357 89
* 1 13354
+ 13359 491
= 392 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13358 13365
imp 13366 89
= 13253 2359
imp 13368 89
all 13369
imp 13370 89
+ 2432 1
= 13372 2432
imp 13373 89
all 13374
imp 13375 89
* 2432 392
s 13377
= 7 13378
imp 13379 89
all 13380
imp 13381 89
* 1 13378
+ 13383 5
= 491 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13382 13389
imp 13390 89
imp 13391 13280
imp 13376 13392
spec 12943 491 2848
spec 13393 392 13394
spec 107 3034 2848
mp 13371 13395 13396
mp 13367 13397 2848
mp 13252 13352 13398
= 184 943
imp 13400 89
all 13401
imp 13402 89
* 1 943
+ 13404 17
= 255 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13403 13410
imp 13411 89
subst 13412 5 491 2848 2848
mp 13240 13399 13413
subst 13225 392 1 13414 2848
subst 13208 491 5 13209 13415
mp 1278 2848 13416
intro 13417
mp 12884 13190 13418
intro 13419
dne 13420
intro 13421
intro 13422
gen 13423
gen 13424
mp 12249 2848 13425
mp 12641 13426 2848
intro 13427
mp 12644 12882 13428
intro 13429
mp 12647 12825 13430
intro 13431
mp 12823 12824 13432
intro 13433
intro 13434
mp 12670 2848 2848
intro 13436
intro 13437
mp 12672 2848 13438
intro 13439
dne 13440
mp 12670 13435 13441
intro 13442
mp 12641 2848 2848
intro 13444
intro 13445
mp 12672 2848 13446
intro 13447
dne 13448
mp 12641 13443 13449
intro 13450
mp 12673 13451 2848
mp 12782 2848 13452
intro 13453
gen 13454
mp 12675 2848 13455
intro 13456
dne 13457
mp 12744 2848 13458
intro 13459
gen 13460
mp 12678 12717 13461
intro 13462
dne 13463
intro 13464
mp 1105 2848 2848
intro 13466
intro 13467
mp 1187 2848 13468
intro 13469
dne 13470
mp 1105 13465 13471
intro 13472
mp 1185 2848 2848
intro 13474
intro 13475
mp 1187 2848 13476
intro 13477
dne 13478
mp 1185 13473 13479
intro 13480
mp 1188 2848 2848
intro 13482
intro 13483
mp 1190 2848 13484
intro 13485
dne 13486
mp 1188 13481 13487
intro 13488
mp 387 2848 2848
intro 13490
intro 13491
mp 1190 2848 13492
intro 13493
dne 13494
mp 387 13489 13495
intro 13496
mp 1191 13497 2848
mp 12653 2848 13498
intro 13499
gen 13500
mp 1193 2848 13501
intro 13502
dne 13503
mp 12627 2848 13504
intro 13505
gen 13506
mp 1196 2848 13507
intro 13508
dne 13509
intro 13510
gen 13511
gen 13512
gen 13513
mp 1228 12601 13514
intro 13515
* 276 491
s 13517
= 7 13518
imp 13519 89
all 13520
imp 13521 89
* 1 13518
+ 13523 5
= 543 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13522 13529
imp 13530 89
imp 13531 89
all 13532
imp 1157 89
all 13534
imp 13535 89
= 2292 315
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 313 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
all 13546
spec 484 392 2848
spec 13547 255 13548
spec 13536 5 13549
= 184 13518
imp 13551 89
all 13552
imp 13553 89
+ 13523 17
= 543 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13554 13560
imp 13561 89
* 253 543
s 13563
= 7 13564
imp 13565 89
all 13566
imp 13567 89
* 1 13564
+ 13569 5
= 1148 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
= 184 902
imp 13578 89
all 13579
imp 13580 89
* 1 902
+ 13582 17
= 392 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
= 7 902
imp 13591 89
all 13592
imp 13593 89
+ 13582 5
= 392 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
* 253 392
s 13603
= 184 13604
imp 13605 89
all 13606
imp 13607 89
* 1 13604
+ 13609 17
= 491 13610
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 13608 13615
imp 13616 89
= 7 13604
imp 13618 89
all 13619
imp 13620 89
+ 13609 5
= 491 13622
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 13621 13627
imp 13628 89
imp 13629 119
imp 13617 13630
* 256 491
s 13632
= 184 13633
imp 13634 89
all 13635
imp 13636 89
* 1 13633
+ 13638 17
= 543 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13637 13644
imp 13645 89
= 7 13633
imp 13647 89
all 13648
imp 13649 89
+ 13638 5
= 543 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13650 13656
imp 13657 89
imp 13658 119
imp 13646 13659
all 13660
* 276 543
s 13662
= 184 13663
imp 13664 89
all 13665
imp 13666 89
* 1 13663
+ 13668 17
= 1148 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 13667 13674
imp 13675 89
= 7 13663
imp 13677 89
all 13678
imp 13679 89
+ 13668 5
= 1148 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13680 13686
imp 13687 89
imp 13688 119
imp 13676 13689
all 13690
all 13691
= 2292 344
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 342 13697
imp 13698 89
= 2292 356
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 355 13704
imp 13705 89
imp 13706 119
imp 13699 13707
all 13708
all 13709
all 13710
spec 369 255 2848
spec 13711 142 13712
spec 13692 17 13713
spec 13661 1 13714
spec 13631 5 13715
= 254 255
imp 13717 89
all 13718
imp 13719 89
imp 13577 13629
imp 13720 13721
imp 1109 13040
all 13723
spec 13724 17 2848
spec 13722 1 13725
mp 6702 13726 2848
mp 13531 13727 2848
mp 13602 13716 13728
mp 13590 13729 2848
subst 13577 1 5 13730 2848
mp 13562 2848 13731
intro 13732
gen 13733
mp 13533 13550 13734
intro 13735
dne 13736
intro 13737
intro 13738
intro 13739
gen 13740
gen 13741
gen 13742
gen 13743
gen 13744
gen 13745
gen 13746
mp 1182 13516 13747
intro 13748
imp 886 845
imp 819 13750
all 13751
+ 255 17
+ 13753 1
= 13754 5
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 13752 13759
imp 13760 89
imp 13761 89
imp 819 13762
imp 13763 89
imp 13764 89
all 13765
+ 392 127
+ 13767 1
= 13768 5
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 848 13773
imp 13774 89
imp 13775 89
imp 819 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
spec 858 128 2848
spec 13781 5 13782
imp 1157 322
imp 542 13784
all 13785
all 13786
imp 13787 89
imp 1245 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 1124 1077
imp 1109 13797
all 13798
all 13799
imp 13800 89
all 13801
= 8 255
imp 13803 89
all 13804
imp 13805 89
imp 13806 845
imp 819 13807
all 13808
imp 1157 1077
imp 542 13810
all 13811
all 13812
imp 13813 89
all 13814
imp 13815 89
imp 9553 13816
imp 13809 13817
imp 819 13818
+ 491 1
= 13820 5
imp 13821 89
all 13822
imp 13823 89
imp 13039 1077
imp 1014 13825
all 13826
all 13827
imp 13828 89
all 13829
imp 13830 89
imp 13824 13831
imp 848 13832
imp 819 13833
all 13834
+ 543 1
= 13836 5
imp 13837 89
all 13838
imp 13839 89
= 2298 1022
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 1020 13845
imp 13846 89
imp 13847 1077
imp 1014 13848
all 13849
all 13850
imp 13851 89
all 13852
imp 13853 89
imp 13840 13854
imp 848 13855
imp 819 13856
all 13857
all 13858
spec 1090 142 2848
spec 13859 127 13860
spec 13835 17 13861
spec 13819 1 13862
mp 819 13863 2848
mp 13752 13864 2848
= 5086 13753
imp 13866 89
all 13867
imp 13868 89
= 6557 13767
imp 13870 89
all 13871
imp 13872 89
imp 13772 9553
imp 13873 13874
= 13820 17
imp 13876 89
all 13877
imp 13878 89
imp 123 13824
imp 13879 13880
all 13881
spec 140 142 2848
spec 13882 11913 13883
spec 13875 1 13884
= 11913 11913
spec 13867 5 2848
refl 11913
law 13888
mp 13886 13887 13889
intro 13890
mp 13869 13885 13891
mp 13758 13892 2848
mp 10803 13865 13893
imp 13039 322
imp 2105 13895
all 13896
all 13897
imp 13898 89
imp 2253 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
s 6953
= 254 13908
imp 13909 89
all 13910
imp 13911 89
* 1 13908
+ 13913 142
= 5 13914
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13912 13919
imp 13920 89
= 142 12659
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 12657 13926
imp 13927 89
= 127 12659
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 12657 13933
imp 13934 89
imp 13928 13935
imp 542 13936
all 13937
all 13938
imp 13939 89
imp 13921 13940
imp 13941 89
imp 13942 89
all 13943
imp 13806 934
imp 819 13945
all 13946
imp 9557 1000
imp 819 13948
all 13949
* 486 142
s 13951
= 184 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 17
= 5 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
= 255 1022
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 1020 13970
imp 13971 89
imp 13972 1036
imp 2105 13973
all 13974
all 13975
imp 13976 89
imp 13965 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 841 13982
imp 13950 13983
imp 996 13984
imp 841 890
imp 819 13986
all 13987
= 5 13583
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13581 13993
imp 13994 89
= 392 1117
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
imp 1115 14000
imp 14001 89
= 127 1117
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 1115 14007
imp 14008 89
imp 14002 14009
imp 1014 14010
all 14011
all 14012
imp 14013 89
imp 13995 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 886 14019
imp 13988 14020
imp 882 14021
all 14022
spec 1052 1 2848
spec 1051 5 14024
spec 14023 127 14025
spec 13985 17 14026
mp 815 14027 2848
mp 13947 14028 2848
= 13768 17
imp 14030 89
all 14031
imp 14032 89
= 128 13767
imp 14034 89
all 14035
imp 14036 89
+ 491 142
= 143 14038
imp 14039 89
all 14040
imp 14041 89
+ 14038 1
= 14043 5
imp 14044 89
all 14045
imp 14046 89
imp 14047 1062
imp 14042 14048
spec 10806 13753 10807
spec 14049 5 14050
+ 17 255
= 14052 13753
spec 14035 255 2848
spec 11148 255 11149
mp 14053 14054 14055
intro 14056
mp 14037 14051 14057
mp 14033 14058 2848
mp 132 14029 14059
imp 13062 322
imp 3029 14061
all 14062
all 14063
imp 14064 89
imp 3049 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
spec 14071 1 2848
imp 1157 13935
imp 542 14075
all 14076
all 14077
imp 14078 89
imp 13921 14079
imp 14080 89
spec 13902 17 2848
mp 13921 2848 2848
= 255 12962
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 12960 14088
imp 14089 89
= 142 12962
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 12960 14095
imp 14096 89
imp 14090 14097
imp 9349 14098
= 255 1117
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 1115 14104
imp 14105 89
imp 14002 14106
imp 3029 14107
all 14108
spec 14109 5 2848
spec 14099 1 14110
mp 542 14111 2848
* 276 1148
s 14113
= 7 14114
imp 14115 89
all 14116
imp 14117 89
* 1 14114
+ 14119 5
= 2292 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 14118 14125
imp 14126 89
imp 14127 14090
imp 9349 14128
imp 13062 14002
imp 3029 14130
all 14131
spec 14132 5 2848
spec 14129 1 14133
mp 542 14134 2848
mp 1157 14135 2848
mp 13928 14112 14136
intro 14137
intro 14138
gen 14139
gen 14140
mp 14078 14083 14141
intro 14142
mp 14081 14082 14143
intro 14144
mp 13904 14074 14145
intro 14146
intro 14147
mp 13939 2848 2848
intro 14149
intro 14150
mp 13941 2848 14151
intro 14152
dne 14153
mp 13939 14148 14154
intro 14155
intro 14083
intro 14157
mp 13941 2848 14158
intro 14159
dne 14160
mp 13921 14156 14161
intro 14162
mp 13942 14163 2848
mp 14073 2848 14164
intro 14165
gen 14166
mp 13944 14060 14167
intro 14168
dne 14169
mp 13907 2848 14170
intro 14171
gen 14172
mp 13802 13894 14173
intro 14174
dne 14175
intro 14176
mp 13758 2848 2848
intro 14178
intro 14179
mp 13760 2848 14180
intro 14181
dne 14182
mp 13758 14177 14183
intro 14184
mp 13752 2848 2848
intro 14186
intro 14187
mp 13760 2848 14188
intro 14189
dne 14190
mp 13752 14185 14191
intro 14192
mp 13761 2848 2848
intro 14194
intro 14195
mp 13763 2848 14196
intro 14197
dne 14198
mp 13761 14193 14199
intro 14200
mp 819 2848 2848
intro 14202
intro 14203
mp 13763 2848 14204
intro 14205
dne 14206
mp 819 14201 14207
intro 14208
mp 13764 14209 2848
mp 13796 2848 14210
intro 14211
gen 14212
mp 13766 13783 14213
intro 14214
dne 14215
gen 14216
gen 14217
gen 14218
gen 14219
mp 1141 13749 14220
intro 14221
imp 1124 13935
imp 1634 14223
all 14224
all 14225
imp 14226 89
all 14227
imp 14228 89
imp 841 14229
all 14230
spec 14230 5 2848
mp 6428 14232 6473
intro 14233
= 184 253
imp 14235 89
all 14236
imp 14237 89
imp 14238 14223
all 14239
all 14240
imp 14241 89
all 14242
imp 14243 89
imp 941 14244
imp 14230 14245
all 14246
= 2 17
imp 14248 89
all 14249
imp 14250 89
imp 391 1078
all 14252
all 14253
imp 14254 89
all 14255
imp 14256 89
imp 14251 14257
ind 14230
= 0 315
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 313 14264
imp 14265 89
imp 12666 14266
imp 391 14267
all 14268
all 14269
spec 14255 0 2848
= 416 0
imp 14272 89
all 14273
imp 14274 89
imp 112 5592
imp 14275 14276
spec 6247 0 6248
spec 14277 5 14278
mp 391 14279 2848
spec 112 5 2848
mp 14251 14280 14281
mp 6759 6760 14282
intro 14283
dne 14284
intro 14285
intro 14286
gen 14287
gen 14288
mp 14270 14271 14289
intro 14290
intro 14291
mp 14258 14259 14292
mp 841 2848 2848
= 184 256
imp 14295 89
all 14296
imp 14297 89
imp 1157 1036
imp 14298 14299
all 14300
all 14301
imp 14302 89
all 14303
imp 14304 89
imp 12969 89
all 14306
imp 1124 89
all 14308
imp 14309 89
= 1148 315
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 313 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
all 14320
spec 484 255 2848
spec 14321 142 14322
spec 14310 5 14323
imp 13039 14009
imp 490 14325
all 14326
all 14327
imp 14328 89
all 14329
imp 14330 89
* 253 255
s 14332
= 184 14333
imp 14334 89
all 14335
imp 14336 89
* 1 14333
+ 14338 17
= 5 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 14337 14344
imp 14345 89
imp 14106 14009
imp 1109 14347
all 14348
all 14349
imp 14350 89
imp 14346 14351
imp 14352 89
imp 14353 89
all 14354
imp 13806 1701
imp 819 14356
all 14357
* 256 392
s 14359
= 184 14360
imp 14361 89
all 14362
imp 14363 89
* 1 14360
+ 14365 17
= 5 14366
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 14364 14371
imp 14372 89
= 392 1150
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 1147 14378
imp 14379 89
= 127 1150
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 1147 14385
imp 14386 89
imp 14380 14387
imp 542 14388
all 14389
all 14390
imp 14391 89
imp 14373 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 13806 14397
imp 14358 14398
imp 8717 14399
imp 841 3262
imp 819 14401
all 14402
= 5 13555
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 13554 14408
imp 14409 89
= 491 13032
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 13030 14415
imp 14416 89
= 127 13032
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 13030 14422
imp 14423 89
imp 14417 14424
imp 1014 14425
all 14426
all 14427
imp 14428 89
imp 14410 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 9557 14434
imp 14403 14435
imp 8746 14436
all 14437
= 543 1022
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 1020 14443
imp 14444 89
imp 14445 1036
imp 1014 14446
all 14447
all 14448
imp 14449 89
imp 1010 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 841 14455
imp 1003 14456
imp 996 14457
all 14458
all 14459
spec 1052 5 2848
spec 14460 127 14461
spec 14438 17 14462
spec 14400 1 14463
mp 882 14464 2848
= 8 491
imp 14466 89
all 14467
imp 14468 89
imp 14469 1701
imp 819 14470
spec 14471 1 2848
mp 819 14472 2848
= 143 392
imp 14474 89
all 14475
imp 14476 89
imp 10803 123
imp 8647 14478
spec 140 1 2848
spec 139 127 14480
spec 14479 255 14481
mp 886 14482 2848
mp 14477 14483 2848
mp 9557 14473 14484
intro 14485
intro 14486
gen 14487
mp 893 14465 14488
= 13820 142
imp 14490 89
all 14491
imp 14492 89
imp 13840 123
imp 13179 14494
spec 139 392 14480
spec 14495 127 14496
* 253 491
s 14498
= 7 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 5
= 543 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
= 8 543
imp 14513 89
all 14514
imp 14515 89
imp 14512 14516
= 8 1148
imp 14518 89
all 14519
imp 14520 89
imp 1157 14521
all 14522
= 8 2292
imp 14524 89
all 14525
imp 14526 89
imp 13543 14527
all 14528
all 14529
spec 1057 392 2848
spec 14530 255 14531
spec 14523 17 14532
spec 14517 1 14533
mp 12969 14534 2848
mp 14469 14497 14535
mp 14493 14536 2848
mp 886 14489 14537
imp 13062 14387
imp 3562 14539
all 14540
all 14541
imp 14542 89
all 14543
imp 14544 89
spec 14543 1 2848
= 5 255
imp 14547 89
= 416 491
imp 14549 89
all 14550
imp 14551 89
= 392 13681
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 13680 14557
imp 14558 89
= 142 13681
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 13680 14564
imp 14565 89
imp 14559 14566
imp 14552 14567
= 255 13032
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 13030 14573
imp 14574 89
imp 14417 14575
imp 2105 14576
all 14577
spec 14578 5 2848
spec 14568 1 14579
mp 1109 14580 2848
* 276 2292
s 14582
= 7 14583
imp 14584 89
all 14585
imp 14586 89
* 1 14583
+ 14588 5
= 2298 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14587 14594
imp 14595 89
imp 14596 14559
imp 14552 14597
imp 13086 14417
imp 2105 14599
all 14600
spec 14601 5 2848
spec 14598 1 14602
mp 1109 14603 2848
mp 13039 14604 2848
mp 14106 14581 14605
intro 14606
spec 13181 255 13182
spec 5763 255 5764
mp 490 14609 2848
mp 8652 14608 14610
mp 14548 14611 2848
mp 1109 14607 14612
mp 14009 2848 14613
intro 14614
* 6 543
s 14616
= 184 14617
imp 14618 89
all 14619
imp 14620 89
* 1 14617
+ 14622 17
= 142 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14621 14628
imp 14629 89
subst 1465 5 255 2848 5274
* 486 1148
s 14632
= 7 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 5
= 2292 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
* 3034 543
s 14647
= 7 14648
imp 14649 89
all 14650
imp 14651 89
* 1 14648
+ 14653 5
= 142 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14652 14659
imp 14660 89
= 254 14633
imp 14662 89
all 14663
imp 14664 89
+ 14638 142
= 2292 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14665 14671
imp 14672 89
* 3034 2292
s 14674
= 2241 14675
imp 14676 89
all 14677
imp 14678 89
* 1 14675
+ 14680 255
= 2298 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14679 14686
imp 14687 89
= 7 14675
imp 14689 89
all 14690
imp 14691 89
+ 14680 5
= 2298 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14692 14698
imp 14699 89
imp 14700 12398
imp 14688 14701
* 2359 2298
s 14703
= 184 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 17
= 2410 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
= 7 14704
imp 14718 89
all 14719
imp 14720 89
+ 14709 5
= 2410 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14721 14727
imp 14728 89
imp 14729 119
imp 14717 14730
all 14731
* 276 2410
s 14733
= 184 14734
imp 14735 89
all 14736
imp 14737 89
* 1 14734
+ 14739 17
= 2529 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 14738 14745
imp 14746 89
= 7 14734
imp 14748 89
all 14749
imp 14750 89
+ 14739 5
= 2529 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14751 14757
imp 14758 89
imp 14759 119
imp 14747 14760
all 14761
all 14762
= 2643 344
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 342 14768
imp 14769 89
= 2643 356
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 355 14775
imp 14776 89
imp 14777 119
imp 14770 14778
all 14779
all 14780
all 14781
spec 369 1148 2848
spec 14782 543 14783
spec 14763 255 14784
spec 14732 127 14785
spec 14702 1 14786
mp 14673 14787 2848
mp 14646 14788 2848
subst 14661 127 1 14789 2848
intro 14790
* 6 2292
s 14792
= 184 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 17
= 2298 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
refl 255
law 14807
subst 3263 255 5 14631 14808
subst 14806 5 255 14809 2848
mp 14646 14791 14810
subst 14630 255 5 14631 14811
mp 14009 2848 14812
intro 14813
mp 14548 14615 14814
intro 14815
dne 14816
intro 14817
intro 14818
gen 14819
gen 14820
mp 14328 14546 14821
intro 14822
intro 14823
mp 14350 2848 2848
intro 14825
intro 14826
mp 14352 2848 14827
intro 14828
dne 14829
mp 14350 14824 14830
intro 14831
mp 14346 2848 2848
intro 14833
intro 14834
mp 14352 2848 14835
intro 14836
dne 14837
mp 14346 14832 14838
intro 14839
mp 14353 14840 2848
mp 14545 2848 14841
intro 14842
gen 14843
mp 14355 14538 14844
intro 14845
dne 14846
mp 14331 2848 14847
intro 14848
gen 14849
mp 14307 14324 14850
intro 14851
dne 14852
mp 14305 2848 14853
intro 14854
gen 14855
mp 14228 14294 14856
intro 14857
dne 14858
intro 14859
imp 201 123
imp 7421 14861
spec 139 208 14480
spec 14862 17 14863
spec 117 1 2848
mp 117 14864 14865
mp 941 14866 2848
mp 841 14860 14867
intro 14868
intro 14869
gen 14870
mp 14247 14293 14871
mp 14231 14234 14872
intro 14873
intro 14874
intro 14875
gen 14876
gen 14877
gen 14878
gen 14879
mp 1091 14222 14880
intro 14881
mp 319 2848 2848
intro 14883
intro 14884
mp 321 2848 14885
intro 14886
dne 14887
+ 5 314
= 14889 142
spec 8645 314 2848
* 5 338
+ 17 14892
= 14893 1
subst 2234 142 315 2848 9677
spec 9170 314 9171
subst 14894 315 142 14895 14896
mp 14890 14891 14897
intro 14898
mp 8647 2848 14899
intro 14900
gen 14901
mp 318 14888 14902
intro 14903
dne 14904
intro 14905
gen 14906
gen 14907
gen 14908
gen 14909
mp 1058 14882 14910
intro 14911
s 9628
* 14913 1
* 14333 17
s 14915
= 14914 14916
imp 14917 89
all 14918
imp 14919 89
imp 1543 14920
all 14921
imp 14922 89
all 14923
imp 219 890
imp 819 14925
all 14926
* 6 392
s 14928
* 14929 1
* 12956 17
s 14931
= 14930 14932
imp 14933 89
all 14934
imp 14935 89
imp 941 14936
all 14937
imp 14938 89
all 14939
imp 14940 89
imp 14927 14941
imp 882 14942
spec 958 17 2848
spec 14943 5 14944
mp 996 14945 2848
mp 1003 14946 2848
= 416 14333
imp 14948 89
all 14949
imp 14950 89
+ 14338 127
= 5 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14951 14957
imp 14958 89
imp 1124 14009
imp 1109 14960
all 14961
all 14962
imp 14963 89
imp 14959 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
* 338 5
s 14970
* 337 255
+ 14972 17
* 14971 14973
+ 255 14974
= 14975 344
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 342 14980
imp 14981 89
* 14360 127
s 14983
* 14359 491
+ 14985 142
* 14984 14986
+ 491 14987
= 14988 1022
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 1020 14993
imp 14994 89
imp 1029 14995
imp 1014 14996
all 14997
all 14998
imp 14999 89
imp 14982 15000
imp 15001 89
s 323
* 308 142
+ 15004 5
* 15003 15005
+ 142 15006
spec 14967 15007 2848
= 25 337
imp 15009 89
all 15010
imp 15011 89
spec 6251 308 6252
= 143 337
imp 15014 89
all 15015
imp 15016 89
imp 10803 136
imp 9549 15018
= 143 17
imp 15020 89
all 15021
imp 15022 89
imp 123 1062
imp 15023 15024
all 15025
spec 140 5 2848
spec 15026 127 15027
spec 15019 308 15028
mp 8563 15029 2848
+ 12847 1
= 15031 337
imp 15032 89
all 15033
imp 15034 89
= 143 12847
imp 15036 89
all 15037
imp 15038 89
* 51 255
= 5086 15040
imp 15041 89
all 15042
imp 15043 89
+ 15040 1
= 15045 5
imp 15046 89
all 15047
imp 15048 89
imp 15049 10803
imp 15044 15050
= 6557 17
imp 15052 89
all 15053
imp 15054 89
imp 123 9553
imp 15055 15056
all 15057
spec 140 127 2848
spec 15058 6890 15059
spec 15051 308 15060
= 127 6890
imp 12398 10803
spec 125 127 2848
spec 15063 6890 15064
= 1 12847
spec 56 127 2848
refl 6890
law 15068
subst 15066 6890 127 15067 15069
mp 15062 15065 15070
mp 15039 15061 15071
= 15045 261
imp 15073 89
all 15074
imp 15075 89
imp 10803 15076
imp 9509 15077
= 457 256
imp 15079 89
all 15080
imp 15081 89
+ 6830 1
= 15083 563
imp 15084 89
all 15085
imp 15086 89
imp 123 15087
imp 15082 15088
all 15089
= 15083 163
imp 15091 89
all 15092
imp 15093 89
imp 123 15094
imp 996 15095
all 15096
all 15097
spec 172 51 2848
spec 15098 183 15099
spec 15090 127 15100
spec 15078 127 15101
spec 461 17 2848
mp 9505 15102 15103
spec 107 127 2848
mp 6539 15104 15105
mp 15035 15072 15106
mp 15017 15030 15107
mp 15012 15013 15108
mp 342 2848 15109
* 1 15005
+ 15111 142
* 15112 309
+ 15113 5
= 15007 15114
spec 14977 15112 2848
s 973
* 15117 14973
+ 255 15118
* 1 14973
+ 15120 255
* 15121 338
+ 15122 17
= 15119 15123
* 14333 1
s 15125
* 14332 392
+ 15127 5
* 15126 15128
+ 392 15129
* 1 15128
+ 15131 392
* 15132 14333
+ 15133 5
= 15130 15134
all 15135
* 14360 1
s 15137
* 14359 17
+ 15139 5
* 15138 15140
+ 17 15141
* 1 15140
+ 15143 17
* 15144 14360
+ 15145 5
= 15142 15146
all 15147
all 15148
spec 971 308 2848
spec 15149 142 15150
spec 15136 5 15151
spec 15124 1 15152
mp 15115 15116 15153
intro 15154
mp 14979 15110 15155
intro 15156
mp 14982 2848 15157
* 1016 1
= 15159 14987
imp 15160 89
all 15161
imp 15162 89
* 13518 1
= 15164 5
imp 15165 89
all 15166
imp 15167 89
+ 543 5
= 15169 13555
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 13554 15174
imp 15175 89
imp 15168 15176
imp 13562 15177
+ 15127 127
* 14916 15179
= 184 13564
imp 15181 89
all 15182
imp 15183 89
+ 13569 17
= 1148 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15184 15190
imp 15191 89
* 13564 1
= 15193 5
imp 15194 89
all 15195
imp 15196 89
+ 1148 5
= 15198 15185
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15184 15203
imp 15204 89
imp 15197 15205
imp 15192 15206
all 15207
= 184 14114
imp 15209 89
all 15210
imp 15211 89
+ 14119 17
= 2292 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
* 14114 1
= 15221 5
imp 15222 89
all 15223
imp 15224 89
+ 2292 5
= 15226 15213
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15212 15231
imp 15232 89
imp 15225 15233
imp 15220 15234
all 15235
all 15236
= 2298 344
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 342 15242
imp 15243 89
+ 2298 5
= 15245 344
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 342 15250
imp 15251 89
imp 977 15252
imp 15244 15253
all 15254
all 15255
all 15256
spec 991 392 2848
spec 15257 255 15258
spec 15237 5 15259
spec 15208 1 15260
spec 15178 15180 15261
mp 1029 15262 2848
= 15159 14984
imp 15264 89
all 15265
imp 15266 89
* 486 491
s 15268
* 15269 142
s 15270
= 15164 15271
imp 15272 89
all 15273
imp 15274 89
* 15271 5
= 15164 15276
imp 15277 89
all 15278
imp 15279 89
imp 15275 15280
= 15193 17
imp 15282 89
all 15283
imp 15284 89
= 15193 69
imp 15286 89
all 15287
imp 15288 89
imp 15285 15289
all 15290
spec 728 14913 2848
spec 15291 14916 15292
spec 15281 15179 15293
* 6 491
s 15295
* 15296 1
= 15297 15271
imp 15298 89
all 15299
imp 15300 89
imp 9100 15301
spec 15302 5 2848
mp 1014 15303 2848
mp 15267 15294 15304
mp 15163 15263 15305
intro 15306
intro 15307
gen 15308
gen 15309
mp 14999 15158 15310
intro 15311
mp 15002 15008 15312
intro 15313
mp 14969 2848 15314
intro 15315
gen 15316
mp 14924 14947 15317
intro 15318
dne 15319
intro 15320
intro 15321
intro 15322
gen 15323
gen 15324
gen 15325
gen 15326
mp 1053 14912 15327
intro 15328
mp 342 2848 2848
intro 15330
intro 15331
mp 350 2848 15332
intro 15333
dne 15334
mp 342 2848 15335
mp 348 2848 2848
intro 15337
intro 15338
mp 350 2848 15339
intro 15340
dne 15341
= 5161 14952
imp 15343 89
all 15344
imp 15345 89
= 15125 17
imp 15347 89
all 15348
+ 491 127
+ 14365 142
= 15350 15351
imp 15352 89
all 15353
imp 15354 89
* 8 14333
+ 15356 127
= 5161 15357
spec 15353 8 2848
* 18 14360
+ 15360 142
= 11147 15361
* 5 14333
+ 15363 127
refl 392
law 15365
subst 3318 392 15364 2848 15366
* 17 14360
+ 15368 142
+ 15369 1
= 15370 15361
* 14360 5
= 1 15372
refl 15125
law 15374
subst 15373 15125 17 2848 15375
subst 1445 17 15125 15376 6333
+ 15369 15372
= 15378 1
* 1 8082
* 5 8082
+ 780 127
+ 15381 15382
+ 5 15383
+ 2907 15384
+ 15380 15385
+ 1 15386
= 1 15361
= 15361 1
+ 15381 780
+ 5 15390
+ 2907 15391
+ 15380 15392
+ 1 15393
+ 15394 127
* 5 8144
* 17 8144
+ 15397 4939
+ 17 15398
+ 393 15399
+ 15396 15400
+ 5 15401
+ 15402 142
= 15403 1
+ 15393 127
+ 1 15405
+ 15401 142
+ 5 15407
= 15408 8
= 15407 1
+ 15392 127
+ 15380 15411
+ 15400 142
+ 15396 15413
+ 15396 1
= 15414 15415
= 15413 1
+ 15391 127
+ 2907 15418
+ 15399 142
+ 393 15420
+ 393 1
= 15421 15422
= 15420 1
+ 15390 127
+ 5 15425
+ 15398 142
+ 17 15427
= 15428 25
+ 15398 1
+ 15397 4941
= 15430 15431
* 392 491
* 127 15433
+ 15434 5
+ 15435 1
+ 15434 8
= 15436 15437
all 15438
spec 23 15381 2848
spec 15439 780 15440
spec 15432 127 15441
refl 15426
law 15443
subst 15429 15425 15383 15442 15444
+ 15399 1
+ 17 15430
= 15446 15447
+ 127 8
= 174 15449
all 15450
spec 23 5 2848
spec 15451 15390 15452
spec 15448 127 15453
subst 15424 15426 15384 15445 15454
refl 15419
law 15456
subst 15423 15418 15384 15455 15457
+ 15400 1
+ 393 15446
= 15459 15460
+ 10337 5
+ 15462 1
+ 10337 8
= 15463 15464
all 15465
spec 23 2907 2848
spec 15466 15391 15467
spec 15461 127 15468
subst 15417 15419 15385 15458 15469
refl 15412
law 15471
subst 15416 15411 15385 15470 15472
+ 15401 1
+ 15396 15459
= 15474 15475
* 17 15433
+ 15477 5
+ 15478 1
+ 15477 8
= 15479 15480
all 15481
spec 23 15380 2848
spec 15482 15392 15483
spec 15476 127 15484
subst 15410 15412 15386 15473 15485
refl 15406
law 15487
subst 15409 15405 15386 15486 15488
+ 15402 1
+ 5 15474
= 15490 15491
spec 23 1 2848
spec 22 15393 15493
spec 15492 127 15494
subst 15404 15406 15387 15489 15495
= 15361 2884
= 15360 1
+ 8082 255
+ 51 15499
* 13 15500
+ 8144 392
+ 51 15502
* 4925 15503
= 15504 1
+ 15380 2907
+ 1 15506
+ 15507 15391
+ 15396 393
+ 5 15509
+ 15510 15399
= 15511 1
+ 15506 15391
+ 1 15513
+ 15509 15399
+ 5 15515
= 15516 8
+ 15509 1
+ 15396 15422
= 15518 15519
spec 15482 2907 15483
spec 15520 15391 15521
refl 15514
law 15523
subst 15517 15513 15393 15522 15524
+ 15510 1
+ 5 15518
= 15526 15527
spec 22 15506 15493
spec 15528 15391 15529
subst 15512 15514 15394 15525 15530
* 1 15500
* 5 15500
+ 15532 15533
* 5 15503
* 17 15503
+ 15535 15536
= 15537 1
+ 15507 15533
+ 15510 15536
= 15540 15526
= 15536 1
* 5 15499
+ 5065 15543
* 17 15502
+ 5067 15545
= 15546 1
+ 5 15543
+ 17 15545
= 15549 25
+ 8144 1
* 17 15551
+ 15397 70
= 15552 15553
spec 5080 8082 5081
spec 15554 255 15555
refl 15548
law 15557
subst 15550 15543 15390 15556 15558
+ 1 15545
= 15546 15560
refl 15544
law 15562
subst 15561 5065 5 5070 15563
subst 15547 15548 15391 15559 15564
spec 5076 15499 5082
subst 15542 15544 15391 15565 15566
refl 15539
law 15568
subst 15541 15533 15391 15567 15569
+ 1 15536
= 15537 15571
= 15535 1
* 1 15499
+ 52 15574
* 5 15502
+ 5065 15576
= 15577 1
+ 1 15574
+ 5 15576
= 15580 8
* 5 15551
+ 15396 59
= 15582 15583
spec 73 8082 7499
spec 15584 255 15585
refl 15579
law 15587
subst 15581 15574 15506 15586 15588
+ 1 15576
= 15577 15590
refl 15575
law 15592
subst 15591 52 1 7492 15593
subst 15578 15579 15507 15589 15594
spec 7498 15499 7500
subst 15573 15575 15507 15595 15596
refl 15534
law 15598
subst 15572 15532 15507 15597 15599
subst 15538 15539 15508 15570 15600
* 4925 1
+ 59 70
= 15602 15603
spec 80 1 2848
spec 79 5 15605
spec 15604 15500 15606
subst 15505 15534 15508 15601 15607
subst 15505 15508 15394 15531 15608
* 13 14333
* 4925 14360
= 15611 15602
= 14360 1
+ 15499 51
+ 15502 51
= 15615 1
+ 8082 5062
+ 8144 457
+ 51 15551
= 15618 15619
+ 15433 8
+ 15433 1
+ 5 15622
= 15621 15623
all 15624
spec 34 8082 2848
spec 15625 51 15626
spec 15620 255 15627
+ 8082 2318
+ 8144 2356
= 15630 15551
+ 1 392
= 6557 15632
spec 15 255 2848
spec 15633 51 15634
refl 15629
law 15636
subst 15631 2318 5062 15635 15637
+ 15502 1
+ 8144 6557
= 15639 15640
+ 15433 5
+ 15642 1
= 15643 15621
all 15644
spec 23 8082 2848
spec 15645 255 15646
spec 15641 51 15647
subst 15616 15629 15617 15638 15648
subst 15616 15617 15500 15628 15649
s 15499
= 1 15615
+ 15499 0
s 15653
+ 15502 0
s 15655
= 15656 208
add0 15499
law 15658
refl 15654
law 15660
subst 15657 15653 15499 15659 15661
addS 15499 0
law 15663
subst 15616 15654 15651 15662 15664
refl 15614
law 15666
subst 15652 15614 15651 15665 15667
= 14360 208
= 14359 1
* 2897 255
* 5062 392
= 15672 1
+ 255 8082
spec 15633 8082 15634
+ 15040 8082
* 51 392
+ 15677 8144
+ 1 8144
= 15678 15679
spec 56 255 2848
refl 15676
law 15682
subst 15680 15040 255 15681 15683
* 5062 1
+ 55 604
= 15685 15686
spec 5912 142 5913
spec 15687 255 15688
subst 15673 15676 15674 15684 15689
subst 15673 15674 15499 15675 15690
= 14359 10225
= 256 1
= 1 2318
= 2318 1
= 11529 208
add0 142
law 15697
refl 5112
law 15699
subst 15696 5111 142 15698 15700
addS 142 0
law 15702
subst 15695 5112 253 15701 15703
refl 2109
law 15705
subst 15694 2109 253 15704 15706
subst 15693 2109 2897 5089 15707
refl 14332
law 15709
subst 15692 253 2897 15708 15710
subst 15670 15671 15499 15691 15711
refl 14333
law 15713
subst 15669 14332 15499 15712 15714
subst 15613 15651 15614 15668 15715
subst 15613 15614 15500 15650 15716
refl 15610
law 15718
subst 15612 14333 15500 15717 15719
= 15360 14365
spec 9170 1 9171
refl 15356
law 15723
subst 15721 8 13 15722 15724
subst 15498 15610 15501 15720 15725
subst 15498 15501 15394 15609 15726
refl 15357
law 15728
subst 15497 15356 15394 15727 15729
subst 15389 15395 15387 15496 15730
subst 15388 15357 15387 15731 15729
+ 15384 15507
+ 4939 142
+ 15397 15734
+ 17 15735
+ 15736 15510
= 15737 1
+ 2907 15383
+ 15380 15739
+ 1 15740
+ 5 15741
+ 393 15735
+ 15396 15743
+ 5 15744
+ 17 15745
= 15746 1
+ 5 15740
+ 1 15748
+ 17 15744
+ 5 15750
= 15751 8
= 15750 1
+ 5 15739
+ 15380 15754
+ 17 15743
+ 15396 15756
= 15757 15415
+ 17 15422
+ 393 25
= 15759 15760
+ 5 128
= 15449 15762
all 15763
spec 34 5 2848
spec 15764 2907 15765
spec 15761 15383 15766
refl 15755
law 15768
subst 15758 15754 15385 15767 15769
+ 17 15415
+ 15396 25
= 15771 15772
spec 15764 15380 15765
spec 15773 15739 15774
subst 15753 15755 15386 15770 15775
refl 15749
law 15777
subst 15752 15748 15386 15776 15778
spec 15764 1 15765
spec 32 15740 15780
subst 15747 15749 15387 15779 15781
+ 15383 15507
+ 5 15783
+ 15735 15510
+ 17 15785
= 15786 25
= 15785 1
+ 2907 15382
+ 15380 15789
+ 1 15790
+ 15381 15791
+ 393 15734
+ 15396 15793
+ 5 15794
+ 15397 15795
= 15796 1
+ 15381 15790
+ 1 15798
+ 15397 15794
+ 5 15800
= 15801 8
= 15800 1
+ 15381 15789
+ 15380 15804
+ 15397 15793
+ 15396 15806
= 15807 15415
+ 15397 15422
+ 15397 1
+ 393 15810
= 15809 15811
+ 15434 1
+ 5 15813
= 15437 15814
all 15815
spec 34 15381 2848
spec 15816 2907 15817
spec 15812 15382 15818
refl 15805
law 15820
subst 15808 15804 15739 15819 15821
+ 15397 15415
+ 15396 15810
= 15823 15824
spec 15816 15380 15817
spec 15825 15789 15826
subst 15803 15805 15740 15822 15827
refl 15799
law 15829
subst 15802 15798 15740 15828 15830
+ 15397 8
+ 5 15810
= 15832 15833
spec 15816 1 15817
spec 15834 15790 15835
subst 15797 15799 15741 15831 15836
+ 15382 15507
+ 15381 15838
+ 15734 15510
+ 15397 15840
= 15841 15810
= 15840 1
+ 2907 127
+ 15380 15844
+ 1 15845
+ 780 15846
+ 393 142
+ 15396 15848
+ 5 15849
+ 4939 15850
= 15851 1
+ 780 15845
+ 1 15853
+ 4939 15849
+ 5 15855
= 15856 8
= 15855 1
+ 780 15844
+ 15380 15859
+ 4939 15848
+ 15396 15861
= 15862 15415
+ 4939 15422
+ 393 4941
= 15864 15865
+ 10267 8
+ 10267 1
+ 5 15868
= 15867 15869
all 15870
spec 34 780 2848
spec 15871 2907 15872
spec 15866 127 15873
refl 15860
law 15875
subst 15863 15859 15789 15874 15876
+ 4939 15415
+ 15396 4941
= 15878 15879
spec 15871 15380 15872
spec 15880 15844 15881
subst 15858 15860 15790 15877 15882
refl 15854
law 15884
subst 15857 15853 15790 15883 15885
spec 15871 1 15872
spec 4943 15845 15887
subst 15852 15854 15791 15886 15888
+ 127 15507
+ 780 15890
+ 142 15510
+ 4939 15892
= 15893 4941
= 15892 1
+ 127 15506
+ 1 15896
+ 142 15509
+ 5 15898
= 15899 8
= 15898 1
+ 127 2907
+ 15380 15902
+ 142 393
+ 15396 15904
= 15905 15415
spec 2930 2907 2931
refl 15903
law 15908
subst 15906 15902 15844 15907 15909
+ 142 15415
+ 15396 143
= 15911 15912
+ 255 8
+ 5 5086
= 15914 15915
all 15916
spec 34 127 2848
spec 15917 15380 15918
spec 15913 2907 15919
subst 15901 15903 15845 15910 15920
refl 15897
law 15922
subst 15900 15896 15845 15921 15923
spec 15917 1 15918
spec 11899 15506 15925
subst 15895 15897 15846 15924 15926
refl 15891
law 15928
subst 15894 15890 15846 15927 15929
+ 15734 1
+ 4939 143
= 15931 15932
+ 10267 5
+ 15934 1
= 15935 15867
all 15936
spec 23 780 2848
spec 15937 127 15938
spec 15933 15507 15939
subst 15843 15891 15847 15930 15940
subst 15843 15847 15791 15889 15941
refl 15839
law 15943
subst 15842 15838 15791 15942 15944
+ 15735 1
+ 15397 15931
= 15946 15947
spec 15439 15382 15440
spec 15948 15507 15949
subst 15788 15839 15792 15945 15950
subst 15788 15792 15741 15837 15951
refl 15784
law 15953
subst 15787 15783 15741 15952 15954
+ 15736 1
+ 17 15946
= 15956 15957
spec 15451 15383 15452
spec 15958 15507 15959
subst 15738 15784 15742 15955 15960
subst 15738 15742 15387 15782 15961
+ 15384 15125
+ 15736 15372
= 15964 15956
= 15372 1
* 15500 1
* 15503 5
= 15968 1
* 15499 1
+ 55 15970
* 15502 5
+ 373 15972
= 15973 1
+ 1 15970
+ 5 15972
= 15976 8
= 15972 1
+ 8356 604
* 8144 5
+ 15980 666
= 15981 1
+ 15380 604
+ 15396 666
= 15984 15415
= 668 10225
spec 66 255 2848
spec 15986 1 15987
refl 15983
law 15989
subst 15985 604 2907 15988 15990
+ 1 666
= 15981 15992
= 15980 1
* 142 2907
* 255 393
= 15996 1
* 2902 255
* 780 1
* 5 604
= 15999 16000
spec 85 142 8426
spec 16001 255 16002
* 758 255
* 602 392
= 16005 10225
refl 16004
law 16007
subst 16006 758 2902 2910 16008
= 1 16005
spec 8521 1 8522
spec 8342 255 16011
subst 16010 16004 15995 16012 16008
subst 15997 16004 15998 16009 16013
subst 15997 15998 15380 16003 16014
* 255 666
= 16016 604
refl 8357
law 16018
subst 16017 604 2907 15988 16019
* 8144 1
* 255 668
= 16021 16022
spec 8521 255 8522
spec 16023 1 16024
subst 15994 8357 15995 16020 16025
subst 15994 15995 15380 16015 16026
refl 15979
law 16028
subst 15993 8356 15380 16027 16029
subst 15982 15983 15506 15991 16030
* 15502 1
+ 16021 668
= 16032 16033
* 15642 1
* 15433 1
+ 16036 59
= 16035 16037
all 16038
spec 80 8082 2848
spec 16039 255 16040
spec 16034 1 16041
subst 15978 15979 15506 16031 16042
refl 15975
law 16044
subst 15977 15970 15506 16043 16045
+ 1 15972
= 15973 16047
refl 15971
law 16049
subst 16048 55 1 6873 16050
subst 15974 15975 15507 16046 16051
* 15503 1
+ 55 16032
= 16053 16054
spec 5912 15499 5913
spec 16055 1 16056
subst 15969 15971 15507 16052 16057
= 15372 64
subst 16059 14333 15500 15717 15375
subst 15966 15967 15507 16058 16060
refl 15963
law 16062
subst 15965 15125 15507 16061 16063
+ 1 15372
= 15378 16065
= 15369 1
= 15369 2884
= 15368 1
= 15368 70
refl 15363
law 16071
subst 16070 14333 15500 15717 16072
subst 16069 15533 15391 15567 16073
refl 15364
law 16075
subst 16068 15363 15391 16074 16076
subst 16067 15418 15384 15455 16077
+ 15364 15125
refl 16079
law 16080
subst 16066 15364 15384 16078 16081
subst 15379 15963 15733 16064 16082
subst 15379 15733 15387 15962 16083
subst 15379 15387 15357 15732 16084
subst 15371 15125 17 15377 16085
subst 15362 15364 392 15367 16086
mp 15358 15359 16087
intro 16088
mp 15355 2848 16089
intro 16090
gen 16091
mp 15349 2848 16092
intro 16093
dne 16094
mp 15346 2848 16095
intro 16096
gen 16097
mp 347 15342 16098
intro 16099
dne 16100
mp 982 15336 16101
intro 16102
intro 16103
intro 16104
gen 16105
gen 16106
gen 16107
gen 16108
gen 16109
mp 992 15329 16110
intro 16111
* 1092 1576
+ 127 16113
= 16114 1
* 1 7016
* 17 6360
* 1 16117
+ 17 1721
+ 5 16119
+ 16118 16120
+ 8409 16121
+ 16116 16122
+ 64 16123
* 5 1576
+ 16125 127
* 16126 253
+ 16127 17
= 1 16128
= 16128 1
+ 16118 16119
+ 8409 16131
+ 16116 16132
+ 64 16133
+ 16134 5
* 5 1716
* 127 6409
* 5 16137
+ 127 7805
+ 16138 16139
+ 8313 16140
+ 16136 16141
+ 6298 16142
+ 16143 17
= 16144 1
+ 16133 5
+ 64 16146
+ 16142 17
+ 6298 16148
+ 6298 1
= 16149 16150
= 16148 1
+ 16132 5
+ 16116 16153
+ 16141 17
+ 16136 16155
+ 16136 1
= 16156 16157
= 16155 1
+ 16131 5
+ 8409 16160
+ 16140 17
+ 8313 16162
+ 8313 1
= 16163 16164
= 16162 1
+ 16119 5
+ 16118 16167
+ 16139 17
+ 16138 16169
+ 16138 1
= 16170 16171
= 16169 1
+ 5 1721
+ 17 16174
+ 127 25
+ 17 128
= 16176 16177
spec 11900 5 11901
spec 16178 1721 16179
+ 1721 5
+ 17 16181
+ 7805 17
+ 127 16183
= 16184 128
+ 7805 1
+ 1 7805
= 16186 16187
spec 15 1721 2848
spec 16188 5 16189
refl 16182
law 16191
subst 16185 16181 16174 16190 16192
+ 16139 1
+ 127 16186
= 16194 16195
spec 11916 1721 11917
spec 16196 5 16197
subst 16173 16182 16175 16193 16198
subst 16173 16175 16120 16180 16199
refl 16168
law 16201
subst 16172 16167 16120 16200 16202
+ 16140 1
+ 16138 16194
= 16204 16205
* 142 6516
* 17 16207
+ 16208 5
+ 16209 1
+ 16208 8
= 16210 16211
all 16212
spec 23 16118 2848
spec 16213 16119 16214
spec 16206 5 16215
subst 16166 16168 16121 16203 16216
refl 16161
law 16218
subst 16165 16160 16121 16217 16219
+ 16141 1
+ 8313 16204
= 16221 16222
* 17 8082
+ 16224 5
+ 16225 1
+ 16224 8
= 16226 16227
all 16228
spec 23 8409 2848
spec 16229 16131 16230
spec 16223 5 16231
subst 16159 16161 16122 16220 16232
refl 16154
law 16234
subst 16158 16153 16122 16233 16235
+ 16142 1
+ 16136 16221
= 16237 16238
* 17 1198
+ 16240 5
+ 16241 1
+ 16240 8
= 16242 16243
all 16244
spec 23 16116 2848
spec 16245 16132 16246
spec 16239 5 16247
subst 16152 16154 16123 16236 16248
refl 16147
law 16250
subst 16151 16146 16123 16249 16251
+ 16143 1
+ 6298 16237
= 16253 16254
+ 16181 1
+ 1721 8
= 16256 16257
all 16258
spec 23 64 2848
spec 16259 16133 16260
spec 16255 5 16261
subst 16145 16147 16124 16252 16262
= 16128 42
= 16127 1
+ 8409 17
+ 64 16266
* 16267 2881
+ 8313 127
+ 6298 16269
* 16270 2897
= 16271 1
+ 64 16116
+ 16273 16132
+ 6298 16136
+ 16275 1
+ 6298 16157
= 16276 16277
spec 16259 16116 16260
spec 16278 16132 16279
* 64 2881
* 16266 2881
+ 16281 16282
* 6298 2897
* 16269 2897
+ 16284 16285
= 16286 1
+ 16273 16282
+ 16275 16285
= 16289 16276
= 16285 1
+ 8409 16118
+ 16292 16119
+ 8313 16138
+ 16294 1
+ 8313 16171
= 16295 16296
spec 16229 16118 16230
spec 16297 16119 16298
* 8409 2881
* 17 2881
+ 16300 16301
* 8313 2897
* 127 2897
+ 16303 16304
= 16305 1
+ 16292 16301
+ 16294 16304
= 16308 16295
= 16304 1
+ 5067 1721
* 127 51
+ 16312 7805
= 16313 16187
refl 16311
law 16315
subst 16314 5067 17 7855 16316
* 127 457
+ 16312 446
= 16318 16319
* 142 8
+ 756 758
= 16321 16322
all 16323
spec 74 17 2848
spec 16324 51 16325
spec 16320 127 16326
subst 16310 16311 16119 16317 16327
refl 16307
law 16329
subst 16309 16301 16119 16328 16330
+ 1 16304
= 16305 16332
= 16303 1
* 8409 51
* 8409 127
+ 16335 16336
* 8313 51
* 8313 142
+ 16338 16339
= 16340 1
+ 8409 16336
+ 8313 16339
= 16343 16164
= 16339 1
* 1721 127
* 1 16346
* 7805 142
* 5 16348
= 16349 59
spec 8478 127 8479
refl 16347
law 16352
subst 16350 16346 16117 16351 16353
* 8313 1
* 5 8476
= 16355 16356
spec 85 1721 8426
spec 16357 127 16358
subst 16345 16347 16118 16354 16359
refl 16342
law 16361
subst 16344 16336 16118 16360 16362
+ 1 16339
= 16340 16364
spec 53 8409 2848
refl 16337
law 16367
subst 16365 16335 8409 16366 16368
subst 16341 16342 16292 16363 16369
* 8313 457
+ 16338 16355
= 16371 16372
* 16224 8
* 16224 5
* 16224 1
+ 16375 16376
= 16374 16377
all 16378
spec 74 8409 2848
spec 16379 51 16380
spec 16373 127 16381
subst 16334 16337 16292 16370 16382
refl 16302
law 16384
subst 16333 16300 16292 16383 16385
subst 16306 16307 16293 16331 16386
* 16269 1
+ 16355 446
= 16388 16389
* 16225 1
+ 16376 59
= 16391 16392
all 16393
spec 80 8409 2848
spec 16394 17 16395
spec 16390 2881 16396
subst 16291 16302 16293 16387 16397
subst 16291 16293 16132 16299 16398
refl 16288
law 16400
subst 16290 16282 16132 16399 16401
+ 1 16285
= 16286 16403
= 16284 1
* 64 51
* 64 127
+ 16406 16407
* 6298 51
* 6298 142
+ 16409 16410
= 16411 1
+ 64 16407
+ 6298 16410
= 16414 16150
* 6298 1
* 5 70
= 16416 16417
spec 85 5 8426
spec 16418 127 16419
refl 16413
law 16421
subst 16415 16407 16116 16420 16422
+ 1 16410
= 16411 16424
spec 53 64 2848
refl 16408
law 16427
subst 16425 16406 64 16426 16428
subst 16412 16413 16273 16423 16429
* 6298 457
+ 16409 16416
= 16431 16432
* 1721 8
* 1721 5
+ 16435 8448
= 16434 16436
all 16437
spec 74 64 2848
spec 16438 51 16439
spec 16433 127 16440
subst 16405 16408 16273 16430 16441
refl 16283
law 16443
subst 16404 16281 16273 16442 16444
subst 16287 16288 16274 16402 16445
* 16270 1
+ 16416 16388
= 16447 16448
* 16181 1
+ 8448 59
= 16450 16451
all 16452
spec 80 64 2848
spec 16453 16266 16454
spec 16449 2881 16455
subst 16272 16283 16274 16446 16456
subst 16272 16274 16134 16280 16457
* 16267 276
* 16270 253
= 16460 16447
refl 16459
law 16462
subst 16461 276 2881 5123 16463
* 1 253
= 16127 16465
= 16126 1
+ 64 8409
+ 16468 17
+ 6298 8313
+ 16470 1
+ 6298 16164
= 16471 16472
spec 16259 8409 16260
spec 16473 17 16474
= 16126 11147
= 16125 1
* 1 16174
* 5 25
+ 6298 59
= 16479 16480
spec 73 5 7499
spec 16481 1721 16482
= 16125 59
= 1576 1
= 1576 42
refl 961
law 16487
subst 16486 871 1721 8418 16488
subst 16485 16181 16174 16190 16489
refl 964
law 16491
subst 16484 961 16174 16490 16492
subst 16477 16478 16468 16483 16493
refl 965
law 16495
subst 16476 964 16468 16494 16496
subst 16467 16469 16267 16475 16497
refl 966
law 16499
subst 16466 965 16267 16498 16500
subst 16265 16459 16268 16464 16501
subst 16265 16268 16134 16458 16502
refl 967
law 16504
subst 16264 966 16134 16503 16505
subst 16130 16135 16124 16263 16506
subst 16129 967 16124 16507 16505
+ 16118 16174
+ 8409 16509
+ 16116 16510
+ 64 16511
+ 17 16512
+ 17 7805
+ 16138 16514
+ 8313 16515
+ 16136 16516
+ 6298 16517
+ 127 16518
= 16519 1
+ 17 16511
+ 64 16521
+ 127 16517
+ 6298 16523
= 16524 16150
= 16523 1
+ 17 16510
+ 16116 16527
+ 127 16516
+ 16136 16529
= 16530 16157
= 16529 1
+ 17 16509
+ 8409 16533
+ 127 16515
+ 8313 16535
= 16536 16164
= 16535 1
+ 16118 16175
+ 127 16514
+ 16138 16540
= 16541 16171
refl 16539
law 16543
subst 16542 16175 16120 16180 16544
+ 127 16171
+ 16138 128
= 16546 16547
spec 11900 16118 11901
spec 16548 16174 16549
subst 16538 16539 16121 16545 16550
refl 16534
law 16552
subst 16537 16533 16121 16551 16553
+ 127 16164
+ 8313 128
= 16555 16556
spec 11900 8409 11901
spec 16557 16509 16558
subst 16532 16534 16122 16554 16559
refl 16528
law 16561
subst 16531 16527 16122 16560 16562
+ 127 16157
+ 16136 128
= 16564 16565
spec 11900 16116 11901
spec 16566 16510 16567
subst 16526 16528 16123 16563 16568
refl 16522
law 16570
subst 16525 16521 16123 16569 16571
+ 127 16150
+ 6298 128
= 16573 16574
spec 11900 64 11901
spec 16575 16511 16576
subst 16520 16522 16124 16572 16577
= 16114 128
= 16113 1
+ 1 590
+ 51 16581
* 16582 16174
+ 51 5053
* 16584 16514
= 16585 1
+ 16116 16292
+ 64 16587
+ 16174 16588
+ 16136 16294
+ 6298 16590
+ 16514 16591
= 16592 1
+ 16118 1721
+ 8409 16594
+ 16116 16595
+ 64 16596
+ 5 16597
+ 16138 7805
+ 8313 16599
+ 16136 16600
+ 6298 16601
+ 17 16602
= 16603 1
+ 5 16596
+ 64 16605
+ 17 16601
+ 6298 16607
= 16608 16150
= 16607 1
+ 5 16595
+ 16116 16611
+ 17 16600
+ 16136 16613
= 16614 16157
= 16613 1
+ 5 16594
+ 8409 16617
+ 17 16599
+ 8313 16619
= 16620 16164
+ 17 16171
+ 16138 25
= 16622 16623
spec 15764 16118 15765
spec 16624 1721 16625
refl 16618
law 16627
subst 16621 16617 16509 16626 16628
+ 17 16164
+ 8313 25
= 16630 16631
spec 15764 8409 15765
spec 16632 16594 16633
subst 16616 16618 16510 16629 16634
refl 16612
law 16636
subst 16615 16611 16510 16635 16637
+ 17 16157
+ 16136 25
= 16639 16640
spec 15764 16116 15765
spec 16641 16595 16642
subst 16610 16612 16511 16638 16643
refl 16606
law 16645
subst 16609 16605 16511 16644 16646
+ 17 16150
+ 6298 25
= 16648 16649
spec 15764 64 15765
spec 16650 16596 16651
subst 16604 16606 16512 16647 16652
+ 1721 16588
+ 5 16654
+ 7805 16591
+ 17 16656
= 16657 25
= 16656 1
+ 1721 16587
+ 64 16660
+ 7805 16590
+ 6298 16662
= 16663 16150
= 16662 1
+ 1721 16292
+ 16116 16666
+ 7805 16294
+ 16136 16668
= 16669 16157
= 16668 1
+ 1721 16118
+ 8409 16672
+ 7805 16138
+ 8313 16674
= 16675 16164
spec 16188 16118 16189
refl 16673
law 16678
subst 16676 16672 16594 16677 16679
+ 7805 16164
+ 8313 16186
= 16681 16682
+ 8082 8
+ 8082 1
+ 5 16685
= 16684 16686
all 16687
spec 34 1721 2848
spec 16688 8409 16689
spec 16683 16118 16690
subst 16671 16673 16595 16680 16691
refl 16667
law 16693
subst 16670 16666 16595 16692 16694
+ 7805 16157
+ 16136 16186
= 16696 16697
spec 16688 16116 16689
spec 16698 16292 16699
subst 16665 16667 16596 16695 16700
refl 16661
law 16702
subst 16664 16660 16596 16701 16703
+ 7805 16150
+ 6298 16186
= 16705 16706
spec 16688 64 16689
spec 16707 16587 16708
subst 16659 16661 16597 16704 16709
refl 16655
law 16711
subst 16658 16654 16597 16710 16712
+ 16514 1
+ 17 16186
= 16714 16715
spec 15451 1721 15452
spec 16716 16588 16717
subst 16593 16655 16598 16713 16718
subst 16593 16598 16512 16653 16719
* 51 16174
* 16581 16174
+ 16721 16722
* 51 16514
* 5053 16514
+ 16724 16725
= 16726 1
+ 16174 16722
+ 16514 16725
= 16729 16714
= 16725 1
+ 16116 16118
+ 16468 16732
+ 16136 16138
+ 16470 16734
= 16735 1
+ 8409 16732
+ 64 16737
+ 8313 16734
+ 6298 16739
= 16740 16150
+ 8313 16157
+ 16136 16164
= 16742 16743
+ 16224 1
+ 5 16745
= 16227 16746
all 16747
spec 34 8409 2848
spec 16748 16116 16749
spec 16744 16118 16750
refl 16738
law 16752
subst 16741 16737 16587 16751 16753
spec 16473 16732 16474
subst 16736 16738 16588 16754 16755
* 590 16174
+ 16478 16757
* 5 16514
* 3671 16514
+ 16759 16760
= 16761 1
+ 16468 16757
+ 16470 16760
= 16764 16471
= 16760 1
* 590 5
* 590 1721
+ 16767 16768
* 3671 17
* 3671 7805
+ 16770 16771
= 16772 1
+ 16116 16768
+ 16136 16771
= 16775 16157
= 16771 1
* 127 1721
* 1 16778
* 142 7805
* 5 16780
= 16781 59
= 16780 1
* 871 127
* 1575 142
= 16785 2902
refl 16784
law 16787
subst 16786 871 1721 8418 16788
= 1 16785
* 142 446
= 8396 16791
spec 8343 17 8344
spec 16792 127 16793
subst 16790 16784 16778 16794 16788
subst 16783 16784 16346 16789 16795
subst 16783 16346 16117 16351 16796
refl 16779
law 16798
subst 16782 16778 16117 16797 16799
spec 8425 1721 8427
subst 16777 16779 16118 16800 16801
refl 16774
law 16803
subst 16776 16768 16118 16802 16804
+ 1 16771
= 16772 16806
= 16770 1
* 1 163
* 5 161
= 16810 59
refl 16809
law 16812
subst 16811 163 7016 7029 16813
spec 8425 5 8427
subst 16808 16809 16116 16814 16815
refl 16769
law 16817
subst 16807 16767 16116 16816 16818
subst 16773 16774 16732 16805 16819
* 3671 25
+ 16770 8423
= 16821 16822
* 1711 8
* 1711 5
* 1711 1
+ 16825 16826
= 16824 16827
all 16828
spec 74 590 2848
spec 16829 5 16830
spec 16823 1721 16831
subst 16766 16769 16732 16820 16832
refl 16763
law 16834
subst 16765 16757 16732 16833 16835
+ 1 16760
= 16761 16837
refl 16758
law 16839
subst 16838 16478 16468 16483 16840
subst 16762 16763 16733 16836 16841
* 5053 1
+ 59 8423
= 16843 16844
spec 79 590 15605
spec 16845 16174 16846
subst 16731 16758 16733 16842 16847
subst 16731 16733 16588 16756 16848
refl 16728
law 16850
subst 16730 16722 16588 16849 16851
+ 1 16725
= 16726 16853
= 16724 1
* 51 1721
+ 373 16856
* 51 7805
+ 6830 16858
= 16859 1
+ 5 16856
+ 17 16858
= 16862 25
spec 56 1721 2848
refl 16861
law 16865
subst 16863 16856 1721 16864 16866
+ 1 16858
= 16859 16868
refl 16857
law 16870
subst 16869 373 5 7180 16871
subst 16860 16861 16174 16867 16872
* 51 25
+ 6830 55
= 16874 16875
spec 5892 5 5893
spec 16876 1721 16877
subst 16855 16857 16174 16873 16878
refl 16723
law 16880
subst 16854 16721 16174 16879 16881
subst 16727 16728 16589 16852 16882
* 16584 1
+ 55 16843
= 16884 16885
spec 5912 16581 5913
spec 16886 16174 16887
subst 16586 16723 16589 16883 16888
subst 16586 16589 16512 16720 16889
* 16582 961
* 16584 1576
= 16892 16884
refl 16891
law 16894
subst 16893 961 16174 16490 16895
* 1 1576
= 16113 16897
= 1092 1
+ 16581 51
+ 5053 51
= 16901 1
+ 51 590
+ 1 16903
+ 5 457
= 16905 5860
spec 34 1 2848
spec 33 51 16907
spec 16906 590 16908
+ 590 51
+ 1 16910
+ 5 4948
= 16912 8
+ 3671 1
+ 1 3671
= 16914 16915
spec 15 590 2848
spec 16916 51 16917
refl 16911
law 16919
subst 16913 16910 16903 16918 16920
+ 5053 1
+ 5 16914
= 16922 16923
spec 22 590 15493
spec 16924 51 16925
subst 16902 16911 16904 16921 16926
subst 16902 16904 16582 16909 16927
s 16581
= 1 16901
+ 16581 0
s 16931
+ 5053 0
s 16933
= 16934 208
add0 16581
law 16936
refl 16932
law 16938
subst 16935 16931 16581 16937 16939
addS 16581 0
law 16941
subst 16902 16932 16929 16940 16942
refl 16900
law 16944
subst 16930 16900 16929 16943 16945
= 1092 208
= 261 1
* 2881 1
* 2897 5
= 16950 1
+ 55 446
+ 373 756
= 16953 1
+ 1 446
+ 5 756
= 16956 8
refl 16955
law 16958
subst 16957 446 590 8432 16959
+ 1 756
= 16953 16961
refl 16952
law 16963
subst 16962 55 1 6873 16964
subst 16954 16955 16581 16960 16965
spec 7187 1 7188
subst 16951 16952 16581 16966 16967
= 261 64
refl 281
law 16970
subst 16969 276 2881 5123 16971
subst 16948 16949 16581 16968 16972
refl 960
law 16974
subst 16947 281 16581 16973 16975
subst 16899 16929 16900 16946 16976
subst 16899 16900 16582 16928 16977
refl 962
law 16979
subst 16898 960 16582 16978 16980
subst 16580 16891 16583 16896 16981
subst 16580 16583 16512 16890 16982
refl 963
law 16984
subst 16579 962 16512 16983 16985
subst 16115 16513 16124 16578 16986
subst 16115 16124 967 16508 16987
gen 16988
gen 16989
gen 16990
gen 16991
mp 972 16112 16992
intro 16993
imp 941 14920
all 16995
imp 16996 89
all 16997
imp 16998 89
imp 219 16999
all 17000
spec 17000 1 2848
mp 107 17002 6932
intro 17003
imp 293 14920
all 17005
imp 17006 89
all 17007
imp 17008 89
imp 249 17009
imp 17000 17010
all 17011
imp 5578 950
all 17013
imp 17014 89
all 17015
imp 17016 89
imp 112 17017
ind 17000
s 9563
* 17020 1
* 309 0
s 17022
= 17021 17023
imp 17024 89
all 17025
imp 17026 89
imp 5578 17027
all 17028
spec 17015 0 2848
mp 17029 17030 5606
intro 17031
intro 17032
mp 17018 17019 17033
spec 14862 5 14863
mp 117 17035 14865
mp 249 17036 2848
mp 219 2848 17037
* 14360 17
s 17039
= 14930 17040
imp 17041 89
all 17042
imp 17043 89
imp 8660 17044
all 17045
imp 17046 89
all 17047
imp 17048 89
* 902 5
= 17050 15126
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
all 17055
* 1016 5
= 17057 15138
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 1543 17064
imp 6539 17065
imp 14358 17066
imp 8717 17067
imp 9557 3262
imp 819 17069
all 17070
* 1111 5
s 15164
= 17072 17073
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 249 17080
imp 8647 17081
imp 17071 17082
imp 8746 17083
all 17084
imp 886 3317
imp 819 17086
all 17087
* 1143 5
* 13663 1
s 17090
= 17089 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 249 17098
imp 897 17099
imp 17088 17100
imp 8784 17101
all 17102
all 17103
spec 918 127 2848
spec 17104 17 17105
spec 17085 17 17106
spec 17068 5 17107
mp 882 17108 2848
mp 893 17109 2848
mp 6535 17110 6575
mp 1165 17111 2848
* 15269 17
s 17113
= 15297 17114
imp 17115 89
all 17116
imp 17117 89
imp 10619 17118
all 17119
imp 17120 89
all 17121
imp 17122 89
= 7 486
imp 17124 89
all 17125
imp 17126 89
* 14617 1
* 14648 17
s 17129
= 17128 17130
imp 17131 89
all 17132
imp 17133 89
imp 17127 17134
all 17135
imp 17136 89
all 17137
imp 17138 89
* 142 17114
+ 17140 17
* 15269 17141
s 17142
= 15297 17143
imp 17144 89
all 17145
imp 17146 89
imp 10619 17147
all 17148
* 17 15126
+ 17150 1
spec 17137 17151 2848
* 1143 1
= 17153 5
imp 17154 89
all 17155
imp 17156 89
s 15372
* 14984 17158
* 127 17158
+ 17160 5
* 14360 17161
s 17162
= 1 17143
* 15269 1
s 17165
* 142 17166
+ 17167 1
* 15269 17168
s 17169
* 15271 17166
= 17170 17171
* 14648 1
s 17173
* 5 17174
+ 17175 1
* 14648 17176
s 17177
* 14648 5
s 17179
* 17180 17174
= 17178 17181
all 17182
spec 929 14360 2848
spec 17183 127 17184
spec 17172 5 17185
refl 17163
law 17187
subst 17164 17163 17159 17186 17188
imp 2215 89
* 15271 17114
= 15297 17191
imp 17192 89
all 17193
imp 17194 89
* 14648 255
s 17196
= 17153 17197
imp 17198 89
all 17199
imp 17200 89
* 17197 5
= 17153 17202
imp 17203 89
all 17204
imp 17205 89
imp 17201 17206
= 15221 17
imp 17208 89
all 17209
imp 17210 89
= 15221 69
imp 17212 89
all 17213
imp 17214 89
imp 17211 17215
all 17216
* 208 392
s 17218
spec 728 17219 2848
spec 17217 14984 17220
spec 17207 17158 17221
= 17128 17197
imp 17223 89
all 17224
imp 17225 89
imp 9100 17226
spec 17227 1 2848
spec 224 142 7698
spec 828 142 8661
mp 10619 17230 2848
mp 13806 17229 17231
mp 17190 17232 2848
mp 1584 17228 17233
mp 15301 17222 17234
mp 17195 2848 17235
intro 17236
* 14648 127
s 17238
* 17197 17239
= 17128 17240
imp 17241 89
all 17242
imp 17243 89
subst 1410 1 142 2848 5646
* 486 543
s 17246
* 17247 1
= 17248 5
imp 17249 89
all 17250
imp 17251 89
* 17158 14984
= 1 17191
* 15271 1
* 1 15271
= 17255 17256
spec 66 14984 2848
spec 17257 17158 17258
refl 17159
law 17260
subst 17254 17159 17253 17259 17261
* 13633 1
= 17263 17114
imp 17264 89
all 17265
imp 17266 89
= 17248 17239
imp 17268 89
all 17269
imp 17270 89
* 17239 5
= 17248 17272
imp 17273 89
all 17274
imp 17275 89
imp 17271 17276
* 3034 1148
s 17278
* 17279 1
= 17280 17
imp 17281 89
all 17282
imp 17283 89
= 17280 69
imp 17285 89
all 17286
imp 17287 89
imp 17284 17288
all 17289
spec 728 13604 2848
spec 17290 17158 17291
spec 17277 14984 17292
* 13604 17
= 17294 17158
spec 17265 17 2848
mp 17295 17296 2848
intro 17297
mp 17267 17293 17298
subst 17252 17253 17159 17262 17299
subst 17244 142 1 17245 17300
mp 17195 2848 17301
intro 17302
mp 17190 17237 17303
intro 17304
dne 17305
subst 17157 17159 17163 17189 17306
intro 17307
gen 17308
mp 17149 17152 17309
intro 17310
mp 17139 2848 17311
intro 17312
gen 17313
mp 17053 2848 17314
intro 17315
dne 17316
mp 17123 2848 17317
intro 17318
gen 17319
mp 17056 17112 17320
intro 17321
dne 17322
mp 17049 2848 17323
intro 17324
gen 17325
mp 16998 17038 17326
intro 17327
dne 17328
intro 17329
intro 17330
gen 17331
mp 17012 17034 17332
mp 17001 17004 17333
intro 17334
intro 17335
gen 17336
gen 17337
mp 959 16994 17338
intro 17339
* 17 6982
+ 17341 5
* 127 17342
s 17343
= 17344 1
* 5 1930
* 1 17346
+ 6301 6298
+ 17347 17348
+ 51 17349
s 871
* 17351 6982
= 1 17352
= 17352 1
+ 51 6298
+ 51 6301
* 17355 17356
+ 51 1721
* 17358 7017
= 17359 1
+ 17347 6298
+ 17356 17361
* 5 16117
+ 17363 1721
+ 7017 17364
= 17365 1
+ 6301 17361
+ 51 17367
+ 7016 17364
+ 51 17369
= 17370 457
+ 17363 1
+ 7016 17372
+ 7016 1
+ 17363 17374
= 17373 17375
+ 1716 8
+ 5 7021
= 17377 17378
all 17379
spec 34 6301 2848
spec 17380 17347 17381
spec 17376 6298 17382
refl 17368
law 17384
subst 17371 17367 17349 17383 17385
+ 7017 1
+ 51 17374
= 17387 17388
spec 5862 6301 5863
spec 17389 17361 17390
subst 17366 17368 17350 17386 17391
* 51 17356
* 6298 17356
+ 17393 17394
* 51 7017
* 1721 7017
+ 17396 17397
= 17398 1
+ 17356 17394
+ 7017 17397
= 17401 17387
= 17397 1
+ 6298 17347
+ 1721 1
+ 1 1721
= 17405 17406
spec 15 6298 2848
spec 17407 17347 17408
* 6298 6301
+ 16409 17410
* 1721 51
* 1721 7016
+ 17412 17413
= 17414 1
+ 6298 17410
+ 1721 17413
= 17417 17405
= 17413 1
* 1 1930
* 5 17420
* 5 6360
* 17 17422
= 17423 1
* 64 1930
spec 16418 1930 16419
* 59 1930
* 69 6360
* 1 6360
= 17428 17429
refl 17427
law 17431
subst 17430 59 64 6304 17432
= 1 17428
spec 8328 1 8329
spec 84 1930 17435
subst 17434 17427 17421 17436 17432
subst 17424 17427 17425 17433 17437
subst 17424 17425 17347 17426 17438
* 17 6301
* 5 17440
* 127 7016
* 17 17442
= 17443 70
= 17442 1
* 6301 17
spec 8455 17 8456
* 70 17
* 163 127
= 17449 590
refl 17448
law 17451
subst 17450 70 6301 7941 17452
= 1 17449
spec 8327 17 8466
subst 17454 17448 17440 17455 17452
subst 17445 17448 17446 17453 17456
subst 17445 17446 17420 17447 17457
refl 17441
law 17459
subst 17444 17440 17420 17458 17460
spec 10341 6301 10342
subst 17419 17441 17421 17461 17462
subst 17419 17421 17347 17439 17463
refl 17416
law 17465
subst 17418 17410 17347 17464 17466
+ 1 17413
= 17414 17468
spec 53 6298 2848
refl 17411
law 17471
subst 17469 16409 6298 17470 17472
subst 17415 17416 17404 17467 17473
* 1721 457
+ 17412 8448
= 17475 17476
* 7805 8
+ 8315 8476
= 17478 17479
all 17480
spec 74 6298 2848
spec 17481 51 17482
spec 17477 6301 17483
subst 17403 17411 17404 17474 17484
subst 17403 17404 17361 17409 17485
refl 17400
law 17487
subst 17402 17394 17361 17486 17488
+ 1 17397
= 17398 17490
= 17396 1
* 51 6301
+ 1821 17493
* 51 7016
+ 1821 17495
= 17496 1
+ 51 17493
+ 51 17495
= 17499 457
spec 56 6301 2848
refl 17498
law 17502
subst 17500 17493 6301 17501 17503
+ 1 17495
= 17496 17505
refl 17494
law 17507
subst 17506 1821 51 5876 17508
subst 17497 17498 17356 17504 17509
spec 5888 6301 5894
subst 17492 17494 17356 17510 17511
refl 17395
law 17513
subst 17491 17393 17356 17512 17514
subst 17399 17400 17362 17489 17515
* 17358 1
+ 55 8448
= 17517 17518
spec 5912 6298 5913
spec 17519 17356 17520
subst 17360 17395 17362 17516 17521
subst 17360 17362 17350 17392 17522
* 17355 920
* 17358 6982
= 17525 17517
= 6982 1
+ 6301 51
+ 1 7016
= 17374 17529
spec 15 6301 2848
spec 17530 51 17531
s 6301
= 1 7020
= 7020 1
+ 6301 0
s 17536
= 7040 208
add0 6301
law 17539
refl 17537
law 17541
subst 17538 17536 6301 17540 17542
addS 6301 0
law 17544
subst 17535 17537 17533 17543 17545
refl 17528
law 17547
subst 17534 17528 17533 17546 17548
= 6982 208
refl 920
law 17551
subst 17550 70 6301 7941 17552
subst 17527 17533 17528 17549 17553
subst 17527 17528 17356 17532 17554
refl 17524
law 17556
subst 17526 920 17356 17555 17557
* 1 6982
= 17352 17559
= 17351 1
+ 6298 51
spec 17407 51 17408
s 6298
+ 1721 51
= 1 17565
= 17565 1
+ 6298 0
s 17568
+ 1721 0
s 17570
= 17571 208
add0 6298
law 17573
refl 17569
law 17575
subst 17572 17568 6298 17574 17576
addS 6298 0
law 17578
subst 17567 17569 17564 17577 17579
refl 17562
law 17581
subst 17566 17562 17564 17580 17582
= 17351 208
refl 925
law 17585
subst 17584 69 6298 7827 17586
subst 17561 17564 17562 17583 17587
subst 17561 17562 17355 17563 17588
refl 926
law 17590
subst 17560 925 17355 17589 17591
subst 17354 17524 17357 17558 17592
subst 17354 17357 17350 17523 17593
subst 17353 926 17350 17594 17591
+ 17349 51
+ 7016 1721
+ 17363 17597
+ 17598 51
= 17599 1
+ 51 17348
+ 17347 17601
+ 17363 457
+ 51 17372
= 17603 17604
* 17 16137
+ 17606 8
+ 17606 1
+ 5 17608
= 17607 17609
all 17610
spec 34 17347 2848
spec 17611 51 17612
spec 17605 17348 17613
+ 17348 51
+ 17347 17615
+ 17597 51
+ 17363 17617
= 17618 17372
= 17617 1
+ 6301 17355
+ 7016 457
= 17622 17388
spec 17380 51 17381
spec 17623 6298 17624
+ 6301 17562
+ 7016 17565
= 17627 17374
refl 17626
law 17629
subst 17628 17562 17355 17563 17630
+ 17597 1
+ 7016 17405
= 17632 17633
+ 1716 5
+ 17635 1
= 17636 17377
all 17637
spec 23 6301 2848
spec 17638 6298 17639
spec 17634 51 17640
subst 17620 17626 17621 17631 17641
subst 17620 17621 17601 17625 17642
refl 17616
law 17644
subst 17619 17615 17601 17643 17645
+ 17598 1
+ 17363 17632
= 17647 17648
+ 17606 5
+ 17650 1
= 17651 17607
all 17652
spec 23 17347 2848
spec 17653 17348 17654
spec 17649 51 17655
subst 17600 17616 17602 17646 17656
subst 17600 17602 17350 17614 17657
s 17349
= 1 17599
+ 17349 0
s 17661
+ 17598 0
s 17663
= 17664 208
add0 17349
law 17666
refl 17662
law 17668
subst 17665 17661 17349 17667 17669
addS 17349 0
law 17671
subst 17600 17662 17659 17670 17672
refl 17596
law 17674
subst 17660 17596 17659 17673 17675
= 17344 208
= 17343 1
* 1 6298
+ 17679 5
+ 1 17680
* 17 17681
* 5 1721
+ 17683 17
+ 5 17684
* 127 17685
= 17686 1
* 17 17680
+ 70 17688
* 127 17684
+ 163 17690
= 17691 1
+ 6301 17688
+ 7016 17690
= 17694 17374
= 17690 1
* 17 17679
+ 17697 69
* 127 17683
+ 17699 871
= 17700 1
+ 17347 69
+ 17363 871
= 17703 17372
refl 17702
law 17705
subst 17704 69 6298 7827 17706
+ 1 871
= 17700 17708
= 17699 1
* 17 6298
* 1 17711
* 5 16778
= 17713 59
= 16778 1
* 6298 17
spec 10341 17 10342
* 69 17
= 16784 590
refl 17718
law 17720
subst 17719 69 6298 7827 17721
= 1 16784
spec 10351 17 10352
subst 17723 17718 17711 17724 17721
subst 17715 17718 17716 17722 17725
subst 17715 17716 17346 17717 17726
refl 17712
law 17728
subst 17714 17711 17346 17727 17729
* 6301 6298
spec 8455 6298 8456
* 70 6298
* 163 1721
= 17734 8409
refl 17733
law 17736
subst 17735 70 6301 7941 17737
= 1 17734
spec 8327 6298 8466
subst 17739 17733 17697 17740 17737
subst 17710 17733 17731 17738 17741
subst 17710 17731 17712 17732 17742
subst 17710 17712 17347 17730 17743
refl 17698
law 17745
subst 17709 17697 17347 17744 17746
subst 17701 17702 17361 17707 17747
+ 17683 1
* 127 17749
+ 17699 446
= 17750 17751
spec 16324 17679 16325
spec 17752 5 17753
subst 17696 17698 17361 17748 17754
refl 17693
law 17756
subst 17695 17688 17361 17755 17757
+ 1 17690
= 17691 17759
refl 17689
law 17761
subst 17760 70 6301 7941 17762
subst 17692 17693 17367 17758 17763
spec 16324 1 16325
spec 5079 17680 17765
subst 17687 17689 17367 17764 17766
subst 17687 17367 17349 17383 17767
= 17343 446
= 17342 1
+ 17680 1
+ 17684 5
= 17772 1
+ 17679 13
+ 17683 8
+ 5 17749
= 17775 17776
* 17 7805
+ 17778 8
+ 17778 1
+ 5 17780
= 17779 17781
all 17782
spec 34 17679 2848
spec 17783 1 17784
spec 17777 5 17785
+ 17679 8
+ 17683 18
= 17788 17749
refl 17787
law 17790
subst 17789 8 13 15722 17791
+ 17684 1
+ 17683 25
= 17793 17794
+ 17778 5
+ 17796 1
= 17797 17779
all 17798
spec 23 17679 2848
spec 17799 5 17800
spec 17795 1 17801
subst 17773 17787 17774 17792 17802
subst 17773 17774 17681 17786 17803
= 17342 13
= 17341 1
* 5 17356
* 17 7017
= 17808 1
+ 5 17679
spec 9170 17679 9171
* 5 6301
+ 5065 17812
* 17 7016
+ 5067 17814
= 17815 1
+ 5 17812
+ 17 17814
= 17818 25
= 17814 1
* 64 17
spec 16418 17 16419
* 59 17
* 69 127
= 17824 590
refl 17823
law 17826
subst 17825 59 64 6304 17827
= 1 17824
spec 84 17 17435
subst 17829 17823 17812 17830 17827
subst 17820 17823 17821 17828 17831
subst 17820 17821 17679 17822 17832
refl 17817
law 17834
subst 17819 17812 17679 17833 17835
+ 1 17814
= 17815 17837
refl 17813
law 17839
subst 17838 5065 5 5070 17840
subst 17816 17817 17810 17836 17841
spec 5076 6301 5082
subst 17809 17813 17810 17842 17843
subst 17809 17810 17680 17811 17844
= 17341 70
refl 921
law 17847
subst 17846 920 17356 17555 17848
subst 17806 17807 17680 17845 17849
refl 922
law 17851
subst 17805 921 17680 17850 17852
subst 17770 17771 17681 17804 17853
refl 923
law 17855
subst 17769 922 17681 17854 17856
subst 17678 17682 17349 17768 17857
refl 924
law 17859
subst 17677 923 17349 17858 17860
subst 17345 17659 17596 17676 17861
subst 17345 17596 17350 17658 17862
subst 17345 17350 926 17595 17863
gen 17864
gen 17865
gen 17866
mp 930 17340 17867
intro 17868
* 12956 5
* 13604 1
s 17871
= 17870 17872
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
= 58 255
imp 17880 89
all 17881
spec 14357 208 2848
spec 461 1 2848
mp 461 17883 17884
spec 8668 127 8669
+ 208 5
= 17887 17
spec 939 5 2848
+ 6 17
= 17890 1
+ 51 13
+ 183 5
= 1 17893
= 17893 1
+ 11115 5
= 17896 1
+ 51 18
= 17898 457
refl 5860
law 17900
subst 17899 8 13 15722 17901
+ 11115 1
+ 51 25
= 17903 17904
spec 5862 5 5863
spec 17905 1 17906
subst 17897 5860 17892 17902 17907
= 17893 13
= 183 1
spec 9170 51 9171
= 1 2515
= 2515 1
= 11154 208
add0 5
law 17915
refl 6859
law 17917
subst 17914 6858 5 17916 17918
addS 5 0
law 17920
subst 17913 6859 6 17919 17921
refl 3819
law 17923
subst 17912 3819 6 17922 17924
subst 17910 3819 5858 17911 17925
refl 7
law 17927
subst 17909 6 5858 17926 17928
subst 17895 5859 17892 17908 17929
subst 17894 7 17892 17930 17928
+ 457 5
spec 5861 5 7476
= 17890 42
refl 17887
law 17935
subst 17934 208 457 6880 17936
subst 17891 17932 17892 17933 17937
subst 17891 17892 7 17931 17938
subst 17891 7 17 2848 17939
mp 17888 17889 17940
intro 17941
mp 941 17886 17942
mp 6432 17943 2848
mp 1543 17885 17944
* 14499 5
s 17263
= 17946 17947
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
* 12956 1
* 12955 12955
* 12955 17956
s 17957
= 17955 17958
imp 17959 89
all 17960
= 457 12955
imp 17962 89
all 17963
imp 17964 89
spec 869 898 2848
= 457 261
imp 17967 89
all 17968
imp 17969 89
imp 819 17970
imp 9509 17971
spec 826 183 2848
spec 17972 255 17973
mp 9505 17974 15103
mp 8746 17975 2848
mp 17965 17966 17976
* 256 543
s 17978
* 17979 5
s 17248
= 17980 17981
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
* 253 14498
* 6712 17989
+ 17990 5
* 14499 17991
= 17992 17947
imp 17993 89
all 17994
imp 17995 89
* 276 12955
* 6981 17997
+ 17998 1
spec 17986 17999 2848
* 12956 17999
* 13604 17998
s 18002
= 18001 18003
spec 17994 17998 2848
= 17992 1
* 12956 17998
+ 18007 17955
* 14499 17990
+ 18009 17946
= 18010 1
+ 18007 17958
* 14498 14498
* 14498 18013
s 18014
+ 18009 18015
= 18016 1
* 1015 17998
s 18018
+ 18007 18019
* 13517 17990
s 18021
+ 18009 18022
= 18023 1
+ 12956 1015
* 18025 17998
s 18026
+ 14499 13517
* 18028 17990
s 18029
* 1 17990
s 18031
= 18030 18032
= 1 13633
= 13633 1
+ 276 183
* 18036 392
s 18037
+ 253 276
* 18039 491
s 18040
= 18041 1
+ 12955 1015
s 18043
= 1 18028
+ 14499 1
+ 14498 1
s 18047
= 18046 18048
spec 11 12955 2848
spec 18049 1015 18050
refl 18025
law 18052
subst 18045 18025 18044 18051 18053
= 18041 208
* 18039 1
+ 264 281
= 18056 18057
+ 256 5
* 18059 1
* 256 1
+ 18061 59
= 18060 18062
all 18063
spec 80 276 2848
spec 18064 183 18065
spec 18058 392 18066
refl 18038
law 18068
subst 18055 18037 18043 18067 18069
subst 18042 18044 18025 18054 18070
s 10218
= 13633 18072
+ 276 17
s 18074
= 1 18039
addS 276 17
law 18077
refl 18036
law 18079
subst 18076 18036 18075 18078 18080
= 256 208
+ 253 127
= 1 18083
refl 18074
law 18085
subst 18084 18074 142 2848 18086
refl 253
law 18088
subst 18082 142 18074 18087 18089
subst 15693 18075 18036 18081 18090
refl 13604
law 18092
subst 18073 253 18036 18091 18093
subst 18035 18038 18025 18071 18094
subst 18034 13604 18025 18095 18093
refl 18027
law 18097
subst 18033 18025 13604 18096 18098
+ 18007 18018
s 18100
+ 18009 18021
s 18102
= 18103 208
= 1 18029
* 18028 1
* 14499 1
* 13517 1
+ 18107 18108
= 18106 18109
+ 17979 5
* 18111 1
* 17979 1
+ 18113 59
= 18112 18114
all 18115
spec 80 12956 2848
spec 18116 1015 18117
spec 18110 17998 18118
refl 18026
law 18120
subst 18105 18026 18100 18119 18121
refl 18101
law 18123
subst 18104 18100 18026 18122 18124
addS 18007 18018
law 18126
subst 18024 18101 18027 18125 18127
subst 18024 18027 18003 18099 18128
+ 18009 208
= 18016 18130
= 1 18021
= 18021 1
* 183 6981
* 392 17997
* 18134 18135
* 491 17989
* 1 18137
= 18138 18014
* 276 6712
= 1 18140
= 18140 1
* 276 9575
* 253 6703
= 18144 264
refl 18143
law 18146
subst 18145 9575 392 2848 18147
+ 17683 7016
+ 6298 18149
+ 5 18150
= 1 18144
= 18144 1
+ 5 6298
* 2881 18154
* 2897 16119
= 18156 1
+ 18154 18149
+ 16119 1
+ 17 17405
= 18159 18160
spec 15451 6298 15452
spec 18161 18149 18162
* 51 18154
* 127 18154
+ 18164 18165
* 51 16119
* 142 16119
+ 18167 18168
= 18169 1
+ 18154 18165
+ 16119 18168
= 18172 18159
= 18168 1
+ 7016 17683
spec 7023 17683 7024
* 127 6298
+ 163 18177
* 142 1721
+ 161 18179
= 18180 1
+ 7016 18177
+ 1716 18179
= 18183 7021
= 18179 1
* 5 871
* 17 1575
= 18187 70
refl 18186
law 18189
subst 18188 871 1721 8418 18190
* 7016 17
spec 8324 17 8330
* 163 17
* 161 127
= 18195 590
refl 18194
law 18197
subst 18196 163 7016 7029 18198
= 1 18195
spec 8339 17 8345
subst 18200 18194 18177 18201 18198
subst 18185 18194 18192 18199 18202
subst 18185 18192 18186 18193 18203
subst 18185 18186 17683 18191 18204
refl 18182
law 18206
subst 18184 18177 17683 18205 18207
+ 1 18179
= 18180 18209
refl 18178
law 18211
subst 18210 163 7016 7029 18212
subst 18181 18182 18175 18208 18213
* 142 25
+ 161 758
= 18215 18216
all 4993
spec 74 127 2848
spec 18218 5 18219
spec 18217 6298 18220
subst 18174 18178 18175 18214 18221
subst 18174 18175 18149 18176 18222
refl 18171
law 18224
subst 18173 18165 18149 18223 18225
+ 1 18168
= 18169 18227
= 18167 1
* 51 6298
+ 373 18230
+ 6830 16856
= 18232 1
+ 5 18230
+ 17 16856
= 18235 25
spec 56 6298 2848
refl 18234
law 18238
subst 18236 18230 6298 18237 18239
+ 1 16856
= 18232 18241
refl 18231
law 18243
subst 18242 373 5 7180 18244
subst 18233 18234 18154 18240 18245
spec 16876 6298 16877
subst 18229 18231 18154 18246 18247
refl 18166
law 18249
subst 18228 18164 18154 18248 18250
subst 18170 18171 18158 18226 18251
spec 7187 18154 7188
subst 18157 18166 18158 18252 18253
subst 18157 18158 18151 18163 18254
* 2881 9575
* 2897 6703
= 18257 7185
= 6703 1
* 11115 5
* 2881 17
= 18261 1
+ 373 69
+ 6830 871
= 18264 1
+ 5 69
+ 17 871
= 18267 25
refl 18266
law 18269
subst 18268 69 6298 7827 18270
= 18264 17708
refl 18263
law 18273
subst 18272 373 5 7180 18274
subst 18265 18266 18154 18271 18275
= 16949 16952
spec 5912 17 5913
spec 18277 5 18278
subst 18262 18263 18154 18276 18279
= 6703 6301
refl 9575
law 18282
subst 18281 183 11115 11167 18283
subst 18259 18260 18154 18280 18284
refl 18256
law 18286
subst 18258 9575 18154 18285 18287
* 1 6703
= 18144 18289
subst 18290 276 2881 5123 18147
subst 18153 18256 18155 18288 18291
subst 18153 18155 18151 18255 18292
subst 18152 18143 18151 18293 18147
* 11115 7163
+ 17 1716
* 2881 18296
= 18297 1
+ 6298 17683
+ 7163 18299
+ 1721 17778
+ 18296 18301
= 18302 1
+ 7016 18299
+ 5 18304
+ 1716 18301
+ 17 18306
= 18307 25
= 18306 1
+ 6298 18175
+ 1716 17778
+ 1721 18311
= 18312 17405
refl 18310
law 18314
subst 18313 18175 18149 18176 18315
+ 1716 17405
+ 1721 7021
= 18317 18318
+ 1198 8
+ 1198 1
+ 5 18321
= 18320 18322
all 18323
spec 34 7016 2848
spec 18324 6298 18325
spec 18319 17683 18326
subst 18309 18310 18150 18316 18327
refl 18305
law 18329
subst 18308 18304 18150 18328 18330
+ 18296 1
+ 17 7021
= 18332 18333
spec 15451 7016 15452
spec 18334 18299 18335
subst 18303 18305 18151 18331 18336
* 51 7163
* 17 7163
+ 18338 18339
* 51 18296
* 127 18296
+ 18341 18342
= 18343 1
+ 7163 18339
+ 18296 18342
= 18346 18332
= 18342 1
+ 69 17814
* 127 1716
+ 871 18350
= 18351 1
+ 6298 17814
+ 1721 18350
= 18354 17405
= 18350 1
* 6298 127
spec 10341 127 10342
* 871 142
= 18359 2902
refl 17824
law 18361
subst 18360 69 6298 7827 18362
= 1 18359
spec 10351 127 10352
subst 18364 17824 17814 18365 18362
subst 18356 17824 18357 18363 18366
subst 18356 18357 17683 18358 18367
refl 18353
law 18369
subst 18355 17814 17683 18368 18370
+ 1 18350
= 18351 18372
refl 18349
law 18374
subst 18373 69 6298 7827 18375
subst 18352 18353 18299 18371 18376
* 127 25
+ 871 446
= 18378 18379
spec 16324 5 16325
spec 18380 7016 18381
subst 18348 18349 18299 18377 18382
refl 18345
law 18384
subst 18347 18339 18299 18383 18385
+ 1 18342
= 18343 18387
= 18341 1
+ 373 17495
* 51 1716
+ 6830 18391
= 18392 1
+ 5 17495
+ 17 18391
= 18395 25
spec 56 7016 2848
refl 18394
law 18398
subst 18396 17495 7016 18397 18399
+ 1 18391
= 18392 18401
refl 18390
law 18403
subst 18402 373 5 7180 18404
subst 18393 18394 7163 18400 18405
spec 16876 7016 16877
subst 18389 18390 7163 18406 18407
refl 18340
law 18409
subst 18388 18338 7163 18408 18410
subst 18344 18345 18300 18386 18411
spec 18277 7163 18278
subst 18298 18340 18300 18412 18413
subst 18298 18300 18151 18337 18414
* 11115 6981
* 2881 6712
= 18417 16949
refl 18416
law 18419
subst 18418 6981 7163 7195 18420
* 1 6712
= 18140 18422
refl 18134
law 18424
subst 18423 183 11115 11167 18425
subst 18142 18416 18295 18421 18426
subst 18142 18295 18151 18415 18427
subst 18142 18151 18143 18294 18428
subst 18142 18143 12955 18148 18429
subst 18141 18134 12955 18430 18425
* 14498 1
= 18432 18014
= 1 18137
= 18137 1
* 392 276
* 18436 12955
* 491 253
* 18438 14498
* 1 14498
= 18439 18440
spec 10219 276 10220
refl 18437
law 18443
subst 18441 18436 12955 18442 18444
= 1 18439
* 18438 1
* 491 264
= 18447 18448
spec 10246 276 10247
spec 18449 12955 18450
subst 18446 18437 18135 18451 18444
subst 18435 18437 17956 18445 18452
refl 18135
law 18454
subst 18434 18135 17956 18453 18455
refl 17957
law 18457
subst 18433 17956 18135 18456 18458
subst 18139 12955 18134 18431 18459
* 6712 1
* 13517 18461
* 18140 2178
= 18462 18463
* 13563 59
* 261 2387
= 18465 18466
all 18467
* 6134 59
* 563 70
= 18469 18470
all 18471
all 18472
spec 877 183 2848
spec 18473 392 18474
spec 18468 6981 18475
spec 18464 17997 18476
subst 18133 18136 17957 18460 18477
refl 18018
law 18479
subst 18132 18018 17957 18478 18480
refl 18012
law 18482
subst 18131 17957 18018 18481 18483
subst 18017 18020 18003 18129 18484
+ 18009 1
= 18010 18486
refl 18008
law 18488
subst 18487 17955 17958 2848 18489
subst 18011 18012 18003 18485 18490
+ 17990 1
* 14499 18492
+ 18009 18107
= 18493 18494
* 17979 8
+ 17980 18113
= 18496 18497
all 18498
spec 74 12956 2848
spec 18499 17998 18500
spec 18495 1 18501
subst 18006 18008 18003 18491 18502
mp 18004 18005 18503
intro 18504
mp 17996 18000 18505
intro 18506
mp 17988 2848 18507
intro 18508
gen 18509
mp 17961 17977 18510
intro 18511
dne 18512
mp 17954 2848 18513
intro 18514
gen 18515
mp 17882 17945 18516
intro 18517
dne 18518
mp 17879 2848 18519
intro 18520
gen 18521
mp 248 2848 18522
intro 18523
dne 18524
intro 18525
intro 18526
intro 18527
intro 18528
gen 18529
gen 18530
gen 18531
gen 18532
mp 919 17869 18533
intro 18534
* 1575 69
= 18536 1
* 127 83
* 127 69
* 142 18539
= 18540 1
* 127 16417
* 161 163
= 1 18543
spec 8339 70 8345
refl 873
law 18546
subst 18544 873 18542 18545 18547
= 18540 758
= 18539 1
* 17 163
= 1 18551
= 18551 1
= 18551 70
refl 16417
law 18555
subst 18554 70 6301 7941 18556
subst 18553 17812 17679 17833 18557
subst 18552 16417 17679 18558 18556
* 17 64
= 18177 1
* 1 69
= 18186 59
refl 18562
law 18564
subst 18563 69 6298 7827 18565
* 6301 5
spec 8455 5 8456
* 70 5
= 18194 6301
refl 18569
law 18571
subst 18570 70 6301 7941 18572
= 1 18194
spec 8327 5 8466
subst 18574 18569 18560 18575 18572
subst 18561 18569 18567 18573 18576
subst 18561 18567 18562 18568 18577
subst 18561 18562 17679 18566 18578
= 18539 446
refl 83
law 18581
subst 18580 59 64 6304 18582
subst 18550 18560 17679 18579 18583
subst 18550 17679 16417 18559 18584
refl 18538
law 18586
subst 18549 83 16417 18585 18587
subst 18541 18542 873 18548 18588
spec 16792 59 16793
subst 18537 18538 873 18589 18590
gen 18591
gen 18592
gen 18593
gen 18594
mp 878 18535 18595
intro 18596
* 17 1930
s 18598
= 9578 18599
imp 18600 89
all 18601
imp 18602 89
s 59
* 6 18604
= 18605 864
spec 18601 18604 2848
s 64
* 208 18608
* 1 6112
s 18610
= 18609 18611
* 6 5
s 18613
* 7363 18614
= 18615 1
+ 6112 18610
+ 6112 18617
+ 6112 18618
+ 1 18619
+ 1 18620
+ 1 18621
+ 51 18622
+ 51 18623
* 208 6659
s 18625
* 6 1835
s 18627
= 1 18628
= 18628 1
+ 18623 51
+ 862 863
+ 862 18632
+ 862 18633
+ 5 18634
+ 5 18635
+ 5 18636
+ 51 18637
+ 18638 51
= 18639 1
+ 18622 51
+ 51 18641
+ 18637 51
+ 51 18643
= 18644 457
= 18643 1
+ 51 18621
+ 1 18647
spec 16906 18621 16908
+ 18621 51
+ 1 18650
+ 18636 51
+ 5 18652
= 18653 8
= 18652 1
+ 51 18620
+ 1 18656
spec 16906 18620 16908
+ 18620 51
+ 1 18659
+ 18635 51
+ 5 18661
= 18662 8
= 18661 1
+ 51 18619
+ 1 18665
spec 16906 18619 16908
+ 18619 51
+ 1 18668
+ 18634 51
+ 5 18670
= 18671 8
= 18670 1
+ 51 18618
+ 6112 18674
+ 862 457
= 18676 7584
spec 7575 51 7576
spec 18677 18618 18678
+ 18618 51
+ 6112 18680
+ 18633 51
+ 862 18682
= 18683 1841
= 18682 1
+ 51 18617
+ 6112 18686
spec 18677 18617 18678
+ 18617 51
+ 6112 18689
+ 18632 51
+ 862 18691
= 18692 1841
= 18691 1
+ 51 18610
+ 6112 18695
spec 18677 18610 18678
+ 18610 51
+ 6112 18698
+ 863 51
+ 862 18700
= 18701 1841
+ 863 1
+ 1 863
= 18703 18704
spec 15 18610 2848
spec 18705 51 18706
refl 18699
law 18708
subst 18702 18698 18695 18707 18709
+ 18632 1
+ 862 18703
= 18711 18712
+ 1930 5
+ 18714 1
= 18715 7572
all 18716
spec 23 6112 2848
spec 18717 18610 18718
spec 18713 51 18719
subst 18694 18699 18696 18710 18720
subst 18694 18696 18686 18697 18721
refl 18690
law 18723
subst 18693 18689 18686 18722 18724
+ 18633 1
+ 862 18711
= 18726 18727
spec 18717 18617 18718
spec 18728 51 18729
subst 18685 18690 18687 18725 18730
subst 18685 18687 18674 18688 18731
refl 18681
law 18733
subst 18684 18680 18674 18732 18734
+ 18634 1
+ 862 18726
= 18736 18737
spec 18717 18618 18718
spec 18738 51 18739
subst 18673 18681 18675 18735 18740
subst 18673 18675 18665 18679 18741
refl 18669
law 18743
subst 18672 18668 18665 18742 18744
+ 18635 1
+ 5 18736
= 18746 18747
spec 22 18619 15493
spec 18748 51 18749
subst 18664 18669 18666 18745 18750
subst 18664 18666 18656 18667 18751
refl 18660
law 18753
subst 18663 18659 18656 18752 18754
+ 18636 1
+ 5 18746
= 18756 18757
spec 22 18620 15493
spec 18758 51 18759
subst 18655 18660 18657 18755 18760
subst 18655 18657 18647 18658 18761
refl 18651
law 18763
subst 18654 18650 18647 18762 18764
+ 18637 1
+ 5 18756
= 18766 18767
spec 22 18621 15493
spec 18768 51 18769
subst 18646 18651 18648 18765 18770
subst 18646 18648 18623 18649 18771
refl 18642
law 18773
subst 18645 18641 18623 18772 18774
+ 18638 1
+ 51 18766
= 18776 18777
spec 5862 18622 5863
spec 18778 51 18779
subst 18640 18642 18624 18775 18780
s 18623
= 1 18639
+ 18623 0
s 18784
+ 18638 0
s 18786
= 18787 208
add0 18623
law 18789
refl 18785
law 18791
subst 18788 18784 18623 18790 18792
addS 18623 0
law 18794
subst 18640 18785 18782 18793 18795
refl 18631
law 18797
subst 18783 18631 18782 18796 18798
= 18628 208
= 18627 1
* 457 7470
+ 5 862
+ 5 18803
+ 51 18804
* 5858 18805
= 18806 1
+ 1 18618
+ 7470 18808
+ 5 18633
+ 18805 18810
= 18811 1
+ 7469 18808
+ 51 18813
+ 18804 18810
+ 51 18815
= 18816 457
= 18815 1
+ 7468 18808
+ 1 18819
+ 18803 18810
+ 5 18821
= 18822 8
= 18821 1
+ 6112 18808
+ 1 18825
+ 862 18810
+ 5 18827
= 18828 8
spec 7571 18618 7577
refl 18826
law 18831
subst 18829 18825 18620 18830 18832
+ 18803 1
= 18834 7570
spec 22 6112 15493
spec 18835 18808 18836
subst 18824 18826 18621 18833 18837
refl 18820
law 18839
subst 18823 18819 18621 18838 18840
+ 18804 1
+ 5 18834
= 18842 18843
spec 22 7468 15493
spec 18844 18808 18845
subst 18818 18820 18622 18841 18846
refl 18814
law 18848
subst 18817 18813 18622 18847 18849
+ 18805 1
+ 51 18842
= 18851 18852
spec 5862 7469 5863
spec 18853 18808 18854
subst 18812 18814 18623 18850 18855
* 51 7470
* 1 7470
+ 18857 18858
* 51 18805
* 5 18805
+ 18860 18861
= 18862 1
+ 7470 18858
+ 18805 18861
= 18865 18851
= 18861 1
* 1 7469
+ 52 18868
* 5 18804
+ 5065 18870
= 18871 1
+ 1 18868
+ 5 18870
= 18874 8
= 18870 1
* 1 7468
+ 6112 18877
* 5 18803
+ 862 18879
= 18880 1841
* 5 8
+ 862 59
= 18882 18883
spec 73 1 7499
spec 18884 6112 18885
refl 18878
law 18887
subst 18881 18877 18617 18886 18888
spec 18884 7468 18885
subst 18876 18878 18618 18889 18890
refl 18873
law 18892
subst 18875 18868 18618 18891 18893
+ 1 18870
= 18871 18895
refl 18869
law 18897
subst 18896 52 1 7492 18898
subst 18872 18873 18808 18894 18899
spec 7498 7469 7500
subst 18867 18869 18808 18900 18901
refl 18864
law 18903
subst 18866 18858 18808 18902 18904
+ 1 18861
= 18862 18906
= 18860 1
* 51 7469
+ 1821 18909
* 51 18804
+ 1821 18911
= 18912 1
+ 51 18909
+ 51 18911
= 18915 457
= 18911 1
* 51 7468
+ 55 18918
* 51 18803
+ 373 18920
= 18921 1
+ 1 18918
+ 5 18920
= 18924 8
= 18920 1
* 51 6112
+ 55 18927
* 51 862
+ 373 18929
= 18930 1
+ 1 18927
+ 5 18929
= 18933 8
spec 56 6112 2848
refl 18932
law 18936
subst 18934 18927 6112 18935 18937
+ 1 18929
= 18930 18939
refl 18928
law 18941
subst 18940 55 1 6873 18942
subst 18931 18932 7468 18938 18943
spec 5892 1 5893
spec 5891 6112 18945
subst 18926 18928 7468 18944 18946
refl 18923
law 18948
subst 18925 18918 7468 18947 18949
+ 1 18920
= 18921 18951
refl 18919
law 18953
subst 18952 55 1 6873 18954
subst 18922 18923 7469 18950 18955
spec 5891 7468 18945
subst 18917 18919 7469 18956 18957
refl 18914
law 18959
subst 18916 18909 7469 18958 18960
+ 1 18911
= 18912 18962
refl 18910
law 18964
subst 18963 1821 51 5876 18965
subst 18913 18914 7470 18961 18966
spec 5888 7469 5894
subst 18908 18910 7470 18967 18968
refl 18859
law 18970
subst 18907 18857 7470 18969 18971
subst 18863 18864 18809 18905 18972
spec 5911 7470 7529
subst 18807 18859 18809 18973 18974
subst 18807 18809 18623 18856 18975
* 457 6659
* 5858 1835
= 18978 5909
refl 18977
law 18980
subst 18979 6659 7470 7545 18981
* 1 1835
= 18627 18983
refl 18625
law 18985
subst 18984 208 457 6880 18986
subst 18801 18977 18802 18982 18987
subst 18801 18802 18623 18976 18988
refl 18626
law 18990
subst 18800 18625 18623 18989 18991
subst 18630 18782 18631 18799 18992
subst 18630 18631 18624 18781 18993
subst 18629 18626 18624 18994 18991
+ 51 7468
* 5856 18996
+ 51 5858
+ 51 18803
* 18998 18999
= 19000 1
+ 1 18808
+ 51 19002
+ 18996 19003
+ 5 18810
+ 51 19005
+ 18999 19006
= 19007 1
+ 7468 19003
+ 51 19009
+ 18803 19006
+ 51 19011
= 19012 457
= 19011 1
+ 6112 19003
+ 1 19015
+ 862 19006
+ 5 19017
= 19018 8
= 19017 1
+ 6112 19002
+ 51 19021
+ 862 19005
+ 51 19023
= 19024 457
= 19023 1
spec 7571 18808 7577
subst 19026 18826 18621 18833 19027
refl 19022
law 19029
subst 19025 19021 18621 19028 19030
spec 18677 19002 18678
subst 19020 19022 18647 19031 19032
refl 19016
law 19034
subst 19019 19015 18647 19033 19035
spec 18835 19003 18836
subst 19014 19016 18648 19036 19037
subst 19014 18648 18623 18649 19038
refl 19010
law 19040
subst 19013 19009 18623 19039 19041
+ 18999 1
+ 51 18834
= 19043 19044
spec 5862 7468 5863
spec 19045 19003 19046
subst 19008 19010 18624 19042 19047
* 51 18996
* 457 18996
+ 19049 19050
* 51 18999
* 5858 18999
+ 19052 19053
= 19054 1
+ 18996 19050
+ 18999 19053
= 19057 19043
= 19053 1
+ 1 18617
+ 18996 19060
+ 5 18632
+ 18999 19062
= 19063 1
+ 7468 19060
+ 51 19065
+ 18803 19062
+ 51 19067
= 19068 457
= 19067 1
+ 6112 19060
+ 1 19071
+ 862 19062
+ 5 19073
= 19074 8
spec 7571 18617 7577
refl 19072
law 19077
subst 19075 19071 18808 19076 19078
spec 18835 19060 18836
subst 19070 19072 19002 19079 19080
refl 19066
law 19082
subst 19069 19065 19002 19081 19083
spec 19045 19060 19046
subst 19064 19066 19003 19084 19085
* 1 18996
+ 19049 19087
* 5 18999
+ 19052 19089
= 19090 1
+ 18996 19087
+ 18999 19089
= 19093 19043
= 19089 1
+ 52 18877
+ 5065 18879
= 19097 1
+ 1 18877
+ 5 18879
= 19100 8
refl 19099
law 19102
subst 19101 18877 18617 18886 19103
+ 1 18879
= 19097 19105
refl 19096
law 19107
subst 19106 52 1 7492 19108
subst 19098 19099 19060 19104 19109
spec 7498 7468 7500
subst 19095 19096 19060 19110 19111
refl 19092
law 19113
subst 19094 19087 19060 19112 19114
+ 1 19089
= 19090 19116
= 19052 1
+ 1821 18918
+ 1821 18920
= 19120 1
+ 51 18918
+ 51 18920
= 19123 457
refl 19122
law 19125
subst 19124 18918 7468 18947 19126
= 19120 18951
refl 19119
law 19129
subst 19128 1821 51 5876 19130
subst 19121 19122 18996 19127 19131
spec 5888 7468 5894
subst 19118 19119 18996 19132 19133
refl 19088
law 19135
subst 19117 19049 18996 19134 19136
subst 19091 19092 19061 19115 19137
spec 5911 18996 7529
subst 19059 19088 19061 19138 19139
subst 19059 19061 19003 19086 19140
refl 19056
law 19142
subst 19058 19050 19003 19141 19143
+ 1 19053
= 19054 19145
refl 19051
law 19147
subst 19146 19049 18996 19134 19148
subst 19055 19056 19004 19144 19149
* 18998 1
+ 55 5909
= 19151 19152
spec 5912 457 5913
spec 19153 18996 19154
subst 19001 19051 19004 19150 19155
subst 19001 19004 18624 19048 19156
* 208 1
s 19158
* 5856 19159
* 18998 18614
= 19161 19151
= 18614 1
+ 7468 51
+ 18803 51
= 19165 1
+ 1 7547
spec 16906 6112 16908
+ 1 7592
+ 5 7594
= 19170 8
refl 19169
law 19172
subst 19171 7592 7547 7593 19173
spec 18835 51 18836
subst 19166 19169 19167 19174 19175
subst 19166 19167 18996 19168 19176
s 7468
= 1 19165
+ 7468 0
s 19180
+ 18803 0
s 19182
= 19183 208
add0 7468
law 19185
refl 19181
law 19187
subst 19184 19180 7468 19186 19188
addS 7468 0
law 19190
subst 19166 19181 19178 19189 19191
refl 19164
law 19193
subst 19179 19164 19178 19192 19194
= 18614 208
= 18613 1
* 457 1
* 5858 5
= 19199 1
+ 55 6112
+ 373 862
= 19202 7490
refl 19201
law 19204
subst 19203 55 1 6873 19205
spec 5911 1 7529
subst 19200 19201 7468 19206 19207
= 18613 64
refl 19158
law 19210
subst 19209 208 457 6880 19211
subst 19197 19198 7468 19208 19212
refl 19159
law 19214
subst 19196 19158 7468 19213 19215
subst 19163 19178 19164 19195 19216
subst 19163 19164 18996 19177 19217
refl 19160
law 19219
subst 19162 19159 18996 19218 19220
* 1 18614
= 18615 19222
s 208
= 7363 1
+ 457 51
+ 5858 51
= 19227 1
+ 51 2921
+ 51 3819
= 19230 457
refl 19229
law 19232
subst 19231 2921 457 6854 19233
spec 5861 51 7476
subst 19228 19229 5856 19234 19235
s 457
= 1 19227
+ 457 0
s 19239
+ 5858 0
s 19241
= 19242 208
add0 457
law 19244
refl 19240
law 19246
subst 19243 19239 457 19245 19247
addS 457 0
law 19249
subst 19228 19240 19237 19248 19250
refl 19226
law 19252
subst 19238 19226 19237 19251 19253
= 7363 208
refl 19224
law 19256
subst 19255 208 457 6880 19257
subst 19225 19237 19226 19254 19258
subst 19225 19226 5856 19236 19259
* 19224 19159
refl 19261
law 19262
subst 19223 19224 5856 19260 19263
subst 18616 19160 18997 19221 19264
subst 18616 18997 18624 19157 19265
subst 18616 18624 18626 18995 19266
subst 18612 208 5 10592 19267
mp 18606 18607 19268
intro 19269
mp 18603 2848 19270
intro 19271
gen 19272
mp 211 10585 19273
intro 19274
dne 19275
intro 19276
gen 19277
mp 870 18597 19278
intro 19279
spec 213 1 2848
mp 207 19281 9827
intro 19282
gen 19283
mp 861 19280 19284
intro 19285
imp 7398 845
imp 819 19287
all 19288
imp 19289 849
imp 19290 89
imp 19291 89
imp 819 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 857 19297
all 19298
imp 732 845
imp 819 19300
all 19301
imp 19302 215
imp 19303 89
imp 19304 89
imp 819 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
ind 857
= 59 183
imp 19312 89
all 19313
imp 19314 89
imp 732 19315
imp 819 19316
all 19317
imp 117 89
imp 19318 19319
imp 19320 89
imp 19321 89
imp 461 19322
imp 19323 89
spec 19308 208 2848
mp 461 2848 17884
= 457 0
imp 19327 89
all 19328
imp 19329 89
spec 196 0 2848
spec 6324 1 6325
spec 6323 0 19332
mp 819 19333 2848
mp 732 19334 2848
mp 19330 19331 19335
intro 19336
dne 19337
intro 19338
intro 19339
gen 19340
mp 19318 2848 19341
mp 117 19342 14865
intro 19343
mp 19321 19326 19344
intro 19345
mp 19324 19325 19346
intro 19347
mp 19310 19311 19348
= 8 253
imp 19350 89
all 19351
imp 19352 89
imp 19353 845
imp 819 19354
all 19355
imp 19356 6467
imp 19357 89
imp 19358 89
imp 819 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
* 5 183
= 457 19365
imp 19366 89
all 19367
imp 19368 89
* 17 276
= 59 19370
imp 19371 89
all 19372
imp 19373 89
imp 7398 19374
imp 819 19375
all 19376
= 128 19365
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
imp 19377 19382
imp 19383 89
imp 19384 89
imp 19369 19385
imp 19386 89
spec 19362 7539 2848
spec 826 1 2848
spec 825 6 19389
mp 819 19390 2848
spec 461 5 2848
mp 9846 19391 19392
mp 19369 2848 19393
= 1 183
imp 19395 89
spec 7840 183 7842
imp 886 934
imp 819 19398
spec 19399 1 2848
mp 819 19400 2848
spec 828 17 8661
spec 224 183 7698
mp 7398 19403 2848
mp 19396 19404 2848
mp 293 19402 19405
mp 841 19401 19406
mp 845 19397 19407
mp 19374 2848 19408
intro 19409
= 64 19365
spec 19372 5 2848
= 6301 19370
subst 1410 1 183 2848 5646
* 1 276
= 281 19415
spec 66 183 2848
spec 19416 5 19417
subst 19413 183 1 19414 19418
mp 19411 19412 19419
intro 19420
mp 19374 2848 19421
intro 19422
mp 19396 19410 19423
intro 19424
dne 19425
intro 19426
intro 19427
gen 19428
mp 19377 2848 19429
= 8 19365
imp 19431 89
all 19432
imp 19433 89
spec 10806 1 10807
spec 15025 7539 19435
mp 136 19436 2848
spec 836 1 2848
spec 835 6 19438
mp 9846 19439 19392
mp 19434 19437 19440
mp 19381 19430 19441
intro 19442
mp 19384 19394 19443
intro 19444
mp 19387 19388 19445
intro 19446
intro 19447
mp 136 2848 2848
intro 19449
intro 19450
mp 850 2848 19451
intro 19452
dne 19453
mp 136 19448 19454
intro 19455
mp 848 2848 2848
intro 19457
intro 19458
mp 850 2848 19459
intro 19460
dne 19461
mp 848 19456 19462
intro 19463
mp 851 2848 2848
intro 19465
intro 19466
mp 853 2848 19467
intro 19468
dne 19469
mp 851 19464 19470
intro 19471
mp 853 2848 14204
intro 19473
dne 19474
mp 819 19472 19475
intro 19476
mp 854 19477 2848
mp 19364 2848 19478
intro 19479
gen 19480
mp 856 2848 19481
intro 19482
dne 19483
intro 19484
gen 19485
mp 19299 19349 19486
gen 19487
mp 859 19286 19488
intro 19489
+ 5067 1
= 19491 69
imp 19492 89
all 19493
imp 19494 89
= 25 5067
imp 19496 89
all 19497
imp 19498 89
= 128 16312
imp 19500 89
all 19501
imp 19502 89
+ 16312 1
= 19504 5
imp 19505 89
all 19506
imp 19507 89
imp 19508 136
imp 19503 19509
spec 15026 5065 15027
spec 19510 59 19511
= 5 5065
imp 1591 136
spec 125 5 2848
spec 19514 5065 19515
= 1 5067
refl 5065
law 19518
subst 19517 5065 5 5070 19519
mp 19513 19516 19520
mp 19499 19512 19521
= 19504 163
imp 19523 89
all 19524
imp 19525 89
imp 819 19526
imp 6535 19527
= 162 756
imp 19529 89
all 19530
imp 19531 89
imp 123 19532
imp 6539 19533
all 19534
spec 6461 5 6462
spec 19535 51 19536
spec 19528 1 19537
mp 6428 19538 6473
mp 819 19539 2848
mp 19495 19522 19540
intro 19541
gen 19542
gen 19543
mp 837 19490 19544
intro 19545
+ 2515 1
= 19547 3819
imp 19548 89
all 19549
imp 19550 89
= 11914 18
imp 19552 89
all 19553
imp 19554 89
imp 19555 15023
all 19556
spec 181 5 2848
spec 19557 1 19558
spec 179 51 19559
= 184 3819
imp 19561 89
all 19562
imp 19563 89
= 19547 183
imp 19565 89
all 19566
imp 19567 89
+ 2278 1
= 19569 276
imp 19570 89
all 19571
imp 19572 89
= 19569 5
imp 19574 89
all 19575
imp 19576 89
imp 5592 19577
imp 19573 19578
+ 2109 1
= 19580 17
imp 19581 89
all 19582
imp 19583 89
= 19580 5
imp 19585 89
all 19586
imp 19587 89
imp 123 19588
imp 19584 19589
all 19590
spec 140 3819 2848
spec 19591 6 19592
spec 19579 2921 19593
= 3819 6
imp 17913 19577
spec 125 3819 2848
spec 19596 6 19597
refl 6
law 19599
subst 19395 6 5858 17926 19600
subst 17913 5858 6 19601 17911
mp 19595 19598 19602
mp 19568 19594 19603
= 7 3819
imp 19605 89
all 19606
imp 19607 89
spec 6244 2921 6249
mp 188 19609 2848
= 208 2921
spec 6848 2921 6849
subst 6855 2921 457 6854 6870
subst 6847 457 2921 19613 6880
mp 19611 19612 19614
mp 19608 19610 19615
mp 19564 19604 19616
mp 19551 19560 19617
intro 19618
gen 19619
gen 19620
mp 830 19546 19621
intro 19622
+ 1821 1
= 19624 69
imp 19625 89
all 19626
imp 19627 89
= 19624 5
imp 19629 89
all 19630
imp 19631 89
imp 19632 819
imp 1825 19633
spec 6324 1821 6325
spec 19634 59 19635
= 51 1821
imp 5468 819
spec 125 51 2848
spec 19638 1821 19639
mp 19637 19640 7659
mp 1825 19636 19641
= 19624 163
imp 19643 89
all 19644
imp 19645 89
imp 819 19646
imp 996 19647
= 15083 756
imp 19649 89
all 19650
imp 19651 89
imp 123 19652
imp 882 19653
all 19654
spec 15098 5 15099
spec 19655 51 19656
spec 19648 1 19657
mp 815 19658 2848
mp 819 19659 2848
mp 19628 19642 19660
intro 19661
intro 19662
gen 19663
gen 19664
mp 827 19623 19665
intro 19666
= 51 380
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 378 19672
imp 19673 89
= 51 315
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
imp 313 19679
imp 19680 89
s 3671
+ 19682 1
= 19683 398
imp 19684 89
all 19685
imp 19686 89
+ 403 3671
= 51 19688
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 19687 19693
imp 19694 89
imp 19681 19695
imp 391 19696
all 19697
all 19698
imp 19674 89
imp 19699 19700
imp 19701 89
imp 19702 89
imp 19674 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
spec 808 51 2848
s 1821
= 372 19710
imp 19711 89
all 19712
imp 19713 89
* 1 19710
+ 19715 51
= 51 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 19714 19721
imp 19722 89
* 183 51
s 19724
= 7 19725
imp 19726 89
all 19727
imp 19728 89
* 1 19725
+ 19730 5
= 51 19731
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
imp 19729 19736
imp 19737 89
+ 7035 1
* 396 51
s 19740
= 19739 19741
imp 19742 89
all 19743
imp 19744 89
* 1 19741
+ 19746 7016
= 51 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19745 19752
imp 19753 89
imp 19738 19754
imp 391 19755
all 19756
all 19757
imp 19723 89
imp 19758 19759
imp 19760 89
imp 19761 89
imp 19723 19762
imp 19763 89
spec 19706 51 2848
= 5807 19710
spec 19712 0 2848
= 1 19710
= 19710 1
= 19710 208
refl 19710
law 19771
subst 19770 1821 51 5876 19772
subst 19769 371 5811 5827 19773
subst 19768 19710 5811 19774 19772
subst 5810 5811 19710 19775 5839
mp 19766 19767 19776
intro 19777
mp 19714 2848 19778
* 0 19710
+ 19780 51
= 51 19781
spec 19718 0 2848
= 1 19781
= 19781 1
= 19781 2921
= 19780 1
* 0 5811
spec 49 5811 2848
= 19780 48
refl 19780
law 19791
subst 19790 19710 5811 19774 19792
subst 19787 19788 0 19789 19793
refl 19781
law 19795
subst 19786 19780 0 19794 19796
subst 19785 4720 51 4721 19797
subst 19784 19781 51 19798 19796
mp 19782 19783 19799
intro 19800
mp 19720 19779 19801
intro 19802
mp 19723 2848 19803
mp 19758 2848 14289
mp 19723 19805 19803
intro 19806
mp 19761 19804 19807
intro 19808
mp 19764 19765 19809
intro 19810
mp 19708 19709 19811
intro 19812
gen 19813
mp 811 19667 19814
intro 19815
spec 8899 1 2848
= 759 757
spec 8888 5 2848
+ 142 4917
= 1 19820
refl 757
law 19822
subst 19821 757 759 2848 19823
mp 19818 19819 19824
intro 19825
mp 8890 19817 19826
intro 19827
mp 8901 2848 19828
intro 19829
gen 19830
mp 762 2848 19831
intro 19832
dne 19833
mp 8893 2848 19834
intro 19835
gen 19836
mp 765 2848 19837
intro 19838
dne 19839
intro 19840
gen 19841
gen 19842
gen 19843
mp 779 19816 19844
intro 19845
+ 127 161
= 758 19847
imp 19848 89
all 19849
imp 19850 89
= 758 161
imp 19852 89
all 19853
imp 19854 89
= 604 11913
imp 19856 89
all 19857
imp 19858 89
imp 19859 3670
imp 2078 19860
= 668 18
imp 19862 89
all 19863
imp 19864 89
imp 19865 2096
imp 3273 19866
all 19867
spec 751 127 2848
spec 19868 17 19869
spec 19861 163 19870
= 163 163
spec 19853 5 2848
refl 163
law 19874
mp 19872 19873 19875
intro 19876
mp 19855 19871 19877
= 446 445
spec 19849 1 2848
= 756 1
= 1 19847
refl 445
law 19883
subst 19882 445 707 2848 19884
= 1 4703
= 4703 1
+ 0 590
spec 3 590 2848
= 4703 2
refl 707
law 19891
subst 19890 446 590 8432 19892
subst 19887 19888 590 19889 19893
subst 19886 707 590 19894 19892
subst 19881 590 707 19895 8432
subst 19881 707 445 19885 19896
mp 19879 19880 19897
intro 19898
mp 19851 19878 19899
mp 1509 2848 19900
intro 19901
gen 19902
mp 710 2848 19903
intro 19904
dne 19905
mp 721 2848 19906
intro 19907
gen 19908
mp 713 2848 19909
intro 19910
dne 19911
intro 19912
gen 19913
gen 19914
mp 755 19846 19915
intro 19916
= 446 4925
imp 19918 89
all 19919
imp 19920 89
= 758 18
imp 19922 89
all 19923
imp 19924 89
imp 19925 2203
imp 2073 19926
= 604 18
imp 19928 89
all 19929
imp 19930 89
imp 19931 2078
imp 3419 19932
all 19933
spec 746 17 2848
spec 19934 1 19935
spec 19927 5 19936
mp 742 19937 2848
subst 2203 8 13 15722 2848
mp 19921 19938 19939
intro 19940
intro 19941
gen 19942
gen 19943
gen 19944
mp 752 19917 19945
intro 19946
= 758 636
imp 19948 89
all 19949
+ 5180 1
= 19951 142
imp 19952 89
all 19953
imp 19954 89
spec 102 142 2848
subst 3273 0 17 6334 19956
intro 19957
= 128 0
imp 19959 89
all 19960
imp 19961 89
spec 733 17 2848
+ 5098 1
+ 0 142
= 19964 19965
imp 19966 89
all 19967
imp 19968 89
+ 0 5
= 11914 19970
imp 19971 89
all 19972
imp 19973 89
= 143 0
imp 19975 89
all 19976
imp 19977 89
imp 19974 19978
+ 978 1
= 19980 18
imp 19981 89
all 19982
imp 19983 89
imp 19984 10799
all 19985
spec 181 17 2848
spec 19986 0 19987
spec 19979 127 19988
= 19951 19965
imp 19990 89
all 19991
imp 19992 89
= 19964 5180
imp 19994 89
all 19995
imp 19996 89
+ 142 255
+ 19998 1
+ 255 142
= 19999 20000
imp 20001 89
all 20002
imp 20003 89
+ 20000 1
= 20005 5
imp 20006 89
all 20007
imp 20008 89
= 19999 5
imp 20010 89
all 20011
imp 20012 89
imp 20009 20013
imp 20004 20014
+ 0 127
+ 255 392
+ 20017 1
= 20018 17
imp 20019 89
all 20020
imp 20021 89
= 20018 5
imp 20023 89
all 20024
imp 20025 89
imp 123 20026
imp 20022 20027
all 20028
spec 140 652 2848
spec 20029 636 20030
spec 20015 20016 20031
= 652 636
= 5098 1
imp 20034 20013
spec 125 652 2848
spec 20035 636 20036
= 1 5180
spec 2930 17 2931
refl 636
law 20040
subst 20038 636 652 20039 20041
mp 20033 20037 20042
mp 19997 20032 20043
= 143 19965
imp 20045 89
all 20046
imp 20047 89
= 20005 255
imp 20049 89
all 20050
imp 20051 89
imp 10803 20009
imp 20052 20053
+ 392 255
+ 20055 1
= 20056 17
imp 20057 89
all 20058
imp 20059 89
= 20056 5
imp 20061 89
all 20062
imp 20063 89
imp 123 20064
imp 20060 20065
all 20066
spec 140 636 2848
spec 20067 127 20068
spec 20054 20016 20069
mp 19955 20070 2848
= 127 20016
spec 15063 20016 15064
= 1 19965
spec 3 127 2848
refl 20016
law 20076
subst 20074 20016 127 20075 20077
mp 20072 20073 20078
mp 20048 20071 20079
mp 19993 20044 20080
mp 19969 19989 20081
mp 19962 19963 20082
mp 1444 19958 20083
intro 20084
= 9312 142
imp 20086 89
all 20087
imp 20088 89
= 19951 602
imp 20090 89
all 20091
imp 20092 89
= 20005 5276
imp 20094 89
all 20095
imp 20096 89
= 6562 5
imp 20098 89
all 20099
imp 20100 89
imp 20101 20009
imp 20097 20102
spec 20067 758 20068
spec 20103 127 20104
= 636 758
= 5180 1
imp 20107 20009
spec 125 636 2848
spec 20108 758 20109
= 1 602
refl 758
law 20112
subst 20111 758 636 2848 20113
mp 20106 20110 20114
mp 20093 20105 20115
= 5047 142
imp 20117 89
all 20118
imp 20119 89
= 9312 4917
imp 20121 89
all 20122
imp 20123 89
= 6562 11955
imp 20125 89
all 20126
imp 20127 89
+ 11955 1
= 20129 5
imp 20130 89
all 20131
imp 20132 89
imp 20133 20101
imp 20128 20134
+ 5285 1
= 20136 17
imp 20137 89
all 20138
imp 20139 89
= 20136 5
imp 20141 89
all 20142
imp 20143 89
imp 123 20144
imp 20140 20145
all 20146
spec 140 758 2848
spec 20147 756 20148
spec 20135 127 20149
= 6557 392
imp 20151 89
all 20152
imp 20153 89
= 6562 666
imp 20155 89
all 20156
imp 20157 89
imp 123 20158
imp 20154 20159
= 13820 491
imp 20161 89
all 20162
imp 20163 89
+ 10358 1
= 20165 4361
imp 20166 89
all 20167
imp 20168 89
imp 123 20169
imp 20164 20170
all 20171
= 13836 127
imp 20173 89
all 20174
imp 20175 89
* 543 17
+ 20177 1
= 20178 163
imp 20179 89
all 20180
imp 20181 89
imp 123 20182
imp 20176 20183
all 20184
all 20185
spec 172 142 2848
spec 20186 142 20187
spec 20172 1 20188
spec 20160 5 20189
spec 107 142 2848
mp 6549 20190 20191
imp 849 841
spec 221 5 2848
spec 20193 1 20194
mp 215 20195 2848
mp 219 20192 20196
mp 20124 20150 20197
= 756 127
= 4917 1
imp 20200 20133
spec 125 756 2848
spec 20201 127 20202
mp 20199 20203 2848
mp 20120 20198 20204
mp 20089 20116 20205
mp 19955 20085 20206
mp 4433 2848 20207
intro 20208
= 668 142
imp 20210 89
all 20211
imp 20212 89
spec 20211 1 2848
= 8886 5180
= 15992 2884
= 666 142
imp 20216 20217
+ 1 10358
= 20219 13
= 10358 5
imp 20220 20221
all 20222
spec 46 604 2848
spec 20223 127 20224
spec 20218 142 20225
= 667 1
+ 4917 604
+ 11955 666
= 20229 1
* 255 25
* 392 150
= 20232 1
= 20232 668
refl 20231
law 20235
subst 20234 25 5 2848 20236
subst 20233 602 5180 2848 20237
= 1 20232
* 392 128
+ 11955 668
= 20240 20241
* 491 8
+ 4361 2178
= 20243 20244
all 20245
spec 74 255 2848
spec 20246 17 20247
spec 20242 1 20248
subst 20239 20231 20228 20249 20236
subst 20230 20231 5180 20238 20250
= 667 15992
= 1 11955
refl 4917
law 20254
subst 20253 4917 142 2848 20255
refl 8886
law 20257
subst 20252 142 4917 20256 20258
subst 20227 20228 5180 20251 20259
mp 20215 20226 20260
mp 4430 20214 20261
intro 20262
mp 20213 2848 20263
intro 20264
gen 20265
mp 122 2848 20266
intro 20267
dne 20268
mp 4433 2848 20269
intro 20270
mp 215 20209 20271
intro 20272
dne 20273
mp 4433 2848 20274
intro 20275
gen 20276
mp 19950 2848 20277
intro 20278
dne 20279
mp 2073 2848 20280
intro 20281
gen 20282
mp 720 2848 20283
intro 20284
dne 20285
intro 20286
intro 20287
gen 20288
gen 20289
gen 20290
mp 747 19947 20291
intro 20292
spec 229 1 2848
spec 228 0 20294
mp 732 20295 2848
mp 112 20296 5600
intro 20297
gen 20298
mp 734 20293 20299
intro 20300
= 758 871
imp 20302 89
all 20303
imp 20304 89
* 127 64
= 20306 69
spec 20303 64 2848
* 142 6298
= 20309 1
* 446 5
* 756 17
= 20312 6301
refl 20311
law 20314
subst 20313 446 17 2848 20315
= 1 20312
spec 8438 5 8439
subst 20317 20311 20306 20318 20315
subst 20310 20311 69 20316 20319
mp 20307 20308 20320
intro 20321
mp 20305 2848 20322
intro 20323
gen 20324
mp 720 2848 20325
intro 20326
dne 20327
intro 20328
gen 20329
gen 20330
gen 20331
mp 729 20301 20332
intro 20333
= 757 4704
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
+ 17 9043
= 20342 707
imp 20343 89
all 20344
imp 20345 89
spec 20339 0 2848
+ 5 4716
= 20348 9878
spec 20344 1 2848
= 20342 1
+ 0 163
= 1 20352
= 20352 1
+ 0 6301
spec 3 6301 2848
= 20352 2
refl 9878
law 20358
subst 20357 70 6301 7941 20359
subst 20354 20355 6301 20356 20360
subst 20353 9878 6301 20361 20359
subst 10819 6301 9878 20362 7941
subst 1591 70 9878 20363 10829
= 20342 25
refl 20348
law 20366
subst 20365 4716 0 9049 20367
subst 20351 6858 5 17916 20368
subst 20351 5 9878 20364 20369
mp 20349 20350 20370
intro 20371
mp 20346 20347 20372
intro 20373
mp 20341 2848 20374
intro 20375
gen 20376
mp 705 2848 20377
intro 20378
dne 20379
intro 20380
gen 20381
gen 20382
mp 717 20334 20383
intro 20384
+ 5180 666
= 20386 688
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
+ 5180 668
= 687 20394
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
+ 1305 4361
+ 20000 2178
= 20402 20403
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
+ 20000 4361
= 20411 4478
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
all 20416
imp 20417 89
= 20402 4478
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20418 20425
imp 20410 20426
+ 11958 4378
= 20428 4496
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
= 20428 4505
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 4512 20442
imp 20435 20443
all 20444
spec 4551 150 4552
spec 20445 18 20446
spec 20427 25 20447
= 10109 4363
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
+ 5161 4361
+ 13753 2178
= 20456 20457
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20455 20464
+ 491 4378
= 20466 4496
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
+ 5182 4378
+ 636 2387
= 20474 20475
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
imp 20473 20482
all 20483
+ 148 4396
= 20485 5318
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 4531 20492
all 20493
all 20494
spec 648 142 2848
spec 20495 127 20496
spec 20484 17 20497
spec 20465 5 20498
mp 676 20499 2848
mp 20401 20448 20500
+ 142 4361
= 20502 4469
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
+ 650 4361
+ 652 2178
= 20510 20511
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20509 20518
+ 255 4378
= 20520 4496
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
+ 14052 4378
+ 652 2387
= 20528 20529
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
imp 20527 20536
all 20537
+ 650 4396
+ 652 2281
= 20539 20540
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
imp 4531 20547
all 20548
all 20549
spec 664 142 2848
spec 20550 5 20551
spec 20538 1 20552
spec 20519 17 20553
mp 685 20554 2848
mp 20393 20501 20555
intro 20556
intro 20557
gen 20558
gen 20559
gen 20560
gen 20561
gen 20562
mp 702 20385 20563
intro 20564
+ 11890 666
+ 5098 668
= 20566 20567
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
+ 142 392
+ 20575 4361
+ 19998 2178
= 20576 20577
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
+ 11890 5276
= 20585 20567
imp 20586 89
all 20587
imp 20588 89
spec 20582 5 2848
spec 20587 1 2848
= 20585 1
+ 17 603
+ 127 10195
= 20594 1
+ 17 605
+ 127 4434
= 20597 1
+ 2907 652
+ 5098 666
= 1 20600
= 20600 1
+ 652 2907
+ 5098 393
= 20604 1
+ 17 15844
+ 127 15422
+ 393 128
= 20607 20608
spec 11900 2907 11901
spec 20609 127 20610
+ 17 15902
+ 127 15904
= 20613 128
refl 20612
law 20615
subst 20614 15902 15844 15907 20616
+ 127 143
= 19964 20618
spec 11916 127 11917
spec 20619 2907 20620
subst 20605 20612 20606 20617 20621
subst 20605 20606 20599 20611 20622
= 20600 19964
refl 653
law 20625
subst 20624 604 2907 15988 20626
subst 20602 20603 20599 20623 20627
subst 20601 653 20599 20628 20626
= 20597 128
= 4434 143
subst 20631 604 2907 15988 10316
subst 10197 15902 15844 15907 20632
refl 20596
law 20634
subst 20630 605 15844 20633 20635
subst 20598 20606 20599 20611 20636
subst 20598 20599 653 20629 20637
= 20594 128
refl 20593
law 20640
subst 20639 603 605 2848 20641
subst 20595 20596 653 20638 20642
+ 780 650
= 1 20594
+ 780 142
+ 17 20646
+ 127 4941
+ 4939 128
= 20648 20649
spec 11900 780 11901
spec 20650 142 20651
+ 142 780
spec 5087 780 5088
= 10195 5086
spec 15986 5 15987
refl 603
law 20657
subst 20655 602 780 20656 20658
subst 10196 20653 20646 20654 20659
subst 20639 603 20646 20660 20641
subst 20595 20647 20644 20652 20661
subst 20645 20593 20644 20662 20641
+ 650 780
+ 11890 4939
= 20665 1
+ 17 20653
+ 255 4939
+ 127 20668
= 20669 128
refl 20667
law 20671
subst 20670 20653 20646 20654 20672
spec 11912 780 11918
subst 20666 20667 20647 20673 20674
subst 20666 20647 20644 20652 20675
= 20585 11910
refl 651
law 20678
subst 20677 602 780 20656 20679
subst 20592 20664 20644 20676 20680
subst 20592 20644 20593 20663 20681
subst 20592 20593 653 20643 20682
mp 654 20591 20683
intro 20684
mp 20589 20590 20685
intro 20686
mp 20584 2848 20687
intro 20688
gen 20689
mp 608 2848 20690
intro 20691
dne 20692
mp 20574 2848 20693
intro 20694
gen 20695
mp 611 2848 20696
intro 20697
dne 20698
intro 20699
gen 20700
gen 20701
gen 20702
gen 20703
mp 665 20565 20704
intro 20705
+ 686 5276
= 20707 20394
imp 20708 89
all 20709
imp 20710 89
spec 20408 5 2848
spec 20709 1 2848
= 20707 1
+ 603 17
+ 10195 127
= 20716 1
+ 605 17
+ 4434 127
= 20719 1
= 1 20386
= 20386 1
= 20386 15992
refl 637
law 20724
subst 20723 636 652 20039 20725
subst 20722 653 20603 20627 20726
subst 20722 20603 20599 20623 20727
subst 20721 637 20599 20728 20725
+ 15844 17
+ 15848 127
= 20731 1
+ 2907 636
+ 393 5180
= 20734 15422
refl 20733
law 20736
subst 20735 636 652 20039 20737
+ 15848 1
+ 393 143
= 20739 20740
spec 15466 127 15467
spec 20741 17 20742
subst 20732 20733 20599 20738 20743
= 20719 11147
refl 20718
law 20746
subst 20745 605 15844 20633 20747
subst 20720 20730 20599 20744 20748
subst 20720 20599 637 20729 20749
= 20716 11147
refl 20715
law 20752
subst 20751 603 605 2848 20753
subst 20717 20718 637 20750 20754
= 1 20716
+ 20646 17
+ 4939 255
+ 20758 127
= 20759 1
+ 780 148
+ 4939 686
= 20762 4941
refl 20761
law 20764
subst 20763 148 650 11868 20765
+ 20758 1
+ 4939 5086
= 20767 20768
spec 15937 142 15938
spec 20769 17 20770
subst 20760 20761 20644 20766 20771
subst 20751 603 20646 20660 20753
subst 20717 20757 20644 20772 20773
subst 20756 20715 20644 20774 20753
+ 1 5276
= 20707 20776
refl 635
law 20778
subst 20777 148 650 11868 20779
subst 20714 651 20664 20680 20780
subst 20714 20664 20644 20676 20781
subst 20714 20644 20715 20775 20782
subst 20714 20715 637 20755 20783
mp 638 20713 20784
intro 20785
mp 20711 20712 20786
intro 20787
mp 20410 2848 20788
intro 20789
gen 20790
mp 608 2848 20791
intro 20792
dne 20793
mp 20401 2848 20794
intro 20795
gen 20796
mp 611 2848 20797
intro 20798
dne 20799
intro 20800
gen 20801
gen 20802
gen 20803
gen 20804
mp 649 20706 20805
intro 20806
= 667 10152
imp 20808 89
all 20809
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
= 10109 10160
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
= 20466 10168
imp 20822 89
all 20823
imp 20824 89
imp 20825 89
all 20826
imp 20827 89
+ 543 4396
+ 392 2281
= 20829 20830
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
* 543 148
+ 491 20838
= 20839 10168
imp 20840 89
all 20841
imp 20842 89
spec 20835 150 2848
* 491 150
+ 392 20845
* 491 25
+ 142 20847
= 20846 20848
spec 20841 25 2848
= 20839 1
+ 392 5285
+ 20852 4361
+ 491 5307
+ 20854 20177
= 20855 1
+ 255 10358
+ 20857 4361
+ 392 9376
+ 20859 20177
= 20860 1
+ 4468 10358
+ 392 20177
+ 20863 9376
= 20864 1
+ 10160 10358
+ 20520 9376
= 20867 1
+ 10337 142
+ 10218 20869
* 543 150
+ 255 20871
= 1 20872
= 20872 1
+ 10218 10337
+ 142 20875
* 127 543
+ 544 20877
+ 255 20878
= 20879 1
+ 142 10337
+ 10218 20881
+ 255 20877
+ 544 20883
+ 544 1
= 20884 20885
spec 5087 10337 5088
refl 20882
law 20888
subst 20886 20881 20869 20887 20889
+ 255 20885
+ 544 5086
= 20891 20892
spec 11878 10218 11879
spec 20893 10337 20894
subst 20880 20882 20870 20890 20895
= 20872 5086
= 20871 1
* 491 42
+ 5 127
* 543 20900
= 20901 1
+ 2178 10358
+ 4378 9376
= 20904 1
+ 10218 10358
+ 544 9376
= 20907 20885
= 2387 12940
spec 66 491 2848
spec 20909 17 20910
refl 20906
law 20912
subst 20908 10358 10337 20911 20913
+ 1 9376
= 20904 20915
spec 20909 1 20910
refl 20903
law 20918
subst 20916 2178 10218 20917 20919
subst 20905 20906 20875 20914 20920
* 543 8
+ 4378 2387
= 20922 20923
* 1148 8
+ 4396 2281
= 20925 20926
all 20927
spec 74 491 2848
spec 20928 1 20929
spec 20924 17 20930
subst 20902 20903 20875 20921 20931
= 20871 2387
spec 11148 1 11149
refl 20847
law 20935
subst 20933 25 42 20934 20936
subst 20898 20899 20875 20932 20937
refl 20848
law 20939
subst 20897 20847 20875 20938 20940
subst 20874 20876 20870 20896 20941
subst 20873 20848 20870 20942 20940
+ 10218 142
+ 20944 10337
+ 544 255
+ 20946 20877
= 20947 1
+ 20946 1
= 20949 20892
* 17 1148
+ 20951 5
+ 20952 1
+ 20951 8
= 20953 20954
all 20955
spec 23 10218 2848
spec 20956 142 20957
spec 20950 10337 20958
subst 20948 20882 20870 20890 20959
+ 20944 10358
+ 20946 9376
= 20962 20949
refl 20961
law 20964
subst 20963 10358 10337 20911 20965
= 20867 20915
= 20520 1
+ 142 10218
spec 5087 10218 5088
= 20520 5086
refl 10160
law 20972
subst 20971 2178 10218 20917 20973
subst 20968 20969 20944 20970 20974
refl 20866
law 20976
subst 20967 10160 20944 20975 20977
subst 20868 20961 20945 20966 20978
subst 20868 20945 20870 20960 20979
subst 20868 20870 20848 20943 20980
= 20864 20915
refl 20862
law 20983
subst 20982 4468 10160 2848 20984
subst 20865 20866 20848 20981 20985
+ 10337 255
+ 492 20987
= 1 20864
+ 492 255
+ 20990 10337
* 17 543
+ 20992 392
+ 20993 20877
= 20994 1
+ 255 10337
+ 492 20996
+ 392 20877
+ 20992 20998
+ 20992 1
= 20999 21000
spec 15633 10337 15634
refl 20997
law 21003
subst 21001 20996 20987 21002 21004
+ 20993 1
+ 20992 6557
= 21006 21007
+ 12031 5
+ 21009 1
+ 12031 8
= 21010 21011
all 21012
spec 23 492 2848
spec 21013 255 21014
spec 21008 10337 21015
subst 20995 20997 20988 21005 21016
+ 20990 10358
+ 20993 9376
= 21019 21006
refl 21018
law 21021
subst 21020 10358 10337 20911 21022
= 20863 1
+ 255 492
spec 15633 492 15634
= 20863 6557
spec 20909 5 20910
refl 4468
law 21029
subst 21027 4361 492 21028 21030
subst 21024 21025 20990 21026 21031
subst 20982 4468 20990 21032 20984
subst 20865 21018 20991 21023 21033
subst 20865 20991 20988 21017 21034
subst 20989 20862 20988 21035 20984
+ 20987 492
+ 20877 392
+ 21038 20992
= 21039 1
+ 10337 20990
+ 20877 21000
+ 20877 1
+ 20992 21043
= 21042 21044
* 142 1148
+ 21046 8
+ 21046 1
+ 5 21048
= 21047 21049
all 21050
spec 34 10337 2848
spec 21051 492 21052
spec 21045 255 21053
+ 10337 21025
+ 392 20992
+ 20877 21056
= 21057 21043
refl 21055
law 21059
subst 21058 21025 20990 21026 21060
+ 21038 1
+ 20877 6557
= 21062 21063
+ 21046 5
+ 21065 1
= 21066 21047
all 21067
spec 23 10337 2848
spec 21068 255 21069
spec 21064 492 21070
subst 21040 21055 21041 21061 21071
subst 21040 21041 20988 21054 21072
+ 20987 4361
+ 21038 20177
= 21075 21062
refl 21074
law 21077
subst 21076 4361 492 21028 21078
+ 1 20177
= 20860 21080
= 20859 1
= 20859 6557
refl 20857
law 21084
subst 21083 10358 10337 20911 21085
subst 21082 20996 20987 21002 21086
refl 20858
law 21088
subst 21081 20857 20987 21087 21089
subst 20861 21074 21037 21079 21090
subst 20861 21037 20988 21073 21091
subst 20861 20988 20862 21036 21092
subst 20861 20862 20848 20986 21093
= 20855 21080
refl 20853
law 21096
subst 21095 20852 20857 2848 21097
subst 20856 20858 20848 21094 21098
+ 10267 392
+ 492 21100
= 1 20855
+ 21100 492
* 142 543
+ 21104 491
+ 21105 20992
= 21106 1
+ 492 392
+ 10267 21108
+ 21104 21000
+ 21104 1
+ 20992 21111
= 21110 21112
* 255 1148
+ 21114 8
+ 21114 1
+ 5 21116
= 21115 21117
all 21118
spec 34 10267 2848
spec 21119 492 21120
spec 21113 392 21121
+ 392 492
+ 10267 21123
+ 491 20992
+ 21104 21125
= 21126 21111
+ 1 491
= 13820 21128
spec 15 392 2848
spec 21129 492 21130
refl 21124
law 21132
subst 21127 21123 21108 21131 21133
+ 21105 1
+ 21104 13820
= 21135 21136
+ 21114 5
+ 21138 1
= 21139 21115
all 21140
spec 23 10267 2848
spec 21141 392 21142
spec 21137 492 21143
subst 21107 21124 21109 21134 21144
subst 21107 21109 21101 21122 21145
+ 21100 4361
+ 21105 20177
= 21148 21135
refl 21147
law 21150
subst 21149 4361 492 21028 21151
= 20854 1
+ 392 10267
spec 21129 10267 21130
= 20854 13820
spec 20909 127 20910
refl 20852
law 21158
subst 21156 5285 10267 21157 21159
subst 21153 21154 21100 21155 21160
subst 21095 20852 21100 21161 21097
subst 20856 21147 21103 21152 21162
subst 20856 21103 21101 21146 21163
subst 21102 20853 21101 21164 21097
+ 492 10267
+ 392 21166
+ 20992 21104
+ 491 21168
= 21169 1
+ 492 21154
+ 491 21104
+ 20992 21172
= 21173 21000
refl 21171
law 21175
subst 21174 21154 21100 21155 21176
+ 491 21000
+ 20992 13820
= 21178 21179
+ 543 8
+ 5 13836
= 21181 21182
all 21183
spec 34 392 2848
spec 21184 492 21185
spec 21180 10267 21186
subst 21170 21171 21101 21177 21187
= 20839 13820
= 20838 1
* 491 20900
* 543 650
= 21192 1
+ 4361 5285
+ 20177 5307
= 21195 1
+ 492 5285
+ 20992 5307
= 21198 21000
refl 21197
law 21200
subst 21199 5285 10267 21157 21201
+ 1 5307
= 21195 21203
refl 21194
law 21205
subst 21204 4361 492 21028 21206
subst 21196 21197 21166 21202 21207
* 543 25
+ 20177 2387
= 21209 21210
spec 20928 5 20929
spec 21211 127 21212
subst 21193 21194 21166 21208 21213
= 20838 2387
spec 2930 5 2931
refl 20845
law 21217
subst 21215 150 20900 21216 21218
subst 21190 21191 21166 21214 21219
refl 20846
law 21221
subst 21189 20845 21166 21220 21222
subst 20851 21167 21101 21188 21223
subst 20851 21101 20853 21165 21224
subst 20851 20853 20848 21099 21225
mp 20849 20850 21226
intro 21227
mp 20843 20844 21228
intro 21229
mp 20837 2848 21230
intro 21231
gen 21232
mp 10163 2848 21233
intro 21234
dne 21235
mp 20828 2848 21236
intro 21237
gen 21238
mp 10166 2848 21239
intro 21240
dne 21241
mp 20821 2848 21242
intro 21243
gen 21244
mp 608 2848 21245
intro 21246
dne 21247
mp 20814 2848 21248
intro 21249
gen 21250
mp 611 2848 21251
intro 21252
dne 21253
intro 21254
intro 21255
gen 21256
gen 21257
gen 21258
gen 21259
mp 634 20807 21260
intro 21261
imp 12242 89
= 127 2907
imp 21264 89
imp 3457 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
s 6134
= 7 21271
imp 21272 89
all 21273
imp 21274 89
* 1 21271
+ 21276 5
= 127 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 21275 21282
imp 21283 89
imp 21284 89
all 21285
imp 12796 89
all 21287
imp 21288 89
all 21289
spec 484 5 2848
spec 21290 1 21291
spec 482 127 21292
= 142 10225
imp 21294 89
imp 11188 21295
imp 21296 89
imp 21297 89
all 21298
imp 21299 89
spec 21298 1 2848
= 142 380
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
imp 378 21306
imp 21307 89
= 392 315
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
imp 313 21313
imp 21314 89
= 392 1271
imp 21316 89
all 21317
imp 21318 89
imp 21319 89
imp 1270 21320
imp 21321 89
imp 21315 21322
imp 2105 21323
all 21324
all 21325
= 184 2113
imp 21327 89
all 21328
imp 21329 89
+ 2118 17
= 142 21331
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
imp 21330 21336
imp 21337 89
imp 21338 89
imp 21326 21339
imp 21340 89
imp 21341 89
imp 21308 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
spec 3455 17 2848
= 372 6831
imp 21349 89
all 21350
imp 21351 89
+ 12866 51
= 127 21353
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
imp 21352 21358
imp 21359 89
* 396 142
s 21361
= 546 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 544
= 255 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
imp 1172 21375
imp 542 21376
all 21377
all 21378
imp 21379 21285
imp 21380 89
imp 21381 89
imp 21360 21382
imp 21383 89
spec 21345 5 2848
mp 21360 2848 2848
= 416 2359
imp 21387 89
all 21388
imp 21389 89
* 1865 255
s 21391
= 1266 21392
imp 21393 89
all 21394
imp 21395 89
* 1 21392
+ 21397 1264
= 392 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21396 21403
imp 21404 89
imp 13602 21405
imp 21390 21406
* 396 392
s 21408
= 3277 21409
imp 21410 89
all 21411
imp 21412 89
* 1 21409
+ 21414 3275
= 491 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 21413 21420
imp 21421 89
imp 1029 21422
imp 12356 21423
all 21424
spec 21425 5 2848
spec 21407 1 21426
= 13820 3034
imp 21428 89
all 21429
imp 21430 89
imp 13840 5592
imp 9349 21432
spec 6247 392 6248
spec 21433 486 21434
mp 542 21435 2848
spec 117 392 2848
mp 21431 21436 21437
mp 3562 21427 21438
mp 1172 21439 2848
intro 21440
intro 21441
gen 21442
gen 21443
mp 21379 2848 21444
mp 21284 21445 2848
intro 21446
mp 21381 21386 21447
intro 21448
mp 21384 21385 21449
intro 21450
mp 21347 21348 21451
intro 21452
mp 3457 2848 21453
* 3566 17
s 21455
= 395 21456
imp 21457 89
all 21458
imp 21459 89
* 1 21456
+ 21461 393
= 127 21462
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
imp 21460 21467
imp 21468 89
= 254 21456
imp 21470 89
all 21471
imp 21472 89
+ 21461 142
= 127 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21473 21479
imp 21480 89
* 12250 127
s 21482
= 2241 21483
imp 21484 89
all 21485
imp 21486 89
* 1 21483
+ 21488 255
= 142 21489
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
imp 21487 21494
imp 21495 89
= 7 21483
imp 21497 89
all 21498
imp 21499 89
+ 21488 5
= 142 21501
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
imp 21500 21506
imp 21507 89
imp 21508 12398
imp 21496 21509
* 12360 142
s 21511
= 184 21512
imp 21513 89
all 21514
imp 21515 89
* 1 21512
+ 21517 17
= 255 21518
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 21516 21523
imp 21524 89
= 7 21512
imp 21526 89
all 21527
imp 21528 89
+ 21517 5
= 255 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21529 21535
imp 21536 89
imp 21537 119
imp 21525 21538
all 21539
imp 13602 119
imp 13590 21541
all 21542
all 21543
= 491 344
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 342 21549
imp 21550 89
= 491 356
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
imp 355 21556
imp 21557 89
imp 21558 119
imp 21551 21559
all 21560
all 21561
all 21562
spec 369 17 2848
spec 21563 5 21564
spec 21544 253 21565
spec 21540 127 21566
spec 21510 2907 21567
mp 21481 21568 2848
= 2241 256
imp 21570 89
all 21571
imp 21572 89
= 3033 486
imp 21574 89
all 21575
imp 21576 89
* 486 127
s 21578
= 7 21579
imp 21580 89
all 21581
imp 21582 89
* 1 21579
+ 21584 5
= 142 21585
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 21583 21590
imp 21591 89
= 494 21483
imp 21593 89
all 21594
imp 21595 89
+ 21488 492
= 142 21597
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 21596 21602
imp 21603 89
imp 21592 21604
imp 21577 21605
imp 3562 21376
all 21607
spec 21608 142 2848
spec 21606 1 21609
spec 107 253 2848
mp 21573 21610 21611
mp 21284 21612 2848
mp 21469 21569 21613
mp 21264 21454 21614
intro 21615
mp 21267 21301 21616
intro 21617
mp 21300 2848 21618
intro 21619
gen 21620
mp 21286 21293 21621
intro 21622
dne 21623
intro 21624
mp 526 2848 2848
intro 21626
intro 21627
mp 528 2848 21628
intro 21629
dne 21630
mp 526 21625 21631
intro 21632
mp 510 2848 2848
intro 21634
intro 21635
mp 528 2848 21636
intro 21637
dne 21638
mp 510 21633 21639
intro 21640
mp 529 2848 2848
intro 21642
intro 21643
mp 531 2848 21644
intro 21645
dne 21646
mp 529 21641 21647
intro 21648
mp 531 2848 13492
intro 21650
dne 21651
mp 387 21649 21652
intro 21653
mp 532 21654 2848
mp 21270 2848 21655
intro 21656
gen 21657
mp 534 2848 21658
intro 21659
dne 21660
mp 21263 2848 21661
intro 21662
gen 21663
mp 537 2848 21664
intro 21665
dne 21666
intro 21667
gen 21668
gen 21669
gen 21670
mp 601 21262 21671
intro 21672
imp 331 89
all 21674
+ 973 5
= 21676 17
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 355 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
* 208 5
spec 473 21687 2848
spec 21686 17 21688
imp 363 89
all 21690
imp 21691 89
spec 21690 1 2848
= 21676 255
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
imp 355 21698
imp 21699 89
imp 21700 363
* 899 1
+ 21702 5
= 21703 392
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 12657 21708
imp 21709 89
imp 21710 12666
all 21711
= 324 491
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
imp 313 21717
imp 21718 89
= 491 315
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
imp 313 21724
imp 21725 89
imp 21719 21726
all 21727
all 21728
spec 478 127 2848
spec 21729 17 21730
spec 21712 5 21731
spec 21701 1 21732
mp 331 21733 2848
mp 322 21693 21734
intro 21735
mp 21692 2848 21736
intro 21737
gen 21738
mp 21675 21689 21739
intro 21740
dne 21741
gen 21742
gen 21743
gen 21744
mp 485 21673 21745
intro 21746
mp 313 2848 2848
intro 21748
intro 21749
mp 330 2848 21750
intro 21751
dne 21752
mp 313 2848 21753
mp 328 2848 2848
intro 21755
intro 21756
mp 330 2848 21757
intro 21758
dne 21759
spec 346 1 2848
+ 14970 17
= 21762 42
= 973 343
spec 66 309 2848
spec 21764 1 21765
refl 324
law 21767
subst 21763 323 314 21766 21768
= 1 21762
subst 21770 324 142 2848 21768
subst 9558 324 315 21769 21771
mp 316 21761 21772
intro 21773
mp 348 2848 21774
intro 21775
gen 21776
mp 327 21760 21777
intro 21778
dne 21779
mp 319 21754 21780
intro 21781
intro 21782
gen 21783
gen 21784
gen 21785
gen 21786
mp 479 21747 21787
intro 21788
= 294 183
imp 21790 89
all 21791
imp 21792 89
imp 21793 89
imp 293 21794
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 472 21799
all 21800
= 10593 0
imp 21802 89
all 21803
imp 21804 89
imp 21805 89
imp 5564 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
ind 472
+ 58 0
= 21813 0
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
imp 461 21818
imp 21819 89
spec 21809 0 2848
* 208 0
+ 21822 0
= 21823 0
spec 21815 0 2848
* 6 0
+ 21826 0
= 21827 1
mul0 208
law 21829
add0 21822
law 21831
subst 21828 21822 0 21830 21832
mp 21824 21825 21833
intro 21834
mp 21817 19326 21835
intro 21836
mp 21820 21821 21837
intro 21838
mp 21811 21812 21839
+ 264 5
= 21841 276
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
imp 8660 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
mp 466 2848 2848
intro 21852
intro 21853
mp 468 2848 21854
intro 21855
dne 21856
+ 18061 5
= 21858 253
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
imp 10619 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
= 6 276
imp 21869 89
= 7297 253
imp 21871 89
all 21872
imp 21873 89
+ 264 183
= 21875 276
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
imp 21874 21880
imp 21881 89
spec 21866 6 2848
imp 17910 89
imp 21884 7393
imp 5592 21885
spec 225 6 2848
spec 21886 276 21887
mp 14238 21888 2848
mp 21870 21889 2848
mp 21874 2848 21890
+ 281 6
= 21892 183
spec 21877 1 2848
+ 261 183
= 21895 1
s 294
+ 261 17
s 21898
= 21899 208
refl 21897
law 21901
subst 21900 294 17 2848 21902
addS 281 5
law 21904
subst 21896 21897 183 21903 21905
mp 21893 21894 21906
intro 21907
mp 21879 21891 21908
intro 21909
mp 21882 21883 21910
intro 21911
mp 21868 2848 21912
intro 21913
+ 264 0
= 21915 276
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
imp 9509 21920
imp 21921 89
spec 21866 0 2848
spec 461 127 2848
mp 9509 2848 21924
* 276 208
+ 21926 0
= 21927 183
spec 21917 208 2848
* 253 6
+ 21930 0
= 21931 1
+ 281 276
+ 261 253
= 21934 1
+ 64 1
+ 64 183
= 21936 21937
subst 19395 6 276 2848 19600
subst 5107 276 6 21939 5125
+ 58 6
refl 21941
law 21942
subst 21938 6 276 21940 21943
subst 21935 21892 183 21906 21944
mulS 276 1
law 21946
add0 21926
law 21948
subst 21932 21926 21933 21947 21949
subst 21932 21933 183 21945 21950
mp 21928 21929 21951
intro 21952
mp 21919 21925 21953
intro 21954
mp 21922 21923 21955
intro 21956
mp 21868 2848 21957
intro 21958
mp 21870 21914 21959
intro 21960
dne 21961
mp 21868 2848 21962
intro 21963
gen 21964
mp 465 21857 21965
intro 21966
dne 21967
intro 21968
mp 293 2848 2848
intro 21970
intro 21971
mp 468 2848 21972
intro 21973
dne 21974
mp 293 21969 21975
mp 21851 2848 21976
intro 21977
gen 21978
mp 471 2848 21979
intro 21980
dne 21981
intro 21982
gen 21983
mp 21801 21840 21984
gen 21985
mp 474 21789 21986
intro 21987
gen 9852
mp 462 21988 21989
intro 21990
= 20348 9036
imp 21992 89
all 21993
imp 21994 89
spec 452 0 2848
+ 1 4700
= 21997 21997
spec 21993 0 2848
refl 21997
law 22000
mp 21998 21999 22001
intro 22002
mp 21995 21996 22003
intro 22004
gen 22005
gen 22006
mp 456 21991 22007
intro 22008
= 254 6831
imp 22010 89
all 22011
imp 22012 89
+ 12866 142
= 127 22014
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
imp 22013 22019
imp 22020 89
imp 12874 3934
imp 22021 22022
= 184 6891
imp 22024 89
all 22025
imp 22026 89
+ 12830 17
= 142 22028
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
imp 22027 22033
imp 22034 89
= 7 6891
imp 22036 89
all 22037
imp 22038 89
+ 12830 5
= 142 22040
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
imp 22039 22045
imp 22046 89
imp 22047 119
imp 22035 22048
all 22049
= 392 344
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 342 22055
imp 22056 89
= 392 356
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
imp 355 22062
imp 22063 89
imp 22064 119
imp 22057 22065
all 22066
all 22067
all 22068
spec 369 5 2848
spec 22069 1 22070
spec 367 0 22071
spec 22050 17 22072
spec 22023 51 22073
mp 428 22074 2848
mp 387 22075 2848
intro 22076
mp 428 2848 2848
intro 22078
intro 22079
mp 430 2848 22080
intro 22081
dne 22082
mp 428 22077 22083
intro 22084
mp 415 2848 2848
intro 22086
intro 22087
mp 430 2848 22088
intro 22089
dne 22090
mp 415 22085 22091
intro 22092
mp 431 2848 2848
intro 22094
intro 22095
mp 433 2848 22096
intro 22097
dne 22098
mp 431 22093 22099
intro 22100
mp 433 2848 13492
intro 22102
dne 22103
mp 387 22101 22104
intro 22105
mp 434 22106 2848
mp 7261 2848 22107
intro 22108
gen 22109
mp 436 2848 22110
intro 22111
dne 22112
mp 1884 2848 22113
intro 22114
gen 22115
mp 439 2848 22116
intro 22117
dne 22118
intro 22119
gen 22120
gen 22121
mp 444 22009 22122
intro 22123
+ 973 17
= 22125 255
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 342 22130
imp 22131 89
+ 15125 127
= 22133 392
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 14951 22138
imp 22139 89
= 7 14333
imp 22141 89
all 22142
imp 22143 89
+ 15125 5
= 22145 392
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22144 22150
imp 22151 89
imp 22152 1591
imp 22140 22153
+ 15137 17
= 22155 491
imp 22156 89
all 22157
imp 22158 89
imp 22159 89
imp 14364 22160
imp 22161 89
= 7 14360
imp 22163 89
all 22164
imp 22165 89
+ 15137 5
= 22167 491
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
imp 22166 22172
imp 22173 89
imp 22174 119
imp 22162 22175
all 22176
= 282 543
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
imp 280 22182
imp 22183 89
= 294 543
imp 22185 89
all 22186
imp 22187 89
imp 22188 89
imp 293 22189
imp 22190 89
imp 22191 119
imp 22184 22192
all 22193
all 22194
spec 306 142 2848
spec 22195 308 22196
spec 22177 5 22197
spec 22154 1 22198
+ 14338 5
= 392 22200
imp 22201 89
all 22202
imp 22203 89
imp 22204 89
imp 22144 22205
imp 22206 89
imp 22207 22152
+ 15159 5
= 22209 491
imp 22210 89
all 22211
imp 22212 89
imp 22213 89
imp 1020 22214
imp 22215 89
imp 1029 22216
all 22217
= 543 315
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
imp 313 22223
imp 22224 89
= 324 543
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 313 22230
imp 22231 89
imp 22225 22232
all 22233
all 22234
spec 335 142 2848
spec 22235 127 22236
spec 22218 17 22237
spec 22208 5 22238
mp 351 22239 2848
mp 22132 22199 22240
spec 22208 1 22238
mp 363 22242 2848
mp 21700 22241 22243
intro 22244
intro 22245
gen 22246
gen 22247
gen 22248
gen 22249
gen 22250
mp 370 22124 22251
intro 22252
mp 321 2848 21750
intro 22254
dne 22255
mp 313 2848 22256
spec 22127 1 2848
= 21762 1
subst 22259 315 142 14895 21769
mp 325 22258 22260
intro 22261
mp 22129 2848 22262
intro 22263
gen 22264
mp 318 14888 22265
intro 22266
dne 22267
mp 328 22257 22268
intro 22269
intro 22270
gen 22271
gen 22272
gen 22273
gen 22274
mp 336 22253 22275
intro 22276
imp 266 89
all 22278
= 262 21898
= 2884 11147
= 142 127
imp 22281 22282
spec 2893 17 2894
spec 22283 261 22284
+ 6134 142
= 22286 1
= 392 1
+ 18061 127
+ 6134 127
= 22289 22290
= 416 256
imp 22292 89
all 22293
imp 22294 89
= 254 486
imp 22296 89
all 22297
imp 22298 89
+ 563 127
= 22300 392
+ 18061 142
= 22302 392
imp 22303 219
imp 22301 22304
imp 22299 22305
= 2241 3034
imp 22307 89
all 22308
imp 22309 89
+ 2112 142
= 22311 491
* 486 1
+ 22313 255
= 22314 491
imp 22315 219
imp 22312 22316
imp 22310 22317
all 22318
= 3033 2359
imp 22320 89
all 22321
imp 22322 89
+ 3035 255
= 22324 543
* 3034 1
+ 22326 17
= 22327 543
imp 22328 219
imp 22325 22329
imp 22323 22330
all 22331
all 22332
= 254 2432
imp 22334 89
all 22335
imp 22336 89
+ 2360 127
= 22338 1148
* 2359 1
+ 22340 17
= 22341 1148
imp 22342 219
imp 22339 22343
imp 22337 22344
all 22345
all 22346
all 22347
all 9604
spec 274 255 2848
spec 22349 142 22350
spec 22348 17 22351
spec 22333 127 22352
spec 22319 1 22353
spec 22306 5 22354
mp 22295 22355 2848
mp 266 22356 2848
mp 263 22357 2848
mp 123 10718 22358
= 2241 486
imp 22360 89
all 22361
imp 22362 89
= 22286 392
= 22289 392
imp 22365 841
imp 22364 22366
imp 22363 22367
= 3033 3034
imp 22369 89
all 22370
imp 22371 89
+ 2112 255
= 22373 491
+ 22313 142
= 22375 491
imp 22376 219
imp 22374 22377
imp 22372 22378
all 22379
= 7230 2359
imp 22381 89
all 22382
imp 22383 89
+ 3035 392
= 22385 543
imp 22386 22329
imp 22384 22387
all 22388
all 22389
spec 22348 127 22351
spec 22390 17 22391
spec 22380 5 22392
spec 22368 1 22393
mp 260 22394 2848
mp 263 22395 2848
mp 266 22396 2848
mp 219 22359 22397
subst 1465 5 1 22398 5274
subst 1410 1 5 22399 5646
refl 21898
law 22401
subst 22291 5 1 22400 22402
= 1 22300
refl 265
law 22405
subst 22404 265 255 2848 22406
subst 22288 265 21898 22403 22407
subst 22287 255 21898 22408 2848
mp 22280 22285 22409
mp 12397 2848 22410
intro 22411
gen 22412
mp 22279 2848 22413
intro 22414
dne 22415
mp 37 2848 22416
intro 22417
gen 22418
mp 285 2848 22419
intro 22420
dne 22421
intro 22422
mp 298 2848 2848
intro 22424
intro 22425
mp 300 2848 22426
intro 22427
dne 22428
mp 298 22423 22429
intro 22430
mp 300 2848 21972
intro 22432
dne 22433
mp 293 22431 22434
intro 22435
mp 301 22436 2848
intro 22437
mp 286 2848 2848
intro 22439
intro 22440
mp 288 2848 22441
intro 22442
dne 22443
mp 286 22438 22444
intro 22445
intro 10635
intro 22447
mp 288 2848 22448
intro 22449
dne 22450
mp 280 22446 22451
intro 22452
mp 289 22453 2848
intro 22454
intro 22455
gen 22456
gen 22457
gen 22458
gen 22459
mp 307 22277 22460
intro 22461
s 22286
+ 22463 1
= 22464 22286
imp 22465 89
all 22466
imp 22467 89
spec 196 262 2848
+ 22300 1
= 22470 22286
imp 22471 89
all 22472
imp 22473 89
= 22464 22300
imp 22475 89
all 22476
imp 22477 89
+ 21578 255
s 22479
+ 22480 1
+ 6147 142
= 22481 22482
imp 22483 89
all 22484
imp 22485 89
+ 22482 1
= 22487 5
imp 22488 89
all 22489
imp 22490 89
= 22481 5
imp 22492 89
all 22493
imp 22494 89
imp 22491 22495
imp 22486 22496
* 3034 142
+ 22498 392
s 22499
+ 22500 1
= 22501 17
imp 22502 89
all 22503
imp 22504 89
= 22501 5
imp 22506 89
all 22507
imp 22508 89
imp 123 22509
imp 22505 22510
all 22511
s 262
spec 140 22513 2848
spec 22512 265 22514
spec 22497 262 22515
+ 6134 256
+ 22517 1
= 22518 22300
imp 22519 89
all 22520
imp 22521 89
= 22464 22517
imp 22523 89
all 22524
imp 22525 89
+ 21578 486
= 22481 22527
imp 22528 89
all 22529
imp 22530 89
+ 22527 1
= 22532 5
imp 22533 89
all 22534
imp 22535 89
imp 22536 22495
imp 22531 22537
spec 22512 21934 22514
spec 22538 265 22539
+ 6134 253
+ 22541 1
= 22542 22517
imp 22543 89
all 22544
imp 22545 89
= 22464 22541
imp 22547 89
all 22548
imp 22549 89
+ 21578 256
= 22481 22551
imp 22552 89
all 22553
imp 22554 89
+ 22551 1
= 22556 5
imp 22557 89
all 22558
imp 22559 89
imp 22560 22495
imp 22555 22561
+ 261 276
spec 22512 22563 22514
spec 22562 21934 22564
= 22513 22563
= 22463 1
imp 22567 22495
spec 125 22513 2848
spec 22568 22563 22569
= 1 22541
addS 261 127
law 22572
refl 22563
law 22574
subst 22571 22563 22513 22573 22575
mp 22566 22570 22576
mp 22550 22565 22577
= 6135 6134
imp 22579 89
all 22580
imp 22581 89
+ 21578 1
= 22583 21578
imp 22584 89
all 22585
imp 22586 89
+ 21578 5
= 22556 22588
imp 22589 89
all 22590
imp 22591 89
imp 6066 22592
imp 22587 22593
+ 22498 1
= 22595 22498
imp 22596 89
all 22597
imp 22598 89
+ 22498 17
+ 22600 1
+ 22498 5
= 22601 22602
imp 22603 89
all 22604
imp 22605 89
imp 123 22606
imp 22599 22607
all 22608
+ 13353 1
= 22610 127
imp 22611 89
all 22612
imp 22613 89
+ 13353 17
+ 22615 1
= 22616 150
imp 22617 89
all 22618
imp 22619 89
imp 123 22620
imp 22614 22621
all 22622
all 22623
spec 159 261 2848
spec 22624 261 22625
spec 22609 276 22626
spec 22594 253 22627
spec 107 261 2848
mp 22582 22628 22629
mp 260 22630 2848
mp 22546 22578 22631
mp 22526 22540 22632
+ 563 1
= 22634 22300
imp 22635 89
all 22636
imp 22637 89
= 22518 563
imp 22639 89
all 22640
imp 22641 89
= 22532 6147
imp 22643 89
all 22644
imp 22645 89
= 6148 5
imp 22647 89
all 22648
imp 22649 89
imp 22650 22536
imp 22646 22651
+ 22498 3034
+ 22653 1
= 22654 17
imp 22655 89
all 22656
imp 22657 89
= 22654 5
imp 22659 89
all 22660
imp 22661 89
imp 123 22662
imp 22658 22663
all 22664
spec 140 21934 2848
spec 22665 264 22666
spec 22652 265 22667
* 256 183
+ 22669 1
= 22670 563
imp 22671 89
all 22672
imp 22673 89
= 22518 22669
imp 22675 89
all 22676
imp 22677 89
* 486 276
= 22532 22679
imp 22680 89
all 22681
imp 22682 89
+ 22679 1
= 22684 5
imp 22685 89
all 22686
imp 22687 89
imp 22688 22536
imp 22683 22689
spec 22665 21930 22666
spec 22690 264 22691
= 21934 21930
= 22517 1
imp 22694 22536
spec 125 21934 2848
spec 22695 21930 22696
= 1 22669
mulS 253 5
law 22699
refl 21930
law 22701
subst 22698 21930 21934 22700 22702
mp 22693 22697 22703
mp 22678 22692 22704
= 22684 2112
imp 22706 89
all 22707
imp 22708 89
imp 5592 22709
imp 21577 22710
= 7230 3034
imp 22712 89
all 22713
imp 22714 89
= 7236 3035
imp 22716 89
all 22717
imp 22718 89
imp 123 22719
imp 22715 22720
all 22721
= 13253 127
imp 22723 89
all 22724
imp 22725 89
* 2359 17
+ 22727 1
= 22728 163
imp 22729 89
all 22730
imp 22731 89
imp 123 22732
imp 22726 22733
all 22734
all 22735
spec 172 253 2848
spec 22736 253 22737
spec 22722 6 22738
spec 22711 1 22739
mp 21573 22740 21611
mp 201 22741 2848
mp 22674 22705 22742
mp 22642 22668 22743
= 265 265
spec 22636 17 2848
mp 22745 22746 22406
intro 22747
mp 22638 22744 22748
mp 22522 22633 22749
mp 22478 22516 22750
= 265 262
= 22300 1
imp 22753 22491
spec 125 265 2848
spec 22754 262 22755
= 1 22286
refl 262
law 22758
subst 22757 262 255 2848 22759
subst 22753 255 262 22760 2848
mp 22752 22756 22761
mp 22474 22751 22762
mp 22468 22469 22763
intro 22764
mp 201 22765 7627
intro 22766
dne 22767
intro 22768
intro 22769
intro 22770
gen 22771
gen 22772
gen 22773
gen 22774
gen 22775
gen 22776
mp 275 22462 22777
intro 22778
mp 219 7699 20196
spec 19514 1 19515
subst 1410 1 5 2848 5646
mp 119 22781 22782
mp 123 2848 22783
intro 22784
mp 1785 22780 22785
intro 22786
gen 22787
gen 22788
mp 252 22779 22789
intro 22790
= 236 235
= 235 8292
imp 22793 8712
imp 6432 22794
= 8292 236
imp 22796 1590
imp 15023 22797
all 22798
spec 241 5 2848
spec 22799 17 22800
spec 22795 1 22801
mp 897 22802 6471
* 127 6
= 1 22804
refl 235
law 22806
subst 22805 235 236 2848 22807
mp 22792 22803 22808
subst 1465 5 17 22809 5274
mp 37 2848 22810
intro 22811
= 8292 235
imp 22813 12397
imp 147 22814
* 142 208
= 22816 236
imp 22817 9317
imp 10799 22818
all 22819
spec 241 17 2848
spec 22820 5 22821
spec 22815 1 22822
mp 132 22823 2848
mp 237 22824 2848
mp 37 2848 22825
intro 22826
mp 6466 22812 22827
intro 22828
dne 22829
intro 22830
gen 22831
gen 22832
gen 22833
mp 245 22791 22834
intro 22835
= 7539 0
= 142 143
= 1 5111
refl 5109
law 22840
subst 22839 5109 127 5115 22841
subst 22838 0 1 5738 22842
subst 12398 128 17 2848 22843
intro 22844
= 21936 0
= 16150 0
imp 22847 206
spec 233 64 2848
spec 22848 1 22849
+ 6298 5
= 22851 1
= 1 19365
mulS 1 5
law 22854
refl 7539
law 22856
subst 22853 7539 21936 22855 22857
subst 22852 7539 0 2848 22858
mp 22846 22850 22859
mp 206 22845 22860
intro 22861
+ 22804 7539
+ 22804 0
= 22863 22864
+ 1 19365
= 22866 5834
= 19365 0
imp 22867 22868
+ 1 19370
= 22870 13
= 19370 5
imp 22871 22872
all 22873
spec 46 7539 2848
spec 22874 0 22875
spec 22869 22804 22876
+ 11108 19365
= 22878 1
* 128 6
* 11913 183
= 22881 1
* 17 6
* 127 183
= 22884 1
+ 11108 0
= 1 22886
add0 22804
law 22888
refl 22864
law 22890
subst 22887 22864 22804 22889 22891
= 1 11108
refl 22804
law 22894
subst 22893 22804 22883 2848 22895
subst 22885 22804 22864 22892 22896
* 1 183
= 22881 22898
refl 22880
law 22900
subst 22899 128 17 2848 22901
subst 22882 22883 22864 22897 22902
+ 7016 127
+ 64 22904
+ 1 22905
= 1 22881
* 11147 5858
+ 5 142
* 22909 11115
= 22910 1
+ 1 64
+ 22912 22904
+ 18154 1
+ 5 16150
= 22914 22915
spec 22 64 15493
spec 22916 22904 22917
* 1 5858
* 127 5858
+ 22919 22920
* 5 11115
+ 22922 11116
= 22923 1
+ 22912 22920
+ 18154 11116
= 22926 22914
= 11116 1
+ 127 7016
spec 2930 7016 2931
+ 16312 163
= 11121 1
+ 127 163
= 11125 143
refl 22933
law 22935
subst 22934 163 7016 7029 22936
= 11121 7178
spec 53 127 2848
refl 22931
law 22940
subst 22938 16312 127 22939 22941
subst 22932 22933 22929 22937 22942
* 142 457
+ 7886 758
= 22944 22945
spec 18218 51 18219
spec 22946 5 22947
subst 22928 22931 22929 22943 22948
subst 22928 22929 22904 22930 22949
refl 22925
law 22951
subst 22927 22920 22904 22950 22952
+ 1 11116
= 22923 22954
= 22922 1
+ 52 64
+ 5065 6298
+ 1 6298
= 22958 22959
refl 22957
law 22961
subst 22960 52 1 7492 22962
spec 7498 5 7500
subst 22956 22957 22912 22963 22964
refl 22921
law 22966
subst 22955 22919 22912 22965 22967
subst 22924 22925 22913 22953 22968
* 22909 1
+ 59 758
= 22970 22971
spec 79 127 15605
spec 22972 5858 22973
subst 22911 22921 22913 22969 22974
subst 22911 22913 22906 22918 22975
* 11147 6
* 22909 183
= 22978 22970
refl 22977
law 22980
subst 22979 6 5858 17926 22981
spec 2930 1 2931
subst 22899 128 11147 22983 22901
subst 22882 22977 22908 22982 22984
subst 22882 22908 22906 22976 22985
subst 22907 22880 22906 22986 22901
+ 22904 22912
+ 11111 18154
= 22989 1
+ 64 127
+ 1 22991
+ 7016 22992
+ 6298 142
+ 5 22994
+ 1716 22995
= 22996 1
+ 7016 22991
+ 1 22998
+ 1716 22994
+ 5 23000
= 23001 8
+ 1716 16150
+ 6298 7021
= 23003 23004
spec 18324 64 18325
spec 23005 127 23006
refl 22999
law 23008
subst 23002 22998 22905 23007 23009
spec 18324 1 18325
spec 17379 22991 23011
subst 22997 22999 22906 23010 23012
+ 127 22912
+ 7016 23014
+ 142 18154
+ 1716 23016
= 23017 7021
= 23016 1
+ 127 64
+ 1 23020
+ 142 6298
+ 5 23022
= 23023 8
spec 2930 64 2931
refl 23021
law 23026
subst 23024 23020 22991 23025 23027
spec 11899 64 15925
subst 23019 23021 22992 23028 23029
refl 23015
law 23031
subst 23018 23014 22992 23030 23032
+ 11111 1
+ 1716 143
= 23034 23035
+ 1198 5
+ 23037 1
= 23038 18320
all 23039
spec 23 7016 2848
spec 23040 127 23041
spec 23036 22912 23042
subst 22990 23015 22993 23033 23043
subst 22990 22993 22906 23013 23044
+ 22904 7539
+ 11111 19365
= 23047 23034
= 19365 1
= 19365 59
subst 23050 6 5858 17926 22857
subst 23049 22919 22912 22965 23051
refl 23046
law 23053
subst 23048 7539 22912 23052 23054
= 22878 22866
= 11108 1
= 11108 758
subst 23058 6 5858 17926 22895
subst 23057 22920 22904 22950 23059
refl 22863
law 23061
subst 23056 22804 22904 23060 23062
subst 22879 23046 22988 23055 23063
subst 22879 22988 22906 23045 23064
subst 22879 22906 22880 22987 23065
subst 22879 22880 22864 22903 23066
mp 22865 22877 23067
mp 22837 22862 23068
mp 12397 2848 23069
intro 23070
gen 23071
mp 131 2848 23072
intro 23073
dne 23074
intro 23075
intro 23076
gen 23077
gen 23078
gen 23079
mp 242 22836 23080
intro 23081
+ 5 208
= 23083 0
= 208 0
imp 23084 23085
imp 232 23086
all 23087
= 5834 0
imp 23089 9807
ind 232
mp 23090 23091 9822
= 9 0
nz 8
law 23094
s 18
= 23096 1
+ 17 6
= 1 23098
addS 5 1
law 23100
refl 23083
law 23102
subst 23099 23083 9 23101 23103
subst 23097 23083 0 2848 23104
mp 23093 23095 23105
intro 23106
dne 23107
intro 23108
intro 23109
gen 23110
mp 23088 23092 23111
gen 23112
mp 234 23082 23113
intro 23114
spec 6247 1 6248
spec 5594 5 23116
spec 13181 1 13182
mp 123 23118 2848
mp 202 23119 2848
mp 201 23117 23120
mp 219 23121 2848
mp 6759 6760 23122
intro 23123
dne 23124
intro 23125
intro 23126
gen 23127
gen 23128
mp 230 23115 23129
intro 23130
mp 207 19281 2848
spec 1901 1 2848
+ 253 5
= 23134 1
= 1 148
refl 150
law 23137
subst 23136 150 17 2848 23138
subst 1445 17 150 23139 6333
= 23134 143
+ 51 11147
+ 127 208
+ 142 6
= 1 23144
= 23144 1
+ 142 5858
= 23147 1
+ 51 11913
= 23149 457
refl 11895
law 23151
subst 23150 128 11147 22983 23152
+ 142 457
+ 51 143
= 23154 23155
spec 15917 51 15918
spec 23156 1 23157
subst 23148 11895 23142 23153 23158
= 23144 143
refl 23143
law 23161
subst 23160 208 457 6880 23162
subst 23146 11894 23142 23159 23163
subst 23145 23143 23142 23164 23162
+ 2881 1
+ 2897 5
= 23167 1
+ 2897 1
= 23169 23155
spec 5862 127 5863
spec 23170 1 23171
subst 23168 11895 23142 23153 23172
= 23134 13
refl 416
law 23175
subst 23174 276 2881 5123 23176
subst 23135 23166 23142 23173 23177
subst 23135 23142 23143 23165 23178
subst 23141 208 5 10592 23179
subst 23135 150 17 23140 23180
mp 5585 23133 23181
intro 23182
mp 1903 2848 23183
intro 23184
gen 23185
mp 211 23132 23186
intro 23187
dne 23188
mp 5588 2848 23189
intro 23190
= 127 128
subst 23192 0 1 5738 11645
subst 3934 25 5 2848 23193
mp 37 2848 23194
intro 23195
dne 23196
mp 5588 2848 23197
intro 23198
mp 207 23191 23199
intro 23200
dne 23201
mp 5588 2848 23202
intro 23203
gen 23204
mp 122 2848 23205
intro 23206
dne 23207
intro 23208
intro 23209
gen 23210
gen 23211
mp 226 23131 23212
intro 23213
= 8 183
imp 23215 89
all 23216
imp 23217 89
imp 1829 23218
all 23219
imp 221 23220
all 23221
imp 112 89
imp 23223 732
all 23224
ind 221
mp 112 2848 5600
intro 23227
dne 23228
intro 23229
gen 23230
mp 23225 23226 23231
spec 190 1 2848
spec 189 17 23233
spec 6468 1 2848
imp 1062 9533
spec 190 17 2848
spec 23236 1 23237
mp 136 23238 2848
subst 6123 208 5 10592 23239
mp 5588 2848 23240
intro 23241
mp 849 23235 23242
mp 841 23234 23243
subst 19353 208 5 10592 23244
mp 8577 2848 23245
intro 23246
gen 23247
mp 211 23132 23248
intro 23249
dne 23250
mp 23218 2848 23251
intro 23252
spec 112 6 2848
subst 7398 0 1 5738 23254
mp 23218 2848 23255
intro 23256
mp 207 23253 23257
intro 23258
dne 23259
intro 23260
gen 23261
intro 23262
gen 23263
mp 23222 23232 23264
mp 222 23214 23265
intro 23266
imp 23085 89
= 6 208
imp 23269 89
all 23270
imp 23271 89
imp 23268 23272
imp 213 23273
all 23274
imp 9807 89
= 0 208
imp 23277 89
all 23278
imp 23279 89
imp 23276 23280
ind 213
mp 9807 2848 5621
intro 23283
dne 23284
intro 23285
mp 23281 23282 23286
= 208 208
spec 23270 1 2848
refl 208
law 23290
mp 23288 23289 23291
intro 23292
intro 23293
intro 23294
gen 23295
mp 23275 23287 23296
mp 214 23267 23297
intro 23298
mp 201 23117 2848
spec 125 1 2848
spec 124 5 23301
subst 1465 5 1 2848 5274
mp 1410 23302 23303
mp 219 23300 23304
mp 6759 6760 23305
intro 23306
intro 23307
gen 23308
gen 23309
mp 205 23299 23310
intro 23311
nz 1
law 23313
= 23083 6858
+ 1 6
= 23316 5834
= 6 0
imp 23317 23318
+ 1 183
= 23320 13
= 183 5
imp 23321 23322
all 23323
spec 46 208 2848
spec 23324 0 23325
spec 23319 5 23326
= 23098 1
= 1 11153
refl 6858
law 23330
subst 23329 6858 5 17916 23331
subst 17895 5 6858 23332 2848
+ 17 5858
= 23334 1
+ 17 457
= 23336 17904
spec 15764 51 15765
spec 23337 1 23338
subst 23335 5860 17892 17902 23339
= 23098 25
subst 23341 208 457 6880 23103
subst 23328 16905 17892 23340 23342
subst 23328 17892 7 17931 23343
subst 23328 7 6858 23333 23344
mp 23315 23327 23345
mp 23085 23314 23346
mp 89 2848 23347
intro 23348
gen 23349
mp 194 2848 23350
intro 23351
dne 23352
intro 23353
gen 23354
mp 197 23312 23355
intro 23356
spec 6240 1 2848
+ 276 5
= 23359 208
= 1 150
refl 25
law 23362
subst 23361 25 5 2848 23363
subst 1465 5 25 23364 5274
= 23359 1
+ 51 42
s 25
s 150
= 1 23369
= 23369 1
+ 42 51
+ 20900 51
= 23373 1
+ 1 11115
spec 16906 17 16908
+ 1 2515
+ 5 2278
= 23378 8
refl 23377
law 23380
subst 23379 2515 11115 11150 23381
+ 20900 1
= 23383 15762
spec 22 17 15493
spec 23384 51 23385
subst 23374 23377 23375 23382 23386
subst 23374 23375 23367 23376 23387
s 42
= 1 23373
+ 42 0
s 23391
+ 20900 0
s 23393
= 23394 208
add0 42
law 23396
refl 23392
law 23398
subst 23395 23391 42 23397 23399
addS 42 0
law 23401
subst 23374 23392 23389 23400 23402
refl 23372
law 23404
subst 23390 23372 23389 23403 23405
= 23369 208
refl 23368
law 23408
subst 23407 25 42 20934 23409
subst 23371 23389 23372 23406 23410
subst 23371 23372 23367 23388 23411
subst 23370 23368 23367 23412 23409
+ 2881 5
= 23414 1
+ 51 150
= 23416 457
refl 17904
law 23418
subst 23417 25 42 20934 23419
= 23166 11895
spec 5862 17 5863
spec 23421 1 23422
subst 23415 17904 23367 23420 23423
= 23359 13
refl 184
law 23426
subst 23425 183 11115 11167 23427
subst 23366 17903 23367 23424 23428
subst 23366 23367 23368 23413 23429
subst 23360 25 5 23365 23430
mp 185 23358 23431
intro 23432
mp 6242 2848 23433
intro 23434
gen 23435
mp 122 2848 23436
intro 23437
dne 23438
intro 23439
gen 23440
gen 23441
mp 191 23357 23442
intro 23443
spec 145 1 2848
+ 128 5
= 23446 18
= 11914 128
= 11913 127
imp 23448 23449
= 13754 8
= 13753 5
imp 23451 23452
all 23453
spec 40 128 2848
spec 23454 17 23455
spec 23450 5 23456
+ 11913 17
= 23458 1
+ 1 20900
+ 148 5
= 1 23461
= 23461 1
+ 650 5
= 23464 1
+ 5 11147
spec 32 127 15780
+ 17 11913
= 23468 25
refl 15762
law 23470
subst 23469 128 11147 22983 23471
+ 650 1
+ 17 143
= 23473 23474
spec 15451 127 15452
spec 23475 1 23476
subst 23465 15762 23466 23472 23477
subst 23465 23466 23460 23467 23478
= 23461 13
refl 174
law 23481
subst 23480 150 20900 21216 23482
subst 23463 23383 23460 23479 23483
subst 23462 174 23460 23484 23482
+ 11147 5
+ 22909 17
= 23487 1
+ 1 150
+ 5 148
= 23490 8
refl 23489
law 23492
subst 23491 150 20900 21216 23493
+ 22909 1
= 23495 11898
spec 22 127 15493
spec 23496 5 23497
subst 23488 23489 23460 23494 23498
= 23458 42
refl 23446
law 23501
subst 23500 128 11147 22983 23502
subst 23459 23486 23460 23499 23503
subst 23459 23460 174 23485 23504
subst 23459 174 18 2848 23505
mp 23447 23457 23506
mp 129 23445 23507
intro 23508
mp 147 2848 23509
intro 23510
gen 23511
mp 177 2848 23512
intro 23513
dne 23514
intro 23515
gen 23516
gen 23517
gen 23518
mp 182 23444 23519
intro 23520
= 7107 161
imp 23522 89
all 23523
imp 23524 89
= 7119 1302
imp 23526 89
all 23527
imp 23528 89
+ 7016 758
+ 1302 23530
= 23531 161
spec 23527 23530 2848
+ 1716 64
+ 1349 23534
= 23535 590
= 1 5161
refl 978
law 23538
subst 23537 978 142 2848 23539
subst 2234 142 978 23540 9677
* 5161 5
+ 1716 23542
+ 1349 23543
* 5161 1
= 23544 23545
= 1 11913
refl 128
law 23548
subst 23547 128 17 2848 23549
subst 1445 17 128 23550 6333
= 23544 1
+ 7016 1198
+ 2907 23553
+ 64 23554
* 978 128
* 5161 11913
= 1 23557
= 23557 1
+ 5 255
* 23560 11147
+ 17 392
* 23562 22909
= 23563 1
+ 64 7016
+ 2907 1198
+ 23565 23566
+ 6298 1716
+ 393 8009
+ 23568 23569
= 23570 1
+ 7016 23566
+ 64 23572
+ 1716 23569
+ 6298 23574
= 23575 16150
+ 1716 15422
+ 393 7021
= 23577 23578
spec 18324 2907 18325
spec 23579 1198 23580
refl 23573
law 23582
subst 23576 23572 23554 23581 23583
+ 23568 1
= 23585 23004
spec 16259 7016 16260
spec 23586 23566 23587
subst 23571 23573 23555 23584 23588
* 5 11147
* 255 11147
+ 23590 23591
* 17 22909
* 392 22909
+ 23593 23594
= 23595 1
+ 23565 23591
+ 23568 23594
= 23598 23585
= 23594 1
+ 604 1302
+ 666 1349
= 23602 1
+ 2907 1302
+ 393 1349
= 23605 15422
spec 15986 127 15987
refl 23604
law 23608
subst 23606 1302 1198 23607 23609
+ 1 1349
= 23602 23611
refl 23601
law 23613
subst 23612 604 2907 15988 23614
subst 23603 23604 23566 23610 23615
spec 20246 1 20247
spec 4996 127 23617
subst 23600 23601 23566 23616 23618
refl 23597
law 23620
subst 23599 23591 23566 23619 23621
+ 1 23594
= 23595 23623
= 23593 1
+ 59 7016
+ 69 1716
= 23627 7022
refl 23626
law 23629
subst 23628 59 64 6304 23630
spec 5080 1 5081
spec 72 127 23632
subst 23625 23626 23565 23631 23633
refl 23592
law 23635
subst 23624 23590 23565 23634 23636
subst 23596 23597 23567 23622 23637
* 23562 1
+ 70 668
= 23639 23640
* 150 1
+ 446 59
= 23642 23643
all 23644
spec 80 5 2848
spec 23645 255 23646
spec 23641 11147 23647
subst 23564 23592 23567 23638 23648
subst 23564 23567 23555 23589 23649
* 23560 128
* 23562 11913
= 23652 23639
refl 23651
law 23654
subst 23653 128 11147 22983 23655
* 1 11913
= 23557 23657
spec 15633 5 15634
refl 23556
law 23660
subst 23658 978 23560 23659 23661
subst 23559 23651 23561 23656 23662
subst 23559 23561 23555 23650 23663
subst 23558 23556 23555 23664 23661
+ 2907 7016
+ 64 23666
+ 1198 23667
+ 393 1716
+ 6298 23669
+ 8009 23670
= 23671 1
+ 1198 23666
+ 64 23673
+ 8009 23669
+ 6298 23675
= 23676 16150
= 23675 1
+ 1198 7016
+ 2907 23679
+ 8009 1716
+ 393 23681
= 23682 15422
+ 8009 1
+ 1 8009
= 23684 23685
spec 15 1198 2848
spec 23686 7016 23687
refl 23680
law 23689
subst 23683 23679 23553 23688 23690
+ 8009 15422
+ 393 23684
= 23692 23693
+ 8107 8
+ 8107 1
+ 5 23696
= 23695 23697
all 23698
spec 34 1198 2848
spec 23699 2907 23700
spec 23694 7016 23701
subst 23678 23680 23554 23691 23702
refl 23674
law 23704
subst 23677 23673 23554 23703 23705
+ 8009 16150
+ 6298 23684
= 23707 23708
spec 23699 64 23700
spec 23709 23666 23710
subst 23672 23674 23555 23706 23711
* 978 1
+ 7016 23713
+ 1198 23714
+ 8009 23543
= 23716 23684
= 23543 1
+ 64 2907
+ 7016 23719
+ 6298 393
+ 1716 23721
= 23722 1
+ 7016 2907
+ 64 23724
+ 1716 393
+ 6298 23726
= 23727 16150
spec 7023 2907 7024
refl 23725
law 23730
subst 23728 23724 23666 23729 23731
spec 23005 2907 23006
subst 23723 23725 23667 23732 23733
= 23543 7021
= 23542 1
* 23560 1
* 23562 5
= 23738 1
+ 59 604
+ 69 666
= 23741 1
+ 64 604
+ 6298 666
= 23744 16150
refl 23743
law 23746
subst 23745 604 2907 15988 23747
= 23741 15992
refl 23740
law 23750
subst 23749 59 64 6304 23751
subst 23742 23743 23719 23748 23752
spec 23641 1 23647
subst 23739 23740 23719 23753 23754
= 23542 64
refl 23713
law 23757
subst 23756 978 23560 23659 23758
subst 23736 23737 23719 23755 23759
refl 23714
law 23761
subst 23735 23713 23719 23760 23762
subst 23718 23720 23667 23734 23763
refl 23715
law 23765
subst 23717 23714 23667 23764 23766
+ 1 23543
= 23544 23768
+ 1302 23714
refl 23770
law 23771
subst 23769 1302 1198 23607 23772
subst 23552 23715 23668 23767 23773
subst 23552 23668 23555 23712 23774
subst 23552 23555 23556 23665 23775
subst 23546 128 17 23551 23776
subst 23536 978 142 23541 23777
mp 23532 23533 23778
intro 23779
mp 23529 2848 23780
intro 23781
gen 23782
mp 131 2848 23783
intro 23784
dne 23785
mp 23525 2848 23786
intro 23787
gen 23788
mp 146 2848 23789
intro 23790
dne 23791
intro 23792
intro 23793
gen 23794
gen 23795
gen 23796
gen 23797
mp 173 23521 23798
intro 23799
+ 686 1
= 23801 148
imp 23802 89
all 23803
imp 23804 89
+ 1305 1
= 23806 686
imp 23807 89
all 23808
imp 23809 89
+ 686 8
= 23811 148
spec 23808 8 2848
+ 1305 18
= 23814 11147
+ 5161 1
= 23814 23816
= 23814 1
+ 5 11890
+ 1 23819
+ 978 128
+ 5161 11913
= 1 23822
= 23822 1
+ 23560 11147
+ 23562 22909
= 23826 1
+ 1 11890
+ 5 23828
spec 32 11890 15780
+ 255 11147
+ 5 23831
+ 392 22909
+ 17 23833
= 23834 25
= 23833 1
+ 1 686
+ 5 1305
= 23838 8
spec 15633 127 15634
refl 23837
law 23841
subst 23839 686 11890 23840 23842
+ 491 8
+ 5 13820
= 23844 23845
all 23846
spec 34 255 2848
spec 23847 1 23848
spec 11877 127 23849
subst 23836 23837 23828 23843 23850
refl 23832
law 23852
subst 23835 23831 23828 23851 23853
+ 23562 1
+ 17 6557
= 23855 23856
spec 15451 255 15452
spec 23857 11147 23858
subst 23827 23832 23829 23854 23859
subst 23827 23829 23820 23830 23860
+ 23560 128
+ 23562 11913
= 23863 23855
refl 23862
law 23865
subst 23864 128 11147 22983 23866
+ 1 11913
= 23822 23868
refl 23821
law 23870
subst 23869 978 23560 23659 23871
subst 23824 23862 23825 23867 23872
subst 23824 23825 23820 23861 23873
subst 23823 23821 23820 23874 23871
+ 11890 13
+ 20575 4925
= 23877 1
+ 1 23560
+ 127 23879
+ 5 23562
+ 142 23881
= 23882 1
+ 127 23560
+ 1 23884
+ 142 23562
+ 5 23886
= 23887 8
+ 142 25
= 23889 23474
spec 15917 5 15918
spec 23890 255 23891
refl 23885
law 23893
subst 23888 23884 23819 23892 23894
spec 11899 23560 15925
subst 23883 23885 23820 23895 23896
+ 255 13
+ 127 23898
+ 392 4925
+ 142 23900
= 23901 143
= 23900 1
+ 1 978
+ 5 5161
= 23905 8
refl 23904
law 23907
subst 23906 978 23560 23659 23908
spec 11877 5 23849
subst 23903 23904 23879 23909 23910
refl 23899
law 23912
subst 23902 23898 23879 23911 23913
+ 20575 1
+ 142 6557
= 23915 23916
= 19980 15914
all 23918
spec 23 127 2848
spec 23919 255 23920
spec 23917 13 23921
subst 23878 23899 23880 23914 23922
subst 23878 23880 23820 23897 23923
+ 11890 8
+ 20575 18
= 23926 23915
refl 23925
law 23928
subst 23927 8 13 15722 23929
+ 1 18
= 23814 23931
refl 23811
law 23933
subst 23932 686 11890 23840 23934
subst 23818 23925 23876 23930 23935
subst 23818 23876 23820 23924 23936
subst 23818 23820 23821 23875 23937
subst 23817 128 17 23551 23938
subst 23815 978 142 23541 23939
mp 23812 23813 23940
intro 23941
mp 23810 2848 23942
intro 23943
gen 23944
mp 131 2848 23945
intro 23946
dne 23947
mp 23805 2848 23948
intro 23949
gen 23950
mp 146 2848 23951
intro 23952
dne 23953
intro 23954
intro 23955
gen 23956
gen 23957
gen 23958
gen 23959
mp 160 23800 23960
intro 23961
= 11897 17
spec 6451 8 2848
+ 255 18
= 23965 1
= 23965 13
= 1 13753
subst 23968 11913 127 2848 13889
subst 2215 127 11913 23969 2939
+ 1 22909
+ 13753 5
= 1 23972
= 23972 1
+ 14052 5
= 23975 1
+ 5 2884
spec 32 142 15780
+ 17 978
= 23979 25
spec 5087 1 5088
refl 11898
law 23982
subst 23980 143 2884 23981 23983
+ 14052 1
+ 17 5086
= 23985 23986
spec 15451 142 15452
spec 23987 1 23988
subst 23976 11898 23977 23984 23989
subst 23976 23977 23971 23978 23990
= 23972 13
spec 5087 5 5088
refl 11914
law 23994
subst 23992 11913 22909 23993 23995
subst 23974 23495 23971 23991 23996
subst 23973 11914 23971 23997 23995
+ 142 13
+ 255 4925
= 24000 1
+ 5 13753
= 24002 8
refl 23868
law 24004
subst 24003 11913 22909 23993 24005
spec 11878 1 11879
spec 15916 5 24007
subst 24001 23868 23971 24006 24008
= 23965 5086
refl 11897
law 24011
subst 24010 8 13 15722 24012
subst 23966 23999 23971 24009 24013
subst 23966 23971 11914 23998 24014
subst 23967 11913 127 23970 24015
subst 23966 128 17 23551 24016
mp 23963 23964 24017
intro 24018
mp 6453 2848 24019
intro 24020
gen 24021
mp 131 2848 24022
intro 24023
dne 24024
mp 15023 2848 24025
intro 24026
gen 24027
mp 131 2848 24028
intro 24029
dne 24030
intro 24031
intro 24032
gen 24033
gen 24034
gen 24035
mp 141 23962 24036
intro 24037
= 6858 1
spec 121 0 2848
= 11153 1
subst 24041 5 1 2848 17916
mp 24039 24040 24042
intro 24043
intro 24044
gen 24045
gen 24046
mp 126 24038 24047
intro 24048
= 2921 208
spec 115 51 2848
= 1 6
subst 24052 208 457 6880 23291
subst 6856 457 208 24053 6854
mp 24050 24051 24054
intro 24055
gen 24056
mp 118 24049 24057
intro 24058
spec 110 1 2848
mp 3 24060 9246
intro 24061
gen 24062
mp 113 24059 24063
intro 24064
= 5834 1
spec 105 0 2848
mp 24066 24067 6862
intro 24068
gen 24069
mp 108 24065 24070
intro 24071
* 1 0
= 24073 0
spec 100 0 2848
mul0 1
law 24076
mp 24074 24075 24077
intro 24078
gen 24079
mp 103 24072 24080
intro 24081
spec 95 1 2848
mp 56 24083 6873
intro 24084
gen 24085
mp 98 24082 24086
intro 24087
spec 90 51 2848
mp 53 24089 7492
intro 24090
gen 24091
mp 93 24088 24092
intro 24093
* 69 208
* 17 236
= 24095 24096
imp 84 24097
all 24098
* 59 0
* 5 24073
= 24100 24101
ind 84
* 69 0
= 24104 1
= 4716 70
= 1 4700
refl 24073
law 24108
subst 24107 24073 0 24077 24109
refl 4700
law 24111
subst 24106 0 24073 24110 24112
= 1 4716
subst 24114 4700 0 4724 24112
subst 5613 4700 24101 24113 24115
mul0 59
law 24117
subst 24105 0 24101 24116 24118
mp 24102 24103 24119
* 871 6
= 24121 1
+ 82 69
* 871 5
+ 24124 871
= 24125 1
+ 83 69
+ 18539 871
= 24128 1
+ 59 5
* 17 24130
+ 69 17
* 127 24132
= 24133 446
= 1 22883
mulS 5 1
law 24136
refl 236
law 24138
subst 24135 236 24130 24137 24139
refl 24131
law 24141
subst 24134 24130 236 24140 24142
= 1 24133
* 127 1430
+ 18539 446
= 24145 24146
spec 16324 59 16325
spec 24147 5 24148
subst 24144 24131 24127 24149 24142
subst 24129 24131 24096 24143 24150
= 24125 17708
refl 24123
law 24153
subst 24152 82 83 2848 24154
subst 24126 24127 24096 24151 24155
mulS 69 1
law 24157
subst 24122 24123 24096 24156 24158
intro 24159
gen 24160
mp 24099 24120 24161
gen 24162
gen 24163
mp 87 24094 24164
intro 24165
* 636 5
= 24167 1
* 1 18
* 5 636
= 24170 1
+ 6301 64
+ 7016 6298
= 24173 1
+ 70 64
+ 163 6298
= 24176 8997
spec 66 1 2848
spec 65 5 24178
refl 24175
law 24180
subst 24177 64 59 24179 24181
= 24173 22959
spec 65 17 24178
refl 24172
law 24185
subst 24183 6301 70 24184 24186
subst 24174 24175 77 24182 24187
* 5 128
+ 7016 59
= 24189 24190
spec 73 17 7499
spec 24191 5 24192
subst 24171 24172 77 24188 24193
* 636 1
* 1 636
= 24195 24196
spec 66 18 2848
spec 24197 1 24198
subst 24168 24169 77 24194 24199
gen 24200
gen 24201
gen 24202
mp 81 24166 24203
intro 24204
* 17 23083
+ 69 235
= 24206 24207
imp 72 24208
all 24209
* 5 5834
+ 59 4700
= 24211 24212
ind 72
* 17 6858
= 24215 1
= 69 1
+ 59 0
+ 69 0
= 24219 1430
refl 24218
law 24221
subst 24220 0 4700 24115 24222
= 1 24219
add0 59
law 24225
subst 24224 24218 59 24226 24222
subst 24217 24218 24212 24223 24227
= 24215 70
refl 24211
law 24230
subst 24229 5834 1 6862 24231
subst 24216 59 24212 24228 24232
mp 24213 24214 24233
* 127 23098
= 24235 1
* 17 9
* 127 23096
= 24238 1
+ 68 17
* 127 18
+ 24241 127
= 24242 1
+ 71 17
+ 871 163
+ 24245 127
= 24246 1
+ 70 17
+ 69 24248
+ 163 127
+ 871 24250
= 24251 1544
mulS 17 1
law 24253
subst 22805 235 24248 24254 22807
refl 24249
law 24256
subst 24252 24248 235 24255 24257
+ 24245 1
+ 871 8997
= 24259 24260
+ 9298 1
+ 1575 8
= 24262 24263
all 24264
spec 23 69 2848
spec 24265 70 24266
spec 24261 17 24267
subst 24247 24249 24207 24258 24268
= 24242 11147
refl 24240
law 24271
subst 24270 68 71 2848 24272
subst 24243 24244 24207 24269 24273
mulS 17 8
law 24275
subst 24239 24240 24207 24274 24276
= 24235 446
refl 24206
law 24279
subst 24278 23083 9 23101 24280
subst 24236 24237 24207 24277 24281
intro 24282
gen 24283
mp 24210 24234 24284
gen 24285
gen 24286
mp 75 24205 24287
intro 24288
= 236 21687
imp 65 24290
all 24291
= 24073 48
ind 65
= 4700 1
subst 10763 48 0 10762 10765
subst 24295 0 48 24296 24077
mp 24293 24294 24297
= 22883 1
= 24132 1
+ 64 5
* 6 17
= 1 24302
spec 62 1 2848
spec 61 5 24304
refl 21687
law 24306
subst 24303 21687 24301 24305 24307
= 24132 42
refl 24130
law 24310
subst 24309 59 64 2848 24311
subst 24300 24301 21687 24308 24312
subst 24299 24130 21687 24313 24137
intro 24314
gen 24315
mp 24292 24298 24316
gen 24317
mp 67 24289 24318
intro 24319
* 6 208
+ 236 208
= 24321 24322
imp 61 24323
all 24324
+ 24073 0
= 21822 24326
ind 61
= 21826 1
+ 4700 0
= 1 24330
add0 24073
law 24332
refl 24326
law 24334
subst 24331 24326 24073 24333 24335
subst 5613 24073 24326 24336 24110
subst 24329 0 24326 24337 21830
mp 24327 24328 24338
* 183 6
= 24340 1
+ 9575 183
= 24342 1
+ 60 6
+ 69 5
+ 24345 183
= 24346 1
+ 60 5
s 24348
+ 24345 17
s 24350
= 24351 1
+ 24130 1
s 24353
+ 24132 5
s 24355
= 24356 1
+ 24130 208
+ 24132 6
= 24359 23316
refl 24358
law 24361
subst 24360 24130 236 24140 24362
= 1 24359
addS 24130 1
law 24365
subst 24364 24358 24354 24366 24362
subst 24357 24358 24322 24363 24367
= 24351 208
+ 24345 1
+ 1430 5
= 24370 24371
+ 961 1
+ 1544 5
= 24373 24374
all 24375
spec 29 59 2848
spec 24376 1 24377
spec 24372 5 24378
refl 24349
law 24380
subst 24369 24348 24353 24379 24381
subst 24352 24354 24322 24368 24382
addS 60 5
law 24384
subst 24347 24349 24322 24383 24385
= 24342 23320
subst 24387 58 60 2848 21943
subst 24343 24344 24322 24386 24388
mulS 6 1
law 24390
subst 24341 21941 24322 24389 24391
intro 24392
gen 24393
mp 24325 24339 24394
gen 24395
mp 63 24320 24396
intro 24397
* 51 208
= 24399 208
imp 56 24400
all 24401
* 51 0
= 24403 0
ind 56
mul0 51
law 24406
mp 24404 24405 24407
* 51 6
= 24409 1
+ 55 51
+ 373 51
= 24412 1
+ 55 0
s 24414
+ 373 0
s 24416
= 24417 1
subst 6872 55 1 2848 6875
= 24417 208
add0 55
law 24421
refl 24415
law 24423
subst 24420 24414 55 24422 24424
subst 24418 6843 208 24419 24425
addS 55 0
law 24427
subst 24413 24415 208 24426 24428
mulS 51 1
law 24430
subst 24410 24411 208 24429 24431
intro 24432
gen 24433
mp 24402 24408 24434
mp 57 24398 24435
intro 24436
= 5065 1
+ 24073 1
+ 4700 5
= 24440 1
= 24440 13
refl 24439
law 24443
subst 24442 24073 0 24077 24444
subst 24441 2 1 9246 24445
mulS 1 0
law 24447
subst 24438 24439 1 24446 24448
gen 24449
mp 54 24437 24450
intro 24451
* 0 208
= 24453 0
imp 49 24454
all 24455
= 1815 0
ind 49
mp 24457 24458 7645
* 0 6
= 24460 1
+ 48 0
+ 9248 0
= 24463 1
add0 48
law 24465
subst 24464 48 0 2848 24466
mulS 0 1
law 24468
subst 24461 24462 0 24467 24469
intro 24470
gen 24471
mp 24456 24459 24472
mp 50 24452 24473
intro 24474
= 128 25
imp 24476 12397
= 143 8
imp 24478 9317
all 24479
spec 40 17 2848
spec 24480 5 24481
spec 24477 1 24482
= 150 1
= 20900 1
spec 14 5 6853
subst 24485 13 8 24486 2848
subst 24484 42 8 24487 20934
mp 36 24483 24488
intro 24489
gen 24490
gen 24491
gen 24492
mp 47 24475 24493
intro 24494
+ 17 208
= 24496 23083
imp 24497 37
imp 38 24498
all 24499
= 6858 5834
imp 24501 119
ind 38
subst 24041 5834 1 6862 2848
subst 1591 6858 1 24504 23332
intro 24505
mp 24502 24503 24506
= 23368 9
inj 25 8
law 24509
+ 127 6
= 24511 1
subst 24512 23083 9 23101 2848
= 1 24511
addS 17 1
law 24515
refl 24496
law 24517
subst 24514 24496 23368 24516 24518
subst 23371 24496 9 24513 24519
mp 24508 24510 24520
mp 36 2848 24521
intro 24522
intro 24523
gen 24524
mp 24500 24507 24525
gen 24526
gen 24527
mp 41 24495 24528
intro 24529
+ 127 18
= 24531 1
+ 636 5
= 24533 1
+ 4925 1
+ 652 1
= 24536 16177
spec 15451 17 15452
spec 24537 1 24538
= 24533 13
spec 11148 5 11149
refl 19
law 24542
subst 24540 18 4925 24541 24543
subst 24534 24535 31 24539 24544
= 1 24533
+ 636 1
= 24547 16176
spec 11916 5 11917
spec 24548 1 24549
subst 24546 19 20 24550 24543
subst 24532 19 31 24545 24551
gen 24552
gen 24553
gen 24554
mp 35 24530 24555
intro 24556
+ 17 13
+ 150 17
= 1 24559
spec 11916 1 11917
spec 15450 5 24561
refl 26
law 24563
subst 24560 26 24558 24562 24564
= 24531 128
refl 20
law 24567
subst 24566 8 13 15722 24568
subst 24532 24558 26 24565 24569
subst 24534 20 26 24570 24550
gen 24571
gen 24572
gen 24573
mp 30 24557 24574
intro 24575
+ 18 208
+ 17 23083
= 24577 24578
imp 21 24579
all 24580
+ 8 0
+ 5 5834
= 24582 24583
ind 21
+ 18 0
= 24586 1
= 18 25
= 1 6858
refl 5834
law 24590
subst 24589 5834 1 6862 24591
refl 8
law 24593
subst 24588 1 5834 24592 24594
add0 8
law 24596
subst 24587 8 24583 24595 24597
mp 24584 24585 24598
+ 636 6
= 24600 1
s 19
s 24533
= 24603 1
s 20
s 24531
= 24606 1
+ 17 9
+ 127 23096
= 24609 128
refl 24608
law 24611
subst 24610 9 23083 23104 24612
= 1 24609
addS 17 8
law 24615
subst 24614 24608 24605 24616 24612
subst 24607 24608 24578 24613 24617
= 24603 208
refl 24602
law 24620
subst 24619 19 20 2848 24621
subst 24604 24605 24578 24618 24622
addS 18 1
law 24624
subst 24601 24602 24578 24623 24625
intro 24626
gen 24627
mp 24581 24599 24628
gen 24629
gen 24630
mp 24 24576 24631
intro 24632
= 23083 17887
imp 14 24634
all 24635
= 5834 2
ind 14
= 1 19970
refl 2
law 24640
subst 24639 2 1 9246 24641
subst 24039 1 2 24642 6862
mp 24637 24638 24643
s 13
= 1 17890
spec 11 1 2848
spec 10 5 24647
subst 24646 17887 24645 24648 17936
= 23096 208
refl 9
law 24651
subst 24650 8 13 2848 24652
subst 23097 24645 17887 24649 24653
subst 23328 9 17887 24654 23101
intro 24655
gen 24656
mp 24636 24644 24657
gen 24658
mp 16 24633 24659
intro 24660
+ 6 208
s 23083
= 24662 24663
imp 10 24664
all 24665
+ 208 0
= 24667 6857
ind 10
+ 6 0
= 24670 1
subst 23269 1 5834 24592 23291
add0 208
law 24673
subst 24671 208 6857 24672 24674
mp 24668 24669 24675
+ 183 6
= 24677 1
s 7
s 17893
= 24680 1
s 9
s 23096
= 24683 208
refl 24682
law 24685
subst 24684 9 23083 23104 24686
= 24680 208
refl 24679
law 24689
subst 24688 7 9 2848 24690
subst 24681 24682 24663 24687 24691
addS 6 1
law 24693
subst 24678 24679 24663 24692 24694
intro 24695
gen 24696
mp 24666 24676 24697
gen 24698
mp 12 24661 24699
intro 24700
+ 0 208
= 24702 208
imp 3 24703
all 24704
= 7640 0
ind 3
mp 24706 24707 7642
+ 0 6
= 24709 1
s 2
s 19970
= 24712 208
refl 24711
law 24714
subst 24713 2 1 2848 24715
addS 0 1
law 24717
subst 24710 24711 208 24716 24718
intro 24719
gen 24720
mp 24705 24708 24721
mp 4 24701 24722"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 12
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 16
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 16 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 3 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → (((∀ n8 : Nat, (((n0 * n8) = n4) → False)) → False) → ((((∀ n8 : Nat, (((n0 * n8) = n3) → False)) → False) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n4 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + (n4 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n2 * n3)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n5 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ (n2 * n3)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n2 * n3)) * n9))) + (n5 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False)) → ((((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → ((∃ n8 : Nat, ((n0 * n8) = n4)) → (((∃ n8 : Nat, ((n0 * n8) = n3)) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n4 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + (n4 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n2 * n3))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n5 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ (n2 * n3)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n2 * n3)) * n9))) + (n5 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) → (((∃ n8 : Nat, ((n7 * n8) = n5)) → (∃ n8 : Nat, ((n7 * n8) = n4))) ∧ ((∃ n8 : Nat, ((n7 * n8) = n4)) → (∃ n8 : Nat, ((n7 * n8) = n5)))))))))))))))))) :=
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
